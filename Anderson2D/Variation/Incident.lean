module

public import Anderson2D.Variation.Experiment
public import Anderson2D.Comparison.AngularTorus

/-!
# The incident power estimate on the experiment, (41.9)

The relative angular estimate summed over the marks of the experiment: at accuracy
`ε = e^{−c L_c^{1/10}}` the response, the mean update coefficients and the small-resolvent
indicator carry an `ε` fraction of the energy at every deterministic time, and its drift
corollary for the mean energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Scattering matrices with nonnegative strengths -/

section Scat

variable {N : ℕ} [NeZero N]

/-- The torus hopping matrix is symmetric. -/
private theorem incident_hopping_transpose : (hopping N)ᵀ = hopping N := by
  ext x y
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring

/-- The torus Hamiltonian is symmetric. -/
private theorem incident_torusHam_transpose (V : Site N → ℝ) :
    (torusHam N V)ᵀ = torusHam N V := by
  have : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    rw [← Matrix.transpose_map, incident_hopping_transpose]
  simp only [torusHam, Matrix.transpose_add, this, Matrix.diagonal_transpose]

/-- The Hamiltonian after closures is symmetric. -/
private theorem incident_physHam_transpose {ncp : ℕ} (V σ : Site N → ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (physHam (torusHam N V) σ A y)ᵀ = physHam (torusHam N V) σ A y := by
  simp only [physHam, Matrix.transpose_add, incident_torusHam_transpose,
    Matrix.diagonal_transpose]

/-- The entries of `S − 1 = 2i √a G √a`. -/
private theorem incident_scat_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) :
    (scatMatrix H a E 0 - 1) x y = 2 * Complex.I * ((Real.sqrt (a x) : ℝ) : ℂ) *
      scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- `|S − 1|² = 4 a_x a_y |G_{xy}|²` for nonnegative strengths. -/
private theorem incident_scat_norm_sq (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (x y : Site N) :
    ‖(scatMatrix H a E 0 - 1) x y‖ ^ 2 = 4 * a x * a y * ‖scatResolvent H a E 0 x y‖ ^ 2 := by
  rw [incident_scat_sub_one, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_I, Complex.norm_two]
  have h1 := Real.sq_sqrt (ha x)
  have h2 := Real.sq_sqrt (ha y)
  calc (2 * 1 * Real.sqrt (a x) * ‖scatResolvent H a E 0 x y‖ * Real.sqrt (a y)) ^ 2
      = 4 * Real.sqrt (a x) ^ 2 * Real.sqrt (a y) ^ 2 * ‖scatResolvent H a E 0 x y‖ ^ 2 := by
        ring
    _ = _ := by rw [h1, h2]

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem incident_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- The chord distances are nonnegative. -/
private theorem incident_chordSq_nonneg (x y : Site N) : 0 ≤ chordSq N x y :=
  le_trans (by positivity) (chordSq_ge_torusDist x y)

/-- The site energies are nonnegative. -/
private theorem incident_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (incident_chordSq_nonneg i j)

/-- The site energy as a sum over the row. -/
private theorem incident_site_eq (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    siteEnergy S i = ∑ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j := rfl

/-- The site energy of a site of strength `0` vanishes. -/
private theorem incident_site_zero (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) {i : Site N} (hi : a i = 0) : siteEnergy (scatMatrix H a E 0) i = 0 := by
  rw [incident_site_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [incident_scat_sub_one, hi]
  simp

/-- The site energies of the identity vanish. -/
private theorem incident_site_one (i : Site N) : siteEnergy (1 : Matrix (Site N) (Site N) ℂ) i = 0 := by
  rw [incident_site_eq]
  simp

/-- The site energy as a weighted row of the resolvent. -/
private theorem incident_site_resolvent (H : Matrix (Site N) (Site N) ℝ) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (i : Site N) :
    siteEnergy (scatMatrix H a E 0) i =
      ∑ v, 4 * (if v = i then 0 else a v) * chordSq N i v * a i *
        ‖scatResolvent H a E 0 i v‖ ^ 2 := by
  rw [incident_site_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [incident_scat_norm_sq H ha]
  by_cases hv : v = i
  · subst hv
    have : chordSq N v v = 0 := by rw [chordSq_eq_sum]; simp
    simp [this]
  · simp only [hv, ite_false]
    ring

/-- Each row of a unitary matrix has unit norm. -/
private theorem incident_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `d_i ≤ (16N²/π²)(1 − Re S_ii)` for unitary `S`. -/
private theorem incident_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hrow := incident_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  have hsum : ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
    ring
  have hdiam : ∀ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤
      ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) := by
        rw [incident_site_eq]; exact Finset.sum_le_sum fun j _ => hdiam j
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring

/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem incident_diag_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) : ‖S i i‖ ≤ 1 := by
  have hrow := incident_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

end Scat

/-! ### The mean update coefficient -/

/-- `|μ| ≤ 1/(1 − |b|)` for a probability law of the shift and `|b| < 1`. -/
private theorem incident_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
    (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
  have hb' : ¬ ‖b‖ = 1 := hb.ne
  simp only [closeMean, hb', ↓reduceIte]
  have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
    intro y
    have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this
      linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    rw [closeGamma, norm_div, hz]
    exact one_div_le_one_div_of_le hpos hden
  have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
  rwa [probReal_univ, mul_one] at this

/-- `|μ_i| d_i ≤ 16N²/(π² p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary
`S`, `0 < p < 1`. -/
private theorem incident_mean_site_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * siteEnergy S i ≤
      16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
  have hd := incident_site_le hS i
  have hd0 := incident_site_nonneg S i
  have hs := incident_diag_le hS i
  set s := S i i with hsdef
  have hK : 0 < 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hR : 0 < 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have : siteEnergy S i = 0 := le_antisymm (by rw [heq, sub_self, mul_zero] at hd; exact hd) hd0
    rw [this, mul_zero]
    exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by
    have : 0 < 1 - s.re := by linarith
    positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ := incident_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by
      have : 0 < 1 - s.re := by linarith
      positivity) hbsq
  calc ‖closeMean ν β b‖ * siteEnergy S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) *
          (16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - s.re)) :=
        mul_le_mul (hμ.trans (h2.trans h3)) hd hd0 (by
          have : 0 < 1 - s.re := by linarith
          positivity)
    _ = 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
        have : 1 - s.re ≠ 0 := by linarith
        field_simp

/-! ### The shift law -/

section ShiftLaw

variable {χ : ℝ → ℝ}

/-- The law `ν_b` of (37.3) [ph:shift] has finite total mass for every cutoff. -/
private theorem incident_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw
  simp only
  set μ := (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

/-- The shift law of an experiment has finite total mass. -/
private theorem incident_shift_finite (e : Experiment) : IsFiniteMeasure e.shift :=
  incident_shiftLaw_finite _ _ _

/-- A shift cutoff takes values in `[0, 1]`. -/
private theorem incident_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- The Cauchy law centred at `0` charges every interval `[-t, t]` with `t > 0`. -/
private theorem incident_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) [ph:shift] is a probability law for every cutoff. -/
private theorem incident_shiftLaw_prob (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      0 := by
    intro h0
    rcases eq_or_ne A 0 with hA | hA
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h0
      simp only [hA, div_zero, hχ.2.2.2.1 0 (by norm_num), ENNReal.ofReal_one,
        lintegral_const, one_mul, measure_univ] at h0
      exact one_ne_zero h0
    have hA' : 0 < |A| := abs_pos.2 hA
    have h1 := measure_mono_null (Set.subset_univ (Set.Icc (-(|A| / 2)) (|A| / 2))) h0
    rw [withDensity_apply _ measurableSet_Icc,
      setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
        simp only
        rw [hχ.2.2.2.1 (y / A) (by
          rw [abs_div, div_le_iff₀ hA']
          have := abs_le.2 ⟨hy.1, hy.2⟩
          linarith), ENNReal.ofReal_one])] at h1
    simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h1
    exact incident_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠
      ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(cauchyMeasure 0 b)) (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (incident_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

end ShiftLaw

/-! ### The copy fractions -/

section CopyFrac

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- At most `n_cp` copies are open. -/
private theorem incident_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem incident_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem incident_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (incident_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- With an open copy, `0 < p < 1` and `p(1 − p) ≥ βτ`. -/
private theorem incident_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 ∧
      copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast incident_openCount_le A i
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have ht1 : copyT τ A i ≤ 1 := by
    unfold copyT
    nlinarith
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT
    nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  have hp : copyP τ A i = copyBeta τ ncp / copyT τ A i := rfl
  have h1p : 1 - copyP τ A i = (copyT τ A i - copyBeta τ ncp) / copyT τ A i := by
    rw [hp]; field_simp
  refine ⟨div_pos hβ ht0, ?_, ?_⟩
  · rw [hp, div_lt_one ht0]; linarith
  · have h1 : copyBeta τ ncp ≤ copyP τ A i := by
      rw [hp, le_div_iff₀ ht0]; nlinarith
    have h2 : τ ≤ 1 - copyP τ A i := by
      rw [h1p, le_div_iff₀ ht0]; nlinarith
    exact mul_le_mul h1 h2 hτ0.le (div_pos hβ ht0).le

end CopyFrac

/-! ### One closure in the physical model, (37.4) -/

section Closure

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The Hamiltonian after closures depends on the shifts of the closed copies only. -/
private theorem incident_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {Y Y' : Site N × Fin ncp → ℝ} (h : ∀ c ∈ A, Y c = Y' c) :
    physHam H σ A Y = physHam H σ A Y' := by
  unfold physHam
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h _ hk]
  · rfl

omit [NeZero N] in
/-- `n_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem incident_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount
  congr 1
  ext k
  simp [h]

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem incident_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  unfold copyT
  rw [incident_openCount_of_ne k₀ h]

omit [NeZero N] in
/-- The shift sum at `x ≠ i` is unchanged by the closure of `(i, k₀)`. -/
private theorem incident_shift_of_ne {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)}
    {i x : Site N} (k₀ : Fin ncp) (hx : x ≠ i) (Y : Site N × Fin ncp → ℝ) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * Y (x, k) else 0) =
      ∑ k, if (x, k) ∈ A then σ x * Y (x, k) else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.mem_insert, hx]

/-- A closure at a site of strength `0` leaves the state unchanged. -/
private theorem incident_state_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} (τ : ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσ : σ i = 0)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) Y E = physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) Y = physHam H σ A Y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · exact incident_shift_of_ne k₀ hx Y
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · rw [incident_copyT_of_ne k₀ hx]
  unfold physCopyState
  rw [h1, h2]

omit [NeZero N] in
/-- The argument after a closure at `i` agrees with the one before it off the entry `(i, i)`. -/
private theorem incident_arg_of_ne {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (Y : Site N × Fin ncp → ℝ)
    (E : ℝ) {x x' : Site N} (h : x ≠ i ∨ x' ≠ i) :
    scatArg (physHam H σ (insert (i, k₀) A) Y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 x x' =
      scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0 x x' := by
  by_cases hxx : x = x'
  · subst hxx
    have hx : x ≠ i := by tauto
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      incident_shift_of_ne k₀ hx Y, incident_copyT_of_ne k₀ hx]
  · simp [scatArg, physHam, hxx]

omit [NeZero N] in
/-- The argument as a real symmetric part plus an imaginary diagonal. -/
private theorem incident_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

/-- The quadratic form of a real symmetric matrix is real. -/
private theorem incident_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
    (v : ι → ℂ) : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3 : ∑ i, ∑ j, R i j * (star (v i) * v j).im =
      -∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hR i) j
    rw [Matrix.transpose_apply] at this
    rw [h2, ← this]
    ring
  rw [h1]
  linarith

/-- The imaginary part of the quadratic form of a diagonal matrix. -/
private theorem incident_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- A kernel vector of a singular argument vanishes where the strength is positive. -/
private theorem incident_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [incident_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    incident_realForm_im _ hR, incident_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- A singular argument stays singular after a closure at a site of positive strength. -/
private theorem incident_singular_insert {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσi : 0 < σ i)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ)
    (h : ¬ IsUnit (scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ (insert (i, k₀) A) Y)
      (physAbsorb σ τ (insert (i, k₀) A)) E 0).det := by
  have hpt : (physHam H σ A Y)ᵀ = physHam H σ A Y := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (incident_copyT_nonneg hτ0.le hτ1 A x)
  obtain ⟨v, hv, hMv, hva⟩ := incident_kernel hpt ha E h
  have hti : 0 < copyT τ A i := by
    have := mul_nonneg (incident_beta_nonneg (ncp := ncp) hτ1)
      (Nat.cast_nonneg (α := ℝ) (openCount A i))
    unfold copyT; linarith
  have hvi : v i = 0 := hva i (mul_pos hσi hti)
  rw [isUnit_iff_ne_zero, not_not]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  funext x
  have := congrFun hMv x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hx' : x' = i
  · subst hx'; rw [hvi, mul_zero, mul_zero]
  · rw [incident_arg_of_ne k₀ Y E (Or.inr hx')]

/-- The identity has zero transmission energy. -/
private theorem incident_trans_one :
    transEnergy (1 : Matrix (Site N) (Site N) ℂ) = 0 := by
  rw [transEnergy_eq_sum_siteEnergy]
  simp only [incident_site_one, Finset.sum_const_zero]

end Closure

section CopyLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem incident_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp}
    {i : ι} (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`. -/
private theorem incident_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp))
    (S : Matrix ι ι ℂ) (c c' : CopyIdx ι ncp) :
    copyMatrix τ A S c c' = (1 : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) c c' +
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 c'.1 * (copyIso τ A c' c'.1 : ℂ) := by
  unfold copyMatrix
  rw [Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have h1 : ∀ j, ∑ i, (copyIso τ A c i : ℂ) * (S - 1) i j =
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 j := by
    intro j
    rw [Finset.sum_eq_single c.1]
    · intro i _ hi
      rw [incident_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [incident_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The data energy depends only on the off-diagonal moduli. -/
private theorem incident_dataEnergy_congr {X Y : Matrix ι ι ℂ}
    (h : ∀ c c', c ≠ c' → ‖X c c'‖ = ‖Y c c'‖) (x : ι → ℝ) :
    dataEnergy X x = dataEnergy Y x := by
  unfold dataEnergy
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc : c = c'
  · subst hc; simp
  · rw [h c c' hc]

end CopyLevel

section CloseStep

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The energy of the updated aggregate is the copy energy of the Redheffer step at a unit
phase (Section 37.2.1, (37.4)). -/
private theorem incident_trans_close {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (S : Matrix (Site N) (Site N) ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    transEnergy (1 + closeAggregate S (copyP τ A i) i
        (closeGamma (copyMatrix τ A S (i, some k₀) (i, some k₀)) z)) =
      copyEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) := by
  rw [transEnergy_eq_sum_dataEnergy, copyEnergy]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← dataEnergy_copyMatrix hτ0 hτ1.le hncp (insert (i, k₀) A)]
  refine incident_dataEnergy_congr (fun c c' hcc => ?_) _
  have hpt : portTrans z = 0 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    simp [portTrans, this]
  have hiso : copyIso τ (insert (i, k₀) A) (i, some k₀) i = 0 := by simp [copyIso]
  by_cases hc : c = (i, some k₀)
  · subst hc
    have hc' : c' ≠ (i, some k₀) := fun h => hcc h.symm
    rw [incident_copyMatrix_apply, Matrix.one_apply_ne hcc]
    simp only [hiso]
    simp [redheffer, hc', hpt]
  · by_cases hc' : c' = (i, some k₀)
    · subst hc'
      rw [incident_copyMatrix_apply, Matrix.one_apply_ne hcc]
      simp only [hiso]
      simp [redheffer, hc, hpt]
    · rw [copyMatrix_close hτ0 hτ1 hncp ha S z hc hc']

/-- `2p(1 − p)(1 − Re s) ≤ 1 − |1 + p(s − 1)|²` for `|s| ≤ 1`. -/
private theorem incident_b_sq {s : ℂ} (hs : ‖s‖ ≤ 1) (p : ℝ) :
    2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖1 + (p : ℂ) * (s - 1)‖ ^ 2 := by
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.sub_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero,
    Complex.add_im, Complex.mul_im, add_zero, zero_add]
  nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hsn)]

/-- The closure denominator `1 − z b` does not vanish at a unit phase `z = (y + iβ)/(y − iβ)`,
`β > 0`, for `b = 1 + p(s − 1)`, `|s| ≤ 1`, `0 < p < 1`. -/
private theorem incident_hd {s : ℂ} (hs : ‖s‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    1 - closePhase β y * (1 + (p : ℂ) * (s - 1)) ≠ 0 := by
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have him : s.im = 0 := by nlinarith
    have hs1 : s = 1 := Complex.ext (by simp [heq]) (by simp [him])
    rw [hs1, sub_self, mul_zero, add_zero, mul_one]
    intro h
    have hden : (y : ℂ) - β * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    have h1 : closePhase β y = 1 := by linear_combination -h
    unfold closePhase at h1
    rw [div_eq_one_iff_eq hden] at h1
    have := congrArg Complex.im h1
    simp at this
    linarith
  · have hb := incident_b_sq hs p
    have hpos : 0 < 2 * p * (1 - p) * (1 - s.re) := by
      have : 0 < 1 - p := by linarith
      have : 0 < 1 - s.re := by linarith
      positivity
    have hb1 : ‖1 + (p : ℂ) * (s - 1)‖ < 1 := by
      have := norm_nonneg (1 + (p : ℂ) * (s - 1))
      nlinarith
    intro h
    have h1 : closePhase β y * (1 + (p : ℂ) * (s - 1)) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_closePhase hβ, one_mul, norm_one] at h2
    linarith

/-- The generator of the energy at one closure, (37.4) with Lemma 22: the mean energy after
closing the open copy `(i, k₀)` with a fresh shift exceeds the energy before it by at most
`4|μ_i| p_i d_i` (Section 37.2.3). -/
private theorem incident_close_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ z, transEnergy (physCopyState H σ τ (insert (i, k₀) A) (Function.update Y (i, k₀) z) E)
        ∂ν - transEnergy (physCopyState H σ τ A Y E) ≤
      4 * ‖closeMean ν (copyBeta τ ncp) (1 + (copyP τ A i : ℂ) *
          (physCopyState H σ τ A Y E - 1) i i)‖ * copyP τ A i *
        siteEnergy (physCopyState H σ τ A Y E) i := by
  set S := physCopyState H σ τ A Y E with hSdef
  have hYz : ∀ z, physHam H σ A (Function.update Y (i, k₀) z) = physHam H σ A Y := fun z =>
    incident_physHam_congr H σ fun c hc => by
      rw [Function.update_of_ne (fun h : c = (i, k₀) => ha (h ▸ hc))]
  have hSz : ∀ z, physCopyState H σ τ A (Function.update Y (i, k₀) z) E = S := fun z => by
    simp only [physCopyState, hYz z, hSdef]
  have hn : 0 < openCount A i := by
    unfold openCount
    exact Finset.card_pos.2 ⟨k₀, by simp [ha]⟩
  obtain ⟨hp0, hp1, -⟩ := incident_copyP_bounds hncp hτ0 hτ1 A i hn
  have hRHS : 0 ≤ 4 * ‖closeMean ν (copyBeta τ ncp) (1 + (copyP τ A i : ℂ) * (S - 1) i i)‖ *
      copyP τ A i * siteEnergy S i :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hp0.le)
      (incident_site_nonneg S i)
  have hpt : (physHam H σ A Y)ᵀ = physHam H σ A Y := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have habs : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (incident_copyT_nonneg hτ0.le hτ1.le A x)
  rcases (hσ i).eq_or_lt with h0 | hpos
  · have hc : ∀ z, physCopyState H σ τ (insert (i, k₀) A) (Function.update Y (i, k₀) z) E = S :=
      fun z => by rw [incident_state_zero τ k₀ h0.symm, hSz]
    simp only [hc, integral_const, probReal_univ, one_smul, sub_self]
    exact hRHS
  by_cases hinv : IsUnit (scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0).det
  · have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
    have hS : S ∈ unitaryGroup (Site N) ℂ := scatMatrix_mem_unitaryGroup hpt habs E hinv
    have hsym : Sᵀ = S := scatMatrix_transpose hpt _ _ _
    have hb : copyMatrix τ A S (i, some k₀) (i, some k₀) = 1 + (copyP τ A i : ℂ) * (S - 1) i i :=
      copyMatrix_self hτ0 hτ1.le hncp ha S
    have hd : ∀ z : ℝ, 1 - closePhase (copyBeta τ ncp) z *
        (1 + (copyP τ A i : ℂ) * (S - 1) i i) ≠ 0 := by
      intro z
      have : (S - 1) i i = S i i - 1 := by simp [Matrix.sub_apply]
      rw [this]
      exact incident_hd (incident_diag_le hS i) hp0 hp1 hβ z
    have heq : ∀ z, transEnergy (physCopyState H σ τ (insert (i, k₀) A)
        (Function.update Y (i, k₀) z) E) = copyEnergy (redheffer (copyMatrix τ A S) (i, some k₀)
          (closePhase (copyBeta τ ncp) z)) := by
      intro z
      have hinv' : IsUnit (scatArg (physHam H σ A (Function.update Y (i, k₀) z))
          (physAbsorb σ τ A) E 0).det := by rw [hYz z]; exact hinv
      have hd' : 1 - closePhase (copyBeta τ ncp) (Function.update Y (i, k₀) z (i, k₀)) *
          (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A (Function.update Y (i, k₀) z) E - 1)
            i i) ≠ 0 := by
        rw [Function.update_self, hSz z]; exact hd z
      obtain ⟨-, hst⟩ := physCopyState_insert hτ0 hτ1 hncp hpos ha
        (Function.update Y (i, k₀) z) E hinv' hd'
      rw [hst, hSz z, Function.update_self, ← hb]
      exact incident_trans_close hτ0 hτ1 hncp ha S (norm_closePhase hβ z)
    simp only [heq]
    have := copy_closure_drift hτ0 hτ1 hncp ha hS hsym ν
    rw [hb] at this
    exact this
  · have hS1 : S = 1 := incident_scat_singular _ _ _ hinv
    have hafter : ∀ z, physCopyState H σ τ (insert (i, k₀) A)
        (Function.update Y (i, k₀) z) E = 1 := by
      intro z
      have h' : ¬ IsUnit (scatArg (physHam H σ A (Function.update Y (i, k₀) z))
          (physAbsorb σ τ A) E 0).det := by rw [hYz z]; exact hinv
      exact incident_scat_singular _ _ _
        (incident_singular_insert hH hσ hτ0 hτ1.le k₀ hpos _ E h')
    have hS1' : transEnergy S = 0 := by rw [hS1, incident_trans_one]
    simp only [hafter, incident_trans_one, integral_const, smul_zero, hS1', sub_zero]
    exact hRHS

end CloseStep

/-! ### The exposed law of the experiment -/

section Law

/-- The bump law has finite mass for every width. -/
private theorem incident_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  rcases lt_or_ge 0 w with hw | hw
  · have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
    have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
    refine ⟨?_⟩
    rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi'.2.lt_top.trans_le' (lintegral_mono fun y => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  · have h0 : (fun y => ENNReal.ofReal (bumpF (y / w) / w)) = 0 := by
      funext y
      simp only [Pi.zero_apply]
      exact ENNReal.ofReal_eq_zero.2 (div_nonpos_of_nonneg_of_nonpos (h2 _) hw)
    rw [bumpLaw, h0, withDensity_zero]
    infer_instance

/-- The product law of the marked variables has finite mass. -/
private theorem incident_markedPrior_finite (L : ℕ) (D₁ D₂ Db ε : ℝ) :
    IsFiniteMeasure (markedPrior L D₁ D₂ Db ε) := by
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := incident_bumpLaw_finite
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => by unfold unifLaw; infer_instance
  unfold markedPrior boundaryLaw
  infer_instance

/-- The marked law in cell coordinates has finite mass. -/
private theorem incident_cellMarked_finite (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L) :
    IsFiniteMeasure (cellMarked L D₁ D₂ Db cc) := by
  have := incident_markedPrior_finite L D₁ D₂ Db (shellResp L cc.v₀ cc.E)
  unfold cellMarked markedLaw
  infer_instance

/-- The cell law of Lemma 24 has finite mass. -/
private theorem incident_stdCell_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have := incident_cellMarked_finite (cellSide M) D₁ D₂ Db cc
  have hgi : Integrable (gaussDens (ι := CellSlot (cellSide M)) M) :=
    show Integrable _ (volume : Measure (CellSlot (cellSide M) → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hg : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (gaussDens M y)) := isFiniteMeasure_withDensity_ofReal hgi.2
  have hle : volume.withDensity (fun y : CellCoord (cellSide M) => ENNReal.ofReal
      (gaussDens M y - markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)) ≤
      volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) :=
    withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
        mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
      linarith))
  have h2 := isFiniteMeasure_of_le _ hle
  have h1 : IsFiniteMeasure (volume.withDensity fun y : CellCoord (cellSide M) =>
      ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ENNReal.ofReal (markProb M) *
      cellMarked (cellSide M) D₁ D₂ Db cc Set.univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_)
    calc ∫⁻ y, ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)
        ≤ ∫⁻ y, ENNReal.ofReal (markProb M) *
            (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y := by
          refine lintegral_mono fun y => ?_
          rw [ENNReal.ofReal_mul (show 0 ≤ markProb M from (Real.exp_pos _).le)]
          gcongr
          exact ENNReal.ofReal_toReal_le
      _ = ENNReal.ofReal (markProb M) *
            ∫⁻ y, (cellMarked (cellSide M) D₁ D₂ Db cc).rnDeriv volume y :=
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
      _ ≤ _ := by gcongr; exact Measure.lintegral_rnDeriv_le
  unfold stdCellLaw cellLaw
  infer_instance

/-- The exposed law of the experiment has finite mass. -/
private theorem incident_law_finite (e : Experiment) : IsFiniteMeasure e.law := by
  have := incident_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  unfold Experiment.law stdExposed exposedLaw cellStateLaw
  infer_instance

/-- Under the status law `δ_{(1,0)}` the relative strengths are nonnegative almost surely. -/
private theorem incident_cellState_ae {L : ℕ} (μ : Measure (Bool × CellCoord L)) :
    ∀ᵐ t ∂cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))), 0 ≤ t.2.1 := by
  rw [ae_iff]
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 < 0} := measurableSet_lt measurable_fst measurable_const
  have hset : {t : (Bool × CellCoord L) × (ℝ × ℝ) | ¬ 0 ≤ t.2.1} =
      Set.univ ×ˢ {q : ℝ × ℝ | q.1 < 0} := by
    ext t; simp
  rw [hset, cellStateLaw, FunLike.coe_add, Pi.add_apply, Measure.prod_prod, Measure.prod_prod,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

/-- The strengths of the experiment are nonnegative almost surely. -/
private theorem incident_law_good (e : Experiment) : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
  have := incident_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  have hmeas : MeasurableSet {w : e.Sample | ∀ x, 0 ≤ w.2 x} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hmeas]
  have hpi : ∀ᵐ f ∂(Measure.pi fun c : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, 0 ≤ (f c).2.1 := by
    have : IsFiniteMeasure (cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
        (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by unfold cellStateLaw; infer_instance
    refine ae_all_iff.2 fun c => ?_
    have h := incident_cellState_ae (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (i := c)).eventually h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpi] with q hq x
  have hσ : 0 ≤ markProb e.M := (Real.exp_pos _).le
  simp only [exposedMap]
  split_ifs <;> first | exact le_rfl | exact mul_nonneg hσ (hq _)

end Law

/-! ### The experiment at a sample: unitarity, boundedness, measurability -/

section ExpState

variable (e : Experiment)

/-- The remaining strengths are nonnegative for nonnegative sample strengths. -/
private theorem incident_absorb_nonneg (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (x : Site e.N) : 0 ≤ e.absorb w A x :=
  mul_nonneg (hw x) (incident_copyT_nonneg hτ0 hτ1 _ x)

/-- The state is the scattering matrix of the Hamiltonian after the closures. -/
private theorem incident_state_eq (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y = scatMatrix (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0 := rfl

/-- The current inverse is the resolvent of the state. -/
private theorem incident_resolvent_eq (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.resolvent w A y = scatResolvent (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0 := rfl

/-- The state is unitary when its argument is invertible. -/
private theorem incident_state_unitary (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (h : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det) : e.state w A y ∈ unitaryGroup (Site e.N) ℂ :=
  scatMatrix_mem_unitaryGroup (incident_physHam_transpose _ _ _ _)
    (incident_absorb_nonneg e hτ0 hτ1 hw A) _ h

/-- The integrand of (41.9) as a state function. -/
private theorem incident_F_le (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [IsProbabilityMeasure e.shift] {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (κc q : ℝ) :
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hB1 : 0 ≤ 16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    have := mul_pos hβ hτ0
    positivity
  have hB2 : 0 ≤ (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det
  swap
  · have h1 : e.state w A y = 1 := by
      rw [incident_state_eq]; exact incident_scat_singular _ _ _ hinv
    simp only [h1, incident_site_one, mul_zero, Finset.sum_const_zero]
    positivity
  have hS := incident_state_unitary e hτ0.le hτ1.le hw A y hinv
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i
    unfold Experiment.copyMean
    split_ifs with hn
    · obtain ⟨hp0, hp1, hpp⟩ := incident_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      refine (incident_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := incident_site_nonneg (e.state w A y) i
    have h1 : (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) *
        siteEnergy (e.state w A y) i ≤ siteEnergy (e.state w A y) i := by
      split_ifs <;> simp [h0]
    rw [add_mul]
    exact add_le_add (hmu i) h1
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, ← transEnergy_eq_sum_siteEnergy, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  have := transEnergy_le hS
  nlinarith

/-- The transmission energy of a state is bounded. -/
private theorem incident_trans_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  refine ⟨Finset.sum_nonneg fun i _ => incident_site_nonneg _ i, ?_⟩
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (e.absorb w A) e.cc.E 0).det
  · exact transEnergy_le (incident_state_unitary e hτ0 hτ1 hw A y hinv)
  · have h1 : e.state w A y = 1 := by
      rw [incident_state_eq]; exact incident_scat_singular _ _ _ hinv
    rw [h1, transEnergy_eq_sum_siteEnergy]
    simp only [incident_site_one, Finset.sum_const_zero]
    positivity

end ExpState

section Meas

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix family with measurable entries is measurable. -/
private theorem incident_meas_det {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) : Measurable fun x => (M x).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a matrix family with measurable entries are measurable. -/
private theorem incident_meas_inv {M : α → Matrix ι ι ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : ι) : Measurable fun x => (M x)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (incident_meas_det hM).inv.mul (incident_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

end Meas

section ExpMeas

variable (e : Experiment)

/-- The entries of the argument are measurable in the sample and the shifts. -/
private theorem incident_arg_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      scatArg (physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab))
        (e.absorb p.1 A) e.cc.E 0 x x' := by
  simp only [scatArg, physHam, torusHam, Experiment.absorb, physAbsorb, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxx : x = x'
  · subst hxx
    simp only [ite_true]
    have hs : Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
        ∑ k, if (x, k) ∈ e.closed A then p.1.2 x * (p.2 ∘ e.lab) (x, k) else 0 :=
      Finset.measurable_sum _ fun k _ => by
        by_cases h : (x, k) ∈ e.closed A
        · simp only [h, ite_true, Function.comp_apply]; fun_prop
        · simp only [h, ite_false]; exact measurable_const
    refine Measurable.sub (Measurable.sub (Measurable.sub ?_ measurable_const) ?_)
      measurable_const
    · exact Complex.measurable_ofReal.comp ((measurable_const.add
        ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst))).add hs)
    · exact measurable_const.mul (Complex.measurable_ofReal.comp
        (((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul
          measurable_const))
  · simp only [hxx, ite_false]
    fun_prop

/-- The entries of the current inverse are measurable. -/
private theorem incident_resolvent_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 x x' :=
  incident_meas_inv (fun i j => incident_arg_meas e A i j) x x'

/-- The entries of the state are measurable. -/
private theorem incident_state_meas (A : Finset (Fin e.m)) (x x' : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 x x' := by
  have h : ∀ p : e.Sample × (Fin e.m → ℝ), e.state p.1 A p.2 x x' =
      (1 : Matrix (Site e.N) (Site e.N) ℂ) x x' + 2 * Complex.I *
        ((Real.sqrt (e.absorb p.1 A x) : ℝ) : ℂ) * e.resolvent p.1 A p.2 x x' *
          ((Real.sqrt (e.absorb p.1 A x') : ℝ) : ℂ) := fun p => by
    rw [incident_resolvent_eq, incident_state_eq, ← incident_scat_sub_one, Matrix.sub_apply]
    ring
  simp only [h]
  have ha : ∀ z, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ((Real.sqrt (e.absorb p.1 A z) : ℝ) : ℂ) := fun z => by
    simp only [Experiment.absorb, physAbsorb]
    exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (((measurable_pi_apply z).comp (measurable_snd.comp measurable_fst)).mul measurable_const))
  exact measurable_const.add (((measurable_const.mul (ha x)).mul
    (incident_resolvent_meas e A x x')).mul (ha x'))

/-- The site energies of the state are measurable. -/
private theorem incident_site_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  simp only [incident_site_eq, Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((incident_state_meas e A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The transmission energy of the state is measurable. -/
private theorem incident_trans_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp only [transEnergy_eq_sum_siteEnergy]
  exact Finset.measurable_sum _ fun i _ => incident_site_meas e A i

/-- The mean update coefficients are measurable. -/
private theorem incident_copyMean_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
  have := incident_shift_finite e
  unfold Experiment.copyMean
  split_ifs
  · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
    exact measurable_const.add (measurable_const.mul
      ((incident_state_meas e A i i).sub measurable_const))
  · exact measurable_const

/-- The integrand of (41.9) is measurable. -/
private theorem incident_F_meas (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (incident_site_meas e A i)
  refine (incident_copyMean_meas e A i).norm.add (Measurable.ite ?_ measurable_const
    measurable_const)
  exact measurableSet_le (measurable_const.mul (incident_resolvent_meas e A i i).norm)
    measurable_const

/-- The part `Σ_i |μ_i| d_i` of the integrand of (41.9) is measurable. -/
private theorem incident_R_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, ‖e.copyMean p.1 A p.2 i‖ * siteEnergy (e.state p.1 A p.2) i :=
  Finset.measurable_sum _ fun i _ =>
    (incident_copyMean_meas e A i).norm.mul (incident_site_meas e A i)

end ExpMeas

/-! ### The generator of the energy on the experiment -/

section Generator

variable (e : Experiment)

/-- The open copy labels counted by site: `Σ_{a ∉ A} f(i(a)) = Σ_i n_i f(i)`. -/
private theorem incident_fiber_sum (A : Finset (Fin e.m)) (f : Site e.N → ℝ) :
    ∑ a ∈ Aᶜ, f (e.lab.symm a).1 = ∑ i, (openCount (e.closed A) i : ℝ) * f i := by
  have hmem : ∀ c : e.Lab, c ∈ e.closed A ↔ e.lab c ∈ A := fun c => by
    simp [Experiment.closed, Finset.mem_map_equiv]
  have hc : Aᶜ = Finset.univ.filter fun a => a ∉ A := by ext; simp
  rw [hc, Finset.sum_filter, ← e.lab.sum_comp]
  simp only [Equiv.symm_apply_apply, ← hmem]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun a _ => show f (i, a).1 = f i from rfl),
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The generator bound at a sample with nonnegative strengths: summed over the open copies,
the mean energy change of one closure is at most `4 Σ_i |μ_i| d_i` (Section 37.2.3). -/
private theorem incident_gen_pt (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    [IsProbabilityMeasure e.shift] {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    ∑ a ∈ Aᶜ, (∫ z, transEnergy (e.state w (insert a A) (Function.update y a z)) ∂e.shift -
        transEnergy (e.state w A y)) ≤
      4 * ∑ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i := by
  set f : Site e.N → ℝ := fun i => 4 * ‖e.copyMean w A y i‖ * copyP e.τ (e.closed A) i *
    siteEnergy (e.state w A y) i with hf
  have hstep : ∀ a ∈ Aᶜ, (∫ z, transEnergy (e.state w (insert a A) (Function.update y a z))
      ∂e.shift - transEnergy (e.state w A y)) ≤ f (e.lab.symm a).1 := by
    intro a ha
    rw [Finset.mem_compl] at ha
    rcases hc : e.lab.symm a with ⟨i, k₀⟩
    have hca : (i, k₀) ∉ e.closed A := by
      simp only [Experiment.closed, Finset.mem_map_equiv, Equiv.symm_symm]
      rw [← hc, Equiv.apply_symm_apply]; exact ha
    have hins : e.closed (insert a A) = insert (i, k₀) (e.closed A) := by
      simp only [Experiment.closed, Finset.map_insert, Equiv.coe_toEmbedding, hc]
    have hupd : ∀ z, (Function.update y a z) ∘ e.lab =
        Function.update (y ∘ e.lab) (i, k₀) z := fun z => by
      rw [Function.update_comp_equiv, hc]
    have hn : 0 < openCount (e.closed A) i := by
      unfold openCount
      exact Finset.card_pos.2 ⟨k₀, by simp [hca]⟩
    have key := incident_close_le (incident_torusHam_transpose w.1) hw hτ0 hτ1 hncp hca
      (y ∘ e.lab) e.cc.E e.shift
    have hst : ∀ z, e.state w (insert a A) (Function.update y a z) =
        physCopyState (torusHam e.N w.1) w.2 e.τ (insert (i, k₀) (e.closed A))
          (Function.update (y ∘ e.lab) (i, k₀) z) e.cc.E := fun z => by
      rw [Experiment.state, hins, hupd]
    simp only [hst]
    have hmean : e.copyMean w A y i = closeMean e.shift (copyBeta e.τ e.ncp)
        (1 + (copyP e.τ (e.closed A) i : ℂ) * (e.state w A y - 1) i i) := by
      simp only [Experiment.copyMean, hn, ↓reduceIte]
    simp only [hf, hmean]
    exact key
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [incident_fiber_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [hf]
  have hd := incident_site_nonneg (e.state w A y) i
  have hω : (openCount (e.closed A) i : ℝ) * copyP e.τ (e.closed A) i ≤ 1 := by
    have hβ : 0 ≤ copyBeta e.τ e.ncp := incident_beta_nonneg hτ1.le
    have hn := Nat.cast_nonneg (α := ℝ) (openCount (e.closed A) i)
    have ht : 0 < copyT e.τ (e.closed A) i := by
      have := mul_nonneg hβ hn
      unfold copyT; linarith
    unfold copyP
    rw [mul_div_assoc', div_le_one ht]
    unfold copyT
    linarith
  have h0 : 0 ≤ 4 * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hd
  calc (openCount (e.closed A) i : ℝ) * (4 * ‖e.copyMean w A y i‖ *
        copyP e.τ (e.closed A) i * siteEnergy (e.state w A y) i)
      = ((openCount (e.closed A) i : ℝ) * copyP e.τ (e.closed A) i) *
          (4 * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) := by ring
    _ ≤ 1 * (4 * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) :=
        mul_le_mul_of_nonneg_right hω h0
    _ = 4 * (‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) := by ring

end Generator

/-! ### Exchanging the sample and the shifts -/

section Fubini

variable (e : Experiment)

/-- A bounded state function is integrable in the sample. -/
private theorem incident_int_w {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B) (y : Fin e.m → ℝ) :
    Integrable (fun w => G w y) e.law := by
  have := incident_law_finite e
  refine Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    B ?_
  filter_upwards [incident_law_good e] with w hw
  rw [Real.norm_eq_abs]; exact hb w hw y

/-- A bounded state function is integrable on the product with a finite law of the shifts. -/
private theorem incident_int_prod {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B)
    (μ : Measure (Fin e.m → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) (e.law.prod μ) := by
  have := incident_law_finite e
  refine Integrable.of_bound hm.aestronglyMeasurable B ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (incident_law_good e)] with p hp
  rw [Real.norm_eq_abs]; exact hb p.1 hp p.2

/-- The sample average of a bounded state function is measurable in the shifts. -/
private theorem incident_meas_y {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) :
    Measurable fun y => ∫ w, G w y ∂e.law := by
  have := incident_law_finite e
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := e.law)).measurable

/-- The sample average of a bounded state function is bounded. -/
private theorem incident_abs_int {G : e.Sample → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y, |G w y| ≤ B) (y : Fin e.m → ℝ) :
    |∫ w, G w y ∂e.law| ≤ B * e.law.real Set.univ := by
  have := incident_law_finite e
  have h := norm_integral_le_of_norm_le_const (μ := e.law) (C := B) (f := fun w => G w y)
    (by filter_upwards [incident_law_good e] with w hw; rw [Real.norm_eq_abs]; exact hb w hw y)
  rwa [Real.norm_eq_abs] at h

/-- The real-time mean of a bounded state function is the mixture of its sample average. -/
private theorem incident_mean_eq [IsProbabilityMeasure e.shift]
    (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ)
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |G w A y| ≤ B) (s : ℝ) :
    e.mean G s = clockMix (fun _ => e.shift) (fun A y => ∫ w, G w A y ∂e.law) s := by
  have := incident_law_finite e
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold Experiment.mean clockMix
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_integral_swap (f := fun w y => G w A y)
      (incident_int_prod e (hm A) (fun w hw y => hb w hw A y) _)
  · intro A _
    refine Integrable.const_mul ?_ _
    exact (incident_int_prod e (hm A) (fun w hw y => hb w hw A y)
      (stateLaw (fun _ => e.shift) A)).integral_prod_left

/-- The mixture is monotone in bounded measurable state functions at times `s ≥ 0`. -/
private theorem incident_clockMix_mono [IsProbabilityMeasure e.shift]
    {D R : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hDm : ∀ A, Measurable (D A))
    (hRm : ∀ A, Measurable (R A)) {B : ℝ} (hDb : ∀ A y, |D A y| ≤ B)
    (hRb : ∀ A y, |R A y| ≤ B) (hle : ∀ A y, R A y ≤ D A y) {s : ℝ} (hs : 0 ≤ s) :
    clockMix (fun _ => e.shift) R s ≤ clockMix (fun _ => e.shift) D s := by
  have hν : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => inferInstance
  unfold clockMix
  refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ ?_
  · refine integral_mono ?_ ?_ (hle A)
    · exact Integrable.of_bound (hRm A).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hRb A y)
    · exact Integrable.of_bound (hDm A).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hDb A y)
  · unfold clockWeight
    have : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
      linarith
    positivity

end Fubini

/-! ### Almost sure invertibility of the principal blocks -/

section Good

open Anderson2D.Comparison

variable {N : ℕ} [NeZero N]

/-- `Ĥ − E` is symmetric. -/
private theorem incident_shifted_symm (V : Site N → ℝ) (E : ℝ) :
    (torusHam N V - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = torusHam N V - E • 1 := by
  rw [Matrix.transpose_sub, incident_torusHam_transpose, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- A principal block of `Ĥ − E` on any set of sites is invertible for a good potential. -/
private theorem incident_good_sub {E : ℝ} {V : Site N → ℝ} (hV : angularTorus_Good E V)
    (p : Site N → Prop) [DecidablePred p] :
    IsUnit ((torusHam N V - E • (1 : Matrix (Site N) (Site N) ℝ)).submatrix
      (Subtype.val : {x // p x} → Site N) Subtype.val).det := by
  have h := hV (Finset.univ.filter p)
  rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight
    (p := fun x => x ∈ Finset.univ.filter p) (q := p) (fun x => by simp))]
  convert h using 2
  ext x x'
  rfl

/-- A real symmetric invertible matrix plus `−i` times a nonnegative diagonal is invertible. -/
private theorem incident_nullvec {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι ι ℝ}
    (hRs : Rᵀ = R) (hR : IsUnit R.det) {a : ι → ℝ} (ha : ∀ x, 0 ≤ a x) :
    IsUnit (R.map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ)))).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : (star v ⬝ᵥ ((R.map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ)))) *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, incident_realForm_im R hRs,
    incident_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset ι), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1
  have hkv : ∀ x, -(Complex.I * (a x : ℂ)) * v x = 0 := fun x => by
    rcases mul_eq_zero.1 (hterm x (Finset.mem_univ x)) with h | h
    · have : a x = 0 := by linarith
      rw [this]; simp
    · have : v x = 0 := by simpa using h
      rw [this, mul_zero]
  have hRv : R.map (fun t : ℝ => (t : ℂ)) *ᵥ v = 0 := by
    have hd : Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) *ᵥ v = 0 := by
      ext x
      rw [Matrix.mulVec_diagonal]
      exact hkv x
    rw [Matrix.add_mulVec, hd, add_zero] at hMv
    exact hMv
  have hdet : (R.map (fun t : ℝ => (t : ℂ))).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, hRv⟩
  have hmap := RingHom.map_det Complex.ofRealHom R
  have h2 : (R.det : ℂ) = 0 := by
    rw [show (R.det : ℂ) = Complex.ofRealHom R.det from rfl, hmap]
    exact hdet
  exact hR.ne_zero (by exact_mod_cast h2)

/-- For a good potential, every principal block of the scattering argument with strengths
`a ≥ 0` is invertible, on any set of sites where the potential agrees with the good one. -/
private theorem incident_good_block {E : ℝ} {V V' : Site N → ℝ} (hV : angularTorus_Good E V)
    (p : Site N → Prop) [DecidablePred p] (hVV : ∀ x, p x → V' x = V x) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) :
    IsUnit ((scatArg (torusHam N V') a E 0).submatrix (Subtype.val : {x // p x} → Site N)
      Subtype.val).det := by
  have hT : (torusHam N V' - E • (1 : Matrix (Site N) (Site N) ℝ)).submatrix
      (Subtype.val : {x // p x} → Site N) (Subtype.val : {x // p x} → Site N) =
      (torusHam N V - E • (1 : Matrix (Site N) (Site N) ℝ)).submatrix
        (Subtype.val : {x // p x} → Site N) (Subtype.val : {x // p x} → Site N) := by
    ext x x'
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, torusHam, Matrix.add_apply,
      Matrix.diagonal_apply, Subtype.val_inj]
    split_ifs with h
    · subst h; rw [hVV _ x.property]
    · rfl
  have hsplit : (scatArg (torusHam N V') a E 0).submatrix (Subtype.val : {x // p x} → Site N)
      (Subtype.val : {x // p x} → Site N) =
      ((torusHam N V - E • (1 : Matrix (Site N) (Site N) ℝ)).submatrix
        (Subtype.val : {x // p x} → Site N) (Subtype.val : {x // p x} → Site N)).map
          (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x : {x // p x} => -(Complex.I * (a x : ℂ))) := by
    rw [← hT, incident_scatArg_split]
    ext x x'
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Subtype.val_inj]
  rw [hsplit]
  refine incident_nullvec ?_ (incident_good_sub hV p) (fun x => ha x)
  rw [Matrix.transpose_submatrix, incident_shifted_symm]

/-- Good potentials have full Lebesgue measure. -/
private theorem incident_good_ae (E : ℝ) :
    ∀ᵐ V ∂(volume : Measure (Site N → ℝ)), angularTorus_Good E V := by
  unfold angularTorus_Good
  rw [ae_all_iff]
  intro S
  rw [ae_iff]
  let Z : Set (S → ℝ) := {ω | ((((hopping N).map Complex.re - E • 1).submatrix
      (fun x : S => (x : Site N)) (fun x : S => (x : Site N))).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal fun x => (((1 : ℝ) * ω x : ℝ) : ℂ)).det = 0}
  have hZ : volume Z = 0 := finite_volume_det_eq_zero _ one_ne_zero
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : Site N => ℝ) (fun x => x ∈ S)
  refine measure_mono_null ?_ (show volume
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site N => ℝ) (fun x => x ∈ S)) ⁻¹'
      (Z ×ˢ Set.univ)) = 0 by
    rw [hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
    convert mul_eq_zero_of_left hZ _)
  intro V hV
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hV
  show _ = 0
  have hmap := RingHom.map_det Complex.ofRealHom ((torusHam N V - E • 1).submatrix
    (fun x : S => (x : Site N)) (fun x : S => (x : Site N)))
  have he : (((hopping N).map Complex.re - E • 1).submatrix
      (fun x : S => (x : Site N)) (fun x : S => (x : Site N))).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => (((1 : ℝ) *
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site N => ℝ) (fun x => x ∈ S) V).1 x :
          ℝ) : ℂ)) =
      Complex.ofRealHom.mapMatrix ((torusHam N V - E • 1).submatrix
        (fun x : S => (x : Site N)) (fun x : S => (x : Site N))) := by
    ext x x'
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, torusHam, Matrix.add_apply, one_mul,
      Subtype.val_inj]
    split_ifs <;> simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]; ring
  rw [he, ← hmap, hV, map_zero]

/-- Translates of good potentials have full Lebesgue measure. -/
private theorem incident_good_ae_add (E : ℝ) (c : Site N → ℝ) :
    ∀ᵐ V ∂(volume : Measure (Site N → ℝ)), angularTorus_Good E (V + c) :=
  (measurePreserving_add_right (volume : Measure (Site N → ℝ)) c).quasiMeasurePreserving.ae
    (incident_good_ae E)

/-- The good potentials form a measurable set. -/
private theorem incident_good_meas (E : ℝ) :
    MeasurableSet {V : Site N → ℝ | angularTorus_Good E V} := by
  unfold angularTorus_Good
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun S => ?_
  simp only [isUnit_iff_ne_zero]
  refine (measurableSet_eq_fun ?_ measurable_const).compl
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun i _ => ?_).const_mul _
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, torusHam, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> fun_prop

end Good

/-! ### Scaling of the shift law -/

section Scaling

variable {χ : ℝ → ℝ}

/-- `ρ_{σβ}(σu) = σ⁻¹ ρ_β(u)` for the Cauchy density. -/
private theorem incident_cauchyPDF_scale {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (u : ℝ) :
    cauchyPDFReal 0 (σ * β).toNNReal (σ * u) = σ⁻¹ * cauchyPDFReal 0 β.toNNReal u := by
  rw [cauchyPDFReal, cauchyPDFReal, Real.coe_toNNReal _ (mul_pos hσ hβ).le,
    Real.coe_toNNReal _ hβ.le]
  have h1 : 0 < u ^ 2 + β ^ 2 := by positivity
  field_simp
  ring

/-- The unnormalized shift law at scale `σβ` and cutoff `A` integrates `g` as the one at scale `β`
and cutoff `A/σ` integrates `g(σ ·)`. -/
private theorem incident_lintegral_scale (hχ : IsShiftCutoff χ) {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (A : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂((cauchyMeasure 0 (σ * β).toNNReal).withDensity
        fun y => ENNReal.ofReal (χ (y / A))) =
      ∫⁻ u, g (σ * u) ∂((cauchyMeasure 0 β.toNNReal).withDensity
        fun y => ENNReal.ofReal (χ (y / (A / σ)))) := by
  have hb1 : (σ * β).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; exact mul_pos hσ hβ
  have hb2 : β.toNNReal ≠ 0 := by rw [Ne, Real.toNNReal_eq_zero, not_le]; exact hβ
  obtain ⟨K, hK⟩ := hχ.2.1
  have hχm : ∀ A' : ℝ, Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A')) := fun A' =>
    ENNReal.measurable_ofReal.comp (hK.continuous.measurable.comp (measurable_id.div_const A'))
  have hσm : Measurable fun u : ℝ => σ * u := measurable_id.const_mul σ
  have hgσ : Measurable fun u => g (σ * u) := hg.comp hσm
  rw [lintegral_withDensity_eq_lintegral_mul _ (hχm A) hg,
    lintegral_withDensity_eq_lintegral_mul _ (hχm (A / σ)) hgσ,
    cauchyMeasure_of_scale_ne_zero 0 hb1, cauchyMeasure_of_scale_ne_zero 0 hb2,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 _) ((hχm A).mul hg),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cauchyPDF 0 _) ((hχm (A / σ)).mul hgσ)]
  set F : ℝ → ℝ≥0∞ := cauchyPDF 0 (σ * β).toNNReal *
    ((fun y => ENNReal.ofReal (χ (y / A))) * g) with hF
  have hFm : Measurable F := (measurable_cauchyPDF 0 _).mul ((hχm A).mul hg)
  have hsub : ∫⁻ u, F (σ * u) = ENNReal.ofReal σ⁻¹ * ∫⁻ y, F y := by
    rw [← lintegral_map hFm hσm, Real.map_volume_mul_left hσ.ne', lintegral_smul_measure,
      abs_of_pos (inv_pos.2 hσ), smul_eq_mul]
  have hpt : ∀ u, F (σ * u) = ENNReal.ofReal σ⁻¹ * (cauchyPDF 0 β.toNNReal u *
      (ENNReal.ofReal (χ (u / (A / σ))) * g (σ * u))) := by
    intro u
    simp only [hF, Pi.mul_apply, cauchyPDF_def, incident_cauchyPDF_scale hσ hβ,
      ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
    rw [show σ * u / A = u / (A / σ) by field_simp]
    ring
  have hFσ : ∫⁻ y, F y = ENNReal.ofReal σ * ∫⁻ u, F (σ * u) := by
    rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne',
      ENNReal.ofReal_one, one_mul]
  change ∫⁻ y, F y = _
  rw [hFσ]
  simp_rw [hpt]
  have hm2 : Measurable fun u => cauchyPDF 0 β.toNNReal u *
      (ENNReal.ofReal (χ (u / (A / σ))) * g (σ * u)) :=
    (measurable_cauchyPDF 0 _).mul ((hχm _).mul hgσ)
  rw [lintegral_const_mul _ hm2,
    ← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one,
    one_mul]
  rfl

/-- The law `ν_{σβ}` with cutoff `A` is the image of `ν_β` with cutoff `A/σ` under `u ↦ σu`. -/
private theorem incident_shiftLaw_scale (hχ : IsShiftCutoff χ) {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (A : ℝ) :
    shiftLaw χ A (σ * β).toNNReal = (shiftLaw χ (A / σ) β.toNNReal).map (fun u => σ * u) := by
  have hσm : Measurable fun u : ℝ => σ * u := measurable_id.const_mul σ
  have hμ : ∀ s : Set ℝ, MeasurableSet s →
      ((cauchyMeasure 0 (σ * β).toNNReal).withDensity fun y => ENNReal.ofReal (χ (y / A))) s =
      ((cauchyMeasure 0 β.toNNReal).withDensity fun y => ENNReal.ofReal (χ (y / (A / σ))))
        ((fun u => σ * u) ⁻¹' s) := by
    intro s hs
    have h := incident_lintegral_scale hχ hσ hβ A (g := s.indicator 1)
      (measurable_one.indicator hs)
    have h2 : (fun u => s.indicator (1 : ℝ → ℝ≥0∞) (σ * u)) =
        ((fun u => σ * u) ⁻¹' s).indicator 1 := by
      funext u
      rfl
    rw [h2, lintegral_indicator_one hs, lintegral_indicator_one (hσm hs)] at h
    exact h
  unfold shiftLaw
  ext s hs
  rw [Measure.map_apply hσm hs, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    hμ s hs,
    hμ Set.univ MeasurableSet.univ, Set.preimage_univ]

/-- The mean update coefficient is invariant under the scaling `(β, A) ↦ (σβ, σA)` of the
shift law. -/
private theorem incident_closeMean_scale (hχ : IsShiftCutoff χ) {σ β : ℝ} (hσ : 0 < σ)
    (hβ : 0 < β) (A : ℝ) (b : ℂ) :
    closeMean (shiftLaw χ A (σ * β).toNNReal) (σ * β) b =
      closeMean (shiftLaw χ (A / σ) β.toNNReal) β b := by
  unfold closeMean
  split_ifs
  · rfl
  have hemb : MeasurableEmbedding (fun u : ℝ => σ * u) :=
    (MeasurableEquiv.mulLeft₀ σ hσ.ne').measurableEmbedding
  rw [incident_shiftLaw_scale hχ hσ hβ A, hemb.integral_map]
  congr 1
  funext u
  congr 1
  unfold closePhase
  have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  push_cast
  rw [show (σ : ℂ) * u + σ * β * Complex.I = σ * (u + β * Complex.I) by ring,
    show (σ : ℂ) * u - σ * β * Complex.I = σ * (u - β * Complex.I) by ring,
    mul_div_mul_left _ _ hσ']

end Scaling

/-! ### The cell of a candidate on the torus -/

section Embed

open Anderson2D.Comparison

/-- The plane points of the cell slots have both coordinates in `[-(10 L + 1), 10 L + 1]`. -/
private theorem incident_slotPlane_bound {L : ℕ} (hL : 1 ≤ L) (s : CellSlot L) :
    (-(10 * (L : ℤ) + 1) ≤ (slotPlane L s).1 ∧ (slotPlane L s).1 ≤ 10 * L + 1) ∧
      (-(10 * (L : ℤ) + 1) ≤ (slotPlane L s).2 ∧ (slotPlane L s).2 ≤ 10 * L + 1) := by
  have hcell : ∀ x : Plane, x ∈ cellSet L →
      (-(10 * (L : ℤ) + 1) ≤ x.1 ∧ x.1 ≤ 10 * L + 1) ∧
        (-(10 * (L : ℤ) + 1) ≤ x.2 ∧ x.2 ≤ 10 * L + 1) := by
    intro x hx
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  rcases s with _ | s | q
  · simp only [slotPlane, Prod.fst_zero, Prod.snd_zero]
    constructor <;> constructor <;> omega
  · exact hcell _ (Finset.mem_of_mem_erase s.property)
  · have hq : layerSite L q ∈ Set.range (layerSite L) := ⟨q, rfl⟩
    rw [(layerSite_spec L hL).2] at hq
    obtain ⟨-, x, hx, hadj⟩ := hq
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    simp only [planeAdj] at hadj
    change (-(10 * (L : ℤ) + 1) ≤ (layerSite L q).1 ∧ (layerSite L q).1 ≤ 10 * L + 1) ∧
      (-(10 * (L : ℤ) + 1) ≤ (layerSite L q).2 ∧ (layerSite L q).2 ≤ 10 * L + 1)
    omega

/-- The plane points of distinct cell slots are distinct. -/
private theorem incident_slotPlane_injective {L : ℕ} (hL : 1 ≤ L) :
    Function.Injective (slotPlane L) := by
  have h0 : (0 : Plane) ∈ cellSet L := by
    simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero]
    omega
  have hlay : ∀ q, slotPlane L (some (Sum.inr q)) ∉ cellSet L := fun q => by
    have hq : slotPlane L (some (Sum.inr q)) ∈ Set.range (layerSite L) := ⟨q, rfl⟩
    rw [(layerSite_spec L hL).2] at hq
    exact hq.1
  intro s s' h
  rcases s with _ | s | q <;> rcases s' with _ | s' | q'
  · rfl
  · exact absurd h.symm (Finset.ne_of_mem_erase s'.property)
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (Finset.ne_of_mem_erase s.property)
  · have : s = s' := Subtype.ext h
    rw [this]
  · exact absurd (h ▸ Finset.mem_of_mem_erase s.property) (hlay q')
  · exact absurd (h.symm ▸ h0) (hlay q)
  · exact absurd (h.symm ▸ Finset.mem_of_mem_erase s'.property) (hlay q)
  · have : q = q' := (layerSite_spec L hL).1 h
    rw [this]

/-- Two integers at distance less than `N` with equal residues are equal. -/
private theorem incident_int_eq {N : ℕ} {a b : ℤ} (h : |b - a| < N)
    (hab : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have hd : (N : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp hab
  have := Int.eq_zero_of_abs_lt_dvd hd h
  omega

variable {N L : ℕ} [NeZero N]

/-- On a torus of side `N ≥ 20 L + 4` the cell slots of a candidate are placed injectively. -/
private theorem incident_slot_injective (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N) :
    Function.Injective (angularTorus_slot N L o) := by
  intro s s' h
  simp only [angularTorus_slot, cellEmb] at h
  have h' := add_left_cancel h
  rw [Prod.mk.injEq] at h'
  have hb := incident_slotPlane_bound hL s
  have hb' := incident_slotPlane_bound hL s'
  have hN' : (20 * (L : ℤ) + 4) ≤ N := by exact_mod_cast hN
  refine incident_slotPlane_injective hL (Prod.ext ?_ ?_)
  · exact incident_int_eq (by rw [abs_lt]; constructor <;> omega) h'.1
  · exact incident_int_eq (by rw [abs_lt]; constructor <;> omega) h'.2

/-- The root slot is placed at the candidate. -/
private theorem incident_slot_none (o : Site N) : angularTorus_slot N L o none = o := by
  simp [angularTorus_slot, slotPlane, cellEmb]

/-- Every slot is placed on the cell of the candidate. -/
private theorem incident_slot_mem (o : Site N) (s : CellSlot L) :
    angularTorus_slot N L o s ∈ angularTorus_sites N L o :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The candidate lies on its cell. -/
private theorem incident_root_mem (o : Site N) : o ∈ angularTorus_sites N L o := by
  have := incident_slot_mem (L := L) o none
  rwa [incident_slot_none] at this

/-- The potential placed on the cell at a slot is the slot coordinate, shifted at the root. -/
private theorem incident_pot_slot (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    (y : CellCoord L) (d : ℝ) (s : CellSlot L) :
    angularTorus_pot N L o y d (angularTorus_slot N L o s) = rootShift L d y s := by
  have hinj := incident_slot_injective hL hN o
  unfold angularTorus_pot
  rw [Finset.sum_eq_single s (fun s' _ hs' => ite_eq_right_iff.2 fun h => absurd (hinj h) hs')
    (by simp)]
  simp

/-- No potential is placed outside the cell and its layer. -/
private theorem incident_pot_out (o : Site N) (y : CellCoord L) (d : ℝ) {x : Site N}
    (hx : x ∉ angularTorus_sites N L o) : angularTorus_pot N L o y d x = 0 := by
  unfold angularTorus_pot
  refine Finset.sum_eq_zero fun s _ => ite_eq_right_iff.2 fun h => ?_
  exact absurd (h ▸ incident_slot_mem o s) hx

/-- The scattering argument of a potential `V` and strengths `a` is the torus matrix with
exterior part `Ĥ_ext − E − i diag(a_ext)`, when `V` is the cell coordinate `y` (root shifted by
`d`) on the cell of `o`, `a` vanishes on the cell except at `o`, and `V_ext`, `a_ext` are `V`
and `a` with the cell and the root removed. -/
private theorem incident_mat_eq (hL : 1 ≤ L) (hN : 20 * L + 4 ≤ N) (o : Site N)
    {V a Vx ax : Site N → ℝ} (y : CellCoord L) (d α E : ℝ)
    (hV : ∀ s, V (angularTorus_slot N L o s) = rootShift L d y s)
    (ha : ∀ v ∈ angularTorus_sites N L o, v ≠ o → a v = 0) (hao : a o = α)
    (hVx : ∀ v, Vx v = if v ∈ angularTorus_sites N L o then 0 else V v)
    (hax : ∀ v, ax v = if v = o then 0 else a v) :
    scatArg (torusHam N V) a E 0 =
      angularTorus_mat N L o (angularTorus_portMat Vx ax E o 0) y d α := by
  ext v v'
  simp only [angularTorus_mat, angularTorus_portMat, angularTorus_portCoupling, scatArg, torusHam,
    Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero, zero_div, neg_zero, ite_self,
    Complex.ofReal_zero, add_zero, zero_mul, sub_zero]
  by_cases hvv : v = v'
  · subst hvv
    simp only [ite_true]
    by_cases hv : v ∈ angularTorus_sites N L o
    · have hVv : Vx v = 0 := by rw [hVx]; simp only [hv, ↓reduceIte]
      obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv
      have hpot : angularTorus_pot N L o y d v = V v := by
        rw [← hs, incident_pot_slot hL hN, hV s]
      rw [hpot, hVv, hax]
      by_cases hvo : v = o
      · subst hvo
        simp only [↓reduceIte, hao]
        push_cast
        ring
      · simp only [hvo, ↓reduceIte, ha v hv hvo]
        push_cast
        ring
    · have hvo : v ≠ o := fun h => hv (by rw [h]; exact incident_root_mem o)
      rw [incident_pot_out o y d hv, hVx, hax]
      simp only [hv, hvo, ↓reduceIte]
      push_cast
      ring
  · simp only [hvv, ite_false]
    ring

end Embed

/-! ### The cell of a candidate in the exposed law -/

section Exposed

open Anderson2D.Comparison

variable {N L P : ℕ} [NeZero N]

/-- One coordinate of two candidates whose cells meet. -/
private theorem incident_coord_eq (hPN : P ∣ N) (hLP : 20 * L + 3 < P) {a b c : ZMod N}
    {m m' : ℤ} (ha : P ∣ (a - c).val) (hb : P ∣ (b - c).val)
    (hm : -(10 * (L : ℤ) + 1) ≤ m ∧ m ≤ 10 * L + 1)
    (hm' : -(10 * (L : ℤ) + 1) ≤ m' ∧ m' ≤ 10 * L + 1)
    (hab : a + (m : ZMod N) = b + (m' : ZMod N)) : a = b ∧ m = m' := by
  have hP0 : NeZero P := ⟨by omega⟩
  let φ := ZMod.castHom hPN (ZMod P)
  have hzero : ∀ x : ZMod N, P ∣ x.val → φ x = 0 := fun x hx => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, (ZMod.natCast_eq_zero_iff _ _).2 hx]
  have h1 := hzero _ ha
  have h2 := hzero _ hb
  rw [map_sub, sub_eq_zero] at h1 h2
  have h3 := congrArg φ hab
  rw [map_add, map_add, map_intCast, map_intCast, h1, h2] at h3
  have h4 : (m : ZMod P) = (m' : ZMod P) := add_left_cancel h3
  have hLP' : 20 * (L : ℤ) + 3 < P := by exact_mod_cast hLP
  have hmm : m = m' := incident_int_eq (N := P) (by rw [abs_lt]; constructor <;> omega) h4
  subst hmm
  exact ⟨add_right_cancel hab, rfl⟩

/-- Two candidates whose cells share a site coincide, and so do the two cell points, for
`P ∣ N` and `20 L + 3 < P`. -/
private theorem incident_cand_eq (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P)
    {c₀ p o : Site N} (hp : p ∈ candSet N P c₀) (ho : o ∈ candSet N P c₀) {u u' : CellSlot L ⊕ Unit}
    (h : cellEmb N p (Sum.elim (slotPlane L) (fun _ => 0) u) =
      cellEmb N o (Sum.elim (slotPlane L) (fun _ => 0) u')) :
    p = o ∧ Sum.elim (slotPlane L) (fun _ => 0) u = Sum.elim (slotPlane L) (fun _ => 0) u' := by
  have hbox : ∀ v : CellSlot L ⊕ Unit,
      (-(10 * (L : ℤ) + 1) ≤ (Sum.elim (slotPlane L) (fun _ => (0 : Plane)) v).1 ∧
        (Sum.elim (slotPlane L) (fun _ => (0 : Plane)) v).1 ≤ 10 * L + 1) ∧
      (-(10 * (L : ℤ) + 1) ≤ (Sum.elim (slotPlane L) (fun _ => (0 : Plane)) v).2 ∧
        (Sum.elim (slotPlane L) (fun _ => (0 : Plane)) v).2 ≤ 10 * L + 1) := by
    rintro (s | _)
    · exact incident_slotPlane_bound hL s
    · simp only [Sum.elim_inr, Prod.fst_zero, Prod.snd_zero]
      omega
  simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ho
  simp only [cellEmb, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
  obtain ⟨e1, f1⟩ := incident_coord_eq hPN hLP hp.1 ho.1 (hbox u).1 (hbox u').1 h.1
  obtain ⟨e2, f2⟩ := incident_coord_eq hPN hLP hp.2 ho.2 (hbox u).2 (hbox u').2 h.2
  exact ⟨Prod.ext e1 e2, Prod.ext f1 f2⟩

/-- The potential of the exposed law at a slot of the cell of a candidate: the cell coordinate,
plus the used shift at a marked root. -/
private theorem incident_exposed_slot (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P)
    (c₀ : Site N) (σ : ℝ) (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) (s : CellSlot L) :
    (exposedMap N L P c₀ σ w).1 (cellEmb N o (slotPlane L s)) =
      (w.1 o).1.2 s + (if s = none ∧ (w.1 o).1.1 = true then (w.1 o).2.2 else 0) := by
  have hex : ∃ p : candSet N P c₀ × CellSlot L,
      cellEmb N (p.1 : Site N) (slotPlane L p.2) = cellEmb N o (slotPlane L s) := ⟨(o, s), rfl⟩
  obtain ⟨h1, h2⟩ := incident_cand_eq (u := Sum.inl hex.choose.2) (u' := Sum.inl s) hL hPN hLP
    hex.choose.1.property o.property hex.choose_spec
  have e1 : hex.choose.1 = o := Subtype.ext h1
  have e2 : hex.choose.2 = s := incident_slotPlane_injective hL h2
  simp only [exposedMap, dite_eq_left hex]
  rw [e1, e2]

/-- The potential of the exposed law off the cell of a candidate does not depend on that
candidate's cell. -/
private theorem incident_exposed_off (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) (c : (Bool × CellCoord L) × (ℝ × ℝ)) {x : Site N}
    (hx : x ∉ angularTorus_sites N L o) :
    (exposedMap N L P c₀ σ (Function.update w.1 o c, w.2)).1 x = (exposedMap N L P c₀ σ w).1 x := by
  by_cases h : ∃ p : candSet N P c₀ × CellSlot L, cellEmb N (p.1 : Site N) (slotPlane L p.2) = x
  · have hne : h.choose.1 ≠ o := by
      intro he
      apply hx
      have hs := h.choose_spec
      rw [he] at hs
      exact Finset.mem_image.2 ⟨h.choose.2, Finset.mem_univ _, hs⟩
    simp only [exposedMap, dite_eq_left h, Function.update_of_ne hne]
  · simp only [exposedMap, dite_eq_right h]

/-- The strength of the exposed law at a candidate: `σ t` on the marked branch, `0` otherwise. -/
private theorem incident_exposed_str (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) :
    (exposedMap N L P c₀ σ w).2 o = if (w.1 o).1.1 = true then σ * (w.1 o).2.1 else 0 := by
  simp only [exposedMap, dite_eq_left o.property]

/-- The strength of the exposed law away from a candidate does not depend on its cell. -/
private theorem incident_exposed_str_off (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ))
    (o : candSet N P c₀) (c : (Bool × CellCoord L) × (ℝ × ℝ)) {x : Site N} (hx : x ≠ o) :
    (exposedMap N L P c₀ σ (Function.update w.1 o c, w.2)).2 x = (exposedMap N L P c₀ σ w).2 x := by
  by_cases h : x ∈ candSet N P c₀
  · have hne : (⟨x, h⟩ : candSet N P c₀) ≠ o := fun he => hx (congrArg Subtype.val he)
    simp only [exposedMap, dite_eq_left h, Function.update_of_ne hne]
  · simp only [exposedMap, dite_eq_right h]

/-- The strength of the exposed law vanishes off the candidates. -/
private theorem incident_exposed_str_nc (c₀ : Site N) (σ : ℝ)
    (w : (candSet N P c₀ → (Bool × CellCoord L) × (ℝ × ℝ)) × (Site N → ℝ)) {x : Site N}
    (hx : x ∉ candSet N P c₀) : (exposedMap N L P c₀ σ w).2 x = 0 := by
  simp only [exposedMap, dite_eq_right hx]

/-- A site of the cell of a candidate other than the candidate is not a candidate. -/
private theorem incident_sites_not_cand (hL : 1 ≤ L) (hPN : P ∣ N) (hLP : 20 * L + 3 < P)
    {c₀ o : Site N} (ho : o ∈ candSet N P c₀) {x : Site N} (hx : x ∈ angularTorus_sites N L o)
    (hxo : x ≠ o) : x ∉ candSet N P c₀ := by
  intro hc
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hx
  have h0 : cellEmb N x 0 = x := by simp [cellEmb]
  have := (incident_cand_eq (u := Sum.inr ()) (u' := Sum.inl s) hL hPN hLP hc ho
    (h0.trans hs.symm)).1
  exact hxo this

/-- The exterior matrix agrees with `Adj − E` on every entry touching the cell when the exterior
potential and strengths vanish there. -/
private theorem incident_hQ {o : Site N} {Vx ax : Site N → ℝ} (E : ℝ)
    (hV : ∀ v ∈ angularTorus_sites N L o, Vx v = 0) (ha : ∀ v ∈ angularTorus_sites N L o, ax v = 0) :
    ∀ x y, (x ∈ angularTorus_sites N L o ∨ y ∈ angularTorus_sites N L o) →
      angularTorus_portMat Vx ax E o 0 x y = hopping N x y - if x = y then (E : ℂ) else 0 := by
  intro x y hxy
  have hre : (((hopping N x y).re : ℝ) : ℂ) = hopping N x y := by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp
  simp only [angularTorus_portMat, angularTorus_portCoupling, scatArg, torusHam,
    Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero, zero_div, neg_zero, ite_self,
    add_zero, sub_zero, Complex.ofReal_add, hre]
  by_cases h : x = y
  · subst h
    have hx : x ∈ angularTorus_sites N L o := hxy.elim id id
    simp only [↓reduceIte, hV x hx, ha x hx, Complex.ofReal_zero, mul_one, mul_zero, add_zero,
      sub_zero]
  · simp only [h, ↓reduceIte, Complex.ofReal_zero, add_zero, mul_zero, sub_zero]

end Exposed

/-! ### The experiment seen from one candidate -/

section ExpSplit

open Anderson2D.Comparison

variable (e : Experiment)

/-- The cells with their statuses and the streets of the experiment. -/
abbrev incident_Ext : Type :=
  (candSet e.N (candPeriod e.M) e.c₀ → (Bool × CellCoord (cellSide e.M)) × (ℝ × ℝ)) ×
    (Site e.N → ℝ)

/-- The sample placed from cells and streets. -/
abbrev incident_smp (X : incident_Ext e) : e.Sample :=
  exposedMap e.N (cellSide e.M) (candPeriod e.M) e.c₀ (markProb e.M) X

/-- The sample with the cell of `o` marked, with coordinates `z` and status `(1, 0)`. -/
abbrev incident_mk (X : incident_Ext e) (o : candSet e.N (candPeriod e.M) e.c₀)
    (z : CellCoord (cellSide e.M)) : e.Sample :=
  incident_smp e (Function.update X.1 o ((true, z), (1, 0)), X.2)

/-- The closed copy labels at `o`. -/
def incident_sAt (A : Finset (Fin e.m)) (o : Site e.N) : Finset (Fin e.m) :=
  (Finset.univ.filter fun k : Fin e.ncp => (o, k) ∈ e.closed A).map
    ⟨fun k => e.lab (o, k), fun k k' h => by
      have := e.lab.injective h
      simpa using this⟩

/-- The potential after the closures `A` with shifts `y`. -/
def incident_Vtot (A : Finset (Fin e.m)) (w : e.Sample) (y : Fin e.m → ℝ) :
    Site e.N → ℝ :=
  fun v => w.1 v + ∑ k, if (v, k) ∈ e.closed A then w.2 v * y (e.lab (v, k)) else 0

/-- The potential outside the cell of `o`, zero on the cell. -/
def incident_Vx (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (y : Fin e.m → ℝ) : Site e.N → ℝ :=
  fun v => if v ∈ angularTorus_sites e.N (cellSide e.M) o then 0 else
    incident_Vtot e A (incident_smp e X) y v

/-- The strengths with the one at `o` removed. -/
def incident_ax (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e) :
    Site e.N → ℝ :=
  fun v => if v = o then 0 else e.absorb (incident_smp e X) A v

/-- The Hamiltonian after the closures is the torus Hamiltonian of the shifted potential. -/
private theorem incident_physHam_eq (A : Finset (Fin e.m)) (w : e.Sample) (y : Fin e.m → ℝ) :
    physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab) =
      torusHam e.N (incident_Vtot e A w y) := by
  unfold physHam torusHam incident_Vtot
  rw [add_assoc, ← Matrix.diagonal_add]
  rfl

/-- The used shift at `o` is the sum over the closed labels at `o`. -/
private theorem incident_sAt_sum (A : Finset (Fin e.m)) (o : Site e.N) (y : Fin e.m → ℝ) :
    ∑ k, (if (o, k) ∈ e.closed A then y (e.lab (o, k)) else 0) =
      ∑ a ∈ incident_sAt e A o, y a := by
  rw [incident_sAt, Finset.sum_map, Finset.sum_filter]
  rfl

/-- The labels at another site are not closed labels at `o`. -/
private theorem incident_sAt_off (A : Finset (Fin e.m)) {o v : Site e.N} (hv : v ≠ o)
    (k : Fin e.ncp) : e.lab (v, k) ∉ incident_sAt e A o := by
  simp only [incident_sAt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    not_exists, not_and]
  intro k' _ h
  have := e.lab.injective h
  simp only [Prod.mk.injEq] at this
  exact hv this.1.symm

/-- The closed labels at `o` are closed. -/
private theorem incident_sAt_sub (A : Finset (Fin e.m)) (o : Site e.N) :
    incident_sAt e A o ⊆ A := by
  intro a ha
  simp only [incident_sAt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  show e.lab (o, k) ∈ A
  simpa [Experiment.closed, Finset.mem_map_equiv] using hk

/-- There are at most `n_cp` closed labels at `o`. -/
private theorem incident_sAt_card (A : Finset (Fin e.m)) (o : Site e.N) :
    (incident_sAt e A o).card ≤ e.ncp := by
  rw [incident_sAt, Finset.card_map]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The sum of the updated coordinates over the closed labels at `o`. -/
private theorem incident_upd_sum (A : Finset (Fin e.m)) (o : Site e.N) (yext : Fin e.m → ℝ)
    (ys : incident_sAt e A o → ℝ) :
    ∑ a ∈ incident_sAt e A o, Function.updateFinset yext (incident_sAt e A o) ys a =
      ∑ i, ys i := by
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Function.updateFinset, i.2]

/-- The argument of the experiment at the marked cell of `o`, with the closed shifts at `o`
updated, is the torus matrix of the exterior seen from `o`, the cell coordinates `z`, the root
shift `σ Σ y` and the root strength `σ t_o`. -/
private theorem incident_split (hL : 1 ≤ cellSide e.M) (hN : 20 * cellSide e.M + 4 ≤ e.N)
    (hPN : candPeriod e.M ∣ e.N) (hLP : 20 * cellSide e.M + 3 < candPeriod e.M)
    (A : Finset (Fin e.m)) (o : candSet e.N (candPeriod e.M) e.c₀) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) (z : CellCoord (cellSide e.M)) (ys : incident_sAt e A o → ℝ) :
    scatArg (physHam (torusHam e.N (incident_mk e X o z).1) (incident_mk e X o z).2 (e.closed A)
        (Function.updateFinset yext (incident_sAt e A o) ys ∘ e.lab))
      (e.absorb (incident_mk e X o z) A) e.cc.E 0 =
    angularTorus_mat e.N (cellSide e.M) o
      (angularTorus_portMat (incident_Vx e A o X yext) (incident_ax e A o X) e.cc.E o 0) z
      (markProb e.M * ∑ i, ys i) (markProb e.M * copyT e.τ (e.closed A) o) := by
  have hstr_o : (incident_mk e X o z).2 o = markProb e.M := by
    rw [incident_mk, incident_smp, incident_exposed_str]
    simp
  have hstr_off : ∀ v : Site e.N, v ≠ o →
      (incident_mk e X o z).2 v = (incident_smp e X).2 v := fun v hv =>
    incident_exposed_str_off e.c₀ _ X o ((true, z), (1, 0)) hv
  have hcell0 : ∀ v ∈ angularTorus_sites e.N (cellSide e.M) o, v ≠ o → (incident_mk e X o z).2 v = 0 :=
    fun v hv hvo => incident_exposed_str_nc e.c₀ _ _
      (incident_sites_not_cand hL hPN hLP o.2 hv hvo)
  have hupd_off : ∀ v : Site e.N, v ≠ o → ∀ k,
      Function.updateFinset yext (incident_sAt e A o) ys (e.lab (v, k)) = yext (e.lab (v, k)) :=
    fun v hv k => by
      simp only [Function.updateFinset, incident_sAt_off e A hv k, ↓reduceDIte]
  rw [incident_physHam_eq]
  refine incident_mat_eq hL hN o z _ _ _ (fun s => ?_) (fun v hv hvo => ?_) ?_ (fun v => ?_)
    (fun v => ?_)
  · have h1 : (incident_mk e X o z).1 (angularTorus_slot e.N (cellSide e.M) o s) = z s := by
      simp only [angularTorus_slot]
      rw [incident_mk, incident_smp, incident_exposed_slot hL hPN hLP]
      simp
    unfold incident_Vtot
    rw [h1]
    by_cases hs : s = none
    · subst hs
      rw [incident_slot_none, hstr_o]
      simp only [rootShift, Function.update_self]
      congr 1
      rw [← incident_upd_sum e A o yext ys, ← incident_sAt_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    · have hso : angularTorus_slot e.N (cellSide e.M) o s ≠ o := by
        intro h
        apply hs
        refine incident_slot_injective hL hN o ?_
        rw [h, incident_slot_none]
      rw [hcell0 _ (incident_slot_mem _ _) hso]
      simp only [zero_mul, ite_self, Finset.sum_const_zero, add_zero, rootShift,
        Function.update_of_ne hs]
  · simp only [Experiment.absorb, physAbsorb, hcell0 v hv hvo, zero_mul]
  · simp only [Experiment.absorb, physAbsorb, hstr_o]
  · unfold incident_Vx
    split_ifs with hv
    · rfl
    · have hvo : v ≠ o := fun h => hv (by rw [h]; exact incident_root_mem _)
      unfold incident_Vtot
      rw [incident_mk, incident_smp, incident_exposed_off e.c₀ _ X o ((true, z), (1, 0)) hv, hstr_off v hvo]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [hupd_off v hvo k]
  · unfold incident_ax
    split_ifs with hvo
    · rfl
    · simp only [Experiment.absorb, physAbsorb, hstr_off v hvo]

end ExpSplit

/-! ### The integrand at one candidate -/

section ExpPoint

open Anderson2D.Comparison

variable (e : Experiment)

/-- The exterior matrix seen from `o`. -/
def incident_Q (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (y : Fin e.m → ℝ) : Matrix (Site e.N) (Site e.N) ℂ :=
  angularTorus_portMat (incident_Vx e A o X y) (incident_ax e A o X) e.cc.E o 0

/-- The root strength `a = σ t_o`. -/
def incident_a (A : Finset (Fin e.m)) (o : Site e.N) : ℝ :=
  markProb e.M * copyT e.τ (e.closed A) o

/-- The copy strength: `σβ` with an open ordinary copy at `o`, the root strength otherwise. -/
def incident_b (A : Finset (Fin e.m)) (o : Site e.N) : ℝ :=
  if 0 < openCount (e.closed A) o then markProb e.M * copyBeta e.τ e.ncp else incident_a e A o

/-- The weights `w_v = 4 a_v |e^{iθ_o} − e^{iθ_v}|²` of the row of `o`. -/
def incident_wt (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (v : Site e.N) : ℝ :=
  4 * incident_ax e A o X v * chordSq e.N o v

/-- The exterior matrix at `z = 0` is the scattering argument of the exterior. -/
private theorem incident_portMat_zero {N : ℕ} [NeZero N] (V a : Site N → ℝ) (E : ℝ)
    (j : Site N) : angularTorus_portMat V a E j 0 = scatArg (torusHam N V) a E 0 := by
  ext x y
  simp [angularTorus_portMat, angularTorus_portCoupling]

/-- The potential outside the cell of `o` does not depend on the cell of `o` and on the closed
shifts at `o`. -/
private theorem incident_Vx_eq (A : Finset (Fin e.m)) (o : candSet e.N (candPeriod e.M) e.c₀) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) (z : CellCoord (cellSide e.M)) (ys : incident_sAt e A o → ℝ)
    {v : Site e.N} (hv : v ∉ angularTorus_sites e.N (cellSide e.M) o) :
    incident_Vx e A o X yext v = incident_Vtot e A (incident_mk e X o z)
      (Function.updateFinset yext (incident_sAt e A o) ys) v := by
  have hvo : v ≠ o := fun h => hv (by rw [h]; exact incident_root_mem _)
  unfold incident_Vx incident_Vtot
  simp only [hv, ↓reduceIte]
  rw [incident_mk, incident_smp, incident_exposed_off e.c₀ _ X o ((true, z), (1, 0)) hv,
    incident_exposed_str_off e.c₀ _ X o ((true, z), (1, 0)) hvo]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [Function.updateFinset, incident_sAt_off e A hvo k, ↓reduceDIte]

/-- The exterior strengths vanish on the cell of `o` and are nonnegative. -/
private theorem incident_ax_spec (hL : 1 ≤ cellSide e.M) (hPN : candPeriod e.M ∣ e.N)
    (hLP : 20 * cellSide e.M + 3 < candPeriod e.M) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (A : Finset (Fin e.m)) (o : candSet e.N (candPeriod e.M) e.c₀) (X : incident_Ext e)
    (hX0 : ∀ v, v ≠ (o : Site e.N) → 0 ≤ (incident_smp e X).2 v) :
    (∀ v, 0 ≤ incident_ax e A o X v) ∧
      ∀ v ∈ angularTorus_sites e.N (cellSide e.M) o, incident_ax e A o X v = 0 := by
  refine ⟨fun v => ?_, fun v hv => ?_⟩
  · unfold incident_ax
    split_ifs with hvo
    · exact le_rfl
    · exact mul_nonneg (hX0 v hvo) (incident_copyT_nonneg hτ0 hτ1 _ v)
  · unfold incident_ax
    split_ifs with hvo
    · rfl
    · simp only [Experiment.absorb, physAbsorb, incident_smp,
        incident_exposed_str_nc e.c₀ _ X (incident_sites_not_cand hL hPN hLP o.2 hv hvo),
        zero_mul]

/-- The site energy of `o` and the weight `|μ_o| + 1{κ_c |G_oo| ≤ q}` at the marked cell of
`o`, in terms of the inverse torus matrix of the exterior seen from `o`. -/
private theorem incident_pt (hL : 1 ≤ cellSide e.M) (hN : 20 * cellSide e.M + 4 ≤ e.N)
    (hPN : candPeriod e.M ∣ e.N) (hLP : 20 * cellSide e.M + 3 < candPeriod e.M)
    (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (A : Finset (Fin e.m)) (o : candSet e.N (candPeriod e.M) e.c₀) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) (hX0 : ∀ v, v ≠ (o : Site e.N) → 0 ≤ (incident_smp e X).2 v)
    (r q : ℝ) (z : CellCoord (cellSide e.M)) (ys : incident_sAt e A o → ℝ) :
    siteEnergy (e.state (incident_mk e X o z) A
        (Function.updateFinset yext (incident_sAt e A o) ys)) o =
      ∑ v, incident_wt e A o X v * incident_a e A o *
        ‖(angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z
          (markProb e.M * ∑ i, ys i) (incident_a e A o))⁻¹ o v‖ ^ 2 ∧
    ‖e.copyMean (incident_mk e X o z) A (Function.updateFinset yext (incident_sAt e A o) ys) o‖ +
        (if r ^ 2 * ‖e.resolvent (incident_mk e X o z) A
          (Function.updateFinset yext (incident_sAt e A o) ys) o o‖ ≤ q then 1 else 0) ≤
      ‖closeMean (shiftLaw e.χ (shiftCut e.M) (incident_b e A o).toNNReal) (incident_b e A o)
          (1 + 2 * Complex.I * (incident_b e A o : ℂ) *
            (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z
              (markProb e.M * ∑ i, ys i) (incident_a e A o))⁻¹ o o)‖ +
        (if ‖(r ^ 2 : ℂ) * (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z
            (markProb e.M * ∑ i, ys i) (incident_a e A o))⁻¹ o o‖ ≤ q then 1 else 0) := by
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have hstr_o : (incident_mk e X o z).2 o = markProb e.M := by
    rw [incident_mk, incident_smp, incident_exposed_str]
    simp
  have hw0 : ∀ v, 0 ≤ (incident_mk e X o z).2 v := fun v => by
    by_cases hvo : v = o
    · rw [hvo, hstr_o]; exact hσ.le
    · rw [incident_mk, incident_smp, incident_exposed_str_off e.c₀ _ X o _ hvo]
      exact hX0 v hvo
  have habs0 := incident_absorb_nonneg e hτ0.le hτ1.le hw0 A
  have habs_o : e.absorb (incident_mk e X o z) A o = incident_a e A o := by
    simp only [Experiment.absorb, physAbsorb, hstr_o, incident_a]
  have habs_off : ∀ v, (if v = (o : Site e.N) then 0 else e.absorb (incident_mk e X o z) A v) =
      incident_ax e A o X v := fun v => by
    unfold incident_ax
    split_ifs with hvo
    · rfl
    · simp only [Experiment.absorb, physAbsorb, incident_mk, incident_smp,
        incident_exposed_str_off e.c₀ _ X o _ hvo]
  have hsplit := incident_split e hL hN hPN hLP A o X yext z ys
  have hG : e.resolvent (incident_mk e X o z) A
      (Function.updateFinset yext (incident_sAt e A o) ys) =
      (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z
        (markProb e.M * ∑ i, ys i) (incident_a e A o))⁻¹ := by
    rw [incident_resolvent_eq, scatResolvent_eq, hsplit, incident_Q, incident_a]
  set G := (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z
    (markProb e.M * ∑ i, ys i) (incident_a e A o))⁻¹ with hGdef
  have ht : 0 < copyT e.τ (e.closed A) o := by
    have := incident_copyT_nonneg (ncp := e.ncp) hτ0.le hτ1.le (e.closed A) o
    unfold copyT at this ⊢
    have h2 : 0 ≤ copyBeta e.τ e.ncp * (openCount (e.closed A) o : ℝ) :=
      mul_nonneg (incident_beta_nonneg hτ1.le) (Nat.cast_nonneg _)
    linarith
  refine ⟨?_, ?_⟩
  · rw [incident_state_eq, incident_site_resolvent _ habs0]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [habs_off, habs_o, ← incident_resolvent_eq, hG]
    simp only [incident_wt]
  · have hind : (if r ^ 2 * ‖e.resolvent (incident_mk e X o z) A
        (Function.updateFinset yext (incident_sAt e A o) ys) o o‖ ≤ q then (1 : ℝ) else 0) =
        (if ‖(r ^ 2 : ℂ) * G o o‖ ≤ q then 1 else 0) := by
      rw [hG, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hind]
    refine add_le_add_left ?_ _
    unfold Experiment.copyMean
    split_ifs with hn
    · have hb : incident_b e A o = markProb e.M * copyBeta e.τ e.ncp := by
        simp only [incident_b, hn, ↓reduceIte]
      have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
      have hS : (e.state (incident_mk e X o z) A
          (Function.updateFinset yext (incident_sAt e A o) ys) - 1) o o =
          2 * Complex.I * (incident_a e A o : ℂ) * G o o := by
        rw [incident_state_eq, incident_scat_sub_one, ← incident_resolvent_eq, hG, habs_o]
        have h1 : ((Real.sqrt (incident_a e A o) : ℝ) : ℂ) * ((Real.sqrt (incident_a e A o) : ℝ) : ℂ)
            = (incident_a e A o : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (habs_o ▸ habs0 o)]
        linear_combination (2 * Complex.I * G o o) * h1
      have hpa : copyP e.τ (e.closed A) o * incident_a e A o =
          markProb e.M * copyBeta e.τ e.ncp := by
        unfold copyP incident_a
        field_simp
      rw [hS, hb, Experiment.shift]
      rw [← incident_closeMean_scale he hσ hβ (shiftCut e.M)]
      have harg : 1 + (copyP e.τ (e.closed A) o : ℂ) * (2 * Complex.I * (incident_a e A o : ℂ) *
          G o o) = 1 + 2 * Complex.I * ((markProb e.M * copyBeta e.τ e.ncp : ℝ) : ℂ) * G o o := by
        rw [← hpa]
        push_cast
        ring
      rw [harg]
    · simp only [norm_zero]
      exact norm_nonneg _

end ExpPoint

/-! ### Conditioning on the exterior of one candidate -/

section Cond

/-- Conditioning a product law on all coordinates but one. -/
private theorem incident_cond_le {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (o : δ)
    {f g : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ x, ∫⁻ y, f (Function.update x o y) ∂μ o ≤
      K * ∫⁻ y, g (Function.update x o y) ∂μ o) :
    ∫⁻ x, f x ∂Measure.pi μ ≤ K * ∫⁻ x, g x ∂Measure.pi μ := by
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_le_of_lmarginal_le {o} hf (hg.const_mul K) fun x => ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  simp only
  rw [lintegral_const_mul' K _ hK]
  exact h x

/-- Tonelli for the cells, the streets and the shifts: the streets outermost, then the shifts,
then the cells. -/
private theorem incident_tonelli {ι κ Y Z : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Y] [MeasurableSpace Z] (μc : Measure Y) [SigmaFinite μc]
    (μg : Measure Z) [SFinite μg] (ν : κ → Measure ℝ) [∀ a, SigmaFinite (ν a)]
    {F : ((ι → Y) × Z) × (κ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂((Measure.pi fun _ : ι => μc).prod μg).prod (Measure.pi ν) =
      ∫⁻ u, ∫⁻ y, ∫⁻ x, F ((x, u), y) ∂Measure.pi (fun _ : ι => μc) ∂Measure.pi ν ∂μg := by
  rw [lintegral_prod _ hF.aemeasurable,
    lintegral_prod_symm' (fun q => ∫⁻ y, F (q, y) ∂Measure.pi ν) hF.lintegral_prod_right']
  refine lintegral_congr fun u => ?_
  exact lintegral_lintegral_swap
    (hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable

/-- Conditioning on everything but the cell of `o` and the shifts in `s`: a bound for every
value of the other variables integrates to a bound for the product law. -/
private theorem incident_cond {ι κ Y Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [MeasurableSpace Y] [MeasurableSpace Z] (μc : Measure Y) [SigmaFinite μc]
    (μg : Measure Z) [SFinite μg] (ν : κ → Measure ℝ) [∀ a, SigmaFinite (ν a)] (o : ι)
    (s : Finset κ) {f g : ((ι → Y) × Z) × (κ → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ (x : ι → Y) (u : Z) (y : κ → ℝ),
      ∫⁻ c, ∫⁻ ys, f ((Function.update x o c, u), Function.updateFinset y s ys)
          ∂Measure.pi (fun i : s => ν i) ∂μc ≤
        K * ∫⁻ c, ∫⁻ ys, g ((Function.update x o c, u), Function.updateFinset y s ys)
          ∂Measure.pi (fun i : s => ν i) ∂μc) :
    ∫⁻ p, f p ∂((Measure.pi fun _ : ι => μc).prod μg).prod (Measure.pi ν) ≤
      K * ∫⁻ p, g p ∂((Measure.pi fun _ : ι => μc).prod μg).prod (Measure.pi ν) := by
  rw [incident_tonelli μc μg ν hf, incident_tonelli μc μg ν hg, ← lintegral_const_mul' _ _ hK]
  refine lintegral_mono fun u => ?_
  have hm : ∀ {F : ((ι → Y) × Z) × (κ → ℝ) → ℝ≥0∞}, Measurable F →
      Measurable fun y : κ → ℝ => ∫⁻ x, F ((x, u), y) ∂Measure.pi (fun _ : ι => μc) :=
    fun hF => (hF.comp ((measurable_snd.prodMk measurable_const).prodMk
      measurable_fst)).lintegral_prod_right'
  rw [← lintegral_const_mul' _ _ hK]
  refine lintegral_le_of_lmarginal_le s (hm hf) ((hm hg).const_mul K) fun y => ?_
  show ∫⁻ ys, ∫⁻ x, f ((x, u), Function.updateFinset y s ys) ∂Measure.pi (fun _ : ι => μc)
      ∂Measure.pi (fun i : s => ν i) ≤
    ∫⁻ ys, K * ∫⁻ x, g ((x, u), Function.updateFinset y s ys) ∂Measure.pi (fun _ : ι => μc)
      ∂Measure.pi (fun i : s => ν i)
  have hm2 : ∀ {F : ((ι → Y) × Z) × (κ → ℝ) → ℝ≥0∞}, Measurable F →
      Measurable fun q : (∀ i : s, ℝ) × (ι → Y) =>
        F ((q.2, u), Function.updateFinset y s q.1) :=
    fun hF => hF.comp ((measurable_snd.prodMk measurable_const).prodMk
      (measurable_updateFinset.comp measurable_fst))
  rw [lintegral_const_mul' K _ hK]
  rw [lintegral_lintegral_swap (f := fun ys x => f ((x, u), Function.updateFinset y s ys))
      (hm2 hf).aemeasurable,
    lintegral_lintegral_swap (f := fun ys x => g ((x, u), Function.updateFinset y s ys))
      (hm2 hg).aemeasurable]
  refine incident_cond_le (fun _ : ι => μc) o
    (f := fun x => ∫⁻ ys, f ((x, u), Function.updateFinset y s ys) ∂Measure.pi (fun i : s => ν i))
    (g := fun x => ∫⁻ ys, g ((x, u), Function.updateFinset y s ys) ∂Measure.pi (fun i : s => ν i))
    ?_ ?_ hK fun x => h x u y
  · exact (hm2 hf).comp measurable_swap |>.lintegral_prod_right'
  · exact (hm2 hg).comp measurable_swap |>.lintegral_prod_right'

end Cond

/-! ### The cell of one candidate -/

section CellLaw

open Anderson2D.Comparison

/-- The subdensity `p f` of the marked branch is `p` times the marked law. -/
private theorem incident_markedDens_eq {L : ℕ} (p : ℝ) (hp : 0 ≤ p) (D₁ D₂ Db : ℝ)
    (cc : CellChoice L) [IsFiniteMeasure (cellMarked L D₁ D₂ Db cc)]
    (hac : cellMarked L D₁ D₂ Db cc ≪ volume) :
    volume.withDensity (fun y => ENNReal.ofReal (p * markedDens L D₁ D₂ Db cc y)) =
      ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc := by
  have h1 : SigmaFinite (volume : Measure (CellCoord L)) := inferInstance
  have h2 : SigmaFinite (cellMarked L D₁ D₂ Db cc) := inferInstance
  have h3 : (cellMarked L D₁ D₂ Db cc).HaveLebesgueDecomposition volume := inferInstance
  have hfin := Measure.rnDeriv_lt_top (cellMarked L D₁ D₂ Db cc) volume
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  rw [← withDensity_smul _ (Measure.measurable_rnDeriv _ _)]
  refine withDensity_congr_ae ?_
  filter_upwards [hfin] with y hy
  simp only [markedDens, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal hy.ne]

/-- The marked branch of the cell law of Lemma 24 is `σ` times the marked law. -/
private theorem incident_cellLaw_true {L : ℕ} (M p : ℝ) (hp : 0 ≤ p) (D₁ D₂ Db : ℝ)
    (cc : CellChoice L) [IsFiniteMeasure (cellMarked L D₁ D₂ Db cc)]
    (hac : cellMarked L D₁ D₂ Db cc ≪ volume) (fc : CellCoord L → ℝ) :
    (cellLaw M p (markedDens L D₁ D₂ Db cc) fc).restrict {q | q.1 = true} =
      (Measure.dirac true).prod (ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc) := by
  rw [cellLaw, Measure.restrict_add, incident_markedDens_eq p hp D₁ D₂ Db cc hac]
  have h1 : ((Measure.dirac true).prod (ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc)).restrict
      {q : Bool × CellCoord L | q.1 = true} =
      (Measure.dirac true).prod (ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc) := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have : {a : Bool × CellCoord L | ¬ a ∈ {q : Bool × CellCoord L | q.1 = true}} =
        {false} ×ˢ Set.univ := by
      ext a; rcases a with ⟨_ | _, y⟩ <;> simp
    rw [this, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have h2 : ((Measure.dirac false).prod (volume.withDensity fun y =>
      ENNReal.ofReal (gaussDens M y - p * fc y))).restrict
      {q : Bool × CellCoord L | q.1 = true} = 0 := by
    rw [Measure.restrict_eq_zero]
    have : {q : Bool × CellCoord L | q.1 = true} = {true} ×ˢ Set.univ := by
      ext a; rcases a with ⟨_ | _, y⟩ <;> simp
    rw [this, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [h1, h2, add_zero]

/-- Integrating over a cell with status `δ_{(1,0)}` an integrand vanishing on the unmarked
branch: `σ` times the integral over the marked law at relative strength `1`. -/
private theorem incident_cell_eq {L : ℕ} (μ : Measure (Bool × CellCoord L))
    (ν : Measure (CellCoord L)) [SFinite ν] (p : ℝ≥0∞)
    (hμ : μ.restrict {q | q.1 = true} = (Measure.dirac true).prod (p • ν))
    {Φ : (Bool × CellCoord L) × (ℝ × ℝ) → ℝ≥0∞} (hΦ : Measurable Φ)
    (h0 : ∀ c, c.1.1 = false → Φ c = 0) :
    ∫⁻ c, Φ c ∂cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))) =
      p * ∫⁻ z, Φ ((true, z), (1, 0)) ∂ν := by
  have hfalse : ∫⁻ c, Φ c ∂(μ.restrict {q | q.1 = false}).prod
      (Measure.dirac ((0 : ℝ), (0 : ℝ))) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hm : MeasurableSet {q : Bool × CellCoord L | q.1 ≠ false} :=
      (measurableSet_eq_fun measurable_fst measurable_const).compl
    have h00 : (μ.restrict {q | q.1 = false}).prod (Measure.dirac ((0 : ℝ), (0 : ℝ)))
        ({q : Bool × CellCoord L | q.1 ≠ false} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, Measure.restrict_apply hm]
      have : {q : Bool × CellCoord L | q.1 ≠ false} ∩ {q | q.1 = false} = ∅ := by
        ext q; simp
      rw [this, measure_empty, zero_mul]
    refine measure_mono_null (fun c hc => ?_) h00
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
    intro hcf
    exact hc (h0 c hcf)
  rw [cellStateLaw, lintegral_add_measure, hfalse, add_zero, hμ,
    lintegral_prod _ hΦ.aemeasurable, Measure.dirac_prod,
    lintegral_map (hΦ.lintegral_prod_right') measurable_prodMk_left, lintegral_smul_measure,
    smul_eq_mul]
  congr 1
  refine lintegral_congr fun z => ?_
  exact lintegral_dirac' _ (hΦ.comp measurable_prodMk_left)

/-- Integrating against the marked law and a law of the root shift, as one integral over the
marked variables and the shift. -/
private theorem incident_marked_prod {L : ℕ} (D₁ D₂ Db : ℝ) (cc : CellChoice L)
    (ν : Measure ℝ) [SFinite ν] {H : CellCoord L → ℝ → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ y, ∫⁻ d, H y d ∂ν ∂cellMarked L D₁ D₂ Db cc =
      ∫⁻ Y, H (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)) Y.2
        ∂(markedPrior L D₁ D₂ Db (shellResp L cc.v₀ cc.E)).prod ν := by
  have hΦ : Measurable fun y => ∫⁻ d, H y d ∂ν := hH.lintegral_prod_right'
  have hm : Measurable fun Y : MarkedVar L × ℝ =>
      H (slotCoord L (markedSample L cc.fr cc.v₀ cc.E Y.1)) Y.2 :=
    hH.comp (((angularTorus_slotCoord_meas L).comp ((angularTorus_sample_meas L cc.fr cc.v₀
      cc.E).comp measurable_fst)).prodMk measurable_snd)
  unfold cellMarked markedLaw
  rw [lintegral_map hΦ (angularTorus_slotCoord_meas L), lintegral_map
    (f := fun a => ∫⁻ d, H (slotCoord L a) d ∂ν) (hΦ.comp (angularTorus_slotCoord_meas L))
    (angularTorus_sample_meas L cc.fr cc.v₀ cc.E), lintegral_prod _ hm.aemeasurable]

end CellLaw

/-! ### The good samples of the experiment -/

section ExpGood

open Anderson2D.Comparison

variable (e : Experiment)

/-- A sample and shifts are good when every principal block of `Ĥ − E` at the shifted potential
is invertible and the strengths are nonnegative. -/
def incident_good (A : Finset (Fin e.m)) (p : e.Sample × (Fin e.m → ℝ)) : Prop :=
  angularTorus_Good e.cc.E (incident_Vtot e A p.1 p.2) ∧ ∀ v, 0 ≤ p.1.2 v

/-- The shifted potential is measurable in the sample and the shifts. -/
private theorem incident_Vtot_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => incident_Vtot e A p.1 p.2 := by
  refine Measurable.of_eval fun v => ?_
  unfold incident_Vtot
  refine ((measurable_pi_apply v).comp (measurable_fst.comp measurable_fst)).add
    (Finset.measurable_sum _ fun k _ => ?_)
  split_ifs
  · exact ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst)).mul
      ((measurable_pi_apply _).comp measurable_snd)
  · exact measurable_const

/-- The good set is measurable. -/
private theorem incident_good_meas' (A : Finset (Fin e.m)) :
    MeasurableSet {p : e.Sample × (Fin e.m → ℝ) | incident_good e A p} := by
  have h1 : MeasurableSet {p : e.Sample × (Fin e.m → ℝ) |
      angularTorus_Good e.cc.E (incident_Vtot e A p.1 p.2)} :=
    (incident_Vtot_meas e A) (incident_good_meas e.cc.E)
  have h2 : MeasurableSet {p : e.Sample × (Fin e.m → ℝ) | ∀ v, 0 ≤ p.1.2 v} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v =>
      measurableSet_le measurable_const ((measurable_pi_apply v).comp
        (measurable_snd.comp measurable_fst))
  exact h1.inter h2

/-- Under the status law `δ_{(1,0)}` the relative strength is `0` or `1` almost surely. -/
private theorem incident_cellState_ae' {L : ℕ} (μ : Measure (Bool × CellCoord L)) :
    ∀ᵐ t ∂cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))), t.2.1 = 0 ∨ t.2.1 = 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {q : ℝ × ℝ | ¬ (q.1 = 0 ∨ q.1 = 1)} :=
    ((measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun measurable_fst measurable_const)).compl
  have hset : {t : (Bool × CellCoord L) × (ℝ × ℝ) | ¬ (t.2.1 = 0 ∨ t.2.1 = 1)} =
      Set.univ ×ˢ {q : ℝ × ℝ | ¬ (q.1 = 0 ∨ q.1 = 1)} := by
    ext t; simp
  rw [hset, cellStateLaw, FunLike.coe_add, Pi.add_apply, Measure.prod_prod, Measure.prod_prod,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

/-- The strengths of the experiment are `0` or `σ` almost surely. -/
private theorem incident_law_str (e : Experiment) :
    ∀ᵐ w ∂e.law, ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M := by
  have := incident_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  have hmeas : MeasurableSet {w : e.Sample | ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const).union
        (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd) measurable_const)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hmeas]
  have hpi : ∀ᵐ f ∂(Measure.pi fun c : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, (f c).2.1 = 0 ∨ (f c).2.1 = 1 := by
    have : IsFiniteMeasure (cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
        (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by unfold cellStateLaw; infer_instance
    refine ae_all_iff.2 fun c => ?_
    have h := incident_cellState_ae' (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
      (i := c)).eventually h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpi] with q hq x
  simp only [exposedMap]
  split_ifs with h1 h2
  · rcases hq ⟨x, h1⟩ with h | h <;> simp [h]
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The experiment samples and shifts are good almost surely, when the potentials have a
density. -/
private theorem incident_good_ae' (A : Finset (Fin e.m))
    (hdom : e.law.map Prod.fst ≪ volume) (ν : Measure (Fin e.m → ℝ)) [SFinite ν] :
    ∀ᵐ p ∂e.law.prod ν, incident_good e A p := by
  have hfin := incident_law_finite e
  set σ := markProb e.M
  set Pat : Set (Site e.N → ℝ) := Set.pi Set.univ fun _ => {0, σ} with hPat
  have hPf : Pat.Finite := Set.Finite.pi fun _ => by simp
  have hr : ∀ y : Fin e.m → ℝ, ∀ w : e.Sample, incident_Vtot e A w y =
      w.1 + fun v => w.2 v * ∑ k, if (v, k) ∈ e.closed A then y (e.lab (v, k)) else 0 := by
    intro y w
    funext v
    simp only [incident_Vtot, Pi.add_apply, Finset.mul_sum, mul_ite, mul_zero]
  have hy : ∀ y : Fin e.m → ℝ, ∀ᵐ w ∂e.law, incident_good e A (w, y) := by
    intro y
    have h1 : ∀ᵐ V ∂(volume : Measure (Site e.N → ℝ)), ∀ π ∈ Pat,
        angularTorus_Good e.cc.E (V + fun v =>
          π v * ∑ k, if (v, k) ∈ e.closed A then y (e.lab (v, k)) else 0) :=
      (ae_ball_iff hPf.countable).2 fun π _ => incident_good_ae_add e.cc.E _
    have h2 := ae_of_ae_map measurable_fst.aemeasurable (hdom.ae_le h1)
    filter_upwards [h2, incident_law_str e, incident_law_good e] with w hw hs hg
    refine ⟨?_, hg⟩
    show angularTorus_Good e.cc.E (incident_Vtot e A w y)
    rw [hr y w]
    exact hw w.2 (fun v _ => by
      rcases hs v with h | h
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr rfl)
  rw [Measure.ae_prod_iff_ae_ae (incident_good_meas' e A),
    Measure.ae_ae_comm (p := fun w y => incident_good e A (w, y)) (incident_good_meas' e A)]
  exact ae_of_all _ hy

end ExpGood

/-! ### The law of the used shift at one candidate -/

section Tail

variable {χ : ℝ → ℝ}

/-- The used shift `σ Σ_k y_k` of at most `n` closed copies with `nβ ≤ 1` has a probability law
with mass at least `1/2` on `|d| ≤ h`, when `C_s σ/h ≤ 1/2` (§38.2.6, (37.3)). -/
private theorem incident_tail (hχ : IsShiftCutoff χ) {Cs : ℝ}
    (hCs : ∀ (n : ℕ) (b : Fin n → NNReal) (σ A h : ℝ), 0 < A → (∑ k, (b k : ℝ)) ≤ σ →
      σ ≤ A → 0 < h → ∀ S : Finset (Fin n),
        (Measure.pi fun k => shiftLaw χ A (b k)).real {y | h < |∑ k ∈ S, y k|} ≤
          Cs * min 1 (σ / h))
    {ι : Type*} [Fintype ι] (n : ℕ) (hcard : Fintype.card ι ≤ n) {β σ A h : ℝ}
    (hβ : 0 ≤ β) (hnβ : n * β ≤ 1) (hσ : 0 < σ) (hA : σ ≤ A) (hh : 0 < h)
    (hsmall : Cs * (σ / h) ≤ 1 / 2) :
    IsProbabilityMeasure ((Measure.pi fun _ : ι => shiftLaw χ (A / σ) β.toNNReal).map
        fun ys => σ * ∑ i, ys i) ∧
      1 / 2 ≤ ((Measure.pi fun _ : ι => shiftLaw χ (A / σ) β.toNNReal).map
        fun ys => σ * ∑ i, ys i).real {d | |d| ≤ h} := by
  have hν : IsProbabilityMeasure (shiftLaw χ (A / σ) β.toNNReal) := incident_shiftLaw_prob hχ _ _
  have hsum : Measurable fun ys : ι → ℝ => σ * ∑ i, ys i :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hprob : IsProbabilityMeasure ((Measure.pi fun _ : ι => shiftLaw χ (A / σ) β.toNNReal).map
      fun ys => σ * ∑ i, ys i) :=
    (Measure.isProbabilityMeasure_map_iff hsum.aemeasurable).2 inferInstance
  refine ⟨hprob, ?_⟩
  set k := Fintype.card ι
  set eq := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => shiftLaw χ (A / σ) β.toNNReal) eq
  have hS : MeasurableSet {ys : ι → ℝ | h / σ < |∑ i, ys i|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) eq) ⁻¹'
      {ys : ι → ℝ | h / σ < |∑ i, ys i|} = {z : Fin k → ℝ | h / σ < |∑ j ∈ Finset.univ, z j|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have : ∑ i, (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) eq z) i = ∑ j, z j := by
      rw [← eq.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [this]
    rfl
  have htail : (Measure.pi fun _ : ι => shiftLaw χ (A / σ) β.toNNReal).real
      {ys | h / σ < |∑ i, ys i|} ≤ 1 / 2 := by
    rw [← hmp.measureReal_preimage hS.nullMeasurableSet, hpre]
    have hA' : 0 < A / σ := div_pos (hσ.trans_le hA) hσ
    have h1 : (∑ j : Fin k, ((fun _ : Fin k => β.toNNReal) j : ℝ)) ≤ 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.coe_toNNReal _ hβ]
      have : (k : ℝ) ≤ n := by exact_mod_cast hcard
      nlinarith
    have h2 : (1 : ℝ) ≤ A / σ := by rw [le_div_iff₀ hσ]; linarith
    have := hCs k (fun _ => β.toNNReal) 1 (A / σ) (h / σ) hA' h1 h2 (div_pos hh hσ) Finset.univ
    refine this.trans ?_
    have hmin : min 1 (1 / (h / σ)) ≤ σ / h := by
      rw [one_div_div]; exact min_le_right _ _
    have hCs0 : 0 ≤ Cs ∨ Cs < 0 := le_or_gt 0 Cs
    rcases hCs0 with hC | hC
    · exact (mul_le_mul_of_nonneg_left hmin hC).trans hsmall
    · have : 0 ≤ min 1 (1 / (h / σ)) := le_min zero_le_one (by positivity)
      nlinarith
  have hset : (fun ys : ι → ℝ => σ * ∑ i, ys i) ⁻¹' {d | |d| ≤ h} =
      {ys | h / σ < |∑ i, ys i|}ᶜ := by
    ext ys
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, abs_mul,
      abs_of_pos hσ]
    rw [le_div_iff₀ hσ, mul_comm]
  rw [map_measureReal_apply hsum (measurableSet_le continuous_abs.measurable measurable_const), hset,
    probReal_compl_eq_one_sub hS]
  linarith

end Tail

/-! ### The bound at one candidate given its exterior -/

section ExtBound

open Anderson2D.Comparison

variable (e : Experiment)

/-- The integrand `(|μ_o| + 1{κ_c |G_oo| ≤ q}) d_o` of (41.9) at `o` on the good samples. -/
def incident_fF (A : Finset (Fin e.m)) (r q : ℝ) (o : Site e.N)
    (p : incident_Ext e × (Fin e.m → ℝ)) : ℝ≥0∞ :=
  Set.indicator {p' : e.Sample × (Fin e.m → ℝ) | incident_good e A p'}
    (fun p' => ENNReal.ofReal ((‖e.copyMean p'.1 A p'.2 o‖ +
      if r ^ 2 * ‖e.resolvent p'.1 A p'.2 o o‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p'.1 A p'.2) o)) (incident_smp e p.1, p.2)

/-- The site energy `d_o`. -/
def incident_fG (A : Finset (Fin e.m)) (o : Site e.N)
    (p : incident_Ext e × (Fin e.m → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (siteEnergy (e.state (incident_smp e p.1) A p.2) o)

/-- The placement of cells and streets with the shifts is measurable. -/
private theorem incident_smp_meas :
    Measurable fun p : incident_Ext e × (Fin e.m → ℝ) => (incident_smp e p.1, p.2) :=
  ((exposedMap_measurable _ _ _ _ _).comp measurable_fst).prodMk measurable_snd

/-- The integrand of (41.9) at one site is measurable. -/
private theorem incident_Fo_meas (A : Finset (Fin e.m)) (r q : ℝ) (o : Site e.N) :
    Measurable fun p' : e.Sample × (Fin e.m → ℝ) => (‖e.copyMean p'.1 A p'.2 o‖ +
      if r ^ 2 * ‖e.resolvent p'.1 A p'.2 o o‖ ≤ q then (1 : ℝ) else 0) *
        siteEnergy (e.state p'.1 A p'.2) o := by
  refine Measurable.mul ?_ (incident_site_meas e A o)
  refine (incident_copyMean_meas e A o).norm.add (Measurable.ite ?_ measurable_const
    measurable_const)
  exact measurableSet_le (measurable_const.mul (incident_resolvent_meas e A o o).norm)
    measurable_const

/-- `incident_fF` is measurable. -/
private theorem incident_fF_meas (A : Finset (Fin e.m)) (r q : ℝ) (o : Site e.N) :
    Measurable (incident_fF e A r q o) := by
  unfold incident_fF
  exact Measurable.comp (g := Set.indicator {p' : e.Sample × (Fin e.m → ℝ) | incident_good e A p'}
      (fun p' => ENNReal.ofReal ((‖e.copyMean p'.1 A p'.2 o‖ +
        if r ^ 2 * ‖e.resolvent p'.1 A p'.2 o o‖ ≤ q then 1 else 0) *
          siteEnergy (e.state p'.1 A p'.2) o)))
    (f := fun p : incident_Ext e × (Fin e.m → ℝ) => (incident_smp e p.1, p.2))
    ((incident_Fo_meas e A r q o).ennreal_ofReal.indicator (incident_good_meas' e A))
    (incident_smp_meas e)

/-- `incident_fG` is measurable. -/
private theorem incident_fG_meas (A : Finset (Fin e.m)) (o : Site e.N) :
    Measurable (incident_fG e A o) := by
  unfold incident_fG
  exact Measurable.comp (g := fun p' : e.Sample × (Fin e.m → ℝ) =>
      ENNReal.ofReal (siteEnergy (e.state p'.1 A p'.2) o))
    (f := fun p : incident_Ext e × (Fin e.m → ℝ) => (incident_smp e p.1, p.2))
    (incident_site_meas e A o).ennreal_ofReal (incident_smp_meas e)

/-- Both integrands vanish when the cell of `o` is unmarked. -/
private theorem incident_unmarked (A : Finset (Fin e.m)) (r q : ℝ)
    (o : candSet e.N (candPeriod e.M) e.c₀) (X : incident_Ext e)
    (c : (Bool × CellCoord (cellSide e.M)) × (ℝ × ℝ)) (hc : c.1.1 = false) (y : Fin e.m → ℝ) :
    incident_fF e A r q o ((Function.update X.1 o c, X.2), y) = 0 ∧
      incident_fG e A o ((Function.update X.1 o c, X.2), y) = 0 := by
  have h0 : (incident_smp e (Function.update X.1 o c, X.2)).2 o = 0 := by
    rw [incident_smp, incident_exposed_str]
    simp [hc]
  have ha : e.absorb (incident_smp e (Function.update X.1 o c, X.2)) A o = 0 := by
    simp only [Experiment.absorb, physAbsorb, h0, zero_mul]
  have hs : siteEnergy (e.state (incident_smp e (Function.update X.1 o c, X.2)) A y) o = 0 := by
    rw [incident_state_eq]; exact incident_site_zero _ _ _ ha
  refine ⟨?_, ?_⟩
  · unfold incident_fF
    exact Set.indicator_apply_eq_zero.2 fun _ => by simp only [hs, mul_zero, ENNReal.ofReal_zero]
  · simp only [incident_fG, hs, ENNReal.ofReal_zero]

end ExtBound

/-! ### The marked cell of one candidate -/

section MarkedBound

open Anderson2D.Comparison

variable (e : Experiment)

/-- The bridge integrand at the marked variables, in cell coordinates `z` and root shift `d`. -/
def incident_H1 (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) (q : ℝ) (z : CellCoord (cellSide e.M)) (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖closeMean (shiftLaw e.χ (shiftCut e.M) (incident_b e A o).toNNReal)
      (incident_b e A o) (1 + 2 * Complex.I * (incident_b e A o : ℂ) *
        (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z d
          (incident_a e A o))⁻¹ o o)‖ +
    (if ‖((shellResp (cellSide e.M) e.cc.v₀ e.cc.E) ^ 2 : ℂ) *
        (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z d
          (incident_a e A o))⁻¹ o o‖ ≤ q then 1 else 0)) *
    ∑ v, incident_wt e A o X v * incident_a e A o *
      ‖(angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z d
        (incident_a e A o))⁻¹ o v‖ ^ 2)

/-- The site energy at the marked variables, in cell coordinates `z` and root shift `d`. -/
def incident_H2 (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) (z : CellCoord (cellSide e.M)) (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ v, incident_wt e A o X v * incident_a e A o *
      ‖(angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) z d
        (incident_a e A o))⁻¹ o v‖ ^ 2)

/-- The inverse torus matrix is measurable in the cell coordinates and the root shift. -/
private theorem incident_G_meas (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) (i j : Site e.N) :
    Measurable fun p : CellCoord (cellSide e.M) × ℝ =>
      (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) p.1 p.2
        (incident_a e A o))⁻¹ i j :=
  Measurable.comp (g := fun p : (CellCoord (cellSide e.M) × ℝ) × ℝ =>
      (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) p.1.1 p.1.2 p.2)⁻¹ i j)
    (f := fun p : CellCoord (cellSide e.M) × ℝ => (p, incident_a e A o))
    (angularTorus_mat_inv_meas e.N (cellSide e.M) o _ i j) (measurable_id.prodMk measurable_const)

/-- `incident_H1` is measurable. -/
private theorem incident_H1_meas (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) (q : ℝ) : Measurable (Function.uncurry (incident_H1 e A o X yext q)) := by
  have : SFinite (shiftLaw e.χ (shiftCut e.M) (incident_b e A o).toNNReal) := by
    have := incident_shiftLaw_finite e.χ (shiftCut e.M) (incident_b e A o).toNNReal
    infer_instance
  have hG := incident_G_meas e A o X yext
  have h1 : Measurable fun p : CellCoord (cellSide e.M) × ℝ =>
      closeMean (shiftLaw e.χ (shiftCut e.M) (incident_b e A o).toNNReal) (incident_b e A o)
        (1 + 2 * Complex.I * (incident_b e A o : ℂ) *
          (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) p.1 p.2
            (incident_a e A o))⁻¹ o o) :=
    Measurable.comp (g := fun b : ℂ => closeMean (shiftLaw e.χ (shiftCut e.M)
        (incident_b e A o).toNNReal) (incident_b e A o) b)
      (angularTorus_closeMean_meas _ _) (measurable_const.add (measurable_const.mul (hG o o)))
  have h2 : Measurable fun p : CellCoord (cellSide e.M) × ℝ =>
      (if ‖((shellResp (cellSide e.M) e.cc.v₀ e.cc.E) ^ 2 : ℂ) *
        (angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) p.1 p.2
          (incident_a e A o))⁻¹ o o‖ ≤ q then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le (measurable_const.mul (hG o o)).norm measurable_const)
      measurable_const measurable_const
  have h3 : Measurable fun p : CellCoord (cellSide e.M) × ℝ =>
      ∑ v, incident_wt e A o X v * incident_a e A o *
        ‖(angularTorus_mat e.N (cellSide e.M) o (incident_Q e A o X yext) p.1 p.2
          (incident_a e A o))⁻¹ o v‖ ^ 2 :=
    Finset.measurable_sum _ fun v _ => measurable_const.mul ((hG o v).norm.pow_const 2)
  exact ((h1.norm.add h2).mul h3).ennreal_ofReal

/-- `incident_H2` is measurable. -/
private theorem incident_H2_meas (A : Finset (Fin e.m)) (o : Site e.N) (X : incident_Ext e)
    (yext : Fin e.m → ℝ) : Measurable (Function.uncurry (incident_H2 e A o X yext)) := by
  have hG := incident_G_meas e A o X yext
  exact (Finset.measurable_sum _ fun v _ =>
    measurable_const.mul ((hG o v).norm.pow_const 2)).ennreal_ofReal

/-- The root strength is at most `σ`, and the copy strength is positive and at most the root
strength. -/
private theorem incident_ab (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (A : Finset (Fin e.m)) (o : Site e.N) :
    incident_a e A o ≤ markProb e.M ∧ 0 < incident_b e A o ∧
      incident_b e A o ≤ incident_a e A o := by
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hn := incident_openCount_le (e.closed A) o
  have hn' : (openCount (e.closed A) o : ℝ) ≤ e.ncp := by exact_mod_cast hn
  have hβn : copyBeta e.τ e.ncp * e.ncp = 1 - e.τ := by
    unfold copyBeta
    field_simp
  have ht1 : copyT e.τ (e.closed A) o ≤ 1 := by
    unfold copyT
    nlinarith
  have ht0 : e.τ ≤ copyT e.τ (e.closed A) o := by
    unfold copyT
    have := mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) (openCount (e.closed A) o))
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold incident_a
    nlinarith
  · unfold incident_b incident_a
    split_ifs
    · positivity
    · have := lt_of_lt_of_le hτ0 ht0
      positivity
  · unfold incident_b incident_a
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left ?_ hσ.le
      unfold copyT
      have h1 : (1 : ℝ) ≤ openCount (e.closed A) o := by exact_mod_cast h
      nlinarith
    · exact le_rfl

/-- The bound (38.27) at the marked cell of `o`, given the exterior: the integral of the
integrand of (41.9) at `o` over the marked law and the closed shifts at `o` is at most `K` times
that of `d_o`, for `K` the bridge bound. -/
private theorem incident_marked_bound (hL : 1 ≤ cellSide e.M) (hN : 20 * cellSide e.M + 4 ≤ e.N)
    (hPN : candPeriod e.M ∣ e.N) (hLP : 20 * cellSide e.M + 3 < candPeriod e.M)
    (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (A : Finset (Fin e.m)) (o : candSet e.N (candPeriod e.M) e.c₀) (q K : ℝ)
    (htail : ∀ s : Finset (Fin e.m), s.card ≤ e.ncp →
      IsProbabilityMeasure ((Measure.pi fun _ : s => e.shift).map
        fun ys => markProb e.M * ∑ i, ys i) ∧
      1 / 2 ≤ ((Measure.pi fun _ : s => e.shift).map fun ys => markProb e.M * ∑ i, ys i).real
        {d | |d| ≤ 1 * shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2})
    (hbr : ∀ Q : Matrix (Site e.N) (Site e.N) ℂ, Qᵀ = Q → IsPassive Q →
      (∀ x y, (x ∈ angularTorus_sites e.N (cellSide e.M) o ∨
          y ∈ angularTorus_sites e.N (cellSide e.M) o) →
        Q x y = hopping e.N x y - if x = y then (e.cc.E : ℂ) else 0) →
      IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite e.N (cellSide e.M) o → Site e.N)
        Subtype.val).det →
      ∀ w : Site e.N → ℝ, (∀ v, 0 ≤ w v) →
        (∀ v ∈ angularTorus_sites e.N (cellSide e.M) o, w v = 0) →
      ∀ a b : ℝ, 0 < b → b ≤ a → a ≤ markProb e.M →
      ∀ νd : Measure ℝ, IsProbabilityMeasure νd →
        1 / 2 ≤ νd.real {d | |d| ≤ 1 * shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2} →
        ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw e.χ (shiftCut e.M) b.toNNReal) b
              (1 + 2 * Complex.I * b * (angularTorus_mat e.N (cellSide e.M) o Q
                (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                  Y.1)) Y.2 a)⁻¹ o o)‖ +
            Set.indicator {Y : MarkedVar (cellSide e.M) × ℝ |
              ‖(shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2 : ℂ) *
              (angularTorus_mat e.N (cellSide e.M) o Q (slotCoord (cellSide e.M)
                (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E Y.1)) Y.2 a)⁻¹ o o‖ ≤ q}
              (fun _ => (1 : ℝ)) Y) *
            ∑ v, w v * a * ‖(angularTorus_mat e.N (cellSide e.M) o Q
              (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
          ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
            (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod νd ≤
        ENNReal.ofReal K *
          ∫⁻ Y, ENNReal.ofReal (∑ v, w v * a * ‖(angularTorus_mat e.N (cellSide e.M) o Q
              (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
            ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
              (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod νd)
    (x : candSet e.N (candPeriod e.M) e.c₀ → (Bool × CellCoord (cellSide e.M)) × (ℝ × ℝ))
    (u : Site e.N → ℝ) (yext : Fin e.m → ℝ) :
    ∫⁻ z, ∫⁻ ys, incident_fF e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q o
        ((Function.update x o ((true, z), (1, 0)), u),
          Function.updateFinset yext (incident_sAt e A o) ys)
        ∂Measure.pi (fun _ : incident_sAt e A o => e.shift)
        ∂cellMarked (cellSide e.M) e.D₁ e.D₂ e.Db e.cc ≤
      ENNReal.ofReal K * ∫⁻ z, ∫⁻ ys, incident_fG e A o
        ((Function.update x o ((true, z), (1, 0)), u),
          Function.updateFinset yext (incident_sAt e A o) ys)
        ∂Measure.pi (fun _ : incident_sAt e A o => e.shift)
        ∂cellMarked (cellSide e.M) e.D₁ e.D₂ e.Db e.cc := by
  by_cases hex : ∃ z ys, incident_good e A (incident_mk e (x, u) o z,
      Function.updateFinset yext (incident_sAt e A o) ys)
  swap
  · have h0 : ∀ z ys, incident_fF e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q o
        ((Function.update x o ((true, z), (1, 0)), u),
          Function.updateFinset yext (incident_sAt e A o) ys) = 0 :=
      fun z ys => Set.indicator_of_notMem (fun h => hex ⟨z, ys, h⟩) _
    simp only [h0, lintegral_zero, zero_le]
  obtain ⟨z0, ys0, hg0⟩ := hex
  have hX0 : ∀ v, v ≠ (o : Site e.N) → 0 ≤ (incident_smp e (x, u)).2 v := fun v hv => by
    have := hg0.2 v
    rwa [incident_mk, incident_smp, incident_exposed_str_off e.c₀ _ (x, u) o _ hv] at this
  obtain ⟨hax0, haxs⟩ := incident_ax_spec e hL hPN hLP hτ0.le hτ1.le A o (x, u) hX0
  have hQs : (incident_Q e A o (x, u) yext)ᵀ = incident_Q e A o (x, u) yext :=
    angularTorus_portMat_transpose _ _ _ _ _
  have hQp : IsPassive (incident_Q e A o (x, u) yext) :=
    angularTorus_portMat_passive hax0 _ _ (by simp)
  have hQ := incident_hQ (L := cellSide e.M) (o := (o : Site e.N))
    (Vx := incident_Vx e A o (x, u) yext) e.cc.E
    (fun v hv => by simp [incident_Vx, hv]) haxs
  have hX : IsUnit ((incident_Q e A o (x, u) yext).submatrix
      (Subtype.val : angularTorus_ExtSite e.N (cellSide e.M) o → Site e.N) Subtype.val).det := by
    rw [incident_Q, incident_portMat_zero]
    exact incident_good_block hg0.1 (fun v => v ∉ angularTorus_sites e.N (cellSide e.M) o)
      (fun v hv => incident_Vx_eq e A o (x, u) yext z0 ys0 hv) hax0
  have hwt0 : ∀ v, 0 ≤ incident_wt e A o (x, u) v := fun v =>
    mul_nonneg (mul_nonneg (by norm_num) (hax0 v)) (incident_chordSq_nonneg _ _)
  have hwts : ∀ v ∈ angularTorus_sites e.N (cellSide e.M) o, incident_wt e A o (x, u) v = 0 :=
    fun v hv => by simp [incident_wt, haxs v hv]
  obtain ⟨ha_le, hb0, hba⟩ := incident_ab e hncp hτ0 hτ1 A o
  obtain ⟨hνd, hhalf⟩ := htail (incident_sAt e A o) (incident_sAt_card e A o)
  have hbd := hbr _ hQs hQp hQ hX _ hwt0 hwts _ _ hb0 hba ha_le _ hνd hhalf
  have hsum : Measurable fun ys : incident_sAt e A o → ℝ => markProb e.M * ∑ i, ys i :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hpt : ∀ z ys,
      incident_fF e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q o
        ((Function.update x o ((true, z), (1, 0)), u),
          Function.updateFinset yext (incident_sAt e A o) ys) ≤
        incident_H1 e A o (x, u) yext q z (markProb e.M * ∑ i, ys i) ∧
      incident_fG e A o ((Function.update x o ((true, z), (1, 0)), u),
          Function.updateFinset yext (incident_sAt e A o) ys) =
        incident_H2 e A o (x, u) yext z (markProb e.M * ∑ i, ys i) := by
    intro z ys
    obtain ⟨h1, h2⟩ := incident_pt e hL hN hPN hLP he hncp hτ0 hτ1 A o (x, u) yext hX0
      (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q z ys
    refine ⟨?_, ?_⟩
    · unfold incident_fF
      refine (Set.indicator_le_self _ _ _).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      change (_ + _) * siteEnergy (e.state (incident_mk e (x, u) o z) A _) o ≤ _
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun v _ =>
        mul_nonneg (mul_nonneg (hwt0 v) (hb0.le.trans hba)) (sq_nonneg _))
    · unfold incident_fG incident_H2
      change ENNReal.ofReal (siteEnergy (e.state (incident_mk e (x, u) o z) A _) o) = _
      rw [h1]
  have hH1 := incident_H1_meas e A o (x, u) yext q
  have hH2 := incident_H2_meas e A o (x, u) yext
  have hmap : ∀ (H : CellCoord (cellSide e.M) → ℝ → ℝ≥0∞), Measurable (Function.uncurry H) →
      ∀ z, ∫⁻ ys, H z (markProb e.M * ∑ i, ys i)
        ∂Measure.pi (fun _ : incident_sAt e A o => e.shift) =
        ∫⁻ d, H z d ∂((Measure.pi fun _ : incident_sAt e A o => e.shift).map
          fun ys => markProb e.M * ∑ i, ys i) := fun H hH z => by
    rw [lintegral_map (f := fun d => H z d)
      (show Measurable fun d => H z d from hH.comp measurable_prodMk_left) hsum]
  calc _ ≤ ∫⁻ z, ∫⁻ ys, incident_H1 e A o (x, u) yext q z (markProb e.M * ∑ i, ys i)
          ∂Measure.pi (fun _ : incident_sAt e A o => e.shift)
          ∂cellMarked (cellSide e.M) e.D₁ e.D₂ e.Db e.cc :=
        lintegral_mono fun z => lintegral_mono fun ys => (hpt z ys).1
    _ = ∫⁻ Y, incident_H1 e A o (x, u) yext q
          (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E Y.1)) Y.2
          ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
            (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod
            ((Measure.pi fun _ : incident_sAt e A o => e.shift).map
              fun ys => markProb e.M * ∑ i, ys i) := by
        simp only [hmap _ hH1]
        exact incident_marked_prod _ _ _ _ _ hH1
    _ ≤ ENNReal.ofReal K * ∫⁻ Y, incident_H2 e A o (x, u) yext
          (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E Y.1)) Y.2
          ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
            (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod
            ((Measure.pi fun _ : incident_sAt e A o => e.shift).map
              fun ys => markProb e.M * ∑ i, ys i) := by
        refine le_of_eq_of_le ?_ hbd
        refine lintegral_congr fun Y => ?_
        simp only [incident_H1, Set.indicator_apply, Set.mem_ofPred_eq]
    _ = _ := by
        rw [← incident_marked_prod _ _ _ _ _ hH2]
        simp only [← hmap _ hH2, (hpt _ _).2]

end MarkedBound

/-! ### The bound at a closed set -/

section SiteBound

open Anderson2D.Comparison

variable (e : Experiment)

/-- The shifts given the closed set `A`, coordinatewise. -/
def incident_ν (A : Finset (Fin e.m)) (a : Fin e.m) : Measure ℝ :=
  if a ∈ A then e.shift else Measure.dirac 0

/-- The cells and streets. -/
def incident_cells : Measure (incident_Ext e) :=
  (Measure.pi fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
    cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))).prod
    (Measure.pi fun _ : Site e.N => gaussianReal 0 (Real.toNNReal e.M⁻¹))

/-- The law of the cell of one candidate with its status is finite. -/
private theorem incident_cellState_finite :
    IsFiniteMeasure (cellStateLaw (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc)
      (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
  have := incident_stdCell_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  unfold cellStateLaw
  infer_instance

/-- The coordinate laws of the shifts are finite. -/
private theorem incident_ν_finite (A : Finset (Fin e.m)) (a : Fin e.m) :
    IsFiniteMeasure (incident_ν e A a) := by
  have := incident_shift_finite e
  unfold incident_ν
  split_ifs <;> infer_instance

/-- (38.27) at one candidate `o` at the closed set `A`: `E[(|μ_o| + 1{κ_c|G_oo| ≤ q}) d_o] ≤
K E[d_o]` over the cells, the streets and the shifts, for `K` the bridge bound. -/
private theorem incident_site_bound (hL : 1 ≤ cellSide e.M) (hN : 20 * cellSide e.M + 4 ≤ e.N)
    (hPN : candPeriod e.M ∣ e.N) (hLP : 20 * cellSide e.M + 3 < candPeriod e.M)
    (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hac : cellMarked (cellSide e.M) e.D₁ e.D₂ e.Db e.cc ≪ volume)
    (A : Finset (Fin e.m)) (o : candSet e.N (candPeriod e.M) e.c₀) (q K : ℝ)
    (htail : ∀ s : Finset (Fin e.m), s.card ≤ e.ncp →
      IsProbabilityMeasure ((Measure.pi fun _ : s => e.shift).map
        fun ys => markProb e.M * ∑ i, ys i) ∧
      1 / 2 ≤ ((Measure.pi fun _ : s => e.shift).map fun ys => markProb e.M * ∑ i, ys i).real
        {d | |d| ≤ 1 * shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2})
    (hbr : ∀ Q : Matrix (Site e.N) (Site e.N) ℂ, Qᵀ = Q → IsPassive Q →
      (∀ x y, (x ∈ angularTorus_sites e.N (cellSide e.M) o ∨
          y ∈ angularTorus_sites e.N (cellSide e.M) o) →
        Q x y = hopping e.N x y - if x = y then (e.cc.E : ℂ) else 0) →
      IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite e.N (cellSide e.M) o → Site e.N)
        Subtype.val).det →
      ∀ w : Site e.N → ℝ, (∀ v, 0 ≤ w v) →
        (∀ v ∈ angularTorus_sites e.N (cellSide e.M) o, w v = 0) →
      ∀ a b : ℝ, 0 < b → b ≤ a → a ≤ markProb e.M →
      ∀ νd : Measure ℝ, IsProbabilityMeasure νd →
        1 / 2 ≤ νd.real {d | |d| ≤ 1 * shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2} →
        ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw e.χ (shiftCut e.M) b.toNNReal) b
              (1 + 2 * Complex.I * b * (angularTorus_mat e.N (cellSide e.M) o Q
                (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                  Y.1)) Y.2 a)⁻¹ o o)‖ +
            Set.indicator {Y : MarkedVar (cellSide e.M) × ℝ |
              ‖(shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2 : ℂ) *
              (angularTorus_mat e.N (cellSide e.M) o Q (slotCoord (cellSide e.M)
                (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E Y.1)) Y.2 a)⁻¹ o o‖ ≤ q}
              (fun _ => (1 : ℝ)) Y) *
            ∑ v, w v * a * ‖(angularTorus_mat e.N (cellSide e.M) o Q
              (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
          ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
            (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod νd ≤
        ENNReal.ofReal K *
          ∫⁻ Y, ENNReal.ofReal (∑ v, w v * a * ‖(angularTorus_mat e.N (cellSide e.M) o Q
              (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
            ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
              (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod νd) :
    ∫⁻ p, incident_fF e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q o p
        ∂(incident_cells e).prod (Measure.pi (incident_ν e A)) ≤
      ENNReal.ofReal K * ∫⁻ p, incident_fG e A o p
        ∂(incident_cells e).prod (Measure.pi (incident_ν e A)) := by
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have := incident_cellState_finite e
  have := incident_ν_finite e A
  have := incident_cellMarked_finite (cellSide e.M) e.D₁ e.D₂ e.Db e.cc
  have := incident_shift_finite e
  have hμ : (stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc).restrict {q | q.1 = true} =
      (Measure.dirac true).prod
        (ENNReal.ofReal (markProb e.M) • cellMarked (cellSide e.M) e.D₁ e.D₂ e.Db e.cc) :=
    incident_cellLaw_true e.M (markProb e.M) hσ.le e.D₁ e.D₂ e.Db e.cc hac _
  have hpi : Measure.pi (fun i : incident_sAt e A o => incident_ν e A i) =
      Measure.pi (fun _ : incident_sAt e A o => e.shift) := by
    congr 1
    funext i
    simp only [incident_ν, incident_sAt_sub e A o i.2, ↓reduceIte]
  refine incident_cond _ _ (incident_ν e A) o (incident_sAt e A o)
    (incident_fF_meas e A _ q o) (incident_fG_meas e A o) ENNReal.ofReal_ne_top
    fun x u y => ?_
  rw [hpi]
  have hm : ∀ {F : incident_Ext e × (Fin e.m → ℝ) → ℝ≥0∞}, Measurable F →
      Measurable fun c : (Bool × CellCoord (cellSide e.M)) × (ℝ × ℝ) =>
        ∫⁻ ys, F ((Function.update x o c, u), Function.updateFinset y (incident_sAt e A o) ys)
          ∂Measure.pi (fun _ : incident_sAt e A o => e.shift) :=
    fun hF => (hF.comp (((measurable_update x).comp measurable_fst).prodMk measurable_const
      |>.prodMk (measurable_updateFinset.comp measurable_snd))).lintegral_prod_right'
  rw [incident_cell_eq _ _ _ hμ (hm (incident_fF_meas e A _ q o)) (fun c hc =>
      (lintegral_congr fun ys => (incident_unmarked e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q o (x, u) c hc
        (Function.updateFinset y (incident_sAt e A o) ys)).1).trans
        lintegral_zero),
    incident_cell_eq _ _ _ hμ (hm (incident_fG_meas e A o)) (fun c hc =>
      (lintegral_congr fun ys => (incident_unmarked e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q o (x, u) c hc
        (Function.updateFinset y (incident_sAt e A o) ys)).2).trans
        lintegral_zero),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (incident_marked_bound e hL hN hPN hLP he hncp hτ0 hτ1 A o q K
    htail hbr x u y) zero_le

/-- Integrating over the experiment law and the shifts as over the cells, the streets and the
shifts. -/
private theorem incident_law_lintegral (A : Finset (Fin e.m))
    {h : e.Sample × (Fin e.m → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂e.law.prod (stateLaw (fun _ => e.shift) A) =
      ∫⁻ p, h (incident_smp e p.1, p.2) ∂(incident_cells e).prod (Measure.pi (incident_ν e A)) := by
  have := incident_ν_finite e A
  have hE := exposedMap_measurable e.N (cellSide e.M) (candPeriod e.M) e.c₀ (markProb e.M)
  have hst : stateLaw (fun _ => e.shift) A = Measure.pi (incident_ν e A) := rfl
  have hlaw : e.law = (incident_cells e).map
      (exposedMap e.N (cellSide e.M) (candPeriod e.M) e.c₀ (markProb e.M)) := rfl
  rw [hst, lintegral_prod _ hh.aemeasurable,
    lintegral_prod (fun p : incident_Ext e × (Fin e.m → ℝ) => h (incident_smp e p.1, p.2))
      (hh.comp (incident_smp_meas e)).aemeasurable, hlaw,
    lintegral_map (f := fun w => ∫⁻ y, h (w, y) ∂Measure.pi (incident_ν e A))
      hh.lintegral_prod_right' hE]

/-- (38.27) summed over the sites at the closed set `A`: `E[Σ_i (|μ_i| + 1{κ_c|G_ii| ≤ q}) d_i]
≤ K E[d]` over the experiment law and the shifts. -/
private theorem incident_A_bound (hL : 1 ≤ cellSide e.M) (hN : 20 * cellSide e.M + 4 ≤ e.N)
    (hPN : candPeriod e.M ∣ e.N) (hLP : 20 * cellSide e.M + 3 < candPeriod e.M)
    (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hac : cellMarked (cellSide e.M) e.D₁ e.D₂ e.Db e.cc ≪ volume)
    (hdom : e.law.map Prod.fst ≪ volume)
    (A : Finset (Fin e.m)) (q K : ℝ)
    (htail : ∀ s : Finset (Fin e.m), s.card ≤ e.ncp →
      IsProbabilityMeasure ((Measure.pi fun _ : s => e.shift).map
        fun ys => markProb e.M * ∑ i, ys i) ∧
      1 / 2 ≤ ((Measure.pi fun _ : s => e.shift).map fun ys => markProb e.M * ∑ i, ys i).real
        {d | |d| ≤ 1 * shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2})
    (hbr : ∀ o : candSet e.N (candPeriod e.M) e.c₀,
      ∀ Q : Matrix (Site e.N) (Site e.N) ℂ, Qᵀ = Q → IsPassive Q →
      (∀ x y, (x ∈ angularTorus_sites e.N (cellSide e.M) o ∨
          y ∈ angularTorus_sites e.N (cellSide e.M) o) →
        Q x y = hopping e.N x y - if x = y then (e.cc.E : ℂ) else 0) →
      IsUnit (Q.submatrix (Subtype.val : angularTorus_ExtSite e.N (cellSide e.M) o → Site e.N)
        Subtype.val).det →
      ∀ w : Site e.N → ℝ, (∀ v, 0 ≤ w v) →
        (∀ v ∈ angularTorus_sites e.N (cellSide e.M) o, w v = 0) →
      ∀ a b : ℝ, 0 < b → b ≤ a → a ≤ markProb e.M →
      ∀ νd : Measure ℝ, IsProbabilityMeasure νd →
        1 / 2 ≤ νd.real {d | |d| ≤ 1 * shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2} →
        ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw e.χ (shiftCut e.M) b.toNNReal) b
              (1 + 2 * Complex.I * b * (angularTorus_mat e.N (cellSide e.M) o Q
                (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                  Y.1)) Y.2 a)⁻¹ o o)‖ +
            Set.indicator {Y : MarkedVar (cellSide e.M) × ℝ |
              ‖(shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2 : ℂ) *
              (angularTorus_mat e.N (cellSide e.M) o Q (slotCoord (cellSide e.M)
                (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E Y.1)) Y.2 a)⁻¹ o o‖ ≤ q}
              (fun _ => (1 : ℝ)) Y) *
            ∑ v, w v * a * ‖(angularTorus_mat e.N (cellSide e.M) o Q
              (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
          ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
            (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod νd ≤
        ENNReal.ofReal K *
          ∫⁻ Y, ENNReal.ofReal (∑ v, w v * a * ‖(angularTorus_mat e.N (cellSide e.M) o Q
              (slotCoord (cellSide e.M) (markedSample (cellSide e.M) e.cc.fr e.cc.v₀ e.cc.E
                Y.1)) Y.2 a)⁻¹ o v‖ ^ 2)
            ∂(markedPrior (cellSide e.M) e.D₁ e.D₂ e.Db
              (shellResp (cellSide e.M) e.cc.v₀ e.cc.E)).prod νd) :
    ∫⁻ p, ENNReal.ofReal (∑ i, (‖e.copyMean p.1 A p.2 i‖ +
        if shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2 * ‖e.resolvent p.1 A p.2 i i‖ ≤ q
          then 1 else 0) * siteEnergy (e.state p.1 A p.2) i)
        ∂e.law.prod (stateLaw (fun _ => e.shift) A) ≤
      ENNReal.ofReal K * ∫⁻ p, ENNReal.ofReal (transEnergy (e.state p.1 A p.2))
        ∂e.law.prod (stateLaw (fun _ => e.shift) A) := by
  have := incident_ν_finite e A
  have : SFinite (stateLaw (fun _ => e.shift) A) := by
    rw [show stateLaw (fun _ => e.shift) A = Measure.pi (incident_ν e A) from rfl]
    infer_instance
  have hgood := incident_good_ae' e A hdom (stateLaw (fun _ => e.shift) A)
  have hF0 : ∀ (p : e.Sample × (Fin e.m → ℝ)) (i : Site e.N), 0 ≤ (‖e.copyMean p.1 A p.2 i‖ +
      if shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2 * ‖e.resolvent p.1 A p.2 i i‖ ≤ q
        then (1 : ℝ) else 0) * siteEnergy (e.state p.1 A p.2) i := fun p i =>
    mul_nonneg (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num))
      (incident_site_nonneg _ _)
  have hind : ∀ i, Measurable (Set.indicator {p' : e.Sample × (Fin e.m → ℝ) | incident_good e A p'}
      (fun p' => ENNReal.ofReal ((‖e.copyMean p'.1 A p'.2 i‖ +
        if shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2 * ‖e.resolvent p'.1 A p'.2 i i‖ ≤ q
          then 1 else 0) * siteEnergy (e.state p'.1 A p'.2) i))) := fun i =>
    (incident_Fo_meas e A _ q i).ennreal_ofReal.indicator (incident_good_meas' e A)
  calc _ = ∫⁻ p, ∑ i, Set.indicator {p' : e.Sample × (Fin e.m → ℝ) | incident_good e A p'}
          (fun p' => ENNReal.ofReal ((‖e.copyMean p'.1 A p'.2 i‖ +
            if shellResp (cellSide e.M) e.cc.v₀ e.cc.E ^ 2 * ‖e.resolvent p'.1 A p'.2 i i‖ ≤ q
              then 1 else 0) * siteEnergy (e.state p'.1 A p'.2) i)) p
          ∂e.law.prod (stateLaw (fun _ => e.shift) A) := by
        refine lintegral_congr_ae (hgood.mono fun p hp => ?_)
        dsimp only
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hF0 p i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hp]
    _ = ∑ i, ∫⁻ p, incident_fF e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q i p
          ∂(incident_cells e).prod (Measure.pi (incident_ν e A)) := by
        rw [lintegral_finsetSum _ fun i _ => hind i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [incident_law_lintegral e A (hind i)]
        rfl
    _ ≤ ∑ i, ENNReal.ofReal K * ∫⁻ p, incident_fG e A i p
          ∂(incident_cells e).prod (Measure.pi (incident_ν e A)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ candSet e.N (candPeriod e.M) e.c₀
        · exact incident_site_bound e hL hN hPN hLP he hncp hτ0 hτ1 hac A ⟨i, hi⟩ q K htail
            (hbr ⟨i, hi⟩)
        · have h0 : ∀ p, incident_fF e A (shellResp (cellSide e.M) e.cc.v₀ e.cc.E) q i p = 0 := by
            intro p
            have ha : e.absorb (incident_smp e p.1) A i = 0 := by
              simp only [Experiment.absorb, physAbsorb, incident_smp,
                incident_exposed_str_nc e.c₀ _ p.1 hi, zero_mul]
            have hs : siteEnergy (e.state (incident_smp e p.1) A p.2) i = 0 := by
              rw [incident_state_eq]; exact incident_site_zero _ _ _ ha
            unfold incident_fF
            exact Set.indicator_apply_eq_zero.2 fun _ => by
              simp only [hs, mul_zero, ENNReal.ofReal_zero]
          simp only [h0, lintegral_zero, zero_le]
    _ = _ := by
        rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun i _ => incident_fG_meas e A i,
          incident_law_lintegral e A ((incident_trans_meas e A).ennreal_ofReal)]
        congr 1
        refine lintegral_congr fun p => ?_
        rw [transEnergy_eq_sum_siteEnergy, ENNReal.ofReal_sum_of_nonneg
          (fun i _ => incident_site_nonneg _ i)]
        rfl

end SiteBound

/-! ### From the bound at each closed set to the real-time means -/

section MeanBound

variable (e : Experiment)

/-- A bound `∫⁻ F ≤ ε ∫⁻ d` over the experiment law and the shifts at every closed set gives
`E Σ_i (|μ_i| + 1{κ_c |G_ii| ≤ q}) d_i ≤ ε E d(s)` at every time `s ≥ 0`. -/
private theorem incident_mean_bound (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {κc q ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ A : Finset (Fin e.m),
      ∫⁻ p, ENNReal.ofReal (∑ i, (‖e.copyMean p.1 A p.2 i‖ +
          if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
            siteEnergy (e.state p.1 A p.2) i) ∂e.law.prod (stateLaw (fun _ => e.shift) A) ≤
        ENNReal.ofReal ε * ∫⁻ p, ENNReal.ofReal (transEnergy (e.state p.1 A p.2))
          ∂e.law.prod (stateLaw (fun _ => e.shift) A))
    {s : ℝ} (hs : 0 ≤ s) :
    e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i) s ≤
      ε * e.mean (fun w A y => transEnergy (e.state w A y)) s := by
  have hν : IsProbabilityMeasure e.shift := incident_shiftLaw_prob he _ _
  have hfin := incident_law_finite e
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  set Fw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
      siteEnergy (e.state w A y) i with hFw
  set Dw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    transEnergy (e.state w A y) with hDw
  set B₁ : ℝ := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) with hB₁
  set B : ℝ := (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 /
    (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) + B₁ with hB
  have hF0 : ∀ w A y, 0 ≤ Fw w A y := fun w A y =>
    Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (norm_nonneg _)
      (by split_ifs <;> norm_num)) (incident_site_nonneg _ _)
  have hD0 : ∀ w A y, 0 ≤ Dw w A y := fun w A y =>
    Finset.sum_nonneg fun i _ => incident_site_nonneg (e.state w A y) i
  have hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Fw w A y| ≤ B := fun w hw A y => by
    rw [abs_of_nonneg (hF0 w A y)]
    exact incident_F_le e hncp hτ0 hτ1 hw A y κc q
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 /
      (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) := by
    have := mul_pos hβ hτ0
    positivity
  have hDb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Dw w A y| ≤ B := fun w hw A y => by
    obtain ⟨h0, h1⟩ := incident_trans_le e hτ0.le hτ1.le hw A y
    rw [abs_of_nonneg h0]
    linarith
  have hFm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Fw p.1 A p.2 :=
    fun A => incident_F_meas e A κc q
  have hDm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Dw p.1 A p.2 :=
    fun A => incident_trans_meas e A
  have hmF : e.mean Fw s = clockMix (fun _ => e.shift) (fun A y => ∫ w, Fw w A y ∂e.law) s :=
    incident_mean_eq e Fw hFm hFb s
  have hmD : e.mean Dw s = clockMix (fun _ => e.shift) (fun A y => ∫ w, Dw w A y ∂e.law) s :=
    incident_mean_eq e Dw hDm hDb s
  rw [hmF, hmD]
  unfold clockMix
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  have hw : 0 ≤ clockWeight e.m s A := by
    unfold clockWeight
    have : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
      linarith
    positivity
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have hst : IsFiniteMeasure (stateLaw (fun _ => e.shift) A) := by
    unfold stateLaw
    have : ∀ a : Fin e.m, IsFiniteMeasure (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
      fun a => by split_ifs <;> infer_instance
    infer_instance
  have hiF := incident_int_prod e (hFm A) (fun w hw y => hFb w hw A y)
    (stateLaw (fun _ => e.shift) A)
  have hiD := incident_int_prod e (hDm A) (fun w hw y => hDb w hw A y)
    (stateLaw (fun _ => e.shift) A)
  have e1 := integral_prod_symm (fun p : e.Sample × (Fin e.m → ℝ) => Fw p.1 A p.2) hiF
  have e2 := integral_prod_symm (fun p : e.Sample × (Fin e.m → ℝ) => Dw p.1 A p.2) hiD
  have e3 := integral_eq_lintegral_of_nonneg_ae
    (f := fun p : e.Sample × (Fin e.m → ℝ) => Fw p.1 A p.2)
    (μ := e.law.prod (stateLaw (fun _ => e.shift) A))
    (ae_of_all _ fun p => hF0 p.1 A p.2) hiF.aestronglyMeasurable
  have e4 := integral_eq_lintegral_of_nonneg_ae
    (f := fun p : e.Sample × (Fin e.m → ℝ) => Dw p.1 A p.2)
    (μ := e.law.prod (stateLaw (fun _ => e.shift) A))
    (ae_of_all _ fun p => hD0 p.1 A p.2) hiD.aestronglyMeasurable
  have hfinD : ∫⁻ p, ENNReal.ofReal (Dw p.1 A p.2)
      ∂e.law.prod (stateLaw (fun _ => e.shift) A) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (f := fun p : e.Sample × (Fin e.m → ℝ) => Dw p.1 A p.2)
      (μ := e.law.prod (stateLaw (fun _ => e.shift) A))
      (ae_of_all _ fun p => hD0 p.1 A p.2)).1 hiD.hasFiniteIntegral).ne
  rw [← e1, ← e2, e3, e4]
  calc (∫⁻ p, ENNReal.ofReal (Fw p.1 A p.2) ∂e.law.prod (stateLaw (fun _ => e.shift) A)).toReal
      ≤ (ENNReal.ofReal ε * ∫⁻ p, ENNReal.ofReal (Dw p.1 A p.2)
          ∂e.law.prod (stateLaw (fun _ => e.shift) A)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinD) (hA A)
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε]

end MeanBound

/-! ### Scales -/

section Scales

/-- The scale facts used for (38.27) [eq:AC10] at large `M`: once
`C' L_c² (log M + L_c^{1/10}) ≤ P/(10 log M)` with `C' = 2C + log(2C_s + 1) + 620 + |log c₀| + 1`,
`ε_c ≥ e^{-C L_c^{1/10}}` gives `(2C_s + 1) σ ≤ ε_c²` and `σ ≤ c₀ M^{-620}`, `σ = e^{-P}`. -/
private theorem incident_scale {M C Cs c₀ ε : ℝ} (hM : 3 ≤ M) (hCs : 0 < Cs) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hL : 1 ≤ cellSide M)
    (hsc : (2 * C + Real.log (2 * Cs + 1) + 620 + |Real.log c₀| + 1) * (cellSide M : ℝ) ^ 2 *
        (Real.log M + (cellSide M : ℝ) ^ (1 / 10 : ℝ)) ≤ 1 / 10 * transP M / Real.log M)
    (hε : Real.exp (-(C * (cellSide M : ℝ) ^ (1 / 10 : ℝ))) ≤ ε) :
    (2 * Cs + 1) * markProb M ≤ ε ^ 2 ∧ markProb M ≤ c₀ * shiftCut M := by
  have hM0 : 0 < M := by linarith
  have hlM : 1 ≤ Real.log M := by
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hM)
  have hP0 : 0 < transP M := by unfold transP transD; positivity
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hL
  have hLt : 1 ≤ (cellSide M : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL2 : (1 : ℝ) ≤ (cellSide M : ℝ) ^ 2 := one_le_pow₀ hL1
  have hK2 : 0 ≤ Real.log (2 * Cs + 1) := Real.log_nonneg (by linarith)
  have habs : 0 ≤ |Real.log c₀| := abs_nonneg _
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = 2 * C + Real.log (2 * Cs + 1) + 620 + |Real.log c₀| + 1 :=
    ⟨_, rfl⟩
  rw [← hCp] at hsc
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  obtain ⟨Lt, hLt'⟩ : ∃ Lt, Lt = (cellSide M : ℝ) ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  rw [← hLt'] at hsc hε hLt
  have hP : Cp * (Real.log M + Lt) ≤ transP M := by
    have h1 : Cp * (Real.log M + Lt) ≤ Cp * (cellSide M : ℝ) ^ 2 * (Real.log M + Lt) := by
      have : 0 ≤ Cp * (Real.log M + Lt) := mul_nonneg hCp0 (by linarith)
      nlinarith
    have h2 : 1 / 10 * transP M / Real.log M ≤ transP M := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hσ : markProb M = Real.exp (-transP M) := rfl
  constructor
  · have hA : 2 * C * Lt + Real.log (2 * Cs + 1) ≤ transP M := by
      have : (2 * C + Real.log (2 * Cs + 1)) * Lt ≤ Cp * (Real.log M + Lt) := by
        have h3 : 2 * C + Real.log (2 * Cs + 1) ≤ Cp := by rw [hCp]; linarith
        have h4 : 0 ≤ Cp * Real.log M := mul_nonneg hCp0 (by linarith)
        nlinarith
      nlinarith
    have he : (2 * Cs + 1) * markProb M ≤ Real.exp (-(C * Lt)) ^ 2 := by
      rw [hσ, ← Real.exp_log (show (0 : ℝ) < 2 * Cs + 1 by linarith), ← Real.exp_add,
        ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    exact he.trans (pow_le_pow_left₀ (Real.exp_pos _).le hε 2)
  · have hA : 620 * Real.log M + |Real.log c₀| ≤ transP M := by
      have : (620 + |Real.log c₀|) * Real.log M ≤ Cp * (Real.log M + Lt) := by
        have h3 : 620 + |Real.log c₀| ≤ Cp := by rw [hCp]; linarith
        have h4 : 0 ≤ Cp * Lt := mul_nonneg hCp0 (by linarith)
        nlinarith
      nlinarith
    rw [hσ, shiftCut, Real.rpow_def_of_pos hM0, ← Real.exp_log hc₀, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := neg_abs_le (Real.log c₀)
    linarith

/-- The cell side `L_c = ⌈M^{1/5}⌉` is at least `1` and at least `k` once `k^5 ≤ M`, and
`L_c^{-3100} ≤ M^{-620}`. -/
private theorem incident_side {M : ℝ} (hM : 1 ≤ M) {k : ℕ} (hk : (k : ℝ) ^ 5 ≤ M) :
    1 ≤ cellSide M ∧ k ≤ cellSide M ∧ (cellSide M : ℝ) ^ (-(3100 : ℝ)) ≤ shiftCut M := by
  have hM0 : 0 < M := by linarith
  have hr : 0 < M ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hceil : M ^ (1 / 5 : ℝ) ≤ (cellSide M : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hr).ne', ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity) hk (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    have e : ((k : ℝ) ^ 5) ^ (1 / 5 : ℝ) = k := by
      rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (by norm_num)
    rw [e] at h
    exact_mod_cast h.trans hceil
  · have h := Real.rpow_le_rpow_of_nonpos hr hceil (show (-(3100 : ℝ)) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul hM0.le, show (1 / 5 : ℝ) * -(3100) = -(620 : ℝ) by norm_num] at h

/-- `C (x + L^C q z) ≤ max(C, 1) (x + L^{max(C, 1)} q z)` for `x, q, z ≥ 0` and `L ≥ 1`. -/
private theorem incident_K_le {C x q z L : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hL : 1 ≤ L) :
    C * (x + L ^ C * q * z) ≤ max C 1 * (x + L ^ (max C 1) * q * z) := by
  have hm : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : 0 ≤ x + L ^ (max C 1) * q * z :=
    add_nonneg hx (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hq) hz)
  have hR' : 0 ≤ x + L ^ C * q * z :=
    add_nonneg hx (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hq) hz)
  rcases le_or_gt C 0 with hC | hC
  · have h1 : C * (x + L ^ C * q * z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hR'
    exact h1.trans (mul_nonneg hm.le hR)
  · have h1 : L ^ C ≤ L ^ (max C 1) := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
    have h2 : x + L ^ C * q * z ≤ x + L ^ (max C 1) * q * z := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hq hz)
      nlinarith
    calc C * (x + L ^ C * q * z) ≤ max C 1 * (x + L ^ C * q * z) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hR'
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

end Scales

/-- (41.9) on the experiment (proved with (38.27)): with `κ_c = ε_c²`, `q = ε_c`
and `ε = e^{−c L_c^{.1}}`, uniformly in the side, translate, copy count, residual and time. -/
theorem incident_power {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ Db C₀' C₁ : ℝ)
    (L₁ : ℕ) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hDb : 4 ≤ Db) (h₁ : 5 * Db + 3 ≤ C₀') (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀')
    (hpath : ShellPathHyp (1 / 100) C₀' (κ / 4) 6 C₁ L₁) :
    ∃ D₂₀ : ℝ, 2 * C₀ + 5 ≤ D₂₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ c' : ℝ, 0 < c' ∧ ∃ M₀ : ℝ,
    ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∀ (N : ℕ) [NeZero N], candPeriod M ∣ N → ∀ (c₀ : Site N) (ncp : ℕ) (τ T : ℝ),
      0 < ncp → 0 < τ → τ < 1 → 0 ≤ T →
      IncidentHyp (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ)
        (shellResp (cellSide M) cc.v₀ cc.E ^ 2) (shellResp (cellSide M) cc.v₀ cc.E)
        (Real.exp (-(c' * (cellSide M : ℝ) ^ (1 / 10 : ℝ)))) T := by
  obtain ⟨c₀', Cb, D₂b, hc₀', hbrg⟩ := Comparison.angularTorus_bridge hχ κ C₀ D₁ Db C₀' C₁ 1 L₁ hκ hC₀ hD₁
    hDb h₁ h₂ zero_le_one hpath
  obtain ⟨Cs, hCs, hshift⟩ := shift_sum_tail hχ
  refine ⟨max D₂b (2 * C₀ + 5), le_max_right _ _, fun D₂ hD₂ => ⟨c / 2, by positivity, ?_⟩⟩
  obtain ⟨L₀b, hL₀b⟩ := hbrg D₂ (le_trans (le_max_left _ _) hD₂)
  have hD₂5 : 2 * C₀ + 5 ≤ D₂ := le_trans (le_max_right _ _) hD₂
  obtain ⟨L₀t, hL₀t⟩ := angular_total c (max Cb 1) hc
  obtain ⟨M₁, hM₁⟩ := exposed_dominated hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂5 hDb
  obtain ⟨M₂, hM₂⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂5 hDb 1 one_pos
  have hK2 : 0 ≤ Real.log (2 * Cs + 1) := Real.log_nonneg (by linarith)
  obtain ⟨M₃, hM₃⟩ := scales_eventually
    (2 * C + Real.log (2 * Cs + 1) + 620 + |Real.log c₀'| + 1) (by positivity) (1 / 10)
    (by norm_num) le_rfl
  refine ⟨max (max M₁ M₂) (max M₃ (max 3 (((max L₀b L₀t : ℕ) : ℝ) ^ 5))),
    fun M hM cc hadm N _ hPN c₀ ncp τ T hncp hτ0 hτ1 _ => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM2 : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM3 : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM4 : (3 : ℝ) ≤ M := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM5 : ((max L₀b L₀t : ℕ) : ℝ) ^ 5 ≤ M := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM0 : 0 < M := by linarith
  obtain ⟨hL, hLk, hLA⟩ := incident_side (by linarith) hM5
  have hσ : 0 < markProb M := Real.exp_pos _
  have hAs : 0 < shiftCut M := Real.rpow_pos_of_pos hM0 _
  have hLP : 20 * cellSide M + 3 < candPeriod M := by unfold candPeriod; omega
  have hNL : 20 * cellSide M + 4 ≤ N := by
    obtain ⟨k, hk⟩ := hPN
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact NeZero.ne N (by rw [hk, mul_zero])
    have : candPeriod M ≤ N := by
      rw [hk]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
    unfold candPeriod at this
    omega
  have hdom := (hM₁ M hM1 cc hadm N hPN c₀ (fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ)))
    (fun _ => inferInstance)).1
  have hac := (hM₂ M hM2 cc hadm).1
  have hε : 0 < shellResp (cellSide M) cc.v₀ cc.E :=
    lt_of_lt_of_le (Real.exp_pos _) hadm.resp_lower
  have hε1 : shellResp (cellSide M) cc.v₀ cc.E ≤ 1 :=
    hadm.resp_upper.trans (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
  obtain ⟨hsc1, hsc2⟩ := incident_scale hM4 hCs hc₀' hC hL
    (hM₃ M hM3).2.2.2.2.2.2.2.2.1 hadm.resp_lower
  have hσA : markProb M ≤ shiftCut M := (hM₃ M hM3).1
  have hσε : markProb M ≤ shellResp (cellSide M) cc.v₀ cc.E ^ 2 := by nlinarith
  have hsmall : Cs * (markProb M / (1 * shellResp (cellSide M) cc.v₀ cc.E ^ 2)) ≤ 1 / 2 := by
    rw [one_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hKt := hL₀t (cellSide M) (le_trans (le_max_right _ _) hLk)
    (shellResp (cellSide M) cc.v₀ cc.E) (shiftCut M) hε.le hadm.resp_upper hLA
  have hL1 : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hL
  have hx : 0 ≤ shellResp (cellSide M) cc.v₀ cc.E / shiftCut M := by positivity
  have hz : 0 ≤ Real.exp ((cellSide M : ℝ) ^ (1 / 50 : ℝ)) := (Real.exp_pos _).le
  have hrest : 0 ≤ (cellSide M : ℝ) ^ (max Cb 1) * shellResp (cellSide M) cc.v₀ cc.E *
      Real.exp ((cellSide M : ℝ) ^ (1 / 50 : ℝ)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hε.le) hz
  have hm1 : (1 : ℝ) ≤ max Cb 1 := le_max_right _ _
  have he2 : shellResp (cellSide M) cc.v₀ cc.E ^ 2 /
      (shiftCut M * shellResp (cellSide M) cc.v₀ cc.E) =
      shellResp (cellSide M) cc.v₀ cc.E / shiftCut M := by
    field_simp
  have hnβ : (ncp : ℝ) * copyBeta τ ncp ≤ 1 := by
    have : (ncp : ℝ) * copyBeta τ ncp = 1 - τ := by
      have : (ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
      unfold copyBeta
      field_simp
    linarith
  unfold IncidentHyp
  refine ⟨?_, fun s hs => incident_mean_bound (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ) hχ
    hncp hτ0 hτ1 (Real.exp_pos _).le (fun A => ?_) hs.1⟩
  · show shellResp (cellSide M) cc.v₀ cc.E ^ 2 /
        (shellResp (cellSide M) cc.v₀ cc.E * shiftCut M) ≤ _
    rw [mul_comm, he2]
    refine le_trans ?_ hKt
    nlinarith
  · refine incident_A_bound (Experiment.mk χ M D₁ D₂ Db cc N c₀ ncp τ) hL hNL hPN hLP hχ hncp
      hτ0 hτ1 hac hdom A (shellResp (cellSide M) cc.v₀ cc.E) _ (fun S hS => ?_) ?_
    · exact incident_tail hχ (fun n b σ A h hA hb hσ hh S =>
        (hshift n b σ A h hA hb hσ hh S).1) ncp (by rw [Fintype.card_coe]; exact hS)
        (incident_beta_nonneg hτ1.le) hnβ hσ hσA (by positivity) hsmall
    · intro o Q hQs hQp hQ hX w hw0 hws a b hb0 hba haσ νd hνd hhalf
      obtain ⟨a₀, hcd⟩ := hadm.data
      have hB := hL₀b (cellSide M) (le_trans (le_max_left _ _) hLk) cc.fr cc.v₀ cc.E a₀ hcd N
        hNL o Q hQs hQp hQ hX w hw0 hws a b (shiftCut M) (shellResp (cellSide M) cc.v₀ cc.E)
        hb0 hba (haσ.trans hσε) hAs ((div_le_iff₀ hAs).2 (by linarith)) hε hε1 νd hνd hhalf
      refine hB.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
      rw [he2]
      exact (incident_K_le hx hε.le hz hL1).trans hKt

/-- The drift corollary of (41.9) with (37.5): `f̄(s) ≤ e^{4εs} f̄(0)` on `[0, T]`. -/
theorem energy_growth (e : Experiment) (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {κc q ε T : ℝ} (hε : 0 ≤ ε)
    (h : IncidentHyp e κc q ε T) :
    ∀ s ∈ Set.Icc 0 T, e.energy s ≤ Real.exp (4 * ε * s) * e.energy 0 := by
  have _ : 0 ≤ ε := hε
  have hν : IsProbabilityMeasure e.shift := incident_shiftLaw_prob he _ _
  have hfin := incident_law_finite e
  have hνa : ∀ a : Fin e.m, IsProbabilityMeasure ((fun _ => e.shift) a) := fun _ => hν
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  set B₁ : ℝ := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) with hB₁
  set B : ℝ := (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 /
    (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) + B₁ with hB
  have hB₂ : 0 ≤ (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 /
      (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) := by
    have := mul_pos hβ hτ0
    positivity
  set Fw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
      siteEnergy (e.state w A y) i with hFw
  set Rw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    ∑ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i with hRw
  set Dw : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun w A y =>
    transEnergy (e.state w A y) with hDw
  have hRF : ∀ w A y, Rw w A y ≤ Fw w A y := by
    intro w A y
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ?_ (incident_site_nonneg _ i)
    have : (0 : ℝ) ≤ if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0 := by
      split_ifs <;> norm_num
    linarith
  have hR0 : ∀ w A y, 0 ≤ Rw w A y := fun w A y =>
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (incident_site_nonneg _ i)
  have hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Fw w A y| ≤ B := by
    intro w hw A y
    rw [abs_of_nonneg ((hR0 w A y).trans (hRF w A y))]
    exact incident_F_le e hncp hτ0 hτ1 hw A y κc q
  have hRb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Rw w A y| ≤ B := by
    intro w hw A y
    rw [abs_of_nonneg (hR0 w A y)]
    exact (hRF w A y).trans (incident_F_le e hncp hτ0 hτ1 hw A y κc q)
  have hDb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |Dw w A y| ≤ B := by
    intro w hw A y
    obtain ⟨h0, h1⟩ := incident_trans_le e hτ0.le hτ1.le hw A y
    rw [abs_of_nonneg h0]
    linarith
  have hFm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Fw p.1 A p.2 :=
    fun A => incident_F_meas e A κc q
  have hRm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Rw p.1 A p.2 :=
    fun A => incident_R_meas e A
  have hDm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Dw p.1 A p.2 :=
    fun A => incident_trans_meas e A
  set D : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y => ∫ w, Dw w A y ∂e.law with hD
  set R : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y => ∫ w, Rw w A y ∂e.law with hR
  set F : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y => ∫ w, Fw w A y ∂e.law with hF
  have hmeanD : ∀ s, e.mean Dw s = clockMix (fun _ => e.shift) D s := fun s =>
    incident_mean_eq e Dw hDm hDb s
  have hmeanF : ∀ s, e.mean Fw s = clockMix (fun _ => e.shift) F s := fun s =>
    incident_mean_eq e Fw hFm hFb s
  set K : ℝ := B * e.law.real Set.univ with hK
  have hDK : ∀ A y, |D A y| ≤ K := fun A y =>
    incident_abs_int e (fun w hw y => hDb w hw A y) y
  have hRK : ∀ A y, |R A y| ≤ K := fun A y =>
    incident_abs_int e (fun w hw y => hRb w hw A y) y
  have hFK : ∀ A y, |F A y| ≤ K := fun A y =>
    incident_abs_int e (fun w hw y => hFb w hw A y) y
  have hgen : ∀ A y, Anderson2D.Clock.clockGen (fun _ => e.shift) (fun A y _ => D A y) A y 0 ≤
      4 * R A y := by
    intro A y
    unfold Anderson2D.Clock.clockGen
    set g : Fin e.m → ℝ × e.Sample → ℝ := fun a p =>
      Dw p.2 (insert a A) (Function.update y a p.1) - Dw p.2 A y with hg
    have hgm : ∀ a, Measurable (g a) := by
      intro a
      have h1 : Measurable fun p : ℝ × e.Sample =>
          Dw p.2 (insert a A) (Function.update y a p.1) :=
        (hDm (insert a A)).comp (f := fun p : ℝ × e.Sample => (p.2, Function.update y a p.1))
          (measurable_snd.prodMk ((measurable_update y).comp measurable_fst))
      have h2 : Measurable fun p : ℝ × e.Sample => Dw p.2 A y :=
        (hDm A).comp (f := fun p : ℝ × e.Sample => (p.2, y))
          (measurable_snd.prodMk measurable_const)
      exact h1.sub h2
    have hgi : ∀ a, Integrable (g a) (e.shift.prod e.law) := by
      intro a
      refine Integrable.of_bound (hgm a).aestronglyMeasurable (2 * B) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (incident_law_good e)] with p hp
      rw [Real.norm_eq_abs]
      have h1 := hDb p.2 hp (insert a A) (Function.update y a p.1)
      have h2 := hDb p.2 hp A y
      calc |g a p| ≤ |Dw p.2 (insert a A) (Function.update y a p.1)| + |Dw p.2 A y| :=
            abs_sub _ _
        _ ≤ 2 * B := by linarith
    have hswap : ∀ a ∈ Aᶜ, ∫ z, (D (insert a A) (Function.update y a z) - D A y) ∂e.shift =
        ∫ w, ∫ z, g a (z, w) ∂e.shift ∂e.law := by
      intro a _
      rw [← integral_integral_swap (f := fun z w => g a (z, w)) (hgi a)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      exact (integral_sub (incident_int_w e (hDm (insert a A))
        (fun w hw y => hDb w hw (insert a A) y) (Function.update y a z))
        (incident_int_w e (hDm A) (fun w hw y => hDb w hw A y) y)).symm
    rw [Finset.sum_congr rfl hswap, ← integral_finsetSum _ fun a _ =>
      (hgi a).integral_prod_right]
    rw [show 4 * R A y = ∫ w, 4 * Rw w A y ∂e.law from (integral_const_mul _ _).symm]
    refine integral_mono_ae (integrable_finsetSum _ fun a _ => (hgi a).integral_prod_right)
      ((incident_int_w e (hRm A) (fun w hw y => hRb w hw A y) y).const_mul 4) ?_
    filter_upwards [incident_law_good e] with w hw
    refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_)
      (incident_gen_pt e hncp hτ0 hτ1 hw A y)
    have hz : Integrable (fun z => Dw w (insert a A) (Function.update y a z)) e.shift :=
      Integrable.of_bound ((hDm (insert a A)).comp
        (measurable_const.prodMk (measurable_update y))).aestronglyMeasurable B
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; exact hDb w hw (insert a A) (Function.update y a z))
    simp only [hg]
    rw [integral_sub hz (integrable_const _), integral_const, probReal_univ, one_smul]
  have hSC3 : ∀ s ∈ Set.Icc 0 T, clockMix (fun _ => e.shift) R s ≤
      ε * clockMix (fun _ => e.shift) D s := by
    intro s hs
    have hle : ∀ A y, R A y ≤ F A y := fun A y =>
      integral_mono (incident_int_w e (hRm A) (fun w hw y => hRb w hw A y) y)
        (incident_int_w e (hFm A) (fun w hw y => hFb w hw A y) y) (fun w => hRF w A y)
    calc clockMix (fun _ => e.shift) R s ≤ clockMix (fun _ => e.shift) F s :=
          incident_clockMix_mono e (fun A => incident_meas_y e (hFm A))
            (fun A => incident_meas_y e (hRm A)) hFK hRK hle hs.1
      _ = e.mean Fw s := (hmeanF s).symm
      _ ≤ ε * e.mean Dw s := h.2 s hs
      _ = ε * clockMix (fun _ => e.shift) D s := by rw [hmeanD]
  have hdrift := energy_drift (fun _ => e.shift) (D := D) (R := R) (Db := K)
    (fun A => incident_meas_y e (hDm A)) hDK (fun A => incident_meas_y e (hRm A)) hRK hgen hSC3
  intro s hs
  unfold Experiment.energy
  rw [show (fun w A y => transEnergy (e.state w A y)) = Dw from rfl, hmeanD s, hmeanD 0]
  have hN : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  calc ((e.N : ℝ) ^ 2)⁻¹ * clockMix (fun _ => e.shift) D s
      ≤ ((e.N : ℝ) ^ 2)⁻¹ * (Real.exp (4 * ε * s) * clockMix (fun _ => e.shift) D 0) :=
        mul_le_mul_of_nonneg_left (hdrift s hs) hN
    _ = Real.exp (4 * ε * s) * (((e.N : ℝ) ^ 2)⁻¹ * clockMix (fun _ => e.shift) D 0) := by
        ring

end Anderson2D.Variation
