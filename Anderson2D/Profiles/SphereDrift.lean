module

public import Anderson2D.Variation.VectorData
public import Anderson2D.Variation.Incident
public import Anderson2D.Profiles.Sphere

/-!
# The drift of the sphere tests and the angular cost, (42.5) and (42.6)

The weights `η_i = |μ_i| + 1 − ω_i + p_i` at a physical state; the drift of the sphere test
`Q_n` in generator form, its squared jump rate and its jump size at every admissible physical
state; and the time-integrated angular cost on the experiment under the incident power estimate.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling

/-- `η_i = |μ_i| + 1 − ω_i + p_i` at a physical state. -/
def etaPhys {N : ℕ} [NeZero N] {ncp : ℕ} (ν : Measure ℝ) (τ : ℝ) (A : Finset (Site N × Fin ncp))
    (S : Matrix (Site N) (Site N) ℂ) (i : Site N) : ℝ :=
  (if 0 < openCount A i then
      ‖closeMean ν (copyBeta τ ncp) (1 + (copyP τ A i : ℂ) * (S - 1) i i)‖ else 0) +
    1 - copyOmega τ A i + copyP τ A i

/-! ### Scattering matrices and copy fractions -/

section Basic

open Anderson2D.Boundary Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable {N : ℕ} [NeZero N]

/-- The entries of `S − 1 = 2i √a G √a`. -/
private theorem sd_scat_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) :
    (scatMatrix H a E 0 - 1) x y = 2 * Complex.I * ((Real.sqrt (a x) : ℝ) : ℂ) *
      scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem sd_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- The chord distances are nonnegative. -/
private theorem sd_chordSq_nonneg (x y : Site N) : 0 ≤ chordSq N x y :=
  le_trans (by positivity) (chordSq_ge_torusDist x y)

/-- The site energies are nonnegative. -/
private theorem sd_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sd_chordSq_nonneg i j)

/-- Each row of a unitary matrix has unit norm. -/
private theorem sd_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `Σ_j |S_ij − δ_ij|² = 2(1 − Re S_ii)` for unitary `S`. -/
private theorem sd_alpha_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
  have hrow := sd_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
  ring

/-- `d_i ≤ (16N²/π²)(1 − Re S_ii)` for unitary `S`. -/
private theorem sd_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hsum := sd_alpha_eq hS i
  have hdiam : ∀ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤
      ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
        Finset.sum_le_sum fun j _ => hdiam j
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring

/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem sd_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ‖S i i‖ ≤ 1 := by
  have hrow := sd_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

/-- `d_i ≤ 32N²/π²` for unitary `S`. -/
private theorem sd_site_le' {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) : siteEnergy S i ≤ 32 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by
  have h1 := sd_site_le hS i
  have h2 : -1 ≤ (S i i).re := by
    have := Complex.abs_re_le_norm (S i i)
    have := sd_diag_le hS i
    have := neg_abs_le (S i i).re
    linarith
  have h3 : 0 ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show 1 - (S i i).re ≤ 2 by linarith) h3
  have h5 : 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * 2 = 32 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by ring
  linarith

/-- `|μ| ≤ 1/(1 − |b|)` for a probability law of the shift and `|b| < 1`. -/
private theorem sd_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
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
private theorem sd_mean_site_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * siteEnergy S i ≤
      16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
  have hd := sd_site_le hS i
  have hd0 := sd_site_nonneg S i
  have hs := sd_diag_le hS i
  set s := S i i with hsdef
  have hR : 0 < 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    positivity
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have : siteEnergy S i = 0 :=
      le_antisymm (by rw [heq, sub_self, mul_zero] at hd; exact hd) hd0
    rw [this, mul_zero]
    exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by
    have : 0 < 1 - s.re := by linarith
    have : 0 < 1 - p := by linarith
    positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ := sd_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by
      have : 0 < 1 - s.re := by linarith
      have : 0 < 1 - p := by linarith
      positivity) hbsq
  calc ‖closeMean ν β b‖ * siteEnergy S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) *
          (16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - s.re)) :=
        mul_le_mul (hμ.trans (h2.trans h3)) hd hd0 (by
          have : 0 < 1 - s.re := by linarith
          have : 0 < 1 - p := by linarith
          positivity)
    _ = 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
        have : 1 - s.re ≠ 0 := by linarith
        have : 1 - p ≠ 0 := by linarith
        field_simp

end Basic

section ShiftLaw

variable {χ : ℝ → ℝ}

/-- A shift cutoff takes values in `[0, 1]`. -/
private theorem sd_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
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
private theorem sd_cauchy_Icc_ne {t : ℝ} (ht : 0 < t) (b : ℝ≥0) :
    ProbabilityTheory.cauchyMeasure 0 b (Set.Icc (-t) t) ≠ 0 := by
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    rw [ProbabilityTheory.cauchyMeasure_zero_scale, Measure.dirac_apply' _ measurableSet_Icc,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Icc (-t) t from ⟨by linarith, ht.le⟩)]
    simp
  · rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hb, Ne, withDensity_apply_eq_zero'
      (ProbabilityTheory.measurable_cauchyPDF 0 b).aemeasurable]
    have : {x : ℝ | ProbabilityTheory.cauchyPDF 0 b x ≠ 0} ∩ Set.Icc (-t) t = Set.Icc (-t) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      rw [ProbabilityTheory.cauchyPDF_def, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact ProbabilityTheory.cauchyPDF_pos 0 hb x
    rw [this, Real.volume_Icc]
    simp [ht]

/-- The law `ν_b` of (37.3) [ph:shift] is a probability law for every cutoff. -/
private theorem sd_shiftLaw_prob (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    IsProbabilityMeasure (shiftLaw χ A b) := by
  have hne : ((ProbabilityTheory.cauchyMeasure 0 b).withDensity
      fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠ 0 := by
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
    exact sd_cauchy_Icc_ne (by linarith) b h1
  have hnt : ((ProbabilityTheory.cauchyMeasure 0 b).withDensity
      fun y => ENNReal.ofReal (χ (y / A))) Set.univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Set.univ, 1 ∂(ProbabilityTheory.cauchyMeasure 0 b))
      (by simp) ?_
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sd_chi_mem hχ _).2
  refine ⟨?_⟩
  unfold shiftLaw
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne hnt

end ShiftLaw

section CopyFrac

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- At most `n_cp` copies are open. -/
private theorem sd_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem sd_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem sd_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (sd_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- `p ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem sd_copyP_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (sd_beta_nonneg hτ1) (sd_copyT_nonneg hτ0 hτ1 A i)

/-- `0 ≤ ω ≤ 1` for `0 < τ ≤ 1`. -/
private theorem sd_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := sd_beta_nonneg hτ1
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn
    unfold copyT; linarith
  refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  unfold copyOmega copyP
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  linarith

/-- With an open copy, `0 < p < 1`. -/
private theorem sd_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT
    nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  refine ⟨div_pos hβ ht0, ?_⟩
  rw [copyP, div_lt_one ht0]; linarith

end CopyFrac

/-! ### One closure of an open copy, (37.4) -/

section CloseStep

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The Hamiltonian after closures depends on the shifts of the closed copies only. -/
private theorem sd_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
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
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem sd_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  have hc : openCount (insert (i, k₀) A) x = openCount A x := by
    unfold openCount
    congr 1
    ext k
    simp [h]
  unfold copyT
  rw [hc]

/-- A closure at a site of strength `0` leaves the state unchanged. -/
private theorem sd_state_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} (τ : ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσ : σ i = 0)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) Y E = physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) Y = physHam H σ A Y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Finset.mem_insert, hx]
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · rw [sd_copyT_of_ne k₀ hx]
  unfold physCopyState
  rw [h1, h2]

/-- The rows of `S − 1` at a site of strength `0` vanish. -/
private theorem sd_scat_row_zero (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) {i : Site N} (hi : a i = 0) (j : Site N) : (scatMatrix H a E 0 - 1) i j = 0 := by
  rw [sd_scat_sub_one, hi]
  simp

/-- `2p(1 − p)(1 − Re s) ≤ 1 − |1 + p(s − 1)|²` for `|s| ≤ 1`. -/
private theorem sd_b_sq {s : ℂ} (hs : ‖s‖ ≤ 1) (p : ℝ) :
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
private theorem sd_hd {s : ℂ} (hs : ‖s‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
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
  · have hb := sd_b_sq hs p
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

end CloseStep

section CopyLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem sd_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp}
    {i : ι} (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`. -/
private theorem sd_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp))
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
      rw [sd_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [sd_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The data energy depends only on the off-diagonal moduli. -/
private theorem sd_dataEnergy_congr {κ : Type*} [Fintype κ] {X Y : Matrix κ κ ℂ}
    (h : ∀ c c', c ≠ c' → ‖X c c'‖ = ‖Y c c'‖) (x : κ → ℝ) :
    dataEnergy X x = dataEnergy Y x := by
  unfold dataEnergy
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc : c = c'
  · subst hc; simp
  · rw [h c c' hc]

/-- The energy of real data after the aggregate update is the copy energy of the Redheffer step
at a unit phase (Section 37.2.1, (37.4)). -/
private theorem sd_close_data {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (S : Matrix ι ι ℂ) {z : ℂ} (hz : ‖z‖ = 1) (x : ι → ℝ) :
    dataEnergy (1 + closeAggregate S (copyP τ A i) i
        (closeGamma (copyMatrix τ A S (i, some k₀) (i, some k₀)) z)) x =
      dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (fun c => x c.1) := by
  rw [← dataEnergy_copyMatrix hτ0 hτ1.le hncp (insert (i, k₀) A)]
  refine sd_dataEnergy_congr (fun c c' hcc => ?_) _
  have hpt : portTrans z = 0 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    simp [portTrans, this]
  have hiso : copyIso τ (insert (i, k₀) A) (i, some k₀) i = 0 := by simp [copyIso]
  by_cases hc : c = (i, some k₀)
  · subst hc
    have hc' : c' ≠ (i, some k₀) := fun h => hcc h.symm
    rw [sd_copyMatrix_apply, Matrix.one_apply_ne hcc]
    simp only [hiso]
    simp [redheffer, hc', hpt]
  · by_cases hc' : c' = (i, some k₀)
    · subst hc'
      rw [sd_copyMatrix_apply, Matrix.one_apply_ne hcc]
      simp only [hiso]
      simp [redheffer, hc, hpt]
    · rw [copyMatrix_close hτ0 hτ1 hncp ha S z hc hc']

omit [Fintype ι] in
/-- The squares of the entries of `J` in one column sum to `1`: `τ/t_i + n_i p_i = 1`. -/
private theorem sd_copyIso_sq_sum {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : ∑ o : Option (Fin ncp), (copyIso τ A (i, o) i) ^ 2 = 1 := by
  have ht : 0 < copyT τ A i := lt_of_lt_of_le hτ0 (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hp : 0 ≤ copyP τ A i :=
    div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) ht.le
  rw [Fintype.sum_option]
  simp only [copyIso, ite_true, Option.elim_none, Option.elim_some]
  have h1 : ∀ k : Fin ncp, ((if (i, k) ∈ A then (0 : ℝ) else Real.sqrt (copyP τ A i)) ^ 2) =
      if (i, k) ∉ A then copyP τ A i else 0 := by
    intro k
    by_cases hk : (i, k) ∈ A <;> simp [hk, Real.sq_sqrt hp]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Real.sq_sqrt (div_nonneg hτ0.le ht.le)]
  have hn : (((Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).card : ℕ) : ℝ) =
      openCount A i := rfl
  rw [hn]
  unfold copyP
  have hT : copyT τ A i = τ + copyBeta τ ncp * openCount A i := rfl
  field_simp
  rw [hT]
  ring

/-- The row of an open copy against data vanishing at its site:
`Σ_c |Ŝ_{ac}|² g(c.1) = p_i Σ_j |B_ij|² g(j)` for `g(i) = 0`. -/
private theorem sd_copy_row {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (ha : (i, k) ∉ A) (S : Matrix ι ι ℂ)
    (g : ι → ℝ) (hg : g i = 0) :
    ∑ c, ‖copyMatrix τ A S (i, some k) c‖ ^ 2 * g c.1 =
      copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * g j := by
  have ht : 0 < copyT τ A i := lt_of_lt_of_le hτ0 (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hp : 0 ≤ copyP τ A i :=
    div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) ht.le
  have hwa : (copyIso τ A (i, some k) i) ^ 2 = copyP τ A i := by
    simp [copyIso, ha, Real.sq_sqrt hp]
  have hpt : ∀ c : CopyIdx ι ncp, ‖copyMatrix τ A S (i, some k) c‖ ^ 2 * g c.1 =
      copyP τ A i * ((copyIso τ A c c.1) ^ 2 * (‖(S - 1) i c.1‖ ^ 2 * g c.1)) := by
    intro c
    by_cases h : c.1 = i
    · rw [h, hg]; ring
    · have hne : (i, some k) ≠ c := fun e => h (by rw [← e])
      rw [sd_copyMatrix_apply, Matrix.one_apply_ne hne, zero_add, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs]
      dsimp only
      rw [hwa]
      ring
  simp only [hpt, ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sd_copyIso_sq_sum hτ0 hτ1 A j, one_mul]

/-- The exact change of the data energy at one closure with `x_a = 0`, `|z| = 1`. -/
private theorem sd_trace_eq {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ)
    (hsym : sᵀ = s) (x : ι → ℝ) (a : ι) (hx : x a = 0) {z : ℂ} (hz : ‖z‖ = 1)
    (hd : 1 - z * s a a ≠ 0) :
    dataEnergy (redheffer s a z) x = dataEnergy s x -
      4 * (closeGamma (s a a) z * traceQ s x a).re -
      2 * ‖closeGamma (s a a) z‖ ^ 2 * (∑ i, x i * ‖s i a‖ ^ 2) ^ 2 := by
  have hR := redheffer_mem_unitaryGroup' hs a hz.le hd
  rw [dataEnergy_eq_form hR, dataEnergy_eq_form hs, dataForm_redheffer hsym x a hx z]
  ring

end CopyLevel

/-! ### The closure identity for vector data -/

section VecClose

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

/-- The total row energy of vector data in `ℝ⁵` is the sum of the data energies of its
coordinates. -/
private theorem sd_den_eq (S : Matrix ι ι ℂ) (f : ι → EuclideanSpace ℝ (Fin 5)) :
    ∑ k, rowEn (scatW S) f k = ∑ m, dataEnergy S (fun l => f l m) := by
  have hpt : ∀ k l, scatW S k l * ‖f k - f l‖ ^ 2 =
      ∑ m : Fin 5, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 := by
    intro k l
    rw [← Finset.mul_sum]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [EuclideanSpace.real_norm_sq_eq]
      simp only [scatW, Matrix.sub_apply, Matrix.one_apply_ne hkl, sub_zero, PiLp.sub_apply]
  calc ∑ k, rowEn (scatW S) f k = ∑ k, ∑ l, ∑ m : Fin 5, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l
    _ = ∑ k, ∑ m : Fin 5, ∑ l, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ m : Fin 5, ∑ k, ∑ l, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 := Finset.sum_comm
    _ = ∑ m, dataEnergy S (fun l => f l m) := rfl

omit [DecidableEq ι] in
/-- The coordinates of the row centroid of vector data in `ℝ⁵`. -/
private theorem sd_rowCent_apply (W : ι → ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin 5)) (i : ι)
    (m : Fin 5) : rowCent W f i m = ∑ j, W i j * (f j m - f i m) := by
  unfold rowCent
  change (WithLp.ofLp (∑ k, W i k • (f k - f i))) m = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- The closure identity at the aggregate level for vector data in `ℝ⁵`: the trace term `Q`
satisfies `|Q| ≤ p_i d_i` and at every unit phase `z`,
`Σ_k d_k(S') = Σ_k d_k(S) − 4 Re(γ Q) − 2|γ|² p_i² |D_i|²` (§37.2.3, §42.1.2 [step:Y3]). -/
private theorem sd_close_vec {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    (f : ι → EuclideanSpace ℝ (Fin 5)) (X : Fin 5 → CopyIdx ι ncp → ℝ)
    (hX : ∀ m c, X m c = f c.1 m - f i m) :
    ‖∑ m, traceQ (copyMatrix τ A S) (X m) (i, some k₀)‖ ≤ copyP τ A i * rowEn (scatW S) f i ∧
      ∀ z : ℂ, ‖z‖ = 1 → 1 - z * (1 + (copyP τ A i : ℂ) * (S - 1) i i) ≠ 0 →
        ∑ k, rowEn (scatW (1 + closeAggregate S (copyP τ A i) i
            (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z))) f k =
          (∑ k, rowEn (scatW S) f k) -
            4 * (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z *
              ∑ m, traceQ (copyMatrix τ A S) (X m) (i, some k₀)).re -
            2 * ‖closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z‖ ^ 2 * copyP τ A i ^ 2 *
              ‖rowCent (scatW S) f i‖ ^ 2 := by
  have hb : copyMatrix τ A S (i, some k₀) (i, some k₀) = 1 + (copyP τ A i : ℂ) * (S - 1) i i :=
    copyMatrix_self hτ0 hτ1.le hncp ha S
  have hT : copyMatrix τ A S ∈ unitaryGroup (CopyIdx ι ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hTs : (copyMatrix τ A S)ᵀ = copyMatrix τ A S := copyMatrix_transpose τ A hsym
  have hsymT : ∀ c, copyMatrix τ A S c (i, some k₀) = copyMatrix τ A S (i, some k₀) c :=
    fun c => by rw [← Matrix.transpose_apply (copyMatrix τ A S) (i, some k₀) c, hTs]
  have hXa : ∀ m, X m (i, some k₀) = 0 := fun m => by rw [hX]; ring
  have hrow2 : ∀ m, ∑ c, X m c ^ 2 * ‖copyMatrix τ A S c (i, some k₀)‖ ^ 2 =
      copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * (f j m - f i m) ^ 2 := by
    intro m
    rw [← sd_copy_row hτ0 hτ1.le ha S (fun j => (f j m - f i m) ^ 2) (by simp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hsymT, hX]
    ring
  have hrow1 : ∀ m, ∑ c, X m c * ‖copyMatrix τ A S c (i, some k₀)‖ ^ 2 =
      copyP τ A i * rowCent (scatW S) f i m := by
    intro m
    rw [sd_rowCent_apply]
    simp only [scatW]
    rw [← sd_copy_row hτ0 hτ1.le ha S (fun j => f j m - f i m) (by simp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hsymT, hX]
    ring
  refine ⟨?_, ?_⟩
  · calc ‖∑ m, traceQ (copyMatrix τ A S) (X m) (i, some k₀)‖
        ≤ ∑ m, ‖traceQ (copyMatrix τ A S) (X m) (i, some k₀)‖ := norm_sum_le _ _
      _ ≤ ∑ m, ∑ c, X m c ^ 2 * ‖copyMatrix τ A S c (i, some k₀)‖ ^ 2 :=
          Finset.sum_le_sum fun m _ => norm_traceQ_le hT hTs (X m) (i, some k₀)
      _ = copyP τ A i * rowEn (scatW S) f i := by
          simp only [hrow2, ← Finset.mul_sum]
          congr 1
          unfold rowEn
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, norm_sub_rev, EuclideanSpace.real_norm_sq_eq]
          simp only [scatW, PiLp.sub_apply]
  · intro z hz hd
    have hd' : 1 - z * copyMatrix τ A S (i, some k₀) (i, some k₀) ≠ 0 := by rw [hb]; exact hd
    have hm : ∀ m, dataEnergy (1 + closeAggregate S (copyP τ A i) i
        (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z)) (fun l => f l m) =
        dataEnergy S (fun l => f l m) -
          4 * (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z *
            traceQ (copyMatrix τ A S) (X m) (i, some k₀)).re -
          2 * ‖closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z‖ ^ 2 * copyP τ A i ^ 2 *
            rowCent (scatW S) f i m ^ 2 := by
      intro m
      have hXm : X m = fun c => f c.1 m - f i m := funext (hX m)
      have e0 := sd_close_data hτ0 hτ1 hncp ha S hz (fun l => f l m)
      rw [hb] at e0
      have e1 : dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (fun c => f c.1 m) =
          dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (X m) := by
        rw [hXm, dataEnergy_sub_const]
      have e2 : dataEnergy S (fun l => f l m) = dataEnergy (copyMatrix τ A S) (X m) := by
        rw [hXm, dataEnergy_sub_const (copyMatrix τ A S) (fun c => f c.1 m),
          dataEnergy_copyMatrix hτ0 hτ1.le hncp A S (fun l => f l m)]
      have e3 := sd_trace_eq hT hTs (X m) (i, some k₀) (hXa m) hz hd'
      rw [hb, hrow1] at e3
      rw [e0, e1, e3, ← e2]
      ring
    rw [sd_den_eq, sd_den_eq]
    simp only [hm, Finset.sum_sub_distrib]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.mul_sum, Complex.re_sum]

end VecClose

/-! ### The kernels `P_n` as probability densities (§42.1.2) -/

section Kernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The chord coordinates are continuous. -/
private theorem sd_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

omit [NeZero N] in
/-- `λ_R(x − y)` is jointly continuous for `R > 0`. -/
private theorem sd_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := sd_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem sd_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem sd_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem sd_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [sd_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem sd_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem sd_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem sd_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := sd_box_finite N
  induction n with
  | zero =>
    refine ⟨(sd_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := sd_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using sd_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((sd_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (sd_box_meas N) fun y _ =>
          mul_nonneg (sd_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((sd_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sd_lam_bound hR x y).1]
              exact (sd_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (sd_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (sd_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((sd_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sd_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (sd_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (sd_lam_bound hR x y).1 (sd_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, sd_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((sd_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sd_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (sd_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (sd_lam_bound hR x r.2).1 (sd_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact sd_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem sd_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := sd_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := sd_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((sd_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sd_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (sd_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (sd_lam_bound hR r.1 r.2).1 (sd_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

/-- `∫_{[0,N)²} (P_{n−1} * u) = ∫_{[0,N)²} u` for bounded measurable `u`. -/
private theorem sd_conv_int (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) : ∫ x in torusBox N, convPrev N n u x = ∫ x in torusBox N, u x := by
  cases n with
  | zero => rfl
  | succ m =>
    have := sd_box_finite N
    obtain ⟨hm, hb, -⟩ := sd_kerP (N := N) m
    have hint : Integrable (Function.uncurry fun x y => kerP N m x y * u y)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N 1 ^ 2 * 4 * B) (ae_of_all _ fun r => ?_)
      · exact (hm.mul (hu.comp measurable_snd)).aestronglyMeasurable
      · change ‖kerP N m r.1 r.2 * u r.2‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb r.1 r.2).1]
        exact mul_le_mul (hb r.1 r.2).2 (hB r.2) (abs_nonneg _)
          ((hb r.1 r.2).1.trans (hb r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N, kerP N m x y * u y = _
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sd_kerP_left, one_mul]

/-- `P_{n−1} * u ≥ 0` for `u ≥ 0`. -/
private theorem sd_conv_nonneg (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ m =>
    exact setIntegral_nonneg (sd_box_meas N) fun y _ =>
      mul_nonneg ((sd_kerP (N := N) m).2.1 x y).1 (hu y)

/-- Convolution with `P_{n−1}` is integration against a probability law. -/
private theorem sd_conv_rep (n : ℕ) (x : ℝ × ℝ) :
    ∃ ρ : Measure (ℝ × ℝ), IsProbabilityMeasure ρ ∧ ∀ u, convPrev N n u x = ∫ y, u y ∂ρ := by
  cases n with
  | zero => exact ⟨Measure.dirac x, inferInstance, fun u => (integral_dirac u x).symm⟩
  | succ m =>
    have := sd_box_finite N
    obtain ⟨hm, hb, hi⟩ := sd_kerP (N := N) m
    have hmeas : Measurable fun y => ENNReal.ofReal (kerP N m x y) :=
      ENNReal.measurable_ofReal.comp (hm.comp (measurable_const.prodMk measurable_id))
    have hint : Integrable (fun y => kerP N m x y) (volume.restrict (torusBox N)) :=
      Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (sphereC N 1 ^ 2 * 4) (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb x y).1]; exact (hb x y).2)
    refine ⟨(volume.restrict (torusBox N)).withDensity fun y => ENNReal.ofReal (kerP N m x y),
      ⟨?_⟩, fun u => ?_⟩
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => (hb x y).1), hi x,
        ENNReal.ofReal_one]
    · rw [integral_withDensity_eq_integral_toReal_smul hmeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      change ∫ y in torusBox N, kerP N m x y * u y = _
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [ENNReal.toReal_ofReal (hb x y).1, smul_eq_mul]

end Kernel

/-! ### Integrals against a probability law -/

section Prob

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ]

/-- A bounded measurable function is integrable against a probability law. -/
private theorem sd_int {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ a, |g a| ≤ C) :
    Integrable g ρ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]; exact hC a)

/-- `(∫ g)² ≤ ∫ g²` for a bounded measurable `g` against a probability law. -/
private theorem sd_jensen {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ a, |g a| ≤ C) :
    (∫ a, g a ∂ρ) ^ 2 ≤ ∫ a, g a ^ 2 ∂ρ := by
  have hi := sd_int (ρ := ρ) hg hC
  have hi2 : Integrable (fun a => g a ^ 2) ρ :=
    sd_int (hg.pow_const 2) (C := C ^ 2) fun a => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC a) 2
  set m := ∫ a, g a ∂ρ
  have h0 : 0 ≤ ∫ a, (g a - m) ^ 2 ∂ρ := integral_nonneg fun a => sq_nonneg _
  have hexp : ∫ a, (g a - m) ^ 2 ∂ρ = ∫ a, g a ^ 2 ∂ρ - m ^ 2 := by
    have : ∀ a, (g a - m) ^ 2 = g a ^ 2 + ((-2 * m) * g a + m ^ 2) := fun a => by ring
    have hl : Integrable (fun a => (-2 * m) * g a + m ^ 2) ρ :=
      (hi.const_mul _).add (integrable_const _)
    simp only [this]
    rw [integral_add hi2 hl, integral_add (hi.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  linarith

end Prob

/-! ### The closure coefficient `γ` (§37.2.2) -/

section Gamma

/-- `ϖ|γ|² = 1 + 2 Re(bγ)` at a unit phase. -/
private theorem sd_gamma_id {b z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - b * z ≠ 0) :
    (1 - ‖b‖ ^ 2) * ‖closeGamma b z‖ ^ 2 = 1 + 2 * (b * closeGamma b z).re := by
  set γ := closeGamma b z with hγdef
  have hγw : γ * (1 - b * z) = z := by rw [hγdef, closeGamma]; exact div_mul_cancel₀ z hd
  have hγ : γ = z * (1 + b * γ) := by linear_combination hγw
  have h1 : ‖γ‖ ^ 2 = ‖1 + b * γ‖ ^ 2 := by
    conv_lhs => rw [hγ]
    rw [norm_mul, hz, one_mul]
  have h2 : ‖1 + b * γ‖ ^ 2 = 1 + 2 * (b * γ).re + (‖b‖ * ‖γ‖) ^ 2 := by
    rw [← norm_mul, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  linear_combination h1 + h2

/-- `|γ| ≤ 2/ϖ` at a unit phase for `|b| < 1`. -/
private theorem sd_gamma_le {b z : ℂ} (hz : ‖z‖ = 1) (hb : ‖b‖ < 1) :
    ‖closeGamma b z‖ ≤ 2 / (1 - ‖b‖ ^ 2) := by
  have hden : 1 - ‖b‖ ≤ ‖1 - b * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  have hpos : 0 < 1 - ‖b‖ := by linarith
  have hb0 := norm_nonneg b
  rw [closeGamma, norm_div, hz]
  calc 1 / ‖1 - b * z‖ ≤ 1 / (1 - ‖b‖) := one_div_le_one_div_of_le hpos hden
    _ ≤ 2 / (1 - ‖b‖ ^ 2) := by
      rw [div_le_div_iff₀ hpos (by nlinarith)]
      nlinarith

/-- `y ↦ γ(b, (y + iβ)/(y − iβ))` is continuous for `β > 0`, `|b| < 1`. -/
private theorem sd_gamma_cont {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Continuous fun y : ℝ => closeGamma b (closePhase β y) := by
  have hph : Continuous fun y : ℝ => closePhase β y := by
    unfold closePhase
    refine Continuous.div (by fun_prop) (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  unfold closeGamma
  refine Continuous.div hph (continuous_const.sub (continuous_const.mul hph)) fun y h => ?_
  have h1 : b * closePhase β y = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_closePhase hβ, mul_one, norm_one] at h2
  linarith

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- `γ` is integrable against a probability law of the shift for `|b| < 1`. -/
private theorem sd_gamma_int {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y => closeGamma b (closePhase β y)) ν :=
  Integrable.of_bound (sd_gamma_cont hb hβ).aestronglyMeasurable (2 / (1 - ‖b‖ ^ 2))
    (ae_of_all _ fun y => sd_gamma_le (norm_closePhase hβ y) hb)

/-- `|γ|²` is integrable against a probability law of the shift for `|b| < 1`. -/
private theorem sd_gamma_int2 {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y => ‖closeGamma b (closePhase β y)‖ ^ 2) ν :=
  Integrable.of_bound ((sd_gamma_cont hb hβ).norm.pow 2).aestronglyMeasurable
    ((2 / (1 - ‖b‖ ^ 2)) ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (sd_gamma_le (norm_closePhase hβ y) hb) 2)

/-- `ϖ 𝖤|γ|² = 1 + 2 Re(bμ)` for `|b| < 1`. -/
private theorem sd_mean_id {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    (1 - ‖b‖ ^ 2) * ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 2 ∂ν =
      1 + 2 * (b * closeMean ν β b).re := by
  have hb1 : ¬ ‖b‖ = 1 := hb.ne
  have hd : ∀ y, 1 - b * closePhase β y ≠ 0 := fun y h => by
    have h1 : b * closePhase β y = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_closePhase hβ, mul_one, norm_one] at h2
    exact hb1 h2
  simp only [closeMean, hb1, ↓reduceIte]
  rw [← integral_const_mul]
  simp only [fun y => sd_gamma_id (norm_closePhase hβ y) (hd y)]
  have hi : Integrable (fun y => b * closeGamma b (closePhase β y)) ν :=
    (sd_gamma_int hb hβ).const_mul b
  have hre : Integrable (fun y => (b * closeGamma b (closePhase β y)).re) ν := hi.re
  rw [integral_add (integrable_const _) (hre.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have h3 := integral_re hi
  simp only [RCLike.re_to_complex] at h3
  rw [h3, integral_const_mul]

end Gamma

/-! ### Row energies of vector data -/

section RowData

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `|D_i|² ≤ α_i d_i` for nonnegative weights. -/
private theorem sd_cent_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    ‖rowCent W X i‖ ^ 2 ≤ wAlpha W i * rowEn W X i := by
  unfold rowCent wAlpha rowEn
  have h1 : ‖∑ k, W i k • (X k - X i)‖ ≤ ∑ k, W i k * ‖X i - X k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW i k), norm_sub_rev]
  have h2 : (∑ k, W i k * ‖X i - X k‖) ^ 2 ≤
      (∑ k, Real.sqrt (W i k) ^ 2) * ∑ k, (Real.sqrt (W i k) * ‖X i - X k‖) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (W i k))
      (fun k => Real.sqrt (W i k) * ‖X i - X k‖)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hW i k)]
  have h3 : ∀ k, Real.sqrt (W i k) ^ 2 = W i k := fun k => Real.sq_sqrt (hW i k)
  simp only [h3, mul_pow] at h2
  calc ‖∑ k, W i k • (X k - X i)‖ ^ 2 ≤ (∑ k, W i k * ‖X i - X k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

omit [InnerProductSpace ℝ F] in
/-- `0 ≤ d_i` for nonnegative weights. -/
private theorem sd_rowEn_nonneg {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

omit [InnerProductSpace ℝ F] in
/-- `d_i ≤ B α_i` when all squared differences are at most `B`. -/
private theorem sd_rowEn_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {X : ι → F} {B : ℝ}
    (hX : ∀ j k, ‖X j - X k‖ ^ 2 ≤ B) (i : ι) : rowEn W X i ≤ B * wAlpha W i := by
  unfold rowEn wAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hX i k) (hW i k)

/-- A row of zero weight has zero energy and zero centroid. -/
private theorem sd_row_zero {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {i : ι}
    (h : wAlpha W i = 0) (X : ι → F) : rowEn W X i = 0 ∧ rowCent W X i = 0 := by
  have hk : ∀ k, W i k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hW i k).1 h k (Finset.mem_univ k)
  unfold rowEn rowCent
  simp [hk]

end RowData

section SphereData

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The sphere test is continuous in its centre. -/
private theorem sd_test_cont (R : ℝ) (i : Site N) :
    Continuous fun x' => sphereTest N R x' i := by
  unfold sphereTest stereo
  have hc := sd_chordVec_cont N
  refine Continuous.smul (?_ : Continuous fun x' : ℝ × ℝ =>
    sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x')‖ ^ 2))
    ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp (continuous_pi fun k => ?_))
  · exact continuous_const.div (by fun_prop) fun _ => by positivity
  · split_ifs with hk
    · exact continuous_const.mul ((continuous_apply (⟨k, hk⟩ : Fin 4)).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).comp (by fun_prop)))
    · fun_prop

/-- `|f(i) − f(j)|² ≤ 64` for the sphere test at `0 < R ≤ N`. -/
private theorem sd_test_diff {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x' : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x' i - sphereTest N R x' j‖ ^ 2 ≤ 64 := by
  have hc := sphere_c_sq_le N hR hRN
  have h1 : ‖sphereTest N R x' i - sphereTest N R x' j‖ ≤ 2 * |sphereC N R| := by
    refine (norm_sub_le _ _).trans ?_
    unfold sphereTest
    rw [sphere_norm_stereo, sphere_norm_stereo]
    ring_nf
    exact le_rfl
  have h2 : (2 * |sphereC N R|) ^ 2 ≤ 64 := by
    rw [mul_pow, sq_abs]; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end SphereData

/-! ### Real inequalities of one site -/

section Real

/-- The cancellation of the diagonal part of the drift against `2Z_i` (§42.1.2 [step:Y3]):
`|−2Y D + 2D/α| ≤ 8(m + 1 − ω + p) d` for `Y(α − pW) = ω(1 + 2r)`, `|r| ≤ m`. -/
private theorem sd_real_drift {α W p ω D d Y r m : ℝ} (hα : 0 < α) (hW0 : 0 ≤ W)
    (hWα : W ≤ α) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hD0 : 0 ≤ D)
    (hDd : D ≤ α * d) (hr : |r| ≤ m) (hY : Y * (α - p * W) = ω * (1 + 2 * r)) :
    |-2 * Y * D + 2 * D / α| ≤ 8 * (m + 1 - ω + p) * d := by
  have hδ : α / 2 ≤ α - p * W := by nlinarith
  have hδ0 : 0 < α - p * W := by linarith
  have hd0 : 0 ≤ d := by
    by_contra h
    have h' : α * d < 0 := mul_neg_of_pos_of_neg hα (lt_of_not_ge h)
    linarith
  have hm0 : 0 ≤ m := (abs_nonneg r).trans hr
  have key : (-2 * Y * D + 2 * D / α) * (α * (α - p * W)) =
      2 * D * ((α - p * W) - α * (ω * (1 + 2 * r))) := by
    field_simp
    linear_combination (-(D * α)) * hY
  have hnum : |(α - p * W) - α * (ω * (1 + 2 * r))| ≤ α * (1 - ω + p + 2 * m) := by
    have e : (α - p * W) - α * (ω * (1 + 2 * r)) = α * (1 - ω) - p * W - 2 * α * ω * r := by
      ring
    rw [e]
    have h1 : |2 * α * ω * r| ≤ 2 * α * m := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α * ω)]
      have h4 : ω * |r| ≤ 1 * m := mul_le_mul hω1 hr (abs_nonneg r) zero_le_one
      have h5 : 0 ≤ 2 * α := by positivity
      nlinarith
    have h2 : p * W ≤ p * α := mul_le_mul_of_nonneg_left hWα hp0
    have h3 : 0 ≤ p * W := mul_nonneg hp0 hW0
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith
  have hE : |-2 * Y * D + 2 * D / α| * (α * (α - p * W)) ≤
      2 * (α * d) * (α * (1 - ω + p + 2 * m)) := by
    rw [← abs_of_pos (mul_pos hα hδ0), ← abs_mul, key, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 2 * D)]
    exact mul_le_mul (by linarith) hnum (abs_nonneg _) (by positivity)
  have hαδ : α * (α / 2) ≤ α * (α - p * W) := mul_le_mul_of_nonneg_left hδ hα.le
  have hE2 : |-2 * Y * D + 2 * D / α| * (α * (α / 2)) ≤
      2 * (α * d) * (α * (1 - ω + p + 2 * m)) :=
    (mul_le_mul_of_nonneg_left hαδ (abs_nonneg _)).trans hE
  have hα2 : 0 < α * (α / 2) := by positivity
  have : |-2 * Y * D + 2 * D / α| ≤ 4 * d * (1 - ω + p + 2 * m) := by
    rw [← mul_le_mul_iff_of_pos_right hα2]
    nlinarith
  nlinarith

end Real

/-! ### One closure averaged over the centres -/

section Step

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The row energies of the sphere test are continuous in the centre. -/
private theorem sd_rowEn_cont (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun x' => rowEn W (sphereTest N R x') i := by
  unfold rowEn
  have := fun j => sd_test_cont (N := N) R j
  fun_prop

/-- The row centroids of the sphere test are continuous in the centre. -/
private theorem sd_rowCent_cont (W : Site N → Site N → ℝ) (R : ℝ) (i : Site N) :
    Continuous fun x' => ‖rowCent W (sphereTest N R x') i‖ ^ 2 := by
  unfold rowCent
  have := fun j => sd_test_cont (N := N) R j
  fun_prop

/-- The total row energy of the sphere test is integrable against a probability law. -/
private theorem sd_U_int {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] (T : Matrix (Site N) (Site N) ℂ) :
    Integrable (fun x' => ∑ k, rowEn (scatW T) (sphereTest N R x') k) ρ := by
  refine sd_int (continuous_finsetSum _ fun k _ => sd_rowEn_cont _ R k).measurable
    (C := ∑ k, 64 * wAlpha (scatW T) k) fun x' => ?_
  have hW : ∀ j k, 0 ≤ scatW T j k := fun j k => sq_nonneg _
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => sd_rowEn_nonneg hW _ k)]
  exact Finset.sum_le_sum fun k _ => sd_rowEn_le hW (sd_test_diff hR hRN x') k

/-- One closure of the open copy `(i, k₀)` with the fresh shift `y`, averaged over the centres
`ρ` (§42.1.2 [step:Y3]): the change of `Σ_k d_k` is `−4 Re(γ Q̄) − 2|γ|² p_i² ∫|D_i|²` with
`|Q̄| ≤ p_i ∫ d_i`. -/
private theorem sd_step {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S)
    {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
    {β : ℝ} (hβ : 0 < β) :
    ∃ Qb : ℂ, ‖Qb‖ ≤ copyP τ A i * ∫ x', rowEn (scatW S) (sphereTest N R x') i ∂ρ ∧
      ∀ y : ℝ,
        (∫ x', ∑ k, rowEn (scatW (1 + closeAggregate S (copyP τ A i) i
            (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) (closePhase β y))))
            (sphereTest N R x') k ∂ρ) - ∫ x', ∑ k, rowEn (scatW S) (sphereTest N R x') k ∂ρ =
          -4 * (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) (closePhase β y) * Qb).re -
          2 * ‖closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) (closePhase β y)‖ ^ 2 *
            copyP τ A i ^ 2 * ∫ x', ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2 ∂ρ := by
  have hn : 0 < openCount A i := Finset.card_pos.2 ⟨k₀, by simp [ha]⟩
  obtain ⟨hp0, hp1⟩ := sd_copyP_bounds hncp hτ0 hτ1 A i hn
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  set p := copyP τ A i with hpdef
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hcoord : ∀ j (m : Fin 5), Continuous fun x' => sphereTest N R x' j m := fun j m =>
    (continuous_apply m).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 5 => ℝ)).comp
      (sd_test_cont R j))
  have hQc : Continuous fun x' => ∑ m : Fin 5, traceQ (copyMatrix τ A S)
      (fun c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (i, some k₀) := by
    refine continuous_finsetSum _ fun m _ => ?_
    unfold traceQ
    refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun c' _ => ?_
    exact (Complex.continuous_ofReal.comp ((((hcoord c.1 m).sub (hcoord i m))).mul
      ((hcoord c'.1 m).sub (hcoord i m)))).mul continuous_const
  have hQ := fun x' => sd_close_vec hτ0 hτ1 hncp ha hS hsym (sphereTest N R x')
    (fun m c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (fun _ _ => rfl)
  have hQb : ∀ x', ‖∑ m : Fin 5, traceQ (copyMatrix τ A S)
      (fun c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (i, some k₀)‖ ≤
      p * (64 * wAlpha (scatW S) i) := fun x' =>
    (hQ x').1.trans (mul_le_mul_of_nonneg_left (sd_rowEn_le hW (sd_test_diff hR hRN x') i)
      hp0.le)
  have hQi : Integrable (fun x' => ∑ m : Fin 5, traceQ (copyMatrix τ A S)
      (fun c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (i, some k₀)) ρ :=
    Integrable.of_bound hQc.aestronglyMeasurable _ (ae_of_all _ hQb)
  have hdi : Integrable (fun x' => rowEn (scatW S) (sphereTest N R x') i) ρ :=
    sd_int (sd_rowEn_cont _ R i).measurable (C := 64 * wAlpha (scatW S) i) fun x' => by
      rw [abs_of_nonneg (sd_rowEn_nonneg hW _ i)]
      exact sd_rowEn_le hW (sd_test_diff hR hRN x') i
  have hDi : Integrable (fun x' => ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2) ρ :=
    sd_int (sd_rowCent_cont _ R i).measurable
      (C := wAlpha (scatW S) i * (64 * wAlpha (scatW S) i)) fun x' => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sd_cent_le hW _ i).trans (mul_le_mul_of_nonneg_left
        (sd_rowEn_le hW (sd_test_diff hR hRN x') i) (Finset.sum_nonneg fun k _ => hW i k))
  refine ⟨∫ x', ∑ m : Fin 5, traceQ (copyMatrix τ A S)
      (fun c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (i, some k₀) ∂ρ, ?_,
      fun y => ?_⟩
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hdi.const_mul p) (ae_of_all _ fun x' => (hQ x').1)
  · set γ := closeGamma b (closePhase β y) with hγdef
    have hz := norm_closePhase hβ y
    have hs : ‖S i i‖ ≤ 1 := sd_diag_le hS i
    have hd : 1 - closePhase β y * b ≠ 0 := by
      have := sd_hd hs hp0 hp1 hβ y
      rwa [hbdef, Matrix.sub_apply, Matrix.one_apply_eq]
    have hpt : ∀ x', ∑ k, rowEn (scatW (1 + closeAggregate S p i γ)) (sphereTest N R x') k =
        (∑ k, rowEn (scatW S) (sphereTest N R x') k) -
          (4 * (γ * ∑ m : Fin 5, traceQ (copyMatrix τ A S)
            (fun c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (i, some k₀)).re +
          2 * ‖γ‖ ^ 2 * p ^ 2 * ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2) := by
      intro x'
      rw [(hQ x').2 _ hz hd]
      ring
    have hre : Integrable (fun x' => (γ * ∑ m : Fin 5, traceQ (copyMatrix τ A S)
        (fun c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (i, some k₀)).re) ρ :=
      (hQi.const_mul γ).re
    have hsum : Integrable (fun x' => 4 * (γ * ∑ m : Fin 5, traceQ (copyMatrix τ A S)
        (fun c => sphereTest N R x' c.1 m - sphereTest N R x' i m) (i, some k₀)).re +
        2 * ‖γ‖ ^ 2 * p ^ 2 * ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2) ρ :=
      (hre.const_mul 4).add (hDi.const_mul _)
    simp only [hpt]
    rw [integral_sub (sd_U_int hR hRN ρ S) hsum,
      integral_add (hre.const_mul 4) (hDi.const_mul _), integral_const_mul, integral_const_mul]
    have h3 := integral_re (hQi.const_mul γ)
    simp only [RCLike.re_to_complex] at h3
    rw [h3, integral_const_mul]
    ring

end Step

/-! ### The closures of one site -/

section Site

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- `|−4x − 2g²p²D| ≤ 12gpd` for `|x| ≤ gpd`, `D ≤ αd`, `gpα ≤ 4`. -/
private theorem sd_real_jump {x g p α D d : ℝ} (hg : 0 ≤ g) (hp : 0 ≤ p) (hD0 : 0 ≤ D)
    (hDd : D ≤ α * d) (hd : 0 ≤ d) (hx : |x| ≤ g * p * d) (hgα : g * p * α ≤ 4) :
    |-4 * x - 2 * g ^ 2 * p ^ 2 * D| ≤ 12 * g * p * d := by
  have h1 : 2 * g ^ 2 * p ^ 2 * D ≤ 8 * g * p * d := by
    have hgp : 0 ≤ g * p := mul_nonneg hg hp
    calc 2 * g ^ 2 * p ^ 2 * D ≤ 2 * g ^ 2 * p ^ 2 * (α * d) :=
          mul_le_mul_of_nonneg_left hDd (by positivity)
      _ = 2 * (g * p) * d * (g * p * α) := by ring
      _ ≤ 2 * (g * p) * d * 4 := mul_le_mul_of_nonneg_left hgα (by positivity)
      _ = 8 * g * p * d := by ring
  have h2 : 0 ≤ 2 * g ^ 2 * p ^ 2 * D := by positivity
  rw [abs_le] at hx ⊢
  constructor <;> linarith

/-- The three bounds of one site `i` (§42.1.2, (42.5)): with `Δ_k(y)` the change of `Q_n` at the
closure of the open copy `(i, k)` with shift `y`, `|Σ_k 𝖤Δ_k + 2Z̄_i| ≤ 12 η_i d̄_i`,
`Σ_k 𝖤Δ_k² ≤ 576 ∫d_i²/α_i` and `|Δ_k| ≤ 3072`. -/
private theorem sd_site {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} (i : Site N) (hpi : copyP τ A i ≤ 1 / 2)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S)
    {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (ρ : Measure (ℝ × ℝ)) [IsProbabilityMeasure ρ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hM2 : ∀ b : ℂ, ‖b‖ < 1 →
      ∫ z, ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 ∂ν ≤ 2 / (1 - ‖b‖ ^ 2))
    (Δ : Fin ncp → ℝ → ℝ)
    (hΔ : ∀ k, (i, k) ∉ A → ∀ z, Δ k z =
      (∫ x', ∑ l, rowEn (scatW (1 + closeAggregate S (copyP τ A i) i
          (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i)
            (closePhase (copyBeta τ ncp) z)))) (sphereTest N R x') l ∂ρ) -
        ∫ x', ∑ l, rowEn (scatW S) (sphereTest N R x') l ∂ρ) :
    |(∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A), ∫ z, Δ k z ∂ν) +
        2 * ((∫ x', ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2 ∂ρ) / scatAlpha S i)| ≤
      12 * etaPhys ν τ A S i * ∫ x', rowEn (scatW S) (sphereTest N R x') i ∂ρ ∧
    (∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A), ∫ z, Δ k z ^ 2 ∂ν) ≤
      576 * ((∫ x', rowEn (scatW S) (sphereTest N R x') i ^ 2 ∂ρ) / scatAlpha S i) ∧
    ∀ k, (i, k) ∉ A → ∀ z, |Δ k z| ≤ 3072 := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hαe : scatAlpha S i = wAlpha (scatW S) i := rfl
  have hα0 : 0 ≤ scatAlpha S i := Finset.sum_nonneg fun k _ => hW i k
  set α := scatAlpha S i with hαdef
  set p := copyP τ A i with hpdef
  set O := Finset.univ.filter (fun k : Fin ncp => (i, k) ∉ A) with hOdef
  have hOc : O.card = openCount A i := rfl
  set dbar := ∫ x', rowEn (scatW S) (sphereTest N R x') i ∂ρ with hdbar
  set Dbar := ∫ x', ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2 ∂ρ with hDbar
  have hdi : Integrable (fun x' => rowEn (scatW S) (sphereTest N R x') i) ρ :=
    sd_int (sd_rowEn_cont _ R i).measurable (C := 64 * α) fun x' => by
      rw [abs_of_nonneg (sd_rowEn_nonneg hW _ i)]
      exact sd_rowEn_le hW (sd_test_diff hR hRN x') i
  have hDi : Integrable (fun x' => ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2) ρ :=
    sd_int (sd_rowCent_cont _ R i).measurable (C := α * (64 * α)) fun x' => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sd_cent_le hW _ i).trans (mul_le_mul_of_nonneg_left
        (sd_rowEn_le hW (sd_test_diff hR hRN x') i) hα0)
  have hd0 : 0 ≤ dbar := integral_nonneg fun x' => sd_rowEn_nonneg hW _ i
  have hD0 : 0 ≤ Dbar := integral_nonneg fun x' => sq_nonneg _
  have hDd : Dbar ≤ α * dbar := by
    rw [hDbar, hdbar, ← integral_const_mul]
    exact integral_mono hDi (hdi.const_mul α) fun x' => sd_cent_le hW _ i
  have hd64 : dbar ≤ 64 * α := by
    rw [hdbar]
    calc ∫ x', rowEn (scatW S) (sphereTest N R x') i ∂ρ ≤ ∫ _, 64 * α ∂ρ :=
          integral_mono hdi (integrable_const _) fun x' => sd_rowEn_le hW (sd_test_diff hR hRN x') i
      _ = 64 * α := by rw [integral_const, probReal_univ, one_smul]
  have hDα : Dbar / α ≤ dbar := by
    rcases eq_or_lt_of_le hα0 with h | h
    · rw [← h, div_zero]; exact hd0
    · rw [div_le_iff₀ h]; linarith
  have hDα0 : 0 ≤ Dbar / α := div_nonneg hD0 hα0
  have hsq0 : 0 ≤ (∫ x', rowEn (scatW S) (sphereTest N R x') i ^ 2 ∂ρ) / α :=
    div_nonneg (integral_nonneg fun x' => sq_nonneg _) hα0
  have hp0 : 0 ≤ p := sd_copyP_nonneg hτ0.le hτ1.le A i
  have hω := sd_copyOmega_mem hτ0 hτ1.le A i
  have hη0 : 0 ≤ etaPhys ν τ A S i := by
    unfold etaPhys
    have : 0 ≤ (if 0 < openCount A i then
        ‖closeMean ν (copyBeta τ ncp) (1 + (p : ℂ) * (S - 1) i i)‖ else 0) := by
      split_ifs <;> simp
    linarith [hω.2]
  by_cases hn : openCount A i = 0
  · have hOe : O = ∅ := Finset.card_eq_zero.1 (hOc.trans hn)
    have hη1 : 1 ≤ etaPhys ν τ A S i := by
      unfold etaPhys
      simp only [hn, lt_self_iff_false, ↓reduceIte, copyOmega, Nat.cast_zero, zero_mul]
      linarith
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · rw [hOe, Finset.sum_empty, zero_add, abs_of_nonneg (by positivity)]
      nlinarith
    · rw [hOe, Finset.sum_empty]; positivity
    · have hkO : k ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
      rw [hOe] at hkO
      simp at hkO
  have hnpos : 0 < openCount A i := Nat.pos_of_ne_zero hn
  obtain ⟨hp0', hp1⟩ := sd_copyP_bounds hncp hτ0 hτ1 A i hnpos
  have hstep := fun k (hk : (i, k) ∉ A) =>
    sd_step hτ0 hτ1 hncp hk hS hsym hR hRN ρ hβ
  choose! Qb hQb1 hQb2 using hstep
  by_cases hα : α = 0
  · have hz := fun x' => sd_row_zero hW (hαe ▸ hα) (sphereTest N R x')
    have hd' : dbar = 0 := by rw [hdbar]; simp [hz]
    have hD' : Dbar = 0 := by rw [hDbar]; simp [hz]
    have hΔ0 : ∀ k, (i, k) ∉ A → ∀ z, Δ k z = 0 := by
      intro k hk z
      have hq : Qb k = 0 := by
        have := hQb1 k hk
        rw [← hdbar, hd', mul_zero] at this
        exact norm_le_zero_iff.1 this
      rw [hΔ k hk z, hQb2 k hk z, ← hDbar, hD', hq]
      simp
    have hO : ∀ k ∈ O, ∀ z, Δ k z = 0 := fun k hk z => hΔ0 k (Finset.mem_filter.1 hk).2 z
    have hs1 : ∑ k ∈ O, ∫ z, Δ k z ∂ν = 0 := Finset.sum_eq_zero fun k hk => by
      rw [integral_congr_ae (ae_of_all _ fun z => hO k hk z)]
      simp
    have hs2 : ∑ k ∈ O, ∫ z, Δ k z ^ 2 ∂ν = 0 := Finset.sum_eq_zero fun k hk => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun z => by
        simp only [hO k hk z]; norm_num)]
      simp
    refine ⟨?_, ?_, fun k hk z => ?_⟩
    · rw [hs1, hα, div_zero, mul_zero, add_zero, abs_zero]
      positivity
    · rw [hs2]
      positivity
    · rw [hΔ0 k hk z]; norm_num
  have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hs : ‖S i i‖ ≤ 1 := sd_diag_le hS i
  have hbs : b = 1 + (p : ℂ) * (S i i - 1) := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq]
  have hαs : α = 2 * (1 - (S i i).re) := by
    rw [hαdef, ← sd_alpha_eq hS i]; rfl
  have hϖ : p * (1 - p) * α ≤ 1 - ‖b‖ ^ 2 := by
    have := sd_b_sq hs p
    rw [← hbs] at this
    rw [hαs]; linarith
  have hϖ2 : p * α / 2 ≤ 1 - ‖b‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - p by linarith) (mul_nonneg hp0 hα0)
    have : p * α / 2 ≤ p * (1 - p) * α := by linarith
    linarith
  have hϖpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by positivity) hϖ2
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  set W := scatW S i i with hWdef
  have hWα : W ≤ α := Finset.single_le_sum (f := fun j => scatW S i j) (fun j _ => hW i j)
    (Finset.mem_univ i)
  have hϖe : 1 - ‖b‖ ^ 2 = p * (α - p * W) := by
    have hαB : α = -2 * ((S - 1) i i).re := scatAlpha_eq hS i
    rw [hbdef, hαB, hWdef, scatW, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero,
      zero_add]
    ring
  set μ := closeMean ν (copyBeta τ ncp) b with hμdef
  set M2 := ∫ z, ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 ∂ν with hM2def
  have hmean := sd_mean_id (ν := ν) hb1 hβ
  rw [← hμdef, ← hM2def] at hmean
  have hμe : μ = ∫ z, closeGamma b (closePhase (copyBeta τ ncp) z) ∂ν := by
    simp only [hμdef, closeMean, hb1.ne, ↓reduceIte]
  have hgi := sd_gamma_int (ν := ν) hb1 hβ
  have hgi2 := sd_gamma_int2 (ν := ν) hb1 hβ
  have hγle : ∀ z, ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * p * α ≤ 4 := by
    intro z
    have h1 := sd_gamma_le (norm_closePhase hβ z) hb1
    have h2 : 2 / (1 - ‖b‖ ^ 2) * (p * α) ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hϖpos]; linarith
    calc ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * p * α
        = ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * (p * α) := by ring
      _ ≤ 2 / (1 - ‖b‖ ^ 2) * (p * α) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 4 := h2
  have hΔb : ∀ k, (i, k) ∉ A → ∀ z, |Δ k z| ≤
      12 * ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * p * dbar := by
    intro k hk z
    rw [hΔ k hk z, hQb2 k hk z]
    refine sd_real_jump (norm_nonneg _) hp0 hD0 hDd hd0 ?_ (hγle z)
    calc |(closeGamma b (closePhase (copyBeta τ ncp) z) * Qb k).re|
        ≤ ‖closeGamma b (closePhase (copyBeta τ ncp) z) * Qb k‖ := Complex.abs_re_le_norm _
      _ ≤ ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * (p * dbar) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hQb1 k hk) (norm_nonneg _)
      _ = _ := by ring
  have hΔmean : ∀ k, (i, k) ∉ A → ∫ z, Δ k z ∂ν = -4 * (μ * Qb k).re - 2 * M2 * p ^ 2 * Dbar := by
    intro k hk
    have hre : Integrable (fun z => (closeGamma b (closePhase (copyBeta τ ncp) z) * Qb k).re) ν :=
      (hgi.mul_const (Qb k)).re
    rw [integral_congr_ae (ae_of_all _ fun z => by rw [hΔ k hk z, hQb2 k hk z])]
    have hl : Integrable (fun z => 2 * ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 *
        p ^ 2 * Dbar) ν :=
      ((hgi2.const_mul 2).mul_const _).mul_const _
    rw [integral_sub (hre.const_mul _) hl, integral_const_mul, integral_mul_const,
      integral_mul_const, integral_const_mul]
    have h3 := integral_re (hgi.mul_const (Qb k))
    simp only [RCLike.re_to_complex] at h3
    rw [h3, integral_mul_const, ← hμe, ← hM2def]
  have hηe : etaPhys ν τ A S i = ‖μ‖ + 1 - copyOmega τ A i + p := by
    simp only [etaPhys, hnpos, ↓reduceIte, hμdef, hbdef, hpdef]
  have hωe : copyOmega τ A i = O.card * p := by rw [hOc]; rfl
  refine ⟨?_, ?_, fun k hk z => ?_⟩
  · -- the drift
    rw [Finset.sum_congr rfl fun k hk => hΔmean k (Finset.mem_filter.1 hk).2,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hA1 : |∑ k ∈ O, -4 * (μ * Qb k).re| ≤ 4 * ‖μ‖ * dbar := by
      calc |∑ k ∈ O, -4 * (μ * Qb k).re| ≤ ∑ k ∈ O, |-4 * (μ * Qb k).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ O, 4 * ‖μ‖ * (p * dbar) := Finset.sum_le_sum fun k hk => by
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hQb1 k (Finset.mem_filter.1 hk).2) (norm_nonneg _)
        _ = 4 * ‖μ‖ * dbar * copyOmega τ A i := by
            rw [Finset.sum_const, nsmul_eq_mul, hωe]; ring
        _ ≤ 4 * ‖μ‖ * dbar * 1 := mul_le_mul_of_nonneg_left hω.2 (by positivity)
        _ = 4 * ‖μ‖ * dbar := mul_one _
    have hr : |(b * μ).re| ≤ ‖μ‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1.le
    have hY : copyOmega τ A i * p * M2 * (α - p * W) = copyOmega τ A i * (1 + 2 * (b * μ).re) := by
      rw [← hmean, hϖe]; ring
    have hA2 := sd_real_drift hαpos (hW i i) hWα hp0 (by linarith) hω.1 hω.2 hD0 hDd hr hY
    have heq : (∑ k ∈ O, -4 * (μ * Qb k).re) - (O.card : ℝ) * (2 * M2 * p ^ 2 * Dbar) +
        2 * (Dbar / α) = (∑ k ∈ O, -4 * (μ * Qb k).re) +
          (-2 * (copyOmega τ A i * p * M2) * Dbar + 2 * Dbar / α) := by
      rw [hωe]; ring
    rw [heq, hηe]
    calc |(∑ k ∈ O, -4 * (μ * Qb k).re) +
          (-2 * (copyOmega τ A i * p * M2) * Dbar + 2 * Dbar / α)|
        ≤ |∑ k ∈ O, -4 * (μ * Qb k).re| +
          |-2 * (copyOmega τ A i * p * M2) * Dbar + 2 * Dbar / α| := abs_add_le _ _
      _ ≤ 4 * ‖μ‖ * dbar + 8 * (‖μ‖ + 1 - copyOmega τ A i + p) * dbar := add_le_add hA1 hA2
      _ ≤ 12 * (‖μ‖ + 1 - copyOmega τ A i + p) * dbar := by
          have : 0 ≤ (1 - copyOmega τ A i + p) * dbar := mul_nonneg (by linarith [hω.2]) hd0
          nlinarith [norm_nonneg μ]
  · -- the squared rate
    have hk2 : ∀ k ∈ O, ∫ z, Δ k z ^ 2 ∂ν ≤ 576 * p * dbar ^ 2 / α := by
      intro k hk
      have hk' := (Finset.mem_filter.1 hk).2
      calc ∫ z, Δ k z ^ 2 ∂ν
          ≤ ∫ z, 144 * p ^ 2 * dbar ^ 2 *
              ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
              (hgi2.const_mul _) (ae_of_all _ fun z => ?_)
            have h := hΔb k hk' z
            have h2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
            calc Δ k z ^ 2 ≤ (12 * ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * p * dbar) ^ 2 :=
                  h2
              _ = _ := by ring
        _ = 144 * p ^ 2 * dbar ^ 2 * M2 := integral_const_mul _ _
        _ ≤ 144 * p ^ 2 * dbar ^ 2 * (2 / (1 - ‖b‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hM2 b hb1) (by positivity)
        _ ≤ 144 * p ^ 2 * dbar ^ 2 * (4 / (p * α)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hϖpos (by positivity)]
            linarith
        _ = 576 * p * dbar ^ 2 / α := by field_simp; ring
    have hjen : dbar ^ 2 ≤ ∫ x', rowEn (scatW S) (sphereTest N R x') i ^ 2 ∂ρ :=
      sd_jensen (sd_rowEn_cont _ R i).measurable (C := 64 * α) fun x' => by
        rw [abs_of_nonneg (sd_rowEn_nonneg hW _ i)]
        exact sd_rowEn_le hW (sd_test_diff hR hRN x') i
    calc ∑ k ∈ O, ∫ z, Δ k z ^ 2 ∂ν ≤ ∑ _k ∈ O, 576 * p * dbar ^ 2 / α :=
          Finset.sum_le_sum hk2
      _ = 576 * (copyOmega τ A i * (dbar ^ 2 / α)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hωe]; ring
      _ ≤ 576 * (1 * (dbar ^ 2 / α)) := by
          gcongr
          exact hω.2
      _ ≤ 576 * ((∫ x', rowEn (scatW S) (sphereTest N R x') i ^ 2 ∂ρ) / α) := by
          rw [one_mul]
          gcongr
  · -- the jump
    have h1 := hΔb k hk z
    have h2 := hγle z
    calc |Δ k z| ≤ 12 * ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * p * dbar := h1
      _ ≤ 12 * ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * p * (64 * α) :=
          mul_le_mul_of_nonneg_left hd64 (by positivity)
      _ = 768 * (‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ * p * α) := by ring
      _ ≤ 768 * 4 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 3072 := by norm_num

end Site

/-! ### The angular weights against the sphere tests -/

section Cost

variable {N : ℕ} [NeZero N]

/-- `‖X_i − X_j‖² = r_ij²`. -/
private theorem sd_siteVec_dist (i j : Site N) :
    ‖siteVec N i - siteVec N j‖ ^ 2 = chordSq N i j := by
  simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

omit [NeZero N] in
/-- A continuous function is integrable over `[0, N)²`. -/
private theorem sd_intOn {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

/-- `‖E_n‖₁ ≤ V⁻¹ Σ_i η_i d_i` for nonnegative weights `η` (§42.1.3): the kernels have unit
mass and the pair integrals of (42.3) are at most `r_ij²`. -/
private theorem sd_GL_le (S : Matrix (Site N) (Site N) ℂ) {η : Site N → ℝ}
    (hη : ∀ i, 0 ≤ η i) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) :
    cNorm1 N (testE (scatW S) η n) ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, η i * siteEnergy S i := by
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hu0 : ∀ x', 0 ≤ ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i := fun x' =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hη i) (sd_rowEn_nonneg hW _ i)
  have huc : Continuous fun x' => ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (sd_rowEn_cont _ _ i)
  have huB : ∀ x', |∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i| ≤
      ∑ i, η i * (64 * wAlpha (scatW S) i) := fun x' => by
    rw [abs_of_nonneg (hu0 x')]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sd_rowEn_le hW (sd_test_diff hR hn x') i) (hη i)
  unfold cNorm1
  have habs : ∀ x, |testE (scatW S) η n x| =
      convPrev N n (fun x' => ∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i) x :=
    fun x => abs_of_nonneg (sd_conv_nonneg n hu0 x)
  simp only [habs]
  rw [sd_conv_int n huc.measurable huB]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpc : ∀ i k, Continuous fun x' =>
      ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2 := fun i k =>
    ((sd_test_cont _ i).sub (sd_test_cont _ k)).norm.pow 2
  rw [integral_finsetSum _ fun i _ => sd_intOn (f := fun x' =>
    η i * rowEn (scatW S) (sphereTest N (2 ^ n) x') i) (continuous_const.mul
      (sd_rowEn_cont _ _ i))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hη i)
  unfold rowEn siteEnergy
  rw [integral_finsetSum _ fun k _ => sd_intOn (f := fun x' => scatW S i k *
    ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2) (continuous_const.mul (hpc i k))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hW i k)
  have h := hpair N (2 ^ n) hR1 hn i k
  dsimp only at h
  rw [← sd_siteVec_dist]
  exact h.1.trans (min_le_left _ _)

end Cost

/-! ### The closures at a physical state -/

section Phys

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The aggregate update leaves `S` unchanged when the row of `i` in `S − 1` vanishes. -/
private theorem sd_agg_zero {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) {i : Site N}
    (h : ∀ j, (S - 1) i j = 0) (p : ℝ) (γ : ℂ) : 1 + closeAggregate S p i γ = S := by
  have hcol : ∀ j, (S - 1) j i = 0 := fun j => by
    have e : (S - 1) j i = (S - 1) i j := by
      rw [← Matrix.transpose_apply (S - 1) i j, Matrix.transpose_sub, Matrix.transpose_one,
        hsym]
    rw [e, h j]
  ext k l
  rw [Matrix.add_apply, show S k l = (1 : Matrix (Site N) (Site N) ℂ) k l + (S - 1) k l by
    simp]
  congr 1
  simp only [closeAggregate]
  by_cases hk : k = i
  · subst hk; simp [h]
  · by_cases hl : l = i
    · subst hl; simp [hcol]
    · have := h l
      simp only [hk, hl, ↓reduceIte, Complex.ofReal_one, one_mul, this, mul_zero, add_zero]

/-- The total row energy, the centroids and the squared row energies of the sphere test are
integrable against a probability law. -/
private theorem sd_ints {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (ρ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ρ] (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    Integrable (fun x' => rowEn (scatW S) (sphereTest N R x') i) ρ ∧
      Integrable (fun x' => ‖rowCent (scatW S) (sphereTest N R x') i‖ ^ 2) ρ ∧
      Integrable (fun x' => rowEn (scatW S) (sphereTest N R x') i ^ 2) ρ := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα0 : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hb : ∀ x', |rowEn (scatW S) (sphereTest N R x') i| ≤ 64 * wAlpha (scatW S) i :=
    fun x' => by
      rw [abs_of_nonneg (sd_rowEn_nonneg hW _ i)]
      exact sd_rowEn_le hW (sd_test_diff hR hRN x') i
  refine ⟨sd_int (sd_rowEn_cont _ R i).measurable hb,
    sd_int (sd_rowCent_cont _ R i).measurable
      (C := wAlpha (scatW S) i * (64 * wAlpha (scatW S) i)) fun x' => ?_,
    sd_int ((sd_rowEn_cont _ R i).pow 2).measurable (C := (64 * wAlpha (scatW S) i) ^ 2)
      fun x' => ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact (sd_cent_le hW _ i).trans (mul_le_mul_of_nonneg_left
      (sd_rowEn_le hW (sd_test_diff hR hRN x') i) hα0)
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x') 2

/-- The sum over open copies as a double sum over sites and their open copies. -/
private theorem sd_sum_open (A : Finset (Site N × Fin ncp)) (g : Site N × Fin ncp → ℝ) :
    ∑ c ∈ Finset.univ \ A, g c =
      ∑ i, ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A), g (i, k) := by
  have e : Finset.univ \ A = Finset.univ.filter (fun c => c ∉ A) := by
    ext c; simp
  rw [e, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

/-- The physical state after the closure of the open copy `(i, k)` with shift `z` is the
aggregate update (37.4) of the state before (Section 37.2.1). -/
private theorem sd_phys_insert {c₀ : ℝ} {v σ' : Site N → ℝ} {σ τ E Astar : ℝ}
    {A : Finset (Site N × Fin ncp)} (hadm : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) {i : Site N} {k : Fin ncp} (ha : (i, k) ∉ A) (z : ℝ) :
    physCopyState (torusHam N v) σ' τ (insert (i, k) A) (Function.update y (i, k) z) E =
      1 + closeAggregate (physCopyState (torusHam N v) σ' τ A y E) (copyP τ A i) i
        (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState (torusHam N v) σ' τ A y E - 1) i i)
          (closePhase (copyBeta τ ncp) z)) := by
  have hτ0 := hadm.tau_pos
  have hτ1 := hadm.tau_lt
  have hncp := hadm.ncp_pos
  have hσ0 : ∀ x, 0 ≤ σ' x := fun x => by
    rcases hadm.marks x with h | h <;> rw [h]
    exact hadm.sigma_pos.le
  have habs : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x =>
    mul_nonneg (hσ0 x) (sd_copyT_nonneg hτ0.le hτ1.le A x)
  have hS : physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) habs E (hadm.inv A y)
  have hsym : (physCopyState (torusHam N v) σ' τ A y E)ᵀ =
      physCopyState (torusHam N v) σ' τ A y E :=
    scatMatrix_transpose (physHam_symm v σ' A y) _ _ _
  have hyA : physCopyState (torusHam N v) σ' τ A (Function.update y (i, k) z) E =
      physCopyState (torusHam N v) σ' τ A y E := by
    unfold physCopyState
    rw [sd_physHam_congr _ _ (fun c hc => Function.update_of_ne
      (fun h => ha (by rw [← h]; exact hc)) _ _)]
  rcases hadm.marks i with h0 | hσ
  · rw [sd_state_zero τ k h0, hyA, sd_agg_zero hsym]
    intro j
    exact sd_scat_row_zero _ _ E (by simp [physAbsorb, h0]) j
  · have hσi : 0 < σ' i := hσ ▸ hadm.sigma_pos
    have hn : 0 < openCount A i := Finset.card_pos.2 ⟨k, by simp [ha]⟩
    obtain ⟨hp0, hp1⟩ := sd_copyP_bounds hncp hτ0 hτ1 A i hn
    have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
    have hd : 1 - closePhase (copyBeta τ ncp) (Function.update y (i, k) z (i, k)) *
        (1 + (copyP τ A i : ℂ) *
          (physCopyState (torusHam N v) σ' τ A (Function.update y (i, k) z) E - 1) i i) ≠ 0 := by
      rw [hyA, Function.update_self, Matrix.sub_apply, Matrix.one_apply_eq]
      exact sd_hd (sd_diag_le hS i) hp0 hp1 hβ z
    have := (physCopyState_insert hτ0 hτ1 hncp hσi ha (Function.update y (i, k) z) E
      (hadm.inv A _) hd).2
    rwa [hyA, Function.update_self] at this

end Phys

/-! ### The exposed law of the experiment -/

section Finite

open ProbabilityTheory Anderson2D.Boundary Anderson2D.Clock Anderson2D.Grid
  Anderson2D.Transmission.Resonant

/-- Conditioning on a set gives a finite measure. -/
private theorem sd_cond_finite {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    IsFiniteMeasure (ProbabilityTheory.cond μ s) := by
  refine ⟨?_⟩
  unfold ProbabilityTheory.cond
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ s) ⊤ with ht | ht
  · simp [ht]
  · rw [ENNReal.inv_mul_cancel h0 ht]
    exact ENNReal.one_lt_top

/-- The bump law of any half-width is a finite measure. -/
private theorem sd_bumpLaw_finite (w : ℝ) : IsFiniteMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hint : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have : Integrable (fun y : ℝ => bumpF (y / w) / w) := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (hint.comp_div hw).div_const w
  unfold bumpLaw
  exact isFiniteMeasure_withDensity_ofReal this.hasFiniteIntegral

/-- `φ_M` is integrable. -/
private theorem sd_gaussDens_integrable {ι : Type*} [Fintype ι] (M : ℝ) :
    Integrable (gaussDens (ι := ι) M) := by
  have := Integrable.fintype_prod (ι := ι) (μ := fun _ => (volume : Measure ℝ))
    (f := fun _ => gaussianPDFReal 0 (Real.toNNReal M⁻¹))
    (fun _ => integrable_gaussianPDFReal 0 _)
  exact this

/-- The density of a finite measure is integrable. -/
private theorem sd_rnDeriv_integrable {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

/-- The cell law of Lemma 24 is a finite measure. -/
private theorem sd_stdCellLaw_finite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) : IsFiniteMeasure (stdCellLaw χ M D₁ D₂ Db cc) := by
  have : ∀ r, IsFiniteMeasure (unifLaw r) := fun r => sd_cond_finite _ _
  have : ∀ w, IsFiniteMeasure (bumpLaw w) := sd_bumpLaw_finite
  have hm : IsFiniteMeasure (cellMarked (cellSide M) D₁ D₂ Db cc) := by
    unfold cellMarked markedLaw markedPrior boundaryLaw
    infer_instance
  have hc : IsFiniteMeasure (cellCompleted (cellSide M) χ M D₁ D₂ Db cc) := by
    unfold cellCompleted totalShiftLaw
    have := sd_cond_finite ((Measure.pi fun k => shiftLaw χ (shiftCut M) (cc.b k)).map
      fun y => ∑ k, y k) {d | |d| ≤ totalCut M}
    infer_instance
  have h1 : Integrable (fun y => markProb M * markedDens (cellSide M) D₁ D₂ Db cc y) :=
    (sd_rnDeriv_integrable (cellMarked (cellSide M) D₁ D₂ Db cc) volume).const_mul _
  have h2 : Integrable (fun y => gaussDens M y - markProb M *
      completedDens (cellSide M) χ M D₁ D₂ Db cc y) :=
    (sd_gaussDens_integrable M).sub
      ((sd_rnDeriv_integrable (cellCompleted (cellSide M) χ M D₁ D₂ Db cc) volume).const_mul _)
  have := isFiniteMeasure_withDensity_ofReal h1.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal h2.hasFiniteIntegral
  unfold stdCellLaw cellLaw
  infer_instance

/-- The exposed law is a finite measure. -/
private theorem sd_law_finite (e : Experiment) : IsFiniteMeasure e.law := by
  have := sd_stdCellLaw_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  unfold Experiment.law stdExposed exposedLaw cellStateLaw
  infer_instance

/-- Almost surely under the exposed law every strength is nonnegative. -/
private theorem sd_law_nonneg (e : Experiment) : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
  have := sd_stdCellLaw_finite e.χ e.M e.D₁ e.D₂ e.Db e.cc
  have hms : MeasurableSet {z : e.Sample | ∀ x, 0 ≤ z.2 x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
  unfold Experiment.law stdExposed exposedLaw
  rw [ae_map_iff (exposedMap_measurable _ _ _ _ _).aemeasurable hms]
  set μ := stdCellLaw e.χ e.M e.D₁ e.D₂ e.Db e.cc with hμ
  have hcell : ∀ (ν : Measure (ℝ × ℝ)) (s : Set (Bool × CellCoord (cellSide e.M))),
      (∀ᵐ y ∂ν, 0 ≤ y.1) → ∀ᵐ q ∂(μ.restrict s).prod ν, 0 ≤ q.2.1 := fun ν s hν =>
    Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℝ × ℝ => 0 ≤ y.1) hν
  have hcell2 : ∀ᵐ q ∂cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ))), 0 ≤ q.2.1 := by
    unfold cellStateLaw
    rw [ae_add_measure_iff]
    refine ⟨hcell _ _ ?_, hcell _ _ ?_⟩
    · exact (ae_dirac_iff (measurableSet_le measurable_const measurable_fst)).2 zero_le_one
    · exact (ae_dirac_iff (measurableSet_le measurable_const measurable_fst)).2 le_rfl
  have hfin : IsFiniteMeasure (cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
    unfold cellStateLaw
    infer_instance
  have hpi : ∀ᵐ w ∂(Measure.pi fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))), ∀ c, 0 ≤ (w c).2.1 := by
    rw [ae_all_iff]
    intro c
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet e.N (candPeriod e.M) e.c₀ =>
      cellStateLaw μ (Measure.dirac ((1 : ℝ), (0 : ℝ)))) (i := c)).eventually hcell2
  refine (Measure.quasiMeasurePreserving_fst.ae
    (p := fun w : (candSet e.N (candPeriod e.M) e.c₀ →
      (Bool × CellCoord (cellSide e.M)) × ℝ × ℝ) => ∀ c, 0 ≤ (w c).2.1) hpi).mono
    fun p hp x => ?_
  unfold exposedMap
  simp only []
  split_ifs with h1 h2
  · exact mul_nonneg (Real.exp_pos _).le (hp _)
  · exact le_rfl
  · exact le_rfl

end Finite

/-! ### Measurability on the experiment -/

section Meas

variable {α : Type*} [MeasurableSpace α]

/-- The determinant of a matrix with measurable entries is measurable. -/
private theorem sd_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The inverse of a matrix with measurable entries has measurable entries. -/
private theorem sd_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (sd_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine sd_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

variable {N : ℕ} [NeZero N]

/-- Entrywise measurability of the argument and of the resolvent at `ξ = 0`. -/
private theorem sd_meas_res (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatResolvent (H t) (a t) E 0 i j := by
  have hA : ∀ i j, Measurable fun t => scatArg (H t) (a t) E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  simp only [scatResolvent_eq]
  exact sd_meas_inv _ hA i j

/-- Entrywise measurability of the scattering matrix at `ξ = 0`. -/
private theorem sd_meas_scat (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatMatrix (H t) (a t) E 0 i j := by
  have hG := sd_meas_res H a E hH ha
  have hs : ∀ x, Measurable fun t => (((Real.sqrt (a t x) : ℝ)) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (ha x))
  have e : ∀ t, scatMatrix (H t) (a t) E 0 i j = (1 : Matrix (Site N) (Site N) ℂ) i j +
      2 * Complex.I * ((Real.sqrt (a t i) : ℝ) : ℂ) * scatResolvent (H t) (a t) E 0 i j *
        ((Real.sqrt (a t j) : ℝ) : ℂ) := fun t => by
    rw [← sd_scat_sub_one, Matrix.sub_apply]; ring
  simp only [e]
  exact measurable_const.add (((measurable_const.mul (hs i)).mul (hG i j)).mul (hs j))

end Meas

section ExpMeas

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment)

/-- The physical Hamiltonian of the experiment is entrywise measurable. -/
private theorem sd_ham_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab) i j := by
  simp only [physHam, torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    refine (measurable_const.add ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_fst))).add (Finset.measurable_sum _ fun k _ => ?_)
    simp only [Function.comp_apply]
    by_cases hc : (i, k) ∈ e.closed A
    · simp only [hc, ite_true]
      exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_pi_apply (e.lab (i, k))).comp measurable_snd)
    · simp only [hc, ite_false]
      exact measurable_const
  · simp only [h, ite_false]
    exact measurable_const

/-- The remaining strengths of the experiment are measurable. -/
private theorem sd_abs_meas (A : Finset (Fin e.m)) (x : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => physAbsorb p.1.2 e.τ (e.closed A) x := by
  simp only [physAbsorb]
  exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul measurable_const

/-- The state is entrywise measurable in the sample and the shifts. -/
private theorem sd_state_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 i j :=
  sd_meas_scat _ _ e.cc.E (sd_ham_meas e A) (sd_abs_meas e A) i j

/-- The current inverse is entrywise measurable in the sample and the shifts. -/
private theorem sd_resolvent_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 i j :=
  sd_meas_res _ _ e.cc.E (sd_ham_meas e A) (sd_abs_meas e A) i j

/-- The site energies of the state are measurable. -/
private theorem sd_site_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  unfold siteEnergy scatW
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((sd_state_meas e A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The transmission energy of the state is measurable. -/
private theorem sd_trans_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp only [transEnergy_eq_sum_siteEnergy]
  exact Finset.measurable_sum _ fun i _ => sd_site_meas e A i

/-- The integrand of (41.9) is measurable. -/
private theorem sd_F_meas [SFinite e.shift] (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (sd_site_meas e A i)
  have hμ : Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
    unfold Experiment.copyMean
    split_ifs
    · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
      exact measurable_const.add (measurable_const.mul
        ((sd_state_meas e A i i).sub measurable_const))
    · exact measurable_const
  refine hμ.norm.add (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le (measurable_const.mul (sd_resolvent_meas e A i i).norm)
    measurable_const

end ExpMeas

/-! ### Means on the experiment -/

section Means

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment) [IsProbabilityMeasure e.shift]

/-- The clock weights are nonnegative at nonnegative times. -/
private theorem sd_cw_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

/-- Each state law is a probability law. -/
private theorem sd_stateLaw_prob (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

/-- A measurable bounded function of the shifts is integrable against a state law. -/
private theorem sd_int_y (A : Finset (Fin e.m)) {g : (Fin e.m → ℝ) → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) : Integrable g (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := sd_stateLaw_prob e A
  exact sd_int hg hb

/-- The shift average of a jointly measurable state function is measurable in the sample. -/
private theorem sd_meas_w {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) (A : Finset (Fin e.m)) :
    Measurable fun w => ∫ y, G w y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := sd_stateLaw_prob e A
  exact (StronglyMeasurable.integral_prod_right (f := fun w y => G w y)
    hm.stronglyMeasurable).measurable

/-- The mixture at a sample of a measurable, almost surely bounded state function is
integrable in the sample. -/
private theorem sd_mix_int (s : ℝ) {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    {B : ℝ} (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    Integrable (fun w => clockMix (fun _ => e.shift) (G w) s) e.law := by
  have := sd_law_finite e
  have hmeas : Measurable fun w => clockMix (fun _ => e.shift) (G w) s := by
    unfold clockMix
    exact Finset.measurable_sum _ fun A _ => measurable_const.mul (sd_meas_w e (hm A) A)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ A, |clockWeight e.m s A| * B) ?_
  filter_upwards [hb] with w hw
  unfold clockMix
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  have := sd_stateLaw_prob e A
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
    (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
  rwa [probReal_univ, mul_one] at h

/-- The mean is monotone: `0 ≤ G ≤ H` almost surely, `H` measurable and bounded. -/
private theorem sd_mean_mono {s : ℝ} (hs : 0 ≤ s)
    {G H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hG : ∀ w A y, 0 ≤ G w A y)
    (hle : ∀ᵐ w ∂e.law, ∀ A y, G w A y ≤ H w A y)
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |H w A y| ≤ B) : e.mean G s ≤ e.mean H s := by
  unfold Experiment.mean
  refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) (sd_mix_int e s hm hb) ?_
  · exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (sd_cw_nonneg e.m hs A) (integral_nonneg fun y => hG w A y)
  · filter_upwards [hle, hb] with w hw hwb
    unfold clockMix
    refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (sd_cw_nonneg e.m hs A)
    exact integral_mono_of_nonneg (ae_of_all _ fun y => hG w A y)
      (sd_int_y e A ((hm A).comp (measurable_const.prodMk measurable_id)) (hwb A))
      (ae_of_all _ fun y => hw A y)

omit [IsProbabilityMeasure e.shift] in
/-- The mean is nonnegative for nonnegative state functions. -/
private theorem sd_mean_nonneg {s : ℝ} (hs : 0 ≤ s)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hG : ∀ w A y, 0 ≤ G w A y) :
    0 ≤ e.mean G s :=
  integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
    mul_nonneg (sd_cw_nonneg e.m hs A) (integral_nonneg fun y => hG w A y)

/-- The mean of `a (G₁ + b G₂) + k(A)` for measurable, almost surely bounded `G₁`, `G₂`. -/
private theorem sd_mean_lin (s a b : ℝ) {G₁ G₂ : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (k : Finset (Fin e.m) → ℝ)
    (hm₁ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₁ p.1 A p.2)
    (hm₂ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₂ p.1 A p.2) {B : ℝ}
    (hb₁ : ∀ᵐ w ∂e.law, ∀ A y, |G₁ w A y| ≤ B) (hb₂ : ∀ᵐ w ∂e.law, ∀ A y, |G₂ w A y| ≤ B) :
    e.mean (fun w A y => a * (G₁ w A y + b * G₂ w A y) + k A) s =
      a * (e.mean G₁ s + b * e.mean G₂ s) +
        (∑ A, clockWeight e.m s A * k A) * e.law.real Set.univ := by
  have := sd_law_finite e
  unfold Experiment.mean
  have hpt : ∀ᵐ w ∂e.law, clockMix (fun _ => e.shift)
      (fun A y => a * (G₁ w A y + b * G₂ w A y) + k A) s =
      a * (clockMix (fun _ => e.shift) (G₁ w) s + b * clockMix (fun _ => e.shift) (G₂ w) s) +
        ∑ A, clockWeight e.m s A * k A := by
    filter_upwards [hb₁, hb₂] with w hw₁ hw₂
    unfold clockMix
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have := sd_stateLaw_prob e A
    have i₁ : Integrable (fun y => G₁ w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) :=
      sd_int_y e A ((hm₁ A).comp (measurable_const.prodMk measurable_id)) (hw₁ A)
    have i₂ : Integrable (fun y => G₂ w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) :=
      sd_int_y e A ((hm₂ A).comp (measurable_const.prodMk measurable_id)) (hw₂ A)
    have hl : Integrable (fun y => a * (G₁ w A y + b * G₂ w A y))
        (stateLaw (fun _ : Fin e.m => e.shift) A) := (i₁.add (i₂.const_mul b)).const_mul a
    rw [integral_add hl (integrable_const _), integral_const_mul,
      integral_add i₁ (i₂.const_mul b), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    ring
  have hl : Integrable (fun w => a * (clockMix (fun _ => e.shift) (G₁ w) s +
      b * clockMix (fun _ => e.shift) (G₂ w) s)) e.law :=
    ((sd_mix_int e s hm₁ hb₁).add ((sd_mix_int e s hm₂ hb₂).const_mul b)).const_mul a
  rw [integral_congr_ae hpt, integral_add hl (integrable_const _),
    integral_const_mul, integral_add (sd_mix_int e s hm₁ hb₁)
      ((sd_mix_int e s hm₂ hb₂).const_mul b), integral_const_mul, integral_const, smul_eq_mul]
  ring

/-- The mean of a measurable, almost surely bounded state function is a finite combination of
the clock weights. -/
private theorem sd_mean_sum (s : ℝ) {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := by
  have := sd_law_finite e
  unfold Experiment.mean clockMix
  have hi : ∀ A, Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A))
      e.law := fun A => by
    refine Integrable.of_bound (sd_meas_w e (hm A) A).aestronglyMeasurable B ?_
    filter_upwards [hb] with w hw
    have := sd_stateLaw_prob e A
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  rw [integral_finsetSum _ fun A _ => (hi A).const_mul _]
  exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _

/-- The mean of a measurable, almost surely bounded state function is continuous in time. -/
private theorem sd_mean_cont {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) : Continuous fun s => e.mean G s := by
  simp only [sd_mean_sum e _ hm hb]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

end Means

/-! ### Bounds at one sample of the experiment -/

section ExpPt

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment)

/-- The state of the experiment is unitary at a sample with nonnegative strengths. -/
private theorem sd_exp_unitary (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y ∈ unitaryGroup (Site e.N) ℂ := by
  have habs : ∀ x, 0 ≤ physAbsorb w.2 e.τ (e.closed A) x := fun x =>
    mul_nonneg (hw x) (sd_copyT_nonneg hτ0 hτ1 _ x)
  unfold Experiment.state physCopyState
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det
  · exact scatMatrix_mem_unitaryGroup (physHam_symm _ _ _ _) habs _ hinv
  · rw [sd_scat_singular _ _ _ hinv]
    exact one_mem _

/-- `p_i(1 − p_i) ≥ βτ` at a site with an open copy. -/
private theorem sd_pp_ge {ι : Type*} [DecidableEq ι] {ncp : ℕ} (hncp : 0 < ncp) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast sd_openCount_le A i
  set t := copyT τ A i with htdef
  have hte : t = τ + copyBeta τ ncp * openCount A i := rfl
  have ht1 : t ≤ 1 := by
    rw [hte]; nlinarith
  have htβ : τ ≤ t - copyBeta τ ncp := by rw [hte]; nlinarith
  have ht0 : 0 < t := by linarith
  have hpe : copyP τ A i * (1 - copyP τ A i) = copyBeta τ ncp * (t - copyBeta τ ncp) / t ^ 2 := by
    unfold copyP
    rw [← htdef]
    field_simp
  rw [hpe, le_div_iff₀ (by positivity)]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h2 : copyBeta τ ncp * τ ≤ copyBeta τ ncp * (t - copyBeta τ ncp) :=
    mul_le_mul_of_nonneg_left htβ hβ.le
  nlinarith [mul_pos hβ hτ0]

/-- The integrand of (41.9) is bounded at a sample with nonnegative strengths. -/
private theorem sd_F_le [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (κc q : ℝ) :
    0 ≤ ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ∧
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hB1 : 0 ≤ 16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    have := mul_pos hβ hτ0
    positivity
  have hS := sd_exp_unitary e hτ0.le hτ1.le hw A y
  have hind : ∀ i, 0 ≤ (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) := fun i => by
    split_ifs <;> norm_num
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (norm_nonneg _) (hind i))
    (sd_site_nonneg _ i), ?_⟩
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i
    unfold Experiment.copyMean
    split_ifs with hn
    · obtain ⟨hp0, hp1⟩ := sd_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      have hpp := sd_pp_ge hncp hτ0 hτ1 (e.closed A) i hn
      refine (sd_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := sd_site_nonneg (e.state w A y) i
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

/-- `(42.6)` at one sample: `‖E_n‖₁ ≤ V⁻¹(F + 5e^{−T} d) + (64/π²) #{i : n_i < n_cp e^{−T}/2}`
for `τ ≤ e^{−2T}`, `T ≥ 1` and `1/(n_cp τ) ≤ e^{−T}`. -/
private theorem sd_exp_pt (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) {T : ℝ}
    (hτT : e.τ ≤ Real.exp (-(2 * T))) (hT : 1 ≤ T) (hp : 1 / (e.ncp * e.τ) ≤ Real.exp (-T))
    {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (κc q : ℝ) :
    cNorm1 e.N (testE (scatW (e.state w A y))
        (fun i => ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
          copyP e.τ (e.closed A) i) n) ≤
      ((e.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e.copyMean w A y i‖ +
          if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i) +
        5 * Real.exp (-T) * transEnergy (e.state w A y)) +
      64 / Real.pi ^ 2 * ∑ i, (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2
        then (1 : ℝ) else 0) := by
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hS := sd_exp_unitary e hτ0.le hτ1.le hw A y
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have heT : 0 < Real.exp (-T) := Real.exp_pos _
  have heT1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hpi : 0 < Real.pi ^ 2 := by positivity
  set S := e.state w A y with hSdef
  have hpT : ∀ i, copyP e.τ (e.closed A) i ≤ Real.exp (-T) := fun i =>
    (copyP_le hτ0 hτ1.le hncp (e.closed A) i).trans hp
  have hω := fun i => sd_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i
  have hη0 : ∀ i, 0 ≤ ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i := fun i => by
    have := sd_copyP_nonneg (ncp := e.ncp) hτ0.le hτ1.le (e.closed A) i
    linarith [norm_nonneg (e.copyMean w A y i), (hω i).2]
  refine (sd_GL_le S hη0 hn).trans ?_
  have hsite : ∀ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i) * siteEnergy S i ≤
      (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy S i + 5 * Real.exp (-T) * siteEnergy S i +
      64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
        (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2 then 1 else 0) := by
    intro i
    have hd0 := sd_site_nonneg S i
    have hdm := sd_site_le' hS i
    have hind : 0 ≤ (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h1 : ‖e.copyMean w A y i‖ * siteEnergy S i ≤
        (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
          siteEnergy S i :=
      mul_le_mul_of_nonneg_right (by linarith) hd0
    have h2 : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) * siteEnergy S i ≤
        5 * Real.exp (-T) * siteEnergy S i + 64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
          (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2 then 1 else 0) := by
      split_ifs with hbad
      · have hc : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤ 2 := by
          linarith [(hω i).1, hpT i]
        have : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
            siteEnergy S i ≤ 2 * (32 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) :=
          mul_le_mul hc hdm hd0 (by norm_num)
        have h5 : 0 ≤ 5 * Real.exp (-T) * siteEnergy S i := by positivity
        have e2 : 2 * (32 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
            = 64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * 1 := by
          ring
        linarith
      · have hcount : (e.ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount (e.closed A) i :=
          le_of_not_gt hbad
        have hom := copyOmega_ge hτ0 hτT hT hncp (e.closed A) i hcount
        have hc : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤
            5 * Real.exp (-T) := by linarith [hpT i]
        rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right hc hd0
    calc (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
          siteEnergy S i
        = ‖e.copyMean w A y i‖ * siteEnergy S i +
          (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) * siteEnergy S i := by
          ring
      _ ≤ _ := by linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsite i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← transEnergy_eq_sum_siteEnergy] at hsum
  have hN2 : (0 : ℝ) < ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hsum hN2.le
  have e3 : ((e.N : ℝ) ^ 2)⁻¹ * (64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) = 64 / Real.pi ^ 2 := by
    field_simp
  calc ((e.N : ℝ) ^ 2)⁻¹ * ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * siteEnergy S i
      ≤ ((e.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e.copyMean w A y i‖ +
          if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy S i) +
        5 * Real.exp (-T) * transEnergy S + 64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
          ∑ i, (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2
            then (1 : ℝ) else 0)) := this
    _ = _ := by rw [mul_add _ _ (64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * _), ← mul_assoc, e3]

/-- The clock weight of the closed sets with few open copies at `i`:
`Σ_A w_A(s) 1{n_i(A) < n_cp e^{−T}/2} ≤ exp(−n_cp e^{−T}/8)` for `0 ≤ s ≤ T`. -/
private theorem sd_bad_site {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (i : Site e.N) :
    ∑ A, clockWeight e.m s A *
      (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ≤
      Real.exp (-(e.ncp * Real.exp (-T) / 8)) := by
  let emb : Fin e.ncp ↪ Fin e.m := ⟨fun k => e.lab (i, k), fun k k' h => by
    have := e.lab.injective h
    simpa using this⟩
  set Si : Finset (Fin e.m) := Finset.univ.map emb with hSi
  have hcard : Si.card = e.ncp := by rw [hSi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hopen : ∀ A : Finset (Fin e.m), (openCount (e.closed A) i : ℝ) = ((Si \ A).card : ℝ) := by
    intro A
    have hmem : ∀ k : Fin e.ncp, (i, k) ∈ e.closed A ↔ emb k ∈ A := fun k => by
      simp only [Experiment.closed, Finset.mem_map_equiv, Equiv.symm_symm]
      rfl
    have h : Si \ A = (Finset.univ.filter fun k : Fin e.ncp => (i, k) ∉ e.closed A).map emb := by
      ext a
      simp only [hSi, Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and,
        Finset.mem_filter, hmem]
      constructor
      · rintro ⟨⟨k, rfl⟩, ha⟩
        exact ⟨k, ha, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, rfl⟩, hk⟩
    rw [h, Finset.card_map]
    rfl
  have h := mix_count_tail Si hs hsT
  rw [hcard] at h
  refine le_trans ?_ h
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
    (fun A _ _ => sd_cw_nonneg e.m hs A)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  rw [← hopen]
  exact hA.le

end ExpPt

/-- (42.5) in generator form at every admissible physical state: the drift of `Q_n` is
`−2Z_n + 𝓔_n` with `|𝓔_n| ≤ C E_n`, `Γ(Q_n) ≤ C P_{n−1} * Σ_i d_i(f)²/α_i`, `|ΔQ_n| ≤ C`. -/
theorem sphere_drift {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ)
      (σ τ E Astar : ℝ) (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ),
      PhysAdm c₀ v σ' σ τ E Astar A → ∀ n : ℕ, (2 : ℝ) ^ n ≤ N → ∀ x : ℝ × ℝ,
      let ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
      let St := fun A y => physCopyState (torusHam N v) σ' τ A y E
      let Q := fun A y => testQ (scatW (St A y)) n x
      |physGen ν Q A y + 2 * testZ (scatW (St A y)) Finset.univ n x| ≤
          C * testE (scatW (St A y)) (etaPhys ν τ A (St A y)) n x ∧
        physSqRate ν Q A y ≤ C * convPrev N n (fun x' => ∑ i,
          rowEn (scatW (St A y)) (sphereTest N (2 ^ n) x') i ^ 2 / scatAlpha (St A y) i) x ∧
        ∀ c ∉ A, ∀ z : ℝ, |Q (insert c A) (Function.update y c z) - Q A y| ≤ C := by
  obtain ⟨c₀, Cm, hc₀, -, hmom⟩ := angular_moments hχ
  refine ⟨c₀, 3072, hc₀, by norm_num, fun N _ ncp v σ' σ τ E Astar A y hadm n hn x => ?_⟩
  intro ν St Q
  have hτ0 := hadm.tau_pos
  have hτ1 := hadm.tau_lt
  have hncp := hadm.ncp_pos
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hΛ : 0 < Astar / σ := div_pos hadm.astar_pos hadm.sigma_pos
  have hν : IsProbabilityMeasure ν := sd_shiftLaw_prob hχ _ _
  have hM2 : ∀ b : ℂ, ‖b‖ < 1 →
      ∫ z, ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 ∂ν ≤ 2 / (1 - ‖b‖ ^ 2) :=
    fun b hb => (hmom _ _ hβ hΛ hadm.ratio b hb).2.2.1
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨ρ, hρ, hconv⟩ := sd_conv_rep (N := N) n x
  have hσ0 : ∀ x, 0 ≤ σ' x := fun x => by
    rcases hadm.marks x with h | h <;> rw [h]
    exact hadm.sigma_pos.le
  have habs : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x =>
    mul_nonneg (hσ0 x) (sd_copyT_nonneg hτ0.le hτ1.le A x)
  have hS : physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) habs E (hadm.inv A y)
  have hsym : (physCopyState (torusHam N v) σ' τ A y E)ᵀ =
      physCopyState (torusHam N v) σ' τ A y E :=
    scatMatrix_transpose (physHam_symm v σ' A y) _ _ _
  have hQe : ∀ A' y', Q A' y' = ∫ x', ∑ k, rowEn (scatW (physCopyState (torusHam N v) σ' τ A'
      y' E)) (sphereTest N (2 ^ n) x') k ∂ρ := fun A' y' => hconv _
  have hsite := fun i => sd_site hτ0 hτ1 hncp (A := A) i (by linarith [hadm.small_p i]) hS hsym
    hR hn ρ ν
    hM2 (fun k z => Q (insert (i, k) A) (Function.update y (i, k) z) - Q A y)
    (fun k hk z => by
      simp only [hQe]
      rw [sd_phys_insert hadm y hk z])
  have hG : physGen ν Q A y = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A),
      ∫ z, (Q (insert (i, k) A) (Function.update y (i, k) z) - Q A y) ∂ν :=
    sd_sum_open A _
  have hSq : physSqRate ν Q A y = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A),
      ∫ z, (Q (insert (i, k) A) (Function.update y (i, k) z) - Q A y) ^ 2 ∂ν :=
    sd_sum_open A _
  have hZ : testZ (scatW (St A y)) Finset.univ n x = ∑ i,
      (∫ x', ‖rowCent (scatW (physCopyState (torusHam N v) σ' τ A y E))
        (sphereTest N (2 ^ n) x') i‖ ^ 2 ∂ρ)
          / scatAlpha (physCopyState (torusHam N v) σ' τ A y E) i := by
    unfold testZ rowZ
    rw [hconv, integral_finsetSum _ fun i _ => ((sd_ints hR hn ρ _ i).2.1).div_const _]
    exact Finset.sum_congr rfl fun i _ => integral_div _ _
  have hE : testE (scatW (St A y)) (etaPhys ν τ A (St A y)) n x = ∑ i,
      etaPhys ν τ A (physCopyState (torusHam N v) σ' τ A y E) i *
        ∫ x', rowEn (scatW (physCopyState (torusHam N v) σ' τ A y E))
          (sphereTest N (2 ^ n) x') i ∂ρ := by
    unfold testE
    rw [hconv, integral_finsetSum _ fun i _ => ((sd_ints hR hn ρ _ i).1).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hC : convPrev N n (fun x' => ∑ i, rowEn (scatW (St A y)) (sphereTest N (2 ^ n) x') i ^ 2 /
      scatAlpha (St A y) i) x = ∑ i,
      (∫ x', rowEn (scatW (physCopyState (torusHam N v) σ' τ A y E))
        (sphereTest N (2 ^ n) x') i ^ 2 ∂ρ)
          / scatAlpha (physCopyState (torusHam N v) σ' τ A y E) i := by
    rw [hconv, integral_finsetSum _ fun i _ => ((sd_ints hR hn ρ _ i).2.2).div_const _]
    exact Finset.sum_congr rfl fun i _ => integral_div _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hG, hZ, hE, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := (hsite i).1
    have h0 := (abs_nonneg _).trans h1
    calc _ ≤ _ := h1
      _ ≤ _ := by nlinarith
  · rw [hSq, hC, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := (hsite i).2.1
    have h0 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A),
        ∫ z, (Q (insert (i, k) A) (Function.update y (i, k) z) - Q A y) ^ 2 ∂ν :=
      Finset.sum_nonneg fun k _ => integral_nonneg fun z => sq_nonneg _
    nlinarith
  · rintro ⟨i, k⟩ hc z
    exact (hsite i).2.2 k hc z

/-- (42.6): `E ∫₀ᵀ ‖E_n‖₁ ≤ C(ε + e^{−T}) V⁻¹ ∫₀ᵀ E d + o_{n_cp}(1)`. -/
theorem sphere_angular_cost {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → ∀ T κc q ε : ℝ, 2 < T → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) → (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T) →
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ e.N → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
        let e' := e.withNcp ncp
        (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y))
            (fun i => ‖e'.copyMean w A y i‖ + 1 - copyOmega e'.τ (e'.closed A) i +
              copyP e'.τ (e'.closed A) i) n)) s) ≤
          C * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
            (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) + η := by
  refine ⟨5, by norm_num, fun e he T κc q ε hT hτ0 hτT hinc n hn η hη => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have heT : 0 < Real.exp (-T) := Real.exp_pos _
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hL0 : 0 ≤ e.law.real Set.univ := measureReal_nonneg
  set K₂ : ℝ := 64 / Real.pi ^ 2 * e.law.real Set.univ * (e.N : ℝ) ^ 2 with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set c : ℝ := Real.exp (-T) / 8 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨⌈max (Real.exp T / e.τ) (T * K₂ / (c * η))⌉₊ + 1, fun ncp hncp => ?_⟩
  intro e'
  have hm1 : max (Real.exp T / e.τ) (T * K₂ / (c * η)) < ncp := by
    have := Nat.le_ceil (max (Real.exp T / e.τ) (T * K₂ / (c * η)))
    have h2 : ((⌈max (Real.exp T / e.τ) (T * K₂ / (c * η))⌉₊ + 1 : ℕ) : ℝ) ≤ ncp := by
      exact_mod_cast hncp
    push_cast at h2
    linarith
  have hncp0 : 0 < ncp := by
    have : (0 : ℝ) < ncp := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hm1
    exact_mod_cast this
  have hnτ : Real.exp T ≤ ncp * e.τ := by
    have := (le_max_left _ _).trans_lt hm1
    rw [div_lt_iff₀ hτ0] at this
    linarith
  have hp : 1 / ((e'.ncp : ℝ) * e'.τ) ≤ Real.exp (-T) := by
    change 1 / ((ncp : ℝ) * e.τ) ≤ Real.exp (-T)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos T) hnτ
  have hδ : T * K₂ * Real.exp (-(ncp * c)) ≤ η := by
    have hx : 0 < (ncp : ℝ) * c := mul_pos (by exact_mod_cast hncp0) hc0
    have h1 : Real.exp (-(ncp * c)) ≤ 1 / (ncp * c) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp ((ncp : ℝ) * c)])
    have h2 : T * K₂ / (c * η) ≤ ncp := ((le_max_right _ _).trans_lt hm1).le
    rw [div_le_iff₀ (mul_pos hc0 hη)] at h2
    have hTK : 0 ≤ T * K₂ := by positivity
    calc T * K₂ * Real.exp (-(ncp * c)) ≤ T * K₂ * (1 / (ncp * c)) :=
          mul_le_mul_of_nonneg_left h1 hTK
      _ ≤ η := by
          rw [mul_one_div, div_le_iff₀ hx]
          linarith
  have hχ' : IsShiftCutoff e'.χ := he ▸ hχ
  have hν : IsProbabilityMeasure e'.shift := sd_shiftLaw_prob hχ' _ _
  have hτ1 : e'.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    change e.τ < 1
    linarith
  have hτ0' : 0 < e'.τ := hτ0
  have hncp' : 0 < e'.ncp := hncp0
  have hβ : 0 < copyBeta e'.τ e'.ncp := div_pos (by linarith) (by exact_mod_cast hncp')
  set BF : ℝ := (e'.N : ℝ) ^ 2 * (16 * (e'.N : ℝ) ^ 2 / (Real.pi ^ 2 *
    (copyBeta e'.τ e'.ncp * e'.τ))) + (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2)
    with hBF
  set BD : ℝ := (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2) with hBD
  have hBF0 : 0 ≤ BF := by
    have := mul_pos hβ hτ0'
    positivity
  have hBD0 : 0 ≤ BD := by positivity
  have hgood := sd_law_nonneg e'
  have hpt : ∀ᵐ w ∂e'.law, ∀ A y,
      (0 ≤ ∑ i, (‖e'.copyMean w A y i‖ + if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e'.state w A y) i ∧
      ∑ i, (‖e'.copyMean w A y i‖ + if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e'.state w A y) i ≤ BF) ∧
      0 ≤ transEnergy (e'.state w A y) ∧ transEnergy (e'.state w A y) ≤ BD := by
    filter_upwards [hgood] with w hw A y
    have hS := sd_exp_unitary e' hτ0'.le hτ1.le hw A y
    refine ⟨sd_F_le e' hncp' hτ0' hτ1 hw A y κc q, ?_, transEnergy_le hS⟩
    rw [transEnergy_eq_sum_siteEnergy]
    exact Finset.sum_nonneg fun i _ => sd_site_nonneg _ i
  have hFb : ∀ᵐ w ∂e'.law, ∀ A y, |∑ i, (‖e'.copyMean w A y i‖ +
      if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i| ≤
      BF + BD := by
    filter_upwards [hpt] with w hw A y
    obtain ⟨⟨h0, h1⟩, -⟩ := hw A y
    rw [abs_of_nonneg h0]
    linarith
  have hDb : ∀ᵐ w ∂e'.law, ∀ A y, |transEnergy (e'.state w A y)| ≤ BF + BD := by
    filter_upwards [hpt] with w hw A y
    obtain ⟨-, h0, h1⟩ := hw A y
    rw [abs_of_nonneg h0]
    linarith
  have hFm := fun A => sd_F_meas e' A κc q
  have hDm := fun A => sd_trans_meas e' A
  have hDc := sd_mean_cont e' hDm hDb
  have hD0 : ∀ s, 0 ≤ s → 0 ≤ e'.mean (fun w A y => transEnergy (e'.state w A y)) s :=
    fun s hs => sd_mean_nonneg e' hs fun w A y =>
      Finset.sum_nonneg fun i _ => sd_site_nonneg _ i
  have hF0 : ∀ s, 0 ≤ s → 0 ≤ e'.mean (fun w A y => ∑ i, (‖e'.copyMean w A y i‖ +
      if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) s :=
    fun s hs => sd_mean_nonneg e' hs fun w A y => Finset.sum_nonneg fun i _ =>
      mul_nonneg (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num)) (sd_site_nonneg _ i)
  have hεD : ∀ s ∈ Set.Icc (0 : ℝ) T,
      0 ≤ (ε + Real.exp (-T)) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s := by
    intro s hs
    have h1 := (hinc ncp hncp0).2 s hs
    have h2 := hF0 s hs.1
    have h3 := hD0 s hs.1
    nlinarith
  have hb0 : ∀ A : Finset (Fin e'.m), 0 ≤ ∑ i : Site e'.N, (if (openCount (e'.closed A) i : ℝ) <
      e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) := fun A =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hb1 : ∀ A : Finset (Fin e'.m), ∑ i : Site e'.N, (if (openCount (e'.closed A) i : ℝ) <
      e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ≤ (e'.N : ℝ) ^ 2 := fun A => by
    calc _ ≤ ∑ _i : Site e'.N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = (e'.N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  have hN2 : 0 ≤ ((e'.N : ℝ) ^ 2)⁻¹ := by positivity
  have h5 : 0 ≤ 5 * Real.exp (-T) := by positivity
  have key : ∀ s ∈ Set.Icc (0 : ℝ) T,
      e'.mean (fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y))
        (fun i => ‖e'.copyMean w A y i‖ + 1 - copyOmega e'.τ (e'.closed A) i +
          copyP e'.τ (e'.closed A) i) n)) s ≤
      5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s + K₂ * Real.exp (-(ncp * c)) := by
    intro s hs
    have hle := sd_mean_mono e' hs.1
      (G := fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y))
        (fun i => ‖e'.copyMean w A y i‖ + 1 - copyOmega e'.τ (e'.closed A) i +
          copyP e'.τ (e'.closed A) i) n))
      (H := fun w A y => ((e'.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e'.copyMean w A y i‖ +
          if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) +
        5 * Real.exp (-T) * transEnergy (e'.state w A y)) +
        64 / Real.pi ^ 2 * ∑ i, (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2
          then (1 : ℝ) else 0))
      (fun w A y => mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _))
      (by
        filter_upwards [hgood] with w hw A y
        exact sd_exp_pt e' hncp' hτ0' hτT hT1 hp hn hw A y κc q)
      (fun A => ((hFm A).add (measurable_const.mul (hDm A))).const_mul _ |>.add
        measurable_const)
      (B := ((e'.N : ℝ) ^ 2)⁻¹ * (BF + 5 * Real.exp (-T) * BD) +
        64 / Real.pi ^ 2 * (e'.N : ℝ) ^ 2)
      (by
        filter_upwards [hpt] with w hw A y
        obtain ⟨⟨hF0', hF1⟩, hD0', hD1⟩ := hw A y
        have e1 := mul_le_mul_of_nonneg_left hD1 h5
        have e2 := mul_nonneg h5 hD0'
        have e3 : ((e'.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e'.copyMean w A y i‖ +
            if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
              siteEnergy (e'.state w A y) i) + 5 * Real.exp (-T) *
                transEnergy (e'.state w A y)) ≤
            ((e'.N : ℝ) ^ 2)⁻¹ * (BF + 5 * Real.exp (-T) * BD) :=
          mul_le_mul_of_nonneg_left (by linarith) hN2
        have e4 : 0 ≤ ((e'.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e'.copyMean w A y i‖ +
            if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
              siteEnergy (e'.state w A y) i) + 5 * Real.exp (-T) *
                transEnergy (e'.state w A y)) :=
          mul_nonneg hN2 (by linarith)
        have e5 := mul_le_mul_of_nonneg_left (hb1 A) (by positivity : (0 : ℝ) ≤ 64 / Real.pi ^ 2)
        have e6 := mul_nonneg (by positivity : (0 : ℝ) ≤ 64 / Real.pi ^ 2) (hb0 A)
        rw [abs_of_nonneg (by linarith)]
        linarith)
    rw [sd_mean_lin e' s _ _ _ hFm hDm hFb hDb] at hle
    have hbad : (∑ A, clockWeight e'.m s A * (64 / Real.pi ^ 2 * ∑ i : Site e'.N,
        (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0))) ≤
        64 / Real.pi ^ 2 * ((e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c))) := by
      rw [show (∑ A, clockWeight e'.m s A * (64 / Real.pi ^ 2 * ∑ i : Site e'.N,
          (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ)
            else 0))) = 64 / Real.pi ^ 2 * ∑ i : Site e'.N, ∑ A, clockWeight e'.m s A *
          (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ)
            else 0) from by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i : Site e'.N, ∑ A, clockWeight e'.m s A *
            (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0)
          ≤ ∑ _i : Site e'.N, Real.exp (-(ncp * c)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := sd_bad_site e' hs.1 hs.2 i
            have hcc : (e'.ncp : ℝ) * Real.exp (-T) / 8 = ncp * c := by
              have hne : (e'.ncp : ℝ) = ncp := rfl
              rw [hc, hne]; ring
            rw [hcc] at h
            simpa only [mul_comm (clockWeight _ _ _)] using h
        _ = (e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
            push_cast; ring
    have hinc' := (hinc ncp hncp0).2 s hs
    have hF0s := hF0 s hs.1
    have hD0s := hD0 s hs.1
    have hlaw : e'.law.real Set.univ = e.law.real Set.univ := rfl
    rw [hlaw] at hle
    have hbadL := mul_le_mul_of_nonneg_right hbad hL0
    have hK : 64 / Real.pi ^ 2 * ((e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c))) * e.law.real Set.univ =
        K₂ * Real.exp (-(ncp * c)) := by
      have hNe : (e'.N : ℝ) = e.N := rfl
      rw [hK₂, hNe]; ring
    have hmain : ((e'.N : ℝ) ^ 2)⁻¹ * (e'.mean (fun w A y => ∑ i, (‖e'.copyMean w A y i‖ +
        if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) s +
        5 * Real.exp (-T) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s) ≤
        5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
          e'.mean (fun w A y => transEnergy (e'.state w A y)) s := by
      have h1 : e'.mean (fun w A y => ∑ i, (‖e'.copyMean w A y i‖ +
          if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) s +
          5 * Real.exp (-T) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s ≤
          5 * (ε + Real.exp (-T)) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s := by
        linarith
      calc _ ≤ ((e'.N : ℝ) ^ 2)⁻¹ * (5 * (ε + Real.exp (-T)) *
            e'.mean (fun w A y => transEnergy (e'.state w A y)) s) :=
            mul_le_mul_of_nonneg_left h1 hN2
        _ = _ := by ring
    linarith
  have hRint : IntervalIntegrable (fun s => 5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
      e'.mean (fun w A y => transEnergy (e'.state w A y)) s + K₂ * Real.exp (-(ncp * c)))
      volume 0 T :=
    ((continuous_const.mul hDc).add continuous_const).intervalIntegrable 0 T
  have hT0 : (0 : ℝ) ≤ T := by linarith
  by_cases hgi : IntervalIntegrable (fun s => e'.mean (fun w A y => cNorm1 e'.N
      (testE (scatW (e'.state w A y)) (fun i => ‖e'.copyMean w A y i‖ + 1 -
        copyOmega e'.τ (e'.closed A) i + copyP e'.τ (e'.closed A) i) n)) s) volume 0 T
  · refine (intervalIntegral.integral_mono_on hT0 hgi hRint key).trans ?_
    have hi1 : IntervalIntegrable (fun s => 5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s) volume 0 T :=
      (continuous_const.mul hDc).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have : T * (K₂ * Real.exp (-(ncp * c))) ≤ η := by linarith [hδ]
    linarith
  · rw [intervalIntegral.integral_undef hgi]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..T, (ε + Real.exp (-T)) *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s :=
      intervalIntegral.integral_nonneg hT0 hεD
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : 0 ≤ 5 * ((e'.N : ℝ) ^ 2)⁻¹ * ((ε + Real.exp (-T)) *
        ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) :=
      mul_nonneg (by positivity) h1
    have h3 : 5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
        (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) =
        5 * ((e'.N : ℝ) ^ 2)⁻¹ * ((ε + Real.exp (-T)) *
        ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) := by ring
    rw [h3]
    linarith

/-! ### The threshold before the cell choice -/

/-- `sphere_angular_cost` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem sphere_angular_cost' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → ∀ T κc q ε : ℝ, 2 < T → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) →
      ∀ n : ℕ, (2 : ℝ) ^ n ≤ e.N → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T) →
      ∀ ncp, n₀ ≤ ncp →
        let e' := (e.withCell cc').withNcp ncp
        (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y))
            (fun i => ‖e'.copyMean w A y i‖ + 1 - copyOmega e'.τ (e'.closed A) i +
              copyP e'.τ (e'.closed A) i) n)) s) ≤
          C * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
            (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) + η := by
  refine ⟨5, by norm_num, fun e he T κc q ε hT hτ0 hτT n hn η hη => ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have heT : 0 < Real.exp (-T) := Real.exp_pos _
  have hpi : 0 < Real.pi ^ 2 := by positivity
  set K₂ : ℝ := 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2 with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  set c : ℝ := Real.exp (-T) / 8 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨⌈max (Real.exp T / e.τ) (T * K₂ / (c * η))⌉₊ + 1, fun cc' hmass hinc ncp hncp => ?_⟩
  intro e'
  have hL0 : 0 ≤ e'.law.real Set.univ := measureReal_nonneg
  have hmass' : e'.law Set.univ ≤ 1 := hmass
  have : IsFiniteMeasure e'.law := ⟨lt_of_le_of_lt hmass' ENNReal.one_lt_top⟩
  have hmassR : e'.law.real Set.univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass')
  have hm1 : max (Real.exp T / e.τ) (T * K₂ / (c * η)) < ncp := by
    have := Nat.le_ceil (max (Real.exp T / e.τ) (T * K₂ / (c * η)))
    have h2 : ((⌈max (Real.exp T / e.τ) (T * K₂ / (c * η))⌉₊ + 1 : ℕ) : ℝ) ≤ ncp := by
      exact_mod_cast hncp
    push_cast at h2
    linarith
  have hncp0 : 0 < ncp := by
    have : (0 : ℝ) < ncp := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hm1
    exact_mod_cast this
  have hnτ : Real.exp T ≤ ncp * e.τ := by
    have := (le_max_left _ _).trans_lt hm1
    rw [div_lt_iff₀ hτ0] at this
    linarith
  have hp : 1 / ((e'.ncp : ℝ) * e'.τ) ≤ Real.exp (-T) := by
    change 1 / ((ncp : ℝ) * e.τ) ≤ Real.exp (-T)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos T) hnτ
  have hδ : T * K₂ * Real.exp (-(ncp * c)) ≤ η := by
    have hx : 0 < (ncp : ℝ) * c := mul_pos (by exact_mod_cast hncp0) hc0
    have h1 : Real.exp (-(ncp * c)) ≤ 1 / (ncp * c) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp ((ncp : ℝ) * c)])
    have h2 : T * K₂ / (c * η) ≤ ncp := ((le_max_right _ _).trans_lt hm1).le
    rw [div_le_iff₀ (mul_pos hc0 hη)] at h2
    have hTK : 0 ≤ T * K₂ := by positivity
    calc T * K₂ * Real.exp (-(ncp * c)) ≤ T * K₂ * (1 / (ncp * c)) :=
          mul_le_mul_of_nonneg_left h1 hTK
      _ ≤ η := by
          rw [mul_one_div, div_le_iff₀ hx]
          linarith
  have hχ' : IsShiftCutoff e'.χ := he ▸ hχ
  have hν : IsProbabilityMeasure e'.shift := sd_shiftLaw_prob hχ' _ _
  have hτ1 : e'.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    change e.τ < 1
    linarith
  have hτ0' : 0 < e'.τ := hτ0
  have hncp' : 0 < e'.ncp := hncp0
  have hβ : 0 < copyBeta e'.τ e'.ncp := div_pos (by linarith) (by exact_mod_cast hncp')
  set BF : ℝ := (e'.N : ℝ) ^ 2 * (16 * (e'.N : ℝ) ^ 2 / (Real.pi ^ 2 *
    (copyBeta e'.τ e'.ncp * e'.τ))) + (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2)
    with hBF
  set BD : ℝ := (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2) with hBD
  have hBF0 : 0 ≤ BF := by
    have := mul_pos hβ hτ0'
    positivity
  have hBD0 : 0 ≤ BD := by positivity
  have hgood := sd_law_nonneg e'
  have hpt : ∀ᵐ w ∂e'.law, ∀ A y,
      (0 ≤ ∑ i, (‖e'.copyMean w A y i‖ + if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e'.state w A y) i ∧
      ∑ i, (‖e'.copyMean w A y i‖ + if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e'.state w A y) i ≤ BF) ∧
      0 ≤ transEnergy (e'.state w A y) ∧ transEnergy (e'.state w A y) ≤ BD := by
    filter_upwards [hgood] with w hw A y
    have hS := sd_exp_unitary e' hτ0'.le hτ1.le hw A y
    refine ⟨sd_F_le e' hncp' hτ0' hτ1 hw A y κc q, ?_, transEnergy_le hS⟩
    rw [transEnergy_eq_sum_siteEnergy]
    exact Finset.sum_nonneg fun i _ => sd_site_nonneg _ i
  have hFb : ∀ᵐ w ∂e'.law, ∀ A y, |∑ i, (‖e'.copyMean w A y i‖ +
      if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i| ≤
      BF + BD := by
    filter_upwards [hpt] with w hw A y
    obtain ⟨⟨h0, h1⟩, -⟩ := hw A y
    rw [abs_of_nonneg h0]
    linarith
  have hDb : ∀ᵐ w ∂e'.law, ∀ A y, |transEnergy (e'.state w A y)| ≤ BF + BD := by
    filter_upwards [hpt] with w hw A y
    obtain ⟨-, h0, h1⟩ := hw A y
    rw [abs_of_nonneg h0]
    linarith
  have hFm := fun A => sd_F_meas e' A κc q
  have hDm := fun A => sd_trans_meas e' A
  have hDc := sd_mean_cont e' hDm hDb
  have hD0 : ∀ s, 0 ≤ s → 0 ≤ e'.mean (fun w A y => transEnergy (e'.state w A y)) s :=
    fun s hs => sd_mean_nonneg e' hs fun w A y =>
      Finset.sum_nonneg fun i _ => sd_site_nonneg _ i
  have hF0 : ∀ s, 0 ≤ s → 0 ≤ e'.mean (fun w A y => ∑ i, (‖e'.copyMean w A y i‖ +
      if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) s :=
    fun s hs => sd_mean_nonneg e' hs fun w A y => Finset.sum_nonneg fun i _ =>
      mul_nonneg (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num)) (sd_site_nonneg _ i)
  have hεD : ∀ s ∈ Set.Icc (0 : ℝ) T,
      0 ≤ (ε + Real.exp (-T)) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s := by
    intro s hs
    have h1 := (hinc ncp hncp0).2 s hs
    have h2 := hF0 s hs.1
    have h3 := hD0 s hs.1
    nlinarith
  have hb0 : ∀ A : Finset (Fin e'.m), 0 ≤ ∑ i : Site e'.N, (if (openCount (e'.closed A) i : ℝ) <
      e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) := fun A =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hb1 : ∀ A : Finset (Fin e'.m), ∑ i : Site e'.N, (if (openCount (e'.closed A) i : ℝ) <
      e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ≤ (e'.N : ℝ) ^ 2 := fun A => by
    calc _ ≤ ∑ _i : Site e'.N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = (e'.N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  have hN2 : 0 ≤ ((e'.N : ℝ) ^ 2)⁻¹ := by positivity
  have h5 : 0 ≤ 5 * Real.exp (-T) := by positivity
  have key : ∀ s ∈ Set.Icc (0 : ℝ) T,
      e'.mean (fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y))
        (fun i => ‖e'.copyMean w A y i‖ + 1 - copyOmega e'.τ (e'.closed A) i +
          copyP e'.τ (e'.closed A) i) n)) s ≤
      5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s + K₂ * Real.exp (-(ncp * c)) := by
    intro s hs
    have hle := sd_mean_mono e' hs.1
      (G := fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y))
        (fun i => ‖e'.copyMean w A y i‖ + 1 - copyOmega e'.τ (e'.closed A) i +
          copyP e'.τ (e'.closed A) i) n))
      (H := fun w A y => ((e'.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e'.copyMean w A y i‖ +
          if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) +
        5 * Real.exp (-T) * transEnergy (e'.state w A y)) +
        64 / Real.pi ^ 2 * ∑ i, (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2
          then (1 : ℝ) else 0))
      (fun w A y => mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _))
      (by
        filter_upwards [hgood] with w hw A y
        exact sd_exp_pt e' hncp' hτ0' hτT hT1 hp hn hw A y κc q)
      (fun A => ((hFm A).add (measurable_const.mul (hDm A))).const_mul _ |>.add
        measurable_const)
      (B := ((e'.N : ℝ) ^ 2)⁻¹ * (BF + 5 * Real.exp (-T) * BD) +
        64 / Real.pi ^ 2 * (e'.N : ℝ) ^ 2)
      (by
        filter_upwards [hpt] with w hw A y
        obtain ⟨⟨hF0', hF1⟩, hD0', hD1⟩ := hw A y
        have e1 := mul_le_mul_of_nonneg_left hD1 h5
        have e2 := mul_nonneg h5 hD0'
        have e3 : ((e'.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e'.copyMean w A y i‖ +
            if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
              siteEnergy (e'.state w A y) i) + 5 * Real.exp (-T) *
                transEnergy (e'.state w A y)) ≤
            ((e'.N : ℝ) ^ 2)⁻¹ * (BF + 5 * Real.exp (-T) * BD) :=
          mul_le_mul_of_nonneg_left (by linarith) hN2
        have e4 : 0 ≤ ((e'.N : ℝ) ^ 2)⁻¹ * ((∑ i, (‖e'.copyMean w A y i‖ +
            if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) *
              siteEnergy (e'.state w A y) i) + 5 * Real.exp (-T) *
                transEnergy (e'.state w A y)) :=
          mul_nonneg hN2 (by linarith)
        have e5 := mul_le_mul_of_nonneg_left (hb1 A) (by positivity : (0 : ℝ) ≤ 64 / Real.pi ^ 2)
        have e6 := mul_nonneg (by positivity : (0 : ℝ) ≤ 64 / Real.pi ^ 2) (hb0 A)
        rw [abs_of_nonneg (by linarith)]
        linarith)
    rw [sd_mean_lin e' s _ _ _ hFm hDm hFb hDb] at hle
    have hbad : (∑ A, clockWeight e'.m s A * (64 / Real.pi ^ 2 * ∑ i : Site e'.N,
        (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0))) ≤
        64 / Real.pi ^ 2 * ((e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c))) := by
      rw [show (∑ A, clockWeight e'.m s A * (64 / Real.pi ^ 2 * ∑ i : Site e'.N,
          (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ)
            else 0))) = 64 / Real.pi ^ 2 * ∑ i : Site e'.N, ∑ A, clockWeight e'.m s A *
          (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ)
            else 0) from by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i : Site e'.N, ∑ A, clockWeight e'.m s A *
            (if (openCount (e'.closed A) i : ℝ) < e'.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0)
          ≤ ∑ _i : Site e'.N, Real.exp (-(ncp * c)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := sd_bad_site e' hs.1 hs.2 i
            have hcc : (e'.ncp : ℝ) * Real.exp (-T) / 8 = ncp * c := by
              have hne : (e'.ncp : ℝ) = ncp := rfl
              rw [hc, hne]; ring
            rw [hcc] at h
            simpa only [mul_comm (clockWeight _ _ _)] using h
        _ = (e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
            push_cast; ring
    have hinc' := (hinc ncp hncp0).2 s hs
    have hF0s := hF0 s hs.1
    have hD0s := hD0 s hs.1
    have hbadL := mul_le_mul_of_nonneg_right hbad hL0
    have hBL : 64 / Real.pi ^ 2 * ((e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c))) *
        e'.law.real Set.univ ≤ 64 / Real.pi ^ 2 * ((e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c))) :=
      mul_le_of_le_one_right (by positivity) hmassR
    have hK : 64 / Real.pi ^ 2 * ((e'.N : ℝ) ^ 2 * Real.exp (-(ncp * c))) =
        K₂ * Real.exp (-(ncp * c)) := by
      have hNe : (e'.N : ℝ) = e.N := rfl
      rw [hK₂, hNe]; ring
    have hmain : ((e'.N : ℝ) ^ 2)⁻¹ * (e'.mean (fun w A y => ∑ i, (‖e'.copyMean w A y i‖ +
        if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) s +
        5 * Real.exp (-T) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s) ≤
        5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
          e'.mean (fun w A y => transEnergy (e'.state w A y)) s := by
      have h1 : e'.mean (fun w A y => ∑ i, (‖e'.copyMean w A y i‖ +
          if κc * ‖e'.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e'.state w A y) i) s +
          5 * Real.exp (-T) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s ≤
          5 * (ε + Real.exp (-T)) * e'.mean (fun w A y => transEnergy (e'.state w A y)) s := by
        linarith
      calc _ ≤ ((e'.N : ℝ) ^ 2)⁻¹ * (5 * (ε + Real.exp (-T)) *
            e'.mean (fun w A y => transEnergy (e'.state w A y)) s) :=
            mul_le_mul_of_nonneg_left h1 hN2
        _ = _ := by ring
    linarith
  have hRint : IntervalIntegrable (fun s => 5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
      e'.mean (fun w A y => transEnergy (e'.state w A y)) s + K₂ * Real.exp (-(ncp * c)))
      volume 0 T :=
    ((continuous_const.mul hDc).add continuous_const).intervalIntegrable 0 T
  have hT0 : (0 : ℝ) ≤ T := by linarith
  by_cases hgi : IntervalIntegrable (fun s => e'.mean (fun w A y => cNorm1 e'.N
      (testE (scatW (e'.state w A y)) (fun i => ‖e'.copyMean w A y i‖ + 1 -
        copyOmega e'.τ (e'.closed A) i + copyP e'.τ (e'.closed A) i) n)) s) volume 0 T
  · refine (intervalIntegral.integral_mono_on hT0 hgi hRint key).trans ?_
    have hi1 : IntervalIntegrable (fun s => 5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s) volume 0 T :=
      (continuous_const.mul hDc).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have : T * (K₂ * Real.exp (-(ncp * c))) ≤ η := by linarith [hδ]
    linarith
  · rw [intervalIntegral.integral_undef hgi]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..T, (ε + Real.exp (-T)) *
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s :=
      intervalIntegral.integral_nonneg hT0 hεD
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : 0 ≤ 5 * ((e'.N : ℝ) ^ 2)⁻¹ * ((ε + Real.exp (-T)) *
        ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) :=
      mul_nonneg (by positivity) h1
    have h3 : 5 * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
        (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) =
        5 * ((e'.N : ℝ) ^ 2)⁻¹ * ((ε + Real.exp (-T)) *
        ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) := by ring
    rw [h3]
    linarith

end Anderson2D.Variation
