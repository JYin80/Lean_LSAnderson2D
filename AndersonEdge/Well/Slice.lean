module

public import Anderson2D.Grid.Space
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Integration

/-!
# The narrow slice, the tests and the likelihood

The four facts on Gaussian vectors of §60.3 [ss:well:3]: a set that is thin in one direction has
small probability, also after conditioning on the other directions; a test on few coordinates is not
much more likely to fail after a translation; the tail of the likelihood of a translation; and one
normalization over the field, the labels and the tuning variable.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Well

variable {ι Υ Z : Type} [Fintype ι] [MeasurableSpace Υ] [MeasurableSpace Z]

/-- The standard Gaussian vector has a probability law. -/
private theorem slice_isProb : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- The exponential moment of a linear form of a standard Gaussian vector. -/
private theorem slice_integral_exp (a : ι → ℝ) :
    ∫ x, Real.exp (∑ i, a i * x i) ∂stdGauss ι = Real.exp ((∑ i, a i ^ 2) / 2) := by
  have h1 : ∀ c : ℝ, ∫ t, Real.exp (c * t) ∂ProbabilityTheory.gaussianReal 0 1 =
      Real.exp (c ^ 2 / 2) := by
    intro c
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) c
    simpa [ProbabilityTheory.mgf] using h
  simp_rw [Real.exp_sum]
  unfold stdGauss
  rw [integral_fintype_prod_eq_prod (fun i t => Real.exp (a i * t))]
  simp_rw [h1]
  rw [← Real.exp_sum, Finset.sum_div]

/-- The exponential of a linear form is integrable. -/
private theorem slice_integrable_exp (a : ι → ℝ) :
    Integrable (fun x => Real.exp (∑ i, a i * x i)) (stdGauss ι) :=
  Integrable.of_integral_ne_zero (by rw [slice_integral_exp]; exact (Real.exp_pos _).ne')

/-- The characteristic function of a standard Gaussian vector. -/
private theorem slice_integral_cexp (a : ι → ℝ) :
    ∫ x, Complex.exp (((∑ i, a i * x i : ℝ) : ℂ) * Complex.I) ∂stdGauss ι =
      Complex.exp (-((∑ i, a i ^ 2 : ℝ) : ℂ) / 2) := by
  have h1 : ∀ c : ℝ, ∫ t, Complex.exp ((c : ℂ) * (t : ℂ) * Complex.I)
      ∂ProbabilityTheory.gaussianReal 0 1 = Complex.exp (-(c : ℂ) ^ 2 / 2) := by
    intro c
    rw [← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have h2 : ∀ x : ι → ℝ, Complex.exp (((∑ i, a i * x i : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp ((a i : ℂ) * (x i : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
    simp only [Complex.ofReal_mul]
  simp_rw [h2]
  unfold stdGauss
  rw [integral_fintype_prod_eq_prod
    (fun i (t : ℝ) => Complex.exp ((a i : ℂ) * (t : ℂ) * Complex.I))]
  simp_rw [h1]
  rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]

/-- Rotation invariance in one direction: replacing the component of a standard Gaussian vector
along a unit vector `e` by an independent standard normal variable keeps the law. -/
private theorem slice_map_resample (e : ι → ℝ) (he : ∑ i, e i ^ 2 = 1) :
    ((stdGauss ι).prod (ProbabilityTheory.gaussianReal 0 1)).map
        (fun p => p.1 + (p.2 - ∑ j, e j * p.1 j) • e) = stdGauss ι := by
  classical
  have := slice_isProb (ι := ι)
  have hT : Measurable fun p : (ι → ℝ) × ℝ => p.1 + (p.2 - ∑ j, e j * p.1 j) • e := by fun_prop
  apply Measure.ext_of_charFunDual
  funext L
  set c : ι → ℝ := fun i => L (Pi.single i 1) with hc
  have hL : ∀ x : ι → ℝ, L x = ∑ i, c i * x i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (Pi.single i (x i) : ι → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul, mul_comm]
  set d : ℝ := ∑ i, c i * e i with hd
  have hsplit : ∀ p : (ι → ℝ) × ℝ, L (p.1 + (p.2 - ∑ j, e j * p.1 j) • e) =
      (∑ i, (c i - d * e i) * p.1 i) + d * p.2 := by
    intro p
    have h1 : ∑ i, (c i - d * e i) * p.1 i = (∑ i, c i * p.1 i) - d * ∑ j, e j * p.1 j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [map_add, map_smul, smul_eq_mul, hL p.1, hL e, ← hd, h1]
    ring
  have hsq : ∑ i, (c i - d * e i) ^ 2 = (∑ i, c i ^ 2) - d ^ 2 := by
    have h1 : ∀ i, (c i - d * e i) ^ 2 = c i ^ 2 - 2 * d * (c i * e i) + d ^ 2 * e i ^ 2 :=
      fun i => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he,
      ← hd]
    ring
  have h1d : ∫ t, Complex.exp (((d * t : ℝ) : ℂ) * Complex.I)
      ∂ProbabilityTheory.gaussianReal 0 1 = Complex.exp (-((d ^ 2 : ℝ) : ℂ) / 2) := by
    simp_rw [Complex.ofReal_mul]
    rw [← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have hexp : ∀ p : (ι → ℝ) × ℝ,
      Complex.exp ((L (p.1 + (p.2 - ∑ j, e j * p.1 j) • e) : ℂ) * Complex.I) =
        Complex.exp (((∑ i, (c i - d * e i) * p.1 i : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((d * p.2 : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [hsplit p, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [charFunDual_apply, charFunDual_apply, integral_map hT.aemeasurable (by fun_prop)]
  simp_rw [hexp]
  rw [integral_prod_mul
    (fun x : ι → ℝ => Complex.exp (((∑ i, (c i - d * e i) * x i : ℝ) : ℂ) * Complex.I))
    (fun t : ℝ => Complex.exp (((d * t : ℝ) : ℂ) * Complex.I))]
  simp_rw [hL]
  rw [slice_integral_cexp, slice_integral_cexp, h1d, ← Complex.exp_add, hsq]
  congr 1
  push_cast
  ring

/-- A subset of the line in which two points differ by at most `L` has standard normal probability
at most `L / √(2π)`. -/
private theorem slice_gauss_le {A : Set ℝ} {L : ℝ} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → y - x ≤ L) :
    ProbabilityTheory.gaussianReal 0 1 A ≤ ENNReal.ofReal (L / Real.sqrt (2 * Real.pi)) := by
  have hpdf : ∀ x, ProbabilityTheory.gaussianPDF 0 1 x ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := sq_nonneg x
    linarith
  have hle : ProbabilityTheory.gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ • volume := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ hpdf)
  have hvol : volume A ≤ ENNReal.ofReal L := by
    refine (Real.volume_le_diam A).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact hA x hx y hy h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact hA y hy x hx h
  refine (hle A).trans ?_
  rw [smul_apply, smul_eq_mul, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- The slice for a standard Gaussian vector in the direction of a unit vector `e`. -/
private theorem slice_section (e : ι → ℝ) (he : ∑ i, e i ^ 2 = 1) {L : ℝ} {R E : Set (ι → ℝ)}
    (hR : MeasurableSet R) (hE : MeasurableSet E)
    (hthin : ∀ x, ∀ a b : ℝ, a ≤ b → x + a • e ∈ R → x + b • e ∈ R → b - a ≤ L)
    (hinv : ∀ x, ∀ a : ℝ, x ∈ E → x + a • e ∈ E) :
    stdGauss ι (R ∩ E) ≤ ENNReal.ofReal (L / Real.sqrt (2 * Real.pi)) * stdGauss ι E := by
  have := slice_isProb (ι := ι)
  have hT : Measurable fun p : (ι → ℝ) × ℝ => p.1 + (p.2 - ∑ j, e j * p.1 j) • e := by fun_prop
  conv_lhs => rw [← slice_map_resample e he, Measure.map_apply hT (hR.inter hE)]
  rw [Measure.prod_apply (hT (hR.inter hE)), ← lintegral_indicator_const hE]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    refine slice_gauss_le fun g hg g' hg' hgg => ?_
    have h := hthin x (g - ∑ j, e j * x j) (g' - ∑ j, e j * x j) (by linarith) hg.1 hg'.1
    linarith
  · rw [Set.indicator_of_notMem hx]
    have h : Prod.mk x ⁻¹' ((fun p : (ι → ℝ) × ℝ => p.1 + (p.2 - ∑ j, e j * p.1 j) • e) ⁻¹'
        (R ∩ E)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun g hg => hx ?_
      have h' := hinv _ (-(g - ∑ j, e j * x j)) hg.2
      simpa only [neg_smul, add_neg_cancel_right] using h'
    rw [h, measure_empty]

/-- The slice, §60.3 [ss:well:3]. If every line in the direction of the common shift of the
coordinates in `S` meets `R` in a set of diameter at most `ℓ`, and `E` does not depend on that
shift, then `R ∩ E` has probability at most `ℓ √#S / √(2π)` times that of `E`. The set `R` may
depend on the shift. -/
theorem slice_prob [DecidableEq ι] (π : Measure Υ) [IsProbabilityMeasure π] {S : Finset ι}
    (hS : S.Nonempty) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {R E : Set ((ι → ℝ) × Υ)} (hR : MeasurableSet R)
    (hE : MeasurableSet E)
    (hthin : ∀ X Y, ∀ t : ℝ, 0 ≤ t → (X, Y) ∈ R →
      ((fun i => X i + if i ∈ S then t else 0), Y) ∈ R → t ≤ ℓ)
    (hinv : ∀ X Y, ∀ t : ℝ, (X, Y) ∈ E → ((fun i => X i + if i ∈ S then t else 0), Y) ∈ E) :
    ((stdGauss ι).prod π) (R ∩ E) ≤
      ENNReal.ofReal (ℓ * Real.sqrt S.card / Real.sqrt (2 * Real.pi)) *
        ((stdGauss ι).prod π) E := by
  have := slice_isProb (ι := ι)
  set r : ℝ := Real.sqrt S.card with hr
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hr0 : 0 < r := Real.sqrt_pos.2 hn
  have hr2 : r ^ 2 = S.card := Real.sq_sqrt hn.le
  set e : ι → ℝ := fun i => if i ∈ S then r⁻¹ else 0 with he_def
  have he : ∑ i, e i ^ 2 = 1 := by
    have h : ∀ i, e i ^ 2 = if i ∈ S then (r ^ 2)⁻¹ else 0 := by
      intro i
      simp only [he_def]
      split_ifs
      · rw [inv_pow]
      · exact zero_pow two_ne_zero
    simp_rw [h]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hr2,
      mul_inv_cancel₀ hn.ne']
  have hshift : ∀ (x : ι → ℝ) (a : ℝ),
      x + a • e = fun i => x i + if i ∈ S then a * r⁻¹ else 0 := by
    intro x a
    funext i
    simp only [he_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Measure.prod_apply_symm (hR.inter hE), Measure.prod_apply_symm hE,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hE)]
  refine lintegral_mono fun y => ?_
  refine slice_section e he (R := (fun x => (x, y)) ⁻¹' R) (E := (fun x => (x, y)) ⁻¹' E)
    (measurable_prodMk_right hR) (measurable_prodMk_right hE) ?_ ?_
  · intro x a b hab ha hb
    have hsum : x + b • e = fun i => (x + a • e) i + if i ∈ S then (b - a) * r⁻¹ else 0 := by
      rw [← hshift, add_assoc, ← add_smul, add_sub_cancel]
    have hb' : (x + b • e, y) ∈ R := hb
    rw [hsum] at hb'
    have h := hthin (x + a • e) y ((b - a) * r⁻¹)
      (mul_nonneg (sub_nonneg.2 hab) (inv_nonneg.2 hr0.le)) ha hb'
    rwa [← div_eq_mul_inv, div_le_iff₀ hr0] at h
  · intro x a hx
    have h := hinv x y (a * r⁻¹) hx
    rw [← hshift] at h
    exact h

/-- The density of the normal law of mean `a` against the standard normal law. -/
private theorem slice_gaussian_density (a : ℝ) :
    ProbabilityTheory.gaussianReal a 1 = (ProbabilityTheory.gaussianReal 0 1).withDensity
      (fun t => ENNReal.ofReal (Real.exp (a * t - a ^ 2 / 2))) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero a one_ne_zero,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext t
  simp only [Pi.mul_apply, ProbabilityTheory.gaussianPDF]
  rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)]
  congr 1
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The translation formula for the standard Gaussian vector. -/
private theorem slice_map_add (a : ι → ℝ) :
    (stdGauss ι).map (fun x => x + a) = (stdGauss ι).withDensity
      (fun x => ENNReal.ofReal (Real.exp (∑ i, (a i * x i - a i ^ 2 / 2)))) := by
  have := slice_isProb (ι := ι)
  set g : ι → ℝ → ℝ≥0∞ := fun i t => ENNReal.ofReal (Real.exp (a i * t - a i ^ 2 / 2)) with hg_def
  have hg : ∀ i, Measurable (g i) := fun i => by
    simp only [hg_def]
    fun_prop
  have hD : ∀ x : ι → ℝ,
      ENNReal.ofReal (Real.exp (∑ i, (a i * x i - a i ^ 2 / 2))) = ∏ i, g i (x i) := by
    intro x
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  have h1 : (stdGauss ι).map (fun x => x + a) =
      Measure.pi fun i => ProbabilityTheory.gaussianReal (a i) 1 := by
    have hf : ∀ i, (ProbabilityTheory.gaussianReal 0 1).map (fun t => t + a i) =
        ProbabilityTheory.gaussianReal (a i) 1 := fun i => by
      rw [ProbabilityTheory.gaussianReal_map_add_const, zero_add]
    have hσ : ∀ i, SigmaFinite
        ((ProbabilityTheory.gaussianReal 0 1).map (fun t => t + a i)) := fun i => by
      rw [hf i]
      infer_instance
    have h := Measure.pi_map_pi (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
      (f := fun i t => t + a i) (hμ := hσ)
      (fun i => (measurable_id.add_const (a i)).aemeasurable)
    simp only [hf] at h
    exact h
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  have hind : ∀ x : ι → ℝ, (Set.univ.pi s).indicator
        (fun x => ENNReal.ofReal (Real.exp (∑ i, (a i * x i - a i ^ 2 / 2)))) x =
      ∏ i, (s i).indicator (g i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, hD x]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) (g i)).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (g i))).symm
  have hprod : ∫⁻ x, ∏ i, (s i).indicator (g i) (x i) ∂stdGauss ι =
      ∏ i, ∫⁻ x, (s i).indicator (g i) (x i) ∂stdGauss ι := by
    have hmeas : ∀ i, Measurable ((s i).indicator (g i)) := fun i => (hg i).indicator (hs i)
    refine ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun i (x : ι → ℝ) => (s i).indicator (g i) (x i)) ?_
      fun i => (hmeas i).comp (measurable_pi_apply i)
    exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1)
      (X := fun i => (s i).indicator (g i)) fun i => (hmeas i).aemeasurable
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : ∫⁻ x, (s i).indicator (g i) (x i) ∂stdGauss ι =
      ∫⁻ t, (s i).indicator (g i) t ∂ProbabilityTheory.gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) i).lintegral_comp
      ((hg i).indicator (hs i))
  rw [h2, lintegral_indicator (hs i), ← withDensity_apply _ (hs i), slice_gaussian_density (a i)]

/-- A failure of a test on the coordinates in `F` and on the labels, after the translation of the
field by `v`: by Cauchy–Schwarz only the part of `v` on `F` enters (§60.3 [ss:well:3]). -/
theorem shift_test (π : Measure Υ) [IsProbabilityMeasure π] (F : Finset ι) (v : ι → ℝ)
    {B : Set ((ι → ℝ) × Υ)} (hB : MeasurableSet B)
    (hF : ∀ X X' Y, (∀ i ∈ F, X i = X' i) → ((X, Y) ∈ B ↔ (X', Y) ∈ B)) :
    ((stdGauss ι).prod π).real {w | (w.1 + v, w.2) ∈ B} ≤
      Real.sqrt (((stdGauss ι).prod π).real B) * Real.exp ((∑ i ∈ F, v i ^ 2) / 2) := by
  classical
  have := slice_isProb (ι := ι)
  set a : ι → ℝ := fun i => if i ∈ F then v i else 0 with ha
  have hsa : ∑ i, a i ^ 2 = ∑ i ∈ F, v i ^ 2 := by
    have h : ∀ i, a i ^ 2 = if i ∈ F then v i ^ 2 else 0 := by
      intro i
      simp only [ha]
      split_ifs
      · rfl
      · exact zero_pow two_ne_zero
    simp_rw [h]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  obtain ⟨D, hD⟩ : ∃ D : (ι → ℝ) → ℝ, D = fun x => Real.exp (∑ i, (a i * x i - a i ^ 2 / 2)) :=
    ⟨_, rfl⟩
  have hDm : Measurable D := by
    simp only [hD]
    fun_prop
  have hD0 : ∀ x, 0 ≤ D x := fun x => by
    simp only [hD]
    exact (Real.exp_pos _).le
  have hset : {w : (ι → ℝ) × Υ | (w.1 + v, w.2) ∈ B} = Prod.map (fun x => x + a) id ⁻¹' B := by
    ext w
    refine hF (w.1 + v) (w.1 + a) w.2 fun i hi => ?_
    simp only [Pi.add_apply, ha, ite_eq_left hi]
  have hta : Measurable fun x : ι → ℝ => x + a := measurable_id.add_const a
  have hmeas : ((stdGauss ι).prod π) {w | (w.1 + v, w.2) ∈ B} =
      ∫⁻ w in B, ENNReal.ofReal (D w.1) ∂(stdGauss ι).prod π := by
    have hmap : ((stdGauss ι).prod π).map (Prod.map (fun x => x + a) id) =
        ((stdGauss ι).map (fun x => x + a)).prod π := by
      have h := Measure.map_prod_map (stdGauss ι) π hta measurable_id
      rw [Measure.map_id] at h
      exact h.symm
    rw [hset, ← Measure.map_apply (hta.prodMap measurable_id) hB, hmap, slice_map_add,
      prod_withDensity_left (by fun_prop), withDensity_apply _ hB]
    simp only [hD]
  have hreal : ((stdGauss ι).prod π).real {w | (w.1 + v, w.2) ∈ B} =
      ∫ w, B.indicator (fun _ => (1 : ℝ)) w * D w.1 ∂(stdGauss ι).prod π := by
    have h : (fun w => B.indicator (fun _ => (1 : ℝ)) w * D w.1) =
        B.indicator fun w => D w.1 := by
      funext w
      by_cases hw : w ∈ B
      · simp only [Set.indicator_of_mem hw, one_mul]
      · simp only [Set.indicator_of_notMem hw, zero_mul]
    rw [h, integral_indicator hB,
      integral_eq_lintegral_of_nonneg_ae (f := fun w : (ι → ℝ) × Υ => D w.1)
        (ae_of_all _ fun w => hD0 w.1) (hDm.comp measurable_fst).aestronglyMeasurable,
      measureReal_def, hmeas]
  have hsq : ∀ x, D x ^ 2 = Real.exp (∑ i, 2 * a i * x i) * Real.exp (-∑ i, a i ^ 2) := by
    intro x
    simp only [hD]
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      Nat.cast_ofNat, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)
  have hint : Integrable (fun w : (ι → ℝ) × Υ => D w.1 ^ 2) ((stdGauss ι).prod π) := by
    simp_rw [hsq]
    exact ((slice_integrable_exp fun i => 2 * a i).comp_fst π).mul_const _
  have hf2 : MemLp (B.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal 2) ((stdGauss ι).prod π) :=
    (memLp_const 1).indicator hB.nullMeasurableSet
  have hg2 : MemLp (fun w : (ι → ℝ) × Υ => D w.1) (ENNReal.ofReal 2) ((stdGauss ι).prod π) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq (hDm.comp measurable_fst).aestronglyMeasurable).2 hint
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (stdGauss ι).prod π)
    (f := B.indicator fun _ => (1 : ℝ)) (g := fun w : (ι → ℝ) × Υ => D w.1)
    Real.HolderConjugate.two_two
    (ae_of_all _ fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)
    (ae_of_all _ fun w => hD0 w.1) hf2 hg2
  have h1 : ∫ w, B.indicator (fun _ => (1 : ℝ)) w ^ (2 : ℝ) ∂(stdGauss ι).prod π =
      ((stdGauss ι).prod π).real B := by
    have h : (fun w => B.indicator (fun _ => (1 : ℝ)) w ^ (2 : ℝ)) = B.indicator 1 := by
      funext w
      by_cases hw : w ∈ B
      · simp only [Set.indicator_of_mem hw, Real.one_rpow, Pi.one_apply]
      · simp only [Set.indicator_of_notMem hw, Real.zero_rpow two_ne_zero]
    rw [h, integral_indicator_one hB]
  have h2 : ∫ w, D w.1 ^ (2 : ℝ) ∂(stdGauss ι).prod π = Real.exp (∑ i, a i ^ 2) := by
    simp_rw [Real.rpow_two]
    rw [integral_fun_fst (fun x => D x ^ 2), probReal_univ, one_smul]
    simp_rw [hsq]
    rw [integral_mul_const, slice_integral_exp, ← Real.exp_add]
    congr 1
    have h : ∑ i, (2 * a i) ^ 2 = 4 * ∑ i, a i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    ring
  rw [h1, h2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.exp_half, hsa] at hCS
  rw [hreal]
  exact hCS

/-- The likelihood of the translation by `v`, `|v|² ≤ s`, at the translated point exceeds `e^l` with
probability at most `exp (-(l - s/2)²/(2s))` (§60.3 [ss:well:3]). -/
theorem likelihood_tail (v : ι → ℝ) {s l : ℝ} (hs : 0 < s) (hv : ∑ i, v i ^ 2 ≤ s)
    (hl : s / 2 ≤ l) :
    (stdGauss ι).real {X | l < (∑ i, v i * X i) + (∑ i, v i ^ 2) / 2} ≤
      Real.exp (-((l - s / 2) ^ 2 / (2 * s))) := by
  have := slice_isProb (ι := ι)
  set q : ℝ := ∑ i, v i ^ 2 with hq
  set t : ℝ := (l - s / 2) / s with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hl) hs.le
  have hexp : ∀ x : ι → ℝ, Real.exp (t * ((∑ i, v i * x i) + q / 2)) =
      Real.exp (∑ i, t * v i * x i) * Real.exp (t * q / 2) := by
    intro x
    rw [← Real.exp_add, mul_add, Finset.mul_sum, ← mul_div_assoc]
    simp_rw [mul_assoc]
  have hint : Integrable (fun x : ι → ℝ => Real.exp (t * ((∑ i, v i * x i) + q / 2)))
      (stdGauss ι) := by
    simp_rw [hexp]
    exact (slice_integrable_exp fun i => t * v i).mul_const _
  have hmgf : ProbabilityTheory.mgf (fun x : ι → ℝ => (∑ i, v i * x i) + q / 2) (stdGauss ι) t =
      Real.exp (t ^ 2 * q / 2 + t * q / 2) := by
    unfold ProbabilityTheory.mgf
    simp_rw [hexp]
    rw [integral_mul_const, slice_integral_exp, ← Real.exp_add]
    have h : ∑ i, (t * v i) ^ 2 = t ^ 2 * q := by
      rw [hq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
  have hsub : {X : ι → ℝ | l < (∑ i, v i * X i) + q / 2} ⊆
      {X | l ≤ (∑ i, v i * X i) + q / 2} :=
    Set.ofPred_subset_ofPred.2 fun _ h => le_of_lt h
  refine (measureReal_mono hsub).trans
    ((ProbabilityTheory.measure_ge_le_exp_mul_mgf l ht0 hint).trans ?_)
  rw [hmgf, ← Real.exp_add, Real.exp_le_exp]
  have hls : l - s / 2 = t * s := (div_mul_cancel₀ _ hs.ne').symm
  have hrhs : -((l - s / 2) ^ 2 / (2 * s)) = -t * l + (t ^ 2 * s / 2 + t * s / 2) := by
    have h : l = t * s + s / 2 := by linarith
    rw [hls, h]
    field_simp
    ring
  rw [hrhs]
  gcongr

/-- One normalization over the field, the labels and the tuning variable `z`, §60.3 [ss:well:3]: the
law of the translated field and of the labels on a set `R` of prior mass at least `w`, on which the
likelihood is at most `e^l`, has density at most `e^l / w` and is carried by the image of `R`. -/
theorem translate_select (π : Measure Υ) [IsProbabilityMeasure π] (ζ : Measure Z)
    [IsProbabilityMeasure ζ] {v : Z → ι → ℝ} (hv : Measurable v) {R : Set ((ι → ℝ) × Υ × Z)}
    (hR : MeasurableSet R) {l w : ℝ} (hw : 0 < w)
    (hmass : ENNReal.ofReal w ≤ ((stdGauss ι).prod (π.prod ζ)) R)
    (hl : ∀ r ∈ R, (∑ i, v r.2.2 i * r.1 i) + (∑ i, v r.2.2 i ^ 2) / 2 ≤ l) :
    ∃ β : Measure ((ι → ℝ) × Υ), IsProbabilityMeasure β ∧
      β ≤ ENNReal.ofReal (Real.exp l / w) • (stdGauss ι).prod π ∧
      ∀ G : Set ((ι → ℝ) × Υ), MeasurableSet G →
        (∀ r ∈ R, (r.1 + v r.2.2, r.2.1) ∈ G) → β Gᶜ = 0 := by
  have := slice_isProb (ι := ι)
  set μ := (stdGauss ι).prod (π.prod ζ) with hμ
  set T : (ι → ℝ) × Υ × Z → (ι → ℝ) × Υ := fun r => (r.1 + v r.2.2, r.2.1) with hT_def
  have hT : Measurable T :=
    (measurable_fst.add (hv.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd)
  have hR0 : μ R ≠ 0 := ((ENNReal.ofReal_pos.2 hw).trans_le hmass).ne'
  have hRt : μ R ≠ ∞ := measure_ne_top _ _
  have hdens : (μ.restrict R).map T ≤ ENNReal.ofReal (Real.exp l) • (stdGauss ι).prod π := by
    refine Measure.le_iff.2 fun G hG => ?_
    have hTG : MeasurableSet (T ⁻¹' G ∩ R) := (hT hG).inter hR
    rw [Measure.map_apply hT hG, Measure.restrict_apply (hT hG), smul_apply,
      smul_eq_mul, hμ, Measure.prod_apply_symm hTG]
    have hsec : ∀ p : Υ × Z, stdGauss ι ((fun x => (x, p)) ⁻¹' (T ⁻¹' G ∩ R)) ≤
        ENNReal.ofReal (Real.exp l) * stdGauss ι ((fun x => (x, p.1)) ⁻¹' G) := by
      intro p
      set a : ι → ℝ := v p.2 with ha
      set H : Set (ι → ℝ) := {x | (∑ i, a i * x i) - (∑ i, a i ^ 2) / 2 ≤ l} with hH
      have hHm : MeasurableSet H :=
        measurableSet_le (by fun_prop) measurable_const
      have hGH : MeasurableSet ((fun x => (x, p.1)) ⁻¹' G ∩ H) :=
        (measurable_prodMk_right hG).inter hHm
      have hsub : (fun x => (x, p)) ⁻¹' (T ⁻¹' G ∩ R) ⊆
          (fun x => x + a) ⁻¹' ((fun x => (x, p.1)) ⁻¹' G ∩ H) := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        have h : (∑ i, a i * x i) + (∑ i, a i ^ 2) / 2 ≤ l := hl (x, p) hx.2
        have h' : ∑ i, a i * (x + a) i = (∑ i, a i * x i) + ∑ i, a i ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
        simp only [hH, Set.mem_ofPred_eq, h']
        linarith
      refine (measure_mono hsub).trans ?_
      rw [← Measure.map_apply (measurable_add_const a) hGH, slice_map_add, withDensity_apply _ hGH]
      have hmono : stdGauss ι ((fun x => (x, p.1)) ⁻¹' G ∩ H) ≤
          stdGauss ι ((fun x => (x, p.1)) ⁻¹' G) := measure_mono Set.inter_subset_left
      refine (setLIntegral_mono measurable_const fun x hx => ?_).trans
        ((setLIntegral_const _ _).le.trans (mul_le_mul_right hmono _))
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      exact hx.2
    refine (lintegral_mono hsec).trans (le_of_eq ?_)
    have hGm : Measurable fun y : Υ => stdGauss ι ((fun x => (x, y)) ⁻¹' G) :=
      measurable_measure_prodMk_right hG
    have hfst : ∫⁻ p : Υ × Z, stdGauss ι ((fun x => (x, p.1)) ⁻¹' G) ∂π.prod ζ =
        ∫⁻ y, stdGauss ι ((fun x => (x, y)) ⁻¹' G) ∂π :=
      (measurePreserving_fst (μ := π) (ν := ζ)).lintegral_comp hGm
    have hcomp : Measurable fun p : Υ × Z => stdGauss ι ((fun x => (x, p.1)) ⁻¹' G) :=
      hGm.comp measurable_fst
    rw [lintegral_const_mul _ hcomp, hfst, Measure.prod_apply_symm hG]
  refine ⟨(μ R)⁻¹ • (μ.restrict R).map T, ⟨?_⟩, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul, Measure.map_apply hT MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hR0 hRt]
  · refine Measure.le_iff.2 fun G hG => ?_
    have h := hdens G
    simp only [smul_apply, smul_eq_mul] at h ⊢
    refine (mul_le_mul' (ENNReal.inv_le_inv.2 hmass) h).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos hw, ENNReal.div_eq_inv_mul, mul_assoc]
  · intro G hG hGR
    have h : T ⁻¹' Gᶜ ∩ R = ∅ :=
      Set.eq_empty_of_forall_notMem fun r hr => hr.1 (hGR r hr.2)
    rw [smul_apply, smul_eq_mul, Measure.map_apply hT hG.compl,
      Measure.restrict_apply (hT hG.compl), h, measure_empty, mul_zero]

end AndersonEdge.Well
