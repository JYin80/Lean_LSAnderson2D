module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The Ornstein–Uhlenbeck semigroup, §39.1.2

The density `φ_M` of i.i.d. `N(0, M⁻¹)` coordinates, the Ornstein–Uhlenbeck generator and its
Mehler semigroup, the reversibility of the semigroup with respect to `φ_M`, and its sup-norm
contraction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

/-- `φ_M`, the density of i.i.d. `N(0, M⁻¹)` coordinates. -/
def gaussDens {ι : Type*} [Fintype ι] (M : ℝ) (y : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 (Real.toNNReal M⁻¹) (y i)

section OU

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Ornstein–Uhlenbeck generator `𝓛 = M⁻¹ Σ ∂_j² - Σ y_j ∂_j`. -/
def ouGen (M : ℝ) (F : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ j, (M⁻¹ * iteratedFDeriv ℝ 2 F y (fun _ => Pi.single j 1) -
    y j * fderiv ℝ F y (Pi.single j 1))

/-- The Mehler semigroup `P_s h(y) = E h(e^{-s} y + √((1 - e^{-2s})/M) Z)`. -/
def ouSemigroup (M s : ℝ) (h : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ :=
  ∫ z, h (Real.exp (-s) • y + z) ∂(Measure.pi fun _ : ι =>
    gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * s))) / M)))

omit [DecidableEq ι] in
/-- The product of `N(0, v)` laws, `v ≠ 0`, has the product of the one-dimensional densities
with respect to Lebesgue measure. -/
private lemma pi_gaussianReal_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : ι => gaussianReal 0 v) =
      volume.withDensity fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 v) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 v)) :=
    fun i => (integrable_gaussianPDFReal 0 v).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 v) x :=
    fun i x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 v y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply 0 hv, ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx, gaussianPDF]
  · simp [Set.indicator_of_notMem hx]

omit [DecidableEq ι] in
/-- For `s > 0` and `M > 0`, the Mehler semigroup is the integral of `h` against the Gaussian
kernel `Π_i ψ_v(x_i - e^{-s} y_i)` with `v = (1 - e^{-2s})/M`. -/
private lemma ouSemigroup_eq_kernel {M s : ℝ} (hM : 0 < M) (hs : 0 < s)
    (h : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    ouSemigroup M s h y = ∫ x, h x * ∏ i, gaussianPDFReal 0
      (Real.toNNReal ((1 - Real.exp (-(2 * s))) / M)) ((x - Real.exp (-s) • y) i) := by
  set v := Real.toNNReal ((1 - Real.exp (-(2 * s))) / M) with hvdef
  have hv : v ≠ 0 := by
    rw [hvdef, Ne, Real.toNNReal_eq_zero, not_le]
    refine div_pos ?_ hM
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  unfold ouSemigroup
  rw [← hvdef, pi_gaussianReal_eq_withDensity hv,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 v _),
    smul_eq_mul]
  rw [← integral_sub_right_eq_self _ (Real.exp (-s) • y)]
  simp only [add_sub_cancel, mul_comm]

omit [DecidableEq ι] in
/-- The product of point masses at `0` is the point mass at `0`. -/
private lemma pi_dirac_zero :
    Measure.pi (fun _ : ι => Measure.dirac (0 : ℝ)) = Measure.dirac 0 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · rw [Set.indicator_of_mem (show (0 : ι → ℝ) ∈ Set.univ.pi s from
      Set.mem_univ_pi.2 fun i => h i)]
    simp [Set.indicator_of_mem (h _)]
  · simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [Set.indicator_of_notMem (fun hm => hi (Set.mem_univ_pi.1 hm i)),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

omit [DecidableEq ι] in
/-- At `s = 0` the Mehler semigroup is the identity. -/
private lemma ouSemigroup_zero (M : ℝ) (f : (ι → ℝ) → ℝ) : ouSemigroup M 0 f = f := by
  funext y
  unfold ouSemigroup
  have h0 : Real.toNNReal ((1 - Real.exp (-(2 * 0))) / M) = 0 := by simp
  rw [h0, gaussianReal_zero_var, pi_dirac_zero, integral_dirac]
  simp

/-- One-dimensional symmetry of the Mehler kernel against `φ_M`:
`ψ_{M⁻¹}(y) ψ_v(x - a y) = ψ_{M⁻¹}(x) ψ_v(y - a x)` for `a = e^{-s}`, `v = (1 - a²)/M`. -/
private lemma kernel_symm_one {M s : ℝ} (hM : 0 < M) (hs : 0 < s) (x y : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal M⁻¹) y *
        gaussianPDFReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * s))) / M))
          (x - Real.exp (-s) * y) =
      gaussianPDFReal 0 (Real.toNNReal M⁻¹) x *
        gaussianPDFReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * s))) / M))
          (y - Real.exp (-s) * x) := by
  have hexp : Real.exp (-(2 * s)) = Real.exp (-s) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have ha : Real.exp (-s) ^ 2 < 1 := by
    rw [← hexp, Real.exp_lt_one_iff]; linarith
  have h1 : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) = M⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hM.le)
  have h2 : ((Real.toNNReal ((1 - Real.exp (-(2 * s))) / M) : ℝ≥0) : ℝ) =
      (1 - Real.exp (-s) ^ 2) / M := by
    rw [hexp]; exact Real.coe_toNNReal _ (div_nonneg (by linarith) hM.le)
  have hne : 1 - Real.exp (-s) ^ 2 ≠ 0 := by linarith
  simp only [gaussianPDFReal, h1, h2, sub_zero]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _), ← Real.exp_add, ← Real.exp_add,
    mul_comm (√(2 * Real.pi * M⁻¹))⁻¹]
  congr 2
  field_simp
  ring

omit [DecidableEq ι] in
/-- Symmetry of the Mehler kernel against `φ_M` on `ℝ^ι`. -/
private lemma kernel_symm {M s : ℝ} (hM : 0 < M) (hs : 0 < s) (x y : ι → ℝ) :
    gaussDens M y * ∏ i, gaussianPDFReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * s))) / M))
        ((x - Real.exp (-s) • y) i) =
      gaussDens M x * ∏ i, gaussianPDFReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * s))) / M))
        ((y - Real.exp (-s) • x) i) := by
  unfold gaussDens
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact kernel_symm_one hM hs (x i) (y i)

/-- Reversibility of the Ornstein–Uhlenbeck evolution with respect to `φ_M`: if `X` has
density `h φ_M`, then `e^{-s} X + √((1-e^{-2s})/M) Z` has density `(P_s h) φ_M`. -/
theorem ou_reversible (M s : ℝ) (hM : 0 < M) (hs : 0 ≤ s) (g h : (ι → ℝ) → ℝ)
    (hg : Measurable g) (hh : Measurable h) (Bg Bh : ℝ) (hgb : ∀ y, |g y| ≤ Bg)
    (hhb : ∀ y, |h y| ≤ Bh) :
    ∫ y, ouSemigroup M s g y * h y * gaussDens M y =
      ∫ y, g y * ouSemigroup M s h y * gaussDens M y := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [ouSemigroup_zero]
  set a := Real.exp (-s) with ha
  set v := Real.toNNReal ((1 - Real.exp (-(2 * s))) / M) with hvdef
  set Ψ : (ι → ℝ) → ℝ := fun z => ∏ i, gaussianPDFReal 0 v (z i) with hΨdef
  set K : (ι → ℝ) → (ι → ℝ) → ℝ := fun x y => gaussDens M y * Ψ (x - a • y) with hKdef
  have hrep : ∀ f k : (ι → ℝ) → ℝ, ∀ y,
      ouSemigroup M s f y * k y * gaussDens M y = ∫ x, f x * k y * K x y := by
    intro f k y
    rw [ouSemigroup_eq_kernel hM hs', ← integral_mul_const, ← integral_mul_const]
    congr 1
    funext x
    simp only [hKdef, hΨdef]
    ring
  have hK : ∀ x y, K x y = K y x := fun x y => kernel_symm hM hs' x y
  have hΨmeas : Measurable Ψ :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 v).comp (measurable_pi_apply i)
  have hφmeas : Measurable (gaussDens (ι := ι) M) :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 _).comp (measurable_pi_apply i)
  have hΨint : Integrable Ψ :=
    show Integrable _ (volume : Measure (ι → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 v
  have hφint : Integrable (gaussDens (ι := ι) M) :=
    show Integrable _ (volume : Measure (ι → ℝ)) from
      Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 _
  have hφnn : ∀ y, 0 ≤ gaussDens (ι := ι) M y :=
    fun y => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 _ _
  have hΨnn : ∀ z, 0 ≤ Ψ z := fun z => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 _ _
  have hKmeas : Measurable fun p : (ι → ℝ) × (ι → ℝ) => K p.2 p.1 :=
    (hφmeas.comp measurable_fst).mul
      (hΨmeas.comp (measurable_snd.sub (measurable_fst.const_smul a)))
  have hKint : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => K p.2 p.1) (volume.prod volume) := by
    rw [integrable_prod_iff hKmeas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · exact (hΨint.comp_sub_right (a • y)).const_mul (gaussDens M y)
    · have hfun : (fun y => ∫ x, ‖K x y‖) = fun y => gaussDens M y * ∫ x, Ψ x := by
        funext y
        simp_rw [hKdef, Real.norm_of_nonneg (mul_nonneg (hφnn _) (hΨnn _))]
        rw [integral_const_mul, integral_sub_right_eq_self]
      rw [hfun]
      exact hφint.mul_const _
  have hint : Integrable (Function.uncurry fun y x => h x * g y * K x y) (volume.prod volume) := by
    refine hKint.bdd_mul (c := Bh * Bg) (f := fun p => h p.2 * g p.1)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hhb _) (hgb _) (abs_nonneg _) ((abs_nonneg _).trans (hhb p.2))
  calc ∫ y, ouSemigroup M s g y * h y * gaussDens M y
      = ∫ y, ∫ x, g x * h y * K x y := by simp_rw [hrep]
    _ = ∫ x, ∫ y, h x * g y * K x y := by
        congr 1; funext x; congr 1; funext y; rw [hK]; ring
    _ = ∫ y, ∫ x, h x * g y * K x y := (integral_integral_swap hint).symm
    _ = ∫ y, g y * ouSemigroup M s h y * gaussDens M y := by
        congr 1; funext y; rw [mul_comm (g y), hrep]

/-- Sup-norm contraction of the Mehler semigroup. -/
theorem ou_contract (M s B : ℝ) (hM : 0 < M) (hs : 0 ≤ s) (h : (ι → ℝ) → ℝ)
    (hb : ∀ y, |h y| ≤ B) (y : ι → ℝ) : |ouSemigroup M s h y| ≤ B := by
  unfold ouSemigroup
  rw [← Real.norm_eq_abs]
  calc _ ≤ B * (Measure.pi fun _ : ι =>
          gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * s))) / M))).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _)
    _ = B := by simp

end OU

end Anderson2D.Sampling
