module

public import Anderson2D.SiteTest.Weights
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# The probe law and its entropy

The law of `N` independent labelled complex Gaussian draws at the restart, the probe (7.19), the
two-set data processing inequality for relative entropy, and the entropy bound (7.20) for the
tilted law.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Probe

variable {l : ℕ} [NeZero l]

/-- The discrete σ-algebra on the torus sites (labels of the probe draws). -/
local instance : MeasurableSpace (ZMod l) := ⊤

omit [NeZero l] in
/-- Singletons of the torus coordinates are measurable for the discrete σ-algebra. -/
private theorem entropy_singleton : MeasurableSingletonClass (ZMod l) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] entropy_singleton

/-- The complex Gaussian of density `π⁻¹e^{−|g|²}`. -/
def cGauss : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map fun p => (⟨p.1, p.2⟩ : ℂ)

/-- One draw: label `j` with probability `π_j`, then a complex Gaussian of mean `μ_j`. -/
def drawLaw (π : Site l → ℝ) (μ : Site l → ℂ) : Measure (Site l × ℂ) :=
  ∑ j, ENNReal.ofReal (π j) • (Measure.dirac j).prod (cGauss.map (· + μ j))

/-- The map `(a, b) ↦ a + bi` is measurable. -/
private theorem entropy_toComplex_measurable :
    Measurable fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
  have h : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = Complex.measurableEquivRealProd.symm := by
    funext p
    simp
  rw [h]
  exact Complex.measurableEquivRealProd.symm.measurable

/-- The complex Gaussian is a probability measure. -/
private theorem entropy_cGauss_prob : IsProbabilityMeasure cGauss := by
  unfold cGauss
  infer_instance

attribute [local instance] entropy_cGauss_prob

/-- The draw law as a sum of images of shifted complex Gaussians. -/
private theorem entropy_drawLaw_eq (π : Site l → ℝ) (z : Site l → ℂ) :
    drawLaw π z = ∑ j, ENNReal.ofReal (π j) • (cGauss.map (· + z j)).map (Prod.mk j) := by
  simp only [drawLaw, Measure.dirac_prod]

/-- The total mass of the draw law is `∑ ofReal π_j`. -/
private theorem entropy_drawLaw_univ (π : Site l → ℝ) (z : Site l → ℂ) :
    drawLaw π z Set.univ = ∑ j, ENNReal.ofReal (π j) := by
  rw [entropy_drawLaw_eq]
  simp

/-- The draw law is finite. -/
theorem drawLaw_finite (π : Site l → ℝ) (μ : Site l → ℂ) : IsFiniteMeasure (drawLaw π μ) :=
  ⟨by rw [entropy_drawLaw_univ]; exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top⟩

attribute [instance] drawLaw_finite

/-- The labels `π⁰_j = c'_j/c'(B)` of §7.2.2. -/
def pi0 (c : Site l → ℝ) (B : Finset (Site l)) (j : Site l) : ℝ :=
  if j ∈ B then c j / ∑ b ∈ B, c b else 0

/-- The law `ℙ₀` of `N` independent draws (§7.2.2). -/
def probeLaw0 (c : Site l → ℝ) (B : Finset (Site l)) (N : ℕ) : Measure (Fin N → Site l × ℂ) :=
  Measure.pi fun _ => drawLaw (pi0 c B) 0

/-- The law `ℙ₁` with label probabilities `π` and Gaussian means `μ`. -/
def probeLaw1 (π : Site l → ℝ) (μ : Site l → ℂ) (N : ℕ) : Measure (Fin N → Site l × ℂ) :=
  Measure.pi fun _ => drawLaw π μ

/-- The probe (7.19) `ξ = (N𝔪)^{−1/2} ∑_l (y'_{j_l})^{−1/2} g_l e_{j_l}`. -/
def probeXi (m : ℝ) (y : Site l → ℝ) {N : ℕ} (w : Fin N → Site l × ℂ) : Site l → ℂ :=
  fun x => ∑ i, if (w i).1 = x then ((1 / Real.sqrt (N * m * y x) : ℝ) : ℂ) * (w i).2 else 0

/-- `C₃ = 2 + 8^{b_*−1}/(2(b_* − 1))` of (7.20). -/
def C3 : ℝ := 2 + 8 ^ (bStar - 1) / (2 * (bStar - 1))

/-- `C₄ = 34C_B²C₃ + 2` of (7.24). -/
def C4 (CB : ℝ) : ℝ := 34 * CB ^ 2 * C3 + 2

section Divergence

open InformationTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Relative entropy is invariant under a measurable equivalence. -/
private theorem entropy_klDiv_map_equiv (e : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
        rw [e.map_symm_map, e.map_symm_map]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le _ _ e.symm.measurable

/-- Relative entropy of product probability measures is the sum of the two divergences. -/
private theorem entropy_klDiv_prod (A₁ A₀ : Measure X) (B₁ B₀ : Measure Y)
    [IsProbabilityMeasure A₁] [IsProbabilityMeasure A₀] [IsProbabilityMeasure B₁]
    [IsProbabilityMeasure B₀] :
    klDiv (A₁.prod B₁) (A₀.prod B₀) = klDiv A₁ A₀ + klDiv B₁ B₀ := by
  rw [← Measure.compProd_const, ← Measure.compProd_const (μ := A₀), klDiv_compProd_eq_add,
    Measure.compProd_const, Measure.compProd_const]
  congr 1
  rw [← entropy_klDiv_map_equiv MeasurableEquiv.prodComm]
  have h : ⇑(MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) = Prod.swap := rfl
  rw [h, Measure.prod_swap, Measure.prod_swap, ← Measure.compProd_const,
    ← Measure.compProd_const (μ := B₀), klDiv_compProd_left]

/-- Relative entropy of `N`-fold products of probability measures is `N` times the divergence. -/
private theorem entropy_klDiv_pi (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (N : ℕ) :
    klDiv (Measure.pi fun _ : Fin N => P) (Measure.pi fun _ : Fin N => Q) = N * klDiv P Q := by
  induction N with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]; simp
  | succ n ih =>
    rw [← entropy_klDiv_map_equiv (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0),
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0).map_eq,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Q) 0).map_eq,
      entropy_klDiv_prod, ih]
    push_cast
    ring

/-- Relative entropy of a probability measure with density `F` against the reference measure. -/
private theorem entropy_klDiv_density (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hμ : μ = ν.withDensity fun x => ENNReal.ofReal (F x))
    (hint : Integrable (fun x => Real.log (F x)) μ) :
    klDiv μ ν = ENNReal.ofReal (∫ x, Real.log (F x) ∂μ) := by
  have hac : μ ≪ ν := hμ ▸ withDensity_absolutelyContinuous _ _
  have hd := Measure.rnDeriv_withDensity ν hF.ennreal_ofReal
  rw [← hμ] at hd
  have hllr : llr μ ν =ᵐ[μ] fun x => Real.log (F x) := by
    filter_upwards [hac.ae_le hd] with x hx
    simp [llr, hx, ENNReal.toReal_ofReal (hF0 x)]
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).mpr hint), integral_congr_ae hllr]
  simp

/-- The image of a measure with density under a measurable map. -/
private theorem entropy_map_withDensity (μ : Measure X) {f : X → Y} (hf : Measurable f)
    {g : Y → ENNReal} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity fun x => g (f x)).map f := by
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hf hS, withDensity_apply _ (hf hS),
    setLIntegral_map hS hg hf]

/-- Density with respect to a finite sum of measures. -/
private theorem entropy_withDensity_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure X)
    (f : X → ENNReal) : (∑ i ∈ s, μ i).withDensity f = ∑ i ∈ s, (μ i).withDensity f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, withDensity_add_measure, ih]

end Divergence

/-- The real Gaussian of variance `1/2` and mean `m` has density `e^{2mx − m²}` against the
centred one. -/
private theorem entropy_gaussReal_shift (m : ℝ) :
    gaussianReal m (1 / 2) = (gaussianReal 0 (1 / 2)).withDensity
      fun x => ENNReal.ofReal (Real.exp (2 * m * x - m ^ 2)) := by
  have hv : (1 / 2 : NNReal) ≠ 0 := by norm_num
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  simp only [gaussianPDF_def, gaussianPDFReal_def, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 3
  push_cast
  ring

/-- The shifted complex Gaussian has density `e^{2⟨w, g⟩ − |w|²}` against the centred one. -/
private theorem entropy_cGauss_shift (w : ℂ) :
    cGauss.map (· + w) = cGauss.withDensity fun g => ENNReal.ofReal
      (Real.exp (2 * (w.re * g.re + w.im * g.im) - (w.re ^ 2 + w.im ^ 2))) := by
  have he := entropy_toComplex_measurable
  unfold cGauss
  rw [Measure.map_map (measurable_add_const w) he]
  have h : (· + w) ∘ (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) =
      (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) ∘ Prod.map (· + w.re) (· + w.im) := by
    funext p
    apply Complex.ext <;> simp
  rw [h, ← Measure.map_map he (by fun_prop),
    ← Measure.map_prod_map _ _ (measurable_add_const _) (measurable_add_const _),
    gaussianReal_map_add_const, gaussianReal_map_add_const, zero_add, zero_add,
    entropy_gaussReal_shift w.re, entropy_gaussReal_shift w.im,
    prod_withDensity (by fun_prop) (by fun_prop),
    entropy_map_withDensity _ he (by fun_prop)]
  congr 2
  funext p
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
  congr 2
  ring

/-- The real part has mean zero under the complex Gaussian. -/
private theorem entropy_cGauss_re : Integrable (fun g : ℂ => g.re) cGauss ∧
    ∫ g, g.re ∂cGauss = 0 := by
  have he := entropy_toComplex_measurable
  have hN : Integrable (fun x : ℝ => x) (gaussianReal 0 (1 / 2)) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1 / 2) 1).integrable (by norm_num)
  unfold cGauss
  constructor
  · rw [integrable_map_measure (by fun_prop) he.aemeasurable]
    exact hN.comp_fst _
  · rw [integral_map he.aemeasurable (by fun_prop)]
    simp [integral_fun_fst (fun x : ℝ => x), integral_id_gaussianReal]

/-- The imaginary part has mean zero under the complex Gaussian. -/
private theorem entropy_cGauss_im : Integrable (fun g : ℂ => g.im) cGauss ∧
    ∫ g, g.im ∂cGauss = 0 := by
  have he := entropy_toComplex_measurable
  have hN : Integrable (fun x : ℝ => x) (gaussianReal 0 (1 / 2)) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1 / 2) 1).integrable (by norm_num)
  unfold cGauss
  constructor
  · rw [integrable_map_measure (by fun_prop) he.aemeasurable]
    exact hN.comp_snd _
  · rw [integral_map he.aemeasurable (by fun_prop)]
    simp [integral_fun_snd (fun x : ℝ => x), integral_id_gaussianReal]

/-- An affine function of `g` is integrable under the complex Gaussian, with mean its constant. -/
private theorem entropy_cGauss_affine (a b c : ℝ) :
    Integrable (fun g : ℂ => a + (b * g.re + c * g.im)) cGauss ∧
      ∫ g, (a + (b * g.re + c * g.im)) ∂cGauss = a := by
  have hre := entropy_cGauss_re
  have him := entropy_cGauss_im
  have h1 : Integrable (fun g : ℂ => b * g.re + c * g.im) cGauss :=
    (hre.1.const_mul b).add (him.1.const_mul c)
  refine ⟨(integrable_const a).add h1, ?_⟩
  rw [integral_add (integrable_const a) h1, integral_add (hre.1.const_mul b) (him.1.const_mul c),
    integral_const_mul, integral_const_mul, hre.2, him.2]
  simp

/-- The draw law with nonnegative labels of sum one is a probability measure. -/
private theorem entropy_drawLaw_prob (p : Site l → ℝ) (z : Site l → ℂ) (hp : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j, p j = 1) : IsProbabilityMeasure (drawLaw p z) :=
  ⟨by rw [entropy_drawLaw_univ, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j), hp1,
    ENNReal.ofReal_one]⟩

/-- Relative entropy of one draw (labels `p`, means `z`) against the draw with labels `q` and mean
zero: `∑_j p_j (log(p_j/q_j) + |z_j|²)`. -/
private theorem entropy_klDiv_draw (p q : Site l → ℝ) (z : Site l → ℂ) (hp : ∀ j, 0 ≤ p j)
    (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1)
    (hpq : ∀ j, q j = 0 → p j = 0) :
    InformationTheory.klDiv (drawLaw p z) (drawLaw q 0) =
      ENNReal.ofReal (∑ j, p j * (Real.log (p j / q j) + ((z j).re ^ 2 + (z j).im ^ 2))) := by
  have := entropy_drawLaw_prob p z hp hp1
  have := entropy_drawLaw_prob q 0 hq hq1
  set F : Site l × ℂ → ℝ := fun v => p v.1 / q v.1 *
    Real.exp (2 * ((z v.1).re * v.2.re + (z v.1).im * v.2.im) - ((z v.1).re ^ 2 + (z v.1).im ^ 2))
    with hFdef
  have hpm : Measurable p := measurable_of_countable p
  have hqm : Measurable q := measurable_of_countable q
  have hzr : Measurable fun j => (z j).re := measurable_of_countable _
  have hzi : Measurable fun j => (z j).im := measurable_of_countable _
  have hFm : Measurable F := by
    simp only [hFdef]
    fun_prop
  have hF0 : ∀ v, 0 ≤ F v := fun v =>
    mul_nonneg (div_nonneg (hp _) (hq _)) (Real.exp_pos _).le
  have hlog : ∀ j, p j ≠ 0 → ∀ g : ℂ, Real.log (F (j, g + z j)) =
      (Real.log (p j / q j) + ((z j).re ^ 2 + (z j).im ^ 2)) +
        ((2 * (z j).re) * g.re + (2 * (z j).im) * g.im) := by
    intro j hj g
    have hqj : q j ≠ 0 := fun h => hj (hpq j h)
    simp only [hFdef]
    rw [Real.log_mul (div_ne_zero hj hqj) (Real.exp_pos _).ne', Real.log_exp, Complex.add_re,
      Complex.add_im]
    ring
  have hint : Integrable (fun v => Real.log (F v)) (drawLaw p z) := by
    rw [entropy_drawLaw_eq, integrable_finsetSum_measure]
    intro j _
    by_cases hj : p j = 0
    · simp [hj]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [Measure.map_map measurable_prodMk_left (measurable_add_const _),
      integrable_map_measure hFm.log.aestronglyMeasurable (by fun_prop)]
    have h := (entropy_cGauss_affine (Real.log (p j / q j) + ((z j).re ^ 2 + (z j).im ^ 2))
      (2 * (z j).re) (2 * (z j).im)).1
    refine h.congr (ae_of_all _ fun g => ?_)
    simp only [Function.comp_apply]
    rw [hlog j hj g]
  have hμeq : drawLaw p z = (drawLaw q 0).withDensity fun v => ENNReal.ofReal (F v) := by
    rw [entropy_drawLaw_eq, entropy_drawLaw_eq, entropy_withDensity_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [withDensity_smul_measure, entropy_map_withDensity _ measurable_prodMk_left
      hFm.ennreal_ofReal]
    have h0 : cGauss.map (· + (0 : Site l → ℂ) j) = cGauss := by simp
    have hdens : (fun g => ENNReal.ofReal (F (j, g))) = ENNReal.ofReal (p j / q j) • fun g =>
        ENNReal.ofReal (Real.exp (2 * ((z j).re * g.re + (z j).im * g.im) -
          ((z j).re ^ 2 + (z j).im ^ 2))) := by
      funext g
      simp only [hFdef, Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_mul (div_nonneg (hp j) (hq j))]
    rw [h0, hdens, withDensity_smul _ (by fun_prop), ← entropy_cGauss_shift,
      Measure.map_smul _ measurable_prodMk_left.aemeasurable,
      smul_smul, ← ENNReal.ofReal_mul (hq j)]
    congr 2
    by_cases h : q j = 0
    · simp [h, hpq j h]
    · field_simp
  rw [entropy_klDiv_density _ _ F hFm hF0 hμeq hint]
  congr 1
  rw [entropy_drawLaw_eq, integral_finsetSum_measure]
  swap
  · rw [entropy_drawLaw_eq, integrable_finsetSum_measure] at hint
    exact hint
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp j), smul_eq_mul]
  by_cases hj : p j = 0
  · simp [hj]
  congr 1
  rw [Measure.map_map measurable_prodMk_left (measurable_add_const _),
    integral_map (by fun_prop) hFm.log.aestronglyMeasurable]
  have h := (entropy_cGauss_affine (Real.log (p j / q j) + ((z j).re ^ 2 + (z j).im ^ 2))
    (2 * (z j).re) (2 * (z j).im)).2
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [Function.comp_apply]
  rw [hlog j hj g]

/-- `log(1 + t) ≤ t^β/β` for `t ≥ 0` and `0 < β ≤ 1`. -/
private theorem entropy_log_one_add_le {t β : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    Real.log (1 + t) ≤ t ^ β / β := by
  have h1 : (1 + t) ^ β ≤ 1 + t ^ β := by
    simpa using Real.rpow_add_le_add_rpow zero_le_one ht hβ.le hβ1
  have h2 : Real.log ((1 + t) ^ β) ≤ t ^ β := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    linarith
  rw [Real.log_rpow (by linarith)] at h2
  rw [le_div_iff₀ hβ]
  linarith

/-- Two-set data processing for relative entropy: `μ(H)log(1/ν(H)) ≤ KL(μ‖ν) + 2/e` for
probability measures with `KL(μ‖ν) < ∞` (the grouping step before (7.24)). -/
theorem entropy_twoSet {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hKL : InformationTheory.klDiv μ ν ≠ ⊤)
    (H : Set α) (hH : MeasurableSet H) :
    μ.real H * Real.log (1 / ν.real H) ≤ (InformationTheory.klDiv μ ν).toReal + 2 / Real.exp 1 := by
  have hlog2 : Real.log 2 < 2 / Real.exp 1 := by
    have h1 := Real.log_two_lt_d9
    have h2 := Real.exp_one_lt_d9
    rw [lt_div_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_pos 1]
  have hK0 : 0 ≤ (InformationTheory.klDiv μ ν).toReal := ENNReal.toReal_nonneg
  have he0 : 0 ≤ 2 / Real.exp 1 := by positivity
  set q := ν.real H with hqdef
  have hq1 : q ≤ 1 := measureReal_le_one
  have hqnn : 0 ≤ q := measureReal_nonneg
  rcases hqnn.eq_or_lt with hq0 | hq0
  · rw [← hq0]
    simp only [div_zero, Real.log_zero, mul_zero]
    positivity
  obtain ⟨hac, hint⟩ := InformationTheory.klDiv_ne_top_iff.mp hKL
  set L := Real.log (1 / q) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
  set f : α → ℝ := H.indicator fun _ => L with hfdef
  have hfm : Measurable f := measurable_const.indicator hH
  have hfμ : Integrable f μ := (integrable_const L).indicator hH
  have hexpf : ∀ x, Real.exp (f x) = 1 + H.indicator (fun _ => Real.exp L - 1) x := by
    intro x
    by_cases hx : x ∈ H <;> simp [hfdef, hx]
  have hexp : Integrable (fun x => Real.exp (f x)) ν := by
    simp_rw [hexpf]
    exact (integrable_const 1).add ((integrable_const _).indicator hH)
  have := isProbabilityMeasure_tilted hexp
  have hac' : μ ≪ ν.tilted f := hac.trans (absolutelyContinuous_tilted hexp)
  have hint' := integrable_llr_tilted_right hac hfμ hint hexp
  have hnn := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac' hint'
  rw [integral_llr_tilted_right hac hfμ hexp hint] at hnn
  have hKL' := InformationTheory.toReal_klDiv hac hint
  have hfint : ∫ x, f x ∂μ = μ.real H * L := by
    rw [hfdef, integral_indicator_const _ hH, smul_eq_mul]
  have hexpint : ∫ x, Real.exp (f x) ∂ν = 2 - q := by
    simp_rw [hexpf]
    rw [integral_add (integrable_const 1) ((integrable_const _).indicator hH),
      integral_indicator_const _ hH, integral_const, smul_eq_mul, smul_eq_mul, hLdef,
      Real.exp_log (by positivity), ← hqdef]
    simp only [probReal_univ]
    field_simp
    ring_nf
  have hlog : Real.log (2 - q) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  simp only [probReal_univ] at hnn hKL'
  rw [hfint, hexpint] at hnn
  rw [hKL']
  linarith

/-- (7.20): for a witness `x` supported on `B` with `Λ_s(x) = 1`, masses `c` at `s`
and `c'` at the restart `a` with `c'_j = e^{s−a}r_j^{−4}c_j`, `r_j² = y_j/y'_j ∈ [1/2, 2]`,
`c(B) ≤ C_B`, `N = ⌈16C_B²𝔪θ²⌉`, the tilted law `ℙ₁` has `|μ_j| ≤ 1` and
`KL(ℙ₁‖ℙ₀) ≤ C₃N`. -/
theorem probe_entropy (CB m θ A s a : ℝ) (hCB : 1 ≤ CB) (hm : 0 < m) (hθ : 0 < θ) (hA : 1 ≤ A)
    (has : a ≤ s) (c c' y y' : Site l → ℝ) (B : Finset (Site l)) (x : Site l → ℂ)
    (hc : ∀ j, 0 < c j) (hy : ∀ j, 0 < y j) (hy' : ∀ j, 0 < y' j)
    (hcc' : ∀ j, c' j = Real.exp (s - a) * (y' j / y j) ^ 2 * c j)
    (hr : ∀ j, 1 / 2 ≤ y j / y' j ∧ y j / y' j ≤ 2) (hB : B.Nonempty)
    (hcBs : ∑ b ∈ B, c b ≤ CB) (hsupp : ∀ j ∉ B, x j = 0)
    (hΛ : wNorm bStar c x + A ^ (-dExp) * wNorm (4 / 3) c x = 1) :
    let N : ℕ := ⌈16 * CB ^ 2 * m * θ ^ 2⌉₊
    let Z : ℝ := ∑ j, c j * (‖x j‖ / Real.sqrt (c j))
    let π : Site l → ℝ := fun j =>
      c j * (‖x j‖ / Real.sqrt (c j)) / (2 * CB) + (1 - Z / (2 * CB)) * pi0 c' B j
    let μ : Site l → ℂ := fun j => if π j = 0 then 0 else
      ((Real.sqrt (m / N) * θ * Real.sqrt (c j) / (Real.sqrt (y j / y' j) * π j) : ℝ) : ℂ) * x j
    (∀ j, ‖μ j‖ ≤ 1) ∧
      InformationTheory.klDiv (probeLaw1 π μ N) (probeLaw0 c' B N) ≤ ENNReal.ofReal (C3 * N) := by
  intro N Z π μ
  -- exponents and constants
  set β : ℝ := bStar - 1 with hβdef
  have hbStar : bStar = 80 / 61 := by norm_num [bStar, dExp]
  have hβ0 : 0 < β := by rw [hβdef, hbStar]; norm_num
  have hβ1 : β ≤ 1 := by rw [hβdef, hbStar]; norm_num
  have hb0 : 0 < bStar := by rw [hbStar]; norm_num
  have hb1 : 1 ≤ bStar := by rw [hbStar]; norm_num
  have hCB0 : 0 < CB := by linarith
  -- the normalized amplitudes `u_j = |x_j|/√c_j`
  set u : Site l → ℝ := fun j => ‖x j‖ / Real.sqrt (c j) with hudef
  have hu0 : ∀ j, 0 ≤ u j := fun j => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have huB : ∀ j ∉ B, u j = 0 := by intro j hj; simp [hudef, hsupp j hj]
  have hv0 : ∀ j, 0 ≤ c j * u j := fun j => mul_nonneg (hc j).le (hu0 j)
  have hterm : ∀ j, c j ^ (1 - bStar / 2) * ‖x j‖ ^ bStar = c j * u j ^ bStar := by
    intro j
    have hcj := hc j
    rw [hudef, Real.div_rpow (norm_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hcj.le, Real.rpow_sub hcj, Real.rpow_one]
    have : (0 : ℝ) < c j ^ (1 / 2 * bStar) := Real.rpow_pos_of_pos hcj _
    field_simp
  -- `∑ c_j u_j^{b_*} ≤ 1` from `Λ_s(x) = 1`
  have hS : ∑ j, c j * u j ^ bStar ≤ 1 := by
    have hW : wNorm bStar c x ≤ 1 := by
      have h1 : 0 ≤ A ^ (-dExp) * wNorm (4 / 3) c x :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Finset.sum_nonneg
          fun j _ => mul_nonneg (Real.rpow_nonneg (hc j).le _)
            (Real.rpow_nonneg (norm_nonneg _) _)) _)
      linarith
    unfold wNorm at hW
    simp_rw [hterm] at hW
    have hW0 : 0 ≤ ∑ j, c j * u j ^ bStar :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (Real.rpow_nonneg (hu0 j) _)
    by_contra h
    push Not at h
    have := Real.one_lt_rpow h (by positivity : 0 < 1 / bStar)
    linarith
  -- `Z ≤ C_B + 1 ≤ 2C_B`
  have hZdef : Z = ∑ j, c j * u j := rfl
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun j _ => hv0 j
  have hZle : Z ≤ CB + 1 := by
    have hZB : Z = ∑ j ∈ B, c j * u j :=
      hZdef.trans (Finset.sum_subset (Finset.subset_univ B)
        fun j _ hj => by simp [huB j hj]).symm
    have hpt : ∀ j, c j * u j ≤ c j + c j * u j ^ bStar := by
      intro j
      have : u j ≤ 1 + u j ^ bStar := by
        rcases le_or_gt (u j) 1 with h | h
        · linarith [Real.rpow_nonneg (hu0 j) bStar]
        · have := Real.rpow_le_rpow_of_exponent_le h.le hb1
          rw [Real.rpow_one] at this
          linarith
      nlinarith [hc j]
    have hsub : ∑ j ∈ B, c j * u j ^ bStar ≤ ∑ j, c j * u j ^ bStar :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        fun j _ _ => mul_nonneg (hc j).le (Real.rpow_nonneg (hu0 j) _)
    rw [hZB]
    calc ∑ j ∈ B, c j * u j ≤ ∑ j ∈ B, (c j + c j * u j ^ bStar) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ j ∈ B, c j) + ∑ j ∈ B, c j * u j ^ bStar := Finset.sum_add_distrib
      _ ≤ CB + 1 := by linarith
  set t : ℝ := Z / (2 * CB) with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one (by positivity)]; linarith
  -- the reference labels `π⁰`
  set P0 : Site l → ℝ := pi0 c' B with hP0def
  have hc' : ∀ j, 0 < c' j := fun j => by
    rw [hcc' j]
    have := hy j; have := hy' j; have := hc j
    positivity
  have hc'B : 0 < ∑ b ∈ B, c' b := Finset.sum_pos (fun j _ => hc' j) hB
  have hP0in : ∀ j ∈ B, P0 j = c' j / ∑ b ∈ B, c' b := fun j hj => by simp [hP0def, pi0, hj]
  have hP0out : ∀ j ∉ B, P0 j = 0 := fun j hj => by simp [hP0def, pi0, hj]
  have hP0nn : ∀ j, 0 ≤ P0 j := fun j => by
    by_cases hj : j ∈ B
    · rw [hP0in j hj]; exact div_nonneg (hc' j).le hc'B.le
    · rw [hP0out j hj]
  have hP0pos : ∀ j ∈ B, 0 < P0 j := fun j hj => by rw [hP0in j hj]; exact div_pos (hc' j) hc'B
  have hP0sum : ∑ j, P0 j = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ B) fun j _ hj => hP0out j hj,
      Finset.sum_congr rfl hP0in, ← Finset.sum_div, div_self hc'B.ne']
  have hP0lb : ∀ j ∈ B, c j / (16 * CB) ≤ P0 j := by
    intro j hj
    rw [hP0in j hj, div_le_div_iff₀ (by positivity) hc'B]
    have hE := Real.exp_pos (s - a)
    have hratio : ∀ k, 1 / 2 ≤ y' k / y k ∧ y' k / y k ≤ 2 := by
      intro k
      obtain ⟨h1, h2⟩ := hr k
      have hk := hy k
      have hk' := hy' k
      have e : y' k / y k = 1 / (y k / y' k) := by field_simp
      rw [e]
      constructor
      · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    have hup : ∑ b ∈ B, c' b ≤ 4 * Real.exp (s - a) * CB := by
      calc ∑ b ∈ B, c' b ≤ ∑ b ∈ B, 4 * Real.exp (s - a) * c b := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hcc' k]
            have h2 := (hratio k).2
            have h0 : 0 ≤ y' k / y k := by linarith [(hratio k).1]
            have : (y' k / y k) ^ 2 ≤ 4 := by nlinarith
            rw [show 4 * Real.exp (s - a) * c k = Real.exp (s - a) * 4 * c k by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hE.le) (hc k).le
        _ = 4 * Real.exp (s - a) * ∑ b ∈ B, c b := by rw [Finset.mul_sum]
        _ ≤ 4 * Real.exp (s - a) * CB := by gcongr
    have hlow : Real.exp (s - a) * c j / 4 ≤ c' j := by
      rw [hcc' j]
      have h1 := (hratio j).1
      have : 1 / 4 ≤ (y' j / y j) ^ 2 := by nlinarith
      rw [show Real.exp (s - a) * c j / 4 = Real.exp (s - a) * (1 / 4) * c j by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hE.le) (hc j).le
    have := hc j
    nlinarith
  -- the tilted labels `π`
  have hπdef : ∀ j, π j = c j * u j / (2 * CB) + (1 - t) * P0 j := fun j => rfl
  have hπlb : ∀ j, c j * u j / (2 * CB) ≤ π j := fun j => by
    rw [hπdef]; nlinarith [hP0nn j]
  have hπnn : ∀ j, 0 ≤ π j := fun j => le_trans (by positivity [hv0 j]) (hπlb j)
  have hπsum : ∑ j, π j = 1 := by
    simp only [hπdef, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hP0sum,
      ← hZdef, ← htdef]
    ring
  have hπP0 : ∀ j, P0 j = 0 → π j = 0 := by
    intro j hj
    have hjB : j ∉ B := fun h => (hP0pos j h).ne' hj
    rw [hπdef, hj, huB j hjB]
    simp
  -- the size `N`
  have hNge : 16 * CB ^ 2 * m * θ ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hNge
  have hM0 : 0 ≤ m * θ ^ 2 / N := by positivity
  have hM : m * θ ^ 2 / N ≤ 1 / (16 * CB ^ 2) := by
    rw [div_le_div_iff₀ hNpos (by positivity)]
    linarith
  -- the means `μ_j`
  have hμsq : ∀ j, π j ≠ 0 →
      ‖μ j‖ ^ 2 = m * θ ^ 2 / N * (c j * u j / π j) ^ 2 / (y j / y' j) := by
    intro j hj
    have hr0 : 0 < y j / y' j := div_pos (hy j) (hy' j)
    have hcj := hc j
    simp only [μ, hj, ite_false]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, mul_pow,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hcj.le,
      Real.sq_sqrt hr0.le]
    have hcu : (c j * u j) ^ 2 = c j * ‖x j‖ ^ 2 := by
      simp only [hudef]
      rw [mul_pow, div_pow, Real.sq_sqrt hcj.le]
      field_simp
    rw [div_pow, hcu]
    field_simp
  have hμnorm : ∀ j, ‖μ j‖ ^ 2 ≤ 1 / 2 := by
    intro j
    by_cases hj : π j = 0
    · simp [μ, hj]
    have hπpos : 0 < π j := lt_of_le_of_ne (hπnn j) (Ne.symm hj)
    have hq : c j * u j / π j ≤ 2 * CB := by
      rw [div_le_iff₀ hπpos]
      have := hπlb j
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hq0 : 0 ≤ c j * u j / π j := div_nonneg (hv0 j) hπpos.le
    have hr := (hr j).1
    rw [hμsq j hj, div_le_iff₀ (by linarith)]
    have h1 : (c j * u j / π j) ^ 2 ≤ (2 * CB) ^ 2 := by gcongr
    calc m * θ ^ 2 / N * (c j * u j / π j) ^ 2 ≤ 1 / (16 * CB ^ 2) * (2 * CB) ^ 2 :=
          mul_le_mul hM h1 (by positivity) (by positivity)
      _ = 1 / 2 * (1 / 2) := by field_simp; ring
      _ ≤ 1 / 2 * (y j / y' j) := by gcongr
  have hgauss : ∀ j, π j * ‖μ j‖ ^ 2 ≤ c j * u j / (4 * CB) := by
    intro j
    by_cases hj : π j = 0
    · rw [hj, zero_mul]; exact div_nonneg (hv0 j) (by positivity)
    have hπpos : 0 < π j := lt_of_le_of_ne (hπnn j) (Ne.symm hj)
    have hq : c j * u j / π j ≤ 2 * CB := by
      rw [div_le_iff₀ hπpos]
      have := hπlb j
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hr := (hr j).1
    have hr0 : 0 < y j / y' j := by linarith
    have e : π j * ‖μ j‖ ^ 2 =
        m * θ ^ 2 / N * (c j * u j * (c j * u j / π j)) * (1 / (y j / y' j)) := by
      rw [hμsq j hj]
      field_simp
    have hinv : 1 / (y j / y' j) ≤ 2 := by
      rw [div_le_iff₀ hr0]; linarith
    rw [e]
    calc m * θ ^ 2 / N * (c j * u j * (c j * u j / π j)) * (1 / (y j / y' j))
        ≤ 1 / (16 * CB ^ 2) * (c j * u j * (2 * CB)) * 2 := by
          have h1 : c j * u j * (c j * u j / π j) ≤ c j * u j * (2 * CB) :=
            mul_le_mul_of_nonneg_left hq (hv0 j)
          have h2 : 0 ≤ c j * u j * (c j * u j / π j) :=
            mul_nonneg (hv0 j) (div_nonneg (hv0 j) hπpos.le)
          have h3 := mul_le_mul hM h1 h2 (by positivity)
          exact mul_le_mul h3 hinv (by positivity)
            (mul_nonneg (by positivity) (mul_nonneg (hv0 j) (by positivity)))
      _ = c j * u j / (4 * CB) := by field_simp; ring
  -- the label part
  have hlabel : ∀ j, π j * Real.log (π j / P0 j) ≤
      c j * u j / (2 * CB) * ((8 * u j) ^ β / β) + (1 - t) * (π j - P0 j) := by
    intro j
    have hv := hv0 j
    have hA0 : 0 ≤ (1 - t) * P0 j := mul_nonneg (by linarith) (hP0nn j)
    have hrhs0 : 0 ≤ c j * u j / (2 * CB) * ((8 * u j) ^ β / β) :=
      mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (by linarith [hu0 j]) _) hβ0.le)
    by_cases hjB : j ∉ B
    · rw [hπP0 j (hP0out j hjB), hP0out j hjB]
      simp only [zero_mul, sub_self, mul_zero, add_zero]
      exact hrhs0
    push Not at hjB
    have hP0j := hP0pos j hjB
    by_cases hj : π j = 0
    · have h1 : c j * u j / (2 * CB) = 0 := by
        have := hπlb j; have : 0 ≤ c j * u j / (2 * CB) := by positivity
        linarith
      have h2 : (1 - t) * P0 j = 0 := by
        have := hπdef j; linarith
      rw [hj, h1]
      nlinarith
    have hπpos : 0 < π j := lt_of_le_of_ne (hπnn j) (Ne.symm hj)
    have hρ : 0 < π j / P0 j := div_pos hπpos hP0j
    have hρle : π j / P0 j ≤ 1 + 8 * u j := by
      rw [div_le_iff₀ hP0j, hπdef]
      have hlb := hP0lb j hjB
      have hcj := hc j
      have : c j * u j / (2 * CB) ≤ 8 * u j * P0 j := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hlb
        nlinarith [hu0 j]
      nlinarith
    have hlog1 : Real.log (π j / P0 j) ≤ (8 * u j) ^ β / β :=
      (Real.log_le_log hρ hρle).trans (entropy_log_one_add_le (by linarith [hu0 j]) hβ0 hβ1)
    have hlog2 : Real.log (π j / P0 j) ≤ π j / P0 j - 1 := Real.log_le_sub_one_of_pos hρ
    have e : π j * Real.log (π j / P0 j) = c j * u j / (2 * CB) * Real.log (π j / P0 j) +
        (1 - t) * P0 j * Real.log (π j / P0 j) := by rw [hπdef]; ring
    have e2 : (1 - t) * P0 j * (π j / P0 j - 1) = (1 - t) * (π j - P0 j) := by
      field_simp
    rw [e, ← e2]
    have := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ c j * u j / (2 * CB))
    have := mul_le_mul_of_nonneg_left hlog2 hA0
    linarith
  -- summing the label part
  have hlabelSum : ∑ j, π j * Real.log (π j / P0 j) ≤ 8 ^ β / (2 * β) := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlabel j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hπsum, hP0sum,
      sub_self, mul_zero, add_zero] at hsum
    have e : ∀ j, c j * u j / (2 * CB) * ((8 * u j) ^ β / β) =
        8 ^ β / (2 * CB * β) * (c j * u j ^ bStar) := by
      intro j
      rw [Real.mul_rpow (by norm_num) (hu0 j)]
      have : u j ^ bStar = u j * u j ^ β := by
        rw [show bStar = 1 + β by rw [hβdef]; ring]
        exact Real.rpow_one_add' (hu0 j) (by linarith)
      rw [this]
      field_simp
    simp_rw [e, ← Finset.mul_sum] at hsum
    refine hsum.trans ?_
    calc 8 ^ β / (2 * CB * β) * ∑ j, c j * u j ^ bStar ≤ 8 ^ β / (2 * CB * β) * 1 := by
          gcongr
      _ ≤ 8 ^ β / (2 * β) := by
          rw [mul_one]
          gcongr
          nlinarith
  -- summing the Gaussian part
  have hgaussSum : ∑ j, π j * ‖μ j‖ ^ 2 ≤ 1 / 2 := by
    refine (Finset.sum_le_sum fun j _ => hgauss j).trans ?_
    rw [← Finset.sum_div, ← hZdef, div_le_iff₀ (by positivity)]
    linarith
  -- the divergence of one draw and of `N` draws
  have hπ1 := entropy_drawLaw_prob π μ hπnn hπsum
  have hπ0 := entropy_drawLaw_prob P0 0 hP0nn hP0sum
  have hK : ∑ j, π j * (Real.log (π j / P0 j) + ((μ j).re ^ 2 + (μ j).im ^ 2)) ≤ C3 := by
    have e : ∀ j, π j * (Real.log (π j / P0 j) + ((μ j).re ^ 2 + (μ j).im ^ 2)) =
        π j * Real.log (π j / P0 j) + π j * ‖μ j‖ ^ 2 := by
      intro j
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib]
    have : C3 = 2 + 8 ^ β / (2 * β) := rfl
    linarith
  refine ⟨fun j => ?_, ?_⟩
  · exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      ((hμnorm j).trans (by norm_num))
  · unfold probeLaw1 probeLaw0
    rw [entropy_klDiv_pi, ← hP0def, entropy_klDiv_draw π P0 μ hπnn hP0nn hπsum hP0sum hπP0]
    rw [mul_comm C3, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr

end Anderson2D.Probe
