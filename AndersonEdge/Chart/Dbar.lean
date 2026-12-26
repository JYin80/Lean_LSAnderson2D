module

public import AndersonEdge.Chart.Powers
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Harmonic approximation in a weight, §27.3

The Cauchy–Riemann equation on a disk with the weight `ω²`, and the two steps of the approximation
(27.5) [eq:P14]: a corrector on a disk, and the Fourier series of a harmonic function on circles.
-/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped ContDiff

noncomputable section

namespace AndersonEdge.Chart

/-- `∂̄ = (∂₁ + i ∂₂) / 2`, §27.3 [sub:modes-3]. -/
def dbar (v : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ v z 1 + Complex.I * fderiv ℝ v z Complex.I) / 2

/-- `∂ = (∂₁ - i ∂₂) / 2`, §27.3 [sub:modes-3]. -/
def dhol (v : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ v z 1 - Complex.I * fderiv ℝ v z Complex.I) / 2

/-- The squared weighted first norm on the annulus `r ≤ |b| ≤ r'`. -/
def annH1 (r r' : ℝ) (F : ℂ → ℂ) : ENNReal :=
  ∫⁻ z in {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'}, ENNReal.ofReal (planeW z ^ 2 * (‖F z‖ ^ 2 + gradSq F z))

/-- `√(1 + |z|²)`, the exponent of the weight. -/
def dbar_jap (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

private lemma dbar_jap_pos (z : ℂ) : 0 < dbar_jap z := Real.sqrt_pos.2 (by positivity)

private lemma dbar_jap_sq (z : ℂ) : dbar_jap z ^ 2 = 1 + z.re ^ 2 + z.im ^ 2 := by
  rw [dbar_jap, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]; ring

private lemma dbar_jap_smooth : ContDiff ℝ ∞ dbar_jap :=
  ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) fun z => by positivity

private lemma dbar_jap_hasFDerivAt (z : ℂ) : HasFDerivAt dbar_jap
    ((z.re / dbar_jap z) • Complex.reCLM + (z.im / dbar_jap z) • Complex.imCLM) z := by
  have h1 : dbar_jap = fun w : ℂ => Real.sqrt (1 + w.re ^ 2 + w.im ^ 2) := by
    funext w; rw [← dbar_jap_sq, Real.sqrt_sq (dbar_jap_pos w).le]
  have h2 : HasFDerivAt (fun w : ℂ => 1 + w.re ^ 2 + w.im ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have a := (Complex.reCLM.hasFDerivAt (x := z)).pow 2
    have b := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
    refine ((a.const_add 1).add b).congr_fderiv ?_
    ext
    simp
  have h3 := h2.sqrt (by positivity)
  rw [← h1, show Real.sqrt (1 + z.re ^ 2 + z.im ^ 2) = dbar_jap z from (congrFun h1 z).symm] at h3
  refine h3.congr_fderiv ?_
  have := (dbar_jap_pos z).ne'
  ext
  simp
  field_simp

private lemma dbar_planeW_eq (z : ℂ) : planeW z = Real.exp (-dbar_jap z) := rfl

private lemma dbar_pW_pos (z : ℂ) : 0 < planeW z := Real.exp_pos _

private lemma dbar_pW_smooth : ContDiff ℝ ∞ planeW := Real.contDiff_exp.comp dbar_jap_smooth.neg

private lemma dbar_pW_cont : Continuous planeW := dbar_pW_smooth.continuous

/-- The integral of a derivative of a compactly supported function is zero. -/
private lemma dbar_int_fderiv_zero {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (e : ℂ) :
    ∫ z, fderiv ℝ f z e = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ : ℂ => (1 : ℝ)) (g := f) (v := e) (by simp)
    (by simpa using ((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ e))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hs)
    (fun z _ => differentiableAt_const _) (fun z _ => hf.differentiable one_ne_zero z)
  simpa using h

private lemma dbar_re_fderiv {v : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ v z) (e : ℂ) :
    fderiv ℝ (fun w => (v w).re) z e = (fderiv ℝ v z e).re := by
  have := (Complex.reCLM.hasFDerivAt (x := v z)).comp z h.hasFDerivAt
  exact congrArg (fun L => L e) this.fderiv

private lemma dbar_im_fderiv {v : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ v z) (e : ℂ) :
    fderiv ℝ (fun w => (v w).im) z e = (fderiv ℝ v z e).im := by
  have := (Complex.imCLM.hasFDerivAt (x := v z)).comp z h.hasFDerivAt
  exact congrArg (fun L => L e) this.fderiv

/-- Mixed second derivatives agree. -/
private lemma dbar_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℂ → E}
    (hp : ContDiff ℝ ∞ p) (z a b : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ p w a) z b = fderiv ℝ (fun w => fderiv ℝ p w b) z a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ p) z :=
    (hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h (a b : ℂ) : fderiv ℝ (fun w => fderiv ℝ p w a) z b = fderiv ℝ (fderiv ℝ p) z b a := by
    rw [fderiv_clm_apply hd (differentiableAt_const a)]; simp
  rw [h, h]
  exact (hp.contDiffAt.isSymmSndFDerivAt (by simp)) b a

/-- The divergence form of the weighted identity. -/
private lemma dbar_identity_div {p q : ℂ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (z : ℂ) :
    fderiv ℝ (fun w => planeW w ^ 2 * ((p w * fderiv ℝ q w Complex.I -
        q w * fderiv ℝ p w Complex.I) * 2⁻¹ - w.re * (p w ^ 2 + q w ^ 2) *
          (2 * dbar_jap w)⁻¹)) z 1 +
      fderiv ℝ (fun w => planeW w ^ 2 * ((q w * fderiv ℝ p w 1 -
        p w * fderiv ℝ q w 1) * 2⁻¹ - w.im * (p w ^ 2 + q w ^ 2) * (2 * dbar_jap w)⁻¹)) z
          Complex.I =
    planeW z ^ 2 * (fderiv ℝ p z 1 * fderiv ℝ q z Complex.I - fderiv ℝ p z Complex.I *
      fderiv ℝ q z 1
      - ((fderiv ℝ p z 1 + fderiv ℝ q z Complex.I) * (z.re * p z + z.im * q z) -
          (fderiv ℝ q z 1 - fderiv ℝ p z Complex.I) * (z.im * p z - z.re * q z)) / dbar_jap z
      + ((z.re ^ 2 + z.im ^ 2) / dbar_jap z ^ 2 -
          (2 + (z.re ^ 2 + z.im ^ 2)) / (2 * dbar_jap z ^ 3)) * (p z ^ 2 + q z ^ 2)) := by
  have dp := (hp.differentiable (by simp) z).hasFDerivAt
  have dq := (hq.differentiable (by simp) z).hasFDerivAt
  have ds := dbar_jap_hasFDerivAt z
  have dW : HasFDerivAt planeW (-(planeW z) •
      ((z.re / dbar_jap z) • Complex.reCLM + (z.im / dbar_jap z) • Complex.imCLM)) z := by
    refine (ds.neg.exp).congr_fderiv ?_
    rw [dbar_planeW_eq]
    ext
    simp
    ring
  have d2 {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (e : ℂ) := (((hf.fderiv_right (m := ∞)
    (by simp)).clm_apply (contDiff_const (c := e))).differentiable (by simp) z).hasFDerivAt
  have dr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have di : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hs := (dbar_jap_pos z).ne'
  have dinv := (hasDerivAt_inv (show (2 : ℝ) * dbar_jap z ≠ 0 by positivity)).comp_hasFDerivAt z
    (ds.const_mul 2)
  have e1 := (dW.pow 2).mul (((((dp.mul (d2 hq Complex.I)).sub (dq.mul
    (d2 hp Complex.I))).mul_const 2⁻¹)).sub ((dr.mul ((dp.pow 2).add (dq.pow 2))).mul dinv))
  have e2 := (dW.pow 2).mul (((((dq.mul (d2 hp 1)).sub (dp.mul
    (d2 hq 1))).mul_const 2⁻¹)).sub ((di.mul ((dp.pow 2).add (dq.pow 2))).mul dinv))
  refine (congrArg₂ (· + ·) (congrArg (fun L => L 1) e1.fderiv)
    (congrArg (fun L => L Complex.I) e2.fderiv)).trans ?_
  have m1 := dbar_mixed hp z 1 Complex.I
  have m2 := dbar_mixed hq z 1 Complex.I
  have hj := dbar_jap_sq z
  simp only [Pi.mul_apply, Pi.add_apply, smul_add, neg_smul, smul_neg, Function.comp_apply,
    mul_inv_rev, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, Pi.sub_apply,
    add_apply, smul_apply, sub_apply, smul_eq_mul, neg_apply, Complex.reCLM_apply, Complex.one_re,
    mul_one, Complex.imCLM_apply, Complex.one_im, mul_zero, neg_zero, add_zero, Complex.I_re,
    Complex.I_im, zero_add]
  rw [m1, m2, show 2 + (z.re ^ 2 + z.im ^ 2) = 2 * dbar_jap z ^ 2 - (z.re ^ 2 + z.im ^ 2) by
    rw [hj]; ring]
  field_simp
  ring

/-- The pointwise form of the squared norms in the weighted identity. -/
private lemma dbar_identity_point {v : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ v z) :
    (planeW z * ‖-dhol v z + star z / (dbar_jap z : ℂ) * v z‖) ^ 2 - (planeW z * ‖dbar v z‖) ^ 2 -
      (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) * (planeW z * ‖v z‖) ^ 2 =
    planeW z ^ 2 * (fderiv ℝ (fun w => (v w).re) z 1 * fderiv ℝ (fun w => (v w).im) z Complex.I -
        fderiv ℝ (fun w => (v w).re) z Complex.I * fderiv ℝ (fun w => (v w).im) z 1
      - ((fderiv ℝ (fun w => (v w).re) z 1 + fderiv ℝ (fun w => (v w).im) z Complex.I) *
            (z.re * (v z).re + z.im * (v z).im) -
          (fderiv ℝ (fun w => (v w).im) z 1 - fderiv ℝ (fun w => (v w).re) z Complex.I) *
            (z.im * (v z).re - z.re * (v z).im)) / dbar_jap z
      + ((z.re ^ 2 + z.im ^ 2) / dbar_jap z ^ 2 -
          (2 + (z.re ^ 2 + z.im ^ 2)) / (2 * dbar_jap z ^ 3)) * ((v z).re ^ 2 + (v z).im ^ 2)) := by
  rw [dbar_re_fderiv h, dbar_re_fderiv h, dbar_im_fderiv h, dbar_im_fderiv h]
  have hn (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [mul_pow, hn]
  have e1 : star z / (dbar_jap z : ℂ) * v z = ((dbar_jap z)⁻¹ : ℝ) * (star z * v z) := by
    push_cast; ring
  have e2 : dhol v z = (2⁻¹ : ℝ) * (fderiv ℝ v z 1 - Complex.I * fderiv ℝ v z Complex.I) := by
    rw [dhol]; push_cast; ring
  have e3 : dbar v z = (2⁻¹ : ℝ) * (fderiv ℝ v z 1 + Complex.I * fderiv ℝ v z Complex.I) := by
    rw [dbar]; push_cast; ring
  rw [e1, e2, e3]
  have hs := (dbar_jap_pos z).ne'
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- The weighted identity for the adjoint of `∂̄`, with `φ = -2 log ω`, §27.3 [sub:modes-3]. -/
theorem dbar_adjoint_identity {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    ∫ z, (planeW z * ‖-dhol v z + star z / (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ) * v z‖) ^ 2 =
      (∫ z, (planeW z * ‖dbar v z‖) ^ 2) +
        ∫ z, (2 + ‖z‖ ^ 2) / (2 * Real.sqrt (1 + ‖z‖ ^ 2) ^ 3) * (planeW z * ‖v z‖) ^ 2 := by
  have hp : ContDiff ℝ ∞ fun w => (v w).re := Complex.reCLM.contDiff.comp hv
  have hq : ContDiff ℝ ∞ fun w => (v w).im := Complex.imCLM.contDiff.comp hv
  have hd (e : ℂ) : Continuous fun z => fderiv ℝ v z e :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hj := dbar_jap_smooth.continuous
  have hj0 (z : ℂ) : dbar_jap z ≠ 0 := (dbar_jap_pos z).ne'
  have hd1 : Continuous (dhol v) := ((hd 1).sub (continuous_const.mul (hd _))).div_const 2
  have hd2 : Continuous (dbar v) := ((hd 1).add (continuous_const.mul (hd _))).div_const 2
  have hz {z : ℂ} (h : z ∉ tsupport v) : v z = 0 ∧ fderiv ℝ v z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport h, by
      rw [(notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq]; simp⟩
  have int {g : ℂ → ℝ} (hg : Continuous g) (h : ∀ z ∉ tsupport v, g z = 0) : Integrable g :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hs h)
  have i1 : Integrable fun z => (planeW z * ‖-dhol v z + star z / (dbar_jap z : ℂ) * v z‖) ^ 2 := by
    refine int ((dbar_pW_cont.mul (Continuous.norm (hd1.neg.add ((continuous_star.div
      (Complex.continuous_ofReal.comp hj) fun z => by simpa using hj0 z).mul
        hv.continuous)))).pow 2) fun z h => ?_
    simp [dhol, hz h]
  have i2 : Integrable fun z => (planeW z * ‖dbar v z‖) ^ 2 := by
    refine int ((dbar_pW_cont.mul hd2.norm).pow 2) fun z h => ?_
    simp [dbar, hz h]
  have i3 : Integrable fun z => (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) * (planeW z * ‖v z‖) ^ 2 := by
    refine int (((continuous_const.add (continuous_norm.pow 2)).div (continuous_const.mul
      (hj.pow 3)) fun z => mul_ne_zero two_ne_zero (pow_ne_zero 3 (hj0 z))).mul
        ((dbar_pW_cont.mul hv.continuous.norm).pow 2)) fun z h => ?_
    simp [hz h]
  have h2 {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (e : ℂ) : ContDiff ℝ ∞ fun w => fderiv ℝ f w e :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hi : ContDiff ℝ ∞ fun w : ℂ => (2 * dbar_jap w)⁻¹ :=
    (contDiff_const.mul dbar_jap_smooth).inv fun w => by have := dbar_jap_pos w; positivity
  have hW : ContDiff ℝ ∞ fun w : ℂ => planeW w ^ 2 := dbar_pW_smooth.pow 2
  have hA := hW.mul ((((hp.mul (h2 hq Complex.I)).sub (hq.mul (h2 hp Complex.I))).mul
    (contDiff_const (c := (2⁻¹ : ℝ)))).sub
      ((Complex.reCLM.contDiff.mul ((hp.pow 2).add (hq.pow 2))).mul hi))
  have hB := hW.mul ((((hq.mul (h2 hp 1)).sub (hp.mul (h2 hq 1))).mul
    (contDiff_const (c := (2⁻¹ : ℝ)))).sub
      ((Complex.imCLM.contDiff.mul ((hp.pow 2).add (hq.pow 2))).mul hi))
  have cs {g : ℂ → ℝ} (h : ∀ z ∉ tsupport v, g z = 0) : HasCompactSupport g :=
    HasCompactSupport.intro hs h
  have sA := cs (g := fun w => planeW w ^ 2 *
      (((v w).re * fderiv ℝ (fun w => (v w).im) w Complex.I -
        (v w).im * fderiv ℝ (fun w => (v w).re) w Complex.I) * 2⁻¹ -
          w.re * ((v w).re ^ 2 + (v w).im ^ 2) * (2 * dbar_jap w)⁻¹)) fun z h => by simp [hz h]
  have sB := cs (g := fun w => planeW w ^ 2 * (((v w).im * fderiv ℝ (fun w => (v w).re) w 1 -
        (v w).re * fderiv ℝ (fun w => (v w).im) w 1) * 2⁻¹ -
          w.im * ((v w).re ^ 2 + (v w).im ^ 2) * (2 * dbar_jap w)⁻¹)) fun z h => by simp [hz h]
  have zA := dbar_int_fderiv_zero (hA.of_le (by simp)) sA 1
  have zB := dbar_int_fderiv_zero (hB.of_le (by simp)) sB Complex.I
  have iA := ((hA.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (1 : ℂ)))).integrable_of_hasCompactSupport (μ := volume)
      (sA.fderiv_apply ℝ 1)
  have iB := ((hB.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := Complex.I))).integrable_of_hasCompactSupport (μ := volume)
      (sB.fderiv_apply ℝ Complex.I)
  have key : ∫ z, ((planeW z * ‖-dhol v z + star z / (dbar_jap z : ℂ) * v z‖) ^ 2 -
      (planeW z * ‖dbar v z‖) ^ 2 -
        (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) * (planeW z * ‖v z‖) ^ 2) = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun z =>
      (dbar_identity_point (hv.differentiable (by simp) z)).trans (dbar_identity_div hp hq z).symm)]
    refine (integral_add iA iB).trans ?_
    exact (congrArg₂ (· + ·) zA zB).trans (add_zero 0)
  have e1 := integral_sub (i1.sub i2) i3
  simp only [Pi.sub_apply] at e1
  rw [e1, integral_sub i1 i2] at key
  have key2 : ∫ z, (planeW z * ‖-dhol v z + star z / (dbar_jap z : ℂ) * v z‖) ^ 2 =
      (∫ z, (planeW z * ‖dbar v z‖) ^ 2) +
        ∫ z, (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) * (planeW z * ‖v z‖) ^ 2 := by linarith
  exact key2

/-! ### The lower bound for tests on a disk -/

private lemma dbar_star_fderiv {v : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ v z) :
    HasFDerivAt (fun w => star (v w)) ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap ∘L
      fderiv ℝ v z) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt (x := v z)).comp z h.hasFDerivAt

private lemma dbar_star_smooth {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ fun w =>
    star (v w) :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hv

private lemma dbar_jap_le (z : ℂ) : dbar_jap z ≤ 1 + ‖z‖ := by
  rw [dbar_jap]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z]⟩

/-- The weighted derivative of the conjugate test. -/
private lemma dbar_dual_point {v : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ v z) :
    -dhol (fun w => star (v w) * (Real.exp (2 * dbar_jap w) : ℂ)) z + star z / (dbar_jap z : ℂ) *
      (star (v z) * (Real.exp (2 * dbar_jap z) : ℂ)) =
        -(star (dbar v z) * (Real.exp (2 * dbar_jap z) : ℂ)) := by
  have h1 : HasFDerivAt (fun w => ((Real.exp (2 * dbar_jap w) : ℝ) : ℂ)) (Complex.ofRealCLM ∘L
      (Real.exp (2 * dbar_jap z) • (2 : ℝ) • ((z.re / dbar_jap z) • Complex.reCLM +
        (z.im / dbar_jap z) • Complex.imCLM))) z :=
    (Complex.ofRealCLM.hasFDerivAt (x := Real.exp (2 * dbar_jap z))).comp z
      ((dbar_jap_hasFDerivAt z).const_mul 2).exp
  have h2 := (dbar_star_fderiv h).mul h1
  have h3 : fderiv ℝ (fun w => star (v w) * (Real.exp (2 * dbar_jap w) : ℂ)) z = _ := h2.fderiv
  have hs : (dbar_jap z : ℂ) ≠ 0 := by exact_mod_cast (dbar_jap_pos z).ne'
  rw [dhol, dbar, h3]
  have hz : star z = (z.re : ℂ) - z.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [hz]
  simp
  field_simp
  ring

private lemma dbar_star {v : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ v z) :
    dbar (fun w => star (v w)) z = star (dhol v z) := by
  rw [dbar, dhol, (dbar_star_fderiv h).fderiv]
  simp

/-- The norm in the reciprocal weight of a test on the disk of radius `R` is bounded by that of its
`∂̄`, §27.3 [sub:modes-3]. -/
private lemma dbar_test_le_dbar {R : ℝ} (hR : 0 ≤ R) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport v) (hb : tsupport v ⊆ Metric.ball 0 R) :
    ∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2 ≤
      2 * (1 + R) * ∫ z, ((planeW z)⁻¹ * ‖dbar v z‖) ^ 2 := by
  have hW : ContDiff ℝ ∞ fun w => ((Real.exp (2 * dbar_jap w) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul dbar_jap_smooth))
  have hc : HasCompactSupport fun w => star (v w) * (Real.exp (2 * dbar_jap w) : ℂ) :=
    (hs.comp_left (g := star) (star_zero _)).mul_right
  have h := dbar_adjoint_identity ((dbar_star_smooth hv).mul hW) hc
  have he (z : ℂ) : planeW z * Real.exp (2 * dbar_jap z) = (planeW z)⁻¹ := by
    rw [dbar_planeW_eq, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hn (w : ℂ) (z : ℂ) : planeW z * ‖w * (Real.exp (2 * dbar_jap z) : ℂ)‖ =
      (planeW z)⁻¹ * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← he z]; ring
  have e1 : ∫ z, (planeW z * ‖-dhol (fun w => star (v w) * (Real.exp (2 * dbar_jap w) : ℂ)) z +
      star z / (dbar_jap z : ℂ) * (star (v z) * (Real.exp (2 * dbar_jap z) : ℂ))‖) ^ 2 =
        ∫ z, ((planeW z)⁻¹ * ‖dbar v z‖) ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [dbar_dual_point (hv.differentiable (by simp) z), norm_neg, hn, norm_star]
  have e2 : ∫ z, (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) *
      (planeW z * ‖star (v z) * (Real.exp (2 * dbar_jap z) : ℂ)‖) ^ 2 =
        ∫ z, (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) * ((planeW z)⁻¹ * ‖v z‖) ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [hn, norm_star]
  have h' := e1.symm.trans (h.trans (congrArg₂ (· + ·) rfl e2))
  have h0 : 0 ≤ ∫ z, (planeW z *
      ‖dbar (fun w => star (v w) * (Real.exp (2 * dbar_jap w) : ℂ)) z‖) ^ 2 :=
    integral_nonneg fun z => by positivity
  have h1 : ∫ z, (2 * (1 + R))⁻¹ * ((planeW z)⁻¹ * ‖v z‖) ^ 2 ≤
      ∫ z, (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) * ((planeW z)⁻¹ * ‖v z‖) ^ 2 := by
    have hcont : Continuous fun z => ((planeW z)⁻¹ * ‖v z‖) ^ 2 :=
      ((dbar_pW_cont.inv₀ fun z => (dbar_pW_pos z).ne').mul hv.continuous.norm).pow 2
    have hz {z : ℂ} (h : z ∉ tsupport v) : v z = 0 := image_eq_zero_of_notMem_tsupport h
    have hj0 (z : ℂ) : dbar_jap z ≠ 0 := (dbar_jap_pos z).ne'
    refine integral_mono ?_ ?_ fun z => ?_
    · exact (continuous_const.mul hcont).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hs fun z h => by simp [hz h])
    · exact (((continuous_const.add (continuous_norm.pow 2)).div (continuous_const.mul
        (dbar_jap_smooth.continuous.pow 3)) fun z => mul_ne_zero two_ne_zero
          (pow_ne_zero 3 (hj0 z))).mul hcont).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hs fun z h => by simp [hz h])
    · by_cases hm : z ∈ tsupport v
      · have hzR : ‖z‖ < R := by simpa using hb hm
        have hjz := dbar_jap_pos z
        have h2 : dbar_jap z ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
        have h3 : (2 * (1 + R))⁻¹ ≤ (2 + ‖z‖ ^ 2) / (2 * dbar_jap z ^ 3) := by
          calc (2 * (1 + R))⁻¹ ≤ (2 * dbar_jap z)⁻¹ :=
                inv_anti₀ (by positivity) (by linarith [dbar_jap_le z])
            _ = dbar_jap z ^ 2 / (2 * dbar_jap z ^ 3) := by field_simp
            _ ≤ _ := by gcongr; linarith
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
      · simp [hz hm]
  rw [integral_const_mul] at h1
  have h4 : (2 * (1 + R))⁻¹ * ∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2 ≤
      ∫ z, ((planeW z)⁻¹ * ‖dbar v z‖) ^ 2 := by
    refine h1.trans ?_
    rw [h']
    exact le_add_of_nonneg_left h0
  rwa [inv_mul_le_iff₀ (by positivity)] at h4

private lemma dbar_test_le_dhol {R : ℝ} (hR : 0 ≤ R) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport v) (hb : tsupport v ⊆ Metric.ball 0 R) :
    ∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2 ≤
      2 * (1 + R) * ∫ z, ((planeW z)⁻¹ * ‖dhol v z‖) ^ 2 := by
  have h := dbar_test_le_dbar hR (dbar_star_smooth hv) (hs.comp_left (g := star) (star_zero _))
    ((tsupport_comp_subset (g := star) (star_zero _) v).trans hb)
  have e (z : ℂ) : ‖dbar (fun w => star (v w)) z‖ = ‖dhol v z‖ := by
    rw [dbar_star (hv.differentiable (by simp) z), norm_star]
  simpa only [norm_star, e] using h

/-! ### Representation of a bounded functional on tests -/

/-- A functional bounded by the norm of a linear map into a Hilbert space is an inner product. -/
private lemma dbar_riesz_range {S H : Type*} [AddCommGroup S] [Module ℂ S] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : S →ₗ[ℂ] H) (Λ : S →ₗ[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ‖Λ v‖ ≤ M * ‖Φ v‖) : ∃ x : H, ‖x‖ ≤ M ∧ ∀ v, inner ℂ x (Φ v) = Λ v := by
  obtain ⟨g, hg⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  have h1 (y : LinearMap.range Φ) : Φ (g y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  let f : StrongDual ℂ (LinearMap.range Φ) := (Λ ∘ₗ g).mkContinuous M fun y => by
    simpa [h1] using h (g y)
  obtain ⟨F, hF, hn⟩ := exists_extension_norm_eq _ f
  refine ⟨(InnerProductSpace.toDual ℂ H).symm F, ?_, fun v => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact LinearMap.mkContinuous_norm_le _ hM _
  · rw [InnerProductSpace.toDual_symm_apply]
    have h2 := hF ⟨Φ v, Φ.mem_range_self v⟩
    refine h2.trans ?_
    have h3 : Λ (g ⟨Φ v, Φ.mem_range_self v⟩ - v) = 0 := by
      have := h (g ⟨Φ v, Φ.mem_range_self v⟩ - v)
      rwa [map_sub Φ, h1, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at this
    rw [map_sub, sub_eq_zero] at h3
    exact h3

private lemma dbar_l2_norm_sq {f : ℂ → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  have h := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (hf.toLp f)
  rw [L2.inner_def] at h
  have h2 : ∫ z, inner ℂ (hf.toLp f z) (hf.toLp f z) = ((∫ z, ‖f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun z hz => ?_)
    simp only [hz, inner_self_eq_norm_sq_to_K]
    simp
  rw [h2] at h
  exact Complex.ofReal_injective (by simpa using h.symm)

/-- A functional on tests bounded by the second norm of a linear operator is given by a square
integrable function. -/
private lemma dbar_riesz_test (S : Submodule ℂ (ℂ → ℂ)) (L : S →ₗ[ℂ] (ℂ → ℂ))
    (hL : ∀ v, MemLp (L v) 2)
    (Λ : S →ₗ[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, ‖Λ v‖ ^ 2 ≤ M ^ 2 * ∫ z, ‖L v z‖ ^ 2) :
    ∃ T : ℂ → ℂ, MemLp T 2 ∧ (∀ v, ∫ z, T z * L v z = Λ v) ∧ ∫ z, ‖T z‖ ^ 2 ≤ M ^ 2 := by
  let Φ : S →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    { toFun := fun v => (hL v).toLp (L v)
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (by rw [map_add])
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rw [map_smul]) }
  obtain ⟨x, hx, hx2⟩ := dbar_riesz_range Φ Λ hM fun v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    exact (h v).trans_eq (congrArg (M ^ 2 * ·) (dbar_l2_norm_sq (hL v)).symm)
  refine ⟨fun z => star (x z), (Lp.memLp x).star, fun v => ?_, ?_⟩
  · rw [← hx2 v, L2.inner_def]
    refine integral_congr_ae ((hL v).coeFn_toLp.mono fun z hz => ?_)
    have : (Φ v : ℂ → ℂ) z = L v z := hz
    simp only [this, RCLike.inner_apply]
    rw [mul_comm]; rfl
  · simp only [norm_star]
    have := dbar_l2_norm_sq (Lp.memLp x)
    rw [Lp.toLp_coeFn] at this
    rw [← this]
    gcongr

/-- Smooth functions with compact support in the disk of radius `R`. -/
def dbar_tests (R : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {v | ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Metric.ball 0 R}
  add_mem' := fun h h' => ⟨h.1.add h'.1, h.2.1.add h'.2.1,
    (tsupport_add _ _).trans (Set.union_subset h.2.2 h'.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' := fun c v h => ⟨contDiff_const.smul h.1, h.2.1.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) v).trans h.2.2⟩

private lemma dbar_smooth_dir {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (e : ℂ) :
    ContDiff ℝ ∞ fun z => fderiv ℝ v z e :=
  (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma dbar_smooth {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (dbar v) :=
  ((dbar_smooth_dir hv 1).add (contDiff_const.mul (dbar_smooth_dir hv _))).div_const 2

private lemma dbar_dhol_smooth {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (dhol v) :=
  ((dbar_smooth_dir hv 1).sub (contDiff_const.mul (dbar_smooth_dir hv _))).div_const 2

private lemma dbar_fderiv_zero_off {v : ℂ → ℂ} {z : ℂ} (h : z ∉ tsupport v) : fderiv ℝ v z = 0 := by
  rw [(notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq]
  simp

private lemma dbar_tsupport_of_zero {v g : ℂ → ℂ} (h : ∀ z ∉ tsupport v, g z = 0) :
    tsupport g ⊆ tsupport v :=
  closure_minimal (fun z hz => by_contra fun hn => hz (h z hn)) (isClosed_tsupport v)

private lemma dbar_mem {R : ℝ} {v : ℂ → ℂ} (h : v ∈ dbar_tests R) : dbar v ∈ dbar_tests R := by
  have h0 : ∀ z ∉ tsupport v, dbar v z = 0 := fun z hz => by simp [dbar, dbar_fderiv_zero_off hz]
  exact ⟨dbar_smooth h.1, HasCompactSupport.intro h.2.1 h0, (dbar_tsupport_of_zero h0).trans h.2.2⟩

private lemma dbar_dhol_mem {R : ℝ} {v : ℂ → ℂ} (h : v ∈ dbar_tests R) : dhol v ∈ dbar_tests R := by
  have h0 : ∀ z ∉ tsupport v, dhol v z = 0 := fun z hz => by simp [dhol, dbar_fderiv_zero_off hz]
  exact ⟨dbar_dhol_smooth h.1, HasCompactSupport.intro h.2.1 h0,
    (dbar_tsupport_of_zero h0).trans h.2.2⟩

private lemma dbar_pW_inv_cont : Continuous fun z => (((planeW z)⁻¹ : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (dbar_pW_cont.inv₀ fun z => (dbar_pW_pos z).ne')

private lemma dbar_test_memLp {R : ℝ} {v : ℂ → ℂ} (h : v ∈ dbar_tests R) :
    MemLp (fun z => (((planeW z)⁻¹ : ℝ) : ℂ) * v z) 2 :=
  (dbar_pW_inv_cont.mul h.1.continuous).memLp_of_hasCompactSupport h.2.1.mul_left

private lemma dbar_norm_inv_mul (z w : ℂ) : ‖(((planeW z)⁻¹ : ℝ) : ℂ) * w‖ =
    (planeW z)⁻¹ * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (dbar_pW_pos z).le)]

private lemma dbar_pW_le_one (z : ℂ) : planeW z ≤ 1 := by
  rw [dbar_planeW_eq]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (dbar_jap_pos z).le)

/-! ### The Laplacian on tests -/

/-- The Laplacian as the sum of the two second derivatives. -/
def dbar_lap (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ (fun w => fderiv ℝ v w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ v w Complex.I) z Complex.I

private lemma dbar_fderiv_comb {a b : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (c e : ℂ) :
    fderiv ℝ (fun w => (a w + c * b w) / 2) z e = (fderiv ℝ a z e + c * fderiv ℝ b z e) / 2 := by
  have h := ((ha.hasFDerivAt.add (hb.hasFDerivAt.const_mul c)).mul_const (2⁻¹ : ℂ)).fderiv
  have h2 : (fun w => (a w + c * b w) / 2) = fun w => (a + fun y => c * b y) w * 2⁻¹ := by
    funext w; simp [div_eq_mul_inv]
  rw [h2, h]
  simp
  ring

private lemma dbar_lap_eq_dhol {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (z : ℂ) :
    dbar_lap v z = 4 * dhol (dbar v) z := by
  have h (e : ℂ) := (dbar_smooth_dir hv e).differentiable (by simp) z
  have e (e : ℂ) : fderiv ℝ (dbar v) z e = _ := dbar_fderiv_comb (h 1) (h Complex.I) Complex.I e
  rw [dhol, e, e, dbar_lap, dbar_mixed hv z 1 Complex.I]
  linear_combination (fderiv ℝ (fun w => fderiv ℝ v w Complex.I) z Complex.I) * Complex.I_mul_I

private lemma dbar_lap_eq_dbar {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (z : ℂ) :
    dbar_lap v z = 4 * dbar (dhol v) z := by
  have h (e : ℂ) := (dbar_smooth_dir hv e).differentiable (by simp) z
  have e0 : dhol v = fun w => (fderiv ℝ v w 1 + -Complex.I * fderiv ℝ v w Complex.I) / 2 := by
    funext w; rw [dhol]; ring
  have e (e : ℂ) : fderiv ℝ (dhol v) z e =
      (fderiv ℝ (fun w => fderiv ℝ v w 1) z e +
        -Complex.I * fderiv ℝ (fun w => fderiv ℝ v w Complex.I) z e) / 2 := by
    rw [e0]; exact dbar_fderiv_comb (h 1) (h Complex.I) (-Complex.I) e
  rw [dbar, e, e, dbar_lap, dbar_mixed hv z 1 Complex.I]
  linear_combination (fderiv ℝ (fun w => fderiv ℝ v w Complex.I) z Complex.I) * Complex.I_mul_I

/-- The squared gradient in the two complex derivatives. -/
private lemma dbar_gradSq_eq (v : ℂ → ℂ) (z : ℂ) :
    gradSq v z = 2 * ‖dhol v z‖ ^ 2 + 2 * ‖dbar v z‖ ^ 2 := by
  simp only [gradSq, dhol, dbar, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The first norm in the reciprocal weight of a test on the disk of radius `R` is bounded by the
norm of its Laplacian. -/
private lemma dbar_test_le_lap {R : ℝ} (hR : 1 ≤ R) {v : ℂ → ℂ} (h : v ∈ dbar_tests R) :
    (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) + ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z ≤
      (2 * (1 + R)) ^ 2 * ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v z‖) ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have h1 := dbar_test_le_dbar hR0 h.1 h.2.1 h.2.2
  have h2 := dbar_test_le_dhol hR0 (dbar_mem h).1 (dbar_mem h).2.1 (dbar_mem h).2.2
  have h3 := dbar_test_le_dbar hR0 (dbar_dhol_mem h).1 (dbar_dhol_mem h).2.1 (dbar_dhol_mem h).2.2
  have e2 : ∫ z, ((planeW z)⁻¹ * ‖dhol (dbar v) z‖) ^ 2 =
      16⁻¹ * ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v z‖) ^ 2 := by
    rw [← integral_const_mul]
    congr 1; funext z
    rw [dbar_lap_eq_dhol h.1, norm_mul]; norm_num; ring
  have e3 : ∫ z, ((planeW z)⁻¹ * ‖dbar (dhol v) z‖) ^ 2 =
      16⁻¹ * ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v z‖) ^ 2 := by
    rw [← integral_const_mul]
    congr 1; funext z
    rw [dbar_lap_eq_dbar h.1, norm_mul]; norm_num; ring
  have int {f : ℂ → ℂ} (hf : f ∈ dbar_tests R) :
      Integrable fun z => ((planeW z)⁻¹ * ‖f z‖) ^ 2 := by
    have := (dbar_test_memLp hf).norm.integrable_sq
    simpa only [dbar_norm_inv_mul] using this
  have e4 : ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z = 2 * (∫ z, ((planeW z)⁻¹ * ‖dhol v z‖) ^ 2) +
      2 * ∫ z, ((planeW z)⁻¹ * ‖dbar v z‖) ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((int (dbar_dhol_mem h)).const_mul 2) ((int (dbar_mem h)).const_mul 2)]
    congr 1; funext z
    rw [dbar_gradSq_eq]; ring
  rw [e2] at h2
  rw [e3] at h3
  rw [e4]
  have hN : 0 ≤ ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v z‖) ^ 2 := integral_nonneg fun z => by positivity
  set N := ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v z‖) ^ 2
  have hc : 4 ≤ 2 * (1 + R) := by linarith
  set c := 2 * (1 + R)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c by linarith)
  nlinarith [mul_nonneg hN (show 0 ≤ c by linarith), mul_nonneg hN (mul_nonneg
    (show 0 ≤ c by linarith) (show 0 ≤ c - 4 by linarith))]

/-! ### The dual norm -/

/-- The gradient of the product with a real function. -/
private lemma dbar_gradSq_mul {a : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ} (ha : DifferentiableAt ℝ a z)
    (hf : DifferentiableAt ℝ f z) : gradSq (fun w => (a w : ℂ) * f w) z ≤
      2 * a z ^ 2 * gradSq f z +
        2 * (fderiv ℝ a z 1 ^ 2 + fderiv ℝ a z Complex.I ^ 2) * ‖f z‖ ^ 2 := by
  have h1 := ((Complex.ofRealCLM.hasFDerivAt (x := a z)).comp z ha.hasFDerivAt).mul hf.hasFDerivAt
  have h2 (e : ℂ) : fderiv ℝ (fun w => (a w : ℂ) * f w) z e =
      (a z : ℂ) * fderiv ℝ f z e + (fderiv ℝ a z e : ℂ) * f z := by
    have : fderiv ℝ (fun w => (a w : ℂ) * f w) z = _ := h1.fderiv
    rw [this]; simp; ring
  have h3 (e : ℂ) : ‖fderiv ℝ (fun w => (a w : ℂ) * f w) z e‖ ^ 2 ≤
      2 * (a z ^ 2 * ‖fderiv ℝ f z e‖ ^ 2) + 2 * (fderiv ℝ a z e ^ 2 * ‖f z‖ ^ 2) := by
    rw [h2]
    have h4 := norm_add_le ((a z : ℂ) * fderiv ℝ f z e) ((fderiv ℝ a z e : ℂ) * f z)
    have h5 : ‖(a z : ℂ) * fderiv ℝ f z e‖ ^ 2 = a z ^ 2 * ‖fderiv ℝ f z e‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h6 : ‖(fderiv ℝ a z e : ℂ) * f z‖ ^ 2 = fderiv ℝ a z e ^ 2 * ‖f z‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← h5, ← h6]
    calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ ≤ _ := add_sq_le.trans_eq (mul_add _ _ _)
  unfold gradSq
  linarith [h3 1, h3 Complex.I]

private lemma dbar_jap_grad_le (z : ℂ) : (z.re / dbar_jap z) ^ 2 + (z.im / dbar_jap z) ^ 2 ≤ 1 := by
  have h := dbar_jap_pos z
  rw [div_pow, div_pow, ← add_div, div_le_one (by positivity), dbar_jap_sq]
  linarith

private lemma dbar_pW_inv_hasFDerivAt (z : ℂ) : HasFDerivAt (fun w => (planeW w)⁻¹)
    ((planeW z)⁻¹ • ((z.re / dbar_jap z) • Complex.reCLM +
      (z.im / dbar_jap z) • Complex.imCLM)) z := by
  have h : (fun w => (planeW w)⁻¹) = fun w => Real.exp (dbar_jap w) := by
    funext w; rw [dbar_planeW_eq, ← Real.exp_neg, neg_neg]
  rw [h, dbar_planeW_eq, ← Real.exp_neg, neg_neg]
  exact (dbar_jap_hasFDerivAt z).exp

private lemma dbar_pW_hasFDerivAt (z : ℂ) : HasFDerivAt planeW
    (-(planeW z) • ((z.re / dbar_jap z) • Complex.reCLM +
      (z.im / dbar_jap z) • Complex.imCLM)) z := by
  refine ((dbar_jap_hasFDerivAt z).neg.exp).congr_fderiv ?_
  rw [dbar_planeW_eq]
  ext
  simp
  ring

/-- The first norm of a test in the reciprocal weight is bounded by the two integrals. -/
private lemma dbar_planeH1_test {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    planeH1 (-1) v ≤ ENNReal.ofReal (3 * ((∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) +
      ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z)) := by
  have hz {z : ℂ} (h : z ∉ tsupport v) : v z = 0 := image_eq_zero_of_notMem_tsupport h
  have hd (e : ℂ) : Continuous fun z => fderiv ℝ v z e := (dbar_smooth_dir hv e).continuous
  have hWc : Continuous fun z => (planeW z)⁻¹ := dbar_pW_cont.inv₀ fun z => (dbar_pW_pos z).ne'
  have hgc : Continuous (gradSq v) := ((hd 1).norm.pow 2).add ((hd _).norm.pow 2)
  have hg0 (z : ℂ) : 0 ≤ gradSq v z := by unfold gradSq; positivity
  have i1 : Integrable fun z => ((planeW z)⁻¹ * ‖v z‖) ^ 2 :=
    ((hWc.mul hv.continuous.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hs fun z h => by simp [hz h])
  have i2 : Integrable fun z => (planeW z)⁻¹ ^ 2 * gradSq v z :=
    ((hWc.pow 2).mul hgc).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hs fun z h => by simp [gradSq, dbar_fderiv_zero_off h])
  have e1 : planeL2 (-1) v = ENNReal.ofReal (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun z => by
      positivity)]
    simp only [planeL2, zpow_neg_one]
  have e2 : ∫⁻ z, ENNReal.ofReal (gradSq (fun w => ((planeW w ^ (-1 : ℤ) : ℝ) : ℂ) * v w) z) ≤
      ENNReal.ofReal (∫ z, (2 * ((planeW z)⁻¹ ^ 2 * gradSq v z) +
        2 * ((planeW z)⁻¹ * ‖v z‖) ^ 2)) := by
    have i3 : Integrable fun z => 2 * ((planeW z)⁻¹ ^ 2 * gradSq v z) +
      2 * ((planeW z)⁻¹ * ‖v z‖) ^ 2 := (i2.const_mul 2).add (i1.const_mul 2)
    rw [ofReal_integral_eq_lintegral_ofReal i3
      (Filter.Eventually.of_forall fun z => by have := hg0 z; positivity)]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    simp only [zpow_neg_one]
    have hW := dbar_pW_inv_hasFDerivAt z
    refine (dbar_gradSq_mul hW.differentiableAt (hv.differentiable (by simp) z)).trans ?_
    rw [hW.fderiv]
    have h1 := mul_le_mul_of_nonneg_left (dbar_jap_grad_le z)
      (show 0 ≤ 2 * ((planeW z)⁻¹ * ‖v z‖) ^ 2 by positivity)
    simp
    nlinarith
  rw [planeH1, e1]
  refine (add_le_add le_rfl e2).trans ?_
  rw [← ENNReal.ofReal_add (integral_nonneg fun z => by positivity)
    (integral_nonneg fun z => by have := hg0 z; positivity),
    integral_add (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z :=
    integral_nonneg fun z => by have := hg0 z; positivity
  linarith

/-- The dual norm on tests in the two unweighted integrals. -/
private lemma dbar_dual_le {Λ : (ℂ → ℂ) → ℂ} {t : ℝ} (h : PlaneDualLe 1 Λ t) {v : ℂ → ℂ}
    (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    ‖Λ v‖ ^ 2 ≤ t ^ 2 * (3 * ((∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) +
      ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z)) := by
  have hg0 (z : ℂ) : 0 ≤ gradSq v z := by unfold gradSq; positivity
  have h1 := h.2 v hv hs
  have h2 : 0 ≤ 3 * ((∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) + ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z) :=
    mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun z => by positivity)
      (integral_nonneg fun z => by have := hg0 z; positivity))
  calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = t ^ 2 * (planeH1 (-1) v).toReal := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal h2 (dbar_planeH1_test hv hs))
      (sq_nonneg t)

/-! ### Smooth approximation of a Lipschitz function -/

/-- Bumps of radius `ε / (n + 1)`. -/
def dbar_bump (ε : ℝ) (hε : 0 < ε) (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨ε / (n + 1) / 2, ε / (n + 1), by positivity, half_lt_self (by positivity)⟩

private lemma dbar_bumpSeq_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : (dbar_bump ε hε n).rOut ≤ ε :=
  div_le_self hε.le (by have := n.cast_nonneg (α := ℝ); linarith)

private lemma dbar_bumpSeq_tendsto {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n => (dbar_bump ε hε n).rOut) Filter.atTop (nhds 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  rw [mul_zero] at h
  exact h.congr fun n => by simp [dbar_bump, div_eq_mul_inv]

private lemma dbar_bumpSeq_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, (dbar_bump ε hε n).rOut ≤ 2 * (dbar_bump ε hε n).rIn :=
  Filter.Eventually.of_forall fun n => by simp only [dbar_bump]; linarith

/-- The convolution of a normalized bump and a function. -/
def dbar_moll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ContDiffBump (0 : ℂ))
    (f : ℂ → E) : ℂ → E :=
  convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

private lemma dbar_moll_smooth {φ : ContDiffBump (0 : ℂ)} {f : ℂ → ℂ} (hf : LocallyIntegrable f) :
    ContDiff ℝ ∞ (dbar_moll φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf

private lemma dbar_measurable_translate_fderiv (f : ℂ → ℂ) (x : ℂ) :
    Measurable fun t => fderiv ℝ f (x - t) :=
  (measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)

/-- The derivative of the mollification of a Lipschitz function. -/
private lemma dbar_moll_hasFDerivAt (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ} {K : NNReal}
    (hf : LipschitzWith K f) (x : ℂ) :
    HasFDerivAt (dbar_moll φ f) (dbar_moll φ (fderiv ℝ f) x) x := by
  have hφ : Integrable (φ.normed volume) := φ.integrable_normed
  have hφc : Continuous (φ.normed (volume : Measure ℂ)) := φ.continuous_normed
  have hF (y : ℂ) : Continuous fun t => φ.normed volume t • f (y - t) :=
    hφc.smul (hf.continuous.comp (continuous_const.sub continuous_id))
  have hd : ∀ᵐ t : ℂ, DifferentiableAt ℝ f (x - t) :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf.ae_differentiableAt
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ)
    (bound := fun t => φ.normed volume t * K) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hF y).aestronglyMeasurable)
    ((hF x).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.smul_right)
    ?_ ?_ (hφ.mul_const _) ?_).2
  · exact hφc.aestronglyMeasurable.smul (dbar_measurable_translate_fderiv f x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
    have h0 := φ.nonneg_normed (μ := volume) t
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg h0 K.coe_nonneg), dist_eq_norm, ← smul_sub,
      norm_smul,
      Real.norm_of_nonneg h0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have := hf.dist_le_mul (y - t) (y' - t)
    rwa [dist_eq_norm, dist_sub_right] at this
  · filter_upwards [hd] with t ht
    have h1 : HasFDerivAt (fun y => f (y - t)) (fderiv ℝ f (x - t)) x :=
      ht.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
    exact h1.const_smul (φ.normed volume t)

private lemma dbar_moll_fderiv_le (φ : ContDiffBump (0 : ℂ)) {f : ℂ → ℂ} {K : NNReal}
    (hf : LipschitzWith K f) (x : ℂ) : ‖fderiv ℝ (dbar_moll φ f) x‖ ≤ K := by
  rw [(dbar_moll_hasFDerivAt φ hf x).fderiv, dbar_moll, convolution_lsmul]
  have hφ : Integrable (φ.normed (volume : Measure ℂ)) := φ.integrable_normed
  refine (norm_integral_le_of_norm_le (hφ.mul_const (K : ℝ))
    (Filter.Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hf) (φ.nonneg_normed t)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

private lemma dbar_fderiv_locInt {f : ℂ → ℂ} {K : NNReal} (hf : LipschitzWith K f) :
    LocallyIntegrable (fderiv ℝ f) :=
  (locallyIntegrable_const (K : ℝ)).mono (measurable_fderiv ℝ f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg K.coe_nonneg]; exact norm_fderiv_le_of_lipschitz ℝ hf)

/-- Smooth functions with uniformly bounded derivatives that converge to a Lipschitz function with
compact support, with almost everywhere convergence of the derivatives. -/
private lemma dbar_approx {f : ℂ → ℂ} {K : NNReal} (hf : LipschitzWith K f) {ρ ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ z, ρ < ‖z‖ → f z = 0) : ∃ g : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n z, ρ + ε < ‖z‖ → g n z = 0) ∧ (∀ n z, ‖g n z - f z‖ ≤ K * ε) ∧
      (∀ n z, ‖fderiv ℝ (g n) z‖ ≤ K) ∧
      (∀ z, Filter.Tendsto (fun n => g n z) Filter.atTop (nhds (f z))) ∧
      ∀ᵐ z, ∀ e, Filter.Tendsto (fun n => fderiv ℝ (g n) z e) Filter.atTop
        (nhds (fderiv ℝ f z e)) := by
  have hl : LocallyIntegrable f := hf.continuous.locallyIntegrable
  refine ⟨fun n => dbar_moll (dbar_bump ε hε n) f, fun n => dbar_moll_smooth hl, fun n z hz => ?_,
    fun n z => ?_, fun n z => dbar_moll_fderiv_le _ hf z, fun z => ?_, ?_⟩
  · have hc : ∀ x ∈ Metric.ball z (dbar_bump ε hε n).rOut, f x = f z := fun x hx => by
      have h1 : ‖z‖ ≤ ‖x‖ + dist x z := by
        have := norm_sub_norm_le z x
        rw [dist_comm, dist_eq_norm]; linarith
      have h2 := Metric.mem_ball.1 hx
      have h3 := dbar_bumpSeq_le hε n
      rw [h0 x (by linarith), h0 z (by linarith)]
    exact (ContDiffBump.normed_convolution_eq_right hc).trans (h0 z (by linarith))
  · rw [← dist_eq_norm]
    refine ContDiffBump.dist_normed_convolution_le hl.aestronglyMeasurable fun x hx => ?_
    refine (hf.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    exact (Metric.mem_ball.1 hx).le.trans (dbar_bumpSeq_le hε n)
  · exact ContDiffBump.convolution_tendsto_right_of_continuous (dbar_bumpSeq_tendsto hε)
      hf.continuous z
  · filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (dbar_bumpSeq_tendsto hε) (dbar_bumpSeq_ratio hε) (dbar_fderiv_locInt hf)] with z hz e
    have h1 : Filter.Tendsto (fun n => dbar_moll (dbar_bump ε hε n) (fderiv ℝ f) z e) Filter.atTop
        (nhds (fderiv ℝ f z e)) :=
      ((ContinuousLinearMap.apply ℝ ℂ e).continuous.tendsto _).comp hz
    refine h1.congr fun n => ?_
    rw [(dbar_moll_hasFDerivAt _ hf z).fderiv]

/-- Dominated convergence on a disk. -/
private lemma dbar_dct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : ℕ → ℂ → E}
    {h : ℂ → E}
    {B ρ : ℝ} (hm : ∀ n, AEStronglyMeasurable (H n)) (hB : ∀ n z, ‖z‖ ≤ ρ → ‖H n z‖ ≤ B)
    (h0 : ∀ n z, ρ < ‖z‖ → H n z = 0)
    (hl : ∀ᵐ z, Filter.Tendsto (fun n => H n z) Filter.atTop (nhds (h z))) :
    Filter.Tendsto (fun n => ∫ z, H n z) Filter.atTop (nhds (∫ z, h z)) := by
  have hb : MeasurableSet (Metric.closedBall (0 : ℂ) ρ) := measurableSet_closedBall
  refine tendsto_integral_of_dominated_convergence ((Metric.closedBall (0 : ℂ) ρ).indicator
    fun _ => |B|) hm ((integrable_indicator_iff hb).2 (integrableOn_const
      measure_closedBall_lt_top.ne)) (fun n => Filter.Eventually.of_forall fun z => ?_) hl
  by_cases hz : ‖z‖ ≤ ρ
  · rw [Set.indicator_of_mem (by simpa using hz)]
    exact (hB n z hz).trans (le_abs_self B)
  · rw [h0 n z (not_le.1 hz), norm_zero]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg B) z

private lemma dbar_cont_bdd {E : Type*} [NormedAddCommGroup E] {b : ℂ → E}
    (hb : Continuous b) (ρ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖z‖ ≤ ρ → ‖b z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hb.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun z hz => (hB z (by simpa using hz)).trans (le_max_left _ _)⟩

private lemma dbar_norm_dir_le (L : ℂ →L[ℝ] ℂ) {K : ℝ} (h : ‖L‖ ≤ K) {e : ℂ} (he : ‖e‖ = 1) :
    ‖L e‖ ≤ K := by
  have := L.le_opNorm e
  rw [he, mul_one] at this
  exact this.trans h

/-- Integration by parts for a Lipschitz function with compact support. -/
private lemma dbar_lip_ibp {f b : ℂ → ℂ} {K : NNReal} (hf : LipschitzWith K f) {ρ : ℝ}
    (h0 : ∀ z, ρ < ‖z‖ → f z = 0) (hb : ContDiff ℝ ∞ b) {e : ℂ} (he : ‖e‖ = 1) :
    ∫ z, fderiv ℝ f z e * b z = -∫ z, f z * fderiv ℝ b z e := by
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := dbar_approx hf one_pos h0
  obtain ⟨B₁, hB₁, h1⟩ := dbar_cont_bdd hb.continuous (ρ + 1)
  have hbe : Continuous fun z => fderiv ℝ b z e :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B₂, hB₂, h2⟩ := dbar_cont_bdd hbe (ρ + 1)
  obtain ⟨B₃, hB₃, h3⟩ := dbar_cont_bdd hf.continuous (ρ + 1)
  have hge (n : ℕ) : Continuous fun z => fderiv ℝ (g n) z e :=
    ((g1 n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hgs (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (ρ + 1)) fun z hz =>
      g2 n z (by simpa using hz)
  have hgz (n : ℕ) (z : ℂ) (hz : ρ + 1 < ‖z‖) : fderiv ℝ (g n) z = 0 := by
    have : g n =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      exact g2 n w hw
    rw [this.fderiv_eq]; simp
  have t1 : Filter.Tendsto (fun n => ∫ z, fderiv ℝ (g n) z e * b z) Filter.atTop
      (nhds (∫ z, fderiv ℝ f z e * b z)) := by
    refine dbar_dct (B := K * B₁) (ρ := ρ + 1)
      (fun n => ((hge n).mul hb.continuous).aestronglyMeasurable)
      (fun n z hz => ?_) (fun n z hz => by rw [hgz n z hz]; simp) ?_
    · rw [norm_mul]
      exact mul_le_mul (dbar_norm_dir_le _ (g4 n z) he) (h1 z hz) (norm_nonneg _) K.coe_nonneg
    · filter_upwards [g6] with z hz using (hz e).mul_const _
  have t2 : Filter.Tendsto (fun n => ∫ z, g n z * fderiv ℝ b z e) Filter.atTop
      (nhds (∫ z, f z * fderiv ℝ b z e)) := by
    refine dbar_dct (B := (B₃ + K * 1) * B₂) (ρ := ρ + 1)
      (fun n => ((g1 n).continuous.mul hbe).aestronglyMeasurable)
      (fun n z hz => ?_) (fun n z hz => by rw [g2 n z hz]; simp)
      (Filter.Eventually.of_forall fun z => (g5 z).mul_const _)
    rw [norm_mul]
    refine mul_le_mul ?_ (h2 z hz) (norm_nonneg _)
      (add_nonneg hB₃ (mul_nonneg K.coe_nonneg zero_le_one))
    have := norm_add_le (f z) (g n z - f z)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add (h3 z hz) (g3 n z))
  refine tendsto_nhds_unique t1 (t2.neg.congr fun n => ?_)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := g n) (g := b) (v := e)
    (((hge n).mul hb.continuous).integrable_of_hasCompactSupport
      ((hgs n).fderiv_apply ℝ e).mul_right)
    (((g1 n).continuous.mul hbe).integrable_of_hasCompactSupport (hgs n).mul_right)
    (((g1 n).continuous.mul hb.continuous).integrable_of_hasCompactSupport (hgs n).mul_right)
    (fun z _ => (g1 n).differentiable (by simp) z) (fun z _ => hb.differentiable (by simp) z)
  rw [h, neg_neg]

/-! ### Regularity of weakly harmonic functions -/

/-- The convolution of a real function and a complex function. -/
def dbar_conv (φ : ℂ → ℝ) (h : ℂ → ℂ) : ℂ → ℂ :=
  convolution φ h (ContinuousLinearMap.lsmul ℝ ℝ) volume

private lemma dbar_cv_smooth {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {h : ℂ → ℂ}
    (hh : LocallyIntegrable h) : ContDiff ℝ ∞ (dbar_conv φ h) :=
  hc.contDiff_convolution_left _ hφ hh

private lemma dbar_cv_fderiv {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {h : ℂ → ℂ}
    (hh : LocallyIntegrable h) (x e : ℂ) :
    fderiv ℝ (dbar_conv φ h) x e = dbar_conv (fun y => fderiv ℝ φ y e) h x := by
  have h1 := (hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hφ.of_le (by simp)) hh x).fderiv
  have h2 := (hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL ℂ)
    (hφ.continuous_fderiv (by simp)) hh x
  refine (congrArg (fun L => L e) h1).trans ?_
  rw [convolution_def, ContinuousLinearMap.integral_apply h2]
  rfl

private lemma dbar_dir_smooth {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : ℂ) :
    ContDiff ℝ ∞ fun y => fderiv ℝ φ y e :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The Laplacian of a convolution as an integral against a test. -/
private lemma dbar_lap_cv {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {h : ℂ → ℂ}
    (hh : LocallyIntegrable h) (x : ℂ) :
    dbar_lap (dbar_conv φ h) x = ∫ y, h y * dbar_lap (fun y => (φ (x - y) : ℂ)) y := by
  have e1 (e : ℂ) : fderiv ℝ (fun w => fderiv ℝ (dbar_conv φ h) w e) x e =
      dbar_conv (fun y => fderiv ℝ (fun w => fderiv ℝ φ w e) y e) h x := by
    have : (fun w => fderiv ℝ (dbar_conv φ h) w e) = dbar_conv (fun y => fderiv ℝ φ y e) h :=
      funext fun w => dbar_cv_fderiv hφ hc hh w e
    rw [this, dbar_cv_fderiv (dbar_dir_smooth hφ e) (hc.fderiv_apply ℝ e) hh]
  have e2 {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (e y : ℂ) :
      fderiv ℝ (fun w => (ψ (x - w) : ℂ)) y e = -(fderiv ℝ ψ (x - y) e : ℂ) := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt (x := ψ (x - y))).comp y
      (((hψ.differentiable (by simp) (x - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x))
    refine (congrArg (fun L => L e) h1.fderiv).trans ?_
    simp
  have e3 (e y : ℂ) : fderiv ℝ (fun w => fderiv ℝ (fun u => (φ (x - u) : ℂ)) w e) y e =
      (fderiv ℝ (fun w => fderiv ℝ φ w e) (x - y) e : ℂ) := by
    have : (fun w => fderiv ℝ (fun u => (φ (x - u) : ℂ)) w e) =
        fun w => -((fderiv ℝ φ (x - w) e : ℝ) : ℂ) := funext fun w => e2 hφ e w
    rw [this, fderiv_fun_neg, neg_apply, e2 (dbar_dir_smooth hφ e), neg_neg]
  have i (e : ℂ) : Integrable fun y =>
      fderiv ℝ (fun w => fderiv ℝ φ w e) (x - y) e • h y :=
    (((hc.fderiv_apply ℝ e).fderiv_apply ℝ e).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
      (dbar_dir_smooth (dbar_dir_smooth hφ e) e).continuous hh x).integrable_swap
  have e4 (e : ℂ) : dbar_conv (fun y => fderiv ℝ (fun w => fderiv ℝ φ w e) y e) h x =
      ∫ y, fderiv ℝ (fun w => fderiv ℝ φ w e) (x - y) e • h y := by
    rw [dbar_conv, convolution_eq_swap]; rfl
  rw [dbar_lap, e1, e1, e4, e4, ← integral_add (i 1) (i _)]
  congr 1; funext y
  rw [dbar_lap, e3, e3, Complex.real_smul, Complex.real_smul]
  ring

/-- Convolutions with two compactly supported functions commute. -/
private lemma dbar_cv_comm {φ ψ : ℂ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {h : ℂ → ℂ} (hh : LocallyIntegrable h)
    (x : ℂ) : dbar_conv ψ (dbar_conv φ h) x = dbar_conv φ (dbar_conv ψ h) x := by
  have hn : LocallyIntegrable fun x => ‖h x‖ := fun x =>
    let ⟨s, hs, hi⟩ := hh x
    ⟨s, hs, hi.norm⟩
  have as {φ ψ : ℂ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hψ : Continuous ψ)
      (hψc : HasCompactSupport ψ) :
      dbar_conv (convolution ψ φ (ContinuousLinearMap.lsmul ℝ ℝ) volume) h x =
        dbar_conv ψ (dbar_conv φ h) x := by
    refine convolution_assoc (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (L₂ := ContinuousLinearMap.lsmul ℝ ℝ) (L₃ := ContinuousLinearMap.lsmul ℝ ℝ)
      (L₄ := ContinuousLinearMap.lsmul ℝ ℝ) (fun a b c => by simp [mul_assoc])
      hψ.aestronglyMeasurable hφ.aestronglyMeasurable hh.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y =>
        hψc.convolutionExists_left _ hψ hφ.locallyIntegrable y)
      (Filter.Eventually.of_forall fun y =>
        hφc.norm.convolutionExists_left _ hφ.norm hn y)
      (hψc.norm.convolutionExists_left _ hψ.norm
        (Continuous.locallyIntegrable ?_) x)
    exact hφc.norm.continuous_convolution_left _ hφ.norm hn
  rw [← as hφ hφc hψ hψc, ← as hψ hψc hφ hφc]
  have : (convolution ψ φ (ContinuousLinearMap.lsmul ℝ ℝ) volume : ℂ → ℝ) =
      convolution φ ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    convolution_symm _ (by ext; simp)
  rw [this]

private lemma dbar_harmonicAt_of_lap {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G) {z : ℂ}
    (h : ∀ᶠ w in nhds z, dbar_lap G w = 0) : HarmonicAt G z := by
  refine ⟨hG.contDiffAt.of_le (by simp), ?_⟩
  filter_upwards [h] with w hw
  have hd : DifferentiableAt ℝ (fderiv ℝ G) w :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w
  have e (a : ℂ) : fderiv ℝ (fun w => fderiv ℝ G w a) w a = fderiv ℝ (fderiv ℝ G) w a a := by
    rw [fderiv_clm_apply hd (differentiableAt_const a)]; simp
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rw [dbar_lap, e, e] at hw
  simpa using hw

/-- A radial smooth function supported in the unit disk. -/
def dbar_rad (z : ℂ) : ℝ := Real.smoothTransition (1 - ‖z‖ ^ 2)

private lemma dbar_rad_smooth : ContDiff ℝ ∞ dbar_rad :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma dbar_rad_zero {z : ℂ} (hz : 1 ≤ ‖z‖) : dbar_rad z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

private lemma dbar_rad_compact : HasCompactSupport dbar_rad :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz =>
    dbar_rad_zero (by simpa using (not_le.1 fun h => hz (by simpa using h)).le)

private lemma dbar_rad_int_pos : 0 < ∫ z, dbar_rad z := by
  refine dbar_rad_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    dbar_rad_compact
    (fun z => Real.smoothTransition.nonneg _) (x := 0) ?_
  simp [dbar_rad]

/-- The mean value property for the radial mollifier. -/
private lemma dbar_rad_mean {g : ℂ → ℂ} (hg : Continuous g) {x : ℂ}
    (hh : HarmonicOnNhd g (Metric.closedBall x 1)) : dbar_conv dbar_rad g x =
      (∫ z, dbar_rad z) • g x := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have rot (θ : ℝ) : ∫ t, dbar_rad t • g (x - Complex.exp (θ * Complex.I) * t) =
    dbar_conv dbar_rad g x := by
    let c : Circle := Circle.exp θ
    have hc : (c : ℂ) = Complex.exp (θ * Complex.I) := Circle.coe_exp θ
    have h1 := (rotation c).measurePreserving.integral_comp
      (rotation c).toHomeomorph.measurableEmbedding (fun t => dbar_rad t • g (x - t))
    refine Eq.trans ?_ h1
    congr 1; funext t
    rw [rotation_apply, hc, dbar_rad, dbar_rad, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have avg {t : ℂ} (ht : ‖t‖ ≤ 1) : ∫ θ in (0 : ℝ)..2 * Real.pi,
      g (x - Complex.exp (θ * Complex.I) * t) = (2 * Real.pi) • g x := by
    have h1 := (hh.mono (Metric.closedBall_subset_closedBall
      (show |‖t‖| ≤ 1 by rwa [abs_norm]))).circleAverage_eq
    rw [Real.circleAverage_eq_integral_add (Complex.arg (-t)), inv_smul_eq_iff₀
      Real.two_pi_pos.ne'] at h1
    rw [← h1]
    congr 1; funext θ
    congr 1
    have h2 := Complex.norm_mul_exp_arg_mul_I (-t)
    rw [norm_neg] at h2
    rw [circleMap, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm, h2]
    ring
  obtain ⟨B, hB, hb⟩ := dbar_cont_bdd hg (‖x‖ + 1)
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (t : ℂ) =>
      dbar_rad t • g (x - Complex.exp (θ * Complex.I) * t))
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) := by
    have h1 : Integrable dbar_rad := dbar_rad_smooth.continuous.integrable_of_hasCompactSupport
      dbar_rad_compact
    have h2 : Integrable (fun p : ℝ × ℂ => ‖dbar_rad p.2‖ * B)
        ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) :=
          (h1.norm.mul_const B).comp_snd _
    refine h2.mono' (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun p => ?_)
    · have := dbar_rad_smooth.continuous
      simp only [Function.uncurry_def]
      fun_prop
    · simp only [Function.uncurry_def, norm_smul]
      by_cases hp : ‖p.2‖ ≤ 1
      · refine mul_le_mul_of_nonneg_left (hb _ ?_) (norm_nonneg _)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        linarith
      · rw [dbar_rad_zero (not_le.1 hp).le]; simp
  have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, dbar_conv dbar_rad g x =
      ∫ t, ∫ θ in (0 : ℝ)..2 * Real.pi, dbar_rad t • g (x - Complex.exp (θ * Complex.I) * t) := by
    refine (intervalIntegral.integral_congr fun θ _ => (rot θ).symm).trans ?_
    simp only [intervalIntegral.integral_of_le hπ]
    exact integral_integral_swap hint
  have h2 (t : ℂ) : ∫ θ in (0 : ℝ)..2 * Real.pi,
      dbar_rad t • g (x - Complex.exp (θ * Complex.I) * t) =
        dbar_rad t • (2 * Real.pi) • g x := by
    rw [intervalIntegral.integral_smul]
    by_cases hp : ‖t‖ ≤ 1
    · rw [avg hp]
    · rw [dbar_rad_zero (not_le.1 hp).le, zero_smul, zero_smul]
  simp only [h2] at h1
  rw [intervalIntegral.integral_const, integral_smul_const, sub_zero, smul_comm] at h1
  exact smul_right_injective ℂ Real.two_pi_pos.ne' h1

/-- A weakly harmonic function on the disk of radius `R` is equal almost everywhere to a harmonic
function on a smaller disk. -/
private lemma dbar_weyl {R : ℝ} {h : ℂ → ℂ} (hh : LocallyIntegrable h)
    (hw : ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Metric.ball 0 R →
      ∫ z, h z * dbar_lap v z = 0) :
    ∃ G : ℂ → ℂ, ContDiff ℝ ∞ G ∧ (∀ z, ‖z‖ < R - 1 → dbar_lap G z = 0) ∧
      ∀ᵐ z, ‖z‖ < R - 2 → h z = G z := by
  have key {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (h1 : ∀ z, 1 ≤ ‖z‖ → φ z = 0) (x : ℂ) (hx : ‖x‖ < R - 1) :
        dbar_lap (dbar_conv φ h) x = 0 := by
    have h0 (y : ℂ) (hy : y ∉ Metric.closedBall x 1) : ((φ (x - y) : ℝ) : ℂ) = 0 := by
      rw [h1 _ (by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
        exact (not_le.1 hy).le), Complex.ofReal_zero]
    rw [dbar_lap_cv hφ hc hh]
    refine hw _ (Complex.ofRealCLM.contDiff.comp (hφ.comp (contDiff_const.sub contDiff_id)))
      (HasCompactSupport.intro (isCompact_closedBall x 1) h0) ?_
    have hsub : Function.support (fun y => ((φ (x - y) : ℝ) : ℂ)) ⊆ Metric.closedBall x 1 :=
      fun y hy => by_contra fun hn => hy (h0 y hn)
    refine (closure_minimal hsub Metric.isClosed_closedBall).trans fun y hy => ?_
    have h2 : ‖y‖ ≤ ‖x‖ + dist y x := by
      have := norm_sub_norm_le y x
      rw [dist_eq_norm]; linarith
    have h3 := Metric.mem_closedBall.1 hy
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  set c := ∫ z, dbar_rad z with hc
  have hc0 : c ≠ 0 := dbar_rad_int_pos.ne'
  have hr : ContDiff ℝ ∞ fun z => c⁻¹ * dbar_rad z := contDiff_const.mul dbar_rad_smooth
  have hrc : HasCompactSupport fun z => c⁻¹ * dbar_rad z := dbar_rad_compact.mul_left
  have hcv (f : ℂ → ℂ) (x : ℂ) : dbar_conv (fun z => c⁻¹ * dbar_rad z) f x =
      c⁻¹ • dbar_conv dbar_rad f x := by
    rw [dbar_conv, dbar_conv, convolution_lsmul, convolution_lsmul, ← integral_smul]
    congr 1; funext t; rw [mul_smul]
  refine ⟨dbar_conv (fun z => c⁻¹ * dbar_rad z) h, dbar_cv_smooth hr hrc hh,
    key hr hrc fun z hz => by rw [dbar_rad_zero hz, mul_zero], ?_⟩
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (dbar_bumpSeq_tendsto one_pos) (dbar_bumpSeq_ratio one_pos) hh] with x hx hxR
  let φ : ℕ → ℂ → ℝ := fun n => (dbar_bump 1 one_pos n).normed volume
  have p1 (n : ℕ) : ContDiff ℝ ∞ (φ n) := (dbar_bump 1 one_pos n).contDiff_normed
  have p2 (n : ℕ) : HasCompactSupport (φ n) := (dbar_bump 1 one_pos n).hasCompactSupport_normed
  have p3 (n : ℕ) (z : ℂ) (hz : 1 ≤ ‖z‖) : φ n z = 0 := by
    have : z ∉ Function.support (φ n) := by
      rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right, not_lt]
      exact (dbar_bumpSeq_le one_pos n).trans hz
    simpa using this
  have p4 (n : ℕ) : dbar_conv (φ n) (dbar_conv (fun z => c⁻¹ * dbar_rad z) h) x =
      dbar_conv (φ n) h x := by
    rw [dbar_cv_comm hr.continuous hrc (p1 n).continuous (p2 n) hh, hcv]
    have hs := dbar_cv_smooth (p1 n) (p2 n) hh
    rw [dbar_rad_mean hs.continuous fun z hz => dbar_harmonicAt_of_lap hs ?_, ← hc,
      inv_smul_smul₀ hc0]
    have h2 : ‖z‖ ≤ ‖x‖ + dist z x := by
      have := norm_sub_norm_le z x
      rw [dist_eq_norm]; linarith
    have h3 := Metric.mem_closedBall.1 hz
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖z‖ < R - 1 by linarith)] with w hw'
    exact key (p1 n) (p2 n) (p3 n) w hw'
  have t2 : Filter.Tendsto (fun n => dbar_conv (φ n) (dbar_conv (fun z => c⁻¹ * dbar_rad z) h) x)
    Filter.atTop
      (nhds (dbar_conv (fun z => c⁻¹ * dbar_rad z) h x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (dbar_bumpSeq_tendsto one_pos)
      (dbar_cv_smooth hr hrc hh).continuous x
  simp only [p4] at t2
  exact tendsto_nhds_unique hx t2

/-! ### The dual norm on Lipschitz tests -/

private lemma dbar_measurable_dir (f : ℂ → ℂ) (e : ℂ) : Measurable fun z => fderiv ℝ f z e :=
  (measurable_fderiv ℝ f).apply_continuousLinearMap e

private lemma dbar_measurable_gradSq (f : ℂ → ℂ) : Measurable (gradSq f) :=
  ((dbar_measurable_dir f 1).norm.pow_const 2).add ((dbar_measurable_dir f _).norm.pow_const 2)

private lemma dbar_gradSq_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ gradSq f z :=
    by unfold gradSq; positivity

private lemma dbar_gradSq_le {f : ℂ → ℂ} {z : ℂ} {K : ℝ} (h : ‖fderiv ℝ f z‖ ≤ K) :
    gradSq f z ≤ 2 * K ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (dbar_norm_dir_le _ h norm_one) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (dbar_norm_dir_le _ h Complex.norm_I) 2
  unfold gradSq
  linarith

private lemma dbar_fderiv_zero_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {ρ : ℝ} (h0 : ∀ z, ρ < ‖z‖ → f z = 0) {z : ℂ}
    (hz : ρ < ‖z‖) : fderiv ℝ f z = 0 := by
  have : f =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact h0 w hw
  rw [this.fderiv_eq]; simp

private lemma dbar_int_dir {f b : ℂ → ℂ} {K : NNReal} (hf : LipschitzWith K f) {ρ B : ℝ}
    (h0 : ∀ z, ρ < ‖z‖ → f z = 0) (hb : Measurable b) (hB : ∀ z, ‖z‖ ≤ ρ → ‖b z‖ ≤ B) {e : ℂ}
    (he : ‖e‖ = 1) : Integrable fun z => fderiv ℝ f z e * b z := by
  have hm : MeasurableSet (Metric.closedBall (0 : ℂ) ρ) := measurableSet_closedBall
  refine Integrable.mono' ((integrable_indicator_iff hm).2 (integrableOn_const
    (C := K * B) measure_closedBall_lt_top.ne))
    ((dbar_measurable_dir f e).mul hb).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : ‖z‖ ≤ ρ
  · rw [Set.indicator_of_mem (by simpa using hz), norm_mul]
    exact mul_le_mul (dbar_norm_dir_le _ (norm_fderiv_le_of_lipschitz ℝ hf) he) (hB z hz)
      (norm_nonneg _) K.coe_nonneg
  · rw [dbar_fderiv_zero_far h0 (not_le.1 hz), Set.indicator_of_notMem (by simpa using hz)]
    simp

/-- The bound by the dual norm for a Lipschitz test with compact support. -/
private lemma dbar_dual_lip {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F) {t : ℝ}
    (h : PlaneDualLe 1 (helmPair 0 F) t) {v : ℂ → ℂ} {K' : NNReal} (hv : LipschitzWith K' v)
    {ρ : ℝ} (h0 : ∀ z, ρ < ‖z‖ → v z = 0) :
    ‖helmPair 0 F v‖ ^ 2 ≤ t ^ 2 * (3 * ((∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) +
      ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z)) := by
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := dbar_approx hv one_pos h0
  have hWc : Continuous fun z => (planeW z)⁻¹ := dbar_pW_cont.inv₀ fun z => (dbar_pW_pos z).ne'
  have hW0 (z : ℂ) : 0 ≤ (planeW z)⁻¹ := inv_nonneg.2 (dbar_pW_pos z).le
  obtain ⟨B₁, hB₁, b1⟩ := dbar_cont_bdd hWc (ρ + 1)
  obtain ⟨B₂, hB₂, b2⟩ := dbar_cont_bdd hv.continuous (ρ + 1)
  have b3 (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ ρ + 1) : ‖g n z‖ ≤ B₂ + K' * 1 := by
    have := norm_add_le (v z) (g n z - v z)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add (b2 z hz) (g3 n z))
  have b1' (z : ℂ) (hz : ‖z‖ ≤ ρ + 1) : (planeW z)⁻¹ ≤ B₁ := by
    have := b1 z hz
    rwa [Real.norm_of_nonneg (hW0 z)] at this
  have hgc (n : ℕ) (e : ℂ) : Continuous fun z => fderiv ℝ (g n) z e :=
    (dbar_smooth_dir (g1 n) e).continuous
  have t1 : Filter.Tendsto (fun n => ∫ z, ((planeW z)⁻¹ * ‖g n z‖) ^ 2) Filter.atTop
      (nhds (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2)) := by
    refine dbar_dct (B := (B₁ * (B₂ + K' * 1)) ^ 2) (ρ := ρ + 1)
      (fun n => ((hWc.mul (g1 n).continuous.norm).pow 2).aestronglyMeasurable) (fun n z hz => ?_)
      (fun n z hz => by rw [g2 n z hz]; simp)
      (Filter.Eventually.of_forall fun z => ((g5 z).norm.const_mul _).pow 2)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (mul_nonneg (hW0 z) (norm_nonneg _))
      (mul_le_mul (b1' z hz) (b3 n z hz) (norm_nonneg _) hB₁) 2
  have t2 : Filter.Tendsto (fun n => ∫ z, (planeW z)⁻¹ ^ 2 * gradSq (g n) z) Filter.atTop
      (nhds (∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z)) := by
    refine dbar_dct (B := B₁ ^ 2 * (2 * (K' : ℝ) ^ 2)) (ρ := ρ + 1)
      (fun n => ((hWc.pow 2).mul (((hgc n 1).norm.pow 2).add
        ((hgc n _).norm.pow 2))).aestronglyMeasurable) (fun n z hz => ?_)
      (fun n z hz => by rw [gradSq, dbar_fderiv_zero_far (g2 n) hz]; simp) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (dbar_gradSq_nonneg _ _))]
      exact mul_le_mul (pow_le_pow_left₀ (hW0 z) (b1' z hz) 2) (dbar_gradSq_le (g4 n z))
        (dbar_gradSq_nonneg _ _) (by positivity)
    · filter_upwards [g6] with z hz
      exact (((hz 1).norm.pow 2).add ((hz _).norm.pow 2)).const_mul _
  have t3 : Filter.Tendsto (fun n => helmPair 0 F (g n)) Filter.atTop
      (nhds (helmPair 0 F v)) := by
    have hK (z : ℂ) : ‖fderiv ℝ F z‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hF
    refine dbar_dct (B := K * K' + K * K') (ρ := ρ + 1) (fun n => ?_) (fun n z hz => ?_)
      (fun n z hz => by rw [dbar_fderiv_zero_far (g2 n) hz]; simp) ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine (((dbar_measurable_dir F 1).mul (hgc n 1).measurable).add
        ((dbar_measurable_dir F _).mul (hgc n _).measurable)).add ?_
      exact (hF.continuous.measurable.const_mul _).mul (g1 n).continuous.measurable
    · simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, add_zero]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      · exact mul_le_mul (dbar_norm_dir_le _ (hK z) norm_one) (dbar_norm_dir_le _ (g4 n z) norm_one)
          (norm_nonneg _) K.coe_nonneg
      · exact mul_le_mul (dbar_norm_dir_le _ (hK z) Complex.norm_I)
          (dbar_norm_dir_le _ (g4 n z) Complex.norm_I) (norm_nonneg _) K.coe_nonneg
    · filter_upwards [g6] with z hz
      exact (((hz 1).const_mul _).add ((hz _).const_mul _)).add ((g5 z).const_mul _)
  refine le_of_tendsto_of_tendsto' (t3.norm.pow 2) (((t1.add t2).const_mul 3).const_mul (t ^ 2))
    fun n => dbar_dual_le h (g1 n) (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (ρ + 1))
      fun z hz => g2 n z (by simpa using hz))

/-! ### The corrector on a disk -/

private lemma dbar_lap_mem {R : ℝ} {v : ℂ → ℂ} (h : v ∈ dbar_tests R) :
    dbar_lap v ∈ dbar_tests R := by
  have e : dbar_lap v = (4 : ℂ) • dhol (dbar v) := funext fun z => dbar_lap_eq_dhol h.1 z
  rw [e]
  exact (dbar_tests R).smul_mem 4 (dbar_dhol_mem (dbar_mem h))

private lemma dbar_lap_add {v w : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (z : ℂ) :
    dbar_lap (v + w) z = dbar_lap v z + dbar_lap w z := by
  have e (e : ℂ) : (fun x => fderiv ℝ (v + w) x e) =
      (fun x => fderiv ℝ v x e) + fun x => fderiv ℝ w x e := by
    funext x
    rw [fderiv_add (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)]; rfl
  have d {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (e : ℂ) :
      DifferentiableAt ℝ (fun x => fderiv ℝ f x e) z :=
    (dbar_smooth_dir hf e).differentiable (by simp) z
  rw [dbar_lap, e, e, fderiv_add (d hv _) (d hw _), fderiv_add (d hv _) (d hw _),
    dbar_lap, dbar_lap]
  simp only [add_apply]
  ring

private lemma dbar_lap_smul {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (c z : ℂ) :
    dbar_lap (c • v) z = c * dbar_lap v z := by
  have e (e : ℂ) : (fun x => fderiv ℝ (c • v) x e) = c • fun x => fderiv ℝ v x e := by
    funext x
    rw [fderiv_const_smul (hv.differentiable (by simp) x)]; rfl
  have d (e : ℂ) : DifferentiableAt ℝ (fun x => fderiv ℝ v x e) z :=
    (dbar_smooth_dir hv e).differentiable (by simp) z
  rw [dbar_lap, e, e, fderiv_const_smul (d _), fderiv_const_smul (d _), dbar_lap]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The weak Laplacian of a Lipschitz function with compact support. -/
private lemma dbar_helm_eq_lap {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F) {ρ : ℝ}
    (h0 : ∀ z, ρ < ‖z‖ → F z = 0) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) :
    ∫ z, F z * dbar_lap v z = -helmPair 0 F v := by
  have h1 := dbar_lip_ibp hF h0 (dbar_smooth_dir hv 1) norm_one
  have h2 := dbar_lip_ibp hF h0 (dbar_smooth_dir hv Complex.I) Complex.norm_I
  have hFc : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun z hz => h0 z (by simpa using hz)
  have i1 (e : ℂ) : Integrable fun z => F z * fderiv ℝ (fun w => fderiv ℝ v w e) z e :=
    (hF.continuous.mul (dbar_smooth_dir (dbar_smooth_dir hv e)
      e).continuous).integrable_of_hasCompactSupport
      hFc.mul_right
  have i2 {e : ℂ} (he : ‖e‖ = 1) : Integrable fun z => fderiv ℝ F z e * fderiv ℝ v z e := by
    have hc : Continuous fun z => fderiv ℝ v z e := (dbar_smooth_dir hv e).continuous
    obtain ⟨B, _, hb⟩ := dbar_cont_bdd hc ρ
    exact dbar_int_dir hF h0 hc.measurable hb he
  unfold helmPair
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, add_zero]
  rw [integral_add (i2 norm_one) (i2 Complex.norm_I), h1, h2, ← neg_add, neg_neg,
    ← integral_add (i1 1) (i1 _)]
  congr 1; funext z
  rw [dbar_lap, mul_add]

/-- A function `T` in the weighted space with `Δ T = Δ F` on the disk of radius `R`. -/
private lemma dbar_corrector {F : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F) {ρ R t : ℝ}
    (h0 : ∀ z, ρ < ‖z‖ → F z = 0) (hR : 1 ≤ R) (h : PlaneDualLe 1 (helmPair 0 F) t) :
    ∃ T : ℂ → ℂ, MemLp T 2 ∧ (∀ v ∈ dbar_tests R,
      ∫ z, ((((planeW z)⁻¹ : ℝ) : ℂ) * T z) * dbar_lap v z = ∫ z, F z * dbar_lap v z) ∧
        ∫ z, ‖T z‖ ^ 2 ≤ (4 * (1 + R) * t) ^ 2 := by
  have hi {v : ℂ → ℂ} (hv : v ∈ dbar_tests R) : Integrable fun z => F z * dbar_lap v z :=
    (hF.continuous.mul (dbar_lap_mem hv).1.continuous).integrable_of_hasCompactSupport
      (dbar_lap_mem hv).2.1.mul_left
  let Λ : dbar_tests R →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ z, F z * dbar_lap v.val z
      map_add' := fun v w => by
        rw [← integral_add (hi v.property) (hi w.property)]
        congr 1; funext z
        rw [Submodule.coe_add, dbar_lap_add v.property.1 w.property.1, mul_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; funext z
        rw [Submodule.coe_smul, dbar_lap_smul v.property.1]; ring }
  let L : dbar_tests R →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun v z => (((planeW z)⁻¹ : ℝ) : ℂ) * dbar_lap v.val z
      map_add' := fun v w => by
        funext z
        rw [Submodule.coe_add, dbar_lap_add v.property.1 w.property.1, mul_add]; rfl
      map_smul' := fun c v => by
        funext z
        rw [Submodule.coe_smul, dbar_lap_smul v.property.1, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul]
        ring }
  have hM : 0 ≤ 4 * (1 + R) * t := mul_nonneg (by linarith) h.1
  obtain ⟨T, hT, hT1, hT2⟩ := dbar_riesz_test (dbar_tests R) L
    (fun v => dbar_test_memLp (dbar_lap_mem v.property)) Λ hM
    fun v => by
      have h1 := dbar_dual_le h v.property.1 v.property.2.1
      have h2 := dbar_test_le_lap hR v.property
      have e1 : ‖Λ v‖ = ‖helmPair 0 F v.val‖ := by
        rw [← norm_neg (helmPair 0 F v.val), ← dbar_helm_eq_lap hF h0 v.property.1]; rfl
      have e2 : ∫ z, ‖L v z‖ ^ 2 = ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v.val z‖) ^ 2 := by
        congr 1; funext z; exact congrArg (· ^ 2) (dbar_norm_inv_mul z _)
      have hN : 0 ≤ ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v.val z‖) ^ 2 := integral_nonneg fun z =>
        by positivity
      rw [e1, e2]
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * t ^ 2 by positivity)
      have h4 : 0 ≤ t ^ 2 * ((1 + R) ^ 2 * ∫ z, ((planeW z)⁻¹ * ‖dbar_lap v.val z‖) ^ 2) :=
        by positivity
      nlinarith
  refine ⟨T, hT, fun v hv => ?_, hT2⟩
  refine Eq.trans ?_ (hT1 ⟨v, hv⟩)
  congr 1; funext z
  have e : L ⟨v, hv⟩ z = (((planeW z)⁻¹ : ℝ) : ℂ) * dbar_lap v z := rfl
  rw [e]; ring

/-! ### The first norm of the corrector -/

/-- Pointwise lower bound of the pairing of the gradients of `D` and `η² D̄`. -/
private lemma dbar_pair_lower {η η₁ η₂ : ℝ} {d d₁ d₂ : ℂ} :
    2⁻¹ * (η ^ 2 * (‖d₁‖ ^ 2 + ‖d₂‖ ^ 2)) - 2 * ((η₁ ^ 2 + η₂ ^ 2) * ‖d‖ ^ 2) ≤
      (d₁ * ((η ^ 2 : ℝ) * star d₁ + (2 * η * η₁ : ℝ) * star d) +
        d₂ * ((η ^ 2 : ℝ) * star d₂ + (2 * η * η₂ : ℝ) * star d)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (η * d₁.re + 2 * η₁ * d.re), sq_nonneg (η * d₁.im + 2 * η₁ * d.im),
    sq_nonneg (η * d₂.re + 2 * η₂ * d.re), sq_nonneg (η * d₂.im + 2 * η₂ * d.im)]

private lemma dbar_lip_mul {a b : ℂ → ℂ} {Ka Kb : NNReal} (ha : LipschitzWith Ka a)
    (hb : LipschitzWith Kb b) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∀ z, ‖a z‖ ≤ A)
    (hB : ∀ z, ‖b z‖ ≤ B) : ∃ K, LipschitzWith K fun z => a z * b z := by
  refine ⟨Real.toNNReal (A * Kb + Ka * B), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 := ha.dist_le_mul x y
  have h2 := hb.dist_le_mul x y
  rw [dist_eq_norm] at h1 h2
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm,
    show a x * b x - a y * b y = a x * (b x - b y) + (a x - a y) * b y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul (hA x) h2 (norm_nonneg _) hA0
  · rw [mul_right_comm]
    exact mul_le_mul h1 (hB y) (norm_nonneg _) (by positivity)

private lemma dbar_bdd_of_compact {f : ℂ → ℂ} (hf : Continuous f) {ρ : ℝ}
    (h0 : ∀ z, ρ < ‖z‖ → f z = 0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := dbar_cont_bdd hf ρ
  refine ⟨B, hB, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ ρ
  · exact hb z hz
  · rw [h0 z (not_le.1 hz), norm_zero]; exact hB

private lemma dbar_int_disk {f : ℂ → ℝ} (hf : Measurable f) {ρ B : ℝ} (h0 : ∀ z, ρ < ‖z‖ → f z = 0)
    (hB : ∀ z, ‖z‖ ≤ ρ → ‖f z‖ ≤ B) : Integrable f := by
  have hm : MeasurableSet (Metric.closedBall (0 : ℂ) ρ) := measurableSet_closedBall
  refine Integrable.mono' ((integrable_indicator_iff hm).2 (integrableOn_const
    (C := B) measure_closedBall_lt_top.ne)) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : ‖z‖ ≤ ρ
  · rw [Set.indicator_of_mem (by simpa using hz)]; exact hB z hz
  · rw [h0 z (not_le.1 hz), norm_zero, Set.indicator_of_notMem (by simpa using hz)]

private lemma dbar_gradSq_star {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℝ f z) :
    gradSq (fun w => star (f w)) z = gradSq f z := by
  rw [gradSq, gradSq, (dbar_star_fderiv h).fderiv]
  simp

/-- The gradient bound for a Lipschitz function minus a harmonic one: the squared first norm on a
disk is bounded by the dual norm of the Laplacian and the second norm on a larger disk. -/
private lemma dbar_cacc {F G : ℂ → ℂ} {K : NNReal} (hF : LipschitzWith K F) {ρ t : ℝ}
    (h0 : ∀ z, ρ < ‖z‖ → F z = 0) (h : PlaneDualLe 1 (helmPair 0 F) t) (hG : ContDiff ℝ ∞ G)
    {r : ℝ} (hh : ∀ z, ‖z‖ ≤ r → dbar_lap G z = 0) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ z, r < ‖z‖ → η z = 0) (hηW : ∀ z, |η z| ≤ planeW z) {c : ℝ} (hc : 0 ≤ c)
    (hηd : ∀ z, fderiv ℝ η z 1 ^ 2 + fderiv ℝ η z Complex.I ^ 2 ≤ c * planeW z ^ 2) {m : ℝ}
    (hm : ∫ z, (Metric.closedBall (0 : ℂ) r).indicator
      (fun z => (planeW z * ‖F z - G z‖) ^ 2) z ≤ m) :
    Integrable ((Metric.closedBall (0 : ℂ) r).indicator
      fun z => (planeW z * ‖F z - G z‖) ^ 2) ∧
    Integrable (fun z => η z ^ 2 * gradSq (fun z => F z - G z) z) ∧
    ∫ z, η z ^ 2 * gradSq (fun z => F z - G z) z ≤ 72 * t ^ 2 + 3 * (1 + 10 * c) * m := by
  set D : ℂ → ℂ := fun z => F z - G z with hD
  have hDc : Continuous D := hF.continuous.sub hG.continuous
  have hFc : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun z hz => h0 z (by simpa using hz)
  have hbm : MeasurableSet (Metric.closedBall (0 : ℂ) r) := measurableSet_closedBall
  -- the test function
  have hη2 : ContDiff ℝ ∞ fun z => ((η z ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hη.pow 2)
  have hη2c : HasCompactSupport fun z => ((η z ^ 2 : ℝ) : ℂ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r) fun z hz => by
      rw [hη0 z (by simpa using hz)]; simp
  let v : ℂ → ℂ := fun z => ((η z ^ 2 : ℝ) : ℂ) * star (D z)
  have hv0 (z : ℂ) (hz : r < ‖z‖) : v z = 0 := by simp [v, hη0 z hz]
  obtain ⟨K', hv⟩ : ∃ K', LipschitzWith K' v := by
    obtain ⟨K₁, l1⟩ := (hη2.of_le (by simp : (1 : WithTop ℕ∞) ≤
      ∞)).lipschitzWith_of_hasCompactSupport
      hη2c one_ne_zero
    obtain ⟨K₂, l2⟩ := ((hη2.mul (dbar_star_smooth hG)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport hη2c.mul_right
        one_ne_zero
    obtain ⟨B₁, hB₁, b1⟩ := dbar_bdd_of_compact (ρ := r) hη2.continuous fun z hz =>
      by simp [hη0 z hz]
    obtain ⟨B₂, hB₂, b2⟩ := dbar_bdd_of_compact hF.continuous h0
    have l3 : LipschitzWith K fun z => star (F z) := LipschitzWith.of_dist_le_mul fun x y => by
      have := hF.dist_le_mul x y
      rwa [dist_eq_norm, ← star_sub, norm_star, ← dist_eq_norm]
    obtain ⟨K₃, l4⟩ := dbar_lip_mul l1 l3 hB₁ hB₂ b1 (by simpa using b2)
    refine ⟨K₃ + K₂, ?_⟩
    have e : v = fun z => ((η z ^ 2 : ℝ) : ℂ) * star (F z) - ((η z ^ 2 : ℝ) : ℂ) * star (G z) := by
      funext z; simp only [v, hD, star_sub, mul_sub]
    rw [e]
    exact l4.sub l2
  -- derivatives almost everywhere
  have hdF := hF.ae_differentiableAt (μ := (volume : Measure ℂ))
  have dD {z : ℂ} (hz : DifferentiableAt ℝ F z) : DifferentiableAt ℝ D z :=
    hz.sub (hG.differentiable (by simp) z)
  have dDe {z : ℂ} (hz : DifferentiableAt ℝ F z) (e : ℂ) :
      fderiv ℝ F z e = fderiv ℝ D z e + fderiv ℝ G z e := by
    rw [hD, fderiv_fun_sub hz (hG.differentiable (by simp) z), sub_apply]; ring
  have dη2 (z e : ℂ) : fderiv ℝ (fun z => η z ^ 2) z e = 2 * η z * fderiv ℝ η z e := by
    rw [((hη.differentiable (by simp) z).hasFDerivAt.pow 2).fderiv]; simp
  have dv {z : ℂ} (hz : DifferentiableAt ℝ F z) (e : ℂ) : fderiv ℝ v z e =
      (η z ^ 2 : ℝ) * star (fderiv ℝ D z e) + (2 * η z * fderiv ℝ η z e : ℝ) * star (D z) := by
    have h1 := ((Complex.ofRealCLM.hasFDerivAt (x := η z ^ 2)).comp z
      ((hη.pow 2).differentiable (by simp) z).hasFDerivAt).mul (dbar_star_fderiv (dD hz))
    have h2 : fderiv ℝ v z = _ := h1.fderiv
    rw [h2, ← dη2]
    simp
    ring
  -- bounds on the disk
  obtain ⟨B₁, hB₁, b1⟩ := dbar_cont_bdd hDc r
  obtain ⟨B₂, hB₂, b2⟩ := dbar_cont_bdd (hG.continuous_fderiv (by simp)) r
  have hDn {z : ℂ} (hz : ‖z‖ ≤ r) : ‖fderiv ℝ D z‖ ≤ K + B₂ := by
    by_cases hdz : DifferentiableAt ℝ F z
    · rw [hD, fderiv_fun_sub hdz (hG.differentiable (by simp) z)]
      exact (norm_sub_le _ _).trans (add_le_add (norm_fderiv_le_of_lipschitz ℝ hF) (b2 z hz))
    · have : ¬DifferentiableAt ℝ D z := fun hn => hdz (by
        have := hn.add (hG.differentiable (by simp) z)
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [hD]))
      rw [fderiv_zero_of_not_differentiableAt this, norm_zero]
      positivity
  have hη1 (z : ℂ) : η z ^ 2 ≤ planeW z ^ 2 := sq_le_sq' (abs_le.1 (hηW z)).1 (abs_le.1 (hηW z)).2
  have hW1 (z : ℂ) : planeW z ^ 2 ≤ 1 := pow_le_one₀ (dbar_pW_pos z).le (dbar_pW_le_one z)
  have hdη0 (z : ℂ) (hz : r < ‖z‖) : fderiv ℝ η z = 0 := dbar_fderiv_zero_far hη0 hz
  let Y : ℂ → ℝ := fun z => η z ^ 2 * gradSq D z
  let M : ℂ → ℝ := (Metric.closedBall (0 : ℂ) r).indicator fun z => (planeW z * ‖D z‖) ^ 2
  have hY0 (z : ℂ) : 0 ≤ Y z := mul_nonneg (sq_nonneg _) (dbar_gradSq_nonneg _ _)
  have hM0 (z : ℂ) : 0 ≤ M z := Set.indicator_nonneg (fun _ _ => sq_nonneg _) z
  have iY : Integrable Y := by
    refine dbar_int_disk (ρ := r) (B := 1 * (2 * (K + B₂) ^ 2))
      ((hη.continuous.measurable.pow_const 2).mul (dbar_measurable_gradSq D))
      (fun z hz => by simp [Y, hη0 z hz]) fun z hz => ?_
    rw [Real.norm_of_nonneg (hY0 z)]
    exact mul_le_mul ((hη1 z).trans (hW1 z)) (dbar_gradSq_le (hDn hz)) (dbar_gradSq_nonneg _ _)
      zero_le_one
  have iM : Integrable M := by
    refine dbar_int_disk (ρ := r) (B := (1 * B₁) ^ 2)
      (((dbar_pW_cont.mul hDc.norm).pow 2).measurable.indicator hbm)
      (fun z hz => Set.indicator_of_notMem (by simpa using hz) _) fun z hz => ?_
    rw [Real.norm_of_nonneg (hM0 z)]
    have : M z = (planeW z * ‖D z‖) ^ 2 := Set.indicator_of_mem (by simpa using hz) _
    rw [this]
    exact pow_le_pow_left₀ (mul_nonneg (dbar_pW_pos z).le (norm_nonneg _))
      (mul_le_mul (dbar_pW_le_one z) (b1 z hz) (norm_nonneg _) zero_le_one) 2
  have hdηM (z : ℂ) : (fderiv ℝ η z 1 ^ 2 + fderiv ℝ η z Complex.I ^ 2) * ‖D z‖ ^ 2 ≤ c * M z := by
    by_cases hz : ‖z‖ ≤ r
    · have : M z = (planeW z * ‖D z‖) ^ 2 := Set.indicator_of_mem (by simpa using hz) _
      rw [this, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hηd z) (sq_nonneg _)
    · rw [hdη0 z (not_le.1 hz)]
      simpa using mul_nonneg hc (hM0 z)
  -- the pairing with the harmonic function vanishes
  have iG {e : ℂ} (he : ‖e‖ = 1) : Integrable fun z => fderiv ℝ v z e * fderiv ℝ G z e := by
    obtain ⟨B, _, hb⟩ := dbar_cont_bdd (dbar_smooth_dir hG e).continuous r
    exact dbar_int_dir hv hv0 (dbar_smooth_dir hG e).continuous.measurable hb he
  have iF {e : ℂ} (he : ‖e‖ = 1) : Integrable fun z => fderiv ℝ v z e * fderiv ℝ F z e :=
    dbar_int_dir hv hv0 (dbar_measurable_dir F e)
      (fun z _ => dbar_norm_dir_le _ (norm_fderiv_le_of_lipschitz ℝ hF) he) he
  have iL (e : ℂ) : Integrable fun z => v z * fderiv ℝ (fun w => fderiv ℝ G w e) z e :=
    (hv.continuous.mul (dbar_smooth_dir (dbar_smooth_dir hG e)
      e).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r) fun z hz => by
        rw [Pi.mul_apply, hv0 z (by simpa using hz), zero_mul])
  have hGv : ∫ z, (fderiv ℝ v z 1 * fderiv ℝ G z 1 +
      fderiv ℝ v z Complex.I * fderiv ℝ G z Complex.I) = 0 := by
    rw [integral_add (iG norm_one) (iG Complex.norm_I),
      dbar_lip_ibp hv hv0 (dbar_smooth_dir hG 1) norm_one,
      dbar_lip_ibp hv hv0 (dbar_smooth_dir hG Complex.I) Complex.norm_I, ← neg_add,
      ← integral_add (iL 1) (iL _), neg_eq_zero]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : ‖z‖ ≤ r
    · have := hh z hz
      rw [dbar_lap] at this
      simp only [← mul_add, this, mul_zero, Pi.zero_apply]
    · simp [hv0 z (not_le.1 hz)]
  let P : ℂ → ℂ := fun z => fderiv ℝ D z 1 * fderiv ℝ v z 1 +
    fderiv ℝ D z Complex.I * fderiv ℝ v z Complex.I
  have hPe : (fun z => (fderiv ℝ v z 1 * fderiv ℝ F z 1 +
      fderiv ℝ v z Complex.I * fderiv ℝ F z Complex.I) - (fderiv ℝ v z 1 * fderiv ℝ G z 1 +
        fderiv ℝ v z Complex.I * fderiv ℝ G z Complex.I)) =ᵐ[volume] P := by
    filter_upwards [hdF] with z hz
    simp only [P, dDe hz]
    ring
  have iFs := (iF norm_one).add (iF Complex.norm_I)
  have iGs := (iG norm_one).add (iG Complex.norm_I)
  have iP : Integrable P := (iFs.sub iGs).congr hPe
  have hP : helmPair 0 F v = ∫ z, P z := by
    rw [← integral_congr_ae hPe]
    refine Eq.trans ?_ (integral_sub iFs iGs).symm
    refine Eq.trans ?_ (congrArg₂ (· - ·) rfl hGv.symm)
    rw [sub_zero]
    unfold helmPair
    congr 1; funext z
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero, Pi.add_apply]
    ring
  -- lower bound
  have low : 2⁻¹ * (∫ z, Y z) - 2 * (c * ∫ z, M z) ≤ ‖helmPair 0 F v‖ := by
    have e1 : ∫ z, (2⁻¹ * Y z - 2 * (c * M z)) = 2⁻¹ * (∫ z, Y z) - 2 * (c * ∫ z, M z) := by
      rw [integral_sub (iY.const_mul _) ((iM.const_mul c).const_mul 2), integral_const_mul,
        integral_const_mul, integral_const_mul]
    have e2 : ∫ z, (P z).re = (∫ z, P z).re := Complex.reCLM.integral_comp_comm iP
    rw [← e1, hP]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [← e2]
    refine integral_mono_ae ((iY.const_mul _).sub ((iM.const_mul c).const_mul 2)) iP.re ?_
    filter_upwards [hdF] with z hz
    have h1 := dbar_pair_lower (η := η z) (η₁ := fderiv ℝ η z 1) (η₂ := fderiv ℝ η z Complex.I)
      (d := D z) (d₁ := fderiv ℝ D z 1) (d₂ := fderiv ℝ D z Complex.I)
    rw [← dv hz, ← dv hz] at h1
    have h2 := hdηM z
    exact le_trans (by simp only [Y, gradSq]; linarith) h1
  -- upper bound
  have hWi (z : ℂ) : (planeW z)⁻¹ ^ 2 * η z ^ 2 ≤ 1 := by
    rw [inv_pow]
    exact inv_mul_le_one_of_le₀ (hη1 z) (sq_nonneg _)
  have up1 : ∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2 ≤ ∫ z, M z := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _) iM
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : ‖z‖ ≤ r
    · have e1 : M z = (planeW z * ‖D z‖) ^ 2 := Set.indicator_of_mem (by simpa using hz) _
      have e2 : ‖v z‖ = η z ^ 2 * ‖D z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]
      simp only [e1, e2]
      calc ((planeW z)⁻¹ * (η z ^ 2 * ‖D z‖)) ^ 2 =
            ((planeW z)⁻¹ ^ 2 * η z ^ 2) * (η z ^ 2 * ‖D z‖ ^ 2) := by ring
        _ ≤ 1 * (planeW z ^ 2 * ‖D z‖ ^ 2) := mul_le_mul (hWi z)
            (mul_le_mul_of_nonneg_right (hη1 z) (sq_nonneg _)) (by positivity) zero_le_one
        _ = _ := by ring
    · simp only [hv0 z (not_le.1 hz)]
      simpa using hM0 z
  have up2 : ∫ z, (planeW z)⁻¹ ^ 2 * gradSq v z ≤ 2 * (∫ z, Y z) + 8 * (c * ∫ z, M z) := by
    have e1 : ∫ z, (2 * Y z + 8 * (c * M z)) = 2 * (∫ z, Y z) + 8 * (c * ∫ z, M z) := by
      rw [integral_add (iY.const_mul _) ((iM.const_mul c).const_mul 8), integral_const_mul,
        integral_const_mul, integral_const_mul]
    rw [← e1]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      mul_nonneg (sq_nonneg _) (dbar_gradSq_nonneg _ _)) ((iY.const_mul _).add
        ((iM.const_mul c).const_mul 8)) ?_
    filter_upwards [hdF] with z hz
    have h1 := dbar_gradSq_mul ((hη.pow 2).differentiable (by simp) z)
      (dbar_star_fderiv (dD hz)).differentiableAt
    rw [dbar_gradSq_star (dD hz), dη2, dη2, norm_star] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (planeW z)⁻¹)
    have h3 := hdηM z
    set q := (fderiv ℝ η z 1 ^ 2 + fderiv ℝ η z Complex.I ^ 2) * ‖D z‖ ^ 2 with hq
    have hq0 : 0 ≤ q := by positivity
    calc (planeW z)⁻¹ ^ 2 * gradSq v z ≤ _ := h2
      _ = ((planeW z)⁻¹ ^ 2 * η z ^ 2) * (2 * Y z + 8 * q) := by simp only [Y, hq]; ring
      _ ≤ 1 * (2 * Y z + 8 * q) := mul_le_mul_of_nonneg_right (hWi z) (by
          have := hY0 z; positivity)
      _ ≤ 2 * Y z + 8 * (c * M z) := by linarith
  have key := dbar_dual_lip hF h hv hv0
  have hYi : 0 ≤ ∫ z, Y z := integral_nonneg hY0
  have hMi : 0 ≤ ∫ z, M z := integral_nonneg hM0
  have hm' : ∫ z, M z ≤ m := hm
  have goal : ∫ z, Y z ≤ 72 * t ^ 2 + 3 * (1 + 10 * c) * ∫ z, M z := by
    set y := ∫ z, Y z
    set μ := ∫ z, M z
    set H := ‖helmPair 0 F v‖
    have k1 : H ^ 2 ≤ t ^ 2 * (3 * (μ + (2 * y + 8 * (c * μ)))) :=
      key.trans (by gcongr)
    set Q := μ + (2 * y + 8 * (c * μ)) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have k2 : H ≤ 24 * t ^ 2 + Q / 32 := by
      refine le_of_sq_le_sq (k1.trans ?_) (by positivity)
      nlinarith [sq_nonneg (24 * t ^ 2 - Q / 32)]
    have k3 : 0 ≤ c * μ := by positivity
    nlinarith
  refine ⟨iM, iY, goal.trans ?_⟩
  have := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 3 * (1 + 10 * c) by positivity)
  linarith

/-- The weight times a cutoff of the disk `350 U`. -/
private lemma dbar_cutoff : ∃ c : ℝ, 0 ≤ c ∧ ∀ U : ℝ, 1 ≤ U → ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧
    (∀ z, 360 * U < ‖z‖ → η z = 0) ∧ (∀ z, ‖z‖ ≤ 350 * U → η z = planeW z) ∧
    (∀ z, |η z| ≤ planeW z) ∧
    ∀ z, fderiv ℝ η z 1 ^ 2 + fderiv ℝ η z Complex.I ^ 2 ≤ c * planeW z ^ 2 := by
  let β : ContDiffBump (0 : ℂ) := ⟨350, 360, by norm_num, by norm_num⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hβ0 (z : ℂ) (hz : 360 < ‖z‖) : β z = 0 := β.zero_of_le_dist (by simpa using hz.le)
  obtain ⟨M, hM, hMb⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ β z‖ ≤ M := by
    obtain ⟨M, hM, hb⟩ := dbar_cont_bdd (hβ.continuous_fderiv (by simp)) 360
    refine ⟨M, hM, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ 360
    · exact hb z hz
    · rw [dbar_fderiv_zero_far hβ0 (not_le.1 hz), norm_zero]; exact hM
  refine ⟨4 * M ^ 2 + 2, by positivity, fun U hU => ?_⟩
  have hU0 : 0 < U := by linarith
  have hχ : ContDiff ℝ ∞ fun z : ℂ => β (U⁻¹ • z) := hβ.comp (contDiff_const_smul _)
  let η : ℂ → ℝ := fun z => β (U⁻¹ • z) * planeW z
  have hη : ContDiff ℝ ∞ η := hχ.mul dbar_pW_smooth
  have hn (z : ℂ) : ‖U⁻¹ • z‖ = U⁻¹ * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hU0.le)]
  have hη0 (z : ℂ) (hz : 360 * U < ‖z‖) : η z = 0 := by
    have : β (U⁻¹ • z) = 0 := hβ0 _ (by rw [hn, lt_inv_mul_iff₀ hU0]; linarith)
    simp only [η, this, zero_mul]
  have hη1 (z : ℂ) (hz : ‖z‖ ≤ 350 * U) : η z = planeW z := by
    have : β (U⁻¹ • z) = 1 := β.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, hn, inv_mul_le_iff₀ hU0]
      exact hz.trans_eq (mul_comm _ _))
    simp only [η, this, one_mul]
  have hηW (z : ℂ) : |η z| ≤ planeW z := by
    rw [abs_mul, abs_of_nonneg β.nonneg, abs_of_pos (dbar_pW_pos z)]
    exact mul_le_of_le_one_left (dbar_pW_pos z).le β.le_one
  have hηd (z : ℂ) : fderiv ℝ η z 1 ^ 2 + fderiv ℝ η z Complex.I ^ 2 ≤
      (4 * M ^ 2 + 2) * planeW z ^ 2 := by
    have h1 : HasFDerivAt (fun z : ℂ => β (U⁻¹ • z)) (fderiv ℝ β (U⁻¹ • z) ∘L
        (U⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
      ((hβ.differentiable (by simp) (U⁻¹ • z)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).const_smul U⁻¹)
    have h2 : fderiv ℝ η z = _ := (h1.mul (dbar_pW_hasFDerivAt z)).fderiv
    have h3 {e : ℂ} (he : ‖e‖ = 1) : (fderiv ℝ β (U⁻¹ • z) (U⁻¹ • e)) ^ 2 ≤ M ^ 2 := by
      refine sq_le_sq' (abs_le.1 ?_).1 (abs_le.1 ?_).2 <;>
      · refine ((fderiv ℝ β (U⁻¹ • z)).le_opNorm _).trans ?_
        rw [hn, he, mul_one]
        exact (mul_le_mul (hMb _) (inv_le_one_of_one_le₀ hU) (inv_nonneg.2 hU0.le) hM).trans_eq
          (mul_one M)
    have h4 := h3 norm_one
    have h5 := h3 Complex.norm_I
    have h6 := dbar_jap_grad_le z
    have h7 : β (U⁻¹ • z) ^ 2 ≤ 1 := pow_le_one₀ β.nonneg β.le_one
    set a := β (U⁻¹ • z)
    set p := fderiv ℝ β (U⁻¹ • z) (U⁻¹ • 1)
    set q := fderiv ℝ β (U⁻¹ • z) (U⁻¹ • Complex.I)
    have e1 : fderiv ℝ η z 1 = planeW z * (p - a * (z.re / dbar_jap z)) := by
      rw [h2]; simp [p, a]; ring
    have e2 : fderiv ℝ η z Complex.I = planeW z * (q - a * (z.im / dbar_jap z)) := by
      rw [h2]; simp [q, a]; ring
    set x := z.re / dbar_jap z
    set y := z.im / dbar_jap z
    rw [e1, e2, mul_pow, mul_pow, ← mul_add, mul_comm (4 * M ^ 2 + 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h8 : a ^ 2 * (x ^ 2 + y ^ 2) ≤ 1 :=
      (mul_le_mul h7 h6 (by positivity) zero_le_one).trans_eq (one_mul 1)
    nlinarith [sq_nonneg (p + a * x), sq_nonneg (q + a * y)]
  exact ⟨η, hη, hη0, hη1, hηW, hηd⟩

/-- The first norm on a disk in the two integrals of the gradient bound. -/
private lemma dbar_annH1_le {D : ℂ → ℂ} {η : ℂ → ℝ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hη1 : ∀ z, ‖z‖ ≤ r₁ → η z = planeW z)
    (iM : Integrable ((Metric.closedBall (0 : ℂ) r₂).indicator
      fun z => (planeW z * ‖D z‖) ^ 2)) (iY : Integrable fun z => η z ^ 2 * gradSq D z) :
    annH1 0 r₁ D ≤ ENNReal.ofReal ((∫ z, (Metric.closedBall (0 : ℂ) r₂).indicator
      (fun z => (planeW z * ‖D z‖) ^ 2) z) + ∫ z, η z ^ 2 * gradSq D z) := by
  have hs : MeasurableSet {z : ℂ | 0 ≤ ‖z‖ ∧ ‖z‖ ≤ r₁} :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  rw [← integral_add' iM iY, ofReal_integral_eq_lintegral_ofReal (iM.add iY)
    (Filter.Eventually.of_forall fun z => add_nonneg
      (Set.indicator_nonneg (fun _ _ => sq_nonneg _) z)
        (mul_nonneg (sq_nonneg _) (dbar_gradSq_nonneg _ _)))]
  rw [annH1]
  refine le_trans ?_ (setLIntegral_le_lintegral {z : ℂ | 0 ≤ ‖z‖ ∧ ‖z‖ ≤ r₁} _)
  refine setLIntegral_mono' hs fun z hz => ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : z ∈ Metric.closedBall (0 : ℂ) r₂ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.2.trans hr
  rw [Pi.add_apply, Set.indicator_of_mem h1, hη1 z hz.2]
  ring

private lemma dbar_final_bound {c m y t U : ℝ} (hc0 : 0 ≤ c) (hU : 1 ≤ U) (ht : 0 ≤ t)
    (hm : m ≤ (4 * (1 + 400 * U) * t) ^ 2)
    (hY : y ≤ 72 * t ^ 2 + 3 * (1 + 10 * c) * (4 * (1 + 400 * U) * t) ^ 2) :
    m + y ≤ (1604 * (5 + 30 * c) * U ^ (1 : ℝ) * t) ^ 2 := by
  rw [Real.rpow_one]
  have h1 : 4 * (1 + 400 * U) * t ≤ 1604 * U * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : t ^ 2 ≤ (1604 * U * t) ^ 2 :=
    pow_le_pow_left₀ ht (le_mul_of_one_le_left ht (by linarith)) 2
  have h4 : t ^ 2 * 1604 ^ 2 ≤ (1604 * U * t) ^ 2 := by
    have : t ^ 2 * 1 ≤ t ^ 2 * U ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hU) (sq_nonneg t)
    linarith
  set X := (1604 * U * t) ^ 2 with hX
  have h5 : m + y ≤
      (5 + 30 * c) * X := by
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * (1 + 10 * c) by positivity)
    have h7 := sq_nonneg t
    linarith
  have h8 : (1604 * (5 + 30 * c) * U * t) ^ 2 = (5 + 30 * c) ^ 2 * X := by rw [hX]; ring
  rw [h8]
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith

/-- The corrector of §27.3 [sub:modes-3]: `F` differs from a harmonic function on the disk `350 U`
by a function with first norm `U^ℓ` times the dual norm of `Δ F`. -/
theorem harm_correct : ∃ C ℓ : ℝ, 0 < C ∧ 0 ≤ ℓ ∧ ∀ U t : ℝ, 1 ≤ U → ∀ F : ℂ → ℂ,
    (∃ k, LipschitzWith k F) → (∀ z, 2 * U + 1 < ‖z‖ → F z = 0) → PlaneDualLe 1 (helmPair 0 F) t →
    ∃ G : ℂ → ℂ, HarmonicOnNhd G (Metric.closedBall 0 (350 * U)) ∧
      annH1 0 (350 * U) (fun z => F z - G z) ≤ ENNReal.ofReal ((C * U ^ ℓ * t) ^ 2) := by
  obtain ⟨c, hc0, hcut⟩ := dbar_cutoff
  refine ⟨1604 * (5 + 30 * c), 1, by positivity, zero_le_one, fun U t hU F hFL h0 h => ?_⟩
  obtain ⟨K, hF⟩ := hFL
  have hU0 : 0 < U := by linarith
  have ht := h.1
  obtain ⟨T, hT, hT1, hT2⟩ := dbar_corrector hF h0 (show 1 ≤ 400 * U by linarith) h
  have hTl : LocallyIntegrable fun z => (((planeW z)⁻¹ : ℝ) : ℂ) * T z :=
    (hT.locallyIntegrable (by norm_num)).continuous_mul dbar_pW_inv_cont
  have hFl : LocallyIntegrable F := hF.continuous.locallyIntegrable
  obtain ⟨G, hG, hG1, hG2⟩ := dbar_weyl (R := 400 * U) (hFl.sub hTl) fun v h1 h2 h3 => by
    have hv : v ∈ dbar_tests (400 * U) := ⟨h1, h2, h3⟩
    have hl := dbar_lap_mem hv
    have i1 : Integrable fun z => F z * dbar_lap v z :=
      (hF.continuous.mul hl.1.continuous).integrable_of_hasCompactSupport hl.2.1.mul_left
    have i2 : Integrable fun z => ((((planeW z)⁻¹ : ℝ) : ℂ) * T z) * dbar_lap v z := by
      have : Integrable fun z => T z * ((((planeW z)⁻¹ : ℝ) : ℂ) * dbar_lap v z) :=
        hT.integrable_mul (dbar_test_memLp hl)
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only; ring
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub i1 i2, hT1 v hv, sub_self]
  refine ⟨G, fun z hz => dbar_harmonicAt_of_lap hG ?_, ?_⟩
  · have : ‖z‖ ≤ 350 * U := by simpa using hz
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖z‖ < 400 * U - 1 by linarith)] with w hw using hG1 w hw
  obtain ⟨η, hη, hη0, hη1, hηW, hηd⟩ := hcut U hU
  have hm : ∫ z, (Metric.closedBall (0 : ℂ) (360 * U)).indicator
      (fun z => (planeW z * ‖F z - G z‖) ^ 2) z ≤ (4 * (1 + 400 * U) * t) ^ 2 := by
    refine le_trans ?_ hT2
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) z) hT.norm.integrable_sq ?_
    filter_upwards [hG2] with z hz
    by_cases hzr : z ∈ Metric.closedBall (0 : ℂ) (360 * U)
    · rw [Set.indicator_of_mem hzr]
      have h1 : ‖z‖ ≤ 360 * U := by simpa using hzr
      have h2 : F z - G z = (((planeW z)⁻¹ : ℝ) : ℂ) * T z := by
        rw [← hz (by linarith), Pi.sub_apply, sub_sub_cancel]
      rw [h2, dbar_norm_inv_mul, mul_inv_cancel_left₀ (dbar_pW_pos z).ne']
    · rw [Set.indicator_of_notMem hzr]; positivity
  obtain ⟨iM, iY, hY⟩ :=
    dbar_cacc hF h0 h hG (r := 360 * U) (fun z hz => hG1 z (by linarith)) hη hη0 hηW hc0 hηd hm
  exact (dbar_annH1_le (by linarith) hη1 iM iY).trans
    (ENNReal.ofReal_le_ofReal (dbar_final_bound hc0 hU ht hm hY))

/-! ### Fourier series on circles -/

/-- The unnormalized power of angular order `l`. -/
def dbar_mode (l : ℤ) (z : ℂ) : ℂ := (if 0 ≤ l then z else star z) ^ l.natAbs

private lemma dbar_md_norm (l : ℤ) (z : ℂ) : ‖dbar_mode l z‖ = ‖z‖ ^ l.natAbs := by
  unfold dbar_mode; split_ifs <;> simp

private lemma dbar_int_exp (n : ℤ) : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
    Complex.exp (n * θ * Complex.I) =
    if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h; simp [two_mul]
  · have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp (n * θ * Complex.I) = Complex.exp (n * Complex.I * θ) :=
      fun θ => by ring_nf
    simp only [e]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩

private lemma dbar_norm_exp_int (l : ℤ) (θ : ℝ) : ‖Complex.exp (l * θ * Complex.I)‖ = 1 := by
  rw [show (l : ℂ) * θ * Complex.I = ((l * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The Parseval identity for an absolutely convergent Fourier series. -/
private lemma dbar_parseval {b : ℤ → ℂ} (hb : Summable fun l => ‖b l‖) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (‖∑' l, b l * Complex.exp (l * θ * Complex.I)‖ ^ 2) =
        ∑' l, ENNReal.ofReal (2 * Real.pi * ‖b l‖ ^ 2) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let S : ℝ → ℂ := fun θ => ∑' l, b l * Complex.exp (l * θ * Complex.I)
  have hn (l : ℤ) (θ : ℝ) : ‖b l * Complex.exp (l * θ * Complex.I)‖ = ‖b l‖ := by
    rw [norm_mul, dbar_norm_exp_int, mul_one]
  have hSc : Continuous S := continuous_tsum (fun l => by fun_prop) hb fun l θ => (hn l θ).le
  have hSB (θ : ℝ) : ‖S θ‖ ≤ ∑' l, ‖b l‖ := tsum_of_norm_bounded hb.hasSum fun l => (hn l θ).le
  have hB : 0 ≤ ∑' l, ‖b l‖ := tsum_nonneg fun l => norm_nonneg _
  have int {f : ℝ → ℂ} (hf : Continuous f) {B : ℝ} (h : ∀ θ, ‖f θ‖ ≤ B) : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall h)
  -- the coefficients of the series
  have coef (k : ℤ) : ∫ θ, S θ * Complex.exp ((-k : ℤ) * θ * Complex.I) ∂μ = 2 * Real.pi * b k := by
    have h1 := hasSum_integral_of_summable_integral_norm (μ := μ)
      (F := fun (l : ℤ) (θ : ℝ) => b l * Complex.exp (l * θ * Complex.I) *
        Complex.exp ((-k : ℤ) * θ * Complex.I))
      (fun l => int (B := ‖b l‖) (by fun_prop) fun θ => by
        rw [norm_mul, hn, dbar_norm_exp_int, mul_one]) (by
        simp only [norm_mul, dbar_norm_exp_int, mul_one, integral_const, smul_eq_mul]
        exact hb.mul_left _)
    have h2 (l : ℤ) : ∫ θ, b l * Complex.exp (l * θ * Complex.I) *
        Complex.exp ((-k : ℤ) * θ * Complex.I) ∂μ = if l = k then 2 * Real.pi * b k else 0 := by
      have e (θ : ℝ) : b l * Complex.exp (l * θ * Complex.I) *
          Complex.exp ((-k : ℤ) * θ * Complex.I) =
            b l * Complex.exp ((l - k : ℤ) * θ * Complex.I) := by
        rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
      simp only [e]
      rw [integral_const_mul, dbar_int_exp]
      by_cases h : l = k
      · simp [h]; ring
      · simp [h, sub_eq_zero]
    simp only [h2, tsum_mul_right] at h1
    exact (h1.unique (hasSum_ite_eq k _))
  have key : HasSum (fun l => 2 * Real.pi * ‖b l‖ ^ 2) (∫ θ, ‖S θ‖ ^ 2 ∂μ) := by
    have h1 := hasSum_integral_of_summable_integral_norm (μ := μ)
      (F := fun (l : ℤ) (θ : ℝ) => b l * Complex.exp (l * θ * Complex.I) * star (S θ))
      (fun l => int (B := ‖b l‖ * ∑' l, ‖b l‖) (by fun_prop) fun θ => by
        rw [norm_mul, hn, norm_star]
        exact mul_le_mul_of_nonneg_left (hSB θ) (norm_nonneg _)) (by
        refine Summable.of_nonneg_of_le (fun l => integral_nonneg fun θ => norm_nonneg _)
          (fun l => ?_) (hb.mul_right (μ.real Set.univ * ∑' l, ‖b l‖))
        have : ∫ θ, ‖b l * Complex.exp (l * θ * Complex.I) * star (S θ)‖ ∂μ ≤
            ∫ _, ‖b l‖ * ∑' l, ‖b l‖ ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun θ => ?_)
          simp only
          rw [norm_mul, hn, norm_star]
          exact mul_le_mul_of_nonneg_left (hSB θ) (norm_nonneg _)
        refine this.trans_eq ?_
        rw [integral_const, smul_eq_mul]; ring)
    have h2 (l : ℤ) : ∫ θ, b l * Complex.exp (l * θ * Complex.I) * star (S θ) ∂μ =
        ((2 * Real.pi * ‖b l‖ ^ 2 : ℝ) : ℂ) := by
      have e (θ : ℝ) : b l * Complex.exp (l * θ * Complex.I) * star (S θ) =
          b l * star (S θ * Complex.exp ((-l : ℤ) * θ * Complex.I)) := by
        rw [star_mul', Complex.star_def, ← Complex.exp_conj]
        simp; ring
      simp only [e]
      rw [integral_const_mul]
      have h3 : ∫ θ, star (S θ * Complex.exp ((-l : ℤ) * θ * Complex.I)) ∂μ =
          star (∫ θ, S θ * Complex.exp ((-l : ℤ) * θ * Complex.I) ∂μ) := integral_conj
      rw [h3, coef]
      have h4 := Complex.mul_conj (b l)
      rw [star_mul', Complex.star_def, mul_left_comm, h4,
        Complex.normSq_eq_norm_sq, map_mul, Complex.conj_ofReal, Complex.conj_ofNat]
      push_cast
      ring
    have h3 (θ : ℝ) : ∑' l, b l * Complex.exp (l * θ * Complex.I) * star (S θ) =
        ((‖S θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [tsum_mul_right, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h2, h3] at h1
    rw [integral_complex_ofReal] at h1
    exact Complex.hasSum_ofReal.1 h1
  have hi : Integrable (fun θ => ‖S θ‖ ^ 2) μ :=
    Integrable.of_bound (hSc.norm.pow 2).aestronglyMeasurable ((∑' l, ‖b l‖) ^ 2)
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSB θ) 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun θ => by positivity),
    ← key.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) key.summable]

/-! ### Series of harmonic powers -/

/-- The real linear map under the power in `dbar_mode`. -/
def dbar_base (l : ℤ) : ℂ →L[ℝ] ℂ :=
  if 0 ≤ l then ContinuousLinearMap.id ℝ ℂ else (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap

private lemma dbar_sg_apply (l : ℤ) (z : ℂ) : dbar_base l z = if 0 ≤ l then z else star z := by
  unfold dbar_base; split_ifs <;> simp

private lemma dbar_sg_norm (l : ℤ) (z : ℂ) : ‖dbar_base l z‖ = ‖z‖ := by
  rw [dbar_sg_apply]; split_ifs <;> simp

/-- The derivative of `dbar_mode l`. -/
def dbar_modeD (l : ℤ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((l.natAbs : ℂ) * dbar_base l z ^ (l.natAbs - 1)) • dbar_base l

private lemma dbar_md_hasFDerivAt (l : ℤ) (z : ℂ) :
    HasFDerivAt (dbar_mode l) (dbar_modeD l z) z := by
  have h := ((dbar_base l).hasFDerivAt (x := z)).pow l.natAbs
  have e : dbar_mode l = fun w => dbar_base l w ^ l.natAbs := by funext w; rw
    [dbar_mode, dbar_sg_apply]
  rw [e]
  refine h.congr_fderiv ?_
  ext v
  simp [dbar_modeD]

private lemma dbar_dmd_norm (l : ℤ) (z : ℂ) : ‖dbar_modeD l z‖ ≤ l.natAbs *
    ‖z‖ ^ (l.natAbs - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dbar_modeD, smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, dbar_sg_norm, dbar_sg_norm,
    Complex.norm_natCast]

private lemma dbar_pow_deriv_le {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (n : ℕ) :
    δ * (n * ρ ^ (n - 1)) ≤ (ρ + δ) ^ n := by
  rcases n with _ | k
  · simp
  have h (k : ℕ) : ρ ^ k * (ρ + (k + 1) * δ) ≤ (ρ + δ) ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ ρ + δ by positivity)
      have h2 : 0 ≤ ρ ^ k * ((k + 1) * δ ^ 2) := by positivity
      calc ρ ^ (k + 1) * (ρ + ((k + 1 : ℕ) + 1) * δ) =
            (ρ + δ) * (ρ ^ k * (ρ + (k + 1) * δ)) - ρ ^ k * ((k + 1) * δ ^ 2) := by
              push_cast; ring
        _ ≤ (ρ + δ) * (ρ + δ) ^ (k + 1) := by linarith
        _ = _ := by ring
  have h3 : 0 ≤ ρ ^ k * ρ := by positivity
  calc δ * ((k + 1 : ℕ) * ρ ^ (k + 1 - 1)) = ρ ^ k * ((k + 1) * δ) := by
        rw [Nat.add_sub_cancel]; push_cast; ring
    _ ≤ ρ ^ k * (ρ + (k + 1) * δ) := by linarith
    _ ≤ _ := h k

/-- `F` is the sum of the series of harmonic powers with coefficients `b` on the open disk of
radius `R`. -/
structure dbar_series (b : ℤ → ℂ) (R : ℝ) (F : ℂ → ℂ) : Prop where
  /-- The series converges absolutely on smaller disks. -/
  summ : ∀ ρ, 0 ≤ ρ → ρ < R → Summable fun l => ‖b l‖ * ρ ^ l.natAbs
  /-- The function is the sum of the series on the disk. -/
  eq : ∀ z, ‖z‖ < R → F z = ∑' l, b l * dbar_mode l z

private lemma dbar_series.hasFDerivAt {b : ℤ → ℂ} {R : ℝ} {F : ℂ → ℂ}
    (h : dbar_series b R F) {z : ℂ}
    (hz : ‖z‖ < R) : Summable (fun l => b l • dbar_modeD l z) ∧ HasFDerivAt F
      (∑' l, b l • dbar_modeD l z) z := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hz
  obtain ⟨ρ', h3, h4⟩ := exists_between h2
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans h1.le
  have hs := (h.summ ρ' (hρ.trans h3.le) h4).mul_left (ρ' - ρ)⁻¹
  have hd : 0 < ρ' - ρ := by linarith
  have hu {w : ℂ} (hw : ‖w‖ < ρ) (l : ℤ) : ‖b l • dbar_modeD l w‖ ≤
      (ρ' - ρ)⁻¹ * (‖b l‖ * ρ' ^ l.natAbs) := by
    rw [norm_smul]
    have h5 := dbar_pow_deriv_le hρ hd.le l.natAbs
    rw [add_sub_cancel] at h5
    have h6 : ‖dbar_modeD l w‖ ≤ (ρ' - ρ)⁻¹ * ρ' ^ l.natAbs := by
      rw [le_inv_mul_iff₀ hd]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hd.le) h5
      refine (dbar_dmd_norm l w).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) hw.le _
    calc _ ≤ ‖b l‖ * ((ρ' - ρ)⁻¹ * ρ' ^ l.natAbs) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = _ := by ring
  have hz' : z ∈ Metric.ball (0 : ℂ) ρ := by simpa using h1
  refine ⟨Summable.of_norm_bounded hs fun l => hu h1 l, ?_⟩
  have h7 := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (f := fun l w => b l * dbar_mode l w)
    (f' := fun l w => b l • dbar_modeD l w) hs Metric.isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected (fun l w _ => (dbar_md_hasFDerivAt l w).const_mul (b l))
    (fun l w hw => hu (by simpa using hw) l) hz' (by
      refine Summable.of_norm ?_
      simp only [norm_mul, dbar_md_norm]
      exact h.summ _ (norm_nonneg _) hz) hz'
  refine h7.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z‖ < R from hz)]
    with w hw using h.eq w hw

private lemma dbar_dmd_hol (l : ℤ) (z : ℂ) :
    (dbar_modeD l z 1 - Complex.I * dbar_modeD l z Complex.I) / 2 =
      if 0 < l then (l.natAbs : ℂ) * z ^ (l.natAbs - 1) else 0 := by
  simp only [dbar_modeD, smul_apply, smul_eq_mul, dbar_sg_apply]
  rcases lt_trichotomy l 0 with h | h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h),
      ite_eq_right (not_le.2 h)]
    simp only [star_one, show star Complex.I = -Complex.I from Complex.conj_I]
    linear_combination ((l.natAbs : ℂ) * star z ^ (l.natAbs - 1) / 2) * Complex.I_mul_I
  · subst h; simp
  · rw [ite_eq_left h, ite_eq_left h.le, ite_eq_left h.le, ite_eq_left h.le]
    linear_combination (-(l.natAbs : ℂ) * z ^ (l.natAbs - 1) / 2) * Complex.I_mul_I

private lemma dbar_dmd_anti (l : ℤ) (z : ℂ) : (dbar_modeD l z 1 + Complex.I *
    dbar_modeD l z Complex.I) / 2 =
    if l < 0 then (l.natAbs : ℂ) * star z ^ (l.natAbs - 1) else 0 := by
  simp only [dbar_modeD, smul_apply, smul_eq_mul, dbar_sg_apply]
  rcases lt_trichotomy l 0 with h | h | h
  · rw [ite_eq_left h, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h),
      ite_eq_right (not_le.2 h)]
    simp only [star_one, show star Complex.I = -Complex.I from Complex.conj_I]
    linear_combination (-(l.natAbs : ℂ) * star z ^ (l.natAbs - 1) / 2) * Complex.I_mul_I
  · subst h; simp
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h.le, ite_eq_left h.le, ite_eq_left h.le]
    linear_combination ((l.natAbs : ℂ) * z ^ (l.natAbs - 1) / 2) * Complex.I_mul_I

private lemma dbar_series.hol {b : ℤ → ℂ} {R : ℝ} {F : ℂ → ℂ} (h : dbar_series b R F) {z : ℂ}
    (hz : ‖z‖ < R) : Summable (fun l => ‖b l‖ * ‖dbar_modeD l z‖) ∧
      dhol F z = ∑' l, b l * (if 0 < l then (l.natAbs : ℂ) * z ^ (l.natAbs - 1) else 0) ∧
      dbar F z = ∑' l, b l * (if l < 0 then (l.natAbs : ℂ) * star z ^ (l.natAbs - 1) else 0) := by
  obtain ⟨h1, h2⟩ := h.hasFDerivAt hz
  have e (e : ℂ) : HasSum (fun l => b l * dbar_modeD l z e) (fderiv ℝ F z e) := by
    rw [h2.fderiv]
    exact h1.hasSum.mapL (ContinuousLinearMap.apply ℝ ℂ e)
  have a := (((e 1).sub ((e Complex.I).mul_left Complex.I)).div_const 2).tsum_eq
  have b := (((e 1).add ((e Complex.I).mul_left Complex.I)).div_const 2).tsum_eq
  refine ⟨by simpa only [norm_smul] using h1.norm, ?_, ?_⟩
  · rw [dhol, ← a]
    refine tsum_congr fun l => ?_
    rw [← dbar_dmd_hol]; ring
  · rw [dbar, ← b]
    refine tsum_congr fun l => ?_
    rw [← dbar_dmd_anti]; ring

/-- The radial density of the mode of order `n` in the first norm. -/
def dbar_dens (n : ℕ) (r : ℝ) : ℝ := r ^ (2 * n) + 2 * (n : ℝ) ^ 2 * r ^ (2 * (n - 1))

private lemma dbar_qd_nonneg (n : ℕ) (r : ℝ) : 0 ≤ dbar_dens n r := by
  unfold dbar_dens
  rw [pow_mul, pow_mul]
  positivity

private lemma dbar_pow_exp (r θ : ℝ) (n : ℕ) : ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n =
    r ^ n * Complex.exp (n * θ * Complex.I) := by
  rw [mul_pow, ← Complex.exp_natCast_mul]; ring_nf

private lemma dbar_star_exp (r θ : ℝ) : star ((r : ℂ) * Complex.exp (θ * Complex.I)) =
    (r : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I) := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  simp

/-- The integral of the first norm density over a circle. -/
private lemma dbar_series.circle {b : ℤ → ℂ} {R : ℝ} {F : ℂ → ℂ} (h : dbar_series b R F) {r : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖F (r * Complex.exp (θ * Complex.I))‖ ^ 2 +
      gradSq F (r * Complex.exp (θ * Complex.I))) =
        ∑' l, ENNReal.ofReal (2 * Real.pi * ‖b l‖ ^ 2 * dbar_dens l.natAbs r) := by
  have hn (θ : ℝ) : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  have hlt (θ : ℝ) : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ < R := by rwa [hn]
  have cast {l : ℤ} {n : ℕ} {m : ℤ} (h : (n : ℤ) = m + l) : (n : ℂ) = m + l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h
  let a₀ : ℤ → ℂ := fun l => b l * (r : ℂ) ^ l.natAbs
  let a₁ : ℤ → ℂ := fun l => if 0 < l then b l * (l.natAbs * (r : ℂ) ^ (l.natAbs - 1)) else 0
  let a₂ : ℤ → ℂ := fun l => if l < 0 then b l * (l.natAbs * (r : ℂ) ^ (l.natAbs - 1)) else 0
  have e₀ (θ : ℝ) : F (r * Complex.exp (θ * Complex.I)) =
      ∑' l, a₀ l * Complex.exp (l * θ * Complex.I) := by
    rw [h.eq _ (hlt θ)]
    refine tsum_congr fun l => ?_
    rw [mul_assoc, dbar_mode]
    congr 1
    split_ifs with hl
    · rw [dbar_pow_exp, cast (l := l) (m := 0) (by omega)]; simp
    · have h1 := congrArg (Int.cast : ℤ → ℂ) (show (l.natAbs : ℤ) = -l by omega)
      rw [Int.cast_neg, Int.cast_natCast] at h1
      rw [dbar_star_exp, dbar_pow_exp, h1]; push_cast; ring_nf
  have e₁ (θ : ℝ) : dhol F (r * Complex.exp (θ * Complex.I)) =
      Complex.exp (-(θ * Complex.I)) * ∑' l, a₁ l * Complex.exp (l * θ * Complex.I) := by
    rw [(h.hol (hlt θ)).2.1, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [a₁]
    split_ifs with hl
    · have h1 : ((l.natAbs - 1 : ℕ) : ℂ) = l - 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (show ((l.natAbs - 1 : ℕ) : ℤ) = l - 1 by omega)
      rw [dbar_pow_exp, h1, show ((l : ℂ) - 1) * θ * Complex.I = -(θ * Complex.I) + l * θ *
        Complex.I by
        ring, Complex.exp_add]
      ring
    · simp
  have e₂ (θ : ℝ) : dbar F (r * Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) * ∑' l, a₂ l * Complex.exp (l * θ * Complex.I) := by
    rw [(h.hol (hlt θ)).2.2, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [a₂]
    split_ifs with hl
    · have h1 : ((l.natAbs - 1 : ℕ) : ℂ) = -l - 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (show ((l.natAbs - 1 : ℕ) : ℤ) = -l - 1 by omega)
      rw [dbar_star_exp, dbar_pow_exp, h1, show (-(l : ℂ) - 1) * ((-θ : ℝ) : ℂ) * Complex.I =
        θ * Complex.I + l * θ * Complex.I by push_cast; ring, Complex.exp_add]
      ring
    · simp
  have s₀ : Summable fun l => ‖a₀ l‖ := by
    refine (h.summ r hr hrR).congr fun l => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  have sd : Summable fun l => ‖b l‖ * (l.natAbs * r ^ (l.natAbs - 1)) := by
    refine (h.hol (z := r) (by rwa [Complex.norm_real, Real.norm_of_nonneg hr])).1.congr
      fun l => ?_
    congr 1
    refine le_antisymm ((dbar_dmd_norm l r).trans_eq
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr])) ?_
    have h1 := (dbar_modeD l r).le_opNorm 1
    rw [norm_one, mul_one, dbar_modeD, smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow,
      dbar_sg_norm,
      dbar_sg_norm, Complex.norm_natCast, norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr] at h1
    exact h1
  have n₁ (l : ℤ) : ‖a₁ l‖ = if 0 < l then ‖b l‖ * (l.natAbs * r ^ (l.natAbs - 1)) else 0 := by
    simp only [a₁]
    split_ifs
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr,
        Complex.norm_natCast]
    · simp
  have n₂ (l : ℤ) : ‖a₂ l‖ = if l < 0 then ‖b l‖ * (l.natAbs * r ^ (l.natAbs - 1)) else 0 := by
    simp only [a₂]
    split_ifs
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr,
        Complex.norm_natCast]
    · simp
  have s₁ : Summable fun l => ‖a₁ l‖ :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => by
      rw [n₁]; split_ifs
      · exact le_rfl
      · positivity) sd
  have s₂ : Summable fun l => ‖a₂ l‖ :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => by
      rw [n₂]; split_ifs
      · exact le_rfl
      · positivity) sd
  let S : (ℤ → ℂ) → ℝ → ℂ := fun a θ => ∑' l, a l * Complex.exp (l * θ * Complex.I)
  have hSm {a : ℤ → ℂ} (ha : Summable fun l => ‖a l‖) : Measurable (S a) :=
    (continuous_tsum (fun l => by fun_prop) ha fun l θ => by
      rw [norm_mul, dbar_norm_exp_int, mul_one]).measurable
  have hE (θ : ℝ) : ENNReal.ofReal (‖F (r * Complex.exp (θ * Complex.I))‖ ^ 2 +
      gradSq F (r * Complex.exp (θ * Complex.I))) = ENNReal.ofReal (‖S a₀ θ‖ ^ 2) +
        (2 * ENNReal.ofReal (‖S a₁ θ‖ ^ 2) + 2 * ENNReal.ofReal (‖S a₂ θ‖ ^ 2)) := by
    have h1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [dbar_gradSq_eq, e₀, e₁, e₂, norm_mul, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul,
      one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
      ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  simp only [hE]
  have m₀ : Measurable fun θ => ENNReal.ofReal (‖S a₀ θ‖ ^ 2) :=
    ((hSm s₀).norm.pow_const 2).ennreal_ofReal
  have m₁ : Measurable fun θ => ENNReal.ofReal (‖S a₁ θ‖ ^ 2) :=
    ((hSm s₁).norm.pow_const 2).ennreal_ofReal
  have m₂ : Measurable fun θ => ENNReal.ofReal (‖S a₂ θ‖ ^ 2) :=
    ((hSm s₂).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_add_left m₀, lintegral_add_left (m₁.const_mul 2), lintegral_const_mul 2 m₁,
    lintegral_const_mul 2 m₂, dbar_parseval s₀, dbar_parseval s₁, dbar_parseval s₂,
      ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
  refine tsum_congr fun l => ?_
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  have n₀ : ‖a₀ l‖ = ‖b l‖ * r ^ l.natAbs := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [h2, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul two_pos.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), n₀, n₁, n₂, dbar_dens]
  congr 1
  rcases lt_trichotomy l 0 with hl | hl | hl
  · rw [ite_eq_right (not_lt.2 hl.le), ite_eq_left hl]; ring
  · subst hl; simp
  · rw [ite_eq_right (not_lt.2 hl.le), ite_eq_left hl]; ring

/-! ### Integrals over annuli -/

/-- The radial density of the mode of order `n` with the weight. -/
def dbar_radial (n : ℕ) (r : ℝ) : ℝ := r * Real.exp (-Real.sqrt (1 + r ^ 2)) ^ 2 * dbar_dens n r

private lemma dbar_rd_cont (n : ℕ) : Continuous (dbar_radial n) := by
  unfold dbar_radial dbar_dens; fun_prop

/-- The squared first norm on a radial set as a sum over the modes. -/
private lemma dbar_energy {b : ℤ → ℂ} {F : ℂ → ℂ} {I : Set ℝ} (hI : MeasurableSet I)
    (hS : ∀ r ∈ I, ∃ R, r < R ∧ dbar_series b R F) :
    ∫⁻ z in {z : ℂ | ‖z‖ ∈ I}, ENNReal.ofReal (planeW z ^ 2 * (‖F z‖ ^ 2 + gradSq F z)) =
      ∑' l, ENNReal.ofReal (2 * Real.pi * ‖b l‖ ^ 2) *
        ∫⁻ r in Set.Ioi 0 ∩ I, ENNReal.ofReal (dbar_radial l.natAbs r) := by
  classical
  have hA : MeasurableSet {z : ℂ | ‖z‖ ∈ I} := measurable_norm hI
  set A := {z : ℂ | ‖z‖ ∈ I} with hAd
  have hFc : ContinuousOn F A := fun z hz => by
    obtain ⟨R, h1, h2⟩ := hS _ hz
    exact (h2.hasFDerivAt h1).2.continuousAt.continuousWithinAt
  have hFm : Measurable (A.piecewise F fun _ => 0) :=
    hFc.measurable_piecewise continuousOn_const hA
  let f : ℂ → ENNReal := A.indicator fun z =>
    ENNReal.ofReal (planeW z ^ 2 * (‖F z‖ ^ 2 + gradSq F z))
  have hf : Measurable f := by
    have e : f = A.indicator fun z => ENNReal.ofReal (planeW z ^ 2 *
        (‖A.piecewise F (fun _ => 0) z‖ ^ 2 + gradSq F z)) := by
      refine Set.indicator_congr fun z hz => ?_
      rw [Set.piecewise_eq_of_mem _ _ _ hz]
    rw [e]
    exact ((dbar_pW_cont.measurable.pow_const 2).mul ((hFm.norm.pow_const 2).add
      (dbar_measurable_gradSq F))).ennreal_ofReal.indicator hA
  have hpol (p : ℝ × ℝ) : Complex.polarCoord.symm p = p.1 * Complex.exp (p.2 * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  rw [← lintegral_indicator hA, ← Complex.lintegral_comp_polarCoord_symm]
  simp only [hpol]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  swap
  · refine Measurable.aemeasurable ?_
    refine (measurable_fst.ennreal_ofReal).smul (hf.comp ?_)
    exact Continuous.measurable (by fun_prop)
  have inner {r : ℝ} (hr : 0 < r) :
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r • f (r * Complex.exp (θ * Complex.I)) =
        I.indicator (fun r => ∑' l, ENNReal.ofReal (2 * Real.pi * ‖b l‖ ^ 2) *
          ENNReal.ofReal (dbar_radial l.natAbs r)) r := by
    have hn (θ : ℝ) : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    by_cases hrI : r ∈ I
    · obtain ⟨R, h1, h2⟩ := hS r hrI
      have e (θ : ℝ) : ENNReal.ofReal r • f (r * Complex.exp (θ * Complex.I)) =
          ENNReal.ofReal (r * Real.exp (-Real.sqrt (1 + r ^ 2)) ^ 2) *
            ENNReal.ofReal (‖F (r * Complex.exp (θ * Complex.I))‖ ^ 2 +
              gradSq F (r * Complex.exp (θ * Complex.I))) := by
        have hm : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ A := by
          rw [hAd, Set.mem_ofPred_eq, hn]; exact hrI
        simp only [f]
        rw [Set.indicator_of_mem hm, planeW, hn, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hr.le, mul_assoc]
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2.circle hr.le h1,
        Set.indicator_of_mem hrI, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun l => ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), dbar_radial]
      congr 1; ring
    · have e (θ : ℝ) : ENNReal.ofReal r • f (r * Complex.exp (θ * Complex.I)) = 0 := by
        have hm : (r : ℂ) * Complex.exp (θ * Complex.I) ∉ A := by
          rw [hAd, Set.mem_ofPred_eq, hn]; exact hrI
        simp only [f]
        rw [Set.indicator_of_notMem hm, smul_zero]
      simp only [e, lintegral_zero]
      rw [Set.indicator_of_notMem hrI]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr => inner hr, lintegral_indicator hI,
    Measure.restrict_restrict hI, Set.inter_comm]
  have hm (l : ℤ) : Measurable fun r => ENNReal.ofReal (dbar_radial l.natAbs r) :=
    (dbar_rd_cont _).measurable.ennreal_ofReal
  rw [lintegral_tsum fun l => ((hm l).const_mul _).aemeasurable]
  exact tsum_congr fun l => lintegral_const_mul _ (hm l)

/-! ### Radial comparisons -/

private lemma dbar_lower_int {f : ℝ → ℝ} {S : Set ℝ} {a c : ℝ} (hS : Set.Ioc (a - c) a ⊆ S) {m : ℝ}
    (hm : ∀ r ∈ Set.Ioc (a - c) a, m ≤ f r) :
    ENNReal.ofReal m * ENNReal.ofReal c ≤ ∫⁻ r in S, ENNReal.ofReal (f r) := by
  calc _ = ∫⁻ _ in Set.Ioc (a - c) a, ENNReal.ofReal m := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_sub_cancel]
    _ ≤ ∫⁻ r in Set.Ioc (a - c) a, ENNReal.ofReal (f r) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal (hm r hr)
    _ ≤ _ := lintegral_mono_set hS

private lemma dbar_sqrt_le_one_add {r : ℝ} (hr : 0 ≤ r) : Real.sqrt (1 + r ^ 2) ≤ 1 + r :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

private lemma dbar_four_ninth (k : ℕ) : (4 / 9 : ℝ) ^ (2 * k) ≤ Real.exp (-k) := by
  have h : (4 / 9 : ℝ) ^ 2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  calc _ = ((4 / 9 : ℝ) ^ 2) ^ k := pow_mul _ _ _
    _ ≤ Real.exp (-1) ^ k := pow_le_pow_left₀ (by positivity) h k
    _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

/-- The modes above `J` on the disk `4 U` and on the disk `10 U`. -/
private lemma dbar_tail_mode {U : ℝ} (hU : 1 ≤ U) {n : ℕ} (hn : 100 * U < n) :
    ∫⁻ r in Set.Ioi 0 ∩ Set.Icc 0 (4 * U), ENNReal.ofReal (dbar_radial n r) ≤
      ENNReal.ofReal (4 * Real.exp (-(20 * U))) *
        ∫⁻ r in Set.Ioi 0 ∩ Set.Icc 0 (10 * U), ENNReal.ofReal (dbar_radial n r) := by
  have hU0 : 0 < U := by linarith
  have hq0 := dbar_qd_nonneg n (9 * U)
  have hq4 := dbar_qd_nonneg n (4 * U)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases n with _ | k
    · exact absurd hn (by push_cast; linarith)
    · exact ⟨k, rfl⟩
  push_cast at hn
  have q1 : dbar_dens (k + 1) (4 * U) ≤ (4 / 9) ^ (2 * k) * dbar_dens (k + 1) (9 * U) := by
    unfold dbar_dens
    rw [show 4 * U = 4 / 9 * (9 * U) by ring, mul_pow (4 / 9) (9 * U) (2 * (k + 1)),
      mul_pow (4 / 9) (9 * U) (2 * (k + 1 - 1)), Nat.add_sub_cancel]
    have h1 : (4 / 9 : ℝ) ^ (2 * (k + 1)) ≤ (4 / 9) ^ (2 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (9 * U) ^ (2 * (k + 1)) by positivity)
    linarith
  have up : ∫⁻ r in Set.Ioi 0 ∩ Set.Icc 0 (4 * U), ENNReal.ofReal (dbar_radial (k + 1) r) ≤
      ENNReal.ofReal (4 * U * dbar_dens (k + 1) (4 * U)) * ENNReal.ofReal (4 * U) := by
    calc _ ≤ ∫⁻ r in Set.Icc 0 (4 * U), ENNReal.ofReal (dbar_radial (k + 1) r) :=
          lintegral_mono_set Set.inter_subset_right
      _ ≤ ∫⁻ _ in Set.Icc 0 (4 * U), ENNReal.ofReal (4 * U * dbar_dens (k + 1) (4 * U)) := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.exp (-Real.sqrt (1 + r ^ 2)) ^ 2 ≤ 1 :=
            pow_le_one₀ (Real.exp_nonneg _)
              (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
          have h2 : dbar_dens (k + 1) r ≤ dbar_dens (k + 1) (4 * U) := by
            have h0 := hr.1
            have h3 := hr.2
            unfold dbar_dens; gcongr
          refine mul_le_mul ?_ h2 (dbar_qd_nonneg _ _) (by positivity)
          calc _ ≤ 4 * U * 1 := mul_le_mul hr.2 h1 (by positivity) (by positivity)
            _ = _ := mul_one _
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have low : ENNReal.ofReal (9 * U * Real.exp (-(1 + 10 * U)) ^ 2 * dbar_dens (k + 1) (9 * U)) *
      ENNReal.ofReal U ≤
        ∫⁻ r in Set.Ioi 0 ∩ Set.Icc 0 (10 * U), ENNReal.ofReal (dbar_radial (k + 1) r) := by
    refine dbar_lower_int (a := 10 * U) (fun r hr => ?_) fun r hr => ?_
    · have := hr.1
      exact ⟨show 0 < r by linarith, by linarith, hr.2⟩
    · have h1 : 9 * U ≤ r := by linarith [hr.1]
      have h0 : 0 ≤ r := by linarith
      have h2 : Real.exp (-(1 + 10 * U)) ≤ Real.exp (-Real.sqrt (1 + r ^ 2)) :=
        Real.exp_le_exp.2 (neg_le_neg ((dbar_sqrt_le_one_add h0).trans (by linarith [hr.2])))
      unfold dbar_radial dbar_dens
      gcongr
  refine up.trans (le_trans ?_ (mul_le_mul_right low _))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (4 / 9 : ℝ) ^ (2 * k) ≤ Real.exp (-(20 * U)) * Real.exp (-(1 + 10 * U)) ^ 2 := by
    refine (dbar_four_ninth k).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h2 := q1.trans (mul_le_mul_of_nonneg_right h1 hq0)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16 * U ^ 2 by positivity)
  have h4 : 0 ≤ U ^ 2 * (Real.exp (-(20 * U)) * Real.exp (-(1 + 10 * U)) ^ 2 *
    dbar_dens (k + 1) (9 * U)) := by positivity
  linarith

private lemma dbar_qd_scale {n : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (a ≤ r → r * dbar_dens n r ≤ (r / a) ^ (2 * n + 1) * (a * dbar_dens n a)) ∧
      (r ≤ a → (r / a) ^ (2 * n + 1) * (a * dbar_dens n a) ≤ r * dbar_dens n r) := by
  have hρ : 0 ≤ r / a := by positivity
  have e : r = r / a * a := by field_simp
  have key : r * dbar_dens n r = r / a * a * ((r / a) ^ (2 * n) * a ^ (2 * n) +
      2 * (n : ℝ) ^ 2 * ((r / a) ^ (2 * (n - 1)) * a ^ (2 * (n - 1)))) := by
    rw [dbar_dens, ← mul_pow, ← mul_pow, ← e]
  have key2 : (r / a) ^ (2 * n + 1) * (a * dbar_dens n a) = r / a * a *
    ((r / a) ^ (2 * n) * a ^ (2 * n) +
      2 * (n : ℝ) ^ 2 * ((r / a) ^ (2 * n) * a ^ (2 * (n - 1)))) := by
    rw [dbar_dens]; ring
  rw [key, key2]
  constructor <;> intro h
  · have : (r / a) ^ (2 * (n - 1)) ≤ (r / a) ^ (2 * n) :=
      pow_le_pow_right₀ ((one_le_div ha).2 h) (by omega)
    gcongr
  · have : (r / a) ^ (2 * n) ≤ (r / a) ^ (2 * (n - 1)) :=
      pow_le_pow_of_le_one hρ ((div_le_one ha).2 h) (by omega)
    gcongr

private lemma dbar_sqrt_growth {a r : ℝ} (ha : 300 ≤ a) (hr : a ≤ r) :
    17 / 20 * (r - a) ≤ Real.sqrt (1 + r ^ 2) - Real.sqrt (1 + a ^ 2) := by
  have h1 := dbar_sqrt_le_one_add (show 0 ≤ a by linarith)
  have h2 := dbar_sqrt_le_one_add (show 0 ≤ r by linarith)
  have h3 : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have h4 : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have h5 : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h6 : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  set x := Real.sqrt (1 + r ^ 2)
  set y := Real.sqrt (1 + a ^ 2)
  refine le_of_mul_le_mul_right ?_ (add_pos h6 h5)
  have h7 : (x - y) * (x + y) = (r - a) * (r + a) := by ring_nf; linarith
  rw [h7, mul_right_comm, mul_comm (r - a)]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  linarith

/-- The modes up to `J` outside the disk `4 U` and on the annulus from `4 U` to `300 U`. -/
private lemma dbar_kept_mode {U : ℝ} (hU : 1 ≤ U) {n : ℕ} (hn : (n : ℝ) ≤ 100 * U) :
    ∫⁻ r in Set.Ioi 0 ∩ Set.Ici (4 * U), ENNReal.ofReal (dbar_radial n r) ≤
      ENNReal.ofReal 5 *
        ∫⁻ r in Set.Ioi 0 ∩ Set.Icc (4 * U) (300 * U), ENNReal.ofReal (dbar_radial n r) := by
  set a := 300 * U with ha
  have ha1 : 300 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  set m := Real.exp (-Real.sqrt (1 + a ^ 2)) ^ 2 * (a * dbar_dens n a) with hm
  have hm0 : 0 ≤ m := by have := dbar_qd_nonneg n a; positivity
  have hna : (2 * n + 1 : ℝ) / a ≤ 7 / 10 := by
    rw [div_le_iff₀ ha0]; linarith
  have e0 (r : ℝ) : dbar_radial n r = Real.exp (-Real.sqrt (1 + r ^ 2)) ^ 2 *
      (r * dbar_dens n r) := by
    rw [dbar_radial]; ring
  have up : ∫⁻ r in Set.Ioi a, ENNReal.ofReal (dbar_radial n r) ≤ ENNReal.ofReal m := by
    calc _ ≤ ∫⁻ r in Set.Ioi a, ENNReal.ofReal (m * Real.exp a * Real.exp (-r)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr => ENNReal.ofReal_le_ofReal ?_
          have hr' : a < r := hr
          have h1 := (dbar_qd_scale (n := n) ha0 (ha0.le.trans hr'.le)).1 hr'.le
          have h2 : (r / a) ^ (2 * n + 1) ≤ Real.exp (7 / 10 * (r - a)) := by
            have h3 : r / a ≤ Real.exp ((r - a) / a) := by
              refine le_trans (le_of_eq ?_) (Real.add_one_le_exp ((r - a) / a))
              field_simp
              ring
            refine (pow_le_pow_left₀ (div_nonneg (ha0.le.trans hr'.le) ha0.le) h3 _).trans ?_
            rw [← Real.exp_natCast_mul]
            refine Real.exp_le_exp.2 ?_
            have h4 := mul_le_mul_of_nonneg_right hna (sub_nonneg.2 hr'.le)
            refine le_trans (le_of_eq ?_) h4
            push_cast; ring
          have h5 : Real.exp (-Real.sqrt (1 + r ^ 2)) ≤
              Real.exp (-Real.sqrt (1 + a ^ 2)) * Real.exp (-(17 / 20 * (r - a))) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith [dbar_sqrt_growth ha1 hr'.le])
          rw [e0]
          have hq := dbar_qd_nonneg n a
          calc _ ≤ (Real.exp (-Real.sqrt (1 + a ^ 2)) * Real.exp (-(17 / 20 * (r - a)))) ^ 2 *
                (Real.exp (7 / 10 * (r - a)) * (a * dbar_dens n a)) := by
                refine mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) h5 2)
                  (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
                  (mul_nonneg (by linarith) (dbar_qd_nonneg _ _)) (by positivity)
            _ = m * (Real.exp (-(17 / 20 * (r - a))) ^ 2 * Real.exp (7 / 10 * (r - a))) := by
                rw [hm]; ring
            _ = m * Real.exp a * Real.exp (-r) := by
                rw [← Real.exp_natCast_mul, ← Real.exp_add, mul_assoc m, ← Real.exp_add]
                congr 2; push_cast; ring
      _ = _ := by
          have hi : IntegrableOn (fun r => m * Real.exp a * Real.exp (-r)) (Set.Ioi a) :=
            (integrableOn_exp_neg_Ioi a).const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hi
            (Filter.Eventually.of_forall fun r => by positivity), integral_const_mul,
            integral_exp_neg_Ioi, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have low : ENNReal.ofReal (3 / 10 * m) * ENNReal.ofReal 1 ≤
      ∫⁻ r in Set.Ioi 0 ∩ Set.Icc (4 * U) a, ENNReal.ofReal (dbar_radial n r) := by
    refine dbar_lower_int (a := a) (fun r hr => ?_) fun r hr => ?_
    · have := hr.1
      exact ⟨show 0 < r by linarith, by linarith, hr.2⟩
    · have hr0 : 0 ≤ r := by linarith [hr.1]
      have h1 := (dbar_qd_scale (n := n) ha0 hr0).2 hr.2
      have h2 : 3 / 10 ≤ (r / a) ^ (2 * n + 1) := by
        have h3 := one_add_mul_le_pow (a := r / a - 1) (by
          have : 0 ≤ r / a := by positivity
          linarith) (2 * n + 1)
        rw [add_sub_cancel] at h3
        refine le_trans ?_ h3
        have h4 : -(1 / a) ≤ r / a - 1 := by
          rw [show r / a - 1 = (r - a) / a by field_simp, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [hr.1]) ha0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * n + 1 by positivity)
        have h6 : (2 * n + 1 : ℝ) * -(1 / a) = -((2 * n + 1 : ℝ) / a) := by ring
        push_cast
        linarith
      have h7 : Real.exp (-Real.sqrt (1 + a ^ 2)) ≤ Real.exp (-Real.sqrt (1 + r ^ 2)) := by
        have := hr.2
        gcongr
      have hq := dbar_qd_nonneg n a
      rw [e0]
      calc 3 / 10 * m = Real.exp (-Real.sqrt (1 + a ^ 2)) ^ 2 * (3 / 10 * (a * dbar_dens n a)) := by
            rw [hm]; ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) h7 2)
            ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1) (by positivity)
              (by positivity)
  have hsub : Set.Ioi 0 ∩ Set.Ici (4 * U) ⊆
      (Set.Ioi 0 ∩ Set.Icc (4 * U) a) ∪ Set.Ioi a := fun r hr => by
    by_cases h : r ≤ a
    · exact Or.inl ⟨hr.1, hr.2, h⟩
    · exact Or.inr (not_le.1 h)
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  have h8 : ENNReal.ofReal m ≤ ENNReal.ofReal 4 *
      ∫⁻ r in Set.Ioi 0 ∩ Set.Icc (4 * U) a, ENNReal.ofReal (dbar_radial n r) := by
    refine le_trans ?_ (mul_le_mul_right low _)
    rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (add_le_add le_rfl (up.trans h8)).trans (le_of_eq ?_)
  rw [show (5 : ℝ) = 1 + 4 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), add_mul,
    ENNReal.ofReal_one, one_mul]

/-! ### The expansion of a harmonic function -/

/-- An analytic function on a disk is the sum of its Taylor series. -/
private lemma dbar_taylor {f : ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) :
    ∃ α : ℕ → ℂ, ∀ z, ‖z‖ < R → HasSum (fun n => α n * z ^ n) (f z) := by
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0, fun z hz => ?_⟩
  have h := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn (z := z) (by simpa using hz)
  refine h.congr_fun fun n => ?_
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Extension by zero of a series over the natural numbers. -/
private lemma dbar_hasSum_ext {g : ℤ → ℂ} {a : ℂ} (P : ℤ → Prop) [DecidablePred P] (ι : ℕ → ℤ)
    (hι : Function.Injective ι) (hP : ∀ l, P l ↔ l ∈ Set.range ι)
    (h : HasSum (fun n => g (ι n)) a) :
    HasSum (fun l => if P l then g l else 0) a := by
  refine (hι.hasSum_iff fun l hl => ite_eq_right fun h1 => hl ((hP l).1 h1)).1 ?_
  refine h.congr_fun fun n => ?_
  simp only [Function.comp_apply]
  rw [ite_eq_left ((hP _).2 ⟨n, rfl⟩)]

/-- A harmonic function on a disk is a series of harmonic powers. -/
private lemma dbar_expansion {G : ℂ → ℂ} {R : ℝ} (hG : HarmonicOnNhd G (Metric.ball 0 R)) :
    ∃ b : ℤ → ℂ, dbar_series b R G := by
  obtain ⟨f₁, h1, e1⟩ := (hG.comp_CLM Complex.reCLM).exists_analyticOnNhd_ball_re_eq
  obtain ⟨f₂, h2, e2⟩ := (hG.comp_CLM Complex.imCLM).exists_analyticOnNhd_ball_re_eq
  obtain ⟨α, hα⟩ := dbar_taylor h1
  obtain ⟨β, hβ⟩ := dbar_taylor h2
  let p : ℕ → ℂ := fun n => (α n + Complex.I * β n) / 2
  let q : ℕ → ℂ := fun n => (star (α n) + Complex.I * star (β n)) / 2
  let b : ℤ → ℂ := fun l => (if 0 ≤ l then p l.natAbs else 0) + if l ≤ 0 then q l.natAbs else 0
  have key (z : ℂ) (hz : ‖z‖ < R) : HasSum (fun l => b l * dbar_mode l z) (G z) := by
    have s1 : HasSum (fun n => p n * z ^ n) ((f₁ z + Complex.I * f₂ z) / 2) := by
      refine (((hα z hz).add ((hβ z hz).mul_left Complex.I)).div_const 2).congr_fun fun n => ?_
      simp only [p]; ring
    have s2 : HasSum (fun n => q n * star z ^ n) ((star (f₁ z) + Complex.I * star (f₂ z)) / 2) := by
      refine (((hα z hz).star.add ((hβ z hz).star.mul_left Complex.I)).div_const 2).congr_fun
        fun n => ?_
      simp only [q, star_mul', star_pow]; ring
    have t1 := dbar_hasSum_ext (g := fun l => p l.natAbs * z ^ l.natAbs) (fun l => 0 ≤ l)
      (fun n : ℕ => (n : ℤ)) Nat.cast_injective
      (fun l => ⟨fun h => ⟨l.natAbs, by simp only; omega⟩, by rintro ⟨n, rfl⟩; simp⟩)
        (by simpa using s1)
    have t2 := dbar_hasSum_ext (g := fun l => q l.natAbs * star z ^ l.natAbs) (fun l => l ≤ 0)
      (fun n : ℕ => -(n : ℤ)) (neg_injective.comp Nat.cast_injective)
      (fun l => ⟨fun h => ⟨l.natAbs, by simp only; omega⟩, by rintro ⟨n, rfl⟩; simp⟩)
        (by simpa using s2)
    have hz' : z ∈ Metric.ball (0 : ℂ) R := by simpa using hz
    have hs : (f₁ z + Complex.I * f₂ z) / 2 +
        (star (f₁ z) + Complex.I * star (f₂ z)) / 2 = G z := by
      have r1 : (f₁ z).re = (G z).re := e1 hz'
      have r2 : (f₂ z).re = (G z).im := e2 hz'
      apply Complex.ext
      · simp [← r1]; ring
      · simp [← r2]; ring
    rw [← hs]
    refine (t1.add t2).congr_fun fun l => ?_
    simp only [b, dbar_mode]
    rcases lt_trichotomy l 0 with h | h | h
    · simp [h.le, not_le.2 h]
    · subst h; simp
    · simp [h.le, not_le.2 h]
  refine ⟨b, ⟨fun ρ h0 hρ => ?_, fun z hz => (key z hz).tsum_eq.symm⟩⟩
  refine (key (ρ : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg h0])).summable.norm.congr
    fun l => ?_
  rw [norm_mul, dbar_md_norm, Complex.norm_real, Real.norm_of_nonneg h0]

private lemma dbar_series.restrict {b : ℤ → ℂ} {R : ℝ} {F : ℂ → ℂ} (h : dbar_series b R F)
    (P : ℤ → Prop) [DecidablePred P] {F' : ℂ → ℂ}
    (hF : ∀ z, ‖z‖ < R → F' z = ∑' l, (if P l then b l else 0) * dbar_mode l z) :
    dbar_series (fun l => if P l then b l else 0) R F' := by
  refine ⟨fun ρ h0 hρ => Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
    (h.summ ρ h0 hρ), hF⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact le_rfl
  · simp

private lemma dbar_series.sum {b : ℤ → ℂ} {R : ℝ} {F : ℂ → ℂ} (h : dbar_series b R F) {z : ℂ}
    (hz : ‖z‖ < R) : Summable fun l => b l * dbar_mode l z := by
  refine Summable.of_norm ?_
  simp only [norm_mul, dbar_md_norm]
  exact h.summ _ (norm_nonneg _) hz

private lemma dbar_mem_box (J : ℕ) (l : ℤ) : l ∈ Finset.Icc (-(J : ℤ)) J ↔ l.natAbs ≤ J := by
  rw [Finset.mem_Icc]; omega

private lemma dbar_harmPoly_series (b : ℤ → ℂ) (J : ℕ) (R : ℝ) :
    dbar_series (fun l => if l.natAbs ≤ J then b l else 0) R
      (harmPoly J fun l => b l * (powNorm l.natAbs : ℂ)) := by
  have hz (l : ℤ) (hl : l ∉ Finset.Icc (-(J : ℤ)) J) : (if l.natAbs ≤ J then b l else 0) = 0 :=
    ite_eq_right fun h => hl ((dbar_mem_box J l).2 h)
  refine ⟨fun ρ _ _ => summable_of_ne_finset_zero (s := Finset.Icc (-(J : ℤ)) J) fun l hl => by
    rw [hz l hl]; simp, fun z _ => ?_⟩
  rw [tsum_eq_sum (s := Finset.Icc (-(J : ℤ)) J) fun l hl => by rw [hz l hl]; simp, harmPoly]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hp : (powNorm l.natAbs : ℂ) ≠ 0 := by
    have : 0 < powNorm l.natAbs := Real.sqrt_pos.2 (by positivity)
    exact_mod_cast this.ne'
  rw [ite_eq_left ((dbar_mem_box J l).1 hl), hpow, dbar_mode]
  field_simp

private lemma dbar_md_neg (l : ℤ) (z : ℂ) : dbar_mode l (-z) = (-1) ^ l.natAbs * dbar_mode l z := by
  unfold dbar_mode
  split_ifs
  · rw [neg_pow]
  · rw [star_neg, neg_pow]

/-- The odd coefficients of an even function vanish. -/
private lemma dbar_series.odd {b : ℤ → ℂ} {R : ℝ} {F : ℂ → ℂ} (h : dbar_series b R F) (hR : 1 < R)
    (he : ∀ z, ‖z‖ < R → F (-z) = F z) (l : ℤ) (hl : Odd l) : b l = 0 := by
  have h0 : dbar_series (fun l => if Odd l then b l else 0) R fun _ => 0 := by
    refine h.restrict Odd fun z hz => ?_
    have h1 := (h.sum hz).hasSum
    have h2 := (h.sum (z := -z) (by rwa [norm_neg])).hasSum
    rw [← h.eq z hz] at h1
    rw [← h.eq (-z) (by rwa [norm_neg]), he z hz] at h2
    have h3 := (h1.sub h2).div_const 2
    rw [sub_self, zero_div] at h3
    refine h3.tsum_eq.symm.trans (tsum_congr fun l => ?_)
    rw [dbar_md_neg]
    rcases Int.even_or_odd l with hl | hl
    · rw [(Int.natAbs_even.2 hl).neg_one_pow, ite_eq_right (Int.not_odd_iff_even.2 hl)]; ring
    · rw [(Int.natAbs_odd.2 hl).neg_one_pow, ite_eq_left hl]; ring
  have h1 := h0.circle zero_le_one hR
  have h2 : ∀ θ : ℝ, ENNReal.ofReal (‖(fun _ : ℂ => (0 : ℂ)) ((1 : ℝ) *
      Complex.exp (θ * Complex.I))‖ ^ 2 + gradSq (fun _ => 0) ((1 : ℝ) *
        Complex.exp (θ * Complex.I))) = 0 := fun θ => by simp [gradSq]
  simp only [h2, lintegral_zero] at h1
  have h3 := tsum_eq_zero_iff.1 h1.symm l
  rw [ite_eq_left hl, ENNReal.ofReal_eq_zero] at h3
  by_contra hb
  have h4 : 0 < ‖b l‖ := norm_pos_iff.2 hb
  have h5 : 0 < dbar_dens l.natAbs 1 := by simp only [dbar_dens, one_pow]; positivity
  have := Real.pi_pos
  exact absurd h3 (not_le.2 (by positivity))

/-- The squared first norm on an annulus as a sum over the modes. -/
private lemma dbar_annH1_series {b : ℤ → ℂ} {F : ℂ → ℂ} {R r r' : ℝ} (hF : dbar_series b R F)
    (h : r' < R) : annH1 r r' F = ∑' l, ENNReal.ofReal (2 * Real.pi * ‖b l‖ ^ 2) *
      ∫⁻ s in Set.Ioi 0 ∩ Set.Icc r r', ENNReal.ofReal (dbar_radial l.natAbs s) := by
  have e := dbar_energy (I := Set.Icc r r') measurableSet_Icc fun _ hs => ⟨R, hs.2.trans_lt h, hF⟩
  simp only [Set.mem_Icc] at e
  rw [annH1]
  exact e

/-- The tail of the series on the disk `4 U`. -/
private lemma dbar_tail_le {b : ℤ → ℂ} {F T : ℂ → ℂ} {R U : ℝ} (hU : 1 ≤ U) (hR : 10 * U < R)
    (hF : dbar_series b R F)
    (hT : dbar_series (fun l => if ⌊100 * U⌋₊ < l.natAbs then b l else 0) R T) :
    annH1 0 (4 * U) T ≤ ENNReal.ofReal (5 * Real.exp (-(20 * U))) * annH1 0 (10 * U) F := by
  rw [dbar_annH1_series hT (by linarith), dbar_annH1_series hF hR, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l => ?_
  by_cases h : ⌊100 * U⌋₊ < l.natAbs
  · rw [ite_eq_left h, mul_left_comm]
    refine mul_le_mul_right ((dbar_tail_mode hU ((Nat.floor_lt (by positivity)).1 h)).trans ?_) _
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
  · rw [ite_eq_right h]; simp

/-- The retained part of the series outside the disk `4 U`. -/
private lemma dbar_kept_le {b : ℤ → ℂ} {F P : ℂ → ℂ} {R U : ℝ} (hU : 1 ≤ U) (hR : 300 * U < R)
    (hF : dbar_series b R F)
    (hP : ∀ R, dbar_series (fun l => if l.natAbs ≤ ⌊100 * U⌋₊ then b l else 0) R P) :
    ∫⁻ z in {z : ℂ | 4 * U ≤ ‖z‖}, ENNReal.ofReal (planeW z ^ 2 * (‖P z‖ ^ 2 + gradSq P z)) ≤
      ENNReal.ofReal 5 * annH1 (4 * U) (300 * U) F := by
  have e := dbar_energy (I := Set.Ici (4 * U)) measurableSet_Ici fun s _ =>
    ⟨s + 1, by linarith, hP _⟩
  refine (le_of_eq e).trans ?_
  rw [dbar_annH1_series hF hR, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l => ?_
  by_cases h : l.natAbs ≤ ⌊100 * U⌋₊
  · rw [ite_eq_left h, mul_left_comm]
    exact mul_le_mul_right (dbar_kept_mode hU ((Nat.le_floor_iff (by positivity)).1 h)) _
  · rw [ite_eq_right h]; simp

/-- The Fourier series of a harmonic function on circles, cut at the order `J = ⌊100 U⌋`: the tail
on the disk `4 U`, and the retained part outside it, §27.3 [sub:modes-3]. -/
theorem harm_project : ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → ∀ G : ℂ → ℂ,
    HarmonicOnNhd G (Metric.closedBall 0 (350 * U)) → ∃ c : ℤ → ℂ,
      ((∀ z, ‖z‖ ≤ 350 * U → G (-z) = G z) → ∀ l, Odd l → c l = 0) ∧
      annH1 0 (4 * U) (fun z => G z - harmPoly ⌊100 * U⌋₊ c z) ≤
        ENNReal.ofReal (C * Real.exp (-(20 * U))) * annH1 0 (10 * U) G ∧
      ∫⁻ z in {z : ℂ | 4 * U ≤ ‖z‖}, ENNReal.ofReal (planeW z ^ 2 *
          (‖harmPoly ⌊100 * U⌋₊ c z‖ ^ 2 + gradSq (harmPoly ⌊100 * U⌋₊ c) z)) ≤
        ENNReal.ofReal C * annH1 (4 * U) (300 * U) G := by
  refine ⟨5, by norm_num, fun U hU G hG => ?_⟩
  obtain ⟨b, hb⟩ := dbar_expansion (hG.mono Metric.ball_subset_closedBall)
  have hP := dbar_harmPoly_series b ⌊100 * U⌋₊
  have hT : dbar_series (fun l => if ⌊100 * U⌋₊ < l.natAbs then b l else 0) (350 * U) fun z => G z -
      harmPoly ⌊100 * U⌋₊ (fun l => b l * (powNorm l.natAbs : ℂ)) z := by
    refine hb.restrict (fun l => ⌊100 * U⌋₊ < l.natAbs) fun z hz => ?_
    rw [hb.eq z hz, (hP (350 * U)).eq z hz, ← (hb.sum hz).tsum_sub ((hP (350 * U)).sum hz)]
    refine tsum_congr fun l => ?_
    by_cases h : l.natAbs ≤ ⌊100 * U⌋₊
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  refine ⟨fun l => b l * (powNorm l.natAbs : ℂ), fun he l hl => ?_,
    dbar_tail_le hU (by linarith) hb hT, dbar_kept_le hU (by linarith) hb hP⟩
  simp only [hb.odd (by linarith) (fun z hz => he z hz.le) l hl, zero_mul]

end AndersonEdge.Chart
