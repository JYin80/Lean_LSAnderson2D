module

public import Anderson2D.Grid.GaussConc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Linear and quadratic Gaussian polynomials and Gaussian enlargement

The Gaussian tail bounds of §3.2 [ext:2.2] and the enlargement bound of §3.3 [ext:2.3], for the
product `stdGauss ι` of standard Gaussians on a finite index set.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {ι : Type*} [Fintype ι]

/-- The centred quadratic polynomial `Σ A_ij (g_i g_j - δ_ij)`, §3.2 [ext:2.2]. -/
def gaussChaos [DecidableEq ι] (A : Matrix ι ι ℝ) (g : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (g i * g j - if i = j then 1 else 0)

/-- The Hilbert–Schmidt norm of a real matrix, §3.2 [ext:2.2]. -/
def matrixHS (A : Matrix ι ι ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-! ### The Gaussian product law and one-dimensional integrals -/

/-- The law `stdGauss ι` is a probability measure, §3.2 [ext:2.2]. -/
private lemma gauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- The Gaussian integral of `exp (c x²)` for `c < 1/2`, §3.2 [ext:2.2]. -/
private lemma gauss_exp_sq {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x => Real.exp (c * x ^ 2)) (ProbabilityTheory.gaussianReal 0 1) ∧
      ∫ x, Real.exp (c * x ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 =
        (Real.sqrt (1 - 2 * c))⁻¹ := by
  have hb : 0 < 1 - 2 * c := by linarith
  have hval : ∫ x, Real.exp (c * x ^ 2) ∂ProbabilityTheory.gaussianReal 0 1 =
      (Real.sqrt (1 - 2 * c))⁻¹ := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    have h : (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x • Real.exp (c * x ^ 2)) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
      funext x
      simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
        smul_eq_mul]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [h, integral_const_mul, integral_gaussian,
      show Real.pi / (1 / 2 - c) = 2 * Real.pi / (1 - 2 * c) by
        rw [div_eq_div_iff (by linarith) hb.ne']; ring,
      Real.sqrt_div (by positivity)]
    have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  refine ⟨Integrable.of_integral_ne_zero ?_, hval⟩
  rw [hval]
  positivity

/-- The second moment of a standard Gaussian, §3.2 [ext:2.2]. -/
private lemma gauss_sq : ∫ x, x ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by
  have h := ProbabilityTheory.variance_of_integral_eq_zero
    (μ := ProbabilityTheory.gaussianReal 0 1) (X := fun x => x) aemeasurable_id'
    ProbabilityTheory.integral_id_gaussianReal
  rw [ProbabilityTheory.variance_fun_id_gaussianReal] at h
  simpa using h.symm

/-- The fourth moment of a standard Gaussian, §3.2 [ext:2.2]. -/
private lemma gauss_fourth : ∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 = 3 := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x • x ^ 4) =
      fun x => (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (y ^ (4 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    funext x
    have h4 : |x| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (show Even 4 by decide).pow_abs x
    have h2 : |x| ^ (2 : ℝ) = x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      smul_eq_mul, h4, h2]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [h, integral_comp_abs (f := fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (y ^ (4 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))), integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
  have hG : Real.Gamma ((4 + 1) / 2) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show ((4 : ℝ) + 1) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hP : (1 / 2 : ℝ) ^ (-(4 + 1) / 2 : ℝ) = 4 * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-(4 + 1) / 2 : ℝ) = 1 / 2 + ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    ring
  rw [hG, hP, Real.sqrt_mul (by norm_num)]
  have h1 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp

/-- The square of `x² - 1` is Gaussian integrable with integral `2`, §3.2 [ext:2.2]. -/
private lemma gauss_hermite :
    MemLp (fun x : ℝ => x ^ 2 - 1) 2 (ProbabilityTheory.gaussianReal 0 1) ∧
      ∫ x, (x ^ 2 - 1) ∂ProbabilityTheory.gaussianReal 0 1 = 0 ∧
      ∫ x, (x ^ 2 - 1) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 2 := by
  have hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) (ProbabilityTheory.gaussianReal 0 1) := by
    intro n
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) n).integrable_norm_pow'
    refine (integrable_norm_iff (by fun_prop)).1 ?_
    simpa [norm_pow] using h
  have h2 := hint 2
  have h4 := hint 4
  have hsq : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by
    funext x; ring
  have hi : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    h4.sub (h2.const_mul 2)
  refine ⟨?_, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    rw [hsq]
    exact hi.add (integrable_const 1)
  · rw [integral_sub h2 (integrable_const 1), gauss_sq]
    simp
  · rw [hsq, integral_add hi (integrable_const 1), integral_sub h4 (h2.const_mul 2),
      integral_const_mul, gauss_sq, gauss_fourth]
    norm_num

/-! ### The linear part -/

/-- The `L^p` norm of one standard Gaussian is at most `2 √p`, §3.2 [ext:2.2]. -/
private lemma gauss_id_eLpNorm_le {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x : ℝ => x) (ENNReal.ofReal p) (ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * Real.sqrt p) := by
  have hp0 : 0 < p := by linarith
  set c : ℝ := (2 * p / Real.exp 1) ^ (p / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  -- pointwise bound of `|x|^p` by a Gaussian weight
  have hpt : ∀ x : ℝ, |x| ^ p ≤ c * Real.exp (1 / 4 * x ^ 2) := by
    intro x
    set y : ℝ := x ^ 2 / 4 with hy
    have hy0 : 0 ≤ y := by positivity
    have h1 : y ≤ p / 2 * Real.exp (y / (p / 2) - 1) := by
      have h := Real.add_one_le_exp (y / (p / 2) - 1)
      rw [sub_add_cancel, div_le_iff₀ (by positivity)] at h
      linarith [h]
    have h2 : y ^ (p / 2) ≤ (p / 2 / Real.exp 1) ^ (p / 2) * Real.exp y := by
      refine (Real.rpow_le_rpow hy0 h1 (by positivity)).trans (le_of_eq ?_)
      rw [Real.exp_sub, mul_div_assoc', mul_div_right_comm,
        Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
        div_mul_cancel₀ y (by positivity : p / 2 ≠ 0)]
    have h3 : |x| ^ p = 4 ^ (p / 2) * y ^ (p / 2) := by
      rw [← Real.mul_rpow (by norm_num) hy0, show 4 * y = |x| ^ (2 : ℕ) by rw [sq_abs, hy]; ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      congr 1
      push_cast; ring
    rw [h3, show 1 / 4 * x ^ 2 = y by rw [hy]; ring]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), hc]
    congr 2
    ring
  have hg := gauss_exp_sq (c := 1 / 4) (by norm_num)
  have hsqrt : (Real.sqrt (1 - 2 * (1 / 4)))⁻¹ = Real.sqrt 2 := by
    rw [← Real.sqrt_inv]; norm_num
  have hlin : ∫⁻ x, ‖x‖ₑ ^ p ∂ProbabilityTheory.gaussianReal 0 1 ≤
      ENNReal.ofReal ((2 * Real.sqrt p) ^ p) := by
    calc ∫⁻ x, ‖x‖ₑ ^ p ∂ProbabilityTheory.gaussianReal 0 1
        ≤ ∫⁻ x, ENNReal.ofReal (c * Real.exp (1 / 4 * x ^ 2))
            ∂ProbabilityTheory.gaussianReal 0 1 := by
          refine lintegral_mono fun x => ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hp0.le]
          exact ENNReal.ofReal_le_ofReal (hpt x)
      _ = ENNReal.ofReal (c * Real.sqrt 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hg.1.const_mul c)
              (Filter.Eventually.of_forall fun x => by positivity),
            integral_const_mul, hg.2, hsqrt]
      _ ≤ ENNReal.ofReal ((2 * Real.sqrt p) ^ p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.sqrt 2 ≤ 2 ^ (p / 2) := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h2 : (2 * Real.sqrt p) ^ p = (4 * p) ^ (p / 2) := by
            rw [show 2 * Real.sqrt p = Real.sqrt (4 * p) by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)], Real.sqrt_eq_rpow,
              ← Real.rpow_mul (by positivity)]
            congr 1; ring
          rw [h2]
          refine (mul_le_mul_of_nonneg_left h1 hc0).trans ?_
          rw [hc, ← Real.mul_rpow (by positivity) (by norm_num)]
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos 1)]
          have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * p)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    (by fun_prop), ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hlin (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Moments of a linear Gaussian polynomial, used in (3.8) [gauge:tails]. -/
theorem gaussLinear_eLpNorm_le (a : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun g => ∑ i, a i * g i) (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (2 * Real.sqrt p * Real.sqrt (∑ i, a i ^ 2)) := by
  set r : ℝ := Real.sqrt (∑ i, a i ^ 2) with hr
  set L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (WithLp.toLp 2 a) with hL
  have hXL : (fun g : ι → ℝ => ∑ i, a i * g i) = fun g => L (WithLp.toLp 2 g) := by
    funext g
    simp [hL, PiLp.inner_apply, mul_comm]
  have hnorm : ‖L‖ = r := by
    rw [hL, innerSL_apply_norm, EuclideanSpace.norm_eq, hr]
    simp [sq_abs]
  -- the law of the linear form is that of `r` times a standard Gaussian
  have hmap : (stdGauss ι).map (fun g => ∑ i, a i * g i) =
      (ProbabilityTheory.gaussianReal 0 1).map (fun x => r * x) := by
    have h1 : (stdGauss ι).map (WithLp.toLp 2) =
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) :=
      ProbabilityTheory.map_pi_eq_stdGaussian
    rw [hXL, show (fun g : ι → ℝ => L (WithLp.toLp 2 g)) = L ∘ WithLp.toLp 2 from rfl,
      ← Measure.map_map L.continuous.measurable (by fun_prop), h1,
      ProbabilityTheory.IsGaussian.map_eq_gaussianReal L,
      ProbabilityTheory.integral_strongDual_stdGaussian,
      ProbabilityTheory.variance_dual_stdGaussian, hnorm,
      ProbabilityTheory.gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [sq_nonneg]
  have h2 : eLpNorm (fun g => ∑ i, a i * g i) (ENNReal.ofReal p) (stdGauss ι) =
      eLpNorm (fun x : ℝ => r * x) (ENNReal.ofReal p) (ProbabilityTheory.gaussianReal 0 1) := by
    have hm : Measurable fun g : ι → ℝ => ∑ i, a i * g i := by fun_prop
    have h3 := eLpNorm_map_measure (p := ENNReal.ofReal p) (μ := stdGauss ι)
      (f := fun g : ι → ℝ => ∑ i, a i * g i) (g := fun x : ℝ => x)
      (by fun_prop) hm.aemeasurable
    have h4 := eLpNorm_map_measure (p := ENNReal.ofReal p)
      (μ := ProbabilityTheory.gaussianReal 0 1) (f := fun x : ℝ => r * x) (g := fun x : ℝ => x)
      (by fun_prop) (by fun_prop)
    rw [hmap] at h3
    exact h3.symm.trans h4
  have h5 : (fun x : ℝ => r * x) = r • fun x : ℝ => x := by
    funext x; simp
  rw [h2, h5, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity), mul_comm (2 * Real.sqrt p),
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (gauss_id_eLpNorm_le hp) _

/-! ### Diagonalization of the quadratic part -/

/-- A centred quadratic Gaussian polynomial with symmetric matrix is `Σ b_j (h_j² - 1)` with
`h` an orthogonal image of the Gaussian vector, proof of Lemma 11 [gauge:fields]. -/
private lemma gauss_diag [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∃ (b : ι → ℝ) (T : (ι → ℝ) → (ι → ℝ)), matrixHS A ^ 2 = ∑ j, b j ^ 2 ∧
      MeasurePreserving T (stdGauss ι) (stdGauss ι) ∧
      ∀ g, gaussChaos A g = ∑ j, b j * ((T g) j ^ 2 - 1) := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set b : ι → ℝ := hH.eigenvalues with hb
  set e := hH.eigenvectorBasis.repr with he
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hstar : star U = U.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec : A = U * Matrix.diagonal b * U.transpose := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h1 : (RCLike.ofReal ∘ hH.eigenvalues : ι → ℝ) = b := by
      funext j; simp [hb]
    rw [h1, ← hU, hstar] at h
    exact h
  have hrot : ∀ g : ι → ℝ, (e (WithLp.toLp 2 g)).ofLp = U.transpose.mulVec g := by
    intro g
    funext j
    rw [he, OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hU,
      Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  refine ⟨b, fun g => (e (WithLp.toLp 2 g)).ofLp, ?_, ?_, ?_⟩
  · have h1 : ∑ i, ∑ j, A i j ^ 2 = (A * A).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sq]
      congr 1
      exact (hA.apply i j).symm
    have h2 : A * A = U * (Matrix.diagonal b * Matrix.diagonal b) * U.transpose := by
      conv_lhs => rw [hspec]
      rw [← hstar]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
    rw [matrixHS, Real.sq_sqrt (by positivity), h1, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← hstar, hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun j _ => (sq (b j)).symm
  · have h1 : MeasurePreserving (WithLp.toLp 2) (stdGauss ι)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
      ⟨by fun_prop, ProbabilityTheory.map_pi_eq_stdGaussian⟩
    have h2 : MeasurePreserving e (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
      ⟨e.continuous.measurable, ProbabilityTheory.stdGaussian_map e⟩
    have h3 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) (stdGauss ι) :=
      MeasurePreserving.symm (MeasurableEquiv.toLp 2 (ι → ℝ)) h1
    exact h3.comp (h2.comp h1)
  · intro g
    have h1 : gaussChaos A g = dotProduct g (A.mulVec g) - A.trace := by
      simp only [gaussChaos, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : dotProduct g (A.mulVec g) = ∑ j, b j * (U.transpose.mulVec g) j ^ 2 := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : A.trace = ∑ j, b j := by
      simpa [hb] using hH.trace_eq_sum_eigenvalues
    rw [h1, h2, h3]
    simp only [hrot, mul_sub, mul_one, Finset.sum_sub_distrib]

/-- The scalar factor of the exponential moment, proof of Lemma 11 [gauge:fields]. -/
private lemma gauss_factor_le {s : ℝ} (hs : |s| ≤ 1 / 4) :
    Real.sqrt (1 - 2 * s) ≠ 0 ∧
      Real.exp (-s) * (Real.sqrt (1 - 2 * s))⁻¹ ≤ Real.exp (2 * s ^ 2) := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hb : 0 < 1 - 2 * s := by linarith
  have key : 1 ≤ Real.exp (2 * s + (2 * s) ^ 2) * (1 - 2 * s) := by
    set x : ℝ := 2 * s with hx
    have hx1 : x ≤ 1 / 2 := by linarith
    have hx2 : -(1 / 2) ≤ x := by linarith
    have h1x : 0 ≤ 1 - x := by linarith
    rcases le_total 0 x with h | h
    · have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x + x ^ 2 by positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h1x)
      have h3 : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by
        have h4 : x ^ 2 ≤ 1 / 4 := by nlinarith
        have h5 : x ^ 3 ≤ 1 / 8 := by nlinarith [mul_le_mul h4 hx1 h (by norm_num)]
        linarith
      nlinarith [mul_nonneg (sq_nonneg x) h3]
    · have h2 := Real.add_one_le_exp (x + x ^ 2)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h1x)
      have h3 : 0 ≤ -x ^ 3 := by
        have : 0 ≤ x ^ 2 * -x := mul_nonneg (sq_nonneg x) (by linarith)
        nlinarith
      nlinarith
  have hsq : Real.sqrt (1 - 2 * s) ^ 2 = 1 - 2 * s := Real.sq_sqrt hb.le
  have h0 : 0 < Real.sqrt (1 - 2 * s) := Real.sqrt_pos.2 hb
  refine ⟨h0.ne', ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ h0]
  refine (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hsq, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  refine (le_mul_of_one_le_right (Real.exp_nonneg _) key).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  push_cast; ring

/-- The exponential moment in the proof of Lemma 11 [gauge:fields]:
`E exp(tZ) ≤ exp(2 t² β²)` for `|t| β ≤ 1/4`. -/
theorem gaussChaos_mgf_le [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) {t : ℝ}
    (ht : |t| * matrixHS A ≤ 1 / 4) :
    Integrable (fun g => Real.exp (t * gaussChaos A g)) (stdGauss ι) ∧
      ∫ g, Real.exp (t * gaussChaos A g) ∂stdGauss ι ≤
        Real.exp (2 * t ^ 2 * matrixHS A ^ 2) := by
  obtain ⟨b, T, hHS, hT, hZ⟩ := gauss_diag hA
  have hsmall : ∀ j, |t * b j| ≤ 1 / 4 := by
    intro j
    have h1 : |b j| ≤ matrixHS A := by
      refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [hHS]
      exact Finset.single_le_sum (f := fun j => b j ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg t)).trans ht
  set f : ι → ℝ → ℝ := fun j x => Real.exp (t * b j * (x ^ 2 - 1)) with hf
  have hf1 : ∀ j x, f j x = Real.exp (-(t * b j)) * Real.exp (t * b j * x ^ 2) := by
    intro j x
    change Real.exp (t * b j * (x ^ 2 - 1)) = _
    rw [← Real.exp_add]; congr 1; ring
  have hlt : ∀ j, t * b j < 1 / 2 := fun j => by
    have := (abs_le.1 (hsmall j)).2
    linarith
  have hfint : ∀ j, Integrable (f j) (ProbabilityTheory.gaussianReal 0 1) := by
    intro j
    rw [show f j = fun x => Real.exp (-(t * b j)) * Real.exp (t * b j * x ^ 2) from
      funext (hf1 j)]
    exact (gauss_exp_sq (hlt j)).1.const_mul _
  have hfval : ∀ j, ∫ x, f j x ∂ProbabilityTheory.gaussianReal 0 1 ≤
      Real.exp (2 * (t * b j) ^ 2) := by
    intro j
    simp only [hf1, integral_const_mul]
    rw [(gauss_exp_sq (hlt j)).2]
    exact (gauss_factor_le (hsmall j)).2
  set F : (ι → ℝ) → ℝ := fun h => ∏ j, f j (h j) with hF
  have hFint : Integrable F (stdGauss ι) := Integrable.fintype_prod hfint
  have hcomp : (fun g => Real.exp (t * gaussChaos A g)) = F ∘ T := by
    funext g
    rw [Function.comp_apply, hF, hZ g, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hf, mul_assoc]
  refine ⟨hcomp ▸ hT.integrable_comp_of_integrable hFint, ?_⟩
  have hint : ∫ g, F (T g) ∂stdGauss ι = ∫ h, F h ∂stdGauss ι := by
    have h := integral_map (μ := stdGauss ι) hT.measurable.aemeasurable (f := F)
      (by rw [hT.map_eq]; exact hFint.aestronglyMeasurable)
    rw [hT.map_eq] at h
    exact h.symm
  have hprod : ∫ h, F h ∂stdGauss ι = ∏ j, ∫ x, f j x ∂ProbabilityTheory.gaussianReal 0 1 :=
    integral_fintype_prod_eq_prod f
  rw [hcomp]
  change ∫ g, F (T g) ∂stdGauss ι ≤ _
  rw [hint, hprod]
  refine (Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun x => (Real.exp_pos _).le)
    fun j _ => hfval j).trans (le_of_eq ?_)
  rw [← Real.exp_sum, hHS, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A symmetric matrix of zero Hilbert–Schmidt norm gives the zero polynomial,
proof of Lemma 11 [gauge:fields]. -/
private lemma gauss_chaos_zero [DecidableEq ι] {A : Matrix ι ι ℝ} (h : matrixHS A = 0)
    (g : ι → ℝ) : gaussChaos A g = 0 := by
  have h1 : ∑ i, ∑ j, A i j ^ 2 = 0 :=
    (Real.sqrt_eq_zero (by positivity)).1 h
  have h2 : ∀ i j, A i j = 0 := by
    intro i j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))).1 h1 i (Finset.mem_univ i)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).1 h3 j
      (Finset.mem_univ j)
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  simp [gaussChaos, h2]

/-- The exponential tail in the proof of Lemma 11 [gauge:fields]. -/
theorem gaussChaos_tail_le [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u : ℝ) :
    stdGauss ι {g | u * matrixHS A < |gaussChaos A g|} ≤
      ENNReal.ofReal (2 * Real.exp (1 / 8) * Real.exp (-(u / 4))) := by
  have := gauss_prob (ι := ι)
  set β : ℝ := matrixHS A with hβ
  rcases (show 0 ≤ β from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · have h1 : {g : ι → ℝ | u * β < |gaussChaos A g|} = ∅ := by
      ext g
      simp [← h0, gauss_chaos_zero (hβ ▸ h0.symm) g]
    rw [h1, measure_empty]
    exact zero_le
  have hside : ∀ t : ℝ, |t| = 1 / (4 * β) → ∀ X : (ι → ℝ) → ℝ,
      (∀ g, (1 / (4 * β)) * X g = t * gaussChaos A g) →
      (stdGauss ι).real {g | u * β ≤ X g} ≤ Real.exp (1 / 8) * Real.exp (-(u / 4)) := by
    intro t ht X hX
    have hsmall : |t| * matrixHS A ≤ 1 / 4 := by
      rw [ht, ← hβ]
      apply le_of_eq
      field_simp
    obtain ⟨hint, hle⟩ := gaussChaos_mgf_le hA hsmall
    have hfun : (fun g => Real.exp ((1 / (4 * β)) * X g)) =
        fun g => Real.exp (t * gaussChaos A g) := by
      funext g; rw [hX g]
    have h1 := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := stdGauss ι) (X := X)
      (t := 1 / (4 * β)) (u * β) (by positivity) (hfun ▸ hint)
    refine h1.trans ?_
    have h2 : ProbabilityTheory.mgf X (stdGauss ι) (1 / (4 * β)) ≤ Real.exp (1 / 8) := by
      rw [ProbabilityTheory.mgf, hfun]
      refine hle.trans (le_of_eq ?_)
      have h3 : t ^ 2 = (1 / (4 * β)) ^ 2 := by rw [← ht, sq_abs]
      rw [h3, ← hβ]
      congr 1
      field_simp
      ring
    have h4 : -(1 / (4 * β)) * (u * β) = -(u / 4) := by
      field_simp
    rw [h4, mul_comm (Real.exp (1 / 8))]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
  have hpos : |1 / (4 * β)| = 1 / (4 * β) := abs_of_pos (by positivity)
  have h1 := hside (1 / (4 * β)) hpos (gaussChaos A) (fun _ => rfl)
  have h2 := hside (-(1 / (4 * β))) (by rw [abs_neg, hpos]) (fun g => -gaussChaos A g)
    (fun g => by ring)
  have hsub : {g : ι → ℝ | u * β < |gaussChaos A g|} ⊆
      {g | u * β ≤ gaussChaos A g} ∪ {g | u * β ≤ -gaussChaos A g} := by
    intro g hg
    rcases lt_abs.1 (show u * β < |gaussChaos A g| from hg) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- `Γ(p+1) ≤ p^p` for `p ≥ 1`, used for the moments in the proof of Lemma 11
[gauge:fields]. -/
private lemma gauss_Gamma_le {p : ℝ} (hp : 1 ≤ p) : Real.Gamma (p + 1) ≤ p ^ p := by
  have key : ∀ n : ℕ, ∀ q : ℝ, 1 ≤ q → q ≤ n + 2 → Real.Gamma q ≤ q ^ (q - 1) := by
    have base : ∀ q : ℝ, 1 ≤ q → q ≤ 2 → Real.Gamma q ≤ q ^ (q - 1) := by
      intro q h1 h2
      have h3 := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
        (show (2 : ℝ) ∈ Set.Ioi 0 by simp) (show 0 ≤ 2 - q by linarith)
        (show 0 ≤ q - 1 by linarith) (by ring)
      simp only [smul_eq_mul] at h3
      rw [Real.Gamma_one, Real.Gamma_two,
        show (2 - q) * 1 + (q - 1) * 2 = q by ring] at h3
      refine h3.trans ?_
      rw [show (2 - q) * 1 + (q - 1) * 1 = 1 by ring]
      exact Real.one_le_rpow h1 (by linarith)
    intro n
    induction n with
    | zero => intro q h1 h2; exact base q h1 (by simpa using h2)
    | succ n ih =>
      intro q h1 h2
      rcases le_or_gt q 2 with h | h
      · exact base q h1 h
      have h3 := ih (q - 1) (by linarith) (by push_cast at h2; linarith)
      have h4 : Real.Gamma q = (q - 1) * Real.Gamma (q - 1) := by
        rw [← Real.Gamma_add_one (by linarith : q - 1 ≠ 0), sub_add_cancel]
      rw [h4]
      refine (mul_le_mul_of_nonneg_left h3 (by linarith)).trans ?_
      have h5 : (q - 1) * (q - 1) ^ (q - 1 - 1) = (q - 1) ^ (q - 1) := by
        conv_rhs => rw [show q - 1 = 1 + (q - 1 - 1) by ring,
          Real.rpow_add (by linarith), Real.rpow_one]
        rw [show 1 + (q - 1 - 1) = q - 1 by ring]
      rw [h5]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h1 := key ⌈p⌉₊ p hp (by linarith [Nat.le_ceil p])
  rw [Real.Gamma_add_one (by linarith : p ≠ 0)]
  refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_of_eq ?_)
  conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (by linarith), Real.rpow_one]
  rw [show 1 + (p - 1) = p by ring]

/-- The `L^p` norm of a centred quadratic Gaussian polynomial is at most `10 p` times its
Hilbert–Schmidt norm, proof of Lemma 11 [gauge:fields]. -/
theorem gaussChaos_eLpNorm_le [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (gaussChaos A) (ENNReal.ofReal p) (stdGauss ι) ≤
      ENNReal.ofReal (10 * p * matrixHS A) := by
  have hp0 : 0 < p := by linarith
  set β : ℝ := matrixHS A with hβ
  rcases (show 0 ≤ β from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · have h1 : gaussChaos A = 0 := funext fun g => gauss_chaos_zero (hβ ▸ h0.symm) g
    rw [h1, eLpNorm_zero]
    exact zero_le
  have hZm : Measurable (gaussChaos A) := by
    unfold gaussChaos; fun_prop
  set C : ℝ := 2 * Real.exp (1 / 8) with hC
  have hC0 : 0 ≤ C := by positivity
  set Y : (ι → ℝ) → ℝ := fun g => |gaussChaos A g| / β with hY
  have hGam : ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-(1 / 4 * u)) =
      (4 : ℝ) ^ p * Real.Gamma p := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp0 (by norm_num)]
    norm_num
  have hGint : IntegrableOn (fun u : ℝ => u ^ (p - 1) * Real.exp (-(1 / 4 * u))) (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hGam]
    have := Real.Gamma_pos_of_pos hp0
    positivity
  -- the layer-cake formula and the exponential tail
  have hY1 : ∫⁻ g, ENNReal.ofReal (Y g ^ p) ∂stdGauss ι ≤
      ENNReal.ofReal (p * (C * ((4 : ℝ) ^ p * Real.Gamma p))) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul (stdGauss ι)
      (Filter.Eventually.of_forall fun g => by positivity) (by fun_prop) hp0,
      ENNReal.ofReal_mul hp0.le]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ u in Set.Ioi (0 : ℝ), stdGauss ι {g | u < Y g} * ENNReal.ofReal (u ^ (p - 1))
        ≤ ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (C * (u ^ (p - 1) * Real.exp (-(1 / 4 * u)))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          have hu0 : (0 : ℝ) < u := hu
          have h1 : {g | u < Y g} = {g | u * matrixHS A < |gaussChaos A g|} := by
            ext g
            simp only [Set.mem_ofPred_eq, hY, ← hβ, lt_div_iff₀ h0]
          rw [h1]
          refine (mul_le_mul_left (gaussChaos_tail_le hA u) _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (by positivity), hC]
          congr 1
          rw [show -(u / 4) = -(1 / 4 * u) by ring]
          ring
      _ = ENNReal.ofReal (C * ((4 : ℝ) ^ p * Real.Gamma p)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hGint.const_mul C), integral_const_mul, hGam]
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
          have hu0 : (0 : ℝ) < u := hu
          simp only [Pi.zero_apply]
          positivity
  have hmain : ∫⁻ g, ‖gaussChaos A g‖ₑ ^ p ∂stdGauss ι ≤
      ENNReal.ofReal ((10 * p * β) ^ p) := by
    have h1 : ∀ g, ‖gaussChaos A g‖ₑ ^ p =
        ENNReal.ofReal (β ^ p) * ENNReal.ofReal (Y g ^ p) := by
      intro g
      have hYg : 0 ≤ Y g := by positivity
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow h0.le hYg]
      congr 2
      simp only [hY]
      field_simp
    simp only [h1]
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right hY1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCle : C ≤ 16 / 7 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
      rw [hC]; linarith [show (1 : ℝ) / (1 - 1 / 8) = 8 / 7 by norm_num]
    have h52 : C ≤ (5 / 2 : ℝ) ^ p := by
      refine hCle.trans (le_trans (by norm_num : (16 / 7 : ℝ) ≤ 5 / 2) ?_)
      calc (5 / 2 : ℝ) = (5 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
    have h2 : p * Real.Gamma p ≤ p ^ p := by
      rw [← Real.Gamma_add_one hp0.ne']; exact gauss_Gamma_le hp
    have h3 : (10 * p * β) ^ p = β ^ p * ((5 / 2 : ℝ) ^ p * ((4 : ℝ) ^ p * p ^ p)) := by
      rw [← Real.mul_rpow (by norm_num) hp0.le, ← Real.mul_rpow (by norm_num) (by positivity),
        ← Real.mul_rpow h0.le (by positivity)]
      congr 1; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hG := Real.Gamma_pos_of_pos hp0
    calc p * (C * ((4 : ℝ) ^ p * Real.Gamma p)) = C * ((4 : ℝ) ^ p * (p * Real.Gamma p)) := by
          ring
      _ ≤ (5 / 2 : ℝ) ^ p * ((4 : ℝ) ^ p * p ^ p) :=
          mul_le_mul h52 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
            (by positivity)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    hZm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hmain (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The variance of a centred quadratic Gaussian polynomial, used in (3.9) [gauge:wick]. -/
theorem gaussChaos_sq_integral [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∫ g, gaussChaos A g ^ 2 ∂stdGauss ι = 2 * matrixHS A ^ 2 := by
  obtain ⟨b, T, hHS, hT, hZ⟩ := gauss_diag hA
  have := gauss_prob (ι := ι)
  obtain ⟨hmem, hmean, hsq⟩ := gauss_hermite
  set X : ι → ℝ → ℝ := fun j x => b j * (x ^ 2 - 1) with hX
  have hXmem : ∀ j, MemLp (X j) 2 (ProbabilityTheory.gaussianReal 0 1) := fun j =>
    hmem.const_mul (b j)
  have hXvar : ∀ j, ProbabilityTheory.variance (X j) (ProbabilityTheory.gaussianReal 0 1) =
      2 * b j ^ 2 := by
    intro j
    rw [ProbabilityTheory.variance_of_integral_eq_zero (hXmem j).aestronglyMeasurable.aemeasurable
      (by rw [hX]; simp only [integral_const_mul, hmean, mul_zero])]
    simp only [hX, mul_pow, integral_const_mul, hsq]
    ring
  set F : (ι → ℝ) → ℝ := ∑ j, fun h : ι → ℝ => X j (h j) with hF
  have hvar := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1) (X := X) hXmem
  have hXi : ∀ j, Integrable (fun h : ι → ℝ => X j (h j)) (stdGauss ι) := fun j =>
    (((hXmem j).comp_measurePreserving (measurePreserving_eval
      (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) j)).integrable one_le_two)
  have hmean0 : ∫ h, F h ∂stdGauss ι = 0 := by
    simp only [hF, Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => hXi j]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := integral_comp_eval (μ := fun _ : ι => ProbabilityTheory.gaussianReal 0 1) (i := j)
      (f := X j) (hXmem j).aestronglyMeasurable
    refine h.trans ?_
    simp only [hX, integral_const_mul, hmean, mul_zero]
  have hFm : Measurable F := by
    rw [hF]; simp only [hX]; fun_prop
  have hFsq : ∫ h, F h ^ 2 ∂stdGauss ι = 2 * matrixHS A ^ 2 := by
    rw [← ProbabilityTheory.variance_of_integral_eq_zero hFm.aemeasurable hmean0]
    refine hvar.trans ?_
    rw [hHS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hXvar j
  have hcomp : (fun g => gaussChaos A g ^ 2) = fun g => F (T g) ^ 2 := by
    funext g
    simp only [hZ g, hF, hX, Finset.sum_apply]
  rw [hcomp, ← hFsq]
  have h := integral_map (μ := stdGauss ι) hT.measurable.aemeasurable (f := fun h => F h ^ 2)
    (by rw [hT.map_eq]; exact (hFm.pow_const 2).aestronglyMeasurable)
  rw [hT.map_eq] at h
  exact h.symm

/-- (3.11) [gauge:distance]: Gaussian enlargement with the sharp coefficient `1/2`, for the
Euclidean distance to a set of measure at least `1/2`. -/
theorem gaussDist_tail_le (G : Set (ι → ℝ)) (hG : 1 / 2 ≤ stdGauss ι G) {r : ℝ} (hr : 0 ≤ r) :
    stdGauss ι {x | r < Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' G)} ≤
      ENNReal.ofReal (Real.exp (-(max (r - Real.sqrt (2 * Real.log 2)) 0 ^ 2 / 2))) := by
  have := gauss_prob (ι := ι)
  set F : (ι → ℝ) → ℝ := fun x => Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' G) with hF
  set m : ℝ := Real.sqrt (2 * Real.log 2) with hm
  set E : ℝ := ∫ y, F y ∂stdGauss ι with hE
  have hlip : ∀ x y, |F x - F y| ≤ 1 * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    have h := (Metric.lipschitz_infDist_pt (WithLp.toLp 2 '' G)).dist_le_mul
      (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, EuclideanSpace.dist_eq] at h
    simpa [Real.dist_eq, sq_abs] using h
  have hFm : Measurable F :=
    (Metric.continuous_infDist_pt _).measurable.comp (by fun_prop)
  have hE0 : 0 ≤ E := integral_nonneg fun x => Metric.infDist_nonneg
  -- lower tail: the mean of the distance is at most `m`
  have hEm : E ≤ m := by
    obtain ⟨-, hint, hle⟩ := gauss_conc F 1 (-E) zero_le_one hlip
    rw [← hE] at hint hle
    have h1 : (1 / 2 : ℝ) ≤ (stdGauss ι).real {x | F x ≤ 0} := by
      have h2 : (1 / 2 : ENNReal) ≤ stdGauss ι {x | F x ≤ 0} := by
        refine hG.trans (measure_mono fun x hx => ?_)
        exact (Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hx)).le
      have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
      simpa [measureReal_def] using h3
    have h4 : Real.exp (E ^ 2) * (stdGauss ι).real {x | F x ≤ 0} ≤
        ∫ x, Real.exp (-E * (F x - E)) ∂stdGauss ι := by
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_nonneg _))
        (mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun x => Real.exp_nonneg _) hint (Real.exp (E ^ 2)))
      intro x hx
      refine Real.exp_le_exp.2 ?_
      have hx' : F x ≤ 0 := hx
      nlinarith [mul_nonneg hE0 (neg_nonneg.2 hx')]
    have h5 : Real.exp (E ^ 2) * (1 / 2) ≤ Real.exp (E ^ 2 / 2) := by
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans (h4.trans (hle.trans ?_))
      refine le_of_eq (congrArg _ (by ring))
    have h6 : Real.exp (E ^ 2 / 2) ≤ 2 := by
      have h7 : Real.exp (E ^ 2) = Real.exp (E ^ 2 / 2) * Real.exp (E ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h7] at h5
      have h8 := Real.exp_pos (E ^ 2 / 2)
      nlinarith
    have h9 : E ^ 2 / 2 ≤ Real.log 2 := (Real.le_log_iff_exp_le two_pos).2 h6
    exact Real.le_sqrt_of_sq_le (by linarith)
  rcases le_or_gt r m with hrm | hrm
  · rw [max_eq_right (by linarith : r - m ≤ 0)]
    simpa using prob_le_one
  -- upper tail
  rw [max_eq_left (by linarith : 0 ≤ r - m)]
  set t : ℝ := r - m with ht
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨-, hint, hle⟩ := gauss_conc F 1 t zero_le_one hlip
  rw [← hE] at hint hle
  have h1 : Real.exp (t * (r - E)) * (stdGauss ι).real {x | r < F x} ≤
      Real.exp (t ^ 2 / 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_nonneg _))
      (le_trans (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun x => Real.exp_nonneg _) hint (Real.exp (t * (r - E))))
        (hle.trans (le_of_eq (congrArg _ (by ring)))))
    intro x hx
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ht0)
    have hx' : r < F x := hx
    linarith
  change stdGauss ι {x | r < F x} ≤ _
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (t * t) ≤ Real.exp (t * (r - E)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) ht0)
  have h3 := (mul_le_mul_of_nonneg_right h2 measureReal_nonneg).trans h1
  have h4 : Real.exp (t ^ 2 / 2) = Real.exp (t * t) * Real.exp (-(t ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h4] at h3
  exact le_of_mul_le_mul_left h3 (Real.exp_pos _)

end AndersonEdge
