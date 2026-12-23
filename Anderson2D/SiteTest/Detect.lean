module

public import Anderson2D.SiteTest.Scalar
public import Anderson2D.SiteTest.Entropy
public import Anderson2D.Flow.MassMaximal
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The detection bound

At a violation, the probe law at a restart gives the event of a good start followed by a hit
probability at least `exp(−C₄σ²𝔪/L(f)²)` (7.24).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Probe

/-! ### Gaussian estimates for the detection bound -/

section

/-! ### One-dimensional Gaussian integrals -/

/-- `∫ exp(−a(x + m)²) dN(0,1) ≤ (1 + 2a)^{−1/2}` for `a ≥ 0`. -/
theorem detect_gauss_shift (a m : ℝ) (ha : 0 ≤ a) :
    ∫ x, Real.exp (-(a * (x + m) ^ 2)) ∂(gaussianReal 0 1) ≤ 1 / Real.sqrt (1 + 2 * a) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  set b : ℝ := a + 1 / 2 with hbdef
  have hb : 0 < b := by positivity
  set c : ℝ := a * m / b with hcdef
  have hpt : ∀ x, gaussianPDFReal 0 1 x • Real.exp (-(a * (x + m) ^ 2)) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * (x + c) ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc]
    gcongr
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have key : -b * (x + c) ^ 2 - (-x ^ 2 / 2 + -(a * (x + m) ^ 2)) = a * m ^ 2 / (2 * b) := by
      rw [hcdef, hbdef]
      field_simp
      ring
    have : 0 ≤ a * m ^ 2 / (2 * b) := by positivity
    linarith
  have hint : Integrable (fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * (x + c) ^ 2)) := by
    refine Integrable.const_mul ?_ _
    exact (integrable_exp_neg_mul_sq hb).comp_add_right c
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) hint
    (Filter.Eventually.of_forall hpt)).trans_eq ?_
  · simp only [Pi.zero_apply, smul_eq_mul]
    exact mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_add_right_eq_self (fun x => Real.exp (-b * x ^ 2)) c,
      integral_gaussian]
    have h2 : 0 < 2 * Real.pi := by positivity
    have h1 : 0 < 1 + 2 * a := by positivity
    rw [show 1 + 2 * a = 2 * b by rw [hbdef]; ring, Real.sqrt_div' _ hb.le,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
    field_simp

/-- `∏ (1 + x_m) ≥ 1 + ∑ x_m` for `x_m ≥ 0`. -/
theorem detect_prod_one_add {κ : Type*} (s : Finset κ) (x : κ → ℝ) (hx : ∀ m, 0 ≤ x m) :
    1 + ∑ m ∈ s, x m ≤ ∏ m ∈ s, (1 + x m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ m ∈ s, x m := Finset.sum_nonneg fun m _ => hx m
    have := hx a
    nlinarith

/-! ### Gaussian quadratic forms -/

/-- `‖w + ∑_k x_k u_k‖²` expanded in the real coordinates `x`. -/
theorem detect_quad_expand {κ Y : Type*} [Fintype κ] [Fintype Y] (u : κ → Y → ℂ) (w : Y → ℂ)
    (x : κ → ℝ) :
    ∑ y, ‖w y + ∑ k, (x k : ℂ) * u k y‖ ^ 2 = (∑ y, ‖w y‖ ^ 2) +
      2 * (∑ k, x k * ∑ y, (star (u k y) * w y).re) +
      ∑ k, ∑ k', x k * x k' * ∑ y, (star (u k y) * u k' y).re := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hy : ∀ y, ‖w y + ∑ k, (x k : ℂ) * u k y‖ ^ 2 = ‖w y‖ ^ 2 +
      2 * (∑ k, x k * (star (u k y) * w y).re) +
      ∑ k, ∑ k', x k * x k' * (star (u k y) * u k' y).re := by
    intro y
    set S : ℂ := ∑ k, (x k : ℂ) * u k y with hS
    have hstar : star S = ∑ k, (x k : ℂ) * star (u k y) := by
      rw [hS, star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    have h1 : (star S * w y).re = ∑ k, x k * (star (u k y) * w y).re := by
      rw [hstar, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, Complex.re_ofReal_mul]
    have h2 : (star S * S).re = ∑ k, ∑ k', x k * x k' * (star (u k y) * u k' y).re := by
      rw [hstar, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hS, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      have : (x k : ℂ) * star (u k y) * ((x k' : ℂ) * u k' y) =
          ((x k * x k' : ℝ) : ℂ) * (star (u k y) * u k' y) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    have h3 : (star (w y) * S).re = (star S * w y).re := by
      have : star (w y) * S = star (star S * w y) := by
        rw [star_mul, star_star, mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    rw [hn, hn (w y), star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re,
      Complex.add_re, h3, h1, h2]
    ring
  rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_comm (f := fun y k => x k * (star (u k y) * w y).re)]
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]

/-- A real symmetric form in eigen-coordinates: `x = ∑_m X_m b_m` gives
`∑_{k,k'} x_k x_{k'} M_{kk'} = ∑_m λ_m X_m²`. -/
theorem detect_quad_eigen {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ)
    (hM : M.IsHermitian) (X : κ → ℝ) :
    ∑ k, ∑ k', (∑ m, X m * (hM.eigenvectorBasis m).ofLp k) *
        (∑ m, X m * (hM.eigenvectorBasis m).ofLp k') * M k k' =
      ∑ m, hM.eigenvalues m * X m ^ 2 := by
  set b := hM.eigenvectorBasis
  set x : κ → ℝ := ∑ m, X m • (b m).ofLp with hxdef
  have hx : ∀ k, ∑ m, X m * (b m).ofLp k = x k := fun k => by simp [hxdef, Finset.sum_apply]
  have horth : ∀ m m', (b m).ofLp ⬝ᵥ (b m').ofLp = if m = m' then 1 else 0 := by
    intro m m'
    have := orthonormal_iff_ite.1 b.orthonormal m m'
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using this
  simp_rw [hx]
  have e1 : ∑ k, ∑ k', x k * x k' * M k k' = x ⬝ᵥ (M *ᵥ x) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  have e2 : M *ᵥ x = ∑ m, (X m * hM.eigenvalues m) • (b m).ofLp := by
    rw [hxdef, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis, smul_smul]
  rw [e1, e2, hxdef, sum_dotProduct]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dotProduct_sum]
  simp_rw [smul_dotProduct, dotProduct_smul, horth]
  simp [Finset.sum_ite_eq]
  ring

/-- The quadratic form `‖w + ∑_k x_k u_k‖²` in the eigen-coordinates of its Gram matrix. -/
theorem detect_quad_diag {κ Y : Type*} [Fintype κ] [DecidableEq κ] [Fintype Y]
    (u : κ → Y → ℂ) (w : Y → ℂ)
    (hM : (of fun k k' => ∑ y, (star (u k y) * u k' y).re : Matrix κ κ ℝ).IsHermitian)
    (X : κ → ℝ) :
    ∑ y, ‖w y + ∑ k, ((∑ m, X m * (hM.eigenvectorBasis m).ofLp k : ℝ) : ℂ) * u k y‖ ^ 2 =
      (∑ y, ‖w y‖ ^ 2) +
        2 * (∑ m, X m * ∑ k, (hM.eigenvectorBasis m).ofLp k * ∑ y, (star (u k y) * w y).re) +
        ∑ m, hM.eigenvalues m * X m ^ 2 := by
  rw [detect_quad_expand, ← detect_quad_eigen _ hM X]
  have hlin : ∑ k, (∑ m, X m * (hM.eigenvectorBasis m).ofLp k) *
        ∑ y, (star (u k y) * w y).re =
      ∑ m, X m * ∑ k, (hM.eigenvectorBasis m).ofLp k * ∑ y, (star (u k y) * w y).re := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hlin]
  simp only [of_apply]

/-- The Gram matrix `Re⟨u_k, u_{k'}⟩` is symmetric. -/
theorem detect_gram_herm {κ Y : Type*} [Fintype Y] (u : κ → Y → ℂ) :
    (of fun k k' => ∑ y, (star (u k y) * u k' y).re : Matrix κ κ ℝ).IsHermitian := by
  ext k k'
  simp only [conjTranspose_apply, of_apply, star_trivial]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : star (u k' y) * u k y = star (star (u k y) * u k' y) := by
    rw [star_mul, star_star]
  rw [this, Complex.star_def, Complex.conj_re]

/-- For a standard Gaussian vector `x` on `κ → ℝ`, vectors `u_k ∈ ℂ^Y` and `w ∈ ℂ^Y`:
`E exp(−t‖w + ∑_k x_k u_k‖²) ≤ (1 + 2t∑_{k,y}|u_{ky}|²)^{−1/2}`. -/
theorem detect_gauss_quad {κ Y : Type*} [Fintype κ] [Fintype Y]
    (u : κ → Y → ℂ) (w : Y → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, Real.exp (-(t * ∑ y, ‖w y + ∑ k, (x k : ℂ) * u k y‖ ^ 2))
        ∂(Measure.pi fun _ : κ => gaussianReal 0 1) ≤
      1 / Real.sqrt (1 + 2 * t * ∑ k, ∑ y, ‖u k y‖ ^ 2) := by
  classical
  have hM := detect_gram_herm u
  set M : Matrix κ κ ℝ := of fun k k' => ∑ y, (star (u k y) * u k' y).re with hMdef
  set b := hM.eigenvectorBasis
  set lam := hM.eigenvalues
  set q0 : ℝ := ∑ y, ‖w y‖ ^ 2 with hq0
  set ct : κ → ℝ := fun m => ∑ k, (b m).ofLp k * ∑ y, (star (u k y) * w y).re with hct
  set F : (κ → ℝ) → ℝ := fun x => Real.exp (-(t * ∑ y, ‖w y + ∑ k, (x k : ℂ) * u k y‖ ^ 2))
    with hF
  have hQ : ∀ X : κ → ℝ, ∑ y, ‖w y + ∑ k, ((∑ m, X m * (b m).ofLp k : ℝ) : ℂ) * u k y‖ ^ 2 =
      q0 + 2 * (∑ m, X m * ct m) + ∑ m, lam m * X m ^ 2 := fun X => detect_quad_diag u w hM X
  have hQ0 : ∀ X : κ → ℝ, 0 ≤ q0 + 2 * (∑ m, X m * ct m) + ∑ m, lam m * X m ^ 2 := fun X => by
    rw [← hQ]
    positivity
  -- the eigenvalues are nonnegative
  have hlam : ∀ m, 0 ≤ lam m := by
    intro m
    have h := detect_quad_diag u 0 hM (Pi.single m (1 : ℝ) : κ → ℝ)
    simp only [Pi.zero_apply, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, Complex.zero_re,
      add_zero] at h
    have h2 : ∑ m', lam m' * ((Pi.single m (1 : ℝ) : κ → ℝ) m') ^ 2 = lam m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'
        simp [hm']
      · simp
    rw [h2] at h
    rw [← h]
    positivity
  -- a vanishing eigenvalue has no linear term
  have hct0 : ∀ m, lam m = 0 → ct m = 0 := by
    intro m hm
    by_contra hc
    have h := hQ0 (Pi.single m (-(q0 + 1) / (2 * ct m)) : κ → ℝ)
    have h1 : ∑ m', (Pi.single m (-(q0 + 1) / (2 * ct m)) : κ → ℝ) m' * ct m' =
        -(q0 + 1) / (2 * ct m) * ct m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'
        simp [hm']
      · simp
    have h2 : ∑ m', lam m' * ((Pi.single m (-(q0 + 1) / (2 * ct m)) : κ → ℝ) m') ^ 2 = 0 := by
      rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro m' _ hm'
        simp [hm']
      · simp
    rw [h1, h2] at h
    have h3 : 2 * (-(q0 + 1) / (2 * ct m) * ct m) = -(q0 + 1) := by
      field_simp
    linarith
  -- completing the squares
  have hsq : ∀ (m : κ) (Xm : ℝ), lam m * (Xm + ct m / lam m) ^ 2 =
      lam m * Xm ^ 2 + 2 * Xm * ct m + ct m ^ 2 / lam m := by
    intro m Xm
    by_cases hm : lam m = 0
    · simp [hm, hct0 m hm]
    · field_simp
      ring
  have hconst : 0 ≤ q0 - ∑ m, ct m ^ 2 / lam m := by
    have h := hQ0 fun m => -(ct m / lam m)
    have e : q0 + 2 * (∑ m, -(ct m / lam m) * ct m) + ∑ m, lam m * (-(ct m / lam m)) ^ 2 =
        q0 - ∑ m, ct m ^ 2 / lam m := by
      rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have := hsq m (-(ct m / lam m))
      rw [show -(ct m / lam m) + ct m / lam m = 0 by ring] at this
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith
    linarith
  have hlow : ∀ X : κ → ℝ, ∑ m, lam m * (X m + ct m / lam m) ^ 2 ≤
      q0 + 2 * (∑ m, X m * ct m) + ∑ m, lam m * X m ^ 2 := by
    intro X
    have e : ∑ m, lam m * (X m + ct m / lam m) ^ 2 =
        (∑ m, lam m * X m ^ 2) + 2 * (∑ m, X m * ct m) + ∑ m, ct m ^ 2 / lam m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hsq]
      ring
    linarith
  -- change of variables along the eigenbasis
  have hF_cont : Continuous F := by
    rw [hF]
    fun_prop
  have hcv : ∫ x, F x ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
      ∫ X, F (fun k => ∑ m, X m * (b m).ofLp k) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) := by
    set G : EuclideanSpace ℝ κ → ℝ := fun v => F v.ofLp with hG
    have hGc : Continuous G := hF_cont.comp (PiLp.continuous_ofLp 2 _)
    have h1 : ∫ x, F x ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
        ∫ v, G v ∂((Measure.pi fun _ : κ => gaussianReal 0 1).map (WithLp.toLp 2)) := by
      rw [integral_map (PiLp.continuous_toLp 2 _).aemeasurable hGc.aestronglyMeasurable]
    have h2 : ∫ X, F (fun k => ∑ m, X m * (b m).ofLp k)
        ∂(Measure.pi fun _ : κ => gaussianReal 0 1) =
        ∫ v, G v ∂((Measure.pi fun _ : κ => gaussianReal 0 1).map
          (fun X => ∑ m, X m • b m)) := by
      rw [integral_map (by fun_prop : Continuous fun X : κ → ℝ => ∑ m, X m • b m).aemeasurable
        hGc.aestronglyMeasurable]
      congr 1
      funext X
      rw [hG]
      congr 1
      funext k
      simp
    rw [h1, h2, map_pi_eq_stdGaussian, stdGaussian_eq_map_pi_orthonormalBasis b]
  -- the product bound
  set f : κ → ℝ → ℝ := fun m z => Real.exp (-(t * lam m * (z + ct m / lam m) ^ 2)) with hf
  have hpt : ∀ X : κ → ℝ, F (fun k => ∑ m, X m * (b m).ofLp k) ≤ ∏ m, f m (X m) := by
    intro X
    rw [hF, hf]
    simp only
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [hQ X]
    have := hlow X
    have h2 : ∑ m, -(t * lam m * (X m + ct m / lam m) ^ 2) =
        -(t * ∑ m, lam m * (X m + ct m / lam m) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [h2]
    have := mul_le_mul_of_nonneg_left this ht
    linarith
  have hprod_int : Integrable (fun X : κ → ℝ => ∏ m, f m (X m))
      (Measure.pi fun _ : κ => gaussianReal 0 1) := by
    have hfc : ∀ m, Continuous (f m) := fun m => by rw [hf]; fun_prop
    have hpc : Continuous fun X : κ → ℝ => ∏ m, f m (X m) := by
      exact continuous_finsetProd _ fun m _ => (hfc m).comp (continuous_apply m)
    refine Integrable.of_bound hpc.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun m _ => (Real.exp_pos _).le)]
    refine Finset.prod_le_one₀ (fun m _ => (Real.exp_pos _).le) fun m _ => ?_
    rw [Real.exp_le_one_iff, neg_nonpos]
    have := hlam m
    positivity
  have hmain : ∫ x, F x ∂(Measure.pi fun _ : κ => gaussianReal 0 1) ≤
      ∏ m, 1 / Real.sqrt (1 + 2 * (t * lam m)) := by
    rw [hcv]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => (Real.exp_pos _).le)
      hprod_int (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_fintype_prod_eq_prod (f := f)]
    refine Finset.prod_le_prod₀ (fun m _ => integral_nonneg fun z => (Real.exp_pos _).le)
      fun m _ => ?_
    have := detect_gauss_shift (t * lam m) (ct m / lam m) (mul_nonneg ht (hlam m))
    rw [hf]
    simpa [mul_assoc] using this
  -- the trace
  have htr : ∑ m, lam m = ∑ k, ∑ y, ‖u k y‖ ^ 2 := by
    have := hM.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [diag_apply, hMdef, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  refine hmain.trans ?_
  -- `∏ (1 + 2tλ_m)^{−1/2} ≤ (1 + 2t∑λ_m)^{−1/2}`
  have hpos : ∀ m, 0 < 1 + 2 * (t * lam m) := fun m => by
    have := mul_nonneg ht (hlam m)
    linarith
  have hP : 1 + 2 * t * ∑ k, ∑ y, ‖u k y‖ ^ 2 ≤ ∏ m, (1 + 2 * (t * lam m)) := by
    have := detect_prod_one_add Finset.univ (fun m => 2 * (t * lam m))
      (fun m => by have := mul_nonneg ht (hlam m); linarith)
    rw [← htr, Finset.mul_sum]
    convert this using 2
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hB : 0 < 1 + 2 * t * ∑ k, ∑ y, ‖u k y‖ ^ 2 := by positivity
  have hprod : ∏ m, 1 / Real.sqrt (1 + 2 * (t * lam m)) =
      1 / Real.sqrt (∏ m, (1 + 2 * (t * lam m))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun m _ => (hpos m).le)
      (Finset.prod_nonneg fun m _ => Real.sqrt_nonneg _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [Real.mul_self_sqrt (hpos m).le]
  rw [hprod]
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 hB)
  exact Real.sqrt_le_sqrt hP

/-! ### The complex Gaussian -/

/-- `(a, b) ↦ (a + ib)/√2`. -/
def detect_toC (p : ℝ × ℝ) : ℂ :=
  ((p.1 / Real.sqrt 2 : ℝ) : ℂ) + ((p.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

/-- The map `(a, b) ↦ (a + ib)/√2` is continuous. -/
theorem detect_toC_continuous : Continuous detect_toC := by
  unfold detect_toC
  fun_prop

/-- The complex Gaussian is the image of two independent standard Gaussians. -/
theorem detect_cGauss_eq :
    cGauss = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map detect_toC := by
  have hhalf : gaussianReal 0 (1 / 2) =
      (gaussianReal 0 1).map (fun x => (Real.sqrt 2)⁻¹ * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [inv_pow, Real.sq_sqrt]
  have hmk : Measurable fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
    have h : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = Complex.measurableEquivRealProd.symm := by
      funext p
      simp
    rw [h]
    exact Complex.measurableEquivRealProd.symm.measurable
  rw [cGauss, hhalf, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map hmk (by fun_prop)]
  congr 1
  funext p
  apply Complex.ext <;> simp only [detect_toC, Function.comp_apply, Prod.map_fst, Prod.map_snd,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im] <;> ring

/-- The complex Gaussian is a probability measure. -/
theorem detect_cGauss_prob : IsProbabilityMeasure cGauss := by
  rw [detect_cGauss_eq]
  infer_instance

attribute [local instance] detect_cGauss_prob

/-- Integrals against the complex Gaussian in real coordinates. -/
theorem detect_integral_cGauss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Continuous f) :
    ∫ h, f h ∂cGauss = ∫ p, f (detect_toC p) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [detect_cGauss_eq, integral_map detect_toC_continuous.aemeasurable hf.aestronglyMeasurable]

/-- Integrability against the complex Gaussian in real coordinates. -/
theorem detect_integrable_cGauss {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : Continuous f)
    (h : Integrable (fun p => f (detect_toC p)) ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    Integrable f cGauss := by
  rw [detect_cGauss_eq]
  exact (integrable_map_measure hf.aestronglyMeasurable
    detect_toC_continuous.aemeasurable).2 h

/-- `E x⁴ ≤ 3e²` for a standard Gaussian. -/
theorem detect_gauss_four :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) ∧
      ∫ x, x ^ 4 ∂(gaussianReal 0 1) ≤ 3 * Real.exp 2 := by
  have hp : ∀ x : ℝ, x ^ 4 ≤ 3 / 2 * (Real.exp (2 * x) + Real.exp (-2 * x)) := by
    intro x
    have h := Real.pow_div_factorial_le_exp _ (abs_nonneg (2 * x)) 4
    have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4] at h
    have hab : |2 * x| ^ 4 = 16 * x ^ 4 := by
      rw [show |2 * x| ^ 4 = (|2 * x| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [hab] at h
    have hexp : Real.exp |2 * x| ≤ Real.exp (2 * x) + Real.exp (-2 * x) := by
      rcases abs_cases (2 * x) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
        have := Real.exp_pos (-2 * x)
        linarith
      · rw [h1, show -(2 * x) = -2 * x by ring]
        have := Real.exp_pos (2 * x)
        linarith
    linarith
  have hi2 : Integrable (fun x : ℝ => Real.exp (2 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 2
  have hi2' : Integrable (fun x : ℝ => Real.exp (-2 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-2)
  have hm : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    intro t
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simpa [mgf] using this
  have hint : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    refine ((hi2.add hi2').const_mul (3 / 2)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hp x
  refine ⟨hint, ?_⟩
  calc ∫ x, x ^ 4 ∂(gaussianReal 0 1)
      ≤ ∫ x, 3 / 2 * (Real.exp (2 * x) + Real.exp (-2 * x)) ∂(gaussianReal 0 1) :=
        integral_mono hint ((hi2.add hi2').const_mul _) hp
    _ = 3 * Real.exp 2 := by
        rw [integral_const_mul, integral_add hi2 hi2', hm, hm]
        norm_num
        ring

/-- `E x = 0` and `E x² = 1` for a standard Gaussian. -/
theorem detect_gauss_two :
    ∫ x, x ∂(gaussianReal 0 1) = 0 ∧ ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 ∧
      Integrable (fun x : ℝ => x) (gaussianReal 0 1) ∧
      Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  have h1 : ∫ x, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hL2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hv := variance_eq_sub hL2
  rw [variance_id_gaussianReal] at hv
  have hi1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have := hL2.integrable_norm_pow (p := 2) (by norm_num)
    simpa using this
  refine ⟨h1, ?_, hi1, hi2⟩
  simp only [id, Pi.pow_apply] at hv
  rw [h1] at hv
  simp at hv
  linarith

/-- `‖(a + ib)/√2 + μ‖² = (a/√2 + Re μ)² + (b/√2 + Im μ)²`. -/
theorem detect_toC_norm (p : ℝ × ℝ) (μ : ℂ) :
    ‖detect_toC p + μ‖ ^ 2 = (p.1 / Real.sqrt 2 + μ.re) ^ 2 + (p.2 / Real.sqrt 2 + μ.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [detect_toC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

/-- `∫ (a x² + b x + c) dN(0,1) = a + c`. -/
theorem detect_gauss_poly (a b c : ℝ) :
    Integrable (fun x : ℝ => a * x ^ 2 + b * x + c) (gaussianReal 0 1) ∧
      ∫ x, (a * x ^ 2 + b * x + c) ∂(gaussianReal 0 1) = a + c := by
  obtain ⟨hE1, hE2, hI1, hI2⟩ := detect_gauss_two
  have h1 : Integrable (fun x : ℝ => a * x ^ 2 + b * x) (gaussianReal 0 1) :=
    (hI2.const_mul a).add (hI1.const_mul b)
  refine ⟨h1.add (integrable_const c), ?_⟩
  rw [integral_add h1 (integrable_const c), integral_add (hI2.const_mul a) (hI1.const_mul b),
    integral_const_mul, integral_const_mul, hE1, hE2]
  simp

/-- Moments of the complex Gaussian shifted by `μ`, `‖μ‖ ≤ 1`: mean zero, second moment at
most `2`, fourth moment at most `190`. -/
theorem detect_cGauss_moments (μ : ℂ) (hμ : ‖μ‖ ≤ 1) :
    ∫ h, h ∂cGauss = 0 ∧ Integrable (fun h : ℂ => h) cGauss ∧
      Integrable (fun h : ℂ => ‖h + μ‖ ^ 2) cGauss ∧ ∫ h, ‖h + μ‖ ^ 2 ∂cGauss ≤ 2 ∧
      Integrable (fun h : ℂ => ‖h + μ‖ ^ 4) cGauss ∧ ∫ h, ‖h + μ‖ ^ 4 ∂cGauss ≤ 190 := by
  set ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1) with hν
  obtain ⟨hE1, hE2, hI1, hI2⟩ := detect_gauss_two
  obtain ⟨hI4, hE4⟩ := detect_gauss_four
  have hpair : ∀ A B : ℝ → ℝ, Integrable A (gaussianReal 0 1) →
      Integrable B (gaussianReal 0 1) →
      Integrable (fun p : ℝ × ℝ => A p.1 + B p.2) ν ∧
        ∫ p, (A p.1 + B p.2) ∂ν = ∫ x, A x ∂(gaussianReal 0 1) + ∫ x, B x ∂(gaussianReal 0 1) := by
    intro A B hA hB
    have hA' : Integrable (fun p : ℝ × ℝ => A p.1) ν := hA.comp_fst _
    have hB' : Integrable (fun p : ℝ × ℝ => B p.2) ν := hB.comp_snd _
    refine ⟨hA'.add hB', ?_⟩
    rw [integral_add hA' hB', hν, integral_fun_fst, integral_fun_snd]
    simp
  have hss : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- the mean
  have hcont : Continuous fun h : ℂ => h := continuous_id
  have i1 : Integrable (fun p : ℝ × ℝ => p.1) ν := hI1.comp_fst _
  have i2 : Integrable (fun p : ℝ × ℝ => p.2) ν := hI1.comp_snd _
  have j1 : Integrable (fun p : ℝ × ℝ => (((p.1 / Real.sqrt 2 : ℝ)) : ℂ)) ν :=
    (i1.div_const _).ofReal
  have j2 : Integrable (fun p : ℝ × ℝ => (((p.2 / Real.sqrt 2 : ℝ)) : ℂ) * Complex.I) ν :=
    ((i2.div_const _).ofReal).mul_const _
  have hiC : Integrable (fun p => detect_toC p) ν := j1.add j2
  have hmean : ∫ h, h ∂cGauss = 0 := by
    rw [detect_integral_cGauss hcont]
    simp only [detect_toC]
    rw [integral_add j1 j2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_div, integral_div, hν, integral_fun_fst (fun x : ℝ => x),
      integral_fun_snd (fun x : ℝ => x), hE1]
    simp
  -- the second moment
  set A : ℝ → ℝ := fun x => 1 / 2 * x ^ 2 + 2 * μ.re / Real.sqrt 2 * x + μ.re ^ 2 with hA
  set B : ℝ → ℝ := fun x => 1 / 2 * x ^ 2 + 2 * μ.im / Real.sqrt 2 * x + μ.im ^ 2 with hB
  have hsq : ∀ p : ℝ × ℝ, ‖detect_toC p + μ‖ ^ 2 = A p.1 + B p.2 := by
    intro p
    rw [detect_toC_norm, hA, hB, add_sq, add_sq, div_pow, div_pow, hss]
    ring
  obtain ⟨iA, eA⟩ := detect_gauss_poly (1 / 2) (2 * μ.re / Real.sqrt 2) (μ.re ^ 2)
  obtain ⟨iB, eB⟩ := detect_gauss_poly (1 / 2) (2 * μ.im / Real.sqrt 2) (μ.im ^ 2)
  obtain ⟨iAB, eAB⟩ := hpair A B iA iB
  have hc2 : Continuous fun h : ℂ => ‖h + μ‖ ^ 2 := by fun_prop
  have hi2r : Integrable (fun p : ℝ × ℝ => ‖detect_toC p + μ‖ ^ 2) ν := by
    simp_rw [hsq]
    exact iAB
  have hint2 : Integrable (fun h : ℂ => ‖h + μ‖ ^ 2) cGauss :=
    detect_integrable_cGauss hc2 hi2r
  have hval2 : ∫ h, ‖h + μ‖ ^ 2 ∂cGauss = 1 + ‖μ‖ ^ 2 := by
    rw [detect_integral_cGauss hc2]
    simp_rw [hsq]
    rw [eAB, eA, eB, Complex.sq_norm, Complex.normSq_apply]
    ring
  -- the fourth moment
  have hc4 : Continuous fun h : ℂ => ‖h + μ‖ ^ 4 := by fun_prop
  set A4 : ℝ → ℝ := fun x => 4 * x ^ 4 + 4 with hA4
  have hpt4 : ∀ p : ℝ × ℝ, ‖detect_toC p + μ‖ ^ 4 ≤ A4 p.1 + A4 p.2 := by
    intro p
    have hn : ‖detect_toC p‖ ^ 2 = p.1 ^ 2 / 2 + p.2 ^ 2 / 2 := by
      have := detect_toC_norm p 0
      simp only [add_zero, Complex.zero_re, Complex.zero_im] at this
      rw [this, div_pow, div_pow, hss]
    have h1 : ‖detect_toC p + μ‖ ≤ ‖detect_toC p‖ + 1 := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖detect_toC p + μ‖ ^ 4 ≤ (‖detect_toC p‖ + 1) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 4
    have h3 : (‖detect_toC p‖ + 1) ^ 4 ≤ 8 * (‖detect_toC p‖ ^ 2) ^ 2 + 8 := by
      have hx := norm_nonneg (detect_toC p)
      nlinarith [sq_nonneg (‖detect_toC p‖ - 1), sq_nonneg (‖detect_toC p‖ ^ 2 - 1),
        sq_nonneg (‖detect_toC p‖ + 1), mul_nonneg hx (sq_nonneg (‖detect_toC p‖ - 1))]
    rw [hn] at h3
    rw [hA4]
    nlinarith [sq_nonneg (p.1 ^ 2 - p.2 ^ 2)]
  have iA4 : Integrable A4 (gaussianReal 0 1) := (hI4.const_mul 4).add (integrable_const 4)
  obtain ⟨iAA, eAA⟩ := hpair A4 A4 iA4 iA4
  have hi4r : Integrable (fun p : ℝ × ℝ => ‖detect_toC p + μ‖ ^ 4) ν :=
    iAA.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt4 p)
  have hint4 : Integrable (fun h : ℂ => ‖h + μ‖ ^ 4) cGauss :=
    detect_integrable_cGauss hc4 hi4r
  have hval4 : ∫ h, ‖h + μ‖ ^ 4 ∂cGauss ≤ 190 := by
    rw [detect_integral_cGauss hc4]
    refine (integral_mono hi4r iAA hpt4).trans ?_
    have eA4 : ∫ x, A4 x ∂(gaussianReal 0 1) ≤ 12 * Real.exp 2 + 4 := by
      rw [hA4, integral_add (hI4.const_mul 4) (integrable_const 4), integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    rw [eAA]
    have he : Real.exp 2 < 7.39 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]
      nlinarith [Real.exp_pos 1]
    linarith
  refine ⟨hmean, ?_, hint2, ?_, hint4, hval4⟩
  · exact detect_integrable_cGauss hcont hiC
  · rw [hval2]
    nlinarith [norm_nonneg μ]

/-- The product of complex Gaussians is the image of a standard real Gaussian vector. -/
theorem detect_pi_cGauss (N : ℕ) :
    (Measure.pi fun _ : Fin N => cGauss) =
      (Measure.pi fun _ : Fin N ⊕ Fin N => gaussianReal 0 1).map
        (fun x i => detect_toC (x (Sum.inl i), x (Sum.inr i))) := by
  set e1 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N ⊕ Fin N => ℝ)
  set e2 := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)
  have h1 : (Measure.pi fun _ : Fin N ⊕ Fin N => gaussianReal 0 1).map e1 =
      (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    (measurePreserving_sumPiEquivProdPi _).map_eq
  have h2 : ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin N => gaussianReal 0 1)).map e2.symm =
      Measure.pi fun _ : Fin N => (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    (MeasurePreserving.symm e2
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) _ _)).map_eq
  have hg : Measurable fun (q : Fin N → ℝ × ℝ) (i : Fin N) => detect_toC (q i) :=
    (continuous_pi fun i => detect_toC_continuous.comp (continuous_apply i)).measurable
  have h3 : (Measure.pi fun _ : Fin N => (gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun q i => detect_toC (q i)) = Measure.pi fun _ : Fin N => cGauss := by
    rw [Measure.pi_map_pi (fun _ => detect_toC_continuous.aemeasurable), detect_cGauss_eq]
  rw [← h3, ← h2, ← h1, Measure.map_map hg e2.symm.measurable,
    Measure.map_map (hg.comp e2.symm.measurable) e1.measurable]
  rfl

/-- For independent complex Gaussians `h_i`, vectors `v_i ∈ ℂ^Y` and `w ∈ ℂ^Y`:
`E exp(−t‖w + ∑_i h_i v_i‖²) ≤ (1 + 2t∑_{i,y}|v_{iy}|²)^{−1/2}`. -/
theorem detect_cgauss_quad {N : ℕ} {Y : Type*} [Fintype Y] (v : Fin N → Y → ℂ) (w : Y → ℂ)
    (t : ℝ) (ht : 0 ≤ t) :
    ∫ h, Real.exp (-(t * ∑ y, ‖w y + ∑ i, h i * v i y‖ ^ 2))
        ∂(Measure.pi fun _ : Fin N => cGauss) ≤
      1 / Real.sqrt (1 + 2 * t * ∑ i, ∑ y, ‖v i y‖ ^ 2) := by
  have hmeas : Measurable fun (x : Fin N ⊕ Fin N → ℝ) (i : Fin N) =>
      detect_toC (x (Sum.inl i), x (Sum.inr i)) :=
    (continuous_pi fun i => detect_toC_continuous.comp
      ((continuous_apply _).prodMk (continuous_apply _))).measurable
  have hcont : Continuous fun h : Fin N → ℂ =>
      Real.exp (-(t * ∑ y, ‖w y + ∑ i, h i * v i y‖ ^ 2)) := by fun_prop
  rw [detect_pi_cGauss, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  set u : Fin N ⊕ Fin N → Y → ℂ :=
    Sum.elim (fun i y => v i y / Real.sqrt 2) (fun i y => Complex.I * v i y / Real.sqrt 2)
    with hu
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  have key : ∀ (x : Fin N ⊕ Fin N → ℝ) (y : Y),
      ∑ i, detect_toC (x (Sum.inl i), x (Sum.inr i)) * v i y = ∑ k, (x k : ℂ) * u k y := by
    intro x y
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu, Sum.elim_inl, Sum.elim_inr, detect_toC]
    push_cast
    field_simp
  have hnorm : ∑ k, ∑ y, ‖u k y‖ ^ 2 = ∑ i, ∑ y, ‖v i y‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hu, Sum.elim_inl, Sum.elim_inr, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), div_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  have := detect_gauss_quad u w t ht
  rw [hnorm] at this
  refine le_of_eq_of_le ?_ this
  congr 1
  funext x
  simp only [key]

/-! ### Sums of independent variables -/

/-- `|f|^k` is integrable for `k ≤ 4` when `f ∈ L⁴` on a probability space. -/
theorem detect_memLp_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 4 P) (k : ℕ) (hk : k ≤ 4) : Integrable (fun ω => f ω ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hk' : MemLp f (k : ENNReal) P := hf.mono_exponent (by exact_mod_cast hk)
  have h := hk'.integrable_norm_pow hk0.ne'
  refine h.mono' (hf.aestronglyMeasurable.pow k) (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_pow]

/-- Second and fourth moments of a sum of independent centered real variables. -/
theorem detect_indep_four {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (hind : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (h4 : ∀ i, MemLp (X i) 4 P)
    (s : Finset ι) :
    MemLp (fun ω => ∑ i ∈ s, X i ω) 4 P ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂P ≤
        ∑ i ∈ s, ∫ ω, X i ω ^ 4 ∂P + 3 * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨memLp_const 0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hS4, hS2, hS4'⟩ := ih
    set S : Ω → ℝ := fun ω => ∑ i ∈ s, X i ω with hSdef
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hmeas i
    have hind' : IndepFun S (X a) P := by
      have := hind.indepFun_finsetSum_of_notMem hmeas ha
      convert this using 1
      funext ω
      simp [hSdef, Finset.sum_apply]
    have hmul : ∀ j k : ℕ, j ≤ 4 → k ≤ 4 →
        Integrable (fun ω => S ω ^ j * X a ω ^ k) P ∧
          ∫ ω, S ω ^ j * X a ω ^ k ∂P = (∫ ω, S ω ^ j ∂P) * ∫ ω, X a ω ^ k ∂P := by
      intro j k hj hk
      have hI : IndepFun (fun ω => S ω ^ j) (fun ω => X a ω ^ k) P :=
        hind'.comp (measurable_id.pow_const j) (measurable_id.pow_const k)
      refine ⟨hI.integrable_mul (detect_memLp_pow hS4 j hj) (detect_memLp_pow (h4 a) k hk), ?_⟩
      exact hI.integral_mul_eq_mul_integral (hSm.pow_const j).aestronglyMeasurable
        ((hmeas a).pow_const k).aestronglyMeasurable
    have hES : ∫ ω, S ω ∂P = 0 := by
      rw [hSdef, integral_finsetSum _ fun i _ => (h4 i).integrable (by norm_num)]
      exact Finset.sum_eq_zero fun i _ => h0 i
    have hsum : ∀ ω, ∑ i ∈ insert a s, X i ω = S ω + X a ω := fun ω => by
      rw [Finset.sum_insert ha, add_comm]
    simp only [hsum]
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨hS4.add (h4 a), ?_, ?_⟩
    · have e : (fun ω => (S ω + X a ω) ^ 2) = fun ω =>
          ∑ k ∈ Finset.range 3, S ω ^ k * X a ω ^ (2 - k) * (Nat.choose 2 k : ℝ) := by
        funext ω
        rw [add_pow]
      rw [e, integral_finsetSum _ fun k hk => (hmul k (2 - k) (by simp at hk; omega)
        (by omega)).1.mul_const _]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, integral_mul_const]
      rw [(hmul 0 2 (by norm_num) (by norm_num)).2, (hmul 1 1 (by norm_num) (by norm_num)).2,
        (hmul 2 0 (by norm_num) (by norm_num)).2, hS2]
      simp only [pow_zero, pow_one, h0 a, hES]
      simp
    · have e : (fun ω => (S ω + X a ω) ^ 4) = fun ω =>
          ∑ k ∈ Finset.range 5, S ω ^ k * X a ω ^ (4 - k) * (Nat.choose 4 k : ℝ) := by
        funext ω
        rw [add_pow]
      rw [e, integral_finsetSum _ fun k hk => (hmul k (4 - k) (by simp at hk; omega)
        (by omega)).1.mul_const _]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, integral_mul_const]
      rw [(hmul 0 4 (by norm_num) (by norm_num)).2, (hmul 1 3 (by norm_num) (by norm_num)).2,
        (hmul 2 2 (by norm_num) (by norm_num)).2, (hmul 3 1 (by norm_num) (by norm_num)).2,
        (hmul 4 0 (by norm_num) (by norm_num)).2, hS2]
      simp only [pow_zero, pow_one, h0 a, hES]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul, mul_zero,
        zero_mul, zero_add, add_zero]
      have hX2 : 0 ≤ ∫ ω, X a ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      have hS2' : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
      norm_num [Nat.choose]
      nlinarith [hS4']

/-- `∫ (W − EW)² = ∫ W² − (EW)²` on a probability space. -/
theorem detect_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : Integrable W P) (hW2 : Integrable (fun ω => W ω ^ 2) P) :
    ∫ ω, (W ω - ∫ ω', W ω' ∂P) ^ 2 ∂P = ∫ ω, W ω ^ 2 ∂P - (∫ ω, W ω ∂P) ^ 2 := by
  set m := ∫ ω', W ω' ∂P
  have e : (fun ω => (W ω - m) ^ 2) = fun ω => W ω ^ 2 + (-(2 * m) * W ω + m ^ 2) := by
    funext ω; ring
  have h1 : Integrable (fun ω => -(2 * m) * W ω + m ^ 2) P :=
    (hW.const_mul _).add (integrable_const _)
  rw [e, integral_add hW2 h1, integral_add (hW.const_mul _) (integrable_const _),
    integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- `(EW)² ≤ EW²` on a probability space. -/
theorem detect_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW : Integrable W P) (hW2 : Integrable (fun ω => W ω ^ 2) P) :
    (∫ ω, W ω ∂P) ^ 2 ≤ ∫ ω, W ω ^ 2 ∂P := by
  have h := detect_var hW hW2
  have : 0 ≤ ∫ ω, (W ω - ∫ ω', W ω' ∂P) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- Second and fourth moments of a sum of independent centered complex variables. -/
theorem detect_complex_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] (Z : ι → Ω → ℂ) (hind : iIndepFun Z P)
    (hmeas : ∀ i, Measurable (Z i)) (h0 : ∀ i, ∫ ω, Z i ω ∂P = 0) (h4 : ∀ i, MemLp (Z i) 4 P) :
    Integrable (fun ω => ‖∑ i, Z i ω‖ ^ 2) P ∧
      ∫ ω, ‖∑ i, Z i ω‖ ^ 2 ∂P = ∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P ∧
      Integrable (fun ω => ‖∑ i, Z i ω‖ ^ 4) P ∧
      ∫ ω, ‖∑ i, Z i ω‖ ^ 4 ∂P ≤
        2 * ∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂P + 6 * (∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P) ^ 2 := by
  set R : ι → Ω → ℝ := fun i ω => (Z i ω).re with hR
  set I : ι → Ω → ℝ := fun i ω => (Z i ω).im with hI
  have hRind : iIndepFun R P := hind.comp (fun _ => Complex.re) fun _ => Complex.measurable_re
  have hIind : iIndepFun I P := hind.comp (fun _ => Complex.im) fun _ => Complex.measurable_im
  have hRm : ∀ i, Measurable (R i) := fun i => Complex.measurable_re.comp (hmeas i)
  have hIm : ∀ i, Measurable (I i) := fun i => Complex.measurable_im.comp (hmeas i)
  have hR4 : ∀ i, MemLp (R i) 4 P := fun i => (h4 i).re
  have hI4 : ∀ i, MemLp (I i) 4 P := fun i => (h4 i).im
  have hR0 : ∀ i, ∫ ω, R i ω ∂P = 0 := fun i => by
    have := integral_re (𝕜 := ℂ) ((h4 i).integrable (by norm_num))
    rw [h0 i] at this
    simpa [hR] using this
  have hI0 : ∀ i, ∫ ω, I i ω ∂P = 0 := fun i => by
    have := integral_im (𝕜 := ℂ) ((h4 i).integrable (by norm_num))
    rw [h0 i] at this
    simpa [hI] using this
  obtain ⟨sR4, sR2, sR4'⟩ := detect_indep_four R hRind hRm hR0 hR4 Finset.univ
  obtain ⟨sI4, sI2, sI4'⟩ := detect_indep_four I hIind hIm hI0 hI4 Finset.univ
  have hnorm2 : ∀ ω, ‖∑ i, Z i ω‖ ^ 2 = (∑ i, R i ω) ^ 2 + (∑ i, I i ω) ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    ring
  have iR2 : Integrable (fun ω => (∑ i, R i ω) ^ 2) P := detect_memLp_pow sR4 2 (by norm_num)
  have iI2 : Integrable (fun ω => (∑ i, I i ω) ^ 2) P := detect_memLp_pow sI4 2 (by norm_num)
  have iR4 : Integrable (fun ω => (∑ i, R i ω) ^ 4) P := detect_memLp_pow sR4 4 le_rfl
  have iI4 : Integrable (fun ω => (∑ i, I i ω) ^ 4) P := detect_memLp_pow sI4 4 le_rfl
  have hn2 : ∀ i ω, ‖Z i ω‖ ^ 2 = R i ω ^ 2 + I i ω ^ 2 := fun i ω => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have jR2 : ∀ i, Integrable (fun ω => R i ω ^ 2) P := fun i =>
    detect_memLp_pow (hR4 i) 2 (by norm_num)
  have jI2 : ∀ i, Integrable (fun ω => I i ω ^ 2) P := fun i =>
    detect_memLp_pow (hI4 i) 2 (by norm_num)
  have jR4 : ∀ i, Integrable (fun ω => R i ω ^ 4) P := fun i => detect_memLp_pow (hR4 i) 4 le_rfl
  have jI4 : ∀ i, Integrable (fun ω => I i ω ^ 4) P := fun i => detect_memLp_pow (hI4 i) 4 le_rfl
  have hZ2 : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = ∫ ω, R i ω ^ 2 ∂P + ∫ ω, I i ω ^ 2 ∂P := fun i => by
    simp_rw [hn2]
    exact integral_add (jR2 i) (jI2 i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hnorm2]
    exact iR2.add iI2
  · simp_rw [hnorm2]
    rw [integral_add iR2 iI2, sR2, sI2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hZ2 i).symm
  · have hb : ∀ ω, ‖∑ i, Z i ω‖ ^ 4 ≤ 2 * (∑ i, R i ω) ^ 4 + 2 * (∑ i, I i ω) ^ 4 := fun ω => by
      have := hnorm2 ω
      have e : ‖∑ i, Z i ω‖ ^ 4 = (‖∑ i, Z i ω‖ ^ 2) ^ 2 := by ring
      rw [e, this]
      nlinarith [sq_nonneg ((∑ i, R i ω) ^ 2 - (∑ i, I i ω) ^ 2)]
    refine ((iR4.const_mul 2).add (iI4.const_mul 2)).mono'
      ((continuous_norm.pow 4).measurable.comp
        (Finset.measurable_sum _ fun i _ => hmeas i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb ω
  · have hb : ∀ ω, ‖∑ i, Z i ω‖ ^ 4 ≤ 2 * (∑ i, R i ω) ^ 4 + 2 * (∑ i, I i ω) ^ 4 := fun ω => by
      have := hnorm2 ω
      have e : ‖∑ i, Z i ω‖ ^ 4 = (‖∑ i, Z i ω‖ ^ 2) ^ 2 := by ring
      rw [e, this]
      nlinarith [sq_nonneg ((∑ i, R i ω) ^ 2 - (∑ i, I i ω) ^ 2)]
    have iRI : Integrable (fun ω => 2 * (∑ i, R i ω) ^ 4 + 2 * (∑ i, I i ω) ^ 4) P :=
      (iR4.const_mul 2).add (iI4.const_mul 2)
    have hmZ : ∀ i, Measurable fun ω => ‖Z i ω‖ := fun i =>
      continuous_norm.measurable.comp (hmeas i)
    have iZ2 : ∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 2) P := fun i => by
      simp_rw [hn2]
      exact (jR2 i).add (jI2 i)
    have iZ4 : ∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 4) P := fun i =>
      ((h4 i).integrable_norm_pow (p := 4) (by norm_num))
    have hc : ∀ i, ∫ ω, R i ω ^ 4 ∂P + ∫ ω, I i ω ^ 4 ∂P ≤ ∫ ω, ‖Z i ω‖ ^ 4 ∂P := fun i => by
      rw [← integral_add (jR4 i) (jI4 i)]
      refine integral_mono ((jR4 i).add (jI4 i)) (iZ4 i) fun ω => ?_
      have e : ‖Z i ω‖ ^ 4 = (‖Z i ω‖ ^ 2) ^ 2 := by ring
      have key : R i ω ^ 4 + I i ω ^ 4 ≤ ‖Z i ω‖ ^ 4 := by
        rw [e, hn2]
        nlinarith [mul_nonneg (sq_nonneg (R i ω)) (sq_nonneg (I i ω))]
      exact key
    set S2 : ℝ := ∑ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P
    have hAB : (∑ i, ∫ ω, R i ω ^ 2 ∂P) ^ 2 + (∑ i, ∫ ω, I i ω ^ 2 ∂P) ^ 2 ≤ S2 ^ 2 := by
      have e : S2 = (∑ i, ∫ ω, R i ω ^ 2 ∂P) + ∑ i, ∫ ω, I i ω ^ 2 ∂P := by
        simp only [S2, hZ2, Finset.sum_add_distrib]
      have hA : 0 ≤ ∑ i, ∫ ω, R i ω ^ 2 ∂P :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
      have hB : 0 ≤ ∑ i, ∫ ω, I i ω ^ 2 ∂P :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
      rw [e]
      nlinarith
    have hC : ∑ i, ∫ ω, R i ω ^ 4 ∂P + ∑ i, ∫ ω, I i ω ^ 4 ∂P ≤ ∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂P := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hc i
    calc ∫ ω, ‖∑ i, Z i ω‖ ^ 4 ∂P
        ≤ ∫ ω, (2 * (∑ i, R i ω) ^ 4 + 2 * (∑ i, I i ω) ^ 4) ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity) iRI
            (Filter.Eventually.of_forall hb)
      _ = 2 * ∫ ω, (∑ i, R i ω) ^ 4 ∂P + 2 * ∫ ω, (∑ i, I i ω) ^ 4 ∂P := by
          rw [integral_add (iR4.const_mul 2) (iI4.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 * ∑ i, ∫ ω, ‖Z i ω‖ ^ 4 ∂P + 6 * S2 ^ 2 := by
          nlinarith

end

/-! ### Moments of the probe outputs -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob

/-- Singletons of the torus coordinates are measurable for the discrete σ-algebra. -/
theorem detect_singleton {l : ℕ} : MeasurableSingletonClass (ZMod l) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

attribute [local instance] detect_singleton

variable {l : ℕ} [NeZero l]

/-- Every function on the sites is measurable. -/
theorem detect_meas_site {β : Type*} [MeasurableSpace β] (f : Site l → β) : Measurable f :=
  measurable_of_countable f

/-- A function of a label and a continuous function of the Gaussian is measurable. -/
theorem detect_meas_draw {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] (f : Site l × ℂ → β) (hf : ∀ j, Continuous fun h => f (j, h)) :
    Measurable f :=
  measurable_from_prod_countable_right fun j => (hf j).measurable

/-- The draw law as a sum of images of the complex Gaussian. -/
theorem detect_drawLaw_eq (π : Site l → ℝ) (μ : Site l → ℂ) :
    drawLaw π μ = ∑ j, ENNReal.ofReal (π j) •
      cGauss.map (fun h => ((j, h + μ j) : Site l × ℂ)) := by
  unfold drawLaw
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_prod, Measure.map_map measurable_prodMk_left (measurable_add_const _)]
  rfl

omit [NeZero l] in
/-- `h ↦ (j, h + c)` is a measurable embedding. -/
theorem detect_emb (j : Site l) (c : ℂ) :
    MeasurableEmbedding (fun h : ℂ => ((j, h + c) : Site l × ℂ)) :=
  (measurableEmbedding_prodMk_left j).comp (MeasurableEquiv.addRight c).measurableEmbedding

/-- Integrals against one draw: `∫ f d(draw) = ∑_j π_j ∫ f(j, h + μ_j) dcGauss(h)`. -/
theorem detect_draw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j) (f : Site l × ℂ → E)
    (hf : ∀ j, Integrable (fun h => f (j, h + μ j)) cGauss) :
    Integrable f (drawLaw π μ) ∧
      ∫ p, f p ∂drawLaw π μ = ∑ j, π j • ∫ h, f (j, h + μ j) ∂cGauss := by
  have hI : ∀ j, Integrable f (cGauss.map fun h => ((j, h + μ j) : Site l × ℂ)) := fun j =>
    ((detect_emb j (μ j)).integrable_map_iff).2 (hf j)
  rw [detect_drawLaw_eq]
  refine ⟨integrable_finsetSum_measure.2 fun j _ => (hI j).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_finsetSum_measure fun j _ => (hI j).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, (detect_emb j (μ j)).integral_map, ENNReal.toReal_ofReal (hπ j)]

/-- The draw law is a probability measure when `π` is a probability vector. -/
theorem detect_drawLaw_prob (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) : IsProbabilityMeasure (drawLaw π μ) := by
  have h := (detect_draw_integral π μ hπ (fun _ => (1 : ℝ)) fun _ => integrable_const _).2
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, hs] at h
  constructor
  have h1 : (drawLaw π μ).real Set.univ = 1 := by
    rw [← h]
  rw [← ofReal_measureReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]

/-- The law of one label. -/
def detect_label (π : Site l → ℝ) : Measure (Site l) :=
  ∑ j, ENNReal.ofReal (π j) • Measure.dirac j

/-- The label law is a probability measure when `π` is a probability vector. -/
theorem detect_label_prob (π : Site l → ℝ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1) :
    IsProbabilityMeasure (detect_label π) := by
  constructor
  simp only [detect_label, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hπ j, hs, ENNReal.ofReal_one]

/-- The label law is finite. -/
theorem detect_label_finite (π : Site l → ℝ) : IsFiniteMeasure (detect_label π) := by
  constructor
  simp only [detect_label, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

attribute [local instance] detect_label_finite

/-- One draw is a label followed by a shifted complex Gaussian. -/
theorem detect_drawLaw_split (π : Site l → ℝ) (μ : Site l → ℂ) :
    drawLaw π μ = ((detect_label π).prod cGauss).map
      (fun p : Site l × ℂ => (p.1, p.2 + μ p.1)) := by
  have hF : Measurable fun p : Site l × ℂ => (p.1, p.2 + μ p.1) :=
    measurable_fst.prodMk (measurable_snd.add ((detect_meas_site μ).comp measurable_fst))
  have hL : detect_label π = Measure.sum fun j => ENNReal.ofReal (π j) • Measure.dirac j :=
    (Measure.sum_fintype _).symm
  rw [hL, Measure.prod_sum_left, Measure.map_sum hF.aemeasurable, Measure.sum_fintype,
    detect_drawLaw_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.prod_smul_left, Measure.map_smul _ hF.aemeasurable, Measure.dirac_prod,
    Measure.map_map hF measurable_prodMk_left]
  rfl

/-- `ℙ₁` as the image of independent labels and independent complex Gaussians. -/
theorem detect_probeLaw1_split (π : Site l → ℝ) (μ : Site l → ℂ) (N : ℕ) :
    probeLaw1 π μ N = ((Measure.pi fun _ : Fin N => detect_label π).prod
      (Measure.pi fun _ : Fin N => cGauss)).map
        (fun p : (Fin N → Site l) × (Fin N → ℂ) => fun i => (p.1 i, p.2 i + μ (p.1 i))) := by
  have hF : Measurable fun p : Site l × ℂ => (p.1, p.2 + μ p.1) :=
    measurable_fst.prodMk (measurable_snd.add ((detect_meas_site μ).comp measurable_fst))
  set e := MeasurableEquiv.arrowProdEquivProdArrow (Site l) ℂ (Fin N)
  have h1 : ((Measure.pi fun _ : Fin N => detect_label π).prod
      (Measure.pi fun _ : Fin N => cGauss)).map e.symm =
      Measure.pi fun _ : Fin N => (detect_label π).prod cGauss :=
    (MeasurePreserving.symm e
      (measurePreserving_arrowProdEquivProdArrow (Site l) ℂ (Fin N) _ _)).map_eq
  have h2 : (Measure.pi fun _ : Fin N => (detect_label π).prod cGauss).map
      (fun w i => (fun p : Site l × ℂ => (p.1, p.2 + μ p.1)) (w i)) =
      Measure.pi fun _ : Fin N => drawLaw π μ := by
    rw [Measure.pi_map_pi fun _ => hF.aemeasurable, detect_drawLaw_split]
  have hG : Measurable fun (w : Fin N → Site l × ℂ) (i : Fin N) =>
      (fun p : Site l × ℂ => (p.1, p.2 + μ p.1)) (w i) :=
    measurable_pi_iff.2 fun i => hF.comp (measurable_pi_apply i)
  unfold probeLaw1
  rw [← h2, ← h1, Measure.map_map hG e.symm.measurable]
  rfl

/-- The linear statistic `Z_K(w)_x = ∑_i g_i K_{x, j_i}` of the draws `w_i = (j_i, g_i)`. -/
def detect_Z {N : ℕ} (K : Site l → Site l → ℂ) (w : Fin N → Site l × ℂ) (x : Site l) : ℂ :=
  ∑ i, (w i).2 * K x (w i).1

/-- The linear statistic is measurable. -/
theorem detect_meas_Z {N : ℕ} (K : Site l → Site l → ℂ) (x : Site l) :
    Measurable fun w : Fin N → Site l × ℂ => detect_Z K w x := by
  unfold detect_Z
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_pi_apply i).snd.mul ((detect_meas_site (K x)).comp (measurable_pi_apply i).fst)

/-- Small ball: if every column has `∑_x |K_{xj}|² = κ`, then
`ℙ₁(∑_x |Z_x|² ≤ a) ≤ e^{ta}(1 + 2tNκ)^{−1/2}`. -/
theorem detect_smallBall (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (N : ℕ) (K : Site l → Site l → ℂ) (κ : ℝ)
    (hK : ∀ j, ∑ x, ‖K x j‖ ^ 2 = κ) (a t : ℝ) (ht : 0 ≤ t) :
    probeLaw1 π μ N {w | ∑ x, ‖detect_Z K w x‖ ^ 2 ≤ a} ≤
      ENNReal.ofReal (Real.exp (t * a) / Real.sqrt (1 + 2 * t * (N * κ))) := by
  have := detect_drawLaw_prob π μ hπ hs
  have := detect_label_prob π hπ hs
  have : IsProbabilityMeasure (probeLaw1 π μ N) := by unfold probeLaw1; infer_instance
  set R : (Fin N → Site l × ℂ) → ℝ := fun w => ∑ x, ‖detect_Z K w x‖ ^ 2 with hR
  have hRm : Measurable R :=
    Finset.measurable_sum _ fun x _ => (detect_meas_Z K x).norm.pow_const 2
  have hR0 : ∀ w, 0 ≤ R w := fun w => Finset.sum_nonneg fun x _ => by positivity
  set φ : (Fin N → Site l × ℂ) → ℝ := fun w => Real.exp (-(t * R w)) with hφ
  have hφm : Measurable φ := (hRm.const_mul t).neg.exp
  have hφb : ∀ w, ‖φ w‖ ≤ 1 := fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := mul_nonneg ht (hR0 w)
    linarith
  set bnd : ℝ := 1 / Real.sqrt (1 + 2 * t * (N * κ)) with hbnd
  have hint : ∫ w, φ w ∂probeLaw1 π μ N ≤ bnd := by
    set G := fun p : (Fin N → Site l) × (Fin N → ℂ) => fun i => (p.1 i, p.2 i + μ (p.1 i))
    have hGm : Measurable G := by
      refine measurable_pi_iff.2 fun i => ?_
      exact ((measurable_pi_apply i).comp measurable_fst).prodMk
        (((measurable_pi_apply i).comp measurable_snd).add
          ((detect_meas_site μ).comp ((measurable_pi_apply i).comp measurable_fst)))
    rw [detect_probeLaw1_split, integral_map hGm.aemeasurable hφm.aestronglyMeasurable]
    have hint2 : Integrable (fun p => φ (G p)) ((Measure.pi fun _ : Fin N => detect_label π).prod
        (Measure.pi fun _ : Fin N => cGauss)) :=
      Integrable.of_bound (hφm.comp hGm).aestronglyMeasurable 1 (ae_of_all _ fun p => hφb _)
    rw [integral_prod _ hint2]
    have hin : ∀ J : Fin N → Site l, ‖∫ H, φ (G (J, H)) ∂(Measure.pi fun _ : Fin N => cGauss)‖ ≤
        bnd := by
      intro J
      have hq := detect_cgauss_quad (fun i x => K x (J i)) (fun x => ∑ i, μ (J i) * K x (J i)) t ht
      have hsum : ∑ i, ∑ y, ‖K y (J i)‖ ^ 2 = N * κ := by
        simp [hK]
      rw [hsum] at hq
      have hnn : 0 ≤ ∫ H, φ (G (J, H)) ∂(Measure.pi fun _ : Fin N => cGauss) :=
        integral_nonneg fun H => (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine le_of_eq_of_le ?_ hq
      congr 1
      funext H
      simp only [hφ, hR, G, detect_Z]
      congr 3
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin N => detect_label π)
      (ae_of_all _ hin)
    simp only [probReal_univ, mul_one] at h
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)
  have hφi : Integrable φ (probeLaw1 π μ N) :=
    Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ hφb)
  have hsub : {w | R w ≤ a} ⊆ {w | 1 ≤ Real.exp (t * a) * φ w} := by
    intro w hw
    have hw' : R w ≤ a := hw
    show 1 ≤ Real.exp (t * a) * Real.exp (-(t * R w))
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have := mul_le_mul_of_nonneg_left hw' ht
    linarith
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun w => (by positivity : (0 : ℝ) ≤ Real.exp (t * a) * φ w))
    (hφi.const_mul (Real.exp (t * a))) 1
  rw [one_mul, integral_const_mul] at hm
  calc probeLaw1 π μ N {w | R w ≤ a} ≤ probeLaw1 π μ N {w | 1 ≤ Real.exp (t * a) * φ w} :=
        measure_mono hsub
    _ = ENNReal.ofReal ((probeLaw1 π μ N).real {w | 1 ≤ Real.exp (t * a) * φ w}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (t * a) / Real.sqrt (1 + 2 * t * (N * κ))) := by
        refine ENNReal.ofReal_le_ofReal (hm.trans ?_)
        calc Real.exp (t * a) * ∫ w, φ w ∂probeLaw1 π μ N ≤ Real.exp (t * a) * bnd :=
              mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
          _ = _ := by rw [hbnd, mul_one_div]

end

/-! ### Second and fourth moments of the probe outputs -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- One draw of `W = g K_{x, j}`: integrability, mean `∑_j π_j μ_j K_{xj}`, and the second
and fourth moments. -/
theorem detect_draw_moments (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hμ : ∀ j, ‖μ j‖ ≤ 1) (k : Site l → ℂ) :
    Integrable (fun p : Site l × ℂ => p.2 * k p.1) (drawLaw π μ) ∧
      ∫ p, p.2 * k p.1 ∂drawLaw π μ = ∑ j, (π j : ℂ) * μ j * k j ∧
      Integrable (fun p : Site l × ℂ => ‖p.2 * k p.1‖ ^ 2) (drawLaw π μ) ∧
      ∫ p, ‖p.2 * k p.1‖ ^ 2 ∂drawLaw π μ ≤ 2 * ∑ j, π j * ‖k j‖ ^ 2 ∧
      Integrable (fun p : Site l × ℂ => ‖p.2 * k p.1‖ ^ 4) (drawLaw π μ) ∧
      ∫ p, ‖p.2 * k p.1‖ ^ 4 ∂drawLaw π μ ≤ 190 * ∑ j, π j * ‖k j‖ ^ 4 := by
  have mom := fun j => detect_cGauss_moments (μ j) (hμ j)
  have h1 := detect_draw_integral π μ hπ (fun p : Site l × ℂ => p.2 * k p.1) fun j => by
    have := ((mom j).2.1.add (integrable_const (μ j))).mul_const (k j)
    exact this
  have h2 := detect_draw_integral π μ hπ (fun p : Site l × ℂ => ‖p.2 * k p.1‖ ^ 2) fun j => by
    simp only [norm_mul, mul_pow]
    exact (mom j).2.2.1.mul_const _
  have h4 := detect_draw_integral π μ hπ (fun p : Site l × ℂ => ‖p.2 * k p.1‖ ^ 4) fun j => by
    simp only [norm_mul, mul_pow]
    exact (mom j).2.2.2.2.1.mul_const _
  refine ⟨h1.1, ?_, h2.1, ?_, h4.1, ?_⟩
  · rw [h1.2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∫ h, (h + μ j) * k j ∂cGauss = μ j * k j := by
      rw [integral_mul_const, integral_add (mom j).2.1 (integrable_const _), (mom j).1,
        integral_const]
      simp
    change (π j) • ∫ h, (h + μ j) * k j ∂cGauss = _
    rw [e, Complex.real_smul]
    ring
  · rw [h2.2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [norm_mul, mul_pow, smul_eq_mul]
    rw [integral_mul_const]
    have := (mom j).2.2.2.1
    have hk : 0 ≤ ‖k j‖ ^ 2 := by positivity
    nlinarith [hπ j, mul_le_mul_of_nonneg_right this hk]
  · rw [h4.2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [norm_mul, mul_pow, smul_eq_mul]
    rw [integral_mul_const]
    have := (mom j).2.2.2.2.2
    have hk : 0 ≤ ‖k j‖ ^ 4 := by positivity
    nlinarith [hπ j, mul_le_mul_of_nonneg_right this hk]

/-- The centered draw `g = W − 𝔼W` has `𝔼‖g‖² ≤ 𝔼‖W‖²` and `𝔼‖g‖⁴ ≤ 16𝔼‖W‖⁴`. -/
theorem detect_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Ω → ℂ) (hWm : Measurable W) (hW : Integrable W P)
    (hW2 : Integrable (fun ω => ‖W ω‖ ^ 2) P) (hW4 : Integrable (fun ω => ‖W ω‖ ^ 4) P) :
    Integrable (fun ω => ‖W ω - ∫ ω', W ω' ∂P‖ ^ 2) P ∧
      ∫ ω, ‖W ω - ∫ ω', W ω' ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖W ω‖ ^ 2 ∂P ∧
      Integrable (fun ω => ‖W ω - ∫ ω', W ω' ∂P‖ ^ 4) P ∧
      ∫ ω, ‖W ω - ∫ ω', W ω' ∂P‖ ^ 4 ∂P ≤ 16 * ∫ ω, ‖W ω‖ ^ 4 ∂P := by
  set m := ∫ ω', W ω' ∂P with hm
  have hn : Integrable (fun ω => ‖W ω‖) P := hW.norm
  have hm4 : ‖m‖ ^ 4 ≤ ∫ ω, ‖W ω‖ ^ 4 ∂P := by
    have a1 : ‖m‖ ≤ ∫ ω, ‖W ω‖ ∂P := norm_integral_le_integral_norm _
    have a2 : (∫ ω, ‖W ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖W ω‖ ^ 2 ∂P := detect_sq_le hn hW2
    have a3 : (∫ ω, ‖W ω‖ ^ 2 ∂P) ^ 2 ≤ ∫ ω, (‖W ω‖ ^ 2) ^ 2 ∂P := by
      refine detect_sq_le hW2 ?_
      simp_rw [← pow_mul]
      exact hW4
    have e : (fun ω => (‖W ω‖ ^ 2) ^ 2) = fun ω => ‖W ω‖ ^ 4 := by funext ω; ring
    rw [e] at a3
    have m0 : 0 ≤ ‖m‖ := norm_nonneg _
    have b0 : 0 ≤ ∫ ω, ‖W ω‖ ∂P := integral_nonneg fun _ => norm_nonneg _
    have hsq : ‖m‖ ^ 2 ≤ ∫ ω, ‖W ω‖ ^ 2 ∂P := (pow_le_pow_left₀ m0 a1 2).trans a2
    have : (‖m‖ ^ 2) ^ 2 ≤ (∫ ω, ‖W ω‖ ^ 2 ∂P) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
    nlinarith
  have hg4m : AEStronglyMeasurable (fun ω => ‖W ω - m‖ ^ 4) P :=
    ((hWm.sub_const m).norm.pow_const 4).aestronglyMeasurable
  have hb4 : ∀ ω, ‖W ω - m‖ ^ 4 ≤ 8 * ‖W ω‖ ^ 4 + 8 * ‖m‖ ^ 4 := fun ω => by
    have t := norm_sub_le (W ω) m
    have a : 0 ≤ ‖W ω‖ := norm_nonneg _
    have b : 0 ≤ ‖m‖ := norm_nonneg _
    have c : ‖W ω - m‖ ^ 4 ≤ (‖W ω‖ + ‖m‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) t 4
    nlinarith [sq_nonneg (‖W ω‖ - ‖m‖), sq_nonneg (‖W ω‖ + ‖m‖), mul_nonneg a b,
      sq_nonneg (‖W ω‖ ^ 2 - ‖m‖ ^ 2)]
  have hI4 : Integrable (fun ω => ‖W ω - m‖ ^ 4) P :=
    ((hW4.const_mul 8).add (integrable_const (8 * ‖m‖ ^ 4))).mono' hg4m
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hb4 ω)
  -- real and imaginary parts
  have hRe : Integrable (fun ω => (W ω).re) P := hW.re
  have hIm : Integrable (fun ω => (W ω).im) P := hW.im
  have hsqR : ∀ ω, (W ω).re ^ 2 ≤ ‖W ω‖ ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (W ω).im]
  have hsqI : ∀ ω, (W ω).im ^ 2 ≤ ‖W ω‖ ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (W ω).re]
  have hRe2 : Integrable (fun ω => (W ω).re ^ 2) P :=
    hW2.mono' ((Complex.measurable_re.comp hWm).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsqR ω)
  have hIm2 : Integrable (fun ω => (W ω).im ^ 2) P :=
    hW2.mono' ((Complex.measurable_im.comp hWm).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsqI ω)
  have hmre : m.re = ∫ ω, (W ω).re ∂P := by
    rw [hm]
    exact (integral_re (𝕜 := ℂ) hW).symm
  have hmim : m.im = ∫ ω, (W ω).im ∂P := by
    rw [hm]
    exact (integral_im (𝕜 := ℂ) hW).symm
  have hsplit : ∀ ω, ‖W ω - m‖ ^ 2 =
      ((W ω).re - ∫ ω', (W ω').re ∂P) ^ 2 + ((W ω).im - ∫ ω', (W ω').im ∂P) ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply, ← hmre, ← hmim, Complex.sub_re, Complex.sub_im]
    ring
  have hsplitW : ∀ ω, ‖W ω‖ ^ 2 = (W ω).re ^ 2 + (W ω).im ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hvR := detect_var hRe hRe2
  have hvI := detect_var hIm hIm2
  have iA : Integrable (fun ω => ((W ω).re - ∫ ω', (W ω').re ∂P) ^ 2) P := by
    have e : (fun ω => ((W ω).re - ∫ ω', (W ω').re ∂P) ^ 2) = fun ω =>
        (W ω).re ^ 2 + (-(2 * ∫ ω', (W ω').re ∂P) * (W ω).re + (∫ ω', (W ω').re ∂P) ^ 2) := by
      funext ω; ring
    rw [e]
    exact hRe2.add ((hRe.const_mul _).add (integrable_const _))
  have iB : Integrable (fun ω => ((W ω).im - ∫ ω', (W ω').im ∂P) ^ 2) P := by
    have e : (fun ω => ((W ω).im - ∫ ω', (W ω').im ∂P) ^ 2) = fun ω =>
        (W ω).im ^ 2 + (-(2 * ∫ ω', (W ω').im ∂P) * (W ω).im + (∫ ω', (W ω').im ∂P) ^ 2) := by
      funext ω; ring
    rw [e]
    exact hIm2.add ((hIm.const_mul _).add (integrable_const _))
  refine ⟨?_, ?_, hI4, ?_⟩
  · simp_rw [hsplit]
    exact iA.add iB
  · simp_rw [hsplit, hsplitW]
    rw [integral_add iA iB, integral_add hRe2 hIm2, hvR, hvI]
    nlinarith [sq_nonneg (∫ ω, (W ω).re ∂P), sq_nonneg (∫ ω, (W ω).im ∂P)]
  · calc ∫ ω, ‖W ω - m‖ ^ 4 ∂P ≤ ∫ ω, (8 * ‖W ω‖ ^ 4 + 8 * ‖m‖ ^ 4) ∂P :=
          integral_mono hI4 ((hW4.const_mul 8).add (integrable_const _)) hb4
      _ = 8 * ∫ ω, ‖W ω‖ ^ 4 ∂P + 8 * ‖m‖ ^ 4 := by
          rw [integral_add (hW4.const_mul 8) (integrable_const _), integral_const_mul,
            integral_const]
          simp
      _ ≤ 16 * ∫ ω, ‖W ω‖ ^ 4 ∂P := by linarith

/-- Moments of a probe output coordinate under `ℙ₁`: with `M = N∑_jπ_jμ_jK_{xj}`,
`𝔼‖Z_x − M‖² ≤ 2N∑_jπ_j‖K_{xj}‖²` and `𝔼‖Z_x − M‖⁴ ≤ (6080N + 24N²)∑_jπ_j‖K_{xj}‖⁴`. -/
theorem detect_moments (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (hμ : ∀ j, ‖μ j‖ ≤ 1) (N : ℕ) (K : Site l → Site l → ℂ) (x : Site l) :
    Integrable (fun w => ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 2)
        (probeLaw1 π μ N) ∧
      ∫ w, ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 2 ∂probeLaw1 π μ N ≤
        2 * N * ∑ j, π j * ‖K x j‖ ^ 2 ∧
      Integrable (fun w => ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 4)
        (probeLaw1 π μ N) ∧
      ∫ w, ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 4 ∂probeLaw1 π μ N ≤
        (6080 * N + 24 * N ^ 2) * ∑ j, π j * ‖K x j‖ ^ 4 := by
  have hD := detect_drawLaw_prob π μ hπ hs
  have hP : IsProbabilityMeasure (probeLaw1 π μ N) := by unfold probeLaw1; infer_instance
  set W : Site l × ℂ → ℂ := fun p => p.2 * K x p.1 with hW
  have hWm : Measurable W := detect_meas_draw W fun j => by
    simp only [hW]
    fun_prop
  obtain ⟨iW, eW, iW2, eW2, iW4, eW4⟩ := detect_draw_moments π μ hπ hμ (K x)
  obtain ⟨ig2, eg2, ig4, eg4⟩ := detect_center (P := drawLaw π μ) W hWm iW iW2 iW4
  set m₁ : ℂ := ∑ j, (π j : ℂ) * μ j * K x j with hm₁
  have hmW : ∫ p, W p ∂drawLaw π μ = m₁ := eW
  rw [hmW] at ig2 eg2 ig4 eg4
  set g : Site l × ℂ → ℂ := fun p => W p - m₁ with hg
  have hgm : Measurable g := hWm.sub_const _
  set Z : Fin N → (Fin N → Site l × ℂ) → ℂ := fun i w => g (w i) with hZ
  have hind : iIndepFun Z (probeLaw1 π μ N) :=
    iIndepFun_pi (μ := fun _ : Fin N => drawLaw π μ) (X := fun _ => g)
      fun _ => hgm.aemeasurable
  have hZm : ∀ i, Measurable (Z i) := fun i => hgm.comp (measurable_pi_apply i)
  have hev : ∀ (i : Fin N) (f : Site l × ℂ → ℝ), Measurable f →
      ∫ w, f (w i) ∂probeLaw1 π μ N = ∫ p, f p ∂drawLaw π μ := fun i f hf => by
    unfold probeLaw1
    exact integral_comp_eval (μ := fun _ : Fin N => drawLaw π μ) hf.aestronglyMeasurable
  have hZ0 : ∀ i, ∫ w, Z i w ∂probeLaw1 π μ N = 0 := fun i => by
    rw [hZ]
    simp only
    unfold probeLaw1
    rw [integral_comp_eval (μ := fun _ : Fin N => drawLaw π μ) hgm.aestronglyMeasurable, hg,
      integral_sub iW (integrable_const _), hmW, integral_const]
    simp
  have hg4 : MemLp g 4 (drawLaw π μ) := by
    have := (integrable_norm_rpow_iff (μ := drawLaw π μ) hgm.aestronglyMeasurable (p := 4)
      (by norm_num) (by norm_num)).1
    refine this ?_
    have e : (fun p => ‖g p‖ ^ (4 : ENNReal).toReal) = fun p => ‖g p‖ ^ 4 := by
      funext p
      rw [show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e]
    exact ig4
  have hZ4 : ∀ i, MemLp (Z i) 4 (probeLaw1 π μ N) := fun i =>
    hg4.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => drawLaw π μ) i)
  obtain ⟨jS2, eS2, jS4, eS4⟩ := detect_complex_sum Z hind hZm hZ0 hZ4
  have hsum : ∀ w, detect_Z K w x - N * m₁ = ∑ i, Z i w := fun w => by
    simp only [detect_Z, hZ, hg, hW, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have e2 : ∀ i, ∫ w, ‖Z i w‖ ^ 2 ∂probeLaw1 π μ N = ∫ p, ‖g p‖ ^ 2 ∂drawLaw π μ := fun i =>
    hev i (fun p => ‖g p‖ ^ 2) (hgm.norm.pow_const 2)
  have e4 : ∀ i, ∫ w, ‖Z i w‖ ^ 4 ∂probeLaw1 π μ N = ∫ p, ‖g p‖ ^ 4 ∂drawLaw π μ := fun i =>
    hev i (fun p => ‖g p‖ ^ 4) (hgm.norm.pow_const 4)
  simp only [e2, e4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at eS2 eS4
  simp_rw [hsum]
  set S2 : ℝ := ∑ j, π j * ‖K x j‖ ^ 2
  set S4 : ℝ := ∑ j, π j * ‖K x j‖ ^ 4
  have hS2 : S2 ^ 2 ≤ S4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (π j))
      (fun j => Real.sqrt (π j) * ‖K x j‖ ^ 2)
    have a : ∀ j, Real.sqrt (π j) * (Real.sqrt (π j) * ‖K x j‖ ^ 2) = π j * ‖K x j‖ ^ 2 :=
      fun j => by rw [← mul_assoc, Real.mul_self_sqrt (hπ j)]
    have b : ∀ j, Real.sqrt (π j) ^ 2 = π j := fun j => Real.sq_sqrt (hπ j)
    have c : ∀ j, (Real.sqrt (π j) * ‖K x j‖ ^ 2) ^ 2 = π j * ‖K x j‖ ^ 4 := fun j => by
      rw [mul_pow, b]; ring
    simp only [a, b, c, hs, one_mul] at h
    exact h
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have g2nn : 0 ≤ ∫ p, ‖g p‖ ^ 2 ∂drawLaw π μ := integral_nonneg fun _ => by positivity
  have g2le : ∫ p, ‖g p‖ ^ 2 ∂drawLaw π μ ≤ 2 * S2 := eg2.trans eW2
  refine ⟨jS2, ?_, jS4, ?_⟩
  · rw [eS2]
    nlinarith
  · refine eS4.trans ?_
    have h4 : ∫ p, ‖g p‖ ^ 4 ∂drawLaw π μ ≤ 16 * (190 * S4) := eg4.trans (by linarith)
    have hsq : (N * ∫ p, ‖g p‖ ^ 2 ∂drawLaw π μ) ^ 2 ≤ (N * (2 * S2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hN0 g2nn) (mul_le_mul_of_nonneg_left g2le hN0) 2
    have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun j _ => mul_nonneg (hπ j) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hS2 (sq_nonneg (N : ℝ))]

end

/-! ### The probe kernels -/

section

variable {l : ℕ} [NeZero l]

/-- The probe kernel `K_{xj} = 𝔪√(h y_x) M_{xj} (N𝔪y'_j)^{−1/2}` of a state `d`, with
`M = G` or `M = Gᴴ`. -/
def detect_K (d : RespData l) (M : Matrix (Site l) (Site l) ℂ) (N : ℕ) (m : ℝ) (y' : Site l → ℝ)
    (x j : Site l) : ℂ :=
  ((d.m * Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * M x j * ((1 / Real.sqrt (N * m * y' j) : ℝ) : ℂ)

/-- The output `z = R₀G'ξ` of the probe (7.19) is the linear statistic of the kernel. -/
theorem detect_probeZ_eq (d : RespData l) (m : ℝ) (y' : Site l → ℝ) {N : ℕ}
    (w : Fin N → Site l × ℂ) :
    probeZ d (probeXi m y' w) = fun x => detect_Z (detect_K d d.G N m y') w x := by
  funext x
  simp only [probeZ, detect_Z, detect_K, probeXi, mulVec, dotProduct, Finset.mul_sum, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The reverse output `ẑ = R₀G'*ξ` is the linear statistic of the adjoint kernel. -/
theorem detect_probeZhat_eq (d : RespData l) (m : ℝ) (y' : Site l → ℝ) {N : ℕ}
    (w : Fin N → Site l × ℂ) :
    probeZhat d (probeXi m y' w) = fun x => detect_Z (detect_K d d.Gᴴ N m y') w x := by
  funext x
  simp only [probeZhat, detect_Z, detect_K, probeXi, mulVec, dotProduct, Finset.mul_sum, mul_ite,
    mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- A symmetric `C` has a symmetric resolvent. -/
theorem detect_G_symm (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hsym : d.Cᵀ = d.C) (x j : Site l) : d.G j x = d.G x j := by
  have h := congrFun (congrFun hsym x) j
  simp only [transpose_apply, RespData.C, of_apply] at h
  have h1 : ((d.β : ℂ) * (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y x) : ℂ)) ≠ 0 := by
    have a := Real.sqrt_pos.2 (hy j)
    have b := Real.sqrt_pos.2 (hy x)
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne')
      (Complex.ofReal_ne_zero.2 a.ne')) (Complex.ofReal_ne_zero.2 b.ne')
  apply mul_left_cancel₀ h1
  linear_combination h

/-- `‖K_{xj}‖² = c_x D_{jx}(y_j/y'_j)/N` for the kernel of `G` or `Gᴴ` of a state with
symmetric resolvent and `𝔪 = m`. -/
theorem detect_K_sq (d : RespData l) (M : Matrix (Site l) (Site l) ℂ) (N : ℕ) (m : ℝ)
    (y' : Site l → ℝ) (hM : ∀ x j, ‖M x j‖ = ‖d.G x j‖) (hGs : ∀ x j, d.G j x = d.G x j)
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) (hy' : ∀ j, 0 < y' j) (hN : 0 < N)
    (hmm : d.m = m) (x j : Site l) :
    ‖detect_K d M N m y' x j‖ ^ 2 = d.mass x * d.D j x * (d.y j / y' j) / N := by
  have hh : 0 < d.h := div_pos hβ hm
  have hyx := hy x
  have hyj := hy j
  have hy'j := hy' j
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hβe : d.β = d.m * d.h := by unfold RespData.h; field_simp
  simp only [detect_K, RespData.D, RespData.mass, RespData.C, of_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, hM, hGs]
  have a1 : |Real.sqrt (d.h * d.y x)| = Real.sqrt (d.h * d.y x) :=
    abs_of_nonneg (Real.sqrt_nonneg _)
  have a2 : |1 / Real.sqrt (N * m * y' j)| = 1 / Real.sqrt (N * m * y' j) :=
    abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
  have a3 : |Real.sqrt (d.y j)| = Real.sqrt (d.y j) := abs_of_nonneg (Real.sqrt_nonneg _)
  have a4 : |Real.sqrt (d.y x)| = Real.sqrt (d.y x) := abs_of_nonneg (Real.sqrt_nonneg _)
  rw [abs_of_pos hm, abs_of_pos hβ, a1, a2, a3, a4]
  have e1 : Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := Real.sq_sqrt (by positivity)
  have e2 : Real.sqrt (N * m * y' j) ^ 2 = N * m * y' j := Real.sq_sqrt (by subst hmm; positivity)
  have e3 : Real.sqrt (d.y j) ^ 2 = d.y j := Real.sq_sqrt hyj.le
  have e4 : Real.sqrt (d.y x) ^ 2 = d.y x := Real.sq_sqrt hyx.le
  have hs2 : 0 < Real.sqrt (N * m * y' j) := Real.sqrt_pos.2 (by subst hmm; positivity)
  simp only [mul_pow, div_pow, e1, e2, e3, e4, one_pow]
  rw [← hmm, hβe]
  field_simp

/-- The coefficient identity behind the means `𝔼₁z = θ C x` (at `s`) and `𝔼₁z′ = θ C′x′`
(at `a`), §7.2.4. -/
theorem detect_coef (m θ hs hd yj y'j ydx ydj : ℝ) (N : ℕ) (hm : 0 < m) (hN : 0 < N)
    (hθ : 0 < θ) (hhs : 0 < hs) (hhd : 0 < hd) (hyj : 0 < yj) (hy'j : 0 < y'j) (hydx : 0 < ydx)
    (hydj : 0 < ydj) :
    (N : ℝ) * (Real.sqrt (m / N) * θ * Real.sqrt (hs * yj ^ 2) / Real.sqrt (yj / y'j)) *
        (m * Real.sqrt (hd * ydx)) * (1 / Real.sqrt (N * m * y'j)) =
      θ * (m * hd * Real.sqrt ydx * Real.sqrt ydj) *
        (Real.sqrt (hs / hd) * Real.sqrt (yj / ydj)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hL : 0 ≤ (N : ℝ) * (Real.sqrt (m / N) * θ * Real.sqrt (hs * yj ^ 2) / Real.sqrt (yj / y'j)) *
        (m * Real.sqrt (hd * ydx)) * (1 / Real.sqrt (N * m * y'j)) := by positivity
  have hR : 0 ≤ θ * (m * hd * Real.sqrt ydx * Real.sqrt ydj) *
        (Real.sqrt (hs / hd) * Real.sqrt (yj / ydj)) := by positivity
  rw [← Real.sqrt_sq hL, ← Real.sqrt_sq hR]
  congr 1
  simp only [mul_pow, div_pow, one_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- Entries of `C` and `Cᴴ` in terms of `G` and `Gᴴ`. -/
theorem detect_C_entry (d : RespData l) (x j : Site l) :
    d.C x j = ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y j) : ℝ) : ℂ) * d.G x j ∧
      d.Cᴴ x j = ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y j) : ℝ) : ℂ) * d.Gᴴ x j := by
  constructor
  · simp only [RespData.C, of_apply]
    push_cast
    ring
  · simp only [conjTranspose_apply, RespData.C, of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    ring

end

/-! ### Weighted norms -/

section

variable {l : ℕ} [NeZero l]

/-- `‖x‖_{p,c}` as the `ℓ^p` norm of `c^{1/p−1/2}x`. -/
theorem detect_wNorm_eq (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) (hc : ∀ x, 0 < c x)
    (u : Site l → ℂ) :
    wNorm p c u = ‖WithLp.toLp (ENNReal.ofReal p)
      (fun x => ((c x ^ (1 / p - 1 / 2) : ℝ) : ℂ) * u x)‖ := by
  rw [PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hp.le]; exact hp)]
  simp only [ENNReal.toReal_ofReal hp.le, WithLp.ofLp_toLp, wNorm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (hc x).le _),
    Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
  congr 2
  field_simp

/-- `‖·‖_{p,c}` is nonnegative. -/
theorem detect_wNorm_nonneg (p : ℝ) (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Triangle inequality for `‖·‖_{p,c}`, `p ≥ 1`. -/
theorem detect_wNorm_add (p : ℝ) (hp : 1 ≤ p) (c : Site l → ℝ) (hc : ∀ x, 0 < c x)
    (u v : Site l → ℂ) :
    wNorm p c (fun x => u x + v x) ≤ wNorm p c u + wNorm p c v := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp⟩
  rw [detect_wNorm_eq p hp0 c hc, detect_wNorm_eq p hp0 c hc, detect_wNorm_eq p hp0 c hc]
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  congr 1
  ext x
  simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]
  ring

/-- Homogeneity of `‖·‖_{p,c}`. -/
theorem detect_wNorm_smul (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) (hc : ∀ x, 0 < c x)
    (z : ℂ) (u : Site l → ℂ) :
    wNorm p c (fun x => z * u x) = ‖z‖ * wNorm p c u := by
  unfold wNorm
  have e : ∀ x, c x ^ (1 - p / 2) * ‖z * u x‖ ^ p = ‖z‖ ^ p * (c x ^ (1 - p / 2) * ‖u x‖ ^ p) :=
    fun x => by rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)), ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel
      hp.ne', Real.rpow_one]

/-- Monotonicity of `‖·‖_{p,c}` in the moduli. -/
theorem detect_wNorm_mono (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) (hc : ∀ x, 0 < c x)
    (u v : Site l → ℂ) (huv : ∀ x, ‖u x‖ ≤ ‖v x‖) : wNorm p c u ≤ wNorm p c v := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg
    (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (huv x) hp.le) (Real.rpow_nonneg (hc x).le _))
    (by positivity)

/-- `‖·‖_{p,c}` of a finite sum. -/
theorem detect_wNorm_sum {ι : Type*} (s : Finset ι) (p : ℝ) (hp : 1 ≤ p) (c : Site l → ℝ)
    (hc : ∀ x, 0 < c x) (u : ι → Site l → ℂ) :
    wNorm p c (fun x => ∑ i ∈ s, u i x) ≤ ∑ i ∈ s, wNorm p c (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold wNorm
    simp only [norm_zero]
    rw [Real.zero_rpow (by linarith)]
    simp only [mul_zero, Finset.sum_const_zero]
    rw [Real.zero_rpow (by positivity)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (detect_wNorm_add p hp c hc (u a) fun x => ∑ i ∈ s, u i x).trans (by linarith)

/-- `F_v(z) = ‖vz‖_{4,c}⁴`. -/
theorem detect_probeF_eq (d : RespData l) (hc : ∀ x, 0 < d.mass x) (v : Site l → ℝ)
    (z : Site l → ℂ) :
    probeF d v z = wNorm 4 d.mass (fun x => (v x : ℂ) * z x) ^ 4 := by
  unfold wNorm probeF
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun x _ => mul_nonneg
    (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _))]
  norm_num
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.rpow_neg_one, mul_pow, show |v x| ^ 4 = (|v x| ^ 2) ^ 2 by ring, sq_abs]
  have := hc x
  field_simp

/-- Hölder: `|⟨u, w⟩| ≤ ‖u‖_{4/3,c}‖w‖_{4,c}`. -/
theorem detect_holder (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u w : Site l → ℂ) :
    ‖∑ x, star (u x) * w x‖ ≤ wNorm (4 / 3) c u * wNorm 4 c w := by
  refine (norm_sum_le _ _).trans ?_
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun x => c x ^ (1 / 4 : ℝ) * ‖u x‖)
    (fun x => c x ^ (-(1 / 4) : ℝ) * ‖w x‖) hpq
  have e1 : ∀ x, ‖star (u x) * w x‖ = (c x ^ (1 / 4 : ℝ) * ‖u x‖) *
      (c x ^ (-(1 / 4) : ℝ) * ‖w x‖) := fun x => by
    rw [norm_mul, norm_star]
    have : c x ^ (1 / 4 : ℝ) * c x ^ (-(1 / 4) : ℝ) = 1 := by
      rw [← Real.rpow_add (hc x)]; norm_num
    calc ‖u x‖ * ‖w x‖ = (c x ^ (1 / 4 : ℝ) * c x ^ (-(1 / 4) : ℝ)) * (‖u x‖ * ‖w x‖) := by
          rw [this, one_mul]
      _ = _ := by ring
  have e2 : ∀ x, |c x ^ (1 / 4 : ℝ) * ‖u x‖| ^ (4 / 3 : ℝ) =
      c x ^ (1 - (4 / 3 : ℝ) / 2) * ‖u x‖ ^ (4 / 3 : ℝ) := fun x => by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
    norm_num
  have e3 : ∀ x, |c x ^ (-(1 / 4) : ℝ) * ‖w x‖| ^ (4 : ℝ) =
      c x ^ (1 - (4 : ℝ) / 2) * ‖w x‖ ^ (4 : ℝ) := fun x => by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
    norm_num
  simp only [e2, e3] at h
  simp only [e1]
  exact h

/-- The `ℓ²` bound `‖Sx‖₂² ≤ A²‖x‖²_{4/3,c}` for `S = C, Cᴴ` from the Ward identity
`C − Cᴴ = 2iCCᴴ`, normality and the global bound `‖S‖_{4/3→4} ≤ A²` (§7.2.4). -/
theorem detect_l2 (C : Matrix (Site l) (Site l) ℂ)
    (hW : C - Cᴴ = (2 * Complex.I) • (C * Cᴴ)) (hN : C * Cᴴ = Cᴴ * C) (c : Site l → ℝ)
    (hc : ∀ x, 0 < c x) (A : ℝ)
    (hA : ∀ S ∈ ({C, Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 c (S *ᵥ x) ≤ A ^ 2 * wNorm (4 / 3) c x)
    (S : Matrix (Site l) (Site l) ℂ) (hS : S ∈ ({C, Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (x : Site l → ℂ) : sqSum (S *ᵥ x) ≤ A ^ 2 * wNorm (4 / 3) c x ^ 2 := by
  have hSS : Sᴴ * S = C * Cᴴ := by
    rcases hS with rfl | hS
    · exact hN.symm
    · rw [Set.mem_singleton_iff] at hS
      rw [hS, conjTranspose_conjTranspose]
  have hCC : C * Cᴴ = (2 * Complex.I)⁻¹ • (C - Cᴴ) := by
    rw [hW, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  have hsq : (sqSum (S *ᵥ x) : ℂ) = ∑ y, star (x y) * ((C * Cᴴ) *ᵥ x) y := by
    have e1 : (sqSum (S *ᵥ x) : ℂ) = star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
      simp only [sqSum, dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
    rw [e1, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hSS]
    rfl
  have hA1 := hA C (Set.mem_insert _ _)
  have hA2 := hA Cᴴ (Set.mem_insert_of_mem _ rfl)
  have hw0 := detect_wNorm_nonneg (4 / 3) c hc x
  have b1 := (detect_holder c hc x (C *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (hA1 x) hw0)
  have b2 := (detect_holder c hc x (Cᴴ *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (hA2 x) hw0)
  have hsplit : ∑ y, star (x y) * ((C * Cᴴ) *ᵥ x) y = (2 * Complex.I)⁻¹ *
      ((∑ y, star (x y) * (C *ᵥ x) y) - ∑ y, star (x y) * (Cᴴ *ᵥ x) y) := by
    rw [hCC, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mulVec, sub_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hnorm : ‖(sqSum (S *ᵥ x) : ℂ)‖ ≤ A ^ 2 * wNorm (4 / 3) c x ^ 2 := by
    rw [hsq, hsplit, norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_two]
    have := norm_sub_le (∑ y, star (x y) * (C *ᵥ x) y) (∑ y, star (x y) * (Cᴴ *ᵥ x) y)
    nlinarith
  have h0 : 0 ≤ sqSum (S *ᵥ x) := Finset.sum_nonneg fun y _ => by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at hnorm
  exact hnorm

end

/-! ### Labels of the tilted law and the restart witness -/

section

variable {l : ℕ} [NeZero l]

/-- The labels `π` of the tilted law of (7.20) form a probability vector supported on `B`,
and `π_j = 0` forces `x_j = 0`. -/
theorem detect_pi (CB A : ℝ) (c c' : Site l → ℝ) (B : Finset (Site l)) (x : Site l → ℂ)
    (hCB : 1 ≤ CB) (hA : 1 ≤ A) (hc : ∀ j, 0 < c j) (hc' : ∀ j, 0 < c' j) (hB : B.Nonempty)
    (hcBs : ∑ b ∈ B, c b ≤ CB) (hsupp : ∀ j ∉ B, x j = 0)
    (hΛ : wNorm bStar c x + A ^ (-dExp) * wNorm (4 / 3) c x = 1) :
    let Z : ℝ := ∑ j, c j * (‖x j‖ / Real.sqrt (c j))
    let π : Site l → ℝ := fun j =>
      c j * (‖x j‖ / Real.sqrt (c j)) / (2 * CB) + (1 - Z / (2 * CB)) * pi0 c' B j
    (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ (∀ j ∉ B, π j = 0) ∧ (∀ j, π j = 0 → x j = 0) := by
  intro Z π
  have hbStar : bStar = 80 / 61 := by norm_num [bStar, dExp]
  have hb0 : 0 < bStar := by rw [hbStar]; norm_num
  have hb1 : 1 ≤ bStar := by rw [hbStar]; norm_num
  have hCB0 : 0 < CB := by linarith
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
  have hS : ∑ j, c j * u j ^ bStar ≤ 1 := by
    have hW : wNorm bStar c x ≤ 1 := by
      have h1 : 0 ≤ A ^ (-dExp) * wNorm (4 / 3) c x :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (detect_wNorm_nonneg _ c hc x)
      linarith
    unfold wNorm at hW
    simp_rw [hterm] at hW
    have hW0 : 0 ≤ ∑ j, c j * u j ^ bStar :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (Real.rpow_nonneg (hu0 j) _)
    by_contra h
    push_neg at h
    have := Real.one_lt_rpow h (by positivity : 0 < 1 / bStar)
    linarith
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
  have hc'B : 0 < ∑ b ∈ B, c' b := Finset.sum_pos (fun j _ => hc' j) hB
  have hP0out : ∀ j ∉ B, pi0 c' B j = 0 := fun j hj => by simp [pi0, hj]
  have hP0nn : ∀ j, 0 ≤ pi0 c' B j := fun j => by
    by_cases hj : j ∈ B
    · simp only [pi0, hj, if_true]; exact div_nonneg (hc' j).le hc'B.le
    · rw [hP0out j hj]
  have hP0sum : ∑ j, pi0 c' B j = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ B) fun j _ hj => hP0out j hj]
    have : ∀ j ∈ B, pi0 c' B j = c' j / ∑ b ∈ B, c' b := fun j hj => by simp [pi0, hj]
    rw [Finset.sum_congr rfl this, ← Finset.sum_div, div_self hc'B.ne']
  have hπ0 : ∀ j, 0 ≤ π j := fun j =>
    add_nonneg (div_nonneg (hv0 j) (by positivity)) (mul_nonneg (by linarith) (hP0nn j))
  refine ⟨hπ0, ?_, ?_, ?_⟩
  · simp only [π]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hP0sum]
    change Z / (2 * CB) + (1 - t) * 1 = 1
    rw [← htdef]
    ring
  · intro j hj
    simp only [π]
    rw [hP0out j hj]
    have : u j = 0 := huB j hj
    simp only [hudef] at this
    rw [this]
    simp
  · intro j hj
    simp only [π] at hj
    have a1 : 0 ≤ c j * u j / (2 * CB) := div_nonneg (hv0 j) (by positivity)
    have a2 : 0 ≤ (1 - t) * pi0 c' B j := mul_nonneg (by linarith) (hP0nn j)
    have a3 : c j * u j / (2 * CB) = 0 := by
      change c j * u j / (2 * CB) + (1 - t) * pi0 c' B j = 0 at hj
      linarith
    have a4 : u j = 0 := by
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 a3).resolve_right (by positivity)) with h | h
      · exact absurd h (hc j).ne'
      · exact h
    have hsq := Real.sqrt_pos.2 (hc j)
    rw [hudef] at a4
    simp only at a4
    have : ‖x j‖ = 0 := by
      rcases div_eq_zero_iff.1 a4 with h | h
      · exact h
      · exact absurd h hsq.ne'
    exact norm_eq_zero.1 this

omit [NeZero l] in
/-- `π_j μ_j = (a_j/b_j) x_j` for the means `μ_j = a_jx_j/(b_jπ_j)` of (7.20) (`0` when
`π_j = 0`, which forces `x_j = 0`). -/
theorem detect_pimu (π a b : Site l → ℝ) (x : Site l → ℂ) (h0 : ∀ j, π j = 0 → x j = 0)
    (hb : ∀ j, b j ≠ 0) (j : Site l) :
    (π j : ℂ) * (if π j = 0 then 0 else ((a j / (b j * π j) : ℝ) : ℂ) * x j) =
      ((a j / b j : ℝ) : ℂ) * x j := by
  by_cases hj : π j = 0
  · rw [if_pos hj, h0 j hj]
    simp
  · rw [if_neg hj]
    have : (π j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hj
    have hb' : (b j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hb j)
    push_cast
    field_simp

/-- The restart witness `x′ = e^{−Δ/2}[r]x`, `r_j = (y_j/y′_j)^{1/2}`: with masses
`c′_j = e^Δ(y′_j/y_j)²c_j`, `‖x′‖_{4/3,c′} = e^{−Δ/4}‖x‖_{4/3,c}` and
`‖x′‖_{b_*,c′} ≤ 2‖x‖_{b_*,c}` (§7.2.4). -/
theorem detect_xprime (Δ : ℝ) (hΔ : 0 ≤ Δ) (c c' y y' : Site l → ℝ) (x : Site l → ℂ)
    (hc : ∀ j, 0 < c j) (hy : ∀ j, 0 < y j) (hy' : ∀ j, 0 < y' j)
    (hcc' : ∀ j, c' j = Real.exp Δ * (y' j / y j) ^ 2 * c j)
    (hr : ∀ j, 1 / 2 ≤ y j / y' j ∧ y j / y' j ≤ 2) :
    wNorm (4 / 3) c' (fun j => ((Real.exp (-(Δ / 2)) * Real.sqrt (y j / y' j) : ℝ) : ℂ) * x j) =
        Real.exp (-(Δ / 4)) * wNorm (4 / 3) c x ∧
      wNorm bStar c' (fun j => ((Real.exp (-(Δ / 2)) * Real.sqrt (y j / y' j) : ℝ) : ℂ) * x j) ≤
        2 * wNorm bStar c x := by
  have hbStar : bStar = 80 / 61 := by norm_num [bStar, dExp]
  -- the termwise identity
  have hq : ∀ j, 0 < y' j / y j := fun j => div_pos (hy' j) (hy j)
  have key : ∀ (p : ℝ) (j : Site l), c' j ^ (1 - p / 2) *
      ‖((Real.exp (-(Δ / 2)) * Real.sqrt (y j / y' j) : ℝ) : ℂ) * x j‖ ^ p =
      Real.exp (Δ * (1 - p)) * (y' j / y j) ^ (2 - 3 * p / 2) *
        (c j ^ (1 - p / 2) * ‖x j‖ ^ p) := by
    intro p j
    have hqj := hq j
    have hcj := hc j
    have hs : Real.sqrt (y j / y' j) = (y' j / y j) ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hqj.le, ← Real.inv_rpow hqj.le, inv_div]
    rw [hcc' j, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), hs,
      Real.mul_rpow (by positivity) hcj.le, Real.mul_rpow (Real.exp_pos _).le (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hqj.le _),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.rpow_mul hqj.le,
      show (y' j / y j) ^ 2 = (y' j / y j) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hqj.le]
    have e1 : Real.exp (Δ * (1 - p / 2)) * Real.exp (-(Δ / 2) * p) = Real.exp (Δ * (1 - p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : (y' j / y j) ^ (2 * (1 - p / 2)) * (y' j / y j) ^ (-(1 / 2) * p) =
        (y' j / y j) ^ (2 - 3 * p / 2) := by
      rw [← Real.rpow_add hqj]; congr 1; ring
    calc Real.exp (Δ * (1 - p / 2)) * (y' j / y j) ^ (2 * (1 - p / 2)) * c j ^ (1 - p / 2) *
          (Real.exp (-(Δ / 2) * p) * (y' j / y j) ^ (-(1 / 2) * p) * ‖x j‖ ^ p)
        = (Real.exp (Δ * (1 - p / 2)) * Real.exp (-(Δ / 2) * p)) *
          ((y' j / y j) ^ (2 * (1 - p / 2)) * (y' j / y j) ^ (-(1 / 2) * p)) *
          (c j ^ (1 - p / 2) * ‖x j‖ ^ p) := by ring
      _ = _ := by rw [e1, e2]
  have hT0 : ∀ (p : ℝ) (j : Site l), 0 ≤ c j ^ (1 - p / 2) * ‖x j‖ ^ p := fun p j =>
    mul_nonneg (Real.rpow_nonneg (hc j).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  constructor
  · unfold wNorm
    simp_rw [key]
    have e : ∀ j, Real.exp (Δ * (1 - 4 / 3)) * (y' j / y j) ^ (2 - 3 * (4 / 3 : ℝ) / 2) =
        Real.exp (-(Δ / 3)) := fun j => by
      norm_num
      ring_nf
    simp_rw [e]
    rw [← Finset.mul_sum, Real.mul_rpow (Real.exp_pos _).le
      (Finset.sum_nonneg fun j _ => hT0 _ j), ← Real.exp_mul]
    congr 2
    norm_num
    ring
  · unfold wNorm
    simp_rw [key]
    have hb0 : 0 < bStar := by rw [hbStar]; norm_num
    have hbnd : ∀ j, Real.exp (Δ * (1 - bStar)) * (y' j / y j) ^ (2 - 3 * bStar / 2) ≤ 2 := by
      intro j
      have h1 : Real.exp (Δ * (1 - bStar)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        rw [hbStar]
        nlinarith
      have hq2 : y' j / y j ≤ 2 := by
        obtain ⟨a, _⟩ := hr j
        have := hy j
        have := hy' j
        rw [div_le_iff₀ (hy j)]
        rw [le_div_iff₀ (hy' j)] at a
        linarith
      have h2 : (y' j / y j) ^ (2 - 3 * bStar / 2) ≤ 2 := by
        rw [hbStar]
        calc (y' j / y j) ^ (2 - 3 * (80 / 61 : ℝ) / 2) ≤ 2 ^ (2 - 3 * (80 / 61 : ℝ) / 2) :=
              Real.rpow_le_rpow (hq j).le hq2 (by norm_num)
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h3 : 0 ≤ (y' j / y j) ^ (2 - 3 * bStar / 2) := Real.rpow_nonneg (hq j).le _
      nlinarith [Real.exp_pos (Δ * (1 - bStar))]
    calc (∑ j, Real.exp (Δ * (1 - bStar)) * (y' j / y j) ^ (2 - 3 * bStar / 2) *
          (c j ^ (1 - bStar / 2) * ‖x j‖ ^ bStar)) ^ (1 / bStar)
        ≤ (2 * ∑ j, c j ^ (1 - bStar / 2) * ‖x j‖ ^ bStar) ^ (1 / bStar) := by
          refine Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg
            (Real.exp_pos _).le (Real.rpow_nonneg (hq j).le _)) (hT0 _ j)) ?_ (by positivity)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hbnd j) (hT0 _ j)
      _ = 2 ^ (1 / bStar) * (∑ j, c j ^ (1 - bStar / 2) * ‖x j‖ ^ bStar) ^ (1 / bStar) :=
          Real.mul_rpow (by norm_num) (Finset.sum_nonneg fun j _ => hT0 _ j)
      _ ≤ 2 * (∑ j, c j ^ (1 - bStar / 2) * ‖x j‖ ^ bStar) ^ (1 / bStar) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
            (Finset.sum_nonneg fun j _ => hT0 _ j) _)
          calc (2 : ℝ) ^ (1 / bStar) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hbStar]; norm_num)
            _ = 2 := Real.rpow_one 2

end

/-! ### Geometry of rectangles and cells -/

section

variable {l : ℕ} [NeZero l]

/-- The triangle inequality for the cyclic distance. -/
theorem detect_cyc_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
theorem detect_cyc_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  unfold cyclicDist
  exact min_comm _ _

/-- The cyclic distance is at most the difference of representatives. -/
theorem detect_cyc_le_val (x y : ZMod l) (h : y.val ≤ x.val) : cyclicDist x y ≤ x.val - y.val := by
  unfold cyclicDist
  rw [← ZMod.val_sub h]
  exact min_le_left _ _

/-- The scaled distance is symmetric. -/
theorem detect_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  unfold RespData.rho torusDist
  rw [detect_cyc_comm x.1, detect_cyc_comm x.2]

/-- The scaled distance is nonnegative. -/
theorem detect_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The triangle inequality for the scaled distance. -/
theorem detect_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le
      ((detect_cyc_triangle x.1 y.1 z.1).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((detect_cyc_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  unfold RespData.rho
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-- `ρ_{yB} ≤ ρ_{yb}` for `b ∈ B`. -/
theorem detect_rhoSet_le (d : RespData l) (B : Finset (Site l)) (y b : Site l) (hb : b ∈ B) :
    rhoSet d B y ≤ d.rho y b := by
  unfold rhoSet
  rw [dif_pos ⟨b, hb⟩]
  exact Finset.inf'_le _ hb

/-- `ρ_{yB} ≥ 0`. -/
theorem detect_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (y : Site l) :
    0 ≤ rhoSet d B y := by
  unfold rhoSet
  split_ifs with h
  · obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' h (d.rho y)
    rw [hb]
    exact detect_rho_nonneg d y b
  · exact le_refl 0

/-- `ρ_{yB} ≤ ρ_{yB'}` for nonempty `B' ⊆ B`. -/
theorem detect_rhoSet_mono (d : RespData l) (B B' : Finset (Site l)) (hB' : B'.Nonempty)
    (hsub : B' ⊆ B) (y : Site l) : rhoSet d B y ≤ rhoSet d B' y := by
  have e : rhoSet d B' y = B'.inf' hB' (d.rho y) := by unfold rhoSet; rw [dif_pos hB']
  obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_inf' hB' (d.rho y)
  rw [e, hbe]
  exact detect_rhoSet_le d B y b (hsub hb)

/-- `ρ_{yB} ≤ ρ_{yI} + κ` for a set `I` of scaled diameter at most `κ` meeting `B`. -/
theorem detect_rhoSet_cell (d : RespData l) (B I : Finset (Site l)) (κ : ℝ) (b₀ : Site l)
    (hb₀B : b₀ ∈ B) (hb₀I : b₀ ∈ I) (hdiam : ∀ a ∈ I, ∀ b ∈ I, d.rho a b ≤ κ) (y : Site l) :
    rhoSet d B y ≤ rhoSet d I y + κ := by
  have hI : I.Nonempty := ⟨b₀, hb₀I⟩
  have e : rhoSet d I y = I.inf' hI (d.rho y) := by unfold rhoSet; rw [dif_pos hI]
  obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_inf' hI (d.rho y)
  rw [e, hbe]
  calc rhoSet d B y ≤ d.rho y b₀ := detect_rhoSet_le d B y b₀ hb₀B
    _ ≤ d.rho y b + d.rho b b₀ := detect_rho_triangle d y b b₀
    _ ≤ d.rho y b + κ := by linarith [hdiam b hb b₀ hb₀I]

/-- `ρ_{yB} = 0` for `y ∈ B`. -/
theorem detect_rhoSet_self (d : RespData l) (B : Finset (Site l)) (y : Site l) (hy : y ∈ B) :
    rhoSet d B y = 0 := by
  refine le_antisymm ?_ (detect_rhoSet_nonneg d B y)
  refine (detect_rhoSet_le d B y y hy).trans (le_of_eq ?_)
  unfold RespData.rho torusDist cyclicDist
  simp

/-- Two points of one arc of a comparable arc partition are at cyclic distance less than its
length. -/
theorem detect_arc_diam {k : ℕ} (cz : ZMod l → Fin k) (κm κp ℓ : ℝ)
    (hc : Spatial.ArcComparable cz κm κp ℓ) (u v : ZMod l) (huv : cz u = cz v) :
    (cyclicDist u v : ℝ) ≤ κp * ℓ := by
  obtain ⟨a, len, hlen, _, hmem, _, hle⟩ := hc (cz u)
  have hu : (u - a).val < len := (hmem u).1 rfl
  have hv : (v - a).val < len := (hmem v).1 huv.symm
  have hcyc : cyclicDist u v < len := by
    rcases le_total (v - a).val (u - a).val with h | h
    · have e : u - v = (u - a) - (v - a) := by ring
      have := ZMod.val_sub h
      rw [← e] at this
      have : cyclicDist u v ≤ (u - v).val := min_le_left _ _
      omega
    · have e : v - u = (v - a) - (u - a) := by ring
      have := ZMod.val_sub h
      rw [← e] at this
      have : cyclicDist u v ≤ (v - u).val := min_le_right _ _
      omega
  have : (cyclicDist u v : ℝ) ≤ len := by exact_mod_cast hcyc.le
  linarith

/-- A cell of a grid comparable to `ℓ = h^{−1/2}` has scaled diameter at most `κ₊`. -/
theorem detect_cell_diam (d : RespData l) (G : Spatial.CellGrid l) (κm κp : ℝ)
    (hG : G.Comparable κm κp (1 / Real.sqrt d.h)) (hh : 0 < d.h) (a b : Site l)
    (hab : G.cell a = G.cell b) : d.rho a b ≤ κp := by
  have h1 : G.cx a.1 = G.cx b.1 := congrArg Prod.fst hab
  have h2 : G.cy a.2 = G.cy b.2 := congrArg Prod.snd hab
  have d1 := detect_arc_diam G.cx κm κp _ hG.1 a.1 b.1 h1
  have d2 := detect_arc_diam G.cy κm κp _ hG.2 a.2 b.2 h2
  have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  unfold RespData.rho torusDist
  have : ((max (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) : ℕ) : ℝ) ≤ κp * (1 / Real.sqrt d.h) := by
    rw [Nat.cast_max]
    exact max_le d1 d2
  calc ((max (cyclicDist a.1 b.1) (cyclicDist a.2 b.2) : ℕ) : ℝ) * Real.sqrt d.h
      ≤ κp * (1 / Real.sqrt d.h) * Real.sqrt d.h := mul_le_mul_of_nonneg_right this hs.le
    _ = κp := by field_simp

/-- The number of cells of a comparable grid meeting `B` is at most `C_pack α^{−4}` when `B`
has scaled diameter at most `C₀α^{−2}` ((7.9) at `b' = 3`). -/
theorem detect_cell_count (κm κp C₀ : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (B : Finset (Site l)) (α : ℝ), 0 < d.h → B.Nonempty → 0 < α → α ≤ 1 →
      G.Comparable κm κp (1 / Real.sqrt d.h) →
      (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I).card : ℕ) : ℝ)
        ≤ Cp * α ^ (-4 : ℤ) := by
  obtain ⟨Cp, hCp, hpack⟩ := probe_cellPacking κm κp C₀ 3 hκ (by norm_num)
  refine ⟨Cp, hCp, ?_⟩
  intro l _ d G B α hh hB hα hα1 hG hdiam
  have h := hpack l d G B α hh hB hα hα1 hG hdiam
  set T : Fin G.k₁ × Fin G.k₂ → ℝ := fun I =>
    (⨅ x : {x // G.cell x = I}, (1 + α * rhoSet d B x)) ^ (-(3 : ℝ)) with hT
  have hT0 : ∀ I, 0 ≤ T I := fun I => by
    rw [hT]
    simp only
    have : 0 ≤ ⨅ x : {x // G.cell x = I}, (1 + α * rhoSet d B x) := by
      rcases isEmpty_or_nonempty {x // G.cell x = I} with he | hne
      · rw [Real.iInf_of_isEmpty]
      · exact le_ciInf fun x => by
          have := detect_rhoSet_nonneg d B x
          positivity
    exact Real.rpow_nonneg this _
  have hT1 : ∀ I, (∃ b ∈ B, G.cell b = I) → T I = 1 := by
    rintro I ⟨b, hb, hbI⟩
    have hne : Nonempty {x // G.cell x = I} := ⟨⟨b, hbI⟩⟩
    have e : ⨅ x : {x // G.cell x = I}, (1 + α * rhoSet d B x) = 1 := by
      refine le_antisymm ?_ ?_
      · refine (ciInf_le (Finite.bddBelow_range _) ⟨b, hbI⟩).trans ?_
        simp [detect_rhoSet_self d B b hb]
      · exact le_ciInf fun x => by
          have := detect_rhoSet_nonneg d B x
          nlinarith
    rw [hT]
    simp only
    rw [e, Real.one_rpow]
  calc (((Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I).card : ℕ) : ℝ)
      = ∑ I ∈ Finset.univ.filter (fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I), T I := by
        rw [Finset.sum_congr rfl fun I hI => hT1 I (Finset.mem_filter.1 hI).2]
        simp
    _ ≤ ∑ I, T I := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun I _ _ => hT0 I
    _ ≤ Cp * α ^ (-4 : ℤ) := h

end

/-! ### Subdividing a rectangle -/

section

variable {l : ℕ} [NeZero l]

/-- Two points of a cyclic coordinate at offset `t ≤ l/2` are at cyclic distance `t`. -/
theorem detect_cyc_offset (u t : ℕ) (hut : u + t < l) (ht : t ≤ l / 2) :
    t ≤ cyclicDist ((u : ℕ) : ZMod l) ((u + t : ℕ) : ZMod l) := by
  have htl : t < l := by omega
  have e1 : ((u + t : ℕ) : ZMod l) - (u : ZMod l) = (t : ZMod l) := by push_cast; ring
  have e2 : (u : ZMod l) - ((u + t : ℕ) : ZMod l) = -(t : ZMod l) := by push_cast; ring
  unfold cyclicDist
  rw [e1, e2, ZMod.val_cast_of_lt htl]
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0; simp
  · have hne : (t : ZMod l) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_cast_of_lt htl, ZMod.val_zero] at this
      omega
    haveI : NeZero (t : ZMod l) := ⟨hne⟩
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_cast_of_lt htl]
    omega

/-- A rectangle of scaled-free diameter at most `R` has sides at most `2R + 1` (no wrap). -/
theorem detect_rect_width (x₀ y₀ w h : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : x₀ + w ≤ l)
    (hy : y₀ + h ≤ l) (R : ℝ)
    (hR : ∀ a ∈ (rectSet x₀ y₀ w h : Finset (Site l)), ∀ b ∈ (rectSet x₀ y₀ w h : Finset (Site l)),
      (torusDist a b : ℝ) ≤ R) :
    (w : ℝ) ≤ 2 * R + 1 ∧ (h : ℝ) ≤ 2 * R + 1 := by
  have hR0 : 0 ≤ R := by
    have hmem : (((x₀ : ZMod l), (y₀ : ZMod l)) : Site l) ∈
        (rectSet x₀ y₀ w h : Finset (Site l)) := by
      simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
      omega
    exact (Nat.cast_nonneg _).trans (hR _ hmem _ hmem)
  constructor
  · set t := min (w - 1) (l / 2) with htdef
    have hmem1 : (((x₀ : ZMod l), (y₀ : ZMod l)) : Site l) ∈
        (rectSet x₀ y₀ w h : Finset (Site l)) := by
      simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
      omega
    have hmem2 : ((((x₀ + t : ℕ) : ZMod l), (y₀ : ZMod l)) : Site l) ∈
        (rectSet x₀ y₀ w h : Finset (Site l)) := by
      simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
      omega
    have h1 := detect_cyc_offset (l := l) x₀ t (by omega) (by omega)
    have h2 := hR _ hmem1 _ hmem2
    have h3 : (t : ℝ) ≤ R := by
      have : t ≤ torusDist (((x₀ : ZMod l), (y₀ : ZMod l)) : Site l)
          (((x₀ + t : ℕ) : ZMod l), (y₀ : ZMod l)) := h1.trans (le_max_left _ _)
      exact (Nat.cast_le.2 this).trans h2
    rcases le_total (w - 1) (l / 2) with hc | hc
    · have : t = w - 1 := min_eq_left hc
      have hw' : (w : ℝ) = (w - 1 : ℕ) + 1 := by
        rw [Nat.cast_sub hw]; ring
      rw [hw', ← this]
      linarith
    · have : t = l / 2 := min_eq_right hc
      have hl : w ≤ 2 * (l / 2) + 1 := by omega
      have hl' : (w : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hl
      rw [← this] at hl'
      linarith
  · set t := min (h - 1) (l / 2) with htdef
    have hmem1 : (((x₀ : ZMod l), (y₀ : ZMod l)) : Site l) ∈
        (rectSet x₀ y₀ w h : Finset (Site l)) := by
      simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
      omega
    have hmem2 : (((x₀ : ZMod l), ((y₀ + t : ℕ) : ZMod l)) : Site l) ∈
        (rectSet x₀ y₀ w h : Finset (Site l)) := by
      simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
      omega
    have h1 := detect_cyc_offset (l := l) y₀ t (by omega) (by omega)
    have h2 := hR _ hmem1 _ hmem2
    have h3 : (t : ℝ) ≤ R := by
      have : t ≤ torusDist (((x₀ : ZMod l), (y₀ : ZMod l)) : Site l)
          ((x₀ : ZMod l), ((y₀ + t : ℕ) : ZMod l)) := h1.trans (le_max_right _ _)
      exact (Nat.cast_le.2 this).trans h2
    rcases le_total (h - 1) (l / 2) with hc | hc
    · have : t = h - 1 := min_eq_left hc
      have hh' : (h : ℝ) = (h - 1 : ℕ) + 1 := by
        rw [Nat.cast_sub hh]; ring
      rw [hh', ← this]
      linarith
    · have : t = l / 2 := min_eq_right hc
      have hl : h ≤ 2 * (l / 2) + 1 := by omega
      have hl' : (h : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hl
      rw [← this] at hl'
      linarith

/-- The piece `(i, j)` of side `p` of the rectangle `rectSet x₀ y₀ w h`. -/
def detect_piece (x₀ y₀ w h p : ℕ) (q : ℕ × ℕ) : Finset (Site l) :=
  (rectSet x₀ y₀ w h : Finset (Site l)).filter fun a =>
    (a.1.val - x₀) / p = q.1 ∧ (a.2.val - y₀) / p = q.2

/-- The index set of the pieces. -/
def detect_idx (w h p : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range ((w - 1) / p + 1) ×ˢ Finset.range ((h - 1) / p + 1)

/-- Subdivision of a rectangle into pieces of side `p`: each nonempty piece is a rectangle of
diameter at most `p − 1`, and every vector supported on the rectangle is the sum of its
restrictions to the pieces. -/
theorem detect_pieces (x₀ y₀ w h p : ℕ) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : x₀ + w ≤ l)
    (hy : y₀ + h ≤ l) (hp : 1 ≤ p) :
    (∀ q, detect_piece (l := l) x₀ y₀ w h p q ⊆ rectSet x₀ y₀ w h) ∧
      (∀ q, (detect_piece (l := l) x₀ y₀ w h p q).Nonempty →
        IsRect (detect_piece (l := l) x₀ y₀ w h p q)) ∧
      (∀ q, ∀ a ∈ detect_piece (l := l) x₀ y₀ w h p q, ∀ b ∈ detect_piece (l := l) x₀ y₀ w h p q,
        torusDist a b ≤ p - 1) ∧
      (∀ x : Site l → ℂ, (∀ a ∉ (rectSet x₀ y₀ w h : Finset (Site l)), x a = 0) →
        x = fun a => ∑ q ∈ detect_idx w h p, restrictTo (detect_piece x₀ y₀ w h p q) x a) := by
  have hp0 : 0 < p := hp
  have hmemB : ∀ a : Site l, a ∈ (rectSet x₀ y₀ w h : Finset (Site l)) ↔
      x₀ ≤ a.1.val ∧ a.1.val < x₀ + w ∧ y₀ ≤ a.2.val ∧ a.2.val < y₀ + h := fun a => by
    simp [rectSet]
  have hmemP : ∀ q (a : Site l), a ∈ detect_piece (l := l) x₀ y₀ w h p q ↔
      (x₀ ≤ a.1.val ∧ a.1.val < x₀ + w ∧ y₀ ≤ a.2.val ∧ a.2.val < y₀ + h) ∧
        (a.1.val - x₀) / p = q.1 ∧ (a.2.val - y₀) / p = q.2 := fun q a => by
    simp only [detect_piece, Finset.mem_filter, hmemB]
  refine ⟨fun q => Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro q ⟨a, ha⟩
    rw [hmemP] at ha
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := ha
    rw [Nat.div_eq_iff hp0] at h5 h6
    refine ⟨x₀ + q.1 * p, y₀ + q.2 * p, min p (w - q.1 * p), min p (h - q.2 * p), by omega,
      by omega, by omega, by omega, ?_⟩
    ext b
    rw [hmemP]
    simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.div_eq_iff hp0, Nat.div_eq_iff hp0]
    omega
  · intro q a ha b hb
    rw [hmemP] at ha hb
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := ha
    obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := hb
    rw [Nat.div_eq_iff hp0] at a5 a6 b5 b6
    have c1 : cyclicDist a.1 b.1 ≤ p - 1 := by
      rcases le_total b.1.val a.1.val with h | h
      · exact (detect_cyc_le_val _ _ h).trans (by omega)
      · rw [detect_cyc_comm]
        exact (detect_cyc_le_val _ _ h).trans (by omega)
    have c2 : cyclicDist a.2 b.2 ≤ p - 1 := by
      rcases le_total b.2.val a.2.val with h | h
      · exact (detect_cyc_le_val _ _ h).trans (by omega)
      · rw [detect_cyc_comm]
        exact (detect_cyc_le_val _ _ h).trans (by omega)
    exact max_le c1 c2
  · intro x hx
    funext a
    by_cases ha : a ∈ (rectSet x₀ y₀ w h : Finset (Site l))
    · set q₀ : ℕ × ℕ := ((a.1.val - x₀) / p, (a.2.val - y₀) / p)
      have hq₀ : a ∈ detect_piece (l := l) x₀ y₀ w h p q₀ := by
        rw [hmemP]
        exact ⟨(hmemB a).1 ha, rfl, rfl⟩
      have hq₀I : q₀ ∈ detect_idx w h p := by
        obtain ⟨h1, h2, h3, h4⟩ := (hmemB a).1 ha
        simp only [detect_idx, Finset.mem_product, Finset.mem_range, q₀]
        constructor
        · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
        · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      rw [Finset.sum_eq_single q₀]
      · simp [restrictTo, hq₀]
      · intro q _ hq
        have : a ∉ detect_piece (l := l) x₀ y₀ w h p q := by
          intro hm
          rw [hmemP] at hm
          apply hq
          exact Prod.ext hm.2.1.symm hm.2.2.symm
        simp [restrictTo, this]
      · intro h
        exact absurd hq₀I h
    · rw [hx a ha]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      have : a ∉ detect_piece (l := l) x₀ y₀ w h p q := fun hm =>
        ha (Finset.filter_subset _ _ hm)
      simp [restrictTo, this]

end

/-! ### Local bounds for the mean at the restart -/

section

variable {l : ℕ} [NeZero l]

/-- If `x = ∑_q P_q x` and every piece obeys `‖v S P_q x‖_{4,c} ≤ K`, then
`‖v S x‖_{4,c} ≤ (#pieces) K`. -/
theorem detect_sum_bound {κ : Type*} (ι : Finset κ) (P : κ → Finset (Site l)) (c : Site l → ℝ)
    (hc : ∀ y, 0 < c y) (S : Matrix (Site l) (Site l) ℂ) (v : Site l → ℝ) (x : Site l → ℂ)
    (hx : x = fun a => ∑ q ∈ ι, restrictTo (P q) x a) (K : ℝ)
    (hK : ∀ q ∈ ι, wNorm 4 c (fun y => (v y : ℂ) * (S *ᵥ restrictTo (P q) x) y) ≤ K) :
    wNorm 4 c (fun y => (v y : ℂ) * (S *ᵥ x) y) ≤ ι.card * K := by
  have e : (fun y => (v y : ℂ) * (S *ᵥ x) y) =
      fun y => ∑ q ∈ ι, (v y : ℂ) * (S *ᵥ restrictTo (P q) x) y := by
    funext y
    have : S *ᵥ x = ∑ q ∈ ι, S *ᵥ restrictTo (P q) x := by
      conv_lhs => rw [hx]
      rw [← mulVec_sum]
      congr 1
      funext a
      simp [Finset.sum_apply]
    rw [this, Finset.sum_apply, Finset.mul_sum]
  rw [e]
  refine (detect_wNorm_sum ι 4 (by norm_num) c hc _).trans ?_
  calc ∑ q ∈ ι, wNorm 4 c (fun y => (v y : ℂ) * (S *ᵥ restrictTo (P q) x) y)
      ≤ ∑ _q ∈ ι, K := Finset.sum_le_sum hK
    _ = ι.card * K := by simp

/-- `t³⁰ ≤ δ^{−30}(1 + (δt)^k)` for `t ≥ 0`, `δ > 0`, `k ≥ 30`. -/
theorem detect_pow30 (t δ : ℝ) (k : ℕ) (ht : 0 ≤ t) (hδ : 0 < δ) (hk : 30 ≤ k) :
    t ^ 30 ≤ (δ ^ 30)⁻¹ * (1 + (δ * t) ^ k) := by
  have hδ30 : 0 < δ ^ 30 := pow_pos hδ 30
  rw [← div_eq_inv_mul, le_div_iff₀ hδ30, ← mul_pow, mul_comm t δ]
  rcases le_total (δ * t) 1 with h | h
  · have : (δ * t) ^ 30 ≤ 1 := pow_le_one₀ (by positivity) h
    have : 0 ≤ (δ * t) ^ k := by positivity
    linarith
  · have : (δ * t) ^ 30 ≤ (δ * t) ^ k := pow_le_pow_right₀ h hk
    linarith

/-- `(a + b)^m ≤ 2^m(a^m + b^m)` for `a, b ≥ 0`. -/
theorem detect_add_pow (a b : ℝ) (m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ m ≤ (2 * b) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * b ^ m := mul_pow 2 b m
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
          have : 0 ≤ a ^ m := pow_nonneg ha m
          have : (0 : ℝ) ≤ 2 ^ m := by positivity
          nlinarith
  · calc (a + b) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * a ^ m := mul_pow 2 a m
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
          have : 0 ≤ b ^ m := pow_nonneg hb m
          have : (0 : ℝ) ≤ 2 ^ m := by positivity
          nlinarith

/-- `‖P_I x‖_{p,c} ≤ ‖x‖_{p,c}`. -/
theorem detect_wNorm_restrict (p : ℝ) (hp : 0 < p) (c : Site l → ℝ) (hc : ∀ y, 0 < c y)
    (I : Finset (Site l)) (x : Site l → ℂ) : wNorm p c (restrictTo I x) ≤ wNorm p c x :=
  detect_wNorm_mono p hp c hc _ _ fun y => by
    unfold restrictTo
    split_ifs <;> simp

/-- `Λ_s(P_I x) ≤ Λ_s(x)`. -/
theorem detect_lam_restrict (sc : Schedule) (c : Site l → ℝ) (hc : ∀ y, 0 < c y) (s : ℝ)
    (hA : 0 < sc.A s) (I : Finset (Site l)) (x : Site l → ℂ) :
    sc.Lam c s (restrictTo I x) ≤ sc.Lam c s x := by
  unfold Schedule.Lam
  have hb : 0 < bStar := by norm_num [bStar, dExp]
  have h1 := detect_wNorm_restrict bStar hb c hc I x
  have h2 := detect_wNorm_restrict (4 / 3) (by norm_num) c hc I x
  have h3 : 0 ≤ sc.A s ^ (-dExp) := Real.rpow_nonneg hA.le _
  nlinarith

/-- `‖·‖_{p,c}` depends only on the moduli. -/
theorem detect_wNorm_congr (p : ℝ) (c : Site l → ℝ) (u w : Site l → ℂ)
    (h : ∀ y, ‖u y‖ = ‖w y‖) : wNorm p c u = wNorm p c w := by
  unfold wNorm
  simp_rw [h]

/-- A weighted vector bound: if `|u_y| ≤ a|w_y| + b|w'_y|` then
`‖u‖_{4,c} ≤ a‖w‖_{4,c} + b‖w'‖_{4,c}` (`a, b ≥ 0`). -/
theorem detect_wNorm_comb (c : Site l → ℝ) (hc : ∀ y, 0 < c y) (u w w' : Site l → ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ y, ‖u y‖ ≤ a * ‖w y‖ + b * ‖w' y‖) :
    wNorm 4 c u ≤ a * wNorm 4 c w + b * wNorm 4 c w' := by
  have e1 : wNorm 4 c (fun y => (a : ℂ) * (‖w y‖ : ℂ)) = a * wNorm 4 c w := by
    rw [detect_wNorm_smul 4 (by norm_num) c hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha]
    congr 1
    exact detect_wNorm_congr 4 c _ _ fun y => by simp
  have e2 : wNorm 4 c (fun y => (b : ℂ) * (‖w' y‖ : ℂ)) = b * wNorm 4 c w' := by
    rw [detect_wNorm_smul 4 (by norm_num) c hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hb]
    congr 1
    exact detect_wNorm_congr 4 c _ _ fun y => by simp
  calc wNorm 4 c u ≤ wNorm 4 c (fun y => (a : ℂ) * (‖w y‖ : ℂ) + (b : ℂ) * (‖w' y‖ : ℂ)) := by
        refine detect_wNorm_mono 4 (by norm_num) c hc _ _ fun y => (h y).trans (le_of_eq ?_)
        have : (a : ℂ) * (‖w y‖ : ℂ) + (b : ℂ) * (‖w' y‖ : ℂ) =
            ((a * ‖w y‖ + b * ‖w' y‖ : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ _ := by
        rw [← e1, ← e2]
        exact detect_wNorm_add 4 (by norm_num) c hc _ _

end

/-! ### The mean at the restart -/

section

variable {l : ℕ} [NeZero l]

/-- `‖v S 0‖_{4,c} = 0`. -/
theorem detect_wNorm_zero_vec (c : Site l → ℝ) (S : Matrix (Site l) (Site l) ℂ)
    (v : Site l → ℝ) : wNorm 4 c (fun y => (v y : ℂ) * (S *ᵥ (0 : Site l → ℂ)) y) = 0 := by
  unfold wNorm
  simp only [mulVec_zero, Pi.zero_apply, mul_zero, norm_zero]
  rw [Real.zero_rpow (by norm_num)]
  simp only [mul_zero, Finset.sum_const_zero]
  rw [Real.zero_rpow (by norm_num)]

omit [NeZero l] in
/-- Restriction to the empty set is zero. -/
theorem detect_restrict_empty (x : Site l → ℂ) : restrictTo ∅ x = 0 := by
  funext a
  simp [restrictTo]

/-- The restart mean away from the start (`a > i`, §7.2.4 [sc-A9-7]): on a subdivision of
`B` into rectangles admissible at `a`, the local tests (7.17) give the weighted bounds
`‖(αρ_{·B})³⁰S x′‖_{4,c′} ≤ n·2δ^{−30}α³⁰L(a)Λ` and
`‖(d_mαρ_{·B})^m S x′‖_{4,c′} ≤ n α^m L(a)Λ`, `n` the number of pieces. -/
theorem detect_far (sc : Schedule) (da : RespData l) (a C₀ δ α Λ : ℝ) (k : ℕ)
    (hk : 30 ≤ k) (hko : k ∈ sc.orders) (hδ : 0 < δ) (hdk : sc.dw k a = δ)
    (hdm : ∀ m ∈ sc.orders, 0 ≤ sc.dw m a) (hc' : ∀ y, 0 < da.mass y) (hA : 0 < sc.A a)
    (hLT : LocalTests sc da a C₀ 1) (B : Finset (Site l)) {κ : Type*} (ι : Finset κ)
    (P : κ → Finset (Site l)) (hPB : ∀ q ∈ ι, P q ⊆ B)
    (hPR : ∀ q ∈ ι, (P q).Nonempty → IsRect (P q))
    (hPd : ∀ q ∈ ι, ∀ u ∈ P q, ∀ w ∈ P q, da.rho u w ≤ C₀) (x' : Site l → ℂ)
    (hx' : x' = fun b => ∑ q ∈ ι, restrictTo (P q) x' b) (S : Matrix (Site l) (Site l) ℂ)
    (hS : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) (hα0 : 0 ≤ α)
    (hΛ : sc.Lam da.mass a x' ≤ Λ) (hL : 0 ≤ sc.Lfun a) :
    wNorm 4 da.mass (fun y => (((α * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤
        ι.card * ((δ ^ 30)⁻¹ * α ^ 30 * (2 * (sc.Lfun a * Λ))) ∧
      ∀ m ∈ sc.orders, wNorm 4 da.mass (fun y =>
        (((sc.dw m a * α * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          ι.card * (α ^ m * (sc.Lfun a * Λ)) := by
  have hLam0 : ∀ z : Site l → ℂ, 0 ≤ sc.Lam da.mass a z := fun z => by
    unfold Schedule.Lam
    have := detect_wNorm_nonneg bStar da.mass hc' z
    have := detect_wNorm_nonneg (4 / 3) da.mass hc' z
    have := Real.rpow_nonneg hA.le (-dExp)
    positivity
  have hΛ0 : 0 ≤ Λ := (hLam0 x').trans hΛ
  -- the local tests on one piece
  have piece : ∀ q ∈ ι, (P q).Nonempty →
      wNorm 4 da.mass (S *ᵥ restrictTo (P q) x') ≤ sc.Lfun a * Λ ∧
      ∀ m ∈ sc.orders, wNorm 4 da.mass (fun y =>
        (((sc.dw m a * rhoSet da (P q) y) ^ m : ℝ) : ℂ) * (S *ᵥ restrictTo (P q) x') y) ≤
          sc.Lfun a * Λ := by
    intro q hq hne
    have hsupp : ∀ b ∉ P q, restrictTo (P q) x' b = 0 := fun b hb => by simp [restrictTo, hb]
    obtain ⟨h0, hm⟩ := hLT (P q) (hPR q hq hne) (hPd q hq) _ hsupp S hS
    have hlam := detect_lam_restrict sc da.mass hc' a hA (P q) x'
    have hb : sc.Lfun a * sc.Lam da.mass a (restrictTo (P q) x') ≤ sc.Lfun a * Λ :=
      mul_le_mul_of_nonneg_left (hlam.trans hΛ) hL
    rw [one_mul] at h0
    refine ⟨h0.trans hb, fun m hm' => ?_⟩
    have := hm m hm'
    rw [one_mul] at this
    exact this.trans hb
  have hK0 : 0 ≤ sc.Lfun a * Λ := mul_nonneg hL hΛ0
  constructor
  · refine detect_sum_bound ι P da.mass hc' S _ x' hx' _ fun q hq => ?_
    rcases (P q).eq_empty_or_nonempty with he | hne
    · rw [he, detect_restrict_empty, detect_wNorm_zero_vec]
      positivity
    · obtain ⟨h0, hm⟩ := piece q hq hne
      have hk' := hm k hko
      rw [hdk] at hk'
      set u := S *ᵥ restrictTo (P q) x'
      refine (detect_wNorm_comb da.mass hc' _ u
        (fun y => (((δ * rhoSet da (P q) y) ^ k : ℝ) : ℂ) * u y) ((δ ^ 30)⁻¹ * α ^ 30)
        ((δ ^ 30)⁻¹ * α ^ 30) (by positivity) (by positivity) fun y => ?_).trans ?_
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hρ0 := detect_rhoSet_nonneg da B y
        have hρP := detect_rhoSet_mono da B (P q) hne (hPB q hq) y
        have hρq0 := detect_rhoSet_nonneg da (P q) y
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have h30 := detect_pow30 (rhoSet da (P q) y) δ k hρq0 hδ hk
        have hm1 : (α * rhoSet da B y) ^ 30 ≤ α ^ 30 * rhoSet da (P q) y ^ 30 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρP 30) (by positivity)
        have hu := norm_nonneg (u y)
        have hi : 0 ≤ (δ ^ 30)⁻¹ := by positivity
        calc (α * rhoSet da B y) ^ 30 * ‖u y‖
            ≤ α ^ 30 * ((δ ^ 30)⁻¹ * (1 + (δ * rhoSet da (P q) y) ^ k)) * ‖u y‖ := by
              refine mul_le_mul_of_nonneg_right (hm1.trans ?_) hu
              exact mul_le_mul_of_nonneg_left h30 (by positivity)
          _ = (δ ^ 30)⁻¹ * α ^ 30 * ‖u y‖ +
              (δ ^ 30)⁻¹ * α ^ 30 * ((δ * rhoSet da (P q) y) ^ k * ‖u y‖) := by ring
      · have : 0 ≤ (δ ^ 30)⁻¹ * α ^ 30 := by positivity
        nlinarith
  · intro m hm
    refine detect_sum_bound ι P da.mass hc' S _ x' hx' _ fun q hq => ?_
    rcases (P q).eq_empty_or_nonempty with he | hne
    · rw [he, detect_restrict_empty, detect_wNorm_zero_vec]
      positivity
    · obtain ⟨_, hmm⟩ := piece q hq hne
      have hb := hmm m hm
      set u := S *ᵥ restrictTo (P q) x'
      refine (detect_wNorm_comb da.mass hc' _
        (fun y => (((sc.dw m a * rhoSet da (P q) y) ^ m : ℝ) : ℂ) * u y) u (α ^ m) 0
        (by positivity) le_rfl fun y => ?_).trans ?_
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero]
        have hρ0 := detect_rhoSet_nonneg da B y
        have hρP := detect_rhoSet_mono da B (P q) hne (hPB q hq) y
        have hd := hdm m hm
        have hρq0 := detect_rhoSet_nonneg da (P q) y
        rw [abs_of_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hd hα0) hρ0) m),
          abs_of_nonneg (pow_nonneg (mul_nonneg hd hρq0) m)]
        have : (sc.dw m a * α * rhoSet da B y) ^ m ≤
            α ^ m * (sc.dw m a * rhoSet da (P q) y) ^ m := by
          rw [show sc.dw m a * α * rhoSet da B y = α * (sc.dw m a * rhoSet da B y) by ring,
            mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hρP hd) m) (by positivity)
        calc (sc.dw m a * α * rhoSet da B y) ^ m * ‖u y‖
            ≤ α ^ m * (sc.dw m a * rhoSet da (P q) y) ^ m * ‖u y‖ :=
              mul_le_mul_of_nonneg_right this (norm_nonneg _)
          _ = _ := by ring
      · have := detect_wNorm_nonneg 4 da.mass hc' u
        nlinarith [pow_nonneg hα0 m]

/-- The restart mean at the start (`a = i`): on the cells of a comparable grid of cell diameter
at most `κ₊` meeting `B`, the incoming bounds `C_in` give, with `n` the number of these cells
and `W ≥ ‖x′‖_{4/3,c′}`, bounds `n K C_in⁺ W` for the unweighted, `W³⁰` and `(d_mW)^m` outputs. -/
theorem detect_init (sc : Schedule) (da : RespData l) (i δ α κp Cin W : ℝ) (k : ℕ)
    (hk : 30 ≤ k) (hko : k ∈ sc.orders) (hδ : 0 < δ) (hdk : sc.dw k i = δ)
    (hdm : ∀ m ∈ sc.orders, 0 ≤ sc.dw m i) (hc' : ∀ y, 0 < da.mass y) (hκp : 0 ≤ κp)
    (G : Spatial.CellGrid l) (hIC : InitCells sc da i G Cin)
    (hdiam : ∀ u w, G.cell u = G.cell w → da.rho u w ≤ κp) (B : Finset (Site l))
    (x' : Site l → ℂ) (hsupp : ∀ j ∉ B, x' j = 0) (S : Matrix (Site l) (Site l) ℂ)
    (hS : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hW : wNorm (4 / 3) da.mass x' ≤ W) :
    let n : ℝ := (((Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I).card
      : ℕ) : ℝ)
    wNorm 4 da.mass (S *ᵥ x') ≤ n * (max Cin 0 * W) ∧
      wNorm 4 da.mass (fun y => (((α * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤
        n * ((δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k + 2 ^ k) * (max Cin 0 * W)) ∧
      ∀ m ∈ sc.orders, wNorm 4 da.mass (fun y =>
        (((sc.dw m i * α * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          n * (2 ^ m * (1 + (sc.dw m i * κp) ^ m) * (max Cin 0 * W)) := by
  intro n
  set ι := Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I with hι
  have hx' : x' = fun b => ∑ I ∈ ι, restrictTo (cellSet G I) x' b := by
    funext b
    have hb : ∀ I, b ∈ cellSet G I ↔ G.cell b = I := fun I => by simp [cellSet]
    by_cases hbB : b ∈ B
    · rw [Finset.sum_eq_single (G.cell b)]
      · simp [restrictTo, hb]
      · intro I _ hI
        have : b ∉ cellSet G I := fun h => hI ((hb I).1 h).symm
        simp [restrictTo, this]
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hbB, rfl⟩) h
    · rw [hsupp b hbB]
      symm
      refine Finset.sum_eq_zero fun I _ => ?_
      simp only [restrictTo]
      split_ifs <;> simp [hsupp b hbB]
  have hW0 : 0 ≤ W := (detect_wNorm_nonneg _ _ hc' _).trans hW
  have hCW : ∀ I, max Cin 0 * W ≥ Cin * wNorm (4 / 3) da.mass (restrictTo (cellSet G I) x') := by
    intro I
    have hr := (detect_wNorm_restrict (4 / 3) (by norm_num) da.mass hc' (cellSet G I) x').trans hW
    have hr0 := detect_wNorm_nonneg (4 / 3) da.mass hc' (restrictTo (cellSet G I) x')
    have := le_max_right Cin 0
    have := le_max_left Cin 0
    nlinarith
  have hcell : ∀ I ∈ ι, ∃ b₀ ∈ B, b₀ ∈ cellSet G I := by
    intro I hI
    obtain ⟨b, hb, hbI⟩ := (Finset.mem_filter.1 hI).2
    exact ⟨b, hb, by simp [cellSet, hbI]⟩
  have hcd : ∀ I, ∀ u ∈ cellSet G I, ∀ w ∈ cellSet G I, da.rho u w ≤ κp := by
    intro I u hu w hw
    simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    exact hdiam u w (hu.trans hw.symm)
  have hρ : ∀ I ∈ ι, ∀ y, rhoSet da B y ≤ rhoSet da (cellSet G I) y + κp := by
    intro I hI y
    obtain ⟨b₀, hb₀, hb₀I⟩ := hcell I hI
    exact detect_rhoSet_cell da B (cellSet G I) κp b₀ hb₀ hb₀I (hcd I) y
  have hCin0 : 0 ≤ max Cin 0 * W := mul_nonneg (le_max_right _ _) hW0
  refine ⟨?_, ?_, ?_⟩
  · have := detect_sum_bound ι (cellSet G) da.mass hc' S (fun _ => 1) x' hx' (max Cin 0 * W)
      fun I _ => by
        have h := (hIC S hS I x').1
        refine le_trans (le_of_eq ?_) (h.trans (hCW I))
        congr 1
        funext y
        simp
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext y
    simp
  · refine detect_sum_bound ι (cellSet G) da.mass hc' S _ x' hx' _ fun I hI => ?_
    obtain ⟨h0, hm⟩ := hIC S hS I x'
    have hk' := hm k hko
    rw [hdk] at hk'
    set u := S *ᵥ restrictTo (cellSet G I) x'
    have hu0 := detect_wNorm_nonneg 4 da.mass hc' u
    refine (detect_wNorm_comb da.mass hc' _ u
      (fun y => (((δ * rhoSet da (cellSet G I) y) ^ k : ℝ) : ℂ) * u y)
      ((δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k)) ((δ ^ 30)⁻¹ * 2 ^ k)
      (by positivity) (by positivity) fun y => ?_).trans ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hρ0 := detect_rhoSet_nonneg da B y
      have hρI0 := detect_rhoSet_nonneg da (cellSet G I) y
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h1 : (α * rhoSet da B y) ^ 30 ≤ (rhoSet da (cellSet G I) y + κp) ^ 30 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 30
        calc α * rhoSet da B y ≤ 1 * rhoSet da B y := mul_le_mul_of_nonneg_right hα1 hρ0
          _ ≤ _ := by rw [one_mul]; exact hρ I hI y
      have h2 := detect_pow30 (rhoSet da (cellSet G I) y + κp) δ k (by positivity) hδ hk
      have h3 := detect_add_pow (δ * rhoSet da (cellSet G I) y) (δ * κp) k (by positivity)
        (by positivity)
      have hu := norm_nonneg (u y)
      have hi : 0 ≤ (δ ^ 30)⁻¹ := by positivity
      have h4 : (α * rhoSet da B y) ^ 30 ≤ (δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k) +
          (δ ^ 30)⁻¹ * 2 ^ k * (δ * rhoSet da (cellSet G I) y) ^ k := by
        refine h1.trans (h2.trans ?_)
        rw [mul_add (δ : ℝ)] at *
        nlinarith
      calc (α * rhoSet da B y) ^ 30 * ‖u y‖
          ≤ ((δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k) +
            (δ ^ 30)⁻¹ * 2 ^ k * (δ * rhoSet da (cellSet G I) y) ^ k) * ‖u y‖ :=
            mul_le_mul_of_nonneg_right h4 hu
        _ = _ := by ring
    · have e1 : wNorm 4 da.mass u ≤ max Cin 0 * W := h0.trans (hCW I)
      have e2 : wNorm 4 da.mass (fun y => (((δ * rhoSet da (cellSet G I) y) ^ k : ℝ) : ℂ) * u y) ≤
          max Cin 0 * W := hk'.trans (hCW I)
      have : 0 ≤ (δ ^ 30)⁻¹ := by positivity
      have : (0 : ℝ) ≤ 2 ^ k := by positivity
      have : 0 ≤ (δ * κp) ^ k := by positivity
      calc (δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k) * wNorm 4 da.mass u +
            (δ ^ 30)⁻¹ * 2 ^ k * wNorm 4 da.mass
              (fun y => (((δ * rhoSet da (cellSet G I) y) ^ k : ℝ) : ℂ) * u y)
          ≤ (δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k) * (max Cin 0 * W) +
            (δ ^ 30)⁻¹ * 2 ^ k * (max Cin 0 * W) := by gcongr
        _ = _ := by ring
  · intro m hm
    refine detect_sum_bound ι (cellSet G) da.mass hc' S _ x' hx' _ fun I hI => ?_
    obtain ⟨h0, hmm⟩ := hIC S hS I x'
    have hb := hmm m hm
    set u := S *ᵥ restrictTo (cellSet G I) x'
    have hd := hdm m hm
    refine (detect_wNorm_comb da.mass hc' _ u
      (fun y => (((sc.dw m i * rhoSet da (cellSet G I) y) ^ m : ℝ) : ℂ) * u y)
      (2 ^ m * (sc.dw m i * κp) ^ m) (2 ^ m) (by positivity) (by positivity) fun y => ?_).trans ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hρ0 := detect_rhoSet_nonneg da B y
      have hρI0 := detect_rhoSet_nonneg da (cellSet G I) y
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have h1 : (sc.dw m i * α * rhoSet da B y) ^ m ≤
          (sc.dw m i * rhoSet da (cellSet G I) y + sc.dw m i * κp) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← mul_add]
        calc sc.dw m i * α * rhoSet da B y ≤ sc.dw m i * 1 * rhoSet da B y := by
              gcongr
          _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hρ I hI y) hd
      have h2 := detect_add_pow (sc.dw m i * rhoSet da (cellSet G I) y) (sc.dw m i * κp) m
        (by positivity) (by positivity)
      have hu := norm_nonneg (u y)
      calc (sc.dw m i * α * rhoSet da B y) ^ m * ‖u y‖
          ≤ 2 ^ m * ((sc.dw m i * rhoSet da (cellSet G I) y) ^ m + (sc.dw m i * κp) ^ m) *
            ‖u y‖ := mul_le_mul_of_nonneg_right (h1.trans h2) hu
        _ = _ := by ring
    · have e1 : wNorm 4 da.mass u ≤ max Cin 0 * W := h0.trans (hCW I)
      have e2 := hb.trans (hCW I)
      have : (0 : ℝ) ≤ 2 ^ m := by positivity
      have : 0 ≤ (sc.dw m i * κp) ^ m := by positivity
      calc 2 ^ m * (sc.dw m i * κp) ^ m * wNorm 4 da.mass u + 2 ^ m * wNorm 4 da.mass
            (fun y => (((sc.dw m i * rhoSet da (cellSet G I) y) ^ m : ℝ) : ℂ) * u y)
          ≤ 2 ^ m * (sc.dw m i * κp) ^ m * (max Cin 0 * W) + 2 ^ m * (max Cin 0 * W) := by
            gcongr
        _ = _ := by ring

end

/-! ### Tail bounds for the probe outputs -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- The mean `M_x = N∑_jπ_jμ_jK_{xj}` of the linear statistic. -/
def detect_mean (π : Site l → ℝ) (μ : Site l → ℂ) (N : ℕ) (K : Site l → Site l → ℂ)
    (x : Site l) : ℂ :=
  N * ∑ j, (π j : ℂ) * μ j * K x j

/-- Markov's inequality on a probability space, in `ℝ≥0∞`. -/
theorem detect_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ) (hF0 : ∀ ω, 0 ≤ F ω) (hF : Integrable F P) (T E : ℝ) (hT : 0 < T)
    (hE : ∫ ω, F ω ∂P ≤ E) : P {ω | T < F ω} ≤ ENNReal.ofReal (E / T) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF0) hF T
  calc P {ω | T < F ω} ≤ P {ω | T ≤ F ω} := measure_mono fun ω (hω : T < F ω) =>
        (le_of_lt hω : T ≤ F ω)
    _ = ENNReal.ofReal (P.real {ω | T ≤ F ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (E / T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hT, mul_comm]
        linarith

/-- Fourth-moment tail of a weighted output: if `‖K_{xj}‖² = c_xD_{jx}r_j/N` with
`0 ≤ r_j ≤ 2`, and `∑_x c_x v_x⁴D_{jx}² ≤ W` on the support of `π`, then for `N ≥ 6080`,
`ℙ₁(F_v(Z − M) > T) ≤ 100W/T`. -/
theorem detect_tailF (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (hμ : ∀ j, ‖μ j‖ ≤ 1) (N : ℕ) (hN : 6080 ≤ N) (d : RespData l)
    (hc : ∀ x, 0 < d.mass x) (K : Site l → Site l → ℂ) (r : Site l → ℝ)
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 2) (hK : ∀ x j, ‖K x j‖ ^ 2 = d.mass x * d.D j x * r j / N)
    (v : Site l → ℝ) (W : ℝ)
    (hW : ∀ j, π j ≠ 0 → ∑ x, d.mass x * v x ^ 4 * d.D j x ^ 2 ≤ W) (T : ℝ) (hT : 0 < T) :
    probeLaw1 π μ N {w | T < probeF d v (fun x => detect_Z K w x - detect_mean π μ N K x)} ≤
      ENNReal.ofReal (100 * W / T) := by
  have hP : IsProbabilityMeasure (probeLaw1 π μ N) := by
    have := detect_drawLaw_prob π μ hπ hs
    unfold probeLaw1; infer_instance
  have hNr : (6080 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have mom := fun x => detect_moments π μ hπ hs hμ N K x
  have hF : ∀ w : Fin N → Site l × ℂ,
      probeF d v (fun x => detect_Z K w x - detect_mean π μ N K x) =
      ∑ x, v x ^ 4 / d.mass x *
        ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 4 := fun w => by
    unfold probeF detect_mean
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only
    ring
  simp_rw [hF]
  have hint : Integrable (fun w => ∑ x, v x ^ 4 / d.mass x *
      ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 4) (probeLaw1 π μ N) :=
    integrable_finsetSum _ fun x _ => (mom x).2.2.1.const_mul _
  refine detect_markov _ _ (fun w => Finset.sum_nonneg fun x _ =>
    mul_nonneg (div_nonneg (by positivity) (hc x).le) (by positivity)) hint T _ hT ?_
  rw [integral_finsetSum _ fun x _ => (mom x).2.2.1.const_mul _]
  have hW0 : ∀ j, π j ≠ 0 → 0 ≤ W := fun j hj =>
    (Finset.sum_nonneg fun x _ => by have := hc x; positivity).trans (hW j hj)
  calc ∑ x, ∫ w, v x ^ 4 / d.mass x *
        ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 4 ∂probeLaw1 π μ N
      ≤ ∑ x, v x ^ 4 / d.mass x * ((6080 * N + 24 * N ^ 2) * ∑ j, π j * ‖K x j‖ ^ 4) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mom x).2.2.2
          (div_nonneg (by positivity) (hc x).le)
    _ = (6080 / N + 24) * ∑ j, π j * r j ^ 2 * ∑ x, d.mass x * v x ^ 4 * d.D j x ^ 2 := by
        have e : ∀ x j, ‖K x j‖ ^ 4 = (d.mass x * d.D j x * r j / N) ^ 2 := fun x j => by
          rw [← hK x j]; ring
        simp_rw [e, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
        have := hc x
        field_simp
    _ ≤ (6080 / N + 24) * ∑ j, π j * 4 * W := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
        by_cases hj : π j = 0
        · simp [hj]
        · have h1 : r j ^ 2 ≤ 4 := by nlinarith [hr j]
          have h2 := hW j hj
          have h3 : 0 ≤ ∑ x, d.mass x * v x ^ 4 * d.D j x ^ 2 :=
            Finset.sum_nonneg fun x _ => by have := hc x; positivity
          have h4 : 0 ≤ r j ^ 2 := sq_nonneg _
          have := hπ j
          have hW0j := hW0 j hj
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (hπ j)) h2 h3 (by positivity)
    _ ≤ 100 * W := by
        have hsum : ∑ j, π j * 4 * W ≤ 4 * max W 0 := by
          calc ∑ j, π j * 4 * W ≤ ∑ j, π j * 4 * max W 0 :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _)
                  (by have := hπ j; positivity)
            _ = 4 * max W 0 := by rw [← Finset.sum_mul, ← Finset.sum_mul, hs]; ring
        have hW' : max W 0 = W ∨ ∑ j, π j * 4 * W = 0 := by
          by_cases h : ∃ j, π j ≠ 0
          · obtain ⟨j, hj⟩ := h
            left; exact max_eq_left (hW0 j hj)
          · push Not at h
            right; simp [h]
        have hc1 : 6080 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact hNr
        have hc0 : 0 ≤ 6080 / (N : ℝ) := by positivity
        rcases hW' with h | h
        · rw [h] at hsum
          have hW0' : 0 ≤ W := by rw [← h]; exact le_max_right _ _
          nlinarith
        · rw [h, mul_zero]
          have : 0 ≤ W ∨ W < 0 := le_or_gt 0 W
          rcases this with h' | h'
          · positivity
          · exfalso
            have := hs
            have : ∑ j, π j = 0 := by
              have e : ∑ j, π j * 4 * W = (∑ j, π j) * (4 * W) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
              rw [e] at h
              rcases mul_eq_zero.1 h with h1 | h1
              · exact h1
              · linarith
            linarith

/-- Second-moment tail: if `∑_x ‖K_{xj}‖² ≤ 2/N` for all `j`, then
`ℙ₁(‖Z − M‖₂² > T) ≤ 4/T`. -/
theorem detect_tail2 (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (hμ : ∀ j, ‖μ j‖ ≤ 1) (N : ℕ) (hN : 0 < N) (K : Site l → Site l → ℂ)
    (hK : ∀ j, ∑ x, ‖K x j‖ ^ 2 ≤ 2 / N) (T : ℝ) (hT : 0 < T) :
    probeLaw1 π μ N {w | T < sqSum (fun x => detect_Z K w x - detect_mean π μ N K x)} ≤
      ENNReal.ofReal (4 / T) := by
  have hP : IsProbabilityMeasure (probeLaw1 π μ N) := by
    have := detect_drawLaw_prob π μ hπ hs
    unfold probeLaw1; infer_instance
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have mom := fun x => detect_moments π μ hπ hs hμ N K x
  have hint : Integrable (fun w => sqSum (fun x => detect_Z K w x - detect_mean π μ N K x))
      (probeLaw1 π μ N) := by
    unfold sqSum detect_mean
    exact integrable_finsetSum _ fun x _ => (mom x).1
  refine detect_markov _ _ (fun w => Finset.sum_nonneg fun x _ => by positivity) hint T 4 hT ?_
  simp only [sqSum, detect_mean]
  rw [integral_finsetSum _ fun x _ => (mom x).1]
  calc ∑ x, ∫ w, ‖detect_Z K w x - N * ∑ j, (π j : ℂ) * μ j * K x j‖ ^ 2 ∂probeLaw1 π μ N
      ≤ ∑ x, 2 * N * ∑ j, π j * ‖K x j‖ ^ 2 := Finset.sum_le_sum fun x _ => (mom x).2.1
    _ = 2 * N * ∑ j, π j * ∑ x, ‖K x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ 2 * N * ∑ j, π j * (2 / N) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hK j) (hπ j)) (by positivity)
    _ = 4 := by
        rw [← Finset.sum_mul, hs]
        field_simp
        ring

/-- `F_v(u + w) ≤ 8(F_v(u) + F_v(w))`. -/
theorem detect_probeF_add (d : RespData l) (hc : ∀ x, 0 < d.mass x) (v : Site l → ℝ)
    (u w : Site l → ℂ) :
    probeF d v (fun x => u x + w x) ≤ 8 * (probeF d v u + probeF d v w) := by
  unfold probeF
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖u x + w x‖ ^ 4 ≤ 8 * (‖u x‖ ^ 4 + ‖w x‖ ^ 4) := by
    have t := norm_add_le (u x) (w x)
    have a := norm_nonneg (u x)
    have b := norm_nonneg (w x)
    have c : ‖u x + w x‖ ^ 4 ≤ (‖u x‖ + ‖w x‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) t 4
    nlinarith [sq_nonneg (‖u x‖ - ‖w x‖), sq_nonneg (‖u x‖ + ‖w x‖), mul_nonneg a b,
      sq_nonneg (‖u x‖ ^ 2 - ‖w x‖ ^ 2)]
  have hv : 0 ≤ v x ^ 4 / d.mass x := div_nonneg (by positivity) (hc x).le
  calc v x ^ 4 * ‖u x + w x‖ ^ 4 / d.mass x = v x ^ 4 / d.mass x * ‖u x + w x‖ ^ 4 := by ring
    _ ≤ v x ^ 4 / d.mass x * (8 * (‖u x‖ ^ 4 + ‖w x‖ ^ 4)) := mul_le_mul_of_nonneg_left h1 hv
    _ = _ := by ring

/-- `‖u + w‖₂² ≤ 2‖u‖₂² + 2‖w‖₂²`. -/
theorem detect_sqSum_add (u w : Site l → ℂ) :
    sqSum (fun x => u x + w x) ≤ 2 * sqSum u + 2 * sqSum w := by
  unfold sqSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have t := norm_add_le (u x) (w x)
  have a := norm_nonneg (u x)
  have b := norm_nonneg (w x)
  have c : ‖u x + w x‖ ^ 2 ≤ (‖u x‖ + ‖w x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  nlinarith [sq_nonneg (‖u x‖ - ‖w x‖)]

end

/-! ### The means of the probe outputs -/

section

variable {l : ℕ} [NeZero l]

/-- The means of the outputs (§7.2.4): for the tilted law with
`π_jμ_j = √(𝔪/N)θ√c_j r_j^{−1}x_j`, `c_j = h_s y_j²`, the output of a state `d` with
`𝔪_d = 𝔪` and `S_{xj} = β_d√(y_x y_j)M_{xj}` has mean `θ S x̃`,
`x̃_j = (h_s/h_d)^{1/2}(y_j/y^d_j)^{1/2}x_j`. -/
theorem detect_mean_eq (π : Site l → ℝ) (μ : Site l → ℂ) (θ m hs : ℝ) (N : ℕ)
    (y y' : Site l → ℝ) (x : Site l → ℂ) (d : RespData l) (M S : Matrix (Site l) (Site l) ℂ)
    (hπx : ∀ j, π j = 0 → x j = 0)
    (hμ : ∀ j, μ j = if π j = 0 then 0 else
      ((Real.sqrt (m / N) * θ * Real.sqrt (hs * y j ^ 2) / (Real.sqrt (y j / y' j) * π j) : ℝ) :
        ℂ) * x j)
    (hS : ∀ x j, S x j = ((d.β * Real.sqrt (d.y x) * Real.sqrt (d.y j) : ℝ) : ℂ) * M x j)
    (hm : 0 < m) (hN : 0 < N) (hθ : 0 < θ) (hhs : 0 < hs) (hdm : d.m = m) (hdβ : 0 < d.β)
    (hy : ∀ j, 0 < y j) (hy' : ∀ j, 0 < y' j) (hyd : ∀ j, 0 < d.y j) :
    (fun x0 => detect_mean π μ N (detect_K d M N m y') x0) = fun x0 => (θ : ℂ) *
      (S *ᵥ fun j => ((Real.sqrt (hs / d.h) * Real.sqrt (y j / d.y j) : ℝ) : ℂ) * x j) x0 := by
  have hdh : 0 < d.h := div_pos hdβ (hdm ▸ hm)
  have hβ : d.β = m * d.h := by
    rw [← hdm]; unfold RespData.h; field_simp [(hdm ▸ hm : 0 < d.m).ne']
  funext x0
  unfold detect_mean
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : ∀ j, Real.sqrt (y j / y' j) ≠ 0 := fun j =>
    (Real.sqrt_pos.2 (div_pos (hy j) (hy' j))).ne'
  have hpm : (π j : ℂ) * μ j = ((Real.sqrt (m / N) * θ * Real.sqrt (hs * y j ^ 2) /
      Real.sqrt (y j / y' j) : ℝ) : ℂ) * x j := by
    rw [hμ j]
    exact detect_pimu π (fun j => Real.sqrt (m / N) * θ * Real.sqrt (hs * y j ^ 2))
      (fun j => Real.sqrt (y j / y' j)) x hπx hb j
  have hc := detect_coef m θ hs d.h (y j) (y' j) (d.y x0) (d.y j) N hm hN hθ hhs hdh (hy j)
    (hy' j) (hyd x0) (hyd j)
  rw [← hβ] at hc
  calc (N : ℂ) * ((π j : ℂ) * μ j * detect_K d M N m y' x0 j)
      = (((N : ℝ) * (Real.sqrt (m / N) * θ * Real.sqrt (hs * y j ^ 2) / Real.sqrt (y j / y' j)) *
          (m * Real.sqrt (d.h * d.y x0)) * (1 / Real.sqrt (N * m * y' j)) : ℝ) : ℂ) *
          (M x0 j * x j) := by
        have e : (N : ℂ) * ((π j : ℂ) * μ j * detect_K d M N m y' x0 j) =
            (N : ℂ) * (((π j : ℂ) * μ j) * detect_K d M N m y' x0 j) := by ring
        rw [e, hpm]
        unfold detect_K
        rw [hdm]
        push_cast
        ring
    _ = ((θ * (d.β * Real.sqrt (d.y x0) * Real.sqrt (d.y j)) *
          (Real.sqrt (hs / d.h) * Real.sqrt (y j / d.y j)) : ℝ) : ℂ) * (M x0 j * x j) := by
        rw [hc]
    _ = _ := by
        rw [hS x0 j]
        push_cast
        ring

/-- `‖G^H_{xj}‖ = ‖G_{xj}‖` for a symmetric resolvent. -/
theorem detect_GH_norm (d : RespData l) (hGs : ∀ x j, d.G j x = d.G x j) (x j : Site l) :
    ‖d.Gᴴ x j‖ = ‖d.G x j‖ := by
  rw [conjTranspose_apply, norm_star, hGs]

end

/-! ### The restart mean is small -/

section

variable {l : ℕ} [NeZero l]

/-- `A^x ≤ 8B^x` for `0 < A ≤ 2B`, `0 ≤ x ≤ 3`. -/
theorem detect_rpow_two (A B x : ℝ) (hA : 0 < A) (hAB : A ≤ 2 * B) (hx : 0 ≤ x) (hx3 : x ≤ 3) :
    A ^ x ≤ 8 * B ^ x := by
  have hB : 0 ≤ B := by linarith
  calc A ^ x ≤ (2 * B) ^ x := Real.rpow_le_rpow hA.le hAB hx
    _ = 2 ^ x * B ^ x := Real.mul_rpow (by norm_num) hB
    _ ≤ 8 * B ^ x := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB _)
        calc (2 : ℝ) ^ x ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx3
          _ = 8 := by norm_num

/-- `e^{x}^{−n} = e^{−nx}`. -/
theorem detect_exp_zpow (x : ℝ) (n : ℕ) :
    Real.exp x ^ (-(n : ℤ)) = Real.exp (-(n * x)) := by
  rw [_root_.zpow_neg, zpow_natCast, ← Real.exp_natCast_mul, Real.exp_neg]

/-- `e^{Δ}α^n ≤ e^{−Δ/4}` for `α = e^{(a−f)/4}`, `a − f ≤ −Δ ≤ 0`, `n ≥ 5`. -/
theorem detect_exp_decay (a f Δ : ℝ) (hΔ : 0 ≤ Δ) (haf : a - f ≤ -Δ) (n : ℕ) (hn : 5 ≤ n) :
    Real.exp Δ * Real.exp ((a - f) / 4) ^ n ≤ Real.exp (-(Δ / 4)) := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (5 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- The number of pieces of side `p > P` along a side of length `w ≤ 2R + 1`,
`R ≤ EP`, is at most `2E + 1`. -/
theorem detect_count_one (w p : ℕ) (hp : 0 < p) (R P E : ℝ) (hwR : (w : ℝ) ≤ 2 * R + 1)
    (hP : P < p) (hPpos : 0 < P) (hE : 0 ≤ E) (hRE : R ≤ E * P) :
    (((w - 1) / p + 1 : ℕ) : ℝ) ≤ 2 * E + 1 := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    simp only [Nat.zero_sub, Nat.zero_div, zero_add, Nat.cast_one]
    linarith
  have h1 : (w - 1) / p * p ≤ w - 1 := Nat.div_mul_le_self _ _
  have hq0 : (0 : ℝ) ≤ (((w - 1) / p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (((w - 1) / p : ℕ) : ℝ) * p ≤ 2 * R := by
    have h3 : (((w - 1) / p * p : ℕ) : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : ((w - 1 : ℕ) : ℝ) ≤ 2 * R := by
      rw [Nat.cast_sub hw]
      push_cast
      linarith
    push_cast at h3
    linarith
  have h3 : (((w - 1) / p : ℕ) : ℝ) * P ≤ 2 * E * P := by
    have : (((w - 1) / p : ℕ) : ℝ) * P ≤ (((w - 1) / p : ℕ) : ℝ) * p :=
      mul_le_mul_of_nonneg_left hP.le hq0
    linarith
  have h4 : (((w - 1) / p : ℕ) : ℝ) ≤ 2 * E := le_of_mul_le_mul_right h3 hPpos
  push_cast
  linarith

/-- `a·b·c ≤ a'·b'·c'` for nonnegative factors. -/
theorem detect_mul3 (a b c a' b' c' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (haa : a ≤ a')
    (hbb : b ≤ b') (hcc : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul haa hbb hb (ha.trans haa)) hcc hc
    (mul_nonneg (ha.trans haa) (hb.trans hbb))

/-- The constant `K = (1 + δ^{−30})(1 + 2^{4k}(1 + (δκ₊)^k + κ₊^{4k}))` of the start bound
dominates the per-cell constants of the three outputs. -/
theorem detect_K_bounds (δ κp : ℝ) (k : ℕ) (hδ : 0 < δ) (hκp : 0 ≤ κp) :
    1 ≤ (1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k))) ∧
      (δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k + 2 ^ k) ≤
        (1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k))) ∧
      2 ^ k * (1 + (δ * κp) ^ k) ≤
        (1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k))) ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 → 2 ^ (4 * k) * (1 + (d * κp) ^ (4 * k)) ≤
        (1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k))) := by
  set Q : ℝ := 1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)) with hQ
  have hδi : 0 ≤ (δ ^ 30)⁻¹ := by positivity
  have hp1 : (0 : ℝ) ≤ 2 ^ (4 * k) := by positivity
  have hp2 : 0 ≤ (δ * κp) ^ k := by positivity
  have hp3 : 0 ≤ κp ^ (4 * k) := by positivity
  have hp4 : (2 : ℝ) ^ k ≤ 2 ^ (4 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hQ1 : 1 ≤ Q := by
    have := mul_nonneg hp1 (by positivity : (0 : ℝ) ≤ 1 + (δ * κp) ^ k + κp ^ (4 * k))
    linarith
  have hQK : Q ≤ (1 + (δ ^ 30)⁻¹) * Q := by
    have := mul_nonneg hδi (by linarith : (0 : ℝ) ≤ Q)
    linarith
  refine ⟨hQ1.trans hQK, ?_, ?_, fun d hd0 hd1 => ?_⟩
  · have h1 : 1 + 2 ^ k * (δ * κp) ^ k + 2 ^ k ≤ Q := by
      have := mul_le_mul_of_nonneg_right hp4 hp2
      have := mul_le_mul_of_nonneg_right hp4 (by positivity : (0 : ℝ) ≤ 1 + κp ^ (4 * k))
      rw [hQ]
      nlinarith
    calc (δ ^ 30)⁻¹ * (1 + 2 ^ k * (δ * κp) ^ k + 2 ^ k) ≤ (δ ^ 30)⁻¹ * Q :=
          mul_le_mul_of_nonneg_left h1 hδi
      _ ≤ (1 + (δ ^ 30)⁻¹) * Q := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · refine le_trans ?_ hQK
    have := mul_le_mul_of_nonneg_right hp4 (by positivity : (0 : ℝ) ≤ 1 + (δ * κp) ^ k)
    have := mul_nonneg hp1 hp3
    rw [hQ]
    nlinarith
  · refine le_trans ?_ hQK
    have h1 : (d * κp) ^ (4 * k) ≤ κp ^ (4 * k) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have := mul_le_mul_of_nonneg_left h1 hp1
    have := mul_nonneg hp1 hp2
    rw [hQ]
    nlinarith

/-- The restart mean at the start `a = i` (§7.2.4): from the incoming cell bounds on the
cells of a comparable grid, `θ‖vSx′‖_{4,c′} ≤ 1/40` for `v = 1`, `W³⁰`, `(d_mW)^m`,
`θ = σ/L(f)`, when `320σC_p e^{D₁}K C_in⁺ ≤ λA(a)²`. -/
theorem detect_restart_init (sc : Schedule) (k : ℕ) (δ : ℝ) (da ds : RespData l)
    (B : Finset (Site l)) (a s f σ : ℝ) (x' : Site l → ℂ) (hk : 600 ≤ k) (hko : k ∈ sc.orders)
    (hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k) (hδ : 0 < δ) (hdk : ∀ t, sc.dw k t = δ)
    (hdm : ∀ m ∈ sc.orders, m ≠ k → ∀ t, 0 < sc.dw m t ∧ sc.dw m t ≤ 1)
    (hanti : Antitone sc.A) (hA1 : ∀ t, 1 ≤ sc.A t) (hlam : 0 < sc.lamOp) (hσ : 0 < σ)
    (has : a ≤ s) (hsf : s ≤ f) (hAaf : sc.A a ≤ 2 * sc.A f)
    (hc' : ∀ y, 0 < da.mass y) (hha : 0 < da.h)
    (hhrel : Real.sqrt da.h = Real.exp ((s - a) / 2) * Real.sqrt ds.h)
    (hsupp : ∀ j ∉ B, x' j = 0)
    (hW43 : wNorm (4 / 3) da.mass x' ≤ Real.exp (-((s - a) / 4)) * sc.A s ^ dExp)
    (C₀ : ℝ) (hBd : ∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀)
    (Gi : Spatial.CellGrid l) (κm κp Cin Cp D1 : ℝ) (hD1 : s - a ≤ D1)
    (hcomp : Gi.Comparable κm κp (1 / Real.sqrt da.h)) (hIC : InitCells sc da a Gi Cin)
    (hκ : 0 < κm ∧ κm ≤ κp)
    (hCpl : ∀ (α : ℝ), 0 < α → α ≤ 1 → Gi.Comparable κm κp (1 / Real.sqrt da.h) →
      (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Gi.k₁ × Fin Gi.k₂ => ∃ b ∈ B, Gi.cell b = I).card : ℕ) :
        ℝ) ≤ Cp * α ^ (-4 : ℤ))
    (hinitc : 320 * σ * Cp * Real.exp D1 *
      ((1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))) * max Cin 0 ≤
        sc.lamOp * sc.A a ^ 2)
    (S : Matrix (Site l) (Site l) ℂ)
    (hS : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) :
    σ / sc.Lfun f * wNorm 4 da.mass (S *ᵥ x') ≤ 1 / 40 ∧
      σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((Real.exp ((a - f) / 4) * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤ 1 / 40 ∧
      ∀ m ∈ sc.orders, σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((sc.dw m a * Real.exp ((a - f) / 4) * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          1 / 40 := by
  -- amplitudes
  have hd0 : (0 : ℝ) ≤ dExp := by norm_num [dExp]
  have hd1 : dExp ≤ 1 := by norm_num [dExp]
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hAa : 0 < sc.A a := lt_of_lt_of_le one_pos (hA1 a)
  have hAs : 0 < sc.A s := lt_of_lt_of_le one_pos (hA1 s)
  have hAsa : sc.A s ≤ sc.A a := hanti has
  have hAfp := Real.rpow_pos_of_pos hAf (2 + dExp)
  have hLf : 0 < sc.Lfun f := mul_pos hlam hAfp
  have hθ : 0 < σ / sc.Lfun f := div_pos hσ hLf
  set θ := σ / sc.Lfun f with hθdef
  set Δ := s - a with hΔ
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
  set α := Real.exp ((a - f) / 4) with hαdef
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hAsd : sc.A s ^ dExp ≤ sc.A a ^ dExp := Real.rpow_le_rpow hAs.le hAsa hd0
  have hE1 : Real.exp (-(Δ / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hEp : 0 < Real.exp (-(Δ / 4)) := Real.exp_pos _
  have hord5 : ∀ m ∈ sc.orders, 5 ≤ m := fun m hm => by rcases hord m hm with h | h <;> omega
  have hδi : 0 ≤ (δ ^ 30)⁻¹ := by positivity
  -- `θ L(a) ≤ 8σ`
  have hLa : 0 ≤ sc.Lfun a := mul_nonneg hlam.le (Real.rpow_nonneg hAa.le _)
  have hθL : θ * sc.Lfun a ≤ 8 * σ := by
    have h := detect_rpow_two (sc.A a) (sc.A f) (2 + dExp) hAa hAaf (by positivity)
      (by linarith)
    rw [hθdef, Schedule.Lfun, Schedule.Lfun, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc σ * (sc.lamOp * sc.A a ^ (2 + dExp)) ≤ σ * (sc.lamOp * (8 * sc.A f ^ (2 + dExp))) := by
          gcongr
      _ = 8 * σ * (sc.lamOp * sc.A f ^ (2 + dExp)) := by ring
  have hθL0 : 0 ≤ θ * sc.Lfun a := mul_nonneg hθ.le hLa
  have hκp : 0 ≤ κp := hκ.1.le.trans hκ.2
  have hdiam : ∀ u w, Gi.cell u = Gi.cell w → da.rho u w ≤ κp := fun u w h =>
    detect_cell_diam da Gi κm κp hcomp hha u w h
  have hdm0 : ∀ m ∈ sc.orders, 0 ≤ sc.dw m a := fun m hm => by
    by_cases h : m = k
    · rw [h, hdk]; exact hδ.le
    · exact (hdm m hm h a).1.le
  have hW43' : wNorm (4 / 3) da.mass x' ≤ sc.A s ^ dExp := by
    refine hW43.trans ?_
    have := mul_le_mul_of_nonneg_right hE1 (Real.rpow_nonneg hAs.le dExp)
    rwa [one_mul] at this
  have hInit := detect_init sc da a δ α κp Cin (sc.A s ^ dExp) k (by omega) hko hδ (hdk a)
    hdm0 hc' hκp Gi hIC hdiam B x' hsupp S hS hα0.le hα1 hW43'
  simp only at hInit
  obtain ⟨i1, i2, i3⟩ := hInit
  set n : ℝ := (((Finset.univ.filter fun I : Fin Gi.k₁ × Fin Gi.k₂ =>
    ∃ b ∈ B, Gi.cell b = I).card : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  -- the number of cells
  have hncount : n ≤ Cp * Real.exp D1 ∧ 0 ≤ Cp := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · have h := hCpl 1 one_pos le_rfl hcomp (fun u hu => by simp [hBe] at hu)
      simp only [_root_.one_zpow, mul_one] at h
      have hCp : 0 ≤ Cp := (Nat.cast_nonneg _).trans h
      have : n = 0 := by simp [hn, hBe]
      rw [this]
      exact ⟨by positivity, hCp⟩
    have h := hCpl (Real.exp (-(Δ / 4))) hEp hE1 hcomp (fun u hu w hw => by
        have e : da.rho u w = Real.exp (Δ / 2) * ds.rho u w := by
          unfold RespData.rho
          rw [hhrel]
          ring
        have e2 : Real.exp (-(Δ / 4)) ^ (-2 : ℤ) = Real.exp (Δ / 2) := by
          rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, detect_exp_zpow]
          congr 1
          push_cast
          ring
        rw [e, e2, mul_comm C₀]
        exact mul_le_mul_of_nonneg_left (hBd u hu w hw) (Real.exp_pos _).le)
    have e4 : Real.exp (-(Δ / 4)) ^ (-4 : ℤ) = Real.exp Δ := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, detect_exp_zpow]
      congr 1
      push_cast
      ring
    rw [e4] at h
    have hCp : 0 ≤ Cp := by
      have := (Nat.cast_nonneg _).trans h
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    exact ⟨h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hD1) hCp), hCp⟩
  obtain ⟨hncount, hCp⟩ := hncount
  -- the final constant
  obtain ⟨hK1, hK30, hKk, hK4k⟩ := detect_K_bounds δ κp k hδ hκp
  set K : ℝ := (1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k))) with hK
  have hM0 : 0 ≤ max Cin 0 := le_max_right _ _
  have hW0 : 0 ≤ sc.A s ^ dExp := Real.rpow_nonneg hAs.le _
  have hCW : 0 ≤ max Cin 0 * sc.A s ^ dExp := mul_nonneg hM0 hW0
  have hc := hinitc
  have hAs' : sc.A s ^ dExp * sc.A a ^ 2 ≤ 8 * sc.A f ^ (2 + dExp) := by
    have h1 := detect_rpow_two (sc.A a) (sc.A f) (2 + dExp) hAa hAaf (by positivity)
      (by linarith)
    rw [Real.rpow_add hAa, Real.rpow_two] at h1
    have : sc.A s ^ dExp * sc.A a ^ 2 ≤ sc.A a ^ dExp * sc.A a ^ 2 :=
      mul_le_mul_of_nonneg_right hAsd (by positivity)
    nlinarith
  have fin : ∀ Kc, 0 ≤ Kc → Kc ≤ K → θ * (n * (Kc * (max Cin 0 * sc.A s ^ dExp))) ≤ 1 / 40 := by
    intro Kc hKc0 hKcK
    have h1 : n * (Kc * (max Cin 0 * sc.A s ^ dExp)) ≤
        Cp * Real.exp D1 * (K * (max Cin 0 * sc.A s ^ dExp)) :=
      mul_le_mul hncount (mul_le_mul_of_nonneg_right hKcK hCW) (mul_nonneg hKc0 hCW)
        (mul_nonneg hCp (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left h1 hθ.le).trans ?_
    rw [hθdef, Schedule.Lfun, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc σ * (Cp * Real.exp D1 * (K * (max Cin 0 * sc.A s ^ dExp)))
        = (320 * σ * Cp * Real.exp D1 * K * max Cin 0) * sc.A s ^ dExp / 320 := by ring
      _ ≤ (sc.lamOp * sc.A a ^ 2) * sc.A s ^ dExp / 320 := by gcongr
      _ = sc.lamOp * (sc.A s ^ dExp * sc.A a ^ 2) / 320 := by ring
      _ ≤ sc.lamOp * (8 * sc.A f ^ (2 + dExp)) / 320 := by gcongr
      _ = 1 / 40 * (sc.lamOp * sc.A f ^ (2 + dExp)) := by ring
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · refine (mul_le_mul_of_nonneg_left i1 hθ.le).trans ?_
    have := fin 1 zero_le_one hK1
    rwa [one_mul] at this
  · exact (mul_le_mul_of_nonneg_left i2 hθ.le).trans (fin _ (by positivity) hK30)
  · refine (mul_le_mul_of_nonneg_left (i3 m hm) hθ.le).trans (fin _ (by
      have := hdm0 m hm; positivity) ?_)
    rcases hord m hm with h | h
    · subst h
      rw [hdk a]
      exact hKk
    · have hmk : m ≠ k := by omega
      obtain ⟨hd0', hd1'⟩ := hdm m hm hmk a
      have := hK4k _ hd0'.le hd1'
      rw [← h] at this
      exact this

/-- The restart mean away from the start (§7.2.4): from the local tests at `a` on a
subdivision of `B` into rectangles admissible at `a`, `θ‖vSx′‖_{4,c′} ≤ 1/40` for `v = 1`,
`W³⁰`, `(d_mW)^m`, `θ = σ/L(f)`, when `e^{−(s−a)/4}σ(8/λ + 432δ^{−30} + 216) ≤ 1/40`. -/
theorem detect_restart_far (sc : Schedule) (k : ℕ) (δ : ℝ) (da ds : RespData l)
    (B : Finset (Site l)) (a s f σ : ℝ) (x' : Site l → ℂ) (hk : 600 ≤ k) (hko : k ∈ sc.orders)
    (hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k) (hδ : 0 < δ) (hdk : ∀ t, sc.dw k t = δ)
    (hdm : ∀ m ∈ sc.orders, m ≠ k → ∀ t, 0 < sc.dw m t ∧ sc.dw m t ≤ 1)
    (hanti : Antitone sc.A) (hA1 : ∀ t, 1 ≤ sc.A t) (hlam : 0 < sc.lamOp) (hσ : 0 < σ)
    (has : a ≤ s) (hsf : s ≤ f) (hAaf : sc.A a ≤ 2 * sc.A f)
    (hc' : ∀ y, 0 < da.mass y) (hha : 0 < da.h)
    (hhrel : Real.sqrt da.h = Real.exp ((s - a) / 2) * Real.sqrt ds.h)
    (hsupp : ∀ j ∉ B, x' j = 0)
    (hW43 : wNorm (4 / 3) da.mass x' ≤ Real.exp (-((s - a) / 4)) * sc.A s ^ dExp)
    (C₀ : ℝ) (hBd : ∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀)
    (hhs : 0 < ds.h) (hWb : wNorm bStar da.mass x' ≤ 2) (hBR : IsRect B) (hC₀ : 0 < C₀)
    (hglob : ∀ S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 da.mass (S *ᵥ x) ≤ sc.A a ^ 2 * wNorm (4 / 3) da.mass x)
    (hLTa : LocalTests sc da a C₀ 1)
    (hEf : Real.exp (-((s - a) / 4)) * σ * (8 / sc.lamOp + 432 * (δ ^ 30)⁻¹ + 216) ≤ 1 / 40)
    (S : Matrix (Site l) (Site l) ℂ)
    (hS : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) :
    σ / sc.Lfun f * wNorm 4 da.mass (S *ᵥ x') ≤ 1 / 40 ∧
      σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((Real.exp ((a - f) / 4) * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤ 1 / 40 ∧
      ∀ m ∈ sc.orders, σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((sc.dw m a * Real.exp ((a - f) / 4) * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          1 / 40 := by
  -- amplitudes
  have hd0 : (0 : ℝ) ≤ dExp := by norm_num [dExp]
  have hd1 : dExp ≤ 1 := by norm_num [dExp]
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hAa : 0 < sc.A a := lt_of_lt_of_le one_pos (hA1 a)
  have hAs : 0 < sc.A s := lt_of_lt_of_le one_pos (hA1 s)
  have hAsa : sc.A s ≤ sc.A a := hanti has
  have hAfp := Real.rpow_pos_of_pos hAf (2 + dExp)
  have hLf : 0 < sc.Lfun f := mul_pos hlam hAfp
  have hθ : 0 < σ / sc.Lfun f := div_pos hσ hLf
  set θ := σ / sc.Lfun f with hθdef
  set Δ := s - a with hΔ
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; linarith
  set α := Real.exp ((a - f) / 4) with hαdef
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hAsd : sc.A s ^ dExp ≤ sc.A a ^ dExp := Real.rpow_le_rpow hAs.le hAsa hd0
  have hE1 : Real.exp (-(Δ / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hEp : 0 < Real.exp (-(Δ / 4)) := Real.exp_pos _
  have hord5 : ∀ m ∈ sc.orders, 5 ≤ m := fun m hm => by rcases hord m hm with h | h <;> omega
  have hδi : 0 ≤ (δ ^ 30)⁻¹ := by positivity
  -- `θ L(a) ≤ 8σ`
  have hLa : 0 ≤ sc.Lfun a := mul_nonneg hlam.le (Real.rpow_nonneg hAa.le _)
  have hθL : θ * sc.Lfun a ≤ 8 * σ := by
    have h := detect_rpow_two (sc.A a) (sc.A f) (2 + dExp) hAa hAaf (by positivity)
      (by linarith)
    rw [hθdef, Schedule.Lfun, Schedule.Lfun, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc σ * (sc.lamOp * sc.A a ^ (2 + dExp)) ≤ σ * (sc.lamOp * (8 * sc.A f ^ (2 + dExp))) := by
          gcongr
      _ = 8 * σ * (sc.lamOp * sc.A f ^ (2 + dExp)) := by ring
  have hθL0 : 0 ≤ θ * sc.Lfun a := mul_nonneg hθ.le hLa
  have hdma : ∀ m ∈ sc.orders, 0 ≤ sc.dw m a := fun m hm => by
    by_cases h : m = k
    · rw [h, hdk]; exact hδ.le
    · exact (hdm m hm h a).1.le
  -- the unweighted output through the global bound
  have hglob' : θ * wNorm 4 da.mass (S *ᵥ x') ≤ 8 * σ / sc.lamOp * Real.exp (-(Δ / 4)) := by
    have h1 := hglob S hS x'
    have h2 : sc.A a ^ 2 * wNorm (4 / 3) da.mass x' ≤
        sc.A a ^ 2 * (Real.exp (-(Δ / 4)) * sc.A a ^ dExp) :=
      mul_le_mul_of_nonneg_left (hW43.trans (mul_le_mul_of_nonneg_left hAsd
        (Real.exp_pos _).le)) (by positivity)
    have h3 : sc.A a ^ 2 * sc.A a ^ dExp ≤ 8 * sc.A f ^ (2 + dExp) := by
      have h := detect_rpow_two _ _ _ hAa hAaf (by positivity : (0 : ℝ) ≤ 2 + dExp)
        (by linarith)
      rwa [Real.rpow_add hAa, Real.rpow_two] at h
    rw [hθdef, Schedule.Lfun]
    calc σ / (sc.lamOp * sc.A f ^ (2 + dExp)) * wNorm 4 da.mass (S *ᵥ x')
        ≤ σ / (sc.lamOp * sc.A f ^ (2 + dExp)) *
          (Real.exp (-(Δ / 4)) * (sc.A a ^ 2 * sc.A a ^ dExp)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (h2.trans (le_of_eq (by ring)))) ?_
          positivity
      _ ≤ σ / (sc.lamOp * sc.A f ^ (2 + dExp)) *
          (Real.exp (-(Δ / 4)) * (8 * sc.A f ^ (2 + dExp))) := by
          gcongr
      _ = 8 * σ / sc.lamOp * Real.exp (-(Δ / 4)) := by
          field_simp
  have hT0 : 0 ≤ Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp + 216) := by positivity
  have hTfin : ∀ X, X ≤ Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp) ∨
      X ≤ Real.exp (-(Δ / 4)) * σ * (432 * (δ ^ 30)⁻¹) ∨
      X ≤ Real.exp (-(Δ / 4)) * σ * 216 → X ≤ 1 / 40 := by
    intro X hX
    have h8 : 0 ≤ Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp) := by positivity
    have h432 : 0 ≤ Real.exp (-(Δ / 4)) * σ * (432 * (δ ^ 30)⁻¹) := by positivity
    have h216 : 0 ≤ Real.exp (-(Δ / 4)) * σ * 216 := by positivity
    have e : Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp + 432 * (δ ^ 30)⁻¹ + 216) =
        Real.exp (-(Δ / 4)) * σ * (8 / sc.lamOp) +
          Real.exp (-(Δ / 4)) * σ * (432 * (δ ^ 30)⁻¹) + Real.exp (-(Δ / 4)) * σ * 216 := by
      ring
    rcases hX with h | h | h <;> linarith
  -- the subdivision of `B`
  obtain ⟨x₀, y₀, w, h, hw, hh, hx, hy, hBeq⟩ := hBR
  subst hBeq
  have hsh := Real.sqrt_pos.2 hhs
  have hah := Real.sqrt_pos.2 hha
  have hR : ∀ u ∈ (rectSet x₀ y₀ w h : Finset (Site l)),
      ∀ v ∈ (rectSet x₀ y₀ w h : Finset (Site l)),
      (torusDist u v : ℝ) ≤ C₀ / Real.sqrt ds.h := fun u hu v hv => by
    rw [le_div_iff₀ hsh]
    exact hBd u hu v hv
  obtain ⟨hwR, hhR⟩ := detect_rect_width x₀ y₀ w h hw hh hx hy _ hR
  set p : ℕ := ⌊C₀ / Real.sqrt da.h⌋₊ + 1 with hpdef
  have hp1 : 1 ≤ p := by omega
  obtain ⟨hsub, hrect, hdiamP, hdec⟩ := detect_pieces (l := l) x₀ y₀ w h p hw hh hx hy hp1
  have hP0 : 0 < C₀ / Real.sqrt da.h := div_pos hC₀ hah
  have hpgt : C₀ / Real.sqrt da.h < p := by
    rw [hpdef]
    push_cast
    exact Nat.lt_floor_add_one _
  have hPd : ∀ q ∈ detect_idx w h p, ∀ u ∈ detect_piece (l := l) x₀ y₀ w h p q,
      ∀ v ∈ detect_piece (l := l) x₀ y₀ w h p q, da.rho u v ≤ C₀ := by
    intro q _ u hu v hv
    have h0 := hdiamP q u hu v hv
    have h1 : (torusDist u v : ℝ) ≤ C₀ / Real.sqrt da.h := by
      have : torusDist u v ≤ ⌊C₀ / Real.sqrt da.h⌋₊ := by omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hP0.le)
    unfold RespData.rho
    calc (torusDist u v : ℝ) * Real.sqrt da.h ≤ C₀ / Real.sqrt da.h * Real.sqrt da.h :=
          mul_le_mul_of_nonneg_right h1 hah.le
      _ = C₀ := div_mul_cancel₀ _ hah.ne'
  -- the number of pieces
  have hE0 : 0 ≤ Real.exp (Δ / 2) := (Real.exp_pos _).le
  have hE1' : 1 ≤ Real.exp (Δ / 2) := Real.one_le_exp (by linarith)
  have hRE : C₀ / Real.sqrt ds.h ≤ Real.exp (Δ / 2) * (C₀ / Real.sqrt da.h) := by
    rw [hhrel]
    apply le_of_eq
    field_simp
  have hcw := detect_count_one w p (by omega) _ _ _ hwR hpgt hP0 hE0 hRE
  have hch := detect_count_one h p (by omega) _ _ _ hhR hpgt hP0 hE0 hRE
  have hcard : ((detect_idx w h p).card : ℝ) ≤ 9 * Real.exp Δ := by
    rw [detect_idx, Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
    have hee : Real.exp Δ = Real.exp (Δ / 2) * Real.exp (Δ / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hee]
    calc _ ≤ (2 * Real.exp (Δ / 2) + 1) * (2 * Real.exp (Δ / 2) + 1) :=
          mul_le_mul hcw hch (Nat.cast_nonneg _) (by positivity)
      _ ≤ 9 * (Real.exp (Δ / 2) * Real.exp (Δ / 2)) := by nlinarith
  have hcard0 : (0 : ℝ) ≤ (detect_idx w h p).card := Nat.cast_nonneg _
  -- `Λ_a(x′) ≤ 3`
  have hΛ : sc.Lam da.mass a x' ≤ 3 := by
    unfold Schedule.Lam
    have e : sc.A a ^ (-dExp) * sc.A a ^ dExp = 1 := by
      rw [← Real.rpow_add hAa]; simp
    have h0 : 0 ≤ sc.A a ^ (-dExp) := Real.rpow_nonneg hAa.le _
    have h1 : wNorm (4 / 3) da.mass x' ≤ sc.A a ^ dExp := by
      refine hW43.trans ?_
      have := mul_le_mul hE1 hAsd (Real.rpow_nonneg hAs.le dExp) zero_le_one
      rwa [one_mul] at this
    have h2 : sc.A a ^ (-dExp) * wNorm (4 / 3) da.mass x' ≤ 1 := by
      rw [← e]; exact mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hFar := detect_far sc da a C₀ δ α 3 k (by omega) hko hδ (hdk a) hdma hc' hAa hLTa
    (rectSet x₀ y₀ w h) (detect_idx w h p) (detect_piece x₀ y₀ w h p) (fun q _ => hsub q)
    (fun q _ hne => hrect q hne) hPd x' (hdec x' hsupp) S hS hα0.le hΛ hLa
  obtain ⟨f30, fm⟩ := hFar
  have haf : a - f ≤ -Δ := by rw [hΔ]; linarith
  refine ⟨hTfin _ (Or.inl (hglob'.trans (le_of_eq (by ring)))), ?_, fun m hm => ?_⟩
  · refine hTfin _ (Or.inr (Or.inl ?_))
    have hd := detect_exp_decay a f Δ hΔ0 haf 30 (by norm_num)
    calc θ * wNorm 4 da.mass _ ≤ θ * ((detect_idx w h p).card *
          ((δ ^ 30)⁻¹ * α ^ 30 * (2 * (sc.Lfun a * 3)))) :=
          mul_le_mul_of_nonneg_left f30 hθ.le
      _ = (θ * sc.Lfun a) * (detect_idx w h p).card * α ^ 30 * (6 * (δ ^ 30)⁻¹) := by ring
      _ ≤ (8 * σ) * (9 * Real.exp Δ) * α ^ 30 * (6 * (δ ^ 30)⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact detect_mul3 _ _ _ _ _ _ hθL0 hcard0 (by positivity) hθL hcard le_rfl
      _ = 432 * σ * (δ ^ 30)⁻¹ * (Real.exp Δ * α ^ 30) := by ring
      _ ≤ 432 * σ * (δ ^ 30)⁻¹ * Real.exp (-(Δ / 4)) := by gcongr
      _ = _ := by ring
  · refine hTfin _ (Or.inr (Or.inr ?_))
    have hd := detect_exp_decay a f Δ hΔ0 haf m (hord5 m hm)
    calc θ * wNorm 4 da.mass _ ≤ θ * ((detect_idx w h p).card * (α ^ m * (sc.Lfun a * 3))) :=
          mul_le_mul_of_nonneg_left (fm m hm) hθ.le
      _ = (θ * sc.Lfun a) * (detect_idx w h p).card * α ^ m * 3 := by ring
      _ ≤ (8 * σ) * (9 * Real.exp Δ) * α ^ m * 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          exact detect_mul3 _ _ _ _ _ _ hθL0 hcard0 (by positivity) hθL hcard le_rfl
      _ = 216 * σ * (Real.exp Δ * α ^ m) := by ring
      _ ≤ 216 * σ * Real.exp (-(Δ / 4)) := by gcongr
      _ = _ := by ring

end

/-! ### Good starts and hits -/

section

variable {l : ℕ} [NeZero l]

/-- `F_v(z) ≤ 8((1/40)⁴ + T)` when `‖vM‖_{4,c} ≤ 1/40` and `F_v(z − M) ≤ T`. -/
theorem detect_F_split (d : RespData l) (hc : ∀ x, 0 < d.mass x) (v : Site l → ℝ)
    (z M : Site l → ℂ) (T : ℝ) (hM : wNorm 4 d.mass (fun x => (v x : ℂ) * M x) ≤ 1 / 40)
    (hT : probeF d v (fun x => z x - M x) ≤ T) : probeF d v z ≤ 8 * ((1 / 40) ^ 4 + T) := by
  have h := detect_probeF_add d hc v M (fun x => z x - M x)
  simp only [add_sub_cancel] at h
  have hM' : probeF d v M ≤ (1 / 40) ^ 4 := by
    rw [detect_probeF_eq d hc]
    exact pow_le_pow_left₀ (detect_wNorm_nonneg 4 d.mass hc _) hM 4
  have : probeF d v z = probeF d v (fun x => M x + (z x - M x)) := by
    congr 1; funext x; ring
  rw [this]
  linarith

/-- The ratios of (7.3) are at most `1/8` when `‖z‖₂² > 1/100`,
`F₁(z), F_{W³⁰}(z) ≤ 8((1/40)⁴ + H/10⁷)` and `F_{(d_mW)^m}(z) ≤ 8((1/40)⁴ + 10^{−6})`. -/
theorem detect_ratios (sc : Schedule) (d : RespData l) (H s f : ℝ) (B : Finset (Site l))
    (z : Site l → ℂ) (hH : 1 ≤ H) (hz : 1 / 100 < sqSum z)
    (h1 : probeF d (fun _ => 1) z ≤ 8 * ((1 / 40) ^ 4 + H / 10 ^ 7))
    (h30 : probeF d (fun x => (Real.exp ((s - f) / 4) * rhoSet d B x) ^ 30) z ≤
      8 * ((1 / 40) ^ 4 + H / 10 ^ 7))
    (hm : ∀ m ∈ sc.orders, probeF d (fun x => (sc.dw m s * Real.exp ((s - f) / 4) *
      rhoSet d B x) ^ m) z ≤ 8 * ((1 / 40) ^ 4 + 1 / 10 ^ 6)) :
    RatiosLe sc d H s f B z (1 / 8) := by
  have hz2 : (1 / 100) ^ 2 ≤ sqSum z ^ 2 := pow_le_pow_left₀ (by norm_num) hz.le 2
  have hzp : 0 < sqSum z ^ 2 := by positivity
  refine ⟨?_, fun m hmo => ?_⟩
  · unfold ratioY0
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · unfold ratioYm
    rw [div_le_iff₀ hzp]
    have := hm m hmo
    nlinarith

/-- `σ⁴ = 512⁴H` for `σ = 512H^{1/4}`. -/
theorem detect_sigma4 (H : ℝ) (hH : 0 ≤ H) : (512 * H ^ (1 / 4 : ℝ)) ^ 4 = 512 ^ 4 * H := by
  rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / 4 : ℝ)), ← Real.rpow_mul hH]
  norm_num

/-- A hit (§7.2.4): if `‖vM‖_{4,c} ≥ 3σ/10`, `F_v(z − M) ≤ (σ/4)⁴`, `‖z‖₂² ≤ 100`,
`σ = 512H^{1/4}`, `H ≥ 1`, then `F_v(z) ≥ H‖z‖₂⁴` and `‖z‖₂² > 0`. -/
theorem detect_hit_core (d : RespData l) (hc : ∀ x, 0 < d.mass x) (H : ℝ) (hH : 1 ≤ H)
    (v : Site l → ℝ) (z M : Site l → ℂ)
    (hM : 3 * (512 * H ^ (1 / 4 : ℝ)) / 10 ≤ wNorm 4 d.mass (fun x => (v x : ℂ) * M x))
    (hT : probeF d v (fun x => z x - M x) ≤ ((512 * H ^ (1 / 4 : ℝ)) / 4) ^ 4)
    (hz : sqSum z ≤ 100) : H * sqSum z ^ 2 ≤ probeF d v z ∧ 0 < sqSum z := by
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  have hσ0 : 0 < σ := by positivity
  have hc4 : wNorm 4 d.mass (fun x => (v x : ℂ) * (z x - M x)) ≤ σ / 4 := by
    rw [detect_probeF_eq d hc] at hT
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hT
  have htri : wNorm 4 d.mass (fun x => (v x : ℂ) * M x) ≤
      1 * wNorm 4 d.mass (fun x => (v x : ℂ) * z x) +
        1 * wNorm 4 d.mass (fun x => (v x : ℂ) * (z x - M x)) := by
    refine detect_wNorm_comb d.mass hc _ _ _ 1 1 zero_le_one zero_le_one fun y => ?_
    rw [one_mul, one_mul, ← norm_neg ((v y : ℂ) * (z y - M y))]
    calc ‖(v y : ℂ) * M y‖ = ‖(v y : ℂ) * z y + -((v y : ℂ) * (z y - M y))‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have hz4 : σ / 20 ≤ wNorm 4 d.mass (fun x => (v x : ℂ) * z x) := by linarith
  have hF : (σ / 20) ^ 4 ≤ probeF d v z := by
    rw [detect_probeF_eq d hc]
    exact pow_le_pow_left₀ (by positivity) hz4 4
  have hσ4 : (σ / 20) ^ 4 = 512 ^ 4 / 20 ^ 4 * H := by
    rw [div_pow, hσ, detect_sigma4 H (by linarith)]
    ring
  rw [hσ4] at hF
  have hpos : 0 < sqSum z := by
    rcases (show 0 ≤ sqSum z from Finset.sum_nonneg fun x _ => by positivity).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∀ x, z x = 0 := by
        intro x
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).1 h.symm x
          (Finset.mem_univ _)
        simpa using this
      have : probeF d v z = 0 := by
        unfold probeF
        simp [h0]
      rw [this] at hF
      have : (0 : ℝ) < 512 ^ 4 / 20 ^ 4 * H := by positivity
      linarith
  refine ⟨?_, hpos⟩
  have : sqSum z ^ 2 ≤ 100 ^ 2 := pow_le_pow_left₀ hpos.le hz 2
  nlinarith

/-- Row bound: if `v_x⁴ ≤ c₀ρ_{jx}^{4n}` for all `x`, then
`∑_x c_x v_x⁴D_{jx}² ≤ c₀J_{2n}` (5.10). -/
theorem detect_W (d : RespData l) (hc : ∀ x, 0 < d.mass x) (v : Site l → ℝ) (j : Site l)
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (n : ℕ) (hv : ∀ x, v x ^ 4 ≤ c₀ * d.rho j x ^ (4 * n)) :
    ∑ x, d.mass x * v x ^ 4 * d.D j x ^ 2 ≤ c₀ * d.J (2 * n) := by
  have hJ : ∑ x, d.mass x * d.rho j x ^ (2 * (2 * n)) * d.D j x ^ 2 ≤ d.J (2 * n) :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * (2 * n)) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove j
  have e : 2 * (2 * n) = 4 * n := by ring
  rw [e] at hJ
  calc ∑ x, d.mass x * v x ^ 4 * d.D j x ^ 2
      ≤ ∑ x, c₀ * (d.mass x * d.rho j x ^ (4 * n) * d.D j x ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have := hc x
        have h2 : 0 ≤ d.D j x ^ 2 := sq_nonneg _
        calc d.mass x * v x ^ 4 * d.D j x ^ 2 ≤ d.mass x * (c₀ * d.rho j x ^ (4 * n)) *
              d.D j x ^ 2 := by
              gcongr
              exact hv x
          _ = _ := by ring
    _ = c₀ * ∑ x, d.mass x * d.rho j x ^ (4 * n) * d.D j x ^ 2 := by rw [Finset.mul_sum]
    _ ≤ c₀ * d.J (2 * n) := mul_le_mul_of_nonneg_left hJ hc₀

end

/-! ### The failure probabilities -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- Union bound with real rates. -/
theorem detect_union2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E F : Set Ω) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : P E ≤ ENNReal.ofReal a) (hF : P F ≤ ENNReal.ofReal b) :
    P (E ∪ F) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le E F).trans (add_le_add hE hF)

/-- `e^{1/2}/√101 ≤ 0.165`. -/
theorem detect_smallBall_num : Real.exp (1 / 2) / Real.sqrt 101 ≤ 0.165 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / 2) ≤ 1.65 := by
    have : Real.exp (1 / 2) ^ 2 ≤ 1.65 ^ 2 := by rw [h1]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
  have h4 : (10 : ℝ) ≤ Real.sqrt 101 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (1 / 2)]

/-- The good start in one orientation at the restart (§7.2.4): if the mean `M` of the output
`Z = ∑_l g_lK_{·j_l}` satisfies `‖vM‖_{4,c} ≤ 1/40` for the three weights of (7.3), then the
ratios of (7.3) exceed `1/8` with `ℙ₁`-probability at most `0.165 + 2·10^{−5} + 2·10^{−4}`. -/
theorem detect_orient_a (sc : Schedule) (hcard : sc.orders.card ≤ 2) (d : RespData l)
    (hc : ∀ x, 0 < d.mass x) (H a f : ℝ) (hH : 1 ≤ H) (B : Finset (Site l))
    (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (hμ : ∀ j, ‖μ j‖ ≤ 1) (N : ℕ) (hN : 6080 ≤ N) (K : Site l → Site l → ℂ)
    (hK : ∀ x j, ‖K x j‖ ^ 2 = d.mass x * d.D j x * 1 / N)
    (hward : ∀ j, ∑ x, d.mass x * d.D j x = 1)
    (hW1 : ∀ j, π j ≠ 0 → ∑ x, d.mass x * (fun _ => (1 : ℝ)) x ^ 4 * d.D j x ^ 2 ≤ H / 10 ^ 14)
    (hW30 : ∀ j, π j ≠ 0 → ∑ x, d.mass x *
      (fun x => (Real.exp ((a - f) / 4) * rhoSet d B x) ^ 30) x ^ 4 * d.D j x ^ 2 ≤ H / 10 ^ 14)
    (hWm : ∀ m ∈ sc.orders, ∀ j, π j ≠ 0 → ∑ x, d.mass x *
      (fun x => (sc.dw m a * Real.exp ((a - f) / 4) * rhoSet d B x) ^ m) x ^ 4 * d.D j x ^ 2 ≤
        1 / 10 ^ 12)
    (hM1 : wNorm 4 d.mass (fun x => (((fun _ => (1 : ℝ)) x : ℝ) : ℂ) *
      detect_mean π μ N K x) ≤ 1 / 40)
    (hM30 : wNorm 4 d.mass (fun x =>
      (((fun x => (Real.exp ((a - f) / 4) * rhoSet d B x) ^ 30) x : ℝ) : ℂ) *
        detect_mean π μ N K x) ≤ 1 / 40)
    (hMm : ∀ m ∈ sc.orders, wNorm 4 d.mass (fun x =>
      (((fun x => (sc.dw m a * Real.exp ((a - f) / 4) * rhoSet d B x) ^ m) x : ℝ) : ℂ) *
        detect_mean π μ N K x) ≤ 1 / 40) :
    probeLaw1 π μ N {w | ¬ RatiosLe sc d H a f B (fun x => detect_Z K w x) (1 / 8)} ≤
      ENNReal.ofReal (0.165 + 1 / 10 ^ 5 + 1 / 10 ^ 5 + 2 / 10 ^ 4) := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hr : ∀ j : Site l, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 := fun _ => ⟨zero_le_one, one_le_two⟩
  -- the four failure events
  set E0 := {w : Fin N → Site l × ℂ | ∑ x, ‖detect_Z K w x‖ ^ 2 ≤ 1 / 100} with hE0
  set E1 := {w : Fin N → Site l × ℂ | H / 10 ^ 7 < probeF d (fun _ => 1)
    (fun x => detect_Z K w x - detect_mean π μ N K x)} with hE1
  set E2 := {w : Fin N → Site l × ℂ | H / 10 ^ 7 <
    probeF d (fun x => (Real.exp ((a - f) / 4) * rhoSet d B x) ^ 30)
    (fun x => detect_Z K w x - detect_mean π μ N K x)} with hE2
  set E3 := ⋃ m ∈ sc.orders, {w : Fin N → Site l × ℂ | 1 / 10 ^ 6 <
    probeF d (fun x => (sc.dw m a * Real.exp ((a - f) / 4) * rhoSet d B x) ^ m)
    (fun x => detect_Z K w x - detect_mean π μ N K x)} with hE3
  have hsub : {w | ¬ RatiosLe sc d H a f B (fun x => detect_Z K w x) (1 / 8)} ⊆
      E0 ∪ E1 ∪ E2 ∪ E3 := by
    intro w hw
    by_contra hn
    simp only [Set.mem_union, not_or, hE0, hE1, hE2, hE3, Set.mem_setOf_eq, Set.mem_iUnion,
      not_lt, not_le, not_exists] at hn
    obtain ⟨⟨⟨n0, n1⟩, n2⟩, n3⟩ := hn
    refine hw (detect_ratios sc d H a f B _ hH n0 ?_ ?_ fun m hm => ?_)
    · exact detect_F_split d hc _ _ _ _ hM1 n1
    · exact detect_F_split d hc _ _ _ _ hM30 n2
    · exact detect_F_split d hc _ _ _ _ (hMm m hm) (n3 m hm)
  refine (measure_mono hsub).trans ?_
  -- the small ball
  have p0 : probeLaw1 π μ N E0 ≤ ENNReal.ofReal 0.165 := by
    have hκ : ∀ j, ∑ x, ‖K x j‖ ^ 2 = 1 / N := fun j => by
      simp_rw [hK, mul_one]
      rw [← Finset.sum_div, hward j]
    refine (detect_smallBall π μ hπ hs N K (1 / N) hκ (1 / 100) 50 (by norm_num)).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) detect_smallBall_num)
    congr 2
    · norm_num
    · field_simp
      norm_num
  have p1 : probeLaw1 π μ N E1 ≤ ENNReal.ofReal (1 / 10 ^ 5) := by
    refine (detect_tailF π μ hπ hs hμ N hN d hc K (fun _ => 1) hr hK _ _ hW1 _
      (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp
    norm_num
  have p2 : probeLaw1 π μ N E2 ≤ ENNReal.ofReal (1 / 10 ^ 5) := by
    refine (detect_tailF π μ hπ hs hμ N hN d hc K (fun _ => 1) hr hK _ _ hW30 _
      (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp
    norm_num
  have p3 : probeLaw1 π μ N E3 ≤ ENNReal.ofReal (2 / 10 ^ 4) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ m ∈ sc.orders, probeLaw1 π μ N {w : Fin N → Site l × ℂ | 1 / 10 ^ 6 <
          probeF d (fun x => (sc.dw m a * Real.exp ((a - f) / 4) * rhoSet d B x) ^ m)
            (fun x => detect_Z K w x - detect_mean π μ N K x)}
        ≤ ∑ _m ∈ sc.orders, ENNReal.ofReal (1 / 10 ^ 4) := by
          refine Finset.sum_le_sum fun m hm => ?_
          refine (detect_tailF π μ hπ hs hμ N hN d hc K (fun _ => 1) hr hK _ _ (hWm m hm) _
            (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          norm_num
      _ = ENNReal.ofReal (sc.orders.card * (1 / 10 ^ 4)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
            nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (2 / 10 ^ 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (sc.orders.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          nlinarith
  have := detect_union2 _ _ _ _ _ (by norm_num) (by norm_num) p0 p1
  have := detect_union2 _ _ _ _ _ (by norm_num) (by norm_num) this p2
  exact detect_union2 _ _ _ _ _ (by norm_num) (by norm_num) this p3

/-- The hit in the violated orientation at `s` (§7.2.4): if the mean `M` satisfies
`‖vM‖_{4,c} ≥ 3σ/10` and `‖M‖₂² ≤ 1`, then `F_v(Z) ≥ H‖Z‖₂⁴ > 0` fails with
`ℙ₁`-probability at most `4/49 + 10^{−5}`. -/
theorem detect_orient_s (d : RespData l) (hc : ∀ x, 0 < d.mass x) (H : ℝ) (hH : 1 ≤ H)
    (π : Site l → ℝ) (μ : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1)
    (hμ : ∀ j, ‖μ j‖ ≤ 1) (N : ℕ) (hN : 6080 ≤ N) (K : Site l → Site l → ℂ) (r : Site l → ℝ)
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 2) (hK : ∀ x j, ‖K x j‖ ^ 2 = d.mass x * d.D j x * r j / N)
    (hward : ∀ j, ∑ x, d.mass x * d.D j x = 1) (v : Site l → ℝ)
    (hW : ∀ j, π j ≠ 0 → ∑ x, d.mass x * v x ^ 4 * d.D j x ^ 2 ≤ H / 10 ^ 10)
    (hM : 3 * (512 * H ^ (1 / 4 : ℝ)) / 10 ≤
      wNorm 4 d.mass (fun x => (v x : ℂ) * detect_mean π μ N K x))
    (hMs : sqSum (fun x => detect_mean π μ N K x) ≤ 1) :
    probeLaw1 π μ N {w | ¬ (H * sqSum (fun x => detect_Z K w x) ^ 2 ≤
      probeF d v (fun x => detect_Z K w x) ∧ 0 < sqSum (fun x => detect_Z K w x))} ≤
      ENNReal.ofReal (4 / 49 + 1 / 10 ^ 5) := by
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set E0 := {w : Fin N → Site l × ℂ |
    49 < sqSum (fun x => detect_Z K w x - detect_mean π μ N K x)} with hE0
  set E1 := {w : Fin N → Site l × ℂ | ((512 * H ^ (1 / 4 : ℝ)) / 4) ^ 4 <
    probeF d v (fun x => detect_Z K w x - detect_mean π μ N K x)} with hE1
  have hsub : {w | ¬ (H * sqSum (fun x => detect_Z K w x) ^ 2 ≤
      probeF d v (fun x => detect_Z K w x) ∧ 0 < sqSum (fun x => detect_Z K w x))} ⊆ E0 ∪ E1 := by
    intro w hw
    by_contra hn
    simp only [Set.mem_union, not_or, hE0, hE1, Set.mem_setOf_eq, not_lt] at hn
    obtain ⟨n0, n1⟩ := hn
    refine hw (detect_hit_core d hc H hH v _ _ hM n1 ?_)
    have := detect_sqSum_add (fun x => detect_mean π μ N K x)
      (fun x => detect_Z K w x - detect_mean π μ N K x)
    simp only [add_sub_cancel] at this
    linarith
  refine (measure_mono hsub).trans ?_
  have p0 : probeLaw1 π μ N E0 ≤ ENNReal.ofReal (4 / 49) := by
    refine detect_tail2 π μ hπ hs hμ N hN0 K (fun j => ?_) 49 (by norm_num)
    simp_rw [hK]
    rw [← Finset.sum_div, ← Finset.sum_mul, hward j, one_mul]
    exact div_le_div_of_nonneg_right (hr j).2 hNr.le
  have p1 : probeLaw1 π μ N E1 ≤ ENNReal.ofReal (1 / 10 ^ 5) := by
    refine (detect_tailF π μ hπ hs hμ N hN d hc K r hr hK v _ hW _
      (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_pow, detect_sigma4 H (by linarith)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact detect_union2 _ _ _ _ _ (by norm_num) (by norm_num) p0 p1

end

/-! ### Assembling the detection bound -/

section

variable {l : ℕ} [NeZero l]

/-- `C₃ > 0`. -/
theorem detect_C3_pos : 0 < C3 := by
  unfold C3
  have : bStar = 80 / 61 := by norm_num [bStar, dExp]
  rw [this]
  positivity

/-- The entropy step of (7.24): if `ℙ₁(ℋᶜ) ≤ 1/2`, `KL(ℙ₁‖ℙ₀) ≤ C₃N` and
`N ≤ 16C_B²X + 1` with `X ≥ 1`, then `ℙ₀(ℋ) ≥ exp(−C₄X)`. -/
theorem detect_finish {Ω : Type*} [MeasurableSpace Ω] (P₁ P₀ : Measure Ω)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀] (E : Set Ω) (hE : MeasurableSet E)
    (N : ℕ) (CB X : ℝ) (hCB : 1 ≤ CB) (hX : 1 ≤ X) (hN : (N : ℝ) ≤ 16 * CB ^ 2 * X + 1)
    (hKL : InformationTheory.klDiv P₁ P₀ ≤ ENNReal.ofReal (C3 * N))
    (hP : P₁ Eᶜ ≤ ENNReal.ofReal (1 / 2)) :
    ENNReal.ofReal (Real.exp (-(C4 CB * X))) ≤ P₀ E := by
  have hC3 := detect_C3_pos
  have hKLt : InformationTheory.klDiv P₁ P₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hac : P₁ ≪ P₀ := (InformationTheory.klDiv_ne_top_iff.1 hKLt).1
  -- `ℙ₁(ℋ) ≥ 1/2`
  have h1 : (1 / 2 : ℝ) ≤ P₁.real E := by
    have hsum := measure_add_measure_compl (μ := P₁) hE
    rw [measure_univ] at hsum
    have hc : P₁.real Eᶜ ≤ 1 / 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hP
    have : P₁.real E + P₁.real Eᶜ = 1 := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
        (measure_ne_top _ _), hsum, ENNReal.toReal_one]
    linarith
  -- `ℙ₀(ℋ) > 0`
  have hq0 : 0 < P₀.real E := by
    rcases (measureReal_nonneg (μ := P₀) (s := E)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : P₀ E = 0 := by
        rw [measureReal_def] at h
        exact ((ENNReal.toReal_eq_zero_iff _).1 h.symm).resolve_right (measure_ne_top _ _)
      have := hac h0
      rw [measureReal_def, this] at h1
      norm_num at h1
  have hq1 : P₀.real E ≤ 1 := measureReal_le_one
  have hlog0 : 0 ≤ Real.log (1 / P₀.real E) :=
    Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
  have hent := entropy_twoSet P₁ P₀ hKLt E hE
  have hKLr : (InformationTheory.klDiv P₁ P₀).toReal ≤ C3 * N :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hKL
  have he : 2 / Real.exp 1 ≤ 1 := by
    have := Real.add_one_le_exp 1
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith
  have hlog : Real.log (1 / P₀.real E) ≤ C4 CB * X := by
    have h2 : 1 / 2 * Real.log (1 / P₀.real E) ≤ C3 * N + 1 := by
      have := mul_le_mul_of_nonneg_right h1 hlog0
      linarith
    have hCB2 : 1 ≤ CB ^ 2 := by nlinarith
    have hCX : 1 ≤ CB ^ 2 * X := by nlinarith
    unfold C4
    have : C3 * N ≤ C3 * (16 * CB ^ 2 * X + 1) := mul_le_mul_of_nonneg_left hN hC3.le
    nlinarith
  have hq : Real.exp (-(C4 CB * X)) ≤ P₀.real E := by
    rw [one_div, Real.log_inv] at hlog
    calc Real.exp (-(C4 CB * X)) ≤ Real.exp (Real.log (P₀.real E)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = P₀.real E := Real.exp_log hq0
  calc ENNReal.ofReal (Real.exp (-(C4 CB * X))) ≤ ENNReal.ofReal (P₀.real E) :=
        ENNReal.ofReal_le_ofReal hq
    _ = P₀ E := ofReal_measureReal (measure_ne_top _ _)

/-- Weights pass through the scalar factor of the mean. -/
theorem detect_mean_bound (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (v : Site l → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (Mn u : Site l → ℂ) (hMn : ∀ x, Mn x = (θ : ℂ) * u x) (X : ℝ)
    (hX : θ * wNorm 4 c (fun x => (v x : ℂ) * u x) ≤ X) :
    wNorm 4 c (fun x => (v x : ℂ) * Mn x) ≤ X := by
  have e : (fun x => (v x : ℂ) * Mn x) = fun x => (θ : ℂ) * ((v x : ℂ) * u x) := by
    funext x; rw [hMn x]; ring
  rw [e, detect_wNorm_smul 4 (by norm_num) c hc, Complex.norm_real, Real.norm_of_nonneg hθ]
  exact hX

/-- The weighted mean bound with weight `θ ≥ 0` in the form `‖θ v M‖ ≥ X`. -/
theorem detect_mean_lower (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (v : Site l → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (Mn u : Site l → ℂ) (hMn : ∀ x, Mn x = (θ : ℂ) * u x) :
    wNorm 4 c (fun x => (v x : ℂ) * Mn x) = θ * wNorm 4 c (fun x => (v x : ℂ) * u x) := by
  have e : (fun x => (v x : ℂ) * Mn x) = fun x => (θ : ℂ) * ((v x : ℂ) * u x) := by
    funext x; rw [hMn x]; ring
  rw [e, detect_wNorm_smul 4 (by norm_num) c hc, Complex.norm_real, Real.norm_of_nonneg hθ]

/-- The unit weight. -/
theorem detect_one_w (c : Site l → ℝ) (u : Site l → ℂ) :
    wNorm 4 c (fun x => (((fun _ => (1 : ℝ)) x : ℝ) : ℂ) * u x) = wNorm 4 c u := by
  congr 1
  funext x
  simp

/-- `((eρ_{xB})^n)⁴ ≤ e^{4n}ρ_{jx}^{4n}` for `j ∈ B`, `e ≥ 0`. -/
theorem detect_v4 (d : RespData l) (B : Finset (Site l)) (j : Site l) (hj : j ∈ B) (e : ℝ)
    (he : 0 ≤ e) (n : ℕ) (x : Site l) :
    ((e * rhoSet d B x) ^ n) ^ 4 ≤ e ^ (4 * n) * d.rho j x ^ (4 * n) := by
  have h0 := detect_rhoSet_nonneg d B x
  have h1 : rhoSet d B x ≤ d.rho j x := by
    rw [detect_rho_comm]; exact detect_rhoSet_le d B x j hj
  rw [← pow_mul, mul_pow, mul_comm n 4]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) (by positivity)

/-- `J_k ≥ 0`. -/
theorem detect_J_nonneg (d : RespData l) (hc : ∀ x, 0 < d.mass x) (k : ℕ) : 0 ≤ d.J k := by
  have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove 0
  refine le_trans ?_ h
  refine Finset.sum_nonneg fun b _ => ?_
  have := hc b
  have := detect_rho_nonneg d 0 b
  positivity

/-- `4e^{−99} ≤ 10^{−12}`. -/
theorem detect_exp99 : 4 * Real.exp (-99) ≤ 1 / 10 ^ 12 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1; linarith
  have h2 : (2 : ℝ) ^ 99 ≤ Real.exp 99 := by
    have : Real.exp 99 = Real.exp 1 ^ 99 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) h1 _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  nlinarith

/-- `α^m ≥ 3/5` for `α = e^{(s−f)/4}`, `s ≥ f − log 2/(2M)`, `0 < m ≤ M`. -/
theorem detect_alpha_m (s f : ℝ) (m Mx : ℕ) (hm : m ≤ Mx) (hM : 0 < Mx)
    (hs : f - Real.log 2 / (2 * (Mx : ℝ)) ≤ s) (hsf : s ≤ f) :
    3 / 5 ≤ Real.exp ((s - f) / 4) ^ m := by
  rw [← Real.exp_natCast_mul]
  have hM' : (0 : ℝ) < Mx := by exact_mod_cast hM
  have hm' : (m : ℝ) ≤ Mx := by exact_mod_cast hm
  have hl := Real.log_two_lt_d9
  have hl0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : -(Real.log 2 / 8) ≤ m * ((s - f) / 4) := by
    have h2 : -(Real.log 2 / (2 * Mx)) ≤ s - f := by linarith
    have h3 : (m : ℝ) * (s - f) ≥ Mx * (s - f) := by
      have : s - f ≤ 0 := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h4 : (Mx : ℝ) * (s - f) ≥ -(Real.log 2 / 2) := by
      have := mul_le_mul_of_nonneg_left h2 hM'.le
      rw [show (Mx : ℝ) * -(Real.log 2 / (2 * Mx)) = -(Real.log 2 / 2) by field_simp] at this
      linarith
    linarith
  have := Real.add_one_le_exp (m * ((s - f) / 4))
  linarith

end

/-! ### The good start at the restart -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- The good start in one orientation at the restart `a` (§7.2.4, (7.24)): for the tilted
law of the violation `x` at `s`, the ratios of (7.3) at `a` exceed `1/8` with
`ℙ₁`-probability at most `0.165 + 2·10^{−5} + 2·10^{−4}`. -/
theorem detect_side_a (sc : Schedule) (k : ℕ) (δ : ℝ) (hk : 600 ≤ k) (hko : k ∈ sc.orders)
    (hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k) (hcard : sc.orders.card ≤ 2) (hδ : 0 < δ)
    (hdk : ∀ t, sc.dw k t = δ)
    (hdm : ∀ m ∈ sc.orders, m ≠ k → ∀ t, 0 < sc.dw m t ∧ sc.dw m t ≤ 1)
    (hanti : Antitone sc.A) (hA1 : ∀ t, 1 ≤ sc.A t) (hlam : 0 < sc.lamOp)
    (da ds : RespData l) (B : Finset (Site l)) (Gi : Spatial.CellGrid l)
    (i a s f H KJ K60 : ℝ) (hH : 10 ^ 14 * (1 + KJ + 2 * K60) ≤ H)
    (C₀ κm κp Cin Cp D1 : ℝ) (hC₀ : 0 < C₀) (hκ : 0 < κm ∧ κm ≤ κp)
    (hCpl : ∀ (α : ℝ), 0 < α → α ≤ 1 → Gi.Comparable κm κp (1 / Real.sqrt da.h) →
      (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Gi.k₁ × Fin Gi.k₂ => ∃ b ∈ B, Gi.cell b = I).card : ℕ) :
        ℝ) ≤ Cp * α ^ (-4 : ℤ))
    (hfar : D1 - 1 ≤ s - a → Real.exp (-((s - a) / 4)) * (512 * H ^ (1 / 4 : ℝ)) *
      (8 / sc.lamOp + 432 * (δ ^ 30)⁻¹ + 216) ≤ 1 / 40)
    (hinitc : a = i → 320 * (512 * H ^ (1 / 4 : ℝ)) * Cp * Real.exp D1 *
      ((1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))) * max Cin 0 ≤
        sc.lamOp * sc.A i ^ 2)
    (hD1 : s - a ≤ D1) (hD1b : 100 ≤ D1) (hrest : a = i ∨ D1 - 1 ≤ s - a)
    (hLT : i < a → LocalTests sc da a C₀ 1)
    (hinit : a = i → (∀ m ∈ sc.orders, sc.dw m i ^ (4 * m) * da.J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
      Gi.Comparable κm κp (1 / Real.sqrt da.h) ∧ InitCells sc da i Gi Cin)
    (hia : i ≤ a) (has : a ≤ s) (hsf : s ≤ f) (hAaf : sc.A a ≤ 2 * sc.A f)
    (hma : 0 < da.m) (hβa : 0 < da.β) (hya : ∀ x, 0 < da.y x) (hys : ∀ x, 0 < ds.y x)
    (hhs : 0 < ds.h) (hGs : ∀ x j, da.G j x = da.G x j)
    (hward : ∀ j, ∑ x, da.mass x * da.D j x = 1)
    (hJ0 : da.J 0 ≤ KJ) (hJ60 : da.J 60 ≤ K60)
    (hceil : ∀ m ∈ sc.orders, sc.dw m a ^ (4 * m) * da.J (2 * m) ≤ 4)
    (hglob : ∀ S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 da.mass (S *ᵥ x) ≤ sc.A a ^ 2 * wNorm (4 / 3) da.mass x)
    (hsqrt : Real.sqrt (ds.h / da.h) = Real.exp (-((s - a) / 2)))
    (hhrel : Real.sqrt da.h = Real.exp ((s - a) / 2) * Real.sqrt ds.h)
    (hcc' : ∀ j, da.mass j = Real.exp (s - a) * (da.y j / ds.y j) ^ 2 * ds.mass j)
    (hr : ∀ j, 1 / 2 ≤ ds.y j / da.y j ∧ ds.y j / da.y j ≤ 2)
    (π : Site l → ℝ) (μ : Site l → ℂ) (N : ℕ) (x : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (hπB : ∀ j ∉ B, π j = 0) (hπx : ∀ j, π j = 0 → x j = 0)
    (hμ : ∀ j, ‖μ j‖ ≤ 1)
    (hμdef : ∀ j, μ j = if π j = 0 then 0 else
      ((Real.sqrt (da.m / N) * ((512 * H ^ (1 / 4 : ℝ)) / sc.Lfun f) *
        Real.sqrt (ds.h * ds.y j ^ 2) / (Real.sqrt (ds.y j / da.y j) * π j) : ℝ) : ℂ) * x j)
    (hN : 6080 ≤ N) (hsupp : ∀ j ∉ B, x j = 0)
    (hW43x : wNorm (4 / 3) ds.mass x ≤ sc.A s ^ dExp) (hWbx : wNorm bStar ds.mass x ≤ 1)
    (hBR : IsRect B) (hBd : ∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀)
    (M S : Matrix (Site l) (Site l) ℂ) (hMn : ∀ x j, ‖M x j‖ = ‖da.G x j‖)
    (hSe : ∀ x j, S x j = ((da.β * Real.sqrt (da.y x) * Real.sqrt (da.y j) : ℝ) : ℂ) * M x j)
    (hSm : S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ))) :
    probeLaw1 π μ N {w | ¬ RatiosLe sc da H a f B
      (fun x => detect_Z (detect_K da M N da.m da.y) w x) (1 / 8)} ≤
      ENNReal.ofReal (0.165 + 1 / 10 ^ 5 + 1 / 10 ^ 5 + 2 / 10 ^ 4) := by
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  have hJ60n := detect_J_nonneg da (fun x => mul_pos (div_pos hβa hma) (pow_pos (hya x) 2)) 60
  have hJ0n := detect_J_nonneg da (fun x => mul_pos (div_pos hβa hma) (pow_pos (hya x) 2)) 0
  have hK60 : 0 ≤ K60 := hJ60n.trans hJ60
  have hKJ : 0 ≤ KJ := hJ0n.trans hJ0
  have hH1 : 1 ≤ H := by nlinarith
  have hσ0 : 0 < σ := by positivity
  have hha : 0 < da.h := div_pos hβa hma
  have hca : ∀ x, 0 < da.mass x := fun x => mul_pos hha (pow_pos (hya x) 2)
  have hcs : ∀ x, 0 < ds.mass x := fun x => mul_pos hhs (pow_pos (hys x) 2)
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hLf : 0 < sc.Lfun f := mul_pos hlam (Real.rpow_pos_of_pos hAf _)
  have hθ : 0 < σ / sc.Lfun f := div_pos hσ0 hLf
  have hN0 : 0 < N := by omega
  -- the mean at the restart
  have hmean := detect_mean_eq π μ (σ / sc.Lfun f) da.m ds.h N ds.y da.y x da M S hπx hμdef
    hSe hma hN0 hθ hhs rfl hβa hys hya hya
  rw [hsqrt] at hmean
  set x' : Site l → ℂ := fun j =>
    ((Real.exp (-((s - a) / 2)) * Real.sqrt (ds.y j / da.y j) : ℝ) : ℂ) * x j with hx'
  have hm' : ∀ x0, detect_mean π μ N (detect_K da M N da.m da.y) x0 =
      ((σ / sc.Lfun f : ℝ) : ℂ) * (S *ᵥ x') x0 := fun x0 => congrFun hmean x0
  obtain ⟨hx43, hxb⟩ := detect_xprime (s - a) (by linarith) ds.mass da.mass ds.y da.y x hcs hys
    hya hcc' hr
  have hsupp' : ∀ j ∉ B, x' j = 0 := fun j hj => by simp [hx', hsupp j hj]
  have hW43' : wNorm (4 / 3) da.mass x' ≤ Real.exp (-((s - a) / 4)) * sc.A s ^ dExp := by
    rw [hx43]
    exact mul_le_mul_of_nonneg_left hW43x (Real.exp_pos _).le
  -- the restart bounds
  have hR : σ / sc.Lfun f * wNorm 4 da.mass (S *ᵥ x') ≤ 1 / 40 ∧
      σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((Real.exp ((a - f) / 4) * rhoSet da B y) ^ 30 : ℝ) : ℂ) * (S *ᵥ x') y) ≤ 1 / 40 ∧
      ∀ m ∈ sc.orders, σ / sc.Lfun f * wNorm 4 da.mass (fun y =>
        (((sc.dw m a * Real.exp ((a - f) / 4) * rhoSet da B y) ^ m : ℝ) : ℂ) * (S *ᵥ x') y) ≤
          1 / 40 := by
    by_cases hai : a = i
    · subst hai
      obtain ⟨_, hcomp, hIC⟩ := hinit rfl
      exact detect_restart_init sc k δ da ds B a s f σ x' hk hko hord hδ hdk hdm hanti hA1 hlam
        hσ0 has hsf hAaf hca hha hhrel hsupp' hW43' C₀ hBd Gi κm κp Cin Cp D1 hD1 hcomp hIC hκ
        hCpl (hinitc rfl) S hSm
    · have hia' : i < a := lt_of_le_of_ne hia (Ne.symm hai)
      exact detect_restart_far sc k δ da ds B a s f σ x' hk hko hord hδ hdk hdm hanti hA1 hlam
        hσ0 has hsf hAaf hca hha hhrel hsupp' hW43' C₀ hBd hhs (by linarith) hBR hC₀ hglob
        (hLT hia') (hfar (hrest.resolve_left hai)) S hSm
  obtain ⟨hR1, hR30, hRm⟩ := hR
  -- the kernel
  have hK : ∀ x j, ‖detect_K da M N da.m da.y x j‖ ^ 2 = da.mass x * da.D j x * 1 / N := by
    intro x j
    rw [detect_K_sq da M N da.m da.y hMn hGs hma hβa hya hya hN0 rfl x j, div_self (hya j).ne']
  -- the rows
  have hα0 : 0 ≤ Real.exp ((a - f) / 4) := (Real.exp_pos _).le
  have hα1 : Real.exp ((a - f) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hjB : ∀ j, π j ≠ 0 → j ∈ B := fun j hj => by
    by_contra h; exact hj (hπB j h)
  have hHK : KJ ≤ H / 10 ^ 14 ∧ K60 ≤ H / 10 ^ 14 := by
    constructor <;> rw [le_div_iff₀ (by norm_num)] <;> nlinarith
  refine detect_orient_a sc hcard da hca H a f hH1 B π μ hπ hs hμ N hN _ hK hward ?_ ?_ ?_ ?_ ?_
    ?_
  · intro j hj
    have := detect_W da hca (fun _ => 1) j 1 zero_le_one 0 (fun x => by simp)
    refine le_trans (le_trans this ?_) (hJ0.trans hHK.1)
    simp
  · intro j hj
    have := detect_W da hca _ j _ (by positivity) 30
      (fun x => detect_v4 da B j (hjB j hj) _ hα0 30 x)
    have h1 : Real.exp ((a - f) / 4) ^ (4 * 30) ≤ 1 := pow_le_one₀ hα0 hα1
    have h2 : Real.exp ((a - f) / 4) ^ (4 * 30) * da.J (2 * 30) ≤ da.J 60 := by
      have := mul_le_mul_of_nonneg_right h1 hJ60n
      simpa using this
    linarith [hHK.2]
  · intro m hm j hj
    have hd0 : 0 ≤ sc.dw m a := by
      by_cases h : m = k
      · rw [h, hdk]; exact hδ.le
      · exact (hdm m hm h a).1.le
    have := detect_W da hca _ j _ (by positivity) m
      (fun x => detect_v4 da B j (hjB j hj) _ (mul_nonneg hd0 hα0) m x)
    refine this.trans ?_
    rw [mul_pow, mul_comm (sc.dw m a ^ (4 * m)), mul_assoc]
    have hJm := detect_J_nonneg da hca (2 * m)
    have hpa : 0 ≤ Real.exp ((a - f) / 4) ^ (4 * m) := by positivity
    by_cases hai : a = i
    · subst hai
      have h1 := (hinit rfl).1 m hm
      have h2 : Real.exp ((a - f) / 4) ^ (4 * m) ≤ 1 := pow_le_one₀ hα0 hα1
      have : (10 : ℝ) ^ (-12 : ℤ) = 1 / 10 ^ 12 := by norm_num
      rw [this] at h1
      have h3 : 0 ≤ sc.dw m a ^ (4 * m) * da.J (2 * m) := by positivity
      nlinarith
    · have hΔ : 99 ≤ s - a := by
        have := hrest.resolve_left hai
        linarith
      have h1 := hceil m hm
      have hm1 : 1 ≤ m := by rcases hord m hm with h | h <;> omega
      have h2 : Real.exp ((a - f) / 4) ^ (4 * m) ≤ Real.exp (-99) := by
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        push_cast
        nlinarith
      have h3 : 0 ≤ sc.dw m a ^ (4 * m) * da.J (2 * m) := by positivity
      calc Real.exp ((a - f) / 4) ^ (4 * m) * (sc.dw m a ^ (4 * m) * da.J (2 * m))
          ≤ Real.exp (-99) * 4 := mul_le_mul h2 h1 h3 (Real.exp_pos _).le
        _ ≤ 1 / 10 ^ 12 := by linarith [detect_exp99]
  · refine detect_mean_bound da.mass hca _ _ hθ.le _ _ hm' _ ?_
    rw [detect_one_w]
    exact hR1
  · exact detect_mean_bound da.mass hca _ _ hθ.le _ _ hm' _ hR30
  · exact fun m hm => detect_mean_bound da.mass hca _ _ hθ.le _ _ hm' _ (hRm m hm)

end

/-! ### The hit at the violation -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- `‖θu‖₂² = θ²‖u‖₂²`. -/
theorem detect_sqSum_smul (θ : ℝ) (u : Site l → ℂ) :
    sqSum (fun x => (θ : ℂ) * u x) = θ ^ 2 * sqSum u := by
  unfold sqSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The tilted mean at the violation has `‖M‖₂² ≤ 1` (§7.2.4): `M = θSx`, `θ = σ/L(f)`,
`Λ_s(x) = 1`, the global bound at `s`, `A(s) ≤ 2A(f)` and `λA(f) ≥ 8σ`. -/
theorem detect_mean_l2 (sc : Schedule) (ds : RespData l) (hcs : ∀ x, 0 < ds.mass x)
    (s f σ : ℝ) (hσ : 0 < σ) (hlam : 0 < sc.lamOp) (hAs1 : 1 ≤ sc.A s) (hAf1 : 1 ≤ sc.A f)
    (hAsf : sc.A s ≤ 2 * sc.A f) (hAf : 8 * σ / sc.lamOp ≤ sc.A f)
    (hW : ds.C - ds.Cᴴ = (2 * Complex.I) • (ds.C * ds.Cᴴ)) (hNr : ds.C * ds.Cᴴ = ds.Cᴴ * ds.C)
    (hglob : ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 ds.mass (S *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) ds.mass x)
    (S : Matrix (Site l) (Site l) ℂ) (hS : S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (x : Site l → ℂ) (hx : wNorm (4 / 3) ds.mass x ≤ sc.A s ^ dExp) :
    sqSum (fun y => ((σ / sc.Lfun f : ℝ) : ℂ) * (S *ᵥ x) y) ≤ 1 := by
  have hd0 : (0 : ℝ) ≤ dExp := by norm_num [dExp]
  have hd1 : dExp ≤ 1 := by norm_num [dExp]
  have hAs : 0 < sc.A s := by linarith
  have hAf0 : 0 < sc.A f := by linarith
  have hl2 := detect_l2 ds.C hW hNr ds.mass hcs (sc.A s) hglob S hS x
  rw [detect_sqSum_smul]
  have hx0 := detect_wNorm_nonneg (4 / 3) ds.mass hcs x
  set F1 := sc.A f ^ (1 + dExp) with hF1
  have hF1p : 0 < F1 := Real.rpow_pos_of_pos hAf0 _
  have hB : sc.A s * sc.A s ^ dExp ≤ 8 * F1 := by
    have h := detect_rpow_two (sc.A s) (sc.A f) (1 + dExp) hAs hAsf (by positivity)
      (by linarith)
    rwa [Real.rpow_add hAs, Real.rpow_one] at h
  have hL : sc.Lfun f = sc.lamOp * (sc.A f * F1) := by
    rw [Schedule.Lfun, hF1, show (2 : ℝ) + dExp = 1 + (1 + dExp) by ring, Real.rpow_add hAf0,
      Real.rpow_one]
  have h1 : sqSum (S *ᵥ x) ≤ (8 * F1) ^ 2 := by
    refine hl2.trans ?_
    have : sc.A s ^ 2 * wNorm (4 / 3) ds.mass x ^ 2 ≤ (sc.A s * sc.A s ^ dExp) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx 2) (by positivity)
    refine this.trans (pow_le_pow_left₀ (by positivity) hB 2)
  have hlA : 8 * σ ≤ sc.lamOp * sc.A f := by
    rw [div_le_iff₀ hlam] at hAf; linarith
  rw [hL, div_pow]
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  calc σ ^ 2 * sqSum (S *ᵥ x) ≤ σ ^ 2 * (8 * F1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (8 * σ) ^ 2 * F1 ^ 2 := by ring
    _ ≤ (sc.lamOp * sc.A f) ^ 2 * F1 ^ 2 := by gcongr
    _ = (sc.lamOp * (sc.A f * F1)) ^ 2 := by ring

/-- The hit at `s` in one orientation (§7.2.4): if the output `Z` of the tilted law is one of
the two outputs of `d_s`, its mean is `θSx` and `x` violates the bound of (7.17) at `s` for
`S`, then the hit fails with `ℙ₁`-probability at most `4/49 + 10^{−5}`. -/
theorem detect_side_s_core (sc : Schedule) (k : ℕ) (hk : 600 ≤ k) (hko : k ∈ sc.orders)
    (hdm0 : ∀ m ∈ sc.orders, ∀ t, 0 ≤ sc.dw m t) (hanti : Antitone sc.A)
    (hA1 : ∀ t, 1 ≤ sc.A t) (hlam : 0 < sc.lamOp) (ds : RespData l) (B : Finset (Site l))
    (s f H KJ : ℝ) (hH : 10 ^ 14 * (1 + KJ) ≤ H) (hJ0 : ds.J 0 ≤ KJ)
    (hfs : f - Real.log 2 / (2 * ((sc.orders.sup id : ℕ) : ℝ)) ≤ s) (hsf : s ≤ f)
    (hcs : ∀ x, 0 < ds.mass x) (hward : ∀ j, ∑ x, ds.mass x * ds.D j x = 1)
    (hceil : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ds.J (2 * m) ≤ 4)
    (π : Site l → ℝ) (μ : Site l → ℂ) (N : ℕ) (x : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (hπB : ∀ j ∉ B, π j = 0) (hμ : ∀ j, ‖μ j‖ ≤ 1) (hN : 6080 ≤ N)
    (K : Site l → Site l → ℂ) (r : Site l → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 2)
    (hK : ∀ x j, ‖K x j‖ ^ 2 = ds.mass x * ds.D j x * r j / N)
    (S : Matrix (Site l) (Site l) ℂ)
    (hmean : ∀ x0, detect_mean π μ N K x0 =
      (((512 * H ^ (1 / 4 : ℝ)) / sc.Lfun f : ℝ) : ℂ) * (S *ᵥ x) x0)
    (hMs : sqSum (fun x0 => detect_mean π μ N K x0) ≤ 1)
    (ξ : (Fin N → Site l × ℂ) → Site l → ℂ)
    (hz : ∀ w, (fun x => detect_Z K w x) ∈ ({probeZ ds (ξ w), probeZhat ds (ξ w)} :
      Set (Site l → ℂ)))
    (hviol : sc.Lfun s / 2 ≤ wNorm 4 ds.mass (S *ᵥ x) ∨
      ∃ m ∈ sc.orders, sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
        ((sc.dw m s * rhoSet ds B y) ^ m : ℝ) * (S *ᵥ x) y)) :
    probeLaw1 π μ N {w | ¬ Hit sc ds H s f B (ξ w)} ≤ ENNReal.ofReal (4 / 49 + 1 / 10 ^ 5) := by
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  have hKJ : 0 ≤ KJ := (detect_J_nonneg ds hcs 0).trans hJ0
  have hH1 : 1 ≤ H := by nlinarith
  have hσ0 : 0 < σ := by positivity
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hAs : 0 < sc.A s := lt_of_lt_of_le one_pos (hA1 s)
  have hLf : 0 < sc.Lfun f := mul_pos hlam (Real.rpow_pos_of_pos hAf _)
  have hθ : 0 < σ / sc.Lfun f := div_pos hσ0 hLf
  -- `θL(s) ≥ σ`
  have hθL : σ ≤ σ / sc.Lfun f * sc.Lfun s := by
    have : sc.Lfun f ≤ sc.Lfun s := by
      unfold Schedule.Lfun
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hAf.le (hanti hsf)
        (by norm_num [dExp])) hlam.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hLf]
    exact mul_le_mul_of_nonneg_left this hσ0.le
  have hjB : ∀ j, π j ≠ 0 → j ∈ B := fun j hj => by
    by_contra h; exact hj (hπB j h)
  have hHK : KJ + 4 ≤ H / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hHit : ∀ w, (∀ v : Site l → ℝ, H * sqSum (fun x => detect_Z K w x) ^ 2 ≤
      probeF ds v (fun x => detect_Z K w x) → 0 < sqSum (fun x => detect_Z K w x) →
      (1 ≤ ratioY0 ds H (Real.exp ((s - f) / 4)) B (fun x => detect_Z K w x) ∨
        ∃ m ∈ sc.orders, 1 ≤ ratioYm ds (Real.exp ((s - f) / 4)) (sc.dw m s) m B
          (fun x => detect_Z K w x)) → Hit sc ds H s f B (ξ w)) := by
    intro w v _ _ hr1
    exact ⟨_, hz w, hr1⟩
  rcases hviol with hv | ⟨m, hm, hv⟩
  · -- the unweighted output
    refine (measure_mono ?_).trans (detect_orient_s ds hcs H hH1 π μ hπ hs hμ N hN K r hr hK
      hward (fun _ => 1) (fun j _ => ?_) ?_ hMs)
    · intro w hw
      simp only [Set.mem_setOf_eq] at hw ⊢
      rintro ⟨h1, h2⟩
      refine hw (hHit w _ h1 h2 (Or.inl ?_))
      unfold ratioY0
      rw [le_div_iff₀ (by positivity), one_mul]
      have : 0 ≤ probeF ds (fun x => (Real.exp ((s - f) / 4) * rhoSet ds B x) ^ 30)
          (fun x => detect_Z K w x) :=
        Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hcs x).le
      linarith
    · have := detect_W ds hcs (fun _ => 1) j 1 zero_le_one 0 (fun x => by simp)
      refine le_trans (le_trans this ?_) ((hJ0.trans (by linarith : KJ ≤ KJ + 4)).trans hHK)
      simp
    · rw [detect_mean_lower ds.mass hcs _ _ hθ.le _ _ hmean, detect_one_w]
      nlinarith
  · -- the weighted output
    set α := Real.exp ((s - f) / 4) with hα
    have hα0 : 0 ≤ α := (Real.exp_pos _).le
    have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hd := hdm0 m hm s
    have hMx : 0 < sc.orders.sup id := lt_of_lt_of_le (by omega : 0 < k)
      (Finset.le_sup (f := id) hko)
    have hαm := detect_alpha_m s f m _ (Finset.le_sup (f := id) hm) hMx hfs hsf
    refine (measure_mono ?_).trans (detect_orient_s ds hcs H hH1 π μ hπ hs hμ N hN K r hr hK
      hward (fun x => (sc.dw m s * α * rhoSet ds B x) ^ m) (fun j hj => ?_) ?_ hMs)
    · intro w hw
      simp only [Set.mem_setOf_eq] at hw ⊢
      rintro ⟨h1, h2⟩
      refine hw (hHit w _ h1 h2 (Or.inr ⟨m, hm, ?_⟩))
      unfold ratioYm
      rw [le_div_iff₀ (by positivity), one_mul]
      have : 0 ≤ sqSum (fun x => detect_Z K w x) ^ 2 := by positivity
      nlinarith
    · have := detect_W ds hcs _ j _ (by positivity) m
        (fun x => detect_v4 ds B j (hjB j hj) _ (mul_nonneg hd hα0) m x)
      refine this.trans ?_
      rw [mul_pow, mul_comm (sc.dw m s ^ (4 * m)), mul_assoc]
      have hJm := detect_J_nonneg ds hcs (2 * m)
      have h2 : α ^ (4 * m) ≤ 1 := pow_le_one₀ hα0 hα1
      have h3 : 0 ≤ sc.dw m s ^ (4 * m) * ds.J (2 * m) := by positivity
      have h4 := hceil m hm
      have : α ^ (4 * m) * (sc.dw m s ^ (4 * m) * ds.J (2 * m)) ≤ 4 := by
        nlinarith [pow_nonneg hα0 (4 * m)]
      linarith
    · rw [detect_mean_lower ds.mass hcs _ _ hθ.le _ _ hmean]
      have e : (fun y => (((sc.dw m s * α * rhoSet ds B y) ^ m : ℝ) : ℂ) * (S *ᵥ x) y) =
          fun y => ((α ^ m : ℝ) : ℂ) * ((((sc.dw m s * rhoSet ds B y) ^ m : ℝ) : ℂ) *
            (S *ᵥ x) y) := by
        funext y
        push_cast
        ring
      rw [e, detect_wNorm_smul 4 (by norm_num) ds.mass hcs, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hv' : sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
          (((sc.dw m s * rhoSet ds B y) ^ m : ℝ) : ℂ) * (S *ᵥ x) y) := hv
      have hw0 := detect_wNorm_nonneg 4 ds.mass hcs (fun y =>
          (((sc.dw m s * rhoSet ds B y) ^ m : ℝ) : ℂ) * (S *ᵥ x) y)
      have hLs : 0 ≤ sc.Lfun s := mul_nonneg hlam.le (Real.rpow_nonneg hAs.le _)
      have h1 : σ / sc.Lfun f * (sc.Lfun s / 2) ≤ σ / sc.Lfun f * wNorm 4 ds.mass (fun y =>
          (((sc.dw m s * rhoSet ds B y) ^ m : ℝ) : ℂ) * (S *ᵥ x) y) :=
        mul_le_mul_of_nonneg_left hv' hθ.le
      have h2 : 3 / 5 * (σ / sc.Lfun f * (sc.Lfun s / 2)) ≤ α ^ m * (σ / sc.Lfun f *
          wNorm 4 ds.mass (fun y => (((sc.dw m s * rhoSet ds B y) ^ m : ℝ) : ℂ) * (S *ᵥ x) y)) :=
        mul_le_mul hαm h1 (by positivity) (by positivity)
      nlinarith

end

/-! ### Measurability and the reference law -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- The ratios of (7.3) of a measurable output are measurable. -/
theorem detect_meas_ratios {Ω : Type*} [MeasurableSpace Ω] (sc : Schedule) (d : RespData l)
    (H s f : ℝ) (B : Finset (Site l)) (Z : Ω → Site l → ℂ)
    (hZ : ∀ x, Measurable fun w => Z w x) :
    Measurable (fun w => ratioY0 d H (Real.exp ((s - f) / 4)) B (Z w)) ∧
      ∀ m : ℕ, Measurable (fun w => ratioYm d (Real.exp ((s - f) / 4)) (sc.dw m s) m B (Z w)) := by
  unfold ratioY0 ratioYm probeF sqSum
  exact ⟨by fun_prop, fun m => by fun_prop⟩

/-- The event `ℋ` of (7.24) (good start at `a`, hit at `s`) is measurable. -/
theorem detect_meas_event (sc : Schedule) (da ds : RespData l) (H a s f m : ℝ)
    (B : Finset (Site l)) (y : Site l → ℝ) (N : ℕ) :
    MeasurableSet {w : Fin N → Site l × ℂ | GoodStart sc da H a f B (probeXi m y w) ∧
      Hit sc ds H s f B (probeXi m y w)} := by
  simp only [GoodStart, Hit, RatiosLe, detect_probeZ_eq, detect_probeZhat_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  obtain ⟨a1, a2⟩ := detect_meas_ratios sc da H a f B _ (detect_meas_Z (N := N)
    (detect_K da da.G N m y))
  obtain ⟨b1, b2⟩ := detect_meas_ratios sc da H a f B _ (detect_meas_Z (N := N)
    (detect_K da da.Gᴴ N m y))
  obtain ⟨c1, c2⟩ := detect_meas_ratios sc ds H s f B _ (detect_meas_Z (N := N)
    (detect_K ds ds.G N m y))
  obtain ⟨e1, e2⟩ := detect_meas_ratios sc ds H s f B _ (detect_meas_Z (N := N)
    (detect_K ds ds.Gᴴ N m y))
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.and (Measurable.and ?_ ?_)
    (Measurable.and ?_ ?_)) (Measurable.or (Measurable.or ?_ ?_) (Measurable.or ?_ ?_)))
  · exact measurableSet_setOfPred.1 (measurableSet_le a1 measurable_const)
  · exact Measurable.forall fun m => Measurable.forall fun _ =>
      measurableSet_setOfPred.1 (measurableSet_le (a2 m) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_le b1 measurable_const)
  · exact Measurable.forall fun m => Measurable.forall fun _ =>
      measurableSet_setOfPred.1 (measurableSet_le (b2 m) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const c1)
  · exact Measurable.exists fun m => Measurable.and measurable_const
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const (c2 m)))
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const e1)
  · exact Measurable.exists fun m => Measurable.and measurable_const
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const (e2 m)))

/-- The reference law `ℙ₀` of §7.2.2 is a probability measure for nonempty `B` and positive
masses. -/
theorem detect_law0_prob (c : Site l → ℝ) (hc : ∀ j, 0 < c j) (B : Finset (Site l))
    (hB : B.Nonempty) (N : ℕ) : IsProbabilityMeasure (probeLaw0 c B N) := by
  have hS : 0 < ∑ b ∈ B, c b := Finset.sum_pos (fun b _ => hc b) hB
  have h0 : ∀ j, 0 ≤ pi0 c B j := fun j => by
    unfold pi0; split_ifs
    · exact div_nonneg (hc j).le hS.le
    · exact le_rfl
  have h1 : ∑ j, pi0 c B j = 1 := by
    unfold pi0
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
      div_self hS.ne']
  have := detect_drawLaw_prob (pi0 c B) 0 h0 h1
  unfold probeLaw0
  infer_instance

end

/-! ### The two states of the window -/

section

variable {l : ℕ} [NeZero l]

/-- The states at `a ≤ s` with `β_s = β_ae^{−(s−a)}`, `𝔪_s = 𝔪_a`: `h_s = h_ae^{−(s−a)}`,
`(h_s/h_a)^{1/2} = e^{−(s−a)/2}`, `h_a^{1/2} = e^{(s−a)/2}h_s^{1/2}` and
`c_a = e^{s−a}(y_a/y_s)²c_s` (§7.2.4). -/
theorem detect_rel (da ds : RespData l) (a s : ℝ) (hβa : 0 < da.β) (hma : 0 < da.m)
    (hβs : ds.β = da.β * Real.exp (-(s - a))) (hms : ds.m = da.m) (hys : ∀ x, 0 < ds.y x) :
    ds.h = da.h * Real.exp (-(s - a)) ∧
      Real.sqrt (ds.h / da.h) = Real.exp (-((s - a) / 2)) ∧
      Real.sqrt da.h = Real.exp ((s - a) / 2) * Real.sqrt ds.h ∧
      ∀ j, da.mass j = Real.exp (s - a) * (da.y j / ds.y j) ^ 2 * ds.mass j := by
  have hha : 0 < da.h := div_pos hβa hma
  have hdsh : ds.h = da.h * Real.exp (-(s - a)) := by
    unfold RespData.h; rw [hβs, hms]; ring
  have he : Real.exp (-(s - a)) = Real.exp (-((s - a) / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hsq : Real.sqrt (ds.h / da.h) = Real.exp (-((s - a) / 2)) := by
    rw [hdsh, mul_div_cancel_left₀ _ hha.ne', he, Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨hdsh, hsq, ?_, fun j => ?_⟩
  · have h1 : Real.sqrt ds.h = Real.sqrt da.h * Real.exp (-((s - a) / 2)) := by
      rw [hdsh, Real.sqrt_mul hha.le, he, Real.sqrt_sq (Real.exp_pos _).le]
    rw [h1, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp
  · unfold RespData.mass
    rw [hdsh]
    have hy := hys j
    have e : Real.exp (s - a) * Real.exp (-(s - a)) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linear_combination (-(da.y j ^ 2)) * e

end

/-! ### The event has tilted probability at least one half -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

variable {l : ℕ} [NeZero l]

/-- The hit at `s` (§7.2.4): for the tilted law of the violation `x`, the hit at `s` fails
with `ℙ₁`-probability at most `4/49 + 10^{−5}`. -/
theorem detect_side_s (sc : Schedule) (k : ℕ) (hk : 600 ≤ k) (hko : k ∈ sc.orders)
    (hdm0 : ∀ m ∈ sc.orders, ∀ t, 0 ≤ sc.dw m t) (hanti : Antitone sc.A)
    (hA1 : ∀ t, 1 ≤ sc.A t) (hlam : 0 < sc.lamOp) (da ds : RespData l) (B : Finset (Site l))
    (s f H KJ : ℝ) (hH : 10 ^ 14 * (1 + KJ) ≤ H) (hJ0 : ds.J 0 ≤ KJ)
    (hfs : f - Real.log 2 / (2 * ((sc.orders.sup id : ℕ) : ℝ)) ≤ s) (hsf : s ≤ f)
    (hma : 0 < da.m) (hβs : 0 < ds.β) (hms : ds.m = da.m) (hya : ∀ x, 0 < da.y x)
    (hys : ∀ x, 0 < ds.y x) (hGs : ∀ x j, ds.G j x = ds.G x j)
    (hward : ∀ j, ∑ x, ds.mass x * ds.D j x = 1)
    (hceil : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ds.J (2 * m) ≤ 4)
    (hW : ds.C - ds.Cᴴ = (2 * Complex.I) • (ds.C * ds.Cᴴ)) (hNr : ds.C * ds.Cᴴ = ds.Cᴴ * ds.C)
    (hglob : ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 ds.mass (S *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) ds.mass x)
    (hAsf : sc.A s ≤ 2 * sc.A f) (hAf8 : 8 * (512 * H ^ (1 / 4 : ℝ)) / sc.lamOp ≤ sc.A f)
    (hr : ∀ j, 1 / 2 ≤ ds.y j / da.y j ∧ ds.y j / da.y j ≤ 2)
    (π : Site l → ℝ) (μ : Site l → ℂ) (N : ℕ) (x : Site l → ℂ) (hπ : ∀ j, 0 ≤ π j)
    (hs : ∑ j, π j = 1) (hπB : ∀ j ∉ B, π j = 0) (hπx : ∀ j, π j = 0 → x j = 0)
    (hμ : ∀ j, ‖μ j‖ ≤ 1)
    (hμdef : ∀ j, μ j = if π j = 0 then 0 else
      ((Real.sqrt (da.m / N) * ((512 * H ^ (1 / 4 : ℝ)) / sc.Lfun f) *
        Real.sqrt (ds.h * ds.y j ^ 2) / (Real.sqrt (ds.y j / da.y j) * π j) : ℝ) : ℂ) * x j)
    (hN : 6080 ≤ N) (hW43x : wNorm (4 / 3) ds.mass x ≤ sc.A s ^ dExp)
    (S : Matrix (Site l) (Site l) ℂ) (hSm : S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (hviol : sc.Lfun s / 2 ≤ wNorm 4 ds.mass (S *ᵥ x) ∨
      ∃ m ∈ sc.orders, sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
        ((sc.dw m s * rhoSet ds B y) ^ m : ℝ) * (S *ᵥ x) y)) :
    probeLaw1 π μ N {w | ¬ Hit sc ds H s f B (probeXi da.m da.y w)} ≤
      ENNReal.ofReal (4 / 49 + 1 / 10 ^ 5) := by
  have hms0 : 0 < ds.m := by rw [hms]; exact hma
  have hhs : 0 < ds.h := div_pos hβs hms0
  have hcs : ∀ x, 0 < ds.mass x := fun x => mul_pos hhs (pow_pos (hys x) 2)
  have hKJ0 : 0 ≤ KJ := (detect_J_nonneg ds hcs 0).trans hJ0
  have hH0 : 0 < H := by nlinarith
  have hσ0 : 0 < 512 * H ^ (1 / 4 : ℝ) := by
    have := Real.rpow_pos_of_pos hH0 (1 / 4); positivity
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hLf : 0 < sc.Lfun f := mul_pos hlam (Real.rpow_pos_of_pos hAf _)
  have hθ : 0 < 512 * H ^ (1 / 4 : ℝ) / sc.Lfun f := div_pos hσ0 hLf
  have hN0 : 0 < N := by omega
  have hr' : ∀ j, 0 ≤ ds.y j / da.y j ∧ ds.y j / da.y j ≤ 2 := fun j =>
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hr j).1, (hr j).2⟩
  have key : ∀ M : Matrix (Site l) (Site l) ℂ, (∀ x j, ‖M x j‖ = ‖ds.G x j‖) →
      (∀ x j, S x j = ((ds.β * Real.sqrt (ds.y x) * Real.sqrt (ds.y j) : ℝ) : ℂ) * M x j) →
      (∀ w : Fin N → Site l × ℂ, (fun x => detect_Z (detect_K ds M N da.m da.y) w x) ∈
        ({probeZ ds (probeXi da.m da.y w), probeZhat ds (probeXi da.m da.y w)} :
          Set (Site l → ℂ))) →
      probeLaw1 π μ N {w | ¬ Hit sc ds H s f B (probeXi da.m da.y w)} ≤
        ENNReal.ofReal (4 / 49 + 1 / 10 ^ 5) := by
    intro M hMn hSe hz
    have hmean0 := detect_mean_eq π μ (512 * H ^ (1 / 4 : ℝ) / sc.Lfun f) da.m ds.h N ds.y da.y
      x ds M S hπx hμdef hSe hma hN0 hθ hhs hms hβs hys hya hys
    have hx : (fun j => ((Real.sqrt (ds.h / ds.h) * Real.sqrt (ds.y j / ds.y j) : ℝ) : ℂ) *
        x j) = x := by
      funext j
      rw [div_self hhs.ne', div_self (hys j).ne']
      simp
    rw [hx] at hmean0
    have hMs : sqSum (fun x0 => detect_mean π μ N (detect_K ds M N da.m da.y) x0) ≤ 1 := by
      rw [hmean0]
      exact detect_mean_l2 sc ds hcs s f _ hσ0 hlam (hA1 s) (hA1 f) hAsf hAf8 hW hNr
        hglob S hSm x hW43x
    have hK := detect_K_sq ds M N da.m da.y hMn hGs hms0 hβs hys hya hN0 hms
    exact detect_side_s_core sc k hk hko hdm0 hanti hA1 hlam ds B s f H KJ hH hJ0 hfs hsf hcs
      hward hceil π μ N x hπ hs hπB hμ hN _ _ hr' hK S (fun x0 => congrFun hmean0 x0) hMs
      (fun w => probeXi da.m da.y w) hz hviol
  rcases (show S = ds.C ∨ S = ds.Cᴴ by simpa using hSm) with h | h
  · exact key ds.G (fun _ _ => rfl) (fun x j => by rw [h]; exact (detect_C_entry ds x j).1)
      (fun w => by rw [detect_probeZ_eq]; exact Set.mem_insert _ _)
  · exact key ds.Gᴴ (detect_GH_norm ds hGs) (fun x j => by rw [h]; exact (detect_C_entry ds x j).2)
      (fun w => by rw [detect_probeZhat_eq]; exact Set.mem_insert_of_mem _ rfl)

end

/-! ### The detection bound at fixed constants -/

section

attribute [local instance 2000] instMeasurableSpaceZMod_anderson2D
attribute [local instance] detect_cGauss_prob detect_singleton

/-- (7.24) at fixed constants `D₆₀ = 1`, `D₁`, `A_min⁰`, `A_i⁰` (§7.2.4 [sc-A9-7]). -/
theorem detect_state (q₀ KJ K60 CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1) (hKJ : 1 ≤ KJ)
    (hCB : 1 ≤ CB) (hC₀ : 5 < C₀) (hκ : 0 < κm ∧ κm ≤ κp) (Cp : ℝ)
    (hCpl : ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (B : Finset (Site l)) (α : ℝ), 0 < d.h → B.Nonempty → 0 < α → α ≤ 1 →
      G.Comparable κm κp (1 / Real.sqrt d.h) →
      (∀ a ∈ B, ∀ b ∈ B, d.rho a b ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin G.k₁ × Fin G.k₂ => ∃ b ∈ B, G.cell b = I).card : ℕ) : ℝ)
        ≤ Cp * α ^ (-4 : ℤ))
    (H : ℝ) (hH : 10 ^ 14 * (1 + KJ + 2 * K60) ≤ H) (k : ℕ) (δ lamOp : ℝ) (D1 : ℝ)
    (hD1b : 100 ≤ D1)
    (hfarc : ∀ t, D1 - 1 ≤ t → Real.exp (-(t / 4)) * (512 * H ^ (1 / 4 : ℝ)) *
      (8 / lamOp + 432 * (δ ^ 30)⁻¹ + 216) ≤ 1 / 40)
    (Amin₀ : ℝ) (hAmin₀ : 8 * (512 * H ^ (1 / 4 : ℝ)) / lamOp ≤ Amin₀) (Cin Ai₀ : ℝ)
    (hAi₀ : 320 * (512 * H ^ (1 / 4 : ℝ)) * Cp * Real.exp D1 *
      ((1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))) * max Cin 0 ≤
        lamOp * Ai₀) (hAi₀1 : 1 ≤ Ai₀)
    (sc : Schedule) (Amin : ℝ) (hV : sc.Valid δ Amin) (hsk : sc.k = k) (hsl : sc.lamOp = lamOp)
    (hAmin : Amin₀ ≤ Amin) (l : ℕ) [NeZero l] (Ha Hs : Matrix (Site l) (Site l) ℂ)
    (E i a s f : ℝ) (da ds : RespData l) (B : Finset (Site l)) (Gi : Spatial.CellGrid l)
    (hAi : Ai₀ ≤ sc.A i) (hHa : Ha.IsHermitian) (hHs : Hs.IsHermitian)
    (hHar : ∀ x z, (Ha x z).im = 0) (hHsr : ∀ x z, (Hs x z).im = 0) (hβa : 0 < da.β)
    (hβs : ds.β = da.β * Real.exp (-(s - a))) (hma : 0 < da.m) (hms : ds.m = da.m)
    (hLm : sc.Lfun f ^ 2 ≤ da.m)
    (hνa : IsPositiveRoot Ha E da.β da.ν) (hGa : da.G = (fieldPencil Ha E da.β da.ν)⁻¹)
    (hνs : IsPositiveRoot Hs E ds.β ds.ν) (hGs : ds.G = (fieldPencil Hs E ds.β ds.ν)⁻¹)
    (hgapa : AnalyticGap (analyticQ da.G da.β) q₀) (hgaps : AnalyticGap (analyticQ ds.G ds.β) q₀)
    (hJa0 : da.J 0 ≤ KJ) (hJs0 : ds.J 0 ≤ KJ) (hJa60 : da.J 60 ≤ K60)
    (hceila : ∀ m ∈ sc.orders, sc.dw m a ^ (4 * m) * da.J (2 * m) ≤ 4)
    (hceils : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ds.J (2 * m) ≤ 4)
    (hia : i ≤ a) (has : a ≤ s) (hD1 : s - a ≤ D1) (hrest : a = i ∨ D1 - 1 / k ≤ s - a)
    (hfs : f - Real.log 2 / (2 * ((sc.orders.sup id : ℕ) : ℝ)) ≤ s) (hsf : s ≤ f)
    (hAaf : sc.A a ≤ 2 * sc.A f) (hWC : WindowComp sc da ds a s) (hBR : IsRect B)
    (hBd : ∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀)
    (hcap : ∀ B' : Finset (Site l), IsRect B' → (∀ b ∈ B', ∀ b' ∈ B', ds.rho b b' ≤ C₀) →
      ∑ b ∈ B', ds.mass b ≤ CB)
    (hLT : i < a → LocalTests sc da a C₀ 1)
    (hgloba : ∀ S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 da.mass (S *ᵥ x) ≤ sc.A a ^ 2 * wNorm (4 / 3) da.mass x)
    (hglobs : ∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      ∀ x, wNorm 4 ds.mass (S *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) ds.mass x)
    (hinit : a = i → (∀ m ∈ sc.orders, sc.dw m i ^ (4 * m) * da.J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
      Gi.Comparable κm κp (1 / Real.sqrt da.h) ∧ InitCells sc da i Gi Cin)
    (hviol : ∃ x : Site l → ℂ, (∀ b ∉ B, x b = 0) ∧ sc.Lam ds.mass s x = 1 ∧
      ∃ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        sc.Lfun s / 2 ≤ wNorm 4 ds.mass (S *ᵥ x) ∨
        ∃ m ∈ sc.orders, sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
          ((sc.dw m s * rhoSet ds B y) ^ m : ℝ) * (S *ᵥ x) y)) :
    ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * da.m / sc.Lfun f ^ 2))) ≤
      probeLaw0 da.mass B ⌈16 * CB ^ 2 * da.m * (512 * H ^ (1 / 4 : ℝ) / sc.Lfun f) ^ 2⌉₊
        {w | GoodStart sc da H a f B (probeXi da.m da.y w) ∧
          Hit sc ds H s f B (probeXi da.m da.y w)} := by
  -- the schedule
  obtain ⟨hk', hordv, hδ, hdk, hdm, -, -, hanti, -, hAmin1, hAminA, hlam, -⟩ := hV
  rw [hsk] at hk' hordv hdk hdm
  have hko : k ∈ sc.orders := by rcases hordv with h | h <;> simp [h]
  have hord : ∀ m ∈ sc.orders, m = k ∨ m = 4 * k := by
    intro m hm; rcases hordv with h | h <;> simp [h] at hm <;> omega
  have hcard : sc.orders.card ≤ 2 := by
    rcases hordv with h | h <;> rw [h]
    · simp
    · exact Finset.card_le_two
  have hA1 : ∀ t, 1 ≤ sc.A t := fun t => hAmin1.trans (hAminA t)
  have hdm0 : ∀ m ∈ sc.orders, ∀ t, 0 ≤ sc.dw m t := fun m hm t => by
    by_cases h : m = k
    · rw [h, hdk]; exact hδ.le
    · exact (hdm m hm h t).1.le
  -- the two states
  have hya : ∀ x, 0 < da.y x := fun x => hνa.2.2 x
  have hys : ∀ x, 0 < ds.y x := fun x => hνs.2.2 x
  have hβs0 : 0 < ds.β := by rw [hβs]; exact mul_pos hβa (Real.exp_pos _)
  have hms0 : 0 < ds.m := by rw [hms]; exact hma
  obtain ⟨hsymA, -, -, -, -, hwardA, hmassA, -⟩ := resp_markov hHa hHar da hma hβa hνa hGa hq hgapa
  obtain ⟨hsymS, hWS, hNS, -, -, hwardS, hmassS, -⟩ :=
    resp_markov hHs hHsr ds hms0 hβs0 hνs hGs hq hgaps
  have hca : ∀ x, 0 < da.mass x := fun x => (hmassA x).1
  have hcs : ∀ x, 0 < ds.mass x := fun x => (hmassS x).1
  have hGsA := detect_G_symm da hβa hya hsymA
  have hGsS := detect_G_symm ds hβs0 hys hsymS
  obtain ⟨-, hsqrt, hhrel, hcc'⟩ := detect_rel da ds a s hβa hma hβs hms hys
  have hhs : 0 < ds.h := div_pos hβs0 hms0
  have hr := hWC.2
  have hAsf : sc.A s ≤ 2 * sc.A f := (hanti has).trans hAaf
  have hK60 : 0 ≤ K60 := (detect_J_nonneg da hca 60).trans hJa60
  -- the violation
  obtain ⟨x, hsupp, hΛ, S, hSm, hviol'⟩ := hviol
  have hΛ' : wNorm bStar ds.mass x + sc.A s ^ (-dExp) * wNorm (4 / 3) ds.mass x = 1 := hΛ
  have hb0 := detect_wNorm_nonneg bStar ds.mass hcs x
  have h430 := detect_wNorm_nonneg (4 / 3) ds.mass hcs x
  have hAs : 0 < sc.A s := lt_of_lt_of_le one_pos (hA1 s)
  have hAd0 : 0 < sc.A s ^ (-dExp) := Real.rpow_pos_of_pos hAs _
  have hWbx : wNorm bStar ds.mass x ≤ 1 := by
    have := mul_nonneg hAd0.le h430; linarith only [hΛ', this]
  have hW43x : wNorm (4 / 3) ds.mass x ≤ sc.A s ^ dExp := by
    have h1 : sc.A s ^ (-dExp) * wNorm (4 / 3) ds.mass x ≤ 1 := by linarith only [hΛ', hb0]
    have e : sc.A s ^ dExp * sc.A s ^ (-dExp) = 1 := by rw [← Real.rpow_add hAs]; simp
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hAs.le dExp)
    rw [← mul_assoc, e, one_mul, mul_one] at h2
    exact h2
  have hBne : B.Nonempty := by
    obtain ⟨x₀, y₀, w, h, hw, hh, hx, hy, rfl⟩ := hBR
    refine ⟨((x₀ : ZMod l), (y₀ : ZMod l)), ?_⟩
    simp only [rectSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)]
    omega
  have hcap' := hcap B hBR hBd
  -- the tilted law
  have hH0 : 0 < H := by
    have h1 : (0 : ℝ) < 1 + KJ + 2 * K60 := by linarith only [hKJ, hK60]
    have := mul_pos (by norm_num : (0 : ℝ) < 10 ^ 14) h1
    linarith only [this, hH]
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  have hσ1 : 512 ≤ σ := by
    have : 1 ≤ H ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hH, hKJ, hK60]) (by norm_num)
    rw [hσ]; linarith only [this]
  have hAf : 0 < sc.A f := lt_of_lt_of_le one_pos (hA1 f)
  have hLf : 0 < sc.Lfun f := mul_pos hlam (Real.rpow_pos_of_pos hAf _)
  set θ := σ / sc.Lfun f with hθ
  have hθ0 : 0 < θ := div_pos (by positivity) hLf
  have hX : σ ^ 2 ≤ da.m * θ ^ 2 := by
    rw [hθ, div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm da.m]
    exact mul_le_mul_of_nonneg_left hLm (sq_nonneg σ)
  set N : ℕ := ⌈16 * CB ^ 2 * da.m * θ ^ 2⌉₊ with hNdef
  set Z : ℝ := ∑ j, ds.mass j * (‖x j‖ / Real.sqrt (ds.mass j)) with hZ
  set π : Site l → ℝ := fun j =>
    ds.mass j * (‖x j‖ / Real.sqrt (ds.mass j)) / (2 * CB) + (1 - Z / (2 * CB)) *
      pi0 da.mass B j with hπdef
  set μ : Site l → ℂ := fun j => if π j = 0 then 0 else
    ((Real.sqrt (da.m / N) * θ * Real.sqrt (ds.mass j) / (Real.sqrt (ds.y j / da.y j) * π j) :
      ℝ) : ℂ) * x j with hμdef
  have hE : (∀ j, ‖μ j‖ ≤ 1) ∧
      InformationTheory.klDiv (probeLaw1 π μ N) (probeLaw0 da.mass B N) ≤
        ENNReal.ofReal (C3 * N) :=
    probe_entropy CB da.m θ (sc.A s) s a hCB hma hθ0 (hA1 s) has ds.mass da.mass ds.y da.y B x
      hcs hys hya hcc' hr hBne hcap' hsupp hΛ'
  obtain ⟨hμ, hKL⟩ := hE
  have hP : (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ (∀ j ∉ B, π j = 0) ∧ (∀ j, π j = 0 → x j = 0) :=
    detect_pi CB (sc.A s) ds.mass da.mass B x hCB (hA1 s) hcs hca hBne hcap' hsupp hΛ'
  obtain ⟨hπ, hs1, hπB, hπx⟩ := hP
  have hX1 : 1 ≤ da.m * θ ^ 2 := le_trans (by nlinarith only [hσ1]) hX
  have hNge : 16 * CB ^ 2 * da.m * θ ^ 2 ≤ N := Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 16 * CB ^ 2 * (da.m * θ ^ 2) + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 16 * CB ^ 2 * da.m * θ ^ 2)
    rw [← hNdef] at this
    have e : 16 * CB ^ 2 * da.m * θ ^ 2 = 16 * CB ^ 2 * (da.m * θ ^ 2) := by ring
    rw [e] at this
    exact this.le
  have hN : 6080 ≤ N := by
    have h1 : (6080 : ℝ) ≤ N := by
      have : 16 * σ ^ 2 ≤ 16 * CB ^ 2 * da.m * θ ^ 2 := by
        have hc2 : 1 ≤ CB ^ 2 := by nlinarith only [hCB]
        have hm0 : 0 ≤ da.m * θ ^ 2 := by positivity
        have e : 16 * CB ^ 2 * da.m * θ ^ 2 = 16 * (CB ^ 2 * (da.m * θ ^ 2)) := by ring
        rw [e]
        nlinarith only [hX, hc2, hm0]
      nlinarith only [hσ1, this, hNge]
    exact_mod_cast h1
  have hμdef' : ∀ j, μ j = if π j = 0 then 0 else
      ((Real.sqrt (da.m / N) * (σ / sc.Lfun f) *
        Real.sqrt (ds.h * ds.y j ^ 2) / (Real.sqrt (ds.y j / da.y j) * π j) : ℝ) : ℂ) * x j :=
    fun j => rfl
  -- the three failure events
  have hfar : D1 - 1 ≤ s - a → Real.exp (-((s - a) / 4)) * σ *
      (8 / sc.lamOp + 432 * (δ ^ 30)⁻¹ + 216) ≤ 1 / 40 := fun h => by
    rw [hsl]; exact hfarc _ h
  have hinitc : a = i → 320 * σ * Cp * Real.exp D1 *
      ((1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))) * max Cin 0 ≤
        sc.lamOp * sc.A i ^ 2 := fun _ => by
    rw [hsl]
    have h1 : Ai₀ ≤ sc.A i ^ 2 := by nlinarith only [hAi, hAi₀1]
    exact hAi₀.trans (mul_le_mul_of_nonneg_left h1 (hsl ▸ hlam).le)
  have hrest' : a = i ∨ D1 - 1 ≤ s - a := by
    rcases hrest with h | h
    · exact Or.inl h
    · right
      have : (1 : ℝ) / k ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]
        exact_mod_cast (by omega : 1 ≤ k)
      linarith only [h, this]
  have hCpl' := hCpl l da Gi B
  have hCpl'' : ∀ (α : ℝ), 0 < α → α ≤ 1 → Gi.Comparable κm κp (1 / Real.sqrt da.h) →
      (∀ u ∈ B, ∀ w ∈ B, da.rho u w ≤ C₀ * α ^ (-2 : ℤ)) →
      (((Finset.univ.filter fun I : Fin Gi.k₁ × Fin Gi.k₂ => ∃ b ∈ B, Gi.cell b = I).card :
        ℕ) : ℝ) ≤ Cp * α ^ (-4 : ℤ) :=
    fun α h0 h1 hc hr => hCpl' α (div_pos hβa hma) hBne h0 h1 hc hr
  have hEa := detect_side_a sc k δ (by omega) hko hord hcard hδ hdk hdm hanti hA1 hlam da ds B Gi
    i a s f H KJ K60 hH C₀ κm κp Cin Cp D1 (by linarith only [hC₀]) hκ hCpl'' hfar hinitc hD1 hD1b
    hrest'
    hLT hinit hia has hsf hAaf hma hβa hya hys hhs hGsA hwardA hJa0 hJa60 hceila hgloba hsqrt
    hhrel hcc' hr π μ N x hπ hs1 hπB hπx hμ hμdef' hN hsupp hW43x hWbx hBR hBd da.G da.C
    (fun _ _ => rfl) (fun x j => (detect_C_entry da x j).1) (Set.mem_insert _ _)
  have hEa' := detect_side_a sc k δ (by omega) hko hord hcard hδ hdk hdm hanti hA1 hlam da ds B
    Gi i a s f H KJ K60 hH C₀ κm κp Cin Cp D1 (by linarith only [hC₀]) hκ hCpl'' hfar hinitc
    hD1 hD1b hrest' hLT hinit hia has hsf hAaf hma hβa hya hys hhs hGsA hwardA hJa0 hJa60
    hceila hgloba hsqrt
    hhrel hcc' hr π μ N x hπ hs1 hπB hπx hμ hμdef' hN hsupp hW43x hWbx hBR hBd da.Gᴴ da.Cᴴ
    (detect_GH_norm da hGsA) (fun x j => (detect_C_entry da x j).2)
    (Set.mem_insert_of_mem _ rfl)
  have hEs := detect_side_s sc k (by omega) hko hdm0 hanti hA1 hlam da ds B s f H KJ
    (by linarith only [hH, hK60]) hJs0 hfs hsf hma hβs0 hms hya hys hGsS hwardS hceils hWS hNS
    hglobs hAsf
    (by rw [hsl]; exact hAmin₀.trans (hAmin.trans (hAminA f))) hr π μ N x hπ hs1 hπB hπx hμ
    hμdef' hN hW43x S hSm hviol'
  -- `ℙ₁(ℋᶜ) ≤ 1/2`
  have hsub : {w : Fin N → Site l × ℂ | GoodStart sc da H a f B (probeXi da.m da.y w) ∧
      Hit sc ds H s f B (probeXi da.m da.y w)}ᶜ ⊆
      ({w | ¬ RatiosLe sc da H a f B
        (fun x => detect_Z (detect_K da da.G N da.m da.y) w x) (1 / 8)} ∪
      {w | ¬ RatiosLe sc da H a f B
        (fun x => detect_Z (detect_K da da.Gᴴ N da.m da.y) w x) (1 / 8)}) ∪
      {w | ¬ Hit sc ds H s f B (probeXi da.m da.y w)} := by
    intro w hw
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hw
    rw [Set.mem_union, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra hn
    rw [not_or, not_or, not_not, not_not, not_not] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    refine hw ⟨⟨?_, ?_⟩, h3⟩
    · rw [detect_probeZ_eq]; exact h1
    · rw [detect_probeZhat_eq]; exact h2
  have hhalf : probeLaw1 π μ N {w : Fin N → Site l × ℂ |
      GoodStart sc da H a f B (probeXi da.m da.y w) ∧
        Hit sc ds H s f B (probeXi da.m da.y w)}ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_mono hsub).trans ?_
    refine ((detect_union2 _ _ _ _ _ (by norm_num) (by norm_num)
      (detect_union2 _ _ _ _ _ (by norm_num) (by norm_num) hEa hEa') hEs)).trans ?_
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  -- the entropy step
  have hP1 : IsProbabilityMeasure (probeLaw1 π μ N) := by
    have := detect_drawLaw_prob π μ hπ hs1
    unfold probeLaw1; infer_instance
  have hP0 := detect_law0_prob da.mass hca B hBne N
  have hfin := detect_finish (probeLaw1 π μ N) (probeLaw0 da.mass B N) _
    (detect_meas_event sc da ds H a s f da.m B da.y N) N CB (da.m * θ ^ 2) hCB hX1 hNle hKL hhalf
  have e : C4 CB * σ ^ 2 * da.m / sc.Lfun f ^ 2 = C4 CB * (da.m * θ ^ 2) := by
    rw [hθ, div_pow]; ring
  rw [e]
  exact hfin

end

/-! ### The restart constant -/

section

/-- The restart constant: `e^{−t/4}c ≤ 1/40` for `t ≥ 99 + 4 log(1 + 40|c|)`. -/
theorem detect_D1 (c t : ℝ) (ht : 100 + 4 * Real.log (1 + 40 * |c|) - 1 ≤ t) :
    Real.exp (-(t / 4)) * c ≤ 1 / 40 := by
  have hc := abs_nonneg c
  have h1 : 0 < 1 + 40 * |c| := by linarith
  have h2 : Real.exp (-(t / 4)) ≤ (1 + 40 * |c|)⁻¹ := by
    rw [← Real.exp_log h1, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-(t / 4)) * c ≤ Real.exp (-(t / 4)) * |c| :=
        mul_le_mul_of_nonneg_left (le_abs_self c) (Real.exp_pos _).le
    _ ≤ (1 + 40 * |c|)⁻¹ * |c| := mul_le_mul_of_nonneg_right h2 hc
    _ ≤ 1 / 40 := by
        rw [inv_mul_eq_div, div_le_div_iff₀ h1 (by norm_num)]
        linarith

end

/-- (7.24), pointwise on a violating trajectory: states `d_a` at a restart `a`
(`a = i`, or `s − a ≥ D₁ − 1/k`; always `s − a ≤ D₁`) and `d_s` at
`s ∈ [f − log 2/(2 max 𝓜), f]`, the local tests at `a > i`, the row ceilings of (7.1)
[eq-A8-8-255] and the global bounds at `a` and `s`, the window comparisons (7.18)
[eq-A9-9-311] with `A(a) ≤ 2A(f)`, the mass cap `C_B` at `s`, `L(f)² ≤ 𝔪`, the initial margins
at `a = i`, and a violation at `s`: the probe law `ℙ₀` at `a` gives the event `ℋ` (good start at
`a`, hit at `s`) probability at least `exp(−C₄σ²𝔪/L(f)²)`, `σ = 512H^{1/4}` (§7.2.4
[sc-A9-7]). -/
theorem probe_detect (q₀ KJ K60 KV CB C₀ κm κp : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1) (hKJ : 1 ≤ KJ)
    (hCB : 1 ≤ CB) (hC₀ : 5 < C₀) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ D60 : ℝ, 0 < D60 ∧ ∀ H : ℝ, 10 ^ 14 * (1 + KJ + (1 + D60 ^ 2) * K60) ≤ H →
    ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ D1 : ℝ, 2 < D1 ∧ ∃ Amin₀ : ℝ, ∀ Cin : ℝ, ∃ Ai₀ : ℝ,
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → sc.lamOp = lamOp →
      Amin₀ ≤ Amin → ∀ (l : ℕ) [NeZero l] (Ha Hs : Matrix (Site l) (Site l) ℂ) (E i a s f : ℝ)
      (da ds : RespData l) (B : Finset (Site l)) (Gi : Spatial.CellGrid l), Ai₀ ≤ sc.A i →
      Ha.IsHermitian → Hs.IsHermitian → (∀ x z, (Ha x z).im = 0) → (∀ x z, (Hs x z).im = 0) →
      0 < da.β → ds.β = da.β * Real.exp (-(s - a)) → 0 < da.m → ds.m = da.m →
      sc.Lfun f ^ 2 ≤ da.m →
      IsPositiveRoot Ha E da.β da.ν → da.G = (fieldPencil Ha E da.β da.ν)⁻¹ →
      IsPositiveRoot Hs E ds.β ds.ν → ds.G = (fieldPencil Hs E ds.β ds.ν)⁻¹ →
      AnalyticGap (analyticQ da.G da.β) q₀ → AnalyticGap (analyticQ ds.G ds.β) q₀ →
      da.J 0 ≤ KJ → ds.J 0 ≤ KJ → da.J 60 ≤ K60 → ds.J 60 ≤ K60 →
      (∀ m ∈ sc.orders, sc.dw m a ^ (4 * m) * da.J (2 * m) ≤ 4) →
      (∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ds.J (2 * m) ≤ 4) →
      i ≤ a → a ≤ s → s - a ≤ D1 → (a = i ∨ D1 - 1 / k ≤ s - a) →
      f - Real.log 2 / (2 * ((sc.orders.sup id : ℕ) : ℝ)) ≤ s → s ≤ f →
      sc.A a ≤ 2 * sc.A f → WindowComp sc da ds a s → IsRect B →
      (∀ b ∈ B, ∀ b' ∈ B, ds.rho b b' ≤ C₀) →
      (∀ B' : Finset (Site l), IsRect B' → (∀ b ∈ B', ∀ b' ∈ B', ds.rho b b' ≤ C₀) →
        ∑ b ∈ B', ds.mass b ≤ CB) →
      (i < a → LocalTests sc da a C₀ 1) →
      (∀ S ∈ ({da.C, da.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        ∀ x, wNorm 4 da.mass (S *ᵥ x) ≤ sc.A a ^ 2 * wNorm (4 / 3) da.mass x) →
      (∀ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
        ∀ x, wNorm 4 ds.mass (S *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) ds.mass x) →
      (a = i → (∀ m ∈ sc.orders, sc.dw m i ^ (4 * m) * da.J (2 * m) ≤ 10 ^ (-12 : ℤ)) ∧
        Gi.Comparable κm κp (1 / Real.sqrt da.h) ∧ InitCells sc da i Gi Cin) →
      (∃ x : Site l → ℂ, (∀ b ∉ B, x b = 0) ∧ sc.Lam ds.mass s x = 1 ∧
        ∃ S ∈ ({ds.C, ds.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
          sc.Lfun s / 2 ≤ wNorm 4 ds.mass (S *ᵥ x) ∨
          ∃ m ∈ sc.orders, sc.Lfun s / 2 ≤ wNorm 4 ds.mass (fun y =>
            ((sc.dw m s * rhoSet ds B y) ^ m : ℝ) * (S *ᵥ x) y)) →
      ENNReal.ofReal (Real.exp (-(C4 CB * (512 * H ^ (1 / 4 : ℝ)) ^ 2 * da.m / sc.Lfun f ^ 2))) ≤
        probeLaw0 da.mass B ⌈16 * CB ^ 2 * da.m * (512 * H ^ (1 / 4 : ℝ) / sc.Lfun f) ^ 2⌉₊
          {w | GoodStart sc da H a f B (probeXi da.m da.y w) ∧
            Hit sc ds H s f B (probeXi da.m da.y w)} :=
by
  obtain ⟨Cp, -, hCpl⟩ := detect_cell_count κm κp C₀ hκ
  refine ⟨1, one_pos, fun H hH k δ lamOp hk hδ hlam _ => ?_⟩
  have hH' : 10 ^ 14 * (1 + KJ + 2 * K60) ≤ H := by norm_num at hH ⊢; linarith only [hH]
  set σ := 512 * H ^ (1 / 4 : ℝ) with hσ
  set X0 : ℝ := 8 / lamOp + 432 * (δ ^ 30)⁻¹ + 216 with hX0
  set D1 : ℝ := 100 + 4 * Real.log (1 + 40 * |σ * X0|) with hD1
  have hlog : 0 ≤ Real.log (1 + 40 * |σ * X0|) :=
    Real.log_nonneg (by have := abs_nonneg (σ * X0); linarith)
  refine ⟨D1, by linarith only [hlog], 8 * σ / lamOp, fun Cin => ?_⟩
  set K : ℝ := (1 + (δ ^ 30)⁻¹) * (1 + 2 ^ (4 * k) * (1 + (δ * κp) ^ k + κp ^ (4 * k)))
  refine ⟨max 1 (320 * σ * Cp * Real.exp D1 * K * max Cin 0 / lamOp), ?_⟩
  intro sc Amin hV hsk hsl hAmin l _ Ha Hs E i a s f da ds B Gi hAi hHa hHs hHar hHsr hβa hβs
    hma hms hLm hνa hGa hνs hGs hgapa hgaps hJa0 hJs0 hJa60 _ hceila hceils hia has hD1s hrest
    hfs hsf hAaf hWC hBR hBd hcap hLT hgloba hglobs hinit hviol
  have hfarc : ∀ t, D1 - 1 ≤ t → Real.exp (-(t / 4)) * σ * X0 ≤ 1 / 40 := fun t ht => by
    rw [mul_assoc]
    exact detect_D1 (σ * X0) t ht
  have hAi₀ : 320 * σ * Cp * Real.exp D1 * K * max Cin 0 ≤
      lamOp * max 1 (320 * σ * Cp * Real.exp D1 * K * max Cin 0 / lamOp) := by
    have := mul_le_mul_of_nonneg_left (le_max_right 1
      (320 * σ * Cp * Real.exp D1 * K * max Cin 0 / lamOp)) hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at this
  exact detect_state q₀ KJ K60 CB C₀ κm κp hq hKJ hCB hC₀ hκ Cp hCpl H hH' k δ lamOp D1
    (by linarith only [hlog]) hfarc (8 * σ / lamOp) le_rfl Cin _ hAi₀ (le_max_left _ _) sc Amin hV
    hsk hsl hAmin l Ha Hs E i a s f da ds B Gi hAi hHa hHs hHar hHsr hβa hβs hma hms hLm hνa hGa
    hνs hGs hgapa hgaps hJa0 hJs0 hJa60 hceila hceils hia has hD1s hrest hfs hsf hAaf hWC hBR hBd
    hcap hLT hgloba hglobs hinit hviol

end Anderson2D.Probe
