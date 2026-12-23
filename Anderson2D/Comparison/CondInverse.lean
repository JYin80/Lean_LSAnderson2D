module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Instances.Matrix

/-!
# The conditional tail of an inverse on eight sites, §46.1.2

For a matrix with dissipative imaginary part plus an independent Gaussian multiple of the
identity, the tail of the Hilbert–Schmidt norm of the inverse and its moment of order `2/3`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Comparison

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `⟨v, (A + z) v⟩ = ⟨v, A v⟩ + z |v|²`. -/
private lemma dotProduct_add_smul_one (A : Matrix n n ℂ) (z : ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((A + z • (1 : Matrix n n ℂ)) *ᵥ v) =
      star v ⬝ᵥ (A *ᵥ v) + z * ((∑ k, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', ofReal_sum,
    ofReal_pow]

/-- Shifting by `z` changes the dissipativity constant by `-Im z`. -/
private lemma diss_shift {A : Matrix n n ℂ} {c : ℝ}
    (h : ∀ v : n → ℂ, c * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) (z : ℂ) (v : n → ℂ) :
    (c - z.im) * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ ((A + z • (1 : Matrix n n ℂ)) *ᵥ v)).im := by
  rw [dotProduct_add_smul_one, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]
  have := h v
  linarith

/-- A strictly dissipative matrix is invertible. -/
private lemma det_ne_zero_of_diss {P : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v : n → ℂ, c * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (P *ᵥ v)).im) : P.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hPv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := h v
  rw [hPv, dotProduct_zero, Complex.zero_im, neg_zero] at h1
  have hs0 : 0 ≤ ∑ k, ‖v k‖ ^ 2 := by positivity
  have hs : ∑ k, ‖v k‖ ^ 2 = 0 := by nlinarith
  apply hv
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hs k
    (Finset.mem_univ _)
  simpa using this

/-- The imaginary part identity: `c ‖P⁻¹‖²_HS ≤ Im tr P⁻¹` for a `c`-dissipative `P`. -/
private lemma im_trace_inv {P : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v : n → ℂ, c * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (P *ᵥ v)).im) :
    c * ∑ j, ∑ k, ‖P⁻¹ j k‖ ^ 2 ≤ (trace P⁻¹).im := by
  have hdet : IsUnit P.det := (det_ne_zero_of_diss hc h).isUnit
  rw [Finset.sum_comm, Finset.mul_sum, Matrix.trace, Complex.im_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := h (fun j => P⁻¹ j k)
  have hw : P *ᵥ (fun j => P⁻¹ j k) = Pi.single k 1 := by
    funext i
    have := congrFun (congrFun (Matrix.mul_nonsing_inv P hdet) i) k
    rw [Matrix.mul_apply] at this
    simp only [mulVec, dotProduct, this, Matrix.one_apply, Pi.single_apply]
  rw [hw, dotProduct_single, mul_one] at hk
  simpa using hk

/-- `charpoly (-B)` evaluated at `z` is `det (B + z)`. -/
private lemma eval_charpoly_neg (B : Matrix n n ℂ) (z : ℂ) :
    (charpoly (-B)).eval z = (B + z • (1 : Matrix n n ℂ)).det := by
  rw [eval_charpoly, sub_neg_eq_add, add_comm, Matrix.scalar_apply, smul_one_eq_diagonal]

/-- `tr (B + z)⁻¹ = Σ_μ 1/(z - μ)` over the roots `μ` of `charpoly (-B)`. -/
private lemma trace_inv_eq_sum (B : Matrix n n ℂ) (z : ℂ)
    (hz : (B + z • (1 : Matrix n n ℂ)).det ≠ 0) :
    trace (B + z • (1 : Matrix n n ℂ))⁻¹ =
      ((charpoly (-B)).roots.map fun μ => 1 / (z - μ)).sum := by
  set G := (B + z • (1 : Matrix n n ℂ))⁻¹ with hG
  set Q : Polynomial ℂ := det (1 + (Polynomial.X : Polynomial ℂ) • G.map Polynomial.C) with hQdef
  have hQ : ∀ r : ℂ, Q.eval r = det (1 + r • G) := fun r => by
    rw [hQdef, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [Matrix.one_apply_ne hij]; ring
  have hfac : ∀ x : ℂ, (B + x • (1 : Matrix n n ℂ)).det =
      (B + z • (1 : Matrix n n ℂ)).det * Q.eval (x - z) := by
    intro x
    rw [hQ, ← det_mul, mul_add, mul_one, mul_smul_comm, hG,
      Matrix.mul_nonsing_inv _ hz.isUnit, add_assoc, ← add_smul, add_sub_cancel]
  have hd2 : HasDerivAt (fun x => (charpoly (-B)).eval x)
      ((B + z • (1 : Matrix n n ℂ)).det * trace G) z := by
    have h1 : HasDerivAt (fun x => Q.eval (x - z)) (Q.derivative.eval (z - z)) z :=
      HasDerivAt.comp_sub_const z z (Q.hasDerivAt (z - z))
    rw [sub_self, hQdef, Matrix.derivative_det_one_add_X_smul, ← hQdef] at h1
    convert h1.const_mul ((B + z • (1 : Matrix n n ℂ)).det) using 1
    funext x
    rw [eval_charpoly_neg, hfac]
  have hp := (Polynomial.hasDerivAt (charpoly (-B)) z).unique hd2
  have hroots := (IsAlgClosed.splits (charpoly (-B))).eval_derivative_div_eval_of_ne_zero
    (x := z) (by rwa [eval_charpoly_neg])
  rw [← hroots, hp, eval_charpoly_neg, mul_div_cancel_left₀ _ hz]

/-- Every root `μ` of `charpoly (-B)` has `c ≤ Im μ` when `B` is `c`-dissipative. -/
private lemma le_im_of_mem_roots {B : Matrix n n ℂ} {c : ℝ}
    (h : ∀ v : n → ℂ, c * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (B *ᵥ v)).im) {μ : ℂ}
    (hμ : μ ∈ (charpoly (-B)).roots) : c ≤ μ.im := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h0 : (B + μ • (1 : Matrix n n ℂ)).det = 0 := by
    rw [← eval_charpoly_neg]
    exact (Polynomial.mem_roots'.mp hμ).2
  exact det_ne_zero_of_diss (sub_pos.mpr hlt) (diss_shift h μ) h0

private lemma card_roots_charpoly (B : Matrix n n ℂ) :
    (charpoly (-B)).roots.card = Fintype.card n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]

end Algebra

section Event

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared Frobenius norm is the sum of the squared moduli of the entries. -/
private lemma frobenius_sq (P : Matrix n n ℂ) : ‖P‖ ^ 2 = ∑ i, ∑ j, ‖P i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The deterministic step of §46.1.2: if `‖(A + m)⁻¹‖_HS > a`, then the Poisson sum of the
roots at the shift `i/a` is at least `a/4`. -/
private lemma event_bound {A : Matrix n n ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v : n → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) {a : ℝ} (ha : 0 < a)
    (m : ℝ) (hm : a ^ 2 < ∑ u, ∑ v, ‖(A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ u v‖ ^ 2) :
    a / 4 ≤ ((charpoly (-A)).roots.map fun μ : ℂ =>
      (μ.im + a⁻¹) / ((m - μ.re) ^ 2 + (μ.im + a⁻¹) ^ 2)).sum := by
  set ε := a⁻¹ with hε
  have hεpos : 0 < ε := inv_pos.mpr ha
  have hεa : ε * a = 1 := inv_mul_cancel₀ ha.ne'
  set z : ℂ := (m : ℂ) - (ε : ℂ) * I with hz
  have hzim : z.im = -ε := by simp [hz]
  set B := A + (m : ℂ) • (1 : Matrix n n ℂ) with hB
  set B' := A + z • (1 : Matrix n n ℂ) with hB'
  have hdB : B.det ≠ 0 := by
    refine det_ne_zero_of_diss (c := δ - (m : ℂ).im) (by simpa using hδ) ?_
    exact diss_shift h _
  have hdissB' : ∀ v : n → ℂ, (δ + ε) * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (B' *ᵥ v)).im := by
    intro v
    have := diss_shift h z v
    rwa [hzim, sub_neg_eq_add] at this
  have hdB' : B'.det ≠ 0 := det_ne_zero_of_diss (by positivity) hdissB'
  have him := im_trace_inv (by positivity : 0 < δ + ε) hdissB'
  rw [hB', trace_inv_eq_sum A z hdB'] at him
  have hsum : (((charpoly (-A)).roots.map fun μ => 1 / (z - μ)).sum).im =
      ((charpoly (-A)).roots.map fun μ : ℂ =>
        (μ.im + ε) / ((m - μ.re) ^ 2 + (μ.im + ε) ^ 2)).sum := by
    have := map_multiset_sum Complex.imAddGroupHom ((charpoly (-A)).roots.map fun μ => 1 / (z - μ))
    rw [Complex.coe_imAddGroupHom] at this
    rw [this, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun μ _ => ?_
    simp only [Function.comp_apply, one_div, Complex.inv_im,
      Complex.normSq_apply, hz, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf
  rw [hsum, ← hB'] at him
  have hid : B⁻¹ = B'⁻¹ - ((ε : ℂ) * I) • (B'⁻¹ * B⁻¹) := by
    have hBB' : B = B' + ((ε : ℂ) * I) • (1 : Matrix n n ℂ) := by
      rw [hB, hB', add_assoc, ← add_smul, hz, sub_add_cancel]
    have h1 : B'⁻¹ * B = 1 + ((ε : ℂ) * I) • B'⁻¹ := by
      rw [hBB', mul_add, nonsing_inv_mul _ hdB'.isUnit, mul_smul_comm, mul_one]
    refine eq_sub_of_add_eq ?_
    calc B⁻¹ + ((ε : ℂ) * I) • (B'⁻¹ * B⁻¹) = (1 + ((ε : ℂ) * I) • B'⁻¹) * B⁻¹ := by
          rw [add_mul, one_mul, smul_mul_assoc]
      _ = B'⁻¹ * B * B⁻¹ := by rw [h1]
      _ = B'⁻¹ := by rw [mul_assoc, mul_nonsing_inv _ hdB.isUnit, mul_one]
  have hX2 : a ^ 2 < ‖B⁻¹‖ ^ 2 := by rw [frobenius_sq]; exact hm
  have hXa : a < ‖B⁻¹‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hX2
  have hnorm : ‖B⁻¹‖ ≤ ‖B'⁻¹‖ + ε * (‖B'⁻¹‖ * ‖B⁻¹‖) := by
    calc ‖B⁻¹‖ = ‖B'⁻¹ - ((ε : ℂ) * I) • (B'⁻¹ * B⁻¹)‖ := by rw [← hid]
      _ ≤ ‖B'⁻¹‖ + ‖((ε : ℂ) * I) • (B'⁻¹ * B⁻¹)‖ := norm_sub_le _ _
      _ ≤ ‖B'⁻¹‖ + ε * (‖B'⁻¹‖ * ‖B⁻¹‖) := by
          rw [norm_smul]
          have hn : ‖(ε : ℂ) * I‖ = ε := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hεpos]
          rw [hn]
          gcongr
          exact frobenius_norm_mul _ _
  have hY0 : 0 ≤ ‖B'⁻¹‖ := norm_nonneg _
  have hY : a / 2 ≤ ‖B'⁻¹‖ := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 : a * ‖B⁻¹‖ ≤ a * ‖B'⁻¹‖ + ‖B'⁻¹‖ * ‖B⁻¹‖ := by
      have := mul_le_mul_of_nonneg_left hnorm ha.le
      nlinarith
    nlinarith [mul_lt_mul_of_pos_right hlt (by linarith : (0 : ℝ) < a + ‖B⁻¹‖)]
  have hY2 : a ^ 2 / 4 ≤ ‖B'⁻¹‖ ^ 2 := by nlinarith
  rw [← frobenius_sq] at him
  have hδY : 0 ≤ δ * ‖B'⁻¹‖ ^ 2 := by positivity
  have : a / 4 ≤ ε * ‖B'⁻¹‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hY2 hεpos.le
    nlinarith
  nlinarith

end Event

section Probability

open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The scalar Poisson integral: `∫ b / ((m - x)² + b²) dm = π` for `b > 0`. -/
private lemma lintegral_poisson_term (x b : ℝ) (hb : 0 < b) :
    ∫⁻ m, ENNReal.ofReal (b / ((m - x) ^ 2 + b ^ 2)) = ENNReal.ofReal π := by
  have hγ : b.toNNReal ≠ 0 := by simpa using hb
  have h1 : ∀ m, ENNReal.ofReal (b / ((m - x) ^ 2 + b ^ 2)) =
      ENNReal.ofReal π * cauchyPDF x b.toNNReal m := by
    intro m
    rw [cauchyPDF_def, cauchyPDFReal_def, ← ENNReal.ofReal_mul Real.pi_pos.le,
      Real.coe_toNNReal _ hb.le]
    congr 1
    field_simp
  simp_rw [h1]
  rw [lintegral_const_mul _ (measurable_cauchyPDF _ _), lintegral_cauchyPDF_eq_one _ hγ, mul_one]

/-- The sum of the Poisson integrals over a multiset of points of the upper half-plane. -/
private lemma lintegral_poisson (ε : ℝ) (S : Multiset ℂ) (hS : ∀ μ ∈ S, 0 < μ.im + ε) :
    ∫⁻ m, ENNReal.ofReal ((S.map fun μ : ℂ =>
      (μ.im + ε) / ((m - μ.re) ^ 2 + (μ.im + ε) ^ 2)).sum) = S.card * ENNReal.ofReal π := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons μ S ih =>
    have hμ : 0 < μ.im + ε := hS μ (Multiset.mem_cons_self _ _)
    have hS' : ∀ ν ∈ S, 0 < ν.im + ε := fun ν hν => hS ν (Multiset.mem_cons_of_mem hν)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hnn : ∀ m : ℝ, 0 ≤ (S.map fun ν : ℂ =>
        (ν.im + ε) / ((m - ν.re) ^ 2 + (ν.im + ε) ^ 2)).sum := fun m =>
      Multiset.sum_nonneg fun x hx => by
        obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hx
        exact div_nonneg (hS' ν hν).le (by positivity)
    rw [lintegral_congr fun m => ENNReal.ofReal_add (by positivity) (hnn m),
      lintegral_add_left (by fun_prop), lintegral_poisson_term _ _ hμ, ih hS']
    push_cast
    ring

/-- The density of `N(0, 1/(8M))` is at most `2 √M`. -/
private lemma gaussianPDF_le {M : ℝ} (hM : 0 < M) (m : ℝ) :
    gaussianPDF 0 (Real.toNNReal (8 * M)⁻¹) m ≤ ENNReal.ofReal (2 * Real.sqrt M) := by
  rw [gaussianPDF_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity)]
  have he : Real.exp (-(m - 0) ^ 2 / (2 * (8 * M)⁻¹)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hs : (Real.sqrt (2 * π * (8 * M)⁻¹))⁻¹ ≤ 2 * Real.sqrt M := by
    rw [← Real.sqrt_inv]
    calc Real.sqrt (2 * π * (8 * M)⁻¹)⁻¹ = Real.sqrt (4 * M / π) := by
          congr 1
          field_simp
          ring
      _ ≤ Real.sqrt (4 * M) :=
          Real.sqrt_le_sqrt (div_le_self (by positivity) (by linarith [Real.two_le_pi]))
      _ = 2 * Real.sqrt M := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  calc (Real.sqrt (2 * π * (8 * M)⁻¹))⁻¹ * Real.exp (-(m - 0) ^ 2 / (2 * (8 * M)⁻¹))
      ≤ (Real.sqrt (2 * π * (8 * M)⁻¹))⁻¹ * 1 := by gcongr
    _ ≤ 2 * Real.sqrt M := by rw [mul_one]; exact hs

/-- The conditional tail on `n` sites: `P(‖(A + m)⁻¹‖²_HS > a²) ≤ 8 |n| π √M / a`. -/
private lemma tail_le {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) {A : Matrix n n ℂ}
    (h : ∀ v : n → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) {a : ℝ} (ha : 0 < a) :
    gaussianReal 0 (Real.toNNReal (8 * M)⁻¹)
        {m | a ^ 2 < ∑ u, ∑ v, ‖(A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ u v‖ ^ 2} ≤
      ENNReal.ofReal (8 * Fintype.card n * π * Real.sqrt M / a) := by
  set S := (charpoly (-A)).roots with hSdef
  set g : ℝ → ℝ := fun m => (S.map fun μ : ℂ =>
    (μ.im + a⁻¹) / ((m - μ.re) ^ 2 + (μ.im + a⁻¹) ^ 2)).sum with hg
  have hSpos : ∀ μ ∈ S, 0 < μ.im + a⁻¹ := fun μ hμ => by
    have := le_im_of_mem_roots h hμ
    have := inv_pos.mpr ha
    linarith
  have hgc : Continuous g := continuous_multiset_sum _ fun μ hμ =>
    continuous_const.div (by fun_prop) fun m => by
      have := hSpos μ hμ
      positivity
  have hgm : Measurable fun m => ENNReal.ofReal (g m) := hgc.measurable.ennreal_ofReal
  have hv : Real.toNNReal (8 * M)⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  calc gaussianReal 0 (Real.toNNReal (8 * M)⁻¹)
        {m | a ^ 2 < ∑ u, ∑ v, ‖(A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ u v‖ ^ 2}
      ≤ gaussianReal 0 (Real.toNNReal (8 * M)⁻¹)
        {m | ENNReal.ofReal (a / 4) ≤ ENNReal.ofReal (g m)} :=
        measure_mono fun m hm => ENNReal.ofReal_le_ofReal (event_bound hδ h ha m hm)
    _ ≤ (∫⁻ m, ENNReal.ofReal (g m) ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹)) /
          ENNReal.ofReal (a / 4) :=
        meas_ge_le_lintegral_div hgm.aemeasurable
          (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * Real.sqrt M) * (Fintype.card n * ENNReal.ofReal π) /
          ENNReal.ofReal (a / 4) := by
        gcongr
        rw [gaussianReal_of_var_ne_zero _ hv,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hgm]
        calc ∫⁻ m, (gaussianPDF 0 (Real.toNNReal (8 * M)⁻¹) * fun m => ENNReal.ofReal (g m)) m
            ≤ ∫⁻ m, ENNReal.ofReal (2 * Real.sqrt M) * ENNReal.ofReal (g m) :=
              lintegral_mono fun m => by
                simp only [Pi.mul_apply]
                gcongr
                exact gaussianPDF_le hM m
          _ = ENNReal.ofReal (2 * Real.sqrt M) * (Fintype.card n * ENNReal.ofReal π) := by
              rw [lintegral_const_mul _ hgm, hg, lintegral_poisson _ _ hSpos, hSdef,
                card_roots_charpoly]
    _ = ENNReal.ofReal (8 * Fintype.card n * π * Real.sqrt M / a) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp
        ring

/-- The entries of `(A + m)⁻¹` are measurable in `m`. -/
private lemma measurable_inv_entry (A : Matrix n n ℂ) (u v : n) :
    Measurable fun m : ℝ => (A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ u v := by
  have hc : Continuous fun m : ℝ => A + (m : ℂ) • (1 : Matrix n n ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem u v).measurable

/-- The moment of order `2/3`: `E (1 + ‖(A + m)⁻¹‖_HS)^{2/3} ≤ 1 + 3 (8 |n| π √M)^{2/3}`. -/
private lemma moment_le [Nonempty n] {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) {A : Matrix n n ℂ}
    (h : ∀ v : n → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) :
    ∫⁻ m, ENNReal.ofReal ((1 + Real.sqrt (∑ u, ∑ v,
        ‖(A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ u v‖ ^ 2)) ^ (2 / 3 : ℝ))
        ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ≤
      ENNReal.ofReal (1 + 3 * (8 * Fintype.card n * π * Real.sqrt M) ^ (2 / 3 : ℝ)) := by
  set γ := gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) with hγ
  set K := 8 * Fintype.card n * π * Real.sqrt M with hKdef
  have hK : 0 < K := by
    have := Fintype.card_pos (α := n)
    positivity
  set X : ℝ → ℝ := fun m => Real.sqrt (∑ u, ∑ v,
    ‖(A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ u v‖ ^ 2) with hX
  have hXm : Measurable X := Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ =>
      (measurable_inv_entry A u v).norm.pow_const 2)
  have hX0 : ∀ m, 0 ≤ X m := fun m => Real.sqrt_nonneg _
  -- the tail of `X`
  have htail : ∀ t : ℝ, 0 < t → γ {m | t < X m} ≤ ENNReal.ofReal (K / t) := by
    intro t ht
    have hset : {m | t < X m} =
        {m : ℝ | t ^ 2 < ∑ u, ∑ v, ‖(A + (m : ℂ) • (1 : Matrix n n ℂ))⁻¹ u v‖ ^ 2} := by
      ext m
      exact Real.lt_sqrt ht.le
    rw [hset]
    exact tail_le hM hδ h ht
  -- `(1 + X)^{2/3} ≤ 1 + X^{2/3}`
  have hsub : ∀ m, ENNReal.ofReal ((1 + X m) ^ (2 / 3 : ℝ)) ≤
      1 + ENNReal.ofReal (X m ^ (2 / 3 : ℝ)) := fun m => by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.rpow_add_le_add_rpow zero_le_one (hX0 m) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)
    rwa [Real.one_rpow] at this
  -- the layer-cake integral
  have hlayer : ∫⁻ t in Set.Ioi 0, γ {m | t < X m} * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1)) ≤
      ENNReal.ofReal (K ^ (2 / 3 : ℝ) / (2 / 3)) + ENNReal.ofReal (K * (3 * K ^ (-1 / 3 : ℝ))) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hK.le]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · calc ∫⁻ t in Set.Ioc 0 K, γ {m | t < X m} * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1))
          ≤ ∫⁻ t in Set.Ioc 0 K, ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1)) :=
            lintegral_mono fun t => by
              calc γ {m | t < X m} * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1))
                  ≤ 1 * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1)) := by gcongr; exact prob_le_one
                _ = ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1)) := one_mul _
        _ = ENNReal.ofReal (K ^ (2 / 3 : ℝ) / (2 / 3)) := by
            have hint : IntegrableOn (fun t : ℝ => t ^ ((2 / 3 : ℝ) - 1)) (Set.Ioc 0 K) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).mp
                (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
            rw [← ofReal_integral_eq_lintegral_ofReal hint
              ((ae_restrict_iff' measurableSet_Ioc).mpr
                (Filter.Eventually.of_forall fun t ht => Real.rpow_nonneg ht.1.le _)),
              ← intervalIntegral.integral_of_le hK.le, integral_rpow (Or.inl (by norm_num))]
            congr 1
            rw [Real.zero_rpow (by norm_num)]
            norm_num
    · calc ∫⁻ t in Set.Ioi K, γ {m | t < X m} * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1))
          ≤ ∫⁻ t in Set.Ioi K, ENNReal.ofReal (K * t ^ (-4 / 3 : ℝ)) := by
            refine setLIntegral_mono (by fun_prop) fun t ht => ?_
            have ht0 : 0 < t := hK.trans ht
            calc γ {m | t < X m} * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1))
                ≤ ENNReal.ofReal (K / t) * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1)) := by
                  gcongr
                  exact htail t ht0
              _ = ENNReal.ofReal (K * t ^ (-4 / 3 : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  have e : t ^ ((2 / 3 : ℝ) - 1) / t = t ^ (-4 / 3 : ℝ) := by
                    rw [← Real.rpow_sub_one ht0.ne']
                    norm_num
                  rw [← e]
                  ring
        _ = ENNReal.ofReal (K * (3 * K ^ (-1 / 3 : ℝ))) := by
            have hint : IntegrableOn (fun t : ℝ => K * t ^ (-4 / 3 : ℝ)) (Set.Ioi K) :=
              (integrableOn_Ioi_rpow_of_lt (by norm_num) hK).const_mul K
            rw [← ofReal_integral_eq_lintegral_ofReal hint
              ((ae_restrict_iff' measurableSet_Ioi).mpr
                (Filter.Eventually.of_forall fun t ht =>
                  mul_nonneg hK.le (Real.rpow_nonneg (hK.trans ht).le _))),
              MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hK]
            congr 2
            norm_num
            ring
  calc ∫⁻ m, ENNReal.ofReal ((1 + X m) ^ (2 / 3 : ℝ)) ∂γ
      ≤ ∫⁻ m, (1 + ENNReal.ofReal (X m ^ (2 / 3 : ℝ))) ∂γ := lintegral_mono hsub
    _ = 1 + ∫⁻ m, ENNReal.ofReal (X m ^ (2 / 3 : ℝ)) ∂γ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = 1 + ENNReal.ofReal (2 / 3) *
          ∫⁻ t in Set.Ioi 0, γ {m | t < X m} * ENNReal.ofReal (t ^ ((2 / 3 : ℝ) - 1)) := by
        rw [lintegral_rpow_eq_lintegral_meas_lt_mul γ (Filter.Eventually.of_forall hX0)
          hXm.aemeasurable (by norm_num)]
    _ ≤ 1 + ENNReal.ofReal (2 / 3) * (ENNReal.ofReal (K ^ (2 / 3 : ℝ) / (2 / 3)) +
          ENNReal.ofReal (K * (3 * K ^ (-1 / 3 : ℝ)))) := by gcongr
    _ = ENNReal.ofReal (1 + 3 * K ^ (2 / 3 : ℝ)) := by
        have hKK : K * K ^ (-1 / 3 : ℝ) = K ^ (2 / 3 : ℝ) := by
          rw [show (2 / 3 : ℝ) = 1 + (-1 / 3) by norm_num, Real.rpow_add hK, Real.rpow_one]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
        congr 1
        rw [show K * (3 * K ^ (-1 / 3 : ℝ)) = 3 * (K * K ^ (-1 / 3 : ℝ)) by ring, hKK]
        ring

end Probability

/-- The conditional tail of `C₈ = (A + m)⁻¹` on the eight sites (§46.1.2): for
`-Im A ⪰ δ` and `m ∼ N(0, 1/(8M))`, `P(‖C₈‖_HS > a) ≤ C √M / a` and
`E (1 + ‖C₈‖_HS)^{2/3} ≤ C (1 + M^{1/3})`. -/
theorem cond_inverse_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ M δ : ℝ, 0 < M → 0 < δ → ∀ A : Matrix (Fin 8) (Fin 8) ℂ,
      (∀ v : Fin 8 → ℂ, δ * ∑ k, ‖v k‖ ^ 2 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im) →
        (∀ a : ℝ, 0 < a → (gaussianReal 0 (Real.toNNReal (8 * M)⁻¹)).real
            {m | a ^ 2 < ∑ u, ∑ v, ‖(A + (m : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))⁻¹ u v‖ ^ 2} ≤
          C * Real.sqrt M / a) ∧
        ∫⁻ m, ENNReal.ofReal ((1 + Real.sqrt (∑ u, ∑ v,
            ‖(A + (m : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ))⁻¹ u v‖ ^ 2)) ^ (2 / 3 : ℝ))
            ∂gaussianReal 0 (Real.toNNReal (8 * M)⁻¹) ≤
          ENNReal.ofReal (C * (1 + M ^ (1 / 3 : ℝ))) := by
  refine ⟨1000, by norm_num, fun M δ hM hδ A h => ⟨fun a ha => ?_, ?_⟩⟩
  · rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((tail_le hM hδ h ha).trans (ENNReal.ofReal_le_ofReal ?_))
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    gcongr
    nlinarith [Real.pi_le_four]
  · refine (moment_le hM hδ h).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hpi : (1 : ℝ) ≤ 8 * 8 * Real.pi := by nlinarith [Real.two_le_pi]
    have h1 : (8 * 8 * Real.pi * Real.sqrt M) ^ (2 / 3 : ℝ) =
        (8 * 8 * Real.pi) ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hM.le]
      norm_num
    have h2 : (8 * 8 * Real.pi) ^ (2 / 3 : ℝ) ≤ 8 * 8 * Real.pi :=
      Real.rpow_le_self_of_one_le hpi (by norm_num)
    have h3 : 0 ≤ M ^ (1 / 3 : ℝ) := Real.rpow_nonneg hM.le _
    rw [h1]
    nlinarith [Real.pi_le_four, mul_le_mul_of_nonneg_right h2 h3]

end Anderson2D.Comparison
