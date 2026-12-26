module

public import Anderson2D.Grid.Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Moments of a Gaussian Hermitian matrix

The trace bound (21.9) [eq:lintrace] for `B = Σ g_j A_j` with independent standard normals `g_j`.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open ProbabilityTheory Matrix

noncomputable section

namespace AndersonEdge.Annular

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- `B = Σ_j g_j A_j` of (21.9) [eq:lintrace]. -/
def gaussMat (A : ι → Matrix n n ℂ) (g : ι → ℝ) : Matrix n n ℂ := ∑ i, ((g i : ℝ) : ℂ) • A i

/-! ### Integrability of the traces in (21.9) [eq:lintrace] -/

/-- Entries of the powers of `gaussMat` grow at most polynomially in `g`. -/
private lemma gaussTrace_entry_le (A : ι → Matrix n n ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ) (g : ι → ℝ) (a b : n),
      ‖(gaussMat A g ^ p) a b‖ ≤ (K * (1 + ∑ i, |g i|)) ^ p := by
  set K : ℝ := ∑ c, ∑ b, ∑ i, ‖A i c b‖ with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, fun p g => ?_⟩
  set S : ℝ := 1 + ∑ i, |g i| with hSdef
  have hS : 0 ≤ S := by positivity
  have hentry : ∀ c b, ‖gaussMat A g c b‖ ≤ S * ∑ i, ‖A i c b‖ := by
    intro c b
    rw [gaussMat, Matrix.sum_apply, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith
  have hcol : ∀ b, ∑ c, ∑ i, ‖A i c b‖ ≤ K := by
    intro b
    refine Finset.sum_le_sum fun c _ => ?_
    exact Finset.single_le_sum (f := fun b' => ∑ i, ‖A i c b'‖)
      (fun b' _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ b)
  induction p with
  | zero =>
    intro a b
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split <;> simp
  | succ p ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    calc ‖∑ c, (gaussMat A g ^ p) a c * gaussMat A g c b‖
        ≤ ∑ c, (K * S) ^ p * (S * ∑ i, ‖A i c b‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (ih a c) (hentry c b) (norm_nonneg _)
            (pow_nonneg (mul_nonneg hK hS) _)
      _ = (K * S) ^ p * S * ∑ c, ∑ i, ‖A i c b‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ ≤ (K * S) ^ p * S * K :=
          mul_le_mul_of_nonneg_left (hcol b) (mul_nonneg (pow_nonneg (mul_nonneg hK hS) _) hS)
      _ = (K * S) ^ (p + 1) := by ring

/-- Polynomial bound of the traces that occur in (21.9) [eq:lintrace]. -/
private lemma gaussTrace_trace_le (A : ι → Matrix n n ℂ) (X Y : Matrix n n ℂ) (k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ι → ℝ,
      |((X * gaussMat A g ^ k * Y * gaussMat A g ^ l).trace).re| ≤
        C * (1 + ∑ i, |g i|) ^ (k + l) := by
  obtain ⟨K, hK, hb⟩ := gaussTrace_entry_le A
  refine ⟨∑ a, ∑ d, ∑ c, ∑ b, ‖X a b‖ * ‖Y c d‖ * K ^ (k + l), by positivity, fun g => ?_⟩
  set S : ℝ := 1 + ∑ i, |g i| with hSdef
  have hS : 0 ≤ S := by positivity
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖X a b‖ * ‖(gaussMat A g ^ k) b c‖ * ‖Y c d‖ * ‖(gaussMat A g ^ l) d a‖
      ≤ ‖X a b‖ * (K * S) ^ k * ‖Y c d‖ * (K * S) ^ l := by
        have h1 := hb k g b c
        have h2 := hb l g d a
        have h3 : 0 ≤ (K * S) ^ k := pow_nonneg (mul_nonneg hK hS) _
        gcongr
    _ = ‖X a b‖ * ‖Y c d‖ * K ^ (k + l) * S ^ (k + l) := by
        rw [mul_pow, mul_pow, pow_add, pow_add]; ring

/-- Polynomials in `|g_i|` are integrable against the standard Gaussian law. -/
private lemma gaussTrace_integrable_pow (m : ℕ) :
    Integrable (fun g : ι → ℝ => (1 + ∑ i, |g i|) ^ m) (stdGauss ι) := by
  have h1 : Integrable (fun x : ℝ => (1 + |x|) ^ m) (gaussianReal 0 1) := by
    have hx : MemLp (fun x : ℝ => x) m (gaussianReal 0 1) := memLp_id_gaussianReal (m : NNReal)
    have h : MemLp (fun x : ℝ => (1 : ℝ) + ‖x‖) m (gaussianReal 0 1) :=
      (memLp_const 1).add hx.norm
    refine (h.integrable_norm_pow').congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|)]
  have h2 : Integrable (fun g : ι → ℝ => ∏ i, (1 + |g i|) ^ m) (stdGauss ι) :=
    Integrable.fintype_prod fun _ => h1
  have hprod : ∀ (s : Finset ι) (g : ι → ℝ), 1 + ∑ i ∈ s, |g i| ≤ ∏ i ∈ s, (1 + |g i|) := by
    classical
    intro s g
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h0 : 0 ≤ ∑ i ∈ s, |g i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (abs_nonneg (g a))),
        mul_nonneg (abs_nonneg (g a)) h0]
  refine h2.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.prod_pow]
  exact pow_le_pow_left₀ (by positivity) (hprod _ g) m

/-- A continuous function of polynomial growth is integrable against the standard Gaussian law. -/
private lemma gaussTrace_integrable_of_le {F : (ι → ℝ) → ℝ} (hF : Continuous F) (C : ℝ) (m : ℕ)
    (h : ∀ g, |F g| ≤ C * (1 + ∑ i, |g i|) ^ m) : Integrable F (stdGauss ι) :=
  ((gaussTrace_integrable_pow m).const_mul C).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun g => by simpa [Real.norm_eq_abs] using h g)

omit [Fintype n] [DecidableEq n] in
/-- `gaussMat` is continuous in `g`. -/
private lemma gaussTrace_continuous (A : ι → Matrix n n ℂ) : Continuous (gaussMat A) := by
  unfold gaussMat
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const

/-- The traces that occur in (21.9) [eq:lintrace] are continuous in `g`. -/
private lemma gaussTrace_continuous_trace (A : ι → Matrix n n ℂ) (X Y : Matrix n n ℂ) (k l : ℕ) :
    Continuous fun g => ((X * gaussMat A g ^ k * Y * gaussMat A g ^ l).trace).re := by
  have h := gaussTrace_continuous A
  exact Complex.continuous_re.comp
    (((continuous_const.matrix_mul (h.pow k)).matrix_mul continuous_const).matrix_mul
      (h.pow l)).matrix_trace

/-- The traces that occur in (21.9) [eq:lintrace] are integrable. -/
private lemma gaussTrace_integrable (A : ι → Matrix n n ℂ) (X Y : Matrix n n ℂ) (k l : ℕ) :
    Integrable (fun g => ((X * gaussMat A g ^ k * Y * gaussMat A g ^ l).trace).re)
      (stdGauss ι) := by
  obtain ⟨C, -, h⟩ := gaussTrace_trace_le A X Y k l
  exact gaussTrace_integrable_of_le (gaussTrace_continuous_trace A X Y k l) C _ h

/-! ### Gaussian integration by parts, used for (21.9) [eq:lintrace] -/

/-- Integration by parts for one standard normal variable. -/
private lemma gaussTrace_stein_real {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h1 : Integrable f (gaussianReal 0 1)) (h2 : Integrable f' (gaussianReal 0 1))
    (h3 : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have htr : ∀ u : ℝ → ℝ, Integrable u (gaussianReal 0 1) →
      Integrable (fun x => gaussianPDFReal 0 1 x * u x) := by
    intro u hu
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hu
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hu
  have hφ : ∀ x, HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    intro x
    have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
      refine ((((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const _).congr_deriv ?_
      simp only [id_eq, NNReal.coe_one]
      ring
    have h' := h.exp.const_mul (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
    rw [gaussianPDFReal_def]
    refine h'.congr_deriv ?_
    ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hf x) (fun x _ => hφ x)
    ((htr _ h3).neg.congr (ae_of_all _ fun x => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    ((htr _ h2).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((htr _ h1).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have e1 : ∫ x, f x * (-x * gaussianPDFReal 0 1 x) =
      -∫ x, gaussianPDFReal 0 1 x * (x * f x) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : ∫ x, f' x * gaussianPDFReal 0 1 x = ∫ x, gaussianPDFReal 0 1 x * f' x :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e1, e2] at key
  exact neg_inj.mp key

/-- Redrawing one coordinate preserves the standard Gaussian law. -/
private lemma gaussTrace_measurePreserving [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2)
      ((stdGauss ι).prod (gaussianReal 0 1)) (stdGauss ι) := by
  have hm : Measurable (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2) := measurable_update'
  refine ⟨hm, ?_⟩
  unfold stdGauss
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h, hi⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hi
      · simpa [Function.update_of_ne hj] using h j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
  have hfun : (fun j => (gaussianReal 0 1) (Function.update s i Set.univ j)) =
      Function.update (fun j => (gaussianReal 0 1) (s j)) i 1 := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, mul_comm,
    Finset.sdiff_singleton_eq_erase]
  exact Finset.mul_prod_erase Finset.univ (fun j => (gaussianReal 0 1) (s j)) (Finset.mem_univ i)

/-- Integration by parts in one coordinate of a standard Gaussian vector. -/
private lemma gaussTrace_stein [DecidableEq ι] {F F' : (ι → ℝ) → ℝ} (i : ι)
    (hF : ∀ g x, HasDerivAt (fun y => F (Function.update g i y)) (F' (Function.update g i x)) x)
    (h1 : Integrable F (stdGauss ι)) (h2 : Integrable F' (stdGauss ι))
    (h3 : Integrable (fun g => g i * F g) (stdGauss ι)) :
    ∫ g, g i * F g ∂stdGauss ι = ∫ g, F' g ∂stdGauss ι := by
  have hmp := gaussTrace_measurePreserving i
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hsplit : ∀ H : (ι → ℝ) → ℝ, Integrable H (stdGauss ι) →
      ∫ g, H g ∂stdGauss ι =
        ∫ g, ∫ x, H (Function.update g i x) ∂gaussianReal 0 1 ∂stdGauss ι := by
    intro H hH
    have hHm : AEStronglyMeasurable H
        (((stdGauss ι).prod (gaussianReal 0 1)).map
          fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2) := by
      rw [hmp.map_eq]; exact hH.aestronglyMeasurable
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hHm]
    exact integral_prod _ (hmp.integrable_comp_of_integrable hH)
  have hsec : ∀ H : (ι → ℝ) → ℝ, Integrable H (stdGauss ι) →
      ∀ᵐ g ∂stdGauss ι, Integrable (fun x => H (Function.update g i x)) (gaussianReal 0 1) :=
    fun H hH => (hmp.integrable_comp_of_integrable hH).prod_right_ae
  rw [hsplit _ h3, hsplit _ h2]
  refine integral_congr_ae ?_
  filter_upwards [hsec _ h1, hsec _ h2, hsec _ h3] with g k1 k2 k3
  simp only [Function.update_self] at k3 ⊢
  exact gaussTrace_stein_real (hF g) k1 k2 k3

/-! ### The derivative of a power, used for (21.9) [eq:lintrace] -/

/-- The entries of `(C + y A) ^ m` have the derivative `Σ_p M^p A M^{m-1-p}`. -/
private lemma gaussTrace_hasDerivAt_pow (C A : Matrix n n ℂ) (x : ℝ) (m : ℕ) (a b : n) :
    HasDerivAt (fun y : ℝ => ((C + (y : ℂ) • A) ^ m) a b)
      ((∑ p ∈ Finset.range m,
        (C + (x : ℂ) • A) ^ p * A * (C + (x : ℂ) • A) ^ (m - 1 - p)) a b) x := by
  induction m generalizing a b with
  | zero => simpa using hasDerivAt_const x ((1 : Matrix n n ℂ) a b)
  | succ m ih =>
    have hlin : ∀ c, HasDerivAt (fun y : ℝ => (C + (y : ℂ) • A) c b) (A c b) x := by
      intro c
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (A c b)).const_add (C c b)
      simpa using h
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (ih a c).mul (hlin c)
    have hfun : (fun y : ℝ => ((C + (y : ℂ) • A) ^ (m + 1)) a b) =
        fun y : ℝ => ∑ c, ((C + (y : ℂ) • A) ^ m) a c * (C + (y : ℂ) • A) c b := by
      funext y
      rw [pow_succ, Matrix.mul_apply]
    rw [hfun]
    refine h.congr_deriv ?_
    set M := C + (x : ℂ) • A
    have hD : ∑ p ∈ Finset.range (m + 1), M ^ p * A * M ^ (m + 1 - 1 - p) =
        (∑ p ∈ Finset.range m, M ^ p * A * M ^ (m - 1 - p)) * M + M ^ m * A := by
      rw [Finset.sum_range_succ, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_range.mp hp
        rw [show m + 1 - 1 - p = m - 1 - p + 1 by omega, pow_succ]
        simp only [mul_assoc]
      · rw [show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one]
    rw [hD, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

/-- The derivative of `Re Tr (X (C + y A)^m)`. -/
private lemma gaussTrace_hasDerivAt_trace (X C A : Matrix n n ℂ) (x : ℝ) (m : ℕ) :
    HasDerivAt (fun y : ℝ => ((X * (C + (y : ℂ) • A) ^ m).trace).re)
      (∑ p ∈ Finset.range m,
        ((X * (C + (x : ℂ) • A) ^ p * A * (C + (x : ℂ) • A) ^ (m - 1 - p)).trace).re) x := by
  have h : HasDerivAt (fun y : ℝ => (X * (C + (y : ℂ) • A) ^ m).trace)
      ((X * ∑ p ∈ Finset.range m,
        (C + (x : ℂ) • A) ^ p * A * (C + (x : ℂ) • A) ^ (m - 1 - p)).trace) x := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := X)]
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun c _ =>
      (gaussTrace_hasDerivAt_pow C A x m c a).const_mul (X a c)
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  refine h'.congr_deriv ?_
  rw [Complex.reCLM_apply, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun p _ => by simp only [Matrix.mul_assoc]

omit [Fintype n] [DecidableEq n] in
/-- Changing one coordinate of `g` moves `gaussMat` along one coefficient matrix. -/
private lemma gaussTrace_gaussMat_update [DecidableEq ι] (A : ι → Matrix n n ℂ) (g : ι → ℝ)
    (i : ι) (y : ℝ) :
    gaussMat A (Function.update g i y) =
      gaussMat A (Function.update g i 0) + (y : ℂ) • A i := by
  have h : ∀ j, ((Function.update g i y j : ℝ) : ℂ) • A j =
      ((Function.update g i 0 j : ℝ) : ℂ) • A j + if j = i then (y : ℂ) • A j else 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  unfold gaussMat
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Gaussian integration by parts, the equality in (21.9) [eq:lintrace]. -/
theorem gaussMat_parts (A : ι → Matrix n n ℂ) {q : ℕ} (hq : 1 ≤ q) :
    Integrable (fun g => ((gaussMat A g ^ (2 * q)).trace).re) (stdGauss ι) ∧
      ∫ g, ((gaussMat A g ^ (2 * q)).trace).re ∂stdGauss ι =
        ∑ i, ∑ p ∈ Finset.range (2 * q - 1),
          ∫ g, ((A i * gaussMat A g ^ p * A i * gaussMat A g ^ (2 * q - 2 - p)).trace).re
            ∂stdGauss ι := by
  classical
  have hint : Integrable (fun g => ((gaussMat A g ^ (2 * q)).trace).re) (stdGauss ι) := by
    simpa using gaussTrace_integrable A 1 1 (2 * q) 0
  refine ⟨hint, ?_⟩
  have hF : ∀ i, Integrable (fun g => ((A i * gaussMat A g ^ (2 * q - 1)).trace).re)
      (stdGauss ι) := fun i => by
    simpa using gaussTrace_integrable A (A i) 1 (2 * q - 1) 0
  have hgF : ∀ i, Integrable (fun g => g i * ((A i * gaussMat A g ^ (2 * q - 1)).trace).re)
      (stdGauss ι) := by
    intro i
    obtain ⟨C, hC, h⟩ := gaussTrace_trace_le A (A i) 1 (2 * q - 1) 0
    simp only [mul_one, pow_zero, add_zero] at h
    have hc : Continuous fun g => ((A i * gaussMat A g ^ (2 * q - 1)).trace).re := by
      simpa using gaussTrace_continuous_trace A (A i) 1 (2 * q - 1) 0
    refine gaussTrace_integrable_of_le ((continuous_apply i).mul hc) C (2 * q - 1 + 1)
      fun g => ?_
    rw [abs_mul, pow_succ, ← mul_assoc, mul_comm |g i|]
    have hgi : |g i| ≤ 1 + ∑ j, |g j| :=
      (Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (h g) hgi (abs_nonneg _) (mul_nonneg hC (by positivity))
  have hF' : ∀ i p, Integrable
      (fun g => ((A i * gaussMat A g ^ p * A i * gaussMat A g ^ (2 * q - 2 - p)).trace).re)
      (stdGauss ι) := fun i p => gaussTrace_integrable A (A i) (A i) p (2 * q - 2 - p)
  have hexp : ∀ g : ι → ℝ, ((gaussMat A g ^ (2 * q)).trace).re =
      ∑ i, g i * ((A i * gaussMat A g ^ (2 * q - 1)).trace).re := by
    intro g
    have h : gaussMat A g ^ (2 * q) = gaussMat A g * gaussMat A g ^ (2 * q - 1) := by
      rw [← pow_succ', show 2 * q - 1 + 1 = 2 * q by omega]
    have h2 : gaussMat A g * gaussMat A g ^ (2 * q - 1) =
        ∑ i, ((g i : ℝ) : ℂ) • (A i * gaussMat A g ^ (2 * q - 1)) := by
      conv_lhs => arg 1; rw [gaussMat]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Matrix.smul_mul _ _ _
    rw [h, h2, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hstein : ∀ i, ∫ g, g i * ((A i * gaussMat A g ^ (2 * q - 1)).trace).re ∂stdGauss ι =
      ∫ g, ∑ p ∈ Finset.range (2 * q - 1),
        ((A i * gaussMat A g ^ p * A i * gaussMat A g ^ (2 * q - 2 - p)).trace).re
          ∂stdGauss ι := by
    intro i
    refine gaussTrace_stein i (F := fun g => ((A i * gaussMat A g ^ (2 * q - 1)).trace).re)
      (fun g x => ?_) (hF i) (integrable_finsetSum _ fun p _ => hF' i p) (hgF i)
    have h := gaussTrace_hasDerivAt_trace (A i) (gaussMat A (Function.update g i 0)) (A i) x
      (2 * q - 1)
    simp only [← gaussTrace_gaussMat_update] at h
    refine h.congr_deriv (Finset.sum_congr rfl fun p _ => ?_)
    rw [show 2 * q - 1 - 1 - p = 2 * q - 2 - p by omega]
  rw [integral_congr_ae (ae_of_all _ hexp), integral_finsetSum _ fun i _ => hgF i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hstein i, integral_finsetSum _ fun p _ => hF' i p]

/-! ### Traces in an eigenbasis, used for (21.9) [eq:lintrace] -/

/-- Diagonalization of the powers of a Hermitian matrix. -/
private lemma gaussTrace_diag {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ k : ℕ, B ^ k = U * diagonal (fun x => ((d x : ℂ)) ^ k) * Uᴴ := by
  refine ⟨hB.eigenvectorUnitary, hB.eigenvalues, ?_, ?_, fun k => ?_⟩
  · exact Unitary.coe_star_mul_self hB.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hB.eigenvectorUnitary
  · conv_lhs => rw [hB.spectral_theorem]
    rw [← map_pow, Unitary.conjStarAlgAut_apply, diagonal_pow]
    rfl

/-- The trace against a matrix diagonal in the basis `U`. -/
private lemma gaussTrace_trace_diag (U X : Matrix n n ℂ) (d : n → ℂ) :
    (X * (U * diagonal d * Uᴴ)).trace = ∑ x, (Uᴴ * X * U) x x * d x := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace]
  exact Finset.sum_congr rfl fun x _ => by rw [diag_apply, mul_diagonal]

/-- `Tr (X B^k Y B^l)` as a double sum over an eigenbasis of `B`. -/
private lemma gaussTrace_trace_four {U B : Matrix n n ℂ} {d : n → ℝ}
    (hpow : ∀ k : ℕ, B ^ k = U * diagonal (fun x => ((d x : ℂ)) ^ k) * Uᴴ)
    (X Y : Matrix n n ℂ) (k l : ℕ) :
    (X * B ^ k * Y * B ^ l).trace =
      ∑ x, ∑ y, (Uᴴ * X * U) x y * (d y : ℂ) ^ k * (Uᴴ * Y * U) y x * (d x : ℂ) ^ l := by
  rw [hpow l, gaussTrace_trace_diag]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : Uᴴ * (X * B ^ k * Y) * U =
      (Uᴴ * X * U) * diagonal (fun y => ((d y : ℂ)) ^ k) * (Uᴴ * Y * U) := by
    rw [hpow k]
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_diagonal]

omit [DecidableEq n] in
/-- A Hermitian matrix conjugated by `U` has `a_{xy} a_{yx} = |a_{xy}|²`. -/
private lemma gaussTrace_mul_swap {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix n n ℂ)
    (x y : n) :
    (Uᴴ * A * U) x y * (Uᴴ * A * U) y x = ((‖(Uᴴ * A * U) x y‖ ^ 2 : ℝ) : ℂ) := by
  have h : (Uᴴ * A * U) y x = star ((Uᴴ * A * U) x y) :=
    ((isHermitian_conjTranspose_mul_mul U hA).apply y x).symm
  rw [h, Complex.ofReal_pow]
  exact Complex.mul_conj' _

/-- The real part of `Tr (A B^k A B^l)` in an eigenbasis of `B`. -/
private lemma gaussTrace_re_four {U B A : Matrix n n ℂ} {d : n → ℝ} (hA : A.IsHermitian)
    (hpow : ∀ k : ℕ, B ^ k = U * diagonal (fun x => ((d x : ℂ)) ^ k) * Uᴴ) (k l : ℕ) :
    ((A * B ^ k * A * B ^ l).trace).re =
      ∑ x, ∑ y, ‖(Uᴴ * A * U) x y‖ ^ 2 * (d y ^ k * d x ^ l) := by
  rw [gaussTrace_trace_four hpow, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : (Uᴴ * A * U) x y * (d y : ℂ) ^ k * (Uᴴ * A * U) y x * (d x : ℂ) ^ l =
      ((‖(Uᴴ * A * U) x y‖ ^ 2 * (d y ^ k * d x ^ l) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← gaussTrace_mul_swap hA U x y]
    push_cast
    ring
  rw [h, Complex.ofReal_re]

/-- The weighted arithmetic and geometric means of two even powers. -/
private lemma gaussTrace_young (a b : ℝ) {m p : ℕ} (hm : 1 ≤ m) (hp : p ≤ 2 * m) :
    a ^ p * b ^ (2 * m - p) ≤
      (p : ℝ) / (2 * m : ℕ) * a ^ (2 * m) + ((2 * m - p : ℕ) : ℝ) / (2 * m : ℕ) * b ^ (2 * m) := by
  have h2m : ((2 * m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show 2 * m ≠ 0 by omega)
  have hroot : ∀ (c : ℝ) (j : ℕ), (|c| ^ (2 * m)) ^ ((j : ℝ) / (2 * m : ℕ)) = |c| ^ j := by
    intro c j
    rw [← Real.rpow_natCast |c| (2 * m), ← Real.rpow_mul (abs_nonneg c),
      mul_div_cancel₀ _ h2m, Real.rpow_natCast]
  have hsum : (p : ℝ) / (2 * m : ℕ) + ((2 * m - p : ℕ) : ℝ) / (2 * m : ℕ) = 1 := by
    rw [← add_div, div_eq_one_iff_eq h2m, ← Nat.cast_add, Nat.add_sub_cancel' hp]
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p : ℝ) / (2 * m : ℕ))
    (w₂ := ((2 * m - p : ℕ) : ℝ) / (2 * m : ℕ)) (p₁ := |a| ^ (2 * m)) (p₂ := |b| ^ (2 * m))
    (by positivity) (by positivity) (by positivity) (by positivity) hsum
  rw [hroot, hroot] at h
  have he : ∀ c : ℝ, |c| ^ (2 * m) = c ^ (2 * m) := fun c => (even_two_mul m).pow_abs c
  rw [he a, he b] at h
  refine le_trans ?_ h
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, abs_pow, abs_pow]

/-- The first inequality in (21.9) [eq:lintrace], for one Hermitian matrix `B`. -/
theorem trace_pair_le {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian) {B : Matrix n n ℂ}
    (hB : B.IsHermitian) {m p : ℕ} (hp : p ≤ 2 * m) :
    ∑ i, ((A i * B ^ p * A i * B ^ (2 * m - p)).trace).re ≤
      (((∑ i, A i * A i) * B ^ (2 * m)).trace).re := by
  obtain ⟨U, d, -, -, hpow⟩ := gaussTrace_diag hB
  have hR : (((∑ i, A i * A i) * B ^ (2 * m)).trace).re =
      ∑ i, ((A i * B ^ 0 * A i * B ^ (2 * m)).trace).re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    simp only [pow_zero, Matrix.mul_one]
  rw [hR]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [gaussTrace_re_four (hA i) hpow, gaussTrace_re_four (hA i) hpow]
  simp only [pow_zero, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : p = 0 := by omega
    simp
  set w : n → n → ℝ := fun x y => ‖(Uᴴ * A i * U) x y‖ ^ 2 with hw
  have hsymm : ∀ x y, w x y = w y x := by
    intro x y
    have h : (Uᴴ * A i * U) y x = star ((Uᴴ * A i * U) x y) :=
      ((isHermitian_conjTranspose_mul_mul U (hA i)).apply y x).symm
    simp only [hw, h, norm_star]
  set θ : ℝ := (p : ℝ) / (2 * m : ℕ) with hθ
  set θ' : ℝ := ((2 * m - p : ℕ) : ℝ) / (2 * m : ℕ) with hθ'
  have hsum : θ + θ' = 1 := by
    have h2m : ((2 * m : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show 2 * m ≠ 0 by omega)
    rw [hθ, hθ', ← add_div, div_eq_one_iff_eq h2m, ← Nat.cast_add, Nat.add_sub_cancel' hp]
  have hswap : ∑ x, ∑ y, w x y * d y ^ (2 * m) = ∑ x, ∑ y, w x y * d x ^ (2 * m) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsymm]
  calc ∑ x, ∑ y, w x y * (d y ^ p * d x ^ (2 * m - p))
      ≤ ∑ x, ∑ y, w x y * (θ * d y ^ (2 * m) + θ' * d x ^ (2 * m)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (gaussTrace_young (d y) (d x) hm hp) (sq_nonneg _)
    _ = θ * (∑ x, ∑ y, w x y * d y ^ (2 * m)) + θ' * ∑ x, ∑ y, w x y * d x ^ (2 * m) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, w x y * d x ^ (2 * m) := by
        rw [hswap, ← add_mul, hsum, one_mul]

/-! ### Hölder's inequality for the trace, the second inequality in (21.9) [eq:lintrace] -/

/-- The diagonal of `D = Σ_j A_j²` in a unitary basis is a sum of squares. -/
private lemma gaussTrace_sq_diag {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian)
    {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (x : n) :
    (Uᴴ * (∑ i, A i * A i) * U) x x =
      ((∑ i, ∑ y, ‖(Uᴴ * A i * U) x y‖ ^ 2 : ℝ) : ℂ) := by
  have h : Uᴴ * (∑ i, A i * A i) * U = ∑ i, (Uᴴ * A i * U) * (Uᴴ * A i * U) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc Uᴴ * (A i * A i) * U = Uᴴ * A i * ((U * Uᴴ) * (A i * U)) := by
          rw [hU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * A i * U) * (Uᴴ * A i * U) := by simp only [Matrix.mul_assoc]
  rw [h, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun y _ => gaussTrace_mul_swap (hA i) U x y

/-- The diagonal entries `d_x` of `D` in any unitary basis satisfy `Σ d_x^q ≤ Tr D^q`. -/
private lemma gaussTrace_jensen {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian)
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (q : ℕ) :
    ∑ x, ((Uᴴ * (∑ i, A i * A i) * U) x x).re ^ q ≤ (((∑ i, A i * A i) ^ q).trace).re := by
  set D : Matrix n n ℂ := ∑ i, A i * A i with hD
  have hDh : D.IsHermitian := by
    change Dᴴ = D
    rw [hD, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_mul, (hA i).eq]
  obtain ⟨V, μ, hV, hV', hpow⟩ := gaussTrace_diag hDh
  have hμ : ∀ k, 0 ≤ μ k := by
    intro k
    have h1 : Vᴴ * D * V = diagonal (fun x => (μ x : ℂ)) := by
      conv_lhs => rw [← pow_one D, hpow 1]
      simp only [pow_one, Matrix.mul_assoc, hV, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    have h2 := gaussTrace_sq_diag hA hV' k
    rw [← hD, h1, diagonal_apply_eq] at h2
    have h3 : μ k = ∑ i, ∑ y, ‖(Vᴴ * A i * V) k y‖ ^ 2 := by exact_mod_cast h2
    rw [h3]
    positivity
  set W : Matrix n n ℂ := Uᴴ * V with hW
  have hWW : W * Wᴴ = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V, hV', Matrix.one_mul, hU]
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU', Matrix.one_mul, hV]
  have hrow : ∀ x, ∑ k, ‖W x k‖ ^ 2 = 1 := by
    intro x
    have h : (W * Wᴴ) x x = ((∑ k, ‖W x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _
    rw [hWW, one_apply_eq] at h
    exact_mod_cast h.symm
  have hcol : ∀ k, ∑ x, ‖W x k‖ ^ 2 = 1 := by
    intro k
    have h : (Wᴴ * W) k k = ((∑ x, ‖W x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' _
    rw [hWW', one_apply_eq] at h
    exact_mod_cast h.symm
  have hdiag : ∀ x, ((Uᴴ * D * U) x x).re = ∑ k, ‖W x k‖ ^ 2 * μ k := by
    intro x
    have h : Uᴴ * D * U = W * diagonal (fun k => (μ k : ℂ)) * Wᴴ := by
      conv_lhs => rw [← pow_one D, hpow 1]
      simp only [hW, pow_one, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h' : (W * diagonal (fun k => (μ k : ℂ))) x k * Wᴴ k x =
        ((‖W x k‖ ^ 2 * μ k : ℝ) : ℂ) := by
      rw [mul_diagonal, conjTranspose_apply, Complex.ofReal_mul, Complex.ofReal_pow,
        ← Complex.mul_conj', starRingEnd_apply]
      ring
    rw [h', Complex.ofReal_re]
  have htr : ((D ^ q).trace).re = ∑ k, μ k ^ q := by
    have h := gaussTrace_trace_diag V 1 (fun x => ((μ x : ℂ)) ^ q)
    rw [Matrix.one_mul, ← hpow q, Matrix.mul_one, hV] at h
    rw [h, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_apply_eq, one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  calc ∑ x, ((Uᴴ * D * U) x x).re ^ q ≤ ∑ x, ∑ k, ‖W x k‖ ^ 2 * μ k ^ q := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hdiag x]
        exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _
          (fun k _ => sq_nonneg _) (hrow x) (fun k _ => hμ k) q
    _ = ∑ k, μ k ^ q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, hcol, one_mul]

/-- `Tr B^{2q}` of a Hermitian matrix is the sum of the powers of the eigenvalues. -/
private lemma gaussTrace_re_pow {U B : Matrix n n ℂ} {d : n → ℝ} (hU : Uᴴ * U = 1)
    (hpow : ∀ k : ℕ, B ^ k = U * diagonal (fun x => ((d x : ℂ)) ^ k) * Uᴴ) (k : ℕ) :
    ((B ^ k).trace).re = ∑ x, d x ^ k := by
  have h := gaussTrace_trace_diag U 1 (fun x => ((d x : ℂ)) ^ k)
  rw [Matrix.one_mul, ← hpow k, Matrix.mul_one, hU] at h
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [one_apply_eq, one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Hölder's inequality `Tr (D B^{2q-2}) ≤ (Tr D^q)^{1/q} (Tr B^{2q})^{1-1/q}`. -/
private lemma gaussTrace_holder {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian)
    {B : Matrix n n ℂ} (hB : B.IsHermitian) {q : ℕ} (hq : 2 ≤ q) :
    (((∑ i, A i * A i) * B ^ (2 * q - 2)).trace).re ≤
      ((((∑ i, A i * A i) ^ q).trace).re) ^ (1 / (q : ℝ)) *
        (((B ^ (2 * q)).trace).re) ^ (1 - 1 / (q : ℝ)) := by
  obtain ⟨U, d, hU, hU', hpow⟩ := gaussTrace_diag hB
  set c : n → ℝ := fun x => ((Uᴴ * (∑ i, A i * A i) * U) x x).re with hc
  have hc0 : ∀ x, 0 ≤ c x := by
    intro x
    simp only [hc]
    rw [gaussTrace_sq_diag hA hU', Complex.ofReal_re]
    positivity
  have hlhs : (((∑ i, A i * A i) * B ^ (2 * q - 2)).trace).re =
      ∑ x, c x * (d x ^ 2) ^ (q - 1) := by
    rw [hpow, gaussTrace_trace_diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, ← pow_mul,
      show 2 * (q - 1) = 2 * q - 2 by omega]
  have hrhs : ((B ^ (2 * q)).trace).re = ∑ x, (d x ^ 2) ^ q := by
    rw [gaussTrace_re_pow hU hpow]
    exact Finset.sum_congr rfl fun x _ => by rw [pow_mul]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1' : (q : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < q - 1 := by linarith
    exact this.ne'
  have hconj : Real.HolderConjugate (q : ℝ) (Real.conjExponent q) :=
    Real.HolderConjugate.conjExponent hq1
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := c)
    (g := fun x => (d x ^ 2) ^ (q - 1)) hconj (fun x _ => hc0 x) (fun x _ => by positivity)
  have h1 : ∑ x, c x ^ (q : ℝ) = ∑ x, c x ^ q :=
    Finset.sum_congr rfl fun x _ => Real.rpow_natCast _ _
  have h2 : ∑ x, ((d x ^ 2) ^ (q - 1)) ^ Real.conjExponent q = ∑ x, (d x ^ 2) ^ q := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_natCast (d x ^ 2) (q - 1), ← Real.rpow_mul (sq_nonneg _),
      ← Real.rpow_natCast (d x ^ 2) q]
    congr 1
    rw [Real.conjExponent, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    field_simp
  have h3 : 1 / Real.conjExponent q = 1 - 1 / (q : ℝ) := by
    rw [Real.conjExponent]
    field_simp
  rw [h1, h2, h3] at hH
  rw [hlhs, hrhs]
  refine hH.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (Finset.sum_nonneg fun x _ => by positivity) _))
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => pow_nonneg (hc0 x) _)
    (gaussTrace_jensen hA hU hU' q) (by positivity)

/-- (21.9) [eq:lintrace] solved for the moment, with `D = Σ_j A_j²`. -/
theorem gaussMat_trace_le {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian) {q : ℕ}
    (hq : 1 ≤ q) : ∫ g, ((gaussMat A g ^ (2 * q)).trace).re ∂stdGauss ι ≤
      (2 * q - 1 : ℝ) ^ q * (((∑ i, A i * A i) ^ q).trace).re := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hBh : ∀ g : ι → ℝ, (gaussMat A g).IsHermitian := by
    intro g
    change (gaussMat A g)ᴴ = gaussMat A g
    rw [gaussMat, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, (hA i).eq, Complex.star_def, Complex.conj_ofReal]
  set D : Matrix n n ℂ := ∑ i, A i * A i with hD
  obtain ⟨hint, heq⟩ := gaussMat_parts A hq
  set X : (ι → ℝ) → ℝ := fun g => ((gaussMat A g ^ (2 * q)).trace).re with hX
  set G : (ι → ℝ) → ℝ := fun g => ((D * gaussMat A g ^ (2 * q - 2)).trace).re with hG
  set T : ℝ := ((D ^ q).trace).re with hT
  have hX0 : ∀ g, 0 ≤ X g := by
    intro g
    obtain ⟨U, d, hU, -, hpow⟩ := gaussTrace_diag (hBh g)
    simp only [hX]
    rw [gaussTrace_re_pow hU hpow]
    exact Finset.sum_nonneg fun x _ => by rw [pow_mul]; positivity
  have hT0 : 0 ≤ T := by
    obtain ⟨V, -, hV, hV', -⟩ := gaussTrace_diag (isHermitian_one (n := n) (α := ℂ))
    refine le_trans (Finset.sum_nonneg fun x _ => pow_nonneg ?_ q) (gaussTrace_jensen hA hV hV' q)
    rw [gaussTrace_sq_diag hA hV', Complex.ofReal_re]
    positivity
  have hGint : Integrable G (stdGauss ι) := by
    simpa [hG] using gaussTrace_integrable A D 1 (2 * q - 2) 0
  have hpint : ∀ i p, Integrable
      (fun g => ((A i * gaussMat A g ^ p * A i * gaussMat A g ^ (2 * q - 2 - p)).trace).re)
      (stdGauss ι) := fun i p => gaussTrace_integrable A (A i) (A i) p (2 * q - 2 - p)
  have h2q : (0 : ℝ) ≤ 2 * q - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  -- integration by parts and the arithmetic and geometric means
  have hstep : ∫ g, X g ∂stdGauss ι ≤ (2 * q - 1 : ℝ) * ∫ g, G g ∂stdGauss ι := by
    have hcard : ((Finset.range (2 * q - 1)).card : ℝ) = 2 * q - 1 := by
      rw [Finset.card_range, Nat.cast_sub (by omega : 1 ≤ 2 * q)]
      push_cast
      ring
    rw [heq, Finset.sum_comm, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := Finset.mem_range.mp hp
    rw [← integral_finsetSum _ fun i _ => hpint i p]
    refine integral_mono (integrable_finsetSum _ fun i _ => hpint i p) hGint fun g => ?_
    have h := trace_pair_le hA (hBh g) (m := q - 1) (p := p) (by omega)
    rwa [show 2 * (q - 1) = 2 * q - 2 by omega] at h
  rcases hq.eq_or_lt with rfl | hq2
  · have hGT : ∀ g, G g = T := by
      intro g
      simp only [hG, hT, show 2 * 1 - 2 = 0 by omega, pow_zero, Matrix.mul_one, pow_one]
    rw [integral_congr_ae (ae_of_all _ hGT), integral_const, probReal_univ, one_smul] at hstep
    simpa using hstep
  set θ : ℝ := 1 - 1 / (q : ℝ) with hθ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hθ0 : 0 ≤ θ := by
    have h1 : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq0]
      exact_mod_cast hq
    linarith
  have hθ1 : θ ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  have hXθ : Integrable (fun g => X g ^ θ) (stdGauss ι) := by
    refine ((integrable_const (1 : ℝ)).add hint).mono'
      ((gaussTrace_continuous A).pow (2 * q) |>.matrix_trace |> Complex.continuous_re.comp
        |>.rpow_const fun _ => Or.inr hθ0).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    have h0 := hX0 g
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    change X g ^ θ ≤ 1 + X g
    rcases le_total (X g) 1 with h | h
    · exact (Real.rpow_le_one h0 h hθ0).trans (le_add_of_nonneg_right h0)
    · exact (Real.rpow_le_self_of_one_le h hθ1).trans (le_add_of_nonneg_left zero_le_one)
  have hjen : ∫ g, X g ^ θ ∂stdGauss ι ≤ (∫ g, X g ∂stdGauss ι) ^ θ :=
    ConcaveOn.le_map_integral (s := Set.Ici (0 : ℝ)) (g := fun t : ℝ => t ^ θ) (f := X)
      (Real.concaveOn_rpow hθ0 hθ1)
      (continuousOn_id.rpow_const fun _ _ => Or.inr hθ0) isClosed_Ici
      (ae_of_all _ fun g => hX0 g) hint hXθ
  have hG_le : ∫ g, G g ∂stdGauss ι ≤ T ^ (1 / (q : ℝ)) * (∫ g, X g ∂stdGauss ι) ^ θ := by
    calc ∫ g, G g ∂stdGauss ι ≤ ∫ g, T ^ (1 / (q : ℝ)) * X g ^ θ ∂stdGauss ι :=
          integral_mono hGint (hXθ.const_mul _) fun g => gaussTrace_holder hA (hBh g) hq2
      _ = T ^ (1 / (q : ℝ)) * ∫ g, X g ^ θ ∂stdGauss ι := integral_const_mul _ _
      _ ≤ T ^ (1 / (q : ℝ)) * (∫ g, X g ∂stdGauss ι) ^ θ :=
          mul_le_mul_of_nonneg_left hjen (Real.rpow_nonneg hT0 _)
  set M : ℝ := ∫ g, X g ∂stdGauss ι with hM
  have hM0 : 0 ≤ M := integral_nonneg hX0
  rcases hM0.eq_or_lt with h0 | hMpos
  · rw [← h0]
    exact mul_nonneg (pow_nonneg h2q q) hT0
  have hbound : M ≤ ((2 * q - 1 : ℝ) * T ^ (1 / (q : ℝ))) * M ^ θ := by
    rw [mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left hG_le h2q)
  have hsplit : M ^ (1 / (q : ℝ)) * M ^ θ = M := by
    rw [← Real.rpow_add hMpos, show 1 / (q : ℝ) + θ = 1 by rw [hθ]; ring, Real.rpow_one]
  have hroot : M ^ (1 / (q : ℝ)) ≤ (2 * q - 1 : ℝ) * T ^ (1 / (q : ℝ)) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hMpos θ)
    rw [hsplit]
    exact hbound
  have hpow : ∀ t : ℝ, 0 ≤ t → (t ^ (1 / (q : ℝ))) ^ q = t := by
    intro t ht
    rw [one_div]
    exact Real.rpow_inv_natCast_pow ht (by omega)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hM0 _) hroot q
  rwa [mul_pow, hpow M hM0, hpow T hT0] at h

/-! ### The form of a Hermitian matrix, used after (21.9) [eq:lintrace] -/

/-- The form of a Hermitian matrix against its even trace, used after (21.9) [eq:lintrace]. -/
theorem form_pow_le_trace {B : Matrix n n ℂ} (hB : B.IsHermitian) {q : ℕ} (hq : 1 ≤ q)
    (f g : n → ℂ) : ‖star f ⬝ᵥ B.mulVec g‖ ^ (2 * q) ≤
      ((B ^ (2 * q)).trace).re * ((∑ i, ‖f i‖ ^ 2) ^ q * (∑ i, ‖g i‖ ^ 2) ^ q) := by
  obtain ⟨U, d, hU, hU', hpow⟩ := gaussTrace_diag hB
  rw [gaussTrace_re_pow hU hpow]
  set F : ℝ := ∑ i, ‖f i‖ ^ 2 with hF
  set G : ℝ := ∑ i, ‖g i‖ ^ 2 with hG
  have hS : 0 ≤ ∑ x, d x ^ (2 * q) :=
    Finset.sum_nonneg fun x _ => by rw [pow_mul]; positivity
  cases isEmpty_or_nonempty n
  · have h0 : star f ⬝ᵥ B.mulVec g = 0 := by simp [dotProduct]
    rw [h0, norm_zero, zero_pow (by omega)]
    positivity
  -- unitary invariance of the sum of squares
  have hnorm : ∀ v : n → ℂ, ∑ x, ‖(Uᴴ *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
    intro v
    have hsq : ∀ w : n → ℂ, star w ⬝ᵥ w = ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' _
    have h : star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hU',
        one_mulVec]
    rw [hsq, hsq] at h
    exact_mod_cast h
  set f' : n → ℂ := Uᴴ *ᵥ f with hf'
  set g' : n → ℂ := Uᴴ *ᵥ g with hg'
  have hform : star f ⬝ᵥ B.mulVec g = ∑ x, star (f' x) * ((d x : ℂ) * g' x) := by
    have hB1 : B = U * diagonal (fun x => (d x : ℂ)) * Uᴴ := by
      simpa only [pow_one] using hpow 1
    have h : star f ⬝ᵥ B.mulVec g = star f' ⬝ᵥ (diagonal (fun x => (d x : ℂ)) *ᵥ g') := by
      conv_lhs => rw [hB1]
      rw [hf', hg', star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
        mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [h]
    exact Finset.sum_congr rfl fun x _ => by rw [mulVec_diagonal, Pi.star_apply]
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => |d x|
  set P : ℝ := ∑ x, ‖f' x‖ * ‖g' x‖ with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : ‖star f ⬝ᵥ B.mulVec g‖ ≤ |d x₀| * P := by
    rw [hform, hP, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hx₀ x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hCS : P ^ 2 ≤ F * G := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖f' x‖) fun x => ‖g' x‖
    rwa [hnorm f, hnorm g] at h
  have hmax : |d x₀| ^ (2 * q) ≤ ∑ x, d x ^ (2 * q) := by
    rw [(even_two_mul q).pow_abs]
    exact Finset.single_le_sum (f := fun x => d x ^ (2 * q))
      (fun x _ => by rw [pow_mul]; positivity) (Finset.mem_univ x₀)
  calc ‖star f ⬝ᵥ B.mulVec g‖ ^ (2 * q) ≤ (|d x₀| * P) ^ (2 * q) :=
        pow_le_pow_left₀ (norm_nonneg _) hle _
    _ = |d x₀| ^ (2 * q) * (P ^ 2) ^ q := by rw [mul_pow, pow_mul P]
    _ ≤ (∑ x, d x ^ (2 * q)) * (F * G) ^ q :=
        mul_le_mul hmax (pow_le_pow_left₀ (sq_nonneg _) hCS q) (by positivity) hS
    _ = (∑ x, d x ^ (2 * q)) * (F ^ q * G ^ q) := by rw [mul_pow]

end AndersonEdge.Annular
