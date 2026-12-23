module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The multiaffine Gram bound and the path cofactor, §39.2.4

The mean of the squared modulus of a polynomial affine in each variable over a cube dominates
each squared coefficient, and the coefficient of the off-path monomial in the Cramer numerator
along an induced path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

section Helpers

open MvPolynomial

/-- Integration over a cube of dimension `m + 1` splits into the integral over the last
`m` coordinates of the integral over the first coordinate. -/
private lemma lintegral_cube_succ (m : ℕ) (a : Fin (m + 1) → ℝ) (h : ℝ)
    (F : (Fin (m + 1) → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun i => volume.restrict (Set.Icc (a i - h / 2) (a i + h / 2))) =
      ∫⁻ y, ∫⁻ t, F (Fin.cons t y) ∂(volume.restrict (Set.Icc (a 0 - h / 2) (a 0 + h / 2)))
        ∂(Measure.pi fun j : Fin m => volume.restrict
          (Set.Icc (a j.succ - h / 2) (a j.succ + h / 2))) := by
  set ν : Fin (m + 1) → Measure ℝ := fun i => volume.restrict (Set.Icc (a i - h / 2) (a i + h / 2))
    with hν
  have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) => ℝ) ν 0
  have e1 : ∫⁻ x, F x ∂(Measure.pi ν) =
      ∫⁻ z, F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm z)
        ∂((ν 0).prod (Measure.pi fun j => ν ((0 : Fin (m + 1)).succAbove j))) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp
  rw [e1, lintegral_prod_symm]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero', hν]
  · exact (hF.comp (MeasurableEquiv.measurable _)).aemeasurable

/-- The one-variable Gram bound for a real affine function `p + q t` on an interval of side
`h` about `a`. -/
private lemma gram_real_one (p q a C₁ h : ℝ) (hh : 0 < h) (ha : |a| ≤ C₁) :
    h * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2))) * (p ^ 2 + q ^ 2) ≤
      ∫ t in Set.Icc (a - h / 2) (a + h / 2), (p + q * t) ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (a - h / 2) (a + h / 2),
      HasDerivAt (fun t : ℝ => p ^ 2 * t + p * q * t ^ 2 + q ^ 2 * t ^ 3 / 3)
        ((p + q * t) ^ 2) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).const_mul (p ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul (p * q)) |>.add
      (((hasDerivAt_pow 3 t).const_mul (q ^ 2)).div_const 3)
    refine HasDerivAt.congr_deriv
      (f := fun t : ℝ => p ^ 2 * t + p * q * t ^ 2 + q ^ 2 * t ^ 3 / 3) h1 ?_
    simp
    ring
  have hint : ∫ t in Set.Icc (a - h / 2) (a + h / 2), (p + q * t) ^ 2 =
      h * (p ^ 2 + 2 * a * p * q + (a ^ 2 + h ^ 2 / 12) * q ^ 2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [hint]
  set s : ℝ := h ^ 2 / 12 with hs
  set D : ℝ := 1 + C₁ ^ 2 + h ^ 2 with hD
  have hDpos : 0 < D := by positivity
  set l : ℝ := h ^ 2 / (12 * D) with hl
  have hlD : l * D = s := by
    rw [hl, hs]; field_simp
  have hl0 : 0 ≤ l := by positivity
  have ha2 : a ^ 2 ≤ C₁ ^ 2 := by
    have := sq_abs a
    nlinarith [abs_nonneg a]
  have hspos : 0 < s := by positivity
  have hl1 : l < 1 := by
    by_contra hcon
    have hcon' : 1 ≤ l := not_lt.1 hcon
    nlinarith [sq_nonneg C₁, sq_nonneg h]
  have hdet : 0 ≤ s - l * (1 + a ^ 2 + s) + l ^ 2 := by
    have : l * (1 + a ^ 2 + s) ≤ s := by
      rw [← hlD]
      apply mul_le_mul_of_nonneg_left _ hl0
      rw [hD]
      nlinarith [sq_nonneg h]
    nlinarith [sq_nonneg l]
  have key : 0 ≤ (1 - l) * p ^ 2 + 2 * a * p * q + (a ^ 2 + s - l) * q ^ 2 := by
    have e : (1 - l) * ((1 - l) * p ^ 2 + 2 * a * p * q + (a ^ 2 + s - l) * q ^ 2) =
        ((1 - l) * p + a * q) ^ 2 + (s - l * (1 + a ^ 2 + s) + l ^ 2) * q ^ 2 := by ring
    have h2 : 0 ≤ (1 - l) * ((1 - l) * p ^ 2 + 2 * a * p * q + (a ^ 2 + s - l) * q ^ 2) := by
      rw [e]; positivity
    exact nonneg_of_mul_nonneg_right h2 (by linarith)
  have : l * (p ^ 2 + q ^ 2) ≤ p ^ 2 + 2 * a * p * q + (a ^ 2 + s) * q ^ 2 := by nlinarith
  calc h * l * (p ^ 2 + q ^ 2) = h * (l * (p ^ 2 + q ^ 2)) := by ring
    _ ≤ h * (p ^ 2 + 2 * a * p * q + (a ^ 2 + s) * q ^ 2) := mul_le_mul_of_nonneg_left this hh.le

/-- The squared modulus of a complex affine function of a real variable. -/
private lemma norm_sq_affine (α β : ℂ) (t : ℝ) :
    ‖α + β * (t : ℂ)‖ ^ 2 = (α.re + β.re * t) ^ 2 + (α.im + β.im * t) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The one-variable Gram bound for a complex affine function `α + β t` on an interval of side
`h` about `a`. -/
private lemma gram_complex_one (α β : ℂ) (a C₁ h : ℝ) (hh : 0 < h) (ha : |a| ≤ C₁) :
    h * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2))) * (‖α‖ ^ 2 + ‖β‖ ^ 2) ≤
      ∫ t in Set.Icc (a - h / 2) (a + h / 2), ‖α + β * (t : ℂ)‖ ^ 2 := by
  simp_rw [norm_sq_affine]
  rw [integral_add (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (by fun_prop))]
  have h1 := gram_real_one α.re β.re a C₁ h hh ha
  have h2 := gram_real_one α.im β.im a C₁ h hh ha
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith

/-- A polynomial affine in each variable has no coefficient of degree at least two in its first
variable. -/
private lemma finSucc_coeff_eq_zero (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ)
    (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1) (i : ℕ) (hi : 2 ≤ i) :
    (finSuccEquiv ℂ m P).coeff i = 0 := by
  ext ν
  rw [finSuccEquiv_coeff_coeff]
  by_contra hne
  have hmem : Finsupp.cons i ν ∈ P.support := mem_support_iff.2 (by simpa using hne)
  have := hP _ hmem 0
  simp at this
  omega

/-- Each coefficient of the first-variable expansion of a polynomial affine in each variable is
itself affine in each variable. -/
private lemma finSucc_coeff_affine (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ)
    (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1) (e : ℕ) :
    ∀ ν ∈ ((finSuccEquiv ℂ m P).coeff e).support, ∀ j, ν j ≤ 1 := by
  intro ν hν j
  have hmem : Finsupp.cons e ν ∈ P.support := by
    rw [mem_support_iff] at hν ⊢
    rwa [← finSuccEquiv_coeff_coeff]
  have := hP _ hmem j.succ
  simpa using this

/-- Evaluation of a polynomial affine in each variable, split along the first variable. -/
private lemma eval_split (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ)
    (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1) (t : ℝ) (y : Fin m → ℝ) :
    eval (fun i => ((Fin.cons t y : Fin (m + 1) → ℝ) i : ℂ)) P =
      eval (fun j => (y j : ℂ)) ((finSuccEquiv ℂ m P).coeff 0) +
      eval (fun j => (y j : ℂ)) ((finSuccEquiv ℂ m P).coeff 1) * (t : ℂ) := by
  have h1 : (fun i => ((Fin.cons t y : Fin (m + 1) → ℝ) i : ℂ)) =
      (Fin.cons (t : ℂ) (fun j => (y j : ℂ)) : Fin (m + 1) → ℂ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h1, eval_eq_eval_mv_eval']
  have hdeg : (Polynomial.map (eval fun j => (y j : ℂ)) (finSuccEquiv ℂ m P)).natDegree < 2 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_map_le) ?_
    have : (finSuccEquiv ℂ m P).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      exact finSucc_coeff_eq_zero m P hP N (by omega)
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  simp [Finset.sum_range_succ, Polynomial.coeff_map]

/-- The Gram bound in lower-integral form, by induction on the number of variables. -/
private lemma gram_induct (h C₁ : ℝ) (hh : 0 < h) : ∀ (m : ℕ) (P : MvPolynomial (Fin m) ℂ),
    (∀ μ ∈ P.support, ∀ i, μ i ≤ 1) → ∀ (a : Fin m → ℝ), (∀ i, |a i| ≤ C₁) →
    ∀ μ : Fin m →₀ ℕ,
    ENNReal.ofReal ((h * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2)))) ^ m * ‖P.coeff μ‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖eval (fun i => (x i : ℂ)) P‖ ^ 2)
        ∂(Measure.pi fun i => volume.restrict (Set.Icc (a i - h / 2) (a i + h / 2))) := by
  intro m
  induction m with
  | zero =>
    intro P _ a _ μ
    rw [Measure.pi_of_empty, lintegral_dirac]
    have hP0 : P = C (P.coeff 0) := eq_C_of_isEmpty P
    have hμ : μ = 0 := Subsingleton.elim _ _
    subst hμ
    conv_rhs => rw [hP0]
    simp
  | succ m ih =>
    intro P hP a ha μ
    set L : ℝ := h * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2))) with hL
    have hL0 : 0 ≤ L := by positivity
    set q := finSuccEquiv ℂ m P with hq
    have hcont : ∀ (k : ℕ) (R : MvPolynomial (Fin k) ℂ),
        Continuous fun x : Fin k → ℝ => ‖eval (fun i => (x i : ℂ)) R‖ ^ 2 := by
      intro k R
      exact ((MvPolynomial.continuous_eval R).comp
        (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))).norm.pow 2
    have hmeas : ∀ (k : ℕ) (R : MvPolynomial (Fin k) ℂ),
        Measurable fun x : Fin k → ℝ => ENNReal.ofReal (‖eval (fun i => (x i : ℂ)) R‖ ^ 2) :=
      fun k R => ENNReal.measurable_ofReal.comp (hcont k R).measurable
    rw [lintegral_cube_succ m a h _ (hmeas (m + 1) P)]
    have hinner : ∀ (y : Fin m → ℝ) (e : ℕ), e ≤ 1 →
        ENNReal.ofReal L * ENNReal.ofReal (‖eval (fun j => (y j : ℂ)) (q.coeff e)‖ ^ 2) ≤
          ∫⁻ t, ENNReal.ofReal (‖eval (fun i => ((Fin.cons t y : Fin (m + 1) → ℝ) i : ℂ)) P‖ ^ 2)
            ∂(volume.restrict (Set.Icc (a 0 - h / 2) (a 0 + h / 2))) := by
      intro y e he
      set α := eval (fun j => (y j : ℂ)) (q.coeff 0) with hα
      set β := eval (fun j => (y j : ℂ)) (q.coeff 1) with hβ
      have hcongr : ∀ t : ℝ, ENNReal.ofReal
          (‖eval (fun i => ((Fin.cons t y : Fin (m + 1) → ℝ) i : ℂ)) P‖ ^ 2) =
          ENNReal.ofReal (‖α + β * (t : ℂ)‖ ^ 2) := fun t => by rw [eval_split m P hP t y]
      simp_rw [hcongr]
      have hI : MeasureTheory.Integrable (fun t : ℝ => ‖α + β * (t : ℂ)‖ ^ 2)
          (volume.restrict (Set.Icc (a 0 - h / 2) (a 0 + h / 2))) :=
        Continuous.integrableOn_Icc (by fun_prop)
      rw [← ofReal_integral_eq_lintegral_ofReal hI
          (Filter.Eventually.of_forall fun t => by positivity), ← ENNReal.ofReal_mul hL0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := gram_complex_one α β (a 0) C₁ h hh (ha 0)
      have h2 : ‖eval (fun j => (y j : ℂ)) (q.coeff e)‖ ^ 2 ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
        interval_cases e
        · have := sq_nonneg ‖β‖
          simp only [hα]
          linarith
        · have := sq_nonneg ‖α‖
          simp only [hβ]
          linarith
      calc L * ‖eval (fun j => (y j : ℂ)) (q.coeff e)‖ ^ 2 ≤ L * (‖α‖ ^ 2 + ‖β‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hL0
        _ ≤ _ := h1
    by_cases hμ0 : μ 0 ≤ 1
    · have hμ : μ = Finsupp.cons (μ 0) μ.tail := (Finsupp.cons_tail μ).symm
      have hcoef : P.coeff μ = ((q.coeff (μ 0))).coeff μ.tail := by
        rw [hq, finSuccEquiv_coeff_coeff, ← hμ]
      have ih' := ih (q.coeff (μ 0)) (finSucc_coeff_affine m P hP (μ 0)) (fun j => a j.succ)
        (fun j => ha j.succ) μ.tail
      calc ENNReal.ofReal (L ^ (m + 1) * ‖P.coeff μ‖ ^ 2)
          = ENNReal.ofReal L * ENNReal.ofReal (L ^ m * ‖(q.coeff (μ 0)).coeff μ.tail‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul hL0, hcoef]
            congr 1
            ring
        _ ≤ ENNReal.ofReal L * ∫⁻ y, ENNReal.ofReal
              (‖eval (fun j => (y j : ℂ)) (q.coeff (μ 0))‖ ^ 2)
              ∂(Measure.pi fun j : Fin m => volume.restrict
                (Set.Icc (a j.succ - h / 2) (a j.succ + h / 2))) := mul_le_mul_right ih' _
        _ = ∫⁻ y, ENNReal.ofReal L * ENNReal.ofReal
              (‖eval (fun j => (y j : ℂ)) (q.coeff (μ 0))‖ ^ 2) ∂(Measure.pi fun j : Fin m =>
                volume.restrict (Set.Icc (a j.succ - h / 2) (a j.succ + h / 2))) :=
            (lintegral_const_mul _ (hmeas m _)).symm
        _ ≤ _ := lintegral_mono fun y => hinner y (μ 0) hμ0
    · have : P.coeff μ = 0 := by
        by_contra hne
        exact hμ0 (hP μ (mem_support_iff.2 hne) 0)
      rw [this]
      simp
end Helpers

/-- The Gram bound of §39.2.4: for a polynomial affine in each variable and a cube
of side `h` about a point with coordinates at most `C₁`, the mean of `|P|²` dominates
`(h²/(12(1 + C₁² + h²)))^m` times every squared coefficient. -/
theorem multiaffine_gram (m : ℕ) (P : MvPolynomial (Fin m) ℂ)
    (hP : ∀ μ ∈ P.support, ∀ i, μ i ≤ 1) (a : Fin m → ℝ) (C₁ h : ℝ) (hh : 0 < h)
    (ha : ∀ i, |a i| ≤ C₁) (μ : Fin m →₀ ℕ) :
    h ^ m * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2))) ^ m * ‖P.coeff μ‖ ^ 2 ≤
      ∫ x in Set.pi Set.univ (fun i => Set.Icc (a i - h / 2) (a i + h / 2)),
        ‖MvPolynomial.eval (fun i => (x i : ℂ)) P‖ ^ 2 := by
  have hmain := gram_induct h C₁ hh m P hP a ha μ
  set ν : Measure (Fin m → ℝ) :=
    Measure.pi fun i => volume.restrict (Set.Icc (a i - h / 2) (a i + h / 2)) with hν
  have hrestrict : (volume : Measure (Fin m → ℝ)).restrict
      (Set.pi Set.univ (fun i => Set.Icc (a i - h / 2) (a i + h / 2))) = ν := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hcont : Continuous fun x : Fin m → ℝ => ‖MvPolynomial.eval (fun i => (x i : ℂ)) P‖ ^ 2 :=
    ((MvPolynomial.continuous_eval P).comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))).norm.pow 2
  have hint : Integrable
      (fun x : Fin m → ℝ => ‖MvPolynomial.eval (fun i => (x i : ℂ)) P‖ ^ 2) ν := by
    rw [← hrestrict]
    exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun i => isCompact_Icc)
  rw [hrestrict]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => by positivity)] at hmain
  rw [ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => by positivity)] at hmain
  calc h ^ m * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2))) ^ m * ‖P.coeff μ‖ ^ 2
      = (h * (h ^ 2 / (12 * (1 + C₁ ^ 2 + h ^ 2)))) ^ m * ‖P.coeff μ‖ ^ 2 := by rw [mul_pow]
    _ ≤ _ := hmain

section Helpers

open MvPolynomial

/-- The value at `j` of the sum of the unit vectors at the points of a finite set. -/
private lemma sumsingle_apply {ι : Type*} [DecidableEq ι] (U : Finset ι) (j : ι) :
    (∑ i ∈ U, Finsupp.single i (1 : ℕ)) j = if j ∈ U then 1 else 0 := by
  rw [← Finsupp.applyAddHom_apply, map_sum]
  simp [Finsupp.single_apply]

/-- The sum of the unit vectors at the points of a finite set determines the set. -/
private lemma sumsingle_inj {ι : Type*} (U T : Finset ι)
    (h : (∑ i ∈ U, Finsupp.single i (1 : ℕ)) = ∑ i ∈ T, Finsupp.single i 1) : U = T := by
  classical
  ext j
  have := congrArg (fun f : ι →₀ ℕ => f j) h
  simp only [sumsingle_apply] at this
  by_cases hU : j ∈ U <;> by_cases hT : j ∈ T <;> simp_all

/-- The coefficient of the monomial on a set `T` of sites in the determinant of a constant
matrix plus a diagonal of variables with the variable at `o` removed is the determinant of the
constant matrix with the columns on `T` replaced by unit columns. -/
private lemma coeff_det_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (o : ι)
    (T : Finset ι) (hoT : o ∉ T) :
    ((B.map MvPolynomial.C + Matrix.diagonal
        (fun c : ι => if c = o then 0 else (MvPolynomial.X c : MvPolynomial ι ℂ))).det).coeff
        (∑ i ∈ T, Finsupp.single i 1) =
      (Matrix.of fun r c => if c ∈ T then (if r = c then (1 : ℂ) else 0) else B r c).det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint : ((↑(↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial ι ℂ)) =
      MvPolynomial.C ((↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ)) := by simp
  rw [hint, MvPolynomial.coeff_C_mul]
  congr 1
  have h1 : ∀ c, ((B.map MvPolynomial.C + Matrix.diagonal
        (fun c : ι => if c = o then 0 else (MvPolynomial.X c : MvPolynomial ι ℂ)) :
          Matrix ι ι (MvPolynomial ι ℂ)) (σ c) c) =
      (if σ c = c ∧ c ≠ o then MvPolynomial.X c else 0) + MvPolynomial.C (B (σ c) c) := by
    intro c
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : σ c = c
    · by_cases hc : c = o <;> simp [h, hc, add_comm]
    · simp [h, add_comm]
  simp_rw [h1]
  rw [Finset.prod_add, MvPolynomial.coeff_sum]
  have h2 : ∀ U ∈ (Finset.univ : Finset ι).powerset,
      (((∏ i ∈ U, if σ i = i ∧ i ≠ o then (MvPolynomial.X i : MvPolynomial ι ℂ) else 0) *
        ∏ i ∈ Finset.univ \ U, MvPolynomial.C (B (σ i) i)).coeff (∑ i ∈ T, Finsupp.single i 1)) =
      if U = T then (∏ i ∈ Finset.univ \ T, B (σ i) i) * (if ∀ i ∈ T, σ i = i then 1 else 0)
        else 0 := by
    intro U _
    rw [Finset.prod_ite_zero, ← map_prod, mul_comm, MvPolynomial.coeff_C_mul]
    have hX : ∀ V : Finset ι, (∏ i ∈ V, (MvPolynomial.X i : MvPolynomial ι ℂ)) =
        MvPolynomial.monomial (∑ i ∈ V, Finsupp.single i 1) 1 := by
      intro V
      rw [MvPolynomial.monomial_sum_one]
      rfl
    by_cases hUT : U = T
    · subst hUT
      have hcond : (∀ i ∈ U, σ i = i ∧ i ≠ o) ↔ ∀ i ∈ U, σ i = i :=
        ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, fun hio => hoT (hio ▸ hi)⟩⟩
      by_cases hc : ∀ i ∈ U, σ i = i
      · have hc' := hcond.2 hc
        simp only [eq_true hc, eq_true hc', hX, MvPolynomial.coeff_monomial, ↓reduceIte, mul_one]
      · have hc' : ¬ ∀ i ∈ U, σ i = i ∧ i ≠ o := fun h => hc (hcond.1 h)
        simp [hc, hc']
    · simp only [hUT, ↓reduceIte]
      by_cases hc : ∀ i ∈ U, σ i = i ∧ i ≠ o
      · simp only [eq_true hc, hX, MvPolynomial.coeff_monomial, ↓reduceIte]
        have : (∑ i ∈ U, Finsupp.single i (1 : ℕ)) ≠ ∑ i ∈ T, Finsupp.single i 1 :=
          fun h => hUT (sumsingle_inj _ _ h)
        simp only [this, ↓reduceIte, mul_zero]
      · simp [hc]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' (Finset.univ.powerset) T]
  have hmem : T ∈ (Finset.univ : Finset ι).powerset :=
    Finset.mem_powerset.2 (Finset.subset_univ T)
  simp only [Matrix.of_apply, hmem, ↓reduceIte]
  rw [Finset.prod_ite, Finset.prod_ite_zero (p := fun x => σ x = x) (f := fun _ => (1 : ℂ))]
  have e1 : (Finset.univ.filter fun x => x ∈ T) = T := by ext; simp
  have e2 : (Finset.univ.filter fun x => ¬ x ∈ T) = Finset.univ \ T := by ext; simp
  simp only [e1, e2, Finset.prod_const_one]
  ring

/-- The determinant of a matrix with unit columns on the sites satisfying `p` is the determinant
of the block on the remaining sites. -/
private lemma det_unit_cols {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (p : ι → Prop) [DecidablePred p] :
    (Matrix.of fun r c => if p c then (if r = c then (1 : ℂ) else 0) else B r c).det =
      (Matrix.of fun r c : {x : ι // ¬ p x} => B r c).det := by
  rw [Matrix.twoBlockTriangular_det _ p]
  · have h1 : (Matrix.of fun r c => if p c then (if r = c then (1 : ℂ) else 0) else B r c
        ).toSquareBlockProp p = 1 := by
      ext i j
      simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.of_apply, Matrix.one_apply]
      have hj : p j := j.property
      simp only [hj, ↓reduceIte, Subtype.ext_iff]
    rw [h1, Matrix.det_one, one_mul]
    congr 1
    ext i j
    have hj : ¬ p j := j.property
    simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.of_apply, hj, ↓reduceIte]
  · intro i hi j hj
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [hj, this]

/-- The determinant of a matrix on `Fin (n + 1)` whose first column vanishes before the last
entry, with unit entries on the sub- and superdiagonal and zeros elsewhere off the first column and
the diagonal, is `(-1) ^ n` times the last entry of the first column. -/
private lemma det_path_matrix (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h0 : ∀ k : Fin (n + 1), (k : ℕ) < n → K k 0 = 0)
    (hadj : ∀ k l : Fin (n + 1), l ≠ 0 → k ≠ l →
      K k l = if (k : ℕ) + 1 = l ∨ (l : ℕ) + 1 = k then 1 else 0) :
    K.det = (-1) ^ n * K (Fin.last n) 0 := by
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last n)]
  · have hL : (K.submatrix (Fin.last n).succAbove Fin.succ).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · refine Finset.prod_eq_one fun k _ => ?_
        rw [Fin.succAbove_last]
        simp only [Matrix.submatrix_apply]
        rw [hadj _ _ (Fin.succ_ne_zero k)]
        · simp
        · intro h
          have := congrArg Fin.val h
          simp at this
      · intro k l hkl
        rw [Fin.succAbove_last]
        simp only [Matrix.submatrix_apply]
        have hkl' : (k : ℕ) < l := hkl
        rw [hadj _ _ (Fin.succ_ne_zero l)]
        · have h1 : ¬ ((k : ℕ) + 1 = (l : ℕ) + 1 ∨ (l : ℕ) + 1 + 1 = (k : ℕ)) := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h1, ↓reduceIte]
        · intro h
          have := congrArg Fin.val h
          simp at this
          omega
    rw [hL, Fin.val_last]
    ring
  · intro k _ hk
    have : (k : ℕ) < n := by
      have := k.isLt
      have h2 : (k : ℕ) ≠ n := fun h => hk (Fin.ext (by simpa using h))
      omega
    rw [h0 k this]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

end Helpers

/-- The path coefficient of §39.2.4: along an induced path with unit hoppings from
`o` to `j` and a source vanishing on the path before `j`, the coefficient of the monomial on all
sites off the path in the Cramer numerator of `v_o` has modulus `|b_j|`. -/
theorem path_cofactor {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (b : ι → ℂ)
    (n : ℕ) (path : Fin (n + 1) → ι) (hinj : Function.Injective path)
    (hadj : ∀ k l : Fin (n + 1), k ≠ l →
      A (path k) (path l) = if (k : ℕ) + 1 = l ∨ (l : ℕ) + 1 = k then 1 else 0)
    (hb : ∀ k : Fin (n + 1), (k : ℕ) < n → b (path k) = 0) :
    ‖((Matrix.updateCol (A.map MvPolynomial.C + Matrix.diagonal MvPolynomial.X) (path 0)
          (fun i => MvPolynomial.C (b i))).det).coeff
        (∑ i ∈ Finset.univ \ Finset.univ.image path, Finsupp.single i 1)‖ =
      ‖b (path (Fin.last n))‖ := by
  classical
  set o := path 0 with ho
  set T : Finset ι := Finset.univ \ Finset.univ.image path with hT
  have hoT : o ∉ T := by
    simp [hT, ho]
  have hM : Matrix.updateCol (A.map MvPolynomial.C + Matrix.diagonal MvPolynomial.X) o
      (fun i => MvPolynomial.C (b i)) =
      (Matrix.updateCol A o b).map MvPolynomial.C + Matrix.diagonal
        (fun c : ι => if c = o then 0 else (MvPolynomial.X c : MvPolynomial ι ℂ)) := by
    refine Matrix.ext fun r c => ?_
    simp only [Matrix.updateCol_apply, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hc : c = o
    · by_cases hr : r = c <;> simp [hc, hr]
    · by_cases hr : r = c <;> simp [hc, hr]
  rw [hM, coeff_det_diag _ o T hoT, det_unit_cols _ (fun i => i ∈ T)]
  have hmem : ∀ k, ¬ (path k ∈ T) := by
    intro k
    simp [hT]
  let e : Fin (n + 1) ≃ {x : ι // ¬ x ∈ T} := Equiv.ofBijective (fun k => ⟨path k, hmem k⟩)
    ⟨fun k l h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      have : x ∈ Finset.univ.image path := by
        by_contra h
        exact hx (by simp [hT, h])
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 this
      exact ⟨k, Subtype.ext hk⟩⟩
  have he : ∀ k, ((e k : {x : ι // ¬ x ∈ T}) : ι) = path k := fun k => rfl
  rw [← Matrix.det_submatrix_equiv_self e, det_path_matrix n _ ?_ ?_]
  · simp [he, Matrix.updateCol_apply, ho]
  · intro k hk
    simp [he, Matrix.updateCol_apply, hb k hk, ho]
  · intro k l hl hkl
    have hpl : path l ≠ o := fun h => hl (hinj h)
    simp [he, Matrix.updateCol_apply, hpl, hadj k l hkl]

end Anderson2D.Sampling
