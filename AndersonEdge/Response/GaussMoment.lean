module

public import AndersonEdge.Response.Objects

/-!
# Gaussian combinations of columns

§34.2 [sub:response-2]: second moments of the outputs of a vector of independent real standard
Gaussian coefficients, and the lower tail of its squared norm.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- A real vector as a complex vector. -/
def reVec {N : ℕ} (z : Fin N → ℝ) : Fin N → ℂ := fun j => ((z j : ℝ) : ℂ)

/-- The matrix `Z` of `d₁` real standard Gaussian columns of §34.2 [sub:response-2]. -/
def gaussMat {N d₁ : ℕ} (Z : Fin N × Fin d₁ → ℝ) : Matrix (Fin N) (Fin d₁) ℝ :=
  Matrix.of fun i j => Z (i, j)

/-! ### Moments of one Gaussian variable -/

/-- The standard Gaussian law on `ℝ^ι` is a probability measure. -/
private lemma gmom_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- The powers of a centered Gaussian variable are integrable. -/
private lemma gmom_pow_int (v : NNReal) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) n).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

/-- The fourth moment of a standard Gaussian variable. -/
private lemma gmom_std_four : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun x => gaussianPDFReal 0 1 x • x ^ 4) =
      fun x => (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (y ^ (4 : ℝ) * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    funext x
    have h4 : |x| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (show Even 4 by decide).pow_abs x
    have h2 : |x| ^ (2 : ℝ) = x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, h4, h2]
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

/-- The second and fourth moments of a centered Gaussian variable of variance `v`. -/
private lemma gmom_moments (v : NNReal) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = v ∧ ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  constructor
  · have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := fun x => x)
      aemeasurable_id' integral_id_gaussianReal
    rw [variance_fun_id_gaussianReal] at h
    exact h.symm
  · have hmap : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp
    have hs : Real.sqrt v ^ 4 = (v : ℝ) ^ 2 := by
      rw [show Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow]
    rw [integral_const_mul, gmom_std_four, hs, mul_comm]

/-- The Gaussian integral of `exp (c x²)` for `c < 1/2`. -/
private lemma gmom_exp_sq {c : ℝ} (hc : c < 1 / 2) :
    ∫ x, Real.exp (c * x ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 - 2 * c))⁻¹ := by
  have hb : 0 < 1 - 2 * c := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun x => gaussianPDFReal 0 1 x • Real.exp (c * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h, integral_const_mul, integral_gaussian,
    show Real.pi / (1 / 2 - c) = 2 * Real.pi / (1 - 2 * c) by
      rw [div_eq_div_iff (by linarith) hb.ne']; ring,
    Real.sqrt_div (by positivity)]
  have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-! ### Linear forms of a Gaussian vector -/

variable {ι : Type*} [Fintype ι]

/-- The linear form `∑_i b_i z_i` is a centered Gaussian variable of variance `∑_i b_i²`. -/
private lemma gmom_law (b : ι → ℝ) :
    MeasurePreserving (fun z : ι → ℝ => ∑ i, b i * z i) (stdGauss ι)
      (gaussianReal 0 (∑ i, b i ^ 2).toNNReal) := by
  have := gmom_prob ι
  have hm : Measurable (fun z : ι → ℝ => ∑ i, b i * z i) := by fun_prop
  refine ⟨hm, ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 : ∀ z : ι → ℝ,
      Complex.exp ((t : ℂ) * ((∑ i, b i * z i : ℝ) : ℂ) * Complex.I) =
        ∏ i, Complex.exp (((t * b i : ℝ) : ℂ) * (z i : ℂ) * Complex.I) := fun z => by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ i, ∫ x, Complex.exp (((t * b i : ℝ) : ℂ) * (x : ℂ) * Complex.I)
      ∂gaussianReal 0 1 = Complex.exp (-(((t * b i : ℝ) : ℂ) ^ 2) / 2) := fun i => by
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  simp only [h1]
  rw [stdGauss, integral_fintype_prod_eq_prod
    (fun i (x : ℝ) => Complex.exp (((t * b i : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  simp only [h2]
  rw [← Complex.exp_sum, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_div, mul_zero, zero_mul, zero_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The powers of a linear form are integrable. -/
private lemma gmom_lin_int (b : ι → ℝ) (n : ℕ) :
    Integrable (fun z : ι → ℝ => (∑ i, b i * z i) ^ n) (stdGauss ι) :=
  (gmom_law b).integrable_comp_of_integrable (gmom_pow_int _ n)

/-- The integral of a function of a linear form. -/
private lemma gmom_lin_map (b : ι → ℝ) (n : ℕ) :
    ∫ z, (∑ i, b i * z i) ^ n ∂stdGauss ι =
      ∫ x, x ^ n ∂gaussianReal 0 (∑ i, b i ^ 2).toNNReal := by
  have h := gmom_law b
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]

/-- The second and fourth moments of a linear form. -/
private lemma gmom_lin (b : ι → ℝ) :
    ∫ z, (∑ i, b i * z i) ^ 2 ∂stdGauss ι = ∑ i, b i ^ 2 ∧
      ∫ z, (∑ i, b i * z i) ^ 4 ∂stdGauss ι = 3 * (∑ i, b i ^ 2) ^ 2 := by
  have h0 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [gmom_lin_map, gmom_lin_map, (gmom_moments _).1, (gmom_moments _).2,
    Real.coe_toNNReal _ h0]
  exact ⟨rfl, rfl⟩

/-- The squared modulus of a complex linear form is the sum of two real squares. -/
private lemma gmom_normSq (a : ι → ℂ) (z : ι → ℝ) :
    ‖∑ i, a i * (z i : ℂ)‖ ^ 2 =
      (∑ i, (a i).re * z i) ^ 2 + (∑ i, (a i).im * z i) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, sq, sq]
  congr 2 <;> exact Finset.sum_congr rfl fun i _ => by simp

/-- The squared moduli of the coefficients are the sums of two real squares. -/
private lemma gmom_coeff (a : ι → ℂ) :
    ∑ i, ‖a i‖ ^ 2 = (∑ i, (a i).re ^ 2) + ∑ i, (a i).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The second moment of a complex linear form. -/
private lemma gmom_second (a : ι → ℂ) :
    Integrable (fun z : ι → ℝ => ‖∑ i, a i * (z i : ℂ)‖ ^ 2) (stdGauss ι) ∧
      ∫ z, ‖∑ i, a i * (z i : ℂ)‖ ^ 2 ∂stdGauss ι = ∑ i, ‖a i‖ ^ 2 := by
  simp only [gmom_normSq]
  refine ⟨(gmom_lin_int _ 2).add (gmom_lin_int _ 2), ?_⟩
  rw [integral_add (gmom_lin_int _ 2) (gmom_lin_int _ 2), (gmom_lin _).1, (gmom_lin _).1,
    gmom_coeff]

/-- The fourth moment of a complex linear form is at most `3` times the square of the second. -/
private lemma gmom_four (a : ι → ℂ) :
    Integrable (fun z : ι → ℝ => ‖∑ i, a i * (z i : ℂ)‖ ^ 4) (stdGauss ι) ∧
      ∫ z, ‖∑ i, a i * (z i : ℂ)‖ ^ 4 ∂stdGauss ι ≤ 3 * (∑ i, ‖a i‖ ^ 2) ^ 2 := by
  have h4 : ∀ z : ι → ℝ, ‖∑ i, a i * (z i : ℂ)‖ ^ 4 =
      ((∑ i, (a i).re * z i) ^ 2 + (∑ i, (a i).im * z i) ^ 2) ^ 2 := fun z => by
    rw [← gmom_normSq]; ring
  simp only [h4]
  rw [gmom_coeff]
  set α := ∑ i, (a i).re ^ 2 with hα
  set β := ∑ i, (a i).im ^ 2 with hβ
  have hX := gmom_lin_int (fun i => (a i).re) 4
  have hY := gmom_lin_int (fun i => (a i).im) 4
  have hint : Integrable (fun z : ι → ℝ =>
      ((∑ i, (a i).re * z i) ^ 2 + (∑ i, (a i).im * z i) ^ 2) ^ 2) (stdGauss ι) := by
    refine ((hX.add hY).const_mul 2).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg ((∑ i, (a i).re * z i) ^ 2 - (∑ i, (a i).im * z i) ^ 2)]
  refine ⟨hint, ?_⟩
  have hzero : ∀ b : ι → ℝ, ∑ i, b i ^ 2 = 0 → ∀ z : ι → ℝ, ∑ i, b i * z i = 0 := by
    intro b hb z
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).1 hb
    exact Finset.sum_eq_zero fun i hi => by rw [sq_eq_zero_iff.1 (h i hi), zero_mul]
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpt : ∀ z : ι → ℝ, ((∑ i, (a i).re * z i) ^ 2 + (∑ i, (a i).im * z i) ^ 2) ^ 2 ≤
      (α + β) * ((∑ i, (a i).re * z i) ^ 4 / α + (∑ i, (a i).im * z i) ^ 4 / β) := by
    intro z
    have hXz : α = 0 → ∑ i, (a i).re * z i = 0 := fun h => hzero _ h z
    have hYz : β = 0 → ∑ i, (a i).im * z i = 0 := fun h => hzero _ h z
    generalize (∑ i, (a i).re * z i) = X at hXz ⊢
    generalize (∑ i, (a i).im * z i) = Y at hYz ⊢
    rcases hα0.eq_or_lt with h | h
    · rcases hβ0.eq_or_lt with h' | h'
      · rw [hXz h.symm, hYz h'.symm]; simp
      · rw [hXz h.symm, ← h]
        refine le_of_eq ?_
        field_simp
        ring
    · rcases hβ0.eq_or_lt with h' | h'
      · rw [hYz h'.symm, ← h']
        refine le_of_eq ?_
        field_simp
        ring
      · rw [div_add_div _ _ h.ne' h'.ne', mul_div_assoc', le_div_iff₀ (mul_pos h h')]
        nlinarith [sq_nonneg (β * X ^ 2 - α * Y ^ 2)]
  have hR : Integrable (fun z : ι → ℝ =>
      (α + β) * ((∑ i, (a i).re * z i) ^ 4 / α + (∑ i, (a i).im * z i) ^ 4 / β))
      (stdGauss ι) := ((hX.div_const α).add (hY.div_const β)).const_mul _
  refine (integral_mono hint hR hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hX.div_const α) (hY.div_const β), integral_div,
    integral_div, (gmom_lin _).2, (gmom_lin _).2, ← hα, ← hβ]
  have hdiv : ∀ t : ℝ, 3 * t ^ 2 / t = 3 * t := fun t => by
    rcases eq_or_ne t 0 with h | h
    · simp [h]
    · field_simp
  rw [hdiv, hdiv]
  ring

/-! ### The moments of §34.2 -/

/-- `𝔼‖Az‖² = ∑_j‖a_j‖²` for one Gaussian vector, and `𝔼‖AZ‖² = d₁∑_j‖a_j‖²` in the
Hilbert–Schmidt norm for `d₁` Gaussian columns. -/
theorem gauss_second {N : ℕ} (A : Matrix (Site l) (Fin N) ℂ) :
    (Integrable (fun z => ∑ x, ‖(A *ᵥ reVec z) x‖ ^ 2) (stdGauss (Fin N)) ∧
      ∫ z, ∑ x, ‖(A *ᵥ reVec z) x‖ ^ 2 ∂stdGauss (Fin N) = hsSq A) ∧
    ∀ d₁ : ℕ, Integrable (fun Z => hsSq (A * toC (gaussMat Z))) (stdGauss (Fin N × Fin d₁)) ∧
      ∫ Z, hsSq (A * toC (gaussMat Z)) ∂stdGauss (Fin N × Fin d₁) = d₁ * hsSq A := by
  constructor
  · have h : ∀ x, Integrable (fun z => ‖(A *ᵥ reVec z) x‖ ^ 2) (stdGauss (Fin N)) :=
      fun x => (gmom_second (A x)).1
    refine ⟨integrable_finsetSum _ fun x _ => h x, ?_⟩
    rw [integral_finsetSum _ fun x _ => h x]
    exact Finset.sum_congr rfl fun x _ => (gmom_second (A x)).2
  · intro d₁
    set a : Site l → Fin d₁ → Fin N × Fin d₁ → ℂ :=
      fun x i p => if p.2 = i then A x p.1 else 0 with ha
    have he : ∀ (Z : Fin N × Fin d₁ → ℝ) x i,
        (A * toC (gaussMat Z)) x i = ∑ p, a x i p * (Z p : ℂ) := by
      intro Z x i
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [toC, gaussMat]
    have hn : ∀ x i, ∑ p, ‖a x i p‖ ^ 2 = ∑ j, ‖A x j‖ ^ 2 := by
      intro x i
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [ha, hk]) (by simp)]
      simp [ha]
    have hint : ∀ x, Integrable (fun Z => ∑ i, ‖∑ p, a x i p * (Z p : ℂ)‖ ^ 2)
        (stdGauss (Fin N × Fin d₁)) :=
      fun x => integrable_finsetSum _ fun i _ => (gmom_second (a x i)).1
    simp only [hsSq, he]
    refine ⟨integrable_finsetSum _ fun x _ => hint x, ?_⟩
    rw [integral_finsetSum _ fun x _ => hint x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun i _ => (gmom_second (a x i)).1,
      Finset.sum_congr rfl fun i _ => (gmom_second (a x i)).2.trans (hn x i)]
    simp

/-- The fourth power of the norm `‖·‖_{4,c}`. -/
private lemma gmom_wNorm (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (g : Site l → ℂ) :
    wNorm 4 c g ^ 4 = ∑ x, (c x)⁻¹ * ‖g x‖ ^ 4 ∧
      wNorm 4 c g ^ 2 = Real.sqrt (∑ x, (c x)⁻¹ * ‖g x‖ ^ 4) := by
  have h0 : 0 ≤ ∑ x, (c x)⁻¹ * ‖g x‖ ^ 4 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (inv_nonneg.2 (hc x).le) (by positivity)
  have hs : ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖g a‖ ^ (4 : ℝ) = ∑ x, (c x)⁻¹ * ‖g x‖ ^ 4 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show 1 - (4 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : wNorm 4 c g ^ 4 = ∑ x, (c x)⁻¹ * ‖g x‖ ^ 4 := by
    unfold wNorm
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  refine ⟨h4, ?_⟩
  rw [← h4, show wNorm 4 c g ^ 4 = (wNorm 4 c g ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

/-- Minkowski's inequality in `ℓ²(w)`, in squared form. -/
private lemma gmom_minkowski {κ μ : Type*} [Fintype κ] [Fintype μ] (w : κ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (t : κ → μ → ℝ) :
    ∑ x, w x * (∑ j, t x j) ^ 2 ≤ (∑ j, Real.sqrt (∑ x, w x * t x j ^ 2)) ^ 2 := by
  have h1 : ∑ x, w x * (∑ j, t x j) ^ 2 = ∑ j, ∑ k, ∑ x, w x * (t x j * t x k) := by
    have h : ∀ x, w x * (∑ j, t x j) ^ 2 = ∑ j, ∑ k, w x * (t x j * t x k) := fun x => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    simp only [h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have h2 : ∀ j, ∑ x, (Real.sqrt (w x) * t x j) ^ 2 = ∑ x, w x * t x j ^ 2 := fun j =>
    Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hw x)]
  rw [h1, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => Real.sqrt (w x) * t x j)
    (fun x => Real.sqrt (w x) * t x k)
  rw [h2, h2] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw x)]

/-- The fourth moment and Minkowski's inequality: `(𝔼‖Az‖⁴_{4,c})^{1/2} ≤ √3 ∑_j‖a_j‖²_{4,c}`. -/
theorem gauss_quart {N : ℕ} (A : Matrix (Site l) (Fin N) ℂ) (c : Site l → ℝ) (hc : ∀ x, 0 < c x) :
    Integrable (fun z => wNorm 4 c (A *ᵥ reVec z) ^ 4) (stdGauss (Fin N)) ∧
      ∫ z, wNorm 4 c (A *ᵥ reVec z) ^ 4 ∂stdGauss (Fin N) ≤
        3 * (∑ j, wNorm 4 c (fun x => A x j) ^ 2) ^ 2 := by
  have h : ∀ x, Integrable (fun z => (c x)⁻¹ * ‖(A *ᵥ reVec z) x‖ ^ 4) (stdGauss (Fin N)) :=
    fun x => (gmom_four (A x)).1.const_mul _
  simp only [(gmom_wNorm c hc _).1, (gmom_wNorm c hc _).2]
  refine ⟨integrable_finsetSum _ fun x _ => h x, ?_⟩
  rw [integral_finsetSum _ fun x _ => h x]
  have h1 : ∀ x, ∫ z, (c x)⁻¹ * ‖(A *ᵥ reVec z) x‖ ^ 4 ∂stdGauss (Fin N) ≤
      3 * ((c x)⁻¹ * (∑ j, ‖A x j‖ ^ 2) ^ 2) := fun x => by
    rw [integral_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (gmom_four (A x)).2 (inv_nonneg.2 (hc x).le)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h2 : ∀ (x : Site l) (j : Fin N), ‖A x j‖ ^ 4 = (‖A x j‖ ^ 2) ^ 2 := fun x j => by ring
  simp only [h2]
  exact gmom_minkowski (fun x => (c x)⁻¹) (fun x => inv_nonneg.2 (hc x).le)
    (fun x j => ‖A x j‖ ^ 2)

/-! ### Rotations and quadratic forms -/

/-- The coefficients in an orthonormal basis: the standard Gaussian law is invariant. -/
private lemma gmom_rot (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    MeasurePreserving (fun y : ι → ℝ => (∑ i, y i • b i).ofLp) (stdGauss ι) (stdGauss ι) := by
  have hm : Measurable (fun y : ι → ℝ => (∑ i, y i • b i).ofLp) := by fun_prop
  refine ⟨hm, ?_⟩
  have h1 := stdGaussian_eq_map_pi_orthonormalBasis b
  rw [← map_pi_eq_stdGaussian] at h1
  have h2 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ)) h1
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  have h3 : (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) ∘ WithLp.toLp 2 = id := rfl
  rw [h3, Measure.map_id] at h2
  exact h2.symm

/-- In the eigenbasis a symmetric form is a weighted sum of squares. -/
private lemma gmom_form [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (y : ι → ℝ) :
    (∑ i, y i • hS.eigenvectorBasis i).ofLp ⬝ᵥ (S *ᵥ (∑ i, y i • hS.eigenvectorBasis i).ofLp) =
      ∑ i, hS.eigenvalues i * y i ^ 2 := by
  set b := hS.eigenvectorBasis with hb
  have hT : (∑ i, y i • b i).ofLp = ∑ i, y i • (b i).ofLp := by
    rw [WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [WithLp.ofLp_smul]
  have hST : S *ᵥ (∑ i, y i • (b i).ofLp) = ∑ i, (y i * hS.eigenvalues i) • (b i).ofLp := by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, hb, hS.mulVec_eigenvectorBasis, smul_smul]
  have hon : ∀ i j, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := fun i j => by
    have h := b.inner_eq_ite j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [h]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [hT, hST, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, dotProduct_sum]
  simp only [dotProduct_smul, hon, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The mixed moments `𝔼y_i²y_j²`. -/
private lemma gmom_mix [DecidableEq ι] (i j : ι) :
    Integrable (fun y : ι → ℝ => y i ^ 2 * y j ^ 2) (stdGauss ι) ∧
      ∫ y, y i ^ 2 * y j ^ 2 ∂stdGauss ι = if i = j then 3 else 1 := by
  have h1 : ∀ (k : ι) (y : ι → ℝ), ∑ m, (Pi.single k 1 : ι → ℝ) m * y m = y k := fun k y => by
    rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm]) (by simp)]
    simp
  have hI : ∀ k : ι, Integrable (fun y : ι → ℝ => y k ^ 4) (stdGauss ι) := fun k => by
    have h := gmom_lin_int (Pi.single k 1 : ι → ℝ) 4
    simpa only [h1] using h
  have hV : ∀ k : ι, ∫ y, y k ^ 4 ∂stdGauss ι = 3 := fun k => by
    have h := (gmom_lin (Pi.single k 1 : ι → ℝ)).2
    simp only [h1] at h
    have h2 : ∑ m, (Pi.single k 1 : ι → ℝ) m ^ 2 = 1 := by
      rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm]) (by simp)]
      simp
    rw [h, h2]
    norm_num
  have hint : Integrable (fun y : ι → ℝ => y i ^ 2 * y j ^ 2) (stdGauss ι) := by
    refine ((hI i).add (hI j)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (y i ^ 2 - y j ^ 2), sq_nonneg (y i ^ 2), sq_nonneg (y j ^ 2)]
  refine ⟨hint, ?_⟩
  split_ifs with hij
  · subst hij
    have h : (fun y : ι → ℝ => y i ^ 2 * y i ^ 2) = fun y => y i ^ 4 := by
      funext y; ring
    rw [h, hV]
  · have hb : ∀ s : ℝ, s ^ 2 = 1 →
        Integrable (fun y : ι → ℝ => (y i + s * y j) ^ 4) (stdGauss ι) ∧
          ∫ y, (y i + s * y j) ^ 4 ∂stdGauss ι = 12 := by
      intro s hs
      set b : ι → ℝ := fun m => (Pi.single i 1 : ι → ℝ) m + s * (Pi.single j 1 : ι → ℝ) m
        with hbdef
      have hsum : ∀ y : ι → ℝ, ∑ m, b m * y m = y i + s * y j := fun y => by
        simp only [hbdef, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h1]
      have hsq : ∑ m, b m ^ 2 = 2 := by
        have h2 : ∀ m, b m ^ 2 = (Pi.single i 1 : ι → ℝ) m + (Pi.single j 1 : ι → ℝ) m := by
          intro m
          rcases eq_or_ne m i with rfl | hmi
          · simp [hbdef, hij]
          · rcases eq_or_ne m j with rfl | hmj
            · simp [hbdef, hmi, hs]
            · simp [hbdef, hmi, hmj]
        simp only [h2, Finset.sum_add_distrib, Finset.univ.sum_pi_single',
          Finset.mem_univ, ite_true]
        norm_num
      constructor
      · have h := gmom_lin_int b 4
        simpa only [hsum] using h
      · have h := (gmom_lin b).2
        simp only [hsum] at h
        rw [h, hsq]
        norm_num
    have hp := hb 1 (by norm_num)
    have hm := hb (-1) (by norm_num)
    have hid : (fun y : ι → ℝ => y i ^ 2 * y j ^ 2) = fun y =>
        ((y i + 1 * y j) ^ 4 + (y i + (-1) * y j) ^ 4 - 2 * y i ^ 4 - 2 * y j ^ 4) / 12 := by
      funext y; ring
    have hi2 := (hI i).const_mul 2
    have hj2 := (hI j).const_mul 2
    have h12 : Integrable (fun y : ι → ℝ => (y i + 1 * y j) ^ 4 + (y i + (-1) * y j) ^ 4)
        (stdGauss ι) := hp.1.add hm.1
    have h123 : Integrable (fun y : ι → ℝ =>
        (y i + 1 * y j) ^ 4 + (y i + (-1) * y j) ^ 4 - 2 * y i ^ 4) (stdGauss ι) := h12.sub hi2
    rw [hid, integral_div, integral_sub h123 hj2, integral_sub h12 hi2, integral_add hp.1 hm.1,
      integral_const_mul, integral_const_mul, hp.2, hm.2, hV, hV]
    norm_num

/-- The second moment of a weighted sum of squares. -/
private lemma gmom_diag (w : ι → ℝ) :
    Integrable (fun y : ι → ℝ => (∑ i, w i * y i ^ 2) ^ 2) (stdGauss ι) ∧
      ∫ y, (∑ i, w i * y i ^ 2) ^ 2 ∂stdGauss ι = (∑ i, w i) ^ 2 + 2 * ∑ i, w i ^ 2 := by
  classical
  have he : ∀ y : ι → ℝ, (∑ i, w i * y i ^ 2) ^ 2 =
      ∑ i, ∑ j, w i * w j * (y i ^ 2 * y j ^ 2) := fun y => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i j, Integrable (fun y : ι → ℝ => w i * w j * (y i ^ 2 * y j ^ 2)) (stdGauss ι) :=
    fun i j => (gmom_mix i j).1.const_mul _
  have hs : ∀ i, Integrable (fun y : ι → ℝ => ∑ j, w i * w j * (y i ^ 2 * y j ^ 2))
      (stdGauss ι) := fun i => integrable_finsetSum _ fun j _ => hi i j
  simp only [he]
  refine ⟨integrable_finsetSum _ fun i _ => hs i, ?_⟩
  have h1 : ∀ i, ∫ y, ∑ j, w i * w j * (y i ^ 2 * y j ^ 2) ∂stdGauss ι =
      (w i * ∑ j, w j) + 2 * w i ^ 2 := fun i => by
    rw [integral_finsetSum _ fun j _ => hi i j]
    have h2 : ∀ j, ∫ y, w i * w j * (y i ^ 2 * y j ^ 2) ∂stdGauss ι =
        w i * w j + if i = j then 2 * w i ^ 2 else 0 := fun j => by
      rw [integral_const_mul, (gmom_mix i j).2]
      split_ifs with h
      · subst h; ring
      · ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hs i]
  simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The sum of the squared eigenvalues of a real symmetric matrix is the sum of the squares of
its entries. -/
private lemma gmom_eig_sq [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    ∑ i, hS.eigenvalues i ^ 2 = ∑ i, ∑ j, S i j ^ 2 := by
  have h1 : (S * S).trace = ∑ i, ∑ j, S i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hS.apply i j
    rw [star_trivial] at h
    rw [h, sq]
  have h2 : (S * S).trace = ∑ i, hS.eigenvalues i ^ 2 := by
    conv_lhs => rw [hS.spectral_theorem, ← map_mul]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  rw [← h2, h1]

/-- The second moment of a real quadratic form is at most `(Tr B)² + 2‖B‖²`. -/
private lemma gmom_quad (B : Matrix ι ι ℝ) :
    Integrable (fun z : ι → ℝ => (z ⬝ᵥ (B *ᵥ z)) ^ 2) (stdGauss ι) ∧
      ∫ z, (z ⬝ᵥ (B *ᵥ z)) ^ 2 ∂stdGauss ι ≤ B.trace ^ 2 + 2 * ∑ i, ∑ j, B i j ^ 2 := by
  classical
  set S : Matrix ι ι ℝ := (1 / 2 : ℝ) • (B + Bᵀ) with hSdef
  have hS : S.IsHermitian := by
    ext i j
    simp [hSdef, add_comm]
  have hform : ∀ z : ι → ℝ, z ⬝ᵥ (S *ᵥ z) = z ⬝ᵥ (B *ᵥ z) := fun z => by
    have h : z ⬝ᵥ (Bᵀ *ᵥ z) = z ⬝ᵥ (B *ᵥ z) := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [hSdef, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, h, smul_eq_mul]
    ring
  have htr : S.trace = B.trace := by
    rw [hSdef, trace_smul, trace_add, trace_transpose, smul_eq_mul]
    ring
  have hsum : ∑ i, ∑ j, S i j ^ 2 ≤ ∑ i, ∑ j, B i j ^ 2 := by
    have h1 : ∀ i j, S i j ^ 2 ≤ (B i j ^ 2 + B j i ^ 2) / 2 := fun i j => by
      have h : S i j = (B i j + B j i) / 2 := by
        simp [hSdef]
        ring
      rw [h]
      nlinarith [sq_nonneg (B i j - B j i)]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans
      (le_of_eq ?_)
    have h2 : ∑ i, ∑ j, B j i ^ 2 = ∑ i, ∑ j, B i j ^ 2 := Finset.sum_comm
    simp only [← Finset.sum_div, Finset.sum_add_distrib, h2]
    ring
  have hrot := gmom_rot hS.eigenvectorBasis
  have hcomp : (fun z : ι → ℝ => (z ⬝ᵥ (B *ᵥ z)) ^ 2) ∘
      (fun y : ι → ℝ => (∑ i, y i • hS.eigenvectorBasis i).ofLp) =
        fun y => (∑ i, hS.eigenvalues i * y i ^ 2) ^ 2 := by
    funext y
    rw [Function.comp_apply, ← hform, gmom_form hS y]
  have hmeas : AEStronglyMeasurable (fun z : ι → ℝ => (z ⬝ᵥ (B *ᵥ z)) ^ 2) (stdGauss ι) :=
    Continuous.aestronglyMeasurable (by unfold dotProduct mulVec dotProduct; fun_prop)
  constructor
  · rw [← hrot.integrable_comp hmeas, hcomp]
    exact (gmom_diag _).1
  · have h : ∫ z, (z ⬝ᵥ (B *ᵥ z)) ^ 2 ∂stdGauss ι =
        ∫ y, (∑ i, hS.eigenvalues i * y i ^ 2) ^ 2 ∂stdGauss ι := by
      have hm := integral_map (μ := stdGauss ι) hrot.measurable.aemeasurable
        (f := fun z : ι → ℝ => (z ⬝ᵥ (B *ᵥ z)) ^ 2) (by rw [hrot.map_eq]; exact hmeas)
      rw [hrot.map_eq] at hm
      rw [hm, ← hcomp]
      rfl
    have h1 : ∑ i, hS.eigenvalues i = B.trace := by
      rw [← htr, hS.trace_eq_sum_eigenvalues]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [h, (gmom_diag _).2, h1, gmom_eig_sq hS]
    linarith

/-- The second moments of Gaussian forms: `𝔼|zᵗAw|² = ‖A‖²` for independent vectors, and
`𝔼|zᵗAz|² ≤ |Tr A|² + 2‖A‖²` for equal arguments, in the Hilbert–Schmidt norm. -/
theorem gauss_pair {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∫ p, ‖reVec p.1 ⬝ᵥ (A *ᵥ reVec p.2)‖ ^ 2 ∂(stdGauss (Fin N)).prod (stdGauss (Fin N)) =
        hsSq A ∧
      ∫ z, ‖reVec z ⬝ᵥ (A *ᵥ reVec z)‖ ^ 2 ∂stdGauss (Fin N) ≤ ‖A.trace‖ ^ 2 + 2 * hsSq A := by
  have := gmom_prob (Fin N)
  constructor
  · have hrow : ∀ z w : Fin N → ℝ, reVec z ⬝ᵥ (A *ᵥ reVec w) =
        ∑ j, (∑ i, A i j * (z i : ℂ)) * (w j : ℂ) := fun z w => by
      rw [dotProduct_mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [vecMul, dotProduct, reVec]
      exact congrArg (· * (w j : ℂ)) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    have hsq : Integrable (fun z : Fin N → ℝ => ∑ i, z i ^ 2) (stdGauss (Fin N)) := by
      refine integrable_finsetSum _ fun i _ => ?_
      have h1 : ∀ z : Fin N → ℝ, ∑ m, (Pi.single i 1 : Fin N → ℝ) m * z m = z i := fun z => by
        rw [Finset.sum_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
        simp
      have h := gmom_lin_int (Pi.single i 1 : Fin N → ℝ) 2
      simpa only [h1] using h
    have hint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        ‖reVec p.1 ⬝ᵥ (A *ᵥ reVec p.2)‖ ^ 2) ((stdGauss (Fin N)).prod (stdGauss (Fin N))) := by
      refine ((hsq.mul_prod hsq).const_mul (∑ q : Fin N × Fin N, ‖A q.1 q.2‖ ^ 2)).mono'
        (Continuous.aestronglyMeasurable (by
          unfold reVec dotProduct mulVec dotProduct; fun_prop)) (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : reVec p.1 ⬝ᵥ (A *ᵥ reVec p.2) =
          ∑ q : Fin N × Fin N, A q.1 q.2 * ((p.1 q.1 * p.2 q.2 : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [reVec]
        push_cast
        ring
      have h2 : (∑ i, p.1 i ^ 2) * (∑ j, p.2 j ^ 2) =
          ∑ q : Fin N × Fin N, |p.1 q.1 * p.2 q.2| ^ 2 := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [sq_abs, mul_pow]
      rw [h1, h2]
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))) 2)
        (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [integral_prod _ hint]
    have h3 : ∀ z : Fin N → ℝ, ∫ w, ‖reVec z ⬝ᵥ (A *ᵥ reVec w)‖ ^ 2 ∂stdGauss (Fin N) =
        ∑ j, ‖∑ i, A i j * (z i : ℂ)‖ ^ 2 := fun z => by
      simp only [hrow]
      exact (gmom_second _).2
    simp only [h3]
    rw [integral_finsetSum _ fun j _ => (gmom_second fun i => A i j).1,
      Finset.sum_congr rfl fun j _ => (gmom_second fun i => A i j).2, hsSq, Finset.sum_comm]
  · set B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (A i j).re with hB
    set C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (A i j).im with hC
    have he : ∀ z : Fin N → ℝ, ‖reVec z ⬝ᵥ (A *ᵥ reVec z)‖ ^ 2 =
        (z ⬝ᵥ (B *ᵥ z)) ^ 2 + (z ⬝ᵥ (C *ᵥ z)) ^ 2 := fun z => by
      have h1 : (reVec z ⬝ᵥ (A *ᵥ reVec z)).re = z ⬝ᵥ (B *ᵥ z) := by
        simp only [dotProduct, mulVec, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [reVec, hB, Complex.re_sum]
      have h2 : (reVec z ⬝ᵥ (A *ᵥ reVec z)).im = z ⬝ᵥ (C *ᵥ z) := by
        simp only [dotProduct, mulVec, Complex.im_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [reVec, hC, Complex.im_sum]
      rw [Complex.sq_norm, Complex.normSq_apply, h1, h2, sq, sq]
    have htr : B.trace ^ 2 + C.trace ^ 2 = ‖A.trace‖ ^ 2 := by
      have h1 : A.trace.re = B.trace := by simp [Matrix.trace, hB, Complex.re_sum]
      have h2 : A.trace.im = C.trace := by simp [Matrix.trace, hC, Complex.im_sum]
      rw [Complex.sq_norm, Complex.normSq_apply, h1, h2, sq, sq]
    have hhs : (∑ i, ∑ j, B i j ^ 2) + ∑ i, ∑ j, C i j ^ 2 = hsSq A := by
      rw [hsSq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gmom_coeff (A i)]
      simp only [hB, hC, of_apply]
    simp only [he]
    rw [integral_add (gmom_quad B).1 (gmom_quad C).1]
    refine (add_le_add (gmom_quad B).2 (gmom_quad C).2).trans (le_of_eq ?_)
    rw [← htr, ← hhs]
    ring

/-! ### The lower tail -/

omit [Fintype ι] in
/-- `1 + ∑_i f_i ≤ ∏_i (1 + f_i)` for nonnegative `f`. -/
private lemma gmom_one_add_sum (s : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [hf a]))
    nlinarith [hf a]

/-- The Laplace transform of a positive semidefinite form at a standard Gaussian vector. -/
private lemma gmom_laplace {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {s : ℝ}
    (hs : 0 ≤ s) :
    ∫ z, Real.exp (-s * (z ⬝ᵥ (G *ᵥ z))) ∂stdGauss ι ≤
      (Real.sqrt (1 + 2 * s * G.trace))⁻¹ := by
  classical
  have hH := hG.isHermitian
  have h0 : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hG.eigenvalues_nonneg i
  have htr : ∑ i, hH.eigenvalues i = G.trace := by
    rw [hH.trace_eq_sum_eigenvalues]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hrot := gmom_rot hH.eigenvectorBasis
  have hmeas : AEStronglyMeasurable (fun z : ι → ℝ => Real.exp (-s * (z ⬝ᵥ (G *ᵥ z))))
      (stdGauss ι) :=
    Continuous.aestronglyMeasurable (by unfold dotProduct mulVec dotProduct; fun_prop)
  have h : ∫ z, Real.exp (-s * (z ⬝ᵥ (G *ᵥ z))) ∂stdGauss ι =
      ∫ y, ∏ i, Real.exp (-(s * hH.eigenvalues i) * y i ^ 2) ∂stdGauss ι := by
    have hm := integral_map (μ := stdGauss ι) hrot.measurable.aemeasurable
      (f := fun z : ι → ℝ => Real.exp (-s * (z ⬝ᵥ (G *ᵥ z)))) (by rw [hrot.map_eq]; exact hmeas)
    rw [hrot.map_eq] at hm
    rw [hm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [gmom_form hH y]
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have h1 : ∀ i, ∫ x, Real.exp (-(s * hH.eigenvalues i) * x ^ 2) ∂gaussianReal 0 1 =
      (Real.sqrt (1 + 2 * s * hH.eigenvalues i))⁻¹ := fun i => by
    rw [gmom_exp_sq (by nlinarith [mul_nonneg hs (h0 i)])]
    congr 2
    ring
  have h2 : ∀ i, 0 ≤ 2 * s * hH.eigenvalues i := fun i =>
    mul_nonneg (mul_nonneg (by norm_num) hs) (h0 i)
  rw [h, stdGauss, integral_fintype_prod_eq_prod
    (fun i (x : ℝ) => Real.exp (-(s * hH.eigenvalues i) * x ^ 2))]
  simp only [h1]
  rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ fun i _ => by linarith [h2 i], ← htr,
    Finset.mul_sum]
  have h3 : 0 ≤ ∑ i, 2 * s * hH.eigenvalues i := Finset.sum_nonneg fun i _ => h2 i
  exact inv_anti₀ (Real.sqrt_pos.2 (by linarith))
    (Real.sqrt_le_sqrt (gmom_one_add_sum _ h2))

/-- The lower tail of §34.2 [sub:response-2]: for a centered Gaussian vector with covariance trace
at least `M`, `P(|ξ|² ≤ εM) ≤ e(1 + 2/ε)^{−1/2}`. -/
theorem gauss_lower {N : ℕ} (A : Matrix (Site l) (Fin N) ℂ) {M ε : ℝ} (hM : 0 < M)
    (hA : M ≤ hsSq A) (hε : 0 < ε) :
    stdGauss (Fin N) {z | ∑ x, ‖(A *ᵥ reVec z) x‖ ^ 2 ≤ ε * M} ≤
      ENNReal.ofReal (Real.exp 1 * (1 + 2 / ε) ^ (-(1 / 2) : ℝ)) := by
  have := gmom_prob (Fin N)
  set B : Matrix (Site l) (Fin N) ℝ := Matrix.of fun x j => (A x j).re with hB
  set C : Matrix (Site l) (Fin N) ℝ := Matrix.of fun x j => (A x j).im with hC
  set G : Matrix (Fin N) (Fin N) ℝ := Bᵀ * B + Cᵀ * C with hG
  have hPSD : G.PosSemidef := by
    have h1 := posSemidef_conjTranspose_mul_self B
    have h2 := posSemidef_conjTranspose_mul_self C
    rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
    exact h1.add h2
  have hform : ∀ z : Fin N → ℝ, ∑ x, ‖(A *ᵥ reVec z) x‖ ^ 2 = z ⬝ᵥ (G *ᵥ z) := fun z => by
    have h1 : ∀ D : Matrix (Site l) (Fin N) ℝ,
        z ⬝ᵥ ((Dᵀ * D) *ᵥ z) = ∑ x, (D *ᵥ z) x ^ 2 := fun D => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact Finset.sum_congr rfl fun x _ => (sq _).symm
    rw [hG, add_mulVec, dotProduct_add, h1, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (gmom_normSq (A x) z).trans ?_
    simp only [mulVec, dotProduct, hB, hC, of_apply]
  have htr : G.trace = hsSq A := by
    have h1 : ∀ D : Matrix (Site l) (Fin N) ℝ, (Dᵀ * D).trace = ∑ x, ∑ j, D x j ^ 2 := by
      intro D
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ => by rw [transpose_apply, sq]
    rw [hG, trace_add, h1, h1, hsSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [gmom_coeff (A x)]
    simp only [hB, hC, of_apply]
  have hεM : 0 < ε * M := mul_pos hε hM
  set s := (ε * M)⁻¹ with hsdef
  have hs : 0 ≤ s := (inv_pos.2 hεM).le
  set f : (Fin N → ℝ) → ℝ := fun z => Real.exp (-s * (z ⬝ᵥ (G *ᵥ z))) with hf
  have hfi : Integrable f (stdGauss (Fin N)) := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by
      simp only [hf]; unfold dotProduct mulVec dotProduct; fun_prop)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos,
      ← hform]
    exact mul_nonneg hs (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hsub : {z : Fin N → ℝ | ∑ x, ‖(A *ᵥ reVec z) x‖ ^ 2 ≤ ε * M} ⊆
      {z | Real.exp (-1) ≤ f z} := by
    intro z hz
    rw [Set.mem_ofPred_eq, hform] at hz
    rw [Set.mem_ofPred_eq, hf, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left hz hs).trans_eq (inv_mul_cancel₀ hεM.ne')
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z => (Real.exp_pos _).le) hfi (Real.exp (-1))
  have hbound : ∫ z, f z ∂stdGauss (Fin N) ≤ (1 + 2 / ε) ^ (-(1 / 2) : ℝ) := by
    have h1 : 0 < 1 + 2 / ε := by
      have := div_pos (two_pos (α := ℝ)) hε
      linarith
    have h2 : 1 + 2 / ε ≤ 1 + 2 * s * G.trace := by
      have h3 : 2 / ε = 2 * s * M := by
        rw [hsdef]
        field_simp
      rw [h3, htr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hs))
    refine (gmom_laplace hPSD hs).trans ?_
    rw [Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.2 h1) (Real.sqrt_le_sqrt h2)
  have hreal : (stdGauss (Fin N)).real {z | Real.exp (-1) ≤ f z} ≤
      Real.exp 1 * (1 + 2 / ε) ^ (-(1 / 2) : ℝ) := by
    refine ((le_div_iff₀' (Real.exp_pos (-1))).2 (hmarkov.trans hbound)).trans_eq ?_
    rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hreal

end AndersonEdge
