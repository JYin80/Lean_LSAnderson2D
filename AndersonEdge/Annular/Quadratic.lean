module

public import AndersonEdge.Annular.Mean
public import AndersonEdge.Annular.Weight
public import AndersonEdge.Form.Fields
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The matrix of a potential and the centred quadratic term

The matrix `𝓜_w(B)` of §21.3 [sub:propagate-3] and the second moment (21.7) [eq:wickglobal].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

open Anderson2D.Fourier (phase)

variable {N : ℕ} [NeZero N]

/-- `𝓜_w(B)_{kj} = R⁻¹ (w(k) w(j))^{-1/2} B̂(k - j)` of §21.3 [sub:propagate-3], in the basis
`R⁻¹ e^{ik·x}`. -/
def annMat (w : Site N → ℝ) (B : Site N → ℝ) : Matrix (Site N) (Site N) ℂ :=
  Matrix.of fun k j => gridHat (fun x => ((B x : ℝ) : ℂ)) (k - j) /
    ((Real.sqrt (w k * w j) : ℝ) : ℂ)

/-- The squared Hilbert–Schmidt norm. -/
def hsSq (M : Matrix (Site N) (Site N) ℂ) : ℝ := ∑ k, ∑ j, ‖M k j‖ ^ 2

/-! ### Characters and the symbol -/

/-- A character of the grid is multiplicative in the site, for §21.3 [sub:propagate-3]. -/
private lemma quad_phase_add_site (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- A character of the grid is multiplicative in the frequency, for §21.3 [sub:propagate-3]. -/
private lemma quad_phase_add_freq (k l x : Site N) :
    phase N (k + l) x = phase N k x * phase N l x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the frequency, for §21.3 [sub:propagate-3]. -/
private lemma quad_star_phase (k x : Site N) : star (phase N k x) = phase N (-k) x := by
  simp only [← starRingEnd_apply, phase, map_mul, Prod.fst_neg, Prod.snd_neg, neg_mul,
    AddChar.map_neg_eq_conj]

/-- Orthogonality of the characters in the site, for §21.3 [sub:propagate-3]. -/
private lemma quad_orth (n m : Site N) :
    ∑ x, star (phase N n x) * phase N m x = if n = m then (N : ℂ) ^ 2 else 0 := by
  have h : ∀ x : Site N, star (phase N n x) * phase N m x = phase N (m - n) x := by
    intro x
    rw [quad_star_phase, ← quad_phase_add_freq, neg_add_eq_sub]
  rw [Finset.sum_congr rfl fun x _ => h x, Anderson2D.Fourier.phase_sum]
  simp only [sub_eq_zero, eq_comm]

/-- Parseval for a pairing on the grid, for §21.3 [sub:propagate-3]. -/
private lemma quad_pairing (f g : Site N → ℂ) :
    ∑ x, star (f x) * g x = (N : ℂ) ^ 2 * ∑ k, star (gridHat f k) * gridHat g k := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hf : ∀ k, (N : ℂ) ^ 2 * star (gridHat f k) = ∑ x, star (f x) * phase N k x := by
    intro k
    rw [gridHat, star_mul', star_inv₀, star_pow, star_natCast, mul_inv_cancel_left₀ hN, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul', star_star, mul_comm]
  calc ∑ x, star (f x) * g x = ∑ x, ∑ k, gridHat g k * (star (f x) * phase N k x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← gridHat_inversion g x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, gridHat g k * ((N : ℂ) ^ 2 * star (gridHat f k)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [hf, Finset.mul_sum]
    _ = (N : ℂ) ^ 2 * ∑ k, star (gridHat f k) * gridHat g k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-- The Fourier coefficients of a product are a convolution, for §21.3 [sub:propagate-3]. -/
private lemma quad_mul_hat (B g : Site N → ℂ) (k : Site N) :
    gridHat (fun x => B x * g x) k = ∑ j, gridHat B (k - j) * gridHat g j := by
  have e : ∀ (f : Site N → ℂ) (n : Site N),
      gridHat f n = ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N n x) * f x := fun f n => by
    simp only [gridHat]
  have hp : ∀ j x : Site N, star (phase N k x) * phase N j x = star (phase N (k - j) x) := by
    intro j x
    rw [quad_star_phase, quad_star_phase, ← quad_phase_add_freq, neg_add_eq_sub, neg_sub]
  have h : ∀ x, star (phase N k x) * (B x * g x) =
      ∑ j, gridHat g j * (star (phase N (k - j) x) * B x) := by
    intro x
    rw [← gridHat_inversion g x, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hp]; ring
  rw [e (fun x => B x * g x), Finset.sum_congr rfl fun x _ => h x, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, e B (k - j)]
  ring

/-- Parseval for a sum of characters, for (21.7) [eq:wickglobal]. -/
private lemma quad_parseval (b : Site N → ℂ) :
    ∑ z, ‖∑ q, b q * star (phase N q z)‖ ^ 2 = (N : ℝ) ^ 2 * ∑ q, ‖b q‖ ^ 2 := by
  have hN : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∀ z, ∑ q, b q * star (phase N q z) = (N : ℂ) ^ 2 * gridHat b z := by
    intro z
    rw [gridHat, mul_inv_cancel_left₀ hN]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hc : phase N q z = phase N z q := by simp only [phase, mul_comm]
    rw [hc, mul_comm]
  simp only [h, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_sum, gridHat_parseval, gridMass]
  field_simp

omit [NeZero N] in
/-- The symbol of `L` is nonnegative, §21.3 [sub:propagate-3]. -/
private lemma quad_symbol_nonneg (k : Site N) : 0 ≤ gridSymbol k := by
  unfold gridSymbol
  positivity

/-- The squared distance of a character of `ℤ/N` from one, for §21.3 [sub:propagate-3]. -/
private lemma quad_norm_sub_one (j : ZMod N) :
    ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    refine congrArg Complex.exp ?_
    push_cast
    ring
  have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
  ring

/-- `ρ(k)` through the characters at the two unit steps, for §21.3 [sub:propagate-3]. -/
private lemma quad_symbol_norm (k : Site N) :
    gridSymbol k = (N : ℝ) ^ 2 * (‖phase N k (1, 0) - 1‖ ^ 2 + ‖phase N k (0, 1) - 1‖ ^ 2) := by
  have h1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [phase]
  have h2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [phase]
  rw [h1, h2, quad_norm_sub_one, quad_norm_sub_one, gridSymbol]
  ring

/-- The distance of a character from one is even in the step, for §21.3 [sub:propagate-3]. -/
private lemma quad_norm_step_neg (k e : Site N) :
    ‖phase N k (-e) - 1‖ = ‖phase N k e - 1‖ := by
  have h1 : phase N k (-e) = (starRingEnd ℂ) (phase N k e) := by
    simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]
  have h : (starRingEnd ℂ) (phase N k e) - 1 = (starRingEnd ℂ) (phase N k e - 1) := by
    rw [map_sub, map_one]
  rw [h1, h, RCLike.norm_conj]

/-- The symbol is even in the frequency, §21.3 [sub:propagate-3]. -/
private lemma quad_symbol_neg (k : Site N) : gridSymbol (-k) = gridSymbol k := by
  have h : ∀ e : Site N, ‖phase N (-k) e - 1‖ = ‖phase N k e - 1‖ := fun e => by
    have h1 : phase N (-k) e = phase N k (-e) := by
      simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]
    rw [h1, quad_norm_step_neg]
  rw [quad_symbol_norm, quad_symbol_norm k, h, h]

/-! ### The matrix and its form -/

/-- The matrix is Hermitian and represents the multiplication form of `B` in the normalized
coordinates `R √w f̂` (§21.3 [sub:propagate-3]). -/
theorem annMat_form {h : ℝ} (hh : 0 < h) {w : Site N → ℝ} (hw : ∀ k, 0 < w k) (B : Site N → ℝ) :
    (annMat w B).IsHermitian ∧ ∀ f g : Site N → ℂ,
      (h : ℂ) ^ 2 * ∑ x, star (f x) * ((B x : ℝ) : ℂ) * g x =
        star (fun k => ((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat f k) ⬝ᵥ
          (annMat w B).mulVec (fun k => ((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat g k) := by
  have hst : ∀ n : Site N, star (gridHat (fun x => ((B x : ℝ) : ℂ)) n) =
      gridHat (fun x => ((B x : ℝ) : ℂ)) (-n) := by
    intro n
    rw [gridHat, gridHat, star_mul', star_inv₀, star_pow, star_natCast, star_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [star_mul', star_star, quad_star_phase (-n), neg_neg, Complex.star_def, Complex.conj_ofReal]
  refine ⟨Matrix.IsHermitian.ext fun k j => ?_, fun f g => ?_⟩
  · simp only [annMat, Matrix.of_apply]
    rw [star_div₀, hst, neg_sub, Complex.star_def, Complex.conj_ofReal, mul_comm (w j)]
  · have e1 : ∑ x, star (f x) * ((B x : ℝ) : ℂ) * g x =
        (N : ℂ) ^ 2 * ∑ k, ∑ j, star (gridHat f k) *
          (gridHat (fun x => ((B x : ℝ) : ℂ)) (k - j) * gridHat g j) := by
      simp only [mul_assoc]
      refine (quad_pairing f (fun x => ((B x : ℝ) : ℂ) * g x)).trans ?_
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [quad_mul_hat (fun x => ((B x : ℝ) : ℂ)) g k, Finset.mul_sum]
    rw [e1]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, annMat, Matrix.of_apply]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : (Real.sqrt (w k) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hw k)).ne'
    have hj : (Real.sqrt (w j) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hw j)).ne'
    rw [star_mul', Real.sqrt_mul (hw k).le]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp

/-- The Hilbert–Schmidt norm bounds the form (§21.3 [sub:propagate-3]). -/
theorem formLe_of_hsSq {h : ℝ} (hh : 0 < h) {w : Site N → ℝ} (hw : ∀ k, 0 < w k)
    {B : Site N → ℝ} {a : ℝ} (ha : 0 ≤ a) (hB : hsSq (annMat w B) ≤ a ^ 2) : FormLe h w B a := by
  intro f g
  rw [(annMat_form hh hw B).2 f g]
  have hnorm : ∀ f : Site N → ℂ,
      ∑ k, ‖((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat f k‖ ^ 2 = wForm (h * N) w f := by
    intro f
    rw [wForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      Real.sq_sqrt (hw k).le]
    ring
  rw [← hnorm f, ← hnorm g]
  set F : Site N → ℂ := fun k => ((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat f k
  set G : Site N → ℂ := fun k => ((h * N * Real.sqrt (w k) : ℝ) : ℂ) * gridHat g k
  have h1 : ‖star F ⬝ᵥ (annMat w B).mulVec G‖ ≤
      ∑ p : Site N × Site N, ‖annMat w B p.1 p.2‖ * (‖F p.1‖ * ‖G p.2‖) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_star]
    calc ‖F k‖ * ‖∑ j, annMat w B k j * G j‖ ≤ ‖F k‖ * ∑ j, ‖annMat w B k j‖ * ‖G j‖ :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
            (norm_nonneg _)
      _ = ∑ j, ‖annMat w B k j‖ * (‖F k‖ * ‖G j‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : Site N × Site N => ‖annMat w B p.1 p.2‖) (fun p => ‖F p.1‖ * ‖G p.2‖)
  have e1 : ∑ p : Site N × Site N, ‖annMat w B p.1 p.2‖ ^ 2 = hsSq (annMat w B) := by
    rw [hsSq, Fintype.sum_prod_type]
  have e2 : ∑ p : Site N × Site N, (‖F p.1‖ * ‖G p.2‖) ^ 2 =
      (∑ k, ‖F k‖ ^ 2) * ∑ j, ‖G j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [mul_pow]
  rw [e1, e2, Real.sqrt_mul (Finset.sum_nonneg fun k _ => sq_nonneg ‖F k‖)] at h2
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_left ha).mpr hB)
    (by positivity))

/-! ### The Gaussian moments -/

/-- The second moment of a complex centred quadratic Gaussian polynomial with symmetric
coefficients, for (21.7) [eq:wickglobal]. -/
private lemma quad_chaos (M : Matrix (Site N) (Site N) ℂ) (hM : ∀ y z, M y z = M z y)
    (F : (Site N → ℝ) → ℂ)
    (hF : ∀ X, F X = ∑ y, ∑ z, M y z * ((X y * X z - if y = z then 1 else 0 : ℝ) : ℂ)) :
    Integrable (fun X => ‖F X‖ ^ 2) (noiseLaw N) ∧
      ∫ X, ‖F X‖ ^ 2 ∂noiseLaw N = 2 * ∑ y, ∑ z, ‖M y z‖ ^ 2 := by
  have hlaw : noiseLaw N = Anderson2D.Grid.stdGauss (Site N) := by
    unfold noiseLaw Anderson2D.Grid.stdGauss
    rfl
  have key : ∀ A : Matrix (Site N) (Site N) ℝ, A.IsSymm →
      Integrable (fun X => gaussChaos A X ^ 2) (noiseLaw N) ∧
        ∫ X, gaussChaos A X ^ 2 ∂noiseLaw N = 2 * ∑ y, ∑ z, A y z ^ 2 := by
    intro A hA
    rw [hlaw]
    constructor
    · have hm : Measurable (gaussChaos A) := by
        unfold gaussChaos
        fun_prop
      have hmem : MemLp (gaussChaos A) 2 (Anderson2D.Grid.stdGauss (Site N)) := by
        rw [memLp_iff]
        have := gaussChaos_eLpNorm_le hA (p := 2) one_le_two
        rw [ENNReal.ofReal_ofNat] at this
        exact this.trans_lt ENNReal.ofReal_lt_top
      exact hmem.integrable_sq
    · rw [gaussChaos_sq_integral hA, matrixHS, Real.sq_sqrt (by positivity)]
  obtain ⟨h1, h2⟩ := key (M.map Complex.re) (Matrix.IsSymm.ext fun y z => by
    rw [Matrix.map_apply, Matrix.map_apply, hM])
  obtain ⟨h3, h4⟩ := key (M.map Complex.im) (Matrix.IsSymm.ext fun y z => by
    rw [Matrix.map_apply, Matrix.map_apply, hM])
  have hsq : ∀ X, ‖F X‖ ^ 2 =
      gaussChaos (M.map Complex.re) X ^ 2 + gaussChaos (M.map Complex.im) X ^ 2 := by
    intro X
    have hre : (F X).re = gaussChaos (M.map Complex.re) X := by
      rw [hF, gaussChaos, Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [Complex.re_mul_ofReal, Matrix.map_apply]
    have him : (F X).im = gaussChaos (M.map Complex.im) X := by
      rw [hF, gaussChaos, Complex.im_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [Complex.im_mul_ofReal, Matrix.map_apply]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
  simp only [hsq]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3, h2, h4, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The second moment of a linear form in the noise, for (21.7) [eq:wickglobal]. -/
private lemma quad_linear_sq (d : Site N → ℝ) :
    Integrable (fun V => (∑ y, d y * V y) ^ 2) (noiseLaw N) ∧
      ∫ V, (∑ y, d y * V y) ^ 2 ∂noiseLaw N = ∑ y, d y ^ 2 := by
  have hX : ∀ y : Site N, MemLp (fun t : ℝ => d y * t) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (d y)
  have hcoord : ∀ y : Site N, MemLp (fun V : Site N → ℝ => V y) 2 (noiseLaw N) := fun y =>
    (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
  have hmem : MemLp (fun V => ∑ y, d y * V y) 2 (noiseLaw N) :=
    memLp_finsetSum _ fun y _ => (hcoord y).const_mul (d y)
  refine ⟨hmem.integrable_sq, ?_⟩
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) hX
  have hmean : ∫ V, (∑ y, d y * V y) ∂noiseLaw N = 0 := by
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun y _ => ?_
      have h0 : ∫ V, V y ∂noiseLaw N = 0 :=
        (integral_comp_eval (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (i := y)
          aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
      rw [integral_const_mul, h0, mul_zero]
    · intro y _
      have : IsProbabilityMeasure (noiseLaw N) := by
        unfold noiseLaw
        infer_instance
      exact ((hcoord y).integrable one_le_two).const_mul (d y)
  rw [← ProbabilityTheory.variance_of_integral_eq_zero hmem.aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : Site N → ℝ => ∑ y, d y * V y) = ∑ y, fun V : Site N → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- A field with a real even multiplier is a linear form in the noise with a real kernel, for
§21.3 [sub:propagate-3]. -/
private lemma quad_repr (a : Site N → ℝ) (ha : ∀ q, a (-q) = a q) :
    ∃ c : Site N → Site N → ℝ,
      (∀ (V : Site N → ℝ) (x : Site N),
        gridMult (fun q => (a q : ℂ)) V x = ∑ y, c x y * V y) ∧
      ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, (a q : ℂ) * (phase N q x * star (phase N q y)) := by
  set w : Site N → Site N → ℂ := fun x y =>
    (N : ℂ)⁻¹ * ∑ q, (a q : ℂ) * (phase N q x * star (phase N q y)) with hw
  have hre : ∀ x y, (((w x y).re : ℝ) : ℂ) = w x y := by
    intro x y
    refine Complex.conj_eq_iff_re.mp ?_
    simp only [hw, map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_ofReal]
    refine congrArg _ (Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_)
    simp only [Equiv.neg_apply, ha, starRingEnd_apply, star_star]
    rw [quad_star_phase q x, quad_star_phase (-q) y, neg_neg]
  refine ⟨fun x y => (w x y).re, fun V x => ?_, fun x y => hre x y⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∑ q, (a q : ℂ) * gridHat (fun y => ((N * V y : ℝ) : ℂ)) q * phase N q x =
      ∑ y, w x y * (V y : ℂ) := by
    have h1 : ∀ q, (a q : ℂ) * gridHat (fun y => ((N * V y : ℝ) : ℂ)) q * phase N q x =
        ∑ y, (N : ℂ)⁻¹ * ((a q : ℂ) * (phase N q x * star (phase N q y))) * (V y : ℂ) := by
      intro q
      simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      field_simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hw, Finset.mul_sum, Finset.sum_mul]
  rw [gridMult, h, Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_mul_ofReal]

/-- The second moment of a Fourier coefficient of `W`, before (21.7) [eq:wickglobal]. -/
private lemma quad_moment {h u γ : ℝ} (hR : AnnRange N h u γ) (n : Site N) :
    Integrable (fun X => ‖gridHat (fun x => ((corrW h u γ X x : ℝ) : ℂ)) n‖ ^ 2) (noiseLaw N) ∧
      ∫ X, ‖gridHat (fun x => ((corrW h u γ X x : ℝ) : ℂ)) n‖ ^ 2 ∂noiseLaw N ≤
        2 * γ ^ 2 / (u ^ 2 * (h * N) ^ 4) *
          ∑ q, (perW (h * N) (n - q))⁻¹ * (perW (h * N) q)⁻¹ := by
  have hh := hR.h_pos
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  -- the corrector as a linear form in the noise
  set a : Site N → ℝ := fun k =>
    Real.sqrt γ / (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) with ha
  have heven : ∀ q, a (-q) = a q := fun q => by simp only [ha, quad_symbol_neg]
  obtain ⟨c, hc, hker⟩ := quad_repr a heven
  set E : Fin 4 → Site N := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] with hE
  set d : Fin 4 → Site N → Site N → ℝ := fun i x y => c (x + E i) y - c x y with hd
  set K : Site N → Site N → Site N → ℝ := fun x y z =>
    (2 * h ^ 2)⁻¹ * ∑ i, d i x y * d i x z with hK
  have hY : ∀ X, corr h u γ X = gridMult (fun k => (a k : ℂ)) X := fun X => by
    simp only [corr, ha]
  have hdiff : ∀ X i x, corr h u γ X (x + E i) - corr h u γ X x = ∑ y, d i x y * X y := by
    intro X i x
    rw [hY, hc, hc, ← Finset.sum_sub_distrib]
    simp only [hd, sub_mul]
  have hQ : ∀ X x, corrQ h (corr h u γ X) x =
      (2 * h ^ 2)⁻¹ * ∑ i, (∑ y, d i x y * X y) ^ 2 := by
    intro X x
    simp only [← hdiff, Fin.sum_univ_four]
    simp only [corrQ, gridQuad, nbrSum, hE, sub_eq_add_neg x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
  have hmean : ∀ x, corrMean N h u γ = ∑ y, K x y y := by
    intro x
    rw [← (corrQ_mean (N := N) hh hu0 hγ x).2]
    simp only [hQ]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (quad_linear_sq (d i x)).1]
    simp only [fun i => (quad_linear_sq (d i x)).2]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp only [hK, sq]
  have hW : ∀ X x, corrW h u γ X x =
      ∑ y, ∑ z, K x y z * (X y * X z - if y = z then 1 else 0) := by
    intro X x
    have h1 : corrQ h (corr h u γ X) x = ∑ y, ∑ z, K x y z * (X y * X z) := by
      rw [hQ]
      simp only [hK, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    rw [corrW, h1, hmean x]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  -- the coefficient of `W` at `n`
  set M : Matrix (Site N) (Site N) ℂ := Matrix.of fun y z =>
    ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N n x) * (K x y z : ℂ) with hM
  have hMsymm : ∀ y z, M y z = M z y := by
    intro y z
    have h1 : ∀ x, K x y z = K x z y := fun x =>
      congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    simp only [hM, Matrix.of_apply, h1]
  have hF : ∀ X, gridHat (fun x => ((corrW h u γ X x : ℝ) : ℂ)) n =
      ∑ y, ∑ z, M y z * ((X y * X z - if y = z then 1 else 0 : ℝ) : ℂ) := by
    intro X
    rw [gridHat]
    simp only [hW, Complex.ofReal_sum, Complex.ofReal_mul, hM, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
  obtain ⟨hint, hval⟩ := quad_chaos M hMsymm _ hF
  refine ⟨hint, ?_⟩
  -- the coefficients in frequency
  set δ : Fin 4 → Site N → ℂ := fun i p => phase N p (E i) - 1 with hδ
  set m : Site N → ℂ := fun q =>
    (a (n - q) : ℂ) * (a q : ℂ) * ∑ i, δ i (n - q) * δ i q with hm
  have hdC : ∀ i x y, (d i x y : ℂ) =
      (N : ℂ)⁻¹ * ∑ p, (a p : ℂ) * δ i p * (phase N p x * star (phase N p y)) := by
    intro i x y
    simp only [hd, Complex.ofReal_sub, hker, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    simp only [hδ, quad_phase_add_site]
    ring
  have hMq : ∀ y z, M y z = ∑ q, ((2 * (h : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ * m q *
      star (phase N (n - q) y)) * star (phase N q z) := by
    intro y z
    have hKC : ∀ x, (K x y z : ℂ) = (2 * (h : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ *
        ∑ p, ∑ q, ((a p : ℂ) * (a q : ℂ) * (∑ i, δ i p * δ i q) *
          (star (phase N p y) * star (phase N q z))) * phase N (p + q) x := by
      intro x
      have e : ∀ i, (d i x y : ℂ) * (d i x z : ℂ) = ((N : ℂ) ^ 2)⁻¹ *
          ∑ p, ∑ q, (a p : ℂ) * (a q : ℂ) * (δ i p * δ i q) *
            (star (phase N p y) * star (phase N q z)) * phase N (p + q) x := by
        intro i
        rw [hdC, hdC, mul_mul_mul_comm, Finset.sum_mul_sum, sq, mul_inv]
        refine congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
        rw [quad_phase_add_freq]
        ring
      simp only [hK, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
        Complex.ofReal_pow, Complex.ofReal_ofNat, e]
      rw [mul_assoc, ← Finset.mul_sum]
      refine congrArg _ (congrArg _ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    have hsum : ∀ T : Site N → Site N → ℂ,
        ∑ x, star (phase N n x) * ∑ p, ∑ q, T p q * phase N (p + q) x =
          (N : ℂ) ^ 2 * ∑ q, T (n - q) q := by
      intro T
      have h1 : ∀ x, star (phase N n x) * ∑ p, ∑ q, T p q * phase N (p + q) x =
          ∑ q, ∑ p, T p q * (star (phase N n x) * phase N (p + q) x) := by
        intro x
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h2 : ∀ p : Site N, (n = p + q) = (p = n - q) := fun p =>
        propext ⟨fun h => eq_sub_iff_add_eq.mpr h.symm, fun h => (eq_sub_iff_add_eq.mp h).symm⟩
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, quad_orth, h2, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [mul_comm]
    simp only [hM, Matrix.of_apply, hKC]
    rw [Finset.sum_congr rfl fun x _ => mul_left_comm (star (phase N n x)) _ _, ← Finset.mul_sum,
      hsum, mul_left_comm, inv_mul_cancel_left₀ hN2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hm]
    ring
  have hnorm : ∑ y, ∑ z, ‖M y z‖ ^ 2 = ((2 * h ^ 2)⁻¹) ^ 2 * ∑ q, ‖m q‖ ^ 2 := by
    have h1 : ∀ y, ∑ z, ‖M y z‖ ^ 2 =
        (N : ℝ) ^ 2 * ∑ q, ((2 * h ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹ * ‖m q‖) ^ 2 := by
      intro y
      simp only [hMq]
      rw [quad_parseval]
      refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      have hp : ‖phase N (n - q) y‖ = 1 := by
        simp only [phase, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
      rw [norm_mul, norm_mul, norm_star, hp, mul_one, norm_mul]
      simp only [norm_inv, norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast,
        RCLike.norm_ofNat, Real.norm_eq_abs, abs_of_pos hh]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    field_simp
  -- the size of the coefficients
  have hfac : ∀ p, a p ^ 2 * (2 * gridSymbol p / (N : ℝ) ^ 2) ≤
      2 * γ / (u * (N : ℝ) ^ 2) * (perW (h * N) p)⁻¹ := by
    intro p
    set σ := gridSymbol p / (h * N) ^ 2 with hσ
    have hσ0 : 0 ≤ σ := div_nonneg (quad_symbol_nonneg p) (sq_nonneg _)
    have hρ : gridSymbol p = σ * (h * N) ^ 2 := by
      rw [hσ]
      field_simp
    have ha2 : a p ^ 2 = γ / (h ^ 2 * u * (N : ℝ) ^ 2 * (u + σ) ^ 2) := by
      simp only [ha, ← hσ]
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ, Real.sq_sqrt hu0.le]
    have hper : perW (h * N) p = 1 + σ := by rw [perW, hσ]
    have hf : σ / (u + σ) ^ 2 ≤ (1 + σ)⁻¹ := by
      have h1 := hR.one_le_u
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h1 hσ0]
    calc a p ^ 2 * (2 * gridSymbol p / (N : ℝ) ^ 2)
        = 2 * γ / (u * (N : ℝ) ^ 2) * (σ / (u + σ) ^ 2) := by
          rw [ha2, hρ]
          field_simp
      _ ≤ 2 * γ / (u * (N : ℝ) ^ 2) * (perW (h * N) p)⁻¹ := by
          rw [hper]
          exact mul_le_mul_of_nonneg_left hf (by positivity)
  have hKc : ∀ p q, ‖∑ i, δ i p * δ i q‖ ^ 2 ≤
      (2 * gridSymbol p / (N : ℝ) ^ 2) * (2 * gridSymbol q / (N : ℝ) ^ 2) := by
    intro p q
    have hsq : ∀ p, ∑ i, ‖δ i p‖ ^ 2 = 2 * gridSymbol p / (N : ℝ) ^ 2 := by
      intro p
      simp only [Fin.sum_univ_four, hδ, hE, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [quad_norm_step_neg p (1, 0), quad_norm_step_neg p (0, 1), quad_symbol_norm p]
      field_simp
      ring
    have h2 : ‖∑ i, δ i p * δ i q‖ ≤ ∑ i, ‖δ i p‖ * ‖δ i q‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
    rw [← hsq, ← hsq]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hterm : ∀ q, 2 * (((2 * h ^ 2)⁻¹) ^ 2 * ‖m q‖ ^ 2) ≤
      2 * γ ^ 2 / (u ^ 2 * (h * N) ^ 4) *
        ((perW (h * N) (n - q))⁻¹ * (perW (h * N) q)⁻¹) := by
    intro q
    have hper : ∀ p : Site N, 0 ≤ (perW (h * N) p)⁻¹ := fun p => by
      refine inv_nonneg.mpr (add_nonneg zero_le_one ?_)
      exact div_nonneg (quad_symbol_nonneg p) (sq_nonneg _)
    have e : ‖m q‖ ^ 2 =
        a (n - q) ^ 2 * a q ^ 2 * ‖∑ i, δ i (n - q) * δ i q‖ ^ 2 := by
      simp only [hm]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h1 : ‖m q‖ ^ 2 ≤ (2 * γ / (u * (N : ℝ) ^ 2) * (perW (h * N) (n - q))⁻¹) *
        (2 * γ / (u * (N : ℝ) ^ 2) * (perW (h * N) q)⁻¹) := by
      rw [e]
      calc a (n - q) ^ 2 * a q ^ 2 * ‖∑ i, δ i (n - q) * δ i q‖ ^ 2
          ≤ a (n - q) ^ 2 * a q ^ 2 * ((2 * gridSymbol (n - q) / (N : ℝ) ^ 2) *
              (2 * gridSymbol q / (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hKc _ _) (by positivity)
        _ = (a (n - q) ^ 2 * (2 * gridSymbol (n - q) / (N : ℝ) ^ 2)) *
              (a q ^ 2 * (2 * gridSymbol q / (N : ℝ) ^ 2)) := by ring
        _ ≤ _ := mul_le_mul (hfac _) (hfac _)
            (mul_nonneg (sq_nonneg _)
              (div_nonneg (mul_nonneg zero_le_two (quad_symbol_nonneg _)) (sq_nonneg _)))
            (mul_nonneg (by positivity) (hper _))
    calc 2 * (((2 * h ^ 2)⁻¹) ^ 2 * ‖m q‖ ^ 2)
        ≤ 2 * (((2 * h ^ 2)⁻¹) ^ 2 *
            ((2 * γ / (u * (N : ℝ) ^ 2) * (perW (h * N) (n - q))⁻¹) *
              (2 * γ / (u * (N : ℝ) ^ 2) * (perW (h * N) q)⁻¹))) := by gcongr
      _ = _ := by
          generalize (perW (h * N) (n - q))⁻¹ = α
          generalize (perW (h * N) q)⁻¹ = β
          field_simp
  rw [hval, hnorm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => hterm q

/-! ### Finite sums: Hölder, Young and the shells -/

/-- Hölder's inequality with exponents `3/2` and `3`, for (21.7) [eq:wickglobal]. -/
private lemma quad_holder {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ s, f i * g i) ^ 3 ≤ (∑ i ∈ s, f i ^ (3 / 2 : ℝ)) ^ 2 * ∑ i ∈ s, g i ^ 3 := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq (fun i _ => hf i) (fun i _ => hg i)
  have h3 : ∀ i, g i ^ (3 : ℝ) = g i ^ 3 := fun i => by
    rw [← Real.rpow_natCast (g i) 3, Nat.cast_ofNat]
  simp only [h3] at h
  have hX : 0 ≤ ∑ i ∈ s, f i ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  have hY : 0 ≤ ∑ i ∈ s, g i ^ 3 := Finset.sum_nonneg fun i _ => pow_nonneg (hg i) _
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hg i)) h 3).trans_eq ?_
  have e1 : ((∑ i ∈ s, f i ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ)) ^ 3 =
      (∑ i ∈ s, f i ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX,
      show (1 / (3 / 2) : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : ((∑ i ∈ s, g i ^ 3) ^ (1 / 3 : ℝ)) ^ 3 = ∑ i ∈ s, g i ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, e1, e2]

/-- Young's inequality `‖c ∗ c‖_{3/2} ≤ ‖c‖²_{6/5}` on the frequency group with `c = v⁵`, for
(21.7) [eq:wickglobal]. -/
private lemma quad_young (v : Site N → ℝ) (hv : ∀ p, 0 ≤ v p) :
    (∑ n, Real.sqrt (∑ q, v (n - q) ^ 5 * v q ^ 5) ^ 3) ^ 2 ≤ (∑ p, v p ^ 6) ^ 5 := by
  set U := ∑ p, v p ^ 6 with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun p _ => pow_nonneg (hv p) _
  have hshift : ∀ n : Site N, ∑ q, v (n - q) ^ 6 = U := fun n =>
    Equiv.sum_comp (Equiv.subLeft n) fun q => v q ^ 6
  set P : Site N → ℝ := fun n => ∑ q, v (n - q) ^ 6 * v q ^ 6 with hP
  have hP0 : ∀ n, 0 ≤ P n := fun n =>
    Finset.sum_nonneg fun q _ => mul_nonneg (pow_nonneg (hv _) _) (pow_nonneg (hv _) _)
  have hone : ∀ n, Real.sqrt (∑ q, v (n - q) ^ 5 * v q ^ 5) ^ 3 ≤ P n * Real.sqrt U := by
    intro n
    have hb : 0 ≤ ∑ q, v (n - q) ^ 5 * v q ^ 5 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (pow_nonneg (hv _) _) (pow_nonneg (hv _) _)
    have hQ : ∑ q, (v (n - q) * v q) ^ 3 ≤ U := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => v (n - q) ^ 3)
        (fun q => v q ^ 3)
      simp only [← pow_mul, ← mul_pow (v (n - _)) (v _) 3] at h1
      rw [hshift n, ← hU, ← sq] at h1
      exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun q _ =>
        pow_nonneg (mul_nonneg (hv _) (hv _)) _) hU0 two_ne_zero).mp h1
    have h2 := quad_holder Finset.univ (fun q => (v (n - q) * v q) ^ 4)
      (fun q => v (n - q) * v q) (fun q => pow_nonneg (mul_nonneg (hv _) (hv _)) _)
      (fun q => mul_nonneg (hv _) (hv _))
    have e1 : ∑ q, (v (n - q) * v q) ^ 4 * (v (n - q) * v q) =
        ∑ q, v (n - q) ^ 5 * v q ^ 5 := Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ q, ((v (n - q) * v q) ^ 4) ^ (3 / 2 : ℝ) = P n := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Real.rpow_natCast_mul (mul_nonneg (hv _) (hv _)),
        show ((4 : ℕ) : ℝ) * (3 / 2) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    rw [e1, e2] at h2
    refine (pow_le_pow_iff_left₀ (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg (hP0 n) (Real.sqrt_nonneg _)) two_ne_zero).mp ?_
    rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hb, mul_pow, Real.sq_sqrt hU0]
    exact h2.trans (mul_le_mul_of_nonneg_left hQ (sq_nonneg _))
  have hPsum : ∑ n, P n = U * U := by
    simp only [hP]
    rw [Finset.sum_comm]
    have h1 : ∀ q : Site N, ∑ n, v (n - q) ^ 6 * v q ^ 6 = U * v q ^ 6 := fun q => by
      rw [← Finset.sum_mul]
      exact congrArg (· * v q ^ 6) (Equiv.sum_comp (Equiv.subRight q) fun p => v p ^ 6)
    rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.mul_sum]
  have hsum : ∑ n, Real.sqrt (∑ q, v (n - q) ^ 5 * v q ^ 5) ^ 3 ≤ U * U * Real.sqrt U := by
    refine (Finset.sum_le_sum fun n _ => hone n).trans_eq ?_
    rw [← Finset.sum_mul, hPsum]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun n _ =>
    pow_nonneg (Real.sqrt_nonneg _) _) hsum 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hU0]
  ring

/-- Hölder's inequality with three factors and exponents `3, 3, 3` for the double sum of (21.7)
[eq:wickglobal], with `a = s²` and `b = t²`. -/
private lemma quad_three (s t : Site N → ℝ) (hs : ∀ k, 0 ≤ s k) (ht : ∀ k, 0 ≤ t k) :
    (∑ k, ∑ j, s k ^ 2 * s j ^ 2 * t (k - j) ^ 2) ^ 3 ≤
      (∑ k, s k ^ 3) ^ 4 * (∑ n, t n ^ 3) ^ 2 := by
  set S := ∑ k, s k ^ 3 with hS
  set T := ∑ n, t n ^ 3 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => pow_nonneg (hs k) _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => pow_nonneg (ht k) _
  set g : Site N × Site N → ℝ := fun p => s p.1 * t (p.1 - p.2) with hg
  set l : Site N × Site N → ℝ := fun p => s p.2 * t (p.1 - p.2) with hl
  set f : Site N × Site N → ℝ := fun p => s p.1 * s p.2 with hf
  have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (hs _) (ht _)
  have hl0 : ∀ p, 0 ≤ l p := fun p => mul_nonneg (hs _) (ht _)
  have hf0 : ∀ p, 0 ≤ f p := fun p => mul_nonneg (hs _) (hs _)
  have esum : ∑ k, ∑ j, s k ^ 2 * s j ^ 2 * t (k - j) ^ 2 =
      ∑ p : Site N × Site N, (g p * l p) * f p := by
    rw [eq_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, hl, hf]
    ring
  have h1 := quad_holder Finset.univ (fun p => g p * l p) f
    (fun p => mul_nonneg (hg0 p) (hl0 p)) hf0
  have hhalf : ∀ x : ℝ, 0 ≤ x → (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : (∑ p, (g p * l p) ^ (3 / 2 : ℝ)) ^ 2 ≤ (∑ p, g p ^ 3) * ∑ p, l p ^ 3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => g p ^ (3 / 2 : ℝ))
      (fun p => l p ^ (3 / 2 : ℝ))
    simp only [hhalf _ (hg0 _), hhalf _ (hl0 _), ← Real.mul_rpow (hg0 _) (hl0 _)] at h
    exact h
  have ef : ∑ p, f p ^ 3 = S * S := by
    rw [Fintype.sum_prod_type, hS, Finset.sum_mul_sum]
    simp only [hf, mul_pow]
  have eg : ∑ p, g p ^ 3 = S * T := by
    have h : ∀ k : Site N, ∑ j, t (k - j) ^ 3 = T := fun k =>
      Equiv.sum_comp (Equiv.subLeft k) fun n => t n ^ 3
    rw [Fintype.sum_prod_type, hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hg, mul_pow]
    rw [← Finset.mul_sum, h]
  have el : ∑ p, l p ^ 3 = S * T := by
    have h : ∀ j : Site N, ∑ k, t (k - j) ^ 3 = T := fun j =>
      Equiv.sum_comp (Equiv.subRight j) fun n => t n ^ 3
    rw [Fintype.sum_prod_type, Finset.sum_comm, hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hl, mul_pow]
    rw [← Finset.mul_sum, h]
  rw [esum]
  rw [eg, el] at h2
  rw [ef] at h1
  refine (h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hS0 hS0))).trans_eq ?_
  ring

/-- The sum of `w^{-6/5}` over a weight `w ≥ 1` with the counting property, by the shells
`32ⁿ ≤ w < 32ⁿ⁺¹`, for (21.7) [eq:wickglobal]. -/
private lemma quad_shell {A R : ℝ} (hA : 0 < A) {w : Site N → ℝ} (h : CountWeight A R w)
    (h1 : ∀ k, 1 ≤ w k) : ∑ k, (w k ^ (-(1 / 5) : ℝ)) ^ 6 ≤ 64 * A * R ^ 2 := by
  have hex : ∀ k, ∃ n : ℕ, (32 : ℝ) ^ n ≤ w k ∧ w k < 32 ^ (n + 1) := fun k =>
    exists_nat_pow_near (h1 k) (by norm_num)
  choose lvl hlo hhi using hex
  have hmaps : ∀ k ∈ (Finset.univ : Finset (Site N)),
      lvl k ∈ Finset.range (Finset.univ.sup lvl + 1) := fun k _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ n, ∑ k with lvl k = n, (w k ^ (-(1 / 5) : ℝ)) ^ 6 ≤
      32 * A * R ^ 2 * (1 / 2) ^ n := by
    intro n
    have hterm : ∀ k ∈ Finset.univ.filter (fun k => lvl k = n),
        (w k ^ (-(1 / 5) : ℝ)) ^ 6 ≤ (1 / 64) ^ n := by
      intro k hk
      have hk := (Finset.mem_filter.mp hk).2
      have h32 : (32 : ℝ) ^ n ≤ w k := hk ▸ hlo k
      have hb : (32 : ℝ) ^ (-(1 / 5) : ℝ) = 1 / 2 := by
        rw [show (32 : ℝ) = 2 ^ ((5 : ℕ) : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show ((5 : ℕ) : ℝ) * (-(1 / 5)) = -1 by norm_num, Real.rpow_neg_one, one_div]
      have e : ((32 : ℝ) ^ n) ^ (-(1 / 5) : ℝ) = (1 / 2) ^ n := by
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
          hb]
      have hv : w k ^ (-(1 / 5) : ℝ) ≤ (1 / 2) ^ n := by
        rw [← e]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h32 (by norm_num)
      calc (w k ^ (-(1 / 5) : ℝ)) ^ 6 ≤ ((1 / 2) ^ n) ^ 6 :=
            pow_le_pow_left₀ (Real.rpow_nonneg (le_trans zero_le_one (h1 k)) _) hv 6
        _ = (1 / 64) ^ n := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
    have hsub : (Finset.univ.filter fun k => lvl k = n) ⊆
        Finset.univ.filter fun k => w k ≤ 32 ^ (n + 1) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hk' ▸ hhi k).le⟩
    have hcard : ((Finset.univ.filter fun k => lvl k = n).card : ℝ) ≤ A * R ^ 2 * 32 ^ (n + 1) := by
      have hs : (0 : ℝ) < 32 ^ (n + 1) := by positivity
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((h.count _ hs).trans ?_)
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hA.le (sq_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    have e : (32 : ℝ) ^ n * (1 / 64) ^ n = (1 / 2) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [pow_succ, ← e]
    ring
  refine (Finset.sum_le_sum fun n _ => hshell n).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le _)
    (mul_nonneg (mul_nonneg (by norm_num) hA.le) (sq_nonneg _))).trans_eq ?_
  ring

/-! ### The second moment (21.7) -/

/-- The squared Hilbert–Schmidt norm of `𝓜_w(B)` for a positive weight, §21.3
[sub:propagate-3]. -/
private lemma quad_hsSq {w : Site N → ℝ} (hw : ∀ k, 0 < w k) (B : Site N → ℝ) :
    hsSq (annMat w B) = ∑ k, ∑ j,
      ‖gridHat (fun x => ((B x : ℝ) : ℂ)) (k - j)‖ ^ 2 * ((w k)⁻¹ * (w j)⁻¹) := by
  unfold hsSq annMat
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (mul_pos (hw k) (hw j)).le,
    div_eq_mul_inv, mul_inv]

/-- A weight with the counting property on a square of side at least one is positive, §21.2
[sub:propagate-2]. -/
private lemma quad_weight_pos {A R : ℝ} (hA : 0 < A) (hR : 1 ≤ R) {w : Site N → ℝ}
    (h : CountWeight A R w) (k : Site N) : 0 < w k :=
  lt_of_lt_of_le (inv_pos.mpr (mul_pos hA (lt_of_lt_of_le one_pos hR))) (h.lower k)

omit [NeZero N] in
/-- The periodic weight is at least one, §21.3 [sub:propagate-3]. -/
private lemma quad_one_le_perW (R : ℝ) (k : Site N) : 1 ≤ perW R k :=
  le_add_of_nonneg_right (div_nonneg (quad_symbol_nonneg k) (sq_nonneg _))

/-- (21.7) [eq:wickglobal] for every weight with the counting property. -/
theorem corrW_hsSq_le {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ)
    (w : Site N → ℝ), AnnRange N h u γ → CountWeight A (h * N) w →
    Integrable (fun X => hsSq (annMat w (corrW h u γ X))) (noiseLaw N) ∧
      ∫ X, hsSq (annMat w (corrW h u γ X)) ∂noiseLaw N ≤ C * (h * N) ^ 2 / u ^ 2 := by
  obtain ⟨C1, hC1, H1⟩ := sum_threeHalves_le hA
  obtain ⟨A', hA', H2⟩ := countWeight_periodic
  set D : ℝ := (1 + C1) ^ 2 * (1 + 64 * A') ^ 2 with hD
  refine ⟨8 * D, by positivity, fun N _ h u γ w hR hw => ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
  have hR1 := hR.side
  have hR0 : 0 < h * N := lt_of_lt_of_le one_pos hR1
  have hw0 : ∀ k, 0 < w k := quad_weight_pos hA hR1 hw
  have hint : ∀ k j : Site N, Integrable (fun X =>
      ‖gridHat (fun x => ((corrW h u γ X x : ℝ) : ℂ)) (k - j)‖ ^ 2 * ((w k)⁻¹ * (w j)⁻¹))
      (noiseLaw N) := fun k j => (quad_moment hR (k - j)).1.mul_const _
  simp only [quad_hsSq hw0]
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint k j, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint k j]
  simp only [integral_finsetSum _ fun j _ => hint _ j, integral_mul_const]
  -- the factors `s`, `v` and `t` of the Hölder and Young inequalities
  set s : Site N → ℝ := fun k => w k ^ (-(1 / 2) : ℝ) with hs
  set v : Site N → ℝ := fun p => perW (h * N) p ^ (-(1 / 5) : ℝ) with hv
  set t : Site N → ℝ := fun n => Real.sqrt (∑ q, v (n - q) ^ 5 * v q ^ 5) with ht
  have hs0 : ∀ k, 0 ≤ s k := fun k => Real.rpow_nonneg (hw0 k).le _
  have hper0 : ∀ p : Site N, 0 ≤ perW (h * N) p := fun p =>
    le_trans zero_le_one (quad_one_le_perW _ p)
  have hv0 : ∀ p, 0 ≤ v p := fun p => Real.rpow_nonneg (hper0 p) _
  have hs2 : ∀ k, s k ^ 2 = (w k)⁻¹ := fun k => by
    rw [hs, ← Real.rpow_mul_natCast (hw0 k).le,
      show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hs3 : ∀ k, s k ^ 3 = w k ^ (-(3 / 2) : ℝ) := fun k => by
    rw [hs, ← Real.rpow_mul_natCast (hw0 k).le]
    exact congrArg _ (by norm_num)
  have hv5 : ∀ p, v p ^ 5 = (perW (h * N) p)⁻¹ := fun p => by
    rw [hv, ← Real.rpow_mul_natCast (hper0 p),
      show (-(1 / 5) : ℝ) * ((5 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have ht2 : ∀ n, t n ^ 2 = ∑ q, (perW (h * N) (n - q))⁻¹ * (perW (h * N) q)⁻¹ := fun n => by
    simp only [ht]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun q _ =>
      mul_nonneg (pow_nonneg (hv0 _) _) (pow_nonneg (hv0 _) _))]
    simp only [hv5]
  -- the double sum
  have hdouble : ∑ k, ∑ j, s k ^ 2 * s j ^ 2 * t (k - j) ^ 2 ≤ D * (h * N) ^ 6 := by
    have hS : ∑ k, s k ^ 3 ≤ C1 * (h * N) ^ 2 := by
      simp only [hs3]
      exact H1 N _ w hR1 hw
    have hU : ∑ p, v p ^ 6 ≤ 64 * A' * (h * N) ^ 2 :=
      quad_shell hA' (H2 N _ hR1) (quad_one_le_perW _)
    have hT : (∑ n, t n ^ 3) ^ 2 ≤ (64 * A' * (h * N) ^ 2) ^ 5 :=
      (quad_young v hv0).trans (pow_le_pow_left₀
        (Finset.sum_nonneg fun p _ => pow_nonneg (hv0 p) _) hU 5)
    have h3 := (quad_three s t hs0 fun n => Real.sqrt_nonneg _).trans
      (mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => pow_nonneg (hs0 k) _) hS 4) hT
        (sq_nonneg _) (by positivity))
    have hpow : (C1 * (h * N) ^ 2) ^ 4 * (64 * A' * (h * N) ^ 2) ^ 5 ≤
        (D * (h * N) ^ 6) ^ 3 := by
      have e1 : C1 ^ 4 ≤ (1 + C1) ^ 6 :=
        (pow_le_pow_left₀ hC1.le (by linarith) 4).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      have e2 : (64 * A') ^ 5 ≤ (1 + 64 * A') ^ 6 :=
        (pow_le_pow_left₀ (by positivity) (by linarith) 5).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      calc (C1 * (h * N) ^ 2) ^ 4 * (64 * A' * (h * N) ^ 2) ^ 5
          = C1 ^ 4 * (64 * A') ^ 5 * (h * N) ^ 18 := by ring
        _ ≤ (1 + C1) ^ 6 * (1 + 64 * A') ^ 6 * (h * N) ^ 18 :=
            mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 (by positivity) (by positivity))
              (by positivity)
        _ = (D * (h * N) ^ 6) ^ 3 := by
            rw [hD]
            ring
    refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => ?_)
      (by positivity) three_ne_zero).mp (h3.trans hpow)
    positivity
  have hmom : ∀ k j : Site N,
      (∫ X, ‖gridHat (fun x => ((corrW h u γ X x : ℝ) : ℂ)) (k - j)‖ ^ 2 ∂noiseLaw N) *
        ((w k)⁻¹ * (w j)⁻¹) ≤
      8 / (u ^ 2 * (h * N) ^ 4) * (s k ^ 2 * s j ^ 2 * t (k - j) ^ 2) := by
    intro k j
    rw [hs2, hs2, ht2]
    have h1 := (quad_moment hR (k - j)).2
    have h2 : 2 * γ ^ 2 ≤ 8 := by nlinarith [hR.le_two]
    have h3 : 0 ≤ ∑ q, (perW (h * N) (k - j - q))⁻¹ * (perW (h * N) q)⁻¹ :=
      Finset.sum_nonneg fun q _ => mul_nonneg (inv_nonneg.mpr (hper0 _)) (inv_nonneg.mpr (hper0 _))
    have h4 : 0 ≤ (w k)⁻¹ * (w j)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (hw0 k).le) (inv_nonneg.mpr (hw0 j).le)
    refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h2 (by positivity)) h3)) h4).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hmom k j).trans ?_
  simp only [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hdouble (by positivity)).trans_eq ?_
  have hR' : h * (N : ℝ) ≠ 0 := hR0.ne'
  generalize h * (N : ℝ) = R at hR' ⊢
  field_simp

/-- The form of the centred quadratic term at a threshold `η`, from (21.7) [eq:wickglobal]. -/
theorem corrW_form_tail {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ)
    (w : Site N → ℝ), AnnRange N h u γ → CountWeight A (h * N) w → ∀ η : ℝ, 0 < η →
    noiseLaw N {X | ¬ FormLe h w (corrW h u γ X) η} ≤
      ENNReal.ofReal (C * (h * N) ^ 2 / (u * η) ^ 2) := by
  obtain ⟨C, hC, H⟩ := corrW_hsSq_le hA
  refine ⟨C, hC, fun N _ h u γ w hR hw η hη => ?_⟩
  obtain ⟨hint, hle⟩ := H N h u γ w hR hw
  have hw0 : ∀ k, 0 < w k := quad_weight_pos hA hR.side hw
  have : IsProbabilityMeasure (noiseLaw N) := by
    unfold noiseLaw
    infer_instance
  have hsub : {X | ¬ FormLe h w (corrW h u γ X) η} ⊆
      {X | η ^ 2 ≤ hsSq (annMat w (corrW h u γ X))} := by
    intro X hX
    by_contra hc
    exact hX (formLe_of_hsSq hR.h_pos hw0 hη.le (not_le.mp hc).le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := noiseLaw N)
    (f := fun X => hsSq (annMat w (corrW h u γ X)))
    (Filter.Eventually.of_forall fun X => by unfold hsSq; positivity) hint (η ^ 2)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow u η, ← div_div, le_div_iff₀' (pow_pos hη 2)]
  exact hmarkov.trans hle

end AndersonEdge.Annular
