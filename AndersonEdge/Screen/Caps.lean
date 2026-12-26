module

public import AndersonEdge.Screen.Basic

/-!
# Bounds of the inverse

The bound (51.3) [eq:P78] of the inverse from the law of one coordinate at a time, §51.2
[sub:screen-2]: the trace of the imaginary part with a small height, and the mean of one diagonal
entry.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal ComplexOrder

noncomputable section

namespace AndersonEdge.Screen

open Chart Packet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Im A ⪯ 0`. -/
def Dissipative (A : Matrix V V ℂ) : Prop := ((2 * Complex.I)⁻¹ • (Aᴴ - A)).PosSemidef

/-- The matrix is invertible with inverse of norm at most `R`. -/
def InvLe (A : Matrix V V ℂ) (R : ℝ) : Prop := IsUnit A.det ∧ OpLe A⁻¹ R

/-! ### The form of a dissipative matrix -/

omit [DecidableEq V] in
/-- The imaginary part of the form of a dissipative matrix is not positive. -/
private theorem caps_form_im {A : Matrix V V ℂ} (hA : Dissipative A) (x : V → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im ≤ 0 := by
  have h := hA.dotProduct_mulVec_nonneg x
  have h2 : star x ⬝ᵥ (Aᴴ *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ x)) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, h2, smul_eq_mul] at h
  generalize star x ⬝ᵥ (A *ᵥ x) = q at h ⊢
  have e1 : star q - q = (2 * Complex.I) * ((-q.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
    ring
  rw [e1, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)] at h
  exact neg_nonneg.1 (Complex.zero_le_real.1 h)

omit [DecidableEq V] in
/-- `⟨x, x⟩` is the sum of the squares. -/
private theorem caps_dot_self (x : V → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- The form at the height `v`. -/
private theorem caps_form_sub {A : Matrix V V ℂ} (hA : Dissipative A) (v : ℝ) (x : V → ℂ) :
    (star x ⬝ᵥ ((A - (Complex.I * v) • 1) *ᵥ x)).im ≤ -(v * ∑ i, ‖x i‖ ^ 2) := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, caps_dot_self,
    Complex.sub_im, smul_eq_mul]
  have e : ∀ s : ℝ, (Complex.I * (v : ℂ) * (s : ℂ)).im = v * s := fun s => by
    simp [Complex.mul_im]
  rw [e]
  linarith [caps_form_im hA x]

/-- A dissipative matrix is invertible at every positive height. -/
private theorem caps_isUnit {A : Matrix V V ℂ} (hA : Dissipative A) {v : ℝ} (hv : 0 < v) :
    IsUnit (A - (Complex.I * v) • 1).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, h⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h1 := caps_form_sub hA v x
  rw [h, dotProduct_zero, Complex.zero_im] at h1
  have h2 : ∑ i, ‖x i‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h2
  exact hx (funext fun i => by simpa using h2 i (Finset.mem_univ i))

/-- The form of the inverse at the height `v`. -/
private theorem caps_inv_form {A : Matrix V V ℂ} (hA : Dissipative A) {v : ℝ} (hv : 0 < v)
    (z : V → ℂ) :
    v * ∑ i, ‖((A - (Complex.I * v) • 1)⁻¹ *ᵥ z) i‖ ^ 2 ≤
      (star z ⬝ᵥ ((A - (Complex.I * v) • 1)⁻¹ *ᵥ z)).im := by
  have h1 := caps_form_sub hA v ((A - (Complex.I * v) • 1)⁻¹ *ᵥ z)
  rw [mulVec_mulVec _ (A - (Complex.I * v) • 1), mul_nonsing_inv _ (caps_isUnit hA hv),
    one_mulVec, star_dotProduct, Complex.star_def, Complex.conj_im] at h1
  linarith

/-- The diagonal entry of the inverse dominates `v` times the square of its column. -/
private theorem caps_inv_diag {A : Matrix V V ℂ} (hA : Dissipative A) {v : ℝ} (hv : 0 < v)
    (j : V) :
    v * ∑ i, ‖(A - (Complex.I * v) • 1)⁻¹ i j‖ ^ 2 ≤
      ((A - (Complex.I * v) • 1)⁻¹ j j).im := by
  have h := caps_inv_form hA hv (Pi.single j 1)
  rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct] at h
  simpa only [col_apply] using h

/-- The diagonal entries of the inverse have nonnegative imaginary part. -/
private theorem caps_im_nonneg {A : Matrix V V ℂ} (hA : Dissipative A) {v : ℝ} (hv : 0 < v)
    (j : V) : 0 ≤ ((A - (Complex.I * v) • 1)⁻¹ j j).im :=
  (mul_nonneg hv.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (caps_inv_diag hA hv j)

/-- They are positive. -/
private theorem caps_im_pos {A : Matrix V V ℂ} (hA : Dissipative A) {v : ℝ} (hv : 0 < v)
    (j : V) : 0 < ((A - (Complex.I * v) • 1)⁻¹ j j).im := by
  refine lt_of_lt_of_le (mul_pos hv ?_) (caps_inv_diag hA hv j)
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ?_
  by_contra hc
  push Not at hc
  have h0 : ∀ i, (A - (Complex.I * v) • 1)⁻¹ i j = 0 := fun i => by
    have h2 := le_antisymm (hc i (Finset.mem_univ i)) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  have h1 := congrFun (congrFun (mul_nonsing_inv _ (caps_isUnit hA hv)) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp only [h0, mul_zero, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- The trace of the imaginary part controls the inverse on every vector. -/
private theorem caps_trace {A : Matrix V V ℂ} (hA : Dissipative A) {v : ℝ} (hv : 0 < v)
    (z : V → ℂ) :
    v * ∑ i, ‖((A - (Complex.I * v) • 1)⁻¹ *ᵥ z) i‖ ^ 2 ≤
      (((A - (Complex.I * v) • 1)⁻¹).trace).im * ∑ i, ‖z i‖ ^ 2 := by
  have hd := caps_inv_diag hA hv
  generalize (A - (Complex.I * v) • 1)⁻¹ = G at hd ⊢
  have hcs : ∀ i, ‖(G *ᵥ z) i‖ ^ 2 ≤ (∑ j, ‖G i j‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 := fun i => by
    have h1 : ‖(G *ᵥ z) i‖ ≤ ∑ j, ‖G i j‖ * ‖z j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have htr : v * ∑ i, ∑ j, ‖G i j‖ ^ 2 ≤ G.trace.im := by
    rw [Finset.sum_comm, Finset.mul_sum, trace, Complex.im_sum]
    exact Finset.sum_le_sum fun j _ => by simpa only [diag_apply] using hd j
  calc v * ∑ i, ‖(G *ᵥ z) i‖ ^ 2
      ≤ v * ∑ i, (∑ j, ‖G i j‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcs i) hv.le
    _ = (v * ∑ i, ∑ j, ‖G i j‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ G.trace.im * ∑ j, ‖z j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right htr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- When the inverse of a dissipative matrix is not bounded by `1/v`, the trace of the imaginary
part at the height `v` is at least `1/(4v)`, §51.2 [sub:screen-2]. -/
theorem trace_cap {A : Matrix V V ℂ} (hA : Dissipative A) {v : ℝ} (hv : 0 < v)
    (h : ¬ InvLe A v⁻¹) :
    IsUnit (A - (Complex.I * v) • 1).det ∧
      1 / (4 * v) ≤ (((A - (Complex.I * v) • 1)⁻¹).trace).im := by
  have hu := caps_isUnit hA hv
  refine ⟨hu, ?_⟩
  -- a vector on which `A` is smaller than `v`
  obtain ⟨x, hx, hAx⟩ : ∃ x : V → ℂ, x ≠ 0 ∧
      ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ v ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
    by_cases hd : A.det = 0
    · obtain ⟨x, hx, h0⟩ := exists_mulVec_eq_zero_iff.2 hd
      refine ⟨x, hx, ?_⟩
      have e : ∑ i, ‖(A *ᵥ x) i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [h0]
      rw [e]
      positivity
    · have hA' : IsUnit A.det := isUnit_iff_ne_zero.2 hd
      have h' : ¬ OpLe A⁻¹ v⁻¹ := fun h' => h ⟨hA', h'⟩
      obtain ⟨w, hw⟩ := not_forall.1 h'
      rw [not_le, inv_mul_lt_iff₀ hv] at hw
      refine ⟨A⁻¹ *ᵥ w, fun h0 => ?_, ?_⟩
      · rw [h0] at hw
        have e : vlen (0 : V → ℂ) = 0 := by simp [vlen]
        rw [e, mul_zero] at hw
        exact absurd hw (not_lt.2 (Real.sqrt_nonneg _))
      · rw [mulVec_mulVec _ A, mul_nonsing_inv _ hA', one_mulVec]
        have h2 := pow_le_pow_left₀ (show 0 ≤ vlen w from Real.sqrt_nonneg _) hw.le 2
        unfold vlen at h2
        rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
  have h1 := caps_trace hA hv ((A - (Complex.I * v) • 1) *ᵥ x)
  have hGx : (A - (Complex.I * v) • 1)⁻¹ *ᵥ ((A - (Complex.I * v) • 1) *ᵥ x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [hGx] at h1
  have hX : 0 < ∑ i, ‖x i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
  have hZ : ∑ i, ‖((A - (Complex.I * v) • 1) *ᵥ x) i‖ ^ 2 ≤
      4 * v ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
    have e : ∀ i, ‖((A - (Complex.I * v) • 1) *ᵥ x) i‖ ^ 2 ≤
        2 * ‖(A *ᵥ x) i‖ ^ 2 + 2 * v ^ 2 * ‖x i‖ ^ 2 := fun i => by
      have e1 : ((A - (Complex.I * v) • 1) *ᵥ x) i = (A *ᵥ x) i - Complex.I * v * x i := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have e2 : ‖Complex.I * v * x i‖ = v * ‖x i‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hv.le]
      have h3 := norm_sub_le ((A *ᵥ x) i) (Complex.I * v * x i)
      rw [e2, ← e1] at h3
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg (‖(A *ᵥ x) i‖ - v * ‖x i‖)]
    refine (Finset.sum_le_sum fun i _ => e i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have h0 : 0 ≤ (((A - (Complex.I * v) • 1)⁻¹).trace).im := by
    rw [trace, Complex.im_sum]
    exact Finset.sum_nonneg fun j _ => caps_im_nonneg hA hv j
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hZ h0)
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (mul_pos hv hX)
  nlinarith

/-! ### One Gaussian coordinate -/

omit [Fintype V] in
/-- A real shift of the diagonal keeps a matrix dissipative. -/
private theorem caps_diss_diag {A : Matrix V V ℂ} (hA : Dissipative A) (d : V → ℝ) :
    Dissipative (A + diagonal fun x => (d x : ℂ)) := by
  have h : (A + diagonal fun x => (d x : ℂ))ᴴ - (A + diagonal fun x => (d x : ℂ)) =
      Aᴴ - A := by
    have e : star (fun x => (d x : ℂ)) = fun x => (d x : ℂ) :=
      funext fun x => Complex.conj_ofReal _
    rw [conjTranspose_add, diagonal_conjTranspose, e]
    abel
  unfold Dissipative
  rw [h]
  exact hA

/-- The diagonal entry after a change of the diagonal at the same site. -/
private theorem caps_rank_one {B : Matrix V V ℂ} (hB : IsUnit B.det) (j : V) (t : ℂ)
    (hBt : IsUnit (B + diagonal (Pi.single j t)).det) (hg : B⁻¹ j j ≠ 0) :
    (B + diagonal (Pi.single j t))⁻¹ j j = ((B⁻¹ j j)⁻¹ + t)⁻¹ := by
  set w := (B + diagonal (Pi.single j t))⁻¹ *ᵥ Pi.single j 1 with hw
  have hwj : w j = (B + diagonal (Pi.single j t))⁻¹ j j := by
    rw [hw, mulVec_single_one, col_apply]
  have h1 : (B + diagonal (Pi.single j t)) *ᵥ w = Pi.single j 1 := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ hBt, one_mulVec]
  have h2 : diagonal (Pi.single j t) *ᵥ w = (t * w j) • Pi.single j 1 := by
    funext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, zero_mul, mul_zero]
  have h3 : B *ᵥ w = (1 - t * w j) • Pi.single j 1 := by
    rw [add_mulVec, h2] at h1
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq h1
  have h4 : w = (1 - t * w j) • (B⁻¹ *ᵥ Pi.single j 1) := by
    have h5 := congrArg (fun z => B⁻¹ *ᵥ z) h3
    simp only [mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec, mulVec_smul] at h5
    exact h5
  have h6 : w j = (1 - t * w j) * B⁻¹ j j := by
    have h7 := congrFun h4 j
    rwa [Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at h7
  rw [← hwj]
  refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hg ?_)
  rw [one_mul, mul_assoc, add_mul, inv_mul_cancel₀ hg]
  linear_combination h6

/-- The Poisson integral of one Gaussian coordinate of variance `1/M`. -/
private theorem caps_poisson {M a b : ℝ} (hM : 0 < M) (hb : 0 < b) :
    ∫⁻ y, ENNReal.ofReal (b / ((y / Real.sqrt M - a) ^ 2 + b ^ 2)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  generalize Real.sqrt M = s at hs ⊢
  have hsb : s * b ≠ 0 := (mul_pos hs hb).ne'
  have e : (fun y => b / ((y / s - a) ^ 2 + b ^ 2)) =
      fun y => b⁻¹ * (1 + ((y - a * s) / (s * b)) ^ 2)⁻¹ := by
    funext y
    have h1 : 0 < (y / s - a) ^ 2 + b ^ 2 := by positivity
    have h2 : 1 + ((y - a * s) / (s * b)) ^ 2 = ((y / s - a) ^ 2 + b ^ 2) / b ^ 2 := by
      field_simp
      ring
    rw [h2, inv_div]
    field_simp
  have hi : Integrable fun y => b / ((y / s - a) ^ 2 + b ^ 2) := by
    rw [e]
    exact ((integrable_inv_one_add_sq.comp_div hsb).comp_sub_right (a * s)).const_mul _
  have hint : ∫ y, b / ((y / s - a) ^ 2 + b ^ 2) = s * Real.pi := by
    rw [e, integral_const_mul,
      integral_sub_right_eq_self (fun y : ℝ => (1 + (y / (s * b)) ^ 2)⁻¹) (a * s),
      Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) (s * b),
      integral_univ_inv_one_add_sq, abs_of_pos (mul_pos hs hb), smul_eq_mul]
    field_simp
  have hpdf : ∀ y, gaussianPDF 0 1 y ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := fun y => by
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    rw [NNReal.coe_one, mul_one, mul_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ (y - 0) ^ 2 := sq_nonneg _
    linarith
  have hf : Measurable fun y => ENNReal.ofReal (b / ((y / s - a) ^ 2 + b ^ 2)) := by
    fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf]
  calc ∫⁻ y, (gaussianPDF 0 1 * fun y => ENNReal.ofReal (b / ((y / s - a) ^ 2 + b ^ 2))) y
      ≤ ∫⁻ y, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
          ENNReal.ofReal (b / ((y / s - a) ^ 2 + b ^ 2)) :=
        lintegral_mono fun y => mul_le_mul' (hpdf y) le_rfl
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ENNReal.ofReal (s * Real.pi) := by
        rw [lintegral_const_mul _ hf, ← ofReal_integral_eq_lintegral_ofReal hi
          (Filter.Eventually.of_forall fun y => by positivity), hint]
    _ = ENNReal.ofReal (Real.sqrt (Real.pi / 2) * s) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine congrArg ENNReal.ofReal ?_
        have h1 : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
          rw [← Real.sqrt_mul (by positivity),
            show Real.pi / 2 * (2 * Real.pi) = Real.pi * Real.pi by ring,
            Real.sqrt_mul_self Real.pi_pos.le]
        have h2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        rw [inv_mul_eq_iff_eq_mul₀ h2]
        linear_combination (-s) * h1

/-- The mean of one diagonal entry over the Gaussian coordinate at the same site. -/
theorem site_mean {A : Matrix V V ℂ} (hA : Dissipative A) {M v : ℝ} (hM : 0 < M) (hv : 0 < v)
    (j : V) :
    ∫⁻ y, ENNReal.ofReal (((A + diagonal (Pi.single j ((y / Real.sqrt M : ℝ) : ℂ)) -
      (Complex.I * v) • 1)⁻¹ j j).im) ∂gaussianReal 0 1 ≤
        ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) := by
  have hu := caps_isUnit hA hv
  have hgp := caps_im_pos hA hv j
  have hg : (A - (Complex.I * v) • 1)⁻¹ j j ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_im] at hgp
    exact lt_irrefl _ hgp
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ((A - (Complex.I * v) • 1)⁻¹ j j)⁻¹ := ⟨_, rfl⟩
  have hwim : w.im < 0 := by
    rw [hw, Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hgp) (Complex.normSq_pos.2 hg)
  have key : ∀ y : ℝ, ((A + diagonal (Pi.single j ((y / Real.sqrt M : ℝ) : ℂ)) -
      (Complex.I * v) • 1)⁻¹ j j).im =
        -w.im / ((y / Real.sqrt M - -w.re) ^ 2 + (-w.im) ^ 2) := fun y => by
    have e : A + diagonal (Pi.single j ((y / Real.sqrt M : ℝ) : ℂ)) - (Complex.I * v) • 1 =
        (A - (Complex.I * v) • 1) + diagonal (Pi.single j ((y / Real.sqrt M : ℝ) : ℂ)) :=
      add_sub_right_comm _ _ _
    have hu' : IsUnit ((A - (Complex.I * v) • 1) +
        diagonal (Pi.single j ((y / Real.sqrt M : ℝ) : ℂ))).det := by
      have e' : (Pi.single j ((y / Real.sqrt M : ℝ) : ℂ) : V → ℂ) =
          fun x => ((Pi.single j (y / Real.sqrt M) : V → ℝ) x : ℂ) :=
        funext fun x => (Pi.apply_single (fun _ (r : ℝ) => (r : ℂ))
          (fun _ => Complex.ofReal_zero) j (y / Real.sqrt M) x).symm
      rw [← e, e']
      exact caps_isUnit (caps_diss_diag hA _) hv
    rw [e, caps_rank_one hu j _ hu' hg, ← hw, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    ring
  simp_rw [key]
  exact caps_poisson hM (neg_pos.2 hwim)

/-! ### The bound of the inverse -/

/-- The entries of the inverse of a measurable family of matrices are measurable. -/
private theorem caps_measurable_inv {α : Type*} [MeasurableSpace α] {F : α → Matrix V V ℂ}
    (hF : ∀ x y, Measurable fun r => F r x y) (i j : V) : Measurable fun r => (F r)⁻¹ i j := by
  have hdet : ∀ G : α → Matrix V V ℂ, (∀ x y, Measurable fun r => G r x y) →
      Measurable fun r => (G r).det := fun G hG => by
    simp only [det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => hG _ _)
  have e : (fun r => (F r)⁻¹ i j) =
      fun r => ((F r).det)⁻¹ * ((F r).updateRow j (Pi.single i 1)).det := by
    funext r
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  rw [e]
  refine (hdet F hF).inv.mul (hdet _ fun x y => ?_)
  rcases eq_or_ne x j with rfl | h
  · simp only [updateRow_self]
    exact measurable_const
  · simp only [updateRow_ne h]
    exact hF x y

/-- (51.3) [eq:P78] for a law of parameters and field which is, at each site, at most a law of mass
`Λ` with an independent Gaussian coordinate there. The matrix is `B(θ) + X/√M` with `B(θ)`
dissipative; the bound is linear in `v`. -/
theorem inverse_cap {Θ : Type*} [MeasurableSpace Θ] {μ : Measure (Θ × (V → ℝ))} {M v Λ : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hΛ : 0 ≤ Λ) (B : Θ → Matrix V V ℂ)
    (hB : ∀ x y, Measurable fun θ => B θ x y) (hd : ∀ θ, Dissipative (B θ))
    (hμ : ∀ j : V, ∃ ρ : Measure (Θ × (V → ℝ)), ρ Set.univ ≤ ENNReal.ofReal Λ ∧
      μ ≤ (ρ.prod (gaussianReal 0 1)).map fun r => (r.1.1, Function.update r.1.2 j r.2)) :
    μ {r | ¬ InvLe (B r.1 + diagonal fun x => ((r.2 x / Real.sqrt M : ℝ) : ℂ)) v⁻¹} ≤
      ENNReal.ofReal (4 * v * Fintype.card V * (Real.sqrt (Real.pi / 2) * Real.sqrt M) * Λ) := by
  obtain ⟨F, hFdef⟩ : ∃ F : Θ × (V → ℝ) → Matrix V V ℂ,
      F = fun r => B r.1 + diagonal fun x => ((r.2 x / Real.sqrt M : ℝ) : ℂ) := ⟨_, rfl⟩
  have hFa : ∀ r, F r = B r.1 + diagonal fun x => ((r.2 x / Real.sqrt M : ℝ) : ℂ) :=
    fun r => by rw [hFdef]
  have hF : ∀ r, Dissipative (F r) := fun r => by
    rw [hFa]; exact caps_diss_diag (hd r.1) _
  have hg : ∀ j, Measurable fun r =>
      ENNReal.ofReal (((F r - (Complex.I * v) • 1)⁻¹ j j).im) := fun j => by
    refine ENNReal.measurable_ofReal.comp (Complex.measurable_im.comp
      (caps_measurable_inv (fun x y => ?_) j j))
    have h2 : Measurable fun r : Θ × (V → ℝ) =>
        (diagonal fun x => ((r.2 x / Real.sqrt M : ℝ) : ℂ)) x y := by
      rcases eq_or_ne x y with rfl | h
      · simp only [diagonal_apply_eq]
        exact Complex.measurable_ofReal.comp
          (((measurable_pi_apply x).comp measurable_snd).div_const _)
      · simp only [diagonal_apply_ne _ h]
        exact measurable_const
    simp only [hFa, Matrix.sub_apply, Matrix.add_apply]
    exact (((hB x y).comp measurable_fst).add h2).sub measurable_const
  have hsub : {r : Θ × (V → ℝ) | ¬ InvLe (F r) v⁻¹} ⊆
      {r | ENNReal.ofReal (1 / (4 * v)) ≤
        ∑ j, ENNReal.ofReal (((F r - (Complex.I * v) • 1)⁻¹ j j).im)} := fun r hr => by
    have h := (trace_cap (hF r) hv hr).2
    rw [Set.mem_ofPred_eq,
      ← ENNReal.ofReal_sum_of_nonneg fun j _ => caps_im_nonneg (hF r) hv j]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    simp only [trace, Complex.im_sum, diag_apply]
  have hj : ∀ j, ∫⁻ r, ENNReal.ofReal (((F r - (Complex.I * v) • 1)⁻¹ j j).im) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) * ENNReal.ofReal Λ := fun j => by
    obtain ⟨ρ, hρ, hle⟩ := hμ j
    have : IsFiniteMeasure ρ := ⟨hρ.trans_lt ENNReal.ofReal_lt_top⟩
    have hφ : Measurable fun r : (Θ × (V → ℝ)) × ℝ =>
        (r.1.1, Function.update r.1.2 j r.2) := by
      refine measurable_fst.fst.prodMk (Measurable.of_eval fun i => ?_)
      rcases eq_or_ne i j with rfl | h
      · simp only [Function.update_self]
        exact measurable_snd
      · simp only [Function.update_of_ne h]
        exact (measurable_pi_apply i).comp measurable_fst.snd
    refine (lintegral_mono' hle le_rfl).trans ?_
    have hgφ : Measurable fun r : (Θ × (V → ℝ)) × ℝ =>
        ENNReal.ofReal (((F (r.1.1, Function.update r.1.2 j r.2) -
          (Complex.I * v) • 1)⁻¹ j j).im) := (hg j).comp hφ
    rw [lintegral_map (hg j) hφ, lintegral_prod _ hgφ.aemeasurable]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal
      (Real.sqrt (Real.pi / 2) * Real.sqrt M)) fun q => ?_).trans ?_
    · have e : ∀ y : ℝ, F (q.1, Function.update q.2 j y) =
          F (q.1, Function.update q.2 j 0) +
            diagonal (Pi.single j ((y / Real.sqrt M : ℝ) : ℂ)) := fun y => by
        ext x z
        rcases eq_or_ne x z with rfl | hxz
        · rcases eq_or_ne x j with rfl | hx
          · simp [hFa]
          · simp [hFa, Function.update_of_ne hx, Pi.single_eq_of_ne hx]
        · simp [hFa, hxz]
      exact (lintegral_congr fun y => by rw [e y]).trans_le (site_mean (hF _) hM hv j)
    · rw [lintegral_const]
      exact mul_le_mul' le_rfl hρ
  have hm := mul_meas_ge_le_lintegral₀ (μ := μ)
    (Finset.measurable_sum Finset.univ fun j _ => hg j).aemeasurable
    (ENNReal.ofReal (1 / (4 * v)))
  have hsum : ∫⁻ r, ∑ j, ENNReal.ofReal (((F r - (Complex.I * v) • 1)⁻¹ j j).im) ∂μ ≤
      (Fintype.card V : ℝ≥0∞) *
        (ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) * ENNReal.ofReal Λ) := by
    rw [lintegral_finsetSum _ fun j _ => hg j]
    refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : ENNReal.ofReal (4 * v) * ENNReal.ofReal (1 / (4 * v)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
      ENNReal.ofReal_one]
  have hset : {r : Θ × (V → ℝ) |
      ¬ InvLe (B r.1 + diagonal fun x => ((r.2 x / Real.sqrt M : ℝ) : ℂ)) v⁻¹} =
        {r | ¬ InvLe (F r) v⁻¹} := by
    simp only [hFa]
  rw [hset]
  refine (measure_mono hsub).trans ?_
  rw [← one_mul (μ _), ← h1, mul_assoc]
  refine (mul_le_mul' le_rfl (hm.trans hsum)).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

/-! ### The operator on the torus -/

/-- `HasCap` is `InvLe` of the matrix `H - E - i diag(a)`. -/
private theorem caps_hasCap_iff {N : ℕ} [NeZero N] (E R : ℝ) (w a : Site N → ℝ) :
    HasCap E R w a ↔
      InvLe (Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N w) a E 0) R := by
  unfold HasCap InvLe
  rw [Anderson2D.Transmission.scatResolvent_eq]

/-- The matrix of the torus with a potential is symmetric. -/
private theorem caps_torusHam_symm {N : ℕ} [NeZero N] (w : Site N → ℝ) (x y : Site N) :
    Anderson2D.Sampling.torusHam N w x y = Anderson2D.Sampling.torusHam N w y x := by
  have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h : Anderson2D.hopping N x y = Anderson2D.hopping N y x := by
    simp only [Anderson2D.hopping, Matrix.of_apply, h₁, h₂]
    ring
  have hd : diagonal w x y = diagonal w y x := by
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ hxy.symm]
  simp only [Anderson2D.Sampling.torusHam, Matrix.add_apply, Matrix.map_apply, h, hd]

/-- The form of `inverse_cap` for the operator `H - E - i diag(a)` on the torus, with real shifts
`s` and strengths `a ≥ 0` which depend on the parameters, and with `v = e^{-C u}`. -/
theorem torus_cap {N : ℕ} [NeZero N] {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure (Θ × (Site N → ℝ))} {M E C u Λ : ℝ} (hM : 0 < M) (hΛ : 0 ≤ Λ)
    (s a : Θ → Site N → ℝ) (hs : ∀ x, Measurable fun θ => s θ x)
    (ha : ∀ x, Measurable fun θ => a θ x) (ha0 : ∀ θ x, 0 ≤ a θ x)
    (hμ : ∀ j : Site N, ∃ ρ : Measure (Θ × (Site N → ℝ)), ρ Set.univ ≤ ENNReal.ofReal Λ ∧
      μ ≤ (ρ.prod (gaussianReal 0 1)).map fun r => (r.1.1, Function.update r.1.2 j r.2)) :
    μ {r | ¬ HasCap E (Real.exp (C * u)) (fun x => r.2 x / Real.sqrt M + s r.1 x) (a r.1)} ≤
      ENNReal.ofReal (4 * (N : ℝ) ^ 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt M) * Λ *
        Real.exp (-(C * u))) := by
  obtain ⟨B, hBdef⟩ : ∃ B : Θ → Matrix (Site N) (Site N) ℂ, B = fun θ =>
      Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N (s θ)) (a θ) E 0 :=
    ⟨_, rfl⟩
  have hsplit : ∀ (X : Site N → ℝ) (θ : Θ),
      Anderson2D.Transmission.scatArg
        (Anderson2D.Sampling.torusHam N fun z => X z / Real.sqrt M + s θ z) (a θ) E 0 =
          B θ + diagonal fun z => ((X z / Real.sqrt M : ℝ) : ℂ) := fun X θ => by
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · simp [hBdef, Anderson2D.Transmission.scatArg, Anderson2D.Sampling.torusHam]
      ring
    · simp [hBdef, Anderson2D.Transmission.scatArg, Anderson2D.Sampling.torusHam, hxy]
  have hB : ∀ x y, Measurable fun θ => B θ x y := fun x y => by
    have h1 : Measurable fun θ => diagonal (s θ) x y := by
      rcases eq_or_ne x y with rfl | hxy
      · simp only [diagonal_apply_eq]
        exact hs x
      · simp only [diagonal_apply_ne _ hxy]
        exact measurable_const
    have h2 : Measurable fun θ => diagonal (fun z => ((a θ z : ℝ) : ℂ)) x y := by
      rcases eq_or_ne x y with rfl | hxy
      · simp only [diagonal_apply_eq]
        exact Complex.measurable_ofReal.comp (ha x)
      · simp only [diagonal_apply_ne _ hxy]
        exact measurable_const
    simp only [hBdef, Anderson2D.Transmission.scatArg, Anderson2D.Sampling.torusHam,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, smul_eq_mul]
    exact (((Complex.measurable_ofReal.comp (measurable_const.add h1)).sub measurable_const).sub
      (measurable_const.mul h2)).sub measurable_const
  have hd : ∀ θ, Dissipative (B θ) := fun θ => by
    have h : (B θ)ᴴ - B θ = (2 * Complex.I) • diagonal fun z => ((a θ z : ℝ) : ℂ) := by
      ext x y
      have hsym := caps_torusHam_symm (s θ) y x
      rcases eq_or_ne x y with rfl | hxy
      · simp [hBdef, Anderson2D.Transmission.scatArg, conjTranspose_apply]
        ring
      · simp [hBdef, Anderson2D.Transmission.scatArg, conjTranspose_apply, hxy, hsym]
    unfold Dissipative
    rw [h, inv_smul_smul₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    exact posSemidef_diagonal_iff.2 fun z => Complex.zero_le_real.2 (ha0 θ z)
  have h := inverse_cap (μ := μ) hM (Real.exp_pos (-(C * u))) hΛ B hB hd hμ
  have hv : (Real.exp (-(C * u)))⁻¹ = Real.exp (C * u) := by rw [Real.exp_neg, inv_inv]
  rw [hv] at h
  have hset : {r : Θ × (Site N → ℝ) | ¬ HasCap E (Real.exp (C * u))
        (fun x => r.2 x / Real.sqrt M + s r.1 x) (a r.1)} =
      {r | ¬ InvLe (B r.1 + diagonal fun x => ((r.2 x / Real.sqrt M : ℝ) : ℂ))
        (Real.exp (C * u))} := by
    ext r
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, caps_hasCap_iff, hsplit]
  rw [hset]
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  have hc : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  rw [hc]
  ring

end AndersonEdge.Screen
