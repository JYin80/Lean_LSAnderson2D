module

public import Anderson2D.Flow.Response

/-!
# White-noise, drift and smoothing bounds of the response

The covariance bounds (5.14) for `ξ` and `u`, the drift bounds (5.15)–(5.16) with the explicit
constant `C_q = (2 + q)/(1 − q)²`, and the smoothing bounds (5.17) for `C` and `C*` from the
weighted bound `‖C‖_{4/3,c→4,c} ≤ 𝒜²`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-! ### The Neumann series in `L²(c)` -/

/-- The triangle inequality in `L²(c)`. -/
private theorem white_sqrt_add {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (f g : Site l → ℂ) :
    Real.sqrt (∑ a, c a * ‖(f + g) a‖ ^ 2) ≤
      Real.sqrt (∑ a, c a * ‖f a‖ ^ 2) + Real.sqrt (∑ a, c a * ‖g a‖ ^ 2) := by
  have e : ∀ v : Site l → ℂ, Real.sqrt (∑ a, c a * ‖v a‖ ^ 2) =
      ‖WithLp.toLp 2 (fun a => (Real.sqrt (c a) : ℂ) * v a)‖ := fun v => by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [PiLp.toLp_apply, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hc a)]
  have hadd : (fun a => (Real.sqrt (c a) : ℂ) * (f + g) a) =
      (fun a => (Real.sqrt (c a) : ℂ) * f a) + fun a => (Real.sqrt (c a) : ℂ) * g a := by
    funext a
    simp [mul_add]
  rw [e, e, e, hadd, WithLp.toLp_add]
  exact norm_add_le _ _

/-- The Neumann bound `‖(1 − M)⁻¹‖ ≤ 1/(1 − q)` in `L²(c)` when `‖M‖ ≤ q < 1` there. -/
private theorem white_neumann {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {M : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hM : ∀ f : Site l → ℂ, ∑ a, c a * ‖(M *ᵥ f) a‖ ^ 2 ≤ q ^ 2 * ∑ a, c a * ‖f a‖ ^ 2)
    (hdet : IsUnit (1 - M).det) (f : Site l → ℂ) :
    Real.sqrt (∑ a, c a * ‖((1 - M)⁻¹ *ᵥ f) a‖ ^ 2) ≤
      Real.sqrt (∑ a, c a * ‖f a‖ ^ 2) / (1 - q) := by
  set v := (1 - M)⁻¹ *ᵥ f with hv
  have hfix : f + M *ᵥ v = v := by
    have h1 : (1 - M) *ᵥ v = f := by
      rw [hv, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at h1
    exact h1.symm
  have hMv : Real.sqrt (∑ a, c a * ‖(M *ᵥ v) a‖ ^ 2) ≤
      q * Real.sqrt (∑ a, c a * ‖v a‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hM v)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.1]
  have htri := white_sqrt_add hc f (M *ᵥ v)
  rw [hfix] at htri
  rw [le_div_iff₀ (sub_pos.mpr hq.2)]
  linarith

/-! ### Reversible matrices -/

/-- Reversibility `Mᵀ diag(w) = diag(w) M` passes to the inverse of `1 − M`. -/
private theorem white_rev_inv {w : Site l → ℂ} {M : Matrix (Site l) (Site l) ℂ}
    (hM : Mᵀ * diagonal w = diagonal w * M) (hdet : IsUnit (1 - M).det) :
    ((1 - M)⁻¹)ᵀ * diagonal w = diagonal w * (1 - M)⁻¹ := by
  have h1 : (1 - M)ᵀ * diagonal w = diagonal w * (1 - M) := by
    rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hM]
  have h2 : (1 - M) * (1 - M)⁻¹ = 1 := mul_nonsing_inv _ hdet
  calc ((1 - M)⁻¹)ᵀ * diagonal w
      = ((1 - M)⁻¹)ᵀ * diagonal w * ((1 - M) * (1 - M)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((1 - M)⁻¹)ᵀ * ((1 - M)ᵀ * diagonal w) * (1 - M)⁻¹ := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = ((1 - M) * (1 - M)⁻¹)ᵀ * diagonal w * (1 - M)⁻¹ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = diagonal w * (1 - M)⁻¹ := by rw [h2, transpose_one, Matrix.one_mul]

/-- A product of commuting reversible matrices is reversible. -/
private theorem white_rev_mul {w : Site l → ℂ} {K L : Matrix (Site l) (Site l) ℂ}
    (hK : Kᵀ * diagonal w = diagonal w * K) (hL : Lᵀ * diagonal w = diagonal w * L)
    (hc : L * K = K * L) : (K * L)ᵀ * diagonal w = diagonal w * (K * L) := by
  rw [transpose_mul, Matrix.mul_assoc, hK, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, hc]

/-- The entries of a reversible matrix satisfy `w_a K_ab = w_b K_ba`. -/
private theorem white_rev_apply {w : Site l → ℂ} {K : Matrix (Site l) (Site l) ℂ}
    (h : Kᵀ * diagonal w = diagonal w * K) (a b : Site l) : w a * K a b = w b * K b a := by
  have := congrFun (congrFun h a) b
  rw [mul_diagonal, diagonal_mul, transpose_apply] at this
  rw [← this, mul_comm]

/-- The column of a reversible `K` at `a`, divided by `c_a`, has the squared `L²(c)` norm of the
row of `K` at `a` in the dual weight. -/
private theorem white_row {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {K : Matrix (Site l) (Site l) ℂ}
    (hK : ∀ a b, (c a : ℂ) * K a b = (c b : ℂ) * K b a) (a : Site l) :
    ∑ b, c b * ‖(K *ᵥ Pi.single a ((c a : ℂ)⁻¹)) b‖ ^ 2 = ∑ b, ‖K a b‖ ^ 2 / c b := by
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := congrArg (‖·‖) (hK a b)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc a),
    abs_of_pos (hc b)] at h1
  have h2 : (K *ᵥ Pi.single a ((c a : ℂ)⁻¹)) b = K b a * (c a : ℂ)⁻¹ :=
    dotProduct_single _ _ _
  have h3 : ‖K b a‖ = c a * ‖K a b‖ / c b := by
    rw [eq_div_iff (hc b).ne', mul_comm, h1]
  have ha := (hc a).ne'
  have hb := (hc b).ne'
  rw [h2, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc a), h3]
  field_simp

/-! ### The response matrices -/

/-- Entries of `K Z(j)`. -/
private theorem white_mulVec_Zdir (d : RespData l) (K : Matrix (Site l) (Site l) ℂ)
    (a j : Site l) :
    (K *ᵥ d.Zdir j) a = K a j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
  simp only [mulVec, dotProduct, RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- `Z` is a white noise of variance `1/𝔪` in `L²(c)`: the sum over the noise directions of the
squared pairing of `f` with `K Z(j)` is `‖K f‖²_c/𝔪` for a reversible `K`. -/
private theorem white_isometry (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    {K : Matrix (Site l) (Site l) ℂ}
    (hK : ∀ a b, (d.mass a : ℂ) * K a b = (d.mass b : ℂ) * K b a) (f : Site l → ℂ) :
    ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * (K *ᵥ d.Zdir j) a‖ ^ 2 =
      (∑ j, d.mass j * ‖(K *ᵥ f) j‖ ^ 2) / d.m := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  set z : ℝ := 1 / Real.sqrt (d.m * d.mass j) with hz
  have hsum : ∑ a, (d.mass a : ℂ) * f a * (K *ᵥ d.Zdir j) a =
      ((d.mass j * z : ℝ) : ℂ) * (K *ᵥ f) j := by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [white_mulVec_Zdir, ← hz, Complex.ofReal_mul]
    linear_combination (f a * (z : ℂ)) * hK a j
  have hz2 : z ^ 2 = 1 / (d.m * d.mass j) := by
    rw [hz, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hmass j)).le]
  have hmj := (hmass j).ne'
  have hm0 := hm.ne'
  rw [hsum, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hz2]
  field_simp

/-- The pointwise form of `white_isometry`. -/
private theorem white_point (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    {K : Matrix (Site l) (Site l) ℂ}
    (hK : ∀ a b, (d.mass a : ℂ) * K a b = (d.mass b : ℂ) * K b a) (a : Site l) :
    ∑ j, ‖(K *ᵥ d.Zdir j) a‖ ^ 2 =
      (∑ b, d.mass b * ‖(K *ᵥ Pi.single a ((d.mass a : ℂ)⁻¹)) b‖ ^ 2) / d.m := by
  rw [← white_isometry d hm hmass hK]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, mul_inv_cancel₀, one_mul]
    exact Complex.ofReal_ne_zero.mpr (hmass a).ne'
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero, zero_mul]
  · simp

/-- `|𝒬_ab| = c_b D_ab`. -/
private theorem white_norm_Qd (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (a b : Site l) : ‖d.Qd a b‖ = d.mass b * d.D a b := by
  have hya := hy a
  have hyb := hy b
  simp only [RespData.Qd, RespData.D, RespData.C, RespData.mass, RespData.h, of_apply, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos hβ, abs_of_pos (div_pos hyb hya), abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le,
    Real.sq_sqrt hyb.le]
  field_simp

/-- `∫_b D_ab² ≤ J₀`. -/
private theorem white_sum_sq_le (d : RespData l) (a : Site l) :
    ∑ b, d.mass b * d.D a b ^ 2 ≤ d.J 0 := by
  refine le_ciSup_of_le (Finite.bddAbove_range _) a (le_of_eq ?_)
  simp

/-- The squared `L²(c)` norm of the column `𝒬 δ_a/c_a` is `∫_b D_ab²`. -/
private theorem white_row_Qd (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hmass : ∀ a, 0 < d.mass a)
    (hK : ∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a) (a : Site l) :
    ∑ b, d.mass b * ‖(d.Qd *ᵥ Pi.single a ((d.mass a : ℂ)⁻¹)) b‖ ^ 2 =
      ∑ b, d.mass b * d.D a b ^ 2 := by
  rw [white_row hmass hK]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := (hmass b).ne'
  rw [white_norm_Qd d hm hβ hy]
  field_simp

/-- The structure of `𝒬` and `𝒮` under the gap: positive mass, reversibility of `𝒬`, `𝒮`, `𝒮𝒬`
and `𝒮² − I`, the resolvent identity, and `‖𝒮‖ ≤ 1/(1 − q)` in `L²(c)`. -/
private theorem white_core {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) :
    (∀ a, 0 < d.mass a) ∧
    (∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a) ∧
    (∀ a b, (d.mass a : ℂ) * d.S a b = (d.mass b : ℂ) * d.S b a) ∧
    (∀ a b, (d.mass a : ℂ) * (d.S * d.Qd) a b = (d.mass b : ℂ) * (d.S * d.Qd) b a) ∧
    (∀ a b, (d.mass a : ℂ) * (d.S * d.S - 1) a b = (d.mass b : ℂ) * (d.S * d.S - 1) b a) ∧
    d.S * d.Qd = d.S - 1 ∧ d.Qd * d.S = d.S - 1 ∧
    ∀ f : Site l → ℂ, Real.sqrt (∑ a, d.mass a * ‖(d.S *ᵥ f) a‖ ^ 2) ≤
      Real.sqrt (∑ a, d.mass a * ‖f a‖ ^ 2) / (1 - q) := by
  obtain ⟨-, -, -, -, -, -, hmass, -, hdet, hQ⟩ := resp_markov hH hHr d hm hβ hν hG hq hgap
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have h1 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have h2 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
  have hSQ : d.S * d.Qd = d.S - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    rw [← h1, sub_sub_cancel]
  have hQS : d.Qd * d.S = d.S - 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h2
    rw [← h2, sub_sub_cancel]
  have rQ : d.Qdᵀ * diagonal (fun a => (d.mass a : ℂ)) =
      diagonal (fun a => (d.mass a : ℂ)) * d.Qd := by
    ext a b
    have hya : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy a).ne'
    have hyb : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy b).ne'
    rw [mul_diagonal, diagonal_mul, transpose_apply]
    simp only [RespData.Qd, of_apply, RespData.mass, hGsym a b]
    push_cast
    field_simp
  have rS : d.Sᵀ * diagonal (fun a => (d.mass a : ℂ)) =
      diagonal (fun a => (d.mass a : ℂ)) * d.S := white_rev_inv rQ hdet
  have rSQ := white_rev_mul rS rQ (hQS.trans hSQ.symm)
  have rSS := white_rev_mul rS rS rfl
  have rK : (d.S * d.S - 1)ᵀ * diagonal (fun a => (d.mass a : ℂ)) =
      diagonal (fun a => (d.mass a : ℂ)) * (d.S * d.S - 1) := by
    rw [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, rSS]
  exact ⟨fun a => (hmass a).1, white_rev_apply rQ, white_rev_apply rS, white_rev_apply rSQ,
    white_rev_apply rK, hSQ, hQS,
    white_neumann (fun a => (hmass a).1.le) hq hQ hdet⟩

/-! ### The white-noise bounds -/

/-- (5.14): white-noise covariance bounds for `ξ` and `u`. -/
theorem resp_white {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) :
    (∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2)) ∧
    (∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.u j a‖ ^ 2 ≤
      q ^ 2 * (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2)) ∧
    (∀ a, ∑ j, ‖d.u j a‖ ^ 2 ≤ (∑ b, d.mass b * d.D a b ^ 2) / (d.m * (1 - q) ^ 2)) ∧
    ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ a, d.mass a * ‖∑ j, (θ j : ℂ) * d.u j a‖ ^ 2 ≤ q ^ 2 / ((1 - q) ^ 2 * d.m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hQ⟩ := resp_markov hH hHr d hm hβ hν hG hq hgap
  obtain ⟨hmass, rQ, rS, rSQ, -, -, -, hN⟩ := white_core hH hHr d hm hβ hν hG hq hgap
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hnn : ∀ v : Site l → ℂ, 0 ≤ ∑ a, d.mass a * ‖v a‖ ^ 2 := fun v =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hmass a).le (sq_nonneg _)
  -- the squared form of the Neumann bound
  have hN2 : ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖(d.S *ᵥ f) a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / (1 - q) ^ 2 := fun f => by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hN f) 2
    rwa [div_pow, Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _)] at this
  have hSQ2 : ∀ f : Site l → ℂ, ∑ a, d.mass a * ‖((d.S * d.Qd) *ᵥ f) a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖(d.Qd *ᵥ f) a‖ ^ 2) / (1 - q) ^ 2 := fun f => by
    rw [← mulVec_mulVec]
    exact hN2 _
  have hu : ∀ j a, d.u j a = -((d.S * d.Qd) *ᵥ d.Zdir j) a := fun j a => rfl
  refine ⟨fun f => ?_, fun f => ?_, fun a => ?_, fun θ hθ => ?_⟩
  · change ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * (d.S *ᵥ d.Zdir j) a‖ ^ 2 ≤ _
    rw [white_isometry d hm hmass rS f, mul_comm d.m, ← div_div]
    exact div_le_div_of_nonneg_right (hN2 f) hm.le
  · simp only [hu, mul_neg, Finset.sum_neg_distrib, norm_neg]
    rw [white_isometry d hm hmass rSQ f, mul_comm d.m, ← div_div]
    exact div_le_div_of_nonneg_right ((hSQ2 f).trans
      (div_le_div_of_nonneg_right (hQ f) (sq_nonneg _))) hm.le
  · simp only [hu, norm_neg]
    rw [white_point d hm hmass rSQ a, mul_comm d.m, ← div_div]
    refine div_le_div_of_nonneg_right ((hSQ2 _).trans_eq ?_) hm.le
    rw [white_row_Qd d hm hβ hy hmass rQ]
  · set z : Site l → ℂ := ∑ j, (θ j : ℂ) • d.Zdir j with hz
    have hsum : ∀ a, ∑ j, (θ j : ℂ) * d.u j a = -((d.S * d.Qd) *ᵥ z) a := fun a => by
      rw [hz, mulVec_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, hu, mul_neg]
    have hza : ∀ a, z a = (θ a : ℂ) * ((1 / Real.sqrt (d.m * d.mass a) : ℝ) : ℂ) := fun a => by
      simp only [hz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RespData.Zdir, mul_ite,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hNz : ∑ a, d.mass a * ‖z a‖ ^ 2 = 1 / d.m := by
      have e : ∀ a, d.mass a * ‖z a‖ ^ 2 = θ a ^ 2 / d.m := fun a => by
        have ha := (hmass a).ne'
        have hm0 := hm.ne'
        rw [hza, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, div_pow, one_pow,
          Real.sq_sqrt (mul_pos hm (hmass a)).le]
        field_simp
      rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_div, hθ]
    simp only [hsum, norm_neg]
    refine (hSQ2 z).trans ((div_le_div_of_nonneg_right (hQ z) (sq_nonneg _)).trans_eq ?_)
    have hm0 := hm.ne'
    have h0 := h1q.ne'
    rw [hNz]
    field_simp

/-! ### The drift bounds -/

/-- Schur's test for a symmetric matrix with weights `p`. -/
private theorem white_schur {M : Matrix (Site l) (Site l) ℂ} (hsym : ∀ a b, M a b = M b a)
    {p : Site l → ℝ} (hp : ∀ a, 0 < p a) {t : ℝ} (ht : 0 ≤ t)
    (hrow : ∀ a, ∑ b, ‖M a b‖ * p b ≤ t * p a) : OpNormLe M t := by
  intro x
  have h1 : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ (t * p a) * ∑ b, ‖M a b‖ * ‖x b‖ ^ 2 / p b := fun a => by
    have hle : ‖(M *ᵥ x) a‖ ≤ ∑ b, ‖M a b‖ * ‖x b‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
    have hg : ∀ b ∈ Finset.univ, 0 ≤ ‖M a b‖ * ‖x b‖ ^ 2 / p b := fun b _ =>
      div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (hp b).le
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun b => ‖M a b‖ * ‖x b‖) (f := fun b => ‖M a b‖ * p b)
      (g := fun b => ‖M a b‖ * ‖x b‖ ^ 2 / p b)
      (fun b _ => mul_nonneg (norm_nonneg _) (hp b).le) hg (fun b _ => le_of_eq (by
        have := (hp b).ne'
        field_simp))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right (hrow a) (Finset.sum_nonneg hg)))
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2
      ≤ ∑ a, (t * p a) * ∑ b, ‖M a b‖ * ‖x b‖ ^ 2 / p b := Finset.sum_le_sum fun a _ => h1 a
    _ = t * ∑ b, (‖x b‖ ^ 2 / p b) * ∑ a, ‖M b a‖ * p a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [hsym a b]
        ring
    _ ≤ t * ∑ b, (‖x b‖ ^ 2 / p b) * (t * p b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hrow b) (div_nonneg (sq_nonneg _) (hp b).le)) ht
    _ = t ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hp b).ne'
        field_simp

/-- The drift matrix has the entries `B_ab = C_ab ℋ_ab/𝔪`. -/
private theorem white_drift_entry (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (rS : ∀ a b, (d.mass a : ℂ) * d.S a b = (d.mass b : ℂ) * d.S b a)
    (hSQ : d.S * d.Qd = d.S - 1) (a b : Site l) :
    d.B a b = d.C a b * d.Hk a b / (d.m : ℂ) := by
  have hu : ∀ j x, d.u j x = d.Zdir j x - (d.S *ᵥ d.Zdir j) x := fun j x => by
    rw [RespData.u, hSQ, sub_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply, neg_sub]
  have hmc : ∀ j : Site l, (d.mass j : ℂ) ≠ 0 := fun j =>
    Complex.ofReal_ne_zero.mpr (hmass j).ne'
  have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hz2 : ∀ j : Site l, ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) ^ 2 =
      1 / ((d.m : ℂ) * (d.mass j : ℂ)) := fun j => by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hmass j)).le]
    push_cast
    rfl
  have hxi : ∑ j, (d.S *ᵥ d.Zdir j) a * (d.S *ᵥ d.Zdir j) b =
      (d.S * d.S) a b / ((d.m : ℂ) * (d.mass b : ℂ)) := by
    rw [Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : d.S b j = (d.mass j : ℂ) * d.S j b / (d.mass b : ℂ) := by
      rw [eq_div_iff (hmc b), mul_comm, rS b j]
    have hj := hmc j
    have hb := hmc b
    rw [white_mulVec_Zdir, white_mulVec_Zdir, mul_mul_mul_comm, ← sq, hz2, e]
    field_simp
  have hZ : ∑ j, d.Zdir j a * d.Zdir j b =
      (1 : Matrix (Site l) (Site l) ℂ) a b / ((d.m : ℂ) * (d.mass b : ℂ)) := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b
      · subst h
        rw [one_apply_eq, ← hz2, sq]
        simp [RespData.Zdir]
      · rw [one_apply_ne h, zero_div]
        simp [RespData.Zdir, Ne.symm h]
    · intro j _ hj
      simp [RespData.Zdir, Ne.symm hj]
    · simp
  have hB : d.B a b = d.C a b * ((∑ j, (d.S *ᵥ d.Zdir j) a * (d.S *ᵥ d.Zdir j) b) -
      ∑ j, d.Zdir j a * d.Zdir j b) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, RespData.B, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, hu]
    ring
  have hb := hmc b
  rw [hB, hxi, hZ, RespData.Hk, Matrix.sub_apply]
  field_simp

/-- (5.15) and (5.16), with `C_q = (2 + q)/(1 − q)²`. -/
theorem resp_drift {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q J : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) (hJ : d.J 0 ≤ J) :
    (∀ a b, d.B a b = d.C a b * d.Hk a b / (d.m : ℂ)) ∧
      (∀ a, ∑ b, d.mass b * ‖d.Hk a b‖ ^ 2 ≤ ((2 + q) / (1 - q) ^ 2) ^ 2 * J) ∧
      OpNormLe d.B ((2 + q) / (1 - q) ^ 2 * Real.sqrt (J / d.m)) := by
  obtain ⟨hsym, -, -, -, -, hsum, -, -, -, hQ⟩ := resp_markov hH hHr d hm hβ hν hG hq hgap
  obtain ⟨hmass, rQ, rS, -, rK, hSQ, -, hN⟩ := white_core hH hHr d hm hβ hν hG hq hgap
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  set Cq : ℝ := (2 + q) / (1 - q) ^ 2 with hCq
  have hCq0 : 0 ≤ Cq := div_nonneg (by linarith [hq.1]) (sq_nonneg _)
  have hnn : ∀ v : Site l → ℂ, 0 ≤ ∑ a, d.mass a * ‖v a‖ ^ 2 := fun v =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hmass a).le (sq_nonneg _)
  have hDJ : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J := fun a => (white_sum_sq_le d a).trans hJ
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun b _ =>
    mul_nonneg (hmass b).le (sq_nonneg _)).trans (hDJ 0)
  have hB := white_drift_entry d hm hmass rS hSQ
  have hfac : (d.S * d.S + d.S) * d.Qd = d.S * d.S - 1 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, hSQ, Matrix.mul_sub, Matrix.mul_one]
    abel
  have hrowH : ∀ a, ∑ b, d.mass b * ‖d.Hk a b‖ ^ 2 ≤ Cq ^ 2 * J := fun a => by
    set g : Site l → ℂ := d.Qd *ᵥ Pi.single a ((d.mass a : ℂ)⁻¹) with hg
    have e1 : ∑ b, d.mass b * ‖d.Hk a b‖ ^ 2 =
        ∑ b, d.mass b * ‖(d.S *ᵥ (d.S *ᵥ g) + d.S *ᵥ g) b‖ ^ 2 := by
      have e2 : d.S *ᵥ (d.S *ᵥ g) + d.S *ᵥ g =
          (d.S * d.S - 1) *ᵥ Pi.single a ((d.mass a : ℂ)⁻¹) := by
        rw [mulVec_mulVec, ← add_mulVec, hg, mulVec_mulVec, hfac]
      rw [e2, white_row hmass rK]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := (hmass b).ne'
      rw [RespData.Hk, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hmass b)]
      field_simp
    have htri := white_sqrt_add (fun x => (hmass x).le) (d.S *ᵥ (d.S *ᵥ g)) (d.S *ᵥ g)
    have hS1 := hN g
    have hS2 := (hN (d.S *ᵥ g)).trans (div_le_div_of_nonneg_right hS1 h1q.le)
    set X := Real.sqrt (∑ x, d.mass x * ‖g x‖ ^ 2) with hX
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    have hle : X / (1 - q) / (1 - q) + X / (1 - q) ≤ Cq * X := by
      have e3 : X / (1 - q) / (1 - q) + X / (1 - q) = (2 - q) / (1 - q) ^ 2 * X := by
        have h0 := h1q.ne'
        field_simp
        ring
      rw [e3, hCq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith [hq.1]) (sq_nonneg _)) hX0
    have hfin := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (htri.trans ((add_le_add hS2 hS1).trans hle)) 2
    rw [Real.sq_sqrt (hnn _), mul_pow, hX, Real.sq_sqrt (hnn _)] at hfin
    rw [e1]
    refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [hg, white_row_Qd d hm hβ hy hmass rQ]
    exact hDJ a
  refine ⟨hB, hrowH, ?_⟩
  have hsymB : ∀ a b, d.B a b = d.B b a := fun a b => by
    have hC : d.C a b = d.C b a := by
      have := congrFun (congrFun hsym b) a
      rwa [transpose_apply] at this
    have hH' : d.Hk a b = d.Hk b a := by
      have ha : (d.mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass a).ne'
      have hb : (d.mass b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass b).ne'
      simp only [RespData.Hk]
      rw [div_eq_div_iff hb ha, mul_comm, rK a b, mul_comm]
    rw [hB, hB, hC, hH']
  refine white_schur hsymB (p := fun a => Real.sqrt (d.mass a))
    (fun a => Real.sqrt_pos.mpr (hmass a)) (mul_nonneg hCq0 (Real.sqrt_nonneg _)) fun a => ?_
  have hD0 : ∀ b, 0 ≤ d.D a b := fun b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le)
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.mpr hm
  have hterm : ∀ b, ‖d.B a b‖ * Real.sqrt (d.mass b) =
      Real.sqrt (d.mass a) / Real.sqrt d.m *
        (Real.sqrt (d.mass b * d.D a b) * Real.sqrt (d.mass b * ‖d.Hk a b‖ ^ 2)) := fun b => by
    have hC : ‖d.C a b‖ = Real.sqrt d.m * Real.sqrt (d.mass a) * Real.sqrt (d.mass b) *
        Real.sqrt (d.D a b) := by
      have e : ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := by
        have ha := (hmass a).ne'
        have hb := (hmass b).ne'
        have hm0 := hm.ne'
        rw [RespData.D]
        field_simp
      rw [← Real.sqrt_sq (norm_nonneg (d.C a b)), e,
        Real.sqrt_mul (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le),
        Real.sqrt_mul (mul_nonneg hm.le (hmass a).le), Real.sqrt_mul hm.le]
    have hm2 : Real.sqrt d.m * Real.sqrt d.m = d.m := Real.mul_self_sqrt hm.le
    have hm0 := hm.ne'
    have hs0 := hsm.ne'
    rw [hB, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, hC,
      Real.sqrt_mul (hmass b).le, Real.sqrt_mul (hmass b).le, Real.sqrt_sq (norm_nonneg _)]
    field_simp
    rw [Real.sq_sqrt hm.le]
    ring
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := fun b => d.mass b * d.D a b)
    (g := fun b => d.mass b * ‖d.Hk a b‖ ^ 2) (fun b => mul_nonneg (hmass b).le (hD0 b))
    (fun b => mul_nonneg (hmass b).le (sq_nonneg _))
  rw [hsum a, Real.sqrt_one, one_mul] at hcs
  have hH2 : Real.sqrt (∑ b, d.mass b * ‖d.Hk a b‖ ^ 2) ≤ Cq * Real.sqrt J := by
    refine (Real.sqrt_le_sqrt (hrowH a)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCq0]
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hcs.trans hH2)
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Real.sqrt_div hJ0]
  ring

/-! ### Smoothing -/

/-- The Ward identities `C − C* = 2i C*C` and `C*C = CC*` at a positive root. -/
private theorem white_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) ∧ d.Cᴴ * d.C = d.C * d.Cᴴ := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  refine ⟨?_, hnormal.star_comm_self.eq⟩
  rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
  ext a b
  rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.real_smul, smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The squared `ℓ²` norm is the pairing of the conjugate with the vector. -/
private theorem white_star_dot (v : Site l → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- From `M − M* = 2i M*M` one gets `‖Mx‖² ≤ ∑ |x| |Mx|`. -/
private theorem white_sq_le {M : Matrix (Site l) (Site l) ℂ}
    (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M)) (x : Site l → ℂ) :
    ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖ := by
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    rw [hS, ← white_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hadj : star x ⬝ᵥ (Mᴴ *ᵥ x) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have him : S = z.im := by
    have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
      rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h, sub_mulVec,
        dotProduct_sub, hadj]
    have e' := congrArg Complex.im e
    simp [Complex.mul_im] at e'
    linarith
  rw [him]
  refine (Complex.im_le_norm z).trans ((norm_sum_le _ _).trans_eq ?_)
  exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]

/-- A normal matrix and its adjoint have the same `ℓ²` norms on each vector. -/
private theorem white_adj_norm {M : Matrix (Site l) (Site l) ℂ} (h : Mᴴ * M = M * Mᴴ)
    (x : Site l → ℂ) : ∑ a, ‖(Mᴴ *ᵥ x) a‖ ^ 2 = ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← white_star_dot, ← white_star_dot, star_mulVec, star_mulVec, conjTranspose_conjTranspose,
    ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

/-- Hölder's inequality for the dual exponents `4/3` and `4` in the weighted norms. -/
private theorem white_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f w : Site l → ℂ) :
    ∑ a, ‖f a‖ * ‖w a‖ ≤ wNorm (4 / 3) c f * wNorm 4 c w := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (p := 4 / 3) (q := 4)
    (f := fun a => c a ^ (1 / 4 : ℝ) * ‖f a‖) (g := fun a => c a ^ (-(1 / 4) : ℝ) * ‖w a‖)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have e0 : ∀ a, c a ^ (1 / 4 : ℝ) * ‖f a‖ * (c a ^ (-(1 / 4) : ℝ) * ‖w a‖) =
      ‖f a‖ * ‖w a‖ := fun a => by
    rw [mul_mul_mul_comm, ← Real.rpow_add (hc a), add_neg_cancel, Real.rpow_zero, one_mul]
  have e1 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖f a‖) ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3) / 2 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  have e2 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖w a‖) ^ (4 : ℝ) =
      c a ^ (1 - 4 / 2 : ℝ) * ‖w a‖ ^ (4 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  simp only [e0, e1, e2] at h
  exact h

/-- `‖w‖_{4,c}⁴ = ∑ |w_a|⁴/c_a`. -/
private theorem white_wNorm_four (c : Site l → ℝ) (w : Site l → ℂ) :
    wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, div_eq_inv_mul]

/-- `‖x‖_{2,c}` is the counting norm. -/
private theorem white_wNorm_two (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_two]

/-- Duality: a bound `L^{4/3}(c) → ℓ²` for `T*` gives the bound `ℓ² → L⁴(c)` for `T`. -/
private theorem white_dual {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {T : Matrix (Site l) (Site l) ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hT : ∀ f : Site l → ℂ, Real.sqrt (∑ a, ‖(Tᴴ *ᵥ f) a‖ ^ 2) ≤ A * wNorm (4 / 3) c f)
    (x : Site l → ℂ) : wNorm 4 c (T *ᵥ x) ≤ A * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [white_wNorm_four]
  set w := T *ᵥ x with hw
  set S4 := ∑ a, ‖w a‖ ^ 4 / c a with hS4
  have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun a _ =>
    div_nonneg (pow_nonneg (norm_nonneg _) 4) (hc a).le
  set N := S4 ^ (1 / 4 : ℝ) with hN
  set X := Real.sqrt (∑ a, ‖x a‖ ^ 2) with hX
  have hN0 : 0 ≤ N := Real.rpow_nonneg hS40 _
  have hN4 : N ^ 4 = S4 := by
    rw [hN, ← Real.rpow_mul_natCast hS40]
    norm_num
  set f : Site l → ℂ := fun a => ((‖w a‖ ^ 2 / c a : ℝ) : ℂ) * w a with hf
  have hfn : ∀ a, ‖f a‖ = ‖w a‖ ^ 3 / c a := fun a => by
    simp only [hf]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg _) (hc a).le)]
    ring
  have hf43 : wNorm (4 / 3) c f = N ^ 3 := by
    have e : ∀ a, c a ^ (1 - (4 / 3) / 2 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ) = ‖w a‖ ^ 4 / c a :=
      fun a => by
        have h1 : c a ^ (4 / 3 : ℝ) = c a ^ (1 / 3 : ℝ) * c a := by
          rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add (hc a), Real.rpow_one]
        have h2 : c a ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hc a) _).ne'
        have h3 := (hc a).ne'
        rw [hfn, Real.div_rpow (pow_nonneg (norm_nonneg _) 3) (hc a).le,
          ← Real.rpow_natCast_mul (norm_nonneg _),
          show ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (1 - (4 / 3) / 2 : ℝ) = 1 / 3 by norm_num, h1]
        field_simp
    unfold wNorm
    rw [Finset.sum_congr rfl fun a _ => e a, ← hS4, hN, ← Real.rpow_mul_natCast hS40]
    norm_num
  have hpair : star f ⬝ᵥ w = (S4 : ℂ) := by
    rw [hS4, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hf, Pi.star_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [mul_assoc, Complex.conj_mul']
    push_cast
    ring
  have hadj : star f ⬝ᵥ w = star (Tᴴ *ᵥ f) ⬝ᵥ x := by
    rw [hw, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have hbound : S4 ≤ A * N ^ 3 * X := by
    have h1 : S4 ≤ ∑ a, ‖(Tᴴ *ᵥ f) a‖ * ‖x a‖ := by
      have e : ‖star (Tᴴ *ᵥ f) ⬝ᵥ x‖ = S4 := by
        rw [← hadj, hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS40]
      rw [← e]
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
    rw [← hX, ← hf43]
    exact mul_le_mul_of_nonneg_right (hT f) (Real.sqrt_nonneg _)
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hA (Real.sqrt_nonneg _)
  · refine le_of_mul_le_mul_right ?_ (pow_pos h0 3)
    calc N * N ^ 3 = S4 := by rw [← hN4]; ring
      _ ≤ A * N ^ 3 * X := hbound
      _ = A * X * N ^ 3 := by ring

/-- (5.17): smoothing for `T = C, C*` from `‖C‖_{4/3,c→4,c} ≤ 𝒜²`. -/
theorem resp_smoothing {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E J Ac : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hJ : d.J 0 ≤ J) (hA0 : 0 ≤ Ac)
    (hA : ∀ x, wNorm 4 d.mass (d.C *ᵥ x) ≤ Ac ^ 2 * wNorm (4 / 3) d.mass x) :
    ∀ T ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)),
      (∀ x, wNorm 4 d.mass (T *ᵥ x) ≤ Ac * wNorm 2 d.mass x) ∧
      ∀ a x, ∑ b, d.D a b * ‖(T *ᵥ x) b‖ ^ 2 ≤ Real.sqrt J * Ac ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
  obtain ⟨hskew, hcomm⟩ := white_ward hH d hβ hν hG
  have hmass : ∀ a, 0 < d.mass a := fun a =>
    mul_pos (div_pos hβ hm) (pow_pos (hν.2.2 a) 2)
  have hwn : ∀ f : Site l → ℂ, 0 ≤ wNorm (4 / 3) d.mass f := fun f =>
    Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hC : ∀ f : Site l → ℂ, Real.sqrt (∑ a, ‖(d.C *ᵥ f) a‖ ^ 2) ≤
      Ac * wNorm (4 / 3) d.mass f := fun f => by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hA0 (hwn f), ?_⟩
    calc ∑ a, ‖(d.C *ᵥ f) a‖ ^ 2 ≤ ∑ a, ‖f a‖ * ‖(d.C *ᵥ f) a‖ := white_sq_le hskew f
      _ ≤ wNorm (4 / 3) d.mass f * wNorm 4 d.mass (d.C *ᵥ f) := white_holder hmass _ _
      _ ≤ wNorm (4 / 3) d.mass f * (Ac ^ 2 * wNorm (4 / 3) d.mass f) :=
        mul_le_mul_of_nonneg_left (hA f) (hwn f)
      _ = (Ac * wNorm (4 / 3) d.mass f) ^ 2 := by ring
  intro T hT
  have hT' : ∀ f : Site l → ℂ, Real.sqrt (∑ a, ‖(Tᴴ *ᵥ f) a‖ ^ 2) ≤
      Ac * wNorm (4 / 3) d.mass f := fun f => by
    rcases hT with rfl | rfl
    · rw [white_adj_norm hcomm]
      exact hC f
    · rw [conjTranspose_conjTranspose]
      exact hC f
  have h4 := white_dual hmass hA0 hT'
  refine ⟨fun x => ?_, fun a x => ?_⟩
  · rw [white_wNorm_two]
    exact h4 x
  have hw := h4 x
  rw [white_wNorm_four] at hw
  set w := T *ᵥ x
  set S4 := ∑ b, ‖w b‖ ^ 4 / d.mass b with hS4
  have hS40 : 0 ≤ S4 := Finset.sum_nonneg fun b _ =>
    div_nonneg (pow_nonneg (norm_nonneg _) 4) (hmass b).le
  have hsq : Real.sqrt S4 ≤ Ac ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
    have e : (S4 ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt S4 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hS40]
      norm_num
    have := pow_le_pow_left₀ (Real.rpow_nonneg hS40 _) hw 2
    rwa [e, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)] at this
  have hD0 : ∀ b, 0 ≤ d.D a b := fun b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le)
  have hterm : ∀ b, d.D a b * ‖w b‖ ^ 2 =
      Real.sqrt (d.mass b * d.D a b ^ 2) * Real.sqrt (‖w b‖ ^ 4 / d.mass b) := fun b => by
    have hb := (hmass b).ne'
    have e : d.mass b * d.D a b ^ 2 * (‖w b‖ ^ 4 / d.mass b) = (d.D a b * ‖w b‖ ^ 2) ^ 2 := by
      field_simp
    rw [← Real.sqrt_mul (mul_nonneg (hmass b).le (sq_nonneg _)), e,
      Real.sqrt_sq (mul_nonneg (hD0 b) (sq_nonneg _))]
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := fun b => d.mass b * d.D a b ^ 2)
    (g := fun b => ‖w b‖ ^ 4 / d.mass b) (fun b => mul_nonneg (hmass b).le (sq_nonneg _))
    (fun b => div_nonneg (pow_nonneg (norm_nonneg _) 4) (hmass b).le)
  rw [Finset.sum_congr rfl fun b _ => hterm b, mul_assoc]
  exact hcs.trans (mul_le_mul
    (Real.sqrt_le_sqrt ((white_sum_sq_le d a).trans hJ)) hsq (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))

end Anderson2D.Flow
