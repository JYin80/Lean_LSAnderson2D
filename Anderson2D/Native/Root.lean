module

public import Anderson2D.Native.Defs

/-!
# The regularized root of (40.6)

For a real symmetric `H`, `D ≥ 0`, `δ > 0`, `η ≥ 0` and `Im z ≤ 0` the fixed-point equation
`ν = diag (Ĥ − E + zD − iδ − η[ν])⁻¹` has exactly one solution with `Im ν ≥ 0`.
-/

@[expose] public section

open Matrix Complex

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The pencil of (40.6) is `Ĥ + diag d` with `d = −E + z a − iδ − η ν`. -/
private lemma root_pencil_eq (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η : ℝ)
    (z : ℂ) (ν : Site L → ℂ) :
    ctPencil H a E δ η z ν = H.map (fun t => (t : ℂ)) +
      diagonal (fun x => -(E : ℂ) + z * (a x : ℂ) - Complex.I * δ - (η : ℂ) * ν x) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [ctPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, Matrix.map_apply, smul_eq_mul]
    ring
  · simp [ctPencil, h]

/-- For real symmetric `H`, the imaginary part of the quadratic form of `Ĥ + diag d` at `w` is
`∑ Im dᵢ |wᵢ|²`. -/
private lemma root_quad_im_aux (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (d w : Site L → ℂ) :
    (∑ i, ∑ j, starRingEnd ℂ (w i) * (H.map (fun t => (t : ℂ)) + diagonal d) i j * w j).im =
      ∑ i, (d i).im * ‖w i‖ ^ 2 := by
  have hS : (∑ i, ∑ j, starRingEnd ℂ (w i) * (H i j : ℂ) * w j).im = 0 := by
    rw [← Complex.conj_eq_iff_im]
    simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH.apply i j]
    ring
  have hsplit : ∀ i, ∑ j, starRingEnd ℂ (w i) * (H.map (fun t => (t : ℂ)) + diagonal d) i j * w j
      = (∑ j, starRingEnd ℂ (w i) * (H i j : ℂ) * w j) + d i * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    simp only [Matrix.add_apply, Matrix.map_apply, mul_add, add_mul,
      Finset.sum_add_distrib, diagonal_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    rw [mul_comm (starRingEnd ℂ (w i)) (d i), mul_assoc, Complex.conj_mul']
    push_cast
    ring
  simp only [hsplit, Finset.sum_add_distrib, Complex.add_im, hS, zero_add, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- The imaginary part of the quadratic form of the pencil of (40.6) at `w` is
`∑ (Im z · aᵢ − δ − η Im νᵢ) |wᵢ|²`. -/
private lemma root_quad_im (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (E δ η : ℝ) (z : ℂ) (ν w : Site L → ℂ) :
    (∑ i, ∑ j, starRingEnd ℂ (w i) * ctPencil H a E δ η z ν i j * w j).im =
      ∑ i, (z.im * a i - δ - η * (ν i).im) * ‖w i‖ ^ 2 := by
  rw [root_pencil_eq, root_quad_im_aux H hH]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [Complex.sub_im, Complex.mul_im]

/-- For `Im ν ≥ 0`, `δ > 0`, `η ≥ 0`, `a ≥ 0`, `Im z ≤ 0` the pencil of (40.6) is
invertible. -/
lemma root_isUnit_det (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (ν : Site L → ℂ) (hν : ∀ x, 0 ≤ (ν x).im) :
    IsUnit (ctPencil H a E δ η z ν).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hq : ∑ i, ∑ j, starRingEnd ℂ (v i) * ctPencil H a E δ η z ν i j * v j = 0 := by
    have h1 : ∀ i, ∑ j, starRingEnd ℂ (v i) * ctPencil H a E δ η z ν i j * v j =
        starRingEnd ℂ (v i) * (ctPencil H a E δ η z ν *ᵥ v) i := by
      intro i
      simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    simp only [h1, hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have him := root_quad_im H hH a E δ η z ν v
  rw [hq, Complex.zero_im] at him
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext hcon)
  have hle : ∑ i, (z.im * a i - δ - η * (ν i).im) * ‖v i‖ ^ 2 ≤ ∑ i, (-δ) * ‖v i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_nonneg hη (hν i), mul_nonpos_of_nonpos_of_nonneg hz (ha i)]
  have hsingle : ‖v i0‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ i0)
  have hpos : 0 < ‖v i0‖ ^ 2 := by positivity
  rw [← Finset.mul_sum] at hle
  nlinarith

/-- The pencil of (40.6) is complex symmetric, so its inverse is symmetric. -/
lemma root_inv_symm (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (E δ η : ℝ) (z : ℂ) (ν : Site L → ℂ) (i j : Site L) :
    (ctPencil H a E δ η z ν)⁻¹ i j = (ctPencil H a E δ η z ν)⁻¹ j i := by
  have hT : (ctPencil H a E δ η z ν)ᵀ = ctPencil H a E δ η z ν := by
    rw [root_pencil_eq, transpose_add, diagonal_transpose, ← transpose_map, hH.eq]
  rw [← Matrix.transpose_apply (ctPencil H a E δ η z ν)⁻¹ j i, transpose_nonsing_inv, hT]

/-- The identity (40.6) [ct:ward] in column form, in physical units:
`Im G_xx = ∑ᵢ (δ − Im z · aᵢ + η Im νᵢ) |G_ix|²`. -/
lemma root_ward (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (E δ η : ℝ) (z : ℂ) (ν : Site L → ℂ) (hu : IsUnit (ctPencil H a E δ η z ν).det)
    (x : Site L) :
    ((ctPencil H a E δ η z ν)⁻¹ x x).im =
      ∑ i, (δ - z.im * a i + η * (ν i).im) * ‖(ctPencil H a E δ η z ν)⁻¹ i x‖ ^ 2 := by
  have hAG : ctPencil H a E δ η z ν * (ctPencil H a E δ η z ν)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hq : ∑ i, ∑ j, starRingEnd ℂ ((ctPencil H a E δ η z ν)⁻¹ i x) *
      ctPencil H a E δ η z ν i j * (ctPencil H a E δ η z ν)⁻¹ j x =
      starRingEnd ℂ ((ctPencil H a E δ η z ν)⁻¹ x x) := by
    have h1 : ∀ i, ∑ j, starRingEnd ℂ ((ctPencil H a E δ η z ν)⁻¹ i x) *
        ctPencil H a E δ η z ν i j * (ctPencil H a E δ η z ν)⁻¹ j x =
        starRingEnd ℂ ((ctPencil H a E δ η z ν)⁻¹ i x) *
          (ctPencil H a E δ η z ν * (ctPencil H a E δ η z ν)⁻¹) i x := by
      intro i
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [mul_assoc]
    simp only [h1, hAG, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have him := root_quad_im H hH a E δ η z ν (fun i => (ctPencil H a E δ η z ν)⁻¹ i x)
  rw [hq, Complex.conj_im] at him
  have h2 : ∑ i, (δ - z.im * a i + η * (ν i).im) * ‖(ctPencil H a E δ η z ν)⁻¹ i x‖ ^ 2 =
      -∑ i, (z.im * a i - δ - η * (ν i).im) * ‖(ctPencil H a E δ η z ν)⁻¹ i x‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2, ← him, neg_neg]

/-- Resolvent identity for the pencil of (40.6):
`G_xx − G'_xx = ∑ᵢ G_xi η (νᵢ − ν'ᵢ) G'_ix`. -/
private lemma root_resolvent (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η : ℝ)
    (z : ℂ) (ν ν' : Site L → ℂ) (hu : IsUnit (ctPencil H a E δ η z ν).det)
    (hu' : IsUnit (ctPencil H a E δ η z ν').det) (x : Site L) :
    (ctPencil H a E δ η z ν)⁻¹ x x - (ctPencil H a E δ η z ν')⁻¹ x x =
      ∑ i, (ctPencil H a E δ η z ν)⁻¹ x i * ((η : ℂ) * (ν i - ν' i)) *
        (ctPencil H a E δ η z ν')⁻¹ i x := by
  have hdiff : ctPencil H a E δ η z ν' - ctPencil H a E δ η z ν =
      diagonal (fun i => (η : ℂ) * (ν i - ν' i)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [ctPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply_eq, diagonal_apply_eq, Matrix.map_apply, smul_eq_mul]
      ring
    · simp [ctPencil, h]
  have hres : (ctPencil H a E δ η z ν)⁻¹ - (ctPencil H a E δ η z ν')⁻¹ =
      (ctPencil H a E δ η z ν)⁻¹ * (ctPencil H a E δ η z ν' - ctPencil H a E δ η z ν) *
        (ctPencil H a E δ η z ν')⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hu', Matrix.mul_one]
  have := congrFun (congrFun hres x) x
  rw [Matrix.sub_apply] at this
  rw [this, hdiff, Matrix.mul_apply]
  simp only [mul_diagonal]

/-- For `Im ν ≥ 0` the entry `Im (diag G)_x` of (40.6) is positive and at most `δ⁻¹`. -/
lemma root_im_pos_le (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (ν : Site L → ℂ) (hν : ∀ x, 0 ≤ (ν x).im) (x : Site L) :
    0 < ((ctPencil H a E δ η z ν)⁻¹ x x).im ∧
      δ * ((ctPencil H a E δ η z ν)⁻¹ x x).im ≤ 1 := by
  have hu := root_isUnit_det H hH a ha E δ η hδ hη z hz ν hν
  have hw := root_ward H hH a E δ η z ν hu x
  set G := (ctPencil H a E δ η z ν)⁻¹ with hG
  have hlow : δ * ∑ i, ‖G i x‖ ^ 2 ≤ (G x x).im := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_nonneg hη (hν i), mul_nonpos_of_nonpos_of_nonneg hz (ha i)]
  have hN : ‖G x x‖ ^ 2 ≤ ∑ i, ‖G i x‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖G i x‖) (Finset.mem_univ x)
  obtain ⟨j, hj⟩ : ∃ j, G j x ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : (ctPencil H a E δ η z ν * G) x x = 1 := by
      rw [hG, mul_nonsing_inv _ hu, one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hc] at h1
  have hNpos : 0 < ∑ i, ‖G i x‖ ^ 2 :=
    lt_of_lt_of_le (by positivity : 0 < ‖G j x‖ ^ 2)
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖G i x‖) (Finset.mem_univ j))
  have hpos : 0 < (G x x).im := lt_of_lt_of_le (mul_pos hδ hNpos) hlow
  refine ⟨hpos, ?_⟩
  have him : (G x x).im ≤ ‖G x x‖ := Complex.im_le_norm _
  have hsq : (G x x).im ^ 2 ≤ ‖G x x‖ ^ 2 := pow_le_pow_left₀ hpos.le him 2
  have : δ * (G x x).im ^ 2 ≤ (G x x).im := by nlinarith
  nlinarith

/-- The map `ν ↦ diag G(ν)` of §40.2 contracts the ratio `|νᵢ − ν'ᵢ| / √(Im νᵢ Im ν'ᵢ)` by
the factor `η/(δ² + η)` on `0 ≤ Im ν ≤ δ⁻¹`: the row-sum bound by the geometric mean of the
two strict bounds that follow (40.6) [ct:ward]. -/
lemma root_contract (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (ν ν' : Site L → ℂ) (hν : ∀ x, 0 ≤ (ν x).im) (hν' : ∀ x, 0 ≤ (ν' x).im)
    (hνb : ∀ x, δ * (ν x).im ≤ 1) (hν'b : ∀ x, δ * (ν' x).im ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (hd : ∀ i, ‖ν i - ν' i‖ ≤ r * √((ν i).im * (ν' i).im)) (x : Site L) :
    ‖(ctPencil H a E δ η z ν)⁻¹ x x - (ctPencil H a E δ η z ν')⁻¹ x x‖ ≤
      η / (δ ^ 2 + η) * r *
        √(((ctPencil H a E δ η z ν)⁻¹ x x).im * ((ctPencil H a E δ η z ν')⁻¹ x x).im) := by
  have hu := root_isUnit_det H hH a ha E δ η hδ hη z hz ν hν
  have hu' := root_isUnit_det H hH a ha E δ η hδ hη z hz ν' hν'
  have hres := root_resolvent H a E δ η z ν ν' hu hu' x
  have hw := root_ward H hH a E δ η z ν hu x
  have hw' := root_ward H hH a E δ η z ν' hu' x
  have hsym : ∀ i, (ctPencil H a E δ η z ν)⁻¹ x i = (ctPencil H a E δ η z ν)⁻¹ i x :=
    fun i => root_inv_symm H hH a E δ η z ν x i
  set G := (ctPencil H a E δ η z ν)⁻¹
  set G' := (ctPencil H a E δ η z ν')⁻¹
  set κ := η / (δ ^ 2 + η) with hκ
  have hδη : 0 < δ ^ 2 + η := by positivity
  have hκ0 : 0 ≤ κ := div_nonneg hη hδη.le
  -- the absorbed part `W = η ∑ yᵢ |G_ix|²` is at most `κ Im G_xx`
  have hW : ∀ (μ : Site L → ℂ) (Gm : Matrix (Site L) (Site L) ℂ), (∀ i, 0 ≤ (μ i).im) →
      (∀ i, δ * (μ i).im ≤ 1) →
      (Gm x x).im = ∑ i, (δ - z.im * a i + η * (μ i).im) * ‖Gm i x‖ ^ 2 →
      ∑ i, (√η * ‖Gm i x‖ * √((μ i).im)) ^ 2 ≤ κ * (Gm x x).im := by
    intro μ Gm hμ hμb hwm
    have hsq : ∀ i, (√η * ‖Gm i x‖ * √((μ i).im)) ^ 2 = η * (μ i).im * ‖Gm i x‖ ^ 2 := by
      intro i
      rw [mul_pow, mul_pow, Real.sq_sqrt hη, Real.sq_sqrt (hμ i)]
      ring
    simp only [hsq]
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hδη, hwm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hg : 0 ≤ ‖Gm i x‖ ^ 2 := sq_nonneg _
    have hfac : 0 ≤ δ - δ ^ 2 * (μ i).im - z.im * a i := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hz (ha i), hμb i]
    nlinarith [mul_nonneg (mul_nonneg hη hg) hfac]
  have hWG := hW ν G hν hνb hw
  have hWG' := hW ν' G' hν' hν'b hw'
  have h1 : ‖G x x - G' x x‖ ≤
      r * ∑ i, (√η * ‖G i x‖ * √((ν i).im)) * (√η * ‖G' i x‖ * √((ν' i).im)) := by
    rw [hres, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hη, hsym i]
    have hdi := hd i
    rw [Real.sqrt_mul (hν i)] at hdi
    have hηs : √η * √η = η := Real.mul_self_sqrt hη
    calc ‖G i x‖ * (η * ‖ν i - ν' i‖) * ‖G' i x‖
        ≤ ‖G i x‖ * (η * (r * (√((ν i).im) * √((ν' i).im)))) * ‖G' i x‖ := by gcongr
      _ = r * ((√η * ‖G i x‖ * √((ν i).im)) * (√η * ‖G' i x‖ * √((ν' i).im))) := by
        linear_combination (r * ‖G i x‖ * ‖G' i x‖ * √((ν i).im) * √((ν' i).im)) * hηs.symm
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => √η * ‖G i x‖ * √((ν i).im)) (fun i => √η * ‖G' i x‖ * √((ν' i).im))
  have h3 : √(∑ i, (√η * ‖G i x‖ * √((ν i).im)) ^ 2) ≤ √κ * √((G x x).im) := by
    rw [← Real.sqrt_mul hκ0]
    exact Real.sqrt_le_sqrt hWG
  have h3' : √(∑ i, (√η * ‖G' i x‖ * √((ν' i).im)) ^ 2) ≤ √κ * √((G' x x).im) := by
    rw [← Real.sqrt_mul hκ0]
    exact Real.sqrt_le_sqrt hWG'
  have hk : √κ * √κ = κ := Real.mul_self_sqrt hκ0
  have hY : 0 ≤ (G x x).im := (root_im_pos_le H hH a ha E δ η hδ hη z hz ν hν x).1.le
  calc ‖G x x - G' x x‖
      ≤ r * (√(∑ i, (√η * ‖G i x‖ * √((ν i).im)) ^ 2) *
          √(∑ i, (√η * ‖G' i x‖ * √((ν' i).im)) ^ 2)) := h1.trans (by gcongr)
    _ ≤ r * ((√κ * √((G x x).im)) * (√κ * √((G' x x).im))) := by gcongr
    _ = κ * r * √((G x x).im * (G' x x).im) := by
      rw [Real.sqrt_mul hY]
      linear_combination (r * √((G x x).im) * √((G' x x).im)) * hk

/-- (40.6): for `δ > 0`, `η ≥ 0`, `D ≥ 0`, `Im z ≤ 0` the root exists and is unique. -/
theorem ctRoot_exists_unique (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) :
    ∃! ν : Site L → ℂ, IsCtRoot H a E δ η z ν := by
  set T : (Site L → ℂ) → Site L → ℂ := fun ν x => (ctPencil H a E δ η z ν)⁻¹ x x with hT
  set κ := η / (δ ^ 2 + η) with hκ
  have hδη : 0 < δ ^ 2 + η := by positivity
  have hκ0 : 0 ≤ κ := div_nonneg hη hδη.le
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one hδη]
    nlinarith [sq_pos_of_pos hδ]
  have himg : ∀ ν : Site L → ℂ, (∀ x, 0 ≤ (ν x).im) →
      ∀ x, 0 < (T ν x).im ∧ δ * (T ν x).im ≤ 1 :=
    fun ν hν x => root_im_pos_le H hH a ha E δ η hδ hη z hz ν hν x
  have hcon : ∀ ν ν' : Site L → ℂ, (∀ x, 0 ≤ (ν x).im) → (∀ x, 0 ≤ (ν' x).im) →
      (∀ x, δ * (ν x).im ≤ 1) → (∀ x, δ * (ν' x).im ≤ 1) → ∀ r : ℝ, 0 ≤ r →
      (∀ i, ‖ν i - ν' i‖ ≤ r * √((ν i).im * (ν' i).im)) →
      ∀ x, ‖T ν x - T ν' x‖ ≤ κ * r * √((T ν x).im * (T ν' x).im) :=
    fun ν ν' hν hν' hνb hν'b r hr hd x =>
      root_contract H hH a ha E δ η hδ hη z hz ν ν' hν hν' hνb hν'b r hr hd x
  -- uniqueness: the contraction at a maximizing site
  have huniq : ∀ ν ν' : Site L → ℂ, IsCtRoot H a E δ η z ν → IsCtRoot H a E δ η z ν' →
      ν' = ν := by
    intro ν ν' h h'
    have hfix : T ν = ν := funext fun x => (h.2.2 x).symm
    have hfix' : T ν' = ν' := funext fun x => (h'.2.2 x).symm
    have hb : ∀ x, 0 < (ν x).im ∧ δ * (ν x).im ≤ 1 := fun x => by
      have := himg ν h.2.1 x
      rwa [hfix] at this
    have hb' : ∀ x, 0 < (ν' x).im ∧ δ * (ν' x).im ≤ 1 := fun x => by
      have := himg ν' h'.2.1 x
      rwa [hfix'] at this
    have hp : ∀ i, 0 < √((ν' i).im * (ν i).im) :=
      fun i => Real.sqrt_pos.mpr (mul_pos (hb' i).1 (hb i).1)
    obtain ⟨x0, hx0⟩ := Finite.exists_max fun i => ‖ν' i - ν i‖ / √((ν' i).im * (ν i).im)
    set ρ := ‖ν' x0 - ν x0‖ / √((ν' x0).im * (ν x0).im) with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hd : ∀ i, ‖ν' i - ν i‖ ≤ ρ * √((ν' i).im * (ν i).im) := by
      intro i
      calc ‖ν' i - ν i‖ = ‖ν' i - ν i‖ / √((ν' i).im * (ν i).im) * √((ν' i).im * (ν i).im) :=
            (div_mul_cancel₀ _ (hp i).ne').symm
        _ ≤ ρ * √((ν' i).im * (ν i).im) := mul_le_mul_of_nonneg_right (hx0 i) (hp i).le
    have hc := hcon ν' ν (fun x => (hb' x).1.le) (fun x => (hb x).1.le) (fun x => (hb' x).2)
      (fun x => (hb x).2) ρ hρ0 hd x0
    rw [hfix, hfix'] at hc
    have heq : ‖ν' x0 - ν x0‖ = ρ * √((ν' x0).im * (ν x0).im) :=
      (div_mul_cancel₀ _ (hp x0).ne').symm
    rw [heq] at hc
    have hρle : ρ ≤ κ * ρ := le_of_mul_le_mul_right hc (hp x0)
    have hρz : ρ = 0 := by nlinarith
    funext i
    have := hd i
    rw [hρz, zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  -- existence: the iterates of `T` from `T 0` converge
  have hsq : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → δ * s ≤ 1 → δ * t ≤ 1 → √(s * t) ≤ 1 / δ := by
    intro s t hs ht hs1 ht1
    have hs' : s ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have ht' : t ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [show (1 / δ) = √((1 / δ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    calc s * t ≤ (1 / δ) * (1 / δ) := mul_le_mul hs' ht' ht (by positivity)
      _ = (1 / δ) ^ 2 := by ring
  set u : ℕ → Site L → ℂ := fun n => T^[n + 1] 0 with hu
  have hu_succ : ∀ n, u (n + 1) = T (u n) := fun n => by
    simp only [hu]
    rw [Function.iterate_succ_apply']
  have hub : ∀ n x, 0 < (u n x).im ∧ δ * (u n x).im ≤ 1 := by
    intro n
    induction n with
    | zero => exact himg 0 (fun _ => by simp)
    | succ n ih =>
      rw [hu_succ]
      exact himg (u n) (fun y => (ih y).1.le)
  have hp : ∀ n i, 0 < √((u (n + 1) i).im * (u n i).im) :=
    fun n i => Real.sqrt_pos.mpr (mul_pos (hub (n + 1) i).1 (hub n i).1)
  set r0 := ∑ i, ‖u 1 i - u 0 i‖ / √((u 1 i).im * (u 0 i).im) with hr0
  have hr00 : 0 ≤ r0 := Finset.sum_nonneg fun i _ => by positivity
  have hstep : ∀ n i, ‖u (n + 1) i - u n i‖ ≤ κ ^ n * r0 * √((u (n + 1) i).im * (u n i).im) := by
    intro n
    induction n with
    | zero =>
      intro i
      rw [pow_zero, one_mul]
      calc ‖u (0 + 1) i - u 0 i‖
          = ‖u 1 i - u 0 i‖ / √((u 1 i).im * (u 0 i).im) * √((u 1 i).im * (u 0 i).im) :=
            (div_mul_cancel₀ _ (hp 0 i).ne').symm
        _ ≤ r0 * √((u (0 + 1) i).im * (u 0 i).im) :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun i => ‖u 1 i - u 0 i‖ / √((u 1 i).im * (u 0 i).im))
                (fun j _ => by positivity) (Finset.mem_univ i)) (hp 0 i).le
    | succ n ih =>
      intro i
      have hc := hcon (u (n + 1)) (u n) (fun x => (hub (n + 1) x).1.le) (fun x => (hub n x).1.le)
        (fun x => (hub (n + 1) x).2) (fun x => (hub n x).2) (κ ^ n * r0) (by positivity) ih i
      rw [← hu_succ (n + 1), ← hu_succ n] at hc
      calc ‖u (n + 1 + 1) i - u (n + 1) i‖
          ≤ κ * (κ ^ n * r0) * √((u (n + 1 + 1) i).im * (u (n + 1) i).im) := hc
        _ = κ ^ (n + 1) * r0 * √((u (n + 1 + 1) i).im * (u (n + 1) i).im) := by ring
  have hdist : ∀ n, dist (u n) (u (n + 1)) ≤ r0 / δ * κ ^ n := by
    intro n
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply, norm_sub_rev]
    calc ‖u (n + 1) i - u n i‖ ≤ κ ^ n * r0 * √((u (n + 1) i).im * (u n i).im) := hstep n i
      _ ≤ κ ^ n * r0 * (1 / δ) := by
        gcongr
        exact hsq _ _ (hub (n + 1) i).1.le (hub n i).1.le (hub (n + 1) i).2 (hub n i).2
      _ = r0 / δ * κ ^ n := by ring
  obtain ⟨ν0, hlim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric κ (r0 / δ) hκ1 hdist)
  have hν0 : ∀ x, 0 ≤ (ν0 x).im := by
    intro x
    have ht : Filter.Tendsto (fun n => (u n x).im) Filter.atTop (nhds (ν0 x).im) :=
      (Complex.continuous_im.tendsto _).comp (((continuous_apply x).tendsto _).comp hlim)
    exact ge_of_tendsto' ht fun n => (hub n x).1.le
  have hdet0 := root_isUnit_det H hH a ha E δ η hδ hη z hz ν0 hν0
  have hAc : Continuous fun ν : Site L → ℂ => ctPencil H a E δ η z ν := by
    unfold ctPencil
    exact continuous_const.sub ((Continuous.matrix_diagonal continuous_id).const_smul (η : ℂ))
  have hinv : ContinuousAt (fun ν : Site L → ℂ => (ctPencil H a E δ η z ν)⁻¹) ν0 := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((hAc.matrix_det.continuousAt).inv₀ (isUnit_iff_ne_zero.mp hdet0)).smul
      hAc.matrix_adjugate.continuousAt
  have hTc : ContinuousAt T ν0 := by
    rw [continuousAt_pi]
    intro x
    exact (continuous_id.matrix_elem x x).continuousAt.comp hinv
  have hfix : T ν0 = ν0 := by
    have h1 : Filter.Tendsto (fun n => T (u n)) Filter.atTop (nhds (T ν0)) :=
      hTc.tendsto.comp hlim
    have h2 : Filter.Tendsto (fun n => T (u n)) Filter.atTop (nhds ν0) := by
      refine (hlim.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp]
      exact hu_succ n
    exact tendsto_nhds_unique h1 h2
  have hroot : IsCtRoot H a E δ η z ν0 := ⟨hdet0, hν0, fun x => (congrFun hfix x).symm⟩
  exact ⟨ν0, hroot, fun ν' h' => huniq ν0 ν' hroot h'⟩

end Anderson2D.Native
