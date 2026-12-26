module

public import AndersonEdge.Removal.Start

/-!
# Inverse caps for laws of tiles

The bound (51.3) [eq:P78], (57.1) [eq:C27] on the inverse, uniform in the statuses, the clocks, the
shifts, the mask and the added strengths. The number of sites enters, and no product of density
bounds over the tiles. The splice of two independent samples (§57) has the law of one sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

section

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- The inverse of the masked system of §57. -/
def maskInv (s : TileScale) (τ : ℝ) (t : Tile b q) (spec : Site (b * m * q) → ℝ)
    (Q : Finset (Site m)) (θ : Site m → ℝ) (ω : Site m → FullSample t n) :
    Matrix (Site (b * m * q)) (Site (b * m * q)) ℂ :=
  scatResolvent (torusHam (b * m * q) (gluePot b q m s.M (fun c => (ω c).1.2.2) +
      atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c)))
    (atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + spec) s.E 0

end

/-! ### The inverse at height `b > 0` -/

section Height

variable {l : ℕ} [NeZero l]

private lemma caps_torus_symm (v : Site l → ℝ) : (torusHam l v)ᵀ = torusHam l v := by
  have h : ∀ x y e : Site l, x = y + e ↔ y = x - e := fun x y e => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have h' : ∀ x y e : Site l, x = y - e ↔ y = x + e := fun x y e => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have hop : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
    ext x y
    simp only [Matrix.transpose_apply, Anderson2D.hopping, Matrix.of_apply]
    simp only [h y x, h' y x]
    ring
  unfold torusHam
  rw [Matrix.transpose_add, ← Matrix.transpose_map, hop, Matrix.diagonal_transpose]

private lemma caps_torus_add (v w : Site l → ℝ) :
    torusHam l (v + w) = torusHam l v + Matrix.diagonal w := by
  unfold torusHam
  rw [add_assoc, Matrix.diagonal_add]
  simp only [Pi.add_def]

/-- `Im G(x, x) = Σ_y (a_y + ξ) |G(x, y)|²`. -/
private lemma caps_res_im {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H) (a : Site l → ℝ) (E ξ : ℝ)
    (hdet : IsUnit (scatArg H a E ξ).det) (x : Site l) :
    (scatResolvent H a E ξ x x).im = ∑ y, (a y + ξ) * ‖scatResolvent H a E ξ x y‖ ^ 2 := by
  rw [scatResolvent_eq]
  set A := scatArg H a E ξ with hA
  set G := A⁻¹
  have h1 : G * A = 1 := Matrix.nonsing_inv_mul _ hdet
  have hAH : Aᴴ = A + Matrix.diagonal (fun y => 2 * Complex.I * ((a y + ξ : ℝ) : ℂ)) := by
    ext i j
    have hs : H j i = H i j := congrFun (congrFun hH i) j
    by_cases h : i = j
    · subst h
      simp only [hA, scatArg, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
        smul_eq_mul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        map_one]
      push_cast
      ring
    · have h' : j ≠ i := Ne.symm h
      simp only [hA, scatArg, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne h',
        Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h', smul_zero, sub_zero, add_zero,
        hs, Complex.star_def, Complex.conj_ofReal]
  have h2 : G * Aᴴ * Gᴴ = G := by
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [hAH, Matrix.mul_add, Matrix.add_mul, h1, Matrix.one_mul] at h2
  have h3 : G - Gᴴ = G * Matrix.diagonal (fun y => 2 * Complex.I * ((a y + ξ : ℝ) : ℂ)) * Gᴴ :=
    sub_eq_of_eq_add' h2.symm
  have h4 := congrFun (congrFun h3 x) x
  rw [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.mul_apply] at h4
  have h5 : ∀ y, (G * Matrix.diagonal (fun y => 2 * Complex.I * ((a y + ξ : ℝ) : ℂ))) x y *
      Gᴴ y x = ((2 * ((a y + ξ) * ‖G x y‖ ^ 2) : ℝ) : ℂ) * Complex.I := fun y => by
    have h6 : G x y * (starRingEnd ℂ) (G x y) = ((‖G x y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
    push_cast at h6 ⊢
    linear_combination (2 * Complex.I * ((a y : ℂ) + (ξ : ℂ))) * h6
  rw [Finset.sum_congr rfl fun y _ => h5 y, ← Finset.sum_mul, ← Complex.ofReal_sum] at h4
  have h7 := congrArg Complex.im h4
  rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_I_im, Complex.ofReal_re,
    ← Finset.mul_sum] at h7
  linarith

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
private lemma caps_hs {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ‖M‖ ^ 2 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hS : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖M‖ ≤ Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul hS]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.ofLp_toEuclideanCLM]
    have h1 : ‖∑ j, M i j * v j‖ ≤ ∑ j, ‖M i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hS)

private lemma caps_im_nonneg {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H) {a : Site l → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (x : Site l) :
    0 ≤ (scatResolvent H a E ξ x x).im := by
  rw [caps_res_im hH a E ξ (scatArg_isUnit hH ha E hξ)]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (add_nonneg (ha y) hξ.le) (sq_nonneg _)

/-- `‖G‖ > L` forces `tr Im G_b ≥ L / 4` at the height `b = 1 / L`. -/
private lemma caps_event {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H) {a : Site l → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {L : ℝ} (hL : 0 < L)
    (h : L < ‖scatResolvent H a E 0‖) :
    L / 4 ≤ ∑ x, (scatResolvent H a E L⁻¹ x x).im := by
  have hη : 0 < L⁻¹ := inv_pos.2 hL
  have hdet0 : IsUnit (scatArg H a E 0).det := by
    by_contra hc
    rw [scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hc, norm_zero] at h
    exact absurd h (not_lt.2 hL.le)
  have hdet := scatArg_isUnit hH ha E hη
  set A₀ := scatArg H a E 0 with hA₀
  set A := scatArg H a E L⁻¹ with hA
  have hAA : A = A₀ - (Complex.I * (L⁻¹ : ℝ)) • 1 := by
    simp [hA, hA₀, scatArg]
  have hG₀ : scatResolvent H a E 0 = A₀⁻¹ := scatResolvent_eq H a E 0
  have hG : scatResolvent H a E L⁻¹ = A⁻¹ := scatResolvent_eq H a E L⁻¹
  rw [hG₀] at h
  have hres : A₀⁻¹ = A⁻¹ - (Complex.I * (L⁻¹ : ℝ)) • (A⁻¹ * A₀⁻¹) := by
    calc A₀⁻¹ = A⁻¹ * A * A₀⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = A⁻¹ * (A * A₀⁻¹) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * (1 - (Complex.I * (L⁻¹ : ℝ)) • A₀⁻¹) := by
        rw [hAA, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hdet0, Matrix.smul_mul, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hbig : L / 2 < ‖A⁻¹‖ := by
    by_contra hc
    push Not at hc
    have h1 : ‖A₀⁻¹‖ ≤ ‖A⁻¹‖ + L⁻¹ * (‖A⁻¹‖ * ‖A₀⁻¹‖) := by
      conv_lhs => rw [hres]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hη.le]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hη.le
    have h2 : L⁻¹ * (‖A⁻¹‖ * ‖A₀⁻¹‖) ≤ ‖A₀⁻¹‖ / 2 := by
      have h3 : L⁻¹ * ‖A⁻¹‖ ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ hL]
        linarith
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans_eq (by ring)
    linarith
  have hsq : (L / 2) ^ 2 ≤ ∑ x, ∑ y, ‖A⁻¹ x y‖ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hbig.le 2).trans (caps_hs _)
  have him : ∀ x, L⁻¹ * ∑ y, ‖A⁻¹ x y‖ ^ 2 ≤ (scatResolvent H a E L⁻¹ x x).im := fun x => by
    rw [caps_res_im hH a E _ hdet, hG, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (ha y)) (sq_nonneg _)
  calc L / 4 = L⁻¹ * (L / 2) ^ 2 := by field_simp; ring
    _ ≤ L⁻¹ * ∑ x, ∑ y, ‖A⁻¹ x y‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hη.le
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => him x

/-- A real shift `u` of the potential at `x` changes `G_b(x, x)` to `(G_b(x, x)⁻¹ + u)⁻¹`, so its
imaginary part is a Poisson kernel in `u`. -/
private lemma caps_rank_one {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H) {a : Site l → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (x : Site l) :
    ∃ c Γ : ℝ, 0 < Γ ∧ ∀ u : ℝ,
      (scatResolvent (H + Matrix.diagonal (Pi.single x u)) a E ξ x x).im =
        Γ / ((u + c) ^ 2 + Γ ^ 2) := by
  have hdet := scatArg_isUnit hH ha E hξ
  set g := scatResolvent H a E ξ x x with hg
  have hpos : 0 < g.im := by
    refine lt_of_le_of_ne (caps_im_nonneg hH ha E hξ x) fun h0 => ?_
    rw [hg, caps_res_im hH a E ξ hdet] at h0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (add_nonneg (ha y) hξ.le) (sq_nonneg _)).1 h0.symm
    have h2 : ∀ y, scatResolvent H a E ξ x y = 0 := fun y => by
      have h3 := h1 y (Finset.mem_univ y)
      have h4 : a y + ξ ≠ 0 := (add_pos_of_nonneg_of_pos (ha y) hξ).ne'
      simpa [h4] using h3
    have h5 := congrFun (congrFun (Matrix.nonsing_inv_mul (scatArg H a E ξ) hdet) x) x
    rw [← scatResolvent_eq, Matrix.mul_apply, Matrix.one_apply_eq] at h5
    simp [h2] at h5
  have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hpos
  refine ⟨(g⁻¹).re, -(g⁻¹).im, ?_, fun u => ?_⟩
  · rw [Complex.inv_im, neg_div, neg_neg]
    exact div_pos hpos (Complex.normSq_pos.2 hg0)
  have hH' : (H + Matrix.diagonal (Pi.single x u))ᵀ = H + Matrix.diagonal (Pi.single x u) := by
    rw [Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have hdet' := scatArg_isUnit hH' ha E hξ
  have hArg : scatArg (H + Matrix.diagonal (Pi.single x u)) a E ξ =
      scatArg H a E ξ + Matrix.diagonal (fun k => ((Pi.single x u : Site l → ℝ) k : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, Complex.ofReal_add]
      ring
    · simp only [scatArg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_ne _ h, add_zero]
  set A := scatArg H a E ξ with hA
  set A' := scatArg (H + Matrix.diagonal (Pi.single x u)) a E ξ with hA'
  set D := Matrix.diagonal (fun k => ((Pi.single x u : Site l → ℝ) k : ℂ)) with hD
  have hres : A⁻¹ = A'⁻¹ + A⁻¹ * D * A'⁻¹ := by
    calc A⁻¹ = A⁻¹ * (A' * A'⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet', Matrix.mul_one]
      _ = A⁻¹ * A * A'⁻¹ + A⁻¹ * D * A'⁻¹ := by
        rw [hArg, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hxx : g = A'⁻¹ x x + g * (u : ℂ) * A'⁻¹ x x := by
    have h1 := congrFun (congrFun hres x) x
    have h2 : (A⁻¹ * D * A'⁻¹) x x = A⁻¹ x x * (u : ℂ) * A'⁻¹ x x := by
      rw [Matrix.mul_apply, Finset.sum_eq_single x]
      · rw [hD, Matrix.mul_diagonal, Pi.single_eq_same]
      · intro k _ hk
        rw [hD, Matrix.mul_diagonal, Pi.single_eq_of_ne hk, Complex.ofReal_zero, mul_zero,
          zero_mul]
      · exact fun h => absurd (Finset.mem_univ x) h
    rw [Matrix.add_apply, h2] at h1
    have h3 : g = A⁻¹ x x := by rw [hg, scatResolvent_eq]
    rw [h3]
    exact h1
  have hinv : scatResolvent (H + Matrix.diagonal (Pi.single x u)) a E ξ x x =
      (g⁻¹ + (u : ℂ))⁻¹ := by
    rw [scatResolvent_eq, ← hA']
    refine eq_inv_of_mul_eq_one_left ?_
    have h1 : g⁻¹ * g = 1 := inv_mul_cancel₀ hg0
    linear_combination (-(g⁻¹)) * hxx + (1 - A'⁻¹ x x * (u : ℂ)) * h1
  rw [hinv, Complex.inv_im]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.normSq_apply, Complex.add_re,
    Complex.ofReal_re]
  congr 1
  ring

end Height

/-! ### One Gaussian coordinate -/

private lemma caps_poisson {M Γ : ℝ} (hM : 0 < M) (hΓ : 0 < Γ) (c : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Γ / ((g / Real.sqrt M + c) ^ 2 + Γ ^ 2)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) := by
  have hr : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  set r := Real.sqrt M
  have hγ : (r * Γ).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (mul_pos hr hΓ)).ne'
  have hm : Measurable fun g : ℝ => ENNReal.ofReal (Γ / ((g / r + c) ^ 2 + Γ ^ 2)) := by fun_prop
  have hker : ∀ g : ℝ, ENNReal.ofReal (Γ / ((g / r + c) ^ 2 + Γ ^ 2)) =
      ENNReal.ofReal (r * Real.pi) * cauchyPDF (-(c * r)) (r * Γ).toNNReal g := fun g => by
    have hpi := Real.pi_pos
    have h1 : 0 < (g / r + c) ^ 2 + Γ ^ 2 := by positivity
    have h2 : (g - -(c * r)) ^ 2 + (r * Γ) ^ 2 = r ^ 2 * ((g / r + c) ^ 2 + Γ ^ 2) := by
      field_simp
      ring
    rw [cauchyPDF, ← ENNReal.ofReal_mul (by positivity), cauchyPDFReal,
      Real.coe_toNNReal _ (mul_pos hr hΓ).le, h2]
    congr 1
    field_simp
  have hden : ∀ g, gaussianPDF 0 1 g ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := fun g => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) zero_le_two
  have hpi : Real.sqrt (Real.pi / 2) = Real.pi / Real.sqrt (2 * Real.pi) := by
    have h0 := Real.pi_pos
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  calc _ ≤ ∫⁻ g, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
        (ENNReal.ofReal (r * Real.pi) * cauchyPDF (-(c * r)) (r * Γ).toNNReal g) :=
        lintegral_mono fun g => by
          rw [Pi.mul_apply, hker]
          exact mul_le_mul' (hden g) le_rfl
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ENNReal.ofReal (r * Real.pi) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_cauchyPDF_eq_one _ hγ, mul_one]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity), hpi]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- One site: the field there enters the potential with the factor `M^{-1/2}`, and nothing else
depends on it. -/
private lemma caps_site {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) (E : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (x : Site l) (H : ℝ → Matrix (Site l) (Site l) ℝ) (a : ℝ → Site l → ℝ)
    {H₀ : Matrix (Site l) (Site l) ℝ} {a₀ : Site l → ℝ} (hH₀ : H₀ᵀ = H₀) (ha₀ : ∀ y, 0 ≤ a₀ y)
    (hH : ∀ g, H g = H₀ + Matrix.diagonal (Pi.single x (g / Real.sqrt M)))
    (ha : ∀ g, a g = a₀) :
    ∫⁻ g, ENNReal.ofReal (scatResolvent (H g) (a g) E ξ x x).im ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M) := by
  obtain ⟨c, Γ, hΓ, h⟩ := caps_rank_one hH₀ ha₀ E hξ x
  simp only [hH, ha, h]
  exact caps_poisson hM hΓ c

/-! ### Markov and the product structure -/

private lemma caps_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (B : α → Matrix ι ι ℂ) (hB : ∀ i j, Measurable fun w => B w i j) :
    Measurable fun w => (B w).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hB _ _)

private lemma caps_meas_res {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l]
    (H : α → Matrix (Site l) (Site l) ℝ) (a : α → Site l → ℝ) (E ξ : ℝ)
    (hH : ∀ i j, Measurable fun w => H w i j) (ha : ∀ i, Measurable fun w => a w i)
    (x y : Site l) : Measurable fun w => scatResolvent (H w) (a w) E ξ x y := by
  have hA : ∀ i j, Measurable fun w => scatArg (H w) (a w) E ξ i j := fun i j => by
    have h1 := hH i j
    have h2 := ha i
    simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> fun_prop
  simp only [scatResolvent_eq, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine (caps_meas_det _ hA).inv.mul (caps_meas_det _ fun i j => ?_)
  by_cases h : i = y
  · simp only [Matrix.updateRow_apply, ite_eq_left h]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, ite_eq_right h]
    exact hA i j

/-- Markov's inequality for `tr Im G_b`, from a bound on each diagonal term. -/
private lemma caps_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {l : ℕ} [NeZero l] (H : Ω → Matrix (Site l) (Site l) ℝ) (a : Ω → Site l → ℝ)
    (hH : ∀ w, (H w)ᵀ = H w) (ha : ∀ w x, 0 ≤ a w x)
    (hmH : ∀ i j, Measurable fun w => H w i j) (hma : ∀ i, Measurable fun w => a w i)
    (E : ℝ) {L K : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    (h : ∀ x, ∫⁻ w, ENNReal.ofReal (scatResolvent (H w) (a w) E L⁻¹ x x).im ∂μ ≤
      ENNReal.ofReal K) :
    μ.real {w | L < ‖scatResolvent (H w) (a w) E 0‖} ≤ 4 * (l : ℝ) ^ 2 * K / L := by
  have hm : ∀ x, Measurable fun w =>
      ENNReal.ofReal (scatResolvent (H w) (a w) E L⁻¹ x x).im := fun x =>
    (Complex.measurable_im.comp (caps_meas_res H a E _ hmH hma x x)).ennreal_ofReal
  set Φ := fun w => ∑ x, ENNReal.ofReal (scatResolvent (H w) (a w) E L⁻¹ x x).im with hΦ
  have mΦ : Measurable Φ := Finset.measurable_sum _ fun x _ => hm x
  have hsub : {w | L < ‖scatResolvent (H w) (a w) E 0‖} ⊆ {w | ENNReal.ofReal (L / 4) ≤ Φ w} :=
    fun w hw => by
      have h1 := caps_event (hH w) (ha w) E hL hw
      change ENNReal.ofReal (L / 4) ≤ ∑ x, ENNReal.ofReal _
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
        caps_im_nonneg (hH w) (ha w) E (inv_pos.2 hL) x]
      exact ENNReal.ofReal_le_ofReal h1
  have h2 : μ {w | ENNReal.ofReal (L / 4) ≤ Φ w} ≤ (∫⁻ w, Φ w ∂μ) / ENNReal.ofReal (L / 4) :=
    meas_ge_le_lintegral_div mΦ.aemeasurable (by simp [hL]) ENNReal.ofReal_ne_top
  have h3 : ∫⁻ w, Φ w ∂μ ≤ ENNReal.ofReal ((l : ℝ) ^ 2 * K) := by
    rw [hΦ, lintegral_finsetSum _ fun x _ => hm x]
    refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show Fintype.card (Site l) = l * l by simp, ENNReal.ofReal_mul (sq_nonneg _),
      ← Nat.cast_pow, ENNReal.ofReal_natCast, sq]
  have h4 : μ {w | L < ‖scatResolvent (H w) (a w) E 0‖} ≤
      ENNReal.ofReal (4 * (l : ℝ) ^ 2 * K / L) := by
    refine (measure_mono hsub).trans (h2.trans ((ENNReal.div_le_div_right h3 _).trans_eq ?_))
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4

/-- A bound for the integral over one coordinate, uniform in the others, bounds the integral. -/
private lemma caps_pi_le {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {F : (ι → X) → ℝ≥0∞} (hF : Measurable F) (i : ι)
    {K : ℝ≥0∞} (h : ∀ x : ι → X, ∫⁻ z, F (Function.update x i z) ∂μ ≤ K) :
    ∫⁻ x, F x ∂Measure.pi (fun _ : ι => μ) ≤ K := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : ι => μ)
  rw [lintegral_eq_lmarginal_univ x₀, lmarginal_erase' _ hF (Finset.mem_univ i)]
  refine (lmarginal_mono (s := Finset.univ.erase i) (g := fun _ => K) (fun x => h x) x₀).trans_eq ?_
  unfold lmarginal
  rw [lintegral_const, measure_univ, mul_one]

/-! ### The law of one tile -/

section OneTile

variable {b q : ℕ} {t : Tile b q} {s : TileScale}

private lemma caps_branch [IsProbabilityMeasure t.prior] (j : Fin 3)
    (m : Measure (t.Lab × TileField (b * q))) [SFinite m] {c : ℝ≥0∞}
    (hm : m ≤ c • t.prior.prod (tileGauss (b * q))) {F : t.Sample → ℝ≥0∞} (hF : Measurable F)
    {K : ℝ≥0∞} (h : ∀ ℓ, ∫⁻ x, F (j, ℓ, x) ∂tileGauss (b * q) ≤ K) :
    ∫⁻ w, F w ∂(Measure.dirac j).prod m ≤ c * K := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  rw [Measure.dirac_prod, lintegral_map hF measurable_prodMk_left]
  refine (lintegral_mono' hm le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul' le_rfl ?_
  have hF' : Measurable fun w : t.Lab × TileField (b * q) => F (j, w) :=
    hF.comp measurable_prodMk_left
  rw [lintegral_prod _ hF'.aemeasurable]
  refine (lintegral_mono fun ℓ => h ℓ).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

private lemma caps_late_branch [IsProbabilityMeasure t.prior] {f : TileField (b * q) → ℝ≥0∞}
    {c : ℝ≥0∞} (hf : ∀ x, f x ≤ c) :
    t.prior.prod ((tileGauss (b * q)).withDensity f) ≤
      c • t.prior.prod (tileGauss (b * q)) := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  rw [← Measure.prod_smul_right]
  refine Measure.prod_mono le_rfl ?_
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ hf)

variable [NeZero b] [NeZero q]

/-- The subdensities of the statuses of one tile have total bound at most `3 / 2`. -/
private lemma caps_law (h : t.IsTileLaw s) (ν : Measure ℝ) {F : t.Sample → ℝ≥0∞}
    (hF : Measurable F) {K : ℝ≥0∞} (hK : ∀ j ℓ, ∫⁻ x, F (j, ℓ, x) ∂tileGauss (b * q) ≤ K) :
    ∫⁻ w, F w ∂t.law s ν ≤ ENNReal.ofReal (3 / 2) * K := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have := h.prior
  have h1 : t.present ≤ ENNReal.ofReal s.Λ • t.prior.prod (tileGauss (b * q)) := by
    rw [Tile.present, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ h.sup_dens)
  have h2 := caps_late_branch (t := t) (f := t.lateIn) fun x => (h.sup_late x).1
  have h0 := caps_late_branch (t := t) (f := t.absent s ν) (c := 1) fun _ => tsub_le_self
  have hc : ENNReal.ofReal s.p * ENNReal.ofReal s.Λ +
      ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' + 1 ≤ ENNReal.ofReal (3 / 2) := by
    have h4 := h.small
    have h5 := h.dens_nonneg
    have h6 := h.p_pos.le
    have h7 := h.late_nonneg.1
    rw [← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul h7,
      ← ENNReal.ofReal_add (mul_nonneg h6 h5.1) (mul_nonneg h7 h5.2), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h6 h5.1) (mul_nonneg h7 h5.2)) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold Tile.law
  rw [lintegral_add_measure, lintegral_add_measure, Measure.prod_smul_right,
    Measure.prod_smul_right, lintegral_smul_measure, lintegral_smul_measure]
  simp only [smul_eq_mul]
  calc _ ≤ ENNReal.ofReal s.p * (ENNReal.ofReal s.Λ * K) +
        ENNReal.ofReal s.p' * (ENNReal.ofReal s.Λ' * K) + 1 * K := by
        refine add_le_add (add_le_add (mul_le_mul' le_rfl ?_) (mul_le_mul' le_rfl ?_)) ?_
        · exact caps_branch 1 _ h1 hF (hK 1)
        · exact caps_branch 2 _ h2 hF (hK 2)
        · exact caps_branch 0 _ h0 hF (hK 0)
    _ = (ENNReal.ofReal s.p * ENNReal.ofReal s.Λ +
        ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' + 1) * K := by ring
    _ ≤ _ := mul_le_mul' hc le_rfl

/-- The same for the law with the second alternative alone. -/
private lemma caps_late (h : t.IsTileLaw s) {F : t.Sample → ℝ≥0∞} (hF : Measurable F) {K : ℝ≥0∞}
    (hK : ∀ j ℓ, ∫⁻ x, F (j, ℓ, x) ∂tileGauss (b * q) ≤ K) :
    ∫⁻ w, F w ∂t.lateLaw s ≤ ENNReal.ofReal (3 / 2) * K := by
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have := h.prior
  have h2 := caps_late_branch (t := t) (f := t.lateIn) fun x => (h.sup_late x).1
  have h0 := caps_late_branch (t := t) (c := 1)
    (f := fun x => 1 - ENNReal.ofReal s.p' * t.lateOut x) fun _ => tsub_le_self
  have hc : ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' + 1 ≤ ENNReal.ofReal (3 / 2) := by
    have h4 := h.small
    have h5 := h.dens_nonneg
    have h6 := h.p_pos.le
    have h7 := h.late_nonneg.1
    rw [← ENNReal.ofReal_mul h7, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (mul_nonneg h7 h5.2) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg h6 h5.1])
  unfold Tile.lateLaw
  rw [lintegral_add_measure, Measure.prod_smul_right, lintegral_smul_measure]
  simp only [smul_eq_mul]
  calc _ ≤ ENNReal.ofReal s.p' * (ENNReal.ofReal s.Λ' * K) + 1 * K := by
        refine add_le_add (mul_le_mul' le_rfl ?_) ?_
        · exact caps_branch 2 _ h2 hF (hK 2)
        · exact caps_branch 0 _ h0 hF (hK 0)
    _ = (ENNReal.ofReal s.p' * ENNReal.ofReal s.Λ' + 1) * K := by ring
    _ ≤ _ := mul_le_mul' hc le_rfl

end OneTile

/-! ### Laws of independent tiles -/

private lemma caps_sqrt_pi_half : Real.sqrt (Real.pi / 2) ≤ 4 / 3 := by
  rw [Real.sqrt_le_left (by norm_num)]
  linarith [Real.pi_lt_d2]

section Tiles

variable {b q m : ℕ} [NeZero b] [NeZero q] [NeZero m]

/-- A site is determined by its tile and its position in the tile. -/
private lemma caps_site_inj {x y : Site (b * m * q)} (h1 : tileOf b q m x = tileOf b q m y)
    (h2 : tilePos b q m x = tilePos b q m y) : x = y := by
  have key : ∀ u v : ZMod (b * m * q),
      ((u.val / (b * q) : ℕ) : ZMod m) = ((v.val / (b * q) : ℕ) : ZMod m) →
      Fin.ofNat (b * q) u.val = Fin.ofNat (b * q) v.val → u = v := by
    intro u v h3 h4
    have hlt : ∀ w : ZMod (b * m * q), w.val / (b * q) < m := fun w => by
      refine Nat.div_lt_of_lt_mul ?_
      rw [show b * q * m = b * m * q by ring]
      exact ZMod.val_lt w
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt u), Nat.mod_eq_of_lt (hlt v)] at h3
    have h5 : u.val % (b * q) = v.val % (b * q) := congrArg Fin.val h4
    apply ZMod.val_injective
    rw [← Nat.div_add_mod u.val (b * q), ← Nat.div_add_mod v.val (b * q), h3, h5]
  exact Prod.ext (key _ _ (congrArg Prod.fst h1) (congrArg Prod.fst h2))
    (key _ _ (congrArg Prod.snd h1) (congrArg Prod.snd h2))

/-- The field at one position of one tile enters the glued potential at one site. -/
private lemma caps_glue (M : ℝ) (w : Site m → TileField (b * q)) (x : Site (b * m * q))
    (y : TileField (b * q)) (g : ℝ) :
    gluePot b q m M (Function.update w (tileOf b q m x)
        (Function.update y (tilePos b q m x) g)) =
      gluePot b q m M (Function.update w (tileOf b q m x)
        (Function.update y (tilePos b q m x) 0)) + Pi.single x (g / Real.sqrt M) := by
  funext z
  rw [Pi.add_apply]
  unfold gluePot
  by_cases hz : z = x
  · subst hz
    simp only [Function.update_self, Pi.single_eq_same, zero_div, zero_add]
  rw [Pi.single_eq_of_ne hz, add_zero]
  by_cases h1 : tileOf b q m z = tileOf b q m x
  · have h2 : tilePos b q m z ≠ tilePos b q m x := fun h2 => hz (caps_site_inj h1 h2)
    simp only [h1, Function.update_self, Function.update_of_ne h2]
  · simp only [Function.update_of_ne h1]

omit [NeZero m] in
private lemma caps_meas_glue {Ω : Type*} [MeasurableSpace Ω] (M : ℝ)
    (f : Ω → Site m → TileField (b * q)) (hf : ∀ c, Measurable fun w => f w c)
    (x : Site (b * m * q)) : Measurable fun w => gluePot b q m M (f w) x :=
  ((measurable_pi_apply (tilePos b q m x)).comp (hf (tileOf b q m x))).div_const _

private lemma caps_meas_torus {Ω : Type*} [MeasurableSpace Ω] {l : ℕ} [NeZero l]
    (v : Ω → Site l → ℝ) (hv : ∀ x, Measurable fun w => v w x) (i j : Site l) :
    Measurable fun w => torusHam l (v w) i j := by
  unfold torusHam
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  refine measurable_const.add ?_
  split_ifs
  · exact hv i
  · exact measurable_const

/-- Markov's inequality for independent tiles, from a bound on each diagonal term after the
integration of its own tile. -/
private lemma caps_bound {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (H : (Site m → X) → Matrix (Site (b * m * q)) (Site (b * m * q)) ℝ)
    (a : (Site m → X) → Site (b * m * q) → ℝ) (hH : ∀ w, (H w)ᵀ = H w) (ha : ∀ w x, 0 ≤ a w x)
    (hmH : ∀ i j, Measurable fun w => H w i j) (hma : ∀ i, Measurable fun w => a w i)
    (E M : ℝ) {L : ℝ} (hL : 0 < L)
    (hsite : ∀ x (ω : Site m → X), Measurable (fun w : Site m → X =>
        ENNReal.ofReal (scatResolvent (H w) (a w) E L⁻¹ x x).im) →
      ∫⁻ z, ENNReal.ofReal (scatResolvent (H (Function.update ω (tileOf b q m x) z))
        (a (Function.update ω (tileOf b q m x) z)) E L⁻¹ x x).im ∂ρ ≤
      ENNReal.ofReal (3 / 2) * ENNReal.ofReal (Real.sqrt (Real.pi / 2) * Real.sqrt M)) :
    (Measure.pi fun _ : Site m => ρ).real {w | L < ‖scatResolvent (H w) (a w) E 0‖} ≤
      8 * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt M / L := by
  refine (caps_markov _ H a hH ha hmH hma E (K := 3 / 2 *
    (Real.sqrt (Real.pi / 2) * Real.sqrt M)) hL (by positivity) fun x => ?_).trans ?_
  · have hm : Measurable fun w : Site m → X =>
        ENNReal.ofReal (scatResolvent (H w) (a w) E L⁻¹ x x).im :=
      (Complex.measurable_im.comp (caps_meas_res H a E _ hmH hma x x)).ennreal_ofReal
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact caps_pi_le ρ hm (tileOf b q m x) fun ω => hsite x ω hm
  · refine div_le_div_of_nonneg_right ?_ hL.le
    have h1 : 0 ≤ ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt M := by positivity
    nlinarith [mul_le_mul_of_nonneg_left caps_sqrt_pi_half h1]

/-- The cap for independent tiles without clocks and shifts, when the strengths do not depend on
the fields. -/
private lemma caps_sample {t : Tile b q} {s : TileScale} (hM : 0 < s.M) (ρ : Measure t.Sample)
    [IsProbabilityMeasure ρ]
    (hρ : ∀ F : t.Sample → ℝ≥0∞, Measurable F → ∀ K : ℝ≥0∞,
      (∀ j ℓ, ∫⁻ x, F (j, ℓ, x) ∂tileGauss (b * q) ≤ K) →
      ∫⁻ w, F w ∂ρ ≤ ENNReal.ofReal (3 / 2) * K)
    (a : (Site m → t.Sample) → Site (b * m * q) → ℝ) (ha : ∀ w x, 0 ≤ a w x)
    (hma : ∀ i, Measurable fun w => a w i)
    (haf : ∀ w w' : Site m → t.Sample, (∀ c, (w c).1 = (w' c).1) → a w = a w') {L : ℝ}
    (hL : 0 < L) :
    (Measure.pi fun _ : Site m => ρ).real {w | L <
        ‖scatResolvent (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2)) (a w)
          s.E 0‖} ≤
      8 * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / L := by
  have hmf : ∀ c : Site m, Measurable fun w : Site m → t.Sample => (w c).2.2 := fun c =>
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply c))
  refine caps_bound ρ _ a (fun w => caps_torus_symm _) ha
    (caps_meas_torus _ fun x => caps_meas_glue _ _ hmf x) hma s.E s.M hL fun x ω hm => ?_
  refine hρ _ (hm.comp (measurable_update ω)) _ fun j ℓ => ?_
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hput : Measurable fun y : TileField (b * q) =>
      Function.update ω (tileOf b q m x) (j, ℓ, y) :=
    (measurable_update ω).comp (measurable_prodMk_left.comp measurable_prodMk_left)
  refine caps_pi_le (gaussianReal 0 1) (hm.comp hput) (tilePos b q m x) fun y => ?_
  have hfields : ∀ z : t.Sample,
      (fun c => (Function.update ω (tileOf b q m x) z c).2.2) =
        Function.update (fun c => (ω c).2.2) (tileOf b q m x) z.2.2 := fun z =>
    Function.comp_update (fun w : t.Sample => w.2.2) ω _ z
  refine caps_site hM s.E (inv_pos.2 hL) x _ _
    (H₀ := torusHam (b * m * q) (gluePot b q m s.M fun c =>
      (Function.update ω (tileOf b q m x)
        (j, ℓ, Function.update y (tilePos b q m x) 0) c).2.2))
    (a₀ := a (Function.update ω (tileOf b q m x)
      (j, ℓ, Function.update y (tilePos b q m x) 0)))
    (caps_torus_symm _) (ha _) (fun g => ?_) fun g => haf _ _ fun c => ?_
  · rw [hfields, hfields, caps_glue, caps_torus_add]
  · by_cases hc : c = tileOf b q m x
    · subst hc
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hc]

end Tiles

/-! ### The full sample -/

section FullLaws

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

private lemma caps_full_prob (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    IsProbabilityMeasure (fullTile χ s A τ t ν n) := by
  have := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have := fun c => masked_shift_prob hχ A c
  unfold fullTile
  infer_instance

omit [NeZero b] [NeZero q] in
private lemma caps_meas_shift (kept : Bool) (θ : ℝ) :
    Measurable fun ω : FullSample t n => fullShift kept θ ω := by
  have hs : MeasurableSet {ω : FullSample t n | ω.1.1 = 1} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton (1 : Fin 3))
  have hk : ∀ k, Measurable fun ω : FullSample t n => ω.2.1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hu : ∀ k, Measurable fun ω : FullSample t n => ω.2.2 k := fun k =>
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  unfold fullShift
  refine Measurable.ite hs ?_ measurable_const
  cases kept
  · simp only [Bool.false_eq_true, ite_false]
    exact Finset.measurable_sum _ fun k _ => hu k
  · simp only [ite_true]
    exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_le (hk k) measurable_const) (hu _) measurable_const

omit [NeZero b] [NeZero q] in
private lemma caps_meas_str (kept : Bool) (θ : ℝ) :
    Measurable fun ω : FullSample t n => fullStr s τ kept θ ω := by
  have hs : ∀ i : Fin 3, MeasurableSet {ω : FullSample t n | ω.1.1 = i} := fun i =>
    (measurable_fst.comp measurable_fst) (measurableSet_singleton i)
  have hk : ∀ k, Measurable fun ω : FullSample t n => ω.2.1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  unfold fullStr
  refine Measurable.ite (hs 1) ?_ (Measurable.ite (hs 2) measurable_const measurable_const)
  cases kept
  · simp only [Bool.false_eq_true, ite_false]
    exact measurable_const
  · simp only [ite_true, Finset.card_filter, Nat.cast_sum, Nat.cast_ite]
    refine measurable_const.mul (measurable_const.add (measurable_const.mul ?_))
    exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_lt measurable_const (hk k)) measurable_const measurable_const

private lemma caps_str_nonneg (h : t.IsTileLaw s) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (kept : Bool)
    (θ : ℝ) (ω : FullSample t n) : 0 ≤ fullStr s τ kept θ ω := by
  unfold fullStr
  split_ifs
  · refine mul_nonneg h.p_pos.le (add_nonneg hτ (mul_nonneg ?_ (Nat.cast_nonneg _)))
    exact div_nonneg (sub_nonneg.2 hτ1) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact h.late_nonneg.2
  · exact le_rfl

omit [NeZero m] in
private lemma caps_atCentres_nonneg {f : Site m → ℝ} (hf : ∀ c, 0 ≤ f c) (x : Site (b * m * q)) :
    0 ≤ atCentres b q m f x := by
  unfold atCentres
  split_ifs
  exacts [hf _, le_rfl]

omit [NeZero b] [NeZero q] in
/-- The shift of a tile does not depend on its field. -/
private lemma caps_shift_field (kept : Bool) (θ : ℝ) (j : Fin 3) (ℓ : t.Lab)
    (y y' : TileField (b * q)) (r : (Fin n → ℝ) × (Option (Fin n) → ℝ)) :
    fullShift (t := t) kept θ ((j, ℓ, y), r) = fullShift (t := t) kept θ ((j, ℓ, y'), r) := by
  simp only [fullShift]

omit [NeZero b] [NeZero q] in
/-- The strength of a tile does not depend on its field. -/
private lemma caps_str_field (kept : Bool) (θ : ℝ) (j : Fin 3) (ℓ : t.Lab)
    (y y' : TileField (b * q)) (r : (Fin n → ℝ) × (Option (Fin n) → ℝ)) :
    fullStr (t := t) s τ kept θ ((j, ℓ, y), r) = fullStr (t := t) s τ kept θ ((j, ℓ, y'), r) := by
  simp only [fullStr]

private lemma caps_full (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) {spec : Site (b * m * q) → ℝ}
    (hspec : ∀ x, 0 ≤ spec x) (Q : Finset (Site m)) (θ : Site m → ℝ) {L : ℝ} (hL : 0 < L) :
    (fullLaw χ s A τ t ν m n).real {ω | L < ‖maskInv s τ t spec Q θ ω‖} ≤
      8 * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / L := by
  have := caps_full_prob (A := A) (τ := τ) (n := n) hχ h hν hR
  have := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have := fun c => masked_shift_prob hχ A c
  have hmf : ∀ c : Site m, Measurable fun ω : Site m → FullSample t n => (ω c).1.2.2 := fun c =>
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply c)))
  have hmv : ∀ x, Measurable fun ω : Site m → FullSample t n =>
      (gluePot b q m s.M (fun c => (ω c).1.2.2) +
        atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c)) x := fun x =>
    (caps_meas_glue _ _ hmf x).add (masked_meas_atCentres _
      (fun c => (caps_meas_shift _ _).comp (measurable_pi_apply c)) x)
  have hma : ∀ x, Measurable fun ω : Site m → FullSample t n =>
      (atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + spec) x := fun x =>
    (masked_meas_atCentres _
      (fun c => (caps_meas_str _ _).comp (measurable_pi_apply c)) x).add measurable_const
  unfold fullLaw maskInv
  refine caps_bound (fullTile χ s A τ t ν n) _ _ (fun w => caps_torus_symm _)
    (fun w x => add_nonneg (caps_atCentres_nonneg
      (fun c => caps_str_nonneg h hτ hτ1 _ _ _) x) (hspec x))
    (caps_meas_torus _ hmv) hma s.E s.M hL fun x ω hm => ?_
  have hF : Measurable fun z : FullSample t n =>
      ENNReal.ofReal (scatResolvent (torusHam (b * m * q)
        (gluePot b q m s.M (fun c => (Function.update ω (tileOf b q m x) z c).1.2.2) +
          atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c)
            (Function.update ω (tileOf b q m x) z c)))
        (atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c)
          (Function.update ω (tileOf b q m x) z c)) + spec) s.E L⁻¹ x x).im :=
    hm.comp (measurable_update ω)
  refine (lintegral_prod_symm' (μ := t.law s ν) (ν := (Measure.pi fun _ : Fin n =>
      expMeasure 1).prod (Measure.pi fun k : Option (Fin n) =>
        shiftLaw χ A (k.elim (s.p * τ) fun _ => s.p * copyBeta τ n).toNNReal)) _ hF).trans_le ?_
  refine (lintegral_mono fun r => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  refine caps_law h ν (hF.comp measurable_prodMk_right) fun j ℓ => ?_
  have : IsProbabilityMeasure (tileGauss (b * q)) := by
    unfold tileGauss
    infer_instance
  have hput : Measurable fun y : TileField (b * q) => (((j, ℓ, y), r) : FullSample t n) :=
    measurable_prodMk_right.comp (measurable_prodMk_left.comp measurable_prodMk_left)
  refine caps_pi_le (gaussianReal 0 1) (hF.comp hput) (tilePos b q m x) fun y => ?_
  have hfields : ∀ z : FullSample t n,
      (fun c => (Function.update ω (tileOf b q m x) z c).1.2.2) =
        Function.update (fun c => (ω c).1.2.2) (tileOf b q m x) z.1.2.2 := fun z =>
    Function.comp_update (fun w : FullSample t n => w.1.2.2) ω _ z
  have hshift : ∀ g : ℝ,
      (fun c => fullShift (decide (c ∈ Q)) (θ c) (Function.update ω (tileOf b q m x)
        ((j, ℓ, Function.update y (tilePos b q m x) g), r) c)) =
      (fun c => fullShift (decide (c ∈ Q)) (θ c) (Function.update ω (tileOf b q m x)
        ((j, ℓ, Function.update y (tilePos b q m x) 0), r) c)) := fun g => by
    funext c
    by_cases hc : c = tileOf b q m x
    · subst hc
      rw [Function.update_self, Function.update_self]
      exact caps_shift_field _ _ _ _ _ _ _
    · rw [Function.update_of_ne hc, Function.update_of_ne hc]
  have hstr : ∀ g : ℝ,
      (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (Function.update ω (tileOf b q m x)
        ((j, ℓ, Function.update y (tilePos b q m x) g), r) c)) =
      (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (Function.update ω (tileOf b q m x)
        ((j, ℓ, Function.update y (tilePos b q m x) 0), r) c)) := fun g => by
    funext c
    by_cases hc : c = tileOf b q m x
    · subst hc
      rw [Function.update_self, Function.update_self]
      exact caps_str_field _ _ _ _ _ _ _
    · rw [Function.update_of_ne hc, Function.update_of_ne hc]
  refine caps_site h.M_pos s.E (inv_pos.2 hL) x _ _
    (H₀ := torusHam (b * m * q) (gluePot b q m s.M (fun c => (Function.update ω (tileOf b q m x)
        ((j, ℓ, Function.update y (tilePos b q m x) 0), r) c).1.2.2) +
      atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (Function.update ω
        (tileOf b q m x) ((j, ℓ, Function.update y (tilePos b q m x) 0), r) c)))
    (a₀ := atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (Function.update ω
      (tileOf b q m x) ((j, ℓ, Function.update y (tilePos b q m x) 0), r) c)) + spec)
    (caps_torus_symm _)
    (fun z => add_nonneg (caps_atCentres_nonneg (fun c => caps_str_nonneg h hτ hτ1 _ _ _) z)
      (hspec z))
    (fun g => ?_) fun g => by rw [hstr g]
  rw [hshift g, hfields, hfields, caps_glue, add_right_comm, caps_torus_add]

end FullLaws

/-- (51.3) [eq:P78], (57.1) [eq:C27] for every deterministic mask, all deterministic times and all
added nonnegative strengths, with a numerical constant. -/
theorem mask_cap : ∃ C : ℝ, 0 < C ∧ ∀ {χ : ℝ → ℝ}, IsShiftCutoff χ →
    ∀ (b q m n : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (A τ L₁ : ℝ) (t : Tile b q)
      (ν : Measure ℝ) (spec : Site (b * m * q) → ℝ) (Q : Finset (Site m)) (θ : Site m → ℝ),
      t.IsTileLaw s → IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) → 0 < A → 0 ≤ τ → τ ≤ 1 →
      (∀ x, 0 ≤ spec x) → 0 < L₁ →
      (fullLaw χ s A τ t ν m n).real {ω | L₁ < ‖maskInv s τ t spec Q θ ω‖} ≤
        C * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / L₁ :=
  ⟨8, by norm_num, fun hχ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q θ h hν hR _ hτ hτ1 hspec hL =>
    caps_full hχ h hν hR hτ hτ1 hspec Q θ hL⟩

/-- (51.3) [eq:P78] at time zero, for a pure or mixed law. -/
theorem start_cap : ∃ C : ℝ, 0 < C ∧
    ∀ (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (L₁ : ℝ) (t : Tile b q)
      (ν : Measure ℝ) (spec : Site (b * m * q) → ℝ), t.IsTileLaw s → IsProbabilityMeasure ν →
      (∀ᵐ y ∂ν, |y| ≤ s.R) → (∀ x, 0 ≤ spec x) → 0 < L₁ →
      (startLaw s t ν m).real {w | L₁ < ‖scatResolvent (startHam s t m w)
        (atCentres b q m (startStr s w) + spec) s.E 0‖} ≤
        C * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / L₁ := by
  refine ⟨8, by norm_num, ?_⟩
  intro b q m _ _ _ s L₁ t ν spec h hν hR hspec hL
  have := t.law_isProbability h hν hR
  have hs : ∀ (w : Site m → t.Sample) (c : Site m), 0 ≤ startStr s w c := fun w c => by
    unfold startStr
    split_ifs
    exacts [h.p_pos.le, h.late_nonneg.2, le_rfl]
  have hms : ∀ c : Site m, Measurable fun w : Site m → t.Sample => startStr s w c := fun c => by
    have hc : ∀ i : Fin 3, MeasurableSet {w : Site m → t.Sample | (w c).1 = i} := fun i =>
      (measurable_fst.comp (measurable_pi_apply c)) (measurableSet_singleton i)
    unfold startStr
    exact Measurable.ite (hc 1) measurable_const
      (Measurable.ite (hc 2) measurable_const measurable_const)
  unfold startLaw startHam
  exact caps_sample h.M_pos (t.law s ν) (fun F hF K hK => caps_law h ν hF hK) _
    (fun w x => add_nonneg (caps_atCentres_nonneg (hs w) x) (hspec x))
    (fun x => (masked_meas_atCentres _ hms x).add measurable_const)
    (fun w w' hw => by
      have h1 : startStr s w = startStr s w' := funext fun c => by
        unfold startStr
        rw [hw c]
      rw [h1]) hL

/-- The cap of the law with the second alternative alone, as `early_removal` asks (§64.2). -/
theorem late_cap : ∃ C : ℝ, 0 < C ∧
    ∀ (b q m : ℕ) [NeZero b] [NeZero q] [NeZero m] (s : TileScale) (L₁ : ℝ) (t : Tile b q),
      t.IsTileLaw s → 0 < L₁ →
      (Measure.pi fun _ : Site m => t.lateLaw s).real {w | L₁ <
        ‖scatResolvent (lateHam s t m w).1 (lateHam s t m w).2 s.E 0‖} ≤
        C * ((b * m * q : ℕ) : ℝ) ^ 2 * Real.sqrt s.M / L₁ := by
  refine ⟨8, by norm_num, ?_⟩
  intro b q m _ _ _ s L₁ t h hL
  have := t.lateLaw_isProbability h
  have hs : ∀ (w : Site m → t.Sample) (c : Site m),
      0 ≤ (fun c => if (w c).1 = 2 then s.σ' else 0) c := fun w c => by
    dsimp only
    split_ifs
    exacts [h.late_nonneg.2, le_rfl]
  have hms : ∀ c : Site m, Measurable fun w : Site m → t.Sample =>
      if (w c).1 = 2 then s.σ' else 0 := fun c =>
    Measurable.ite ((measurable_fst.comp (measurable_pi_apply c))
      (measurableSet_singleton (2 : Fin 3))) measurable_const measurable_const
  unfold lateHam
  exact caps_sample h.M_pos (t.lateLaw s) (fun F hF K hK => caps_late h hF hK) _
    (fun w x => caps_atCentres_nonneg (hs w) x)
    (fun x => masked_meas_atCentres _ hms x)
    (fun w w' hw => by
      have h1 : (fun c => if (w c).1 = 2 then s.σ' else 0) =
          fun c => if (w' c).1 = 2 then s.σ' else 0 := funext fun c => by rw [hw c]
      rw [h1]) hL

/-- The cap of the Gaussian law with added strengths, as `gauss_return` asks (§59.2). -/
theorem gauss_cap : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (M E L₁ : ℝ) (spec : Site l → ℝ),
    0 < M → (∀ x, 0 ≤ spec x) → 0 < L₁ →
    (Anderson2D.noiseLaw l).real {g | L₁ < ‖scatResolvent (torusHam l fun x => g x / Real.sqrt M)
      spec E 0‖} ≤ C * (l : ℝ) ^ 2 * Real.sqrt M / L₁ := by
  refine ⟨8, by norm_num, ?_⟩
  intro l _ M E L₁ spec hM hspec hL
  unfold Anderson2D.noiseLaw
  have hmv : ∀ x : Site l, Measurable fun g : Site l → ℝ => g x / Real.sqrt M := fun x =>
    (measurable_pi_apply x).div_const _
  have hmH : ∀ i j, Measurable fun g : Site l → ℝ =>
      torusHam l (fun x => g x / Real.sqrt M) i j :=
    caps_meas_torus (fun (g : Site l → ℝ) x => g x / Real.sqrt M) hmv
  refine (caps_markov (Measure.pi fun _ : Site l => gaussianReal 0 1)
    (fun g => torusHam l fun x => g x / Real.sqrt M) (fun _ => spec)
    (fun _ => caps_torus_symm _) (fun _ => hspec) hmH (fun _ => measurable_const) E
    (K := Real.sqrt (Real.pi / 2) * Real.sqrt M) hL (by positivity) fun x => ?_).trans ?_
  · have hm : Measurable fun g : Site l → ℝ => ENNReal.ofReal
        (scatResolvent (torusHam l fun x => g x / Real.sqrt M) spec E L₁⁻¹ x x).im :=
      (Complex.measurable_im.comp (caps_meas_res
        (fun g : Site l → ℝ => torusHam l fun x => g x / Real.sqrt M) (fun _ => spec) E L₁⁻¹ hmH
        (fun _ => measurable_const) x x)).ennreal_ofReal
    refine caps_pi_le (gaussianReal 0 1) (F := fun g => ENNReal.ofReal
      (scatResolvent (torusHam l fun x => g x / Real.sqrt M) spec E L₁⁻¹ x x).im) hm x
      fun g => ?_
    refine caps_site hM E (inv_pos.2 hL) x
      (fun z => torusHam l fun y => Function.update g x z y / Real.sqrt M) (fun _ => spec)
      (H₀ := torusHam l fun y => Function.update g x 0 y / Real.sqrt M) (a₀ := spec)
      (caps_torus_symm _) hspec (fun z => ?_) fun _ => rfl
    have h1 : (fun y => Function.update g x z y / Real.sqrt M) =
        (fun y => Function.update g x 0 y / Real.sqrt M) + Pi.single x (z / Real.sqrt M) := by
      funext y
      rw [Pi.add_apply]
      by_cases hy : y = x
      · subst hy
        rw [Function.update_self, Function.update_self, Pi.single_eq_same, zero_div, zero_add]
      · rw [Function.update_of_ne hy, Function.update_of_ne hy, Pi.single_eq_of_ne hy, add_zero]
    rw [h1, caps_torus_add]
  · refine div_le_div_of_nonneg_right ?_ hL.le
    have h1 : 0 ≤ (l : ℝ) ^ 2 * Real.sqrt M := by positivity
    nlinarith [mul_le_mul_of_nonneg_left caps_sqrt_pi_half h1]

/-- The splice of two independent samples along a radius has the law of one sample (§57). -/
theorem splice_law {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {b q m n : ℕ} [NeZero b] [NeZero q]
    [NeZero m] {s : TileScale} {A τ : ℝ} {t : Tile b q} {ν : Measure ℝ} (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A)
    (i : Site (b * m * q)) (r : ℝ) :
    ((fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n)).map
      (fun z => splice i r z.1 z.2) = fullLaw χ s A τ t ν m n := by
  have := caps_full_prob (A := A) (τ := τ) (n := n) hχ h hν hR
  have h1 := measurePreserving_arrowProdEquivProdArrow _ _ (Site m)
    (fun _ => fullTile χ s A τ t ν n) (fun _ => fullTile χ s A τ t ν n)
  have h2 := measurePreserving_pi
    (fun _ : Site m => (fullTile χ s A τ t ν n).prod (fullTile χ s A τ t ν n))
    (fun _ => fullTile χ s A τ t ν n)
    (f := fun c z => if unitDist i (centreSite b q m c) < r then z.1 else z.2) fun c => by
      by_cases hc : unitDist i (centreSite b q m c) < r
      · simp only [ite_eq_left hc]
        exact measurePreserving_fst
      · simp only [ite_eq_right hc]
        exact measurePreserving_snd
  have hf : (fun z : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      splice i r z.1 z.2) = (fun w c => if unitDist i (centreSite b q m c) < r then (w c).1
        else (w c).2) ∘ (MeasurableEquiv.arrowProdEquivProdArrow _ _ (Site m)).symm := by
    funext z c
    unfold splice
    split_ifs with hc <;> simp [hc, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow]
  rw [hf]
  exact (h2.comp (h1.symm _)).map_eq

end AndersonEdge
