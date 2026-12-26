module

public import AndersonEdge.Removal.Basic
public import Anderson2D.Native.Defs
public import Anderson2D.Native.TwoCopy
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Native.Root

/-!
# Point compressions at zero and at positive height

The identities of §53.3 for one Hamiltonian: the count of the marks, the change
of the compression with the height, and the change by the final variance.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Native Anderson2D.Transmission Anderson2D.Sampling

noncomputable section

namespace AndersonEdge.Incoming

variable {N : ℕ} [NeZero N]

/-! ### The quadratic form of a pencil -/

/-- For real symmetric `H` the imaginary part of the form of `H + diag d` at `g` is
`∑ Im d_i |g_i|²`. -/
private theorem compress_quad {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (d g : Site N → ℂ) :
    (star g ⬝ᵥ ((H.map (fun t => (t : ℂ)) + diagonal d) *ᵥ g)).im =
      ∑ i, (d i).im * ‖g i‖ ^ 2 := by
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    ext i j
    have h := congrFun (congrFun hH i) j
    rw [Matrix.transpose_apply] at h
    simp [h]
  have h0 : (star g ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ g).im = 0 :=
    hHerm.im_star_dotProduct_mulVec_self g
  rw [add_mulVec, dotProduct_add, Complex.add_im, h0, zero_add, dotProduct, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : star g i * (diagonal d *ᵥ g) i = d i * ((‖g i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [h1, Complex.im_mul_ofReal]

/-- The energy inequality of a dissipative pencil: if `Im d = -b` and `(H + diag d) g = w`, then
`∑ b |g|² ≤ ∑ |w| |g|`. -/
private theorem compress_energy {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {d : Site N → ℂ}
    (g w : Site N → ℂ) {b : Site N → ℝ} (hd : ∀ i, (d i).im = -b i)
    (hg : (H.map (fun t => (t : ℂ)) + diagonal d) *ᵥ g = w) :
    ∑ i, b i * ‖g i‖ ^ 2 ≤ ∑ i, ‖w i‖ * ‖g i‖ := by
  have h := compress_quad hH d g
  rw [hg] at h
  have h1 : ∑ i, b i * ‖g i‖ ^ 2 = -(star g ⬝ᵥ w).im := by
    rw [h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hd]; ring
  rw [h1]
  refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star, mul_comm]

/-! ### The pencils and their inverses -/

omit [NeZero N] in
/-- The argument of the resolvent is `H` plus a diagonal matrix. -/
private theorem compress_arg_eq (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ξ : ℝ) :
    scatArg H a E ξ = H.map (fun t => (t : ℂ)) +
      diagonal (fun x => -(E : ℂ) - Complex.I * (a x : ℂ) - Complex.I * ξ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [scatArg]
    ring
  · simp [scatArg, h]

omit [NeZero N] in
/-- The imaginary part of the diagonal of the argument is `-(a + ξ)`. -/
private theorem compress_arg_im (a : Site N → ℝ) (E ξ : ℝ) (x : Site N) :
    (-(E : ℂ) - Complex.I * (a x : ℂ) - Complex.I * ξ).im = -(a x + ξ) := by
  simp
  ring

/-- The resolvent of a real symmetric matrix is symmetric. -/
private theorem compress_res_symm {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E ξ : ℝ) (x y : Site N) : scatResolvent H a E ξ x y = scatResolvent H a E ξ y x := by
  have hA : (scatArg H a E ξ)ᵀ = scatArg H a E ξ := by
    rw [compress_arg_eq, transpose_add, diagonal_transpose, ← transpose_map, hH]
  have hT : (scatResolvent H a E ξ)ᵀ = scatResolvent H a E ξ := by
    rw [scatResolvent_eq, transpose_nonsing_inv, hA]
  exact congrFun (congrFun hT y) x

/-- The entries of `S - I`. -/
private theorem compress_scat_sub (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ξ : ℝ)
    (x y : Site N) : (scatMatrix H a E ξ - 1) x y =
      2 * Complex.I * ((Real.sqrt (a x) : ℂ) * scatResolvent H a E ξ x y *
        (Real.sqrt (a y) : ℂ)) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, mul_diagonal, diagonal_mul,
    smul_eq_mul]

/-- The entries of `S_f - I`. -/
private theorem compress_ct_sub (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E δ η : ℝ)
    (x y : Site N) : (ctScat H a E δ η - 1) x y =
      2 * Complex.I * ((Real.sqrt (a x) : ℂ) *
        (ctPencil H a E δ η (-Complex.I) (ctRoot H a E δ η (-Complex.I)))⁻¹ x y *
          (Real.sqrt (a y) : ℂ)) := by
  simp only [ctScat, add_sub_cancel_left, Matrix.smul_apply, mul_diagonal, diagonal_mul,
    smul_eq_mul]

/-- The squared norm of `2i √s g`. -/
private theorem compress_norm_sq {s : ℝ} (hs : 0 ≤ s) (g : ℂ) :
    ‖2 * Complex.I * ((Real.sqrt s : ℂ) * g)‖ ^ 2 = 4 * (s * ‖g‖ ^ 2) := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_mul, norm_mul, norm_mul, h2, Complex.norm_I,
    Complex.norm_of_nonneg (Real.sqrt_nonneg s), mul_one, mul_pow, mul_pow, Real.sq_sqrt hs]
  ring

/-! ### Rows -/

/-- A row of squared norm at most one gives a row of `S - I` of squared norm at most four. -/
private theorem compress_four {S : Matrix (Site N) (Site N) ℂ} {x : Site N}
    (h : ∑ y, ‖S x y‖ ^ 2 ≤ 1) : ∑ y, ‖(S - 1) x y‖ ^ 2 ≤ 4 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h ⊢
  have h1 : ∑ y ∈ Finset.univ.erase x, ‖(S - 1) x y‖ ^ 2 =
      ∑ y ∈ Finset.univ.erase x, ‖S x y‖ ^ 2 := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Matrix.sub_apply, one_apply_ne (Finset.ne_of_mem_erase hy).symm, sub_zero]
  have h2 : ‖(S - 1) x x‖ ≤ ‖S x x‖ + 1 := by
    rw [Matrix.sub_apply, one_apply_eq]
    exact (norm_sub_le _ _).trans (by rw [norm_one])
  have h3 : 0 ≤ ∑ y ∈ Finset.univ.erase x, ‖S x y‖ ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have h4 : ‖S x x‖ ≤ 1 := by nlinarith [norm_nonneg (S x x)]
  have h5 : ‖(S - 1) x x‖ ^ 2 ≤ (‖S x x‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [h1]
  nlinarith

/-- The rows of the compression have squared norm at most one at every nonnegative height. -/
private theorem compress_scat_rows {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : Site N) :
    ∑ y, ‖scatMatrix H a E ξ x y‖ ^ 2 ≤ 1 := by
  by_cases hu : IsUnit (scatArg H a E ξ).det
  · have hcol : ∀ A : Matrix (Site N) (Site N) ℂ,
        (star A * A) x x = ((∑ y, ‖A y x‖ ^ 2 : ℝ) : ℂ) := fun A => by
      rw [Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
    have h := congrFun (congrFun (scatMatrix_star_mul hH ha E ξ hu) x) x
    rw [hcol, Matrix.sub_apply, one_apply_eq, Matrix.smul_apply, hcol, smul_eq_mul] at h
    have h' : ∑ y, ‖scatMatrix H a E ξ y x‖ ^ 2 =
        1 - 4 * ξ * ∑ y, ‖(scatResolvent H a E ξ * scatChan a) y x‖ ^ 2 := by
      exact_mod_cast h
    have hsym : ∀ y, scatMatrix H a E ξ x y = scatMatrix H a E ξ y x := fun y =>
      congrFun (congrFun (scatMatrix_transpose hH a E ξ) y) x
    simp only [hsym]
    rw [h']
    exact sub_le_self _ (mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => sq_nonneg _))
  · have h0 : scatResolvent H a E ξ = 0 := by
      rw [scatResolvent_eq, nonsing_inv_apply_not_isUnit _ hu]
    have h1 : scatMatrix H a E ξ = 1 := by
      rw [scatMatrix, h0, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero]
    rw [h1, Finset.sum_eq_single x (fun y _ hy => by simp [one_apply_ne hy.symm]) (by simp)]
    simp

/-! ### The incoming energy and its two bounds -/

/-- `X = Tr Im F` at the height zero, §53.3. -/
def traceIm (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ) : ℝ :=
  ∑ x, (scatResolvent H a E 0 x x).im

/-- `X = ‖F√D‖²_HS`, §53.3. -/
theorem traceIm_eq {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (hu : IsUnit (scatArg H a E 0).det) :
    traceIm H a E = ∑ x, ∑ y, a y * ‖scatResolvent H a E 0 x y‖ ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  set g : Site N → ℂ := fun y => scatResolvent H a E 0 y x with hgd
  have hg : scatArg H a E 0 *ᵥ g = Pi.single x 1 := by
    have h1 : g = scatResolvent H a E 0 *ᵥ Pi.single x 1 := by
      rw [mulVec_single_one]
      rfl
    rw [h1, mulVec_mulVec, scatResolvent_eq, mul_nonsing_inv _ hu, one_mulVec]
  have h := compress_quad hH
    (fun x => -(E : ℂ) - Complex.I * (a x : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) g
  rw [← compress_arg_eq, hg, dotProduct_single_one] at h
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_im, compress_arg_im, add_zero, neg_mul,
    Finset.sum_neg_distrib, neg_inj] at h
  rw [show (scatResolvent H a E 0 x x).im = (g x).im from rfl, h]
  exact Finset.sum_congr rfl fun y _ => by rw [hgd, compress_res_symm hH a E 0 x y]

/-- The deterministic count of §53.3: a row of `S − I` has squared norm at most
four at a marked point and vanishes at the other points, at every height. -/
theorem scat_row_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : Site N) :
    ∑ y, ‖(scatMatrix H a E ξ - 1) x y‖ ^ 2 ≤ if a x = 0 then 0 else 4 := by
  split_ifs with h
  · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
    rw [compress_scat_sub, h]
    simp
  · exact compress_four (compress_scat_rows hH ha E hξ x)

/-- The same count for the compression at the absorbing point. -/
theorem ctScat_row_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (x : Site N) :
    ∑ y, ‖(ctScat H a E δ η - 1) x y‖ ^ 2 ≤ if a x = 0 then 0 else 4 := by
  split_ifs with h
  · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
    rw [compress_ct_sub, h]
    simp
  · refine compress_four ?_
    have hsym : ∀ y, ctScat H a E δ η x y = ctScat H a E δ η y x := fun y => by
      have h1 : (ctScat H a E δ η - 1) x y = (ctScat H a E δ η - 1) y x := by
        rw [compress_ct_sub, compress_ct_sub,
          root_inv_symm H hH a E δ η (-Complex.I) _ x y]
        ring
      have h2 : (1 : Matrix (Site N) (Site N) ℂ) x y = (1 : Matrix (Site N) (Site N) ℂ) y x := by
        rw [← Matrix.transpose_apply (1 : Matrix (Site N) (Site N) ℂ) x y, transpose_one]
      rwa [Matrix.sub_apply, Matrix.sub_apply, h2, sub_left_inj] at h1
    have h := ctScat_contract H hH a ha E δ η hδ hη (Pi.single x 1)
    have h1 : ∑ y, ‖(Pi.single x (1 : ℂ) : Site N → ℂ) y‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp
    rw [h1, one_pow, one_mul, mulVec_single_one] at h
    simp only [hsym]
    exact h

/-- The entries of the resolvent and of the compression are measurable functions of the potential
and of the strengths, and so is the set where the resolvent exists. -/
theorem scat_meas (E ξ : ℝ) :
    (∀ x y : Site N, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
        scatResolvent (torusHam N w.1) w.2 E ξ x y) ∧
      (∀ x y : Site N, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
        scatMatrix (torusHam N w.1) w.2 E ξ x y) ∧
      MeasurableSet {w : (Site N → ℝ) × (Site N → ℝ) |
        IsUnit (scatArg (torusHam N w.1) w.2 E ξ).det} := by
  have hA : Continuous fun w : (Site N → ℝ) × (Site N → ℝ) =>
      scatArg (torusHam N w.1) w.2 E ξ := by
    refine continuous_matrix fun i j => ?_
    by_cases h : i = j
    · subst h
      simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, diagonal_apply_eq]
      fun_prop
    · simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, diagonal_apply_ne _ h]
      fun_prop
  have hdet : Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      (scatArg (torusHam N w.1) w.2 E ξ).det := hA.matrix_det.measurable
  have hres : ∀ x y : Site N, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
      scatResolvent (torusHam N w.1) w.2 E ξ x y := fun x y => by
    have h : (fun w : (Site N → ℝ) × (Site N → ℝ) =>
          scatResolvent (torusHam N w.1) w.2 E ξ x y) =
        fun w => (scatArg (torusHam N w.1) w.2 E ξ).det⁻¹ *
          (scatArg (torusHam N w.1) w.2 E ξ).adjugate x y := by
      funext w
      rw [scatResolvent_eq, inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    rw [h]
    exact hdet.inv.mul (hA.matrix_adjugate.matrix_elem x y).measurable
  refine ⟨hres, fun x y => ?_, ?_⟩
  · have h : (fun w : (Site N → ℝ) × (Site N → ℝ) => scatMatrix (torusHam N w.1) w.2 E ξ x y) =
        fun w => (1 : Matrix (Site N) (Site N) ℂ) x y +
          2 * Complex.I * ((Real.sqrt (w.2 x) : ℂ) * scatResolvent (torusHam N w.1) w.2 E ξ x y *
            (Real.sqrt (w.2 y) : ℂ)) := by
      funext w
      rw [← compress_scat_sub, Matrix.sub_apply, add_sub_cancel]
    rw [h]
    have hs : ∀ z : Site N, Measurable fun w : (Site N → ℝ) × (Site N → ℝ) =>
        (Real.sqrt (w.2 z) : ℂ) := fun z =>
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((continuous_apply z).comp continuous_snd))).measurable
    exact measurable_const.add (measurable_const.mul (((hs x).mul (hres x y)).mul (hs y)))
  · have h : {w : (Site N → ℝ) × (Site N → ℝ) | IsUnit (scatArg (torusHam N w.1) w.2 E ξ).det} =
        {w | (scatArg (torusHam N w.1) w.2 E ξ).det = 0}ᶜ := by
      ext w
      simp [isUnit_iff_ne_zero]
    rw [h]
    exact (hdet (measurableSet_singleton 0)).compl

/-- The entries of the compression are at most one in absolute value, at every height. -/
theorem scat_entry_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x y : Site N) :
    ‖scatMatrix H a E ξ x y‖ ≤ 1 := by
  have h : ‖scatMatrix H a E ξ x y‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun y => ‖scatMatrix H a E ξ x y‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ y)).trans (compress_scat_rows hH ha E hξ x)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- `‖S_a − S_0‖²_HS ≤ 4aX`, §53.3. -/
theorem scat_height_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (hu : IsUnit (scatArg H a E 0).det) :
    ∑ x, ∑ y, ‖(scatMatrix H a E ξ - scatMatrix H a E 0) x y‖ ^ 2 ≤ 4 * ξ * traceIm H a E := by
  rcases hξ.eq_or_lt with rfl | hξ'
  · simp
  have huξ := scatArg_isUnit hH ha E hξ'
  have hX := traceIm_eq hH ha E hu
  have hX0 : 0 ≤ traceIm H a E := by
    rw [hX]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (ha y) (sq_nonneg _)
  set F := scatResolvent H a E 0 with hF
  set G := scatResolvent H a E ξ with hG
  have hdiff : G - F = (Complex.I * ξ) • (G * F) := by
    have hA : scatArg H a E 0 - scatArg H a E ξ = (Complex.I * ξ) • 1 := by
      simp [scatArg]
    have h1 : G * (scatArg H a E 0 - scatArg H a E ξ) * F = G - F := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hF, hG, scatResolvent_eq,
        scatResolvent_eq, mul_nonsing_inv _ hu, Matrix.mul_one, nonsing_inv_mul _ huξ,
        Matrix.one_mul]
    rw [← h1, hA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hcol : ∀ y, ∑ x, ‖(scatMatrix H a E ξ - scatMatrix H a E 0) x y‖ ^ 2 ≤
      ξ * ∑ x, a y * ‖F x y‖ ^ 2 := by
    intro y
    set w : Site N → ℂ := fun x => F x y * (Real.sqrt (a y) : ℂ) with hw
    set g : Site N → ℂ := G *ᵥ w with hg
    have hAg : scatArg H a E ξ *ᵥ g = w := by
      rw [hg, mulVec_mulVec, hG, scatResolvent_eq, mul_nonsing_inv _ huξ, one_mulVec]
    have hentry : ∀ x, ‖(scatMatrix H a E ξ - scatMatrix H a E 0) x y‖ ^ 2 =
        4 * ξ ^ 2 * (a x * ‖g x‖ ^ 2) := by
      intro x
      have h1 : (scatMatrix H a E ξ - scatMatrix H a E 0) x y =
          2 * Complex.I * ((Real.sqrt (a x) : ℂ) * (Complex.I * ξ * g x)) := by
        have h2 : G x y - F x y = Complex.I * ξ * (G * F) x y := by
          rw [← Matrix.sub_apply, hdiff, Matrix.smul_apply, smul_eq_mul]
        have h3 : g x = (G * F) x y * (Real.sqrt (a y) : ℂ) := by
          simp only [hg, hw, mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        rw [← sub_sub_sub_cancel_right _ _ (1 : Matrix (Site N) (Site N) ℂ), Matrix.sub_apply,
          compress_scat_sub, compress_scat_sub, ← hF, ← hG, h3]
        linear_combination (2 * Complex.I * (Real.sqrt (a x) : ℂ) * (Real.sqrt (a y) : ℂ)) * h2
      have h4 : ‖Complex.I * (ξ : ℂ) * g x‖ = ξ * ‖g x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hξ]
      rw [h1, compress_norm_sq (ha x), h4]
      ring
    have hen := compress_energy hH g w (b := fun x => a x + ξ) (compress_arg_im a E ξ)
      (by rw [← compress_arg_eq]; exact hAg)
    have hyoung : ∑ x, ‖w x‖ * ‖g x‖ ≤
        (∑ x, ξ * ‖g x‖ ^ 2) + (∑ x, ‖w x‖ ^ 2) / (4 * ξ) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖w x‖ - 2 * ξ * ‖g x‖)]
    have hsplit : ∑ x, (a x + ξ) * ‖g x‖ ^ 2 =
        (∑ x, a x * ‖g x‖ ^ 2) + ∑ x, ξ * ‖g x‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => add_mul _ _ _
    have hag : ∑ x, a x * ‖g x‖ ^ 2 ≤ (∑ x, ‖w x‖ ^ 2) / (4 * ξ) := by linarith
    have hwn : ∑ x, ‖w x‖ ^ 2 = ∑ x, a y * ‖F x y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hw, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (ha y),
        mul_comm]
    rw [Finset.sum_congr rfl fun x _ => hentry x, ← Finset.mul_sum, ← hwn]
    refine (mul_le_mul_of_nonneg_left hag (by positivity)).trans_eq ?_
    field_simp
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun y _ => hcol y).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, ← hX]
  exact mul_le_mul_of_nonneg_right (by linarith) hX0

/-- `‖S_f − S_0‖²_HS ≤ 4(β min y)^{−1}‖β[ν] + iε‖²X`, §53.3: the removal of the
final variance `η` and of the regularizer `δ`. -/
theorem scat_final_le {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {δ η B y₀ : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hy : 0 < y₀)
    (hy' : ∀ x, y₀ ≤ (ctRoot H a E δ η (-Complex.I) x).im)
    (hB : ∀ x, ‖ctRoot H a E δ η (-Complex.I) x‖ ≤ B) (hu : IsUnit (scatArg H a E 0).det) :
    ∑ x, ∑ y, ‖(ctScat H a E δ η - scatMatrix H a E 0) x y‖ ^ 2 ≤
      4 * (η * y₀)⁻¹ * (η * B + δ) ^ 2 * traceIm H a E := by
  have hr := rootAnalytic_isCtRoot H hH a ha E δ η hδ hη.le (-Complex.I) (by simp)
  set ν := ctRoot H a E δ η (-Complex.I) with hν
  have hX := traceIm_eq hH ha E hu
  set F := scatResolvent H a E 0 with hF
  set G := (ctPencil H a E δ η (-Complex.I) ν)⁻¹ with hG
  set c : Site N → ℂ := fun x => (η : ℂ) * ν x + Complex.I * δ with hc
  set d : Site N → ℂ := fun x =>
    -(E : ℂ) - Complex.I * (a x : ℂ) - Complex.I * δ - (η : ℂ) * ν x with hd
  have hP : ctPencil H a E δ η (-Complex.I) ν = H.map (fun t => (t : ℂ)) + diagonal d := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [ctPencil, hd, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        one_apply_eq, diagonal_apply_eq, Matrix.map_apply, smul_eq_mul]
      ring
    · simp [ctPencil, h]
  have hA : scatArg H a E 0 - ctPencil H a E δ η (-Complex.I) ν = diagonal c := by
    have h : diagonal (fun x => -(E : ℂ) - Complex.I * (a x : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) -
        diagonal d = diagonal c := by
      rw [diagonal_sub]
      refine congrArg diagonal (funext fun x => ?_)
      simp only [hd, hc, Complex.ofReal_zero]
      ring
    rw [compress_arg_eq, hP, add_sub_add_left_eq_sub, h]
  have hdiff : G - F = G * diagonal c * F := by
    rw [← hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hF, hG, scatResolvent_eq,
      mul_nonsing_inv _ hu, Matrix.mul_one, nonsing_inv_mul _ hr.1, Matrix.one_mul]
  have hηy : 0 < η * y₀ := mul_pos hη hy
  have hcol : ∀ y, ∑ x, ‖(ctScat H a E δ η - scatMatrix H a E 0) x y‖ ^ 2 ≤
      4 * (((η * y₀)⁻¹) ^ 2 * (η * y₀) * (η * B + δ) ^ 2) * ∑ x, a y * ‖F x y‖ ^ 2 := by
    intro y
    set w : Site N → ℂ := fun x => c x * (F x y * (Real.sqrt (a y) : ℂ)) with hw
    set g : Site N → ℂ := G *ᵥ w with hg
    have hPg : ctPencil H a E δ η (-Complex.I) ν *ᵥ g = w := by
      rw [hg, mulVec_mulVec, hG, mul_nonsing_inv _ hr.1, one_mulVec]
    have hentry : ∀ x, ‖(ctScat H a E δ η - scatMatrix H a E 0) x y‖ ^ 2 =
        4 * (a x * ‖g x‖ ^ 2) := by
      intro x
      have h1 : (ctScat H a E δ η - scatMatrix H a E 0) x y =
          2 * Complex.I * ((Real.sqrt (a x) : ℂ) * g x) := by
        have h2 : G x y - F x y = (G * diagonal c * F) x y := by
          rw [← Matrix.sub_apply, hdiff]
        have h3 : g x = (G * diagonal c * F) x y * (Real.sqrt (a y) : ℂ) := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hw, mul_diagonal]
          ring
        rw [← sub_sub_sub_cancel_right _ _ (1 : Matrix (Site N) (Site N) ℂ), Matrix.sub_apply,
          compress_ct_sub, compress_scat_sub, ← hF, ← hν, ← hG, h3]
        linear_combination (2 * Complex.I * (Real.sqrt (a x) : ℂ) * (Real.sqrt (a y) : ℂ)) * h2
      rw [h1, compress_norm_sq (ha x)]
    have him : ∀ x, (d x).im = -(a x + δ + η * (ν x).im) := by
      intro x
      simp [hd]
      ring
    have hen := compress_energy hH g w him (by rw [← hP]; exact hPg)
    have hyoung : ∑ x, ‖w x‖ * ‖g x‖ ≤
        (∑ x, (a x + δ + η * (ν x).im) * ‖g x‖ ^ 2) / 2 +
          (∑ x, ‖w x‖ ^ 2) / (2 * (η * y₀)) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hb : η * y₀ ≤ a x + δ + η * (ν x).im := by
        have := mul_le_mul_of_nonneg_left (hy' x) hη.le
        linarith [ha x]
      have h1 : ‖w x‖ * ‖g x‖ ≤
          η * y₀ * ‖g x‖ ^ 2 / 2 + ‖w x‖ ^ 2 / (2 * (η * y₀)) := by
        rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖w x‖ - η * y₀ * ‖g x‖)]
      have h2 := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖g x‖)
      linarith
    have hag : ∑ x, a x * ‖g x‖ ^ 2 ≤ (∑ x, ‖w x‖ ^ 2) / (η * y₀) := by
      have h1 : ∑ x, a x * ‖g x‖ ^ 2 ≤ ∑ x, (a x + δ + η * (ν x).im) * ‖g x‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg hη.le (hr.2.1 x)]) (sq_nonneg _)
      have h2 : (∑ x, ‖w x‖ ^ 2) / (η * y₀) = 2 * ((∑ x, ‖w x‖ ^ 2) / (2 * (η * y₀))) := by
        field_simp
      linarith
    have hwn : ∑ x, ‖w x‖ ^ 2 ≤ (η * B + δ) ^ 2 * ∑ x, a y * ‖F x y‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hcx : ‖c x‖ ≤ η * B + δ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hη.le,
          Complex.norm_of_nonneg hδ.le]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hB x) hη.le) δ
      have h1 : ‖w x‖ ^ 2 = ‖c x‖ ^ 2 * (a y * ‖F x y‖ ^ 2) := by
        rw [hw]
        simp only [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (ha y)]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcx 2)
        (mul_nonneg (ha y) (sq_nonneg _))
    rw [Finset.sum_congr rfl fun x _ => hentry x, ← Finset.mul_sum, mul_assoc 4]
    refine mul_le_mul_of_nonneg_left (hag.trans ?_) (by norm_num)
    refine (div_le_div_of_nonneg_right hwn hηy.le).trans_eq ?_
    field_simp
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun y _ => hcol y).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm, ← hX]
  field_simp

end AndersonEdge.Incoming
