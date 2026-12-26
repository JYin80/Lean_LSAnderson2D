module

public import AndersonEdge.Mesh.Compare
public import AndersonEdge.Mesh.Tiles

/-!
# Forms of the comparison for its uses

The polynomially small errors after (8.2) [disp:proxy:2], the fractional moments and the spectral
parameter of §8.6 [ss:proxy:6], the reference law, and kernels on the unit square.
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-! ### Powers of the scaled side -/

/-- A constant is at most the same power of `R`, since `R ≥ 2`, §8.6 [ss:proxy:6]. -/
private theorem derived_absorb {R C : ℝ} (hR : 2 ≤ R) (hC : 0 < C) : C ≤ R ^ C := by
  refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hR hC.le)
  rcases le_total 1 C with h | h
  · have h1 := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ 1 by norm_num) h
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h1
    linarith
  · exact h.trans (Real.one_le_rpow (by norm_num) hC.le)

/-- The bound on the spectral parameter in terms of `R`, §8.6 [ss:proxy:6]. -/
private theorem derived_u {A R u : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R)
    (hu : |u| ≤ A * (1 + Real.log R) ^ 2) : 1 + |u| ≤ 2 * A * R ^ 2 := by
  have hR0 : 0 < R := by linarith
  have h1 : 1 + Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR0]
  have h2 : 0 ≤ 1 + Real.log R := by linarith [Real.log_nonneg (show 1 ≤ R by linarith)]
  have h3 : |u| ≤ A * R ^ 2 :=
    hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 2) (by linarith))
  have h4 : 1 ≤ A * R ^ 2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith))
  linarith

/-- A mesh with `h ≤ R⁻ᵃ` has side at least `R^{1+a} / A`, (8.1) [disp:proxy:1]. -/
private theorem derived_side {A R h a : ℝ} {N : ℕ} (hA : 0 < A) (hM : IsMesh A R h N)
    (hh : h ≤ R ^ (-a)) : R ^ (1 + a) / A ≤ (N : ℝ) := by
  have hR0 : 0 < R := by linarith [hM.two_le]
  have h1 : R ≤ A * (N * R ^ (-a)) :=
    hM.le_side.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)) hA.le)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hR0.le a)
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero, mul_one] at h2
  rw [div_le_iff₀ hA, Real.rpow_add hR0, Real.rpow_one, mul_comm (N : ℝ)]
  exact h2

/-- Beyond the side `R^{1+a} / A` the error of (8.2) [disp:proxy:2] is at most `R⁻ᴶ`. -/
private theorem derived_rate {A C J R n : ℝ} (hA : 1 ≤ A) (hR : 2 ≤ R) (hC : 0 < C)
    (hn : R ^ (1 + 256 * (J + 2 * C + A)) / A ≤ n) :
    C * R ^ C * n ^ (-(1 / 256) : ℝ) ≤ R ^ (-J) := by
  have hR0 : 0 < R := by linarith
  have hA0 : 0 < A := by linarith
  set a : ℝ := 256 * (J + 2 * C + A) with ha
  have hb0 : 0 < R ^ (1 + a) / A := div_pos (Real.rpow_pos_of_pos hR0 _) hA0
  have h1 : n ^ (-(1 / 256) : ℝ) ≤ (R ^ (1 + a) / A) ^ (-(1 / 256) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hb0 hn (by norm_num)
  have h2 : (R ^ (1 + a) / A) ^ (-(1 / 256) : ℝ) =
      R ^ ((1 + a) * -(1 / 256)) * A ^ (1 / 256 : ℝ) := by
    rw [Real.div_rpow (Real.rpow_nonneg hR0.le _) hA0.le, ← Real.rpow_mul hR0.le,
      Real.rpow_neg hA0.le, div_inv_eq_mul]
  have h3 : A ^ (1 / 256 : ℝ) ≤ R ^ A :=
    (Real.rpow_le_self_of_one_le hA (by norm_num)).trans (derived_absorb hR hA0)
  have h4 : n ^ (-(1 / 256) : ℝ) ≤ R ^ ((1 + a) * -(1 / 256)) * R ^ A :=
    h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hR0.le _))
  have hn0 : 0 ≤ n ^ (-(1 / 256) : ℝ) := Real.rpow_nonneg (hb0.le.trans hn) _
  calc C * R ^ C * n ^ (-(1 / 256) : ℝ)
      ≤ R ^ C * R ^ C * (R ^ ((1 + a) * -(1 / 256)) * R ^ A) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (derived_absorb hR hC) (by positivity)) h4 hn0
          (by positivity)
    _ = R ^ (C + C + ((1 + a) * -(1 / 256) + A)) := by simp only [Real.rpow_add hR0]
    _ ≤ R ^ (-J) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [ha]; linarith)

/-! ### Measurability and the Hilbert–Schmidt norm -/

/-- The entries of the inverse are measurable in the sample, (8.11) [disp:proxy:11]. -/
private theorem derived_inv_meas {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N] (S : ι → Set (ℝ × ℝ))
    (c : ι → Site N) (h u : ℝ) (x y : Site N) :
    Measurable fun g : ι → ℝ => (meshK h u (meshField S c g))⁻¹ x y := by
  have hV : ∀ x, Measurable fun g : ι → ℝ => meshField S c g x := by
    intro x
    unfold meshField
    fun_prop
  refine matrix_inv_measurable (fun x y => ?_) x y
  simp only [meshK, torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ hxy]
    fun_prop

/-- The Hilbert–Schmidt norm of a measurable matrix is measurable, §8.6 [ss:proxy:6]. -/
private theorem derived_hs_meas {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {G : Ω → Matrix m n ℂ} (hG : ∀ x y, Measurable fun ω => G ω x y) :
    Measurable fun ω => hsOn (G ω) Finset.univ Finset.univ :=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun b _ => (hG a b).norm.pow_const 2)

/-- The Hilbert–Schmidt norm of `𝓡_N - 𝓡_{N'}` is measurable in the sample, §8.6 [ss:proxy:6]. -/
private theorem derived_diff_meas {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N']
    (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N') (h h' u : ℝ) :
    Measurable fun g : ι → ℝ =>
      hsOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ := by
  refine derived_hs_meas fun i j => ?_
  have key : ∀ {L : ℕ} [NeZero L] (t : ℝ) (d : ι → Site L),
      Measurable fun g : ι → ℝ => meshLift S d (meshK t u (meshField S d g))⁻¹ i j := by
    intro L _ t d
    simp only [meshLift, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun y _ => (Finset.measurable_sum _ fun x _ =>
      (derived_inv_meas S d t u x y).const_mul _).mul_const _
  simp only [meshDiff, Matrix.sub_apply]
  exact (key h c).sub (key h' c')

/-- The triangle inequality for a difference in the Hilbert–Schmidt norm, §8.6 [ss:proxy:6]. -/
private theorem derived_hs_sub {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsOn (A - B) Finset.univ Finset.univ ≤
      hsOn A Finset.univ Finset.univ + hsOn B Finset.univ Finset.univ := by
  have e (G : Matrix m n ℂ) : hsOn G Finset.univ Finset.univ =
      ‖(WithLp.toLp 2 fun p : m × n => G p.1 p.2 : EuclideanSpace ℂ (m × n))‖ := by
    rw [EuclideanSpace.norm_eq, hsOn, Fintype.sum_prod_type]
  simp only [e]
  exact norm_sub_le (WithLp.toLp 2 fun p : m × n => A p.1 p.2 : EuclideanSpace ℂ (m × n))
    (WithLp.toLp 2 fun p : m × n => B p.1 p.2)

/-! ### The imaginary part of the spectral parameter -/

section Shift

open scoped Matrix.Norms.L2Operator

/-- A matrix with `B* B = 1` has norm at most one, §8.1 [ss:proxy:1]. -/
private theorem derived_iso_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (hB : B.conjTranspose * B = 1) : ‖B‖ ≤ 1 := by
  classical
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self B
  rw [hB] at h2
  nlinarith [norm_nonneg B]

/-- Renaming the indices does not increase the operator norm, §8.1 [ss:proxy:1]. -/
private theorem derived_submatrix_le {m n a b : Type*} [Fintype m] [Fintype n] [Fintype a]
    [Fintype b] [DecidableEq n] [DecidableEq b]
    (H : Matrix m n ℂ) (s : a ≃ m) (t : b ≃ n) : ‖H.submatrix s t‖ ≤ ‖H‖ := by
  classical
  have h : H.submatrix s t =
      (1 : Matrix m m ℂ).submatrix s (Equiv.refl m) * H *
        (1 : Matrix n n ℂ).submatrix (Equiv.refl n) t := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hl : ‖(1 : Matrix m m ℂ).submatrix s (Equiv.refl m)‖ ≤ 1 := by
    have hb : ‖((1 : Matrix m m ℂ).submatrix s (Equiv.refl m)).conjTranspose‖ ≤ 1 := by
      refine derived_iso_le _ ?_
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv, Matrix.one_mul]
      exact Matrix.submatrix_one_equiv s
    rwa [Matrix.l2_opNorm_conjTranspose] at hb
  have hr : ‖(1 : Matrix n n ℂ).submatrix (Equiv.refl n) t‖ ≤ 1 := by
    refine derived_iso_le _ ?_
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
      Matrix.one_mul]
    exact Matrix.submatrix_one_equiv t
  rw [h]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul (Matrix.l2_opNorm_mul _ _) hr (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans_eq (one_mul _)

variable {m n n' : Type*} [Fintype m] [Fintype n] [Fintype n'] [DecidableEq m] [DecidableEq n]
  [DecidableEq n']

omit [DecidableEq m] in
/-- The norm on all indices is the operator norm, (8.2) [disp:proxy:2]. -/
private theorem derived_opOn_univ (G : Matrix m n ℂ) : opOn G Finset.univ Finset.univ = ‖G‖ := by
  classical
  let s : (Finset.univ : Finset m) ≃ m := Equiv.subtypeUnivEquiv Finset.mem_univ
  let t : (Finset.univ : Finset n) ≃ n := Equiv.subtypeUnivEquiv Finset.mem_univ
  have h : opOn G Finset.univ Finset.univ = ‖G.submatrix s t‖ := rfl
  rw [h]
  refine le_antisymm (derived_submatrix_le G s t) ?_
  have h1 := derived_submatrix_le (G.submatrix s t) s.symm t.symm
  rwa [Matrix.submatrix_submatrix, s.self_comp_symm, t.self_comp_symm,
    Matrix.submatrix_id_id] at h1

open scoped ComplexOrder in
/-- `K - iζ` is invertible for a self-adjoint invertible `K` and every real `ζ`, used with (8.2)
[disp:proxy:2]. -/
private theorem derived_shift_unit {K : Matrix n n ℂ} (hK : K.IsHermitian) (hu : IsUnit K.det)
    (ζ : ℝ) : IsUnit (K - (ζ * Complex.I) • (1 : Matrix n n ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  have h1 := hK.im_star_dotProduct_mulVec_self v
  rw [h0, dotProduct_smul, smul_eq_mul] at h1
  have h2 := Complex.pos_iff.1 (Matrix.dotProduct_star_self_pos_iff.2 hv)
  have h3 : ζ * (star v ⬝ᵥ v).re = 0 := by
    simpa [Complex.mul_im, Complex.mul_re, ← h2.2] using h1
  have hζ : ζ = 0 := (mul_eq_zero.1 h3).resolve_right h2.1.ne'
  rw [hζ, Complex.ofReal_zero, zero_mul, zero_smul] at h0
  exact hu.ne_zero (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, h0⟩)

omit [DecidableEq n'] [Fintype n'] [DecidableEq m] in
/-- The two resolvent identities for `J (K - z)⁻¹ J*` with `J* J = 1`, used with (8.2)
[disp:proxy:2]. -/
private theorem derived_resolvent {J : Matrix m n ℂ} (hJ : J.conjTranspose * J = 1)
    {K : Matrix n n ℂ} (z : ℂ) (hK : IsUnit K.det)
    (hz : IsUnit (K - z • (1 : Matrix n n ℂ)).det) :
    J * (K - z • 1)⁻¹ * J.conjTranspose = J * K⁻¹ * J.conjTranspose +
        z • (J * K⁻¹ * J.conjTranspose * (J * (K - z • 1)⁻¹ * J.conjTranspose)) ∧
      J * (K - z • 1)⁻¹ * J.conjTranspose = J * K⁻¹ * J.conjTranspose +
        z • (J * (K - z • 1)⁻¹ * J.conjTranspose * (J * K⁻¹ * J.conjTranspose)) := by
  have hsand (A B : Matrix n n ℂ) :
      J * A * J.conjTranspose * (J * B * J.conjTranspose) = J * (A * B) * J.conjTranspose := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J.conjTranspose J, hJ, Matrix.one_mul]
  have r1 := Matrix.mul_nonsing_inv _ hz
  have r2 := Matrix.nonsing_inv_mul _ hz
  generalize (K - z • (1 : Matrix n n ℂ))⁻¹ = R at r1 r2 ⊢
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add] at r1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_iff_eq_add] at r2
  have e1 : R = K⁻¹ + z • (K⁻¹ * R) :=
    calc R = K⁻¹ * (K * R) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hK, Matrix.one_mul]
      _ = _ := by rw [r1, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have e2 : R = K⁻¹ + z • (R * K⁻¹) :=
    calc R = R * K * K⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.mul_one]
      _ = _ := by rw [r2, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  constructor
  · rw [hsand]
    conv_lhs => rw [e1]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · rw [hsand]
    conv_lhs => rw [e2]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n'] in
/-- For a self-adjoint `X` a right inverse of `1 - iζX` has norm at most one, used with (8.2)
[disp:proxy:2]. -/
private theorem derived_norm_le_one {X R : Matrix m m ℂ} (hX : X.IsHermitian) (ζ : ℝ)
    (h : (1 - (ζ * Complex.I) • X) * R = 1) : ‖R‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  have h1 := congrArg (fun M => Matrix.toEuclideanCLM (𝕜 := ℂ) M w) h
  simp only [map_mul, map_sub, map_one, map_smul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
    smul_apply] at h1
  set v := Matrix.toEuclideanCLM (𝕜 := ℂ) R w
  have hs : (Matrix.toEuclideanLin X).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hX
  have him : (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) X v)).im = 0 :=
    hs.im_inner_self_apply v
  have hre : RCLike.re (inner ℂ v ((ζ * Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) X v)) =
      0 := by
    rw [inner_smul_right]
    simp [him]
  have h2 := norm_sub_sq (𝕜 := ℂ) v ((ζ * Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) X v)
  rw [h1, hre] at h2
  refine (sq_le_sq₀ (norm_nonneg v) (norm_nonneg w)).1 ?_
  linarith [sq_nonneg ‖(ζ * Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) X v‖]

/-- The difference of the resolvents at `iζ` has norm at most that of the inverses, used with (8.2)
[disp:proxy:2]. -/
private theorem derived_imag {J : Matrix m n ℂ} {J' : Matrix m n' ℂ}
    (hJ : J.conjTranspose * J = 1) (hJ' : J'.conjTranspose * J' = 1) {K : Matrix n n ℂ}
    {K' : Matrix n' n' ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian) (hu : IsUnit K.det)
    (hu' : IsUnit K'.det) (ζ : ℝ)
    (hz : IsUnit (K - (ζ * Complex.I) • (1 : Matrix n n ℂ)).det)
    (hz' : IsUnit (K' - (ζ * Complex.I) • (1 : Matrix n' n' ℂ)).det) :
    opOn (J * (K - (ζ * Complex.I) • 1)⁻¹ * J.conjTranspose -
          J' * (K' - (ζ * Complex.I) • 1)⁻¹ * J'.conjTranspose) Finset.univ Finset.univ ≤
      opOn (J * K⁻¹ * J.conjTranspose - J' * K'⁻¹ * J'.conjTranspose)
        Finset.univ Finset.univ := by
  rw [derived_opOn_univ, derived_opOn_univ]
  obtain ⟨e1, -⟩ := derived_resolvent hJ (ζ * Complex.I) hu hz
  obtain ⟨e1', e2'⟩ := derived_resolvent hJ' (ζ * Complex.I) hu' hz'
  have hX : (J * K⁻¹ * J.conjTranspose).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose J hK.inv
  have hX' : (J' * K'⁻¹ * J'.conjTranspose).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose J' hK'.inv
  set Y := J * (K - (ζ * Complex.I) • (1 : Matrix n n ℂ))⁻¹ * J.conjTranspose
  set Y' := J' * (K' - (ζ * Complex.I) • (1 : Matrix n' n' ℂ))⁻¹ * J'.conjTranspose
  set X := J * K⁻¹ * J.conjTranspose
  set X' := J' * K'⁻¹ * J'.conjTranspose
  have a1 : (1 - (ζ * Complex.I) • X) * Y = X := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add]
    exact e1
  have a1' : (1 - (ζ * Complex.I) • X') * Y' = X' := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add]
    exact e1'
  have a2' : Y' * (1 - (ζ * Complex.I) • X') = X' := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add]
    exact e2'
  have b : (1 - (ζ * Complex.I) • X) * (1 + (ζ * Complex.I) • Y) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, a1, sub_add_cancel]
  have b' : (1 - (ζ * Complex.I) • X') * (1 + (ζ * Complex.I) • Y') = 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, a1', sub_add_cancel]
  have c : (1 + (ζ * Complex.I) • Y) * (1 - (ζ * Complex.I) • X) = 1 := mul_eq_one_comm.1 b
  have k1 : (1 + (ζ * Complex.I) • Y) * X = Y :=
    calc (1 + (ζ * Complex.I) • Y) * X
        = (1 + (ζ * Complex.I) • Y) * ((1 - (ζ * Complex.I) • X) * Y) := by rw [a1]
      _ = Y := by rw [← Matrix.mul_assoc, c, Matrix.one_mul]
  have k2 : X' * (1 + (ζ * Complex.I) • Y') = Y' :=
    calc X' * (1 + (ζ * Complex.I) • Y')
        = Y' * (1 - (ζ * Complex.I) • X') * (1 + (ζ * Complex.I) • Y') := by rw [a2']
      _ = Y' := by rw [Matrix.mul_assoc, b', Matrix.mul_one]
  have key : (1 + (ζ * Complex.I) • Y) * (X - X') * (1 + (ζ * Complex.I) • Y') = Y - Y' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, k1, Matrix.mul_assoc _ X', k2, Matrix.mul_add,
      Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have n1 : ‖1 + (ζ * Complex.I) • Y‖ ≤ 1 := derived_norm_le_one hX ζ b
  have n2 : ‖1 + (ζ * Complex.I) • Y'‖ ≤ 1 := derived_norm_le_one hX' ζ b'
  rw [← key]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul (Matrix.l2_opNorm_mul _ _) n2 (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_right n1 (norm_nonneg _)).trans_eq (one_mul _)

end Shift

/-! ### The meshes under a larger constant -/

/-- The conditions on one mesh hold with every larger constant, (8.1) [disp:proxy:1]. -/
private theorem derived_mesh {A A' R h : ℝ} {N : ℕ} (hA : A ≤ A') (hM : IsMesh A R h N) :
    IsMesh A' R h N :=
  ⟨hM.two_le, hM.pos, hM.le_one,
    hM.le_side.trans (mul_le_mul_of_nonneg_right hA (mul_nonneg (Nat.cast_nonneg N) hM.pos.le)),
    hM.side_le.trans (mul_le_mul_of_nonneg_right hA (by linarith [hM.two_le]))⟩

/-- The conditions on the two meshes hold with every larger constant, (8.1) [disp:proxy:1]. -/
private theorem derived_pair {A A' R h h' : ℝ} {N N' : ℕ} (hA : A ≤ A')
    (hM : IsMeshPair A R h h' N N') : IsMeshPair A' R h h' N N' :=
  ⟨derived_mesh hA hM.fst, derived_mesh hA hM.snd, hM.le,
    hM.side.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (by linarith [hM.fst.two_le])) hM.snd.pos.le)⟩

/-! ### The five forms -/

/-- `h' ≤ R^{-a}` makes both errors at most `R^{-J}`, after (8.2) [disp:proxy:2]. -/
theorem mesh_compare_power {A b J : ℝ} (hA : 1 ≤ A) (hb : 0 < b) (hJ : 0 < J) : ∃ a : ℝ, 0 < a ∧
    ∀ (R h h' u : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    h' ≤ R ^ (-a) → |u| ≤ A * (1 + Real.log R) ^ 2 →
    ∀ {ι θ : Type} [Fintype ι] [DecidableEq ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N') (tile : ι → θ) (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c →
    IsRefined N' S c' → IsTiling A R S tile → MeshTileLaw tile ν →
      ν {g | ¬MeshClose S c c' h h' u (R ^ (-J)) (R ^ (-J)) g} ≤ ENNReal.ofReal (R ^ (-b)) := by
  obtain ⟨C, hC, H⟩ := mesh_compare hA hb
  have hA0 : (0 : ℝ) < A := by linarith
  refine ⟨256 * (J + 2 * C + A), by linarith, ?_⟩
  intro R h h' u N N' _ _ hM hh' hu ι θ _ _ _ S c c' tile ν hS hc hc' hT hν
  have hR := hM.fst.two_le
  have hn1 : (1 : ℝ) ≤ ((min N N' : ℕ) : ℝ) := by
    exact_mod_cast le_min (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne N'))
  have hn : R ^ (1 + 256 * (J + 2 * C + A)) / A ≤ ((min N N' : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min (derived_side hA0 hM.fst (hM.le.trans hh')) (derived_side hA0 hM.snd hh')
  have hδ := derived_rate hA hR hC hn
  have hε : C * R ^ C * ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ) ≤ R ^ (-J) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      (mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _))).trans hδ
  refine le_trans (measure_mono ?_) (H R h h' u N N' hM hu S c c' tile ν hS hc hc' hT hν)
  intro g hg hclose
  exact hg ⟨hclose.fst, hclose.snd, hclose.op.trans hε, hclose.hs.trans hδ⟩

/-- The expected `p`-th power of the Hilbert–Schmidt difference, end of §8.6 [ss:proxy:6]. -/
theorem mesh_compare_moment {A p J : ℝ} (hA : 1 ≤ A) (hp : 0 < p) (hp' : p < 1) (hJ : 0 < J) :
    ∃ a : ℝ, 0 < a ∧
    ∀ (R h h' u : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    h' ≤ R ^ (-a) → |u| ≤ A * (1 + Real.log R) ^ 2 →
    ∀ {ι θ : Type} [Fintype ι] [DecidableEq ι] [Fintype θ] (S : ι → Set (ℝ × ℝ)) (c : ι → Site N)
      (c' : ι → Site N') (tile : ι → θ) (ν : Measure (ι → ℝ)), IsPieces S → IsRefined N S c →
    IsRefined N' S c' → IsTiling A R S tile → MeshTileLaw tile ν →
      ∫⁻ g, ENNReal.ofReal (hsOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ ^ p) ∂ν ≤
        ENNReal.ofReal (R ^ (-J)) := by
  set q : ℝ := (1 + p) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq]; linarith
  have hpq : p < q := by rw [hq]; linarith
  obtain ⟨C, hC, hinv⟩ := mesh_inverse_moment hA hq0 hq1
  set M : ℝ := max 1 (4 * A * C) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hθ : 0 < 1 - p / q := by rw [sub_pos, div_lt_one hq0]; exact hpq
  set b : ℝ := (J + 7 + M) / (1 - p / q) with hbdef
  have hb : 0 < b := div_pos (by linarith) hθ
  have hbθ : b * (1 - p / q) = J + 7 + M := div_mul_cancel₀ _ hθ.ne'
  have hJ₁ : 0 < (J + 1) / p := div_pos (by linarith) hp
  obtain ⟨a, ha, hpow⟩ := mesh_compare_power hA hb hJ₁
  refine ⟨a, ha, ?_⟩
  intro R h h' u N N' _ _ hM hh' hu ι θ _ _ _ S c c' tile ν hS hc hc' hT hν
  have hR := hM.fst.two_le
  have hR0 : 0 < R := by linarith
  have := (meshTileLaw_prob hν).1
  set F : (ι → ℝ) → ℝ := fun g => hsOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ
    with hF
  have hF0 : ∀ g, 0 ≤ F g := fun g => Real.sqrt_nonneg _
  have hFm : Measurable F := derived_diff_meas S c c' h h' u
  set E : Set (ι → ℝ) := {g | R ^ (-((J + 1) / p)) < F g} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hFm
  have hνE : ν E ≤ ENNReal.ofReal (R ^ (-b)) := by
    refine le_trans (measure_mono ?_) (hpow R h h' u N N' hM hh' hu S c c' tile ν hS hc hc' hT hν)
    intro g (hg : R ^ (-((J + 1) / p)) < F g) hclose
    exact not_lt.2 hclose.hs hg
  -- the `q`-th moment through the two inverses
  have hmom : ∫⁻ g, ENNReal.ofReal (F g ^ q) ∂ν ≤ ENNReal.ofReal (M * R ^ 6) := by
    set x : (ι → ℝ) → ℝ := fun g =>
      hsOn (meshK h u (meshField S c g))⁻¹ Finset.univ Finset.univ with hx
    set y : (ι → ℝ) → ℝ := fun g =>
      hsOn (meshK h' u (meshField S c' g))⁻¹ Finset.univ Finset.univ with hy
    have hx0 : ∀ g, 0 ≤ x g := fun g => Real.sqrt_nonneg _
    have hy0 : ∀ g, 0 ≤ y g := fun g => Real.sqrt_nonneg _
    have hxm : Measurable x := derived_hs_meas (derived_inv_meas S c h u)
    have hle : ∀ g, F g ≤ x g + y g := by
      intro g
      refine (derived_hs_sub _ _).trans (le_of_eq ?_)
      rw [(meshLift_norm hS hc _).2, (meshLift_norm hS hc' _).2]
    have hfq : ∀ g, ENNReal.ofReal (F g ^ q) ≤
        ENNReal.ofReal (x g ^ q) + ENNReal.ofReal (y g ^ q) := by
      intro g
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg (hx0 g) _) (Real.rpow_nonneg (hy0 g) _)]
      exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (hF0 g) (hle g) hq0.le).trans
        (Real.rpow_add_le_add_rpow (hx0 g) (hy0 g) hq0.le hq1.le))
    have h1 := hinv R h N hM.fst S c tile ν hS hc hT hν u
    have h2 := hinv R h' N' hM.snd S c' tile ν hS hc' hT hν u
    refine (lintegral_mono hfq).trans ?_
    rw [lintegral_add_left (hxm.pow_const q).ennreal_ofReal]
    refine (add_le_add h1 h2).trans ?_
    have hu0 : 0 ≤ C * R ^ 4 * (1 + |u|) ^ q :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    rw [← ENNReal.ofReal_add hu0 hu0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu1 : (1 + |u|) ^ q ≤ 2 * A * R ^ 2 :=
      (Real.rpow_le_self_of_one_le (by linarith [abs_nonneg u]) hq1.le).trans (derived_u hA hR hu)
    have h3 : C * R ^ 4 * (1 + |u|) ^ q ≤ C * R ^ 4 * (2 * A * R ^ 2) :=
      mul_le_mul_of_nonneg_left hu1 (by positivity)
    calc C * R ^ 4 * (1 + |u|) ^ q + C * R ^ 4 * (1 + |u|) ^ q
        ≤ C * R ^ 4 * (2 * A * R ^ 2) + C * R ^ 4 * (2 * A * R ^ 2) := add_le_add h3 h3
      _ = 4 * A * C * R ^ 6 := by ring
      _ ≤ M * R ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- the exceptional set, by Hölder's inequality
  have hbad : ∫⁻ g in E, ENNReal.ofReal (F g ^ p) ∂ν ≤ ENNReal.ofReal (R ^ (-J - 1)) := by
    have hr : (q / p).HolderConjugate (1 - p / q)⁻¹ := by
      refine Real.holderConjugate_iff.2 ⟨(one_lt_div hp).2 hpq, ?_⟩
      rw [inv_div, inv_inv]
      ring
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict E) hr
      (f := fun g => ENNReal.ofReal (F g ^ p)) (g := 1)
      (hFm.pow_const p).ennreal_ofReal.aemeasurable aemeasurable_const
    have hpq' : ∀ g, ENNReal.ofReal (F g ^ p) ^ (q / p) = ENNReal.ofReal (F g ^ q) := by
      intro g
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hF0 g) p) (by positivity),
        ← Real.rpow_mul (hF0 g), mul_div_cancel₀ q hp.ne']
    simp only [mul_one, Pi.one_apply, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ, one_div, inv_inv, inv_div, hpq'] at hH
    refine hH.trans ?_
    have hMR : 1 ≤ M * R ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ (by linarith))
    have h3 : (∫⁻ g in E, ENNReal.ofReal (F g ^ q) ∂ν) ^ (p / q) ≤
        ENNReal.ofReal (M * R ^ 6) := by
      refine (ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral _ _).trans hmom)
        (by positivity)).trans ?_
      refine (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hMR)
        ((div_le_one hq0).2 hpq.le)).trans_eq ?_
      rw [ENNReal.rpow_one]
    have h4 : ν E ^ (1 - p / q) ≤ ENNReal.ofReal (R ^ (-(J + 7 + M))) := by
      refine (ENNReal.rpow_le_rpow hνE hθ.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR0 _), ← Real.rpow_mul hR0.le,
        neg_mul, hbθ]
    refine (mul_le_mul' h3 h4).trans ?_
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hMR)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : M ≤ R ^ M := derived_absorb hR (by linarith)
    have h6 : R ^ (6 : ℕ) = R ^ (6 : ℝ) := by
      rw [← Real.rpow_natCast]
      norm_num
    calc M * R ^ 6 * R ^ (-(J + 7 + M)) ≤ R ^ M * R ^ 6 * R ^ (-(J + 7 + M)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (by positivity))
            (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-J - 1) := by
          rw [h6, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
          ring_nf
  have hgood : ∫⁻ g in Eᶜ, ENNReal.ofReal (F g ^ p) ∂ν ≤ ENNReal.ofReal (R ^ (-J - 1)) := by
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal (R ^ (-J - 1))) measurable_const
      fun g (hg : g ∈ Eᶜ) => ?_).trans ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      have h6 : F g ≤ R ^ (-((J + 1) / p)) := not_lt.1 hg
      refine (Real.rpow_le_rpow (hF0 g) h6 hp.le).trans_eq ?_
      rw [← Real.rpow_mul hR0.le, neg_mul, div_mul_cancel₀ _ hp.ne', neg_add']
    · rw [setLIntegral_const]
      exact mul_le_of_le_one_right' prob_le_one
  rw [← lintegral_add_compl _ hEm]
  refine (add_le_add hbad hgood).trans ?_
  have h0 := Real.rpow_nonneg hR0.le (-J - 1)
  rw [← ENNReal.ofReal_add h0 h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : R ^ (-J) = R ^ (-J - 1) * R := by
    rw [← Real.rpow_add_one hR0.ne', sub_add_cancel]
  rw [h7]
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N N' : ℕ} [NeZero N] [NeZero N']

/-- An imaginary part of the spectral parameter does not increase the operator norm of the
difference, used with (8.2) [disp:proxy:2] in §68 [lower]. -/
theorem meshDiff_imag_le {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'}
    (hS : IsPieces S) (hc : IsRefined N S c) (hc' : IsRefined N' S c') {h h' u : ℝ} {g : ι → ℝ}
    (hK : IsUnit (meshK h u (meshField S c g)).det)
    (hK' : IsUnit (meshK h' u (meshField S c' g)).det) (ζ : ℝ) :
    IsUnit (meshK h u (meshField S c g) - (ζ * Complex.I) • (1 : Matrix (Site N) (Site N) ℂ)).det ∧
      IsUnit (meshK h' u (meshField S c' g) -
        (ζ * Complex.I) • (1 : Matrix (Site N') (Site N') ℂ)).det ∧
      opOn (meshLift S c (meshK h u (meshField S c g) -
            (ζ * Complex.I) • (1 : Matrix (Site N) (Site N) ℂ))⁻¹ -
          meshLift S c' (meshK h' u (meshField S c' g) -
            (ζ * Complex.I) • (1 : Matrix (Site N') (Site N') ℂ))⁻¹) Finset.univ Finset.univ ≤
        opOn (meshDiff S c c' h h' u g) Finset.univ Finset.univ := by
  have hH := meshK_isHermitian h u (meshField S c g)
  have hH' := meshK_isHermitian h' u (meshField S c' g)
  have hz := derived_shift_unit hH hK ζ
  have hz' := derived_shift_unit hH' hK' ζ
  exact ⟨hz, hz', derived_imag (meshIso_isometry hS hc) (meshIso_isometry hS hc') hH hH' hK hK'
    ζ hz hz'⟩

/-- (8.2) [disp:proxy:2] for the reference law with the tiles discharged: only the two meshes are
given, and the common pieces are part of the conclusion. -/
theorem mesh_compare_ref {A b : ℝ} (hA : 1 ≤ A) (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧
    ∀ (R h h' u : ℝ) (N N' : ℕ) [NeZero N] [NeZero N'], IsMeshPair A R h h' N N' →
    |u| ≤ A * (1 + Real.log R) ^ 2 →
    ∃ (n : ℕ) (S : Fin n → Set (ℝ × ℝ)) (c : Fin n → Site N) (c' : Fin n → Site N'),
      IsPieces S ∧ IsRefined N S c ∧ IsRefined N' S c' ∧
      stdGauss (Fin n) {g | ¬MeshClose S c c' h h' u
        (C * R ^ C * ((min N N' : ℕ) : ℝ) ^ (-(1 / 128) : ℝ))
        (C * R ^ C * ((min N N' : ℕ) : ℝ) ^ (-(1 / 256) : ℝ)) g} ≤ ENNReal.ofReal (R ^ (-b)) := by
  obtain ⟨C, hC, H⟩ := mesh_compare (hA.trans (le_max_left A 16)) hb
  refine ⟨C, hC, fun R h h' u N N' _ _ hM hu => ?_⟩
  obtain ⟨n, k, S, c, c', tile, hS, hc, hc', hT, hν⟩ := exists_refTiling hM.fst.two_le N N'
  have hT' : IsTiling (max A 16) R S tile :=
    ⟨fun i j hij p hp q hq => (hT.diam i j hij p hp q hq).trans (le_max_right _ _),
      fun p => (hT.count p).trans (le_max_right _ _)⟩
  exact ⟨n, S, c, c', hS, hc, hc', H R h h' u N N' (derived_pair (le_max_left _ _) hM)
    (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    S c c' tile _ hS hc hc' hT' hν⟩

end AndersonEdge
