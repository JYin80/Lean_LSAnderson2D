module

public import Anderson2D.Growth.Schedule
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# The smooth trace

The function of (32.7) [growth:trace]: its gradient, second order bounds, Lipschitz bound and
monotonicity.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

section Calculus

open scoped MatrixOrder

variable {N : ℕ}

/-! ### Trace and singular values -/

/-- The trace in an orthonormal basis. -/
private theorem trace_eq_sum_inner_basis (M : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    M.trace = ∑ i, inner ℂ (b i) (Matrix.toEuclideanLin M (b i)) := by
  rw [← LinearMap.trace_eq_sum_inner (Matrix.toEuclideanLin M) b,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- An orthonormal eigenbasis of `Z*Z`, ordered by the singular values of `Z`. -/
private theorem exists_singularBasis (Z : Matrix (Fin N) (Fin N) ℂ) :
    ∃ b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)), ∀ i : Fin N,
      Matrix.toEuclideanLin (Zᴴ * Z) (b i) = ((sv Z i ^ 2 : ℝ) : ℂ) • b i := by
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  have hS := (Matrix.toEuclideanLin Z).isSymmetric_adjoint_comp_self
  refine ⟨hS.eigenvectorBasis hn, fun i => ?_⟩
  rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hS.apply_eigenvectorBasis]
  unfold sv
  rw [(Matrix.toEuclideanLin Z).sq_singularValues_fin hn]
  rfl

/-- On such a basis the norm of `Z vᵢ` is the singular value. -/
private theorem norm_apply_singularBasis (Z : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (hb : ∀ i : Fin N,
      Matrix.toEuclideanLin (Zᴴ * Z) (b i) = ((sv Z i ^ 2 : ℝ) : ℂ) • b i) (i : Fin N) :
    ‖Matrix.toEuclideanLin Z (b i)‖ = sv Z i := by
  have h : inner ℂ (Matrix.toEuclideanLin Z (b i)) (Matrix.toEuclideanLin Z (b i)) =
      ((sv Z i ^ 2 : ℝ) : ℂ) := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hb i, inner_smul_left,
      inner_self_eq_norm_sq_to_K, b.norm_eq_one, Complex.conj_ofReal]
    simp
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖Matrix.toEuclideanLin Z (b i)‖ ^ 2 = sv Z i ^ 2 := by
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  exact (pow_left_inj₀ (norm_nonneg _) (LinearMap.singularValues_nonneg _ _) two_ne_zero).mp h'

/-- Trace duality: `Re tr(U*M)` is at most the trace norm of `M` if `‖U‖ ≤ 1`. -/
private theorem re_trace_le_sum_sv (U M : Matrix (Fin N) (Fin N) ℂ) (hU : ‖U‖ ≤ 1) :
    (Uᴴ * M).trace.re ≤ ∑ i ∈ Finset.range N, sv M i := by
  obtain ⟨b, hb⟩ := exists_singularBasis M
  rw [trace_eq_sum_inner_basis _ b, Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [norm_apply_singularBasis M b hb]
  have hUb : ‖Matrix.toEuclideanLin U (b i)‖ ≤ 1 := by
    have h : ‖Matrix.toEuclideanLin U (b i)‖ ≤ ‖U‖ * ‖b i‖ := Matrix.l2_opNorm_mulVec U (b i)
    rw [b.norm_eq_one, mul_one] at h
    exact h.trans hU
  exact mul_le_of_le_one_left (LinearMap.singularValues_nonneg _ _) hUb

/-- `Φ(Z) = tr P - N` for the positive semidefinite square root `P` of `1 + Z*Z`. -/
private theorem smoothTrace_eq_trace {Z P : Matrix (Fin N) (Fin N) ℂ} (hP : P.PosSemidef)
    (h : P * P = 1 + Zᴴ * Z) : smoothTrace Z = P.trace.re - N := by
  obtain ⟨b, hb⟩ := exists_singularBasis Z
  have hPb : ∀ i : Fin N,
      Matrix.toEuclideanLin P (b i) = ((√(1 + sv Z i ^ 2) : ℝ) : ℂ) • b i := by
    intro i
    set c := √(1 + sv Z i ^ 2) with hc
    have hc0 : 0 < c := by positivity
    have hc2 : c ^ 2 = 1 + sv Z i ^ 2 := Real.sq_sqrt (by positivity)
    have hPc : (P + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef :=
      Matrix.PosDef.posSemidef_add hP (Matrix.PosDef.one.smul (by exact_mod_cast hc0))
    have hPP : Matrix.toEuclideanLin P (Matrix.toEuclideanLin P (b i)) =
        ((c : ℂ) ^ 2) • b i := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, h, map_add, Matrix.toLpLin_one,
        LinearMap.add_apply, hb i, ← Complex.ofReal_pow, hc2]
      simp [add_smul]
    have hw0 : Matrix.toEuclideanLin (P + (c : ℂ) • 1)
        (Matrix.toEuclideanLin P (b i) - (c : ℂ) • b i) = 0 := by
      rw [map_add, map_smul, Matrix.toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_sub, map_smul, hPP]
      module
    have hinj : Matrix.toEuclideanLin P (b i) - (c : ℂ) • b i = 0 := by
      have h1 := congrArg
        (Matrix.toEuclideanLin (P + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) hw0
      rwa [map_zero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPc.isUnit),
        Matrix.toLpLin_one, LinearMap.id_apply] at h1
    exact sub_eq_zero.mp hinj
  have htr : P.trace = ∑ i : Fin N, ((√(1 + sv Z i ^ 2) : ℝ) : ℂ) := by
    rw [trace_eq_sum_inner_basis P b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  unfold smoothTrace
  rw [htr, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_one, ← Fin.sum_univ_eq_sum_range (fun i => √(1 + sv Z i ^ 2))]
  simp only [Complex.ofReal_re]

/-! ### The square root of `1 + Z*Z` -/

/-- `Q(Z) = (1 + Z*Z)^{1/2}`. -/
def traceCalc_root (Z : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  CFC.sqrt (1 + Zᴴ * Z)

private theorem gram_nonneg (Z : Matrix (Fin N) (Fin N) ℂ) :
    (0 : Matrix (Fin N) (Fin N) ℂ) ≤ 1 + Zᴴ * Z :=
  (Matrix.PosSemidef.one.add (Matrix.posSemidef_conjTranspose_mul_self Z)).nonneg

private theorem rootQ_posSemidef (Z : Matrix (Fin N) (Fin N) ℂ) : (traceCalc_root Z).PosSemidef :=
  (CFC.sqrt_nonneg (1 + Zᴴ * Z)).posSemidef

private theorem rootQ_mul_self (Z : Matrix (Fin N) (Fin N) ℂ) :
    traceCalc_root Z * traceCalc_root Z = 1 + Zᴴ * Z :=
  CFC.sqrt_mul_sqrt_self _ (gram_nonneg Z)

private theorem rootQ_sub_one_posSemidef (Z : Matrix (Fin N) (Fin N) ℂ) :
    (traceCalc_root Z - 1).PosSemidef := by
  have h := CFC.sqrt_le_sqrt (1 : Matrix (Fin N) (Fin N) ℂ) (1 + Zᴴ * Z)
    (le_add_of_nonneg_right (Matrix.posSemidef_conjTranspose_mul_self Z).nonneg)
  rw [CFC.sqrt_one] at h
  exact Matrix.le_iff.mp h

private theorem isUnit_det_rootQ (Z : Matrix (Fin N) (Fin N) ℂ) :
    IsUnit (traceCalc_root Z).det := by
  have h := Matrix.PosDef.one.add_posSemidef (rootQ_sub_one_posSemidef Z)
  rw [add_sub_cancel] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit

private theorem inv_mul_rootQ (Z : Matrix (Fin N) (Fin N) ℂ) :
    (traceCalc_root Z)⁻¹ * traceCalc_root Z = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_rootQ Z)

private theorem rootQ_mul_inv (Z : Matrix (Fin N) (Fin N) ℂ) :
    traceCalc_root Z * (traceCalc_root Z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_rootQ Z)

private theorem inv_rootQ_posSemidef (Z : Matrix (Fin N) (Fin N) ℂ) :
    ((traceCalc_root Z)⁻¹).PosSemidef :=
  (rootQ_posSemidef Z).inv

/-- `Q⁻¹ ≤ 1`. -/
private theorem one_sub_inv_rootQ_posSemidef (Z : Matrix (Fin N) (Fin N) ℂ) :
    (1 - (traceCalc_root Z)⁻¹).PosSemidef := by
  set Pi := (traceCalc_root Z)⁻¹ with hPi
  have hH : Piᴴ = Pi := (inv_rootQ_posSemidef Z).isHermitian.eq
  have h1 := (rootQ_sub_one_posSemidef Z).conjTranspose_mul_mul_same Pi
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (1 - Pi)
  have e : 1 - Pi = Piᴴ * (traceCalc_root Z - 1) * Pi + (1 - Pi)ᴴ * (1 - Pi) := by
    rw [conjTranspose_sub, conjTranspose_one, hH, mul_sub, mul_one, hPi, inv_mul_rootQ]
    noncomm_ring
  rw [e]
  exact h1.add h2

/-! ### The gradient -/

/-- `‖Z Q⁻¹‖ ≤ 1`. -/
private theorem norm_grad_le (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Z * (traceCalc_root Z)⁻¹‖ ≤ 1 := by
  set Pi := (traceCalc_root Z)⁻¹ with hPi
  set P := traceCalc_root Z with hP
  have hH : Piᴴ = Pi := (inv_rootQ_posSemidef Z).isHermitian.eq
  have hgram : Zᴴ * Z = P * P - 1 := by rw [hP, rootQ_mul_self, add_sub_cancel_left]
  have e : (Z * Pi)ᴴ * (Z * Pi) = 1 - Pi * Pi := by
    have e1 : Pi * (P * P) * Pi = 1 := by
      rw [← mul_assoc Pi, hPi, hP, inv_mul_rootQ, one_mul, rootQ_mul_inv]
    calc (Z * Pi)ᴴ * (Z * Pi) = Pi * (Zᴴ * Z) * Pi := by
          rw [conjTranspose_mul, hH]; simp only [mul_assoc]
      _ = 1 - Pi * Pi := by rw [hgram, mul_sub, sub_mul, mul_one, e1]
  have hle : (Z * Pi)ᴴ * (Z * Pi) ≤ 1 := by
    rw [Matrix.le_iff, e, sub_sub_cancel]
    have h := Matrix.posSemidef_conjTranspose_mul_self Pi
    rwa [hH] at h
  have h1 : ‖(Z * Pi)ᴴ * (Z * Pi)‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).mpr hle
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  nlinarith [norm_nonneg (Z * Pi)]

private theorem continuous_rootQ : Continuous (traceCalc_root (N := N)) :=
  CFC.continuousOn_sqrt.comp_continuous
    (continuous_const.add (continuous_star.mul continuous_id)) gram_nonneg

private theorem continuous_grad :
    Continuous fun Z : Matrix (Fin N) (Fin N) ℂ => Z * (traceCalc_root Z)⁻¹ := by
  refine continuous_id.mul (continuous_iff_continuousAt.mpr fun Z => ?_)
  have h : ContinuousAt Ring.inverse (traceCalc_root Z).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_rootQ Z).ne_zero
  exact (continuousAt_matrix_inv _ h).comp continuous_rootQ.continuousAt

/-! ### The second order bounds -/

/-- Convexity: `0 ≤ Φ(Z') - Φ(Z) - Re tr(B(Z)*(Z' - Z))`. -/
private theorem remainder_nonneg (Z Z' : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ smoothTrace Z' - smoothTrace Z - ((Z * (traceCalc_root Z)⁻¹)ᴴ * (Z' - Z)).trace.re := by
  set P := traceCalc_root Z with hP
  set P' := traceCalc_root Z' with hP'
  set Pi := P⁻¹ with hPi
  set Qi := P'⁻¹ with hQi
  have hPiH : Piᴴ = Pi := (inv_rootQ_posSemidef Z).isHermitian.eq
  have hP'H : P'ᴴ = P' := (rootQ_posSemidef Z').isHermitian.eq
  have hPP : P * P = 1 + Zᴴ * Z := rootQ_mul_self Z
  have hP'P' : P' * P' = 1 + Z'ᴴ * Z' := rootQ_mul_self Z'
  have hiP : Pi * P = 1 := inv_mul_rootQ Z
  have hPPi : P * Pi = 1 := rootQ_mul_inv Z
  have hiP' : Qi * P' = 1 := inv_mul_rootQ Z'
  have hP'Qi : P' * Qi = 1 := rootQ_mul_inv Z'
  set M₁ := Z' - Z * Pi * P' with hM₁
  set M₂ := 1 - Pi * P' with hM₂
  have h0 : 0 ≤ (M₁ * Qi * M₁ᴴ).trace.re + (M₂ * Qi * M₂ᴴ).trace.re := by
    have h1 := (Complex.nonneg_iff.mp
      ((inv_rootQ_posSemidef Z').mul_mul_conjTranspose_same M₁).trace_nonneg).1
    have h2 := (Complex.nonneg_iff.mp
      ((inv_rootQ_posSemidef Z').mul_mul_conjTranspose_same M₂).trace_nonneg).1
    exact add_nonneg h1 h2
  have hcyc : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (M * Qi * Mᴴ).trace = (Qi * (Mᴴ * M)).trace := by
    intro M
    rw [Matrix.trace_mul_comm (M * Qi) Mᴴ, ← mul_assoc, Matrix.trace_mul_comm (Mᴴ * M) Qi]
  have hlast : P' * Pi * (Zᴴ * Z + 1) * Pi * P' = P' * P' := by
    rw [add_comm (Zᴴ * Z), ← hPP]
    simp only [mul_assoc]
    rw [← mul_assoc P Pi, hPPi, one_mul, ← mul_assoc Pi P, hiP, one_mul]
  have key : M₁ᴴ * M₁ + M₂ᴴ * M₂ =
      P' * P' + P' * P' - (Z'ᴴ * Z + 1) * Pi * P' - P' * Pi * (Zᴴ * Z' + 1) := by
    have hexp : M₁ᴴ * M₁ + M₂ᴴ * M₂ =
        (Z'ᴴ * Z' + 1) - (Z'ᴴ * Z + 1) * Pi * P' - P' * Pi * (Zᴴ * Z' + 1) +
          P' * Pi * (Zᴴ * Z + 1) * Pi * P' := by
      simp only [hM₁, hM₂, conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hPiH, hP'H]
      noncomm_ring
    rw [hexp, hlast, add_comm (Z'ᴴ * Z') 1, ← hP'P']
    abel
  have t1 : (Qi * (P' * P')).trace = P'.trace := by rw [← mul_assoc, hiP', one_mul]
  have t2 : (Qi * ((Z'ᴴ * Z + 1) * Pi * P')).trace = ((Z'ᴴ * Z + 1) * Pi).trace := by
    rw [Matrix.trace_mul_comm, mul_assoc, hP'Qi, mul_one]
  have t3 : (Qi * (P' * Pi * (Zᴴ * Z' + 1))).trace = (Pi * (Zᴴ * Z' + 1)).trace := by
    rw [mul_assoc P', ← mul_assoc Qi, hiP', one_mul]
  have t4 : ((Z'ᴴ * Z + 1) * Pi).trace = star (Pi * (Zᴴ * Z' + 1)).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_one, hPiH]
  have t5 : Pi * (Zᴴ * Z' + 1) = (Z * Pi)ᴴ * Z' + Pi := by
    rw [conjTranspose_mul, hPiH, mul_add, mul_one, mul_assoc]
  have t6 : P.trace = ((Z * Pi)ᴴ * Z).trace + Pi.trace := by
    have h : Pi * (P * P) = (Z * Pi)ᴴ * Z + Pi := by
      rw [hPP, conjTranspose_mul, hPiH, mul_add, mul_one, mul_assoc, add_comm]
    rw [← mul_assoc, hiP, one_mul] at h
    rw [h, Matrix.trace_add]
  have hsum : (M₁ * Qi * M₁ᴴ).trace + (M₂ * Qi * M₂ᴴ).trace =
      P'.trace + P'.trace - star (((Z * Pi)ᴴ * Z').trace + Pi.trace) -
        (((Z * Pi)ᴴ * Z').trace + Pi.trace) := by
    rw [hcyc, hcyc, ← Matrix.trace_add, ← mul_add, key, mul_sub, mul_sub, mul_add,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, t1, t2, t3, t4, t5,
      Matrix.trace_add]
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at hre
  have h6 := congrArg Complex.re t6
  rw [Complex.add_re] at h6
  rw [smoothTrace_eq_trace (rootQ_posSemidef Z') (rootQ_mul_self Z'),
    smoothTrace_eq_trace (rootQ_posSemidef Z) (rootQ_mul_self Z), ← hP, ← hP',
    mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- The squared Hilbert–Schmidt norm as a trace. -/
private theorem re_trace_conjTranspose_mul_self (L : Matrix (Fin N) (Fin N) ℂ) :
    (Lᴴ * L).trace.re = ∑ i, ∑ j, ‖L i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The second order bound: the remainder is at most half the squared Hilbert–Schmidt norm. -/
private theorem remainder_le (Z Z' : Matrix (Fin N) (Fin N) ℂ) :
    smoothTrace Z' - smoothTrace Z - ((Z * (traceCalc_root Z)⁻¹)ᴴ * (Z' - Z)).trace.re ≤
      1 / 2 * ∑ i, ∑ j, ‖(Z' - Z) i j‖ ^ 2 := by
  set P := traceCalc_root Z with hP
  set P' := traceCalc_root Z' with hP'
  set Pi := P⁻¹ with hPi
  set L := Z' - Z with hL
  have hPiH : Piᴴ = Pi := (inv_rootQ_posSemidef Z).isHermitian.eq
  have hPH : Pᴴ = P := (rootQ_posSemidef Z).isHermitian.eq
  have hP'H : P'ᴴ = P' := (rootQ_posSemidef Z').isHermitian.eq
  have hPP : P * P = 1 + Zᴴ * Z := rootQ_mul_self Z
  have hP'P' : P' * P' = 1 + Z'ᴴ * Z' := rootQ_mul_self Z'
  have hiP : Pi * P = 1 := inv_mul_rootQ Z
  have hPPi : P * Pi = 1 := rootQ_mul_inv Z
  have h1 : 0 ≤ ((P' - P) * Pi * (P' - P)).trace.re := by
    have h := (inv_rootQ_posSemidef Z).conjTranspose_mul_mul_same (P' - P)
    rw [conjTranspose_sub, hP'H, hPH] at h
    exact (Complex.nonneg_iff.mp h.trace_nonneg).1
  have h2 : 0 ≤ (L * (1 - Pi) * Lᴴ).trace.re :=
    (Complex.nonneg_iff.mp
      ((one_sub_inv_rootQ_posSemidef Z).mul_mul_conjTranspose_same L).trace_nonneg).1
  have e1 : (P' - P) * Pi * (P' - P) = P' * Pi * P' - P' - P' + P := by
    have a : P' * Pi * P = P' := by rw [mul_assoc, hiP, mul_one]
    have c : P * Pi * P' = P' := by rw [hPPi, one_mul]
    have d : P * Pi * P = P := by rw [hPPi, one_mul]
    rw [sub_mul, sub_mul, mul_sub, mul_sub, a, c, d]
    abel
  have e2 : (P' * Pi * P').trace = (Pi * (P' * P')).trace := by
    rw [Matrix.trace_mul_comm (P' * Pi) P', ← mul_assoc, Matrix.trace_mul_comm (P' * P') Pi]
  have e3 : P' * P' = P * P + Zᴴ * L + Lᴴ * Z + Lᴴ * L := by
    rw [hP'P', hPP, hL, conjTranspose_sub]
    noncomm_ring
  have e4 : (Pi * (P * P)).trace = P.trace := by rw [← mul_assoc, hiP, one_mul]
  have e5 : (Pi * (Zᴴ * L)).trace = ((Z * Pi)ᴴ * L).trace := by
    rw [conjTranspose_mul, hPiH, mul_assoc]
  have e6 : (Pi * (Lᴴ * Z)).trace = star ((Z * Pi)ᴴ * L).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.trace_mul_comm Pi, mul_assoc]
  have e7 : (Pi * (Lᴴ * L)).trace = (L * Pi * Lᴴ).trace := by
    rw [Matrix.trace_mul_comm (L * Pi) Lᴴ, ← mul_assoc Lᴴ, Matrix.trace_mul_comm (Lᴴ * L) Pi]
  have e8 : (L * (1 - Pi) * Lᴴ).trace = (Lᴴ * L).trace - (L * Pi * Lᴴ).trace := by
    rw [mul_sub, mul_one, sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm L Lᴴ]
  have f1 : ((P' - P) * Pi * (P' - P)).trace =
      (P.trace + ((Z * Pi)ᴴ * L).trace + star ((Z * Pi)ᴴ * L).trace +
        (L * Pi * Lᴴ).trace) - P'.trace - P'.trace + P.trace := by
    rw [e1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, e2, e3, mul_add, mul_add,
      mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, e4, e5, e6, e7]
  have g1 := congrArg Complex.re f1
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at g1
  have g2 := congrArg Complex.re e8
  rw [Complex.sub_re] at g2
  rw [smoothTrace_eq_trace (rootQ_posSemidef Z') (rootQ_mul_self Z'),
    smoothTrace_eq_trace (rootQ_posSemidef Z) (rootQ_mul_self Z), ← hP, ← hP',
    ← re_trace_conjTranspose_mul_self]
  linarith

end Calculus

/-- calculus of `Φ`: a gradient `B(Z)` of norm at most one, and the global second-order bounds `0
≤ Φ(Z') - Φ(Z) - Re tr(B(Z)*(Z' - Z)) ≤ ½‖Z' - Z‖²_HS`. -/
theorem smoothTrace_step (N : ℕ) :
    ∃ B : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ, Continuous B ∧
      (∀ Z, ‖B Z‖ ≤ 1) ∧ ∀ Z Z', 0 ≤ smoothTrace Z' - smoothTrace Z -
          ((B Z)ᴴ * (Z' - Z)).trace.re ∧
        smoothTrace Z' - smoothTrace Z - ((B Z)ᴴ * (Z' - Z)).trace.re ≤
          1 / 2 * ∑ i, ∑ j, ‖(Z' - Z) i j‖ ^ 2 :=
  ⟨fun Z => Z * (traceCalc_root Z)⁻¹, continuous_grad, norm_grad_le,
    fun Z Z' => ⟨remainder_nonneg Z Z', remainder_le Z Z'⟩⟩

/-- `Φ` against the trace norm: `Φ` is 1-Lipschitz, and decreases under contractions on both
sides. -/
theorem smoothTrace_bounds {N N' : ℕ} (Z Z' : Matrix (Fin N) (Fin N) ℂ)
    (X : Matrix (Fin N') (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N') ℂ) (hX : ‖X‖ ≤ 1)
    (hY : ‖Y‖ ≤ 1) :
    |smoothTrace Z' - smoothTrace Z| ≤ ∑ i ∈ Finset.range N, sv (Z' - Z) i ∧
      smoothTrace (X * Z * Y) ≤ smoothTrace Z := by
  constructor
  · obtain ⟨B, -, hB, hstep⟩ := smoothTrace_step N
    rw [abs_sub_le_iff]
    constructor
    · -- the lower bound at the base point `Z'`
      have h := (hstep Z' Z).1
      have hd := re_trace_le_sum_sv (B Z') (Z' - Z) (hB Z')
      rw [← neg_sub Z' Z, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at h
      linarith
    · have h := (hstep Z Z').1
      have hd := re_trace_le_sum_sv (-B Z) (Z' - Z) (by rw [norm_neg]; exact hB Z)
      rw [conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hd
      linarith
  · have hsv : ∀ i, sv (X * Z * Y) i ≤ sv Z i := fun i => by
      refine (sv_mul_mul_le X Z Y i).trans ?_
      refine mul_le_of_le_one_left (LinearMap.singularValues_nonneg _ _) ?_
      exact (mul_le_mul hX hY (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hg : ∀ x : ℝ, 0 ≤ √(1 + x ^ 2) - 1 := fun x => by
      have : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
      linarith
    have hzero : ∀ i, N ≤ i → sv Z i = 0 := fun i hi => by
      unfold sv
      exact LinearMap.singularValues_of_finrank_le _ (by rwa [finrank_euclideanSpace_fin])
    unfold smoothTrace
    calc ∑ i ∈ Finset.range N', (√(1 + sv (X * Z * Y) i ^ 2) - 1)
        ≤ ∑ i ∈ Finset.range N', (√(1 + sv Z i ^ 2) - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h0 : 0 ≤ sv (X * Z * Y) i := LinearMap.singularValues_nonneg _ _
          have h1 := hsv i
          gcongr
      _ ≤ ∑ i ∈ Finset.range (max N N'), (√(1 + sv Z i ^ 2) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.mpr (le_max_right _ _)) fun i _ _ => hg _
      _ = ∑ i ∈ Finset.range N, (√(1 + sv Z i ^ 2) - 1) := by
          refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _))
            fun i _ hi => ?_).symm
          rw [hzero i (by simpa using hi)]
          simp

section Checks

/- The non-normal matrix with singular values `4/3`, `3/4`. -/
local notation "checkZ" => (!![0, 4 / 3; 3 / 4, 0] : Matrix (Fin 2) (Fin 2) ℂ)

/- The diagonal matrix with singular values `12/5`, `4/3`. -/
local notation "checkZ'" => (!![12 / 5, 0; 0, 4 / 3] : Matrix (Fin 2) (Fin 2) ℂ)

/- The row `(0, 1)`. -/
local notation "checkX" => (!![0, 1] : Matrix (Fin 1) (Fin 2) ℂ)

/- The column `(1, 0)`. -/
local notation "checkY" => (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)

end Checks

end Anderson2D.Growth
