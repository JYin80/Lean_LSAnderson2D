module

public import Mathlib.LinearAlgebra.Lagrange
public import Anderson2D.PathWarm.TrSets
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive

/-!
# Compression of the dyadic weight on a cell

The set bound and the diagonal bound of the cell block of `|C|^{.98}`, and (21.11) [tr:compress].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Powers of a compression -/

section Compression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every function is continuous on the finite spectrum of a matrix. -/
private theorem trc_cont {𝕜 : Type*} [RCLike 𝕜] (A : Matrix ι ι 𝕜) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

/-- Real functional calculus commutes with the inclusion of real into complex matrices. -/
private theorem trc_map_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).map Complex.ofReal = cfc f (A.map Complex.ofReal) := by
  have hc : Continuous (Complex.ofRealAm.mapMatrix (m := ι)) :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  let φ : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ :=
    { Complex.ofRealAm.mapMatrix (m := ι) with
      map_star' := fun M => by
        ext a b
        simp [Matrix.star_apply] }
  have hAc : IsSelfAdjoint (φ A) := (show IsSelfAdjoint A from hA).map φ
  exact StarAlgHom.map_cfc φ f A (trc_cont A f) hc hA hAc

/-- `X f(X*X) = f(XX*) X`. -/
private theorem trc_intertwine (X : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    X * cfc f (Xᴴ * X) = cfc f (X * Xᴴ) * X := by
  classical
  have h1 : IsSelfAdjoint (Xᴴ * X) := isHermitian_conjTranspose_mul_self X
  have h2 : IsSelfAdjoint (X * Xᴴ) := isHermitian_mul_conjTranspose_self X
  set s : Finset ℝ := (Matrix.finite_real_spectrum (A := Xᴴ * X)).toFinset ∪
    (Matrix.finite_real_spectrum (A := X * Xᴴ)).toFinset with hs
  set q : Polynomial ℝ := Lagrange.interpolate s id f with hq
  have hqe : ∀ t ∈ s, q.eval t = f t := fun t ht =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have e1 : cfc f (Xᴴ * X) = Polynomial.aeval (Xᴴ * X) q := by
    rw [← cfc_polynomial q (Xᴴ * X) h1]
    exact cfc_congr fun t ht => (hqe t (by simp [hs, ht])).symm
  have e2 : cfc f (X * Xᴴ) = Polynomial.aeval (X * Xᴴ) q := by
    rw [← cfc_polynomial q (X * Xᴴ) h2]
    exact cfc_congr fun t ht => (hqe t (by simp [hs, ht])).symm
  rw [e1, e2]
  have hpow : ∀ n : ℕ, X * (Xᴴ * X) ^ n = (X * Xᴴ) ^ n * X := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  induction q using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hr]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hpow]

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
/-- The compression inequality behind (15.7) [co:diag] at the power `1 + s`, `0 ≤ s ≤ 1`:
`(PAP)^{1+s} ⪯ PA^{1+s}P` for a positive semidefinite `A` and an orthogonal projection `P`. -/
private theorem trc_compress {A P : Matrix ι ι ℂ} (hA : A.PosSemidef) (hP : Pᴴ = P)
    (hPP : P * P = P) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (P * cfc (fun t : ℝ => t ^ (1 + s)) A * P -
      cfc (fun t : ℝ => t ^ (1 + s)) (P * A * P)).PosSemidef := by
  have hAs : IsSelfAdjoint A := hA.isHermitian
  have hsp : ∀ {M : Matrix ι ι ℂ}, M.PosSemidef → ∀ t ∈ spectrum ℝ M, 0 ≤ t :=
    fun hM t ht => spectrum_nonneg_of_nonneg hM.nonneg ht
  set R := cfc Real.sqrt A with hR
  have hRs : Rᴴ = R := (cfc_predicate (R := ℝ) (p := IsSelfAdjoint) Real.sqrt A)
  have hRR : R * R = A := by
    rw [hR, ← cfc_mul _ _ A (trc_cont A _) (trc_cont A _)]
    conv_rhs => rw [← cfc_id' ℝ A hAs]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (hsp hA t ht)
  set X := R * P with hX
  have hXh : Xᴴ = P * R := by rw [hX, conjTranspose_mul, hRs, hP]
  have hXX : Xᴴ * X = P * A * P := by
    rw [hXh, hX, ← hRR]
    simp only [Matrix.mul_assoc]
  have hle : X * Xᴴ ≤ A := by
    rw [Matrix.le_iff]
    have e : A - X * Xᴴ = ((1 - P) * R)ᴴ * ((1 - P) * R) := by
      have h1 : (1 - P) * (1 - P) = 1 - P := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hPP]
        simp
      rw [hXh, conjTranspose_mul, hRs, conjTranspose_sub, conjTranspose_one, hP,
        Matrix.mul_assoc R (1 - P), ← Matrix.mul_assoc (1 - P), h1, hX, ← hRR, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc R P, ← Matrix.mul_assoc P P, hPP]
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  have hW : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
  have hmono : cfc (fun t : ℝ => t ^ s) (X * Xᴴ) ≤ cfc (fun t : ℝ => t ^ s) A := by
    have h := CFC.rpow_le_rpow (p := s) ⟨hs0, hs1⟩ hle
    rwa [CFC.rpow_eq_cfc_real hW.nonneg, CFC.rpow_eq_cfc_real hA.nonneg] at h
  have hpow : ∀ {M : Matrix ι ι ℂ}, M.PosSemidef →
      cfc (fun t : ℝ => t ^ (1 + s)) M = M * cfc (fun t : ℝ => t ^ s) M := fun {M} hM => by
    have hMs : IsSelfAdjoint M := hM.isHermitian
    conv_rhs => rw [← cfc_id' ℝ M hMs]
    rw [cfc_id' ℝ M hMs]
    conv_rhs => enter [1]; rw [← cfc_id' ℝ M hMs]
    rw [← cfc_mul _ _ M (trc_cont M _) (trc_cont M _)]
    exact cfc_congr fun t ht => Real.rpow_one_add' (hsp hM t ht) (by linarith)
  have e1 : cfc (fun t : ℝ => t ^ (1 + s)) (P * A * P) =
      Xᴴ * cfc (fun t : ℝ => t ^ s) (X * Xᴴ) * X := by
    rw [← hXX, hpow (posSemidef_conjTranspose_mul_self X), Matrix.mul_assoc, trc_intertwine,
      ← Matrix.mul_assoc]
  have hcomm : R * cfc (fun t : ℝ => t ^ s) A * R = A * cfc (fun t : ℝ => t ^ s) A := by
    rw [hR, (cfc_commute_cfc Real.sqrt (fun t : ℝ => t ^ s) A).eq, Matrix.mul_assoc, ← hR, hRR]
    have := (cfc_commute_cfc (fun t : ℝ => t) (fun t : ℝ => t ^ s) A).eq
    rw [cfc_id' ℝ A hAs] at this
    exact this.symm
  have e2 : P * cfc (fun t : ℝ => t ^ (1 + s)) A * P =
      Xᴴ * cfc (fun t : ℝ => t ^ s) A * X := by
    rw [hpow hA, ← hcomm, hXh, hX]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.1 hmono).conjTranspose_mul_mul_same X

omit [Fintype ι] [DecidableEq ι] in
/-- The complexification of a positive semidefinite real matrix is positive semidefinite. -/
private theorem trc_psd_map [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (open scoped ComplexOrder in (A.map Complex.ofReal).PosSemidef) := by
  classical
  cases nonempty_fintype ι
  open scoped ComplexOrder MatrixOrder in
  have hAs : IsSelfAdjoint A := hA.isHermitian
  set R := cfc Real.sqrt A with hR
  have hRs : R.IsHermitian := cfc_predicate (R := ℝ) (p := IsSelfAdjoint) Real.sqrt A
  have hRR : R * R = A := by
    rw [hR, ← cfc_mul _ _ A (trc_cont A _) (trc_cont A _)]
    conv_rhs => rw [← cfc_id' ℝ A hAs]
    exact cfc_congr fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA.nonneg ht)
  have e : A.map Complex.ofReal = (R.map Complex.ofReal)ᴴ * R.map Complex.ofReal := by
    ext a b
    have := congrFun (congrFun hRR a) b
    rw [Matrix.map_apply, ← this, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.ofReal_mul,
      Complex.star_def, Complex.conj_ofReal, ← hRs.apply a c]
    simp
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- The diagonal of a function of a real matrix is monotone in the function. -/
private theorem trc_diag_mono (A : Matrix ι ι ℝ) {f g : ℝ → ℝ}
    (h : ∀ t ∈ spectrum ℝ A, f t ≤ g t) : (cfc g A - cfc f A).PosSemidef := by
  open scoped MatrixOrder in
  exact Matrix.le_iff.1 (cfc_mono h (trc_cont A f) (trc_cont A g))

/-- The compression inequality for real matrices, on the diagonal. -/
private theorem trc_compress_diag {A P : Matrix ι ι ℝ} (hA : A.PosSemidef) (hP : Pᵀ = P)
    (hPP : P * P = P) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x : ι) :
    cfc (fun t : ℝ => t ^ (1 + s)) (P * A * P) x x ≤
      (P * cfc (fun t : ℝ => t ^ (1 + s)) A * P) x x := by
  have hmul : ∀ M N : Matrix ι ι ℝ,
      (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have hPc : (P.map Complex.ofReal)ᴴ = P.map Complex.ofReal := by
    ext a b
    have := congrFun (congrFun hP a) b
    rw [transpose_apply] at this
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, this, Complex.star_def,
      Complex.conj_ofReal]
  have hB : (P * A * P).IsHermitian := by
    have := hA.isHermitian
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this ⊢
    rw [transpose_mul, transpose_mul, hP, this, Matrix.mul_assoc]
  have h := trc_compress (trc_psd_map hA) hPc (by rw [← hmul, hPP]) hs0 hs1
  rw [← hmul, ← hmul, ← trc_map_cfc hA.isHermitian, ← trc_map_cfc hB, ← hmul, ← hmul] at h
  open scoped ComplexOrder in
  have h1 := h.diag_nonneg (i := x)
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← Complex.ofReal_sub] at h1
  exact sub_nonneg.1 (Complex.zero_le_real.1 h1)

end Compression

/-! ### The set seminorm: scalars and the bound by the diagonal of the square -/

/-- `𝒩_S(aW)² = a²𝒩_S(W)²`. -/
private theorem trc_smul (d : RespData l) (S : Finset (Site l)) (a : ℝ)
    (W : Matrix (Site l) (Site l) ℂ) :
    setSemiSq d S S ((a : ℂ) • W) = a ^ 2 * setSemiSq d S S W := by
  have e : gammaC d ((a : ℂ) • W) = ((a ^ 2 : ℝ) : ℂ) • gammaC d W := by
    ext x z
    simp only [gammaC, of_apply, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  open scoped Matrix.Norms.L2Operator in
  rw [setSemiSq, setSemiSq, e, Matrix.mul_smul, Matrix.smul_mul, lateSmoothSteps_opNorm_eq,
    lateSmoothSteps_opNorm_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg a)]

/-- For a real symmetric `W`, `𝒩_S(W)² ≤ sup_x (W²)_{xx}/(Kc_x)`: the trace step before
(21.11) [tr:compress]. -/
private theorem trc_row (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (S : Finset (Site l)) {W : Matrix (Site l) (Site l) ℝ} (hW : ∀ x z, W x z = W z x) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ x, ∑ z, W x z ^ 2 ≤ t * (d.m * d.mass x)) :
    setSemiSq d S S (W.map Complex.ofReal) ≤ t := by
  have hw : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hc x)
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, fun v => ?_⟩
  set r : Site l → ℝ := fun x => Real.sqrt (d.m * d.mass x) with hr
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (hw x)
  have hr2 : ∀ x, r x ^ 2 = d.m * d.mass x := fun x => Real.sq_sqrt (hw x).le
  have hentry : ∀ x z, ‖(restr S * gammaC d (W.map Complex.ofReal) * restr S) x z‖ ≤
      (|W x z| / r x) * (|W x z| / r z) := fun x z => by
    have hrr : d.m * Real.sqrt (d.mass x * d.mass z) = r x * r z := by
      rw [hr]
      simp only
      rw [Real.sqrt_mul hm.le, Real.sqrt_mul hm.le, Real.sqrt_mul (hc x).le]
      linear_combination (-(Real.sqrt (d.mass x) * Real.sqrt (d.mass z))) *
        Real.mul_self_sqrt hm.le
    have h1 : (|W x z| / r x) * (|W x z| / r z) = W x z ^ 2 / (r x * r z) := by
      rw [div_mul_div_comm, abs_mul_abs_self, sq]
    have h2 : 0 ≤ W x z ^ 2 / (r x * r z) :=
      div_nonneg (sq_nonneg _) (mul_pos (hr0 x) (hr0 z)).le
    rw [h1, restr, mul_diagonal, diagonal_mul, gammaC, of_apply, hrr, Matrix.map_apply,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs
    · rw [one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
    all_goals simpa using h2
  have hrow : ∀ x, ∑ z, (|W x z| / r x) ^ 2 ≤ t := fun x => by
    simp only [div_pow, sq_abs, hr2]
    rw [← Finset.sum_div, div_le_iff₀ (hw x)]
    exact h x
  have hterm : ∀ x, ‖((restr S * gammaC d (W.map Complex.ofReal) * restr S) *ᵥ v) x‖ ^ 2 ≤
      t * ∑ z, (|W x z| / r z * ‖v z‖) ^ 2 := fun x => by
    have h1 : ‖((restr S * gammaC d (W.map Complex.ofReal) * restr S) *ᵥ v) x‖ ≤
        ∑ z, |W x z| / r x * (|W x z| / r z * ‖v z‖) := by
      rw [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hentry x z) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc _ ≤ ∑ x, t * ∑ z, (|W x z| / r z * ‖v z‖) ^ 2 := Finset.sum_le_sum fun x _ => hterm x
    _ = t * ∑ z, (∑ x, (|W z x| / r z) ^ 2) * ‖v z‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, hW x z]
    _ ≤ t * ∑ z, t * ‖v z‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) ht
        exact mul_le_mul_of_nonneg_right (hrow z) (sq_nonneg _)
    _ = t ^ 2 * ∑ z, ‖v z‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The triangle inequality for a finite sum. -/
private theorem trc_sum (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (S : Finset (Site l)) (F : ℕ → Matrix (Site l) (Site l) ℂ) (n : ℕ) :
    Real.sqrt (setSemiSq d S S (∑ k ∈ Finset.range n, F k)) ≤
      ∑ k ∈ Finset.range n, Real.sqrt (setSemiSq d S S (F k)) := by
  induction n with
  | zero =>
    have h := trc_smul d S 0 0
    rw [smul_zero, zero_pow two_ne_zero, zero_mul] at h
    rw [Finset.sum_range_zero, Finset.sum_range_zero, h, Real.sqrt_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (setSemiSq_add d hm hβ hy S S _ _).trans (add_le_add_left ih _)

/-! ### The passive inverses and the dyadic weight -/

/-- `N_ω = ω(L² + ω²)⁻¹` as a real matrix, for `C⁻¹ = L − i` and `ω > 0`. -/
private theorem trc_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) :
    passiveN d.C w = (passive w (realL d)).map Complex.ofReal := by
  have hA : (realL d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  set L := realL d with hLd
  have hAs : IsSelfAdjoint L := hA
  set R := cfc (fun t : ℝ => (t ^ 2 + w ^ 2)⁻¹) L with hR
  have hp : passive w L = w • R := by
    rw [passive, hR, ← cfc_smul w _ L (trc_cont L _)]
    exact cfc_congr fun t _ => by simp [div_eq_mul_inv]
  have hcomm : L * R = R * L := by
    have := (cfc_commute_cfc (fun t : ℝ => t) (fun t : ℝ => (t ^ 2 + w ^ 2)⁻¹) L).eq
    rwa [cfc_id' ℝ L hAs] at this
  have hinv : L * L * R + (w ^ 2) • R = 1 := by
    have e1 : L * L = cfc (fun t : ℝ => t * t) L := by
      rw [cfc_mul _ _ L (trc_cont L _) (trc_cont L _), cfc_id' ℝ L hAs]
    rw [e1, hR, ← cfc_mul _ _ L (trc_cont L _) (trc_cont L _),
      ← cfc_smul (w ^ 2) _ L (trc_cont L _), ← cfc_add _ _ _ (trc_cont L _) (trc_cont L _),
      ← cfc_one ℝ L hAs]
    refine cfc_congr fun t _ => ?_
    have : t ^ 2 + w ^ 2 ≠ 0 := by positivity
    simp only [smul_eq_mul, Pi.one_apply]
    field_simp
  have hmul : ∀ M N : Matrix (Site l) (Site l) ℝ,
      (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have hherm : ∀ {M : Matrix (Site l) (Site l) ℝ}, M.IsHermitian →
      (M.map Complex.ofReal)ᴴ = M.map Complex.ofReal := fun {M} hM => by
    ext a b
    have := hM.apply a b
    rw [star_trivial] at this
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, this, Complex.star_def,
      Complex.conj_ofReal]
  have hRh : R.IsHermitian := cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ L
  have hcC : L.map Complex.ofReal * R.map Complex.ofReal =
      R.map Complex.ofReal * L.map Complex.ofReal := by rw [← hmul, ← hmul, hcomm]
  have hiC : L.map Complex.ofReal * L.map Complex.ofReal * R.map Complex.ofReal +
      ((w : ℂ) ^ 2) • R.map Complex.ofReal = 1 := by
    have := congrArg (fun M : Matrix (Site l) (Site l) ℝ => M.map Complex.ofReal) hinv
    rw [← hmul, ← hmul]
    ext a b
    have := congrFun (congrFun this a) b
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hC : passiveC d.C w = L.map Complex.ofReal * R.map Complex.ofReal +
      (Complex.I * w) • R.map Complex.ofReal := by
    rw [passiveC, hroot]
    refine Matrix.inv_eq_right_inv ?_
    have e : L.map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) -
        (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 = L.map Complex.ofReal - (Complex.I * w) • 1 := by
      rw [sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [e]
    refine Eq.trans ?_ hiC
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      smul_sub, smul_smul,
      Matrix.mul_assoc]
    have hI : Complex.I * (w : ℂ) * (Complex.I * w) = -((w : ℂ) ^ 2) := by
      linear_combination (w : ℂ) ^ 2 * Complex.I_mul_I
    rw [hI, neg_smul]
    abel
  rw [passiveN, hC, hp, conjTranspose_add, conjTranspose_mul, conjTranspose_smul, hherm hA,
    hherm hRh, ← hcC, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
    add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- The dyadic domination (15.6) [co:dyad] at `p = .98` with finitely many scales:
`|C|^{.98} ⪯ 2·2^{1.98}Σ_{k<n}2^{.02k}N_{2^k}`. -/
private theorem trc_dyad (L : Matrix (Site l) (Site l) ℝ) : ∃ n : ℕ,
    ((∑ k ∈ Finset.range n, (2 * 2 ^ (1.98 : ℝ) * (2 : ℝ) ^ ((0.02 : ℝ) * k)) •
      passive (2 ^ k) L) - dpow 0.98 L).PosSemidef := by
  set g : ℝ → ℕ → ℝ := fun t k => (2 : ℝ) ^ ((2 - (0.98 : ℝ)) * k) / (t ^ 2 + 4 ^ k) with hg
  have hev : ∀ t ∈ spectrum ℝ L, ∀ᶠ n : ℕ in Filter.atTop,
      (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) ≤
        2 * 2 ^ (1.98 : ℝ) * ∑ k ∈ Finset.range n, g t k := fun t _ => by
    obtain ⟨h1, h2, -⟩ := dyad_scalar (p := 0.98) (by norm_num) (by norm_num) t
    have hf : 0 < (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) := by positivity
    have h3 : (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) ≤ 2 ^ (1.98 : ℝ) * ∑' k, g t k := by
      rw [show (-((0.98 : ℝ) + 1)) = -(1.98 : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        inv_mul_le_iff₀ (by positivity)] at h2
      exact h2
    have h4 : (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2) < 2 * 2 ^ (1.98 : ℝ) * ∑' k, g t k := by linarith
    have h5 := (h1.hasSum.tendsto_sum_nat).const_mul (2 * 2 ^ (1.98 : ℝ))
    exact (h5.eventually (lt_mem_nhds h4)).mono fun n hn => hn.le
  obtain ⟨n, hn⟩ := ((Matrix.finite_real_spectrum (A := L)).eventually_all.2 hev).exists
  refine ⟨n, ?_⟩
  have e : ∑ k ∈ Finset.range n, (2 * 2 ^ (1.98 : ℝ) * (2 : ℝ) ^ ((0.02 : ℝ) * k)) •
      passive (2 ^ k) L = cfc (fun t : ℝ => ∑ k ∈ Finset.range n,
        (2 * 2 ^ (1.98 : ℝ) * (2 : ℝ) ^ ((0.02 : ℝ) * k)) * (2 ^ k / (t ^ 2 + (2 ^ k) ^ 2))) L := by
    have h := cfc_sum (fun k : ℕ => fun t : ℝ =>
      (2 * 2 ^ (1.98 : ℝ) * (2 : ℝ) ^ ((0.02 : ℝ) * k)) * (2 ^ k / (t ^ 2 + (2 ^ k) ^ 2))) L
      (Finset.range n) fun k _ => trc_cont L _
    rw [Finset.sum_fn] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [passive, ← cfc_smul _ _ L (trc_cont L _)]
    simp only [smul_eq_mul]
  rw [e, dpow]
  refine trc_diag_mono L fun t ht => (hn t ht).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (2 : ℝ) ^ ((2 - (0.98 : ℝ)) * k) = 2 ^ ((0.02 : ℝ) * k) * 2 ^ k := by
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_add two_pos]
    congr 1
    ring
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hg]
  simp only
  rw [h2, h4]
  ring

/-- The set bound of `𝔇 = |C|^{.98}` (§21.4): `𝒩_S(𝔇)² ≤ (2·2^{1.98}/(1 − 2^{−.02}))²C₁ρ^θ`, by the
dyadic sum `Σ_k 2^{(.02−.04)k}`. -/
private theorem trc_set (d : RespData l) {𝔪 C₁ : ℝ} (h𝔪 : 1 ≤ 𝔪) (hC₁ : 0 < C₁) (hm : 0 < d.m)
    (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hT : TrSets d 𝔪 C₁) (S : Finset (Site l)) :
    setSemiSq d S S ((dpow 0.98 (realL d)).map Complex.ofReal) ≤
      (2 * 2 ^ (1.98 : ℝ) * (1 - 2 ^ (-(0.02 : ℝ)))⁻¹) ^ 2 * C₁ *
        trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ) := by
  have hA : (realL d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  obtain ⟨n, hn⟩ := trc_dyad (realL d)
  set L := realL d with hLd
  set r := trRho 𝔪 (∑ x ∈ S, d.mass x) with hr
  have hr0 : 0 ≤ r := (Real.rpow_nonneg (by linarith) _).trans (trRho_floor h𝔪).1
  set c : ℝ := 2 * 2 ^ (1.98 : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set q : ℝ := 2 ^ (-(0.02 : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hD0 : (dpow 0.98 L).PosSemidef := by
    have h := trc_diag_mono L (f := fun _ => 0)
      (g := fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2)) fun t _ => by positivity
    rwa [cfc_const_zero, sub_zero] at h
  set F : ℕ → Matrix (Site l) (Site l) ℂ := fun k =>
    ((c * (2 : ℝ) ^ ((0.02 : ℝ) * k) : ℝ) : ℂ) • passiveN d.C (2 ^ k) with hF
  have hsub : ((∑ k ∈ Finset.range n, (c * (2 : ℝ) ^ ((0.02 : ℝ) * k)) • passive (2 ^ k) L) -
      dpow 0.98 L).map Complex.ofReal =
      (∑ k ∈ Finset.range n, F k) - (dpow 0.98 L).map Complex.ofReal := by
    ext a b
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, hF]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trc_passive d hroot hL (by positivity : (0 : ℝ) < 2 ^ k), Matrix.map_apply]
  have h1 := setSemiSq_mono_pos d hm hβ hy S (trc_psd_map hD0)
    (by rw [← hsub]; exact trc_psd_map hn)
  have hterm : ∀ k : ℕ, Real.sqrt (setSemiSq d S S (F k)) ≤
      c * Real.sqrt (C₁ * r ^ (0.14 : ℝ)) * q ^ k := fun k => by
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h := hT S (2 ^ k) h2k
    have ha : 0 ≤ c * (2 : ℝ) ^ ((0.02 : ℝ) * k) := by positivity
    rw [hF]
    simp only
    rw [trc_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
    have hs : Real.sqrt (setSemiSq d S S (passiveN d.C (2 ^ k))) ≤
        2 ^ (-(0.04 : ℝ) * k) * Real.sqrt (C₁ * r ^ (0.14 : ℝ)) := by
      refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
      have e : C₁ * ((2 : ℝ) ^ k) ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) =
          (2 ^ (-(0.04 : ℝ) * k)) ^ 2 * (C₁ * r ^ (0.14 : ℝ)) := by
        have : ((2 : ℝ) ^ k) ^ (-(0.08 : ℝ)) = (2 ^ (-(0.04 : ℝ) * k)) ^ 2 := by
          rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_mul_natCast two_pos.le]
          congr 1
          push_cast
          ring
        rw [this]
        ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    refine (mul_le_mul_of_nonneg_left hs ha).trans (le_of_eq ?_)
    have : q ^ k = 2 ^ ((0.02 : ℝ) * k) * 2 ^ (-(0.04 : ℝ) * k) := by
      rw [hq, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [this]
    ring
  have h2 : Real.sqrt (setSemiSq d S S (∑ k ∈ Finset.range n, F k)) ≤
      c * (1 - q)⁻¹ * Real.sqrt (C₁ * r ^ (0.14 : ℝ)) := by
    refine (trc_sum d hm hβ hy S F n).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
    rw [← Finset.mul_sum]
    have h3 : ∑ k ∈ Finset.range n, q ^ k ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq0 hq1]
      exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun k _ => by positivity
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
  have hq2 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
  refine h1.trans ((Real.sqrt_le_left (by positivity)).1 h2 |>.trans (le_of_eq ?_))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-! ### The cell block -/

/-- The cell block is the compression by the coordinate projection of the cell. -/
private theorem trc_block {κ : Type*} (cell : Site l → κ) (i : κ) :
    ∃ P : Matrix (Site l) (Site l) ℝ, Pᵀ = P ∧ P * P = P ∧
      (∀ X, cellBlock cell i X = P * X * P) ∧
      ∀ (X : Matrix (Site l) (Site l) ℝ) x, (P * X * P) x x = X x x ∨ (P * X * P) x x = 0 := by
  classical
  have hent : ∀ (X : Matrix (Site l) (Site l) ℝ) x z,
      (diagonal (fun x => if cell x = i then (1 : ℝ) else 0) * X *
        diagonal (fun x => if cell x = i then (1 : ℝ) else 0)) x z =
      if cell x = i ∧ cell z = i then X x z else 0 := fun X x z => by
    rw [mul_diagonal, diagonal_mul]
    by_cases h1 : cell x = i <;> by_cases h2 : cell z = i <;> simp [h1, h2]
  refine ⟨diagonal fun x => if cell x = i then 1 else 0, diagonal_transpose _, ?_, fun X => ?_,
    fun X x => ?_⟩
  · rw [diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  · ext x z
    rw [hent]
    simp [cellBlock]
  · rw [hent]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `𝔇 = |C|^{.98}` is positive semidefinite. -/
private theorem trc_dpow_psd {L : Matrix (Site l) (Site l) ℝ} (p : ℝ) : (dpow p L).PosSemidef := by
  have h := trc_diag_mono L (f := fun _ => 0)
    (g := fun t : ℝ => (1 + t ^ 2) ^ (-p / 2)) fun t _ => by positivity
  rwa [cfc_const_zero, sub_zero] at h

/-- `𝔇_I` is positive semidefinite. -/
private theorem trc_block_psd {κ : Type*} (cell : Site l → κ) (i : κ)
    {X : Matrix (Site l) (Site l) ℝ} (hX : X.PosSemidef) : (cellBlock cell i X).PosSemidef := by
  obtain ⟨P, hP, -, hb, -⟩ := trc_block cell i
  have h := hX.mul_mul_conjTranspose_same P
  rwa [conjTranspose_eq_transpose_of_trivial, hP, ← hb] at h

/-- The diagonal bound (§21.4): `(𝔇_I^{1.05})_{xx} ≤ 2^{2.029}(1 − 2^{−.029})⁻¹C_PKc_x`. -/
private theorem trc_diag (d : RespData l) {CP : ℝ} (hCP : 0 < CP) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm)
    (hN : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP)
    {κ : Type*} (cell : Site l → κ) (i : κ) (x : Site l) :
    cfc (fun t : ℝ => t ^ (1.05 : ℝ)) (cellBlock cell i (dpow 0.98 (realL d))) x x ≤
      2 ^ ((1.029 : ℝ) + 1) / (1 - 2 ^ (1 - (1.029 : ℝ))) * CP * (d.m * d.mass x) := by
  have hA : (realL d).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  obtain ⟨P, hP, hPP, hb, hd⟩ := trc_block cell i
  have h1 := trc_compress_diag (trc_dpow_psd (L := realL d) 0.98) hP hPP (s := 0.05)
    (by norm_num) (by norm_num) x
  rw [show (1 : ℝ) + 0.05 = 1.05 by norm_num] at h1
  have e : cfc (fun t : ℝ => t ^ (1.05 : ℝ)) (dpow 0.98 (realL d)) = dpow 1.029 (realL d) := by
    rw [dpow, dpow, ← cfc_comp' (fun t : ℝ => t ^ (1.05 : ℝ))
      (fun t : ℝ => (1 + t ^ 2) ^ (-(0.98 : ℝ) / 2)) (realL d)
      ((Matrix.finite_real_spectrum.image _).continuousOn _) (trc_cont _ _)
      (show IsSelfAdjoint (realL d) from hA)]
    refine cfc_congr fun t _ => ?_
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have h2 : dpow 1.029 (realL d) x x ≤
      2 ^ ((1.029 : ℝ) + 1) / (1 - 2 ^ (1 - (1.029 : ℝ))) * CP * (d.m * d.mass x) := by
    refine diag_le (w := fun x => d.m * d.mass x) (by norm_num) (by norm_num) hL
      (fun k x => ?_) x
    have h := hN (2 ^ k) (one_le_pow₀ (by norm_num)) x
    rw [trc_passive d hroot hL (by positivity : (0 : ℝ) < 2 ^ k), Matrix.map_apply,
      Complex.ofReal_re, div_le_iff₀ (mul_pos hm (hc x))] at h
    exact h
  have hq : (2 : ℝ) ^ (1 - (1.029 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h0 : 0 ≤ 2 ^ ((1.029 : ℝ) + 1) / (1 - 2 ^ (1 - (1.029 : ℝ))) * CP * (d.m * d.mass x) :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by linarith)) hCP.le)
      (mul_pos hm (hc x)).le
  rw [hb]
  refine h1.trans ?_
  rw [e]
  rcases hd (dpow 1.029 (realL d)) x with h | h <;> rw [h]
  exacts [h2, h0]

/-- The masses of a state with `K, β, y > 0` are positive. -/
private theorem trc_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-! ### The compression of the dyadic weight -/


/-- The set bound and the diagonal bound of `𝔇_I = (|C|^{.98})_I` (§21.4): `𝒩_S(𝔇_I)² ≤ Cρ^θ` and
`(𝔇_I^{1.05})_{xx} ≤ CKc_x`. -/
theorem tr_dyad_set (C₁ CP : ℝ) (hC₁ : 0 < C₁) (hCP : 0 < CP) : ∃ C : ℝ, 0 < C ∧
    ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → ∀ (l : ℕ) [NeZero l] (d : RespData l) (κc : Type) (cell : Site l → κc)
      (i : κc), 0 < d.m → 0 < d.β → (∀ x, 0 < d.y x) →
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
    (realL d).IsSymm → TrSets d 𝔪 C₁ →
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) →
    let DI := cellBlock cell i (dpow 0.98 (realL d))
    (∀ S : Finset (Site l), setSemiSq d S S (DI.map Complex.ofReal) ≤
      C * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)) ∧
    ∀ x, cfc (fun t : ℝ => t ^ (1.05 : ℝ)) DI x x ≤ C * (d.m * d.mass x) := by
  have hq1 : (2 : ℝ) ^ (-(0.02 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hq2 : (2 : ℝ) ^ (1 - (1.029 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set A₁ : ℝ := (2 * 2 ^ (1.98 : ℝ) * (1 - 2 ^ (-(0.02 : ℝ)))⁻¹) ^ 2 * C₁ with hA₁
  set A₂ : ℝ := 2 ^ ((1.029 : ℝ) + 1) / (1 - 2 ^ (1 - (1.029 : ℝ))) * CP with hA₂
  have hA₁0 : 0 < A₁ := by
    have := inv_pos.2 (sub_pos.2 hq1)
    positivity
  have hA₂0 : 0 < A₂ := mul_pos (div_pos (by positivity) (by linarith)) hCP
  refine ⟨A₁ + A₂, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ d κc cell i hm hβ hy hroot hL hT hN DI
  have hc := trc_mass d hm hβ hy
  refine ⟨fun S => ?_, fun x => ?_⟩
  · have hr : 0 ≤ trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ) :=
      Real.rpow_nonneg ((Real.rpow_nonneg (by linarith) _).trans (trRho_floor h𝔪).1) _
    have h1 : setSemiSq d S S (DI.map Complex.ofReal) ≤
        setSemiSq d S S ((dpow 0.98 (realL d)).map Complex.ofReal) := by
      refine setSemiSq_mono_entry d hm hβ hy S S fun x z => ?_
      simp only [DI, cellBlock, Matrix.map_apply, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · simp
    refine h1.trans ((trc_set d h𝔪 hC₁ hm hβ hy hroot hL hT S).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hr
  · refine (trc_diag d hCP hm hc hroot hL hN cell i x).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos hm (hc x)).le

/-- (21.11) [tr:compress]: `𝒩_S(Z_I)² ≤ Cρ(c(S))^γ` with `γ = 63/950`, `Z_I = 𝔇_I^{3/4}`. -/
theorem tr_compress (C₁ CP : ℝ) (hC₁ : 0 < C₁) (hCP : 0 < CP) : ∃ C : ℝ, 0 < C ∧
    ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → ∀ (l : ℕ) [NeZero l] (d : RespData l) (κc : Type) (cell : Site l → κc)
      (i : κc), 0 < d.m → 0 < d.β → (∀ x, 0 < d.y x) →
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
    (realL d).IsSymm → TrSets d 𝔪 C₁ →
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) →
    ∀ S : Finset (Site l), setSemiSq d S S ((cellZ d cell i).map Complex.ofReal) ≤
      C * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (63 / 950 : ℝ) := by
  obtain ⟨C, hC, hD⟩ := tr_dyad_set C₁ CP hC₁ hCP
  refine ⟨4 * C, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ d κc cell i hm hβ hy hroot hL hT hN S
  obtain ⟨h1, h2⟩ := hD 𝔪 h𝔪 l d κc cell i hm hβ hy hroot hL hT hN
  have hc := trc_mass d hm hβ hy
  set B := cellBlock cell i (dpow 0.98 (realL d)) with hB
  have hBp : B.PosSemidef := trc_block_psd cell i (trc_dpow_psd 0.98)
  have hBs : IsSelfAdjoint B := hBp.isHermitian
  have hsp : ∀ t ∈ spectrum ℝ B, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hBp.nonneg ht
  set r := trRho 𝔪 (∑ x ∈ S, d.mass x) with hr
  have hr0 : 0 < r := (Real.rpow_pos_of_pos (by linarith) _).trans_le (trRho_floor h𝔪).1
  -- the spectral value of the split
  set u : ℝ := r ^ (0.14 / 0.95 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hr0 _
  set fh : ℝ → ℝ := fun t => if u < t then t ^ (3 / 4 : ℝ) else 0 with hfh
  set fl : ℝ → ℝ := fun t => if u < t then 0 else t ^ (3 / 4 : ℝ) with hfl
  have hZ : cellZ d cell i = cfc fh B + cfc fl B := by
    rw [cellZ, ← cfc_add _ _ _ (trc_cont B _) (trc_cont B _)]
    refine cfc_congr fun t _ => ?_
    simp only [hfh, hfl]
    split_ifs <;> simp
  -- the upper part
  have hhi : setSemiSq d S S ((cfc fh B).map Complex.ofReal) ≤ C * r ^ (63 / 950 : ℝ) := by
    have hp0 : (cfc fh B).PosSemidef := by
      have h := trc_diag_mono B (f := fun _ => 0) (g := fh) fun t ht => by
        have := hsp t ht
        simp only [hfh]
        split_ifs <;> positivity
      rwa [cfc_const_zero, sub_zero] at h
    have hle : (u ^ (-(1 / 4) : ℝ) • B - cfc fh B).PosSemidef := by
      have h := trc_diag_mono B (f := fh) (g := fun t => u ^ (-(1 / 4) : ℝ) • t) fun t ht => by
        have ht0 := hsp t ht
        simp only [hfh, smul_eq_mul]
        split_ifs with hut
        · have h3 : t ^ (3 / 4 : ℝ) = t ^ (-(1 / 4) : ℝ) * t := by
            rw [← Real.rpow_add_one (hu0.trans hut).ne']
            norm_num
          rw [h3]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hu0 hut.le (by norm_num)) ht0
        · positivity
      rwa [cfc_smul _ _ B (trc_cont B _), cfc_id' ℝ B hBs] at h
    have e : (u ^ (-(1 / 4) : ℝ) • B - cfc fh B).map Complex.ofReal =
        ((u ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) • B.map Complex.ofReal -
          (cfc fh B).map Complex.ofReal := by
      ext a b
      simp
    refine (setSemiSq_mono_pos d hm hβ hy S (trc_psd_map hp0)
      (by rw [← e]; exact trc_psd_map hle)).trans ?_
    rw [trc_smul]
    refine (mul_le_mul_of_nonneg_left (h1 S) (sq_nonneg _)).trans (le_of_eq ?_)
    have e2 : (u ^ (-(1 / 4) : ℝ)) ^ 2 * r ^ (0.14 : ℝ) = r ^ (63 / 950 : ℝ) := by
      rw [hu, ← Real.rpow_mul hr0.le, ← Real.rpow_mul_natCast hr0.le, ← Real.rpow_add hr0]
      norm_num
    rw [← e2]
    ring
  -- the lower part
  have hlo : setSemiSq d S S ((cfc fl B).map Complex.ofReal) ≤ C * r ^ (63 / 950 : ℝ) := by
    have hh : (cfc fl B).IsHermitian := cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ B
    have hsym : ∀ x z, cfc fl B x z = cfc fl B z x := fun x z => by
      simpa using (hh.apply x z).symm
    have e2 : u ^ (0.45 : ℝ) = r ^ (63 / 950 : ℝ) := by
      rw [hu, ← Real.rpow_mul hr0.le]
      norm_num
    refine trc_row d hm hc S hsym (by positivity) fun x => ?_
    have e1 : ∑ z, cfc fl B x z ^ 2 = cfc (fun t => fl t * fl t) B x x := by
      rw [cfc_mul _ _ B (trc_cont B _) (trc_cont B _), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun z _ => by rw [hsym z x, sq]
    have h3 := trc_diag_mono B (f := fun t => fl t * fl t)
      (g := fun t => u ^ (0.45 : ℝ) • t ^ (1.05 : ℝ)) fun t ht => by
        have ht0 := hsp t ht
        simp only [hfl, smul_eq_mul]
        split_ifs with hut
        · rw [mul_zero]
          positivity
        · have h4 : t ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t ^ (0.45 : ℝ) * t ^ (1.05 : ℝ) := by
            rw [← Real.rpow_add' ht0 (by norm_num), ← Real.rpow_add' ht0 (by norm_num)]
            norm_num
          rw [h4]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow ht0 (not_lt.1 hut) (by norm_num)) (by positivity)
    have h5 := h3.diag_nonneg (i := x)
    rw [cfc_smul _ _ B (trc_cont B _), Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      sub_nonneg, e2] at h5
    rw [e1]
    refine h5.trans ((mul_le_mul_of_nonneg_left (h2 x) (by positivity)).trans (le_of_eq ?_))
    ring
  have hadd := setSemiSq_add d hm hβ hy S S ((cfc fh B).map Complex.ofReal)
    ((cfc fl B).map Complex.ofReal)
  have hmap : (cellZ d cell i).map Complex.ofReal =
      (cfc fh B).map Complex.ofReal + (cfc fl B).map Complex.ofReal := by
    rw [hZ]
    ext a b
    simp
  rw [hmap]
  have hG : 0 ≤ C * r ^ (63 / 950 : ℝ) := by positivity
  have h6 := hadd.trans (add_le_add (Real.sqrt_le_sqrt hhi) (Real.sqrt_le_sqrt hlo))
  refine ((Real.sqrt_le_left (by positivity)).1 h6).trans (le_of_eq ?_)
  rw [← two_mul, mul_pow, Real.sq_sqrt hG]
  ring

end Anderson2D.PathWarm
