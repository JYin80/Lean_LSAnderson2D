module

public import AndersonEdge.Hybrid.Phi
public import AndersonEdge.Response.Objects
public import Anderson2D.TwoGauss.Bordered
public import Anderson2D.TwoGauss.Extrapolation

/-!
# The centered determinant of a small and a finite trace part

The size `‖M‖_HS + ∑_j|M_jj|` of (38.5) [eq:L31] and (38.6) [eq:L32], and the first half of §38.4
[sub:growth-4] for arbitrary matrices: the splitting at the singular value `1/16`, the bound of
`log|det(I + A)|` by the trace and the Hilbert–Schmidt norm, and (38.7) [eq:L33] at every order. The
number of labels does not occur in any bound.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Growth Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge

/-- The absolute diagonal sum `∑_j|M_jj|` of (38.4) [eq:L30] and (38.6) [eq:L32]. -/
def diagSum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ := ∑ i, ‖M i i‖

/-- `‖M‖_HS + ∑_j|M_jj|`, the size of an error in (38.5) [eq:L31] and (38.6) [eq:L32]. -/
def errSize {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ := √(hsSq M) + diagSum M

variable {N : ℕ}

/-- The hypotheses of (38.7) [eq:L33] at the first observation: (38.4) [eq:L30] for `Z − g[w]` with
the bound `X`, nonnegative weights, `‖g[w]‖ ≤ 1/32` and `‖g[w]‖²_HS ≤ X`. -/
structure CenStart (w : Fin N → ℝ) (g X : ℝ) (Z : Matrix (Fin N) (Fin N) ℂ) : Prop where
  /-- The bound is at least one. -/
  one_le : 1 ≤ X
  /-- The weights are nonnegative. -/
  nonneg : ∀ j, 0 ≤ w j
  /-- `Φ(Z − g[w]) ≤ X`. -/
  trace : smoothTrace (Z - rdiag fun j => g * w j) ≤ X
  /-- `∑_j|(Z − g[w])_jj| ≤ X`. -/
  diag : diagSum (Z - rdiag fun j => g * w j) ≤ X
  /-- `‖g[w]‖ ≤ 1/32`. -/
  scalar : ∀ j, |g| * w j ≤ 1 / 32
  /-- `‖g[w]‖²_HS ≤ X`. -/
  scalar_sq : g ^ 2 * ∑ j, w j ^ 2 ≤ X

/-! ### Singular values and the Hilbert–Schmidt norm, for §38.4 [sub:growth-4] -/

/-- A singular value is nonnegative. -/
private theorem sv_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) : 0 ≤ sv M i :=
  LinearMap.singularValues_nonneg _ _

/-- The singular values decrease. -/
private theorem sv_anti {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {i j : ℕ} (h : i ≤ j) :
    sv M j ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_antitone h

/-- The singular values beyond the number of columns vanish. -/
private theorem sv_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {i : ℕ} (h : n ≤ i) :
    sv M i = 0 :=
  (Matrix.toEuclideanLin M).singularValues_of_finrank_le (by rwa [finrank_euclideanSpace_fin])

open scoped Matrix.Norms.L2Operator in
/-- `‖1‖ ≤ 1` for the operator norm, in every dimension. -/
private theorem norm_one_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

open scoped Matrix.Norms.L2Operator in
/-- A matrix with orthonormal columns has norm at most one. -/
private theorem norm_isometry_le {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  nlinarith [norm_one_le n, norm_nonneg U]

open scoped Matrix.Norms.L2Operator in
/-- A diagonal matrix with entries of modulus at most `c` has norm at most `c`. -/
private theorem norm_diagonal_le (v : Fin N → ℂ) {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ ≤ c) :
    ‖diagonal v‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 hv

/-- `tr(A*A)` is the squared Hilbert–Schmidt norm. -/
private theorem trace_gram {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (Aᴴ * A).trace = ((hsSq A : ℝ) : ℂ) := by
  unfold hsSq
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- A unitary factor on the right does not change the Hilbert–Schmidt norm. -/
private theorem hsSq_mul_right {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (V : Matrix κ κ ℂ) (hV : V * Vᴴ = 1) : hsSq (A * V) = hsSq A := by
  apply Complex.ofReal_injective
  rw [← trace_gram, ← trace_gram, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- A singular value frame: a unitary `U` whose columns have orthogonal images under `M`, of
lengths the singular values of `M`. -/
private theorem exists_frame (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (M * U)ᴴ * (M * U) = diagonal fun i : Fin N => ((sv M i ^ 2 : ℝ) : ℂ) := by
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  have hS := (Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis hn with hb
  set U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k j => b j k with hU
  have hgram : ∀ (x y : Fin N → EuclideanSpace ℂ (Fin N)) (i j : Fin N),
      ((Matrix.of fun k j => x j k)ᴴ * (Matrix.of fun k j => y j k) :
        Matrix (Fin N) (Fin N) ℂ) i j = inner ℂ (x i) (y j) := fun x y i j => by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, of_apply, of_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have h1 : Uᴴ * U = 1 := by
    ext i j
    rw [hU, hgram (fun j => b j) (fun j => b j), b.inner_eq_ite, Matrix.one_apply]
  have hcol : M * U = Matrix.of fun k j => Matrix.toEuclideanLin M (b j) k := by
    ext k j
    simp [hU, Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]
  refine ⟨U, h1, mul_eq_one_comm.mp h1, ?_⟩
  ext i j
  rw [hcol, hgram (fun j => Matrix.toEuclideanLin M (b j))
    (fun j => Matrix.toEuclideanLin M (b j)), ← LinearMap.adjoint_inner_right,
    ← LinearMap.comp_apply, hb, hS.apply_eigenvectorBasis hn, inner_smul_right, ← hb,
    b.inner_eq_ite, diagonal_apply]
  split_ifs with h
  · subst h
    rw [mul_one, sv, (Matrix.toEuclideanLin M).sq_singularValues_fin hn]
    norm_cast
  · rw [mul_zero]

/-- The squared Hilbert–Schmidt norm is the sum of the squared singular values. -/
private theorem hsSq_eq_sum_sv (M : Matrix (Fin N) (Fin N) ℂ) :
    hsSq M = ∑ i : Fin N, sv M i ^ 2 := by
  obtain ⟨U, -, hU, hW⟩ := exists_frame M
  apply Complex.ofReal_injective
  rw [← hsSq_mul_right M U hU, ← trace_gram, hW, trace_diagonal, Complex.ofReal_sum]

open scoped Matrix.Norms.L2Operator in
/-- The operator norm is at most the Hilbert–Schmidt norm. -/
private theorem norm_le_sqrt_hsSq (M : Matrix (Fin N) (Fin N) ℂ) : ‖M‖ ≤ √(hsSq M) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim M 0, norm_zero]
    exact Real.sqrt_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  rw [← sv_zero_eq_norm, hsSq_eq_sum_sv]
  exact Finset.single_le_sum (f := fun i : Fin N => sv M i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ ⟨0, hN⟩)

/-- The Hilbert–Schmidt norm is the Euclidean norm of the family of entries. -/
private theorem sqrt_hsSq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    √(hsSq A) =
      ‖(WithLp.toLp 2 (fun p : ι × κ => A p.1 p.2) : EuclideanSpace ℂ (ι × κ))‖ := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp only [hsSq]

/-! ### The size of an entry matrix and of an error -/

open scoped Matrix.Norms.L2Operator in
/-- The norm of `Z = W^{1/2}CW^{1/2}` before (38.8) [eq:L34]: at most `B∑w_j` when the entries of
`C` are at most `B`. -/
theorem weightA_norm {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) {C : Matrix (Fin N) (Fin N) ℂ} {B : ℝ}
    (hB : ∀ i j, ‖C i j‖ ≤ B) (h0 : 0 ≤ B) :
    ‖weightA w C‖ ≤ B * ∑ j, w j ∧ diagSum (weightA w C) ≤ B * ∑ j, w j := by
  have hent : ∀ i j, ‖weightA w C i j‖ = √(w i) * ‖C i j‖ * √(w j) := fun i j => by
    simp only [weightA, rdiag, mul_diagonal, diagonal_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hS : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
  constructor
  · refine (norm_le_sqrt_hsSq _).trans ?_
    rw [Real.sqrt_le_left (mul_nonneg h0 hS)]
    unfold hsSq
    calc ∑ i, ∑ j, ‖weightA w C i j‖ ^ 2 ≤ ∑ i, ∑ j, B ^ 2 * (w i * w j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have e : (√(w i) * ‖C i j‖ * √(w j)) ^ 2 = ‖C i j‖ ^ 2 * (w i * w j) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)]
            ring
          rw [hent, e]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB i j) 2)
            (mul_nonneg (hw i) (hw j))
      _ = (B * ∑ j, w j) ^ 2 := by
          rw [mul_pow, sq (∑ j, w j), Finset.sum_mul_sum]
          simp only [Finset.mul_sum]
  · unfold diagSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : √(w i) * ‖C i i‖ * √(w i) = ‖C i i‖ * w i := by
      rw [mul_comm (√(w i)), mul_assoc, Real.mul_self_sqrt (hw i)]
    rw [hent, e]
    exact mul_le_mul_of_nonneg_right (hB i i) (hw i)

/-- The size of an error is subadditive and decreases under restriction to a set of labels, after
(38.6) [eq:L32]. -/
theorem errSize_rules {ι κ : Type*} [Fintype ι] [Fintype κ] (M M' : Matrix ι ι ℂ) (f : κ ↪ ι) :
    0 ≤ errSize M ∧ errSize (M + M') ≤ errSize M + errSize M' ∧
      errSize (M.submatrix f f) ≤ errSize M := by
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_, ?_⟩
  · have hhs : √(hsSq (M + M')) ≤ √(hsSq M) + √(hsSq M') := by
      have e : (WithLp.toLp 2 (fun p : ι × ι => (M + M') p.1 p.2) : EuclideanSpace ℂ (ι × ι)) =
          WithLp.toLp 2 (fun p : ι × ι => M p.1 p.2) +
            WithLp.toLp 2 (fun p : ι × ι => M' p.1 p.2) := by
        ext p
        simp
      rw [sqrt_hsSq_eq, sqrt_hsSq_eq, sqrt_hsSq_eq, e]
      exact norm_add_le _ _
    have hdg : diagSum (M + M') ≤ diagSum M + diagSum M' := by
      unfold diagSum
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => norm_add_le _ _
    unfold errSize
    linarith
  · have hsub : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → ∑ x, a (f x) ≤ ∑ i, a i := fun a ha => by
      rw [← Finset.sum_map Finset.univ f a]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ha i
    have hhs : hsSq (M.submatrix f f) ≤ hsSq M := by
      unfold hsSq
      simp only [submatrix_apply]
      exact (Finset.sum_le_sum fun x _ => hsub (fun i => ‖M (f x) i‖ ^ 2)
        fun _ => sq_nonneg _).trans (hsub (fun x => ∑ i, ‖M x i‖ ^ 2)
          fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hdg : diagSum (M.submatrix f f) ≤ diagSum M :=
      hsub (fun i => ‖M i i‖) fun _ => norm_nonneg _
    exact add_le_add (Real.sqrt_le_sqrt hhs) hdg

/-! ### The splitting at `1/16`, §38.4 [sub:growth-4] -/

/-- `x ≤ 33(√(1 + x²) − 1)` above `1/16`. -/
private theorem le_slope_high {s : ℝ} (hs : 1 / 16 < s) : s ≤ 33 * (√(1 + s ^ 2) - 1) := by
  have h : (s + 33) / 33 ≤ √(1 + s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- `x² ≤ 3(√(1 + x²) − 1)` for `0 ≤ x ≤ 1/16`. -/
private theorem sq_le_slope_low {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1 / 16) :
    s ^ 2 ≤ 3 * (√(1 + s ^ 2) - 1) := by
  have h3 : s ^ 2 ≤ 3 := by nlinarith
  have h : (s ^ 2 + 3) / 3 ≤ √(1 + s ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg s)])
  linarith

open scoped Matrix.Norms.L2Operator in
/-- The splitting before (38.7) [eq:L33]: `Z = B + L₁` at the singular value `1/16`, with
`‖B‖ ≤ 1/16`, `‖B‖²_HS ≤ 3Φ(Z)` and `‖L₁‖_tr ≤ 33Φ(Z)`. -/
theorem trace_split (Z : Matrix (Fin N) (Fin N) ℂ) : ∃ B L₁ : Matrix (Fin N) (Fin N) ℂ,
    Z = B + L₁ ∧ ‖B‖ ≤ 1 / 16 ∧ hsSq B ≤ 3 * smoothTrace Z ∧ trNorm L₁ ≤ 33 * smoothTrace Z := by
  obtain ⟨U, hU', hU, hW⟩ := exists_frame Z
  set p : Fin N → ℝ := fun i => if 1 / 16 < sv Z i then 1 else 0 with hp
  set q : Fin N → ℝ := fun i => 1 - p i with hq
  set D : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun c => diagonal fun i => (c i : ℂ) with hD
  have hDmul : ∀ a b : Fin N → ℝ, D a * D b = D fun i => a i * b i := fun a b => by
    simp only [hD, diagonal_mul_diagonal, Complex.ofReal_mul]
  have hDh : ∀ a : Fin N → ℝ, (D a)ᴴ = D a := fun a => by
    simp only [hD, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => Complex.conj_ofReal _)
  have hgram : ∀ c : Fin N → ℝ,
      (Z * U * D c)ᴴ * (Z * U * D c) = D fun i => c i ^ 2 * sv Z i ^ 2 := fun c => by
    have e : (Z * U * D c)ᴴ * (Z * U * D c) = D c * ((Z * U)ᴴ * (Z * U)) * D c := by
      rw [conjTranspose_mul, hDh]
      simp only [Matrix.mul_assoc]
    have eW : (Z * U)ᴴ * (Z * U) = D fun i => sv Z i ^ 2 := hW
    rw [e, eW, hDmul, hDmul]
    exact congrArg D (funext fun i => by ring)
  have hhs : ∀ c : Fin N → ℝ, hsSq (Z * U * D c) = ∑ i, c i ^ 2 * sv Z i ^ 2 := fun c => by
    apply Complex.ofReal_injective
    rw [← trace_gram, hgram, Complex.ofReal_sum]
    exact trace_diagonal _
  set B : Matrix (Fin N) (Fin N) ℂ := Z * U * D q * Uᴴ with hB
  set L : Matrix (Fin N) (Fin N) ℂ := Z * U * D p * Uᴴ with hL
  have hsplit : Z = B + L := by
    have h1 : D q + D p = 1 := by
      simp only [hD, diagonal_add, ← diagonal_one]
      exact congrArg diagonal (funext fun i => by simp [hq])
    rw [hB, hL, ← Matrix.add_mul, ← Matrix.mul_add, h1, Matrix.mul_one, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  have hp01 : ∀ i, (p i = 1 ∧ 1 / 16 < sv Z i) ∨ (p i = 0 ∧ sv Z i ≤ 1 / 16) := fun i => by
    by_cases h : 1 / 16 < sv Z i
    · exact Or.inl ⟨ite_eq_left h, h⟩
    · exact Or.inr ⟨ite_eq_right h, not_lt.1 h⟩
  have hf0 : ∀ i : ℕ, 0 ≤ √(1 + sv Z i ^ 2) - 1 := fun i => by
    have : 1 ≤ √(1 + sv Z i ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg (sv Z i)])
    linarith
  have hPhi : smoothTrace Z = ∑ i : Fin N, (√(1 + sv Z i ^ 2) - 1) :=
    (Fin.sum_univ_eq_sum_range (fun i => √(1 + sv Z i ^ 2) - 1) N).symm
  have hUh : Uᴴ * Uᴴᴴ = 1 := by rwa [conjTranspose_conjTranspose]
  have hUn : ‖Uᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact norm_isometry_le U hU'
  refine ⟨B, L, hsplit, ?_, ?_, ?_⟩
  · have hWn : ‖Z * U * D q‖ ≤ 1 / 16 := by
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      rw [sq ‖Z * U * D q‖, ← l2_opNorm_conjTranspose_mul_self, hgram]
      refine norm_diagonal_le _ (by positivity) fun i => ?_
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rcases hp01 i with ⟨h, -⟩ | ⟨h, hs⟩
      · have e : q i = 0 := by simp [hq, h]
        rw [e]
        norm_num
      · have e : q i = 1 := by simp [hq, h]
        rw [e, one_pow, one_mul]
        exact pow_le_pow_left₀ (sv_nonneg _ _) hs 2
    rw [hB]
    refine (l2_opNorm_mul _ _).trans ?_
    exact (mul_le_mul hWn hUn (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  · rw [hB, hsSq_mul_right _ _ hUh, hhs, hPhi, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hp01 i with ⟨h, -⟩ | ⟨h, hs⟩
    · have e : q i = 0 := by simp [hq, h]
      rw [e]
      have := hf0 i
      linarith
    · have e : q i = 1 := by simp [hq, h]
      rw [e, one_pow, one_mul]
      exact sq_le_slope_low (sv_nonneg _ _) hs
  · set a : Fin N → ℝ := fun i => p i / √(sv Z i) with ha
    set b : Fin N → ℝ := fun i => √(sv Z i) * p i with hb
    have hab : ∀ i, a i * b i = p i ∧ a i ^ 2 * sv Z i ^ 2 = p i * sv Z i ∧
        b i ^ 2 = p i * sv Z i := fun i => by
      rcases hp01 i with ⟨h, hs⟩ | ⟨h, -⟩
      · have hs0 : 0 < sv Z i := lt_trans (by norm_num) hs
        have hr : 0 < √(sv Z i) := Real.sqrt_pos.2 hs0
        have hr2 : √(sv Z i) ^ 2 = sv Z i := Real.sq_sqrt hs0.le
        simp only [ha, hb, h]
        refine ⟨by field_simp, ?_, by rw [mul_one, one_mul, hr2]⟩
        rw [div_pow, hr2]
        field_simp
      · simp [ha, hb, h]
    have hfac : L = (Z * U * D a) * (D b * Uᴴ) := by
      have e : D a * D b = D p := by
        rw [hDmul]
        exact congrArg D (funext fun i => (hab i).1)
      rw [hL, ← e]
      simp only [Matrix.mul_assoc]
    set S := ∑ i : Fin N, p i * sv Z i with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by
      rcases hp01 i with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, sv_nonneg]
    have h1 : hsSq (Z * U * D a) = S := by
      rw [hhs]
      exact Finset.sum_congr rfl fun i _ => (hab i).2.1
    have h2 : hsSq (D b * Uᴴ) = S := by
      rw [hsSq_mul_right _ _ hUh]
      apply Complex.ofReal_injective
      rw [← trace_gram, hDh, hDmul, hS, Complex.ofReal_sum]
      refine (trace_diagonal _).trans (Finset.sum_congr rfl fun i _ => ?_)
      dsimp only
      rw [← sq, (hab i).2.2]
    have h3 : trNorm L ≤ √(hsSq (Z * U * D a)) * √(hsSq (D b * Uᴴ)) := by
      rw [hfac]
      exact trNorm_mul _ _
    rw [h1, h2, Real.mul_self_sqrt hS0] at h3
    refine h3.trans ?_
    rw [hPhi, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hp01 i with ⟨h, hs⟩ | ⟨h, -⟩
    · rw [h, one_mul]
      exact le_slope_high hs
    · rw [h, zero_mul]
      have := hf0 i
      linarith

/-! ### The determinant of a small perturbation of the identity, §38.4 [sub:growth-4] -/

/-- `log|det(I + A)| ≤ Re Tr A + ‖A‖²_HS/2`, by `log x ≤ x − 1` on the squared singular values,
before (38.7) [eq:L33]. -/
theorem det_trace_le (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖(1 + A).det‖ ≤ Real.exp (A.trace.re + hsSq A / 2) := by
  have hs : hsSq (1 + A) = N + 2 * A.trace.re + hsSq A := by
    have e : ((1 + A)ᴴ * (1 + A)).trace =
        (N : ℂ) + A.trace + star A.trace + (Aᴴ * A).trace := by
      rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, trace_add, trace_add, trace_add,
        trace_one, trace_conjTranspose, Fintype.card_fin]
      ring
    rw [trace_gram, trace_gram] at e
    have h := congrArg Complex.re e
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.star_def,
      Complex.conj_re] at h
    linarith
  have hle : ∀ i : ℕ, sv (1 + A) i ≤ Real.exp ((sv (1 + A) i ^ 2 - 1) / 2) := fun i => by
    have := Real.add_one_le_exp ((sv (1 + A) i ^ 2 - 1) / 2)
    nlinarith [sq_nonneg (sv (1 + A) i - 1)]
  have hsum : ∑ i : Fin N, (sv (1 + A) i ^ 2 - 1) / 2 = A.trace.re + hsSq A / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hsSq_eq_sum_sv, hs]
    simp
    ring
  rw [norm_det_eq_prod_sv, ← Fin.prod_univ_eq_prod_range, ← hsum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => sv_nonneg _ _) fun i _ => hle i

open scoped Matrix.Norms.L2Operator in
/-- `s_i(I + A) ≥ 1 − ‖A‖`. -/
private theorem le_sv_one_add (A : Matrix (Fin N) (Fin N) ℂ) {i : ℕ} (hi : i < N) :
    1 - ‖A‖ ≤ sv (1 + A) i := by
  obtain ⟨W, hW, hle⟩ := singularValues_exists_le (Matrix.toEuclideanLin (1 + A)) i
  have hne : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at hW
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv0)
  refine le_trans ?_ (hle v hv)
  have h1 : Matrix.toEuclideanLin (1 + A) v = v + Matrix.toEuclideanLin A v := by
    rw [map_add, LinearMap.add_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  have h2 : ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
    simpa [Matrix.toLpLin_apply] using A.l2_opNorm_mulVec v
  have h3 := norm_sub_le (v + Matrix.toEuclideanLin A v) (Matrix.toEuclideanLin A v)
  rw [add_sub_cancel_right] at h3
  rw [h1]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Dropping `q` singular values of `I + A` costs at most `2^q` when `‖A‖ ≤ 1/2`, before (38.7)
[eq:L33]. -/
theorem drop_factors {A : Matrix (Fin N) (Fin N) ℂ} (hA : ‖A‖ ≤ 1 / 2) {q : ℕ} (hq : q ≤ N) :
    ∏ i ∈ Finset.range (N - q), sv (1 + A) i ≤ 2 ^ q * ‖(1 + A).det‖ := by
  have hlow : (1 / 2 : ℝ) ^ q ≤ ∏ i ∈ Finset.range q, sv (1 + A) (N - q + i) := by
    calc (1 / 2 : ℝ) ^ q = ∏ _i ∈ Finset.range q, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i hi => by
          have := le_sv_one_add A (i := N - q + i)
            (by rw [Finset.mem_range] at hi; omega)
          linarith
  have hsplit : ‖(1 + A).det‖ = (∏ i ∈ Finset.range (N - q), sv (1 + A) i) *
      ∏ i ∈ Finset.range q, sv (1 + A) (N - q + i) := by
    rw [norm_det_eq_prod_sv, ← Finset.prod_range_add, Nat.sub_add_cancel hq]
  have h := mul_le_mul_of_nonneg_left hlow (Finset.prod_nonneg (s := Finset.range (N - q))
    fun i _ => sv_nonneg (1 + A) i)
  rw [← hsplit] at h
  have e : (2 : ℝ) ^ q * (1 / 2) ^ q = 1 := by
    rw [← mul_pow]
    norm_num
  calc ∏ i ∈ Finset.range (N - q), sv (1 + A) i
      = 2 ^ q * ((∏ i ∈ Finset.range (N - q), sv (1 + A) i) * (1 / 2) ^ q) := by
        rw [mul_left_comm, e, mul_one]
    _ ≤ 2 ^ q * ‖(1 + A).det‖ := mul_le_mul_of_nonneg_left h (by positivity)

/-! ### The part of finite trace norm, §38.4 [sub:growth-4] -/

open scoped Matrix.Norms.L2Operator in
/-- The product of the `q` largest singular values is submultiplicative, by an orthonormal frame
of the image of the first `q` singular vectors. -/
private theorem prod_sv_mul_le (P R : Matrix (Fin N) (Fin N) ℂ) (q : ℕ) :
    ∏ i ∈ Finset.range q, sv (P * R) i ≤
      (∏ i ∈ Finset.range q, sv P i) * ∏ i ∈ Finset.range q, sv R i := by
  have hP : 0 ≤ ∏ i ∈ Finset.range q, sv P i := Finset.prod_nonneg fun _ _ => sv_nonneg _ _
  have hR : 0 ≤ ∏ i ∈ Finset.range q, sv R i := Finset.prod_nonneg fun _ _ => sv_nonneg _ _
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rcases (sv_nonneg (P * R) (q - 1)).eq_or_lt with h0 | h0
  · rw [Finset.prod_eq_zero (Finset.mem_range.2 (Nat.sub_lt hq one_pos)) h0.symm]
    exact mul_nonneg hP hR
  have hqN : q ≤ N := by
    by_contra h
    exact h0.ne' (sv_eq_zero (P * R) (by omega))
  obtain ⟨V, hV, -, hgramV⟩ := exists_frame (P * R)
  set c : Fin q → Fin N := Fin.castLE hqN with hc
  have hcinj : Function.Injective c := Fin.castLE_injective hqN
  set W : Matrix (Fin N) (Fin q) ℂ := V.submatrix id c with hWdef
  have hcomp : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      (A.submatrix id c)ᴴ * A.submatrix id c = (Aᴴ * A).submatrix c c := fun A => by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
  have hW : Wᴴ * W = 1 := by
    rw [hWdef, hcomp, hV, submatrix_one _ hcinj]
  set G : Matrix (Fin N) (Fin q) ℂ := P * R * W with hG
  have hGV : G = (P * R * V).submatrix id c := by
    ext i j
    simp [hG, hWdef, Matrix.mul_apply]
  set s : Fin q → ℝ := fun i => sv (P * R) i with hs
  have hspos : ∀ i, 0 < s i := fun i =>
    h0.trans_le (sv_anti (P * R) (by have := i.isLt; omega))
  have hGG : Gᴴ * G = diagonal fun i => ((s i ^ 2 : ℝ) : ℂ) := by
    rw [hGV, hcomp, hgramV, submatrix_diagonal _ _ hcinj]
    exact congrArg diagonal (funext fun i => by simp [hs, hc])
  set Di : Matrix (Fin q) (Fin q) ℂ := diagonal fun i => (((s i)⁻¹ : ℝ) : ℂ) with hDi
  set Ds : Matrix (Fin q) (Fin q) ℂ := diagonal fun i => ((s i : ℝ) : ℂ) with hDs
  set U : Matrix (Fin N) (Fin q) ℂ := G * Di with hU
  have hDih : Diᴴ = Di := by
    rw [hDi, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => Complex.conj_ofReal _)
  have hUG : Uᴴ * G = Ds := by
    rw [hU, conjTranspose_mul, hDih, Matrix.mul_assoc, hGG, hDi, hDs, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    have := (hspos i).ne'
    push_cast
    field_simp
  have hDiDs : Di * Ds = 1 := by
    rw [hDi, hDs, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hspos i).ne', Complex.ofReal_one]
  have hUU : Uᴴ * U = 1 := by
    have e : Uᴴ * U = Uᴴ * G * Di := by rw [Matrix.mul_assoc, ← hU]
    rw [e, hUG]
    exact mul_eq_one_comm.mp hDiDs
  have hpos : 0 < sv (R * W) (q - 1) := by
    have hK : (Di * Uᴴ * P) * (R * W) * (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
      have e : (Di * Uᴴ * P) * (R * W) = Di * (Uᴴ * G) := by
        rw [hG]
        simp only [Matrix.mul_assoc]
      rw [Matrix.mul_one, e, hUG, hDiDs]
    have h1 := sv_mul_mul_le (Di * Uᴴ * P) (R * W) (1 : Matrix (Fin q) (Fin q) ℂ) (q - 1)
    rw [hK] at h1
    have h2 := le_sv_one_add (0 : Matrix (Fin q) (Fin q) ℂ) (i := q - 1) (by omega)
    rw [norm_zero, sub_zero, add_zero] at h2
    refine (sv_nonneg (R * W) (q - 1)).lt_of_ne fun h => ?_
    rw [← h, mul_zero] at h1
    linarith
  obtain ⟨V', hV', hVRW⟩ := exists_range_frame (R * W) hpos
  have hprod : Ds = (Uᴴ * P * V') * (V'ᴴ * R * W) := by
    have e : (Uᴴ * P * V') * (V'ᴴ * R * W) = Uᴴ * P * (V' * V'ᴴ * (R * W)) := by
      simp only [Matrix.mul_assoc]
    rw [e, hVRW, ← hUG, hG]
    simp only [Matrix.mul_assoc]
  have h1 : ∀ i, sv (Uᴴ * P * V') i ≤ sv P i := fun i => by
    refine (sv_mul_mul_le _ _ _ i).trans (mul_le_of_le_one_left (sv_nonneg _ _) ?_)
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul (norm_isometry_le U hUU) (norm_isometry_le V' hV') (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have h2 : ∀ i, sv (V'ᴴ * R * W) i ≤ sv R i := fun i => by
    refine (sv_mul_mul_le _ _ _ i).trans (mul_le_of_le_one_left (sv_nonneg _ _) ?_)
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul (norm_isometry_le V' hV') (norm_isometry_le W hW) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hdet : ‖Ds.det‖ = ∏ i ∈ Finset.range q, sv (P * R) i := by
    rw [hDs, det_diagonal, norm_prod, ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hspos i).le]
  rw [← hdet, hprod, det_mul, norm_mul, norm_det_eq_prod_sv, norm_det_eq_prod_sv]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => sv_nonneg _ _) fun i _ => h1 i)
    (Finset.prod_le_prod₀ (fun _ _ => sv_nonneg _ _) fun i _ => h2 i)
    (Finset.prod_nonneg fun _ _ => sv_nonneg _ _) hP

open scoped Matrix.Norms.L2Operator in
/-- A factor of operator norm at most `c` multiplies the trace norm by at most `c`. -/
private theorem trNorm_mul_left_le (P M : Matrix (Fin N) (Fin N) ℂ) {c : ℝ} (hc : ‖P‖ ≤ c) :
    trNorm (P * M) ≤ c * trNorm M := by
  unfold trNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := sv_mul_mul_le P M (1 : Matrix (Fin N) (Fin N) ℂ) i
  rw [Matrix.mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sv_nonneg _ _))
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_one_le N)).trans hc

/-- Any number of singular values sums to at most the trace norm. -/
private theorem sum_sv_le_trNorm (M : Matrix (Fin N) (Fin N) ℂ) (q : ℕ) :
    ∑ i ∈ Finset.range q, sv M i ≤ trNorm M := by
  unfold trNorm
  rcases le_total q N with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sv_nonneg _ _
  · exact (Finset.sum_subset (Finset.range_mono h) fun i _ hi =>
      sv_eq_zero M (by simpa using hi)).symm.le

open scoped Matrix.Norms.L2Operator in
/-- The part of finite trace norm, before (38.7) [eq:L33]: for `‖A‖ ≤ 1/2` the products of the
first `q` singular values of `I + A + L₁` and of `I + A` differ by the factor `e^{2‖L₁‖_tr}`. -/
theorem prod_trNorm {A : Matrix (Fin N) (Fin N) ℂ} (hA : ‖A‖ ≤ 1 / 2)
    (L₁ : Matrix (Fin N) (Fin N) ℂ) (q : ℕ) :
    ∏ i ∈ Finset.range q, sv (1 + A + L₁) i ≤
      Real.exp (2 * trNorm L₁) * ∏ i ∈ Finset.range q, sv (1 + A) i := by
  have hlow : ∀ i < N, 1 / 2 ≤ sv (1 + A) i := fun i hi => by
    linarith [le_sv_one_add A hi]
  have hunit : IsUnit (1 + A).det := by
    rw [isUnit_iff_ne_zero, ← norm_ne_zero_iff, norm_det_eq_prod_sv]
    exact (Finset.prod_pos fun i hi => by linarith [hlow i (Finset.mem_range.1 hi)]).ne'
  have hinv : ‖(1 + A)⁻¹‖ ≤ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Subsingleton.elim (1 + A)⁻¹ 0, norm_zero]
      norm_num
    rw [← sv_zero_eq_norm, sv_inv _ hunit 0 hN]
    exact (inv_anti₀ (by norm_num) (hlow (N - 1 - 0) (by omega))).trans (by norm_num)
  set Y := (1 + A)⁻¹ * L₁ with hY
  have hfac : 1 + A + L₁ = (1 + A) * (1 + Y) := by
    rw [Matrix.mul_add (1 + A), Matrix.mul_one, hY, mul_nonsing_inv_cancel_left _ _ hunit]
  have hstep : ∏ i ∈ Finset.range q, sv (1 + Y) i ≤ Real.exp (2 * trNorm L₁) := by
    have h1 : ∀ i, sv (1 + Y) i ≤ Real.exp (sv Y i) := fun i => by
      have h := sv_add_le (1 : Matrix (Fin N) (Fin N) ℂ) Y 0 i
      rw [zero_add, sv_zero_eq_norm] at h
      have h' := Real.add_one_le_exp (sv Y i)
      linarith [norm_one_le N]
    refine (Finset.prod_le_prod₀ (fun _ _ => sv_nonneg _ _) fun i _ => h1 i).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    exact (sum_sv_le_trNorm Y q).trans (trNorm_mul_left_le _ _ hinv)
  rw [hfac, mul_comm (Real.exp _)]
  exact (prod_sv_mul_le _ _ q).trans (mul_le_mul_of_nonneg_left hstep
    (Finset.prod_nonneg fun _ _ => sv_nonneg _ _))

/-! ### The centered product, (38.7) [eq:L33] -/

/-- (38.7) [eq:L33] for arbitrary matrices: with `Z` as at the first observation, an error `E` of
size at most `1/32` and shifts `|D'_j| ≤ 4`, the product of the first `n − q` singular values of
`I + D'(Z + E)`, times `e^{−g∑Re D'_jw_j}`, is at most `2^qe^{500X}` for every `0 ≤ q ≤ n`. -/
theorem centered_prod {w : Fin N → ℝ} {g X : ℝ} {Z : Matrix (Fin N) (Fin N) ℂ}
    (hZ : CenStart w g X Z) {E : Matrix (Fin N) (Fin N) ℂ} (hE : errSize E ≤ 1 / 32)
    (D₀ : Fin N → ℂ) (hD : ∀ j, ‖D₀ j‖ ≤ 4) (q : ℕ) (hq : q ≤ N) :
    Real.exp (-(g * ∑ j, (D₀ j).re * w j)) *
        ∏ i ∈ Finset.range (N - q), sv (1 + diagonal D₀ * (Z + E)) i ≤
      2 ^ q * Real.exp (500 * X) := by
  open scoped Matrix.Norms.L2Operator in
  have hcore : ∀ G : Matrix (Fin N) (Fin N) ℂ,
      G = diagonal (fun j => ((g * w j : ℝ) : ℂ)) → diagSum (Z - G) ≤ X →
      smoothTrace (Z - G) ≤ X →
      Real.exp (-(g * ∑ j, (D₀ j).re * w j)) *
          ∏ i ∈ Finset.range (N - q), sv (1 + diagonal D₀ * (Z + E)) i ≤
        2 ^ q * Real.exp (500 * X) := by
    intro G hG hdiag hPhi
    have hX := hZ.one_le
    obtain ⟨B, L₁, hsplit, hBn, hBhs, hL⟩ := trace_split (Z - G)
    set D := diagonal D₀ with hDd
    set A := D * (B + E + G) with hA
    have hM : 1 + D * (Z + E) = 1 + A + D * L₁ := by
      have e : Z + E = (B + E + G) + L₁ := by
        rw [eq_add_of_sub_eq hsplit]
        abel
      rw [e, Matrix.mul_add, ← add_assoc]
    have hDn : ‖D‖ ≤ 4 := norm_diagonal_le _ (by norm_num) hD
    have hEhs : √(hsSq E) ≤ 1 / 32 :=
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hE
    have hEd : diagSum E ≤ 1 / 32 := le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hE
    have hGn : ‖G‖ ≤ 1 / 32 := by
      rw [hG]
      refine norm_diagonal_le _ (by norm_num) fun j => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ.nonneg j)]
      exact hZ.scalar j
    have hAn : ‖A‖ ≤ 1 / 2 := by
      have h1 : ‖B + E + G‖ ≤ 1 / 8 := by
        refine norm_add₃_le.trans ?_
        linarith [(norm_le_sqrt_hsSq E).trans hEhs]
      calc ‖A‖ ≤ ‖D‖ * ‖B + E + G‖ := l2_opNorm_mul _ _
        _ ≤ 4 * (1 / 8) := mul_le_mul hDn h1 (norm_nonneg _) (by norm_num)
        _ = 1 / 2 := by norm_num
    have hLX : trNorm L₁ ≤ 33 * X := hL.trans (by linarith)
    have hDL : trNorm (D * L₁) ≤ 132 * X :=
      (trNorm_mul_left_le _ _ hDn).trans (by linarith)
    have hBd : diagSum B ≤ 34 * X := by
      have h1 : diagSum B ≤ diagSum (Z - G) + diagSum L₁ := by
        unfold diagSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have e : B i i = (Z - G) i i - L₁ i i := by
          rw [hsplit, Matrix.add_apply, add_sub_cancel_right]
        rw [e]
        exact norm_sub_le _ _
      have h2 : diagSum L₁ ≤ trNorm L₁ := (trNorm_basic L₁ 0).2.2.2
      linarith
    have htr : A.trace.re ≤ 4 * (diagSum B + diagSum E) + g * ∑ j, (D₀ j).re * w j := by
      have e : A.trace.re =
          ∑ j, ((D₀ j * (B j j + E j j)).re + g * ((D₀ j).re * w j)) := by
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [diag_apply, hA, hDd, diagonal_mul, Matrix.add_apply, Matrix.add_apply, hG,
          diagonal_apply_eq, mul_add, Complex.add_re, Complex.re_mul_ofReal]
        ring
      rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add ?_ le_rfl
      unfold diagSum
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul (hD j) (norm_add_le _ _) (norm_nonneg _) (by norm_num)
    have hGhs : hsSq G ≤ X := by
      refine le_of_eq_of_le ?_ hZ.scalar_sq
      rw [Finset.mul_sum, hG]
      unfold hsSq
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      · intro j _ hji
        rw [diagonal_apply_ne _ (Ne.symm hji), norm_zero, zero_pow two_ne_zero]
      · simp
    have hAhs : hsSq A ≤ 48 * (hsSq B + hsSq E + hsSq G) := by
      unfold hsSq
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [hA, hDd, diagonal_mul, Matrix.add_apply, Matrix.add_apply, norm_mul, mul_pow]
      have h1 : ‖B i j + E i j + G i j‖ ^ 2 ≤
          3 * (‖B i j‖ ^ 2 + ‖E i j‖ ^ 2 + ‖G i j‖ ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) norm_add₃_le 2).trans ?_
        nlinarith [sq_nonneg (‖B i j‖ - ‖E i j‖), sq_nonneg (‖B i j‖ - ‖G i j‖),
          sq_nonneg (‖E i j‖ - ‖G i j‖)]
      have h2 : ‖D₀ i‖ ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hD i) 2).trans (by norm_num)
      exact (mul_le_mul h2 h1 (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    have hEsq : hsSq E ≤ (1 / 32) ^ 2 := (Real.sqrt_le_left (by norm_num)).1 hEhs
    have hsum : -(g * ∑ j, (D₀ j).re * w j) + 2 * trNorm (D * L₁) +
        (A.trace.re + hsSq A / 2) ≤ 500 * X := by
      linarith
    have h1 := prod_trNorm hAn (D * L₁) (N - q)
    rw [← hM] at h1
    have h2 := (drop_factors hAn hq).trans
      (mul_le_mul_of_nonneg_left (det_trace_le A) (by positivity))
    calc Real.exp (-(g * ∑ j, (D₀ j).re * w j)) *
          ∏ i ∈ Finset.range (N - q), sv (1 + D * (Z + E)) i
        ≤ Real.exp (-(g * ∑ j, (D₀ j).re * w j)) * (Real.exp (2 * trNorm (D * L₁)) *
            (2 ^ q * Real.exp (A.trace.re + hsSq A / 2))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
            (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = 2 ^ q * Real.exp (-(g * ∑ j, (D₀ j).re * w j) + 2 * trNorm (D * L₁) +
            (A.trace.re + hsSq A / 2)) := by
          simp only [Real.exp_add]
          ring
      _ ≤ 2 ^ q * Real.exp (500 * X) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum) (by positivity)
  exact hcore (rdiag fun j => g * w j) (by simp only [rdiag]) hZ.diag hZ.trace

end AndersonEdge
