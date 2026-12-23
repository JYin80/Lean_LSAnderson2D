module

public import Anderson2D.Return.CompressedPowers
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuation of the diagonal equation of the common jump

The inverse identity (15.10), the pencil, the normalized resolvent, the diagonal map and the
transfer matrix of §15.2; the inverse of `1 − 𝒬` on the supremum norm; and the continuation of the
diagonal equation `u = Ψ(u)` with the sandwich form (15.11).
-/

@[expose] public section

open Matrix

noncomputable section

namespace Anderson2D.CommonJump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The right inverse behind (15.10) [co:wood]: `C - (C J) K⁻¹ Θ (Jᵀ C)` with
`K = 1 + Θ Jᵀ C J` is a right inverse of `C⁻¹ + J Θ Jᵀ`. -/
private theorem wood_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℂ)
    (J : Matrix ι κ ℂ) (Θ : Matrix κ κ ℂ) (hC : IsUnit C.det)
    (hK : IsUnit (1 + Θ * (Jᵀ * C * J)).det) :
    (C⁻¹ + J * Θ * Jᵀ) * (C - (C * J) * (1 + Θ * (Jᵀ * C * J))⁻¹ * Θ * (Jᵀ * C)) = 1 := by
  have hCi : C⁻¹ * C = 1 := nonsing_inv_mul C hC
  have hKi := mul_nonsing_inv _ hK
  generalize (1 + Θ * (Jᵀ * C * J))⁻¹ = Ki at hKi ⊢
  have key : Ki * (Θ * (Jᵀ * C)) + Θ * (Jᵀ * (C * (J * (Ki * (Θ * (Jᵀ * C)))))) =
      Θ * (Jᵀ * C) := by
    have h1 : (1 + Θ * (Jᵀ * C * J)) * (Ki * (Θ * (Jᵀ * C))) = Θ * (Jᵀ * C) := by
      rw [← Matrix.mul_assoc, hKi, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.one_mul] at h1
    simpa only [Matrix.mul_assoc] using h1
  have hJ : J * (Θ * (Jᵀ * C)) = J * (Ki * (Θ * (Jᵀ * C))) +
      J * (Θ * (Jᵀ * (C * (J * (Ki * (Θ * (Jᵀ * C))))))) := by
    rw [← Matrix.mul_add, key]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C⁻¹ C, hCi, Matrix.one_mul, hJ]
  abel

/-- The inverse identity (15.10) [co:wood]: for invertible `C` and `1 + Θ Jᵀ C J`,
`(C⁻¹ + J Θ Jᵀ)⁻¹ - C = -(C J) (1 + Θ Jᵀ C J)⁻¹ Θ (Jᵀ C)`. -/
theorem wood {κ : Type*} [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℂ) (J : Matrix ι κ ℂ)
    (Θ : Matrix κ κ ℂ) (hC : IsUnit C.det) (hK : IsUnit (1 + Θ * (Jᵀ * C * J)).det) :
    (C⁻¹ + J * Θ * Jᵀ)⁻¹ - C = -((C * J) * (1 + Θ * (Jᵀ * C * J))⁻¹ * Θ * (Jᵀ * C)) := by
  rw [inv_eq_right_inv (wood_mul C J Θ hC hK)]
  abel

/-- The pencil `C⁻¹ + J Φ Jᵀ - diag(v)` of (15.10) [co:wood] at `ω = 1`, with `C⁻¹ = L - i`. -/
def pencil (L J Φ : Matrix ι ι ℝ) (v : ι → ℂ) : Matrix ι ι ℂ :=
  L.map Complex.ofReal - Complex.I • (1 : Matrix ι ι ℂ) + (J * Φ * Jᵀ).map Complex.ofReal -
    diagonal v

/-- The normalized resolvent `C = (L - i)⁻¹`, §15.2. -/
def resolvent (L : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  (L.map Complex.ofReal - Complex.I • (1 : Matrix ι ι ℂ))⁻¹

/-- The diagonal map `Ψ_x(v) = (L_1(v) - C)_xx / (K c_x)` of §15.2, with `w_x = K c_x`. -/
def fieldMap (L J Φ : Matrix ι ι ℝ) (w : ι → ℝ) (v : ι → ℂ) : ι → ℂ :=
  fun x => ((pencil L J Φ v)⁻¹ - resolvent L) x x / w x

/-- The transfer matrix `𝒬_xz = C_xz² / (K c_x)` of (15.12) [co:der]. -/
def transfer (L : Matrix ι ι ℝ) (w : ι → ℝ) : Matrix ι ι ℂ :=
  of fun x z => resolvent L x z ^ 2 / w x

/-- Neumann decomposition: `f = Σ_{n<N} 𝒬ⁿ (1 - 𝒬) f + 𝒬ᴺ f`. -/
private theorem inverse_decomp (Q : Matrix ι ι ℂ) (f : ι → ℂ) (N : ℕ) :
    f = (∑ n ∈ Finset.range N, (Q ^ n) *ᵥ ((1 - Q) *ᵥ f)) + (Q ^ N) *ᵥ f := by
  have h : ∑ n ∈ Finset.range N, (Q ^ n) *ᵥ ((1 - Q) *ᵥ f) = (1 - Q ^ N) *ᵥ f := by
    rw [← geom_sum_mul_neg, ← mulVec_mulVec, ← Matrix.sum_mulVec]
  rw [h, sub_mulVec, one_mulVec, sub_add_cancel]

/-- The inverse of `Id - 𝒬` on the supremum norm (§15.2): if `|𝒬_xz| ≤ 𝒫_xz` with `𝒫`
stochastic, `‖𝒬‖_{L²(c)} ≤ 1/2`, and `Σ c ≤ R_c c_x`, then
`‖f‖_∞ ≤ (log₂ R_c / 2 + 3) ‖(Id - 𝒬) f‖_∞`. -/
theorem inverse_sup_le {Q : Matrix ι ι ℂ} {P : Matrix ι ι ℝ} {c : ι → ℝ} {Rc : ℝ}
    (hc : ∀ x, 0 < c x) (hQP : ∀ x z, ‖Q x z‖ ≤ P x z) (hP : ∀ x, ∑ z, P x z = 1)
    (hQ2 : ∀ f : ι → ℂ, ∑ x, c x * ‖(Q *ᵥ f) x‖ ^ 2 ≤ 1 / 4 * ∑ x, c x * ‖f x‖ ^ 2)
    (hRc : 1 ≤ Rc) (hsum : ∀ x, ∑ z, c z ≤ Rc * c x) (f : ι → ℂ) {B : ℝ}
    (hB : ∀ x, ‖((1 - Q) *ᵥ f) x‖ ≤ B) (x : ι) :
    ‖f x‖ ≤ (Real.logb 2 Rc / 2 + 3) * B := by
  set g := (1 - Q) *ᵥ f with hg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hP0 : ∀ x z, 0 ≤ P x z := fun x z => (norm_nonneg _).trans (hQP x z)
  -- the supremum bound is preserved by `𝒬`
  have hsup : ∀ (h : ι → ℂ) (b : ℝ), (∀ y, ‖h y‖ ≤ b) → ∀ y, ‖(Q *ᵥ h) y‖ ≤ b := by
    intro h b hh y
    calc ‖(Q *ᵥ h) y‖ = ‖∑ z, Q y z * h z‖ := rfl
      _ ≤ ∑ z, ‖Q y z * h z‖ := norm_sum_le _ _
      _ ≤ ∑ z, P y z * b := Finset.sum_le_sum fun z _ => by
          rw [norm_mul]
          exact mul_le_mul (hQP y z) (hh z) (norm_nonneg _) (hP0 y z)
      _ = b := by rw [← Finset.sum_mul, hP y, one_mul]
  have hpow_sup : ∀ n y, ‖((Q ^ n) *ᵥ g) y‖ ≤ B := by
    intro n
    induction n with
    | zero => simpa using hB
    | succ n ih =>
      intro y
      rw [pow_succ', ← mulVec_mulVec]
      exact hsup _ _ ih y
  -- the weighted `L²` bound of the powers
  have hpow_L2 : ∀ (n : ℕ) (h : ι → ℂ), ∑ y, c y * ‖((Q ^ n) *ᵥ h) y‖ ^ 2 ≤
      (1 / 4) ^ n * ∑ y, c y * ‖h y‖ ^ 2 := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (hQ2 _).trans (mul_le_mul_of_nonneg_left (ih h) (by norm_num))
  have hpt : ∀ (h : ι → ℂ) (y : ι), c y * ‖h y‖ ^ 2 ≤ ∑ z, c z * ‖h z‖ ^ 2 := fun h y =>
    Finset.single_le_sum (f := fun z => c z * ‖h z‖ ^ 2)
      (fun z _ => mul_nonneg (hc z).le (sq_nonneg _)) (Finset.mem_univ y)
  -- the number of powers paid at the supremum norm
  set n₀ : ℕ := ⌈Real.logb 2 Rc / 2⌉₊ with hn₀
  have hlog0 : 0 ≤ Real.logb 2 Rc := Real.logb_nonneg one_lt_two hRc
  have hn₀le : (n₀ : ℝ) ≤ Real.logb 2 Rc / 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hRc4 : Rc ≤ 4 ^ n₀ := by
    have h1 : Real.logb 2 Rc ≤ 2 * n₀ := by
      have := Nat.le_ceil (Real.logb 2 Rc / 2)
      linarith
    calc Rc = 2 ^ Real.logb 2 Rc := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
      _ ≤ 2 ^ ((2 * n₀ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact h1)
      _ = 4 ^ n₀ := by rw [Real.rpow_natCast, pow_mul]; norm_num
  -- powers beyond `n₀` decay geometrically at the supremum norm
  have htail_g : ∀ m y, ‖((Q ^ (n₀ + m)) *ᵥ g) y‖ ≤ (1 / 2) ^ m * B := by
    intro m y
    have h1 := (hpt _ y).trans (hpow_L2 (n₀ + m) g)
    have h2 : ∑ z, c z * ‖g z‖ ^ 2 ≤ B ^ 2 * (Rc * c y) := by
      calc ∑ z, c z * ‖g z‖ ^ 2 ≤ ∑ z, c z * B ^ 2 := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2) (hc z).le
        _ = B ^ 2 * ∑ z, c z := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ B ^ 2 * (Rc * c y) := mul_le_mul_of_nonneg_left (hsum y) (sq_nonneg _)
    have h3 : c y * ‖((Q ^ (n₀ + m)) *ᵥ g) y‖ ^ 2 ≤ c y * ((1 / 2) ^ m * B) ^ 2 := by
      calc c y * ‖((Q ^ (n₀ + m)) *ᵥ g) y‖ ^ 2 ≤ (1 / 4) ^ (n₀ + m) * (B ^ 2 * (Rc * c y)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ (1 / 4) ^ (n₀ + m) * (B ^ 2 * (4 ^ n₀ * c y)) := by
            have := (hc y).le
            gcongr
        _ = c y * ((1 / 2) ^ m * B) ^ 2 := by
            rw [pow_add, mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
              show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
            have : (1 / 4 : ℝ) ^ n₀ * 4 ^ n₀ = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination (B ^ 2 * c y * (1 / 4) ^ m) * this
    have h4 := le_of_mul_le_mul_left h3 (hc y)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  -- the sum of the first `n₀ + M` terms
  have hhead : ∀ M, ∑ n ∈ Finset.range (n₀ + M), ‖((Q ^ n) *ᵥ g) x‖ ≤ (n₀ + 2) * B := by
    intro M
    rw [Finset.sum_range_add]
    have h1 : ∑ n ∈ Finset.range n₀, ‖((Q ^ n) *ᵥ g) x‖ ≤ n₀ * B := by
      calc _ ≤ ∑ n ∈ Finset.range n₀, B := Finset.sum_le_sum fun n _ => hpow_sup n x
        _ = n₀ * B := by simp
    have h2 : ∑ m ∈ Finset.range M, ‖((Q ^ (n₀ + m)) *ᵥ g) x‖ ≤ 2 * B := by
      calc _ ≤ ∑ m ∈ Finset.range M, (1 / 2) ^ m * B :=
            Finset.sum_le_sum fun m _ => htail_g m x
        _ = (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) * B := by rw [Finset.sum_mul]
        _ ≤ 2 * B := mul_le_mul_of_nonneg_right (sum_geometric_two_le M) hB0
    linarith
  -- the remainder `𝒬ᴺ f` is small for large `N`
  set K : ℝ := (∑ z, c z * ‖f z‖ ^ 2) / c x with hK
  have hK0 : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun z _ =>
    mul_nonneg (hc z).le (sq_nonneg _)) (hc x).le
  have hrem : ∀ N, ‖((Q ^ N) *ᵥ f) x‖ ^ 2 ≤ (1 / 4) ^ N * K := by
    intro N
    have h1 := (hpt _ x).trans (hpow_L2 N f)
    rw [hK, mul_div_assoc', le_div_iff₀ (hc x), mul_comm]
    exact h1
  have hmain : ∀ M, ‖f x‖ ≤ (n₀ + 2) * B + ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ := by
    intro M
    calc ‖f x‖ = ‖((∑ n ∈ Finset.range (n₀ + M), (Q ^ n) *ᵥ g) + (Q ^ (n₀ + M)) *ᵥ f) x‖ := by
          rw [← inverse_decomp Q f (n₀ + M)]
      _ ≤ (∑ n ∈ Finset.range (n₀ + M), ‖((Q ^ n) *ᵥ g) x‖) + ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ := by
          rw [Pi.add_apply, Finset.sum_apply]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
      _ ≤ (n₀ + 2) * B + ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ := by linarith [hhead M]
  have hfin : ‖f x‖ ≤ (n₀ + 2) * B := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < ε ^ 2 / (K + 1) by positivity)
      (show (1 / 4 : ℝ) < 1 by norm_num)
    have h1 : ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ ^ 2 < ε ^ 2 := by
      calc _ ≤ (1 / 4) ^ (n₀ + M) * K := hrem _
        _ ≤ (1 / 4) ^ M * K := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hK0
        _ ≤ (1 / 4) ^ M * (K + 1) := by gcongr; linarith
        _ < ε ^ 2 / (K + 1) * (K + 1) := by gcongr
        _ = ε ^ 2 := by field_simp
    have h2 := (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp h1
    linarith [hmain M]
  calc ‖f x‖ ≤ (n₀ + 2) * B := hfin
    _ ≤ (Real.logb 2 Rc / 2 + 3) * B := mul_le_mul_of_nonneg_right (by linarith) hB0

section Continuation

open scoped Matrix.Norms.L2Operator

/-! ### Operator norms of complex matrices -/

/-- `ofReal` commutes with matrix products. -/
private theorem cont_map_mul {m n o : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The adjoint of a real matrix is its transpose. -/
private theorem cont_conjTranspose_map {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

/-- `Σ ‖(A x)_i‖² ≤ ‖A‖² Σ ‖x_i‖²` for the operator norm. -/
private theorem cont_sum_le_opNorm (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have h := (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 x)
  rw [toEuclideanCLM_toLp, l2_opNorm_toEuclideanCLM] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

/-- An operator norm bound from the quadratic bound `Σ ‖(A x)_i‖² ≤ c² Σ ‖x_i‖²`. -/
private theorem cont_opNorm_le {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ι → ℂ, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖x i‖ ^ 2) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- A real quadratic bound `Σ (A u)_i² ≤ c² Σ u_i²` bounds the complex operator norm. -/
private theorem cont_map_opNorm_le {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : ι → ℝ, ∑ i, (A *ᵥ u) i ^ 2 ≤ c ^ 2 * ∑ i, u i ^ 2) :
    ‖A.map Complex.ofReal‖ ≤ c := by
  refine cont_opNorm_le hc fun x => ?_
  have hsplit : ∀ y : ι → ℂ, ∑ i, ‖y i‖ ^ 2 = (∑ i, (y i).re ^ 2) + ∑ i, (y i).im ^ 2 := by
    intro y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ i, (A.map Complex.ofReal *ᵥ x) i =
      ((A *ᵥ fun j => (x j).re) i : ℂ) + ((A *ᵥ fun j => (x j).im) i : ℂ) * Complex.I := by
    intro i
    simp only [mulVec, dotProduct, map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (x j)]
    ring
  rw [hsplit, hsplit]
  have h1 := h fun j => (x j).re
  have h2 := h fun j => (x j).im
  simp only [hre, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  nlinarith

/-- `‖1‖ ≤ 1` for the operator norm. -/
private theorem cont_norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

/-- Neumann series: if `‖M‖ ≤ 1/2`, then `1 + M` is invertible and `‖(1 + M)⁻¹‖ ≤ 2`. -/
private theorem cont_neumann {M : Matrix ι ι ℂ} (hM : ‖M‖ ≤ 1 / 2) :
    IsUnit (1 + M).det ∧ ‖(1 + M)⁻¹‖ ≤ 2 := by
  have hu : IsUnit (1 + M) := by
    refine ⟨Units.oneSub (-M) (by rw [norm_neg]; linarith), ?_⟩
    simp [Units.oneSub]
  have hdet : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨hdet, ?_⟩
  have hX : (1 + M)⁻¹ = 1 - M * (1 + M)⁻¹ := by
    have h := mul_nonsing_inv (1 + M) hdet
    rw [Matrix.add_mul, Matrix.one_mul] at h
    rw [eq_sub_iff_add_eq, h]
  have h1 : ‖(1 + M)⁻¹‖ ≤ 1 + 1 / 2 * ‖(1 + M)⁻¹‖ := by
    calc ‖(1 + M)⁻¹‖ = ‖1 - M * (1 + M)⁻¹‖ := by rw [← hX]
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖M * (1 + M)⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 + ‖M‖ * ‖(1 + M)⁻¹‖ := add_le_add cont_norm_one_le (norm_mul_le _ _)
      _ ≤ 1 + 1 / 2 * ‖(1 + M)⁻¹‖ := by gcongr
  linarith

/-! ### Functions of a real symmetric matrix in an orthonormal eigenbasis -/

/-- `f(A) = U diag(f(λ)) Uᵀ` for a real symmetric `A` with orthonormal eigenvectors `U`. -/
private theorem cont_cfc_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => f (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Products of functions of `A` in the eigenbasis `U`. -/
private theorem cont_sp_mul {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (d e : ι → ℂ) :
    U.map Complex.ofReal * diagonal d * Uᵀ.map Complex.ofReal *
      (U.map Complex.ofReal * diagonal e * Uᵀ.map Complex.ofReal) =
    U.map Complex.ofReal * diagonal (fun i => d i * e i) * Uᵀ.map Complex.ofReal := by
  have hUc : Uᵀ.map Complex.ofReal * U.map Complex.ofReal = 1 := by
    rw [← cont_map_mul, hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uᵀ.map Complex.ofReal), hUc, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]

/-- A constant function of `A` is a multiple of the identity. -/
private theorem cont_sp_const {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) (z : ℂ) :
    U.map Complex.ofReal * diagonal (fun _ => z) * Uᵀ.map Complex.ofReal = z • 1 := by
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← cont_map_mul,
    hU, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]

/-- Differences of functions of `A` in the eigenbasis `U`. -/
private theorem cont_sp_sub (U : Matrix ι ι ℝ) (d e : ι → ℂ) :
    U.map Complex.ofReal * diagonal (fun i => d i - e i) * Uᵀ.map Complex.ofReal =
      U.map Complex.ofReal * diagonal d * Uᵀ.map Complex.ofReal -
        U.map Complex.ofReal * diagonal e * Uᵀ.map Complex.ofReal := by
  rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- Functions of `A` in the eigenbasis `U` are symmetric. -/
private theorem cont_sp_transpose (U : Matrix ι ι ℝ) (d : ι → ℂ) :
    (U.map Complex.ofReal * diagonal d * Uᵀ.map Complex.ofReal)ᵀ =
      U.map Complex.ofReal * diagonal d * Uᵀ.map Complex.ofReal := by
  rw [transpose_mul, transpose_mul, diagonal_transpose, ← transpose_map, transpose_transpose,
    ← transpose_map, Matrix.mul_assoc]

/-- The operator norm of a function of `A` is at most the supremum of the function. -/
private theorem cont_sp_norm {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) {d : ι → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖d i‖ ≤ c) :
    ‖U.map Complex.ofReal * diagonal d * Uᵀ.map Complex.ofReal‖ ≤ c := by
  have hU1 : ‖U.map Complex.ofReal‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self (U.map Complex.ofReal)
    rw [cont_conjTranspose_map, ← cont_map_mul, hU,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one] at h1
    nlinarith [cont_norm_one_le (ι := ι), norm_nonneg (U.map Complex.ofReal)]
  have hU2 : ‖Uᵀ.map Complex.ofReal‖ ≤ 1 := by
    rw [← cont_conjTranspose_map, l2_opNorm_conjTranspose]
    exact hU1
  have hd : ‖diagonal d‖ ≤ c := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hc).mpr h
  calc ‖U.map Complex.ofReal * diagonal d * Uᵀ.map Complex.ofReal‖
      ≤ ‖U.map Complex.ofReal‖ * ‖diagonal d‖ * ‖Uᵀ.map Complex.ofReal‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * c * 1 := by gcongr
    _ = c := by ring

/-- An orthonormal eigenbasis of a real symmetric `L`, with `L` and every `|C|^p` in it. -/
private theorem cont_spec {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (l : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      L.map Complex.ofReal =
        U.map Complex.ofReal * diagonal (fun i => (l i : ℂ)) * Uᵀ.map Complex.ofReal ∧
      ∀ p : ℝ, dpow p L = U * diagonal (fun i => (1 + l i ^ 2) ^ (-p / 2)) * Uᵀ := by
  have hA : L.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hL
  have hU := (hA.eigenvectorUnitary).property
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_, fun p => cont_cfc_eq hA _⟩
  · have h := Unitary.star_mul_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := Unitary.mul_star_self_of_mem hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := cont_cfc_eq hA (fun t => t)
    rw [cfc_id' ℝ L (show IsSelfAdjoint L from hA)] at h
    conv_lhs => rw [h]
    rw [cont_map_mul, cont_map_mul, diagonal_map Complex.ofReal_zero]

/-- Two functions of `A` agree if they agree on the eigenvalues. -/
private theorem cont_sp_congr (U : Matrix ι ι ℝ) {d e : ι → ℂ} (h : ∀ i, d i = e i) :
    U.map Complex.ofReal * diagonal d * Uᵀ.map Complex.ofReal =
      U.map Complex.ofReal * diagonal e * Uᵀ.map Complex.ofReal := by
  rw [funext h]

/-- `(1 + x²)^{-p/2} (1 + x²)^{-q/2} = (1 + x²)^{-(p+q)/2}`. -/
private theorem cont_rpow_mul (x p q : ℝ) :
    (1 + x ^ 2) ^ (-p / 2) * (1 + x ^ 2) ^ (-q / 2) = (1 + x ^ 2) ^ (-(p + q) / 2) := by
  rw [← Real.rpow_add (by positivity)]
  ring_nf

/-- `‖(x - i)⁻¹‖ = (1 + x²)^{-1/2}`. -/
private theorem cont_norm_inv (x : ℝ) :
    ‖((x : ℂ) - Complex.I)⁻¹‖ = (1 + x ^ 2) ^ (-(1 : ℝ) / 2) := by
  have h1 : ‖(x : ℂ) - Complex.I‖ = Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp
    ring
  rw [norm_inv, h1, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

/-- `(1 + x²)^{-p/2} ≤ 1` for `p ≥ 0`. -/
private theorem cont_pt_norm (x : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ‖((((1 + x ^ 2) ^ (-p / 2) : ℝ)) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by linarith)

/-- `x - i ≠ 0` and `(1 + x²)^{-p/2} |x - i|⁻¹ ≤ 1` for `p ≥ -1`. -/
private theorem cont_pt_norm_inv (x : ℝ) {p : ℝ} (hp : -1 ≤ p) :
    (x : ℂ) - Complex.I ≠ 0 ∧
      ‖((((1 + x ^ 2) ^ (-p / 2) : ℝ)) : ℂ) * ((x : ℂ) - Complex.I)⁻¹‖ ≤ 1 := by
  refine ⟨fun h => by simpa using congrArg Complex.im h, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    cont_norm_inv, cont_rpow_mul]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg x]) (by linarith)

/-- The real powers `|C|^p` are symmetric, multiply by adding exponents, and `|C|^0 = 1`. -/
private theorem cont_dpow_real {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    (∀ p, (dpow p L)ᵀ = dpow p L) ∧ (∀ p q, dpow p L * dpow q L = dpow (p + q) L) ∧
      dpow 0 L = 1 := by
  obtain ⟨U, l, hU1, hU2, -, hD⟩ := cont_spec hL
  refine ⟨fun p => ?_, fun p q => ?_, ?_⟩
  · rw [hD, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose,
      Matrix.mul_assoc]
  · rw [hD, hD, hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    simp only [cont_rpow_mul]
  · rw [hD]
    simp only [neg_zero, zero_div, Real.rpow_zero, diagonal_one, Matrix.mul_one]
    exact hU2

/-- The resolvent `C = (L - i)⁻¹` and the factors used for (15.11) [co:sand]: with
`H = |C|^{.51}`, `𝔇^{1/2} = |C|^{.49}` and `𝔇^{-1/2} = |C|^{-.49}`, one has
`C 𝔇^{-1/2} = H Y`, `𝔇^{-1/2} C = Y H`, `C = Z H` and `G = 𝔇^{-1/2} C 𝔇^{-1/2}`, all of
norm at most `1`. -/
private theorem cont_package {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    ∃ Y G Z : Matrix ι ι ℂ,
      IsUnit (resolvent L).det ∧
      (resolvent L)⁻¹ = L.map Complex.ofReal - Complex.I • (1 : Matrix ι ι ℂ) ∧
      (resolvent L)ᵀ = resolvent L ∧
      resolvent L * (dpow (-0.49) L).map Complex.ofReal = (dpow 0.51 L).map Complex.ofReal * Y ∧
      (dpow (-0.49) L).map Complex.ofReal * resolvent L = Y * (dpow 0.51 L).map Complex.ofReal ∧
      (dpow (-0.49) L).map Complex.ofReal * resolvent L * (dpow (-0.49) L).map Complex.ofReal = G ∧
      resolvent L = Z * (dpow 0.51 L).map Complex.ofReal ∧
      ‖(dpow 0.51 L).map Complex.ofReal‖ ≤ 1 ∧ ‖(dpow 0.49 L).map Complex.ofReal‖ ≤ 1 ∧
      ‖Y‖ ≤ 1 ∧ ‖G‖ ≤ 1 ∧ ‖Z‖ ≤ 1 := by
  obtain ⟨U, l, hU1, hU2, hLc, hD⟩ := cont_spec hL
  have hP : ∀ p : ℝ, (dpow p L).map Complex.ofReal = U.map Complex.ofReal *
      diagonal (fun i => (((1 + l i ^ 2) ^ (-p / 2) : ℝ) : ℂ)) * Uᵀ.map Complex.ofReal := by
    intro p
    rw [hD, cont_map_mul, cont_map_mul, diagonal_map Complex.ofReal_zero]
  have hne : ∀ i, (l i : ℂ) - Complex.I ≠ 0 := fun i h => by
    have := congrArg Complex.im h
    simp at this
  have hbase : L.map Complex.ofReal - Complex.I • (1 : Matrix ι ι ℂ) =
      U.map Complex.ofReal * diagonal (fun i => (l i : ℂ) - Complex.I) *
        Uᵀ.map Complex.ofReal := by
    rw [hLc, ← cont_sp_const hU2, ← cont_sp_sub]
  have hCeq : resolvent L = U.map Complex.ofReal *
      diagonal (fun i => ((l i : ℂ) - Complex.I)⁻¹) * Uᵀ.map Complex.ofReal := by
    unfold resolvent
    rw [hbase]
    refine inv_eq_right_inv ?_
    rw [cont_sp_mul hU1]
    simp_rw [mul_inv_cancel₀ (hne _)]
    rw [cont_sp_const hU2, one_smul]
  have hCb : resolvent L * (L.map Complex.ofReal - Complex.I • (1 : Matrix ι ι ℂ)) = 1 := by
    rw [hCeq, hbase, cont_sp_mul hU1]
    simp_rw [inv_mul_cancel₀ (hne _)]
    rw [cont_sp_const hU2, one_smul]
  refine ⟨U.map Complex.ofReal * diagonal (fun i => (((1 + l i ^ 2) ^ (-(-1 : ℝ) / 2) : ℝ) : ℂ) *
      ((l i : ℂ) - Complex.I)⁻¹) * Uᵀ.map Complex.ofReal,
    U.map Complex.ofReal * diagonal (fun i => (((1 + l i ^ 2) ^ (-(-0.98 : ℝ) / 2) : ℝ) : ℂ) *
      ((l i : ℂ) - Complex.I)⁻¹) * Uᵀ.map Complex.ofReal,
    U.map Complex.ofReal * diagonal (fun i => (((1 + l i ^ 2) ^ (-(-0.51 : ℝ) / 2) : ℝ) : ℂ) *
      ((l i : ℂ) - Complex.I)⁻¹) * Uᵀ.map Complex.ofReal,
    isUnit_det_of_right_inverse hCb, inv_eq_right_inv hCb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCeq, cont_sp_transpose]
  · rw [hCeq, hP, hP, cont_sp_mul hU1, cont_sp_mul hU1]
    refine cont_sp_congr U fun i => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, cont_rpow_mul, mul_comm]
    norm_num
  · rw [hCeq, hP, hP, cont_sp_mul hU1, cont_sp_mul hU1]
    refine cont_sp_congr U fun i => ?_
    rw [mul_comm _ (((1 + l i ^ 2) ^ (-(0.51 : ℝ) / 2) : ℝ) : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, cont_rpow_mul]
    norm_num
  · rw [hCeq, hP, cont_sp_mul hU1, cont_sp_mul hU1]
    refine cont_sp_congr U fun i => ?_
    rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, cont_rpow_mul]
    norm_num
  · rw [hP, cont_sp_mul hU1]
    conv_lhs => rw [hCeq]
    refine cont_sp_congr U fun i => ?_
    rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, cont_rpow_mul]
    norm_num
  · rw [hP]
    exact cont_sp_norm hU1 zero_le_one fun i => cont_pt_norm _ (by norm_num)
  · rw [hP]
    exact cont_sp_norm hU1 zero_le_one fun i => cont_pt_norm _ (by norm_num)
  · exact cont_sp_norm hU1 zero_le_one fun i => (cont_pt_norm_inv _ (by norm_num)).2
  · exact cont_sp_norm hU1 zero_le_one fun i => (cont_pt_norm_inv _ (by norm_num)).2
  · exact cont_sp_norm hU1 zero_le_one fun i => (cont_pt_norm_inv _ (by norm_num)).2

/-- The sandwich form (15.11) [co:sand] at one field `v` with `‖v‖_∞ ≤ s`: if `J Jᵀ ⪯ ρ 𝔇⁻¹`,
`‖Φ‖ ≤ δ` and `ρ δ + s ≤ 1/2`, then the pencil is invertible and
`L_1(v) - C = 𝔥^{1/2} F 𝔥^{1/2}` with `‖F‖ ≤ 2 (ρ δ + s)`. -/
private theorem cont_sand {L J Φ : Matrix ι ι ℝ} (hL : L.IsSymm) {ρ δ s : ℝ} (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) (hJ : ∀ u : ι → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) L *ᵥ u)))
    (hΦ : ∀ u : ι → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2)
    (hs : 0 ≤ s) (hsmall : ρ * δ + s ≤ 1 / 2) {v : ι → ℂ} (hv : ∀ x, ‖v x‖ ≤ s) :
    IsUnit (pencil L J Φ v).det ∧ ∃ F : Matrix ι ι ℂ,
      (pencil L J Φ v)⁻¹ - resolvent L =
        (dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal ∧
      ‖F‖ ≤ 2 * (ρ * δ + s) := by
  obtain ⟨Y, G, Z, hCu, hCinv, -, hCDm, hDmC, hG, -, -, hDh1, hY1, hG1, -⟩ := cont_package hL
  obtain ⟨hDt, hDmul, hD0⟩ := cont_dpow_real hL
  have hmap1 : (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hDmDh : (dpow (-0.49) L).map Complex.ofReal * (dpow 0.49 L).map Complex.ofReal = 1 := by
    rw [← cont_map_mul, hDmul, show (-0.49 : ℝ) + 0.49 = 0 by norm_num, hD0, hmap1]
  have hDhDm : (dpow 0.49 L).map Complex.ofReal * (dpow (-0.49) L).map Complex.ofReal = 1 := by
    rw [← cont_map_mul, hDmul, show (0.49 : ℝ) + -0.49 = 0 by norm_num, hD0, hmap1]
  have hDmt : ((dpow (-0.49) L).map Complex.ofReal)ᵀ = (dpow (-0.49) L).map Complex.ofReal := by
    rw [← transpose_map, hDt]
  set C := resolvent L with hC
  set Dh := (dpow 0.49 L).map Complex.ofReal with hDh
  set Dm := (dpow (-0.49) L).map Complex.ofReal with hDm
  set Θ := Dh * ((J * Φ * Jᵀ).map Complex.ofReal - diagonal v) * Dh with hΘ
  have hpen : pencil L J Φ v = C⁻¹ + Dm * Θ * Dmᵀ := by
    have h1 : Dm * Θ * Dm = (J * Φ * Jᵀ).map Complex.ofReal - diagonal v := by
      rw [hΘ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDmDh, Matrix.one_mul, Matrix.mul_assoc,
        hDhDm, Matrix.mul_one]
    rw [hDmt, h1, hCinv, pencil]
    abel
  -- the norm of `Θ = 𝔇^{1/2} (J Φ Jᵀ - diag(v)) 𝔇^{1/2}`
  have hJD : ‖(Jᵀ * dpow 0.49 L).map Complex.ofReal‖ ≤ Real.sqrt ρ := by
    refine cont_map_opNorm_le (Real.sqrt_nonneg _) fun u => ?_
    have h := hJ (dpow 0.49 L *ᵥ u)
    have h1 : (dpow 0.49 L *ᵥ u) ⬝ᵥ (dpow (-0.98) L *ᵥ (dpow 0.49 L *ᵥ u)) =
        ∑ x, u x ^ 2 := by
      have hsym : ∀ y, (dpow 0.49 L *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (dpow 0.49 L *ᵥ y) := fun y => by
        rw [dotProduct_mulVec, ← mulVec_transpose, hDt]
      rw [hsym, mulVec_mulVec, mulVec_mulVec, hDmul, hDmul,
        show (0.49 : ℝ) + -0.98 + 0.49 = 0 by norm_num, hD0, one_mulVec]
      simp only [dotProduct, sq]
    rw [← mulVec_mulVec, Real.sq_sqrt hρ]
    rwa [h1] at h
  have hDJ : ‖(dpow 0.49 L * J).map Complex.ofReal‖ ≤ Real.sqrt ρ := by
    have h1 : dpow 0.49 L * J = (Jᵀ * dpow 0.49 L)ᵀ := by
      rw [transpose_mul, transpose_transpose, hDt]
    rw [h1, ← cont_conjTranspose_map, l2_opNorm_conjTranspose]
    exact hJD
  have hΦn : ‖Φ.map Complex.ofReal‖ ≤ δ := cont_map_opNorm_le hδ hΦ
  have hΘn : ‖Θ‖ ≤ ρ * δ + s := by
    have h1 : Θ = (dpow 0.49 L * J).map Complex.ofReal * Φ.map Complex.ofReal *
        (Jᵀ * dpow 0.49 L).map Complex.ofReal - Dh * diagonal v * Dh := by
      rw [hΘ, Matrix.mul_sub, Matrix.sub_mul, hDh]
      simp only [cont_map_mul, Matrix.mul_assoc]
    have h2 : ‖(dpow 0.49 L * J).map Complex.ofReal * Φ.map Complex.ofReal *
        (Jᵀ * dpow 0.49 L).map Complex.ofReal‖ ≤ ρ * δ := by
      calc _ ≤ ‖(dpow 0.49 L * J).map Complex.ofReal‖ * ‖Φ.map Complex.ofReal‖ *
            ‖(Jᵀ * dpow 0.49 L).map Complex.ofReal‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.sqrt ρ * δ * Real.sqrt ρ := by gcongr
        _ = ρ * δ := by
            rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt hρ]
    have h3 : ‖Dh * diagonal v * Dh‖ ≤ s := by
      calc _ ≤ ‖Dh‖ * ‖diagonal v‖ * ‖Dh‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * s * 1 := by
            gcongr
            rw [l2_opNorm_diagonal]
            exact (pi_norm_le_iff_of_nonneg hs).mpr hv
        _ = s := by ring
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add h2 h3)
  have hΘG : ‖Θ * G‖ ≤ 1 / 2 := by
    calc ‖Θ * G‖ ≤ ‖Θ‖ * ‖G‖ := norm_mul_le _ _
      _ ≤ (ρ * δ + s) * 1 := by gcongr
      _ ≤ 1 / 2 := by linarith
  obtain ⟨hKu, hKn⟩ := cont_neumann hΘG
  have hK' : IsUnit (1 + Θ * (Dmᵀ * C * Dm)).det := by
    rw [hDmt, hG]
    exact hKu
  have hw := wood C Dm Θ hCu hK'
  have hmul := wood_mul C Dm Θ hCu hK'
  rw [← hpen] at hw hmul
  refine ⟨isUnit_det_of_right_inverse hmul, -(Y * (1 + Θ * G)⁻¹ * Θ * Y), ?_, ?_⟩
  · rw [hw, hDmt, hG, hCDm, hDmC]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [norm_neg]
    calc ‖Y * (1 + Θ * G)⁻¹ * Θ * Y‖ ≤ ‖Y‖ * ‖(1 + Θ * G)⁻¹‖ * ‖Θ‖ * ‖Y‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact norm_mul_le _ _
      _ ≤ 1 * 2 * (ρ * δ + s) * 1 := by gcongr
      _ = 2 * (ρ * δ + s) := by ring

/-! ### Columns, diagonal entries and the derivative bound (15.12) -/

/-- Column norms: `Σ_z ‖(A B)_zx‖² ≤ ‖A‖² Σ_z ‖B_zx‖²`. -/
private theorem cont_col_le (A B : Matrix ι ι ℂ) (x : ι) :
    ∑ z, ‖(A * B) z x‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ z, ‖B z x‖ ^ 2 :=
  cont_sum_le_opNorm A (fun z => B z x)

/-- The column norm of `𝔥^{1/2}` is the diagonal of `𝔥`: `Σ_z (𝔥^{1/2})_zx² = 𝔥_xx`. -/
private theorem cont_colH {L : Matrix ι ι ℝ} (hL : L.IsSymm) (x : ι) :
    ∑ z, ‖((dpow 0.51 L).map Complex.ofReal) z x‖ ^ 2 = dpow 1.02 L x x := by
  obtain ⟨hDt, hDmul, -⟩ := cont_dpow_real hL
  rw [show (1.02 : ℝ) = 0.51 + 0.51 by norm_num, ← hDmul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : dpow 0.51 L x z = dpow 0.51 L z x := by
    conv_lhs => rw [← hDt]
    rfl
  rw [map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, h, sq]

omit [DecidableEq ι] in
/-- Cauchy–Schwarz in the form `Σ ‖a_z‖ ‖b_z‖ ≤ M` when `(Σ ‖a‖²)(Σ ‖b‖²) ≤ M²`. -/
private theorem cont_sum_norm_mul_le {a b : ι → ℂ} {A B M : ℝ} (hM : 0 ≤ M)
    (ha : ∑ z, ‖a z‖ ^ 2 ≤ A) (hb : ∑ z, ‖b z‖ ^ 2 ≤ B) (hAB : A * B ≤ M ^ 2) :
    ∑ z, ‖a z‖ * ‖b z‖ ≤ M := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖a z‖) (fun z => ‖b z‖)
  have hA : 0 ≤ ∑ z, ‖a z‖ ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hB : 0 ≤ ∑ z, ‖b z‖ ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have h2 : (∑ z, ‖a z‖ * ‖b z‖) ^ 2 ≤ M ^ 2 :=
    h1.trans ((mul_le_mul ha hb hB (hA.trans ha)).trans hAB)
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun z _ => by positivity) hM
    two_ne_zero).mp h2

/-- The diagonal of a sandwich: `|(𝔥^{1/2} F 𝔥^{1/2})_xx| ≤ ‖F‖ 𝔥_xx`. -/
private theorem cont_diag {L : Matrix ι ι ℝ} (hL : L.IsSymm) (F : Matrix ι ι ℂ) (x : ι) :
    ‖((dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal) x x‖ ≤
      ‖F‖ * dpow 1.02 L x x := by
  obtain ⟨hDt, -, -⟩ := cont_dpow_real hL
  set H := (dpow 0.51 L).map Complex.ofReal with hH
  have hHt : ∀ y z, H y z = H z y := fun y z => by
    rw [hH, map_apply, map_apply]
    conv_lhs => rw [← hDt]
    rfl
  set h : ι → ℂ := fun z => H z x with hh
  have h1 : (H * F * H) x x = ∑ y, h y * (F *ᵥ h) y := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, hh]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hHt x y]
    ring
  have hN : ∑ z, ‖h z‖ ^ 2 = dpow 1.02 L x x := cont_colH hL x
  have hN0 : 0 ≤ ∑ z, ‖h z‖ ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  rw [h1, ← hN]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact cont_sum_norm_mul_le (by positivity) le_rfl (cont_sum_le_opNorm F h) (by ring_nf; rfl)

/-- The pencil of symmetric `L` and `Φ` is symmetric. -/
private theorem cont_pencil_transpose {L J Φ : Matrix ι ι ℝ} (hL : L.IsSymm) (hΦ : Φ.IsSymm)
    (v : ι → ℂ) : (pencil L J Φ v)ᵀ = pencil L J Φ v := by
  unfold pencil
  rw [transpose_sub, transpose_add, transpose_sub, ← transpose_map, ← transpose_map, hL.eq,
    transpose_mul, transpose_mul, transpose_transpose, hΦ.eq, transpose_smul, transpose_one,
    diagonal_transpose, Matrix.mul_assoc]

/-- The derivative bound (15.12) [co:der] in difference form on the supremum norm: if
`L_1(v) - C = 𝔥^{1/2} F 𝔥^{1/2}`, `L_1(v') - C = 𝔥^{1/2} F' 𝔥^{1/2}`, `‖F‖, ‖F'‖ ≤ φ` and
`𝔥_xx ≤ c₇ w_x`, then
`|Ψ_x(v) - Ψ_x(v') - (𝒬 (v - v'))_x| ≤ c₇ (2φ + φ²) ‖v - v'‖_∞`. -/
private theorem cont_lip {L J Φ : Matrix ι ι ℝ} (hL : L.IsSymm) (hΦ : Φ.IsSymm) {w : ι → ℝ}
    (hw : ∀ x, 0 < w x) {c₇ φ : ℝ} (hφ : 0 ≤ φ) (h𝔥 : ∀ x, dpow 1.02 L x x ≤ c₇ * w x)
    {v v' : ι → ℂ} (hv : IsUnit (pencil L J Φ v).det) (hv' : IsUnit (pencil L J Φ v').det)
    {F F' : Matrix ι ι ℂ}
    (hF : (pencil L J Φ v)⁻¹ - resolvent L =
      (dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal)
    (hF' : (pencil L J Φ v')⁻¹ - resolvent L =
      (dpow 0.51 L).map Complex.ofReal * F' * (dpow 0.51 L).map Complex.ofReal)
    (hFn : ‖F‖ ≤ φ) (hFn' : ‖F'‖ ≤ φ) (x : ι) :
    ‖fieldMap L J Φ w v x - fieldMap L J Φ w v' x - (transfer L w *ᵥ (v - v')) x‖ ≤
      c₇ * (2 * φ + φ ^ 2) * ‖v - v'‖ := by
  obtain ⟨-, G, Z, -, -, hCt, -, -, -, hCZ, hH1, -, -, -, hZ1⟩ := cont_package hL
  set H := (dpow 0.51 L).map Complex.ofReal with hH
  set C := resolvent L with hC
  set A := (pencil L J Φ v)⁻¹ with hA
  set A' := (pencil L J Φ v')⁻¹ with hA'
  set d := v - v' with hd
  have hwx := hw x
  -- the resolvent identity `L_1(v) - L_1(v') = L_1(v) diag(v - v') L_1(v')`
  have hdiff : A - A' = A * diagonal d * A' := by
    have h1 : pencil L J Φ v' - pencil L J Φ v = diagonal d := by
      unfold pencil
      rw [hd, show diagonal (v - v') = diagonal v - diagonal v' from (diagonal_sub v v').symm]
      abel
    rw [← h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hA', mul_nonsing_inv _ hv',
      Matrix.mul_one, hA, nonsing_inv_mul _ hv, Matrix.one_mul]
  have hAt : ∀ y z, A y z = A z y := fun y z => by
    have h := congrFun (congrFun (congrArg Matrix.transpose
      (transpose_nonsing_inv (pencil L J Φ v))) z) y
    rw [transpose_transpose, cont_pencil_transpose hL hΦ] at h
    exact h.symm
  have hCs : ∀ y z, C y z = C z y := fun y z => by
    conv_lhs => rw [← hCt]
    rfl
  -- the numerator
  set M := A - C with hM
  set M' := A' - C with hM'
  have hnum : fieldMap L J Φ w v x - fieldMap L J Φ w v' x - (transfer L w *ᵥ d) x =
      (∑ z, (C z x * M' z x + M z x * C z x + M z x * M' z x) * d z) / (w x : ℂ) := by
    have hwne : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwx.ne'
    have h1 : (A - A') x x = ∑ z, A z x * A' z x * d z := by
      rw [hdiff, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_diagonal, hAt x z]
      ring
    have h2 : (transfer L w *ᵥ d) x = (∑ z, C z x ^ 2 * d z) / (w x : ℂ) := by
      simp only [transfer, mulVec, dotProduct, of_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hC, hCs x z]
      ring
    simp only [fieldMap]
    rw [h2, ← sub_div, ← sub_div, ← hA, ← hA', ← hC]
    congr 1
    rw [show (A - C) x x - (A' - C) x x = (A - A') x x by simp, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hM, hM']
    simp only [Matrix.sub_apply]
    ring
  -- column bounds
  have hNH : ∑ z, ‖H z x‖ ^ 2 ≤ c₇ * w x := (cont_colH hL x).trans_le (h𝔥 x)
  have hW0 : 0 ≤ c₇ * w x := (Finset.sum_nonneg fun z _ => sq_nonneg _).trans hNH
  have hNC : ∑ z, ‖C z x‖ ^ 2 ≤ c₇ * w x := by
    calc ∑ z, ‖C z x‖ ^ 2 = ∑ z, ‖(Z * H) z x‖ ^ 2 := by rw [← hCZ]
      _ ≤ ‖Z‖ ^ 2 * ∑ z, ‖H z x‖ ^ 2 := cont_col_le Z H x
      _ ≤ 1 * (c₇ * w x) := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hZ1
      _ = c₇ * w x := one_mul _
  have hNM : ∀ (N : Matrix ι ι ℂ) (FN : Matrix ι ι ℂ), N = H * FN * H → ‖FN‖ ≤ φ →
      ∑ z, ‖N z x‖ ^ 2 ≤ φ ^ 2 * (c₇ * w x) := by
    intro N FN hN hFN
    calc ∑ z, ‖N z x‖ ^ 2 = ∑ z, ‖(H * FN * H) z x‖ ^ 2 := by rw [hN]
      _ ≤ ‖H * FN‖ ^ 2 * ∑ z, ‖H z x‖ ^ 2 := cont_col_le _ H x
      _ ≤ φ ^ 2 * (c₇ * w x) := by
          gcongr
          calc ‖H * FN‖ ≤ ‖H‖ * ‖FN‖ := norm_mul_le _ _
            _ ≤ 1 * φ := by gcongr
            _ = φ := one_mul _
  have hNMv := hNM M F hF hFn
  have hNMv' := hNM M' F' hF' hFn'
  have hs1 : ∑ z, ‖C z x‖ * ‖M' z x‖ ≤ φ * (c₇ * w x) :=
    cont_sum_norm_mul_le (by positivity) hNC hNMv' (by ring_nf; rfl)
  have hs2 : ∑ z, ‖M z x‖ * ‖C z x‖ ≤ φ * (c₇ * w x) :=
    cont_sum_norm_mul_le (by positivity) hNMv hNC (by ring_nf; rfl)
  have hs3 : ∑ z, ‖M z x‖ * ‖M' z x‖ ≤ φ ^ 2 * (c₇ * w x) :=
    cont_sum_norm_mul_le (by positivity) hNMv hNMv' (by ring_nf; rfl)
  have hdz : ∀ z, ‖d z‖ ≤ ‖d‖ := fun z => norm_le_pi_norm d z
  have hsum : ‖∑ z, (C z x * M' z x + M z x * C z x + M z x * M' z x) * d z‖ ≤
      ‖d‖ * ((2 * φ + φ ^ 2) * (c₇ * w x)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z, ‖(C z x * M' z x + M z x * C z x + M z x * M' z x) * d z‖
        ≤ ∑ z, (‖C z x‖ * ‖M' z x‖ + ‖M z x‖ * ‖C z x‖ + ‖M z x‖ * ‖M' z x‖) * ‖d‖ := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul]
          refine mul_le_mul ?_ (hdz z) (norm_nonneg _) (by positivity)
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ = ‖d‖ * ((∑ z, ‖C z x‖ * ‖M' z x‖) + (∑ z, ‖M z x‖ * ‖C z x‖) +
            ∑ z, ‖M z x‖ * ‖M' z x‖) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
      _ ≤ ‖d‖ * ((2 * φ + φ ^ 2) * (c₇ * w x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith
  rw [hnum, norm_div, Complex.norm_real, Real.norm_of_nonneg hwx.le, div_le_iff₀ hwx]
  calc _ ≤ ‖d‖ * ((2 * φ + φ ^ 2) * (c₇ * w x)) := hsum
    _ = c₇ * (2 * φ + φ ^ 2) * ‖d‖ * w x := by ring

/-- Proposition 9 [co:jump], continuation of the diagonal equation with (15.11) [co:sand]:
there is `C₀(C₇)` such that, if `J Jᵀ ⪯ ρ 𝔇⁻¹`, `‖Φ‖ ≤ δ`, `𝔥_xx ≤ C₇ K c_x`,
`‖(Id - 𝒬)⁻¹‖_∞ ≤ K_Q`, `C₀ K_Q ρ (δ + t) ≤ 1` and `C₀ K_Q ρ δ ≤ t`, then the equation
`u = Ψ(u)` has a unique solution with `‖u‖_∞ ≤ t`, `1 + Im u > 0`, and
`L_1(u) - C = 𝔥^{1/2} F 𝔥^{1/2}` with `‖F‖ ≤ 4 ρ (δ + t)`. -/
theorem continuation (C₇ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (L J Φ : Matrix ι ι ℝ) (w : ι → ℝ) (ρ δ t KQ : ℝ),
      L.IsSymm → Φ.IsSymm → (∀ x, 0 < w x) → 1 ≤ ρ → 0 ≤ δ → 0 ≤ t → 1 ≤ KQ →
      (∀ u : ι → ℝ, ∑ x, (Jᵀ *ᵥ u) x ^ 2 ≤ ρ * (u ⬝ᵥ (dpow (-0.98) L *ᵥ u))) →
      (∀ u : ι → ℝ, ∑ x, (Φ *ᵥ u) x ^ 2 ≤ δ ^ 2 * ∑ x, u x ^ 2) →
      (∀ x, dpow 1.02 L x x ≤ C₇ * w x) →
      (∀ (f : ι → ℂ) (B : ℝ), (∀ x, ‖((1 - transfer L w) *ᵥ f) x‖ ≤ B) →
        ∀ x, ‖f x‖ ≤ KQ * B) →
      C₀ * KQ * ρ * (δ + t) ≤ 1 → C₀ * KQ * ρ * δ ≤ t →
      ∃ u : ι → ℂ, (∀ x, ‖u x‖ ≤ t) ∧ (∀ x, 0 < 1 + (u x).im) ∧
        fieldMap L J Φ w u = u ∧
        (∀ v : ι → ℂ, (∀ x, ‖v x‖ ≤ t) → fieldMap L J Φ w v = v → v = u) ∧
        IsUnit (pencil L J Φ u).det ∧
        ∃ F : Matrix ι ι ℂ,
          (pencil L J Φ u)⁻¹ - resolvent L =
            (dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal ∧
          ∀ f : ι → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ (4 * ρ * (δ + t)) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  refine ⟨24 * max C₇ 0 + 4, by positivity, ?_⟩
  intro ι _ _ L J Φ w ρ δ t KQ hL hΦs hw hρ hδ ht hKQ hJ hΦ h𝔥 hQ hc1 hc2
  set c₇ := max C₇ 0 with hc₇
  have hc₇0 : 0 ≤ c₇ := le_max_right _ _
  have h𝔥' : ∀ x, dpow 1.02 L x x ≤ c₇ * w x := fun x =>
    (h𝔥 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x).le)
  have hρ0 : 0 ≤ ρ := by linarith
  -- the scalar conditions
  set X := ρ * (δ + t) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hY : (24 * c₇ + 4) * (KQ * X) ≤ 1 := by
    calc (24 * c₇ + 4) * (KQ * X) = (24 * c₇ + 4) * KQ * ρ * (δ + t) := by ring
      _ ≤ 1 := hc1
  have hXY : X ≤ KQ * X := le_mul_of_one_le_left hX0 hKQ
  have hcY : 0 ≤ c₇ * (KQ * X) := by positivity
  have hX4 : X ≤ 1 / 4 := by nlinarith
  have hsmall : ρ * δ + t ≤ 1 / 2 := by nlinarith
  have hsmall0 : ρ * δ + 0 ≤ 1 / 2 := by nlinarith
  set φ := 2 * X with hφ
  have hφ0 : 0 ≤ φ := by positivity
  have hlipc : KQ * (c₇ * (2 * φ + φ ^ 2)) ≤ 1 / 2 := by
    have h1 : φ ^ 2 ≤ φ := by nlinarith
    have h2 : KQ * (c₇ * (2 * φ + φ ^ 2)) ≤ 6 * (c₇ * (KQ * X)) := by
      have : 0 ≤ KQ * c₇ := by positivity
      nlinarith
    nlinarith
  have hT0c : KQ * (c₇ * (2 * (ρ * δ + 0))) ≤ t / 2 := by
    have h1 : (24 * c₇ + 4) * (KQ * (ρ * δ)) ≤ t := by
      calc (24 * c₇ + 4) * (KQ * (ρ * δ)) = (24 * c₇ + 4) * KQ * ρ * δ := by ring
        _ ≤ t := hc2
    have h2 : 0 ≤ c₇ * (KQ * (ρ * δ)) := by positivity
    have h3 : 0 ≤ KQ * (ρ * δ) := by positivity
    nlinarith
  -- the inverse of `1 - 𝒬` on the supremum norm
  set Q := transfer L w with hQdef
  have hQdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨f, hf0, hf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hf0 (funext fun x => ?_)
    have h := hQ f 0 (fun y => by rw [hf]; simp) x
    rw [mul_zero] at h
    simpa using h
  set R := (1 - Q)⁻¹ with hR
  have hRQ : R * (1 - Q) = 1 := nonsing_inv_mul _ hQdet
  have hQR : (1 - Q) * R = 1 := mul_nonsing_inv _ hQdet
  have hRn : ∀ g : ι → ℂ, ‖R *ᵥ g‖ ≤ KQ * ‖g‖ := by
    intro g
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x =>
      hQ (R *ᵥ g) ‖g‖ (fun y => ?_) x
    rw [mulVec_mulVec, hQR, one_mulVec]
    exact norm_le_pi_norm g y
  -- the sandwich form on the ball `‖v‖_∞ ≤ t`
  have hball : ∀ v : ι → ℂ, ‖v‖ ≤ t → IsUnit (pencil L J Φ v).det ∧ ∃ F : Matrix ι ι ℂ,
      (pencil L J Φ v)⁻¹ - resolvent L =
        (dpow 0.51 L).map Complex.ofReal * F * (dpow 0.51 L).map Complex.ofReal ∧ ‖F‖ ≤ φ := by
    intro v hv
    obtain ⟨hu, F, hF, hFn⟩ := cont_sand hL hρ0 hδ hJ hΦ ht hsmall
      (fun x => (norm_le_pi_norm v x).trans hv)
    refine ⟨hu, F, hF, hFn.trans ?_⟩
    rw [hφ, hXdef]
    nlinarith
  -- the map `T(v) = (1 - 𝒬)⁻¹ (Ψ(v) - 𝒬 v)`
  set T : (ι → ℂ) → (ι → ℂ) := fun v => R *ᵥ (fieldMap L J Φ w v - Q *ᵥ v) with hT
  have hTlip : ∀ v v' : ι → ℂ, ‖v‖ ≤ t → ‖v'‖ ≤ t → ‖T v - T v'‖ ≤ 1 / 2 * ‖v - v'‖ := by
    intro v v' hv hv'
    obtain ⟨hu, F, hF, hFn⟩ := hball v hv
    obtain ⟨hu', F', hF', hFn'⟩ := hball v' hv'
    have h1 : T v - T v' = R *ᵥ (fieldMap L J Φ w v - fieldMap L J Φ w v' - Q *ᵥ (v - v')) := by
      simp only [hT]
      rw [← mulVec_sub, mulVec_sub Q]
      congr 1
      abel
    have h2 : ‖fieldMap L J Φ w v - fieldMap L J Φ w v' - Q *ᵥ (v - v')‖ ≤
        c₇ * (2 * φ + φ ^ 2) * ‖v - v'‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x =>
        cont_lip hL hΦs hw hφ0 h𝔥' hu hu' hF hF' hFn hFn' x
    rw [h1]
    calc _ ≤ KQ * ‖fieldMap L J Φ w v - fieldMap L J Φ w v' - Q *ᵥ (v - v')‖ := hRn _
      _ ≤ KQ * (c₇ * (2 * φ + φ ^ 2) * ‖v - v'‖) := by gcongr
      _ = KQ * (c₇ * (2 * φ + φ ^ 2)) * ‖v - v'‖ := by ring
      _ ≤ 1 / 2 * ‖v - v'‖ := by gcongr
  have hT0 : ‖T 0‖ ≤ t / 2 := by
    obtain ⟨-, F, hF, hFn⟩ := cont_sand hL hρ0 hδ hJ hΦ le_rfl hsmall0
      (v := 0) (fun x => by simp)
    have hΨ0 : ‖fieldMap L J Φ w 0‖ ≤ c₇ * (2 * (ρ * δ + 0)) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
      have hwx := hw x
      simp only [fieldMap]
      rw [hF, norm_div, Complex.norm_real, Real.norm_of_nonneg hwx.le, div_le_iff₀ hwx]
      calc _ ≤ ‖F‖ * dpow 1.02 L x x := cont_diag hL F x
        _ ≤ (2 * (ρ * δ + 0)) * (c₇ * w x) := mul_le_mul hFn (h𝔥' x)
            (le_trans (by positivity) (cont_colH hL x).le) (by positivity)
        _ = c₇ * (2 * (ρ * δ + 0)) * w x := by ring
    calc ‖T 0‖ = ‖R *ᵥ fieldMap L J Φ w 0‖ := by simp [hT]
      _ ≤ KQ * ‖fieldMap L J Φ w 0‖ := hRn _
      _ ≤ KQ * (c₇ * (2 * (ρ * δ + 0))) := by gcongr
      _ ≤ t / 2 := hT0c
  have hTmaps : ∀ v : ι → ℂ, ‖v‖ ≤ t → ‖T v‖ ≤ t := by
    intro v hv
    have h1 := hTlip v 0 hv (by simpa using ht)
    rw [sub_zero] at h1
    calc ‖T v‖ = ‖T 0 + (T v - T 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖T 0‖ + ‖T v - T 0‖ := norm_add_le _ _
      _ ≤ t / 2 + 1 / 2 * t := add_le_add hT0 (h1.trans (by gcongr))
      _ = t := by ring
  have hfix : ∀ v : ι → ℂ, fieldMap L J Φ w v = v ↔ T v = v := by
    intro v
    constructor
    · intro h
      simp only [hT]
      have h1 : v - Q *ᵥ v = (1 - Q) *ᵥ v := by rw [sub_mulVec, one_mulVec]
      rw [h, h1, mulVec_mulVec, hRQ, one_mulVec]
    · intro h
      have h1 := congrArg (fun g => (1 - Q) *ᵥ g) h
      simp only [hT] at h1
      rw [mulVec_mulVec, hQR, one_mulVec, sub_mulVec, one_mulVec] at h1
      exact sub_left_inj.mp h1
  -- Banach's fixed point theorem on the closed ball
  set S := Metric.closedBall (0 : ι → ℂ) t with hS
  have hmem : ∀ v : ι → ℂ, v ∈ S ↔ ‖v‖ ≤ t := fun v => by
    rw [hS, Metric.mem_closedBall, dist_zero_right]
  have : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty S := ⟨⟨0, (hmem 0).mpr (by simpa using ht)⟩⟩
  set TS : S → S := fun v => ⟨T v, (hmem _).mpr (hTmaps v ((hmem v).mp v.property))⟩ with hTS
  have hcon : ContractingWith (1 / 2 : NNReal) TS := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have := hTlip a b ((hmem a).mp a.property) ((hmem b).mp b.property)
    simpa [hTS] using this
  set uS := ContractingWith.fixedPoint TS hcon with huS
  have huT : T uS = uS := congrArg Subtype.val hcon.fixedPoint_isFixedPt
  have hut : ‖(uS : ι → ℂ)‖ ≤ t := (hmem _).mp uS.property
  have hut' : ∀ x, ‖(uS : ι → ℂ) x‖ ≤ t := fun x => (norm_le_pi_norm _ x).trans hut
  obtain ⟨hu, F, hF, hFn⟩ := hball uS hut
  refine ⟨uS, hut', fun x => ?_, (hfix _).mpr huT, fun v hv hvfix => ?_, hu, F, hF, fun f => ?_⟩
  · have h1 := (Complex.abs_im_le_norm ((uS : ι → ℂ) x)).trans (hut' x)
    have h2 : t ≤ 1 / 4 := by
      have : t ≤ X := by rw [hXdef]; nlinarith
      linarith
    have h3 := neg_abs_le ((uS : ι → ℂ) x).im
    linarith
  · have hvt : ‖v‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).mpr hv
    have h1 := hTlip v uS hvt hut
    rw [(hfix v).mp hvfix, huT] at h1
    have h2 : ‖v - uS‖ = 0 := le_antisymm (by linarith [norm_nonneg (v - uS)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  · refine (cont_sum_le_opNorm F f).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun x _ => sq_nonneg _))
    refine pow_le_pow_left₀ (norm_nonneg _) (hFn.trans ?_) 2
    rw [hφ, hXdef]
    nlinarith

end Continuation

end Anderson2D.CommonJump
