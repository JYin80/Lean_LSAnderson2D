module

public import Anderson2D.Evol.PassiveTools

/-!
# The mixed bound and the reduction of the passive bounds

The mixed bound of §13.10 for a nonnegative Hermitian matrix with diagonal controlled by
positive weights, and the reduction of the three passive bounds (13.6) to the diagonal of
`N_ω` through the functional calculus of `C = (R − iI)⁻¹`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- Cauchy–Schwarz for counting vectors: `|⟨u, v⟩|² ≤ ‖u‖²‖v‖²`. -/
private theorem pr_dot (u v : Site l → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ a, ‖u a‖ ^ 2) * ∑ a, ‖v a‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))
    (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ ^ 2 = ∑ a, ‖u a‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- `⟨v, v⟩ = ‖v‖²` for counting vectors. -/
private theorem pr_self (v : Site l → ℂ) : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- The Gram form: `⟨v, M*Mv⟩ = ‖Mv‖²`. -/
private theorem pr_gram (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = ((∑ a, ‖(M *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, pr_self]

/-- Cauchy–Schwarz for a Gram form: `|⟨u, M*Mv⟩|² ≤ ⟨u, M*Mu⟩⟨v, M*Mv⟩`. -/
private theorem pr_cs (M : Matrix (Site l) (Site l) ℂ) (u v : Site l → ℂ) :
    ‖star u ⬝ᵥ ((Mᴴ * M) *ᵥ v)‖ ^ 2 ≤
      (star u ⬝ᵥ ((Mᴴ * M) *ᵥ u)).re * (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re := by
  rw [pr_gram M u, pr_gram M v, Complex.ofReal_re, Complex.ofReal_re]
  have e : star u ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [e]
  exact pr_dot _ _

/-- Products in a unitary eigenbasis: `(UaU*)(UbU*) = U(ab)U*`. -/
private theorem pr_mul (U : Matrix (Site l) (Site l) ℂ) (hU : star U * U = 1)
    (a b : Site l → ℂ) :
    U * diagonal a * star U * (U * diagonal b * star U) = U * diagonal (a * b) * star U := by
  calc _ = U * diagonal a * (star U * U) * diagonal b * star U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
        rfl

/-- The adjoint in a unitary eigenbasis: `(UaU*)* = U ā U*`. -/
private theorem pr_conj (U : Matrix (Site l) (Site l) ℂ) (a : Site l → ℂ) :
    (U * diagonal a * star U)ᴴ = U * diagonal (star a) * star U := by
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, star_eq_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Differences in a unitary eigenbasis. -/
private theorem pr_sub (U : Matrix (Site l) (Site l) ℂ) (a b : Site l → ℂ) :
    U * diagonal a * star U - U * diagonal b * star U = U * diagonal (a - b) * star U := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  rfl

/-- Scalar multiples in a unitary eigenbasis. -/
private theorem pr_smul (U : Matrix (Site l) (Site l) ℂ) (c : ℂ) (a : Site l → ℂ) :
    c • (U * diagonal a * star U) = U * diagonal (c • a) * star U := by
  rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The identity in a unitary eigenbasis. -/
private theorem pr_one (U : Matrix (Site l) (Site l) ℂ) (hU : U * star U = 1) :
    U * diagonal (1 : Site l → ℂ) * star U = 1 := by
  rw [show diagonal (1 : Site l → ℂ) = 1 from diagonal_one, Matrix.mul_one, hU]

/-- A shift by a scalar in a unitary eigenbasis: `UaU* − cI = U(a − c)U*`. -/
private theorem pr_shift (U : Matrix (Site l) (Site l) ℂ) (hU : U * star U = 1)
    (a : Site l → ℂ) (c : ℂ) :
    U * diagonal a * star U - c • (1 : Matrix (Site l) (Site l) ℂ) =
      U * diagonal (fun k => a k - c) * star U := by
  rw [← pr_one U hU, pr_smul, pr_sub,
    show a - c • (1 : Site l → ℂ) = fun k => a k - c from funext fun k => by simp]

/-- The inverse in a unitary eigenbasis: if `a_k b_k = 1`, then `(UaU*)⁻¹ = UbU*`. -/
private theorem pr_inv (U : Matrix (Site l) (Site l) ℂ) (hU : star U * U = 1)
    (hU' : U * star U = 1) (a b : Site l → ℂ) (hab : ∀ k, a k * b k = 1) :
    (U * diagonal a * star U)⁻¹ = U * diagonal b * star U := by
  apply Matrix.inv_eq_right_inv
  rw [pr_mul U hU, ← pr_one U hU', show a * b = 1 from funext hab]

/-- The quadratic form in a unitary eigenbasis: `⟨v, UaU*v⟩ = Σ_k a_k |(U*v)_k|²`. -/
private theorem pr_quad (U : Matrix (Site l) (Site l) ℂ) (a v : Site l → ℂ) :
    star v ⬝ᵥ ((U * diagonal a * star U) *ᵥ v) =
      ∑ k, a k * ((‖(star U *ᵥ v) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have e : star v ᵥ* U = star (star U *ᵥ v) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [e, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_pow]

/-- The diagonal in a unitary eigenbasis for real eigenvalue data:
`Re (UgU*)_xx = Σ_k g_k |U_xk|²`. -/
private theorem pr_diagRe (U : Matrix (Site l) (Site l) ℂ) (g : Site l → ℝ) (x : Site l) :
    ((U * diagonal (fun k => ((g k : ℝ) : ℂ)) * star U) x x).re = ∑ k, g k * ‖U x k‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, Matrix.star_apply, mul_right_comm, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- A real function of a Hermitian matrix in a unitary eigenbasis with values in `[0, t]`: it is
Hermitian, nonnegative, and of operator norm at most `t`. -/
private theorem pr_real (U : Matrix (Site l) (Site l) ℂ) (hU : star U * U = 1)
    (hU' : U * star U = 1) (g : Site l → ℝ) (t : ℝ) (hg0 : ∀ k, 0 ≤ g k) (hgt : ∀ k, g k ≤ t) :
    (U * diagonal (fun k => ((g k : ℝ) : ℂ)) * star U).IsHermitian ∧
    (∀ v : Site l → ℂ,
      0 ≤ (star v ⬝ᵥ ((U * diagonal (fun k => ((g k : ℝ) : ℂ)) * star U) *ᵥ v)).re) ∧
    OpNormLe (U * diagonal (fun k => ((g k : ℝ) : ℂ)) * star U) t := by
  have hstar : star (fun k => ((g k : ℝ) : ℂ)) = fun k => ((g k : ℝ) : ℂ) := by
    funext k
    simp [Complex.conj_ofReal]
  have hH : (U * diagonal (fun k => ((g k : ℝ) : ℂ)) * star U).IsHermitian := by
    rw [IsHermitian, pr_conj, hstar]
  refine ⟨hH, fun v => ?_, fun v => ?_⟩
  · rw [pr_quad, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hg0 k) (sq_nonneg _)
  · have ht : 0 ≤ t := (hg0 0).trans (hgt 0)
    have h1 := pr_gram (U * diagonal (fun k => ((g k : ℝ) : ℂ)) * star U) v
    rw [hH.eq, pr_mul U hU, pr_quad] at h1
    have h2 := pr_quad U 1 v
    rw [pr_one U hU', one_mulVec, pr_self] at h2
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.re h2
    simp only [Complex.re_sum, Complex.ofReal_re, Pi.mul_apply, Pi.one_apply,
      ← Complex.ofReal_mul, one_mul] at e1 e2
    rw [← e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hg0 k, hgt k]

open scoped ComplexOrder in
/-- The Cauchy–Schwarz inequality of a nonnegative Hermitian matrix:
`|⟨u, Nv⟩|² ≤ ⟨u, Nu⟩⟨v, Nv⟩`. -/
private theorem pr_csPos (N : Matrix (Site l) (Site l) ℂ) (hN : N.IsHermitian)
    (hpos : ∀ v : Site l → ℂ, 0 ≤ (star v ⬝ᵥ (N *ᵥ v)).re) (u v : Site l → ℂ) :
    ‖star u ⬝ᵥ (N *ᵥ v)‖ ^ 2 ≤ (star u ⬝ᵥ (N *ᵥ u)).re * (star v ⬝ᵥ (N *ᵥ v)).re := by
  classical
  have hpsd : N.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hN, fun x => ?_⟩
    rw [Complex.nonneg_iff]
    exact ⟨hpos x, (hN.im_star_dotProduct_mulVec_self x).symm⟩
  set U : Matrix (Site l) (Site l) ℂ := (hN.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
    with hUdef
  have hU : star U * U = 1 := by
    rw [hUdef, ← Unitary.coe_star]
    exact Unitary.coe_star_mul_self _
  have hspec : N = U * diagonal (fun k => ((hN.eigenvalues k : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hN.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  set B := U * diagonal (fun k => ((Real.sqrt (hN.eigenvalues k) : ℝ) : ℂ)) * star U with hB
  have hNB : N = Bᴴ * B := by
    refine hspec.trans ?_
    have e : (star fun k => ((Real.sqrt (hN.eigenvalues k) : ℝ) : ℂ)) *
        (fun k => ((Real.sqrt (hN.eigenvalues k) : ℝ) : ℂ)) =
        fun k => ((hN.eigenvalues k : ℝ) : ℂ) := by
      funext k
      simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpsd.eigenvalues_nonneg k)]
    rw [hB, pr_conj, pr_mul U hU, e]
  rw [hNB]
  exact pr_cs B u v

/-- `star e_a ⬝ᵥ w = w_a` for the unit vector `e_a`. -/
private theorem pr_single (a : Site l) (w : Site l → ℂ) :
    star (Pi.single a (1 : ℂ) : Site l → ℂ) ⬝ᵥ w = w a := by
  classical
  have e : star (Pi.single a (1 : ℂ) : Site l → ℂ) = Pi.single a (1 : ℂ) := by
    funext b
    by_cases h : b = a
    · subst h
      simp
    · simp [h]
  rw [e, single_one_dotProduct]

/-- The imaginary part of `(μ − iω)⁻¹` for real `μ` and `ω > 0`:
`((μ − iω)⁻¹ − conj (μ − iω)⁻¹)/(2i) = ω/(μ² + ω²)`. -/
private theorem pr_im (μ w : ℝ) (hw : 0 < w) :
    (2 * Complex.I)⁻¹ * (((μ : ℂ) - Complex.I * w)⁻¹ - star (((μ : ℂ) - Complex.I * w)⁻¹)) =
      ((w / (μ ^ 2 + w ^ 2) : ℝ) : ℂ) := by
  have hd : (μ ^ 2 + w ^ 2 : ℝ) ≠ 0 := by positivity
  have hdC : ((μ : ℂ) - Complex.I * w) * ((μ : ℂ) + Complex.I * w) = ((μ ^ 2 + w ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h1 : (μ : ℂ) - Complex.I * w ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdC
    exact hd (by exact_mod_cast hdC.symm)
  have h2 : (μ : ℂ) + Complex.I * w ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdC
    exact hd (by exact_mod_cast hdC.symm)
  have hs : star (((μ : ℂ) - Complex.I * w)⁻¹) = ((μ : ℂ) + Complex.I * w)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hdC' : ((μ ^ 2 + w ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [hs, inv_sub_inv h1 h2, hdC,
    show (μ : ℂ) + Complex.I * w - ((μ : ℂ) - Complex.I * w) = 2 * Complex.I * w by ring,
    Complex.ofReal_div]
  field_simp

/-- `|(μ − i)⁻¹|² = 1/(1 + μ²)` for real `μ`. -/
private theorem pr_abs (μ : ℝ) :
    star (((μ : ℂ) - Complex.I)⁻¹) * ((μ : ℂ) - Complex.I)⁻¹ = ((1 / (1 + μ ^ 2) : ℝ) : ℂ) := by
  have e : Complex.normSq ((μ : ℂ) - Complex.I) = 1 + μ ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_inv, inv_pow,
    ← Complex.normSq_eq_norm_sq, e, one_div]

/-- The dyadic term of the last bound of (13.6) at `t = 1/(1 + μ²)`:
`2^j t/(1 + (4^j − 1)t) = 2^j/(μ² + 4^j)`. -/
private theorem pr_dyad (μ : ℝ) (j : ℕ) :
    (2 : ℝ) ^ j * (1 / (1 + μ ^ 2)) / (1 + (4 ^ j - 1) * (1 / (1 + μ ^ 2))) =
      (2 : ℝ) ^ j / (μ ^ 2 + ((2 : ℝ) ^ j) ^ 2) := by
  have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h1 : (0 : ℝ) < 1 + μ ^ 2 := by positivity
  have h2 : (0 : ℝ) < μ ^ 2 + 4 ^ j := by positivity
  have e : 1 + (4 ^ j - 1) * (1 / (1 + μ ^ 2)) = (μ ^ 2 + 4 ^ j) / (1 + μ ^ 2) := by
    field_simp
    ring
  rw [e, h4]
  field_simp

/-- The constant of the last bound of (13.6): `5·2^{.02} Σ_{j ≤ J} 2^{−.02j} ≤ 371`. -/
private theorem pr_geom (J : ℕ) :
    5 * 2 ^ (0.02 : ℝ) * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (-(0.02 : ℝ) * j) ≤ 371 := by
  set r := (2 : ℝ) ^ (0.02 : ℝ) with hr
  have hr1 : 1.0139 ≤ r := by
    by_contra h
    push Not at h
    have h50 : r ^ 50 = 2 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : r ^ 50 < 1.0139 ^ 50 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [h50] at h3
    norm_num at h3
  have hr2 : r ≤ 2 := by
    calc r ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hs : ∀ j : ℕ, (2 : ℝ) ^ (-(0.02 : ℝ) * j) = r⁻¹ ^ j := by
    intro j
    rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_neg (by norm_num)]
  simp_rw [hs]
  set S := ∑ j ∈ Finset.range (J + 1), r⁻¹ ^ j with hS
  have hrpos : 0 < r := by linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hg := geom_sum_mul_neg r⁻¹ (J + 1)
  have hpow : 0 ≤ r⁻¹ ^ (J + 1) := by positivity
  have hSr : S * (r - 1) ≤ r := by
    have h1 : S * (1 - r⁻¹) ≤ 1 := by
      rw [hS, hg]
      linarith
    calc S * (r - 1) = S * (1 - r⁻¹) * r := by
          field_simp
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right h1 hrpos.le
      _ = r := one_mul r
  have hq : (r - 1.0139) * (r - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h5 : 5 * r * (S * (r - 1)) ≤ 5 * r * r := mul_le_mul_of_nonneg_left hSr (by positivity)
  by_contra hc
  push Not at hc
  have h6 : 0 < (5 * r * S - 371) * (r - 1) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- The mixed bound of §13.10: a nonnegative Hermitian `N` with `N_{aa} ≤ Ac_a` for positive
weights `c` and `‖N‖ ≤ 1/ω` has `‖N‖_{4/3,c→4,c} ≤ √(A/ω)`. -/
theorem passive_mixed (N : Matrix (Site l) (Site l) ℂ) (hN : N.IsHermitian)
    (hpos : ∀ v : Site l → ℂ, 0 ≤ (star v ⬝ᵥ (N *ᵥ v)).re) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) (A w : ℝ) (hw : 0 < w) (hdiag : ∀ a, (N a a).re ≤ A * c a)
    (hop : OpNormLe N (1 / w)) :
    MixLe c N (Real.sqrt (A / w)) := by
  classical
  have hcs := pr_csPos N hN hpos
  have hNaa : ∀ a,
      star (Pi.single a (1 : ℂ) : Site l → ℂ) ⬝ᵥ (N *ᵥ Pi.single a (1 : ℂ)) = N a a := by
    intro a
    rw [pr_single, mulVec_single_one]
    rfl
  have hA : 0 ≤ A := by
    have h0 := hpos (Pi.single 0 1)
    rw [hNaa] at h0
    have h1 := h0.trans (hdiag 0)
    nlinarith [hc 0]
  intro x
  set y := N *ᵥ x with hy
  set q := (star x ⬝ᵥ y).re with hq
  have hq0 : 0 ≤ q := hpos x
  -- the column bound `|(Nx)_a|² ≤ N_aa q ≤ A c_a q`
  have hya : ∀ a, ‖y a‖ ^ 2 ≤ A * c a * q := by
    intro a
    have h := hcs (Pi.single a 1) x
    rw [pr_single, hNaa] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hdiag a) hq0)
  -- the Hilbert bound `‖Nx‖² ≤ q/ω`
  set s := ∑ a, ‖y a‖ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hss : s ≤ q / w := by
    have hyy : star y ⬝ᵥ y = (s : ℂ) := pr_self y
    have h1 := hcs y x
    rw [← hy, hyy, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    set r := (star y ⬝ᵥ (N *ᵥ y)).re with hr
    have hr0 : 0 ≤ r := hpos y
    have hr2 : r ^ 2 ≤ (s / w) ^ 2 := by
      have h2 := pr_dot y (N *ᵥ y)
      have h3 := hop y
      have h4 : r ≤ ‖star y ⬝ᵥ (N *ᵥ y)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      calc r ^ 2 ≤ ‖star y ⬝ᵥ (N *ᵥ y)‖ ^ 2 := pow_le_pow_left₀ hr0 h4 2
        _ ≤ s * ((1 / w) ^ 2 * s) := h2.trans (mul_le_mul_of_nonneg_left h3 hs0)
        _ = (s / w) ^ 2 := by ring
    have hrs : r ≤ s / w :=
      (pow_le_pow_iff_left₀ hr0 (div_nonneg hs0 hw.le) two_ne_zero).mp hr2
    rcases hs0.eq_or_lt with h0 | hpos'
    · rw [← h0]
      exact div_nonneg hq0 hw.le
    · have h5 : s * s ≤ s * (q / w) := by
        calc s * s = s ^ 2 := by ring
          _ ≤ r * q := h1
          _ ≤ s / w * q := mul_le_mul_of_nonneg_right hrs hq0
          _ = s * (q / w) := by ring
      exact le_of_mul_le_mul_left h5 hpos'
  -- the fourth power `W⁴ ≤ (A/ω)q²`
  set W4 := ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) with hW4
  have hW4le : W4 ≤ A / w * q ^ 2 := by
    calc W4 ≤ ∑ a, A * q * ‖y a‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have e1 : c a ^ (1 - (4 : ℝ) / 2) = (c a)⁻¹ := by
            rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one]
          have e2 : ‖y a‖ ^ (4 : ℝ) = ‖y a‖ ^ 2 * ‖y a‖ ^ 2 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
          rw [e1, e2, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hca := hc a
          rw [inv_mul_le_iff₀ hca]
          calc ‖y a‖ ^ 2 ≤ A * c a * q := hya a
            _ = c a * (A * q) := by ring
      _ = A * q * s := by rw [← Finset.mul_sum]
      _ ≤ A * q * (q / w) := mul_le_mul_of_nonneg_left hss (mul_nonneg hA hq0)
      _ = A / w * q ^ 2 := by ring
  -- Hölder: `q ≤ ‖x‖_{4/3,c} ‖Nx‖_{4,c}`
  set X := wNorm (4 / 3) c x with hX
  set W := wNorm 4 c y with hW
  have hX0 : 0 ≤ X := Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hW40 : 0 ≤ W4 := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hW0 : 0 ≤ W := Real.rpow_nonneg hW40 _
  have hqXW : q ≤ X * W := by
    set f : Site l → ℝ := fun a => c a ^ (1 / 4 : ℝ) * ‖x a‖ with hf
    set g : Site l → ℝ := fun a => c a ^ (-(1 / 4) : ℝ) * ‖y a‖ with hg
    have hfg : ∀ a, ‖x a‖ * ‖y a‖ = f a * g a := by
      intro a
      have e : c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ) = 1 := by
        rw [← Real.rpow_add (hc a), add_neg_cancel, Real.rpow_zero]
      calc ‖x a‖ * ‖y a‖ = (c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ)) * (‖x a‖ * ‖y a‖) := by
            rw [e, one_mul]
        _ = f a * g a := by rw [hf, hg]; ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate (4 / 3) 4)
      (f := f) (g := g)
      (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
      (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    have ef : ∀ a, f a ^ (4 / 3 : ℝ) = c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := by
      intro a
      rw [hf, Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
        ← Real.rpow_mul (hc a).le]
      norm_num
    have eg : ∀ a, g a ^ (4 : ℝ) = c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) := by
      intro a
      rw [hg, Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
        ← Real.rpow_mul (hc a).le]
      norm_num
    simp only [ef, eg] at hholder
    calc q = ∑ a, (star (x a) * y a).re := by rw [hq, dotProduct, Complex.re_sum]; rfl
      _ ≤ ∑ a, ‖x a‖ * ‖y a‖ := Finset.sum_le_sum fun a _ => by
          refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
          rw [norm_mul, norm_star]
      _ = ∑ a, f a * g a := Finset.sum_congr rfl fun a _ => hfg a
      _ ≤ X * W := hholder
  -- the conclusion `W ≤ √(A/ω) X`
  have hW4eq : W ^ 4 = W4 := by
    rw [hW, wNorm, ← Real.rpow_natCast, ← Real.rpow_mul hW40]
    norm_num
  have hkey : W ^ 4 ≤ A / w * X ^ 2 * W ^ 2 := by
    rw [hW4eq]
    calc W4 ≤ A / w * q ^ 2 := hW4le
      _ ≤ A / w * (X * W) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqXW 2) (div_nonneg hA hw.le)
      _ = A / w * X ^ 2 * W ^ 2 := by ring
  rcases hW0.eq_or_lt with h0 | hWpos
  · rw [← h0]
    exact mul_nonneg (Real.sqrt_nonneg _) hX0
  · have hW2 : W ^ 2 ≤ A / w * X ^ 2 := by
      have hW2pos : 0 < W ^ 2 := by positivity
      have : W ^ 2 * W ^ 2 ≤ (A / w * X ^ 2) * W ^ 2 := by
        calc W ^ 2 * W ^ 2 = W ^ 4 := by ring
          _ ≤ _ := hkey
      exact le_of_mul_le_mul_right this hW2pos
    calc W = Real.sqrt (W ^ 2) := (Real.sqrt_sq hW0).symm
      _ ≤ Real.sqrt (A / w * X ^ 2) := Real.sqrt_le_sqrt hW2
      _ = Real.sqrt (A / w) * X := by rw [Real.sqrt_mul' _ (sq_nonneg X), Real.sqrt_sq hX0]

/-- The reduction of (13.6) to its first bound: if `C = (R − iI)⁻¹` with `R`
Hermitian, `K > 0`, the masses are positive and `(N_ω)_{xx} ≤ AKc_x` for every `ω ≥ 1`, with
`A ≥ 0`, then the three bounds of (13.6) hold with the constant `max(√A, 371A)`. -/
theorem passive_reduce (d : RespData l) (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (hC : d.C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (hm : 0 < d.m)
    (hmass : ∀ x, 0 < d.mass x) (A : ℝ) (hA : 0 ≤ A)
    (hdiag : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re ≤ A * (d.m * d.mass x)) :
    PassiveBound d (max (Real.sqrt A) (371 * A)) := by
  classical
  obtain ⟨U, μ, hU, hU', hspec, hcfc⟩ : ∃ (U : Matrix (Site l) (Site l) ℂ) (μ : Site l → ℝ),
      star U * U = 1 ∧ U * star U = 1 ∧
      R = U * diagonal (fun k => ((μ k : ℝ) : ℂ)) * star U ∧
      ∀ f : ℝ → ℝ, cfc f R = U * diagonal (fun k => ((f (μ k) : ℝ) : ℂ)) * star U := by
    refine ⟨(hR.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ), hR.eigenvalues, ?_, ?_, ?_,
      fun f => ?_⟩
    · rw [← Unitary.coe_star]
      exact Unitary.coe_star_mul_self _
    · rw [← Unitary.coe_star]
      exact Unitary.coe_mul_star_self _
    · conv_lhs => rw [hR.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    · rw [hR.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      rfl
  have hne : ∀ x w : ℝ, 0 < w → (x : ℂ) - Complex.I * w ≠ 0 := by
    intro x w hw h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne1 : ∀ x : ℝ, (x : ℂ) - Complex.I ≠ 0 := fun x => by
    simpa using hne x 1 one_pos
  -- `C`, `C_ω` and `N_ω` in the eigenbasis of `R`
  have hCd : d.C = U * diagonal (fun k => ((μ k : ℂ) - Complex.I)⁻¹) * star U := by
    rw [hC, hspec, pr_shift U hU']
    exact pr_inv U hU hU' _ _ fun k => mul_inv_cancel₀ (hne1 (μ k))
  have hCw : ∀ w : ℝ, 0 < w → passiveC d.C w =
      U * diagonal (fun k => ((μ k : ℂ) - Complex.I * w)⁻¹) * star U := by
    intro w hw
    have hCi : d.C⁻¹ = U * diagonal (fun k => (μ k : ℂ) - Complex.I) * star U := by
      rw [hCd]
      exact pr_inv U hU hU' _ _ fun k => inv_mul_cancel₀ (hne1 (μ k))
    rw [passiveC, hCi, pr_shift U hU']
    refine pr_inv U hU hU' _ _ fun k => ?_
    have e : (μ k : ℂ) - Complex.I - Complex.I * ((w - 1 : ℝ) : ℂ) =
        (μ k : ℂ) - Complex.I * w := by
      push_cast
      ring
    rw [e]
    exact mul_inv_cancel₀ (hne (μ k) w hw)
  have hNw : ∀ w : ℝ, 0 < w → passiveN d.C w =
      U * diagonal (fun k => ((w / (μ k ^ 2 + w ^ 2) : ℝ) : ℂ)) * star U := by
    intro w hw
    rw [passiveN, hCw w hw, pr_conj, pr_sub, pr_smul]
    congr 2
    exact congrArg diagonal (funext fun k => pr_im (μ k) w hw)
  have hgw : ∀ w : ℝ, 0 < w → ∀ k,
      0 ≤ w / (μ k ^ 2 + w ^ 2) ∧ w / (μ k ^ 2 + w ^ 2) ≤ 1 / w := by
    intro w hw k
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) hw]
    nlinarith [sq_nonneg (μ k)]
  have hNdiag : ∀ w : ℝ, 0 < w → ∀ x,
      (passiveN d.C w x x).re = ∑ k, w / (μ k ^ 2 + w ^ 2) * ‖U x k‖ ^ 2 := by
    intro w hw x
    rw [hNw w hw]
    exact pr_diagRe U _ x
  -- `|C|^{1.02} = (C*C)^{.51}` in the eigenbasis of `R`
  have hCC : d.Cᴴ * d.C = cfc (fun t : ℝ => 1 / (1 + t ^ 2)) R := by
    rw [hcfc, hCd, pr_conj, pr_mul U hU]
    congr 2
    exact congrArg diagonal (funext fun k => pr_abs (μ k))
  have hP : ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) (d.Cᴴ * d.C) x x).re =
      ∑ k, (1 / (1 + μ k ^ 2)) ^ (0.51 : ℝ) * ‖U x k‖ ^ 2 := by
    intro x
    rw [hCC, ← cfc_comp (fun t : ℝ => t ^ (0.51 : ℝ)) (fun t : ℝ => 1 / (1 + t ^ 2)) R
      (show IsSelfAdjoint R from hR)
      (((Matrix.finite_real_spectrum (A := R)).image _).continuousOn _)
      ((Matrix.finite_real_spectrum (A := R)).continuousOn _), hcfc]
    exact pr_diagRe U _ x
  -- a dyadic cut `J` with `4^J ≥ 1 + μ_k²` for every eigenvalue
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (∑ k, (1 + μ k ^ 2)) (by norm_num : (1 : ℝ) < 4)
  have htJ : ∀ k, (1 / (1 + μ k ^ 2))⁻¹ ≤ 4 ^ J := by
    intro k
    rw [one_div, inv_inv]
    exact (Finset.single_le_sum (f := fun k => 1 + μ k ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ k)).trans hJ.le
  have hpow : ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) (d.Cᴴ * d.C) x x).re ≤
      371 * (A * (d.m * d.mass x)) := by
    intro x
    have hAK : 0 ≤ A * (d.m * d.mass x) := mul_nonneg hA (mul_pos hm (hmass x)).le
    rw [hP x]
    calc ∑ k, (1 / (1 + μ k ^ 2)) ^ (0.51 : ℝ) * ‖U x k‖ ^ 2
        ≤ ∑ k, (5 * 2 ^ (0.02 : ℝ) * ∑ j ∈ Finset.range (J + 1),
            2 ^ (-(0.02 : ℝ) * j) * ((2 : ℝ) ^ j / (μ k ^ 2 + ((2 : ℝ) ^ j) ^ 2))) *
              ‖U x k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h := passive_power (1 / (1 + μ k ^ 2)) (by positivity)
            ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (μ k)])) J (htJ k)
          simp only [pr_dyad] at h
          exact h
      _ = 5 * 2 ^ (0.02 : ℝ) * ∑ j ∈ Finset.range (J + 1), 2 ^ (-(0.02 : ℝ) * j) *
            ∑ k, (2 : ℝ) ^ j / (μ k ^ 2 + ((2 : ℝ) ^ j) ^ 2) * ‖U x k‖ ^ 2 := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ 5 * 2 ^ (0.02 : ℝ) * ∑ j ∈ Finset.range (J + 1), 2 ^ (-(0.02 : ℝ) * j) *
            (A * (d.m * d.mass x)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
          rw [← hNdiag _ (by positivity) x]
          exact hdiag _ (one_le_pow₀ (by norm_num)) x
      _ = (5 * 2 ^ (0.02 : ℝ) * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (-(0.02 : ℝ) * j)) *
            (A * (d.m * d.mass x)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ 371 * (A * (d.m * d.mass x)) := mul_le_mul_of_nonneg_right (pr_geom J) hAK
  -- the three bounds
  have hAmax : A ≤ max (Real.sqrt A) (371 * A) := (by linarith : A ≤ 371 * A).trans
    (le_max_right _ _)
  intro w hw x
  have hw0 : 0 < w := by linarith
  have hKc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hKc]
    exact (hdiag w hw x).trans (mul_le_mul_of_nonneg_right hAmax hKc.le)
  · obtain ⟨hH, hpos, hop⟩ := pr_real U hU hU' (fun k => w / (μ k ^ 2 + w ^ 2)) (1 / w)
      (fun k => (hgw w hw0 k).1) (fun k => (hgw w hw0 k).2)
    rw [← hNw w hw0] at hH hpos hop
    have hmix := passive_mixed (passiveN d.C w) hH hpos d.mass hmass (A * d.m) w hw0
      (fun a => by
        calc (passiveN d.C w a a).re ≤ A * (d.m * d.mass a) := hdiag w hw a
          _ = A * d.m * d.mass a := by ring) hop
    intro v
    refine (hmix v).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
      (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hmass a).le _)
        (Real.rpow_nonneg (norm_nonneg _) _)) _))
    rw [mul_div_assoc, Real.sqrt_mul hA]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · calc (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) (d.Cᴴ * d.C) x x).re
        ≤ 371 * (A * (d.m * d.mass x)) := hpow x
      _ = 371 * A * (d.m * d.mass x) := by ring
      _ ≤ max (Real.sqrt A) (371 * A) * (d.m * d.mass x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hKc.le
      _ = max (Real.sqrt A) (371 * A) * d.m * d.mass x := by ring

end Anderson2D.Evol
