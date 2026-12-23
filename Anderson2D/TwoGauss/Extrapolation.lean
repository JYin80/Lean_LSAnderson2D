module

public import Anderson2D.TwoGauss.Bordered
public import Anderson2D.TwoGauss.ChainMoment
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Extrapolation and the lower bounds of the bordered determinants

The Cauchy extrapolation of a polynomial from its disk bound, the shift identities of
multiaffine functions, and the rows A, B, C of §31.2 [low:H:s2] as deterministic bounds and
events on the Gaussian vector.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.TwoGauss

/-- The factor `1 + log n + log⁺(‖W‖/σ)` of (31.2) [low:H:2] and (31.3) [low:H:3]. -/
def logQ {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) : ℝ :=
  1 + Real.log n + Real.posLog (‖rdiag w‖ / σ)

/-- The Cauchy extrapolation of §31.2 [low:H:s2]: a polynomial bounded by `e^{M₀}` on the
disk of radius two, with `|p(1)| ≥ a ≥ 2 e^{M₀} 2^{-N}` and coefficients `|p_l| ≤ K b^l` for
`l ≤ N`, has `a ≤ 2 K (N + 1) b^N`. -/
theorem cauchy_extrapolation (p : Polynomial ℂ) (M₀ a K b : ℝ) (N : ℕ) (hb : 1 ≤ b)
    (hdisk : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖p.eval t‖ ≤ Real.exp M₀)
    (ha : 2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N ≤ a) (h1 : a ≤ ‖p.eval 1‖)
    (hcoef : ∀ l ≤ N, ‖p.coeff l‖ ≤ K * b ^ l) :
    a ≤ 2 * K * (N + 1) * b ^ N := by
  have hK : 0 ≤ K := by
    have := hcoef 0 (Nat.zero_le _)
    rw [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hc : ∀ l, ‖p.coeff l‖ ≤ Real.exp M₀ * (2⁻¹ : ℝ) ^ l := by
    intro l
    have hit : iteratedDeriv l (fun t => p.eval t) =
        fun t => (Polynomial.derivative^[l] p).eval t := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [iteratedDeriv_succ, ih]
        funext t
        rw [Function.iterate_succ_apply', Polynomial.deriv]
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 2)
      (C := Real.exp M₀) (f := fun t => p.eval t) l (by norm_num)
      p.differentiable.diffContOnCl
      (fun z hz => hdisk z (by rw [mem_sphere_zero_iff_norm] at hz; rw [hz]))
    rw [hit] at h
    simp only at h
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_div_assoc] at h
    have hf : (0 : ℝ) < l.factorial := by positivity
    rw [inv_pow, ← div_eq_mul_inv]
    exact le_of_mul_le_mul_left h hf
  set D := p.natDegree + N + 1 with hD
  have hev : p.eval 1 = ∑ l ∈ Finset.range D, p.coeff l * 1 ^ l :=
    Polynomial.eval_eq_sum_range' (by omega) 1
  have hsplit : ‖p.eval 1‖ ≤ (∑ l ∈ Finset.range (N + 1), ‖p.coeff l‖) +
      ∑ l ∈ Finset.Ico (N + 1) D, ‖p.coeff l‖ := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ D), hev]
    simp only [one_pow, mul_one]
    exact norm_sum_le _ _
  have hfirst : ∑ l ∈ Finset.range (N + 1), ‖p.coeff l‖ ≤ (N + 1) * (K * b ^ N) := by
    calc ∑ l ∈ Finset.range (N + 1), ‖p.coeff l‖
        ≤ ∑ l ∈ Finset.range (N + 1), K * b ^ N := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          exact (hcoef l hlN).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hlN) hK)
      _ = (N + 1) * (K * b ^ N) := by simp
  have hsecond : ∑ l ∈ Finset.Ico (N + 1) D, ‖p.coeff l‖ ≤ Real.exp M₀ * (2⁻¹ : ℝ) ^ N := by
    calc ∑ l ∈ Finset.Ico (N + 1) D, ‖p.coeff l‖
        ≤ ∑ l ∈ Finset.Ico (N + 1) D, Real.exp M₀ * (2⁻¹ : ℝ) ^ l :=
          Finset.sum_le_sum fun l _ => hc l
      _ = Real.exp M₀ * ∑ l ∈ Finset.Ico (N + 1) D, (2⁻¹ : ℝ) ^ l := by rw [Finset.mul_sum]
      _ ≤ Real.exp M₀ * ((2⁻¹ : ℝ) ^ (N + 1) / (1 - 2⁻¹)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = Real.exp M₀ * (2⁻¹ : ℝ) ^ N := by rw [pow_succ]; ring
  nlinarith [hsplit, hfirst, hsecond, h1, ha]

/-- A multiaffine polynomial of §31.2 [low:H:s2] re-centred at `d`: the coefficients
`∂_S F(d)` give the polynomial `z ↦ F(d + z)`. -/
theorem multiaffine_shift {n : ℕ} (a : Finset (Fin n) → ℂ) (d z : Fin n → ℂ) :
    multiaffine (fun S => partialS a S d) z = multiaffine a (d + z) := by
  have h := multiaffine_add_smul a d z 1
  rw [one_smul] at h
  rw [h, multiaffine]
  simp only [one_mul]

/-- Right singular frame: an orthonormal `P` of `j ≤ k` columns with
`Pᴴ (Mᴴ M) P = diag (s_1², …, s_j²)`. -/
private theorem exists_sv_frame {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) (j : ℕ) (hj : j ≤ k) :
    ∃ P : Matrix (Fin k) (Fin j) ℂ, Pᴴ * P = 1 ∧
      Pᴴ * (Mᴴ * M) * P = diagonal (fun l : Fin j => ((sv M l : ℝ) : ℂ) ^ 2) := by
  set T := toEuclideanLin M with hT
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = k := finrank_euclideanSpace_fin
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn with hb
  set P : Matrix (Fin k) (Fin j) ℂ := Matrix.of fun r l => b (Fin.castLE hj l) r with hP
  have hTT : toEuclideanLin (Mᴴ * M) = LinearMap.adjoint T ∘ₗ T := by
    rw [hT, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext v r
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hinner : ∀ l l' : Fin k, ∑ r, star (b l r) * b l' r = if l = l' then 1 else 0 := by
    intro l l'
    rw [← b.inner_eq_ite, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [mul_comm]
  have hcol : ∀ r (l' : Fin j), ((Mᴴ * M) * P) r l' =
      ((sv M l' : ℝ) : ℂ) ^ 2 * b (Fin.castLE hj l') r := by
    intro r l'
    have h1 : ((Mᴴ * M) * P) r l' = (toEuclideanLin (Mᴴ * M) (b (Fin.castLE hj l'))) r := by
      simp [Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, hP]
    have h3 := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn (Fin.castLE hj l')
    rw [← hb] at h3
    rw [h1, hTT, h3]
    have h2 := T.sq_singularValues_fin hn (Fin.castLE hj l')
    simp only [Fin.val_castLE] at h2
    rw [sv, ← hT, ← h2]
    simp
  refine ⟨P, ?_, ?_⟩
  · ext l l'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, hP, Matrix.of_apply]
    rw [hinner]
    simp [Fin.castLE_inj]
  · ext l l'
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hcol]
    simp only [conjTranspose_apply, hP, Matrix.of_apply]
    simp_rw [mul_left_comm _ (((sv M l' : ℝ) : ℂ) ^ 2), ← Finset.mul_sum, hinner]
    by_cases h : l = l'
    · subst h; simp
    · simp [h, Fin.castLE_inj]

/-- Singular values are nonnegative. -/
private theorem sv_nonneg'' {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) : 0 ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_nonneg i

/-- Singular values are nonincreasing in the index. -/
private theorem sv_anti {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) {i i' : ℕ} (h : i ≤ i') :
    sv M i' ≤ sv M i :=
  (Matrix.toEuclideanLin M).singularValues_antitone h

/-- The identity matrix has operator norm at most one. -/
private theorem norm_one_le'' {n : ℕ} : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp

/-- A matrix with orthonormal columns has norm at most one. -/
private theorem norm_le_one_of_isometry'' {n j : ℕ} (U : Matrix (Fin n) (Fin j) ℂ)
    (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 := norm_one_le'' (n := j)
  nlinarith [norm_nonneg U]

/-- Left and right singular frames of the first `j` singular values, when these are
positive: `Vᴴ M P = diag (s_1, …, s_j)`, and `V Vᴴ` fixes `M P Pᴴ`. -/
private theorem exists_sv_frames {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) (j : ℕ) (hj : j ≤ k)
    (hpos : ∀ l < j, 0 < sv M l) :
    ∃ P : Matrix (Fin k) (Fin j) ℂ, ∃ V : Matrix (Fin m) (Fin j) ℂ,
      Pᴴ * P = 1 ∧ Vᴴ * V = 1 ∧ Vᴴ * M * P = diagonal (fun l : Fin j => ((sv M l : ℝ) : ℂ)) ∧
      V * Vᴴ * M * P * Pᴴ = M * P * Pᴴ := by
  obtain ⟨P, hP, hdiag⟩ := exists_sv_frame M j hj
  set Dinv : Matrix (Fin j) (Fin j) ℂ := diagonal fun l => (((sv M l)⁻¹ : ℝ) : ℂ) with hDinv
  set S2 : Matrix (Fin j) (Fin j) ℂ := diagonal fun l => ((sv M l : ℝ) : ℂ) ^ 2 with hS2
  have hne : ∀ l : Fin j, ((sv M l : ℝ) : ℂ) ≠ 0 := fun l =>
    Complex.ofReal_ne_zero.2 (hpos l l.isLt).ne'
  have hDh : Dinvᴴ = Dinv := by
    rw [hDinv, diagonal_conjTranspose]
    congr 1
    funext l
    simp
  have hG : Pᴴ * (Mᴴ * (M * P)) = S2 := by rw [← hdiag]; simp only [Matrix.mul_assoc]
  have h1' : Dinv * (Dinv * S2) = 1 := by
    rw [hDinv, hS2, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    have := hne l
    push_cast
    field_simp
  have h1 : Dinv * S2 * Dinv = 1 := by
    rw [hDinv, hS2, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    have := hne l
    push_cast
    field_simp
  have h2 : Dinv * S2 = diagonal (fun l : Fin j => ((sv M l : ℝ) : ℂ)) := by
    rw [hDinv, hS2, diagonal_mul_diagonal]
    congr 1
    funext l
    have := hne l
    push_cast
    field_simp
  refine ⟨P, M * P * Dinv, hP, ?_, ?_, ?_⟩
  · calc (M * P * Dinv)ᴴ * (M * P * Dinv) = Dinvᴴ * (Pᴴ * (Mᴴ * (M * P))) * Dinv := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hG, hDh, h1]
  · calc (M * P * Dinv)ᴴ * M * P = Dinvᴴ * (Pᴴ * (Mᴴ * (M * P))) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hG, hDh, h2]
  · calc M * P * Dinv * (M * P * Dinv)ᴴ * M * P * Pᴴ
        = M * P * (Dinv * (Dinvᴴ * (Pᴴ * (Mᴴ * (M * P))))) * Pᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = M * P * Pᴴ := by
          rw [hG, hDh, h1', Matrix.mul_one]

/-- A matrix with `s_k > 0` has an orthonormal frame `V` of its range, as the frame of the
image of `B U` in §31.2 [low:H:s2]. -/
theorem exists_range_frame {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) (hM : 0 < sv M (k - 1)) :
    ∃ V : Matrix (Fin m) (Fin k) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ * M = M := by
  obtain ⟨P, V, hP, hV, -, hproj⟩ :=
    exists_sv_frames M k le_rfl fun l hl => hM.trans_le (sv_anti M (by omega))
  have hPP : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
  refine ⟨V, hV, ?_⟩
  simpa only [Matrix.mul_assoc, hPP, Matrix.mul_one] using hproj

/-- The interpolation point `x = -d` of §31.2 [low:H:s2]: with `V` an orthonormal frame of the
range of `B U`, the bordered determinant with diagonal block `I` has modulus at least
`s_k(B U)^k`. -/
theorem bordered_one_det_ge {n m k : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin k) ℂ) (V : Matrix (Fin m) (Fin k) ℂ) (hV : Vᴴ * V = 1)
    (hVU : V * Vᴴ * (B * U) = B * U) :
    sv (B * U) (k - 1) ^ k ≤ ‖(bordered 1 U (Vᴴ * B)).det‖ := by
  rw [bordered_det_eq_schur 1 U (Vᴴ * B) (by simp), det_one, one_mul, inv_one,
    Matrix.mul_one, norm_det_eq_prod_sv]
  have hle : ∀ i, sv (B * U) i ≤ sv (Vᴴ * B * U) i := by
    intro i
    have h := sv_mul_mul_le V (Vᴴ * B * U) (1 : Matrix (Fin k) (Fin k) ℂ) i
    have he : V * (Vᴴ * B * U) * (1 : Matrix (Fin k) (Fin k) ℂ) = B * U := by
      rw [Matrix.mul_one, ← hVU]; simp only [Matrix.mul_assoc]
    rw [he] at h
    have hVn := norm_le_one_of_isometry'' V hV
    have h1n := norm_one_le'' (n := k)
    have hs := sv_nonneg'' (Vᴴ * B * U) i
    calc sv (B * U) i ≤ ‖V‖ * ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ * sv (Vᴴ * B * U) i := h
      _ ≤ 1 * 1 * sv (Vᴴ * B * U) i := by gcongr
      _ = _ := by ring
  calc sv (B * U) (k - 1) ^ k = ∏ i ∈ Finset.range k, sv (B * U) (k - 1) := by simp
    _ ≤ ∏ i ∈ Finset.range k, sv (B * U) i :=
        Finset.prod_le_prod₀ (fun _ _ => sv_nonneg'' _ _) fun i hi =>
          sv_anti _ (by have := Finset.mem_range.mp hi; omega)
    _ ≤ ∏ i ∈ Finset.range k, sv (Vᴴ * B * U) i :=
        Finset.prod_le_prod₀ (fun _ _ => sv_nonneg'' _ _) fun i _ => hle i

/-- `x ≤ exp (log⁺ x)`. -/
private theorem le_exp_posLog (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 1 with h | h
  · exact h.trans (Real.one_le_exp Real.posLog_nonneg)
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le),
      Real.exp_log (by linarith)]

/-- `1 ≤ exp (log⁺ x)`. -/
private theorem one_le_exp_posLog (x : ℝ) : 1 ≤ Real.exp (Real.posLog x) :=
  Real.one_le_exp Real.posLog_nonneg

/-- `x^j ≤ exp (j log⁺ x)` for `x ≥ 0`. -/
private theorem pow_le_exp_posLog {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    x ^ j ≤ Real.exp (j * Real.posLog x) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hx (le_exp_posLog x) j

/-- Each weight `w_i` is at most `‖W‖`. -/
private theorem le_norm_rdiag {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : w i ≤ ‖rdiag w‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  calc w i ≤ ‖((w i : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖fun i => ((w i : ℝ) : ℂ)‖ := norm_le_pi_norm (fun i => ((w i : ℝ) : ℂ)) i

/-- `‖W^{1/2}‖ ≤ √‖W‖`. -/
private theorem norm_rdiag_sqrt_le {n : ℕ} (w : Fin n → ℝ) :
    ‖rdiag (fun i => √(w i))‖ ≤ √‖rdiag w‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (le_norm_rdiag w i)

/-- `‖W^{-1/2}‖ ≤ √‖W⁻¹‖`. -/
private theorem norm_rdiag_sqrt_inv_le {n : ℕ} (w : Fin n → ℝ) :
    ‖rdiag (fun i => (√(w i))⁻¹)‖ ≤ √‖rdiag w⁻¹‖ := by
  rw [rdiag, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by simpa using le_norm_rdiag w⁻¹ i)

/-- `‖B W^{1/2}‖ ‖W^{-1/2}‖ ≤ ‖B‖ √(‖W‖ ‖W⁻¹‖)`, the base of (31.5) [low:H:5]. -/
private theorem weight_norm_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (w : Fin n → ℝ) :
    ‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖ ≤
      ‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖) := by
  rw [Real.sqrt_mul (norm_nonneg _)]
  calc ‖B * rdiag (fun i => √(w i))‖ * ‖rdiag (fun i => (√(w i))⁻¹)‖
      ≤ (‖B‖ * ‖rdiag (fun i => √(w i))‖) * ‖rdiag (fun i => (√(w i))⁻¹)‖ := by
        gcongr; exact l2_opNorm_mul _ _
    _ ≤ (‖B‖ * √‖rdiag w‖) * √‖rdiag w⁻¹‖ := by
        gcongr
        · exact norm_rdiag_sqrt_le w
        · exact norm_rdiag_sqrt_inv_le w
    _ = _ := by ring

/-- The base `b = 2 + C₁ n⁵ ‖W‖/σ` of §31.2 [low:H:s2] has `log b ≤ κ (1 + log n +
log⁺(‖W‖/σ))` with `κ = 5 + log (2 + C₁)`. -/
private theorem b_le_exp (C₁ σ W : ℝ) (n : ℕ) (hC : 0 < C₁) (hσ : 0 < σ) (hW : 0 ≤ W)
    (hn : 1 ≤ n) :
    2 + n * (C₁ * n ^ 4 / σ) * W ≤
      Real.exp ((5 + Real.log (2 + C₁)) * (1 + Real.log n + Real.posLog (W / σ))) := by
  set u := W / σ with hu
  have hu0 : 0 ≤ u := div_nonneg hW hσ.le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log (2 + C₁) := Real.log_nonneg (by linarith)
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hp := Real.posLog_nonneg (x := u)
  set E := Real.exp (Real.posLog u)
  have hE1 : 1 ≤ E := one_le_exp_posLog u
  have hEu : u ≤ E := le_exp_posLog u
  have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn1
  have h1 : 2 + n * (C₁ * n ^ 4 / σ) * W = 2 + C₁ * n ^ 5 * u := by
    rw [hu]; field_simp
  have h2 : 2 + C₁ * n ^ 5 * u ≤ (2 + C₁) * n ^ 5 * E := by
    have : C₁ * n ^ 5 * u ≤ C₁ * n ^ 5 * E := by gcongr
    nlinarith
  have h3 : (2 + C₁) * n ^ 5 * E =
      Real.exp (Real.log (2 + C₁) + 5 * Real.log n + Real.posLog u) := by
    have h5 : Real.exp (5 * Real.log n) = (n : ℝ) ^ 5 := by
      have := Real.exp_natCast_mul 5 (Real.log n)
      rw [Nat.cast_ofNat, Real.exp_log hn0] at this
      exact this
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith), h5]
  rw [h1]
  refine h2.trans (h3 ▸ Real.exp_le_exp.2 ?_)
  nlinarith [mul_nonneg hL hln, mul_nonneg hL hp]

/-- `∂_∅ F = F`. -/
private theorem partialS_empty' {n : ℕ} (a : Finset (Fin n) → ℂ) (z : Fin n → ℂ) :
    partialS a ∅ z = multiaffine a z := by
  simp [partialS, multiaffine]

/-- The extrapolation of §31.2 [low:H:s2] for a multiaffine `F` along `g(t) = F(x + t y)`:
from `|∂_S F(x)| ≤ |F(x)| T q^{|S|}`, `|y_i| ≤ r`, the disk bound `e^{M₀}` for `|t| ≤ 2` and
`2 e^{M₀} 2^{-N} ≤ α ≤ |F(x + y)|`, one gets `α ≤ 2 |F(x)| T (N + 1) (2 + n q r)^N`. -/
private theorem extrap_core {n : ℕ} (a : Finset (Fin n) → ℂ) (x y : Fin n → ℂ)
    (T q r M₀ α : ℝ) (N : ℕ) (hT : 1 ≤ T) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hder : ∀ S : Finset (Fin n), S.Nonempty →
      ‖partialS a S x‖ ≤ ‖multiaffine a x‖ * T * q ^ S.card)
    (hy : ∀ i, ‖y i‖ ≤ r)
    (hdisk : ∀ t : ℂ, ‖t‖ ≤ 2 → ‖multiaffine a (x + t • y)‖ ≤ Real.exp M₀)
    (ha : 2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N ≤ α) (h1 : α ≤ ‖multiaffine a (x + y)‖) :
    α ≤ 2 * (‖multiaffine a x‖ * T) * (N + 1) * (2 + n * q * r) ^ N := by
  set K := ‖multiaffine a x‖ * T with hK
  have hK0 : 0 ≤ K := mul_nonneg (norm_nonneg _) (zero_le_one.trans hT)
  set c : Finset (Fin n) → ℂ := fun S => partialS a S x * ∏ i ∈ S, y i with hc
  set p : Polynomial ℂ := ∑ S, Polynomial.C (c S) * Polynomial.X ^ S.card with hp
  have heval : ∀ t, p.eval t = multiaffine a (x + t • y) := by
    intro t
    rw [multiaffine_add_smul, hp, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hc,
      Finset.prod_mul_distrib, Finset.prod_const]
    ring
  have hcS : ∀ S, ‖c S‖ ≤ K * (q * r) ^ S.card := by
    intro S
    have hpr : ‖∏ i ∈ S, y i‖ ≤ r ^ S.card := by
      rw [norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hy i
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [hc, partialS_empty', Finset.prod_empty, mul_one, Finset.card_empty, pow_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) hT
    · rw [hc, norm_mul, mul_pow, ← mul_assoc]
      exact mul_le_mul (hder S hS) hpr (norm_nonneg _)
        (mul_nonneg hK0 (pow_nonneg hq _))
  have hcoeff : ∀ l, ‖p.coeff l‖ ≤ K * (n * q * r) ^ l := by
    intro l
    have hcl : p.coeff l =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = l), c S := by
      rw [hp, Polynomial.finsetSum_coeff, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h : S.card = l
      · simp [h]
      · simp [h, Ne.symm h]
    have hcard : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = l)).card = n.choose l := by
      rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    rw [hcl]
    calc ‖∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = l), c S‖
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = l), ‖c S‖ := norm_sum_le _ _
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = l), K * (q * r) ^ l := by
          refine Finset.sum_le_sum fun S hS => ?_
          have := (Finset.mem_filter.mp hS).2
          rw [← this]
          exact hcS S
      _ = (n.choose l : ℝ) * (K * (q * r) ^ l) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ l * (K * (q * r) ^ l) := by
          gcongr
          exact_mod_cast Nat.choose_le_pow n l
      _ = K * (n * q * r) ^ l := by rw [mul_assoc (n : ℝ), mul_pow]; ring
  have hb : 1 ≤ 2 + (n : ℝ) * q * r := by
    have : 0 ≤ (n : ℝ) * q * r := by positivity
    linarith
  have h := cauchy_extrapolation p M₀ α K (2 + n * q * r) N hb
    (fun t ht => by rw [heval]; exact hdisk t ht) ha
    (by rw [heval, one_smul]; exact h1)
    (fun l _ => (hcoeff l).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) l) hK0))
  linarith

/-- `2 e^{M₀} 2^{-N} ≤ e^{-c}` once `N ≥ 10 (1 + M₀ + c)`. -/
private theorem two_exp_le (M₀ c : ℝ) (N : ℕ) (hN : 10 * (1 + M₀ + c) ≤ N) :
    2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N ≤ Real.exp (-c) := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have h2N : (2 : ℝ)⁻¹ ^ N = Real.exp (-(N * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num), inv_pow]
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  calc 2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N
      = Real.exp (Real.log 2 + M₀ + -(N * Real.log 2)) := by
        rw [h2N, Real.exp_add, Real.exp_add, ← h2]
    _ ≤ Real.exp (-c) := by
        apply Real.exp_le_exp.2
        nlinarith

/-- The exponent of row A of §31.2 [low:H:s2] after normalization, with `P = k R`:
`1 - kR/100 + kR/500 + 2 N κ Q ≤ -k ℓ`. -/
private theorem rowA_exponent (P ε κ H Q kℒ kℓ : ℝ) (N : ℕ) (hP : 5400 ≤ P) (hε : 0 < ε)
    (hκ : 1 ≤ κ) (hκε : κ * ε ≤ 1 / 1000000) (hQ : 1 ≤ Q) (hH : 0 ≤ H) (hkℓ : kℓ ≤ kℒ)
    (hkℒ : 0 ≤ kℒ) (h5 : (H + 1) * Q ≤ ε * P) (h6 : kℒ * Q ≤ ε * P)
    (hN : (N : ℝ) ≤ 10 * (1 + H + kℒ) + 1) :
    1 + -(P / 100) + 2 * (P / 1000) + 2 * N * (κ * Q) ≤ -kℓ := by
  have hNQ : N * Q ≤ 21 * (ε * P) := by
    have h1 : (N : ℝ) * Q ≤ (10 * (1 + H + kℒ) + 1) * Q :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    nlinarith [mul_nonneg hH (show (0 : ℝ) ≤ Q by linarith)]
  have hκNQ : κ * (N * Q) ≤ 21 * (κ * ε) * P := by
    have := mul_le_mul_of_nonneg_left hNQ (show (0 : ℝ) ≤ κ by linarith)
    linarith
  have hκεP : 21 * (κ * ε) * P ≤ 21 * (1 / 1000000) * P := by
    have := mul_le_mul_of_nonneg_right hκε (show (0 : ℝ) ≤ P by linarith)
    linarith
  have hεκ : ε ≤ κ * ε := le_mul_of_one_le_left hε.le hκ
  have hℓP : kℓ ≤ ε * P := by nlinarith
  have hεP : ε * P ≤ 1 / 1000000 * P := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-- The exponent of the bound on `det L` in §31.3 [low:H:s3] after normalization, with
`P = k R`: `1 - kR/400 + kR/500 + 2 N κ Q ≤ 0`. -/
private theorem rowC_exponent (P ε κ H Q : ℝ) (N : ℕ) (hP : 5400 ≤ P)
    (hκ : 1 ≤ κ) (hκε : κ * ε ≤ 1 / 1000000) (hQ : 1 ≤ Q) (hH : 0 ≤ H)
    (h5 : (H + 1) * Q ≤ ε * P) (hN : (N : ℝ) ≤ 10 * (1 + H) + 1) :
    1 + -(P / 400) + 2 * (P / 1000) + 2 * N * (κ * Q) ≤ 0 := by
  have hNQ : N * Q ≤ 11 * (ε * P) := by
    have h1 : (N : ℝ) * Q ≤ (10 * (1 + H) + 1) * Q :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    nlinarith [mul_nonneg hH (show (0 : ℝ) ≤ Q by linarith)]
  have hκNQ : κ * (N * Q) ≤ 11 * (κ * ε) * P := by
    have := mul_le_mul_of_nonneg_left hNQ (show (0 : ℝ) ≤ κ by linarith)
    linarith
  have hκεP : 11 * (κ * ε) * P ≤ 11 * (1 / 1000000) * P := by
    have := mul_le_mul_of_nonneg_right hκε (show (0 : ℝ) ≤ P by linarith)
    linarith
  nlinarith

/-- The closing comparison of §31.2 [low:H:s2]: the extrapolated lower bound
`α ≤ 2 F T (N + 1) b^N` is incompatible with `F < E` when `2 E T b^{2N} ≤ α`. -/
private theorem final_contra (F T b α E Z : ℝ) (N : ℕ) (hb : 2 ≤ b) (hF0 : 0 ≤ F) (hT : 0 < T)
    (hcore : α ≤ 2 * (F * T) * (N + 1) * b ^ N) (hF : F < E)
    (hbZ : b ^ (2 * N) ≤ Real.exp Z) (hfin : 2 * E * T * Real.exp Z ≤ α) : False := by
  have hN1 : (N : ℝ) + 1 ≤ b ^ N := by
    have h : (N : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    exact h.trans (pow_le_pow_left₀ (by norm_num) hb N)
  have hbN : 0 ≤ b ^ N := pow_nonneg (by linarith) N
  have hFT : 0 ≤ 2 * (F * T) := by positivity
  have h1 : 2 * (F * T) * (N + 1) * b ^ N ≤ 2 * (F * T) * Real.exp Z := by
    have h : ((N : ℝ) + 1) * b ^ N ≤ b ^ (2 * N) := by
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right hN1 hbN
    calc 2 * (F * T) * (N + 1) * b ^ N = 2 * (F * T) * ((N + 1) * b ^ N) := by ring
      _ ≤ 2 * (F * T) * b ^ (2 * N) := mul_le_mul_of_nonneg_left h hFT
      _ ≤ 2 * (F * T) * Real.exp Z := mul_le_mul_of_nonneg_left hbZ hFT
  have h2 : 2 * (F * T) * Real.exp Z < 2 * E * T * Real.exp Z := by
    have := mul_pos hT (Real.exp_pos Z)
    nlinarith
  linarith


/-- A bordered determinant of order `j ≤ k` with orthonormal frames and a shift `|v_i| ≤ 4 w_i`
is at most `exp (H + j log⁺(‖B‖ √(‖W‖ ‖W⁻¹‖)))`, by (31.5) [low:H:5]. -/
private theorem disk_bound {n m k j : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (w : Fin n → ℝ) (H : ℝ) (hw : ∀ i, 0 < w i)
    (h7 : ExteriorBudget k C w H) (hj : j ≤ k) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ ≤ 4 * w i)
    (U' : Matrix (Fin n) (Fin j) ℂ) (V' : Matrix (Fin m) (Fin j) ℂ) (hU : U'ᴴ * U' = 1)
    (hV : V'ᴴ * V' = 1) :
    ‖(bordered (1 + diagonal v * C) U' (V'ᴴ * B)).det‖ ≤
      Real.exp (H + j * Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖))) := by
  refine (bordered_det_le C B w H hw h7 hj v hv U' V' hU hV).trans ?_
  rw [Real.exp_add]
  gcongr
  exact (pow_le_pow_left₀ (by positivity) (weight_norm_le B w) j).trans
    (pow_le_exp_posLog (by positivity) j)

/-- A bordered determinant with border of size zero is the determinant of its diagonal
block. -/
private theorem det_bordered_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin 0) ℂ) (Y : Matrix (Fin 0) (Fin n) ℂ) :
    (bordered M U Y).det = M.det := by
  have hY : -Y = 0 := by
    ext i
    exact i.elim0
  rw [bordered, hY, det_fromBlocks_zero₂₁, det_fin_zero, mul_one]

/-- On the cutoff `|x_i| ≤ σ R n` with `|d_i| + σ R n ≤ w_i`, the shift `d + x` satisfies
`|d_i + x_i| ≤ w_i`. -/
private theorem shift_le {n : ℕ} (d x w : Fin n → ℝ) (c : ℝ) (hw : ∀ i, |d i| + c ≤ w i)
    (hx : ∀ i, |x i| ≤ c) (i : Fin n) : ‖((d i : ℂ) + (x i : ℂ))‖ ≤ w i := by
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_add_le (d i) (x i), hw i, hx i]

/-- `1 ≤ 1 + log n + log⁺(‖W‖/σ)`. -/
private theorem one_le_logQ {n : ℕ} (σ : ℝ) (w : Fin n → ℝ) : 1 ≤ logQ σ w := by
  have h1 := Real.log_natCast_nonneg n
  have h2 := Real.posLog_nonneg (x := ‖rdiag w‖ / σ)
  rw [logQ]
  linarith

/-- `rdiag (d + x)` is the complex diagonal of `d + x`. -/
private theorem rdiag_add {n : ℕ} (d x : Fin n → ℝ) :
    rdiag (d + x) = diagonal ((fun i => (d i : ℂ)) + fun i => (x i : ℂ)) := by
  rw [rdiag]
  congr 1
  funext i
  simp

/-- The extrapolation of §31.2 [low:H:s2] for the bordered determinant `F`: for an absolute
`ε₀`, on the coordinate cutoff `|x_i| ≤ σ R n` one has `|F(x)| ≥ e^{-kR/100}` except with
probability `e^{-kR/1000}`. -/
theorem bordered_det_lower_event :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ R : ℝ, 600 ≤ R → ∀ k : ℕ, 9 ≤ k → ∀ n : ℕ, k ≤ n → ∀ m : ℕ,
      ∀ (C : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
        (U : Matrix (Fin n) (Fin k) ℂ) (V : Matrix (Fin m) (Fin k) ℂ)
        (d : Fin n → ℝ) (σ : ℝ) (w : Fin n → ℝ) (H ℓ : ℝ),
      0 < σ →
      Uᴴ * U = 1 →
      Vᴴ * V = 1 →
      V * Vᴴ * (B * U) = B * U →
      (∀ i, |d i| + σ * R * n ≤ w i) →
      0 ≤ H →
      (H + 1) * logQ σ w ≤ ε * k * R →
      0 ≤ ℓ →
      Real.exp (-ℓ) ≤ sv (B * U) (k - 1) →
      k * (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * logQ σ w ≤
        ε * k * R →
      ExteriorBudget k C w H →
      (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
          {x | (∀ i, |x i| ≤ σ * R * n) ∧
            ‖(bordered (1 + rdiag (d + x) * C) U (Vᴴ * B)).det‖ <
              Real.exp (-(k * R / 100))} ≤
        ENNReal.ofReal (Real.exp (-(k * R / 1000))) := by
  obtain ⟨C₁, hC₁, hdub⟩ := derivative_union_bound
  set κ := 5 + Real.log (2 + C₁) with hκ
  have hκ1 : 1 ≤ κ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + C₁ by linarith)
    linarith
  refine ⟨1 / (1000000 * κ), by positivity, ?_⟩
  intro ε hε hε0 R hR k hk n hkn m C B U V d σ w H ℓ hσ hU hV hVU hw hH h5 hℓ hsv h6 h7
  have hκε : κ * ε ≤ 1 / 1000000 := by
    calc κ * ε ≤ κ * (1 / (1000000 * κ)) := mul_le_mul_of_nonneg_left hε0 (by linarith)
      _ = 1 / 1000000 := by field_simp
  have hn : 1 ≤ n := by omega
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcut0 : 0 < σ * R * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < R := by linarith
    positivity
  have hwpos : ∀ i, 0 < w i := fun i => by linarith [hw i, abs_nonneg (d i)]
  have hQ1 := one_le_logQ σ w
  set Q := logQ σ w with hQdef
  set β := ‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖) with hβ
  have hpβ : 0 ≤ Real.posLog β := Real.posLog_nonneg
  obtain ⟨a, ha⟩ := det_bordered_multiaffine C U (Vᴴ * B)
  set dC : Fin n → ℂ := fun i => (d i : ℂ) with hdC
  set a' : Finset (Fin n) → ℂ := fun S => partialS a S dC with ha'
  have hF : ∀ z : Fin n → ℂ,
      multiaffine a' z = (bordered (1 + diagonal (dC + z) * C) U (Vᴴ * B)).det := by
    intro z
    rw [multiaffine_shift, ha]
  set α := Real.exp (-(k * ℓ)) with hαdef
  have hαF : α ≤ ‖multiaffine a' (-dC)‖ := by
    rw [hF, add_neg_cancel, show diagonal (0 : Fin n → ℂ) = 0 from diagonal_zero,
      Matrix.zero_mul, add_zero]
    calc α = Real.exp (-ℓ) ^ k := by rw [hαdef, ← Real.exp_natCast_mul]; ring_nf
      _ ≤ sv (B * U) (k - 1) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hsv k
      _ ≤ _ := bordered_one_det_ge B U V hV hVU
  have ha'ne : a' ≠ 0 := by
    intro h0
    rw [h0] at hαF
    simp only [multiaffine, Pi.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero] at hαF
    linarith [Real.exp_pos (-(k * ℓ))]
  set t := Real.exp (k * R / 1000) with htdef
  have ht : 0 < t := Real.exp_pos _
  have hμ := hdub n σ hσ a' ha'ne t ht
  set ℒ := 1 + Real.posLog β + ℓ with hℒ
  set N := ⌈10 * (1 + H + k * ℒ)⌉₊ with hNdef
  have hX0 : 0 ≤ 1 + H + k * ℒ := by positivity
  have hNge : 10 * (1 + H + k * ℒ) ≤ N := Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 10 * (1 + H + k * ℒ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set q := C₁ * n ^ 4 / σ with hq
  set b := 2 + n * q * ‖rdiag w‖ with hb
  have hb2 : 2 ≤ b := by
    have : 0 ≤ (n : ℝ) * q * ‖rdiag w‖ := by positivity
    linarith
  have hbQ : b ≤ Real.exp (κ * Q) := b_le_exp C₁ σ ‖rdiag w‖ n hC₁ hσ (norm_nonneg _) hn
  have hbZ : b ^ (2 * N) ≤ Real.exp (2 * N * (κ * Q)) := by
    calc b ^ (2 * N) ≤ Real.exp (κ * Q) ^ (2 * N) := pow_le_pow_left₀ (by linarith) hbQ _
      _ = Real.exp (2 * N * (κ * Q)) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have hfin : 2 * Real.exp (-(k * R / 100)) * t ^ 2 * Real.exp (2 * N * (κ * Q)) ≤ α := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp := rowA_exponent (k * R) ε κ H Q (k * ℒ) (k * ℓ) N (by nlinarith) hε hκ1 hκε hQ1
      hH (by nlinarith) (by positivity) (by linarith) (by linarith) hNle
    calc 2 * Real.exp (-(k * R / 100)) * t ^ 2 * Real.exp (2 * N * (κ * Q))
        ≤ Real.exp 1 * Real.exp (-(k * R / 100)) * t ^ 2 * Real.exp (2 * N * (κ * Q)) := by
          gcongr
      _ = Real.exp (1 + -(k * R / 100) + 2 * (k * R / 1000) + 2 * N * (κ * Q)) := by
          rw [htdef, ← Real.exp_natCast_mul, Real.exp_add, Real.exp_add, Real.exp_add]
          push_cast
          ring_nf
      _ ≤ α := Real.exp_le_exp.2 hexp
  refine le_trans (measure_mono ?_) (hμ.trans_eq ?_)
  · intro x hx
    obtain ⟨hcut, hlt⟩ := hx
    by_contra hno
    set xC : Fin n → ℂ := fun i => (x i : ℂ) with hxC
    have hder : ∀ S : Finset (Fin n), S.Nonempty →
        ‖partialS a' S xC‖ ≤ ‖multiaffine a' xC‖ * t ^ 2 * q ^ S.card :=
      fun S hS => not_lt.1 fun h => hno ⟨S, hS, h⟩
    have hFx : (bordered (1 + rdiag (d + x) * C) U (Vᴴ * B)).det = multiaffine a' xC := by
      rw [hF, rdiag_add]
    rw [hFx] at hlt
    set y : Fin n → ℂ := -(dC + xC) with hy
    have hyb : ∀ i, ‖y i‖ ≤ ‖rdiag w‖ := by
      intro i
      rw [hy, Pi.neg_apply, norm_neg]
      exact (shift_le d x w _ hw hcut i).trans (le_norm_rdiag w i)
    have hdisk : ∀ s : ℂ, ‖s‖ ≤ 2 →
        ‖multiaffine a' (xC + s • y)‖ ≤ Real.exp (H + k * Real.posLog β) := by
      intro s hs
      rw [hF]
      refine disk_bound C B w H hwpos h7 le_rfl _ (fun i => ?_) U V hU hV
      have he : (dC + (xC + s • y)) i = (1 - s) * ((d i : ℂ) + (x i : ℂ)) := by
        simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hdC, hxC]
        ring
      rw [he, norm_mul]
      have h1s : ‖1 - s‖ ≤ 3 := by
        calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ 3 := by rw [norm_one]; linarith
      have := shift_le d x w _ hw hcut i
      have := hwpos i
      calc ‖1 - s‖ * ‖(d i : ℂ) + (x i : ℂ)‖ ≤ 3 * w i := by gcongr
        _ ≤ 4 * w i := by linarith
    have hxy : xC + y = -dC := by
      rw [hy]
      abel
    have hcore := extrap_core a' xC y (t ^ 2) q ‖rdiag w‖ (H + k * Real.posLog β) α N
      (one_le_pow₀ (Real.one_le_exp (by positivity))) (by positivity) (norm_nonneg _) hder hyb
      hdisk (two_exp_le _ _ N (by nlinarith)) (by rw [hxy]; exact hαF)
    exact final_contra ‖multiaffine a' xC‖ (t ^ 2) b α (Real.exp (-(k * R / 100)))
      (2 * N * (κ * Q)) N hb2 (norm_nonneg _) (by positivity) hcore hlt hbZ hfin
  · rw [one_div, htdef, ← Real.exp_neg]

/-- The extrapolation of §31.3 [low:H:s3] for `F₀ = det L`, `L = I + [d + x] C`: for an
absolute `ε₀`, on the coordinate cutoff one has `|det L| ≥ e^{-kR/400}` except with probability
`e^{-kR/1000}`. -/
theorem det_lower_event :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ R : ℝ, 600 ≤ R → ∀ k : ℕ, 9 ≤ k → ∀ n : ℕ, k ≤ n →
      ∀ (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (σ : ℝ) (w : Fin n → ℝ) (H : ℝ),
      0 < σ →
      (∀ i, |d i| + σ * R * n ≤ w i) →
      0 ≤ H →
      (H + 1) * logQ σ w ≤ ε * k * R →
      ExteriorBudget k C w H →
      (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)
          {x | (∀ i, |x i| ≤ σ * R * n) ∧
            ‖(1 + rdiag (d + x) * C).det‖ < Real.exp (-(k * R / 400))} ≤
        ENNReal.ofReal (Real.exp (-(k * R / 1000))) := by
  obtain ⟨C₁, hC₁, hdub⟩ := derivative_union_bound
  set κ := 5 + Real.log (2 + C₁) with hκ
  have hκ1 : 1 ≤ κ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + C₁ by linarith)
    linarith
  refine ⟨1 / (1000000 * κ), by positivity, ?_⟩
  intro ε hε hε0 R hR k hk n hkn C d σ w H hσ hw hH h5 h7
  have hκε : κ * ε ≤ 1 / 1000000 := by
    calc κ * ε ≤ κ * (1 / (1000000 * κ)) := mul_le_mul_of_nonneg_left hε0 (by linarith)
      _ = 1 / 1000000 := by field_simp
  have hn : 1 ≤ n := by omega
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcut0 : 0 < σ * R * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < R := by linarith
    positivity
  have hwpos : ∀ i, 0 < w i := fun i => by linarith [hw i, abs_nonneg (d i)]
  have hQ1 := one_le_logQ σ w
  set Q := logQ σ w with hQdef
  set U₀ : Matrix (Fin n) (Fin 0) ℂ := 0
  set Y₀ : Matrix (Fin 0) (Fin n) ℂ := 0
  obtain ⟨a, ha⟩ := det_bordered_multiaffine C U₀ Y₀
  set dC : Fin n → ℂ := fun i => (d i : ℂ) with hdC
  set a' : Finset (Fin n) → ℂ := fun S => partialS a S dC with ha'
  have hF : ∀ z : Fin n → ℂ, multiaffine a' z = (1 + diagonal (dC + z) * C).det := by
    intro z
    rw [multiaffine_shift, ← ha, det_bordered_zero]
  have hαF : (1 : ℝ) ≤ ‖multiaffine a' (-dC)‖ := by
    rw [hF, add_neg_cancel, show diagonal (0 : Fin n → ℂ) = 0 from diagonal_zero,
      Matrix.zero_mul, add_zero, det_one, norm_one]
  have ha'ne : a' ≠ 0 := by
    intro h0
    rw [h0] at hαF
    simp only [multiaffine, Pi.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero] at hαF
    linarith
  set t := Real.exp (k * R / 1000) with htdef
  have ht : 0 < t := Real.exp_pos _
  have hμ := hdub n σ hσ a' ha'ne t ht
  set N := ⌈10 * (1 + H)⌉₊ with hNdef
  have hNge : 10 * (1 + H) ≤ N := Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 10 * (1 + H) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set q := C₁ * n ^ 4 / σ with hq
  set b := 2 + n * q * ‖rdiag w‖ with hb
  have hb2 : 2 ≤ b := by
    have : 0 ≤ (n : ℝ) * q * ‖rdiag w‖ := by positivity
    linarith
  have hbQ : b ≤ Real.exp (κ * Q) := b_le_exp C₁ σ ‖rdiag w‖ n hC₁ hσ (norm_nonneg _) hn
  have hbZ : b ^ (2 * N) ≤ Real.exp (2 * N * (κ * Q)) := by
    calc b ^ (2 * N) ≤ Real.exp (κ * Q) ^ (2 * N) := pow_le_pow_left₀ (by linarith) hbQ _
      _ = Real.exp (2 * N * (κ * Q)) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have hfin : 2 * Real.exp (-(k * R / 400)) * t ^ 2 * Real.exp (2 * N * (κ * Q)) ≤
      Real.exp (-0) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp := rowC_exponent (k * R) ε κ H Q N (by nlinarith) hκ1 hκε hQ1 hH
      (by linarith) hNle
    calc 2 * Real.exp (-(k * R / 400)) * t ^ 2 * Real.exp (2 * N * (κ * Q))
        ≤ Real.exp 1 * Real.exp (-(k * R / 400)) * t ^ 2 * Real.exp (2 * N * (κ * Q)) := by
          gcongr
      _ = Real.exp (1 + -(k * R / 400) + 2 * (k * R / 1000) + 2 * N * (κ * Q)) := by
          rw [htdef, ← Real.exp_natCast_mul, Real.exp_add, Real.exp_add, Real.exp_add]
          push_cast
          ring_nf
      _ ≤ Real.exp (-0) := Real.exp_le_exp.2 (by rw [neg_zero]; exact hexp)
  refine le_trans (measure_mono ?_) (hμ.trans_eq ?_)
  · intro x hx
    obtain ⟨hcut, hlt⟩ := hx
    by_contra hno
    set xC : Fin n → ℂ := fun i => (x i : ℂ) with hxC
    have hder : ∀ S : Finset (Fin n), S.Nonempty →
        ‖partialS a' S xC‖ ≤ ‖multiaffine a' xC‖ * t ^ 2 * q ^ S.card :=
      fun S hS => not_lt.1 fun h => hno ⟨S, hS, h⟩
    have hFx : (1 + rdiag (d + x) * C).det = multiaffine a' xC := by
      rw [hF, rdiag_add]
    rw [hFx] at hlt
    set y : Fin n → ℂ := -(dC + xC) with hy
    have hyb : ∀ i, ‖y i‖ ≤ ‖rdiag w‖ := by
      intro i
      rw [hy, Pi.neg_apply, norm_neg]
      exact (shift_le d x w _ hw hcut i).trans (le_norm_rdiag w i)
    have hdisk : ∀ s : ℂ, ‖s‖ ≤ 2 → ‖multiaffine a' (xC + s • y)‖ ≤ Real.exp H := by
      intro s hs
      rw [hF]
      have hU₀ : U₀ᴴ * U₀ = 1 := by
        ext i
        exact i.elim0
      have hV₀ : (0 : Matrix (Fin 0) (Fin 0) ℂ)ᴴ * 0 = 1 := by
        ext i
        exact i.elim0
      have h := disk_bound C (0 : Matrix (Fin 0) (Fin n) ℂ) w H hwpos h7 (Nat.zero_le k)
        (dC + (xC + s • y)) (fun i => ?_) U₀ 0 hU₀ hV₀
      · rw [det_bordered_zero, Nat.cast_zero, zero_mul, add_zero] at h
        exact h
      have he : (dC + (xC + s • y)) i = (1 - s) * ((d i : ℂ) + (x i : ℂ)) := by
        simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hdC, hxC]
        ring
      rw [he, norm_mul]
      have h1s : ‖1 - s‖ ≤ 3 := by
        calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ 3 := by rw [norm_one]; linarith
      have := shift_le d x w _ hw hcut i
      have := hwpos i
      calc ‖1 - s‖ * ‖(d i : ℂ) + (x i : ℂ)‖ ≤ 3 * w i := by gcongr
        _ ≤ 4 * w i := by linarith
    have hxy : xC + y = -dC := by
      rw [hy]
      abel
    have hcore := extrap_core a' xC y (t ^ 2) q ‖rdiag w‖ H 1 N
      (one_le_pow₀ (Real.one_le_exp (by positivity))) (by positivity) (norm_nonneg _) hder hyb
      hdisk (by simpa using two_exp_le H 0 N (by simpa using hNge))
      (by rw [hxy]; exact hαF)
    exact final_contra ‖multiaffine a' xC‖ (t ^ 2) b 1 (Real.exp (-(k * R / 400)))
      (2 * N * (κ * Q)) N hb2 (norm_nonneg _) (by positivity) hcore hlt hbZ
      (by simpa using hfin)
  · rw [one_div, htdef, ← Real.exp_neg]

/-- The Schur step of §31.2 [low:H:s2]: on the cutoff, if `L = I + [d + x] C` is invertible
and the bordered determinant is at least `e^{-kR/100}`, then
`s_{⌊k/2⌋+1}(B L⁻¹ U) ≥ e^{-R}`. -/
theorem sv_resolvent_lower {n m k : ℕ} (R ε : ℝ) (C : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin n) (Fin k) ℂ)
    (V : Matrix (Fin m) (Fin k) ℂ) (d x : Fin n → ℝ) (σ : ℝ) (w : Fin n → ℝ) (H ℓ : ℝ)
    (hR : 600 ≤ R) (hk : 9 ≤ k) (hkn : k ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000)
    (hσ : 0 < σ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hw : ∀ i, |d i| + σ * R * n ≤ w i) (hx : ∀ i, |x i| ≤ σ * R * n)
    (hH : 0 ≤ H) (h5 : (H + 1) * logQ σ w ≤ ε * k * R) (hℓ : 0 ≤ ℓ)
    (h6 : k * (1 + Real.posLog (‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖)) + ℓ) * logQ σ w ≤
      ε * k * R)
    (h7 : ExteriorBudget k C w H) (hL : IsUnit (1 + rdiag (d + x) * C).det)
    (hF : Real.exp (-(k * R / 100)) ≤
      ‖(bordered (1 + rdiag (d + x) * C) U (Vᴴ * B)).det‖) :
    Real.exp (-R) ≤ sv (B * (1 + rdiag (d + x) * C)⁻¹ * U) (k / 2) := by
  set L := 1 + rdiag (d + x) * C with hLdef
  set M := B * L⁻¹ * U with hM
  set j := k / 2 with hjdef
  have hjk : j ≤ k := Nat.div_le_self k 2
  have hn : 1 ≤ n := by omega
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcut0 : 0 < σ * R * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < R := by linarith
    positivity
  have hwpos : ∀ i, 0 < w i := fun i => by linarith [hw i, abs_nonneg (d i)]
  have hQ1 := one_le_logQ σ w
  set Q := logQ σ w with hQdef
  set β := ‖B‖ * √(‖rdiag w‖ * ‖rdiag w⁻¹‖) with hβ
  have hpβ : 0 ≤ Real.posLog β := Real.posLog_nonneg
  -- the bordered determinant with the frames `U`, `V`
  have hS1 : ‖(bordered L U (Vᴴ * B)).det‖ ≤ ‖L.det‖ * ∏ i ∈ Finset.range k, sv M i := by
    rw [bordered_det_eq_schur L U (Vᴴ * B) hL, norm_mul]
    gcongr
    rw [norm_det_eq_prod_sv]
    refine Finset.prod_le_prod₀ (fun _ _ => sv_nonneg'' _ _) fun i _ => ?_
    have h := sv_mul_mul_le Vᴴ M (1 : Matrix (Fin k) (Fin k) ℂ) i
    have he : Vᴴ * M * (1 : Matrix (Fin k) (Fin k) ℂ) = Vᴴ * B * L⁻¹ * U := by
      rw [Matrix.mul_one, hM]
      simp only [Matrix.mul_assoc]
    rw [he] at h
    have hVn : ‖Vᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact norm_le_one_of_isometry'' V hV
    have h1n := norm_one_le'' (n := k)
    have hs := sv_nonneg'' M i
    calc sv (Vᴴ * B * L⁻¹ * U) i ≤ ‖Vᴴ‖ * ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ * sv M i := h
      _ ≤ 1 * 1 * sv M i := by gcongr
      _ = sv M i := by ring
  have hprod_pos : 0 < ‖L.det‖ * ∏ i ∈ Finset.range k, sv M i :=
    (Real.exp_pos _).trans_le (hF.trans hS1)
  have hpos : ∀ l < k, 0 < sv M l := by
    intro l hl
    by_contra h
    have h0 : sv M l = 0 := le_antisymm (not_lt.1 h) (sv_nonneg'' M l)
    have : ∏ i ∈ Finset.range k, sv M i = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hl) h0
    rw [this, mul_zero] at hprod_pos
    exact lt_irrefl _ hprod_pos
  -- the frames of the first `j` singular values
  obtain ⟨P, V', hP, hV', hdiag, -⟩ := exists_sv_frames M j hjk fun l hl => hpos l (by omega)
  set U' := U * P with hU'def
  have hU' : U'ᴴ * U' = 1 := by
    rw [hU'def, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U P, hU,
      Matrix.one_mul, hP]
  have hB2 : ‖L.det‖ * ∏ i ∈ Finset.range j, sv M i ≤ Real.exp (H + j * Real.posLog β) := by
    have hdet : (bordered L U' (V'ᴴ * B)).det = L.det * ∏ i : Fin j, ((sv M i : ℝ) : ℂ) := by
      rw [bordered_det_eq_schur L U' (V'ᴴ * B) hL]
      have : V'ᴴ * B * L⁻¹ * U' = V'ᴴ * M * P := by
        rw [hU'def, hM]
        simp only [Matrix.mul_assoc]
      rw [this, hdiag, det_diagonal]
    have hbd := disk_bound C B w H hwpos h7 hjk (fun i => (((d + x) i : ℝ) : ℂ))
      (fun i => by
        have := shift_le d x w _ hw hx i
        have := hwpos i
        simp only [Pi.add_apply, Complex.ofReal_add]
        linarith) U' V' hU' hV'
    have hLv : 1 + diagonal (fun i => (((d + x) i : ℝ) : ℂ)) * C = L := rfl
    rw [hLv, hdet, norm_mul, norm_prod] at hbd
    simp only [Complex.norm_real, Real.norm_eq_abs] at hbd
    rw [Fin.prod_univ_eq_prod_range (fun i => |sv M i|) j] at hbd
    rwa [Finset.prod_congr rfl fun i _ => abs_of_nonneg (sv_nonneg'' M i)] at hbd
  have hsplit : ∏ i ∈ Finset.range k, sv M i =
      (∏ i ∈ Finset.range j, sv M i) * ∏ i ∈ Finset.Ico j k, sv M i :=
    (Finset.prod_range_mul_prod_Ico _ hjk).symm
  have htail : ∏ i ∈ Finset.Ico j k, sv M i ≤ sv M j ^ (k - j) := by
    calc ∏ i ∈ Finset.Ico j k, sv M i ≤ ∏ i ∈ Finset.Ico j k, sv M j :=
          Finset.prod_le_prod₀ (fun _ _ => sv_nonneg'' _ _) fun i hi =>
            sv_anti M (Finset.mem_Ico.1 hi).1
      _ = sv M j ^ (k - j) := by rw [Finset.prod_const, Nat.card_Ico]
  have hchain : Real.exp (-(k * R / 100)) ≤
      Real.exp (H + j * Real.posLog β) * sv M j ^ (k - j) := by
    have hp0 : 0 ≤ ∏ i ∈ Finset.Ico j k, sv M i :=
      Finset.prod_nonneg fun _ _ => sv_nonneg'' _ _
    calc Real.exp (-(k * R / 100)) ≤ ‖L.det‖ * ∏ i ∈ Finset.range k, sv M i := hF.trans hS1
      _ = (‖L.det‖ * ∏ i ∈ Finset.range j, sv M i) * ∏ i ∈ Finset.Ico j k, sv M i := by
          rw [hsplit, mul_assoc]
      _ ≤ Real.exp (H + j * Real.posLog β) * sv M j ^ (k - j) :=
          mul_le_mul hB2 htail hp0 (Real.exp_pos _).le
  by_contra hlt
  push Not at hlt
  have hkj : 0 < k - j := by omega
  have hpow : sv M j ^ (k - j) < Real.exp (-R) ^ (k - j) :=
    pow_lt_pow_left₀ hlt (sv_nonneg'' M j) hkj.ne'
  have hexp : Real.exp (-R) ^ (k - j) = Real.exp (-(((k - j : ℕ) : ℝ) * R)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hlt2 : Real.exp (-(k * R / 100)) <
      Real.exp (H + j * Real.posLog β + -(((k - j : ℕ) : ℝ) * R)) := by
    rw [Real.exp_add, ← hexp]
    exact hchain.trans_lt (mul_lt_mul_of_pos_left hpow (Real.exp_pos _))
  rw [Real.exp_lt_exp] at hlt2
  -- the exponent: `H + j log⁺ β ≤ 2 ε k R` and `k - j ≥ k / 2`
  have hkj' : ((k - j : ℕ) : ℝ) = k - j := Nat.cast_sub hjk
  have h2j : (2 * j : ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hHb : H ≤ ε * k * R := by nlinarith
  have hjb : j * Real.posLog β ≤ ε * k * R := by
    have h1 : (j : ℝ) * Real.posLog β ≤ k * (1 + Real.posLog β + ℓ) :=
      by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : (k : ℝ) * (1 + Real.posLog β + ℓ) ≤ k * (1 + Real.posLog β + ℓ) * Q :=
      le_mul_of_one_le_right (by positivity) hQ1
    linarith
  have hεkR : ε * k * R ≤ 1 / 1000000 * (k * R) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hε' (by positivity)
  rw [hkj'] at hlt2
  nlinarith

/-! ### Instances -/

/-- The first `k` columns of the identity of order `k + 1`. -/
local notation "firstCols " k:max => (Matrix.submatrix (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
  id (Fin.castSucc : Fin k → Fin (k + 1)))

end Anderson2D.TwoGauss
