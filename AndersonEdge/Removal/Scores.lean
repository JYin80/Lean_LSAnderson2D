module

public import AndersonEdge.Removal.Basic
public import Anderson2D.Profiles.Scores

/-!
# The aperture carried by the scores

The score process of §54.5 on the clock grid and the aperture of the rows with a positive score.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant
open ComplexConjugate

/-! ### Weighted Hilbert–Schmidt sums -/

section Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `Σ_ik ‖M_ik‖² = Re tr(M Mᴴ)`. -/
private theorem rsc_frob_eq (M : Matrix ι ι ℂ) :
    ∑ i, ∑ k, ‖M i k‖ ^ 2 = (Matrix.trace (M * Mᴴ)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Right multiplication by a unitary matrix keeps `Σ_ik ‖M_ik‖²`. -/
private theorem rsc_frob_mul_unitary {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (M : Matrix ι ι ℂ) : ∑ i, ∑ k, ‖(M * S) i k‖ ^ 2 = ∑ i, ∑ k, ‖M i k‖ ^ 2 := by
  have hSS : S * Sᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hS
  rw [rsc_frob_eq, rsc_frob_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc S, hSS, Matrix.one_mul]

/-- Left multiplication by a unitary matrix keeps `Σ_ik ‖M_ik‖²`. -/
private theorem rsc_frob_unitary_mul {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (M : Matrix ι ι ℂ) : ∑ i, ∑ k, ‖(S * M) i k‖ ^ 2 = ∑ i, ∑ k, ‖M i k‖ ^ 2 := by
  have hSS : Sᴴ * S = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hS
  rw [rsc_frob_eq, rsc_frob_eq, Matrix.conjTranspose_mul, Matrix.trace_mul_comm,
    Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hSS, Matrix.one_mul, Matrix.trace_mul_comm]

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²`. -/
private theorem rsc_norm_add_sq {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h0 := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- `Σ_ik ‖(M(S − 1))_ik‖² ≤ 4 Σ_ik ‖M_ik‖²` for unitary `S`. -/
private theorem rsc_frob_mul_B {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (M : Matrix ι ι ℂ) : ∑ i, ∑ k, ‖(M * (S - 1)) i k‖ ^ 2 ≤ 4 * ∑ i, ∑ k, ‖M i k‖ ^ 2 := by
  have h : ∀ i k, ‖(M * (S - 1)) i k‖ ^ 2 ≤ 2 * ‖(M * S) i k‖ ^ 2 + 2 * ‖M i k‖ ^ 2 := by
    intro i k
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, sub_eq_add_neg]
    simpa using rsc_norm_add_sq ((M * S) i k) (-M i k)
  calc _ ≤ ∑ i, ∑ k, (2 * ‖(M * S) i k‖ ^ 2 + 2 * ‖M i k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h i k
    _ = 2 * (∑ i, ∑ k, ‖(M * S) i k‖ ^ 2) + 2 * ∑ i, ∑ k, ‖M i k‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [rsc_frob_mul_unitary hS]; ring

/-- `Σ_ik ‖((S − 1)M)_ik‖² ≤ 4 Σ_ik ‖M_ik‖²` for unitary `S`. -/
private theorem rsc_frob_B_mul {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ)
    (M : Matrix ι ι ℂ) : ∑ i, ∑ k, ‖((S - 1) * M) i k‖ ^ 2 ≤ 4 * ∑ i, ∑ k, ‖M i k‖ ^ 2 := by
  have h : ∀ i k, ‖((S - 1) * M) i k‖ ^ 2 ≤ 2 * ‖(S * M) i k‖ ^ 2 + 2 * ‖M i k‖ ^ 2 := by
    intro i k
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_add_neg]
    simpa using rsc_norm_add_sq ((S * M) i k) (-M i k)
  calc _ ≤ ∑ i, ∑ k, (2 * ‖(S * M) i k‖ ^ 2 + 2 * ‖M i k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h i k
    _ = 2 * (∑ i, ∑ k, ‖(S * M) i k‖ ^ 2) + 2 * ∑ i, ∑ k, ‖M i k‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [rsc_frob_unitary_mul hS]; ring

/-- The scalar case of the weighted bound: with `T = B[D]B`, `B = S − 1`, `|D_j| ≤ K`,
`Σ_i |Σ_k (f_i − f_k)² Re(B̄_ik T_ik)| ≤ 4(K + 1) Σ_ik (f_i − f_k)² |B_ik|²`. -/
private theorem rsc_hs_scalar {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {D : ι → ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ j, ‖D j‖ ≤ K) (f : ι → ℝ) :
    ∑ i, |∑ k, (f i - f k) ^ 2 *
        (conj ((S - 1) i k) * ((S - 1) * Matrix.diagonal D * (S - 1)) i k).re| ≤
      4 * (K + 1) * ∑ i, ∑ k, (f i - f k) ^ 2 * ‖(S - 1) i k‖ ^ 2 := by
  set B := S - 1 with hB
  set Cm : Matrix ι ι ℂ := Matrix.of fun i k => ((f i - f k : ℝ) : ℂ) * B i k with hCm
  set P := Cm * Matrix.diagonal D * B with hP
  set Q := B * Matrix.diagonal D * Cm with hQ
  have h3 : ∀ (X Y : Matrix ι ι ℂ) i k, (X * Matrix.diagonal D * Y) i k =
      ∑ j, X i j * D j * Y j k := by
    intro X Y i k
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  have hkey : ∀ i k, ((f i - f k : ℝ) : ℂ) * (B * Matrix.diagonal D * B) i k = (P + Q) i k := by
    intro i k
    rw [Matrix.add_apply, hP, hQ, h3, h3, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hCm, Matrix.of_apply]
    push_cast; ring
  set F := ∑ i, ∑ k, (f i - f k) ^ 2 * ‖B i k‖ ^ 2 with hF
  have hCmF : ∑ i, ∑ k, ‖Cm i k‖ ^ 2 = F := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hCm, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by positivity
  have hMD : ∑ i, ∑ k, ‖(Cm * Matrix.diagonal D) i k‖ ^ 2 ≤ K ^ 2 * F := by
    rw [← hCmF, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Matrix.mul_diagonal, norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD k) 2) (sq_nonneg _)
  have hDM : ∑ i, ∑ k, ‖(Matrix.diagonal D * Cm) i k‖ ^ 2 ≤ K ^ 2 * F := by
    rw [← hCmF, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Matrix.diagonal_mul, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD i) 2) (sq_nonneg _)
  have hPF : ∑ i, ∑ k, ‖P i k‖ ^ 2 ≤ 4 * (K ^ 2 * F) :=
    (rsc_frob_mul_B hS _).trans (by linarith)
  have hQF : ∑ i, ∑ k, ‖Q i k‖ ^ 2 ≤ 4 * (K ^ 2 * F) := by
    rw [hQ, Matrix.mul_assoc]
    exact (rsc_frob_B_mul hS _).trans (by linarith)
  have hPQ : ∑ i, ∑ k, ‖(P + Q) i k‖ ^ 2 ≤ 16 * K ^ 2 * F := by
    calc _ ≤ ∑ i, ∑ k, (2 * ‖P i k‖ ^ 2 + 2 * ‖Q i k‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
            rw [Matrix.add_apply]; exact rsc_norm_add_sq _ _
      _ = 2 * (∑ i, ∑ k, ‖P i k‖ ^ 2) + 2 * ∑ i, ∑ k, ‖Q i k‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hK1 : 0 < K + 1 := by linarith
  -- pointwise `|(f_i − f_k)² Re(B̄ T)| ≤ 2(K + 1)|Cm|² + |P + Q|²/(8(K + 1))`
  have hpt : ∀ i k, |(f i - f k) ^ 2 *
      (conj (B i k) * (B * Matrix.diagonal D * B) i k).re| ≤
      2 * (K + 1) * ‖Cm i k‖ ^ 2 + ‖(P + Q) i k‖ ^ 2 / (8 * (K + 1)) := by
    intro i k
    have hre : (f i - f k) ^ 2 * (conj (B i k) * (B * Matrix.diagonal D * B) i k).re =
        (conj (Cm i k) * (P + Q) i k).re := by
      rw [← hkey, hCm, Matrix.of_apply, map_mul, Complex.conj_ofReal]
      rw [show ((f i - f k : ℝ) : ℂ) * conj (B i k) * (((f i - f k : ℝ) : ℂ) *
          (B * Matrix.diagonal D * B) i k) = (((f i - f k) ^ 2 : ℝ) : ℂ) *
          (conj (B i k) * (B * Matrix.diagonal D * B) i k) by push_cast; ring]
      rw [Complex.re_ofReal_mul]
    rw [hre]
    have h1 : |(conj (Cm i k) * (P + Q) i k).re| ≤ ‖Cm i k‖ * ‖(P + Q) i k‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    refine h1.trans ?_
    rw [← sub_nonneg]
    have h8 : (8 * (K + 1)) ≠ 0 := by positivity
    have : 2 * (K + 1) * ‖Cm i k‖ ^ 2 + ‖(P + Q) i k‖ ^ 2 / (8 * (K + 1)) -
        ‖Cm i k‖ * ‖(P + Q) i k‖ =
        (4 * (K + 1) * ‖Cm i k‖ - ‖(P + Q) i k‖) ^ 2 / (8 * (K + 1)) := by
      field_simp; ring
    rw [this]; positivity
  calc ∑ i, |∑ k, (f i - f k) ^ 2 * (conj (B i k) * (B * Matrix.diagonal D * B) i k).re|
      ≤ ∑ i, ∑ k, |(f i - f k) ^ 2 * (conj (B i k) * (B * Matrix.diagonal D * B) i k).re| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, (2 * (K + 1) * ‖Cm i k‖ ^ 2 + ‖(P + Q) i k‖ ^ 2 / (8 * (K + 1))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
    _ = 2 * (K + 1) * (∑ i, ∑ k, ‖Cm i k‖ ^ 2) +
          (∑ i, ∑ k, ‖(P + Q) i k‖ ^ 2) / (8 * (K + 1)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    _ ≤ 2 * (K + 1) * F + 16 * K ^ 2 * F / (8 * (K + 1)) := by
        rw [hCmF]; gcongr
    _ ≤ 4 * (K + 1) * F := by
        have : 16 * K ^ 2 * F / (8 * (K + 1)) ≤ 2 * (K + 1) * F := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith

/-- The weighted bound for vector data in a real inner product space: with `r_ik = ‖X_i − X_k‖`,
`Σ_i |Σ_k r_ik² Re(B̄_ik T_ik)| ≤ 4(K + 1) Σ_ik r_ik² |B_ik|²`. -/
private theorem rsc_hs_vec {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {D : ι → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ j, ‖D j‖ ≤ K) (X : ι → F) :
    ∑ i, |∑ k, ‖X i - X k‖ ^ 2 *
        (conj ((S - 1) i k) * ((S - 1) * Matrix.diagonal D * (S - 1)) i k).re| ≤
      4 * (K + 1) * ∑ i, ∑ k, ‖X i - X k‖ ^ 2 * ‖(S - 1) i k‖ ^ 2 := by
  set V := Submodule.span ℝ (Set.range X) with hV
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
  set b := stdOrthonormalBasis ℝ V with hb
  set X' : ι → V := fun i => ⟨X i, Submodule.subset_span ⟨i, rfl⟩⟩ with hX'
  set f : Fin (Module.finrank ℝ V) → ι → ℝ := fun a i => inner ℝ (b a) (X' i) with hf
  have hnorm : ∀ i k, ‖X i - X k‖ ^ 2 = ∑ a, (f a i - f a k) ^ 2 := by
    intro i k
    have h1 : ‖X i - X k‖ = ‖X' i - X' k‖ := by
      rw [← Submodule.norm_coe (X' i - X' k), Submodule.coe_sub]
    rw [h1, ← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sub_right, Real.norm_eq_abs, sq_abs]
  set T := (S - 1) * Matrix.diagonal D * (S - 1)
  calc ∑ i, |∑ k, ‖X i - X k‖ ^ 2 * (conj ((S - 1) i k) * T i k).re|
      = ∑ i, |∑ a, ∑ k, (f a i - f a k) ^ 2 * (conj ((S - 1) i k) * T i k).re| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [hnorm, Finset.sum_mul]
    _ ≤ ∑ i, ∑ a, |∑ k, (f a i - f a k) ^ 2 * (conj ((S - 1) i k) * T i k).re| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, ∑ i, |∑ k, (f a i - f a k) ^ 2 * (conj ((S - 1) i k) * T i k).re| :=
        Finset.sum_comm
    _ ≤ ∑ a, 4 * (K + 1) * ∑ i, ∑ k, (f a i - f a k) ^ 2 * ‖(S - 1) i k‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => rsc_hs_scalar hS hK hD (f a)
    _ = 4 * (K + 1) * ∑ i, ∑ k, ‖X i - X k‖ ^ 2 * ‖(S - 1) i k‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hnorm, Finset.sum_mul]

end Frobenius

/-! ### One closure at a physical state -/

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `W_ik ≥ 0`. -/
private theorem rsc_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem rsc_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => rsc_W_nonneg S i k

/-- `W_ik ≤ α_i`. -/
private theorem rsc_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun k => scatW S i k) (fun k _ => rsc_W_nonneg S i k)
    (Finset.mem_univ k)

/-- A vanishing row sum kills the row of `B`. -/
private theorem rsc_row_zero {S : Matrix ι ι ℂ} {i : ι} (h : scatAlpha S i = 0) (k : ι) :
    (S - 1) i k = 0 := by
  have h1 := rsc_W_le_alpha S i k
  have h0 := rsc_W_nonneg S i k
  have h2 : scatW S i k = 0 := by linarith
  unfold scatW at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

omit [Fintype ι] in
/-- `B = S − 1` is symmetric with `S`. -/
private theorem rsc_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) k i = (S - 1) i k := by
  have := congrFun (congrFun hsym i) k
  simp only [Matrix.transpose_apply] at this
  simp only [Matrix.sub_apply, Matrix.one_apply, this, eq_comm]

omit [Fintype ι] in
/-- `W` is symmetric with `S`. -/
private theorem rsc_W_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    scatW S k i = scatW S i k := by
  unfold scatW; rw [rsc_B_symm hsym]

/-- `α_i P_ij ≤ W_ij`. -/
private theorem rsc_alpha_P_le (S : Matrix ι ι ℂ) (i j : ι) :
    scatAlpha S i * scatP S i j ≤ scatW S i j := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]; exact rsc_W_nonneg S i j
  · rw [mul_div_cancel₀ _ h]

omit [Fintype ι] in
/-- `0 ≤ ν_i ≤ 1` for `0 ≤ p ≤ 1`. -/
private theorem rsc_nu_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j i : ι) :
    0 ≤ closeNu p j i ∧ closeNu p j i ≤ 1 := by
  unfold closeNu; split_ifs <;> constructor <;> linarith

/-- `‖a + b‖² = ‖a‖² + 2 Re(ā b) + ‖b‖²` in `ℂ`. -/
private theorem rsc_norm_add_sq_eq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (conj a * b).re + ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The quadratic part: `Σ_ijk r_ik² W_ij W_jk/α_j ≤ 4 Σ_i d_i`, from
`r_ik² ≤ 2r_ij² + 2r_jk²`, `Σ_k W_jk ≤ α_j` and `Σ_i W_ij = α_j`. -/
private theorem rsc_quad_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (X : ι → F) :
    ∑ i, ∑ j, ∑ k, ‖X i - X k‖ ^ 2 * (scatW S i j * scatW S j k / scatAlpha S j) ≤
      4 * ∑ i, rowEn (scatW S) X i := by
  set W := scatW S with hW
  set α := scatAlpha S with hα
  have hq : ∀ j k, 0 ≤ W j k / α j := fun j k =>
    div_nonneg (rsc_W_nonneg S j k) (rsc_alpha_nonneg S j)
  have hpt : ∀ i j k, ‖X i - X k‖ ^ 2 * (W i j * W j k / α j) ≤
      2 * (W i j * ‖X i - X j‖ ^ 2) * (W j k / α j) +
        2 * (W j k / α j * ‖X j - X k‖ ^ 2) * W i j := by
    intro i j k
    have h := rsc_norm_add_sq (X i - X j) (X j - X k)
    rw [sub_add_sub_cancel] at h
    have hq' : 0 ≤ W i j * W j k / α j := by
      rw [mul_div_assoc]; exact mul_nonneg (rsc_W_nonneg S i j) (hq j k)
    calc ‖X i - X k‖ ^ 2 * (W i j * W j k / α j)
        ≤ (2 * ‖X i - X j‖ ^ 2 + 2 * ‖X j - X k‖ ^ 2) * (W i j * W j k / α j) :=
          mul_le_mul_of_nonneg_right h hq'
      _ = _ := by ring
  have hrow : ∀ j, ∑ k, W j k / α j ≤ 1 := fun j => by
    rw [← Finset.sum_div]; exact div_self_le_one _
  have hcol : ∀ j, ∑ i, W i j = α j := fun j => by
    rw [hα]; unfold scatAlpha
    exact Finset.sum_congr rfl fun i _ => rsc_W_symm hsym j i
  have hd : ∀ i, rowEn W X i = ∑ j, W i j * ‖X i - X j‖ ^ 2 := fun i => rfl
  calc ∑ i, ∑ j, ∑ k, ‖X i - X k‖ ^ 2 * (W i j * W j k / α j)
      ≤ ∑ i, ∑ j, ∑ k, (2 * (W i j * ‖X i - X j‖ ^ 2) * (W j k / α j) +
          2 * (W j k / α j * ‖X j - X k‖ ^ 2) * W i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => hpt i j k
    _ = (∑ i, ∑ j, 2 * (W i j * ‖X i - X j‖ ^ 2) * ∑ k, W j k / α j) +
          ∑ j, ∑ k, 2 * (W j k / α j * ‖X j - X k‖ ^ 2) * ∑ i, W i j := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ ≤ (∑ i, ∑ j, 2 * (W i j * ‖X i - X j‖ ^ 2)) +
          ∑ j, ∑ k, 2 * (W j k * ‖X j - X k‖ ^ 2) := by
        refine add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
          (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_)
        · have h0 : 0 ≤ 2 * (W i j * ‖X i - X j‖ ^ 2) :=
            mul_nonneg zero_le_two (mul_nonneg (rsc_W_nonneg S i j) (sq_nonneg _))
          calc 2 * (W i j * ‖X i - X j‖ ^ 2) * ∑ k, W j k / α j
              ≤ 2 * (W i j * ‖X i - X j‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left (hrow j) h0
            _ = _ := mul_one _
        · rw [hcol j]
          have hle : W j k / α j * α j ≤ W j k := by
            by_cases h0 : α j = 0
            · rw [h0, mul_zero]; exact rsc_W_nonneg S j k
            · rw [div_mul_cancel₀ _ h0]
          have := mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two (sq_nonneg ‖X j - X k‖))
          nlinarith
    _ = 4 * ∑ i, rowEn W X i := by
        simp only [hd, ← Finset.mul_sum]; ring

end Weights

/-! ### The closure variable under a shift law -/

section ShiftLaw

/-- `z = (y + iβ)/(y − iβ)` is continuous in `y` for `β > 0`. -/
private theorem rsc_phase_cont {β : ℝ} (hβ : 0 < β) : Continuous (closePhase β) := by
  unfold closePhase
  refine Continuous.div (by fun_prop) (by fun_prop) fun y h => ?_
  have := congrArg Complex.im h
  simp at this
  linarith

/-- `z ≠ 1` for `β > 0`. -/
private theorem rsc_phase_ne_one {β : ℝ} (hβ : 0 < β) (y : ℝ) : closePhase β y ≠ 1 := by
  unfold closePhase
  have hne : ((y : ℂ) - β * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [Ne, div_eq_one_iff_eq hne]
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- `1 − b z ≠ 0` for `|b| < 1`, `|z| = 1`. -/
private theorem rsc_one_sub_ne {β : ℝ} (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) (y : ℝ) :
    1 - b * closePhase β y ≠ 0 := by
  intro h
  have h1 : b * closePhase β y = 1 := by linear_combination -h
  have := congrArg norm h1
  rw [norm_mul, norm_closePhase hβ, mul_one, norm_one] at this
  linarith

/-- A bounded measurable function is integrable for a finite measure. -/
private theorem rsc_integrable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  ⟨hf, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall h)⟩

/-- `U = ϖγ(z)` with `z = (y + iβ)/(y − iβ)`: continuity, `|U| ≤ 2`, `𝖤U = ϖμ` and
`𝖤|U|² = ϖ² 𝖤|γ|²` for any probability law of `y`. -/
private theorem rsc_U_facts (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β)
    {b : ℂ} (hb : ‖b‖ < 1) :
    Continuous (fun y => closeU b (closePhase β y)) ∧
      (∀ y, ‖closeU b (closePhase β y)‖ ≤ 2) ∧
      ∫ y, closeU b (closePhase β y) ∂ν = (closeAperture b : ℂ) * closeMean ν β b ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂ν =
        closeAperture b ^ 2 * ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 2 ∂ν := by
  have hb0 := norm_nonneg b
  have hϖ : 0 ≤ closeAperture b := by unfold closeAperture; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold closeU closeGamma
    exact continuous_const.mul (Continuous.div (rsc_phase_cont hβ)
      (continuous_const.sub (continuous_const.mul (rsc_phase_cont hβ)))
      (rsc_one_sub_ne hβ hb))
  · intro y
    have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this
      linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    unfold closeU closeGamma
    rw [norm_mul, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hϖ]
    calc closeAperture b * (1 / ‖1 - b * closePhase β y‖)
        ≤ closeAperture b * (1 / (1 - ‖b‖)) := by gcongr
      _ = 1 + ‖b‖ := by unfold closeAperture; field_simp; ring
      _ ≤ 2 := by linarith
  · unfold closeU closeMean
    simp only [hb.ne, ↓reduceIte]
    rw [integral_const_mul]
  · have : ∀ y, ‖closeU b (closePhase β y)‖ ^ 2 =
        closeAperture b ^ 2 * ‖closeGamma b (closePhase β y)‖ ^ 2 := by
      intro y
      unfold closeU
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ, mul_pow]
    simp_rw [this]
    rw [integral_const_mul]


/-- `𝖤[a + b Re(Uw) + d|U|²] = a + b Re(w 𝖤U) + d 𝖤|U|²` for bounded continuous `U`. -/
private theorem rsc_int_lin (ν : Measure ℝ) [IsProbabilityMeasure ν] {U : ℝ → ℂ}
    (hUc : Continuous U) (hUb : ∀ z, ‖U z‖ ≤ 2) (a b d : ℝ) (w : ℂ) :
    Integrable (fun z => a + b * (U z * w).re + d * ‖U z‖ ^ 2) ν ∧
      ∫ z, (a + b * (U z * w).re + d * ‖U z‖ ^ 2) ∂ν =
        a + b * ((∫ z, U z ∂ν) * w).re + d * ∫ z, ‖U z‖ ^ 2 ∂ν := by
  have hU : Integrable U ν := rsc_integrable hUc.aestronglyMeasurable 2 hUb
  have hUw : Integrable (fun z => U z * w) ν := hU.mul_const w
  have hre : Integrable (fun z => (U z * w).re) ν := hUw.re
  have hsq : Integrable (fun z => ‖U z‖ ^ 2) ν :=
    rsc_integrable (hUc.norm.pow 2).aestronglyMeasurable 4 fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := hUb z
      nlinarith [norm_nonneg (U z)]
  have h1 : Integrable (fun z => a + b * (U z * w).re) ν :=
    (integrable_const a).add (hre.const_mul b)
  refine ⟨h1.add (hsq.const_mul d), ?_⟩
  rw [integral_add h1 (hsq.const_mul d), integral_add (integrable_const a) (hre.const_mul b),
    integral_const, integral_const_mul, integral_const_mul, probReal_univ, one_smul]
  have := integral_re (𝕜 := ℂ) hUw
  simp only [RCLike.re_to_complex] at this
  rw [this, integral_mul_const]

end ShiftLaw


/-! ### The copy generator at a physical state -/

section Physical

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The shifts of open copies do not enter `Ĥ`. -/
private theorem rsc_physHam_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp} (hc : c ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physHam H σ A (Function.update y c z) = physHam H σ A y := by
  unfold physHam
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [Function.update_of_ne (fun h' => hc (by rw [← h']; exact h))]
  · rfl

/-- The shifts of open copies do not enter the state. -/
private theorem rsc_state_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    (τ E : ℝ) {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp} (hc : c ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physCopyState H σ τ A (Function.update y c z) E = physCopyState H σ τ A y E := by
  unfold physCopyState
  rw [rsc_physHam_update H σ hc]

omit [NeZero N] in
/-- Closing a copy at `c.1` leaves `n_x` unchanged at `x ≠ c.1`. -/
private theorem rsc_openCount_ne {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp}
    {x : Site N} (hx : x ≠ c.1) : openCount (insert c A) x = openCount A x := by
  unfold openCount
  refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
  have hne : (x, k) ≠ c := fun h => hx (by rw [← h])
  simp [hne]

omit [NeZero N] in
/-- `t_x ≥ τ`. -/
private theorem rsc_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

omit [NeZero N] in
/-- `n_x p_x ≤ 1`. -/
private theorem rsc_count_p_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (Site N × Fin ncp)) (x : Site N) : (openCount A x : ℝ) * copyP τ A x ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have ht : 0 < copyT τ A x := lt_of_lt_of_le hτ0 (rsc_copyT_ge hτ1 A x)
  unfold copyP
  rw [← mul_div_assoc, div_le_one ht]
  unfold copyT
  nlinarith [Nat.cast_nonneg (α := ℝ) (openCount A x)]

omit [NeZero N] in
/-- `p_x > 0`. -/
private theorem rsc_p_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (Site N × Fin ncp)) (x : Site N) : 0 < copyP τ A x := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  exact div_pos hβ (lt_of_lt_of_le hτ0 (rsc_copyT_ge hτ1.le A x))

/-- The state is unitary and symmetric when the argument is invertible and `σ ≥ 0`. -/
private theorem rsc_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (rsc_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

/-- An unmarked site `σ_j = 0` carries no row or column of `B`. -/
private theorem rsc_B_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ} (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) {j : Site N}
    (hj : σ j = 0) (i : Site N) : (physCopyState H σ τ A y E - 1) i j = 0 := by
  unfold physCopyState scatMatrix
  rw [add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal]
  simp [physAbsorb, hj]

/-- Closing a copy at an unmarked site changes nothing. -/
private theorem rsc_close_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ}
    (τ E : ℝ) (A : Finset (Site N × Fin ncp)) {c : Site N × Fin ncp} (hσ : σ c.1 = 0)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physCopyState H σ τ (insert c A) (Function.update y c z) E = physCopyState H σ τ A y E := by
  have hH : physHam H σ (insert c A) (Function.update y c z) = physHam H σ A y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = c.1
    · subst hx; simp [hσ]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hne : (x, k) ≠ c := fun h => hx (by rw [← h])
      simp only [Finset.mem_insert, hne, false_or]
      split_ifs <;> simp [Function.update_of_ne hne]
  have ha : physAbsorb σ τ (insert c A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = c.1
    · subst hx; simp [hσ]
    · unfold copyT; rw [rsc_openCount_ne hx]
  unfold physCopyState
  rw [hH, ha]

/-- Closing the open copy `c` at a marked site with shift `z` is the rank-one update:
`S' − 1 = B'` with `p = p_{c.1}` and phase `(z + iβ)/(z − iβ)`. -/
private theorem rsc_close_marked {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ}
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp) {A : Finset (Site N × Fin ncp)}
    {c : Site N × Fin ncp} (hc : c ∉ A) (hσ : 0 < σ c.1) (y : Site N × Fin ncp → ℝ) (E z : ℝ)
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det)
    (hd : 1 - closePhase (copyBeta τ ncp) z *
      closeB0 (physCopyState H σ τ A y E) (copyP τ A c.1) c.1 ≠ 0) :
    physCopyState H σ τ (insert c A) (Function.update y c z) E - 1 =
      closeNew (physCopyState H σ τ A y E) (copyP τ A c.1) c.1
        (closePhase (copyBeta τ ncp) z) := by
  obtain ⟨i, k₀⟩ := c
  have hy := rsc_state_update H σ τ E hc y z
  have hinv' : IsUnit (scatArg (physHam H σ A (Function.update y (i, k₀) z))
      (physAbsorb σ τ A) E 0).det := by
    rwa [rsc_physHam_update H σ hc]
  have hz : Function.update y (i, k₀) z (i, k₀) = z := Function.update_self _ _ _
  have h := (physCopyState_insert (H := H) (σ := σ) hτ0 hτ1 hncp hσ hc
    (Function.update y (i, k₀) z) E hinv' (by rw [hy, hz]; exact hd)).2
  rw [h, hy, hz, add_sub_cancel_left]
  rfl

/-- A copy closing at an unmarked site or at a site with `α_j = 0` changes nothing, and
column `j` of `B` vanishes. -/
private theorem rsc_trivial_case {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {E : ℝ}
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    (y : Site N × Fin ncp → ℝ) {c : Site N × Fin ncp} (hc : c ∉ A)
    (h0 : σ c.1 = 0 ∨ scatAlpha (physCopyState H σ τ A y E) c.1 = 0) :
    (∀ i, (physCopyState H σ τ A y E - 1) i c.1 = 0) ∧
      ∀ z : ℝ, physCopyState H σ τ (insert c A) (Function.update y c z) E =
        physCopyState H σ τ A y E := by
  by_cases hσ0 : σ c.1 = 0
  · exact ⟨fun i => rsc_B_unmarked H τ A y E hσ0 i,
      fun z => rsc_close_unmarked H τ E A hσ0 y z⟩
  have h0' : scatAlpha (physCopyState H σ τ A y E) c.1 = 0 := h0.resolve_left hσ0
  have hσc : 0 < σ c.1 := lt_of_le_of_ne (hσ _) (Ne.symm hσ0)
  set S := physCopyState H σ τ A y E with hSdef
  obtain ⟨-, hsym⟩ := rsc_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hrow := rsc_row_zero h0'
  have hcol : ∀ i, (S - 1) i c.1 = 0 := fun i => by
    rw [← rsc_B_symm hsym]; exact hrow i
  refine ⟨hcol, fun z => ?_⟩
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hb1 : closeB0 S (copyP τ A c.1) c.1 = 1 := by
    unfold closeB0; rw [hrow c.1]; simp
  have hd : 1 - closePhase (copyBeta τ ncp) z * closeB0 S (copyP τ A c.1) c.1 ≠ 0 := by
    rw [hb1, mul_one]
    exact sub_ne_zero.2 (rsc_phase_ne_one hβ z).symm
  have hnew := rsc_close_marked hτ0 hτ1 hncp hc hσc y E z (hinv A y) hd
  have hagg : closeNew S (copyP τ A c.1) c.1 (closePhase (copyBeta τ ncp) z) = S - 1 := by
    ext k l
    unfold closeNew closeAggregate
    rw [hcol k]
    by_cases hk : k = c.1
    · subst hk; simp [hrow]
    · by_cases hl : l = c.1
      · subst hl; simp [hcol]
      · simp [hk, hl]
  rw [hagg] at hnew
  exact sub_left_injective hnew

/-- One closure at a marked site with `α_j > 0`: `|b₀| < 1`, `ϖ = pσ_row`,
`(1 − p)α_j ≤ σ_row`, `ϖ|v_i| = pP_ij`, and the new apertures and weights. -/
private theorem rsc_main_case {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} (hp : ∀ i, copyP τ A i ≤ 1 / 32) {E : ℝ}
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    (y : Site N × Fin ncp → ℝ) {c : Site N × Fin ncp} (hc : c ∉ A) (hσc : 0 < σ c.1)
    (hαc : 0 < scatAlpha (physCopyState H σ τ A y E) c.1) :
    ‖closeB0 (physCopyState H σ τ A y E) (copyP τ A c.1) c.1‖ < 1 ∧
      closeAperture (closeB0 (physCopyState H σ τ A y E) (copyP τ A c.1) c.1) =
        copyP τ A c.1 * closeRowSigma (physCopyState H σ τ A y E) (copyP τ A c.1) c.1 ∧
      (1 - copyP τ A c.1) * scatAlpha (physCopyState H σ τ A y E) c.1 ≤
        closeRowSigma (physCopyState H σ τ A y E) (copyP τ A c.1) c.1 ∧
      (∀ i, closeAperture (closeB0 (physCopyState H σ τ A y E) (copyP τ A c.1) c.1) *
        ‖closeV (physCopyState H σ τ A y E) (copyP τ A c.1) c.1 i‖ =
          copyP τ A c.1 * scatP (physCopyState H σ τ A y E) i c.1) ∧
      ∀ z : ℝ, (∀ i, scatAlpha (physCopyState H σ τ (insert c A) (Function.update y c z) E) i =
          closeNu (copyP τ A c.1) c.1 i * scatAlpha (physCopyState H σ τ A y E) i *
            closeHfac (physCopyState H σ τ A y E) (copyP τ A c.1) c.1 i
              (closeU (closeB0 (physCopyState H σ τ A y E) (copyP τ A c.1) c.1)
                (closePhase (copyBeta τ ncp) z))) ∧
        ∀ i k, scatW (physCopyState H σ τ (insert c A) (Function.update y c z) E) i k =
          closeNu (copyP τ A c.1) c.1 i * closeNu (copyP τ A c.1) c.1 k *
            ‖(physCopyState H σ τ A y E - 1) i k +
              closeU (closeB0 (physCopyState H σ τ A y E) (copyP τ A c.1) c.1)
                (closePhase (copyBeta τ ncp) z) *
                closeC (physCopyState H σ τ A y E) (copyP τ A c.1) c.1 i k‖ ^ 2 := by
  set S := physCopyState H σ τ A y E with hSdef
  set p := copyP τ A c.1 with hpdef
  obtain ⟨hS, hsym⟩ := rsc_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hp0 : 0 < p := rsc_p_pos hτ0 hτ1 hncp A c.1
  have hpc : p ≤ 1 / 32 := hp c.1
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hσrow : (1 - p) * scatAlpha S c.1 ≤ closeRowSigma S p c.1 := by
    unfold closeRowSigma
    have := rsc_W_le_alpha S c.1 c.1
    nlinarith
  have hσpos : 0 < closeRowSigma S p c.1 :=
    lt_of_lt_of_le (mul_pos (by linarith) hαc) hσrow
  obtain ⟨-, -, hap, hv, -, -⟩ := close_rank_one hS hsym hp0 hpc c.1 hσpos.ne'
    (norm_closePhase hβ 0)
  have hb : ‖closeB0 S p c.1‖ < 1 := by
    have h1 : 0 < closeAperture (closeB0 S p c.1) := by rw [hap]; positivity
    unfold closeAperture at h1
    nlinarith [norm_nonneg (closeB0 S p c.1)]
  refine ⟨hb, hap, hσrow, hv, fun z => ?_⟩
  have hd : 1 - closePhase (copyBeta τ ncp) z * closeB0 S p c.1 ≠ 0 := by
    rw [mul_comm]; exact rsc_one_sub_ne hβ hb z
  have hnew := rsc_close_marked hτ0 hτ1 hncp hc hσc y E z (hinv A y) hd
  obtain ⟨hent, hdiag, -⟩ := close_rank_one hS hsym hp0 hpc c.1 hσpos.ne'
    (norm_closePhase hβ z)
  have hS' := (rsc_state_unitary hH hσ hτ0 hτ1.le
    (hinv (insert c A) (Function.update y c z))).1
  have hnu : ∀ i, 0 ≤ closeNu p c.1 i := fun i => by
    unfold closeNu; split_ifs <;> linarith
  refine ⟨fun i => ?_, fun i k => ?_⟩
  · rw [scatAlpha_eq hS' i, hnew]; exact hdiag i
  · unfold scatW
    rw [hnew, hent i k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (mul_nonneg (hnu i) (hnu k))]

/-- The mean increment of `α_i` when the open copy `c` closes:
`𝖤(α'_i − α_i) ≤ 2C_μ p_j W_ij`, `j = c.1`. -/
private theorem rsc_copy_alpha {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} (hp : ∀ i, copyP τ A i ≤ 1 / 32) {E : ℝ}
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hmom : ∀ b : ℂ, ‖b‖ < 1 → ‖closeMean ν (copyBeta τ ncp) b‖ ≤ Cμ)
    (y : Site N × Fin ncp → ℝ) {c : Site N × Fin ncp} (hc : c ∉ A) (i : Site N) :
    ∫ z, (scatAlpha (physCopyState H σ τ (insert c A) (Function.update y c z) E) i -
        scatAlpha (physCopyState H σ τ A y E) i) ∂ν ≤
      2 * Cμ * copyP τ A c.1 * scatW (physCopyState H σ τ A y E) i c.1 := by
  have hp0 : 0 < copyP τ A c.1 := rsc_p_pos hτ0 hτ1 hncp A c.1
  have hrhs : 0 ≤ 2 * Cμ * copyP τ A c.1 * scatW (physCopyState H σ τ A y E) i c.1 :=
    mul_nonneg (mul_nonneg (by linarith) hp0.le) (rsc_W_nonneg _ _ _)
  by_cases htriv : σ c.1 = 0 ∨ scatAlpha (physCopyState H σ τ A y E) c.1 = 0
  · obtain ⟨-, hz⟩ := rsc_trivial_case hH hσ hτ0 hτ1 hncp hinv y hc htriv
    have h0 : ∀ z, scatAlpha (physCopyState H σ τ (insert c A) (Function.update y c z) E) i -
        scatAlpha (physCopyState H σ τ A y E) i = 0 := fun z => by rw [hz z, sub_self]
    simp_rw [h0, integral_zero]
    exact hrhs
  push Not at htriv
  have hσc : 0 < σ c.1 := lt_of_le_of_ne (hσ _) (Ne.symm htriv.1)
  have hαc : 0 < scatAlpha (physCopyState H σ τ A y E) c.1 :=
    lt_of_le_of_ne (rsc_alpha_nonneg _ _) (Ne.symm htriv.2)
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  obtain ⟨hb, -, -, hv, hz⟩ := rsc_main_case hH hσ hτ0 hτ1 hncp hp hinv y hc hσc hαc
  set S := physCopyState H σ τ A y E with hSdef
  set p := copyP τ A c.1 with hpdef
  set b := closeB0 S p c.1 with hbdef
  obtain ⟨hUc, hUb, hUm, -⟩ := rsc_U_facts ν hβ hb
  set U : ℝ → ℂ := fun z => closeU b (closePhase (copyBeta τ ncp) z) with hU
  set nu := closeNu p c.1 i with hnudef
  set v := closeV S p c.1 i with hvdef
  set a := scatAlpha S i with hadef
  have hrw : ∀ z, scatAlpha (physCopyState H σ τ (insert c A) (Function.update y c z) E) i -
      a = (nu * a - a) + (-2 * nu * a) * (U z * v).re + 0 * ‖U z‖ ^ 2 := by
    intro z
    rw [(hz z).1 i]
    unfold closeHfac
    ring
  simp_rw [hrw]
  rw [(rsc_int_lin ν hUc hUb _ _ _ v).2, hUm]
  have hp1 : p ≤ 1 := (hp c.1).trans (by norm_num)
  have hnu0 : 0 ≤ nu := (rsc_nu_mem hp0.le hp1 c.1 i).1
  have hnu1 : nu ≤ 1 := (rsc_nu_mem hp0.le hp1 c.1 i).2
  have ha0 : 0 ≤ a := rsc_alpha_nonneg _ _
  have hϖ0 : 0 ≤ closeAperture b := by
    unfold closeAperture; nlinarith [norm_nonneg b]
  have hX : -(((closeAperture b : ℂ) * closeMean ν (copyBeta τ ncp) b) * v).re ≤
      Cμ * (closeAperture b * ‖v‖) := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ0]
    have := hmom b hb
    have hv0 := norm_nonneg v
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hϖ0 hv0)]
  have hY : a * (closeAperture b * ‖v‖) ≤ p * scatW S i c.1 := by
    rw [hv i]
    have := rsc_alpha_P_le S i c.1
    nlinarith
  have hY0 : 0 ≤ closeAperture b * ‖v‖ := mul_nonneg hϖ0 (norm_nonneg _)
  have h1 : (nu * a - a) ≤ 0 := by nlinarith
  have h2 : (-2 * nu * a) * (((closeAperture b : ℂ) * closeMean ν (copyBeta τ ncp) b) * v).re ≤
      2 * nu * a * (Cμ * (closeAperture b * ‖v‖)) := by
    have := mul_le_mul_of_nonneg_left hX
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hnu0) ha0)
    linarith
  have h3 : 2 * nu * a * (Cμ * (closeAperture b * ‖v‖)) ≤ 2 * Cμ * (p * scatW S i c.1) := by
    have e1 : 2 * nu * a * (Cμ * (closeAperture b * ‖v‖)) =
        2 * Cμ * nu * (a * (closeAperture b * ‖v‖)) := by ring
    rw [e1]
    have hAY := mul_nonneg ha0 hY0
    have : nu * (a * (closeAperture b * ‖v‖)) ≤ p * scatW S i c.1 := by nlinarith
    nlinarith
  linarith

/-- The mean increment of `d_i` when the open copy `c` closes, before the sum over copies:
the linear part `2 Re(B̄_ik p μ_j B_ij B_jk)` and the quadratic part
`(64/31) p W_ij W_jk/α_j`, weighted by `r_ik²`. -/
private theorem rsc_copy_energy {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} (hp : ∀ i, copyP τ A i ≤ 1 / 32) {E : ℝ}
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmom : ∀ b : ℂ, ‖b‖ < 1 →
      ∫ y, ‖closeGamma b (closePhase (copyBeta τ ncp) y)‖ ^ 2 ∂ν ≤ 2 / closeAperture b)
    (X : Site N → F) (y : Site N × Fin ncp → ℝ) {c : Site N × Fin ncp} (hc : c ∉ A)
    (i : Site N) :
    ∫ z, (rowEn (scatW (physCopyState H σ τ (insert c A) (Function.update y c z) E)) X i -
        rowEn (scatW (physCopyState H σ τ A y E)) X i) ∂ν ≤
      ∑ k, ‖X i - X k‖ ^ 2 * (2 * (conj ((physCopyState H σ τ A y E - 1) i k) *
          ((copyP τ A c.1 : ℂ) * closeMean ν (copyBeta τ ncp)
            (closeB0 (physCopyState H σ τ A y E) (copyP τ A c.1) c.1) *
            (physCopyState H σ τ A y E - 1) i c.1 * (physCopyState H σ τ A y E - 1) c.1 k)).re +
        64 / 31 * (copyP τ A c.1 * (scatW (physCopyState H σ τ A y E) i c.1 *
          scatW (physCopyState H σ τ A y E) c.1 k /
            scatAlpha (physCopyState H σ τ A y E) c.1))) := by
  have hp0 : 0 < copyP τ A c.1 := rsc_p_pos hτ0 hτ1 hncp A c.1
  by_cases htriv : σ c.1 = 0 ∨ scatAlpha (physCopyState H σ τ A y E) c.1 = 0
  · obtain ⟨hcol, hz⟩ := rsc_trivial_case hH hσ hτ0 hτ1 hncp hinv y hc htriv
    have h0 : ∀ z, rowEn (scatW (physCopyState H σ τ (insert c A) (Function.update y c z) E))
        X i - rowEn (scatW (physCopyState H σ τ A y E)) X i = 0 := fun z => by
      rw [hz z, sub_self]
    simp_rw [h0, integral_zero]
    refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_).symm
    simp [hcol i, scatW]
  push Not at htriv
  have hσc : 0 < σ c.1 := lt_of_le_of_ne (hσ _) (Ne.symm htriv.1)
  have hαc : 0 < scatAlpha (physCopyState H σ τ A y E) c.1 :=
    lt_of_le_of_ne (rsc_alpha_nonneg _ _) (Ne.symm htriv.2)
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  obtain ⟨hb, hap, hσrow, -, hz⟩ := rsc_main_case hH hσ hτ0 hτ1 hncp hp hinv y hc hσc hαc
  set S := physCopyState H σ τ A y E with hSdef
  set p := copyP τ A c.1 with hpdef
  set j := c.1 with hjdef
  set b := closeB0 S p j with hbdef
  obtain ⟨hUc, hUb, hUm, hUm2⟩ := rsc_U_facts ν hβ hb
  set U : ℝ → ℂ := fun z => closeU b (closePhase (copyBeta τ ncp) z) with hU
  set ϖ := closeAperture b with hϖdef
  set σr := closeRowSigma S p j with hσrdef
  have hσpos : 0 < σr := lt_of_lt_of_le (mul_pos (by linarith [hp j]) hαc) hσrow
  have hϖpos : 0 < ϖ := by rw [hap]; positivity
  have hEU2 : ∫ z, ‖U z‖ ^ 2 ∂ν ≤ 2 * ϖ := by
    rw [hUm2]
    calc ϖ ^ 2 * ∫ z, ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 ∂ν
        ≤ ϖ ^ 2 * (2 / ϖ) := mul_le_mul_of_nonneg_left (hmom b hb) (sq_nonneg _)
      _ = 2 * ϖ := by field_simp
  set nu := fun k => closeNu p j k with hnudef
  have hp1 : p ≤ 1 := (hp j).trans (by norm_num)
  have hnu0 : ∀ k, 0 ≤ nu k := fun k => (rsc_nu_mem hp0.le hp1 j k).1
  have hnu1 : ∀ k, nu k ≤ 1 := fun k => (rsc_nu_mem hp0.le hp1 j k).2
  set cc := fun k => closeC S p j i k with hccdef
  -- the integrand as a sum of linear functionals of `U`
  have hrw : ∀ z, rowEn (scatW (physCopyState H σ τ (insert c A) (Function.update y c z) E)) X i
      - rowEn (scatW S) X i = ∑ k, ((-(scatW S i k * ‖X i - X k‖ ^ 2) +
        nu i * nu k * ‖X i - X k‖ ^ 2 * scatW S i k) +
        (nu i * nu k * ‖X i - X k‖ ^ 2 * 2) * (U z * (conj ((S - 1) i k) * cc k)).re +
        (nu i * nu k * ‖X i - X k‖ ^ 2 * ‖cc k‖ ^ 2) * ‖U z‖ ^ 2) := by
    intro z
    unfold rowEn
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hz z).2 i k, rsc_norm_add_sq_eq, norm_mul]
    have : (conj ((S - 1) i k) * (U z * closeC S p j i k)).re =
        (U z * (conj ((S - 1) i k) * cc k)).re := by
      simp only [hccdef]; ring_nf
    rw [this]
    unfold scatW
    ring
  simp_rw [hrw]
  rw [integral_finsetSum _ fun k _ => (rsc_int_lin ν hUc hUb _ _ _ _).1]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [(rsc_int_lin ν hUc hUb _ _ _ _).2, hUm]
  -- the mean of `‖B_ik + U c_ik‖²` is nonnegative
  have hQ : 0 ≤ scatW S i k + 2 * (((ϖ : ℂ) * closeMean ν (copyBeta τ ncp) b) *
      (conj ((S - 1) i k) * cc k)).re + ‖cc k‖ ^ 2 * ∫ z, ‖U z‖ ^ 2 ∂ν := by
    have h := (rsc_int_lin ν hUc hUb (scatW S i k) 2 (‖cc k‖ ^ 2)
      (conj ((S - 1) i k) * cc k)).2
    rw [hUm] at h
    rw [← h]
    refine integral_nonneg fun z => ?_
    have : scatW S i k + 2 * (U z * (conj ((S - 1) i k) * cc k)).re + ‖cc k‖ ^ 2 * ‖U z‖ ^ 2 =
        ‖(S - 1) i k + U z * cc k‖ ^ 2 := by
      rw [rsc_norm_add_sq_eq, norm_mul]
      unfold scatW
      have : (conj ((S - 1) i k) * (U z * cc k)).re = (U z * (conj ((S - 1) i k) * cc k)).re := by
        ring_nf
      rw [this]; ring
    rw [this]; positivity
  have hr0 : 0 ≤ ‖X i - X k‖ ^ 2 := sq_nonneg _
  have hnn0 : 0 ≤ nu i * nu k := mul_nonneg (hnu0 i) (hnu0 k)
  have hnn1 : nu i * nu k ≤ 1 := by
    have := mul_le_mul (hnu1 i) (hnu1 k) (hnu0 k) zero_le_one
    linarith
  -- the linear term
  have hlin : ((ϖ : ℂ) * closeMean ν (copyBeta τ ncp) b) * (conj ((S - 1) i k) * cc k) =
      conj ((S - 1) i k) * ((p : ℂ) * closeMean ν (copyBeta τ ncp) b * (S - 1) i j *
        (S - 1) j k) := by
    simp only [hccdef, closeC, hap, ← hσrdef]
    have : (σr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσpos.ne'
    push_cast
    field_simp
  -- the quadratic term
  have hquad : ‖cc k‖ ^ 2 * (2 * ϖ) ≤
      64 / 31 * (p * (scatW S i j * scatW S j k / scatAlpha S j)) := by
    have hc2 : ‖cc k‖ ^ 2 = scatW S i j * scatW S j k / σr ^ 2 := by
      simp only [hccdef, closeC, scatW]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσpos.le, div_pow, mul_pow]
    rw [hc2, hap]
    have hW1 := rsc_W_nonneg S i j
    have hW2 := rsc_W_nonneg S j k
    have hWW := mul_nonneg hW1 hW2
    have hpj : p ≤ 1 / 32 := hp j
    have hσα : 31 / 32 * scatAlpha S j ≤ σr := by nlinarith
    have e : scatW S i j * scatW S j k / σr ^ 2 * (2 * (p * σr)) =
        2 * p * (scatW S i j * scatW S j k) / σr := by
      field_simp
    rw [e]
    calc 2 * p * (scatW S i j * scatW S j k) / σr
        ≤ 2 * p * (scatW S i j * scatW S j k) / (31 / 32 * scatAlpha S j) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hσα
      _ = 64 / 31 * (p * (scatW S i j * scatW S j k / scatAlpha S j)) := by
          field_simp; ring
  set Q := scatW S i k + 2 * (((ϖ : ℂ) * closeMean ν (copyBeta τ ncp) b) *
      (conj ((S - 1) i k) * cc k)).re + ‖cc k‖ ^ 2 * ∫ z, ‖U z‖ ^ 2 ∂ν with hQdef
  have hstep : nu i * nu k * Q ≤ Q := by nlinarith
  have hfin : -(scatW S i k * ‖X i - X k‖ ^ 2) + nu i * nu k * ‖X i - X k‖ ^ 2 * scatW S i k +
      nu i * nu k * ‖X i - X k‖ ^ 2 * 2 *
        (((ϖ : ℂ) * closeMean ν (copyBeta τ ncp) b) * (conj ((S - 1) i k) * cc k)).re +
      nu i * nu k * ‖X i - X k‖ ^ 2 * ‖cc k‖ ^ 2 * ∫ z, ‖U z‖ ^ 2 ∂ν =
      ‖X i - X k‖ ^ 2 * (nu i * nu k * Q - scatW S i k) := by
    rw [hQdef]; ring
  rw [hfin]
  refine mul_le_mul_of_nonneg_left ?_ hr0
  rw [← hlin]
  have : Q - scatW S i k ≤ 2 * (((ϖ : ℂ) * closeMean ν (copyBeta τ ncp) b) *
      (conj ((S - 1) i k) * cc k)).re + 64 / 31 * (p * (scatW S i j * scatW S j k /
        scatAlpha S j)) := by
    rw [hQdef]
    have := mul_le_mul_of_nonneg_left hEU2 (sq_nonneg ‖cc k‖)
    linarith
  linarith

/-- `Σ_{c ∉ A} g(c.1) = Σ_j n_j g(j)`. -/
private theorem rsc_sum_open (A : Finset (Site N × Fin ncp)) (g : Site N → ℝ) :
    ∑ c ∈ Finset.univ \ A, g c.1 = ∑ j, (openCount A j : ℝ) * g j := by
  have h : Finset.univ \ A = Finset.univ.filter fun c => c ∉ A := by ext; simp
  rw [h, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The generator bounds at a physical state for any shift law with `|μ| ≤ C_μ` and density at most
twice Haar in the sense `𝖤|γ|² ≤ 2/ϖ`: `𝓛α_i ≤ (8C_μ + 17)α_i` and
`Σ_i (𝓛d_i)₊ ≤ (8C_μ + 17) d`. -/
private theorem rsc_gen_bounds {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} (hp : ∀ i, copyP τ A i ≤ 1 / 32) {E : ℝ}
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hmom : ∀ b : ℂ, ‖b‖ < 1 → ‖closeMean ν (copyBeta τ ncp) b‖ ≤ Cμ ∧
      ∫ y, ‖closeGamma b (closePhase (copyBeta τ ncp) y)‖ ^ 2 ∂ν ≤ 2 / closeAperture b)
    (y : Site N × Fin ncp → ℝ) (X : Site N → F) :
    (∀ i, physGen ν (fun A y => scatAlpha (physCopyState H σ τ A y E) i) A y ≤
      (8 * Cμ + 17) * scatAlpha (physCopyState H σ τ A y E) i) ∧
    ∑ i, max (physGen ν (fun A y => rowEn (scatW (physCopyState H σ τ A y E)) X i) A y) 0 ≤
      (8 * Cμ + 17) * ∑ i, rowEn (scatW (physCopyState H σ τ A y E)) X i := by
  set S := physCopyState H σ τ A y E with hSdef
  obtain ⟨hS, hsym⟩ := rsc_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hnp : ∀ j, (openCount A j : ℝ) * copyP τ A j ≤ 1 := fun j =>
    rsc_count_p_le hτ0 hτ1.le A j
  have hp0 : ∀ j, 0 < copyP τ A j := fun j => rsc_p_pos hτ0 hτ1 hncp A j
  refine ⟨fun i => ?_, ?_⟩
  · unfold physGen
    refine (Finset.sum_le_sum fun c hc => rsc_copy_alpha hH hσ hτ0 hτ1 hncp hp hinv ν hCμ
      (fun b hb => (hmom b hb).1) y (Finset.mem_sdiff.1 hc).2 i).trans ?_
    rw [rsc_sum_open A (fun j => 2 * Cμ * copyP τ A j * scatW S i j)]
    calc ∑ j, (openCount A j : ℝ) * (2 * Cμ * copyP τ A j * scatW S i j)
        ≤ ∑ j, 2 * Cμ * scatW S i j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h0 : 0 ≤ 2 * Cμ * scatW S i j :=
            mul_nonneg (by linarith) (rsc_W_nonneg _ _ _)
          have := mul_le_mul_of_nonneg_left (hnp j) h0
          nlinarith
      _ = 2 * Cμ * scatAlpha S i := by rw [← Finset.mul_sum]; rfl
      _ ≤ (8 * Cμ + 17) * scatAlpha S i := by
          have := rsc_alpha_nonneg S i
          nlinarith
  · -- the linear and quadratic parts
    set μ := fun j => closeMean ν (copyBeta τ ncp) (closeB0 S (copyP τ A j) j) with hμ
    set D : Site N → ℂ := fun j => ((openCount A j : ℝ) * copyP τ A j : ℝ) * μ j with hD
    set B := S - 1 with hB
    set L := fun i => ∑ k, ‖X i - X k‖ ^ 2 *
      (conj (B i k) * (B * Matrix.diagonal D * B) i k).re with hL
    set Q := fun i => ∑ j, ∑ k, ‖X i - X k‖ ^ 2 * (scatW S i j * scatW S j k / scatAlpha S j)
      with hQ
    have hgen : ∀ i, physGen ν (fun A y => rowEn (scatW (physCopyState H σ τ A y E)) X i) A y ≤
        2 * L i + 64 / 31 * Q i := by
      intro i
      unfold physGen
      refine (Finset.sum_le_sum fun c hc => rsc_copy_energy hH hσ hτ0 hτ1 hncp hp hinv ν
        (fun b hb => (hmom b hb).2) X y (Finset.mem_sdiff.1 hc).2 i).trans ?_
      rw [rsc_sum_open A (fun j => ∑ k, ‖X i - X k‖ ^ 2 * (2 * (conj ((S - 1) i k) *
          ((copyP τ A j : ℂ) * μ j * (S - 1) i j * (S - 1) j k)).re +
        64 / 31 * (copyP τ A j * (scatW S i j * scatW S j k / scatAlpha S j))))]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      have hLeq : ∑ j, ∑ k, (openCount A j : ℝ) * (‖X i - X k‖ ^ 2 * (2 * (conj ((S - 1) i k) *
          ((copyP τ A j : ℂ) * μ j * (S - 1) i j * (S - 1) j k)).re)) = 2 * L i := by
        rw [hL, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h3 : (B * Matrix.diagonal D * B) i k = ∑ j, B i j * D j * B j k := by
          rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
        rw [h3, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (conj (B i k) * (B i j * D j * B j k)).re = (openCount A j : ℝ) *
            (conj ((S - 1) i k) * ((copyP τ A j : ℂ) * μ j * (S - 1) i j * (S - 1) j k)).re := by
          rw [← Complex.re_ofReal_mul]
          congr 1
          simp only [hD, hB]
          push_cast
          ring
        rw [this]; ring
      have hQle : ∑ j, ∑ k, (openCount A j : ℝ) * (‖X i - X k‖ ^ 2 * (64 / 31 *
          (copyP τ A j * (scatW S i j * scatW S j k / scatAlpha S j)))) ≤ 64 / 31 * Q i := by
        rw [hQ, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hq : 0 ≤ ‖X i - X k‖ ^ 2 * (scatW S i j * scatW S j k / scatAlpha S j) :=
          mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (rsc_W_nonneg _ _ _)
            (rsc_W_nonneg _ _ _)) (rsc_alpha_nonneg _ _))
        have e : (openCount A j : ℝ) * (‖X i - X k‖ ^ 2 * (64 / 31 *
            (copyP τ A j * (scatW S i j * scatW S j k / scatAlpha S j)))) =
            64 / 31 * ((openCount A j : ℝ) * copyP τ A j) *
              (‖X i - X k‖ ^ 2 * (scatW S i j * scatW S j k / scatAlpha S j)) := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_right (hnp j) hq
        nlinarith
      linarith
    have hDle : ∀ j, ‖D j‖ ≤ Cμ := fun j => by
      have hb : ‖closeB0 S (copyP τ A j) j‖ < 1 ∨ ¬ ‖closeB0 S (copyP τ A j) j‖ < 1 :=
        em _
      have hμj : ‖μ j‖ ≤ Cμ := by
        rcases hb with hb | hb
        · exact (hmom _ hb).1
        · by_cases h1 : ‖closeB0 S (copyP τ A j) j‖ = 1
          · simp only [hμ, closeMean, h1, ↓reduceIte, norm_zero]; exact hCμ
          · -- `|b₀| ≤ 1` always: `ϖ = pσ_row ≥ 0`
            exfalso
            have hσr : 0 ≤ closeRowSigma S (copyP τ A j) j := by
              unfold closeRowSigma
              have := rsc_W_le_alpha S j j
              have := rsc_W_nonneg S j j
              have := hp j
              have := hp0 j
              nlinarith
            have hap : closeAperture (closeB0 S (copyP τ A j) j) =
                copyP τ A j * closeRowSigma S (copyP τ A j) j := by
              have hα := scatAlpha_eq hS j
              unfold closeAperture closeB0 closeRowSigma scatW
              rw [hα, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
                Complex.normSq_apply]
              simp
              ring
            have : 0 ≤ closeAperture (closeB0 S (copyP τ A j) j) := by
              rw [hap]; exact mul_nonneg (hp0 j).le hσr
            unfold closeAperture at this
            have h0 := norm_nonneg (closeB0 S (copyP τ A j) j)
            have : ‖closeB0 S (copyP τ A j) j‖ ≤ 1 := by nlinarith
            exact hb (lt_of_le_of_ne this h1)
      rw [hD, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hp0 j).le)]
      have := hnp j
      have := norm_nonneg (μ j)
      nlinarith [mul_le_mul_of_nonneg_left hμj (mul_nonneg (Nat.cast_nonneg (α := ℝ)
        (openCount A j)) (hp0 j).le)]
    have hLsum : ∑ i, |L i| ≤ 4 * (Cμ + 1) * ∑ i, rowEn (scatW S) X i := by
      have := rsc_hs_vec hS hCμ hDle X
      refine this.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      unfold scatW; ring
    have hQsum := rsc_quad_sum hsym X
    have hQ0 : ∀ i, 0 ≤ Q i := fun i => Finset.sum_nonneg fun j _ => Finset.sum_nonneg
      fun k _ => mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (rsc_W_nonneg _ _ _)
        (rsc_W_nonneg _ _ _)) (rsc_alpha_nonneg _ _))
    have hd0 : 0 ≤ ∑ i, rowEn (scatW S) X i := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun k _ => mul_nonneg (rsc_W_nonneg _ _ _) (sq_nonneg _)
    calc ∑ i, max (physGen ν (fun A y => rowEn (scatW (physCopyState H σ τ A y E)) X i) A y) 0
        ≤ ∑ i, (2 * |L i| + 64 / 31 * Q i) := by
          refine Finset.sum_le_sum fun i _ => max_le ((hgen i).trans ?_) ?_
          · have := le_abs_self (L i); linarith
          · have := abs_nonneg (L i); have := hQ0 i; positivity
      _ = 2 * (∑ i, |L i|) + 64 / 31 * ∑ i, Q i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (4 * (Cμ + 1) * ∑ i, rowEn (scatW S) X i) +
            64 / 31 * (4 * ∑ i, rowEn (scatW S) X i) := by gcongr
      _ ≤ (8 * Cμ + 17) * ∑ i, rowEn (scatW S) X i := by nlinarith

end Physical

/-! ### Steps of the clock grid -/

section ClockLayer

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem rsc_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable with respect to the past of node `j`. -/
private theorem rsc_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (rsc_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}` with `i ≤ j` belongs to the past of node `j`. -/
private theorem rsc_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    rsc_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
private theorem rsc_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ Finset.range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung ω j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY
      rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY ω j a = 0 := ite_eq_right h
      rw [hzero, zero_add]
      unfold clockY
      by_cases hc : clockCoin ω j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

/-- The shifts `y_j` are measurable with respect to the past of node `j`. -/
private theorem rsc_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => rsc_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (rsc_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (rsc_coin_meas hij a (measurableSet_singleton true)).inter
    (rsc_mem_rung_meas hij.le a).compl

/-- A state function at node `k ≤ j` is measurable with respect to the past of node `j`. -/
private theorem rsc_obs_meas {F : Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hFm : ∀ A, Measurable (F A)) {k j : ℕ} (hkj : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] (scores_obs F k) := by
  have hsum : scores_obs (n := n) F k =
      fun ω => ∑ A : Finset (Fin m), if clockRung ω k = A then F A (clockY ω k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω k) fun A => F A (clockY ω k),
      ite_eq_left (Finset.mem_univ _)]
    rfl
  rw [hsum]
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hFm A).comp
    ((rsc_y_meas k).mono (gridPast_mono hkj) le_rfl)) measurable_const
  have hinter : {ω : ClockSpace (Fin 1) n m | clockRung ω k = A} =
      ⋂ a, {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using rsc_mem_rung_meas hkj a
  · simpa only [ha, iff_false, Set.compl_ofPred] using (rsc_mem_rung_meas hkj a).compl

/-- A state function at a node is measurable. -/
private theorem rsc_obs_meas' {F : Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hFm : ∀ A, Measurable (F A)) (k : ℕ) : Measurable (scores_obs (n := n) F k) :=
  (rsc_obs_meas hFm le_rfl).mono (gridPast_le k) le_rfl

/-- The node times are nondecreasing. -/
private theorem rsc_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps are nonnegative. -/
private theorem rsc_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (rsc_time_mono g (Nat.le_succ k))

/-- The node times are nonnegative. -/
private theorem rsc_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact g.time_zero
  rw [← h0]; exact rsc_time_mono g (Nat.zero_le k)

/-- The steps telescope: `Σ_{k ∈ [a, b)} h_k = s_b − s_a`. -/
private theorem rsc_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, clockStep g k = clockTime g b - clockTime g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, clockStep]; ring

variable (g : GridNodes n) (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- A bounded measurable function is integrable for the clock law. -/
private theorem rsc_int {f : ClockSpace (Fin 1) n m → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f (clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded
    (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hC ω))⟩

/-- One step at node `k`: `𝖤[F_{k+1} − F_k | 𝓕_k] ≤ h_k 𝓛F(A_k, y_k) + 3m²‖F‖ h_k²`. -/
private theorem rsc_step_ce {F : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Fb : ℝ}
    (hFm : ∀ A, Measurable (F A)) (hFb : ∀ A y, |F A y| ≤ Fb) (k : ℕ) :
    ∀ᵐ ω ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν),
      (clockMeasure (ι := Fin 1) g fun _ : Fin m => ν)[fun ω => scores_obs F (k + 1) ω -
          scores_obs F k ω | clockPast (Fin 1) n m k] ω ≤
        clockStep g k * clockGen (fun _ => ν) (fun A y _ => F A y) (clockRung ω k)
          (clockY ω k) 0 + 3 * m ^ 2 * Fb * clockStep g k ^ 2 := by
  have h := clock_step_mean (ι := Fin 1) g (fun _ : Fin m => ν) (F := fun A y _ => F A y)
    (Fb := Fb) (fun A _ => hFm A) (fun A y _ => hFb A y) k
  have e : clockJump g (fun A y _ => F A y) k =
      fun ω : ClockSpace (Fin 1) n m => scores_obs F (k + 1) ω - scores_obs F k ω := rfl
  rw [e] at h
  filter_upwards [h] with ω hω
  have := (abs_le.1 hω).2
  have e2 : clockGen (fun _ => ν) (fun A y _ => F A y) (clockRung ω k) (clockY ω k)
      (clockTime g (k + 1)) = clockGen (fun _ => ν) (fun A y _ => F A y) (clockRung ω k)
      (clockY ω k) 0 := by simp only [clockGen]
  rw [e2] at this
  linarith

/-- `∫_G (F_{k+1} − F_k) = ∫_G 𝖤[F_{k+1} − F_k | 𝓕_k]` for `G ∈ 𝓕_k`. -/
private theorem rsc_set_ce {F : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Fb : ℝ}
    (hFm : ∀ A, Measurable (F A)) (hFb : ∀ A y, |F A y| ≤ Fb) (k : ℕ)
    {G : Set (ClockSpace (Fin 1) n m)} (hG : MeasurableSet[clockPast (Fin 1) n m k] G) :
    ∫ ω in G, (clockMeasure (ι := Fin 1) g fun _ : Fin m => ν)[fun ω =>
        scores_obs F (k + 1) ω - scores_obs F k ω | clockPast (Fin 1) n m k] ω
        ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) =
      ∫ ω in G, (scores_obs F (k + 1) ω - scores_obs F k ω)
        ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) := by
  refine setIntegral_condExp (gridPast_le k) ?_ hG
  refine rsc_int g ν ((rsc_obs_meas' hFm _).sub (rsc_obs_meas' hFm _))
    (C := 2 * Fb) fun ω => ?_
  have h1 := hFb (clockRung ω (k + 1)) (clockY ω (k + 1))
  have h2 := hFb (clockRung ω k) (clockY ω k)
  unfold scores_obs
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- One step of a state function with `𝓛F ≤ cF` on a past event `G ∈ 𝓕_k`:
`∫_G F_{k+1} ≤ (1 + c h_k) ∫_G F_k + 3m²‖F‖ h_k²`. -/
private theorem rsc_step_up {F : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Fb c : ℝ}
    (hFm : ∀ A, Measurable (F A)) (hFb : ∀ A y, |F A y| ≤ Fb)
    (hgen : ∀ A y, clockGen (fun _ => ν) (fun A y _ => F A y) A y 0 ≤ c * F A y) (k : ℕ)
    {G : Set (ClockSpace (Fin 1) n m)} (hG : MeasurableSet[clockPast (Fin 1) n m k] G) :
    ∫ ω in G, scores_obs F (k + 1) ω ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) ≤
      (1 + c * clockStep g k) *
          ∫ ω in G, scores_obs F k ω ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) +
        3 * m ^ 2 * Fb * clockStep g k ^ 2 := by
  set P := clockMeasure (ι := Fin 1) g fun _ : Fin m => ν with hP
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ 0)
  have hi : ∀ k, Integrable (scores_obs F k) P := fun k =>
    rsc_int g ν (rsc_obs_meas' hFm k) fun ω => hFb _ _
  have hh := rsc_step_nonneg g k
  have h1 : ∫ ω in G, scores_obs F (k + 1) ω ∂P = ∫ ω in G, scores_obs F k ω ∂P +
      ∫ ω in G, (scores_obs F (k + 1) ω - scores_obs F k ω) ∂P := by
    rw [integral_sub (hi _).integrableOn (hi _).integrableOn]; ring
  rw [h1, ← rsc_set_ce g ν hFm hFb k hG]
  have hce := rsc_step_ce g ν hFm hFb k
  set err := 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 with herr
  have h2 : ∫ ω in G, P[fun ω => scores_obs F (k + 1) ω - scores_obs F k ω |
      clockPast (Fin 1) n m k] ω ∂P ≤
      ∫ ω in G, (clockStep g k * c * scores_obs F k ω + err) ∂P := by
    refine setIntegral_mono_ae integrable_condExp.integrableOn
      (((hi k).const_mul _).add (integrable_const _)).integrableOn ?_
    filter_upwards [hce] with ω hω
    have h' : clockStep g k * clockGen (fun _ => ν) (fun A y _ => F A y) (clockRung ω k)
        (clockY ω k) 0 ≤ clockStep g k * (c * scores_obs F k ω) :=
      mul_le_mul_of_nonneg_left (hgen _ _) hh
    nlinarith
  have h3 : ∫ ω in G, (clockStep g k * c * scores_obs F k ω + err) ∂P =
      clockStep g k * c * ∫ ω in G, scores_obs F k ω ∂P + P.real G * err := by
    rw [integral_add ((hi k).const_mul _).integrableOn (integrable_const _).integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul]
  have h4 : P.real G ≤ 1 := measureReal_le_one
  have hE : 0 ≤ err := by positivity
  have h5 : P.real G * err ≤ err := by nlinarith [measureReal_nonneg (μ := P) (s := G)]
  nlinarith

/-- One step of a family of state functions with `Σ_i (𝓛F_i)₊ ≤ c Σ_i F_i`, each on its own
past event `G_i ∈ 𝓕_k`. -/
private theorem rsc_step_sum {ι : Type*} [Fintype ι]
    {F : ι → Finset (Fin m) → (Fin m → ℝ) → ℝ} {Fb c : ℝ}
    (hFm : ∀ i A, Measurable (F i A)) (hFb : ∀ i A y, |F i A y| ≤ Fb)
    (hgen : ∀ A y, ∑ i, max (clockGen (fun _ => ν) (fun A y _ => F i A y) A y 0) 0 ≤
      c * ∑ i, F i A y) (k : ℕ)
    {G : ι → Set (ClockSpace (Fin 1) n m)}
    (hG : ∀ i, MeasurableSet[clockPast (Fin 1) n m k] (G i)) :
    ∑ i, ∫ ω in G i, (scores_obs (F i) (k + 1) ω - scores_obs (F i) k ω)
        ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) ≤
      clockStep g k * c * ∫ ω, ∑ i, scores_obs (F i) k ω
          ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) +
        Fintype.card ι * (3 * m ^ 2 * Fb * clockStep g k ^ 2) := by
  set P := clockMeasure (ι := Fin 1) g fun _ : Fin m => ν with hP
  have hFb0 : ∀ i, 0 ≤ Fb := fun i => (abs_nonneg _).trans (hFb i ∅ 0)
  have hi : ∀ i k, Integrable (scores_obs (F i) k) P := fun i k =>
    rsc_int g ν (rsc_obs_meas' (hFm i) k) fun ω => hFb _ _ _
  have hh := rsc_step_nonneg g k
  set err := 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 with herr
  set ce := fun i => P[fun ω => scores_obs (F i) (k + 1) ω - scores_obs (F i) k ω |
      clockPast (Fin 1) n m k] with hce
  have e1 : ∀ i, ∫ ω in G i, (scores_obs (F i) (k + 1) ω - scores_obs (F i) k ω) ∂P =
      ∫ ω, (G i).indicator (ce i) ω ∂P := fun i => by
    rw [← rsc_set_ce g ν (hFm i) (hFb i) k (hG i),
      integral_indicator (gridPast_le k _ (hG i))]
  simp only [e1]
  rw [← integral_finsetSum _ fun i _ => (integrable_condExp.indicator
    (gridPast_le k _ (hG i)))]
  have hae := ae_all_iff.2 fun i => rsc_step_ce g ν (hFm i) (hFb i) k
  calc ∫ ω, ∑ i, (G i).indicator (ce i) ω ∂P
      ≤ ∫ ω, (clockStep g k * c * (∑ i, scores_obs (F i) k ω) + Fintype.card ι * err) ∂P := by
        refine integral_mono_ae (integrable_finsetSum _ fun i _ =>
          (integrable_condExp.indicator (gridPast_le k _ (hG i))))
          (((integrable_finsetSum _ fun i _ => hi i k).const_mul _).add
            (integrable_const _)) ?_
        filter_upwards [hae] with ω hω
        have hpt : ∀ i, (G i).indicator (ce i) ω ≤ clockStep g k *
            max (clockGen (fun _ => ν) (fun A y _ => F i A y) (clockRung ω k) (clockY ω k) 0) 0 +
              err := fun i => by
          have hE : 0 ≤ err := by have := hFb0 i; positivity
          by_cases hm : ω ∈ G i
          · rw [Set.indicator_of_mem hm]
            have := mul_le_mul_of_nonneg_left (le_max_left
              (clockGen (fun _ => ν) (fun A y _ => F i A y) (clockRung ω k) (clockY ω k) 0) 0) hh
            have := hω i
            simp only [hce]
            linarith
          · rw [Set.indicator_of_notMem hm]
            have := mul_nonneg hh (le_max_right
              (clockGen (fun _ => ν) (fun A y _ => F i A y) (clockRung ω k) (clockY ω k) 0) 0)
            linarith
        calc ∑ i, (G i).indicator (ce i) ω
            ≤ ∑ i, (clockStep g k * max (clockGen (fun _ => ν) (fun A y _ => F i A y)
                (clockRung ω k) (clockY ω k) 0) 0 + err) := Finset.sum_le_sum fun i _ => hpt i
          _ = clockStep g k * (∑ i, max (clockGen (fun _ => ν) (fun A y _ => F i A y)
                (clockRung ω k) (clockY ω k) 0) 0) + Fintype.card ι * err := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                Finset.card_univ]
          _ ≤ clockStep g k * (c * ∑ i, F i (clockRung ω k) (clockY ω k)) +
                Fintype.card ι * err := by
              gcongr; exact hgen _ _
          _ = _ := by unfold scores_obs; ring
    _ = _ := by
        rw [integral_add ((integrable_finsetSum _ fun i _ => hi i k).const_mul _)
          (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]

/-- Discrete Grönwall on the clock grid: `x_{k+1} ≤ (1 + c h_k) x_k + β_k` for `k ≥ k₀` gives
`x_J ≤ e^{c(s_J − s_{k₀})}(x_{k₀} + Σ_{k₀ ≤ k < J} β_k)`. -/
private theorem rsc_recur (x β : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ k, 0 ≤ x k)
    (hβ : ∀ k, 0 ≤ β k) {k₀ : ℕ}
    (hrec : ∀ k, k₀ ≤ k → x (k + 1) ≤ (1 + c * clockStep g k) * x k + β k) :
    ∀ J, k₀ ≤ J → x J ≤ Real.exp (c * (clockTime g J - clockTime g k₀)) *
      (x k₀ + ∑ k ∈ Finset.Ico k₀ J, β k) := by
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    have h1 := hrec J hJ
    have hs := rsc_step_nonneg g J
    have he : 1 + c * clockStep g J ≤ Real.exp (c * clockStep g J) := by
      linarith [Real.add_one_le_exp (c * clockStep g J)]
    have hT : clockTime g k₀ ≤ clockTime g J := rsc_time_mono g hJ
    have hE1 : 1 ≤ Real.exp (c * (clockTime g (J + 1) - clockTime g k₀)) :=
      Real.one_le_exp (mul_nonneg hc (by
        have := rsc_time_mono g (hJ.trans (Nat.le_succ J)); linarith))
    have hexp : Real.exp (c * (clockTime g (J + 1) - clockTime g k₀)) =
        Real.exp (c * clockStep g J) * Real.exp (c * (clockTime g J - clockTime g k₀)) := by
      rw [← Real.exp_add]; congr 1; unfold clockStep; ring
    rw [Finset.sum_Ico_succ_top hJ, hexp]
    have hS : 0 ≤ x k₀ + ∑ k ∈ Finset.Ico k₀ J, β k :=
      add_nonneg (hx _) (Finset.sum_nonneg fun k _ => hβ k)
    have h2 : (1 + c * clockStep g J) * x J ≤ Real.exp (c * clockStep g J) *
        (Real.exp (c * (clockTime g J - clockTime g k₀)) *
          (x k₀ + ∑ k ∈ Finset.Ico k₀ J, β k)) :=
      mul_le_mul he ih (hx J) (Real.exp_pos _).le
    rw [hexp] at hE1
    nlinarith [hβ J]

end ClockLayer

/-! ### Paths stopped at the first hit -/

/-- On a path, the value of `d` at the first hit in `[k₀, J]` is at most the value at the first
hit or at `J`, written as a sum of increments stopped at the first hit. -/
private theorem rsc_path (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (hit : ℕ → Prop)
    [DecidablePred hit] {k₀ : ℕ} (hpre : ∀ k < k₀, ¬ hit k) : ∀ J, k₀ ≤ J →
    (∑ k ∈ Finset.Icc k₀ J, if hit k ∧ ∀ k' < k, ¬ hit k' then d k else 0) ≤
      d k₀ + ∑ k ∈ Finset.Ico k₀ J, if ∀ k' ≤ k, ¬ hit k' then d (k + 1) - d k else 0 := by
  intro J hJ
  suffices h : ((∀ k' ≤ J, ¬ hit k') →
      (∑ k ∈ Finset.Icc k₀ J, if hit k ∧ ∀ k' < k, ¬ hit k' then d k else 0) = 0 ∧
      d k₀ + ∑ k ∈ Finset.Ico k₀ J, (if ∀ k' ≤ k, ¬ hit k' then d (k + 1) - d k else 0) = d J) ∧
      ((∃ k' ≤ J, hit k') →
      (∑ k ∈ Finset.Icc k₀ J, if hit k ∧ ∀ k' < k, ¬ hit k' then d k else 0) =
      d k₀ + ∑ k ∈ Finset.Ico k₀ J, (if ∀ k' ≤ k, ¬ hit k' then d (k + 1) - d k else 0)) by
    by_cases hh : ∃ k' ≤ J, hit k'
    · exact (h.2 hh).le
    · push Not at hh
      rw [(h.1 hh).1, (h.1 hh).2]; exact hd J
  induction J, hJ using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      add_zero]
    refine ⟨fun h => ?_, fun ⟨k', hk', hh⟩ => ?_⟩
    · simp only [and_true]
      split_ifs with hc
      · exact absurd hc.1 (h k₀ le_rfl)
      · rfl
    · have : k' = k₀ := by
        by_contra hne; exact hpre k' (lt_of_le_of_ne hk' hne) hh
      subst this
      split_ifs with hc
      · rfl
      · exact absurd ⟨hh, hpre⟩ hc
  | succ J hJ ih =>
    rw [Finset.sum_Icc_succ_top (hJ.trans (Nat.le_succ J)), Finset.sum_Ico_succ_top hJ]
    by_cases hA : ∃ k' ≤ J, hit k'
    · have hn1 : ¬ (hit (J + 1) ∧ ∀ k' < J + 1, ¬ hit k') := fun h => by
        obtain ⟨k', hk', hh⟩ := hA; exact h.2 k' (Nat.lt_succ_of_le hk') hh
      have hn2 : ¬ ∀ k' ≤ J, ¬ hit k' := fun h => by
        obtain ⟨k', hk', hh⟩ := hA; exact h k' hk' hh
      simp only [hn1, hn2, ↓reduceIte, add_zero]
      refine ⟨fun h => absurd (fun k' hk' => h k' (hk'.trans (Nat.le_succ J))) hn2,
        fun _ => ih.2 hA⟩
    · push Not at hA
      obtain ⟨hL, hR⟩ := ih.1 hA
      have hA' : ∀ k' ≤ J, ¬ hit k' := hA
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA'), hL, ← add_assoc, hR]
      by_cases hh : hit (J + 1)
      · have hc : hit (J + 1) ∧ ∀ k' < J + 1, ¬ hit k' :=
          ⟨hh, fun k' hk' => hA k' (Nat.lt_succ_iff.1 hk')⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        refine ⟨fun h => absurd hh (h (J + 1) le_rfl), fun _ => by ring⟩
      · have hc : ¬ (hit (J + 1) ∧ ∀ k' < J + 1, ¬ hit k') := fun h => hh h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        refine ⟨fun _ => ⟨by ring, by ring⟩, fun ⟨k', hk', hk⟩ => ?_⟩
        rcases Nat.lt_or_eq_of_le hk' with hlt | heq
        · exact absurd hk (hA k' (Nat.lt_succ_iff.1 hlt))
        · exact absurd (heq ▸ hk) hh

/-- `Σ_{k ∈ [k₀, J]} f k = f k₀ + Σ_{k ∈ [k₀, J)} f (k + 1)`. -/
private theorem rsc_sum_Icc_shift (f : ℕ → ℝ) {k₀ J : ℕ} (h : k₀ ≤ J) :
    ∑ k ∈ Finset.Icc k₀ J, f k = f k₀ + ∑ k ∈ Finset.Ico k₀ J, f (k + 1) := by
  induction J, h using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    rw [Finset.sum_Icc_succ_top (hJ.trans (Nat.le_succ J)), Finset.sum_Ico_succ_top hJ, ih]
    ring

section Window

variable {m n : ℕ} (g : GridNodes n) (ν : Measure ℝ) [IsProbabilityMeasure ν]

open scoped Classical in
/-- The stopping argument for the scores of §54.5 [inw:48.5] on one window `[k₀, k₁]`: with
`𝓛α_i ≤ cα_i` and `Σ_i (𝓛d_i)₊ ≤ c d`, the apertures at node `j ≥ k₁` of the rows that hit
`e_i ≥ ρ` in the window satisfy
`Σ_i 𝖤[1_{hit} α_i(s_j)] ≤ e^{c(s_j − s_{k₀})}((𝖤d(s_{k₀}) + c Σ h_k 𝖤d(s_k) + err)/ρ + err)`. -/
private theorem rsc_window {ι : Type*} [Fintype ι]
    {a d : ι → Finset (Fin m) → (Fin m → ℝ) → ℝ} {Fb c ρ : ℝ}
    (ham : ∀ i A, Measurable (a i A)) (hdm : ∀ i A, Measurable (d i A))
    (ha0 : ∀ i A y, 0 ≤ a i A y) (hd0 : ∀ i A y, 0 ≤ d i A y)
    (hab : ∀ i A y, |a i A y| ≤ Fb) (hdb : ∀ i A y, |d i A y| ≤ Fb) (hFb : 0 ≤ Fb)
    (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hga : ∀ i A y, clockGen (fun _ => ν) (fun A y _ => a i A y) A y 0 ≤ c * a i A y)
    (hgd : ∀ A y, ∑ i, max (clockGen (fun _ => ν) (fun A y _ => d i A y) A y 0) 0 ≤
      c * ∑ i, d i A y)
    {k₀ k₁ j : ℕ} (h01 : k₀ ≤ k₁) (h1j : k₁ ≤ j) :
    ∑ i, ∫ ω, (if ∃ k ∈ Finset.Icc k₀ k₁, ρ ≤ scores_obs (d i) k ω / scores_obs (a i) k ω
        then scores_obs (a i) j ω else 0) ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) ≤
      Real.exp (c * (clockTime g j - clockTime g k₀)) *
        ((∫ ω, ∑ i, scores_obs (d i) k₀ ω ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) +
            c * ∑ k ∈ Finset.Ico k₀ k₁, clockStep g k * ∫ ω, ∑ i, scores_obs (d i) k ω
              ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) +
            Fintype.card ι * ∑ k ∈ Finset.Ico k₀ k₁, 3 * m ^ 2 * Fb * clockStep g k ^ 2) / ρ +
          Fintype.card ι * ∑ k ∈ Finset.Ico k₀ j, 3 * m ^ 2 * Fb * clockStep g k ^ 2) := by
  set P := clockMeasure (ι := Fin 1) g fun _ : Fin m => ν with hP
  set ε : ℕ → ℝ := fun k => 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 with hε
  have hε0 : ∀ k, 0 ≤ ε k := fun k => by simp only [hε]; positivity
  have hia : ∀ i k, Integrable (scores_obs (a i) k) P := fun i k =>
    rsc_int g ν (rsc_obs_meas' (ham i) k) fun ω => hab _ _ _
  have hid : ∀ i k, Integrable (scores_obs (d i) k) P := fun i k =>
    rsc_int g ν (rsc_obs_meas' (hdm i) k) fun ω => hdb _ _ _
  -- the hits, the hit-by-`k` events and the first hits
  set hitS : ι → ℕ → Set (ClockSpace (Fin 1) n m) := fun i k =>
    {ω | k₀ ≤ k ∧ k ≤ k₁ ∧ ρ ≤ scores_obs (d i) k ω / scores_obs (a i) k ω} with hhitS
  have hhitm : ∀ i k j', k ≤ j' → MeasurableSet[clockPast (Fin 1) n m j'] (hitS i k) := by
    intro i k j' hk
    let := clockPast (Fin 1) n m j'
    by_cases hw : k₀ ≤ k ∧ k ≤ k₁
    · have e : hitS i k = {ω | ρ ≤ scores_obs (d i) k ω / scores_obs (a i) k ω} := by
        ext ω; simp only [hhitS, Set.mem_ofPred_eq, hw.1, hw.2, true_and]
      rw [e]
      exact measurableSet_le measurable_const
        ((rsc_obs_meas (hdm i) hk).div (rsc_obs_meas (ham i) hk))
    · have e : hitS i k = ∅ := by
        ext ω; simp only [hhitS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hw ⟨h.1, h.2.1⟩
      rw [e]; exact MeasurableSet.empty
  set Hs : ι → ℕ → Set (ClockSpace (Fin 1) n m) := fun i k => {ω | ∃ k' ≤ k, ω ∈ hitS i k'}
    with hHs
  have hHm : ∀ i k, MeasurableSet[clockPast (Fin 1) n m k] (Hs i k) := by
    intro i k
    have e : Hs i k = ⋃ k', ⋃ (_ : k' ≤ k), hitS i k' := by ext ω; simp [hHs]
    rw [e]
    exact MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun hk' => hhitm i k' k hk'
  have hHm' : ∀ i k, MeasurableSet (Hs i k) := fun i k => gridPast_le k _ (hHm i k)
  set FHs : ι → ℕ → Set (ClockSpace (Fin 1) n m) := fun i k =>
    {ω | ω ∈ hitS i k ∧ ∀ k' < k, ω ∉ hitS i k'} with hFHs
  have hFHm : ∀ i k, MeasurableSet (FHs i k) := by
    intro i k
    have e : FHs i k = hitS i k ∩ ⋂ k', ⋂ (_ : k' < k), (hitS i k')ᶜ := by
      ext ω; simp [hFHs]
    rw [e]
    exact (gridPast_le k _ (hhitm i k k le_rfl)).inter (MeasurableSet.iInter fun k' =>
      MeasurableSet.iInter fun hk' => (gridPast_le k' _ (hhitm i k' k' le_rfl)).compl)
  -- on a hit, `α_i ≤ d_i/ρ`
  have hhit_le : ∀ i k ω, ω ∈ hitS i k →
      scores_obs (a i) k ω ≤ scores_obs (d i) k ω / ρ := by
    intro i k ω hω
    have h3 := hω.2.2
    have ha := ha0 i (clockRung ω k) (clockY ω k)
    have hd := hd0 i (clockRung ω k) (clockY ω k)
    rw [le_div_iff₀ hρ]
    rcases (show (0 : ℝ) ≤ scores_obs (a i) k ω from ha).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hd
    · rw [le_div_iff₀ hpos] at h3; linarith
  -- the recursion for `x_i(k) = ∫_{H_i(k)} α_i(k)`
  set x : ι → ℕ → ℝ := fun i k => ∫ ω in Hs i k, scores_obs (a i) k ω ∂P with hx
  have hx0 : ∀ i k, 0 ≤ x i k := fun i k =>
    setIntegral_nonneg (hHm' i k) fun ω _ => ha0 i _ _
  have hFH0 : ∀ i k, 0 ≤ ∫ ω in FHs i k, scores_obs (d i) k ω ∂P := fun i k =>
    setIntegral_nonneg (hFHm i k) fun ω _ => hd0 i _ _
  have hrec : ∀ i k, k₀ ≤ k → x i (k + 1) ≤ (1 + c * clockStep g k) * x i k +
      (ε k + (∫ ω in FHs i (k + 1), scores_obs (d i) (k + 1) ω ∂P) / ρ) := by
    intro i k _
    have hU : Hs i (k + 1) = Hs i k ∪ FHs i (k + 1) := by
      ext ω
      simp only [hHs, hFHs, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k', hk', hh⟩
        by_cases hA : ∃ k'' ≤ k, ω ∈ hitS i k''
        · exact Or.inl hA
        · push Not at hA
          rcases Nat.lt_or_eq_of_le hk' with hlt | heq
          · exact absurd hh (hA k' (Nat.lt_succ_iff.1 hlt))
          · exact Or.inr ⟨heq ▸ hh, fun k'' hk'' => hA k'' (Nat.lt_succ_iff.1 hk'')⟩
      · rintro (⟨k', hk', hh⟩ | ⟨hh, _⟩)
        · exact ⟨k', hk'.trans (Nat.le_succ k), hh⟩
        · exact ⟨k + 1, le_rfl, hh⟩
    have hD : Disjoint (Hs i k) (FHs i (k + 1)) := by
      rw [Set.disjoint_left]
      rintro ω ⟨k', hk', hh⟩ ⟨_, hn⟩
      exact hn k' (Nat.lt_succ_of_le hk') hh
    have e1 : x i (k + 1) = ∫ ω in Hs i k, scores_obs (a i) (k + 1) ω ∂P +
        ∫ ω in FHs i (k + 1), scores_obs (a i) (k + 1) ω ∂P := by
      simp only [hx]
      rw [hU, setIntegral_union hD (hFHm i (k + 1)) (hia i _).integrableOn
        (hia i _).integrableOn]
    have e2 := rsc_step_up g ν (ham i) (hab i) (hga i) k (hHm i k)
    have e3 : ∫ ω in FHs i (k + 1), scores_obs (a i) (k + 1) ω ∂P ≤
        (∫ ω in FHs i (k + 1), scores_obs (d i) (k + 1) ω ∂P) / ρ := by
      rw [← integral_div]
      exact setIntegral_mono_on (hia i _).integrableOn ((hid i _).div_const ρ).integrableOn
        (hFHm i _) fun ω hω => hhit_le i (k + 1) ω hω.1
    rw [e1]
    have : ∫ ω in Hs i k, scores_obs (a i) (k + 1) ω ∂P ≤
        (1 + c * clockStep g k) * x i k + ε k := e2
    linarith
  have hHFH : ∀ i, Hs i k₀ = FHs i k₀ := by
    intro i
    ext ω
    simp only [hHs, hFHs, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k', hk', hh⟩
      have : k' = k₀ := le_antisymm hk' hh.1
      subst this
      exact ⟨hh, fun k'' hk'' hh'' => absurd hh''.1 (not_le.2 hk'')⟩
    · rintro ⟨hh, _⟩
      exact ⟨k₀, le_rfl, hh⟩
  have hbase : ∀ i, x i k₀ ≤ (∫ ω in FHs i k₀, scores_obs (d i) k₀ ω ∂P) / ρ := by
    intro i
    simp only [hx]
    rw [hHFH i, ← integral_div]
    exact setIntegral_mono_on (hia i _).integrableOn ((hid i _).div_const ρ).integrableOn
      (hFHm i _) fun ω hω => hhit_le i k₀ ω hω.1
  have hxj : ∀ i, x i j ≤ Real.exp (c * (clockTime g j - clockTime g k₀)) *
      ((∑ k ∈ Finset.Ico k₀ j, ε k) +
        (∑ k ∈ Finset.Icc k₀ k₁, ∫ ω in FHs i k, scores_obs (d i) k ω ∂P) / ρ) := by
    intro i
    have h := rsc_recur g (x i) (fun k => ε k + (∫ ω in FHs i (k + 1),
      scores_obs (d i) (k + 1) ω ∂P) / ρ) hc (hx0 i)
      (fun k => add_nonneg (hε0 k) (div_nonneg (hFH0 i _) hρ.le)) (hrec i) j (h01.trans h1j)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hsub : ∑ k ∈ Finset.Icc k₀ j, ∫ ω in FHs i k, scores_obs (d i) k ω ∂P =
        ∑ k ∈ Finset.Icc k₀ k₁, ∫ ω in FHs i k, scores_obs (d i) k ω ∂P := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right h1j) fun k hk hnk => ?_).symm
      have hk1 : k₁ < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk hnk; exact hnk hk.1
      have : FHs i k = ∅ := by
        ext ω; simp only [hFHs, hhitS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => absurd h.1.2.1 (not_le.2 hk1)
      rw [this, Measure.restrict_empty, integral_zero_measure]
    rw [← hsub, rsc_sum_Icc_shift _ (h01.trans h1j), Finset.sum_add_distrib, add_div,
      Finset.sum_div]
    linarith [hbase i]
  -- the first-hit values of `d` and the stopped increments
  have hpath : ∀ i, ∑ k ∈ Finset.Icc k₀ k₁, ∫ ω in FHs i k, scores_obs (d i) k ω ∂P ≤
      ∫ ω, scores_obs (d i) k₀ ω ∂P + ∑ k ∈ Finset.Ico k₀ k₁,
        ∫ ω in (Hs i k)ᶜ, (scores_obs (d i) (k + 1) ω - scores_obs (d i) k ω) ∂P := by
    intro i
    simp only [← integral_indicator (hFHm i _), ← integral_indicator (hHm' i _).compl]
    have hI1 : ∀ k, Integrable ((FHs i k).indicator (scores_obs (d i) k)) P := fun k =>
      (hid i k).indicator (hFHm i k)
    have hI2 : ∀ k, Integrable ((Hs i k)ᶜ.indicator
        (fun ω => scores_obs (d i) (k + 1) ω - scores_obs (d i) k ω)) P := fun k =>
      ((hid i _).sub (hid i k)).indicator (hHm' i k).compl
    rw [← integral_finsetSum _ fun k _ => hI1 k, ← integral_finsetSum _ fun k _ => hI2 k,
      ← integral_add (hid i k₀) (integrable_finsetSum _ fun k _ => hI2 k)]
    refine integral_mono (integrable_finsetSum _ fun k _ => hI1 k)
      ((hid i k₀).add (integrable_finsetSum _ fun k _ => hI2 k)) fun ω => ?_
    have hp := rsc_path (fun k => scores_obs (d i) k ω) (fun k => hd0 i _ _)
      (fun k => ω ∈ hitS i k) (k₀ := k₀) (fun k hk h => absurd h.1 (not_le.2 hk)) k₁ h01
    have hL : ∑ k ∈ Finset.Icc k₀ k₁, (FHs i k).indicator (scores_obs (d i) k) ω =
        ∑ k ∈ Finset.Icc k₀ k₁, (if ω ∈ hitS i k ∧ ∀ k' < k, ¬ ω ∈ hitS i k' then
          scores_obs (d i) k ω else 0) :=
      Finset.sum_congr rfl fun k _ => by rw [Set.indicator_apply]; exact if_congr Iff.rfl rfl rfl
    have hR : ∑ k ∈ Finset.Ico k₀ k₁, (Hs i k)ᶜ.indicator
        (fun ω => scores_obs (d i) (k + 1) ω - scores_obs (d i) k ω) ω =
        ∑ k ∈ Finset.Ico k₀ k₁, (if ∀ k' ≤ k, ¬ ω ∈ hitS i k' then
          scores_obs (d i) (k + 1) ω - scores_obs (d i) k ω else 0) :=
      Finset.sum_congr rfl fun k _ => by
        rw [Set.indicator_apply]
        refine if_congr ?_ rfl rfl
        simp only [hHs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
    dsimp only
    rw [hL, hR]
    exact hp
  have hdsum : ∑ i, ∑ k ∈ Finset.Icc k₀ k₁, ∫ ω in FHs i k, scores_obs (d i) k ω ∂P ≤
      ∫ ω, ∑ i, scores_obs (d i) k₀ ω ∂P + c * ∑ k ∈ Finset.Ico k₀ k₁,
        clockStep g k * ∫ ω, ∑ i, scores_obs (d i) k ω ∂P +
        Fintype.card ι * ∑ k ∈ Finset.Ico k₀ k₁, ε k := by
    refine (Finset.sum_le_sum fun i _ => hpath i).trans ?_
    rw [Finset.sum_add_distrib, ← integral_finsetSum _ fun i _ => hid i k₀, Finset.sum_comm]
    have hstep : ∀ k, ∑ i, ∫ ω in (Hs i k)ᶜ, (scores_obs (d i) (k + 1) ω -
        scores_obs (d i) k ω) ∂P ≤ clockStep g k * c * ∫ ω, ∑ i, scores_obs (d i) k ω ∂P +
          Fintype.card ι * ε k := fun k =>
      rsc_step_sum g ν hdm hdb hgd k (G := fun i => (Hs i k)ᶜ) fun i => (hHm i k).compl
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.Ico k₀ k₁) => hstep k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    rw [Finset.mul_sum]
    have e : ∀ k ∈ Finset.Ico k₀ k₁, clockStep g k * c * ∫ ω, ∑ i, scores_obs (d i) k ω ∂P =
        c * (clockStep g k * ∫ ω, ∑ i, scores_obs (d i) k ω ∂P) := fun k _ => by ring
    rw [Finset.sum_congr rfl e] at this
    linarith
  -- assembly
  have hlhs : ∀ i, ∫ ω, (if ∃ k ∈ Finset.Icc k₀ k₁,
      ρ ≤ scores_obs (d i) k ω / scores_obs (a i) k ω then scores_obs (a i) j ω else 0) ∂P =
      x i j := by
    intro i
    simp only [hx]
    rw [← integral_indicator (hHm' i j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Set.indicator_apply, hHs, hhitS, Set.mem_ofPred_eq]
    congr 1
    apply propext
    constructor
    · rintro ⟨k, hk, hh⟩
      rw [Finset.mem_Icc] at hk
      exact ⟨k, hk.2.trans h1j, hk.1, hk.2, hh⟩
    · rintro ⟨k, _, h1, h2, hh⟩
      exact ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, hh⟩
  simp only [hlhs]
  calc ∑ i, x i j
      ≤ ∑ i, Real.exp (c * (clockTime g j - clockTime g k₀)) *
          ((∑ k ∈ Finset.Ico k₀ j, ε k) +
            (∑ k ∈ Finset.Icc k₀ k₁, ∫ ω in FHs i k, scores_obs (d i) k ω ∂P) / ρ) :=
        Finset.sum_le_sum fun i _ => hxj i
    _ = Real.exp (c * (clockTime g j - clockTime g k₀)) *
          ((∑ i, ∑ k ∈ Finset.Icc k₀ k₁, ∫ ω in FHs i k, scores_obs (d i) k ω ∂P) / ρ +
            Fintype.card ι * ∑ k ∈ Finset.Ico k₀ j, ε k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Finset.sum_div]
        ring
    _ ≤ _ := by
        gcongr

end Window

/-! ### States along the copy process -/

section States

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The argument of the resolvent applied to a vector. -/
private theorem rsc_arg_mulVec (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) (v : Site N → ℂ)
    (x : Site N) :
    (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 *ᵥ v) x =
      (H.map (fun t => (t : ℂ)) *ᵥ v) x +
        (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
          Complex.I * (physAbsorb σ τ A x : ℂ)) * v x := by
  have e1 : (physHam H σ A y).map (fun t => (t : ℂ)) = H.map (fun t => (t : ℂ)) +
      Matrix.diagonal fun x => (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ)) : ℂ) := by
    ext i k
    simp only [physHam, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Complex.ofReal_add]
    split_ifs <;> simp
  simp only [scatArg]
  rw [e1]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  ring

/-- Singularity of the argument does not depend on the closed copies and their shifts: a
kernel vector vanishes on the sites of positive strength. -/
private theorem rsc_dichotomy {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    {A₁ A₂ : Finset (Site N × Fin ncp)} {y₁ y₂ : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ A₂ y₂) (physAbsorb σ τ A₂) E 0).det := by
  rw [isUnit_iff_ne_zero, not_not] at h ⊢
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have ht : ∀ (A : Finset (Site N × Fin ncp)) x, 0 < copyT τ A x := fun A x => by
    unfold copyT copyBeta
    have : 0 ≤ (1 - τ) / ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have := Nat.cast_nonneg (α := ℝ) (openCount A x)
    positivity
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A₁ x := fun x =>
    mul_nonneg (hσ x) (ht A₁ x).le
  have hH₁ : (physHam H σ A₁ y₁)ᵀ = physHam H σ A₁ y₁ := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  -- `Σ a_x |v_x|² = 0`
  have hHerm : ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i k
    have := congrFun (congrFun hH₁ i) k
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star v ⬝ᵥ ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))) *ᵥ v).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm v v)
  have h0 : star v ⬝ᵥ (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0 *ᵥ v) = 0 := by
    rw [hMv]; simp
  have hs : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have hT : star v ⬝ᵥ (Matrix.diagonal (fun x => ((physAbsorb σ τ A₁ x : ℝ) : ℂ)) *ᵥ v) =
      ((∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, hT] at h0
  generalize hTdef : (∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) = T at h0
  generalize (∑ x, ‖v x‖ ^ 2 : ℝ) = S at h0
  have h1 := congrArg Complex.im h0
  simp only [smul_eq_mul, ofReal_zero, mul_zero, zero_mul, sub_zero, sub_im, him', mul_im,
    ofReal_re, ofReal_im, add_zero, sub_self, I_re, I_im, one_mul, zero_add, zero_sub, zero_im,
    neg_eq_zero] at h1
  have hsum : ∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 = 0 := by rw [hTdef]; linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)] at hsum
  have hz : ∀ x, σ x = 0 ∨ v x = 0 := by
    intro x
    have := hsum x (Finset.mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_right (ht A₁ x).ne')
    · exact Or.inr (by simpa using h)
  -- the same vector is in the kernel at `(A₂, y₂)`
  have hloc : ∀ (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) x,
      (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
        Complex.I * (physAbsorb σ τ A x : ℂ)) * v x = -(E : ℂ) * v x := by
    intro A y x
    rcases hz x with h | h
    · simp [h, physAbsorb]
    · simp [h]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  funext x
  have h1x := congrFun hMv x
  rw [rsc_arg_mulVec, hloc] at h1x
  rw [rsc_arg_mulVec, hloc]
  exact h1x

/-- The state is unitary and symmetric with an invertible argument, or is `1`. -/
private theorem rsc_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (rsc_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

/-- The rows of a unitary matrix have unit norm. -/
private theorem rsc_row_norm {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) : ∑ k, ‖S i k‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h' : ((∑ k, ‖S i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj']
  exact_mod_cast h'

/-- `α_i ≤ 4` for a unitary or trivial state. -/
private theorem rsc_alpha_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ ∨ S = 1) (i : Site N) : scatAlpha S i ≤ 4 := by
  rcases hS with hS | rfl
  · have h := rsc_row_norm hS i
    unfold scatAlpha scatW
    calc ∑ k, ‖(S - 1) i k‖ ^ 2 ≤
        ∑ k, (2 * ‖S i k‖ ^ 2 + 2 * ‖(1 : Matrix (Site N) (Site N) ℂ) i k‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => by
            rw [Matrix.sub_apply, sub_eq_add_neg]
            have := rsc_norm_add_sq (S i k) (-(1 : Matrix (Site N) (Site N) ℂ) i k)
            rwa [norm_neg] at this
      _ = 2 * (∑ k, ‖S i k‖ ^ 2) + 2 * ∑ k, ‖(1 : Matrix (Site N) (Site N) ℂ) i k‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 4 := by
          rw [h]
          have : ∑ k, ‖(1 : Matrix (Site N) (Site N) ℂ) i k‖ ^ 2 = 1 := by
            rw [Finset.sum_eq_single i
              (fun k _ hk => by rw [Matrix.one_apply_ne (Ne.symm hk)]; simp) (by simp)]
            simp
          rw [this]; norm_num
  · unfold scatAlpha scatW; simp

/-- `d_i ≤ α_i Σ_{x,z} ‖X_x − X_z‖²`. -/
private theorem rsc_rowEn_le {F : Type*} [NormedAddCommGroup F] (S : Matrix (Site N) (Site N) ℂ)
    (X : Site N → F) (i : Site N) :
    rowEn (scatW S) X i ≤ scatAlpha S i * ∑ x, ∑ z, ‖X x - X z‖ ^ 2 := by
  unfold rowEn scatAlpha
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (rsc_W_nonneg S i k)
  exact (Finset.single_le_sum (f := fun z => ‖X i - X z‖ ^ 2) (fun z _ => sq_nonneg _)
    (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun x => ∑ z, ‖X x - X z‖ ^ 2)
      (fun x _ => Finset.sum_nonneg fun z _ => sq_nonneg _) (Finset.mem_univ i))

/-- The generator bounds at every state, invertible argument or not. -/
private theorem rsc_gen_all {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} (hp : ∀ i, copyP τ A i ≤ 1 / 32) {E : ℝ}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hmom : ∀ b : ℂ, ‖b‖ < 1 → ‖closeMean ν (copyBeta τ ncp) b‖ ≤ Cμ ∧
      ∫ y, ‖closeGamma b (closePhase (copyBeta τ ncp) y)‖ ^ 2 ∂ν ≤ 2 / closeAperture b)
    (y : Site N × Fin ncp → ℝ) (X : Site N → F) :
    (∀ i, physGen ν (fun A y => scatAlpha (physCopyState H σ τ A y E) i) A y ≤
      (8 * Cμ + 17) * scatAlpha (physCopyState H σ τ A y E) i) ∧
    ∑ i, max (physGen ν (fun A y => rowEn (scatW (physCopyState H σ τ A y E)) X i) A y) 0 ≤
      (8 * Cμ + 17) * ∑ i, rowEn (scatW (physCopyState H σ τ A y E)) X i := by
  by_cases hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det
  · exact rsc_gen_bounds hH hσ hτ0 hτ1 hncp hp hinv ν hCμ hmom y X
  · push Not at hinv
    obtain ⟨A₁, y₁, h₁⟩ := hinv
    have hone : ∀ A' y', physCopyState H σ τ A' y' E = 1 := fun A' y' =>
      ((rsc_state_cases hH hσ hτ0 hτ1.le A' y').resolve_left fun h =>
        rsc_dichotomy hH hσ hτ0 hτ1.le (A₂ := A') (y₂ := y') h₁ h.1)
    have hW : ∀ i k, scatW (1 : Matrix (Site N) (Site N) ℂ) i k = 0 := fun i k => by
      simp [scatW]
    have ha : ∀ i, scatAlpha (1 : Matrix (Site N) (Site N) ℂ) i = 0 := fun i => by
      simp [scatAlpha, hW]
    have hd : ∀ i, rowEn (scatW (1 : Matrix (Site N) (Site N) ℂ)) X i = 0 := fun i => by
      simp [rowEn, hW]
    simp only [physGen, hone, ha, hd, sub_self, integral_zero, Finset.sum_const_zero,
      mul_zero, le_refl, max_self, implies_true, and_self]
end States

/-! ### The experiment on the clock grid -/

section Exp

/-- The clock generator of a function of the closed labels and their shifts is the copy
generator after relabelling. -/
private theorem rsc_gen_relabel (e : Removal) (ν : Measure ℝ)
    (Φ : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (s : ℝ) :
    clockGen (fun _ => ν) (fun A y _ => Φ (e.closed A) (y ∘ e.lab)) A y s =
      physGen ν Φ (e.closed A) (y ∘ e.lab) := by
  unfold clockGen physGen
  have hmap : Finset.univ \ e.closed A = Aᶜ.map e.lab.symm.toEmbedding := by
    ext c
    simp only [Removal.closed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_compl]
    constructor
    · intro h
      exact ⟨e.lab c, fun hc => h ⟨e.lab c, hc, by simp⟩, by simp⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      rw [e.lab.symm.injective hba] at hb
      exact ha hb
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : e.closed (insert a A) = insert (e.lab.symm a) (e.closed A) := by
    simp [Removal.closed, Finset.map_insert]
  have h2 : ∀ z, Function.update y a z ∘ e.lab =
      Function.update (y ∘ e.lab) (e.lab.symm a) z := fun z =>
    Function.update_comp_equiv y e.lab a z
  simp only [h1, h2, Equiv.coe_toEmbedding]

/-- `‖X_i − X_k‖² = r_{ik}²` for the chord data of the sites. -/
private theorem rsc_siteVec_sq (N : ℕ) [NeZero N] (i k : Site N) :
    ‖siteVec N i - siteVec N k‖ ^ 2 = chordSq N i k := by
  simp only [siteVec, chordVec, siteEmb, chordSq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `d = Σ_i d_i` for the chord data of the sites. -/
private theorem rsc_trans_eq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ i, rowEn (scatW S) (siteVec N) i := by
  unfold transEnergy rowEn scatW
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [rsc_siteVec_sq]

end Exp

/-! ### One window of the experiment at a fixed sample -/

section ExpWindow

/-- The functions of the entries used for the scores are measurable. -/
private theorem rsc_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k) :
    (∀ i, Measurable fun p => scatAlpha (S p) i) ∧
    (∀ i, Measurable fun p => rowEn (scatW (S p)) (siteVec N) i) ∧
    Measurable fun p => transEnergy (S p) := by
  have hW : ∀ i k, Measurable fun p => scatW (S p) i k := fun i k => by
    simp only [scatW, Matrix.sub_apply]
    exact ((hS i k).sub measurable_const).norm.pow_const 2
  refine ⟨fun i => Finset.measurable_sum _ fun k _ => hW i k,
    fun i => Finset.measurable_sum _ fun k _ => (hW i k).mul_const _, ?_⟩
  unfold transEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => by
    simp only [Matrix.sub_apply]
    exact (((hS i k).sub measurable_const).norm.pow_const 2).mul_const _

/-- `|∫ G dν^A|` mixed over the closed sets at a time `s ≥ 0` is at most a bound of `G`. -/
private theorem rsc_mix_le {m : ℕ} (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Gb : ℝ} (hGb : ∀ A y, |G A y| ≤ Gb) {s : ℝ}
    (hs : 0 ≤ s) : |clockMix ν G s| ≤ Gb := by
  have hw0 : ∀ A, 0 ≤ clockWeight m s A := fun A => by
    unfold clockWeight
    have : 0 ≤ 1 - Real.exp (-s) := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
    positivity
  have hw1 : ∑ A, clockWeight m s A = 1 := by
    unfold clockWeight
    rw [Fin.sum_pow_mul_eq_add_pow]; simp
  unfold clockMix
  calc |∑ A, clockWeight m s A * ∫ y, G A y ∂(stateLaw ν A)|
      ≤ ∑ A, clockWeight m s A * Gb := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw0 A)]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 A)
        have := norm_integral_le_of_norm_le_const (μ := stateLaw ν A) (f := G A) (C := Gb)
          (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hGb A y))
        rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
        exact this
    _ = Gb := by rw [← Finset.sum_mul, hw1, one_mul]

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

omit hν in
/-- At a sample with nonnegative strengths the apertures and row energies are bounded. -/
private theorem rsc_exp_bounds {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) :
    0 ≤ scatAlpha (e.state w A y) i ∧ scatAlpha (e.state w A y) i ≤ scores_Fb e.N ∧
      0 ≤ rowEn (scatW (e.state w A y)) (siteVec e.N) i ∧
      rowEn (scatW (e.state w A y)) (siteVec e.N) i ≤ scores_Fb e.N := by
  have hc := rsc_state_cases ((Removal.IsRegular.symm (e := e) w)) hw hτ0 hτ1 (E := e.E)
    (e.closed A) (y ∘ e.lab)
  have h4 : scatAlpha (e.state w A y) i ≤ 4 :=
    rsc_alpha_le (hc.imp (fun h => h.2) id) i
  have h0 := rsc_alpha_nonneg (e.state w A y) i
  have hD : 0 ≤ ∑ x : Site e.N, ∑ z : Site e.N, ‖siteVec e.N x - siteVec e.N z‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => sq_nonneg _
  have hd := rsc_rowEn_le (e.state w A y) (siteVec e.N) i
  have hd0 : 0 ≤ rowEn (scatW (e.state w A y)) (siteVec e.N) i :=
    Finset.sum_nonneg fun k _ => mul_nonneg (rsc_W_nonneg _ _ _) (sq_nonneg _)
  unfold scores_Fb
  refine ⟨h0, by nlinarith, hd0, ?_⟩
  calc _ ≤ _ := hd
    _ ≤ 4 * ∑ x : Site e.N, ∑ z : Site e.N, ‖siteVec e.N x - siteVec e.N z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h4 hD
    _ ≤ _ := by nlinarith

open scoped Classical in
/-- The stopping argument for the scores of §54.5 [inw:48.5] on one window at
a fixed sample with nonnegative strengths. -/
private theorem rsc_exp_window {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ ≤ 1) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hga : ∀ i A y, clockGen (fun _ => e.shift) (fun A y _ => scatAlpha (e.state w A y) i) A y 0 ≤
      Cg * scatAlpha (e.state w A y) i)
    (hgd : ∀ A y, ∑ i, max (clockGen (fun _ => e.shift)
      (fun A y _ => rowEn (scatW (e.state w A y)) (siteVec e.N) i) A y 0) 0 ≤
        Cg * ∑ i, rowEn (scatW (e.state w A y)) (siteVec e.N) i)
    {n : ℕ} (g : GridNodes n) {ρ : ℝ} (hρ : 0 < ρ) {k₀ k₁ j : ℕ} (h01 : k₀ ≤ k₁)
    (h1j : k₁ ≤ j) :
    ∫ ω, ∑ i, (if ∃ k ∈ Finset.Icc k₀ k₁,
        ρ ≤ e.physE (e.state w (clockRung ω k) (clockY ω k)) i then
        scatAlpha (e.state w (clockRung ω j) (clockY ω j)) i else 0)
        ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift) ≤
      Real.exp (Cg * (clockTime g j - clockTime g k₀)) *
        ((∫ ω, transEnergy (e.state w (clockRung ω k₀) (clockY ω k₀))
              ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift) +
            Cg * ∑ k ∈ Finset.Ico k₀ k₁, clockStep g k *
              ∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
                ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift) +
            Fintype.card (Site e.N) * ∑ k ∈ Finset.Ico k₀ k₁,
              3 * (e.m : ℝ) ^ 2 * scores_Fb e.N * clockStep g k ^ 2) / ρ +
          Fintype.card (Site e.N) * ∑ k ∈ Finset.Ico k₀ j,
            3 * (e.m : ℝ) ^ 2 * scores_Fb e.N * clockStep g k ^ 2) := by
  have hS : ∀ A i k, Measurable fun y : Fin e.m → ℝ => e.state w A y i k := by
    intro A i k
    have h := (e.state_measurable A i k).comp (measurable_prodMk_left (x := w))
    exact h
  set P := clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift with hP
  have hM := fun A => rsc_entry_meas (hS A)
  have hb := rsc_exp_bounds e hw hτ0 hτ1
  have hFb : 0 ≤ scores_Fb e.N := by
    unfold scores_Fb
    have : 0 ≤ ∑ x : Site e.N, ∑ z : Site e.N, ‖siteVec e.N x - siteVec e.N z‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => sq_nonneg _
    positivity
  set a : Site e.N → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ :=
    fun i A y => scatAlpha (e.state w A y) i with ha
  set d : Site e.N → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ :=
    fun i A y => rowEn (scatW (e.state w A y)) (siteVec e.N) i with hd
  have ham : ∀ i A, Measurable (a i A) := fun i A => (hM A).1 i
  have hdm : ∀ i A, Measurable (d i A) := fun i A => (hM A).2.1 i
  have ha0 : ∀ i A y, 0 ≤ a i A y := fun i A y => (hb A y i).1
  have hd0 : ∀ i A y, 0 ≤ d i A y := fun i A y => (hb A y i).2.2.1
  have hab : ∀ i A y, |a i A y| ≤ scores_Fb e.N := fun i A y =>
    abs_le.2 ⟨by linarith [(hb A y i).1], (hb A y i).2.1⟩
  have hdb : ∀ i A y, |d i A y| ≤ scores_Fb e.N := fun i A y =>
    abs_le.2 ⟨by linarith [(hb A y i).2.2.1], (hb A y i).2.2.2⟩
  have hW := rsc_window g e.shift ham hdm ha0 hd0 hab hdb hFb hCg hρ hga hgd h01 h1j
  have hint : ∀ i, Integrable (fun ω : ClockSpace (Fin 1) n e.m =>
      if ∃ k ∈ Finset.Icc k₀ k₁, ρ ≤ e.physE (e.state w (clockRung ω k) (clockY ω k)) i then
        scatAlpha (e.state w (clockRung ω j) (clockY ω j)) i else 0) P := by
    intro i
    refine rsc_int g e.shift (C := scores_Fb e.N) ?_ fun ω => ?_
    · refine Measurable.ite ?_ (rsc_obs_meas' (fun A => (hM A).1 i) j) measurable_const
      have : {ω : ClockSpace (Fin 1) n e.m | ∃ k ∈ Finset.Icc k₀ k₁,
          ρ ≤ e.physE (e.state w (clockRung ω k) (clockY ω k)) i} =
          ⋃ k ∈ Finset.Icc k₀ k₁, {ω | ρ ≤ scores_obs (fun A y =>
            rowEn (scatW (e.state w A y)) (siteVec e.N) i) k ω /
              scores_obs (fun A y => scatAlpha (e.state w A y) i) k ω} := by
        ext ω; simp [Removal.physE, scores_obs]
      rw [this]
      exact Finset.measurableSet_biUnion _ fun k _ => measurableSet_le measurable_const
        ((rsc_obs_meas' (fun A => (hM A).2.1 i) k).div
          (rsc_obs_meas' (fun A => (hM A).1 i) k))
    · split_ifs
      · exact abs_le.2 ⟨by linarith [(hb (clockRung ω j) (clockY ω j) i).1],
          (hb (clockRung ω j) (clockY ω j) i).2.1⟩
      · rw [abs_zero]; exact hFb
  rw [integral_finsetSum _ fun i _ => hint i]
  have hT : ∀ k, ∫ ω, ∑ i, scores_obs (d i) k ω ∂P =
      ∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k)) ∂P := fun k =>
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only [hd, scores_obs]; exact (rsc_trans_eq _).symm)
  rw [← hP] at hW
  simp only [hT] at hW
  exact hW

end ExpWindow

/-! ### The mean energy and the scores on the grid -/

section Assembly

/-- The mixed expectation of a nonnegative state function is nonnegative at times `s ≥ 0`. -/
private theorem rsc_mix_nonneg {m : ℕ} (ν : Fin m → Measure ℝ)
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hG : ∀ A y, 0 ≤ G A y) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ clockMix ν G s := by
  unfold clockMix clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
  exact Finset.sum_nonneg fun A _ => mul_nonneg (by positivity)
    (integral_nonneg fun y => hG A y)

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

omit hν in
/-- At a sample with nonnegative strengths, `0 ≤ d ≤ V ‖·‖`. -/
private theorem rsc_trans_bound {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ Fintype.card (Site e.N) * scores_Fb e.N := by
  rw [rsc_trans_eq]
  have hb := rsc_exp_bounds e hw hτ0 hτ1 A y
  refine ⟨Finset.sum_nonneg fun i _ => (hb i).2.2.1, ?_⟩
  calc _ ≤ ∑ _i : Site e.N, scores_Fb e.N := Finset.sum_le_sum fun i _ => (hb i).2.2.2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit hν in
/-- `d(S(A, y))` is measurable in the sample and the shifts. -/
private theorem rsc_trans_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) :=
  (rsc_entry_meas (fun i k => e.state_measurable A i k)).2.2

/-- The expected energy at node `k` of the grid: `∫ E_clock d(s_k) d law = V f̄(s_k)`. -/
private theorem rsc_energy_node (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ} (g : GridNodes n)
    (k : ℕ) :
    Integrable (fun ω : e.GridΩ n => transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
      (e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) ∧
    Integrable (fun w => ∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
      ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) e.law ∧
    ∫ w, (∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
      ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) ∂e.law =
      (e.N : ℝ) ^ 2 * e.energy (clockTime g k) := by
  have hmeas : Measurable fun ω : e.GridΩ n =>
      transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) :=
    e.grid_measurable (G := fun w A y => transEnergy (e.state w A y)) (rsc_trans_meas e) k
  have hGb : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      Fintype.card (Site e.N) * scores_Fb e.N := by
    filter_upwards [e.str_nonneg] with w hw A y
    have := rsc_trans_bound e hw hτ0 hτ1 A y
    rw [abs_of_nonneg this.1]; exact this.2
  have hae : ∀ᵐ ω ∂(e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)),
      ‖transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k))‖ ≤
        Fintype.card (Site e.N) * scores_Fb e.N := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)).ae hGb] with ω hω
    rw [Real.norm_eq_abs]; exact hω _ _
  have hint : Integrable (fun ω : e.GridΩ n =>
      transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
      (e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hae⟩
  refine ⟨hint, hint.integral_prod_left, ?_⟩
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne e.N))
  rw [← integral_prod _ hint]
  unfold Removal.energy
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  exact e.node_mean (Removal.IsRegular.mass (e := e)) hν g
    (G := fun w A y => transEnergy (e.state w A y)) (rsc_trans_meas e) hGb k

end Assembly

section Assembly2

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

/-- `𝔣 ≥ 0` and `f̄(s) ≤ 𝔣` on `[0, T]`. -/
private theorem rsc_fsup (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ e.fsup T ∧ ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := by
  set B := (Fintype.card (Site e.N) : ℝ) * scores_Fb e.N with hB
  have hb : ∀ s, 0 ≤ s → 0 ≤ e.energy s ∧
      e.energy s ≤ ((e.N : ℝ) ^ 2)⁻¹ * (B * e.law.real Set.univ) := by
    intro s hs
    unfold Removal.energy Removal.mean
    have hae : ∀ᵐ w ∂e.law,
        0 ≤ clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) s ∧
        ‖clockMix (fun _ => e.shift) (fun A y => transEnergy (e.state w A y)) s‖ ≤ B := by
      filter_upwards [e.str_nonneg] with w hw
      refine ⟨rsc_mix_nonneg _ (fun A y => (rsc_trans_bound e hw hτ0 hτ1 A y).1) hs, ?_⟩
      rw [Real.norm_eq_abs]
      refine rsc_mix_le _ (fun A y => ?_) hs
      have := rsc_trans_bound e hw hτ0 hτ1 A y
      rw [abs_of_nonneg this.1]; exact this.2
    have hN : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
    refine ⟨mul_nonneg hN (integral_nonneg_of_ae (hae.mono fun w h => h.1)), ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hN
    have := norm_integral_le_of_norm_le_const (hae.mono fun w h => h.2)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hbdd : BddAbove (e.energy '' Set.Icc 0 T) :=
    ⟨_, by rintro _ ⟨s, hs, rfl⟩; exact (hb s hs.1).2⟩
  have hle : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := fun s hs =>
    le_csSup hbdd ⟨s, hs, rfl⟩
  exact ⟨(hb 0 le_rfl).1.trans (hle 0 ⟨le_rfl, hT⟩), hle⟩

omit [e.IsRegular] hν in
open scoped Classical in
/-- Each score is at most the sum over the unit windows `v ≤ s_j` of `e^{−C₅(s_j − v − 1)₊}`
times the indicator of a hit of `e_i ≥ r(v)²` in the window (§54.5 [inw:48.5]). -/
private theorem rsc_score_le {n : ℕ} (g : GridNodes n) {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
    {r : ℝ → ℝ} (hr : ∀ s, 0 < r s) (hmono : Monotone r) (ω : e.GridΩ n) (j : ℕ) :
    ∑ i, e.gridScore g C₅ r ω j i * scatAlpha (e.nodeS ω j) i ≤
      ∑ v ∈ Finset.range (⌊clockTime g j⌋₊ + 1),
        Real.exp (-(C₅ * max (clockTime g j - v - 1) 0)) *
          ∑ i, (if ∃ k ∈ (Finset.range (j + 1)).filter (fun k => ⌊clockTime g k⌋₊ = v),
            r v ^ 2 ≤ e.physE (e.nodeS ω k) i then scatAlpha (e.nodeS ω j) i else 0) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have hα := rsc_alpha_nonneg (e.nodeS ω j) i
  have hterm : ∀ v : ℕ, 0 ≤ Real.exp (-(C₅ * max (clockTime g j - v - 1) 0)) *
      (if ∃ k ∈ (Finset.range (j + 1)).filter (fun k => ⌊clockTime g k⌋₊ = v),
        r v ^ 2 ≤ e.physE (e.nodeS ω k) i then scatAlpha (e.nodeS ω j) i else 0) := fun v =>
    mul_nonneg (Real.exp_pos _).le (by split_ifs <;> simp [hα])
  unfold Removal.gridScore
  split_ifs with hex
  · obtain ⟨k, hk, hPk⟩ := hex
    have hPL := Nat.findGreatest_spec (P := fun k => r (clockTime g k) ^ 2 ≤
      e.physE (e.nodeS ω k) i) hk hPk
    have hLj := Nat.findGreatest_le (P := fun k => r (clockTime g k) ^ 2 ≤
      e.physE (e.nodeS ω k) i) j
    set L := Nat.findGreatest (fun k => r (clockTime g k) ^ 2 ≤ e.physE (e.nodeS ω k) i) j
    have hsL := rsc_time_nonneg g L
    have hsLj := rsc_time_mono g hLj
    set v := ⌊clockTime g L⌋₊ with hv
    have hvmem : v ∈ Finset.range (⌊clockTime g j⌋₊ + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono hsLj))
    have hvL : (v : ℝ) ≤ clockTime g L := Nat.floor_le hsL
    have hLv : clockTime g L < v + 1 := Nat.lt_floor_add_one _
    have hcond : ∃ k ∈ (Finset.range (j + 1)).filter (fun k => ⌊clockTime g k⌋₊ = v),
        r v ^ 2 ≤ e.physE (e.nodeS ω k) i := by
      refine ⟨L, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hLj), rfl⟩, ?_⟩
      have h1 : r v ≤ r (clockTime g L) := hmono hvL
      have h2 : r v ^ 2 ≤ r (clockTime g L) ^ 2 := pow_le_pow_left₀ (hr _).le h1 2
      exact h2.trans hPL
    refine le_trans ?_ (Finset.single_le_sum (fun v _ => hterm v) hvmem)
    simp only [hcond, ite_true]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hα
    have : max (clockTime g j - v - 1) 0 ≤ clockTime g j - clockTime g L :=
      max_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this hC₅
    linarith
  · rw [zero_mul]; exact Finset.sum_nonneg fun v _ => hterm v

end Assembly2

/-- The unit window `{k ≤ j : ⌊s_k⌋ = v}` is the index interval between its least and greatest
elements, of length less than one, starting at time `≥ v`. -/
private theorem rsc_window_icc {n : ℕ} (g : GridNodes n) (j v : ℕ)
    (hne : ((Finset.range (j + 1)).filter fun k => ⌊clockTime g k⌋₊ = v).Nonempty) :
    let W := (Finset.range (j + 1)).filter fun k => ⌊clockTime g k⌋₊ = v
    W.min' hne ≤ W.max' hne ∧ W.max' hne ≤ j ∧ (v : ℝ) ≤ clockTime g (W.min' hne) ∧
      clockTime g (W.max' hne) - clockTime g (W.min' hne) < 1 ∧
      ∀ k, k ∈ W ↔ k ∈ Finset.Icc (W.min' hne) (W.max' hne) := by
  intro W
  have h0 := Finset.min'_mem W hne
  have h1 := Finset.max'_mem W hne
  simp only [W, Finset.mem_filter, Finset.mem_range] at h0 h1
  have hs0 := rsc_time_nonneg g (W.min' hne)
  have hv0 : (v : ℝ) ≤ clockTime g (W.min' hne) := by
    rw [← h0.2]; exact Nat.floor_le hs0
  have hv1 : clockTime g (W.max' hne) < v + 1 := by
    rw [← h1.2]; exact Nat.lt_floor_add_one _
  refine ⟨Finset.min'_le W _ (Finset.max'_mem W hne), Nat.lt_succ_iff.1 h1.1, hv0,
    by linarith, fun k => ⟨fun hk => Finset.mem_Icc.2 ⟨Finset.min'_le W k hk,
      Finset.le_max' W k hk⟩, fun hk => ?_⟩⟩
  rw [Finset.mem_Icc] at hk
  simp only [W, Finset.mem_filter, Finset.mem_range]
  refine ⟨lt_of_le_of_lt hk.2 h1.1, le_antisymm ?_ ?_⟩
  · rw [← h1.2]; exact Nat.floor_mono (rsc_time_mono g hk.2)
  · rw [← h0.2]; exact Nat.floor_mono (rsc_time_mono g hk.1)

/-- `e^{−C₅(u−1)₊} e^{λu} ≤ e^{λ+1−u}` for `C₅ ≥ λ + 1`, `λ ≥ 0`. -/
private theorem rsc_wt_le {lam C₅ u : ℝ} (hlam : 0 ≤ lam) (hC₅ : lam + 1 ≤ C₅) :
    Real.exp (-(C₅ * max (u - 1) 0)) * Real.exp (lam * u) ≤ Real.exp (lam + 1 - u) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rcases le_total 1 u with h | h
  · rw [max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith)]
    nlinarith

/-- `Σ_{v ≤ ⌊s⌋} e^{−(s − v)} ≤ 2`. -/
private theorem rsc_geom {s : ℝ} (hs : 0 ≤ s) :
    ∑ v ∈ Finset.range (⌊s⌋₊ + 1), Real.exp (-(s - v)) ≤ 2 := by
  have hq : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 1
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  calc ∑ v ∈ Finset.range (⌊s⌋₊ + 1), Real.exp (-(s - v))
      ≤ ∑ v ∈ Finset.range (⌊s⌋₊ + 1), (1 / 2 : ℝ) ^ (⌊s⌋₊ - v) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv' : v ≤ ⌊s⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hv)
        have hfl : ((⌊s⌋₊ - v : ℕ) : ℝ) ≤ s - v := by
          rw [Nat.cast_sub hv']; linarith [Nat.floor_le hs]
        calc Real.exp (-(s - v)) ≤ Real.exp (-((⌊s⌋₊ - v : ℕ) : ℝ)) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp (-1) ^ (⌊s⌋₊ - v) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hq _
    _ = ∑ l ∈ Finset.range (⌊s⌋₊ + 1), (1 / 2 : ℝ) ^ l := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl => ?_
        congr 1
        have := Finset.mem_range.1 hl
        omega
    _ ≤ 2 := sum_geometric_two_le _

section Assembly3

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

omit hν in
/-- `|Λ_N| = N²`. -/
private theorem rsc_card (N : ℕ) [NeZero N] : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
  simp only [Site, Fintype.card_prod, ZMod.card]; push_cast; ring

omit hν in
/-- The entries of the state at node `k` are measurable on the grid space. -/
private theorem rsc_node_meas {n : ℕ} (k : ℕ) :
    (∀ i, Measurable fun ω : e.GridΩ n => scatAlpha (e.nodeS ω k) i) ∧
    (∀ i, Measurable fun ω : e.GridΩ n => rowEn (scatW (e.nodeS ω k)) (siteVec e.N) i) ∧
    (∀ i, Measurable fun ω : e.GridΩ n => e.physE (e.nodeS ω k) i) ∧
    Measurable fun ω : e.GridΩ n => transEnergy (e.nodeS ω k) := by
  have hS : ∀ i k', Measurable fun ω : e.GridΩ n => e.nodeS ω k i k' := fun i k' =>
    e.nodeS_measurable k i k'
  have h := rsc_entry_meas hS
  exact ⟨h.1, h.2.1, fun i => (h.2.1 i).div (h.1 i), h.2.2⟩

omit hν in
/-- Almost surely on the grid space the strengths are nonnegative. -/
private theorem rsc_grid_nonneg {n : ℕ} (P : Measure (ClockSpace (Fin 1) n e.m))
    [SFinite P] : ∀ᵐ ω ∂(e.law.prod P), ∀ x, 0 ≤ e.str ω.1 x :=
  (Measure.quasiMeasurePreserving_fst (μ := e.law) (ν := P)).ae (e.str_nonneg)

open scoped Classical in
/-- One unit window `[k₀, k₁]` of the stopping argument of §54.5 [inw:48.5], integrated over the
sample: the aperture at node `j` on a hit of `e_i ≥ ρ` in the window is at most
`e^{C(s_j − v)}(V((1 + C)𝔣 + K h₀ |law|)/ρ + V K h₀ T |law|)`. -/
private theorem rsc_int_window (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgen : ∀ w : e.Ω, (∀ x, 0 ≤ e.str w x) →
      (∀ i A y, clockGen (fun _ => e.shift) (fun A y _ => scatAlpha (e.state w A y) i) A y 0 ≤
        Cg * scatAlpha (e.state w A y) i) ∧
      (∀ A y, ∑ i, max (clockGen (fun _ => e.shift)
        (fun A y _ => rowEn (scatW (e.state w A y)) (siteVec e.N) i) A y 0) 0 ≤
          Cg * ∑ i, rowEn (scatW (e.state w A y)) (siteVec e.N) i))
    {n : ℕ} (g : GridNodes n) {ρ : ℝ} (hρ : 0 < ρ) {k₀ k₁ j : ℕ} (h01 : k₀ ≤ k₁)
    (h1j : k₁ ≤ j) {F h₀ T v : ℝ} (hF : ∀ k ≤ j, e.energy (clockTime g k) ≤ F)
    (hh : ∀ k < j, clockStep g k ≤ h₀) (hjT : clockTime g j ≤ T) (hv : v ≤ clockTime g k₀)
    (h1 : clockTime g k₁ - clockTime g k₀ ≤ 1) (hF0 : 0 ≤ F) (hh0 : 0 ≤ h₀) :
    ∫ ω, ∑ i, (if ∃ k ∈ Finset.Icc k₀ k₁, ρ ≤ e.physE (e.nodeS ω k) i then
        scatAlpha (e.nodeS ω j) i else 0)
        ∂(e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) ≤
      Real.exp (Cg * (clockTime g j - v)) *
        ((e.N : ℝ) ^ 2 * ((1 + Cg) * F + 3 * (e.m : ℝ) ^ 2 * scores_Fb e.N * h₀ *
            e.law.real Set.univ) / ρ +
          (e.N : ℝ) ^ 2 * (3 * (e.m : ℝ) ^ 2 * scores_Fb e.N * h₀ * T * e.law.real Set.univ)) := by
  set P := clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift with hP
  set K := 3 * (e.m : ℝ) ^ 2 * scores_Fb e.N with hK
  set Lm := e.law.real Set.univ with hLm
  set V := (e.N : ℝ) ^ 2 with hV
  have hV' : (Fintype.card (Site e.N) : ℝ) = V := rsc_card e.N
  set f : e.GridΩ n → ℝ := fun ω => ∑ i, (if ∃ k ∈ Finset.Icc k₀ k₁,
      ρ ≤ e.physE (e.nodeS ω k) i then scatAlpha (e.nodeS ω j) i else 0) with hf
  have hfm : Measurable f := by
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ((rsc_node_meas e j).1 i)
      measurable_const
    have : {ω : e.GridΩ n | ∃ k ∈ Finset.Icc k₀ k₁, ρ ≤ e.physE (e.nodeS ω k) i} =
        ⋃ k ∈ Finset.Icc k₀ k₁, {ω | ρ ≤ e.physE (e.nodeS ω k) i} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_le measurable_const ((rsc_node_meas e k).2.2.1 i)
  have hfb : ∀ᵐ ω ∂(e.law.prod P), ‖f ω‖ ≤ Fintype.card (Site e.N) * scores_Fb e.N := by
    filter_upwards [rsc_grid_nonneg e P] with ω hw
    have hb := fun i => rsc_exp_bounds e hw hτ0 hτ1 (clockRung ω.2 j) (clockY ω.2 j) i
    have h0 : ∀ i, 0 ≤ (if ∃ k ∈ Finset.Icc k₀ k₁, ρ ≤ e.physE (e.nodeS ω k) i then
        scatAlpha (e.nodeS ω j) i else 0) := fun i => by
      split_ifs
      · exact (hb i).1
      · exact le_rfl
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => h0 i)]
    calc f ω ≤ ∑ _i : Site e.N, scores_Fb e.N := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact (hb i).2.1
          · exact (hb i).1.trans (hb i).2.1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfi : Integrable f (e.law.prod P) :=
    ⟨hfm.aestronglyMeasurable, HasFiniteIntegral.of_bounded hfb⟩
  set D : ℕ → e.Ω → ℝ := fun k w =>
    ∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k)) ∂P with hD
  have hDi : ∀ k, Integrable (D k) e.law := fun k => (rsc_energy_node e hτ0 hτ1 g k).2.1
  have hDE : ∀ k, ∫ w, D k w ∂e.law = V * e.energy (clockTime g k) := fun k =>
    (rsc_energy_node e hτ0 hτ1 g k).2.2
  set Ej := Real.exp (Cg * (clockTime g j - clockTime g k₀)) with hEj
  set S1 := ∑ k ∈ Finset.Ico k₀ k₁, K * clockStep g k ^ 2 with hS1
  set S2 := ∑ k ∈ Finset.Ico k₀ j, K * clockStep g k ^ 2 with hS2
  set R : e.Ω → ℝ := fun w => Ej / ρ * D k₀ w +
    (∑ k ∈ Finset.Ico k₀ k₁, Ej * Cg * clockStep g k / ρ * D k w) +
      Ej * (V * S1 / ρ + V * S2) with hR
  have hRi : Integrable R e.law :=
    (((hDi k₀).const_mul _).add (integrable_finsetSum _ fun k _ => (hDi k).const_mul _)).add
      (integrable_const _)
  have hwin : ∀ᵐ w ∂e.law, ∫ ω, f (w, ω) ∂P ≤ R w := by
    filter_upwards [e.str_nonneg] with w hw
    have hW := rsc_exp_window e hw hτ0 hτ1 hCg (hgen w hw).1 (hgen w hw).2 g hρ h01 h1j
    rw [hV', ← hP] at hW
    refine le_of_le_of_eq hW ?_
    simp only [hR, hD, hS1, hS2, hK, hEj]
    simp only [mul_add, add_div, Finset.mul_sum, Finset.sum_div]
    ring_nf
  have hstep : ∀ k ∈ Finset.Ico k₀ j, clockStep g k ^ 2 ≤ h₀ * clockStep g k := fun k hk => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hh k (Finset.mem_Ico.1 hk).2) (rsc_step_nonneg g k)
  have hFb : 0 ≤ scores_Fb e.N := by
    unfold scores_Fb
    have : 0 ≤ ∑ x : Site e.N, ∑ z : Site e.N, ‖siteVec e.N x - siteVec e.N z‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => sq_nonneg _
    positivity
  have hK0 : 0 ≤ K := by positivity
  have hsum1 := rsc_sum_step g h01
  have hsumj := rsc_sum_step g (h01.trans h1j)
  have hs0 := rsc_time_nonneg g k₀
  have hS1b : S1 ≤ K * h₀ := by
    calc S1 ≤ ∑ k ∈ Finset.Ico k₀ k₁, K * (h₀ * clockStep g k) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hstep k (by
            simp only [Finset.mem_Ico] at hk ⊢; omega)) hK0
      _ = K * h₀ * (clockTime g k₁ - clockTime g k₀) := by
          rw [← hsum1, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ K * h₀ * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK0 hh0)
      _ = K * h₀ := mul_one _
  have hS2b : S2 ≤ K * h₀ * T := by
    calc S2 ≤ ∑ k ∈ Finset.Ico k₀ j, K * (h₀ * clockStep g k) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hstep k hk) hK0
      _ = K * h₀ * (clockTime g j - clockTime g k₀) := by
          rw [← hsumj, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ K * h₀ * T := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK0 hh0)
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => mul_nonneg hK0 (sq_nonneg _)
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun k _ => mul_nonneg hK0 (sq_nonneg _)
  have hLm0 : 0 ≤ Lm := measureReal_nonneg
  have hV0 : 0 ≤ V := by positivity
  have hE0 : 0 ≤ Ej := (Real.exp_pos _).le
  have hEv : Ej ≤ Real.exp (Cg * (clockTime g j - v)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hCg)
  have hk₀j : k₀ ≤ j := h01.trans h1j
  have hIR : ∫ w, R w ∂e.law = Ej / ρ * (V * e.energy (clockTime g k₀)) +
      (∑ k ∈ Finset.Ico k₀ k₁, Ej * Cg * clockStep g k / ρ * (V * e.energy (clockTime g k))) +
        Ej * (V * S1 / ρ + V * S2) * Lm := by
    have h1 := (hDi k₀).const_mul (Ej / ρ)
    have h2 := integrable_finsetSum (Finset.Ico k₀ k₁) fun k _ =>
      (hDi k).const_mul (Ej * Cg * clockStep g k / ρ)
    have h12 : Integrable (fun w => Ej / ρ * D k₀ w +
        ∑ k ∈ Finset.Ico k₀ k₁, Ej * Cg * clockStep g k / ρ * D k w) e.law := h1.add h2
    rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul,
      integral_finsetSum _ fun k _ => (hDi k).const_mul _, integral_const, smul_eq_mul, hDE]
    simp only [integral_const_mul, hDE]
    ring
  have hT0 : 0 ≤ T := (rsc_time_nonneg g j).trans hjT
  have hf₀ := hF k₀ hk₀j
  have hA : ∑ k ∈ Finset.Ico k₀ k₁, Ej * Cg * clockStep g k / ρ * (V * e.energy (clockTime g k))
      ≤ Ej * Cg / ρ * (V * F) := by
    calc _ ≤ ∑ k ∈ Finset.Ico k₀ k₁, Ej * Cg / ρ * (V * F) * clockStep g k :=
          Finset.sum_le_sum fun k hk => by
            have hk' := Finset.mem_Ico.1 hk
            have h0 := rsc_step_nonneg g k
            have hc : 0 ≤ Ej * Cg / ρ * V * clockStep g k := by positivity
            have := mul_le_mul_of_nonneg_left (hF k (by omega)) hc
            calc _ = Ej * Cg / ρ * V * clockStep g k * e.energy (clockTime g k) := by ring
              _ ≤ _ := this
              _ = _ := by ring
      _ = Ej * Cg / ρ * (V * F) * (clockTime g k₁ - clockTime g k₀) := by
          rw [← hsum1, Finset.mul_sum]
      _ ≤ Ej * Cg / ρ * (V * F) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  rw [integral_prod f hfi]
  calc ∫ w, ∫ ω, f (w, ω) ∂P ∂e.law ≤ ∫ w, R w ∂e.law :=
        integral_mono_ae hfi.integral_prod_left hRi hwin
    _ = _ := hIR
    _ ≤ Ej * (V * ((1 + Cg) * F + K * h₀ * Lm) / ρ + V * (K * h₀ * T * Lm)) := by
        have h1' : Ej / ρ * (V * e.energy (clockTime g k₀)) ≤ Ej / ρ * (V * F) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf₀ hV0) (by positivity)
        have h3 : Ej * (V * S1 / ρ + V * S2) * Lm ≤
            Ej * (V * (K * h₀) / ρ + V * (K * h₀ * T)) * Lm := by
          gcongr
        calc _ ≤ Ej / ρ * (V * F) + Ej * Cg / ρ * (V * F) +
              Ej * (V * (K * h₀) / ρ + V * (K * h₀ * T)) * Lm := by linarith
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hEv (by positivity)

end Assembly3

/-- The weight of the unit window at distance `u = s − v` against the threshold ratio:
`e^{−C₅(u−1)₊} e^{Cu} X/r(v)² ≤ e^{λ+1+L} e^{−u} X/r(s)²` with `L = 2C₁ log 2`,
`λ = C + L ≤ C₅ − 1`, when `r(s)/r(v) ≤ 2^{C₁(1+u)}`. -/
private theorem rsc_ratio {Cg C₁ C₅ u rs rv X : ℝ} (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁)
    (hC₅ : Cg + 2 * C₁ * Real.log 2 + 1 ≤ C₅) (hrs : 0 < rs) (hrv : 0 < rv) (hX : 0 ≤ X)
    (hr : rs / rv ≤ (2 : ℝ) ^ (C₁ * (1 + u))) :
    Real.exp (-(C₅ * max (u - 1) 0)) * Real.exp (Cg * u) * (X / rv ^ 2) ≤
      Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) * Real.exp (-u) *
        (X / rs ^ 2) := by
  set L := 2 * C₁ * Real.log 2 with hL
  have hL0 : 0 ≤ L := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  have hsq : (rs / rv) ^ 2 ≤ Real.exp (L * (1 + u)) := by
    have h0 : 0 ≤ rs / rv := by positivity
    calc (rs / rv) ^ 2 ≤ ((2 : ℝ) ^ (C₁ * (1 + u))) ^ 2 := pow_le_pow_left₀ h0 hr 2
      _ = _ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), sq, ← Real.exp_add, hL]
        ring_nf
  have hw := rsc_wt_le (lam := Cg + L) (C₅ := C₅) (u := u) (by positivity) hC₅
  have hX' : X / rv ^ 2 = (rs / rv) ^ 2 * (X / rs ^ 2) := by
    field_simp
  rw [hX']
  have hXr : 0 ≤ X / rs ^ 2 := by positivity
  have hE : Real.exp (Cg * u) * Real.exp (L * (1 + u)) = Real.exp L * Real.exp ((Cg + L) * u) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc Real.exp (-(C₅ * max (u - 1) 0)) * Real.exp (Cg * u) * ((rs / rv) ^ 2 * (X / rs ^ 2))
      ≤ Real.exp (-(C₅ * max (u - 1) 0)) * Real.exp (Cg * u) *
          (Real.exp (L * (1 + u)) * (X / rs ^ 2)) := by gcongr
    _ = Real.exp L * (Real.exp (-(C₅ * max (u - 1) 0)) * Real.exp ((Cg + L) * u)) *
          (X / rs ^ 2) := by
        rw [← mul_assoc _ (Real.exp (L * (1 + u))), mul_assoc _ _ (Real.exp _), hE]; ring
    _ ≤ Real.exp L * Real.exp (Cg + L + 1 - u) * (X / rs ^ 2) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

section Assembly4

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

omit hν in
open scoped Classical in
/-- The aperture at node `j` on a hit of `e_i ≥ ρ` in a set of nodes is integrable. -/
private theorem rsc_ind_int (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ}
    (P : Measure (ClockSpace (Fin 1) n e.m)) [IsFiniteMeasure P] (W : Finset ℕ) (ρ : ℝ) (j : ℕ) :
    Integrable (fun ω : e.GridΩ n => ∑ i, (if ∃ k ∈ W, ρ ≤ e.physE (e.nodeS ω k) i then
        scatAlpha (e.nodeS ω j) i else 0)) (e.law.prod P) := by
  refine ⟨(Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ((rsc_node_meas e j).1 i)
      measurable_const).aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (C := Fintype.card (Site e.N) * scores_Fb e.N) ?_⟩
  · have : {ω : e.GridΩ n | ∃ k ∈ W, ρ ≤ e.physE (e.nodeS ω k) i} =
        ⋃ k ∈ W, {ω | ρ ≤ e.physE (e.nodeS ω k) i} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_le measurable_const ((rsc_node_meas e k).2.2.1 i)
  · filter_upwards [rsc_grid_nonneg e P] with ω hw
    have hb := fun i => rsc_exp_bounds e hw hτ0 hτ1 (clockRung ω.2 j) (clockY ω.2 j) i
    have h0 : ∀ i, 0 ≤ (if ∃ k ∈ W, ρ ≤ e.physE (e.nodeS ω k) i then
        scatAlpha (e.nodeS ω j) i else 0) := fun i => by
      split_ifs
      · exact (hb i).1
      · exact le_rfl
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => h0 i)]
    calc _ ≤ ∑ _i : Site e.N, scores_Fb e.N := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact (hb i).2.1
          · exact (hb i).1.trans (hb i).2.1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Assembly4

section Assembly5

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

open scoped Classical in
/-- The stopping argument of §54.5 [inw:48.5] summed over the unit windows:
`∫ Σ_i θ_i α_i ≤ V(2(2 + C)e^{λ+1+L} 𝔣/r(s_j)² + (T + 1)e^{CT} K h₀ T |law|)` when the
grid error per window `K h₀ |law|` is at most `𝔣`. -/
private theorem rsc_score_int (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgen : ∀ w : e.Ω, (∀ x, 0 ≤ e.str w x) →
      (∀ i A y, clockGen (fun _ => e.shift) (fun A y _ => scatAlpha (e.state w A y) i) A y 0 ≤
        Cg * scatAlpha (e.state w A y) i) ∧
      (∀ A y, ∑ i, max (clockGen (fun _ => e.shift)
        (fun A y _ => rowEn (scatW (e.state w A y)) (siteVec e.N) i) A y 0) 0 ≤
          Cg * ∑ i, rowEn (scatW (e.state w A y)) (siteVec e.N) i))
    {C₁ C₅ : ℝ} (hC₁ : 0 ≤ C₁) (hC₅ : Cg + 2 * C₁ * Real.log 2 + 1 ≤ C₅)
    {n : ℕ} (g : GridNodes n) {r : ℝ → ℝ} (hr0 : ∀ s, 0 < r s) (hmono : Monotone r)
    (hr : ∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) (j : ℕ)
    {F h₀ T : ℝ} (hF : ∀ k ≤ j, e.energy (clockTime g k) ≤ F)
    (hh : ∀ k < j, clockStep g k ≤ h₀) (hjT : clockTime g j ≤ T) (hF0 : 0 ≤ F) (hh0 : 0 ≤ h₀)
    (hKF : 3 * (e.m : ℝ) ^ 2 * scores_Fb e.N * h₀ * e.law.real Set.univ ≤ F) :
    ∫ ω, ∑ i, e.gridScore g C₅ r ω j i * scatAlpha (e.nodeS ω j) i
        ∂(e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) ≤
      (e.N : ℝ) ^ 2 * (2 * (2 + Cg) *
          Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) * F /
            r (clockTime g j) ^ 2 +
        (T + 1) * Real.exp (Cg * T) *
          (3 * (e.m : ℝ) ^ 2 * scores_Fb e.N * h₀ * T * e.law.real Set.univ)) := by
  set P := clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift with hP
  set K := 3 * (e.m : ℝ) ^ 2 * scores_Fb e.N with hK
  set Lm := e.law.real Set.univ with hLm
  set V := (e.N : ℝ) ^ 2 with hV
  set sj := clockTime g j with hsj
  set W : ℕ → Finset ℕ := fun v => (Finset.range (j + 1)).filter fun k => ⌊clockTime g k⌋₊ = v
    with hW
  set Ind : ℕ → e.GridΩ n → ℝ := fun v ω => ∑ i, (if ∃ k ∈ W v,
      r v ^ 2 ≤ e.physE (e.nodeS ω k) i then scatAlpha (e.nodeS ω j) i else 0) with hInd
  set wt : ℕ → ℝ := fun v => Real.exp (-(C₅ * max (sj - v - 1) 0)) with hwt
  have hL0 : 0 ≤ 2 * C₁ * Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  have hC₅0 : 0 ≤ C₅ := by linarith
  have hsj0 : 0 ≤ sj := rsc_time_nonneg g j
  have hT0 : 0 ≤ T := hsj0.trans hjT
  have hFb : 0 ≤ scores_Fb e.N := by
    unfold scores_Fb
    have : 0 ≤ ∑ x : Site e.N, ∑ z : Site e.N, ‖siteVec e.N x - siteVec e.N z‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => sq_nonneg _
    positivity
  have hK0 : 0 ≤ K := by positivity
  have hLm0 : 0 ≤ Lm := measureReal_nonneg
  have hV0 : 0 ≤ V := by positivity
  have hIi : ∀ v, Integrable (Ind v) (e.law.prod P) := fun v =>
    rsc_ind_int e hτ0 hτ1 P (W v) (r v ^ 2) j
  have hnn : ∀ ω : e.GridΩ n, 0 ≤ ∑ i, e.gridScore g C₅ r ω j i * scatAlpha (e.nodeS ω j) i :=
    fun ω => Finset.sum_nonneg fun i _ => mul_nonneg (by
      unfold Removal.gridScore; split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl) (rsc_alpha_nonneg _ _)
  -- the integrated bound on one window
  set Gv : ℕ → ℝ := fun v => Real.exp (Cg * (sj - v)) *
    (V * (2 + Cg) * F / r v ^ 2 + V * (K * h₀ * T * Lm)) with hGv
  have hIv : ∀ v ∈ Finset.range (⌊sj⌋₊ + 1), ∫ ω, Ind v ω ∂(e.law.prod P) ≤ Gv v := by
    intro v hv
    have hG0 : 0 ≤ Gv v := by
      have := hr0 (v : ℝ); positivity
    by_cases hne : (W v).Nonempty
    · obtain ⟨hle, hmax, hvmin, hlt, hiff⟩ := rsc_window_icc g j v hne
      have hInd' : Ind v = fun ω => ∑ i, (if ∃ k ∈ Finset.Icc ((W v).min' hne) ((W v).max' hne),
          r v ^ 2 ≤ e.physE (e.nodeS ω k) i then scatAlpha (e.nodeS ω j) i else 0) := by
        funext ω
        refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
        exact exists_congr fun k => and_congr_left fun _ => hiff k
      rw [hInd']
      have hb := rsc_int_window e hτ0 hτ1 hCg hgen g (pow_pos (hr0 v) 2) hle hmax
        (F := F) (h₀ := h₀) (T := T) (v := v) hF hh hjT hvmin hlt.le hF0 hh0
      refine hb.trans ?_
      simp only [hGv]
      have hrv := hr0 (v : ℝ)
      refine mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right ?_
        (by positivity)) _) (Real.exp_pos _).le
      calc V * ((1 + Cg) * F + K * h₀ * Lm) ≤ V * ((1 + Cg) * F + F) :=
            mul_le_mul_of_nonneg_left (by linarith) hV0
        _ = V * (2 + Cg) * F := by ring
    · have h0 : Ind v = fun _ => 0 := by
        funext ω
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.not_nonempty_iff_eq_empty.1 hne]
        simp
      rw [h0, integral_zero]
      exact hG0
  -- the weights against the threshold ratio
  have hterm : ∀ v ∈ Finset.range (⌊sj⌋₊ + 1), wt v * Gv v ≤
      V * (2 + Cg) * F * Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) /
          r sj ^ 2 * Real.exp (-(sj - v)) + Real.exp (Cg * T) * (V * (K * h₀ * T * Lm)) := by
    intro v hv
    have hvs : (v : ℝ) ≤ sj :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hv))).trans (Nat.floor_le hsj0)
    have hrat := rsc_ratio (u := sj - v) (X := V * (2 + Cg) * F) hCg hC₁ hC₅ (hr0 sj)
      (hr0 v) (by positivity) (by
        have := hr v sj (Nat.cast_nonneg v) hvs
        rwa [show C₁ * (1 + sj - v) = C₁ * (1 + (sj - v)) by ring] at this)
    have hwt1 : wt v ≤ 1 := by
      simp only [hwt]; rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    have he : Real.exp (Cg * (sj - v)) ≤ Real.exp (Cg * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) v]) hCg)
    have hE : 0 ≤ V * (K * h₀ * T * Lm) := by positivity
    have h2 : wt v * Real.exp (Cg * (sj - v)) * (V * (K * h₀ * T * Lm)) ≤
        Real.exp (Cg * T) * (V * (K * h₀ * T * Lm)) := by
      have : wt v * Real.exp (Cg * (sj - v)) ≤ Real.exp (Cg * T) :=
        calc _ ≤ 1 * Real.exp (Cg * (sj - v)) :=
              mul_le_mul_of_nonneg_right hwt1 (Real.exp_pos _).le
          _ ≤ _ := by rw [one_mul]; exact he
      exact mul_le_mul_of_nonneg_right this hE
    have h1 : wt v * Real.exp (Cg * (sj - v)) * (V * (2 + Cg) * F / r v ^ 2) ≤
        V * (2 + Cg) * F * Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) /
          r sj ^ 2 * Real.exp (-(sj - v)) := by
      refine hrat.trans (le_of_eq ?_)
      ring
    calc wt v * Gv v = wt v * Real.exp (Cg * (sj - v)) * (V * (2 + Cg) * F / r v ^ 2) +
          wt v * Real.exp (Cg * (sj - v)) * (V * (K * h₀ * T * Lm)) := by
          simp only [hGv]; ring
      _ ≤ _ := add_le_add h1 h2
  have hpt : ∀ ω : e.GridΩ n, ∑ i, e.gridScore g C₅ r ω j i * scatAlpha (e.nodeS ω j) i ≤
      ∑ v ∈ Finset.range (⌊sj⌋₊ + 1), wt v * Ind v ω := fun ω =>
    rsc_score_le e g hC₅0 hr0 hmono ω j
  have hcard : ((Finset.range (⌊sj⌋₊ + 1)).card : ℝ) ≤ T + 1 := by
    rw [Finset.card_range]; push_cast; linarith [Nat.floor_le hsj0]
  have hgeo := rsc_geom hsj0
  calc ∫ ω, ∑ i, e.gridScore g C₅ r ω j i * scatAlpha (e.nodeS ω j) i ∂(e.law.prod P)
      ≤ ∫ ω, ∑ v ∈ Finset.range (⌊sj⌋₊ + 1), wt v * Ind v ω ∂(e.law.prod P) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
          (integrable_finsetSum _ fun v _ => (hIi v).const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = ∑ v ∈ Finset.range (⌊sj⌋₊ + 1), wt v * ∫ ω, Ind v ω ∂(e.law.prod P) := by
        rw [integral_finsetSum _ fun v _ => (hIi v).const_mul _]
        exact Finset.sum_congr rfl fun v _ => integral_const_mul _ _
    _ ≤ ∑ v ∈ Finset.range (⌊sj⌋₊ + 1), wt v * Gv v :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hIv v hv) (Real.exp_pos _).le
    _ ≤ ∑ v ∈ Finset.range (⌊sj⌋₊ + 1),
          (V * (2 + Cg) * F * Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) /
            r sj ^ 2 * Real.exp (-(sj - v)) + Real.exp (Cg * T) * (V * (K * h₀ * T * Lm))) :=
        Finset.sum_le_sum hterm
    _ = V * (2 + Cg) * F * Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) /
            r sj ^ 2 * (∑ v ∈ Finset.range (⌊sj⌋₊ + 1), Real.exp (-(sj - v))) +
          ((Finset.range (⌊sj⌋₊ + 1)).card : ℝ) *
            (Real.exp (Cg * T) * (V * (K * h₀ * T * Lm))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ V * (2 + Cg) * F * Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) /
            r sj ^ 2 * 2 + (T + 1) * (Real.exp (Cg * T) * (V * (K * h₀ * T * Lm))) := by
        have hr2 := hr0 sj
        gcongr
    _ = _ := by ring

end Assembly5

section Assembly6

variable (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]

/-- If the mean energy vanishes at the nodes up to `j`, there is almost surely no visit of
`e_i ≥ r²` up to node `j`, and the scored aperture vanishes. -/
private theorem rsc_zero_case (hτ0 : 0 < e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ} (g : GridNodes n)
    (C₅ : ℝ) {r : ℝ → ℝ} (hr0 : ∀ s, 0 < r s) (j : ℕ)
    (hE : ∀ k ≤ j, e.energy (clockTime g k) ≤ 0) :
    ∫ ω, ∑ i, e.gridScore g C₅ r ω j i * scatAlpha (e.nodeS ω j) i
        ∂(e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) = 0 := by
  set P := clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift with hP
  have hz : ∀ k ≤ j, ∀ᵐ ω ∂(e.law.prod P), transEnergy (e.nodeS ω k) = 0 := by
    intro k hk
    obtain ⟨hint, -, hval⟩ := rsc_energy_node e hτ0 hτ1 g k
    have hnn : 0 ≤ᵐ[e.law.prod P] fun ω : e.GridΩ n => transEnergy (e.nodeS ω k) := by
      filter_upwards [rsc_grid_nonneg e P] with ω hw
      exact (rsc_trans_bound e hw hτ0 hτ1 (clockRung ω.2 k) (clockY ω.2 k)).1
    have h0 : ∫ ω, transEnergy (e.nodeS ω k) ∂(e.law.prod P) = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
      have h1 : ∫ ω, transEnergy (e.nodeS ω k) ∂(e.law.prod P) =
          (e.N : ℝ) ^ 2 * e.energy (clockTime g k) := by
        rw [← hval]; exact integral_prod _ hint
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hE k hk)
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
  have hall : ∀ᵐ ω ∂(e.law.prod P), ∀ k, k ≤ j → transEnergy (e.nodeS ω k) = 0 := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k ≤ j
    · filter_upwards [hz k hk] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hk
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hall, rsc_grid_nonneg e P] with ω hω hw
  refine Finset.sum_eq_zero fun i _ => ?_
  have hno : ¬ ∃ k ≤ j, r (clockTime g k) ^ 2 ≤ e.physE (e.nodeS ω k) i := by
    rintro ⟨k, hk, hle⟩
    have hb := fun i => rsc_exp_bounds e hw hτ0 hτ1 (clockRung ω.2 k) (clockY ω.2 k) i
    have hsum : ∑ i, rowEn (scatW (e.nodeS ω k)) (siteVec e.N) i = 0 := by
      rw [← rsc_trans_eq]; exact hω k hk
    have hri : rowEn (scatW (e.nodeS ω k)) (siteVec e.N) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hb i).2.2.1).1 hsum i (Finset.mem_univ _)
    have : e.physE (e.nodeS ω k) i = 0 := by
      unfold Removal.physE; rw [hri, zero_div]
    rw [this] at hle
    have := pow_pos (hr0 (clockTime g k)) 2
    linarith
  unfold Removal.gridScore
  simp only [hno, ite_false, zero_mul]

end Assembly6

/-! ### The aperture carried by the scores -/

/-- The aperture carried by the scores. -/
theorem score_aperture {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C₅₀ C : ℝ, 0 < C ∧ ∀ C₅ : ℝ, C₅₀ ≤ C₅ → ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig →
    0 < Astar → ∀ T : ℝ, 0 < T →
    0 < τ → τ < 1 → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ e' : Removal, e'.IsRegular → e'.χ = χ → e'.N = N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp →
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ r : ℝ → ℝ, (∀ s, 0 < r s) → Monotone r →
      (∀ v s, 0 ≤ v → v ≤ s → r s / r v ≤ (2 : ℝ) ^ (C₁ * (1 + s - v))) → ∀ j : ℕ, j ≤ ng →
        ((e'.N : ℝ) ^ 2)⁻¹ * ∫ ω, ∑ i, e'.gridScore gr C₅ r ω j i *
            scatAlpha (e'.nodeS ω j) i ∂e'.gridLaw hν gr ≤
          C * e'.fsup T / r (clockTime gr j) ^ 2 + η := by
  obtain ⟨c₀, Cμ, hc₀, hCμ, hmom⟩ := angular_moments hχ
  set Cg := 8 * Cμ + 17 with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  set L := 2 * C₁ * Real.log 2 with hL
  refine ⟨Cg + L + 1, 2 * (2 + Cg) * Real.exp (Cg + L + 1 + L), by positivity, ?_⟩
  intro C₅ hC₅ N _ sig Astar τ hsig hAstar T hT hτ0 hτ1 η hη
  refine ⟨⌈32 / τ⌉₊ + ⌈1 / (c₀ * (Astar / sig))⌉₊ + 1,
    fun e he hχe hNe hsige hAe hτe hn => ?_⟩
  subst hχe hNe hsige hAe hτe
  have : e.IsRegular := he
  have hncp : 0 < e.ncp := by omega
  have hncpR : (0 : ℝ) < e.ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) hncpR
  have hΛ : 0 < e.Astar / e.sig := div_pos hAstar hsig
  have hν : IsProbabilityMeasure e.shift := e.shift_isProb hχ
  -- the angular moments of the fresh shifts
  have hratio : copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₀ := by
    rw [div_le_iff₀ hΛ]
    have h1 : 1 / (c₀ * (e.Astar / e.sig)) ≤ e.ncp := by
      have := Nat.le_ceil (1 / (c₀ * (e.Astar / e.sig)))
      have h2 : (⌈1 / (c₀ * (e.Astar / e.sig))⌉₊ : ℝ) ≤ e.ncp := by
        exact_mod_cast (by omega : _ ≤ e.ncp)
      linarith
    have hcΛ : 0 < c₀ * (e.Astar / e.sig) := mul_pos hc₀ hΛ
    rw [div_le_iff₀ hcΛ] at h1
    unfold copyBeta
    rw [div_le_iff₀ hncpR]
    nlinarith
  have hmom' : ∀ b : ℂ, ‖b‖ < 1 → ‖closeMean e.shift (copyBeta e.τ e.ncp) b‖ ≤ Cμ ∧
      ∫ y, ‖closeGamma b (closePhase (copyBeta e.τ e.ncp) y)‖ ^ 2 ∂e.shift ≤
        2 / closeAperture b := by
    intro b hb
    obtain ⟨-, h1, h2, -⟩ := hmom _ _ hβ hΛ hratio b hb
    exact ⟨h1, h2⟩
  -- the copy probabilities are small
  have hp : ∀ (A : Finset (Site e.N × Fin e.ncp)) i, copyP e.τ A i ≤ 1 / 32 := by
    intro A i
    refine (copyP_le hτ0 hτ1.le hncp A i).trans ?_
    have h1 : 32 / e.τ ≤ e.ncp := by
      have := Nat.le_ceil (32 / e.τ)
      have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ e.ncp := by exact_mod_cast (by omega : _ ≤ e.ncp)
      linarith
    rw [div_le_iff₀ hτ0] at h1
    exact one_div_le_one_div_of_le (by norm_num) h1
  -- the generator bounds along the experiment
  have hgen : ∀ w : e.Ω, (∀ x, 0 ≤ e.str w x) →
      (∀ i A y, clockGen (fun _ => e.shift) (fun A y _ => scatAlpha (e.state w A y) i) A y 0 ≤
        Cg * scatAlpha (e.state w A y) i) ∧
      (∀ A y, ∑ i, max (clockGen (fun _ => e.shift)
        (fun A y _ => rowEn (scatW (e.state w A y)) (siteVec e.N) i) A y 0) 0 ≤
          Cg * ∑ i, rowEn (scatW (e.state w A y)) (siteVec e.N) i) := by
    intro w hw
    have key := fun (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) =>
      rsc_gen_all (N := e.N) (ncp := e.ncp) (F := EuclideanSpace ℝ (Fin 4))
        (Removal.IsRegular.symm (e := e) w) hw hτ0 hτ1 hncp (A := e.closed A) (hp _) (E := e.E)
        e.shift hCμ.le hmom' (y ∘ e.lab) (siteVec e.N)
    refine ⟨fun i A y => ?_, fun A y => ?_⟩
    · have hr := rsc_gen_relabel e e.shift
        (fun A' y' => scatAlpha (physCopyState (e.ham w) (e.str w) e.τ A' y' e.E) i) A y 0
      exact hr.le.trans ((key A y).1 i)
    · have hr := fun i => rsc_gen_relabel e e.shift
        (fun A' y' => rowEn (scatW (physCopyState (e.ham w) (e.str w) e.τ A' y' e.E))
          (siteVec e.N) i) A y 0
      refine le_trans (le_of_eq ?_) (key A y).2
      exact Finset.sum_congr rfl fun i _ => congrArg (fun t => max t 0) (hr i)
  have hfs := rsc_fsup e hτ0 hτ1.le hT.le
  set 𝔣 := e.fsup T with h𝔣
  have hgl : ∀ (ng : ℕ) (gr : GridNodes ng), e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := fun _ _ => rfl
  by_cases hf : 𝔣 = 0
  · refine ⟨hν, 1, one_pos, fun ng gr hfit r hr0 hmono hr j hj => ?_⟩
    have hsjT : clockTime gr j ≤ T := hfit.2 ▸ rsc_time_mono gr hj
    rw [hgl, rsc_zero_case e hτ0 hτ1.le gr C₅ hr0 j fun k hk =>
      hf ▸ hfs.2 _ ⟨rsc_time_nonneg gr k, (rsc_time_mono gr hk).trans hsjT⟩, mul_zero, hf,
      mul_zero, zero_div, zero_add]
    exact hη.le
  · have hf0 : 0 < 𝔣 := lt_of_le_of_ne hfs.1 (Ne.symm hf)
    set K := 3 * (e.m : ℝ) ^ 2 * scores_Fb e.N with hK
    set Lm := e.law.real Set.univ with hLm
    have hFb : 0 ≤ scores_Fb e.N := by
      unfold scores_Fb
      have : 0 ≤ ∑ x : Site e.N, ∑ z : Site e.N, ‖siteVec e.N x - siteVec e.N z‖ ^ 2 :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => sq_nonneg _
      positivity
    have hK0 : 0 ≤ K := by positivity
    have hLm0 : 0 ≤ Lm := measureReal_nonneg
    set B := K * (Lm + 1) * (T + 1) ^ 2 * Real.exp (Cg * T) + 1 with hB
    have hB0 : 0 < B := by positivity
    set h₀ := min 𝔣 η / B with hh₀
    have hh0 : 0 < h₀ := div_pos (lt_min hf0 hη) hB0
    have hBh : B * h₀ = min 𝔣 η := by rw [hh₀]; field_simp
    have hexp1 : 1 ≤ Real.exp (Cg * T) := Real.one_le_exp (by positivity)
    have hKLm : K * Lm ≤ B := by
      have h1 : Lm ≤ (Lm + 1) * (T + 1) ^ 2 * Real.exp (Cg * T) := by
        have : 1 ≤ (T + 1) ^ 2 * Real.exp (Cg * T) := by
          have : 1 ≤ (T + 1) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have := mul_le_mul_of_nonneg_left h1 hK0
      rw [hB]; nlinarith
    have hKF : K * h₀ * Lm ≤ 𝔣 := by
      calc K * h₀ * Lm = K * Lm * h₀ := by ring
        _ ≤ B * h₀ := mul_le_mul_of_nonneg_right hKLm hh0.le
        _ ≤ 𝔣 := hBh ▸ min_le_left _ _
    have herr : (T + 1) * Real.exp (Cg * T) * (K * h₀ * T * Lm) ≤ η := by
      have h1 : T * Lm ≤ (Lm + 1) * (T + 1) := by nlinarith
      have h2 : (T + 1) * Real.exp (Cg * T) * (K * T * Lm) ≤ B := by
        have := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ T + 1)
            (Real.exp_pos (Cg * T)).le) hK0)
        rw [hB]; nlinarith
      calc (T + 1) * Real.exp (Cg * T) * (K * h₀ * T * Lm) =
            (T + 1) * Real.exp (Cg * T) * (K * T * Lm) * h₀ := by ring
        _ ≤ B * h₀ := mul_le_mul_of_nonneg_right h2 hh0.le
        _ ≤ η := hBh ▸ min_le_right _ _
    refine ⟨hν, h₀, hh0, fun ng gr hfit r hr0 hmono hr j hj => ?_⟩
    have hsjT : clockTime gr j ≤ T := hfit.2 ▸ rsc_time_mono gr hj
    have hF : ∀ k ≤ j, e.energy (clockTime gr k) ≤ 𝔣 := fun k hk =>
      hfs.2 _ ⟨rsc_time_nonneg gr k, (rsc_time_mono gr hk).trans hsjT⟩
    have hh : ∀ k < j, clockStep gr k ≤ h₀ := fun k hk => hfit.1 k (by omega)
    have hmain := rsc_score_int e hτ0 hτ1.le hCg0 hgen hC₁.le (C₅ := C₅) hC₅ gr hr0 hmono hr
      j hF hh hsjT hf0.le hh0.le hKF
    rw [hgl]
    have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
      have : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e.N)
      positivity
    calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, ∑ i, e.gridScore gr C₅ r ω j i * scatAlpha (e.nodeS ω j) i
          ∂(e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift))
        ≤ ((e.N : ℝ) ^ 2)⁻¹ * ((e.N : ℝ) ^ 2 * (2 * (2 + Cg) *
          Real.exp (Cg + 2 * C₁ * Real.log 2 + 1 + 2 * C₁ * Real.log 2) * 𝔣 /
            r (clockTime gr j) ^ 2 + (T + 1) * Real.exp (Cg * T) * (K * h₀ * T * Lm))) :=
          mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hN.le)
      _ = 2 * (2 + Cg) * Real.exp (Cg + L + 1 + L) * 𝔣 / r (clockTime gr j) ^ 2 +
            (T + 1) * Real.exp (Cg * T) * (K * h₀ * T * Lm) := by
          rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
      _ ≤ _ := by linarith

end AndersonEdge
