module

public import Anderson2D.Profiles.ClipEntry

/-!
# The generator of the clipped entropy, (43.29)

The generator of the clipped entropy functional with frozen weights at a fixed state and centre,
with the feed terms and their integrated bound, (43.29).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section TriangleCopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Rows

variable {W : ι → ι → ℝ}

omit [DecidableEq ι] in
private theorem cgx_t_alpha_nonneg (hW : ∀ i k, 0 ≤ W i k) (i : ι) : 0 ≤ wAlpha W i :=
  Finset.sum_nonneg fun k _ => hW i k

omit [DecidableEq ι] in
private theorem cgx_t_q_nonneg (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : 0 ≤ wQ W i k :=
  div_nonneg (hW i k) (mul_nonneg (cgx_t_alpha_nonneg hW i) (cgx_t_alpha_nonneg hW k))

omit [DecidableEq ι] in
private theorem cgx_t_h_le_one (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : wH W i k ≤ 1 := by
  have h0 := cgx_t_q_nonneg hW i k
  unfold wH; rw [div_le_one (by linarith)]; linarith

end Rows

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Unitarity preserves the squared `ℓ²` norm of a vector. -/
private theorem cgx_t_unitary_norm {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (a : ι → ℂ) :
    ∑ k, ‖(S *ᵥ a) k‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  have hSS : star S * S = 1 := Matrix.mem_unitaryGroup_iff'.1 hS
  have key : ∀ z : ι → ℂ, ((∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := fun z => by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul']; simp
  apply Complex.ofReal_injective
  rw [key, key]; simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  have : (star S : Matrix ι ι ℂ) = Sᴴ := rfl
  rw [← this, hSS, vecMul_one]

/-- `‖(S − 1) a‖² ≤ 4 ‖a‖²` for unitary `S`, i.e. `‖B‖ ≤ 2` of §41.1.5 [step:SH3]. -/
private theorem cgx_t_B_bound {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (a : ι → ℂ) :
    ∑ k, ‖((S - 1) *ᵥ a) k‖ ^ 2 ≤ 4 * ∑ j, ‖a j‖ ^ 2 := by
  have e : ∀ k, ((S - 1) *ᵥ a) k = (S *ᵥ a) k - a k := fun k => by
    simp [Matrix.sub_mulVec]
  have h : ∀ k, ‖((S - 1) *ᵥ a) k‖ ^ 2 ≤ 2 * ‖(S *ᵥ a) k‖ ^ 2 + 2 * ‖a k‖ ^ 2 := fun k => by
    rw [e]
    have h3 := norm_sub_le ((S *ᵥ a) k) (a k)
    nlinarith [sq_nonneg (‖(S *ᵥ a) k‖ - ‖a k‖), norm_nonneg ((S *ᵥ a) k - a k),
      norm_nonneg ((S *ᵥ a) k), norm_nonneg (a k)]
  calc ∑ k, ‖((S - 1) *ᵥ a) k‖ ^ 2 ≤ ∑ k, (2 * ‖(S *ᵥ a) k‖ ^ 2 + 2 * ‖a k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => h k
    _ = 2 * (∑ k, ‖(S *ᵥ a) k‖ ^ 2) + 2 * (∑ k, ‖a k‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ j, ‖a j‖ ^ 2 := by rw [cgx_t_unitary_norm hS]; ring

/-- The commutator bound of §41.1.5 [step:SH3]: for a symmetric `B` with `‖B a‖² ≤ 4 ‖a‖²`,
`Σ_ik (x_i − x_k)² |(B diag(δ) B)_ik|² ≤ 16 Σ_j |δ_j|² Σ_k |B_jk|² (x_j − x_k)²`. -/
private theorem cgx_t_core (B : Matrix ι ι ℂ)
    (hB : ∀ a : ι → ℂ, ∑ k, ‖(B *ᵥ a) k‖ ^ 2 ≤ 4 * ∑ j, ‖a j‖ ^ 2)
    (hsym : ∀ i j, B i j = B j i) (δ : ι → ℂ) (x : ι → ℝ) :
    ∑ i, ∑ k, (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2 ≤
      16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
  -- entries of `B diag(δ) B`
  have hU : ∀ i k, (B * Matrix.diagonal δ * B) i k = ∑ j, B i j * δ j * B j k := fun i k => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
  set P : ι → ι → ℂ := fun i k => ∑ j, ((x i - x j : ℝ) : ℂ) * B i j * δ j * B j k with hP
  set Q : ι → ι → ℂ := fun i k => ∑ j, B i j * δ j * ((x j - x k : ℝ) : ℂ) * B j k with hQ
  have hPQ : ∀ i k, (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2 ≤
      2 * ‖P i k‖ ^ 2 + 2 * ‖Q i k‖ ^ 2 := fun i k => by
    have h1 : ((x i - x k : ℝ) : ℂ) * (B * Matrix.diagonal δ * B) i k = P i k + Q i k := by
      rw [hU, Finset.mul_sum, hP, hQ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have h2 : (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2 =
        ‖P i k + Q i k‖ ^ 2 := by
      rw [← h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h2]
    have h3 := norm_add_le (P i k) (Q i k)
    have h4 : 0 ≤ ‖P i k + Q i k‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖P i k‖ - ‖Q i k‖), norm_nonneg (P i k), norm_nonneg (Q i k)]
  -- first part
  have hPsum : ∀ i, ∑ k, ‖P i k‖ ^ 2 ≤
      4 * ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2) := fun i => by
    set a : ι → ℂ := fun j => ((x i - x j : ℝ) : ℂ) * B i j * δ j with ha
    have e : ∀ k, P i k = (B *ᵥ a) k := fun k => by
      simp only [hP, Matrix.mulVec, dotProduct, ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j k]; ring
    simp_rw [e]
    refine (hB a).trans ?_
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs]; ring
  have hQsum : ∀ k, ∑ i, ‖Q i k‖ ^ 2 ≤
      4 * ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2) := fun k => by
    set b : ι → ℂ := fun j => δ j * ((x j - x k : ℝ) : ℂ) * B j k with hb
    have e : ∀ i, Q i k = (B *ᵥ b) i := fun i => by
      simp only [hQ, Matrix.mulVec, dotProduct, hb]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [e]
    refine (hB b).trans ?_
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs]; ring
  have hsym' : ∀ i j, ‖B i j‖ = ‖B j i‖ := fun i j => by rw [hsym i j]
  calc ∑ i, ∑ k, (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2
      ≤ ∑ i, ∑ k, (2 * ‖P i k‖ ^ 2 + 2 * ‖Q i k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hPQ i k
    _ = 2 * (∑ i, ∑ k, ‖P i k‖ ^ 2) + 2 * (∑ k, ∑ i, ‖Q i k‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i k => ‖Q i k‖ ^ 2)]
    _ ≤ 2 * (4 * ∑ i, ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2)) +
        2 * (4 * ∑ k, ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2)) := by
        have h1 : ∑ i, ∑ k, ‖P i k‖ ^ 2 ≤
            4 * ∑ i, ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hPsum i
        have h2 : ∑ k, ∑ i, ‖Q i k‖ ^ 2 ≤
            4 * ∑ k, ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hQsum k
        linarith
    _ = 16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
        have h1 : ∑ i, ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2) =
            ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsym' i j]; ring
        have h2 : ∑ k, ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2) =
            ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
        rw [h1, h2]; ring

omit [Fintype ι] [DecidableEq ι] in
/-- Real coordinates of vector data: `|X_i − X_k|² = Σ_c (x^c_i − x^c_k)²`. -/
private theorem cgx_t_coords [Finite ι] (X : ι → F) :
    ∃ (n : ℕ) (x : Fin n → ι → ℝ), ∀ i k, ‖X i - X k‖ ^ 2 = ∑ c, (x c i - x c k) ^ 2 := by
  let E : Submodule ℝ F := Submodule.span ℝ (Set.range X)
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
  let b := stdOrthonormalBasis ℝ E
  have hX : ∀ i, X i ∈ E := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℝ E, fun c i => inner ℝ (b c : F) (X i), fun i k => ?_⟩
  have h := b.sum_sq_norm_inner_right (⟨X i - X k, E.sub_mem (hX i) (hX k)⟩ : E)
  rw [← Submodule.norm_coe] at h
  simp only [Submodule.coe_inner, Real.norm_eq_abs, sq_abs, inner_sub_right] at h
  exact h.symm

/-- §41.1.5 with the constant `16(|C₀| + 1)`: with `U₀ = B[ωμ]B`,
`Σ_ik r_ik² |(U₀)_ik|² ≤ 16(|C₀| + 1) Σ_j ω_j |μ_j| d_j` for `0 ≤ ω ≤ 1`, `|μ| ≤ C₀`. -/
private theorem cgx_t_signed (C₀ : ℝ) (S : Matrix ι ι ℂ) (hS : S ∈ unitaryGroup ι ℂ)
    (hsym : Sᵀ = S) (ω : ι → ℝ) (μ : ι → ℂ) (hω : ∀ j, 0 ≤ ω j ∧ ω j ≤ 1)
    (hμ : ∀ j, ‖μ j‖ ≤ C₀) (X : ι → F) :
    ∑ i, ∑ k, ‖X i - X k‖ ^ 2 *
        ‖((S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)) i k‖ ^ 2 ≤
      16 * (|C₀| + 1) * ∑ j, ω j * ‖μ j‖ * rowEn (scatW S) X j := by
  set δ : ι → ℂ := fun j => (ω j : ℂ) * μ j with hδ
  have hBt : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, hsym, Matrix.transpose_one]
  have hBsym : ∀ i j, (S - 1) i j = (S - 1) j i := fun i j => by
    have := congrFun (congrFun hBt j) i; simpa using this
  have hscal : ∀ x : ι → ℝ, ∑ i, ∑ k, (x i - x k) ^ 2 *
      ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2 ≤
        16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖(S - 1) j k‖ ^ 2 * (x j - x k) ^ 2 :=
    fun x => cgx_t_core (S - 1) (cgx_t_B_bound hS) hBsym δ x
  obtain ⟨n, x, hx⟩ := cgx_t_coords X
  have hrow : ∀ j, ∑ c, ∑ k, ‖(S - 1) j k‖ ^ 2 * (x c j - x c k) ^ 2 =
      rowEn (scatW S) X j := fun j => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← hx j k]; rfl
  have hδ2 : ∀ j, ‖δ j‖ ^ 2 ≤ (|C₀| + 1) * (ω j * ‖μ j‖) := fun j => by
    have h0 := hω j
    have hm := hμ j
    have hm0 : 0 ≤ ‖μ j‖ := norm_nonneg _
    have e : ‖δ j‖ ^ 2 = ω j ^ 2 * ‖μ j‖ ^ 2 := by
      simp only [hδ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0.1]
      ring
    rw [e]
    have h1 : ‖μ j‖ ≤ |C₀| + 1 := by linarith [le_abs_self C₀]
    have h2 : ω j ^ 2 ≤ ω j := by nlinarith [h0.1, h0.2]
    have h3 : ‖μ j‖ ^ 2 ≤ (|C₀| + 1) * ‖μ j‖ := by nlinarith
    calc ω j ^ 2 * ‖μ j‖ ^ 2 ≤ ω j * ((|C₀| + 1) * ‖μ j‖) :=
          mul_le_mul h2 h3 (sq_nonneg _) h0.1
      _ = (|C₀| + 1) * (ω j * ‖μ j‖) := by ring
  have hd0 : ∀ j, 0 ≤ rowEn (scatW S) X j := fun j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ∑ i, ∑ k, ‖X i - X k‖ ^ 2 *
          ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2
      = ∑ c, ∑ i, ∑ k, (x c i - x c k) ^ 2 *
          ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2 := by
        simp_rw [hx, Finset.sum_mul]
        calc _ = ∑ i, ∑ c, ∑ k, (x c i - x c k) ^ 2 *
              ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ ≤ ∑ c, 16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖(S - 1) j k‖ ^ 2 * (x c j - x c k) ^ 2 :=
        Finset.sum_le_sum fun c _ => hscal (x c)
    _ = 16 * ∑ j, ‖δ j‖ ^ 2 * rowEn (scatW S) X j := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hrow j]
    _ ≤ 16 * ∑ j, (|C₀| + 1) * (ω j * ‖μ j‖) * rowEn (scatW S) X j := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ2 j) (hd0 j)
    _ = 16 * (|C₀| + 1) * ∑ j, ω j * ‖μ j‖ * rowEn (scatW S) X j := by
        rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

end TriangleCopy

/-! ### Entries of a symmetric unitary matrix -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem cgx_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

private theorem cgx_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => cgx_W_nonneg S i k

private theorem cgx_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun k => scatW S i k) (fun k _ => cgx_W_nonneg S i k)
    (Finset.mem_univ k)

private theorem cgx_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (cgx_W_nonneg S i k) (cgx_alpha_nonneg S i)

private theorem cgx_Q_nonneg (S : Matrix ι ι ℂ) (j i k : ι) :
    0 ≤ scatAlpha S j * scatP S j i * scatP S j k :=
  mul_nonneg (mul_nonneg (cgx_alpha_nonneg S j) (cgx_P_nonneg S j i)) (cgx_P_nonneg S j k)

/-- `α_j P_ji = W_ji`, also when `α_j = 0`. -/
private theorem cgx_alphaP (S : Matrix ι ι ℂ) (j i : ι) :
    scatAlpha S j * scatP S j i = scatW S j i := by
  by_cases h : scatAlpha S j = 0
  · have : scatW S j i = 0 := le_antisymm (h ▸ cgx_W_le_alpha S j i) (cgx_W_nonneg S j i)
    rw [h, this, zero_mul]
  · unfold scatP; field_simp

/-- `Σ_k P_jk = 1` when `α_j ≠ 0`. -/
private theorem cgx_sumP (S : Matrix ι ι ℂ) {j : ι} (h : scatAlpha S j ≠ 0) :
    ∑ k, scatP S j k = 1 := by
  unfold scatP; rw [← Finset.sum_div]; exact div_self h

/-- A vanishing `α_j` kills the row `j` of `B`. -/
private theorem cgx_row_zero {S : Matrix ι ι ℂ} {j : ι} (h : scatAlpha S j = 0) (k : ι) :
    (S - 1) j k = 0 := by
  have h1 := cgx_W_le_alpha S j k
  have h0 := cgx_W_nonneg S j k
  have h2 : scatW S j k = 0 := by linarith
  unfold scatW at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

omit [Fintype ι] in
/-- `B` is symmetric for symmetric `S`. -/
private theorem cgx_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) i k = (S - 1) k i := by
  have hBt : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, hsym, Matrix.transpose_one]
  have := congrFun (congrFun hBt k) i; simpa using this

omit [Fintype ι] in
private theorem cgx_W_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW; rw [cgx_B_symm hsym i k]

/-- `‖B_ik‖ ≤ 2` for unitary `S`. -/
private theorem cgx_B_le_two {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    ‖(S - 1) i k‖ ≤ 2 := by
  classical
  have h1 := entry_norm_bound_of_unitary hS i k
  rw [Matrix.sub_apply]
  have h2 : ‖(1 : Matrix ι ι ℂ) i k‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  linarith [norm_sub_le (S i k) ((1 : Matrix ι ι ℂ) i k)]

/-- `W_ik ≤ 4` for unitary `S`. -/
private theorem cgx_W_le_four {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    scatW S i k ≤ 4 := by
  unfold scatW; have := cgx_B_le_two hS i k
  have := norm_nonneg ((S - 1) i k); nlinarith

private theorem cgx_q_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k :=
  div_nonneg (cgx_W_nonneg S i k) (mul_nonneg (cgx_alpha_nonneg S i) (cgx_alpha_nonneg S k))

private theorem cgx_h_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wH (scatW S) i k :=
  div_nonneg (cgx_q_nonneg S i k) (by linarith [cgx_q_nonneg S i k])

private theorem cgx_h_le_one (S : Matrix ι ι ℂ) (i k : ι) : wH (scatW S) i k ≤ 1 :=
  cgx_t_h_le_one (cgx_W_nonneg S) i k

/-- `ϖ = 1 − |b₀|² = p σ_row` for unitary `S`. -/
private theorem cgx_aperture {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (p : ℝ) (j : ι) :
    closeAperture (closeB0 S p j) = p * closeRowSigma S p j := by
  have hα := scatAlpha_eq hS j
  unfold closeAperture closeB0 closeRowSigma scatW
  rw [hα, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

/-- `(1 − p) α_j ≤ σ_row ≤ α_j` for `p ≥ 0`. -/
private theorem cgx_sigma_bounds (S : Matrix ι ι ℂ) {p : ℝ} (hp0 : 0 ≤ p) (j : ι) :
    (1 - p) * scatAlpha S j ≤ closeRowSigma S p j ∧ closeRowSigma S p j ≤ scatAlpha S j := by
  have h1 := cgx_W_le_alpha S j j
  have h0 := cgx_W_nonneg S j j
  unfold closeRowSigma
  constructor <;> nlinarith [mul_nonneg hp0 h0, mul_nonneg hp0 (sub_nonneg.2 h1)]

omit [Fintype ι] in
/-- With row and column `j` of `B` zero the closure at `j` changes nothing: `B' = B`. -/
private theorem cgx_closeNew_zero {S : Matrix ι ι ℂ} {j : ι} (hr : ∀ k, (S - 1) j k = 0)
    (hc : ∀ k, (S - 1) k j = 0) (p : ℝ) (z : ℂ) : closeNew S p j z = S - 1 := by
  ext k l; unfold closeNew closeAggregate; rw [hr l, mul_zero, add_zero]
  by_cases hk : k = j
  · subst hk; rw [hr l]; simp
  · by_cases hl : l = j
    · subst hl; rw [hc k]; simp
    · simp [hk, hl]

end Entries
/-! ### The closure identity (37.4) for `τ ≥ 0` -/

section Closing

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- Closing the copy `(i, k₀)` leaves `n_x` unchanged at every `x ≠ i`. -/
private theorem cgx_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount; congr 1; ext k; simp [h]

omit [NeZero N] in
/-- Closing the open copy `(i, k₀)` lowers `n_i` by one. -/
private theorem cgx_openCount_self {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) : openCount (insert (i, k₀) A) i + 1 = openCount A i := by
  unfold openCount
  have h : (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ insert (i, k₀) A) =
      (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Prod.mk.injEq, true_and]
    tauto
  rw [h]; exact Finset.card_erase_add_one (by simpa using ha)

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem cgx_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  unfold copyT; rw [cgx_openCount_of_ne k₀ h]

omit [NeZero N] in
/-- `t_i` drops by `β` at the closure of the open copy `(i, k₀)`. -/
private theorem cgx_copyT_self {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) :
    copyT τ (insert (i, k₀) A) i = copyT τ A i - copyBeta τ ncp := by
  unfold copyT
  have h : (openCount A i : ℝ) = (openCount (insert (i, k₀) A) i : ℝ) + 1 := by
    exact_mod_cast (cgx_openCount_self ha).symm
  rw [h]; ring

omit [NeZero N] in
/-- The shift sum at `x` gains the term `σ_i y_{(i,k₀)}` exactly at `x = i`. -/
private theorem cgx_shift_insert {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (x : Site N) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if x = i then σ i * y (i, k₀) else 0 := by
  have hk : ∀ k : Fin ncp, (if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if k = k₀ then (if x = i then σ x * y (x, k) else 0) else 0 := fun k => by
    by_cases hx : x = i
    · subst hx
      by_cases hkk : k = k₀
      · subst hkk
        simp [ha]
      · simp [hkk]
    · simp [hx]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx]

omit [NeZero N] in
/-- The argument after the closure of `(i, k₀)` is the argument before it plus `w e_i e_iᵀ`,
`w = σ_i y + iσ_iβ`: the removal of the strength `σ_iβ` and the shift at `i`
(Section 37.2.1, below (37.4)). -/
private theorem cgx_scatArg_insert {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 =
      scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 +
        ((σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I) •
          Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0) := by
  ext x x'
  by_cases hxx : x = x'
  · subst hxx
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      cgx_shift_insert (σ := σ) ha y x]
    by_cases hx : x = i
    · subst hx
      rw [cgx_copyT_self ha]; simp only [ite_true]; push_cast; ring
    · rw [cgx_copyT_of_ne k₀ hx]
      simp only [hx, ite_false]; push_cast; ring
  · simp [scatArg, physHam, hxx]

/-- The entries of `S − I = 2i U G U`. -/
private theorem cgx_scatMatrix_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    (scatMatrix H a E 0 - 1) k l = 2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) *
      scatResolvent H a E 0 k l * ((Real.sqrt (a l) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- The entries of `S = I + 2i U G U`. -/
private theorem cgx_scatMatrix_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    scatMatrix H a E 0 k l = (1 : Matrix (Site N) (Site N) ℂ) k l +
      2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) * scatResolvent H a E 0 k l *
        ((Real.sqrt (a l) : ℝ) : ℂ) := by
  rw [← cgx_scatMatrix_sub_one, Matrix.sub_apply]; ring

/-- The phase identity below (37.4), `1 − (1 + 2ib_0G_ii)z = −2ib_0(1 + wG_ii)/(y_0 − ib_0)`
in units of `σ_i`, and the resulting form `γ = iw/(2b_0(1 + wG_ii))` of `γ = z/(1 − bz)`. -/
private theorem cgx_gamma (s β y g : ℂ) (hy : y - β * Complex.I ≠ 0)
    (hd : 1 - (y + β * Complex.I) / (y - β * Complex.I) * (1 + 2 * Complex.I * (s * β) * g) ≠ 0) :
    1 + (s * y + s * β * Complex.I) * g ≠ 0 ∧
      4 * (s * β) * closeGamma (1 + 2 * Complex.I * (s * β) * g)
          ((y + β * Complex.I) / (y - β * Complex.I)) * (1 + (s * y + s * β * Complex.I) * g) =
        2 * Complex.I * (s * y + s * β * Complex.I) := by
  have hz : (y + β * Complex.I) / (y - β * Complex.I) * (y - β * Complex.I) =
      y + β * Complex.I := div_mul_cancel₀ _ hy
  have hkey : (1 - (y + β * Complex.I) / (y - β * Complex.I) *
      (1 + 2 * Complex.I * (s * β) * g)) * (y - β * Complex.I) =
      -2 * Complex.I * β * (1 + (s * y + s * β * Complex.I) * g) := by
    linear_combination (-(1 + 2 * Complex.I * (s * β) * g)) * hz
  have hw : 1 + (s * y + s * β * Complex.I) * g ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hkey; exact mul_ne_zero hd hy hkey
  refine ⟨hw, ?_⟩
  have hd' : 1 - (1 + 2 * Complex.I * (s * β) * g) * ((y + β * Complex.I) / (y - β * Complex.I))
      ≠ 0 := by rwa [mul_comm]
  unfold closeGamma
  set z := (y + β * Complex.I) / (y - β * Complex.I) with hzdef
  set D := 1 - (1 + 2 * Complex.I * (s * β) * g) * z with hDdef
  set W := 1 + (s * y + s * β * Complex.I) * g with hWdef
  have hDK : D * (y - β * Complex.I) = -2 * Complex.I * β * W := by
    rw [← hkey, hDdef]; ring
  have hγK : z / D * (-2 * Complex.I * β * W) = y + β * Complex.I := by
    rw [← hDK, ← mul_assoc, div_mul_cancel₀ _ hd', hz]
  linear_combination (2 * Complex.I * s) * hγK + (4 * s * β * (z / D) * W) * Complex.I_mul_I

/-- The physical identity of (37.4) for `τ ≥ 0`: removing strength `σ_iβ` and adding the shift
`σ_i y` is the aggregate update with `p = p_i` and `γ = z/(1 − bz)`. -/
private theorem cgx_insert {H : Matrix (Site N) (Site N) ℝ}
    {σ : Site N → ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hβ : 0 < copyBeta τ ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (hσi : 0 < σ i)
    (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (E : ℝ)
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det)
    (hd : 1 - closePhase (copyBeta τ ncp) (y (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i) ≠ 0) :
    IsUnit (scatArg (physHam H σ (insert (i, k₀) A) y)
        (physAbsorb σ τ (insert (i, k₀) A)) E 0).det ∧
      physCopyState H σ τ (insert (i, k₀) A) y E =
        1 + closeAggregate (physCopyState H σ τ A y E) (copyP τ A i) i
          (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i)
            (closePhase (copyBeta τ ncp) (y (i, k₀)))) := by
  have ht : 0 < copyT τ A i := by
    have hn : (1 : ℝ) ≤ openCount A i := by
      have := cgx_openCount_self ha
      exact_mod_cast (by omega : 1 ≤ openCount A i)
    unfold copyT; nlinarith
  -- the strengths before and after the closure
  have hai : 0 < physAbsorb σ τ A i := mul_pos hσi ht
  have hpa : copyP τ A i * physAbsorb σ τ A i = σ i * copyBeta τ ncp := by
    unfold copyP physAbsorb; field_simp
  have ha'i : physAbsorb σ τ (insert (i, k₀) A) i = physAbsorb σ τ A i * (1 - copyP τ A i) := by
    unfold physAbsorb copyP; rw [cgx_copyT_self ha]; field_simp
  have hsq : ∀ k, Real.sqrt (physAbsorb σ τ (insert (i, k₀) A) k) =
      (if k = i then Real.sqrt (1 - copyP τ A i) else 1) * Real.sqrt (physAbsorb σ τ A k) := by
    intro k
    by_cases hk : k = i
    · subst hk
      rw [ha'i, Real.sqrt_mul hai.le, mul_comm]; simp
    · simp only [hk, ite_false, one_mul]
      unfold physAbsorb; rw [cgx_copyT_of_ne k₀ hk]
  have hu : ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)
      = (physAbsorb σ τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hai.le]
  have hpa' : (copyP τ A i : ℂ) * (physAbsorb σ τ A i : ℂ) = (σ i : ℂ) * (copyBeta τ ncp : ℂ) := by
    exact_mod_cast hpa
  -- the resolvent before the closure
  set M := scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 with hMdef
  set G := M⁻¹ with hGdef
  have hMG : M * G = 1 := Matrix.mul_nonsing_inv M hinv
  set g := G i i with hgdef
  have hB : ∀ k l, (physCopyState H σ τ A y E - 1) k l = 2 * Complex.I *
      ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) * G k l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) := fun k l => by
    rw [physCopyState, cgx_scatMatrix_sub_one, scatResolvent_eq]
  have hb : 1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i =
      1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g := by
    rw [hB]
    linear_combination (2 * Complex.I * g * (copyP τ A i : ℂ)) * hu + (2 * Complex.I * g) * hpa'
  have hy : ((y (i, k₀) : ℝ) : ℂ) - (copyBeta τ ncp : ℂ) * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [hb] at hd ⊢
  obtain ⟨hw, hγ⟩ := cgx_gamma (σ i : ℂ) (copyBeta τ ncp : ℂ) (y (i, k₀) : ℂ) g hy hd
  -- the resolvent after the closure, by the rank-one formula
  set w : ℂ := (σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I
    with hwdef
  set c : ℂ := w / (1 + w * g) with hcdef
  set P : Matrix (Site N) (Site N) ℂ := Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)
    with hPdef
  have hPG : ∀ X : Matrix (Site N) (Site N) ℂ, ∀ k l, (P * X) k l = if k = i then X k l else 0 := by
    intro X k l
    rw [hPdef, Matrix.diagonal_mul]
    split_ifs <;> simp
  have hGPG : ∀ k l, (G * (P * G)) k l = G k i * G i l := fun k l => by
    rw [Matrix.mul_apply]; simp only [hPG, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  have hPGPG : P * (G * (P * G)) = g • (P * G) := by
    ext k l; rw [hPG, hGPG, Matrix.smul_apply, hPG, smul_eq_mul]
    split_ifs with hk
    · subst hk; rfl
    · simp
  have hc : w - c - w * c * g = 0 := by
    rw [hcdef]; field_simp; ring
  set G' := G - c • (G * (P * G)) with hG'def
  have hM'G' : scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 *
      G' = 1 := by
    rw [cgx_scatArg_insert ha y E, ← hMdef, ← hwdef, ← hPdef, hG'def]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc M G (P * G), hMG, Matrix.one_mul, hPGPG]
    calc _ = 1 + (w - c - w * c * g) • (P * G) := by module
      _ = 1 := by rw [hc, zero_smul, add_zero]
  have hres : scatResolvent (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A))
      E 0 = G' := by
    rw [scatResolvent_eq]; exact Matrix.inv_eq_right_inv hM'G'
  have hG' : ∀ k l, G' k l = G k l - c * G k i * G i l := fun k l => by
    rw [hG'def, Matrix.sub_apply, Matrix.smul_apply, hGPG, smul_eq_mul]
    ring
  refine ⟨Matrix.isUnit_det_of_right_inverse hM'G', ?_⟩
  -- the entries of the state after the closure
  set γ := closeGamma (1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g)
    (closePhase (copyBeta τ ncp) (y (i, k₀))) with hγdef
  have hcγ : 2 * Complex.I * c = 4 * (copyP τ A i : ℂ) * γ *
      (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) *
        ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)) := by
    refine mul_right_cancel₀ hw ?_
    rw [hu, hcdef, mul_div_assoc', div_mul_cancel₀ _ hw]
    have h1 : 4 * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * γ * (1 + w * g) = 2 * Complex.I * w := hγ
    linear_combination (-1 : ℂ) * h1 + (-(4 * γ * (1 + w * g))) * hpa'
  ext k l
  rw [physCopyState, cgx_scatMatrix_apply, hres, hG', Matrix.add_apply]
  simp only [closeAggregate]
  rw [hB, hB, hB, hsq k, hsq l, Complex.ofReal_mul, Complex.ofReal_mul]
  generalize ((if k = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = Ek
  generalize ((if l = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = El
  generalize ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) = uk at hcγ ⊢
  linear_combination (-(Ek * El * uk * G k i * G i l * ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ)))
      * hcγ + (-(4 * (copyP τ A i : ℂ) * γ * Ek * El * uk * G k i * G i l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) *
        (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ))))
      * Complex.I_mul_I

end Closing
/-! ### Singular arguments and decoupled sites under a closure -/

section Singular

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The torus Hamiltonian after closures is symmetric (§37.2.1). -/
private theorem cgx_physHam_symm (v σ' : Site N → ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (physHam (torusHam N v) σ' A y)ᵀ = physHam (torusHam N v) σ' A y := by
  have hhop : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  simp only [physHam, torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

/-- A singular argument gives `S = 1`. -/
private theorem cgx_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]; exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- A kernel vector `φ` of a singular argument with real symmetric `H` and `a ≥ 0` has
`a_x |φ_x|² = 0` at every site (the imaginary part of `⟨φ, Mφ⟩`). -/
private theorem cgx_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ φ : Site N → ℂ, φ ≠ 0 ∧ scatArg H a E 0 *ᵥ φ = 0 ∧ ∀ x, a x * ‖φ x‖ ^ 2 = 0 := by
  have hdet : (scatArg H a E 0).det = 0 := by
    by_contra hne; exact h (isUnit_iff_ne_zero.2 hne)
  obtain ⟨φ, hφ, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨φ, hφ, hM, ?_⟩
  have hMeq : scatArg H a E 0 = H.map (fun t => (t : ℂ)) -
      Matrix.diagonal (fun x => (E : ℂ) + Complex.I * (a x : ℂ)) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [scatArg]; ring
    · simp [scatArg, hxy]
  rw [hMeq, Matrix.sub_mulVec, sub_eq_zero] at hM
  set T : ℂ := ∑ x, ∑ y, (H x y : ℂ) * (starRingEnd ℂ (φ x) * φ y) with hT
  have hTr : starRingEnd ℂ T = T := by
    simp only [hT, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have : H v u = H u v := by
      have := congrFun (congrFun hH u) v; simpa using this
    rw [this]; ring
  have hTim : T.im = 0 := Complex.conj_eq_iff_im.1 hTr
  have hsum : T = ∑ x, ((E : ℂ) + Complex.I * (a x : ℂ)) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hT]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := congrFun hM x
    rw [Matrix.mulVec_diagonal] at hx
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hx
    have e1 : ∑ y, (H x y : ℂ) * (starRingEnd ℂ (φ x) * φ y) =
        starRingEnd ℂ (φ x) * ∑ y, (H x y : ℂ) * φ y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [e1, hx, Complex.ofReal_pow, ← Complex.conj_mul']; ring
  have him : ∑ x, a x * ‖φ x‖ ^ 2 = 0 := by
    have h1 := congrArg Complex.im hsum
    rw [hTim, Complex.im_sum] at h1; rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; simp
  intro x
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)).1 him x
    (Finset.mem_univ x)

omit [NeZero N] in
/-- The shifts of the open copies do not enter `Ĥ`. -/
private theorem cgx_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    (A : Finset (Site N × Fin ncp)) {y y' : Site N × Fin ncp → ℝ} (h : ∀ l ∈ A, y l = y' l) :
    physHam H σ A y = physHam H σ A y' := by
  unfold physHam; congr 1; congr 1; funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h _ hk]
  · rfl

/-- A closure at a site of zero strength changes neither `Ĥ` nor the absorption. -/
private theorem cgx_close_decoupled {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (hσ : σ i = 0) (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) y E = physCopyState H σ τ A y E := by
  have h1 : physHam H σ (insert (i, k₀) A) y = physHam H σ A y := by
    unfold physHam; congr 1; congr 1; funext x; rw [cgx_shift_insert ha y x]
    split_ifs with hx
    · subst hx; rw [hσ]; simp
    · simp
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x; unfold physAbsorb
    by_cases hx : x = i
    · subst hx; rw [hσ]; simp
    · rw [cgx_copyT_of_ne k₀ hx]
  unfold physCopyState; rw [h1, h2]

/-- A singular argument stays singular after the closure of an open copy at a site with
`t_i > 0`, for real symmetric `Ĥ` and nonnegative strengths. -/
private theorem cgx_singular_insert {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (E : ℝ) (hH : (physHam H σ A y)ᵀ = physHam H σ A y)
    (hσ : ∀ x, 0 ≤ σ x) (hT : ∀ x, 0 ≤ copyT τ A x) (hti : 0 < copyT τ A i)
    (h : ¬ IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ (insert (i, k₀) A) y)
      (physAbsorb σ τ (insert (i, k₀) A)) E 0).det := by
  obtain ⟨φ, hφ, hM, ha0⟩ := cgx_kernel (a := physAbsorb σ τ A) hH
    (fun x => mul_nonneg (hσ x) (hT x)) E h
  have hci : (σ i : ℂ) * φ i = 0 := by
    have h1 := ha0 i
    unfold physAbsorb at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [h3]; simp
      · exact absurd h3 hti.ne'
    · have : φ i = 0 := by
        have := (pow_eq_zero_iff two_ne_zero).1 h2
        exact norm_eq_zero.1 this
      rw [this, mul_zero]
  rw [cgx_scatArg_insert ha y E]
  intro hu
  have hdet : (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 +
      ((σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I) •
        Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨φ, hφ, ?_⟩
    rw [Matrix.add_mulVec, hM, zero_add, Matrix.smul_mulVec]; funext x
    rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, Pi.zero_apply]
    split_ifs with hx
    · subst hx
      linear_combination ((y (x, k₀) : ℂ) + (copyBeta τ ncp : ℂ) * Complex.I) * hci
    · simp
  rw [hdet] at hu; exact not_isUnit_zero hu

end Singular

/-! ### One closure of the experiment (37.4) -/

section ExperimentClosure

/-- The closed labels of `A ∪ {a}`. -/
private theorem cgx_closed_insert (e : Experiment) (A : Finset (Fin e.m)) (a : Fin e.m) :
    e.closed (insert a A) = insert (e.lab.symm a) (e.closed A) := by
  unfold Experiment.closed; rw [Finset.map_insert]; rfl

/-- A label is closed iff its clock index is in `A`. -/
private theorem cgx_mem_closed (e : Experiment) (A : Finset (Fin e.m)) (l : e.Lab) :
    l ∈ e.closed A ↔ e.lab l ∈ A := by
  unfold Experiment.closed; rw [Finset.mem_map_equiv]; simp

/-- `t_x ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem cgx_copyT_nonneg {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (x : ι) : 0 ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- `closePhase β y ≠ 1` for `β > 0`. -/
private theorem cgx_phase_ne_one {β : ℝ} (hβ : 0 < β) (y : ℝ) : closePhase β y ≠ 1 := by
  unfold closePhase
  have hne : ((y : ℂ) - β * Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [Ne, div_eq_one_iff_eq hne]
  intro h
  have := congrArg Complex.im h; simp at this; linarith

/-- (37.4) at the open copy `a` with shift `z`, in every case: the state after the closure is
`1 + B'` with `B'` the aggregate update at `x = a.1`, `p = p_x`, phase `closePhase β z`. On a
singular argument both states are `1`; at a site of zero strength or zero row nothing changes. -/
private theorem cgx_state_close (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hβ : 0 < copyBeta e.τ e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    {A : Finset (Fin e.m)} (y : Fin e.m → ℝ) {a : Fin e.m} (ha : a ∉ A)
    (hp0 : 0 < copyP e.τ (e.closed A) (e.lab.symm a).1)
    (hp1 : copyP e.τ (e.closed A) (e.lab.symm a).1 < 1) (z : ℝ) :
    e.state w (insert a A) (Function.update y a z) =
      1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) (e.lab.symm a).1) (e.lab.symm a).1
        (closePhase (copyBeta e.τ e.ncp) z) := by
  set l := e.lab.symm a with hl
  set x := l.1 with hx
  have hlA : (x, l.2) ∉ e.closed A := by
    rw [cgx_mem_closed, hl, Equiv.apply_symm_apply]; exact ha
  set yy : e.Lab → ℝ := Function.update y a z ∘ e.lab with hyy
  have hyyl : yy (x, l.2) = z := by
    change Function.update y a z (e.lab (x, l.2)) = z
    rw [show (x, l.2) = l from rfl, hl, Equiv.apply_symm_apply, Function.update_self]
  have hold : e.state w A y = physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) yy e.cc.E := by
    unfold Experiment.state physCopyState
    rw [cgx_physHam_congr _ _ _ (y := y ∘ e.lab) (y' := yy)]
    intro l' hl'
    have hne : e.lab l' ≠ a := by
      intro h; rw [cgx_mem_closed, h] at hl'; exact ha hl'
    simp [hyy, Function.update_of_ne hne]
  have hnew : e.state w (insert a A) (Function.update y a z) =
      physCopyState (torusHam e.N w.1) w.2 e.τ (insert (x, l.2) (e.closed A)) yy e.cc.E := by
    unfold Experiment.state; rw [cgx_closed_insert]
  have hT := cgx_copyT_nonneg hτ0 hτ1 (e.closed A)
  have htx : 0 < copyT e.τ (e.closed A) x := by
    have hn : (1 : ℝ) ≤ openCount (e.closed A) x := by
      have := cgx_openCount_self hlA
      exact_mod_cast (by omega : 1 ≤ openCount (e.closed A) x)
    unfold copyT; nlinarith
  have hHs := cgx_physHam_symm (ncp := e.ncp) w.1 w.2 (e.closed A) yy
  rw [hnew, hold]
  set S := physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) yy e.cc.E with hSdef
  set p := copyP e.τ (e.closed A) x with hp
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) yy)
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det
  · -- the state before the closure is a symmetric unitary
    have hSu : S ∈ unitaryGroup (Site e.N) ℂ := by
      have := (Experiment.state_unitary e hτ0 hτ1 hw A y).1
      rwa [hold] at this
    rcases (hw x).eq_or_lt with hσ | hσ
    · -- zero strength: nothing changes, and row and column `x` of `B` vanish
      rw [cgx_close_decoupled hlA hσ.symm]
      have hax : physAbsorb w.2 e.τ (e.closed A) x = 0 := by
        unfold physAbsorb; rw [← hσ, zero_mul]
      have hr : ∀ k, (S - 1) x k = 0 := fun k => by
        rw [hSdef, physCopyState, cgx_scatMatrix_sub_one, hax]; simp
      have hc : ∀ k, (S - 1) k x = 0 := fun k => by
        rw [hSdef, physCopyState, cgx_scatMatrix_sub_one, hax]; simp
      rw [cgx_closeNew_zero hr hc]; abel
    · have hd : 1 - closePhase (copyBeta e.τ e.ncp) (yy (x, l.2)) *
          (1 + (copyP e.τ (e.closed A) x : ℂ) * (S - 1) x x) ≠ 0 := by
        rw [hyyl]
        have hap := cgx_aperture hSu p x
        obtain ⟨hs1, -⟩ := cgx_sigma_bounds S hp0.le x
        have hα0 := cgx_alpha_nonneg S x
        by_cases hα : scatAlpha S x = 0
        · have hB : (S - 1) x x = 0 := cgx_row_zero hα x
          rw [hB, mul_zero, add_zero, mul_one, sub_ne_zero]
          exact (cgx_phase_ne_one hβ z).symm
        · have hσr : 0 < closeRowSigma S p x := by
            have : 0 < (1 - p) * scatAlpha S x :=
              mul_pos (by linarith) (lt_of_le_of_ne hα0 (Ne.symm hα))
            linarith
          have hb : ‖closeB0 S p x‖ < 1 := by
            have h1 : 0 < closeAperture (closeB0 S p x) := by rw [hap]; positivity
            unfold closeAperture at h1
            nlinarith [norm_nonneg (closeB0 S p x)]
          intro h0
          have h2 : closePhase (copyBeta e.τ e.ncp) z * closeB0 S p x = 1 := by
            rw [sub_eq_zero] at h0; exact h0.symm
          have h3 := congrArg norm h2
          rw [norm_mul, norm_closePhase hβ, one_mul, norm_one] at h3
          linarith
      obtain ⟨-, hS'⟩ := cgx_insert hτ0 hβ hσ hlA yy e.cc.E hinv hd
      rw [hS', hyyl]; rfl
  · -- singular: both states are `1`, and `B = 0`
    have hS1 : S = 1 := cgx_scat_singular _ _ _ hinv
    have hnew1 := cgx_scat_singular _ _ _ (cgx_singular_insert hlA yy e.cc.E hHs hw hT htx hinv)
    change scatMatrix _ _ _ 0 = _; rw [hnew1]
    have hB : ∀ k k', (S - 1) k k' = 0 := fun k k' => by rw [hS1]; simp
    rw [cgx_closeNew_zero (fun k => hB x k) (fun k => hB k x), hS1, sub_self, add_zero]

end ExperimentClosure

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_ik α_j P_ji P_jk F_i = Σ_i W_ji F_i`. -/
private theorem cgx_sum_PP_left (S : Matrix ι ι ℂ) (j : ι) (F : ι → ℝ) :
    ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * F i = ∑ i, scatW S j i * F i := by
  by_cases h : scatAlpha S j = 0
  · have hW : ∀ i, scatW S j i = 0 := fun i =>
      le_antisymm (h ▸ cgx_W_le_alpha S j i) (cgx_W_nonneg S j i)
    simp [h, hW]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∑ k, scatAlpha S j * scatP S j i * scatP S j k * F i =
        scatAlpha S j * scatP S j i * F i * ∑ k, scatP S j k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, cgx_sumP S h, mul_one, cgx_alphaP]

/-- `Σ_ik α_j P_ji P_jk G_k = Σ_k W_jk G_k`. -/
private theorem cgx_sum_PP_right (S : Matrix ι ι ℂ) (j : ι) (G : ι → ℝ) :
    ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * G k = ∑ k, scatW S j k * G k := by
  rw [Finset.sum_comm]; have := cgx_sum_PP_left S j G; rw [← this]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end Sums

/-! ### The integrated feeding terms: second line of (43.16) -/

section Second

variable {κ α : Type*} [Fintype κ] [MeasurableSpace α] {ρ : Measure α}

/-- Linearity of the integral for a double sum. -/
private theorem cgx_int2 (c : κ → κ → ℝ) (f : κ → κ → α → ℝ)
    (hf : ∀ i k, Integrable (f i k) ρ) :
    Integrable (fun y => ∑ i, ∑ k, c i k * f i k y) ρ ∧
      ∫ y, ∑ i, ∑ k, c i k * f i k y ∂ρ = ∑ i, ∑ k, c i k * ∫ y, f i k y ∂ρ := by
  have h1 : ∀ i, Integrable (fun y => ∑ k, c i k * f i k y) ρ := fun i =>
    integrable_finsetSum _ fun k _ => (hf i k).const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hf i k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- Linearity of the integral for a triple sum. -/
private theorem cgx_int3 (c : κ → κ → κ → ℝ) (f : κ → κ → κ → α → ℝ)
    (hf : ∀ j i k, Integrable (f j i k) ρ) :
    Integrable (fun y => ∑ j, ∑ i, ∑ k, c j i k * f j i k y) ρ ∧
      ∫ y, ∑ j, ∑ i, ∑ k, c j i k * f j i k y ∂ρ =
        ∑ j, ∑ i, ∑ k, c j i k * ∫ y, f j i k y ∂ρ := by
  have h1 : ∀ j, Integrable (fun y => ∑ i, ∑ k, c j i k * f j i k y) ρ ∧
      ∫ y, ∑ i, ∑ k, c j i k * f j i k y ∂ρ = ∑ i, ∑ k, c j i k * ∫ y, f j i k y ∂ρ :=
    fun j => cgx_int2 (c j) (f j) (hf j)
  refine ⟨integrable_finsetSum _ fun j _ => (h1 j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ => (h1 j).1]
  exact Finset.sum_congr rfl fun j _ => (h1 j).2

variable {N : ℕ}

/-- `r_ik² ≤ 2(r_ij² + r_jk²)`. -/
private theorem cgx_r_tri (X : Site N → EuclideanSpace ℝ (Fin 4)) (i j k : Site N) :
    ‖X i - X k‖ ^ 2 ≤ 2 * (‖X i - X j‖ ^ 2 + ‖X j - X k‖ ^ 2) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (X i) (X j) (X k)
  nlinarith [norm_nonneg (X i - X k), norm_nonneg (X i - X j), norm_nonneg (X j - X k),
    sq_nonneg (‖X i - X j‖ - ‖X j - X k‖)]

variable [NeZero N]

/-- The second line of (43.16) at a fixed state: `∫(M_v + J_v) ≤ (16(|C₀| + 1) + 5)𝒥`, from
`∫v_ik ≤ r_ik²` and §41.1.5. -/
private theorem cgx_second {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hsym : Sᵀ = S) (ω : Site N → ℝ) (μ : Site N → ℂ) (hω : ∀ j, 0 ≤ ω j ∧ ω j ≤ 1) {C₀ : ℝ}
    (hμ : ∀ j, ‖μ j‖ ≤ C₀) (v : ℝ × ℝ → Site N → Site N → ℝ)
    (hint : ∀ i k, Integrable (fun y => v y i k) (volume.restrict (torusBox N)))
    (hbd : ∀ i k, ∫ y in torusBox N, v y i k ≤ ‖siteVec N i - siteVec N k‖ ^ 2) :
    ∫ y in torusBox N, ((∑ i, ∑ k, v y i k *
          ‖((S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)) i k‖ ^ 2) +
        ∑ j, ω j * ‖μ j‖ * ((∑ k, scatW S j k * v y j k) +
          scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v y i k)) ≤
      (16 * (|C₀| + 1) + 5) * ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
  set X := siteVec N
  set U := (S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)
  set ρ' : Measure (ℝ × ℝ) := volume.restrict (torusBox N)
  obtain ⟨hi1, he1⟩ := cgx_int2 (fun i k => ‖U i k‖ ^ 2) (fun i k y => v y i k) hint
  obtain ⟨hi2, he2⟩ := cgx_int2 (fun j k => ω j * ‖μ j‖ * scatW S j k) (fun j k y => v y j k)
    hint
  obtain ⟨hi3, he3⟩ := cgx_int3
    (fun j i k => ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)))
    (fun j i k y => v y i k) (fun j => hint)
  have hpt : ∀ y, (∑ i, ∑ k, v y i k * ‖U i k‖ ^ 2) +
      ∑ j, ω j * ‖μ j‖ * ((∑ k, scatW S j k * v y j k) +
        scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v y i k) =
      (∑ i, ∑ k, ‖U i k‖ ^ 2 * v y i k) +
        ((∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * v y j k) +
          ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
            v y i k) := fun y => by
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hpt]
  change ∫ y, ((∑ i, ∑ k, ‖U i k‖ ^ 2 * v y i k) +
        ((∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * v y j k) +
          ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
            v y i k)) ∂ρ' ≤ _
  have hi23 : Integrable (fun y => (∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * v y j k) +
      ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
        v y i k) ρ' := hi2.add hi3
  rw [integral_add hi1 hi23, integral_add hi2 hi3, he1, he2, he3]
  -- bounds
  have hW0 := cgx_W_nonneg S
  have hμ0 : ∀ j, 0 ≤ ω j * ‖μ j‖ := fun j => mul_nonneg (hω j).1 (norm_nonneg _)
  have hrow : ∀ j, siteEnergy S j = ∑ k, scatW S j k * ‖X j - X k‖ ^ 2 := fun j => by
    rw [siteEnergy_eq_rowEn]; rfl
  have b1 : ∑ i, ∑ k, ‖U i k‖ ^ 2 * ∫ y, v y i k ∂ρ' ≤
      16 * (|C₀| + 1) * ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
    have hs := cgx_t_signed C₀ S hS hsym ω μ hω hμ X
    rw [show ∑ j, ω j * ‖μ j‖ * siteEnergy S j = ∑ j, ω j * ‖μ j‖ * rowEn (scatW S) X j from
      Finset.sum_congr rfl fun j _ => by rw [siteEnergy_eq_rowEn]]
    refine le_trans ?_ hs
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hbd i k) (sq_nonneg _)
  have b2 : ∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * ∫ y, v y j k ∂ρ' ≤
      ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hrow, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbd j k) (mul_nonneg (hμ0 j) (hW0 j k))
  have b3 : ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
      ∫ y, v y i k ∂ρ' ≤ 4 * ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hQ0 : ∀ i k, 0 ≤ scatAlpha S j * (scatP S j i * scatP S j k) := fun i k => by
      rw [← mul_assoc]; exact cgx_Q_nonneg S j i k
    calc ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
          ∫ y, v y i k ∂ρ'
        ≤ ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
            (2 * (‖X i - X j‖ ^ 2 + ‖X j - X k‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left ((hbd i k).trans (cgx_r_tri X i j k))
              (mul_nonneg (hμ0 j) (hQ0 i k))
      _ = 2 * (ω j * ‖μ j‖) * ((∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            ‖X i - X j‖ ^ 2) + ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            ‖X j - X k‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 4 * (ω j * ‖μ j‖ * siteEnergy S j) := by
          rw [cgx_sum_PP_left S j (fun i => ‖X i - X j‖ ^ 2),
            cgx_sum_PP_right S j (fun k => ‖X j - X k‖ ^ 2), hrow]
          have : ∑ i, scatW S j i * ‖X i - X j‖ ^ 2 = ∑ k, scatW S j k * ‖X j - X k‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
          rw [this]; ring
  have hd0 : ∀ j, 0 ≤ siteEnergy S j := fun j => by
    rw [hrow]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hW0 j k) (sq_nonneg _)
  have hJ0 : 0 ≤ ∑ j, ω j * ‖μ j‖ * siteEnergy S j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hμ0 j) (hd0 j)
  linarith

end Second


section RightWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|log a − log b| ≤ |a − b|/c` for `0 < c ≤ a, b`. -/
private theorem cgx_log_diff {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have key : ∀ x y : ℝ, c ≤ x → c ≤ y → y ≤ x → |Real.log x - Real.log y| ≤ |x - y| / c := by
    intro x y hx hy hyx
    have hy0 : 0 < y := hc.trans_le hy
    have hx0 : 0 < x := hy0.trans_le hyx
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy0 hyx)), abs_of_nonneg (by linarith),
      ← Real.log_div hx0.ne' hy0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    have h3 : (x - y) / y ≤ (x - y) / c := div_le_div_of_nonneg_left (by linarith) hc hy
    linarith
  rcases le_total b a with h | h
  · exact key a b ha hb h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key b a hb ha h

omit [DecidableEq ι] in
/-- A row average of `φ ∈ [0, 1]` with nonnegative weights lies in `[0, 1]`. -/
private theorem cgx_avg {X φ : ι → ℝ} (hX : ∀ l, 0 ≤ X l) (hφ0 : ∀ l, 0 ≤ φ l)
    (hφ1 : ∀ l, φ l ≤ 1) :
    0 ≤ (∑ l, X l * φ l) / ∑ l, X l ∧ (∑ l, X l * φ l) / ∑ l, X l ≤ 1 := by
  have hT : 0 ≤ ∑ l, X l := Finset.sum_nonneg fun l _ => hX l
  have hN : 0 ≤ ∑ l, X l * φ l := Finset.sum_nonneg fun l _ => mul_nonneg (hX l) (hφ0 l)
  have hNT : ∑ l, X l * φ l ≤ ∑ l, X l :=
    Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hX l) (hφ1 l)
  exact ⟨div_nonneg hN hT, div_le_one_of_le₀ hNT hT⟩

/-- The right weights of the row argument (§43.3.5): with `W_l = ν_l X_l`, the row
argument `u' = Σ_l (W_l/Σ W) φ_l` and `ũ = Σ_l X_l φ_l/Σ X`,
`W_k |log(ϑ + u') − log(ϑ + ũ)| ≤ (32/31)² p X_k (X_j/Σ X)(φ_j + ũ)/(ϑ + ũ)`. -/
private theorem cgx_rw {X φ : ι → ℝ} (hX : ∀ l, 0 ≤ X l) (hφ0 : ∀ l, 0 ≤ φ l)
    (hφ1 : ∀ l, φ l ≤ 1) {p ϑ : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 32) (hϑ : 0 < ϑ) (j k : ι) :
    closeNu p j k * X k * |Real.log (ϑ + ∑ l, closeNu p j l * X l /
        (∑ m, closeNu p j m * X m) * φ l) -
      Real.log (ϑ + (∑ l, X l * φ l) / ∑ l, X l)| ≤
    (32 / 31) ^ 2 * p * (X k * (X j / ∑ l, X l) *
      ((φ j + (∑ l, X l * φ l) / ∑ l, X l) / (ϑ + (∑ l, X l * φ l) / ∑ l, X l))) := by
  set T := ∑ l, X l with hTdef
  set Nn := ∑ l, X l * φ l with hNdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun l _ => hX l
  rcases hT0.eq_or_lt with hT | hT
  · have hz : ∀ l, X l = 0 := fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hX l).1 hT.symm l (Finset.mem_univ l)
    simp [hz]
  obtain ⟨hu0, hu1⟩ := cgx_avg hX hφ0 hφ1
  rw [← hTdef, ← hNdef] at hu0 hu1
  set ut := Nn / T with hut
  have hXj : X j ≤ T := Finset.single_le_sum (fun l _ => hX l) (Finset.mem_univ j)
  have hXφj : X j * φ j ≤ Nn :=
    Finset.single_le_sum (f := fun l => X l * φ l) (fun l _ => mul_nonneg (hX l) (hφ0 l))
      (Finset.mem_univ j)
  have hNt : Nn = ut * T := by rw [hut]; field_simp
  have hs : ∑ m, closeNu p j m * X m = T - p * X j := by
    simp only [closeNu, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hTdef]
  have hn : ∑ l, closeNu p j l * X l / (∑ m, closeNu p j m * X m) * φ l =
      (Nn - p * X j * φ j) / (T - p * X j) := by
    rw [hs, show ∑ l, closeNu p j l * X l / (T - p * X j) * φ l =
        (∑ l, closeNu p j l * X l * φ l) / (T - p * X j) from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring]
    congr 1
    simp only [closeNu, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← hNdef]
  rw [hn]
  have hXj0 := hX j
  have hs0 : (1 - p) * T ≤ T - p * X j := by nlinarith
  have hsp : 0 < T - p * X j := by nlinarith
  set u' := (Nn - p * X j * φ j) / (T - p * X j) with hu'
  have hu'lo : (1 - p) * ut ≤ u' := by
    rw [hu', le_div_iff₀ hsp]
    have h1 : ut * (T - p * X j) ≤ ut * T := mul_le_mul_of_nonneg_left (by nlinarith) hu0
    rw [← hNt] at h1
    nlinarith
  have hdiff : u' - ut = p * X j * (ut - φ j) / (T - p * X j) := by
    rw [hu', hNt]; field_simp; ring
  have hp1 : 0 < 1 - p := by linarith
  have hc : 0 < (1 - p) * (ϑ + ut) := by positivity
  have hL := cgx_log_diff hc (by nlinarith : (1 - p) * (ϑ + ut) ≤ ϑ + u')
    (by nlinarith : (1 - p) * (ϑ + ut) ≤ ϑ + ut)
  have habs : |ϑ + u' - (ϑ + ut)| ≤ p * X j * (ut + φ j) / (T - p * X j) := by
    rw [show ϑ + u' - (ϑ + ut) = u' - ut by ring, hdiff, abs_div, abs_of_pos hsp, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ p * X j)]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsp.le
    rw [abs_le]; constructor <;> linarith [hφ0 j]
  have hν : closeNu p j k ≤ 1 := by unfold closeNu; split_ifs <;> linarith
  have hν0 : 0 ≤ closeNu p j k := by unfold closeNu; split_ifs <;> linarith
  have h1 : |Real.log (ϑ + u') - Real.log (ϑ + ut)| ≤
      p * X j * (ut + φ j) / (T - p * X j) / ((1 - p) * (ϑ + ut)) :=
    hL.trans (div_le_div_of_nonneg_right habs hc.le)
  calc closeNu p j k * X k * |Real.log (ϑ + u') - Real.log (ϑ + ut)|
      ≤ X k * (p * X j * (ut + φ j) / (T - p * X j) / ((1 - p) * (ϑ + ut))) :=
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hX k) hν) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h1 (hX k))
    _ ≤ (32 / 31) ^ 2 * p * (X k * (X j / T) * ((φ j + ut) / (ϑ + ut))) := by
        rw [div_div]
        have e : (32 / 31) ^ 2 * p * (X k * (X j / T) * ((φ j + ut) / (ϑ + ut))) =
            X k * (p * X j * (ut + φ j) / ((31 / 32) ^ 2 * (T * (ϑ + ut)))) := by
          field_simp; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg hp0 hXj0) (add_nonneg hu0 (hφ0 j))) (by positivity) ?_) (hX k)
        have h2 : (31 / 32) * T ≤ T - p * X j := by nlinarith
        have h3 : (31 / 32) * (ϑ + ut) ≤ (1 - p) * (ϑ + ut) := by nlinarith
        calc (31 / 32) ^ 2 * (T * (ϑ + ut)) = ((31 / 32) * T) * ((31 / 32) * (ϑ + ut)) := by ring
          _ ≤ (T - p * X j) * ((1 - p) * (ϑ + ut)) :=
            mul_le_mul h2 h3 (by positivity) hsp.le

/-- `0 ≤ (φ + u)/(ϑ + u) ≤ 1/ϑ` for `φ ∈ [0, 1]`, `u ≥ 0` and `0 < ϑ ≤ 1`. -/
private theorem cgx_g_le {φ u ϑ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hu : 0 ≤ u) (hϑ : 0 < ϑ)
    (hϑ1 : ϑ ≤ 1) : 0 ≤ (φ + u) / (ϑ + u) ∧ (φ + u) / (ϑ + u) ≤ 1 / ϑ := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hϑ]; nlinarith

/-- `|(φ + u)/(ϑ + u) − (φ + v)/(ϑ + v)| ≤ |u − v|/ϑ²` for `φ, ϑ ∈ [0, 1]`, `u, v ≥ 0`. -/
private theorem cgx_g_lip {φ u v ϑ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    |(φ + u) / (ϑ + u) - (φ + v) / (ϑ + v)| ≤ |u - v| / ϑ ^ 2 := by
  have e : (φ + u) / (ϑ + u) - (φ + v) / (ϑ + v) = (ϑ - φ) * (u - v) / ((ϑ + u) * (ϑ + v)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (ϑ + u) * (ϑ + v))]
  have h1 : |ϑ - φ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h2 : ϑ ^ 2 ≤ (ϑ + u) * (ϑ + v) := by nlinarith
  calc |ϑ - φ| * |u - v| / ((ϑ + u) * (ϑ + v)) ≤ 1 * |u - v| / ((ϑ + u) * (ϑ + v)) := by
        gcongr
    _ ≤ |u - v| / ϑ ^ 2 := by
        rw [one_mul]; exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h2

/-- The Lipschitz bound of `x_k (x_j/T)(φ + N/T)/(ϑ + N/T)` in real form, for `0 < T_Y ≤ T_X`. -/
private theorem cgx_lip_real {xk xj yk yj TX TY NX NY D φ ϑ : ℝ} (hxj : 0 ≤ xj)
    (hxjT : xj ≤ TX) (hyk : 0 ≤ yk) (hykT : yk ≤ TY) (hyj : 0 ≤ yj) (hyjT : yj ≤ TY)
    (hTY : 0 < TY) (hTYX : TY ≤ TX) (hNX : 0 ≤ NX) (hNXT : NX ≤ TX) (hNY : 0 ≤ NY)
    (hk : |xk - yk| ≤ D) (hj : |xj - yj| ≤ D) (hT : |TX - TY| ≤ D) (hN : |NX - NY| ≤ D)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    |xk * (xj / TX) * ((φ + NX / TX) / (ϑ + NX / TX)) -
      yk * (yj / TY) * ((φ + NY / TY) / (ϑ + NY / TY))| ≤ 5 / ϑ ^ 2 * D := by
  have hTX : 0 < TX := hTY.trans_le hTYX
  have hD : 0 ≤ D := (abs_nonneg _).trans hk
  have huX0 : 0 ≤ NX / TX := div_nonneg hNX hTX.le
  have huX1 : NX / TX ≤ 1 := div_le_one_of_le₀ hNXT hTX.le
  have huY0 : 0 ≤ NY / TY := div_nonneg hNY hTY.le
  obtain ⟨hgX0, hgX1⟩ := cgx_g_le hφ0 hφ1 huX0 hϑ hϑ1
  have hgl := cgx_g_lip hφ0 hφ1 huX0 huY0 hϑ hϑ1
  set gX := (φ + NX / TX) / (ϑ + NX / TX)
  set gY := (φ + NY / TY) / (ϑ + NY / TY)
  have hykX : yk / TX ≤ 1 := div_le_one_of_le₀ (hykT.trans hTYX) hTX.le
  have hm : |xk * (xj / TX) - yk * (yj / TY)| ≤ 3 * D := by
    have e : xk * (xj / TX) - yk * (yj / TY) = (xk - yk) * (xj / TX) + (yk / TX) * (xj - yj) -
        (yk / TX) * (yj / TY) * (TX - TY) := by field_simp; ring
    rw [e]
    have a1 : |(xk - yk) * (xj / TX)| ≤ D := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hxj hTX.le)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ hxjT hTX.le)).trans hk
    have a2 : |(yk / TX) * (xj - yj)| ≤ D := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hyk hTX.le)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hykX).trans hj
    have a3 : |(yk / TX) * (yj / TY) * (TX - TY)| ≤ D := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ yk / TX * (yj / TY))]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hT
      exact (mul_le_mul hykX (div_le_one_of_le₀ hyjT hTY.le) (div_nonneg hyj hTY.le)
        zero_le_one).trans (by norm_num)
    calc |(xk - yk) * (xj / TX) + (yk / TX) * (xj - yj) - (yk / TX) * (yj / TY) * (TX - TY)|
        ≤ |(xk - yk) * (xj / TX) + (yk / TX) * (xj - yj)| +
            |(yk / TX) * (yj / TY) * (TX - TY)| := abs_sub _ _
      _ ≤ |(xk - yk) * (xj / TX)| + |(yk / TX) * (xj - yj)| +
            |(yk / TX) * (yj / TY) * (TX - TY)| := by gcongr; exact abs_add_le _ _
      _ ≤ 3 * D := by linarith
  have hu : |NX / TX - NY / TY| ≤ 2 * D / TY := by
    have e : NX / TX - NY / TY = (NX - NY + NX / TX * (TY - TX)) / TY := by field_simp; ring
    rw [e, abs_div, abs_of_pos hTY]
    refine div_le_div_of_nonneg_right ?_ hTY.le
    calc |NX - NY + NX / TX * (TY - TX)| ≤ |NX - NY| + |NX / TX * (TY - TX)| := abs_add_le _ _
      _ ≤ D + D := by
          refine add_le_add hN ?_
          rw [abs_mul, abs_of_nonneg huX0, abs_sub_comm]
          exact (mul_le_of_le_one_left (abs_nonneg _) huX1).trans hT
      _ = 2 * D := by ring
  have hmY0 : 0 ≤ yk * (yj / TY) := by positivity
  have hmY : yk * (yj / TY) ≤ TY :=
    (mul_le_of_le_one_right hyk (div_le_one_of_le₀ hyjT hTY.le)).trans hykT
  have e : xk * (xj / TX) * gX - yk * (yj / TY) * gY =
      (xk * (xj / TX) - yk * (yj / TY)) * gX + yk * (yj / TY) * (gX - gY) := by ring
  rw [e]
  have hϑ2 : 1 / ϑ ≤ 1 / ϑ ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc |(xk * (xj / TX) - yk * (yj / TY)) * gX + yk * (yj / TY) * (gX - gY)|
      ≤ |xk * (xj / TX) - yk * (yj / TY)| * gX + yk * (yj / TY) * |gX - gY| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hgX0, abs_of_nonneg hmY0]
    _ ≤ (3 * D) * (1 / ϑ) + TY * (2 * D / TY / ϑ ^ 2) := by
        refine add_le_add (mul_le_mul hm hgX1 hgX0 (by positivity)) ?_
        refine mul_le_mul hmY (hgl.trans ?_) (abs_nonneg _) hTY.le
        exact div_le_div_of_nonneg_right hu (by positivity)
    _ = 3 * D * (1 / ϑ) + 2 * D * (1 / ϑ ^ 2) := by field_simp
    _ ≤ 5 / ϑ ^ 2 * D := by
        have := mul_le_mul_of_nonneg_left hϑ2 (by positivity : (0 : ℝ) ≤ 3 * D)
        have e2 : 5 / ϑ ^ 2 * D = 3 * D * (1 / ϑ ^ 2) + 2 * D * (1 / ϑ ^ 2) := by ring
        linarith

omit [DecidableEq ι] in
/-- `F_j(X) ≤ F_j(Y) + (5/ϑ²) Σ_l |X_l − Y_l|` for nonnegative rows, with
`F_j(X) = X_k (X_j/Σ X)(φ_j + ũ)/(ϑ + ũ)` and `ũ = Σ_l X_l φ_l/Σ X`. -/
private theorem cgx_lip {φ : ι → ℝ} (hφ0 : ∀ l, 0 ≤ φ l) (hφ1 : ∀ l, φ l ≤ 1) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (j k : ι) {X Y : ι → ℝ} (hX : ∀ l, 0 ≤ X l)
    (hY : ∀ l, 0 ≤ Y l) :
    X k * (X j / ∑ l, X l) * ((φ j + (∑ l, X l * φ l) / ∑ l, X l) /
        (ϑ + (∑ l, X l * φ l) / ∑ l, X l)) ≤
      Y k * (Y j / ∑ l, Y l) * ((φ j + (∑ l, Y l * φ l) / ∑ l, Y l) /
        (ϑ + (∑ l, Y l * φ l) / ∑ l, Y l)) + 5 / ϑ ^ 2 * ∑ l, |X l - Y l| := by
  have hD : ∀ l, |X l - Y l| ≤ ∑ l, |X l - Y l| := fun l =>
    Finset.single_le_sum (f := fun l => |X l - Y l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)
  have hD0 : 0 ≤ ∑ l, |X l - Y l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hTD : |(∑ l, X l) - ∑ l, Y l| ≤ ∑ l, |X l - Y l| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  have hND : |(∑ l, X l * φ l) - ∑ l, Y l * φ l| ≤ ∑ l, |X l - Y l| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hφ0 l)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hφ1 l)
  have hF0 : ∀ Z : ι → ℝ, (∀ l, 0 ≤ Z l) → 0 ≤ Z k * (Z j / ∑ l, Z l) *
      ((φ j + (∑ l, Z l * φ l) / ∑ l, Z l) / (ϑ + (∑ l, Z l * φ l) / ∑ l, Z l)) := by
    intro Z hZ
    have := (cgx_avg hZ hφ0 hφ1).1
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hZ l
    have := hZ k; have := hZ j; have := hφ0 j
    positivity
  have hXY := hF0 Y hY
  have hTX0 : 0 ≤ ∑ l, X l := Finset.sum_nonneg fun l _ => hX l
  have hTY0 : 0 ≤ ∑ l, Y l := Finset.sum_nonneg fun l _ => hY l
  have hXjT : ∀ Z : ι → ℝ, (∀ l, 0 ≤ Z l) → ∀ a, Z a ≤ ∑ l, Z l := fun Z hZ a =>
    Finset.single_le_sum (fun l _ => hZ l) (Finset.mem_univ a)
  have hNT : ∀ Z : ι → ℝ, (∀ l, 0 ≤ Z l) → ∑ l, Z l * φ l ≤ ∑ l, Z l := fun Z hZ =>
    Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hZ l) (hφ1 l)
  have hN0 : ∀ Z : ι → ℝ, (∀ l, 0 ≤ Z l) → 0 ≤ ∑ l, Z l * φ l := fun Z hZ =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hZ l) (hφ0 l)
  rcases hTX0.eq_or_lt with hTX | hTX
  · rw [← hTX]; simp only [div_zero, mul_zero, zero_mul]; positivity
  rcases hTY0.eq_or_lt with hTY | hTY
  · rw [← hTY]; simp only [div_zero, mul_zero, zero_mul, zero_add]
    have hYz : ∀ l, Y l = 0 := fun l =>
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hY l).1 hTY.symm l (Finset.mem_univ l)
    obtain ⟨hg0, hg1⟩ := cgx_g_le (hφ0 j) (hφ1 j) (cgx_avg hX hφ0 hφ1).1 hϑ hϑ1
    have hk : X k ≤ ∑ l, |X l - Y l| := by
      have := hD k; rw [hYz k, sub_zero, abs_of_nonneg (hX k)] at this; exact this
    have hr : X j / ∑ l, X l ≤ 1 := div_le_one_of_le₀ (hXjT X hX j) hTX0
    have hϑ2 : 1 / ϑ ≤ 5 / ϑ ^ 2 := by
      rw [div_le_div_iff₀ hϑ (by positivity)]; nlinarith
    calc X k * (X j / ∑ l, X l) * ((φ j + (∑ l, X l * φ l) / ∑ l, X l) /
          (ϑ + (∑ l, X l * φ l) / ∑ l, X l))
        ≤ (∑ l, |X l - Y l|) * 1 * (1 / ϑ) :=
          mul_le_mul (mul_le_mul hk hr (div_nonneg (hX j) hTX0) hD0) hg1 hg0 (by positivity)
      _ ≤ 5 / ϑ ^ 2 * ∑ l, |X l - Y l| := by
          rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hϑ2 hD0
  rcases le_total (∑ l, Y l) (∑ l, X l) with h | h
  · have := cgx_lip_real (hX j) (hXjT X hX j) (hY k) (hXjT Y hY k) (hY j) (hXjT Y hY j) hTY h
      (hN0 X hX) (hNT X hX) (hN0 Y hY) (hD k) (hD j) hTD hND (hφ0 j) (hφ1 j) hϑ hϑ1
    have := (abs_le.1 this).2; linarith
  · have hD' : ∑ l, |Y l - X l| = ∑ l, |X l - Y l| :=
      Finset.sum_congr rfl fun l _ => abs_sub_comm _ _
    have := cgx_lip_real (hY j) (hXjT Y hY j) (hX k) (hXjT X hX k) (hX j) (hXjT X hX j) hTX h
      (hN0 Y hY) (hNT Y hY) (hN0 X hX) ((abs_sub_comm _ _).trans_le (hD k))
      ((abs_sub_comm _ _).trans_le (hD j)) ((abs_sub_comm _ _).trans_le hTD)
      ((abs_sub_comm _ _).trans_le hND) (hφ0 j) (hφ1 j) hϑ hϑ1
    have := (abs_le.1 this).1; linarith

omit [DecidableEq ι] in
/-- `Σ_j F_j(X) ≤ 2 X_k`: `Σ_j (X_j/Σ X)(φ_j + ũ) = 2ũ`. -/
private theorem cgx_rw_sum {φ : ι → ℝ} (hφ0 : ∀ l, 0 ≤ φ l) {ϑ : ℝ} (hϑ : 0 < ϑ) (k : ι)
    {X : ι → ℝ} (hX : ∀ l, 0 ≤ X l) :
    ∑ j, X k * (X j / ∑ l, X l) * ((φ j + (∑ l, X l * φ l) / ∑ l, X l) /
      (ϑ + (∑ l, X l * φ l) / ∑ l, X l)) ≤ 2 * X k := by
  have hT0 : 0 ≤ ∑ l, X l := Finset.sum_nonneg fun l _ => hX l
  have hN0 : 0 ≤ ∑ l, X l * φ l := Finset.sum_nonneg fun l _ => mul_nonneg (hX l) (hφ0 l)
  rcases hT0.eq_or_lt with hT | hT
  · rw [← hT]; simp only [div_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg zero_le_two (hX k)
  set u := (∑ l, X l * φ l) / ∑ l, X l
  have hu0 : 0 ≤ u := div_nonneg hN0 hT0
  have e : ∑ j, X k * (X j / ∑ l, X l) * ((φ j + u) / (ϑ + u)) =
      X k * (2 * u / (ϑ + u)) := by
    have h1 : ∑ j, X k * (X j / ∑ l, X l) * ((φ j + u) / (ϑ + u)) =
        X k / ((∑ l, X l) * (ϑ + u)) * ((∑ j, X j * φ j) + u * ∑ j, X j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [h1]
    have h2 : ∑ j, X j * φ j = u * ∑ l, X l := by simp only [u]; field_simp
    rw [h2]; field_simp; ring
  rw [e]
  have : 2 * u / (ϑ + u) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith [hX k]

end RightWeights


section CloseStep

variable {N : ℕ} [NeZero N]

/-- `|c_il| ≤ 32/31` for a closure at `j` with `p ≤ 1/32` (§41.1.2). -/
private theorem cgx_c_le {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 32) {j : Site N} (hσ : closeRowSigma S p j ≠ 0) (i l : Site N) :
    ‖closeC S p j i l‖ ≤ 32 / 31 := by
  obtain ⟨hσ1, hσ2⟩ := cgx_sigma_bounds S hp0 j
  have hα := cgx_alpha_nonneg S j
  have hσ0 : 0 < closeRowSigma S p j :=
    lt_of_le_of_ne (by nlinarith) (Ne.symm hσ)
  have h1 : ‖(S - 1) i j‖ ^ 2 ≤ scatAlpha S j := by
    have := cgx_W_le_alpha S j i; rw [cgx_W_symm hsym j i] at this; exact this
  have h2 : ‖(S - 1) j l‖ ^ 2 ≤ scatAlpha S j := cgx_W_le_alpha S j l
  have h3 : ‖(S - 1) i j‖ * ‖(S - 1) j l‖ ≤ scatAlpha S j := by
    nlinarith [sq_nonneg (‖(S - 1) i j‖ - ‖(S - 1) j l‖)]
  unfold closeC
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
  nlinarith

/-- `|ν‖B + Uc‖² − ‖B‖²| ≤ 4p + 7‖U‖` for `ν ∈ [1 − p, 1]`, `‖B‖, ‖U‖ ≤ 2`, `‖c‖ ≤ 32/31`. -/
private theorem cgx_X_diff {ν p : ℝ} (hp1 : p ≤ 1) (hν0 : 1 - p ≤ ν) (hν1 : ν ≤ 1) {B U c : ℂ}
    (hB : ‖B‖ ≤ 2) (hU : ‖U‖ ≤ 2) (hc : ‖c‖ ≤ 32 / 31) :
    |ν * ‖B + U * c‖ ^ 2 - ‖B‖ ^ 2| ≤ 4 * p + 7 * ‖U‖ := by
  set a := ‖B‖
  set s := ‖B + U * c‖
  set t := ‖U‖ * ‖c‖ with ht
  have ha0 : 0 ≤ a := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have hU0 : 0 ≤ ‖U‖ := norm_nonneg _
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have ht0 : 0 ≤ t := mul_nonneg hU0 hc0
  have hst : s ≤ a + t := by
    have := norm_add_le B (U * c); rw [norm_mul] at this; exact this
  have hts : a ≤ s + t := by
    have := norm_sub_le (B + U * c) (U * c)
    rw [add_sub_cancel_right, norm_mul] at this; exact this
  have hd : |s ^ 2 - a ^ 2| ≤ t * (2 * a + t) := by
    rw [abs_le]; constructor <;> nlinarith
  have htU : t ≤ 32 / 31 * ‖U‖ := by rw [ht]; nlinarith
  have hp0 : 0 ≤ p := by linarith
  have hν' : 0 ≤ ν := by linarith
  have e : ν * s ^ 2 - a ^ 2 = ν * (s ^ 2 - a ^ 2) + (ν - 1) * a ^ 2 := by ring
  rw [e]
  have h1 : |ν * (s ^ 2 - a ^ 2)| ≤ t * (2 * a + t) := by
    rw [abs_mul, abs_of_nonneg hν']
    exact (mul_le_of_le_one_left (abs_nonneg _) hν1).trans hd
  have h2 : |(ν - 1) * a ^ 2| ≤ 4 * p := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    have : |ν - 1| ≤ p := by rw [abs_le]; constructor <;> linarith
    have ha4 : a ^ 2 ≤ 4 := by nlinarith
    calc |ν - 1| * a ^ 2 ≤ p * 4 :=
          mul_le_mul this ha4 (sq_nonneg a) hp0
      _ = 4 * p := by ring
  have h3 : t * (2 * a + t) ≤ 7 * ‖U‖ := by
    have : t * (2 * a + t) ≤ 32 / 31 * ‖U‖ * (4 + 32 / 31 * 2) :=
      mul_le_mul htU (by nlinarith) (by positivity) (by positivity)
    nlinarith
  calc |ν * (s ^ 2 - a ^ 2) + (ν - 1) * a ^ 2|
      ≤ |ν * (s ^ 2 - a ^ 2)| + |(ν - 1) * a ^ 2| := abs_add_le _ _
    _ ≤ 4 * p + 7 * ‖U‖ := by linarith

/-- `0 ≤ φ_R(r) ≤ 1`. -/
private theorem cgx_phi_mem (R r : ℝ) : 0 ≤ phiR R r ∧ phiR R r ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- One closure at `j` with phase `z`, at a link `ik` (§43.3.5): replacing the row argument
`u'_i` of the new state by the intermediate argument `ũ` (right weights removed) costs at most
`(32/31)² p (F_j(W_{i·}) + (5/ϑ²) |Λ| (4p + 7|U|))`, where
`F_j(X) = X_k (X_j/Σ X)(φ_j + ũ_X)/(ϑ + ũ_X)` and `|Λ|` is the number of sites. -/
private theorem cgx_close_pt {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : Site N}
    (hσ : closeRowSigma S p j ≠ 0) {z : ℂ} (hz : ‖z‖ = 1)
    (hU : ‖closeU (closeB0 S p j) z‖ ≤ 2) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1))
    (i k : Site N) :
    ‖closeNew S p j z i k‖ ^ 2 * clipLam ϑ (rowU (1 + closeNew S p j z)
        ‖siteVec N i - siteVec N k‖ i) (wQ (scatW (1 + closeNew S p j z)) i k) ≤
      ‖closeNew S p j z i k‖ ^ 2 * clipLam ϑ
          ((∑ l, ‖closeNew S p j z i l‖ ^ 2 / closeNu p j l *
              phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
            ∑ l, ‖closeNew S p j z i l‖ ^ 2 / closeNu p j l)
          (wQ (fun a d => ‖closeNew S p j z a d‖ ^ 2) i k) +
        (32 / 31) ^ 2 * p * (scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
          ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N j‖ +
              (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
                ∑ l, scatW S i l) /
            (ϑ + (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖
                ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l)) +
          5 / ϑ ^ 2 * (Fintype.card (Site N) * (4 * p + 7 * ‖closeU (closeB0 S p j) z‖))) := by
  set R := ‖siteVec N i - siteVec N k‖
  set φ : Site N → ℝ := fun l => phiR R ‖siteVec N i - siteVec N l‖ with hφ
  have hφ0 : ∀ l, 0 ≤ φ l := fun l => (cgx_phi_mem _ _).1
  have hφ1 : ∀ l, φ l ≤ 1 := fun l => (cgx_phi_mem _ _).2
  have hϑ1 : ϑ ≤ 1 := hϑe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  set Uz := closeU (closeB0 S p j) z with hUz
  have hrank := (close_rank_one hS hsym hp0 hp j hσ hz).1
  have hν : ∀ l, 1 - p ≤ closeNu p j l ∧ closeNu p j l ≤ 1 := fun l => by
    unfold closeNu; split_ifs <;> constructor <;> linarith
  have hνpos : ∀ l, 0 < closeNu p j l := fun l => by linarith [(hν l).1]
  set X : Site N → ℝ := fun l => closeNu p j i * ‖(S - 1) i l + Uz * closeC S p j i l‖ ^ 2
    with hXdef
  have hX0 : ∀ l, 0 ≤ X l := fun l => mul_nonneg (hνpos i).le (sq_nonneg _)
  have hW' : ∀ l, ‖closeNew S p j z i l‖ ^ 2 = closeNu p j l * X l := fun l => by
    rw [hrank i l, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos (hνpos i) (hνpos l)).le]
    simp only [hXdef]; ring
  have hXe : ∀ l, ‖closeNew S p j z i l‖ ^ 2 / closeNu p j l = X l := fun l => by
    rw [hW', mul_div_cancel_left₀ _ (hνpos l).ne']
  have hsW : scatW (1 + closeNew S p j z) = fun a d => ‖closeNew S p j z a d‖ ^ 2 := by
    funext a d; unfold scatW; rw [add_sub_cancel_left]
  have hrow : rowU (1 + closeNew S p j z) R i =
      ∑ l, closeNu p j l * X l / (∑ m, closeNu p j m * X m) * φ l := by
    unfold rowU scatP scatAlpha
    rw [hsW]
    simp only [hW']
    rfl
  have hq0 : 0 ≤ wQ (fun a d => ‖closeNew S p j z a d‖ ^ 2) i k := by
    unfold wQ wAlpha; positivity
  obtain ⟨hut0, -⟩ := cgx_avg hX0 hφ0 hφ1
  have hu'0 : 0 ≤ rowU (1 + closeNew S p j z) R i := by
    rw [hrow]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (div_nonneg
      (mul_nonneg (hνpos l).le (hX0 l))
      (Finset.sum_nonneg fun m _ => mul_nonneg (hνpos m).le (hX0 m))) (hφ0 l)
  have hL := (clipLam_bounds hϑ hϑe).2.2 _ _ _ hu'0 hut0 hq0
  have hRW := cgx_rw hX0 hφ0 hφ1 hp0.le hp hϑ j k
  have hLIP := cgx_lip hφ0 hφ1 hϑ hϑ1 j k hX0 (fun l => cgx_W_nonneg S i l)
  have hdiff : ∑ l, |X l - scatW S i l| ≤
      Fintype.card (Site N) * (4 * p + 7 * ‖Uz‖) := by
    have : ∀ l ∈ Finset.univ, |X l - scatW S i l| ≤ 4 * p + 7 * ‖Uz‖ := fun l _ =>
      cgx_X_diff (by linarith) (hν i).1 (hν i).2 (cgx_B_le_two hS i l) hU
        (cgx_c_le hsym hp0.le hp hσ i l)
    have h := Finset.sum_le_sum this
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  simp only [hXe, hsW]
  rw [← hrow] at hRW
  have hFX0 : 0 ≤ (32 / 31) ^ 2 * p := by positivity
  have e1 : closeNu p j k * X k * clipLam ϑ (rowU (1 + closeNew S p j z) R i)
      (wQ (fun a d => ‖closeNew S p j z a d‖ ^ 2) i k) ≤
      closeNu p j k * X k * clipLam ϑ ((∑ l, X l * φ l) / ∑ l, X l)
        (wQ (fun a d => ‖closeNew S p j z a d‖ ^ 2) i k) +
      closeNu p j k * X k * |Real.log (ϑ + rowU (1 + closeNew S p j z) R i) -
        Real.log (ϑ + (∑ l, X l * φ l) / ∑ l, X l)| := by
    have h0 : 0 ≤ closeNu p j k * X k := mul_nonneg (hνpos k).le (hX0 k)
    have := mul_le_mul_of_nonneg_left (le_abs_self (clipLam ϑ (rowU (1 + closeNew S p j z) R i)
      (wQ (fun a d => ‖closeNew S p j z a d‖ ^ 2) i k) - clipLam ϑ ((∑ l, X l * φ l) / ∑ l, X l)
        (wQ (fun a d => ‖closeNew S p j z a d‖ ^ 2) i k))) h0
    have := mul_le_mul_of_nonneg_left hL h0
    nlinarith
  rw [hW' k]
  have h5 : 5 / ϑ ^ 2 * ∑ l, |X l - scatW S i l| ≤
      5 / ϑ ^ 2 * (Fintype.card (Site N) * (4 * p + 7 * ‖Uz‖)) :=
    mul_le_mul_of_nonneg_left hdiff (by positivity)
  have := mul_le_mul_of_nonneg_left (hLIP.trans (add_le_add_right h5 _)) hFX0
  linarith

omit [NeZero N] in
/-- The new entries are measurable in the shift. -/
private theorem cgx_new_meas (S : Matrix (Site N) (Site N) ℂ) (p β : ℝ) (j a d : Site N) :
    Measurable fun y : ℝ => closeNew S p j (closePhase β y) a d := by
  unfold closeNew closeAggregate closeGamma closePhase
  fun_prop

/-- `U` is measurable in the shift. -/
private theorem cgx_U_meas (b : ℂ) (β : ℝ) : Measurable fun y : ℝ => closeU b (closePhase β y) := by
  unfold closeU closeGamma closePhase
  fun_prop

/-- The terms `W'_ik Λ(u'_i, q'_ik)` of a measurable family are measurable. -/
private theorem cgx_term_meas {M : ℝ → Matrix (Site N) (Site N) ℂ}
    (hM : ∀ a d, Measurable fun y => M y a d) (ϑ R : ℝ) (i k : Site N) :
    Measurable fun y => ‖M y i k‖ ^ 2 * clipLam ϑ (rowU (1 + M y) R i)
      (wQ (scatW (1 + M y)) i k) := by
  simp only [scatW, add_sub_cancel_left, clipLam, rowU, scatP, scatAlpha, wQ, wAlpha]
  fun_prop

/-- The terms `W'_ik Λ(ũ, q'_ik)` with the intermediate argument are measurable. -/
private theorem cgx_term_meas' {M : ℝ → Matrix (Site N) (Site N) ℂ}
    (hM : ∀ a d, Measurable fun y => M y a d) (ϑ : ℝ) (ν φ : Site N → ℝ) (i k : Site N) :
    Measurable fun y => ‖M y i k‖ ^ 2 * clipLam ϑ
      ((∑ l, ‖M y i l‖ ^ 2 / ν l * φ l) / ∑ l, ‖M y i l‖ ^ 2 / ν l)
      (wQ (fun a d => ‖M y a d‖ ^ 2) i k) := by
  simp only [clipLam, wQ, wAlpha]
  fun_prop

/-- The mean of the replacement of `u'_i` by `ũ` over one closure at `j` (§43.3.5). -/
private theorem cgx_close_int {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    {j : Site N} (hσ : closeRowSigma S p j ≠ 0) {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hU : ∀ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ≤ 2)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (i k : Site N) :
    ∫ y, ‖closeNew S p j (closePhase β y) i k‖ ^ 2 * clipLam ϑ
        (rowU (1 + closeNew S p j (closePhase β y)) ‖siteVec N i - siteVec N k‖ i)
        (wQ (scatW (1 + closeNew S p j (closePhase β y))) i k) ∂ν ≤
      ∫ y, ‖closeNew S p j (closePhase β y) i k‖ ^ 2 * clipLam ϑ
          ((∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l *
              phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
            ∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l)
          (wQ (fun a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2) i k) ∂ν +
        (32 / 31) ^ 2 * p * (scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
          ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N j‖ +
              (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
                ∑ l, scatW S i l) /
            (ϑ + (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖
                ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l)) +
          5 / ϑ ^ 2 * (Fintype.card (Site N) *
            (4 * p + 7 * ∫ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ∂ν))) := by
  set R := ‖siteVec N i - siteVec N k‖
  set M : ℝ → Matrix (Site N) (Site N) ℂ := fun y => closeNew S p j (closePhase β y)
  have hM : ∀ a d, Measurable fun y => M y a d := fun a d => cgx_new_meas S p β j a d
  have hrank := fun y => (close_rank_one hS hsym hp0 hp j hσ (norm_closePhase hβ y)).1
  have hν : ∀ l, 1 - p ≤ closeNu p j l ∧ closeNu p j l ≤ 1 := fun l => by
    unfold closeNu; split_ifs <;> constructor <;> linarith
  have hνpos : ∀ l, 0 < closeNu p j l := fun l => by linarith [(hν l).1]
  have hϑ1 : ϑ ≤ 1 := hϑe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  -- `W'_ab ≤ 17`
  have hWb : ∀ y a d, ‖M y a d‖ ^ 2 ≤ 17 := fun y a d => by
    simp only [M]
    rw [hrank y a d, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos (hνpos a) (hνpos d)).le]
    have h1 := norm_add_le ((S - 1) a d)
      (closeU (closeB0 S p j) (closePhase β y) * closeC S p j a d)
    rw [norm_mul] at h1
    have h2 := cgx_B_le_two hS a d
    have h3 := cgx_c_le hsym hp0.le hp hσ a d
    have h4 := hU y
    have hn1 := norm_nonneg (closeC S p j a d)
    have hn2 := norm_nonneg (closeU (closeB0 S p j) (closePhase β y))
    have h5 : ‖(S - 1) a d + closeU (closeB0 S p j) (closePhase β y) * closeC S p j a d‖ ≤
        2 + 2 * (32 / 31) := h1.trans (by nlinarith)
    have h6 : closeNu p j a * closeNu p j d ≤ 1 := by
      have := (hν a).2; have := (hν d).2; have := hνpos a; have := hνpos d; nlinarith
    set t := ‖(S - 1) a d + closeU (closeB0 S p j) (closePhase β y) * closeC S p j a d‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have h7 : t ^ 2 ≤ 17 := by nlinarith
    have h8 := mul_pos (hνpos a) (hνpos d)
    nlinarith
  have hΛ := (clipLam_bounds hϑ hϑe).2.1
  set K := 17 * (Real.log ϑ⁻¹ + Real.log 3)
  have hbd : ∀ y (u q : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ q →
      ‖‖M y i k‖ ^ 2 * clipLam ϑ u q‖ ≤ K := fun y u q hu hu1 hq => by
    obtain ⟨h0, h1⟩ := hΛ u q hu hu1 hq
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
    exact mul_le_mul (hWb y i k) h1 h0 (by norm_num)
  have hsW : ∀ y, scatW (1 + M y) = fun a d => ‖M y a d‖ ^ 2 := fun y => by
    funext a d; unfold scatW; rw [add_sub_cancel_left]
  have hq0 : ∀ y, 0 ≤ wQ (fun a d => ‖M y a d‖ ^ 2) i k := fun y => by
    unfold wQ wAlpha; positivity
  have hrow : ∀ y, 0 ≤ rowU (1 + M y) R i ∧ rowU (1 + M y) R i ≤ 1 := fun y => by
    have h := cgx_avg (X := fun l => scatW (1 + M y) i l)
      (φ := fun l => phiR R ‖siteVec N i - siteVec N l‖) (fun l => cgx_W_nonneg _ i l)
      (fun l => (cgx_phi_mem _ _).1) (fun l => (cgx_phi_mem _ _).2)
    have e : rowU (1 + M y) R i = (∑ l, scatW (1 + M y) i l *
        phiR R ‖siteVec N i - siteVec N l‖) / ∑ l, scatW (1 + M y) i l := by
      unfold rowU scatP scatAlpha; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]; exact h
  have hut : ∀ y, 0 ≤ (∑ l, ‖M y i l‖ ^ 2 / closeNu p j l * phiR R ‖siteVec N i - siteVec N l‖) /
      (∑ l, ‖M y i l‖ ^ 2 / closeNu p j l) ∧
      (∑ l, ‖M y i l‖ ^ 2 / closeNu p j l * phiR R ‖siteVec N i - siteVec N l‖) /
      (∑ l, ‖M y i l‖ ^ 2 / closeNu p j l) ≤ 1 := fun y =>
    cgx_avg (X := fun l => ‖M y i l‖ ^ 2 / closeNu p j l)
      (φ := fun l => phiR R ‖siteVec N i - siteVec N l‖)
      (fun l => div_nonneg (sq_nonneg _) (hνpos l).le)
      (fun l => (cgx_phi_mem _ _).1) (fun l => (cgx_phi_mem _ _).2)
  have hf : Integrable (fun y => ‖M y i k‖ ^ 2 * clipLam ϑ (rowU (1 + M y) R i)
      (wQ (scatW (1 + M y)) i k)) ν :=
    Integrable.of_bound (cgx_term_meas hM ϑ R i k).aestronglyMeasurable K
      (ae_of_all _ fun y => hbd y _ _ (hrow y).1 (hrow y).2 (by rw [hsW]; exact hq0 y))
  have hg : Integrable (fun y => ‖M y i k‖ ^ 2 * clipLam ϑ
      ((∑ l, ‖M y i l‖ ^ 2 / closeNu p j l * phiR R ‖siteVec N i - siteVec N l‖) /
        ∑ l, ‖M y i l‖ ^ 2 / closeNu p j l) (wQ (fun a d => ‖M y a d‖ ^ 2) i k)) ν :=
    Integrable.of_bound (cgx_term_meas' hM ϑ _ _ i k).aestronglyMeasurable K
      (ae_of_all _ fun y => hbd y _ _ (hut y).1 (hut y).2 (hq0 y))
  have hUi : Integrable (fun y => ‖closeU (closeB0 S p j) (closePhase β y)‖) ν :=
    Integrable.of_bound (cgx_U_meas _ β).norm.aestronglyMeasurable 2
      (ae_of_all _ fun y => by rw [norm_norm]; exact hU y)
  set F := scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
    ((phiR R ‖siteVec N i - siteVec N j‖ +
        (∑ l, scatW S i l * phiR R ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l) /
      (ϑ + (∑ l, scatW S i l * phiR R ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l))
  set c := (Fintype.card (Site N) : ℝ)
  have hpt := fun y => cgx_close_pt hS hsym hp0 hp hσ (norm_closePhase hβ y) (hU y) hϑ hϑe i k
  calc _ ≤ ∫ y, (‖M y i k‖ ^ 2 * clipLam ϑ
          ((∑ l, ‖M y i l‖ ^ 2 / closeNu p j l * phiR R ‖siteVec N i - siteVec N l‖) /
            ∑ l, ‖M y i l‖ ^ 2 / closeNu p j l) (wQ (fun a d => ‖M y a d‖ ^ 2) i k) +
          (32 / 31) ^ 2 * p * (F + 5 / ϑ ^ 2 * (c * (4 * p))) +
          (32 / 31) ^ 2 * p * (5 / ϑ ^ 2 * (c * 7)) *
            ‖closeU (closeB0 S p j) (closePhase β y)‖) ∂ν := by
        refine integral_mono hf ((hg.add (integrable_const _)).add (hUi.const_mul _)) fun y => ?_
        have h := hpt y
        simp only [M] at h ⊢
        linarith
    _ = _ := by
        have e1 := integral_add (μ := ν) (hg.add (integrable_const
          ((32 / 31) ^ 2 * p * (F + 5 / ϑ ^ 2 * (c * (4 * p))))))
          (hUi.const_mul ((32 / 31) ^ 2 * p * (5 / ϑ ^ 2 * (c * 7))))
        have e2 := integral_add (μ := ν) hg (integrable_const
          ((32 / 31) ^ 2 * p * (F + 5 / ϑ ^ 2 * (c * (4 * p)))))
        simp only [Pi.add_apply] at e1 e2
        rw [e1, e2, integral_const, integral_const_mul]
        simp only [probReal_univ, one_smul, M]
        ring

end CloseStep

section Site

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|ν_iν_k − 1| |B_ik||B_ij||B_jk| ≤ 2p(1_{i=j}W_jk + 1_{k=j}W_ij)`. -/
private theorem cgx_nu_corr {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j i k : ι) :
    |closeNu p j i * closeNu p j k - 1| *
        (‖(S - 1) i k‖ * ‖(S - 1) i j‖ * ‖(S - 1) j k‖) ≤
      2 * p * ((if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0)) := by
  have hjj := cgx_B_le_two hS j j
  have n0 := norm_nonneg ((S - 1) j j)
  have nu_eq : ∀ x, closeNu p j x = if x = j then 1 - p else 1 := fun x => by
    unfold closeNu; split_ifs <;> ring
  rw [nu_eq i, nu_eq k]; unfold scatW
  by_cases hi : i = j <;> by_cases hk : k = j
  · rw [ite_eq_left hi, ite_eq_left hk, ite_eq_left hi, ite_eq_left hk, hi, hk]
    have e : |(1 - p) * (1 - p) - 1| = 2 * p - p ^ 2 := by
      rw [abs_of_nonpos (by nlinarith)]; ring
    rw [e]
    have h3 : ‖(S - 1) j j‖ * ‖(S - 1) j j‖ * ‖(S - 1) j j‖ ≤ 2 * ‖(S - 1) j j‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(S - 1) j j‖]
    have h4 : 0 ≤ 2 * p - p ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    nlinarith [sq_nonneg ‖(S - 1) j j‖, mul_nonneg hp0 hp0,
      mul_nonneg (mul_nonneg hp0 hp0) (sq_nonneg ‖(S - 1) j j‖)]
  · rw [ite_eq_left hi, ite_eq_right hk, ite_eq_left hi, ite_eq_right hk, hi, mul_one, add_zero]
    rw [show 1 - p - 1 = -p by ring, abs_neg, abs_of_nonneg hp0]
    have n1 := norm_nonneg ((S - 1) j k)
    nlinarith [mul_le_mul_of_nonneg_left hjj (mul_nonneg hp0 (sq_nonneg ‖(S - 1) j k‖))]
  · rw [ite_eq_right hi, ite_eq_left hk, ite_eq_right hi, ite_eq_left hk, hk, one_mul, zero_add]
    rw [show 1 - p - 1 = -p by ring, abs_neg, abs_of_nonneg hp0]
    have n1 := norm_nonneg ((S - 1) i j)
    nlinarith [mul_le_mul_of_nonneg_left hjj (mul_nonneg hp0 (sq_nonneg ‖(S - 1) i j‖))]
  · rw [ite_eq_right hi, ite_eq_right hk, ite_eq_right hi, ite_eq_right hk]; simp

omit [Fintype ι] in
/-- The rescaled removal term: `n v_ik (ν_iν_k − 1) W_ik L_ik =
−ω(1_{i=j} W_jk v_jk L_jk + 1_{k=j} W_ij v_ij L_ij)` when `v_jj = 0`. -/
private theorem cgx_old_term (S : Matrix ι ι ℂ) {V : ι → ι → ℝ} (hVd : ∀ i, V i i = 0)
    (Lf : ι → ι → ℝ) (p n : ℝ) (j i k : ι) :
    n * (V i k * ((closeNu p j i * closeNu p j k - 1) * (scatW S i k * Lf i k))) =
      -(n * p) * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
        (if k = j then scatW S i j * V i j * Lf i j else 0)) := by
  unfold closeNu
  by_cases hi : i = j <;> by_cases hk : k = j
  · subst hi; subst hk; simp [hVd]
  · subst hi; simp [hk]; ring
  · subst hk; simp [hi]; ring
  · simp [hi, hk]

/-- The signed linear term of the link argument: `ν_iν_k X ≤ X + 32 K C_a p v` with
`X = 2F'v Re(B̄_ik B_ij ωμ B_jk)`, from `|F'| ≤ K` on the support of `B_ik`. -/
private theorem cgx_lin_part {p ω νν nϖ Fd V D K Ca : ℝ} {μ c Bik Bij Bjk : ℂ}
    (hnc : ((nϖ : ℝ) : ℂ) * c = (ω : ℂ) * (Bij * Bjk)) (hF : |Fd| * ‖Bik‖ ≤ K * ‖Bik‖)
    (hV : 0 ≤ V) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hμ : ‖μ‖ ≤ Ca) (hp0 : 0 ≤ p) (hK : 0 ≤ K)
    (hD0 : 0 ≤ D) (hD : D ≤ 8)
    (hcorr : |νν - 1| * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖) ≤ 2 * p * D) :
    νν * (2 * Fd * V * (starRingEnd ℂ Bik * μ * ((nϖ : ℂ) * c)).re) ≤
      2 * Fd * V * (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re +
        32 * K * Ca * p * V := by
  rw [hnc]
  have hXe : 2 * Fd * V * (starRingEnd ℂ Bik * μ * ((ω : ℂ) * (Bij * Bjk))).re =
      2 * Fd * V * (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re := by
    congr 2; ring
  rw [hXe]
  set X := 2 * Fd * V * (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re with hX
  have hCa : 0 ≤ Ca := (norm_nonneg μ).trans hμ
  have hXabs : |X| ≤ 2 * K * V * ω * ‖μ‖ * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖) := by
    rw [hX, abs_mul]
    have h1 := Complex.abs_re_le_norm (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk))
    have h2 : ‖starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)‖ =
        ‖Bik‖ * (ω * ‖μ‖ * (‖Bij‖ * ‖Bjk‖)) := by
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hω0]
      ring
    rw [h2] at h1
    have h3 : |2 * Fd * V| * ‖Bik‖ ≤ 2 * K * V * ‖Bik‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hV, abs_two]
      nlinarith
    have h0 : 0 ≤ ω * ‖μ‖ * (‖Bij‖ * ‖Bjk‖) := by positivity
    calc |2 * Fd * V| * |(starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re|
        ≤ |2 * Fd * V| * (‖Bik‖ * (ω * ‖μ‖ * (‖Bij‖ * ‖Bjk‖))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (|2 * Fd * V| * ‖Bik‖) * (ω * ‖μ‖ * (‖Bij‖ * ‖Bjk‖)) := by ring
      _ ≤ (2 * K * V * ‖Bik‖) * (ω * ‖μ‖ * (‖Bij‖ * ‖Bjk‖)) :=
          mul_le_mul_of_nonneg_right h3 h0
      _ = _ := by ring
  have hκ : 0 ≤ 2 * K * V * ω * ‖μ‖ := by positivity
  have h7 := mul_le_mul_of_nonneg_left hcorr hκ
  have h8 : (νν - 1) * X ≤ |νν - 1| * |X| := by
    have := le_abs_self ((νν - 1) * X); rw [abs_mul] at this; exact this
  have h9 := mul_le_mul_of_nonneg_left hXabs (abs_nonneg (νν - 1))
  have hωμ : ω * ‖μ‖ ≤ Ca := by nlinarith [norm_nonneg μ]
  have h10 : 2 * K * V * ω * ‖μ‖ * (2 * p * D) ≤ 32 * K * Ca * p * V := by
    have : ω * ‖μ‖ * D ≤ Ca * 8 := mul_le_mul hωμ hD hD0 hCa
    have h0 : 0 ≤ K * V * p := by positivity
    have := mul_le_mul_of_nonneg_left this h0
    nlinarith
  have e1 : |νν - 1| * (2 * K * V * ω * ‖μ‖ * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖)) =
      2 * K * V * ω * ‖μ‖ * (|νν - 1| * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖)) := by ring
  have e4 : νν * X = X + (νν - 1) * X := by ring
  linarith

/-- The row-argument term: `n v (ν_iν_k) W Λ_u (2ϖ/α_i) Re Σ_l B̄_il μ c_il (φ_l − u)` is at most
the same with `ν_iν_k = 1` and `n ϖ c_il = ω B_ij B_jl`, plus `32 |Λ| C_a p v/ϑ`. -/
private theorem cgx_lin2_part {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {p n ϑ Λu Ca u : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 ≤ n) (hω1 : n * p ≤ 1) (hϑ : 0 < ϑ) (hΛ0 : 0 ≤ Λu)
    (hΛ1 : Λu ≤ 1 / ϑ) {μ : ℂ} (hμ : ‖μ‖ ≤ Ca) {φ : ι → ℝ} (hφ0 : ∀ l, 0 ≤ φ l)
    (hφ1 : ∀ l, φ l ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {j : ι} (i k : ι)
    (hnc : ∀ l, ((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) * closeC S p j i l =
      ((n * p : ℝ) : ℂ) * ((S - 1) i j * (S - 1) j l)) {V : ℝ} (hV : 0 ≤ V) :
    n * (V * (closeNu p j i * closeNu p j k * (scatW S i k * Λu *
        (2 * closeAperture (closeB0 S p j) / scatAlpha S i *
          (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
            ((φ l - u : ℝ) : ℂ)).re)))) ≤
      V * scatW S i k * Λu * (2 / scatAlpha S i) *
          (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
            (S - 1) j l) * ((φ l - u : ℝ) : ℂ)).re +
        32 * Fintype.card ι * Ca * p * V / ϑ := by
  set Y := V * scatW S i k * Λu * (2 / scatAlpha S i) *
    (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
      (S - 1) j l) * ((φ l - u : ℝ) : ℂ)).re with hY
  have hCa : 0 ≤ Ca := (norm_nonneg μ).trans hμ
  have hω0 : 0 ≤ n * p := mul_nonneg hn hp0
  have hLHS : n * (V * (closeNu p j i * closeNu p j k * (scatW S i k * Λu *
      (2 * closeAperture (closeB0 S p j) / scatAlpha S i *
        (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
          ((φ l - u : ℝ) : ℂ)).re)))) = closeNu p j i * closeNu p j k * Y := by
    have e : ∀ l, ((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) *
        (starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l * ((φ l - u : ℝ) : ℂ)) =
        starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
          (S - 1) j l) * ((φ l - u : ℝ) : ℂ) := fun l => by
      rw [show ((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) *
          (starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l * ((φ l - u : ℝ) : ℂ)) =
          starRingEnd ℂ ((S - 1) i l) * μ * ((φ l - u : ℝ) : ℂ) *
            (((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) * closeC S p j i l) by ring, hnc l]
      ring
    have e2 : n * closeAperture (closeB0 S p j) *
        (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l * ((φ l - u : ℝ) : ℂ)).re =
        (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
          (S - 1) j l) * ((φ l - u : ℝ) : ℂ)).re := by
      rw [← Complex.re_ofReal_mul, Finset.mul_sum]
      exact congrArg Complex.re (Finset.sum_congr rfl fun l _ => e l)
    rw [hY, ← e2]
    ring
  rw [hLHS]
  have hterm : ∀ l, ‖starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
      (S - 1) j l) * ((φ l - u : ℝ) : ℂ)‖ ≤ 8 * Ca := fun l => by
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hω0,
      Real.norm_eq_abs]
    have h1 := cgx_B_le_two hS i l
    have h2 := cgx_B_le_two hS i j
    have h3 := cgx_B_le_two hS j l
    have h4 : |φ l - u| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hφ0 l, hφ1 l]
    have hωμ : n * p * ‖μ‖ ≤ Ca := by nlinarith [norm_nonneg μ]
    have n1 := norm_nonneg ((S - 1) i l)
    have n2 := norm_nonneg ((S - 1) i j)
    have n3 := norm_nonneg ((S - 1) j l)
    have a1 : ‖(S - 1) i l‖ * ‖(S - 1) i j‖ * ‖(S - 1) j l‖ ≤ 8 := by
      have := mul_le_mul h1 h2 n2 (by norm_num); nlinarith
    calc ‖(S - 1) i l‖ * (‖(S - 1) i j‖ * (n * p * ‖μ‖) * ‖(S - 1) j l‖) * |φ l - u|
        ≤ ‖(S - 1) i l‖ * (‖(S - 1) i j‖ * (n * p * ‖μ‖) * ‖(S - 1) j l‖) * 1 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (‖(S - 1) i l‖ * ‖(S - 1) i j‖ * ‖(S - 1) j l‖) * (n * p * ‖μ‖) := by ring
      _ ≤ 8 * Ca := mul_le_mul a1 hωμ (by positivity) (by norm_num)
  have hsum : |(∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
      (S - 1) j l) * ((φ l - u : ℝ) : ℂ)).re| ≤ Fintype.card ι * (8 * Ca) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm l
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hWa : |scatW S i k * (2 / scatAlpha S i)| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg (cgx_W_nonneg S i k)
      (div_nonneg zero_le_two (cgx_alpha_nonneg S i)))]
    rcases (cgx_alpha_nonneg S i).eq_or_lt with h | h
    · rw [← h, div_zero, mul_zero]; norm_num
    · rw [mul_div_assoc', div_le_iff₀ h]
      nlinarith [cgx_W_le_alpha S i k]
  have hYabs : |Y| ≤ V * 2 * (1 / ϑ) * (Fintype.card ι * (8 * Ca)) := by
    rw [hY, show V * scatW S i k * Λu * (2 / scatAlpha S i) = V * (scatW S i k *
      (2 / scatAlpha S i)) * Λu by ring, abs_mul, abs_mul, abs_mul, abs_of_nonneg hV,
      abs_of_nonneg hΛ0]
    have hc0 : 0 ≤ (Fintype.card ι : ℝ) * (8 * Ca) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hWa hV
    have h2 := mul_le_mul h1 hΛ1 hΛ0 (by positivity)
    exact mul_le_mul h2 hsum (abs_nonneg _) (by positivity)
  have hνν : |closeNu p j i * closeNu p j k - 1| ≤ 2 * p := by
    unfold closeNu
    rw [abs_le]; constructor <;> split_ifs <;> nlinarith
  have h8 : (closeNu p j i * closeNu p j k - 1) * Y ≤
      |closeNu p j i * closeNu p j k - 1| * |Y| := by
    have := le_abs_self ((closeNu p j i * closeNu p j k - 1) * Y); rw [abs_mul] at this
    exact this
  have h9 := mul_le_mul hνν hYabs (abs_nonneg _) (by positivity)
  have e3 : 2 * p * (V * 2 * (1 / ϑ) * (Fintype.card ι * (8 * Ca))) =
      32 * Fintype.card ι * Ca * p * V / ϑ := by field_simp; ring
  have e4 : closeNu p j i * closeNu p j k * Y = Y + (closeNu p j i * closeNu p j k - 1) * Y := by
    ring
  linarith

/-- The new positive terms: `ν_iν_k v (ω r Q)(L⁺ + C + Cℓ|μ|) ≤ ωQvL⁺ + (32/31)(Kp_m + C)Qv
+ (32/31)Cℓω|μ|Qv` with `r ∈ [1, 32/31]`, `r − 1 ≤ (32/31)p` and `0 ≤ L⁺ ≤ K`. -/
private theorem cgx_pos_part {νν V Q ω r Lp C ℓ p pm m K : ℝ} (hνν1 : νν ≤ 1)
    (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hr0 : 1 ≤ r) (hr1 : r ≤ 32 / 31)
    (hrp : r - 1 ≤ 32 / 31 * p) (hp : p ≤ pm) (hLp0 : 0 ≤ Lp) (hLp1 : Lp ≤ K) (hC : 0 ≤ C)
    (hℓ0 : 0 ≤ ℓ) (hm : 0 ≤ m) :
    νν * V * (ω * r * Q) * (Lp + C + C * ℓ * m) ≤
      ω * Q * V * Lp + 32 / 31 * (K * pm + C) * (Q * V) +
        32 / 31 * C * ℓ * ω * m * (Q * V) := by
  have hK0 : 0 ≤ K := hLp0.trans hLp1
  have hK : 0 ≤ Lp + C + C * ℓ * m := by positivity
  have hQV : 0 ≤ Q * V := mul_nonneg hQ hV
  have step1 : νν * V * (ω * r * Q) * (Lp + C + C * ℓ * m) ≤
      (Q * V) * (ω * r * (Lp + C + C * ℓ * m)) := by
    have h0 : 0 ≤ V * (ω * r * Q) * (Lp + C + C * ℓ * m) := by
      have : 0 ≤ r := by linarith
      positivity
    have := mul_le_mul_of_nonneg_right hνν1 h0; nlinarith
  have a1 : ω * (r - 1) * Lp ≤ 32 / 31 * p * K := by
    have h0 : 0 ≤ r - 1 := by linarith
    calc ω * (r - 1) * Lp ≤ 1 * (32 / 31 * p) * K :=
          mul_le_mul (mul_le_mul hω1 hrp h0 zero_le_one) hLp1 hLp0 (by nlinarith)
      _ = 32 / 31 * p * K := by ring
  have hωr : ω * r ≤ 32 / 31 := by nlinarith
  have a2 : ω * r * C ≤ 32 / 31 * C := mul_le_mul_of_nonneg_right hωr hC
  have a3 : ω * r * (C * ℓ * m) ≤ 32 / 31 * (C * ℓ * m * ω) := by
    have h0 : 0 ≤ C * ℓ * m * ω := by positivity
    have : r * (C * ℓ * m * ω) ≤ 32 / 31 * (C * ℓ * m * ω) := mul_le_mul_of_nonneg_right hr1 h0
    nlinarith
  have a4 : 32 / 31 * p * K ≤ 32 / 31 * (K * pm) := by nlinarith
  have step2 : ω * r * (Lp + C + C * ℓ * m) ≤
      ω * Lp + 32 / 31 * (K * pm + C) + 32 / 31 * C * ℓ * ω * m := by nlinarith
  calc νν * V * (ω * r * Q) * (Lp + C + C * ℓ * m)
      ≤ (Q * V) * (ω * r * (Lp + C + C * ℓ * m)) := step1
    _ ≤ (Q * V) * (ω * Lp + 32 / 31 * (K * pm + C) + 32 / 31 * C * ℓ * ω * m) :=
        mul_le_mul_of_nonneg_left step2 hQV
    _ = _ := by ring

/-- The pointwise bound behind (43.29) at one closing site `j` with `α_j ≠ 0`, `p = p_j`,
`n = n_j`, `ω = np ≤ 1`, from (43.30) and the right-weight bound: `n v_ik` times the mean
change of `W_ik Λ(u_i, q_ik)` is at most the removal, linear, creation, cost, feed, error,
right-weight and small terms on the right. -/
private theorem cgx_site_pt {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {V : ι → ι → ℝ} (hV0 : ∀ i k, 0 ≤ V i k) (hVd : ∀ i, V i i = 0) (Lf : ι → ι → ℝ)
    {p n Ce Ca ℓ ϑ : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) (hn : 0 ≤ n) (hω : n * p ≤ 1)
    (hCe : 0 ≤ Ce) (hℓ : 0 ≤ ℓ) (hϑ : 0 < ϑ) {j : ι} (hα : scatAlpha S j ≠ 0) {μ : ℂ}
    (hμ : ‖μ‖ ≤ Ca) (i k : ι) {Fd Λu Lp A u : ℝ} {φ : ι → ℝ}
    (hF : |Fd| * ‖(S - 1) i k‖ ≤ (ℓ + 3) * ‖(S - 1) i k‖) (hΛ0 : 0 ≤ Λu) (hΛ1 : Λu ≤ 1 / ϑ)
    (hLp0 : 0 ≤ Lp) (hLp1 : Lp ≤ 3 * ℓ) (hφ0 : ∀ l, 0 ≤ φ l) (hφ1 : ∀ l, φ l ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hA0 : 0 ≤ A) {Fj EU I J : ℝ} (hEU : 0 ≤ EU)
    (hI : I ≤ J + (32 / 31) ^ 2 * p * (Fj + 5 / ϑ ^ 2 *
      (Fintype.card ι * (4 * p + 7 * EU))))
    (hJ : J ≤ closeNu p j i * closeNu p j k *
      (scatW S i k * Lf i k +
        2 * closeAperture (closeB0 S p j) * Fd *
          (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re +
        scatW S i k * Λu * (2 * closeAperture (closeB0 S p j) / scatAlpha S i *
          (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
            ((φ l - u : ℝ) : ℂ)).re) +
        closeAperture (closeB0 S p j) * ‖closeC S p j i k‖ ^ 2 * (Lp + Ce + Ce * ℓ * ‖μ‖) +
        Ce * closeAperture (closeB0 S p j) * scatW S i k *
          (wQ (scatW S) i j * (1 + A / u) + wQ (scatW S) k j))) :
    n * (V i k * (I - scatW S i k * Lf i k)) ≤
      -(n * p) * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
          (if k = j then scatW S i j * V i j * Lf i j else 0)) +
        2 * Fd * V i k * (starRingEnd ℂ ((S - 1) i k) *
          ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) * (S - 1) j k)).re +
        V i k * scatW S i k * Λu * (2 / scatAlpha S i) *
          (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
            (S - 1) j l) * ((φ l - u : ℝ) : ℂ)).re +
        n * p * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp +
        32 / 31 * Ce * (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
        32 / 31 * Ce * ℓ * (n * p) * ‖μ‖ * (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
        Ce * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j * (1 + A / u) +
          wQ (scatW S) k j) * V i k)) +
        n * p * (32 / 31) ^ 2 * V i k * Fj +
        V i k * (p * (32 * (ℓ + 3) * Ca + 32 * Fintype.card ι * Ca / ϑ + 13 * ℓ) +
          (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card ι * (4 * p + 7 * EU))) := by
  have hω0 : 0 ≤ n * p := mul_nonneg hn hp0.le
  have hα0 : 0 < scatAlpha S j := lt_of_le_of_ne (cgx_alpha_nonneg S j) (Ne.symm hα)
  obtain ⟨hσ1, hσ2⟩ := cgx_sigma_bounds S hp0.le j
  have hσ0 : 0 < closeRowSigma S p j := by nlinarith
  have hϖ : closeAperture (closeB0 S p j) = p * closeRowSigma S p j := cgx_aperture hS p j
  have hWjj := cgx_W_le_alpha S j j
  have hWjj0 := cgx_W_nonneg S j j
  have hr1 : scatAlpha S j / closeRowSigma S p j ≤ 32 / 31 := by
    rw [div_le_iff₀ hσ0]; nlinarith
  have hr0 : 1 ≤ scatAlpha S j / closeRowSigma S p j := by rw [le_div_iff₀ hσ0]; linarith
  have hrp : scatAlpha S j / closeRowSigma S p j - 1 ≤ 32 / 31 * p := by
    have e : scatAlpha S j / closeRowSigma S p j - 1 = p * scatW S j j / closeRowSigma S p j := by
      rw [div_sub_one hσ0.ne']; congr 1; rw [closeRowSigma]; ring
    rw [e, div_le_iff₀ hσ0]
    nlinarith [mul_le_mul_of_nonneg_left hWjj hp0.le]
  have hν : ∀ x, 1 - p ≤ closeNu p j x ∧ closeNu p j x ≤ 1 := fun x => by
    unfold closeNu; split_ifs <;> constructor <;> linarith
  have hνν0 : 0 ≤ closeNu p j i * closeNu p j k :=
    mul_nonneg (by linarith [(hν i).1]) (by linarith [(hν k).1])
  have hνν1 : closeNu p j i * closeNu p j k ≤ 1 := by
    have := (hν i).2; have := (hν k).2; nlinarith [(hν i).1, (hν k).1]
  have hV := hV0 i k
  have hnc : ∀ l, ((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) * closeC S p j i l =
      ((n * p : ℝ) : ℂ) * ((S - 1) i j * (S - 1) j l) := fun l => by
    rw [hϖ, closeC]
    have : ((closeRowSigma S p j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
    push_cast; field_simp
  have hQ : scatAlpha S j * scatP S j i * scatP S j k =
      scatW S i j * scatW S j k / scatAlpha S j := by
    unfold scatP; rw [cgx_W_symm hsym j i]; field_simp
  have hnc2 : n * closeAperture (closeB0 S p j) * ‖closeC S p j i k‖ ^ 2 =
      n * p * (scatAlpha S j / closeRowSigma S p j) *
        (scatAlpha S j * scatP S j i * scatP S j k) := by
    rw [hQ, hϖ, closeC, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0,
      norm_mul]
    unfold scatW; field_simp
  have hQ0 := cgx_Q_nonneg S j i k
  have hQ4 : scatAlpha S j * scatP S j i * scatP S j k ≤ 4 := by
    rw [show scatAlpha S j * scatP S j i * scatP S j k =
      scatP S j i * (scatAlpha S j * scatP S j k) by ring, cgx_alphaP S j k]
    have h1 : scatP S j i ≤ 1 := by
      unfold scatP; exact div_le_one_of_le₀ (cgx_W_le_alpha S j i) hα0.le
    have h2 := cgx_W_le_four hS j k
    have := cgx_W_nonneg S j k
    calc scatP S j i * scatW S j k ≤ 1 * 4 := mul_le_mul h1 h2 this zero_le_one
      _ = 4 := by ring
  have hD0 : 0 ≤ (if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0) := by
    have := cgx_W_nonneg S j k; have := cgx_W_nonneg S i j
    split_ifs <;> linarith
  have hD8 : (if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0) ≤ 8 := by
    have := cgx_W_le_four hS j k; have := cgx_W_le_four hS i j
    have := cgx_W_nonneg S j k; have := cgx_W_nonneg S i j
    split_ifs <;> linarith
  have hlin := cgx_lin_part (μ := μ) (Bik := (S - 1) i k) (p := p)
    (νν := closeNu p j i * closeNu p j k) (hnc k) hF hV hω0 hω hμ hp0.le (by linarith)
    hD0 hD8 (cgx_nu_corr hS hp0.le (by linarith) j i k)
  have hlin2 := cgx_lin2_part hS hp0.le (by linarith) hn hω hϑ hΛ0 hΛ1 hμ hφ0 hφ1 hu0 hu1 i k
    hnc hV
  have hpos := cgx_pos_part (V := V i k) (C := Ce) (m := ‖μ‖) (K := 3 * ℓ) (pm := p) hνν1 hV
    hQ0 hω0 hω hr0 hr1 hrp le_rfl hLp0 hLp1 hCe hℓ (norm_nonneg μ)
  have hnα : n * closeAperture (closeB0 S p j) ≤ scatAlpha S j := by
    rw [hϖ]
    calc n * (p * closeRowSigma S p j) = (n * p) * closeRowSigma S p j := by ring
      _ ≤ 1 * closeRowSigma S p j := mul_le_mul_of_nonneg_right hω hσ0.le
      _ ≤ scatAlpha S j := by linarith
  have hnϖ0 : 0 ≤ n * closeAperture (closeB0 S p j) := by rw [hϖ]; positivity
  have hY : 0 ≤ scatW S i k * (wQ (scatW S) i j * (1 + A / u) + wQ (scatW S) k j) * V i k := by
    have := cgx_W_nonneg S i k; have := cgx_q_nonneg S i j; have := cgx_q_nonneg S k j
    have : 0 ≤ A / u := div_nonneg hA0 hu0
    positivity
  have hold := cgx_old_term S hVd Lf p n j i k
  set ϖ := closeAperture (closeB0 S p j)
  set νν := closeNu p j i * closeNu p j k
  set Q := scatAlpha S j * scatP S j i * scatP S j k
  set Xq := wQ (scatW S) i j * (1 + A / u) + wQ (scatW S) k j
  set E5 := 5 / ϑ ^ 2 * (Fintype.card ι * (4 * p + 7 * EU))
  have hE5 : 0 ≤ E5 := by positivity
  have eT1 : n * (V i k * (νν * (2 * ϖ * Fd *
      (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re))) =
      νν * (2 * Fd * V i k * (starRingEnd ℂ ((S - 1) i k) * μ *
        (((n * ϖ : ℝ) : ℂ) * closeC S p j i k)).re) := by
    rw [show starRingEnd ℂ ((S - 1) i k) * μ * (((n * ϖ : ℝ) : ℂ) * closeC S p j i k) =
      ((n * ϖ : ℝ) : ℂ) * (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k) by ring,
      Complex.re_ofReal_mul]
    ring
  have eT3 : n * (V i k * (νν * (ϖ * ‖closeC S p j i k‖ ^ 2 * (Lp + Ce + Ce * ℓ * ‖μ‖)))) =
      νν * V i k * (n * p * (scatAlpha S j / closeRowSigma S p j) * Q) *
        (Lp + Ce + Ce * ℓ * ‖μ‖) := by
    rw [← hnc2]; ring
  have eT4 : n * (V i k * (νν * (Ce * ϖ * scatW S i k * Xq))) =
      νν * (n * ϖ) * Ce * (scatW S i k * Xq * V i k) := by ring
  have herr : νν * (n * ϖ) * Ce * (scatW S i k * Xq * V i k) ≤
      Ce * (scatAlpha S j * (scatW S i k * Xq * V i k)) := by
    have h := mul_le_mul hνν1 hnα hnϖ0 zero_le_one
    have h2 := mul_le_mul_of_nonneg_right h (mul_nonneg hCe hY)
    calc νν * (n * ϖ) * Ce * (scatW S i k * Xq * V i k)
        = νν * (n * ϖ) * (Ce * (scatW S i k * Xq * V i k)) := by ring
      _ ≤ 1 * scatAlpha S j * (Ce * (scatW S i k * Xq * V i k)) := h2
      _ = _ := by ring
  have hQe : 32 / 31 * (3 * ℓ * p + Ce) * (Q * V i k) ≤
      32 / 31 * Ce * (Q * V i k) + 13 * ℓ * p * V i k := by
    have h1 : 32 / 31 * (3 * ℓ * p) * (Q * V i k) ≤ 32 / 31 * (3 * ℓ * p) * (4 * V i k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ4 hV) (by positivity)
    have h2 : 0 ≤ ℓ * p * V i k := by positivity
    linarith
  have hnV : 0 ≤ n * V i k := mul_nonneg hn hV
  have hIJ : n * (V i k * (I - scatW S i k * Lf i k)) ≤
      n * (V i k * (J - scatW S i k * Lf i k)) + n * V i k * ((32 / 31) ^ 2 * p * (Fj + E5)) := by
    have h1 := mul_le_mul_of_nonneg_left hI hnV
    have e1 : n * (V i k * (I - scatW S i k * Lf i k)) =
        n * V i k * I - n * (V i k * (scatW S i k * Lf i k)) := by ring
    have e2 : n * (V i k * (J - scatW S i k * Lf i k)) =
        n * V i k * J - n * (V i k * (scatW S i k * Lf i k)) := by ring
    have e3 : n * V i k * (J + (32 / 31) ^ 2 * p * (Fj + E5)) =
        n * V i k * J + n * V i k * ((32 / 31) ^ 2 * p * (Fj + E5)) := by ring
    linarith
  have hJ' := mul_le_mul_of_nonneg_left hJ hnV
  have hRW : n * V i k * ((32 / 31) ^ 2 * p * (Fj + E5)) ≤
      n * p * (32 / 31) ^ 2 * V i k * Fj + V i k * ((32 / 31) ^ 2 * E5) := by
    have h0 : 0 ≤ V i k * ((32 / 31) ^ 2 * E5) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hω h0
    have e1 : n * V i k * ((32 / 31) ^ 2 * p * (Fj + E5)) =
        n * p * (32 / 31) ^ 2 * V i k * Fj + n * p * (V i k * ((32 / 31) ^ 2 * E5)) := by ring
    linarith
  have hexp : n * V i k * (νν * (scatW S i k * Lf i k +
        2 * ϖ * Fd * (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re +
        scatW S i k * Λu * (2 * ϖ / scatAlpha S i *
          (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
            ((φ l - u : ℝ) : ℂ)).re) +
        ϖ * ‖closeC S p j i k‖ ^ 2 * (Lp + Ce + Ce * ℓ * ‖μ‖) +
        Ce * ϖ * scatW S i k * Xq)) - n * (V i k * (scatW S i k * Lf i k)) =
      n * (V i k * ((νν - 1) * (scatW S i k * Lf i k))) +
      n * (V i k * (νν * (2 * ϖ * Fd *
        (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re))) +
      n * (V i k * (νν * (scatW S i k * Λu * (2 * ϖ / scatAlpha S i *
        (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
          ((φ l - u : ℝ) : ℂ)).re)))) +
      n * (V i k * (νν * (ϖ * ‖closeC S p j i k‖ ^ 2 * (Lp + Ce + Ce * ℓ * ‖μ‖)))) +
      n * (V i k * (νν * (Ce * ϖ * scatW S i k * Xq))) := by ring
  have e32 : V i k * ((32 / 31) ^ 2 * E5) = V i k * ((32 / 31) ^ 2 * (5 / ϑ ^ 2) *
      (Fintype.card ι * (4 * p + 7 * EU))) := by simp only [E5]; ring
  have e33 : 32 * (ℓ + 3) * Ca * p * V i k + 32 * Fintype.card ι * Ca * p * V i k / ϑ +
      13 * ℓ * p * V i k = V i k * (p * (32 * (ℓ + 3) * Ca + 32 * Fintype.card ι * Ca / ϑ +
        13 * ℓ)) := by field_simp
  rw [eT1] at hexp
  rw [eT3, eT4] at hexp
  linarith [hold, hlin, hlin2, hpos, herr, hQe, hIJ, hJ', hRW, hexp, e32, e33]

end Site

section SiteSums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem cgx_sum_ite_out (j : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ k, (if i = j then f i k else 0) = ∑ k, f j k := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

private theorem cgx_sum_ite_in (j : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ k, (if k = j then f i k else 0) = ∑ i, f i j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- `W_ij P_jk = α_j P_ji P_jk` for symmetric `S`. -/
private theorem cgx_WP {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (j i k : ι) :
    scatW S i j * scatP S j k = scatAlpha S j * scatP S j i * scatP S j k := by
  rw [cgx_alphaP, cgx_W_symm hsym]

/-- One triangle of the transfer comparison: the removal and creation terms at weight `ω Q`
against the transfer terms at weight `ω g_j Q`, up to `K Q` times the replacement errors. -/
private theorem cgx_oldpos_pt {ω Q G Lp Lij Ljk Vik Vij Vjk wik wij wjk K : ℝ} (hω0 : 0 ≤ ω)
    (hω1 : ω ≤ 1) (hQ : 0 ≤ Q) (hLp0 : 0 ≤ Lp) (hLp1 : Lp ≤ K) (hLij0 : 0 ≤ Lij)
    (hLij1 : Lij ≤ K) (hLjk0 : 0 ≤ Ljk) (hLjk1 : Ljk ≤ K) :
    -(ω * (Q * Vjk * Ljk + Q * Vij * Lij)) + ω * Q * Vik * Lp ≤
      ω * G * Q * (wik * Lp - wij * Lij - wjk * Ljk) +
        K * (Q * (|Vik - G * wik| + |Vij - G * wij| + |Vjk - G * wjk|)) := by
  have key : ∀ x L : ℝ, 0 ≤ L → L ≤ K → ω * Q * (x * L) ≤ K * (Q * |x|) := fun x L hL0 hL1 => by
    have h1 : x * L ≤ |x| * K := by
      calc x * L ≤ |x| * L := mul_le_mul_of_nonneg_right (le_abs_self x) hL0
        _ ≤ |x| * K := mul_le_mul_of_nonneg_left hL1 (abs_nonneg x)
    have h2 : ω * Q ≤ Q := mul_le_of_le_one_left hQ hω1
    have h3 : 0 ≤ |x| * K := by
      have : 0 ≤ K := hL0.trans hL1
      positivity
    calc ω * Q * (x * L) ≤ ω * Q * (|x| * K) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Q * (|x| * K) := mul_le_mul_of_nonneg_right h2 h3
      _ = K * (Q * |x|) := by ring
  have a1 := key (Vik - G * wik) Lp hLp0 hLp1
  have a2 := key (G * wij - Vij) Lij hLij0 hLij1
  have a3 := key (G * wjk - Vjk) Ljk hLjk0 hLjk1
  rw [abs_sub_comm (G * wij)] at a2
  rw [abs_sub_comm (G * wjk)] at a3
  have e : -(ω * (Q * Vjk * Ljk + Q * Vij * Lij)) + ω * Q * Vik * Lp -
      ω * G * Q * (wik * Lp - wij * Lij - wjk * Ljk) =
      ω * Q * ((Vik - G * wik) * Lp) + ω * Q * ((G * wij - Vij) * Lij) +
        ω * Q * ((G * wjk - Vjk) * Ljk) := by ring
  have e2 : K * (Q * (|Vik - G * wik| + |Vij - G * wij| + |Vjk - G * wjk|)) =
      K * (Q * |Vik - G * wik|) + K * (Q * |Vij - G * wij|) + K * (Q * |Vjk - G * wjk|) := by
    ring
  linarith

/-- The removal and creation terms summed over all triangles: at most the transfer sum with weights
`ω_j g_j W_ij P_jk` plus `K` times the replacement errors. -/
private theorem cgx_sum_A {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (ω G : ι → ℝ)
    (hω0 : ∀ j, 0 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1) (V w Lf : ι → ι → ℝ) (Lp : ι → ι → ι → ℝ)
    {K : ℝ} (hLf0 : ∀ a d, 0 ≤ Lf a d) (hLf1 : ∀ a d, Lf a d ≤ K)
    (hLp0 : ∀ i j k, 0 ≤ Lp i j k) (hLp1 : ∀ i j k, Lp i j k ≤ K) :
    ∑ j, ∑ i, ∑ k, (-(ω j) * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
        (if k = j then scatW S i j * V i j * Lf i j else 0)) +
        ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k) ≤
      (∑ j, ∑ i, ∑ k, ω j * G j * scatW S i j * scatP S j k *
          (w i k * Lp i j k - w i j * Lf i j - w j k * Lf j k)) +
        K * ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
          (|V i k - G j * w i k| + |V i j - G j * w i j| + |V j k - G j * w j k|) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have eL : ∑ i, ∑ k, (-(ω j) * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
      (if k = j then scatW S i j * V i j * Lf i j else 0)) +
      ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k) =
      ∑ i, ∑ k, (-(ω j * (scatAlpha S j * scatP S j i * scatP S j k * V j k * Lf j k +
        scatAlpha S j * scatP S j i * scatP S j k * V i j * Lf i j)) +
        ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k) := by
    have h1 : ∑ i, ∑ k, (if i = j then scatW S j k * V j k * Lf j k else 0) =
        ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (V j k * Lf j k) := by
      rw [cgx_sum_ite_out, cgx_sum_PP_right]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ i, ∑ k, (if k = j then scatW S i j * V i j * Lf i j else 0) =
        ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (V i j * Lf i j) := by
      rw [cgx_sum_ite_in, cgx_sum_PP_left]
      exact Finset.sum_congr rfl fun i _ => by rw [cgx_W_symm hsym]; ring
    have sL : ∑ i, ∑ k, (-(ω j) * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
        (if k = j then scatW S i j * V i j * Lf i j else 0)) +
        ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k) =
        -(ω j) * (∑ i, ∑ k, (if i = j then scatW S j k * V j k * Lf j k else 0)) +
        -(ω j) * (∑ i, ∑ k, (if k = j then scatW S i j * V i j * Lf i j else 0)) +
        ∑ i, ∑ k, ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have sR : ∑ i, ∑ k, (-(ω j * (scatAlpha S j * scatP S j i * scatP S j k * V j k * Lf j k +
        scatAlpha S j * scatP S j i * scatP S j k * V i j * Lf i j)) +
        ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k) =
        -(ω j) * (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (V j k * Lf j k)) +
        -(ω j) * (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (V i j * Lf i j)) +
        ∑ i, ∑ k, ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [sL, sR, h1, h2]
  rw [eL, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := cgx_oldpos_pt (G := G j) (Vik := V i k) (Vij := V i j) (Vjk := V j k)
    (wik := w i k) (wij := w i j) (wjk := w j k) (hω0 j) (hω1 j) (cgx_Q_nonneg S j i k)
    (hLp0 i j k) (hLp1 i j k) (hLf0 i j) (hLf1 i j) (hLf0 j k) (hLf1 j k)
  calc _ = -(ω j * (scatAlpha S j * scatP S j i * scatP S j k * V j k * Lf j k +
        scatAlpha S j * scatP S j i * scatP S j k * V i j * Lf i j)) +
        ω j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k := rfl
    _ ≤ _ := h.trans (le_of_eq (by rw [← cgx_WP hsym j i k]; ring))

/-- `Σ_j Σ_ik 2F v Re(B̄_ik B_ij ω_jμ_j B_jk) = Σ_ik 2F v Re(B̄_ik (U₀)_ik)`. -/
private theorem cgx_sum_lin (S : Matrix ι ι ℂ) (F V : ι → ι → ℝ) (ω : ι → ℝ) (μ : ι → ℂ) :
    ∑ j, ∑ i, ∑ k, 2 * F i k * V i k *
        (starRingEnd ℂ ((S - 1) i k) * ((S - 1) i j * ((ω j : ℂ) * μ j) * (S - 1) j k)).re =
      ∑ i, ∑ k, 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) *
        ((S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)) i k).re := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, Matrix.mul_apply]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]

/-- Cauchy–Schwarz: `Σ_ik v_ik |B_ik||U_ik| ≤ √(d(v) Σ_ik v_ik |U_ik|²)` for `v ≥ 0`. -/
private theorem cgx_cs0 (S U : Matrix ι ι ℂ) {v : ι → ι → ℝ} (hv0 : ∀ i k, 0 ≤ v i k) :
    ∑ i, ∑ k, v i k * (‖(S - 1) i k‖ * ‖U i k‖) ≤
      Real.sqrt (wEnergy S v * ∑ i, ∑ k, v i k * ‖U i k‖ ^ 2) := by
  have hpt : ∀ i k, v i k * (‖(S - 1) i k‖ * ‖U i k‖) =
      Real.sqrt (scatW S i k * v i k) * Real.sqrt (v i k * ‖U i k‖ ^ 2) := fun i k => by
    rw [← Real.sqrt_mul (mul_nonneg (cgx_W_nonneg S i k) (hv0 i k))]
    rw [show scatW S i k * v i k * (v i k * ‖U i k‖ ^ 2) =
      (v i k * (‖(S - 1) i k‖ * ‖U i k‖)) ^ 2 by unfold scatW; ring]
    exact (Real.sqrt_sq (by have := hv0 i k; positivity)).symm
  simp_rw [hpt]
  calc ∑ i, ∑ k, Real.sqrt (scatW S i k * v i k) * Real.sqrt (v i k * ‖U i k‖ ^ 2)
      = ∑ p ∈ Finset.univ ×ˢ Finset.univ, Real.sqrt (scatW S p.1 p.2 * v p.1 p.2) *
          Real.sqrt (v p.1 p.2 * ‖U p.1 p.2‖ ^ 2) := by rw [Finset.sum_product]
    _ ≤ Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ, scatW S p.1 p.2 * v p.1 p.2) *
          Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ, v p.1 p.2 * ‖U p.1 p.2‖ ^ 2) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun p => mul_nonneg (cgx_W_nonneg S _ _) (hv0 _ _))
          (fun p => mul_nonneg (hv0 _ _) (sq_nonneg _))
    _ = Real.sqrt (wEnergy S v * ∑ i, ∑ k, v i k * ‖U i k‖ ^ 2) := by
        rw [Finset.sum_product, Finset.sum_product, ← Real.sqrt_mul]
        · rfl
        · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
            mul_nonneg (cgx_W_nonneg S _ _) (hv0 _ _)

/-- The signed linear term: `Σ_ik 2F V Re(B̄U) ≤ 2K Σ_ik v |B||U|` for `|F||B| ≤ K|B|`,
`0 ≤ V ≤ v`. -/
private theorem cgx_cs1 (S U : Matrix ι ι ℂ) {F V v : ι → ι → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ i k, |F i k| * ‖(S - 1) i k‖ ≤ K * ‖(S - 1) i k‖) (hV0 : ∀ i k, 0 ≤ V i k)
    (hVv : ∀ i k, V i k ≤ v i k) :
    ∑ i, ∑ k, 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) * U i k).re ≤
      2 * K * ∑ i, ∑ k, v i k * (‖(S - 1) i k‖ * ‖U i k‖) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : |(starRingEnd ℂ ((S - 1) i k) * U i k).re| ≤ ‖(S - 1) i k‖ * ‖U i k‖ := by
    have := Complex.abs_re_le_norm (starRingEnd ℂ ((S - 1) i k) * U i k)
    rwa [norm_mul, Complex.norm_conj] at this
  have hV := hV0 i k
  have hU := norm_nonneg (U i k)
  have hB := norm_nonneg ((S - 1) i k)
  have hF0 := abs_nonneg (F i k)
  calc 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) * U i k).re
      = 2 * V i k * (F i k * (starRingEnd ℂ ((S - 1) i k) * U i k).re) := by ring
    _ ≤ 2 * V i k * (|F i k| * |(starRingEnd ℂ ((S - 1) i k) * U i k).re|) := by
        rw [← abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ 2 * V i k * (|F i k| * (‖(S - 1) i k‖ * ‖U i k‖)) := by gcongr
    _ = 2 * V i k * ((|F i k| * ‖(S - 1) i k‖) * ‖U i k‖) := by ring
    _ ≤ 2 * V i k * ((K * ‖(S - 1) i k‖) * ‖U i k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF i k) hU) (by positivity)
    _ ≤ 2 * v i k * ((K * ‖(S - 1) i k‖) * ‖U i k‖) := by gcongr; exact hVv i k
    _ = 2 * K * (v i k * (‖(S - 1) i k‖ * ‖U i k‖)) := by ring

/-- The diagonal bound of §41.1.5: `|Σ_l B̄_il (B diag(δ) B)_il| ≤ (5/2) D α_i` for symmetric
unitary `S` and `|δ_m| ≤ D`, `D > 0`. -/
private theorem cgx_op {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    (δ : ι → ℂ) {D : ℝ} (hD : 0 < D) (hδ : ∀ m, ‖δ m‖ ≤ D) (i : ι) :
    ‖∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) * Matrix.diagonal δ * (S - 1)) i l‖ ≤
      5 / 2 * D * scatAlpha S i := by
  set a : ι → ℂ := fun m => δ m * (S - 1) m i
  have hz : ∀ l, ((S - 1) * Matrix.diagonal δ * (S - 1)) i l = ((S - 1) *ᵥ a) l := fun l => by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.mulVec, dotProduct, a]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [cgx_B_symm hsym i m, cgx_B_symm hsym m l]; ring
  have ha : ∑ m, ‖a m‖ ^ 2 ≤ D ^ 2 * scatAlpha S i := by
    unfold scatAlpha
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    simp only [a, norm_mul, mul_pow]
    rw [scatW, cgx_B_symm hsym m i]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hδ m) 2) (sq_nonneg _)
  have hBa := cgx_t_B_bound hS a
  simp_rw [hz]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ l, ‖starRingEnd ℂ ((S - 1) i l) * ((S - 1) *ᵥ a) l‖ ≤
      (D * ‖(S - 1) i l‖ ^ 2 + ‖((S - 1) *ᵥ a) l‖ ^ 2 / D) / 2 := fun l => by
    rw [norm_mul, Complex.norm_conj]
    have h := sq_nonneg (D * ‖(S - 1) i l‖ - ‖((S - 1) *ᵥ a) l‖)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have e : (D * ‖(S - 1) i l‖ ^ 2 + ‖((S - 1) *ᵥ a) l‖ ^ 2 / D) =
        (D ^ 2 * ‖(S - 1) i l‖ ^ 2 + ‖((S - 1) *ᵥ a) l‖ ^ 2) / D := by field_simp
    rw [e, le_div_iff₀ hD]
    nlinarith
  calc ∑ l, ‖starRingEnd ℂ ((S - 1) i l) * ((S - 1) *ᵥ a) l‖
      ≤ ∑ l, (D * ‖(S - 1) i l‖ ^ 2 + ‖((S - 1) *ᵥ a) l‖ ^ 2 / D) / 2 :=
        Finset.sum_le_sum fun l _ => hpt l
    _ = (D * scatAlpha S i + (∑ l, ‖((S - 1) *ᵥ a) l‖ ^ 2) / D) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        rfl
    _ ≤ (D * scatAlpha S i + 4 * (D ^ 2 * scatAlpha S i) / D) / 2 := by
        gcongr
        exact hBa.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
    _ = 5 / 2 * D * scatAlpha S i := by field_simp; ring

end SiteSums

section Profile

/-- `w ≥ 0` for a positive profile. -/
private theorem cgx_w_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b r : ℝ) :
    0 ≤ profU ψ b r := by
  unfold profU; split_ifs
  · exact mul_nonneg (sq_nonneg _) (hψ.pos _).le
  · exact le_refl 0

/-- `ψ(log₂ r − b) ≤ ψ(log₂ v − b) e^{|log r − log v|}` for `β ≤ log 2/4`. -/
private theorem cgx_psi_ratio {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b r v : ℝ) :
    ψ (Real.logb 2 r - b) ≤ ψ (Real.logb 2 v - b) * Real.exp |Real.log r - Real.log v| := by
  have hl := hψ.lip (Real.logb 2 r - b) (Real.logb 2 v - b)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : |Real.logb 2 r - b - (Real.logb 2 v - b)| =
      |Real.log r - Real.log v| / Real.log 2 := by
    rw [show Real.logb 2 r - b - (Real.logb 2 v - b) = (Real.log r - Real.log v) / Real.log 2 by
      unfold Real.logb; ring, abs_div, abs_of_pos hlog2]
  have hb : β * |Real.logb 2 r - b - (Real.logb 2 v - b)| ≤ |Real.log r - Real.log v| := by
    rw [hd]
    have h0 : 0 ≤ |Real.log r - Real.log v| / Real.log 2 := by positivity
    calc β * (|Real.log r - Real.log v| / Real.log 2)
        ≤ Real.log 2 / 4 * (|Real.log r - Real.log v| / Real.log 2) :=
          mul_le_mul_of_nonneg_right hβ2 h0
      _ = |Real.log r - Real.log v| / 4 := by field_simp
      _ ≤ _ := by have := abs_nonneg (Real.log r - Real.log v); linarith
  have h1 : Real.log (ψ (Real.logb 2 r - b)) ≤
      Real.log (ψ (Real.logb 2 v - b)) + |Real.log r - Real.log v| := by
    have := (abs_le.mp hl).2; linarith
  calc ψ (Real.logb 2 r - b) = Real.exp (Real.log (ψ (Real.logb 2 r - b))) :=
        (Real.exp_log (hψ.pos _)).symm
    _ ≤ Real.exp (Real.log (ψ (Real.logb 2 v - b)) + |Real.log r - Real.log v|) :=
        Real.exp_le_exp.mpr h1
    _ = _ := by rw [Real.exp_add, Real.exp_log (hψ.pos _)]

/-- `w(r) v ≤ w(v) r` for `0 < r ≤ v`. -/
private theorem cgx_w_up {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r v : ℝ} (hr : 0 < r) (hrv : r ≤ v) : profU ψ b r * v ≤ profU ψ b v * r := by
  have hv : 0 < v := hr.trans_le hrv
  have hp := cgx_psi_ratio hψ hβ2 b r v
  have he : Real.exp |Real.log r - Real.log v| = v / r := by
    rw [abs_of_nonpos (by linarith [Real.log_le_log hr hrv]), neg_sub,
      ← Real.log_div hv.ne' hr.ne', Real.exp_log (div_pos hv hr)]
  rw [he] at hp
  unfold profU
  rw [ite_eq_left hr, ite_eq_left hv]
  calc r ^ 2 * ψ (Real.logb 2 r - b) * v ≤ r ^ 2 * (ψ (Real.logb 2 v - b) * (v / r)) * v := by
        gcongr
    _ = v ^ 2 * ψ (Real.logb 2 v - b) * r := by field_simp

/-- `w(r) v³ ≤ w(v) r³` for `0 < v ≤ r`. -/
private theorem cgx_w_down {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r v : ℝ} (hv : 0 < v) (hvr : v ≤ r) :
    profU ψ b r * v ^ 3 ≤ profU ψ b v * r ^ 3 := by
  have hr : 0 < r := hv.trans_le hvr
  have hp := cgx_psi_ratio hψ hβ2 b r v
  have he : Real.exp |Real.log r - Real.log v| = r / v := by
    rw [abs_of_nonneg (by linarith [Real.log_le_log hv hvr]),
      ← Real.log_div hr.ne' hv.ne', Real.exp_log (div_pos hr hv)]
  rw [he] at hp
  unfold profU
  rw [ite_eq_left hr, ite_eq_left hv]
  calc r ^ 2 * ψ (Real.logb 2 r - b) * v ^ 3 ≤
        r ^ 2 * (ψ (Real.logb 2 v - b) * (r / v)) * v ^ 3 := by gcongr
    _ = v ^ 2 * ψ (Real.logb 2 v - b) * r ^ 3 := by field_simp

/-- `w` is nondecreasing on `[0, ∞)`. -/
private theorem cgx_w_mono {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {x y : ℝ} (hxy : x ≤ y) : profU ψ b x ≤ profU ψ b y := by
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    have h := cgx_w_up hψ hβ2 b hx hxy
    have h2 : profU ψ b y * x ≤ profU ψ b y * y :=
      mul_le_mul_of_nonneg_left hxy (cgx_w_nonneg hψ b y)
    exact le_of_mul_le_mul_right (h.trans h2) hy
  · have : profU ψ b x = 0 := by unfold profU; rw [ite_eq_right hx]
    rw [this]; exact cgx_w_nonneg hψ b y

/-- `w(c) ≤ 8(w(x) + w(y))` for `c ≤ x + y`. -/
private theorem cgx_w_tri {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {x y c : ℝ} (hc : c ≤ x + y) :
    profU ψ b c ≤ 8 * (profU ψ b x + profU ψ b y) := by
  set M := max x y
  have hM : profU ψ b M ≤ profU ψ b x + profU ψ b y := by
    rcases max_choice x y with h | h
    · rw [show M = x from h]; linarith [cgx_w_nonneg hψ b y]
    · rw [show M = y from h]; linarith [cgx_w_nonneg hψ b x]
  have hM0 := cgx_w_nonneg hψ b M
  suffices profU ψ b c ≤ 8 * profU ψ b M by linarith
  rcases le_or_gt c M with h | h
  · linarith [cgx_w_mono hψ hβ2 b h]
  · have hxM : x ≤ M := le_max_left x y
    have hyM : y ≤ M := le_max_right x y
    have hMpos : 0 < M := by linarith
    have hd := cgx_w_down hψ hβ2 b hMpos h.le
    have hc3 : c ^ 3 ≤ (2 * M) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have : profU ψ b c * M ^ 3 ≤ 8 * profU ψ b M * M ^ 3 := by
      calc profU ψ b c * M ^ 3 ≤ profU ψ b M * c ^ 3 := hd
        _ ≤ profU ψ b M * (2 * M) ^ 3 := mul_le_mul_of_nonneg_left hc3 hM0
        _ = 8 * profU ψ b M * M ^ 3 := by ring
    exact le_of_mul_le_mul_right this (by positivity)

end Profile

section SiteSumsN

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `w(r) = 0` for `r ≤ 0`. -/
private theorem cgx_w_zero (ψ : ℝ → ℝ) (b : ℝ) {r : ℝ} (hr : ¬ 0 < r) : profU ψ b r = 0 := by
  unfold profU; rw [ite_eq_right hr]

/-- `Σ_k f_k = Σ_{k : r_ik > 0} f_k` when `f_k = 0` for `r_ik = 0`. -/
private theorem cgx_sum_filter (i : Site N) (f : Site N → ℝ)
    (hf : ∀ k, ¬ 0 < ‖siteVec N i - siteVec N k‖ → f k = 0) :
    ∑ k, f k = ∑ k ∈ Finset.univ.filter (fun k => 0 < ‖siteVec N i - siteVec N k‖), f k := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by split_ifs with h; exacts [rfl, hf k h]

/-- `Σ_j P_ij ≤ 1`. -/
private theorem cgx_P_sum_le (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    ∑ j, scatP S i j ≤ 1 := by
  by_cases h : scatAlpha S i = 0
  · simp [scatP, h]
  · rw [cgx_sumP S h]

/-- `α_j q_ij = P_ij` for symmetric `S`. -/
private theorem cgx_alpha_q {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) (i j : Site N) :
    scatAlpha S j * wQ (scatW S) i j = scatP S i j := by
  unfold wQ wAlpha scatP
  change scatAlpha S j * (scatW S i j / (scatAlpha S i * scatAlpha S j)) =
    scatW S i j / scatAlpha S i
  by_cases hj : scatAlpha S j = 0
  · have : scatW S i j = 0 := by
      rw [cgx_W_symm hsym]
      exact le_antisymm (hj ▸ cgx_W_le_alpha S j i) (cgx_W_nonneg S j i)
    rw [hj, this]; simp
  · by_cases hi : scatAlpha S i = 0
    · rw [hi]; simp
    · field_simp

/-- The row-argument terms summed over all triangles (§43.3.5): with `Λ_u u ≤ 1`, the dyadic
bound (43.27) and the diagonal bound of §41.1.5, at most `2C Σ v|B||U₀| + 5D d(v)`. -/
private theorem cgx_sum_lin2 {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hsym : Sᵀ = S) (δ : Site N → ℂ) {D : ℝ} (hD : 0 < D) (hδ : ∀ m, ‖δ m‖ ≤ D)
    (G : Site N → ℝ) (hG : ∀ i, 0 ≤ G i) (w : ℝ → ℝ) (hw0 : ∀ t, 0 ≤ w t)
    (hwz : ∀ t, ¬ 0 < t → w t = 0) (V : Site N → Site N → ℝ) (hV0 : ∀ i k, 0 ≤ V i k)
    (hVw : ∀ i k, V i k ≤ G i * w ‖siteVec N i - siteVec N k‖) (Λu : Site N → Site N → ℝ)
    (hΛ0 : ∀ i k, 0 ≤ Λu i k)
    (hΛ1 : ∀ i k, Λu i k * rowU S ‖siteVec N i - siteVec N k‖ i ≤ 1) {Cdy : ℝ}
    (hdy : ∀ i (v : ℝ), 0 ≤ v → ∑ k ∈ Finset.univ.filter
        (fun k => 0 < ‖siteVec N i - siteVec N k‖), scatP S i k *
          w ‖siteVec N i - siteVec N k‖ * phiR ‖siteVec N i - siteVec N k‖ v /
            rowU S ‖siteVec N i - siteVec N k‖ i ≤ Cdy * w v) :
    ∑ j, ∑ i, ∑ k, V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
        (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * δ j * (S - 1) j l) *
          ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ -
            rowU S ‖siteVec N i - siteVec N k‖ i : ℝ) : ℂ)).re ≤
      2 * Cdy * ∑ i, ∑ l, G i * w ‖siteVec N i - siteVec N l‖ *
          (‖(S - 1) i l‖ * ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i l‖) +
        5 * D * wEnergy S (fun i k => G i * w ‖siteVec N i - siteVec N k‖) := by
  set U := (S - 1) * Matrix.diagonal δ * (S - 1) with hU
  set r : Site N → Site N → ℝ := fun a d => ‖siteVec N a - siteVec N d‖ with hr
  set u : Site N → Site N → ℝ := fun i k => rowU S (r i k) i with hu
  set φ : Site N → Site N → Site N → ℝ := fun i k l => phiR (r i k) (r i l) with hφ
  -- the sum over the closing site forms `U₀`
  have hswap : ∀ i k, ∑ j, V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
      (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * δ j * (S - 1) j l) *
        ((φ i k l - u i k : ℝ) : ℂ)).re =
      V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
        (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l * ((φ i k l - u i k : ℝ) : ℂ)).re := by
    intro i k
    rw [← Finset.mul_sum, ← Complex.re_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    simp only [hU]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  have hpt : ∀ i k, V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
      (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l * ((φ i k l - u i k : ℝ) : ℂ)).re ≤
      2 * G i * (∑ l, ‖(S - 1) i l‖ * ‖U i l‖ *
        (scatP S i k * w (r i k) * φ i k l / u i k)) +
      5 * D * (scatW S i k * (G i * w (r i k))) := by
    intro i k
    have hα0 := cgx_alpha_nonneg S i
    have hP0 := cgx_P_nonneg S i k
    have hW0 := cgx_W_nonneg S i k
    have hu0 : 0 ≤ u i k := Finset.sum_nonneg fun l _ =>
      mul_nonneg (cgx_P_nonneg S i l) (cgx_phi_mem _ _).1
    have hsplit : (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l * ((φ i k l - u i k : ℝ) : ℂ)).re ≤
        (∑ l, ‖(S - 1) i l‖ * ‖U i l‖ * φ i k l) +
          u i k * ‖∑ l, starRingEnd ℂ ((S - 1) i l) * U i l‖ := by
      have e : ∑ l, starRingEnd ℂ ((S - 1) i l) * U i l * ((φ i k l - u i k : ℝ) : ℂ) =
          (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l * ((φ i k l : ℝ) : ℂ)) -
            ((u i k : ℝ) : ℂ) * ∑ l, starRingEnd ℂ ((S - 1) i l) * U i l := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by push_cast; ring
      rw [e, Complex.sub_re, Complex.re_ofReal_mul]
      have h1 : (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l * ((φ i k l : ℝ) : ℂ)).re ≤
          ∑ l, ‖(S - 1) i l‖ * ‖U i l‖ * φ i k l := by
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        refine (Complex.re_le_norm _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (cgx_phi_mem _ _).1]
      have h2 : -(u i k * (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l).re) ≤
          u i k * ‖∑ l, starRingEnd ℂ ((S - 1) i l) * U i l‖ := by
        have := Complex.abs_re_le_norm (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l)
        have := neg_abs_le (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l).re
        nlinarith
      linarith
    have ha0 : 0 ≤ V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) := by
      have := hV0 i k; have := hΛ0 i k; positivity
    have hop := cgx_op hS hsym δ hD hδ i
    -- the `u` part
    have hA : V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
        (u i k * ‖∑ l, starRingEnd ℂ ((S - 1) i l) * U i l‖) ≤
        5 * D * (scatW S i k * (G i * w (r i k))) := by
      have h1 : (2 / scatAlpha S i) * ‖∑ l, starRingEnd ℂ ((S - 1) i l) * U i l‖ ≤ 5 * D := by
        rcases hα0.eq_or_lt with h | h
        · rw [← h, div_zero, zero_mul]; positivity
        · rw [div_mul_eq_mul_div, div_le_iff₀ h]; nlinarith
      have h2 : Λu i k * u i k ≤ 1 := hΛ1 i k
      have h3 : V i k * scatW S i k ≤ scatW S i k * (G i * w (r i k)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hVw i k) hW0
      have h4 : 0 ≤ (2 / scatAlpha S i) * ‖∑ l, starRingEnd ℂ ((S - 1) i l) * U i l‖ := by
        positivity
      calc V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
            (u i k * ‖∑ l, starRingEnd ℂ ((S - 1) i l) * U i l‖)
          = (V i k * scatW S i k) * (Λu i k * u i k) *
              ((2 / scatAlpha S i) * ‖∑ l, starRingEnd ℂ ((S - 1) i l) * U i l‖) := by ring
        _ ≤ (scatW S i k * (G i * w (r i k))) * 1 * (5 * D) := by
            have hVk := hV0 i k
            have hGw : 0 ≤ scatW S i k * (G i * w (r i k)) := by
              have := hG i; have := hw0 (r i k); positivity
            exact mul_le_mul (mul_le_mul h3 h2 (mul_nonneg (hΛ0 i k) hu0) hGw) h1 h4
              (by positivity)
        _ = 5 * D * (scatW S i k * (G i * w (r i k))) := by ring
    -- the `φ` part
    have hB : V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
        ∑ l, ‖(S - 1) i l‖ * ‖U i l‖ * φ i k l ≤
        2 * G i * ∑ l, ‖(S - 1) i l‖ * ‖U i l‖ *
          (scatP S i k * w (r i k) * φ i k l / u i k) := by
      have eW : V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) =
          2 * V i k * scatP S i k * Λu i k := by unfold scatP; ring
      rw [eW, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have hφ0 := (cgx_phi_mem (r i k) (r i l)).1
      rcases hu0.eq_or_lt with h | h
      · -- `u = 0` kills the row on the support of `φ`
        have hz : scatP S i k * (‖(S - 1) i l‖ * φ i k l) = 0 := by
          rcases hα0.eq_or_lt with ha | ha
          · have : scatP S i k = 0 := by unfold scatP; rw [← ha, div_zero]
            rw [this, zero_mul]
          · have hsum : ∑ m, scatP S i m * φ i k m = 0 := h.symm
            have hl := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
              mul_nonneg (cgx_P_nonneg S i m) (cgx_phi_mem _ _).1).1 hsum l (Finset.mem_univ l)
            have : ‖(S - 1) i l‖ * φ i k l = 0 := by
              rcases mul_eq_zero.1 hl with h1 | h1
              · unfold scatP at h1
                have : scatW S i l = 0 := by
                  rcases div_eq_zero_iff.1 h1 with h2 | h2
                  · exact h2
                  · exact absurd h2 ha.ne'
                unfold scatW at this
                rw [norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this), norm_zero, zero_mul]
              · change ‖(S - 1) i l‖ * phiR (r i k) (r i l) = 0
                rw [h1, mul_zero]
            rw [this, mul_zero]
        rw [← h, div_zero, mul_zero, mul_zero]
        calc 2 * V i k * scatP S i k * Λu i k * (‖(S - 1) i l‖ * ‖U i l‖ * φ i k l)
            = 2 * V i k * Λu i k * ‖U i l‖ * (scatP S i k * (‖(S - 1) i l‖ * φ i k l)) := by
              ring
          _ = 0 := by rw [hz, mul_zero]
          _ ≤ 0 := le_rfl
      · have hΛu : Λu i k ≤ 1 / u i k := by rw [le_div_iff₀ h]; exact hΛ1 i k
        have h0 : 0 ≤ ‖(S - 1) i l‖ * ‖U i l‖ * φ i k l := by positivity
        calc 2 * V i k * scatP S i k * Λu i k * (‖(S - 1) i l‖ * ‖U i l‖ * φ i k l)
            ≤ 2 * (G i * w (r i k)) * scatP S i k * (1 / u i k) *
                (‖(S - 1) i l‖ * ‖U i l‖ * φ i k l) := by
              have := hV0 i k; have := hΛ0 i k; have := hG i; have := hw0 (r i k)
              gcongr
              exact hVw i k
          _ = 2 * G i * (‖(S - 1) i l‖ * ‖U i l‖ *
                (scatP S i k * w (r i k) * φ i k l / u i k)) := by ring
    have := mul_le_mul_of_nonneg_left hsplit ha0
    nlinarith [hA, hB]
  -- sum over `i, k`
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, ∑ k, V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
          (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * δ j * (S - 1) j l) *
            ((φ i k l - u i k : ℝ) : ℂ)).re
      = ∑ i, ∑ k, V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
          (∑ l, starRingEnd ℂ ((S - 1) i l) * U i l * ((φ i k l - u i k : ℝ) : ℂ)).re := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => hswap i k
    _ ≤ ∑ i, ∑ k, (2 * G i * (∑ l, ‖(S - 1) i l‖ * ‖U i l‖ *
          (scatP S i k * w (r i k) * φ i k l / u i k)) +
          5 * D * (scatW S i k * (G i * w (r i k)))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
    _ = (∑ i, 2 * G i * ∑ l, ‖(S - 1) i l‖ * ‖U i l‖ *
          ∑ k, scatP S i k * w (r i k) * φ i k l / u i k) +
        5 * D * wEnergy S (fun i k => G i * w (r i k)) := by
        unfold wEnergy
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 1
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
    _ ≤ (∑ i, 2 * G i * ∑ l, ‖(S - 1) i l‖ * ‖U i l‖ * (Cdy * w (r i l))) +
        5 * D * wEnergy S (fun i k => G i * w (r i k)) := by
        gcongr with i _ l _
        · have := hG i; positivity
        · rw [cgx_sum_filter i _ fun k hk => by
            simp only [hr] at hk ⊢; rw [hwz _ hk]; simp]
          exact hdy i (r i l) (norm_nonneg _)
    _ = 2 * Cdy * (∑ i, ∑ l, G i * w (r i l) * (‖(S - 1) i l‖ * ‖U i l‖)) +
        5 * D * wEnergy S (fun i k => G i * w (r i k)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring

/-- The constant costs summed over all triangles: `Σ_jik W_ij P_jk v_ik ≤ 8 E + 16 d(w)`, with
`E` the replacement errors of §43.3.2 and `w_ik = g_i w(r_ik)`, from `w(r_ik) ≤ 8(w(r_ij) +
w(r_jk))`. -/
private theorem cgx_sum_cst {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) (G : Site N → ℝ)
    (hG : ∀ i, 0 ≤ G i) (w : ℝ → ℝ) (hw0 : ∀ t, 0 ≤ w t)
    (hwt : ∀ i j k : Site N, w ‖siteVec N i - siteVec N k‖ ≤
      8 * (w ‖siteVec N i - siteVec N j‖ + w ‖siteVec N j - siteVec N k‖))
    (V : Site N → Site N → ℝ) :
    ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * V i k ≤
      8 * (∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
        (|V i k - G j * w ‖siteVec N i - siteVec N k‖| +
          |V i j - G j * w ‖siteVec N i - siteVec N j‖| +
          |V j k - G j * w ‖siteVec N j - siteVec N k‖| +
          |G i - G j| * (w ‖siteVec N i - siteVec N j‖ + w ‖siteVec N j - siteVec N k‖ +
            w ‖siteVec N i - siteVec N k‖))) +
        16 * wEnergy S (fun i k => G i * w ‖siteVec N i - siteVec N k‖) := by
  set r : Site N → Site N → ℝ := fun a d => ‖siteVec N a - siteVec N d‖ with hr
  have hpt : ∀ j i k, scatAlpha S j * scatP S j i * scatP S j k * V i k ≤
      8 * (scatW S i j * scatP S j k *
        (|V i k - G j * w (r i k)| + |V i j - G j * w (r i j)| + |V j k - G j * w (r j k)| +
          |G i - G j| * (w (r i j) + w (r j k) + w (r i k)))) +
      8 * (scatAlpha S j * scatP S j i * scatP S j k * (G i * w (r i j))) +
      8 * (scatAlpha S j * scatP S j i * scatP S j k * (G j * w (r j k))) := by
    intro j i k
    rw [cgx_WP hsym j i k]
    set Q := scatAlpha S j * scatP S j i * scatP S j k
    have hQ : 0 ≤ Q := cgx_Q_nonneg S j i k
    have h1 : V i k ≤ |V i k - G j * w (r i k)| + G j * w (r i k) := by
      have := le_abs_self (V i k - G j * w (r i k)); linarith
    have h2 : G j * w (r i k) ≤ 8 * (G j * w (r i j)) + 8 * (G j * w (r j k)) := by
      have := mul_le_mul_of_nonneg_left (hwt i j k) (hG j); linarith
    have h3 : G j * w (r i j) ≤ G i * w (r i j) + |G i - G j| * w (r i j) := by
      have := neg_abs_le (G i - G j)
      have := mul_le_mul_of_nonneg_right (show G j ≤ G i + |G i - G j| by linarith)
        (hw0 (r i j))
      linarith
    have hb : |V i k - G j * w (r i k)| + |G i - G j| * w (r i j) ≤
        |V i k - G j * w (r i k)| + |V i j - G j * w (r i j)| + |V j k - G j * w (r j k)| +
          |G i - G j| * (w (r i j) + w (r j k) + w (r i k)) := by
      have := abs_nonneg (V i j - G j * w (r i j))
      have := abs_nonneg (V j k - G j * w (r j k))
      have := mul_nonneg (abs_nonneg (G i - G j)) (add_nonneg (hw0 (r j k)) (hw0 (r i k)))
      nlinarith
    have hb0 : 0 ≤ |V i k - G j * w (r i k)| := abs_nonneg _
    have hc0 : 0 ≤ |G i - G j| * w (r i j) := mul_nonneg (abs_nonneg _) (hw0 _)
    have := mul_le_mul_of_nonneg_left hb hQ
    have := mul_le_mul_of_nonneg_left h1 hQ
    have := mul_le_mul_of_nonneg_left h2 hQ
    have := mul_le_mul_of_nonneg_left h3 hQ
    nlinarith
  calc _ ≤ ∑ j, ∑ i, ∑ k, (8 * (scatW S i j * scatP S j k *
        (|V i k - G j * w (r i k)| + |V i j - G j * w (r i j)| + |V j k - G j * w (r j k)| +
          |G i - G j| * (w (r i j) + w (r j k) + w (r i k)))) +
        8 * (scatAlpha S j * scatP S j i * scatP S j k * (G i * w (r i j))) +
        8 * (scatAlpha S j * scatP S j i * scatP S j k * (G j * w (r j k)))) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          hpt j i k
    _ = _ := by
        have e1 : ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (G i * w (r i j)) =
            wEnergy S (fun i k => G i * w (r i k)) := by
          unfold wEnergy
          simp_rw [cgx_sum_PP_left S _ (fun i => G _ * w (r i _))]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [cgx_W_symm hsym]
        have e2 : ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (G j * w (r j k)) =
            wEnergy S (fun i k => G i * w (r i k)) := by
          unfold wEnergy
          exact Finset.sum_congr rfl fun j _ => cgx_sum_PP_right S j (fun k => G j * w (r j k))
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [e1, e2]; ring

/-- The angular costs summed over all triangles: `Σ_jik ω_j|μ_j| W_ij P_jk v_ik ≤ J`. -/
private theorem cgx_sum_mu (S : Matrix (Site N) (Site N) ℂ) (ω : Site N → ℝ)
    (hω0 : ∀ j, 0 ≤ ω j) (μ : Site N → ℂ) (V v : Site N → Site N → ℝ)
    (hVv : ∀ i k, V i k ≤ v i k) (hv0 : ∀ i k, 0 ≤ v i k) :
    ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * scatP S j i * scatP S j k * V i k) ≤
      ∑ j, ω j * ‖μ j‖ * ((∑ k, scatW S j k * v j k) +
        scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) := by
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hω0 j) (norm_nonneg _))
  have h0 : 0 ≤ ∑ k, scatW S j k * v j k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (cgx_W_nonneg S j k) (hv0 j k)
  have h1 : ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * V i k ≤
      scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (hVv i k) (cgx_Q_nonneg S j i k)
    linarith
  linarith

/-- The feed errors summed over all triangles (§43.3.5): with (43.27),
`Σ_jik α_j W_ik(q_ij(1 + A_ij/u_ik) + q_kj) v_ik ≤ 2 d(w) + C(2 d(w) + E₃)`, with
`E₃ = Σ_ij W_ij |g_i − g_j|(E_i + E_j)` and `w_ik = g_i w(r_ik)`. -/
private theorem cgx_sum_err {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) (G : Site N → ℝ)
    (hG : ∀ i, 0 ≤ G i) (w : ℝ → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hwz : ∀ t, ¬ 0 < t → w t = 0)
    (V : Site N → Site N → ℝ) (hV0 : ∀ i k, 0 ≤ V i k)
    (hVw : ∀ i k, V i k ≤ G i * w ‖siteVec N i - siteVec N k‖) {Cdy : ℝ} (hC : 0 ≤ Cdy)
    (hdy : ∀ i j, ∑ k ∈ Finset.univ.filter (fun k => 0 < ‖siteVec N i - siteVec N k‖),
        scatP S i k * w ‖siteVec N i - siteVec N k‖ *
          rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i ≤
        Cdy * (w ‖siteVec N i - siteVec N j‖ + ∑ k, scatP S j k * w ‖siteVec N j - siteVec N k‖)) :
    ∑ j, ∑ i, ∑ k, scatAlpha S j * (scatW S i k * (wQ (scatW S) i j *
        (1 + rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i) +
        wQ (scatW S) k j) * V i k) ≤
      2 * wEnergy S (fun i k => G i * w ‖siteVec N i - siteVec N k‖) +
        Cdy * (2 * wEnergy S (fun i k => G i * w ‖siteVec N i - siteVec N k‖) +
          ∑ i, ∑ j, scatW S i j * |G i - G j| *
            ((∑ k, scatP S i k * w ‖siteVec N i - siteVec N k‖) +
              ∑ k, scatP S j k * w ‖siteVec N j - siteVec N k‖)) := by
  set r : Site N → Site N → ℝ := fun a d => ‖siteVec N a - siteVec N d‖ with hr
  set Ar : Site N → Site N → Site N → ℝ := fun i j k => rowA S (r i k) i j / rowU S (r i k) i
  set E : Site N → ℝ := fun i => ∑ k, scatP S i k * w (r i k) with hE
  set D := wEnergy S (fun i k => G i * w (r i k)) with hD
  have hA0 : ∀ i j k, 0 ≤ Ar i j k := fun i j k => div_nonneg
    (Finset.sum_nonneg fun l _ => mul_nonneg (cgx_P_nonneg S j l) (cgx_phi_mem _ _).1)
    (Finset.sum_nonneg fun l _ => mul_nonneg (cgx_P_nonneg S i l) (cgx_phi_mem _ _).1)
  have hE0 : ∀ i, 0 ≤ E i := fun i => Finset.sum_nonneg fun k _ =>
    mul_nonneg (cgx_P_nonneg S i k) (hw0 _)
  have hWV : ∀ i k, 0 ≤ scatW S i k * V i k := fun i k => mul_nonneg (cgx_W_nonneg S i k) (hV0 i k)
  -- `α_j q_ij = P_ij`
  have e1 : ∀ j i k, scatAlpha S j * (scatW S i k * (wQ (scatW S) i j * (1 + Ar i j k) +
      wQ (scatW S) k j) * V i k) =
      scatW S i k * V i k * (scatP S i j + scatP S k j) +
        scatP S i j * (scatW S i k * V i k * Ar i j k) := fun j i k => by
    have h1 := cgx_alpha_q hsym i j
    have h2 := cgx_alpha_q hsym k j
    rw [← h1, ← h2]; ring
  change ∑ j, ∑ i, ∑ k, scatAlpha S j * (scatW S i k * (wQ (scatW S) i j * (1 + Ar i j k) +
      wQ (scatW S) k j) * V i k) ≤
    2 * D + Cdy * (2 * D + ∑ i, ∑ j, scatW S i j * |G i - G j| * (E i + E j))
  simp_rw [e1, Finset.sum_add_distrib]
  -- the plain part
  have hP1 : ∑ j, ∑ i, ∑ k, scatW S i k * V i k * (scatP S i j + scatP S k j) ≤ 2 * D := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ j, ∑ k, scatW S i k * V i k * (scatP S i j + scatP S k j)
        = ∑ i, ∑ k, scatW S i k * V i k * ((∑ j, scatP S i j) + ∑ j, scatP S k j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ i, ∑ k, scatW S i k * V i k * 2 := by
          gcongr with i _ k _
          · exact hWV i k
          · linarith [cgx_P_sum_le S i, cgx_P_sum_le S k]
      _ ≤ ∑ i, ∑ k, scatW S i k * (G i * w (r i k)) * 2 := by
          gcongr with i _ k _
          · exact cgx_W_nonneg S i k
          · exact hVw i k
      _ = 2 * D := by
          rw [hD]; unfold wEnergy; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  -- the dyadic part
  have hrow : ∀ i j, ∑ k, scatW S i k * V i k * Ar i j k ≤
      scatAlpha S i * G i * (Cdy * (w (r i j) + E j)) := by
    intro i j
    calc ∑ k, scatW S i k * V i k * Ar i j k
        ≤ ∑ k, scatAlpha S i * G i * (scatP S i k * w (r i k) * rowA S (r i k) i j /
            rowU S (r i k) i) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := hVw i k
          have hW : scatW S i k = scatAlpha S i * scatP S i k := (cgx_alphaP S i k).symm
          rw [hW]
          have h0 : 0 ≤ scatAlpha S i * scatP S i k * Ar i j k :=
            mul_nonneg (mul_nonneg (cgx_alpha_nonneg S i) (cgx_P_nonneg S i k)) (hA0 i j k)
          calc scatAlpha S i * scatP S i k * V i k * Ar i j k
              = scatAlpha S i * scatP S i k * Ar i j k * V i k := by ring
            _ ≤ scatAlpha S i * scatP S i k * Ar i j k * (G i * w (r i k)) :=
                mul_le_mul_of_nonneg_left this h0
            _ = _ := by simp only [Ar]; ring
      _ = scatAlpha S i * G i * ∑ k ∈ Finset.univ.filter (fun k => 0 < r i k),
            scatP S i k * w (r i k) * rowA S (r i k) i j / rowU S (r i k) i := by
          rw [← Finset.mul_sum]
          congr 1
          exact cgx_sum_filter i _ fun k hk => by
            simp only [hr] at hk ⊢; rw [hwz _ hk]; simp
      _ ≤ scatAlpha S i * G i * (Cdy * (w (r i j) + E j)) :=
          mul_le_mul_of_nonneg_left (hdy i j)
            (mul_nonneg (cgx_alpha_nonneg S i) (hG i))
  have hP2 : ∑ j, ∑ i, ∑ k, scatP S i j * (scatW S i k * V i k * Ar i j k) ≤
      Cdy * (2 * D + ∑ i, ∑ j, scatW S i j * |G i - G j| * (E i + E j)) := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ j, ∑ k, scatP S i j * (scatW S i k * V i k * Ar i j k)
        ≤ ∑ i, ∑ j, scatP S i j * (scatAlpha S i * G i * (Cdy * (w (r i j) + E j))) := by
          gcongr with i _ j _
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow i j) (cgx_P_nonneg S i j)
      _ = Cdy * ((∑ i, ∑ j, scatW S i j * (G i * w (r i j))) +
            ∑ i, ∑ j, scatW S i j * G i * E j) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← cgx_alphaP S i j]; ring
      _ ≤ Cdy * (2 * D + ∑ i, ∑ j, scatW S i j * |G i - G j| * (E i + E j)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          have hD1 : ∑ i, ∑ j, scatW S i j * (G i * w (r i j)) = D := rfl
          have hGE : ∑ i, ∑ j, scatW S i j * G j * E j = D := by
            rw [Finset.sum_comm, hD]; unfold wEnergy
            refine Finset.sum_congr rfl fun j _ => ?_
            have e : ∑ i, scatW S i j * G j * E j = scatAlpha S j * G j * E j := by
              unfold scatAlpha; rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by rw [cgx_W_symm hsym]
            rw [e, hE]; simp only
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← cgx_alphaP S j k]; ring
          have hcmp : ∑ i, ∑ j, scatW S i j * G i * E j ≤
              (∑ i, ∑ j, scatW S i j * G j * E j) +
                ∑ i, ∑ j, scatW S i j * |G i - G j| * (E i + E j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            have hW := cgx_W_nonneg S i j
            have h1 : G i ≤ G j + |G i - G j| := by
              have := le_abs_self (G i - G j); linarith
            have := mul_le_mul_of_nonneg_left h1 hW
            have := mul_le_mul_of_nonneg_right this (hE0 j)
            have := mul_nonneg (mul_nonneg hW (abs_nonneg (G i - G j))) (hE0 i)
            nlinarith
          linarith
  linarith

/-- The right-weight terms summed over all triangles: `Σ_jik ω_j (32/31)² v_ik F_j ≤
2(32/31)² d(w)`, from `Σ_j F_j ≤ 2W_ik`. -/
private theorem cgx_sum_rw (S : Matrix (Site N) (Site N) ℂ) (ω : Site N → ℝ)
    (hω0 : ∀ j, 0 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1) {ϑ : ℝ} (hϑ : 0 < ϑ) (V v : Site N → Site N → ℝ)
    (hV0 : ∀ i k, 0 ≤ V i k) (hVv : ∀ i k, V i k ≤ v i k) :
    ∑ j, ∑ i, ∑ k, ω j * (32 / 31) ^ 2 * V i k * (scatW S i k *
        (scatW S i j / ∑ l, scatW S i l) *
        ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N j‖ +
            (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
              ∑ l, scatW S i l) /
          (ϑ + (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖
              ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l))) ≤
      2 * (32 / 31) ^ 2 * wEnergy S v := by
  rw [Finset.sum_comm]
  unfold wEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  set φ : Site N → ℝ := fun l => phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖
  have hφ0 : ∀ l, 0 ≤ φ l := fun l => (cgx_phi_mem _ _).1
  have hφ1 : ∀ l, φ l ≤ 1 := fun l => (cgx_phi_mem _ _).2
  have hX0 : ∀ l, 0 ≤ scatW S i l := fun l => cgx_W_nonneg S i l
  have hF0 : ∀ j, 0 ≤ scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
      ((φ j + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l) /
        (ϑ + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l)) := fun j => by
    have := (cgx_avg hX0 hφ0 hφ1).1
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hX0 l
    have := hX0 k; have := hX0 j; have := hφ0 j
    positivity
  have hs := cgx_rw_sum hφ0 hϑ k hX0
  calc ∑ j, ω j * (32 / 31) ^ 2 * V i k * (scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
        ((φ j + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l) /
          (ϑ + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l)))
      ≤ ∑ j, (32 / 31) ^ 2 * v i k * (scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
        ((φ j + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l) /
          (ϑ + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l))) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hF0 j)
        have := hV0 i k; have := hVv i k; have := hω0 j; have := hω1 j
        have h1 : ω j * V i k ≤ v i k := by nlinarith
        nlinarith
    _ = (32 / 31) ^ 2 * v i k * ∑ j, scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
        ((φ j + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l) /
          (ϑ + (∑ l, scatW S i l * φ l) / ∑ l, scatW S i l)) := by rw [Finset.mul_sum]
    _ ≤ (32 / 31) ^ 2 * v i k * (2 * scatW S i k) :=
        mul_le_mul_of_nonneg_left hs (by have := (hV0 i k).trans (hVv i k); positivity)
    _ = 2 * (32 / 31) ^ 2 * (scatW S i k * v i k) := by ring

end SiteSumsN

section Kernel

/-- The box `[0, N)²` has finite area. -/
private theorem cgx_box_fin (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  rw [torusBox, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top

/-- `g = λ_{L₀} ∗ π` of §43.3.1 is a torus density with `‖g‖_∞ ≤ 64 L₀⁻²` for `0 < L₀ ≤ N`. -/
private theorem cgx_clipG_density (N : ℕ) [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] : TorusDensity N 64 L₀ (clipG N L₀ π) := by
  have hd := stageG_density N hL hLN
  have hbd : ∀ z, ‖stageG N L₀ z‖ ≤ 64 / L₀ ^ 2 := fun z => by
    rw [Real.norm_of_nonneg (hd.nonneg z)]; exact hd.le z
  have hmz : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => stageG N L₀ (p.1 - p.2) :=
    hd.meas.comp (measurable_fst.sub measurable_snd)
  have hint : ∀ z, Integrable (fun a => stageG N L₀ (z - a)) π := fun z =>
    Integrable.of_bound (hd.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (64 / L₀ ^ 2) (ae_of_all _ fun a => hbd _)
  refine ⟨?_, fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · unfold clipG
    exact (hmz.stronglyMeasurable.integral_prod_right' (ν := π)).measurable
  · exact integral_nonneg fun a => hd.nonneg _
  · unfold clipG
    calc ∫ a, stageG N L₀ (z - a) ∂π ≤ ∫ _a, 64 / L₀ ^ 2 ∂π :=
          integral_mono (hint z) (integrable_const _) fun a => hd.le _
      _ = 64 / L₀ ^ 2 := by simp
  · unfold clipG
    constructor
    · refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [show z + ((N : ℝ), 0) - a = z - a + ((N : ℝ), 0) by abel]
      exact (hd.periodic _).1
    · refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [show z + (0, (N : ℝ)) - a = z - a + (0, (N : ℝ)) by abel]
      exact (hd.periodic _).2
  · unfold clipG
    have := cgx_box_fin N
    have hI : Integrable (Function.uncurry fun z a => stageG N L₀ (z - a))
        ((volume.restrict (torusBox N)).prod π) :=
      Integrable.of_bound hmz.aestronglyMeasurable (64 / L₀ ^ 2)
        (ae_of_all _ fun p => hbd _)
    rw [integral_integral_swap hI]
    simp_rw [← sphereLam_eq_stageG]
    simp [sphereLam_integral N hL]

/-- The centre kernel `G` of (43.29) is a spread kernel at scale `2^m` with constant `15`. -/
private theorem cgx_spread {N m : ℕ} [NeZero N] {L₀ : ℝ} {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] (hmL : (2 : ℝ) ^ m ≤ L₀) (hLN : L₀ ≤ N) :
    IsSpreadKernel N 15 (2 ^ m) fun y i => gKer N (m + 1) (clipG N L₀ π) y (siteEmb i) :=
  isSpreadKernel_gKer (hmL.trans hLN)
    (cgx_clipG_density N (lt_of_lt_of_le (by positivity) hmL) hLN)

end Kernel

section GeneratorF

variable {N : ℕ} [NeZero N]

/-- `0 ≤ u_i(R) ≤ 1`. -/
private theorem cgx_rowU_mem (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i : Site N) :
    0 ≤ rowU S R i ∧ rowU S R i ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (cgx_P_nonneg S i l) (cgx_phi_mem _ _).1, ?_⟩
  calc rowU S R i ≤ ∑ l, scatP S i l :=
        Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (cgx_P_nonneg S i l)
          (cgx_phi_mem _ _).2
    _ ≤ 1 := cgx_P_sum_le S i

/-- `0 ≤ L_ik(q) ≤ ℓ + log 3` for `q ≥ 0`. -/
private theorem cgx_entry_mem (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) (i k : Site N) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ clipEntry S ϑ i k q ∧ clipEntry S ϑ i k q ≤ Real.log ϑ⁻¹ + Real.log 3 :=
  (clipLam_bounds hϑ hϑe).2.1 _ _ (cgx_rowU_mem S _ i).1 (cgx_rowU_mem S _ i).2 hq

/-- The terms `W_ik L_ik(q_ik)` along a measurable family of unitary states are integrable
under a finite law. -/
private theorem cgx_termF_int {ν : Measure ℝ} [IsFiniteMeasure ν]
    {M : ℝ → Matrix (Site N) (Site N) ℂ} (hm : ∀ a d, Measurable fun y => M y a d)
    (hu : ∀ y, M y ∈ unitaryGroup (Site N) ℂ) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1))
    (i k : Site N) :
    Integrable (fun y => scatW (M y) i k * clipEntry (M y) ϑ i k (wQ (scatW (M y)) i k)) ν := by
  have hmeas : Measurable fun y =>
      scatW (M y) i k * clipEntry (M y) ϑ i k (wQ (scatW (M y)) i k) := by
    simp only [scatW, clipEntry, clipLam, rowU, scatP, scatAlpha, wQ, wAlpha, Matrix.sub_apply]
    fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable (4 * (Real.log ϑ⁻¹ + Real.log 3))
    (ae_of_all _ fun y => ?_)
  obtain ⟨h0, h1⟩ := cgx_entry_mem (M y) hϑ hϑe i k (cgx_q_nonneg (M y) i k)
  rw [Real.norm_of_nonneg (mul_nonneg (cgx_W_nonneg _ i k) h0)]
  exact mul_le_mul (cgx_W_le_four (hu y) i k) h1 h0 (by norm_num)

/-- `∫ ℱ(S'(y)) = Σ_ik v_ik ∫ W'_ik L'_ik(q'_ik)`. -/
private theorem cgx_int_F {ν : Measure ℝ} {M : ℝ → Matrix (Site N) (Site N) ℂ} {ϑ : ℝ}
    (hint : ∀ i k, Integrable (fun y => scatW (M y) i k *
      clipEntry (M y) ϑ i k (wQ (scatW (M y)) i k)) ν) (V : Site N → Site N → ℝ) :
    ∫ y, clipF (M y) V ϑ ∂ν =
      ∑ i, ∑ k, V i k * ∫ y, scatW (M y) i k * clipEntry (M y) ϑ i k (wQ (scatW (M y)) i k) ∂ν := by
  have e : ∀ y, clipF (M y) V ϑ =
      ∑ i, ∑ k, V i k * (scatW (M y) i k * clipEntry (M y) ϑ i k (wQ (scatW (M y)) i k)) :=
    fun y => by
      unfold clipF entropyHL
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint i k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- `ℱ` of a family whose terms are integrable is integrable. -/
private theorem cgx_F_int {ν : Measure ℝ} {M : ℝ → Matrix (Site N) (Site N) ℂ} {ϑ : ℝ}
    (hint : ∀ i k, Integrable (fun y => scatW (M y) i k *
      clipEntry (M y) ϑ i k (wQ (scatW (M y)) i k)) ν) (V : Site N → Site N → ℝ) :
    Integrable (fun y => clipF (M y) V ϑ) ν := by
  have e : (fun y => clipF (M y) V ϑ) = fun y =>
      ∑ i, ∑ k, V i k * (scatW (M y) i k * clipEntry (M y) ϑ i k (wQ (scatW (M y)) i k)) := by
    funext y; unfold clipF entropyHL
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (hint i k).const_mul _

end GeneratorF

section GeneratorExp

/-- Summing over the open copies: `Σ_{a ∉ A} f(x_a) = Σ_x n_x f(x)`. -/
private theorem cgx_sum_open (e : Experiment) (A : Finset (Fin e.m)) (f : Site e.N → ℝ) :
    ∑ a ∈ Aᶜ, f (e.lab.symm a).1 = ∑ x, (openCount (e.closed A) x : ℝ) * f x := by
  have hc : Aᶜ = Finset.univ.filter (fun a => a ∉ A) := by ext; simp
  rw [hc, Finset.sum_filter, ← Equiv.sum_comp e.lab]
  simp only [Equiv.symm_apply_apply, ← cgx_mem_closed]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- An open copy `a ∉ A` lies at a site with `n_x > 0`. -/
private theorem cgx_open_pos (e : Experiment) {A : Finset (Fin e.m)} {a : Fin e.m}
    (ha : a ∉ A) : 0 < openCount (e.closed A) (e.lab.symm a).1 := by
  unfold openCount
  refine Finset.card_pos.2 ⟨(e.lab.symm a).2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  rw [cgx_mem_closed, Prod.mk.eta, Equiv.apply_symm_apply]; exact ha

/-- The state after the closure of an open copy at `x` is measurable in the shift and
unitary. -/
private theorem cgx_close_meas (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hβ : 0 < copyBeta e.τ e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    {A : Finset (Fin e.m)} (y : Fin e.m → ℝ) {a : Fin e.m} (ha : a ∉ A)
    (hp0 : 0 < copyP e.τ (e.closed A) (e.lab.symm a).1)
    (hp1 : copyP e.τ (e.closed A) (e.lab.symm a).1 < 1) :
    (∀ i k, Measurable fun z => (1 + closeNew (e.state w A y)
        (copyP e.τ (e.closed A) (e.lab.symm a).1) (e.lab.symm a).1
        (closePhase (copyBeta e.τ e.ncp) z)) i k) ∧
      ∀ z, 1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) (e.lab.symm a).1)
        (e.lab.symm a).1 (closePhase (copyBeta e.τ e.ncp) z) ∈ unitaryGroup (Site e.N) ℂ := by
  have h := cgx_state_close e hτ0 hτ1 hβ hw y ha hp0 hp1
  refine ⟨fun i k => ?_, fun z => ?_⟩
  · have e2 : (fun z => (1 + closeNew (e.state w A y)
        (copyP e.τ (e.closed A) (e.lab.symm a).1) (e.lab.symm a).1
        (closePhase (copyBeta e.τ e.ncp) z)) i k) =
        fun z => e.state w (insert a A) (Function.update y a z) i k := funext fun z => by rw [h]
    rw [e2]
    have hmz : Measurable fun z : ℝ => ((w, Function.update y a z) : e.Sample × (Fin e.m → ℝ)) :=
      measurable_const.prodMk (measurable_update (a := a) y)
    have h2 := (Experiment.state_measurable e (insert a A) i k).comp hmz
    simpa only [Function.comp_def] using h2
  · rw [← h]
    exact (Experiment.state_unitary e hτ0 hτ1 hw _ _).1

/-- The generator of `ℱ` with frozen weights is `Σ_x n_x (𝖤 ℱ(S'_x) − ℱ(S))`, with `S'_x` the
state after one closure at `x`, when `β > 0` and `0 < p_x < 1` wherever `n_x > 0`. -/
private theorem cgx_gen (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hβ : 0 < copyBeta e.τ e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    [IsProbabilityMeasure e.shift] (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (hp : ∀ x, 0 < openCount (e.closed A) x →
      0 < copyP e.τ (e.closed A) x ∧ copyP e.τ (e.closed A) x < 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (V : Site e.N → Site e.N → ℝ) :
    clockGen (fun _ => e.shift) (fun A' y' _ => clipF (e.state w A' y') V ϑ) A y 0 =
      ∑ x, (openCount (e.closed A) x : ℝ) *
        ((∫ z, clipF (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) x) x
            (closePhase (copyBeta e.τ e.ncp) z)) V ϑ ∂e.shift) - clipF (e.state w A y) V ϑ) := by
  unfold clockGen
  rw [← cgx_sum_open e A (fun x => (∫ z, clipF (1 + closeNew (e.state w A y)
      (copyP e.τ (e.closed A) x) x (closePhase (copyBeta e.τ e.ncp) z)) V ϑ ∂e.shift) -
      clipF (e.state w A y) V ϑ)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_compl] at ha
  obtain ⟨hp0, hp1⟩ := hp (e.lab.symm a).1 (cgx_open_pos e ha)
  have h := cgx_state_close e hτ0 hτ1 hβ hw y ha hp0 hp1
  obtain ⟨hm, hu⟩ := cgx_close_meas e hτ0 hτ1 hβ hw y ha hp0 hp1
  simp_rw [h]
  rw [integral_sub (cgx_F_int (fun i k => cgx_termF_int hm hu hϑ hϑe i k) V) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-- `ν_0 = δ_0`: the shift law at zero width is the point mass at `0`. -/
private theorem cgx_shiftLaw_zero {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Λ : ℝ) :
    shiftLaw χ Λ 0 = Measure.dirac 0 := by
  unfold shiftLaw
  simp only [cauchyMeasure_zero_scale]
  rw [MeasureTheory.dirac_withDensity]
  simp [hχ.2.2.2.1 0 (by norm_num)]

/-- With `β = 0` a closure with shift `0` leaves the state unchanged. -/
private theorem cgx_state_beta0 (e : Experiment) (hβ : copyBeta e.τ e.ncp = 0) (w : e.Sample)
    {A : Finset (Fin e.m)} (y : Fin e.m → ℝ) {a : Fin e.m} (ha : a ∉ A) :
    e.state w (insert a A) (Function.update y a 0) = e.state w A y := by
  unfold Experiment.state physCopyState
  have hla : e.lab.symm a ∉ e.closed A := by
    rw [cgx_mem_closed, Equiv.apply_symm_apply]; exact ha
  have habs : physAbsorb w.2 e.τ (e.closed (insert a A)) = physAbsorb w.2 e.τ (e.closed A) := by
    funext x; unfold physAbsorb copyT; rw [hβ]; simp
  have hham : physHam (torusHam e.N w.1) w.2 (e.closed (insert a A))
      (Function.update y a 0 ∘ e.lab) = physHam (torusHam e.N w.1) w.2 (e.closed A)
      (y ∘ e.lab) := by
    unfold physHam
    congr 1
    refine congrArg Matrix.diagonal (funext fun x => ?_)
    rw [cgx_closed_insert]
    have hl : e.lab.symm a = ((e.lab.symm a).1, (e.lab.symm a).2) := rfl
    rw [hl] at hla ⊢
    rw [cgx_shift_insert hla]
    have h0 : (Function.update y a 0 ∘ e.lab) ((e.lab.symm a).1, (e.lab.symm a).2) = 0 := by
      simp only [Function.comp_apply, ← hl, Equiv.apply_symm_apply, Function.update_self]
    rw [h0, mul_zero, ite_self, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hne : e.lab (x, k) ≠ a := by
        intro h; rw [cgx_mem_closed, h] at hk; exact ha hk
      simp only [Function.comp_apply, Function.update_of_ne hne]
    · rfl
  rw [habs, hham]

end GeneratorExp

section Total

variable {N : ℕ} [NeZero N]

/-- The final collection of (43.29): the site bounds summed over all closing sites and links
are at most the transfer sum plus `C d(w) + Cℓ(E₁ + E₃ + √(d(w) M) + J)` plus the small terms,
with `C = 51 + 21|C_a| + 30 C_e + 3 C_e C_dy + 2 C_dy`. -/
private theorem cgx_total {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hsym : Sᵀ = S) (n p : Site N → ℝ) (hω0 : ∀ j, 0 ≤ n j * p j) (hω1 : ∀ j, n j * p j ≤ 1)
    (μ : Site N → ℂ) {Ca : ℝ} (hCa : 0 ≤ Ca) (hμ : ∀ j, ‖μ j‖ ≤ Ca) (G : Site N → ℝ)
    (hG : ∀ i, 0 ≤ G i) (w : ℝ → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hwz : ∀ t, ¬ 0 < t → w t = 0)
    (hwt : ∀ i j k : Site N, w ‖siteVec N i - siteVec N k‖ ≤
      8 * (w ‖siteVec N i - siteVec N j‖ + w ‖siteVec N j - siteVec N k‖))
    (V : Site N → Site N → ℝ) (hV0 : ∀ i k, 0 ≤ V i k)
    (hVw : ∀ i k, V i k ≤ G i * w ‖siteVec N i - siteVec N k‖) {ϑ ℓ : ℝ} (hϑ : 0 < ϑ)
    (hℓ : 1 ≤ ℓ) {Ce Cdy : ℝ} (hCe : 0 ≤ Ce) (hCdy : 0 ≤ Cdy)
    (hdy1 : ∀ i (v : ℝ), 0 ≤ v → ∑ k ∈ Finset.univ.filter
        (fun k => 0 < ‖siteVec N i - siteVec N k‖), scatP S i k *
          w ‖siteVec N i - siteVec N k‖ * phiR ‖siteVec N i - siteVec N k‖ v /
            rowU S ‖siteVec N i - siteVec N k‖ i ≤ Cdy * w v)
    (hdy2 : ∀ i j, ∑ k ∈ Finset.univ.filter (fun k => 0 < ‖siteVec N i - siteVec N k‖),
        scatP S i k * w ‖siteVec N i - siteVec N k‖ *
          rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i ≤
        Cdy * (w ‖siteVec N i - siteVec N j‖ + ∑ k, scatP S j k * w ‖siteVec N j - siteVec N k‖))
    (Lf : Site N → Site N → ℝ) (hLf0 : ∀ a d, 0 ≤ Lf a d) (hLf1 : ∀ a d, Lf a d ≤ 3 * ℓ)
    (Lp : Site N → Site N → Site N → ℝ) (hLp0 : ∀ i j k, 0 ≤ Lp i j k)
    (hLp1 : ∀ i j k, Lp i j k ≤ 3 * ℓ) (Fd : Site N → Site N → ℝ)
    (hF : ∀ i k, |Fd i k| * ‖(S - 1) i k‖ ≤ (ℓ + 3) * ‖(S - 1) i k‖)
    (Λu : Site N → Site N → ℝ) (hΛ0 : ∀ i k, 0 ≤ Λu i k)
    (hΛ1 : ∀ i k, Λu i k * rowU S ‖siteVec N i - siteVec N k‖ i ≤ 1) (Ebig : ℝ) :
    let r : Site N → Site N → ℝ := fun a d => ‖siteVec N a - siteVec N d‖
    let wo : Site N → Site N → ℝ := fun i k => G i * w (r i k)
    let U₀ := (S - 1) * Matrix.diagonal (fun j => ((n j * p j : ℝ) : ℂ) * μ j) * (S - 1)
    ∑ j, ∑ i, ∑ k,
        (-(n j * p j) * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
            (if k = j then scatW S i j * V i j * Lf i j else 0)) +
          2 * Fd i k * V i k * (starRingEnd ℂ ((S - 1) i k) *
            ((S - 1) i j * (((n j * p j : ℝ) : ℂ) * μ j) * (S - 1) j k)).re +
          V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
            (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n j * p j : ℝ) : ℂ) * μ j) *
              (S - 1) j l) * ((phiR (r i k) (r i l) - rowU S (r i k) i : ℝ) : ℂ)).re +
          n j * p j * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k +
          32 / 31 * Ce * (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
          32 / 31 * Ce * ℓ * (n j * p j) * ‖μ j‖ *
            (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
          Ce * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j *
            (1 + rowA S (r i k) i j / rowU S (r i k) i) + wQ (scatW S) k j) * V i k)) +
          n j * p j * (32 / 31) ^ 2 * V i k * (scatW S i k *
            (scatW S i j / ∑ l, scatW S i l) *
            ((phiR (r i k) (r i j) + (∑ l, scatW S i l * phiR (r i k) (r i l)) /
                ∑ l, scatW S i l) /
              (ϑ + (∑ l, scatW S i l * phiR (r i k) (r i l)) / ∑ l, scatW S i l))) +
          V i k * Ebig) ≤
      (∑ j, ∑ i, ∑ k, n j * p j * G j * scatW S i j * scatP S j k *
          (w (r i k) * Lp i j k - w (r i j) * Lf i j - w (r j k) * Lf j k)) +
        (51 + 21 * |Ca| + 30 * Ce + 3 * Ce * Cdy + 2 * Cdy) * wEnergy S wo +
        (51 + 21 * |Ca| + 30 * Ce + 3 * Ce * Cdy + 2 * Cdy) * ℓ *
          ((∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
            (|V i k - G j * w (r i k)| + |V i j - G j * w (r i j)| +
              |V j k - G j * w (r j k)| +
              |G i - G j| * (w (r i j) + w (r j k) + w (r i k)))) +
          (∑ i, ∑ j, scatW S i j * |G i - G j| *
            ((∑ k, scatP S i k * w (r i k)) + ∑ k, scatP S j k * w (r j k))) +
          Real.sqrt (wEnergy S wo * ∑ i, ∑ k, wo i k * ‖U₀ i k‖ ^ 2) +
          ∑ j, n j * p j * ‖μ j‖ * ((∑ k, scatW S j k * wo j k) +
            scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * wo i k)) +
        Fintype.card (Site N) * Ebig * ∑ i, ∑ k, V i k := by
  intro r wo U₀
  simp only [r, wo]
  have hwo0 : ∀ i k, 0 ≤ (G i * w ‖siteVec N i - siteVec N k‖) := fun i k =>
    mul_nonneg (hG i) (hw0 _)
  have hℓ0 : 0 ≤ ℓ := by linarith
  simp only [Finset.sum_add_distrib]
  -- the removal and creation terms
  have hA := cgx_sum_A hsym (fun j => n j * p j) G hω0 hω1 V
    (fun a d => w ‖siteVec N a - siteVec N d‖) Lf Lp hLf0 hLf1 hLp0 hLp1
  simp only [Finset.sum_add_distrib] at hA
  -- the linear terms
  have hL1 : ∑ j, ∑ i, ∑ k, 2 * Fd i k * V i k * (starRingEnd ℂ ((S - 1) i k) *
      ((S - 1) i j * (((n j * p j : ℝ) : ℂ) * μ j) * (S - 1) j k)).re ≤
      2 * (ℓ + 3) * ∑ i, ∑ k, (G i * w ‖siteVec N i - siteVec N k‖) *
        (‖(S - 1) i k‖ * ‖U₀ i k‖) := by
    have := cgx_sum_lin S Fd V (fun j => n j * p j) μ
    rw [this]
    exact cgx_cs1 S U₀ (by linarith) hF hV0 hVw
  have hδ : ∀ j, ‖((n j * p j : ℝ) : ℂ) * μ j‖ ≤ Ca + 1 := fun j => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hω0 j)]
    have := mul_le_mul (hω1 j) (hμ j) (norm_nonneg _) zero_le_one
    linarith
  have hL2 := cgx_sum_lin2 hS hsym (fun j => ((n j * p j : ℝ) : ℂ) * μ j) (by linarith) hδ G hG w
    hw0 hwz V hV0 hVw Λu hΛ0 hΛ1 hdy1
  have hX := cgx_cs0 S U₀ hwo0
  -- the cost terms
  have hC1 := cgx_sum_cst hsym G hG w hw0 hwt V
  have hC2 := cgx_sum_mu S (fun j => n j * p j) hω0 μ V
    (fun i k => G i * w ‖siteVec N i - siteVec N k‖) hVw hwo0
  have hC3 := cgx_sum_err hsym G hG w hw0 hwz V hV0 hVw hCdy hdy2
  have hC4 := cgx_sum_rw S (fun j => n j * p j) hω0 hω1 hϑ V
    (fun i k => G i * w ‖siteVec N i - siteVec N k‖) hV0 hVw
  -- pulling out the constants
  have e1 : ∑ j, ∑ i, ∑ k, 32 / 31 * Ce * (scatAlpha S j * scatP S j i * scatP S j k * V i k) =
      32 / 31 * Ce * ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * V i k := by
    simp only [Finset.mul_sum]
  have e2 : ∑ j, ∑ i, ∑ k, 32 / 31 * Ce * ℓ * (n j * p j) * ‖μ j‖ *
      (scatAlpha S j * scatP S j i * scatP S j k * V i k) =
      32 / 31 * Ce * ℓ * ∑ j, ∑ i, ∑ k, n j * p j * ‖μ j‖ *
        (scatAlpha S j * scatP S j i * scatP S j k * V i k) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∑ j, ∑ i, ∑ k, Ce * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j *
      (1 + rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i) +
        wQ (scatW S) k j) * V i k)) =
      Ce * ∑ j, ∑ i, ∑ k, scatAlpha S j * (scatW S i k * (wQ (scatW S) i j *
        (1 + rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i) +
          wQ (scatW S) k j) * V i k) := by
    simp only [Finset.mul_sum]
  have e5 : ∑ _j : Site N, ∑ i, ∑ k, V i k * Ebig =
      Fintype.card (Site N) * Ebig * ∑ i, ∑ k, V i k := by
    have h : ∑ i, ∑ k, V i k * Ebig = Ebig * ∑ i, ∑ k, V i k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h]; ring
  rw [e1, e2, e3, e5]
  -- signs of the collected quantities
  set D := wEnergy S (fun i k => G i * w ‖siteVec N i - siteVec N k‖)
  set X := ∑ i, ∑ k, (G i * w ‖siteVec N i - siteVec N k‖) *
    (‖(S - 1) i k‖ * ‖U₀ i k‖)
  set E1 := ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
    (|V i k - G j * w ‖siteVec N i - siteVec N k‖| +
      |V i j - G j * w ‖siteVec N i - siteVec N j‖| +
      |V j k - G j * w ‖siteVec N j - siteVec N k‖| +
      |G i - G j| * (w ‖siteVec N i - siteVec N j‖ + w ‖siteVec N j - siteVec N k‖ +
        w ‖siteVec N i - siteVec N k‖))
  set E1a := ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
    (|V i k - G j * w ‖siteVec N i - siteVec N k‖| +
      |V i j - G j * w ‖siteVec N i - siteVec N j‖| +
      |V j k - G j * w ‖siteVec N j - siteVec N k‖|)
  set E3 := ∑ i, ∑ j, scatW S i j * |G i - G j| *
    ((∑ k, scatP S i k * w ‖siteVec N i - siteVec N k‖) +
      ∑ k, scatP S j k * w ‖siteVec N j - siteVec N k‖)
  set J := ∑ j, n j * p j * ‖μ j‖ *
    ((∑ k, scatW S j k * (G j * w ‖siteVec N j - siteVec N k‖)) +
      scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k *
        (G i * w ‖siteVec N i - siteVec N k‖))
  have hWP : ∀ i j k, 0 ≤ scatW S i j * scatP S j k := fun i j k =>
    mul_nonneg (cgx_W_nonneg S i j) (cgx_P_nonneg S j k)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (cgx_W_nonneg S i k) (hwo0 i k)
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hwo0 i k) (by positivity)
  have hE1a : E1a ≤ E1 := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by
      have := mul_nonneg (abs_nonneg (G i - G j))
        (add_nonneg (add_nonneg (hw0 ‖siteVec N i - siteVec N j‖)
          (hw0 ‖siteVec N j - siteVec N k‖)) (hw0 ‖siteVec N i - siteVec N k‖))
      linarith) (hWP i j k)
  have hE1a0 : 0 ≤ E1a := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hWP i j k) (by positivity)
  have hE30 : 0 ≤ E3 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (cgx_W_nonneg S i j) (abs_nonneg _)) (add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (cgx_P_nonneg S i k) (hw0 _))
      (Finset.sum_nonneg fun k _ => mul_nonneg (cgx_P_nonneg S j k) (hw0 _)))
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (hω0 j) (norm_nonneg _)) (add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (cgx_W_nonneg S j k) (hwo0 j k))
      (mul_nonneg (cgx_alpha_nonneg S j) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (cgx_P_nonneg S j i)
          (cgx_P_nonneg S j k)) (hwo0 i k))))
  have hsq := hX
  set Cf := (51 + 21 * |Ca| + 30 * Ce + 3 * Ce * Cdy + 2 * Cdy)
  have hCa' : Ca ≤ |Ca| := le_abs_self Ca
  -- the arithmetic
  have k1 : 3 * ℓ * E1a ≤ 3 * ℓ * E1 := mul_le_mul_of_nonneg_left hE1a (by positivity)
  have k2 : 2 * (ℓ + 3) * X ≤ 8 * ℓ * X := by
    have := mul_le_mul_of_nonneg_right hℓ hX0; linarith
  have k3 : 2 * Cdy * X ≤ 2 * Cdy * ℓ * X := by
    have := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hCdy hX0); linarith
  have hE10 : 0 ≤ E1 := hE1a0.trans hE1a
  have k4 : 32 / 31 * Ce * (8 * E1) ≤ 9 * Ce * ℓ * E1 := by
    have := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hCe hE10)
    have : 0 ≤ Ce * E1 := mul_nonneg hCe hE10
    linarith
  have k5 : Ce * Cdy * E3 ≤ Ce * Cdy * ℓ * E3 := by
    have := mul_le_mul_of_nonneg_left hℓ (mul_nonneg (mul_nonneg hCe hCdy) hE30); linarith
  have k6 : 32 / 31 * Ce * ℓ * J ≤ 2 * Ce * ℓ * J := by
    have : 0 ≤ Ce * ℓ * J := by positivity
    linarith
  have hX' : X ≤ Real.sqrt (D * ∑ i, ∑ k, (G i * w ‖siteVec N i - siteVec N k‖) *
      ‖U₀ i k‖ ^ 2) := hX
  have hCC := mul_nonneg hCe hCdy
  have hAC := abs_nonneg Ca
  have hCf : 8 + 2 * Cdy ≤ Cf := by simp only [Cf]; linarith
  have hCfE : 3 + 9 * Ce + Ce * Cdy ≤ Cf := by simp only [Cf]; linarith
  have hCfJ : 2 * Ce ≤ Cf := by simp only [Cf]; linarith
  have hCfD : 5 * (Ca + 1) + 32 / 31 * Ce * 16 + Ce * 2 + Ce * Cdy * 2 + 2 * (32 / 31) ^ 2 ≤
      Cf := by simp only [Cf]; norm_num; linarith
  have hsqrt0 : 0 ≤ Real.sqrt (D * ∑ i, ∑ k, (G i * w ‖siteVec N i - siteVec N k‖) *
      ‖U₀ i k‖ ^ 2) := Real.sqrt_nonneg _
  have f1 : (8 + 2 * Cdy) * ℓ * X ≤ Cf * ℓ * Real.sqrt (D * ∑ i, ∑ k,
      (G i * w ‖siteVec N i - siteVec N k‖) * ‖U₀ i k‖ ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hCf hℓ0) hX' hX0 (by positivity)
  have f2 : (3 + 9 * Ce + Ce * Cdy) * ℓ * (E1 + E3) ≤ Cf * ℓ * (E1 + E3) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfE hℓ0)
      (add_nonneg (hE1a0.trans hE1a) hE30)
  have f3 : 2 * Ce * ℓ * J ≤ Cf * ℓ * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfJ hℓ0) hJ0
  have f4 : (5 * (Ca + 1) + 32 / 31 * Ce * 16 + Ce * 2 + Ce * Cdy * 2 + 2 * (32 / 31) ^ 2) * D ≤
      Cf * D := mul_le_mul_of_nonneg_right hCfD hD0
  have g1 : 3 * ℓ * E1 + 9 * Ce * ℓ * E1 + Ce * Cdy * ℓ * E3 ≤
      (3 + 9 * Ce + Ce * Cdy) * ℓ * (E1 + E3) := by
    have h1 : 0 ≤ ℓ * E3 := mul_nonneg hℓ0 hE30
    have h2 : 0 ≤ Ce * (ℓ * E3) := mul_nonneg hCe h1
    have h3 : 0 ≤ Ce * Cdy * (ℓ * E1) := mul_nonneg hCC (mul_nonneg hℓ0 hE10)
    linarith
  have m1 := mul_le_mul_of_nonneg_left hC1 (by positivity : (0 : ℝ) ≤ 32 / 31 * Ce)
  have m2 := mul_le_mul_of_nonneg_left hC2 (by positivity : (0 : ℝ) ≤ 32 / 31 * Ce * ℓ)
  have m3 := mul_le_mul_of_nonneg_left hC3 hCe
  linarith [hA, hL1, hL2, hC4]

end Total

section Bounds

variable {N : ℕ} [NeZero N]

/-- `ℓ = log ϑ⁻¹ ≥ 1` for `ϑ ≤ e⁻¹`. -/
private theorem cgx_ell_ge {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) :
    1 ≤ Real.log ϑ⁻¹ := by
  rw [Real.log_inv, le_neg]
  calc Real.log ϑ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hϑ hϑe
    _ = -1 := Real.log_exp _

/-- `log(1 + 4/ϑ) ≤ 3ℓ` for `0 < ϑ ≤ e⁻¹`. -/
private theorem cgx_log4 {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) :
    Real.log (1 + 4 / ϑ) ≤ 3 * Real.log ϑ⁻¹ := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1) zero_le_one; norm_num at this; linarith
  have hϑ4 : ϑ ≤ 2 / 5 := by
    have h1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have h2 : (Real.exp 1)⁻¹ ≤ (5 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
    linarith [h2.trans_eq (by norm_num : (5 / 2 : ℝ)⁻¹ = 2 / 5)]
  rw [← Real.log_rpow (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  refine Real.log_le_log (by positivity) ?_
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  have e : (1 + 4 / ϑ) * ϑ ^ 3 = ϑ ^ 3 + 4 * ϑ ^ 2 := by field_simp
  rw [e]
  have h2 : ϑ ^ 2 ≤ (2 / 5) ^ 2 := pow_le_pow_left₀ hϑ.le hϑ4 2
  have h3 : ϑ ^ 3 ≤ (2 / 5) ^ 3 := pow_le_pow_left₀ hϑ.le hϑ4 3
  norm_num at h2 h3
  linarith

/-- `0 ≤ L_ik ≤ 3ℓ`. -/
private theorem cgx_entry_le (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) (a d : Site N) :
    0 ≤ clipEntry S ϑ a d (wQ (scatW S) a d) ∧
      clipEntry S ϑ a d (wQ (scatW S) a d) ≤ 3 * Real.log ϑ⁻¹ := by
  obtain ⟨h0, h1⟩ := cgx_entry_mem S hϑ hϑe a d (cgx_q_nonneg S a d)
  have hℓ := cgx_ell_ge hϑ hϑe
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  exact ⟨h0, by linarith⟩

/-- `0 ≤ A_ij(R) ≤ 1`. -/
private theorem cgx_rowA_mem (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i j : Site N) :
    0 ≤ rowA S R i j ∧ rowA S R i j ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (cgx_P_nonneg S j l) (cgx_phi_mem _ _).1, ?_⟩
  calc rowA S R i j ≤ ∑ l, scatP S j l :=
        Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (cgx_P_nonneg S j l)
          (cgx_phi_mem _ _).2
    _ ≤ 1 := cgx_P_sum_le S j

/-- `0 ≤ L⁺_jik ≤ 3ℓ`. -/
private theorem cgx_Lp_le (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) (i j k : Site N) :
    0 ≤ clipLplus S ϑ i j k ∧ clipLplus S ϑ i j k ≤ 3 * Real.log ϑ⁻¹ := by
  obtain ⟨hu0, hu1⟩ := cgx_rowU_mem S ‖siteVec N i - siteVec N k‖ i
  obtain ⟨hA0, hA1⟩ := cgx_rowA_mem S ‖siteVec N i - siteVec N k‖ i j
  have h1 := cgx_h_nonneg S i j
  have h1' := cgx_h_le_one S i j
  have h2 := cgx_h_nonneg S i k
  have h2' := cgx_h_le_one S i k
  have h3 := cgx_h_nonneg S j k
  have h3' := cgx_h_le_one S j k
  set x := rowU S ‖siteVec N i - siteVec N k‖ i +
    wH (scatW S) i j * rowA S ‖siteVec N i - siteVec N k‖ i j + wH (scatW S) i k +
    wH (scatW S) i j * wH (scatW S) j k with hx
  have hx0 : 0 ≤ x := by positivity
  have hx4 : x ≤ 4 := by
    have : wH (scatW S) i j * rowA S ‖siteVec N i - siteVec N k‖ i j ≤ 1 * 1 :=
      mul_le_mul h1' hA1 hA0 zero_le_one
    have : wH (scatW S) i j * wH (scatW S) j k ≤ 1 * 1 := mul_le_mul h1' h3' h3 zero_le_one
    linarith
  unfold clipLplus
  rw [← hx]
  refine ⟨Real.log_nonneg (by have : 0 ≤ x / ϑ := by positivity
                              linarith), ?_⟩
  refine (Real.log_le_log (by positivity) ?_).trans (cgx_log4 hϑ hϑe)
  have : x / ϑ ≤ 4 / ϑ := div_le_div_of_nonneg_right hx4 hϑ.le
  linarith

/-- The derivative `F'(x) = Λ(u, x/H) + q/(1 + q)²/(ϑ + u + h)` of `x ↦ xΛ(u, x/H)`, `q = x/H`,
for `x, H > 0`. -/
private theorem cgx_deriv_F {ϑ u H x : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u) (hH : 0 < H) (hx : 0 < x) :
    deriv (fun x => x * clipLam ϑ u (x / H)) x = clipLam ϑ u (x / H) +
      x / H / (1 + x / H) ^ 2 / (ϑ + u + x / H / (1 + x / H)) := by
  have hq : 0 < x / H := div_pos hx hH
  have h1 : (1 + x / H) ≠ 0 := by positivity
  have h2 : 1 + (u + x / H / (1 + x / H)) / ϑ ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t => t / H) (1 / H) x := by
    simpa using (hasDerivAt_id' x).div_const H
  have hd2 : HasDerivAt (fun t => t / H / (1 + t / H))
      ((1 / H * (1 + x / H) - x / H * (1 / H)) / (1 + x / H) ^ 2) x :=
    hd1.div (hd1.const_add 1) h1
  have hd3 : HasDerivAt (fun t => clipLam ϑ u (t / H))
      ((1 / H * (1 + x / H) - x / H * (1 / H)) / (1 + x / H) ^ 2 / ϑ /
        (1 + (u + x / H / (1 + x / H)) / ϑ)) x := by
    unfold clipLam
    exact (((hd2.const_add u).div_const ϑ).const_add 1).log h2
  have hd : HasDerivAt (fun t => t * clipLam ϑ u (t / H)) _ x := (hasDerivAt_id' x).mul hd3
  rw [hd.deriv]
  have h3 : ϑ + u + x / H / (1 + x / H) ≠ 0 := by positivity
  field_simp
  ring

/-- `|F'| |B_ik| ≤ (ℓ + 3)|B_ik|` for the derivative of `x ↦ xΛ(u, x/(α_iα_k))` at `W_ik`. -/
private theorem cgx_F_bound {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (i k : Site N) :
    |deriv (fun x => x * clipLam ϑ (rowU S ‖siteVec N i - siteVec N k‖ i)
        (x / (scatAlpha S i * scatAlpha S k))) (scatW S i k)| * ‖(S - 1) i k‖ ≤
      (Real.log ϑ⁻¹ + 3) * ‖(S - 1) i k‖ := by
  rcases (norm_nonneg ((S - 1) i k)).eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ h.le
  obtain ⟨hu0, hu1⟩ := cgx_rowU_mem S ‖siteVec N i - siteVec N k‖ i
  have hW : 0 < scatW S i k := by unfold scatW; positivity
  have hαi : 0 < scatAlpha S i := hW.trans_le (cgx_W_le_alpha S i k)
  have hαk : 0 < scatAlpha S k := by
    have := cgx_W_le_alpha S k i; rw [← cgx_W_symm hsym] at this; linarith
  set H := scatAlpha S i * scatAlpha S k
  have hH : 0 < H := mul_pos hαi hαk
  set u := rowU S ‖siteVec N i - siteVec N k‖ i
  rw [cgx_deriv_F hϑ hu0 hH hW]
  have hq : 0 < scatW S i k / H := div_pos hW hH
  obtain ⟨hL0, hL1⟩ := (clipLam_bounds hϑ hϑe).2.1 u (scatW S i k / H) hu0 hu1 hq.le
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  set q := scatW S i k / H
  have hm0 : 0 ≤ q / (1 + q) ^ 2 / (ϑ + u + q / (1 + q)) := by positivity
  have hm1 : q / (1 + q) ^ 2 / (ϑ + u + q / (1 + q)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : q / (1 + q) ^ 2 ≤ q / (1 + q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_nonneg (mul_nonneg hq.le hq.le) (by linarith : (0 : ℝ) ≤ 1 + q)
      nlinarith
    have : 0 ≤ ϑ + u := by linarith
    linarith
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- `Λ_u = 1/(ϑ + u + h(q))`: `0 ≤ Λ_u`, `Λ_u u ≤ 1`, `Λ_u ≤ 1/ϑ` for `u, q ≥ 0`. -/
private theorem cgx_Lu_bound {ϑ u q : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u) (hq : 0 ≤ q) :
    0 ≤ deriv (fun u' => clipLam ϑ u' q) u ∧ deriv (fun u' => clipLam ϑ u' q) u * u ≤ 1 ∧
      deriv (fun u' => clipLam ϑ u' q) u ≤ 1 / ϑ := by
  have hh : 0 ≤ q / (1 + q) := div_nonneg hq (by linarith)
  have hp : 1 + (u + q / (1 + q)) / ϑ ≠ 0 := by positivity
  have hd : HasDerivAt (fun u' => clipLam ϑ u' q) ((1 / ϑ) / (1 + (u + q / (1 + q)) / ϑ)) u := by
    unfold clipLam
    exact ((((hasDerivAt_id' u).add_const (q / (1 + q))).div_const ϑ).const_add 1).log hp
  have e : (1 / ϑ) / (1 + (u + q / (1 + q)) / ϑ) = 1 / (ϑ + u + q / (1 + q)) := by
    field_simp; ring
  rw [hd.deriv, e]
  have hs : 0 < ϑ + u + q / (1 + q) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [one_div_mul_eq_div, div_le_one hs]; linarith
  · exact one_div_le_one_div_of_le hϑ (by linarith)

omit [NeZero N] in
/-- The ordered weight: `0 ≤ v_ik ≤ g_i w(r_ik)` and `v_ii = 0`. -/
private theorem cgx_clipV_mem {ψ : ℝ → ℝ} {β : ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    {G : ℝ × ℝ → Site N → ℝ} (hG : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ clipV ψ b G L₀ s y i k ∧
      clipV ψ b G L₀ s y i k ≤ G y i * profU ψ (b s) ‖siteVec N i - siteVec N k‖ ∧
      clipV ψ b G L₀ s y i i = 0 := by
  have hw := cgx_w_nonneg hψ (b s) ‖siteVec N i - siteVec N k‖
  refine ⟨?_, ?_, ?_⟩
  · unfold clipV; split_ifs
    · exact mul_nonneg (hG y i) hw
    · exact le_rfl
  · unfold clipV; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hG y i) hw
  · unfold clipV; simp [profU]

/-- The spatial error contains its replacement and difference parts: `E₁ + E₃ ≤ E_sp`. -/
private theorem cgx_err_ge (S : Matrix (Site N) (Site N) ℂ) {ψ b : ℝ → ℝ}
    {G : ℝ × ℝ → Site N → ℝ} (hG : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (y : ℝ × ℝ) :
    (∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
        (|clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| +
          |clipV ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖| +
          |clipV ψ b G L₀ s y j k - G y j * profU ψ (b s) ‖siteVec N j - siteVec N k‖| +
          |G y i - G y j| * (profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
            profU ψ (b s) ‖siteVec N j - siteVec N k‖ +
            profU ψ (b s) ‖siteVec N i - siteVec N k‖))) +
      (∑ i, ∑ j, scatW S i j * |G y i - G y j| *
        ((∑ k, scatP S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖) +
          ∑ k, scatP S j k * profU ψ (b s) ‖siteVec N j - siteVec N k‖)) ≤
      clipErr S ψ b G L₀ s Δ y := by
  unfold clipErr
  have h0 : 0 ≤ Δ * ∑ j, G y j * rowEn (scatW S) (siteVec N) j := by
    refine mul_nonneg hΔ (Finset.sum_nonneg fun j _ => mul_nonneg (hG y j) ?_)
    unfold rowEn
    exact Finset.sum_nonneg fun k _ => mul_nonneg (cgx_W_nonneg S j k) (by positivity)
  linarith

end Bounds

section SiteGen

variable {N : ℕ} [NeZero N]

/-- `α_j ≤ 4` for unitary `S`. -/
private theorem cgx_alpha_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (j : Site N) : scatAlpha S j ≤ 4 := by
  rw [scatAlpha_eq hS j]
  have h1 := Complex.abs_re_le_norm ((S - 1) j j)
  have h2 := cgx_B_le_two hS j j
  have h3 := neg_abs_le ((S - 1) j j).re
  linarith

/-- `𝖤|f| ≤ a/δ + δ/2` from `𝖤 f² ≤ 2a` for a bounded measurable `f ≥ 0`. -/
private theorem cgx_EU {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ y, 0 ≤ f y) (h2 : ∀ y, f y ≤ 2) {a δ : ℝ} (hδ : 0 < δ)
    (ha : ∫ y, f y ^ 2 ∂ν ≤ 2 * a) : ∫ y, f y ∂ν ≤ a / δ + δ / 2 := by
  have hi1 : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable 2
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h2 y)
  have hi2 : Integrable (fun y => f y ^ 2) ν := Integrable.of_bound
    (hf.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [h0 y, h2 y])
  have hpt : ∀ y, f y ≤ f y ^ 2 / (2 * δ) + δ / 2 := fun y => by
    have e : f y ^ 2 / (2 * δ) + δ / 2 - f y = (f y - δ) ^ 2 / (2 * δ) := by
      field_simp; ring
    have : 0 ≤ (f y - δ) ^ 2 / (2 * δ) := by positivity
    linarith
  calc ∫ y, f y ∂ν ≤ ∫ y, (f y ^ 2 / (2 * δ) + δ / 2) ∂ν :=
        integral_mono hi1 ((hi2.div_const _).add (integrable_const _)) hpt
    _ = (∫ y, f y ^ 2 ∂ν) / (2 * δ) + δ / 2 := by
        rw [integral_add (hi2.div_const _) (integrable_const _), integral_div, integral_const,
          probReal_univ, one_smul]
    _ ≤ 2 * a / (2 * δ) + δ / 2 := by gcongr
    _ = a / δ + δ / 2 := by field_simp

/-- One closing site `j` with `α_j ≠ 0` and `0 < p ≤ p₀ ≤ 1/32`: the change of `ℱ` under the
closure, weighted by `n`, is at most the site bounds of §43.3.5 summed over the links, with all
error terms collected in `v_ik E`. -/
private theorem cgx_site_gen {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hsym : Sᵀ = S) {p n p₀ : ℝ} (hp0 : 0 < p) (hpp : p ≤ p₀) (hp₀ : p₀ ≤ 1 / 32) (hn : 0 ≤ n)
    (hω : n * p ≤ 1) {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ} [IsProbabilityMeasure ν] {j : Site N}
    (hα : scatAlpha S j ≠ 0) {Ce Ca δ : ℝ} (hCe : 0 ≤ Ce) (hCa : 0 ≤ Ca) (hδ : 0 < δ) {μ : ℂ}
    (hμ : ‖μ‖ ≤ Ca) {V : Site N → Site N → ℝ} (hV0 : ∀ i k, 0 ≤ V i k) (hVd : ∀ i, V i i = 0)
    (hVr : ∀ i k, ¬ 0 < ‖siteVec N i - siteVec N k‖ → V i k = 0) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) (hU : ∀ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ≤ 2)
    (hU2 : ∫ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ^ 2 ∂ν ≤
      2 * closeAperture (closeB0 S p j))
    (hint : ∀ i k, Integrable (fun y => scatW (1 + closeNew S p j (closePhase β y)) i k *
      clipEntry (1 + closeNew S p j (closePhase β y)) ϑ i k
        (wQ (scatW (1 + closeNew S p j (closePhase β y))) i k)) ν)
    (Fd Λu : Site N → Site N → ℝ) (Lp : Site N → Site N → Site N → ℝ)
    (Lf : Site N → Site N → ℝ)
    (hFd : ∀ i k, Fd i k = deriv (fun x => x * clipLam ϑ (rowU S ‖siteVec N i - siteVec N k‖ i)
      (x / (scatAlpha S i * scatAlpha S k))) (scatW S i k))
    (hΛ : ∀ i k, Λu i k = deriv (fun u' => clipLam ϑ u' (wQ (scatW S) i k))
      (rowU S ‖siteVec N i - siteVec N k‖ i))
    (hLp : ∀ i k, Lp i j k = clipLplus S ϑ i j k)
    (hLf : ∀ a d, Lf a d = clipEntry S ϑ a d (wQ (scatW S) a d))
    (hE : ∀ i k, 0 < ‖siteVec N i - siteVec N k‖ →
      ∫ y, ‖closeNew S p j (closePhase β y) i k‖ ^ 2 * clipLam ϑ
          ((∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l *
              phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
            ∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l)
          (wQ (fun a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2) i k) ∂ν ≤
        closeNu p j i * closeNu p j k *
        (scatW S i k * clipLam ϑ (rowU S ‖siteVec N i - siteVec N k‖ i) (wQ (scatW S) i k) +
          2 * closeAperture (closeB0 S p j) * deriv (fun x => x * clipLam ϑ
              (rowU S ‖siteVec N i - siteVec N k‖ i) (x / (scatAlpha S i * scatAlpha S k)))
              (scatW S i k) * (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re +
          scatW S i k * deriv (fun u' => clipLam ϑ u' (wQ (scatW S) i k))
              (rowU S ‖siteVec N i - siteVec N k‖ i) *
            (2 * closeAperture (closeB0 S p j) / scatAlpha S i *
              (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
                ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ -
                  rowU S ‖siteVec N i - siteVec N k‖ i : ℝ) : ℂ)).re) +
          closeAperture (closeB0 S p j) * ‖closeC S p j i k‖ ^ 2 *
            (clipLplus S ϑ i j k + Ce + Ce * Real.log ϑ⁻¹ * ‖μ‖) +
          Ce * closeAperture (closeB0 S p j) * scatW S i k *
            (wQ (scatW S) i j * (1 + rowA S ‖siteVec N i - siteVec N k‖ i j /
              rowU S ‖siteVec N i - siteVec N k‖ i) + wQ (scatW S) k j))) :
    n * ((∫ z, clipF (1 + closeNew S p j (closePhase β z)) V ϑ ∂ν) - clipF S V ϑ) ≤
      ∑ i, ∑ k,
        (-(n * p) * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
            (if k = j then scatW S i j * V i j * Lf i j else 0)) +
          2 * Fd i k * V i k * (starRingEnd ℂ ((S - 1) i k) *
            ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) * (S - 1) j k)).re +
          V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
            (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) *
              (S - 1) j l) * ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ -
                rowU S ‖siteVec N i - siteVec N k‖ i : ℝ) : ℂ)).re +
          n * p * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k +
          32 / 31 * Ce * (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
          32 / 31 * Ce * Real.log ϑ⁻¹ * (n * p) * ‖μ‖ *
            (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
          Ce * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j *
            (1 + rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i) +
              wQ (scatW S) k j) * V i k)) +
          n * p * (32 / 31) ^ 2 * V i k * (scatW S i k *
            (scatW S i j / ∑ l, scatW S i l) *
            ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N j‖ +
                (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
                  ∑ l, scatW S i l) /
              (ϑ + (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖
                ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l))) +
          V i k * (p₀ * (32 * (Real.log ϑ⁻¹ + 3) * Ca +
              32 * Fintype.card (Site N) * Ca / ϑ + 13 * Real.log ϑ⁻¹) +
            (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card (Site N) *
              (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2))))) := by
  have hα0 : 0 < scatAlpha S j := lt_of_le_of_ne (cgx_alpha_nonneg S j) (Ne.symm hα)
  have hp : p ≤ 1 / 32 := hpp.trans hp₀
  obtain ⟨hσ1, hσ2⟩ := cgx_sigma_bounds S hp0.le j
  have hσ : closeRowSigma S p j ≠ 0 := by
    have : 0 < (1 - p) * scatAlpha S j := mul_pos (by linarith) hα0
    exact (lt_of_lt_of_le this hσ1).ne'
  have hℓ := cgx_ell_ge hϑ hϑe
  have hℓ0 : 0 ≤ Real.log ϑ⁻¹ := by linarith
  -- the mean of `|U|`
  have hϖ : closeAperture (closeB0 S p j) ≤ 4 * p₀ := by
    rw [cgx_aperture hS p j]
    have h4 := cgx_alpha_le hS j
    have hs0 : 0 ≤ closeRowSigma S p j := (mul_nonneg (by linarith) hα0.le).trans hσ1
    have := mul_le_mul hpp (hσ2.trans h4) hs0 (by linarith)
    linarith
  have hEU := cgx_EU (ν := ν) (cgx_U_meas (closeB0 S p j) β).norm (fun y => norm_nonneg _) hU
    hδ hU2
  have hEU0 : 0 ≤ ∫ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ∂ν :=
    integral_nonneg fun y => norm_nonneg _
  have hEU1 : ∫ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ∂ν ≤ 4 * p₀ / δ + δ / 2 :=
    hEU.trans (by gcongr)
  -- the generator as a sum over links
  rw [cgx_int_F hint V]
  have hF : clipF S V ϑ = ∑ i, ∑ k, V i k * (scatW S i k * Lf i k) := by
    unfold clipF entropyHL
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [hLf]; ring
  rw [hF, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_sub]
  set r := ‖siteVec N i - siteVec N k‖ with hr_def
  set u := rowU S r i
  obtain ⟨hu0, hu1⟩ := cgx_rowU_mem S r i
  obtain ⟨hA0, -⟩ := cgx_rowA_mem S r i j
  have hFb : |Fd i k| * ‖(S - 1) i k‖ ≤ (Real.log ϑ⁻¹ + 3) * ‖(S - 1) i k‖ := by
    rw [hFd]; exact cgx_F_bound hsym hϑ hϑe i k
  obtain ⟨hΛ0, -, hΛ1⟩ := cgx_Lu_bound (q := wQ (scatW S) i k) hϑ hu0 (cgx_q_nonneg S i k)
  rw [← hΛ] at hΛ0 hΛ1
  obtain ⟨hLp0, hLp1⟩ := cgx_Lp_le S hϑ hϑe i j k
  rw [← hLp] at hLp0 hLp1
  -- the error term
  have herr : p * (32 * (Real.log ϑ⁻¹ + 3) * Ca + 32 * Fintype.card (Site N) * Ca / ϑ +
        13 * Real.log ϑ⁻¹) + (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card (Site N) *
          (4 * p + 7 * ∫ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ∂ν)) ≤
      p₀ * (32 * (Real.log ϑ⁻¹ + 3) * Ca + 32 * Fintype.card (Site N) * Ca / ϑ +
        13 * Real.log ϑ⁻¹) + (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card (Site N) *
          (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2))) := by
    gcongr
  -- the replacement term `F_j`
  set Fj := scatW S i k * (scatW S i j / ∑ l, scatW S i l) *
    ((phiR r ‖siteVec N i - siteVec N j‖ +
        (∑ l, scatW S i l * phiR r ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l) /
      (ϑ + (∑ l, scatW S i l * phiR r ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l))
  set Jr := closeNu p j i * closeNu p j k *
    (scatW S i k * Lf i k +
      2 * closeAperture (closeB0 S p j) * Fd i k *
        (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re +
      scatW S i k * Λu i k * (2 * closeAperture (closeB0 S p j) / scatAlpha S i *
        (∑ l, starRingEnd ℂ ((S - 1) i l) * μ * closeC S p j i l *
          ((phiR r ‖siteVec N i - siteVec N l‖ - u : ℝ) : ℂ)).re) +
      closeAperture (closeB0 S p j) * ‖closeC S p j i k‖ ^ 2 *
        (Lp i j k + Ce + Ce * Real.log ϑ⁻¹ * ‖μ‖) +
      Ce * closeAperture (closeB0 S p j) * scatW S i k *
        (wQ (scatW S) i j * (1 + rowA S r i j / u) + wQ (scatW S) k j))
  by_cases hr : 0 < r
  · have hI := cgx_close_int (ν := ν) hS hsym hp0 hp hσ hβ hU hϑ hϑe i k
    have hIeq : ∫ y, scatW (1 + closeNew S p j (closePhase β y)) i k *
        clipEntry (1 + closeNew S p j (closePhase β y)) ϑ i k
          (wQ (scatW (1 + closeNew S p j (closePhase β y))) i k) ∂ν =
        ∫ y, ‖closeNew S p j (closePhase β y) i k‖ ^ 2 * clipLam ϑ
          (rowU (1 + closeNew S p j (closePhase β y)) r i)
          (wQ (scatW (1 + closeNew S p j (closePhase β y))) i k) ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [scatW, add_sub_cancel_left, clipEntry]
      rfl
    rw [hIeq]
    have hJ : ∫ y, ‖closeNew S p j (closePhase β y) i k‖ ^ 2 * clipLam ϑ
          ((∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l *
              phiR r ‖siteVec N i - siteVec N l‖) /
            ∑ l, ‖closeNew S p j (closePhase β y) i l‖ ^ 2 / closeNu p j l)
          (wQ (fun a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2) i k) ∂ν ≤ Jr := by
      have h := hE i k hr
      simp only [Jr]
      rw [hLf, hFd, hΛ, hLp]
      exact h
    exact (cgx_site_pt hS hsym hV0 hVd Lf hp0 hp hn hω hCe hℓ0 hϑ hα hμ i k
      (φ := fun l => phiR r ‖siteVec N i - siteVec N l‖) hFb hΛ0 hΛ1 hLp0 hLp1
      (fun l => (cgx_phi_mem _ _).1) (fun l => (cgx_phi_mem _ _).2) hu0 hu1 hA0 hEU0 hI
      hJ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (hV0 i k)))
  · have hV : V i k = 0 := hVr i k hr
    have hFj : 0 ≤ Fj := by
      have hs0 : 0 ≤ ∑ l, scatW S i l := Finset.sum_nonneg fun l _ => cgx_W_nonneg S i l
      have ha0 : 0 ≤ (∑ l, scatW S i l * phiR r ‖siteVec N i - siteVec N l‖) /
          ∑ l, scatW S i l := div_nonneg (Finset.sum_nonneg fun l _ =>
            mul_nonneg (cgx_W_nonneg S i l) (cgx_phi_mem _ _).1) hs0
      exact mul_nonneg (mul_nonneg (cgx_W_nonneg S i k) (div_nonneg (cgx_W_nonneg S i j) hs0))
        (div_nonneg (add_nonneg (cgx_phi_mem _ _).1 ha0) (by linarith))
    have e : n * (V i k * ((∫ y, scatW (1 + closeNew S p j (closePhase β y)) i k *
        clipEntry (1 + closeNew S p j (closePhase β y)) ϑ i k
          (wQ (scatW (1 + closeNew S p j (closePhase β y))) i k) ∂ν) -
          scatW S i k * Lf i k)) = n * (V i k * (Jr - scatW S i k * Lf i k)) := by
      rw [hV, zero_mul, zero_mul]
    rw [e]
    have hI : Jr ≤ Jr + (32 / 31) ^ 2 * p * (Fj + 5 / ϑ ^ 2 * (Fintype.card (Site N) *
        (4 * p + 7 * ∫ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ∂ν))) := by
      have : 0 ≤ (32 / 31) ^ 2 * p * (Fj + 5 / ϑ ^ 2 * (Fintype.card (Site N) *
          (4 * p + 7 * ∫ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ∂ν))) := by positivity
      linarith
    exact (cgx_site_pt hS hsym hV0 hVd Lf hp0 hp hn hω hCe hℓ0 hϑ hα hμ i k
      (φ := fun l => phiR r ‖siteVec N i - siteVec N l‖) hFb hΛ0 hΛ1 hLp0 hLp1
      (fun l => (cgx_phi_mem _ _).1) (fun l => (cgx_phi_mem _ _).2) hu0 hu1 hA0 hEU0 hI
      le_rfl).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr (hV0 i k)))

/-- The site bound is nonnegative at a site with `ω_j = 0` or `α_j = 0`. -/
private theorem cgx_R_nonneg {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) {ω : ℝ} {j : Site N}
    (hz : ω = 0 ∨ scatAlpha S j = 0) (μ : ℂ) {V : Site N → Site N → ℝ} (hV0 : ∀ i k, 0 ≤ V i k)
    {ϑ Ce ℓ E : ℝ} (hCe : 0 ≤ Ce) (hE : 0 ≤ E) (Fd Λu : Site N → Site N → ℝ)
    (Lp : Site N → Site N → Site N → ℝ) (Lf : Site N → Site N → ℝ) :
    0 ≤ ∑ i, ∑ k,
        (-ω * ((if i = j then scatW S j k * V j k * Lf j k else 0) +
            (if k = j then scatW S i j * V i j * Lf i j else 0)) +
          2 * Fd i k * V i k * (starRingEnd ℂ ((S - 1) i k) *
            ((S - 1) i j * (((ω : ℝ) : ℂ) * μ) * (S - 1) j k)).re +
          V i k * scatW S i k * Λu i k * (2 / scatAlpha S i) *
            (∑ l, starRingEnd ℂ ((S - 1) i l) * ((S - 1) i j * (((ω : ℝ) : ℂ) * μ) *
              (S - 1) j l) * ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ -
                rowU S ‖siteVec N i - siteVec N k‖ i : ℝ) : ℂ)).re +
          ω * (scatAlpha S j * scatP S j i * scatP S j k) * V i k * Lp i j k +
          32 / 31 * Ce * (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
          32 / 31 * Ce * ℓ * ω * ‖μ‖ *
            (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
          Ce * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j *
            (1 + rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i) +
              wQ (scatW S) k j) * V i k)) +
          ω * (32 / 31) ^ 2 * V i k * (scatW S i k *
            (scatW S i j / ∑ l, scatW S i l) *
            ((phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N j‖ +
                (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖) /
                  ∑ l, scatW S i l) /
              (ϑ + (∑ l, scatW S i l * phiR ‖siteVec N i - siteVec N k‖
                ‖siteVec N i - siteVec N l‖) / ∑ l, scatW S i l))) +
          V i k * E) := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
  have hVE : 0 ≤ V i k * E := mul_nonneg (hV0 i k) hE
  have hPP : 0 ≤ scatAlpha S j * scatP S j i * scatP S j k * V i k :=
    mul_nonneg (mul_nonneg (mul_nonneg (cgx_alpha_nonneg S j) (cgx_P_nonneg S j i))
      (cgx_P_nonneg S j k)) (hV0 i k)
  obtain ⟨hu0, -⟩ := cgx_rowU_mem S ‖siteVec N i - siteVec N k‖ i
  obtain ⟨hA0, -⟩ := cgx_rowA_mem S ‖siteVec N i - siteVec N k‖ i j
  have hQ : 0 ≤ Ce * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j *
      (1 + rowA S ‖siteVec N i - siteVec N k‖ i j / rowU S ‖siteVec N i - siteVec N k‖ i) +
        wQ (scatW S) k j) * V i k)) :=
    mul_nonneg hCe (mul_nonneg (cgx_alpha_nonneg S j) (mul_nonneg (mul_nonneg
      (cgx_W_nonneg S i k) (add_nonneg (mul_nonneg (cgx_q_nonneg S i j)
        (add_nonneg zero_le_one (div_nonneg hA0 hu0))) (cgx_q_nonneg S k j))) (hV0 i k)))
  have hC1 : 0 ≤ 32 / 31 * Ce * (scatAlpha S j * scatP S j i * scatP S j k * V i k) :=
    mul_nonneg (by positivity) hPP
  rcases hz with h | h
  · subst h
    simp only [neg_zero, zero_mul, Complex.ofReal_zero, mul_zero, zero_add, Complex.zero_re,
      Finset.sum_const_zero, add_zero]
    linarith
  · have hr := cgx_row_zero h
    have hc : ∀ a, (S - 1) a j = 0 := fun a => by rw [cgx_B_symm hsym]; exact hr a
    have hWr : ∀ a, scatW S j a = 0 := fun a => by unfold scatW; rw [hr a]; simp
    have hWc : ∀ a, scatW S a j = 0 := fun a => by unfold scatW; rw [hc a]; simp
    simp only [hr, hc, hWr, hWc, h, zero_mul, mul_zero, zero_div, ite_self, add_zero,
      Complex.zero_re, Finset.sum_const_zero, zero_add]
    linarith

end SiteGen

section Assembly

/-- The choice of the window `δ` and the closing probability bound `p₀` making the collected
error at most `ε`. -/
private theorem cgx_choose {K K1 K3 K4 ε : ℝ} (hK : 0 ≤ K) (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3)
    (hK4 : 0 ≤ K4) (hε : 0 < ε) :
    ∃ δ p₀ : ℝ, 0 < δ ∧ 0 < p₀ ∧ p₀ ≤ 1 / 32 ∧
      K * (p₀ * K1 + K3 * (K4 * (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2)))) ≤ ε := by
  set a := K * K3 * K4 with ha_def
  have ha : 0 ≤ a := by positivity
  set δ := ε / (7 * a + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  have hδa : 7 * a * δ ≤ ε := by
    have e : δ * (7 * a + 1) = ε := by rw [hδ_def]; field_simp
    nlinarith
  set X := K * K1 + a * (4 + 28 / δ) with hX_def
  have hX : 0 ≤ X := by positivity
  set p₀ := min (1 / 32) (ε / (2 * (X + 1))) with hp_def
  have hp : 0 < p₀ := lt_min (by norm_num) (by positivity)
  have hpX : p₀ * X ≤ ε / 2 := by
    have h1 : p₀ ≤ ε / (2 * (X + 1)) := min_le_right _ _
    have h2 : p₀ * (X + 1) ≤ ε / 2 := by
      calc p₀ * (X + 1) ≤ ε / (2 * (X + 1)) * (X + 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = ε / 2 := by field_simp
    nlinarith
  refine ⟨δ, p₀, hδ, hp, min_le_left _ _, ?_⟩
  have e : K * (p₀ * K1 + K3 * (K4 * (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2)))) =
      p₀ * X + 7 * a * δ / 2 := by
    rw [hX_def, ha_def]; field_simp; ring
  rw [e]
  linarith

/-- `ω_x = n_x p_x ≤ 1`. -/
private theorem cgx_omega_le {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (x : ι) :
    0 ≤ copyOmega τ A x ∧ copyOmega τ A x ≤ 1 := by
  unfold copyOmega copyP copyT
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hn : (0 : ℝ) ≤ openCount A x := Nat.cast_nonneg _
  have hT : 0 ≤ τ + copyBeta τ ncp * openCount A x := by positivity
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc]
  exact div_le_one_of_le₀ (by nlinarith) hT

variable {N : ℕ} [NeZero N]

/-- `|b₀| ≤ 1` for `b₀ = 1 + p B_jj`, `0 ≤ p ≤ 1`, and `|b₀| < 1` when moreover `0 < p < 1` and
`α_j ≠ 0`. -/
private theorem cgx_b_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Site N) :
    ‖closeB0 S p j‖ ≤ 1 ∧ (0 < p → p < 1 → scatAlpha S j ≠ 0 → ‖closeB0 S p j‖ < 1) := by
  have hϖ := cgx_aperture hS p j
  obtain ⟨hσ1, -⟩ := cgx_sigma_bounds S hp0 j
  have hα0 := cgx_alpha_nonneg S j
  have hσ0 : 0 ≤ closeRowSigma S p j := (mul_nonneg (by linarith) hα0).trans hσ1
  unfold closeAperture at hϖ
  have hn := norm_nonneg (closeB0 S p j)
  refine ⟨?_, fun hp hp' hα => ?_⟩
  · have : ‖closeB0 S p j‖ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hp0 hσ0]
    nlinarith
  · have hα' : 0 < scatAlpha S j := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hσ : 0 < closeRowSigma S p j := lt_of_lt_of_le (mul_pos (by linarith) hα') hσ1
    have : ‖closeB0 S p j‖ ^ 2 < 1 := by nlinarith [mul_pos hp hσ]
    nlinarith

/-- An open copy label sits at every site with `n_x > 0`. -/
private theorem cgx_label (e : Experiment) (A : Finset (Fin e.m)) {x : Site e.N}
    (hx : 0 < openCount (e.closed A) x) : ∃ a, a ∉ A ∧ (e.lab.symm a).1 = x := by
  unfold openCount at hx
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hx
  rw [Finset.mem_filter] at hk
  refine ⟨e.lab (x, k), ?_, by simp⟩
  rw [← cgx_mem_closed]; exact hk.2

/-- The final comparison of constants in (43.29). -/
private theorem cgx_final {G0 X TS Cf C D ℓ E Err Q J Er ε : ℝ} (h1 : G0 ≤ X)
    (h2 : X ≤ TS + Cf * D + Cf * ℓ * (E + Q + J) + Er) (hE : E ≤ Err) (hEr : Er ≤ ε)
    (hC : Cf ≤ C) (hC0 : 0 ≤ C) (hD : 0 ≤ D) (hE0 : 0 ≤ E) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (hℓ : 0 ≤ ℓ) : G0 ≤ TS + C * D + C * ℓ * (Err + Q + J) + ε := by
  have a1 : Cf * D ≤ C * D := mul_le_mul_of_nonneg_right hC hD
  have a2 : Cf * ℓ * (E + Q + J) ≤ C * ℓ * (Err + Q + J) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hℓ)
      (by linarith : 0 ≤ E + Q + J)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 hℓ))
  linarith

/-- `u_s(r) ≤ r²`. -/
private theorem cgx_w_le_sq {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b r : ℝ) :
    profU ψ b r ≤ r ^ 2 := by
  unfold profU; split_ifs
  · exact mul_le_of_le_one_right (sq_nonneg _) (hψ.le_one _)
  · positivity

variable {N : ℕ} [NeZero N]

/-- The replacement and difference parts of the spatial error are nonnegative. -/
private theorem cgx_E13_nonneg (S : Matrix (Site N) (Site N) ℂ) {ψ b : ℝ → ℝ} {β : ℝ}
    (hψ : IsLogLip β ψ) {G : ℝ × ℝ → Site N → ℝ} (L₀ s : ℝ) (y : ℝ × ℝ) :
    0 ≤ (∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
        (|clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| +
          |clipV ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖| +
          |clipV ψ b G L₀ s y j k - G y j * profU ψ (b s) ‖siteVec N j - siteVec N k‖| +
          |G y i - G y j| * (profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
            profU ψ (b s) ‖siteVec N j - siteVec N k‖ +
            profU ψ (b s) ‖siteVec N i - siteVec N k‖))) +
      (∑ i, ∑ j, scatW S i j * |G y i - G y j| *
        ((∑ k, scatP S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖) +
          ∑ k, scatP S j k * profU ψ (b s) ‖siteVec N j - siteVec N k‖)) := by
  have hw := fun t => cgx_w_nonneg hψ (b s) t
  refine add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (cgx_W_nonneg S i j)
      (cgx_P_nonneg S j k)) ?_) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (cgx_W_nonneg S i j) (abs_nonneg _)) (add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (cgx_P_nonneg S i k) (hw _))
      (Finset.sum_nonneg fun k _ => mul_nonneg (cgx_P_nonneg S j k) (hw _))))
  have := mul_nonneg (abs_nonneg (G y i - G y j))
    (add_nonneg (add_nonneg (hw ‖siteVec N i - siteVec N j‖) (hw ‖siteVec N j - siteVec N k‖))
      (hw ‖siteVec N i - siteVec N k‖))
  positivity

/-- `E_sp ≥ 0`. -/
private theorem cgx_err_nonneg (S : Matrix (Site N) (Site N) ℂ) {ψ b : ℝ → ℝ} {β : ℝ}
    (hψ : IsLogLip β ψ) {G : ℝ × ℝ → Site N → ℝ} (hG : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (y : ℝ × ℝ) : 0 ≤ clipErr S ψ b G L₀ s Δ y :=
  (cgx_E13_nonneg S (b := b) hψ (G := G) L₀ s y).trans (cgx_err_ge S hG L₀ s hΔ y)

/-- `d_i ≥ 0`. -/
private theorem cgx_siteEnergy_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (cgx_W_nonneg S i j) (by unfold chordSq; positivity)

end Assembly


/-- (43.29) at a fixed state of the experiment and centre: the generator of `ℱ`
with frozen weights is at most the transfer sum with the weights `ω_j g_j W_{ij} P_{jk}` plus
`C D_w`, `Cℓ` times the spatial error, the feed terms, and `ε` once `max p_j ≤ p₀`, with `p₀`
uniform in the copy count `n_cp`; the feed terms integrate to at most `C 𝒥`. -/
theorem clip_gen {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → 0 ≤ e.τ →
      e.τ ≤ 1 →
    ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ Real.exp (-1) → ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℝ, 0 < p₀ ∧
    ∀ ncp : ℕ,
      let e' := e.withNcp ncp
      copyBeta e'.τ e'.ncp / (shiftCut e'.M / markProb e'.M) ≤ c₀ →
    ∀ (w : e'.Sample), (∀ x, 0 ≤ w.2 x) → ∀ (A : Finset (Fin e'.m)) (y : Fin e'.m → ℝ),
      (∀ i, copyP e'.τ (e'.closed A) i ≤ p₀) →
    ∀ (m : ℕ) (L₀ : ℝ) (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ →
      L₀ ≤ e'.N →
    ∀ (β : ℝ) (b ψ : ℝ → ℝ) (s Δ : ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ → 0 ≤ Δ →
      let S := e'.state w A y
      let G : ℝ × ℝ → Site e'.N → ℝ := fun yc i =>
        gKer e'.N (m + 1) (clipG e'.N L₀ π) yc (siteEmb i)
      let r : Site e'.N → Site e'.N → ℝ := fun a d => ‖siteVec e'.N a - siteVec e'.N d‖
      let wt : ℝ → ℝ := profU ψ (b s)
      let ℓ := Real.log ϑ⁻¹
      let ωc : Site e'.N → ℝ := fun j => copyOmega e'.τ (e'.closed A) j
      let μ := e'.copyMean w A y
      let U₀ := (S - 1) * Matrix.diagonal (fun j => (ωc j : ℂ) * μ j) * (S - 1)
      let wo : ℝ × ℝ → Site e'.N → Site e'.N → ℝ := fun yc => oneWeight ψ b G s yc
      let Dw : ℝ × ℝ → ℝ := fun yc => wEnergy S (wo yc)
      let Mo : ℝ × ℝ → ℝ := fun yc => ∑ i, ∑ k, wo yc i k * ‖U₀ i k‖ ^ 2
      let Jo : ℝ × ℝ → ℝ := fun yc => ∑ j, ωc j * ‖μ j‖ *
        ((∑ k, scatW S j k * wo yc j k) +
          scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * wo yc i k)
      (∀ yc, clockGen (fun _ => e'.shift)
          (fun A' y' _ => clipF (e'.state w A' y') (clipV ψ b G L₀ s yc) ϑ) A y 0 ≤
        (∑ j, ∑ i, ∑ k, ωc j * G yc j * scatW S i j * scatP S j k *
            (wt (r i k) * clipLplus S ϑ i j k -
              wt (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j) -
              wt (r j k) * clipEntry S ϑ j k (wQ (scatW S) j k))) +
          C * Dw yc + C * ℓ * (clipErr S ψ b G L₀ s Δ yc + Real.sqrt (Dw yc * Mo yc) + Jo yc) +
          ε) ∧
      ∫ yc in torusBox e'.N, (Mo yc + Jo yc) ≤ C * e'.feedJ w A y := by
  obtain ⟨c₁, Ce, hc₁, hCe, hent⟩ := clip_entry hχ
  obtain ⟨c₂, Ca, hc₂, hCa, hang⟩ := angular_moments hχ
  obtain ⟨c₃, hc₃, hUm⟩ := close_U_moments hχ
  obtain ⟨Cdy, hCdy, hdy⟩ := dyadic_sums
  have hCf0 : 0 ≤ 51 + 21 * |Ca| + 30 * Ce + 3 * Ce * Cdy + 2 * Cdy := by positivity
  refine ⟨min c₁ (min c₂ c₃), 51 + 21 * |Ca| + 30 * Ce + 3 * Ce * Cdy + 2 * Cdy +
    (16 * (|Ca| + 1) + 5), lt_min hc₁ (lt_min hc₂ hc₃), by positivity, ?_⟩
  intro e heχ hM hτ0 hτ1 ϑ hϑ hϑe ε hε
  have hℓ := cgx_ell_ge hϑ hϑe
  have hℓ0 : 0 ≤ Real.log ϑ⁻¹ := by linarith
  obtain ⟨δ, p₀, hδ, hp₀0, hp₀, hch⟩ := cgx_choose
    (K := Fintype.card (Site e.N) * (15 * ∑ a : Site e.N, ∑ d : Site e.N,
      ‖siteVec e.N a - siteVec e.N d‖ ^ 2))
    (K1 := 32 * (Real.log ϑ⁻¹ + 3) * Ca + 32 * Fintype.card (Site e.N) * Ca / ϑ +
      13 * Real.log ϑ⁻¹) (K3 := (32 / 31) ^ 2 * (5 / ϑ ^ 2)) (K4 := Fintype.card (Site e.N))
    (by positivity) (by positivity) (by positivity) (by positivity) hε
  refine ⟨p₀, hp₀0, ?_⟩
  intro ncp e' hc₀ w hw A y hpA m L₀ π hπ hmL hLN β b ψ s Δ hβ hβ2 hψ hΔ S G r wt ℓ ωc μ U₀ wo
    Dw Mo Jo
  have hτ0' : 0 ≤ e'.τ := hτ0
  have hτ1' : e'.τ ≤ 1 := hτ1
  have := hπ
  have hsp : IsSpreadKernel e'.N 15 (2 ^ m) G := cgx_spread hmL hLN
  have hG0 : ∀ yc i, 0 ≤ G yc i := hsp.nonneg
  obtain ⟨hSu, hsym⟩ := Experiment.state_unitary e' hτ0' hτ1' hw A y
  have hβs0 : 0 ≤ copyBeta e'.τ e'.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hΛ : 0 < shiftCut e'.M / markProb e'.M :=
    div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hχ' : IsShiftCutoff e'.χ := heχ ▸ hχ
  have := Experiment.shift_isProb e' hχ'
  have hsh : e'.shift =
      shiftLaw χ (shiftCut e'.M / markProb e'.M) (copyBeta e'.τ e'.ncp).toNNReal := by
    change shiftLaw e.χ _ _ = _
    rw [heχ]
  have hω : ∀ j, 0 ≤ ωc j ∧ ωc j ≤ 1 := fun j => cgx_omega_le hτ0' hτ1' _ j
  have hpj0 : ∀ j, 0 ≤ copyP e'.τ (e'.closed A) j := fun j => by
    unfold copyP copyT
    have : (0 : ℝ) ≤ openCount (e'.closed A) j := Nat.cast_nonneg _
    positivity
  -- the second conjunct
  have hint2 : ∀ i k, Integrable (fun yc => wo yc i k) (volume.restrict (torusBox e'.N)) :=
    fun i k => (Integrable.of_integral_ne_zero (by rw [hsp.mass i]; norm_num)).mul_const _
  have hbd2 : ∀ i k, ∫ yc in torusBox e'.N, wo yc i k ≤
      ‖siteVec e'.N i - siteVec e'.N k‖ ^ 2 := fun i k => by
    change ∫ yc in torusBox e'.N, G yc i * profU ψ (b s) ‖siteVec e'.N i - siteVec e'.N k‖ ≤ _
    rw [integral_mul_const, hsp.mass i, one_mul]
    exact cgx_w_le_sq hψ _ _
  have hfeed0 : 0 ≤ e'.feedJ w A y := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hω j).1 (norm_nonneg _)) (cgx_siteEnergy_nonneg _ j)
  have hD0 : ∀ yc, 0 ≤ Dw yc := fun yc => Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun k _ => mul_nonneg (cgx_W_nonneg S i k) (mul_nonneg (hG0 yc i) (cgx_w_nonneg hψ _ _))
  have hJo0 : ∀ yc, 0 ≤ Jo yc := fun yc => Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (hω j).1 (norm_nonneg _)) (add_nonneg
      (Finset.sum_nonneg fun k _ => mul_nonneg (cgx_W_nonneg S j k)
        (mul_nonneg (hG0 yc j) (cgx_w_nonneg hψ _ _)))
      (mul_nonneg (cgx_alpha_nonneg S j) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (cgx_P_nonneg S j i)
          (cgx_P_nonneg S j k)) (mul_nonneg (hG0 yc i) (cgx_w_nonneg hψ _ _)))))
  rcases eq_or_lt_of_le hβs0 with hβ0 | hβs
  · -- no shift: the closures leave the state unchanged and all `ω_j` vanish
    have hωc0 : ∀ j, ωc j = 0 := fun j => by
      change (openCount (e'.closed A) j : ℝ) * (copyBeta e'.τ e'.ncp / _) = 0
      rw [← hβ0]; simp
    have hdir : e'.shift = Measure.dirac 0 := by
      rw [hsh, ← hβ0, Real.toNNReal_zero]; exact cgx_shiftLaw_zero hχ _
    refine ⟨fun yc => ?_, ?_⟩
    · have hgen0 : clockGen (fun _ => e'.shift) (fun A' y' _ =>
          clipF (e'.state w A' y') (clipV ψ b G L₀ s yc) ϑ) A y 0 = 0 := by
        unfold clockGen
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.mem_compl] at ha
        simp only
        rw [hdir, integral_dirac, cgx_state_beta0 e' hβ0.symm w y ha, sub_self]
      have hTS0 : ∑ j, ∑ i, ∑ k, ωc j * G yc j * scatW S i j * scatP S j k *
          (wt (r i k) * clipLplus S ϑ i j k -
            wt (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j) -
            wt (r j k) * clipEntry S ϑ j k (wQ (scatW S) j k)) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero
          fun k _ => by rw [hωc0 j]; ring
      have hE0 := cgx_err_nonneg S (b := b) hψ hG0 L₀ s hΔ yc
      have hq := Real.sqrt_nonneg (Dw yc * Mo yc)
      have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 51 + 21 * |Ca| + 30 * Ce + 3 * Ce * Cdy +
        2 * Cdy + (16 * (|Ca| + 1) + 5)) (hD0 yc)
      have h2 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 51 + 21 * |Ca| + 30 * Ce +
        3 * Ce * Cdy + 2 * Cdy + (16 * (|Ca| + 1) + 5)) hℓ0)
        (add_nonneg (add_nonneg hE0 hq) (hJo0 yc))
      rw [hgen0, hTS0]
      linarith
    · have hsec := cgx_second hSu hsym ωc μ hω (C₀ := ∑ j, ‖μ j‖)
        (fun j => Finset.single_le_sum (f := fun j => ‖μ j‖) (fun j _ => norm_nonneg _)
          (Finset.mem_univ j)) (fun yc i k => wo yc i k) hint2 hbd2
      have hfeed : e'.feedJ w A y = 0 := Finset.sum_eq_zero fun j _ => by
        change ωc j * _ * _ = 0
        rw [hωc0 j]; ring
      have h := hsec.trans_eq (show _ = (16 * (|∑ j, ‖μ j‖| + 1) + 5) * e'.feedJ w A y from rfl)
      rw [hfeed, mul_zero] at h
      rw [hfeed, mul_zero]
      exact h
  · -- positive shift width
    have hcmin := hc₀
    have hc1 : copyBeta e'.τ e'.ncp / (shiftCut e'.M / markProb e'.M) ≤ c₁ :=
      hcmin.trans (min_le_left _ _)
    have hc2 : copyBeta e'.τ e'.ncp / (shiftCut e'.M / markProb e'.M) ≤ c₂ :=
      hcmin.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc3 : copyBeta e'.τ e'.ncp / (shiftCut e'.M / markProb e'.M) ≤ c₃ :=
      hcmin.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpx : ∀ x, 0 < openCount (e'.closed A) x →
        0 < copyP e'.τ (e'.closed A) x ∧ copyP e'.τ (e'.closed A) x < 1 := fun x hx => by
      refine ⟨?_, (hpA x).trans_lt (by linarith)⟩
      unfold copyP copyT
      have : (0 : ℝ) < openCount (e'.closed A) x := Nat.cast_pos.2 hx
      positivity
    have hμ : ∀ j, ‖μ j‖ ≤ Ca := fun j => by
      change ‖e'.copyMean w A y j‖ ≤ Ca
      unfold Experiment.copyMean
      split_ifs with hj
      · rw [hsh]
        have hb1 := (cgx_b_le hSu (hpj0 j) (by linarith [hpA j]) j).1
        rcases eq_or_lt_of_le hb1 with h | h
        · unfold closeMean
          split_ifs with h'
          · rw [norm_zero]; linarith
          · exact absurd h h'
        · exact (hang _ _ hβs hΛ hc2 _ h).2.1
      · rw [norm_zero]; linarith
    refine ⟨fun yc => ?_, ?_⟩
    · set V := clipV ψ b G L₀ s yc with hV_def
      rw [cgx_gen e' hτ0' hτ1' hβs hw A y hpx hϑ hϑe V]
      have hVm := fun i k => cgx_clipV_mem hψ b hG0 L₀ s yc i k
      have hV0 : ∀ i k, 0 ≤ V i k := fun i k => (hVm i k).1
      have hVw : ∀ i k, V i k ≤ G yc i * wt ‖siteVec e'.N i - siteVec e'.N k‖ :=
        fun i k => (hVm i k).2.1
      have hVd : ∀ i, V i i = 0 := fun i => (hVm i i).2.2
      have hVr : ∀ i k, ¬ 0 < ‖siteVec e'.N i - siteVec e'.N k‖ → V i k = 0 := fun i k h =>
        le_antisymm (by have := hVw i k; rw [show wt _ = 0 from cgx_w_zero ψ (b s) h,
          mul_zero] at this; exact this) (hV0 i k)
      set Fd : Site e'.N → Site e'.N → ℝ := fun i k => deriv (fun x => x * clipLam ϑ
        (rowU S ‖siteVec e'.N i - siteVec e'.N k‖ i) (x / (scatAlpha S i * scatAlpha S k)))
        (scatW S i k) with hFd_def
      set Λu : Site e'.N → Site e'.N → ℝ := fun i k => deriv
        (fun u' => clipLam ϑ u' (wQ (scatW S) i k)) (rowU S ‖siteVec e'.N i - siteVec e'.N k‖ i)
        with hΛu_def
      set Lp : Site e'.N → Site e'.N → Site e'.N → ℝ := fun i j k => clipLplus S ϑ i j k
        with hLp_def
      set Lf : Site e'.N → Site e'.N → ℝ := fun a d => clipEntry S ϑ a d (wQ (scatW S) a d)
        with hLf_def
      have hT := cgx_total hSu hsym (fun j => (openCount (e'.closed A) j : ℝ))
        (fun j => copyP e'.τ (e'.closed A) j) (fun j => (hω j).1) (fun j => (hω j).2) μ
        hCa.le hμ (fun i => G yc i) (fun i => hG0 yc i) wt (cgx_w_nonneg hψ (b s))
        (fun t ht => cgx_w_zero ψ (b s) ht)
        (fun i j k => cgx_w_tri hψ hβ2 (b s) (norm_sub_le_norm_sub_add_norm_sub _ _ _))
        V hV0 hVw hϑ hℓ hCe.le hCdy.le
        (fun i v hv => (hdy e'.N β ψ (b s) hβ hβ2 hψ S i i).1 v hv)
        (fun i j => (hdy e'.N β ψ (b s) hβ hβ2 hψ S i j).2.1) Lf
        (fun a d => (cgx_entry_le S hϑ hϑe a d).1) (fun a d => (cgx_entry_le S hϑ hϑe a d).2) Lp
        (fun i j k => (cgx_Lp_le S hϑ hϑe i j k).1) (fun i j k => (cgx_Lp_le S hϑ hϑe i j k).2)
        Fd (fun i k => cgx_F_bound hsym hϑ hϑe i k) Λu
        (fun i k => (cgx_Lu_bound hϑ (cgx_rowU_mem S _ i).1 (cgx_q_nonneg S i k)).1)
        (fun i k => (cgx_Lu_bound hϑ (cgx_rowU_mem S _ i).1 (cgx_q_nonneg S i k)).2.1)
        (p₀ * (32 * (Real.log ϑ⁻¹ + 3) * Ca + 32 * Fintype.card (Site e'.N) * Ca / ϑ +
          13 * Real.log ϑ⁻¹) + (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card (Site e'.N) *
            (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2))))
      dsimp only at hT
      -- the collected error
      have hEb0 : 0 ≤ p₀ * (32 * (Real.log ϑ⁻¹ + 3) * Ca +
          32 * Fintype.card (Site e'.N) * Ca / ϑ + 13 * Real.log ϑ⁻¹) +
          (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card (Site e'.N) *
            (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2))) := by positivity
      have h2m : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have hSV : ∑ i, ∑ k, V i k ≤
          15 * ∑ a : Site e'.N, ∑ d : Site e'.N, ‖siteVec e'.N a - siteVec e'.N d‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => (hVw i k).trans ?_
        exact mul_le_mul ((hsp.le yc i).trans (div_le_self (by norm_num) h2m))
          (cgx_w_le_sq hψ _ _) (cgx_w_nonneg hψ _ _) (by norm_num)
      have hch' : (Fintype.card (Site e'.N) : ℝ) * (15 * ∑ a : Site e'.N, ∑ d : Site e'.N,
          ‖siteVec e'.N a - siteVec e'.N d‖ ^ 2) * (p₀ * (32 * (Real.log ϑ⁻¹ + 3) * Ca +
            32 * Fintype.card (Site e'.N) * Ca / ϑ + 13 * Real.log ϑ⁻¹) +
          (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card (Site e'.N) *
            (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2)))) ≤ ε := hch
      have hEr : (Fintype.card (Site e'.N) : ℝ) * (p₀ * (32 * (Real.log ϑ⁻¹ + 3) * Ca +
            32 * Fintype.card (Site e'.N) * Ca / ϑ + 13 * Real.log ϑ⁻¹) +
          (32 / 31) ^ 2 * (5 / ϑ ^ 2) * (Fintype.card (Site e'.N) *
            (4 * p₀ + 7 * (4 * p₀ / δ + δ / 2)))) * ∑ i, ∑ k, V i k ≤ ε := by
        refine le_trans ?_ hch'
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSV (by positivity)) hEb0
      have hErr := cgx_err_ge S (ψ := ψ) (b := b) hG0 L₀ s hΔ yc
      have hE0 := cgx_E13_nonneg S (b := b) hψ (G := G) L₀ s yc
      refine cgx_final (Finset.sum_le_sum fun x _ => ?_) hT hErr hEr
        (le_add_of_nonneg_right (by positivity)) (by positivity) (hD0 yc) hE0
        (Real.sqrt_nonneg _) (hJo0 yc) hℓ0
      by_cases hx : openCount (e'.closed A) x = 0
      · refine Eq.trans_le ?_ (cgx_R_nonneg hsym
          (ω := (openCount (e'.closed A) x : ℝ) * copyP e'.τ (e'.closed A) x)
          (Or.inl (by rw [hx]; simp)) (μ x) hV0 hCe.le hEb0 Fd Λu Lp Lf)
        rw [hx, Nat.cast_zero, zero_mul]
      by_cases hα : scatAlpha S x = 0
      · have hr := cgx_row_zero hα
        have hc : ∀ a, (S - 1) a x = 0 := fun a => by rw [cgx_B_symm hsym]; exact hr a
        refine Eq.trans_le ?_ (cgx_R_nonneg hsym (Or.inr hα) (μ x) hV0 hCe.le hEb0 Fd Λu Lp Lf)
        have hcn : ∀ (q : ℝ) (z : ℂ), closeNew (e'.state w A y) q x z = e'.state w A y - 1 :=
          cgx_closeNew_zero hr hc
        simp only [hcn, add_sub_cancel, integral_const, probReal_univ,
          one_smul, sub_self, mul_zero]
      have hn : 0 < openCount (e'.closed A) x := Nat.pos_of_ne_zero hx
      obtain ⟨hp0x, hp1x⟩ := hpx x hn
      have hp32 : copyP e'.τ (e'.closed A) x ≤ 1 / 32 := (hpA x).trans hp₀
      have hb' := (cgx_b_le hSu hp0x.le hp1x.le x).2 hp0x hp1x hα
      have hUm' := hUm _ _ hβs hΛ hc3 _ hb'
      obtain ⟨a, ha, hax⟩ := cgx_label e' A hn
      obtain ⟨hm, hu⟩ := cgx_close_meas e' hτ0' hτ1' hβs hw y ha (by rw [hax]; exact hp0x)
        (by rw [hax]; exact hp1x)
      rw [hax] at hm hu
      have hσ : closeRowSigma S (copyP e'.τ (e'.closed A) x) x ≠ 0 := by
        obtain ⟨hσ1, -⟩ := cgx_sigma_bounds S hp0x.le x
        have hα0 : 0 < scatAlpha S x := lt_of_le_of_ne (cgx_alpha_nonneg S x) (Ne.symm hα)
        exact (lt_of_lt_of_le (mul_pos (by linarith) hα0) hσ1).ne'
      have hμx : μ x = closeMean (shiftLaw χ (shiftCut e'.M / markProb e'.M)
          (copyBeta e'.τ e'.ncp).toNNReal) (copyBeta e'.τ e'.ncp)
          (closeB0 S (copyP e'.τ (e'.closed A) x) x) := by
        change e'.copyMean w A y x = _
        unfold Experiment.copyMean
        split_ifs
        rw [hsh]; rfl
      exact cgx_site_gen hSu hsym hp0x (hpA x) hp₀ (Nat.cast_nonneg _) (hω x).2 hβs
        (ν := e'.shift) hα hCe.le hCa.le hδ (hμ x) hV0 hVd hVr hϑ hϑe
        (fun z => (hUm'.1 _ (norm_closePhase hβs z)).trans (by linarith))
        (by rw [hsh]; exact hUm'.2.2.2)
        (fun i k => cgx_termF_int hm hu hϑ hϑe i k)
        Fd Λu Lp Lf (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun i k hr => by
          have h := hent _ _ hβs hΛ hc1 ϑ hϑ hϑe S hSu hsym _ hp0x hp32 x hσ i k hr
          rw [hμx, hsh]
          exact h)
    · have hsec := cgx_second hSu hsym ωc μ hω hμ (fun yc i k => wo yc i k) hint2 hbd2
      refine hsec.trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCf0) hfeed0

end Anderson2D.Variation
