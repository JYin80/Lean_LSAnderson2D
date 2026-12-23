module

public import Anderson2D.Legs.PathEst

/-!
# The floor at the last time

The terminal log determinant of §25.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

/-! ### Compensated sums under a past event -/

section Compensated

/-- `e^y ≤ 1 + y + (y²/2)(1 + |y|)` for `|y| ≤ 1`. -/
private theorem lastFloor_exp {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 * (1 + |y|) := by
  have h := (abs_le.1 (Real.exp_bound hy (n := 3) (by norm_num))).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have h3 : |y| ^ 3 = y ^ 2 * |y| := by rw [pow_succ, sq_abs]
  rw [h3] at h
  have h4 : 0 ≤ y ^ 2 * |y| := by positivity
  norm_num at h
  linarith

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The conditional exponential moment of a bounded centred variable. -/
private theorem lastFloor_mgf [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {b c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    (h0 : μ[X | m] =ᵐ[μ] 0) (h2 : μ[fun ω => X ω ^ 2 | m] ≤ᵐ[μ] fun _ => c) (t : ℝ)
    (ht : |t| * (2 * b) < 1) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      μ[fun ω => Real.exp (t * X ω) | m] ≤ᵐ[μ]
        fun _ => Real.exp (t ^ 2 * c / (2 * (1 - 2 * |t| * b))) := by
  obtain ⟨u, hu⟩ : ∃ u, u = |t| * b := ⟨_, rfl⟩
  have hu1 : u < 1 / 2 := by rw [hu]; linarith
  have htX : ∀ᵐ ω ∂μ, |t * X ω| ≤ u := hb.mono fun ω h => by
    rw [abs_mul, hu]; exact mul_le_mul_of_nonneg_left h (abs_nonneg t)
  have hu0 : 0 ≤ u := by
    obtain ⟨ω, hω⟩ := htX.exists
    exact (abs_nonneg _).trans hω
  have hXi : Integrable X μ :=
    Integrable.of_bound hX b (hb.mono fun ω h => by rwa [Real.norm_eq_abs])
  have hX2 : Integrable (fun ω => X ω ^ 2) μ :=
    Integrable.of_bound (hX.pow 2) (b ^ 2) (hb.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hei : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))
      (Real.exp u) (htX.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (abs_le.1 h).2)
  refine ⟨hei, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = t ^ 2 / 2 * (1 + u) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hdom : (fun ω => Real.exp (t * X ω)) ≤ᵐ[μ] fun ω => 1 + (t * X ω + k * X ω ^ 2) := by
    filter_upwards [htX] with ω h
    refine (lastFloor_exp (h.trans (by linarith))).trans ?_
    have h1 : (t * X ω) ^ 2 / 2 * (1 + |t * X ω|) ≤ (t * X ω) ^ 2 / 2 * (1 + u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (t * X ω) ^ 2 / 2 * (1 + u) = k * X ω ^ 2 := by rw [hk]; ring
    linarith
  have hsum : Integrable (fun ω => t * X ω + k * X ω ^ 2) μ :=
    (hXi.const_mul t).add (hX2.const_mul k)
  have hE : μ[fun ω => 1 + (t * X ω + k * X ω ^ 2) | m] =ᵐ[μ]
      fun ω => 1 + (t * μ[X | m] ω + k * μ[fun ω => X ω ^ 2 | m] ω) := by
    have e1 := condExp_add (integrable_const (1 : ℝ) (μ := μ)) hsum m
    have e2 := condExp_add (hXi.const_mul t) (hX2.const_mul k) m
    have e3 := condExp_smul (μ := μ) t X m
    have e4 := condExp_smul (μ := μ) k (fun ω => X ω ^ 2) m
    filter_upwards [e1, e2, e3, e4] with ω h1 h2 h3 h4
    change μ[(fun _ => (1 : ℝ)) + (fun ω => t * X ω + k * X ω ^ 2) | m] ω = _
    rw [h1, Pi.add_apply, condExp_const hm]
    congr 1
    change μ[(fun ω => t * X ω) + (fun ω => k * X ω ^ 2) | m] ω = _
    rw [h2, Pi.add_apply]
    congr 1
  filter_upwards [condExp_mono hei ((integrable_const (1 : ℝ)).add hsum) hdom, hE, h0, h2]
    with ω h1 h3 h4 h5
  refine h1.trans ?_
  change μ[fun ω => 1 + (t * X ω + k * X ω ^ 2) | m] ω ≤ _
  rw [h3, h4]
  have h6 : k * c ≤ t ^ 2 * c / (2 * (1 - 2 * |t| * b)) := by
    have hd : 0 < 2 * (1 - 2 * |t| * b) := by linarith
    rw [le_div_iff₀ hd, hk, show 2 * |t| * b = 2 * u by rw [hu]; ring]
    have h7 : (1 + u) * (1 - 2 * u) ≤ 1 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (sq_nonneg t) hc)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h5 hk0
  have h8 := Real.add_one_le_exp (t ^ 2 * c / (2 * (1 - 2 * |t| * b)))
  simp only [Pi.zero_apply, mul_zero, zero_add]
  linarith

/-- Conditional expectations given a past are the same under the measure conditioned on an event
of that past. -/
private theorem lastFloor_cond [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[m] E) (hE0 : μ E ≠ 0) {f : Ω → ℝ} (hf : Integrable f μ) :
    (ProbabilityTheory.cond μ E)[f | m] =ᵐ[ProbabilityTheory.cond μ E] μ[f | m] := by
  have := cond_isProbabilityMeasure hE0
  have hint : ∀ {g : Ω → ℝ}, Integrable g μ → Integrable g (ProbabilityTheory.cond μ E) :=
    fun hg => hg.restrict.smul_measure (ENNReal.inv_ne_top.2 hE0)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hint hf)
    (fun s _ _ => (hint integrable_condExp).integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    Measure.restrict_restrict (hm _ hs), setIntegral_condExp hm hf (hs.inter hE)]

/-- A maximal bound for a compensated sum of bounded increments, given an event of the past. -/
private theorem lastFloor_freedman [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → ℝ) (c : ℕ → ℝ) (B : ℝ) (K : ℕ) (hξ : ∀ j, Measurable[𝓕 (j + 1)] (ξ j))
    (hb : ∀ j ω, |ξ j ω| ≤ B) (hc : ∀ j, 0 ≤ c j)
    (hv : ∀ j, μ[fun ω => ξ j ω ^ 2 | 𝓕 j] ≤ᵐ[μ] fun _ => c j) (E : Set Ω)
    (hE : MeasurableSet[𝓕 0] E) (x : ℝ) (hx : 0 ≤ x) :
    μ (E ∩ {ω | ∃ j ≤ K, x ≤ |∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)|}) ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 /
        (2 * ((∑ j ∈ Finset.range K, c j) + 4 * B * x)))) * μ E := by
  by_cases hE0 : μ E = 0
  · rw [hE0, mul_zero]
    exact (measure_mono_null Set.inter_subset_left hE0).le
  have hP := cond_isProbabilityMeasure hE0
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ProbabilityTheory.cond μ E := ⟨_, rfl⟩
  rw [← hν] at hP
  have hac : ν ≪ μ := hν ▸ cond_absolutelyContinuous
  obtain ⟨ω₀, -⟩ : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := measure_univ (μ := μ)
    rw [h, measure_empty] at this
    exact zero_ne_one this
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 ω₀)
  have hξ0 : ∀ j, Measurable (ξ j) := fun j => (hξ j).mono (𝓕.le _) le_rfl
  have hξi : ∀ j, Integrable (ξ j) μ := fun j =>
    Integrable.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hξi2 : ∀ j, Integrable (fun ω => ξ j ω ^ 2) μ := fun j =>
    Integrable.of_bound ((hξ0 j).pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb j ω) 2)
  have hD : ∀ j, ν[ξ j | 𝓕 j] =ᵐ[ν] μ[ξ j | 𝓕 j] := fun j => by
    rw [hν]; exact lastFloor_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi j)
  have hS : ∀ j, ν[fun ω => ξ j ω ^ 2 | 𝓕 j] =ᵐ[ν] μ[fun ω => ξ j ω ^ 2 | 𝓕 j] := fun j => by
    rw [hν]; exact lastFloor_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi2 j)
  have hiν : ∀ j, Integrable (ξ j) ν := fun j =>
    Integrable.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hDb : ∀ j, ∀ᵐ ω ∂ν, |μ[ξ j | 𝓕 j] ω| ≤ B := fun j => by
    exact hac.ae_le (ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun ω => hb j ω))
  have hmem : ∀ j, MemLp (ξ j) 2 ν := fun j =>
    MemLp.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hstep : ∀ j, ∀ t : ℝ, |t| * (2 * (2 * B)) < 1 →
      Integrable (fun ω => Real.exp (t * (ξ j ω - μ[ξ j | 𝓕 j] ω))) ν ∧
      ν[fun ω => Real.exp (t * (ξ j ω - μ[ξ j | 𝓕 j] ω)) | 𝓕 j] ≤ᵐ[ν]
        fun _ => Real.exp (t ^ 2 * c j / (2 * (1 - 2 * |t| * (2 * B)))) := by
    intro j t ht
    have hDi : Integrable (μ[ξ j | 𝓕 j]) ν :=
      Integrable.of_bound ((stronglyMeasurable_condExp.mono (𝓕.le j)).aestronglyMeasurable) B
        ((hDb j).mono fun ω h => by rwa [Real.norm_eq_abs])
    refine lastFloor_mgf (𝓕.le j) ((hiν j).sub hDi).aestronglyMeasurable (hc j) ?_ ?_ ?_ t ht
    · filter_upwards [hDb j] with ω h
      exact (abs_sub _ _).trans (by linarith [hb j ω])
    · have h1 := condExp_sub (hiν j) hDi (𝓕 j)
      have h2 : ν[μ[ξ j | 𝓕 j] | 𝓕 j] = μ[ξ j | 𝓕 j] :=
        condExp_of_stronglyMeasurable (𝓕.le j) stronglyMeasurable_condExp hDi
      filter_upwards [h1, hD j] with ω h3 h4
      change ν[ξ j - μ[ξ j | 𝓕 j] | 𝓕 j] ω = 0
      rw [h3, Pi.sub_apply, h2, h4, sub_self]
    · have h1 := condVar_ae_le_condExp_sq (𝓕.le j) (hmem j)
      have h2 : ν[fun ω => (ξ j ω - μ[ξ j | 𝓕 j] ω) ^ 2 | 𝓕 j] =ᵐ[ν] Var[ξ j; ν | 𝓕 j] :=
        condExp_congr_ae ((hD j).mono fun ω h => by
          change (ξ j ω - μ[ξ j | 𝓕 j] ω) ^ 2 = (ξ j ω - ν[ξ j | 𝓕 j] ω) ^ 2
          rw [h])
      filter_upwards [h1, h2, hS j, hac.ae_le (hv j)] with ω h3 h4 h5 h6
      exact h4.le.trans (h3.trans (h5.le.trans h6))
  have hF := freedman_maximal (P := ν) 𝓕
    (fun j ω => ∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)) c (2 * B) K
    (fun j => Finset.measurable_sum _ fun i hi =>
      ((hξ i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl).sub
        ((stronglyMeasurable_condExp.measurable).mono
          (𝓕.mono (Finset.mem_range.1 hi).le) le_rfl))
    (fun ω => by simp) (by positivity) hc
    (fun j _ t ht => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact (hstep j t ht).1)
    (fun j _ t ht => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact (hstep j t ht).2) x hx
  obtain ⟨Q, hQ⟩ : ∃ Q : Set Ω,
      Q = {ω | ∃ j ≤ K, x ≤ |∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)|} := ⟨_, rfl⟩
  rw [← hQ] at hF ⊢
  have h1 : μ (E ∩ Q) = ν Q * μ E := by
    rw [hν, cond_mul_eq_inter ((𝓕.le 0) _ hE)]
  rw [h1]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_measureReal (μ := ν)]
  refine ENNReal.ofReal_le_ofReal (hF.trans_eq ?_)
  congr 4
  ring

end Compensated

/-! ### Log determinants and eigenvalues of real symmetric matrices -/

section Spectral

variable {m : ℕ}

/-- A real symmetric matrix is diagonal in an orthonormal basis. -/
private theorem lastFloor_spec (D : Matrix (Fin m) (Fin m) ℝ) (hD : Dᵀ = D) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (μ : Fin m → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ D = U * diagonal μ * Uᵀ := by
  have hH : D.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hD]
  have h1 : (star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) =
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · rw [← h1]; exact Unitary.coe_star_mul_self _
  · rw [← h1]; exact Unitary.coe_mul_star_self _
  · conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← h1]
    rfl

/-- The quadratic form at a column of the diagonalizing matrix. -/
private theorem lastFloor_col {U : Matrix (Fin m) (Fin m) ℝ} {μ : Fin m → ℝ} (hU : Uᵀ * U = 1)
    (i : Fin m) : (U *ᵥ Pi.single i 1) ⬝ᵥ ((U * diagonal μ * Uᵀ) *ᵥ (U *ᵥ Pi.single i 1)) = μ i ∧
      ∑ k, (U *ᵥ Pi.single i 1) k ^ 2 = 1 := by
  have h1 : ∀ x y : Fin m → ℝ, (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
  constructor
  · rw [mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one, ← mulVec_mulVec, h1]
    simp [Pi.single_apply, dotProduct]
  · have h2 := h1 (Pi.single i 1) (Pi.single i 1)
    simp only [single_one_dotProduct, Pi.single_eq_same] at h2
    refine Eq.trans ?_ h2
    exact Finset.sum_congr rfl fun k _ => sq _

/-- `|log(1 + x) − x| ≤ x²` for `|x| ≤ 1/4`. -/
private theorem lastFloor_log {x : ℝ} (hx : |x| ≤ 1 / 4) : |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have h1 : |x| ^ 3 / (1 - |x|) ≤ x ^ 2 / 2 := by
    rw [div_le_iff₀ (by linarith), ← sq_abs x]
    have h2 : |x| ^ 3 = |x| ^ 2 * |x| := pow_succ _ _
    have h3 : 0 ≤ |x| ^ 2 := by positivity
    rw [h2]
    nlinarith
  have h2 := abs_le.1 (h.trans h1)
  have h3 := sq_nonneg x
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

/-- For a symmetric `D` with `|θᵀDθ| ≤ σ|θ|²`, `σ ≤ 1/4`: `log det(1 + D)` is within `Tr D²` of
`Tr D`, and `Tr D² ≤ mσ²`, `|Tr D| ≤ mσ`. -/
private theorem lastFloor_logdet (D : Matrix (Fin m) (Fin m) ℝ) (hD : Dᵀ = D) {σ : ℝ}
    (h2 : σ ≤ 1 / 4)
    (h : ∀ θ : Fin m → ℝ, |θ ⬝ᵥ (D *ᵥ θ)| ≤ σ * ∑ i, θ i ^ 2) :
    0 < (1 + D).det ∧ |Real.log (1 + D).det - ∑ i, D i i| ≤ ∑ i, ∑ k, D i k ^ 2 ∧
      ∑ i, ∑ k, D i k ^ 2 ≤ m * σ ^ 2 ∧ |∑ i, D i i| ≤ m * σ := by
  obtain ⟨U, μ, hU, hU', e⟩ := lastFloor_spec D hD
  have hμ : ∀ i, |μ i| ≤ σ := fun i => by
    obtain ⟨h3, h4⟩ := lastFloor_col (μ := μ) hU i
    have h5 := h (U *ᵥ Pi.single i 1)
    rwa [h4, mul_one, e, h3] at h5
  have hdet : (1 + D).det = ∏ i, (1 + μ i) := by
    have e1 : 1 + D = U * diagonal (fun i => 1 + μ i) * Uᵀ := by
      have e2 : diagonal (fun i => 1 + μ i) = 1 + diagonal μ := by
        rw [← diagonal_one, diagonal_add]
      rw [e2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU', ← e]
    rw [e1, det_mul_right_comm, hU', one_mul, det_diagonal]
  have htr : ∑ i, D i i = ∑ i, μ i := by
    change D.trace = _
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]
  have hsq : ∑ i, ∑ k, D i k ^ 2 = ∑ i, μ i ^ 2 := by
    have e1 : ∑ i, ∑ k, D i k ^ 2 = (D * Dᵀ).trace := by
      simp only [trace, diag_apply, sq]
      rfl
    have e2 : D * D = U * diagonal (fun i => μ i ^ 2) * Uᵀ := by
      conv_lhs => rw [e]
      rw [show U * diagonal μ * Uᵀ * (U * diagonal μ * Uᵀ) =
        U * diagonal μ * (Uᵀ * U) * diagonal μ * Uᵀ by simp only [Matrix.mul_assoc], hU,
        Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
      simp only [sq]
    rw [e1, hD, e2, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]
  have hpos : ∀ i, 0 < 1 + μ i := fun i => by linarith [(abs_le.1 (hμ i)).1]
  refine ⟨hdet ▸ Finset.prod_pos fun i _ => hpos i, ?_, ?_, ?_⟩
  · rw [hdet, htr, hsq, Real.log_prod fun i _ => (hpos i).ne', ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      lastFloor_log ((hμ i).trans h2))
  · rw [hsq]
    refine (Finset.sum_le_sum fun i _ => (sq_abs (μ i)).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hμ i) 2)).trans_eq ?_
    simp
  · rw [htr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hμ i).trans_eq ?_)
    simp

/-- A symmetric matrix with form at least `a > 0` has `log det ≥ m log a`. -/
private theorem lastFloor_logdet_ge (Y : Matrix (Fin m) (Fin m) ℝ) (hY : Yᵀ = Y) {a : ℝ}
    (ha : 0 < a) (h : ∀ θ : Fin m → ℝ, a * ∑ i, θ i ^ 2 ≤ θ ⬝ᵥ (Y *ᵥ θ)) :
    0 < Y.det ∧ m * Real.log a ≤ Real.log Y.det := by
  obtain ⟨U, μ, hU, hU', e⟩ := lastFloor_spec Y hY
  have hμ : ∀ i, a ≤ μ i := fun i => by
    obtain ⟨h3, h4⟩ := lastFloor_col (μ := μ) hU i
    have h5 := h (U *ᵥ Pi.single i 1)
    rwa [h4, mul_one, e, h3] at h5
  have hdet : Y.det = ∏ i, μ i := by
    rw [e, det_mul_right_comm, hU', one_mul, det_diagonal]
  have hpos : ∀ i, 0 < μ i := fun i => ha.trans_le (hμ i)
  refine ⟨hdet ▸ Finset.prod_pos fun i _ => hpos i, ?_⟩
  rw [hdet, Real.log_prod fun i _ => (hpos i).ne']
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Real.log_le_log ha (hμ i)
  simpa using h1

/-- The restriction to the large eigenvalues: a positive definite form with `Y ≤ e^u` and
`log det Y ≥ −mL` is at least `e^{−λ}` on a subspace whose codimension times `λ` is at most
`m(L + u)`. -/
private theorem lastFloor_space (Y : Matrix (Fin m) (Fin m) ℝ) (hY : Yᵀ = Y) {a L u lam : ℝ}
    (ha : 0 < a) (h : ∀ θ : Fin m → ℝ, a * ∑ i, θ i ^ 2 ≤ θ ⬝ᵥ (Y *ᵥ θ)) (hu : 0 ≤ u)
    (hup : ∀ θ : Fin m → ℝ, θ ⬝ᵥ (Y *ᵥ θ) ≤ Real.exp u * ∑ i, θ i ^ 2)
    (hL : -(m * L) ≤ Real.log Y.det) :
    ∃ W : Submodule ℝ (Fin m → ℝ), ((m : ℝ) - Module.finrank ℝ W) * lam ≤ m * (L + u) ∧
      ∀ θ ∈ W, Real.exp (-lam) * ∑ i, θ i ^ 2 ≤ θ ⬝ᵥ (Y *ᵥ θ) := by
  classical
  obtain ⟨U, μ, hU, hU', e⟩ := lastFloor_spec Y hY
  have hμ : ∀ i, a ≤ μ i ∧ μ i ≤ Real.exp u := fun i => by
    obtain ⟨h3, h4⟩ := lastFloor_col (μ := μ) hU i
    have h5 := h (U *ᵥ Pi.single i 1)
    have h6 := hup (U *ᵥ Pi.single i 1)
    rw [h4, mul_one, e, h3] at h5 h6
    exact ⟨h5, h6⟩
  have hdet : Y.det = ∏ i, μ i := by
    rw [e, det_mul_right_comm, hU', one_mul, det_diagonal]
  have hpos : ∀ i, 0 < μ i := fun i => ha.trans_le (hμ i).1
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin m), I = Finset.univ.filter fun i => Real.exp (-lam) ≤ μ i :=
    ⟨_, rfl⟩
  have hli : LinearIndependent ℝ fun i : I => U.col i := by
    have h1 : LinearIndependent ℝ U.col := linearIndependent_cols_of_isUnit
      ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse hU))
    exact h1.comp _ Subtype.val_injective
  refine ⟨Submodule.span ℝ (Set.range fun i : I => U.col i), ?_, fun θ hθ => ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_coe]
    rw [hdet, Real.log_prod fun i _ => (hpos i).ne'] at hL
    have h1 : ∑ i, Real.log (μ i) ≤ ∑ i, (u - if i ∈ I then 0 else lam) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · rw [sub_zero, Real.log_le_iff_le_exp (hpos i)]
        exact (hμ i).2
      · rw [hI, Finset.mem_filter, not_and, not_le] at hi
        have h2 := (Real.log_lt_iff_lt_exp (hpos i)).2 (hi (Finset.mem_univ i))
        linarith
    have h2 : ∑ i : Fin m, (u - if i ∈ I then 0 else lam) = m * u - ((m : ℝ) - I.card) * lam := by
      have h3 : ∀ i : Fin m, (if i ∈ I then (0 : ℝ) else lam) = lam - if i ∈ I then lam else 0 :=
        fun i => by split_ifs <;> simp
      simp only [h3, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  · obtain ⟨φ, hφ⟩ : ∃ φ, φ = Uᵀ *ᵥ θ := ⟨_, rfl⟩
    have h0 : ∀ i ∉ I, φ i = 0 := by
      intro i hi
      rw [hφ]
      refine Submodule.span_induction (p := fun θ _ => (Uᵀ *ᵥ θ) i = 0) ?_ (by simp)
        (fun x y _ _ hx hy => by rw [mulVec_add, Pi.add_apply, hx, hy, add_zero])
        (fun c x _ hx => by rw [mulVec_smul, Pi.smul_apply, hx, smul_zero]) hθ
      rintro _ ⟨k, rfl⟩
      have h1 := congrFun (congrFun hU i) k
      rw [one_apply_ne (fun h => hi (by rw [h]; exact k.property))] at h1
      exact h1
    have hθφ : θ = U *ᵥ φ := by rw [hφ, mulVec_mulVec, hU', one_mulVec]
    have h1 : ∀ x y : Fin m → ℝ, (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := fun x y => by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]
    have h2 : ∑ i, θ i ^ 2 = ∑ i, φ i ^ 2 := by
      have := h1 φ φ
      rw [← hθφ] at this
      simpa only [dotProduct, sq] using this
    have h3 : θ ⬝ᵥ (Y *ᵥ θ) = ∑ i, μ i * φ i ^ 2 := by
      rw [e, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hφ]
      conv_lhs => rw [hθφ, h1]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h3, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [hI, Finset.mem_filter] at hi
      exact mul_le_mul_of_nonneg_right hi.2 (sq_nonneg _)
    · rw [h0 i hi]; simp

end Spectral

/-! ### Measurable orthonormal families -/

section Frame

/-- Gram–Schmidt for a measurable family of semidefinite forms: the output vectors are measurable,
lie in the span of the inputs, are pairwise orthogonal and are zero or of norm one; where the form
is definite they span the inputs. -/
private theorem lastFloor_gs {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Finite ι]
    (B : Ω → LinearMap.BilinForm ℝ (ι → ℝ)) (hs : ∀ ω u w, B ω u w = B ω w u)
    (hn : ∀ ω u, 0 ≤ B ω u u)
    (hm : ∀ u w : Ω → ι → ℝ, Measurable u → Measurable w → Measurable fun ω => B ω (u ω) (w ω))
    (k : ℕ) (s : Fin k → Ω → ι → ℝ) (hsm : ∀ i, Measurable (s i)) :
    ∃ u : Fin k → Ω → ι → ℝ, (∀ i, Measurable (u i)) ∧ ∀ ω,
      (∀ i, u i ω ∈ Submodule.span ℝ (Set.range fun j => s j ω)) ∧
      (∀ i j, i ≠ j → B ω (u i ω) (u j ω) = 0) ∧
      (∀ i, u i ω = 0 ∨ B ω (u i ω) (u i ω) = 1) ∧
      ((∀ w, B ω w w = 0 → w = 0) →
        ∀ i, s i ω ∈ Submodule.span ℝ (Set.range fun j => u j ω)) := by
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun ω => ⟨fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨u, hum, hu⟩ := ih (fun i => s i.castSucc) fun i => hsm _
    obtain ⟨w, hw⟩ : ∃ w : Ω → ι → ℝ, w = fun ω => s (Fin.last k) ω -
        ∑ i, B ω (s (Fin.last k) ω) (u i ω) • u i ω := ⟨_, rfl⟩
    have hwm : Measurable w := by
      rw [hw]
      exact (hsm _).sub (Finset.measurable_sum _ fun i _ =>
        (hm _ _ (hsm _) (hum i)).smul (hum i))
    obtain ⟨z, hz⟩ : ∃ z : Ω → ι → ℝ, z = fun ω => (Real.sqrt (B ω (w ω) (w ω)))⁻¹ • w ω :=
      ⟨_, rfl⟩
    have hzm : Measurable z := by
      rw [hz]
      exact ((hm _ _ hwm hwm).sqrt.inv).smul hwm
    refine ⟨Fin.snoc u z, fun i => ?_, fun ω => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact hum i
    · obtain ⟨h1, h2, h3, h4⟩ := hu ω
      have hsub : Submodule.span ℝ (Set.range fun j : Fin k => s j.castSucc ω) ≤
          Submodule.span ℝ (Set.range fun j => s j ω) :=
        Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
      have hwu : ∀ i, B ω (w ω) (u i ω) = 0 := by
        intro i
        rw [hw]
        simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [h2 j i hj, mul_zero])
          (fun h => absurd (Finset.mem_univ i) h)]
        rcases h3 i with h | h
        · rw [h]; simp
        · rw [h]; ring
      have hzu : ∀ i, B ω (z ω) (u i ω) = 0 := fun i => by
        rw [hz]; simp [hwu i]
      refine ⟨fun i => ?_, fun i j => ?_, fun i => ?_, fun hd i => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, hz, hw]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsub (h1 i))))
        · rw [Fin.snoc_castSucc]; exact hsub (h1 i)
      · refine Fin.lastCases (fun hj => ?_) (fun i hj => ?_) i
        · revert hj
          refine Fin.lastCases (fun hj => absurd rfl hj) (fun j _ => ?_) j
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact hzu j
        · revert hj
          refine Fin.lastCases (fun _ => ?_) (fun j hj => ?_) j
          · rw [Fin.snoc_last, Fin.snoc_castSucc, hs]
            exact hzu i
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact h2 i j fun h => hj (by rw [h])
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]
          rcases (hn ω (w ω)).eq_or_lt with h | h
          · left
            rw [hz]
            simp [← h]
          · right
            rw [hz]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            have h5 := Real.sqrt_pos.2 h
            have h6 := Real.sq_sqrt h.le
            field_simp
            exact h6.symm
        · rw [Fin.snoc_castSucc]; exact h3 i
      · have hsub' : Submodule.span ℝ (Set.range fun j : Fin k => u j ω) ≤
            Submodule.span ℝ (Set.range fun j : Fin (k + 1) =>
              (Fin.snoc u z : Fin (k + 1) → Ω → ι → ℝ) j ω) :=
          Submodule.span_mono (by
            rintro _ ⟨j, rfl⟩
            exact ⟨j.castSucc, by simp only [Fin.snoc_castSucc]⟩)
        refine Fin.lastCases ?_ (fun i => ?_) i
        · have h5 : s (Fin.last k) ω = Real.sqrt (B ω (w ω) (w ω)) • z ω +
              ∑ i, B ω (s (Fin.last k) ω) (u i ω) • u i ω := by
            have h6 : Real.sqrt (B ω (w ω) (w ω)) • z ω = w ω := by
              rcases (hn ω (w ω)).eq_or_lt with h | h
              · rw [hd _ h.symm, hz]
                simp [hd _ h.symm]
              · rw [hz]
                simp only
                rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
            rw [h6, hw]
            simp
          rw [h5]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨Fin.last k, by simp only [Fin.snoc_last]⟩)) (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (hsub' (Submodule.subset_span ⟨i, rfl⟩)))
        · exact hsub' (h4 hd i)

end Frame

/-! ### Forms of a state on real inputs -/

section Forms

variable {l : ℕ} [NeZero l]

/-- The form is symmetric. -/
private theorem lastFloor_form_symm (d : RespData l) (u w : Site l → ℝ) :
    pathEst_form d u w = pathEst_form d w u := by
  have ht : (gramRe d)ᵀ = gramRe d := by
    have h : ((Rmat d * d.G)ᴴ * (Rmat d * d.G))ᴴ = (Rmat d * d.G)ᴴ * (Rmat d * d.G) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    ext a b
    rw [transpose_apply]
    simp only [gramRe, map_apply]
    conv_lhs => rw [← h]
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_re]
  unfold pathEst_form
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec, dotProduct_comm,
    ← mulVec_transpose, ht]

/-- The diagonal of the form is `R`. -/
private theorem lastFloor_form_self (d : RespData l) (u : Site l → ℝ) :
    pathEst_form d u u = Rq d (realVec u) := by
  have h1 : Rq d (realVec u) =
      (star ((Rmat d * d.G) *ᵥ realVec u) ⬝ᵥ ((Rmat d * d.G) *ᵥ realVec u)).re := by
    simp only [Rq, l2sq, dotProduct, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hs : star (realVec u) = realVec u := by
    funext a
    simp [realVec]
  unfold pathEst_form
  rw [h1, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, Matrix.toBilin'_apply', gramRe]
  simp only [dotProduct, mulVec, realVec, map_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_mul_ofReal]

/-- `R(su + tw) = s²R(u) + 2st·uᵀY₀w + t²R(w)`. -/
private theorem lastFloor_Rq_comb (d : RespData l) (s t : ℝ) (u w : Site l → ℝ) :
    Rq d (realVec (s • u + t • w)) = s ^ 2 * Rq d (realVec u) + 2 * s * t * pathEst_form d u w +
      t ^ 2 * Rq d (realVec w) := by
  rw [← lastFloor_form_self, ← lastFloor_form_self, ← lastFloor_form_self]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [lastFloor_form_symm d w u]
  ring

/-- `R(tu) = t²R(u)` and `F(tu) = t⁴F(u)`. -/
private theorem lastFloor_scale (d : RespData l) (t : ℝ) (u : Site l → ℝ) :
    Rq d (realVec (t • u)) = t ^ 2 * Rq d (realVec u) ∧
      Fq d (realVec (t • u)) = t ^ 4 * Fq d (realVec u) := by
  have e : realVec (t • u) = (t : ℂ) • realVec u := by
    funext x
    simp [realVec]
  have h : ∀ a, ‖((Rmat d * d.G) *ᵥ (realVec (t • u))) a‖ =
      |t| * ‖((Rmat d * d.G) *ᵥ realVec u) a‖ := by
    intro a
    rw [e, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
  constructor
  · unfold Rq l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [h, mul_pow, sq_abs]
  · unfold Fq fourthC
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [h, mul_pow, show |t| ^ 4 = t ^ 4 from Even.pow_abs ⟨2, rfl⟩ t, mul_div_assoc]

/-- On the root domain `R` is definite on real inputs and the masses are nonnegative. -/
private theorem lastFloor_definite {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ}
    {s : ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    (∀ u, Rq (stateData' H0 E γ (Z, s)) (realVec u) = 0 → u = 0) ∧
      ∀ a, 0 ≤ (stateData' H0 E γ (Z, s)).mass a := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨d, hd⟩ : ∃ d, d = stateData' H0 E γ (Z, s) := ⟨_, rfl⟩
  rw [← hd] at hm hβ hν hG ⊢
  refine ⟨fun u hu => ?_, fun a => mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)⟩
  have h1 : ∀ a, ((Rmat d * d.G) *ᵥ realVec u) a = 0 := fun a => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => sq_nonneg ‖((Rmat d * d.G) *ᵥ realVec u) a‖)).1 hu a (Finset.mem_univ a)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have h2 : d.G *ᵥ realVec u = 0 := by
    funext a
    have h3 := h1 a
    rw [← mulVec_mulVec, Rmat, mulVec_diagonal] at h3
    refine (mul_eq_zero.1 h3).resolve_left ?_
    rw [Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (mul_pos hβ (hν.2.2 a))).ne'
  have h3 : realVec u = 0 := by
    have h4 : fieldPencil (respHam' H0 Z) E d.β d.ν * d.G = 1 := by
      rw [hG]; exact mul_nonsing_inv _ hν.1
    have h5 := congrArg (fun v => fieldPencil (respHam' H0 Z) E d.β d.ν *ᵥ v) h2
    simpa only [mulVec_mulVec, h4, one_mulVec, mulVec_zero] using h5
  funext a
  have h4 := congrFun h3 a
  exact Complex.ofReal_eq_zero.1 h4

end Forms

/-! ### The Gram matrix of a frame -/

section Gram

variable {l : ℕ} [NeZero l] {md : ℕ}

/-- The Gram matrix `SᵀY₀S` of the columns of `S` at a state. -/
def lastFloor_gram (d : RespData l) (S : Matrix (Site l) (Fin md) ℝ) :
    Matrix (Fin md) (Fin md) ℝ :=
  Sᵀ * gramRe d * S

/-- The entries of the Gram matrix are the values of the form on the columns. -/
private theorem lastFloor_gram_apply (d : RespData l) (S : Matrix (Site l) (Fin md) ℝ)
    (i k : Fin md) :
    lastFloor_gram d S i k = pathEst_form d (fun x => S x i) (fun x => S x k) := by
  rw [pathEst_form, Matrix.toBilin'_apply', dotProduct_mulVec]
  rfl

/-- The Gram matrix is symmetric. -/
private theorem lastFloor_gram_symm (d : RespData l) (S : Matrix (Site l) (Fin md) ℝ) :
    (lastFloor_gram d S)ᵀ = lastFloor_gram d S := by
  ext i k
  rw [transpose_apply, lastFloor_gram_apply, lastFloor_gram_apply, lastFloor_form_symm]

/-- The form of the Gram matrix is `R` on the span of the columns. -/
private theorem lastFloor_gram_quad (d : RespData l) (S : Matrix (Site l) (Fin md) ℝ)
    (θ : Fin md → ℝ) : θ ⬝ᵥ (lastFloor_gram d S *ᵥ θ) = Rq d (colVec S θ) := by
  change _ = Rq d (realVec (S *ᵥ θ))
  rw [← lastFloor_form_self, pathEst_form, Matrix.toBilin'_apply', lastFloor_gram,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- For a frame `S` with `SᵀS = 1` and an orthogonal family at the first state, of vectors zero or
of norm one, that spans the columns of `S`: every member has norm one, and the determinants of the
two Gram matrices differ by the factor `det(1 + D)`, `D` the change of the form on the family. -/
private theorem lastFloor_ratio (d d' : RespData l) (S : Matrix (Site l) (Fin md) ℝ)
    (hS : Sᵀ * S = 1) (u : Fin md → Site l → ℝ)
    (hspan : ∀ i, (fun x => S x i) ∈ Submodule.span ℝ (Set.range u))
    (ho : ∀ i k, i ≠ k → pathEst_form d (u i) (u k) = 0)
    (h1 : ∀ i, u i = 0 ∨ pathEst_form d (u i) (u i) = 1) :
    (∀ i, pathEst_form d (u i) (u i) = 1) ∧ 0 < (lastFloor_gram d S).det ∧
      (lastFloor_gram d' S).det = (lastFloor_gram d S).det *
        (1 + of fun i k => pathEst_form d' (u i) (u k) - pathEst_form d (u i) (u k)).det := by
  choose T hT using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan i)
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Site l) (Fin md) ℝ, U = of fun x i => u i x := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : Matrix (Fin md) (Fin md) ℝ, T' = of fun k i => T i k := ⟨_, rfl⟩
  have hSU : S = U * T' := by
    ext x i
    have h2 := congrFun (hT i) x
    rw [← h2, hU, hT', Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have hTU : T' * (Sᵀ * U) = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, ← hSU, hS])
  have hne : ∀ i, u i ≠ 0 := by
    intro i h0
    have h2 := congrFun (congrFun hTU i) i
    rw [← Matrix.mul_assoc, Matrix.mul_apply, one_apply_eq, Finset.sum_eq_zero] at h2
    · exact zero_ne_one h2
    · intro x _
      have h3 : U x i = 0 := by rw [hU]; exact congrFun h0 x
      rw [h3, mul_zero]
  have h1' : ∀ i, pathEst_form d (u i) (u i) = 1 := fun i => (h1 i).resolve_left (hne i)
  have hdT : T'.det ≠ 0 := by
    have h2 := congrArg det hTU
    rw [det_mul, det_one] at h2
    exact left_ne_zero_of_mul_eq_one h2
  have hg : ∀ e : RespData l, lastFloor_gram e S = T'ᵀ * lastFloor_gram e U * T' := fun e => by
    conv_lhs => rw [hSU]
    simp only [lastFloor_gram, transpose_mul, Matrix.mul_assoc]
  have hUU : ∀ e : RespData l, lastFloor_gram e U = of fun i k => pathEst_form e (u i) (u k) :=
    fun e => by
      ext i k
      rw [lastFloor_gram_apply, hU]
      rfl
  have hd1 : lastFloor_gram d U = 1 := by
    rw [hUU]
    ext i k
    rw [of_apply]
    by_cases h : i = k
    · rw [h, one_apply_eq, h1']
    · rw [one_apply_ne h, ho i k h]
  have hd2 : lastFloor_gram d' U =
      1 + of fun i k => pathEst_form d' (u i) (u k) - pathEst_form d (u i) (u k) := by
    conv_rhs => rw [← hd1, hUU]
    rw [hUU]
    ext i k
    simp
  have e1 : (lastFloor_gram d S).det = T'.det ^ 2 := by
    rw [hg, hd1, Matrix.mul_one, det_mul, det_transpose, sq]
  refine ⟨h1', by rw [e1]; positivity, ?_⟩
  rw [e1, hg, hd2, det_mul, det_mul, det_transpose]
  ring

end Gram

/-! ### One step of the run -/

section Caps

/-- The mean value bound of a joint cap. -/
private theorem lastFloor_lip {l : ℕ} [NeZero l] (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ)
    (s r K : ℝ) (hF : JointCap F Z s r K) (Z' : Site l → ℝ) (s' : ℝ) (h1 : ‖Z' - Z‖ ≤ r)
    (h2 : |s' - s| ≤ r) : |F (Z', s') - F (Z, s)| ≤ K * max ‖Z' - Z‖ |s' - s| := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hmem : ∀ p ∈ Metric.closedBall (Z, s) r, ‖p.1 - Z‖ ≤ r ∧ |p.2 - s| ≤ r := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
    exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
  have hin : ∀ (Z'' : Site l → ℝ) (s'' : ℝ), ‖Z'' - Z‖ ≤ r → |s'' - s| ≤ r →
      (Z'', s'') ∈ Metric.closedBall (Z, s) r := fun Z'' s'' h1 h2 => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le h1 h2
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall (Z, s) r)
    (fun p hp => ((hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
    (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp))
    (convex_closedBall _ _) (hin Z s (by simp [hr]) (by simp [hr])) (hin Z' s' h1 h2)
  rw [Real.norm_eq_abs, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h
  exact h

/-- The node times increase. -/
private theorem lastFloor_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ hab => g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

open Classical in
/-- One step of the frozen run while alive and inside the guard moves the potential by at most
`√Δ·x`, and the clock by at most the mesh. -/
private theorem lastFloor_move {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ0 : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hx : 0 ≤ r.x) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : r.g.mesh ≤ Δ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Real.sqrt Δ * r.x ∧
      0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ Δ := by
  have hmono : 0 ≤ r.t (j + 1) - r.t j :=
    sub_nonneg.2 (lastFloor_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
  have hsx : 0 ≤ Real.sqrt Δ * r.x := mul_nonneg (Real.sqrt_nonneg _) hx
  by_cases hk : r.k₀ + j < n
  · have hst := i9_step r.g hk
    have hdt : r.t (j + 1) - r.t j ≤ Δ := hst.2.trans hΔ
    refine ⟨?_, hmono, hdt⟩
    have hv : r.g.stepVarN r.γ (r.k₀ + j) ≤ Δ := by
      have e1 : gridTime r.g (r.k₀ + j + 1) = r.g.time (⟨r.k₀ + j, hk⟩ : Fin n).succ := by
        unfold gridTime
        congr 1
        ext
        simp only [Fin.val_succ]
        omega
      have e0 : gridTime r.g (r.k₀ + j) = r.g.time (⟨r.k₀ + j, hk⟩ : Fin n).castSucc := by
        unfold gridTime
        congr 1
        ext
        simp only [Fin.val_castSucc]
        omega
      have h : r.g.stepVarN r.γ (r.k₀ + j) =
          remVar r.γ (gridTime r.g (r.k₀ + j)) - remVar r.γ (gridTime r.g (r.k₀ + j + 1)) := by
        rw [e0, e1]
        simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
      rw [h]
      obtain ⟨a, ha⟩ : ∃ a, a = gridTime r.g (r.k₀ + j) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = gridTime r.g (r.k₀ + j + 1) := ⟨_, rfl⟩
      have hab : b - a ≤ Δ := by rw [ha, hb]; exact hdt
      have hab0 : 0 ≤ b - a := by rw [ha, hb]; exact hmono
      have ha0 : 0 ≤ a := ha ▸ chain_time_nonneg _ _
      rw [← ha, ← hb]
      unfold remVar
      have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 := Real.add_one_le_exp (-(b - a))
      have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 : Real.exp (-a) - Real.exp (-b) ≤ b - a := by
        have h5 := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(b - a)) ≤ b - a by linarith)
          (Real.exp_pos (-a)).le
        have h6 := mul_le_mul_of_nonneg_right h3 hab0
        rw [h1]
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hγ0.le
      have h6 := mul_le_mul_of_nonneg_right hγ1 hab0
      linarith
    change ‖(frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 - _‖ ≤ _
    rw [frozenSeq]
    simp only
    split_ifs with hc
    · change ‖(r.st ω j).2 + _ - (r.st ω j).2‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul (Real.sqrt_le_sqrt hv) ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
        (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs]
      exact hc.2.2 y
    · change ‖(r.st ω j).2 - (r.st ω j).2‖ ≤ _
      rwa [sub_self, norm_zero]
  · have hd : drawAt ω (r.k₀ + j) = 0 := dite_eq_right hk
    have h1 : (r.st ω (j + 1)).2 = (r.st ω j).2 := by
      change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
      rw [frozenSeq]
      simp only
      rw [hd]
      split_ifs <;> simp [Run.st]
    have h2 : r.t (j + 1) = r.t j := by
      unfold Run.t gridTime
      congr 1
      ext
      simp only
      omega
    refine ⟨by rwa [h1, sub_self, norm_zero], hmono, by rwa [h2, sub_self]⟩

/-- The relative increments of `R` and `F` in one step of the run are at most `σ ≤ γ/K₀`, and the
mesh is at most `1/100`. -/
private theorem lastFloor_caps (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D K₀ : ℝ) : ∃ AF1 : ℝ, ∀ AF : ℝ, AF1 ≤ AF → ∃ N1 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (r : Run l n Ωs) (Ng : ℝ), RunHyps r gp aH Ng N1 AF D →
      ∃ σ : ℝ, 0 ≤ σ ∧ K₀ * σ ≤ r.γ ∧
        (∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 / 100) ∧
        ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ) (v : Site l → ℂ),
          (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
          |Rq (r.dat ω (j + 1)) v - Rq (r.dat ω j) v| ≤ σ * Rq (r.dat ω j) v ∧
          |Fq (r.dat ω (j + 1)) v - Fq (r.dat ω j) v| ≤ σ * Rq (r.dat ω j) v ^ 2 := by
  obtain ⟨c, hc, a₀, a, Cc, hcaps⟩ := dynamics_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  refine ⟨max a₀ 0 + max a 0, fun AF hAF => ⟨max 100 (max (1 / c) (max (max Cc 1) K₀)), ?_⟩⟩
  intro l _ n Ωs _ r Ng hRH
  obtain ⟨hgpr, hbase, -, hmat, ⟨hγ0, hγ1, hγV, hNN, hVN, hmesh, hx1, -, hxN⟩, hE, hT⟩ := hRH
  simp only [max_le_iff] at hNN
  obtain ⟨hN100, hNc, hNCc, hNK⟩ := hNN
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by
    rw [hVdef]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  rw [← hVdef] at hγV hVN
  have hN1 : 1 ≤ Ng := by linarith
  have hN0 : 0 < Ng := by linarith
  have hmono : ∀ {p q : ℝ}, p ≤ q → Ng ^ p ≤ Ng ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le hN1 h
  have hm : 0 ≤ max a₀ 0 := le_max_right _ _
  have hb : 0 ≤ max a 0 := le_max_right _ _
  have hNinv : Ng ^ (-1 : ℝ) = Ng⁻¹ := Real.rpow_neg_one Ng
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Ng ^ (-(AF + 17)) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδ ▸ Real.rpow_nonneg hN0.le _
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = Ng ^ (-(2 * AF + 36)) := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := hΔ ▸ Real.rpow_nonneg hN0.le _
  have hΔδ : Δ ≤ δ := by rw [hΔ, hδ]; exact hmono (by linarith)
  have hsx : Real.sqrt Δ * r.x ≤ δ := by
    have h1 : Real.sqrt Δ ≤ Ng ^ (-(AF + 18)) := by
      refine (Real.sqrt_le_left (Real.rpow_nonneg hN0.le _)).2 (hΔ.trans_le (le_of_eq ?_))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      push_cast
      ring
    have h2 : r.x ≤ Ng := (le_self_pow₀ hx1 two_ne_zero).trans hxN
    refine (mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hN0.le _)).trans_eq ?_
    rw [hδ, ← Real.rpow_add_one hN0.ne']
    congr 1
    ring
  have hδr : δ ≤ c * V ^ (-a₀) := by
    have h1 : Ng ^ (-1 : ℝ) ≤ c := by
      rw [hNinv]
      refine inv_le_of_inv_le₀ hc ?_
      rwa [one_div] at hNc
    have h2 : Ng ^ (-max a₀ 0) ≤ V ^ (-a₀) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
    refine le_trans ?_ (mul_le_mul h1 h2 (Real.rpow_nonneg hN0.le _) hc.le)
    rw [← Real.rpow_add hN0, hδ]
    exact hmono (by linarith)
  have hcc : 0 ≤ max Cc 1 := le_max_of_le_right zero_le_one
  have hmv := fun ω j => lastFloor_move r hγ0 hγ1 (by linarith) hΔ0 (hmesh.trans_eq hΔ.symm) ω j
  refine ⟨max Cc 1 * Ng ^ (max a 0) * δ,
    mul_nonneg (mul_nonneg hcc (Real.rpow_nonneg hN0.le _)) hδ0, ?_, fun j => ?_,
    fun ω j v hG => ?_⟩
  · have h1 : max Cc 1 * Ng ^ (max a 0) * δ ≤ Ng ^ (-2 : ℝ) := by
      have h2 : max Cc 1 * Ng ^ (max a 0) ≤ Ng ^ (max a 0 + 1) := by
        rw [Real.rpow_add_one hN0.ne', mul_comm (Ng ^ (max a 0))]
        exact mul_le_mul_of_nonneg_right (max_le hNCc.1 hNCc.2) (Real.rpow_nonneg hN0.le _)
      refine (mul_le_mul_of_nonneg_right h2 hδ0).trans ?_
      rw [hδ, ← Real.rpow_add hN0]
      exact hmono (by linarith)
    have h0 : 0 ≤ max Cc 1 * Ng ^ (max a 0) * δ :=
      mul_nonneg (mul_nonneg hcc (Real.rpow_nonneg hN0.le _)) hδ0
    refine (mul_le_mul_of_nonneg_right hNK h0).trans
      ((mul_le_mul_of_nonneg_left h1 hN0.le).trans ?_)
    have h3 : Ng * Ng ^ (-2 : ℝ) = Ng⁻¹ := by
      rw [mul_comm, ← Real.rpow_add_one hN0.ne', ← hNinv]
      norm_num
    rw [h3]
    refine inv_le_of_inv_le₀ hγ0 ?_
    rw [← one_div]
    exact hγV.trans hVN
  · have hdt : 0 ≤ r.t (j + 1) - r.t j :=
      sub_nonneg.2 (lastFloor_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
    refine ⟨hdt, ?_⟩
    have h1 : Δ ≤ 1 / 100 := by
      rw [hΔ]
      refine (hmono (show -(2 * AF + 36) ≤ -1 by linarith)).trans ?_
      rw [hNinv, one_div]
      exact inv_anti₀ (by norm_num) hN100
    by_cases hk : r.k₀ + j < n
    · exact ((i9_step r.g hk).2.trans (hmesh.trans_eq hΔ.symm)).trans h1
    · have h2 : r.t (j + 1) = r.t j := by
        unfold Run.t gridTime
        congr 1
        ext
        simp only
        omega
      rw [h2, sub_self]
      norm_num
  · have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
    have hsV : r.t j ≤ 1 + Real.log V := by
      rw [hVdef]; exact (i9_time_le_end r.g (r.k₀ + j)).trans hT
    have hpt : CappedPt (r.H0 ω) r.E r.γ gp.q V ((r.st ω j).2) (r.t j) := by
      rw [← hgpr, hVdef]
      exact ⟨hG.1, hG.2.1.1, hG.2.2⟩
    have hcp := hcaps l (r.H0 ω) r.E r.γ V (r.t j) (r.st ω j).2 v (hVdef ▸ hmat ω) hE hγ0
      hγ1 hV1 hγV hVdef.ge hs0 hsV hpt
    obtain ⟨m1, m2, m3⟩ := hmv ω j
    have m1' := m1.trans hsx
    have m2' : |r.t (j + 1) - r.t j| ≤ δ := by
      rw [abs_of_nonneg m2]; exact m3.trans hΔδ
    have hmx := max_le m1' m2'
    have hK : ∀ M : ℝ, 0 ≤ M →
        Cc * V ^ a * M * max ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ |r.t (j + 1) - r.t j| ≤
          max Cc 1 * Ng ^ (max a 0) * δ * M := by
      intro M hM
      have h3 : Cc * V ^ a ≤ max Cc 1 * Ng ^ (max a 0) :=
        mul_le_mul (le_max_left _ _) ((Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow (by linarith) hVN hb)) (Real.rpow_nonneg (by linarith) _) hcc
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_right h3 hM) hmx
        (le_max_of_le_left (norm_nonneg _))
        (mul_nonneg (mul_nonneg hcc (Real.rpow_nonneg hN0.le _)) hM)
      refine h4.trans_eq ?_
      ring
    have hR0 : 0 ≤ Rq (r.dat ω j) v := dynGenR_Rq_nonneg _ _
    exact ⟨(lastFloor_lip _ _ _ _ _ hcp.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans (hK _ hR0),
      (lastFloor_lip _ _ _ _ _ hcp.2.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans
        (hK _ (sq_nonneg _))⟩

end Caps

/-! ### Conditional moments of one step -/

section Step

/-- A bounded factor of the past leaves the conditional expectation of a restricted variable. -/
private theorem lastFloor_pull {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {f a Y : Ω → ℝ} (ha : Measurable[m] a) {C D : ℝ}
    (haC : ∀ ω, |a ω| ≤ C) (hY : AEStronglyMeasurable Y μ) (hYD : ∀ ω, |Y ω| ≤ D)
    (hf : ∀ ω, f ω = a ω * Y ω) : μ[f | m] =ᵐ[μ] fun ω => a ω * μ[Y | m] ω := by
  have hYi : Integrable Y μ :=
    Integrable.of_bound hY D (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hYD ω)
  have hai : Integrable (a * Y) μ :=
    hYi.bdd_mul (c := C) (ha.stronglyMeasurable.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact haC ω)
  have e : f = a * Y := funext hf
  rw [e]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable hai hYi]
    with ω h
  rw [h, Pi.mul_apply]

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- `R` and `F` of a real input of the past at a later node are measurable for the past there. -/
private theorem lastFloor_meas (gp : GuardPar) (aH D : ℝ) (r : Run l n Ωs) {Ng N0 AF : ℝ}
    (hRH : RunHyps r gp aH Ng N0 AF D) {j₀ j : ℕ} (hj : j₀ ≤ j)
    {v : GridSpace (Site l) n Ωs → Site l → ℝ} (hv : Measurable[gridPast (r.k₀ + j₀)] v) :
    Measurable[gridPast (r.k₀ + j)] (fun ω => Rq (r.dat ω j) (realVec (v ω))) ∧
      Measurable[gridPast (r.k₀ + j)] fun ω => Fq (r.dat ω j) (realVec (v ω)) := by
  obtain ⟨hzj, -, -, -⟩ :=
    run_adapted gp aH D l n Ωs r Ng _ AF (fun _ _ => 1) j hRH measurable_const
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hRH
  let r' : Run l n Ωs := { r with k₀ := r.k₀ + j, z₀ := fun ω => (r.st ω j).2 }
  have hRH' : RunHyps r' gp aH Ng N0 AF D :=
    ⟨h1, ⟨h2.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl, h2.2⟩, hzj, h4, h5, h6, h7⟩
  have hvc : Measurable[gridPast (r.k₀ + j)] fun ω => realVec (v ω) := by
    have hvm : Measurable[gridPast (r.k₀ + j)] v :=
      hv.mono (gridPast_mono (Nat.add_le_add_left hj _)) le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact Measurable.of_eval fun x =>
      Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp hvm)
  obtain ⟨-, -, h8, h9⟩ := run_adapted gp aH D l n Ωs r' Ng _ AF _ 0 hRH' hvc
  exact ⟨h8, h9⟩

/-- Restriction to a smaller event of the past keeps a one-sided bound of a conditional
expectation. -/
private theorem lastFloor_ind {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {A G : Set Ω} (hG : MeasurableSet[m] G) (hGA : G ⊆ A)
    {X : Ω → ℝ} (hX : AEStronglyMeasurable (A.indicator X) μ) {B K : ℝ}
    (hB : ∀ ω, |A.indicator X ω| ≤ B) (hK : 0 ≤ K)
    (h : ∀ᵐ ω ∂μ, ω ∈ A → μ[A.indicator X | m] ω ≤ K) :
    μ[G.indicator X | m] ≤ᵐ[μ] fun _ => K := by
  have h1 := lastFloor_pull hm (f := G.indicator X) (a := G.indicator fun _ => 1)
    (measurable_const.indicator hG) (C := 1) (fun ω => by
      by_cases hω : ω ∈ G
      · simp [hω]
      · simp [hω]) hX hB fun ω => by
      by_cases hω : ω ∈ G
      · simp [hω, hGA hω]
      · simp [hω]
  filter_upwards [h1, h] with ω h2 h3
  rw [h2]
  by_cases hω : ω ∈ G
  · simpa [hω] using h3 (hGA hω)
  · simpa [hω] using hK

/-- A variable below a nonnegative combination of variables with bounded conditional
expectations. -/
private theorem lastFloor_comb {Ω ι : Type*} [Fintype ι] {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (g : ι → Ω → ℝ)
    (hg : ∀ i, Integrable (g i) μ) (c K : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, μ[g i | m] ≤ᵐ[μ] fun _ => K i) (hfg : ∀ ω, f ω ≤ ∑ i, c i * g i ω) :
    μ[f | m] ≤ᵐ[μ] fun _ => ∑ i, c i * K i := by
  have h1 : Integrable (∑ i, c i • g i) μ := integrable_finsetSum' _ fun i _ => (hg i).smul (c i)
  have h2 := condExp_mono (m := m) hf h1 (ae_of_all _ fun ω => (hfg ω).trans (by simp))
  have h3 := condExp_finsetSum (s := Finset.univ) (f := fun i => c i • g i)
    (fun i _ => (hg i).smul (c i)) m (μ := μ)
  have h4 := ae_all_iff.2 fun i => condExp_smul (μ := μ) (c i) (g i) m
  filter_upwards [h2, h3, h4, ae_all_iff.2 h] with ω k1 k2 k3 k4
  refine k1.trans ?_
  rw [k2, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [k3 i, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (k4 i) (hc i)

/-- The event at relative node `j` on which the one-step bounds hold for the input `v`: alive,
inside the guard, `R > 0` and `F ≤ HR²`. -/
def lastFloor_ok (r : Run l n Ωs) (H : ℝ) (j : ℕ) (v : GridSpace (Site l) n Ωs → Site l → ℝ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
    0 < Rq (r.dat ω j) (realVec (v ω)) ∧
    Fq (r.dat ω j) (realVec (v ω)) / Rq (r.dat ω j) (realVec (v ω)) ^ 2 ≤ H}

/-- The relative change of `R` at the input `v` in the step from relative node `j`. -/
def lastFloor_rel (r : Run l n Ωs) (j : ℕ) (v : GridSpace (Site l) n Ωs → Site l → ℝ) :
    GridSpace (Site l) n Ωs → ℝ :=
  fun ω => Rq (r.dat ω (j + 1)) (realVec (v ω)) / Rq (r.dat ω j) (realVec (v ω)) - 1

/-- The event of the one-step bounds is in the past of the node, and the relative change is
measurable for the past of the next node. -/
private theorem lastFloor_ok_meas (gp : GuardPar) (aH D : ℝ) (r : Run l n Ωs) {Ng N0 AF : ℝ}
    (hRH : RunHyps r gp aH Ng N0 AF D) (H : ℝ) (j : ℕ)
    {v : GridSpace (Site l) n Ωs → Site l → ℝ} (hv : Measurable[gridPast (r.k₀ + j)] v) :
    MeasurableSet[gridPast (r.k₀ + j)] (lastFloor_ok r H j v) ∧
      Measurable[gridPast (r.k₀ + (j + 1))] (lastFloor_rel r j v) := by
  obtain ⟨h1, h2⟩ := lastFloor_meas gp aH D r hRH (le_refl j) hv
  obtain ⟨h3, -⟩ := lastFloor_meas gp aH D r hRH (Nat.le_succ j) hv
  obtain ⟨-, h4, -, -⟩ :=
    run_adapted gp aH D l n Ωs r Ng _ AF (fun _ _ => 1) j hRH measurable_const
  constructor
  · have h5 : MeasurableSet[gridPast (r.k₀ + j)]
        {ω | 0 < Rq (r.dat ω j) (realVec (v ω))} := h1 measurableSet_Ioi
    have h6 : MeasurableSet[gridPast (r.k₀ + j)] {ω | Fq (r.dat ω j) (realVec (v ω)) /
        Rq (r.dat ω j) (realVec (v ω)) ^ 2 ≤ H} := (h2.div (h1.pow_const 2)) measurableSet_Iic
    have e : lastFloor_ok r H j v = {ω | (r.st ω j).1 = true ∧
        (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩ ({ω | 0 < Rq (r.dat ω j) (realVec (v ω))} ∩
          {ω | Fq (r.dat ω j) (realVec (v ω)) / Rq (r.dat ω j) (realVec (v ω)) ^ 2 ≤ H}) := by
      ext ω
      simp only [lastFloor_ok, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
    rw [e]
    exact MeasurableSet.inter h4 (MeasurableSet.inter h5 h6)
  · exact (h3.div (h1.mono (gridPast_mono (Nat.le_succ (r.k₀ + j))) le_rfl)).sub_const 1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The relative change is at most `σ` on the event of the one-step bounds. -/
private theorem lastFloor_rel_le (r : Run l n Ωs) {j : ℕ} {H σ : ℝ}
    {v : GridSpace (Site l) n Ωs → Site l → ℝ}
    (hinc : ∀ (ω : GridSpace (Site l) n Ωs) (v : Site l → ℂ),
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      |Rq (r.dat ω (j + 1)) v - Rq (r.dat ω j) v| ≤ σ * Rq (r.dat ω j) v)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ lastFloor_ok r H j v) :
    |lastFloor_rel r j v ω| ≤ σ := by
  have h1 := hinc ω (realVec (v ω)) hω.2.1
  have h2 := hω.2.2.1
  have e : lastFloor_rel r j v ω = (Rq (r.dat ω (j + 1)) (realVec (v ω)) -
      Rq (r.dat ω j) (realVec (v ω))) / Rq (r.dat ω j) (realVec (v ω)) := by
    rw [lastFloor_rel]; field_simp
  rwa [e, abs_div, abs_of_pos h2, div_le_iff₀ h2]

/-- The one-step bounds for an input of the past of any size, on a smaller event of the past. -/
private theorem lastFloor_dir (gp : GuardPar) (aH D : ℝ) (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) {Ng N0 AF : ℝ}
    (hRH : RunHyps r gp aH Ng N0 AF D) (j : ℕ) {H σ K₁ K₂ : ℝ} (hσ : 0 ≤ σ) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂)
    (hinc : ∀ (ω : GridSpace (Site l) n Ωs) (v : Site l → ℂ),
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      |Rq (r.dat ω (j + 1)) v - Rq (r.dat ω j) v| ≤ σ * Rq (r.dat ω j) v)
    (hrel : ∀ v : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast (r.k₀ + j)] v →
      (∀ ω, ∑ x, v ω x ^ 2 ≤ 1) → ∀ᵐ ω ∂gridMeasure P, ω ∈ lastFloor_ok r H j v →
        |(gridMeasure P)[(lastFloor_ok r H j v).indicator (lastFloor_rel r j v) |
          gridPast (r.k₀ + j)] ω| ≤ K₁ ∧
        (gridMeasure P)[(lastFloor_ok r H j v).indicator (fun ω => lastFloor_rel r j v ω ^ 2) |
          gridPast (r.k₀ + j)] ω ≤ K₂)
    {v : GridSpace (Site l) n Ωs → Site l → ℝ} (hv : Measurable[gridPast (r.k₀ + j)] v)
    {G : Set (GridSpace (Site l) n Ωs)} (hG : MeasurableSet[gridPast (r.k₀ + j)] G)
    (hGA : G ⊆ lastFloor_ok r H j v) :
    (gridMeasure P)[G.indicator (fun ω => -lastFloor_rel r j v ω) | gridPast (r.k₀ + j)]
        ≤ᵐ[gridMeasure P] (fun _ => K₁) ∧
      (gridMeasure P)[G.indicator (fun ω => lastFloor_rel r j v ω ^ 2) | gridPast (r.k₀ + j)]
        ≤ᵐ[gridMeasure P] (fun _ => K₂) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  -- the normalized input
  obtain ⟨q, hq⟩ : ∃ q : GridSpace (Site l) n Ωs → ℝ, q = fun ω => (1 + ∑ x, v ω x ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  have hsum0 : ∀ ω, 0 ≤ ∑ x, v ω x ^ 2 := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : ∀ ω, 0 < q ω := fun ω => by
    rw [hq]; exact inv_pos.2 (by linarith [hsum0 ω])
  have hqm : Measurable[gridPast (r.k₀ + j)] fun ω => q ω • v ω := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    rw [hq]
    refine Measurable.of_eval fun x => Measurable.mul ?_ ((measurable_pi_apply x).comp hv)
    exact (measurable_const.add (Finset.measurable_sum _ fun x _ =>
      ((measurable_pi_apply x).comp hv).pow_const 2)).inv
  have hq1 : ∀ ω, ∑ x, (q ω • v ω) x ^ 2 ≤ 1 := fun ω => by
    have e1 : ∑ x, (q ω • v ω) x ^ 2 = q ω ^ 2 * ∑ x, v ω x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    have h1 := hsum0 ω
    rw [e1, hq]
    simp only
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have eok : lastFloor_ok r H j (fun ω => q ω • v ω) = lastFloor_ok r H j v := by
    ext ω
    have h1 : 0 < q ω ^ 2 := pow_pos (hq0 ω) 2
    simp only [lastFloor_ok, Set.mem_ofPred_eq, (lastFloor_scale _ _ _).1,
      (lastFloor_scale _ _ _).2, mul_pow, ← pow_mul]
    rw [mul_div_mul_left _ _ (pow_pos (hq0 ω) _).ne', mul_pos_iff_of_pos_left h1]
  have erel : lastFloor_rel r j (fun ω => q ω • v ω) = lastFloor_rel r j v := by
    funext ω
    simp only [lastFloor_rel, (lastFloor_scale _ _ _).1]
    rw [mul_div_mul_left _ _ (pow_pos (hq0 ω) 2).ne']
  have h := hrel _ hqm hq1
  rw [eok, erel] at h
  obtain ⟨hAm, hXm⟩ := lastFloor_ok_meas gp aH D r hRH H j hv
  have hXm' : Measurable (lastFloor_rel r j v) := hXm.mono (gridPast_le _) le_rfl
  have hAm' := gridPast_le _ _ hAm
  have hb := fun ω hω => lastFloor_rel_le r (H := H) (v := v) hinc (ω := ω) hω
  have hind : ∀ (f : GridSpace (Site l) n Ωs → ℝ) (b : ℝ), 0 ≤ b →
      (∀ ω ∈ lastFloor_ok r H j v, |f ω| ≤ b) →
        ∀ ω, |(lastFloor_ok r H j v).indicator f ω| ≤ b := by
    intro f b hb0 hf ω
    by_cases h : ω ∈ lastFloor_ok r H j v
    · rw [Set.indicator_of_mem h]; exact hf ω h
    · rwa [Set.indicator_of_notMem h, abs_zero]
  constructor
  · refine lastFloor_ind (X := fun ω => -lastFloor_rel r j v ω) (gridPast_le _) hG hGA
      ((hXm'.neg).indicator hAm').aestronglyMeasurable
      (hind _ σ hσ fun ω hω => by rw [abs_neg]; exact hb ω hω) hK₁ ?_
    have e : (lastFloor_ok r H j v).indicator (fun ω => -lastFloor_rel r j v ω) =
        -(lastFloor_ok r H j v).indicator (lastFloor_rel r j v) := by
      funext ω
      by_cases h : ω ∈ lastFloor_ok r H j v <;> simp [h]
    rw [e]
    filter_upwards [h, condExp_neg (μ := gridMeasure P)
      ((lastFloor_ok r H j v).indicator (lastFloor_rel r j v)) (gridPast (r.k₀ + j))]
      with ω h1 h2 h3
    rw [h2, Pi.neg_apply]
    linarith [(abs_le.1 (h1 h3).1).1]
  · refine lastFloor_ind (gridPast_le _) hG hGA
      ((hXm'.pow_const 2).indicator hAm').aestronglyMeasurable
      (hind _ (σ ^ 2) (sq_nonneg _) fun ω hω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω hω) 2) hK₂ ?_
    filter_upwards [h] with ω h1 h3
    exact (h1 h3).2

/-- One step of the log determinant: a variable of the past of the next node that is small, has the
drift and the second moment of the log determinant given the past, and equals its increment at the
histories that are alive, inside the guard and keep the fourth moment bound on the frame. -/
private theorem lastFloor_step (gp : GuardPar) (aH D : ℝ) (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) {Ng N0 AF : ℝ}
    (hRH : RunHyps r gp aH Ng N0 AF D) (j : ℕ) {H σ K₁ K₂ : ℝ} (hσ : 0 ≤ σ) (hσ4 : σ ≤ 1 / 4)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hinc : ∀ (ω : GridSpace (Site l) n Ωs) (v : Site l → ℂ),
      (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) →
      |Rq (r.dat ω (j + 1)) v - Rq (r.dat ω j) v| ≤ σ * Rq (r.dat ω j) v)
    (hrel : ∀ v : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast (r.k₀ + j)] v →
      (∀ ω, ∑ x, v ω x ^ 2 ≤ 1) → ∀ᵐ ω ∂gridMeasure P, ω ∈ lastFloor_ok r H j v →
        |(gridMeasure P)[(lastFloor_ok r H j v).indicator (lastFloor_rel r j v) |
          gridPast (r.k₀ + j)] ω| ≤ K₁ ∧
        (gridMeasure P)[(lastFloor_ok r H j v).indicator (fun ω => lastFloor_rel r j v ω ^ 2) |
          gridPast (r.k₀ + j)] ω ≤ K₂)
    {md : ℕ} (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ)
    (hS : Measurable[gridPast (r.k₀ + j)] S) (hmσ : md * σ ≤ 1) :
    ∃ ξ : GridSpace (Site l) n Ωs → ℝ, Measurable[gridPast (r.k₀ + (j + 1))] ξ ∧
      (∀ ω, |ξ ω| ≤ 2 * md * σ) ∧
      (gridMeasure P)[fun ω => -ξ ω | gridPast (r.k₀ + j)] ≤ᵐ[gridMeasure P]
        (fun _ => md * K₁ + md ^ 2 * K₂) ∧
      (gridMeasure P)[fun ω => ξ ω ^ 2 | gridPast (r.k₀ + j)] ≤ᵐ[gridMeasure P]
        (fun _ => 4 * md ^ 2 * K₂) ∧
      ∀ ω, (r.st ω j).1 = true → (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) → (S ω)ᵀ * S ω = 1 →
        (∃ b, KeptBound (r.dat ω j) (S ω) b H) →
        0 < (lastFloor_gram (r.dat ω (j + 1)) (S ω)).det ∧
        ξ ω = Real.log (lastFloor_gram (r.dat ω (j + 1)) (S ω)).det -
          Real.log (lastFloor_gram (r.dat ω j) (S ω)).det := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hle : gridPast (r.k₀ + j) ≤ gridPast (ι := Site l) (Ωs := Ωs) (r.k₀ + (j + 1)) :=
    gridPast_mono (Nat.le_succ (r.k₀ + j))
  have hmσ2 : md * σ ^ 2 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hmσ hσ
    have h2 : md * σ ^ 2 = md * σ * σ := by ring
    linarith
  -- the orthonormal family of the node
  have hSm : ∀ i : Fin md, Measurable[gridPast (r.k₀ + j)] fun ω x => S ω x i := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact Measurable.of_eval fun x => hS.eval_matrix
  have hadd : ∀ u w : GridSpace (Site l) n Ωs → Site l → ℝ,
      Measurable[gridPast (r.k₀ + j)] u → Measurable[gridPast (r.k₀ + j)] w →
      Measurable[gridPast (r.k₀ + j)] (fun ω => u ω + w ω) ∧
        Measurable[gridPast (r.k₀ + j)] fun ω => u ω - w ω := by
    intro u w hu hw
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact ⟨hu.add hw, hu.sub hw⟩
  have hform : ∀ j', j ≤ j' → ∀ u w : GridSpace (Site l) n Ωs → Site l → ℝ,
      Measurable[gridPast (r.k₀ + j)] u → Measurable[gridPast (r.k₀ + j)] w →
      Measurable[gridPast (r.k₀ + j')] fun ω => pathEst_form (r.dat ω j') (u ω) (w ω) := by
    intro j' hj' u w hu hw
    have e : (fun ω => pathEst_form (r.dat ω j') (u ω) (w ω)) = fun ω =>
        (Rq (r.dat ω j') (realVec (u ω + w ω)) - Rq (r.dat ω j') (realVec (u ω - w ω))) / 4 := by
      funext ω
      have h1 := lastFloor_Rq_comb (r.dat ω j') 1 1 (u ω) (w ω)
      have h2 := lastFloor_Rq_comb (r.dat ω j') 1 (-1) (u ω) (w ω)
      simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2
      rw [h1, h2]
      ring
    rw [e]
    have h1 := (lastFloor_meas gp aH D r hRH hj' (hadd u w hu hw).1).1
    have h2 := (lastFloor_meas gp aH D r hRH hj' (hadd u w hu hw).2).1
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j')
    exact (h1.sub h2).div_const 4
  obtain ⟨u, hum, hu⟩ := @lastFloor_gs _ (gridPast (r.k₀ + j)) (Site l) _
    (fun ω => pathEst_form (r.dat ω j)) (fun ω => lastFloor_form_symm _)
    (fun ω v => by rw [lastFloor_form_self]; exact dynGenR_Rq_nonneg _ _) (hform j le_rfl) md
    (fun i ω x => S ω x i) hSm
  -- the event of the one-step bounds in all directions
  obtain ⟨G, hG⟩ : ∃ G : Set (GridSpace (Site l) n Ωs), G =
      {ω | (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)} ∩
        ((⋂ i, lastFloor_ok r H j (u i)) ∩ ⋂ i, ⋂ k, ⋂ (_ : i ≠ k),
          (lastFloor_ok r H j (fun ω => u i ω + u k ω) ∩
            lastFloor_ok r H j (fun ω => u i ω - u k ω))) := ⟨_, rfl⟩
  have hGm : MeasurableSet[gridPast (r.k₀ + j)] G := by
    obtain ⟨-, h4, -, -⟩ :=
      run_adapted gp aH D l n Ωs r Ng _ AF (fun _ _ => 1) j hRH measurable_const
    have h5 := fun {v} hv => (lastFloor_ok_meas gp aH D r hRH H j (v := v) hv).1
    have h6 := fun i => h5 (hum i)
    have h7 := fun i k => h5 (hadd _ _ (hum i) (hum k)).1
    have h8 := fun i k => h5 (hadd _ _ (hum i) (hum k)).2
    rw [hG]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact h4.inter ((MeasurableSet.iInter h6).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (h7 i k).inter (h8 i k)))
  have hGA : ∀ ω ∈ G, (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := fun ω h => by
    rw [hG] at h; exact h.1.2
  have hG1 : ∀ i, G ⊆ lastFloor_ok r H j (u i) := fun i ω h => by
    rw [hG] at h; exact Set.mem_iInter.1 h.2.1 i
  have hG2 : ∀ i k, i ≠ k → G ⊆ lastFloor_ok r H j (fun ω => u i ω + u k ω) ∧
      G ⊆ lastFloor_ok r H j (fun ω => u i ω - u k ω) := fun i k hik => by
    have h1 : ∀ ω ∈ G, ω ∈ lastFloor_ok r H j (fun ω => u i ω + u k ω) ∩
        lastFloor_ok r H j (fun ω => u i ω - u k ω) := fun ω h => by
      rw [hG] at h
      exact Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 h.2.2 i) k) hik
    exact ⟨fun ω h => (h1 ω h).1, fun ω h => (h1 ω h).2⟩
  have hGn : ∀ ω ∈ G, ∀ i, pathEst_form (r.dat ω j) (u i ω) (u i ω) = 1 := fun ω h i => by
    refine ((hu ω).2.2.1 i).resolve_left fun h0 => ?_
    have h1 := (hG1 i h).2.2.1
    rw [h0, ← lastFloor_form_self] at h1
    simp at h1
  -- the change of the form on the family
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : GridSpace (Site l) n Ωs → Matrix (Fin md) (Fin md) ℝ, Δ = fun ω =>
      of fun i k => pathEst_form (r.dat ω (j + 1)) (u i ω) (u k ω) -
        pathEst_form (r.dat ω j) (u i ω) (u k ω) := ⟨_, rfl⟩
  have hΔe : ∀ ω i k, Δ ω i k = pathEst_form (r.dat ω (j + 1)) (u i ω) (u k ω) -
      pathEst_form (r.dat ω j) (u i ω) (u k ω) := fun ω i k => by rw [hΔ]; rfl
  have hΔm : ∀ i k, Measurable[gridPast (r.k₀ + (j + 1))] fun ω => Δ ω i k := fun i k => by
    have h1 := hform (j + 1) (Nat.le_succ j) _ _ (hum i) (hum k)
    have h2 := (hform j le_rfl _ _ (hum i) (hum k)).mono hle le_rfl
    simp only [hΔe]
    exact h1.sub h2
  have hlog : ∀ ω ∈ G, 0 < (1 + Δ ω).det ∧
      |Real.log (1 + Δ ω).det - ∑ i, Δ ω i i| ≤ ∑ i, ∑ k, Δ ω i k ^ 2 ∧
      ∑ i, ∑ k, Δ ω i k ^ 2 ≤ md * σ ^ 2 ∧ |∑ i, Δ ω i i| ≤ md * σ := by
    intro ω hω
    refine lastFloor_logdet (Δ ω) ?_ hσ4 fun θ => ?_
    · ext i k
      rw [transpose_apply, hΔe, hΔe, lastFloor_form_symm _ (u k ω), lastFloor_form_symm _ (u k ω)]
    · obtain ⟨U, hU⟩ : ∃ U : Matrix (Site l) (Fin md) ℝ, U = of fun x i => u i ω x := ⟨_, rfl⟩
      have hUU : ∀ e : RespData l, lastFloor_gram e U =
          of fun i k => pathEst_form e (u i ω) (u k ω) := fun e => by
        ext i k
        rw [lastFloor_gram_apply, hU]
        rfl
      have h1 : Δ ω = lastFloor_gram (r.dat ω (j + 1)) U - lastFloor_gram (r.dat ω j) U := by
        rw [hUU, hUU, hΔ]
        ext i k
        rfl
      have h2 : lastFloor_gram (r.dat ω j) U = 1 := by
        rw [hUU]
        ext i k
        rw [of_apply]
        by_cases h : i = k
        · rw [h, one_apply_eq, hGn ω hω]
        · rw [one_apply_ne h, (hu ω).2.1 i k h]
      have h3 := hinc ω (colVec U θ) (hGA ω hω)
      have h4 : Rq (r.dat ω j) (colVec U θ) = ∑ i, θ i ^ 2 := by
        rw [← lastFloor_gram_quad, h2, one_mulVec, dotProduct]
        exact Finset.sum_congr rfl fun i _ => (sq _).symm
      rw [h1, sub_mulVec, dotProduct_sub, lastFloor_gram_quad, lastFloor_gram_quad]
      rw [h4] at h3
      rw [h4]
      exact h3
  -- the entries against the relative changes
  have hdiag : ∀ ω ∈ G, ∀ i, Δ ω i i = lastFloor_rel r j (u i) ω := by
    intro ω hω i
    have h1 := hGn ω hω i
    rw [hΔe, lastFloor_rel, ← lastFloor_form_self, ← lastFloor_form_self, h1, div_one]
  have hoff : ∀ ω ∈ G, ∀ i k, i ≠ k → Δ ω i k ^ 2 ≤
      1 / 2 * lastFloor_rel r j (fun ω => u i ω + u k ω) ω ^ 2 +
        1 / 2 * lastFloor_rel r j (fun ω => u i ω - u k ω) ω ^ 2 := by
    intro ω hω i k hik
    have h1 := hGn ω hω i
    have h2 := hGn ω hω k
    have h3 := (hu ω).2.1 i k hik
    have h4 := fun d : RespData l => lastFloor_Rq_comb d 1 1 (u i ω) (u k ω)
    have h5 := fun d : RespData l => lastFloor_Rq_comb d 1 (-1) (u i ω) (u k ω)
    simp only [one_smul, neg_smul, ← sub_eq_add_neg, ← lastFloor_form_self] at h4 h5
    simp only [lastFloor_rel, ← lastFloor_form_self]
    rw [hΔe, h4, h4, h5, h5, h1, h2, h3]
    obtain ⟨p, hp⟩ : ∃ p, p = pathEst_form (r.dat ω (j + 1)) (u i ω) (u i ω) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = pathEst_form (r.dat ω (j + 1)) (u k ω) (u k ω) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = pathEst_form (r.dat ω (j + 1)) (u i ω) (u k ω) := ⟨_, rfl⟩
    rw [← hp, ← hq, ← hs]
    nlinarith [sq_nonneg (p + q - 2)]
  -- measurability and integrability
  have hrm : ∀ {v}, Measurable[gridPast (r.k₀ + j)] v → Measurable (lastFloor_rel r j v) :=
    fun hv => (lastFloor_ok_meas gp aH D r hRH H j hv).2.mono (gridPast_le _) le_rfl
  have hint : ∀ f : GridSpace (Site l) n Ωs → ℝ, Measurable f → (∀ ω ∈ G, |f ω| ≤ 1) →
      Integrable (G.indicator f) (gridMeasure P) := by
    intro f hf hb
    refine Integrable.of_bound (hf.indicator (gridPast_le _ _ hGm)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases h : ω ∈ G
    · rw [Set.indicator_of_mem h]; exact hb ω h
    · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one
  have hrel1 : ∀ v, G ⊆ lastFloor_ok r H j v → ∀ ω ∈ G, |lastFloor_rel r j v ω| ≤ 1 :=
    fun v hv ω hω => (lastFloor_rel_le r hinc (hv hω)).trans (by linarith)
  have hrel2 : ∀ v, G ⊆ lastFloor_ok r H j v → ∀ ω ∈ G, |lastFloor_rel r j v ω ^ 2| ≤ 1 :=
    fun v hv ω hω => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hrel1 v hv ω hω)
  have hΔm' : ∀ i k, Measurable fun ω => Δ ω i k := fun i k =>
    (hΔm i k).mono (gridPast_le _) le_rfl
  have hent : ∀ ω ∈ G, ∀ i k, |Δ ω i k ^ 2| ≤ 1 := by
    intro ω hω i k
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : Δ ω i k ^ 2 ≤ ∑ k, Δ ω i k ^ 2 :=
      Finset.single_le_sum (f := fun k => Δ ω i k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ k)
    have h2 : ∑ k, Δ ω i k ^ 2 ≤ ∑ i, ∑ k, Δ ω i k ^ 2 :=
      Finset.single_le_sum (f := fun i => ∑ k, Δ ω i k ^ 2)
        (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans ((hlog ω hω).2.2.1.trans hmσ2))
  -- the conditional moments of the entries
  have hdir := fun {v} hv => lastFloor_dir gp aH D P r hRH j hσ hK₁ hK₂ hinc hrel (v := v) hv hGm
  have hE1 : ∀ i, (gridMeasure P)[G.indicator (fun ω => -lastFloor_rel r j (u i) ω) |
      gridPast (r.k₀ + j)] ≤ᵐ[gridMeasure P] fun _ => K₁ := fun i => (hdir (hum i) (hG1 i)).1
  have hE2 : ∀ i k, (gridMeasure P)[G.indicator (fun ω => Δ ω i k ^ 2) |
      gridPast (r.k₀ + j)] ≤ᵐ[gridMeasure P] fun _ => K₂ := by
    intro i k
    by_cases hik : i = k
    · subst hik
      have e : G.indicator (fun ω => Δ ω i i ^ 2) =
          G.indicator fun ω => lastFloor_rel r j (u i) ω ^ 2 :=
        Set.indicator_congr fun ω hω => by rw [hdiag ω hω]
      rw [e]
      exact (hdir (hum i) (hG1 i)).2
    · obtain ⟨a1, a2⟩ := hadd _ _ (hum i) (hum k)
      obtain ⟨g1, g2⟩ := hG2 i k hik
      have h1 := lastFloor_comb (m := gridPast (r.k₀ + j))
        (hint _ ((hΔm' i k).pow_const 2) fun ω hω => hent ω hω i k)
        (fun b : Bool => G.indicator fun ω => lastFloor_rel r j
          (bif b then (fun ω => u i ω + u k ω) else fun ω => u i ω - u k ω) ω ^ 2)
        (by
          rintro (_ | _)
          · exact hint _ ((hrm a2).pow_const 2) (hrel2 _ g2)
          · exact hint _ ((hrm a1).pow_const 2) (hrel2 _ g1))
        (fun _ => 1 / 2) (fun _ => K₂) (fun _ => by norm_num)
        (by
          rintro (_ | _)
          · exact (hdir a2 g2).2
          · exact (hdir a1 g1).2)
        (fun ω => by
          rw [Fintype.sum_bool]
          by_cases hω : ω ∈ G
          · simp only [Set.indicator_of_mem hω, Bool.cond_true, Bool.cond_false]
            exact hoff ω hω i k hik
          · simp [Set.indicator_of_notMem hω])
      refine h1.trans (ae_of_all _ fun ω => ?_)
      rw [Fintype.sum_bool]
      linarith
  -- the variable
  have hdetm : Measurable[gridPast (r.k₀ + (j + 1))] fun ω => Real.log (1 + Δ ω).det := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (j + 1))
    refine Real.measurable_log.comp ?_
    have h1 : Measurable fun ω => 1 + Δ ω := Measurable.of_eval_matrix _ fun i k => by
      simp only [Matrix.add_apply]
      exact (hΔm i k).const_add _
    simp only [det_apply]
    exact Finset.measurable_sum _ fun p _ => (Finset.measurable_prod _ fun i _ =>
      h1.eval_matrix).const_smul _
  have hb : ∀ ω ∈ G, |Real.log (1 + Δ ω).det| ≤ 2 * md * σ := by
    intro ω hω
    obtain ⟨-, h1, h2, h3⟩ := hlog ω hω
    have h4 := (abs_sub_abs_le_abs_sub _ _).trans (h1.trans h2)
    have h5 : md * σ ^ 2 ≤ md * σ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hσ (by linarith)) (Nat.cast_nonneg _)
    linarith
  have hm0 : (0 : ℝ) ≤ md := Nat.cast_nonneg _
  have hcs : ∀ ω, (∑ i, Δ ω i i) ^ 2 ≤ md * ∑ i, Δ ω i i ^ 2 := fun ω => by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Δ ω i i)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hξb : ∀ ω, |G.indicator (fun ω => Real.log (1 + Δ ω).det) ω| ≤ 2 * md * σ := fun ω => by
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]; exact hb ω hω
    · rw [Set.indicator_of_notMem hω, abs_zero]; positivity
  have hξm : Measurable[gridPast (r.k₀ + (j + 1))]
      (G.indicator fun ω => Real.log (1 + Δ ω).det) := hdetm.indicator (hle _ hGm)
  have hξm' := hξm.mono (gridPast_le _) le_rfl
  refine ⟨G.indicator fun ω => Real.log (1 + Δ ω).det, hξm, hξb, ?_, ?_, fun ω h1 h2 h3 h4 => ?_⟩
  · have h1 := lastFloor_comb (ι := Fin md ⊕ (Fin md × Fin md)) (m := gridPast (r.k₀ + j))
      (μ := gridMeasure P) (f := fun ω => -G.indicator (fun ω => Real.log (1 + Δ ω).det) ω)
      (Integrable.of_bound hξm'.neg.aestronglyMeasurable (2 * md * σ) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_neg]; exact hξb ω))
      (Sum.elim (fun i => G.indicator fun ω => -lastFloor_rel r j (u i) ω)
        fun p => G.indicator fun ω => Δ ω p.1 p.2 ^ 2)
      (by
        rintro (i | p)
        · exact hint _ (hrm (hum i)).neg fun ω hω =>
            (abs_neg _).le.trans (hrel1 _ (hG1 i) ω hω)
        · exact hint _ ((hΔm' _ _).pow_const 2) fun ω hω => hent ω hω _ _)
      (fun _ => 1) (Sum.elim (fun _ => K₁) fun _ => K₂) (fun _ => zero_le_one)
      (by
        rintro (i | p)
        · exact hE1 i
        · exact hE2 _ _)
      (fun ω => by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        by_cases hω : ω ∈ G
        · simp only [Sum.elim_inl, Sum.elim_inr, Set.indicator_of_mem hω, one_mul,
            Finset.sum_neg_distrib]
          have h2 := (abs_le.1 (hlog ω hω).2.1).1
          simp only [← hdiag ω hω]
          linarith
        · simp [Set.indicator_of_notMem hω])
    refine h1.trans (ae_of_all _ fun ω => le_of_eq ?_)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp
    ring
  · have h1 := lastFloor_comb (ι := Fin md ⊕ (Fin md × Fin md)) (m := gridPast (r.k₀ + j))
      (μ := gridMeasure P) (f := fun ω => G.indicator (fun ω => Real.log (1 + Δ ω).det) ω ^ 2)
      (Integrable.of_bound (hξm'.pow_const 2).aestronglyMeasurable ((2 * md * σ) ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hξb ω) 2))
      (Sum.elim (fun i => G.indicator fun ω => Δ ω i i ^ 2)
        fun p => G.indicator fun ω => Δ ω p.1 p.2 ^ 2)
      (by
        rintro (i | p)
        · exact hint _ ((hΔm' _ _).pow_const 2) fun ω hω => hent ω hω _ _
        · exact hint _ ((hΔm' _ _).pow_const 2) fun ω hω => hent ω hω _ _)
      (Sum.elim (fun _ => 2 * (md : ℝ)) fun _ => 2) (fun _ => K₂)
      (by rintro (i | p) <;> simp)
      (by
        rintro (i | p)
        · exact hE2 _ _
        · exact hE2 _ _)
      (fun ω => by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        by_cases hω : ω ∈ G
        · simp only [Sum.elim_inl, Sum.elim_inr, Set.indicator_of_mem hω, ← Finset.mul_sum]
          obtain ⟨-, h2, h3, -⟩ := hlog ω hω
          obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, Δ ω i i := ⟨_, rfl⟩
          obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, ∑ k, Δ ω i k ^ 2 := ⟨_, rfl⟩
          have hQ0 : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun i _ =>
            Finset.sum_nonneg fun k _ => sq_nonneg _
          have h4 := hcs ω
          rw [← hT] at h2 h4
          rw [← hQ] at h2 h3 ⊢
          obtain ⟨x, hx⟩ : ∃ x, x = Real.log (1 + Δ ω).det - T := ⟨_, rfl⟩
          rw [← hx] at h2
          have h5 : Real.log (1 + Δ ω).det = x + T := by rw [hx]; ring
          have h6 : x ^ 2 ≤ Q := by
            have h7 := pow_le_pow_left₀ (abs_nonneg x) h2 2
            rw [sq_abs] at h7
            refine h7.trans ?_
            rw [sq]
            exact mul_le_of_le_one_left hQ0 (h3.trans hmσ2)
          rw [h5]
          nlinarith [sq_nonneg (x - T)]
        · simp [Set.indicator_of_notMem hω])
    refine h1.trans (ae_of_all _ fun ω => le_of_eq ?_)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp
    ring
  · -- the variable is the increment
    obtain ⟨b, hK⟩ := h4
    obtain ⟨hdef, -⟩ := lastFloor_definite (hRH.2.1.2 ω) hγ0 h2.1
    obtain ⟨hu1, hu2, hu3, hu4⟩ := hu ω
    have hspan := hu4 fun w hw => hdef w (by rwa [lastFloor_form_self] at hw)
    obtain ⟨k1, k2, k3⟩ := lastFloor_ratio (r.dat ω j) (r.dat ω (j + 1)) (S ω) h3
      (fun i => u i ω) hspan hu2 hu3
    have hsp : ∀ w ∈ Submodule.span ℝ (Set.range fun (i : Fin md) x => S ω x i),
        0 < Rq (r.dat ω j) (realVec w) →
        Fq (r.dat ω j) (realVec w) / Rq (r.dat ω j) (realVec w) ^ 2 ≤ H := by
      intro w hw hpos
      obtain ⟨θ, hθ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
      have hθ' : realVec w = colVec (S ω) θ := by
        funext x
        rw [← hθ]
        simp [realVec, colVec, mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [div_le_iff₀ (by positivity), hθ']
      exact (hK θ).2
    have hR2 : ∀ i k, i ≠ k → Rq (r.dat ω j) (realVec (u i ω + u k ω)) = 2 ∧
        Rq (r.dat ω j) (realVec (u i ω - u k ω)) = 2 := by
      intro i k hik
      have h5 := lastFloor_Rq_comb (r.dat ω j) 1 1 (u i ω) (u k ω)
      have h6 := lastFloor_Rq_comb (r.dat ω j) 1 (-1) (u i ω) (u k ω)
      simp only [one_smul, neg_smul, ← sub_eq_add_neg, hu2 i k hik] at h5 h6
      rw [← lastFloor_form_self _ (u i ω), ← lastFloor_form_self _ (u k ω), k1, k1] at h5 h6
      rw [h5, h6]
      norm_num
    have hωG : ω ∈ G := by
      rw [hG]
      refine ⟨⟨h1, h2⟩, Set.mem_iInter.2 fun i => ?_, Set.mem_iInter.2 fun i =>
        Set.mem_iInter.2 fun k => Set.mem_iInter.2 fun hik => ?_⟩
      · have h5 : 0 < Rq (r.dat ω j) (realVec (u i ω)) := by
          rw [← lastFloor_form_self, k1]; exact zero_lt_one
        exact ⟨h1, h2, h5, hsp _ (hu1 i) h5⟩
      · obtain ⟨h5, h6⟩ := hR2 i k hik
        have h7 : 0 < Rq (r.dat ω j) (realVec (u i ω + u k ω)) := by rw [h5]; exact two_pos
        have h8 : 0 < Rq (r.dat ω j) (realVec (u i ω - u k ω)) := by rw [h6]; exact two_pos
        exact ⟨⟨h1, h2, h7, hsp _ (Submodule.add_mem _ (hu1 i) (hu1 k)) h7⟩,
          ⟨h1, h2, h8, hsp _ (Submodule.sub_mem _ (hu1 i) (hu1 k)) h8⟩⟩
    have h5 := (hlog ω hωG).1
    have e : (lastFloor_gram (r.dat ω (j + 1)) (S ω)).det =
        (lastFloor_gram (r.dat ω j) (S ω)).det * (1 + Δ ω).det := by rw [k3, hΔ]
    rw [Set.indicator_of_mem hωG, e]
    exact ⟨mul_pos k2 h5, by rw [Real.log_mul k2.ne' h5.ne']; ring⟩

end Step

/-! ### The leg -/

section Leg

/-- The exponent row: for `x ≤ g`, `1 ≤ g`, `mγ ≤ 1` and increments of size `2mσ` with `σ` far below
`γ`, the two-sided maximal bound at height `m(x + 3C(g√γ + gmγ))` is at most `exp(−cx²/(γg))`. -/
private theorem lastFloor_scalar {CH γ g m x σ c : ℝ} (hCH : 1 ≤ CH) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hg : 1 ≤ g) (hm : 1 ≤ m) (hmγ : m * γ ≤ 1) (hx : 0 < x) (hxg : x ≤ g) (hσ : 0 ≤ σ)
    (hσγ : 8 * (1 + 6 * CH) * σ ≤ γ) (hc : c ≤ 1 / (10 * CH)) :
    2 * Real.exp (-(m * (x + 3 * CH * (g * Real.sqrt γ + g * m * γ))) ^ 2 /
      (2 * (4 * m ^ 2 * (CH * γ * g) +
        4 * (2 * m * σ) * (m * (x + 3 * CH * (g * Real.sqrt γ + g * m * γ)))))) ≤
      Real.exp (-(c * x ^ 2 / (γ * g))) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt γ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by rw [hs]; exact Real.sqrt_le_one.2 hγ1
  have hs2 : s ^ 2 = γ := by rw [hs]; exact Real.sq_sqrt hγ.le
  obtain ⟨a, ha⟩ : ∃ a, a = 3 * CH * (g * Real.sqrt γ + g * m * γ) := ⟨_, rfl⟩
  rw [← ha]
  rw [← hs] at ha
  have hg0 : 0 < g := by linarith
  have hm0 : 0 < m := by linarith
  have hCH0 : 0 < CH := by linarith
  have h1 : g * s ≤ g := mul_le_of_le_one_right hg0.le hs1
  have h2 : g * m * γ ≤ g := by
    rw [mul_assoc]; exact mul_le_of_le_one_right hg0.le hmγ
  have h3 : 0 ≤ g * m * γ := by positivity
  have ha1 : a ≤ 6 * CH * g := by
    rw [ha]
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 3 * CH by positivity)
    linarith
  have ha2 : 3 * CH * (g * s) ≤ a := by
    rw [ha]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have ha3 : 9 * CH ^ 2 * g ^ 2 * γ ≤ a ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) ha2 2
    refine le_trans (le_of_eq ?_) h4
    rw [← hs2]; ring
  have ha0 : 0 ≤ a := le_trans (by positivity) ha2
  have hz : x + a ≤ (1 + 6 * CH) * g := by linarith
  -- the linear term
  have hlin : 4 * (2 * m * σ) * (m * (x + a)) ≤ m ^ 2 * γ * g := by
    have h4 := mul_le_mul_of_nonneg_left hz (show 0 ≤ 8 * m ^ 2 * σ by positivity)
    have h5 := mul_le_mul_of_nonneg_left hσγ (show 0 ≤ m ^ 2 * g by positivity)
    linarith
  have hden : 2 * (4 * m ^ 2 * (CH * γ * g) + 4 * (2 * m * σ) * (m * (x + a))) ≤
      10 * CH * m ^ 2 * γ * g := by
    have h4 := mul_le_mul_of_nonneg_right hCH (show 0 ≤ m ^ 2 * γ * g by positivity)
    linarith
  have hden0 : 0 < 2 * (4 * m ^ 2 * (CH * γ * g) + 4 * (2 * m * σ) * (m * (x + a))) := by
    have h4 : 0 < 4 * m ^ 2 * (CH * γ * g) := by positivity
    have h5 : 0 ≤ 4 * (2 * m * σ) * (m * (x + a)) := by positivity
    linarith
  have hnum : m ^ 2 * (x ^ 2 + 9 * CH ^ 2 * g ^ 2 * γ) ≤ (m * (x + a)) ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_nonneg hx.le ha0
    nlinarith
  have hexp : c * x ^ 2 / (γ * g) + 9 / 10 ≤ (m * (x + a)) ^ 2 /
      (2 * (4 * m ^ 2 * (CH * γ * g) + 4 * (2 * m * σ) * (m * (x + a)))) := by
    have h4 : m ^ 2 * (x ^ 2 + 9 * CH ^ 2 * g ^ 2 * γ) / (10 * CH * m ^ 2 * γ * g) =
        1 / (10 * CH) * x ^ 2 / (γ * g) + 9 / 10 * (CH * g) := by
      field_simp
    have h5 : m ^ 2 * (x ^ 2 + 9 * CH ^ 2 * g ^ 2 * γ) / (10 * CH * m ^ 2 * γ * g) ≤
        (m * (x + a)) ^ 2 /
          (2 * (4 * m ^ 2 * (CH * γ * g) + 4 * (2 * m * σ) * (m * (x + a)))) :=
      div_le_div₀ (by positivity) hnum hden0 hden
    have h6 : c * x ^ 2 / (γ * g) ≤ 1 / (10 * CH) * x ^ 2 / (γ * g) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity)
    have h7 : 1 ≤ CH * g := one_le_mul_of_one_le_of_one_le hCH hg
    linarith
  have h2e : ∀ y, 2 * Real.exp y = Real.exp (Real.log 2 + y) := fun y => by
    rw [Real.exp_add, Real.exp_log two_pos]
  rw [h2e, Real.exp_le_exp, neg_div]
  have := Real.log_two_lt_d9
  linarith

/-- For a real orthonormal frame, `‖Sθ‖² = |θ|²`. -/
private theorem lastFloor_l2 {l : ℕ} [NeZero l] {md : ℕ} {S : Matrix (Site l) (Fin md) ℝ}
    (hS : Sᵀ * S = 1) (θ : Fin md → ℝ) : l2sq (colVec S θ) = ∑ i, θ i ^ 2 := by
  have h1 : (S *ᵥ θ) ⬝ᵥ (S *ᵥ θ) = θ ⬝ᵥ θ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hS, one_mulVec]
  simp only [dotProduct, ← sq] at h1
  rw [← h1]
  simp [l2sq, colVec]

end Leg

/-- **O5.** The restriction of §25.5 at the last time on one leg of length `g ≥ 1`, in a real
orthonormal frame of the space: from floor `b` at the start and `𝒴(T) ≤ e^u`, a subspace on which
`𝒴(T) ≥ e^{−λ}` and whose codimension times `λ` is at most `m(log(1/b) + C(g/√K + gm/K) + x + u)`,
outside probability `exp(−cx²K/g) + C(1 + g)exp(Cm − cK)`. -/
def LastFloorStmt : Prop :=
  ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac →
  ∀ aH D : ℝ, 0 < D → ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
  ∃ C c γ₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (jf : ℕ),
  RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ → r.IsStop τ → r.AliveBefore τ →
  let g := r.t jf - r.t 0
  1 ≤ g →
  ∀ (md : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ) (b x u lam : ℝ)
    (A : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast r.k₀] S → 0 < b → b ≤ 1 → 0 < x →
    0 ≤ u → 0 < lam →
  (∀ ω ∈ A, (S ω)ᵀ * S ω = 1 ∧ KeptBound (r.dat ω 0) (S ω) b (H / 2)) →
  JointFailureBound (gridMeasure P) (gridPast r.k₀)
    (A ∩ {ω | jf < τ ω ∧
      (∀ θ : Fin md → ℝ, Rq (r.dat ω jf) (colVec (S ω) θ) ≤ Real.exp u * ∑ i, θ i ^ 2) ∧
      ¬ ∃ W : Submodule ℝ (Fin md → ℝ),
        ((md : ℝ) - Module.finrank ℝ W) * lam ≤
          md * (Real.log (1 / b) + C * (g * Real.sqrt r.γ + g * md * r.γ) + x + u) ∧
        ∀ θ ∈ W, Real.exp (-lam) * ∑ i, θ i ^ 2 ≤ Rq (r.dat ω jf) (colVec (S ω) θ)})
    (Real.exp (-(c * x ^ 2 / (r.γ * g))) + C * (1 + g) * Real.exp (C * md - c / r.γ))

/-- The floor at the last time, §25.5. -/
theorem last_floor (_h : PathEstStmt) : LastFloorStmt := by
  intro gp hgp aH D hD
  obtain ⟨H1, hH1, hpe⟩ := _h gp hgp aH D hD
  obtain ⟨CR, H2, hCR, hH2, hrs⟩ := rel_step gp hgp aH D hD
  refine ⟨max H1 H2, hH1.trans (le_max_left _ _), fun H hH => ?_⟩
  obtain ⟨Ce, ce, γ1, hCe, hce, hγ1, AF1, hpe⟩ :=
    hpe (1 / 80) H (by norm_num) (by norm_num) ((le_max_left _ _).trans hH)
  obtain ⟨CH, γ2, hCH, hγ2, AF2, hrs⟩ := hrs H ((le_max_right _ _).trans hH)
  obtain ⟨AF3, hcap⟩ := lastFloor_caps gp hgp aH D (8 * (1 + 6 * CH))
  obtain ⟨C, hC⟩ : ∃ C, C = Ce + CR + 4 * CH := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = min (min ce 1) (1 / (10 * CH)) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have hc0 : 0 < c := by rw [hc]; exact lt_min (lt_min hce one_pos) (by positivity)
  have hcce : c ≤ ce := hc ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc1 : c ≤ 1 := hc ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hcCH : c ≤ 1 / (10 * CH) := hc ▸ min_le_right _ _
  refine ⟨C, c, min γ1 γ2, hC1, hc0, lt_min hγ1 hγ2, max AF1 (max AF2 AF3), fun AF hAF => ?_⟩
  simp only [max_le_iff] at hAF
  obtain ⟨N1, hpe⟩ := hpe AF hAF.1
  obtain ⟨N2, hrs⟩ := hrs AF hAF.2.1
  obtain ⟨N3, hcap⟩ := hcap AF hAF.2.2
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro l _ n Ωs _ P _ r Ng τ jf hRH hγ hstop halive g hg md S b x u lam A hS hb hb1 hx hu hlam
    hstart
  have hRHm : ∀ N', N' ≤ max N1 (max N2 N3) → RunHyps r gp aH Ng N' AF D := fun N' hN' => by
    obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := hRH
    exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN'.trans g4, g5⟩, h6, h7⟩
  obtain ⟨σ, hσ0, hσγ, hdt, hinc⟩ :=
    hcap l n Ωs r Ng (hRHm _ ((le_max_right _ _).trans (le_max_right _ _)))
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hγ1' : r.γ ≤ 1 := hRH.2.2.2.2.1.2.1
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hg' : g = r.t jf - r.t 0 := rfl
  have hg0 : 0 < g := by linarith
  have hm0 : (0 : ℝ) ≤ md := Nat.cast_nonneg _
  have hCH0 : 0 < CH := by linarith
  intro E hE
  -- dimension zero
  rcases Nat.eq_zero_or_pos md with hmd | hmd
  · subst hmd
    refine le_of_eq_of_le ?_ (zero_le)
    refine measure_mono_null ?_ (measure_empty (μ := gridMeasure P))
    rintro ω ⟨-, -, -, -, hW⟩
    refine hW ⟨⊤, by simp, fun θ _ => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact dynGenR_Rq_nonneg _ _
  have hm1 : (1 : ℝ) ≤ md := by exact_mod_cast hmd
  have he1 : 0 < Real.exp (-(c * x ^ 2 / (r.γ * g))) := Real.exp_pos _
  -- the trivial range
  by_cases htriv : c / r.γ ≤ C * md
  · refine (measure_mono Set.inter_subset_left).trans (le_mul_of_one_le_left (zero_le) ?_)
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ Real.exp (C * md - c / r.γ) := Real.one_le_exp (by linarith)
    have h2 : 1 ≤ C * (1 + g) := one_le_mul_of_one_le_of_one_le hC1 (by linarith)
    have h3 := one_le_mul_of_one_le_of_one_le h2 h1
    linarith
  rw [not_le] at htriv
  have hmγ : md * r.γ ≤ 1 := by
    rw [lt_div_iff₀ hγ0] at htriv
    have h1 := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hm0 hγ0.le)
    linarith
  -- the reached floors
  have hstop' : r.IsStop fun ω => min (τ ω) (jf + 1) := by
    refine ⟨fun j => ?_, fun ω => ?_⟩
    · by_cases hj : jf + 1 ≤ j
      · have e : {ω : GridSpace (Site l) n Ωs | min (τ ω) (jf + 1) ≤ j} = Set.univ := by
          ext ω; simp [hj]
        rw [e]
        exact @MeasurableSet.univ _ (gridPast (r.k₀ + j))
      · have e : {ω : GridSpace (Site l) n Ωs | min (τ ω) (jf + 1) ≤ j} = {ω | τ ω ≤ j} := by
          ext ω; simp [hj]
        rw [e]
        exact hstop.1 j
    · exact (Nat.add_le_add_left (min_le_left _ _) _).trans (hstop.2 ω)
  have htm : Monotone r.t := fun i j h => lastFloor_time_mono r.g (Nat.add_le_add_left h _)
  have hB1 := hpe l n Ωs P r Ng (fun ω => min (τ ω) (jf + 1)) (hRHm _ (le_max_left _ _))
    (hγ.trans (min_le_left _ _)) hstop' (fun ω j hj => halive ω j (hj.trans_le (min_le_left _ _)))
    md S b A hS hb (fun ω hω => (hstart ω hω).2) g hg0.le (fun ω j hj => by
      have h1 := htm (show j ≤ jf by have := hj.trans_le (min_le_right _ _); omega)
      rw [hg']
      linarith) E hE
  obtain ⟨Bad1, hBad1⟩ : ∃ Bad1 : Set (GridSpace (Site l) n Ωs), Bad1 =
      A ∩ {ω | ∃ j < min (τ ω) (jf + 1), let a := r.t j - r.t 0
        ¬ (KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 80 * a))) H ∧
          (1 ≤ a → KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 80 * a)))
            (2 * H / 5)))} := ⟨_, rfl⟩
  rw [← hBad1] at hB1
  have hB1' : gridMeasure P (E ∩ Bad1) ≤
      ENNReal.ofReal (C * (1 + g) * Real.exp (C * md - c / r.γ)) * gridMeasure P E := by
    refine hB1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h1 : Ce ≤ C := by rw [hC]; linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hm0
    have h3 := div_le_div_of_nonneg_right hcce hγ0.le
    linarith
  have hfloor : ∀ ω ∈ A, ω ∉ Bad1 → jf < τ ω → ∀ j ≤ jf, KeptBound (r.dat ω j) (S ω)
      (b / 2 * Real.exp (-(1 / 80 * (r.t j - r.t 0)))) H := by
    intro ω hω hωB hj j hjf
    by_contra hcon
    refine hωB ?_
    rw [hBad1]
    exact ⟨hω, j, lt_min (by omega) (by omega), fun h => hcon h.1⟩
  -- the form of the Gram matrix at the nodes of the leg
  have hform : ∀ ω ∈ A, ω ∉ Bad1 → jf < τ ω → ∀ j ≤ jf, ∀ θ : Fin md → ℝ,
      b / 2 * Real.exp (-(1 / 80 * (r.t j - r.t 0))) * ∑ i, θ i ^ 2 ≤
        θ ⬝ᵥ (lastFloor_gram (r.dat ω j) (S ω) *ᵥ θ) := by
    intro ω hω hωB hj j hjf θ
    rw [lastFloor_gram_quad, ← lastFloor_l2 (hstart ω hω).1]
    exact (hfloor ω hω hωB hj j hjf θ).1
  have hgg : 0 ≤ g * Real.sqrt r.γ + g * md * r.γ := by positivity
  -- a lower bound of the log determinant gives the subspace
  have hfin : ∀ ω ∈ A, ω ∉ Bad1 → jf < τ ω →
      (∀ θ : Fin md → ℝ, Rq (r.dat ω jf) (colVec (S ω) θ) ≤ Real.exp u * ∑ i, θ i ^ 2) →
      -(md * (Real.log (1 / b) + C * (g * Real.sqrt r.γ + g * md * r.γ) + x)) ≤
        Real.log (lastFloor_gram (r.dat ω jf) (S ω)).det →
      ∃ W : Submodule ℝ (Fin md → ℝ), ((md : ℝ) - Module.finrank ℝ W) * lam ≤
          md * (Real.log (1 / b) + C * (g * Real.sqrt r.γ + g * md * r.γ) + x + u) ∧
        ∀ θ ∈ W, Real.exp (-lam) * ∑ i, θ i ^ 2 ≤ Rq (r.dat ω jf) (colVec (S ω) θ) := by
    intro ω hω hωB hj hup hL
    obtain ⟨W, h1, h2⟩ := lastFloor_space (lam := lam) _ (lastFloor_gram_symm _ _)
      (show 0 < b / 2 * Real.exp (-(1 / 80 * (r.t jf - r.t 0))) by positivity)
      (hform ω hω hωB hj jf le_rfl) hu
      (fun θ => by rw [lastFloor_gram_quad]; exact hup θ) hL
    exact ⟨W, h1, fun θ hθ => by rw [← lastFloor_gram_quad]; exact h2 θ hθ⟩
  have hlogb : Real.log (1 / b) = -Real.log b := by rw [one_div, Real.log_inv]
  -- large deviations: the reached floor suffices
  by_cases hxl : Real.log 2 + 1 / 80 * g ≤ x
  · have hsub : E ∩ (A ∩ {ω | jf < τ ω ∧
        (∀ θ : Fin md → ℝ, Rq (r.dat ω jf) (colVec (S ω) θ) ≤ Real.exp u * ∑ i, θ i ^ 2) ∧
        ¬ ∃ W : Submodule ℝ (Fin md → ℝ), ((md : ℝ) - Module.finrank ℝ W) * lam ≤
            md * (Real.log (1 / b) + C * (g * Real.sqrt r.γ + g * md * r.γ) + x + u) ∧
          ∀ θ ∈ W, Real.exp (-lam) * ∑ i, θ i ^ 2 ≤ Rq (r.dat ω jf) (colVec (S ω) θ)}) ⊆
        E ∩ Bad1 := by
      rintro ω ⟨hωE, hωA, hj, hup, hW⟩
      refine ⟨hωE, ?_⟩
      by_contra hωB
      refine hW (hfin ω hωA hωB hj hup ?_)
      obtain ⟨-, h1⟩ := lastFloor_logdet_ge _ (lastFloor_gram_symm _ _)
        (show 0 < b / 2 * Real.exp (-(1 / 80 * (r.t jf - r.t 0))) by positivity)
        (hform ω hωA hωB hj jf le_rfl)
      refine le_trans ?_ h1
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hb.ne' two_ne_zero, ← hg', hlogb, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hm0
      have := mul_nonneg (show 0 ≤ C by linarith) hgg
      linarith
    refine (measure_mono hsub).trans (hB1'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
    linarith
  rw [not_le] at hxl
  have hxg : x ≤ g := by
    have := Real.log_two_lt_d9
    linarith
  -- the steps
  have hCHσ : 0 ≤ CH * σ := mul_nonneg hCH0.le hσ0
  have hσγ' : 56 * σ ≤ r.γ := by
    have := mul_le_mul_of_nonneg_right hCH hσ0
    linarith
  have hmσ : md * σ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hσγ' hm0
    have h2 := mul_nonneg hm0 hσ0
    linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℕ → ℝ, K = fun j => CR * Real.sqrt r.γ * (r.t (j + 1) - r.t j) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℕ → ℝ, K = fun j => CH * r.γ * (r.t (j + 1) - r.t j) := ⟨_, rfl⟩
  have hK₁0 : ∀ j, 0 ≤ K₁ j := fun j => by
    rw [hK₁]; exact mul_nonneg (by positivity) (hdt j).1
  have hK₂0 : ∀ j, 0 ≤ K₂ j := fun j => by
    rw [hK₂]; exact mul_nonneg (by positivity) (hdt j).1
  have hsum : ∀ j, ∑ i ∈ Finset.range j, (r.t (i + 1) - r.t i) = r.t j - r.t 0 := fun j =>
    Finset.sum_range_sub r.t j
  have hstep := fun j => lastFloor_step gp aH D P r hRH j (H := H) hσ0 (by linarith) (hK₁0 j)
    (hK₂0 j) (fun ω v hω => (hinc ω j v hω).1) (fun v hv hv1 => by
      have h := hrs l n Ωs P r Ng v j j (hRHm _ ((le_max_left _ _).trans (le_max_right _ _)))
        (hγ.trans (min_le_right _ _)) le_rfl hv hv1
      rw [hK₁, hK₂]
      filter_upwards [h] with ω h1 h2
      exact ⟨(h1 h2).1, (h1 h2).2.1⟩) S
    (hS.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl) hmσ
  choose ξ hξm hξb hξ1 hξ2 hξe using hstep
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) :=
    { seq := fun i => gridPast (r.k₀ + i)
      mono' := fun i j h => gridPast_mono (by omega)
      le' := fun i => gridPast_le _ }
  obtain ⟨z, hz⟩ : ∃ z, z = md * (x + 3 * CH * (g * Real.sqrt r.γ + g * md * r.γ)) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  obtain ⟨Bad2, hBad2⟩ : ∃ Bad2 : Set (GridSpace (Site l) n Ωs), Bad2 = {ω | ∃ j ≤ jf,
      z ≤ |∑ i ∈ Finset.range j, (ξ i ω - (gridMeasure P)[ξ i | 𝓕 i] ω)|} := ⟨_, rfl⟩
  have hB2 : gridMeasure P (E ∩ Bad2) ≤
      ENNReal.ofReal (Real.exp (-(c * x ^ 2 / (r.γ * g)))) * gridMeasure P E := by
    rw [hBad2]
    refine (lastFloor_freedman 𝓕 ξ (fun j => 4 * md ^ 2 * K₂ j) (2 * md * σ) jf hξm hξb
      (fun j => mul_nonneg (by positivity) (hK₂0 j)) hξ2 E hE z hz0).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have e : ∑ j ∈ Finset.range jf, 4 * (md : ℝ) ^ 2 * K₂ j = 4 * md ^ 2 * (CH * r.γ * g) := by
      rw [hK₂, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    rw [e, hz]
    exact lastFloor_scalar hCH hγ0 hγ1' hg hm1 hmγ hx hxg hσ0 hσγ hcCH
  obtain ⟨Nl, hNl⟩ : ∃ Nl : Set (GridSpace (Site l) n Ωs), Nl =
      {ω | ¬ ∀ i, -(gridMeasure P)[ξ i | 𝓕 i] ω ≤ md * K₁ i + md ^ 2 * K₂ i} := ⟨_, rfl⟩
  have hNl0 : gridMeasure P Nl = 0 := by
    rw [hNl]
    refine ae_iff.1 (ae_all_iff.2 fun i => ?_)
    filter_upwards [hξ1 i, condExp_neg (μ := gridMeasure P) (ξ i) (𝓕 i)] with ω h1 h2
    exact h2.symm.le.trans h1
  have hsub : E ∩ (A ∩ {ω | jf < τ ω ∧
      (∀ θ : Fin md → ℝ, Rq (r.dat ω jf) (colVec (S ω) θ) ≤ Real.exp u * ∑ i, θ i ^ 2) ∧
      ¬ ∃ W : Submodule ℝ (Fin md → ℝ), ((md : ℝ) - Module.finrank ℝ W) * lam ≤
          md * (Real.log (1 / b) + C * (g * Real.sqrt r.γ + g * md * r.γ) + x + u) ∧
        ∀ θ ∈ W, Real.exp (-lam) * ∑ i, θ i ^ 2 ≤ Rq (r.dat ω jf) (colVec (S ω) θ)}) ⊆
      Nl ∪ (E ∩ Bad2 ∪ E ∩ Bad1) := by
    rintro ω ⟨hωE, hωA, hj, hup, hW⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_inter_iff, hωE, true_and, not_or] at hcon
    obtain ⟨o1, o2, o3⟩ := hcon
    refine hW (hfin ω hωA o3 hj hup ?_)
    rw [hNl, Set.mem_ofPred_eq, not_not] at o1
    rw [hBad2] at o2
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at o2
    have h1 := (abs_lt.1 (o2 jf le_rfl)).1
    have h2 : ∑ i ∈ Finset.range jf, ξ i ω =
        Real.log (lastFloor_gram (r.dat ω jf) (S ω)).det -
          Real.log (lastFloor_gram (r.dat ω 0) (S ω)).det := by
      rw [← Finset.sum_range_sub
        (fun j => Real.log (lastFloor_gram (r.dat ω j) (S ω)).det) jf]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      obtain ⟨a1, a2⟩ := halive ω i (hi'.trans hj)
      exact (hξe i ω a1 a2 (hstart ω hωA).1 ⟨_, hfloor ω hωA o3 hj i hi'.le⟩).2
    have h3 : -∑ i ∈ Finset.range jf, (gridMeasure P)[ξ i | 𝓕 i] ω ≤
        md * (CR * (g * Real.sqrt r.γ)) + md * (CH * (g * md * r.γ)) := by
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_le_sum fun i _ => o1 i).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK₁, hK₂,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      ring
    obtain ⟨-, h4⟩ := lastFloor_logdet_ge _ (lastFloor_gram_symm (r.dat ω 0) (S ω)) hb
      (fun θ => by
        rw [lastFloor_gram_quad, ← lastFloor_l2 (hstart ω hωA).1]
        exact ((hstart ω hωA).2 θ).1)
    rw [Finset.sum_sub_distrib, h2] at h1
    have h5 : CR * (g * Real.sqrt r.γ) + CH * (g * md * r.γ) +
        3 * CH * (g * Real.sqrt r.γ + g * md * r.γ) ≤
          C * (g * Real.sqrt r.γ + g * md * r.γ) := by
      have a1 : 0 ≤ g * Real.sqrt r.γ := by positivity
      have a2 : 0 ≤ g * md * r.γ := by positivity
      have a3 := mul_nonneg (show 0 ≤ Ce + CH by linarith) a1
      have a4 := mul_nonneg (show 0 ≤ Ce + CR by linarith) a2
      rw [hC]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hm0
    rw [hz] at h1
    rw [hlogb]
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hNl0, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add hB2 hB1').trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add he1.le (by positivity)]

end Anderson2D.RLists
