module

public import Anderson2D.Legs.RelStep
public import Anderson2D.TwoGauss.Net
public import Mathlib.Probability.CondVar

/-!
# The path estimates on one leg

(10.3)–(10.5) on one leg for a real space, §25.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

/-! ### Compensated sums under a past event -/

section Compensated

/-- `e^y ≤ 1 + y + (y²/2)(1 + |y|)` for `|y| ≤ 1`. -/
private theorem pathEst_exp {y : ℝ} (hy : |y| ≤ 1) :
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
private theorem pathEst_mgf [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ}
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
    refine (pathEst_exp (h.trans (by linarith))).trans ?_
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
private theorem pathEst_cond [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E : Set Ω}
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
private theorem pathEst_freedman [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ)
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
    rw [hν]; exact pathEst_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi j)
  have hS : ∀ j, ν[fun ω => ξ j ω ^ 2 | 𝓕 j] =ᵐ[ν] μ[fun ω => ξ j ω ^ 2 | 𝓕 j] := fun j => by
    rw [hν]; exact pathEst_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi2 j)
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
    refine pathEst_mgf (𝓕.le j) ((hiν j).sub hDi).aestronglyMeasurable (hc j) ?_ ?_ ?_ t ht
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

/-! ### From a net to the sphere -/

section Net

/-- A homogeneous continuous function whose bound `s` improves to `A + θs` on the unit ball is at
most `A/(1 − θ)` there. -/
private theorem pathEst_sup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → ℝ) (hf : Continuous f) (k : ℕ) (hk : k ≠ 0)
    (hom : ∀ (t : ℝ) x, f (t • x) = t ^ k * f x) (A θ : ℝ) (hθ : θ < 1)
    (h : ∀ s, 0 ≤ s → (∀ x, |f x| ≤ s * ‖x‖ ^ k) → ∀ x, ‖x‖ ≤ 1 → |f x| ≤ A + θ * s) (x : V) :
    |f x| ≤ A / (1 - θ) * ‖x‖ ^ k := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨0, by simp⟩ hf.abs.continuousOn
  rw [mem_closedBall_zero_iff] at hx₀
  have hM : ∀ x, |f x| ≤ |f x₀| * ‖x‖ ^ k := by
    intro x
    by_cases hx : x = 0
    · have h0 : f x = 0 := by
        have := hom 0 x
        rw [zero_smul, zero_pow hk, zero_mul] at this
        rw [hx, this]
      rw [h0, abs_zero]
      positivity
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have h1 : |f (‖x‖⁻¹ • x)| ≤ |f x₀| := hmax (by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      have h2 : f x = ‖x‖ ^ k * f (‖x‖⁻¹ • x) := by
        rw [← hom, smul_smul, mul_inv_cancel₀ hn, one_smul]
      rw [h2, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h1 := h _ (abs_nonneg _) hM x₀ hx₀
  have h2 : |f x₀| ≤ A / (1 - θ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (hM x).trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- A net of the unit ball of `ℝ^m` of mesh `1/900` with at most `e^{8m}` points. -/
private theorem pathEst_net (m : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin m)),
    (N.card : ℝ) ≤ Real.exp (8 * m) ∧ ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 →
      ∃ y ∈ N, ‖x - y‖ ≤ 1 / 900 := by
  obtain ⟨N, h1, h2⟩ := TwoGauss.exists_ball_net (E := EuclideanSpace ℝ (Fin m)) 1 (1 / 900)
    (by norm_num) (by norm_num)
  refine ⟨N, h1.trans ?_, h2⟩
  rw [finrank_euclideanSpace_fin, mul_comm (8 : ℝ), Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (by norm_num) ?_ m
  have h3 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h3]
  have h4 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h4 8)
  norm_num

/-- `(p + q)⁴ ≤ (1 + δ)³p⁴ + (1 + 1/δ)³q⁴` at `δ = 1/900`. -/
private theorem pathEst_four {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) ^ 4 ≤ (901 / 900) ^ 3 * p ^ 4 + 901 ^ 3 * q ^ 4 := by
  have hc : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ 4 := convexOn_pow 4
  have h := hc.2 (Set.mem_Ici.2 (show 0 ≤ 901 / 900 * p by positivity))
    (Set.mem_Ici.2 (show 0 ≤ 901 * q by positivity))
    (show (0 : ℝ) ≤ 900 / 901 by norm_num) (show (0 : ℝ) ≤ 1 / 901 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 900 / 901 * (901 / 900 * p) + 1 / 901 * (901 * q) = p + q := by ring
  rw [e] at h
  refine h.trans_eq ?_
  ring

variable {m : ℕ}

/-- A quadratic form on `ℝ^m` with `|q(e)| ≤ a|e|²` on the net has `|q(x)| ≤ 1.01a|x|²`. -/
private theorem pathEst_quad (N : Finset (EuclideanSpace ℝ (Fin m)))
    (hN : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 900)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hq : Continuous q)
    (hqb : ∀ (s t : ℝ) x y, q (s • x + t • y) = s ^ 2 * q x + 2 * s * t * b x y + t ^ 2 * q y)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ e ∈ N, |q e| ≤ a * ‖e‖ ^ 2) (x : EuclideanSpace ℝ (Fin m)) :
    |q x| ≤ 1.01 * a * ‖x‖ ^ 2 := by
  have hom : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x := fun t x => by
    have := hqb t 0 x x
    rw [zero_smul, add_zero] at this
    rw [this]
    ring
  refine (pathEst_sup q hq 2 two_ne_zero hom (a * (901 / 900) ^ 2) (1 / 400) (by norm_num)
    (fun s hs hsq x hx => ?_) x).trans ?_
  · obtain ⟨e, heN, he⟩ := hN x hx
    obtain ⟨y, hy⟩ : ∃ y, y = x - e := ⟨_, rfl⟩
    rw [← hy] at he
    have hen : ‖e‖ ≤ 901 / 900 := by
      have h1 := norm_sub_le x y
      rw [show x - y = e by rw [hy]; abel] at h1
      linarith
    have hxe : x = (1 : ℝ) • e + (1 : ℝ) • y := by rw [hy]; simp
    have h1 := hqb 1 1 e y
    rw [← hxe] at h1
    have h2 := hqb (1 / 30) 30 e y
    have h3 := hqb (1 / 30) (-30) e y
    have h4 := hsq ((1 / 30 : ℝ) • e + (30 : ℝ) • y)
    have h5 := hsq ((1 / 30 : ℝ) • e + (-30 : ℝ) • y)
    have h6 : ‖(1 / 30 : ℝ) • e + (30 : ℝ) • y‖ ^ 2 + ‖(1 / 30 : ℝ) • e + (-30 : ℝ) • y‖ ^ 2 =
        2 * ((1 / 30) ^ 2 * ‖e‖ ^ 2 + 30 ^ 2 * ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ ((1 / 30 : ℝ) • e) ((30 : ℝ) • y)
      rw [neg_smul, ← sub_eq_add_neg, this, norm_smul, norm_smul]
      norm_num
      ring
    have hyq := hsq y
    have heq := h e heN
    have he2 : ‖e‖ ^ 2 ≤ (901 / 900) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hen 2
    have hy2 : ‖y‖ ^ 2 ≤ (1 / 900) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have k1 := mul_le_mul_of_nonneg_left he2 ha
    have k2 := mul_le_mul_of_nonneg_left hy2 hs
    have k3 := mul_le_mul_of_nonneg_left he2 hs
    have k4 : s * (‖(1 / 30 : ℝ) • e + (30 : ℝ) • y‖ ^ 2 +
        ‖(1 / 30 : ℝ) • e + (-30 : ℝ) • y‖ ^ 2) =
        2 * ((1 / 30) ^ 2 * (s * ‖e‖ ^ 2) + 30 ^ 2 * (s * ‖y‖ ^ 2)) := by rw [h6]; ring
    rw [mul_add] at k4
    rw [h2] at h4
    rw [h3] at h5
    rw [abs_le] at h4 h5 hyq heq ⊢
    norm_num at h1 h4 h5 k1 k2 k3 k4 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, hyq.1, hyq.2, heq.1, heq.2]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith

/-- A quartic form on `ℝ^m` with `F ≤ a` on the net and the convexity inequality has
`F(x) ≤ 1.006a|x|⁴`. -/
private theorem pathEst_quart (N : Finset (EuclideanSpace ℝ (Fin m)))
    (hN : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 900)
    (F : EuclideanSpace ℝ (Fin m) → ℝ) (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hom : ∀ (t : ℝ) x, F (t • x) = t ^ 4 * F x)
    (hadd : ∀ x y, F (x + y) ≤ (901 / 900) ^ 3 * F x + 901 ^ 3 * F y)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ e ∈ N, F e ≤ a * ‖e‖ ^ 4) (x : EuclideanSpace ℝ (Fin m)) :
    F x ≤ 1.01 * a * ‖x‖ ^ 4 := by
  refine (le_abs_self _).trans ((pathEst_sup F hF 4 (by norm_num) hom
    (a * (901 / 900) ^ 7) (1 / 800) (by norm_num) (fun s hs hsF x hx => ?_) x).trans ?_)
  · obtain ⟨e, heN, he⟩ := hN x hx
    have hen : ‖e‖ ≤ 901 / 900 := by
      have h1 := norm_sub_le x (x - e)
      rw [show x - (x - e) = e by abel] at h1
      linarith
    have h1 := hadd e (x - e)
    rw [add_sub_cancel] at h1
    have h2 := (le_abs_self _).trans (hsF (x - e))
    have h3 := h e heN
    have he4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hen 4) ha
    have hy4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 4) hs
    rw [abs_of_nonneg (hF0 x)]
    norm_num at h1 h2 h3 he4 hy4 ⊢
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith

end Net

/-! ### Measurable orthonormal families -/

section Frame

/-- Gram–Schmidt for a measurable family of semidefinite forms: the output vectors are measurable,
lie in the span of the inputs, are pairwise orthogonal and are zero or of norm one; where the form
is definite they span the inputs. -/
private theorem pathEst_gs {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Finite ι]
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

/-- The bilinear form `uᵀY₀w` of a state on real inputs. -/
def pathEst_form (d : RespData l) : LinearMap.BilinForm ℝ (Site l → ℝ) :=
  Matrix.toBilin' (gramRe d)

/-- The form is symmetric. -/
private theorem pathEst_form_symm (d : RespData l) (u w : Site l → ℝ) :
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
private theorem pathEst_form_self (d : RespData l) (u : Site l → ℝ) :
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
private theorem pathEst_Rq_comb (d : RespData l) (s t : ℝ) (u w : Site l → ℝ) :
    Rq d (realVec (s • u + t • w)) = s ^ 2 * Rq d (realVec u) + 2 * s * t * pathEst_form d u w +
      t ^ 2 * Rq d (realVec w) := by
  rw [← pathEst_form_self, ← pathEst_form_self, ← pathEst_form_self]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [pathEst_form_symm d w u]
  ring

/-- `R(tu) = t²R(u)` and `F(tu) = t⁴F(u)`. -/
private theorem pathEst_scale (d : RespData l) (t : ℝ) (u : Site l → ℝ) :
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

/-- `F(u + w) ≤ (1 + δ)³F(u) + (1 + 1/δ)³F(w)` at `δ = 1/900`, for nonnegative masses. -/
private theorem pathEst_Fq_add (d : RespData l) (hd : ∀ a, 0 ≤ d.mass a) (u w : Site l → ℝ) :
    Fq d (realVec (u + w)) ≤
      (901 / 900) ^ 3 * Fq d (realVec u) + 901 ^ 3 * Fq d (realVec w) := by
  have e : realVec (u + w) = realVec u + realVec w := by
    funext x
    simp [realVec]
  unfold Fq fourthC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [e, mulVec_add, Pi.add_apply, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (hd a)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans
    (pathEst_four (norm_nonneg _) (norm_nonneg _))

/-- `F ≥ 0` for nonnegative masses. -/
private theorem pathEst_Fq_nonneg (d : RespData l) (hd : ∀ a, 0 ≤ d.mass a) (u : Site l → ℝ) :
    0 ≤ Fq d (realVec u) :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hd a)

/-- `R` and `F` are continuous in the real input. -/
private theorem pathEst_cont (d : RespData l) :
    Continuous (fun u : Site l → ℝ => Rq d (realVec u)) ∧
      Continuous fun u : Site l → ℝ => Fq d (realVec u) := by
  have h1 : Continuous fun u : Site l → ℝ => realVec u :=
    continuous_pi fun a => Complex.continuous_ofReal.comp (continuous_apply a)
  have h2 : ∀ a, Continuous fun u : Site l → ℝ => ((Rmat d * d.G) *ᵥ realVec u) a := fun a =>
    (continuous_apply a).comp (Continuous.matrix_mulVec continuous_const h1)
  exact ⟨continuous_finsetSum _ fun a _ => (h2 a).norm.pow 2,
    continuous_finsetSum _ fun a _ => ((h2 a).norm.pow 4).div_const _⟩

/-- On the root domain `R` is definite on real inputs and the masses are nonnegative. -/
private theorem pathEst_definite {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ}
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

/-- From the net to the sphere: bounds on the net directions of an orthonormal family of the start
state give the kept bounds on its span. -/
private theorem pathEst_span {m : ℕ} (N : Finset (EuclideanSpace ℝ (Fin m)))
    (hN : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 900)
    (d₀ d₁ : RespData l) (hd : ∀ a, 0 ≤ d₁.mass a) (u : Fin m → Site l → ℝ)
    (ho : ∀ i j, i ≠ j → pathEst_form d₀ (u i) (u j) = 0)
    (h1 : ∀ i, u i = 0 ∨ pathEst_form d₀ (u i) (u i) = 1) {η h : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 800) (hh : 0 ≤ h)
    (hR : ∀ e ∈ N, |Rq d₁ (realVec (∑ i, e i • u i)) - Rq d₀ (realVec (∑ i, e i • u i))| ≤
      η / 2 * Rq d₀ (realVec (∑ i, e i • u i)))
    (hF : ∀ e ∈ N, Fq d₁ (realVec (∑ i, e i • u i)) ≤
      h * Rq d₁ (realVec (∑ i, e i • u i)) ^ 2)
    (v : Site l → ℝ) (hv : v ∈ Submodule.span ℝ (Set.range u)) :
    (1 - η) * Rq d₀ (realVec v) ≤ Rq d₁ (realVec v) ∧
      Fq d₁ (realVec v) ≤ 1.02 * h * Rq d₁ (realVec v) ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin m) → Site l → ℝ, L = fun x => ∑ i, x i • u i :=
    ⟨_, rfl⟩
  have hLe : ∀ x, L x = ∑ i, x i • u i := fun x => by rw [hL]
  have hLadd : ∀ x y, L (x + y) = L x + L y := fun x y => by
    simp only [hLe, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  have hLsmul : ∀ (t : ℝ) x, L (t • x) = t • L x := fun t x => by
    simp only [hLe, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hLc : Continuous L := by
    rw [hL]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const
  -- the start form is at most the Euclidean norm
  have hR0 : ∀ x, Rq d₀ (realVec (L x)) = ∑ i, x i ^ 2 * pathEst_form d₀ (u i) (u i) := by
    intro x
    rw [← pathEst_form_self, hLe]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ho j i hj]; ring)
      (fun h => absurd (Finset.mem_univ i) h)]
    ring
  have hle1 : ∀ i, pathEst_form d₀ (u i) (u i) ≤ 1 := fun i => by
    rcases h1 i with h | h
    · rw [h]; simp
    · exact h.le
  have hR0le : ∀ x, Rq d₀ (realVec (L x)) ≤ ‖x‖ ^ 2 := by
    intro x
    rw [hR0, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (hle1 i)
  have hR00 : ∀ x, 0 ≤ Rq d₀ (realVec (L x)) := fun x => dynGenR_Rq_nonneg _ _
  -- the quadratic form of the change
  have hquad := pathEst_quad N hN
    (fun x => Rq d₁ (realVec (L x)) - Rq d₀ (realVec (L x)))
    (fun x y => pathEst_form d₁ (L x) (L y) - pathEst_form d₀ (L x) (L y))
    (((pathEst_cont d₁).1.comp hLc).sub ((pathEst_cont d₀).1.comp hLc))
    (fun s t x y => by
      rw [hLadd, hLsmul, hLsmul, pathEst_Rq_comb, pathEst_Rq_comb]
      ring) (η / 2) (by positivity)
    (fun e he => by
      have h2 := hR e he
      rw [← hLe] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hR0le e) (by positivity)))
  have hquart := pathEst_quart N hN (fun x => Fq d₁ (realVec (L x)))
    ((pathEst_cont d₁).2.comp hLc) (fun x => pathEst_Fq_nonneg d₁ hd _)
    (fun t x => by rw [hLsmul]; exact (pathEst_scale d₁ t _).2)
    (fun x y => by rw [hLadd]; exact pathEst_Fq_add d₁ hd _ _) (1.002 * h) (by positivity)
    (fun e he => by
      have h2 := hR e he
      have h3 := hF e he
      rw [← hLe] at h2 h3
      refine h3.trans ?_
      have h4 : Rq d₁ (realVec (L e)) ≤ 1601 / 1600 * ‖e‖ ^ 2 := by
        have h5 := (abs_le.1 h2).2
        have h6 : η / 2 * Rq d₀ (realVec (L e)) ≤ 1 / 1600 * ‖e‖ ^ 2 :=
          mul_le_mul (by linarith) (hR0le e) (hR00 e) (by norm_num)
        have h7 := hR0le e
        linarith
      have h8 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (dynGenR_Rq_nonneg d₁ (realVec (L e))) h4 2) hh
      refine h8.trans ?_
      have h9 : 0 ≤ h * ‖e‖ ^ 4 := by positivity
      have e1 : h * (1601 / 1600 * ‖e‖ ^ 2) ^ 2 = (1601 / 1600) ^ 2 * (h * ‖e‖ ^ 4) := by ring
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) h9)
  -- coordinates of `v`
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  classical
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin m),
      x = WithLp.toLp 2 fun i => if u i = 0 then 0 else c i := ⟨_, rfl⟩
  have hxi : ∀ i, x i = if u i = 0 then 0 else c i := fun i => by rw [hx]
  have hLx : L x = v := by
    rw [hLe, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxi]
    split_ifs with h2
    · rw [h2, smul_zero, smul_zero]
    · rfl
  have hRx : Rq d₀ (realVec (L x)) = ‖x‖ ^ 2 := by
    rw [hR0, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hxi]
    split_ifs with h2
    · simp
    · rw [(h1 i).resolve_left h2, mul_one]
  have h2 := (abs_le.1 (hquad x)).1
  have h3 := hquart x
  rw [← hLx, hRx]
  rw [hRx] at h2
  have hx2 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have hηx : 0 ≤ η * ‖x‖ ^ 2 := mul_nonneg hη0 hx2
  have h4 : (1 - 1.01 * (η / 2)) * ‖x‖ ^ 2 ≤ Rq d₁ (realVec (L x)) := by linarith
  refine ⟨by linarith, h3.trans ?_⟩
  have h5 : 0.999 * ‖x‖ ^ 2 ≤ Rq d₁ (realVec (L x)) :=
    (mul_le_mul_of_nonneg_right (by linarith) hx2).trans h4
  have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h5 2) hh
  have h7 : 0 ≤ h * ‖x‖ ^ 4 := by positivity
  have e1 : h * (0.999 * ‖x‖ ^ 2) ^ 2 = 0.999 ^ 2 * (h * ‖x‖ ^ 4) := by ring
  rw [e1] at h6
  have e2 : 1.01 * (1.002 * h) * ‖x‖ ^ 4 = 1.01 * 1.002 * (h * ‖x‖ ^ 4) := by ring
  rw [e2]
  norm_num at h6 ⊢
  linarith

end Forms

/-! ### The scalar comparison on one unit piece -/

section Scalar

/-- One direction on a unit piece: with the compensated sums small, the relative norm stays within
`η/2` of `1` and the fourth coefficient relaxes to `H/8`. -/
private theorem pathEst_scalar {H η c₀ h : ℝ} (hH : 0 ≤ H) (hc₀ : 0 ≤ c₀) (h8 : 1 / 8 ≤ h)
    (h2 : h ≤ 1 / 2) (t ρ U ξ DX ζ DU : ℕ → ℝ) (J : ℕ) (ht : ∀ i, t i ≤ t (i + 1))
    (hdt : ∀ i, t (i + 1) - t i ≤ 1) (hρ : ρ 0 = 1) (hU : U 0 ≤ h * H)
    (hstep : ∀ i < J, (∀ k ≤ i, |ρ k - 1| ≤ η / 2 ∧ U k ≤ H) → ρ (i + 1) - ρ i = ξ i ∧
      |DX i| ≤ c₀ * (t (i + 1) - t i) ∧ U (i + 1) - U i = ζ i ∧
      DU i ≤ (-U i / 2 + H / 16) * (t (i + 1) - t i))
    (hX : ∀ j ≤ J, |∑ i ∈ Finset.range j, (ξ i - DX i)| ≤ η / 4)
    (hZ : ∀ j ≤ J, |∑ i ∈ Finset.range j, (ζ i - DU i)| ≤ H / 500)
    (hc : c₀ * (t J - t 0) ≤ η / 4) :
    ∀ j ≤ J, |ρ j - 1| ≤ η / 2 ∧
      U j ≤ (1 / 8 + Real.exp (-(t j - t 0) / 2) * (h - 1 / 8) + 1 / 250) * H := by
  have hmono : Monotone t := monotone_nat_of_le_succ ht
  have ha : 0 ≤ (h - 1 / 8) * H := mul_nonneg (by linarith) hH
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Prop, I = fun j =>
      (|ρ j - 1 - ∑ i ∈ Finset.range j, (ξ i - DX i)| ≤ c₀ * (t j - t 0)) ∧
      U j - H / 8 - (∑ i ∈ Finset.range j, (ζ i - DU i)) - H / 500 ≤
        Real.exp (-(t j - t 0) / 2) * ((h - 1 / 8) * H) := ⟨_, rfl⟩
  have hout : ∀ j ≤ J, I j → |ρ j - 1| ≤ η / 2 ∧
      U j ≤ (1 / 8 + Real.exp (-(t j - t 0) / 2) * (h - 1 / 8) + 1 / 250) * H := by
    intro j hj hIj
    rw [hI] at hIj
    obtain ⟨i1, i2⟩ := hIj
    have hXj := abs_le.1 (hX j hj)
    have hZj := abs_le.1 (hZ j hj)
    have htj : c₀ * (t j - t 0) ≤ η / 4 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono hj) _) hc₀).trans hc
    have i1' := abs_le.1 i1
    exact ⟨abs_le.2 ⟨by linarith [i1'.1, hXj.1], by linarith [i1'.2, hXj.2]⟩,
      by linarith [hZj.2]⟩
  have hout' : ∀ j ≤ J, I j → |ρ j - 1| ≤ η / 2 ∧ U j ≤ H := by
    intro j hj hIj
    obtain ⟨o1, o2⟩ := hout j hj hIj
    refine ⟨o1, o2.trans ?_⟩
    have hE1 : Real.exp (-(t j - t 0) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := hmono (Nat.zero_le j)
      linarith)
    have hEa := mul_le_mul_of_nonneg_right hE1 ha
    have hhH := mul_le_mul_of_nonneg_right h2 hH
    linarith
  have key : ∀ j ≤ J, I j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases j with _ | j
      · rw [hI]
        refine ⟨by simp [hρ], ?_⟩
        simp only [Finset.range_zero, Finset.sum_empty, sub_self, neg_zero, zero_div,
          Real.exp_zero, one_mul]
        linarith
      · have hIj := ih j (by omega) (by omega)
        obtain ⟨s1, s2, s3, s4⟩ := hstep j (by omega) fun k hk =>
          hout' k (by omega) (ih k (by omega) (by omega))
        have hZj := abs_le.1 (hZ j (by omega))
        rw [hI] at hIj ⊢
        obtain ⟨i1, i2⟩ := hIj
        have i1' := abs_le.1 i1
        have s2' := abs_le.1 s2
        constructor
        · rw [Finset.sum_range_succ, abs_le]
          constructor <;> linarith [i1'.1, i1'.2, s2'.1, s2'.2]
        · rw [Finset.sum_range_succ]
          obtain ⟨w, hw⟩ : ∃ w,
              w = U j - H / 8 - (∑ i ∈ Finset.range j, (ζ i - DU i)) - H / 500 := ⟨_, rfl⟩
          obtain ⟨δ, hδ⟩ : ∃ δ, δ = t (j + 1) - t j := ⟨_, rfl⟩
          have hδ0 : 0 ≤ δ := by rw [hδ]; linarith [ht j]
          have hδ1 : δ ≤ 1 := hδ ▸ hdt j
          rw [← hw] at i2
          rw [← hδ] at s4
          have k1 : (-U j / 2 + H / 16) * δ ≤ -w / 2 * δ :=
            mul_le_mul_of_nonneg_right (by rw [hw]; linarith [hZj.1]) hδ0
          have k2 := mul_le_mul_of_nonneg_left i2 (show 0 ≤ 1 - δ / 2 by linarith)
          have k3 : 1 - δ / 2 ≤ Real.exp (-δ / 2) := by
            have := Real.add_one_le_exp (-δ / 2)
            linarith
          have k4 := mul_le_mul_of_nonneg_right k3
            (mul_nonneg (Real.exp_pos (-(t j - t 0) / 2)).le ha)
          have e1 : Real.exp (-δ / 2) * (Real.exp (-(t j - t 0) / 2) * ((h - 1 / 8) * H)) =
              Real.exp (-(t (j + 1) - t 0) / 2) * ((h - 1 / 8) * H) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            rw [hδ]
            ring
          rw [e1] at k4
          have e2 : U (j + 1) - H / 8 -
              ((∑ i ∈ Finset.range j, (ζ i - DU i)) + (ζ j - DU j)) - H / 500 = w + DU j := by
            rw [hw]; linarith
          rw [e2]
          linarith
  exact fun j hj => hout j hj (key j hj)

/-- The steps that start within time `1` of the start have total length at most `1 + Δ`. -/
private theorem pathEst_cut {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℕ → ℝ) (ht : ∀ i, t i ≤ t (i + 1))
    (hdt : ∀ i, t (i + 1) - t i ≤ Δ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (if t i - t 0 ≤ 1 then t (i + 1) - t i else 0) ≤ 1 + Δ := by
  have h : ∑ i ∈ Finset.range K, (if t i - t 0 ≤ 1 then t (i + 1) - t i else 0) ≤ t K - t 0 ∧
      ∑ i ∈ Finset.range K, (if t i - t 0 ≤ 1 then t (i + 1) - t i else 0) ≤ 1 + Δ := by
    induction K with
    | zero => simp; linarith
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 := ht K
      have h2 := hdt K
      split_ifs with h3
      · constructor <;> linarith [ih.1]
      · constructor <;> linarith [ih.1, ih.2]
  exact h.2

/-- The increment of `F/R²` under relative increments `σ`. -/
private theorem pathEst_ratio {R R' F F' σ H : ℝ} (hR : 0 < R) (hF : 0 ≤ F)
    (hFH : F / R ^ 2 ≤ H) (hH : 1 ≤ H) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 100)
    (h1 : |R' - R| ≤ σ * R) (h2 : |F' - F| ≤ σ * R ^ 2) :
    |R' / R - 1| ≤ σ ∧ |F' / R' ^ 2 - F / R ^ 2| ≤ 4 * H * σ := by
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = R' / R - 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (F' - F) / R ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = F / R ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ div_nonneg hF hR2.le
  have hs1 : |s| ≤ σ := by
    have e : s = (R' - R) / R := by rw [hs]; field_simp
    rw [e, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact h1
  have hp1 : |p| ≤ σ := by
    rw [hp, abs_div, abs_of_pos hR2, div_le_iff₀ hR2]
    exact h2
  refine ⟨hs ▸ hs1, ?_⟩
  have e1 : R' = R * (1 + s) := by rw [hs]; field_simp; ring
  have e2 : F' = (u + p) * R ^ 2 := by rw [hu, hp]; field_simp; ring
  rw [← hu] at hFH ⊢
  have hs2 := abs_le.1 hs1
  have hq : 0 < (1 + s) ^ 2 := by
    have : 0 < 1 + s := by linarith [hs2.1]
    positivity
  have hne : 1 + s ≠ 0 := fun h => by rw [h] at hq; norm_num at hq
  have e3 : F' / R' ^ 2 - u = (p - u * (2 * s + s ^ 2)) / (1 + s) ^ 2 := by
    rw [e1, e2]
    field_simp
    ring
  rw [e3, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  have h3 : |2 * s + s ^ 2| ≤ 2.01 * σ := by
    have h4 : s ^ 2 ≤ σ * (1 / 100) := by
      rw [← sq_abs, sq]
      exact mul_le_mul hs1 (hs1.trans hσ) (abs_nonneg _) hσ0
    rw [abs_le]
    constructor <;> linarith [hs2.1, hs2.2, sq_nonneg s]
  have h5 : |p - u * (2 * s + s ^ 2)| ≤ σ + H * (2.01 * σ) := by
    refine (abs_sub _ _).trans (add_le_add hp1 ?_)
    rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_mul hFH h3 (abs_nonneg _) (by linarith)
  have h6 : (0.98 : ℝ) ≤ (1 + s) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) (show (0.99 : ℝ) ≤ 1 + s by linarith [hs2.1]) 2
    linarith
  have h7 : 0 ≤ H * σ := mul_nonneg (by linarith) hσ0
  have h8 : σ ≤ H * σ := le_mul_of_one_le_left hσ0 hH
  have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * H * σ by linarith)
  linarith

end Scalar

/-! ### One step of the run -/

section Caps

/-- The mean value bound of a joint cap. -/
private theorem pathEst_lip {l : ℕ} [NeZero l] (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ)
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
private theorem pathEst_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ hab => g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

open Classical in
/-- One step of the frozen run while alive and inside the guard moves the potential by at most
`√Δ·x`, and the clock by at most the mesh. -/
private theorem pathEst_move {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ0 : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hx : 0 ≤ r.x) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : r.g.mesh ≤ Δ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Real.sqrt Δ * r.x ∧
      0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ Δ := by
  have hmono : 0 ≤ r.t (j + 1) - r.t j :=
    sub_nonneg.2 (pathEst_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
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
private theorem pathEst_caps (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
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
  have hmv := fun ω j => pathEst_move r hγ0 hγ1 (by linarith) hΔ0 (hmesh.trans_eq hΔ.symm) ω j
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
      sub_nonneg.2 (pathEst_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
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
    exact ⟨(pathEst_lip _ _ _ _ _ hcp.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans (hK _ hR0),
      (pathEst_lip _ _ _ _ _ hcp.2.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans
        (hK _ (sq_nonneg _))⟩

end Caps

/-! ### One direction on a unit piece -/

section Direction

/-- A bounded factor of the past leaves the conditional expectation of a restricted variable. -/
private theorem pathEst_pull {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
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
private theorem pathEst_meas (gp : GuardPar) (aH D : ℝ) (r : Run l n Ωs) {Ng N0 AF : ℝ}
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

open Classical in
/-- One direction on a unit piece from node `κ`: outside an event of conditional probability
`4e^{−c/γ}`, the relative norm stays within `η/2` of `1` and the fourth coefficient relaxes. -/
private theorem pathEst_dir (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH D : ℝ) (hD : 0 < D) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ η H : ℝ, 0 < η → η ≤ 1 / 800 → H₀ ≤ H →
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ),
    RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ → r.IsStop τ → r.AliveBefore τ →
    (∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 / 100) ∧
    ∀ (κ : ℕ) (v : GridSpace (Site l) n Ωs → Site l → ℝ),
      Measurable[gridPast (r.k₀ + κ)] v → (∀ ω, ∑ x, v ω x ^ 2 ≤ 1) →
      ∃ Bad : Set (GridSpace (Site l) n Ωs),
        (∀ E, MeasurableSet[gridPast r.k₀] E → gridMeasure P (E ∩ Bad) ≤
          ENNReal.ofReal (4 * Real.exp (-(c / r.γ))) * gridMeasure P E) ∧
        ∀ ω ∉ Bad, ∀ h : ℝ, 1 / 8 ≤ h → h ≤ 1 / 2 → 0 < Rq (r.dat ω κ) (realVec (v ω)) →
          Fq (r.dat ω κ) (realVec (v ω)) / Rq (r.dat ω κ) (realVec (v ω)) ^ 2 ≤ h * H →
          ∀ j, κ + j < τ ω → (∀ i < j, r.t (κ + i) - r.t κ ≤ 1) →
            |Rq (r.dat ω (κ + j)) (realVec (v ω)) / Rq (r.dat ω κ) (realVec (v ω)) - 1| ≤
              η / 2 ∧
            Fq (r.dat ω (κ + j)) (realVec (v ω)) / Rq (r.dat ω (κ + j)) (realVec (v ω)) ^ 2 ≤
              (1 / 8 + Real.exp (-(r.t (κ + j) - r.t κ) / 2) * (h - 1 / 8) + 1 / 250) * H := by
  obtain ⟨C, H₀, hC, hH₀, hrel⟩ := rel_step gp hgp aH D hD
  refine ⟨H₀, hH₀, fun η H hη hη1 hH => ?_⟩
  have hH1 : 1 ≤ H := hH₀.trans hH
  have hH0 : 0 < H := by linarith
  obtain ⟨CH, γ₁, hCH, hγ₁, AF1, hrel⟩ := hrel H hH
  obtain ⟨AF2, hcap⟩ := pathEst_caps gp hgp aH D (4 * H)
  obtain ⟨ex, hex⟩ : ∃ ex : ℝ → ℝ, ex = fun x => x ^ 2 / (10 * CH + 8 * x) := ⟨_, rfl⟩
  have hex0 : ∀ x, 0 < x → 0 < ex x := fun x hx => by rw [hex]; positivity
  refine ⟨min (ex (η / 4)) (ex (H / 500)), min γ₁ ((η / (9 * C)) ^ 2),
    lt_min (hex0 _ (by positivity)) (hex0 _ (by positivity)), lt_min hγ₁ (by positivity),
    max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, hrel⟩ := hrel AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, hcap⟩ := hcap AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ hRH hγ hstop halive
  have hRHm : ∀ N', N' ≤ max N1 N2 → RunHyps r gp aH Ng N' AF D := fun N' hN' => by
    obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := hRH
    exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN'.trans g4, g5⟩, h6, h7⟩
  obtain ⟨σ, hσ0, hσγ, hdt, hinc⟩ := hcap l n Ωs r Ng (hRHm _ (le_max_right _ _))
  refine ⟨hdt, fun κ v hv hv1 => ?_⟩
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hγ1 : r.γ ≤ 1 := hRH.2.2.2.2.1.2.1
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = gridMeasure (ι := Site l) P := ⟨_, rfl⟩
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hσH : 4 * H * σ ≤ r.γ := hσγ
  have hσ4 : 4 * σ ≤ r.γ := by
    have := mul_le_mul_of_nonneg_right hH1 hσ0
    linarith
  -- the past of the piece
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace (Site l) n Ωs)) :=
    { seq := fun i => gridPast (r.k₀ + (κ + i))
      mono' := fun i j h => gridPast_mono (by omega)
      le' := fun i => gridPast_le _ }
  have h𝓕 : ∀ i, 𝓕 i = gridPast (r.k₀ + (κ + i)) := fun _ => rfl
  obtain ⟨R, hR⟩ : ∃ R : ℕ → GridSpace (Site l) n Ωs → ℝ,
      R = fun i ω => Rq (r.dat ω (κ + i)) (realVec (v ω)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → GridSpace (Site l) n Ωs → ℝ,
      F = fun i ω => Fq (r.dat ω (κ + i)) (realVec (v ω)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → GridSpace (Site l) n Ωs → ℝ, U = fun i ω => F i ω / R i ω ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun i => r.t (κ + i) := ⟨_, rfl⟩
  have hdt' : ∀ i, 0 ≤ t (i + 1) - t i ∧ t (i + 1) - t i ≤ 1 / 100 := fun i => by
    rw [ht]; exact hdt (κ + i)
  have hRm : ∀ i, Measurable[𝓕 i] (R i) := fun i => by
    rw [hR]; exact (pathEst_meas gp aH D r hRH (Nat.le_add_right κ i) hv).1
  have hFm : ∀ i, Measurable[𝓕 i] (F i) := fun i => by
    rw [hF]; exact (pathEst_meas gp aH D r hRH (Nat.le_add_right κ i) hv).2
  have hUm : ∀ i, Measurable[𝓕 i] (U i) := fun i => by
    rw [hU]; exact (hFm i).div ((hRm i).pow_const 2)
  have hF0 : ∀ i ω, (r.st ω (κ + i)).2 ∈ r.guard ω (r.k₀ + (κ + i)) → 0 ≤ F i ω := by
    intro i ω hG
    rw [hF]
    exact pathEst_Fq_nonneg _ (pathEst_definite (hRH.2.1.2 ω) hγ0 hG.1).2 _
  -- the event of the one-step bounds
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (GridSpace (Site l) n Ωs), A = fun i =>
      {ω | (r.st ω (κ + i)).1 = true ∧ (r.st ω (κ + i)).2 ∈ r.guard ω (r.k₀ + (κ + i)) ∧
        0 < R i ω ∧ U i ω ≤ H} := ⟨_, rfl⟩
  have hAm : ∀ i, MeasurableSet[𝓕 i] (A i) := fun i => by
    obtain ⟨-, h1, -, -⟩ :=
      run_adapted gp aH D l n Ωs r Ng _ AF (fun _ _ => 1) (κ + i) hRH measurable_const
    have h2 : MeasurableSet[𝓕 i] {ω | 0 < R i ω} := (hRm i) measurableSet_Ioi
    have h3 : MeasurableSet[𝓕 i] {ω | U i ω ≤ H} := (hUm i) measurableSet_Iic
    have e : A i = {ω | (r.st ω (κ + i)).1 = true ∧
        (r.st ω (κ + i)).2 ∈ r.guard ω (r.k₀ + (κ + i))} ∩ ({ω | 0 < R i ω} ∩ {ω | U i ω ≤ H}) := by
      rw [hA]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
    rw [e]
    exact MeasurableSet.inter h1 (MeasurableSet.inter h2 h3)
  -- one-step increments
  obtain ⟨X, hX⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → ℝ,
      X = fun i => (A i).indicator fun ω => R (i + 1) ω / R i ω - 1 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → ℝ,
      X = fun i => (A i).indicator fun ω => (R (i + 1) ω / R i ω - 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → ℝ,
      X = fun i => (A i).indicator fun ω => U (i + 1) ω - U i ω := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → ℝ,
      X = fun i => (A i).indicator fun ω => (U (i + 1) ω - U i ω) ^ 2 := ⟨_, rfl⟩
  have hσ100 : σ ≤ 1 / 100 := by
    have h1 : r.γ ≤ (η / (9 * C)) ^ 2 := hγ.trans (min_le_right _ _)
    have h2 : η / (9 * C) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    linarith
  have hincA : ∀ i, ∀ ω ∈ A i, |R (i + 1) ω / R i ω - 1| ≤ σ ∧
      |U (i + 1) ω - U i ω| ≤ 4 * H * σ := by
    intro i ω hω
    rw [hA] at hω
    obtain ⟨-, h2, h3, h4⟩ := hω
    obtain ⟨h5, h6⟩ := hinc ω (κ + i) (realVec (v ω)) h2
    have h7 := hF0 i ω h2
    rw [hU] at h4 ⊢
    rw [hR] at h3 h4 ⊢
    rw [hF] at h4 h7 ⊢
    exact pathEst_ratio h3 h7 h4 hH1 hσ0 hσ100 h5 h6
  have hind : ∀ (i : ℕ) (f : GridSpace (Site l) n Ωs → ℝ) (b : ℝ), 0 ≤ b →
      (∀ ω ∈ A i, |f ω| ≤ b) → ∀ ω, |(A i).indicator f ω| ≤ b := by
    intro i f b hb hf ω
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h]; exact hf ω h
    · rwa [Set.indicator_of_notMem h, abs_zero]
  have hXb : ∀ i ω, |X i ω| ≤ σ := fun i => by
    rw [hX]; exact hind i _ _ hσ0 fun ω h => (hincA i ω h).1
  have hX2b : ∀ i ω, |X2 i ω| ≤ σ ^ 2 := fun i => by
    rw [hX2]
    exact hind i _ _ (sq_nonneg _) fun ω h => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hincA i ω h).1 2
  have h4Hσ : 0 ≤ 4 * H * σ := by positivity
  have hYb : ∀ i ω, |Y i ω| ≤ 4 * H * σ := fun i => by
    rw [hY]; exact hind i _ _ h4Hσ fun ω h => (hincA i ω h).2
  have hY2b : ∀ i ω, |Y2 i ω| ≤ (4 * H * σ) ^ 2 := fun i => by
    rw [hY2]
    exact hind i _ _ (sq_nonneg _) fun ω h => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hincA i ω h).2 2
  have h𝓕s : ∀ i, 𝓕 i ≤ 𝓕 (i + 1) := fun i => 𝓕.mono (Nat.le_succ i)
  have hqm : ∀ i, Measurable[𝓕 (i + 1)] fun ω => R (i + 1) ω / R i ω - 1 := fun i =>
    ((hRm (i + 1)).div ((hRm i).mono (h𝓕s i) le_rfl)).sub_const 1
  have hum : ∀ i, Measurable[𝓕 (i + 1)] fun ω => U (i + 1) ω - U i ω := fun i =>
    (hUm (i + 1)).sub ((hUm i).mono (h𝓕s i) le_rfl)
  have hAm' : ∀ i, MeasurableSet[𝓕 (i + 1)] (A i) := fun i => h𝓕s i _ (hAm i)
  have hXm : ∀ i, Measurable[𝓕 (i + 1)] (X i) := fun i => by
    rw [hX]; exact (hqm i).indicator (hAm' i)
  have hX2m : ∀ i, Measurable[𝓕 (i + 1)] (X2 i) := fun i => by
    rw [hX2]; exact ((hqm i).pow_const 2).indicator (hAm' i)
  have hYm : ∀ i, Measurable[𝓕 (i + 1)] (Y i) := fun i => by
    rw [hY]; exact (hum i).indicator (hAm' i)
  have hY2m : ∀ i, Measurable[𝓕 (i + 1)] (Y2 i) := fun i => by
    rw [hY2]; exact ((hum i).pow_const 2).indicator (hAm' i)
  have hae : ∀ {f : GridSpace (Site l) n Ωs → ℝ} {i : ℕ}, Measurable[𝓕 i] f →
      AEStronglyMeasurable f μ := fun hf => (hf.mono (𝓕.le _) le_rfl).aestronglyMeasurable
  -- the one-step bounds
  have hone : ∀ i, ∀ᵐ ω ∂μ, ω ∈ A i →
      |μ[X i | 𝓕 i] ω| ≤ C * Real.sqrt r.γ * (t (i + 1) - t i) ∧
      μ[X2 i | 𝓕 i] ω ≤ CH * r.γ * (t (i + 1) - t i) ∧
      μ[Y i | 𝓕 i] ω ≤ (-U i ω / 2 + H / 16) * (t (i + 1) - t i) ∧
      μ[Y2 i | 𝓕 i] ω ≤ CH * r.γ * (t (i + 1) - t i) := by
    intro i
    have h := hrel l n Ωs P r Ng v κ (κ + i) (hRHm _ (le_max_left _ _))
      (hγ.trans (min_le_left _ _)) (Nat.le_add_right κ i) hv hv1
    rw [hμ, hX, hX2, hY, hY2, hA, hU, hF, hR, ht]
    exact h
  -- the stopped event
  obtain ⟨Gd, hGd⟩ : ∃ G : ℕ → Set (GridSpace (Site l) n Ωs), G = fun i =>
      {ω | 0 < R 0 ω ∧ ∀ k ≤ i, κ + k < τ ω ∧ |R k ω / R 0 ω - 1| ≤ η / 2 ∧ U k ω ≤ H} :=
    ⟨_, rfl⟩
  have hGdm : ∀ i, MeasurableSet[𝓕 i] (Gd i) := by
    intro i
    have h0 : MeasurableSet[𝓕 i] {ω | 0 < R 0 ω} :=
      𝓕.mono (Nat.zero_le i) _ ((hRm 0) measurableSet_Ioi)
    have h1 : ∀ k, k ≤ i → MeasurableSet[𝓕 i]
        {ω | κ + k < τ ω ∧ |R k ω / R 0 ω - 1| ≤ η / 2 ∧ U k ω ≤ H} := by
      intro k hk
      refine 𝓕.mono hk _ ?_
      have g1 : MeasurableSet[𝓕 k] {ω | κ + k < τ ω} := by
        have e : {ω | κ + k < τ ω} = {ω | τ ω ≤ κ + k}ᶜ := by ext ω; simp
        rw [e]
        exact (hstop.1 (κ + k)).compl
      have g2 : Measurable[𝓕 k] fun ω => |R k ω / R 0 ω - 1| :=
        continuous_abs.measurable.comp
          (((hRm k).div ((hRm 0).mono (𝓕.mono (Nat.zero_le k)) le_rfl)).sub_const 1)
      have g3 : MeasurableSet[𝓕 k] {ω | |R k ω / R 0 ω - 1| ≤ η / 2} := g2 measurableSet_Iic
      have g4 : MeasurableSet[𝓕 k] {ω | U k ω ≤ H} := (hUm k) measurableSet_Iic
      exact MeasurableSet.inter g1 (MeasurableSet.inter g3 g4)
    have e : Gd i = {ω | 0 < R 0 ω} ∩ ⋂ k ∈ Finset.range (i + 1),
        {ω | κ + k < τ ω ∧ |R k ω / R 0 ω - 1| ≤ η / 2 ∧ U k ω ≤ H} := by
      rw [hGd]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
        Nat.lt_succ_iff]
    rw [e]
    refine MeasurableSet.inter h0 (Finset.measurableSet_biInter _ fun k hk => ?_)
    exact h1 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hGA : ∀ i, Gd i ⊆ A i := by
    intro i ω hω
    rw [hGd] at hω
    obtain ⟨h0, h⟩ := hω
    obtain ⟨h1, h2, h3⟩ := h i le_rfl
    obtain ⟨h4, h5⟩ := halive ω (κ + i) h1
    rw [hA]
    refine ⟨h4, h5, ?_, h3⟩
    have h6 : 0 < R i ω / R 0 ω := by linarith [(abs_le.1 h2).1]
    exact (div_pos_iff_of_pos_right h0).1 h6
  obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → GridSpace (Site l) n Ωs → ℝ, χ = fun i ω =>
      if t i - t 0 ≤ 1 then (Gd i).indicator (fun _ => 1) ω else 0 := ⟨_, rfl⟩
  have hχm : ∀ i, Measurable[𝓕 i] (χ i) := fun i => by
    rw [hχ]
    by_cases h : t i - t 0 ≤ 1
    · simp only [h, ite_true]
      exact measurable_const.indicator (hGdm i)
    · simp only [h, ite_false]
      exact measurable_const
  have hχc : ∀ i ω, (χ i ω = 1 ∧ ω ∈ Gd i ∧ t i - t 0 ≤ 1) ∨ χ i ω = 0 := fun i ω => by
    rw [hχ]
    by_cases h : t i - t 0 ≤ 1
    · by_cases h' : ω ∈ Gd i
      · left; simp [h, h']
      · right; simp [h, h']
    · right; simp [h]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → GridSpace (Site l) n Ωs → ℝ,
      a = fun i ω => χ i ω * (R i ω / R 0 ω) := ⟨_, rfl⟩
  have ham : ∀ i, Measurable[𝓕 i] (a i) := fun i => by
    rw [ha]
    exact (hχm i).mul ((hRm i).div ((hRm 0).mono (𝓕.mono (Nat.zero_le i)) le_rfl))
  have hab : ∀ i ω, 0 ≤ a i ω ∧ a i ω ≤ 2 := fun i ω => by
    rw [ha]
    rcases hχc i ω with ⟨h1, h2, -⟩ | h
    · rw [hGd] at h2
      have h3 := abs_le.1 (h2.2 i le_rfl).2.1
      simp only [h1, one_mul]
      constructor <;> linarith [h3.1, h3.2]
    · simp [h]
  have hχb : ∀ i ω, 0 ≤ χ i ω ∧ χ i ω ≤ 1 := fun i ω => by
    rcases hχc i ω with ⟨h1, -⟩ | h
    · rw [h1]; norm_num
    · rw [h]; norm_num
  -- the increments
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → GridSpace (Site l) n Ωs → ℝ, ξ = fun i ω => a i ω * X i ω :=
    ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → GridSpace (Site l) n Ωs → ℝ, ζ = fun i ω => χ i ω * Y i ω :=
    ⟨_, rfl⟩
  have hξm : ∀ i, Measurable[𝓕 (i + 1)] (ξ i) := fun i => by
    rw [hξ]; exact ((ham i).mono (h𝓕s i) le_rfl).mul (hXm i)
  have hζm : ∀ i, Measurable[𝓕 (i + 1)] (ζ i) := fun i => by
    rw [hζ]; exact ((hχm i).mono (h𝓕s i) le_rfl).mul (hYm i)
  have hξb : ∀ i ω, |ξ i ω| ≤ r.γ := fun i ω => by
    rw [hξ]
    simp only
    rw [abs_mul, abs_of_nonneg (hab i ω).1]
    have := mul_le_mul (hab i ω).2 (hXb i ω) (abs_nonneg _) zero_le_two
    linarith
  have hζb : ∀ i ω, |ζ i ω| ≤ r.γ := fun i ω => by
    rw [hζ]
    simp only
    rw [abs_mul, abs_of_nonneg (hχb i ω).1]
    have := mul_le_mul (hχb i ω).2 (hYb i ω) (abs_nonneg _) zero_le_one
    linarith
  have pξ : ∀ i, μ[ξ i | 𝓕 i] =ᵐ[μ] fun ω => a i ω * μ[X i | 𝓕 i] ω := fun i =>
    pathEst_pull (𝓕.le i) (ham i) (C := 2)
      (fun ω => by rw [abs_of_nonneg (hab i ω).1]; exact (hab i ω).2) (hae (hXm i)) (hXb i)
      fun ω => by rw [hξ]
  have pζ : ∀ i, μ[ζ i | 𝓕 i] =ᵐ[μ] fun ω => χ i ω * μ[Y i | 𝓕 i] ω := fun i =>
    pathEst_pull (𝓕.le i) (hχm i) (C := 1)
      (fun ω => by rw [abs_of_nonneg (hχb i ω).1]; exact (hχb i ω).2) (hae (hYm i)) (hYb i)
      fun ω => by rw [hζ]
  have hsqi : ∀ (i : ℕ) (f : GridSpace (Site l) n Ωs → ℝ) ω,
      (A i).indicator f ω ^ 2 = (A i).indicator (fun ω => f ω ^ 2) ω := fun i f ω => by
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_pow two_ne_zero]
  have pξ2 : ∀ i, μ[fun ω => ξ i ω ^ 2 | 𝓕 i] =ᵐ[μ] fun ω => a i ω ^ 2 * μ[X2 i | 𝓕 i] ω :=
    fun i => pathEst_pull (𝓕.le i) ((ham i).pow_const 2) (C := 2 ^ 2)
      (fun ω => by
        rw [abs_pow, abs_of_nonneg (hab i ω).1]
        exact pow_le_pow_left₀ (hab i ω).1 (hab i ω).2 2) (hae (hX2m i)) (hX2b i)
      fun ω => by rw [hξ, hX2, hX]; simp only; rw [mul_pow, hsqi]
  have pζ2 : ∀ i, μ[fun ω => ζ i ω ^ 2 | 𝓕 i] =ᵐ[μ] fun ω => χ i ω ^ 2 * μ[Y2 i | 𝓕 i] ω :=
    fun i => pathEst_pull (𝓕.le i) ((hχm i).pow_const 2) (C := 1 ^ 2)
      (fun ω => by
        rw [abs_pow, abs_of_nonneg (hχb i ω).1]
        exact pow_le_pow_left₀ (hχb i ω).1 (hχb i ω).2 2) (hae (hY2m i)) (hY2b i)
      fun ω => by rw [hζ, hY2, hY]; simp only; rw [mul_pow, hsqi]
  -- the variances
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun i =>
      4 * CH * r.γ * (if t i - t 0 ≤ 1 then t (i + 1) - t i else 0) := ⟨_, rfl⟩
  have hCγ : 0 ≤ CH * r.γ := mul_nonneg (by linarith) hγ0.le
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    rw [hc]
    refine mul_nonneg (by linarith) ?_
    split_ifs
    · exact (hdt' i).1
    · exact le_rfl
  have hvar : ∀ (i : ℕ) (w : GridSpace (Site l) n Ωs → ℝ) (e : ℝ) ω,
      (w ω = 0 ∨ (0 ≤ w ω ∧ w ω ≤ 2 ∧ ω ∈ Gd i ∧ t i - t 0 ≤ 1)) →
      (ω ∈ A i → e ≤ CH * r.γ * (t (i + 1) - t i)) → w ω ^ 2 * e ≤ c i := by
    intro i w e ω hw he
    rcases hw with h | ⟨h1, h2, h3, h4⟩
    · rw [h, zero_pow two_ne_zero, zero_mul]; exact hc0 i
    · have h5 := he (hGA i h3)
      have h6 : 0 ≤ CH * r.γ * (t (i + 1) - t i) := mul_nonneg hCγ (hdt' i).1
      have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (w ω))
      have h8 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) h6
      rw [hc]
      simp only [h4, ite_true]
      linarith
  have hvξ : ∀ i, μ[fun ω => ξ i ω ^ 2 | 𝓕 i] ≤ᵐ[μ] fun _ => c i := fun i => by
    filter_upwards [pξ2 i, hone i] with ω h1 h2
    rw [h1]
    refine hvar i (a i) _ ω ?_ fun h => (h2 h).2.1
    rcases hχc i ω with ⟨-, h3, h4⟩ | h
    · exact Or.inr ⟨(hab i ω).1, (hab i ω).2, h3, h4⟩
    · left; rw [ha]; simp [h]
  have hvζ : ∀ i, μ[fun ω => ζ i ω ^ 2 | 𝓕 i] ≤ᵐ[μ] fun _ => c i := fun i => by
    filter_upwards [pζ2 i, hone i] with ω h1 h2
    rw [h1]
    refine hvar i (χ i) _ ω ?_ fun h => (h2 h).2.2.2
    rcases hχc i ω with ⟨-, h3, h4⟩ | h
    · exact Or.inr ⟨(hχb i ω).1, (hχb i ω).2.trans one_le_two, h3, h4⟩
    · exact Or.inl h
  have hcsum : ∑ i ∈ Finset.range n, c i ≤ 5 * CH * r.γ := by
    rw [hc]
    simp only
    rw [← Finset.mul_sum]
    have h1 := pathEst_cut (Δ := 1 / 100) (by norm_num) t
      (fun i => sub_nonneg.1 (hdt' i).1) (fun i => (hdt' i).2) n
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * CH * r.γ by linarith)
    linarith
  -- the bad event
  obtain ⟨MX, hMX⟩ : ∃ M : ℕ → GridSpace (Site l) n Ωs → ℝ,
      M = fun j ω => ∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω) := ⟨_, rfl⟩
  obtain ⟨MU, hMU⟩ : ∃ M : ℕ → GridSpace (Site l) n Ωs → ℝ,
      M = fun j ω => ∑ i ∈ Finset.range j, (ζ i ω - μ[ζ i | 𝓕 i] ω) := ⟨_, rfl⟩
  obtain ⟨Nl, hNl⟩ : ∃ Nl : Set (GridSpace (Site l) n Ωs), Nl = {ω | ¬ ∀ i,
      (ω ∈ A i → |μ[X i | 𝓕 i] ω| ≤ C * Real.sqrt r.γ * (t (i + 1) - t i) ∧
        μ[Y i | 𝓕 i] ω ≤ (-U i ω / 2 + H / 16) * (t (i + 1) - t i)) ∧
      μ[ξ i | 𝓕 i] ω = a i ω * μ[X i | 𝓕 i] ω ∧
      μ[ζ i | 𝓕 i] ω = χ i ω * μ[Y i | 𝓕 i] ω} := ⟨_, rfl⟩
  have hNl0 : μ Nl = 0 := by
    rw [hNl]
    refine ae_iff.1 (ae_all_iff.2 fun i => ?_)
    filter_upwards [hone i, pξ i, pζ i] with ω h1 h2 h3
    exact ⟨fun h => ⟨(h1 h).1, (h1 h).2.2.1⟩, h2, h3⟩
  have hfre : ∀ (θ : ℕ → GridSpace (Site l) n Ωs → ℝ) (x : ℝ), 0 < x →
      (∀ i, Measurable[𝓕 (i + 1)] (θ i)) → (∀ i ω, |θ i ω| ≤ r.γ) →
      (∀ i, μ[fun ω => θ i ω ^ 2 | 𝓕 i] ≤ᵐ[μ] fun _ => c i) →
      ∀ E, MeasurableSet[gridPast r.k₀] E →
        μ (E ∩ {ω | ∃ j ≤ n, x ≤ |∑ i ∈ Finset.range j, (θ i ω - μ[θ i | 𝓕 i] ω)|}) ≤
          ENNReal.ofReal (2 * Real.exp (-(ex x / r.γ))) * μ E := by
    intro θ x hx h1 h2 h3 E hE
    refine (pathEst_freedman 𝓕 θ c r.γ n h1 h2 hc0 h3 E
      (gridPast_mono (Nat.le_add_right _ _) _ hE) x hx.le).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) zero_le_two)) _
    have hS0 : 0 ≤ ∑ i ∈ Finset.range n, c i := Finset.sum_nonneg fun i _ => hc0 i
    have hγx : 0 < r.γ * x := mul_pos hγ0 hx
    rw [neg_div, neg_le_neg_iff, hex]
    simp only
    rw [div_div]
    refine div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) ?_
    linarith
  refine ⟨Nl ∪ ({ω | ∃ j ≤ n, η / 4 ≤ |MX j ω|} ∪ {ω | ∃ j ≤ n, H / 500 ≤ |MU j ω|}),
    fun E hE => ?_, fun ω hω h h8 h2 hRpos hUst j hj hcut => ?_⟩
  · rw [← hμ]
    have g1 := hfre ξ (η / 4) (by positivity) hξm hξb hvξ E hE
    have g2 := hfre ζ (H / 500) (by positivity) hζm hζb hvζ E hE
    have hle : ∀ y, min (ex (η / 4)) (ex (H / 500)) ≤ ex y →
        ENNReal.ofReal (2 * Real.exp (-(ex y / r.γ))) ≤ ENNReal.ofReal
          (2 * Real.exp (-(min (ex (η / 4)) (ex (H / 500)) / r.γ))) := fun y hy =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hy hγ0.le))) zero_le_two)
    have g1' := g1.trans (mul_le_mul_left (hle _ (min_le_left _ _)) _)
    have g2' := g2.trans (mul_le_mul_left (hle _ (min_le_right _ _)) _)
    rw [hMX, hMU, Set.inter_union_distrib_left, Set.inter_union_distrib_left]
    refine (measure_union_le _ _).trans ?_
    rw [measure_mono_null Set.inter_subset_right hNl0, zero_add]
    refine (measure_union_le _ _).trans ((add_le_add g1' g2').trans_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  · simp only [Set.mem_union, not_or] at hω
    obtain ⟨o1, o2, o3⟩ := hω
    rw [hNl, Set.mem_ofPred_eq, not_not] at o1
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at o2 o3
    have hjn : j ≤ n := by
      have := hstop.2 ω
      omega
    have hR0 : 0 < R 0 ω := by rw [hR]; exact hRpos
    have hU0 : U 0 ω ≤ h * H := by rw [hU, hF, hR]; exact hUst
    have hcut' : ∀ i < j, t i - t 0 ≤ 1 := fun i hi => by rw [ht]; exact hcut i hi
    have hsqγ : 0 ≤ Real.sqrt r.γ := Real.sqrt_nonneg _
    have hC0 : 0 ≤ 2 * C * Real.sqrt r.γ := by positivity
    have hlen : t j - t 0 ≤ 1.01 := by
      rcases j with _ | j
      · rw [sub_self]; norm_num
      · have h3 := hcut' j (Nat.lt_succ_self j)
        have h4 := (hdt' j).2
        linarith
    have hdrift : 2 * C * Real.sqrt r.γ * (t j - t 0) ≤ η / 4 := by
      have h3 : Real.sqrt r.γ ≤ η / (9 * C) :=
        Real.sqrt_le_iff.2 ⟨by positivity, hγ.trans (min_le_right _ _)⟩
      have h4 : C * Real.sqrt r.γ ≤ η / 9 := by
        have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C by linarith)
        have e : C * (η / (9 * C)) = η / 9 := by field_simp
        linarith
      have h5 := mul_le_mul_of_nonneg_left hlen hC0
      linarith
    have hfin := pathEst_scalar (H := H) (η := η) (c₀ := 2 * C * Real.sqrt r.γ) (h := h) hH0.le
      hC0 h8 h2 t (fun i => R i ω / R 0 ω) (fun i => U i ω) (fun i => ξ i ω)
      (fun i => μ[ξ i | 𝓕 i] ω) (fun i => ζ i ω) (fun i => μ[ζ i | 𝓕 i] ω) j
      (fun i => sub_nonneg.1 (hdt' i).1) (fun i => (hdt' i).2.trans (by norm_num))
      (div_self hR0.ne') hU0 (fun i hi hk => ?_)
      (fun k hk => by
        have := o2 k (hk.trans hjn)
        rw [hMX] at this
        exact this.le)
      (fun k hk => by
        have := o3 k (hk.trans hjn)
        rw [hMU] at this
        exact this.le) hdrift j le_rfl
    · rw [hU, hF, hR, ht] at hfin
      exact hfin
    · have hGi : ω ∈ Gd i := by
        rw [hGd]
        exact ⟨hR0, fun k hki => ⟨by omega, hk k hki⟩⟩
      have hAi := hGA i hGi
      have hRi : 0 < R i ω := by
        rw [hA] at hAi
        exact hAi.2.2.1
      have hχ1 : χ i ω = 1 := by
        rw [hχ]
        simp [hcut' i hi, hGi]
      obtain ⟨p1, p2, p3⟩ := o1 i
      obtain ⟨p4, p5⟩ := p1 hAi
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hξ, ha, hX]
        simp only [hχ1, one_mul, Set.indicator_of_mem hAi]
        field_simp
      · rw [p2, abs_mul, abs_of_nonneg (hab i ω).1]
        have h3 : 0 ≤ C * Real.sqrt r.γ * (t (i + 1) - t i) :=
          mul_nonneg (by positivity) (hdt' i).1
        have h4 := mul_le_mul (hab i ω).2 p4 (abs_nonneg _) zero_le_two
        linarith
      · rw [hζ, hY]
        simp only [hχ1, one_mul, Set.indicator_of_mem hAi]
      · rw [p3, hχ1, one_mul]
        exact p5

end Direction

/-! ### All directions on a unit piece -/

section Piece

/-- `KeptBound` is monotone in the floor and in the coefficient. -/
private theorem pathEst_kept_mono {l : ℕ} [NeZero l] {md : ℕ} {d : RespData l}
    {S : Matrix (Site l) (Fin md) ℝ} {b b' H H' : ℝ} (hb : b' ≤ b) (hH : H ≤ H')
    (h : KeptBound d S b H) : KeptBound d S b' H' := fun θ =>
  ⟨(mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h θ).1,
    (h θ).2.trans (mul_le_mul_of_nonneg_right hH (sq_nonneg _))⟩

/-- All directions of a real space on a unit piece from node `κ`: outside an event of conditional
probability `4e^{8m − c/γ}`, the floor loses the factor `1 − η` and the fourth coefficient
relaxes. -/
private theorem pathEst_piece (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH D : ℝ) (hD : 0 < D) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ η H : ℝ, 0 < η → η ≤ 1 / 800 → H₀ ≤ H →
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ),
    RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ → r.IsStop τ → r.AliveBefore τ →
    (∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 / 100) ∧
    ∀ (md : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ),
      Measurable[gridPast r.k₀] S → ∀ κ : ℕ,
      ∃ Bad : Set (GridSpace (Site l) n Ωs),
        (∀ E, MeasurableSet[gridPast r.k₀] E → gridMeasure P (E ∩ Bad) ≤
          ENNReal.ofReal (4 * Real.exp (8 * md - c / r.γ)) * gridMeasure P E) ∧
        ∀ ω ∉ Bad, ∀ b h : ℝ, 0 ≤ b → 1 / 8 ≤ h → h ≤ 1 / 2 →
          KeptBound (r.dat ω κ) (S ω) b (h * H) →
          ∀ j, κ + j < τ ω → (∀ i < j, r.t (κ + i) - r.t κ ≤ 1) →
            KeptBound (r.dat ω (κ + j)) (S ω) ((1 - η) * b)
              (1.02 * ((1 / 8 + Real.exp (-(r.t (κ + j) - r.t κ) / 2) * (h - 1 / 8) +
                1 / 250) * H)) := by
  obtain ⟨H₀, hH₀, hdir⟩ := pathEst_dir gp hgp aH D hD
  refine ⟨H₀, hH₀, fun η H hη hη1 hH => ?_⟩
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨c, γ₀, hc, hγ₀, AF0, hdir⟩ := hdir η H hη hη1 hH
  refine ⟨c, γ₀, hc, hγ₀, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hdir⟩ := hdir AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ hRH hγ hstop halive
  obtain ⟨hdt, hdir⟩ := hdir l n Ωs P r Ng τ hRH hγ hstop halive
  refine ⟨hdt, fun md S hS κ => ?_⟩
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  -- the orthonormal family of the start state
  have hSm : ∀ i : Fin md, Measurable[gridPast (r.k₀ + κ)] fun ω x => S ω x i := fun i => by
    have h1 : Measurable[gridPast (r.k₀ + κ)] S :=
      hS.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
    exact Measurable.of_eval fun x => h1.eval_matrix
  have hform : ∀ u w : GridSpace (Site l) n Ωs → Site l → ℝ,
      Measurable[gridPast (r.k₀ + κ)] u → Measurable[gridPast (r.k₀ + κ)] w →
      Measurable[gridPast (r.k₀ + κ)] fun ω => pathEst_form (r.dat ω κ) (u ω) (w ω) := by
    intro u w hu hw
    have e : (fun ω => pathEst_form (r.dat ω κ) (u ω) (w ω)) = fun ω =>
        (Rq (r.dat ω κ) (realVec (u ω + w ω)) - Rq (r.dat ω κ) (realVec (u ω - w ω))) / 4 := by
      funext ω
      have h1 := pathEst_Rq_comb (r.dat ω κ) 1 1 (u ω) (w ω)
      have h2 := pathEst_Rq_comb (r.dat ω κ) 1 (-1) (u ω) (w ω)
      simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2
      rw [h1, h2]
      ring
    rw [e]
    have h1 := (pathEst_meas gp aH D r hRH (le_refl κ) (v := fun ω => u ω + w ω)
      (by
        let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
        exact hu.add hw)).1
    have h2 := (pathEst_meas gp aH D r hRH (le_refl κ) (v := fun ω => u ω - w ω)
      (by
        let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
        exact hu.sub hw)).1
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
    exact (h1.sub h2).div_const 4
  obtain ⟨u, hum, hu⟩ := @pathEst_gs _ (gridPast (r.k₀ + κ)) (Site l) _
    (fun ω => pathEst_form (r.dat ω κ)) (fun ω => pathEst_form_symm _)
    (fun ω v => by rw [pathEst_form_self]; exact dynGenR_Rq_nonneg _ _) hform md
    (fun i ω x => S ω x i) hSm
  -- the directions of the net
  obtain ⟨N, hNc, hN⟩ := pathEst_net md
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin md) → GridSpace (Site l) n Ωs → Site l → ℝ,
      v = fun e ω => ∑ i, e i • u i ω := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin md) → GridSpace (Site l) n Ωs → ℝ,
      q = fun e ω => (1 + ∑ x, v e ω x ^ 2)⁻¹ := ⟨_, rfl⟩
  have hsum0 : ∀ e ω, 0 ≤ ∑ x, v e ω x ^ 2 := fun e ω =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : ∀ e ω, 0 < q e ω := fun e ω => by
    rw [hq]; exact inv_pos.2 (by linarith [hsum0 e ω])
  have hvm : ∀ e, Measurable[gridPast (r.k₀ + κ)] (v e) := fun e => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
    rw [hv]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.of_eval fun x => ((measurable_pi_apply x).comp (hum i)).const_mul (e i)
  have hqvm : ∀ e, Measurable[gridPast (r.k₀ + κ)] fun ω => q e ω • v e ω := fun e => by
    have h1 := hvm e
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
    rw [hq]
    refine Measurable.of_eval fun x => Measurable.mul ?_ ((measurable_pi_apply x).comp h1)
    exact (measurable_const.add (Finset.measurable_sum _ fun x _ =>
      ((measurable_pi_apply x).comp h1).pow_const 2)).inv
  have hqv1 : ∀ e ω, ∑ x, (q e ω • v e ω) x ^ 2 ≤ 1 := fun e ω => by
    have e1 : ∑ x, (q e ω • v e ω) x ^ 2 = q e ω ^ 2 * ∑ x, v e ω x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    have h1 := hsum0 e ω
    rw [e1, hq]
    simp only
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have hbad := fun e => hdir κ (fun ω => q e ω • v e ω) (hqvm e) (hqv1 e)
  choose Bad hBadP hBad using hbad
  refine ⟨⋃ e ∈ N, Bad e, fun E hE => ?_, fun ω hω b h hb h8 h2 hK j hj hcut => ?_⟩
  · rw [Set.inter_iUnion₂]
    refine (measure_biUnion_finset_le N _).trans ((Finset.sum_le_sum fun e _ =>
      hBadP e E hE).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [sub_eq_add_neg, Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_right hNc
      (show 0 ≤ 4 * Real.exp (-(c / r.γ)) by positivity)
    linarith
  · simp only [Set.mem_iUnion, not_exists] at hω
    have hκ : κ < τ ω := by omega
    obtain ⟨-, hG0⟩ := halive ω κ hκ
    obtain ⟨-, hG1⟩ := halive ω (κ + j) hj
    obtain ⟨hdef, -⟩ := pathEst_definite (hRH.2.1.2 ω) hγ0 hG0.1
    obtain ⟨-, hmass⟩ := pathEst_definite (hRH.2.1.2 ω) hγ0 hG1.1
    obtain ⟨hu1, hu2, hu3, hu4⟩ := hu ω
    have hspan := hu4 fun w hw => hdef w (by rwa [pathEst_form_self] at hw)
    have hcoef : 0 ≤ 1 / 8 + Real.exp (-(r.t (κ + j) - r.t κ) / 2) * (h - 1 / 8) + 1 / 250 := by
      have := mul_nonneg (Real.exp_pos (-(r.t (κ + j) - r.t κ) / 2)).le
        (show 0 ≤ h - 1 / 8 by linarith)
      linarith
    -- the bounds in one direction of the net
    have hnet : ∀ e ∈ N,
        |Rq (r.dat ω (κ + j)) (realVec (v e ω)) - Rq (r.dat ω κ) (realVec (v e ω))| ≤
          η / 2 * Rq (r.dat ω κ) (realVec (v e ω)) ∧
        Fq (r.dat ω (κ + j)) (realVec (v e ω)) ≤
          (1 / 8 + Real.exp (-(r.t (κ + j) - r.t κ) / 2) * (h - 1 / 8) + 1 / 250) * H *
            Rq (r.dat ω (κ + j)) (realVec (v e ω)) ^ 2 := by
      intro e he
      have hq1 := hq0 e ω
      by_cases hz : v e ω = 0
      · have h0 := fun d : RespData l => pathEst_scale d 0 (v e ω)
        simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul] at h0
        rw [hz, (h0 _).1, (h0 _).1, (h0 _).2]
        simp
      have hRp : 0 < Rq (r.dat ω κ) (realVec (v e ω)) :=
        lt_of_le_of_ne (dynGenR_Rq_nonneg _ _) fun h0 => hz (hdef _ h0.symm)
      have hvS : v e ω ∈ Submodule.span ℝ (Set.range fun (i : Fin md) x => S ω x i) := by
        rw [hv]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu1 i)
      obtain ⟨θ, hθ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvS
      have hθ' : realVec (v e ω) = colVec (S ω) θ := by
        funext x
        rw [← hθ]
        simp [realVec, colVec, mulVec, dotProduct, Finset.sum_apply, mul_comm]
      have hF0 : Fq (r.dat ω κ) (realVec (v e ω)) ≤
          h * H * Rq (r.dat ω κ) (realVec (v e ω)) ^ 2 := by
        rw [hθ']; exact (hK θ).2
      have hinv : ∀ d : RespData l, Fq d (realVec (q e ω • v e ω)) /
          Rq d (realVec (q e ω • v e ω)) ^ 2 =
          Fq d (realVec (v e ω)) / Rq d (realVec (v e ω)) ^ 2 := fun d => by
        rw [(pathEst_scale d _ _).1, (pathEst_scale d _ _).2, mul_pow, ← pow_mul]
        exact mul_div_mul_left _ _ (by positivity)
      have hd := hBad e ω (hω e he) h h8 h2
        (by rw [(pathEst_scale _ _ _).1]; positivity)
        (by rw [hinv, div_le_iff₀ (by positivity)]; exact hF0) j hj hcut
      rw [hinv, (pathEst_scale _ _ _).1, (pathEst_scale _ _ _).1,
        mul_div_mul_left _ _ (by positivity)] at hd
      obtain ⟨d1, d2⟩ := hd
      have d3 : |Rq (r.dat ω (κ + j)) (realVec (v e ω)) - Rq (r.dat ω κ) (realVec (v e ω))| ≤
          η / 2 * Rq (r.dat ω κ) (realVec (v e ω)) := by
        have e1 : Rq (r.dat ω (κ + j)) (realVec (v e ω)) / Rq (r.dat ω κ) (realVec (v e ω)) - 1 =
            (Rq (r.dat ω (κ + j)) (realVec (v e ω)) - Rq (r.dat ω κ) (realVec (v e ω))) /
              Rq (r.dat ω κ) (realVec (v e ω)) := by field_simp
        rwa [e1, abs_div, abs_of_pos hRp, div_le_iff₀ hRp] at d1
      refine ⟨d3, ?_⟩
      have h6 : 0 < Rq (r.dat ω (κ + j)) (realVec (v e ω)) := by
        have h7 := (abs_le.1 d3).1
        have h8 : η / 2 * Rq (r.dat ω κ) (realVec (v e ω)) ≤
            1 / 2 * Rq (r.dat ω κ) (realVec (v e ω)) :=
          mul_le_mul_of_nonneg_right (by linarith) hRp.le
        linarith
      rwa [div_le_iff₀ (by positivity)] at d2
    intro θ
    have hmem : S ω *ᵥ θ ∈ Submodule.span ℝ (Set.range fun j => u j ω) := by
      have e1 : S ω *ᵥ θ = ∑ i, θ i • fun x => S ω x i := by
        funext x
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [e1]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hspan i)
    obtain ⟨k1, k2⟩ := pathEst_span N hN (r.dat ω κ) (r.dat ω (κ + j)) hmass (fun i => u i ω)
      hu2 hu3 hη.le hη1 (mul_nonneg hcoef hH0)
      (fun e he => by have := (hnet e he).1; rw [hv] at this; exact this)
      (fun e he => by have := (hnet e he).2; rw [hv] at this; exact this) _ hmem
    refine ⟨?_, k2⟩
    have k3 := mul_le_mul_of_nonneg_left (hK θ).1 (show 0 ≤ 1 - η by linarith)
    rw [mul_assoc]
    exact k3.trans k1

end Piece

/-! ### The leg -/

/-- (10.3)–(10.5) on one leg: from the kept bounds with floor `b` and coefficient `H/2`, outside
probability `C(1 + g)exp(Cm − cK)` given the past of the start, floor `(b/2)e^{−εa}` and
coefficient `H` at every reached node of elapsed time `a`, and coefficient `2H/5` for `a ≥ 1`. The
clock is `γ = 1/K`. -/
def PathEstStmt : Prop :=
  ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac →
  ∀ aH D : ℝ, 0 < D → ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ ε H : ℝ, 0 < ε → ε < 1 / 40 → H₀ ≤ H →
  ∃ Ce ce γ₀ : ℝ, 1 ≤ Ce ∧ 0 < ce ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ),
  RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ → r.IsStop τ → r.AliveBefore τ →
  ∀ (md : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ) (b : ℝ)
    (A : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast r.k₀] S → 0 < b →
  (∀ ω ∈ A, KeptBound (r.dat ω 0) (S ω) b (H / 2)) →
  ∀ g : ℝ, 0 ≤ g → (∀ ω j, j < τ ω → r.t j - r.t 0 ≤ g) →
  JointFailureBound (gridMeasure P) (gridPast r.k₀)
    (A ∩ {ω | ∃ j < τ ω, let a := r.t j - r.t 0
      ¬ (KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(ε * a))) H ∧
        (1 ≤ a → KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(ε * a))) (2 * H / 5)))})
    (Ce * (1 + g) * Real.exp (Ce * md - ce / r.γ))

/-- `e^{−0.495} ≤ 0.62`. -/
private theorem pathEst_exp_half {x : ℝ} (hx : 0.99 ≤ x) : Real.exp (-x / 2) ≤ 0.62 := by
  have h1 : Real.exp (-x / 2) ≤ Real.exp (-0.495) := Real.exp_le_exp.2 (by linarith)
  refine h1.trans ?_
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.495 by norm_num)
  rw [Real.exp_neg]
  refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ h2)
  norm_num

/-- The path estimates on one leg, §25.5. -/
theorem path_est : PathEstStmt := by
  intro gp hgp aH D hD
  obtain ⟨H₀, hH₀, hpc⟩ := pathEst_piece gp hgp aH D hD
  refine ⟨H₀, hH₀, fun ε H hε hε1 hH => ?_⟩
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨c, γ₀, hc, hγ₀, AF0, hpc⟩ := hpc (ε / 20) H (by positivity) (by linarith) hH
  refine ⟨8, c, γ₀, by norm_num, hc, hγ₀, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hpc⟩ := hpc AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ hRH hγ hstop halive md S b A hS hb hstart g hg hlen
  obtain ⟨hdt, hpc⟩ := hpc l n Ωs P r Ng τ hRH hγ hstop halive
  -- the starts of the unit pieces
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, κ = fun i : ℕ => sInf {j : ℕ | (i : ℝ) ≤ r.t j - r.t 0} := ⟨_, rfl⟩
  have htm : Monotone r.t := fun i j h => pathEst_time_mono r.g (Nat.add_le_add_left h _)
  choose Bad hBadP hBad using fun i => hpc md S hS (κ i)
  intro E hE
  have hsub : E ∩ (A ∩ {ω | ∃ j < τ ω, let a := r.t j - r.t 0
      ¬ (KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(ε * a))) H ∧
        (1 ≤ a → KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(ε * a))) (2 * H / 5)))}) ⊆
      ⋃ i ∈ Finset.range (⌊g⌋₊ + 1), E ∩ Bad i := by
    rintro ω ⟨hωE, hωA, j, hj, hbad⟩
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, Set.mem_inter_iff, not_and] at hnot
    refine hbad ?_
    clear hbad
    obtain ⟨a, ha⟩ : ∃ a, a = r.t j - r.t 0 := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; exact sub_nonneg.2 (htm (Nat.zero_le j))
    have hag : a ≤ g := ha ▸ hlen ω j hj
    have hgood : ∀ i, i ≤ ⌊a⌋₊ → ω ∉ Bad i := fun i hi =>
      hnot i (Finset.mem_range.2 (Nat.lt_succ_of_le (hi.trans (Nat.floor_le_floor hag)))) hωE
    have hκj : ∀ i, i ≤ ⌊a⌋₊ → κ i ≤ j ∧ (i : ℝ) ≤ r.t (κ i) - r.t 0 ∧
        ∀ k < κ i, r.t k - r.t 0 < i := by
      intro i hi
      have hmem : j ∈ {j : ℕ | (i : ℝ) ≤ r.t j - r.t 0} := by
        rw [Set.mem_ofPred_eq, ← ha]
        exact (Nat.cast_le.2 hi).trans (Nat.floor_le ha0)
      rw [hκ]
      exact ⟨Nat.sInf_le hmem, Nat.sInf_mem (s := {j : ℕ | (i : ℝ) ≤ r.t j - r.t 0}) ⟨j, hmem⟩,
        fun k hk => not_le.1 (Nat.notMem_of_lt_sInf hk)⟩
    have hx : Real.exp (-(ε / 10)) ≤ 1 - ε / 20 := by
      have h1 := Real.add_one_le_exp (ε / 10)
      rw [Real.exp_neg]
      refine inv_le_of_inv_le₀ (by linarith) (le_trans ?_ h1)
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    -- the kept bounds at the starts
    have hind : ∀ i, i ≤ ⌊a⌋₊ → KeptBound (r.dat ω (κ i)) (S ω)
        (b * Real.exp (-(ε / 10) * i)) ((if i = 0 then 1 / 2 else 0.37) * H) := by
      intro i
      induction i with
      | zero =>
        intro _
        have h0 : κ 0 = 0 := by
          rw [hκ]
          refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
          rw [Set.mem_ofPred_eq, sub_self, Nat.cast_zero]
        rw [h0]
        refine pathEst_kept_mono (by simp) (le_of_eq ?_) (hstart ω hωA)
        rw [ite_eq_left rfl]
        ring
      | succ i ih =>
        intro hi
        have hK := ih (by omega)
        obtain ⟨k1, k2, k3⟩ := hκj i (by omega)
        obtain ⟨k4, k5, k6⟩ := hκj (i + 1) hi
        push_cast at k5 k6
        have hle : κ i ≤ κ (i + 1) := by
          by_contra hlt
          have := k3 _ (not_le.1 hlt)
          linarith
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have h8 : (1 : ℝ) / 8 ≤ if i = 0 then 1 / 2 else 0.37 := by split_ifs <;> norm_num
        have h2 : (if i = 0 then (1 : ℝ) / 2 else 0.37) ≤ 1 / 2 := by split_ifs <;> norm_num
        have hs := hBad i ω (hgood i (by omega)) _ _ (by positivity) h8 h2 hK d
          (by omega) (fun k hk => by
            have := k6 (κ i + k) (by omega)
            linarith)
        rw [← hd] at hs
        refine pathEst_kept_mono ?_ ?_ hs
        · push_cast
          have e : b * Real.exp (-(ε / 10) * (i + 1)) =
              Real.exp (-(ε / 10)) * (b * Real.exp (-(ε / 10) * i)) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_right hx (by positivity)
        · -- the elapsed time is at least `0.99`
          have hstep : r.t (κ i) - r.t 0 ≤ i + 1 / 100 := by
            rcases Nat.eq_zero_or_pos (κ i) with h0 | h0
            · rw [h0, sub_self]; positivity
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
              have h3 := k3 m (by omega)
              have h4 := (hdt m).2
              rw [hm]
              change r.t (m + 1) - r.t 0 ≤ _
              linarith
          have hex := pathEst_exp_half (x := r.t (κ (i + 1)) - r.t (κ i)) (by linarith)
          rw [ite_eq_right (Nat.succ_ne_zero i), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hH0
          have h3 := mul_le_mul hex (sub_le_sub_right h2 (1 / 8)) (by linarith)
            (by norm_num)
          linarith
    -- the piece of the node `j`
    obtain ⟨k1, k2, -⟩ := hκj ⌊a⌋₊ le_rfl
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le k1
    have hI := Nat.lt_floor_add_one a
    have hIa := Nat.floor_le ha0
    have h8 : (1 : ℝ) / 8 ≤ if ⌊a⌋₊ = 0 then 1 / 2 else 0.37 := by split_ifs <;> norm_num
    have h2 : (if ⌊a⌋₊ = 0 then (1 : ℝ) / 2 else 0.37) ≤ 1 / 2 := by split_ifs <;> norm_num
    have hs := hBad ⌊a⌋₊ ω (hgood _ le_rfl) _ _ (by positivity) h8 h2 (hind _ le_rfl) d
      (by omega) (fun k hk => by
        have h3 := htm (show κ ⌊a⌋₊ + k ≤ j by omega)
        linarith)
    rw [← hd] at hs
    have hfl : b / 2 * Real.exp (-(ε * a)) ≤
        (1 - ε / 20) * (b * Real.exp (-(ε / 10) * ⌊a⌋₊)) := by
      have h3 : Real.exp (-(ε * a)) ≤ Real.exp (-(ε / 10) * ⌊a⌋₊) := by
        refine Real.exp_le_exp.2 ?_
        have h4 := mul_le_mul_of_nonneg_left hIa hε.le
        have h5 := mul_nonneg hε.le ha0
        linarith
      have h4 : 1 / 2 * (b * Real.exp (-(ε / 10) * ⌊a⌋₊)) ≤
          (1 - ε / 20) * (b * Real.exp (-(ε / 10) * ⌊a⌋₊)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ b / 2 by positivity)
      linarith
    have hE1 : Real.exp (-(r.t j - r.t (κ ⌊a⌋₊)) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := htm k1
      linarith)
    have hE2 := mul_le_mul_of_nonneg_right hE1
      (show 0 ≤ (if ⌊a⌋₊ = 0 then (1 : ℝ) / 2 else 0.37) - 1 / 8 by linarith)
    rw [← ha]
    refine ⟨pathEst_kept_mono hfl ?_ hs, fun ha1 => pathEst_kept_mono hfl ?_ hs⟩
    · have h3 : 1.02 * (1 / 8 + Real.exp (-(r.t j - r.t (κ ⌊a⌋₊)) / 2) *
          ((if ⌊a⌋₊ = 0 then (1 : ℝ) / 2 else 0.37) - 1 / 8) + 1 / 250) ≤ 1 := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hH0
      linarith
    · have h0 : ⌊a⌋₊ ≠ 0 := (Nat.floor_pos.2 ha1).ne'
      rw [ite_eq_right h0] at hE2 ⊢
      have h3 : 1.02 * (1 / 8 + Real.exp (-(r.t j - r.t (κ ⌊a⌋₊)) / 2) *
          ((0.37 : ℝ) - 1 / 8) + 1 / 250) ≤ 2 / 5 := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hH0
      linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i _ => hBadP i E hE).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : ((⌊g⌋₊ + 1 : ℕ) : ℝ) ≤ 1 + g := by
    push_cast
    linarith [Nat.floor_le hg]
  have h2 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ 4 * Real.exp (8 * md - c / r.γ) by positivity)
  have h3 : 0 ≤ (1 + g) * Real.exp (8 * md - c / r.γ) := by positivity
  linarith

end Anderson2D.RLists
