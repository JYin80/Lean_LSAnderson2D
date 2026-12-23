module

public import Anderson2D.Legs.PathEst

/-!
# The loss along one leg

(25.8) [low:A:8] for a real space.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif

noncomputable section

namespace Anderson2D.RLists

/-! ### Compensated sums under a past event -/

section Compensated

/-- `e^y ≤ 1 + y + (y²/2)(1 + |y|)` for `|y| ≤ 1`. -/
private theorem loss_exp {y : ℝ} (hy : |y| ≤ 1) :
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
private theorem loss_mgf [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ}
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
    refine (loss_exp (h.trans (by linarith))).trans ?_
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
private theorem loss_cond [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E : Set Ω}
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
private theorem loss_freedman [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ)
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
    rw [hν]; exact loss_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi j)
  have hS : ∀ j, ν[fun ω => ξ j ω ^ 2 | 𝓕 j] =ᵐ[ν] μ[fun ω => ξ j ω ^ 2 | 𝓕 j] := fun j => by
    rw [hν]; exact loss_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi2 j)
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
    refine loss_mgf (𝓕.le j) ((hiν j).sub hDi).aestronglyMeasurable (hc j) ?_ ?_ ?_ t ht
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

/-! ### Exponential moments over consecutive pieces -/

section Moments

/-- `e^y ≤ 1 + y e^y`. -/
private theorem loss_exp_le (y : ℝ) : Real.exp y ≤ 1 + y * Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- The layers of a Gaussian tail against `y e^{y²/2}` have a sum bounded by a constant. -/
private theorem loss_series (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * Real.exp (((k : ℝ) + 1) ^ 2 / 2) *
      (2 * Real.exp (-(k : ℝ) ^ 2)) ≤ 256 := by
  have hq : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [Real.exp_neg]
    refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ h)
    norm_num
  have h3 : Real.exp (5 / 2) ≤ 21 := by
    refine (Real.exp_le_exp.2 (show (5 / 2 : ℝ) ≤ 3 by norm_num)).trans ?_
    have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans ?_
    norm_num
  have hterm : ∀ k : ℕ, ((k : ℝ) + 1) * Real.exp (((k : ℝ) + 1) ^ 2 / 2) *
      (2 * Real.exp (-(k : ℝ) ^ 2)) ≤ 84 * Real.exp (-(1 / 2)) ^ k := by
    intro k
    have h1 : (k : ℝ) + 1 ≤ 2 * Real.exp (k / 2) := by
      have := Real.add_one_le_exp ((k : ℝ) / 2)
      linarith
    have h2 : Real.exp (((k : ℝ) + 1) ^ 2 / 2) * Real.exp (-(k : ℝ) ^ 2) ≤
        Real.exp (5 / 2) * Real.exp (-k) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
    have h4 : Real.exp (-(1 / 2)) ^ k = Real.exp (k / 2) * Real.exp (-k) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    calc ((k : ℝ) + 1) * Real.exp (((k : ℝ) + 1) ^ 2 / 2) * (2 * Real.exp (-(k : ℝ) ^ 2))
        = 2 * ((k : ℝ) + 1) * (Real.exp (((k : ℝ) + 1) ^ 2 / 2) * Real.exp (-(k : ℝ) ^ 2)) := by
          ring
      _ ≤ 2 * (2 * Real.exp (k / 2)) * (Real.exp (5 / 2) * Real.exp (-k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
            (by positivity)
      _ = 4 * Real.exp (5 / 2) * Real.exp (-(1 / 2)) ^ k := by rw [h4]; ring
      _ ≤ 84 * Real.exp (-(1 / 2)) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hgeo : ∑ k ∈ Finset.range K, Real.exp (-(1 / 2)) ^ k ≤ 3 := by
    have h1 := geom_sum_mul (Real.exp (-(1 / 2))) K
    have h2 : 0 ≤ Real.exp (-(1 / 2)) ^ K := by positivity
    have h5 : 0 ≤ ∑ k ∈ Finset.range K, Real.exp (-(1 / 2)) ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h6 := mul_le_mul_of_nonneg_left
      (show 1 / 3 ≤ 1 - Real.exp (-(1 / 2)) by linarith) h5
    linarith
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum]
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The exponential moment over an event of a bounded variable with a Gaussian tail of width `s`
above the level `μ₀ ≥ 3s`. -/
private theorem loss_tail_mgf {E : Set Ω} {Z : Ω → ℝ} (hZ : Measurable Z) {x₀ μ₀ s t : ℝ}
    (hZx : ∀ ω, Z ω ≤ x₀) (hs : 0 < s) (hμ : 3 * s ≤ μ₀) (ht : 0 ≤ t)
    (htail : ∀ k : ℕ, μ (E ∩ {ω | μ₀ + k * s ≤ Z ω}) ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) ^ 2)) * μ E) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * Z ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (87 * t * μ₀ + t ^ 2 * s ^ 2 / 2)) * μ E := by
  obtain ⟨K, hK⟩ : ∃ K, K = ⌊x₀ / s⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (t * μ₀) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = A * (t * s) * Real.exp (t ^ 2 * s ^ 2 / 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ (Real.exp_pos _).le
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg hA0 (by positivity)) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k : ℕ =>
    B * (((k : ℝ) + 1) * Real.exp (((k : ℝ) + 1) ^ 2 / 2)) := ⟨_, rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; exact mul_nonneg hB0 (by positivity)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set Ω, S = fun k : ℕ => {ω | μ₀ + k * s ≤ Z ω} := ⟨_, rfl⟩
  have hSm : ∀ k, MeasurableSet (S k) := fun k => by
    rw [hS]; exact measurableSet_le measurable_const hZ
  have hind0 : ∀ ω k, 0 ≤ (S k).indicator (fun _ => c k) ω := fun ω k =>
    Set.indicator_nonneg (fun _ _ => hc0 k) _
  have hpt : ∀ ω, Real.exp (t * Z ω) ≤
      A + ∑ k ∈ Finset.range K, (S k).indicator (fun _ => c k) ω := by
    intro ω
    rcases le_or_gt (Z ω) μ₀ with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hind0 ω k))
      rw [hA]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ht)
    obtain ⟨y, hy⟩ : ∃ y, y = (Z ω - μ₀) / s := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith) hs.le
    have hZy : Z ω = μ₀ + y * s := by rw [hy]; field_simp; ring
    have hk : ⌊y⌋₊ < K := by
      rw [hK]
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      rw [hy]
      exact div_le_div_of_nonneg_right (by linarith [hZx ω]) hs.le
    have h1 : c ⌊y⌋₊ ≤ ∑ k ∈ Finset.range K, (S k).indicator (fun _ => c k) ω := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun k => (S k).indicator (fun _ => c k) ω) (fun k _ => hind0 ω k)
        (Finset.mem_range.2 hk))
      rw [Set.indicator_of_mem]
      rw [hS, Set.mem_ofPred_eq, hZy]
      have := mul_le_mul_of_nonneg_right (Nat.floor_le hy0) hs.le
      linarith
    have h2 : B * (y * Real.exp (y ^ 2 / 2)) ≤ c ⌊y⌋₊ := by
      rw [hc]
      refine mul_le_mul_of_nonneg_left ?_ hB0
      have h3 := (Nat.lt_floor_add_one y).le
      exact mul_le_mul h3 (Real.exp_le_exp.2
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hy0 h3 2) zero_le_two))
        (Real.exp_pos _).le (by positivity)
    have h4 : Real.exp (t * s * y) ≤
        1 + t * s * Real.exp (t ^ 2 * s ^ 2 / 2) * (y * Real.exp (y ^ 2 / 2)) := by
      refine (loss_exp_le _).trans (add_le_add le_rfl ?_)
      have h5 : Real.exp (t * s * y) ≤
          Real.exp (t ^ 2 * s ^ 2 / 2) * Real.exp (y ^ 2 / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t * s - y)])
      have h6 := mul_le_mul_of_nonneg_left h5
        (show 0 ≤ t * s * y from mul_nonneg (mul_nonneg ht hs.le) hy0)
      refine h6.trans_eq ?_
      ring
    have e : Real.exp (t * Z ω) = A * Real.exp (t * s * y) := by
      rw [hA, ← Real.exp_add, hZy]
      congr 1
      ring
    have h7 := mul_le_mul_of_nonneg_left h4 hA0
    have e2 : A * (1 + t * s * Real.exp (t ^ 2 * s ^ 2 / 2) * (y * Real.exp (y ^ 2 / 2))) =
        A + B * (y * Real.exp (y ^ 2 / 2)) := by rw [hB]; ring
    rw [e]
    linarith
  have hint : ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * Z ω)) ∂μ ≤
      ENNReal.ofReal A * μ E + ∑ k ∈ Finset.range K, ENNReal.ofReal (c k) * μ (E ∩ S k) := by
    calc ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * Z ω)) ∂μ
        ≤ ∫⁻ ω in E, (ENNReal.ofReal A +
            ∑ k ∈ Finset.range K, (S k).indicator (fun _ => ENNReal.ofReal (c k)) ω) ∂μ := by
          refine lintegral_mono fun ω => ?_
          refine (ENNReal.ofReal_le_ofReal (hpt ω)).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add hA0 (Finset.sum_nonneg fun k _ => hind0 ω k),
            ENNReal.ofReal_sum_of_nonneg fun k _ => hind0 ω k]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases h : ω ∈ S k
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal A * μ E + ∑ k ∈ Finset.range K, ENNReal.ofReal (c k) * μ (E ∩ S k) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_finsetSum _ fun k _ => measurable_const.indicator (hSm k)]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_indicator_const (hSm k), Measure.restrict_apply (hSm k), Set.inter_comm]
  have hsum : ∑ k ∈ Finset.range K, ENNReal.ofReal (c k) * μ (E ∩ S k) ≤
      ENNReal.ofReal (B * 256) * μ E := by
    calc ∑ k ∈ Finset.range K, ENNReal.ofReal (c k) * μ (E ∩ S k)
        ≤ ∑ k ∈ Finset.range K,
            ENNReal.ofReal (c k * (2 * Real.exp (-(k : ℝ) ^ 2))) * μ E := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [ENNReal.ofReal_mul (hc0 k), mul_assoc, hS]
          exact mul_le_mul_right (htail k) _
      _ = ENNReal.ofReal (∑ k ∈ Finset.range K, c k * (2 * Real.exp (-(k : ℝ) ^ 2))) * μ E := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg (hc0 k) (by positivity)]
      _ ≤ ENNReal.ofReal (B * 256) * μ E := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have h := mul_le_mul_of_nonneg_left (loss_series K) hB0
          rw [Finset.mul_sum] at h
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
          rw [hc]
          ring
  refine hint.trans ((add_le_add le_rfl hsum).trans ?_)
  rw [← add_mul, ← ENNReal.ofReal_add hA0 (mul_nonneg hB0 (by norm_num))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : 1 ≤ Real.exp (t ^ 2 * s ^ 2 / 2) := Real.one_le_exp (by positivity)
  have h2 : A + B * 256 ≤ A * Real.exp (t ^ 2 * s ^ 2 / 2) * (1 + 256 * (t * s)) := by
    have h3 := mul_le_mul_of_nonneg_left h1 hA0
    have e : A * Real.exp (t ^ 2 * s ^ 2 / 2) * (1 + 256 * (t * s)) =
        A * Real.exp (t ^ 2 * s ^ 2 / 2) + B * 256 := by rw [hB]; ring
    linarith
  have h3 : 1 + 256 * (t * s) ≤ Real.exp (256 * (t * s)) := by
    linarith [Real.add_one_le_exp (256 * (t * s))]
  refine h2.trans ((mul_le_mul_of_nonneg_left h3
    (mul_nonneg hA0 (Real.exp_pos _).le)).trans ?_)
  rw [hA, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 := mul_le_mul_of_nonneg_left (show 256 * s ≤ 86 * μ₀ by linarith) ht
  linarith

/-- Conditional exponential moments of consecutive pieces multiply over an event of the first
past. -/
private theorem loss_iter {F : ℕ → MeasurableSpace Ω} (hF : ∀ i, F i ≤ mΩ) (hFm : Monotone F)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable[F (i + 1)] (Z i)) (t ρ : ℝ)
    (h : ∀ i E, MeasurableSet[F i] E → ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * Z i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ρ) * μ E)
    {E : Set Ω} (hE : MeasurableSet[F 0] E) (n : ℕ) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * ∑ i ∈ Finset.range n, Z i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (n * ρ)) * μ E := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨G, hG⟩ : ∃ G : Ω → ENNReal, G = fun ω =>
      ENNReal.ofReal (Real.exp (t * ∑ i ∈ Finset.range n, Z i ω)) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H : Ω → ENNReal, H = fun ω => ENNReal.ofReal (Real.exp (t * Z n ω)) :=
      ⟨_, rfl⟩
    have hGm : Measurable[F n] G := by
      have h1 : Measurable[F n] fun ω => ∑ i ∈ Finset.range n, Z i ω :=
        Finset.measurable_sum _ fun i hi => (hZ i).mono (hFm (Finset.mem_range.1 hi)) le_rfl
      rw [hG]
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (h1.const_mul t))
    have hHm : Measurable H := by
      rw [hH]
      exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (((hZ n).mono (hF _) le_rfl).const_mul t))
    have hEn : MeasurableSet[F n] E := hFm (Nat.zero_le n) _ hE
    have hGE : Measurable[F n] (E.indicator G) := hGm.indicator hEn
    have hle : (μ.withDensity H).trim (hF n) ≤ ENNReal.ofReal (Real.exp ρ) • μ.trim (hF n) := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [trim_measurableSet_eq (hF n) hs, smul_apply, smul_eq_mul,
        trim_measurableSet_eq (hF n) hs, withDensity_apply _ (hF n _ hs), hH]
      exact h n s hs
    have e : ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * ∑ i ∈ Finset.range (n + 1), Z i ω)) ∂μ =
        ∫⁻ ω, (H * E.indicator G) ω ∂μ := by
      rw [← lintegral_indicator (hF n _ hEn)]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, Pi.mul_apply, Set.indicator_of_mem hω, hG, hH]
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ]
        congr 2
        ring
      · rw [Set.indicator_of_notMem hω, Pi.mul_apply, Set.indicator_of_notMem hω, mul_zero]
    rw [e, ← lintegral_withDensity_eq_lintegral_mul μ hHm (hGE.mono (hF n) le_rfl),
      ← lintegral_trim (hF n) hGE]
    refine (lintegral_mono' hle le_rfl).trans ?_
    rw [lintegral_smul_measure, lintegral_trim (hF n) hGE, lintegral_indicator (hF n _ hEn),
      smul_eq_mul, hG]
    refine (mul_le_mul_right ih _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    push_cast
    ring

/-- Markov's inequality for an exponential over an event. -/
private theorem loss_markov {E : Set Ω} {Y : Ω → ℝ} (hY : Measurable Y) {a u : ℝ}
    (h : ∫⁻ ω in E, ENNReal.ofReal (Real.exp (Y ω)) ∂μ ≤ ENNReal.ofReal (Real.exp a) * μ E) :
    μ (E ∩ {ω | u + a ≤ Y ω}) ≤ ENNReal.ofReal (Real.exp (-u)) * μ E := by
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (Y ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hY)
  have h1 := mul_meas_ge_le_lintegral (μ := μ.restrict E) hm
    (ENNReal.ofReal (Real.exp (u + a)))
  have hs : {ω | u + a ≤ Y ω} =
      {ω | ENNReal.ofReal (Real.exp (u + a)) ≤ ENNReal.ofReal (Real.exp (Y ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      Real.exp_le_exp]
  have hSm : MeasurableSet {ω | u + a ≤ Y ω} := measurableSet_le measurable_const hY
  rw [Set.inter_comm, ← Measure.restrict_apply hSm, hs]
  have h2 := h1.trans h
  have e : ENNReal.ofReal (Real.exp a) =
      ENNReal.ofReal (Real.exp (u + a)) * ENNReal.ofReal (Real.exp (-u)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [e, mul_assoc] at h2
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 h2

end Moments

/-! ### From a net to the sphere -/

section Net

/-- A homogeneous continuous function whose bound `s` improves to `A + θs` on the unit ball is at
most `A/(1 − θ)` there. -/
private theorem loss_sup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
private theorem loss_net (m : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin m)),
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

variable {m : ℕ}

/-- A quadratic form on `ℝ^m` with `|q(e)| ≤ a|e|²` on the net has `|q(x)| ≤ 1.01a|x|²`. -/
private theorem loss_quad (N : Finset (EuclideanSpace ℝ (Fin m)))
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
  refine (loss_sup q hq 2 two_ne_zero hom (a * (901 / 900) ^ 2) (1 / 400) (by norm_num)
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

end Net

/-! ### Measurable orthonormal families -/

section Frame

/-- Gram–Schmidt for a measurable family of semidefinite forms: the output vectors are measurable,
lie in the span of the inputs, are pairwise orthogonal and are zero or of norm one; where the form
is definite they span the inputs. -/
private theorem loss_gs {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Finite ι]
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
private theorem loss_form_symm (d : RespData l) (u w : Site l → ℝ) :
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
private theorem loss_form_self (d : RespData l) (u : Site l → ℝ) :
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
private theorem loss_Rq_comb (d : RespData l) (s t : ℝ) (u w : Site l → ℝ) :
    Rq d (realVec (s • u + t • w)) = s ^ 2 * Rq d (realVec u) + 2 * s * t * pathEst_form d u w +
      t ^ 2 * Rq d (realVec w) := by
  rw [← loss_form_self, ← loss_form_self, ← loss_form_self]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [loss_form_symm d w u]
  ring

/-- `R(tu) = t²R(u)` and `F(tu) = t⁴F(u)`. -/
private theorem loss_scale (d : RespData l) (t : ℝ) (u : Site l → ℝ) :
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

/-- `R` and `F` are continuous in the real input. -/
private theorem loss_cont (d : RespData l) :
    Continuous (fun u : Site l → ℝ => Rq d (realVec u)) ∧
      Continuous fun u : Site l → ℝ => Fq d (realVec u) := by
  have h1 : Continuous fun u : Site l → ℝ => realVec u :=
    continuous_pi fun a => Complex.continuous_ofReal.comp (continuous_apply a)
  have h2 : ∀ a, Continuous fun u : Site l → ℝ => ((Rmat d * d.G) *ᵥ realVec u) a := fun a =>
    (continuous_apply a).comp (Continuous.matrix_mulVec continuous_const h1)
  exact ⟨continuous_finsetSum _ fun a _ => (h2 a).norm.pow 2,
    continuous_finsetSum _ fun a _ => ((h2 a).norm.pow 4).div_const _⟩

/-- On the root domain `R` is definite on real inputs and the masses are nonnegative. -/
private theorem loss_definite {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ}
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

/-! ### One step of the run -/

section Caps

/-- The mean value bound of a joint cap. -/
private theorem loss_lip {l : ℕ} [NeZero l] (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ)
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
private theorem loss_time_mono {n : ℕ} (g : GridNodes n) : Monotone (gridTime g) :=
  fun _ _ hab => g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

open Classical in
/-- One step of the frozen run while alive and inside the guard moves the potential by at most
`√Δ·x`, and the clock by at most the mesh. -/
private theorem loss_move {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ0 : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hx : 0 ≤ r.x) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : r.g.mesh ≤ Δ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    ‖(r.st ω (j + 1)).2 - (r.st ω j).2‖ ≤ Real.sqrt Δ * r.x ∧
      0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ Δ := by
  have hmono : 0 ≤ r.t (j + 1) - r.t j :=
    sub_nonneg.2 (loss_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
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
private theorem loss_caps (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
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
  have hmv := fun ω j => loss_move r hγ0 hγ1 (by linarith) hΔ0 (hmesh.trans_eq hΔ.symm) ω j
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
      sub_nonneg.2 (loss_time_mono r.g (show r.k₀ + j ≤ r.k₀ + (j + 1) by omega))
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
    exact ⟨(loss_lip _ _ _ _ _ hcp.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans (hK _ hR0),
      (loss_lip _ _ _ _ _ hcp.2.1 _ _ (m1'.trans hδr) (m2'.trans hδr)).trans
        (hK _ (sq_nonneg _))⟩

end Caps

/-! ### One direction on a piece -/

section Direction

/-- A bounded factor of the past leaves the conditional expectation of a restricted variable. -/
private theorem loss_pull {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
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
private theorem loss_meas (gp : GuardPar) (aH D : ℝ) (r : Run l n Ωs) {Ng N0 AF : ℝ}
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
/-- One direction on a piece from node `κ`: the compensated sum of the increments of the relative
norm, stopped when the norm leaves `1 ± 1/1600`, has a Gaussian tail of width `√γ` over a piece of
duration at most `1.01`, and it controls the relative norm up to the drift. -/
private theorem loss_dir (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH D : ℝ) (hD : 0 < D) :
    ∃ C H₀ : ℝ, 1 ≤ C ∧ 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ CH γ₀ : ℝ, 1 ≤ CH ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ),
    RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ →
    (∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 / 100) ∧
    ∀ (κ : ℕ) (v : GridSpace (Site l) n Ωs → Site l → ℝ),
      Measurable[gridPast (r.k₀ + κ)] v → (∀ ω, ∑ x, v ω x ^ 2 ≤ 1) →
      ∃ M : ℕ → GridSpace (Site l) n Ωs → ℝ,
        (∀ m, Measurable[gridPast (r.k₀ + (κ + m))] (M m)) ∧
        (∀ L : ℕ, r.t (κ + L) - r.t κ ≤ 1.01 →
          ∀ E, MeasurableSet[gridPast (r.k₀ + κ)] E → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          gridMeasure P (E ∩ {ω | ∃ m ≤ L, x ≤ |M m ω|}) ≤
            ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / ((10 * CH + 8) * r.γ)))) *
              gridMeasure P E) ∧
        ∀ᵐ ω ∂gridMeasure P, ∀ h : ℕ, r.t (κ + h) - r.t κ ≤ 1.01 →
          0 < Rq (r.dat ω κ) (realVec (v ω)) →
          (∀ k ≤ h, (r.st ω (κ + k)).1 = true ∧
            (r.st ω (κ + k)).2 ∈ r.guard ω (r.k₀ + (κ + k)) ∧
            Fq (r.dat ω (κ + k)) (realVec (v ω)) ≤
              H * Rq (r.dat ω (κ + k)) (realVec (v ω)) ^ 2) →
          ∀ Z : ℝ, (∀ k ≤ h, |M k ω| ≤ Z) → Z + 2.02 * C * Real.sqrt r.γ ≤ 1 / 1600 →
          ∀ k ≤ h,
            |Rq (r.dat ω (κ + k)) (realVec (v ω)) / Rq (r.dat ω κ) (realVec (v ω)) - 1| ≤
              Z + 2.02 * C * Real.sqrt r.γ := by
  obtain ⟨C, H₀, hC, hH₀, hrel⟩ := rel_step gp hgp aH D hD
  refine ⟨C, H₀, hC, hH₀, fun H hH => ?_⟩
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨CH, γ₁, hCH, hγ₁, AF1, hrel⟩ := hrel H hH
  obtain ⟨AF2, hcap⟩ := loss_caps gp hgp aH D 2
  refine ⟨CH, γ₁, hCH, hγ₁, max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, hrel⟩ := hrel AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, hcap⟩ := hcap AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng hRH hγ
  have hRHm : ∀ N', N' ≤ max N1 N2 → RunHyps r gp aH Ng N' AF D := fun N' hN' => by
    obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := hRH
    exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN'.trans g4, g5⟩, h6, h7⟩
  obtain ⟨σ, hσ0, hσγ, hdt, hinc⟩ := hcap l n Ωs r Ng (hRHm _ (le_max_right _ _))
  refine ⟨hdt, fun κ v hv hv1 => ?_⟩
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = gridMeasure (ι := Site l) P := ⟨_, rfl⟩
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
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
  have htm : Monotone t := monotone_nat_of_le_succ fun i => sub_nonneg.1 (hdt' i).1
  have hR00 : ∀ i ω, 0 ≤ R i ω := fun i ω => by rw [hR]; exact dynGenR_Rq_nonneg _ _
  have hRm : ∀ i, Measurable[𝓕 i] (R i) := fun i => by
    rw [hR]; exact (loss_meas gp aH D r hRH (Nat.le_add_right κ i) hv).1
  have hFm : ∀ i, Measurable[𝓕 i] (F i) := fun i => by
    rw [hF]; exact (loss_meas gp aH D r hRH (Nat.le_add_right κ i) hv).2
  have hUm : ∀ i, Measurable[𝓕 i] (U i) := fun i => by
    rw [hU]; exact (hFm i).div ((hRm i).pow_const 2)
  have hstm : ∀ i, MeasurableSet[𝓕 i] {ω | (r.st ω (κ + i)).1 = true ∧
      (r.st ω (κ + i)).2 ∈ r.guard ω (r.k₀ + (κ + i))} := fun i => by
    obtain ⟨-, h1, -, -⟩ :=
      run_adapted gp aH D l n Ωs r Ng _ AF (fun _ _ => 1) (κ + i) hRH measurable_const
    exact h1
  -- the event of the one-step bounds
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (GridSpace (Site l) n Ωs), A = fun i =>
      {ω | (r.st ω (κ + i)).1 = true ∧ (r.st ω (κ + i)).2 ∈ r.guard ω (r.k₀ + (κ + i)) ∧
        0 < R i ω ∧ U i ω ≤ H} := ⟨_, rfl⟩
  have hAm : ∀ i, MeasurableSet[𝓕 i] (A i) := fun i => by
    have h2 : MeasurableSet[𝓕 i] {ω | 0 < R i ω} := (hRm i) measurableSet_Ioi
    have h3 : MeasurableSet[𝓕 i] {ω | U i ω ≤ H} := (hUm i) measurableSet_Iic
    have e : A i = {ω | (r.st ω (κ + i)).1 = true ∧
        (r.st ω (κ + i)).2 ∈ r.guard ω (r.k₀ + (κ + i))} ∩ ({ω | 0 < R i ω} ∩ {ω | U i ω ≤ H}) := by
      rw [hA]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
    rw [e]
    exact MeasurableSet.inter (hstm i) (MeasurableSet.inter h2 h3)
  -- one-step increments
  obtain ⟨X, hX⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → ℝ,
      X = fun i => (A i).indicator fun ω => R (i + 1) ω / R i ω - 1 := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X : ℕ → GridSpace (Site l) n Ωs → ℝ,
      X = fun i => (A i).indicator fun ω => (R (i + 1) ω / R i ω - 1) ^ 2 := ⟨_, rfl⟩
  have hincA : ∀ i, ∀ ω ∈ A i, |R (i + 1) ω / R i ω - 1| ≤ σ := by
    intro i ω hω
    rw [hA] at hω
    obtain ⟨-, h2, h3, -⟩ := hω
    have h5 := (hinc ω (κ + i) (realVec (v ω)) h2).1
    rw [hR] at h3 ⊢
    dsimp only at h3 ⊢
    rw [div_sub_one h3.ne', abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact h5
  have hind : ∀ (i : ℕ) (f : GridSpace (Site l) n Ωs → ℝ) (b : ℝ), 0 ≤ b →
      (∀ ω ∈ A i, |f ω| ≤ b) → ∀ ω, |(A i).indicator f ω| ≤ b := by
    intro i f b hb hf ω
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h]; exact hf ω h
    · rwa [Set.indicator_of_notMem h, abs_zero]
  have hXb : ∀ i ω, |X i ω| ≤ σ := fun i => by
    rw [hX]; exact hind i _ _ hσ0 fun ω h => hincA i ω h
  have hX2b : ∀ i ω, |X2 i ω| ≤ σ ^ 2 := fun i => by
    rw [hX2]
    exact hind i _ _ (sq_nonneg _) fun ω h => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hincA i ω h) 2
  have h𝓕s : ∀ i, 𝓕 i ≤ 𝓕 (i + 1) := fun i => 𝓕.mono (Nat.le_succ i)
  have hqm : ∀ i, Measurable[𝓕 (i + 1)] fun ω => R (i + 1) ω / R i ω - 1 := fun i =>
    ((hRm (i + 1)).div ((hRm i).mono (h𝓕s i) le_rfl)).sub_const 1
  have hXm : ∀ i, Measurable[𝓕 (i + 1)] (X i) := fun i => by
    rw [hX]; exact (hqm i).indicator (h𝓕s i _ (hAm i))
  have hX2m : ∀ i, Measurable[𝓕 (i + 1)] (X2 i) := fun i => by
    rw [hX2]; exact ((hqm i).pow_const 2).indicator (h𝓕s i _ (hAm i))
  have hae : ∀ {f : GridSpace (Site l) n Ωs → ℝ} {i : ℕ}, Measurable[𝓕 i] f →
      AEStronglyMeasurable f μ := fun hf => (hf.mono (𝓕.le _) le_rfl).aestronglyMeasurable
  have hone : ∀ i, ∀ᵐ ω ∂μ, ω ∈ A i →
      |μ[X i | 𝓕 i] ω| ≤ C * Real.sqrt r.γ * (t (i + 1) - t i) ∧
      μ[X2 i | 𝓕 i] ω ≤ CH * r.γ * (t (i + 1) - t i) := by
    intro i
    have h := hrel l n Ωs P r Ng v κ (κ + i) (hRHm _ (le_max_left _ _)) hγ
      (Nat.le_add_right κ i) hv hv1
    have h' : ∀ᵐ ω ∂μ, ω ∈ A i →
        |μ[X i | 𝓕 i] ω| ≤ C * Real.sqrt r.γ * (t (i + 1) - t i) ∧
        μ[X2 i | 𝓕 i] ω ≤ CH * r.γ * (t (i + 1) - t i) ∧
        μ[(A i).indicator fun ω => U (i + 1) ω - U i ω | 𝓕 i] ω ≤
          (-U i ω / 2 + H / 16) * (t (i + 1) - t i) ∧
        μ[(A i).indicator fun ω => (U (i + 1) ω - U i ω) ^ 2 | 𝓕 i] ω ≤
          CH * r.γ * (t (i + 1) - t i) := by
      rw [hμ, hX, hX2, hA, hU, hF, hR, ht]
      exact h
    exact h'.mono fun ω h hω => ⟨(h hω).1, (h hω).2.1⟩
  -- the stopped event
  obtain ⟨Gd, hGd⟩ : ∃ G : ℕ → Set (GridSpace (Site l) n Ωs), G = fun i =>
      {ω | ∀ k ≤ i, ((r.st ω (κ + k)).1 = true ∧
        (r.st ω (κ + k)).2 ∈ r.guard ω (r.k₀ + (κ + k))) ∧
        |R k ω / R 0 ω - 1| ≤ 1 / 1600 ∧ U k ω ≤ H} := ⟨_, rfl⟩
  have hGdm : ∀ i, MeasurableSet[𝓕 i] (Gd i) := by
    intro i
    have h1 : ∀ k, k ≤ i → MeasurableSet[𝓕 i] {ω | ((r.st ω (κ + k)).1 = true ∧
        (r.st ω (κ + k)).2 ∈ r.guard ω (r.k₀ + (κ + k))) ∧
        |R k ω / R 0 ω - 1| ≤ 1 / 1600 ∧ U k ω ≤ H} := by
      intro k hk
      refine 𝓕.mono hk _ ?_
      have g2 : Measurable[𝓕 k] fun ω => |R k ω / R 0 ω - 1| :=
        continuous_abs.measurable.comp
          (((hRm k).div ((hRm 0).mono (𝓕.mono (Nat.zero_le k)) le_rfl)).sub_const 1)
      have g3 : MeasurableSet[𝓕 k] {ω | |R k ω / R 0 ω - 1| ≤ 1 / 1600} := g2 measurableSet_Iic
      have g4 : MeasurableSet[𝓕 k] {ω | U k ω ≤ H} := (hUm k) measurableSet_Iic
      exact MeasurableSet.inter (hstm k) (MeasurableSet.inter g3 g4)
    have e : Gd i = ⋂ k ∈ Finset.range (i + 1), {ω | ((r.st ω (κ + k)).1 = true ∧
        (r.st ω (κ + k)).2 ∈ r.guard ω (r.k₀ + (κ + k))) ∧
        |R k ω / R 0 ω - 1| ≤ 1 / 1600 ∧ U k ω ≤ H} := by
      rw [hGd]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [e]
    exact Finset.measurableSet_biInter _ fun k hk =>
      h1 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hGA : ∀ i, Gd i ⊆ A i := by
    intro i ω hω
    rw [hGd] at hω
    obtain ⟨⟨h4, h5⟩, h2, h3⟩ := hω i le_rfl
    rw [hA]
    refine ⟨h4, h5, (hR00 i ω).lt_of_ne fun h0 => ?_, h3⟩
    rw [← h0, zero_div] at h2
    norm_num at h2
  obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → GridSpace (Site l) n Ωs → ℝ, χ = fun i =>
      (Gd i).indicator fun _ => 1 := ⟨_, rfl⟩
  have hχm : ∀ i, Measurable[𝓕 i] (χ i) := fun i => by
    rw [hχ]; exact measurable_const.indicator (hGdm i)
  have hχc : ∀ i ω, (χ i ω = 1 ∧ ω ∈ Gd i) ∨ χ i ω = 0 := fun i ω => by
    rw [hχ]
    by_cases h : ω ∈ Gd i
    · exact Or.inl ⟨Set.indicator_of_mem h _, h⟩
    · exact Or.inr (Set.indicator_of_notMem h _)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → GridSpace (Site l) n Ωs → ℝ,
      a = fun i ω => χ i ω * (R i ω / R 0 ω) := ⟨_, rfl⟩
  have ham : ∀ i, Measurable[𝓕 i] (a i) := fun i => by
    rw [ha]
    exact (hχm i).mul ((hRm i).div ((hRm 0).mono (𝓕.mono (Nat.zero_le i)) le_rfl))
  have hab : ∀ i ω, 0 ≤ a i ω ∧ a i ω ≤ 2 := fun i ω => by
    rw [ha]
    rcases hχc i ω with ⟨h1, h2⟩ | h
    · rw [hGd] at h2
      have h3 := abs_le.1 (h2 i le_rfl).2.1
      simp only [h1, one_mul]
      constructor <;> linarith [h3.1, h3.2]
    · simp [h]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → GridSpace (Site l) n Ωs → ℝ, ξ = fun i ω => a i ω * X i ω :=
    ⟨_, rfl⟩
  have hξm : ∀ i, Measurable[𝓕 (i + 1)] (ξ i) := fun i => by
    rw [hξ]; exact ((ham i).mono (h𝓕s i) le_rfl).mul (hXm i)
  have hξb : ∀ i ω, |ξ i ω| ≤ r.γ := fun i ω => by
    rw [hξ]
    simp only
    rw [abs_mul, abs_of_nonneg (hab i ω).1]
    have := mul_le_mul (hab i ω).2 (hXb i ω) (abs_nonneg _) zero_le_two
    linarith
  have pξ : ∀ i, μ[ξ i | 𝓕 i] =ᵐ[μ] fun ω => a i ω * μ[X i | 𝓕 i] ω := fun i =>
    loss_pull (𝓕.le i) (ham i) (C := 2)
      (fun ω => by rw [abs_of_nonneg (hab i ω).1]; exact (hab i ω).2) (hae (hXm i)) (hXb i)
      fun ω => by rw [hξ]
  have hsqi : ∀ (i : ℕ) (f : GridSpace (Site l) n Ωs → ℝ) ω,
      (A i).indicator f ω ^ 2 = (A i).indicator (fun ω => f ω ^ 2) ω := fun i f ω => by
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_pow two_ne_zero]
  have pξ2 : ∀ i, μ[fun ω => ξ i ω ^ 2 | 𝓕 i] =ᵐ[μ] fun ω => a i ω ^ 2 * μ[X2 i | 𝓕 i] ω :=
    fun i => loss_pull (𝓕.le i) ((ham i).pow_const 2) (C := 2 ^ 2)
      (fun ω => by
        rw [abs_pow, abs_of_nonneg (hab i ω).1]
        exact pow_le_pow_left₀ (hab i ω).1 (hab i ω).2 2) (hae (hX2m i)) (hX2b i)
      fun ω => by rw [hξ, hX2, hX]; simp only; rw [mul_pow, hsqi]
  -- the variances
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun i => 4 * CH * r.γ * (t (i + 1) - t i) := ⟨_, rfl⟩
  have hCγ : 0 ≤ CH * r.γ := mul_nonneg (by linarith) hγ0.le
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    rw [hc]
    exact mul_nonneg (mul_nonneg (by linarith) hγ0.le) (hdt' i).1
  have hvξ : ∀ i, μ[fun ω => ξ i ω ^ 2 | 𝓕 i] ≤ᵐ[μ] fun _ => c i := fun i => by
    filter_upwards [pξ2 i, hone i] with ω h1 h2
    rw [h1]
    rcases hχc i ω with ⟨-, h3⟩ | h
    · have h5 := (h2 (hGA i h3)).2
      have h6 : 0 ≤ CH * r.γ * (t (i + 1) - t i) := mul_nonneg hCγ (hdt' i).1
      have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (a i ω))
      have h8 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hab i ω).1 (hab i ω).2 2) h6
      rw [hc]
      dsimp only
      linarith
    · have e : a i ω = 0 := by rw [ha]; simp [h]
      rw [e, zero_pow two_ne_zero, zero_mul]
      exact hc0 i
  obtain ⟨M, hM⟩ : ∃ M : ℕ → GridSpace (Site l) n Ωs → ℝ,
      M = fun m ω => ∑ i ∈ Finset.range m, (ξ i ω - μ[ξ i | 𝓕 i] ω) := ⟨_, rfl⟩
  have hMm : ∀ m, Measurable[𝓕 m] (M m) := fun m => by
    rw [hM]
    exact Finset.measurable_sum _ fun i hi =>
      ((hξm i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl).sub
        ((stronglyMeasurable_condExp.measurable).mono
          (𝓕.mono (Finset.mem_range.1 hi).le) le_rfl)
  refine ⟨M, hMm, fun L hL E hE x hx hx1 => ?_, ?_⟩
  · rw [← hμ]
    rcases hx.eq_or_lt with h0 | h0
    · refine (measure_mono Set.inter_subset_left).trans (le_mul_of_one_le_left' ?_)
      rw [← h0]
      norm_num
    have hF := loss_freedman 𝓕 ξ c r.γ L hξm hξb hc0 hvξ E hE x hx
    rw [hM]
    refine hF.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)) _)
    have hsum : ∑ j ∈ Finset.range L, c j = 4 * CH * r.γ * (t L - t 0) := by
      rw [hc]
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_range_sub t]
    have hlen : t L - t 0 ≤ 1.01 := by rw [ht]; exact hL
    have hS0 : 0 ≤ ∑ j ∈ Finset.range L, c j := Finset.sum_nonneg fun i _ => hc0 i
    have hγx : 0 < r.γ * x := mul_pos hγ0 h0
    rw [neg_div, neg_le_neg_iff]
    refine div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) ?_
    have h1 := mul_le_mul_of_nonneg_left hlen
      (show 0 ≤ 4 * CH * r.γ from mul_nonneg (by linarith) hγ0.le)
    have h2 := mul_le_mul_of_nonneg_left hx1 hγ0.le
    have h3 := mul_le_mul_of_nonneg_right hCH hγ0.le
    linarith
  · rw [← hμ]
    filter_upwards [ae_all_iff.2 hone, ae_all_iff.2 pξ] with ω o1 o2
    intro h hlen hR0 hnodes Z hMZ hZd
    have hR0' : 0 < R 0 ω := by rw [hR]; exact hR0
    have hlenk : ∀ k ≤ h, t k - t 0 ≤ 1.01 := fun k hk => by
      have h1 := htm hk
      have h2 : t h - t 0 ≤ 1.01 := by rw [ht]; exact hlen
      linarith
    have key : ∀ k ≤ h, |R k ω / R 0 ω - 1| ≤ Z + 2.02 * C * Real.sqrt r.γ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hGk : ∀ i < k, ω ∈ Gd i := by
          intro i hi
          rw [hGd]
          intro j hj
          have hjk : j < k := by omega
          have hr := ih j hjk (by omega)
          obtain ⟨n1, n2, n3⟩ := hnodes j (by omega)
          have hr' := hr.trans hZd
          have hRj : 0 < R j ω := by
            refine (hR00 j ω).lt_of_ne fun h0 => ?_
            rw [← h0, zero_div] at hr'
            norm_num at hr'
          refine ⟨⟨n1, n2⟩, hr', ?_⟩
          rw [hU]
          dsimp only
          rw [div_le_iff₀ (by positivity), hF, hR]
          exact n3
        have hterm : ∀ i < k, ξ i ω = R (i + 1) ω / R 0 ω - R i ω / R 0 ω ∧
            |μ[ξ i | 𝓕 i] ω| ≤ 2 * C * Real.sqrt r.γ * (t (i + 1) - t i) := by
          intro i hi
          have hG := hGk i hi
          have hAi := hGA i hG
          have hRi : 0 < R i ω := by
            rw [hA] at hAi
            exact hAi.2.2.1
          have hχ1 : χ i ω = 1 := by rw [hχ]; exact Set.indicator_of_mem hG _
          constructor
          · rw [hξ, ha, hX]
            simp only [hχ1, one_mul, Set.indicator_of_mem hAi]
            field_simp
          · rw [o2 i, abs_mul, abs_of_nonneg (hab i ω).1]
            have h3 := mul_le_mul (hab i ω).2 (o1 i hAi).1 (abs_nonneg _) zero_le_two
            linarith
        have hsum : ∑ i ∈ Finset.range k, ξ i ω = R k ω / R 0 ω - 1 := by
          rw [Finset.sum_congr rfl fun i hi => (hterm i (Finset.mem_range.1 hi)).1,
            Finset.sum_range_sub fun i => R i ω / R 0 ω, div_self hR0'.ne']
        have hdrift : |∑ i ∈ Finset.range k, μ[ξ i | 𝓕 i] ω| ≤
            2.02 * C * Real.sqrt r.γ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi =>
            (hterm i (Finset.mem_range.1 hi)).2).trans ?_)
          rw [← Finset.mul_sum, Finset.sum_range_sub t]
          have h1 := mul_le_mul_of_nonneg_left (hlenk k hk)
            (show 0 ≤ 2 * C * Real.sqrt r.γ by positivity)
          linarith
        have hMk := hMZ k hk
        rw [hM] at hMk
        dsimp only at hMk
        rw [Finset.sum_sub_distrib, hsum] at hMk
        have h1 := abs_add_le (R k ω / R 0 ω - 1 - ∑ i ∈ Finset.range k, μ[ξ i | 𝓕 i] ω)
          (∑ i ∈ Finset.range k, μ[ξ i | 𝓕 i] ω)
        rw [sub_add_cancel] at h1
        exact h1.trans (add_le_add hMk hdrift)
    intro k hk
    have h1 := key k hk
    rw [hR] at h1
    exact h1

end Direction

/-! ### All directions on a piece -/

section Piece

open Classical in
/-- All directions of a real space on a piece from node `κ` of duration at most `1.01`: a variable
`0 ≤ Z ≤ 1/3200`, measurable at the end of the piece, with a Gaussian tail of width `√γ` above the
entropy `8m`, such that below saturation the Gram keeps the factor `1 − 1.01(Z + 2.02C√γ)` while
the run stays in the guard with fourth coefficient `H`. -/
private theorem loss_piece (gp : GuardPar)
    (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) (aH D : ℝ) (hD : 0 < D) :
    ∃ C H₀ : ℝ, 1 ≤ C ∧ 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ CH γ₀ : ℝ, 1 ≤ CH ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ),
    RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ →
    (∀ j, 0 ≤ r.t (j + 1) - r.t j ∧ r.t (j + 1) - r.t j ≤ 1 / 100) ∧
    ∀ (md : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ),
      Measurable[gridPast r.k₀] S → ∀ κ L : ℕ, r.t (κ + L) - r.t κ ≤ 1.01 →
      2.02 * C * Real.sqrt r.γ ≤ 1 / 3200 →
      ∃ Z : GridSpace (Site l) n Ωs → ℝ,
        Measurable[gridPast (r.k₀ + (κ + L))] Z ∧ (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1 / 3200) ∧
        (∀ E, MeasurableSet[gridPast (r.k₀ + κ)] E → ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 3200 →
          gridMeasure P (E ∩ {ω | x ≤ Z ω}) ≤
            ENNReal.ofReal (2 * Real.exp (8 * md - x ^ 2 / ((10 * CH + 8) * r.γ))) *
              gridMeasure P E) ∧
        ∀ᵐ ω ∂gridMeasure P, Z ω < 1 / 3200 → ∀ h ≤ L,
          (∀ k ≤ h, (r.st ω (κ + k)).1 = true ∧
            (r.st ω (κ + k)).2 ∈ r.guard ω (r.k₀ + (κ + k)) ∧
            ∀ θ, Fq (r.dat ω (κ + k)) (colVec (S ω) θ) ≤
              H * Rq (r.dat ω (κ + k)) (colVec (S ω) θ) ^ 2) →
          ∀ θ, (1 - 1.01 * (Z ω + 2.02 * C * Real.sqrt r.γ)) *
              Rq (r.dat ω κ) (colVec (S ω) θ) ≤ Rq (r.dat ω (κ + h)) (colVec (S ω) θ) := by
  obtain ⟨C, H₀, hC, hH₀, hdir⟩ := loss_dir gp hgp aH D hD
  refine ⟨C, H₀, hC, hH₀, fun H hH => ?_⟩
  obtain ⟨CH, γ₀, hCH, hγ₀, AF0, hdir⟩ := hdir H hH
  refine ⟨CH, γ₀, hCH, hγ₀, AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, hdir⟩ := hdir AF hAF
  refine ⟨N0, ?_⟩
  intro l _ n Ωs _ P _ r Ng hRH hγ
  obtain ⟨hdt, hdir⟩ := hdir l n Ωs P r Ng hRH hγ
  refine ⟨hdt, fun md S hS κ L hL hd => ?_⟩
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have htm : Monotone r.t := fun i j h => loss_time_mono r.g (Nat.add_le_add_left h _)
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
      have h1 := loss_Rq_comb (r.dat ω κ) 1 1 (u ω) (w ω)
      have h2 := loss_Rq_comb (r.dat ω κ) 1 (-1) (u ω) (w ω)
      simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2
      rw [h1, h2]
      ring
    rw [e]
    have h1 := (loss_meas gp aH D r hRH (le_refl κ) (v := fun ω => u ω + w ω)
      (by
        let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
        exact hu.add hw)).1
    have h2 := (loss_meas gp aH D r hRH (le_refl κ) (v := fun ω => u ω - w ω)
      (by
        let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
        exact hu.sub hw)).1
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + κ)
    exact (h1.sub h2).div_const 4
  obtain ⟨u, hum, hu⟩ := @loss_gs _ (gridPast (r.k₀ + κ)) (Site l) _
    (fun ω => pathEst_form (r.dat ω κ)) (fun ω => loss_form_symm _)
    (fun ω v => by rw [loss_form_self]; exact dynGenR_Rq_nonneg _ _) hform md
    (fun i ω x => S ω x i) hSm
  -- the directions of the net
  obtain ⟨N, hNc, hN⟩ := loss_net md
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
  have hM := fun e => hdir κ (fun ω => q e ω • v e ω) (hqvm e) (hqv1 e)
  choose M hMm hMt hMae using hM
  have hNne : N.Nonempty := by
    obtain ⟨y, hy, -⟩ := hN 0 (by simp)
    exact ⟨y, hy⟩
  have hne : (N ×ˢ Finset.range (L + 1)).Nonempty :=
    hNne.product Finset.nonempty_range_add_one
  obtain ⟨W, hW⟩ : ∃ W : GridSpace (Site l) n Ωs → ℝ,
      W = fun ω => (N ×ˢ Finset.range (L + 1)).sup' hne fun p => |M p.1 p.2 ω| := ⟨_, rfl⟩
  have hWm : Measurable[gridPast (r.k₀ + (κ + L))] W := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (κ + L))
    have h1 : Measurable ((N ×ˢ Finset.range (L + 1)).sup' hne fun p ω => |M p.1 p.2 ω|) := by
      refine Finset.measurable_sup' hne fun p hp => ?_
      have h2 := Finset.mem_range.1 (Finset.mem_product.1 hp).2
      exact continuous_abs.measurable.comp
        ((hMm p.1 p.2).mono (gridPast_mono (by omega)) le_rfl)
    have e : W = (N ×ˢ Finset.range (L + 1)).sup' hne fun p ω => |M p.1 p.2 ω| := by
      funext ω
      rw [hW, Finset.sup'_apply]
    rw [e]
    exact h1
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => by
    obtain ⟨p, hp⟩ := hne
    rw [hW]
    exact le_trans (abs_nonneg (M p.1 p.2 ω))
      (Finset.le_sup' (f := fun p => |M p.1 p.2 ω|) hp)
  refine ⟨fun ω => min (W ω) (1 / 3200), ?_, fun ω => ⟨le_min (hW0 ω) (by norm_num),
    min_le_right _ _⟩, fun E hE x hx hx1 => ?_, ?_⟩
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (κ + L))
    exact hWm.min measurable_const
  · have hsub : E ∩ {ω | x ≤ min (W ω) (1 / 3200)} ⊆
        ⋃ e ∈ N, E ∩ {ω | ∃ m ≤ L, x ≤ |M e m ω|} := by
      rintro ω ⟨hωE, hωx⟩
      have h1 : x ≤ W ω := le_trans hωx (min_le_left _ _)
      rw [hW] at h1
      obtain ⟨p, hp, h2⟩ := (Finset.le_sup'_iff hne).1 h1
      rw [Finset.mem_product, Finset.mem_range] at hp
      simp only [Set.mem_iUnion]
      exact ⟨p.1, hp.1, hωE, p.2, by omega, h2⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le N _).trans
      ((Finset.sum_le_sum fun e _ => hMt e L hL E hE x hx (by linarith)).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [sub_eq_add_neg, Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_right hNc
      (show 0 ≤ 2 * Real.exp (-(x ^ 2 / ((10 * CH + 8) * r.γ))) by positivity)
    linarith
  · filter_upwards [(Filter.eventually_all_finset N).2 fun e _ => hMae e] with ω hω
    intro hZ h hh hnodes θ
    have hWlt : W ω < 1 / 3200 := by
      by_contra hcon
      rw [min_eq_right (not_lt.1 hcon)] at hZ
      exact lt_irrefl _ hZ
    rw [min_eq_left hWlt.le]
    have hMW : ∀ e ∈ N, ∀ k ≤ h, |M e k ω| ≤ W ω := fun e he k hk => by
      rw [hW]
      exact Finset.le_sup' (f := fun p => |M p.1 p.2 ω|)
        (Finset.mk_mem_product he (Finset.mem_range.2 (show k < L + 1 by omega)))
    obtain ⟨-, hG0, -⟩ := hnodes 0 (Nat.zero_le _)
    obtain ⟨hdef, -⟩ := loss_definite (hRH.2.1.2 ω) hγ0 hG0.1
    obtain ⟨hu1, hu2, hu3, hu4⟩ := hu ω
    have hspan := hu4 fun w hw => hdef w (by
      change Rq (r.dat ω κ) (realVec w) = 0
      rw [← loss_form_self]
      exact hw)
    have hcol : ∀ y ∈ Submodule.span ℝ (Set.range fun (i : Fin md) x => S ω x i),
        ∃ θ' : Fin md → ℝ, realVec y = colVec (S ω) θ' := by
      intro y hy
      obtain ⟨θ', hθ'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
      refine ⟨θ', ?_⟩
      funext x
      rw [← hθ']
      simp [realVec, colVec, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    obtain ⟨a, ha⟩ : ∃ a, a = W ω + 2.02 * C * Real.sqrt r.γ := ⟨_, rfl⟩
    have hd0 : 0 ≤ 2.02 * C * Real.sqrt r.γ :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have ha0 : 0 ≤ a := by rw [ha]; exact add_nonneg (hW0 ω) hd0
    have hlen : r.t (κ + h) - r.t κ ≤ 1.01 := by
      have := htm (Nat.add_le_add_left hh κ)
      linarith
    -- the bound in one direction of the net
    have hnet : ∀ e ∈ N,
        |Rq (r.dat ω (κ + h)) (realVec (v e ω)) - Rq (r.dat ω κ) (realVec (v e ω))| ≤
          a * Rq (r.dat ω κ) (realVec (v e ω)) := by
      intro e he
      have hq1 := hq0 e ω
      by_cases hz : v e ω = 0
      · have h0 := fun d : RespData l => (loss_scale d 0 (v e ω)).1
        simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul] at h0
        rw [hz, h0, h0]
        simp
      have hRp : 0 < Rq (r.dat ω κ) (realVec (v e ω)) :=
        lt_of_le_of_ne (dynGenR_Rq_nonneg _ _) fun h0 => hz (hdef _ h0.symm)
      have hvS : v e ω ∈ Submodule.span ℝ (Set.range fun (i : Fin md) x => S ω x i) := by
        rw [hv]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu1 i)
      obtain ⟨θ', hθ'⟩ := hcol _ (Submodule.smul_mem _ (q e ω) hvS)
      have hres := hω e he h hlen (by rw [(loss_scale _ _ _).1]; positivity)
        (fun k hk => by
          obtain ⟨n1, n2, n3⟩ := hnodes k hk
          refine ⟨n1, n2, ?_⟩
          rw [hθ']
          exact n3 θ') (W ω) (hMW e he) (by linarith) h le_rfl
      rw [(loss_scale _ _ _).1, (loss_scale _ _ _).1,
        mul_div_mul_left _ _ (by positivity), ← ha, div_sub_one hRp.ne', abs_div,
        abs_of_pos hRp, div_le_iff₀ hRp] at hres
      exact hres
    -- from the net to the space
    obtain ⟨Lm, hLm⟩ : ∃ Lm : EuclideanSpace ℝ (Fin md) → Site l → ℝ,
        Lm = fun x => ∑ i, x i • u i ω := ⟨_, rfl⟩
    have hLe : ∀ x, Lm x = ∑ i, x i • u i ω := fun x => by rw [hLm]
    have hLv : ∀ x, Lm x = v x ω := fun x => by rw [hLe, hv]
    have hLadd : ∀ x y, Lm (x + y) = Lm x + Lm y := fun x y => by
      simp only [hLe, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    have hLsmul : ∀ (s : ℝ) x, Lm (s • x) = s • Lm x := fun s x => by
      simp only [hLe, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    have hLc : Continuous Lm := by
      rw [hLm]
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const
    have hR0 : ∀ x, Rq (r.dat ω κ) (realVec (Lm x)) =
        ∑ i, x i ^ 2 * pathEst_form (r.dat ω κ) (u i ω) (u i ω) := by
      intro x
      rw [← loss_form_self, hLe]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hu2 j i hj]; ring)
        (fun h => absurd (Finset.mem_univ i) h)]
      ring
    have hR0le : ∀ x, Rq (r.dat ω κ) (realVec (Lm x)) ≤ ‖x‖ ^ 2 := by
      intro x
      rw [hR0, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      rcases hu3 i with h | h
      · rw [h]; simp
      · exact h.le
    have hquad := loss_quad N hN
      (fun x => Rq (r.dat ω (κ + h)) (realVec (Lm x)) - Rq (r.dat ω κ) (realVec (Lm x)))
      (fun x y => pathEst_form (r.dat ω (κ + h)) (Lm x) (Lm y) -
        pathEst_form (r.dat ω κ) (Lm x) (Lm y))
      (((loss_cont _).1.comp hLc).sub ((loss_cont _).1.comp hLc))
      (fun s t x y => by
        rw [hLadd, hLsmul, hLsmul, loss_Rq_comb, loss_Rq_comb]
        ring) a ha0
      (fun e he => by
        rw [hLv]
        refine (hnet e he).trans (mul_le_mul_of_nonneg_left ?_ ha0)
        rw [← hLv]
        exact hR0le e)
    have hmem : S ω *ᵥ θ ∈ Submodule.span ℝ (Set.range fun j => u j ω) := by
      have e1 : S ω *ᵥ θ = ∑ i, θ i • fun x => S ω x i := by
        funext x
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [e1]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hspan i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin md),
        x = WithLp.toLp 2 fun i => if u i ω = 0 then 0 else c i := ⟨_, rfl⟩
    have hxi : ∀ i, x i = if u i ω = 0 then 0 else c i := fun i => by rw [hx]
    have hLx : Lm x = S ω *ᵥ θ := by
      rw [hLe, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxi]
      split_ifs with h2
      · rw [h2, smul_zero, smul_zero]
      · rfl
    have hRx : Rq (r.dat ω κ) (realVec (Lm x)) = ‖x‖ ^ 2 := by
      rw [hR0, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, hxi]
      split_ifs with h2
      · simp
      · rw [(hu3 i).resolve_left h2, mul_one]
    have hcv : colVec (S ω) θ = realVec (Lm x) := by rw [hLx]; rfl
    have h2 := (abs_le.1 (hquad x)).1
    rw [hcv, ← ha, hRx]
    rw [hRx] at h2
    linarith

end Piece

/-! ### The leg -/

/-- The factors `1 − δ_p` of the pieces multiply to `exp(−2∑δ_p)` up to the node `j`. -/
private theorem loss_chain {R δ : ℕ → ℝ} {κ : ℕ → ℕ} {m j : ℕ} (hR : ∀ k, 0 ≤ R k)
    (hκ : Monotone κ) (hκ0 : κ 0 = 0) (hδ0 : ∀ p, 0 ≤ δ p) (hδ1 : ∀ p, δ p ≤ 1 / 2)
    (hκj : ∀ p < m, κ p ≤ j) (hjm : j ≤ κ m)
    (hstep : ∀ p < m, ∀ h ≤ min (κ (p + 1)) j - κ p, (1 - δ p) * R (κ p) ≤ R (κ p + h)) :
    Real.exp (-(2 * ∑ p ∈ Finset.range m, δ p)) * R 0 ≤ R j := by
  have hchain : ∀ p ≤ m,
      Real.exp (-(2 * ∑ i ∈ Finset.range p, δ i)) * R 0 ≤ R (min (κ p) j) := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [hκ0, Nat.zero_min, Finset.sum_range_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
    | succ p ih =>
      intro hp
      have hpm : p < m := by omega
      have h1 := ih (by omega)
      rw [min_eq_left (hκj p hpm)] at h1
      have h2 : κ p ≤ min (κ (p + 1)) j := le_min (hκ (Nat.le_succ p)) (hκj p hpm)
      have h3 := hstep p hpm (min (κ (p + 1)) j - κ p) le_rfl
      rw [Nat.add_sub_cancel' h2] at h3
      have h5 : Real.exp (-(2 * δ p)) ≤ 1 - δ p := by
        have h6 := Real.add_one_le_exp (2 * δ p)
        have h7 := hδ0 p
        have h8 := hδ1 p
        rw [Real.exp_neg]
        refine inv_le_of_inv_le₀ (by linarith) (le_trans ?_ h6)
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      rw [Finset.sum_range_succ, mul_add, neg_add, Real.exp_add, mul_comm (Real.exp _),
        mul_assoc]
      exact (mul_le_mul h5 h1 (mul_nonneg (Real.exp_pos _).le (hR 0))
        (by linarith [hδ1 p])).trans h3
  have h := hchain m le_rfl
  rwa [min_eq_right hjm] at h

/-- The rows of the loss: for `m ≤ 2a` pieces with compensated sum at most
`√m(1 + C_Z/2) + 87mμ₀` and drift `d = 2.02C√γ` per piece, twice the total loss is at most
`(1100C_Z + 10C)(√a + a√((m_d+1)γ))` in dimension `m_d`. -/
private theorem loss_rows {CZ Cr γ a m md s μ₀ q d Zs : ℝ} (hCZ : 8 ≤ CZ) (hCr : 1 ≤ Cr)
    (hγ : 0 < γ) (ha : 1 ≤ a) (hm : m ≤ 2 * a) (hmd : 0 ≤ md)
    (hμ : μ₀ = 3 * Real.sqrt (md + 1) * s) (hs : s = Real.sqrt (CZ * γ)) (hq : q = Real.sqrt m)
    (hd : d = 2.02 * Cr * Real.sqrt γ) (hZ : Zs ≤ q * (1 + CZ / 2) + 87 * m * μ₀) :
    2 * (1.01 * (Zs + m * d)) ≤
      (1100 * CZ + 10 * Cr) * (Real.sqrt a + a * Real.sqrt ((md + 1) * γ)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt ((md + 1) * γ) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ Real.sqrt_nonneg _
  have hμ0 : 0 ≤ μ₀ := by rw [hμ, hs]; positivity
  have hd0 : 0 ≤ d := by rw [hd]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hμw : μ₀ ≤ 3 * CZ * w := by
    have h1 : Real.sqrt CZ ≤ CZ := by
      rw [Real.sqrt_le_left (by linarith)]
      exact le_self_pow₀ (by linarith) two_ne_zero
    have e : μ₀ = 3 * Real.sqrt CZ * w := by
      rw [hμ, hs, hw, Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hw0
  have hdw : d ≤ 2.02 * Cr * w := by
    rw [hd, hw]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith)
    exact le_mul_of_one_le_left hγ.le (by linarith)
  have hqa : q ≤ 2 * Real.sqrt a := by
    have h1 : Real.sqrt m ≤ Real.sqrt (2 ^ 2 * a) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two] at h1
    rwa [hq]
  rw [← hw]
  have ha0 : 0 ≤ a := by linarith
  have k1 := mul_le_mul_of_nonneg_right hqa (show 0 ≤ 1 + CZ / 2 by linarith)
  have k2 : m * μ₀ ≤ 2 * a * (3 * CZ * w) := mul_le_mul hm hμw hμ0 (by linarith)
  have k3 : m * d ≤ 2 * a * (2.02 * Cr * w) := mul_le_mul hm hdw hd0 (by linarith)
  have k4 : 0 ≤ CZ * (a * w) := mul_nonneg (by linarith) (mul_nonneg ha0 hw0)
  have k5 : 0 ≤ Cr * (a * w) := mul_nonneg (by linarith) (mul_nonneg ha0 hw0)
  have k6 : 0 ≤ CZ * Real.sqrt a := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have k7 : 0 ≤ Cr * Real.sqrt a := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have k8 := mul_le_mul_of_nonneg_right hCZ (Real.sqrt_nonneg a)
  linarith

/-- The rows of the probability: with `c₀ = c/(36(1 + C_e))`, `m ≤ c₀/γ`, `log(1+g) ≤ c₀/γ` and at
most `1 + g` pieces, the three failure terms add to at most `e^{−c/(4γ)}`. -/
private theorem loss_prob {Ce ce cs CZ γ g md N : ℝ} (hCe : 1 ≤ Ce) (hcs : 0 < cs)
    (hcse : cs ≤ ce) (hcsx : cs ≤ (1 / 3200) ^ 2 / CZ) (hcs1 : cs ≤ 1) (hγ : 0 < γ)
    (hγl : γ ≤ cs / (2 * Real.log (Ce + 3))) (hg : 0 < 1 + g)
    (hmd : md ≤ cs / (36 * (1 + Ce)) / γ) (hlg : Real.log (1 + g) ≤ cs / (36 * (1 + Ce)) / γ)
    (hN : N ≤ 1 + g) :
    Ce * (1 + g) * Real.exp (Ce * md - ce / γ) +
      (N * (2 * Real.exp (8 * md - (1 / 3200) ^ 2 / (CZ * γ))) + N * Real.exp (-(1 / γ))) ≤
      Real.exp (-(cs / 4 / γ)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / γ := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ one_div_pos.2 hγ
  have hdiv : ∀ z : ℝ, z / γ = z * y := fun z => by rw [hy]; ring
  have hdiv' : (1 / 3200 : ℝ) ^ 2 / (CZ * γ) = (1 / 3200) ^ 2 / CZ * y := by
    rw [← div_div, hdiv]
  rw [hdiv'] at *
  rw [hdiv ce, hdiv (cs / 4), ← hy]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = cs / (36 * (1 + Ce)) := ⟨_, rfl⟩
  rw [← hc₀, hdiv] at hmd hlg
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hc₀e : c₀ * (1 + Ce) = cs / 36 := by
    rw [hc₀]
    field_simp
  have hc₀2 : 72 * c₀ ≤ cs := by
    have h1 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 1 + Ce by linarith) hc₀0
    linarith
  have hG : 1 + g ≤ Real.exp (c₀ * y) := (Real.log_le_iff_le_exp hg).1 hlg
  have hcsy : 0 ≤ cs * y := mul_nonneg hcs.le hy0.le
  have e1 : Real.exp (c₀ * y) * Real.exp (Ce * md - ce * y) ≤
      Real.exp (-(7 / 8 * (cs * y))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hmd (show 0 ≤ Ce by linarith)
    have h2 := mul_le_mul_of_nonneg_right hcse hy0.le
    have h3 : c₀ * y + Ce * (c₀ * y) = cs / 36 * y := by rw [← hc₀e]; ring
    linarith
  have e2 : Real.exp (c₀ * y) * Real.exp (8 * md - (1 / 3200) ^ 2 / CZ * y) ≤
      Real.exp (-(7 / 8 * (cs * y))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_right hcsx hy0.le
    have h3 := mul_le_mul_of_nonneg_right hc₀2 hy0.le
    linarith
  have e3 : Real.exp (c₀ * y) * Real.exp (-y) ≤ Real.exp (-(7 / 8 * (cs * y))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_right hcs1 hy0.le
    have h3 := mul_le_mul_of_nonneg_right hc₀2 hy0.le
    linarith
  have hlogy : Ce + 3 ≤ Real.exp (cs * y / 2) := by
    refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
    have hlog : 0 < Real.log (Ce + 3) := Real.log_pos (by linarith)
    rw [le_div_iff₀ (by positivity)] at hγl
    have h2 := mul_le_mul_of_nonneg_right hγl hy0.le
    have e : γ * (2 * Real.log (Ce + 3)) * y = 2 * Real.log (Ce + 3) := by
      rw [hy]
      field_simp
    linarith
  have hfin : (Ce + 3) * Real.exp (-(7 / 8 * (cs * y))) ≤ Real.exp (-(cs / 4 * y)) := by
    refine (mul_le_mul_of_nonneg_right hlogy (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have f1 : Ce * (1 + g) * Real.exp (Ce * md - ce * y) ≤
      Ce * Real.exp (-(7 / 8 * (cs * y))) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact (mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le).trans e1
  have f2 : N * (2 * Real.exp (8 * md - (1 / 3200) ^ 2 / CZ * y)) ≤
      2 * Real.exp (-(7 / 8 * (cs * y))) := by
    have h1 := (mul_le_mul_of_nonneg_right (hN.trans hG)
      (Real.exp_pos (8 * md - (1 / 3200) ^ 2 / CZ * y)).le).trans e2
    linarith
  have f3 : N * Real.exp (-y) ≤ Real.exp (-(7 / 8 * (cs * y))) :=
    (mul_le_mul_of_nonneg_right (hN.trans hG) (Real.exp_pos _).le).trans e3
  linarith

/-- **O4.** (25.8) [low:A:8]: the logarithmic loss of the Gram on a real space of dimension `m` is
at most `C(√a + a√((m+1)/K))` at every reached node of elapsed time `a ≥ 1`, uniformly in the
direction, outside probability `e^{−cK}` given the past of the start. -/
def LegLossStmt : Prop :=
  ∀ gp : GuardPar, 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac →
  ∀ aH D : ℝ, 0 < D → ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
  ∃ C c c₀ γ₀ : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < c₀ ∧ 0 < γ₀ ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
  ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
    (τ : GridSpace (Site l) n Ωs → ℕ),
  RunHyps r gp aH Ng N0 AF D → r.γ ≤ γ₀ → r.IsStop τ → r.AliveBefore τ →
  ∀ (md : ℕ) (S : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin md) ℝ) (b : ℝ)
    (A : Set (GridSpace (Site l) n Ωs)), Measurable[gridPast r.k₀] S → 0 < b →
  ∀ g : ℝ, 0 ≤ g → (∀ ω j, j < τ ω → r.t j - r.t 0 ≤ g) →
  (md : ℝ) ≤ c₀ / r.γ → Real.log (1 + g) ≤ c₀ / r.γ →
  (∀ ω ∈ A, KeptBound (r.dat ω 0) (S ω) b (H / 2)) →
  JointFailureBound (gridMeasure P) (gridPast r.k₀)
    (A ∩ {ω | ∃ j < τ ω, let a := r.t j - r.t 0
      1 ≤ a ∧ ∃ θ : Fin md → ℝ, Rq (r.dat ω j) (colVec (S ω) θ) <
        Real.exp (-(C * (Real.sqrt a + a * Real.sqrt ((md + 1) * r.γ)))) *
          Rq (r.dat ω 0) (colVec (S ω) θ)})
    (Real.exp (-(c / r.γ)))

/-- (25.8) [low:A:8] for a real space. -/
theorem leg_loss (_h : PathEstStmt) : LegLossStmt := by
  intro gp hgp aH D hD
  obtain ⟨H1, hH1, hpath⟩ := _h gp hgp aH D hD
  obtain ⟨Cr, H2, hCr, -, hpc⟩ := loss_piece gp hgp aH D hD
  refine ⟨max H1 H2, le_max_of_le_left hH1, fun H hH => ?_⟩
  obtain ⟨Ce, ce, γP, hCe, hce, hγP, AF1, hpath⟩ :=
    hpath (1 / 80) H (by norm_num) (by norm_num) ((le_max_left _ _).trans hH)
  obtain ⟨CH, γr, hCH, hγr, AF2, hpc⟩ := hpc H ((le_max_right _ _).trans hH)
  obtain ⟨CZ, hCZ⟩ : ∃ CZ : ℝ, CZ = 10 * CH + 8 := ⟨_, rfl⟩
  have hCZ8 : 8 ≤ CZ := by linarith
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = min ce (min ((1 / 3200) ^ 2 / CZ) 1) := ⟨_, rfl⟩
  have hcs0 : 0 < cs := by
    have : 0 < CZ := by linarith
    rw [hcs]
    exact lt_min hce (lt_min (by positivity) one_pos)
  have hcs_e : cs ≤ ce := hcs ▸ min_le_left _ _
  have hcs_x : cs ≤ (1 / 3200) ^ 2 / CZ := hcs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcs_1 : cs ≤ 1 := hcs ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hlog0 : 0 < Real.log (Ce + 3) := Real.log_pos (by linarith)
  refine ⟨1100 * CZ + 10 * Cr, cs / 4, cs / (36 * (1 + Ce)),
    min γP (min γr (min ((1 / (6500 * Cr)) ^ 2) (cs / (2 * Real.log (Ce + 3))))),
    by linarith, by positivity, by positivity,
    lt_min hγP (lt_min hγr (lt_min (by positivity) (by positivity))),
    max AF1 AF2, fun AF hAF => ?_⟩
  obtain ⟨N1, hpath⟩ := hpath AF ((le_max_left _ _).trans hAF)
  obtain ⟨N2, hpc⟩ := hpc AF ((le_max_right _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ hRH hγ hstop halive md S b A hS hb g hg hlen hmd hlg hstart
  have hγ0 : 0 < r.γ := hRH.2.2.2.2.1.1
  have hRHm : ∀ N', N' ≤ max N1 N2 → RunHyps r gp aH Ng N' AF D := fun N' hN' => by
    obtain ⟨h1, h2, h3, h4, ⟨g1, g2, g3, g4, g5⟩, h6, h7⟩ := hRH
    exact ⟨h1, h2, h3, h4, ⟨g1, g2, g3, hN'.trans g4, g5⟩, h6, h7⟩
  obtain ⟨hdt, hpc⟩ := hpc l n Ωs P r Ng (hRHm _ (le_max_right _ _))
    (hγ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpath' := hpath l n Ωs P r Ng τ (hRHm _ (le_max_left _ _)) (hγ.trans (min_le_left _ _))
    hstop halive md S b A hS hb hstart g hg hlen
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = gridMeasure (ι := Site l) P := ⟨_, rfl⟩
  have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rw [← hμ] at hpath' ⊢
  -- the drift of one piece
  obtain ⟨d, hd⟩ : ∃ d, d = 2.02 * Cr * Real.sqrt r.γ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hsq : Real.sqrt r.γ ≤ 1 / (6500 * Cr) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hγ.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hd1 : d ≤ 1 / 3200 := by
    have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ Cr by linarith)
    have e : Cr * (1 / (6500 * Cr)) = 1 / 6500 := by field_simp
    rw [hd]
    linarith
  -- the starts of the pieces
  have htm : Monotone r.t := fun i j h => loss_time_mono r.g (Nat.add_le_add_left h _)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℕ, κ = fun i : ℕ =>
      sInf {j : ℕ | (i : ℝ) ≤ r.t j - r.t 0 ∨ n ≤ r.k₀ + j} := ⟨_, rfl⟩
  have hκm : ∀ i : ℕ, (i : ℝ) ≤ r.t (κ i) - r.t 0 ∨ n ≤ r.k₀ + κ i := fun i => by
    rw [hκ]
    exact Nat.sInf_mem (s := {j : ℕ | (i : ℝ) ≤ r.t j - r.t 0 ∨ n ≤ r.k₀ + j})
      ⟨n, Or.inr (Nat.le_add_left _ _)⟩
  have hκlt : ∀ i k : ℕ, k < κ i → r.t k - r.t 0 < i ∧ r.k₀ + k < n := fun i k hk => by
    rw [hκ] at hk
    have := Nat.notMem_of_lt_sInf hk
    simp only [Set.mem_ofPred_eq, not_or, not_le] at this
    exact this
  have hκle : ∀ i j : ℕ, (i : ℝ) ≤ r.t j - r.t 0 → κ i ≤ j := fun i j h => by
    rw [hκ]
    exact Nat.sInf_le (Or.inl h)
  have hκmono : Monotone κ := by
    refine monotone_nat_of_le_succ fun i => ?_
    have h : (i : ℝ) ≤ r.t (κ (i + 1)) - r.t 0 ∨ n ≤ r.k₀ + κ (i + 1) := by
      refine (hκm (i + 1)).imp_left fun h => ?_
      push_cast at h
      linarith
    calc κ i = sInf {j : ℕ | (i : ℝ) ≤ r.t j - r.t 0 ∨ n ≤ r.k₀ + j} := by rw [hκ]
      _ ≤ κ (i + 1) := Nat.sInf_le h
  have hκ0 : κ 0 = 0 := Nat.le_zero.1 (hκle 0 0 (by simp))
  have hLen : ∀ i, r.t (κ i + (κ (i + 1) - κ i)) - r.t (κ i) ≤ 1.01 := fun i => by
    rw [Nat.add_sub_cancel' (hκmono (Nat.le_succ i))]
    rcases (hκmono (Nat.le_succ i)).eq_or_lt with h | h
    · rw [Nat.succ_eq_add_one] at h
      rw [← h, sub_self]
      norm_num
    rw [Nat.succ_eq_add_one] at h
    obtain ⟨p, hp⟩ : ∃ p, κ (i + 1) = p + 1 := ⟨κ (i + 1) - 1, by omega⟩
    have h1 := (hκlt (i + 1) p (by omega)).1
    have h2 := (hdt p).2
    have h3 : (i : ℝ) ≤ r.t (κ i) - r.t 0 := by
      refine (hκm i).resolve_right fun hn => ?_
      have := (hκlt (i + 1) (κ i) h).2
      omega
    rw [hp]
    push_cast at h1
    linarith
  have hZex := fun i => hpc md S hS (κ i) (κ (i + 1) - κ i) (hLen i) (hd ▸ hd1)
  choose Z hZm hZb hZt hZae using hZex
  rw [← hμ] at hZt
  have hZm' : ∀ i, Measurable[gridPast (r.k₀ + κ (i + 1))] (Z i) := fun i => by
    have h := hZm i
    rwa [Nat.add_sub_cancel' (hκmono (Nat.le_succ i))] at h
  have hZmeas : ∀ i, Measurable (Z i) := fun i => (hZm' i).mono (gridPast_le _) le_rfl
  -- the exponential moment of one piece
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (CZ * r.γ) := ⟨_, rfl⟩
  have hCZγ : 0 < CZ * r.γ := mul_pos (by linarith) hγ0
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hCZγ
  have hs2 : s ^ 2 = CZ * r.γ := by rw [hs]; exact Real.sq_sqrt hCZγ.le
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, μ₀ = 3 * Real.sqrt (md + 1) * s := ⟨_, rfl⟩
  have hsm1 : 1 ≤ Real.sqrt (md + 1) := by
    rw [Real.one_le_sqrt]
    linarith [Nat.cast_nonneg (α := ℝ) md]
  have hμs : 3 * s ≤ μ₀ := by
    rw [hμ₀]
    exact mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have hmgf : ∀ t : ℝ, 0 ≤ t → ∀ i E, MeasurableSet[gridPast (r.k₀ + κ i)] E →
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (t * Z i ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (87 * t * μ₀ + t ^ 2 * s ^ 2 / 2)) * μ E := by
    intro t ht i E hE
    refine loss_tail_mgf (hZmeas i) (x₀ := 1 / 3200) (fun ω => (hZb i ω).2) hs0 hμs ht
      fun k => ?_
    by_cases hx : μ₀ + k * s ≤ 1 / 3200
    · have hx0 : 0 ≤ μ₀ + k * s := by
        have : 0 ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0.le
        linarith
      refine (hZt i E hE _ hx0 hx).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)) _)
      rw [← hCZ, ← hs2]
      have h2 : μ₀ ^ 2 = 9 * ((md : ℝ) + 1) * s ^ 2 := by
        rw [hμ₀, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have h3 : 9 * ((md : ℝ) + 1) + (k : ℝ) ^ 2 ≤ (μ₀ + k * s) ^ 2 / s ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 ≤ μ₀ * ((k : ℝ) * s) :=
          mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hs0.le)
        nlinarith
      have := Nat.cast_nonneg (α := ℝ) md
      linarith
    · have e : E ∩ {ω | μ₀ + k * s ≤ Z i ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hx (le_trans hω.2 (hZb i ω).2)
      rw [e, measure_empty]
      exact zero_le
  -- the sums over the first `m` pieces
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ, lam = fun m : ℕ => (r.γ * Real.sqrt m)⁻¹ := ⟨_, rfl⟩
  have hlam0 : ∀ m, 0 ≤ lam m := fun m => by
    rw [hlam]; exact inv_nonneg.2 (mul_nonneg hγ0.le (Real.sqrt_nonneg _))
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Set (GridSpace (Site l) n Ωs), B = fun m : ℕ =>
      {ω | 1 / r.γ + m * (87 * lam m * μ₀ + lam m ^ 2 * s ^ 2 / 2) ≤
        lam m * ∑ i ∈ Finset.range m, Z i ω} := ⟨_, rfl⟩
  have hBm : ∀ m E, MeasurableSet[gridPast r.k₀] E →
      μ (E ∩ B m) ≤ ENNReal.ofReal (Real.exp (-(1 / r.γ))) * μ E := by
    intro m E hE
    rw [hB]
    refine loss_markov (Y := fun ω => lam m * ∑ i ∈ Finset.range m, Z i ω)
      ((Finset.measurable_sum _ fun i _ => hZmeas i).const_mul _) ?_
    exact loss_iter (F := fun i => gridPast (r.k₀ + κ i)) (fun i => gridPast_le _)
      (fun i j h => gridPast_mono (Nat.add_le_add_left (hκmono h) _)) hZm' (lam m) _
      (fun i E' hE' => hmgf (lam m) (hlam0 m) i E' hE')
      (gridPast_mono (Nat.le_add_right _ _) _ hE) m
  -- the null set
  have hae := ae_all_iff.2 hZae
  rw [← hμ] at hae
  have hNl0 := ae_iff.1 hae
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊g⌋₊ + 1 := ⟨_, rfl⟩
  intro E hE
  have hsub : E ∩ (A ∩ {ω | ∃ j < τ ω, let a := r.t j - r.t 0
      1 ≤ a ∧ ∃ θ : Fin md → ℝ, Rq (r.dat ω j) (colVec (S ω) θ) <
        Real.exp (-((1100 * CZ + 10 * Cr) *
          (Real.sqrt a + a * Real.sqrt ((md + 1) * r.γ)))) *
          Rq (r.dat ω 0) (colVec (S ω) θ)}) ⊆
      (E ∩ (A ∩ {ω | ∃ j < τ ω, let a := r.t j - r.t 0
        ¬ (KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 80 * a))) H ∧
          (1 ≤ a → KeptBound (r.dat ω j) (S ω) (b / 2 * Real.exp (-(1 / 80 * a)))
            (2 * H / 5)))})) ∪
      ((⋃ i ∈ Finset.range N, E ∩ {ω | 1 / 3200 ≤ Z i ω}) ∪
        (⋃ m ∈ Finset.Icc 1 N, E ∩ B m)) ∪
      {ω | ¬ ∀ i, Z i ω < 1 / 3200 → ∀ h ≤ κ (i + 1) - κ i,
        (∀ k ≤ h, (r.st ω (κ i + k)).1 = true ∧
          (r.st ω (κ i + k)).2 ∈ r.guard ω (r.k₀ + (κ i + k)) ∧
          ∀ θ, Fq (r.dat ω (κ i + k)) (colVec (S ω) θ) ≤
            H * Rq (r.dat ω (κ i + k)) (colVec (S ω) θ) ^ 2) →
        ∀ θ, (1 - 1.01 * (Z i ω + 2.02 * Cr * Real.sqrt r.γ)) *
            Rq (r.dat ω (κ i)) (colVec (S ω) θ) ≤
          Rq (r.dat ω (κ i + h)) (colVec (S ω) θ)} := by
    rintro ω ⟨hωE, hωA, j, hj, ha1, θ, hlt⟩
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, Set.mem_union, not_or, not_or, not_or] at hnot
    obtain ⟨⟨n1, n2, n3⟩, n4⟩ := hnot
    rw [Set.mem_ofPred_eq, not_not] at n4
    refine absurd hlt (not_lt.2 ?_)
    obtain ⟨a, ha⟩ : ∃ a, a = r.t j - r.t 0 := ⟨_, rfl⟩
    rw [← ha] at ha1 ⊢
    have ha0 : 0 ≤ a := by linarith
    have hag : a ≤ g := ha ▸ hlen ω j hj
    have hpg : ∀ k < τ ω,
        KeptBound (r.dat ω k) (S ω) (b / 2 * Real.exp (-(1 / 80 * (r.t k - r.t 0)))) H := by
      intro k hk
      by_contra hc
      exact n1 ⟨hωE, hωA, k, hk, fun h => hc h.1⟩
    obtain ⟨m, hm⟩ : ∃ m, m = ⌊a⌋₊ + 1 := ⟨_, rfl⟩
    have hmN : m ≤ N := by
      have := Nat.floor_le_floor hag
      omega
    have hm1 : 1 ≤ m := by omega
    have hma : a < m := by
      rw [hm]
      push_cast
      exact Nat.lt_floor_add_one a
    have hm2 : (m : ℝ) ≤ 2 * a := by
      rw [hm]
      push_cast
      linarith [Nat.floor_le ha0]
    have hZlt : ∀ i < m, Z i ω < 1 / 3200 := by
      intro i hi
      by_contra hc
      refine n2 (Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hωE, not_lt.1 hc⟩)
    have hκj : ∀ i < m, κ i ≤ j := fun i hi => by
      refine hκle i j ?_
      rw [← ha]
      exact (Nat.cast_le.2 (show i ≤ ⌊a⌋₊ by omega)).trans (Nat.floor_le ha0)
    have hjm : j < κ m := by
      by_contra hc
      have hc' := not_lt.1 hc
      rcases hκm m with h | h
      · have := htm hc'
        linarith
      · have := hstop.2 ω
        omega
    obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun i => 1.01 * (Z i ω + d) := ⟨_, rfl⟩
    have hδ0 : ∀ i, 0 ≤ δ i := fun i => by
      rw [hδ]
      have := (hZb i ω).1
      dsimp only
      linarith
    have hδ1 : ∀ i, δ i ≤ 1 / 2 := fun i => by
      rw [hδ]
      have := (hZb i ω).2
      dsimp only
      linarith
    have hfin := loss_chain (R := fun k => Rq (r.dat ω k) (colVec (S ω) θ)) (κ := κ) (δ := δ)
      (fun k => dynGenR_Rq_nonneg _ _) hκmono hκ0 hδ0 hδ1 hκj hjm.le (fun p hp h hh => by
        have h2 : κ p ≤ min (κ (p + 1)) j := le_min (hκmono (Nat.le_succ p)) (hκj p hp)
        have h3 := n4 p (hZlt p hp) h
          (hh.trans (Nat.sub_le_sub_right (min_le_left _ _) _)) (fun k hk => by
            have h4 : κ p + k < τ ω := by
              have := min_le_right (κ (p + 1)) j
              omega
            obtain ⟨g1, g2⟩ := halive ω _ h4
            exact ⟨g1, g2, fun θ' => (hpg _ h4 θ').2⟩) θ
        rw [← hd] at h3
        rw [hδ]
        exact h3)
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_))
      (dynGenR_Rq_nonneg _ _)) hfin
    -- the sum of the losses
    have hBnot : ω ∉ B m := fun h =>
      n3 (Set.mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨hm1, hmN⟩, hωE, h⟩)
    rw [hB, Set.mem_ofPred_eq, not_le] at hBnot
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt m := ⟨_, rfl⟩
    have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 hm0
    have hq2 : q ^ 2 = m := hq ▸ Real.sq_sqrt hm0.le
    have hlamm : lam m = (r.γ * q)⁻¹ := by rw [hlam, hq]
    have hZsum : ∑ i ∈ Finset.range m, Z i ω < q * (1 + CZ / 2) + 87 * m * μ₀ := by
      have h1 := mul_lt_mul_of_pos_left hBnot (mul_pos hγ0 hq0)
      rw [hlamm, hs2] at h1
      have e1 : r.γ * q * ((r.γ * q)⁻¹ * ∑ i ∈ Finset.range m, Z i ω) =
          ∑ i ∈ Finset.range m, Z i ω := by field_simp
      have e2 : r.γ * q * (1 / r.γ + (m : ℝ) * (87 * (r.γ * q)⁻¹ * μ₀ +
          (r.γ * q)⁻¹ ^ 2 * (CZ * r.γ) / 2)) = q * (1 + CZ / 2) + 87 * m * μ₀ := by
        rw [← hq2]
        field_simp
        ring
      rwa [e1, e2] at h1
    have hδsum : ∑ i ∈ Finset.range m, δ i =
        1.01 * ((∑ i ∈ Finset.range m, Z i ω) + m * d) := by
      rw [hδ]
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hδsum]
    refine loss_rows hCZ8 hCr hγ0 ha1 hm2 (Nat.cast_nonneg md) hμ₀ hs hq hd ?_
    exact hZsum.le
  -- the probability
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [hNl0, add_zero]
  refine (measure_union_le _ _).trans ?_
  have hZp : ∀ i ∈ Finset.range N, μ (E ∩ {ω | 1 / 3200 ≤ Z i ω}) ≤
      ENNReal.ofReal (2 * Real.exp (8 * md - (1 / 3200) ^ 2 / (CZ * r.γ))) * μ E := by
    intro i _
    rw [hCZ]
    exact hZt i E (gridPast_mono (Nat.le_add_right _ _) _ hE) _ (by norm_num) le_rfl
  have hU1 : μ (⋃ i ∈ Finset.range N, E ∩ {ω | 1 / 3200 ≤ Z i ω}) ≤
      ENNReal.ofReal (N * (2 * Real.exp (8 * md - (1 / 3200) ^ 2 / (CZ * r.γ)))) * μ E := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hZp).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hU2 : μ (⋃ m ∈ Finset.Icc 1 N, E ∩ B m) ≤
      ENNReal.ofReal (N * Real.exp (-(1 / r.γ))) * μ E := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun m _ =>
      hBm m E hE).trans (le_of_eq ?_))
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (add_le_add (hpath' E hE) ((measure_union_le _ _).trans (add_le_add hU1 hU2))).trans ?_
  have hp1 : 0 ≤ Ce * (1 + g) * Real.exp (Ce * md - ce / r.γ) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add hp1 (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact loss_prob hCe hcs0 hcs_e hcs_x hcs_1 hγ0
    (hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    (by linarith) hmd hlg (by
      rw [hN]
      push_cast
      linarith [Nat.floor_le hg])

end Anderson2D.RLists
