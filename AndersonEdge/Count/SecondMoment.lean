module

public import Anderson2D.Plane.Parseval
public import AndersonEdge.Bridge

/-!
# The second spectral moment

The bounded mean of the second moment of the diagonal spectral measure, and the resulting bound on
the total variation of the spectral measure at large energies, as in the proof of
Corollary 9 [cor:global].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

open Filter ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace AndersonEdge

/-! ### Rows of the torus operator and Gaussian means -/

/-- A row of the torus operator (2.2) [eq:model], with `t = ω_x / √M`: its squared norm is at most
`16 + 2 a t + t²`, where `a` is the diagonal hopping entry, and at most `4 + t²` on sides at least
three. -/
private theorem secondMoment_row {l : ℕ} [NeZero l] (x : Site l) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 4 ∧ ∀ (M : ℝ) (ω : Site l → ℝ),
      ∑ i, ‖hamiltonian M ω x i‖ ^ 2 ≤
          16 + 2 * a * (ω x / Real.sqrt M) + (ω x / Real.sqrt M) ^ 2 ∧
        (3 ≤ l → ∑ i, ‖hamiltonian M ω x i‖ ^ 2 ≤ 4 + (ω x / Real.sqrt M) ^ 2) := by
  set d : Fin 4 → Site l := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] with hd
  set A : Site l → ℝ := fun i => ∑ k, if i = x + d k then 1 else 0 with hA
  have hA0 : ∀ i, 0 ≤ A i := fun i => Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  have hA4 : ∑ i, A i = 4 := by
    simp only [hA]
    rw [Finset.sum_comm]
    simp
  have hop : ∀ i, hopping l x i = ((A i : ℝ) : ℂ) := fun i => by
    have h : A i = (if i = x + (1, 0) then 1 else 0) + (if i = x - (1, 0) then 1 else 0) +
        (if i = x + (0, 1) then 1 else 0) + (if i = x - (0, 1) then 1 else 0) := by
      simp only [hA, hd, Fin.sum_univ_four, Matrix.cons_val, ← sub_eq_add_neg]
      congr!
    rw [hopping, Matrix.of_apply, h]
    simp only [Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero]
  have hent : ∀ (M : ℝ) (ω : Site l → ℝ) (i : Site l), hamiltonian M ω x i =
      ((A i + if i = x then ω x / Real.sqrt M else 0 : ℝ) : ℂ) := fun M ω i => by
    rw [hamiltonian, Matrix.add_apply, hop, Matrix.diagonal_apply, Complex.ofReal_add]
    congr 1
    by_cases h : x = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hsq : ∀ (M : ℝ) (ω : Site l → ℝ), ∑ i, ‖hamiltonian M ω x i‖ ^ 2 =
      (∑ i, A i ^ 2) + 2 * A x * (ω x / Real.sqrt M) + (ω x / Real.sqrt M) ^ 2 := by
    intro M ω
    set t := ω x / Real.sqrt M with ht
    have h : ∀ i, ‖hamiltonian M ω x i‖ ^ 2 =
        A i ^ 2 + (if i = x then 2 * A i * t + t ^ 2 else 0) := fun i => by
      rw [hent, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← ht]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [add_assoc]
  refine ⟨A x, hA0 x, ?_, fun M ω => ⟨?_, fun hl => ?_⟩⟩
  · exact hA4 ▸ Finset.single_le_sum (fun i _ => hA0 i) (Finset.mem_univ x)
  · have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := A) fun i _ => hA0 i
    rw [hA4] at h
    rw [hsq]
    linarith
  · have : Fact (1 < l) := ⟨by lia⟩
    have h1 : (1 : ZMod l) ≠ 0 := one_ne_zero
    have h2 : (2 : ZMod l) ≠ 0 := fun h => by
      have h' : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact absurd (Nat.le_of_dvd two_pos h') (by lia)
    have hinj : Function.Injective d := fun i j h => by
      fin_cases i <;> fin_cases j <;>
        simp [hd, Prod.ext_iff, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero,
          one_add_one_eq_two, h1, h1.symm, h2] at h ⊢
    have hd0 : ∀ k, d k ≠ 0 := fun k => by
      fin_cases k <;> simp [hd, Prod.ext_iff, h1]
    have hx : A x = 0 := Finset.sum_eq_zero fun k _ => by simp [hd0 k]
    have hle : ∀ i, A i ≤ 1 := fun i => by
      simp only [hA, Finset.sum_boole]
      refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha b hb => ?_)
      rw [Finset.mem_filter] at ha hb
      exact hinj (add_left_cancel (ha.2.symm.trans hb.2))
    have h : ∑ i, A i ^ 2 ≤ ∑ i, A i :=
      Finset.sum_le_sum fun i _ => by nlinarith [hA0 i, hle i]
    rw [hsq, hx]
    linarith

/-- The mean of `c + 2 a λ g + λ² g²` over a standard Gaussian `g`, with `λ² = M⁻¹`. -/
private theorem secondMoment_gaussian {M c a : ℝ} (hM : 0 < M)
    (h : ∀ g : ℝ, 0 ≤ c + 2 * a * (g / Real.sqrt M) + (g / Real.sqrt M) ^ 2) :
    ∫⁻ g, ENNReal.ofReal (c + 2 * a * (g / Real.sqrt M) + (g / Real.sqrt M) ^ 2)
        ∂gaussianReal 0 1 = ENNReal.ofReal (c + 1 / M) := by
  have h1 : Integrable (fun g : ℝ => g) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h3 : ∫ g, g ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [← variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal,
      variance_fun_id_gaussianReal, NNReal.coe_one]
  have hf : (fun g : ℝ => c + 2 * a * (g / Real.sqrt M) + (g / Real.sqrt M) ^ 2) =
      fun g => c + 2 * a / Real.sqrt M * g + M⁻¹ * g ^ 2 := by
    funext g
    rw [div_pow, Real.sq_sqrt hM.le]
    ring
  have h4 : Integrable (fun g : ℝ => c + 2 * a / Real.sqrt M * g) (gaussianReal 0 1) :=
    (integrable_const c).add (h1.const_mul _)
  have hi : Integrable (fun g : ℝ => c + 2 * a * (g / Real.sqrt M) + (g / Real.sqrt M) ^ 2)
      (gaussianReal 0 1) := by
    rw [hf]
    exact h4.add (h2.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h), hf,
    integral_add h4 (h2.const_mul _), integral_add (integrable_const c) (h1.const_mul _),
    integral_const_mul, integral_const_mul, integral_id_gaussianReal, h3]
  simp

/-- The mean of `‖H δ_x‖² = 4 + ω_x²/M` over the plane law of (2.2) [eq:model]. -/
private theorem secondMoment_plane_mean {M : ℝ} (hM : 0 < M) (x : Plane) :
    ∫⁻ ω, ENNReal.ofReal (4 + (ω x / Real.sqrt M) ^ 2) ∂planeLaw =
      ENNReal.ofReal (4 + 1 / M) := by
  have hmp : MeasurePreserving (fun ω : Plane → ℝ => ω x) planeLaw (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : Plane => gaussianReal 0 1) x
  rw [hmp.lintegral_comp (f := fun g => ENNReal.ofReal (4 + (g / Real.sqrt M) ^ 2))
    (by fun_prop)]
  have h := secondMoment_gaussian (c := 4) (a := 0) hM fun g => by
    rw [mul_zero, zero_mul, add_zero]
    positivity
  simpa only [mul_zero, zero_mul, add_zero] using h

/-- The mean of the torus row bound `16 + 2 a t + t²` over the torus law of (2.2) [eq:model]. -/
private theorem secondMoment_torus_mean {l : ℕ} [NeZero l] {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a)
    (ha4 : a ≤ 4) (x : Site l) :
    ∫⁻ ω, ENNReal.ofReal (16 + 2 * a * (ω x / Real.sqrt M) + (ω x / Real.sqrt M) ^ 2)
        ∂noiseLaw l = ENNReal.ofReal (16 + 1 / M) := by
  have hmp : MeasurePreserving (fun ω : Site l → ℝ => ω x) (noiseLaw l) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Site l => gaussianReal 0 1) x
  rw [hmp.lintegral_comp
    (f := fun g => ENNReal.ofReal (16 + 2 * a * (g / Real.sqrt M) + (g / Real.sqrt M) ^ 2))
    (by fun_prop)]
  refine secondMoment_gaussian hM fun g => ?_
  nlinarith [sq_nonneg (g / Real.sqrt M + a)]

/-- The last step of both bounds at large energies: a mean at most `(c + M⁻¹) / F²` with `c ≤ 16`
and `M ≥ 1` is at most `17 / F²`. -/
private theorem secondMoment_far {M F c : ℝ} (hM : 1 ≤ M) (hF : 0 < F) (hc0 : 0 ≤ c)
    (hc : c ≤ 16) :
    ENNReal.ofReal (1 / (2 * F ^ 2)) *
        (ENNReal.ofReal (c + 1 / M) + ENNReal.ofReal (c + 1 / M)) ≤
      ENNReal.ofReal (17 / F ^ 2) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have h1 : 1 / M ≤ 1 := (div_le_one hM0).2 hM
  have h0 : 0 ≤ c + 1 / M := by positivity
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 1 / (2 * F ^ 2) * (c + 1 / M + (c + 1 / M)) = (c + 1 / M) / F ^ 2 := by ring
    _ ≤ 17 / F ^ 2 := by gcongr; linarith

/-! ### Integrals against the plane kernel as limits of torus sums -/

/-- The diagonal kernel `μ_xx` of (2.18) [main:variation] integrates as its variation. -/
private theorem secondMoment_integral_diag (M : ℝ) (ω : Plane → ℝ) (x : Plane) (f : ℝ →ᵇ ℂ) :
    (Anderson2D.spectralKernel M ω x x).integral f (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ v, f v ∂(Anderson2D.spectralKernel M ω x x).variation := by
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω x x)
  refine (f.integrable (Anderson2D.spectralKernel M ω x x).variation).induction
    (P := fun g => (Anderson2D.spectralKernel M ω x x).integral g (ContinuousLinearMap.mul ℝ ℂ) =
      ∫ v, g v ∂(Anderson2D.spectralKernel M ω x x).variation) ?_ ?_ ?_ ?_
  · intro c s hs _
    rw [VectorMeasure.integral_indicator_const c hs, integral_indicator_const c hs,
      (Anderson2D.spectralKernel_diag M ω x).2 s hs]
    simp [Measure.real, mul_comm]
  · intro g k _ hg hk hPg hPk
    rw [VectorMeasure.integral_add hg hk, hPg, hPk, integral_add' hg hk]
  · exact isClosed_eq VectorMeasure.continuous_integral continuous_integral
  · intro g k hgk _ hPg
    rw [← VectorMeasure.integral_congr_ae hgk, hPg, integral_congr_ae hgk]

/-- The sums `∑_j φ(v_j) |U_xj|²` of eigenframes on the centred tori converge to the integral of `φ`
against the variation of `μ_xx`, the kernel of (2.18) [main:variation]. -/
private theorem secondMoment_tendsto {M : ℝ} {ω : Plane → ℝ} {v : ∀ n : ℕ, Site (n + 1) → ℝ}
    {U : ∀ n : ℕ, Matrix (Site (n + 1)) (Site (n + 1)) ℂ}
    (hU : ∀ n, (U n).conjTranspose * U n = 1)
    (hH : ∀ n, hamiltonian M (Anderson2D.planeSquare (n + 1) ω 0) * U n =
      U n * Matrix.diagonal (fun j => (v n j : ℂ))) (φ : ℝ →ᵇ ℝ) (x : Plane) :
    Tendsto (fun n => ∑ j, φ (v n j) * ‖U n (Anderson2D.torusSite (n + 1) x) j‖ ^ 2) atTop
      (𝓝 (∫ e, φ e ∂(Anderson2D.spectralKernel M ω x x).variation)) := by
  set f : ℝ →ᵇ ℂ := φ.comp Complex.ofReal Complex.isometry_ofReal.lipschitzWith with hf
  have h := Anderson2D.construct_tendsto_frameIntegral M ω v U hU hH f x x
  have hint : ∫ e, f e ∂(Anderson2D.spectralKernel M ω x x).variation =
      ((∫ e, φ e ∂(Anderson2D.spectralKernel M ω x x).variation : ℝ) : ℂ) := integral_ofReal
  rw [secondMoment_integral_diag, hint] at h
  refine ((Complex.continuous_re.tendsto _).comp h).congr fun n => ?_
  simp only [Function.comp_apply, Anderson2D.frameIntegral, Anderson2D.atomEntry, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    show f (v n j) = ((φ (v n j) : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `|∫ φ dμ_yx| ≤ (t ∫ φ dμ_xx + t⁻¹ ∫ φ dμ_yy) / 2` for a bounded continuous `φ ≥ 0` and `t > 0`,
for the kernel of (2.18) [main:variation]. -/
private theorem secondMoment_integral_le (M : ℝ) (ω : Plane → ℝ) (x y : Plane) (φ : ℝ →ᵇ ℝ)
    (hφ : ∀ v, 0 ≤ φ v) {t : ℝ} (ht : 0 < t) :
    ‖(Anderson2D.spectralKernel M ω y x).integral (fun v => (φ v : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ)‖ ≤
      t / 2 * ∫ v, φ v ∂(Anderson2D.spectralKernel M ω x x).variation +
        1 / (2 * t) * ∫ v, φ v ∂(Anderson2D.spectralKernel M ω y y).variation := by
  choose v U hU hH using fun n : ℕ =>
    Anderson2D.construct_exists_frame M (Anderson2D.planeSquare (n + 1) ω 0)
  set f : ℝ →ᵇ ℂ := φ.comp Complex.ofReal Complex.isometry_ofReal.lipschitzWith with hf
  have h := Anderson2D.construct_tendsto_frameIntegral M ω v U hU hH f x y
  have hx := secondMoment_tendsto hU hH φ x
  have hy := secondMoment_tendsto hU hH φ y
  refine le_of_tendsto_of_tendsto' h.norm ((hx.const_mul (t / 2)).add (hy.const_mul (1 / (2 * t))))
    fun n => ?_
  rw [Anderson2D.frameIntegral, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun j _ => ?_
  have hn : ‖f (v n j)‖ = φ (v n j) := by
    rw [show f (v n j) = ((φ (v n j) : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (hφ _)]
  rw [norm_mul, Anderson2D.atomEntry, norm_mul, norm_star, hn]
  set a := ‖U n (Anderson2D.torusSite (n + 1) x) j‖
  set b := ‖U n (Anderson2D.torusSite (n + 1) y) j‖
  have key : b * a ≤ t / 2 * a ^ 2 + 1 / (2 * t) * b ^ 2 := by
    have e : t / 2 * a ^ 2 + 1 / (2 * t) * b ^ 2 - b * a = (t * a - b) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (t * a - b) ^ 2 / (2 * t) := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left key (hφ (v n j))]

/-- A complex measure whose integrals of the bounded continuous `φ ≥ 0` are bounded by those against
a finite measure `ρ` is bounded by `ρ` on every Borel set. -/
private theorem secondMoment_norm_le (μ : ComplexMeasure ℝ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (h : ∀ φ : ℝ →ᵇ ℝ, (∀ v, 0 ≤ φ v) →
      ‖μ.integral (fun v => (φ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)‖ ≤ ∫ v, φ v ∂ρ)
    {E : Set ℝ} (hE : MeasurableSet E) : ‖μ E‖ ≤ ρ.real E := by
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation μ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set σ := μ.variation + ρ with hσ
  set χ : ℝ → ℝ := E.indicator fun _ => 1 with hχ
  have hχm : MemLp χ 1 σ :=
    memLp_indicator_const 1 hE.nullMeasurableSet 1 (Or.inr (measure_ne_top σ E))
  obtain ⟨g, hg, hgm⟩ := hχm.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
    (ε := ENNReal.ofReal ε) (by simpa using hε)
  -- the approximant cut off to values in `[0, 1]`
  set φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun v => min (max (g v) 0) 1) (by fun_prop) 1 (fun v => by
      rw [Real.norm_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
      exact min_le_right _ _) with hφ
  have hφv : ∀ v, φ v = min (max (g v) 0) 1 := fun _ => rfl
  have hφ0 : ∀ v, 0 ≤ φ v := fun v => le_min (le_max_right _ _) zero_le_one
  have hχg : Integrable (fun v => χ v - g v) σ :=
    (hχm.integrable le_rfl).sub (hgm.integrable le_rfl)
  have hχφ : Integrable (fun v => χ v - φ v) σ :=
    (hχm.integrable le_rfl).sub (φ.integrable σ)
  have hdist : ∫ v, ‖χ v - φ v‖ ∂σ ≤ ε := by
    have h1 : ∫ v, ‖χ v - g v‖ ∂σ ≤ ε := by
      rw [integral_norm_eq_lintegral_eNorm hχg.1]
      refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm hχg.1]
      exact hg
    refine le_trans (integral_mono hχφ.norm hχg.norm fun v => ?_) h1
    have hχv : χ v = 0 ∨ χ v = 1 := by
      by_cases hv : v ∈ E <;> simp [hχ, hv]
    simp only [Real.norm_eq_abs, hφv]
    rcases hχv with h0 | h0 <;> rw [h0]
    · rw [zero_sub, zero_sub, abs_neg, abs_neg,
        abs_of_nonneg (le_min (le_max_right (g v) 0) zero_le_one)]
      exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
    · rw [abs_of_nonneg (sub_nonneg.2 (min_le_right _ _))]
      rcases le_total (g v) 1 with h1' | h1'
      · rw [min_eq_left (max_le h1' zero_le_one)]
        exact (sub_le_sub_left (le_max_left _ _) _).trans (le_abs_self _)
      · rw [min_eq_right (h1'.trans (le_max_left _ _)), sub_self]
        exact abs_nonneg _
  have hsplit : ∫ v, ‖χ v - φ v‖ ∂μ.variation + ∫ v, ‖χ v - φ v‖ ∂ρ ≤ ε := by
    rw [← integral_add_measure (hχφ.norm.mono_measure (Measure.le_add_right le_rfl))
      (hχφ.norm.mono_measure (Measure.le_add_left le_rfl))]
    exact hdist
  -- the two sides of the difference
  have hi1 : μ.Integrable (fun v => (χ v : ℂ)) :=
    (hχφ.mono_measure (Measure.le_add_right le_rfl) |>.add (φ.integrable _)).ofReal.congr
      (Eventually.of_forall fun v => by simp)
  have hi2 : μ.Integrable (fun v => (φ v : ℂ)) := (φ.integrable _).ofReal
  have hμE : μ.integral (fun v => (χ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) = μ E := by
    have e : (fun v => (χ v : ℂ)) = E.indicator fun _ => (1 : ℂ) := by
      funext v
      by_cases hv : v ∈ E <;> simp [hχ, hv]
    rw [e, VectorMeasure.integral_indicator_const (1 : ℂ) hE]
    simp
  have hdiff : ‖μ E - μ.integral (fun v => (φ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ)‖ ≤
      ∫ v, ‖χ v - φ v‖ ∂μ.variation := by
    rw [← hμE, ← VectorMeasure.integral_fun_sub hi1 hi2]
    refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
    have e : ∀ v, ‖(χ v : ℂ) - (φ v : ℂ)‖ = ‖χ v - φ v‖ := fun v => by
      rw [← Complex.ofReal_sub, Complex.norm_real]
    simp only [e]
    exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hρ : ∫ v, φ v ∂ρ ≤ ρ.real E + ∫ v, ‖χ v - φ v‖ ∂ρ := by
    have hχρ : Integrable χ ρ := (integrable_const (1 : ℝ)).indicator hE
    have hnρ : Integrable (fun v => ‖χ v - φ v‖) ρ := (hχρ.sub (φ.integrable ρ)).norm
    rw [show ρ.real E = ∫ v, χ v ∂ρ from (integral_indicator_one hE).symm,
      ← integral_add hχρ hnρ]
    refine integral_mono (φ.integrable ρ) (hχρ.add hnρ) fun v => ?_
    have := neg_le_abs (χ v - φ v)
    rw [Real.norm_eq_abs]
    linarith
  have htri := norm_le_norm_sub_add (μ E)
    (μ.integral (fun v => (φ v : ℂ)) (ContinuousLinearMap.mul ℝ ℂ))
  have hφi := h φ hφ0
  linarith

/-- `|μ_yx|(J) ≤ (t μ_xx(J) + t⁻¹ μ_yy(J)) / 2` for every Borel `J` and `t > 0`, for the kernel of
(2.18) [main:variation]. -/
private theorem secondMoment_variation_le (M : ℝ) (ω : Plane → ℝ) (x y : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) {t : ℝ} (ht : 0 < t) :
    (Anderson2D.spectralKernel M ω y x).variation J ≤
      ENNReal.ofReal (t / 2) * (Anderson2D.spectralKernel M ω x x).variation J +
        ENNReal.ofReal (1 / (2 * t)) * (Anderson2D.spectralKernel M ω y y).variation J := by
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω x x)
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω y y)
  set ρ : Measure ℝ :=
    ENNReal.ofReal (t / 2) • (Anderson2D.spectralKernel M ω x x).variation +
      ENNReal.ofReal (1 / (2 * t)) • (Anderson2D.spectralKernel M ω y y).variation with hρ
  have : IsFiniteMeasure (ENNReal.ofReal (t / 2) •
      (Anderson2D.spectralKernel M ω x x).variation) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal (1 / (2 * t)) •
      (Anderson2D.spectralKernel M ω y y).variation) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hρJ : ρ J = ENNReal.ofReal (t / 2) * (Anderson2D.spectralKernel M ω x x).variation J +
      ENNReal.ofReal (1 / (2 * t)) * (Anderson2D.spectralKernel M ω y y).variation J := by
    simp [hρ]
  rw [← hρJ]
  refine VectorMeasure.variation_apply_le_of_forall_eNorm_le hJ fun E hE _ => ?_
  have h := secondMoment_norm_le (Anderson2D.spectralKernel M ω y x) ρ (fun φ hφ => ?_) hE
  · rw [← ofReal_norm, ← ofReal_measureReal (measure_ne_top ρ E)]
    exact ENNReal.ofReal_le_ofReal h
  · refine (secondMoment_integral_le M ω x y φ hφ ht).trans_eq ?_
    rw [hρ, integral_add_measure (φ.integrable _) (φ.integrable _), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]

/-- Optimizing `V ≤ (t a + t⁻¹ b) / 2` over `t > 0` gives `V² ≤ a b`. -/
private theorem secondMoment_sq_le {V a b : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → V ≤ t / 2 * a + 1 / (2 * t) * b) : V ^ 2 ≤ a * b := by
  rcases hV.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]
    exact mul_nonneg ha hb
  rcases ha.eq_or_lt with h1 | h1
  · have h2 := h ((b + 1) / V) (by positivity)
    have e : 1 / (2 * ((b + 1) / V)) * b = V * b / (2 * (b + 1)) := by
      field_simp
    rw [← h1, mul_zero, zero_add, e, le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_pos h0 (show 0 < b + 2 by linarith)]
  · have h2 := h (V / a) (by positivity)
    have e : V / a / 2 * a + 1 / (2 * (V / a)) * b = (V ^ 2 + a * b) / (2 * V) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at h2
    nlinarith

/-! ### The second moment on the plane -/

/-- `∫ v² μ_xx(dv) ≤ ‖H δ_x‖² = 4 + t_x²` on the plane, for every sample; used for
Corollary 9 [cor:global]. -/
theorem lintegral_sq_planeKernel_le (M : ℝ) (ω : Plane → ℝ) (x : Plane) :
    ∫⁻ v, ENNReal.ofReal (v ^ 2) ∂(planeKernel M ω x x).variation ≤
      ENNReal.ofReal (4 + (ω x / Real.sqrt M) ^ 2) := by
  rw [planeKernel_eq]
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω x x)
  have hn : ∀ n : ℕ, ∫⁻ v, ENNReal.ofReal (min (v ^ 2) n)
      ∂(Anderson2D.spectralKernel M ω x x).variation ≤
      ENNReal.ofReal (4 + (ω x / Real.sqrt M) ^ 2) := fun n => by
    set φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun v => min (v ^ 2) n) (by fun_prop) n (fun v => by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg v) n.cast_nonneg)]
        exact min_le_right _ _) with hφ
    have hφv : ∀ v, φ v = min (v ^ 2) n := fun _ => rfl
    simp only [← hφv]
    rw [← ofReal_integral_eq_lintegral_ofReal (φ.integrable _)
      (Eventually.of_forall fun v => le_min (sq_nonneg v) n.cast_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    choose v U hU hH using fun m : ℕ =>
      Anderson2D.construct_exists_frame M (Anderson2D.planeSquare (m + 1) ω 0)
    refine le_of_tendsto (secondMoment_tendsto hU hH φ x) ?_
    filter_upwards [eventually_ge_atTop (2 * Anderson2D.planeDist x 0 + 2)] with m hm
    have hx : 2 * Anderson2D.planeDist x 0 < m + 1 := by lia
    obtain ⟨a, -, -, hrow⟩ := secondMoment_row (Anderson2D.torusSite (m + 1) x)
    have h := (hrow M (Anderson2D.planeSquare (m + 1) ω 0)).2 (by lia)
    rw [Anderson2D.coupling_planeSquare ω hx] at h
    refine le_trans ?_ h
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      (Anderson2D.construct_second_moment (hU m) (hH m) _).le
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hsup : ∀ v : ℝ, ⨆ n : ℕ, ENNReal.ofReal (min (v ^ 2) n) = ENNReal.ofReal (v ^ 2) :=
    fun v => by
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (v ^ 2)
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  simp only [← hsup]
  refine (lintegral_iSup (f := fun (n : ℕ) (v : ℝ) => ENNReal.ofReal (min (v ^ 2) n))
    (fun n => by fun_prop) (fun a b hab v =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hab)))).trans_le (iSup_le hn)

/-! ### States on a torus -/

/-- At every eigenvalue `e` of a torus, degenerate ones included, a unit eigenvector `ψ` has
`|ψ(x)|² ≤ ∑_{v_j = e} |U_xj|²` in every orthonormal eigenframe. -/
private theorem secondMoment_state_le {l : ℕ} [NeZero l] {M : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : U.conjTranspose * U = 1)
    (hH : hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ))) {e : ℝ}
    {ψ : Site l → ℂ} (hψ : TorusState M ω e ψ) (x : Site l) :
    ‖ψ x‖ ^ 2 ≤ ∑ j, if v j = e then ‖U x j‖ ^ 2 else 0 := by
  obtain ⟨hψ, hn⟩ := hψ
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hH' : U.conjTranspose * hamiltonian M ω =
      Matrix.diagonal (fun j => (v j : ℂ)) * U.conjTranspose := by
    calc U.conjTranspose * hamiltonian M ω
        = U.conjTranspose * (hamiltonian M ω * U) * U.conjTranspose := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
      _ = _ := by rw [hH, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  set w := U.conjTranspose.mulVec ψ with hw
  have h1 : ∀ k, v k ≠ e → w k = 0 := fun k hk => by
    have h := congrFun (congrArg U.conjTranspose.mulVec hψ) k
    rw [Matrix.mulVec_mulVec, hH', ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      Matrix.mulVec_smul] at h
    by_contra hc
    exact hk (by exact_mod_cast mul_right_cancel₀ hc h)
  have h2 : U.mulVec w = ψ := by rw [hw, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  have h3 : ∑ j, ‖w j‖ ^ 2 = 1 := by
    have hc : ∀ u : Site l → ℂ, dotProduct (star u) u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := fun u => by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    have h : dotProduct (star w) w = dotProduct (star ψ) ψ := by
      conv_lhs => arg 1; rw [hw, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.dotProduct_mulVec, h2]
    rw [hc, hc, Complex.ofReal_inj] at h
    rw [h, hn]
  set s : Finset (Site l) := Finset.univ.filter fun j => v j = e with hs
  have h4 : ψ x = ∑ j ∈ s, U x j * w j := by
    rw [← h2, Matrix.mulVec, dotProduct, hs, Finset.sum_filter_of_ne]
    intro j _ hj
    by_contra hc
    exact hj (by rw [h1 j hc, mul_zero])
  have h5 : ‖ψ x‖ ≤ ∑ j ∈ s, ‖U x j‖ * ‖w j‖ := by
    rw [h4]
    exact norm_sum_le_of_le _ fun j _ => (norm_mul _ _).le
  have h6 : ∑ j ∈ s, ‖w j‖ ^ 2 ≤ 1 :=
    h3 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => sq_nonneg _
  rw [← Finset.sum_filter]
  calc ‖ψ x‖ ^ 2 ≤ (∑ j ∈ s, ‖U x j‖ * ‖w j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    _ ≤ (∑ j ∈ s, ‖U x j‖ ^ 2) * ∑ j ∈ s, ‖w j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ∑ j ∈ s, ‖U x j‖ ^ 2 :=
      mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) h6

/-- A sum over states in (2.4) [eq:intensity] whose weight at the eigenvalue `e` is at most
`∑_{v_j = e} c_j` is at most `∑_j c_j`. -/
private theorem secondMoment_torusSum_le {l : ℕ} [NeZero l] {M : ℝ} {J : Set ℝ}
    {g : ℝ → (Site l → ℂ) → ℝ≥0∞} {ω : Site l → ℝ} (v : Site l → ℝ) (c : Site l → ℝ≥0∞)
    (h : ∀ e ψ, e ∈ J → TorusState M ω e ψ → g e ψ ≤ ∑ j, if v j = e then c j else 0) :
    torusSum M J g ω ≤ ∑ j, c j := by
  calc torusSum M J g ω ≤ ∑' e : ℝ, ∑ j, if v j = e then c j else 0 :=
        tsum_le_tsum fun e => iSup₂_le fun ψ hψ => h e ψ hψ.1 hψ.2
    _ = ∑ j, ∑' e : ℝ, if v j = e then c j else 0 :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ = ∑ j, c j := Finset.sum_congr rfl fun j _ => by
        simp_rw [eq_comm (a := v j)]
        exact tsum_ite_eq (v j) fun _ => c j

/-! ### The total variation of the kernel -/

/-- `|μ_yx|(J)² ≤ μ_xx(J) μ_yy(J)` for the kernel of (2.18) [main:variation]. -/
theorem planeKernel_variation_sq_le (M : ℝ) (ω : Plane → ℝ) (x y : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    (planeKernel M ω y x).variation J ^ 2 ≤
      (planeKernel M ω x x).variation J * (planeKernel M ω y y).variation J := by
  rw [planeKernel_eq]
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω x x)
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω y y)
  have := Anderson2D.ComplexMeasure.isFiniteMeasure_variation (Anderson2D.spectralKernel M ω y x)
  set V := (Anderson2D.spectralKernel M ω y x).variation J with hV
  set A := (Anderson2D.spectralKernel M ω x x).variation J with hA
  set B := (Anderson2D.spectralKernel M ω y y).variation J with hB
  have hVt : V ≠ ∞ := measure_ne_top _ J
  have hAt : A ≠ ∞ := measure_ne_top _ J
  have hBt : B ≠ ∞ := measure_ne_top _ J
  have key : V.toReal ^ 2 ≤ A.toReal * B.toReal := by
    refine secondMoment_sq_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg fun t ht => ?_
    have h1 : ENNReal.ofReal (t / 2) * A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt
    have h2 : ENNReal.ofReal (1 / (2 * t)) * B ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
      (secondMoment_variation_le M ω x y hJ ht)
    rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  rwa [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top hVt) (ENNReal.mul_ne_top hAt hBt),
    ENNReal.toReal_pow, ENNReal.toReal_mul]

/-- `E |μ_yx|(|E| > F) ≤ 17 F⁻²` on the plane, in the proof of Corollary 9 [cor:global]. -/
theorem lintegral_planeKernel_far_le {M F : ℝ} (hM : 1 ≤ M) (hF : 0 < F) (x y : Plane) :
    ∫⁻ ω, (planeKernel M ω y x).variation {e | F < |e|} ∂planeLaw ≤
      ENNReal.ofReal (17 / F ^ 2) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hF2 : 0 < F ^ 2 := pow_pos hF 2
  have hA : MeasurableSet {e : ℝ | F < |e|} := measurableSet_lt measurable_const measurable_norm
  -- Chebyshev's inequality for a diagonal kernel
  have cheb : ∀ (ω : Plane → ℝ) (z : Plane), (planeKernel M ω z z).variation {e | F < |e|} ≤
      ENNReal.ofReal (4 + (ω z / Real.sqrt M) ^ 2) / ENNReal.ofReal (F ^ 2) := fun ω z => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hF2).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    have hsub : {e : ℝ | F < |e|} ⊆ {v | ENNReal.ofReal (F ^ 2) ≤ ENNReal.ofReal (v ^ 2)} :=
      fun e (he : F < |e|) => ENNReal.ofReal_le_ofReal (by
        rw [← sq_abs e]
        exact pow_le_pow_left₀ hF.le he.le 2)
    refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
    exact (mul_meas_ge_le_lintegral₀ (by fun_prop) _).trans (lintegral_sq_planeKernel_le M ω z)
  have hpt : ∀ ω : Plane → ℝ, (planeKernel M ω y x).variation {e | F < |e|} ≤
      ENNReal.ofReal (1 / (2 * F ^ 2)) *
        (ENNReal.ofReal (4 + (ω x / Real.sqrt M) ^ 2) +
          ENNReal.ofReal (4 + (ω y / Real.sqrt M) ^ 2)) := fun ω => by
    have h := secondMoment_variation_le M ω x y hA one_pos
    rw [← planeKernel_eq, mul_one] at h
    refine h.trans ((add_le_add (mul_le_mul_right (cheb ω x) _)
      (mul_le_mul_right (cheb ω y) _)).trans_eq ?_)
    have e : ENNReal.ofReal (1 / (2 * F ^ 2)) =
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (F ^ 2))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hF2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [e]
    simp only [div_eq_mul_inv]
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
    secondMoment_plane_mean hM0, secondMoment_plane_mean hM0]
  exact secondMoment_far hM hF (by norm_num) (by norm_num)

/-- `E |μ_yx|(|E| > F) ≤ 17 F⁻²` on every torus, in the proof of Corollary 9 [cor:global]. -/
theorem lintegral_torusVar_far_le {l : ℕ} [NeZero l] {M F : ℝ} (hM : 1 ≤ M) (hF : 0 < F)
    (x y : Site l) :
    ∫⁻ ω, torusVar M {e | F < |e|} x y ω ∂noiseLaw l ≤ ENNReal.ofReal (17 / F ^ 2) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hF2 : 0 < F ^ 2 := pow_pos hF 2
  obtain ⟨a, ha0, ha4, hrowa⟩ := secondMoment_row x
  obtain ⟨b, hb0, hb4, hrowb⟩ := secondMoment_row y
  have hpt : ∀ ω : Site l → ℝ, torusVar M {e | F < |e|} x y ω ≤
      ENNReal.ofReal (1 / (2 * F ^ 2)) *
        (ENNReal.ofReal (16 + 2 * a * (ω x / Real.sqrt M) + (ω x / Real.sqrt M) ^ 2) +
          ENNReal.ofReal (16 + 2 * b * (ω y / Real.sqrt M) + (ω y / Real.sqrt M) ^ 2)) := by
    intro ω
    obtain ⟨v, U, hU, hH⟩ := Anderson2D.construct_exists_frame M ω
    have hgx := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hrowa M ω).1
    have hgy := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hrowb M ω).1
    refine (secondMoment_torusSum_le v
      (fun j => ENNReal.ofReal (v j ^ 2 * (‖U x j‖ ^ 2 + ‖U y j‖ ^ 2) / (2 * F ^ 2)))
      fun e ψ he hψ => ?_).trans ?_
    · have h1 := secondMoment_state_le hU hH hψ x
      have h2 := secondMoment_state_le hU hH hψ y
      have he2 : F ^ 2 ≤ e ^ 2 := by
        rw [← sq_abs e]
        exact pow_le_pow_left₀ hF.le (le_of_lt he) 2
      have h3 : ‖ψ x‖ * ‖ψ y‖ ≤ ((∑ j, if v j = e then ‖U x j‖ ^ 2 else 0) +
          ∑ j, if v j = e then ‖U y j‖ ^ 2 else 0) * e ^ 2 / (2 * F ^ 2) := by
        set P := ∑ j, if v j = e then ‖U x j‖ ^ 2 else 0 with hP
        set Q := ∑ j, if v j = e then ‖U y j‖ ^ 2 else 0 with hQ
        have h4 : ‖ψ x‖ * ‖ψ y‖ ≤ (P + Q) / 2 := by
          nlinarith [sq_nonneg (‖ψ x‖ - ‖ψ y‖)]
        have h5 : 0 ≤ P + Q := by
          have := mul_nonneg (norm_nonneg (ψ x)) (norm_nonneg (ψ y))
          linarith
        refine h4.trans ?_
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left he2 h5]
      calc ‖ψ x‖ₑ * ‖ψ y‖ₑ = ENNReal.ofReal (‖ψ x‖ * ‖ψ y‖) := by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        _ ≤ _ := ENNReal.ofReal_le_ofReal h3
        _ = ∑ j, if v j = e then
              ENNReal.ofReal (v j ^ 2 * (‖U x j‖ ^ 2 + ‖U y j‖ ^ 2) / (2 * F ^ 2)) else 0 := by
            rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div,
              ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs <;> positivity]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · rw [hj, mul_comm (e ^ 2)]
            · rw [add_zero, zero_mul, zero_div, ENNReal.ofReal_zero]
    · rw [← ENNReal.ofReal_add hgx hgy, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx : ∑ j, v j ^ 2 * ‖U x j‖ ^ 2 = ∑ i, ‖hamiltonian M ω x i‖ ^ 2 :=
        Anderson2D.construct_second_moment hU hH x
      have hy : ∑ j, v j ^ 2 * ‖U y j‖ ^ 2 = ∑ i, ‖hamiltonian M ω y i‖ ^ 2 :=
        Anderson2D.construct_second_moment hU hH y
      rw [← Finset.sum_div, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hx, hy]
      exact add_le_add (hrowa M ω).1 (hrowb M ω).1
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
    secondMoment_torus_mean hM0 ha0 ha4, secondMoment_torus_mean hM0 hb0 hb4]
  exact secondMoment_far hM hF (by norm_num) le_rfl

end AndersonEdge
