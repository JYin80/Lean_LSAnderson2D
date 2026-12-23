module

public import Anderson2D.Plane.Coupling
public import Anderson2D.Plane.Atom
public import Anderson2D.Plane.Kernel
public import Anderson2D.Plane.Stieltjes
public import Anderson2D.Spectral.Simple
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# The spectral kernel of the plane operator

Every sample has a spectral kernel, the vague limit of the torus spectral measures of the centred
squares, §3 [sec:spectral]; its diagonal, measurability and covariance.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

open Classical in
/-- The spectral kernel of the plane operator, §3 [sec:spectral], chosen when it exists. -/
def spectralKernel (M : ℝ) (ω : Plane → ℝ) : Plane → Plane → ComplexMeasure ℝ :=
  if h : ∃ μ, IsSpectralKernel M ω μ then h.choose else 0

/-- Every spectral kernel is the chosen one. -/
theorem construct_eq {M : ℝ} {ω : Plane → ℝ} {μ : Plane → Plane → ComplexMeasure ℝ}
    (h : IsSpectralKernel M ω μ) : spectralKernel M ω = μ := by
  have h' : ∃ μ, IsSpectralKernel M ω μ := ⟨μ, h⟩
  rw [spectralKernel, dite_eq_left h']
  exact isSpectralKernel_unique h'.choose_spec h

/-! ### Probability measures as complex measures -/

section Density

/-- A probability measure times a unimodular constant has the given measure as variation. -/
private theorem construct_variation (P : ProbabilityMeasure ℝ) {d : ℂ} (hd : ‖d‖ = 1) :
    ((P : Measure ℝ).withDensityᵥ fun _ => d).variation = P := by
  rw [Measure.variation_withDensityᵥ (integrable_const d)]
  have h1 : (fun _ : ℝ => ‖d‖ₑ) = 1 := funext fun _ => by simp [← ofReal_norm, hd]
  rw [h1, withDensity_one]

/-- The integral against a unimodular multiple of a probability measure. -/
private theorem construct_integral (P : ProbabilityMeasure ℝ) {d : ℂ} (hd : ‖d‖ = 1)
    {f : ℝ → ℂ} (hf : Integrable f (P : Measure ℝ)) :
    ((P : Measure ℝ).withDensityᵥ fun _ => d).integral f (ContinuousLinearMap.mul ℝ ℂ) =
      d * ∫ v, f v ∂(P : Measure ℝ) := by
  have hvar := construct_variation P hd
  have hv : ∀ g : ℝ → ℂ, Integrable g (P : Measure ℝ) →
      ((P : Measure ℝ).withDensityᵥ fun _ => d).Integrable g := fun g hg => by
    change Integrable g ((P : Measure ℝ).withDensityᵥ fun _ => d).variation
    rwa [hvar]
  refine hf.induction (P := fun f => ((P : Measure ℝ).withDensityᵥ fun _ => d).integral f
    (ContinuousLinearMap.mul ℝ ℂ) = d * ∫ v, f v ∂(P : Measure ℝ)) ?_ ?_ ?_ ?_
  · intro c s hs _
    rw [VectorMeasure.integral_indicator_const c hs, integral_indicator hs,
      withDensityᵥ_apply (integrable_const d) hs, setIntegral_const, setIntegral_const]
    simp only [ContinuousLinearMap.mul_apply', Complex.real_smul]
    ring
  · intro g k _ hg hk hPg hPk
    rw [VectorMeasure.integral_add (hv g hg) (hv k hk), hPg, hPk, integral_add' hg hk, mul_add]
  · have h1 := VectorMeasure.continuous_integral (μ := (P : Measure ℝ).withDensityᵥ fun _ => d)
      (B := ContinuousLinearMap.mul ℝ ℂ)
    rw [hvar] at h1
    exact isClosed_eq h1 (continuous_const.mul continuous_integral)
  · intro g k hgk _ hPg
    have h1 : g =ᵐ[((P : Measure ℝ).withDensityᵥ fun _ => d).variation] k := by rwa [hvar]
    rw [← VectorMeasure.integral_congr_ae h1, hPg, integral_congr_ae hgk]

end Density

/-! ### The torus spectral measures -/

section Torus

open scoped Matrix ComplexConjugate

variable {l : ℕ} [NeZero l]

/-- The quadratic combination of frame integrals attached to the vector `α δ_x + β δ_y`. -/
def construct_form (f : ℝ → ℂ) (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (α β : ℂ) (x y : Site l) : ℂ :=
  α * conj α * frameIntegral f v U x x + β * conj β * frameIntegral f v U y y +
    α * conj β * frameIntegral f v U y x + conj α * β * frameIntegral f v U x y

/-- The quadratic combination is the integral against the weights `|α U_xj + β U_yj|²`. -/
private theorem construct_form_eq (f : ℝ → ℂ) (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (α β : ℂ) (x y : Site l) :
    construct_form f v U α β x y =
      ∑ j, ((‖α * U x j + β * U y j‖ ^ 2 : ℝ) : ℂ) * f (v j) := by
  simp only [construct_form, frameIntegral, atomEntry, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_add, map_mul, Complex.star_def]
  ring

/-- Orthonormality of the rows of a frame. -/
private theorem construct_frameIntegral_one {U : Matrix (Site l) (Site l) ℂ} (hU : Uᴴ * U = 1)
    (v : Site l → ℝ) (x y : Site l) :
    frameIntegral (fun _ => 1) v U x y = if y = x then 1 else 0 := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have h := congrFun (congrFun hU' y) x
  rw [Matrix.one_apply] at h
  rw [← h, Matrix.mul_apply]
  simp [frameIntegral, atomEntry]

/-- The second moment of the spectral measure at `x` is `‖H δ_x‖²`. -/
theorem construct_second_moment {M : ℝ} {ω : Site l → ℝ} {v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : Uᴴ * U = 1)
    (hH : hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ))) (x : Site l) :
    ∑ j, v j ^ 2 * ‖U x j‖ ^ 2 = ∑ i, ‖hamiltonian M ω x i‖ ^ 2 := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hgen : ∀ A : Matrix (Site l) (Site l) ℂ,
      (A * Aᴴ) x x = ((∑ i, ‖A x i‖ ^ 2 : ℝ) : ℂ) := fun A => by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have h1 : (hamiltonian M ω * U) * (hamiltonian M ω * U)ᴴ =
      hamiltonian M ω * (hamiltonian M ω)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul]
  have h2 := congrFun (congrFun h1 x) x
  rw [hgen, hgen, Complex.ofReal_inj] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hH, Matrix.mul_diagonal, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_comm]

/-- A row of the torus Hamiltonian has squared norm at most `(4 + |ω_x|/√M)²`. -/
theorem construct_row_le (M : ℝ) (ω : Site l → ℝ) (x : Site l) :
    ∑ i, ‖hamiltonian M ω x i‖ ^ 2 ≤ (4 + |ω x / Real.sqrt M|) ^ 2 := by
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_ 2
  have hite : ∀ (p : Prop) [Decidable p], ‖(if p then 1 else 0 : ℂ)‖ = if p then 1 else 0 :=
    fun p _ => by split_ifs <;> simp
  calc ∑ i, ‖hamiltonian M ω x i‖ ≤
      ∑ i, ((((if i = x + (1, 0) then 1 else 0) + (if i = x - (1, 0) then 1 else 0)) +
        (if i = x + (0, 1) then 1 else 0)) + (if i = x - (0, 1) then 1 else 0) +
          (if i = x then |ω x / Real.sqrt M| else 0)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hamiltonian, Matrix.add_apply]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [hopping, Matrix.of_apply]
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
            exact (hite _).le
        · rw [Matrix.diagonal_apply]
          by_cases h : x = i
          · subst h; simp only [ite_true, Complex.norm_real, Real.norm_eq_abs, le_refl]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h), norm_zero]
    _ = 4 + |ω x / Real.sqrt M| := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num

/-- The spectral measure of a unit vector `α δ_x + β δ_y`, with its second-moment tail bound. -/
private theorem construct_exists_measure {M : ℝ} {ω : Site l → ℝ} {v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : Uᴴ * U = 1)
    (hH : hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ))) {α β : ℂ}
    (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {x y : Site l} (hxy : x ≠ y ∨ β = 0) :
    ∃ P : ProbabilityMeasure ℝ,
      (∀ f : ℝ → ℂ, ∫ e, f e ∂(P : Measure ℝ) = construct_form f v U α β x y) ∧
      ∀ R : ℝ, 0 < R → (P : Measure ℝ) {e | R < ‖e‖} ≤
        ENNReal.ofReal (2 * ((4 + |ω x / Real.sqrt M|) ^ 2 +
          (4 + |ω y / Real.sqrt M|) ^ 2) / R ^ 2) := by
  set w : Site l → ℝ := fun j => ‖α * U x j + β * U y j‖ ^ 2 with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => sq_nonneg _
  set P : Measure ℝ := ∑ j, ENNReal.ofReal (w j) • Measure.dirac (v j) with hP
  have hsum : ∑ j, w j = 1 := by
    have h := construct_form_eq (fun _ => 1) v U α β x y
    simp only [construct_form, construct_frameIntegral_one hU, ite_true, mul_one,
      Complex.mul_conj', ← Complex.ofReal_sum] at h
    have h0 : α * conj β * (if x = y then 1 else 0) +
        conj α * β * (if y = x then 1 else 0) = 0 := by
      rcases hxy with h | h
      · simp [h, Ne.symm h]
      · simp [h]
    rw [add_assoc, h0, add_zero] at h
    have h' : ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) = ((∑ j, w j : ℝ) : ℂ) := by
      rw [← h]; push_cast; ring
    rw [← Complex.ofReal_inj.mp h', hαβ]
  have hprob : IsProbabilityMeasure P := ⟨by
    simp only [hP, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw0 j, hsum, ENNReal.ofReal_one]⟩
  refine ⟨⟨P, hprob⟩, fun f => ?_, fun R hR => ?_⟩
  · rw [construct_form_eq]
    change ∫ e, f e ∂P = _
    rw [hP, integral_finsetSum_measure fun j _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 j), Complex.real_smul]
  · change P _ ≤ _
    have hs : MeasurableSet {e : ℝ | R < ‖e‖} := measurableSet_lt measurable_const measurable_norm
    have h1 : P {e : ℝ | R < ‖e‖} ≤ ENNReal.ofReal (∑ j, w j * v j ^ 2 / R ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by have := hw0 j; positivity]
      simp only [hP, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Measure.dirac_apply' _ hs]
      by_cases hj : R < ‖v j‖
      · rw [Set.indicator_of_mem (by exact hj), Pi.one_apply, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc]
        refine le_mul_of_one_le_right (hw0 j) ((one_le_div (by positivity)).2 ?_)
        rw [← sq_abs (v j)]
        exact pow_le_pow_left₀ hR.le hj.le 2
      · rw [Set.indicator_of_notMem (by exact hj), mul_zero]
        exact zero_le
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hα : ‖α‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖β‖]
    have hβ : ‖β‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖α‖]
    have hwle : ∀ j, w j ≤ 2 * (‖U x j‖ ^ 2 + ‖U y j‖ ^ 2) := fun j => by
      have h2 : w j ≤ (‖α‖ * ‖U x j‖ + ‖β‖ * ‖U y j‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) 2
        rw [norm_mul, norm_mul]
      nlinarith [sq_nonneg (‖α‖ * ‖U x j‖ - ‖β‖ * ‖U y j‖),
        mul_le_mul_of_nonneg_right hα (sq_nonneg ‖U x j‖),
        mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖U y j‖)]
    calc ∑ j, w j * v j ^ 2 ≤
        ∑ j, 2 * (v j ^ 2 * ‖U x j‖ ^ 2 + v j ^ 2 * ‖U y j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => by
            nlinarith [mul_le_mul_of_nonneg_right (hwle j) (sq_nonneg (v j))]
      _ = 2 * ((∑ i, ‖hamiltonian M ω x i‖ ^ 2) + ∑ i, ‖hamiltonian M ω y i‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, construct_second_moment hU hH,
            construct_second_moment hU hH]
      _ ≤ _ := by
          have := construct_row_le M ω x
          have := construct_row_le M ω y
          linarith

/-- Every torus Hamiltonian has an orthonormal eigenframe. -/
theorem construct_exists_frame (M : ℝ) (ω : Site l → ℝ) :
    ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ), Uᴴ * U = 1 ∧
      hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ)) := by
  have hH := hamiltonian_isHermitian M ω
  refine ⟨hH.eigenvalues, hH.eigenvectorUnitary,
    Unitary.coe_star_mul_self hH.eigenvectorUnitary, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  have h := congrFun (hH.mulVec_eigenvectorBasis j) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at h
  rw [Matrix.mul_apply, mul_comm]
  exact h

end Torus

/-! ### Weak limits -/

/-- The Stieltjes integrand as a bounded continuous function. -/
def construct_stieltjes {z : ℂ} (hz : z.im ≠ 0) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun v : ℝ => ((v : ℂ) - z)⁻¹)
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ fun v h => hz <| by
      simpa using congrArg Complex.im h) |z.im|⁻¹ fun v => by
    have h1 : |z.im| ≤ ‖(v : ℂ) - z‖ := by
      simpa using Complex.abs_im_le_norm ((v : ℂ) - z)
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.2 hz) h1

/-- A sequence of probability measures with tails `O(R⁻²)` and convergent Stieltjes transforms
converges weakly. -/
private theorem construct_weak_limit (P : ℕ → ProbabilityMeasure ℝ) (C : ℝ)
    (hP : ∀ᶠ n in atTop, ∀ R : ℝ, 0 < R →
      (P n : Measure ℝ) {e | R < ‖e‖} ≤ ENNReal.ofReal (C / R ^ 2))
    (hS : ∀ z : ℂ, z.im ≠ 0 → ∃ s : ℂ, Tendsto (fun n => ∫ v : ℝ, ((v : ℂ) - z)⁻¹
      ∂(P n : Measure ℝ)) atTop (𝓝 s)) :
    ∃ Q : ProbabilityMeasure ℝ, Tendsto P atTop (𝓝 Q) := by
  have htight : IsTightMeasureSet (Set.range fun n => (P n : Measure ℝ)) := by
    refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
    have h0 : Tendsto (fun R : ℝ => ENNReal.ofReal (C / R ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact limsup_le_of_le (h := hP.mono fun n hn => hn R hR)
  have hcomp : IsCompact (closure (Set.range P)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert htight using 1
    ext μ
    simp
  have hmem : ∀ n, P n ∈ closure (Set.range P) := fun n => subset_closure ⟨n, rfl⟩
  obtain ⟨Q, -, hQ⟩ := hcomp.exists_mapClusterPt_of_frequently (l := atTop) (f := P)
    (Frequently.of_forall hmem)
  refine ⟨Q, hcomp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem)
    fun Q' _ hQ' => ?_⟩
  -- cluster points have the same Stieltjes transform
  have hval : ∀ (z : ℂ) (hz : z.im ≠ 0) (s : ℂ), Tendsto (fun n => ∫ v : ℝ, ((v : ℂ) - z)⁻¹
      ∂(P n : Measure ℝ)) atTop (𝓝 s) → ∀ R : ProbabilityMeasure ℝ, MapClusterPt R atTop P →
        ∫ v : ℝ, ((v : ℂ) - z)⁻¹ ∂(R : Measure ℝ) = s := fun z hz s hs R hR => by
    have hc : Continuous fun R : ProbabilityMeasure ℝ => ∫ v, construct_stieltjes hz v
        ∂(R : Measure ℝ) := continuous_iff_continuousAt.2 fun R =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 tendsto_id _
    have h1 := hR.continuousAt_comp hc.continuousAt
    have h2 : Tendsto ((fun R : ProbabilityMeasure ℝ => ∫ v, construct_stieltjes hz v
        ∂(R : Measure ℝ)) ∘ P) atTop (𝓝 s) := hs
    exact eq_of_nhds_neBot (h1.clusterPt.mono h2)
  have hν : (Q' : Measure ℝ).withDensityᵥ (fun _ => (1 : ℂ)) =
      (Q : Measure ℝ).withDensityᵥ fun _ => (1 : ℂ) :=
    ComplexMeasure.ext_of_stieltjes fun z hz => by
      obtain ⟨s, hs⟩ := hS z hz
      have hi : ∀ R : ProbabilityMeasure ℝ,
          Integrable (fun v : ℝ => ((v : ℂ) - z)⁻¹) (R : Measure ℝ) :=
        fun R => (construct_stieltjes hz).integrable _
      rw [construct_integral _ norm_one (hi _), construct_integral _ norm_one (hi _),
        hval z hz s hs _ hQ', hval z hz s hs _ hQ]
  have hv := congrArg VectorMeasure.variation hν
  rw [construct_variation _ norm_one, construct_variation _ norm_one] at hv
  exact Subtype.ext hv

section Limit

open scoped Matrix ComplexConjugate BoundedContinuousFunction

variable {M : ℝ} {ω : Plane → ℝ} {v : ∀ n : ℕ, Site (n + 1) → ℝ}
  {U : ∀ n : ℕ, Matrix (Site (n + 1)) (Site (n + 1)) ℂ}

/-- Weak convergence of the torus spectral measures of `α δ_x + β δ_y`. -/
private theorem construct_form_tendsto (hU : ∀ n, (U n)ᴴ * U n = 1)
    (hH : ∀ n, hamiltonian M (planeSquare (n + 1) ω 0) * U n =
      U n * Matrix.diagonal (fun j => (v n j : ℂ)))
    {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {x y : Plane} (hxy : x ≠ y ∨ β = 0) :
    ∃ Q : ProbabilityMeasure ℝ, ∀ f : ℝ →ᵇ ℂ, Tendsto (fun n =>
      construct_form f (v n) (U n) α β (torusSite (n + 1) x) (torusSite (n + 1) y)) atTop
        (𝓝 (∫ e, f e ∂(Q : Measure ℝ))) := by
  have hev : ∀ᶠ n : ℕ in atTop, ∃ P : ProbabilityMeasure ℝ,
      (∀ f : ℝ → ℂ, ∫ e, f e ∂(P : Measure ℝ) = construct_form f (v n) (U n) α β
        (torusSite (n + 1) x) (torusSite (n + 1) y)) ∧
      ∀ R : ℝ, 0 < R → (P : Measure ℝ) {e | R < ‖e‖} ≤
        ENNReal.ofReal (2 * ((4 + |ω x / Real.sqrt M|) ^ 2 +
          (4 + |ω y / Real.sqrt M|) ^ 2) / R ^ 2) := by
    filter_upwards [eventually_ge_atTop (2 * planeDist x 0),
      eventually_ge_atTop (2 * planeDist y 0)]
      with n hx hy
    have hx' : 2 * planeDist x 0 < n + 1 := by lia
    have hy' : 2 * planeDist y 0 < n + 1 := by lia
    have h := construct_exists_measure (hU n) (hH n) hαβ (x := torusSite (n + 1) x)
      (y := torusSite (n + 1) y)
      (hxy.imp (fun h h' => h ((coupling_torusSite_inj hy' hx').1 h')) id)
    rwa [coupling_planeSquare ω hx', coupling_planeSquare ω hy'] at h
  obtain ⟨P, hP⟩ := hev.choice
  have hlim : ∀ z : ℂ, z.im ≠ 0 → ∀ a b : Plane, ∃ s : ℂ, Tendsto (fun n =>
      frameIntegral (fun e : ℝ => ((e : ℂ) - z)⁻¹) (v n) (U n) (torusSite (n + 1) a)
        (torusSite (n + 1) b)) atTop (𝓝 s) := fun z hz a b => by
    obtain ⟨g, -, hg⟩ := tendsto_torusResolvent M ω hz a
    refine ⟨g b, (hg b).congr fun n => ?_⟩
    rw [coupling_frame_resolvent (hU n) (hH n) hz]
  obtain ⟨Q, hQ⟩ := construct_weak_limit P _ (hP.mono fun n hn => hn.2) fun z hz => by
    obtain ⟨s1, h1⟩ := hlim z hz x x
    obtain ⟨s2, h2⟩ := hlim z hz y y
    obtain ⟨s3, h3⟩ := hlim z hz y x
    obtain ⟨s4, h4⟩ := hlim z hz x y
    exact ⟨_, (((h1.const_mul (α * conj α)).add (h2.const_mul (β * conj β))).add
      (h3.const_mul (α * conj β))).add (h4.const_mul (conj α * β)) |>.congr'
        (hP.mono fun n hn => (hn.1 _).symm)⟩
  refine ⟨Q, fun f => ?_⟩
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hQ f).congr'
    (hP.mono fun n hn => hn.1 _)

/-- The limit of one entry of the torus kernels: a complex measure, which on the diagonal is a
probability measure. -/
private theorem construct_entry (hU : ∀ n, (U n)ᴴ * U n = 1)
    (hH : ∀ n, hamiltonian M (planeSquare (n + 1) ω 0) * U n =
      U n * Matrix.diagonal (fun j => (v n j : ℂ))) (y x : Plane) :
    ∃ ν : ComplexMeasure ℝ, (∀ f : ℝ →ᵇ ℂ, Tendsto (fun n =>
      frameIntegral f (v n) (U n) (torusSite (n + 1) x) (torusSite (n + 1) y)) atTop
        (𝓝 (ν.integral f (ContinuousLinearMap.mul ℝ ℂ)))) ∧
      (x = y → ∃ Q : ProbabilityMeasure ℝ, ν = (Q : Measure ℝ).withDensityᵥ fun _ => (1 : ℂ)) := by
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨Q, hQ⟩ := construct_form_tendsto hU hH (α := 1) (β := 0) (by simp) (x := x) (y := x)
      (Or.inr rfl)
    refine ⟨(Q : Measure ℝ).withDensityᵥ fun _ => (1 : ℂ), fun f => ?_, fun _ => ⟨Q, rfl⟩⟩
    rw [construct_integral _ norm_one (f.integrable _), one_mul]
    refine (hQ f).congr fun n => ?_
    simp [construct_form]
  · -- polarization over the fourth roots of unity
    set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hs
    have hs2 : s * s = 1 / 2 := by
      rw [hs, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hsn : ‖s‖ ^ 2 = 1 / 2 := by
      rw [sq, ← norm_mul, hs2]; norm_num
    have hsc : conj s = s := by rw [hs, Complex.conj_ofReal]
    have key : ∀ c : ℂ, ‖c‖ = 1 → ∃ Q : ProbabilityMeasure ℝ, ∀ f : ℝ →ᵇ ℂ, Tendsto (fun n =>
        construct_form f (v n) (U n) s (s * c) (torusSite (n + 1) x) (torusSite (n + 1) y)) atTop
          (𝓝 (∫ e, f e ∂(Q : Measure ℝ))) := fun c hc =>
      construct_form_tendsto hU hH (by rw [norm_mul, hc, mul_one, hsn]; norm_num) (Or.inl hxy)
    have hI : ‖Complex.I‖ = 1 := Complex.norm_I
    have h1 : ‖(-1 : ℂ)‖ = 1 := by simp
    have hI' : ‖-Complex.I‖ = 1 := by simp
    obtain ⟨Q0, h0⟩ := key 1 norm_one
    obtain ⟨Q1, hQ1⟩ := key Complex.I hI
    obtain ⟨Q2, hQ2⟩ := key (-1) h1
    obtain ⟨Q3, hQ3⟩ := key (-Complex.I) hI'
    let ν : ProbabilityMeasure ℝ → ℂ → ComplexMeasure ℝ := fun Q d =>
      (Q : Measure ℝ).withDensityᵥ fun _ => d
    have hint : ∀ (Q : ProbabilityMeasure ℝ) {d : ℂ}, ‖d‖ = 1 → ∀ f : ℝ →ᵇ ℂ,
        (ν Q d).Integrable f := fun Q d hd f => f.integrable _
    refine ⟨(1 / 2 : ℝ) • (ν Q0 1 + ν Q1 (-Complex.I) + ν Q2 (-1) + ν Q3 Complex.I),
      fun f => ?_, fun h => absurd h hxy⟩
    rw [VectorMeasure.integral_smul_vectorMeasure,
      VectorMeasure.integral_add_vectorMeasure (((hint Q0 norm_one f).add_vectorMeasure
        (hint Q1 hI' f)).add_vectorMeasure (hint Q2 h1 f)) (hint Q3 hI f),
      VectorMeasure.integral_add_vectorMeasure ((hint Q0 norm_one f).add_vectorMeasure
        (hint Q1 hI' f)) (hint Q2 h1 f),
      VectorMeasure.integral_add_vectorMeasure (hint Q0 norm_one f) (hint Q1 hI' f),
      construct_integral _ norm_one (f.integrable _), construct_integral _ hI' (f.integrable _),
      construct_integral _ h1 (f.integrable _), construct_integral _ hI (f.integrable _),
      Complex.real_smul]
    refine ((((((h0 f).const_mul 1).add ((hQ1 f).const_mul (-Complex.I))).add
      ((hQ2 f).const_mul (-1))).add ((hQ3 f).const_mul Complex.I)).const_mul _).congr fun n => ?_
    simp only [construct_form, map_mul, map_neg, map_one, Complex.conj_I, hsc]
    push_cast
    set A := frameIntegral f (v n) (U n) (torusSite (n + 1) x) (torusSite (n + 1) y)
    set B := frameIntegral f (v n) (U n) (torusSite (n + 1) y) (torusSite (n + 1) x)
    linear_combination (2 * A) * hs2 + (s * s * (B - A)) * Complex.I_sq

/-- §3 [sec:spectral], for eigenframes that need not be simple: the entries of the torus kernels
converge, on every bounded continuous function, to those of one spectral kernel, whose diagonal
entries are probability measures. -/
private theorem construct_kernel (hU : ∀ n, (U n)ᴴ * U n = 1)
    (hH : ∀ n, hamiltonian M (planeSquare (n + 1) ω 0) * U n =
      U n * Matrix.diagonal (fun j => (v n j : ℂ))) :
    ∃ μ : Plane → Plane → ComplexMeasure ℝ, IsSpectralKernel M ω μ ∧
      (∀ (f : ℝ →ᵇ ℂ) (x y : Plane), Tendsto (fun n =>
        frameIntegral f (v n) (U n) (torusSite (n + 1) x) (torusSite (n + 1) y)) atTop
          (𝓝 ((μ y x).integral f (ContinuousLinearMap.mul ℝ ℂ)))) ∧
      ∀ x, ∃ Q : ProbabilityMeasure ℝ,
        μ x x = (Q : Measure ℝ).withDensityᵥ fun _ => (1 : ℂ) := by
  choose μ hμ hd using construct_entry hU hH
  refine ⟨μ, fun x z hz => ?_, fun f x y => hμ y x f, fun x => hd x x rfl⟩
  obtain ⟨g, hg, hlim⟩ := tendsto_torusResolvent M ω hz x
  have h : (fun y => (μ y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹)
      (ContinuousLinearMap.mul ℝ ℂ)) = g := funext fun y =>
    tendsto_nhds_unique (hμ y x (construct_stieltjes hz)) ((hlim y).congr fun n =>
      (coupling_frame_resolvent (hU n) (hH n) hz _ _).symm)
  rw [h]
  exact hg

end Limit

/-- §3 [sec:spectral]: the plane operator of every sample has a spectral kernel. -/
theorem isSpectralKernel_spectralKernel (M : ℝ) (ω : Plane → ℝ) :
    IsSpectralKernel M ω (spectralKernel M ω) := by
  choose v U hU hH using fun n : ℕ => construct_exists_frame M (planeSquare (n + 1) ω 0)
  obtain ⟨μ, hμ, -⟩ := construct_kernel hU hH
  rwa [construct_eq hμ]

/-- The diagonal spectral measures are probability measures. -/
theorem spectralKernel_diag (M : ℝ) (ω : Plane → ℝ) (x : Plane) :
    (spectralKernel M ω x x).variation Set.univ = 1 ∧
      ∀ s : Set ℝ, MeasurableSet s →
        spectralKernel M ω x x s = (((spectralKernel M ω x x).variation s).toReal : ℂ) := by
  choose v U hU hH using fun n : ℕ => construct_exists_frame M (planeSquare (n + 1) ω 0)
  obtain ⟨μ, hμ, -, hd⟩ := construct_kernel hU hH
  obtain ⟨Q, hQ⟩ := hd x
  rw [construct_eq hμ, hQ, construct_variation Q norm_one]
  refine ⟨measure_univ, fun s hs => ?_⟩
  rw [withDensityᵥ_apply (integrable_const _) hs, setIntegral_const, Complex.real_smul, mul_one]
  rfl

/-- §3 [sec:spectral]: along the centred tori the frame integrals of a bounded continuous
function converge to its plane integral, for orthonormal eigenframes that need not be simple. -/
theorem construct_tendsto_frameIntegral (M : ℝ) (ω : Plane → ℝ)
    (v : ∀ n : ℕ, Site (n + 1) → ℝ) (U : ∀ n : ℕ, Matrix (Site (n + 1)) (Site (n + 1)) ℂ)
    (hU : ∀ n, (U n).conjTranspose * U n = 1)
    (hH : ∀ n, hamiltonian M (planeSquare (n + 1) ω 0) * U n =
      U n * Matrix.diagonal (fun j => (v n j : ℂ)))
    (f : BoundedContinuousFunction ℝ ℂ) (x y : Plane) :
    Tendsto (fun n => frameIntegral f (v n) (U n) (torusSite (n + 1) x) (torusSite (n + 1) y))
      atTop (𝓝 ((spectralKernel M ω y x).integral f (ContinuousLinearMap.mul ℝ ℂ))) := by
  obtain ⟨μ, hμ, hlim, -⟩ := construct_kernel hU hH
  rw [construct_eq hμ]
  exact hlim f x y

/-! ### Measurability in the sample -/

section Measurability

open ProbabilityTheory
open scoped NNReal BoundedContinuousFunction

/-- The torus resolvent entries are continuous in the energy and the plane sample. -/
private theorem construct_continuous_resolvent (M : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ)
    (i s : Site (n + 1)) :
    Continuous fun p : ℝ × (Plane → ℝ) => (hamiltonian M (planeSquare (n + 1) p.2 0) -
      ((p.1 : ℂ) + (γ : ℂ) * Complex.I) •
        (1 : Matrix (Site (n + 1)) (Site (n + 1)) ℂ))⁻¹ i s := by
  set A : ℝ × (Plane → ℝ) → Matrix (Site (n + 1)) (Site (n + 1)) ℂ := fun p =>
    hamiltonian M (planeSquare (n + 1) p.2 0) -
      ((p.1 : ℂ) + (γ : ℂ) * Complex.I) • (1 : Matrix (Site (n + 1)) (Site (n + 1)) ℂ) with hA
  have hAc : Continuous A := by
    have hz : Continuous fun p : ℝ × (Plane → ℝ) => (p.1 : ℂ) + (γ : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp continuous_fst).add continuous_const
    refine Continuous.sub (continuous_const.add (Continuous.matrix_diagonal
      (continuous_pi fun i => ?_))) (hz.smul continuous_const)
    exact Complex.continuous_ofReal.comp
      (((continuous_apply _).comp continuous_snd).div_const _)
  have hdet : ∀ p, (A p).det ≠ 0 := fun p =>
    (coupling_isUnit_det M (planeSquare (n + 1) p.2 0) (by simpa using hγ)).ne_zero
  have h : (fun p => (A p)⁻¹ i s) = fun p => ((A p).det)⁻¹ * (A p).adjugate i s := by
    funext p
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  change Continuous fun p => (A p)⁻¹ i s
  rw [h]
  exact (hAc.matrix_det.inv₀ hdet).mul (hAc.matrix_adjugate.matrix_elem i s)

/-- The Stieltjes transforms of the kernel are jointly measurable in the energy and the sample. -/
private theorem construct_measurable_stieltjes (M : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (x y : Plane) :
    Measurable fun p : ℝ × (Plane → ℝ) => (spectralKernel M p.2 y x).integral
      (fun v : ℝ => ((v : ℂ) - ((p.1 : ℂ) + (γ : ℂ) * Complex.I))⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ) := by
  refine measurable_of_tendsto_metrizable
    (fun n => (construct_continuous_resolvent M hγ n (torusSite (n + 1) y)
      (torusSite (n + 1) x)).measurable) (tendsto_pi_nhds.2 fun p => ?_)
  have hz : ((p.1 : ℂ) + (γ : ℂ) * Complex.I).im ≠ 0 := by simpa using hγ
  obtain ⟨g, hg, hlim⟩ := tendsto_torusResolvent M p.2 hz x
  have h := congrFun (hg.unique hz (isSpectralKernel_spectralKernel M p.2 x _ hz)) y
  exact h ▸ hlim y

/-- The Poisson means of the kernel are measurable in the sample. -/
private theorem construct_measurable_poisson (M : ℝ) (φ : ℝ →ᵇ ℂ) {γ : ℝ≥0} (hγ : γ ≠ 0)
    (x y : Plane) :
    Measurable fun ω => (spectralKernel M ω y x).integral
      (fun v : ℝ => ∫ E, (cauchyPDFReal v γ E : ℂ) * φ E) (ContinuousLinearMap.mul ℝ ℂ) := by
  have hγ' : (γ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hγ
  simp only [ComplexMeasure.integral_conv_cauchyPDFReal _ φ hγ,
    ComplexMeasure.integral_cauchyPDFReal _ _ hγ]
  have h1 := construct_measurable_stieltjes M hγ' x y
  have h2 := construct_measurable_stieltjes M (neg_ne_zero.2 hγ') x y
  have h2' : Measurable fun p : ℝ × (Plane → ℝ) => (spectralKernel M p.2 y x).integral
      (fun v : ℝ => ((v : ℂ) - ((p.1 : ℂ) - ((γ : ℝ) : ℂ) * Complex.I))⁻¹)
        (ContinuousLinearMap.mul ℝ ℂ) := by
    convert h2 using 6
    push_cast
    ring
  have h3 : Measurable fun p : ℝ × (Plane → ℝ) => φ p.1 :=
    φ.continuous.measurable.comp measurable_fst
  have h4 := ((h3.mul ((h1.sub h2').div_const (2 * Real.pi * Complex.I))).comp
    (measurable_swap (α := Plane → ℝ) (β := ℝ))).stronglyMeasurable
  exact (h4.integral_prod_right' (ν := volume)).measurable

/-- The integral of a bounded continuous function is measurable in the sample. -/
theorem construct_measurable_integral (M : ℝ) (φ : ℝ →ᵇ ℂ) (x y : Plane) :
    Measurable fun ω => (spectralKernel M ω y x).integral φ (ContinuousLinearMap.mul ℝ ℂ) := by
  set γ : ℕ → ℝ≥0 := fun m => 1 / ((m : ℝ≥0) + 1) with hγdef
  have hγ : ∀ m, γ m ≠ 0 := fun m => by simp only [hγdef]; positivity
  have hγ0 : Tendsto γ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0),
      Eventually.of_forall fun m => Set.mem_Ioi.2 (pos_iff_ne_zero.2 (hγ m))⟩
  refine measurable_of_tendsto_metrizable (fun m => construct_measurable_poisson M φ (hγ m) x y)
    (tendsto_pi_nhds.2 fun ω => ?_)
  refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) (fun m => ?_)
    (integrable_const _) (fun m => Eventually.of_forall fun v =>
      norm_integral_cauchyPDFReal_mul_le φ v (hγ m))
    (Eventually.of_forall fun v => (tendsto_integral_cauchyPDFReal_mul φ v).comp hγ0)
  have hm : Measurable (Function.uncurry fun v E : ℝ => (cauchyPDFReal v (γ m) E : ℂ) * φ E) := by
    simp only [Function.uncurry_def, cauchyPDFReal_def]
    exact (Complex.measurable_ofReal.comp (by fun_prop)).mul
      (φ.continuous.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable

end Measurability

/-- Covariance under translation of the sample. -/
theorem spectralKernel_shift (M : ℝ) (ω : Plane → ℝ) (a x y : Plane) :
    spectralKernel M (fun z => ω (z + a)) y x = spectralKernel M ω (y + a) (x + a) := by
  have h : IsSpectralKernel M (fun z => ω (z + a))
      fun y x => spectralKernel M ω (y + a) (x + a) := fun x z hz => by
    obtain ⟨h1, h2⟩ := isSpectralKernel_spectralKernel M ω (x + a) z hz
    refine ⟨memℓp_gen ?_, fun y => ?_⟩
    · exact (h1.summable (by norm_num)).comp_injective (add_left_injective a)
    · have h3 := h2 (y + a)
      simp only [add_left_inj] at h3
      rw [← h3]
      simp only [planeApply, add_right_comm y, sub_add_eq_add_sub]
  exact congrFun (congrFun (construct_eq h) y) x

end Anderson2D
