module

public import Anderson2D.Count.DensityMass
public import Anderson2D.Spectral.Reset
public import AndersonEdge.Bridge

/-!
# Spectral averaging at one site

(13.1) [eq:S8] of §13 [inw:5] as an identity, on every torus and on the plane, for every sample of
the other sites, with its two consequences: the density bound and the absence of eigenvalues at a
fixed energy.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace AndersonEdge

section Poisson

open Filter Topology

/-- The Poisson integral of `f` after the substitution `a = v + η t`. -/
private theorem averaging_poisson_subst (f : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (v : ℝ) :
    ∫ a, f a * (η / ((v - a) ^ 2 + η ^ 2)) = ∫ t, f (v + η * t) * (1 + t ^ 2)⁻¹ := by
  have h1 : ∫ a, f a * (η / ((v - a) ^ 2 + η ^ 2)) =
      ∫ y, f (v + y) * (η / (y ^ 2 + η ^ 2)) := by
    rw [← integral_add_left_eq_self (fun a => f a * (η / ((v - a) ^ 2 + η ^ 2))) v]
    congr 1
    funext y
    ring_nf
  have h2 : ∫ t, f (v + η * t) * (η / ((η * t) ^ 2 + η ^ 2)) =
      |η⁻¹| • ∫ y, f (v + y) * (η / (y ^ 2 + η ^ 2)) :=
    Measure.integral_comp_mul_left (fun y => f (v + y) * (η / (y ^ 2 + η ^ 2))) η
  have h3 : ∀ t : ℝ, f (v + η * t) * (η / ((η * t) ^ 2 + η ^ 2)) =
      η⁻¹ * (f (v + η * t) * (1 + t ^ 2)⁻¹) := fun t => by
    have : (0 : ℝ) < 1 + t ^ 2 := by positivity
    field_simp
    ring
  simp_rw [h3] at h2
  rw [integral_const_mul, abs_of_pos (inv_pos.2 hη), smul_eq_mul] at h2
  rw [h1]
  exact (mul_left_cancel₀ (inv_ne_zero hη.ne') h2).symm

/-- The Poisson kernel of the upper half plane has Lebesgue integral `π`. -/
private theorem averaging_poisson_integral {η : ℝ} (hη : 0 < η) (v : ℝ) :
    ∫ a, η / ((v - a) ^ 2 + η ^ 2) = Real.pi := by
  have h := averaging_poisson_subst (fun _ => 1) hη v
  simp only [one_mul] at h
  rw [h, integral_univ_inv_one_add_sq]

/-- The Poisson kernel is integrable. -/
private theorem averaging_poisson_integrable {η : ℝ} (hη : 0 < η) (v : ℝ) :
    Integrable fun a => η / ((v - a) ^ 2 + η ^ 2) := by
  by_contra h
  exact Real.pi_ne_zero (by rw [← averaging_poisson_integral hη v, integral_undef h])

/-- The Poisson kernel has lower integral `π`. -/
private theorem averaging_poisson_lintegral {η : ℝ} (hη : 0 < η) (v : ℝ) :
    ∫⁻ a, ENNReal.ofReal (η / ((v - a) ^ 2 + η ^ 2)) = ENNReal.ofReal Real.pi := by
  rw [← ofReal_integral_eq_lintegral_ofReal (averaging_poisson_integrable hη v)
    (ae_of_all _ fun a => by positivity), averaging_poisson_integral hη v]

/-- The Poisson integrals of a continuous `f` with `0 ≤ f ≤ 1` tend to `π f` at every point. -/
private theorem averaging_poisson_tendsto {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∀ a, f a ≤ 1) (v : ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ a, ENNReal.ofReal (f a) *
      ENNReal.ofReal (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))) atTop
      (𝓝 (ENNReal.ofReal (f v) * ENNReal.ofReal Real.pi)) := by
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hrw : ∀ n : ℕ, ∫⁻ a, ENNReal.ofReal (f a) *
      ENNReal.ofReal (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) =
      ENNReal.ofReal (∫ t, f (v + 1 / ((n : ℝ) + 1) * t) * (1 + t ^ 2)⁻¹) := fun n => by
    have hi : Integrable fun a =>
        f a * (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) :=
      (averaging_poisson_integrable (hη n) v).bdd_mul (c := 1) hf.aestronglyMeasurable
        (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (h0 a)]; exact h1 a)
    rw [← averaging_poisson_subst f (hη n) v, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun a => mul_nonneg (h0 a) (by positivity))]
    exact lintegral_congr fun a => (ENNReal.ofReal_mul (h0 a)).symm
  simp_rw [hrw]
  rw [← ENNReal.ofReal_mul (h0 v)]
  refine ENNReal.tendsto_ofReal ?_
  rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun t => (1 + t ^ 2)⁻¹)
    (fun n => ?_) integrable_inv_one_add_sq (fun n => ae_of_all _ fun t => ?_)
    (ae_of_all _ fun t => ?_)
  · have hk : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
      (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).inv₀ fun t => by positivity
    exact ((hf.comp (by fun_prop)).mul hk).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (h1 _)
  · have h : Tendsto (fun n : ℕ => v + 1 / ((n : ℝ) + 1) * t) atTop (𝓝 (v + 0 * t)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const t)
    rw [zero_mul, add_zero] at h
    exact ((hf.tendsto v).comp h).mul_const _

/-- The Poisson integral of a finite measure is the imaginary part of its Stieltjes transform. -/
private theorem averaging_poisson_im (ν : Measure ℝ) [IsFiniteMeasure ν] {η : ℝ} (hη : 0 < η)
    (a : ℝ) :
    ∫⁻ v, ENNReal.ofReal (η / ((v - a) ^ 2 + η ^ 2)) ∂ν =
      ENNReal.ofReal (∫ v, ((v : ℂ) - ((a : ℂ) + η * Complex.I))⁻¹ ∂ν).im := by
  have him : ∀ v : ℝ, (((v : ℂ) - ((a : ℂ) + η * Complex.I))⁻¹).im =
      η / ((v - a) ^ 2 + η ^ 2) := fun v => by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp
    ring
  have hi : Integrable (fun v : ℝ => ((v : ℂ) - ((a : ℂ) + η * Complex.I))⁻¹) ν := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) η⁻¹
      (ae_of_all _ fun v => ?_)
    rw [norm_inv]
    refine inv_anti₀ hη ?_
    have := Complex.abs_im_le_norm ((v : ℂ) - ((a : ℂ) + η * Complex.I))
    simpa [abs_of_pos hη] using this
  have h1 := integral_im hi
  have h2 := hi.im
  simp only [RCLike.im_to_complex, him] at h1 h2
  rw [← h1, ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun v => by positivity)]

end Poisson

/-- A measure on `ℝ` whose Poisson integral is `π` at every point of the upper half plane is the
Lebesgue measure; the last step of (13.1) [eq:S8]. -/
theorem averaging_eq_volume {σ : Measure ℝ}
    (h : ∀ a η : ℝ, 0 < η →
      ∫⁻ v, ENNReal.ofReal (η / ((v - a) ^ 2 + η ^ 2)) ∂σ = ENNReal.ofReal Real.pi) :
    σ = volume := by
  have hfin : IsFiniteMeasureOnCompacts σ := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have h2 : ENNReal.ofReal (1 / (R ^ 2 + 1)) * σ K ≤ ENNReal.ofReal Real.pi := by
      rw [← h 0 1 one_pos, ← setLIntegral_const]
      refine le_trans (setLIntegral_mono (by fun_prop) fun v hv => ?_)
        (setLIntegral_le_lintegral K _)
      have hv' : |v| ≤ R := by simpa using hR hv
      have hv2 : v ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv' 2
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_zero, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h0 : ENNReal.ofReal (1 / (R ^ 2 + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [htop, ENNReal.mul_top h0, top_le_iff] at h2
    exact ENNReal.ofReal_ne_top h2
  -- Poisson averages and Fatou
  have key : ∀ f : ℝ → ℝ, Continuous f → (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
      ∫⁻ v, ENNReal.ofReal (f v) ∂σ ≤ ∫⁻ a, ENNReal.ofReal (f a) := by
    intro f hf h0 h1
    have hm : ∀ n : ℕ, Measurable (Function.uncurry fun v a : ℝ => ENNReal.ofReal (f a) *
        ENNReal.ofReal (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))) :=
      fun n => by
        have := hf.measurable
        unfold Function.uncurry
        fun_prop
    have hG : ∀ n : ℕ, ∫⁻ v, ∫⁻ a, ENNReal.ofReal (f a) *
        ENNReal.ofReal (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ∂volume ∂σ =
        (∫⁻ a, ENNReal.ofReal (f a)) * ENNReal.ofReal Real.pi := fun n => by
      rw [lintegral_lintegral_swap (hm n).aemeasurable,
        ← lintegral_mul_const _ hf.measurable.ennreal_ofReal]
      refine lintegral_congr fun a => ?_
      rw [lintegral_const_mul _ (by fun_prop), h a _ (by positivity)]
    have hF := lintegral_liminf_le (μ := σ) (u := Filter.atTop)
      fun n => (hm n).lintegral_prod_right' (ν := volume)
    simp only [Function.uncurry_apply_pair, hG, Filter.liminf_const] at hF
    simp_rw [fun v => (averaging_poisson_tendsto hf h0 h1 v).liminf_eq] at hF
    rw [lintegral_mul_const _ hf.measurable.ennreal_ofReal] at hF
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
      ENNReal.ofReal_ne_top).1 hF
  have hKU : ∀ K U : Set ℝ, IsCompact K → IsOpen U → K ⊆ U → σ K ≤ volume U := by
    intro K U hK hU hKU
    obtain ⟨g, hg1, hg0, -, hg⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 hKU)
    calc σ K = ∫⁻ v, K.indicator 1 v ∂σ := (lintegral_indicator_one hK.measurableSet).symm
      _ ≤ ∫⁻ v, ENNReal.ofReal (g v) ∂σ := by
          refine lintegral_mono fun v => ?_
          by_cases hv : v ∈ K
          · simp [hv, hg1 hv]
          · simp [hv]
      _ ≤ ∫⁻ a, ENNReal.ofReal (g a) :=
          key g g.continuous (fun a => (hg a).1) fun a => (hg a).2
      _ ≤ ∫⁻ a, U.indicator 1 a := by
          refine lintegral_mono fun a => ?_
          by_cases ha : a ∈ U
          · simpa [ha] using ENNReal.ofReal_le_ofReal (hg a).2
          · simp [hg0 ha, ha]
      _ = volume U := lintegral_indicator_one hU.measurableSet
  have hle : σ ≤ volume := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [hA.measure_eq_iSup_isCompact σ]
    refine iSup₂_le fun K hKA => iSup_le fun hK => ?_
    refine le_trans ?_ (measure_mono hKA)
    rw [K.measure_eq_iInf_isOpen volume]
    exact le_iInf₂ fun U hKU' => le_iInf fun hU => hKU K U hK hU hKU'
  -- a density at most one with the same Poisson integral at one point
  have hσ : volume.withDensity (σ.rnDeriv volume) = σ :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)
  have hk : σ.rnDeriv volume ≤ᵐ[volume] 1 := Measure.rnDeriv_le_one_of_le hle
  have hkm : Measurable (σ.rnDeriv volume) := Measure.measurable_rnDeriv _ _
  set k := σ.rnDeriv volume
  set P : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (1 / ((v - 0) ^ 2 + 1 ^ 2)) with hP
  have hPm : Measurable P := by fun_prop
  have hPv : ∫⁻ v, P v = ENNReal.ofReal Real.pi := by
    rw [← averaging_poisson_lintegral one_pos 0]
    exact lintegral_congr fun v => by simp only [hP]; congr 2; ring
  have h1 : ∫⁻ v, (k * P) v = ∫⁻ v, P v := by
    rw [← lintegral_withDensity_eq_lintegral_mul _ hkm hPm, hσ, hPv]
    exact h 0 1 one_pos
  have h2 : k * P =ᵐ[volume] P := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ ?_ hPm.aemeasurable h1.ge
    · filter_upwards [hk] with v hv
      exact mul_le_of_le_one_left' hv
    · rw [h1, hPv]; exact ENNReal.ofReal_ne_top
  have h3 : k =ᵐ[volume] 1 := by
    filter_upwards [h2] with v hv
    have hP0 : P v ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine (ENNReal.mul_left_inj hP0 ENNReal.ofReal_ne_top).1 ?_
    rw [Pi.one_apply, one_mul]
    exact hv
  rw [← hσ, withDensity_congr_ae h3, withDensity_one]

/-- A unitary matrix preserves the sum of the squared moduli. -/
private theorem averaging_unitary_sum {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U.conjTranspose * U = 1) (c : n → ℂ) :
    ∑ i, ‖U.mulVec c i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h : ∀ w : n → ℂ, dotProduct (star w) w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := fun w => by
    simp [dotProduct, Complex.conj_mul']
  have h2 : dotProduct (star (U.mulVec c)) (U.mulVec c) = dotProduct (star c) c := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  rw [h, h] at h2
  exact_mod_cast h2

/-- The supremum of `|ψ(x)|²` over the unit eigenvectors at `e` is the weight that the frame gives
to `e`, also at a repeated eigenvalue. -/
private theorem averaging_sup {l : ℕ} [NeZero l] {M : ℝ} {ω v : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} (hU : U.conjTranspose * U = 1)
    (hH : hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ))) (x : Site l) (e : ℝ) :
    (⨆ (ψ : Site l → ℂ) (_ : TorusState M ω e ψ), ‖ψ x‖ₑ ^ 2) =
      ∑ j, if v j = e then ENNReal.ofReal (‖U x j‖ ^ 2) else 0 := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hsq : ∀ a : ℂ, ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := fun a => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  set S := Finset.univ.filter fun j => v j = e with hS
  refine le_antisymm (iSup₂_le fun ψ hψ => ?_) ?_
  · obtain ⟨hψ, hn⟩ := hψ
    set c := U.conjTranspose.mulVec ψ with hc
    have hH' : U.conjTranspose * hamiltonian M ω =
        Matrix.diagonal (fun j => (v j : ℂ)) * U.conjTranspose := by
      calc U.conjTranspose * hamiltonian M ω
          = U.conjTranspose * (hamiltonian M ω * U) * U.conjTranspose := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one]
        _ = _ := by rw [hH, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h1 : ∀ k, (v k : ℂ) * c k = e * c k := fun k => by
      have := congrFun (congrArg U.conjTranspose.mulVec hψ) k
      rw [Matrix.mulVec_mulVec, hH', ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
        Matrix.mulVec_smul] at this
      simpa using this
    have h2 : U.mulVec c = ψ := by rw [hc, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    have h3 : ∀ k, v k ≠ e → c k = 0 := fun k hk => by
      by_contra h0
      exact hk (by exact_mod_cast mul_right_cancel₀ h0 (h1 k))
    have h4 : ∑ k, ‖c k‖ ^ 2 = 1 := by
      rw [← averaging_unitary_sum hU c, h2, hn]
    have h5 : ψ x = ∑ k ∈ S, U x k * c k := by
      rw [← h2]
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_).symm
      rw [h3 k (by simpa using hk), mul_zero]
    rw [hsq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖ψ x‖ ^ 2 ≤ (∑ k ∈ S, ‖U x k‖ * ‖c k‖) ^ 2 := by
          rw [h5]
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp)
      _ ≤ (∑ k ∈ S, ‖U x k‖ ^ 2) * ∑ k ∈ S, ‖c k‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ k ∈ S, ‖U x k‖ ^ 2) * 1 := by
          gcongr
          exact h4 ▸ Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = _ := mul_one _
  · set m := ∑ k ∈ S, ‖U x k‖ ^ 2 with hm
    rcases (show 0 ≤ m from Finset.sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h0 | h0
    · rw [← h0, ENNReal.ofReal_zero]; exact zero_le
    set c : Site l → ℂ :=
      fun k => if v k = e then star (U x k) / (Real.sqrt m : ℂ) else 0 with hc
    have hstate : TorusState M ω e (U.mulVec c) := by
      constructor
      · have hd : (Matrix.diagonal fun j => (v j : ℂ)).mulVec c = (e : ℂ) • c := by
          funext k
          rw [Matrix.mulVec_diagonal]
          by_cases hk : v k = e <;> simp [hc, hk]
        rw [Matrix.mulVec_mulVec, hH, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul]
      · have hck : ∀ k, ‖c k‖ ^ 2 = if v k = e then ‖U x k‖ ^ 2 / m else 0 := fun k => by
          by_cases hk : v k = e
          · simp [hc, hk, div_pow, Real.sq_sqrt h0.le]
          · simp [hc, hk]
        rw [averaging_unitary_sum hU]
        simp_rw [hck]
        rw [← Finset.sum_filter, ← hS, ← Finset.sum_div, ← hm, div_self h0.ne']
    have hx : U.mulVec c x = (Real.sqrt m : ℂ) := by
      have h1 : ∀ k, U x k * c k =
          if v k = e then ((‖U x k‖ ^ 2 : ℝ) : ℂ) / (Real.sqrt m : ℂ) else 0 := fun k => by
        by_cases hk : v k = e
        · simp [hc, hk, ← mul_div_assoc, Complex.mul_conj']
        · simp [hc, hk]
      simp only [Matrix.mulVec, dotProduct, h1]
      rw [← Finset.sum_filter, ← hS, ← Finset.sum_div, ← Complex.ofReal_sum, ← hm,
        ← Complex.ofReal_div, Real.div_sqrt]
    refine le_iSup₂_of_le _ hstate (le_of_eq ?_)
    rw [hsq, hx, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h0.le]

/-- For every sample, simple spectrum or not, the sum over states on a torus with the weight
`|ψ(x)|²` is the integral against the diagonal spectral measure `μ_xx`, §13.1 [inw:5]. -/
theorem averaging_torusMeasure {l : ℕ} [NeZero l] (M : ℝ) (ω : Site l → ℝ) (x : Site l) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ (J : Set ℝ) (w : ℝ → ℝ≥0∞), MeasurableSet J → Measurable w →
        torusSum M J (fun e ψ => ‖ψ x‖ₑ ^ 2 * w e) ω = ∫⁻ e in J, w e ∂ν) ∧
      ∀ z : ℂ, z.im ≠ 0 → ∫ v, ((v : ℂ) - z)⁻¹ ∂ν =
        (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x := by
  classical
  obtain ⟨v, U, hU, hH⟩ := Anderson2D.construct_exists_frame M ω
  change hamiltonian M ω * U = U * Matrix.diagonal (fun j => (v j : ℂ)) at hH
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hrow : ∑ j, ‖U x j‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hU' x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : ((∑ j, ‖U x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    exact_mod_cast h2
  refine ⟨∑ j, ENNReal.ofReal (‖U x j‖ ^ 2) • Measure.dirac (v j), ⟨?_⟩,
    fun J w hJ hw => ?_, fun z hz => ?_⟩
  · simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, hrow, ENNReal.ofReal_one]
  · set F : Site l → ℝ≥0∞ :=
      fun j => if v j ∈ J then ENNReal.ofReal (‖U x j‖ ^ 2) * w (v j) else 0 with hF
    have hR : ∫⁻ e in J, w e ∂(∑ j, ENNReal.ofReal (‖U x j‖ ^ 2) • Measure.dirac (v j)) =
        ∑ j, F j := by
      rw [← lintegral_indicator hJ, lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lintegral_smul_measure, lintegral_dirac' _ (hw.indicator hJ)]
      by_cases hj : v j ∈ J <;> simp [hF, hj]
    have hsup : ∀ e : ℝ,
        (⨆ (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ), ‖ψ x‖ₑ ^ 2 * w e) =
          ∑ j, if v j = e then F j else 0 := fun e => by
      by_cases he : e ∈ J
      · simp only [he, true_and, ← ENNReal.iSup_mul]
        rw [averaging_sup hU hH x e, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : v j = e
        · simp [hF, hj, he]
        · simp [hj]
      · have h0 : ∀ j, (if v j = e then F j else 0) = 0 := fun j => by
          split_ifs with hj
          · simp [hF, hj, he]
          · rfl
        simp [he, h0]
    rw [hR]
    unfold torusSum
    simp_rw [hsup]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_eq_single (v j) fun e he => ite_eq_right he.symm, ite_eq_left rfl]
  · have hi : ∀ j ∈ Finset.univ, Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹)
        (ENNReal.ofReal (‖U x j‖ ^ 2) • Measure.dirac (v j)) := fun j _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hres := Anderson2D.coupling_frame_resolvent hU hH hz x x
    change _ = (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x at hres
    rw [integral_finsetSum_measure hi, ← hres]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _),
      Complex.real_smul]
    change _ = ((v j : ℂ) - z)⁻¹ * (U x j * star (U x j))
    rw [Complex.star_def, Complex.mul_conj', mul_comm]
    push_cast
    rfl

/-- A family of probability measures on `ℝ` is measurable if its Poisson integrals are. -/
private theorem averaging_measurable {α : Type*} [MeasurableSpace α] {ν : α → Measure ℝ}
    [∀ s, IsProbabilityMeasure (ν s)]
    (h : ∀ η : ℝ, 0 < η → Measurable fun p : α × ℝ =>
      ∫⁻ v, ENNReal.ofReal (η / ((v - p.2) ^ 2 + η ^ 2)) ∂(ν p.1)) : Measurable ν := by
  have hcont : ∀ f : ℝ → ℝ, Continuous f → (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
      Measurable fun s => ∫⁻ v, ENNReal.ofReal (f v) ∂(ν s) := by
    intro f hf h0 h1
    have hm : ∀ n : ℕ, Measurable (Function.uncurry fun v a : ℝ => ENNReal.ofReal (f a) *
        ENNReal.ofReal (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))) :=
      fun n => by
        have := hf.measurable
        unfold Function.uncurry
        fun_prop
    set G : ℕ → ℝ → ℝ≥0∞ := fun n v => ∫⁻ a, ENNReal.ofReal (f a) *
      ENNReal.ofReal (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) with hG
    have hGm : ∀ n, Measurable (G n) := fun n => (hm n).lintegral_prod_right'
    have hswap : ∀ n s, ∫⁻ v, G n v ∂(ν s) = ∫⁻ a, ENNReal.ofReal (f a) *
        ∫⁻ v, ENNReal.ofReal
          (1 / ((n : ℝ) + 1) / ((v - a) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ∂(ν s) := fun n s => by
      rw [hG, lintegral_lintegral_swap (hm n).aemeasurable]
      exact lintegral_congr fun a => lintegral_const_mul _ (by fun_prop)
    have hmeas : ∀ n, Measurable fun s => ∫⁻ v, G n v ∂(ν s) := fun n => by
      simp_rw [hswap]
      exact Measurable.lintegral_prod_right'
        ((hf.measurable.comp measurable_snd).ennreal_ofReal.mul (h _ (by positivity)))
    have hlim : ∀ s, Filter.Tendsto (fun n => ∫⁻ v, G n v ∂(ν s)) Filter.atTop
        (nhds (∫⁻ v, ENNReal.ofReal (f v) * ENNReal.ofReal Real.pi ∂(ν s))) := fun s => by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal Real.pi) hGm
        (fun n => ae_of_all _ fun v => ?_) (by simp)
        (ae_of_all _ fun v => averaging_poisson_tendsto hf h0 h1 v)
      refine (lintegral_mono fun a => mul_le_of_le_one_left' ?_).trans_eq
        (averaging_poisson_lintegral (by positivity) v)
      simpa using ENNReal.ofReal_le_ofReal (h1 a)
    have h2 := ENNReal.measurable_of_tendsto hmeas (tendsto_pi_nhds.2 hlim)
    have h3 : (fun s => ∫⁻ v, ENNReal.ofReal (f v) ∂(ν s)) = fun s =>
        (∫⁻ v, ENNReal.ofReal (f v) * ENNReal.ofReal Real.pi ∂(ν s)) *
          (ENNReal.ofReal Real.pi)⁻¹ := funext fun s => by
      rw [lintegral_mul_const _ hf.measurable.ennreal_ofReal, mul_assoc, ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.2 Real.pi_pos).ne' ENNReal.ofReal_ne_top, mul_one]
    rw [h3]
    exact h2.mul_const _
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {F : Set ℝ | IsClosed F}) ?_ isPiSystem_isClosed fun F hF => ?_
  · rw [← borel_eq_generateFrom_isClosed]; exact BorelSpace.measurable_eq
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  refine ENNReal.measurable_of_tendsto
    (f := fun n s => ∫⁻ v, (thickenedIndicator (hδ n) F v : ℝ≥0∞) ∂(ν s)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun s => tendsto_lintegral_thickenedIndicator_of_isClosed (ν s) hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat)
  simp_rw [← ENNReal.ofReal_coe_nnreal]
  exact hcont _ (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous)
    (fun a => NNReal.coe_nonneg _) fun a => by
      exact_mod_cast thickenedIndicator_le_one (hδ n) F a

/-- The diagonal spectral measures on a torus, as a measurable family of the sample. -/
private theorem averaging_torusFamily {l : ℕ} [NeZero l] (M : ℝ) (x : Site l) :
    ∃ ν : (Site l → ℝ) → Measure ℝ, Measurable ν ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
      (∀ J : Set ℝ, MeasurableSet J → ∀ ω,
        torusSum M J (fun _ ψ => ‖ψ x‖ₑ ^ 2) ω = ν ω J) ∧
      ∀ ω (z : ℂ), z.im ≠ 0 → ∫ v, ((v : ℂ) - z)⁻¹ ∂(ν ω) =
        (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x := by
  choose ν hP hsum hres using fun ω => averaging_torusMeasure M ω x
  refine ⟨ν, ?_, hP, fun J hJ ω => ?_, hres⟩
  · refine averaging_measurable fun η hη => ?_
    have h : ∀ p : (Site l → ℝ) × ℝ,
        ∫⁻ v, ENNReal.ofReal (η / ((v - p.2) ^ 2 + η ^ 2)) ∂(ν p.1) = ENNReal.ofReal
          ((hamiltonian M p.1 - ((p.2 : ℂ) + η * Complex.I) •
            (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im := fun p => by
      rw [averaging_poisson_im (ν p.1) hη p.2, hres p.1 _ (by simpa using hη.ne')]
    simp_rw [h]
    refine Measurable.ennreal_ofReal (Complex.measurable_im.comp ?_)
    have hc : Continuous fun p : (Site l → ℝ) × ℝ => hamiltonian M p.1 -
        ((p.2 : ℂ) + η * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
      have hd : Continuous fun p : (Site l → ℝ) × ℝ =>
          fun y : Site l => ((p.1 y / Real.sqrt M : ℝ) : ℂ) := by fun_prop
      have hz : Continuous fun p : (Site l → ℝ) × ℝ => (p.2 : ℂ) + η * Complex.I := by fun_prop
      exact (continuous_const.add hd.matrix_diagonal).sub (hz.smul continuous_const)
    simp_rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    exact hc.matrix_det.measurable.inv.mul (hc.matrix_adjugate.matrix_elem x x).measurable
  · simpa using hsum ω J (fun _ => 1) hJ measurable_const

/-- (13.1) [eq:S8] for a measurable family of probability measures whose Stieltjes transforms have
the rank-one form in the variable `s = √M t`. -/
private theorem averaging_rankOne {M : ℝ} (hM : 0 < M) {ν : ℝ → Measure ℝ}
    [∀ s, IsProbabilityMeasure (ν s)] (hν : Measurable ν) (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, 0 < z.im → 0 < (g z).im)
    (h : ∀ (s : ℝ) (z : ℂ), 0 < z.im → ∫ v, ((v : ℂ) - z)⁻¹ ∂(ν s) =
      g z / (1 + ((s / Real.sqrt M : ℝ) : ℂ) * g z))
    {J : Set ℝ} (hJ : MeasurableSet J) :
    ∫⁻ s, ν s J = ENNReal.ofReal (Real.sqrt M) * volume J := by
  have hr : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hr0 : ENNReal.ofReal (Real.sqrt M) ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hvol : (ENNReal.ofReal (Real.sqrt M))⁻¹ • volume.bind ν = volume := by
    refine averaging_eq_volume fun a η hη => ?_
    set z : ℂ := (a : ℂ) + η * Complex.I with hz
    have hz0 : 0 < z.im := by simpa [hz] using hη
    have hg0 : g z ≠ 0 := fun h0 => by
      have := hg z hz0
      simp [h0] at this
    set w := (g z)⁻¹ with hw
    have hβ : 0 < -w.im := by
      rw [hw, Complex.inv_im, neg_div, neg_neg]
      exact div_pos (hg z hz0) (Complex.normSq_pos.2 hg0)
    have hs : ∀ s, ∫⁻ v, ENNReal.ofReal (η / ((v - a) ^ 2 + η ^ 2)) ∂(ν s) =
        ENNReal.ofReal (Real.sqrt M) * ENNReal.ofReal ((Real.sqrt M * -w.im) /
          ((Real.sqrt M * -w.re - s) ^ 2 + (Real.sqrt M * -w.im) ^ 2)) := fun s => by
      have h1 : g z / (1 + ((s / Real.sqrt M : ℝ) : ℂ) * g z) =
          (w + ((s / Real.sqrt M : ℝ) : ℂ))⁻¹ := by
        have h2 : w + ((s / Real.sqrt M : ℝ) : ℂ) =
            (1 + ((s / Real.sqrt M : ℝ) : ℂ) * g z) / g z := by
          rw [hw]
          field_simp
        rw [h2, inv_div]
      rw [averaging_poisson_im (ν s) hη a, ← hz, h s z hz0, h1, ← ENNReal.ofReal_mul hr.le,
        Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re, Complex.ofReal_re]
      congr 1
      have hd : (Real.sqrt M * -w.re - s) ^ 2 + (Real.sqrt M * -w.im) ^ 2 =
          Real.sqrt M ^ 2 *
            ((w.re + s / Real.sqrt M) * (w.re + s / Real.sqrt M) + w.im * w.im) := by
        field_simp
        ring
      have hpos : 0 < (w.re + s / Real.sqrt M) * (w.re + s / Real.sqrt M) + w.im * w.im :=
        add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 (neg_pos.1 hβ).ne)
      rw [hd]
      field_simp
    rw [lintegral_smul_measure, Measure.lintegral_bind hν.aemeasurable
      (Measurable.aemeasurable (by fun_prop))]
    simp_rw [hs]
    rw [lintegral_const_mul _ (by fun_prop), averaging_poisson_lintegral (mul_pos hr hβ),
      smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hr0 ENNReal.ofReal_ne_top, one_mul]
  have h1 := congrArg (fun m : Measure ℝ => m J) hvol
  simp only [smul_apply, smul_eq_mul, Measure.bind_apply hJ hν.aemeasurable] at h1
  rw [← h1, ← mul_assoc, ENNReal.mul_inv_cancel hr0 ENNReal.ofReal_ne_top, one_mul]

/-- The diagonal resolvent entry of a torus has positive imaginary part in the upper half plane. -/
private theorem averaging_torus_im {l : ℕ} [NeZero l] (M : ℝ) (ω : Site l → ℝ) (x : Site l)
    {z : ℂ} (hz : 0 < z.im) :
    0 < ((hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im := by
  have h := Anderson2D.coupling_im_mul_sum M ω hz.ne' x
  change z.im * ∑ i, ‖(hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i x‖ ^ 2 =
    ((hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im at h
  have hunit : IsUnit (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ)).det :=
    Anderson2D.coupling_isUnit_det M ω hz.ne'
  rw [← h]
  refine mul_pos hz (Finset.sum_pos' (fun _ _ => sq_nonneg _) ?_)
  by_contra hc
  push Not at hc
  have h0 : ∀ i, (hamiltonian M ω - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i x = 0 :=
    fun i => norm_eq_zero.1
      ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (hc i (Finset.mem_univ i)) (sq_nonneg _)))
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hunit) x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp [h0] at h1

/-- The rank-one formula on a torus for the potential variable at `x`, as in (13.1) [eq:S8]. -/
private theorem averaging_torus_rankOne {l : ℕ} [NeZero l] (M : ℝ) (ω : Site l → ℝ)
    (x : Site l) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (hamiltonian M (Function.update ω x s) - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x =
      (hamiltonian M (Function.update ω x 0) - z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x /
        (1 + ((s / Real.sqrt M : ℝ) : ℂ) *
          (hamiltonian M (Function.update ω x 0) -
            z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x) := by
  have him := averaging_torus_im M (Function.update ω x 0) x hz
  have hus : IsUnit (hamiltonian M (Function.update ω x s) -
      z • (1 : Matrix (Site l) (Site l) ℂ)).det := Anderson2D.coupling_isUnit_det M _ hz.ne'
  have hu0 : IsUnit (hamiltonian M (Function.update ω x 0) -
      z • (1 : Matrix (Site l) (Site l) ℂ)).det := Anderson2D.coupling_isUnit_det M _ hz.ne'
  set t : ℂ := ((s / Real.sqrt M : ℝ) : ℂ) with ht
  have hA : hamiltonian M (Function.update ω x s) - z • (1 : Matrix (Site l) (Site l) ℂ) =
      (hamiltonian M (Function.update ω x 0) - z • (1 : Matrix (Site l) (Site l) ℂ)) +
        Matrix.diagonal (Pi.single x t) := by
    ext i j
    simp only [hamiltonian, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = x
      · subst hi
        simp [ht]
        ring
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    · simp [hij]
  set As := hamiltonian M (Function.update ω x s) - z • (1 : Matrix (Site l) (Site l) ℂ)
  set A0 := hamiltonian M (Function.update ω x 0) - z • (1 : Matrix (Site l) (Site l) ℂ)
  have hR : As⁻¹ = A0⁻¹ - As⁻¹ * Matrix.diagonal (Pi.single x t) * A0⁻¹ := by
    have h1 : As⁻¹ * As = 1 := Matrix.nonsing_inv_mul _ hus
    have h2 : A0 * A0⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu0
    have h3 : A0 = As - Matrix.diagonal (Pi.single x t) := by rw [hA, add_sub_cancel_right]
    calc As⁻¹ = As⁻¹ * (A0 * A0⁻¹) := by rw [h2, Matrix.mul_one]
      _ = As⁻¹ * ((As - Matrix.diagonal (Pi.single x t)) * A0⁻¹) := by rw [← h3]
      _ = _ := by
        rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, h1, Matrix.one_mul,
          Matrix.mul_assoc]
  have hE : (As⁻¹ * Matrix.diagonal (Pi.single x t) * A0⁻¹) x x =
      As⁻¹ x x * t * A0⁻¹ x x := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x, Matrix.mul_diagonal, Pi.single_eq_same]
    · intro k _ hk
      rw [Matrix.mul_diagonal, Pi.single_eq_of_ne hk, mul_zero, zero_mul]
    · simp
  have h4 := congrFun (congrFun hR x) x
  rw [Matrix.sub_apply, hE] at h4
  have h5 : 1 + t * A0⁻¹ x x ≠ 0 := fun h0 => by
    have h6 := congrArg Complex.im h0
    rw [ht, Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
      Complex.zero_im] at h6
    have h7 : s / Real.sqrt M = 0 := (mul_eq_zero.1 h6).resolve_right him.ne'
    rw [ht, h7] at h0
    simp at h0
  rw [eq_div_iff h5]
  linear_combination h4

/-- (13.1) [eq:S8] on a torus, with equality, in the variable `s = √M t_x`. -/
theorem averaging_torus_eq {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) (ω : Site l → ℝ) (x : Site l)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    ∫⁻ s : ℝ, torusSum M J (fun _ ψ => ‖ψ x‖ₑ ^ 2) (Function.update ω x s) =
      ENNReal.ofReal (Real.sqrt M) * volume J := by
  obtain ⟨ν, hν, hP, hsum, hres⟩ := averaging_torusFamily M x
  simp_rw [hsum J hJ]
  refine averaging_rankOne hM (ν := fun s => ν (Function.update ω x s))
    (hν.comp (measurable_update ω))
    (fun z => (hamiltonian M (Function.update ω x 0) -
      z • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x)
    (fun z hz => averaging_torus_im M _ x hz) (fun s z hz => ?_) hJ
  rw [hres _ z hz.ne', averaging_torus_rankOne M ω x s hz]

/-- The resolvent entry at `x` on the plane is the Stieltjes transform of the variation of `μ_xx`,
(2.18) [main:variation]. -/
private theorem averaging_plane_stieltjes (M : ℝ) (ω : Plane → ℝ) (x : Plane) (z : ℂ) :
    ∫ v, ((v : ℂ) - z)⁻¹ ∂(Anderson2D.spectralKernel M ω x x).variation =
      Anderson2D.reset_entry M ω z x x := by
  have : IsProbabilityMeasure (Anderson2D.spectralKernel M ω x x).variation :=
    ⟨(Anderson2D.spectralKernel_diag M ω x).1⟩
  unfold Anderson2D.reset_entry
  rw [VectorMeasure.integral_eq_setToFun, MeasureTheory.integral_eq_setToFun]
  refine setToFun_congr_left' _ _ (fun s hs _ => ?_) _
  refine ContinuousLinearMap.ext fun c => ?_
  have h := (Anderson2D.spectralKernel_diag M ω x).2 s hs
  simp only [VectorMeasure.transpose, weightedSMul_apply]
  change _ = c * (Anderson2D.spectralKernel M ω x x) s
  rw [h, Complex.real_smul, mul_comm]
  rfl

/-- (13.1) [eq:S8] on the plane, with equality, in the variable `s = √M t_x`. -/
theorem averaging_plane_eq {M : ℝ} (hM : 0 < M) (ω : Plane → ℝ) (x : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    ∫⁻ s : ℝ, (planeKernel M (Function.update ω x s) x x).variation J =
      ENNReal.ofReal (Real.sqrt M) * volume J := by
  have : ∀ s, IsProbabilityMeasure
      (Anderson2D.spectralKernel M (Function.update ω x s) x x).variation :=
    fun s => ⟨(Anderson2D.spectralKernel_diag M _ x).1⟩
  simp_rw [planeKernel_eq]
  refine averaging_rankOne hM
    (ν := fun s => (Anderson2D.spectralKernel M (Function.update ω x s) x x).variation)
    ((Anderson2D.densityMass_measurable_variation M x).comp (measurable_update ω))
    (fun z => Anderson2D.reset_entry M (Function.update ω x 0) z x x)
    (fun z hz => (Anderson2D.reset_im_pos M _ hz x).1) (fun s z hz => ?_) hJ
  rw [averaging_plane_stieltjes]
  exact Anderson2D.reset_rankOne M ω hz.ne' x s x

/-- The standard Gaussian density is at most `(2π)^(-1/2)`, applied to the average (13.1) [eq:S8]
of total size `√M |J|`. -/
private theorem averaging_gaussian_le {M : ℝ} (hM : 0 < M) {J : Set ℝ} {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) (h : ∫⁻ s, F s = ENNReal.ofReal (Real.sqrt M) * volume J) :
    ∫⁻ s, F s ∂ProbabilityTheory.gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) * volume J := by
  have h1 : ∫⁻ s, F s ∂ProbabilityTheory.gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ∫⁻ s, F s := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1) hF,
      ← lintegral_const_mul _ hF]
    refine lintegral_mono fun s => ?_
    simp only [Pi.mul_apply]
    gcongr
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s]))
  refine h1.trans_eq ?_
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_div hM.le, div_eq_inv_mul]

/-- `E μ_xx(J) ≤ (2π)^(-1/2) λ⁻¹ |J|` on a torus, from (13.1) [eq:S8]. -/
theorem averaging_torus_mean_le {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) (x : Site l) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    ∫⁻ ω, torusSum M J (fun _ ψ => ‖ψ x‖ₑ ^ 2) ω ∂noiseLaw l ≤
      ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) * volume J := by
  obtain ⟨ν, hν, -, hsum, -⟩ := averaging_torusFamily M x
  have hf : Measurable fun ω => ν ω J := (Measure.measurable_coe hJ).comp hν
  have hfib : ∀ ω : Site l → ℝ,
      ∫⁻ s, ν (Function.update ω x s) J ∂ProbabilityTheory.gaussianReal 0 1 ≤
        ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) * volume J := fun ω => by
    have h := averaging_torus_eq hM ω x hJ
    simp_rw [hsum J hJ] at h
    exact averaging_gaussian_le hM (hf.comp (measurable_update ω)) h
  simp_rw [hsum J hJ]
  unfold noiseLaw
  rw [lintegral_eq_lmarginal_univ (fun _ => 0), lmarginal_erase' _ hf (Finset.mem_univ x)]
  refine (lmarginal_mono hfib _).trans_eq ?_
  simp [lmarginal]

/-- `E μ_xx(J) ≤ (2π)^(-1/2) λ⁻¹ |J|` on the plane, from (13.1) [eq:S8]. -/
theorem averaging_plane_mean_le {M : ℝ} (hM : 0 < M) (x : Plane) {J : Set ℝ}
    (hJ : MeasurableSet J) :
    ∫⁻ ω, (planeKernel M ω x x).variation J ∂planeLaw ≤
      ENNReal.ofReal (Real.sqrt (M / (2 * Real.pi))) * volume J := by
  have : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  have hf : Measurable fun ω => (planeKernel M ω x x).variation J := by
    simp_rw [planeKernel_eq]
    exact (Measure.measurable_coe hJ).comp (Anderson2D.densityMass_measurable_variation M x)
  have h1 : MeasurePreserving (fun p : (Plane → ℝ) × ℝ => Function.update p.1 x p.2)
      (planeLaw.prod (ProbabilityTheory.gaussianReal 0 1)) planeLaw :=
    Anderson2D.reset_measurePreserving x
  have hm : Measurable fun p : (Plane → ℝ) × ℝ =>
      (planeKernel M (Function.update p.1 x p.2) x x).variation J := hf.comp h1.measurable
  rw [← h1.lintegral_comp hf, lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono fun ω => ?_).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])
  exact averaging_gaussian_le hM (hf.comp (measurable_update ω)) (averaging_plane_eq hM ω x hJ)

/-- A fixed energy is almost surely not an eigenvalue on the plane, §13.1 [inw:5]. -/
theorem averaging_plane_not_eigen {M : ℝ} (hM : 0 < M) (e : ℝ) :
    ∀ᵐ ω ∂planeLaw, ∀ ψ, ¬IsPlaneEigen M ω e ψ := by
  have h : ∀ x : Plane, ∀ᵐ ω ∂planeLaw, (planeKernel M ω x x).variation {e} = 0 := fun x => by
    have h1 := averaging_plane_mean_le hM x (measurableSet_singleton e)
    rw [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] at h1
    refine (lintegral_eq_zero_iff ?_).1 h1
    simp_rw [planeKernel_eq]
    exact (Measure.measurable_coe (measurableSet_singleton e)).comp
      (Anderson2D.densityMass_measurable_variation M x)
  filter_upwards [ae_all_iff.2 h] with ω hω ψ hψ
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := Function.ne_iff.1 hψ.2.1
  have h2 : Anderson2D.IsSpectralKernel M ω (planeKernel M ω) := planeKernel_spec M ω
  refine Anderson2D.atom_ne_zero_of_isPlaneEigen h2 hψ hx ?_
  have h3 := hω x
  rw [planeKernel_eq] at h3 ⊢
  rw [(Anderson2D.spectralKernel_diag M ω x).2 _ (measurableSet_singleton e), h3]
  simp

end AndersonEdge
