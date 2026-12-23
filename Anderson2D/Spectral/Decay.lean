module

public import Anderson2D.Spectral.PurePoint
public import Anderson2D.Spectral.SimplePlane
public import Anderson2D.Plane.Parseval

/-!
# Decay of the plane eigenvectors

The almost sure spectral assertions of Theorem 1 [thm:bulk] on the buffer.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### Decay from summable variations -/

/-- The deterministic step of §3 [sec:spectral]: if the eigenvalue `e ∈ I` is simple and
`Σ_y e^{β d(x,y)} |μ_yx|(I) < ∞` for every `x` with `β > 0`, then every eigenvector at `e`
decays exponentially. -/
private theorem decay_of_tsum_variation_ne_top {M β e : ℝ} {ω : Plane → ℝ} {I : Set ℝ}
    {ψ : Plane → ℂ} (hβ : 0 < β) (he : e ∈ I) (hS : SimpleOn M ω {e})
    (hψ : IsPlaneEigen M ω e ψ)
    (hsum : ∀ x : Plane, ∑' y, ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
      (spectralKernel M ω y x).variation I ≠ ∞) :
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧ ∀ y, ‖ψ y‖ ≤ D * Real.exp (-α * (planeDist 0 y : ℝ)) := by
  -- normalize the eigenvector
  set N : ℝ := ∑' y, ‖ψ y‖ ^ 2 with hN
  have hsq : Summable fun y => ‖ψ y‖ ^ 2 := by
    have h := hψ.1.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa using h
  have hN0 : 0 < N := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hψ.2.1
    exact hsq.tsum_pos (fun _ => sq_nonneg _) y (pow_pos (norm_pos_iff.2 hy) 2)
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  set a : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')
  set u : Plane → ℂ := a • ψ with hu
  have hnorm : ∀ y, ‖u y‖ = (Real.sqrt N)⁻¹ * ‖ψ y‖ := fun y => by
    rw [hu, Pi.smul_apply, smul_eq_mul, norm_mul, ha, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have huℓ : Memℓp u 2 := hψ.1.const_smul a
  have hue : IsPlaneEigen M ω e u := by
    refine ⟨huℓ, smul_ne_zero ha0 hψ.2.1, fun w => ?_⟩
    have h := hψ.2.2 w
    simp only [planeApply, hu, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination a * h
  have hunit : IsUnitVec u := by
    refine ⟨huℓ, ?_⟩
    have h : ∀ y, ‖u y‖ ^ 2 = N⁻¹ * ‖ψ y‖ ^ 2 := fun y => by
      rw [hnorm, mul_pow, inv_pow, Real.sq_sqrt hN0.le]
    rw [tsum_congr h, tsum_mul_left, ← hN, inv_mul_cancel₀ hN0.ne']
  -- a site where the eigenvector does not vanish
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hue.2.1
  have hx0 : 0 < ‖u x‖ := norm_pos_iff.2 hx
  set T : ℝ := (∑' y, ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
    (spectralKernel M ω y x).variation I).toReal with hT
  -- the atom at `e` is controlled by the variation on `I`
  have hkey : ∀ y, Real.exp (β * (planeDist x y : ℝ)) * (‖u y‖ * ‖u x‖) ≤ T := by
    intro y
    have := ComplexMeasure.isFiniteMeasure_variation (spectralKernel M ω y x)
    have h1 : ‖u y‖ * ‖u x‖ ≤ ((spectralKernel M ω y x).variation I).toReal := by
      have h2 : ‖spectralKernel M ω y x {e}‖ₑ ≤ (spectralKernel M ω y x).variation I :=
        (VectorMeasure.eNorm_measure_le_variation _ _).trans
          (measure_mono (Set.singleton_subset_iff.2 he))
      have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
      rwa [toReal_eNorm, spectralKernel_atom_eq hS hue hunit x y, norm_mul, norm_star] at h3
    have h4 := ENNReal.toReal_mono (hsum x) (le_tsum (fun y =>
      ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
        (spectralKernel M ω y x).variation I) y)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h4
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h4
  have hT0 : 0 < T := by
    refine lt_of_lt_of_le ?_ (hkey x)
    exact mul_pos (Real.exp_pos _) (mul_pos hx0 hx0)
  refine ⟨Real.sqrt N * T * Real.exp (β * (planeDist 0 x : ℝ)) / ‖u x‖, β,
    div_pos (mul_pos (mul_pos hr hT0) (Real.exp_pos _)) hx0, hβ, fun y => ?_⟩
  have htri : (planeDist 0 y : ℝ) ≤ planeDist 0 x + planeDist x y := by
    have h : planeDist 0 y ≤ planeDist 0 x + planeDist x y := by
      simp only [planeDist, Prod.fst_zero, Prod.snd_zero]
      omega
    exact_mod_cast h
  have h1 : ‖u y‖ ≤ T * Real.exp (-β * (planeDist x y : ℝ)) / ‖u x‖ := by
    rw [le_div_iff₀ hx0, neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
      mul_comm]
    exact hkey y
  have h2 : Real.exp (-β * (planeDist x y : ℝ)) ≤
      Real.exp (β * (planeDist 0 x : ℝ)) * Real.exp (-β * (planeDist 0 y : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left htri hβ.le]
  have h3 : ‖ψ y‖ = Real.sqrt N * ‖u y‖ := by
    rw [hnorm, mul_inv_cancel_left₀ hr.ne']
  calc ‖ψ y‖ = Real.sqrt N * ‖u y‖ := h3
    _ ≤ Real.sqrt N * (T * (Real.exp (β * (planeDist 0 x : ℝ)) *
          Real.exp (-β * (planeDist 0 y : ℝ))) / ‖u x‖) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hr.le
        gcongr
    _ = Real.sqrt N * T * Real.exp (β * (planeDist 0 x : ℝ)) / ‖u x‖ *
          Real.exp (-β * (planeDist 0 y : ℝ)) := by ring

/-! ### The almost sure assertions -/

/-- §3 [sec:spectral]: (2.7) [bulk:variation] on `I_κ` gives exponential decay of the
eigenvectors with eigenvalue in `I_κ`. -/
theorem ae_decayOn {κ c C C₀ M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hV : ∀ x y : Plane, planeVariationBound M c C C₀ (spectralKernel M) (bulk κ) x y) :
    ∀ᵐ ω ∂planeLaw, DecayOn M ω (bulk κ) := by
  set β := c / (2 * Real.exp (|C₀| * M)) with hβ
  have hβ0 : 0 < β := by positivity
  have hβc : β < c / Real.exp (|C₀| * M) :=
    div_lt_div_of_pos_left hc (Real.exp_pos _) (lt_two_mul_self (Real.exp_pos _))
  filter_upwards [purePoint_ae_tsum_exp_mul_variation_ne_top (β := β) hc hM hβc hV,
    ae_simpleOn_univ hM] with ω hsum hsimp
  intro e he ψ hψ
  exact decay_of_tsum_variation_ne_top hβ0 he (fun e' _ => hsimp e' (Set.mem_univ e')) hψ hsum

/-- §47 [sp:sec]: the three almost sure spectral assertions of Theorem 1 [thm:bulk] on `I_κ`. -/
theorem purePointAE {κ c C C₀ M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hV : ∀ x y : Plane, planeVariationBound M c C C₀ (spectralKernel M) (bulk κ) x y) :
    ∀ᵐ ω ∂planeLaw,
      PurePointOn (bulk κ) (spectralKernel M ω) ∧ SimpleOn M ω (bulk κ) ∧ DecayOn M ω (bulk κ) := by
  filter_upwards [ae_purePointOn hc hM hV, ae_simpleOn_univ hM, ae_decayOn hc hM hV]
    with ω hpp hsimp hdecay
  exact ⟨hpp, fun e _ => hsimp e (Set.mem_univ e), hdecay⟩

end Anderson2D
