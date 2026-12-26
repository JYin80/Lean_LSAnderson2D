module

public import AndersonEdge.Decay.Site
public import Anderson2D.Spectral.Averaging

/-!
# The variation of the spectral measure on tori

The scalar average of §4.6 [ext:3.6] and (2.18) [main:variation] on every torus, with a rate that
depends on the energy.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The time evolution is bounded by the variation, sample by sample, (2.18) [main:variation]. -/
theorem torusOrbit_le {l : ℕ} [NeZero l] (M : ℝ) (J : Set ℝ) (x y : Site l) (ω : Site l → ℝ) :
    torusOrbit M J x y ω ≤ torusVar M J x y ω := by
  classical
  refine iSup_le fun v => iSup_le fun U => iSup_le fun h => iSup_le fun t => ?_
  rw [torusVar, torusSum_eq_frame h J (fun _ _ c hc => by
    have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
    simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, hc', one_mul])]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs
  · have he : ‖Complex.exp (-Complex.I * t * v j)‖ₑ = 1 := by
      have : -Complex.I * (t : ℂ) * (v j : ℂ) = ((-(t * v j) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [← ofReal_norm, this, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    have hs : ‖star (U x j)‖ₑ = ‖U x j‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_star]
    rw [eNorm_mul, he, one_mul, atomEntry, eNorm_mul, hs, mul_comm]
  · simp

/-- The scalar inequality of §4.6 [ext:3.6], for every Borel set and every torus. -/
theorem torusVar_le_green {lam : ℝ} (hlam : 0 < lam) {J : Set ℝ} (hJ : MeasurableSet J) {l : ℕ}
    [NeZero l] (x y : Site l) :
    ∫⁻ ω, torusVar (invDisorder lam) J x y ω ∂noiseLaw l ≤
      ENNReal.ofReal (2 * (Real.sqrt lam)⁻¹) * ∫⁻ E in J, ∫⁻ ω,
        ENNReal.ofReal (greenHalf (invDisorder lam) E x y ω) ∂noiseLaw l := by
  classical
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  have hae : ∀ᵐ ω ∂noiseLaw l, torusVar (invDisorder lam) J x y ω =
      ENNReal.ofReal (Anderson2D.torusVariation (invDisorder lam) J x y ω) := by
    filter_upwards [Anderson2D.torusVariation_realizes (l := l) hM J x y] with ω hω
    obtain ⟨⟨v, U, h⟩, hall⟩ := hω
    have h' : simpleFrame (invDisorder lam) ω v U := h
    rw [(hall v U h).2.2, torusVar, torusSum_eq_frame h' J (fun _ _ c hc => by
      have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
      simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, hc', one_mul]),
      Anderson2D.frameVariation, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => by split_ifs <;> positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Anderson2D.atomEntry, norm_mul, norm_star, mul_comm ‖U y j‖,
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    · simp
  have hconst : Real.sqrt (Real.sqrt (invDisorder lam)) = (Real.sqrt lam)⁻¹ := by
    rw [sqrt_invDisorder hlam, Real.sqrt_inv]
  rw [lintegral_congr_ae hae, ← hconst]
  exact Anderson2D.averaging_torus_le hM hJ x y

/-- (2.18) [main:variation] on tori. Any larger threshold than `S₀` is allowed in the
hypotheses. -/
theorem torusVar_le : ∃ S₀ c C : ℝ, 1 ≤ S₀ ∧ 0 < c ∧ 0 < C ∧ ∀ lam : ℝ, 0 < lam →
    lam ^ 2 * S₀ ≤ 1 → ∀ J : Set ℝ, MeasurableSet J →
      (∀ E ∈ J, S₀ * lam ^ 2 ≤ |E| - shiftedEdge lam) → ∀ (l : ℕ) [NeZero l] (x y : Site l),
        ∫⁻ ω, torusVar (invDisorder lam) J x y ω ∂noiseLaw l ≤ ENNReal.ofReal (C / lam) *
          ∫⁻ E in J, ENNReal.ofReal (Real.exp
            (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * torusDist x y)) := by
  obtain ⟨s₀, c, C, hs₀, hc, hC, h⟩ := site_half (τ₀ := 1) one_pos
  refine ⟨s₀, c, 2 * C, hs₀, hc, by positivity, ?_⟩
  intro lam hlam hsmall J hJ hfar l _ x y
  refine (torusVar_le_green hlam hJ x y).trans ?_
  set f : ℝ → ℝ≥0∞ := fun E => ENNReal.ofReal (Real.exp
    (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * torusDist x y)) with hf
  have hfm : Measurable f := by
    rw [hf]
    fun_prop
  have hsite : ∀ E ∈ J, ∫⁻ ω, ENNReal.ofReal (greenHalf (invDisorder lam) E x y ω) ∂noiseLaw l ≤
      ENNReal.ofReal (C * (Real.sqrt lam)⁻¹) * f E := by
    intro E hE
    have hd := hfar E hE
    have hd0 : 0 ≤ |E| - shiftedEdge lam :=
      le_trans (mul_nonneg (zero_le_one.trans hs₀) (sq_nonneg _)) hd
    set d : ℝ := |E| - shiftedEdge lam with hdd
    set η : ℝ := min 1 (Real.sqrt d) with hη
    have hη0 : 0 ≤ η := le_min zero_le_one (Real.sqrt_nonneg _)
    have hηd : η ^ 2 ≤ d :=
      (pow_le_pow_left₀ hη0 (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hd0)
    have hηs : s₀ * lam ^ 2 ≤ η ^ 2 := by
      rcases le_total 1 (Real.sqrt d) with h1 | h1
      · rw [hη, min_eq_left h1, one_pow, mul_comm]
        exact hsmall
      · rw [hη, min_eq_right h1, Real.sq_sqrt hd0]
        exact hd
    have hlam2 : (0 : ℝ) < lam ^ 2 := pow_pos hlam 2
    have hsqrt : lam * Real.sqrt (η ^ 2 / lam ^ 2) = η := by
      rw [← div_pow, Real.sqrt_sq (div_nonneg hη0 hlam.le), mul_div_cancel₀ _ hlam.ne']
    have hscale : lam ^ 2 * (η ^ 2 / lam ^ 2) = η ^ 2 := mul_div_cancel₀ _ hlam2.ne'
    have hH := h lam (η ^ 2 / lam ^ 2) hlam ((le_div_iff₀ hlam2).2 hηs)
      (hsqrt.trans_le (min_le_left _ _)) E (by rw [one_mul, hscale, ← hdd]; exact hηd) l x y
    rw [hsqrt] at hH
    have hg : ∀ ω, 0 ≤ greenHalf (invDisorder lam) E x y ω := fun _ => Real.sqrt_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hH.2.1 (ae_of_all _ hg)]
    refine (ENNReal.ofReal_le_ofReal hH.2.2).trans_eq ?_
    exact ENNReal.ofReal_mul (mul_nonneg hC.le (inv_nonneg.2 (Real.sqrt_nonneg _)))
  have hint : ∫⁻ E in J, ∫⁻ ω, ENNReal.ofReal (greenHalf (invDisorder lam) E x y ω) ∂noiseLaw l ≤
      ENNReal.ofReal (C * (Real.sqrt lam)⁻¹) * ∫⁻ E in J, f E := by
    rw [← lintegral_const_mul _ hfm]
    exact setLIntegral_mono (hfm.const_mul _) hsite
  have hconst : ENNReal.ofReal (2 * (Real.sqrt lam)⁻¹) * ENNReal.ofReal (C * (Real.sqrt lam)⁻¹) =
      ENNReal.ofReal (2 * C / lam) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (inv_nonneg.2 (Real.sqrt_nonneg _)))]
    congr 1
    have : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ = lam⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hlam.le]
    rw [div_eq_mul_inv, ← this]
    ring
  refine (mul_le_mul_right hint _).trans_eq ?_
  rw [← mul_assoc, hconst]

end AndersonEdge
