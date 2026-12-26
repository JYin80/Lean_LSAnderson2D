module

public import AndersonEdge.Annular.Packet
public import AndersonEdge.Packet.Forms
public import Anderson2D.Grid.Space

/-!
# The massive corrector on the core of a tile

The mean (45.3) [eq:P43] of the counterterm, the bond expansion (45.5) [eq:P46], and the probability
of the bounds (45.4) [eq:P44].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Packet

/-! ### The notation of §21.3 [sub:propagate-3] and §45.2 [sub:packet-2] -/

/-- The standard Gaussian law on the sites is the law of the noise. -/
private lemma background_law (N : ℕ) [NeZero N] : stdGauss (Site N) = noiseLaw N := by
  unfold stdGauss noiseLaw
  rfl

/-! ### The probability of the bounds -/

/-- The failure rate of (45.4) [eq:P44] on the core of a tile tends to zero as `u` grows. -/
private lemma background_rate_tendsto (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun u : ℝ => C * (u ^ (-0.06 : ℝ) +
      u ^ (-0.44 : ℝ) * (1 + Real.log u) ^ 24 + u ^ (-1 : ℝ) + u * Real.exp (-(c * u))))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun u : ℝ => C * (u ^ (-0.06 : ℝ) +
      u ^ (-0.44 : ℝ) * (1 + Real.log u) ^ 24 + u ^ (-1 : ℝ) + u * Real.exp (-(c * u))))
      Filter.atTop (nhds (C * (0 + 0 + 0 + 0))) := by
    refine ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.06)).add ?_).add
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1))).add ?_).const_mul C
    · have h1 : (fun u : ℝ => (1 + Real.log u)) =o[Filter.atTop] fun u => u ^ (0.01 : ℝ) := by
        refine Asymptotics.IsLittleO.add ?_ (isLittleO_log_rpow_atTop (by norm_num))
        exact Asymptotics.isLittleO_const_left.mpr (Or.inr
          (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by norm_num))))
      have h2 := (h1.pow (n := 24) (by norm_num)).tendsto_div_nhds_zero
      have h3 : Filter.Tendsto (fun u : ℝ => u ^ (-0.2 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h4 := h3.mul h2
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with u hu
      have e : (u ^ (0.01 : ℝ)) ^ 24 = u ^ (0.24 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
      have e2 : u ^ (-0.44 : ℝ) = u ^ (-0.2 : ℝ) * (u ^ (0.24 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hu.le, ← Real.rpow_add hu]; norm_num
      rw [e, e2]
      ring
    · have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.tendsto_id.const_mul_atTop hc)
      have h2 := this.const_mul c⁻¹
      rw [mul_zero] at h2
      refine h2.congr fun u => ?_
      simp only [Function.comp, id, pow_one]
      field_simp
  rwa [show C * (0 + 0 + 0 + 0) = (0 : ℝ) by ring] at hlim

/-- (45.4) [eq:P44] for `|d| ≤ d₀` and `log M ≤ Λ u`: the bounds fail with small probability under
the prior, before any choice of controls. -/
theorem background_prob' (Λ : ℝ) (hΛ : 0 < Λ) : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ u₀ : ℝ, ∀ M d : ℝ, 1 ≤ M → |d| ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    Real.log M ≤ Λ * edgeU M (4 - d) →
    stdGauss (Site (coreSide M)) {X | ¬ BackgroundOK C M d X} ≤ ENNReal.ofReal ε := by
  obtain ⟨d₀, C, c, u₀, hd₀, hC, hc, H⟩ := Annular.background_rate' Λ hΛ
  refine ⟨d₀, C, hd₀, hC, fun ε hε => ?_⟩
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.mp
    ((background_rate_tendsto C hc).eventually (gt_mem_nhds hε))
  refine ⟨max u₀ u₁, fun M d hM hd hu hΛM => ?_⟩
  rw [background_law]
  exact (H M d hM hd ((le_max_left _ _).trans hu) hΛM).trans
    (ENNReal.ofReal_le_ofReal (hu₁ _ ((le_max_right _ _).trans hu)).le)

/-- For `0 ≤ d` the size bounds the logarithm of the inverse variance, with `Λ = 4π`. -/
private lemma background_log_le {M d : ℝ} (hM : 1 ≤ M) (hd : 0 ≤ d) (hd' : d ≤ 4) :
    Real.log M ≤ 4 * Real.pi * edgeU M (4 - d) := by
  have h1 : Real.log M / (4 * Real.pi) ≤ edgeU M (4 - d) := by
    rw [edgeU, abs_of_nonneg (by linarith), sub_sub_cancel]
    linarith [mul_nonneg hd (zero_le_one.trans hM), mul_nonneg (zero_le_one.trans hM) hd]
  rwa [div_le_iff₀' (by positivity)] at h1

/-- (45.4) [eq:P44]: the bounds fail with small probability under the prior, before any choice of
controls. -/
theorem background_prob : ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ M d : ℝ,
    1 ≤ M → 0 ≤ d → d ≤ d₀ → u₀ ≤ edgeU M (4 - d) →
    stdGauss (Site (coreSide M)) {X | ¬ BackgroundOK C M d X} ≤ ENNReal.ofReal ε := by
  obtain ⟨d₀, C, hd₀, hC, H⟩ := background_prob' (4 * Real.pi) (by positivity)
  refine ⟨min d₀ 4, C, lt_min hd₀ (by norm_num), hC, fun ε hε => (H ε hε).imp fun u₀ H' => ?_⟩
  refine fun M d hM hd hd' hu => H' M d hM ?_ hu
    (background_log_le hM hd (hd'.trans (min_le_right _ _)))
  rw [abs_of_nonneg hd]
  exact hd'.trans (min_le_left _ _)

end AndersonEdge.Packet
