module

public import AndersonEdge.Cond.Curves
public import AndersonEdge.Cond.Output
public import AndersonEdge.Cond.Reference
public import AndersonEdge.Public.Sample

/-!
# The conditional law of the radius

(2.9) [eq:C] of Theorem 2 [th:law] for the conditional sample mean, §70.4 [ss:conditional:4]: the
distance of the laws of the curve from (70.1) [disp:conditional:1], the inversion of the first level
at `R = L^α` and the choice of the constants.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- **(70.1) [disp:conditional:1] as a distance of measures**, §70.4 [ss:conditional:4]: the
conditional law of the curve is within `C s^{-d / 2}` of the normalized integral of the kernels of
the same torus over the window. -/
theorem condCurve_dist {l : ℕ} [NeZero l] {C d sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {I : Set ℝ} (hI : MeasurableSet I) (hv : 0 < volume I) (B : CondBounds C d sg h I l)
    {Λ : Measure Curve} (hΛ : IsCondMark l (invDisorder h) (branchSet sg h I) (torusCurve h) Λ) :
    IsProbabilityMeasure (mixLaw (curveKernel sg h l) I) ∧
      blDist Λ (mixLaw (curveKernel sg h l) I) ≤ C * (l * h) ^ (-(d / 2)) := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJ := (measurableSet_branchSet_iff hsg hh I).2 hI
  have hvJ : 0 < volume (branchSet sg h I) := by
    rw [volume_branchSet hsg hh]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hv.ne'
  have hs : (0 : ℝ) < l * h := mul_pos (by exact_mod_cast NeZero.pos l) hh
  have a0 : ENNReal.ofReal ((l * h) ^ 2)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have val : ∀ {H : Curve → ℝ≥0∞}, Measurable H →
      ∫⁻ F, H F ∂mixLaw (curveKernel sg h l) I = (∫⁻ ω, torusSum (l := l) (invDisorder h)
        (branchSet sg h I) (fun _ ψ => H (torusCurve h ψ)) ω ∂noiseLaw l) / stateMean l sg h I := by
    intro H hH
    have one : ∀ {H : Curve → ℝ≥0∞}, Measurable H → ∫⁻ v in I, ∫⁻ F, H F ∂curveKernel sg h l v =
        ENNReal.ofReal ((l * h) ^ 2)⁻¹ * ∫⁻ ω, torusSum (l := l) (invDisorder h)
          (branchSet sg h I) (fun _ ψ => H (torusCurve h ψ)) ω ∂noiseLaw l := fun {H} hH => by
      simp only [(curveKernel_spec sg hh _).2 H hH]
      exact lintegral_kernelNu hsg hh hI (isMark_curve hh hH)
    have o1 := one (H := fun _ => 1) measurable_const
    simp only [lintegral_one] at o1
    rw [mixLaw_lintegral (measurable_curveKernel hsg hh) I hH, one hH, o1, stateMean,
      ENNReal.mul_div_mul_left _ _ a0 ENNReal.ofReal_ne_top]
  have hP : IsProbabilityMeasure (mixLaw (curveKernel sg h l) I) := by
    refine ⟨?_⟩
    rw [← lintegral_one, val (H := fun _ => 1) measurable_const]
    exact ENNReal.div_self B.mean.1 B.mean.2
  have := hΛ.1
  refine ⟨hP, (blDist_le_iff _ _).2 fun G hG => ?_⟩
  have hGm : Measurable G := hG.lip.continuous.measurable
  rw [condMark_integral hM hJ hvJ hΛ hGm hG.bound,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (Integrable.of_bound (μ := mixLaw (curveKernel sg h l) I) hGm.aestronglyMeasurable 1
        (ae_of_all _ hG.bound)),
    val hGm.ennreal_ofReal, val (H := fun F => ENNReal.ofReal (-G F)) hGm.neg.ennreal_ofReal,
    ENNReal.toReal_div, ENNReal.toReal_div, ← sub_div]
  exact B.curve G hG

/-- **The conditional mean of the radius against the mixture**, §70.4 [ss:conditional:4]: for a
window in the range of `R` with the bound (70.1) [disp:conditional:1], at a mesh `h ≤ R^{-A}` and
scaled side `s ≥ R`. The error is `2 h` for the rounding, `R⁻¹` for the inversion and `R^{1 + H}`
times the distance `C s^{-d / 2}` of the laws of the curve. -/
theorem condMean_near (hL : LastTest) (hG : GrowTest) : ∃ C₃ A H C₀ : ℝ, 3 ≤ C₃ ∧ 1 ≤ A ∧ 1 ≤ H ∧
    0 < C₀ ∧ ∀ (C d sg h R : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l], IsEdgeSign sg → 0 < h →
    h ≤ R ^ (-A) → R ≤ l * h → MeasurableSet I → 0 < volume I → volume I ≠ ∞ →
    (∀ v ∈ I, Real.exp (C₃ * (1 + |v|)) ≤ R) → CondBounds C d sg h I l →
    ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
      |condMean l (invDisorder h) (branchSet sg h I) (fun r => φ (h * r)) -
        ∫ F, φ F.hit ∂mixLaw limitLaw I| ≤
        2 * h + C₀ * (R⁻¹ + R ^ (1 + H) * (C * (l * h) ^ (-(d / 2)))) := by
  obtain ⟨Ca, H, C₁, hCa, hH, hC₁, H1⟩ := mix_invert hL hG
  obtain ⟨Cb, hCb, H2⟩ := torus_mix hL hG
  obtain ⟨A, C₂, hA, hC₂, H2⟩ := H2 (2 * H + 23) (by linarith)
  refine ⟨max Ca Cb, max A 1, H, C₁ * (1 + C₂), hCa.trans (le_max_left _ _), le_max_right _ _, hH,
    by positivity, ?_⟩
  intro C d sg h R I l _ hsg hh hhR hl hI h0 h1 hR B φ hφ hφ'
  have mono : ∀ x, x ≤ max Ca Cb → ∀ v ∈ I, Real.exp (x * (1 + |v|)) ≤ R := fun x hx v hv =>
    (Real.exp_le_exp.2 (by gcongr)).trans (hR v hv)
  have hR1 : 1 ≤ R := by
    obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero h0.ne'
    exact (Real.one_le_exp (by positivity)).trans (hR v hv)
  have hR0 : 0 < R := by linarith
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hJ := (measurableSet_branchSet_iff hsg hh I).2 hI
  have hvJ : 0 < volume (branchSet sg h I) := by
    rw [volume_branchSet hsg hh]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' h0.ne'
  obtain ⟨Λ, hΛ⟩ := exists_condMark (l := l) hM hJ hvJ (measurable_torusCurve hh)
    fun ψ c hc => torusCurve_congr h fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  have pΛ := hΛ.1
  obtain ⟨pm, d1⟩ := condCurve_dist hsg hh hI h0 B hΛ
  have d2 := H2 h R I hh (hhR.trans (Real.rpow_le_rpow_of_exponent_le hR1
    (neg_le_neg (le_max_left _ _)))) hI h0 h1 (mono _ (le_max_right _ _)) l hl sg hsg
  have pl : IsFiniteMeasure (mixLaw limitLaw I) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    rw [← lintegral_one, mixLaw_lintegral (measurable_limitLaw hL hG) I measurable_const]
    simp only [lintegral_one]
    exact ENNReal.div_self_le_one
  have tri := (blDist_metric Λ (mixLaw (curveKernel sg h l) I) (mixLaw limitLaw I)).2.2.1
  have a1 := condMean_curve hM hh hJ hvJ hΛ hφ hφ'
  have a2 := H1 R I hI h0 h1 (mono _ (le_max_left _ _)) Λ pΛ φ hφ hφ'
  have pw : R ^ (1 + H) * R ^ (1 - (2 * H + 23)) ≤ R⁻¹ := by
    rw [← Real.rpow_add hR0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have a3 : R ^ (1 + H) * blDist Λ (mixLaw limitLaw I) ≤
      R ^ (1 + H) * (C * (l * h) ^ (-(d / 2))) + C₂ * R⁻¹ := by
    calc _ ≤ R ^ (1 + H) * (C * (l * h) ^ (-(d / 2)) + C₂ * R ^ (1 - (2 * H + 23))) := by
          gcongr
          exact tri.trans (add_le_add d1 d2)
      _ = R ^ (1 + H) * (C * (l * h) ^ (-(d / 2))) +
          C₂ * (R ^ (1 + H) * R ^ (1 - (2 * H + 23))) := by ring
      _ ≤ _ := by gcongr
  have b0 : 0 ≤ R ^ (1 + H) * (C * (l * h) ^ (-(d / 2))) := by
    have : 0 ≤ C * (l * h) ^ (-(d / 2)) := (blDist_metric Λ _ Λ).1.trans d1
    positivity
  refine (abs_sub_le _ (∫ F, φ F.hit ∂Λ) _).trans (add_le_add a1 (a2.trans ?_))
  rw [mul_assoc]
  gcongr
  have r0 : 0 < R⁻¹ := by positivity
  nlinarith [mul_nonneg hC₂.le b0]

/-- **The choice `R = L^α`**, §70.4 [ss:conditional:4], with `α = min(1/(4A), d/(8D))` and
`D = 2 H + 23`: the scale `R` is admissible for the mesh and the side, a strip `|v| ≤ b log L` is in
the range of `R`, and the error of the radius is at most `L^{-η}`. The constants precede the mesh
and the side. -/
theorem radius_rows {C₃ A H C₀ C d : ℝ} (hC₃ : 0 < C₃) (hA : 1 ≤ A) (hH : 1 ≤ H) (hC₀ : 0 < C₀)
    (hC : 0 ≤ C) (hd : 0 < d) : ∃ α η b L₀ : ℝ, α = min (1 / (4 * A)) (d / (8 * (2 * H + 23))) ∧
      0 < α ∧ 0 < η ∧ 0 < b ∧ 1 < L₀ ∧ ∀ L h s : ℝ, L₀ ≤ L → 0 < h → h ≤ L⁻¹ → L ≤ s →
        h ≤ (L ^ α) ^ (-A) ∧ L ^ α ≤ s ∧
        (∀ v : ℝ, |v| ≤ b * Real.log L → Real.exp (C₃ * (1 + |v|)) ≤ L ^ α) ∧
        2 * h + C₀ * ((L ^ α)⁻¹ + (L ^ α) ^ (1 + H) * (C * s ^ (-(d / 2)))) ≤ L ^ (-η) := by
  set α := min (1 / (4 * A)) (d / (8 * (2 * H + 23))) with hα
  have a0 : 0 < α := by positivity
  have a1 : α * A ≤ 1 / 4 := by
    calc _ ≤ 1 / (4 * A) * A := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  have a2 : α * (2 * H + 23) ≤ d / 8 := by
    calc _ ≤ d / (8 * (2 * H + 23)) * (2 * H + 23) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set K := 2 + C₀ * (1 + C) with hK
  have K0 : 0 < K := by positivity
  have K1 : 1 < K := by nlinarith [mul_pos hC₀ (show 0 < 1 + C by linarith)]
  refine ⟨α, α / 2, α / (2 * C₃), max (K ^ (2 / α)) (Real.exp (C₃ * (2 / α))), hα, a0,
    by positivity, by positivity, lt_max_of_lt_right (Real.one_lt_exp_iff.2 (by positivity)), ?_⟩
  intro L h s hL hh hhL hLs
  have L1 : 1 < L := (lt_max_of_lt_right (Real.one_lt_exp_iff.2 (by positivity))).trans_le hL
  have L0 : 0 < L := by linarith
  have αle : α ≤ 1 := by nlinarith
  have k1 : K ≤ L ^ (α / 2) := by
    have := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans hL)
      (show 0 ≤ α / 2 by positivity)
    rwa [← Real.rpow_mul K0.le, show 2 / α * (α / 2) = 1 by field_simp, Real.rpow_one] at this
  have k2 : C₃ ≤ α / 2 * Real.log L := by
    have := (Real.le_log_iff_exp_le L0).2 ((le_max_right _ _).trans hL)
    calc C₃ = α / 2 * (C₃ * (2 / α)) := by field_simp
      _ ≤ _ := by gcongr
  have e1 : (L ^ α)⁻¹ = L ^ (-α) := (Real.rpow_neg L0.le α).symm
  have hh1 : h ≤ L ^ (-(1 : ℝ)) := by rwa [Real.rpow_neg_one]
  refine ⟨?_, ?_, fun v hv => ?_, ?_⟩
  · rw [← Real.rpow_mul L0.le]
    exact hh1.trans (Real.rpow_le_rpow_of_exponent_le L1.le (by linarith))
  · refine le_trans ?_ hLs
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le L1.le αle
  · rw [Real.rpow_def_of_pos L0]
    refine Real.exp_le_exp.2 ?_
    have : C₃ * |v| ≤ α / 2 * Real.log L := by
      calc _ ≤ C₃ * (α / (2 * C₃) * Real.log L) := by gcongr
        _ = _ := by field_simp
    linarith
  · have b1 : h ≤ L ^ (-α) := hh1.trans
      (Real.rpow_le_rpow_of_exponent_le L1.le (by linarith))
    have b2 : (L ^ α) ^ (1 + H) * s ^ (-(d / 2)) ≤ L ^ (-α) := by
      calc _ ≤ (L ^ α) ^ (1 + H) * L ^ (-(d / 2)) := by
            gcongr ?_ * ?_
            exact Real.rpow_le_rpow_of_nonpos L0 hLs (by linarith)
        _ = L ^ (α * (1 + H) + -(d / 2)) := by rw [← Real.rpow_mul L0.le, ← Real.rpow_add L0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le L1.le (by nlinarith)
    rw [e1]
    have b3 : L ^ (-α) = L ^ (-(α / 2)) * L ^ (-(α / 2)) := by
      rw [← Real.rpow_add L0, ← neg_add, add_halves]
    have b4 : L ^ (α / 2) * L ^ (-(α / 2)) = 1 := by
      rw [← Real.rpow_add L0, add_neg_cancel, Real.rpow_zero]
    have p0 : 0 < L ^ (-(α / 2)) := by positivity
    calc _ ≤ 2 * L ^ (-α) + C₀ * (L ^ (-α) + C * L ^ (-α)) := by
          have : (L ^ α) ^ (1 + H) * (C * s ^ (-(d / 2))) =
            C * ((L ^ α) ^ (1 + H) * s ^ (-(d / 2))) := by ring
          rw [this]
          gcongr
      _ = K * L ^ (-(α / 2)) * L ^ (-(α / 2)) := by rw [b3, hK]; ring
      _ ≤ L ^ (α / 2) * L ^ (-(α / 2)) * L ^ (-(α / 2)) := by gcongr
      _ = _ := by rw [b4, one_mul]

/-- **(2.9) [eq:C] of Theorem 2 [th:law] for the conditional sample mean**, §70.4
[ss:conditional:4], for the laws `P_v` of the radius and every density of (2.10) [eq:D]. -/
theorem condLaw_of (hL : LastTest) (hG : GrowTest) {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    CondLaw ρ radiusLaw := by
  obtain ⟨b, hb, HS⟩ := sample_strip hL hG
  obtain ⟨D₀, HB⟩ := sample_bounds
  obtain ⟨s₀, C, hs₀, hC, HB⟩ := HB (1 / 160) D₀ (by norm_num) (by norm_num) le_rfl
  obtain ⟨b₁, L₁, hb₁, hL₁, HW⟩ := window_log hb HS (β := 1 / 160) (D := D₀) (by norm_num)
    (by norm_num)
  obtain ⟨C₃, A, H, C₀, hC₃, hA, hH, hC₀, HN⟩ := condMean_near hL hG
  obtain ⟨α, η, b₂, L₂, -, hα, hη, hb₂, hL₂, HR⟩ := radius_rows (d := 1 / 160 / 100)
    (show 0 < C₃ by linarith) hA hH hC₀ (show 0 ≤ C by linarith) (by norm_num)
  refine ⟨min b₁ b₂, η, max (max L₁ L₂) s₀, by positivity, hη,
    lt_max_of_lt_left (lt_max_of_lt_left hL₁), ?_⟩
  intro lam hlam sg hsg l _ hl I hI h0 h2 hIb φ hφ hφ'
  set L := min lam⁻¹ (l * lam) with hLdef
  have l1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hl)
  have l2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hl)
  have l3 : s₀ ≤ L := (le_max_right _ _).trans hl
  have log0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have sub : ∀ x, min b₁ b₂ ≤ x → I ⊆ Set.Icc (-(x * Real.log L)) (x * Real.log L) := fun x hx =>
    hIb.trans (Set.Icc_subset_Icc (by gcongr) (by gcongr))
  obtain ⟨u, w, W⟩ := HW lam hlam sg hsg l l1 I hI h0 h2 (sub _ (min_le_left _ _))
  have B := HB sg lam u w I l W (l3.trans (min_le_right _ _))
  obtain ⟨r1, r2, r3, r4⟩ := HR L lam (l * lam) l2 hlam
    (by rw [← inv_inv lam]; exact inv_anti₀ (by linarith) (min_le_left _ _)) (min_le_right _ _)
  have range : ∀ v ∈ I, |v| ≤ b₂ * Real.log L := fun v hv => abs_le.2 (sub _ (min_le_right _ _) hv)
  have h2' : volume I ≠ ∞ := ne_top_of_le_ne_top (by norm_num) h2
  have key := HN C (1 / 160 / 100) sg lam (L ^ α) I l hsg hlam r1 r2 hI.measurableSet h0 h2'
    (fun v hv => r3 v (range v hv)) B φ hφ hφ'
  rw [mix_radiusLaw hL hG hρ hI.measurableSet h0 h2' range hφ'.continuous.measurable hφ] at key
  exact key.trans r4

end AndersonEdge
