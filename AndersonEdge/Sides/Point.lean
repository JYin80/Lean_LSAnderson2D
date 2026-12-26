module

public import AndersonEdge.Count.MarkLaw
public import AndersonEdge.Invert.Main
public import AndersonEdge.Join.Premise
public import AndersonEdge.Count.Positive
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Relative bounds at one energy

"Take `h ↓ 0` on shrinking neighborhoods, using slack in the radii", §69.7 [ss:limit:7]: a relative
bound of the intensity on small windows, uniform in the mesh, passes to the law at one energy.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- A continuous function with nonnegative integrals over all small closed windows about `v` is
nonnegative at `v`: the "shrinking neighborhoods" of §69.7 [ss:limit:7]. -/
private theorem point_windows {g : ℝ → ℝ} (hg : Continuous g) {v w₀ : ℝ} (hw₀ : 0 < w₀)
    (h : ∀ w, 0 < w → w ≤ w₀ → 0 ≤ ∫ u in Set.Icc (v - w) (v + w), g u) : 0 ≤ g v := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.eventually_lt_const (show g v < g v / 2 by linarith))
  set w := min w₀ (δ / 2) with hw
  have hw0 : 0 < w := lt_min hw₀ (half_pos hδ)
  have h1 := h w hw0 (min_le_left _ _)
  have h2 : ∫ u in Set.Icc (v - w) (v + w), g u ≤ ∫ _u in Set.Icc (v - w) (v + w), g v / 2 := by
    refine setIntegral_mono_on (hg.continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (by simp)) measurableSet_Icc fun u hu => (H ?_).le
    rw [Real.dist_eq]
    have : w ≤ δ / 2 := min_le_right _ _
    exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) (by linarith : w < δ)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at h2
  nlinarith

/-- At one mesh the marked mean of `c φ(λr)` on the plane, `c ≥ 0` and `φ ≥ 0`, is at most `c q`
times the full intensity if the intensity of `φ(λr)` is at most `q` times it, §69.7 [ss:limit:7]. -/
private theorem point_mean_le {lam c q : ℝ} (hl : 0 < lam) (hc : 0 ≤ c) (hq : 0 ≤ q) {I : Set ℝ}
    (hI : MeasurableSet I) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (h : Space.plane.intensity (invDisorder lam) (branchSet 1 lam I)
        (fun _ r => ENNReal.ofReal (φ (lam * r))) ≤
      ENNReal.ofReal q * Space.plane.total (invDisorder lam) (branchSet 1 lam I) fun _ => 1) :
    Space.plane.markedMean (invDisorder lam) (branchSet 1 lam I) (fun r => c * φ (lam * r)) ≤
      c * (q * (Space.plane.total (invDisorder lam) (branchSet 1 lam I) fun _ => 1).toReal) := by
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  obtain ⟨Λ, -, -, hΛ⟩ := Space.plane.exists_markLaw hM
    ((measurableSet_branchSet_iff (sg := 1) (Or.inl rfl) hl I).2 hI)
  have hT : (Space.plane.total (invDisorder lam) (branchSet 1 lam I) fun _ => 1) ≠ ⊤ :=
    ((Space.total_le_one _ _ _).trans_lt ENNReal.one_lt_top).ne
  -- the negative part of the mark vanishes
  have u1 : Space.plane.intensity (invDisorder lam) (branchSet 1 lam I)
      (fun _ r => ENNReal.ofReal (-(c * φ (lam * r)))) = 0 := by
    rw [hΛ (fun _ r => ENNReal.ofReal (-(c * φ (lam * r)))) fun _ => measurable_const]
    refine (lintegral_congr fun p => ?_).trans lintegral_zero
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (mul_nonneg hc (hφ _)))
  have u2 : Space.plane.intensity (invDisorder lam) (branchSet 1 lam I)
      (fun _ r => ENNReal.ofReal (c * φ (lam * r))) = ENNReal.ofReal c *
        Space.plane.intensity (invDisorder lam) (branchSet 1 lam I)
          (fun _ r => ENNReal.ofReal (φ (lam * r))) := by
    rw [hΛ (fun _ r => ENNReal.ofReal (c * φ (lam * r))) fun _ => measurable_const,
      hΛ (fun _ r => ENNReal.ofReal (φ (lam * r))) fun _ => measurable_const,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun p => ENNReal.ofReal_mul hc
  have u3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at u3
  unfold Space.markedMean
  rw [u1, u2, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact mul_le_mul_of_nonneg_left u3 hc

/-- **From windows to one energy, §69.7 [ss:limit:7].** If on every small closed window about `v`
the plane intensity of the mark `φ(hr)` is at most `q` times the full intensity for all small `h`,
then `m_v(φ) ≤ q ρ(v)`. The Lipschitz constant of `φ` is any number, since `v` is fixed. -/
theorem law_point_le (hL : LastTest) (hG : GrowTest)
    {v q w₀ : ℝ} (hq : 0 ≤ q) (hw₀ : 0 < w₀) {K : NNReal} {φ : ℝ → ℝ}
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφ' : LipschitzWith K φ)
    (h : ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      Space.plane.intensity (invDisorder lam) (branchSet 1 lam (Set.Icc (v - w) (v + w)))
          (fun _ r => ENNReal.ofReal (φ (lam * r))) ≤
        ENNReal.ofReal q * Space.plane.total (invDisorder lam)
          (branchSet 1 lam (Set.Icc (v - w) (v + w))) fun _ => 1) :
    ∫ F, φ F.hit ∂limitLaw v ≤ q * (limitLaw v).real Set.univ := by
  obtain ⟨b, γ, L₀, hb, hγ, hL₀, H⟩ := radius_intensity hL hG
  have hρc : Continuous fun u => (limitLaw u).real Set.univ :=
    (limitLaw_mass_bounds hL hG).1.continuous
  have hmc : Continuous fun u => ∫ F, φ F.hit ∂limitLaw u :=
    hitMean_continuous hL hG (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ'.continuous 1
      fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ x).1]; exact (hφ x).2)
  -- (69.2) [disp:limit:2] takes the Lipschitz constant one, so the mark is divided by `k`
  obtain ⟨k, hk1, hkK⟩ : ∃ k : ℝ, 1 ≤ k ∧ (K : ℝ) ≤ k :=
    ⟨max K 1, le_max_right _ _, le_max_left _ _⟩
  have hk0 : 0 < k := by linarith
  have hψ0 : ∀ x, 0 ≤ k⁻¹ * φ x := fun x => mul_nonneg (inv_nonneg.2 hk0.le) (hφ x).1
  have hψ1 : ∀ x, |k⁻¹ * φ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hψ0 x)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hk1) (hφ x).2 (hφ x).1 zero_le_one).trans_eq
      (one_mul 1)
  have hψ2 : LipschitzWith 1 fun x => k⁻¹ * φ x := LipschitzWith.of_dist_le_mul fun x y => by
    have h1 := hφ'.dist_le_mul x y
    rw [Real.dist_eq] at h1 ⊢
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hk0), NNReal.coe_one, one_mul,
      inv_mul_le_iff₀ hk0]
    exact h1.trans (mul_le_mul_of_nonneg_right hkK dist_nonneg)
  -- it is enough to integrate over the windows
  refine sub_nonneg.1 (point_windows (g := fun u => q * (limitLaw u).real Set.univ -
    ∫ F, φ F.hit ∂limitLaw u) ((continuous_const.mul hρc).sub hmc) hw₀ fun w hw hww => ?_)
  have i1 : IntegrableOn (fun u => (limitLaw u).real Set.univ) (Set.Icc (v - w) (v + w)) :=
    hρc.continuousOn.integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun u => ∫ F, φ F.hit ∂limitLaw u) (Set.Icc (v - w) (v + w)) :=
    hmc.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub (i1.const_mul q) i2, integral_const_mul, sub_nonneg]
  set m := ∫ u in Set.Icc (v - w) (v + w), (limitLaw u).real Set.univ with hm
  set x := ∫ u in Set.Icc (v - w) (v + w), ∫ F, φ F.hit ∂limitLaw u with hx
  -- the bound at one mesh
  have main : ∀ᶠ lam in 𝓝[>] (0 : ℝ), k⁻¹ * x ≤
      (lam⁻¹) ^ (-γ) * m + k⁻¹ * q * ((1 + (lam⁻¹) ^ (-γ)) * m) := by
    have e1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), |v| + w ≤ b * Real.log lam⁻¹ :=
      ((Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop hb).eventually_ge_atTop
        _
    filter_upwards [h w hw hww, Ioc_mem_nhdsGT (inv_pos.2 (zero_lt_one.trans hL₀)), e1]
      with lam h1 h2 h3
    obtain ⟨hl, hl2⟩ := h2
    have hsz : Space.plane.sizeL lam = lam⁻¹ := by simp only [Space.sizeL]
    obtain ⟨R1, R2⟩ := H lam hl 1 (Or.inl rfl) Space.plane
      (by rw [hsz]; exact (le_inv_comm₀ (zero_lt_one.trans hL₀) hl).2 hl2)
      (Set.Icc (v - w) (v + w)) measurableSet_Icc (by
        rw [hsz]
        intro u hu
        have h4 : |u - v| ≤ w := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have h5 := abs_sub_abs_le_abs_sub u v
        exact abs_le.1 ((by linarith : |u| ≤ |v| + w).trans h3))
    rw [hsz] at R1 R2
    have R1 := R1 (fun y => k⁻¹ * φ y) hψ1 hψ2
    have e2 : ∫ u in Set.Icc (v - w) (v + w), ∫ F, k⁻¹ * φ F.hit ∂limitLaw u = k⁻¹ * x := by
      simp only [integral_const_mul, hx]
    rw [e2] at R1
    have u3 := point_mean_le hl (inv_nonneg.2 hk0.le) hq measurableSet_Icc (fun y => (hφ y).1) h1
    have u4 : (lam ^ 2)⁻¹ * Space.plane.markedMean (invDisorder lam)
          (branchSet 1 lam (Set.Icc (v - w) (v + w))) (fun r => k⁻¹ * φ (lam * r)) ≤
        k⁻¹ * q * ((lam ^ 2)⁻¹ * (Space.plane.total (invDisorder lam)
          (branchSet 1 lam (Set.Icc (v - w) (v + w))) fun _ => 1).toReal) := by
      refine (mul_le_mul_of_nonneg_left u3 (inv_nonneg.2 (sq_nonneg lam))).trans_eq ?_
      ring
    have u5 : k⁻¹ * q * ((lam ^ 2)⁻¹ * (Space.plane.total (invDisorder lam)
          (branchSet 1 lam (Set.Icc (v - w) (v + w))) fun _ => 1).toReal) ≤
        k⁻¹ * q * ((1 + (lam⁻¹) ^ (-γ)) * m) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 R2).2])
        (mul_nonneg (inv_nonneg.2 hk0.le) hq)
    linarith [(abs_le.1 R1).1]
  -- the mesh tends to zero
  have lim : Tendsto (fun lam : ℝ => (lam⁻¹) ^ (-γ) * m + k⁻¹ * q * ((1 + (lam⁻¹) ^ (-γ)) * m))
      (𝓝[>] 0) (𝓝 (0 * m + k⁻¹ * q * ((1 + 0) * m))) := by
    have := (tendsto_rpow_neg_atTop hγ).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    exact (this.mul_const m).add (((this.const_add 1).mul_const m).const_mul _)
  have h6 : k⁻¹ * x ≤ k⁻¹ * (q * m) := (ge_of_tendsto lim main).trans_eq (by ring)
  exact le_of_mul_le_mul_left h6 (inv_pos.2 hk0)

/-- The same for a set of radii: a bound for the states with `hr` in `S` on small windows gives the
bound at `v` for every set `T` whose `ε`-neighbourhood lies in `S`, "using slack in the radii",
§69.7 [ss:limit:7]. -/
theorem point_set_le (hL : LastTest) (hG : GrowTest)
    {v q w₀ ε : ℝ} (hq : 0 ≤ q) (hw₀ : 0 < w₀) (hε : 0 < ε) {S T : Set ℝ}
    (hST : ∀ x ∈ T, ∀ y, |y - x| < ε → y ∈ S)
    (h : ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      Space.plane.intensity (invDisorder lam) (branchSet 1 lam (Set.Icc (v - w) (v + w)))
          (Space.ind fun _ r => lam * r ∈ S) ≤
        ENNReal.ofReal q * Space.plane.total (invDisorder lam)
          (branchSet 1 lam (Set.Icc (v - w) (v + w))) fun _ => 1) :
    (limitLaw v).real {F | F.hit ∈ T} ≤ q * (limitLaw v).real Set.univ := by
  have := (limitLaw_spec hL hG).1 v
  -- the cutoff: one on `T`, zero outside `S`, Lipschitz with constant `1 / ε`
  set φ : ℝ → ℝ := fun x => (thickenedIndicator hε T x : ℝ) with hφd
  have hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x =>
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.2 (thickenedIndicator_le_one hε T x)⟩
  have hφ' : LipschitzWith (Real.toNNReal ε)⁻¹ φ := LipschitzWith.of_dist_le_mul fun x y => by
    have h1 := (lipschitzWith_thickenedIndicator hε T).dist_le_mul x y
    rwa [NNReal.dist_eq] at h1
  have hS : ∀ y, y ∉ S → φ y = 0 := fun y hy => by
    have h1 : y ∉ Metric.thickening ε T := fun h2 => by
      obtain ⟨x, hx, hd⟩ := Metric.mem_thickening_iff.1 h2
      rw [Real.dist_eq] at hd
      exact hy (hST x hx y hd)
    simp only [hφd, thickenedIndicator_zero hε T h1, NNReal.coe_zero]
  have h1 := law_point_le hL hG hq hw₀ hφ hφ' fun w hw hww => by
    filter_upwards [h w hw hww, self_mem_nhdsWithin] with lam h1 (h2 : 0 < lam)
    refine le_trans ?_ h1
    have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
    obtain ⟨Λ, -, -, hΛ⟩ := Space.plane.exists_markLaw hM
      ((measurableSet_branchSet_iff (sg := 1) (Or.inl rfl) h2 (Set.Icc (v - w) (v + w))).2
        measurableSet_Icc)
    rw [hΛ (fun _ r => ENNReal.ofReal (φ (lam * r))) fun _ => measurable_const,
      hΛ (Space.ind fun _ r => lam * r ∈ S) fun _ => measurable_const]
    refine lintegral_mono fun p => ?_
    by_cases hp : lam * p.2 ∈ S
    · simp only [Space.ind, ite_eq_left hp]
      exact ENNReal.ofReal_le_one.2 (hφ _).2
    · rw [hS _ hp, ENNReal.ofReal_zero]; exact zero_le
  -- Markov at level one
  have hi : Integrable (fun F : Curve => φ F.hit) (limitLaw v) :=
    Integrable.of_bound (hφ'.continuous.measurable.comp measurable_curve_hit).aestronglyMeasurable 1
      (ae_of_all _ fun F => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ _).1]; exact (hφ _).2)
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun F : Curve => (hφ F.hit).1) hi 1
  rw [one_mul] at h2
  have h3 : {F : Curve | F.hit ∈ T} ⊆ {F | 1 ≤ φ F.hit} := fun F (hF : F.hit ∈ T) => by
    simp only [Set.mem_ofPred_eq, hφd, thickenedIndicator_one hε T hF, NNReal.coe_one, le_refl]
  exact (measureReal_mono h3).trans (h2.trans h1)

end AndersonEdge
