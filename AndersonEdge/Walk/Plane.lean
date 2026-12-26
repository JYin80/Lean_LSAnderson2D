module

public import AndersonEdge.Walk.Torus

/-!
# The path formula on the plane

(9.4) [disp:density:4] on the plane at every fixed `h` and every `t > 0`, by periodic exhaustion.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-- The path side is bounded at fixed `h, t`, uniformly in the space: the integrand is at most
`e^{h² T² / 2}`, §9.2 [ss:density:2]. -/
theorem bridgeTrace_le (X : Space) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    bridgeTrace X h t ≤ ENNReal.ofReal
      ((h ^ 2)⁻¹ * Real.exp (-(t * edgeShift h)) * Real.exp (t ^ 2 / (2 * h ^ 2))) := by
  have h0 : 0 ≤ t / h ^ 2 := by positivity
  have := walkLaw_prob (t / h ^ 2).toNNReal
  have he : h ^ 2 * ((t / h ^ 2) ^ 2 / 2) = t ^ 2 / (2 * h ^ 2) := by
    have := hh.ne'
    field_simp
  have hb : ∀ w : WalkSample, ENNReal.ofReal (Real.exp (h ^ 2 * walkMeet X (t / h ^ 2) w)) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 / (2 * h ^ 2))) := fun w => by
    rw [← he]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (walkMeet_bounds X h0 w).2 (sq_nonneg h)))
  rw [bridgeTrace, ENNReal.ofReal_mul (show (0 : ℝ) ≤ (h ^ 2)⁻¹ *
    Real.exp (-(t * edgeShift h)) by positivity)]
  refine mul_le_mul' le_rfl ((lintegral_mono hb).trans ?_)
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' prob_le_one

/-- The path side of the tori converges to that of the plane, §9.2 [ss:density:2]. -/
theorem bridgeTrace_tendsto {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    Tendsto (fun n : ℕ => bridgeTrace (Space.torus (n + 1) n.succ_pos) h t) atTop
      (𝓝 (bridgeTrace Space.plane h t)) := by
  have h0 : 0 ≤ t / h ^ 2 := by positivity
  have := walkLaw_prob (t / h ^ 2).toNNReal
  unfold bridgeTrace
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
  have hm : ∀ X : Space, Measurable ((walkReturn X (t / h ^ 2)).indicator fun w =>
      ENNReal.ofReal (Real.exp (h ^ 2 * walkMeet X (t / h ^ 2) w))) := fun X =>
    (((walk_measurable X (t / h ^ 2)).2.1.const_mul _).exp.ennreal_ofReal).indicator
      (walk_measurable X (t / h ^ 2)).2.2
  simp only [← lintegral_indicator (walk_measurable _ (t / h ^ 2)).2.2]
  refine tendsto_lintegral_of_dominated_convergence
    (fun _ => ENNReal.ofReal (Real.exp (h ^ 2 * ((t / h ^ 2) ^ 2 / 2)))) (fun n => hm _)
    (fun n => ae_of_all _ fun w => ?_) ?_ (ae_of_all _ fun w => ?_)
  · exact (Set.indicator_le_self _ _ w).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (walkMeet_bounds _ h0 w).2 (sq_nonneg h))))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · -- the integrand at `w` is that of the plane once `n` is at least four times the jump number
    refine tendsto_atTop_of_eventually_const (i₀ := 4 * w.1) fun n hn => ?_
    have hnear : ∀ s : ℝ, 0 ≤ s → s ≤ t / h ^ 2 →
        4 * planeDist (walkPos (t / h ^ 2) w s) 0 < n + 1 := fun s _ _ => by
      have := (walkPos_path (t / h ^ 2) s w).2
      omega
    obtain ⟨h1, h2⟩ := walk_near_same n.succ_pos h0 hnear
    by_cases hw : w ∈ walkReturn Space.plane (t / h ^ 2)
    · rw [Set.indicator_of_mem (h1.2 hw), Set.indicator_of_mem hw, h2]
    · rw [Set.indicator_of_notMem (mt h1.1 hw), Set.indicator_of_notMem hw]

/-- The heat trace with the test cut off at `k + 1` is at most the heat trace. -/
private lemma cut_le (X : Space) {h t : ℝ} (hh : 0 < h) (k : ℕ) :
    edgeTotal X 1 h (fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1)) ≤
      heatTrace X 1 h t := by
  obtain ⟨μ, hμ, -, -⟩ := edgeTotal_measure X (Or.inl rfl : IsEdgeSign 1) hh
  rw [heatTrace, hμ _ (by fun_prop), hμ _ (by fun_prop)]
  exact lintegral_mono fun v => min_le_left _ _

/-- The part of the heat trace above the cut is bounded by the trace at `2t`, §9.2
[ss:density:2]. -/
private lemma le_cut (X : Space) {h t : ℝ} (hh : 0 < h) (k : ℕ) :
    heatTrace X 1 h t ≤
      edgeTotal X 1 h (fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1)) +
        heatTrace X 1 h (2 * t) / (k + 1) := by
  obtain ⟨μ, hμ, -, -⟩ := edgeTotal_measure X (Or.inl rfl : IsEdgeSign 1) hh
  have hp : ∀ v : ℝ, ENNReal.ofReal (Real.exp (-(t * v))) ≤
      min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1) +
        ENNReal.ofReal (Real.exp (-(2 * t * v))) * ((k : ℝ≥0∞) + 1)⁻¹ := fun v => by
    have hsq : ENNReal.ofReal (Real.exp (-(2 * t * v))) =
        ENNReal.ofReal (Real.exp (-(t * v))) * ENNReal.ofReal (Real.exp (-(t * v))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    rcases le_total (ENNReal.ofReal (Real.exp (-(t * v)))) ((k : ℝ≥0∞) + 1) with hv | hv
    · rw [min_eq_left hv]
      exact le_self_add
    · refine le_add_left ?_
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), hsq]
      exact mul_le_mul' le_rfl hv
  rw [heatTrace, heatTrace, hμ _ (by fun_prop), hμ _ (by fun_prop), hμ _ (by fun_prop),
    div_eq_mul_inv, ← lintegral_mul_const _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  exact lintegral_mono hp

/-- The heat trace is the supremum of the traces with the cut-off tests, by monotone
convergence. -/
private lemma cut_sup (X : Space) {h t : ℝ} (hh : 0 < h) :
    heatTrace X 1 h t =
      ⨆ k : ℕ, edgeTotal X 1 h fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1) := by
  obtain ⟨μ, hμ, -, -⟩ := edgeTotal_measure X (Or.inl rfl : IsEdgeSign 1) hh
  have hm : ∀ k : ℕ, Measurable fun v : ℝ =>
      min (ENNReal.ofReal (Real.exp (-(t * v)))) ((k : ℝ≥0∞) + 1) := fun k => by fun_prop
  have hmono : Monotone fun (k : ℕ) (v : ℝ) =>
      min (ENNReal.ofReal (Real.exp (-(t * v)))) ((k : ℝ≥0∞) + 1) := fun a b hab v =>
    min_le_min le_rfl (add_le_add (Nat.cast_le.2 hab) le_rfl)
  have hsup : ∀ v : ℝ, ⨆ k : ℕ, min (ENNReal.ofReal (Real.exp (-(t * v)))) ((k : ℝ≥0∞) + 1) =
      ENNReal.ofReal (Real.exp (-(t * v))) := fun v => by
    refine le_antisymm (iSup_le fun k => min_le_left _ _) ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt
      (ENNReal.ofReal_ne_top (r := Real.exp (-(t * v))))
    exact le_iSup_of_le n (le_min le_rfl (hn.le.trans le_self_add))
  have hk : ∀ k : ℕ,
      edgeTotal X 1 h (fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1)) =
        ∫⁻ v, min (ENNReal.ofReal (Real.exp (-(t * v)))) ((k : ℝ≥0∞) + 1) ∂μ := fun k =>
    hμ _ (hm k)
  rw [heatTrace, hμ _ (by fun_prop)]
  simp only [hk]
  rw [← lintegral_iSup hm hmono]
  simp only [hsup]

/-- The heat traces of the tori converge to that of the plane, at every `t > 0`; the traces at `2t`
give the uniform integrability, §9.2 [ss:density:2]. -/
theorem heatTrace_tendsto {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    Tendsto (fun n : ℕ => heatTrace (Space.torus (n + 1) n.succ_pos) 1 h t) atTop
      (𝓝 (heatTrace Space.plane 1 h t)) := by
  have h2t : 0 < 2 * t := by positivity
  set B : ℝ≥0∞ := ENNReal.ofReal ((h ^ 2)⁻¹ * Real.exp (-(2 * t * edgeShift h)) *
    Real.exp ((2 * t) ^ 2 / (2 * h ^ 2))) with hB
  have hZ : ∀ n : ℕ, heatTrace (Space.torus (n + 1) n.succ_pos) 1 h (2 * t) ≤ B := fun n => by
    rw [heatTrace_torus n.succ_pos hh h2t]
    exact bridgeTrace_le _ hh h2t
  have hcut : ∀ k : ℕ, Tendsto (fun n : ℕ => edgeTotal (Space.torus (n + 1) n.succ_pos) 1 h
      fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1)) atTop
      (𝓝 (edgeTotal Space.plane 1 h
        fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1))) := fun k => by
    let φ : BoundedContinuousFunction ℝ ℝ≥0 := BoundedContinuousFunction.mkOfBound
      ⟨fun v => min (Real.toNNReal (Real.exp (-(t * v)))) (k + 1), by fun_prop⟩ (k + 1)
      fun x y => by
        have hle : ∀ z : ℝ, ((min (Real.toNNReal (Real.exp (-(t * z)))) (k + 1) : ℝ≥0) : ℝ) ≤
            (k : ℝ) + 1 := fun z => by
          exact_mod_cast min_le_right (Real.toNNReal (Real.exp (-(t * z)))) ((k : ℝ≥0) + 1)
        exact abs_sub_le_of_nonneg_of_le (NNReal.coe_nonneg _) (hle x) (NNReal.coe_nonneg _)
          (hle y)
    have hv : ∀ v : ℝ, φ v = min (Real.toNNReal (Real.exp (-(t * v)))) (k + 1) := fun v =>
      congrFun BoundedContinuousFunction.mkOfBound_coe v
    have hφ : (fun v => (φ v : ℝ≥0∞)) =
        fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1) := by
      funext v
      simp only [hv, ENNReal.coe_min, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one,
        ENNReal.ofReal]
    have := edgeTotal_tendsto (Or.inl rfl : IsEdgeSign 1) hh φ
    rwa [hφ] at this
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [cut_sup Space.plane hh]
    refine iSup_le fun k => ?_
    rw [← (hcut k).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => cut_le _ hh k)
  · have hlim : Tendsto (fun k : ℕ => heatTrace Space.plane 1 h t + B / ((k : ℝ≥0∞) + 1)) atTop
        (𝓝 (heatTrace Space.plane 1 h t + 0)) := by
      refine Tendsto.const_add _ ?_
      have := ENNReal.Tendsto.const_mul (a := B)
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (Or.inr (hB ▸ ENNReal.ofReal_ne_top))
      simpa [Function.comp_def, div_eq_mul_inv] using this
    rw [add_zero] at hlim
    refine ge_of_tendsto' hlim fun k => ?_
    calc limsup (fun n : ℕ => heatTrace (Space.torus (n + 1) n.succ_pos) 1 h t) atTop
        ≤ limsup (fun n : ℕ => edgeTotal (Space.torus (n + 1) n.succ_pos) 1 h
            (fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1)) +
              B / ((k : ℝ≥0∞) + 1)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun n => (le_cut _ hh k).trans
            (add_le_add le_rfl (ENNReal.div_le_div_right (hZ n) _)))
      _ = edgeTotal Space.plane 1 h
            (fun v => min (ENNReal.ofReal (Real.exp (-(t * v)))) (k + 1)) +
              B / ((k : ℝ≥0∞) + 1) := ((hcut k).add_const _).limsup_eq
      _ ≤ heatTrace Space.plane 1 h t + B / ((k : ℝ≥0∞) + 1) :=
          add_le_add (cut_le _ hh k) le_rfl

/-- (9.4) [disp:density:4] on the plane, for every `t > 0`. -/
theorem heatTrace_plane {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    heatTrace Space.plane 1 h t = bridgeTrace Space.plane h t := by
  refine tendsto_nhds_unique (heatTrace_tendsto hh ht) ?_
  exact (bridgeTrace_tendsto hh ht).congr fun n => (heatTrace_torus n.succ_pos hh ht).symm

end AndersonEdge
