module

public import Anderson2D.Plane.Parseval
public import Anderson2D.Plane.Atom
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Pure point spectrum

(2.7) [bulk:variation] on the buffer gives pure point spectrum there almost surely,
§3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

/-! ### Measures bounded by the square of a finite measure -/

/-- A finite measure without atoms on the line that is at most the square of a finite
measure on every Borel set vanishes. -/
private theorem purePoint_eq_zero_of_le_sq {ν ρ : Measure ℝ} [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] (h : ∀ s : Set ℝ, MeasurableSet s → ν s ≤ ρ s ^ 2)
    (h0 : ∀ e : ℝ, ν {e} = 0) : ν = 0 := by
  have hball : ∀ (m : Measure ℝ) [IsFiniteMeasure m] (e : ℝ),
      Tendsto (fun r => m (Metric.closedBall e r)) (𝓝[>] 0) (𝓝 (m {e})) := fun m _ e => by
    have := (tendsto_measure_cthickening_of_isCompact (μ := m)
      (isCompact_singleton (x := e))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Metric.cthickening_singleton e (le_of_lt hr)]
  have hac : ν ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hρ => ?_
    have := h s hs
    rwa [hρ, zero_pow two_ne_zero, nonpos_iff_eq_zero] at this
  have hd : ν.rnDeriv ρ =ᵐ[ρ] 0 := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν ρ] with e he
    refine tendsto_nhds_unique he ?_
    by_cases hρ : ρ {e} = 0
    · have h1 := hball ρ e
      rw [hρ] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) fun r => ?_
      refine ENNReal.div_le_of_le_mul ?_
      rw [← sq]
      exact h _ Metric.isClosed_closedBall.measurableSet
    · have h1 := ENNReal.Tendsto.div (hball ν e) (Or.inr hρ) (hball ρ e)
        (Or.inl (measure_ne_top ρ _))
      rwa [h0, ENNReal.zero_div] at h1
  rw [← Measure.withDensity_rnDeriv_eq ν ρ hac, withDensity_congr_ae hd]
  exact withDensity_zero

/-- The atomic criterion used in §3 [sec:spectral]: a finite measure on the line
that is at most the square of a finite measure on the Borel subsets of `I` is the sum of its
atoms on `I`. -/
theorem purePoint_measure_eq_tsum_singleton {ν ρ : Measure ℝ} [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] {I : Set ℝ} (hI : MeasurableSet I)
    (h : ∀ s : Set ℝ, MeasurableSet s → s ⊆ I → ν s ≤ ρ s ^ 2) :
    ν I = ∑' e : I, ν {(e : ℝ)} := by
  have hc : {e : ℝ | 0 < ν {e}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  set A : Set ℝ := I ∩ {e | 0 < ν {e}} with hA
  have hAc : A.Countable := hc.mono Set.inter_subset_right
  have hB : MeasurableSet (I \ A) := hI.diff hAc.measurableSet
  have hz : ν.restrict (I \ A) = 0 := by
    refine purePoint_eq_zero_of_le_sq (ρ := ρ) (fun s hs => ?_) fun e => ?_
    · rw [Measure.restrict_apply hs]
      refine (h _ (hs.inter hB) fun e he => he.2.1).trans ?_
      gcongr
      exact Set.inter_subset_left
    · rw [Measure.restrict_apply (measurableSet_singleton e)]
      by_cases he : e ∈ I \ A
      · have : ¬0 < ν {e} := fun h' => he.2 ⟨he.1, h'⟩
        exact measure_mono_null Set.inter_subset_left (by simpa using this)
      · rw [Set.singleton_inter_eq_empty.2 he, measure_empty]
  have hz' : ν (I \ A) = 0 := by
    simpa using congrArg (fun m : Measure ℝ => m Set.univ) hz
  have h1 : ν I = ν A := by
    rw [← measure_sdiff_add_inter I hAc.measurableSet, hz', zero_add,
      Set.inter_eq_right.2 Set.inter_subset_left]
  have h2 : ν A = ∑' e : A, ν {(e : ℝ)} := by
    rw [← measure_biUnion hAc (fun a _ b _ hab => Set.disjoint_singleton.2 hab)
      fun a _ => measurableSet_singleton a, Set.biUnion_of_singleton]
  rw [h1, h2, tsum_subtype A fun e => ν {e}, tsum_subtype I fun e => ν {e}]
  refine tsum_congr fun e => ?_
  by_cases he : e ∈ I
  · by_cases h' : 0 < ν {e}
    · rw [Set.indicator_of_mem he, Set.indicator_of_mem (show e ∈ A from ⟨he, h'⟩)]
    · rw [Set.indicator_of_mem he, Set.indicator_of_notMem fun hh : e ∈ A => h' hh.2]
      exact (by simpa using h' : ν {e} = 0).symm
  · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem fun hh : e ∈ A => he hh.1]

/-! ### Summable variations -/

/-- `Σ_y e^{−β d(x,y)} < ∞` on the plane for `β > 0`. -/
theorem purePoint_summable_exp_planeDist {β : ℝ} (hβ : 0 < β) (x : Plane) :
    Summable fun y => Real.exp (-β * (planeDist x y : ℝ)) := by
  have h1 : ∀ a : ℤ, Summable fun b : ℤ => Real.exp (-(β / 2) * ((a - b).natAbs : ℝ)) := by
    intro a
    have h0 : Summable fun n : ℤ => Real.exp (-(β / 2) * (n.natAbs : ℝ)) := by
      have h2 : Summable fun n : ℕ => Real.exp (-(β / 2) * (n : ℝ)) := by
        simpa [mul_comm] using
          Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (half_pos hβ))
      refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h2
    exact (Equiv.subLeft a).summable_iff.2 h0
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun y => ?_)
    ((h1 x.1).mul_of_nonneg (h1 x.2) (fun _ => (Real.exp_pos _).le)
      fun _ => (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  have h3 : ((x.1 - y.1).natAbs : ℝ) ≤ planeDist x y := by
    exact_mod_cast le_max_left _ _
  have h4 : ((x.2 - y.2).natAbs : ℝ) ≤ planeDist x y := by
    exact_mod_cast le_max_right _ _
  nlinarith

/-- The energy integral of (2.7) [bulk:variation] is at most the length of the set times the
exponential at the common radius `e^{|C₀| M}`. -/
private theorem purePoint_integral_le {κ c C₀ M : ℝ} (hc : 0 < c) (hM : 0 < M) (d : ℕ) :
    |∫ v in bulk κ, Real.exp (-c * (d : ℝ) / Real.exp (C₀ * scale M v))| ≤
      Real.exp (-(c / Real.exp (|C₀| * M)) * d) * volume.real (bulk κ) := by
  have hb : volume (bulk κ) < ∞ := measure_Icc_lt_top
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hb fun v _ => ?_
  have h1 : 1 ≤ height M v := le_add_of_nonneg_right (le_max_right _ _)
  have h2 : 0 ≤ scale M v := div_nonneg hM.le (zero_le_one.trans h1)
  have h3 : scale M v ≤ M := div_le_self hM.le h1
  have h4 : C₀ * scale M v ≤ |C₀| * M :=
    mul_le_mul (le_abs_self _) h3 h2 (abs_nonneg _)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_mul, neg_div, neg_mul,
    neg_le_neg_iff, div_mul_eq_mul_div]
  gcongr

/-- §3 [sec:spectral]: under (2.7) [bulk:variation] on `I_κ`, almost surely
`Σ_y e^{β d(x,y)} |μ_yx|(I_κ) < ∞` for every `x`, at every rate `β < c / e^{|C₀| M}`. -/
theorem purePoint_ae_tsum_exp_mul_variation_ne_top {κ c C C₀ M β : ℝ} (hc : 0 < c)
    (hM : 0 < M) (hβ : β < c / Real.exp (|C₀| * M))
    (hV : ∀ x y : Plane, planeVariationBound M c C C₀ (spectralKernel M) (bulk κ) x y) :
    ∀ᵐ ω ∂planeLaw, ∀ x : Plane, ∑' y, ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
      (spectralKernel M ω y x).variation (bulk κ) ≠ ∞ := by
  refine ae_all_iff.2 fun x => ?_
  have hm : ∀ y, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
      (spectralKernel M ω y x).variation (bulk κ)) planeLaw := fun y =>
    (hV x y).2.1.const_mul _
  suffices h : ∫⁻ ω, ∑' y, ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) *
      (spectralKernel M ω y x).variation (bulk κ) ∂planeLaw ≠ ∞ by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h] with ω hω using hω.ne
  rw [lintegral_tsum hm]
  set R := Real.exp (|C₀| * M) with hR
  set L := |C * Real.sqrt M| * volume.real (bulk κ) with hL
  have hs := (purePoint_summable_exp_planeDist (sub_pos.2 hβ) x).mul_left L
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun y => ?_)
  rw [lintegral_const_mul'' _ (hV x y).2.1]
  calc _ ≤ ENNReal.ofReal (Real.exp (β * (planeDist x y : ℝ))) * ENNReal.ofReal
        (|C * Real.sqrt M| * (Real.exp (-(c / R) * (planeDist x y : ℝ)) *
          volume.real (bulk κ))) := by
        refine mul_le_mul_right ((hV x y).2.2.2.trans (ENNReal.ofReal_le_ofReal ?_)) _
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (purePoint_integral_le hc hM _) (abs_nonneg _)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [show -(c / R - β) * (planeDist x y : ℝ) =
          β * (planeDist x y : ℝ) + -(c / R) * (planeDist x y : ℝ) by ring, Real.exp_add, hL]
        ring

/-! ### Parseval on Borel sets -/

/-- `μ_xx(S) = Σ_y |μ_yx(S)|²` for every Borel set `S`. -/
private theorem purePoint_variation_eq_tsum (M : ℝ) (ω : Plane → ℝ) (x : Plane) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (spectralKernel M ω x x).variation s = ∑' y, ‖spectralKernel M ω y x s‖ₑ ^ 2 := by
  have h := spectralKernel_parseval M ω (f := s.indicator fun _ => (1 : ℂ))
    (measurable_const.indicator hs) (B := 1)
    (fun v => (norm_indicator_le_norm_self _ _).trans (by simp)) x
  have h2 : (fun v => ‖s.indicator (fun _ => (1 : ℂ)) v‖ ^ 2) = s.indicator fun _ => (1 : ℝ) := by
    ext v; by_cases hv : v ∈ s <;> simp [hv]
  rw [h2, integral_indicator_const _ hs, smul_eq_mul, mul_one] at h
  have h3 : ∀ y, ‖(spectralKernel M ω y x).integral (s.indicator fun _ => (1 : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ)‖ = ‖spectralKernel M ω y x s‖ := fun y => by
    rw [VectorMeasure.integral_indicator_const (1 : ℂ) hs]; simp
  simp only [h3] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (spectralKernel M ω x x).variation s)]
  change ENNReal.ofReal ((spectralKernel M ω x x).variation.real s) = _
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  refine tsum_congr fun y => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Pure point spectrum at one sample: if `Σ_y |μ_yx|(I) < ∞` for every `x`, then every
diagonal spectral measure is the sum of its atoms on `I`. -/
private theorem purePoint_of_tsum_variation_ne_top {M : ℝ} {ω : Plane → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I)
    (h : ∀ x : Plane, ∑' y, (spectralKernel M ω y x).variation I ≠ ∞) :
    PurePointOn I (spectralKernel M ω) := by
  intro x
  set ρ : Measure ℝ := (Measure.sum fun y => (spectralKernel M ω y x).variation).restrict I
    with hρ
  have : IsFiniteMeasure ρ := ⟨by
    rw [hρ, Measure.restrict_apply_univ, Measure.sum_apply _ hI]
    exact (h x).lt_top⟩
  refine purePoint_measure_eq_tsum_singleton (ρ := ρ) hI fun s hs hsI => ?_
  have h1 : ρ s = ∑' y, (spectralKernel M ω y x).variation s := by
    rw [hρ, Measure.restrict_apply hs, Set.inter_eq_left.2 hsI, Measure.sum_apply _ hs]
  rw [purePoint_variation_eq_tsum M ω x hs, h1, sq, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun y => ?_
  rw [sq]
  exact mul_le_mul' (VectorMeasure.eNorm_measure_le_variation _ _)
    ((VectorMeasure.eNorm_measure_le_variation _ _).trans
      (le_tsum (fun y => (spectralKernel M ω y x).variation s) y))

/-- §3 [sec:spectral]: (2.7) [bulk:variation] on `I_κ` gives pure point spectrum there. -/
theorem ae_purePointOn {κ c C C₀ M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hV : ∀ x y : Plane, planeVariationBound M c C C₀ (spectralKernel M) (bulk κ) x y) :
    ∀ᵐ ω ∂planeLaw, PurePointOn (bulk κ) (spectralKernel M ω) := by
  filter_upwards [purePoint_ae_tsum_exp_mul_variation_ne_top (β := 0) hc hM
    (div_pos hc (Real.exp_pos _)) hV] with ω hω
  exact purePoint_of_tsum_variation_ne_top measurableSet_Icc fun x => by simpa using hω x

end Anderson2D
