module

public import AndersonEdge.Common.Clock
public import AndersonEdge.Current.Tests
public import AndersonEdge.Incoming.Scales

/-!
# From the real line to the absorbing point

(53.2) [eq:G107] and the mean inequality of §53.2: every upper test of
(A) [eq:gap], (B) [eq:regular] of the regularized state that holds at the real `z` outside a small
set holds at `z = −i` with a fixed slack.
-/

@[expose] public section

open MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Native Anderson2D.Probe
open Anderson2D.Spatial

noncomputable section

namespace AndersonEdge.Incoming

/-- The setting of §53.2 at one time `s = t + X`, `X = −2 log h`: the ranges of
the parameters, a potential `V` and strengths `D` with polynomial bounds in `e^u`, and a bad set `B`
of real parameters with small harmonic measure at `−i`. -/
structure AbsorbSet (L : ℕ) [NeZero L] (u E s : ℝ) (V D : Site L → ℝ) (B : Set ℝ) : Prop where
  /-- The size. -/
  size : 1 ≤ u
  /-- The time. -/
  time : 0 ≤ s ∧ s ≤ 20 * u
  /-- The side. -/
  side : Real.log L ≤ 20 * u
  /-- The energy. -/
  energy : |E| ≤ 4
  /-- The potential. -/
  pot : ∀ x, |V x| ≤ Real.exp (2 * u)
  /-- The strengths. -/
  str : ∀ x, 0 ≤ D x ∧ D x ≤ 1
  /-- The bad set is measurable. -/
  meas : MeasurableSet B
  /-- Its harmonic measure at `−i`. -/
  bad : harmLow B ≤ ENNReal.ofReal (Real.exp (-(upT u / 32 / 16)))

/-- The regularized state of §53.2 at the parameter `z`, with `ε = e^{−u²}`. -/
def absState {L : ℕ} [NeZero L] (u E s : ℝ) (V D : Site L → ℝ) (z : ℂ) : RespData L :=
  ctRegState 1 E (regEps u) (1 / u) s V D z

section

open Filter
open scoped ENNReal Matrix

/-! ### The harmonic measure and the mean inequality of §53.2 -/

/-- `log(2 + t) ≤ 4 (1 + t)^{1/4}` for `t ≥ 0`. -/
private lemma absorb_log_le (t : ℝ) (ht : 0 ≤ t) :
    Real.log (2 + t) ≤ 4 * (1 + t) ^ (1 / 4 : ℝ) := by
  set a : ℝ := (1 + t) ^ (1 / 4 : ℝ) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by linarith) (by norm_num)
  have ha4 : a ^ 4 = 1 + t := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h2 : 2 + t ≤ 2 * a ^ 4 := by rw [ha4]; linarith
  have h3 := Real.log_le_log (by linarith) h2
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h3
  have h4 := Real.log_le_sub_one_of_pos (show 0 < a by linarith)
  have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  push_cast at h3
  linarith

/-- `(1 + |x|)^{1/2}` is integrable for the harmonic measure at `−i`. -/
private lemma absorb_weight_int :
    Integrable (fun x : ℝ => (1 + |x|) ^ (1 / 2 : ℝ)) harmLow := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹) := by fun_prop
  have hw : Measurable fun x : ℝ => (1 + |x|) ^ (1 / 2 : ℝ) := by fun_prop
  rw [harmLow, integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hb : Integrable (fun x : ℝ => (2 / Real.pi) * (1 + ‖x‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (by norm_num)).const_mul _
  refine hb.mono' (hm.ennreal_toReal.smul hw).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  set t := |x| with ht
  have ht0 : 0 ≤ t := abs_nonneg x
  have hx2 : x ^ 2 = t ^ 2 := (sq_abs x).symm
  have hρ : 0 ≤ (Real.pi * (1 + x ^ 2))⁻¹ := by positivity
  rw [ENNReal.toReal_ofReal hρ, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, ← ht, hx2]
  have h1 : (1 + t) ^ (-(3 / 2 : ℝ)) = (1 + t) ^ (1 / 2 : ℝ) / (1 + t) ^ 2 := by
    rw [show (-(3 / 2 : ℝ)) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub (by linarith),
      Real.rpow_natCast]
  rw [h1]
  have hp : 0 < (1 + t) ^ 2 := by positivity
  have hq : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
  have hr : 0 ≤ (1 + t) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hπ := Real.pi_pos
  have key : (Real.pi * (1 + t ^ 2))⁻¹ ≤ 2 / Real.pi / (1 + t) ^ 2 := by
    rw [div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq hπ.le]
  calc (Real.pi * (1 + t ^ 2))⁻¹ * (1 + t) ^ (1 / 2 : ℝ)
      ≤ 2 / Real.pi / (1 + t) ^ 2 * (1 + t) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right key hr
    _ = 2 / Real.pi * ((1 + t) ^ (1 / 2 : ℝ) / (1 + t) ^ 2) := by ring

/-- `log(2 + |x|)` is integrable for the harmonic measure at `−i`. -/
private lemma absorb_log_int : Integrable (fun x : ℝ => Real.log (2 + |x|)) harmLow := by
  have hm : Measurable fun x : ℝ => Real.log (2 + |x|) := by fun_prop
  refine (absorb_weight_int.const_mul 4).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg x]))]
  refine (absorb_log_le _ (abs_nonneg x)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (by norm_num)) (by norm_num)

/-- One constant bounds the logarithmic integral over a small set and the harmonic tail. -/
private lemma absorb_weight : ∃ K : ℝ, 0 ≤ K ∧
    (∀ B : Set ℝ, MeasurableSet B → ∀ η : ℝ, 0 < η → harmLow B ≤ ENNReal.ofReal (η ^ 2) →
      ∫ x, B.indicator (fun x => Real.log (2 + |x|)) x ∂harmLow ≤ η * K) ∧
    ∀ R : ℝ, 0 ≤ R → harmLow {x : ℝ | R < |x|} ≤ ENNReal.ofReal (K / (1 + R) ^ (1 / 2 : ℝ)) := by
  have hI := absorb_weight_int
  set Ω := ∫ x : ℝ, (1 + |x|) ^ (1 / 2 : ℝ) ∂harmLow with hΩ
  have hΩ0 : 0 ≤ Ω := integral_nonneg fun x => by positivity
  refine ⟨1 + 8 * Ω, by linarith, fun B hB η hη hω => ?_, fun R hR => ?_⟩
  · have hpt : ∀ x : ℝ, B.indicator (fun x => Real.log (2 + |x|)) x ≤
        B.indicator (fun _ => 1 / (2 * η)) x + 8 * η * (1 + |x|) ^ (1 / 2 : ℝ) := by
      intro x
      have hw : 0 ≤ 8 * η * (1 + |x|) ^ (1 / 2 : ℝ) := by positivity
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        refine (absorb_log_le _ (abs_nonneg x)).trans ?_
        set a := (1 + |x|) ^ (1 / 4 : ℝ) with ha
        have ha2 : a ^ 2 = (1 + |x|) ^ (1 / 2 : ℝ) := by
          rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [← ha2]
        have h0 : 0 ≤ (4 * η * a - 1) ^ 2 / (2 * η) := by positivity
        have e : (4 * η * a - 1) ^ 2 / (2 * η) = 1 / (2 * η) + 8 * η * a ^ 2 - 4 * a := by
          field_simp
          ring
        linarith
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_add]
        exact hw
    have hl := integral_mono (absorb_log_int.indicator hB)
      (((integrable_const (1 / (2 * η))).indicator hB).add (hI.const_mul (8 * η))) hpt
    simp only [Pi.add_apply] at hl
    rw [integral_add ((integrable_const (1 / (2 * η))).indicator hB) (hI.const_mul (8 * η)),
      integral_indicator_const _ hB, integral_const_mul] at hl
    simp only [Measure.real, smul_eq_mul, ← hΩ] at hl
    have hm : (harmLow B).toReal ≤ η ^ 2 := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hω
    have h1 : (harmLow B).toReal * (1 / (2 * η)) ≤ η / 2 := by
      refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
      field_simp
    nlinarith
  · have hT : MeasurableSet {x : ℝ | R < |x|} := measurableSet_lt measurable_const (by fun_prop)
    have h1 : (harmLow {x : ℝ | R < |x|}).toReal ≤ Ω / (1 + R) ^ (1 / 2 : ℝ) := by
      have hpos : 0 < (1 + R) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have hpt : ∀ x : ℝ, {x : ℝ | R < |x|}.indicator (fun _ => (1 : ℝ)) x ≤
          (1 + |x|) ^ (1 / 2 : ℝ) / (1 + R) ^ (1 / 2 : ℝ) := by
        intro x
        by_cases hx : x ∈ {x : ℝ | R < |x|}
        · rw [Set.indicator_of_mem hx, le_div_iff₀ hpos, one_mul]
          have hx' : R < |x| := hx
          exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        · rw [Set.indicator_of_notMem hx]
          positivity
      have h := integral_mono ((integrable_const (1 : ℝ)).indicator hT) (hI.div_const _) hpt
      rw [integral_indicator_const _ hT, integral_div] at h
      simpa only [Measure.real, smul_eq_mul, mul_one, ← hΩ] using h
    rw [← ENNReal.ofReal_toReal (measure_ne_top harmLow {x : ℝ | R < |x|})]
    exact ENNReal.ofReal_le_ofReal
      (h1.trans (div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)))

/-- The mean inequality of §53.2: a function which is at most `τ` on the real line off a set of
harmonic measure at most `η²`, with a logarithmic majorant, is at most `τ` plus a small error at
`−i`. -/
private lemma absorb_mean {K : ℝ}
    (hK : ∀ B : Set ℝ, MeasurableSet B → ∀ η : ℝ, 0 < η → harmLow B ≤ ENNReal.ofReal (η ^ 2) →
      ∫ x, B.indicator (fun x => Real.log (2 + |x|)) x ∂harmLow ≤ η * K)
    (v : ℂ → ℝ) (τ lam P Q η : ℝ) (B : Set ℝ) (hB : MeasurableSet B) (hη : 0 < η)
    (hω : harmLow B ≤ ENNReal.ofReal (η ^ 2)) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hcont : ContinuousOn v {z | z.im ≤ 0}) (hsub : SubMeanAt v)
    (hlow : ∀ z : ℂ, z.im ≤ 0 → lam ≤ v z)
    (hup : ∀ z : ℂ, z.im ≤ 0 → v z ≤ τ + P + Q * Real.log (2 + ‖z‖))
    (hgood : ∀ x : ℝ, x ∉ B → v x ≤ τ) :
    v (-Complex.I) ≤ τ + P * η ^ 2 + Q * (η * K) := by
  have hJ := halfPlane_jensen v lam (|τ| + P + Q) hcont hlow (fun z hz => by
    have hl : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    nlinarith [hup z hz, le_abs_self τ, abs_nonneg τ, mul_nonneg (abs_nonneg τ) hl,
      mul_nonneg hP hl]) hsub
  have hreal : ∀ x : ℝ, (x : ℂ).im ≤ 0 := fun x => by simp
  have hnorm : ∀ x : ℝ, ‖(x : ℂ)‖ = |x| := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hc : Continuous fun x : ℝ => v x :=
    hcont.comp_continuous Complex.continuous_ofReal hreal
  have hlog := absorb_log_int
  have hpt : ∀ x : ℝ, v x ≤
      τ + (B.indicator (fun _ => P) x + Q * B.indicator (fun x => Real.log (2 + |x|)) x) := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have := hup x (hreal x)
      rw [hnorm] at this
      linarith
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simpa using hgood x hx
  have hv : Integrable (fun x : ℝ => v x) harmLow := by
    refine ((integrable_const (|lam| + |τ| + P)).add (hlog.const_mul Q)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have h1 := hlow x (hreal x)
    have h2 := hup x (hreal x)
    rw [hnorm] at h2
    have hl : 0 ≤ Real.log (2 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [neg_abs_le lam, le_abs_self τ, abs_nonneg τ, abs_nonneg lam,
      mul_nonneg hQ hl]
  have h1 : Integrable (B.indicator (fun _ : ℝ => P)) harmLow := (integrable_const P).indicator hB
  have h2 : Integrable (fun x : ℝ => Q * B.indicator (fun x => Real.log (2 + |x|)) x) harmLow :=
    (hlog.indicator hB).const_mul Q
  have h12 : Integrable (fun x : ℝ => B.indicator (fun _ => P) x +
      Q * B.indicator (fun x => Real.log (2 + |x|)) x) harmLow := h1.add h2
  have hg : Integrable (fun x : ℝ => τ + (B.indicator (fun _ => P) x +
      Q * B.indicator (fun x => Real.log (2 + |x|)) x)) harmLow := (integrable_const τ).add h12
  have hint := integral_mono hv hg hpt
  rw [integral_add (integrable_const τ) h12, integral_add h1 h2, integral_const, probReal_univ,
    one_smul, integral_indicator_const _ hB, integral_const_mul] at hint
  simp only [Measure.real, smul_eq_mul] at hint
  have hm : (harmLow B).toReal ≤ η ^ 2 := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hω
  have h3 := hK B hB η hη hω
  have h4 : (harmLow B).toReal * P ≤ η ^ 2 * P := mul_le_mul_of_nonneg_right hm hP
  have h5 := mul_le_mul_of_nonneg_left h3 hQ
  linarith [hJ.trans hint]

/-- The errors of the mean inequality with `η = 2 e^{−u^{9/10}/32}` tend to zero. -/
private lemma absorb_small (K A A' δ : ℝ) (hδ : 0 < δ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
    A * u ^ 2 * (2 * Real.exp (-(u ^ (0.9 : ℝ)) / 32)) ^ 2 +
      A' * (2 * Real.exp (-(u ^ (0.9 : ℝ)) / 32) * K) ≤ δ ∧
    K ≤ Real.exp (u ^ (0.9 : ℝ) / 16) := by
  have h9 : Tendsto (fun u : ℝ => u ^ (0.9 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have t1 : Tendsto (fun u : ℝ => u ^ 2 * Real.exp (-(u ^ (0.9 : ℝ)) / 16)) atTop (nhds 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20 / 9) (1 / 16)
      (by norm_num)).comp h9).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    simp only [Function.comp_apply]
    have e1 : (u ^ (0.9 : ℝ)) ^ (20 / 9 : ℝ) = u ^ 2 := by
      rw [← Real.rpow_mul hu, show (0.9 : ℝ) * (20 / 9) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have e2 : -(1 / 16) * u ^ (0.9 : ℝ) = -(u ^ (0.9 : ℝ)) / 16 := by ring
    rw [e1, e2]
  have t2 : Tendsto (fun u : ℝ => Real.exp (-(u ^ (0.9 : ℝ)) / 32)) atTop (nhds 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (h9.atTop_div_const (r := 32) (by norm_num))).congr fun u => ?_
    simp only [Function.comp_apply, neg_div]
  have t3 : Tendsto (fun u : ℝ => Real.exp (u ^ (0.9 : ℝ) / 16)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (h9.atTop_div_const (by norm_num))
  have t := (t1.const_mul (4 * A)).add (t2.const_mul (2 * A' * K))
  simp only [mul_zero, add_zero] at t
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1
    ((t.eventually (Iic_mem_nhds hδ)).and (t3.eventually_ge_atTop K))
  refine ⟨u₀, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hu₀ u hu
  refine ⟨le_trans (le_of_eq ?_) h1, h2⟩
  have e : Real.exp (-(u ^ (0.9 : ℝ)) / 32) ^ 2 = Real.exp (-(u ^ (0.9 : ℝ)) / 16) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [mul_pow, e]
  ring

/-- The bad mass of the setting of §53.2 is at most `e^{−u^{9/10}/16}`. -/
private lemma absorb_bad {u : ℝ} {B : Set ℝ}
    (hB : harmLow B ≤ ENNReal.ofReal (Real.exp (-(upT u / 32 / 16)))) :
    harmLow B ≤ ENNReal.ofReal (Real.exp (-(u ^ (0.9 : ℝ)) / 16)) := by
  have e : -(upT u / 32 / 16) = -(u ^ (0.9 : ℝ)) / 16 := by
    unfold upT
    ring
  rwa [e] at hB

/-- `e^{−u^{9/10}/16}`, twice, is at most `η²`. -/
private lemma absorb_eta (u : ℝ) :
    Real.exp (-(u ^ (0.9 : ℝ)) / 16) + Real.exp (-(u ^ (0.9 : ℝ)) / 16) ≤
      (2 * Real.exp (-(u ^ (0.9 : ℝ)) / 32)) ^ 2 := by
  have e : Real.exp (-(u ^ (0.9 : ℝ)) / 32) ^ 2 = Real.exp (-(u ^ (0.9 : ℝ)) / 16) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [mul_pow, e]
  linarith [Real.exp_pos (-(u ^ (0.9 : ℝ)) / 16)]

/-- The bad mass is at most `η²`. -/
private lemma absorb_bad_sq {u : ℝ} {B : Set ℝ}
    (hB : harmLow B ≤ ENNReal.ofReal (Real.exp (-(upT u / 32 / 16)))) :
    harmLow B ≤ ENNReal.ofReal ((2 * Real.exp (-(u ^ (0.9 : ℝ)) / 32)) ^ 2) :=
  (absorb_bad hB).trans (ENNReal.ofReal_le_ofReal
    ((le_add_of_nonneg_right (Real.exp_pos _).le).trans (absorb_eta u)))

/-- The transfer of an upper bound of the norm of a holomorphic map from the real line to `−i`. -/
private lemma absorb_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {K : ℝ}
    (hK : ∀ B : Set ℝ, MeasurableSet B → ∀ η : ℝ, 0 < η → harmLow B ≤ ENNReal.ofReal (η ^ 2) →
      ∫ x, B.indicator (fun x => Real.log (2 + |x|)) x ∂harmLow ≤ η * K)
    (f : ℂ → F) (hfd : DifferentiableOn ℂ f {z | z.im < 0})
    (hfc : ContinuousOn f {z | z.im ≤ 0}) (t P η θ : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hη : 0 < η) (hω : harmLow B ≤ ENNReal.ofReal (η ^ 2)) (ht : 0 < t) (hP : 0 ≤ P) (hθ : 0 < θ)
    (hup : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ t * Real.exp P) (hgood : ∀ x : ℝ, x ∉ B → ‖f x‖ ≤ t)
    (hloss : P * η ^ 2 ≤ Real.log (1 + θ)) : ‖f (-Complex.I)‖ ≤ (1 + θ) * t := by
  have hsub := subMeanAt_log_norm f hfd hfc (Real.log t)
  rw [Real.exp_log ht] at hsub
  have hpos : ∀ z, 0 < max ‖f z‖ t := fun z => lt_max_of_lt_right ht
  have h := absorb_mean hK (fun z => Real.log (max ‖f z‖ t)) (Real.log t) (Real.log t) P 0 η B hB
    hη hω hP le_rfl ((hfc.norm.sup continuousOn_const).log fun z _ => (hpos z).ne') hsub
    (fun z _ => Real.log_le_log ht (le_max_right _ _)) (fun z hz => ?_) (fun x hx => ?_)
  · rw [zero_mul, add_zero] at h
    have h2 : Real.log (max ‖f (-Complex.I)‖ t) ≤ Real.log ((1 + θ) * t) := by
      rw [Real.log_mul (by positivity) ht.ne']
      linarith
    exact (le_max_left _ _).trans ((Real.log_le_log_iff (hpos _) (by positivity)).1 h2)
  · rw [zero_mul, add_zero]
    refine (Real.log_le_log (hpos z) (max_le (hup z hz)
      (le_mul_of_one_le_right ht.le (Real.one_le_exp hP)))).trans_eq ?_
    rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp]
  · rw [max_eq_right (hgood x hx)]

/-! ### The norms of §53.2 -/

variable {L : ℕ} [NeZero L]

/-- `z ↦ g z` is holomorphic and continuous in `ℓ^p` when every coordinate is. -/
private lemma absorb_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : ℂ → Site L → ℂ)
    (hd : ∀ a, DifferentiableOn ℂ (fun z => g z a) {z | z.im < 0})
    (hc : ∀ a, ContinuousOn (fun z => g z a) {z | z.im ≤ 0}) :
    DifferentiableOn ℂ (fun z => (WithLp.toLp p (g z) : PiLp p fun _ : Site L => ℂ))
        {z | z.im < 0} ∧
      ContinuousOn (fun z => (WithLp.toLp p (g z) : PiLp p fun _ : Site L => ℂ))
        {z | z.im ≤ 0} := by
  set e := (PiLp.continuousLinearEquiv p ℂ (fun _ : Site L => ℂ)).symm
  have he : ∀ x, e x = WithLp.toLp p x := fun x => rfl
  refine ⟨?_, ?_⟩
  · have := (e : (Site L → ℂ) →L[ℂ] PiLp p fun _ : Site L => ℂ).comp_differentiableOn
      (differentiableOn_pi.2 hd)
    simpa [Function.comp_def, he] using this
  · have := e.continuous.comp_continuousOn (continuousOn_pi.2 hc)
    simpa [Function.comp_def, he] using this

/-- `1 ≤ 4`, for the `ℓ⁴` norm. -/
private lemma absorb_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] absorb_four

omit [NeZero L] in
/-- The torus distance is at most the side. -/
private lemma absorb_dist_le [NeZero L] (a b : Site L) :
    (Anderson2D.torusDist a b : ℝ) ≤ L := by
  have h1 : Anderson2D.cyclicDist a.1 b.1 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  have h2 : Anderson2D.cyclicDist a.2 b.2 ≤ L := (min_le_left _ _).trans (ZMod.val_le _)
  exact_mod_cast max_le h1 h2

/-- `‖v‖₄⁴ = ∑ |v_a|⁴`. -/
private lemma absorb_lp4 (v : Site L → ℂ) :
    ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ ^ 4 = ∑ a, ‖v a‖ ^ 4 := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [h4]
  have hS : 0 ≤ ∑ a, ‖v a‖ ^ (4 : ℝ) := Finset.sum_nonneg fun a _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖v‖₄ ≤ N μ` when every coordinate is at most `μ`, `N` the number of sites. -/
private lemma absorb_lp4_le (v : Site L → ℂ) (μ : ℝ) (hμ : 0 ≤ μ) (hv : ∀ a, ‖v a‖ ≤ μ) :
    ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ ≤ (Fintype.card (Site L) : ℝ) * μ := by
  have hN1 : (1 : ℝ) ≤ Fintype.card (Site L) := by exact_mod_cast Fintype.card_pos
  have h2 : ∑ a, ‖v a‖ ^ 4 ≤ ((Fintype.card (Site L) : ℝ) * μ) ^ 4 := by
    calc ∑ a, ‖v a‖ ^ 4 ≤ ∑ _a : Site L, μ ^ 4 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hv a) 4
      _ = (Fintype.card (Site L) : ℝ) * μ ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card (Site L) : ℝ) ^ 4 * μ ^ 4 := by
          gcongr
          exact le_self_pow₀ hN1 (by norm_num)
      _ = _ := by ring
  rw [← absorb_lp4 v] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 h2

/-- `‖v‖_{4,h} = h^{−1/4} ‖v‖₄` for a constant weight `h > 0`. -/
private lemma absorb_wNorm4 (h : ℝ) (hh : 0 < h) (v : Site L → ℂ) :
    wNorm 4 (fun _ => h) v =
      h ^ (-(1 / 4 : ℝ)) * ‖(WithLp.toLp 4 v : PiLp 4 fun _ : Site L => ℂ)‖ := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [h4]
  unfold wNorm
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hh.le _)
    (Finset.sum_nonneg fun a _ => by positivity), ← Real.rpow_mul hh.le]
  norm_num

/-- `h^{1/4} |w_b| ≤ ‖w‖_{4/3,h}`. -/
private lemma absorb_wNorm43 (h : ℝ) (hh : 0 < h) (w : Site L → ℂ) (b : Site L) :
    h ^ (1 / 4 : ℝ) * ‖w b‖ ≤ wNorm (4 / 3) (fun _ => h) w := by
  unfold wNorm
  have e1 : (1 : ℝ) - 4 / 3 / 2 = 1 / 3 := by norm_num
  have e2 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  rw [e1, e2]
  have hsum : h ^ (1 / 3 : ℝ) * ‖w b‖ ^ (4 / 3 : ℝ) ≤
      ∑ a, h ^ (1 / 3 : ℝ) * ‖w a‖ ^ (4 / 3 : ℝ) :=
    Finset.single_le_sum (f := fun a => h ^ (1 / 3 : ℝ) * ‖w a‖ ^ (4 / 3 : ℝ))
      (fun a _ => by positivity) (Finset.mem_univ b)
  calc h ^ (1 / 4 : ℝ) * ‖w b‖ = (h ^ (1 / 3 : ℝ) * ‖w b‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh.le,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsum (by norm_num)

/-- `wNorm` depends only on the moduli of the coordinates. -/
private lemma absorb_wNorm_congr (p : ℝ) (c : Site L → ℝ) (v w : Site L → ℂ)
    (h : ∀ a, ‖v a‖ = ‖w a‖) : wNorm p c v = wNorm p c w := by
  unfold wNorm
  simp only [h]

/-- The norm of a vector with zero coordinates is zero. -/
private lemma absorb_wNorm_zero (p : ℝ) (hp : p ≠ 0) (c : Site L → ℝ) (v : Site L → ℂ)
    (hv : ∀ a, v a = 0) : wNorm p c v = 0 := by
  unfold wNorm
  simp [hv, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

/-- With `G` symmetric, `|(C^* v)_a| = |(C v̄)_a|`. -/
private lemma absorb_CH (d : RespData L) (hsym : ∀ i j, d.G i j = d.G j i)
    (v : Site L → ℂ) (a : Site L) : ‖(d.Cᴴ *ᵥ v) a‖ = ‖(d.C *ᵥ star v) a‖ := by
  have hC : ∀ i j, d.C i j = d.C j i := by
    intro i j
    simp only [RespData.C, Matrix.of_apply, hsym i j]
    ring
  have e : (d.Cᴴ *ᵥ v) a = star ((d.C *ᵥ star v) a) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', star_star]
    exact Finset.sum_congr rfl fun b _ => by rw [hC b a]
  rw [e, norm_star]

/-- `‖Mw‖₂ ≤ N μ ‖w‖₂` when every entry of `M` is at most `μ`, `N` the number of sites. -/
private lemma absorb_mulVec (M : Matrix (Site L) (Site L) ℂ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hM : ∀ a b, ‖M a b‖ ≤ μ) (w : Site L → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ w) a‖ ^ 2) ≤
      (Fintype.card (Site L) : ℝ) * μ * Real.sqrt (∑ b, ‖w b‖ ^ 2) := by
  set N : ℝ := (Fintype.card (Site L) : ℝ) with hN
  have h0 : 0 ≤ ∑ b, ‖w b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hCS : (∑ b, ‖w b‖) ^ 2 ≤ N * ∑ b, ‖w b‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖w b‖)
    rwa [Finset.card_univ] at h
  have hrow : ∀ a, ‖(M *ᵥ w) a‖ ≤ μ * ∑ b, ‖w b‖ := by
    intro a
    calc ‖(M *ᵥ w) a‖ ≤ ∑ b, ‖M a b * w b‖ := norm_sum_le _ _
      _ ≤ ∑ b, μ * ‖w b‖ := Finset.sum_le_sum fun b _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM a b) (norm_nonneg _)
      _ = μ * ∑ b, ‖w b‖ := by rw [← Finset.mul_sum]
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hsum : ∑ a, ‖(M *ᵥ w) a‖ ^ 2 ≤ (N * μ * Real.sqrt (∑ b, ‖w b‖ ^ 2)) ^ 2 := by
    calc ∑ a, ‖(M *ᵥ w) a‖ ^ 2 ≤ ∑ _a : Site L, (μ * ∑ b, ‖w b‖) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hrow a) 2
      _ = N * (μ ^ 2 * (∑ b, ‖w b‖) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
      _ ≤ N * (μ ^ 2 * (N * ∑ b, ‖w b‖ ^ 2)) := by gcongr
      _ = (N * μ * Real.sqrt (∑ b, ‖w b‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h0]
          ring
  rw [Real.sqrt_le_left (by positivity)]
  exact hsum

/-- The summand of `J_k` in terms of `G`: `c_b ρ^{2k} D_ab² = (βm/y_a²) ρ^{2k} |G_ab|⁴`. -/
private lemma absorb_J_term (d : RespData L) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (a b : Site L) (k : ℕ) :
    d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 =
      d.β * d.m / d.y a ^ 2 * (d.rho a b ^ (2 * k) * ‖d.G a b‖ ^ 4) := by
  have hya := hy a
  have hyb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    simp only [RespData.C, Matrix.of_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le, Real.sq_sqrt hyb.le]
    ring
  simp only [RespData.D, RespData.mass, RespData.h, hC]
  field_simp

/-! ### The regularized state of §53.2 -/

variable (u E s : ℝ) (V D : Site L → ℝ) (B : Set ℝ)

/-- The mass scale of the state is `u`. -/
private lemma absorb_m (z : ℂ) : (absState u E s V D z).m = u := by
  simp only [absState, ctRegState, one_div_one_div]

/-- The width of the state is `e^{−s}/u`. -/
private lemma absorb_beta (z : ℂ) : (absState u E s V D z).β = remVar (1 / u) s := by
  simp only [absState, ctRegState]

/-- `h = e^{−s}/u²`. -/
private lemma absorb_h (z : ℂ) : (absState u E s V D z).h = Real.exp (-s) / u ^ 2 := by
  rw [RespData.h, absorb_beta, absorb_m, remVar]
  ring

/-- The scaled distance does not depend on `z`. -/
private lemma absorb_rho (z : ℂ) (a b : Site L) :
    (absState u E s V D z).rho a b =
      (Anderson2D.torusDist a b : ℝ) * Real.sqrt (Real.exp (-s) / u ^ 2) := by
  rw [RespData.rho, absorb_h]

/-- The resolvent of the state is the inverse pencil at the root. -/
private lemma absorb_G (z : ℂ) : (absState u E s V D z).G =
    (ctPencil (Sampling.torusHam L V) D E (regEps u) (remVar (1 / u) s) z
      (ctRoot (Sampling.torusHam L V) D E (regEps u) (remVar (1 / u) s) z))⁻¹ := by
  simp only [absState, ctRegState, inv_one, Complex.ofReal_one, one_smul, one_pow, div_one]

/-- The field of the state is the root. -/
private lemma absorb_nu (z : ℂ) : (absState u E s V D z).ν =
    ctRoot (Sampling.torusHam L V) D E (regEps u) (remVar (1 / u) s) z := by
  funext x
  simp only [absState, ctRegState, inv_one, Complex.ofReal_one, one_mul, one_pow, div_one]

/-- The torus Hamiltonian is symmetric. -/
private lemma absorb_symm_ham : (Sampling.torusHam L V).IsSymm := combesThomas_torusHam_symm V

/-- The resolvent of the state is symmetric. -/
private lemma absorb_symm (z : ℂ) (i j : Site L) :
    (absState u E s V D z).G i j = (absState u E s V D z).G j i := by
  rw [absorb_G]
  exact root_inv_symm _ (absorb_symm_ham V) _ _ _ _ _ _ _ _

variable {u E s V D B}

/-- The number of sites is at most `e^{40u}` and the side at most `e^{20u}`. -/
private lemma absorb_side (hA : AbsorbSet L u E s V D B) :
    (L : ℝ) ≤ Real.exp (20 * u) ∧ (Fintype.card (Site L) : ℝ) ≤ Real.exp (40 * u) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have h1 : (L : ℝ) ≤ Real.exp (20 * u) := by
    calc (L : ℝ) = Real.exp (Real.log L) := (Real.exp_log hL).symm
      _ ≤ Real.exp (20 * u) := Real.exp_le_exp.2 hA.side
  refine ⟨h1, ?_⟩
  have e : (Fintype.card (Site L) : ℝ) = (L : ℝ) * L := by
    rw [show Fintype.card (Site L) = L * L from by
      simp only [Site, Fintype.card_prod, ZMod.card]]
    push_cast
    ring
  rw [e, show 40 * u = 20 * u + 20 * u by ring, Real.exp_add]
  exact mul_le_mul h1 h1 hL.le (Real.exp_pos _).le

/-- `0 < β ≤ 1`, `β m ≤ 1`, `0 < h ≤ 1` for the state. -/
private lemma absorb_ranges (hA : AbsorbSet L u E s V D B) :
    0 < remVar (1 / u) s ∧ remVar (1 / u) s ≤ 1 ∧ remVar (1 / u) s * u = Real.exp (-s) ∧
      0 < Real.exp (-s) / u ^ 2 ∧ Real.exp (-s) / u ^ 2 ≤ 1 := by
  have hu1 := hA.size
  have hu : 0 < u := by linarith
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hA.time.1])
  have he0 := Real.exp_pos (-s)
  refine ⟨?_, ?_, ?_, by positivity, ?_⟩
  · rw [remVar]; positivity
  · rw [remVar]
    have : 1 / u ≤ 1 := by rw [div_le_one hu]; exact hu1
    exact (mul_le_mul this he he0.le zero_le_one).trans_eq (one_mul _)
  · rw [remVar]; field_simp
  · rw [div_le_one (by positivity)]
    exact he.trans (one_le_pow₀ hu1)

/-- The bounds of §53.2 at `Im z ≤ 0`: `y > 0`, `‖G‖, ‖ν‖ ≤ 1/ε = e^{u²}`. -/
private lemma absorb_root (hA : AbsorbSet L u E s V D B) (z : ℂ) (hz : z.im ≤ 0) :
    (∀ x, 0 < (absState u E s V D z).y x) ∧
      (∀ i j, ‖(absState u E s V D z).G i j‖ ≤ Real.exp (u ^ 2)) ∧
      ∀ x, ‖(absState u E s V D z).ν x‖ ≤ Real.exp (u ^ 2) := by
  have hH := absorb_symm_ham V
  have ha : ∀ x, 0 ≤ D x := fun x => (hA.str x).1
  have hδ : 0 < regEps u := by unfold regEps; positivity
  have hη : 0 ≤ remVar (1 / u) s := (absorb_ranges hA).1.le
  set H := Sampling.torusHam L V with hHd
  set δ := regEps u with hδd
  set η := remVar (1 / u) s with hηd
  have hr := rootAnalytic_isCtRoot H hH D ha E δ η hδ hη z hz
  set ν := ctRoot H D E δ η z with hνd
  set G := (ctPencil H D E δ η z ν)⁻¹ with hGd
  have hdiag : ∀ x, ν x = G x x := hr.2.2
  have hyx : ∀ x, 0 < (G x x).im := fun x =>
    (root_im_pos_le H hH D ha E δ η hδ hη z hz ν hr.2.1 x).1
  have hward : ∀ x, δ * ∑ i, ‖G i x‖ ^ 2 ≤ (G x x).im := by
    intro x
    rw [hGd, root_ward H hH D E δ η z ν hr.1 x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_nonneg hη (hr.2.1 i), mul_nonpos_of_nonpos_of_nonneg hz (ha i)]
  have hinv : 1 / δ = Real.exp (u ^ 2) := by
    rw [hδd, regEps, Real.exp_neg, one_div, inv_inv]
  have hcol : ∀ x, Real.sqrt (∑ i, ‖G i x‖ ^ 2) ≤ 1 / δ := by
    intro x
    set S := ∑ i, ‖G i x‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hN : ‖G x x‖ ^ 2 ≤ S :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖G i x‖) (Finset.mem_univ x)
    have h1 : (G x x).im ≤ Real.sqrt S :=
      (Complex.im_le_norm _).trans (Real.le_sqrt_of_sq_le hN)
    have h2 : δ * (Real.sqrt S) ^ 2 ≤ Real.sqrt S := by
      rw [Real.sq_sqrt hS0]
      exact (hward x).trans h1
    rw [le_div_iff₀ hδ]
    rcases (Real.sqrt_nonneg S).eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith
  have hG : ∀ i j, ‖G i j‖ ≤ Real.exp (u ^ 2) := by
    intro i j
    rw [← hinv]
    exact (Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun k _ => sq_nonneg ‖G k j‖)
      (Finset.mem_univ i))).trans (hcol j)
  have eG : (absState u E s V D z).G = G := absorb_G u E s V D z
  have eν : (absState u E s V D z).ν = ν := absorb_nu u E s V D z
  refine ⟨fun x => ?_, fun i j => ?_, fun x => ?_⟩
  · simp only [RespData.y, eν, hdiag x]
    exact hyx x
  · rw [eG]; exact hG i j
  · rw [eν, hdiag x]; exact hG x x

/-- The row sums of the torus Hamiltonian are at most `4 + |V_x|`. -/
private lemma absorb_ham_row (V : Site L → ℝ) (x : Site L) :
    ∑ i, |Sampling.torusHam L V x i| ≤ 4 + |V x| := by
  have hle : ∀ i, |Sampling.torusHam L V x i| ≤
      ((Anderson2D.hopping L) x i).re + |Matrix.diagonal V x i| := by
    intro i
    simp only [Sampling.torusHam, Matrix.add_apply, Matrix.map_apply]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg ?_)) le_rfl)
    simp only [Anderson2D.hopping, Matrix.of_apply, Complex.add_re]
    split_ifs <;> norm_num
  have h1 : ∑ i, ((Anderson2D.hopping L) x i).re = 4 := by
    simp only [Anderson2D.hopping, Matrix.of_apply, Complex.add_re, Finset.sum_add_distrib]
    simp only [apply_ite Complex.re, Complex.one_re, Complex.zero_re]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    norm_num
  have h2 : ∑ i, |Matrix.diagonal V x i| = |V x| := by
    rw [Finset.sum_eq_single x (fun i _ hi => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hi)])
      (by simp), Matrix.diagonal_apply_eq]
  calc ∑ i, |Sampling.torusHam L V x i|
      ≤ ∑ i, (((Anderson2D.hopping L) x i).re + |Matrix.diagonal V x i|) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 4 + |V x| := by rw [Finset.sum_add_distrib, h1, h2]

/-- `−log y_x ≤ 3u² + 20 + 2 log(2 + |z|)` at `Im z ≤ 0`, from `y ≥ ε/‖A‖²`. -/
private lemma absorb_ylow (hA : AbsorbSet L u E s V D B) (hu : 2 ≤ u) (z : ℂ) (hz : z.im ≤ 0)
    (x : Site L) : -Real.log ((absState u E s V D z).y x) ≤
      3 * u ^ 2 + 20 + 2 * Real.log (2 + ‖z‖) := by
  have hH := absorb_symm_ham V
  have ha : ∀ x, 0 ≤ D x := fun x => (hA.str x).1
  have hδ : 0 < regEps u := by unfold regEps; positivity
  have hrg := absorb_ranges hA
  have hη : 0 ≤ remVar (1 / u) s := hrg.1.le
  have hν := (absorb_root hA z hz).2.2
  have hyp := (absorb_root hA z hz).1 x
  have hnu := absorb_nu u E s V D z
  set H := Sampling.torusHam L V with hHd
  set δ := regEps u with hδd
  set η := remVar (1 / u) s with hηd
  have hr := rootAnalytic_isCtRoot H hH D ha E δ η hδ hη z hz
  set ν := ctRoot H D E δ η z with hνd
  set A := ctPencil H D E δ η z ν with hAd
  set G := A⁻¹ with hGd
  have hdiag : ∀ x, ν x = G x x := hr.2.2
  have ey : (absState u E s V D z).y x = (G x x).im := by
    simp only [RespData.y, hnu, hdiag x]
  have hAG : (A * G) x x = 1 := by rw [hGd, Matrix.mul_nonsing_inv _ hr.1, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hAG
  have hward : δ * ∑ i, ‖G i x‖ ^ 2 ≤ (G x x).im := by
    rw [hGd, hAd, root_ward H hH D E δ η z ν hr.1 x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_nonneg hη (hr.2.1 i), mul_nonpos_of_nonpos_of_nonneg hz (ha i)]
  set sg := Real.sqrt (∑ i, ‖G i x‖ ^ 2) with hsg
  have hGcol : ∀ j, ‖G j x‖ ≤ sg := fun j =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖G i x‖) (Finset.mem_univ j))
  set r := 11 * Real.exp (u ^ 2) * (2 + ‖z‖) with hrd
  have hrow : ∑ j, ‖A x j‖ ≤ r := by
    have hentry : ∀ j, ‖A x j‖ ≤ |H x j| + if x = j then
        ‖-(E : ℂ) + z * (D x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ else 0 := by
      intro j
      have e : A x j = (H x j : ℂ) + if x = j then
          -(E : ℂ) + z * (D x : ℂ) - Complex.I * δ - (η : ℂ) * ν x else 0 := by
        by_cases h : x = j
        · subst h
          simp only [hAd, ctPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.map_apply, smul_eq_mul, ite_true]
          ring
        · simp [hAd, ctPencil, h]
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
      split_ifs <;> simp
    have hD1 : |D x| ≤ 1 := by
      rw [abs_of_nonneg (ha x)]
      exact (hA.str x).2
    have hδ1 : δ ≤ 1 := by
      rw [hδd, regEps]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    have hE1 : (1 : ℝ) ≤ Real.exp (u ^ 2) := Real.one_le_exp (sq_nonneg _)
    have hV : |V x| ≤ Real.exp (u ^ 2) :=
      (hA.pot x).trans (Real.exp_le_exp.2 (by nlinarith))
    have hνx : ‖ν x‖ ≤ Real.exp (u ^ 2) := by
      have := hν x
      rwa [hnu] at this
    have hdg : ‖-(E : ℂ) + z * (D x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ ≤
        4 + ‖z‖ + 1 + Real.exp (u ^ 2) := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact hA.energy
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) hD1
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
        exact hδ1
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
        exact (mul_le_of_le_one_left (norm_nonneg _) hrg.2.1).trans hνx
    calc ∑ j, ‖A x j‖ ≤ ∑ j, (|H x j| + if x = j then
          ‖-(E : ℂ) + z * (D x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ else 0) :=
          Finset.sum_le_sum fun j _ => hentry j
      _ = (∑ j, |H x j|) + ‖-(E : ℂ) + z * (D x : ℂ) - Complex.I * δ - (η : ℂ) * ν x‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
          simp
      _ ≤ (4 + Real.exp (u ^ 2)) + (4 + ‖z‖ + 1 + Real.exp (u ^ 2)) :=
          add_le_add ((absorb_ham_row V x).trans (add_le_add le_rfl hV)) hdg
      _ ≤ r := by
          rw [hrd]
          nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_right hE1 (norm_nonneg z)]
  have h1 : (1 : ℝ) ≤ r * sg := by
    calc (1 : ℝ) = ‖∑ j, A x j * G j x‖ := by rw [hAG, norm_one]
      _ ≤ ∑ j, ‖A x j‖ * ‖G j x‖ := (norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun j _ => norm_mul _ _)
      _ ≤ ∑ j, ‖A x j‖ * sg := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hGcol j) (norm_nonneg _)
      _ = (∑ j, ‖A x j‖) * sg := by rw [Finset.sum_mul]
      _ ≤ r * sg := mul_le_mul_of_nonneg_right hrow (Real.sqrt_nonneg _)
  have hs2 : sg ^ 2 = ∑ i, ‖G i x‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [← hs2] at hward
  have h2 : 1 ≤ r ^ 2 * sg ^ 2 := by
    rw [← mul_pow]
    exact one_le_pow₀ h1
  have hy0 : 0 < (G x x).im := by rw [← ey]; exact hyp
  have h3 : δ ≤ r ^ 2 * (G x x).im := by
    calc δ = δ * 1 := (mul_one _).symm
      _ ≤ δ * (r ^ 2 * sg ^ 2) := mul_le_mul_of_nonneg_left h2 hδ.le
      _ = r ^ 2 * (δ * sg ^ 2) := by ring
      _ ≤ r ^ 2 * (G x x).im := mul_le_mul_of_nonneg_left hward (sq_nonneg _)
  have hz2 : (0 : ℝ) < 2 + ‖z‖ := by linarith [norm_nonneg z]
  have hr0 : 0 < r := by rw [hrd]; positivity
  have h4 := Real.log_le_log hδ h3
  rw [Real.log_mul (by positivity) hy0.ne', Real.log_pow] at h4
  have h5 : Real.log δ = -u ^ 2 := by rw [hδd, regEps, Real.log_exp]
  have h6 : Real.log r = Real.log 11 + u ^ 2 + Real.log (2 + ‖z‖) := by
    rw [hrd, Real.log_mul (by positivity) hz2.ne', Real.log_mul (by norm_num)
      (Real.exp_pos _).ne', Real.log_exp]
  have h7 : Real.log 11 ≤ 10 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 by norm_num)
    linarith
  rw [ey]
  push_cast at h4
  linarith

/-- The entries of `G` and of `ν` are holomorphic in `Im z < 0`, continuous on `Im z ≤ 0`. -/
private lemma absorb_holo (hA : AbsorbSet L u E s V D B) :
    (∀ i j, DifferentiableOn ℂ (fun z => (absState u E s V D z).G i j) {z | z.im < 0}) ∧
      (∀ i j, ContinuousOn (fun z => (absState u E s V D z).G i j) {z | z.im ≤ 0}) ∧
      (∀ x, DifferentiableOn ℂ (fun z => (absState u E s V D z).ν x) {z | z.im < 0}) ∧
      ∀ x, ContinuousOn (fun z => (absState u E s V D z).ν x) {z | z.im ≤ 0} := by
  have hH := absorb_symm_ham V
  have ha : ∀ x, 0 ≤ D x := fun x => (hA.str x).1
  have hδ : 0 < regEps u := by unfold regEps; positivity
  have hη : 0 ≤ remVar (1 / u) s := (absorb_ranges hA).1.le
  have h := ctRoot_holo (Sampling.torusHam L V) hH D ha E _ _ hδ hη
  refine ⟨fun i j => ?_, fun i j => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [absorb_G]; exact (h i j).2.2.1
  · simp only [absorb_G]; exact (h i j).2.2.2
  · simp only [absorb_nu]; exact (h x x).1
  · simp only [absorb_nu]; exact (h x x).2.1

/-- The fixed-norm form of the cell test at `−i`: `‖[W]βG(−i)w‖_{4,h} ≤ (1 + θ)c‖w‖_{4/3,h}`
for `w` supported on a cell, from the cell test at the real `z` off `B`; (53.2) [eq:G107]. -/
private lemma absorb_cell {K θ η P c : ℝ}
    (hK : ∀ B : Set ℝ, MeasurableSet B → ∀ η : ℝ, 0 < η → harmLow B ≤ ENNReal.ofReal (η ^ 2) →
      ∫ x, B.indicator (fun x => Real.log (2 + |x|)) x ∂harmLow ≤ η * K)
    (hA : AbsorbSet L u E s V D B) (hη : 0 < η) (hω : harmLow B ≤ ENNReal.ofReal (η ^ 2))
    (hθ : 0 < θ) (hu : 2 ≤ u) (hc : Real.exp (-u) ≤ c) (k : ℕ) (G : CellGrid L)
    (hP : P = (82 + 21 * k) * u ^ 2) (hloss : P * η ^ 2 ≤ Real.log (1 + θ))
    (hgood : ∀ z ∉ B, CellWeighted (absState u E s V D z) k c G)
    (I : Fin G.k₁ × Fin G.k₂) (w : Site L → ℂ) (hw : restrictTo (cellSet G I) w = w) :
    wNorm 4 (fun _ => Real.exp (-s) / u ^ 2) (fun a =>
        (((1 + rhoSet (absState u E s V D (-Complex.I)) (cellSet G I) a) ^ k : ℝ) : ℂ) *
          ((((remVar (1 / u) s : ℝ) : ℂ) • (absState u E s V D (-Complex.I)).G) *ᵥ w) a) ≤
      (1 + θ) * c * wNorm (4 / 3) (fun _ => Real.exp (-s) / u ^ 2) w := by
  obtain ⟨hβ0, hβ1, hβm, hh0, hh1⟩ := absorb_ranges hA
  set h := Real.exp (-s) / u ^ 2 with hh
  set β := remVar (1 / u) s with hβd
  set U := cellSet G I with hU
  set W : Site L → ℝ := fun a => (1 + rhoSet (absState u E s V D (-Complex.I)) U a) ^ k with hW
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc
  have hrho : ∀ z, (absState u E s V D z).rho = (absState u E s V D (-Complex.I)).rho :=
    fun z => by
      funext a b
      rw [absorb_rho, absorb_rho]
  have hrs : ∀ z, rhoSet (absState u E s V D z) U = rhoSet (absState u E s V D (-Complex.I)) U :=
    fun z => by
      funext a
      simp only [rhoSet, hrho z]
  have hs1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.2 hh1
  have hL := absorb_side hA
  have hrhoL : ∀ a b, (absState u E s V D (-Complex.I)).rho a b ≤ Real.exp (20 * u) := fun a b => by
    rw [absorb_rho, ← hh]
    calc (Anderson2D.torusDist a b : ℝ) * Real.sqrt h ≤ (L : ℝ) * 1 :=
          mul_le_mul (absorb_dist_le a b) hs1 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hL.1
  have hrs0 : ∀ a, 0 ≤ rhoSet (absState u E s V D (-Complex.I)) U a := fun a => by
    unfold rhoSet
    split_ifs with hne
    · obtain ⟨b, -, hb'⟩ := Finset.exists_mem_eq_inf' hne
        ((absState u E s V D (-Complex.I)).rho a)
      rw [hb', absorb_rho]
      positivity
    · exact le_rfl
  have hrsL : ∀ a, rhoSet (absState u E s V D (-Complex.I)) U a ≤ Real.exp (20 * u) := fun a => by
    unfold rhoSet
    split_ifs with hne
    · obtain ⟨b, hb⟩ := hne
      exact (Finset.inf'_le _ hb).trans (hrhoL a b)
    · exact (Real.exp_pos _).le
  have hW0 : ∀ a, 0 ≤ W a := fun a => pow_nonneg (by linarith [hrs0 a]) _
  have hWK : ∀ a, W a ≤ Real.exp (21 * u * k) := fun a => by
    have h2 : (2 : ℝ) ≤ Real.exp u := by
      have := Real.add_one_le_exp u
      linarith
    have h3 : 1 + rhoSet (absState u E s V D (-Complex.I)) U a ≤ Real.exp (21 * u) := by
      have h4 : (1 : ℝ) ≤ Real.exp (20 * u) := Real.one_le_exp (by linarith)
      calc 1 + rhoSet (absState u E s V D (-Complex.I)) U a ≤ 2 * Real.exp (20 * u) := by
            linarith [hrsL a]
        _ ≤ Real.exp u * Real.exp (20 * u) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (21 * u) := by rw [← Real.exp_add]; ring_nf
    calc W a ≤ Real.exp (21 * u) ^ k := pow_le_pow_left₀ (by linarith [hrs0 a]) h3 k
      _ = Real.exp (21 * u * k) := by rw [← Real.exp_natCast_mul]; ring_nf
  by_cases hw0 : w = 0
  · subst hw0
    rw [absorb_wNorm_zero 4 (by norm_num) _ _ fun a => by simp [Matrix.mulVec_zero]]
    have : 0 ≤ wNorm (4 / 3) (fun _ => h) (0 : Site L → ℂ) := by
      unfold wNorm
      positivity
    positivity
  obtain ⟨b₀, hb₀⟩ : ∃ b, w b ≠ 0 := by
    by_contra hc'
    push Not at hc'
    exact hw0 (funext hc')
  obtain ⟨bs, hbs⟩ := Finite.exists_max fun b => ‖w b‖
  have hws : 0 < ‖w bs‖ := lt_of_lt_of_le (norm_pos_iff.2 hb₀) (hbs b₀)
  set Ψ := wNorm (4 / 3) (fun _ => h) w with hΨ
  have hΨlow := absorb_wNorm43 h hh0 w bs
  have hΨ0 : 0 < Ψ := lt_of_lt_of_le (by positivity) hΨlow
  set t : ℝ := h ^ (1 / 4 : ℝ) * (c * Ψ) with ht
  have ht0 : 0 < t := by positivity
  set g : ℂ → Site L → ℂ := fun z a =>
    ((W a : ℝ) : ℂ) * (((β : ℂ) • (absState u E s V D z).G) *ᵥ w) a with hg
  have hhd := absorb_holo hA
  have hholo := absorb_toLp 4 g
    (fun a => by
      simp only [hg, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      exact (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun b _ =>
        ((differentiableOn_const _).mul (hhd.1 a b)).mul (differentiableOn_const _)))
    (fun a => by
      simp only [hg, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun b _ =>
        (continuousOn_const.mul (hhd.2.1 a b)).mul continuousOn_const))
  have hsqrt : Real.sqrt h = h ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh0]
    norm_num
  have hβh : β ≤ Real.sqrt h := by
    rw [Real.le_sqrt hβ0.le hh0.le]
    have e : h = β / u := by
      rw [hh, hβd, remVar]
      ring
    rw [e, le_div_iff₀ hu0, sq, mul_assoc]
    refine mul_le_of_le_one_right hβ0.le ?_
    rw [hβm]
    exact Real.exp_le_one_iff.2 (by linarith [hA.time.1])
  have hfin := absorb_norm hK (fun z => (WithLp.toLp 4 (g z) : PiLp 4 fun _ : Site L => ℂ))
    hholo.1 hholo.2 t P η θ B hA.meas hη hω ht0 (by rw [hP]; positivity) hθ (fun z hz => ?_)
    (fun x hx => ?_) hloss
  · have e0 : (fun a => (((1 + rhoSet (absState u E s V D (-Complex.I)) U a) ^ k : ℝ) : ℂ) *
        (((β : ℂ) • (absState u E s V D (-Complex.I)).G) *ᵥ w) a) = g (-Complex.I) := by
      simp only [hg, hW]
    rw [e0, absorb_wNorm4 h hh0]
    have hq : h ^ (-(1 / 4 : ℝ)) * h ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hh0]
      norm_num
    calc h ^ (-(1 / 4 : ℝ)) * ‖(WithLp.toLp 4 (g (-Complex.I)) : PiLp 4 fun _ : Site L => ℂ)‖
        ≤ h ^ (-(1 / 4 : ℝ)) * ((1 + θ) * t) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = (1 + θ) * c * Ψ * (h ^ (-(1 / 4 : ℝ)) * h ^ (1 / 4 : ℝ)) := by rw [ht]; ring
      _ = (1 + θ) * c * Ψ := by rw [hq, mul_one]
  · have hG := (absorb_root hA z hz).2.1
    have hrow : ∀ a, ‖g z a‖ ≤ Real.exp (21 * u * k) *
        (β * ((Fintype.card (Site L) : ℝ) * Real.exp (u ^ 2) * ‖w bs‖)) := by
      intro a
      rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 a)]
      refine mul_le_mul (hWK a) ?_ (norm_nonneg _) (Real.exp_pos _).le
      calc ‖(((β : ℂ) • (absState u E s V D z).G) *ᵥ w) a‖
          ≤ ∑ b, ‖(β : ℂ) * (absState u E s V D z).G a b * w b‖ := by
            simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
            exact norm_sum_le _ _
        _ ≤ ∑ _b : Site L, β * Real.exp (u ^ 2) * ‖w bs‖ := Finset.sum_le_sum fun b _ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hG a b) hβ0.le) (hbs b)
              (norm_nonneg _) (mul_nonneg hβ0.le (Real.exp_pos _).le)
        _ = β * ((Fintype.card (Site L) : ℝ) * Real.exp (u ^ 2) * ‖w bs‖) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have h1 := absorb_lp4_le (g z) _ (mul_nonneg (Real.exp_pos _).le (mul_nonneg hβ0.le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)))) hrow
    have hN := hL.2
    have hexp : Real.exp (40 * u) * (Real.exp (21 * u * k) * (Real.exp (40 * u) *
        Real.exp (u ^ 2))) ≤ Real.exp (-u) * Real.exp P := by
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have huu : u ≤ u ^ 2 := by nlinarith
      rw [hP]
      nlinarith [mul_le_mul_of_nonneg_left huu hk]
    calc ‖(WithLp.toLp 4 (g z) : PiLp 4 fun _ : Site L => ℂ)‖
        ≤ (Fintype.card (Site L) : ℝ) * (Real.exp (21 * u * k) *
          (β * ((Fintype.card (Site L) : ℝ) * Real.exp (u ^ 2) * ‖w bs‖))) := h1
      _ ≤ Real.exp (40 * u) * (Real.exp (21 * u * k) *
          (Real.sqrt h * (Real.exp (40 * u) * Real.exp (u ^ 2) * ‖w bs‖))) := by
          refine mul_le_mul hN ?_ (mul_nonneg (Real.exp_pos _).le (mul_nonneg hβ0.le
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (norm_nonneg _))))
            (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul hβh (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN
            (Real.exp_pos _).le) (norm_nonneg _)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Real.exp_pos _).le) (norm_nonneg _)) (Real.sqrt_nonneg _)
      _ = Real.sqrt h * ‖w bs‖ * (Real.exp (40 * u) * (Real.exp (21 * u * k) *
          (Real.exp (40 * u) * Real.exp (u ^ 2)))) := by ring
      _ ≤ Real.sqrt h * ‖w bs‖ * (c * Real.exp P) :=
          mul_le_mul_of_nonneg_left (hexp.trans (mul_le_mul_of_nonneg_right hc
            (Real.exp_pos _).le)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = h ^ (1 / 4 : ℝ) * (c * (h ^ (1 / 4 : ℝ) * ‖w bs‖)) * Real.exp P := by
          rw [hsqrt]
          ring
      _ ≤ t * Real.exp P := by
          rw [ht]
          gcongr
  · have hx0 : ((x : ℂ)).im ≤ 0 := by simp
    have hyx := (absorb_root hA x hx0).1
    have hsq : ∀ b, ((Real.sqrt ((absState u E s V D x).y b) : ℝ) : ℂ) ≠ 0 := fun b => by
      exact_mod_cast (Real.sqrt_pos.2 (hyx b)).ne'
    set x' : Site L → ℂ := fun b => w b / ((Real.sqrt ((absState u E s V D x).y b) : ℝ) : ℂ)
      with hx'
    have hres : restrictTo U x' = x' := by
      funext b
      simp only [restrictTo]
      split_ifs with hb
      · rfl
      · have h0 : w b = 0 := by
          have := congrFun hw b
          simp only [restrictTo, hb, ite_false] at this
          exact this.symm
        simp only [hx', h0, zero_div]
    have hmul : (fun b => ((Real.sqrt ((absState u E s V D x).y b) : ℝ) : ℂ) * x' b) = w := by
      funext b
      simp only [hx']
      field_simp [hsq b]
    have hdm : 0 < (absState u E s V D x).m := by rw [absorb_m]; exact hu0
    have hdβ : 0 < (absState u E s V D x).β := by rw [absorb_beta]; exact hβ0
    have hCW := hgood x hx (absState u E s V D x).C (Set.mem_insert _ _) I x'
    rw [← hU, hres, hrs x] at hCW
    have hfx := ct_fixednorm_cell (absState u E s V D x) hyx hdβ hdm W x'
    rw [hfx.1, hfx.2, hmul, absorb_h, absorb_beta, ← hh, ← hβd, absorb_wNorm4 h hh0,
      ← hΨ] at hCW
    have hq : h ^ (1 / 4 : ℝ) * h ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hh0]
      norm_num
    calc ‖(WithLp.toLp 4 (g x) : PiLp 4 fun _ : Site L => ℂ)‖
        = h ^ (1 / 4 : ℝ) * (h ^ (-(1 / 4 : ℝ)) *
            ‖(WithLp.toLp 4 (g x) : PiLp 4 fun _ : Site L => ℂ)‖) := by
          rw [← mul_assoc, hq, one_mul]
      _ ≤ h ^ (1 / 4 : ℝ) * (c * Ψ) := mul_le_mul_of_nonneg_left hCW (by positivity)
      _ = t := ht.symm

end

/-- The gap: `log ‖Q‖` is subharmonic in `z`. -/
theorem gap_transfer (θ : ℝ) (hθ : 0 < θ) : ∃ u₀ : ℝ, ∀ (L : ℕ) [NeZero L] (u E s q : ℝ)
    (V D : Site L → ℝ) (B : Set ℝ), u₀ ≤ u → AbsorbSet L u E s V D B → Real.exp (-u) ≤ q →
    (∀ z ∉ B, OpNormLe (analyticQ (absState u E s V D z).G (absState u E s V D z).β) q) →
      OpNormLe (analyticQ (absState u E s V D (-Complex.I)).G
        (absState u E s V D (-Complex.I)).β) ((1 + θ) * q) := by
  obtain ⟨K, -, hK, -⟩ := absorb_weight
  obtain ⟨u₁, h1⟩ := absorb_small K 43 0 (Real.log (1 + θ)) (Real.log_pos (by linarith))
  refine ⟨max u₁ 2, fun L _ u E s q V D B hu hA hq hgood w => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hq
  have hS0 : 0 ≤ ∑ b, ‖w b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  rcases (Real.sqrt_nonneg (∑ b, ‖w b‖ ^ 2)).eq_or_lt with hw | hw
  · have hS : ∑ b, ‖w b‖ ^ 2 = 0 := by
      rw [← Real.sqrt_eq_zero hS0]
      exact hw.symm
    have hw0 : w = 0 := by
      funext b
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖w b‖).1 hS b
        (Finset.mem_univ b)
      simpa using this
    simp [hw0]
  set nw := Real.sqrt (∑ b, ‖w b‖ ^ 2) with hnw
  set β := remVar (1 / u) s with hβd
  obtain ⟨hβ0, hβ1, -⟩ := absorb_ranges hA
  set g : ℂ → Site L → ℂ := fun z =>
    (analyticQ (absState u E s V D z).G β).mulVec w with hg
  have hβz : ∀ z, (absState u E s V D z).β = β := fun z => absorb_beta u E s V D z
  have hfn : ∀ z, ‖(WithLp.toLp 2 (g z) : EuclideanSpace ℂ (Site L))‖ =
      Real.sqrt (∑ a, ‖g z a‖ ^ 2) := fun z => by rw [EuclideanSpace.norm_eq]
  have hhd := absorb_holo hA
  have hco : ∀ a, (fun z => g z a) =
      fun z => ∑ b, (β : ℂ) * (absState u E s V D z).G a b ^ 2 * w b := fun a => by
    funext z
    simp only [hg, Matrix.mulVec, dotProduct, analyticQ, Matrix.of_apply]
  have hholo := absorb_toLp 2 g
    (fun a => by
      rw [hco a]
      exact DifferentiableOn.fun_sum fun b _ =>
        ((differentiableOn_const _).mul ((hhd.1 a b).pow 2)).mul (differentiableOn_const _))
    (fun a => by
      rw [hco a]
      exact continuousOn_finsetSum _ fun b _ =>
        (continuousOn_const.mul ((hhd.2.1 a b).pow 2)).mul continuousOn_const)
  have hloss := (h1 u ((le_max_left _ _).trans hu)).1
  rw [zero_mul, add_zero] at hloss
  have hfin := absorb_norm hK (fun z => (WithLp.toLp 2 (g z) : EuclideanSpace ℂ (Site L)))
    hholo.1 hholo.2 (q * nw) (43 * u ^ 2) _ θ B hA.meas (by positivity) (absorb_bad_sq hA.bad)
    (mul_pos hq0 hw) (by positivity) hθ (fun z hz => ?_) (fun x hx => ?_) hloss
  · have h2 : Real.sqrt (∑ a, ‖g (-Complex.I) a‖ ^ 2) ≤ (1 + θ) * q * nw := by
      rw [← hfn]
      exact hfin.trans_eq (by ring)
    rw [Real.sqrt_le_left (by positivity)] at h2
    rw [hβz]
    calc _ ≤ ((1 + θ) * q * nw) ^ 2 := h2
      _ = ((1 + θ) * q) ^ 2 * ∑ b, ‖w b‖ ^ 2 := by rw [mul_pow, hnw, Real.sq_sqrt hS0]
  · rw [hfn]
    have hG := (absorb_root hA z hz).2.1
    have hQ : ∀ a b, ‖analyticQ (absState u E s V D z).G β a b‖ ≤ Real.exp (u ^ 2) ^ 2 := by
      intro a b
      simp only [analyticQ, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real]
      rw [Real.norm_of_nonneg hβ0.le]
      calc β * ‖(absState u E s V D z).G a b‖ ^ 2 ≤ 1 * Real.exp (u ^ 2) ^ 2 :=
            mul_le_mul hβ1 (pow_le_pow_left₀ (norm_nonneg _) (hG a b) 2) (sq_nonneg _)
              zero_le_one
        _ = _ := one_mul _
    have hexp : Real.exp (40 * u) * Real.exp (u ^ 2) ^ 2 ≤
        Real.exp (-u) * Real.exp (43 * u ^ 2) := by
      rw [sq (Real.exp (u ^ 2))]
      simp only [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ (Fintype.card (Site L) : ℝ) * Real.exp (u ^ 2) ^ 2 * nw :=
          absorb_mulVec _ _ (sq_nonneg _) hQ w
      _ ≤ (Real.exp (-u) * Real.exp (43 * u ^ 2)) * nw :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (absorb_side hA).2
            (sq_nonneg _)).trans hexp) hw.le
      _ ≤ (q * Real.exp (43 * u ^ 2)) * nw :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le) hw.le
      _ = q * nw * Real.exp (43 * u ^ 2) := by ring
  · rw [hfn]
    have h2 := hgood x hx w
    rw [hβz] at h2
    calc _ ≤ Real.sqrt ((q * nw) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, hnw, Real.sq_sqrt hS0]
          exact h2
      _ = q * nw := Real.sqrt_sq (mul_nonneg hq0.le hw.le)

/-- The entries of the field and the reciprocal imaginary parts. The imaginary parts at `−i` are
positive because `ε > 0`. -/
theorem field_transfer (θ : ℝ) (hθ : 0 < θ) : ∃ u₀ : ℝ, ∀ (L : ℕ) [NeZero L] (u E s c : ℝ)
    (V D : Site L → ℝ) (B : Set ℝ), u₀ ≤ u → AbsorbSet L u E s V D B → Real.exp (-u) ≤ c →
    ∀ x, 0 < (absState u E s V D (-Complex.I)).y x ∧
      ((∀ z ∉ B, ‖(absState u E s V D z).ν x‖ ≤ c) →
        ‖(absState u E s V D (-Complex.I)).ν x‖ ≤ (1 + θ) * c) ∧
      ((∀ z ∉ B, 1 / (absState u E s V D z).y x ≤ c) →
        1 / (absState u E s V D (-Complex.I)).y x ≤ (1 + θ) * c) := by
  obtain ⟨K, hK0, hK, -⟩ := absorb_weight
  obtain ⟨u₁, h1⟩ := absorb_small K 9 2 (Real.log (1 + θ)) (Real.log_pos (by linarith))
  refine ⟨max u₁ 2, fun L _ u E s c V D B hu hA hc x => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc
  have hI : (-Complex.I).im ≤ 0 := by simp
  have hyI := (absorb_root hA _ hI).1 x
  have hhd := absorb_holo hA
  have hloss := (h1 u ((le_max_left _ _).trans hu)).1
  set η := 2 * Real.exp (-(u ^ (0.9 : ℝ)) / 32) with hηd
  have hη : 0 < η := by positivity
  have hcexp : ∀ a b : ℝ, b ≤ a - u → Real.exp b ≤ c * Real.exp a := fun a b h => by
    calc Real.exp b ≤ Real.exp (-u) * Real.exp a := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ c * Real.exp a := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  refine ⟨hyI, fun hgood => ?_, fun hgood => ?_⟩
  · refine absorb_norm hK (fun z => (absState u E s V D z).ν x) (hhd.2.2.1 x) (hhd.2.2.2 x) c
      (2 * u ^ 2) η θ B hA.meas hη (absorb_bad_sq hA.bad) hc0 (by positivity) hθ
      (fun z hz => ?_) hgood ?_
    · exact ((absorb_root hA z hz).2.2 x).trans (hcexp _ _ (by nlinarith))
    · have h2 : 2 * u ^ 2 * η ^ 2 ≤ 9 * u ^ 2 * η ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h3 : 0 ≤ 2 * (η * K) := mul_nonneg (by norm_num) (mul_nonneg hη.le hK0)
      linarith
  · have hy : ∀ z : ℂ, z.im ≤ 0 → 0 < ((absState u E s V D z).ν x).im := fun z hz => by
      have := (absorb_root hA z hz).1 x
      simpa only [RespData.y] using this
    have hsub := subMeanAt_neg_log_im (fun z => (absState u E s V D z).ν x) (hhd.2.2.1 x)
      (hhd.2.2.2 x) hy
    have hcont : ContinuousOn (fun z => -Real.log ((absState u E s V D z).ν x).im)
        {z | z.im ≤ 0} :=
      ((Complex.continuous_im.comp_continuousOn (hhd.2.2.2 x)).log
        fun z hz => (hy z hz).ne').neg
    have hlc : -u ≤ Real.log c := by
      have := Real.log_le_log (Real.exp_pos _) hc
      rwa [Real.log_exp] at this
    have h := absorb_mean hK (fun z => -Real.log ((absState u E s V D z).ν x).im) (Real.log c)
      (-u ^ 2) (9 * u ^ 2) 2 η B hA.meas hη (absorb_bad_sq hA.bad) (by positivity) (by norm_num)
      hcont hsub (fun z hz => ?_) (fun z hz => ?_) (fun t ht => ?_)
    · have e : ∀ z : ℂ, -Real.log ((absState u E s V D z).ν x).im =
          Real.log (1 / (absState u E s V D z).y x) := fun z => by
        rw [one_div, Real.log_inv]
        simp only [RespData.y]
      rw [e] at h
      have h2 : Real.log (1 / (absState u E s V D (-Complex.I)).y x) ≤
          Real.log ((1 + θ) * c) := by
        rw [Real.log_mul (by positivity) hc0.ne']
        linarith
      exact (Real.log_le_log_iff (one_div_pos.2 hyI) (by positivity)).1 h2
    · have h2 : ((absState u E s V D z).ν x).im ≤ Real.exp (u ^ 2) :=
        (Complex.im_le_norm _).trans ((absorb_root hA z hz).2.2 x)
      have h3 := Real.log_le_log (hy z hz) h2
      rw [Real.log_exp] at h3
      exact neg_le_neg h3
    · have h2 := absorb_ylow hA hu2 z hz x
      simp only [RespData.y] at h2
      nlinarith
    · have hx0 : ((t : ℂ)).im ≤ 0 := by simp
      have h2 := Real.log_le_log (one_div_pos.2 ((absorb_root hA t hx0).1 x)) (hgood t ht)
      rw [one_div, Real.log_inv] at h2
      simpa only [RespData.y] using h2

/-- The empirical errors on a set of sites, centred at one complex number `m₀` that does not depend
on `z`. -/
theorem mass_transfer (θ : ℝ) (hθ : 0 < θ) : ∃ u₀ : ℝ, ∀ (L : ℕ) [NeZero L] (u E s c : ℝ)
    (V D : Site L → ℝ) (B : Set ℝ) (m₀ : ℂ) (I : Finset (Site L)), u₀ ≤ u →
    AbsorbSet L u E s V D B → Real.exp (-u) ≤ c → ‖m₀‖ ≤ Real.exp u →
    (∀ z ∉ B, (absState u E s V D z).h * ∑ a ∈ I, ‖(absState u E s V D z).ν a - m₀‖ ^ 2 ≤ c) →
      (absState u E s V D (-Complex.I)).h *
        ∑ a ∈ I, ‖(absState u E s V D (-Complex.I)).ν a - m₀‖ ^ 2 ≤ (1 + θ) * c := by
  obtain ⟨K, -, hK, -⟩ := absorb_weight
  set θ' := Real.sqrt (1 + θ) - 1 with hθd
  have hθ' : 0 < θ' := by
    have : 1 < Real.sqrt (1 + θ) := by
      rw [Real.lt_sqrt zero_le_one]
      linarith
    linarith
  have hsq : (1 + θ') ^ 2 = 1 + θ := by
    rw [hθd, add_sub_cancel, Real.sq_sqrt (by linarith)]
  obtain ⟨u₁, h1⟩ := absorb_small K 23 0 (Real.log (1 + θ')) (Real.log_pos (by linarith))
  refine ⟨max u₁ 2, fun L _ u E s c V D B m₀ I hu hA hc hm₀ hgood => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc
  obtain ⟨-, -, -, hh0, hh1⟩ := absorb_ranges hA
  set h := Real.exp (-s) / u ^ 2 with hhd'
  have hhz : ∀ z, (absState u E s V D z).h = h := fun z => absorb_h u E s V D z
  set g : ℂ → Site L → ℂ := fun z a =>
    if a ∈ I then ((Real.sqrt h : ℝ) : ℂ) * ((absState u E s V D z).ν a - m₀) else 0 with hg
  have hgn : ∀ z, ‖(WithLp.toLp 2 (g z) : EuclideanSpace ℂ (Site L))‖ =
      Real.sqrt (h * ∑ a ∈ I, ‖(absState u E s V D z).ν a - m₀‖ ^ 2) := by
    intro z
    have e : ∑ a, ‖g z a‖ ^ 2 = h * ∑ a ∈ I, ‖(absState u E s V D z).ν a - m₀‖ ^ 2 := by
      simp only [hg, apply_ite (fun w : ℂ => ‖w‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hh0.le]
    rw [EuclideanSpace.norm_eq]
    simp only [e]
  have hhd := absorb_holo hA
  have hholo := absorb_toLp 2 g
    (fun a => by
      by_cases ha : a ∈ I
      · simp only [hg, ha, ite_true]
        exact (differentiableOn_const _).mul ((hhd.2.2.1 a).sub (differentiableOn_const _))
      · simp only [hg, ha, ite_false]
        exact differentiableOn_const _)
    (fun a => by
      by_cases ha : a ∈ I
      · simp only [hg, ha, ite_true]
        exact continuousOn_const.mul ((hhd.2.2.2 a).sub continuousOn_const)
      · simp only [hg, ha, ite_false]
        exact continuousOn_const)
  have hloss := (h1 u ((le_max_left _ _).trans hu)).1
  rw [zero_mul, add_zero] at hloss
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc0
  have hfin := absorb_norm hK (fun z => (WithLp.toLp 2 (g z) : EuclideanSpace ℂ (Site L)))
    hholo.1 hholo.2 (Real.sqrt c) (23 * u ^ 2) _ θ' B hA.meas (by positivity)
    (absorb_bad_sq hA.bad) hsc (by positivity) hθ' (fun z hz => ?_) (fun x hx => ?_) hloss
  · rw [hgn, ← Real.sqrt_sq (show 0 ≤ (1 + θ') * Real.sqrt c by positivity), mul_pow, hsq,
      Real.sq_sqrt hc0.le, Real.sqrt_le_sqrt_iff (by positivity)] at hfin
    rwa [hhz]
  · rw [hgn]
    have hν := (absorb_root hA z hz).2.2
    have hsum : ∑ a ∈ I, ‖(absState u E s V D z).ν a - m₀‖ ^ 2 ≤
        Real.exp (40 * u) * (2 * Real.exp (u ^ 2)) ^ 2 := by
      have h2 : ∀ a, ‖(absState u E s V D z).ν a - m₀‖ ≤ 2 * Real.exp (u ^ 2) := fun a => by
        have h3 : Real.exp u ≤ Real.exp (u ^ 2) := Real.exp_le_exp.2 (by nlinarith)
        calc _ ≤ ‖(absState u E s V D z).ν a‖ + ‖m₀‖ := norm_sub_le _ _
          _ ≤ Real.exp (u ^ 2) + Real.exp (u ^ 2) := add_le_add (hν a) (hm₀.trans h3)
          _ = _ := by ring
      calc ∑ a ∈ I, ‖(absState u E s V D z).ν a - m₀‖ ^ 2
          ≤ ∑ _a : Site L, (2 * Real.exp (u ^ 2)) ^ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
              fun a _ _ => sq_nonneg _).trans
              (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h2 a) 2)
        _ = (Fintype.card (Site L) : ℝ) * (2 * Real.exp (u ^ 2)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_side hA).2 (sq_nonneg _)
    have h4 : (4 : ℝ) ≤ Real.exp u * Real.exp u := by
      have h5 : (2 : ℝ) ≤ Real.exp u := by
        have := Real.add_one_le_exp u
        linarith
      nlinarith
    have hexp : Real.exp (40 * u) * (2 * Real.exp (u ^ 2)) ^ 2 ≤
        Real.exp (-u) * Real.exp (23 * u ^ 2) ^ 2 := by
      calc Real.exp (40 * u) * (2 * Real.exp (u ^ 2)) ^ 2
          = 4 * (Real.exp (40 * u) * (Real.exp (u ^ 2) * Real.exp (u ^ 2))) := by ring
        _ ≤ (Real.exp u * Real.exp u) *
            (Real.exp (40 * u) * (Real.exp (u ^ 2) * Real.exp (u ^ 2))) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ Real.exp (-u) * Real.exp (23 * u ^ 2) ^ 2 := by
            rw [sq (Real.exp (23 * u ^ 2))]
            simp only [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith)
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    calc h * ∑ a ∈ I, ‖(absState u E s V D z).ν a - m₀‖ ^ 2
        ≤ 1 * (Real.exp (40 * u) * (2 * Real.exp (u ^ 2)) ^ 2) :=
          mul_le_mul hh1 hsum (Finset.sum_nonneg fun a _ => sq_nonneg _) zero_le_one
      _ ≤ Real.exp (-u) * Real.exp (23 * u ^ 2) ^ 2 := by rw [one_mul]; exact hexp
      _ ≤ c * Real.exp (23 * u ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = (Real.sqrt c * Real.exp (23 * u ^ 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc0.le]
  · rw [hgn]
    have h2 := hgood x hx
    rw [hhz] at h2
    exact Real.sqrt_le_sqrt h2

/-- The weighted fourth moments, by the second identity of (53.2) [eq:G107]. -/
theorem moment_transfer (θ : ℝ) (hθ : 0 < θ) (k : ℕ) : ∃ u₀ : ℝ, ∀ (L : ℕ) [NeZero L]
    (u E s c : ℝ) (V D : Site L → ℝ) (B : Set ℝ), u₀ ≤ u → AbsorbSet L u E s V D B →
    Real.exp (-u) ≤ c → (∀ z ∉ B, (absState u E s V D z).J k ≤ c) →
      (absState u E s V D (-Complex.I)).J k ≤ (1 + θ) * c := by
  have := absorb_four
  obtain ⟨K, -, hK, hKT⟩ := absorb_weight
  obtain ⟨u₁, h1⟩ := absorb_small K (181 + 80 * k) 4 (Real.log (1 + θ))
    (Real.log_pos (by linarith))
  refine ⟨max u₁ 2, fun L _ u E s c V D B hu hA hc hgood => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc
  have hI : (-Complex.I).im ≤ 0 := by simp
  obtain ⟨hβ0, -, hβm, hh0, hh1⟩ := absorb_ranges hA
  obtain ⟨hloss, hKexp⟩ := h1 u ((le_max_left _ _).trans hu)
  set η := 2 * Real.exp (-(u ^ (0.9 : ℝ)) / 32) with hηd
  have hη : 0 < η := by positivity
  -- the enlarged bad set
  set R := Real.exp (u ^ (0.9 : ℝ) / 4) with hRd
  set T : Set ℝ := {x : ℝ | R < |x|} with hTd
  have hTm : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hω : harmLow (B ∪ T) ≤ ENNReal.ofReal (η ^ 2) := by
    have hR0 : 0 ≤ R := (Real.exp_pos _).le
    have hsqR : Real.exp (u ^ (0.9 : ℝ) / 8) ≤ (1 + R) ^ (1 / 2 : ℝ) := by
      have e : Real.exp (u ^ (0.9 : ℝ) / 8) = R ^ (1 / 2 : ℝ) := by
        rw [hRd, ← Real.exp_mul]
        ring_nf
      rw [e]
      exact Real.rpow_le_rpow hR0 (by linarith) (by norm_num)
    have hT2 : K / (1 + R) ^ (1 / 2 : ℝ) ≤ Real.exp (-(u ^ (0.9 : ℝ)) / 16) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      refine hKexp.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsqR (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by ring_nf; exact le_rfl)
    calc harmLow (B ∪ T) ≤ harmLow B + harmLow T := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(u ^ (0.9 : ℝ)) / 16)) +
          ENNReal.ofReal (Real.exp (-(u ^ (0.9 : ℝ)) / 16)) :=
          add_le_add (absorb_bad hA.bad) ((hKT R hR0).trans (ENNReal.ofReal_le_ofReal hT2))
      _ = ENNReal.ofReal (Real.exp (-(u ^ (0.9 : ℝ)) / 16) +
          Real.exp (-(u ^ (0.9 : ℝ)) / 16)) :=
          (ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (absorb_eta u)
  unfold RespData.J
  refine ciSup_le fun a => ?_
  -- the holomorphic vector of the row `a`
  set ρ₀ : Site L → ℝ := fun b =>
    (Anderson2D.torusDist a b : ℝ) * Real.sqrt (Real.exp (-s) / u ^ 2) with hρ₀
  have hρ0 : ∀ b, 0 ≤ ρ₀ b := fun b => by positivity
  have hρL : ∀ b, ρ₀ b ≤ Real.exp (20 * u) := fun b =>
    calc ρ₀ b ≤ (L : ℝ) * 1 := mul_le_mul (absorb_dist_le a b) (Real.sqrt_le_one.2 hh1)
          (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact (absorb_side hA).1
  set g : ℂ → Site L → ℂ := fun z b =>
    ((Real.sqrt (ρ₀ b ^ k) : ℝ) : ℂ) * (absState u E s V D z).G a b with hg
  have hg4 : ∀ z b, ‖g z b‖ ^ 4 = ρ₀ b ^ (2 * k) * ‖(absState u E s V D z).G a b‖ ^ 4 := by
    intro z b
    have h2 : Real.sqrt (ρ₀ b ^ k) ^ 4 = ρ₀ b ^ (2 * k) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (pow_nonneg (hρ0 b) _),
        ← pow_mul, mul_comm]
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, h2]
  set f : ℂ → PiLp 4 (fun _ : Site L => ℂ) := fun z => WithLp.toLp 4 (g z) with hf
  have hhd := absorb_holo hA
  have hholo := absorb_toLp 4 g (fun b => (differentiableOn_const _).mul (hhd.1 a b))
    (fun b => continuousOn_const.mul (hhd.2.1 a b))
  have hterm : ∀ z : ℂ, z.im ≤ 0 →
      ∑ b, (absState u E s V D z).mass b * (absState u E s V D z).rho a b ^ (2 * k) *
        (absState u E s V D z).D a b ^ 2 =
      Real.exp (-s) / (absState u E s V D z).y a ^ 2 * ‖f z‖ ^ 4 := by
    intro z hz
    have hdm : 0 < (absState u E s V D z).m := by rw [absorb_m]; exact hu0
    have hdβ : 0 < (absState u E s V D z).β := by rw [absorb_beta]; exact hβ0
    have hy := (absorb_root hA z hz).1
    rw [hf, absorb_lp4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [absorb_J_term _ hdm hdβ hy, absorb_beta, absorb_m, hβm, absorb_rho, hg4]
  have hfM : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ Real.exp ((41 + 20 * k) * u ^ 2) := by
    intro z hz
    have hG := (absorb_root hA z hz).2.1
    have huu : u ≤ u ^ 2 := by nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h2 : ‖f z‖ ^ 4 ≤ Real.exp ((41 + 20 * k) * u ^ 2) ^ 4 := by
      rw [hf, absorb_lp4]
      calc ∑ b, ‖g z b‖ ^ 4
          ≤ ∑ _b : Site L, Real.exp (20 * u) ^ (2 * k) * Real.exp (u ^ 2) ^ 4 :=
            Finset.sum_le_sum fun b _ => by
              rw [hg4]
              exact mul_le_mul (pow_le_pow_left₀ (hρ0 b) (hρL b) _)
                (pow_le_pow_left₀ (norm_nonneg _) (hG a b) 4) (by positivity) (by positivity)
        _ = (Fintype.card (Site L) : ℝ) * (Real.exp (20 * u) ^ (2 * k) * Real.exp (u ^ 2) ^ 4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Real.exp (40 * u) * (Real.exp (20 * u) ^ (2 * k) * Real.exp (u ^ 2) ^ 4) :=
            mul_le_mul_of_nonneg_right (absorb_side hA).2 (by positivity)
        _ ≤ Real.exp ((41 + 20 * k) * u ^ 2) ^ 4 := by
            simp only [← Real.exp_natCast_mul, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left huu hk]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
      (by norm_num : (4 : ℕ) ≠ 0)).1 h2
  -- the truncated function
  set τ : ℝ := Real.log c + s with hτ
  have hlc : -u ≤ Real.log c := by
    have := Real.log_le_log (Real.exp_pos _) hc
    rwa [Real.log_exp] at this
  have hlR : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith [(Real.exp_pos
    (u ^ (0.9 : ℝ) / 4))])
  set lam : ℝ := (τ - 2 * (3 * u ^ 2 + 20 + 2 * Real.log (2 + R))) / 4 with hlam
  set F : ℂ → ℝ := fun z => Real.log (max ‖f z‖ (Real.exp lam)) with hF
  set Y : ℂ → ℝ := fun z => -Real.log ((absState u E s V D z).ν a).im with hY
  set v : ℂ → ℝ := fun z => 4 * F z + 2 * Y z with hv
  have hy : ∀ z : ℂ, z.im ≤ 0 → 0 < ((absState u E s V D z).ν a).im := fun z hz => by
    have := (absorb_root hA z hz).1 a
    simpa only [RespData.y] using this
  have hFs : SubMeanAt F := subMeanAt_log_norm f hholo.1 hholo.2 lam
  have hYs : SubMeanAt Y := subMeanAt_neg_log_im (fun z => (absState u E s V D z).ν a)
    (hhd.2.2.1 a) (hhd.2.2.2 a) hy
  have hvs : SubMeanAt v := by
    have e : v = ((F + F) + (F + F)) + (Y + Y) := by
      funext z
      simp only [hv, Pi.add_apply]
      ring
    rw [e]
    exact subMeanAt_add (subMeanAt_add (subMeanAt_add hFs hFs) (subMeanAt_add hFs hFs))
      (subMeanAt_add hYs hYs)
  have hpos : ∀ z, 0 < max ‖f z‖ (Real.exp lam) := fun z => lt_max_of_lt_right (Real.exp_pos _)
  have hFc : ContinuousOn F {z | z.im ≤ 0} :=
    (hholo.2.norm.sup continuousOn_const).log fun z _ => (hpos z).ne'
  have hYc : ContinuousOn Y {z | z.im ≤ 0} :=
    ((Complex.continuous_im.comp_continuousOn (hhd.2.2.2 a)).log fun z hz => (hy z hz).ne').neg
  have hvc : ContinuousOn v {z | z.im ≤ 0} :=
    (continuousOn_const.mul hFc).add (continuousOn_const.mul hYc)
  have hFlow : ∀ z, lam ≤ F z := fun z => by
    have := Real.log_le_log (Real.exp_pos lam) (le_max_right ‖f z‖ (Real.exp lam))
    rwa [Real.log_exp] at this
  have hYlow : ∀ z : ℂ, z.im ≤ 0 → -u ^ 2 ≤ Y z := fun z hz => by
    have h2 : ((absState u E s V D z).ν a).im ≤ Real.exp (u ^ 2) :=
      (Complex.im_le_norm _).trans ((absorb_root hA z hz).2.2 a)
    have h3 := Real.log_le_log (hy z hz) h2
    rw [Real.log_exp] at h3
    exact neg_le_neg h3
  have hYup : ∀ z : ℂ, z.im ≤ 0 → Y z ≤ 3 * u ^ 2 + 20 + 2 * Real.log (2 + ‖z‖) := fun z hz => by
    have h2 := absorb_ylow hA hu2 z hz a
    simpa only [RespData.y] using h2
  have hFup : ∀ z : ℂ, z.im ≤ 0 → F z ≤ max ((41 + 20 * k) * u ^ 2) lam := by
    intro z hz
    rcases le_total ‖f z‖ (Real.exp lam) with h | h
    · simp only [hF, max_eq_right h, Real.log_exp]
      exact le_max_right _ _
    · simp only [hF, max_eq_left h]
      refine le_max_of_le_left ?_
      have := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) h) (hfM z hz)
      rwa [Real.log_exp] at this
  have hmean := absorb_mean hK v τ (4 * lam - 2 * u ^ 2) ((181 + 80 * k) * u ^ 2) 4 η (B ∪ T)
    (hA.meas.union hTm) hη hω (by positivity) (by norm_num) hvc hvs (fun z hz => ?_)
    (fun z hz => ?_) (fun x hx => ?_)
  rotate_left
  · simp only [hv]
    linarith [hFlow z, hYlow z hz]
  · simp only [hv]
    have h2 := hFup z hz
    have h3 := hYup z hz
    have hlz : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have huu : u ≤ u ^ 2 := by nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hku : 0 ≤ (k : ℝ) * u ^ 2 := mul_nonneg hk (sq_nonneg _)
    rcases le_total ((41 + 20 * k) * u ^ 2) lam with h4 | h4
    · rw [max_eq_right h4] at h2
      have h5 : 4 * lam = τ - 2 * (3 * u ^ 2 + 20 + 2 * Real.log (2 + R)) := by rw [hlam]; ring
      have h6 : 0 ≤ (181 + 80 * (k : ℝ)) * u ^ 2 := by positivity
      linarith
    · rw [max_eq_left h4] at h2
      have h5 : 0 ≤ τ + u := by rw [hτ]; linarith [hA.time.1]
      nlinarith
  · have hx' : x ∉ B := fun h => hx (Or.inl h)
    have hxR : |x| ≤ R := not_lt.1 fun h => hx (Or.inr h)
    have hx0 : ((x : ℂ)).im ≤ 0 := by simp
    have hJ := hgood x hx'
    have hta : Real.exp (-s) / (absState u E s V D x).y a ^ 2 * ‖f x‖ ^ 4 ≤ c := by
      rw [← hterm x hx0]
      refine le_trans ?_ hJ
      unfold RespData.J
      exact le_ciSup (f := fun a => ∑ b, (absState u E s V D x).mass b *
        (absState u E s V D x).rho a b ^ (2 * k) * (absState u E s V D x).D a b ^ 2)
        (Set.finite_range _).bddAbove a
    have hyx := (absorb_root hA x hx0).1 a
    have eY : Y x = -Real.log ((absState u E s V D x).y a) := by simp only [hY, RespData.y]
    simp only [hv]
    rcases le_total ‖f x‖ (Real.exp lam) with h | h
    · simp only [hF, max_eq_right h, Real.log_exp]
      have h2 := hYup x hx0
      have h3 : Real.log (2 + ‖(x : ℂ)‖) ≤ Real.log (2 + R) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.log_le_log (by linarith [abs_nonneg x]) (by linarith)
      have h5 : 4 * lam = τ - 2 * (3 * u ^ 2 + 20 + 2 * Real.log (2 + R)) := by rw [hlam]; ring
      linarith
    · have hf0 : 0 < ‖f x‖ := lt_of_lt_of_le (Real.exp_pos _) h
      simp only [hF, max_eq_left h]
      have hl := Real.log_le_log (by positivity) hta
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
        Real.log_pow] at hl
      push_cast at hl
      rw [eY, hτ]
      linarith
  -- the conclusion at `−i`
  rw [hterm _ hI]
  have hyI := (absorb_root hA _ hI).1 a
  rcases (norm_nonneg (f (-Complex.I))).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow (by norm_num), mul_zero]
    positivity
  have hFI : Real.log ‖f (-Complex.I)‖ ≤ F (-Complex.I) := Real.log_le_log h0 (le_max_left _ _)
  have eY : Y (-Complex.I) = -Real.log ((absState u E s V D (-Complex.I)).y a) := by
    simp only [hY, RespData.y]
  have hlog : Real.log (Real.exp (-s) / (absState u E s V D (-Complex.I)).y a ^ 2 *
      ‖f (-Complex.I)‖ ^ 4) ≤ Real.log ((1 + θ) * c) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
      Real.log_pow, Real.log_mul (by positivity) hc0.ne']
    push_cast
    simp only [hv] at hmean
    rw [eY, hτ] at hmean
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog

/-- The weighted norms from `4/3` to `4` on the cells, by the first identity of
(53.2) [eq:G107]. -/
theorem cell_transfer (θ : ℝ) (hθ : 0 < θ) (k : ℕ) : ∃ u₀ : ℝ, ∀ (L : ℕ) [NeZero L]
    (u E s c : ℝ) (V D : Site L → ℝ) (B : Set ℝ) (G : CellGrid L), u₀ ≤ u →
    AbsorbSet L u E s V D B → Real.exp (-u) ≤ c →
    (∀ z ∉ B, CellWeighted (absState u E s V D z) k c G) →
      CellWeighted (absState u E s V D (-Complex.I)) k ((1 + θ) * c) G := by
  obtain ⟨K, -, hK, -⟩ := absorb_weight
  obtain ⟨u₁, h1⟩ := absorb_small K (82 + 21 * k) 0 (Real.log (1 + θ))
    (Real.log_pos (by linarith))
  refine ⟨max u₁ 2, fun L _ u E s c V D B G hu hA hc hgood => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hI : (-Complex.I).im ≤ 0 := by simp
  obtain ⟨hβ0, -, -, hh0, -⟩ := absorb_ranges hA
  have hloss := (h1 u ((le_max_left _ _).trans hu)).1
  rw [zero_mul, add_zero] at hloss
  -- the state at `−i`
  obtain ⟨d, hd⟩ : ∃ d, d = absState u E s V D (-Complex.I) := ⟨_, rfl⟩
  rw [← hd]
  have hyI : ∀ a, 0 < d.y a := by rw [hd]; exact (absorb_root hA _ hI).1
  have hdm : 0 < d.m := by rw [hd, absorb_m]; exact hu0
  have hdβ : 0 < d.β := by rw [hd, absorb_beta]; exact hβ0
  have hsym : ∀ i j, d.G i j = d.G j i := by rw [hd]; exact absorb_symm u E s V D _
  -- the orientation `C`
  have hC : ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site L → ℂ),
      wNorm 4 d.mass (fun y => ((1 + rhoSet d (cellSet G I) y) ^ k : ℝ) *
        (d.C.mulVec (restrictTo (cellSet G I) x)) y) ≤
        (1 + θ) * c * wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) := by
    intro I x
    have hfx := ct_fixednorm_cell d hyI hdβ hdm (fun y => (1 + rhoSet d (cellSet G I) y) ^ k)
      (restrictTo (cellSet G I) x)
    rw [hfx.1, hfx.2, hd, absorb_h, absorb_beta]
    refine absorb_cell (η := 2 * Real.exp (-(u ^ (0.9 : ℝ)) / 32)) (P := (82 + 21 * k) * u ^ 2)
      (θ := θ) (c := c) hK hA (by positivity) (absorb_bad_sq hA.bad) hθ hu2 hc k G rfl
      hloss hgood I _ ?_
    funext b
    simp only [restrictTo]
    split_ifs <;> simp
  intro S hS I x
  rcases hS with rfl | hS
  · exact hC I x
  · rw [Set.mem_singleton_iff] at hS
    subst hS
    have e1 : wNorm 4 d.mass (fun y => ((1 + rhoSet d (cellSet G I) y) ^ k : ℝ) *
        (d.C.conjTranspose.mulVec (restrictTo (cellSet G I) x)) y) =
        wNorm 4 d.mass (fun y => ((1 + rhoSet d (cellSet G I) y) ^ k : ℝ) *
        (d.C.mulVec (restrictTo (cellSet G I) (star x))) y) := by
      refine absorb_wNorm_congr _ _ _ _ fun a => ?_
      have e : restrictTo (cellSet G I) (star x) = star (restrictTo (cellSet G I) x) := by
        funext b
        simp only [restrictTo, Pi.star_apply]
        split_ifs <;> simp
      rw [norm_mul, norm_mul, absorb_CH d hsym, e]
    have e2 : wNorm (4 / 3) d.mass (restrictTo (cellSet G I) x) =
        wNorm (4 / 3) d.mass (restrictTo (cellSet G I) (star x)) := by
      refine absorb_wNorm_congr _ _ _ _ fun a => ?_
      simp only [restrictTo, Pi.star_apply]
      split_ifs <;> simp
    rw [e1, e2]
    exact hC I (star x)

end AndersonEdge.Incoming
