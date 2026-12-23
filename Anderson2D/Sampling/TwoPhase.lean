module

public import Anderson2D.Boundary.Elementary
public import Anderson2D.Scatter.Haar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# A two-phase inequality, §39.3.1

The mean over two independent uniform phases of the current `|Im(v̄₁ v₂)|` for a strictly
contractive complex symmetric 2×2 matrix (39.8), the defect ratio (39.9)–(39.10) and the sublevel
bound for a linear polynomial in one phase.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The phases `𝒰 = diag(z, w)`, `z = e^{iθ}`, `w = e^{iφ}`. -/
def phaseDiag (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (φ * Complex.I)]

/-- `v = (I - 𝒰)(I - S 𝒰)⁻¹ u` of §39.3.1. -/
def twoPhaseV (S : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (θ φ : ℝ) : Fin 2 → ℂ :=
  (1 - phaseDiag θ φ) *ᵥ ((1 - S * phaseDiag θ φ)⁻¹ *ᵥ u)

/-- `E_{z,w} |Im(v̄₁ v₂)|` over independent uniform phases. -/
def twoPhaseMean (S : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) : ℝ :=
  (4 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi,
    |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im|

/-- `A = a + b w t`, `t = b/(1 - d w)`, of §39.3.1. -/
def phaseA (S : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℂ :=
  S 0 0 + S 0 1 * w * (S 0 1 / (1 - S 1 1 * w))

/-- `H(w) = |Im((Ā - 1)(1 - w) t)|/(1 - |A|²)` of (39.9). -/
def defectRatio (S : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℝ :=
  |((star (phaseA S w) - 1) * (1 - w) * (S 0 1 / (1 - S 1 1 * w))).im| / (1 - ‖phaseA S w‖ ^ 2)

/-! ### The sublevel estimate for a linear polynomial in one phase -/

private theorem twoPhase_sin_small {y η : ℝ} (hy : |y| ≤ Real.pi) (hs : |Real.sin y| < η) :
    |y| < Real.pi * η / 2 ∨ Real.pi - |y| < Real.pi * η / 2 := by
  have hpi := Real.pi_pos
  have hsin : |Real.sin y| = Real.sin |y| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi h (by rwa [abs_of_nonneg h] at hy))]
    · have h' : 0 ≤ -y := by linarith
      have hn := Real.sin_nonneg_of_nonneg_of_le_pi h' (by rw [abs_of_nonpos h] at hy; linarith)
      rw [Real.sin_neg] at hn
      rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [hsin] at hs
  by_cases h : |y| ≤ Real.pi / 2
  · left
    have h1 := Real.mul_le_sin (abs_nonneg y) h
    have h2 : 2 / Real.pi * |y| < η := lt_of_le_of_lt h1 hs
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpi] at h2
    linarith
  · right
    push Not at h
    have h0 : 0 ≤ Real.pi - |y| := by linarith
    have h1 := Real.mul_le_sin h0 (by linarith)
    rw [Real.sin_pi_sub] at h1
    have h2 : 2 / Real.pi * (Real.pi - |y|) < η := lt_of_le_of_lt h1 hs
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpi] at h2
    linarith

private theorem twoPhase_norm_exp_sub (θ θ₀ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - Complex.exp (θ₀ * Complex.I)‖ =
      |2 * Real.sin ((θ - θ₀) / 2)| := by
  have h : Complex.exp (θ * Complex.I) - Complex.exp (θ₀ * Complex.I) =
      Complex.exp (θ₀ * Complex.I) * (Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

/-- The sublevel estimate with the constant `8π`. -/
private theorem twoPhase_sublevel (α β : ℂ) (v : ℝ) (hv : 0 < v) (hm : 0 < max ‖α‖ ‖β‖) :
    volume {θ ∈ Set.Icc 0 (2 * Real.pi) | ‖α + β * Complex.exp (θ * Complex.I)‖ < v} ≤
      ENNReal.ofReal (8 * Real.pi * min 1 (v / max ‖α‖ ‖β‖)) := by
  set m := max ‖α‖ ‖β‖ with hmdef
  have hpi := Real.pi_pos
  by_cases hvm : m / 2 ≤ v
  · have hmin : 1 / 2 ≤ min 1 (v / m) := by
      refine le_min (by norm_num) ?_
      rw [le_div_iff₀ hm]; linarith
    calc volume {θ ∈ Set.Icc 0 (2 * Real.pi) | ‖α + β * Complex.exp (θ * Complex.I)‖ < v}
        ≤ volume (Set.Icc 0 (2 * Real.pi)) := measure_mono fun θ hθ => hθ.1
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ ENNReal.ofReal (8 * Real.pi * min 1 (v / m)) := by
          apply ENNReal.ofReal_le_ofReal; nlinarith
  · push Not at hvm
    rcases Set.eq_empty_or_nonempty
      {θ ∈ Set.Icc 0 (2 * Real.pi) | ‖α + β * Complex.exp (θ * Complex.I)‖ < v} with h | h
    · rw [h, measure_empty]; exact zero_le
    obtain ⟨θ₀, ⟨hθ₀0, hθ₀1⟩, hθ₀⟩ := h
    have hβ : m - v < ‖β‖ := by
      have h1 : ‖α‖ < v + ‖β‖ := by
        have := norm_sub_le (α + β * Complex.exp (θ₀ * Complex.I))
          (β * Complex.exp (θ₀ * Complex.I))
        rw [add_sub_cancel_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at this
        linarith
      have h2 : m < v + ‖β‖ := max_lt h1 (by linarith)
      linarith
    have hβpos : 0 < ‖β‖ := by linarith
    set η := v / ‖β‖ with hη
    have hηpos : 0 < η := div_pos hv hβpos
    have hsub : {θ ∈ Set.Icc 0 (2 * Real.pi) | ‖α + β * Complex.exp (θ * Complex.I)‖ < v} ⊆
        Set.Ioo (θ₀ - Real.pi * η) (θ₀ + Real.pi * η) ∪
          (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * η) (θ₀ + 2 * Real.pi) ∪
            Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * η)) := by
      rintro θ ⟨⟨hθ0, hθ1⟩, hθ⟩
      have hd : ‖β‖ * |2 * Real.sin ((θ - θ₀) / 2)| < 2 * v := by
        rw [← twoPhase_norm_exp_sub, ← norm_mul]
        have : β * (Complex.exp (θ * Complex.I) - Complex.exp (θ₀ * Complex.I)) =
            (α + β * Complex.exp (θ * Complex.I)) - (α + β * Complex.exp (θ₀ * Complex.I)) := by
          ring
        rw [this]
        exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
      have hs : |Real.sin ((θ - θ₀) / 2)| < η := by
        rw [abs_mul, abs_two] at hd
        rw [hη, lt_div_iff₀ hβpos]; linarith
      have hy : |(θ - θ₀) / 2| ≤ Real.pi := by
        rw [abs_le]; constructor <;> linarith
      rcases twoPhase_sin_small hy hs with h1 | h1
      · left
        rw [abs_lt] at h1
        constructor <;> linarith
      · right
        rcases le_total 0 (θ - θ₀) with h2 | h2
        · left
          rw [abs_of_nonneg (by linarith)] at h1
          constructor <;> linarith
        · right
          rw [abs_of_nonpos (by linarith)] at h1
          constructor <;> linarith
    have hη2 : η ≤ 2 * v / m := by
      rw [hη, div_le_div_iff₀ hβpos hm]; nlinarith
    have hmin : min 1 (v / m) = v / m := min_eq_right (by rw [div_le_one hm]; linarith)
    calc volume {θ ∈ Set.Icc 0 (2 * Real.pi) | ‖α + β * Complex.exp (θ * Complex.I)‖ < v}
        ≤ volume (Set.Ioo (θ₀ - Real.pi * η) (θ₀ + Real.pi * η) ∪
          (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * η) (θ₀ + 2 * Real.pi) ∪
            Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * η))) := measure_mono hsub
      _ ≤ volume (Set.Ioo (θ₀ - Real.pi * η) (θ₀ + Real.pi * η)) +
          (volume (Set.Ioc (θ₀ + 2 * Real.pi - Real.pi * η) (θ₀ + 2 * Real.pi)) +
            volume (Set.Ico (θ₀ - 2 * Real.pi) (θ₀ - 2 * Real.pi + Real.pi * η))) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = ENNReal.ofReal (4 * Real.pi * η) := by
          have hpe : 0 ≤ Real.pi * η := (mul_pos hpi hηpos).le
          rw [Real.volume_Ioo, Real.volume_Ioc, Real.volume_Ico,
            show θ₀ + Real.pi * η - (θ₀ - Real.pi * η) = 2 * (Real.pi * η) by ring,
            show θ₀ + 2 * Real.pi - (θ₀ + 2 * Real.pi - Real.pi * η) = Real.pi * η by ring,
            show θ₀ - 2 * Real.pi + Real.pi * η - (θ₀ - 2 * Real.pi) = Real.pi * η by ring,
            ← ENNReal.ofReal_add hpe hpe, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (8 * Real.pi * min 1 (v / m)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hmin]
          have : 4 * Real.pi * η ≤ 4 * Real.pi * (2 * v / m) :=
            mul_le_mul_of_nonneg_left hη2 (by positivity)
          calc 4 * Real.pi * η ≤ 4 * Real.pi * (2 * v / m) := this
            _ = 8 * Real.pi * (v / m) := by ring

/-- The circle integral of `min(K, |α + βe^{iθ}|⁻¹)` (written `K / max(1, K |α + βe^{iθ}|)`) is at
most `8π (1 + L)/m` when `0 < m ≤ max(|α|, |β|)` and `log(Km) ≤ L`. -/
private theorem twoPhase_log_integral (α β : ℂ) {K m L : ℝ} (hK : 0 < K) (hm : 0 < m)
    (hmax : m ≤ max ‖α‖ ‖β‖) (hL0 : 0 ≤ L) (hL : Real.log (K * m) ≤ L) :
    ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (K / max 1 (K * ‖α + β * Complex.exp (θ * Complex.I)‖)) ≤
      ENNReal.ofReal (8 * Real.pi * (1 + L) / m) := by
  have hpi := Real.pi_pos
  set P : ℝ → ℝ := fun θ => ‖α + β * Complex.exp (θ * Complex.I)‖ with hP
  set G : ℝ → ℝ := fun θ => K / max 1 (K * P θ) with hG
  have hGnn : ∀ θ, 0 ≤ G θ := fun θ =>
    div_nonneg hK.le (le_trans zero_le_one (le_max_left _ _))
  have hGle : ∀ θ, G θ ≤ K := fun θ => div_le_self hK.le (le_max_left _ _)
  have hPm : Measurable P := by rw [hP]; fun_prop
  have hGm : Measurable G := by
    change Measurable fun θ => K / max 1 (K * P θ)
    fun_prop
  set K' := max K (1 / m) with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le hK (le_max_left _ _)
  have hmK' : 1 / m ≤ K' := le_max_right _ _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) {θ | t < G θ} ≤
        (Set.Ioc 0 (1 / m)).indicator (fun _ => ENNReal.ofReal (8 * Real.pi)) t +
          (Set.Ioc (1 / m) K').indicator (fun t => ENNReal.ofReal (8 * Real.pi / (t * m))) t := by
    intro t ht
    have ht : 0 < t := ht
    by_cases htK : K ≤ t
    · have : {θ | t < G θ} = ∅ := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hGle θ).trans htK
      rw [this, measure_empty]; exact zero_le
    push Not at htK
    have hsub : {θ | t < G θ} ∩ Set.Ioc 0 (2 * Real.pi) ⊆
        {θ ∈ Set.Icc 0 (2 * Real.pi) | ‖α + β * Complex.exp (θ * Complex.I)‖ < 1 / t} := by
      rintro θ ⟨hθ, hθ0, hθ1⟩
      refine ⟨⟨hθ0.le, hθ1⟩, ?_⟩
      have hθ' : t < K / max 1 (K * P θ) := hθ
      have hM : 0 < max 1 (K * P θ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [lt_div_iff₀ hM] at hθ'
      have h1 : K * P θ ≤ max 1 (K * P θ) := le_max_right _ _
      have h2 : t * (K * P θ) < K := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 ht.le) hθ'
      have h3 : t * P θ < 1 := by
        by_contra hc; push Not at hc; nlinarith
      rw [lt_div_iff₀ ht]
      simpa [hP, mul_comm] using h3
    have hvol : (volume.restrict (Set.Ioc 0 (2 * Real.pi))) {θ | t < G θ} ≤
        ENNReal.ofReal (8 * Real.pi * min 1 (1 / t / m)) := by
      rw [Measure.restrict_apply' measurableSet_Ioc]
      refine (measure_mono hsub).trans ((twoPhase_sublevel α β (1 / t) (by positivity)
        (lt_of_lt_of_le hm hmax)).trans (ENNReal.ofReal_le_ofReal ?_))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hm hmax)
    by_cases htm : t ≤ 1 / m
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (1 / m) from ⟨ht, htm⟩)]
      refine hvol.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add)
      nlinarith [min_le_left 1 (1 / t / m)]
    · push Not at htm
      rw [Set.indicator_of_mem
        (show t ∈ Set.Ioc (1 / m) K' from ⟨htm, htK.le.trans (le_max_left _ _)⟩)]
      refine hvol.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self)
      have : min 1 (1 / t / m) ≤ 1 / t / m := min_le_right _ _
      calc 8 * Real.pi * min 1 (1 / t / m) ≤ 8 * Real.pi * (1 / t / m) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 8 * Real.pi / (t * m) := by field_simp
  have hint : IntegrableOn (fun t : ℝ => 8 * Real.pi / (t * m)) (Set.Ioc (1 / m) K') := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    intro t ht
    have : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    exact (continuousAt_const.div (continuousAt_id.mul continuousAt_const)
      (mul_pos this hm).ne').continuousWithinAt
  have hval : ∫ t in Set.Ioc (1 / m) K', 8 * Real.pi / (t * m) =
      8 * Real.pi / m * Real.log (K' * m) := by
    rw [← intervalIntegral.integral_of_le hmK']
    have : (fun t : ℝ => 8 * Real.pi / (t * m)) = fun t => 8 * Real.pi / m * t⁻¹ := by
      ext t; field_simp
    rw [this, intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) hK'pos]
    congr 2; field_simp
  have hlog : Real.log (K' * m) ≤ L := by
    have : K' * m = max (K * m) 1 := by
      rw [hK', max_mul_of_nonneg _ _ hm.le, one_div_mul_cancel hm.ne']
    rw [this]
    rcases le_total (K * m) 1 with h | h
    · rw [max_eq_right h, Real.log_one]; exact hL0
    · rw [max_eq_left h]; exact hL
  calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (G θ)
      = ∫⁻ t in Set.Ioi 0, (volume.restrict (Set.Ioc 0 (2 * Real.pi))) {θ | t < G θ} :=
        lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hGnn) hGm.aemeasurable
    _ ≤ ∫⁻ t in Set.Ioi 0,
          ((Set.Ioc 0 (1 / m)).indicator (fun _ => ENNReal.ofReal (8 * Real.pi)) t +
          (Set.Ioc (1 / m) K').indicator (fun t => ENNReal.ofReal (8 * Real.pi / (t * m))) t) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ ≤ ∫⁻ t, ((Set.Ioc 0 (1 / m)).indicator (fun _ => ENNReal.ofReal (8 * Real.pi)) t +
          (Set.Ioc (1 / m) K').indicator (fun t => ENNReal.ofReal (8 * Real.pi / (t * m))) t) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (8 * Real.pi) * ENNReal.ofReal (1 / m) +
          ENNReal.ofReal (8 * Real.pi / m * Real.log (K' * m)) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
          lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc,
          setLIntegral_const, Real.volume_Ioc, sub_zero, ← hval,
          ofReal_integral_eq_lintegral_ofReal hint]
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
        have : 0 < t := lt_of_lt_of_le (by positivity) ht.1.le
        change (0 : ℝ) ≤ _
        positivity
    _ ≤ ENNReal.ofReal (8 * Real.pi * (1 + L) / m) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity) (Real.log_nonneg ?_))]
        · apply ENNReal.ofReal_le_ofReal
          have : 8 * Real.pi / m * Real.log (K' * m) ≤ 8 * Real.pi / m * L :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          calc 8 * Real.pi * (1 / m) + 8 * Real.pi / m * Real.log (K' * m)
              ≤ 8 * Real.pi * (1 / m) + 8 * Real.pi / m * L := by linarith
            _ = 8 * Real.pi * (1 + L) / m := by field_simp
        · calc (1 : ℝ) = 1 / m * m := by field_simp
            _ ≤ K' * m := mul_le_mul_of_nonneg_right hmK' hm.le


/-! ### The defect ratio, (39.9)–(39.10) -/

private theorem twoPhase_norm_identity (p A t b d l : ℂ) :
    ‖p - l‖ ^ 2 - ‖A - b * l‖ ^ 2 - ‖t - d * l‖ ^ 2 =
      ‖p‖ ^ 2 - ‖A‖ ^ 2 - ‖t‖ ^ 2 -
        2 * ((starRingEnd ℂ) l * (p - (starRingEnd ℂ) b * A - (starRingEnd ℂ) d * t)).re +
          ‖l‖ ^ 2 * (1 - ‖b‖ ^ 2 - ‖d‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The quadratic form of the contraction hypothesis on `(x, y)`. -/
private theorem twoPhase_quad {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (x y : ℂ) :
    ϑ * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖S 0 0 * x + S 0 1 * y‖ ^ 2 - ‖S 0 1 * x + S 1 1 * y‖ ^ 2 := by
  have h10 : S 0 1 = S 1 0 := congrFun (congrFun hT 1) 0
  have := hS ![x, y]
  simp only [vecSq, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this
  rw [← h10] at this
  linarith

private theorem twoPhase_entries {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) :
    ϑ ≤ 1 - ‖S 0 1‖ ^ 2 - ‖S 1 1‖ ^ 2 := by
  have := twoPhase_quad hT hS 0 1
  simp only [norm_zero, mul_zero, mul_one, zero_add, one_pow, norm_one] at this
  linarith

/-- The facts of §39.3.1 at a phase `w` on the unit circle: `1 - dw ≠ 0`,
`1 - |A|² ≥ ϑ(1 + |t|²)`, `0 ≤ H(w) ≤ 2/ϑ` and `|c(1 - dw) + bw| H(w) ≤ 2`. -/
private theorem twoPhase_defect {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) {w : ℂ} (hw : ‖w‖ = 1) :
    1 - S 1 1 * w ≠ 0 ∧
      ϑ * (1 + ‖S 0 1 / (1 - S 1 1 * w)‖ ^ 2) ≤ 1 - ‖phaseA S w‖ ^ 2 ∧
      0 ≤ defectRatio S w ∧ defectRatio S w ≤ 2 / ϑ ∧
      ‖(1 - Sᴴ * S) 1 0 / (1 - Sᴴ * S) 1 1 * (1 - S 1 1 * w) + S 0 1 * w‖ *
        defectRatio S w ≤ 2 := by
  have h10 : S 0 1 = S 1 0 := congrFun (congrFun hT 1) 0
  have hent := twoPhase_entries hT hS
  set a := S 0 0 with ha
  set b := S 0 1 with hb
  set d := S 1 1 with hd
  have hd1 : ‖d‖ < 1 := by nlinarith [norm_nonneg d, norm_nonneg b]
  have hdw : 1 - d * w ≠ 0 := by
    intro h
    have : ‖d * w‖ = 1 := by rw [← (sub_eq_zero.mp h), norm_one]
    rw [norm_mul, hw, mul_one] at this
    linarith
  set t := b / (1 - d * w) with ht
  have htb : t * (1 - d * w) = b := div_mul_cancel₀ _ hdw
  have hrel : b + d * (w * t) = t := by linear_combination -htb
  have hA : phaseA S w = a + b * (w * t) := by rw [phaseA]; ring
  set A := phaseA S w with hAdef
  have hwt : ‖w * t‖ = ‖t‖ := by rw [norm_mul, hw, one_mul]
  have hAt : ϑ * (1 + ‖t‖ ^ 2) ≤ 1 - ‖A‖ ^ 2 := by
    have := twoPhase_quad hT hS 1 (w * t)
    rw [← hb, ← ha, ← hd, mul_one, mul_one, hrel, ← hA, hwt, norm_one] at this
    nlinarith
  have hA1 : ‖A‖ ^ 2 < 1 := by nlinarith [norm_nonneg t]
  have hAle : ‖A‖ ≤ 1 := by nlinarith [norm_nonneg A]
  set δ : ℝ := 1 - ‖b‖ ^ 2 - ‖d‖ ^ 2 with hδ
  have hδpos : 0 < δ := by linarith
  set e := w * t - (starRingEnd ℂ) b * A - (starRingEnd ℂ) d * t with he
  -- Cauchy--Schwarz for `Δ`: `|e|² ≤ Δ₂₂ (1 - |A|²)`.
  have hCS : ‖e‖ ^ 2 ≤ δ * (1 - ‖A‖ ^ 2) := by
    set l : ℂ := e / (δ : ℂ) with hl
    have hq := twoPhase_quad hT hS 1 (w * t - l)
    rw [← hb, ← ha, ← hd, mul_one, mul_one, norm_one,
      show a + b * (w * t - l) = A - b * l by rw [hA]; ring,
      show b + d * (w * t - l) = t - d * l by linear_combination hrel] at hq
    have hid := twoPhase_norm_identity (w * t) A t b d l
    have hre : ((starRingEnd ℂ) l * e).re = ‖e‖ ^ 2 / δ := by
      rw [hl, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    have hln : ‖l‖ ^ 2 = ‖e‖ ^ 2 / δ ^ 2 := by
      rw [hl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos, div_pow]
    rw [← he, hre, hln, hwt] at hid
    have hsq : 0 ≤ ‖w * t - l‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ 1 - ‖A‖ ^ 2 - ‖e‖ ^ 2 / δ := by
      have : ‖e‖ ^ 2 / δ ^ 2 * δ = ‖e‖ ^ 2 / δ := by field_simp
      nlinarith
    rw [sub_nonneg, div_le_iff₀ hδpos] at h1
    linarith
  have hww : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  have hkey : (1 - d * w) * ((starRingEnd ℂ) w * (starRingEnd ℂ) t - (starRingEnd ℂ) A * t) =
      (starRingEnd ℂ) e := by
    rw [he]
    simp only [map_sub, map_mul, Complex.conj_conj]
    linear_combination (-d * (starRingEnd ℂ) t) * hww + (-(starRingEnd ℂ) A) * htb
  have hN : ((starRingEnd ℂ) A - 1) * (1 - w) * t =
      (1 - w) * ((starRingEnd ℂ) w * (starRingEnd ℂ) t - t) -
        (1 - w) * (starRingEnd ℂ) e / (1 - d * w) := by
    have hq : (starRingEnd ℂ) e / (1 - d * w) =
        (starRingEnd ℂ) w * (starRingEnd ℂ) t - (starRingEnd ℂ) A * t := by
      rw [← hkey, mul_div_cancel_left₀ _ hdw]
    rw [mul_div_assoc, hq]; ring
  have hreal : ((1 - w) * ((starRingEnd ℂ) w * (starRingEnd ℂ) t - t)).im = 0 := by
    have : (1 - w) * ((starRingEnd ℂ) w * (starRingEnd ℂ) t - t) =
        (starRingEnd ℂ) (w * t) + w * t - (t + (starRingEnd ℂ) t) := by
      rw [map_mul]; linear_combination (-(starRingEnd ℂ) t) * hww
    rw [this]
    simp only [Complex.sub_im, Complex.add_im, Complex.conj_im]
    ring
  have h1w : ‖1 - w‖ ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  have hD : 0 < ‖1 - d * w‖ := norm_pos_iff.mpr hdw
  set N := ((starRingEnd ℂ) A - 1) * (1 - w) * t with hNdef
  have hIm1 : |N.im| ≤ 2 * ‖e‖ / ‖1 - d * w‖ := by
    rw [hN, Complex.sub_im, hreal, zero_sub, abs_neg]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_conj]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1w (norm_nonneg _)) hD.le
  have hIm2 : |N.im| ≤ 4 * ‖t‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [hNdef, norm_mul, norm_mul]
    have hA2 : ‖(starRingEnd ℂ) A - 1‖ ≤ 2 := by
      calc ‖(starRingEnd ℂ) A - 1‖ ≤ ‖(starRingEnd ℂ) A‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [Complex.norm_conj, norm_one]; linarith
    have := mul_le_mul hA2 h1w (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg t]
  have hHdef : defectRatio S w = |N.im| / (1 - ‖A‖ ^ 2) := by
    rw [defectRatio, Complex.star_def]
  have hApos : 0 < 1 - ‖A‖ ^ 2 := by linarith
  -- The entries `Δ₂₁`, `Δ₂₂` of `Δ = I - S^*S`.
  have hΔ10 : (1 - Sᴴ * S) 1 0 = -((starRingEnd ℂ) b * a + (starRingEnd ℂ) d * b) := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
    rw [← h10]; ring
  have hΔ11 : (1 - Sᴴ * S) 1 1 = (δ : ℂ) := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
    rw [← hb, ← hd, Complex.conj_mul', Complex.conj_mul', hδ]
    push_cast; ring
  have he2 : e = (1 - Sᴴ * S) 1 0 + (δ : ℂ) * (w * t) := by
    rw [hΔ10, he, hA, hδ]
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul']
    linear_combination ((starRingEnd ℂ) d) * hrel
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδpos.ne'
  have hP : e * (1 - d * w) = (δ : ℂ) *
      ((1 - Sᴴ * S) 1 0 / (1 - Sᴴ * S) 1 1 * (1 - d * w) + b * w) := by
    rw [hΔ11, he2]
    field_simp
    linear_combination (δ : ℂ) * w * htb
  have hPn : ‖e‖ * ‖1 - d * w‖ =
      δ * ‖(1 - Sᴴ * S) 1 0 / (1 - Sᴴ * S) 1 1 * (1 - d * w) + b * w‖ := by
    rw [← norm_mul, hP, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
  refine ⟨hdw, hAt, ?_, ?_, ?_⟩
  · rw [hHdef]; exact div_nonneg (abs_nonneg _) hApos.le
  · rw [hHdef, div_le_iff₀ hApos]
    have : 2 / ϑ * (ϑ * (1 + ‖t‖ ^ 2)) = 2 * (1 + ‖t‖ ^ 2) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hAt (show (0 : ℝ) ≤ 2 / ϑ by positivity),
      sq_nonneg (‖t‖ - 1)]
  · set Pn := ‖(1 - Sᴴ * S) 1 0 / (1 - Sᴴ * S) 1 1 * (1 - d * w) + b * w‖ with hPndef
    have hPn' : Pn = ‖e‖ * ‖1 - d * w‖ / δ := by rw [hPn]; field_simp
    rw [hHdef, ← mul_div_assoc, div_le_iff₀ hApos]
    calc Pn * |N.im| ≤ Pn * (2 * ‖e‖ / ‖1 - d * w‖) :=
          mul_le_mul_of_nonneg_left hIm1 (norm_nonneg _)
      _ = 2 * ‖e‖ ^ 2 / δ := by rw [hPn']; field_simp
      _ ≤ 2 * (1 - ‖A‖ ^ 2) := by rw [div_le_iff₀ hδpos]; nlinarith


/-! ### The two-phase inequality, (39.8) -/

/-- `t = b/(1 - dw)` of §39.3.1. -/
def twoPhase_t (S : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : ℂ := S 0 1 / (1 - S 1 1 * w)

/-- `h = u₂/(1 - dw)` of §39.3.1. -/
def twoPhase_h (S : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (w : ℂ) : ℂ :=
  u 1 / (1 - S 1 1 * w)

/-- `g = u₁ + w t u₂` of §39.3.1. -/
def twoPhase_g (S : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (w : ℂ) : ℂ :=
  u 0 + w * twoPhase_t S w * u 1

/-- `r₁ = g/(1 - A z)` of §39.3.1. -/
def twoPhase_r (S : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (z w : ℂ) : ℂ :=
  twoPhase_g S u w / (1 - phaseA S w * z)

private theorem twoPhase_vecSq_nonneg (v : Fin 2 → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem twoPhase_diag_apply (θ φ : ℝ) (x : Fin 2 → ℂ) :
    phaseDiag θ φ *ᵥ x =
      ![Complex.exp (θ * Complex.I) * x 0, Complex.exp (φ * Complex.I) * x 1] := by
  ext i; fin_cases i <;> simp [phaseDiag, Matrix.mulVec_diagonal]

private theorem twoPhase_vecSq_diag (θ φ : ℝ) (x : Fin 2 → ℂ) :
    vecSq (phaseDiag θ φ *ᵥ x) = vecSq x := by
  rw [twoPhase_diag_apply]
  simp [vecSq, Fin.sum_univ_two, Complex.norm_exp_ofReal_mul_I]

private theorem twoPhase_norm_one_sub (x : ℝ) : ‖1 - Complex.exp (x * Complex.I)‖ ≤ 2 := by
  calc ‖1 - Complex.exp (x * Complex.I)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (x * Complex.I)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num

private theorem twoPhase_isUnit {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ}
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (θ φ : ℝ) :
    IsUnit (1 - S * phaseDiag θ φ).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hv' : S *ᵥ (phaseDiag θ φ *ᵥ v) = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at hv
    exact hv.symm
  have h1 := hS (phaseDiag θ φ *ᵥ v)
  rw [hv', twoPhase_vecSq_diag] at h1
  have h0 : vecSq v ≤ 0 := by nlinarith [twoPhase_vecSq_nonneg v]
  apply hv0
  funext i
  have hi : ‖v i‖ ^ 2 ≤ vecSq v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
  simpa using this

private theorem twoPhaseV_apply (S : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (θ φ : ℝ) :
    twoPhaseV S u θ φ =
      ![(1 - Complex.exp (θ * Complex.I)) * ((1 - S * phaseDiag θ φ)⁻¹ *ᵥ u) 0,
        (1 - Complex.exp (φ * Complex.I)) * ((1 - S * phaseDiag θ φ)⁻¹ *ᵥ u) 1] := by
  rw [twoPhaseV, Matrix.sub_mulVec, Matrix.one_mulVec, twoPhase_diag_apply]
  ext i; fin_cases i <;> simp <;> ring

/-- The pointwise bound `|Im(v̄₁ v₂)| ≤ 8 ‖u‖²/ϑ²`. -/
private theorem twoPhase_pointwise_sq {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ}
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (u : Fin 2 → ℂ) (θ φ : ℝ) :
    |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im| ≤ 8 * vecSq u / ϑ ^ 2 := by
  set r := (1 - S * phaseDiag θ φ)⁻¹ *ᵥ u with hr
  have hMr : (1 - S * phaseDiag θ φ) *ᵥ r = u := by
    rw [hr, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (twoPhase_isUnit hS hϑ θ φ),
      Matrix.one_mulVec]
  set y := S *ᵥ (phaseDiag θ φ *ᵥ r) with hy
  have hu : u = r - y := by
    rw [← hMr, Matrix.sub_mulVec, Matrix.one_mulVec, hy, Matrix.mulVec_mulVec r S (phaseDiag θ φ)]
  have hY : vecSq y ≤ (1 - ϑ) * vecSq r := by
    have := hS (phaseDiag θ φ *ᵥ r)
    rw [twoPhase_vecSq_diag] at this
    rw [hy]; linarith
  set lam := 1 - ϑ / 2 with hlam
  have hcomp : ∀ i, lam * (1 - lam) * ‖r i‖ ^ 2 - (1 - lam) * ‖y i‖ ^ 2 ≤
      lam * ‖r i - y i‖ ^ 2 := by
    intro i
    have h1 := abs_norm_sub_norm_le (r i) (y i)
    have h2 : (‖r i‖ - ‖y i‖) ^ 2 ≤ ‖r i - y i‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hl0 : 0 ≤ lam := by rw [hlam]; linarith
    nlinarith [sq_nonneg (lam * ‖r i‖ - ‖y i‖)]
  have hU : vecSq u = ‖r 0 - y 0‖ ^ 2 + ‖r 1 - y 1‖ ^ 2 := by
    rw [hu]; simp [vecSq, Fin.sum_univ_two]
  have hR : vecSq r = ‖r 0‖ ^ 2 + ‖r 1‖ ^ 2 := by simp [vecSq, Fin.sum_univ_two]
  have hYs : vecSq y = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := by simp [vecSq, Fin.sum_univ_two]
  have hRb : ϑ ^ 2 * vecSq r ≤ 4 * vecSq u := by
    have h1 : lam * (1 - lam) * vecSq r - (1 - lam) * vecSq y ≤ lam * vecSq u := by
      rw [hU, hR, hYs]; linarith [hcomp 0, hcomp 1]
    have h2 : (1 - lam) * vecSq y ≤ (1 - lam) * ((1 - ϑ) * vecSq r) :=
      mul_le_mul_of_nonneg_left hY (by rw [hlam]; linarith)
    have h3 : lam * vecSq u ≤ vecSq u := by
      have := twoPhase_vecSq_nonneg u
      have : lam ≤ 1 := by rw [hlam]; linarith
      nlinarith
    have h4 : lam * (1 - lam) * vecSq r - (1 - lam) * ((1 - ϑ) * vecSq r) =
        ϑ ^ 2 / 4 * vecSq r := by rw [hlam]; ring
    linarith
  rw [twoPhaseV_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hr]
  have hn := twoPhase_norm_one_sub θ
  have hn' := twoPhase_norm_one_sub φ
  calc |(star ((1 - Complex.exp (θ * Complex.I)) * r 0) *
        ((1 - Complex.exp (φ * Complex.I)) * r 1)).im|
      ≤ ‖star ((1 - Complex.exp (θ * Complex.I)) * r 0) *
        ((1 - Complex.exp (φ * Complex.I)) * r 1)‖ := Complex.abs_im_le_norm _
    _ = ‖1 - Complex.exp (θ * Complex.I)‖ * ‖r 0‖ *
        (‖1 - Complex.exp (φ * Complex.I)‖ * ‖r 1‖) := by
        rw [norm_mul, norm_star, norm_mul, norm_mul]
    _ ≤ 2 * ‖r 0‖ * (2 * ‖r 1‖) := by
        gcongr
    _ ≤ 2 * vecSq r := by rw [hR]; nlinarith [sq_nonneg (‖r 0‖ - ‖r 1‖)]
    _ ≤ 8 * vecSq u / ϑ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith

/-- The first bound of (39.8): `E |Im(v̄₁ v₂)| ≤ 8 ‖u‖²/ϑ²`. -/
private theorem twoPhase_mean_le_sq {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ}
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (u : Fin 2 → ℂ) : twoPhaseMean S u ≤ 8 * vecSq u / ϑ ^ 2 := by
  set B := 8 * vecSq u / ϑ ^ 2 with hB
  have hpi := Real.pi_pos
  have hinner : ∀ θ : ℝ, ‖∫ φ in (0 : ℝ)..2 * Real.pi,
      |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im|‖ ≤ B * |2 * Real.pi - 0| :=
    fun θ => intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => by
      rw [Real.norm_eq_abs, abs_abs]; exact twoPhase_pointwise_sq hS hϑ hϑ1 u θ φ
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * Real.pi) fun θ _ => hinner θ
  rw [sub_zero, abs_of_pos (by positivity)] at houter
  have hI : (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi,
      |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im|) ≤
        B * (2 * Real.pi) * (2 * Real.pi) :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact houter)
  rw [twoPhaseMean]
  calc (4 * Real.pi ^ 2)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi,
      |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im|)
      ≤ (4 * Real.pi ^ 2)⁻¹ * (B * (2 * Real.pi) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = B := by field_simp; ring

/-- `|A| < 1` and `1 - A z ≠ 0` on the unit circle. -/
private theorem twoPhase_A_lt {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) {w z : ℂ} (hw : ‖w‖ = 1)
    (hz : ‖z‖ = 1) :
    ϑ / 2 ≤ 1 - ‖phaseA S w‖ ∧ 1 - phaseA S w * z ≠ 0 ∧
      1 - ‖phaseA S w‖ ≤ ‖1 - phaseA S w * z‖ := by
  obtain ⟨-, hAt, -⟩ := twoPhase_defect hT hS hϑ hw
  have hA0 := norm_nonneg (phaseA S w)
  have ht0 := sq_nonneg ‖S 0 1 / (1 - S 1 1 * w)‖
  have hϑt : ϑ ≤ 1 - ‖phaseA S w‖ ^ 2 := by nlinarith [mul_nonneg hϑ.le ht0]
  have hA1 : ‖phaseA S w‖ ≤ 1 := by nlinarith
  have h1 : ϑ / 2 ≤ 1 - ‖phaseA S w‖ := by nlinarith
  have h2 : 1 - ‖phaseA S w‖ ≤ ‖1 - phaseA S w * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (phaseA S w * z)
    rwa [norm_one, norm_mul, hz, mul_one] at this
  refine ⟨h1, fun h => ?_, h2⟩
  rw [h, norm_zero] at h2
  linarith

/-- The solution `r = (I - S𝒰)⁻¹ u` is `(r₁, h + t z r₁)`, `r₁ = g/(1 - A z)`. -/
private theorem twoPhase_inv_eq {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (u : Fin 2 → ℂ)
    (θ φ : ℝ) :
    (1 - S * phaseDiag θ φ)⁻¹ *ᵥ u =
      ![twoPhase_r S u (Complex.exp (θ * Complex.I)) (Complex.exp (φ * Complex.I)),
        twoPhase_h S u (Complex.exp (φ * Complex.I)) +
          twoPhase_t S (Complex.exp (φ * Complex.I)) * Complex.exp (θ * Complex.I) *
            twoPhase_r S u (Complex.exp (θ * Complex.I)) (Complex.exp (φ * Complex.I))] := by
  have h10 : S 0 1 = S 1 0 := congrFun (congrFun hT 1) 0
  set z := Complex.exp (θ * Complex.I) with hzdef
  set w := Complex.exp (φ * Complex.I) with hwdef
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  obtain ⟨hdw, -⟩ := twoPhase_defect hT hS hϑ hw
  obtain ⟨-, hAz, -⟩ := twoPhase_A_lt hT hS hϑ hw hz
  set x := ![twoPhase_r S u z w, twoPhase_h S u w + twoPhase_t S w * z * twoPhase_r S u z w] with hx
  have htb : twoPhase_t S w * (1 - S 1 1 * w) = S 0 1 := div_mul_cancel₀ _ hdw
  have hh : twoPhase_h S u w * (1 - S 1 1 * w) = u 1 := div_mul_cancel₀ _ hdw
  have hth : S 0 1 * twoPhase_h S u w = twoPhase_t S w * u 1 := by
    rw [twoPhase_h, twoPhase_t]; ring
  have hr : twoPhase_r S u z w * (1 - (S 0 0 + S 0 1 * w * twoPhase_t S w) * z) =
      u 0 + w * twoPhase_t S w * u 1 := div_mul_cancel₀ _ hAz
  have hMx : (1 - S * phaseDiag θ φ) *ᵥ x = u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, twoPhase_diag_apply]
    ext i
    fin_cases i
    · simp only [hx, Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_one]
      rw [← hzdef, ← hwdef]
      linear_combination hr - w * hth
    · simp only [hx, Fin.mk_one, Fin.isValue, Pi.sub_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [← hzdef, ← hwdef, ← h10]
      linear_combination hh + z * twoPhase_r S u z w * htb
  rw [← hMx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (twoPhase_isUnit hS hϑ θ φ),
    Matrix.one_mulVec]

/-- The pointwise bound behind (39.9): with `r₁ = g/(1 - Az)` and `r₂ = h + t z r₁`,
`|Im(\overline{(1 - z) r₁} (1 - w) r₂)| ≤ (4|h||g| + 2|t||g|²)/|1 - Az| + N |g|²/|1 - Az|²`,
`N = |Im((Ā - 1)(1 - w) t)|`. -/
private theorem twoPhase_zbound {A t h g w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hAz : 1 - A * z ≠ 0) :
    |((starRingEnd ℂ) ((1 - z) * (g / (1 - A * z))) *
        ((1 - w) * (h + t * z * (g / (1 - A * z))))).im| ≤
      (4 * ‖h‖ * ‖g‖ + 2 * ‖t‖ * ‖g‖ ^ 2) / ‖1 - A * z‖ +
        |(((starRingEnd ℂ) A - 1) * (1 - w) * t).im| * ‖g‖ ^ 2 / ‖1 - A * z‖ ^ 2 := by
  set r := g / (1 - A * z) with hr
  have hD : 0 < ‖1 - A * z‖ := norm_pos_iff.mpr hAz
  have hrn : ‖r‖ = ‖g‖ / ‖1 - A * z‖ := by rw [hr, norm_div]
  have hzz : (starRingEnd ℂ) z * z = 1 := by
    rw [Complex.conj_mul', hz]; norm_num
  set N := ((starRingEnd ℂ) A - 1) * (1 - w) * t with hN
  set T1 := (starRingEnd ℂ) (1 - z) * (starRingEnd ℂ) r * (1 - w) * h with hT1
  set T3 := (z - (starRingEnd ℂ) A) * (1 - w) * t * ((starRingEnd ℂ) r * r) with hT3
  have hsplit : (starRingEnd ℂ) ((1 - z) * r) * ((1 - w) * (h + t * z * r)) =
      T1 + N * ((starRingEnd ℂ) r * r) + T3 := by
    rw [hT1, hN, hT3, map_mul]
    simp only [map_sub, map_one]
    linear_combination (-(1 - w) * t * (starRingEnd ℂ) r * r) * hzz
  have hnr : (starRingEnd ℂ) r * r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have h1w : ‖1 - w‖ ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  have h1z : ‖1 - z‖ ≤ 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  have hzA : ‖z - (starRingEnd ℂ) A‖ = ‖1 - A * z‖ := by
    have : (starRingEnd ℂ) (z - (starRingEnd ℂ) A) = (starRingEnd ℂ) z * (1 - A * z) := by
      rw [map_sub, Complex.conj_conj]
      linear_combination A * hzz
    rw [← Complex.norm_conj, this, norm_mul, Complex.norm_conj, hz, one_mul]
  have hT1n : ‖T1‖ ≤ 4 * ‖h‖ * ‖r‖ := by
    rw [hT1, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have := mul_le_mul h1z h1w (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg r, norm_nonneg h, mul_nonneg (norm_nonneg r) (norm_nonneg h)]
  have hT3n : ‖T3‖ ≤ ‖1 - A * z‖ * (2 * ‖t‖ * ‖r‖ ^ 2) := by
    rw [hT3, hnr, norm_mul, norm_mul, norm_mul, hzA, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    have := mul_le_mul_of_nonneg_left h1w hD.le
    have h0 : 0 ≤ ‖t‖ * ‖r‖ ^ 2 := by positivity
    nlinarith
  have hN2 : |(N * ((starRingEnd ℂ) r * r)).im| = |N.im| * ‖r‖ ^ 2 := by
    rw [hnr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, abs_mul,
      abs_of_nonneg (sq_nonneg ‖r‖)]
  rw [hsplit, Complex.add_im, Complex.add_im]
  calc |T1.im + (N * ((starRingEnd ℂ) r * r)).im + T3.im|
      ≤ |T1.im| + |(N * ((starRingEnd ℂ) r * r)).im| + |T3.im| := abs_add_three _ _ _
    _ ≤ ‖T1‖ + |N.im| * ‖r‖ ^ 2 + ‖T3‖ := by
        rw [hN2]
        gcongr
        · exact Complex.abs_im_le_norm _
        · exact Complex.abs_im_le_norm _
    _ ≤ 4 * ‖h‖ * ‖r‖ + |N.im| * ‖r‖ ^ 2 + ‖1 - A * z‖ * (2 * ‖t‖ * ‖r‖ ^ 2) := by
        gcongr
    _ = (4 * ‖h‖ * ‖g‖ + 2 * ‖t‖ * ‖g‖ ^ 2) / ‖1 - A * z‖ +
        |N.im| * ‖g‖ ^ 2 / ‖1 - A * z‖ ^ 2 := by
        rw [hrn]; field_simp; ring

/-- The pointwise bound in the form integrated in `z`: `|Im(v̄₁ v₂)| ≤ (X + 2|g|² H(w)) / |1 - Az|`
with `X = 4|h||g| + 2|t||g|²`, written with `K = (1 - |A|)⁻¹` as
`K / max(1, K |1 - Az|) = |1 - Az|⁻¹`. -/
private theorem twoPhase_pointwise {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (u : Fin 2 → ℂ)
    (θ φ : ℝ) :
    |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im| ≤
      (4 * ‖twoPhase_h S u (Complex.exp (φ * Complex.I))‖ *
          ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ +
        2 * ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ *
          ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2 +
        2 * defectRatio S (Complex.exp (φ * Complex.I)) *
          ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2) *
      ((1 - ‖phaseA S (Complex.exp (φ * Complex.I))‖)⁻¹ /
        max 1 ((1 - ‖phaseA S (Complex.exp (φ * Complex.I))‖)⁻¹ *
          ‖1 + -phaseA S (Complex.exp (φ * Complex.I)) * Complex.exp (θ * Complex.I)‖)) := by
  set z := Complex.exp (θ * Complex.I) with hzdef
  set w := Complex.exp (φ * Complex.I) with hwdef
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  obtain ⟨hdw, hAt, hH0, -⟩ := twoPhase_defect hT hS hϑ hw
  obtain ⟨hεϑ, hAz, hεD⟩ := twoPhase_A_lt hT hS hϑ hw hz
  set A := phaseA S w with hAdef
  set ε := 1 - ‖A‖ with hε
  have hεpos : 0 < ε := by linarith
  have hD : ‖1 + -A * z‖ = ‖1 - A * z‖ := by ring_nf
  rw [hD]
  set D := ‖1 - A * z‖ with hDdef
  have hDpos : 0 < D := lt_of_lt_of_le hεpos hεD
  have hKD : ε⁻¹ / max 1 (ε⁻¹ * D) = D⁻¹ := by
    have : 1 ≤ ε⁻¹ * D := by rw [inv_mul_eq_div, le_div_iff₀ hεpos, one_mul]; exact hεD
    rw [max_eq_right this]; field_simp
  rw [hKD]
  have hV := twoPhaseV_apply S u θ φ
  rw [twoPhase_inv_eq hT hS hϑ u θ φ] at hV
  rw [hV]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
  rw [← hzdef, ← hwdef]
  have hzb := twoPhase_zbound (A := A) (t := twoPhase_t S w) (h := twoPhase_h S u w)
    (g := twoPhase_g S u w) hw hz hAz
  have hR : twoPhase_r S u z w = twoPhase_g S u w / (1 - A * z) := rfl
  rw [hR]
  refine hzb.trans ?_
  have hHdef : |(((starRingEnd ℂ) A - 1) * (1 - w) * twoPhase_t S w).im| =
      defectRatio S w * (1 - ‖A‖ ^ 2) := by
    have hApos : 0 < 1 - ‖A‖ ^ 2 := by nlinarith [sq_nonneg ‖twoPhase_t S w‖]
    rw [defectRatio, Complex.star_def, ← hAdef, div_mul_cancel₀ _ hApos.ne']
    rfl
  rw [hHdef]
  set X := 4 * ‖twoPhase_h S u w‖ * ‖twoPhase_g S u w‖ +
    2 * ‖twoPhase_t S w‖ * ‖twoPhase_g S u w‖ ^ 2
  set G2 := ‖twoPhase_g S u w‖ ^ 2
  have hG2 : 0 ≤ G2 := sq_nonneg _
  have hkey : defectRatio S w * (1 - ‖A‖ ^ 2) * G2 / D ^ 2 ≤
      2 * defectRatio S w * G2 * D⁻¹ := by
    have h1 : 1 - ‖A‖ ^ 2 ≤ 2 * D := by
      have : 1 - ‖A‖ ^ 2 = ε * (1 + ‖A‖) := by rw [hε]; ring
      rw [this]
      have hA1 : ‖A‖ ≤ 1 := by linarith
      nlinarith [norm_nonneg A]
    rw [div_le_iff₀ (by positivity)]
    have : 2 * defectRatio S w * G2 * D⁻¹ * D ^ 2 = 2 * defectRatio S w * G2 * D := by
      field_simp
    rw [this]
    have h0 : 0 ≤ defectRatio S w * G2 := mul_nonneg hH0 hG2
    nlinarith
  calc X / D + defectRatio S w * (1 - ‖A‖ ^ 2) * G2 / D ^ 2
      ≤ X * D⁻¹ + 2 * defectRatio S w * G2 * D⁻¹ := by rw [div_eq_mul_inv]; linarith
    _ = (X + 2 * defectRatio S w * G2) * D⁻¹ := by ring

/-- The average in `z` of (39.9): for fixed `w = e^{iφ}`, the integral over `θ` of `|Im(v̄₁ v₂)|`
is at most `8π (1 + log(2/ϑ)) (4|h||g| + 2|t||g|² + 2|g|² H(w))`. -/
private theorem twoPhase_z_integral {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (u : Fin 2 → ℂ) (φ : ℝ) :
    ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im| ≤
      ENNReal.ofReal (8 * Real.pi * (1 + Real.log (2 / ϑ)) *
        (4 * ‖twoPhase_h S u (Complex.exp (φ * Complex.I))‖ *
            ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ +
          2 * ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ *
            ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2 +
          2 * defectRatio S (Complex.exp (φ * Complex.I)) *
            ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2)) := by
  have hpi := Real.pi_pos
  set w := Complex.exp (φ * Complex.I) with hwdef
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  obtain ⟨-, -, hH0, -⟩ := twoPhase_defect hT hS hϑ hw
  obtain ⟨hεϑ, -, -⟩ := twoPhase_A_lt hT hS hϑ hw hw
  set c := 4 * ‖twoPhase_h S u w‖ * ‖twoPhase_g S u w‖ +
    2 * ‖twoPhase_t S w‖ * ‖twoPhase_g S u w‖ ^ 2 +
    2 * defectRatio S w * ‖twoPhase_g S u w‖ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set ε := 1 - ‖phaseA S w‖ with hε
  have hεpos : 0 < ε := by linarith
  have hK : 0 < ε⁻¹ := inv_pos.mpr hεpos
  have hL0 : 0 ≤ Real.log (2 / ϑ) := Real.log_nonneg (by rw [le_div_iff₀ hϑ]; linarith)
  have hL : Real.log (ε⁻¹ * 1) ≤ Real.log (2 / ϑ) := by
    rw [mul_one]
    apply Real.log_le_log hK
    rw [inv_eq_one_div, div_le_div_iff₀ hεpos hϑ]; linarith
  have hmax : (1 : ℝ) ≤ max ‖(1 : ℂ)‖ ‖-phaseA S w‖ := by rw [norm_one]; exact le_max_left _ _
  calc ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im|
      ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal c *
          ENNReal.ofReal (ε⁻¹ / max 1 (ε⁻¹ * ‖1 + -phaseA S w * Complex.exp (θ * Complex.I)‖)) := by
        refine lintegral_mono fun θ => ?_
        rw [← ENNReal.ofReal_mul hc0]
        exact ENNReal.ofReal_le_ofReal (twoPhase_pointwise hT hS hϑ u θ φ)
    _ = ENNReal.ofReal c * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (ε⁻¹ / max 1 (ε⁻¹ * ‖1 + -phaseA S w * Complex.exp (θ * Complex.I)‖)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (8 * Real.pi * (1 + Real.log (2 / ϑ)) / 1) := by
        gcongr
        exact twoPhase_log_integral 1 (-phaseA S w) hK one_pos hmax hL0 hL
    _ = ENNReal.ofReal (8 * Real.pi * (1 + Real.log (2 / ϑ)) * c) := by
        rw [← ENNReal.ofReal_mul hc0, div_one, mul_comm]

/-- `γ = 1 - |d| ≥ (ϑ + |b|²)/2` and `γ ≤ |1 - dw| < 2` on the unit circle. -/
private theorem twoPhase_gamma {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) {w : ℂ} (hw : ‖w‖ = 1) :
    (ϑ + ‖S 0 1‖ ^ 2) / 2 ≤ 1 - ‖S 1 1‖ ∧ 1 - ‖S 1 1‖ ≤ ‖1 - S 1 1 * w‖ ∧
      ‖1 - S 1 1 * w‖ < 2 := by
  have hent := twoPhase_entries hT hS
  have hd0 := norm_nonneg (S 1 1)
  have hb0 := sq_nonneg ‖S 0 1‖
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h1 : 0 ≤ 1 - (ϑ + ‖S 0 1‖ ^ 2) / 2 := by nlinarith [sq_nonneg ‖S 1 1‖]
    nlinarith
  · have := norm_sub_norm_le (1 : ℂ) (S 1 1 * w)
    rwa [norm_one, norm_mul, hw, mul_one] at this
  · calc ‖1 - S 1 1 * w‖ ≤ ‖(1 : ℂ)‖ + ‖S 1 1 * w‖ := norm_sub_le _ _
      _ < 2 := by rw [norm_one, norm_mul, hw, mul_one]; nlinarith

/-- `∫ |t|² ≤ 16π (1 + log(2/ϑ))` over the phase `w`. -/
private theorem twoPhase_T_integral {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2) :
    ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2) ≤
      ENNReal.ofReal (16 * Real.pi * (1 + Real.log (2 / ϑ))) := by
  have hpi := Real.pi_pos
  obtain ⟨hγ, -, -⟩ := twoPhase_gamma hT hS hϑ (w := 1) (by simp)
  set γ := 1 - ‖S 1 1‖ with hγdef
  have hγpos : 0 < γ := by nlinarith [sq_nonneg ‖S 0 1‖]
  have hbγ : ‖S 0 1‖ ^ 2 / γ ≤ 2 := by rw [div_le_iff₀ hγpos]; linarith
  have hK : 0 < γ⁻¹ := inv_pos.mpr hγpos
  have hL0 : 0 ≤ Real.log (2 / ϑ) := Real.log_nonneg (by rw [le_div_iff₀ hϑ]; linarith)
  have hL : Real.log (γ⁻¹ * 1) ≤ Real.log (2 / ϑ) := by
    rw [mul_one]
    apply Real.log_le_log hK
    rw [inv_eq_one_div, div_le_div_iff₀ hγpos hϑ]; nlinarith [sq_nonneg ‖S 0 1‖]
  have hmax : (1 : ℝ) ≤ max ‖(1 : ℂ)‖ ‖-S 1 1‖ := by rw [norm_one]; exact le_max_left _ _
  have hpt : ∀ φ : ℝ, ENNReal.ofReal (‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2) ≤
      ENNReal.ofReal (‖S 0 1‖ ^ 2 / γ) * ENNReal.ofReal (γ⁻¹ /
        max 1 (γ⁻¹ * ‖1 + -S 1 1 * Complex.exp (φ * Complex.I)‖)) := by
    intro φ
    have hw : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    obtain ⟨-, hγD, -⟩ := twoPhase_gamma hT hS hϑ hw
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hD : ‖1 + -S 1 1 * Complex.exp (φ * Complex.I)‖ =
        ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ := by ring_nf
    rw [hD]
    set D := ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖
    have hDpos : 0 < D := lt_of_lt_of_le hγpos hγD
    have h1 : 1 ≤ γ⁻¹ * D := by rw [inv_mul_eq_div, le_div_iff₀ hγpos, one_mul]; exact hγD
    rw [max_eq_right h1, twoPhase_t, norm_div]
    have : γ⁻¹ / (γ⁻¹ * D) = D⁻¹ := by field_simp
    rw [this, div_pow]
    rw [div_le_iff₀ (by positivity)]
    have : ‖S 0 1‖ ^ 2 / γ * D⁻¹ * D ^ 2 = ‖S 0 1‖ ^ 2 * D / γ := by field_simp
    rw [this, le_div_iff₀ hγpos]
    nlinarith [sq_nonneg ‖S 0 1‖]
  calc ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2)
      ≤ ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖S 0 1‖ ^ 2 / γ) *
          ENNReal.ofReal (γ⁻¹ / max 1 (γ⁻¹ * ‖1 + -S 1 1 * Complex.exp (φ * Complex.I)‖)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (‖S 0 1‖ ^ 2 / γ) * ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (γ⁻¹ / max 1 (γ⁻¹ * ‖1 + -S 1 1 * Complex.exp (φ * Complex.I)‖)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (8 * Real.pi * (1 + Real.log (2 / ϑ)) / 1) := by
        gcongr
        exact twoPhase_log_integral 1 (-S 1 1) hK one_pos hmax hL0 hL
    _ = ENNReal.ofReal (16 * Real.pi * (1 + Real.log (2 / ϑ))) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

private theorem twoPhase_measurable_H (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Measurable fun φ : ℝ => defectRatio S (Complex.exp (φ * Complex.I)) := by
  unfold defectRatio phaseA; fun_prop

private theorem twoPhase_measurable_T (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Measurable fun φ : ℝ => ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 := by
  unfold twoPhase_t; fun_prop

private theorem twoPhase_measurableSet_band (S : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    MeasurableSet {φ : ℝ | ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ < 2 * s} :=
  measurableSet_lt (by fun_prop) measurable_const

/-- One band of §39.3.1: for `s ≥ ϑ/4`, the integral of `|b| H(w)` over `|1 - dw| < 2s` is at most
`128π (1 + log(2/ϑ)) s`. -/
private theorem twoPhase_band {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    {s : ℝ} (hs : ϑ / 4 ≤ s) :
    ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal
        ({φ : ℝ | ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ < 2 * s}.indicator
          (fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I))) φ) ≤
      ENNReal.ofReal (128 * Real.pi * (1 + Real.log (2 / ϑ)) * s) := by
  have hpi := Real.pi_pos
  have hspos : 0 < s := by linarith
  have hent := twoPhase_entries hT hS
  have hb1 : ‖S 0 1‖ ≤ 1 := by nlinarith [norm_nonneg (S 0 1), sq_nonneg ‖S 1 1‖]
  have hL0 : 0 ≤ Real.log (2 / ϑ) := Real.log_nonneg (by rw [le_div_iff₀ hϑ]; linarith)
  set E := {φ : ℝ | ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ < 2 * s} with hEdef
  have hE : MeasurableSet E := twoPhase_measurableSet_band S s
  set c := (1 - Sᴴ * S) 1 0 / (1 - Sᴴ * S) 1 1 with hcdef
  by_cases hb0 : S 0 1 = 0
  · have h0 : ∀ φ, E.indicator (fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I)))
        φ = 0 := by
      intro φ; simp [hb0]
    simp only [h0, ENNReal.ofReal_zero, lintegral_zero]
    exact zero_le
  have hbpos : 0 < ‖S 0 1‖ := norm_pos_iff.mpr hb0
  by_cases hc : ‖c‖ ≤ ‖S 0 1‖ / (4 * s)
  · have hpt : ∀ φ, ENNReal.ofReal (E.indicator
        (fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I))) φ) ≤
        E.indicator (fun _ => ENNReal.ofReal 4) φ := by
      intro φ
      by_cases hφ : φ ∈ E
      · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem hφ]
        apply ENNReal.ofReal_le_ofReal
        have hw : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
        obtain ⟨-, -, hH0, -, hPH⟩ := twoPhase_defect hT hS hϑ hw
        rw [← hcdef] at hPH
        have hφ' : ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ < 2 * s := hφ
        have hP : ‖S 0 1‖ / 2 ≤
            ‖c * (1 - S 1 1 * Complex.exp (φ * Complex.I)) +
              S 0 1 * Complex.exp (φ * Complex.I)‖ := by
          have h1 := norm_sub_norm_le (S 0 1 * Complex.exp (φ * Complex.I))
            (-(c * (1 - S 1 1 * Complex.exp (φ * Complex.I))))
          rw [norm_mul, hw, mul_one, norm_neg, norm_mul, sub_neg_eq_add, add_comm] at h1
          have h2 : ‖c‖ * ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ ≤ ‖S 0 1‖ / (4 * s) * (2 * s) :=
            mul_le_mul hc hφ'.le (norm_nonneg _) (by positivity)
          have h3 : ‖S 0 1‖ / (4 * s) * (2 * s) = ‖S 0 1‖ / 2 := by field_simp; ring
          linarith
        nlinarith
      · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem hφ, ENNReal.ofReal_zero]
    have hsub : E ∩ Set.Ioc 0 (2 * Real.pi) ⊆ {θ ∈ Set.Icc 0 (2 * Real.pi) |
        ‖1 + -S 1 1 * Complex.exp (θ * Complex.I)‖ < 2 * s} := by
      rintro θ ⟨hθ, hθ0, hθ1⟩
      refine ⟨⟨hθ0.le, hθ1⟩, ?_⟩
      have : ‖1 + -S 1 1 * Complex.exp (θ * Complex.I)‖ =
          ‖1 - S 1 1 * Complex.exp (θ * Complex.I)‖ := by ring_nf
      rw [this]; exact hθ
    have hm : (0 : ℝ) < max ‖(1 : ℂ)‖ ‖-S 1 1‖ := by rw [norm_one]; exact lt_max_of_lt_left one_pos
    have hm1 : (1 : ℝ) ≤ max ‖(1 : ℂ)‖ ‖-S 1 1‖ := by rw [norm_one]; exact le_max_left _ _
    calc ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (E.indicator
          (fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I))) φ)
        ≤ ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), E.indicator (fun _ => ENNReal.ofReal 4) φ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal 4 * volume (E ∩ Set.Ioc 0 (2 * Real.pi)) := by
          rw [lintegral_indicator hE, setLIntegral_const, Measure.restrict_apply hE]
      _ ≤ ENNReal.ofReal 4 *
          ENNReal.ofReal (8 * Real.pi * min 1 (2 * s / max ‖(1 : ℂ)‖ ‖-S 1 1‖)) := by
          gcongr
          exact (measure_mono hsub).trans
            (twoPhase_sublevel 1 (-S 1 1) (2 * s) (by positivity) hm)
      _ ≤ ENNReal.ofReal (128 * Real.pi * (1 + Real.log (2 / ϑ)) * s) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          have h1 : min 1 (2 * s / max ‖(1 : ℂ)‖ ‖-S 1 1‖) ≤ 2 * s :=
            (min_le_right _ _).trans (div_le_self (by positivity) hm1)
          have h2 : 4 * (8 * Real.pi * min 1 (2 * s / max ‖(1 : ℂ)‖ ‖-S 1 1‖)) ≤
              4 * (8 * Real.pi * (2 * s)) := by gcongr
          nlinarith [mul_nonneg (mul_nonneg hpi.le hspos.le) hL0]
  · push Not at hc
    set K := ϑ⁻¹ with hKdef
    have hK : 0 < K := inv_pos.mpr hϑ
    set m := ‖S 0 1‖ / (4 * s) with hmdef
    have hm : 0 < m := by positivity
    have hpt : ∀ φ, ENNReal.ofReal (E.indicator
        (fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I))) φ) ≤
        ENNReal.ofReal (2 * ‖S 0 1‖) * ENNReal.ofReal (K / max 1
          (K * ‖c + (S 0 1 - c * S 1 1) * Complex.exp (φ * Complex.I)‖)) := by
      intro φ
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hw : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
      obtain ⟨-, -, hH0, hH2, hPH⟩ := twoPhase_defect hT hS hϑ hw
      rw [← hcdef, show c * (1 - S 1 1 * Complex.exp (φ * Complex.I)) +
        S 0 1 * Complex.exp (φ * Complex.I) =
          c + (S 0 1 - c * S 1 1) * Complex.exp (φ * Complex.I) by ring] at hPH
      set P := ‖c + (S 0 1 - c * S 1 1) * Complex.exp (φ * Complex.I)‖
      have hMpos : 0 < max 1 (K * P) := lt_max_of_lt_left one_pos
      have hHK : defectRatio S (Complex.exp (φ * Complex.I)) ≤ 2 * (K / max 1 (K * P)) := by
        rw [mul_div_assoc', le_div_iff₀ hMpos]
        rcases le_total 1 (K * P) with h | h
        · rw [max_eq_right h]
          nlinarith
        · rw [max_eq_left h, mul_one, hKdef, ← one_div, mul_one_div]; exact hH2
      have hG0 : 0 ≤ K / max 1 (K * P) := div_nonneg hK.le hMpos.le
      by_cases hφ : φ ∈ E
      · rw [Set.indicator_of_mem hφ]
        nlinarith
      · rw [Set.indicator_of_notMem hφ]; positivity
    have hmax : m ≤ max ‖c‖ ‖S 0 1 - c * S 1 1‖ := hc.le.trans (le_max_left _ _)
    have hL0' : 0 ≤ 2 * Real.log (2 / ϑ) := by positivity
    have hL : Real.log (K * m) ≤ 2 * Real.log (2 / ϑ) := by
      rw [show 2 * Real.log (2 / ϑ) = Real.log ((2 / ϑ) ^ 2) by rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity)
      rw [hKdef, hmdef, div_pow, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_le_mul hb1 hs (by positivity) zero_le_one]
    calc ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (E.indicator
          (fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I))) φ)
        ≤ ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (2 * ‖S 0 1‖) *
            ENNReal.ofReal (K / max 1 (K * ‖c + (S 0 1 - c * S 1 1) *
              Complex.exp (φ * Complex.I)‖)) := lintegral_mono hpt
      _ = ENNReal.ofReal (2 * ‖S 0 1‖) * ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (K / max 1 (K * ‖c + (S 0 1 - c * S 1 1) *
              Complex.exp (φ * Complex.I)‖)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * ‖S 0 1‖) *
            ENNReal.ofReal (8 * Real.pi * (1 + 2 * Real.log (2 / ϑ)) / m) := by
          gcongr
          exact twoPhase_log_integral c (S 0 1 - c * S 1 1) hK hm hmax hL0' hL
      _ ≤ ENNReal.ofReal (128 * Real.pi * (1 + Real.log (2 / ϑ)) * s) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : 2 * ‖S 0 1‖ * (8 * Real.pi * (1 + 2 * Real.log (2 / ϑ)) / m) =
              64 * Real.pi * (1 + 2 * Real.log (2 / ϑ)) * s := by
            rw [hmdef]; field_simp; ring
          rw [this]
          nlinarith [mul_nonneg (mul_nonneg hpi.le hspos.le) hL0]

/-- The band sum of §39.3.1: `∫ |t|² |b| H(w) ≤ 512π (1 + log(2/ϑ))`, from the bands
`s_k = 2^k γ`, `γ = 1 - |d|`, with `Σ s_k⁻¹ ≤ 2/γ` and `|b|²/γ ≤ 2`. -/
private theorem twoPhase_band_sum {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2) :
    ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal
        (‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 *
          (‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I)))) ≤
      ENNReal.ofReal (512 * Real.pi * (1 + Real.log (2 / ϑ))) := by
  have hpi := Real.pi_pos
  obtain ⟨hγ, -, -⟩ := twoPhase_gamma hT hS hϑ (w := 1) (by simp)
  set γ := 1 - ‖S 1 1‖ with hγdef
  have hγpos : 0 < γ := by nlinarith [sq_nonneg ‖S 0 1‖]
  have hbγ : ‖S 0 1‖ ^ 2 / γ ≤ 2 := by rw [div_le_iff₀ hγpos]; linarith
  have hL0 : 0 ≤ Real.log (2 / ϑ) := Real.log_nonneg (by rw [le_div_iff₀ hϑ]; linarith)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / γ) (one_lt_two : (1 : ℝ) < 2)
  have hN' : 2 < 2 ^ N * γ := by rwa [div_lt_iff₀ hγpos] at hN
  set sk : ℕ → ℝ := fun k => 2 ^ k * γ with hsk
  have hskpos : ∀ k, 0 < sk k := fun k => by positivity
  set E : ℕ → Set ℝ := fun k =>
    {φ : ℝ | ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ < 2 * sk k} with hE
  set f : ℝ → ℝ := fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I)) with hf
  have hf0 : ∀ φ, 0 ≤ f φ := fun φ => mul_nonneg (norm_nonneg _)
    (twoPhase_defect hT hS hϑ (Complex.norm_exp_ofReal_mul_I φ)).2.2.1
  set term : ℕ → ℝ → ℝ := fun k φ => ‖S 0 1‖ ^ 2 / sk k ^ 2 * (E k).indicator f φ with hterm
  have hterm0 : ∀ k φ, 0 ≤ term k φ := fun k φ =>
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun φ _ => hf0 φ) φ)
  have hpt : ∀ φ : ℝ, ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 * f φ ≤
      ∑ k ∈ Finset.range (N + 1), term k φ := by
    intro φ
    have hw : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    obtain ⟨-, hγD, hD2⟩ := twoPhase_gamma hT hS hϑ hw
    obtain ⟨hdw, -⟩ := twoPhase_defect hT hS hϑ hw
    set D := ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ with hD
    have hex : ∃ k, D < 2 * sk k := ⟨N, by simp only [hsk]; linarith⟩
    set k := Nat.find hex with hk
    have hk1 : D < 2 * sk k := Nat.find_spec hex
    have hkN : k ≤ N := Nat.find_min' hex (by simp only [hsk]; linarith)
    have hk2 : sk k ≤ D := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h]; simp only [hsk, pow_zero, one_mul]; exact hγD
      · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have := Nat.find_min hex (show j < k by omega)
        push Not at this
        rw [hj]
        simp only [hsk] at this ⊢
        rw [pow_succ]; linarith
    have hT2 : ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 ≤ ‖S 0 1‖ ^ 2 / sk k ^ 2 := by
      rw [twoPhase_t, norm_div, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ (hskpos k).le hk2 2)
    have hmem : φ ∈ E k := hk1
    calc ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 * f φ
        ≤ ‖S 0 1‖ ^ 2 / sk k ^ 2 * f φ := mul_le_mul_of_nonneg_right hT2 (hf0 φ)
      _ = term k φ := by rw [hterm]; simp only; rw [Set.indicator_of_mem hmem]
      _ ≤ ∑ k ∈ Finset.range (N + 1), term k φ :=
          Finset.single_le_sum (fun j _ => hterm0 j φ) (Finset.mem_range.mpr (by omega))
  have hmeas : ∀ k, Measurable fun φ => ENNReal.ofReal (term k φ) := fun k =>
    (measurable_const.mul ((measurable_const.mul (twoPhase_measurable_H S)).indicator
      (twoPhase_measurableSet_band S (sk k)))).ennreal_ofReal
  calc ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal
        (‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 * f φ)
      ≤ ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ∑ k ∈ Finset.range (N + 1),
          ENNReal.ofReal (term k φ) := by
        refine lintegral_mono fun φ => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hterm0 k φ)]
        exact ENNReal.ofReal_le_ofReal (hpt φ)
    _ = ∑ k ∈ Finset.range (N + 1), ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
          ENNReal.ofReal (term k φ) := lintegral_finsetSum _ fun k _ => hmeas k
    _ ≤ ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (‖S 0 1‖ ^ 2 / sk k ^ 2 *
          (128 * Real.pi * (1 + Real.log (2 / ϑ)) * sk k)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hsk4 : ϑ / 4 ≤ sk k := by
          have : γ ≤ sk k := by
            simp only [hsk]; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k)]
          nlinarith [sq_nonneg ‖S 0 1‖]
        calc ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (term k φ)
            = ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖S 0 1‖ ^ 2 / sk k ^ 2) *
                ENNReal.ofReal ((E k).indicator f φ) := by
              refine lintegral_congr fun φ => ?_
              rw [hterm]; simp only; rw [ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (‖S 0 1‖ ^ 2 / sk k ^ 2) * ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
                ENNReal.ofReal ((E k).indicator f φ) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (‖S 0 1‖ ^ 2 / sk k ^ 2) *
                ENNReal.ofReal (128 * Real.pi * (1 + Real.log (2 / ϑ)) * sk k) := by
              gcongr
              exact twoPhase_band hT hS hϑ hϑ2 hsk4
          _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (N + 1), ‖S 0 1‖ ^ 2 / sk k ^ 2 *
          (128 * Real.pi * (1 + Real.log (2 / ϑ)) * sk k)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        have := hskpos k
        positivity
    _ ≤ ENNReal.ofReal (512 * Real.pi * (1 + Real.log (2 / ϑ))) := by
        apply ENNReal.ofReal_le_ofReal
        have heq : ∀ k, ‖S 0 1‖ ^ 2 / sk k ^ 2 * (128 * Real.pi * (1 + Real.log (2 / ϑ)) * sk k) =
            128 * Real.pi * (1 + Real.log (2 / ϑ)) * (‖S 0 1‖ ^ 2 / γ) * (1 / 2) ^ k := by
          intro k
          have := hskpos k
          simp only [hsk]
          field_simp
          rw [mul_assoc, ← mul_pow]; norm_num
        simp_rw [heq]
        rw [← Finset.mul_sum]
        have hgeo := sum_geometric_two_le (N + 1)
        have hc0 : 0 ≤ 128 * Real.pi * (1 + Real.log (2 / ϑ)) := by positivity
        calc 128 * Real.pi * (1 + Real.log (2 / ϑ)) * (‖S 0 1‖ ^ 2 / γ) *
              ∑ i ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ i
            ≤ 128 * Real.pi * (1 + Real.log (2 / ϑ)) * 2 * 2 := by
              gcongr
          _ = 512 * Real.pi * (1 + Real.log (2 / ϑ)) := by ring

/-- The integrand in `w` after the `z`-average: `|b| (4|h||g| + 2|t||g|² + 2|g|² H(w))` is at most
`‖u‖² (3 + 9|t|² + 2|b| H(w) + 2|t|² |b| H(w))`. -/
private theorem twoPhase_w_pointwise {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (u : Fin 2 → ℂ) (φ : ℝ) :
    ‖S 0 1‖ * (4 * ‖twoPhase_h S u (Complex.exp (φ * Complex.I))‖ *
          ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ +
        2 * ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ *
          ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2 +
        2 * defectRatio S (Complex.exp (φ * Complex.I)) *
          ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2) ≤
      vecSq u * (3 + 9 * ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 +
        2 * (‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I))) +
        2 * (‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 *
          (‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I))))) := by
  set w := Complex.exp (φ * Complex.I) with hwdef
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  obtain ⟨hdw, -, hH0, -⟩ := twoPhase_defect hT hS hϑ hw
  obtain ⟨hγ, hγD, -⟩ := twoPhase_gamma hT hS hϑ hw
  have hent := twoPhase_entries hT hS
  have hDpos : 0 < ‖1 - S 1 1 * w‖ := norm_pos_iff.mpr hdw
  set D := ‖1 - S 1 1 * w‖ with hD
  set b := ‖S 0 1‖ with hb
  set T := ‖twoPhase_t S w‖ with hTdef
  set Hh := ‖twoPhase_h S u w‖ with hHh
  set G := ‖twoPhase_g S u w‖ with hGdef
  set Hr := defectRatio S w with hHr
  set U := vecSq u with hUdef
  have hb0 : 0 ≤ b := norm_nonneg _
  have hT0 : 0 ≤ T := norm_nonneg _
  have hG0 : 0 ≤ G := norm_nonneg _
  have hTn : T = b / D := by rw [hTdef, twoPhase_t, norm_div]
  have hbH : b * Hh = T * ‖u 1‖ := by
    rw [hHh, twoPhase_h, norm_div, hTn]; ring
  have hU : U = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by simp [hUdef, vecSq, Fin.sum_univ_two]
  have hGle : G ≤ ‖u 0‖ + T * ‖u 1‖ := by
    rw [hGdef, twoPhase_g]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hw, one_mul]
  have hG2 : G ^ 2 ≤ (1 + T ^ 2) * U := by
    have h1 : G ^ 2 ≤ (‖u 0‖ + T * ‖u 1‖) ^ 2 := pow_le_pow_left₀ hG0 hGle 2
    rw [hU]
    nlinarith [sq_nonneg (T * ‖u 0‖ - ‖u 1‖)]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg ‖S 1 1‖]
  have hbT : b * T ≤ 2 := by
    rw [hTn, ← mul_div_assoc, div_le_iff₀ hDpos]
    nlinarith [sq_nonneg ‖S 1 1‖]
  have hu1 : ‖u 1‖ ^ 2 ≤ U := by rw [hU]; nlinarith [sq_nonneg ‖u 0‖]
  have e1 : b * (4 * Hh * G) ≤ U * (2 + 4 * T ^ 2) := by
    have : b * (4 * Hh * G) = 4 * (T * ‖u 1‖) * G := by rw [← hbH]; ring
    rw [this]
    have h1 : 4 * (T * ‖u 1‖) * G ≤ 2 * ((T * ‖u 1‖) ^ 2 + G ^ 2) := by
      nlinarith [sq_nonneg (T * ‖u 1‖ - G)]
    have h2 : (T * ‖u 1‖) ^ 2 ≤ T ^ 2 * U := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hu1 (sq_nonneg T)
    nlinarith
  have e2 : b * (2 * T * G ^ 2) ≤ U * (1 + 5 * T ^ 2) := by
    have h1 : b * T ≤ T := by nlinarith
    have h2 : b * T * (1 + T ^ 2) ≤ (1 + T ^ 2) / 2 + 2 * T ^ 2 := by
      nlinarith [sq_nonneg (T - 1), mul_le_mul_of_nonneg_right hbT (sq_nonneg T)]
    have hbT0 : 0 ≤ b * T := mul_nonneg hb0 hT0
    calc b * (2 * T * G ^ 2) = 2 * (b * T) * G ^ 2 := by ring
      _ ≤ 2 * (b * T) * ((1 + T ^ 2) * U) := by gcongr
      _ = 2 * (b * T * (1 + T ^ 2)) * U := by ring
      _ ≤ 2 * ((1 + T ^ 2) / 2 + 2 * T ^ 2) * U := by
          have := twoPhase_vecSq_nonneg u
          gcongr
      _ = U * (1 + 5 * T ^ 2) := by ring
  have e3 : b * (2 * Hr * G ^ 2) ≤ U * (2 * (b * Hr) + 2 * (T ^ 2 * (b * Hr))) := by
    have hbH0 : 0 ≤ b * Hr := mul_nonneg hb0 hH0
    calc b * (2 * Hr * G ^ 2) = 2 * (b * Hr) * G ^ 2 := by ring
      _ ≤ 2 * (b * Hr) * ((1 + T ^ 2) * U) := by gcongr
      _ = U * (2 * (b * Hr) + 2 * (T ^ 2 * (b * Hr))) := by ring
  nlinarith [e1, e2, e3]

/-- The second bound of (39.8) with `1 + log(2/ϑ)` in place of `𝔩`:
`|b| E |Im(v̄₁ v₂)| ≤ 2860 ‖u‖² (1 + log(2/ϑ))²`. -/
private theorem twoPhase_mean_le_log {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hT : Sᵀ = S)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (u : Fin 2 → ℂ) :
    ‖S 0 1‖ * twoPhaseMean S u ≤ 2860 * vecSq u * (1 + Real.log (2 / ϑ)) ^ 2 := by
  have hpi := Real.pi_pos
  have hL0 : 0 ≤ Real.log (2 / ϑ) := Real.log_nonneg (by rw [le_div_iff₀ hϑ]; linarith)
  set L := 1 + Real.log (2 / ϑ) with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hU0 := twoPhase_vecSq_nonneg u
  set F : ℝ → ℝ → ℝ := fun θ φ => |(star (twoPhaseV S u θ φ 0) * twoPhaseV S u θ φ 1).im|
    with hFdef
  have hF0 : ∀ θ φ, 0 ≤ F θ φ := fun θ φ => abs_nonneg _
  have hofReal : ∀ g : ℝ → ℝ, (∀ x, 0 ≤ g x) →
      ENNReal.ofReal (∫ x in (0 : ℝ)..2 * Real.pi, g x) ≤
        ∫⁻ x in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g x) := by
    intro g hg
    rw [intervalIntegral.integral_of_le (by positivity)]
    have h := eNorm_integral_le_lintegral_eNorm g (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
    rw [Real.eNorm_of_nonneg (integral_nonneg hg)] at h
    refine h.trans (le_of_eq (lintegral_congr fun x => ?_))
    exact Real.eNorm_of_nonneg (hg x)
  have hFeq : (fun p : ℝ × ℝ => F p.1 p.2) = fun p =>
      |(star ((1 - Complex.exp (p.1 * Complex.I)) *
          twoPhase_r S u (Complex.exp (p.1 * Complex.I)) (Complex.exp (p.2 * Complex.I))) *
        ((1 - Complex.exp (p.2 * Complex.I)) *
          (twoPhase_h S u (Complex.exp (p.2 * Complex.I)) +
            twoPhase_t S (Complex.exp (p.2 * Complex.I)) * Complex.exp (p.1 * Complex.I) *
              twoPhase_r S u (Complex.exp (p.1 * Complex.I))
                (Complex.exp (p.2 * Complex.I))))).im| := by
    funext p
    simp only [hFdef]
    rw [twoPhaseV_apply, twoPhase_inv_eq hT hS hϑ]
    simp
  have hFm : Measurable (Function.uncurry fun θ φ => ENNReal.ofReal (F θ φ)) := by
    have : Measurable fun p : ℝ × ℝ => F p.1 p.2 := by
      rw [hFeq]; unfold twoPhase_r twoPhase_g twoPhase_h twoPhase_t phaseA; fun_prop
    exact this.ennreal_ofReal
  set Q : ℝ → ℝ := fun φ => 4 * ‖twoPhase_h S u (Complex.exp (φ * Complex.I))‖ *
      ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ +
    2 * ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ *
      ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2 +
    2 * defectRatio S (Complex.exp (φ * Complex.I)) *
      ‖twoPhase_g S u (Complex.exp (φ * Complex.I))‖ ^ 2 with hQ
  set T2 : ℝ → ℝ := fun φ => ‖twoPhase_t S (Complex.exp (φ * Complex.I))‖ ^ 2 with hT2
  set bH : ℝ → ℝ := fun φ => ‖S 0 1‖ * defectRatio S (Complex.exp (φ * Complex.I)) with hbH
  have hbH0 : ∀ φ, 0 ≤ bH φ := fun φ => mul_nonneg (norm_nonneg _)
    (twoPhase_defect hT hS hϑ (Complex.norm_exp_ofReal_mul_I φ)).2.2.1
  have hT20 : ∀ φ, 0 ≤ T2 φ := fun φ => sq_nonneg _
  set Y : ℝ → ℝ := fun φ => 3 + 9 * T2 φ + 2 * bH φ + 2 * (T2 φ * bH φ) with hY
  have hmT2 : Measurable T2 := twoPhase_measurable_T S
  have hmbH : Measurable bH := measurable_const.mul (twoPhase_measurable_H S)
  have hI1 := twoPhase_T_integral hT hS hϑ hϑ2
  have hI3 : ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (bH φ) ≤
      ENNReal.ofReal (128 * Real.pi * L * 1) := by
    refine le_trans (le_of_eq (lintegral_congr fun φ => ?_)) (twoPhase_band hT hS hϑ hϑ2
      (s := 1) (by linarith))
    have hw : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    obtain ⟨-, -, hD2⟩ := twoPhase_gamma hT hS hϑ hw
    rw [Set.indicator_of_mem (show φ ∈ {φ : ℝ | ‖1 - S 1 1 * Complex.exp (φ * Complex.I)‖ <
      2 * 1} by simp only [Set.mem_ofPred_eq]; linarith)]
  have hI4 := twoPhase_band_sum hT hS hϑ hϑ2
  have hYint : ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (Y φ) ≤
      ENNReal.ofReal (1430 * Real.pi * L) := by
    calc ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (Y φ)
        = ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), (ENNReal.ofReal 3 +
            ENNReal.ofReal 9 * ENNReal.ofReal (T2 φ) + ENNReal.ofReal 2 * ENNReal.ofReal (bH φ) +
            ENNReal.ofReal 2 * ENNReal.ofReal (T2 φ * bH φ)) := by
          refine lintegral_congr fun φ => ?_
          have h1 := hT20 φ
          have h2 := hbH0 φ
          rw [hY]; simp only
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (q := T2 φ) (by norm_num),
            ENNReal.ofReal_mul (q := bH φ) (by norm_num),
            ENNReal.ofReal_mul (q := T2 φ * bH φ) (by norm_num)]
      _ = ENNReal.ofReal 3 * volume (Set.Ioc 0 (2 * Real.pi)) +
            ENNReal.ofReal 9 * (∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (T2 φ)) +
            ENNReal.ofReal 2 * (∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (bH φ)) +
            ENNReal.ofReal 2 * (∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
              ENNReal.ofReal (T2 φ * bH φ)) := by
          have m4 : Measurable fun φ => ENNReal.ofReal 2 * ENNReal.ofReal (T2 φ * bH φ) :=
            ((hmT2.mul hmbH).ennreal_ofReal).const_mul _
          have m3 : Measurable fun φ => ENNReal.ofReal 2 * ENNReal.ofReal (bH φ) :=
            hmbH.ennreal_ofReal.const_mul _
          have m2 : Measurable fun φ => ENNReal.ofReal 9 * ENNReal.ofReal (T2 φ) :=
            hmT2.ennreal_ofReal.const_mul _
          rw [lintegral_add_right _ m4, lintegral_add_right _ m3, lintegral_add_right _ m2,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal (2 * Real.pi) +
            ENNReal.ofReal 9 * ENNReal.ofReal (16 * Real.pi * L) +
            ENNReal.ofReal 2 * ENNReal.ofReal (128 * Real.pi * L * 1) +
            ENNReal.ofReal 2 * ENNReal.ofReal (512 * Real.pi * L) := by
          rw [Real.volume_Ioc, sub_zero]
          gcongr
      _ = ENNReal.ofReal (6 * Real.pi + 144 * Real.pi * L + 256 * Real.pi * L +
            1024 * Real.pi * L) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (1430 * Real.pi * L) := by
          apply ENNReal.ofReal_le_ofReal; nlinarith
  set I := ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ with hIdef
  have hmain : ENNReal.ofReal (‖S 0 1‖ * I) ≤
      ENNReal.ofReal (11440 * Real.pi ^ 2 * vecSq u * L ^ 2) := by
    calc ENNReal.ofReal (‖S 0 1‖ * I) = ENNReal.ofReal ‖S 0 1‖ * ENNReal.ofReal I :=
          ENNReal.ofReal_mul (norm_nonneg _)
      _ ≤ ENNReal.ofReal ‖S 0 1‖ * ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (F θ φ) := by
          gcongr
          calc ENNReal.ofReal I
              ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
                  ENNReal.ofReal (∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ) :=
                hofReal _ fun θ => intervalIntegral.integral_nonneg (by positivity)
                  fun φ _ => hF0 θ φ
            _ ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
                  ENNReal.ofReal (F θ φ) := lintegral_mono fun θ => hofReal _ (hF0 θ)
            _ = _ := lintegral_lintegral_swap hFm.aemeasurable
      _ ≤ ENNReal.ofReal ‖S 0 1‖ * ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (8 * Real.pi * L * Q φ) := by
          gcongr with φ
          exact twoPhase_z_integral hT hS hϑ hϑ2 u φ
      _ = ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (‖S 0 1‖ * (8 * Real.pi * L * Q φ)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun φ => ?_
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ ∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
            ENNReal.ofReal (8 * Real.pi * L * vecSq u) * ENNReal.ofReal (Y φ) := by
          refine lintegral_mono fun φ => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h := twoPhase_w_pointwise hT hS hϑ u φ
          have hc : 0 ≤ 8 * Real.pi * L := by positivity
          calc ‖S 0 1‖ * (8 * Real.pi * L * Q φ) = 8 * Real.pi * L * (‖S 0 1‖ * Q φ) := by ring
            _ ≤ 8 * Real.pi * L * (vecSq u * Y φ) := mul_le_mul_of_nonneg_left h hc
            _ = 8 * Real.pi * L * vecSq u * Y φ := by ring
      _ = ENNReal.ofReal (8 * Real.pi * L * vecSq u) *
            ∫⁻ φ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (Y φ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (8 * Real.pi * L * vecSq u) * ENNReal.ofReal (1430 * Real.pi * L) := by
          gcongr
      _ = ENNReal.ofReal (11440 * Real.pi ^ 2 * vecSq u * L ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hmain' : ‖S 0 1‖ * I ≤ 11440 * Real.pi ^ 2 * vecSq u * L ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain
  rw [twoPhaseMean]
  calc ‖S 0 1‖ * ((4 * Real.pi ^ 2)⁻¹ * I) = (4 * Real.pi ^ 2)⁻¹ * (‖S 0 1‖ * I) := by ring
    _ ≤ (4 * Real.pi ^ 2)⁻¹ * (11440 * Real.pi ^ 2 * vecSq u * L ^ 2) :=
        mul_le_mul_of_nonneg_left hmain' (by positivity)
    _ = 2860 * vecSq u * L ^ 2 := by field_simp; ring

/-! ### The statements of §39.3.1 -/

/-- (39.10): `H(w) ≤ C ϑ^{-2}` and `|c(1 - dw) + bw| H(w) ≤ C` on the unit circle,
`c = Δ₂₁/Δ₂₂`, `Δ = I - S^*S`. -/
theorem defect_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (ϑ : ℝ), Sᵀ = S → 0 < ϑ → ϑ ≤ 1 / 2 →
      (∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) → ∀ w : ℂ, ‖w‖ = 1 →
        defectRatio S w ≤ C / ϑ ^ 2 ∧
          ‖(1 - Sᴴ * S) 1 0 / (1 - Sᴴ * S) 1 1 * (1 - S 1 1 * w) + S 0 1 * w‖ *
            defectRatio S w ≤ C := by
  refine ⟨2, two_pos, fun S ϑ hT hϑ hϑ2 hS w hw => ?_⟩
  obtain ⟨-, -, -, hH2, hPH⟩ := twoPhase_defect hT hS hϑ hw
  refine ⟨hH2.trans ?_, hPH⟩
  rw [div_le_div_iff₀ hϑ (by positivity)]
  nlinarith

/-- (39.8): for complex symmetric `S` with `I - S^*S ⪰ ϑ I`, `0 < ϑ ≤ 1/2`,
`E |Im(v̄₁ v₂)| ≤ C ‖u‖² ϑ^{-2}` and `|b| E |Im(v̄₁ v₂)| ≤ C ‖u‖² 𝔩²`, `𝔩 = 1 + log(1/ϑ)`. -/
theorem two_phase :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (ϑ : ℝ), Sᵀ = S → 0 < ϑ → ϑ ≤ 1 / 2 →
      (∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) → ∀ u : Fin 2 → ℂ,
        twoPhaseMean S u ≤ C * vecSq u / ϑ ^ 2 ∧
          ‖S 0 1‖ * twoPhaseMean S u ≤ C * vecSq u * (1 + Real.log ϑ⁻¹) ^ 2 := by
  refine ⟨11440, by norm_num, fun S ϑ hT hϑ hϑ2 hS u => ⟨?_, ?_⟩⟩
  · have hU := twoPhase_vecSq_nonneg u
    calc twoPhaseMean S u ≤ 8 * vecSq u / ϑ ^ 2 := twoPhase_mean_le_sq hS hϑ (by linarith) u
      _ ≤ 11440 * vecSq u / ϑ ^ 2 := by gcongr; norm_num
  · refine (twoPhase_mean_le_log hT hS hϑ hϑ2 u).trans ?_
    have hU := twoPhase_vecSq_nonneg u
    have hl0 : 0 ≤ Real.log ϑ⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hϑ]; linarith)
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    have h20 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog : Real.log (2 / ϑ) = Real.log 2 + Real.log ϑ⁻¹ := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hϑ.ne')]
    have h1 : 1 + Real.log (2 / ϑ) ≤ 2 * (1 + Real.log ϑ⁻¹) := by rw [hlog]; linarith
    have h0 : 0 ≤ 1 + Real.log (2 / ϑ) := by rw [hlog]; linarith
    calc 2860 * vecSq u * (1 + Real.log (2 / ϑ)) ^ 2
        ≤ 2860 * vecSq u * (2 * (1 + Real.log ϑ⁻¹)) ^ 2 := by gcongr
      _ = 11440 * vecSq u * (1 + Real.log ϑ⁻¹) ^ 2 := by ring

end Anderson2D.Sampling
