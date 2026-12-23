module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Root quantile transport, §39.1.2

The increasing transport of a centred Gaussian to a nearby density on the line, its
displacement bound (39.3) and its push-forward.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

/-! ### The Gaussian distribution function `Φ(x) = ∫_{(-∞, x]} ρ` -/

private theorem quantileAux_Iic_add_Ioi {v : ℝ≥0} (hv : v ≠ 0) (u : ℝ) :
    (∫ s in Set.Iic u, gaussianPDFReal 0 v s) + ∫ s in Set.Ioi u, gaussianPDFReal 0 v s = 1 := by
  rw [intervalIntegral.integral_Iic_add_Ioi (integrable_gaussianPDFReal 0 v).integrableOn
    (integrable_gaussianPDFReal 0 v).integrableOn, integral_gaussianPDFReal_eq_one 0 hv]

private theorem quantileAux_Iic_mono {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ s, 0 ≤ f s)
    {x y : ℝ} (hxy : x ≤ y) : ∫ s in Set.Iic x, f s ≤ ∫ s in Set.Iic y, f s :=
  setIntegral_mono_set hf.integrableOn (ae_of_all _ fun s => h0 s)
    (ae_of_all _ (Set.Iic_subset_Iic.2 hxy))

private theorem quantileAux_Ioi_anti {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ s, 0 ≤ f s)
    {x y : ℝ} (hxy : x ≤ y) : ∫ s in Set.Ioi y, f s ≤ ∫ s in Set.Ioi x, f s :=
  setIntegral_mono_set hf.integrableOn (ae_of_all _ fun s => h0 s)
    (ae_of_all _ (Set.Ioi_subset_Ioi hxy))

private theorem quantileAux_cont {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous fun x => ∫ s in Set.Iic x, f s := by
  have h : ∀ x, ∫ s in Set.Iic x, f s = (∫ s in Set.Iic 0, f s) + ∫ s in (0 : ℝ)..x, f s := by
    intro x
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    ring
  rw [show (fun x => ∫ s in Set.Iic x, f s) = fun x =>
    (∫ s in Set.Iic 0, f s) + ∫ s in (0 : ℝ)..x, f s from funext h]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0)

private theorem quantileAux_Phi_strictMono {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono fun x => ∫ s in Set.Iic x, gaussianPDFReal 0 v s := by
  intro a b hab
  have hi := (integrable_gaussianPDFReal 0 v).integrableOn (s := Set.Iic a)
  have hi' := (integrable_gaussianPDFReal 0 v).integrableOn (s := Set.Iic b)
  have h := intervalIntegral.integral_Iic_sub_Iic hi hi'
  have hpos : 0 < ∫ s in a..b, gaussianPDFReal 0 v s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (integrable_gaussianPDFReal 0 v).intervalIntegrable
      (fun s _ => gaussianPDFReal_pos 0 v s hv) hab
  simp only
  linarith

private theorem quantileAux_Phi_pos {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < ∫ s in Set.Iic x, gaussianPDFReal 0 v s := by
  have h := quantileAux_Phi_strictMono hv (show x - 1 < x by linarith)
  have h0 : 0 ≤ ∫ s in Set.Iic (x - 1), gaussianPDFReal 0 v s :=
    setIntegral_nonneg measurableSet_Iic fun s _ => gaussianPDFReal_nonneg 0 v s
  simp only at h
  linarith

private theorem quantileAux_G_pos {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < ∫ s in Set.Ioi x, gaussianPDFReal 0 v s := by
  have h := quantileAux_Phi_strictMono hv (show x < x + 1 by linarith)
  have h1 := quantileAux_Iic_add_Ioi hv x
  have h2 := quantileAux_Iic_add_Ioi hv (x + 1)
  have h0 : 0 ≤ ∫ s in Set.Ioi (x + 1), gaussianPDFReal 0 v s :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => gaussianPDFReal_nonneg 0 v s
  simp only at h
  linarith

private theorem quantileAux_Phi_eq_cdf {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    ∫ s in Set.Iic x, gaussianPDFReal 0 v s = cdf (gaussianReal 0 v) x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun s _ => gaussianPDFReal_nonneg 0 v s)]

/-- The Gaussian tail bound behind the hazard-rate estimate of §39.1.2: the density at `s`
dominates `ρ(0)` times the smaller of the two tails at `s`. -/
private theorem quantileAux_mills {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ) :
    gaussianPDFReal 0 v 0 * min (∫ u in Set.Iic s, gaussianPDFReal 0 v u)
      (∫ u in Set.Ioi s, gaussianPDFReal 0 v u) ≤ gaussianPDFReal 0 v s := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hpt : ∀ u, 0 ≤ s * (u - s) →
      gaussianPDFReal 0 v 0 * gaussianPDFReal 0 v u ≤
        gaussianPDFReal 0 v s * gaussianPDFReal s v u := by
    intro u hu
    have key : ∀ m x, gaussianPDFReal m v x =
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v)) := fun _ _ => rfl
    rw [key, key, key, key]
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by positivity
    generalize (Real.sqrt (2 * Real.pi * v))⁻¹ = c at hc ⊢
    have hexp : Real.exp (-(u - 0) ^ 2 / (2 * v)) ≤
        Real.exp (-(s - 0) ^ 2 / (2 * v)) * Real.exp (-(u - s) ^ 2 / (2 * v)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    calc c * Real.exp (-(0 - 0) ^ 2 / (2 * v)) * (c * Real.exp (-(u - 0) ^ 2 / (2 * v)))
        = c * c * Real.exp (-(u - 0) ^ 2 / (2 * v)) := by
          rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
            mul_assoc]
      _ ≤ c * c * (Real.exp (-(s - 0) ^ 2 / (2 * v)) * Real.exp (-(u - s) ^ 2 / (2 * v))) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hc hc)
      _ = _ := by ring
  have hρ := integrable_gaussianPDFReal 0 v
  have hρs := integrable_gaussianPDFReal s v
  have h0 := (gaussianPDFReal_nonneg 0 v 0)
  have hs1 : ∀ t : Set ℝ, ∫ u in t, gaussianPDFReal s v u ≤ 1 := fun t => by
    rw [← integral_gaussianPDFReal_eq_one s hv]
    exact setIntegral_le_integral hρs (ae_of_all _ fun u => gaussianPDFReal_nonneg s v u)
  have hρs0 := gaussianPDFReal_nonneg 0 v s
  rcases le_total 0 s with hs | hs
  · calc gaussianPDFReal 0 v 0 * min (∫ u in Set.Iic s, gaussianPDFReal 0 v u)
          (∫ u in Set.Ioi s, gaussianPDFReal 0 v u)
          ≤ gaussianPDFReal 0 v 0 * ∫ u in Set.Ioi s, gaussianPDFReal 0 v u :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) h0
      _ = ∫ u in Set.Ioi s, gaussianPDFReal 0 v 0 * gaussianPDFReal 0 v u :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ u in Set.Ioi s, gaussianPDFReal 0 v s * gaussianPDFReal s v u :=
            setIntegral_mono_on (hρ.const_mul _).integrableOn (hρs.const_mul _).integrableOn
              measurableSet_Ioi fun u hu =>
                hpt u (mul_nonneg hs (sub_nonneg.2 (le_of_lt (Set.mem_Ioi.1 hu))))
      _ = gaussianPDFReal 0 v s * ∫ u in Set.Ioi s, gaussianPDFReal s v u :=
            integral_const_mul _ _
      _ ≤ gaussianPDFReal 0 v s * 1 := mul_le_mul_of_nonneg_left (hs1 _) hρs0
      _ = gaussianPDFReal 0 v s := mul_one _
  · calc gaussianPDFReal 0 v 0 * min (∫ u in Set.Iic s, gaussianPDFReal 0 v u)
          (∫ u in Set.Ioi s, gaussianPDFReal 0 v u)
          ≤ gaussianPDFReal 0 v 0 * ∫ u in Set.Iic s, gaussianPDFReal 0 v u :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) h0
      _ = ∫ u in Set.Iic s, gaussianPDFReal 0 v 0 * gaussianPDFReal 0 v u :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ u in Set.Iic s, gaussianPDFReal 0 v s * gaussianPDFReal s v u :=
            setIntegral_mono_on (hρ.const_mul _).integrableOn (hρs.const_mul _).integrableOn
              measurableSet_Iic fun u hu =>
                hpt u (mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.2 (Set.mem_Iic.1 hu)))
      _ = gaussianPDFReal 0 v s * ∫ u in Set.Iic s, gaussianPDFReal s v u :=
            integral_const_mul _ _
      _ ≤ gaussianPDFReal 0 v s * 1 := mul_le_mul_of_nonneg_left (hs1 _) hρs0
      _ = gaussianPDFReal 0 v s := mul_one _

/-- On an interval `[a, b]` where both tails of `ρ` stay above `K > 0`, a mass bound
`Φ(b) - Φ(a) ≤ 2 δ K` forces `b - a ≤ 2 δ / ρ(0)`. -/
private theorem quantileAux_core {v : ℝ≥0} (hv : v ≠ 0) {a b K δ : ℝ} (hab : a ≤ b)
    (hK : 0 < K) (hKa : K ≤ ∫ s in Set.Iic a, gaussianPDFReal 0 v s)
    (hKb : K ≤ ∫ s in Set.Ioi b, gaussianPDFReal 0 v s)
    (hint : (∫ s in Set.Iic b, gaussianPDFReal 0 v s) - ∫ s in Set.Iic a, gaussianPDFReal 0 v s
      ≤ 2 * δ * K) :
    b - a ≤ 2 * δ / gaussianPDFReal 0 v 0 := by
  have hρ := integrable_gaussianPDFReal 0 v
  have hρ0 := gaussianPDFReal_pos 0 v 0 hv
  have hlow : (b - a) * (gaussianPDFReal 0 v 0 * K) ≤
      (∫ s in Set.Iic b, gaussianPDFReal 0 v s) - ∫ s in Set.Iic a, gaussianPDFReal 0 v s := by
    rw [intervalIntegral.integral_Iic_sub_Iic hρ.integrableOn hρ.integrableOn]
    have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hρ.intervalIntegrable
      (fun s hs => (show gaussianPDFReal 0 v 0 * K ≤ gaussianPDFReal 0 v s from
        (mul_le_mul_of_nonneg_left (le_min (hKa.trans (quantileAux_Iic_mono hρ
          (gaussianPDFReal_nonneg 0 v) hs.1)) (hKb.trans (quantileAux_Ioi_anti hρ
          (gaussianPDFReal_nonneg 0 v) hs.2))) hρ0.le).trans (quantileAux_mills hv s)))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [le_div_iff₀ hρ0]
  have h2 : (b - a) * gaussianPDFReal 0 v 0 * K ≤ 2 * δ * K := by nlinarith
  exact le_of_mul_le_mul_right h2 hK

/-- Every value in `(0, 1)` is taken by the Gaussian distribution function. -/
private theorem quantileAux_Phi_surj {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ x, ∫ s in Set.Iic x, gaussianPDFReal 0 v s = c := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := gaussianReal 0 v)).eventually
    (gt_mem_nhds hc0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := gaussianReal 0 v)).eventually
    (lt_mem_nhds hc1)).exists
  rw [← quantileAux_Phi_eq_cdf hv] at ha hb
  obtain ⟨x, hx⟩ := intermediate_value_univ a b
    (quantileAux_cont (integrable_gaussianPDFReal 0 v)) ⟨ha.le, hb.le⟩
  exact ⟨x, hx⟩

/-! ### The perturbed distribution function `Φ_W(u) = ∫_{(-∞, u]} W ρ` -/

private theorem quantileAux_W_bounds {W : ℝ → ℝ} {δ : ℝ} (hWb : ∀ s, |W s - 1| ≤ δ)
    (hδ2 : δ ≤ 1 / 2) (s : ℝ) : 1 / 2 ≤ W s ∧ W s ≤ 3 / 2 := by
  have := abs_le.1 (hWb s)
  constructor <;> linarith

private theorem quantileAux_W_int {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    Integrable fun s => W s * gaussianPDFReal 0 v s :=
  (integrable_gaussianPDFReal 0 v).bdd_mul (c := 3 / 2) hW.aestronglyMeasurable
    (ae_of_all _ fun s => by
      have := quantileAux_W_bounds hWb hδ2 s
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith)

private theorem quantileAux_W_nonneg {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ}
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) (s : ℝ) :
    0 ≤ W s * gaussianPDFReal 0 v s :=
  mul_nonneg (by linarith [(quantileAux_W_bounds hWb hδ2 s).1]) (gaussianPDFReal_nonneg 0 v s)

private theorem quantileAux_D_eq {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) (t : Set ℝ) :
    (∫ s in t, W s * gaussianPDFReal 0 v s) - ∫ s in t, gaussianPDFReal 0 v s =
      ∫ s in t, (W s - 1) * gaussianPDFReal 0 v s := by
  rw [← integral_sub (quantileAux_W_int hW hWb hδ2).integrableOn
    (integrable_gaussianPDFReal 0 v).integrableOn]
  congr 1
  ext s
  ring

private theorem quantileAux_D_le {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ}
    (hWb : ∀ s, |W s - 1| ≤ δ) (t : Set ℝ) :
    |∫ s in t, (W s - 1) * gaussianPDFReal 0 v s| ≤ δ * ∫ s in t, gaussianPDFReal 0 v s := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_gaussianPDFReal 0 v).const_mul δ).integrableOn (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v s)]
  exact mul_le_mul_of_nonneg_right (hWb s) (gaussianPDFReal_nonneg 0 v s)

private theorem quantileAux_D_int {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    Integrable fun s => (W s - 1) * gaussianPDFReal 0 v s := by
  have := (quantileAux_W_int (v := v) hW hWb hδ2).sub (integrable_gaussianPDFReal 0 v)
  refine this.congr (ae_of_all _ fun s => ?_)
  simp only [Pi.sub_apply]
  ring

/-- The relative change of the left tail: `|Φ_W(u) - Φ(u)| ≤ δ Φ(u)`. -/
private theorem quantileAux_left {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) (u : ℝ) :
    |(∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s) - ∫ s in Set.Iic u, gaussianPDFReal 0 v s|
      ≤ δ * ∫ s in Set.Iic u, gaussianPDFReal 0 v s := by
  rw [quantileAux_D_eq hW hWb hδ2]
  exact quantileAux_D_le hWb _

/-- The relative change of the right tail: `|Φ_W(u) - Φ(u)| ≤ δ (1 - Φ(u))`, from the
mean-zero condition. -/
private theorem quantileAux_right {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hW0 : ∫ s, (W s - 1) * gaussianPDFReal 0 v s = 0) (u : ℝ) :
    |(∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s) - ∫ s in Set.Iic u, gaussianPDFReal 0 v s|
      ≤ δ * ∫ s in Set.Ioi u, gaussianPDFReal 0 v s := by
  have hi := quantileAux_D_int (v := v) hW hWb hδ2
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := u) hi.integrableOn hi.integrableOn
  rw [hW0] at hsplit
  rw [quantileAux_D_eq hW hWb hδ2, show (∫ s in Set.Iic u, (W s - 1) * gaussianPDFReal 0 v s) =
    -∫ s in Set.Ioi u, (W s - 1) * gaussianPDFReal 0 v s by linarith, abs_neg]
  exact quantileAux_D_le hWb _

/-- For `x ≤ y`: `Φ(y) - Φ(x) ≤ 2 (Φ_W(y) - Φ_W(x))`, since `W ≥ 1/2`. -/
private theorem quantileAux_incr {v : ℝ≥0} {W : ℝ → ℝ} {δ : ℝ} (hW : Measurable W)
    (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) {x y : ℝ} (hxy : x ≤ y) :
    (∫ s in Set.Iic y, gaussianPDFReal 0 v s) - ∫ s in Set.Iic x, gaussianPDFReal 0 v s ≤
      2 * ((∫ s in Set.Iic y, W s * gaussianPDFReal 0 v s) -
        ∫ s in Set.Iic x, W s * gaussianPDFReal 0 v s) := by
  have hρ := integrable_gaussianPDFReal 0 v
  have hWi := quantileAux_W_int (v := v) hW hWb hδ2
  have hf : Integrable fun s => W s * gaussianPDFReal 0 v s - 2⁻¹ * gaussianPDFReal 0 v s :=
    hWi.sub (hρ.const_mul _)
  have hmono := quantileAux_Iic_mono hf (fun s => by
    have := quantileAux_W_bounds hWb hδ2 s
    have := gaussianPDFReal_nonneg 0 v s
    nlinarith) hxy
  rw [integral_sub hWi.integrableOn (hρ.const_mul _).integrableOn,
    integral_sub hWi.integrableOn (hρ.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul] at hmono
  linarith

private theorem quantileAux_W_strictMono {v : ℝ≥0} (hv : v ≠ 0) {W : ℝ → ℝ} {δ : ℝ}
    (hW : Measurable W) (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    StrictMono fun u => ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s := by
  intro a b hab
  have h1 := quantileAux_Phi_strictMono hv hab
  have h2 := quantileAux_incr (v := v) hW hWb hδ2 hab.le
  simp only at h1 ⊢
  linarith

/-- Every value in `(0, 1)` is taken by `Φ_W`. -/
private theorem quantileAux_W_surj {v : ℝ≥0} (hv : v ≠ 0) {W : ℝ → ℝ} {δ : ℝ}
    (hW : Measurable W) (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hW0 : ∫ s, (W s - 1) * gaussianPDFReal 0 v s = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ y, ∫ s in Set.Iic y, W s * gaussianPDFReal 0 v s = c := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := gaussianReal 0 v)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 2 / 3 * c by linarith))).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := gaussianReal 0 v)).eventually
    (lt_mem_nhds (show 1 - 2 / 3 * (1 - c) < (1 : ℝ) by linarith))).exists
  rw [← quantileAux_Phi_eq_cdf hv] at ha hb
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hWb 0)
  have ha' := abs_le.1 (quantileAux_left (v := v) hW hWb hδ2 a)
  have hb' := abs_le.1 (quantileAux_right (v := v) hW hWb hδ2 hW0 b)
  have hΦa := quantileAux_Phi_pos hv a
  have hGb := quantileAux_G_pos hv b
  have hsum := quantileAux_Iic_add_Ioi hv b
  have hA : ∫ s in Set.Iic a, W s * gaussianPDFReal 0 v s ≤ c := by nlinarith
  have hB : c ≤ ∫ s in Set.Iic b, W s * gaussianPDFReal 0 v s := by nlinarith
  obtain ⟨y, hy⟩ := intermediate_value_univ a b
    (quantileAux_cont (quantileAux_W_int (v := v) hW hWb hδ2)) ⟨hA, hB⟩
  exact ⟨y, hy⟩

/-- `Φ_W` at the infimum defining the transport equals `Φ(x)`. -/
private theorem quantileAux_sInf {v : ℝ≥0} (hv : v ≠ 0) {W : ℝ → ℝ} {δ : ℝ}
    (hW : Measurable W) (hWb : ∀ s, |W s - 1| ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hW0 : ∫ s, (W s - 1) * gaussianPDFReal 0 v s = 0) (x : ℝ) :
    ∫ s in Set.Iic (sInf {u : ℝ | ∫ s in Set.Iic x, gaussianPDFReal 0 v s ≤
      ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s}), W s * gaussianPDFReal 0 v s =
      ∫ s in Set.Iic x, gaussianPDFReal 0 v s := by
  have hc0 := quantileAux_Phi_pos hv x
  have hc1 : ∫ s in Set.Iic x, gaussianPDFReal 0 v s < 1 := by
    linarith [quantileAux_G_pos hv x, quantileAux_Iic_add_Ioi hv x]
  obtain ⟨y, hy⟩ := quantileAux_W_surj hv hW hWb hδ2 hW0 hc0 hc1
  have hset : {u : ℝ | ∫ s in Set.Iic x, gaussianPDFReal 0 v s ≤
      ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s} = Set.Ici y := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [← hy]
    exact (quantileAux_W_strictMono hv hW hWb hδ2).le_iff_le
  rw [hset, csInf_Ici, hy]

/-- Root quantile transport: `T x = inf {u | Φ(x) ≤ Φ_W(u)}`, with `Φ` the distribution function
of `N(0, M⁻¹)` and `Φ_W` that of the density `W ρ`. -/
def rootTransport (M : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {u : ℝ | ∫ s in Set.Iic x, gaussianPDFReal 0 (Real.toNNReal M⁻¹) s ≤
    ∫ s in Set.Iic u, W s * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s}

/-- (39.3) on one root line: for `|W - 1| ≤ δ ≤ 1/2` with `∫ (W - 1) ρ = 0`, the
increasing transport of `N(0, M⁻¹)` to `W ρ` moves points by at most `4 √(π/2) δ/√M`. -/
theorem quantile_transport (M δ : ℝ) (hM : 0 < M) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (W : ℝ → ℝ)
    (hW : Measurable W) (hWb : ∀ s, |W s - 1| ≤ δ)
    (hW0 : ∫ s, (W s - 1) * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s = 0) :
    (∀ x, |rootTransport M W x - x| ≤ 4 * Real.sqrt (Real.pi / 2) * δ / Real.sqrt M) ∧
    (gaussianReal 0 (Real.toNNReal M⁻¹)).map (rootTransport M W) =
      volume.withDensity fun s =>
        ENNReal.ofReal (W s * gaussianPDFReal 0 (Real.toNNReal M⁻¹) s) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact inv_pos.2 hM
  have hvM : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) = M⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hM.le)
  set v := Real.toNNReal M⁻¹ with hvdef
  have hT : ∀ x, ∫ s in Set.Iic (rootTransport M W x), W s * gaussianPDFReal 0 v s =
      ∫ s in Set.Iic x, gaussianPDFReal 0 v s := fun x => quantileAux_sInf hv hW hWb hδ2 hW0 x
  have hL := fun u => abs_le.1 (quantileAux_left (v := v) hW hWb hδ2 u)
  have hR := fun u => abs_le.1 (quantileAux_right (v := v) hW hWb hδ2 hW0 u)
  have hsum := quantileAux_Iic_add_Ioi hv
  have hΦ := quantileAux_Phi_pos hv
  have hG := quantileAux_G_pos hv
  have hρ0 : gaussianPDFReal 0 v 0 = (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    simp [gaussianPDFReal]
  have hconst : 2 * δ / gaussianPDFReal 0 v 0 =
      4 * Real.sqrt (Real.pi / 2) * δ / Real.sqrt M := by
    have h1 : Real.sqrt (2 * Real.pi * M⁻¹) = Real.sqrt (2 * Real.pi) / Real.sqrt M := by
      rw [← div_eq_mul_inv, Real.sqrt_div (by positivity)]
    have h2 : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hρ0, div_inv_eq_mul, hvM, h1, h2]
    ring
  refine ⟨fun x => ?_, ?_⟩
  · rw [← hconst]
    have hy := hT x
    rcases le_total x (rootTransport M W x) with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      have hinc := quantileAux_incr (v := v) hW hWb hδ2 hxy
      have hLx := hL x
      have hRy := hR (rootTransport M W x)
      refine quantileAux_core hv hxy (lt_min (hΦ x) (hG _)) (min_le_left _ _)
        (min_le_right _ _) ?_
      rcases le_total (∫ s in Set.Iic x, gaussianPDFReal 0 v s)
          (∫ s in Set.Ioi (rootTransport M W x), gaussianPDFReal 0 v s) with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        nlinarith [mul_nonneg hδ (hG (rootTransport M W x)).le]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      have hinc := quantileAux_incr (v := v) hW hWb hδ2 hxy
      have hLy := hL (rootTransport M W x)
      have hRx := hR x
      refine quantileAux_core hv hxy (lt_min (hΦ _) (hG x)) (min_le_left _ _)
        (min_le_right _ _) ?_
      rcases le_total (∫ s in Set.Iic (rootTransport M W x), gaussianPDFReal 0 v s)
          (∫ s in Set.Ioi x, gaussianPDFReal 0 v s) with h | h
      · rw [min_eq_left h]
        nlinarith [mul_nonneg hδ (hΦ (rootTransport M W x)).le]
      · rw [min_eq_right h]
        linarith
  · have hWmono := quantileAux_W_strictMono hv hW hWb hδ2
    have hΦmono := quantileAux_Phi_strictMono hv
    have hTmono : Monotone (rootTransport M W) := fun x x' hxx' => by
      have e : rootTransport M W x ≤ rootTransport M W x' ↔
          ∫ s in Set.Iic (rootTransport M W x), W s * gaussianPDFReal 0 v s ≤
            ∫ s in Set.Iic (rootTransport M W x'), W s * gaussianPDFReal 0 v s :=
        hWmono.le_iff_le.symm
      rw [e, hT, hT]
      exact hΦmono.monotone hxx'
    refine Measure.ext_of_Iic _ _ fun u => ?_
    rw [Measure.map_apply hTmono.measurable measurableSet_Iic,
      withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal (quantileAux_W_int hW hWb hδ2).integrableOn
        (ae_of_all _ (quantileAux_W_nonneg hWb hδ2))]
    have hLu := hL u
    have hRu := hR u
    have hsu := hsum u
    have hΦu := hΦ u
    have hGu := hG u
    have hc0 : 0 < ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s := by nlinarith
    have hc1 : ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s < 1 := by nlinarith
    obtain ⟨x₀, hx₀⟩ := quantileAux_Phi_surj hv hc0 hc1
    have hpre : rootTransport M W ⁻¹' Set.Iic u = Set.Iic x₀ := by
      ext x
      have e1 : rootTransport M W x ≤ u ↔
          ∫ s in Set.Iic (rootTransport M W x), W s * gaussianPDFReal 0 v s ≤
            ∫ s in Set.Iic u, W s * gaussianPDFReal 0 v s :=
        hWmono.le_iff_le.symm
      have e2 : x ≤ x₀ ↔ ∫ s in Set.Iic x, gaussianPDFReal 0 v s ≤
          ∫ s in Set.Iic x₀, gaussianPDFReal 0 v s :=
        hΦmono.le_iff_le.symm
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [e1, e2, hT, hx₀]
    rw [hpre, gaussianReal_apply_eq_integral 0 hv, hx₀]

end Anderson2D.Sampling
