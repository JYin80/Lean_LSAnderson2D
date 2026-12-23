module

public import Anderson2D.Scatter.Haar

/-!
# Angular moments of a truncated Cauchy closure, §37.2.2

The cutoff of the shift law, the truncated Cauchy law, and the bounds (37.6) on `U = ϖγ` with the
bounds on `μ`, `𝖤|γ|^2` and `𝖤|γ|^4`, uniform in the aperture once `β/Λ` is small.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

/-- A cutoff `χ` of (37.3): even, Lipschitz, nonincreasing on `[0, ∞)`,
one on `[-1/2, 1/2]`, zero outside `[-1, 1]`. -/
def IsShiftCutoff (χ : ℝ → ℝ) : Prop :=
  (∀ y, χ (-y) = χ y) ∧ (∃ K, LipschitzWith K χ) ∧ AntitoneOn χ (Set.Ici 0) ∧
    (∀ y, |y| ≤ 1 / 2 → χ y = 1) ∧ (∀ y, 1 < |y| → χ y = 0)

/-- The truncated Cauchy law `ν_b` of (37.3) with cutoff `A`. -/
def shiftLaw (χ : ℝ → ℝ) (A : ℝ) (b : NNReal) : Measure ℝ :=
  let μ := (cauchyMeasure 0 b).withDensity (fun y => ENNReal.ofReal (χ (y / A)))
  (μ Set.univ)⁻¹ • μ

section Cutoff

variable {χ : ℝ → ℝ}

/-- A cutoff is even: `χ(|y|) = χ(y)`. -/
private theorem ang_chi_abs (hχ : IsShiftCutoff χ) (y : ℝ) : χ |y| = χ y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, hχ.1]

/-- A cutoff vanishes on `|y| ≥ 1`. -/
private theorem ang_chi_eq_zero (hχ : IsShiftCutoff χ) {y : ℝ} (hy : 1 ≤ |y|) : χ y = 0 := by
  rcases hy.lt_or_eq with hy | hy
  · exact hχ.2.2.2.2 y hy
  obtain ⟨K, hK⟩ := hχ.2.1
  by_contra hne
  have hpos : 0 < |χ y| := abs_pos.2 hne
  set ε := |χ y| / (2 * ((K : ℝ) + 1)) with hε_def
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hε : 0 < ε := by positivity
  have h1 : χ (y * (1 + ε)) = 0 := by
    apply hχ.2.2.2.2
    rw [abs_mul, ← hy, abs_of_pos (by linarith)]
    linarith
  have h2 := hK.dist_le_mul y (y * (1 + ε))
  rw [h1, Real.dist_eq, Real.dist_eq, sub_zero,
    show y - y * (1 + ε) = -(y * ε) by ring, abs_neg, abs_mul, ← hy, abs_of_pos hε, one_mul] at h2
  have h3 : (K : ℝ) * ε < |χ y| := by
    rw [hε_def, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- A cutoff takes values in `[0, 1]`. -/
private theorem ang_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  rw [← ang_chi_abs hχ y]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [ang_chi_eq_zero hχ (by rw [abs_of_nonneg h2]; linarith [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- A cutoff is measurable. -/
private theorem ang_chi_measurable (hχ : IsShiftCutoff χ) : Measurable χ := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact hK.continuous.measurable

end Cutoff

section Law

variable {χ : ℝ → ℝ}

/-- The normalization `Z = ∫ χ(y/Λ) dCauchy(0, β)` of the law (37.3). -/
def angular_Z (χ : ℝ → ℝ) (Λ : ℝ) (b : NNReal) : ℝ := ∫ y, χ (y / Λ) ∂(cauchyMeasure 0 b)

/-- The weight `χ(y/Λ)` is integrable under the Cauchy law. -/
private theorem ang_chi_integrable (hχ : IsShiftCutoff χ) (Λ : ℝ) (b : NNReal) :
    Integrable (fun y => χ (y / Λ)) (cauchyMeasure 0 b) :=
  Integrable.of_bound
    ((ang_chi_measurable hχ).comp (measurable_id.div_const Λ)).aestronglyMeasurable
    1 (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ang_chi_mem hχ _).1]
      exact (ang_chi_mem hχ _).2)

/-- Integrals under the law (37.3): `∫ f dν = Z⁻¹ ∫ χ(y/Λ) f(y) dCauchy(0, β)`. -/
private theorem ang_shiftLaw_integral (hχ : IsShiftCutoff χ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Λ : ℝ) (b : NNReal) (f : ℝ → E) :
    ∫ y, f y ∂(shiftLaw χ Λ b) =
      (angular_Z χ Λ b)⁻¹ • ∫ y, χ (y / Λ) • f y ∂(cauchyMeasure 0 b) := by
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / Λ)) :=
    ENNReal.measurable_ofReal.comp ((ang_chi_measurable hχ).comp (measurable_id.div_const Λ))
  have hZ : 0 ≤ angular_Z χ Λ b := integral_nonneg fun y => (ang_chi_mem hχ _).1
  unfold shiftLaw
  simp only
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (ang_chi_integrable hχ Λ b)
      (ae_of_all _ fun y => (ang_chi_mem hχ _).1), ENNReal.toReal_inv]
  change (ENNReal.ofReal (angular_Z χ Λ b)).toReal⁻¹ • _ = _
  rw [ENNReal.toReal_ofReal hZ]
  congr 1
  congr 1
  ext y
  rw [ENNReal.toReal_ofReal (ang_chi_mem hχ _).1]

/-- The phase `z = (y + iβ)/(y − iβ)` in coordinates. -/
private theorem ang_closePhase_re_im (β y : ℝ) :
    (closePhase β y).re = (y ^ 2 - β ^ 2) / (y ^ 2 + β ^ 2) ∧
      (closePhase β y).im = 2 * β * y / (y ^ 2 + β ^ 2) := by
  simp only [closePhase, Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- The weight `χ(y/Λ)` as a function of the phase `z = (y + iβ)/(y − iβ)`,
set to `0` at `z = 1`. -/
def angular_kc (χ : ℝ → ℝ) (β Λ : ℝ) (z : ℂ) : ℝ :=
  if z.re = 1 then 0 else χ (β * z.im / (1 - z.re) / Λ)

/-- `y = β Im z/(1 − Re z)` inverts the phase. -/
private theorem ang_kc_closePhase {β : ℝ} (hβ : 0 < β) (Λ y : ℝ) :
    angular_kc χ β Λ (closePhase β y) = χ (y / Λ) := by
  obtain ⟨hre, him⟩ := ang_closePhase_re_im β y
  have hpos : 0 < y ^ 2 + β ^ 2 := by positivity
  have hne : (closePhase β y).re ≠ 1 := by
    rw [hre]
    intro h
    rw [div_eq_one_iff_eq hpos.ne'] at h
    nlinarith
  simp only [angular_kc, hne, ↓reduceIte]
  rw [hre, him]
  congr 1
  field_simp
  ring

/-- The weight in the angle `φ` of `z = e^{iφ}`. -/
def angular_k (χ : ℝ → ℝ) (β Λ φ : ℝ) : ℝ := angular_kc χ β Λ (Complex.exp (φ * Complex.I))

/-- `k(φ) = χ(β sin φ/((1 − cos φ)Λ))`, and `k(φ) = 0` when `cos φ = 1`. -/
private theorem ang_k_eq (β Λ φ : ℝ) :
    angular_k χ β Λ φ =
      if Real.cos φ = 1 then 0 else χ (β * Real.sin φ / (1 - Real.cos φ) / Λ) := by
  rw [angular_k, angular_kc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Integrals under the law (37.3) on the circle: with `z = e^{iφ}`,
`∫ F(z) dν = Z⁻¹ (2π)⁻¹ ∫₀^{2π} k(φ) F(e^{iφ}) dφ`. -/
private theorem ang_transport (hχ : IsShiftCutoff χ) {β : ℝ} (hβ : 0 < β) (Λ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) :
    ∫ y, F (closePhase β y) ∂(shiftLaw χ Λ β.toNNReal) =
      (angular_Z χ Λ β.toNNReal)⁻¹ • ((2 * Real.pi)⁻¹ •
        ∫ φ in (0 : ℝ)..(2 * Real.pi), angular_k χ β Λ φ • F (Complex.exp (φ * Complex.I))) := by
  simp only [angular_k]
  rw [ang_shiftLaw_integral hχ, ← haar_closePhase_integral hβ (fun z => angular_kc χ β Λ z • F z)]
  congr 1
  congr 1
  ext y
  rw [ang_kc_closePhase hβ]

/-- The normalization on the circle: `Z = (2π)⁻¹ ∫₀^{2π} k(φ) dφ`. -/
private theorem ang_Z_eq {β : ℝ} (hβ : 0 < β) (Λ : ℝ) :
    angular_Z χ Λ β.toNNReal =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), angular_k χ β Λ φ := by
  simp only [angular_k]
  rw [angular_Z, ← smul_eq_mul, ← haar_closePhase_integral hβ (angular_kc χ β Λ)]
  congr 1
  ext y
  rw [ang_kc_closePhase hβ]

/-- Rotation invariance of the Haar measure:
`∫₀^{2π} G(e^{iφ}) dφ = ∫_{-π}^{π} G(e^{i(θ-α)}) dθ`. -/
private theorem ang_rotate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℂ → E)
    (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), G (Complex.exp (φ * Complex.I)) =
      ∫ θ in (-Real.pi)..Real.pi, G (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)) := by
  have hp : Function.Periodic (fun φ : ℝ => G (Complex.exp (φ * Complex.I))) (2 * Real.pi) := by
    intro φ
    simp only
    congr 1
    have := Complex.exp_mul_I_periodic (φ : ℂ)
    push_cast
    exact this
  rw [intervalIntegral.integral_comp_sub_right (fun φ : ℝ => G (Complex.exp (φ * Complex.I))) α]
  have h := hp.intervalIntegral_add_eq (-Real.pi - α) 0
  rw [zero_add, show -Real.pi - α + 2 * Real.pi = Real.pi - α by ring] at h
  rw [h]

end Law

section Weight

variable {χ : ℝ → ℝ}

/-- `0 ≤ k(φ) ≤ 1`. -/
private theorem ang_k_mem (hχ : IsShiftCutoff χ) (β Λ φ : ℝ) :
    0 ≤ angular_k χ β Λ φ ∧ angular_k χ β Λ φ ≤ 1 := by
  rw [ang_k_eq]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ang_chi_mem hχ _

/-- `k` is measurable. -/
private theorem ang_k_measurable (hχ : IsShiftCutoff χ) (β Λ : ℝ) :
    Measurable (angular_k χ β Λ) := by
  have : angular_k χ β Λ = fun φ =>
      if Real.cos φ = 1 then 0 else χ (β * Real.sin φ / (1 - Real.cos φ) / Λ) := by
    ext φ
    rw [ang_k_eq]
  rw [this]
  exact Measurable.ite (measurableSet_eq_fun Real.measurable_cos measurable_const) measurable_const
    ((ang_chi_measurable hχ).comp (by fun_prop))

/-- `k` has period `2π`. -/
private theorem ang_k_periodic (β Λ : ℝ) : Function.Periodic (angular_k χ β Λ) (2 * Real.pi) := by
  intro φ
  simp only [angular_k]
  congr 1
  have := Complex.exp_mul_I_periodic (φ : ℂ)
  push_cast
  exact this

/-- `k` is even. -/
private theorem ang_k_neg (hχ : IsShiftCutoff χ) (β Λ φ : ℝ) :
    angular_k χ β Λ (-φ) = angular_k χ β Λ φ := by
  rw [ang_k_eq, ang_k_eq, Real.cos_neg, Real.sin_neg, mul_neg, neg_div, neg_div, hχ.1]

/-- `k(φ) = 1` for `20β/Λ ≤ |φ| ≤ π`: the deletion lies in an arc of radius `20β/Λ` at `1`. -/
private theorem ang_k_eq_one_of_le_pi (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    {φ : ℝ} (hφ : 20 * (β / Λ) ≤ |φ|) (hφπ : |φ| ≤ Real.pi) : angular_k χ β Λ φ = 1 := by
  have hw : 0 < β / Λ := div_pos hβ hΛ
  have hφ0 : 0 < |φ| := lt_of_lt_of_le (by positivity) hφ
  have hc := Real.cos_le_one_sub_mul_cos_sq hφπ
  have hπ4 := Real.pi_le_four
  have hπ0 := Real.pi_pos
  have hsq : φ ^ 2 / 8 ≤ 1 - Real.cos φ := by
    have h1 : 2 / Real.pi ^ 2 * φ ^ 2 ≥ φ ^ 2 / 8 := by
      have hπ2 : Real.pi ^ 2 ≤ 16 := by nlinarith
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hπ2 (sq_nonneg φ)]
    linarith
  have hφ2 : 0 < φ ^ 2 := by rw [← sq_abs]; positivity
  have h1c : 0 < 1 - Real.cos φ := by linarith
  have hne : ¬ Real.cos φ = 1 := by linarith
  rw [ang_k_eq]
  simp only [hne, ↓reduceIte]
  apply hχ.2.2.2.1
  rw [abs_div, abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hΛ, abs_of_pos h1c, div_div,
    div_le_iff₀ (by positivity)]
  have hs := Real.abs_sin_le_abs (x := φ)
  have hβΛ : 20 * β ≤ |φ| * Λ := by
    have h := mul_le_mul_of_nonneg_right hφ hΛ.le
    rwa [show 20 * (β / Λ) * Λ = 20 * β by field_simp] at h
  have habs : φ ^ 2 = |φ| * |φ| := by rw [← sq, sq_abs]
  nlinarith [abs_nonneg (Real.sin φ), mul_le_mul_of_nonneg_left hs hβ.le]

/-- `k(φ) = 1` for `20β/Λ ≤ |φ| ≤ 2π − 20β/Λ`. -/
private theorem ang_k_eq_one (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    {φ : ℝ} (hφ : 20 * (β / Λ) ≤ |φ|) (hφπ : |φ| ≤ 2 * Real.pi - 20 * (β / Λ)) :
    angular_k χ β Λ φ = 1 := by
  have hw : 0 < β / Λ := div_pos hβ hΛ
  rcases le_or_gt |φ| Real.pi with h | h
  · exact ang_k_eq_one_of_le_pi hχ hβ hΛ hφ h
  rcases le_or_gt 0 φ with h0 | h0
  · rw [abs_of_nonneg h0] at hφ hφπ h
    rw [← (ang_k_periodic β Λ).sub_eq φ]
    apply ang_k_eq_one_of_le_pi hχ hβ hΛ <;> rw [abs_of_neg (by linarith)] <;> linarith
  · rw [abs_of_neg h0] at hφ hφπ h
    rw [← ang_k_periodic β Λ φ]
    apply ang_k_eq_one_of_le_pi hχ hβ hΛ <;> rw [abs_of_pos (by linarith)] <;> linarith

/-- On `[0, π)`, `k(x) = χ(w / max(tan(x/2), w))` with `w = β/Λ`. -/
private theorem ang_k_tan (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) {x : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x < Real.pi) :
    angular_k χ β Λ x = χ (β / Λ / max (Real.tan (x / 2)) (β / Λ)) := by
  have hw : 0 < β / Λ := div_pos hβ hΛ
  rcases hx0.eq_or_lt with h | h
  · subst h
    rw [ang_k_eq]
    simp only [Real.cos_zero, ↓reduceIte]
    rw [zero_div, Real.tan_zero, max_eq_right hw.le, div_self hw.ne',
      ang_chi_eq_zero hχ (by norm_num)]
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : 0 < Real.tan (x / 2) := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hsx : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hcx : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (x / 2)]
    ring_nf
  have hne : Real.cos x ≠ 1 := by
    intro h1
    rw [h1, sub_self] at hcx
    nlinarith
  have hkey : β * Real.sin x / (1 - Real.cos x) / Λ = β / Λ / Real.tan (x / 2) := by
    rw [hsx, hcx, Real.tan_eq_sin_div_cos]
    field_simp
  rw [ang_k_eq]
  simp only [hne, ↓reduceIte]
  rw [hkey]
  rcases le_or_gt (β / Λ) (Real.tan (x / 2)) with h' | h'
  · rw [max_eq_left h']
  · rw [max_eq_right h'.le, div_self hw.ne', ang_chi_eq_zero hχ (y := 1) (by norm_num),
      ang_chi_eq_zero hχ]
    rw [abs_of_pos (by positivity), le_div_iff₀ ht]
    linarith

/-- `|tan a − tan b| ≤ 2|a − b|` on `[0, 1/4]`. -/
private theorem ang_tan_lip {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1 / 4) : |Real.tan a - Real.tan b| ≤ 2 * |a - b| := by
  have hca : 31 / 32 ≤ Real.cos a := by
    have := Real.one_sub_sq_div_two_le_cos (x := a); nlinarith
  have hcb : 31 / 32 ≤ Real.cos b := by
    have := Real.one_sub_sq_div_two_le_cos (x := b); nlinarith
  have hkey : Real.tan a - Real.tan b = Real.sin (a - b) / (Real.cos a * Real.cos b) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp
  have hcab : 31 / 32 * (31 / 32) ≤ Real.cos a * Real.cos b :=
    mul_le_mul hca hcb (by norm_num) (by linarith)
  have hpos : 0 < Real.cos a * Real.cos b := by nlinarith
  rw [hkey, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hs := Real.abs_sin_le_abs (x := a - b)
  nlinarith [abs_nonneg (a - b), mul_le_mul_of_nonneg_left hcab (abs_nonneg (a - b))]

/-- `k` is `K/w`-Lipschitz on `[-1/2, 1/2]` (`K` a Lipschitz constant of `χ`, `w = β/Λ`). -/
private theorem ang_k_lip (hχ : IsShiftCutoff χ) {K : NNReal} (hK : LipschitzWith K χ) {β Λ : ℝ}
    (hβ : 0 < β) (hΛ : 0 < Λ) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |angular_k χ β Λ x - angular_k χ β Λ y| ≤ K / (β / Λ) * |x - y| := by
  have hw : 0 < β / Λ := div_pos hβ hΛ
  have hπ := Real.two_le_pi
  have habs : ∀ t : ℝ, angular_k χ β Λ t = angular_k χ β Λ |t| := fun t => by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, ang_k_neg hχ]
  rw [habs x, habs y, ang_k_tan hχ hβ hΛ (abs_nonneg x) (by linarith),
    ang_k_tan hχ hβ hΛ (abs_nonneg y) (by linarith)]
  set A := max (Real.tan (|x| / 2)) (β / Λ)
  set B := max (Real.tan (|y| / 2)) (β / Λ)
  have hA : β / Λ ≤ A := le_max_right _ _
  have hB : β / Λ ≤ B := le_max_right _ _
  have h1 := hK.dist_le_mul (β / Λ / A) (β / Λ / B)
  rw [Real.dist_eq, Real.dist_eq] at h1
  have hA0 : 0 < A := lt_of_lt_of_le hw hA
  have hB0 : 0 < B := lt_of_lt_of_le hw hB
  have h2 : |β / Λ / A - β / Λ / B| ≤ |A - B| / (β / Λ) := by
    have he : β / Λ / A - β / Λ / B = β / Λ * (B - A) / (A * B) := by field_simp
    rw [he, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (mul_pos hA0 hB0), abs_sub_comm,
      div_le_div_iff₀ (mul_pos hA0 hB0) hw]
    nlinarith [mul_le_mul hA hB hw.le hA0.le, abs_nonneg (A - B)]
  have h3 : |A - B| ≤ |Real.tan (|x| / 2) - Real.tan (|y| / 2)| := abs_max_sub_max_le_abs _ _ _
  have h4 := ang_tan_lip (a := |x| / 2) (b := |y| / 2) (by positivity) (by linarith)
    (by positivity) (by linarith)
  have h5 : |(|x| / 2) - |y| / 2| ≤ |x - y| / 2 := by
    rw [show |x| / 2 - |y| / 2 = (|x| - |y|) / 2 by ring, abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) (by norm_num)
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  calc |χ (β / Λ / A) - χ (β / Λ / B)| ≤ K * |β / Λ / A - β / Λ / B| := h1
    _ ≤ K * (|A - B| / (β / Λ)) := by gcongr
    _ ≤ K * (2 * (|x - y| / 2) / (β / Λ)) := by gcongr; linarith
    _ = K / (β / Λ) * |x - y| := by ring

end Weight

section Circle

/-- `D(θ) = |1 − r e^{iθ}|^2 = 1 − 2r cos θ + r^2`. -/
def angular_D (r θ : ℝ) : ℝ := 1 - 2 * r * Real.cos θ + r ^ 2

/-- `D(θ) ≥ (1 − r)^2`. -/
private theorem ang_D_ge {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) : (1 - r) ^ 2 ≤ angular_D r θ := by
  rw [angular_D]
  nlinarith [Real.cos_le_one θ]

/-- `D(θ) > 0` for `0 ≤ r < 1`. -/
private theorem ang_D_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) : 0 < angular_D r θ := by
  have := ang_D_ge hr0 θ
  nlinarith

/-- `D(θ) ≥ (1 − r)^2 + (θ/3)^2` for `|θ| ≤ π`, `r ≥ 1/2`. -/
private theorem ang_D_ge_quad {r : ℝ} (hr : 1 / 2 ≤ r) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (1 - r) ^ 2 + (θ / 3) ^ 2 ≤ angular_D r θ := by
  have hc := Real.cos_le_one_sub_mul_cos_sq hθ
  have hπ4 := Real.pi_le_four
  have hπ0 := Real.pi_pos
  have h1 : θ ^ 2 / 8 ≤ 2 / Real.pi ^ 2 * θ ^ 2 := by
    have hπ2 : Real.pi ^ 2 ≤ 16 := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hπ2 (sq_nonneg θ)]
  rw [angular_D]
  nlinarith [sq_nonneg θ]

/-- `e^{iθ}/(1 − r e^{iθ}) = ((cos θ − r) + i sin θ)/D(θ)`. -/
private theorem ang_N_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    Complex.exp (θ * Complex.I) / (1 - r * Complex.exp (θ * Complex.I)) =
      (((Real.cos θ - r) / angular_D r θ : ℝ) : ℂ) +
        ((Real.sin θ / angular_D r θ : ℝ) : ℂ) * Complex.I := by
  have hD := ang_D_pos hr0 hr1 θ
  have hne : (1 : ℂ) - r * Complex.exp (θ * Complex.I) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, Complex.zero_re] at h'
    nlinarith [Real.cos_le_one θ]
  rw [div_eq_iff hne]
  have hs := Real.sin_sq_add_cos_sq θ
  apply Complex.ext
  · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.one_im]
    field_simp
    rw [angular_D]
    nlinarith
  · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_re, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.one_im]
    field_simp
    rw [angular_D]
    nlinarith

/-- `|e^{iθ}/(1 − r e^{iθ})|^2 = 1/D(θ)`. -/
private theorem ang_N_norm_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) / (1 - r * Complex.exp (θ * Complex.I))‖ ^ 2 =
      1 / angular_D r θ := by
  have hD := ang_D_pos hr0 hr1 θ
  rw [ang_N_eq hr0 hr1, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hs := Real.sin_sq_add_cos_sq θ
  field_simp
  rw [angular_D]
  nlinarith

/-- With `b = r e^{iα}`: `γ(e^{i(θ−α)}) = e^{−iα} e^{iθ}/(1 − r e^{iθ})`. -/
private theorem ang_gamma_rot {b : ℂ} {r α : ℝ} (hb : b = r * Complex.exp (α * Complex.I))
    (θ : ℝ) :
    closeGamma b (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(α : ℂ) * Complex.I) *
        (Complex.exp (θ * Complex.I) / (1 - r * Complex.exp (θ * Complex.I))) := by
  have hz : Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hbz : b * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) = r * Complex.exp (θ * Complex.I) := by
    rw [hb, hz, show (r : ℂ) * Complex.exp (α * Complex.I) *
        (Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp (θ * Complex.I)) =
        r * (Complex.exp (α * Complex.I + -(α : ℂ) * Complex.I)) * Complex.exp (θ * Complex.I) by
          rw [Complex.exp_add]; ring]
    rw [show (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
  rw [closeGamma, hbz, hz, mul_div_assoc]

/-- `‖γ(z)‖ ≤ 1/(1 − |b|)` on the unit circle. -/
private theorem ang_gamma_norm_le {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma b z‖ ≤ 1 / (1 - ‖b‖) := by
  have h1 : 1 - ‖b‖ ≤ ‖1 - b * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le (by linarith) h1

/-- `ϖ‖γ(z)‖ ≤ 1 + |b| ≤ 2` on the unit circle. -/
private theorem ang_U_le {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    closeAperture b * ‖closeGamma b z‖ ≤ 1 + ‖b‖ := by
  have h := ang_gamma_norm_le hb hz
  have h0 : 0 < 1 - ‖b‖ := by linarith
  have hϖ : 0 ≤ closeAperture b := by
    rw [closeAperture]; nlinarith [norm_nonneg b]
  calc closeAperture b * ‖closeGamma b z‖ ≤ closeAperture b * (1 / (1 - ‖b‖)) := by gcongr
    _ = 1 + ‖b‖ := by rw [closeAperture]; field_simp; ring

end Circle

section Integrals

/-- A bounded measurable function is integrable on every interval. -/
private theorem ang_ii {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f) {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun hf.restrict
    (ae_of_all _ fun x => (h x).trans ((le_abs_self M).trans_eq (Real.norm_eq_abs M).symm))

/-- An odd function has integral `0` over `[-π, π]`. -/
private theorem ang_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ x in (-Real.pi)..Real.pi, f x = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) f
  simp only [neg_neg, hf, intervalIntegral.integral_neg] at h
  linarith

/-- `∫_{-π}^{π} 1_{[-R, R]} ≤ 2R`. -/
private theorem ang_ind {R : ℝ} (hR : 0 ≤ R) :
    ∫ θ in (-Real.pi)..Real.pi, (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) θ ≤ 2 * R := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one,
    measureReal_restrict_apply measurableSet_Icc]
  calc volume.real (Set.Icc (-R) R ∩ Set.Ioc (-Real.pi) Real.pi)
      ≤ volume.real (Set.Icc (-R) R) :=
        measureReal_mono Set.inter_subset_left (by simp [Real.volume_Icc])
    _ = 2 * R := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring

/-- The indicator of `[-R, R]` is integrable. -/
private theorem ang_ind_ii (R a b : ℝ) :
    IntervalIntegrable ((Set.Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume a b :=
  ang_ii (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable (M := 1)
    (fun x => by
      by_cases hx : x ∈ Set.Icc (-R) R
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]) a b

/-- The Lorentzian `1/(a^2 + (θ/3)^2)` is integrable. -/
private theorem ang_lor_ii {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    IntervalIntegrable (fun θ : ℝ => 1 / (a ^ 2 + (θ / 3) ^ 2)) volume c d :=
  (continuous_const.div (by fun_prop) (fun θ => by positivity)).intervalIntegrable c d

/-- `∫_{-π}^{π} dθ/(a^2 + (θ/3)^2) ≤ 3π/a`. -/
private theorem ang_lor {a : ℝ} (ha : 0 < a) :
    ∫ θ in (-Real.pi)..Real.pi, 1 / (a ^ 2 + (θ / 3) ^ 2) ≤ 3 * Real.pi / a := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun θ => 3 / a * Real.arctan (θ / (3 * a)))
      (1 / (a ^ 2 + (x / 3) ^ 2)) x := by
    intro x
    have h := ((Real.hasDerivAt_arctan (x / (3 * a))).comp x
      ((hasDerivAt_id x).div_const (3 * a))).const_mul (3 / a)
    exact h.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (ang_lor_ii ha _ _)]
  have h1 := Real.arctan_lt_pi_div_two (Real.pi / (3 * a))
  have h2 := Real.neg_pi_div_two_lt_arctan (-Real.pi / (3 * a))
  have h3 : 3 / a * Real.arctan (Real.pi / (3 * a)) - 3 / a * Real.arctan (-Real.pi / (3 * a)) =
      3 / a * (Real.arctan (Real.pi / (3 * a)) - Real.arctan (-Real.pi / (3 * a))) := by ring
  rw [h3, show 3 * Real.pi / a = 3 / a * Real.pi by ring]
  gcongr
  linarith

end Integrals

section Normalization

variable {χ : ℝ → ℝ}

/-- `∫_{-π}^{π} (1 − k(θ − α)) dθ ≤ 40β/Λ`: the deletion has small Haar mass. -/
private theorem ang_del (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : 20 * (β / Λ) ≤ Real.pi) (α : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (1 - angular_k χ β Λ (θ - α)) ≤ 2 * (20 * (β / Λ)) := by
  have hρ : 0 ≤ 20 * (β / Λ) := by positivity
  have hrot : ∫ θ in (-Real.pi)..Real.pi, (1 - angular_k χ β Λ (θ - α)) =
      ∫ θ in (-Real.pi)..Real.pi, (1 - angular_k χ β Λ θ) := by
    have h1 := ang_rotate (fun z => 1 - angular_kc χ β Λ z) α
    have h2 := ang_rotate (fun z => 1 - angular_kc χ β Λ z) 0
    simp only [sub_zero] at h2
    exact h1.symm.trans h2
  rw [hrot]
  have hb : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi,
      ‖1 - angular_k χ β Λ θ‖ ≤
        (Set.Icc (-(20 * (β / Λ))) (20 * (β / Λ))).indicator (fun _ => 1) θ := by
    intro θ hθ
    have hk := ang_k_mem hχ β Λ θ
    by_cases h : θ ∈ Set.Icc (-(20 * (β / Λ))) (20 * (β / Λ))
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem h]
      have h' : 20 * (β / Λ) ≤ |θ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hθπ : |θ| ≤ Real.pi := abs_le.2 ⟨hθ.1.le, hθ.2⟩
      rw [ang_k_eq_one_of_le_pi hχ hβ hΛ h' hθπ, sub_self, norm_zero]
  calc ∫ θ in (-Real.pi)..Real.pi, (1 - angular_k χ β Λ θ)
      ≤ ‖∫ θ in (-Real.pi)..Real.pi, (1 - angular_k χ β Λ θ)‖ := Real.le_norm_self _
    _ ≤ ∫ θ in (-Real.pi)..Real.pi,
          (Set.Icc (-(20 * (β / Λ))) (20 * (β / Λ))).indicator (fun _ => (1 : ℝ)) θ :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
          (ae_of_all _ hb) (ang_ind_ii _ _ _)
    _ ≤ 2 * (20 * (β / Λ)) := ang_ind hρ

/-- `Z ≥ 9/10` once `β/Λ ≤ 1/200`. -/
private theorem ang_Z_ge (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : β / Λ ≤ 1 / 200) : 9 / 10 ≤ angular_Z χ Λ β.toNNReal := by
  have hπ := Real.two_le_pi
  have hπ4 := Real.pi_le_four
  have hdel := ang_del hχ hβ hΛ (by linarith) 0
  simp only [sub_zero] at hdel
  have hkii : IntervalIntegrable (angular_k χ β Λ) volume (-Real.pi) Real.pi :=
    ang_ii (ang_k_measurable hχ β Λ).aestronglyMeasurable (M := 1)
      (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ang_k_mem hχ β Λ x).1]
        exact (ang_k_mem hχ β Λ x).2) _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hkii, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at hdel
  have hrot := ang_rotate (angular_kc χ β Λ) 0
  simp only [sub_zero] at hrot
  rw [ang_Z_eq hβ, show (∫ φ in (0 : ℝ)..(2 * Real.pi), angular_k χ β Λ φ) =
      ∫ θ in (-Real.pi)..Real.pi, angular_k χ β Λ θ from hrot]
  rw [le_inv_mul_iff₀ (by positivity)]
  nlinarith

end Normalization

section Bounds

variable {χ : ℝ → ℝ}

/-- The circle form of the law (37.3) after the rotation `φ = θ − α`. -/
private theorem ang_transport_rot (hχ : IsShiftCutoff χ) {β : ℝ} (hβ : 0 < β) (Λ : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) (α : ℝ) :
    ∫ y, F (closePhase β y) ∂(shiftLaw χ Λ β.toNNReal) =
      (angular_Z χ Λ β.toNNReal)⁻¹ • ((2 * Real.pi)⁻¹ • ∫ θ in (-Real.pi)..Real.pi,
        angular_k χ β Λ (θ - α) • F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))) := by
  rw [ang_transport hχ hβ]
  congr 2
  exact ang_rotate (fun z => angular_kc χ β Λ z • F z) α

/-- A pointwise bound on the rotated circle gives a bound under the law (37.3). -/
private theorem ang_bound (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : β / Λ ≤ 1 / 200) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E)
    (α : ℝ) (B : ℝ → ℝ) (hB : IntervalIntegrable B volume (-Real.pi) Real.pi)
    (h : ∀ θ, |θ| ≤ Real.pi → ‖F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))‖ ≤ B θ) :
    ‖∫ y, F (closePhase β y) ∂(shiftLaw χ Λ β.toNNReal)‖ ≤
      10 / 9 * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, B θ) := by
  have hZ := ang_Z_ge hχ hβ hΛ hw
  have hπ := Real.pi_pos
  rw [ang_transport_rot hχ hβ Λ F α, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ θ in (-Real.pi)..Real.pi,
      angular_k χ β Λ (θ - α) • F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, B θ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (ae_of_all _ fun θ hθ => ?_) hB
    have hk := ang_k_mem hχ β Λ (θ - α)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk.1]
    calc angular_k χ β Λ (θ - α) * ‖F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))‖
        ≤ 1 * ‖F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))‖ := by gcongr; exact hk.2
      _ ≤ B θ := by rw [one_mul]; exact h θ (abs_le.2 ⟨hθ.1.le, hθ.2⟩)
  have hZinv : (angular_Z χ Λ β.toNNReal)⁻¹ ≤ 10 / 9 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hI0 : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, B θ :=
    mul_nonneg (by positivity) ((norm_nonneg _).trans hint)
  calc (angular_Z χ Λ β.toNNReal)⁻¹ * ((2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi,
        angular_k χ β Λ (θ - α) • F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))‖)
      ≤ (angular_Z χ Λ β.toNNReal)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, B θ) := by
        gcongr
    _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, B θ) := by gcongr

/-- `‖γ(e^{i(θ − arg b)})‖^2 = 1/D(θ)` with `r = |b|`. -/
private theorem ang_gamma_rot_norm_sq {b : ℂ} (hb : ‖b‖ < 1) (θ : ℝ) :
    ‖closeGamma b (Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I))‖ ^ 2 =
      1 / angular_D ‖b‖ θ := by
  rw [ang_gamma_rot (norm_mul_exp_arg_mul_I b).symm, norm_mul,
    show -(Complex.arg b : ℂ) * Complex.I = ((-Complex.arg b : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, ang_N_norm_sq (norm_nonneg b) hb]

/-- `(ϖ‖γ(e^{i(θ − arg b)})‖)^2 = ϖ^2/D(θ)`. -/
private theorem ang_U_rot_sq {b : ℂ} (hb : ‖b‖ < 1) (θ : ℝ) :
    (closeAperture b * ‖closeGamma b (Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I))‖) ^ 2
      = closeAperture b ^ 2 / angular_D ‖b‖ θ := by
  rw [mul_pow, ang_gamma_rot_norm_sq hb, mul_one_div]

/-- `0 < ϖ`. -/
private theorem ang_aperture_pos {b : ℂ} (hb : ‖b‖ < 1) : 0 < closeAperture b := by
  rw [closeAperture]
  nlinarith [norm_nonneg b]

/-- The second moment: `𝖤_ν|γ|^2 ≤ 2/ϖ`. -/
private theorem ang_sq (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : β / Λ ≤ 1 / 200) {b : ℂ} (hb : ‖b‖ < 1) (n : ℕ) {M : ℝ}
    (hM : ∫ y, ‖closeGamma b (closePhase β y)‖ ^ n ∂(cauchyMeasure 0 β.toNNReal) = M) :
    ∫ y, ‖closeGamma b (closePhase β y)‖ ^ n ∂(shiftLaw χ Λ β.toNNReal) ≤ 10 / 9 * M := by
  have hZ := ang_Z_ge hχ hβ hΛ hw
  have hπ := Real.pi_pos
  have hcont : Continuous fun φ : ℝ =>
      ‖closeGamma b (Complex.exp (φ * Complex.I))‖ ^ n := by
    unfold closeGamma
    refine (Continuous.norm (Continuous.div (by fun_prop) (by fun_prop) fun φ => ?_)).pow n
    intro h
    have h1 : b * Complex.exp (φ * Complex.I) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at h2
    linarith
  have hH := haar_closePhase_integral hβ (fun z => ‖closeGamma b z‖ ^ n)
  rw [hM, smul_eq_mul] at hH
  rw [ang_transport hχ hβ Λ (fun z => ‖closeGamma b z‖ ^ n), smul_eq_mul, smul_eq_mul]
  have hint : ∫ φ in (0 : ℝ)..(2 * Real.pi), angular_k χ β Λ φ •
      ‖closeGamma b (Complex.exp (φ * Complex.I))‖ ^ n ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖closeGamma b (Complex.exp (φ * Complex.I))‖ ^ n := by
    refine (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (ae_of_all _ fun φ _ => ?_) (hcont.intervalIntegrable _ _))
    have hk := ang_k_mem hχ β Λ φ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk.1, Real.norm_of_nonneg (by positivity)]
    calc angular_k χ β Λ φ * ‖closeGamma b (Complex.exp (φ * Complex.I))‖ ^ n
        ≤ 1 * ‖closeGamma b (Complex.exp (φ * Complex.I))‖ ^ n := by gcongr; exact hk.2
      _ = _ := one_mul _
  have hM0 : 0 ≤ M := by rw [← hM]; exact integral_nonneg fun y => by positivity
  have hZinv : (angular_Z χ Λ β.toNNReal)⁻¹ ≤ 10 / 9 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc (angular_Z χ Λ β.toNNReal)⁻¹ * ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        angular_k χ β Λ φ • ‖closeGamma b (Complex.exp (φ * Complex.I))‖ ^ n)
      ≤ (angular_Z χ Λ β.toNNReal)⁻¹ * M := by
        rw [hH]; gcongr
    _ ≤ 10 / 9 * M := by gcongr

/-- `y ↦ γ(z(y))` is measurable. -/
private theorem ang_gamma_measurable (b : ℂ) (β : ℝ) :
    Measurable fun y => closeGamma b (closePhase β y) := by
  unfold closeGamma closePhase
  fun_prop

/-- `∫_{-π}^{π} c/(a^2 + (θ/3)^2) dθ ≤ 3πc/a`. -/
private theorem ang_lor_const {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntervalIntegrable (fun θ : ℝ => c * (1 / (a ^ 2 + (θ / 3) ^ 2))) volume (-Real.pi) Real.pi ∧
      ∫ θ in (-Real.pi)..Real.pi, c * (1 / (a ^ 2 + (θ / 3) ^ 2)) ≤ c * (3 * Real.pi / a) := by
  refine ⟨(ang_lor_ii ha _ _).const_mul c, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ang_lor ha) hc

/-- The first bound of (37.6) [eq:SC6]: `ν(|U| > v) ≤ 4ϖ/v`. -/
private theorem ang_tail (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : β / Λ ≤ 1 / 200) {b : ℂ} (hb : ‖b‖ < 1) {v : ℝ} (hv : 0 < v) :
    (shiftLaw χ Λ β.toNNReal).real
        {y | v < closeAperture b * ‖closeGamma b (closePhase β y)‖} ≤
      4 * closeAperture b / v := by
  have hϖ := ang_aperture_pos hb
  have hπ := Real.pi_pos
  have hS : MeasurableSet {y | v < closeAperture b * ‖closeGamma b (closePhase β y)‖} :=
    measurableSet_lt measurable_const (measurable_const.mul (ang_gamma_measurable b β).norm)
  set T := {z : ℂ | v < closeAperture b * ‖closeGamma b z‖} with hT
  have heq : (shiftLaw χ Λ β.toNNReal).real
        {y | v < closeAperture b * ‖closeGamma b (closePhase β y)‖} =
      ∫ y, T.indicator (fun _ => (1 : ℝ)) (closePhase β y) ∂(shiftLaw χ Λ β.toNNReal) := by
    rw [← integral_indicator_one hS]
    rfl
  rw [heq]
  refine (Real.le_norm_self _).trans ?_
  rcases lt_or_ge ‖b‖ (1 / 2) with hr | hr
  · have hB : ∀ θ, |θ| ≤ Real.pi →
        ‖T.indicator (fun _ => (1 : ℝ)) (Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I))‖ ≤
          2 * closeAperture b / v := by
      intro θ _
      by_cases hz : Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I) ∈ T
      · rw [Set.indicator_of_mem hz, norm_one, le_div_iff₀ hv, one_mul]
        have hg := ang_gamma_norm_le hb (Complex.norm_exp_ofReal_mul_I (θ - 0))
        have h2 : 1 / (1 - ‖b‖) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hz' : v < closeAperture b * ‖closeGamma b
            (Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I))‖ := hz
        nlinarith
      · rw [Set.indicator_of_notMem hz, norm_zero]; positivity
    calc _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, 2 * closeAperture b / v) :=
          ang_bound hχ hβ hΛ hw _ 0 _ intervalIntegrable_const hB
      _ = 10 / 9 * (2 * closeAperture b / v) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
      _ ≤ 4 * closeAperture b / v := by
          rw [show 10 / 9 * (2 * closeAperture b / v) = 20 / 9 * closeAperture b / v by ring]
          exact div_le_div_of_nonneg_right (by nlinarith) hv.le
  · set sv := closeAperture b / v with hsv
    have hs : 0 < sv := by positivity
    obtain ⟨hii, hint⟩ := ang_lor_const hs (c := 2 * sv ^ 2) (by positivity)
    have hB : ∀ θ, |θ| ≤ Real.pi →
        ‖T.indicator (fun _ => (1 : ℝ))
          (Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I))‖ ≤
          2 * sv ^ 2 * (1 / (sv ^ 2 + (θ / 3) ^ 2)) := by
      intro θ hθ
      have hD := ang_D_ge_quad hr hθ
      have hDpos := ang_D_pos (norm_nonneg b) hb θ
      by_cases hz : Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I) ∈ T
      · rw [Set.indicator_of_mem hz, norm_one, mul_one_div, le_div_iff₀ (by positivity), one_mul]
        have hz' : v < closeAperture b * ‖closeGamma b
            (Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I))‖ := hz
        have hsq := ang_U_rot_sq hb θ
        have h1 : v ^ 2 < closeAperture b ^ 2 / angular_D ‖b‖ θ := by
          rw [← hsq]; exact pow_lt_pow_left₀ hz' hv.le two_ne_zero
        rw [lt_div_iff₀ hDpos] at h1
        have h2 : angular_D ‖b‖ θ < sv ^ 2 := by
          rw [hsv, div_pow, lt_div_iff₀ (by positivity)]; linarith
        nlinarith [sq_nonneg (1 - ‖b‖)]
      · rw [Set.indicator_of_notMem hz, norm_zero]; positivity
    calc _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (-Real.pi)..Real.pi, 2 * sv ^ 2 * (1 / (sv ^ 2 + (θ / 3) ^ 2))) :=
          ang_bound hχ hβ hΛ hw _ _ _ hii hB
      _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ * (2 * sv ^ 2 * (3 * Real.pi / sv))) := by gcongr
      _ = 10 / 3 * sv := by field_simp; ring
      _ ≤ 4 * closeAperture b / v := by rw [hsv, mul_div_assoc]; gcongr; norm_num

/-- The second bound of (37.6) [eq:SC6]: `𝖤_ν[|U|^2 1_{|U| ≤ v}] ≤ 4ϖv`. -/
private theorem ang_trunc_sq (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : β / Λ ≤ 1 / 200) {b : ℂ} (hb : ‖b‖ < 1) {v : ℝ} (hv : 0 < v) :
    ∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
        (fun y => (closeAperture b * ‖closeGamma b (closePhase β y)‖) ^ 2) y
        ∂(shiftLaw χ Λ β.toNNReal) ≤ 4 * closeAperture b * v := by
  have hϖ := ang_aperture_pos hb
  have hπ := Real.pi_pos
  set T := {z : ℂ | closeAperture b * ‖closeGamma b z‖ ≤ v} with hT
  have heq : ∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
        (fun y => (closeAperture b * ‖closeGamma b (closePhase β y)‖) ^ 2) y
        ∂(shiftLaw χ Λ β.toNNReal) =
      ∫ y, T.indicator (fun z => (closeAperture b * ‖closeGamma b z‖) ^ 2) (closePhase β y)
        ∂(shiftLaw χ Λ β.toNNReal) := rfl
  rw [heq]
  refine (Real.le_norm_self _).trans ?_
  rcases lt_or_ge ‖b‖ (1 / 2) with hr | hr
  · have hB : ∀ θ, |θ| ≤ Real.pi →
        ‖T.indicator (fun z => (closeAperture b * ‖closeGamma b z‖) ^ 2)
          (Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I))‖ ≤ 2 * closeAperture b * v := by
      intro θ _
      by_cases hz : Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I) ∈ T
      · rw [Set.indicator_of_mem hz]
        have hg := ang_gamma_norm_le hb (Complex.norm_exp_ofReal_mul_I (θ - 0))
        have h2 : 1 / (1 - ‖b‖) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hz' : closeAperture b * ‖closeGamma b
            (Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I))‖ ≤ v := hz
        set g := ‖closeGamma b (Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I))‖
        have hg0 : 0 ≤ g := norm_nonneg _
        rw [Real.norm_of_nonneg (by positivity)]
        have h3 : closeAperture b * g ≤ 2 * closeAperture b := by
          nlinarith [mul_le_mul_of_nonneg_left (hg.trans h2) hϖ.le]
        calc (closeAperture b * g) ^ 2 = (closeAperture b * g) * (closeAperture b * g) := sq _
          _ ≤ (2 * closeAperture b) * v := mul_le_mul h3 hz' (by positivity) (by positivity)
      · rw [Set.indicator_of_notMem hz, norm_zero]; positivity
    calc _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, 2 * closeAperture b * v) :=
          ang_bound hχ hβ hΛ hw _ 0 _ intervalIntegrable_const hB
      _ = 10 / 9 * (2 * closeAperture b * v) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
      _ ≤ 4 * closeAperture b * v := by nlinarith
  · set sv := closeAperture b / v with hsv
    have hs : 0 < sv := by positivity
    obtain ⟨hii, hint⟩ := ang_lor_const hs (c := 2 * closeAperture b ^ 2) (by positivity)
    have hB : ∀ θ, |θ| ≤ Real.pi →
        ‖T.indicator (fun z => (closeAperture b * ‖closeGamma b z‖) ^ 2)
          (Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I))‖ ≤
          2 * closeAperture b ^ 2 * (1 / (sv ^ 2 + (θ / 3) ^ 2)) := by
      intro θ hθ
      have hD := ang_D_ge_quad hr hθ
      have hDpos := ang_D_pos (norm_nonneg b) hb θ
      by_cases hz : Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I) ∈ T
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (by positivity), ang_U_rot_sq hb θ]
        have hz' : closeAperture b * ‖closeGamma b
            (Complex.exp (((θ - Complex.arg b : ℝ) : ℂ) * Complex.I))‖ ≤ v := hz
        have h1 : closeAperture b ^ 2 / angular_D ‖b‖ θ ≤ v ^ 2 := by
          rw [← ang_U_rot_sq hb θ]
          exact pow_le_pow_left₀ (by positivity) hz' 2
        rw [div_le_iff₀ hDpos] at h1
        have h2 : sv ^ 2 ≤ angular_D ‖b‖ θ := by
          rw [hsv, div_pow, div_le_iff₀ (by positivity)]; linarith
        rw [mul_one_div, div_le_div_iff₀ hDpos (by positivity)]
        nlinarith [sq_nonneg (1 - ‖b‖), sq_nonneg (closeAperture b)]
      · rw [Set.indicator_of_notMem hz, norm_zero]; positivity
    calc _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ *
            ∫ θ in (-Real.pi)..Real.pi, 2 * closeAperture b ^ 2 * (1 / (sv ^ 2 + (θ / 3) ^ 2))) :=
          ang_bound hχ hβ hΛ hw _ _ _ hii hB
      _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ * (2 * closeAperture b ^ 2 * (3 * Real.pi / sv))) := by gcongr
      _ = 10 / 3 * closeAperture b * v := by rw [hsv]; field_simp; ring
      _ ≤ 4 * closeAperture b * v := by gcongr; norm_num

/-- Cancellation against an odd kernel: if `g` is odd with `|θ g(θ)| ≤ c` on `[-π, π]` and
`|κ(θ) − κ₀| ≤ L|θ|` on `[-R, R]`, then `|∫_{-π}^{π} κ g| ≤ 2RLc + (c/R)∫_{-π}^{π}(1 − κ)`. -/
private theorem ang_odd_bound {g κ : ℝ → ℝ} (hg : Measurable g) (hgodd : ∀ θ, g (-θ) = -g θ)
    {c G₀ : ℝ} (hgc : ∀ θ, |θ| ≤ Real.pi → |θ| * |g θ| ≤ c) (hG : ∀ θ, |g θ| ≤ G₀)
    (hκ : Measurable κ) (hκ01 : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ 1)
    {R κ₀ L : ℝ} (hR : 0 < R) (hκ₀ : |κ₀| ≤ 1)
    (hlip : ∀ θ, |θ| ≤ R → |κ θ - κ₀| ≤ L * |θ|) :
    |∫ θ in (-Real.pi)..Real.pi, κ θ * g θ| ≤
      L * c * (2 * R) + c / R * ∫ θ in (-Real.pi)..Real.pi, (1 - κ θ) := by
  have hπ := Real.pi_pos
  have hc : 0 ≤ c := (mul_nonneg (abs_nonneg 0) (abs_nonneg (g 0))).trans
    (hgc 0 (by rw [abs_zero]; exact hπ.le))
  have hL : 0 ≤ L := by
    have h := (abs_nonneg _).trans (hlip 0 (by rw [abs_zero]; exact hR.le))
    rw [abs_zero, mul_zero] at h
    have h' := (abs_nonneg _).trans (hlip R (by rw [abs_of_pos hR]))
    rw [abs_of_pos hR] at h'
    exact nonneg_of_mul_nonneg_left h' hR
  set h : ℝ → ℝ := fun θ => if |θ| ≤ R then κ₀ * g θ else g θ with hh
  have hhodd : ∀ θ, h (-θ) = -h θ := by
    intro θ
    simp only [hh, abs_neg, hgodd]
    split_ifs <;> ring
  have hh0 : ∫ θ in (-Real.pi)..Real.pi, h θ = 0 := ang_odd hhodd
  have hgabs : ∀ θ, |g θ| ≤ G₀ := hG
  have hκgii : IntervalIntegrable (fun θ => κ θ * g θ) volume (-Real.pi) Real.pi :=
    ang_ii (f := fun θ => κ θ * g θ) (hκ.mul hg).aestronglyMeasurable (M := G₀) (fun θ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ01 θ).1]
      nlinarith [hκ01 θ, abs_nonneg (g θ), hgabs θ]) _ _
  have hhii : IntervalIntegrable h volume (-Real.pi) Real.pi :=
    ang_ii (f := h) (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_const.mul hg) hg).aestronglyMeasurable (M := G₀) (fun θ => by
        rw [Real.norm_eq_abs, hh]
        dsimp only
        split_ifs
        · rw [abs_mul]; nlinarith [abs_nonneg κ₀, abs_nonneg (g θ), hgabs θ]
        · exact hgabs θ) _ _
  have hκii : IntervalIntegrable κ volume (-Real.pi) Real.pi :=
    ang_ii hκ.aestronglyMeasurable (M := 1) (fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hκ01 θ).1]; exact (hκ01 θ).2) _ _
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, κ θ * g θ =
      ∫ θ in (-Real.pi)..Real.pi, (κ θ * g θ - h θ) := by
    rw [intervalIntegral.integral_sub hκgii hhii, hh0, sub_zero]
  have hMii : IntervalIntegrable (fun θ => L * c * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) θ +
      c / R * (1 - κ θ)) volume (-Real.pi) Real.pi :=
    ((ang_ind_ii R _ _).const_mul (L * c)).add
      ((intervalIntegrable_const.sub hκii).const_mul (c / R))
  have hMint : ∫ θ in (-Real.pi)..Real.pi,
      (L * c * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) θ + c / R * (1 - κ θ)) =
        L * c * (∫ θ in (-Real.pi)..Real.pi, (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) θ) +
        c / R * ∫ θ in (-Real.pi)..Real.pi, (1 - κ θ) := by
    rw [intervalIntegral.integral_add ((ang_ind_ii R _ _).const_mul (L * c))
      ((intervalIntegrable_const.sub hκii).const_mul (c / R)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hpt : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi, ‖κ θ * g θ - h θ‖ ≤
      L * c * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) θ + c / R * (1 - κ θ) := by
    intro θ hθ
    have hθπ : |θ| ≤ Real.pi := abs_le.2 ⟨hθ.1.le, hθ.2⟩
    have h1κ : 0 ≤ c / R * (1 - κ θ) := mul_nonneg (by positivity) (by linarith [hκ01 θ])
    rw [Real.norm_eq_abs]
    by_cases hθR : |θ| ≤ R
    · have hmem : θ ∈ Set.Icc (-R) R := abs_le.1 hθR
      simp only [hh, hθR, ↓reduceIte, Set.indicator_of_mem hmem, mul_one]
      rw [show κ θ * g θ - κ₀ * g θ = (κ θ - κ₀) * g θ by ring, abs_mul]
      have h1 := hlip θ hθR
      have h2 := hgc θ hθπ
      have : |κ θ - κ₀| * |g θ| ≤ L * c :=
        calc |κ θ - κ₀| * |g θ| ≤ L * |θ| * |g θ| := by gcongr
          _ = L * (|θ| * |g θ|) := by ring
          _ ≤ L * c := by gcongr
      linarith
    · have hmem : θ ∉ Set.Icc (-R) R := fun hm => hθR (abs_le.2 hm)
      simp only [hh, hθR, ↓reduceIte, Set.indicator_of_notMem hmem, mul_zero, zero_add]
      rw [show κ θ * g θ - g θ = -((1 - κ θ) * g θ) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by linarith [hκ01 θ])]
      have hgR : |g θ| ≤ c / R := by
        rw [le_div_iff₀ hR]
        have := hgc θ hθπ
        nlinarith [abs_nonneg (g θ)]
      rw [mul_comm (c / R)]
      exact mul_le_mul_of_nonneg_left hgR (by linarith [hκ01 θ])
  have hind := ang_ind hR.le
  have hLc : 0 ≤ L * c := mul_nonneg hL hc
  calc |∫ θ in (-Real.pi)..Real.pi, κ θ * g θ|
      = ‖∫ θ in (-Real.pi)..Real.pi, (κ θ * g θ - h θ)‖ := by rw [hsplit, Real.norm_eq_abs]
    _ ≤ ∫ θ in (-Real.pi)..Real.pi, (L * c * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) θ +
          c / R * (1 - κ θ)) :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ hpt) hMii
    _ ≤ L * c * (2 * R) + c / R * ∫ θ in (-Real.pi)..Real.pi, (1 - κ θ) := by
        rw [hMint]; gcongr

/-- The third bound of (37.6) [eq:SC6]: `|𝖤_ν[U 1_{|U| ≤ v}]| ≤ (300K + 10)ϖ`, from the Poisson
kernel for the even part and the oddness of the rotated imaginary part. -/
private theorem ang_trunc_mean (hχ : IsShiftCutoff χ) {K : NNReal} (hK : LipschitzWith K χ)
    {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) (hw : β / Λ ≤ 1 / 200) {b : ℂ} (hb : ‖b‖ < 1) {v : ℝ}
    (hv : 0 < v) :
    ‖∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
        (fun y => (closeAperture b : ℂ) * closeGamma b (closePhase β y)) y
        ∂(shiftLaw χ Λ β.toNNReal)‖ ≤ (300 * K + 10) * closeAperture b := by
  have hϖ := ang_aperture_pos hb
  have hπ := Real.pi_pos
  have hπ2 := Real.two_le_pi
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  set T := {z : ℂ | closeAperture b * ‖closeGamma b z‖ ≤ v} with hT
  set F : ℂ → ℂ := T.indicator (fun z => (closeAperture b : ℂ) * closeGamma b z) with hF
  have heq : ∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
        (fun y => (closeAperture b : ℂ) * closeGamma b (closePhase β y)) y
        ∂(shiftLaw χ Λ β.toNNReal) = ∫ y, F (closePhase β y) ∂(shiftLaw χ Λ β.toNNReal) := rfl
  rw [heq]
  rcases lt_or_ge ‖b‖ (1 / 2) with hr | hr
  · have hB : ∀ θ, |θ| ≤ Real.pi →
        ‖F (Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I))‖ ≤ 2 * closeAperture b := by
      intro θ _
      have hg := ang_gamma_norm_le hb (Complex.norm_exp_ofReal_mul_I (θ - 0))
      have h2 : 1 / (1 - ‖b‖) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      by_cases hz : Complex.exp (((θ - 0 : ℝ) : ℂ) * Complex.I) ∈ T
      · rw [hF, Set.indicator_of_mem hz, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hϖ.le]
        nlinarith [mul_le_mul_of_nonneg_left (hg.trans h2) hϖ.le]
      · rw [hF, Set.indicator_of_notMem hz, norm_zero]; positivity
    calc _ ≤ 10 / 9 * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, 2 * closeAperture b) :=
          ang_bound hχ hβ hΛ hw _ 0 _ intervalIntegrable_const hB
      _ = 10 / 9 * (2 * closeAperture b) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
      _ ≤ (300 * K + 10) * closeAperture b := by nlinarith
  -- the case `|b| ≥ 1/2`
  set r := ‖b‖ with hr_def
  set α := Complex.arg b with hα_def
  have hr0 : 0 ≤ r := norm_nonneg b
  have hr1 : r < 1 := hb
  have hϖr : closeAperture b = 1 - r ^ 2 := rfl
  have hw0 : 0 < β / Λ := div_pos hβ hΛ
  have hD : ∀ θ, 0 < angular_D r θ := fun θ => ang_D_pos hr0 hb θ
  have hDge : ∀ θ, (1 - r) ^ 2 ≤ angular_D r θ := ang_D_ge hr0
  have h1r : 0 < 1 - r := by linarith
  have h1r2 : 0 < (1 - r) ^ 2 := by positivity
  set ReN : ℝ → ℝ := fun θ => (Real.cos θ - r) / angular_D r θ with hReN
  set ImN : ℝ → ℝ := fun θ => Real.sin θ / angular_D r θ with hImN
  set ind : ℝ → ℝ := fun θ => if closeAperture b ^ 2 ≤ v ^ 2 * angular_D r θ then 1 else 0 with hind
  set κ : ℝ → ℝ := fun θ => angular_k χ β Λ (θ - α) with hκ
  set g : ℝ → ℝ := fun θ => ind θ * ImN θ with hg
  set a : ℝ → ℝ := fun θ => κ θ * ind θ * ReN θ with ha
  have hDc : Continuous (angular_D r) := by unfold angular_D; fun_prop
  have hReNc : Continuous ReN :=
    (Real.continuous_cos.sub continuous_const).div hDc (fun θ => (hD θ).ne')
  have hImNc : Continuous ImN := Real.continuous_sin.div hDc (fun θ => (hD θ).ne')
  have hindm : Measurable ind :=
    Measurable.ite (measurableSet_le measurable_const (measurable_const.mul hDc.measurable))
      measurable_const measurable_const
  have hκm : Measurable κ := (ang_k_measurable hχ β Λ).comp (measurable_id.sub_const α)
  have hgm : Measurable g := hindm.mul hImNc.measurable
  have ham : Measurable a := (hκm.mul hindm).mul hReNc.measurable
  have hκ01 : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ 1 := fun θ => ang_k_mem hχ β Λ (θ - α)
  have hind01 : ∀ θ, 0 ≤ ind θ ∧ ind θ ≤ 1 := fun θ => by
    simp only [hind]; split_ifs <;> norm_num
  have hImN_le : ∀ θ, |ImN θ| ≤ 1 / (1 - r) ^ 2 := fun θ => by
    simp only [hImN]
    rw [abs_div, abs_of_pos (hD θ)]
    calc |Real.sin θ| / angular_D r θ ≤ 1 / angular_D r θ :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) (hD θ).le
      _ ≤ 1 / (1 - r) ^ 2 := one_div_le_one_div_of_le h1r2 (hDge θ)
  have hReN_le : ∀ θ, |ReN θ| ≤ 2 / (1 - r) ^ 2 := fun θ => by
    simp only [hReN]
    rw [abs_div, abs_of_pos (hD θ)]
    have hc : |Real.cos θ - r| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
    calc |Real.cos θ - r| / angular_D r θ ≤ 2 / angular_D r θ :=
          div_le_div_of_nonneg_right hc (hD θ).le
      _ ≤ 2 / (1 - r) ^ 2 := div_le_div_of_nonneg_left (by norm_num) h1r2 (hDge θ)
  have hg_le : ∀ θ, |g θ| ≤ 1 / (1 - r) ^ 2 := fun θ => by
    simp only [hg]
    rw [abs_mul, abs_of_nonneg (hind01 θ).1]
    nlinarith [hind01 θ, abs_nonneg (ImN θ), hImN_le θ]
  have ha_le : ∀ θ, |a θ| ≤ |ReN θ| := fun θ => by
    simp only [ha]
    rw [abs_mul, abs_mul, abs_of_nonneg (hκ01 θ).1, abs_of_nonneg (hind01 θ).1]
    have : κ θ * ind θ ≤ 1 := by nlinarith [hκ01 θ, hind01 θ]
    nlinarith [abs_nonneg (ReN θ), mul_nonneg (hκ01 θ).1 (hind01 θ).1]
  -- the rotated integrand
  have hrepr : ∀ θ, angular_k χ β Λ (θ - α) • F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)) =
      ((closeAperture b : ℂ) * Complex.exp (-(α : ℂ) * Complex.I)) *
        ((a θ : ℂ) + ((κ θ * g θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    have hγ := ang_gamma_rot (norm_mul_exp_arg_mul_I b).symm θ
    rw [ang_N_eq hr0 hb θ] at hγ
    have hcond : closeAperture b *
        ‖closeGamma b (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))‖ ≤ v ↔
          closeAperture b ^ 2 ≤ v ^ 2 * angular_D r θ := by
      rw [← pow_le_pow_iff_left₀ (by positivity) hv.le two_ne_zero, ang_U_rot_sq hb θ,
        div_le_iff₀ (hD θ)]
    by_cases hc : closeAperture b *
        ‖closeGamma b (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I))‖ ≤ v
    · have hi : ind θ = 1 := by
        simp only [hind, hcond.1 hc, ↓reduceIte]
      have hz : Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) ∈ T := hc
      rw [hF, Set.indicator_of_mem hz, hγ, Complex.real_smul]
      simp only [ha, hg, hi, hκ, hReN, hImN]
      push_cast
      ring
    · have hn : ¬ (closeAperture b ^ 2 ≤ v ^ 2 * angular_D r θ) := fun h => hc (hcond.2 h)
      have hi : ind θ = 0 := by
        simp only [hind, hn, ↓reduceIte]
      have hz : Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) ∉ T := hc
      rw [hF, Set.indicator_of_notMem hz, smul_zero]
      simp only [ha, hg, hi]
      push_cast
      ring
  have haii : IntervalIntegrable (fun θ => (a θ : ℂ)) volume (-Real.pi) Real.pi :=
    ang_ii (f := fun θ => (a θ : ℂ)) (Complex.measurable_ofReal.comp ham).aestronglyMeasurable
      (M := 2 / (1 - r) ^ 2) (fun θ => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (ha_le θ).trans (hReN_le θ)) _ _
  have hbii : IntervalIntegrable (fun θ => ((κ θ * g θ : ℝ) : ℂ) * Complex.I) volume
      (-Real.pi) Real.pi :=
    ang_ii (f := fun θ => ((κ θ * g θ : ℝ) : ℂ) * Complex.I)
      ((Complex.measurable_ofReal.comp (hκm.mul hgm)).mul_const _).aestronglyMeasurable
      (M := 1 / (1 - r) ^ 2) (fun θ => by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hκ01 θ).1]
        nlinarith [hκ01 θ, abs_nonneg (g θ), hg_le θ]) _ _
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi,
      angular_k χ β Λ (θ - α) • F (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)) =
        ((closeAperture b : ℂ) * Complex.exp (-(α : ℂ) * Complex.I)) *
          (((∫ θ in (-Real.pi)..Real.pi, a θ : ℝ) : ℂ) +
            ((∫ θ in (-Real.pi)..Real.pi, κ θ * g θ : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_congr (fun θ _ => hrepr θ), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add haii hbii, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  -- the even part
  have hA : |∫ θ in (-Real.pi)..Real.pi, a θ| ≤ 8 * Real.pi := by
    obtain ⟨hii, hint⟩ := ang_lor_const h1r (c := closeAperture b) hϖ.le
    have hpt : ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi,
        ‖a θ‖ ≤ closeAperture b * (1 / ((1 - r) ^ 2 + (θ / 3) ^ 2)) + 1 := by
      intro θ hθ
      have hθπ : |θ| ≤ Real.pi := abs_le.2 ⟨hθ.1.le, hθ.2⟩
      have hq := ang_D_ge_quad hr hθπ
      rw [Real.norm_eq_abs]
      refine (ha_le θ).trans ?_
      simp only [hReN]
      rw [abs_div, abs_of_pos (hD θ), div_le_iff₀ (hD θ)]
      have hc : |Real.cos θ - r| ≤ closeAperture b + angular_D r θ := by
        rw [hϖr, angular_D, abs_le]
        constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
      have hpos : 0 < (1 - r) ^ 2 + (θ / 3) ^ 2 := by positivity
      have h3 : closeAperture b ≤ closeAperture b * (1 / ((1 - r) ^ 2 + (θ / 3) ^ 2)) *
          angular_D r θ := by
        rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left hq hϖ.le
      nlinarith
    calc |∫ θ in (-Real.pi)..Real.pi, a θ| = ‖∫ θ in (-Real.pi)..Real.pi, a θ‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ in (-Real.pi)..Real.pi,
            (closeAperture b * (1 / ((1 - r) ^ 2 + (θ / 3) ^ 2)) + 1) :=
          intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ hpt)
            (hii.add intervalIntegrable_const)
      _ = (∫ θ in (-Real.pi)..Real.pi, closeAperture b * (1 / ((1 - r) ^ 2 + (θ / 3) ^ 2))) +
            2 * Real.pi := by
          rw [intervalIntegral.integral_add hii intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring
      _ ≤ closeAperture b * (3 * Real.pi / (1 - r)) + 2 * Real.pi := by gcongr
      _ = 3 * Real.pi * (1 + r) + 2 * Real.pi := by
          rw [hϖr]; field_simp; ring
      _ ≤ 8 * Real.pi := by nlinarith
  -- the odd part
  have hgodd : ∀ θ, g (-θ) = -g θ := fun θ => by
    simp only [hg, hind, hImN, angular_D, Real.cos_neg, Real.sin_neg, neg_div, mul_neg]
    rfl
  have hgc : ∀ θ, |θ| ≤ Real.pi → |θ| * |g θ| ≤ 9 := fun θ hθ => by
    have hq := ang_D_ge_quad hr hθ
    have hgI : |g θ| ≤ |Real.sin θ| / angular_D r θ := by
      simp only [hg, hImN]
      rw [abs_mul, abs_div, abs_of_pos (hD θ), abs_of_nonneg (hind01 θ).1]
      nlinarith [hind01 θ, div_nonneg (abs_nonneg (Real.sin θ)) (hD θ).le]
    have hs := Real.abs_sin_le_abs (x := θ)
    calc |θ| * |g θ| ≤ |θ| * (|Real.sin θ| / angular_D r θ) := by gcongr
      _ ≤ |θ| * (|θ| / angular_D r θ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs (hD θ).le) (abs_nonneg θ)
      _ = θ ^ 2 / angular_D r θ := by rw [← mul_div_assoc, ← sq, sq_abs]
      _ ≤ 9 := by
          rw [div_le_iff₀ (hD θ)]; nlinarith [sq_nonneg (1 - r)]
  have hdel := ang_del hχ hβ hΛ (by linarith) α
  have hBodd : |∫ θ in (-Real.pi)..Real.pi, κ θ * g θ| ≤ 1080 * K + 18 := by
    have hαπ : |α| ≤ Real.pi := Complex.abs_arg_le_pi b
    rcases lt_or_ge |α| (2 * (20 * (β / Λ))) with hα | hα
    · have hlip : ∀ θ, |θ| ≤ 3 * (20 * (β / Λ)) →
          |κ θ - κ 0| ≤ K / (β / Λ) * |θ| := by
        intro θ hθ
        simp only [hκ]
        have h1 : |θ - α| ≤ 1 / 2 := by
          have := abs_sub θ α; linarith
        have h2 : |0 - α| ≤ 1 / 2 := by rw [zero_sub, abs_neg]; linarith
        have := ang_k_lip hχ hK hβ hΛ h1 h2
        rwa [show θ - α - (0 - α) = θ by ring] at this
      have hκ0 : |κ 0| ≤ 1 := by rw [abs_of_nonneg (hκ01 0).1]; exact (hκ01 0).2
      have hb' := ang_odd_bound hgm hgodd hgc hg_le hκm hκ01 (by positivity) hκ0 hlip
      have he : K / (β / Λ) * 9 * (2 * (3 * (20 * (β / Λ)))) = 1080 * K := by
        field_simp; ring
      rw [he] at hb'
      have hf : 9 / (3 * (20 * (β / Λ))) * ∫ θ in (-Real.pi)..Real.pi, (1 - κ θ) ≤ 6 := by
        calc 9 / (3 * (20 * (β / Λ))) * ∫ θ in (-Real.pi)..Real.pi, (1 - κ θ)
            ≤ 9 / (3 * (20 * (β / Λ))) * (2 * (20 * (β / Λ))) := by gcongr
          _ = 6 := by field_simp; ring
      linarith
    · have hlip : ∀ θ, |θ| ≤ 20 * (β / Λ) → |κ θ - 1| ≤ 0 * |θ| := by
        intro θ hθ
        simp only [hκ]
        rw [ang_k_eq_one hχ hβ hΛ ?_ ?_, sub_self, abs_zero, zero_mul]
        · have := abs_sub_abs_le_abs_sub α θ
          rw [abs_sub_comm] at this
          linarith
        · have := abs_sub θ α
          linarith
      have hb' := ang_odd_bound hgm hgodd hgc hg_le hκm hκ01 (by positivity)
        (by norm_num) hlip
      have hf : 9 / (20 * (β / Λ)) * ∫ θ in (-Real.pi)..Real.pi, (1 - κ θ) ≤ 18 := by
        calc 9 / (20 * (β / Λ)) * ∫ θ in (-Real.pi)..Real.pi, (1 - κ θ)
            ≤ 9 / (20 * (β / Λ)) * (2 * (20 * (β / Λ))) := by gcongr
          _ = 18 := by field_simp; ring
      have hK18 : (0 : ℝ) ≤ 1080 * K := by positivity
      simp only [zero_mul, zero_add] at hb'
      linarith
  -- assembly
  have hZ := ang_Z_ge hχ hβ hΛ hw
  have hZinv : (angular_Z χ Λ β.toNNReal)⁻¹ ≤ 10 / 9 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hnormI : ‖(((∫ θ in (-Real.pi)..Real.pi, a θ : ℝ) : ℂ) +
      ((∫ θ in (-Real.pi)..Real.pi, κ θ * g θ : ℝ) : ℂ) * Complex.I)‖ ≤
        8 * Real.pi + (1080 * K + 18) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hexp : ‖Complex.exp (-(α : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [ang_transport_rot hχ hβ Λ F α, hint_eq, norm_smul, norm_smul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hϖ.le, hexp, mul_one,
    Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg (by positivity)]
  have hinv : (2 * Real.pi)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have h8 : (2 * Real.pi)⁻¹ * (8 * Real.pi) = 4 := by field_simp; ring
  calc (angular_Z χ Λ β.toNNReal)⁻¹ * ((2 * Real.pi)⁻¹ * (closeAperture b *
        ‖(((∫ θ in (-Real.pi)..Real.pi, a θ : ℝ) : ℂ) +
          ((∫ θ in (-Real.pi)..Real.pi, κ θ * g θ : ℝ) : ℂ) * Complex.I)‖))
      ≤ 10 / 9 * ((2 * Real.pi)⁻¹ * (closeAperture b * (8 * Real.pi + (1080 * K + 18)))) := by
        gcongr
    _ = 10 / 9 * ((4 + (2 * Real.pi)⁻¹ * (1080 * K + 18)) * closeAperture b) := by
        rw [← h8]; ring
    _ ≤ 10 / 9 * ((4 + 1 / 4 * (1080 * K + 18)) * closeAperture b) := by gcongr
    _ ≤ (300 * K + 10) * closeAperture b := by nlinarith

/-- `|μ| ≤ 300K + 10`: the third bound of (37.6) [eq:SC6] at `v = 2`, since `|U| ≤ 1 + |b| ≤ 2`. -/
private theorem ang_mean (hχ : IsShiftCutoff χ) {K : NNReal} (hK : LipschitzWith K χ) {β Λ : ℝ}
    (hβ : 0 < β) (hΛ : 0 < Λ) (hw : β / Λ ≤ 1 / 200) {b : ℂ} (hb : ‖b‖ < 1) :
    ‖closeMean (shiftLaw χ Λ β.toNNReal) β b‖ ≤ 300 * K + 10 := by
  have hϖ := ang_aperture_pos hb
  have h3 := ang_trunc_mean hχ hK hβ hΛ hw hb (v := 2) two_pos
  have hind : (fun y => Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ 2}
      (fun y => (closeAperture b : ℂ) * closeGamma b (closePhase β y)) y) =
        fun y => (closeAperture b : ℂ) * closeGamma b (closePhase β y) := by
    ext y
    refine Set.indicator_of_mem ?_ _
    change closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ 2
    have := ang_U_le hb (norm_closePhase hβ y)
    linarith
  rw [hind, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le] at h3
  have hne : ¬ ‖b‖ = 1 := hb.ne
  unfold closeMean
  simp only [hne, ↓reduceIte]
  rw [mul_comm] at h3
  exact le_of_mul_le_mul_right h3 hϖ

/-- (37.6) [eq:SC6] and the moment bounds of Section 37.2.2 with `c₀ = 1/200`, `C = 300K + 10`,
where `K` is a Lipschitz constant of the cutoff. -/
private theorem ang_moments_explicit {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {K : NNReal}
    (hK : LipschitzWith K χ) :
    ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ 1 / 200 →
      ∀ b : ℂ, ‖b‖ < 1 →
        (∀ v : ℝ, 0 < v →
          (shiftLaw χ Λ β.toNNReal).real
              {y | v < closeAperture b * ‖closeGamma b (closePhase β y)‖} ≤
            (300 * K + 10) * closeAperture b / v ∧
          ∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
              (fun y => (closeAperture b * ‖closeGamma b (closePhase β y)‖) ^ 2) y
              ∂(shiftLaw χ Λ β.toNNReal) ≤ (300 * K + 10) * closeAperture b * v ∧
          ‖∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
              (fun y => (closeAperture b : ℂ) * closeGamma b (closePhase β y)) y
              ∂(shiftLaw χ Λ β.toNNReal)‖ ≤ (300 * K + 10) * closeAperture b) ∧
        ‖closeMean (shiftLaw χ Λ β.toNNReal) β b‖ ≤ 300 * K + 10 ∧
        ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 2 ∂(shiftLaw χ Λ β.toNNReal) ≤
          2 / closeAperture b ∧
        ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 4 ∂(shiftLaw χ Λ β.toNNReal) ≤
          8 / closeAperture b ^ 3 := by
  intro β Λ hβ hΛ hw b hb
  have hϖ := ang_aperture_pos hb
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  refine ⟨fun v hv => ⟨?_, ?_, ang_trunc_mean hχ hK hβ hΛ hw hb hv⟩,
    ang_mean hχ hK hβ hΛ hw hb, ?_, ?_⟩
  · calc _ ≤ 4 * closeAperture b / v := ang_tail hχ hβ hΛ hw hb hv
      _ ≤ (300 * K + 10) * closeAperture b / v := by gcongr; linarith
  · calc _ ≤ 4 * closeAperture b * v := ang_trunc_sq hχ hβ hΛ hw hb hv
      _ ≤ (300 * K + 10) * closeAperture b * v := by gcongr; linarith
  · calc _ ≤ 10 / 9 * (1 / closeAperture b) := ang_sq hχ hβ hΛ hw hb 2 (cauchy_gamma_sq hβ hb)
      _ ≤ 2 / closeAperture b := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hϖ.le
  · calc _ ≤ 10 / 9 * ((1 + ‖b‖ ^ 2) / closeAperture b ^ 3) :=
          ang_sq hχ hβ hΛ hw hb 4 (cauchy_gamma_four hβ hb)
      _ ≤ 8 / closeAperture b ^ 3 := by
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [norm_nonneg b]

end Bounds

/-- (37.6) for `U = ϖγ`, in units of `σ_i` (Cauchy scale `β`, cutoff `Λ`), with
`|μ| ≤ C`, `𝖤|γ|^2 ≤ 2/ϖ` and `𝖤|γ|^4 ≤ 8/ϖ^3` (Section 37.2.2). -/
theorem angular_moments {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ →
      ∀ b : ℂ, ‖b‖ < 1 →
        (∀ v : ℝ, 0 < v →
          (shiftLaw χ Λ β.toNNReal).real
              {y | v < closeAperture b * ‖closeGamma b (closePhase β y)‖} ≤
            C * closeAperture b / v ∧
          ∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
              (fun y => (closeAperture b * ‖closeGamma b (closePhase β y)‖) ^ 2) y
              ∂(shiftLaw χ Λ β.toNNReal) ≤ C * closeAperture b * v ∧
          ‖∫ y, Set.indicator {y | closeAperture b * ‖closeGamma b (closePhase β y)‖ ≤ v}
              (fun y => (closeAperture b : ℂ) * closeGamma b (closePhase β y)) y
              ∂(shiftLaw χ Λ β.toNNReal)‖ ≤ C * closeAperture b) ∧
        ‖closeMean (shiftLaw χ Λ β.toNNReal) β b‖ ≤ C ∧
        ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 2 ∂(shiftLaw χ Λ β.toNNReal) ≤
          2 / closeAperture b ∧
        ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 4 ∂(shiftLaw χ Λ β.toNNReal) ≤
          8 / closeAperture b ^ 3 := by
  obtain ⟨K, hK⟩ := hχ.2.1
  exact ⟨1 / 200, 300 * K + 10, by norm_num, by positivity, ang_moments_explicit hχ hK⟩

section Instances

/-- The cutoff `χ(y) = min(max(2 − 2|y|, 0), 1)` of (37.3) [ph:shift]. -/
def angular_exChi (y : ℝ) : ℝ := min (max (2 - 2 * |y|) 0) 1

end Instances

end Anderson2D.Transmission
