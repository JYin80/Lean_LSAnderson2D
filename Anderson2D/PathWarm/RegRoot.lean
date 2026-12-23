module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.Free.Kernel
public import Anderson2D.Free.Central

/-!
# The free root on the regular part of the window

On `e₀/2 ≤ |E| ≤ 4 − κ/2` the free equation of Lemma 2 [fr:root] has exactly one root at every
large size `𝔪` on an even torus of side at least `𝔪⁴`, and the root satisfies (19.2) [ts:root].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol

noncomputable section

namespace Anderson2D.PathWarm

open MeasureTheory Set
open scoped Real

/-! ### The density of states on the regular part -/

/-- The substitution `t = √(1 − k sin²θ)`, `k = 1 − b²`, in the density of states:
`∫_b^1 dt/(√(1 − t²) √(1 − (b/t)²) t) = ∫_0^{π/2} dθ/√(1 − k sin²θ)` for `0 < b < 1`. -/
private lemma regRoot_kernel_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∫ t in b..1, (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - (b / t) ^ 2) * t)⁻¹ =
      ∫ θ in (0 : ℝ)..π / 2, (Real.sqrt (1 - (1 - b ^ 2) * Real.sin θ ^ 2))⁻¹ := by
  set k : ℝ := 1 - b ^ 2 with hk
  have hk0 : 0 < k := by nlinarith
  set u : ℝ → ℝ := fun θ => 1 - k * Real.sin θ ^ 2 with hu
  set φ : ℝ → ℝ := fun θ => Real.sqrt (u θ) with hφ
  set φ' : ℝ → ℝ := fun θ => -(2 * k * Real.sin θ * Real.cos θ) / (2 * Real.sqrt (u θ))
    with hφ'
  have hu_lb : ∀ θ, b ^ 2 ≤ u θ := fun θ => by
    have := Real.sin_sq_le_one θ
    simp only [hu, hk]; nlinarith
  have hu_pos : ∀ θ, 0 < u θ := fun θ => lt_of_lt_of_le (by positivity) (hu_lb θ)
  have hderiv : ∀ θ, HasDerivAt φ (φ' θ) θ := by
    intro θ
    have h1 : HasDerivAt u (-(2 * k * Real.sin θ * Real.cos θ)) θ := by
      have := (hasDerivAt_const θ (1 : ℝ)).sub (((Real.hasDerivAt_sin θ).pow 2).const_mul k)
      convert this using 1
      simp; ring
    exact h1.sqrt (hu_pos θ).ne'
  have hpi := Real.pi_pos
  have hsin : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.sin θ ∧ Real.sin θ < 1 ∧ 0 < Real.cos θ := by
    intro θ hθ
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]), ?_,
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩⟩
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [hθ.1], hθ.2.le⟩ ⟨by linarith, le_rfl⟩ hθ.2
  have hanti : AntitoneOn φ (Ioo 0 (π / 2)) := by
    intro x hx y hy hxy
    apply Real.sqrt_le_sqrt
    have hsx := (hsin x hx).1
    have hs : Real.sin x ≤ Real.sin y := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hx.1], hx.2.le⟩ ⟨by linarith [hy.1], hy.2.le⟩ hxy
    have h2 : Real.sin x ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hsx.le hs 2
    simp only [hu]
    nlinarith [mul_le_mul_of_nonneg_left h2 hk0.le]
  have himage : φ '' Ioo 0 (π / 2) = Ioo b 1 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨h1, h2, -⟩ := hsin θ hθ
      have hS2 : Real.sin θ ^ 2 < 1 := by nlinarith
      constructor
      · rw [Real.lt_sqrt hb0.le]
        simp only [hu]
        nlinarith [mul_pos hk0 (sub_pos.2 hS2)]
      · rw [Real.sqrt_lt' one_pos]
        simp only [hu]
        nlinarith [mul_pos hk0 (pow_pos h1 2)]
    · have hc : ContinuousOn φ (Icc 0 (π / 2)) := by
        simp only [hφ, hu]; fun_prop
      have := intermediate_value_Ioo' (by linarith : (0 : ℝ) ≤ π / 2) hc
      have e1 : φ (π / 2) = b := by
        simp only [hφ, hu, hk, Real.sin_pi_div_two]
        rw [show (1 : ℝ) - (1 - b ^ 2) * 1 ^ 2 = b ^ 2 by ring, Real.sqrt_sq hb0.le]
      have e2 : φ 0 = 1 := by simp [hφ, hu]
      rwa [e1, e2] at this
  have hpt : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      -φ' θ • (Real.sqrt (1 - φ θ ^ 2) * Real.sqrt (1 - (b / φ θ) ^ 2) * φ θ)⁻¹ =
        (Real.sqrt (1 - k * Real.sin θ ^ 2))⁻¹ := by
    intro θ hθ
    obtain ⟨hS, -, hC⟩ := hsin θ hθ
    have hφ2 : φ θ ^ 2 = u θ := Real.sq_sqrt (hu_pos θ).le
    have hφ0 : 0 < φ θ := Real.sqrt_pos.mpr (hu_pos θ)
    have hA : 0 ≤ 1 - φ θ ^ 2 := by
      rw [hφ2]; simp only [hu]; linarith [mul_nonneg hk0.le (sq_nonneg (Real.sin θ))]
    have hB : 0 ≤ 1 - (b / φ θ) ^ 2 := by
      rw [div_pow, hφ2, sub_nonneg, div_le_one (hu_pos θ)]; exact hu_lb θ
    have hkey : Real.sqrt (1 - φ θ ^ 2) * Real.sqrt (1 - (b / φ θ) ^ 2) * φ θ =
        k * Real.sin θ * Real.cos θ := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt hA,
        Real.sq_sqrt hB, div_pow, hφ2]
      have hu0 := (hu_pos θ).ne'
      have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by rw [← Real.sin_sq_add_cos_sq θ]; ring
      field_simp
      rw [hc2]
      simp only [hu, hk]
      ring
    rw [hkey, smul_eq_mul, hφ']
    have hne : k * Real.sin θ * Real.cos θ ≠ 0 := by positivity
    have hsq : Real.sqrt (u θ) ≠ 0 := hφ0.ne'
    simp only [hu] at hsq ⊢
    field_simp
  rw [intervalIntegral.integral_of_le hb1.le, integral_Ioc_eq_integral_Ioo, ← himage,
    integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo
      (fun x _ => (hderiv x).hasDerivWithinAt) hanti,
    setIntegral_congr_fun measurableSet_Ioo hpt,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- For `0 < b ≤ 1`: `b² ≤ 1 − (1 − b²) sin²θ ≤ 1`. -/
private lemma regRoot_theta_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (θ : ℝ) :
    b ^ 2 ≤ 1 - (1 - b ^ 2) * Real.sin θ ^ 2 ∧ 1 - (1 - b ^ 2) * Real.sin θ ^ 2 ≤ 1 := by
  have h1 := Real.sin_sq_le_one θ
  have h0 := sq_nonneg (Real.sin θ)
  have hk : 0 ≤ 1 - b ^ 2 := by nlinarith
  constructor <;> nlinarith [mul_nonneg hk h0, mul_nonneg hk (sub_nonneg.2 h1)]

/-- For `0 < b ≤ 1` the integrand `θ ↦ (1 − (1 − b²) sin²θ)^{−1/2}` is continuous. -/
private lemma regRoot_theta_cont {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    Continuous fun θ : ℝ => (Real.sqrt (1 - (1 - b ^ 2) * Real.sin θ ^ 2))⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun θ =>
    (Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) (regRoot_theta_bounds hb0 hb1 θ).1)).ne'

/-- `2π²ρ(s) = ∫_0^{π/2} (1 − (1 − (|s|/4)²) sin²θ)^{−1/2} dθ` for `0 < |s| < 4`. -/
private lemma regRoot_two_pi_sq_dos {s : ℝ} (hs0 : 0 < |s|) (hs4 : |s| < 4) :
    2 * π ^ 2 * dos s = ∫ θ in (0 : ℝ)..π / 2,
      (Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹ := by
  rw [dos, ite_eq_left_of_eq_true _ _ (eq_true ⟨hs0, hs4⟩),
    regRoot_kernel_eq (by positivity) (by linarith),
    mul_inv_cancel_left₀ (by positivity)]

/-- The density of states is at least `1/(4π)` on `0 < |s| < 4`. -/
private lemma regRoot_dos_ge {s : ℝ} (hs0 : 0 < |s|) (hs4 : |s| < 4) : 1 / (4 * π) ≤ dos s := by
  have hb0 : 0 < |s| / 4 := by positivity
  have hb1 : |s| / 4 ≤ 1 := by linarith
  have hI := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ π / 2)
    intervalIntegrable_const ((regRoot_theta_cont hb0 hb1).intervalIntegrable _ _)
    (f := fun _ => (1 : ℝ)) fun θ _ => by
      have ⟨h1, h2⟩ := regRoot_theta_bounds hb0 hb1 θ
      have hp : 0 < Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2) :=
        Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) h1)
      rw [one_le_inv₀ hp]
      exact Real.sqrt_le_one.mpr h2
  rw [intervalIntegral.integral_const, ← regRoot_two_pi_sq_dos hs0 hs4] at hI
  simp only [sub_zero, smul_eq_mul, mul_one] at hI
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- The density of states is at most `1/(π|s|)` on `0 < |s| < 4`. -/
private lemma regRoot_dos_le {s : ℝ} (hs0 : 0 < |s|) (hs4 : |s| < 4) :
    dos s ≤ 1 / (π * |s|) := by
  have hb0 : 0 < |s| / 4 := by positivity
  have hb1 : |s| / 4 ≤ 1 := by linarith
  have hI := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ π / 2)
    ((regRoot_theta_cont hb0 hb1).intervalIntegrable _ _) intervalIntegrable_const
    (g := fun _ => (|s| / 4)⁻¹) fun θ _ => by
      have h1 := (regRoot_theta_bounds hb0 hb1 θ).1
      exact inv_anti₀ hb0 ((Real.le_sqrt hb0.le (by nlinarith)).2 h1)
  rw [intervalIntegral.integral_const, ← regRoot_two_pi_sq_dos hs0 hs4] at hI
  simp only [sub_zero, smul_eq_mul] at hI
  rw [le_div_iff₀ (by positivity)]
  have e : π / 2 * (|s| / 4)⁻¹ = 2 * π / |s| := by field_simp; ring
  rw [e, le_div_iff₀ hs0] at hI
  nlinarith [Real.pi_pos]

/-- `|x^{−1/2} − y^{−1/2}| ≤ |x − y|/(2β³)` for `x, y ≥ β²`, `β > 0`. -/
private lemma regRoot_inv_sqrt_sub {x y β : ℝ} (hβ : 0 < β) (hx : β ^ 2 ≤ x) (hy : β ^ 2 ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x - y| / (2 * β ^ 3) := by
  have hsx : β ≤ Real.sqrt x := (Real.le_sqrt hβ.le (by nlinarith)).2 hx
  have hsy : β ≤ Real.sqrt y := (Real.le_sqrt hβ.le (by nlinarith)).2 hy
  have hx0 : 0 < Real.sqrt x := hβ.trans_le hsx
  have hy0 : 0 < Real.sqrt y := hβ.trans_le hsy
  have hx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by nlinarith)
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by nlinarith)
  have e : (Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹ =
      (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    field_simp
    linear_combination hy2 - hx2
  rw [e, abs_div, abs_sub_comm y x, abs_of_pos (by positivity :
    (0 : ℝ) < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have h1 : β * β ≤ Real.sqrt x * Real.sqrt y := mul_le_mul hsx hsy hβ.le hx0.le
  have h2 : 2 * β ≤ Real.sqrt x + Real.sqrt y := by linarith
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

/-- The density of states is Lipschitz with constant `1/(16πβ³)` on `4β ≤ |s| < 4`. -/
private lemma regRoot_dos_lip {β s t : ℝ} (hβ : 0 < β) (hs : 4 * β ≤ |s|) (hs4 : |s| < 4)
    (ht : 4 * β ≤ |t|) (ht4 : |t| < 4) :
    |dos s - dos t| ≤ 1 / (16 * π * β ^ 3) * |s - t| := by
  have hbs : 0 < |s| / 4 := by linarith
  have hbt : 0 < |t| / 4 := by linarith
  have hcs := regRoot_theta_cont hbs (by linarith)
  have hct := regRoot_theta_cont hbt (by linarith)
  have hdiff : 2 * π ^ 2 * (dos s - dos t) = ∫ θ in (0 : ℝ)..π / 2,
      ((Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹ -
        (Real.sqrt (1 - (1 - (|t| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹) := by
    rw [mul_sub, regRoot_two_pi_sq_dos (by linarith) hs4, regRoot_two_pi_sq_dos (by linarith) ht4,
      intervalIntegral.integral_sub (hcs.intervalIntegrable _ _) (hct.intervalIntegrable _ _)]
  have hst : |s ^ 2 - t ^ 2| ≤ 8 * |s - t| := by
    rw [show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, abs_mul, mul_comm]
    gcongr
    linarith [abs_add_le s t]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (π / 2),
      ‖(Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹ -
        (Real.sqrt (1 - (1 - (|t| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹‖ ≤ |s - t| / (4 * β ^ 3) := by
    intro θ _
    have h1 := (regRoot_theta_bounds hbs (by linarith) θ).1
    have h2 := (regRoot_theta_bounds hbt (by linarith) θ).1
    have hβs : β ^ 2 ≤ (|s| / 4) ^ 2 := pow_le_pow_left₀ hβ.le (by linarith) 2
    have hβt : β ^ 2 ≤ (|t| / 4) ^ 2 := pow_le_pow_left₀ hβ.le (by linarith) 2
    rw [Real.norm_eq_abs]
    refine (regRoot_inv_sqrt_sub hβ (hβs.trans h1) (hβt.trans h2)).trans ?_
    have e : 1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2 - (1 - (1 - (|t| / 4) ^ 2) *
        Real.sin θ ^ 2) = (s ^ 2 - t ^ 2) / 16 * Real.sin θ ^ 2 := by
      rw [div_pow, div_pow, sq_abs, sq_abs]; ring
    rw [e, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (Real.sin θ))]
    have hS := Real.sin_sq_le_one θ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : |s ^ 2 - t ^ 2| / |(16 : ℝ)| * Real.sin θ ^ 2 ≤ |s - t| / 2 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      calc |s ^ 2 - t ^ 2| / 16 * Real.sin θ ^ 2 ≤ |s ^ 2 - t ^ 2| / 16 * 1 := by gcongr
        _ ≤ |s - t| / 2 := by linarith
    nlinarith [pow_pos hβ 3]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [← hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π ^ 2),
    sub_zero, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at hn
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  have hpi := Real.pi_pos
  have : 2 * π ^ 2 * |dos s - dos t| * (8 * β ^ 3) ≤ |s - t| * π := by
    have := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ 8 * β ^ 3)
    calc _ ≤ |s - t| / (4 * β ^ 3) * (π / 2) * (8 * β ^ 3) := this
      _ = |s - t| * π := by field_simp; ring
  nlinarith

/-- The density of states is nonnegative. -/
private lemma regRoot_dos_nonneg (s : ℝ) : 0 ≤ dos s := by
  by_cases h : 0 < |s| ∧ |s| < 4
  · exact le_trans (by positivity) (regRoot_dos_ge h.1 h.2)
  · simp only [dos, h, ↓reduceIte, le_refl]

/-- The density of states is integrable on `[−4, 4]` with total mass `1`. -/
private lemma regRoot_dos_int :
    IntervalIntegrable dos volume (-4) 4 ∧
      IntervalIntegrable (fun s => (dos s : ℂ)) volume (-4) 4 ∧
      ∫ s in (-4 : ℝ)..4, dos s = 1 := by
  have h := torusAvg_comp_symbol (fun _ => (1 : ℂ)) continuous_const
  have h1 : torusAvg (fun _ => (1 : ℂ)) = 1 := by
    simp only [torusAvg, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      mul_one]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  simp only [mul_one, h1] at h
  have hC : IntervalIntegrable (fun s => (dos s : ℂ)) volume (-4) 4 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [← h]; norm_num)
  rw [intervalIntegral.integral_ofReal] at h
  have h2 : ∫ s in (-4 : ℝ)..4, dos s = 1 := by exact_mod_cast h.symm
  refine ⟨?_, hC, h2⟩
  refine hC.norm.congr fun s _ => ?_
  simp only [Complex.norm_real, Real.norm_of_nonneg (regRoot_dos_nonneg s)]

/-- The Cauchy integral `∫ρg` of a continuous `g`, with `ρ` subtracted at `α` on the interval
`|s − α| ≤ r` where `ρ` is `ℓ`-Lipschitz, as in §5.1.2 [sc-A3-2]: if `|g| ≤ M` off the
interval and `|s − α| |g(s)| ≤ N` on it, then `|∫ρg| ≤ M + 2rℓN + ρ(α) |∫_{α−r}^{α+r} g|`. -/
private lemma regRoot_split (g : ℝ → ℂ) (hg : Continuous g) {α r ℓ M N : ℝ} (hr : 0 < r)
    (hα : |α| + r < 4) (hM0 : 0 ≤ M) (hℓ : 0 ≤ ℓ)
    (hM : ∀ s, r ≤ |s - α| → ‖g s‖ ≤ M) (hN : ∀ s, |s - α| ≤ r → |s - α| * ‖g s‖ ≤ N)
    (hlip : ∀ s, |s - α| ≤ r → |dos s - dos α| ≤ ℓ * |s - α|) :
    ‖∫ s in (-4 : ℝ)..4, (dos s : ℂ) * g s‖ ≤
      M + 2 * r * (ℓ * N) + dos α * ‖∫ s in (α - r)..(α + r), g s‖ := by
  obtain ⟨hdI, hdC, hd1⟩ := regRoot_dos_int
  have hα1 : -4 ≤ α - r := by linarith [neg_abs_le α]
  have hα2 : α + r ≤ 4 := by linarith [le_abs_self α]
  have hαr : α - r ≤ α + r := by linarith
  have hsub : ∀ {f : ℝ → ℂ}, IntervalIntegrable f volume (-4) 4 → ∀ a b : ℝ, -4 ≤ a → a ≤ b →
      b ≤ 4 → IntervalIntegrable f volume a b := fun hf a b h1 h2 h3 =>
    hf.mono_set (by rw [uIcc_of_le h2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc h1 h3)
  have hsubR : ∀ a b : ℝ, -4 ≤ a → a ≤ b → b ≤ 4 → IntervalIntegrable dos volume a b :=
    fun a b h1 h2 h3 =>
      hdI.mono_set (by rw [uIcc_of_le h2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc h1 h3)
  have hf : IntervalIntegrable (fun s => (dos s : ℂ) * g s) volume (-4) 4 :=
    hdC.mul_continuousOn hg.continuousOn
  have hnorm : ∀ t, ‖(dos t : ℂ) * g t‖ = dos t * ‖g t‖ := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (regRoot_dos_nonneg t)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub hf (-4) (α - r) le_rfl hα1
      (by linarith)) (hsub hf (α - r) 4 hα1 (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub hf (α - r) (α + r) hα1 hαr hα2)
      (hsub hf (α + r) 4 (by linarith) hα2 le_rfl)]
  have h1 : ‖∫ s in (-4 : ℝ)..(α - r), (dos s : ℂ) * g s‖ ≤
      ∫ s in (-4 : ℝ)..(α - r), M * dos s := by
    refine intervalIntegral.norm_integral_le_of_norm_le hα1 (ae_of_all _ fun t ht => ?_)
      ((hsubR _ _ le_rfl hα1 (by linarith)).const_mul M)
    rw [hnorm, mul_comm M]
    refine mul_le_mul_of_nonneg_left (hM t (le_abs.2 (Or.inr (by linarith [ht.2]))))
      (regRoot_dos_nonneg t)
  have h3 : ‖∫ s in (α + r)..4, (dos s : ℂ) * g s‖ ≤ ∫ s in (α + r)..4, M * dos s := by
    refine intervalIntegral.norm_integral_le_of_norm_le hα2 (ae_of_all _ fun t ht => ?_)
      ((hsubR _ _ (by linarith) hα2 le_rfl).const_mul M)
    rw [hnorm, mul_comm M]
    refine mul_le_mul_of_nonneg_left (hM t (le_abs.2 (Or.inl (by linarith [ht.1]))))
      (regRoot_dos_nonneg t)
  have htot : (∫ s in (-4 : ℝ)..(α - r), M * dos s) + ∫ s in (α + r)..4, M * dos s ≤ M := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hsubR (-4) (α - r) le_rfl hα1 (by linarith)) (hsubR (α - r) 4 hα1 (by linarith) le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsubR (α - r) (α + r) hα1 hαr hα2) (hsubR (α + r) 4 (by linarith) hα2 le_rfl), hd1]
      at hsplit
    have hmid : 0 ≤ ∫ s in (α - r)..(α + r), dos s :=
      intervalIntegral.integral_nonneg hαr fun s _ => regRoot_dos_nonneg s
    nlinarith
  have hmid : ‖∫ s in (α - r)..(α + r), (dos s : ℂ) * g s‖ ≤
      2 * r * (ℓ * N) + dos α * ‖∫ s in (α - r)..(α + r), g s‖ := by
    have hfm := hsub hf (α - r) (α + r) hα1 hαr hα2
    have hgm : IntervalIntegrable (fun s => (dos α : ℂ) * g s) volume (α - r) (α + r) :=
      (hg.const_smul (dos α : ℂ)).intervalIntegrable _ _
    have e : ∫ s in (α - r)..(α + r), (dos s : ℂ) * g s =
        (∫ s in (α - r)..(α + r), ((dos s : ℂ) * g s - (dos α : ℂ) * g s)) +
          (dos α : ℂ) * ∫ s in (α - r)..(α + r), g s := by
      rw [intervalIntegral.integral_sub hfm hgm, intervalIntegral.integral_const_mul]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hb : ∀ x ∈ Set.uIoc (α - r) (α + r), ‖(dos x : ℂ) * g x - (dos α : ℂ) * g x‖ ≤
          ℓ * N := by
        intro x hx
        rw [uIoc_of_le hαr] at hx
        have hxa : |x - α| ≤ r := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |dos x - dos α| * ‖g x‖ ≤ ℓ * |x - α| * ‖g x‖ := by
              gcongr; exact hlip x hxa
          _ = ℓ * (|x - α| * ‖g x‖) := by ring
          _ ≤ ℓ * N := by gcongr; exact hN x hxa
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
      rw [show α + r - (α - r) = 2 * r by ring, abs_of_pos (by linarith)]; ring
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (regRoot_dos_nonneg α)]
  calc _ ≤ ‖∫ s in (-4 : ℝ)..(α - r), (dos s : ℂ) * g s‖ +
        (‖∫ s in (α - r)..(α + r), (dos s : ℂ) * g s‖ +
          ‖∫ s in (α + r)..4, (dos s : ℂ) * g s‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

/-! ### The free integral near the regular part of the axis -/

/-- `s − z ≠ 0` for real `s` and `Im z > 0`. -/
private lemma regRoot_sub_ne {z : ℂ} (hz : 0 < z.im) (s : ℝ) : (s : ℂ) - z ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  exact hz.ne' this

/-- Real and imaginary parts of `(s − z)⁻¹` for real `s`. -/
private lemma regRoot_inv_eq (z : ℂ) (s : ℝ) :
    ((s : ℂ) - z)⁻¹ = (((s - z.re) / ((s - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) +
      Complex.I * ((z.im / ((s - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

/-- `|s − Re z| ≤ |s − z|` for real `s`. -/
private lemma regRoot_le_norm_sub {z : ℂ} (s : ℝ) : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by
  have := Complex.abs_re_le_norm ((s : ℂ) - z)
  simpa using this

/-- For `z = α + iη`, `η > 0`: `s − z ≠ 0` for real `s`, and
`|∫_{α−r}^{α+r} (s − z)⁻¹ ds| = 2|arctan(r/η)| ≤ π`. -/
private lemma regRoot_int_inv {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    (∀ s : ℝ, (s : ℂ) - z ≠ 0) ∧ ‖∫ s in (z.re - r)..(z.re + r), ((s : ℂ) - z)⁻¹‖ ≤ π := by
  refine ⟨regRoot_sub_ne hz, ?_⟩
  set α := z.re with hα
  set η := z.im with hη
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((1 / 2 * Real.log ((s - α) ^ 2 + η ^ 2) : ℝ) : ℂ) +
      Complex.I * (Real.arctan ((s - α) / η) : ℂ)) (((s : ℂ) - z)⁻¹) s := by
    intro s
    have hq : 0 < (s - α) ^ 2 + η ^ 2 := by positivity
    have hq' : HasDerivAt (fun t : ℝ => (t - α) ^ 2 + η ^ 2) (2 * (s - α)) s := by
      have := (((hasDerivAt_id' s).sub_const α).pow 2).add_const (η ^ 2)
      convert this using 1
      norm_num
    have h1 := (hq'.log hq.ne').const_mul (1 / 2)
    have h2 := ((hasDerivAt_id' s).sub_const α |>.div_const η).arctan
    refine (h1.ofReal_comp.add (h2.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
    rw [regRoot_inv_eq z s, ← hα, ← hη]
    have hη0 : η ≠ 0 := hz.ne'
    congr 2
    · field_simp
    · field_simp
      rw [add_comm]
  set G : ℝ → ℂ := fun s => ((1 / 2 * Real.log ((s - α) ^ 2 + η ^ 2) : ℝ) : ℂ) +
    Complex.I * (Real.arctan ((s - α) / η) : ℂ) with hG
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Continuous.inv₀ (by fun_prop) (regRoot_sub_ne hz)).intervalIntegrable _ _)]
  have e : G (α + r) - G (α - r) =
      Complex.I * ((Real.arctan (r / η) - Real.arctan (-r / η) : ℝ) : ℂ) := by
    simp only [hG, add_sub_cancel_left, sub_sub_cancel_left, neg_sq]
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have a1 := Real.arctan_lt_pi_div_two (r / η)
  have a2 := Real.neg_pi_div_two_lt_arctan (r / η)
  have a3 := Real.arctan_lt_pi_div_two (-r / η)
  have a4 := Real.neg_pi_div_two_lt_arctan (-r / η)
  constructor <;> linarith

/-- `|∫_{α−r}^{α+r} (s − z)⁻² ds| ≤ 2/r` for `z = α + iη`, `η > 0`, `r > 0`. -/
private lemma regRoot_int_inv_sq {z : ℂ} (hz : 0 < z.im) {r : ℝ} (hr : 0 < r) :
    ‖∫ s in (z.re - r)..(z.re + r), ((s : ℂ) - z)⁻¹ ^ 2‖ ≤ 2 / r := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -((s : ℂ) - z)⁻¹) (((s : ℂ) - z)⁻¹ ^ 2) s := by
    intro s
    have h : HasDerivAt (fun s : ℝ => -((s : ℂ) - z)⁻¹) (-(-1 / ((s : ℂ) - z) ^ 2)) s :=
      (((hasDerivAt_id (s : ℂ)).sub_const z).inv (regRoot_sub_ne hz s)).comp_ofReal.neg
    refine h.congr_deriv ?_
    rw [neg_div, neg_neg, one_div, inv_pow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((Continuous.inv₀ (by fun_prop) (regRoot_sub_ne hz)).pow 2).intervalIntegrable _ _)]
  have hb : ∀ s : ℝ, r ≤ |s - z.re| → ‖((s : ℂ) - z)⁻¹‖ ≤ 1 / r := fun s hs => by
    rw [norm_inv, one_div]
    exact inv_anti₀ hr (hs.trans (regRoot_le_norm_sub s))
  have b1 := hb (z.re + r) (by rw [add_sub_cancel_left, abs_of_pos hr])
  have b2 := hb (z.re - r) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr])
  calc ‖-((((z.re + r : ℝ)) : ℂ) - z)⁻¹ - -((((z.re - r : ℝ)) : ℂ) - z)⁻¹‖
      ≤ ‖((((z.re + r : ℝ)) : ℂ) - z)⁻¹‖ + ‖((((z.re - r : ℝ)) : ℂ) - z)⁻¹‖ := by
        rw [neg_sub_neg]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    _ ≤ 2 / r := by rw [show 2 / r = 1 / r + 1 / r by ring]; linarith

/-- §5.1.2 [sc-A3-2]: for `4β + r ≤ |α|`, `|α| + r < 4` and `z = α + iη`, `η > 0`,
`|F(z)| ≤ 1/r + 2rℓ + Dπ` and `|∫_p (e − z)⁻²| ≤ 1/r² + rℓ/η + 2D/r`, with
`ℓ = 1/(16πβ³)` and `D = 1/(4πβ)`. -/
private lemma regRoot_F_bounds {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) {z : ℂ} (hz : 0 < z.im)
    (h1 : 4 * β + r ≤ |z.re|) (h2 : |z.re| + r < 4) :
    ‖freeTorusAvg z‖ ≤ 1 / r + 2 * r * (1 / (16 * π * β ^ 3)) + 1 / (4 * π * β) * π ∧
    ‖torusAvg (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤
      1 / r ^ 2 + r * (1 / (16 * π * β ^ 3)) / z.im + 1 / (4 * π * β) * (2 / r) := by
  set α := z.re with hα
  set η := z.im with hη
  set ℓ := 1 / (16 * π * β ^ 3) with hℓ_def
  set D := 1 / (4 * π * β) with hD_def
  have hpi := Real.pi_pos
  have hlip : ∀ s, |s - α| ≤ r → |dos s - dos α| ≤ ℓ * |s - α| := by
    intro s hs
    have e1 := abs_sub_abs_le_abs_sub α s
    have e2 := abs_sub_abs_le_abs_sub s α
    rw [abs_sub_comm] at e1
    exact regRoot_dos_lip hβ (by linarith) (by linarith) (by linarith) (by linarith)
  have hD : dos α ≤ D := by
    refine (regRoot_dos_le (by linarith) (by linarith)).trans ?_
    rw [hD_def]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hℓ : 0 ≤ ℓ := by positivity
  have hc1 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (regRoot_sub_ne hz)
  have hc2 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ ^ 2 := hc1.pow 2
  have hM1 : ∀ s : ℝ, r ≤ |s - α| → ‖((s : ℂ) - z)⁻¹‖ ≤ 1 / r := fun s hs => by
    rw [norm_inv, one_div]
    exact inv_anti₀ hr (hs.trans (regRoot_le_norm_sub s))
  have hsq : ∀ s : ℝ, ‖(s : ℂ) - z‖ ^ 2 = (s - α) ^ 2 + η ^ 2 := fun s => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have hpos : ∀ s : ℝ, 0 < ‖(s : ℂ) - z‖ := fun s => norm_pos_iff.2 (regRoot_sub_ne hz s)
  constructor
  · have e := torusAvg_comp_symbol (fun s : ℝ => ((s : ℂ) - z)⁻¹) hc1
    rw [freeTorusAvg, e]
    refine (regRoot_split _ hc1 (N := 1) hr (by linarith) (by positivity) hℓ hM1 (fun s _ => ?_)
      hlip).trans ?_
    · rw [norm_inv, ← div_eq_mul_inv, div_le_one (hpos s)]
      exact regRoot_le_norm_sub s
    · have := mul_le_mul hD (regRoot_int_inv hz r).2 (norm_nonneg _) (by positivity)
      rw [← hα] at this
      rw [mul_one]
      linarith
  · have e := torusAvg_comp_symbol (fun s : ℝ => ((s : ℂ) - z)⁻¹ ^ 2) hc2
    rw [e]
    refine (regRoot_split _ hc2 (M := 1 / r ^ 2) (N := 1 / (2 * η)) hr (by linarith)
      (by positivity) hℓ
      (fun s hs => ?_) (fun s _ => ?_) hlip).trans ?_
    · rw [norm_pow, show 1 / r ^ 2 = (1 / r) ^ 2 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM1 s hs) 2
    · rw [norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, hsq,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have := sq_nonneg (|s - α| - η)
      rw [sub_sq, sq_abs] at this
      nlinarith
    · have := mul_le_mul hD (regRoot_int_inv_sq hz hr) (norm_nonneg _) (by positivity)
      rw [← hα] at this
      have e2 : 2 * r * (ℓ * (1 / (2 * η))) = r * ℓ / η := by
        field_simp
      rw [e2]
      linarith

/-- `Im F(z) ≥ 1/(4π)` when the interval `|s − Re z| ≤ Im z` lies in `0 < |s| < 4`. -/
private lemma regRoot_F_im {z : ℂ} (hz : 0 < z.im)
    (hreg : ∀ s, |s - z.re| ≤ z.im → 0 < |s| ∧ |s| < 4) :
    1 / (4 * π) ≤ (freeTorusAvg z).im := by
  obtain ⟨hdI, hdC, -⟩ := regRoot_dos_int
  set α := z.re with hα
  set η := z.im with hη
  have hpi := Real.pi_pos
  have hc1 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (regRoot_sub_ne hz)
  have e := torusAvg_comp_symbol (fun s : ℝ => ((s : ℂ) - z)⁻¹) hc1
  have hf : IntervalIntegrable (fun s => (dos s : ℂ) * ((s : ℂ) - z)⁻¹) volume (-4) 4 :=
    hdC.mul_continuousOn hc1.continuousOn
  have him : (freeTorusAvg z).im = ∫ s in (-4 : ℝ)..4, dos s * (η / ((s - α) ^ 2 + η ^ 2)) := by
    rw [freeTorusAvg, e, ← Complex.imCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hf]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Complex.imCLM_apply]
    rw [regRoot_inv_eq z s, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    rfl
  have ha := (hreg (α - η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hz])).2
  have hb := (hreg (α + η) (by rw [add_sub_cancel_left, abs_of_pos hz])).2
  have hα1 : -4 ≤ α - η := by linarith [neg_abs_le (α - η)]
  have hα2 : α + η ≤ 4 := by linarith [le_abs_self (α + η)]
  have hk : IntervalIntegrable (fun s => dos s * (η / ((s - α) ^ 2 + η ^ 2))) volume (-4) 4 :=
    hdI.mul_continuousOn (Continuous.continuousOn (by
      refine continuous_const.div (by fun_prop) fun s => ?_
      positivity))
  have hmono := intervalIntegral.integral_mono_interval hα1 (by linarith) hα2
    (ae_of_all _ fun s => mul_nonneg (regRoot_dos_nonneg s) (by positivity)) hk
  have hlow := intervalIntegral.integral_mono_on (μ := volume) (by linarith : α - η ≤ α + η)
    intervalIntegrable_const
    (hk.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hα1 hα2))
    (f := fun _ => 1 / (4 * π) * (1 / (2 * η))) fun s hs => by
      have hsα : |s - α| ≤ η := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨h0, h4⟩ := hreg s hsα
      have hsq : (s - α) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsα 2
      refine mul_le_mul (regRoot_dos_ge h0 h4) ?_ (by positivity) (regRoot_dos_nonneg s)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have e2 : (α + η - (α - η)) * (1 / (4 * π) * (1 / (2 * η))) = 1 / (4 * π) := by
    field_simp; ring
  rw [him]
  linarith

/-! ### Grid errors and the fixed point -/

/-- `e(p) − z ≠ 0` for `Im z > 0`. -/
private lemma regRoot_symbol_sub_ne {z : ℂ} (hz : 0 < z.im) (p : ℝ × ℝ) :
    (symbol p : ℂ) - z ≠ 0 :=
  regRoot_sub_ne hz (symbol p)

/-- The derivative of `F_L` at `z`, `Im z > 0`, is the grid average of `(e − z)⁻²`. -/
private lemma regRoot_hasDerivAt_F_L (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (freeGreenAvg L) (gridAvg L fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2) z := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Site L)),
      HasDerivAt (fun w => ((symbol (freq L k.1, freq L k.2) : ℂ) - w)⁻¹)
        (((symbol (freq L k.1, freq L k.2) : ℂ) - z)⁻¹ ^ 2) z := by
    intro k _
    have h := ((hasDerivAt_id z).const_sub (symbol (freq L k.1, freq L k.2) : ℂ)).inv
      (regRoot_symbol_sub_ne hz _)
    refine h.congr_deriv ?_
    simp only [neg_neg, one_div, inv_pow, id]
  exact (HasDerivAt.fun_sum hk).const_mul _

/-- For `η = Im z > 0`: `e(p) − z ≠ 0`, and `p ↦ (e(p) − z)⁻¹` is `4/η²`-Lipschitz (sup
metric). -/
private lemma regRoot_lip_inv (z : ℂ) (hz : 0 < z.im) (p q : ℝ × ℝ) :
    (symbol p : ℂ) - z ≠ 0 ∧
      ‖((symbol p : ℂ) - z)⁻¹ - ((symbol q : ℂ) - z)⁻¹‖ ≤ 4 / z.im ^ 2 * dist p q := by
  refine ⟨regRoot_symbol_sub_ne hz p, ?_⟩
  have hlow : ∀ r : ℝ × ℝ, z.im ≤ ‖(symbol r : ℂ) - z‖ := by
    intro r
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [abs_of_pos hz]
  have h1 : |q.1 - p.1| ≤ dist p q := by
    rw [abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |q.2 - p.2| ≤ dist p q := by
    rw [abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hsym : |symbol q - symbol p| ≤ 4 * dist p q := by
    have c1 := abs_le.mp ((Real.abs_cos_sub_cos_le q.1 p.1).trans h1)
    have c2 := abs_le.mp ((Real.abs_cos_sub_cos_le q.2 p.2).trans h2)
    rw [abs_le]
    unfold symbol
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  have hnum : ‖((symbol q : ℂ) - z) - ((symbol p : ℂ) - z)‖ = |symbol q - symbol p| := by
    rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [inv_sub_inv (regRoot_symbol_sub_ne hz p) (regRoot_symbol_sub_ne hz q), norm_div, norm_mul,
    hnum, div_mul_eq_mul_div, sq]
  exact div_le_div₀ (by positivity) hsym (mul_pos hz hz)
    (mul_le_mul (hlow p) (hlow q) hz.le (norm_nonneg _))

/-- `p ↦ (e(p) − z)⁻²` is `8/η³`-Lipschitz (sup metric), `η = Im z > 0`. -/
private lemma regRoot_lip_sq (z : ℂ) (hz : 0 < z.im) :
    LipschitzWith (Real.toNNReal (8 / z.im ^ 3))
      fun p : ℝ × ℝ => ((symbol p : ℂ) - z)⁻¹ ^ 2 := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hb : ∀ r : ℝ × ℝ, ‖((symbol r : ℂ) - z)⁻¹‖ ≤ 1 / z.im := fun r => by
    rw [norm_inv, one_div]
    refine inv_anti₀ hz (le_trans ?_ (Complex.abs_im_le_norm _))
    simp [abs_of_pos hz]
  rw [sq_sub_sq, norm_mul, mul_comm]
  have hs : ‖((symbol p : ℂ) - z)⁻¹ + ((symbol q : ℂ) - z)⁻¹‖ ≤ 2 / z.im := by
    refine (norm_add_le _ _).trans ?_
    rw [show 2 / z.im = 1 / z.im + 1 / z.im by ring]
    linarith [hb p, hb q]
  calc ‖((symbol p : ℂ) - z)⁻¹ - ((symbol q : ℂ) - z)⁻¹‖ *
        ‖((symbol p : ℂ) - z)⁻¹ + ((symbol q : ℂ) - z)⁻¹‖ ≤
        4 / z.im ^ 2 * dist p q * (2 / z.im) :=
        mul_le_mul (regRoot_lip_inv z hz p q).2 hs (norm_nonneg _) (by positivity)
    _ = 8 / z.im ^ 3 * dist p q := by field_simp; ring

/-- Grid error of `(e − z)⁻²`: at most `16π/(L η³)`, `η = Im z > 0`. -/
private lemma regRoot_grid_sq (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) :
    ‖gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2) -
        torusAvg (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤ 16 * π / (L * z.im ^ 3) := by
  refine (gridAvg_sub_torusAvg_le _ _ (regRoot_lip_sq z hz)).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp
  ring

/-- Fixed point on a rectangle: if `a ≤ Im F_L ≤ b`, `|Re F_L| ≤ R` and `γ|F_L′| ≤ 1/2` on
`|Re z − E| ≤ γR`, `γa ≤ Im z ≤ γb`, the free equation of Lemma 2 [fr:root] has a root
`m` with `a ≤ Im m ≤ b` and `|Re m| ≤ R`. -/
private lemma regRoot_contract (L : ℕ) [NeZero L] (E γ a b R : ℝ) (hγ : 0 < γ) (ha : 0 < a)
    (hab : a ≤ b) (hR : 0 ≤ R)
    (hK : ∀ z : ℂ, |z.re - E| ≤ γ * R → γ * a ≤ z.im → z.im ≤ γ * b →
      a ≤ (freeGreenAvg L z).im ∧ (freeGreenAvg L z).im ≤ b ∧ |(freeGreenAvg L z).re| ≤ R ∧
        γ * ‖gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤ 1 / 2) :
    ∃ m : ℂ, FreeRoot L E γ m ∧ a ≤ m.im ∧ m.im ≤ b ∧ |m.re| ≤ R := by
  set K : Set ℂ := {z | z.re ≤ E + γ * R} ∩ {z | E - γ * R ≤ z.re} ∩ {z | γ * a ≤ z.im} ∩
    {z | z.im ≤ γ * b} with hKdef
  have hmem : ∀ z ∈ K, |z.re - E| ≤ γ * R ∧ γ * a ≤ z.im ∧ z.im ≤ γ * b := by
    rintro z ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨abs_le.2 ⟨by simp only [Set.mem_ofPred_eq] at h2; linarith,
      by simp only [Set.mem_ofPred_eq] at h1; linarith⟩, h3, h4⟩
  have hmem' : ∀ z : ℂ, |z.re - E| ≤ γ * R → γ * a ≤ z.im → z.im ≤ γ * b → z ∈ K := by
    intro z h1 h2 h3
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    exact ⟨⟨⟨by simp only [Set.mem_ofPred_eq]; linarith,
      by simp only [Set.mem_ofPred_eq]; linarith⟩,
      h2⟩, h3⟩
  have hpos : ∀ z ∈ K, 0 < z.im := fun z hz => lt_of_lt_of_le (by positivity) (hmem z hz).2.1
  set f : ℂ → ℂ := fun z => (E : ℂ) + (γ : ℂ) * freeGreenAvg L z with hf
  have hfre : ∀ z, (f z).re = E + γ * (freeGreenAvg L z).re := fun z => by simp [hf]
  have hfim : ∀ z, (f z).im = γ * (freeGreenAvg L z).im := fun z => by simp [hf]
  have hmaps : Set.MapsTo f K K := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hmem z hz
    obtain ⟨k1, k2, k3, -⟩ := hK z h1 h2 h3
    refine hmem' _ ?_ ?_ ?_
    · rw [hfre, add_sub_cancel_left, abs_mul, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left k3 hγ.le
    · rw [hfim]; exact mul_le_mul_of_nonneg_left k1 hγ.le
    · rw [hfim]; exact mul_le_mul_of_nonneg_left k2 hγ.le
  have hconv : Convex ℝ K :=
    (((convex_halfSpace_re_le _).inter (convex_halfSpace_re_ge _)).inter
      (convex_halfSpace_im_ge _)).inter (convex_halfSpace_im_le _)
  have hclosed : IsClosed K :=
    (((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)).inter
      (isClosed_le continuous_const Complex.continuous_im)).inter
      (isClosed_le Complex.continuous_im continuous_const)
  have hderiv : ∀ z ∈ K, HasDerivAt f ((γ : ℂ) *
      gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)) z := fun z hz =>
    ((regRoot_hasDerivAt_F_L L (hpos z hz)).const_mul (γ : ℂ)).const_add (E : ℂ)
  let C : NNReal := ⟨1 / 2, by norm_num⟩
  have hlip : LipschitzOnWith C f K := by
    refine hconv.lipschitzOnWith_of_nnNorm_deriv_le (fun z hz => (hderiv z hz).differentiableAt)
      fun z hz => ?_
    rw [(hderiv z hz).deriv]
    change ‖(γ : ℂ) * gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤ 1 / 2
    obtain ⟨h1, h2, h3⟩ := hmem z hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
    exact (hK z h1 h2 h3).2.2.2
  have hcontr : ContractingWith C (hmaps.restrict f K K) := by
    refine ⟨?_, hlip.mapsToRestrict hmaps⟩
    change (1 / 2 : ℝ) < 1
    norm_num
  have h0 : (E : ℂ) + Complex.I * ((γ * a : ℝ) : ℂ) ∈ K := by
    refine hmem' _ ?_ ?_ ?_ <;> simp <;> nlinarith
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' hclosed.isComplete hmaps h0
    (edist_ne_top _ _)
  have hEy : (E : ℂ) + (γ : ℂ) * freeGreenAvg L y = y := hfix
  obtain ⟨h1, h2, h3⟩ := hmem y hy
  obtain ⟨k1, k2, k3, -⟩ := hK y h1 h2 h3
  exact ⟨freeGreenAvg L y, ⟨by rw [hEy]; exact hpos y hy, by rw [hEy]⟩, k1, k2, k3⟩

/-! ### The constants -/

/-- For `𝔪 ≥ 1`, `L ≥ 𝔪⁴` and `η ≥ a/𝔪`: `L η² ≥ 𝔪a²` and `L η³ ≥ 𝔪a³`. -/
private lemma regRoot_grid_scale {a 𝔪 η : ℝ} (L : ℕ) (ha0 : 0 < a) (hm1 : 1 ≤ 𝔪)
    (hL4 : 𝔪 ^ 4 ≤ (L : ℝ)) (hη : a / 𝔪 ≤ η) :
    𝔪 * a ^ 2 ≤ L * η ^ 2 ∧ 𝔪 * a ^ 3 ≤ L * η ^ 3 := by
  have hm0 : 0 < 𝔪 := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have e2 : 𝔪 ^ 4 * (a / 𝔪) ^ 2 = 𝔪 ^ 2 * a ^ 2 := by field_simp
  have e3 : 𝔪 ^ 4 * (a / 𝔪) ^ 3 = 𝔪 * a ^ 3 := by field_simp
  have k2 : 𝔪 ^ 4 * (a / 𝔪) ^ 2 ≤ L * η ^ 2 :=
    mul_le_mul hL4 (pow_le_pow_left₀ (by positivity) hη 2) (by positivity) hL0
  have k3 : 𝔪 ^ 4 * (a / 𝔪) ^ 3 ≤ L * η ^ 3 :=
    mul_le_mul hL4 (pow_le_pow_left₀ (by positivity) hη 3) (by positivity) hL0
  have hmm : 𝔪 * a ^ 2 ≤ 𝔪 ^ 2 * a ^ 2 := by
    have : 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- The hypotheses of the rectangle fixed point at `γ = 1/𝔪`, `b = R`, for `𝔪` beyond the
thresholds and `e₀/2 ≤ |E| ≤ 4 − κ/2`. -/
private lemma regRoot_rect {e₀ κ β ℓ D a r B R A₂ 𝔪 : ℝ} (L : ℕ) [NeZero L] (E : ℝ)
    (hβ : β = e₀ / 16) (hℓ : ℓ = 1 / (16 * π * β ^ 3)) (hD : D = 1 / (4 * π * β))
    (ha : a = 1 / (8 * π)) (hB : B = 1 / r + 2 * r * ℓ + D * π) (hR : R = B + 1)
    (hA₂ : A₂ = 1 / r ^ 2 + D * (2 / r))
    (he₀ : 0 < e₀) (hr0 : 0 < r) (hre : r ≤ e₀ / 8) (hrκ : r ≤ κ / 8) (hrℓ : r * ℓ / a ≤ 1 / 4)
    (hm1 : 1 ≤ 𝔪) (hγR1 : R / 𝔪 ≤ e₀ / 8) (hγR2 : R / 𝔪 ≤ κ / 8)
    (h4 : 64 * π ^ 2 ≤ 𝔪 * a ^ 2) (h5 : 8 * A₂ ≤ 𝔪) (h6 : 128 * π ≤ 𝔪 * a ^ 3)
    (hL4 : 𝔪 ^ 4 ≤ (L : ℝ)) (hE1 : e₀ / 2 ≤ |E|) (hE2 : |E| ≤ 4 - κ / 2) (z : ℂ)
    (hzr : |z.re - E| ≤ 1 / 𝔪 * R) (hzi1 : 1 / 𝔪 * a ≤ z.im) (hzi2 : z.im ≤ 1 / 𝔪 * R) :
    a ≤ (freeGreenAvg L z).im ∧ (freeGreenAvg L z).im ≤ R ∧ |(freeGreenAvg L z).re| ≤ R ∧
      1 / 𝔪 * ‖gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  have hm0 : 0 < 𝔪 := by linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  have hRm : 1 / 𝔪 * R = R / 𝔪 := by ring
  rw [hRm] at hzr hzi2
  have hη0 : 0 < z.im := lt_of_lt_of_le (by positivity) hzi1
  have hα1 : |E| - |z.re - E| ≤ |z.re| := by
    have := abs_sub_abs_le_abs_sub E z.re
    rw [abs_sub_comm E] at this
    linarith
  have hα2 : |z.re| ≤ |E| + |z.re - E| := by
    have := abs_sub_abs_le_abs_sub z.re E
    linarith
  have h4β : 4 * β = e₀ / 4 := by rw [hβ]; ring
  obtain ⟨hFn, hF2⟩ := regRoot_F_bounds hβ0 hr0 hη0 (by linarith) (by linarith)
  rw [← hℓ, ← hD] at hFn hF2
  have hFim := regRoot_F_im hη0 fun s hs => by
    have e1 := abs_sub_abs_le_abs_sub z.re s
    have e2 := abs_sub_abs_le_abs_sub s z.re
    rw [abs_sub_comm z.re s] at e1
    constructor <;> linarith
  have hη_low : a / 𝔪 ≤ z.im := by rw [div_eq_mul_one_div, mul_comm]; exact hzi1
  obtain ⟨hLη2, hLη3⟩ := regRoot_grid_scale L ha0 hm1 hL4 hη_low
  have hg1 : ‖freeGreenAvg L z - freeTorusAvg z‖ ≤ a := by
    refine (freeGreenAvg_sub_freeTorusAvg z hη0).trans ?_
    calc 8 * π / (L * z.im ^ 2) ≤ 8 * π / (64 * π ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (h4.trans hLη2)
      _ = a := by rw [ha]; field_simp; ring
  have hg2 := regRoot_grid_sq L hη0
  have hg2' : 1 / 𝔪 * (16 * π / (L * z.im ^ 3)) ≤ 1 / 8 := by
    have k : 16 * π / (L * z.im ^ 3) ≤ 16 * π / (𝔪 * a ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hLη3
    have k2 : 128 * π ≤ 𝔪 * (𝔪 * a ^ 3) := by
      have : 𝔪 * a ^ 3 ≤ 𝔪 * (𝔪 * a ^ 3) := le_mul_of_one_le_left (by positivity) hm1
      linarith
    calc 1 / 𝔪 * (16 * π / (L * z.im ^ 3)) ≤ 1 / 𝔪 * (16 * π / (𝔪 * a ^ 3)) :=
          mul_le_mul_of_nonneg_left k (by positivity)
      _ = 16 * π / (𝔪 * (𝔪 * a ^ 3)) := by field_simp
      _ ≤ 16 * π / (128 * π) := div_le_div_of_nonneg_left (by positivity) (by positivity) k2
      _ = 1 / 8 := by field_simp; norm_num
  have hγA : 1 / 𝔪 * A₂ ≤ 1 / 8 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hm0]; linarith
  have hγη : 1 / 𝔪 * (r * ℓ / z.im) ≤ 1 / 4 := by
    have k : 1 / 𝔪 * (r * ℓ / z.im) ≤ r * ℓ / a := by
      rw [show 1 / 𝔪 * (r * ℓ / z.im) = r * ℓ / (𝔪 * z.im) by field_simp,
        div_le_div_iff₀ (by positivity) ha0]
      have : a ≤ 𝔪 * z.im := by
        rw [div_le_iff₀ hm0] at hη_low; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hnF : ‖freeGreenAvg L z‖ ≤ R := by
    refine (norm_le_norm_add_norm_sub' _ (freeTorusAvg z)).trans ?_
    have : a ≤ 1 := by
      rw [ha, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have k := (Complex.abs_im_le_norm (freeGreenAvg L z - freeTorusAvg z)).trans hg1
    rw [Complex.sub_im] at k
    have : 1 / (4 * π) = 2 * a := by rw [ha]; field_simp; ring
    linarith [(abs_le.1 k).1]
  · exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnF)
  · exact (Complex.abs_re_le_norm _).trans hnF
  · have k : ‖gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤
        A₂ + r * ℓ / z.im + 16 * π / (L * z.im ^ 3) := by
      refine (norm_le_norm_add_norm_sub' _
        (torusAvg (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2))).trans ?_
      rw [hA₂]
      linarith
    calc 1 / 𝔪 * ‖gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤
        1 / 𝔪 * (A₂ + r * ℓ / z.im + 16 * π / (L * z.im ^ 3)) :=
          mul_le_mul_of_nonneg_left k (by positivity)
      _ = 1 / 𝔪 * A₂ + 1 / 𝔪 * (r * ℓ / z.im) + 1 / 𝔪 * (16 * π / (L * z.im ^ 3)) := by ring
      _ ≤ 1 / 2 := by linarith

/-- (19.2) [ts:root] from `a ≤ Y ≤ R`, `|Re m| ≤ R`, `R/𝔪 ≤ e₀/8` and `|E| ≥ e₀/2`, with
`c = min(1/2, a/H)`, `H = 1 + log₊(2/e₀)`, and `C = max(2, 2R/a)`. -/
private lemma regRoot_ts {e₀ a R H c C 𝔪 E : ℝ} {m : ℂ} (he₀ : 0 < e₀) (ha0 : 0 < a)
    (ha1 : a ≤ 1) (hH : H = 1 + max 0 (Real.log (2 / e₀))) (hc : c = min (1 / 2) (a / H))
    (hC : C = max 2 (2 * R / a)) (hm0 : 0 < 𝔪) (hγR : R / 𝔪 ≤ e₀ / 8) (hE1 : e₀ / 2 ≤ |E|)
    (hY1 : a ≤ m.im) (hY2 : m.im ≤ R) (hRe : |m.re| ≤ R) : TsRoot 𝔪 E m c C := by
  have hR0 : 0 < R := by linarith
  have hH1 : 1 ≤ H := by rw [hH]; linarith [le_max_left 0 (Real.log (2 / e₀))]
  have hRC : 2 * R / a ≤ C := by rw [hC]; exact le_max_right _ _
  have h2C : 2 ≤ C := by rw [hC]; exact le_max_left _ _
  have hC0 : 0 < C := by linarith
  have hRa : 2 * R ≤ 2 * R / a := by
    rw [le_div_iff₀ ha0]; nlinarith
  have hcH : c * H ≤ a := by
    have := min_le_right (1 / 2) (a / H)
    rw [← hc, le_div_iff₀ (by positivity)] at this
    exact this
  have hc2 : c ≤ 1 / 2 := by rw [hc]; exact min_le_left _ _
  have hc0 : 0 ≤ c := by rw [hc]; exact le_min (by norm_num) (by positivity)
  have hh1 := Defs_one_le_heightFn 𝔪 E
  have hhH : heightFn 𝔪 E ≤ H := by
    rw [heightFn, hH]
    have k : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log (2 / e₀) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) he₀]
      have : 0 < 1 / 𝔪 := by positivity
      linarith
    linarith [max_le_max (le_refl (0 : ℝ)) k]
  have hre : (freeZ 𝔪 E m).re = E + m.re / 𝔪 := by
    simp [freeZ]; ring
  have hαE : |(freeZ 𝔪 E m).re - E| ≤ R / 𝔪 := by
    rw [hre, add_sub_cancel_left, abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_right hRe hm0.le
  have hα1 := abs_sub_abs_le_abs_sub (freeZ 𝔪 E m).re E
  have hα2 := abs_sub_abs_le_abs_sub E (freeZ 𝔪 E m).re
  rw [abs_sub_comm E] at hα2
  have hcY : c * heightFn 𝔪 E ≤ m.im := by
    have := mul_le_mul_of_nonneg_left hhH hc0
    linarith
  refine ⟨by linarith, hcY, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hh1 hC0.le
    linarith
  · calc ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
      _ ≤ 2 * R := by rw [abs_of_pos (by linarith : (0 : ℝ) < m.im)]; linarith
      _ = 2 * R / a * a := by field_simp
      _ ≤ C * m.im := mul_le_mul hRC hY1 ha0.le hC0.le
  · exact hαE.trans (div_le_div_of_nonneg_right (by linarith) hm0.le)
  · have := mul_le_mul_of_nonneg_right hc2 (abs_nonneg E)
    linarith
  · have := mul_le_mul_of_nonneg_right h2C (abs_nonneg E)
    linarith

/-- §19.1, regular part: for `e₀/2 ≤ |E| ≤ 4 − κ/2` the free equation of Lemma 2 [fr:root] has
exactly one root, and it satisfies (19.2) [ts:root]. -/
theorem reg_root (κ e₀ : ℝ) (hκ : 0 < κ ∧ κ < 4) (he₀ : 0 < e₀) :
    ∃ c C 𝔪₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, e₀ / 2 ≤ |E| → |E| ≤ 4 - κ / 2 →
      (∃! m : ℂ, FreeRoot L E (1 / 𝔪) m) ∧
        ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsRoot 𝔪 E m c C := by
  obtain ⟨hκ0, -⟩ := hκ
  have hpi := Real.pi_pos
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = e₀ / 16 := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 1 / (16 * π * β ^ 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 / (4 * π * β) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (8 * π) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (min e₀ κ / 8) (a / (4 * ℓ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by positivity) (by positivity)
  have hrμ : r ≤ min e₀ κ / 8 := by rw [hr]; exact min_le_left _ _
  have hre : r ≤ e₀ / 8 := hrμ.trans (by gcongr; exact min_le_left _ _)
  have hrκ : r ≤ κ / 8 := hrμ.trans (by gcongr; exact min_le_right _ _)
  have hrℓ : r * ℓ / a ≤ 1 / 4 := by
    have h : r ≤ a / (4 * ℓ) := by rw [hr]; exact min_le_right _ _
    rw [div_le_iff₀ ha0]
    calc r * ℓ ≤ a / (4 * ℓ) * ℓ := mul_le_mul_of_nonneg_right h hℓ0.le
      _ = 1 / 4 * a := by field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 / r + 2 * r * ℓ + D * π := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = B + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR, hB]; positivity
  have haR : a ≤ R := by
    have : 0 < B := by rw [hB]; positivity
    linarith
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 1 / r ^ 2 + D * (2 / r) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 1 + max 0 (Real.log (2 / e₀)) := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hH]; linarith [le_max_left 0 (Real.log (2 / e₀))]
  refine ⟨min (1 / 2) (a / H), max 2 (2 * R / a), max (max 1 (8 * R / e₀))
    (max (8 * R / κ) (max (64 * π ^ 2 / a ^ 2) (max (8 * A₂) (128 * π / a ^ 3)))),
    lt_min (by norm_num) (by positivity), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun 𝔪 h𝔪 L _ _ hL4 E hE1 hE2 => ?_⟩
  have h1 : 1 ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h2 : 8 * R / e₀ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h3 : 8 * R / κ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h4 : 64 * π ^ 2 / a ^ 2 ≤ 𝔪 := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) h𝔪
  have h5 : 8 * A₂ ≤ 𝔪 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) h𝔪
  have h6 : 128 * π / a ^ 3 ≤ 𝔪 := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) h𝔪
  have hm0 : 0 < 𝔪 := by linarith
  have hγ0 : 0 < 1 / 𝔪 := by positivity
  have hγR1 : R / 𝔪 ≤ e₀ / 8 := by
    rw [div_le_iff₀ he₀] at h2
    rw [div_le_iff₀ hm0]; linarith
  have hγR2 : R / 𝔪 ≤ κ / 8 := by
    rw [div_le_iff₀ hκ0] at h3
    rw [div_le_iff₀ hm0]; linarith
  have h4' : 64 * π ^ 2 ≤ 𝔪 * a ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at h4; linarith
  have h6' : 128 * π ≤ 𝔪 * a ^ 3 := by
    rw [div_le_iff₀ (by positivity)] at h6; linarith
  obtain ⟨m, hm, hY1, hY2, hRe⟩ := regRoot_contract L E (1 / 𝔪) a R R hγ0 ha0 haR hR0.le
    fun z hzr hzi1 hzi2 => regRoot_rect L E hβ hℓ hD ha hB hR hA₂ he₀ hr0 hre hrκ hrℓ h1 hγR1
      hγR2 h4' h5 h6' hL4 hE1 hE2 z hzr hzi1 hzi2
  refine ⟨⟨m, hm, fun m' hm' => freeRoot_unique L E (1 / 𝔪) hγ0 hm' hm⟩, fun m' hm' => ?_⟩
  obtain rfl := freeRoot_unique L E (1 / 𝔪) hγ0 hm' hm
  exact regRoot_ts he₀ ha0 ha1 hH rfl rfl hm0 hγR1 hE1 hY1 hY2 hRe


end Anderson2D.PathWarm
