module

public import Anderson2D.Inner.Order
public import Anderson2D.Inner.Scale
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Scales of the short range

The energy range, the return times, the thresholds and the exponents of §34, the free root and the
clock.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open Anderson2D.Sharp Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Free
open Anderson2D.Inner
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Trans

/-- `½D^{−.003} ≤ |u| ≤ 4 − κ/2`. -/
def TrnEnergy (κ M u : ℝ) : Prop := dPow M (-(3 / 1000)) / 2 ≤ |u| ∧ |u| ≤ 4 - κ / 2

/-- Every test energy is in one of the two ranges. -/
theorem cen_or_trn {κ M u : ℝ} (hM : 0 < M) (hu : |u| ≤ 4 - κ / 2) :
    CenEnergy M u ∨ TrnEnergy κ M u := by
  have : 0 < dPow M (-(3 / 1000)) :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) _
  unfold CenEnergy TrnEnergy
  rcases le_or_gt |u| (3 * dPow M (-(3 / 1000))) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by linarith, hu⟩

/-- `M/Λ ≲ K ≲ M` and `1 ≤ p ≤ CM`. -/
def TrnRange (C M K p : ℝ) : Prop :=
  1 ≤ Real.log M ∧ M / Real.log M ≤ C * K ∧ K ≤ C * M ∧ 1 ≤ p ∧ p ≤ C * M

/-- The low data of §34: those of §33, the distance `κ` to the spectral edge and the fraction `d₁`
of (28.3) [low:M:3]. -/
structure TrnLow extends LowPar where
  /-- The distance to the spectral edge. -/
  κ : ℝ
  /-- The fraction of (28.3) [low:M:3]. -/
  d₁ : ℝ

/-- Ranges of the low data. -/
def TrnLow.OK (lo : TrnLow) : Prop :=
  lo.toLowPar.OK ∧ 0 < lo.κ ∧ lo.κ < 4 ∧ 0 < lo.d₁ ∧ lo.d₁ ≤ 1

/-- `c_path = τ/800`, below `ε/log 20`, `ε = τ/200`. -/
def cPath (pr : CenPar) : ℝ := pr.τ / 800

/-- The number `H` of ordinary levels, (34.2) [trn:ordinary]. -/
def lvJ (pr : CenPar) (M : ℝ) : ℕ := pathH pr.C₁ pr.Rs M

/-- The return times: `T_h`, `h ≤ H`, then `t_s` at the level `H + s`, (34.4) [trn:rounds]. -/
def lvT (pr : CenPar) (M : ℝ) (j : ℕ) : ℝ :=
  if j ≤ lvJ pr M then levelTime pr.C₁ pr.Rs M j else roundTime pr.C₁ pr.Rs M (j - lvJ pr M)

/-- The weight thresholds: `U_h`, then `W_s`. -/
def lvU (pr : CenPar) (M : ℝ) (j : ℕ) : ℝ :=
  if j ≤ lvJ pr M then pathU (cPath pr) pr.C₁ pr.Rs M j else roundW pr.C₁ pr.Rs M (j - lvJ pr M)

/-- The exponents of the tests: `τ`, then `τ_s = c₃a_s`. -/
def lvθ (pr : CenPar) (M : ℝ) (j : ℕ) : ℝ :=
  if j ≤ lvJ pr M then pr.τ else pr.c₃ * roundA M (j - lvJ pr M)

/-- The scale `T_hk_h`. -/
def lvTk (pr : CenPar) (M : ℝ) (j : ℕ) : ℝ :=
  levelTime pr.C₁ pr.Rs M j * pathLen (cPath pr) pr.C₁ pr.Rs M j

/-- `k₀ = ⌊d₁k_*/2⌋` of (34.15) [trn:section]. -/
def trnK0 (d₁ M : ℝ) : ℕ := ⌊d₁ * termLen M / 2⌋₊

/-- `𝓗 = M²D^{−.3}`. -/
def trnH (M : ℝ) : ℝ := M ^ 2 * dPow M (-(3 / 10))

/-- `L_{s−1}`: `T_H` before the first round, then `τ_{s−1}t_{s−1}`. -/
def stL (c₃ C₁ Rs M : ℝ) (s : ℕ) : ℝ :=
  if s ≤ 1 then levelTime C₁ Rs M (pathH C₁ Rs M) else
    c₃ * roundA M (s - 1) * roundTime C₁ Rs M (s - 1)

/-- The right side of (34.13) [trn:logs] with the constant `C`. -/
def logT (C c₃ C₁ Rs M K : ℝ) (s : ℕ) : ℝ :=
  C * (1 + Real.log M + stL c₃ C₁ Rs M s + √(roundTime C₁ Rs M s) + roundTime C₁ Rs M s / √K)

/-- The bounds of (34.11) [trn:prev] on the number of parts at the preceding return. -/
def mPrev (M : ℝ) (s : ℕ) : ℝ :=
  if s ≤ 1 then Real.log M ^ 2 * dPow M (2 / 100000) else
    if s < 500 then dPow M (6 / 100000) else dPow M (998 / 100000)

/-! ### The free root on the regular part -/

section Root

open Anderson2D.Fourier Set
open scoped Real

/-! ### The density of states on the regular part -/

/-- The substitution `t = √(1 − k sin²θ)`, `k = 1 − b²`, in the density of states:
`∫_b^1 dt/(√(1 − t²) √(1 − (b/t)²) t) = ∫_0^{π/2} dθ/√(1 − k sin²θ)` for `0 < b < 1`. -/
private lemma trn_reg_kernel_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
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
private lemma trn_reg_theta_bounds {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (θ : ℝ) :
    b ^ 2 ≤ 1 - (1 - b ^ 2) * Real.sin θ ^ 2 ∧ 1 - (1 - b ^ 2) * Real.sin θ ^ 2 ≤ 1 := by
  have h1 := Real.sin_sq_le_one θ
  have h0 := sq_nonneg (Real.sin θ)
  have hk : 0 ≤ 1 - b ^ 2 := by nlinarith
  constructor <;> nlinarith [mul_nonneg hk h0, mul_nonneg hk (sub_nonneg.2 h1)]

/-- For `0 < b ≤ 1` the integrand `θ ↦ (1 − (1 − b²) sin²θ)^{−1/2}` is continuous. -/
private lemma trn_reg_theta_cont {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    Continuous fun θ : ℝ => (Real.sqrt (1 - (1 - b ^ 2) * Real.sin θ ^ 2))⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun θ =>
    (Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) (trn_reg_theta_bounds hb0 hb1 θ).1)).ne'

/-- `2π²ρ(s) = ∫_0^{π/2} (1 − (1 − (|s|/4)²) sin²θ)^{−1/2} dθ` for `0 < |s| < 4`. -/
private lemma trn_reg_two_pi_sq_dos {s : ℝ} (hs0 : 0 < |s|) (hs4 : |s| < 4) :
    2 * π ^ 2 * dos s = ∫ θ in (0 : ℝ)..π / 2,
      (Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹ := by
  rw [dos, ite_eq_left_of_eq_true _ _ (eq_true ⟨hs0, hs4⟩),
    trn_reg_kernel_eq (by positivity) (by linarith),
    mul_inv_cancel_left₀ (by positivity)]

/-- The density of states is at least `1/(4π)` on `0 < |s| < 4`. -/
private lemma trn_reg_dos_ge {s : ℝ} (hs0 : 0 < |s|) (hs4 : |s| < 4) : 1 / (4 * π) ≤ dos s := by
  have hb0 : 0 < |s| / 4 := by positivity
  have hb1 : |s| / 4 ≤ 1 := by linarith
  have hI := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ π / 2)
    intervalIntegrable_const ((trn_reg_theta_cont hb0 hb1).intervalIntegrable _ _)
    (f := fun _ => (1 : ℝ)) fun θ _ => by
      have ⟨h1, h2⟩ := trn_reg_theta_bounds hb0 hb1 θ
      have hp : 0 < Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2) :=
        Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) h1)
      rw [one_le_inv₀ hp]
      exact Real.sqrt_le_one.mpr h2
  rw [intervalIntegral.integral_const, ← trn_reg_two_pi_sq_dos hs0 hs4] at hI
  simp only [sub_zero, smul_eq_mul, mul_one] at hI
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- The density of states is at most `1/(π|s|)` on `0 < |s| < 4`. -/
private lemma trn_reg_dos_le {s : ℝ} (hs0 : 0 < |s|) (hs4 : |s| < 4) :
    dos s ≤ 1 / (π * |s|) := by
  have hb0 : 0 < |s| / 4 := by positivity
  have hb1 : |s| / 4 ≤ 1 := by linarith
  have hI := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ π / 2)
    ((trn_reg_theta_cont hb0 hb1).intervalIntegrable _ _) intervalIntegrable_const
    (g := fun _ => (|s| / 4)⁻¹) fun θ _ => by
      have h1 := (trn_reg_theta_bounds hb0 hb1 θ).1
      exact inv_anti₀ hb0 ((Real.le_sqrt hb0.le (by nlinarith)).2 h1)
  rw [intervalIntegral.integral_const, ← trn_reg_two_pi_sq_dos hs0 hs4] at hI
  simp only [sub_zero, smul_eq_mul] at hI
  rw [le_div_iff₀ (by positivity)]
  have e : π / 2 * (|s| / 4)⁻¹ = 2 * π / |s| := by field_simp; ring
  rw [e, le_div_iff₀ hs0] at hI
  nlinarith [Real.pi_pos]

/-- `|x^{−1/2} − y^{−1/2}| ≤ |x − y|/(2β³)` for `x, y ≥ β²`, `β > 0`. -/
private lemma trn_reg_inv_sqrt_sub {x y β : ℝ} (hβ : 0 < β) (hx : β ^ 2 ≤ x) (hy : β ^ 2 ≤ y) :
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
private lemma trn_reg_dos_lip {β s t : ℝ} (hβ : 0 < β) (hs : 4 * β ≤ |s|) (hs4 : |s| < 4)
    (ht : 4 * β ≤ |t|) (ht4 : |t| < 4) :
    |dos s - dos t| ≤ 1 / (16 * π * β ^ 3) * |s - t| := by
  have hbs : 0 < |s| / 4 := by linarith
  have hbt : 0 < |t| / 4 := by linarith
  have hcs := trn_reg_theta_cont hbs (by linarith)
  have hct := trn_reg_theta_cont hbt (by linarith)
  have hdiff : 2 * π ^ 2 * (dos s - dos t) = ∫ θ in (0 : ℝ)..π / 2,
      ((Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹ -
        (Real.sqrt (1 - (1 - (|t| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹) := by
    rw [mul_sub, trn_reg_two_pi_sq_dos (by linarith) hs4, trn_reg_two_pi_sq_dos (by linarith) ht4,
      intervalIntegral.integral_sub (hcs.intervalIntegrable _ _) (hct.intervalIntegrable _ _)]
  have hst : |s ^ 2 - t ^ 2| ≤ 8 * |s - t| := by
    rw [show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, abs_mul, mul_comm]
    gcongr
    linarith [abs_add_le s t]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (π / 2),
      ‖(Real.sqrt (1 - (1 - (|s| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹ -
        (Real.sqrt (1 - (1 - (|t| / 4) ^ 2) * Real.sin θ ^ 2))⁻¹‖ ≤ |s - t| / (4 * β ^ 3) := by
    intro θ _
    have h1 := (trn_reg_theta_bounds hbs (by linarith) θ).1
    have h2 := (trn_reg_theta_bounds hbt (by linarith) θ).1
    have hβs : β ^ 2 ≤ (|s| / 4) ^ 2 := pow_le_pow_left₀ hβ.le (by linarith) 2
    have hβt : β ^ 2 ≤ (|t| / 4) ^ 2 := pow_le_pow_left₀ hβ.le (by linarith) 2
    rw [Real.norm_eq_abs]
    refine (trn_reg_inv_sqrt_sub hβ (hβs.trans h1) (hβt.trans h2)).trans ?_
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
private lemma trn_reg_dos_nonneg (s : ℝ) : 0 ≤ dos s := by
  by_cases h : 0 < |s| ∧ |s| < 4
  · exact le_trans (by positivity) (trn_reg_dos_ge h.1 h.2)
  · simp only [dos, h, ↓reduceIte, le_refl]

/-- The density of states is integrable on `[−4, 4]` with total mass `1`. -/
private lemma trn_reg_dos_int :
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
  simp only [Complex.norm_real, Real.norm_of_nonneg (trn_reg_dos_nonneg s)]

/-- The Cauchy integral `∫ρg` of a continuous `g`, with `ρ` subtracted at `α` on the interval
`|s − α| ≤ r` where `ρ` is `ℓ`-Lipschitz, as in §5.1.2 [sc-A3-2]: if `|g| ≤ M` off the
interval and `|s − α| |g(s)| ≤ N` on it, then `|∫ρg| ≤ M + 2rℓN + ρ(α) |∫_{α−r}^{α+r} g|`. -/
private lemma trn_reg_split (g : ℝ → ℂ) (hg : Continuous g) {α r ℓ M N : ℝ} (hr : 0 < r)
    (hα : |α| + r < 4) (hM0 : 0 ≤ M) (hℓ : 0 ≤ ℓ)
    (hM : ∀ s, r ≤ |s - α| → ‖g s‖ ≤ M) (hN : ∀ s, |s - α| ≤ r → |s - α| * ‖g s‖ ≤ N)
    (hlip : ∀ s, |s - α| ≤ r → |dos s - dos α| ≤ ℓ * |s - α|) :
    ‖∫ s in (-4 : ℝ)..4, (dos s : ℂ) * g s‖ ≤
      M + 2 * r * (ℓ * N) + dos α * ‖∫ s in (α - r)..(α + r), g s‖ := by
  obtain ⟨hdI, hdC, hd1⟩ := trn_reg_dos_int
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
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (trn_reg_dos_nonneg t)]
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
      (trn_reg_dos_nonneg t)
  have h3 : ‖∫ s in (α + r)..4, (dos s : ℂ) * g s‖ ≤ ∫ s in (α + r)..4, M * dos s := by
    refine intervalIntegral.norm_integral_le_of_norm_le hα2 (ae_of_all _ fun t ht => ?_)
      ((hsubR _ _ (by linarith) hα2 le_rfl).const_mul M)
    rw [hnorm, mul_comm M]
    refine mul_le_mul_of_nonneg_left (hM t (le_abs.2 (Or.inl (by linarith [ht.1]))))
      (trn_reg_dos_nonneg t)
  have htot : (∫ s in (-4 : ℝ)..(α - r), M * dos s) + ∫ s in (α + r)..4, M * dos s ≤ M := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hsubR (-4) (α - r) le_rfl hα1 (by linarith)) (hsubR (α - r) 4 hα1 (by linarith) le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsubR (α - r) (α + r) hα1 hαr hα2) (hsubR (α + r) 4 (by linarith) hα2 le_rfl), hd1]
      at hsplit
    have hmid : 0 ≤ ∫ s in (α - r)..(α + r), dos s :=
      intervalIntegral.integral_nonneg hαr fun s _ => trn_reg_dos_nonneg s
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
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (trn_reg_dos_nonneg α)]
  calc _ ≤ ‖∫ s in (-4 : ℝ)..(α - r), (dos s : ℂ) * g s‖ +
        (‖∫ s in (α - r)..(α + r), (dos s : ℂ) * g s‖ +
          ‖∫ s in (α + r)..4, (dos s : ℂ) * g s‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

/-! ### The free integral near the regular part of the axis -/

/-- `s − z ≠ 0` for real `s` and `Im z > 0`. -/
private lemma trn_reg_sub_ne {z : ℂ} (hz : 0 < z.im) (s : ℝ) : (s : ℂ) - z ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  exact hz.ne' this

/-- Real and imaginary parts of `(s − z)⁻¹` for real `s`. -/
private lemma trn_reg_inv_eq (z : ℂ) (s : ℝ) :
    ((s : ℂ) - z)⁻¹ = (((s - z.re) / ((s - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) +
      Complex.I * ((z.im / ((s - z.re) ^ 2 + z.im ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

/-- `|s − Re z| ≤ |s − z|` for real `s`. -/
private lemma trn_reg_le_norm_sub {z : ℂ} (s : ℝ) : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by
  have := Complex.abs_re_le_norm ((s : ℂ) - z)
  simpa using this

/-- For `z = α + iη`, `η > 0`: `s − z ≠ 0` for real `s`, and
`|∫_{α−r}^{α+r} (s − z)⁻¹ ds| = 2|arctan(r/η)| ≤ π`. -/
private lemma trn_reg_int_inv {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    (∀ s : ℝ, (s : ℂ) - z ≠ 0) ∧ ‖∫ s in (z.re - r)..(z.re + r), ((s : ℂ) - z)⁻¹‖ ≤ π := by
  refine ⟨trn_reg_sub_ne hz, ?_⟩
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
    rw [trn_reg_inv_eq z s, ← hα, ← hη]
    have hη0 : η ≠ 0 := hz.ne'
    congr 2
    · field_simp
    · field_simp
      rw [add_comm]
  set G : ℝ → ℂ := fun s => ((1 / 2 * Real.log ((s - α) ^ 2 + η ^ 2) : ℝ) : ℂ) +
    Complex.I * (Real.arctan ((s - α) / η) : ℂ) with hG
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Continuous.inv₀ (by fun_prop) (trn_reg_sub_ne hz)).intervalIntegrable _ _)]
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
private lemma trn_reg_int_inv_sq {z : ℂ} (hz : 0 < z.im) {r : ℝ} (hr : 0 < r) :
    ‖∫ s in (z.re - r)..(z.re + r), ((s : ℂ) - z)⁻¹ ^ 2‖ ≤ 2 / r := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -((s : ℂ) - z)⁻¹) (((s : ℂ) - z)⁻¹ ^ 2) s := by
    intro s
    have h : HasDerivAt (fun s : ℝ => -((s : ℂ) - z)⁻¹) (-(-1 / ((s : ℂ) - z) ^ 2)) s :=
      (((hasDerivAt_id (s : ℂ)).sub_const z).inv (trn_reg_sub_ne hz s)).comp_ofReal.neg
    refine h.congr_deriv ?_
    rw [neg_div, neg_neg, one_div, inv_pow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((Continuous.inv₀ (by fun_prop) (trn_reg_sub_ne hz)).pow 2).intervalIntegrable _ _)]
  have hb : ∀ s : ℝ, r ≤ |s - z.re| → ‖((s : ℂ) - z)⁻¹‖ ≤ 1 / r := fun s hs => by
    rw [norm_inv, one_div]
    exact inv_anti₀ hr (hs.trans (trn_reg_le_norm_sub s))
  have b1 := hb (z.re + r) (by rw [add_sub_cancel_left, abs_of_pos hr])
  have b2 := hb (z.re - r) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr])
  calc ‖-((((z.re + r : ℝ)) : ℂ) - z)⁻¹ - -((((z.re - r : ℝ)) : ℂ) - z)⁻¹‖
      ≤ ‖((((z.re + r : ℝ)) : ℂ) - z)⁻¹‖ + ‖((((z.re - r : ℝ)) : ℂ) - z)⁻¹‖ := by
        rw [neg_sub_neg]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    _ ≤ 2 / r := by rw [show 2 / r = 1 / r + 1 / r by ring]; linarith

/-- §5.1.2 [sc-A3-2]: for `4β + r ≤ |α|`, `|α| + r < 4` and `z = α + iη`, `η > 0`,
`|F(z)| ≤ 1/r + 2rℓ + Dπ` and `|∫_p (e − z)⁻²| ≤ 1/r² + rℓ/η + 2D/r`, with
`ℓ = 1/(16πβ³)` and `D = 1/(4πβ)`. -/
private lemma trn_reg_F_bounds {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) {z : ℂ} (hz : 0 < z.im)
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
    exact trn_reg_dos_lip hβ (by linarith) (by linarith) (by linarith) (by linarith)
  have hD : dos α ≤ D := by
    refine (trn_reg_dos_le (by linarith) (by linarith)).trans ?_
    rw [hD_def]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hℓ : 0 ≤ ℓ := by positivity
  have hc1 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (trn_reg_sub_ne hz)
  have hc2 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ ^ 2 := hc1.pow 2
  have hM1 : ∀ s : ℝ, r ≤ |s - α| → ‖((s : ℂ) - z)⁻¹‖ ≤ 1 / r := fun s hs => by
    rw [norm_inv, one_div]
    exact inv_anti₀ hr (hs.trans (trn_reg_le_norm_sub s))
  have hsq : ∀ s : ℝ, ‖(s : ℂ) - z‖ ^ 2 = (s - α) ^ 2 + η ^ 2 := fun s => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have hpos : ∀ s : ℝ, 0 < ‖(s : ℂ) - z‖ := fun s => norm_pos_iff.2 (trn_reg_sub_ne hz s)
  constructor
  · have e := torusAvg_comp_symbol (fun s : ℝ => ((s : ℂ) - z)⁻¹) hc1
    rw [freeTorusAvg, e]
    refine (trn_reg_split _ hc1 (N := 1) hr (by linarith) (by positivity) hℓ hM1 (fun s _ => ?_)
      hlip).trans ?_
    · rw [norm_inv, ← div_eq_mul_inv, div_le_one (hpos s)]
      exact trn_reg_le_norm_sub s
    · have := mul_le_mul hD (trn_reg_int_inv hz r).2 (norm_nonneg _) (by positivity)
      rw [← hα] at this
      rw [mul_one]
      linarith
  · have e := torusAvg_comp_symbol (fun s : ℝ => ((s : ℂ) - z)⁻¹ ^ 2) hc2
    rw [e]
    refine (trn_reg_split _ hc2 (M := 1 / r ^ 2) (N := 1 / (2 * η)) hr (by linarith)
      (by positivity) hℓ
      (fun s hs => ?_) (fun s _ => ?_) hlip).trans ?_
    · rw [norm_pow, show 1 / r ^ 2 = (1 / r) ^ 2 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM1 s hs) 2
    · rw [norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, hsq,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have := sq_nonneg (|s - α| - η)
      rw [sub_sq, sq_abs] at this
      nlinarith
    · have := mul_le_mul hD (trn_reg_int_inv_sq hz hr) (norm_nonneg _) (by positivity)
      rw [← hα] at this
      have e2 : 2 * r * (ℓ * (1 / (2 * η))) = r * ℓ / η := by
        field_simp
      rw [e2]
      linarith

/-- `Im F(z) ≥ 1/(4π)` when the interval `|s − Re z| ≤ Im z` lies in `0 < |s| < 4`. -/
private lemma trn_reg_F_im {z : ℂ} (hz : 0 < z.im)
    (hreg : ∀ s, |s - z.re| ≤ z.im → 0 < |s| ∧ |s| < 4) :
    1 / (4 * π) ≤ (freeTorusAvg z).im := by
  obtain ⟨hdI, hdC, -⟩ := trn_reg_dos_int
  set α := z.re with hα
  set η := z.im with hη
  have hpi := Real.pi_pos
  have hc1 : Continuous fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (trn_reg_sub_ne hz)
  have e := torusAvg_comp_symbol (fun s : ℝ => ((s : ℂ) - z)⁻¹) hc1
  have hf : IntervalIntegrable (fun s => (dos s : ℂ) * ((s : ℂ) - z)⁻¹) volume (-4) 4 :=
    hdC.mul_continuousOn hc1.continuousOn
  have him : (freeTorusAvg z).im = ∫ s in (-4 : ℝ)..4, dos s * (η / ((s - α) ^ 2 + η ^ 2)) := by
    rw [freeTorusAvg, e, ← Complex.imCLM_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hf]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Complex.imCLM_apply]
    rw [trn_reg_inv_eq z s, Complex.im_ofReal_mul]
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
    (ae_of_all _ fun s => mul_nonneg (trn_reg_dos_nonneg s) (by positivity)) hk
  have hlow := intervalIntegral.integral_mono_on (μ := volume) (by linarith : α - η ≤ α + η)
    intervalIntegrable_const
    (hk.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hα1 hα2))
    (f := fun _ => 1 / (4 * π) * (1 / (2 * η))) fun s hs => by
      have hsα : |s - α| ≤ η := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨h0, h4⟩ := hreg s hsα
      have hsq : (s - α) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsα 2
      refine mul_le_mul (trn_reg_dos_ge h0 h4) ?_ (by positivity) (trn_reg_dos_nonneg s)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have e2 : (α + η - (α - η)) * (1 / (4 * π) * (1 / (2 * η))) = 1 / (4 * π) := by
    field_simp; ring
  rw [him]
  linarith

/-! ### Grid errors and the fixed point -/

/-- `e(p) − z ≠ 0` for `Im z > 0`. -/
private lemma trn_reg_symbol_sub_ne {z : ℂ} (hz : 0 < z.im) (p : ℝ × ℝ) :
    (symbol p : ℂ) - z ≠ 0 :=
  trn_reg_sub_ne hz (symbol p)

/-- The derivative of `F_L` at `z`, `Im z > 0`, is the grid average of `(e − z)⁻²`. -/
private lemma trn_reg_hasDerivAt_F_L (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (freeGreenAvg L) (gridAvg L fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2) z := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Site L)),
      HasDerivAt (fun w => ((symbol (freq L k.1, freq L k.2) : ℂ) - w)⁻¹)
        (((symbol (freq L k.1, freq L k.2) : ℂ) - z)⁻¹ ^ 2) z := by
    intro k _
    have h := ((hasDerivAt_id z).const_sub (symbol (freq L k.1, freq L k.2) : ℂ)).inv
      (trn_reg_symbol_sub_ne hz _)
    refine h.congr_deriv ?_
    simp only [neg_neg, one_div, inv_pow, id]
  exact (HasDerivAt.fun_sum hk).const_mul _

/-- For `η = Im z > 0`: `e(p) − z ≠ 0`, and `p ↦ (e(p) − z)⁻¹` is `4/η²`-Lipschitz (sup
metric). -/
private lemma trn_reg_lip_inv (z : ℂ) (hz : 0 < z.im) (p q : ℝ × ℝ) :
    (symbol p : ℂ) - z ≠ 0 ∧
      ‖((symbol p : ℂ) - z)⁻¹ - ((symbol q : ℂ) - z)⁻¹‖ ≤ 4 / z.im ^ 2 * dist p q := by
  refine ⟨trn_reg_symbol_sub_ne hz p, ?_⟩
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
  rw [inv_sub_inv (trn_reg_symbol_sub_ne hz p) (trn_reg_symbol_sub_ne hz q), norm_div, norm_mul,
    hnum, div_mul_eq_mul_div, sq]
  exact div_le_div₀ (by positivity) hsym (mul_pos hz hz)
    (mul_le_mul (hlow p) (hlow q) hz.le (norm_nonneg _))

/-- `p ↦ (e(p) − z)⁻²` is `8/η³`-Lipschitz (sup metric), `η = Im z > 0`. -/
private lemma trn_reg_lip_sq (z : ℂ) (hz : 0 < z.im) :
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
        mul_le_mul (trn_reg_lip_inv z hz p q).2 hs (norm_nonneg _) (by positivity)
    _ = 8 / z.im ^ 3 * dist p q := by field_simp; ring

/-- Grid error of `(e − z)⁻²`: at most `16π/(L η³)`, `η = Im z > 0`. -/
private lemma trn_reg_grid_sq (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) :
    ‖gridAvg L (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2) -
        torusAvg (fun p => ((symbol p : ℂ) - z)⁻¹ ^ 2)‖ ≤ 16 * π / (L * z.im ^ 3) := by
  refine (gridAvg_sub_torusAvg_le _ _ (trn_reg_lip_sq z hz)).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp
  ring

/-- Fixed point on a rectangle: if `a ≤ Im F_L ≤ b`, `|Re F_L| ≤ R` and `γ|F_L′| ≤ 1/2` on
`|Re z − E| ≤ γR`, `γa ≤ Im z ≤ γb`, the free equation of Lemma 2 [fr:root] has a root
`m` with `a ≤ Im m ≤ b` and `|Re m| ≤ R`. -/
private lemma trn_reg_contract (L : ℕ) [NeZero L] (E γ a b R : ℝ) (hγ : 0 < γ) (ha : 0 < a)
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
    ((trn_reg_hasDerivAt_F_L L (hpos z hz)).const_mul (γ : ℂ)).const_add (E : ℂ)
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
private lemma trn_reg_grid_scale {a 𝔪 η : ℝ} (L : ℕ) (ha0 : 0 < a) (hm1 : 1 ≤ 𝔪)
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
private lemma trn_reg_rect {e₀ κ β ℓ D a r B R A₂ 𝔪 : ℝ} (L : ℕ) [NeZero L] (E : ℝ)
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
  obtain ⟨hFn, hF2⟩ := trn_reg_F_bounds hβ0 hr0 hη0 (by linarith) (by linarith)
  rw [← hℓ, ← hD] at hFn hF2
  have hFim := trn_reg_F_im hη0 fun s hs => by
    have e1 := abs_sub_abs_le_abs_sub z.re s
    have e2 := abs_sub_abs_le_abs_sub s z.re
    rw [abs_sub_comm z.re s] at e1
    constructor <;> linarith
  have hη_low : a / 𝔪 ≤ z.im := by rw [div_eq_mul_one_div, mul_comm]; exact hzi1
  obtain ⟨hLη2, hLη3⟩ := trn_reg_grid_scale L ha0 hm1 hL4 hη_low
  have hg1 : ‖freeGreenAvg L z - freeTorusAvg z‖ ≤ a := by
    refine (freeGreenAvg_sub_freeTorusAvg z hη0).trans ?_
    calc 8 * π / (L * z.im ^ 2) ≤ 8 * π / (64 * π ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (h4.trans hLη2)
      _ = a := by rw [ha]; field_simp; ring
  have hg2 := trn_reg_grid_sq L hη0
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

/-- §19.1, regular part: for `e₀/2 ≤ |E| ≤ 4 − κ/2` the free equation of Lemma 2 [fr:root] has a
root at every large `𝔪` and every side `L ≥ 𝔪⁴`, with `a ≤ Im m ≤ R`. -/
private lemma trn_reg_root (κ e₀ : ℝ) (hκ : 0 < κ ∧ κ < 4) (he₀ : 0 < e₀) :
    ∃ a R 𝔪₀ : ℝ, 0 < a ∧ a ≤ R ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, e₀ / 2 ≤ |E| → |E| ≤ 4 - κ / 2 →
      ∃ m : ℂ, FreeRoot L E (1 / 𝔪) m ∧ a ≤ m.im ∧ m.im ≤ R := by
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
    have : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; linarith [Real.pi_gt_three]
    linarith
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = 1 / r ^ 2 + D * (2 / r) := ⟨_, rfl⟩
  refine ⟨a, R, max (max 1 (8 * R / e₀))
    (max (8 * R / κ) (max (64 * π ^ 2 / a ^ 2) (max (8 * A₂) (128 * π / a ^ 3)))), ha0, haR,
    fun 𝔪 h𝔪 L _ hL4 E hE1 hE2 => ?_⟩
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
  obtain ⟨m, hm, hY1, hY2, -⟩ := trn_reg_contract L E (1 / 𝔪) a R R hγ0 ha0 haR hR0.le
    fun z hzr hzi1 hzi2 => trn_reg_rect L E hβ hℓ hD ha hB hR hA₂ he₀ hr0 hre hrκ hrℓ h1 hγR1
      hγR2 h4' h5 h6' hL4 hE1 hE2 z hzr hzi1 hzi2
  exact ⟨m, hm, hY1, hY2⟩

/-! ### The free root near the centre of the band -/

/-- `Im A(z) = log(16/|z|)/(2π)` for the logarithmic approximation of Lemma 2 [fr:root]. -/
private lemma trn_logRoot_im (z : ℂ) : (logRoot z).im = Real.log (16 / ‖z‖) / (2 * π) := by
  have e : (Complex.I / (2 * π) : ℂ) = Complex.I * ((1 / (2 * π) : ℝ) : ℂ) := by
    push_cast; ring
  unfold logRoot
  rw [e, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.log_re, norm_div, norm_mul,
    norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
  ring

/-- Lemma 2 [fr:root] near `u = 0`: for `|u| ≤ e₀`, `M/2 ≤ 𝔪 ≤ M` and every side `l ≥ M⁴` the
root exists and `h(u)/20 ≤ Im m ≤ 3h(u)`. -/
private lemma trn_small_root : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ᶠ M in atTop, ∀ u : ℝ, |u| ≤ e₀ →
    ∀ 𝔪 : ℝ, M / 2 ≤ 𝔪 → 𝔪 ≤ M → ∀ (l : ℕ) [NeZero l], M ^ 4 ≤ (l : ℝ) →
    ∃ m : ℂ, FreeRoot l u (1 / 𝔪) m ∧ height M u / 20 ≤ m.im ∧ m.im ≤ 3 * height M u := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hB⟩ := freeTorusAvg_sub_logRoot
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hlim : Tendsto (fun h : ℝ => (π / 2 + Real.log 4 + Real.log (1 + h)) / h) atTop (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => (π / 2 + Real.log 4) / h) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun h : ℝ => Real.log (1 + h) / h) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      refine this.congr fun h => ?_
      simp only [Function.comp, pow_one, one_mul, id]
      ring_nf
    have := h1.add h2
    rw [add_zero] at this
    exact this.congr fun h => (add_div _ _ _).symm
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1
    (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = max H₀ 32 := ⟨_, rfl⟩
  have hH32 : 32 ≤ H := hH ▸ le_max_right _ _
  have hHH₀ : H₀ ≤ H := hH ▸ le_max_left _ _
  obtain ⟨e₀, he₀def⟩ : ∃ e : ℝ, e = min (min (r₀ / 2) (1 / (64 * π * C₀)))
      (min (1 / 2) (8 * Real.exp (-H))) := ⟨_, rfl⟩
  have he₀ : 0 < e₀ := by
    rw [he₀def]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have her : e₀ ≤ r₀ / 2 := he₀def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have heC : e₀ ≤ 1 / (64 * π * C₀) := he₀def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have he2 : e₀ ≤ 1 / 2 := he₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have heH : e₀ ≤ 8 * Real.exp (-H) := he₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hCe : π * C₀ * e₀ ≤ 1 / 64 := by
    rw [le_div_iff₀ (by positivity)] at heC
    linarith
  -- twice the width tends to zero
  have hρ : Tendsto (fun M : ℝ => 2 * (Real.log 16 + Real.log M) / (π * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => Real.log 16 / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun M : ℝ => Real.log M / M) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have := (h1.add h2).const_mul (2 / π)
    rw [add_zero, mul_zero] at this
    refine this.congr fun M => ?_
    ring
  refine ⟨e₀, he₀, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (2 / e₀),
    eventually_ge_atTop (96 * C₀), eventually_ge_atTop (32 * 256 * π ^ 4),
    eventually_ge_atTop (128 * π), hρ.eventually (Iic_mem_nhds
      (show (0 : ℝ) < min (r₀ / 2) (1 / (8 * C₀)) from lt_min (by positivity) (by positivity)))]
    with M hM4 hMe hMC hMπ4 hMπ hρM u hu 𝔪 h𝔪1 h𝔪2 l _ hl
  rw [le_min_iff] at hρM
  have hM0 : 0 < M := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ2 : 1 / 𝔪 ≤ 2 * M⁻¹ := by
    refine (one_div_le_one_div_of_le (by positivity) h𝔪1).trans (le_of_eq ?_)
    rw [one_div_div, div_eq_mul_inv]
  have hγM : M⁻¹ ≤ 1 / 𝔪 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le h𝔪0 h𝔪2
  have hγe : 1 / 𝔪 ≤ e₀ := by
    refine hγ2.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hM0]
    rw [div_le_iff₀ he₀] at hMe
    linarith
  have hden : 0 < |u| + 1 / 𝔪 := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = freeHeight u (1 / 𝔪) := ⟨_, rfl⟩
  have hfree : h = Real.log 16 - Real.log (|u| + 1 / 𝔪) := by
    rw [hh, freeHeight, Real.log_div (by norm_num) hden.ne']
  have hHh : H ≤ h := by
    rw [hh, freeHeight]
    have h1 : Real.exp H ≤ 16 / (|u| + 1 / 𝔪) := by
      rw [le_div_iff₀ hden]
      have h2 : Real.exp H * e₀ ≤ 8 := by
        calc Real.exp H * e₀ ≤ Real.exp H * (8 * Real.exp (-H)) := by gcongr
          _ = 8 := by rw [Real.exp_neg]; field_simp
      calc Real.exp H * (|u| + 1 / 𝔪) ≤ Real.exp H * (2 * e₀) := by
            gcongr
            linarith
        _ = 2 * (Real.exp H * e₀) := by ring
        _ ≤ 16 := by linarith
    have := Real.log_le_log (Real.exp_pos H) h1
    rwa [Real.log_exp] at this
  have hh32 : 32 ≤ h := hH32.trans hHh
  have hh0 : 0 < h := by linarith
  have hhup : h ≤ Real.log 16 + Real.log M := by
    rw [← Real.log_mul (by norm_num) hM0.ne', hh, freeHeight]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hden]
    have h1 : M * M⁻¹ ≤ M * (|u| + 1 / 𝔪) := by
      gcongr
      linarith [abs_nonneg u]
    rw [mul_inv_cancel₀ hM0.ne'] at h1
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = freeWidth u (1 / 𝔪) := ⟨_, rfl⟩
  have hw' : w = 1 / 𝔪 * h / (2 * π) := by rw [hw, freeWidth, hh]
  have hγw : 1 / 𝔪 ≤ w := by
    rw [hw', le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hγ.le
  have hw0 : 0 < w := hγ.trans_le hγw
  have h2w : 2 * w ≤ 2 * (Real.log 16 + Real.log M) / (π * M) := by
    have e1 : 2 * w = 1 / 𝔪 * h / π := by rw [hw']; field_simp
    have e2 : 2 * (Real.log 16 + Real.log M) / (π * M) =
        2 * M⁻¹ * (Real.log 16 + Real.log M) / π := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul hγ2 hhup hh0.le (by positivity)) hpi.le
  have hlγ : M ^ 2 ≤ (l : ℝ) * (1 / 𝔪) ^ 2 := by
    have e : M ^ 2 = M ^ 4 * M⁻¹ ^ 2 := by field_simp
    rw [e]
    exact mul_le_mul hl (pow_le_pow_left₀ (by positivity) hγM 2) (by positivity)
      (Nat.cast_nonneg _)
  have hlw : M ^ 2 ≤ (l : ℝ) * w ^ 2 :=
    hlγ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ.le hγw 2) (Nat.cast_nonneg _))
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hr : |u| + 2 * w ≤ r₀ := by linarith [hρM.1]
  have hδ : freeBudget l u (1 / 𝔪) C₀ ≤ 1 / 8 := by
    rw [freeBudget, ← hh]
    have t1 : (π / 2 + Real.log 4 + Real.log (1 + h)) / h ≤ 1 / 32 := hH₀ h (hHH₀.trans hHh)
    have t2 : 2 * π * C₀ * |u| / h ≤ 1 / 32 := by
      rw [div_le_iff₀ hh0]
      have : π * C₀ * |u| ≤ π * C₀ * e₀ := mul_le_mul_of_nonneg_left hu (by positivity)
      linarith
    have t3 : 3 * C₀ * (1 / 𝔪) / 2 ≤ 1 / 32 := by
      have h1 : 3 * C₀ * (1 / 𝔪) ≤ 3 * C₀ * (2 * M⁻¹) :=
        mul_le_mul_of_nonneg_left hγ2 (by positivity)
      have h2 : 96 * C₀ * M⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hM0]
        exact hMC
      linarith
    have t4 : 256 * π ^ 4 / (l * (1 / 𝔪) ^ 2 * h ^ 3) ≤ 1 / 32 := by
      have h3 : M ^ 2 ≤ l * (1 / 𝔪) ^ 2 * h ^ 3 :=
        hlγ.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h3)]
      linarith
    linarith
  have hh2π : 2 * π ≤ freeHeight u (1 / 𝔪) := by
    rw [← hh]
    linarith
  obtain ⟨m, hm, -, hmA⟩ := freeRoot_budget r₀ C₀ hB l u (1 / 𝔪) hγ hh2π (hw ▸ hr) hδ
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = freeCenter u (1 / 𝔪) := ⟨_, rfl⟩
  rw [← hc, ← hw] at hmA
  have herr : ‖m - logRoot c‖ ≤ 1 / 2 := by
    refine hmA.trans ?_
    have e1 : C₀ * (|u| + 2 * w) ≤ 1 / 4 := by
      have h1 : C₀ * e₀ ≤ 1 / 8 := by
        have : 1 * (C₀ * e₀) ≤ π * (C₀ * e₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h2 : C₀ * (2 * w) ≤ 1 / 8 := by
        refine (mul_le_mul_of_nonneg_left (h2w.trans hρM.2) hC₀.le).trans (le_of_eq ?_)
        field_simp
      have h3 : C₀ * |u| ≤ C₀ * e₀ := mul_le_mul_of_nonneg_left hu hC₀.le
      linarith
    have e2 : 16 * π / (l * w ^ 2) ≤ 1 / 8 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hlw)]
      linarith
    linarith
  have hcre : c.re = u := by simp [hc, freeCenter]
  have hcim : c.im = w := by simp [hc, hw, freeCenter]
  have hc1 : |u| ≤ ‖c‖ := hcre ▸ Complex.abs_re_le_norm c
  have hc2 : w ≤ ‖c‖ := by
    have := Complex.abs_im_le_norm c
    rwa [hcim, abs_of_pos hw0] at this
  have hc3 : ‖c‖ ≤ |u| + w := by
    have := Complex.norm_le_abs_re_add_abs_im c
    rwa [hcre, hcim, abs_of_pos hw0] at this
  have hc0 : 0 < ‖c‖ := hw0.trans_le hc2
  have hc4 : ‖c‖ ≤ h * (|u| + 1 / 𝔪) := by
    have h1 : w ≤ 1 / 𝔪 * h := by
      rw [hw', div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have h2 : |u| ≤ h * |u| := le_mul_of_one_le_left (abs_nonneg u) (by linarith)
    linarith
  -- `3h/4 ≤ log(16/|c|) ≤ 5h/4`
  have hlogh : Real.log h ≤ h / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < h / 16 by positivity)
    rw [Real.log_div hh0.ne' (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h1
    have := Real.log_two_lt_d9
    push_cast at h1
    linarith
  have hlow : Real.log ‖c‖ ≤ Real.log h + Real.log (|u| + 1 / 𝔪) := by
    rw [← Real.log_mul hh0.ne' hden.ne']
    exact Real.log_le_log hc0 hc4
  have hup : Real.log (|u| + 1 / 𝔪) ≤ Real.log 2 + Real.log ‖c‖ := by
    rw [← Real.log_mul two_ne_zero hc0.ne']
    exact Real.log_le_log hden (by linarith)
  have hL : Real.log (16 / ‖c‖) = Real.log 16 - Real.log ‖c‖ :=
    Real.log_div (by norm_num) hc0.ne'
  have hL1 : 3 * h / 4 ≤ Real.log (16 / ‖c‖) := by linarith
  have hL2 : Real.log (16 / ‖c‖) ≤ 5 * h / 4 := by
    have := Real.log_two_lt_d9
    linarith
  have him : |m.im - (logRoot c).im| ≤ 1 / 2 :=
    (Complex.abs_im_le_norm (m - logRoot c)).trans herr
  rw [abs_le, trn_logRoot_im] at him
  have hA1 : h / 20 + 1 / 2 ≤ Real.log (16 / ‖c‖) / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    have : (h / 20 + 1 / 2) * (2 * π) ≤ (h / 20 + 1 / 2) * (2 * 3.15) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hA2 : Real.log (16 / ‖c‖) / (2 * π) ≤ h - 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h - 1 / 2) * (2 * 3) ≤ (h - 1 / 2) * (2 * π) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- `h(u) ≤ h ≤ 3h(u)`
  have hMi : M⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hM4
  have hden' : 0 < |u| + M⁻¹ := by positivity
  have hlog0 : Real.log (|u| + M⁻¹) ≤ 0 := Real.log_nonpos hden'.le (by linarith)
  have hheight : height M u = 1 - Real.log (|u| + M⁻¹) := by
    unfold height
    rw [one_div, Real.log_inv, max_eq_left (by linarith)]
    ring
  have hg1 : Real.log (|u| + M⁻¹) ≤ Real.log (|u| + 1 / 𝔪) :=
    Real.log_le_log hden' (by linarith)
  have hg2 : Real.log (|u| + 1 / 𝔪) ≤ Real.log 2 + Real.log (|u| + M⁻¹) := by
    rw [← Real.log_mul two_ne_zero hden'.ne']
    exact Real.log_le_log hden (by linarith [abs_nonneg u])
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  exact ⟨m, hm, by linarith, by linarith⟩

end Root

/-! ### Scales -/

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem trn_dPow_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (x / 10000) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]
  congr 1
  ring

/-- `½M^{-3·10^{-7}} ≤ |u|` in the range of §34. -/
private theorem trn_le_abs {κ M u : ℝ} (hM : 0 ≤ M) (hu : TrnEnergy κ M u) :
    M ^ (-(3 / 10 ^ 7) : ℝ) / 2 ≤ |u| := by
  have h : dPow M (-(3 / 1000)) = M ^ (-(3 / 10 ^ 7) : ℝ) := by
    rw [trn_dPow_eq hM]
    norm_num
  exact h ▸ hu.1

/-- Every constant multiple of `log M` is eventually at most `M^r`, for `r > 0`. -/
private theorem trn_mul_log_le (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ M in atTop, K * Real.log M ≤ M ^ r := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have hΛ : 0 ≤ Real.log M := Real.log_nonneg h1
  have hpow : 0 ≤ M ^ r := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hΛ, Real.norm_of_nonneg hpow, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_left (le_abs_self K) hΛ
  nlinarith

/-- Every constant multiple of `log² M` is eventually at most `M`. -/
private theorem trn_mul_sq_log_le (K : ℝ) : ∀ᶠ M in atTop, K * Real.log M ^ 2 ≤ M := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 2)).bound (one_div_pos.2 hK),
    eventually_ge_atTop (1 : ℝ)] with M hM h1
  have h2 : 0 ≤ Real.log M ^ 2 := sq_nonneg _
  have hM0 : 0 ≤ M := by linarith
  rw [Real.norm_of_nonneg h2, id, Real.norm_of_nonneg hM0, one_div, inv_mul_eq_div,
    le_div_iff₀ hK] at hM
  have := mul_le_mul_of_nonneg_right (le_abs_self K) h2
  nlinarith

/-- `h(v) ≤ 1 + log M` for `M ≥ 1`. -/
private theorem trn_height_le {M : ℝ} (hM : 1 ≤ M) (v : ℝ) : height M v ≤ 1 + Real.log M := by
  have hM0 : 0 < M := by linarith
  have h1 : Real.log (1 / (|v| + M⁻¹)) ≤ Real.log M := by
    refine Real.log_le_log (by positivity) ?_
    rw [one_div]
    exact inv_le_of_inv_le₀ hM0 (le_add_of_nonneg_left (abs_nonneg v))
  have h2 := max_le h1 (Real.log_nonneg hM)
  unfold height
  linarith

/-- `h(u) ≤ 2h(E)` once `|E| ≤ 2|u|`. -/
private theorem trn_height_le_two_mul {M u E : ℝ} (hM : 0 < M) (h : |E| ≤ 2 * |u|) :
    height M u ≤ 2 * height M E := by
  have hu : 0 < |u| + M⁻¹ := by positivity
  have hE : 0 < |E| + M⁻¹ := by positivity
  have h1 : Real.log (|E| + M⁻¹) ≤ Real.log 2 + Real.log (|u| + M⁻¹) := by
    rw [← Real.log_mul two_ne_zero hu.ne']
    exact Real.log_le_log hE (by linarith [inv_pos.2 hM])
  have h2 := le_max_left (Real.log (1 / (|E| + M⁻¹))) 0
  have h3 := le_max_right (Real.log (1 / (|E| + M⁻¹))) 0
  have h4 := Real.log_two_lt_d9
  have h5 : max (Real.log (1 / (|u| + M⁻¹))) 0 ≤
      max (Real.log (1 / (|E| + M⁻¹))) 0 + Real.log 2 := by
    refine max_le ?_ (add_nonneg h3 (Real.log_nonneg one_le_two))
    simp only [one_div, Real.log_inv] at h2 h3 ⊢
    linarith
  unfold height
  linarith

/-- `M^4 ≤ L_*` when `P ≥ 0`. -/
private theorem trn_pow_le_hostSide (o : Obs) {M : ℝ} (hM : 0 < M) (hP : 0 ≤ volP o M) :
    M ^ 4 ≤ (hostSide o M : ℝ) := by
  have hc : 1 ≤ Transmission.cellSide M :=
    Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hM _)
  have hpos : (0 : ℝ) < (Transmission.candPeriod M : ℝ) := by
    unfold Transmission.candPeriod
    exact_mod_cast (by omega : 0 < 100 * Transmission.cellSide M)
  have h1 : M ^ 4 ≤ M ^ 4 * Real.exp (64 * volP o M) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  refine h1.trans ?_
  unfold hostSide
  rw [Nat.cast_mul, mul_comm (Transmission.candPeriod M : ℝ), ← div_le_iff₀ hpos]
  exact Nat.le_ceil _

/-- the free root at every side `l ≥ M^4` for the energies of §34, up to `|u| = 4 − κ/2`. -/
theorem trn_root (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ cq Cq : ℝ, 0 < cq ∧ cq ≤ Cq ∧
    ∀ᶠ M in atTop, ∀ u : ℝ, TrnEnergy κ M u → ∀ 𝔪 : ℝ, M / 2 ≤ 𝔪 → 𝔪 ≤ M →
    ∀ (l : ℕ) [NeZero l], M ^ 4 ≤ (l : ℝ) → ∃ m : ℂ, FreeRoot l u (1 / 𝔪) m ∧ cq ≤ m.im ∧
      m.im ≤ Cq * Real.log M ∧ cq * height M u ≤ m.im ∧ m.im ≤ Cq * height M u := by
  obtain ⟨e₀, he₀, hsmall⟩ := trn_small_root
  obtain ⟨a, R, 𝔪₀, ha, -, hreg⟩ := trn_reg_root κ e₀ hκ he₀
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 1 + max (Real.log (1 / e₀)) 0 := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hH]; linarith [le_max_right (Real.log (1 / e₀)) 0]
  have hR : 3 ≤ max 3 R := le_max_left _ _
  have hcq : 0 < min (1 / 20) (a / H) := lt_min (by norm_num) (div_pos ha (by linarith))
  refine ⟨min (1 / 20) (a / H), 2 * max 3 R, hcq, (min_le_left _ _).trans (by linarith), ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (2 * 𝔪₀), eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with M hM h2 h1 hΛ u hu 𝔪 h𝔪1 h𝔪2 l _ hl
  have hM0 : 0 < M := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hh1 := one_le_height M u
  have key : ∃ m : ℂ, FreeRoot l u (1 / 𝔪) m ∧ min (1 / 20) (a / H) * height M u ≤ m.im ∧
      m.im ≤ max 3 R * height M u := by
    rcases le_or_gt |u| e₀ with h | h
    · obtain ⟨m, hm, lo, hi⟩ := hM u h 𝔪 h𝔪1 h𝔪2 l hl
      refine ⟨m, hm, ?_, hi.trans (mul_le_mul_of_nonneg_right hR (by linarith))⟩
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / 20) (a / H))
        (by linarith : 0 ≤ height M u)
      linarith
    · have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_left₀ h𝔪0.le h𝔪2 4).trans hl
      obtain ⟨m, hm, lo, hi⟩ := hreg 𝔪 (by linarith) l hl4 u (by linarith) hu.2
      have hhH : height M u ≤ H := by
        have h3 : Real.log (1 / (|u| + M⁻¹)) ≤ Real.log (1 / e₀) :=
          Real.log_le_log (by positivity)
            (one_div_le_one_div_of_le he₀ (by linarith [inv_pos.2 hM0]))
        unfold height
        rw [hH]
        linarith [max_le_max h3 (le_refl (0 : ℝ))]
      refine ⟨m, hm, ?_, hi.trans ((le_max_right 3 R).trans
        (le_mul_of_one_le_right (by linarith) hh1))⟩
      have h4 : min (1 / 20) (a / H) * height M u ≤ a / H * H :=
        mul_le_mul (min_le_right _ _) hhH (by linarith) (div_nonneg ha.le (by linarith))
      rw [div_mul_cancel₀ a (by linarith : H ≠ 0)] at h4
      linarith
  obtain ⟨m, hm, lo, hi⟩ := key
  have hC0 : 0 ≤ max 3 R := by linarith
  have hh2 : height M u ≤ 2 * Real.log M := (trn_height_le h1 u).trans (by linarith)
  refine ⟨m, hm, (le_mul_of_one_le_right hcq.le hh1).trans lo,
    hi.trans ((mul_le_mul_of_nonneg_left hh2 hC0).trans_eq (by ring)), lo,
    hi.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩

/-- the clock at both observations (23.1) [sharp:volumes], at a test energy `u ≠ E`: `p ≤ C b K`
on the spectral side and `p ≤ δK` on the transmission side, the reserve (23.2) [sharp:reserve] and
the side `L_*`. -/
theorem trn_clock (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (cq Cq : ℝ) (hc : 0 < cq) (hC : cq ≤ Cq) (a : ℝ)
    (ha : 0 ≤ a) : ∃ C : ℝ, 1 ≤ C ∧ ∀ b₀ δ : ℝ, 0 < b₀ → 0 < δ → ∀ᶠ M in atTop,
    ∀ (o : Obs) (u Y : ℝ), TrnEnergy κ M u → ObsAt b₀ a M u o → cq ≤ Y → cq * height M u ≤ Y →
      Y ≤ Cq * height M u →
      TrnRange C M (trialMassOf o M / Y) (logVol o M) ∧
      logVol o M ≤ volCoef C δ o * (trialMassOf o M / Y) ∧
      100 * lastTime M ≤ logVol o M ∧ Real.exp (11 * lastTime M) ≤ hostSide o M ∧
      lastTime M + Real.log (Y * trialMassOf o M) ≤ -Real.log (excessVar o M) ∧
      M ^ 4 ≤ (hostSide o M : ℝ) := by
  have hCq : 0 < Cq := hc.trans_le hC
  have hci : 0 < 1 / cq := one_div_pos.2 hc
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 129 + 1 / cq + 512 * Cq := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith
  refine ⟨C, hC1, fun b₀ δ hb₀ hδ => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ), logVol_bounds, trialMassOf_bounds,
    return_time_rows (R := 1) (b := b₀) (c := cq) (B := Cq) (ε := 1) one_pos hb₀ hc hCq one_pos,
    logVol_div_K_transmission (B := Cq) (ε := δ) hCq hδ,
    trn_mul_log_le (8 * (a + 1)) (r := 1 / 2) (by norm_num), trn_mul_sq_log_le 10,
    trn_mul_sq_log_le (40 * Cq / b₀)]
    with M hM1 hΛ hlv hmass hrt htr hA h10 hB o u Y hu hobs hcY _ hYh
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Real.log M := by linarith
  have hh1 := one_le_height M u
  have hh2 : height M u ≤ 2 * Real.log M := (trn_height_le hM1 u).trans (by linarith)
  have hY : 0 < Y := hc.trans_le hcY
  have hP0 : 0 ≤ volP o M := by
    cases o with
    | spectral b E =>
      exact mul_nonneg (hb₀.le.trans hobs.1)
        (div_nonneg hM0.le (zero_le_one.trans (one_le_height M E)))
    | transmission =>
      change 0 ≤ Transmission.transP M
      rw [Transmission.transP_eq_rpow hM0]
      exact Real.rpow_nonneg hM0.le _
  have hco : o.CoeffGe b₀ := by
    cases o with
    | spectral b E => exact hobs.1
    | transmission => trivial
  have hPM : volP o M ≤ M := by
    cases o with
    | spectral b E =>
      have h1 : M / height M E ≤ M := div_le_self hM0.le (one_le_height M E)
      change b * (M / height M E) ≤ M
      exact (mul_le_mul hobs.2.1 h1 (div_nonneg hM0.le (zero_le_one.trans (one_le_height M E)))
        zero_le_one).trans_eq (one_mul M)
    | transmission =>
      change Transmission.transP M ≤ M
      rw [Transmission.transP_eq_rpow hM0]
      exact (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)).trans_eq (Real.rpow_one M)
  obtain ⟨hp1, hp2⟩ := hlv o hP0
  obtain ⟨hm1, hm2⟩ := hmass o hP0
  have hmpos : 0 < trialMassOf o M := by linarith
  have hK : 0 < trialMassOf o M / Y := div_pos hmpos hY
  have hKlow : M ≤ 2 * Cq * height M u * (trialMassOf o M / Y) := by
    have h1 := mul_le_mul_of_nonneg_left hYh hK.le
    rw [div_mul_cancel₀ _ hY.ne'] at h1
    linarith
  have hKlog : M ≤ 4 * Cq * Real.log M * (trialMassOf o M / Y) := by
    refine hKlow.trans (mul_le_mul_of_nonneg_right ?_ hK.le)
    exact (mul_le_mul_of_nonneg_left hh2 (by positivity)).trans_eq (by ring)
  have hT0 : 0 ≤ lastTime M := by
    unfold lastTime dPow Transmission.transD
    positivity
  obtain ⟨-, hr2, hr3, hr4, -⟩ := hrt o hco u Y hcY hYh (lastTime M) hT0
    (by rw [one_mul]; rfl)
  rw [one_mul] at hr4
  have h8 : 8 * Real.log M + 2 ≤ 10 * Real.log M ^ 2 := by nlinarith
  refine ⟨⟨hΛ, ?_, ?_, by linarith, ?_⟩, ?_, hr3, hr4, hr2, trn_pow_le_hostSide o hM0 hP0⟩
  · rw [div_le_iff₀ hΛ0]
    have h1 : 4 * Cq * (Real.log M * (trialMassOf o M / Y)) ≤
        C * (Real.log M * (trialMassOf o M / Y)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hΛ0.le hK.le)
    linarith
  · have h1 : trialMassOf o M / Y ≤ 1 / cq * M := by
      rw [div_le_iff₀ hY]
      have h2 : 1 / cq * M * cq ≤ 1 / cq * M * Y :=
        mul_le_mul_of_nonneg_left hcY (by positivity)
      rw [show 1 / cq * M * cq = M by field_simp] at h2
      exact hm2.trans h2
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hM0.le)
  · have h1 : 129 * M ≤ C * M := mul_le_mul_of_nonneg_right (by linarith) hM0.le
    linarith
  · cases o with
    | spectral b E =>
      obtain ⟨hb1, -, huE⟩ := hobs
      have hb : 0 < b := hb₀.trans_le hb1
      have hhE : 0 < height M E := zero_lt_one.trans_le (one_le_height M E)
      -- `|u − E| ≤ |u|`, hence `h(u) ≤ 2h(E)`
      have hEu : |E| ≤ 2 * |u| := by
        have h1 : |u - E| ≤ |u| := by
          refine huE.trans (le_trans ?_ (trn_le_abs hM0.le hu))
          have h2 : height M E ≤ 2 * Real.log M := (trn_height_le hM1 E).trans (by linarith)
          have h3 : M ^ (1 / 2 : ℝ) ≤ M ^ (-(3 / 10 ^ 7) : ℝ) * M := by
            rw [← Real.rpow_add_one hM0.ne']
            exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
          have h4 : 2 * (a + 1) * height M E ≤ 2 * (a + 1) * (2 * Real.log M) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
          unfold scale
          rw [div_div_eq_mul_div, div_le_iff₀ hM0]
          linarith
        have h5 := abs_sub_abs_le_abs_sub E u
        rw [abs_sub_comm] at h5
        linarith
      have hhu := trn_height_le_two_mul hM0 hEu
      have hX : M / height M E ≤ 4 * Cq * (trialMassOf (.spectral b E) M / Y) := by
        rw [div_le_iff₀ hhE]
        refine hKlow.trans ?_
        have h1 := mul_le_mul_of_nonneg_left hhu
          (mul_nonneg (by positivity : 0 ≤ 2 * Cq) hK.le)
        linarith
      have hrem : 8 * Real.log M + 2 ≤ b * (trialMassOf (.spectral b E) M / Y) := by
        have h1 : 40 * Cq * Real.log M ^ 2 ≤ b₀ * M := by
          have h2 := mul_le_mul_of_nonneg_left hB hb₀.le
          rwa [show b₀ * (40 * Cq / b₀ * Real.log M ^ 2) = 40 * Cq * Real.log M ^ 2 by
            field_simp] at h2
        have h3 : (8 * Real.log M + 2) * (4 * Cq * Real.log M) ≤
            b * (trialMassOf (.spectral b E) M / Y) * (4 * Cq * Real.log M) := by
          have h4 : (8 * Real.log M + 2) * (4 * Cq * Real.log M) ≤ 40 * Cq * Real.log M ^ 2 := by
            have := mul_le_mul_of_nonneg_left hΛ (by positivity : 0 ≤ 8 * Cq * Real.log M)
            linarith
          have h5 : b₀ * M ≤ b * M := mul_le_mul_of_nonneg_right hb1 hM0.le
          have h6 := mul_le_mul_of_nonneg_left hKlog hb.le
          linarith
        exact le_of_mul_le_mul_right h3 (by positivity)
      change logVol (.spectral b E) M ≤ C * b * (trialMassOf (.spectral b E) M / Y)
      have h5 := mul_le_mul_of_nonneg_left hX hb.le
      have h6 : (512 * Cq + 1) * (b * (trialMassOf (.spectral b E) M / Y)) ≤
          C * (b * (trialMassOf (.spectral b E) M / Y)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hb.le hK.le)
      have h7 : volP (.spectral b E) M = b * (M / height M E) := rfl
      rw [h7] at hp2
      linarith
    | transmission => exact (div_le_iff₀ hK).1 (htr u Y hY hYh)

/-- the inequalities among the constants of §34 hold in the order of §33, with `c_path = τ/800`.
-/
theorem trn_order (lo : TrnLow) (hlo : lo.OK) : InOrder fun pr _ M =>
    (600 ≤ pr.k ∧ 1 ≤ pr.H₁ ∧ 0 < pr.τ ∧ pr.τ ≤ min (1 / 40000) (1 / (1000 * ((pr.k : ℝ) + 15))) ∧
      0 < pr.α ∧ pr.α ≤ pr.τ / 10 ^ 5 ∧ 1 ≤ pr.H₂ ∧ lo.Sl ≤ pr.Hs ∧ 25000 < 30 * pr.C₁ ∧
      0 < pr.c₂ ∧ 0 < pr.c₃ ∧ pr.c₃ ≤ pr.c₂ / 200 ∧ 1 ≤ pr.H₃ ∧ 0 < pr.cv ∧ 1 ≤ Real.log M) ∧
    0 < cPath pr ∧ cPath pr * Real.log 20 < pr.τ / 200 := by
  refine (inner_order lo.toLowPar hlo.1).mono fun pr _ M h => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -, h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, by
    unfold cPath; positivity, ?_⟩
  have h20 : Real.log 20 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    calc (20 : ℝ) < 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have := mul_lt_mul_of_pos_left h20 h3
  unfold cPath
  linarith

end Anderson2D.Trans
