module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The transmission function and the integration over the disk

The transmission function `h_z(r)` of (46.9) and its bounds, the disk measure `ν` at
`p = 1/4` and the three disk bounds (46.14).
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D.Transmission

/-- The transmission function `h_z(r) = (1 - |z|²)(1 - |r|²)/|1 - zr|²` of (46.9). -/
def transFun (z r : ℂ) : ℝ :=
  (1 - Complex.normSq z) * (1 - Complex.normSq r) / Complex.normSq (1 - z * r)

/-- The identity `1 - |r - z̄|²/|1 - zr|² = h_z(r)` behind (46.9). -/
theorem one_sub_normSq_reflect {z r : ℂ} (hd : 1 - z * r ≠ 0) :
    1 - Complex.normSq ((r - conj z) / (1 - z * r)) = transFun z r := by
  have hd' : Complex.normSq (1 - z * r) ≠ 0 := by simpa using hd
  rw [Complex.normSq_div, transFun, eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

/-- `‖1 - zr‖ ≥ 1 - ‖z‖` for `‖r‖ ≤ 1`. -/
private theorem norm_one_sub_mul_ge {z r : ℂ} (hr : ‖r‖ ≤ 1) :
    1 - ‖z‖ ≤ ‖1 - z * r‖ := by
  have h1 : ‖z * r‖ ≤ ‖z‖ := by
    rw [norm_mul]
    calc ‖z‖ * ‖r‖ ≤ ‖z‖ * 1 := by gcongr
      _ = ‖z‖ := mul_one _
  have h2 : ‖(1 : ℂ)‖ - ‖z * r‖ ≤ ‖1 - z * r‖ := norm_sub_norm_le _ _
  simp only [norm_one] at h2
  linarith

/-- `1 - zr ≠ 0` on the open disk in `z` and the closed disk in `r`. -/
private theorem one_sub_mul_ne_zero {z r : ℂ} (hz : ‖z‖ < 1) (hr : ‖r‖ ≤ 1) : 1 - z * r ≠ 0 := by
  intro h
  have := norm_one_sub_mul_ge (z := z) hr
  rw [h, norm_zero] at this
  linarith

/-- `0 ≤ h_z(r) ≤ 1` on the open disk in `z` and the closed disk in `r`. -/
theorem transFun_mem_Icc {z r : ℂ} (hz : ‖z‖ < 1) (hr : ‖r‖ ≤ 1) :
    0 ≤ transFun z r ∧ transFun z r ≤ 1 := by
  have hd : 1 - z * r ≠ 0 := one_sub_mul_ne_zero hz hr
  have hz2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hr2 : Complex.normSq r ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg r]
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (Complex.normSq_nonneg _), ?_⟩
  rw [← one_sub_normSq_reflect hd]
  linarith [Complex.normSq_nonneg ((r - conj z) / (1 - z * r))]

/-- Lipschitz bound of Section 46.1.4 (from the denominator bound):
`|h_z(r) - h_z(r')| ≤ 8 (1 - |z|)⁻² |r - r'|` on the closed disk. -/
theorem transFun_lipschitz {z r r' : ℂ} (hz : ‖z‖ < 1) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) :
    |transFun z r - transFun z r'| ≤ 8 * ((1 - ‖z‖) ^ 2)⁻¹ * ‖r - r'‖ := by
  have hd : 1 - z * r ≠ 0 := one_sub_mul_ne_zero hz hr
  have hd' : 1 - z * r' ≠ 0 := one_sub_mul_ne_zero hz hr'
  set u : ℂ := (r - conj z) / (1 - z * r) with hu
  set u' : ℂ := (r' - conj z) / (1 - z * r') with hu'
  have hy : 0 < 1 - ‖z‖ := by linarith
  have hh : transFun z r = 1 - ‖u‖ ^ 2 := by
    rw [← one_sub_normSq_reflect hd, Complex.normSq_eq_norm_sq]
  have hh' : transFun z r' = 1 - ‖u'‖ ^ 2 := by
    rw [← one_sub_normSq_reflect hd', Complex.normSq_eq_norm_sq]
  have hu1 : ‖u‖ ≤ 1 := by
    have := (transFun_mem_Icc hz hr).1
    rw [hh] at this
    nlinarith [norm_nonneg u]
  have hu1' : ‖u'‖ ≤ 1 := by
    have := (transFun_mem_Icc hz hr').1
    rw [hh'] at this
    nlinarith [norm_nonneg u']
  have hdiff : u - u' = (1 - z * conj z) * (r - r') / ((1 - z * r) * (1 - z * r')) := by
    rw [hu, hu', div_sub_div _ _ hd hd']
    congr 1
    ring
  have hzz : ‖1 - z * conj z‖ ≤ 2 * (1 - ‖z‖) := by
    have : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]
    have h2 : (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg z])]
    nlinarith [norm_nonneg z]
  have hl := norm_one_sub_mul_ge (z := z) hr
  have hl' := norm_one_sub_mul_ge (z := z) hr'
  have hnorm : ‖u - u'‖ ≤ 2 * (1 - ‖z‖) * ‖r - r'‖ / ((1 - ‖z‖) * (1 - ‖z‖)) := by
    rw [hdiff, norm_div, norm_mul, norm_mul]
    have hpos : 0 < (1 - ‖z‖) * (1 - ‖z‖) := mul_pos hy hy
    rw [div_le_div_iff₀ (by positivity) hpos]
    have e1 : (1 - ‖z‖) * (1 - ‖z‖) ≤ ‖1 - z * r‖ * ‖1 - z * r'‖ :=
      mul_le_mul hl hl' hy.le (by linarith)
    calc ‖1 - z * conj z‖ * ‖r - r'‖ * ((1 - ‖z‖) * (1 - ‖z‖))
        ≤ (2 * (1 - ‖z‖)) * ‖r - r'‖ * (‖1 - z * r‖ * ‖1 - z * r'‖) := by
          gcongr
      _ = _ := by ring
  have hab : |transFun z r - transFun z r'| ≤ 2 * ‖u - u'‖ := by
    rw [hh, hh']
    have : (1 - ‖u‖ ^ 2) - (1 - ‖u'‖ ^ 2) = (‖u'‖ - ‖u‖) * (‖u'‖ + ‖u‖) := by ring
    rw [this, abs_mul]
    have h3 : |‖u'‖ - ‖u‖| ≤ ‖u - u'‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le u u'
    have h4 : |‖u'‖ + ‖u‖| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |‖u'‖ - ‖u‖| * |‖u'‖ + ‖u‖| ≤ ‖u - u'‖ * 2 := by gcongr
      _ = _ := by ring
  have hfin : 2 * (2 * (1 - ‖z‖) * ‖r - r'‖ / ((1 - ‖z‖) * (1 - ‖z‖))) ≤
      8 * ((1 - ‖z‖) ^ 2)⁻¹ * ‖r - r'‖ := by
    have hy1 : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
    have : 2 * (2 * (1 - ‖z‖) * ‖r - r'‖ / ((1 - ‖z‖) * (1 - ‖z‖))) =
        4 * ((1 - ‖z‖))⁻¹ * ‖r - r'‖ := by
      field_simp
      ring
    rw [this]
    have h5 : ((1 - ‖z‖))⁻¹ ≤ 2 * ((1 - ‖z‖) ^ 2)⁻¹ := by
      have e : 2 * ((1 - ‖z‖) ^ 2)⁻¹ - (1 - ‖z‖)⁻¹ = (2 - (1 - ‖z‖)) / (1 - ‖z‖) ^ 2 := by
        field_simp
      have : 0 ≤ (2 - (1 - ‖z‖)) / (1 - ‖z‖) ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    have h6 : 0 ≤ ‖r - r'‖ := norm_nonneg _
    nlinarith
  calc _ ≤ 2 * ‖u - u'‖ := hab
    _ ≤ _ := by linarith

/-- The measure `dν = x^{p-2} dx d(arg z)/(2π)` of (46.14) at `p = 1/4`, on the
coordinates `(x, θ)` with `0 < x ≤ 1/2`, `-π < θ ≤ π`. -/
def diskMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (-Real.pi) Real.pi)).withDensity
    fun q => ENNReal.ofReal (q.1 ^ (-(7 : ℝ) / 4) / (2 * Real.pi))

/-- The point `z = (1 - x) e^{iθ}` of the disk with coordinates `(x, θ)`. -/
def diskPoint (q : ℝ × ℝ) : ℂ := ((1 - q.1 : ℝ) : ℂ) * Complex.exp (q.2 * I)

/-- The denominator `|1 - zr|²` of the transmission function, written in the radius coordinate `x`
(so `|z| = 1 - x`), the modulus `ρ = ‖r‖` and the phase `ψ = arg z + arg r`. -/
def disk_denom (ρ x ψ : ℝ) : ℝ := 1 - 2 * ((1 - x) * ρ) * Real.cos ψ + ((1 - x) * ρ) ^ 2

/-- The transmission function along the radius coordinate `x` and the phase `ψ = θ + arg r`,
as a function of `ρ = ‖r‖`. -/
def disk_kernel (ρ x ψ : ℝ) : ℝ := x * (2 - x) * (1 - ρ ^ 2) / disk_denom ρ x ψ

/-- `h_z(r)` at `z = diskPoint (x, θ)` is `disk_kernel ‖r‖ x (θ + arg r)`. -/
private theorem disk_kernel_eq (x θ : ℝ) (r : ℂ) :
    transFun (diskPoint (x, θ)) r = disk_kernel ‖r‖ x (θ + Complex.arg r) := by
  have hr : (‖r‖ : ℂ) * Complex.exp (Complex.arg r * I) = r := Complex.norm_mul_exp_arg_mul_I r
  have hzr : diskPoint (x, θ) * r =
      (((1 - x) * ‖r‖ : ℝ) : ℂ) * Complex.exp (((θ + Complex.arg r : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← hr]
    unfold diskPoint
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hn1 : Complex.normSq (diskPoint (x, θ)) = (1 - x) ^ 2 := by
    unfold diskPoint
    rw [map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _)]
    rw [Complex.norm_exp_ofReal_mul_I] 
    ring
  have hn2 : Complex.normSq (1 - diskPoint (x, θ) * r) =
      1 - 2 * ((1 - x) * ‖r‖) * Real.cos (θ + Complex.arg r) + ((1 - x) * ‖r‖) ^ 2 := by
    rw [hzr, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq (θ + Complex.arg r)]
  unfold transFun disk_kernel disk_denom
  rw [hn1, hn2, Complex.normSq_eq_norm_sq r]
  ring


private lemma disk_denom_eq (ρ x ψ : ℝ) :
    disk_denom ρ x ψ = (1 - (1 - x) * ρ) ^ 2 + 2 * ((1 - x) * ρ) * (1 - Real.cos ψ) := by
  unfold disk_denom; ring

/-- `x ≤ 1 - (1 - x) ρ`. -/
private lemma disk_le_one_sub_s {ρ x : ℝ} (hρ1 : ρ ≤ 1) (hx1 : x ≤ 1) :
    x ≤ 1 - (1 - x) * ρ := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hρ1)]

private lemma disk_denom_pos {ρ x ψ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < disk_denom ρ x ψ := by
  rw [disk_denom_eq]
  have h1 := disk_le_one_sub_s hρ1 hx1
  have h2 : 0 ≤ (1 - x) * ρ := mul_nonneg (by linarith) hρ0
  have h3 : 0 ≤ 1 - Real.cos ψ := by linarith [Real.cos_le_one ψ]
  have : 0 < (1 - (1 - x) * ρ) ^ 2 := by
    have : 0 < 1 - (1 - x) * ρ := by linarith
    positivity
  nlinarith [mul_nonneg h2 h3]

/-- Upper bound for the denominator, `|1 - zr|² ≤ (x + b)² + ψ²` with `b = 1 - ρ²`. -/
private lemma disk_denom_le {ρ x ψ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    disk_denom ρ x ψ ≤ (x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2 := by
  rw [disk_denom_eq]
  have h2 : 0 ≤ (1 - x) * ρ := mul_nonneg (by linarith) hρ0
  have h2' : (1 - x) * ρ ≤ 1 := by nlinarith
  have hcos : 1 - ψ ^ 2 / 2 ≤ Real.cos ψ := Real.one_sub_sq_div_two_le_cos
  have hs1 : 1 - (1 - x) * ρ ≤ x + (1 - ρ ^ 2) := by nlinarith
  have hs0 : 0 ≤ 1 - (1 - x) * ρ := by linarith
  have e1 : (1 - (1 - x) * ρ) ^ 2 ≤ (x + (1 - ρ ^ 2)) ^ 2 := by gcongr
  have e2 : 2 * ((1 - x) * ρ) * (1 - Real.cos ψ) ≤ ψ ^ 2 := by
    have : 1 - Real.cos ψ ≤ ψ ^ 2 / 2 := by linarith
    calc 2 * ((1 - x) * ρ) * (1 - Real.cos ψ) ≤ 2 * ((1 - x) * ρ) * (ψ ^ 2 / 2) := by gcongr
      _ = ((1 - x) * ρ) * ψ ^ 2 := by ring
      _ ≤ 1 * ψ ^ 2 := by gcongr
      _ = ψ ^ 2 := one_mul _
  linarith

/-- Lower bound for the denominator on `|ψ| ≤ π`, `|1 - zr|² ≥ ((x + b)² + ψ²)/40`. -/
private lemma disk_denom_ge {ρ x ψ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hψ : |ψ| ≤ Real.pi) :
    ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2) / 40 ≤ disk_denom ρ x ψ := by
  rw [disk_denom_eq]
  have hx1' : x ≤ 1 := by linarith
  have h2 : 0 ≤ (1 - x) * ρ := mul_nonneg (by linarith) hρ0
  have h2' : (1 - x) * ρ ≤ 1 := by nlinarith
  have hcos : Real.cos ψ ≤ 1 - 2 / Real.pi ^ 2 * ψ ^ 2 := Real.cos_le_one_sub_mul_cos_sq hψ
  have h3 : 2 / Real.pi ^ 2 * ψ ^ 2 ≤ 1 - Real.cos ψ := by linarith
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hψ2 : ψ ^ 2 ≤ 16 := by
    have : ψ ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs ψ]; exact pow_le_pow_left₀ (abs_nonneg _) hψ 2
    nlinarith
  have hb1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have hb0 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  by_cases hs : 1 / 4 ≤ (1 - x) * ρ
  · -- the phase term carries the bound
    have hρ' : 1 / 4 ≤ ρ := by nlinarith
    have ha : (x + (1 - ρ ^ 2)) / 4 ≤ 1 - (1 - x) * ρ := by nlinarith
    have ha0 : 0 ≤ (x + (1 - ρ ^ 2)) / 4 := by positivity
    have e1 : ((x + (1 - ρ ^ 2)) / 4) ^ 2 ≤ (1 - (1 - x) * ρ) ^ 2 := by gcongr
    have e2 : ψ ^ 2 / Real.pi ^ 2 ≤ 2 * ((1 - x) * ρ) * (1 - Real.cos ψ) := by
      have : 2 / Real.pi ^ 2 * ψ ^ 2 * (2 * ((1 - x) * ρ)) ≤
          (1 - Real.cos ψ) * (2 * ((1 - x) * ρ)) := by gcongr
      have e3 : ψ ^ 2 / Real.pi ^ 2 ≤ 2 / Real.pi ^ 2 * ψ ^ 2 * (2 * ((1 - x) * ρ)) := by
        have : ψ ^ 2 / Real.pi ^ 2 = 2 / Real.pi ^ 2 * ψ ^ 2 * (1 / 2) := by
          field_simp
        rw [this]
        have : 0 ≤ 2 / Real.pi ^ 2 * ψ ^ 2 := by positivity
        have : (1 / 2 : ℝ) ≤ 2 * ((1 - x) * ρ) := by linarith
        gcongr
      linarith
    have e4 : ψ ^ 2 / 16 ≤ ψ ^ 2 / Real.pi ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ψ) (by positivity) (by nlinarith)
    nlinarith [sq_nonneg (x + (1 - ρ ^ 2)), sq_nonneg ψ]
  · -- small `s`: the real part of the denominator carries the bound
    have hs := not_le.1 hs
    have e1 : (3 / 4 : ℝ) ^ 2 ≤ (1 - (1 - x) * ρ) ^ 2 := by gcongr; linarith
    have e2 : 0 ≤ 2 * ((1 - x) * ρ) * (1 - Real.cos ψ) :=
      mul_nonneg (by positivity) (by linarith [Real.cos_le_one ψ])
    have e3 : (x + (1 - ρ ^ 2)) ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith


private lemma disk_kernel_nonneg {ρ x ψ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) : 0 ≤ disk_kernel ρ x ψ := by
  unfold disk_kernel
  have hb : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  exact div_nonneg (mul_nonneg (mul_nonneg hx0.le (by linarith)) hb)
    (disk_denom_pos hρ0 hρ1 hx0 hx1).le

/-- Lower bound `x b/((x + b)² + ψ²) ≤ h` with `b = 1 - ρ²`. -/
private lemma disk_kernel_ge {ρ x ψ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) :
    x * (1 - ρ ^ 2) / ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2) ≤ disk_kernel ρ x ψ := by
  unfold disk_kernel
  have hb : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hQ := disk_denom_pos (ψ := ψ) hρ0 hρ1 hx0 hx1
  have hQle := disk_denom_le (ψ := ψ) hρ0 hρ1 hx0.le hx1
  calc x * (1 - ρ ^ 2) / ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2)
      ≤ x * (1 - ρ ^ 2) / disk_denom ρ x ψ :=
        div_le_div_of_nonneg_left (mul_nonneg hx0.le hb) hQ hQle
    _ ≤ x * (2 - x) * (1 - ρ ^ 2) / disk_denom ρ x ψ := by
        apply div_le_div_of_nonneg_right _ hQ.le
        have : 0 ≤ x * (1 - ρ ^ 2) * (1 - x) := mul_nonneg (mul_nonneg hx0.le hb) (by linarith)
        nlinarith

/-- Upper bound `h ≤ 80 x b/((x + b)² + ψ²)` for `|ψ| ≤ π`, `b = 1 - ρ²`. -/
private lemma disk_kernel_le {ρ x ψ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1 / 2) (hψ : |ψ| ≤ Real.pi) :
    disk_kernel ρ x ψ ≤ 80 * (x * (1 - ρ ^ 2)) / ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2) := by
  unfold disk_kernel
  have hx1' : x ≤ 1 := by linarith
  have hb : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hQ := disk_denom_pos (ψ := ψ) hρ0 hρ1 hx0 hx1'
  have hQge := disk_denom_ge hρ0 hρ1 hx0 hx1 hψ
  have hA : 0 < (x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2 := by positivity
  have hxb : 0 ≤ x * (1 - ρ ^ 2) := mul_nonneg hx0.le hb
  rw [div_le_div_iff₀ hQ hA]
  have h1 : x * (2 - x) * (1 - ρ ^ 2) ≤ 2 * (x * (1 - ρ ^ 2)) := by nlinarith
  calc x * (2 - x) * (1 - ρ ^ 2) * ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2)
      ≤ 2 * (x * (1 - ρ ^ 2)) * ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2) := by gcongr
    _ ≤ 2 * (x * (1 - ρ ^ 2)) * (40 * disk_denom ρ x ψ) := by gcongr; linarith
    _ = 80 * (x * (1 - ρ ^ 2)) * disk_denom ρ x ψ := by ring

/-- `∫_{-π}^{π} dψ/(a² + ψ²) ≤ π/a`. -/
private lemma disk_integral_inv_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ ψ in (-Real.pi)..Real.pi, 1 / (a ^ 2 + ψ ^ 2) ≤ Real.pi / a := by
  have h1 : ∀ ψ : ℝ, 1 / (a ^ 2 + ψ ^ 2) = (a ^ 2)⁻¹ * (1 + (ψ / a) ^ 2)⁻¹ := by
    intro ψ
    field_simp
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.integral_comp_div (a := -Real.pi) (b := Real.pi)
    (fun u : ℝ => (1 + u ^ 2)⁻¹) ha.ne'
  rw [h2, integral_inv_one_add_sq, smul_eq_mul]
  have h3 := Real.arctan_lt_pi_div_two (Real.pi / a)
  have h4 := Real.neg_pi_div_two_lt_arctan (-Real.pi / a)
  have h5 : (a ^ 2)⁻¹ * (a * (Real.arctan (Real.pi / a) - Real.arctan (-Real.pi / a))) ≤
      (a ^ 2)⁻¹ * (a * Real.pi) := by
    gcongr
    linarith
  calc _ ≤ _ := h5
    _ = Real.pi / a := by field_simp


/-- `∫_{-π}^{π} (a² + ψ²)^{-7/8} dψ ≤ (14/3) a^{-3/4}` for `0 < a ≤ π`. -/
private lemma disk_integral_rpow_le {a : ℝ} (ha : 0 < a) (haπ : a ≤ Real.pi) :
    ∫ ψ in (-Real.pi)..Real.pi, (a ^ 2 + ψ ^ 2) ^ (-(7 : ℝ) / 8) ≤
      14 / 3 * a ^ (-(3 : ℝ) / 4) := by
  set f : ℝ → ℝ := fun ψ => (a ^ 2 + ψ ^ 2) ^ (-(7 : ℝ) / 8) with hf
  have hfc : Continuous f := by
    refine Continuous.rpow_const (by fun_prop) (fun ψ => Or.inl (by positivity))
  have hfi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => hfc.intervalIntegrable u v
  have hpi : 0 < Real.pi := Real.pi_pos
  have heven : ∫ ψ in (-Real.pi)..0, f ψ = ∫ ψ in (0 : ℝ)..Real.pi, f ψ := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) f
    simp only [neg_zero] at this
    have e : ∀ ψ : ℝ, f (-ψ) = f ψ := fun ψ => by simp [hf]
    simp only [e] at this
    exact this.symm
  have hsplit : ∫ ψ in (-Real.pi)..Real.pi, f ψ =
      (∫ ψ in (-Real.pi)..0, f ψ) + ∫ ψ in (0 : ℝ)..Real.pi, f ψ :=
    (intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _)).symm
  have hsplit2 : ∫ ψ in (0 : ℝ)..Real.pi, f ψ =
      (∫ ψ in (0 : ℝ)..a, f ψ) + ∫ ψ in a..Real.pi, f ψ :=
    (intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _)).symm
  have h1 : ∫ ψ in (0 : ℝ)..a, f ψ ≤ a ^ (-(3 : ℝ) / 4) := by
    have hc : ∫ ψ in (0 : ℝ)..a, (a ^ (-(7 : ℝ) / 4)) = a * a ^ (-(7 : ℝ) / 4) := by
      simp
    have hle : ∫ ψ in (0 : ℝ)..a, f ψ ≤ ∫ ψ in (0 : ℝ)..a, (a ^ (-(7 : ℝ) / 4)) := by
      apply intervalIntegral.integral_mono_on ha.le (hfi _ _) intervalIntegrable_const
      intro ψ _
      change (a ^ 2 + ψ ^ 2) ^ (-(7 : ℝ) / 8) ≤ a ^ (-(7 : ℝ) / 4)
      have : a ^ (-(7 : ℝ) / 4) = (a ^ 2) ^ (-(7 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
      rw [this]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ψ]) (by norm_num)
    have : a * a ^ (-(7 : ℝ) / 4) = a ^ (-(3 : ℝ) / 4) := by
      rw [show (-(3 : ℝ) / 4) = 1 + (-(7 : ℝ) / 4) by norm_num, Real.rpow_add ha, Real.rpow_one]
    linarith
  have h2 : ∫ ψ in a..Real.pi, f ψ ≤ 4 / 3 * a ^ (-(3 : ℝ) / 4) := by
    have hint : ∫ ψ in a..Real.pi, ψ ^ (-(7 : ℝ) / 4) =
        (Real.pi ^ (-(7 : ℝ) / 4 + 1) - a ^ (-(7 : ℝ) / 4 + 1)) / (-(7 : ℝ) / 4 + 1) := by
      apply integral_rpow
      right
      refine ⟨by norm_num, ?_⟩
      rw [Set.mem_uIcc]
      push Not
      exact ⟨fun h => absurd h (not_le.2 ha), fun h => absurd h (not_le.2 (ha.trans_le haπ))⟩
    have hle : ∫ ψ in a..Real.pi, f ψ ≤ ∫ ψ in a..Real.pi, ψ ^ (-(7 : ℝ) / 4) := by
      apply intervalIntegral.integral_mono_on haπ (hfi _ _)
      · apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.rpow_const continuousOn_id
        intro ψ hψ
        left
        have : a ≤ ψ := by
          rw [Set.uIcc_of_le haπ] at hψ; exact hψ.1
        simp only [id]; linarith
      · intro ψ hψ
        have hψ0 : 0 < ψ := ha.trans_le hψ.1
        change (a ^ 2 + ψ ^ 2) ^ (-(7 : ℝ) / 8) ≤ ψ ^ (-(7 : ℝ) / 4)
        have : ψ ^ (-(7 : ℝ) / 4) = (ψ ^ 2) ^ (-(7 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hψ0.le]; norm_num
        rw [this]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg a]) (by norm_num)
    have hpos : 0 ≤ Real.pi ^ (-(7 : ℝ) / 4 + 1) := by positivity
    have e : (Real.pi ^ (-(7 : ℝ) / 4 + 1) - a ^ (-(7 : ℝ) / 4 + 1)) / (-(7 : ℝ) / 4 + 1) =
        4 / 3 * (a ^ (-(3 : ℝ) / 4) - Real.pi ^ (-(3 : ℝ) / 4)) := by
      rw [show (-(7 : ℝ) / 4 + 1) = -(3 : ℝ) / 4 by norm_num]
      field_simp
      ring
    have : 0 ≤ Real.pi ^ (-(3 : ℝ) / 4) := by positivity
    linarith
  linarith

private lemma disk_kernel_continuous {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) : Continuous (disk_kernel ρ x) := by
  unfold disk_kernel
  refine Continuous.div continuous_const (by unfold disk_denom; fun_prop) ?_
  intro ψ
  exact (disk_denom_pos hρ0 hρ1 hx0 hx1).ne'

private lemma disk_kernel_periodic (ρ x : ℝ) :
    Function.Periodic (disk_kernel ρ x) (2 * Real.pi) := by
  intro ψ
  simp [disk_kernel, disk_denom, Real.cos_add_two_pi]

/-- Upper bound of the phase integral `∫_{-π}^{π} h dψ ≤ 80 π x b/(x + b)`. -/
private lemma disk_J_le {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    ∫ ψ in (-Real.pi)..Real.pi, disk_kernel ρ x ψ ≤
      80 * Real.pi * (x * (1 - ρ ^ 2)) / (x + (1 - ρ ^ 2)) := by
  have hb : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have ha : 0 < x + (1 - ρ ^ 2) := by linarith
  have hc := disk_kernel_continuous hρ0 hρ1 hx0 (by linarith)
  have hle : ∫ ψ in (-Real.pi)..Real.pi, disk_kernel ρ x ψ ≤
      ∫ ψ in (-Real.pi)..Real.pi, 80 * (x * (1 - ρ ^ 2)) * ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hc.intervalIntegrable _ _)
    · apply Continuous.intervalIntegrable
      exact Continuous.mul continuous_const (Continuous.inv₀ (by fun_prop) (fun ψ => by positivity))
    · intro ψ hψ
      have hψ' : |ψ| ≤ Real.pi := abs_le.2 hψ
      have := disk_kernel_le hρ0 hρ1 hx0 hx1 hψ'
      simpa [div_eq_mul_inv] using this
  rw [intervalIntegral.integral_const_mul] at hle
  have := disk_integral_inv_sq_le ha
  simp only [one_div] at this
  have hxb : 0 ≤ 80 * (x * (1 - ρ ^ 2)) := by positivity
  calc _ ≤ _ := hle
    _ ≤ 80 * (x * (1 - ρ ^ 2)) * (Real.pi / (x + (1 - ρ ^ 2))) := by gcongr
    _ = _ := by ring

/-- Lower bound of the phase integral `∫_{-π}^{π} h dψ ≥ x b/(x + b)`. -/
private lemma disk_J_ge {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (haπ : x + (1 - ρ ^ 2) ≤ Real.pi) :
    x * (1 - ρ ^ 2) / (x + (1 - ρ ^ 2)) ≤ ∫ ψ in (-Real.pi)..Real.pi, disk_kernel ρ x ψ := by
  have hb : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  set a := x + (1 - ρ ^ 2) with ha_def
  have ha : 0 < a := by linarith
  have hc := disk_kernel_continuous hρ0 hρ1 hx0 (by linarith)
  have h1 : ∫ ψ in (-a)..a, disk_kernel ρ x ψ ≤ ∫ ψ in (-Real.pi)..Real.pi, disk_kernel ρ x ψ := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) haπ
    · exact Filter.Eventually.of_forall (fun ψ => disk_kernel_nonneg hρ0 hρ1 hx0 (by linarith))
    · exact hc.intervalIntegrable _ _
  have h2 : ∫ ψ in (-a)..a, (x * (1 - ρ ^ 2)) / (2 * a ^ 2) ≤
      ∫ ψ in (-a)..a, disk_kernel ρ x ψ := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hc.intervalIntegrable _ _)
    intro ψ hψ
    have hψ2 : ψ ^ 2 ≤ a ^ 2 := by nlinarith [hψ.1, hψ.2]
    calc (x * (1 - ρ ^ 2)) / (2 * a ^ 2) ≤ x * (1 - ρ ^ 2) / (a ^ 2 + ψ ^ 2) := by
          apply div_le_div_of_nonneg_left (mul_nonneg hx0.le hb) (by positivity) (by linarith)
      _ ≤ _ := disk_kernel_ge hρ0 hρ1 hx0 (by linarith)
  have h3 : ∫ ψ in (-a)..a, (x * (1 - ρ ^ 2)) / (2 * a ^ 2) = x * (1 - ρ ^ 2) / a := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  linarith

/-- Upper bound of the `7/8`-moment of the phase integral. -/
private lemma disk_J7_le {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    ∫ ψ in (-Real.pi)..Real.pi, (disk_kernel ρ x ψ) ^ (7 / 8 : ℝ) ≤
      (80 * (x * (1 - ρ ^ 2))) ^ (7 / 8 : ℝ) * (14 / 3 * (x + (1 - ρ ^ 2)) ^ (-(3 : ℝ) / 4)) := by
  have hb : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hb1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have ha : 0 < x + (1 - ρ ^ 2) := by linarith
  have haπ : x + (1 - ρ ^ 2) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hc := disk_kernel_continuous hρ0 hρ1 hx0 (by linarith)
  have hle : ∫ ψ in (-Real.pi)..Real.pi, (disk_kernel ρ x ψ) ^ (7 / 8 : ℝ) ≤
      ∫ ψ in (-Real.pi)..Real.pi, (80 * (x * (1 - ρ ^ 2))) ^ (7 / 8 : ℝ) *
        ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2) ^ (-(7 : ℝ) / 8) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    · exact (hc.rpow_const (fun _ => Or.inr (by norm_num))).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      exact Continuous.mul continuous_const
        (Continuous.rpow_const (by fun_prop) (fun ψ => Or.inl (by positivity)))
    · intro ψ hψ
      have hψ' : |ψ| ≤ Real.pi := abs_le.2 hψ
      have h1 := disk_kernel_le hρ0 hρ1 hx0 hx1 hψ'
      have h0 := disk_kernel_nonneg (ψ := ψ) hρ0 hρ1 hx0 (by linarith)
      have h2 : disk_kernel ρ x ψ ≤
          80 * (x * (1 - ρ ^ 2)) * ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2)⁻¹ := by
        simpa [div_eq_mul_inv] using h1
      calc (disk_kernel ρ x ψ) ^ (7 / 8 : ℝ)
          ≤ (80 * (x * (1 - ρ ^ 2)) * ((x + (1 - ρ ^ 2)) ^ 2 + ψ ^ 2)⁻¹) ^ (7 / 8 : ℝ) :=
            Real.rpow_le_rpow h0 h2 (by norm_num)
        _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity)]
          norm_num
  rw [intervalIntegral.integral_const_mul] at hle
  have := disk_integral_rpow_le ha haπ
  calc _ ≤ _ := hle
    _ ≤ _ := by gcongr


/-- The integral of a continuous `2π`-periodic function over `[-π + α, π + α]` equals its integral
over `[-π, π]`. -/
private lemma disk_periodic_shift {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F (2 * Real.pi)) (α : ℝ) :
    ∫ ψ in (-Real.pi + α)..(Real.pi + α), F ψ = ∫ ψ in (-Real.pi)..Real.pi, F ψ := by
  have hi : ∀ u v : ℝ, IntervalIntegrable F volume u v := fun u v => hc.intervalIntegrable u v
  have h1 : ∫ ψ in Real.pi..(Real.pi + α), F ψ = ∫ ψ in (-Real.pi)..(-Real.pi + α), F ψ := by
    have := intervalIntegral.integral_comp_add_right (a := -Real.pi) (b := -Real.pi + α) F
      (2 * Real.pi)
    have e : ∀ ψ : ℝ, F (ψ + 2 * Real.pi) = F ψ := hp
    simp only [e] at this
    rw [this]
    congr 1 <;> ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi + α) Real.pi)
      (hi Real.pi (Real.pi + α)), h1, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

/-- The phase integral of a nonnegative continuous `2π`-periodic function does not depend on the
shift by `arg r`. -/
private lemma disk_theta_lintegral {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F (2 * Real.pi)) (hnn : ∀ ψ, 0 ≤ F ψ) (α : ℝ) :
    ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (F (θ + α)) =
      ENNReal.ofReal (∫ ψ in (-Real.pi)..Real.pi, F ψ) := by
  have hint : IntegrableOn (fun θ => F (θ + α)) (Set.Ioc (-Real.pi) Real.pi) :=
    (hc.comp (by fun_prop : Continuous fun θ : ℝ => θ + α)).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun θ => hnn _)]
  congr 1
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_comp_add_right (fun ψ => F ψ) α]
  exact disk_periodic_shift hc hp α

/-- The integral against `diskMeasure` of a measurable function is the iterated integral over
`x ∈ (0, 1/2]` and `θ ∈ (-π, π]` with the density `x^{-7/4}/(2π)`. -/
private lemma disk_lintegral_eq {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂diskMeasure =
      ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, g (x, θ) := by
  have hd : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) := by
    fun_prop
  unfold diskMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hg, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ ((hd.mul hg).aemeasurable)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]


/-- `∫_0^u x^e dx = u^{e+1}/(e+1)` as a lower integral, for `e > -1`. -/
private lemma disk_lintegral_Ioc_rpow {e u : ℝ} (he : -1 < e) (hu : 0 < u) :
    ∫⁻ x in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (x ^ e) = ENNReal.ofReal (u ^ (e + 1) / (e + 1)) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ e) (Set.Ioc 0 u) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u) he).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) u)] fun x : ℝ => x ^ e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hu.le,
    integral_rpow (Or.inl he), Real.zero_rpow (by linarith : e + 1 ≠ 0), sub_zero]

/-- `∫_c^d x^e dx = (d^{e+1} - c^{e+1})/(e+1)` as a lower integral, for `0 < c ≤ d`, `e ≠ -1`. -/
private lemma disk_lintegral_Ioc_rpow' {e c d : ℝ} (he : e ≠ -1) (hc : 0 < c) (hcd : c ≤ d) :
    ∫⁻ x in Set.Ioc c d, ENNReal.ofReal (x ^ e) =
      ENNReal.ofReal ((d ^ (e + 1) - c ^ (e + 1)) / (e + 1)) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ e) (Set.Ioc c d) := by
    have : IntervalIntegrable (fun x : ℝ => x ^ e) volume c d := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.rpow_const continuousOn_id
      intro x hx
      left
      rw [Set.uIcc_of_le hcd] at hx
      simp only [id]; linarith [hx.1]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).1 this
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc c d)] fun x : ℝ => x ^ e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg (hc.trans hx.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hcd]
  congr 1
  apply integral_rpow
  right
  refine ⟨he, ?_⟩
  rw [Set.mem_uIcc]
  push Not
  exact ⟨fun h => absurd h (not_le.2 hc), fun h => absurd h (not_le.2 (hc.trans_le hcd))⟩

/-- The two-regime estimate for the radius integral: a bound `A x^{e₁}` on `(0, b]` and
`B x^{e₂}` on `(b, 1]` with `e₁ > -1 > e₂`, `0 < b ≤ 1`. -/
private lemma disk_x_integral_le {φ : ℝ → ℝ} {A B e₁ e₂ b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (he₁ : -1 < e₁) (he₂ : e₂ < -1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ x, 0 < x → x ≤ b → φ x ≤ A * x ^ e₁) (h₂ : ∀ x, b < x → φ x ≤ B * x ^ e₂) :
    ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (φ x) ≤
      ENNReal.ofReal (A * (b ^ (e₁ + 1) / (e₁ + 1)) + B * (b ^ (e₂ + 1) / (-(e₂ + 1)))) := by
  have hsub : Set.Ioc (0 : ℝ) (1 / 2) ⊆ Set.Ioc 0 b ∪ Set.Ioc b 1 := by
    intro x hx
    by_cases hxb : x ≤ b
    · exact Or.inl ⟨hx.1, hxb⟩
    · exact Or.inr ⟨not_le.1 hxb, by linarith [hx.2]⟩
  have i1 : ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (φ x) ≤
      ENNReal.ofReal A * ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (x ^ e₁) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioc
    intro x hx
    rw [← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (h₁ x hx.1 hx.2)
  have i2 : ∫⁻ x in Set.Ioc b 1, ENNReal.ofReal (φ x) ≤
      ENNReal.ofReal B * ∫⁻ x in Set.Ioc b 1, ENNReal.ofReal (x ^ e₂) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioc
    intro x hx
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (h₂ x hx.1)
  rw [disk_lintegral_Ioc_rpow he₁ hb, ← ENNReal.ofReal_mul hA] at i1
  rw [disk_lintegral_Ioc_rpow' he₂.ne hb hb1, ← ENNReal.ofReal_mul hB] at i2
  have hp1 : 0 ≤ b ^ (e₁ + 1) / (e₁ + 1) := div_nonneg (Real.rpow_nonneg hb.le _) (by linarith)
  have hp2 : 0 ≤ b ^ (e₂ + 1) / (-(e₂ + 1)) :=
    div_nonneg (Real.rpow_nonneg hb.le _) (by linarith)
  have hq : (1 ^ (e₂ + 1) - b ^ (e₂ + 1)) / (e₂ + 1) ≤ b ^ (e₂ + 1) / (-(e₂ + 1)) := by
    rw [Real.one_rpow, div_eq_mul_inv, div_eq_mul_inv, ← neg_inv]
    have : 0 < (e₂ + 1)⁻¹ * -1 := by
      have : (e₂ + 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
      linarith
    nlinarith [Real.rpow_nonneg hb.le (e₂ + 1), inv_lt_zero.2 (by linarith : e₂ + 1 < 0)]
  calc _ ≤ ∫⁻ x in Set.Ioc 0 b ∪ Set.Ioc b 1, ENNReal.ofReal (φ x) := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (φ x)) + ∫⁻ x in Set.Ioc b 1, ENNReal.ofReal (φ x) :=
        lintegral_union_le _ _ _
    _ ≤ _ := by
        have i2' : ∫⁻ x in Set.Ioc b 1, ENNReal.ofReal (φ x) ≤
            ENNReal.ofReal (B * (b ^ (e₂ + 1) / (-(e₂ + 1)))) :=
          i2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq hB))
        exact (add_le_add i1 i2').trans
          (le_of_eq (ENNReal.ofReal_add (mul_nonneg hA hp1) (mul_nonneg hB hp2)).symm)


/-- `q ↦ h_{z(q)}(r)` is measurable. -/
private lemma disk_measurable_h (r : ℂ) :
    Measurable fun q : ℝ × ℝ => transFun (diskPoint q) r := by
  unfold transFun diskPoint
  fun_prop

/-- Phase integral of `h` at fixed radius coordinate `x`. -/
private lemma disk_theta_h {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (transFun (diskPoint (x, θ)) r) =
      ENNReal.ofReal (∫ ψ in (-Real.pi)..Real.pi, disk_kernel ‖r‖ x ψ) := by
  simp_rw [disk_kernel_eq]
  exact disk_theta_lintegral (disk_kernel_continuous (norm_nonneg r) hr hx0 (by linarith))
    (disk_kernel_periodic _ _) (fun ψ => disk_kernel_nonneg (norm_nonneg r) hr hx0 (by linarith))
    (Complex.arg r)

/-- Phase integral of `h^{7/8}` at fixed radius coordinate `x`. -/
private lemma disk_theta_h7 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
        ENNReal.ofReal ((transFun (diskPoint (x, θ)) r) ^ (7 / 8 : ℝ)) =
      ENNReal.ofReal (∫ ψ in (-Real.pi)..Real.pi, (disk_kernel ‖r‖ x ψ) ^ (7 / 8 : ℝ)) := by
  simp_rw [disk_kernel_eq]
  have hc := disk_kernel_continuous (norm_nonneg r) hr hx0 (by linarith : x ≤ 1)
  refine disk_theta_lintegral (F := fun ψ => (disk_kernel ‖r‖ x ψ) ^ (7 / 8 : ℝ))
    (hc.rpow_const (fun _ => Or.inr (by norm_num))) ?_
    (fun ψ => Real.rpow_nonneg (disk_kernel_nonneg (norm_nonneg r) hr hx0 (by linarith)) _)
    (Complex.arg r)
  intro ψ
  simp only [disk_kernel_periodic ‖r‖ x ψ]


private lemma disk_rpow_succ {x : ℝ} (hx : 0 < x) (e : ℝ) : x ^ (e + 1) = x ^ e * x := by
  rw [Real.rpow_add hx, Real.rpow_one]

/-- Pointwise bound for the radius integrand of `h`. -/
private lemma disk_outer_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (transFun (diskPoint (x, θ)) r) ≤
      ENNReal.ofReal (40 * (1 - ‖r‖ ^ 2) * x ^ (-(3 : ℝ) / 4) / (x + (1 - ‖r‖ ^ 2))) := by
  rw [disk_theta_h hx0 hx1 hr, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 ≤ 1 - ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
  have hJ := disk_J_le (norm_nonneg r) hr hx0 hx1
  have hpi := Real.pi_pos
  have hx : x ^ (-(3 : ℝ) / 4) = x ^ (-(7 : ℝ) / 4) * x := by
    rw [show (-(3 : ℝ) / 4) = -(7 : ℝ) / 4 + 1 by norm_num, disk_rpow_succ hx0]
  calc x ^ (-(7 : ℝ) / 4) / (2 * Real.pi) * ∫ ψ in (-Real.pi)..Real.pi, disk_kernel ‖r‖ x ψ
      ≤ x ^ (-(7 : ℝ) / 4) / (2 * Real.pi) *
          (80 * Real.pi * (x * (1 - ‖r‖ ^ 2)) / (x + (1 - ‖r‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = _ := by
        rw [hx]
        field_simp
        ring

/-- Upper bound `∫ h dν ≤ C b^{1/4}`. -/
private lemma disk_integral_upper {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ∫⁻ q, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
      ENNReal.ofReal (214 * (1 - ‖r‖ ^ 2) ^ (1 / 4 : ℝ)) := by
  have hmeas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (transFun (diskPoint q) r) :=
    ENNReal.measurable_ofReal.comp (disk_measurable_h r)
  rw [disk_lintegral_eq hmeas]
  have hb0 : 0 ≤ 1 - ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
  have hb1 : 1 - ‖r‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg r]
  set b : ℝ := 1 - ‖r‖ ^ 2 with hb
  calc ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (transFun (diskPoint (x, θ)) r)
      ≤ ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (40 * b * x ^ (-(3 : ℝ) / 4) / (x + b)) :=
        setLIntegral_mono' measurableSet_Ioc (fun x hx => disk_outer_le hx.1 hx.2 hr)
    _ ≤ ENNReal.ofReal (214 * b ^ (1 / 4 : ℝ)) := by
        rcases hb0.eq_or_lt with h | h
        · have : ∀ x : ℝ, 40 * b * x ^ (-(3 : ℝ) / 4) / (x + b) = 0 := by
            intro x; rw [← h]; simp
          simp [this]
        · refine (disk_x_integral_le (φ := fun x => 40 * b * x ^ (-(3 : ℝ) / 4) / (x + b))
            (A := 40) (B := 40 * b) (e₁ := -(3 : ℝ) / 4) (e₂ := -(7 : ℝ) / 4) h hb1
            (by norm_num) (by norm_num) (by norm_num) (by positivity) ?_ ?_).trans ?_
          · intro x hx _
            have hp : 0 < x ^ (-(3 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          · intro x hx
            have hx0 : 0 < x := h.trans hx
            have hp : 0 < x ^ (-(7 : ℝ) / 4) := Real.rpow_pos_of_pos hx0 _
            have e : x ^ (-(3 : ℝ) / 4) = x ^ (-(7 : ℝ) / 4) * x := by
              rw [show (-(3 : ℝ) / 4) = -(7 : ℝ) / 4 + 1 by norm_num, disk_rpow_succ hx0]
            rw [div_le_iff₀ (by linarith), e]
            have : 0 ≤ 40 * b * x ^ (-(7 : ℝ) / 4) := by positivity
            nlinarith
          · apply ENNReal.ofReal_le_ofReal
            have e1 : (-(3 : ℝ) / 4 + 1) = 1 / 4 := by norm_num
            have e2 : (-(7 : ℝ) / 4 + 1) = -(3 : ℝ) / 4 := by norm_num
            rw [e1, e2]
            have e3 : b ^ (1 / 4 : ℝ) = b * b ^ (-(3 : ℝ) / 4) := by
              rw [show (1 / 4 : ℝ) = 1 + (-(3 : ℝ) / 4) by norm_num, Real.rpow_add h, Real.rpow_one]
            have : 0 ≤ b ^ (1 / 4 : ℝ) := Real.rpow_nonneg hb0 _
            have e4 : 40 * (b ^ (1 / 4 : ℝ) / (1 / 4)) +
                40 * b * (b ^ (-(3 : ℝ) / 4) / (-(-(3 : ℝ) / 4))) =
                640 / 3 * b ^ (1 / 4 : ℝ) := by
              rw [e3] at *
              field_simp
              ring
            rw [e4]
            nlinarith


/-- Lower bound `∫ h dν ≥ b^{1/4}/50`. -/
private lemma disk_integral_lower {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ENNReal.ofReal ((1 - ‖r‖ ^ 2) ^ (1 / 4 : ℝ) / 50) ≤
      ∫⁻ q, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure := by
  have hmeas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (transFun (diskPoint q) r) :=
    ENNReal.measurable_ofReal.comp (disk_measurable_h r)
  rw [disk_lintegral_eq hmeas]
  have hb0 : 0 ≤ 1 - ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
  have hb1 : 1 - ‖r‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg r]
  set b : ℝ := 1 - ‖r‖ ^ 2 with hb
  rcases hb0.eq_or_lt with h | h
  · rw [← h]; simp
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hsub : Set.Ioc (b / 4) (b / 2) ⊆ Set.Ioc (0 : ℝ) (1 / 2) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpt : ∀ x ∈ Set.Ioc (b / 4) (b / 2), ENNReal.ofReal (b ^ (-(3 : ℝ) / 4) / (3 * Real.pi)) ≤
      ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (transFun (diskPoint (x, θ)) r) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x ≤ 1 / 2 := by linarith [hx.2]
    rw [disk_theta_h hx0 hx1 hr, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hJ := disk_J_ge (norm_nonneg r) hr hx0 hx1
      (by linarith [hx.2, Real.two_le_pi] : x + (1 - ‖r‖ ^ 2) ≤ Real.pi)
    have e : x ^ (-(7 : ℝ) / 4) * x = x ^ (-(3 : ℝ) / 4) := by
      rw [← disk_rpow_succ hx0]; norm_num
    have hP : b ^ (-(3 : ℝ) / 4) ≤ x ^ (-(3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith [hx.2]) (by norm_num)
    have h23 : 2 / 3 ≤ b / (x + b) := by
      rw [le_div_iff₀ (by linarith)]; linarith [hx.2]
    have hPb : 0 ≤ b ^ (-(3 : ℝ) / 4) := Real.rpow_nonneg hb0 _
    calc b ^ (-(3 : ℝ) / 4) / (3 * Real.pi)
        = b ^ (-(3 : ℝ) / 4) * (2 / 3) / (2 * Real.pi) := by field_simp
      _ ≤ x ^ (-(3 : ℝ) / 4) * (b / (x + b)) / (2 * Real.pi) := by gcongr
      _ = x ^ (-(7 : ℝ) / 4) / (2 * Real.pi) * (x * b / (x + b)) := by
          rw [← e]; field_simp
      _ ≤ x ^ (-(7 : ℝ) / 4) / (2 * Real.pi) * ∫ ψ in (-Real.pi)..Real.pi, disk_kernel ‖r‖ x ψ := by
          gcongr
  calc ENNReal.ofReal (b ^ (1 / 4 : ℝ) / 50)
      ≤ ENNReal.ofReal (b ^ (-(3 : ℝ) / 4) / (3 * Real.pi)) * ENNReal.ofReal (b / 4) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have e3 : b ^ (1 / 4 : ℝ) = b * b ^ (-(3 : ℝ) / 4) := by
          rw [show (1 / 4 : ℝ) = 1 + (-(3 : ℝ) / 4) by norm_num, Real.rpow_add h, Real.rpow_one]
        have hPb : 0 ≤ b ^ (-(3 : ℝ) / 4) := Real.rpow_nonneg hb0 _
        rw [e3]
        have : b * b ^ (-(3 : ℝ) / 4) / 50 ≤ b ^ (-(3 : ℝ) / 4) / (3 * Real.pi) * (b / 4) := by
          rw [show b ^ (-(3 : ℝ) / 4) / (3 * Real.pi) * (b / 4) =
            (b * b ^ (-(3 : ℝ) / 4)) / (12 * Real.pi) by field_simp; norm_num]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith
        exact this
    _ = ∫⁻ x in Set.Ioc (b / 4) (b / 2), ENNReal.ofReal (b ^ (-(3 : ℝ) / 4) / (3 * Real.pi)) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        congr 2
        ring_nf
    _ ≤ ∫⁻ x in Set.Ioc (b / 4) (b / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
          ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (transFun (diskPoint (x, θ)) r) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ ≤ _ := lintegral_mono_set hsub


/-- Strip bound `∫_{x<t} h dν ≤ 160 t^{1/4}`. -/
private lemma disk_strip_aux {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ∫⁻ q in {q : ℝ × ℝ | q.1 < t}, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
      ENNReal.ofReal (160 * t ^ (1 / 4 : ℝ)) := by
  have hmeas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (transFun (diskPoint q) r) :=
    ENNReal.measurable_ofReal.comp (disk_measurable_h r)
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < t} := measurableSet_lt measurable_fst measurable_const
  rw [← lintegral_indicator hS, disk_lintegral_eq (hmeas.indicator hS)]
  have hb0 : 0 ≤ 1 - ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
  calc ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
          ({q : ℝ × ℝ | q.1 < t}.indicator
            (fun q => ENNReal.ofReal (transFun (diskPoint q) r))) (x, θ)
      ≤ ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2),
          (Set.Iio t).indicator (fun x : ℝ => ENNReal.ofReal (40 * x ^ (-(3 : ℝ) / 4))) x := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        by_cases hxt : x < t
        · have e : ∀ θ : ℝ, ({q : ℝ × ℝ | q.1 < t}.indicator
              (fun q => ENNReal.ofReal (transFun (diskPoint q) r))) (x, θ) =
              ENNReal.ofReal (transFun (diskPoint (x, θ)) r) :=
            fun θ => Set.indicator_of_mem (show (x, θ) ∈ {q : ℝ × ℝ | q.1 < t} from hxt) _
          simp_rw [e]
          rw [Set.indicator_of_mem (show x ∈ Set.Iio t from hxt)]
          refine (disk_outer_le hx.1 hx.2 hr).trans (ENNReal.ofReal_le_ofReal ?_)
          have hp : 0 < x ^ (-(3 : ℝ) / 4) := Real.rpow_pos_of_pos hx.1 _
          rw [div_le_iff₀ (by linarith [hx.1])]
          nlinarith [mul_pos hx.1 hp]
        · have e : ∀ θ : ℝ, ({q : ℝ × ℝ | q.1 < t}.indicator
              (fun q => ENNReal.ofReal (transFun (diskPoint q) r))) (x, θ) = 0 :=
            fun θ => Set.indicator_of_notMem (show (x, θ) ∉ {q : ℝ × ℝ | q.1 < t} from hxt) _
          simp [e]
    _ = ∫⁻ x in Set.Iio t, ENNReal.ofReal (40 * x ^ (-(3 : ℝ) / 4))
          ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))) := by
        rw [lintegral_indicator measurableSet_Iio]
    _ ≤ ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (40 * x ^ (-(3 : ℝ) / 4)) := by
        rw [Measure.restrict_restrict measurableSet_Iio]
        apply lintegral_mono_set
        intro x hx
        exact ⟨hx.2.1, hx.1.le⟩
    _ = ENNReal.ofReal (160 * t ^ (1 / 4 : ℝ)) := by
        have h40 : ∀ x : ℝ, 0 ≤ x ^ (-(3 : ℝ) / 4) → ENNReal.ofReal (40 * x ^ (-(3 : ℝ) / 4)) =
            ENNReal.ofReal 40 * ENNReal.ofReal (x ^ (-(3 : ℝ) / 4)) := fun x hx =>
          ENNReal.ofReal_mul (by norm_num)
        have : ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (40 * x ^ (-(3 : ℝ) / 4)) =
            ∫⁻ x in Set.Ioc (0 : ℝ) t, ENNReal.ofReal 40 * ENNReal.ofReal (x ^ (-(3 : ℝ) / 4)) :=
          lintegral_congr (fun x => ENNReal.ofReal_mul (by norm_num))
        rw [this, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          disk_lintegral_Ioc_rpow (by norm_num) ht0, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [show (-(3 : ℝ) / 4 + 1) = 1 / 4 by norm_num]
        ring

/-- Small-value bound `∫_{h ≤ θ} h dν ≤ 1000 θ^{1/8} b^{1/4}`. -/
private lemma disk_small_aux {θ₀ : ℝ} (hθ : 0 < θ₀) {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ∫⁻ q in {q : ℝ × ℝ | transFun (diskPoint q) r ≤ θ₀},
        ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
      ENNReal.ofReal (1000 * θ₀ ^ (1 / 8 : ℝ) * (1 - ‖r‖ ^ 2) ^ (1 / 4 : ℝ)) := by
  have hmeas : Measurable fun q : ℝ × ℝ => transFun (diskPoint q) r := disk_measurable_h r
  have hS : MeasurableSet {q : ℝ × ℝ | transFun (diskPoint q) r ≤ θ₀} :=
    measurableSet_le hmeas measurable_const
  set g : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (θ₀ ^ (1 / 8 : ℝ) * (transFun (diskPoint q) r) ^ (7 / 8 : ℝ)) with hg
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (hmeas.pow_const _))
  have hstep : ∫⁻ q in {q : ℝ × ℝ | transFun (diskPoint q) r ≤ θ₀},
        ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤ ∫⁻ q, g q ∂diskMeasure := by
    refine (setLIntegral_mono' hS ?_).trans (setLIntegral_le_lintegral _ _)
    intro q hq
    have hq' : transFun (diskPoint q) r ≤ θ₀ := hq
    rcases le_or_gt (transFun (diskPoint q) r) 0 with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
    · apply ENNReal.ofReal_le_ofReal
      have e : transFun (diskPoint q) r =
          (transFun (diskPoint q) r) ^ (1 / 8 : ℝ) * (transFun (diskPoint q) r) ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add h0]; norm_num
      conv_lhs => rw [e]
      have : (transFun (diskPoint q) r) ^ (1 / 8 : ℝ) ≤ θ₀ ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow h0.le hq' (by norm_num)
      have h7 : 0 ≤ (transFun (diskPoint q) r) ^ (7 / 8 : ℝ) := Real.rpow_nonneg h0.le _
      gcongr
  refine hstep.trans ?_
  rw [disk_lintegral_eq hgm]
  have hb0 : 0 ≤ 1 - ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
  have hb1 : 1 - ‖r‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg r]
  set b : ℝ := 1 - ‖r‖ ^ 2 with hb
  set θ' : ℝ := θ₀ ^ (1 / 8 : ℝ) with hθ'
  have hθ'0 : 0 < θ' := Real.rpow_pos_of_pos hθ _
  have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, g (x, θ) ≤
      ENNReal.ofReal (94 * θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) *
        (x + b) ^ (-(3 : ℝ) / 4))) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 / 2 := hx.2
    have hin : ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, g (x, θ) =
        ENNReal.ofReal θ' * ENNReal.ofReal
          (∫ ψ in (-Real.pi)..Real.pi, (disk_kernel ‖r‖ x ψ) ^ (7 / 8 : ℝ)) := by
      rw [← disk_theta_h7 hx0 hx1 hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun θ => ?_
      simp only [hg]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hθ.le _)]
    rw [hin, ← ENNReal.ofReal_mul hθ'0.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hJ := disk_J7_le (norm_nonneg r) hr hx0 hx1
    have ha : 0 < x + b := by linarith
    have e1 : (80 * (x * b)) ^ (7 / 8 : ℝ) =
        80 ^ (7 / 8 : ℝ) * (x ^ (7 / 8 : ℝ) * b ^ (7 / 8 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hx0.le hb0]
    have e2 : x ^ (-(7 : ℝ) / 4) * x ^ (7 / 8 : ℝ) = x ^ (-(7 : ℝ) / 8) := by
      rw [← Real.rpow_add hx0]; norm_num
    have h80 : (80 : ℝ) ^ (7 / 8 : ℝ) ≤ 80 := by
      calc (80 : ℝ) ^ (7 / 8 : ℝ) ≤ 80 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 80 := Real.rpow_one _
    have h80' : 0 ≤ (80 : ℝ) ^ (7 / 8 : ℝ) := by positivity
    have hpi := Real.two_le_pi
    have hP : 0 ≤ θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * (x + b) ^ (-(3 : ℝ) / 4)) := by
      positivity
    calc x ^ (-(7 : ℝ) / 4) / (2 * Real.pi) * (θ' * ∫ ψ in (-Real.pi)..Real.pi,
          (disk_kernel ‖r‖ x ψ) ^ (7 / 8 : ℝ))
        ≤ x ^ (-(7 : ℝ) / 4) / (2 * Real.pi) * (θ' * ((80 * (x * b)) ^ (7 / 8 : ℝ) *
            (14 / 3 * (x + b) ^ (-(3 : ℝ) / 4)))) := by gcongr
      _ = (80 ^ (7 / 8 : ℝ) * (14 / 3) / (2 * Real.pi)) *
            (θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * (x + b) ^ (-(3 : ℝ) / 4))) := by
          rw [e1, ← e2]
          field_simp
      _ ≤ 94 * (θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * (x + b) ^ (-(3 : ℝ) / 4))) := by
          apply mul_le_mul_of_nonneg_right _ hP
          rw [div_le_iff₀ (by positivity)]
          nlinarith
      _ = _ := by ring
  refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
  rcases hb0.eq_or_lt with h | h
  · have : ∀ x : ℝ,
        94 * θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * (x + b) ^ (-(3 : ℝ) / 4)) = 0 := by
      intro x; rw [← h]; simp
    simp [this]
  · refine (disk_x_integral_le (φ := fun x => 94 * θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) *
        (x + b) ^ (-(3 : ℝ) / 4))) (A := 94 * θ' * b ^ (1 / 8 : ℝ)) (B := 94 * θ' * b ^ (7 / 8 : ℝ))
        (e₁ := -(7 : ℝ) / 8) (e₂ := -(13 : ℝ) / 8) h hb1 (by norm_num) (by norm_num)
        (by positivity) (by positivity) ?_ ?_).trans ?_
    · intro x hx hxb
      have h1 : (x + b) ^ (-(3 : ℝ) / 4) ≤ b ^ (-(3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos h (by linarith) (by norm_num)
      have e : b ^ (7 / 8 : ℝ) * b ^ (-(3 : ℝ) / 4) = b ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add h]; norm_num
      have hx' : 0 ≤ x ^ (-(7 : ℝ) / 8) := Real.rpow_nonneg hx.le _
      have hb' : 0 ≤ b ^ (7 / 8 : ℝ) := Real.rpow_nonneg hb0 _
      calc 94 * θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * (x + b) ^ (-(3 : ℝ) / 4))
          ≤ 94 * θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * b ^ (-(3 : ℝ) / 4)) := by gcongr
        _ = 94 * θ' * (b ^ (7 / 8 : ℝ) * b ^ (-(3 : ℝ) / 4)) * x ^ (-(7 : ℝ) / 8) := by ring
        _ = _ := by rw [e]
    · intro x hx
      have hx0 : 0 < x := h.trans hx
      have h1 : (x + b) ^ (-(3 : ℝ) / 4) ≤ x ^ (-(3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
      have e : x ^ (-(7 : ℝ) / 8) * x ^ (-(3 : ℝ) / 4) = x ^ (-(13 : ℝ) / 8) := by
        rw [← Real.rpow_add hx0]; norm_num
      have hx' : 0 ≤ x ^ (-(7 : ℝ) / 8) := Real.rpow_nonneg hx0.le _
      have hb' : 0 ≤ b ^ (7 / 8 : ℝ) := Real.rpow_nonneg hb0 _
      calc 94 * θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * (x + b) ^ (-(3 : ℝ) / 4))
          ≤ 94 * θ' * (b ^ (7 / 8 : ℝ) * x ^ (-(7 : ℝ) / 8) * x ^ (-(3 : ℝ) / 4)) := by gcongr
        _ = 94 * θ' * b ^ (7 / 8 : ℝ) * (x ^ (-(7 : ℝ) / 8) * x ^ (-(3 : ℝ) / 4)) := by ring
        _ = _ := by rw [e]
    · apply ENNReal.ofReal_le_ofReal
      have e1 : (-(7 : ℝ) / 8 + 1) = 1 / 8 := by norm_num
      have e2 : (-(13 : ℝ) / 8 + 1) = -(5 : ℝ) / 8 := by norm_num
      rw [e1, e2]
      have hb8 : b ^ (1 / 8 : ℝ) * b ^ (1 / 8 : ℝ) = b ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add h]; norm_num
      have hb58 : b ^ (7 / 8 : ℝ) * b ^ (-(5 : ℝ) / 8) = b ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add h]; norm_num
      have hq : 0 ≤ b ^ (1 / 4 : ℝ) := Real.rpow_nonneg hb0 _
      have e4 : 94 * θ' * b ^ (1 / 8 : ℝ) * (b ^ (1 / 8 : ℝ) / (1 / 8)) +
          94 * θ' * b ^ (7 / 8 : ℝ) * (b ^ (-(5 : ℝ) / 8) / (-(-(5 : ℝ) / 8))) =
          (94 * 8 + 94 * 8 / 5) * (θ' * b ^ (1 / 4 : ℝ)) := by
        have : 94 * θ' * b ^ (1 / 8 : ℝ) * (b ^ (1 / 8 : ℝ) / (1 / 8)) =
            94 * 8 * θ' * (b ^ (1 / 8 : ℝ) * b ^ (1 / 8 : ℝ)) := by field_simp
        have h2 : 94 * θ' * b ^ (7 / 8 : ℝ) * (b ^ (-(5 : ℝ) / 8) / (-(-(5 : ℝ) / 8))) =
            94 * 8 / 5 * θ' * (b ^ (7 / 8 : ℝ) * b ^ (-(5 : ℝ) / 8)) := by field_simp
        rw [this, h2, hb8, hb58]; ring
      rw [e4]
      have : 0 ≤ θ' * b ^ (1 / 4 : ℝ) := by positivity
      nlinarith


/-- The mass of the strip `t ≤ x`, `ν{t ≤ x} ≤ (4/3) t^{-3/4}`. -/
private lemma disk_strip_mass {t : ℝ} (ht : 0 < t) :
    diskMeasure {q : ℝ × ℝ | t ≤ q.1} ≤ ENNReal.ofReal (4 / 3 * t ^ (-(3 : ℝ) / 4)) := by
  have hS : MeasurableSet {q : ℝ × ℝ | t ≤ q.1} := measurableSet_le measurable_const measurable_fst
  have h1 : diskMeasure {q : ℝ × ℝ | t ≤ q.1} =
      ∫⁻ q, ({q : ℝ × ℝ | t ≤ q.1}.indicator (fun _ => (1 : ℝ≥0∞))) q ∂diskMeasure := by
    rw [lintegral_indicator_const hS, one_mul]
  rw [h1, disk_lintegral_eq (measurable_const.indicator hS)]
  have hvol : volume (Set.Ioc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Ioc]; congr 1; ring
  calc ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4) / (2 * Real.pi)) *
        ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
          ({q : ℝ × ℝ | t ≤ q.1}.indicator (fun _ => (1 : ℝ≥0∞))) (x, θ)
      ≤ ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2),
          (Set.Ici t).indicator (fun x : ℝ => ENNReal.ofReal (x ^ (-(7 : ℝ) / 4))) x := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        by_cases hxt : t ≤ x
        · have e : ∀ θ : ℝ, ({q : ℝ × ℝ | t ≤ q.1}.indicator (fun _ => (1 : ℝ≥0∞))) (x, θ) = 1 :=
            fun θ => Set.indicator_of_mem (show (x, θ) ∈ {q : ℝ × ℝ | t ≤ q.1} from hxt) _
          simp_rw [e]
          rw [Set.indicator_of_mem (show x ∈ Set.Ici t from hxt), lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvol, one_mul,
            ← ENNReal.ofReal_mul (by
              have := hx.1; positivity)]
          apply le_of_eq
          congr 1
          field_simp
        · have e : ∀ θ : ℝ, ({q : ℝ × ℝ | t ≤ q.1}.indicator (fun _ => (1 : ℝ≥0∞))) (x, θ) = 0 :=
            fun θ => Set.indicator_of_notMem (show (x, θ) ∉ {q : ℝ × ℝ | t ≤ q.1} from hxt) _
          simp [e]
    _ = ∫⁻ x in Set.Ici t, ENNReal.ofReal (x ^ (-(7 : ℝ) / 4))
          ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))) := by
        rw [lintegral_indicator measurableSet_Ici]
    _ ≤ ENNReal.ofReal (4 / 3 * t ^ (-(3 : ℝ) / 4)) := by
        rw [Measure.restrict_restrict measurableSet_Ici]
        by_cases ht1 : t ≤ 1 / 2
        · calc ∫⁻ x in Set.Ici t ∩ Set.Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4))
              ≤ ∫⁻ x in Set.Icc t (1 / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4)) := by
                apply lintegral_mono_set
                intro x hx
                exact ⟨hx.1, hx.2.2⟩
            _ = ∫⁻ x in Set.Ioc t (1 / 2), ENNReal.ofReal (x ^ (-(7 : ℝ) / 4)) :=
                (setLIntegral_congr Ioc_ae_eq_Icc).symm
            _ = ENNReal.ofReal (((1 / 2 : ℝ) ^ (-(7 : ℝ) / 4 + 1) - t ^ (-(7 : ℝ) / 4 + 1)) /
                  (-(7 : ℝ) / 4 + 1)) :=
                disk_lintegral_Ioc_rpow' (by norm_num) ht ht1
            _ ≤ _ := by
                apply ENNReal.ofReal_le_ofReal
                rw [show (-(7 : ℝ) / 4 + 1) = -(3 : ℝ) / 4 by norm_num]
                have : 0 ≤ ((1 / 2 : ℝ) ^ (-(3 : ℝ) / 4)) := by positivity
                have e : ((1 / 2 : ℝ) ^ (-(3 : ℝ) / 4) - t ^ (-(3 : ℝ) / 4)) / (-(3 : ℝ) / 4) =
                    4 / 3 * (t ^ (-(3 : ℝ) / 4) - (1 / 2 : ℝ) ^ (-(3 : ℝ) / 4)) := by
                  field_simp
                  ring
                rw [e]
                linarith
        · have : Set.Ici t ∩ Set.Ioc (0 : ℝ) (1 / 2) = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro h1 _ h3
            linarith [not_le.1 ht1]
          rw [this]
          simp


/-- (46.14), first line, left: `c b^p ≤ ∫ h_z(r) dν ≤ C b^p`, `b = 1 - |r|²`. -/
theorem disk_integral_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℂ, ‖r‖ ≤ 1 →
      ENNReal.ofReal (c * (1 - Complex.normSq r) ^ (1 / 4 : ℝ)) ≤
          ∫⁻ q, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ∧
        ∫⁻ q, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
          ENNReal.ofReal (C * (1 - Complex.normSq r) ^ (1 / 4 : ℝ)) := by
  refine ⟨1 / 50, 214, by norm_num, by norm_num, fun r hr => ?_⟩
  rw [Complex.normSq_eq_norm_sq]
  refine ⟨?_, disk_integral_upper hr⟩
  calc ENNReal.ofReal (1 / 50 * (1 - ‖r‖ ^ 2) ^ (1 / 4 : ℝ))
      = ENNReal.ofReal ((1 - ‖r‖ ^ 2) ^ (1 / 4 : ℝ) / 50) := by congr 1; ring
    _ ≤ _ := disk_integral_lower hr

/-- (46.14), first line, right: the strip `x < t` carries at most `C t^p`. -/
theorem disk_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ r : ℂ, ‖r‖ ≤ 1 →
      ∫⁻ q in {q : ℝ × ℝ | q.1 < t}, ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
        ENNReal.ofReal (C * t ^ (1 / 4 : ℝ)) :=
  ⟨160, by norm_num, fun _ ht0 ht1 _ hr => disk_strip_aux ht0 ht1 hr⟩

/-- (46.14), second line, with the explicit rate `a(θ) = C θ^{1/8}`. -/
theorem disk_small_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → ∀ r : ℂ, ‖r‖ ≤ 1 →
      ∫⁻ q in {q : ℝ × ℝ | transFun (diskPoint q) r ≤ θ},
          ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
        ENNReal.ofReal (C * θ ^ (1 / 8 : ℝ) * (1 - Complex.normSq r) ^ (1 / 4 : ℝ)) := by
  refine ⟨1000, by norm_num, fun θ hθ r hr => ?_⟩
  rw [Complex.normSq_eq_norm_sq]
  exact disk_small_aux hθ hr

/-- (46.14), second line, in the paper's form: `a(θ) → 0` as `θ ↓ 0`. -/
theorem disk_small_bound_paper :
    ∃ a : ℝ → ℝ, Tendsto a (𝓝[>] 0) (𝓝 0) ∧ ∀ θ : ℝ, 0 < θ → ∀ r : ℂ, ‖r‖ ≤ 1 →
      ∫⁻ q in {q : ℝ × ℝ | transFun (diskPoint q) r ≤ θ},
          ENNReal.ofReal (transFun (diskPoint q) r) ∂diskMeasure ≤
        ENNReal.ofReal (a θ * (1 - Complex.normSq r) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := disk_small_bound
  refine ⟨fun θ => C * θ ^ (1 / 8 : ℝ), ?_, fun θ hθ r hr => hC θ hθ r hr⟩
  have hcont : Continuous fun θ : ℝ => C * θ ^ (1 / 8 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h0 : C * (0 : ℝ) ^ (1 / 8 : ℝ) = 0 := by
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have := hcont.tendsto 0
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The mass of the strip `t ≤ x ≤ 1/2` used after (46.14):
`ν{t ≤ x} ≤ (4/3) t^{-3/4}`. -/
theorem diskMeasure_strip_le {t : ℝ} (ht : 0 < t) :
    diskMeasure {q : ℝ × ℝ | t ≤ q.1} ≤ ENNReal.ofReal (4 / 3 * t ^ (-(3 : ℝ) / 4)) :=
  disk_strip_mass ht

end Anderson2D.Transmission
