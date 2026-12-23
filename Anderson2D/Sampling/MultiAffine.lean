module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Six Gaussian variables in a multiaffine polynomial, §39.3.2

The inverse moment (39.11) of a complex polynomial in six real Gaussian variables, affine in
each variable, truncated at height `H` and weighted by `(1 + ‖ξ‖)^9`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

/-! ### Elementary bounds -/

/-- `t ↦ t ^ (-θ)` is antitone on `ℝ≥0∞` for `θ ≥ 0`. -/
private theorem multiAffine_rpow_neg_anti {θ : ℝ} (hθ : 0 ≤ θ) {a b : ℝ≥0∞} (h : a ≤ b) :
    b ^ (-θ) ≤ a ^ (-θ) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hθ)

/-- A positive lower bound `c ≤ ‖z‖` gives `‖z‖ₑ ^ (-θ) ≤ c ^ (-θ)`. -/
private theorem multiAffine_enorm_rpow_le {θ : ℝ} (hθ : 0 ≤ θ) {z : ℂ} {c : ℝ} (hc : 0 < c)
    (h : c ≤ ‖z‖) : ‖z‖ₑ ^ (-θ) ≤ ENNReal.ofReal (c ^ (-θ)) := by
  rw [← ENNReal.ofReal_rpow_of_pos hc, ← ofReal_norm]
  exact multiAffine_rpow_neg_anti hθ (ENNReal.ofReal_le_ofReal h)

/-- The truncation step of §39.3.2: `min(H, t⁻¹) ≤ e t^{-θ}` with `θ = 1 - (1 + log H)⁻¹`. -/
private theorem multiAffine_trunc {H t : ℝ} (hH : 2 ≤ H) (ht : 0 < t) :
    min H t⁻¹ ≤ Real.exp 1 * t ^ (-(1 - (1 + Real.log H)⁻¹)) := by
  have hL : 0 < Real.log H := Real.log_pos (by linarith)
  set s := (1 + Real.log H)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set m := min H t⁻¹
  have hm : 0 < m := lt_min (by linarith) (inv_pos.2 ht)
  have h1 : m = m ^ s * m ^ (1 - s) := by
    rw [← Real.rpow_add hm]; simp
  have h2 : m ^ s ≤ H ^ s := Real.rpow_le_rpow hm.le (min_le_left _ _) hs0.le
  have h3 : m ^ (1 - s) ≤ t⁻¹ ^ (1 - s) :=
    Real.rpow_le_rpow hm.le (min_le_right _ _) (by linarith)
  have h4 : H ^ s ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.2
    rw [hs, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h5 : t⁻¹ ^ (1 - s) = t ^ (-(1 - s)) := by
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  calc m = m ^ s * m ^ (1 - s) := h1
    _ ≤ H ^ s * t⁻¹ ^ (1 - s) := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ ≤ Real.exp 1 * t ^ (-(1 - s)) := by
      rw [h5]; exact mul_le_mul_of_nonneg_right h4 (by positivity)

/-- `(1 + |x|)^12 e^{-x²/2}` is bounded. -/
private theorem multiAffine_weight12 (x : ℝ) :
    (1 + |x|) ^ 12 * Real.exp (-x ^ 2 / 2) ≤ 2 ^ 12 * 46081 := by
  set t := |x| with htdef
  have ht : 0 ≤ t := abs_nonneg x
  have hx2 : x ^ 2 = t ^ 2 := (sq_abs x).symm
  have he : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
  have he1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have hpoly : (1 + t) ^ 12 ≤ 2 ^ 12 * (1 + t ^ 12) := by
    rcases le_total t 1 with h | h
    · have : (1 + t) ^ 12 ≤ 2 ^ 12 := pow_le_pow_left₀ (by linarith) (by linarith) 12
      nlinarith [pow_nonneg ht 12]
    · have : (1 + t) ^ 12 ≤ (2 * t) ^ 12 := pow_le_pow_left₀ (by linarith) (by linarith) 12
      rw [mul_pow] at this
      nlinarith
  have hmom : t ^ 12 * Real.exp (-x ^ 2 / 2) ≤ 46080 := by
    have h1 := Real.pow_div_factorial_le_exp (x := t ^ 2 / 2) (by positivity) 6
    have h2 : Real.exp (t ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, hx2, show t ^ 2 / 2 + -t ^ 2 / 2 = (0 : ℝ) by ring, Real.exp_zero]
    have h3 : (t ^ 2 / 2) ^ 6 / (Nat.factorial 6 : ℝ) = t ^ 12 / 46080 := by
      norm_num [Nat.factorial]; ring
    rw [h3, div_le_iff₀ (by norm_num)] at h1
    calc t ^ 12 * Real.exp (-x ^ 2 / 2)
        ≤ Real.exp (t ^ 2 / 2) * 46080 * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right h1 he.le
      _ = 46080 := by rw [mul_comm (Real.exp _) 46080, mul_assoc, h2, mul_one]
  calc (1 + t) ^ 12 * Real.exp (-x ^ 2 / 2)
      ≤ 2 ^ 12 * (1 + t ^ 12) * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hpoly he.le
    _ = 2 ^ 12 * (Real.exp (-x ^ 2 / 2) + t ^ 12 * Real.exp (-x ^ 2 / 2)) := by ring
    _ ≤ 2 ^ 12 * (1 + 46080) := mul_le_mul_of_nonneg_left (add_le_add he1 hmom) (by norm_num)
    _ = 2 ^ 12 * 46081 := by norm_num

/-- `(1 + |x|)^10 e^{-x²/2}` is bounded. -/
private theorem multiAffine_u_le (x : ℝ) :
    (1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2) ≤ 2 ^ 12 * 46081 := by
  have h := multiAffine_weight12 x
  have : (1 + |x|) ^ 10 ≤ (1 + |x|) ^ 12 :=
    pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num)
  nlinarith [Real.exp_pos (-x ^ 2 / 2)]

/-- `(1 + |x|)^10 e^{-x²/2} ≤ B (1 + x²)⁻¹`. -/
private theorem multiAffine_u_le_inv (x : ℝ) :
    (1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2) ≤ 2 ^ 12 * 46081 * (1 + x ^ 2)⁻¹ := by
  have h := multiAffine_weight12 x
  have h1 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  rw [le_mul_inv_iff₀ (by positivity)]
  calc (1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2) * (1 + x ^ 2)
      ≤ (1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2) * (1 + |x|) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + |x|) ^ 12 * Real.exp (-x ^ 2 / 2) := by ring
    _ ≤ _ := h

/-- `∫ (1 + |x|)^10 e^{-x²/2} dx ≤ π B`. -/
private theorem multiAffine_lintegral_u :
    ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2)) ≤
      ENNReal.ofReal (2 ^ 12 * 46081 * Real.pi) := by
  calc ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2))
      ≤ ∫⁻ x, ENNReal.ofReal (2 ^ 12 * 46081 * (1 + x ^ 2)⁻¹) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (multiAffine_u_le_inv x)
    _ = ENNReal.ofReal (∫ x, 2 ^ 12 * 46081 * (1 + x ^ 2)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul _)
          (ae_of_all _ fun x => by positivity)).symm
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- `∫_{|y| ≤ 1} |y|^{-θ} dy ≤ 2 / (1 - θ)`. -/
private theorem multiAffine_lintegral_sing {θ : ℝ} (hθ1 : θ < 1) :
    ∫⁻ y, Set.indicator {y : ℝ | |y| ≤ 1} (fun y => ENNReal.ofReal |y| ^ (-θ)) y ≤
      ENNReal.ofReal (2 * (1 - θ)⁻¹) := by
  set h : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioc 0 1) (fun y => ENNReal.ofReal (y ^ (-θ))) with hh
  have hmeas : Measurable h :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioc
  have hint : ∫⁻ y, h y = ENNReal.ofReal ((1 - θ)⁻¹) := by
    rw [hh, lintegral_indicator measurableSet_Ioc]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
      rw [Real.zero_rpow (by linarith), Real.one_rpow, show -θ + 1 = 1 - θ by ring]
      simp
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact Real.rpow_nonneg hy.1.le _
  have hae : ∀ᵐ y ∂(volume : Measure ℝ),
      Set.indicator {y : ℝ | |y| ≤ 1} (fun y => ENNReal.ofReal |y| ^ (-θ)) y ≤ h y + h (-y) := by
    have h0 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with y hy
    by_cases hy1 : |y| ≤ 1
    · rw [Set.indicator_of_mem (show y ∈ {y : ℝ | |y| ≤ 1} from hy1)]
      rcases lt_or_gt_of_ne hy with hneg | hpos
      · have hm : -y ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨by linarith, by rw [abs_of_neg hneg] at hy1; exact hy1⟩
        rw [hh, Set.indicator_of_mem hm, abs_of_neg hneg,
          ENNReal.ofReal_rpow_of_pos (by linarith)]
        exact le_add_self
      · have hm : y ∈ Set.Ioc (0 : ℝ) 1 := ⟨hpos, by rw [abs_of_pos hpos] at hy1; exact hy1⟩
        rw [hh, Set.indicator_of_mem hm, abs_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos]
        exact le_self_add
    · rw [Set.indicator_of_notMem (show y ∉ {y : ℝ | |y| ≤ 1} from hy1)]
      exact bot_le
  calc _ ≤ ∫⁻ y, (h y + h (-y)) := lintegral_mono_ae hae
    _ = (∫⁻ y, h y) + ∫⁻ y, h (-y) := lintegral_add_left hmeas _
    _ = ENNReal.ofReal ((1 - θ)⁻¹) + ENNReal.ofReal ((1 - θ)⁻¹) := by
      rw [lintegral_neg_eq_self h, hint]
    _ = ENNReal.ofReal (2 * (1 - θ)⁻¹) := by
      rw [← ENNReal.ofReal_add (by have : 0 < 1 - θ := by linarith
                                   positivity) (by have : 0 < 1 - θ := by linarith
                                                   positivity)]
      ring_nf

/-- `∫ u(x) |x - x₀|^{-θ} dx ≤ 2 B / (1 - θ) + ∫ u` for `0 ≤ u ≤ B`. -/
private theorem multiAffine_lintegral_J {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {u : ℝ → ℝ}
    {B : ℝ} (hu : ∀ x, u x ≤ B) (x₀ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (u x) * ENNReal.ofReal |x - x₀| ^ (-θ) ≤
      ENNReal.ofReal B * ENNReal.ofReal (2 * (1 - θ)⁻¹) + ∫⁻ x, ENNReal.ofReal (u x) := by
  set g : ℝ → ℝ≥0∞ := Set.indicator {y : ℝ | |y| ≤ 1} (fun y => ENNReal.ofReal |y| ^ (-θ))
    with hg
  have hgm : Measurable g :=
    ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const _).indicator
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hpt : ∀ x, ENNReal.ofReal (u x) * ENNReal.ofReal |x - x₀| ^ (-θ) ≤
      ENNReal.ofReal B * g (x - x₀) + ENNReal.ofReal (u x) := by
    intro x
    by_cases hd : |x - x₀| ≤ 1
    · rw [hg, Set.indicator_of_mem (show x - x₀ ∈ {y : ℝ | |y| ≤ 1} from hd)]
      calc ENNReal.ofReal (u x) * ENNReal.ofReal |x - x₀| ^ (-θ)
          ≤ ENNReal.ofReal B * ENNReal.ofReal |x - x₀| ^ (-θ) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (hu x)) _
        _ ≤ _ := le_self_add
    · have h1 : ENNReal.ofReal |x - x₀| ^ (-θ) ≤ 1 :=
        ENNReal.rpow_le_one_of_one_le_of_neg
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
          (by linarith)
      calc ENNReal.ofReal (u x) * ENNReal.ofReal |x - x₀| ^ (-θ)
          ≤ ENNReal.ofReal (u x) * 1 := mul_le_mul_right h1 _
        _ ≤ _ := by rw [mul_one]; exact le_add_self
  have hgm' : Measurable fun x => ENNReal.ofReal B * g (x - x₀) :=
    (hgm.comp (measurable_id.sub_const _)).const_mul _
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal B * g (x - x₀) + ENNReal.ofReal (u x)) := lintegral_mono hpt
    _ = ENNReal.ofReal B * (∫⁻ x, g (x - x₀)) + ∫⁻ x, ENNReal.ofReal (u x) := by
      rw [lintegral_add_left hgm', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      rw [lintegral_sub_right_eq_self g x₀]
      gcongr
      exact multiAffine_lintegral_sing hθ1

/-- The pointwise bound behind the one-variable estimate of §39.3.2 [step:SS2]: with
`m = max(|α|, |β|) > 0` and `x₀ = Re(-α/β)`,
`w(x) |α + βx|^{-θ} ≤ 2 m^{-θ} (u(x) + u(x) |x - x₀|^{-θ})`, where
`w(x) = (1 + |x|)^9 e^{-x²/2}` and `u(x) = (1 + |x|)^10 e^{-x²/2}`. -/
private theorem multiAffine_pointwise {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (α β : ℂ)
    (hm : 0 < max ‖α‖ ‖β‖) (x : ℝ) :
    ENNReal.ofReal ((1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2)) * ‖α + β * x‖ₑ ^ (-θ) ≤
      ENNReal.ofReal (2 * max ‖α‖ ‖β‖ ^ (-θ)) *
        (ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2)) +
          ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2)) *
            ENNReal.ofReal |x - (-α / β).re| ^ (-θ)) := by
  set a := ‖α‖ with ha
  set b := ‖β‖ with hb
  set m := max a b with hmdef
  set w := (1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2) with hw
  set u := (1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2) with hu
  set d := |x - (-α / β).re| with hd
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hex : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
  have hw0 : 0 ≤ w := by positivity
  have hu0 : 0 < u := by positivity
  have hwu : w ≤ u := by
    rw [hw, hu, pow_succ]
    have : (1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2) * 1 ≤
        (1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2) * (1 + |x|) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hxwu : |x| * w ≤ u := by
    rw [hw, hu, pow_succ]
    have : |x| * ((1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2)) ≤
        (1 + |x|) * ((1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have hmθ : 0 < m ^ (-θ) := Real.rpow_pos_of_pos hm _
  have hhalf : ∀ c y : ℝ, 0 < c → c / 2 ≤ y → y ^ (-θ) ≤ 2 * c ^ (-θ) := by
    intro c y hc hcb
    have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1.le
    calc y ^ (-θ) ≤ (c / 2) ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hcb (by linarith)
      _ = c ^ (-θ) * 2 ^ θ := by
          rw [Real.div_rpow hc.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul]
      _ ≤ 2 * c ^ (-θ) := by nlinarith [Real.rpow_pos_of_pos hc (-θ)]
  -- the two ways to conclude
  have key1 : ∀ c : ℝ, 0 < c → c ≤ ‖α + β * x‖ → w * c ^ (-θ) ≤ 2 * m ^ (-θ) * u →
      ENNReal.ofReal w * ‖α + β * x‖ₑ ^ (-θ) ≤
        ENNReal.ofReal (2 * m ^ (-θ)) * (ENNReal.ofReal u + ENNReal.ofReal u *
          ENNReal.ofReal d ^ (-θ)) := by
    intro c hc hcz hle
    calc ENNReal.ofReal w * ‖α + β * x‖ₑ ^ (-θ)
        ≤ ENNReal.ofReal w * ENNReal.ofReal (c ^ (-θ)) :=
          mul_le_mul_right (multiAffine_enorm_rpow_le hθ0.le hc hcz) _
      _ = ENNReal.ofReal (w * c ^ (-θ)) := (ENNReal.ofReal_mul hw0).symm
      _ ≤ ENNReal.ofReal (2 * m ^ (-θ) * u) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (2 * m ^ (-θ)) * ENNReal.ofReal u := ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := mul_le_mul_right le_self_add _
  have key0 : d = 0 → ENNReal.ofReal w * ‖α + β * x‖ₑ ^ (-θ) ≤
        ENNReal.ofReal (2 * m ^ (-θ)) * (ENNReal.ofReal u + ENNReal.ofReal u *
          ENNReal.ofReal d ^ (-θ)) := by
    intro hd0
    have h1 : ENNReal.ofReal d ^ (-θ) = ⊤ := by
      rw [hd0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
    have h2 : ENNReal.ofReal u ≠ 0 := by simpa using hu0
    have h3 : ENNReal.ofReal (2 * m ^ (-θ)) ≠ 0 := by simpa using hmθ
    rw [h1, ENNReal.mul_top h2, add_top, ENNReal.mul_top h3]
    exact le_top
  have key2 : ∀ c : ℝ, 0 < c → c ≤ ‖α + β * x‖ → 0 < d →
      w * c ^ (-θ) ≤ 2 * m ^ (-θ) * (u * d ^ (-θ)) →
      ENNReal.ofReal w * ‖α + β * x‖ₑ ^ (-θ) ≤
        ENNReal.ofReal (2 * m ^ (-θ)) * (ENNReal.ofReal u + ENNReal.ofReal u *
          ENNReal.ofReal d ^ (-θ)) := by
    intro c hc hcz hd0 hle
    calc ENNReal.ofReal w * ‖α + β * x‖ₑ ^ (-θ)
        ≤ ENNReal.ofReal w * ENNReal.ofReal (c ^ (-θ)) :=
          mul_le_mul_right (multiAffine_enorm_rpow_le hθ0.le hc hcz) _
      _ = ENNReal.ofReal (w * c ^ (-θ)) := (ENNReal.ofReal_mul hw0).symm
      _ ≤ ENNReal.ofReal (2 * m ^ (-θ) * (u * d ^ (-θ))) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (2 * m ^ (-θ)) * (ENNReal.ofReal u * ENNReal.ofReal d ^ (-θ)) := by
          rw [ENNReal.ofReal_rpow_of_pos hd0, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul hu0.le]
      _ ≤ _ := mul_le_mul_right le_add_self _
  -- the lower bound through the real part of the pole
  have hlow : β ≠ 0 → b * d ≤ ‖α + β * x‖ := by
    intro hβ
    have h1 : α + β * (x : ℂ) = β * ((x : ℂ) + α / β) := by field_simp; ring
    rw [h1, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc d = |((x : ℂ) + α / β).re| := by
          rw [hd]; congr 1; simp [neg_div]
      _ ≤ ‖(x : ℂ) + α / β‖ := Complex.abs_re_le_norm _
  have hnβx : ‖β * (x : ℂ)‖ = b * |x| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hA : a ≤ 2 * b
  · -- the pole case
    have hb0 : 0 < b := by
      by_contra hb0
      have hb0' : b = 0 := le_antisymm (not_lt.1 hb0) (norm_nonneg _)
      have : m = 0 := by
        rw [hmdef, hb0']; exact max_eq_right (by linarith [norm_nonneg α])
      linarith
    have hβ : β ≠ 0 := norm_pos_iff.1 hb0
    rcases eq_or_lt_of_le (abs_nonneg (x - (-α / β).re) : (0 : ℝ) ≤ d) with hd0 | hd0
    · exact key0 hd0.symm
    refine key2 (b * d) (by positivity) (hlow hβ) hd0 ?_
    have hbm : b ^ (-θ) ≤ 2 * m ^ (-θ) := hhalf m b hm (by
      have : m ≤ 2 * b := max_le hA (by linarith)
      linarith)
    rw [Real.mul_rpow hb0.le hd0.le]
    have hdθ : 0 ≤ d ^ (-θ) := by positivity
    calc w * (b ^ (-θ) * d ^ (-θ)) ≤ u * (2 * m ^ (-θ) * d ^ (-θ)) :=
          mul_le_mul hwu (mul_le_mul_of_nonneg_right hbm hdθ) (by positivity) hu0.le
      _ = 2 * m ^ (-θ) * (u * d ^ (-θ)) := by ring
  · -- the case `|α| > 2 |β|`
    replace hA := not_le.1 hA
    have hma : m = a := max_eq_left (by linarith [norm_nonneg β])
    have ha0 : 0 < a := by rw [← hma]; exact hm
    by_cases hx : b * |x| ≤ a / 2
    · refine key1 (a / 2) (by positivity) ?_ ?_
      · have : a ≤ ‖α + β * x‖ + ‖β * (x : ℂ)‖ := by
          calc a = ‖(α + β * x) - β * x‖ := by rw [ha]; congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        rw [hnβx] at this
        linarith
      · have h2 : (a / 2) ^ (-θ) ≤ 2 * a ^ (-θ) := hhalf a (a / 2) ha0 le_rfl
        rw [hma]
        calc w * (a / 2) ^ (-θ) ≤ u * (2 * a ^ (-θ)) :=
              mul_le_mul hwu h2 (by positivity) hu0.le
          _ = 2 * a ^ (-θ) * u := by ring
    · replace hx := not_le.1 hx
      have hb0 : 0 < b := by
        by_contra hb0
        have hb0' : b = 0 := le_antisymm (not_lt.1 hb0) (norm_nonneg _)
        rw [hb0'] at hx; linarith
      have hβ : β ≠ 0 := norm_pos_iff.1 hb0
      rcases eq_or_lt_of_le (abs_nonneg (x - (-α / β).re) : (0 : ℝ) ≤ d) with hd0 | hd0
      · exact key0 hd0.symm
      refine key2 (b * d) (by positivity) (hlow hβ) hd0 ?_
      have hba : b ≤ a := by linarith
      have hbθ : b ^ (-θ) * b ≤ a ^ (-θ) * a := by
        rw [← Real.rpow_add_one hb0.ne', ← Real.rpow_add_one ha0.ne']
        exact Real.rpow_le_rpow hb0.le hba (by linarith)
      have hbθ' : b ^ (-θ) ≤ a ^ (-θ) * (2 * |x|) := by
        have h1 : a ^ (-θ) * a ≤ a ^ (-θ) * (2 * |x|) * b := by
          have : a ≤ 2 * |x| * b := by linarith
          calc a ^ (-θ) * a ≤ a ^ (-θ) * (2 * |x| * b) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right (hbθ.trans h1) hb0
      rw [Real.mul_rpow hb0.le hd0.le, hma]
      have hdθ : 0 ≤ d ^ (-θ) := by positivity
      have haθ : 0 < a ^ (-θ) := Real.rpow_pos_of_pos ha0 _
      calc w * (b ^ (-θ) * d ^ (-θ)) ≤ w * (a ^ (-θ) * (2 * |x|) * d ^ (-θ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbθ' hdθ) hw0
        _ = 2 * a ^ (-θ) * ((|x| * w) * d ^ (-θ)) := by ring
        _ ≤ 2 * a ^ (-θ) * (u * d ^ (-θ)) := by gcongr

/-- The one-variable estimate of §39.3.2 [step:SS2] for the weight `(1 + |x|)^9 e^{-x²/2}`:
`∫ (1 + |x|)^9 e^{-x²/2} |α + βx|^{-θ} dx ≤ K/(1 - θ) · max(|α|, |β|)^{-θ}`. -/
private theorem multiAffine_oneVar {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (α β : ℂ) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2)) * ‖α + β * x‖ₑ ^ (-θ) ≤
      ENNReal.ofReal (4 * (2 ^ 12 * 46081) * (Real.pi + 1) * (1 - θ)⁻¹) *
        ENNReal.ofReal (max ‖α‖ ‖β‖) ^ (-θ) := by
  have hr : 1 ≤ (1 - θ)⁻¹ := one_le_inv₀ (by linarith) |>.2 (by linarith)
  have hK : 0 < 4 * (2 ^ 12 * 46081) * (Real.pi + 1) * (1 - θ)⁻¹ := by
    have := Real.pi_pos; positivity
  rcases eq_or_lt_of_le (le_max_of_le_left (norm_nonneg α) : (0 : ℝ) ≤ max ‖α‖ ‖β‖)
    with hm0 | hm
  · rw [← hm0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (by simpa using hK)]
    exact le_top
  set m := max ‖α‖ ‖β‖ with hmdef
  set x₀ := (-α / β).re
  have hum : Measurable fun x : ℝ => ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hmθ : 0 < m ^ (-θ) := Real.rpow_pos_of_pos hm _
  have hJ := multiAffine_lintegral_J hθ0 hθ1 multiAffine_u_le x₀
  have hU := multiAffine_lintegral_u
  set B : ℝ := 2 ^ 12 * 46081 with hB
  have hB0 : 0 < B := by positivity
  calc ∫⁻ x : ℝ, ENNReal.ofReal ((1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2)) * ‖α + β * x‖ₑ ^ (-θ)
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (2 * m ^ (-θ)) *
          (ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2)) +
            ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2)) *
              ENNReal.ofReal |x - x₀| ^ (-θ)) :=
        lintegral_mono fun x => multiAffine_pointwise hθ0 hθ1 α β hm x
    _ = ENNReal.ofReal (2 * m ^ (-θ)) *
          ((∫⁻ x : ℝ, ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2))) +
            ∫⁻ x : ℝ, ENNReal.ofReal ((1 + |x|) ^ 10 * Real.exp (-x ^ 2 / 2)) *
              ENNReal.ofReal |x - x₀| ^ (-θ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hum]
    _ ≤ ENNReal.ofReal (2 * m ^ (-θ)) * (ENNReal.ofReal (B * Real.pi) +
          (ENNReal.ofReal B * ENNReal.ofReal (2 * (1 - θ)⁻¹) + ENNReal.ofReal (B * Real.pi))) := by
        gcongr
        exact hJ.trans (add_le_add le_rfl hU)
    _ = ENNReal.ofReal (2 * m ^ (-θ) * (B * Real.pi + (B * (2 * (1 - θ)⁻¹) + B * Real.pi))) := by
        have := Real.pi_pos
        have h1θ : 0 ≤ (1 - θ)⁻¹ := by linarith
        rw [← ENNReal.ofReal_mul hB0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (4 * B * (Real.pi + 1) * (1 - θ)⁻¹ * m ^ (-θ)) := by
        apply ENNReal.ofReal_le_ofReal
        have := Real.pi_pos
        nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ B * Real.pi * m ^ (-θ))]
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_pos hm, ← ENNReal.ofReal_mul hK.le]

/-- The density of `N(0, M⁻¹)` is at most `√M e^{-x²/2}` for `M ≥ 1`. -/
private theorem multiAffine_pdf_le {M : ℝ} (hM : 1 ≤ M) (x : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal M⁻¹) x ≤ Real.sqrt M * Real.exp (-x ^ 2 / 2) := by
  have hM0 : 0 < M := by linarith
  have hv : ((Real.toNNReal M⁻¹ : ℝ≥0) : ℝ) = M⁻¹ := Real.coe_toNNReal _ (by positivity)
  rw [gaussianPDFReal, hv, sub_zero]
  apply mul_le_mul _ _ (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · have h1 : Real.sqrt M⁻¹ ≤ Real.sqrt (2 * Real.pi * M⁻¹) := by
      apply Real.sqrt_le_sqrt
      have := Real.two_le_pi
      have : 0 < M⁻¹ := by positivity
      nlinarith
    have h2 : 0 < Real.sqrt M⁻¹ := Real.sqrt_pos.2 (by positivity)
    calc (Real.sqrt (2 * Real.pi * M⁻¹))⁻¹ ≤ (Real.sqrt M⁻¹)⁻¹ := inv_anti₀ h2 h1
      _ = Real.sqrt M := by rw [Real.sqrt_inv, inv_inv]
  · apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
    have : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
    linarith

/-- The one-variable estimate under `N(0, M⁻¹)`, `M ≥ 1`. -/
private theorem multiAffine_gauss {M θ : ℝ} (hM : 1 ≤ M) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (α β : ℂ) :
    ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ)
        ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) ≤
      ENNReal.ofReal (Real.sqrt M * (4 * (2 ^ 12 * 46081) * (Real.pi + 1) * (1 - θ)⁻¹)) *
        ENNReal.ofReal (max ‖α‖ ‖β‖) ^ (-θ) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    have : 0 < M⁻¹ := by have : 0 < M := by linarith
                         positivity
    simpa using this
  have hg : Measurable fun x : ℝ => ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((Continuous.measurable (by fun_prop)).eNorm.pow_const _)
  rw [gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _) hg]
  calc ∫⁻ x, (gaussianPDF 0 (Real.toNNReal M⁻¹) *
        fun x : ℝ => ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ)) x
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.sqrt M) *
          (ENNReal.ofReal ((1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2)) * ‖α + β * x‖ₑ ^ (-θ)) := by
        refine lintegral_mono fun x => ?_
        simp only [Pi.mul_apply, gaussianPDF]
        calc ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal M⁻¹) x) *
              (ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ))
            ≤ ENNReal.ofReal (Real.sqrt M * Real.exp (-x ^ 2 / 2)) *
              (ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ)) :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (multiAffine_pdf_le hM x)) _
          _ = _ := by
              rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
                ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 + |x|) ^ 9)]
              ring
    _ = ENNReal.ofReal (Real.sqrt M) * ∫⁻ x : ℝ,
          ENNReal.ofReal ((1 + |x|) ^ 9 * Real.exp (-x ^ 2 / 2)) * ‖α + β * x‖ₑ ^ (-θ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt M) *
          (ENNReal.ofReal (4 * (2 ^ 12 * 46081) * (Real.pi + 1) * (1 - θ)⁻¹) *
            ENNReal.ofReal (max ‖α‖ ‖β‖) ^ (-θ)) :=
        mul_le_mul_right (multiAffine_oneVar hθ0 hθ1 α β) _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-! ### The iteration over the variables -/

/-- The iteration of §39.3.2 [step:SS2]: if a probability measure `ν` on `ℝ` satisfies the
one-variable bound with constant `A`, then a multiaffine polynomial in `n` variables with a nonzero
coefficient `c_μ` satisfies `E Π_j (1 + |ξ_j|)^9 |P(ξ)|^{-θ} ≤ A^n |c_μ|^{-θ}` under `ν^n`. -/
private theorem multiAffine_iter {ν : Measure ℝ} [IsProbabilityMeasure ν] {θ : ℝ}
    {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hν : ∀ α β : ℂ,
      ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ) ∂ν ≤ A * ‖α‖ₑ ^ (-θ) ∧
      ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ) ∂ν ≤ A * ‖β‖ₑ ^ (-θ)) :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), (∀ μ ∈ P.support, ∀ i, μ i ≤ 1) →
      ∀ μ, P.coeff μ ≠ 0 →
        ∫⁻ ξ, (∏ j, ENNReal.ofReal ((1 + |ξ j|) ^ 9)) *
            ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖ₑ ^ (-θ)
            ∂(Measure.pi fun _ : Fin n => ν) ≤
          A ^ n * ‖P.coeff μ‖ₑ ^ (-θ) := by
  intro n
  induction n with
  | zero =>
    intro P _ μ _
    have hμ : μ = 0 := Subsingleton.elim _ _
    have hP : ∀ ξ : Fin 0 → ℝ, MvPolynomial.eval (fun i => (ξ i : ℂ)) P = P.coeff μ := by
      intro ξ
      rw [hμ]
      conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty P]
      simp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hP, lintegral_const,
      measure_univ, mul_one, pow_zero, le_refl]
  | succ n ih =>
    intro P hP μ hμ
    set Q := MvPolynomial.finSuccEquiv ℂ n P with hQ
    have hdeg : Q.natDegree ≤ 1 := by
      rw [hQ, MvPolynomial.natDegree_finSuccEquiv]
      exact MvPolynomial.degreeOf_le_iff.2 fun m hm => hP m hm 0
    have hcoef : ∀ k, ∀ m ∈ (Q.coeff k).support, ∀ i, m i ≤ 1 := by
      intro k m hm i
      have h1 : P.coeff (Finsupp.cons k m) ≠ 0 := by
        rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
        exact MvPolynomial.mem_support_iff.1 hm
      have h2 := hP _ (MvPolynomial.mem_support_iff.2 h1) i.succ
      simpa using h2
    have heval : ∀ (x : ℝ) (s : Fin n → ℝ),
        MvPolynomial.eval (fun i => ((Fin.cons x s : Fin (n + 1) → ℝ) i : ℂ)) P =
          MvPolynomial.eval (fun i => (s i : ℂ)) (Q.coeff 0) +
            MvPolynomial.eval (fun i => (s i : ℂ)) (Q.coeff 1) * x := by
      intro x s
      have hfun : (fun i => ((Fin.cons x s : Fin (n + 1) → ℝ) i : ℂ)) =
          Fin.cons (x : ℂ) (fun i => (s i : ℂ)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [hfun, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_eq_sum_range' (n := 2)]
      · simp [Finset.sum_range_succ, Polynomial.coeff_map, hQ]
      · exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hdeg) (by norm_num)
    have hμ0 : μ 0 ≤ 1 := hP μ (MvPolynomial.mem_support_iff.2 hμ) 0
    have hγ : (Q.coeff (μ 0)).coeff (Finsupp.tail μ) = P.coeff μ := by
      rw [hQ, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    have hbound : ∀ s : Fin n → ℝ,
        ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 9) *
            ‖MvPolynomial.eval (fun i => ((Fin.cons x s : Fin (n + 1) → ℝ) i : ℂ)) P‖ₑ ^ (-θ) ∂ν ≤
          A * ‖MvPolynomial.eval (fun i => (s i : ℂ)) (Q.coeff (μ 0))‖ₑ ^ (-θ) := by
      intro s
      simp only [heval]
      have h := hν (MvPolynomial.eval (fun i => (s i : ℂ)) (Q.coeff 0))
        (MvPolynomial.eval (fun i => (s i : ℂ)) (Q.coeff 1))
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hμ0 with h0 | h1
      · rw [h0]; exact h.1
      · rw [h1]; exact h.2
    set F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun ξ => (∏ j, ENNReal.ofReal ((1 + |ξ j|) ^ 9)) *
      ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖ₑ ^ (-θ) with hF
    have hFm : Measurable F := by
      refine (Finset.measurable_prod _ fun j _ => ?_).mul ?_
      · exact ENNReal.measurable_ofReal.comp (by fun_prop)
      · refine (Continuous.measurable ?_).eNorm.pow_const _
        exact (MvPolynomial.continuous_eval P).comp
          (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e.symm
        (ν.prod (Measure.pi fun _ : Fin n => ν)) (Measure.pi fun _ : Fin (n + 1) => ν) := by
      have := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
      exact this
    have hFe : ∀ (x : ℝ) (s : Fin n → ℝ), F (e.symm (x, s)) =
        (∏ j, ENNReal.ofReal ((1 + |s j|) ^ 9)) * (ENNReal.ofReal ((1 + |x|) ^ 9) *
          ‖MvPolynomial.eval (fun i => ((Fin.cons x s : Fin (n + 1) → ℝ) i : ℂ)) P‖ₑ ^ (-θ)) := by
      intro x s
      have h1 : e.symm (x, s) = Fin.cons x s := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hF, h1]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have hprod : ∀ s : Fin n → ℝ, (∏ j, ENNReal.ofReal ((1 + |s j|) ^ 9)) ≠ ⊤ :=
      fun s => ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top
    calc ∫⁻ ξ, F ξ ∂(Measure.pi fun _ : Fin (n + 1) => ν)
        = ∫⁻ p, F (e.symm p) ∂(ν.prod (Measure.pi fun _ : Fin n => ν)) :=
          (he.lintegral_comp hFm).symm
      _ = ∫⁻ s, ∫⁻ x, F (e.symm (x, s)) ∂ν ∂(Measure.pi fun _ : Fin n => ν) :=
          lintegral_prod_symm _ (hFm.comp e.symm.measurable).aemeasurable
      _ ≤ ∫⁻ s, (∏ j, ENNReal.ofReal ((1 + |s j|) ^ 9)) *
            (A * ‖MvPolynomial.eval (fun i => (s i : ℂ)) (Q.coeff (μ 0))‖ₑ ^ (-θ))
            ∂(Measure.pi fun _ : Fin n => ν) := by
          refine lintegral_mono fun s => ?_
          simp only [hFe]
          rw [lintegral_const_mul' _ _ (hprod s)]
          exact mul_le_mul_right (hbound s) _
      _ = A * ∫⁻ s, (∏ j, ENNReal.ofReal ((1 + |s j|) ^ 9)) *
            ‖MvPolynomial.eval (fun i => (s i : ℂ)) (Q.coeff (μ 0))‖ₑ ^ (-θ)
            ∂(Measure.pi fun _ : Fin n => ν) := by
          rw [← lintegral_const_mul' _ _ hA]
          congr 1
          funext s
          ring
      _ ≤ A * (A ^ n * ‖(Q.coeff (μ 0)).coeff (Finsupp.tail μ)‖ₑ ^ (-θ)) :=
          mul_le_mul_right (ih _ (hcoef _) _ (by rw [hγ]; exact hμ)) _
      _ = A ^ (n + 1) * ‖P.coeff μ‖ₑ ^ (-θ) := by
          rw [hγ, pow_succ]; ring

/-! ### The inverse moment (39.11) -/

/-- (39.11): for a complex polynomial in six real variables, affine in each, with a
coefficient of modulus at least `c_*`, `E (1 + ‖ξ‖)^9 min(H, |P(ξ)|⁻¹) ≤ C(c_*) M³ (1 + log H)⁶`
for `ξ` i.i.d. `N(0, M⁻¹)`, `M ≥ 1`, `H ≥ 2`. -/
theorem six_gauss_poly :
    ∀ cs : ℝ, 0 < cs → ∃ C : ℝ, 0 < C ∧ ∀ M H : ℝ, 1 ≤ M → 2 ≤ H →
      ∀ P : MvPolynomial (Fin 6) ℂ, (∀ μ ∈ P.support, ∀ i, μ i ≤ 1) →
      (∃ μ, cs ≤ ‖P.coeff μ‖) →
        ∫ ξ, (1 + ‖ξ‖) ^ 9 * min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹
            ∂(Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹)) ≤
          C * M ^ 3 * (1 + Real.log H) ^ 6 := by
  intro cs hcs
  set K : ℝ := 4 * (2 ^ 12 * 46081) * (Real.pi + 1) with hK
  have hK0 : 0 < K := by have := Real.pi_pos; positivity
  refine ⟨Real.exp 1 * K ^ 6 * max 1 cs⁻¹, by positivity, ?_⟩
  intro M H hM hH P hP ⟨μ, hμ⟩
  have hM0 : 0 < M := by linarith
  have hH0 : 0 < H := by linarith
  have hlog : 0 < Real.log H := Real.log_pos (by linarith)
  set L := 1 + Real.log H with hL
  have hL1 : 1 < L := by linarith
  set θ := 1 - L⁻¹ with hθ
  have hθ0 : 0 < θ := by have := inv_lt_one_of_one_lt₀ hL1; linarith
  have hθ1 : θ < 1 := by have : 0 < L⁻¹ := by positivity
                         linarith
  have h1θ : (1 - θ)⁻¹ = L := by rw [hθ, sub_sub_cancel, inv_inv]
  set A : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt M * (K * (1 - θ)⁻¹)) with hA
  have hν : ∀ α β : ℂ,
      ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ)
          ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) ≤ A * ‖α‖ₑ ^ (-θ) ∧
      ∫⁻ x, ENNReal.ofReal ((1 + |x|) ^ 9) * ‖α + β * x‖ₑ ^ (-θ)
          ∂(gaussianReal 0 (Real.toNNReal M⁻¹)) ≤ A * ‖β‖ₑ ^ (-θ) := by
    intro α β
    have h := multiAffine_gauss hM hθ0 hθ1 α β
    refine ⟨h.trans (mul_le_mul_right ?_ _), h.trans (mul_le_mul_right ?_ _)⟩
    · rw [← ofReal_norm]
      exact multiAffine_rpow_neg_anti hθ0.le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · rw [← ofReal_norm]
      exact multiAffine_rpow_neg_anti hθ0.le (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hc0 : P.coeff μ ≠ 0 := by
    intro h; rw [h, norm_zero] at hμ; linarith
  have hit := multiAffine_iter ENNReal.ofReal_ne_top hν 6 P hP μ hc0
  have hfm : Measurable fun ξ : Fin 6 → ℝ =>
      (1 + ‖ξ‖) ^ 9 * min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹ := by
    refine (Continuous.measurable (by fun_prop)).mul (measurable_const.min ?_)
    refine (Continuous.measurable ?_).norm.inv
    exact (MvPolynomial.continuous_eval P).comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have hf0 : ∀ ξ : Fin 6 → ℝ,
      0 ≤ (1 + ‖ξ‖) ^ 9 * min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹ :=
    fun ξ => mul_nonneg (by positivity) (le_min hH0.le (by positivity))
  -- the pointwise domination
  have hpt : ∀ ξ : Fin 6 → ℝ,
      ENNReal.ofReal ((1 + ‖ξ‖) ^ 9 * min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹) ≤
        ENNReal.ofReal (Real.exp 1) * ((∏ j, ENNReal.ofReal ((1 + |ξ j|) ^ 9)) *
          ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖ₑ ^ (-θ)) := by
    intro ξ
    set z := MvPolynomial.eval (fun i => (ξ i : ℂ)) P
    by_cases hz : z = 0
    · rw [hz, norm_zero, _root_.inv_zero, min_eq_right hH0.le, mul_zero, ENNReal.ofReal_zero]
      exact bot_le
    have ht : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hnorm : 1 + ‖ξ‖ ≤ ∏ j, (1 + |ξ j|) := by
      have hone : ∀ j ∈ Finset.univ, (1 : ℝ) ≤ 1 + |ξ j| :=
        fun j _ => by linarith [abs_nonneg (ξ j)]
      have hle : ∀ i, |ξ i| ≤ (∏ j, (1 + |ξ j|)) - 1 := by
        intro i
        rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 + |ξ j|) (Finset.mem_univ i)]
        have h1 : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + |ξ j|) :=
          Finset.one_le_prod₀ fun j hj => hone j (Finset.mem_of_mem_erase hj)
        nlinarith [abs_nonneg (ξ i)]
      have h2 : ‖ξ‖ ≤ (∏ j, (1 + |ξ j|)) - 1 := by
        have h3 : 0 ≤ (∏ j, (1 + |ξ j|)) - 1 := by
          have := Finset.one_le_prod₀ hone; linarith
        exact (pi_norm_le_iff_of_nonneg h3).2 fun i => by rw [Real.norm_eq_abs]; exact hle i
      linarith
    have hpow : (1 + ‖ξ‖) ^ 9 ≤ ∏ j, (1 + |ξ j|) ^ 9 := by
      rw [Finset.prod_pow]; exact pow_le_pow_left₀ (by positivity) hnorm 9
    have htr : min H ‖z‖⁻¹ ≤ Real.exp 1 * ‖z‖ ^ (-θ) := by
      have := multiAffine_trunc hH ht
      rwa [← hL, ← hθ] at this
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos ht,
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc (1 + ‖ξ‖) ^ 9 * min H ‖z‖⁻¹ ≤ (∏ j, (1 + |ξ j|) ^ 9) * (Real.exp 1 * ‖z‖ ^ (-θ)) :=
          mul_le_mul hpow htr (le_min hH0.le (by positivity)) (by positivity)
      _ = _ := by ring
  -- the coefficient factor
  have hcs : ‖P.coeff μ‖ₑ ^ (-θ) ≤ ENNReal.ofReal (max 1 cs⁻¹) := by
    refine (multiAffine_enorm_rpow_le hθ0.le hcs hμ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_neg hcs.le, ← Real.inv_rpow hcs.le]
    rcases le_total cs⁻¹ 1 with h | h
    · exact (Real.rpow_le_one (by positivity) h hθ0.le).trans (le_max_left _ _)
    · calc cs⁻¹ ^ θ ≤ cs⁻¹ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hθ1.le
        _ = cs⁻¹ := Real.rpow_one _
        _ ≤ _ := le_max_right _ _
  have hA6 : A ^ 6 = ENNReal.ofReal (M ^ 3 * K ^ 6 * L ^ 6) := by
    rw [hA, ← ENNReal.ofReal_pow (by positivity), h1θ]
    congr 1
    have : Real.sqrt M ^ 6 = M ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hM0.le]
    rw [mul_pow, mul_pow, this]
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ 9 *
          min H ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖⁻¹)
          ∂(Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹))
      ≤ ∫⁻ ξ, ENNReal.ofReal (Real.exp 1) * ((∏ j, ENNReal.ofReal ((1 + |ξ j|) ^ 9)) *
          ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖ₑ ^ (-θ))
          ∂(Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp 1) * ∫⁻ ξ, (∏ j, ENNReal.ofReal ((1 + |ξ j|) ^ 9)) *
          ‖MvPolynomial.eval (fun i => (ξ i : ℂ)) P‖ₑ ^ (-θ)
          ∂(Measure.pi fun _ : Fin 6 => gaussianReal 0 (Real.toNNReal M⁻¹)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp 1) * (A ^ 6 * ‖P.coeff μ‖ₑ ^ (-θ)) := mul_le_mul_right hit _
    _ ≤ ENNReal.ofReal (Real.exp 1) *
          (ENNReal.ofReal (M ^ 3 * K ^ 6 * L ^ 6) * ENNReal.ofReal (max 1 cs⁻¹)) := by
        rw [hA6]; gcongr
    _ = ENNReal.ofReal (Real.exp 1 * K ^ 6 * max 1 cs⁻¹ * M ^ 3 * L ^ 6) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end Anderson2D.Sampling
