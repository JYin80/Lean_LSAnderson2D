module

public import Anderson2D.Boundary.Branch
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Liouville

/-!
# The Cauchy estimate for the bump, §39.1.1

Every derivative of the bump `F_*` is bounded by a power `F_*^{1-θ}` of the bump itself, with a
constant growing like `exp(C a log(a/θ))` in the order `a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- Every derivative of `F_*` vanishes outside `[-1, 1]`. -/
private theorem bump_iteratedDeriv_eq_zero_of_one_lt (k : ℕ) :
    ∀ y : ℝ, 1 < |y| → iteratedDeriv k bumpF y = 0 := by
  induction k with
  | zero => intro y hy; simpa using bumpF_spec.2.2.1 y hy.le
  | succ k ih =>
    intro y hy
    have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
    have hev : iteratedDeriv k bumpF =ᶠ[nhds y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hy) ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    simp

/-- Every derivative of `F_*` vanishes on `|y| ≥ 1`. -/
private theorem bump_iteratedDeriv_eq_zero (k : ℕ) (y : ℝ) (hy : 1 ≤ |y|) :
    iteratedDeriv k bumpF y = 0 := by
  have hc : Continuous (iteratedDeriv k bumpF) :=
    (bumpF_spec.2.2.2 k).continuous_iteratedDeriv k le_rfl
  have hcl : IsClosed {x | iteratedDeriv k bumpF x = 0} := isClosed_eq hc continuous_const
  have hsub : {x : ℝ | 1 < |x|} ⊆ {x | iteratedDeriv k bumpF x = 0} :=
    fun x hx => bump_iteratedDeriv_eq_zero_of_one_lt k x hx
  have hy' : y ∈ closure {x : ℝ | 1 < |x|} := by
    rcases le_abs'.mp hy with h | h
    · have : y ∈ closure (Set.Iio (-1 : ℝ)) := by rw [closure_Iio]; exact h
      refine closure_mono (fun x hx => ?_) this
      have hx' : x < -1 := hx
      change 1 < |x|
      exact lt_abs.mpr (Or.inr (by linarith))
    · have : y ∈ closure (Set.Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact h
      refine closure_mono (fun x hx => ?_) this
      exact lt_abs.mpr (Or.inl (Set.mem_Ioi.mp hx))
  exact hcl.closure_subset_iff.mpr hsub hy'

/-- The normalizing integral of `F_*` is positive. -/
private theorem bump_den_pos : 0 < ∫ z : ℝ, expNegInvGlue (1 - z ^ 2) := by
  have h1 := bumpF_spec.1
  have h0 : 0 ≤ ∫ z : ℝ, expNegInvGlue (1 - z ^ 2) :=
    integral_nonneg fun z => expNegInvGlue.nonneg _
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    unfold bumpF at h1
    rw [← h] at h1
    simp at h1

/-- On `|y| < 1`, `F_*(y) = exp(-1/(1 - y²))` divided by its normalizing integral. -/
private theorem bump_eq_exp (y : ℝ) (hy : |y| < 1) :
    bumpF y = Real.exp (-(1 - y ^ 2)⁻¹) / ∫ z : ℝ, expNegInvGlue (1 - z ^ 2) := by
  have hw : 0 < 1 - y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  unfold bumpF
  simp [expNegInvGlue, not_le.mpr hw]

/-- A real function that is the real part of a holomorphic function on an open real set has
as derivatives the real parts of the complex derivatives. -/
private theorem bump_iteratedDeriv_re {f : ℝ → ℝ} {G : ℂ → ℂ} {V : Set ℝ} {U : Set ℂ}
    (hV : IsOpen V) (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hVU : ∀ y ∈ V, (y : ℂ) ∈ U)
    (hfG : ∀ y ∈ V, f y = (G y).re) (k : ℕ) :
    ∀ y ∈ V, iteratedDeriv k f y = (iteratedDeriv k G y).re := by
  have hA : AnalyticOnNhd ℂ G U := hG.analyticOnNhd hU
  induction k with
  | zero => simpa using hfG
  | succ k ih =>
    intro y hy
    have hev : iteratedDeriv k f =ᶠ[nhds y] fun x => (iteratedDeriv k G x).re :=
      Filter.eventually_of_mem (hV.mem_nhds hy) ih
    have hd : DifferentiableAt ℂ (iteratedDeriv k G) (y : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hA.iterated_deriv k) _ (hVU y hy)).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.hasDerivAt.real_of_complex.deriv, iteratedDeriv_succ]

/-- On the closed disc of radius `θ(1 - s²)/16` about `s`, the real part of `1 - z²` is positive
and `Re (1 - z²)⁻¹ ≥ (1 - θ/2)/(1 - s²)`. -/
private theorem bump_inv_re_ge {s θ : ℝ} (hs : |s| < 1) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) {z : ℂ}
    (hz : ‖z - s‖ ≤ θ * (1 - s ^ 2) / 16) :
    0 < (1 - z ^ 2).re ∧ (1 - θ / 2) / (1 - s ^ 2) ≤ ((1 - z ^ 2)⁻¹).re := by
  set w := 1 - s ^ 2 with hwdef
  have hs2 : s ^ 2 < 1 := by nlinarith [abs_nonneg s, sq_abs s]
  have hw : 0 < w := by linarith
  have hw1 : w ≤ 1 := by nlinarith
  have habs : |s| ≤ 1 := hs.le
  set ζ := z - (s : ℂ) with hζ
  set ρ := ‖ζ‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ ≤ 1 / 32 := by
    have : θ * w / 16 ≤ 1 / 32 := by nlinarith
    linarith
  set δ : ℂ := -(2 * s * ζ + ζ ^ 2) with hδ
  have hq : 1 - z ^ 2 = (w : ℂ) + δ := by
    have : z = s + ζ := by rw [hζ]; ring
    rw [this, hδ, hwdef]; push_cast; ring
  have hδn : ‖δ‖ ≤ 2 * ρ + ρ ^ 2 := by
    rw [hδ, norm_neg]
    calc ‖2 * (s : ℂ) * ζ + ζ ^ 2‖ ≤ ‖2 * (s : ℂ) * ζ‖ + ‖ζ ^ 2‖ := norm_add_le _ _
      _ = 2 * |s| * ρ + ρ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← hρ]; norm_num
      _ ≤ 2 * ρ + ρ ^ 2 := by nlinarith
  set e := ‖δ‖ with he
  have he6 : e ≤ θ * w / 6 := by nlinarith
  have he0 : 0 ≤ e := norm_nonneg _
  have hre : w - e ≤ (1 - z ^ 2).re := by
    rw [hq, Complex.add_re, Complex.ofReal_re]
    have := Complex.abs_re_le_norm δ
    linarith [neg_abs_le δ.re]
  have hnorm : ‖1 - z ^ 2‖ ≤ w + e := by
    rw [hq]
    calc ‖(w : ℂ) + δ‖ ≤ ‖(w : ℂ)‖ + ‖δ‖ := norm_add_le _ _
      _ = w + e := by rw [Complex.norm_real, Real.norm_of_nonneg hw.le]
  have hrepos : 0 < (1 - z ^ 2).re := by nlinarith
  refine ⟨hrepos, ?_⟩
  have hnpos : 0 < ‖1 - z ^ 2‖ := lt_of_lt_of_le hrepos (Complex.re_le_norm _)
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, div_le_div_iff₀ hw (by positivity)]
  have h1 : (1 - θ / 2) * ‖1 - z ^ 2‖ ^ 2 ≤ (1 - θ / 2) * (w * (1 + θ / 6)) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact pow_le_pow_left₀ hnpos.le (by nlinarith) 2
  have h2 : (1 - θ / 2) * (1 + θ / 6) ^ 2 ≤ 1 - θ / 6 := by
    nlinarith [mul_pos hθ hθ, pow_pos hθ 3]
  have h3 : (1 - θ / 2) * (w * (1 + θ / 6)) ^ 2 ≤ w ^ 2 * (1 - θ / 6) := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
    nlinarith
  have h4 : w ^ 2 * (1 - θ / 6) ≤ (1 - z ^ 2).re * w := by nlinarith
  linarith

/-- The exponent bookkeeping: `a!² (32/θ²)^a K ≤ exp{(7 + log K/log 4)(a+1) log((a+2)/θ)}`. -/
private theorem bump_const_le (θ : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) (a : ℕ) (K : ℝ)
    (hK : 1 ≤ K) :
    ((a.factorial : ℝ)) ^ 2 * (32 / θ ^ 2) ^ a * K ≤
      Real.exp ((7 + Real.log K / Real.log 4) * (a + 1) * Real.log ((a + 2) / θ)) := by
  set X : ℝ := (a + 2) / θ with hX
  have hX4 : 4 ≤ X := by
    rw [hX, le_div_iff₀ hθ]
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hL
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) hX4
  have hL0 : 0 ≤ L := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hfac : (a.factorial : ℝ) ≤ X ^ a := by
    have h1 : (a.factorial : ℝ) ≤ (a : ℝ) ^ a := by exact_mod_cast Nat.factorial_le_pow a
    have h2 : (a : ℝ) ≤ X := by
      rw [hX, le_div_iff₀ hθ]
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      nlinarith
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg a) h2 a)
  have hθX : 32 / θ ^ 2 ≤ X ^ 5 := by
    have hiX : 1 / θ ≤ X := by
      rw [hX]; apply div_le_div_of_nonneg_right _ hθ.le
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have h32 : (32 : ℝ) ≤ X ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hX4 3]
    calc 32 / θ ^ 2 = 32 * (1 / θ) ^ 2 := by ring
      _ ≤ X ^ 3 * X ^ 2 := by
        apply mul_le_mul h32 (pow_le_pow_left₀ (by positivity) hiX 2) (by positivity)
          (by positivity)
      _ = X ^ 5 := by ring
  have hmain : ((a.factorial : ℝ)) ^ 2 * (32 / θ ^ 2) ^ a ≤ Real.exp (7 * a * L) := by
    calc ((a.factorial : ℝ)) ^ 2 * (32 / θ ^ 2) ^ a ≤ (X ^ a) ^ 2 * (X ^ 5) ^ a := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) hfac 2)
            (pow_le_pow_left₀ (by positivity) hθX a) (by positivity) (by positivity)
      _ = Real.exp L ^ (7 * a) := by rw [hL, Real.exp_log hX0]; ring_nf
      _ = Real.exp (7 * a * L) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have hKe : K ≤ Real.exp (Real.log K / Real.log 4 * (a + 1) * L) := by
    calc K = Real.exp (Real.log K) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log K / Real.log 4 * (a + 1) * L) := by
        apply Real.exp_le_exp.mpr
        have h1 : 1 ≤ L / Real.log 4 := by rw [le_div_iff₀ hl4]; linarith
        have ha : (1 : ℝ) ≤ a + 1 := by
          have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
          linarith
        have : 1 ≤ (a + 1) * (L / Real.log 4) := by nlinarith
        calc Real.log K = Real.log K * 1 := by ring
          _ ≤ Real.log K * ((a + 1) * (L / Real.log 4)) := mul_le_mul_of_nonneg_left this hlK
          _ = Real.log K / Real.log 4 * (a + 1) * L := by field_simp
  calc ((a.factorial : ℝ)) ^ 2 * (32 / θ ^ 2) ^ a * K
      ≤ Real.exp (7 * a * L) * Real.exp (Real.log K / Real.log 4 * (a + 1) * L) :=
        mul_le_mul hmain hKe (by linarith) (Real.exp_pos _).le
    _ = Real.exp (7 * a * L + Real.log K / Real.log 4 * (a + 1) * L) := by rw [Real.exp_add]
    _ ≤ Real.exp ((7 + Real.log K / Real.log 4) * (a + 1) * L) := by
        apply Real.exp_le_exp.mpr; nlinarith

/-- The Cauchy bound turned into a power of the bump: with `u = 1/w`,
`a! e^{-(1-θ/2)u} Z⁻¹ (16/(θ w))^a ≤ a!² (32/θ²)^a (1 + Z⁻¹) (e^{-u}/Z)^{1-θ}`. -/
private theorem bump_power_le (θ w Z : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2) (hw : 0 < w)
    (hZ : 0 < Z) (a : ℕ) :
    (a.factorial : ℝ) * (Real.exp (-((1 - θ / 2) / w)) / Z) / (θ * w / 16) ^ a ≤
      ((a.factorial : ℝ)) ^ 2 * (32 / θ ^ 2) ^ a * (1 + Z⁻¹) *
        (Real.exp (-w⁻¹) / Z) ^ (1 - θ) := by
  set u := w⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hw
  have hfa : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  -- the power `u^a` against `e^{θu/2}`
  have hpow : (θ / 2) ^ a * u ^ a ≤ a.factorial * Real.exp (θ * u / 2) := by
    have := Real.pow_div_factorial_le_exp (θ * u / 2) (by positivity) a
    rw [div_le_iff₀ hfa] at this
    calc (θ / 2) ^ a * u ^ a = (θ * u / 2) ^ a := by rw [← mul_pow]; ring
      _ ≤ _ := by linarith
  -- the normalizing constant
  have hZp : Z ^ (1 - θ) ≤ Z + 1 := by
    rcases le_total 1 Z with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h (show 1 - θ ≤ 1 by linarith)
      rw [Real.rpow_one] at this; linarith
    · have := Real.rpow_le_one hZ.le h (show 0 ≤ 1 - θ by linarith); linarith
  have hZp0 : 0 < Z ^ (1 - θ) := Real.rpow_pos_of_pos hZ _
  have hrw : (Real.exp (-w⁻¹) / Z) ^ (1 - θ) = Real.exp (-(1 - θ) * u) / Z ^ (1 - θ) := by
    rw [Real.div_rpow (Real.exp_pos _).le hZ.le, ← Real.exp_mul, hu]; ring_nf
  rw [hrw]
  have hexp :
      Real.exp (-((1 - θ / 2) / w)) = Real.exp (-(1 - θ) * u) * Real.exp (-(θ * u / 2)) := by
    rw [← Real.exp_add, hu]; congr 1; field_simp; ring
  have hrad : (θ * w / 16) ^ a = (θ / 16) ^ a / u ^ a := by
    rw [hu, inv_pow, div_inv_eq_mul, ← mul_pow]; ring
  rw [hexp, hrad]
  set E := Real.exp (-(1 - θ) * u) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hθ16 : 0 < (θ / 16) ^ a := by positivity
  have hua : 0 < u ^ a := by positivity
  have hk : Real.exp (-(θ * u / 2)) * Real.exp (θ * u / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hkey : u ^ a * Real.exp (-(θ * u / 2)) ≤ a.factorial * (2 / θ) ^ a := by
    have h2 : (θ / 2) ^ a * (2 / θ) ^ a = 1 := by
      rw [← mul_pow]; field_simp; simp
    calc u ^ a * Real.exp (-(θ * u / 2))
        = ((θ / 2) ^ a * u ^ a) * (Real.exp (-(θ * u / 2)) * (2 / θ) ^ a) := by
          linear_combination (-(u ^ a * Real.exp (-(θ * u / 2)))) * h2
      _ ≤ (a.factorial * Real.exp (θ * u / 2)) * (Real.exp (-(θ * u / 2)) * (2 / θ) ^ a) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = a.factorial * (2 / θ) ^ a := by
          linear_combination (a.factorial * (2 / θ) ^ a) * hk
  have h32 : (32 / θ ^ 2) ^ a = (16 / θ) ^ a * (2 / θ) ^ a := by rw [← mul_pow]; congr 1; ring
  have h16 : (θ / 16) ^ a = ((16 / θ) ^ a)⁻¹ := by rw [← inv_pow, inv_div]
  have hfrac : 1 / Z ≤ (1 + Z⁻¹) / Z ^ (1 - θ) := by
    rw [div_le_div_iff₀ hZ hZp0]
    have : (1 + Z⁻¹) * Z = Z + 1 := by field_simp
    linarith
  set A : ℝ := ((a.factorial : ℝ)) ^ 2 * (32 / θ ^ 2) ^ a with hA
  have hA0 : 0 ≤ A := by positivity
  calc (a.factorial : ℝ) * (E * Real.exp (-(θ * u / 2)) / Z) / ((θ / 16) ^ a / u ^ a)
      = (a.factorial : ℝ) * (u ^ a * Real.exp (-(θ * u / 2))) * (16 / θ) ^ a * E * (1 / Z) := by
        rw [h16]; field_simp
    _ ≤ (a.factorial : ℝ) * (a.factorial * (2 / θ) ^ a) * (16 / θ) ^ a * E * (1 / Z) := by
        gcongr
    _ = A * E * (1 / Z) := by rw [hA, h32]; ring
    _ ≤ A * E * ((1 + Z⁻¹) / Z ^ (1 - θ)) := by gcongr
    _ = A * (1 + Z⁻¹) * (E / Z ^ (1 - θ)) := by ring

/-- The one-dimensional Cauchy estimate of §39.1.1:
`|F_*^{(a)}(s)| ≤ exp{C(a+1) log((a+2)/θ)} F_*(s)^{1-θ}`. -/
theorem bump_cauchy :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → ∀ (a : ℕ) (s : ℝ),
      |iteratedDeriv a bumpF s| ≤
        Real.exp (C * (a + 1) * Real.log ((a + 2) / θ)) * bumpF s ^ (1 - θ) := by
  set Z := ∫ z : ℝ, expNegInvGlue (1 - z ^ 2) with hZdef
  have hZ : 0 < Z := bump_den_pos
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK : 1 ≤ 1 + Z⁻¹ := by have := inv_pos.mpr hZ; linarith
  refine ⟨7 + Real.log (1 + Z⁻¹) / Real.log 4,
    by have := Real.log_nonneg hK; positivity, ?_⟩
  intro θ hθ hθ' a s
  by_cases hs : 1 ≤ |s|
  · rw [bump_iteratedDeriv_eq_zero a s hs, bumpF_spec.2.2.1 s hs,
      Real.zero_rpow (by linarith), mul_zero, abs_zero]
  replace hs : |s| < 1 := not_le.mp hs
  set w := 1 - s ^ 2 with hwdef
  have hw : 0 < w := by nlinarith [abs_nonneg s, sq_abs s]
  set r := θ * w / 16 with hrdef
  have hr : 0 < r := by positivity
  set G : ℂ → ℂ := fun z => Complex.exp (-(1 - z ^ 2)⁻¹) / (Z : ℂ) with hGdef
  set U : Set ℂ := {z | 1 - z ^ 2 ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hGd : DifferentiableOn ℂ G U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hz' : 1 - z ^ 2 ≠ 0 := hz
    fun_prop (disch := exact hz')
  have hV : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
  have hVU : ∀ y ∈ {y : ℝ | |y| < 1}, (y : ℂ) ∈ U := by
    intro y hy
    have hy2 : 0 < 1 - y ^ 2 := by
      have hy' : |y| < 1 := hy
      nlinarith [abs_nonneg y, sq_abs y]
    change 1 - (y : ℂ) ^ 2 ≠ 0
    exact_mod_cast hy2.ne'
  have hfG : ∀ y ∈ {y : ℝ | |y| < 1}, bumpF y = (G y).re := by
    intro y hy
    rw [bump_eq_exp y hy, hGdef]
    simp only
    rw [show Complex.exp (-(1 - (y : ℂ) ^ 2)⁻¹) = ((Real.exp (-(1 - y ^ 2)⁻¹) : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre := bump_iteratedDeriv_re hV hU hGd hVU hfG a s hs
  have hball : Metric.closedBall (s : ℂ) r ⊆ U := by
    intro z hz
    have := (bump_inv_re_ge hs hθ hθ' (z := z) (by rw [← dist_eq_norm]; exact hz)).1
    intro h0
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl _ this
  have hdc : DiffContOnCl ℂ G (Metric.ball (s : ℂ) r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hGd.mono hball
  have hsph : ∀ z ∈ Metric.sphere (s : ℂ) r, ‖G z‖ ≤ Real.exp (-((1 - θ / 2) / w)) / Z := by
    intro z hz
    have hz' : ‖z - s‖ ≤ θ * (1 - s ^ 2) / 16 := by
      rw [← dist_eq_norm, Metric.mem_sphere.mp hz]
    have hge := (bump_inv_re_ge hs hθ hθ' hz').2
    rw [hGdef]
    simp only
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hZ.le]
    apply div_le_div_of_nonneg_right _ hZ.le
    apply Real.exp_le_exp.mpr
    rw [Complex.neg_re]
    linarith
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a hr hdc hsph
  calc |iteratedDeriv a bumpF s| = |(iteratedDeriv a G s).re| := by rw [hre]
    _ ≤ ‖iteratedDeriv a G s‖ := Complex.abs_re_le_norm _
    _ ≤ a.factorial * (Real.exp (-((1 - θ / 2) / w)) / Z) / r ^ a := hC
    _ ≤ ((a.factorial : ℝ)) ^ 2 * (32 / θ ^ 2) ^ a * (1 + Z⁻¹) *
          (Real.exp (-w⁻¹) / Z) ^ (1 - θ) := bump_power_le θ w Z hθ hθ' hw hZ a
    _ ≤ Real.exp ((7 + Real.log (1 + Z⁻¹) / Real.log 4) * (a + 1) *
          Real.log ((a + 2) / θ)) * bumpF s ^ (1 - θ) := by
        rw [← bump_eq_exp s hs]
        exact mul_le_mul_of_nonneg_right (bump_const_le θ hθ hθ' a _ hK)
          (Real.rpow_nonneg (bumpF_spec.2.1 s) _)

end Anderson2D.Sampling
