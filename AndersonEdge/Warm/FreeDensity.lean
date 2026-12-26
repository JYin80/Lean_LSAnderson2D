module

public import Anderson2D.Fourier.Riemann
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The torus integral of the free resolvent near the band edge (§17.2)
-/

@[expose] public section

open Anderson2D Anderson2D.Fourier
open scoped Real

noncomputable section

namespace AndersonEdge

open MeasureTheory Set Filter Topology

/-- `√(4 sin²θ + u)`, principal root. -/
local notation "𝔯[" u ", " θ "]" => Complex.sqrt (((4 * Real.sin θ ^ 2 : ℝ) : ℂ) + u)

/-- `√(4 sin²θ + 4 + u)`, principal root. -/
local notation "𝔮[" u ", " θ "]" => Complex.sqrt (((4 * Real.sin θ ^ 2 + 4 : ℝ) : ℂ) + u)

/-! ### The principal square root on the upper half plane -/

/-- The square of the principal square root. -/
private lemma freeDensity_sq (x : ℂ) : Complex.sqrt x ^ 2 = x := by
  simp [Complex.sqrt]

/-- The modulus of the principal square root. -/
private lemma freeDensity_normSq (x : ℂ) : ‖Complex.sqrt x‖ ^ 2 = ‖x‖ := by
  rw [← norm_pow, freeDensity_sq]

/-- The root of a point of the upper half plane lies in the open first quadrant. -/
private lemma freeDensity_quadrant {x : ℂ} (hx : 0 < x.im) :
    0 < (Complex.sqrt x).re ∧ 0 < (Complex.sqrt x).im := by
  have h : |x.re| < ‖x‖ := Complex.abs_re_lt_norm.2 hx.ne'
  rw [abs_lt] at h
  rw [Complex.sqrt, Complex.cpow_inv_two_re, Complex.cpow_inv_two_im_eq_sqrt hx.le]
  constructor <;> apply Real.sqrt_pos.2 <;> linarith [h.1, h.2]

/-- The root of a point of the upper half plane does not vanish. -/
private lemma freeDensity_ne {x : ℂ} (hx : 0 < x.im) : Complex.sqrt x ≠ 0 := fun h => by
  simpa [h] using (freeDensity_quadrant hx).1

/-- A lower bound for the modulus of the root from a lower bound for the modulus of the point. -/
private lemma freeDensity_le_norm {x : ℂ} {m : ℝ} (hm : 0 ≤ m) (h : m ^ 2 ≤ ‖x‖) :
    m ≤ ‖Complex.sqrt x‖ :=
  (sq_le_sq₀ hm (norm_nonneg _)).1 (by rwa [freeDensity_normSq])

/-- The upper bound for the inverse root from a lower bound for the modulus of the point. -/
private lemma freeDensity_inv_le {x : ℂ} {m : ℝ} (hm : 0 < m) (h : m ^ 2 ≤ ‖x‖) :
    ‖(Complex.sqrt x)⁻¹‖ ≤ m⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hm (freeDensity_le_norm hm.le h)

/-- The derivative of the principal square root on the upper half plane. -/
private lemma freeDensity_hasDerivAt_sqrt {x : ℂ} (hx : 0 < x.im) :
    HasDerivAt Complex.sqrt (2 * Complex.sqrt x)⁻¹ x := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hs := freeDensity_ne hx
  have h := (hasDerivAt_id x).cpow_const (c := (2⁻¹ : ℂ))
    (Complex.mem_slitPlane_iff.2 (Or.inr hx.ne'))
  refine h.congr_deriv ?_
  rw [id_eq, mul_one, Complex.cpow_sub _ _ hx0, Complex.cpow_one]
  change 2⁻¹ * (Complex.sqrt x / x) = (2 * Complex.sqrt x)⁻¹
  field_simp
  rw [freeDensity_sq]

/-- The derivative of `θ ↦ √(f θ + u)`. -/
private lemma freeDensity_hasDerivAt_comp {u : ℂ} (hu : 0 < u.im) {f : ℝ → ℝ} {f' θ : ℝ}
    (hf : HasDerivAt f f' θ) :
    HasDerivAt (fun θ : ℝ => Complex.sqrt ((f θ : ℂ) + u))
      ((2 * Complex.sqrt ((f θ : ℂ) + u))⁻¹ * (f' : ℂ)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (f θ : ℂ) + u) (f' : ℂ) θ := hf.ofReal_comp.add_const u
  have h2 := freeDensity_hasDerivAt_sqrt (x := (f θ : ℂ) + u) (by simpa using hu)
  exact h2.comp θ h1

/-- Continuity of `θ ↦ √(f θ + u)`. -/
private lemma freeDensity_continuous {u : ℂ} (hu : 0 < u.im) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun θ => Complex.sqrt ((f θ : ℂ) + u) :=
  continuous_iff_continuousAt.2 fun θ =>
    (freeDensity_hasDerivAt_sqrt (x := (f θ : ℂ) + u) (by simpa using hu)).continuousAt.comp
      (f := fun θ => (f θ : ℂ) + u) (by fun_prop)

/-- Continuity of `𝔯`. -/
private lemma freeDensity_cont_r {u : ℂ} (hu : 0 < u.im) : Continuous fun θ => 𝔯[u, θ] :=
  freeDensity_continuous hu (f := fun θ => 4 * Real.sin θ ^ 2) (by fun_prop)

/-- Continuity of `𝔮`. -/
private lemma freeDensity_cont_q {u : ℂ} (hu : 0 < u.im) : Continuous fun θ => 𝔮[u, θ] :=
  freeDensity_continuous hu (f := fun θ => 4 * Real.sin θ ^ 2 + 4) (by fun_prop)

/-- `𝔯` does not vanish. -/
private lemma freeDensity_r_ne {u : ℂ} (hu : 0 < u.im) (θ : ℝ) : 𝔯[u, θ] ≠ 0 :=
  freeDensity_ne (by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hu)

/-- `𝔮` does not vanish. -/
private lemma freeDensity_q_ne {u : ℂ} (hu : 0 < u.im) (θ : ℝ) : 𝔮[u, θ] ≠ 0 :=
  freeDensity_ne (by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hu)

/-- The derivative of `4 sin²θ`. -/
private lemma freeDensity_hasDerivAt_sinsq (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => 4 * Real.sin θ ^ 2) (8 * Real.sin θ * Real.cos θ) θ := by
  refine (((Real.hasDerivAt_sin θ).pow 2).const_mul 4).congr_deriv ?_
  push_cast
  ring

/-- The derivative of `𝔯` in `θ`. -/
private lemma freeDensity_hasDerivAt_r {u : ℂ} (hu : 0 < u.im) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => 𝔯[u, θ])
      (4 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (𝔯[u, θ])⁻¹) θ := by
  have h := freeDensity_hasDerivAt_comp hu (freeDensity_hasDerivAt_sinsq θ)
  refine h.congr_deriv ?_
  push_cast
  ring

/-- The derivative of `𝔮` in `θ`. -/
private lemma freeDensity_hasDerivAt_q {u : ℂ} (hu : 0 < u.im) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => 𝔮[u, θ])
      (4 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (𝔮[u, θ])⁻¹) θ := by
  have h := freeDensity_hasDerivAt_comp hu ((freeDensity_hasDerivAt_sinsq θ).add_const 4)
  refine h.congr_deriv ?_
  push_cast
  ring

/-! ### Integration of one momentum -/

/-- `∫₀^{2π} (2 cos θ − a)⁻¹ dθ = −2π/(√(a − 2) √(a + 2))` for `0 < Im a` (§17.2). -/
private lemma freeDensity_cos_integral {a : ℂ} (ha : 0 < a.im) :
    ∫ θ in (0 : ℝ)..2 * π, (((2 * Real.cos θ : ℝ) : ℂ) - a)⁻¹ =
      -(2 * π) * (Complex.sqrt (a - 2) * Complex.sqrt (a + 2))⁻¹ := by
  have hp2 : Complex.sqrt (a - 2) ^ 2 = a - 2 := freeDensity_sq _
  have hq2 : Complex.sqrt (a + 2) ^ 2 = a + 2 := freeDensity_sq _
  obtain ⟨hpr, hpi⟩ := freeDensity_quadrant (x := a - 2) (by simpa using ha)
  obtain ⟨hqr, hqi⟩ := freeDensity_quadrant (x := a + 2) (by simpa using ha)
  generalize Complex.sqrt (a - 2) = p at *
  generalize Complex.sqrt (a + 2) = q at *
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℂ, r = ((q - p) / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : ℂ, r = ((q + p) / 2) ^ 2 := ⟨_, rfl⟩
  have hsum : r₁ + r₂ = a := by
    rw [hr₁, hr₂]; linear_combination (1 / 2 : ℂ) * hp2 + (1 / 2 : ℂ) * hq2
  have hprod : r₁ * r₂ = 1 := by
    have : r₁ * r₂ = ((q ^ 2 - p ^ 2) / 4) ^ 2 := by rw [hr₁, hr₂]; ring
    rw [this, hp2, hq2]; ring
  have hdiff : r₁ - r₂ = -(p * q) := by rw [hr₁, hr₂]; ring
  have hbig : 1 < ‖r₂‖ := by
    have h4 : ‖q - p‖ * ‖q + p‖ = 4 := by
      rw [← norm_mul]
      have : (q - p) * (q + p) = 4 := by linear_combination hq2 - hp2
      rw [this]; norm_num
    have hlt : ‖q - p‖ < ‖q + p‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      nlinarith [mul_pos hqr hpr, mul_pos hqi hpi]
    have h2 : 2 < ‖q + p‖ := by nlinarith [norm_nonneg (q - p), norm_nonneg (q + p)]
    have : ‖r₂‖ = (‖q + p‖ / 2) ^ 2 := by rw [hr₂, norm_pow, norm_div, Complex.norm_two]
    rw [this]
    nlinarith
  have hsmall : ‖r₁‖ < 1 := by
    have : ‖r₁‖ * ‖r₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
    nlinarith [norm_nonneg r₁]
  have hne₁ : ∀ w : ℂ, ‖w‖ = 1 → w - r₁ ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h
    exact hsmall.ne (h ▸ hw)
  have hne₂ : ∀ w : ℂ, ‖w‖ ≤ 1 → w - r₂ ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h
    exact absurd (h ▸ hw) (not_le.2 hbig)
  have hpf : EqOn (fun w : ℂ => (w ^ 2 - a * w + 1)⁻¹)
      (fun w => (r₁ - r₂)⁻¹ * ((w - r₁)⁻¹ - (w - r₂)⁻¹)) (Metric.sphere 0 1) := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have h1 := hne₁ w hw1
    have h2 := hne₂ w hw1.le
    have h3 : r₁ - r₂ ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      exact absurd (h ▸ hsmall) (not_lt.2 hbig.le)
    have hfac : w ^ 2 - a * w + 1 = (w - r₁) * (w - r₂) := by
      linear_combination w * hsum - hprod
    change (w ^ 2 - a * w + 1)⁻¹ = (r₁ - r₂)⁻¹ * ((w - r₁)⁻¹ - (w - r₂)⁻¹)
    rw [hfac, inv_sub_inv h1 h2, show w - r₂ - (w - r₁) = r₁ - r₂ by ring]
    field_simp
  have hci : (∮ w in C(0, 1), (w ^ 2 - a * w + 1)⁻¹) =
      (r₁ - r₂)⁻¹ * (2 * π * Complex.I) := by
    rw [circleIntegral.integral_congr zero_le_one hpf]
    have hc₁ : CircleIntegrable (fun w : ℂ => (w - r₁)⁻¹) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        (ContinuousOn.inv₀ (by fun_prop) fun w hw => hne₁ w (by simpa using hw))
    have hc₂ : CircleIntegrable (fun w : ℂ => (w - r₂)⁻¹) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        (ContinuousOn.inv₀ (by fun_prop) fun w hw => hne₂ w (le_of_eq (by simpa using hw)))
    have h0 : (∮ w in C(0, 1), (w - r₂)⁻¹) = 0 := by
      refine DiffContOnCl.circleIntegral_eq_zero zero_le_one (DiffContOnCl.inv ?_ ?_)
      · exact (differentiable_id.sub_const r₂).diffContOnCl
      · intro w hw
        rw [closure_ball (0 : ℂ) one_ne_zero] at hw
        exact hne₂ w (by simpa using hw)
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub hc₁ hc₂,
      circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hsmall), h0, sub_zero]
  have hθ : (∮ w in C(0, 1), (w ^ 2 - a * w + 1)⁻¹) =
      Complex.I * ∫ θ in (0 : ℝ)..2 * π, (((2 * Real.cos θ : ℝ) : ℂ) - a)⁻¹ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, circleMap_zero, smul_eq_mul, Complex.ofReal_one, one_mul]
    have he : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h2 : ((2 * Real.cos θ : ℝ) : ℂ) =
        Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg, ← neg_mul]
      push_cast
      exact Complex.two_cos _
    have h3 : Complex.exp (θ * Complex.I) ^ 2 - a * Complex.exp (θ * Complex.I) + 1 =
        Complex.exp (θ * Complex.I) * (((2 * Real.cos θ : ℝ) : ℂ) - a) := by
      rw [h2]; field_simp; ring
    rw [h3, mul_inv]
    field_simp
  have h := hθ.symm.trans hci
  rw [hdiff] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [h, inv_neg]
  ring

/-- `F_∞(z) = −(2/π) ∫₀^{π/2} (√(4 sin²θ − w) √(4 sin²θ + 4 − w))⁻¹ dθ`, `w = 4 − z`,
`0 < Im z` (§17.2). -/
private lemma freeDensity_repr {z : ℂ} (hz : 0 < z.im) :
    freeTorusAvg z = -(2 / π : ℂ) *
      ∫ θ in (0 : ℝ)..π / 2, (𝔯[z - 4, θ] * 𝔮[z - 4, θ])⁻¹ := by
  have hu : 0 < (z - 4).im := by simpa using hz
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun θ => (𝔯[z - 4, θ] * 𝔮[z - 4, θ])⁻¹ := ⟨_, rfl⟩
  have hhc : Continuous h := by
    rw [hh]
    exact ((freeDensity_cont_r hu).mul (freeDensity_cont_q hu)).inv₀
      fun θ => mul_ne_zero (freeDensity_r_ne hu θ) (freeDensity_q_ne hu θ)
  have hinner : ∀ p₁ : ℝ, (∫ p₂ in (0 : ℝ)..2 * π, (((symbol (p₁, p₂) : ℝ) : ℂ) - z)⁻¹) =
      -(2 * π) * h (p₁ / 2) := by
    intro p₁
    have ha : 0 < (z - ((2 * Real.cos p₁ : ℝ) : ℂ)).im := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz
    have hcos : 2 * Real.cos p₁ = 2 - 4 * Real.sin (p₁ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (p₁ / 2)
      rw [show 2 * (p₁ / 2) = p₁ by ring] at h1
      linarith [Real.sin_sq_add_cos_sq (p₁ / 2)]
    have h1 : z - ((2 * Real.cos p₁ : ℝ) : ℂ) - 2 =
        ((4 * Real.sin (p₁ / 2) ^ 2 : ℝ) : ℂ) + (z - 4) := by
      rw [hcos]; push_cast; ring
    have h2 : z - ((2 * Real.cos p₁ : ℝ) : ℂ) + 2 =
        ((4 * Real.sin (p₁ / 2) ^ 2 + 4 : ℝ) : ℂ) + (z - 4) := by
      rw [hcos]; push_cast; ring
    have h3 : (∫ p₂ in (0 : ℝ)..2 * π, (((symbol (p₁, p₂) : ℝ) : ℂ) - z)⁻¹) =
        ∫ p₂ in (0 : ℝ)..2 * π,
          (((2 * Real.cos p₂ : ℝ) : ℂ) - (z - ((2 * Real.cos p₁ : ℝ) : ℂ)))⁻¹ := by
      refine intervalIntegral.integral_congr fun p₂ _ => ?_
      simp only [symbol]
      congr 1
      push_cast
      ring
    rw [h3, freeDensity_cos_integral ha, h1, h2, hh]
  have houter : (∫ p₁ in (0 : ℝ)..2 * π, h (p₁ / 2)) = 4 * ∫ θ in (0 : ℝ)..π / 2, h θ := by
    rw [intervalIntegral.integral_comp_div h two_ne_zero, zero_div,
      show 2 * π / 2 = π by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hhc.intervalIntegrable 0 (π / 2))
        (hhc.intervalIntegrable (π / 2) π)]
    have hrefl : (∫ θ in π / 2..π, h θ) = ∫ θ in (0 : ℝ)..π / 2, h θ := by
      have h1 := intervalIntegral.integral_comp_sub_left h π (a := 0) (b := π / 2)
      rw [sub_zero, show π - π / 2 = π / 2 by ring] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hh, Real.sin_pi_sub]
    rw [hrefl, Complex.real_smul]
    push_cast
    ring
  have h0 : freeTorusAvg z = ((2 * π : ℂ) ^ 2)⁻¹ *
      ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π,
        (((symbol (p₁, p₂) : ℝ) : ℂ) - z)⁻¹ := rfl
  rw [h0, intervalIntegral.integral_congr (g := fun p₁ => -(2 * π) * h (p₁ / 2))
      (fun p₁ _ => hinner p₁), intervalIntegral.integral_const_mul, houter, hh]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-! ### Elementary integrals -/

/-- `∫₀^{π/2} cos θ / √(4 sin²θ + u) dθ = (log(2 + √(4 + u)) − (log u)/2)/2`. -/
private lemma freeDensity_J {u : ℂ} (hu : 0 < u.im) :
    (∫ θ in (0 : ℝ)..π / 2, (Real.cos θ : ℂ) * (𝔯[u, θ])⁻¹) =
      (Complex.log (2 + Complex.sqrt (4 + u)) - Complex.log u / 2) / 2 := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hlog : Complex.log (Complex.sqrt u) = Complex.log u / 2 := by
    have h : Complex.sqrt u = Complex.exp (Complex.log u / 2) := by
      rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hu0, div_eq_mul_inv]
    have him : (Complex.log u / 2).im = Complex.arg u / 2 := by
      rw [Complex.div_ofNat_im, Complex.log_im]
    rw [h, Complex.log_exp]
    · rw [him]; linarith [Complex.neg_pi_lt_arg u, Real.pi_pos]
    · rw [him]; linarith [Complex.arg_le_pi u, Real.pi_pos]
  have him : ∀ θ : ℝ, 0 < ((2 * Real.sin θ : ℝ) + 𝔯[u, θ]).im := by
    intro θ
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact (freeDensity_quadrant (by
      rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hu)).2
  have hd : ∀ θ : ℝ, HasDerivAt
      (fun θ : ℝ => Complex.log ((2 * Real.sin θ : ℝ) + 𝔯[u, θ]) / 2)
      ((Real.cos θ : ℂ) * (𝔯[u, θ])⁻¹) θ := by
    intro θ
    have h1 := (((Real.hasDerivAt_sin θ).const_mul 2).ofReal_comp.add
      (freeDensity_hasDerivAt_r hu θ)).clog_real
        (Complex.mem_slitPlane_iff.2 (Or.inr (him θ).ne'))
    refine (h1.div_const 2).congr_deriv ?_
    have h2 : ((2 * Real.sin θ : ℝ) : ℂ) + 𝔯[u, θ] ≠ 0 := fun h => by
      have := him θ
      rw [h] at this
      simp at this
    have h3 := freeDensity_r_ne hu θ
    rw [Pi.add_apply]
    push_cast at h2 h3 ⊢
    field_simp
    ring
  have hcont : Continuous fun θ => (Real.cos θ : ℂ) * (𝔯[u, θ])⁻¹ :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).mul
      ((freeDensity_cont_r hu).inv₀ (freeDensity_r_ne hu))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hcont.intervalIntegrable _ _)]
  have h1 : Complex.log ((2 * Real.sin (π / 2) : ℝ) + 𝔯[u, π / 2]) =
      Complex.log (2 + Complex.sqrt (4 + u)) := by
    rw [Real.sin_pi_div_two]; norm_num
  have h2 : Complex.log ((2 * Real.sin 0 : ℝ) + 𝔯[u, 0]) = Complex.log u / 2 := by
    rw [Real.sin_zero]; norm_num [hlog]
  rw [h1, h2]
  ring

/-- `0 ≤ (1 + sin²θ)^{-1/2} − cos θ ≤ sin²θ` where `0 ≤ cos θ`. -/
private lemma freeDensity_gap {θ : ℝ} (h : 0 ≤ Real.cos θ) :
    0 ≤ (Real.sqrt (1 + Real.sin θ ^ 2))⁻¹ - Real.cos θ ∧
      (Real.sqrt (1 + Real.sin θ ^ 2))⁻¹ - Real.cos θ ≤ Real.sin θ ^ 2 := by
  have hc := Real.sin_sq_add_cos_sq θ
  have hc' := Real.cos_le_one θ
  generalize Real.sin θ = s at *
  generalize Real.cos θ = c at *
  have hw1 : 1 ≤ Real.sqrt (1 + s ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hw2 : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (1 + s ^ 2) = w at *
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw1
  have hcw : c * w ≤ 1 := by
    have : (c * w) ^ 2 ≤ 1 := by
      rw [mul_pow, hw2]; nlinarith [sq_nonneg (s ^ 2)]
    nlinarith [mul_nonneg h hw0.le]
  have hc1 : 1 - s ^ 2 ≤ c := by nlinarith
  have hinv : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have hcinv : c ≤ w⁻¹ := by rwa [← one_div, le_div_iff₀ hw0]
  constructor <;> linarith

/-- The integrability of the integrand of the constant of §17.2. -/
private lemma freeDensity_K_integrable :
    IntervalIntegrable (fun θ => ((Real.sqrt (1 + Real.sin θ ^ 2))⁻¹ - Real.cos θ) /
      (4 * Real.sin θ)) volume 0 (π / 2) := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun θ hθ => ?_
  rw [uIoc_of_le (by positivity)] at hθ
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  obtain ⟨h1, h2⟩ := freeDensity_gap hc
  change ‖((Real.sqrt (1 + Real.sin θ ^ 2))⁻¹ - Real.cos θ) / (4 * Real.sin θ)‖ ≤ 1
  rw [Real.norm_of_nonneg (div_nonneg h1 (by positivity)), div_le_one (by positivity)]
  nlinarith [Real.sin_le_one θ]

/-- The constant of §17.2: `∫₀^{π/2} ((1 + sin²θ)^{-1/2} − cos θ)/(4 sin θ) dθ = (log 2)/8`. -/
private lemma freeDensity_K :
    (∫ θ in (0 : ℝ)..π / 2, ((Real.sqrt (1 + Real.sin θ ^ 2))⁻¹ - Real.cos θ) /
      (4 * Real.sin θ)) = Real.log 2 / 8 := by
  have hpos : ∀ θ : ℝ, 0 ≤ Real.cos θ →
      0 < Real.sqrt (1 + Real.sin θ ^ 2) + Real.cos θ := fun θ h => by
    have : 1 ≤ Real.sqrt (1 + Real.sin θ ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (Real.sin θ)])
    linarith
  have hcos : ∀ θ ∈ Icc 0 (π / 2), 0 ≤ Real.cos θ := fun θ hθ =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hG : ContinuousOn
      (fun θ => -Real.log (Real.sqrt (1 + Real.sin θ ^ 2) + Real.cos θ) / 4)
      (Icc 0 (π / 2)) := by
    refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.log ?_ ?_)) 4
    · exact (by fun_prop : Continuous fun θ => Real.sqrt (1 + Real.sin θ ^ 2) +
        Real.cos θ).continuousOn
    · exact fun θ hθ => (hpos θ (hcos θ hθ)).ne'
  have hd : ∀ θ ∈ Ioo 0 (π / 2), HasDerivAt
      (fun θ => -Real.log (Real.sqrt (1 + Real.sin θ ^ 2) + Real.cos θ) / 4)
      (((Real.sqrt (1 + Real.sin θ ^ 2))⁻¹ - Real.cos θ) / (4 * Real.sin θ)) θ := by
    intro θ hθ
    have hs : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hc := hcos θ (Ioo_subset_Icc_self hθ)
    have h0 : (0 : ℝ) < 1 + Real.sin θ ^ 2 := by positivity
    have hsq : HasDerivAt (fun θ : ℝ => 1 + Real.sin θ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      refine (((Real.hasDerivAt_sin θ).pow 2).const_add 1).congr_deriv ?_
      push_cast
      ring
    have h1 : HasDerivAt (fun θ : ℝ => Real.sqrt (1 + Real.sin θ ^ 2) + Real.cos θ)
        (2 * Real.sin θ * Real.cos θ / (2 * Real.sqrt (1 + Real.sin θ ^ 2)) + -Real.sin θ) θ :=
      HasDerivAt.add (HasDerivAt.sqrt hsq h0.ne') (Real.hasDerivAt_cos θ)
    refine (HasDerivAt.div_const (HasDerivAt.neg (HasDerivAt.log h1 (hpos θ hc).ne'))
      4).congr_deriv ?_
    have hw : Real.sqrt (1 + Real.sin θ ^ 2) ^ 2 = 1 + Real.sin θ ^ 2 := Real.sq_sqrt h0.le
    have hw0 : 0 < Real.sqrt (1 + Real.sin θ ^ 2) := Real.sqrt_pos.2 h0
    have hwc := hpos θ hc
    have hsc := Real.sin_sq_add_cos_sq θ
    generalize Real.sqrt (1 + Real.sin θ ^ 2) = w at *
    generalize Real.sin θ = s at *
    generalize Real.cos θ = c at *
    field_simp
    linear_combination w * hsc + c * hw
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hG hd
    freeDensity_K_integrable]
  have h2 : Real.sqrt (1 + 1 ^ 2) = Real.sqrt 2 := by norm_num
  have h1 : Real.sqrt (1 + 0 ^ 2) + 1 = 2 := by norm_num
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero, add_zero, h1, h2,
    Real.log_sqrt zero_le_two]
  ring

/-! ### The majorant of the logarithmic singularity -/

/-- The primitive of `x^{-1/2}`. -/
private lemma freeDensity_rpow_integral {t : ℝ} :
    (∫ x in (0 : ℝ)..t, x ^ (-(1 / 2) : ℝ)) = 2 * Real.sqrt t := by
  rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
  norm_num
  ring

/-- `∫₀^{π/2} |f|⁻¹ ≤ 12(1 + log(1/a))` if `|4 sin²θ − a| ≤ |f|²` and `0 < a ≤ 1`. -/
private lemma freeDensity_majorant {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {f : ℝ → ℂ}
    (hf : Continuous f) (h0 : ∀ θ, f θ ≠ 0)
    (hlow : ∀ θ, |4 * Real.sin θ ^ 2 - a| ≤ ‖f θ‖ ^ 2) :
    (∫ θ in (0 : ℝ)..π / 2, ‖f θ‖⁻¹) ≤ 12 * (1 + Real.log (1 / a)) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.sqrt a / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.arcsin b := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 / 2 := by
    have := Real.sqrt_le_one.2 ha1
    rw [hb]; linarith
  have hsin : Real.sin t = b := by rw [ht, Real.sin_arcsin (by linarith) (by linarith)]
  have ht0 : 0 < t := by rw [ht]; exact Real.arcsin_pos.2 hb0
  have ht6 : t ≤ π / 6 := by
    rw [ht, Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩, Real.sin_pi_div_six]
    exact hb1
  have hbt : b ≤ t := by rw [← hsin]; exact Real.sin_le ht0.le
  have hkey : ∀ θ ∈ Icc (0 : ℝ) (π / 2), |θ - t| * (θ + t) ≤ 2 * ‖f θ‖ ^ 2 := by
    intro θ ⟨h0θ, h1θ⟩
    have hdiff : |θ - t| / π ≤ |Real.sin θ - b| := by
      rw [← hsin, Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
      have h1 : |θ - t| / π ≤ |Real.sin ((θ - t) / 2)| := by
        have hle : |(θ - t) / 2| ≤ π / 2 := by
          rw [abs_le]; constructor <;> linarith
        have := Real.mul_abs_le_abs_sin hle
        rw [abs_div, abs_two] at this
        refine le_trans (le_of_eq ?_) this
        ring
      have h2 : 1 / 2 ≤ |Real.cos ((θ + t) / 2)| := by
        refine le_trans ?_ (le_abs_self _)
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have h3 := mul_le_mul h1 h2 (by norm_num) (abs_nonneg _)
      linarith
    have hadd : 2 / π * (θ + t) ≤ Real.sin θ + b := by
      have h1 := Real.mul_le_sin h0θ h1θ
      have h2 := Real.mul_le_sin ht0.le (by linarith : t ≤ π / 2)
      rw [hsin] at h2
      rw [mul_add]
      exact add_le_add h1 h2
    have hsθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0θ (by linarith)
    have hb2 : 4 * b ^ 2 = a := by rw [hb, div_pow, Real.sq_sqrt ha.le]; ring
    have hfac : |4 * Real.sin θ ^ 2 - a| = 4 * (|Real.sin θ - b| * (Real.sin θ + b)) := by
      rw [← hb2, show 4 * Real.sin θ ^ 2 - 4 * b ^ 2 =
        4 * ((Real.sin θ - b) * (Real.sin θ + b)) by ring, abs_mul, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ Real.sin θ + b), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hprod : |θ - t| / π * (2 / π * (θ + t)) ≤ |Real.sin θ - b| * (Real.sin θ + b) := by
      refine mul_le_mul hdiff hadd ?_ (abs_nonneg _)
      have : 0 ≤ θ + t := by linarith
      positivity
    have hc : 1 / 8 ≤ 2 / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hx : 0 ≤ |θ - t| * (θ + t) := mul_nonneg (abs_nonneg _) (by linarith)
    have h5 : |θ - t| * (θ + t) / 8 ≤ |θ - t| / π * (2 / π * (θ + t)) := by
      have := mul_le_mul_of_nonneg_right hc hx
      calc |θ - t| * (θ + t) / 8 = 1 / 8 * (|θ - t| * (θ + t)) := by ring
        _ ≤ 2 / π ^ 2 * (|θ - t| * (θ + t)) := this
        _ = |θ - t| / π * (2 / π * (θ + t)) := by ring
    have h6 := hlow θ
    rw [hfac] at h6
    linarith
  have hpos : ∀ θ, 0 < ‖f θ‖ := fun θ => norm_pos_iff.2 (h0 θ)
  have hnear : ∀ θ ∈ Icc (0 : ℝ) (π / 2), θ ≠ t →
      ‖f θ‖⁻¹ ≤ 2 / Real.sqrt t * |θ - t| ^ (-(1 / 2) : ℝ) := by
    intro θ hθ hne
    have hd : 0 < |θ - t| := abs_pos.2 (sub_ne_zero.2 hne)
    have h1 : |θ - t| * t ≤ (2 * ‖f θ‖) ^ 2 := by
      have h2 := hkey θ hθ
      have h3 : |θ - t| * t ≤ |θ - t| * (θ + t) :=
        mul_le_mul_of_nonneg_left (by linarith [hθ.1]) hd.le
      nlinarith [sq_nonneg ‖f θ‖]
    have h4 : Real.sqrt |θ - t| * Real.sqrt t ≤ 2 * ‖f θ‖ := by
      rw [← Real.sqrt_mul hd.le]
      exact (Real.sqrt_le_left (by positivity)).2 h1
    have h5 : 0 < Real.sqrt |θ - t| * Real.sqrt t :=
      mul_pos (Real.sqrt_pos.2 hd) (Real.sqrt_pos.2 ht0)
    have h6 : ‖f θ‖⁻¹ ≤ 2 * (Real.sqrt |θ - t| * Real.sqrt t)⁻¹ := by
      have h7 := inv_anti₀ h5 h4
      rw [mul_inv] at h7
      linarith
    refine h6.trans (le_of_eq ?_)
    rw [Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow]
    ring
  have hfar : ∀ θ ∈ Icc (2 * t) (π / 2), ‖f θ‖⁻¹ ≤ 4 * θ⁻¹ := by
    intro θ hθ
    have hθ0 : 0 < θ := by linarith [hθ.1]
    have h1 := hkey θ ⟨hθ0.le, hθ.2⟩
    rw [abs_of_nonneg (by linarith [hθ.1] : 0 ≤ θ - t)] at h1
    have h2 : θ / 2 * θ ≤ (θ - t) * (θ + t) :=
      mul_le_mul (by linarith [hθ.1]) (by linarith) hθ0.le (by linarith [hθ.1])
    have h3 : θ / 4 ≤ ‖f θ‖ :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 (by nlinarith)
    have h4 := inv_anti₀ (by positivity : 0 < θ / 4) h3
    rwa [inv_div, div_eq_mul_inv] at h4
  have hfi : ∀ x y : ℝ, IntervalIntegrable (fun θ => ‖f θ‖⁻¹) volume x y := fun x y =>
    (hf.norm.inv₀ fun θ => (hpos θ).ne').intervalIntegrable x y
  have hrp : ∀ x y : ℝ, IntervalIntegrable (fun x => x ^ (-(1 / 2) : ℝ)) volume x y :=
    fun x y => intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hne : ∀ x y : ℝ, ∀ᵐ θ ∂volume.restrict (Icc x y), θ ≠ t := fun x y =>
    ae_restrict_of_ae (Measure.ae_ne volume t)
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
  have h1 : (∫ θ in (0 : ℝ)..t, ‖f θ‖⁻¹) ≤ 4 := by
    have hg : IntervalIntegrable (fun θ => 2 / Real.sqrt t * (t - θ) ^ (-(1 / 2) : ℝ))
        volume 0 t := by
      have := (hrp t 0).comp_sub_left t
      rw [sub_self, sub_zero] at this
      exact this.const_mul _
    refine (intervalIntegral.integral_mono_ae_restrict ht0.le (hfi _ _) hg ?_).trans
      (le_of_eq ?_)
    · filter_upwards [hne 0 t, ae_restrict_mem measurableSet_Icc] with θ hθne hθ
      have h := hnear θ ⟨hθ.1, by linarith [hθ.2]⟩ hθne
      rwa [abs_sub_comm, abs_of_nonneg (by linarith [hθ.2] : 0 ≤ t - θ)] at h
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x => x ^ (-(1 / 2) : ℝ)) t, sub_self,
        sub_zero, freeDensity_rpow_integral]
      field_simp
      ring
  have h2 : (∫ θ in t..2 * t, ‖f θ‖⁻¹) ≤ 4 := by
    have hg : IntervalIntegrable (fun θ => 2 / Real.sqrt t * (θ - t) ^ (-(1 / 2) : ℝ))
        volume t (2 * t) := by
      have := (hrp 0 t).comp_sub_right t
      rw [zero_add, ← two_mul] at this
      exact this.const_mul _
    refine (intervalIntegral.integral_mono_ae_restrict (by linarith) (hfi _ _) hg ?_).trans
      (le_of_eq ?_)
    · filter_upwards [hne t (2 * t), ae_restrict_mem measurableSet_Icc] with θ hθne hθ
      have h := hnear θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθne
      rwa [abs_of_nonneg (by linarith [hθ.1] : 0 ≤ θ - t)] at h
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x => x ^ (-(1 / 2) : ℝ)) t, sub_self,
        show 2 * t - t = t by ring, freeDensity_rpow_integral]
      field_simp
      ring
  have h3 : (∫ θ in 2 * t..π / 2, ‖f θ‖⁻¹) ≤ 4 * Real.log (π / 2 / (2 * t)) := by
    have h2t : 0 < 2 * t := by positivity
    have hle : 2 * t ≤ π / 2 := by linarith
    have hg : IntervalIntegrable (fun θ : ℝ => 4 * θ⁻¹) volume (2 * t) (π / 2) := by
      refine (intervalIntegral.intervalIntegrable_inv (fun x hx => ?_)
        continuousOn_id).const_mul 4
      rw [uIcc_of_le hle] at hx
      exact (lt_of_lt_of_le h2t hx.1).ne'
    refine (intervalIntegral.integral_mono_on hle (hfi _ _) hg hfar).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h2t (by positivity)]
  have h4 : Real.log (π / 2 / (2 * t)) ≤ Real.log 2 + Real.log (1 / a) / 2 := by
    have h5 : π / 2 / (2 * t) ≤ 2 / Real.sqrt a := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsa]
      have : Real.sqrt a ≤ 2 * t := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hπ.le]
    refine (Real.log_le_log (by positivity) h5).trans (le_of_eq ?_)
    rw [Real.log_div two_ne_zero hsa.ne', Real.log_sqrt ha.le, one_div, Real.log_inv]
    ring
  have h6 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rwa [le_div_iff₀ ha, one_mul])
  have h7 := Real.log_two_lt_d9
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (2 * t)) (hfi (2 * t) (π / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hfi 0 t) (hfi t (2 * t))]
  linarith

/-- The majorant for `𝔯` with `a = ‖u‖`. -/
private lemma freeDensity_majorant_r {u : ℂ} (hu : 0 < u.im) (hu1 : ‖u‖ ≤ 1) :
    (∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹) ≤ 12 * (1 + Real.log (1 / ‖u‖)) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  refine freeDensity_majorant (f := fun θ => 𝔯[u, θ]) (norm_pos_iff.2 hu0) hu1
    (freeDensity_cont_r hu) (freeDensity_r_ne hu) fun θ => ?_
  rw [freeDensity_normSq]
  have h := abs_norm_sub_norm_le (((4 * Real.sin θ ^ 2 : ℝ)) : ℂ) (-u)
  rwa [norm_neg, sub_neg_eq_add, Complex.norm_of_nonneg (by positivity)] at h

/-! ### The expansion -/

/-- The bound `‖𝔮⁻¹‖ ≤ 3/5` for `‖u‖ ≤ 1/2`. -/
private lemma freeDensity_q_bound {u : ℂ} (hu1 : ‖u‖ ≤ 1 / 2) (θ : ℝ) :
    ‖(𝔮[u, θ])⁻¹‖ ≤ 3 / 5 := by
  have h : (5 / 3 : ℝ) ^ 2 ≤ ‖((4 * Real.sin θ ^ 2 + 4 : ℝ) : ℂ) + u‖ := by
    have h1 := norm_sub_norm_le (((4 * Real.sin θ ^ 2 + 4 : ℝ)) : ℂ) (-u)
    rw [norm_neg, sub_neg_eq_add, Complex.norm_of_nonneg (by positivity)] at h1
    nlinarith [sq_nonneg (Real.sin θ)]
  exact (freeDensity_inv_le (by norm_num) h).trans (by norm_num)

/-- The integral of `freeDensity_repr` against its leading terms, for `‖u‖ ≤ 1/2`. -/
private lemma freeDensity_I_expansion {u : ℂ} (hu : 0 < u.im) (hu1 : ‖u‖ ≤ 1 / 2) :
    ‖(∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ] * 𝔮[u, θ])⁻¹) -
        (Complex.log (2 + Complex.sqrt (4 + u)) - Complex.log u / 2) / 4 -
        (Real.log 2 / 8 : ℝ)‖ ≤
      ‖u‖ * ∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹ := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun θ =>
    ((Real.sqrt (1 + Real.sin θ ^ 2))⁻¹ - Real.cos θ) / (4 * Real.sin θ) := ⟨_, rfl⟩
  have hr := freeDensity_cont_r hu
  have hq := freeDensity_cont_q hu
  have hI1 : IntervalIntegrable (fun θ => (𝔯[u, θ] * 𝔮[u, θ])⁻¹) volume 0 (π / 2) :=
    ((hr.mul hq).inv₀ fun θ => mul_ne_zero (freeDensity_r_ne hu θ)
      (freeDensity_q_ne hu θ)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ => (Real.cos θ : ℂ) * (𝔯[u, θ])⁻¹ / 2)
      volume 0 (π / 2) :=
    (((Complex.continuous_ofReal.comp Real.continuous_cos).mul
      (hr.inv₀ (freeDensity_r_ne hu))).div_const 2).intervalIntegrable _ _
  have hI3 : IntervalIntegrable (fun θ => (k θ : ℂ)) volume 0 (π / 2) := by
    rw [hk]
    exact ⟨MeasureTheory.Integrable.ofReal freeDensity_K_integrable.1,
      MeasureTheory.Integrable.ofReal freeDensity_K_integrable.2⟩
  have hsplit : (∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ] * 𝔮[u, θ])⁻¹) -
        (Complex.log (2 + Complex.sqrt (4 + u)) - Complex.log u / 2) / 4 -
        (Real.log 2 / 8 : ℝ) =
      ∫ θ in (0 : ℝ)..π / 2,
        ((𝔯[u, θ] * 𝔮[u, θ])⁻¹ - (Real.cos θ : ℂ) * (𝔯[u, θ])⁻¹ / 2 - (k θ : ℂ)) := by
    rw [intervalIntegral.integral_sub (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_div, freeDensity_J hu, intervalIntegral.integral_ofReal, hk,
      freeDensity_K]
    ring
  rw [hsplit, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) ?_
    ((hr.norm.inv₀ fun θ => norm_ne_zero_iff.2
      (freeDensity_r_ne hu θ)).intervalIntegrable _ _ |>.const_mul ‖u‖)
  refine Eventually.of_forall fun θ hθ => ?_
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  obtain ⟨hg1, hg2⟩ := freeDensity_gap hc
  have hr0 := freeDensity_r_ne hu θ
  have hq0 := freeDensity_q_ne hu θ
  have hr2 : 𝔯[u, θ] ^ 2 = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) + u := freeDensity_sq _
  have hq2 : 𝔮[u, θ] ^ 2 = ((4 * Real.sin θ ^ 2 + 4 : ℝ) : ℂ) + u := freeDensity_sq _
  have hrre : 0 ≤ (𝔯[u, θ]).re := (freeDensity_quadrant (by
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hu)).1.le
  have hqre : 0 ≤ (𝔮[u, θ]).re := (freeDensity_quadrant (by
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hu)).1.le
  have hqi := freeDensity_q_bound hu1 θ
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt (1 + Real.sin θ ^ 2) := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hw]; exact Real.one_le_sqrt.2 (by nlinarith)
  have hw2 : w ^ 2 = 1 + Real.sin θ ^ 2 := by rw [hw]; exact Real.sq_sqrt (by positivity)
  rw [← hw] at hg1 hg2
  have hkθ : k θ = (w⁻¹ - Real.cos θ) / (4 * Real.sin θ) := by rw [hk, hw]
  rw [hkθ]
  generalize 𝔯[u, θ] = r at *
  generalize 𝔮[u, θ] = q at *
  generalize Real.sin θ = s at *
  generalize Real.cos θ = c at *
  have hw0 : 0 < w := by linarith
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hdec : (r * q)⁻¹ - (c : ℂ) * r⁻¹ / 2 - (((w⁻¹ - c) / (4 * s) : ℝ) : ℂ) =
      r⁻¹ * (q⁻¹ - ((2 * w : ℝ) : ℂ)⁻¹) +
        (((w⁻¹ - c) / 2 : ℝ) : ℂ) * (r⁻¹ - ((2 * s : ℝ) : ℂ)⁻¹) := by
    push_cast
    field_simp
    ring
  have hrn : 0 < ‖r‖ := norm_pos_iff.2 hr0
  have h1 : ‖q⁻¹ - ((2 * w : ℝ) : ℂ)⁻¹‖ ≤ ‖u‖ / 4 := by
    have h2w : ((2 * w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * w : ℝ) ≠ 0)
    have h3 : (((2 * w : ℝ) : ℂ) - q) * (((2 * w : ℝ) : ℂ) + q) = -u := by
      have : ((2 * w : ℝ) : ℂ) ^ 2 = ((4 * s ^ 2 + 4 : ℝ) : ℂ) := by
        exact_mod_cast (show (2 * w) ^ 2 = 4 * s ^ 2 + 4 by rw [mul_pow, hw2]; ring)
      linear_combination this - hq2
    have h4 : 2 ≤ ‖((2 * w : ℝ) : ℂ) + q‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    have h5 : ‖((2 * w : ℝ) : ℂ) - q‖ ≤ ‖u‖ / 2 := by
      have h6 := congrArg norm h3
      rw [norm_mul, norm_neg] at h6
      nlinarith [norm_nonneg (((2 * w : ℝ) : ℂ) - q)]
    have h7 : q⁻¹ - ((2 * w : ℝ) : ℂ)⁻¹ =
        (((2 * w : ℝ) : ℂ) - q) * q⁻¹ * ((2 * w : ℝ) : ℂ)⁻¹ := by
      field_simp
    have h8 : ‖((2 * w : ℝ) : ℂ)⁻¹‖ ≤ 1 / 2 := by
      rw [norm_inv, Complex.norm_of_nonneg (by positivity), one_div]
      exact inv_anti₀ two_pos (by linarith)
    rw [h7, norm_mul, norm_mul]
    calc ‖((2 * w : ℝ) : ℂ) - q‖ * ‖q⁻¹‖ * ‖((2 * w : ℝ) : ℂ)⁻¹‖
        ≤ ‖u‖ / 2 * (3 / 5) * (1 / 2) := by
          refine mul_le_mul (mul_le_mul h5 hqi (norm_nonneg _) (by positivity)) h8
            (norm_nonneg _) (by positivity)
      _ ≤ ‖u‖ / 4 := by linarith [norm_nonneg u]
  have h2 : ‖r⁻¹ - ((2 * s : ℝ) : ℂ)⁻¹‖ ≤ ‖u‖ / (4 * s ^ 2 * ‖r‖) := by
    have h2s : ((2 * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * s : ℝ) ≠ 0)
    have h3 : (((2 * s : ℝ) : ℂ) - r) * (((2 * s : ℝ) : ℂ) + r) = -u := by
      have : ((2 * s : ℝ) : ℂ) ^ 2 = ((4 * s ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast (show (2 * s) ^ 2 = 4 * s ^ 2 by ring)
      linear_combination this - hr2
    have h4 : 2 * s ≤ ‖((2 * s : ℝ) : ℂ) + r‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    have h5 : ‖((2 * s : ℝ) : ℂ) - r‖ ≤ ‖u‖ / (2 * s) := by
      have h6 := congrArg norm h3
      rw [norm_mul, norm_neg] at h6
      rw [le_div_iff₀ (by positivity), ← h6]
      exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    have h7 : r⁻¹ - ((2 * s : ℝ) : ℂ)⁻¹ =
        (((2 * s : ℝ) : ℂ) - r) * r⁻¹ * ((2 * s : ℝ) : ℂ)⁻¹ := by
      field_simp
    rw [h7, norm_mul, norm_mul, norm_inv r, norm_inv, Complex.norm_of_nonneg
      (by positivity : (0 : ℝ) ≤ 2 * s)]
    calc ‖((2 * s : ℝ) : ℂ) - r‖ * ‖r‖⁻¹ * (2 * s)⁻¹
        ≤ ‖u‖ / (2 * s) * ‖r‖⁻¹ * (2 * s)⁻¹ := by gcongr
      _ = ‖u‖ / (4 * s ^ 2 * ‖r‖) := by field_simp; ring
  have h9 : ‖(((w⁻¹ - c) / 2 : ℝ) : ℂ)‖ ≤ s ^ 2 / 2 := by
    rw [Complex.norm_of_nonneg (by linarith)]; linarith
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_inv r]
  have h10 : ‖r‖⁻¹ * ‖q⁻¹ - ((2 * w : ℝ) : ℂ)⁻¹‖ ≤ ‖r‖⁻¹ * (‖u‖ / 4) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h11 : ‖(((w⁻¹ - c) / 2 : ℝ) : ℂ)‖ * ‖r⁻¹ - ((2 * s : ℝ) : ℂ)⁻¹‖ ≤
      s ^ 2 / 2 * (‖u‖ / (4 * s ^ 2 * ‖r‖)) :=
    mul_le_mul h9 h2 (norm_nonneg _) (by positivity)
  have h12 : s ^ 2 / 2 * (‖u‖ / (4 * s ^ 2 * ‖r‖)) = ‖r‖⁻¹ * (‖u‖ / 8) := by
    field_simp
    ring
  have h13 : 0 ≤ ‖u‖ * ‖r‖⁻¹ := by positivity
  linarith

/-- The expansion of §17.2 on `‖4 − z‖ ≤ 1/2`, with the constant `10`. -/
private lemma freeDensity_expansion_half {z : ℂ} (hz : 0 < z.im) (h : ‖(4 : ℂ) - z‖ ≤ 1 / 2) :
    ‖freeTorusAvg z - ((1 / (4 * π) : ℝ) : ℂ) *
        (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I)‖ ≤
      10 * (‖(4 : ℂ) - z‖ * (1 + Real.log (1 / ‖(4 : ℂ) - z‖))) := by
  have hu : 0 < (z - 4).im := by simpa using hz
  have hnorm : ‖(4 : ℂ) - z‖ = ‖z - 4‖ := norm_sub_rev _ _
  have hlog : Complex.log (4 - z) = Complex.log (z - 4) - (π : ℂ) * Complex.I := by
    rw [show (4 : ℂ) - z = -(z - 4) by ring]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.log_re, Complex.log_re, norm_neg]
      simp
    · rw [Complex.sub_im, Complex.log_im, Complex.log_im,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]
      simp
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hrepr := freeDensity_repr hz
  rw [hnorm] at h ⊢
  rw [hlog, hrepr, h32]
  generalize z - 4 = u at *
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hℓ : 0 ≤ Real.log (1 / ‖u‖) :=
    Real.log_nonneg (by rw [le_div_iff₀ hn]; linarith)
  have hE := (freeDensity_I_expansion hu h).trans (mul_le_mul_of_nonneg_left
    (freeDensity_majorant_r hu (by linarith)) (norm_nonneg u))
  have hL : ‖Complex.log (2 + Complex.sqrt (4 + u)) - (Real.log 4 : ℂ)‖ ≤ ‖u‖ := by
    obtain ⟨d, hd⟩ : ∃ d : ℂ, d = (Complex.sqrt (4 + u) - 2) / 4 := ⟨_, rfl⟩
    have hre : 0 ≤ (Complex.sqrt (4 + u)).re :=
      (freeDensity_quadrant (by simpa using hu)).1.le
    have hdn : ‖d‖ ≤ ‖u‖ / 8 := by
      have h1 : (Complex.sqrt (4 + u) - 2) * (Complex.sqrt (4 + u) + 2) = u := by
        linear_combination freeDensity_sq (4 + u)
      have h2 : 2 ≤ ‖Complex.sqrt (4 + u) + 2‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [Complex.add_re, Complex.re_ofNat]; linarith
      have h3 := congrArg norm h1
      rw [norm_mul] at h3
      rw [hd, norm_div, Complex.norm_ofNat]
      nlinarith [norm_nonneg (Complex.sqrt (4 + u) - 2)]
    have hd2 : ‖d‖ ≤ 1 / 2 := by linarith
    have hd0 : (1 : ℂ) + d ≠ 0 := fun h0 => by
      have : d = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hd2
      norm_num at hd2
    have h4d : 2 + Complex.sqrt (4 + u) = ((4 : ℝ) : ℂ) * (1 + d) := by
      rw [hd]; push_cast; ring
    rw [h4d, Complex.log_ofReal_mul (by norm_num) hd0, add_sub_cancel_left]
    exact (Complex.norm_log_one_add_half_le_self hd2).trans (by linarith)
  generalize (∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ] * 𝔮[u, θ])⁻¹) = I at *
  generalize Complex.log (2 + Complex.sqrt (4 + u)) = L at *
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hid : -(2 / π : ℂ) * I - ((1 / (4 * π) : ℝ) : ℂ) *
        (Complex.log u - (π : ℂ) * Complex.I - ((5 * Real.log 2 : ℝ) : ℂ) +
          (π : ℂ) * Complex.I) =
      -((2 / π : ℝ) : ℂ) * (I - (L - Complex.log u / 2) / 4 - ((Real.log 2 / 8 : ℝ) : ℂ)) -
        ((1 / (2 * π) : ℝ) : ℂ) * (L - (Real.log 4 : ℂ)) := by
    rw [h4]
    push_cast
    field_simp
    ring
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / π),
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * π))]
  have h1 : 2 / π ≤ 2 / 3 := by
    gcongr; exact Real.pi_gt_three.le
  have h2 : 1 / (2 * π) ≤ 1 / 6 := by
    gcongr; linarith [Real.pi_gt_three]
  have h3 := mul_le_mul h1 hE (norm_nonneg _) (by norm_num)
  have h5 := mul_le_mul h2 hL (norm_nonneg _) (by norm_num)
  have h6 : 0 ≤ ‖u‖ * Real.log (1 / ‖u‖) := mul_nonneg hn.le hℓ
  nlinarith

/-! ### The derivative -/

/-- Differentiation of the integral of `freeDensity_repr` under the integral sign. -/
private lemma freeDensity_hasDerivAt {u : ℂ} (hu : 0 < u.im) :
    HasDerivAt (fun v : ℂ => ∫ θ in (0 : ℝ)..π / 2, (𝔯[v, θ] * 𝔮[v, θ])⁻¹)
      (∫ θ in (0 : ℝ)..π / 2,
        -((𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹ + (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3) / 2) u := by
  have hη : 0 < u.im / 2 := by linarith
  have him : ∀ v ∈ Metric.ball u (u.im / 2), u.im / 2 < v.im := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have h := (Complex.abs_im_le_norm (v - u)).trans_lt hv
    rw [Complex.sub_im, abs_lt] at h
    linarith [h.1]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Real.sqrt (u.im / 2))⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hinv : ∀ v ∈ Metric.ball u (u.im / 2), ∀ t : ℝ,
      ‖(Complex.sqrt ((t : ℂ) + v))⁻¹‖ ≤ m := by
    intro v hv t
    rw [hm]
    refine freeDensity_inv_le (Real.sqrt_pos.2 hη) ?_
    rw [Real.sq_sqrt hη.le]
    refine le_trans (him v hv).le (le_trans (le_of_eq ?_) (Complex.im_le_norm _))
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
  have hpos : ∀ v ∈ Metric.ball u (u.im / 2), 0 < v.im := fun v hv => hη.trans (him v hv)
  have hcont : ∀ v : ℂ, 0 < v.im → Continuous fun θ => (𝔯[v, θ] * 𝔮[v, θ])⁻¹ := fun v hv =>
    ((freeDensity_cont_r hv).mul (freeDensity_cont_q hv)).inv₀
      fun θ => mul_ne_zero (freeDensity_r_ne hv θ) (freeDensity_q_ne hv θ)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := π / 2) (x₀ := u) (s := Metric.ball u (u.im / 2))
    (F := fun (v : ℂ) (θ : ℝ) => (𝔯[v, θ] * 𝔮[v, θ])⁻¹)
    (F' := fun (v : ℂ) (θ : ℝ) =>
      -((𝔯[v, θ])⁻¹ ^ 3 * (𝔮[v, θ])⁻¹ + (𝔯[v, θ])⁻¹ * (𝔮[v, θ])⁻¹ ^ 3) / 2)
    (bound := fun _ => m ^ 4) (Metric.ball_mem_nhds u hη) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds u hη] with v hv
    exact (hcont v (hpos v hv)).aestronglyMeasurable
  · exact (hcont u hu).intervalIntegrable _ _
  · have h1 := (freeDensity_cont_r hu).inv₀ (freeDensity_r_ne hu)
    have h2 := (freeDensity_cont_q hu).inv₀ (freeDensity_q_ne hu)
    exact ((((h1.pow 3).mul h2).add (h1.mul (h2.pow 3))).neg.div_const 2).aestronglyMeasurable
  · refine Eventually.of_forall fun θ _ v hv => ?_
    have h1 : ‖(𝔯[v, θ])⁻¹‖ ≤ m := hinv v hv _
    have h2 : ‖(𝔮[v, θ])⁻¹‖ ≤ m := hinv v hv _
    have h3 : ‖(𝔯[v, θ])⁻¹ ^ 3 * (𝔮[v, θ])⁻¹‖ ≤ m ^ 4 := by
      rw [norm_mul, norm_pow, pow_succ m 3]
      gcongr
    have h4 : ‖(𝔯[v, θ])⁻¹ * (𝔮[v, θ])⁻¹ ^ 3‖ ≤ m ^ 4 := by
      rw [norm_mul, norm_pow, pow_succ' m 3]
      gcongr
    rw [norm_div, norm_neg, Complex.norm_two, div_le_iff₀ two_pos]
    exact (norm_add_le _ _).trans (by linarith)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun θ _ v hv => ?_
    have hv' := hpos v hv
    have hr0 := freeDensity_r_ne hv' θ
    have hq0 := freeDensity_q_ne hv' θ
    have hd : ∀ t : ℝ, HasDerivAt (fun v : ℂ => Complex.sqrt ((t : ℂ) + v))
        (2 * Complex.sqrt ((t : ℂ) + v))⁻¹ v := fun t =>
      (freeDensity_hasDerivAt_sqrt (x := (t : ℂ) + v)
        (by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hv')).comp_const_add _ _
    have h := ((hd (4 * Real.sin θ ^ 2)).mul (hd (4 * Real.sin θ ^ 2 + 4))).inv
      (mul_ne_zero hr0 hq0)
    refine h.congr_deriv ?_
    rw [Pi.mul_apply]
    generalize 𝔯[v, θ] = r at *
    generalize 𝔮[v, θ] = q at *
    field_simp

/-- The integration by parts on `[0, π/6]` behind `F_∞′` near the edge (§17.2). -/
private lemma freeDensity_parts {u : ℂ} (hu : 0 < u.im) (hu1 : ‖u‖ ≤ 1 / 2) :
    ‖u * (∫ θ in (0 : ℝ)..π / 6, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹) - 1 / 4‖ ≤
      ‖u‖ * (2 + ∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹) := by
  have hπ := Real.pi_pos
  have hr := freeDensity_cont_r hu
  have hq := freeDensity_cont_q hu
  have hri := hr.inv₀ (freeDensity_r_ne hu)
  have hqi := hq.inv₀ (freeDensity_q_ne hu)
  have hcos : ∀ θ ∈ uIcc (0 : ℝ) (π / 6), 4 / 5 ≤ Real.cos θ ∧ 3 / 4 ≤ Real.cos θ ^ 2 := by
    intro θ hθ
    rw [uIcc_of_le (by positivity)] at hθ
    have h1 : Real.cos (π / 6) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith) hθ.2
    rw [Real.cos_pi_div_six] at h1
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    constructor
    · linarith
    · nlinarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun θ => (𝔮[u, θ])⁻¹ * ((Real.cos θ : ℂ))⁻¹ := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ → ℂ, h' = fun θ => (Real.sin θ : ℂ) *
      ((𝔮[u, θ])⁻¹ * (((Real.cos θ : ℂ))⁻¹) ^ 2 - 4 * (𝔮[u, θ])⁻¹ ^ 3) := ⟨_, rfl⟩
  have hc0 : ∀ θ ∈ uIcc (0 : ℝ) (π / 6), (Real.cos θ : ℂ) ≠ 0 := fun θ hθ => by
    exact_mod_cast (show Real.cos θ ≠ 0 by linarith [(hcos θ hθ).1])
  have hhd : ∀ θ ∈ uIcc (0 : ℝ) (π / 6), HasDerivAt h (h' θ) θ := by
    intro θ hθ
    have h1 := ((freeDensity_hasDerivAt_q hu θ).inv (freeDensity_q_ne hu θ)).mul
      ((Real.hasDerivAt_cos θ).ofReal_comp.inv (hc0 θ hθ))
    rw [hh]
    refine h1.congr_deriv ?_
    rw [hh']
    have h2 := hc0 θ hθ
    have h3 := freeDensity_q_ne hu θ
    simp only [Pi.inv_apply]
    push_cast at h2 h3 ⊢
    field_simp
    ring
  have hh'c : ContinuousOn h' (uIcc 0 (π / 6)) := by
    rw [hh']
    have h1 : ContinuousOn (fun θ : ℝ => ((Real.cos θ : ℂ))⁻¹) (uIcc 0 (π / 6)) :=
      (Complex.continuous_ofReal.comp Real.continuous_cos).continuousOn.inv₀ hc0
    exact (Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn.mul
      ((hqi.continuousOn.mul (h1.pow 2)).sub (continuousOn_const.mul (hqi.pow 3).continuousOn))
  have hsr : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹)
      (u * (Real.cos θ : ℂ) * (𝔯[u, θ])⁻¹ ^ 3) θ := by
    intro θ
    have h1 := (Real.hasDerivAt_sin θ).ofReal_comp.mul
      ((freeDensity_hasDerivAt_r hu θ).inv (freeDensity_r_ne hu θ))
    refine h1.congr_deriv ?_
    have h2 := freeDensity_r_ne hu θ
    have h3 : 𝔯[u, θ] ^ 2 = 4 * (Real.sin θ : ℂ) ^ 2 + u := by
      rw [freeDensity_sq]; push_cast; ring
    simp only [Pi.inv_apply]
    generalize 𝔯[u, θ] = r at *
    field_simp
    linear_combination (Real.cos θ : ℂ) * h3
  have hsrc : Continuous fun θ : ℝ => (Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹ :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).mul hri
  have hgc : Continuous fun θ => (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹ := (hri.pow 3).mul hqi
  have hI1 : IntervalIntegrable (fun θ => h' θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹))
      volume 0 (π / 6) := (hh'c.mul hsrc.continuousOn).intervalIntegrable
  have hI2 : IntervalIntegrable h' volume 0 (π / 6) := hh'c.intervalIntegrable
  have hI3 : IntervalIntegrable (fun θ => u * ((𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹))
      volume 0 (π / 6) := (continuous_const.mul hgc).intervalIntegrable _ _
  have hparts : (∫ θ in (0 : ℝ)..π / 6, h' θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹)) +
      u * (∫ θ in (0 : ℝ)..π / 6, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹) =
      h (π / 6) * ((Real.sin (π / 6) : ℂ) * (𝔯[u, π / 6])⁻¹) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1 hI3]
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (π / 6), HasDerivAt
        (fun θ => h θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹))
        (h' θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹) +
          u * ((𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹)) θ := by
      intro θ hθ
      refine ((hhd θ hθ).mul (hsr θ)).congr_deriv ?_
      have h2 := hc0 θ hθ
      rw [hh]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hI1.add hI3)]
    simp [Real.sin_zero]
  have hftc : (∫ θ in (0 : ℝ)..π / 6, h' θ) = h (π / 6) - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hI2
  have hsplit : (∫ θ in (0 : ℝ)..π / 6, h' θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹ - 1 / 2)) =
      (∫ θ in (0 : ℝ)..π / 6, h' θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹)) -
        (h (π / 6) - h 0) / 2 := by
    rw [← hftc, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub hI1 (hI2.div_const 2)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    ring
  have h6 : Real.sin (π / 6) = 1 / 2 := Real.sin_pi_div_six
  have h0eq : h 0 = (Complex.sqrt (4 + u))⁻¹ := by
    rw [hh]; simp
  have hid : u * (∫ θ in (0 : ℝ)..π / 6, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹) - 1 / 4 =
      h (π / 6) * (((𝔯[u, π / 6])⁻¹ - 1) / 2) + (h 0 / 2 - 1 / 4) -
        ∫ θ in (0 : ℝ)..π / 6, h' θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹ - 1 / 2) := by
    rw [hsplit, h6]
    rw [h6] at hparts
    push_cast at hparts ⊢
    linear_combination hparts
  have hr6 : 𝔯[u, π / 6] = Complex.sqrt (1 + u) := by
    rw [h6]; norm_num
  have hqb : ∀ θ : ℝ, ‖(𝔮[u, θ])⁻¹‖ ≤ 3 / 5 := freeDensity_q_bound hu1
  have hA : ‖h (π / 6)‖ ≤ 1 := by
    have h1 := (hcos (π / 6) right_mem_uIcc).1
    rw [hh]
    change ‖(𝔮[u, π / 6])⁻¹ * ((Real.cos (π / 6) : ℂ))⁻¹‖ ≤ 1
    rw [norm_mul, norm_inv (Real.cos (π / 6) : ℂ), Complex.norm_of_nonneg (by linarith)]
    have h2 : (Real.cos (π / 6))⁻¹ ≤ 5 / 4 :=
      (inv_anti₀ (by norm_num) h1).trans (by norm_num)
    have h3 := mul_le_mul (hqb (π / 6)) h2 (inv_nonneg.2 (by linarith)) (by norm_num)
    linarith
  have hB : ‖((𝔯[u, π / 6])⁻¹ - 1) / 2‖ ≤ ‖u‖ := by
    rw [hr6]
    have hu' : 0 < (1 + u).im := by simpa using hu
    have h1 : (1 - Complex.sqrt (1 + u)) * (1 + Complex.sqrt (1 + u)) = -u := by
      linear_combination -freeDensity_sq (1 + u)
    have h2 : 1 ≤ ‖1 + Complex.sqrt (1 + u)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.one_re]
      linarith [(freeDensity_quadrant hu').1]
    have h3 : ‖1 - Complex.sqrt (1 + u)‖ ≤ ‖u‖ := by
      have h4 := congrArg norm h1
      rw [norm_mul, norm_neg] at h4
      nlinarith [norm_nonneg (1 - Complex.sqrt (1 + u))]
    have h5 : ‖(Complex.sqrt (1 + u))⁻¹‖ ≤ 2 := by
      have h6' : (1 / 2 : ℝ) ^ 2 ≤ ‖1 + u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-u)
        rw [norm_neg, sub_neg_eq_add, norm_one] at this
        nlinarith
      exact (freeDensity_inv_le (by norm_num) h6').trans (by norm_num)
    have h7 : (Complex.sqrt (1 + u))⁻¹ - 1 =
        (1 - Complex.sqrt (1 + u)) * (Complex.sqrt (1 + u))⁻¹ := by
      have := freeDensity_ne hu'
      field_simp
    rw [norm_div, Complex.norm_two, h7, norm_mul, div_le_iff₀ two_pos]
    calc ‖1 - Complex.sqrt (1 + u)‖ * ‖(Complex.sqrt (1 + u))⁻¹‖ ≤ ‖u‖ * 2 := by
          exact mul_le_mul h3 h5 (norm_nonneg _) (norm_nonneg _)
      _ = ‖u‖ * 2 := rfl
  have hC : ‖h 0 / 2 - 1 / 4‖ ≤ ‖u‖ := by
    rw [h0eq]
    have hu' : 0 < (4 + u).im := by simpa using hu
    have h1 : (2 - Complex.sqrt (4 + u)) * (2 + Complex.sqrt (4 + u)) = -u := by
      linear_combination -freeDensity_sq (4 + u)
    have h2 : 2 ≤ ‖2 + Complex.sqrt (4 + u)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.re_ofNat]
      linarith [(freeDensity_quadrant hu').1]
    have h3 : ‖2 - Complex.sqrt (4 + u)‖ ≤ ‖u‖ := by
      have h4 := congrArg norm h1
      rw [norm_mul, norm_neg] at h4
      nlinarith [norm_nonneg (2 - Complex.sqrt (4 + u))]
    have h5 : ‖(Complex.sqrt (4 + u))⁻¹‖ ≤ 1 := by
      have h6' : (1 : ℝ) ^ 2 ≤ ‖4 + u‖ := by
        have := norm_sub_norm_le (4 : ℂ) (-u)
        rw [norm_neg, sub_neg_eq_add, Complex.norm_ofNat] at this
        nlinarith
      exact (freeDensity_inv_le one_pos h6').trans (by norm_num)
    have h7 : (Complex.sqrt (4 + u))⁻¹ / 2 - 1 / 4 =
        (2 - Complex.sqrt (4 + u)) * (Complex.sqrt (4 + u))⁻¹ / 4 := by
      have := freeDensity_ne hu'
      field_simp
      ring
    rw [h7, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    calc ‖2 - Complex.sqrt (4 + u)‖ * ‖(Complex.sqrt (4 + u))⁻¹‖ ≤ ‖u‖ * 1 :=
          mul_le_mul h3 h5 (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖u‖ * 4 := by linarith [norm_nonneg u]
  have hD : ‖∫ θ in (0 : ℝ)..π / 6, h' θ * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹ - 1 / 2)‖ ≤
      ‖u‖ * ∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹ := by
    have hni : ∀ x y : ℝ, IntervalIntegrable (fun θ => ‖𝔯[u, θ]‖⁻¹) volume x y := fun x y =>
      (hr.norm.inv₀ fun θ => norm_ne_zero_iff.2
        (freeDensity_r_ne hu θ)).intervalIntegrable x y
    have h1 : (∫ θ in (0 : ℝ)..π / 6, ‖𝔯[u, θ]‖⁻¹) ≤
        ∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hni 0 (π / 6))
        (hni (π / 6) (π / 2))]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith)
        fun θ _ => inv_nonneg.2 (norm_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) ?_
      ((hni _ _).const_mul _)
    refine Eventually.of_forall fun θ hθ => ?_
    have hθ' : θ ∈ uIcc (0 : ℝ) (π / 6) := by
      rw [uIcc_of_le (by positivity)]; exact ⟨hθ.1.le, hθ.2⟩
    have hs : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hc := hcos θ hθ'
    have hr0 := freeDensity_r_ne hu θ
    have hr2 : 𝔯[u, θ] ^ 2 = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) + u := freeDensity_sq _
    have hrre : 0 ≤ (𝔯[u, θ]).re := (freeDensity_quadrant (by
      rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hu)).1.le
    have hqθ := hqb θ
    rw [hh']
    change ‖(Real.sin θ : ℂ) * ((𝔮[u, θ])⁻¹ * (((Real.cos θ : ℂ))⁻¹) ^ 2 -
      4 * (𝔮[u, θ])⁻¹ ^ 3) * ((Real.sin θ : ℂ) * (𝔯[u, θ])⁻¹ - 1 / 2)‖ ≤
        ‖u‖ * ‖𝔯[u, θ]‖⁻¹
    generalize 𝔯[u, θ] = r at *
    generalize (𝔮[u, θ])⁻¹ = g at *
    generalize Real.sin θ = s at *
    generalize Real.cos θ = c at *
    have hrn : 0 < ‖r‖ := norm_pos_iff.2 hr0
    have h2 : ‖g * ((c : ℂ)⁻¹) ^ 2 - 4 * g ^ 3‖ ≤ 2 := by
      have hc2 : (c ^ 2)⁻¹ ≤ 4 / 3 := (inv_anti₀ (by norm_num) hc.2).trans (by norm_num)
      have h3 : ‖g * ((c : ℂ)⁻¹) ^ 2‖ ≤ 3 / 5 * (4 / 3) := by
        rw [norm_mul, norm_pow, norm_inv (c : ℂ),
          Complex.norm_of_nonneg (by linarith [hc.1]), inv_pow]
        exact mul_le_mul hqθ hc2 (inv_nonneg.2 (sq_nonneg _)) (by norm_num)
      have h4 : ‖4 * g ^ 3‖ ≤ 4 * (3 / 5) ^ 3 := by
        rw [norm_mul, norm_pow, Complex.norm_ofNat]
        gcongr
      exact (norm_sub_le _ _).trans ((add_le_add h3 h4).trans (by norm_num))
    have h5 : ‖(s : ℂ) * r⁻¹ - 1 / 2‖ ≤ ‖u‖ / (4 * s * ‖r‖) := by
      have h2s : (((2 * s : ℝ)) : ℂ) + r ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
        linarith
      have h6' : (((2 * s : ℝ) : ℂ) - r) * (((2 * s : ℝ) : ℂ) + r) = -u := by
        have : ((2 * s : ℝ) : ℂ) ^ 2 = ((4 * s ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast (show (2 * s) ^ 2 = 4 * s ^ 2 by ring)
        linear_combination this - hr2
      have h7 : 2 * s ≤ ‖((2 * s : ℝ) : ℂ) + r‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        rw [Complex.add_re, Complex.ofReal_re]; linarith
      have h8 : ‖((2 * s : ℝ) : ℂ) - r‖ ≤ ‖u‖ / (2 * s) := by
        have h9 := congrArg norm h6'
        rw [norm_mul, norm_neg] at h9
        rw [le_div_iff₀ (by positivity), ← h9]
        exact mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
      have h10 : (s : ℂ) * r⁻¹ - 1 / 2 = (((2 * s : ℝ) : ℂ) - r) * r⁻¹ / 2 := by
        push_cast; field_simp
      rw [h10, norm_div, norm_mul, norm_inv r, Complex.norm_two]
      calc ‖((2 * s : ℝ) : ℂ) - r‖ * ‖r‖⁻¹ / 2 ≤ ‖u‖ / (2 * s) * ‖r‖⁻¹ / 2 := by gcongr
        _ = ‖u‖ / (4 * s * ‖r‖) := by field_simp; ring
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hs.le]
    calc s * ‖g * ((c : ℂ)⁻¹) ^ 2 - 4 * g ^ 3‖ * ‖(s : ℂ) * r⁻¹ - 1 / 2‖
        ≤ s * 2 * (‖u‖ / (4 * s * ‖r‖)) := by gcongr
      _ = ‖u‖ * ‖r‖⁻¹ / 2 := by field_simp; ring
      _ ≤ ‖u‖ * ‖r‖⁻¹ := by
          have : 0 ≤ ‖u‖ * ‖r‖⁻¹ := by positivity
          linarith
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hD).trans ?_
  rw [norm_mul]
  have h1 := mul_le_mul hA hB (norm_nonneg _) zero_le_one
  linarith

/-- The derivative in `u = z − 4` of the integral of `freeDensity_repr` near `u = 0`. -/
private lemma freeDensity_deriv_bound {u : ℂ} (hu : 0 < u.im) (hu1 : ‖u‖ ≤ 1 / 2) :
    ‖(∫ θ in (0 : ℝ)..π / 2,
        -((𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹ + (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3) / 2) +
        (8 * u)⁻¹‖ ≤ (∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹) + 3 := by
  have hπ := Real.pi_pos
  have hr := freeDensity_cont_r hu
  have hq := freeDensity_cont_q hu
  have hri := hr.inv₀ (freeDensity_r_ne hu)
  have hqi := hq.inv₀ (freeDensity_q_ne hu)
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hAc : Continuous fun θ => (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹ := (hri.pow 3).mul hqi
  have hBc : Continuous fun θ => (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3 := hri.mul (hqi.pow 3)
  have hparts := freeDensity_parts hu hu1
  have hfar : ‖∫ θ in π / 6..π / 2, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹‖ ≤ 3 := by
    have h1 : ∀ θ ∈ uIoc (π / 6) (π / 2), ‖(𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹‖ ≤ 5 / 2 := by
      intro θ hθ
      rw [uIoc_of_le (by linarith)] at hθ
      have hs : 1 / 2 ≤ Real.sin θ := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ.2 hθ.1.le
      have h2 : (2 / 3 : ℝ) ^ 2 ≤ ‖((4 * Real.sin θ ^ 2 : ℝ) : ℂ) + u‖ := by
        have := norm_sub_norm_le (((4 * Real.sin θ ^ 2 : ℝ)) : ℂ) (-u)
        rw [norm_neg, sub_neg_eq_add, Complex.norm_of_nonneg (by positivity)] at this
        nlinarith
      have h3 : ‖(𝔯[u, θ])⁻¹‖ ≤ 3 / 2 :=
        (freeDensity_inv_le (by norm_num) h2).trans (by norm_num)
      rw [norm_mul, norm_pow]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 3
      have h5 := mul_le_mul h4 (freeDensity_q_bound hu1 θ) (norm_nonneg _) (by norm_num)
      exact h5.trans (by norm_num)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans ?_
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.pi_lt_d2]
  have hsmall : ‖∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3‖ ≤
      ∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by positivity)
      (Eventually.of_forall fun θ _ => ?_)
      ((hr.norm.inv₀ fun θ => norm_ne_zero_iff.2
        (freeDensity_r_ne hu θ)).intervalIntegrable _ _)
    rw [norm_mul, norm_pow, norm_inv (𝔯[u, θ])]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (freeDensity_q_bound hu1 θ) 3
    have h2 : ‖(𝔮[u, θ])⁻¹‖ ^ 3 ≤ 1 := h1.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (norm_nonneg _))).trans_eq (mul_one _)
  have hsplit : (∫ θ in (0 : ℝ)..π / 2,
      -((𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹ + (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3) / 2) =
      -(((∫ θ in (0 : ℝ)..π / 6, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹) +
        ∫ θ in π / 6..π / 2, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹) +
        ∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3) / 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hAc.intervalIntegrable _ _)
      (hAc.intervalIntegrable _ _), ← intervalIntegral.integral_add
      (hAc.intervalIntegrable _ _) (hBc.intervalIntegrable _ _),
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
  rw [hsplit]
  generalize (∫ θ in (0 : ℝ)..π / 6, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹) = P at *
  generalize (∫ θ in π / 6..π / 2, (𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹) = Q at *
  generalize (∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3) = R at *
  generalize (∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹) = M at *
  have hid : -((P + Q) + R) / 2 + (8 * u)⁻¹ = -((u * P - 1 / 4) * u⁻¹ + Q + R) / 2 := by
    field_simp
    ring
  have h1 : ‖(u * P - 1 / 4) * u⁻¹‖ ≤ 2 + M := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hn, mul_comm (2 + M)]
    exact hparts
  rw [hid, norm_div, norm_neg, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have h0 : 0 ≤ M := by linarith [norm_nonneg R]
  linarith

/-- The derivative of §17.2 on `‖4 − z‖ ≤ 1/2`, with the constant `10`. -/
private lemma freeDensity_deriv_half {z : ℂ} (hz : 0 < z.im) (h : ‖(4 : ℂ) - z‖ ≤ 1 / 2) :
    DifferentiableAt ℂ freeTorusAvg z ∧
      ‖deriv freeTorusAvg z + 1 / ((4 * π : ℝ) * (4 - z))‖ ≤
        10 * (1 + Real.log (1 / ‖(4 : ℂ) - z‖)) := by
  have hu : 0 < (z - 4).im := by simpa using hz
  have hnorm : ‖(4 : ℂ) - z‖ = ‖z - 4‖ := norm_sub_rev _ _
  have hev : freeTorusAvg =ᶠ[𝓝 z] fun y => -(2 / π : ℂ) *
      ∫ θ in (0 : ℝ)..π / 2, (𝔯[y - 4, θ] * 𝔮[y - 4, θ])⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with y hy
    exact freeDensity_repr hy
  have hd := (((freeDensity_hasDerivAt hu).comp_sub_const z 4).const_mul
    (-(2 / π : ℂ))).congr_of_eventuallyEq hev
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  rw [hnorm] at h ⊢
  have hu0 : z - 4 ≠ 0 := fun h0 => by rw [h0] at hu; simp at hu
  have hn : 0 < ‖z - 4‖ := norm_pos_iff.2 hu0
  have hℓ : 0 ≤ Real.log (1 / ‖z - 4‖) :=
    Real.log_nonneg (by rw [le_div_iff₀ hn]; linarith)
  have hE := (freeDensity_deriv_bound hu h).trans
    (add_le_add (freeDensity_majorant_r hu (by linarith)) le_rfl)
  rw [show (4 : ℂ) - z = -(z - 4) by ring]
  generalize z - 4 = u at *
  generalize (∫ θ in (0 : ℝ)..π / 2,
    -((𝔯[u, θ])⁻¹ ^ 3 * (𝔮[u, θ])⁻¹ + (𝔯[u, θ])⁻¹ * (𝔮[u, θ])⁻¹ ^ 3) / 2) = D at *
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hid : -(2 / π : ℂ) * D + 1 / ((4 * π : ℝ) * -u) =
      -((2 / π : ℝ) : ℂ) * (D + (8 * u)⁻¹) := by
    push_cast
    field_simp
    ring
  rw [hid, norm_mul, norm_neg, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / π)]
  have h1 : 2 / π ≤ 2 / 3 := by
    gcongr; exact Real.pi_gt_three.le
  have h2 := mul_le_mul h1 hE (norm_nonneg _) (by norm_num)
  linarith

/-! ### The imaginary part -/

/-- `Im F_∞ ≤ 20` on the half plane above `|Re z − 4| ≤ 1`. -/
private lemma freeDensity_im_bound {z : ℂ} (hz : 0 < z.im) (hre : |z.re - 4| ≤ 1) :
    (freeTorusAvg z).im ≤ 20 := by
  have hu : 0 < (z - 4).im := by simpa using hz
  have hπ := Real.pi_pos
  by_cases hsmall : ‖(4 : ℂ) - z‖ ≤ 1 / 2
  · have h := freeDensity_expansion_half hz hsmall
    have hn : 0 < ‖(4 : ℂ) - z‖ := by
      rw [norm_sub_rev, norm_pos_iff]
      exact fun h0 => by rw [h0] at hu; simp at hu
    have hx : ‖(4 : ℂ) - z‖ * (1 + Real.log (1 / ‖(4 : ℂ) - z‖)) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (one_div_pos.2 hn)
      have h2 := mul_le_mul_of_nonneg_left h1 hn.le
      rw [mul_sub, mul_one_div_cancel hn.ne', mul_one] at h2
      linarith
    have hmain : (((1 / (4 * π) : ℝ) : ℂ) *
        (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I)).im ≤ 1 / 2 := by
      have h1 : (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I).im =
          Complex.arg (4 - z) + π := by
        simp [Complex.log_im]
      rw [Complex.im_ofReal_mul, h1, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith [Complex.arg_le_pi (4 - z)]
    have h3 := (Complex.im_le_norm _).trans h
    rw [Complex.sub_im] at h3
    linarith
  · have hrepr := freeDensity_repr hz
    have hzim : (z - 4).im = z.im := by simp
    have hzre : (z - 4).re = z.re - 4 := by simp
    have hbig : 1 / 2 < ‖z - 4‖ := by
      rw [norm_sub_rev]; exact not_le.1 hsmall
    refine (Complex.im_le_norm _).trans ?_
    rw [hrepr, norm_mul, norm_neg,
      show (2 / π : ℂ) = ((2 / π : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / π)]
    rw [← hzim] at hz
    rw [← hzre] at hre
    have h23 : 2 / π ≤ 2 / 3 := by
      gcongr; exact Real.pi_gt_three.le
    generalize z - 4 = u at *
    have hconst : ∀ C : ℝ, (∀ θ : ℝ, ‖(𝔯[u, θ] * 𝔮[u, θ])⁻¹‖ ≤ C) →
        ‖∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ] * 𝔮[u, θ])⁻¹‖ ≤ C * (π / 2) := by
      intro C hC
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => hC θ).trans ?_
      rw [sub_zero, abs_of_nonneg (by positivity)]
    by_cases him : 1 / 4 ≤ u.im
    · have h1 : ∀ θ : ℝ, ‖(𝔯[u, θ] * 𝔮[u, θ])⁻¹‖ ≤ 4 := by
        intro θ
        have h2 : ∀ t : ℝ, ‖(Complex.sqrt ((t : ℂ) + u))⁻¹‖ ≤ 2 := by
          intro t
          have h3 : (1 / 2 : ℝ) ^ 2 ≤ ‖(t : ℂ) + u‖ := by
            refine le_trans (le_trans (by norm_num) him)
              (le_trans (le_of_eq ?_) (Complex.im_le_norm _))
            rw [Complex.add_im, Complex.ofReal_im, zero_add]
          exact (freeDensity_inv_le (by norm_num) h3).trans (by norm_num)
        rw [mul_inv, norm_mul]
        exact (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) zero_le_two).trans (by norm_num)
      have h4 := mul_le_mul h23 (hconst 4 h1) (norm_nonneg _) (by norm_num)
      linarith [Real.pi_lt_four]
    · have hre4 : 1 / 4 < |u.re| := by
        have h1 := Complex.norm_le_abs_re_add_abs_im u
        rw [abs_of_pos hz] at h1
        linarith [not_le.1 him]
      have hq : ∀ θ : ℝ, ‖(𝔮[u, θ])⁻¹‖ ≤ 3 / 5 := by
        intro θ
        have h3 : (5 / 3 : ℝ) ^ 2 ≤ ‖((4 * Real.sin θ ^ 2 + 4 : ℝ) : ℂ) + u‖ := by
          refine le_trans ?_ (Complex.re_le_norm _)
          rw [Complex.add_re, Complex.ofReal_re]
          have := (abs_le.1 hre).1
          nlinarith [sq_nonneg (Real.sin θ)]
        exact (freeDensity_inv_le (by norm_num) h3).trans (by norm_num)
      rcases le_or_gt 0 u.re with hpos | hneg
      · rw [abs_of_nonneg hpos] at hre4
        have h1 : ∀ θ : ℝ, ‖(𝔯[u, θ] * 𝔮[u, θ])⁻¹‖ ≤ 2 := by
          intro θ
          have h3 : (1 / 2 : ℝ) ^ 2 ≤ ‖((4 * Real.sin θ ^ 2 : ℝ) : ℂ) + u‖ := by
            refine le_trans ?_ (Complex.re_le_norm _)
            rw [Complex.add_re, Complex.ofReal_re]
            nlinarith [sq_nonneg (Real.sin θ)]
          have h4 : ‖(𝔯[u, θ])⁻¹‖ ≤ 2 :=
            (freeDensity_inv_le (by norm_num) h3).trans (by norm_num)
          rw [mul_inv, norm_mul]
          exact (mul_le_mul h4 (hq θ) (norm_nonneg _) zero_le_two).trans (by norm_num)
        have h4 := mul_le_mul h23 (hconst 2 h1) (norm_nonneg _) (by norm_num)
        linarith [Real.pi_lt_four]
      · rw [abs_of_neg hneg] at hre4
        have ha1 : -u.re ≤ 1 := by
          have := (abs_le.1 hre).1
          linarith
        have hM : (∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹) ≤
            12 * (1 + Real.log (1 / -u.re)) := by
          refine freeDensity_majorant (f := fun θ => 𝔯[u, θ]) (by linarith) ha1
            (freeDensity_cont_r hz) (freeDensity_r_ne hz) fun θ => ?_
          rw [freeDensity_normSq]
          refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
          rw [Complex.add_re, Complex.ofReal_re, sub_neg_eq_add]
        have hlog : Real.log (1 / -u.re) ≤ 2 * Real.log 2 := by
          have h1 : 1 / -u.re ≤ 2 ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          refine (Real.log_le_log (one_div_pos.2 (by linarith)) h1).trans (le_of_eq ?_)
          rw [Real.log_pow]; norm_num
        have h1 : ‖∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ] * 𝔮[u, θ])⁻¹‖ ≤
            3 / 5 * ∫ θ in (0 : ℝ)..π / 2, ‖𝔯[u, θ]‖⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.norm_integral_le_of_norm_le (by positivity)
            (Eventually.of_forall fun θ _ => ?_)
            (((freeDensity_cont_r hz).norm.inv₀ fun θ => norm_ne_zero_iff.2
              (freeDensity_r_ne hz θ)).intervalIntegrable _ _ |>.const_mul _)
          rw [mul_inv, norm_mul, norm_inv (𝔯[u, θ]), mul_comm (3 / 5 : ℝ)]
          exact mul_le_mul_of_nonneg_left (hq θ) (inv_nonneg.2 (norm_nonneg _))
        have h2 : ‖∫ θ in (0 : ℝ)..π / 2, (𝔯[u, θ] * 𝔮[u, θ])⁻¹‖ ≤ 18 := by
          have := Real.log_two_lt_d9
          linarith
        have h4 := mul_le_mul h23 h2 (norm_nonneg _) (by norm_num)
        linarith

/-! ### The statements of §17.2 -/

/-- The expansion of §17.2 at `z = 4 − w`:
`F_∞(z) = (4π)⁻¹(log w − log 32 + iπ) + O(|w| log(1/|w|))`, with the principal logarithm. -/
theorem edgeTorus_expansion : ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 < C ∧ ∀ z : ℂ, 0 < z.im →
    ‖(4 : ℂ) - z‖ ≤ r₀ →
    ‖freeTorusAvg z - ((1 / (4 * π) : ℝ) : ℂ) *
        (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I)‖ ≤
      C * (‖(4 : ℂ) - z‖ * (1 + Real.log (1 / ‖(4 : ℂ) - z‖))) :=
  ⟨1 / 2, 10, by norm_num, le_rfl, by norm_num, fun _ hz h => freeDensity_expansion_half hz h⟩

/-- The derivative of §17.2 near the edge: `F_∞′(4 − w) = −1/(4πw) + O(1 + log(1/|w|))`. -/
theorem edgeTorus_deriv : ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 < C ∧ ∀ z : ℂ, 0 < z.im →
    ‖(4 : ℂ) - z‖ ≤ r₀ → DifferentiableAt ℂ freeTorusAvg z ∧
    ‖deriv freeTorusAvg z + 1 / ((4 * π : ℝ) * (4 - z))‖ ≤
      C * (1 + Real.log (1 / ‖(4 : ℂ) - z‖)) :=
  ⟨1 / 2, 10, by norm_num, le_rfl, by norm_num, fun _ hz h => freeDensity_deriv_half hz h⟩

/-- The imaginary part of `F_∞` is bounded on the half plane above `|Re z − 4| ≤ 1` (§17.2, the
passive diagonals). -/
theorem edgeTorus_im_le : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → |z.re - 4| ≤ 1 →
    (freeTorusAvg z).im ≤ C :=
  ⟨20, by norm_num, fun _ hz h => freeDensity_im_bound hz h⟩

end AndersonEdge
