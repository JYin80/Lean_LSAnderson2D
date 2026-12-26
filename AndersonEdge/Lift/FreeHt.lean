module

public import AndersonEdge.Lift.Scale
public import Anderson2D.Free.Root
public import Anderson2D.Free.Plane
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The diagonal of the free inverse on a fine torus

§23.2 [sub:warm-lift-2], free comparison: the free pencil as a Fourier kernel, and the expansion of
its diagonal `(2π)⁻¹log h + (4π)⁻¹log ζ + const` with the errors of the lattice and of the period
images.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Fourier Anderson2D.Free

noncomputable section

namespace AndersonEdge

section

open MeasureTheory Set
open scoped Real

/-! ### The denominator `ω + μ` and its shift off the real axis -/

/-- For `Ω ≥ 0` and `σ|μ| ≤ Im μ`, `σ ≤ 1`, one has `|Ω + μ| ≥ (σ/4)(Ω + |μ|)`. -/
private lemma freeHt_low {σ Ω : ℝ} {μ : ℂ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hμ : σ * ‖μ‖ ≤ μ.im)
    (hΩ : 0 ≤ Ω) : σ / 4 * (Ω + ‖μ‖) ≤ ‖(Ω : ℂ) + μ‖ := by
  have hm := norm_nonneg μ
  rcases le_or_gt (3 * ‖μ‖) Ω with h | h
  · have h1 : Ω - ‖μ‖ ≤ ‖(Ω : ℂ) + μ‖ := by
      have := norm_sub_norm_le (Ω : ℂ) (-μ)
      rwa [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_of_nonneg hΩ] at this
    have h2 : σ / 4 * (Ω + ‖μ‖) ≤ 1 / 4 * (Ω + ‖μ‖) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 : μ.im ≤ ‖(Ω : ℂ) + μ‖ := by
      have := Complex.im_le_norm ((Ω : ℂ) + μ)
      simpa using this
    have h2 : σ / 4 * (Ω + ‖μ‖) ≤ σ / 4 * (4 * ‖μ‖) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- On `|τ| ≤ 1` one has `cosh τ ≤ 1 + τ²` and `|sinh τ| ≤ 2|τ|`. -/
private lemma freeHt_hyp {τ : ℝ} (hτ : |τ| ≤ 1) :
    Real.cosh τ ≤ 1 + τ ^ 2 ∧ |Real.sinh τ| ≤ 2 * |τ| := by
  constructor
  · have h1 : |τ ^ 2 / 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      have : τ ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hτ
      linarith
    have h2 := Real.abs_exp_sub_one_le h1
    rw [abs_of_nonneg (show (0 : ℝ) ≤ τ ^ 2 / 2 by positivity)] at h2
    have h3 := le_abs_self (Real.exp (τ ^ 2 / 2) - 1)
    linarith [Real.cosh_le_exp_half_sq τ]
  · have h1 := abs_le.1 (Real.abs_exp_sub_one_le hτ)
    have h2 := abs_le.1 (Real.abs_exp_sub_one_le (x := -τ) (by rwa [abs_neg]))
    rw [abs_neg] at h2
    rw [Real.sinh_eq, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The shift of one frequency to `x + iτ` with `|τ| ≤ σ√|μ|/32`: the denominator stays at least
`(σ/8)(ω + |μ|)` and its derivative stays at most `6√(ω + |μ|)`. -/
private lemma freeHt_strip {σ w τ : ℝ} {μ : ℂ} (x : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hμ : σ * ‖μ‖ ≤ μ.im) (hw : 0 ≤ w) (hτ1 : |τ| ≤ 1) (hτ : |τ| ≤ σ * √‖μ‖ / 32) :
    σ / 8 * (2 - 2 * Real.cos x + w + ‖μ‖) ≤
        ‖2 - 2 * Complex.cos (x + τ * Complex.I) + (w + μ)‖ ∧
      ‖2 * Complex.sin (x + τ * Complex.I)‖ ≤ 6 * √(2 - 2 * Real.cos x + w + ‖μ‖) := by
  have hm := norm_nonneg μ
  have hc1 := Real.cos_le_one x
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = 2 - 2 * Real.cos x + w := ⟨_, rfl⟩
  have hΩ0 : 0 ≤ Ω := by linarith
  have hsin : Real.sin x ^ 2 ≤ Ω := by
    rw [Real.sin_sq, hΩ]; nlinarith [sq_nonneg (1 - Real.cos x)]
  obtain ⟨q, hq⟩ : ∃ q, q = √Ω := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = √‖μ‖ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Ω := hq ▸ Real.sq_sqrt hΩ0
  have hs2 : s ^ 2 = ‖μ‖ := hs ▸ Real.sq_sqrt hm
  have hsq : |Real.sin x| ≤ q := hq ▸ Real.abs_le_sqrt hsin
  rw [← hs] at hτ
  have hτ0 := abs_nonneg τ
  obtain ⟨hch, hsh⟩ := freeHt_hyp hτ1
  have hch1 : 1 ≤ Real.cosh τ := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp τ, Real.add_one_le_exp (-τ)]
  have hτs : |τ| ≤ s := by
    have : σ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hσ1 hs0
    linarith
  rw [← hΩ]
  constructor
  · have hcos : Complex.cos (x + τ * Complex.I) =
        ((Real.cos x * Real.cosh τ : ℝ) : ℂ) -
          ((Real.sin x * Real.sinh τ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.cos_add_mul_I]
      push_cast
      ring
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℂ, Δ = ((2 * Real.cos x * (1 - Real.cosh τ) : ℝ) : ℂ) +
        ((2 * Real.sin x * Real.sinh τ : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
    have hdec : 2 - 2 * Complex.cos (x + τ * Complex.I) + (w + μ) = ((Ω : ℂ) + μ) + Δ := by
      rw [hcos, hΔ, hΩ]
      push_cast
      ring
    have hΔle : ‖Δ‖ ≤ σ / 8 * (Ω + ‖μ‖) := by
      have h1 : ‖Δ‖ ≤ |2 * Real.cos x * (1 - Real.cosh τ)| +
          |2 * Real.sin x * Real.sinh τ| := by
        rw [hΔ]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
      have h2 : |2 * Real.cos x * (1 - Real.cosh τ)| ≤ 2 * τ ^ 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_sub_comm, abs_of_nonneg (by linarith :
          0 ≤ Real.cosh τ - 1)]
        have h3 := Real.abs_cos_le_one x
        have h4 : 2 * |Real.cos x| ≤ 2 := by linarith
        exact mul_le_mul h4 (by linarith) (by linarith) (by norm_num)
      have h3 : |2 * Real.sin x * Real.sinh τ| ≤ 4 * (q * |τ|) := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul hsq hsh (abs_nonneg _) hq0
        linarith
      have h4 : τ ^ 2 ≤ σ * ‖μ‖ / 1024 := by
        have h5 : |τ| ^ 2 ≤ (σ * s / 32) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
        rw [sq_abs] at h5
        have h6 : σ ^ 2 ≤ σ := by nlinarith
        have h7 := mul_le_mul_of_nonneg_right h6 hm
        have h8 : (σ * s / 32) ^ 2 = σ ^ 2 * ‖μ‖ / 1024 := by rw [← hs2]; ring
        linarith
      have h9 : q * |τ| ≤ σ * (Ω + ‖μ‖) / 64 := by
        have h10 := mul_le_mul_of_nonneg_left hτ hq0
        have h11 : q * s ≤ (Ω + ‖μ‖) / 2 := by
          rw [← hq2, ← hs2]; nlinarith [sq_nonneg (q - s)]
        have h12 := mul_le_mul_of_nonneg_left h11 hσ.le
        have h13 : q * (σ * s / 32) = σ * (q * s) / 32 := by ring
        linarith
      have h14 : 0 ≤ σ * Ω := mul_nonneg hσ.le hΩ0
      have h15 : 0 ≤ σ * ‖μ‖ := mul_nonneg hσ.le hm
      nlinarith
    have hbase := freeHt_low hσ.le hσ1 hμ hΩ0
    have htri := norm_sub_norm_le ((Ω : ℂ) + μ) (-Δ)
    rw [norm_neg, sub_neg_eq_add, ← hdec] at htri
    linarith
  · have hsinz : Complex.sin (x + τ * Complex.I) =
        ((Real.sin x * Real.cosh τ : ℝ) : ℂ) +
          ((Real.cos x * Real.sinh τ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.sin_add_mul_I]
      push_cast
      ring
    have h1 : ‖Complex.sin (x + τ * Complex.I)‖ ≤ 2 * q + 2 * s := by
      rw [hsinz]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.cosh_pos τ)]
      have h2 : Real.cosh τ ≤ 2 := by
        have : τ ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ hτ0 hτ1
        linarith
      have h3 := mul_le_mul hsq h2 (Real.cosh_pos τ).le hq0
      have h4 := mul_le_mul (Real.abs_cos_le_one x) hsh (abs_nonneg _) zero_le_one
      linarith
    have h5 : 4 * q + 4 * s ≤ 6 * √(Ω + ‖μ‖) := by
      have h6 : (4 * q + 4 * s) / 6 ≤ √(Ω + ‖μ‖) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← hq2, ← hs2]
        nlinarith [sq_nonneg (q - s)]
      linarith
    rw [norm_mul, Complex.norm_two]
    linarith

/-! ### One frequency: contour shift and one integration by parts -/

/-- The Fourier coefficient at `n ≠ 0` of `(ω + μ)⁻¹` in one frequency, the other frequency
contributing `w ≥ 0` to `ω`: shift to `Im = ±ρ` and integrate by parts once. -/
private lemma freeHt_line {σ ρ w : ℝ} {μ : ℂ} {n : ℤ} (hn : n ≠ 0) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hμ : σ * ‖μ‖ ≤ μ.im) (hm : 0 < ‖μ‖) (hw : 0 ≤ w) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ρ ≤ σ * √‖μ‖ / 32) :
    ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) *
        (((2 - 2 * Real.cos t + w : ℝ) : ℂ) + μ)⁻¹‖ ≤
      Real.exp (-(ρ * |(n : ℝ)|)) / |(n : ℝ)| *
        ∫ t in (0 : ℝ)..2 * π, 384 / σ ^ 2 *
          ((2 - 2 * Real.cos t + w + ‖μ‖) * √(2 - 2 * Real.cos t + w + ‖μ‖))⁻¹ := by
  obtain ⟨τ, hτρ, hτn⟩ : ∃ τ : ℝ, |τ| = ρ ∧ τ * (n : ℝ) = ρ * |(n : ℝ)| := by
    rcases le_total 0 (n : ℝ) with h | h
    · exact ⟨ρ, abs_of_nonneg hρ0, by rw [abs_of_nonneg h]⟩
    · exact ⟨-ρ, by rw [abs_neg, abs_of_nonneg hρ0], by rw [abs_of_nonpos h]; ring⟩
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hnC : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hn)
  have hX : ∀ x : ℝ, 0 < 2 - 2 * Real.cos x + w + ‖μ‖ := fun x => by
    linarith [Real.cos_le_one x]
  have hstrip : ∀ (y x : ℝ), |y| ≤ ρ →
      σ / 8 * (2 - 2 * Real.cos x + w + ‖μ‖) ≤
          ‖2 - 2 * Complex.cos (x + y * Complex.I) + (w + μ)‖ ∧
        ‖2 * Complex.sin (x + y * Complex.I)‖ ≤ 6 * √(2 - 2 * Real.cos x + w + ‖μ‖) :=
    fun y x hy => freeHt_strip x hσ hσ1 hμ hw (hy.trans hρ1) (hy.trans hρ)
  have hne : ∀ (y x : ℝ), |y| ≤ ρ →
      2 - 2 * Complex.cos (x + y * Complex.I) + (w + μ) ≠ 0 := fun y x hy =>
    norm_pos_iff.1 (lt_of_lt_of_le (mul_pos (by linarith) (hX x)) (hstrip y x hy).1)
  have hτle : |τ| ≤ ρ := hτρ.le
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun u => Complex.exp (Complex.I * (u * n)) *
      (2 - 2 * Complex.cos u + (w + μ))⁻¹ := ⟨_, rfl⟩
  have hper : ∀ u : ℂ, g (u + 2 * π) = g u := by
    intro u
    have h1 : Complex.exp (Complex.I * ((u + 2 * π) * n)) = Complex.exp (Complex.I * (u * n)) := by
      rw [show Complex.I * ((u + 2 * π) * n) = Complex.I * (u * n) + n * (2 * π * Complex.I) by
        ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hg, h1, Complex.cos_add_two_pi]
  have hdiff : DifferentiableOn ℂ g
      (Set.uIcc (0 : ℂ).re ((2 * π : ℝ) + τ * Complex.I).re ×ℂ
        Set.uIcc (0 : ℂ).im ((2 * π : ℝ) + τ * Complex.I).im) := by
    intro u hu
    have hb : |u.im| ≤ ρ := by
      have h1 := hu.2
      simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
        Set.mem_preimage] at h1
      have h2 := Set.abs_sub_left_of_mem_uIcc h1
      simpa using h2.trans (by simpa using hτle)
    have h3 : 2 - 2 * Complex.cos u + (w + μ) ≠ 0 := by
      have := hne u.im u.re hb
      rwa [Complex.re_add_im] at this
    rw [hg]
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.inv (by fun_prop) h3)
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
    ((2 * π : ℝ) + τ * Complex.I) hdiff
  have hre : ((2 * π : ℝ) + τ * Complex.I).re = 2 * π := by simp
  have him : ((2 * π : ℝ) + τ * Complex.I).im = τ := by simp
  rw [hre, him, Complex.zero_re, Complex.zero_im] at hcauchy
  have hsides : (∫ y in (0 : ℝ)..τ, g (((2 * π : ℝ) : ℂ) + y * Complex.I)) =
      ∫ y in (0 : ℝ)..τ, g (((0 : ℝ) : ℂ) + y * Complex.I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Complex.ofReal_zero, zero_add]
    have := hper (y * Complex.I)
    rwa [add_comm, show ((2 : ℂ) * π) = ((2 * π : ℝ) : ℂ) by push_cast; ring] at this
  rw [hsides] at hcauchy
  have hshift : (∫ x in (0 : ℝ)..2 * π, g (x + ((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ x in (0 : ℝ)..2 * π, g (x + τ * Complex.I) := by
    rw [add_sub_cancel_right] at hcauchy
    exact sub_eq_zero.1 hcauchy
  -- the boundary integrand on the shifted line
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, D = fun x : ℝ =>
      2 - 2 * Complex.cos (x + τ * Complex.I) + (w + μ) := ⟨_, rfl⟩
  have hD0 : ∀ x, D x ≠ 0 := fun x => by rw [hD]; exact hne τ x hτle
  have hDc : Continuous D := by rw [hD]; fun_prop
  have hreal : (∫ t in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) *
        (((2 - 2 * Real.cos t + w : ℝ) : ℂ) + μ)⁻¹) =
      ∫ x in (0 : ℝ)..2 * π, g (x + ((0 : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hg, Complex.ofReal_zero, zero_mul, add_zero]
    congr 2
    · push_cast; ring
    · push_cast; ring
  have hfac : (∫ x in (0 : ℝ)..2 * π, g (x + τ * Complex.I)) =
      ((Real.exp (-(ρ * |(n : ℝ)|)) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..2 * π, (D x)⁻¹ * Complex.exp (Complex.I * (x * n)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h1 : Complex.exp (Complex.I * ((x + τ * Complex.I) * n)) =
        ((Real.exp (-(ρ * |(n : ℝ)|)) : ℝ) : ℂ) * Complex.exp (Complex.I * (x * n)) := by
      rw [← hτn, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination ((τ : ℂ) * n) * Complex.I_sq
    simp only [hg, hD, h1]
    ring
  -- integration by parts
  obtain ⟨u', hu'⟩ : ∃ u' : ℝ → ℂ, u' = fun x : ℝ =>
      -(2 * Complex.sin (x + τ * Complex.I)) / D x ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℂ, v = fun x : ℝ =>
      Complex.exp (Complex.I * (x * n)) / (Complex.I * n) := ⟨_, rfl⟩
  have hu'c : Continuous u' := by
    rw [hu']
    refine Continuous.div (by fun_prop) (hDc.pow 2) fun x => pow_ne_zero 2 (hD0 x)
  have hvc : Continuous v := by rw [hv]; fun_prop
  have hud : ∀ x : ℝ, HasDerivAt (fun x => (D x)⁻¹) (u' x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℂ => 2 - 2 * Complex.cos (z + τ * Complex.I) + (w + μ))
        (2 * Complex.sin (x + τ * Complex.I)) (x : ℂ) := by
      have h2 := (((hasDerivAt_id' (x : ℂ)).add_const (τ * Complex.I)).ccos.const_mul 2)
      have h3 := (h2.const_sub 2).add_const ((w : ℂ) + μ)
      exact h3.congr_deriv (by ring)
    have h4 : HasDerivAt D (2 * Complex.sin (x + τ * Complex.I)) x := by
      rw [hD]; exact h1.comp_ofReal
    rw [hu']
    exact h4.inv (hD0 x)
  have hvd : ∀ x : ℝ, HasDerivAt v (Complex.exp (Complex.I * (x * n))) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (Complex.I * (z * n)) / (Complex.I * n))
        (Complex.exp (Complex.I * (x * n))) (x : ℂ) := by
      have h2 := ((((hasDerivAt_id' (x : ℂ)).mul_const (n : ℂ)).const_mul Complex.I).cexp
        ).div_const (Complex.I * n)
      refine h2.congr_deriv ?_
      rw [one_mul, mul_div_assoc, div_self hnC, mul_one]
    rw [hv]; exact h1.comp_ofReal
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (fun x _ => hud x) (fun x _ => hvd x) (hu'c.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hDper : D (2 * π) = D 0 := by
    have h1 : Complex.cos ((2 * π : ℂ) + τ * Complex.I) = Complex.cos (τ * Complex.I) := by
      rw [add_comm, Complex.cos_add_two_pi]
    simp [hD, h1]
  have hvper : v (2 * π) = v 0 := by
    have h1 : Complex.exp (Complex.I * ((2 * π : ℂ) * n)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1
      ring
    simp [hv, h1]
  rw [hDper, hvper, sub_self, zero_sub] at hibp
  have hbound : ‖∫ x in (0 : ℝ)..2 * π, u' x * v x‖ ≤
      ∫ x in (0 : ℝ)..2 * π, 384 / σ ^ 2 *
        ((2 - 2 * Real.cos x + w + ‖μ‖) * √(2 - 2 * Real.cos x + w + ‖μ‖))⁻¹ *
          (|(n : ℝ)|)⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun x _ => ?_) (Continuous.intervalIntegrable ?_ _ _)
    · obtain ⟨X, hXd⟩ : ∃ X, X = 2 - 2 * Real.cos x + w + ‖μ‖ := ⟨_, rfl⟩
      have hX0 : 0 < X := hXd ▸ hX x
      obtain ⟨hlow, hsinle⟩ := hstrip τ x hτle
      rw [← hXd] at hlow hsinle ⊢
      have hr0 : 0 < √X := Real.sqrt_pos.2 hX0
      have hr2 : √X ^ 2 = X := Real.sq_sqrt hX0.le
      have h1 : ‖u' x‖ ≤ 384 / σ ^ 2 * (X * √X)⁻¹ := by
        have h2 : ‖u' x‖ = ‖2 * Complex.sin (x + τ * Complex.I)‖ / ‖D x‖ ^ 2 := by
          rw [hu']
          simp only [norm_div, norm_neg, norm_pow]
        have h3 : (σ / 8 * X) ^ 2 ≤ ‖D x‖ ^ 2 :=
          pow_le_pow_left₀ (mul_pos (by linarith) hX0).le (by rw [hD]; exact hlow) 2
        rw [h2]
        refine (div_le_div₀ (by positivity) hsinle (by positivity) h3).trans_eq ?_
        rw [← hr2, Real.sqrt_sq hr0.le]
        field_simp
        ring
      have h4 : ‖v x‖ = (|(n : ℝ)|)⁻¹ := by
        have h5 : ‖Complex.exp (Complex.I * (x * n))‖ = 1 := by
          rw [show Complex.I * ((x : ℂ) * n) = ((x * n : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hv]
        simp only [norm_div, norm_mul, h5, Complex.norm_I, one_mul, Complex.norm_intCast,
          one_div]
      rw [norm_mul, h4]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x => ?_)).mul
        continuous_const
      exact (mul_pos (hX x) (Real.sqrt_pos.2 (hX x))).ne'
  rw [hreal, hshift, hfac, hibp, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq ?_
  rw [intervalIntegral.integral_mul_const]
  ring

/-! ### The two-frequency integrals -/

/-- A `2π`-periodic function has the same integral on `[0, 2π]` and on `[−π, π]`. -/
private lemma freeHt_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Function.Periodic f (2 * π)) :
    ∫ t in (0 : ℝ)..2 * π, f t = ∫ t in (-π)..π, f t := by
  have h := hf.intervalIntegral_add_eq 0 (-π)
  rwa [zero_add, show -π + 2 * π = π by ring] at h

/-- `(|t| + a)^{3/2}` does not vanish, and `∫_{−π}^{π} (|t| + a)^{−3/2} dt ≤ 4/√a`. -/
private lemma freeHt_one {a : ℝ} (ha : 0 < a) :
    (∀ t : ℝ, (|t| + a) * √(|t| + a) ≠ 0) ∧
      ∫ t in (-π)..π, ((|t| + a) * √(|t| + a))⁻¹ ≤ 4 / √a := by
  have hpos : ∀ t : ℝ, 0 < |t| + a := fun t => by positivity
  refine ⟨fun t => (mul_pos (hpos t) (Real.sqrt_pos.2 (hpos t))).ne', ?_⟩
  have hc : Continuous fun t : ℝ => ((|t| + a) * √(|t| + a))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => (mul_pos (hpos t) (Real.sqrt_pos.2 (hpos t))).ne'
  have hπ := Real.pi_pos
  have hneg : ∫ t in (-π)..0, ((|t| + a) * √(|t| + a))⁻¹ =
      ∫ t in (0 : ℝ)..π, ((|t| + a) * √(|t| + a))⁻¹ := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
      (fun t => ((|t| + a) * √(|t| + a))⁻¹)
    simp only [abs_neg, neg_zero] at h
    exact h.symm
  have hhalf : ∫ t in (0 : ℝ)..π, ((|t| + a) * √(|t| + a))⁻¹ =
      -2 * (√(π + a))⁻¹ - -2 * (√(0 + a))⁻¹ := by
    have h : ∫ t in (0 : ℝ)..π, ((t + a) * √(t + a))⁻¹ =
        -2 * (√(π + a))⁻¹ - -2 * (√(0 + a))⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -2 * (√(t + a))⁻¹) (fun t ht => ?_) ?_
      · rw [uIcc_of_le hπ.le] at ht
        have h0 : 0 < t + a := by linarith [ht.1]
        have h1 : HasDerivAt (fun t => √(t + a)) (1 / (2 * √(t + a))) t :=
          ((hasDerivAt_id' t).add_const a).sqrt h0.ne'
        refine ((h1.inv (Real.sqrt_pos.2 h0).ne').const_mul (-2)).congr_deriv ?_
        rw [Real.sq_sqrt h0.le]
        field_simp
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hπ.le]
        refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
        have h0 : 0 < t + a := by linarith [ht.1]
        exact (mul_pos h0 (Real.sqrt_pos.2 h0)).ne'
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hπ.le] at ht
    simp only [abs_of_nonneg ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π), hneg, hhalf, zero_add]
  have h1 : 0 ≤ (√(π + a))⁻¹ := by positivity
  rw [show (4 : ℝ) / √a = 4 * (√a)⁻¹ from div_eq_mul_inv _ _]
  linarith

/-- `(2/5)t² ≤ 2 − 2cos t` on `[−π, π]`. -/
private lemma freeHt_cos_low {t : ℝ} (ht : |t| ≤ π) : 2 / 5 * t ^ 2 ≤ 2 - 2 * Real.cos t := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq ht
  have h2 : (2 : ℝ) / 10 ≤ 2 / π ^ 2 := by
    have h3 := Real.pi_lt_d2
    have h4 := Real.pi_pos
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  linarith

/-- For `X = ω + m` with `m > 0`, `X^{3/2}` does not vanish and the integral of `X^{−3/2}` over the
torus is at most `192/√m`. -/
private lemma freeHt_two {m : ℝ} (hm : 0 < m) :
    (∀ s t : ℝ, (2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m) *
        √(2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m) ≠ 0) ∧
      ∫ s in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π,
          ((2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m) *
            √(2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m))⁻¹ ≤ 192 / √m := by
  have hne : ∀ s t : ℝ, (2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m) *
      √(2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m) ≠ 0 := fun s t => by
    have h : 0 < 2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m := by
      linarith [Real.cos_le_one s, Real.cos_le_one t]
    exact (mul_pos h (Real.sqrt_pos.2 h)).ne'
  refine ⟨hne, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = √m := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.sqrt_pos.2 hm
  have ha2 : a ^ 2 = m := ha ▸ Real.sq_sqrt hm.le
  rw [← ha]
  have hπ := Real.pi_pos
  have hX : ∀ s t : ℝ, 0 < 2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m := fun s t => by
    linarith [Real.cos_le_one s, Real.cos_le_one t]
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ, F = fun s t =>
      ((2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m) *
        √(2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m))⁻¹ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => ((|t| + a) * √(|t| + a))⁻¹ := ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    rw [hF]
    exact Continuous.inv₀ (by fun_prop) fun p => hne _ _
  have hfc : Continuous f := by
    rw [hf]
    refine Continuous.inv₀ (by fun_prop) fun t => ?_
    have : 0 < |t| + a := by positivity
    exact (mul_pos this (Real.sqrt_pos.2 this)).ne'
  have hf0 : ∀ t, 0 ≤ f t := fun t => by rw [hf]; positivity
  have hpt : ∀ s ∈ Set.Icc (-π) π, ∀ t ∈ Set.Icc (-π) π, F s t ≤ 12 * f s * f t := by
    intro s hs t ht
    have hs' : |s| ≤ π := abs_le.2 ⟨hs.1, hs.2⟩
    have ht' : |t| ≤ π := abs_le.2 ⟨ht.1, ht.2⟩
    obtain ⟨A, hA⟩ : ∃ A, A = |t| + a := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = |s| + a := ⟨_, rfl⟩
    have hA0 : 0 < A := by rw [hA]; positivity
    have hB0 : 0 < B := by rw [hB]; positivity
    obtain ⟨X, hXd⟩ : ∃ X, X = 2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + m := ⟨_, rfl⟩
    have hXlow : A * B / 5 ≤ X := by
      have h1 := freeHt_cos_low hs'
      have h2 := freeHt_cos_low ht'
      have h3 : A * B ≤ 2 * (t ^ 2 + s ^ 2 + a ^ 2) := by
        rw [hA, hB, ← sq_abs t, ← sq_abs s]
        nlinarith [sq_nonneg (|t| - |s|), sq_nonneg (|t| - a), sq_nonneg (|s| - a)]
      rw [ha2] at h3
      linarith
    have hABs : 0 < √A * √B := mul_pos (Real.sqrt_pos.2 hA0) (Real.sqrt_pos.2 hB0)
    have hsq : 5 / 12 * (√A * √B) ≤ √X := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hA0.le, Real.sq_sqrt hB0.le]
      have := mul_pos hA0 hB0
      nlinarith
    have hprod : A * B * (√A * √B) / 12 ≤ X * √X := by
      have h1 := mul_le_mul hXlow hsq (by positivity) (hXd ▸ (hX s t).le)
      linarith
    have h2 : (X * √X)⁻¹ ≤ (A * B * (√A * √B) / 12)⁻¹ :=
      inv_anti₀ (div_pos (mul_pos (mul_pos hA0 hB0) hABs) (by norm_num)) hprod
    have h3 : (A * B * (√A * √B) / 12)⁻¹ = 12 * (B * √B)⁻¹ * (A * √A)⁻¹ := by
      have h4 : (√A) ≠ 0 := (Real.sqrt_pos.2 hA0).ne'
      have h5 : (√B) ≠ 0 := (Real.sqrt_pos.2 hB0).ne'
      field_simp
    simp only [hF, hf]
    rw [← hXd, ← hA, ← hB, ← h3]
    exact h2
  have hper : ∀ s, Function.Periodic (F s) (2 * π) := fun s t => by
    simp only [hF, Real.cos_add_two_pi]
  have hperI : Function.Periodic (fun s => ∫ t in (0 : ℝ)..2 * π, F s t) (2 * π) := fun s => by
    simp only [hF, Real.cos_add_two_pi]
  have hIc : Continuous fun s => ∫ t in (-π)..π, F s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
  have hfint : ∫ t in (-π)..π, f t ≤ 4 / √a := by rw [hf]; exact (freeHt_one ha0).2
  have hfint0 : 0 ≤ ∫ t in (-π)..π, f t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hf0 t
  have hinner : ∀ s ∈ Set.Icc (-π) π, ∫ t in (-π)..π, F s t ≤ 12 * f s * (4 / √a) := by
    intro s hs
    have h1 : ∫ t in (-π)..π, F s t ≤ ∫ t in (-π)..π, 12 * f s * f t := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((continuous_const.mul hfc).intervalIntegrable _ _) fun t ht => hpt s hs t ht
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hfint (mul_nonneg (by norm_num) (hf0 s)))
  have houter : ∫ s in (-π)..π, ∫ t in (-π)..π, F s t ≤
      ∫ s in (-π)..π, 12 * (4 / √a) * f s := by
    refine intervalIntegral.integral_mono_on (by linarith) (hIc.intervalIntegrable _ _)
      ((continuous_const.mul hfc).intervalIntegrable _ _) fun s hs => ?_
    refine (hinner s hs).trans_eq ?_
    ring
  rw [intervalIntegral.integral_const_mul] at houter
  have hsqa : √a * √a = a := Real.mul_self_sqrt ha0.le
  have hfinal : 12 * (4 / √a) * ∫ t in (-π)..π, f t ≤ 192 / a := by
    have h1 := mul_le_mul_of_nonneg_left hfint (show 0 ≤ 12 * (4 / √a) by positivity)
    refine h1.trans_eq ?_
    have h2 : (√a) ^ 2 = a := Real.sq_sqrt ha0.le
    field_simp
    rw [h2]
    ring
  have heq : (∫ s in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π, F s t) =
      ∫ s in (-π)..π, ∫ t in (-π)..π, F s t := by
    rw [freeHt_periodic hperI]
    exact intervalIntegral.integral_congr fun s _ => freeHt_periodic (hper s)
  have : (∫ s in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π, F s t) ≤ 192 / a := by
    rw [heq]; exact houter.trans hfinal
  simpa only [hF] using this

/-- The Fourier coefficient of `(ω + μ)⁻¹` at a point whose coordinate `n` is not zero, with the
frequency of that coordinate inside. -/
private lemma freeHt_double {σ ρ : ℝ} {μ : ℂ} {n : ℤ} (k : ℤ) (hn : n ≠ 0) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hμ : σ * ‖μ‖ ≤ μ.im) (hm : 0 < ‖μ‖) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρ : ρ ≤ σ * √‖μ‖ / 32) :
    ‖∫ s in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((s * k : ℝ) : ℂ)) *
        ∫ t in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) *
          (((2 - 2 * Real.cos t + (2 - 2 * Real.cos s) : ℝ) : ℂ) + μ)⁻¹‖ ≤
      Real.exp (-(ρ * |(n : ℝ)|)) / |(n : ℝ)| * (384 / σ ^ 2 * (192 / √‖μ‖)) := by
  have hX : ∀ s t : ℝ, 0 < 2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + ‖μ‖ := fun s t => by
    linarith [Real.cos_le_one s, Real.cos_le_one t]
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(ρ * |(n : ℝ)|)) / |(n : ℝ)| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hFc : Continuous (Function.uncurry fun s t : ℝ =>
      ((2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + ‖μ‖) *
        √(2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + ‖μ‖))⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun p => ?_
    exact (mul_pos (hX _ _) (Real.sqrt_pos.2 (hX _ _))).ne'
  have hIc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hFc 0 (2 * π)
  have h1 : ‖∫ s in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((s * k : ℝ) : ℂ)) *
        ∫ t in (0 : ℝ)..2 * π, Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) *
          (((2 - 2 * Real.cos t + (2 - 2 * Real.cos s) : ℝ) : ℂ) + μ)⁻¹‖ ≤
      ∫ s in (0 : ℝ)..2 * π, c * (384 / σ ^ 2 * ∫ t in (0 : ℝ)..2 * π,
        ((2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + ‖μ‖) *
          √(2 - 2 * Real.cos t + (2 - 2 * Real.cos s) + ‖μ‖))⁻¹) := by
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall fun s _ => ?_)
      ((continuous_const.mul (continuous_const.mul hIc)).intervalIntegrable _ _)
    have h2 : ‖Complex.exp (Complex.I * ((s * k : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h2, one_mul]
    have h3 := freeHt_line (w := 2 - 2 * Real.cos s) hn hσ hσ1 hμ hm
      (by linarith [Real.cos_le_one s]) hρ0 hρ1 hρ
    rw [intervalIntegral.integral_const_mul, ← hc] at h3
    exact h3
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  rw [← hc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc0)
  exact mul_le_mul_of_nonneg_left (freeHt_two hm).2 (by positivity)

/-! ### The plane kernel -/

/-- The plane kernel at `z = 4 + μ` as minus the Fourier integral of `(ω + μ)⁻¹`. -/
private lemma freeHt_plane (μ : ℂ) (y : ℤ × ℤ) :
    Free.planeKernel (4 + μ) y = -(((2 * π : ℂ) ^ 2)⁻¹ *
      ∫ p in (0 : ℝ)..2 * π, ∫ q in (0 : ℝ)..2 * π,
        Complex.exp (Complex.I * ((p * y.1 + q * y.2 : ℝ) : ℂ)) *
          (((2 - 2 * Real.cos p + (2 - 2 * Real.cos q) : ℝ) : ℂ) + μ)⁻¹) := by
  have h : ∀ p q : ℝ, ((symbol (p, q) : ℂ) - (4 + μ))⁻¹ =
      -(((2 - 2 * Real.cos p + (2 - 2 * Real.cos q) : ℝ) : ℂ) + μ)⁻¹ := by
    intro p q
    rw [← inv_neg]
    congr 1
    simp only [symbol]
    push_cast
    ring
  simp only [Free.planeKernel, torusAvg, h, mul_neg, intervalIntegral.integral_neg]

/-- The bound of the plane kernel at a point whose larger coordinate has size `|n|`. -/
private lemma freeHt_image {σ ρ : ℝ} {μ : ℂ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hμ : σ * ‖μ‖ ≤ μ.im)
    (hμim : 0 < μ.im) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ≤ σ * √‖μ‖ / 32) (y : ℤ × ℤ)
    (hy : y ≠ 0) :
    ‖Free.planeKernel (4 + μ) y‖ ≤ 2048 * Real.exp (-(ρ * max |(y.1 : ℝ)| |(y.2 : ℝ)|)) /
      (σ ^ 2 * √‖μ‖ * max |(y.1 : ℝ)| |(y.2 : ℝ)|) := by
  have hm : 0 < ‖μ‖ := lt_of_lt_of_le hμim (Complex.im_le_norm μ)
  have hπ3 := Real.pi_gt_three
  have hden : ∀ p q : ℝ, (((2 - 2 * Real.cos p + (2 - 2 * Real.cos q) : ℝ) : ℂ) + μ) ≠ 0 := by
    intro p q h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at this
    exact hμim.ne' this
  have hsplit : ∀ a b : ℝ, Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) := fun a b => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have finish : ∀ (n : ℤ) (J : ℂ), n ≠ 0 → max |(y.1 : ℝ)| |(y.2 : ℝ)| = |(n : ℝ)| →
      Free.planeKernel (4 + μ) y = -(((2 * π : ℂ) ^ 2)⁻¹ * J) →
      ‖J‖ ≤ Real.exp (-(ρ * |(n : ℝ)|)) / |(n : ℝ)| * (384 / σ ^ 2 * (192 / √‖μ‖)) →
      ‖Free.planeKernel (4 + μ) y‖ ≤ 2048 * Real.exp (-(ρ * max |(y.1 : ℝ)| |(y.2 : ℝ)|)) /
        (σ ^ 2 * √‖μ‖ * max |(y.1 : ℝ)| |(y.2 : ℝ)|) := by
    intro n J hn hmax hker hJ
    have hnR : 0 < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
    have hs : 0 < √‖μ‖ := Real.sqrt_pos.2 hm
    rw [hker, hmax, norm_neg, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1 : ((2 * π) ^ 2)⁻¹ ≤ (36 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
    refine (mul_le_mul h1 hJ (norm_nonneg _) (by norm_num)).trans_eq ?_
    field_simp
    ring
  rcases le_total |(y.1 : ℝ)| |(y.2 : ℝ)| with h12 | h21
  · have hn : y.2 ≠ 0 := by
      intro h0
      rw [h0] at h12
      simp only [Int.cast_zero, abs_zero, abs_nonpos_iff, Int.cast_eq_zero] at h12
      exact hy (Prod.ext h12 h0)
    refine finish y.2 _ hn (max_eq_right h12) ?_
      (freeHt_double y.1 hn hσ hσ1 hμ hm hρ0 hρ1 hρ)
    rw [freeHt_plane]
    refine congrArg (fun J => -(((2 * π : ℂ) ^ 2)⁻¹ * J)) ?_
    refine intervalIntegral.integral_congr fun p _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q _ => ?_
    rw [hsplit, add_comm (2 - 2 * Real.cos p), mul_assoc]
  · have hn : y.1 ≠ 0 := by
      intro h0
      rw [h0] at h21
      simp only [Int.cast_zero, abs_zero, abs_nonpos_iff, Int.cast_eq_zero] at h21
      exact hy (Prod.ext h0 h21)
    refine finish y.1 _ hn (max_eq_left h21) ?_
      (freeHt_double y.2 hn hσ hσ1 hμ hm hρ0 hρ1 hρ)
    rw [freeHt_plane]
    refine congrArg (fun J => -(((2 * π : ℂ) ^ 2)⁻¹ * J)) ?_
    have hc : Continuous (Function.uncurry fun p q : ℝ =>
        Complex.exp (Complex.I * ((p * y.1 + q * y.2 : ℝ) : ℂ)) *
          (((2 - 2 * Real.cos p + (2 - 2 * Real.cos q) : ℝ) : ℂ) + μ)⁻¹) := by
      refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun p => ?_)
      exact hden _ _
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
    · refine intervalIntegral.integral_congr fun q _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun p _ => ?_
      rw [add_comm (p * y.1), hsplit, mul_assoc]
    · exact (hc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-! ### The sum over the period images -/

/-- `∑_{i ≠ 0} e^{−a|i|} ≤ 2/a` on finite sets of integers. -/
private lemma freeHt_sum_line {a : ℝ} (ha : 0 < a) (T : Finset ℤ) :
    ∑ i ∈ T, (if i = 0 then 0 else Real.exp (-(a * |(i : ℝ)|))) ≤ 2 / a := by
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℝ, e = fun i : ℤ =>
      if i = 0 then 0 else Real.exp (-(a * |(i : ℝ)|)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-a) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ (Real.exp_pos _).le
  have hq1 : q < 1 := hq ▸ Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : HasSum (fun n : ℕ => q ^ (n + 1)) (q * (1 - q)⁻¹) := by
    simp only [pow_succ']
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have hpow : ∀ n : ℕ, Real.exp (-(a * ((n : ℝ) + 1))) = q ^ (n + 1) := fun n => by
    rw [hq, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h1 : HasSum (fun n : ℕ => e n) (q * (1 - q)⁻¹) := by
    have h2 : HasSum (fun n : ℕ => e ((n + 1 : ℕ) : ℤ)) (q * (1 - q)⁻¹) := by
      have hfun : (fun n : ℕ => e ((n + 1 : ℕ) : ℤ)) = fun n : ℕ => q ^ (n + 1) := by
        funext n
        have h3 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
        simp only [he]
        rw [ite_eq_right h3, ← hpow, abs_of_nonneg (by positivity)]
        push_cast
        ring_nf
      rw [hfun]; exact hgeo
    have h4 := HasSum.zero_add (f := fun n : ℕ => e n) h2
    simpa [he] using h4
  have h5 : HasSum (fun n : ℕ => e (-((n : ℤ) + 1))) (q * (1 - q)⁻¹) := by
    have hfun : (fun n : ℕ => e (-((n : ℤ) + 1))) = fun n : ℕ => q ^ (n + 1) := by
      funext n
      have h3 : -((n : ℤ) + 1) ≠ 0 := by omega
      simp only [he]
      rw [ite_eq_right h3, ← hpow]
      congr 3
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [hfun]; exact hgeo
  have h6 : HasSum e (q * (1 - q)⁻¹ + q * (1 - q)⁻¹) := HasSum.of_nat_of_neg_add_one h1 h5
  have he0 : ∀ i, 0 ≤ e i := fun i => by
    rw [he]; simp only; split_ifs
    · exact le_rfl
    · positivity
  have h7 := sum_le_hasSum T (fun i _ => he0 i) h6
  have h8 : q * (1 - q)⁻¹ ≤ 1 / a := by
    have h9 : (a + 1) * q ≤ 1 := by
      have h10 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) hq0
      have h11 : Real.exp a * q = 1 := by rw [hq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) ha]
    linarith
  have h12 : (2 : ℝ) / a = 1 / a + 1 / a := by ring
  rw [h12]
  have h13 : ∑ i ∈ T, e i ≤ 1 / a + 1 / a := h7.trans (add_le_add h8 h8)
  simpa only [he] using h13

/-- `∑_{k ≠ 0} e^{−a|k|}/|k| ≤ 12/a` over `ℤ²` with the maximum norm, on finite sets. -/
private lemma freeHt_sum {a : ℝ} (ha : 0 < a) (S : Finset (ℤ × ℤ)) :
    ∑ k ∈ S, (if k = 0 then 0 else
      Real.exp (-(a * max |(k.1 : ℝ)| |(k.2 : ℝ)|)) / max |(k.1 : ℝ)| |(k.2 : ℝ)|) ≤ 12 / a := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = S.image Prod.fst ∪ S.image Prod.snd := ⟨_, rfl⟩
  have hST : S ⊆ T ×ˢ T := fun k hk => by
    rw [Finset.mem_product, hT]
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℝ, e = fun i : ℤ =>
      if i = 0 then 0 else Real.exp (-(a * |(i : ℝ)|)) := ⟨_, rfl⟩
  have he0 : ∀ i, 0 ≤ e i := fun i => by
    rw [he]; simp only; split_ifs
    · exact le_rfl
    · positivity
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℤ → ℝ, G = fun i j : ℤ =>
      if |j| ≤ |i| then e i / |(i : ℝ)| else 0 := ⟨_, rfl⟩
  have hG0 : ∀ i j, 0 ≤ G i j := fun i j => by
    rw [hG]; simp only; split_ifs
    · exact div_nonneg (he0 i) (abs_nonneg _)
    · exact le_rfl
  have hrow : ∀ i : ℤ, ∑ j ∈ T, G i j ≤ 3 * e i := by
    intro i
    rcases eq_or_ne i 0 with hi | hi
    · have h0 : ∀ j, G i j = 0 := fun j => by simp [hG, he, hi]
      simp only [h0, Finset.sum_const_zero]
      exact mul_nonneg (by norm_num) (he0 i)
    · have h1 : ∑ j ∈ T, G i j =
          ((T.filter fun j => |j| ≤ |i|).card : ℝ) * (e i / |(i : ℝ)|) := by
        simp only [hG]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h2 : (T.filter fun j => |j| ≤ |i|) ⊆ Finset.Icc (-|i|) |i| := fun j hj => by
        rw [Finset.mem_Icc]; exact abs_le.1 (Finset.mem_filter.1 hj).2
      have h3 : ((T.filter fun j => |j| ≤ |i|).card : ℤ) ≤ 2 * |i| + 1 := by
        have h4 := Finset.card_le_card h2
        rw [Int.card_Icc] at h4
        have h5 := abs_nonneg i
        omega
      have h6 : ((T.filter fun j => |j| ≤ |i|).card : ℝ) ≤ 2 * |(i : ℝ)| + 1 := by
        exact_mod_cast h3
      have h7 : 1 ≤ |(i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have h8 : ((T.filter fun j => |j| ≤ |i|).card : ℝ) ≤ 3 * |(i : ℝ)| := by linarith
      rw [h1]
      refine (mul_le_mul_of_nonneg_right h8 (div_nonneg (he0 i) (abs_nonneg _))).trans_eq ?_
      have h9 : |(i : ℝ)| ≠ 0 := by positivity
      field_simp
  have hpt : ∀ k : ℤ × ℤ, (if k = 0 then 0 else
        Real.exp (-(a * max |(k.1 : ℝ)| |(k.2 : ℝ)|)) / max |(k.1 : ℝ)| |(k.2 : ℝ)|) ≤
      G k.1 k.2 + G k.2 k.1 := by
    intro k
    split_ifs with hk
    · exact add_nonneg (hG0 _ _) (hG0 _ _)
    · rcases le_total |k.2| |k.1| with h | h
      · have h1 : k.1 ≠ 0 := by
          intro h0
          rw [h0, abs_zero, abs_nonpos_iff] at h
          exact hk (Prod.ext h0 h)
        have h2 : max |(k.1 : ℝ)| |(k.2 : ℝ)| = |(k.1 : ℝ)| := max_eq_left (by exact_mod_cast h)
        have h3 : G k.1 k.2 =
            Real.exp (-(a * |(k.1 : ℝ)|)) / |(k.1 : ℝ)| := by
          simp only [hG, he]
          rw [ite_eq_left h, ite_eq_right h1]
        rw [h2, ← h3]
        linarith [hG0 k.2 k.1]
      · have h1 : k.2 ≠ 0 := by
          intro h0
          rw [h0, abs_zero, abs_nonpos_iff] at h
          exact hk (Prod.ext h h0)
        have h2 : max |(k.1 : ℝ)| |(k.2 : ℝ)| = |(k.2 : ℝ)| := max_eq_right (by exact_mod_cast h)
        have h3 : G k.2 k.1 =
            Real.exp (-(a * |(k.2 : ℝ)|)) / |(k.2 : ℝ)| := by
          simp only [hG, he]
          rw [ite_eq_left h, ite_eq_right h1]
        rw [h2, ← h3]
        linarith [hG0 k.1 k.2]
  have hhalf : ∑ k ∈ T ×ˢ T, G k.1 k.2 ≤ 6 / a := by
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ i ∈ T, e i ≤ 2 / a := by rw [he]; exact freeHt_sum_line ha T
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    ring
  have hswap : ∑ k ∈ T ×ˢ T, G k.2 k.1 = ∑ k ∈ T ×ˢ T, G k.1 k.2 := by
    rw [Finset.sum_product_right, Finset.sum_product]
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hST fun k _ _ =>
    add_nonneg (hG0 _ _) (hG0 _ _)).trans ?_
  rw [Finset.sum_add_distrib, hswap, show (12 : ℝ) / a = 6 / a + 6 / a by ring]
  exact add_le_add hhalf hhalf

/-! ### The value at the origin -/

/-- The integral of `(|θ|² + ν)⁻¹` over the unit disk is `π(log(1 + ν) − log ν)`. -/
private lemma freeHt_polar {ν : ℂ} (hν : ∀ r : ℝ, ((r ^ 2 : ℝ) : ℂ) + ν ∈ Complex.slitPlane) :
    ∫ θ in {θ : ℝ × ℝ | θ.1 ^ 2 + θ.2 ^ 2 ≤ 1}, (((θ.1 ^ 2 + θ.2 ^ 2 : ℝ) : ℂ) + ν)⁻¹ =
      (π : ℂ) * (Complex.log (1 + ν) - Complex.log ν) := by
  have hD : MeasurableSet {θ : ℝ × ℝ | θ.1 ^ 2 + θ.2 ^ 2 ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = (Set.Iic (1 : ℝ)).indicator
      (fun r : ℝ => (r : ℂ) * (((r ^ 2 : ℝ) : ℂ) + ν)⁻¹) := ⟨_, rfl⟩
  rw [← integral_indicator hD, ← integral_comp_polarCoord_symm]
  have h1 : (∫ p in polarCoord.target,
        p.1 • ({θ : ℝ × ℝ | θ.1 ^ 2 + θ.2 ^ 2 ≤ 1}.indicator
          (fun θ => (((θ.1 ^ 2 + θ.2 ^ 2 : ℝ) : ℂ) + ν)⁻¹)) (polarCoord.symm p)) =
      ∫ p in polarCoord.target, F p.1 * (1 : ℂ) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [polarCoord_target] at hp
    have h0 : (0 : ℝ) < p.1 := hp.1
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have hmem : p.1 ^ 2 ≤ 1 ↔ p.1 ≤ 1 := by
      rw [pow_le_one_iff_of_nonneg h0.le two_ne_zero]
    simp only [polarCoord_symm_apply, hF, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic,
      hsq, hmem, mul_one]
    split_ifs
    · rw [Complex.real_smul]
    · rw [smul_zero]
  rw [h1, polarCoord_target, MeasureTheory.Measure.volume_eq_prod,
    setIntegral_prod_mul F (fun _ => (1 : ℂ)) (Set.Ioi 0) (Set.Ioo (-π) π)]
  have h2 : ∫ _ in Set.Ioo (-π) π, (1 : ℂ) = 2 * π := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
      Complex.real_smul]
    push_cast
    ring
  have h3 : ∫ r in Set.Ioi (0 : ℝ), F r =
      (Complex.log (1 + ν) - Complex.log ν) / 2 := by
    rw [hF, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hne : ∀ r : ℝ, ((r ^ 2 : ℝ) : ℂ) + ν ≠ 0 := fun r => Complex.slitPlane_ne_zero (hν r)
    have h4 : ∫ r in (0 : ℝ)..1, (r : ℂ) * (((r ^ 2 : ℝ) : ℂ) + ν)⁻¹ =
        Complex.log (((1 ^ 2 : ℝ) : ℂ) + ν) / 2 - Complex.log (((0 ^ 2 : ℝ) : ℂ) + ν) / 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ => Complex.log (((r ^ 2 : ℝ) : ℂ) + ν) / 2) (fun r _ => ?_) ?_
      · have h5 : HasDerivAt (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ) + ν) ((2 * r : ℝ) : ℂ) r := by
          have h6 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
            simpa using hasDerivAt_pow 2 r
          exact h6.ofReal_comp.add_const ν
        refine ((h5.clog_real (hν r)).div_const 2).congr_deriv ?_
        push_cast
        ring
      · refine Continuous.intervalIntegrable ?_ _ _
        exact Complex.continuous_ofReal.mul (Continuous.inv₀ (by fun_prop) hne)
    rw [h4]
    norm_num
    ring
  rw [h2, h3]
  ring

/-- `|log(1 + μ)| ≤ 4|μ|/σ` when `σ|μ| ≤ Im μ`. -/
private lemma freeHt_log {σ : ℝ} {μ : ℂ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hμ : σ * ‖μ‖ ≤ μ.im)
    (hμim : 0 < μ.im) : ‖Complex.log (1 + μ)‖ ≤ 4 * ‖μ‖ / σ := by
  have hne : ∀ t : ℝ, 0 ≤ t → (1 : ℂ) + t * μ ∈ Complex.slitPlane := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h]; simp
    · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add]
      exact (mul_pos h hμim).ne'
  have hlow : ∀ t : ℝ, 0 ≤ t → σ / 4 ≤ ‖(1 : ℂ) + t * μ‖ := by
    intro t ht
    have hn : ‖(t : ℂ) * μ‖ = t * ‖μ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    have h1 : σ * ‖(t : ℂ) * μ‖ ≤ ((t : ℂ) * μ).im := by
      rw [hn]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left hμ ht]
    have h2 := freeHt_low (Ω := 1) hσ.le hσ1 h1 zero_le_one
    rw [Complex.ofReal_one, hn] at h2
    have h3 : 0 ≤ σ / 4 * (t * ‖μ‖) := by positivity
    linarith
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => Complex.log (1 + t * μ))
    (f' := fun t : ℝ => μ / (1 + t * μ)) (C := 4 * ‖μ‖ / σ)
    (fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + t * μ) μ t := by
        have h2 := (((hasDerivAt_id' t).ofReal_comp).mul_const μ).const_add 1
        simpa using h2
      exact (h1.clog_real (hne t ht.1)).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_div]
      refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (hlow t ht.1)).trans_eq ?_
      field_simp)
  simpa using h

/-- The plane kernel at the origin: `κ₀ + (4π)⁻¹log μ` with one real constant `κ₀`, up to
`4|μ|log(1 + 1/|μ|)/σ² + 26|μ|/σ`. -/
private lemma freeHt_origin : ∃ κ₀ : ℝ, ∀ (σ : ℝ) (μ : ℂ), 0 < σ → σ ≤ 1 → σ * ‖μ‖ ≤ μ.im →
    0 < μ.im → ‖Free.planeKernel (4 + μ) 0 - ((κ₀ : ℂ) + Complex.log μ / (4 * (π : ℂ)))‖ ≤
      4 * ‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2 + 26 * ‖μ‖ / σ := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (ℝ × ℝ), Q = Set.Ioc (-π) π ×ˢ Set.Ioc (-π) π := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set (ℝ × ℝ), D = {θ | θ.1 ^ 2 + θ.2 ^ 2 ≤ 1} := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ × ℝ → ℝ, ω = fun θ =>
      2 - 2 * Real.cos θ.1 + (2 - 2 * Real.cos θ.2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ × ℝ → ℝ, q = fun θ => θ.1 ^ 2 + θ.2 ^ 2 := ⟨_, rfl⟩
  have hQm : MeasurableSet Q := hQ ▸ measurableSet_Ioc.prod measurableSet_Ioc
  have hDm : MeasurableSet D := hD ▸ measurableSet_le (by fun_prop) measurable_const
  have hωc : Continuous ω := by rw [hω]; fun_prop
  have hqc : Continuous q := by rw [hq]; fun_prop
  have hDone : ∀ θ ∈ D, |θ.1| ≤ 1 ∧ |θ.2| ≤ 1 := by
    intro θ hθ
    rw [hD] at hθ
    have h : θ.1 ^ 2 + θ.2 ^ 2 ≤ 1 := hθ
    exact ⟨(sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg θ.2]),
      (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg θ.1])⟩
  have hDQ : D ⊆ Q := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hDone θ hθ
    rw [abs_le] at h1 h2
    rw [hQ]
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hQcpt : Q ⊆ Set.Icc (-π) π ×ˢ Set.Icc (-π) π :=
    hQ ▸ Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hQfin : volume Q ≠ ⊤ :=
    ((measure_mono hQcpt).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hQvol : volume.real Q = (2 * π) ^ 2 := by
    rw [hQ, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Ioc_of_le (by linarith)]
    ring
  have hωlow : ∀ θ ∈ Q, 2 / 5 * q θ ≤ ω θ := by
    intro θ hθ
    have h := hQcpt hθ
    have h1 := freeHt_cos_low (t := θ.1) (abs_le.2 ⟨h.1.1, h.1.2⟩)
    have h2 := freeHt_cos_low (t := θ.2) (abs_le.2 ⟨h.2.1, h.2.2⟩)
    simp only [hq, hω]
    linarith
  have hcos : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ t ^ 2 - (2 - 2 * Real.cos t) ∧
      t ^ 2 - (2 - 2 * Real.cos t) ≤ t ^ 4 / 9 := by
    intro t ht
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 := (abs_le.1 (Real.cos_bound ht)).2
    have h3 : |t| ^ 4 = t ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h3] at h2
    have h4 : 0 ≤ t ^ 4 := by positivity
    constructor <;> linarith
  have hqω : ∀ θ ∈ D, 0 ≤ q θ - ω θ ∧ q θ - ω θ ≤ q θ ^ 2 / 9 := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hDone θ hθ
    have a := hcos θ.1 h1
    have b := hcos θ.2 h2
    simp only [hq, hω]
    refine ⟨by linarith [a.1, b.1], ?_⟩
    nlinarith [a.2, b.2, mul_nonneg (sq_nonneg θ.1) (sq_nonneg θ.2)]
  have hq0 : ∀ θ, 0 ≤ q θ := fun θ => by rw [hq]; positivity
  have hω0 : ∀ θ, 0 ≤ ω θ := fun θ => by
    rw [hω]; simp only
    linarith [Real.cos_le_one θ.1, Real.cos_le_one θ.2]
  have hqzero : ∀ θ ∈ D, q θ = 0 → ω θ = 0 := by
    intro θ hθ h
    have h1 := (hqω θ hθ).1
    rw [h] at h1
    linarith [hω0 θ]
  have hqpos : ∀ θ, θ ∉ D → 1 < q θ := by
    intro θ hθ
    rw [hD] at hθ
    have : ¬ θ.1 ^ 2 + θ.2 ^ 2 ≤ 1 := hθ
    rw [hq]; exact not_le.1 this
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ, f = fun θ =>
      (ω θ)⁻¹ - D.indicator (fun θ => (q θ)⁻¹) θ := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]; exact hωc.measurable.inv.sub (hqc.measurable.inv.indicator hDm)
  have hfb : ∀ θ ∈ Q, ‖f θ‖ ≤ 3 := by
    intro θ hθ
    have hlow := hωlow θ hθ
    rw [Real.norm_eq_abs, hf]
    simp only
    by_cases hθD : θ ∈ D
    · rw [Set.indicator_of_mem hθD]
      rcases eq_or_lt_of_le (hq0 θ) with h | h
      · rw [hqzero θ hθD h.symm, ← h]
        simp
      · have hw : 0 < ω θ := by linarith
        obtain ⟨d0, d1⟩ := hqω θ hθD
        have e : (ω θ)⁻¹ - (q θ)⁻¹ = (q θ - ω θ) / (ω θ * q θ) := by
          field_simp
        rw [e, abs_of_nonneg (div_nonneg d0 (by positivity)), div_le_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hlow h.le
        nlinarith [sq_nonneg (q θ)]
    · rw [Set.indicator_of_notMem hθD, sub_zero]
      have h1 := hqpos θ hθD
      have hw : 2 / 5 ≤ ω θ := by linarith
      rw [abs_of_nonneg (inv_nonneg.2 (hω0 θ))]
      exact (inv_anti₀ (by norm_num) hw).trans (by norm_num)
  have hfi : IntegrableOn f Q :=
    Measure.integrableOn_of_bounded (M := 3) hQfin hfm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hQm hfb)
  refine ⟨-((4 * π ^ 2)⁻¹ * ∫ θ in Q, f θ), fun σ μ hσ hσ1 hμ hμim => ?_⟩
  have hm : 0 < ‖μ‖ := lt_of_lt_of_le hμim (Complex.im_le_norm μ)
  have hden : ∀ a : ℝ, (a : ℂ) + μ ≠ 0 := by
    intro a h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at this
    exact hμim.ne' this
  have hslit : ∀ a : ℝ, (a : ℂ) + μ ∈ Complex.slitPlane := by
    intro a
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    simpa using hμim.ne'
  have hA : Continuous fun θ => ((ω θ : ℂ) + μ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ => hden _
  have hB : Continuous fun θ => ((q θ : ℂ) + μ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ => hden _
  have hAi : IntegrableOn (fun θ => ((ω θ : ℂ) + μ)⁻¹) Q :=
    (hA.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hQcpt
  have hBi : IntegrableOn (D.indicator fun θ => ((q θ : ℂ) + μ)⁻¹) Q :=
    ((hB.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      hQcpt).indicator hDm
  -- the disk integral of the model
  have hdisk : ∫ θ in Q, D.indicator (fun θ => ((q θ : ℂ) + μ)⁻¹) θ =
      (π : ℂ) * (Complex.log (1 + μ) - Complex.log μ) := by
    rw [setIntegral_indicator hDm, Set.inter_eq_right.2 hDQ, hD, hq]
    exact freeHt_polar fun r => hslit _
  -- the kernel at the origin as an integral over the square
  have hker : Free.planeKernel (4 + μ) 0 =
      -(((2 * π : ℂ) ^ 2)⁻¹ * ∫ θ in Q, ((ω θ : ℂ) + μ)⁻¹) := by
    rw [freeHt_plane]
    refine congrArg (fun J => -(((2 * π : ℂ) ^ 2)⁻¹ * J)) ?_
    have h0 : ∀ a b : ℝ, Complex.exp (Complex.I * ((a * ((0 : ℤ × ℤ).1 : ℝ) +
        b * ((0 : ℤ × ℤ).2 : ℝ) : ℝ) : ℂ)) = 1 := by
      intro a b
      simp
    simp only [h0, one_mul]
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun a b : ℝ =>
        (((2 - 2 * Real.cos a + (2 - 2 * Real.cos b) : ℝ) : ℂ) + μ)⁻¹ := ⟨_, rfl⟩
    have hper : ∀ a, Function.Periodic (F a) (2 * π) := fun a b => by
      simp only [hF, Real.cos_add_two_pi]
    have hperI : Function.Periodic (fun a => ∫ b in (0 : ℝ)..2 * π, F a b) (2 * π) := fun a => by
      simp only [hF, Real.cos_add_two_pi]
    have heq : (∫ a in (0 : ℝ)..2 * π, ∫ b in (0 : ℝ)..2 * π, F a b) =
        ∫ a in (-π)..π, ∫ b in (-π)..π, F a b := by
      rw [freeHt_periodic hperI]
      exact intervalIntegral.integral_congr fun a _ => freeHt_periodic (hper a)
    have hle : -π ≤ π := by linarith
    have hprod : ∫ θ in Q, ((ω θ : ℂ) + μ)⁻¹ = ∫ a in (-π)..π, ∫ b in (-π)..π, F a b := by
      rw [hQ, Measure.volume_eq_prod, setIntegral_prod]
      · simp only [intervalIntegral.integral_of_le hle, hF, hω]
      · have := hAi
        rwa [hQ] at this
    rw [hprod, ← heq]
    simp only [hF]
  have hE : ∫ θ in Q, (((ω θ : ℂ) + μ)⁻¹ - D.indicator (fun θ => ((q θ : ℂ) + μ)⁻¹) θ -
        (f θ : ℂ)) =
      (∫ θ in Q, ((ω θ : ℂ) + μ)⁻¹) - (π : ℂ) * (Complex.log (1 + μ) - Complex.log μ) -
        ((∫ θ in Q, f θ : ℝ) : ℂ) := by
    have h1 : IntegrableOn (fun θ => (f θ : ℂ)) Q := hfi.ofReal
    have h2 : IntegrableOn (fun θ => ((ω θ : ℂ) + μ)⁻¹ -
        D.indicator (fun θ => ((q θ : ℂ) + μ)⁻¹) θ) Q := Integrable.sub hAi hBi
    rw [integral_sub h2 h1, integral_sub hAi hBi, hdisk, integral_complex_ofReal]
  have hmain : Free.planeKernel (4 + μ) 0 -
        (((-((4 * π ^ 2)⁻¹ * ∫ θ in Q, f θ) : ℝ) : ℂ) + Complex.log μ / (4 * (π : ℂ))) =
      -((((4 * π ^ 2)⁻¹ : ℝ) : ℂ) * ∫ θ in Q, (((ω θ : ℂ) + μ)⁻¹ -
          D.indicator (fun θ => ((q θ : ℂ) + μ)⁻¹) θ - (f θ : ℂ))) -
        Complex.log (1 + μ) / (4 * (π : ℂ)) := by
    have hπC : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    rw [hker, hE]
    push_cast
    field_simp
    ring
  -- the pointwise bound
  obtain ⟨B, hBd⟩ : ∃ B : ℝ × ℝ → ℝ, B = fun θ =>
      D.indicator (fun θ => 44 * ‖μ‖ / σ ^ 2 * (q θ + ‖μ‖)⁻¹) θ + 25 * ‖μ‖ / σ := ⟨_, rfl⟩
  have hpt : ∀ θ ∈ Q, ‖((ω θ : ℂ) + μ)⁻¹ - D.indicator (fun θ => ((q θ : ℂ) + μ)⁻¹) θ -
      (f θ : ℂ)‖ ≤ B θ := by
    intro θ hθ
    have hlow := hωlow θ hθ
    have hc : (f θ : ℂ) = (ω θ : ℂ)⁻¹ - D.indicator (fun θ => (q θ : ℂ)⁻¹) θ := by
      rw [hf]
      by_cases h : θ ∈ D
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hwl := freeHt_low hσ.le hσ1 hμ (hω0 θ)
    have hql := freeHt_low hσ.le hσ1 hμ (hq0 θ)
    have hqm : 0 < q θ + ‖μ‖ := by linarith [hq0 θ]
    by_cases hθD : θ ∈ D
    · have hBθ : B θ = 44 * ‖μ‖ / σ ^ 2 * (q θ + ‖μ‖)⁻¹ + 25 * ‖μ‖ / σ := by
        simp only [hBd, Set.indicator_of_mem hθD]
      have h25 : 0 ≤ 25 * ‖μ‖ / σ := by positivity
      rw [hc, hBθ, Set.indicator_of_mem hθD, Set.indicator_of_mem hθD]
      rcases eq_or_lt_of_le (hq0 θ) with h | h
      · rw [hqzero θ hθD h.symm, ← h]
        simp only [Complex.ofReal_zero, zero_add, _root_.inv_zero, sub_self, norm_zero]
        positivity
      · have hw : 0 < ω θ := by linarith
        obtain ⟨d0, d1⟩ := hqω θ hθD
        have hwC : (ω θ : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
        have hqC : (q θ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
        have hid : ((ω θ : ℂ) + μ)⁻¹ - ((q θ : ℂ) + μ)⁻¹ - ((ω θ : ℂ)⁻¹ - (q θ : ℂ)⁻¹) =
            μ * (((ω θ - q θ) / (ω θ * q θ) : ℝ) : ℂ) *
              (((q θ : ℂ) + μ)⁻¹ + (q θ : ℂ) * (((ω θ : ℂ) + μ)⁻¹ * ((q θ : ℂ) + μ)⁻¹)) := by
          have e1 := hden (ω θ)
          have e2 := hden (q θ)
          push_cast
          field_simp
          ring
        rw [hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |(ω θ - q θ) / (ω θ * q θ)| ≤ 1 := by
          rw [abs_div, abs_of_nonpos (by linarith : ω θ - q θ ≤ 0),
            abs_of_nonneg (by positivity : 0 ≤ ω θ * q θ), div_le_one (by positivity)]
          have h2 := mul_le_mul_of_nonneg_right hlow h.le
          nlinarith [sq_nonneg (q θ)]
        have h3 : ‖((q θ : ℂ) + μ)⁻¹‖ ≤ 4 / (σ * (q θ + ‖μ‖)) := by
          rw [norm_inv]
          refine (inv_anti₀ (by positivity) hql).trans_eq ?_
          field_simp
        have h4 : q θ * ‖((ω θ : ℂ) + μ)⁻¹‖ ≤ 10 / σ := by
          have h5 : σ / 10 * q θ ≤ ‖(ω θ : ℂ) + μ‖ := by
            have h6 := mul_le_mul_of_nonneg_left hlow hσ.le
            have h7 : 0 ≤ σ * ‖μ‖ := by positivity
            nlinarith
          have h8 : ‖((ω θ : ℂ) + μ)⁻¹‖ ≤ (σ / 10 * q θ)⁻¹ := by
            rw [norm_inv]; exact inv_anti₀ (by positivity) h5
          refine (mul_le_mul_of_nonneg_left h8 h.le).trans_eq ?_
          field_simp
        have h9 : ‖((q θ : ℂ) + μ)⁻¹ +
              (q θ : ℂ) * (((ω θ : ℂ) + μ)⁻¹ * ((q θ : ℂ) + μ)⁻¹)‖ ≤
            11 / σ * (4 / (σ * (q θ + ‖μ‖))) := by
          have h10 : ((q θ : ℂ) + μ)⁻¹ +
                (q θ : ℂ) * (((ω θ : ℂ) + μ)⁻¹ * ((q θ : ℂ) + μ)⁻¹) =
              (1 + (q θ : ℂ) * ((ω θ : ℂ) + μ)⁻¹) * ((q θ : ℂ) + μ)⁻¹ := by ring
          rw [h10, norm_mul]
          refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le]
          have h11 : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ]; linarith
          have h12 : 11 / σ = 1 / σ + 10 / σ := by ring
          linarith
        have h13 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg μ)) h9
          (norm_nonneg _) (by positivity)
        refine h13.trans ?_
        have h14 : ‖μ‖ * 1 * (11 / σ * (4 / (σ * (q θ + ‖μ‖)))) =
            44 * ‖μ‖ / σ ^ 2 * (q θ + ‖μ‖)⁻¹ := by
          field_simp
          ring
        linarith
    · have hBθ : B θ = 25 * ‖μ‖ / σ := by
        simp only [hBd, Set.indicator_of_notMem hθD, zero_add]
      rw [hc, hBθ, Set.indicator_of_notMem hθD, Set.indicator_of_notMem hθD, sub_zero, sub_zero]
      have h1 := hqpos θ hθD
      have hw : 2 / 5 ≤ ω θ := by linarith
      have hw0 : 0 < ω θ := by linarith
      have hwC : (ω θ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
      have hid : ((ω θ : ℂ) + μ)⁻¹ - (ω θ : ℂ)⁻¹ =
          -(μ * ((ω θ : ℂ)⁻¹ * ((ω θ : ℂ) + μ)⁻¹)) := by
        have e1 := hden (ω θ)
        field_simp
        ring
      rw [hid, norm_neg, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hw0.le]
      have h2 : σ / 4 * ω θ ≤ ‖(ω θ : ℂ) + μ‖ := by
        have h3 : 0 ≤ σ / 4 * ‖μ‖ := by positivity
        linarith
      have h4 : (ω θ)⁻¹ ≤ 5 / 2 := (inv_anti₀ (by norm_num) hw).trans_eq (by norm_num)
      have h5 : (‖(ω θ : ℂ) + μ‖)⁻¹ ≤ 10 / σ := by
        have h6 : σ / 10 ≤ ‖(ω θ : ℂ) + μ‖ := by
          have h7 := mul_le_mul_of_nonneg_left hw (show 0 ≤ σ / 4 by positivity)
          linarith
        refine (inv_anti₀ (by positivity) h6).trans_eq ?_
        field_simp
      have h8 := mul_le_mul_of_nonneg_left
        (mul_le_mul h4 h5 (by positivity) (by norm_num)) (norm_nonneg μ)
      refine h8.trans_eq ?_
      ring
  -- the integral of the bound
  have hqm : Continuous fun θ => (q θ + ‖μ‖)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun θ => by
      have := hq0 θ
      positivity
  have hqmi : IntegrableOn (fun θ => (q θ + ‖μ‖)⁻¹) Q :=
    (hqm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hQcpt
  have hreal : ∫ θ in D, (q θ + ‖μ‖)⁻¹ = π * Real.log (1 + 1 / ‖μ‖) := by
    have h1 := freeHt_polar (ν := (‖μ‖ : ℂ)) fun r => by
      rw [← Complex.ofReal_add, Complex.ofReal_mem_slitPlane]
      positivity
    have h2 : ∫ θ in {θ : ℝ × ℝ | θ.1 ^ 2 + θ.2 ^ 2 ≤ 1},
          (((θ.1 ^ 2 + θ.2 ^ 2 : ℝ) : ℂ) + (‖μ‖ : ℂ))⁻¹ =
        ((∫ θ in D, (q θ + ‖μ‖)⁻¹ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← hD]
      refine setIntegral_congr_fun hDm fun θ _ => ?_
      simp only [hq]
      push_cast
      ring
    have h3 : (π : ℂ) * (Complex.log (1 + (‖μ‖ : ℂ)) - Complex.log (‖μ‖ : ℂ)) =
        ((π * Real.log (1 + 1 / ‖μ‖) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity),
        ← Complex.ofReal_log hm.le, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        ← Real.log_div (by positivity) hm.ne']
      congr 3
      field_simp
      ring
    rw [h2, h3] at h1
    exact_mod_cast h1
  have hBint : ∫ θ in Q, B θ = 44 * ‖μ‖ / σ ^ 2 * (π * Real.log (1 + 1 / ‖μ‖)) +
      25 * ‖μ‖ / σ * (2 * π) ^ 2 := by
    have h1 : IntegrableOn (D.indicator fun θ => 44 * ‖μ‖ / σ ^ 2 * (q θ + ‖μ‖)⁻¹) Q :=
      (hqmi.const_mul _).indicator hDm
    have h2 : IntegrableOn (fun _ : ℝ × ℝ => 25 * ‖μ‖ / σ) Q := integrableOn_const hQfin
    simp only [hBd]
    rw [integral_add h1 h2, setIntegral_indicator hDm, Set.inter_eq_right.2 hDQ,
      integral_const_mul, hreal, setIntegral_const, hQvol, smul_eq_mul]
    ring
  have hBi' : IntegrableOn B Q := by
    rw [hBd]
    exact Integrable.add ((hqmi.const_mul _).indicator hDm) (integrableOn_const hQfin)
  have hnorm := norm_integral_le_of_norm_le (μ := volume.restrict Q) hBi'
    (ae_restrict_of_forall_mem hQm hpt)
  rw [hBint] at hnorm
  rw [hmain]
  refine (norm_sub_le _ _).trans ?_
  have hL : 0 ≤ Real.log (1 + 1 / ‖μ‖) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ 1 / ‖μ‖ := by positivity
    linarith
  have h1 : ‖-((((4 * π ^ 2)⁻¹ : ℝ) : ℂ) * ∫ θ in Q, (((ω θ : ℂ) + μ)⁻¹ -
        D.indicator (fun θ => ((q θ : ℂ) + μ)⁻¹) θ - (f θ : ℂ)))‖ ≤
      4 * ‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2 + 25 * ‖μ‖ / σ := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans ?_
    have h2 : (4 * π ^ 2)⁻¹ * (44 * ‖μ‖ / σ ^ 2 * (π * Real.log (1 + 1 / ‖μ‖)) +
          25 * ‖μ‖ / σ * (2 * π) ^ 2) =
        11 / π * (‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2) + 25 * ‖μ‖ / σ := by
      field_simp
      ring
    have h3 : 11 / π ≤ 4 := by rw [div_le_iff₀ hπ]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3
      (show 0 ≤ ‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2 by positivity)
    have h5 : 4 * (‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2) =
        4 * ‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2 := by ring
    linarith
  have h6 : ‖Complex.log (1 + μ) / (4 * (π : ℂ))‖ ≤ ‖μ‖ / σ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_ofNat,
      div_le_iff₀ (by positivity)]
    refine (freeHt_log hσ hσ1 hμ hμim).trans ?_
    have h7 : 0 ≤ ‖μ‖ / σ := by positivity
    have h8 := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ 4 * π by linarith) h7
    have h9 : 4 * ‖μ‖ / σ = ‖μ‖ / σ * 4 := by ring
    linarith
  have h10 : 26 * ‖μ‖ / σ = 25 * ‖μ‖ / σ + ‖μ‖ / σ := by ring
  linarith

end

/-- The free pencil of §23.2 [sub:warm-lift-2] with a constant spectral term is invertible, and its
inverse is the Fourier kernel at `z = 4 + ζ`; it is translation invariant and symmetric. -/
theorem freeHt_kernel {l : ℕ} [NeZero l] {ζ : ℂ} (hζ : 0 < ζ.im) :
    IsUnit (fieldPencil (respHam (0 : Site l → ℝ)) 4 1 fun _ => ζ).det ∧
      unitG 4 (fun _ : Site l => ζ) 0 = freeKernel l (4 + ζ) ∧
      (∀ x y w : Site l, freeKernel l (4 + ζ) (x + w) (y + w) = freeKernel l (4 + ζ) x y) ∧
      ∀ x y : Site l, freeKernel l (4 + ζ) x y = freeKernel l (4 + ζ) y x := by
  have hz : (4 + ζ).im ≠ 0 := by simpa using hζ.ne'
  have hP : fieldPencil (respHam (0 : Site l → ℝ)) 4 1 (fun _ => ζ) =
      Anderson2D.hopping l - (4 + ζ) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have h0 : respHam (0 : Site l → ℝ) = Anderson2D.hopping l := by
      have : (fun x : Site l => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = 0 := by
        funext x; simp
      rw [respHam, this, Matrix.diagonal_zero', add_zero]
    have h1 : (fun _ : Site l => ((4 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ζ) = fun _ => 4 + ζ := by
      funext _; simp
    rw [root_pencil_eq, h0, h1, Matrix.smul_one_eq_diagonal]
  have hR := hopping_sub_smul_mul_freeKernel (L := l) (4 + ζ) hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP]
    exact Matrix.isUnit_det_of_right_inverse hR
  · rw [unitG, hP]
    exact Matrix.inv_eq_right_inv hR
  · intro x y w
    simp only [freeKernel, Matrix.of_apply, add_sub_add_right_eq_sub]
  · intro x y
    have hsym : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
      ext a b
      have h₁ : ∀ e : Site l, (a = b + e) ↔ (b = a - e) := fun e => by
        constructor <;> rintro rfl <;> abel
      have h₂ : ∀ e : Site l, (a = b - e) ↔ (b = a + e) := fun e => by
        constructor <;> rintro rfl <;> abel
      simp only [Matrix.transpose_apply, Anderson2D.hopping, Matrix.of_apply, h₁, h₂]
      ring
    have hF : (freeKernel l (4 + ζ))ᵀ = freeKernel l (4 + ζ) := by
      rw [← Matrix.inv_eq_right_inv hR, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, hsym]
    have := congrFun (congrFun hF y) x
    rwa [Matrix.transpose_apply] at this

/-- The diagonal before (23.7) [eq:G46]: with `ζ` in units of `h²`, `|ζ| ≤ Λ` and `Im ζ ≥ 1/Λ`, it
is `(2π)⁻¹log h + (4π)⁻¹log ζ + κ₀` with one real constant `κ₀`, up to the lattice error `Λ⁶h²(1 +
log(1/h))` and the period images `Λ^{2N+6}S^{−N}`. -/
theorem free_diag : ∃ κ₀ : ℝ, ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h Lam : ℝ) (ζ : ℂ),
    0 < h → h ≤ 1 → 1 ≤ h * l → 1 ≤ Lam → ‖ζ‖ ≤ Lam → 1 / Lam ≤ ζ.im → ∀ x : Site l,
      ‖freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ζ) x x -
          (((Real.log h / (2 * Real.pi) + κ₀ : ℝ) : ℂ) + Complex.log ζ / (4 * (Real.pi : ℂ)))‖ ≤
        C * (Lam ^ 6 * (h ^ 2 * (1 + Real.log (1 / h))) +
          Lam ^ (2 * N + 6) * ((h * l) ^ N)⁻¹) := by
  obtain ⟨κ₀, hor⟩ := freeHt_origin
  refine ⟨κ₀, fun N => ⟨34 + 24576 * N.factorial * 64 ^ (N + 1), by positivity, ?_⟩⟩
  intro l _ h Lam ζ h0 h1 hl hL hζ hζim x
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, μ = ((h ^ 2 : ℝ) : ℂ) * ζ := ⟨_, rfl⟩
  rw [← hμ]
  have hL0 : (0 : ℝ) < Lam := by linarith
  have hh2 : 0 < h ^ 2 := by positivity
  have hζim0 : 0 < ζ.im := lt_of_lt_of_le (by positivity) hζim
  have hζ0 : ζ ≠ 0 := fun h => by
    rw [h] at hζim0
    exact lt_irrefl _ hζim0
  have hζpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hζlow : 1 / Lam ≤ ‖ζ‖ := hζim.trans (Complex.im_le_norm ζ)
  have hμim : μ.im = h ^ 2 * ζ.im := by rw [hμ, Complex.im_ofReal_mul]
  have hμn : ‖μ‖ = h ^ 2 * ‖ζ‖ := by
    rw [hμ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh2.le]
  have hμim0 : 0 < μ.im := by rw [hμim]; positivity
  have hm : 0 < ‖μ‖ := by rw [hμn]; positivity
  -- the angle of the spectral term
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ζ.im / ‖ζ‖ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ div_pos hζim0 hζpos
  have hσ1 : σ ≤ 1 := by
    rw [hσ, div_le_one hζpos]; exact Complex.im_le_norm ζ
  have hσμ : σ * ‖μ‖ ≤ μ.im := by
    rw [hσ, hμn, hμim]
    apply le_of_eq
    field_simp
  have hσinv : σ⁻¹ ≤ Lam ^ 2 := by
    rw [hσ, inv_div, div_le_iff₀ hζim0]
    have h2 := mul_le_mul_of_nonneg_left hζim (sq_nonneg Lam)
    have h3 : Lam ^ 2 * (1 / Lam) = Lam := by field_simp
    linarith
  have hlogh : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  -- the value at the origin
  have horigin : ‖Free.planeKernel (4 + μ) 0 -
        (((Real.log h / (2 * Real.pi) + κ₀ : ℝ) : ℂ) + Complex.log ζ / (4 * (Real.pi : ℂ)))‖ ≤
      34 * (Lam ^ 6 * (h ^ 2 * (1 + Real.log (1 / h)))) := by
    have htarget : ((Real.log h / (2 * Real.pi) + κ₀ : ℝ) : ℂ) +
          Complex.log ζ / (4 * (Real.pi : ℂ)) =
        (κ₀ : ℂ) + Complex.log μ / (4 * (Real.pi : ℂ)) := by
      have hlog : Complex.log μ = ((2 * Real.log h : ℝ) : ℂ) + Complex.log ζ := by
        rw [hμ, Complex.log_ofReal_mul hh2 hζ0, Real.log_pow]
        push_cast
        ring
      have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hlog]
      push_cast
      field_simp
      ring
    rw [htarget]
    refine (hor σ μ hσ0 hσ1 hσμ hμim0).trans ?_
    have hmup : ‖μ‖ ≤ h ^ 2 * Lam := by
      rw [hμn]; exact mul_le_mul_of_nonneg_left hζ hh2.le
    have hmlow : h ^ 2 / Lam ≤ ‖μ‖ := by
      rw [hμn, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hζlow hh2.le
    have hlog : Real.log (1 + 1 / ‖μ‖) ≤ 2 * Lam * (1 + Real.log (1 / h)) := by
      have h2 : 1 / ‖μ‖ ≤ Lam / h ^ 2 := by
        refine (one_div_le_one_div_of_le (by positivity) hmlow).trans_eq ?_
        rw [one_div_div]
      have h3 : 1 ≤ Lam / h ^ 2 := by
        rw [le_div_iff₀ hh2]
        have : h ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
        linarith
      have h4 : Real.log (1 + 1 / ‖μ‖) ≤ Real.log (2 * (Lam / h ^ 2)) :=
        Real.log_le_log (by positivity) (by linarith)
      have h5 : Real.log (2 * (Lam / h ^ 2)) =
          Real.log 2 + Real.log Lam + 2 * Real.log (1 / h) := by
        rw [Real.log_mul two_ne_zero (by positivity), Real.log_div hL0.ne' hh2.ne',
          Real.log_pow, one_div, Real.log_inv]
        push_cast
        ring
      have h6 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have h7 := Real.log_le_sub_one_of_pos hL0
      have h8 := mul_le_mul_of_nonneg_right hL hlogh
      nlinarith
    have hA : ‖μ‖ / σ ^ 2 ≤ h ^ 2 * Lam ^ 5 := by
      have h2 : ‖μ‖ / σ ^ 2 = ‖μ‖ * (σ⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      rw [h2]
      refine (mul_le_mul hmup (pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) hσinv 2)
        (by positivity) (by positivity)).trans_eq ?_
      ring
    have hB : ‖μ‖ / σ ≤ h ^ 2 * Lam ^ 3 := by
      rw [div_eq_mul_inv]
      refine (mul_le_mul hmup hσinv (inv_nonneg.2 hσ0.le) (by positivity)).trans_eq ?_
      ring
    have hL36 : Lam ^ 3 ≤ Lam ^ 6 := pow_le_pow_right₀ hL (by norm_num)
    have hlog0 : 0 ≤ Real.log (1 + 1 / ‖μ‖) := by
      refine Real.log_nonneg ?_
      have : 0 ≤ 1 / ‖μ‖ := by positivity
      linarith
    have hT1 : 4 * ‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2 ≤
        8 * (Lam ^ 6 * (h ^ 2 * (1 + Real.log (1 / h)))) := by
      have h2 : 4 * ‖μ‖ * Real.log (1 + 1 / ‖μ‖) / σ ^ 2 =
          4 * (‖μ‖ / σ ^ 2 * Real.log (1 + 1 / ‖μ‖)) := by ring
      have h3 := mul_le_mul hA hlog hlog0 (by positivity)
      have h4 : h ^ 2 * Lam ^ 5 * (2 * Lam * (1 + Real.log (1 / h))) =
          2 * (Lam ^ 6 * (h ^ 2 * (1 + Real.log (1 / h)))) := by ring
      linarith
    have hT2 : 26 * ‖μ‖ / σ ≤ 26 * (Lam ^ 6 * (h ^ 2 * (1 + Real.log (1 / h)))) := by
      have h2 : 26 * ‖μ‖ / σ = 26 * (‖μ‖ / σ) := by ring
      have h3 : h ^ 2 * Lam ^ 3 ≤ Lam ^ 6 * (h ^ 2 * (1 + Real.log (1 / h))) := by
        have h4 := mul_le_mul_of_nonneg_left hL36 hh2.le
        have h5 : 0 ≤ Lam ^ 6 * h ^ 2 * Real.log (1 / h) := mul_nonneg (by positivity) hlogh
        linarith
      linarith
    linarith
  -- the period images
  have himages : ‖freeKernel l (4 + μ) x x - Free.planeKernel (4 + μ) 0‖ ≤
      24576 * N.factorial * 64 ^ (N + 1) * (Lam ^ (2 * N + 6) * ((h * l) ^ N)⁻¹) := by
    obtain ⟨r, hr⟩ : ∃ r, r = √Lam := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := by rw [hr]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hr0 : 0 < r := by linarith
    have hr2 : r ^ 2 = Lam := by rw [hr]; exact Real.sq_sqrt hL0.le
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = h * l := ⟨_, rfl⟩
    have hS1 : 1 ≤ S := hS ▸ hl
    have hS0 : 0 < S := by linarith
    have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
    -- the decay rate
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h / (32 * r ^ 3) := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := hρ ▸ div_pos h0 (by positivity)
    have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, div_le_one (by positivity)]; linarith
    have hsqm : √‖μ‖ = h * √‖ζ‖ := by
      rw [hμn, Real.sqrt_mul hh2.le, Real.sqrt_sq h0.le]
    have hsζlow : 1 / r ≤ √‖ζ‖ := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [_root_.one_div_pow, hr2]; exact hζlow
    have hsζup : √‖ζ‖ ≤ r := by
      rw [hr]; exact Real.sqrt_le_sqrt hζ
    have hsζ0 : 0 < √‖ζ‖ := Real.sqrt_pos.2 hζpos
    have hρσ : ρ ≤ σ * √‖μ‖ / 32 := by
      have h2 : σ * √‖μ‖ = h * (ζ.im / √‖ζ‖) := by
        have h3 : √‖ζ‖ * √‖ζ‖ = ‖ζ‖ := Real.mul_self_sqrt (norm_nonneg _)
        have h4 : σ * √‖ζ‖ = ζ.im / √‖ζ‖ := by
          rw [hσ, div_mul_eq_mul_div, div_eq_div_iff hζpos.ne' hsζ0.ne', mul_assoc, h3]
        rw [hsqm, ← h4]; ring
      have h5 : 1 / r ^ 3 ≤ ζ.im / √‖ζ‖ := by
        have h6 : 1 / r ^ 3 = (1 / Lam) / r := by
          rw [← hr2]; field_simp
        rw [h6]
        exact div_le_div₀ hζim0.le hζim hsζ0 hsζup
      have h7 := mul_le_mul_of_nonneg_left h5 h0.le
      have h8 : ρ = h * (1 / r ^ 3) / 32 := by rw [hρ]; ring
      rw [h2, h8]
      linarith
    have hfac : 1 / (σ ^ 2 * √‖μ‖) ≤ r ^ 9 / h := by
      have h2 : 1 / (σ ^ 2 * √‖μ‖) = (σ⁻¹) ^ 2 * (√‖μ‖)⁻¹ := by
        rw [one_div, mul_inv, inv_pow]
      have h3 : (√‖μ‖)⁻¹ ≤ r / h := by
        have h4 : h / r ≤ √‖μ‖ := by
          rw [hsqm, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hsζlow h0.le
        refine (inv_anti₀ (by positivity) h4).trans_eq ?_
        rw [inv_div]
      rw [h2]
      refine (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) hσinv 2) h3
        (by positivity) (by positivity)).trans_eq ?_
      rw [← hr2]; ring
    obtain ⟨a, ha⟩ : ∃ a, a = ρ * l := ⟨_, rfl⟩
    have ha0 : 0 < a := ha ▸ mul_pos hρ0 hl0
    have haS : a = S / (32 * r ^ 3) := by rw [ha, hρ, hS]; ring
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2048 * r ^ 9 / S * (N.factorial * (2 / a) ^ N) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    -- one image
    have hone : ∀ k : ℤ × ℤ, k ≠ 0 →
        ‖Free.planeKernel (4 + μ) ((l : ℤ) * k.1, (l : ℤ) * k.2)‖ ≤
          K * (Real.exp (-(a / 2 * max |(k.1 : ℝ)| |(k.2 : ℝ)|)) /
            max |(k.1 : ℝ)| |(k.2 : ℝ)|) := by
      intro k hk
      have hlZ : (l : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne l)
      have hy : (((l : ℤ) * k.1, (l : ℤ) * k.2) : ℤ × ℤ) ≠ 0 := by
        intro h
        rw [Prod.mk_eq_zero] at h
        exact hk (Prod.ext ((mul_eq_zero.1 h.1).resolve_left hlZ)
          ((mul_eq_zero.1 h.2).resolve_left hlZ))
      obtain ⟨n, hn⟩ : ∃ n : ℝ, n = max |(k.1 : ℝ)| |(k.2 : ℝ)| := ⟨_, rfl⟩
      have hn1 : 1 ≤ n := by
        rcases eq_or_ne k.1 0 with h | h
        · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h h2)
          rw [hn]
          exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs h2)
        · rw [hn]
          exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs h)
      have hmax : max |((((l : ℤ) * k.1 : ℤ)) : ℝ)| |((((l : ℤ) * k.2 : ℤ)) : ℝ)| = l * n := by
        push_cast
        rw [abs_mul, abs_mul, abs_of_nonneg hl0.le, ← mul_max_of_nonneg _ _ hl0.le, hn]
      have h2 := freeHt_image hσ0 hσ1 hσμ hμim0 hρ0.le hρ1 hρσ
        ((l : ℤ) * k.1, (l : ℤ) * k.2) hy
      simp only at h2
      rw [hmax] at h2
      rw [← hn]
      refine h2.trans ?_
      have h3 : ρ * (l * n) = a * n := by rw [ha]; ring
      rw [h3]
      have h4 : Real.exp (-(a * n)) ≤
          (N.factorial * (2 / a) ^ N) * Real.exp (-(a / 2 * n)) := by
        have h5 : Real.exp (-(a * n)) ≤ Real.exp (-(a / 2)) * Real.exp (-(a / 2 * n)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ a / 2 by positivity)
          linarith
        have h6 : Real.exp (-(a / 2)) ≤ N.factorial * (2 / a) ^ N := by
          have h7 := Real.pow_div_factorial_le_exp (a / 2) (by positivity) N
          rw [Real.exp_neg]
          refine (inv_anti₀ (by positivity) h7).trans_eq ?_
          rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div]
        exact h5.trans (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le)
      have h8 : 2048 * Real.exp (-(a * n)) / (σ ^ 2 * √‖μ‖ * (l * n)) =
          2048 * (1 / (σ ^ 2 * √‖μ‖)) / l * (Real.exp (-(a * n)) / n) := by ring
      have h9 : 2048 * (1 / (σ ^ 2 * √‖μ‖)) / l ≤ 2048 * r ^ 9 / S := by
        have h10 : 2048 * r ^ 9 / S = 2048 * (r ^ 9 / h) / l := by
          rw [hS]; ring
        rw [h10]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num)) hl0.le
      rw [h8]
      have h11 : Real.exp (-(a * n)) / n ≤
          (N.factorial * (2 / a) ^ N) * (Real.exp (-(a / 2 * n)) / n) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h4 (by linarith)
      refine (mul_le_mul h9 h11 (div_nonneg (Real.exp_pos _).le (by linarith))
        (by positivity)).trans_eq ?_
      rw [hK]; ring
    -- the periodization
    have hz : 0 < (4 + μ).im := by simpa using hμim0
    have hper := freeKernel_hasSum_planeKernel l (4 + μ) hz x x
    simp only [sub_self, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, Nat.cast_zero,
      zero_add] at hper
    have hsplit := hper.sub (hasSum_ite_eq (0 : ℤ × ℤ) (Free.planeKernel (4 + μ) 0))
    obtain ⟨F, hF⟩ : ∃ F : ℤ × ℤ → ℝ, F = fun k => if k = 0 then 0 else
        Real.exp (-(a / 2 * max |(k.1 : ℝ)| |(k.2 : ℝ)|)) / max |(k.1 : ℝ)| |(k.2 : ℝ)| := ⟨_, rfl⟩
    have hF0 : 0 ≤ F := fun k => by
      rw [hF]; simp only [Pi.zero_apply]; split_ifs
      · exact le_rfl
      · exact div_nonneg (Real.exp_pos _).le (le_max_of_le_left (abs_nonneg _))
    have hFsum : ∀ T : Finset (ℤ × ℤ), ∑ k ∈ T, F k ≤ 12 / (a / 2) := fun T => by
      rw [hF]; exact freeHt_sum (by positivity) T
    have hFs : Summable F := summable_of_sum_le hF0 hFsum
    have hFt : ∑' k, F k ≤ 12 / (a / 2) := hFs.tsum_le_of_sum_le hFsum
    have hbound := hsplit.norm_le_of_bounded (hFs.hasSum.mul_left K) (fun k => by
      by_cases hk : k = 0
      · have h1 : F k = 0 := by rw [hF]; simp [hk]
        have h2 : (((l : ℤ) * k.1, (l : ℤ) * k.2) : ℤ × ℤ) = 0 := by
          rw [hk]; simp
        rw [h2, ite_eq_left hk, sub_self, norm_zero, h1, mul_zero]
      · have h1 : F k = Real.exp (-(a / 2 * max |(k.1 : ℝ)| |(k.2 : ℝ)|)) /
            max |(k.1 : ℝ)| |(k.2 : ℝ)| := by rw [hF]; simp only [ite_eq_right hk]
        rw [ite_eq_right hk, sub_zero, h1]
        exact hone k hk)
    refine hbound.trans ((mul_le_mul_of_nonneg_left hFt hK0).trans ?_)
    have h2 : K * (12 / (a / 2)) =
        24576 * N.factorial * 64 ^ (N + 1) * (r ^ (3 * N + 12) * (S ^ (N + 2))⁻¹) := by
      have h3 : 12 / (a / 2) = 12 * (2 / a) := by ring
      have h4 : 2 / a = 64 * r ^ 3 / S := by rw [haS]; field_simp; ring
      have h5 : (64 * r ^ 3 / S) ^ (N + 1) = 64 ^ (N + 1) * r ^ (3 * N + 3) / S ^ (N + 1) := by
        rw [div_pow, mul_pow, ← pow_mul, show 3 * (N + 1) = 3 * N + 3 by ring]
      have h6 : K * (12 / (a / 2)) =
          24576 * N.factorial * r ^ 9 / S * (64 * r ^ 3 / S) ^ (N + 1) := by
        rw [hK, h3, h4, pow_succ (64 * r ^ 3 / S) N]; ring
      rw [h6, h5, show 3 * N + 12 = 9 + (3 * N + 3) by ring, pow_add r 9,
        show N + 2 = (N + 1) + 1 by ring, pow_succ S (N + 1)]
      field_simp
    rw [h2, ← hS]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 : Lam ^ (2 * N + 6) = r ^ (4 * N + 12) := by
      rw [← hr2, ← pow_mul]
      congr 1
      ring
    rw [h7]
    exact mul_le_mul (pow_le_pow_right₀ hr1 (by omega))
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) (by positivity)
      (by positivity)
  -- the sum of the two errors
  have htri := norm_sub_le_norm_sub_add_norm_sub (freeKernel l (4 + μ) x x)
    (Free.planeKernel (4 + μ) 0)
    (((Real.log h / (2 * Real.pi) + κ₀ : ℝ) : ℂ) + Complex.log ζ / (4 * (Real.pi : ℂ)))
  have hX : 0 ≤ Lam ^ 6 * (h ^ 2 * (1 + Real.log (1 / h))) :=
    mul_nonneg (by positivity) (mul_nonneg hh2.le (by linarith))
  have hY : 0 ≤ Lam ^ (2 * N + 6) * ((h * l) ^ N)⁻¹ := by
    have : 0 ≤ h * (l : ℝ) := by linarith
    positivity
  have hc : (0 : ℝ) ≤ 24576 * N.factorial * 64 ^ (N + 1) := by positivity
  have h34 := mul_nonneg (show (0 : ℝ) ≤ 34 by norm_num) hY
  have hcX := mul_nonneg hc hX
  linarith

/-- The diagonal part of (23.7) [eq:G46]: at the same scaled spectral term the two diagonals differ
by the real constant `c` of (23.2) [eq:G41]. -/
theorem free_lead (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (h h' Lam : ℝ)
    (ζ : ℂ), 0 < h → h ≤ h' → h' ≤ 1 → 1 ≤ h * l → 1 ≤ h' * l' → 1 ≤ Lam → ‖ζ‖ ≤ Lam →
    1 / Lam ≤ ζ.im → ∀ (x : Site l) (a : Site l'),
      ‖freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ζ) x x -
          freeKernel l' (4 + ((h' ^ 2 : ℝ) : ℂ) * ζ) a a - (liftShift h h' : ℂ)‖ ≤
        C * (Lam ^ 6 * (h' ^ 2 * (1 + Real.log (1 / h'))) +
          Lam ^ (2 * N + 6) * (((h * l) ^ N)⁻¹ + ((h' * l') ^ N)⁻¹)) := by
  obtain ⟨κ₀, H⟩ := free_diag
  obtain ⟨C, hC, H⟩ := H N
  refine ⟨2 * C, by positivity, ?_⟩
  intro l l' _ _ h h' Lam ζ h0 hh h1 hl hl' hL hζ hζim x a
  have h0' : 0 < h' := h0.trans_le hh
  have h1x := H l h Lam ζ h0 (hh.trans h1) hl hL hζ hζim x
  have h2x := H l' h' Lam ζ h0' h1 hl' hL hζ hζim a
  have mono : h ^ 2 * (1 + Real.log (1 / h)) ≤ h' ^ 2 * (1 + Real.log (1 / h')) := by
    have h2 := Real.log_le_sub_one_of_pos (show 0 < h' ^ 2 / h ^ 2 by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
    have h4 : h ^ 2 * (h' ^ 2 / h ^ 2 - 1) = h' ^ 2 - h ^ 2 := by field_simp
    rw [h4] at h3
    push_cast at h3
    have h5 : Real.log h' ≤ 0 := Real.log_nonpos h0'.le h1
    have h6 : h ^ 2 ≤ h' ^ 2 := pow_le_pow_left₀ h0.le hh 2
    have h7 := mul_nonneg (sub_nonneg.2 h6) (show 0 ≤ 1 / 2 - Real.log h' by linarith)
    rw [one_div, Real.log_inv, one_div, Real.log_inv]
    nlinarith
  have key : freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ζ) x x -
        freeKernel l' (4 + ((h' ^ 2 : ℝ) : ℂ) * ζ) a a - (liftShift h h' : ℂ) =
      (freeKernel l (4 + ((h ^ 2 : ℝ) : ℂ) * ζ) x x -
          (((Real.log h / (2 * Real.pi) + κ₀ : ℝ) : ℂ) + Complex.log ζ / (4 * (Real.pi : ℂ)))) -
        (freeKernel l' (4 + ((h' ^ 2 : ℝ) : ℂ) * ζ) a a -
          (((Real.log h' / (2 * Real.pi) + κ₀ : ℝ) : ℂ) +
            Complex.log ζ / (4 * (Real.pi : ℂ)))) := by
    have h2 : liftShift h h' =
        Real.log h / (2 * Real.pi) - Real.log h' / (2 * Real.pi) := by
      rw [liftShift, Real.log_div h0'.ne' h0.ne']; ring
    rw [h2]
    push_cast
    ring
  rw [key]
  refine (norm_sub_le _ _).trans ((add_le_add h1x h2x).trans ?_)
  have h8 := mul_le_mul_of_nonneg_left mono (show (0 : ℝ) ≤ Lam ^ 6 by positivity)
  have h9 := mul_le_mul_of_nonneg_left h8 hC.le
  have hA : 0 ≤ C * (Lam ^ (2 * N + 6) * ((h * l) ^ N)⁻¹) := by
    have : 0 ≤ h * (l : ℝ) := by linarith
    positivity
  have hB : 0 ≤ C * (Lam ^ (2 * N + 6) * ((h' * l') ^ N)⁻¹) := by
    have : 0 ≤ h' * (l' : ℝ) := by linarith
    positivity
  linarith

end AndersonEdge
