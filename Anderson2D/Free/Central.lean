module

public import Anderson2D.Free.Root
public import Anderson2D.Fourier.Continuum
public import Anderson2D.Fourier.Riemann

/-!
# Lemma 2 in central form

The free equation has a root near `c = E + iw` with explicit errors whenever the continuum
expansion holds on a disk containing it; for large `𝔪`, `L ≥ 𝔪⁴` and `|E| ≤ 𝔪^{−a}` the root is
unique and satisfies (12.1) [fr:exp].
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Free

open Anderson2D.Fourier

/-- For `Im z > 0`, `A(z) = (2π)⁻¹ · i(log 16 − Log(−iz))`. -/
private lemma central_logRoot_eq {z : ℂ} (hz : 0 < z.im) :
    logRoot z = (((2 * π)⁻¹ : ℝ) : ℂ) *
      (Complex.I * ((Real.log 16 : ℂ) - Complex.log (-Complex.I * z))) := by
  have hre : 0 < (-Complex.I * z).re := by simpa using hz
  have hne : -Complex.I * z ≠ 0 := fun h => by simp [h] at hre
  have harg : (-Complex.I * z).arg ≠ π := fun h => by
    rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
  unfold logRoot
  rw [div_eq_mul_inv (16 : ℂ), show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
    Complex.log_ofReal_mul (by norm_num) (inv_ne_zero hne), Complex.log_inv _ harg]
  push_cast
  ring

/-- The real part of `A(z)` lies in `[−1/4, 1/4]` for `Im z > 0`. -/
private lemma central_abs_logRoot_re {z : ℂ} (hz : 0 < z.im) : |(logRoot z).re| ≤ 1 / 4 := by
  have hre : 0 ≤ (-Complex.I * z).re := by simpa using hz.le
  have harg := Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have hpi : 0 < π := Real.pi_pos
  rw [central_logRoot_eq hz, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im,
    Complex.log_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add, zero_add]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  calc (2 * π)⁻¹ * |(-Complex.I * z).arg| ≤ (2 * π)⁻¹ * (π / 2) := by gcongr
    _ = 1 / 4 := by field_simp; ring

/-- The imaginary part of `A(z)`: `2π Im A(z) = log 16 − log |z|` for `Im z > 0`. -/
private lemma central_logRoot_im {z : ℂ} (hz : 0 < z.im) :
    2 * π * (logRoot z).im = Real.log 16 - Real.log ‖z‖ := by
  have hpi : 0 < π := Real.pi_pos
  rw [central_logRoot_eq hz, Complex.im_ofReal_mul]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re,
    Complex.log_re, zero_mul, one_mul, zero_add, norm_mul, norm_neg, Complex.norm_I]
  field_simp

/-- Lipschitz bound of `A` on `{Im z ≥ t}`: `|A(z₁) − A(z₂)| ≤ |z₁ − z₂|/(2πt)`. -/
private lemma central_norm_logRoot_sub_le {t : ℝ} (ht : 0 < t) {z₁ z₂ : ℂ} (h₁ : t ≤ z₁.im)
    (h₂ : t ≤ z₂.im) : ‖logRoot z₁ - logRoot z₂‖ ≤ ‖z₁ - z₂‖ / (2 * π * t) := by
  have hpi : 0 < π := Real.pi_pos
  have hs : Convex ℝ {ζ : ℂ | t ≤ ζ.re} := convex_halfSpace_re_ge t
  have hslit : ∀ ζ ∈ {ζ : ℂ | t ≤ ζ.re}, ζ ∈ Complex.slitPlane := fun ζ hζ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (ht.trans_le hζ))
  have hlog : ‖Complex.log (-Complex.I * z₂) - Complex.log (-Complex.I * z₁)‖ ≤
      t⁻¹ * ‖-Complex.I * z₂ - -Complex.I * z₁‖ := by
    refine hs.norm_image_sub_le_of_norm_deriv_le (f := Complex.log)
      (fun ζ hζ => (Complex.hasDerivAt_log (hslit ζ hζ)).differentiableAt)
      (fun ζ hζ => ?_) (by simpa using h₁) (by simpa using h₂)
    rw [(Complex.hasDerivAt_log (hslit ζ hζ)).deriv, norm_inv]
    exact inv_anti₀ ht ((show t ≤ ζ.re from hζ).trans (Complex.re_le_norm ζ))
  have hn : ‖-Complex.I * z₂ - -Complex.I * z₁‖ = ‖z₁ - z₂‖ := by
    rw [show -Complex.I * z₂ - -Complex.I * z₁ = Complex.I * (z₁ - z₂) by ring, norm_mul,
      Complex.norm_I, one_mul]
  rw [central_logRoot_eq (ht.trans_le h₁), central_logRoot_eq (ht.trans_le h₂), ← mul_sub,
    ← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), show (Real.log 16 : ℂ) - Complex.log (-Complex.I * z₁) -
      ((Real.log 16 : ℂ) - Complex.log (-Complex.I * z₂)) =
      Complex.log (-Complex.I * z₂) - Complex.log (-Complex.I * z₁) by ring]
  calc (2 * π)⁻¹ * ‖Complex.log (-Complex.I * z₂) - Complex.log (-Complex.I * z₁)‖
      ≤ (2 * π)⁻¹ * (t⁻¹ * ‖z₁ - z₂‖) := by rw [← hn]; gcongr
    _ = ‖z₁ - z₂‖ / (2 * π * t) := by field_simp

/-- Two-sided ratio bound: `x ≤ Ky` and `y ≤ Kx` give `|log x − log y| ≤ log K`. -/
private lemma central_abs_log_sub_le {x y K : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : x ≤ K * y)
    (h₂ : y ≤ K * x) : |Real.log x - Real.log y| ≤ Real.log K := by
  have hK : 0 < K := pos_of_mul_pos_left (hx.trans_le h₁) hy.le
  rw [abs_le]
  constructor
  · have := Real.log_le_log hy h₂
    rw [Real.log_mul hK.ne' hx.ne'] at this
    linarith
  · have := Real.log_le_log hx h₁
    rw [Real.log_mul hK.ne' hy.ne'] at this
    linarith

/-- The grid average `F_L` is complex differentiable on the upper half-plane. -/
private lemma central_differentiableAt_freeGreenAvg (L : ℕ) [NeZero L] {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (freeGreenAvg L) z := by
  have hne : ∀ p : ℝ × ℝ, ((symbol p : ℂ) - z) ≠ 0 := fun p h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    exact hz.ne' this
  change DifferentiableAt ℂ (fun z => ((L : ℂ) ^ 2)⁻¹ *
    ∑ k : Site L, ((symbol (freq L k.1, freq L k.2) : ℂ) - z)⁻¹) z
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ => ?_) _
  exact ((differentiableAt_const _).sub differentiableAt_id).inv (hne _)

/-- Lemma 2 [fr:root] with explicit errors, for any constants of the continuum expansion:
if `h_E ≥ 2π`, `|E| + 2w ≤ r₀` and `δ ≤ 1/8`, a root exists with `|z − c| ≤ δw` and
`|m − A(c)| ≤ δ + C₀(|E| + 2w) + 16π/(L w²)`. -/
theorem freeRoot_budget (r₀ C₀ : ℝ)
    (hB : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ r₀ → ‖freeTorusAvg z - logRoot z‖ ≤ C₀ * ‖z‖)
    (L : ℕ) [NeZero L] (E γ : ℝ) (hγ : 0 < γ) (hh : 2 * π ≤ freeHeight E γ)
    (hr : |E| + 2 * freeWidth E γ ≤ r₀) (hδ : freeBudget L E γ C₀ ≤ 1 / 8) :
    ∃ m : ℂ, FreeRoot L E γ m ∧
      ‖(E : ℂ) + γ * m - freeCenter E γ‖ ≤ freeBudget L E γ C₀ * freeWidth E γ ∧
      ‖m - logRoot (freeCenter E γ)‖ ≤
        freeBudget L E γ C₀ + C₀ * (|E| + 2 * freeWidth E γ) +
          16 * π / (L * freeWidth E γ ^ 2) := by
  have hpi : 0 < π := Real.pi_pos
  have hpi3 : 2 ≤ π := Real.two_le_pi
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set h := freeHeight E γ with hh_def
  set w := freeWidth E γ with hw_def
  set c := freeCenter E γ with hc_def
  set δ := freeBudget L E γ C₀ with hδ_def
  have hh0 : 0 < h := by linarith
  have hw : 2 * π * w = γ * h := by rw [hw_def, freeWidth, ← hh_def]; field_simp
  have hw0 : 0 < w := by nlinarith [mul_pos hγ hh0]
  have hγw : γ ≤ w := by nlinarith
  have hEγ : 0 < |E| + γ := by positivity
  have hhlog : h = Real.log 16 - Real.log (|E| + γ) := by
    rw [hh_def, freeHeight, Real.log_div (by norm_num) hEγ.ne']
  have hc_re : c.re = E := by simp [hc_def, freeCenter]
  have hc_im : c.im = w := by simp [hc_def, freeCenter, ← hw_def]
  have hc_norm : ‖c‖ ≤ |E| + w := by
    calc ‖c‖ = ‖(E : ℂ) + Complex.I * w‖ := by rw [hc_def, freeCenter, ← hw_def]
      _ ≤ ‖(E : ℂ)‖ + ‖Complex.I * (w : ℂ)‖ := norm_add_le _ _
      _ = |E| + w := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw0]
  have hc_low : w ≤ ‖c‖ := by
    have := Complex.abs_im_le_norm c
    rw [hc_im, abs_of_pos hw0] at this
    exact this
  have hC₀ : 0 ≤ C₀ := by
    have hB' := hB c (by rw [hc_im]; exact hw0) (by linarith)
    by_contra hneg
    push Not at hneg
    have : C₀ * ‖c‖ < 0 := mul_neg_of_neg_of_pos hneg (hw0.trans_le hc_low)
    linarith [norm_nonneg (freeTorusAvg c - logRoot c)]
  -- the location of a point at distance `r ≤ w/2` from `c`
  have hloc : ∀ z : ℂ, ∀ r : ℝ, ‖z - c‖ ≤ r → w - r ≤ z.im ∧ ‖z‖ ≤ |E| + w + r ∧
      |E| - r ≤ ‖z‖ ∧ w - r ≤ ‖z‖ := by
    intro z r hz
    have him := (abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans hz)).1
    have hre := (Complex.abs_re_le_norm (z - c)).trans hz
    rw [Complex.sub_im, hc_im] at him
    rw [Complex.sub_re, hc_re] at hre
    have h1 : w - r ≤ z.im := by linarith
    refine ⟨h1, ?_, ?_, h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))⟩
    · linarith [norm_le_norm_add_norm_sub' z c]
    · have := abs_sub_abs_le_abs_sub E z.re
      rw [abs_sub_comm] at this
      linarith [Complex.abs_re_le_norm z]
  set f : ℂ → ℂ := fun z => (E : ℂ) + γ * freeGreenAvg L z with hf_def
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall c (w / 2)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzim := (hloc z _ hz).1
    exact ((differentiableAt_const _).add ((differentiableAt_const _).mul
      (central_differentiableAt_freeGreenAvg L (by linarith)))).differentiableWithinAt
  have hnorm_γ : ∀ q : ℂ, ‖(γ : ℂ) * q‖ = γ * ‖q‖ := fun q => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hmap : ∀ z ∈ Metric.closedBall c (w / 2), ‖f z - c‖ ≤ δ * w := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    obtain ⟨hzim, hzup, hzlow1, hzlow2⟩ := hloc z _ hz
    have hzpos : 0 < z.im := by linarith
    have hzn : 0 < ‖z‖ := by linarith
    have hsplit : f z - c = (γ : ℂ) * (freeGreenAvg L z - freeTorusAvg z) +
        (γ : ℂ) * (freeTorusAvg z - logRoot z) + ((γ : ℂ) * logRoot z - Complex.I * w) := by
      simp only [hf_def, hc_def, freeCenter, ← hw_def]
      ring
    -- grid part
    have hgrid : γ * ‖freeGreenAvg L z - freeTorusAvg z‖ ≤ γ * (8 * π / (L * (w / 2) ^ 2)) := by
      gcongr
      refine (freeGreenAvg_sub_freeTorusAvg z hzpos).trans ?_
      gcongr
      linarith
    -- continuum part
    have hcont : γ * ‖freeTorusAvg z - logRoot z‖ ≤ γ * (C₀ * (|E| + 3 * w / 2)) := by
      gcongr
      refine (hB z hzpos (by linarith)).trans ?_
      gcongr
      linarith
    -- leading part
    have harc : ‖(γ : ℂ) * logRoot z - Complex.I * w‖ ≤
        γ / 4 + γ / (2 * π) * (Real.log 4 + Real.log (1 + h)) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
      · have hre : ((γ : ℂ) * logRoot z - Complex.I * w).re = γ * (logRoot z).re := by simp
        rw [hre, abs_mul, abs_of_pos hγ]
        nlinarith [central_abs_logRoot_re hzpos]
      · have him : ((γ : ℂ) * logRoot z - Complex.I * w).im =
            γ / (2 * π) * (Real.log (|E| + γ) - Real.log ‖z‖) := by
          have h2 := central_logRoot_im hzpos
          have hw' : w = γ * h / (2 * π) := by field_simp; linarith
          simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul, zero_add]
          rw [hw', hhlog]
          field_simp
          linarith
        rw [him, abs_mul, abs_of_pos (by positivity)]
        gcongr
        rw [← Real.log_mul (by norm_num) (by linarith)]
        refine central_abs_log_sub_le hEγ hzn ?_ ?_
        · nlinarith
        · nlinarith
    have hsum : γ * (8 * π / (L * (w / 2) ^ 2)) + γ * (C₀ * (|E| + 3 * w / 2)) +
        (γ / 4 + γ / (2 * π) * (Real.log 4 + Real.log (1 + h))) = δ * w := by
      have hw' : w = γ * h / (2 * π) := by field_simp; linarith
      rw [hδ_def, freeBudget, ← hh_def, hw']
      field_simp
      ring
    rw [hsplit, ← hsum]
    refine (norm_add₃_le).trans ?_
    rw [hnorm_γ, hnorm_γ]
    linarith
  obtain ⟨zs, hfix, hzs⟩ := exists_fixedPt_of_closedBall f c w δ hw0 hδ hdiff hmap
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hzs) hw0
  have hEm : (E : ℂ) + γ * freeGreenAvg L zs = zs := hfix
  obtain ⟨hzsim, hzsup, -, -⟩ := hloc zs _ hzs
  have hzsim' : 7 * w / 8 ≤ zs.im := by nlinarith
  have hzspos : 0 < zs.im := by linarith
  refine ⟨freeGreenAvg L zs, ⟨by rw [hEm]; exact hzspos, by rw [hEm]⟩, by rw [hEm]; exact hzs, ?_⟩
  have hsplit : freeGreenAvg L zs - logRoot c = (freeGreenAvg L zs - freeTorusAvg zs) +
      (freeTorusAvg zs - logRoot zs) + (logRoot zs - logRoot c) := by ring
  rw [hsplit]
  refine (norm_add₃_le).trans ?_
  have hgrid : ‖freeGreenAvg L zs - freeTorusAvg zs‖ ≤ 16 * π / (L * w ^ 2) := by
    refine (freeGreenAvg_sub_freeTorusAvg zs hzspos).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (7 * w / 8) ^ 2 ≤ zs.im ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hpi hL).le
    nlinarith [mul_pos (mul_pos hpi hL) (mul_pos hw0 hw0)]
  have hcont : ‖freeTorusAvg zs - logRoot zs‖ ≤ C₀ * (|E| + 2 * w) := by
    refine (hB zs hzspos (by nlinarith)).trans ?_
    gcongr
    nlinarith
  have harc : ‖logRoot zs - logRoot c‖ ≤ δ := by
    refine (central_norm_logRoot_sub_le (by positivity : 0 < 7 * w / 8) hzsim'
      (by rw [hc_im]; linarith)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hδ0 hw0.le) (by linarith : (0 : ℝ) ≤ 7 * π / 4 - 1)]
  linarith

/-- The rows at one point `(𝔪, L, E)` of the window: if `H₋ ≥ 2π`, `D ≤ 1/8`, `R ≤ r₀`,
`Err ≤ 1/4`, `Err + ℓ ≤ ε` and `2π Err + log 16/log 𝔪 ≤ ε`, the free equation has exactly one
root, and it satisfies the four bounds of (12.1) [fr:exp]. -/
private lemma central_at (r₀ C₀ : ℝ) (hC₀ : 0 < C₀)
    (hB : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ r₀ → ‖freeTorusAvg z - logRoot z‖ ≤ C₀ * ‖z‖)
    {a a' ε 𝔪 : ℝ} (ha'a : a' ≤ a) (ha'1 : a' ≤ 1) (h3 : 3 ≤ 𝔪)
    (L : ℕ) [NeZero L] (hL : 𝔪 ^ 4 ≤ (L : ℝ)) (E : ℝ) (hE : |E| ≤ 𝔪 ^ (-a))
    {Hm Hp ℓ D R Err : ℝ} (hHmv : Hm = a' * Real.log 𝔪 + Real.log 8)
    (hHpv : Hp = Real.log 16 + Real.log 𝔪) (hℓv : ℓ = Real.log (1 + Hp) / Hm)
    (hDv : D = (π / 2 + Real.log 4) * (1 / Hm) + ℓ + C₀ * 𝔪 ^ (-a) + 3 * C₀ / 2 * (1 / 𝔪) +
      256 * π ^ 4 * (1 / 𝔪) ^ 2)
    (hRv : R = 𝔪 ^ (-a) + 1 / π * (Hp / 𝔪)) (hErrv : Err = D + C₀ * R + 16 * π * (1 / 𝔪) ^ 2)
    (hHm2π : 2 * π ≤ Hm) (hDle : D ≤ 1 / 8) (hRle : R ≤ r₀) (hErr4 : Err ≤ 1 / 4)
    (hErrε : Err + ℓ ≤ ε) (hErr0 : 2 * π * Err + Real.log 16 / Real.log 𝔪 ≤ ε) :
    (∃! m : ℂ, FreeRoot L E (1 / 𝔪) m) ∧
      ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
        ‖m - logRoot (freeCenter E (1 / 𝔪))‖ ≤ ε ∧
        |2 * π * m.im - freeHeight E (1 / 𝔪)| ≤ ε * freeHeight E (1 / 𝔪) ∧
        |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re - E| ≤ 1 / 𝔪 / 2 ∧
        (E = 0 → |2 * π * m.im - (Real.log 𝔪 - Real.log (Real.log 𝔪) + Real.log (32 * π))| ≤
          ε) := by
  have hpi : 0 < π := Real.pi_pos
  have hpi2 : 2 ≤ π := Real.two_le_pi
  have hm0 : 0 < 𝔪 := by linarith
  have hm1 : 1 ≤ 𝔪 := by linarith
  have hlogm : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hHm0 : 0 < Hm := by linarith
  set γ : ℝ := 1 / 𝔪 with hγ_def
  have hγ : 0 < γ := by positivity
  have hγm : γ * 𝔪 = 1 := by rw [hγ_def]; field_simp
  have hEγ : 0 < |E| + γ := by positivity
  set h := freeHeight E γ with hh_def
  set w := freeWidth E γ with hw_def
  set c := freeCenter E γ with hc_def
  have hhlog : h = Real.log 16 - Real.log (|E| + γ) := by
    rw [hh_def, freeHeight, Real.log_div (by norm_num) hEγ.ne']
  -- `H₋ ≤ h_E ≤ H₊`
  have hh_up : h ≤ Hp := by
    rw [hHpv, ← Real.log_mul (by norm_num) hm0.ne', hh_def, freeHeight]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hEγ]
    nlinarith [abs_nonneg E]
  have hh_low : Hm ≤ h := by
    have hpa : 𝔪 ^ (-a) ≤ 𝔪 ^ (-a') := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hp1 : γ ≤ 𝔪 ^ (-a') := by
      have : γ = 𝔪 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, hγ_def, one_div]
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hsum : |E| + γ ≤ 2 * 𝔪 ^ (-a') := by linarith
    have hpos' : 0 < 𝔪 ^ a' := by positivity
    have heq : 16 / (2 * 𝔪 ^ (-a')) = 8 * 𝔪 ^ a' := by
      rw [Real.rpow_neg hm0.le]; field_simp; norm_num
    have := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) hEγ hsum)
    rw [heq, Real.log_mul (by norm_num) hpos'.ne', Real.log_rpow hm0] at this
    rw [hHmv, hh_def, freeHeight]
    linarith
  have hh2π : 2 * π ≤ h := hHm2π.trans hh_low
  have hh0 : 0 < h := by linarith
  have hw : 2 * π * w = γ * h := by rw [hw_def, freeWidth, ← hh_def]; field_simp
  have hw0 : 0 < w := by nlinarith [mul_pos hγ hh0]
  have hγw : γ ≤ w := by nlinarith
  have hc_re : c.re = E := by simp [hc_def, freeCenter]
  have hc_im : c.im = w := by simp [hc_def, freeCenter, ← hw_def]
  have hc_norm : ‖c‖ ≤ |E| + w := by
    calc ‖c‖ = ‖(E : ℂ) + Complex.I * w‖ := by rw [hc_def, freeCenter, ← hw_def]
      _ ≤ ‖(E : ℂ)‖ + ‖Complex.I * (w : ℂ)‖ := norm_add_le _ _
      _ = |E| + w := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw0]
  have hw2 : w = h / (2 * π * 𝔪) := by
    refine eq_div_of_mul_eq (by positivity) ?_
    calc w * (2 * π * 𝔪) = (2 * π * w) * 𝔪 := by ring
      _ = h := by rw [hw, mul_comm γ h, mul_assoc, hγm, mul_one]
  have hw_up : 2 * w ≤ 1 / π * (Hp / 𝔪) := by
    have : 2 * w = h / (π * 𝔪) := by rw [hw2]; field_simp
    rw [this, div_mul_div_comm, one_mul]
    gcongr
  -- the hypotheses of `freeRoot_budget`
  have hr : |E| + 2 * w ≤ r₀ := by rw [hRv] at hRle; linarith
  have hlog1 : Real.log (1 + h) / h ≤ ℓ := by
    rw [hℓv]
    calc Real.log (1 + h) / h ≤ Real.log (1 + Hp) / h := by
          gcongr
      _ ≤ Real.log (1 + Hp) / Hm := by
          gcongr; exact Real.log_nonneg (by linarith [hHm0.le.trans (hh_low.trans hh_up)])
  have hLγ : 𝔪 ^ 2 ≤ L * γ ^ 2 := by
    have : 𝔪 ^ 2 = 𝔪 ^ 4 * γ ^ 2 := by rw [hγ_def]; field_simp
    rw [this]; gcongr
  have hδD : freeBudget L E γ C₀ ≤ D := by
    rw [freeBudget, ← hh_def, hDv, add_div]
    have b1 : (π / 2 + Real.log 4) / h ≤ (π / 2 + Real.log 4) * (1 / Hm) := by
      rw [← div_eq_mul_one_div]
      gcongr
    have b3 : 2 * π * C₀ * |E| / h ≤ C₀ * 𝔪 ^ (-a) := by
      rw [div_le_iff₀ hh0]
      calc 2 * π * C₀ * |E| = 2 * π * (C₀ * |E|) := by ring
        _ ≤ h * (C₀ * |E|) := by gcongr
        _ ≤ h * (C₀ * 𝔪 ^ (-a)) := by gcongr
        _ = C₀ * 𝔪 ^ (-a) * h := by ring
    have b4 : 3 * C₀ * γ / 2 = 3 * C₀ / 2 * (1 / 𝔪) := by rw [hγ_def]; ring
    have b5 : 256 * π ^ 4 / (L * γ ^ 2 * h ^ 3) ≤ 256 * π ^ 4 * (1 / 𝔪) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hh3 : 1 ≤ h ^ 3 := one_le_pow₀ (by linarith)
      have h2 : 𝔪 ^ 2 ≤ L * γ ^ 2 * h ^ 3 :=
        calc 𝔪 ^ 2 ≤ L * γ ^ 2 := hLγ
          _ = L * γ ^ 2 * 1 := (mul_one _).symm
          _ ≤ L * γ ^ 2 * h ^ 3 := by gcongr
      have h1m : (1 / 𝔪) ^ 2 * 𝔪 ^ 2 = 1 := by field_simp
      calc 256 * π ^ 4 = 256 * π ^ 4 * ((1 / 𝔪) ^ 2 * 𝔪 ^ 2) := by rw [h1m, mul_one]
        _ ≤ 256 * π ^ 4 * ((1 / 𝔪) ^ 2 * (L * γ ^ 2 * h ^ 3)) := by gcongr
        _ = 256 * π ^ 4 * (1 / 𝔪) ^ 2 * (L * γ ^ 2 * h ^ 3) := by ring
    linarith [hlog1, b1, b3, b4, b5]
  obtain ⟨m, hm, -, hmA⟩ := freeRoot_budget r₀ C₀ hB L E γ hγ hh2π hr (hδD.trans hDle)
  have hmErr : ‖m - logRoot c‖ ≤ Err := by
    refine hmA.trans ?_
    rw [hErrv]
    have e2 : C₀ * (|E| + 2 * w) ≤ C₀ * R := by rw [hRv]; gcongr
    have e3 : 16 * π / (L * w ^ 2) ≤ 16 * π * (1 / 𝔪) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 𝔪 ^ 2 ≤ L * w ^ 2 := hLγ.trans (by gcongr)
      have h1m : (1 / 𝔪) ^ 2 * 𝔪 ^ 2 = 1 := by field_simp
      calc 16 * π = 16 * π * ((1 / 𝔪) ^ 2 * 𝔪 ^ 2) := by rw [h1m, mul_one]
        _ ≤ 16 * π * ((1 / 𝔪) ^ 2 * (L * w ^ 2)) := by gcongr
        _ = 16 * π * (1 / 𝔪) ^ 2 * (L * w ^ 2) := by ring
    linarith [hδD, e2, e3]
  have hErr_nn : 0 ≤ Err := (norm_nonneg _).trans hmErr
  have hℓ_nn : 0 ≤ ℓ := by
    rw [hℓv]
    exact div_nonneg (Real.log_nonneg (by linarith [hHm0.le.trans (hh_low.trans hh_up)])) hHm0.le
  refine ⟨⟨m, hm, fun m' hm' => freeRoot_unique L E γ hγ hm' hm⟩, fun m' hm' => ?_⟩
  obtain rfl := freeRoot_unique L E γ hγ hm' hm
  have hcpos : 0 < c.im := by rw [hc_im]; exact hw0
  have hIm := central_logRoot_im hcpos
  have hmim : |m'.im - (logRoot c).im| ≤ Err :=
    (Complex.abs_im_le_norm (m' - logRoot c)).trans hmErr
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · -- `|2πY − h_E| ≤ ε h_E`
    have hcE : |E| ≤ ‖c‖ := by rw [← hc_re]; exact Complex.abs_re_le_norm c
    have hcw : w ≤ ‖c‖ := by
      have := Complex.abs_im_le_norm c
      rwa [hc_im, abs_of_pos hw0] at this
    have hlc : |Real.log (|E| + γ) - Real.log ‖c‖| ≤ Real.log (1 + h) :=
      have hwγh : w ≤ γ * h := by linarith [mul_le_mul_of_nonneg_right hpi2 hw0.le]
      have hhE : 0 ≤ h * |E| := by positivity
      have hc1 : ‖c‖ ≤ ‖c‖ * h := le_mul_of_one_le_right (norm_nonneg _) (by linarith)
      central_abs_log_sub_le hEγ (by linarith) (by linarith) (by linarith)
    have hsplit : 2 * π * m'.im - h = 2 * π * (m'.im - (logRoot c).im) +
        (Real.log (|E| + γ) - Real.log ‖c‖) := by rw [hhlog]; linarith
    have hl1 : Real.log (1 + h) ≤ h * ℓ := by
      have := hlog1
      rw [div_le_iff₀ hh0] at this
      linarith
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity)]
    have e1 := mul_le_mul_of_nonneg_right hh2π hErr_nn
    have e2 := mul_le_mul_of_nonneg_left hErrε hh0.le
    have e3 := mul_le_mul_of_nonneg_left hmim (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  · -- `|α − E| ≤ γ/2`
    have hre : ((E : ℂ) + (γ : ℂ) * m').re - E = γ * m'.re := by simp
    have hcre := central_abs_logRoot_re hcpos
    have hmre : |m'.re - (logRoot c).re| ≤ Err :=
      (Complex.abs_re_le_norm (m' - logRoot c)).trans hmErr
    rw [hre, abs_mul, abs_of_pos hγ]
    have : |m'.re| ≤ 1 / 2 := by
      have := abs_sub_abs_le_abs_sub m'.re (logRoot c).re
      linarith
    calc γ * |m'.re| ≤ γ * (1 / 2) := by gcongr
      _ = γ / 2 := by ring
  · -- the value at `E = 0`
    intro hE0
    subst hE0
    have hh16 : h = Real.log 16 + Real.log 𝔪 := by
      rw [hhlog, abs_zero, zero_add, hγ_def, one_div, Real.log_inv]; ring
    have hcn : ‖c‖ = w := by
      rw [hc_def, freeCenter, ← hw_def, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le]
    have hwlog : Real.log w = Real.log h - Real.log 𝔪 - Real.log (2 * π) := by
      have h2πm : 2 * π * 𝔪 ≠ 0 := by positivity
      have h2π : 2 * π ≠ 0 := by positivity
      rw [hw2, Real.log_div hh0.ne' h2πm, Real.log_mul h2π hm0.ne']
      ring
    have h32 : Real.log (32 * π) = Real.log 16 + Real.log (2 * π) := by
      have h2π : 2 * π ≠ 0 := by positivity
      rw [← Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) h2π]; ring_nf
    have hll : Real.log h - Real.log (Real.log 𝔪) ≤ Real.log 16 / Real.log 𝔪 := by
      have := Real.log_le_sub_one_of_pos (div_pos hh0 hlogm)
      rw [Real.log_div hh0.ne' hlogm.ne'] at this
      have e : h / Real.log 𝔪 - 1 = Real.log 16 / Real.log 𝔪 := by
        rw [hh16]; field_simp; ring
      linarith
    have hll0 : 0 ≤ Real.log h - Real.log (Real.log 𝔪) := by
      have h16 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
      have := Real.log_le_log hlogm (show Real.log 𝔪 ≤ h by rw [hh16]; linarith)
      linarith
    have hsplit : 2 * π * m'.im - (Real.log 𝔪 - Real.log (Real.log 𝔪) + Real.log (32 * π)) =
        2 * π * (m'.im - (logRoot c).im) - (Real.log h - Real.log (Real.log 𝔪)) := by
      rw [h32]; linarith [hIm, hcn ▸ hwlog]
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_nonneg hll0]
    have e3 := mul_le_mul_of_nonneg_left hmim (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith

/-- Lemma 2 [fr:root] with (12.1) [fr:exp] in the parameter `𝔪 = 1/γ`, for a window exponent
`a > 0` and every `ε > 0`: for all large `𝔪`, every side `L ≥ 𝔪⁴` and `|E| ≤ 𝔪^{-a}`, the free
equation has exactly one root; it lies within `ε` of `(i/2π) log(16/(w − iE))`,
`|2πY − h_E| ≤ ε h_E`, `|α − E| ≤ γ/2`, and at `E = 0`,
`|2πY − (log 𝔪 − log log 𝔪 + log(32π))| ≤ ε`. -/
theorem freeRoot_central (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) →
      ∀ E : ℝ, |E| ≤ 𝔪 ^ (-a) →
      (∃! m : ℂ, FreeRoot L E (1 / 𝔪) m) ∧
      ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
        ‖m - logRoot (freeCenter E (1 / 𝔪))‖ ≤ ε ∧
        |2 * π * m.im - freeHeight E (1 / 𝔪)| ≤ ε * freeHeight E (1 / 𝔪) ∧
        |((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re - E| ≤ 1 / 𝔪 / 2 ∧
        (E = 0 → |2 * π * m.im - (Real.log 𝔪 - Real.log (Real.log 𝔪) + Real.log (32 * π))| ≤
          ε) := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hB⟩ := freeTorusAvg_sub_logRoot
  have hpi : 0 < π := Real.pi_pos
  have hpi2 : 2 ≤ π := Real.two_le_pi
  obtain ⟨a', ha', ha'a, ha'1⟩ : ∃ a' : ℝ, 0 < a' ∧ a' ≤ a ∧ a' ≤ 1 :=
    ⟨min a 1, lt_min ha one_pos, min_le_left _ _, min_le_right _ _⟩
  -- the scales: `H₋ ≤ h_E ≤ H₊` on the window, and the error rows
  obtain ⟨Hm, hHm⟩ : ∃ Hm : ℝ → ℝ, Hm = fun 𝔪 => a' * Real.log 𝔪 + Real.log 8 := ⟨_, rfl⟩
  obtain ⟨Hp, hHp⟩ : ∃ Hp : ℝ → ℝ, Hp = fun 𝔪 => Real.log 16 + Real.log 𝔪 := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ → ℝ, ℓ = fun 𝔪 => Real.log (1 + Hp 𝔪) / Hm 𝔪 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun 𝔪 => (π / 2 + Real.log 4) * (1 / Hm 𝔪) + ℓ 𝔪 +
      C₀ * 𝔪 ^ (-a) + 3 * C₀ / 2 * (1 / 𝔪) + 256 * π ^ 4 * (1 / 𝔪) ^ 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun 𝔪 => 𝔪 ^ (-a) + 1 / π * (Hp 𝔪 / 𝔪) := ⟨_, rfl⟩
  obtain ⟨Err, hErr⟩ : ∃ Err : ℝ → ℝ,
      Err = fun 𝔪 => D 𝔪 + C₀ * R 𝔪 + 16 * π * (1 / 𝔪) ^ 2 := ⟨_, rfl⟩
  have tLog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have tHm : Tendsto Hm atTop atTop := by
    rw [hHm]; exact tendsto_atTop_add_const_right _ _ (tLog.const_mul_atTop ha')
  have tHp1 : Tendsto (fun 𝔪 => 1 + Hp 𝔪) atTop atTop := by
    rw [hHp]
    exact tendsto_atTop_add_const_left _ 1 (tendsto_atTop_add_const_left _ _ tLog)
  have tInv : Tendsto (fun 𝔪 : ℝ => 1 / 𝔪) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have tHinv : Tendsto (fun 𝔪 => 1 / Hm 𝔪) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tHm
  have tℓ : Tendsto ℓ atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop a' (Real.log 8 - a' * (1 + Real.log 16)) 1
      ha'.ne').comp tHp1
    refine this.congr fun 𝔪 => ?_
    simp only [Function.comp, pow_one, hℓ, hHm, hHp]
    ring_nf
  have tPow : Tendsto (fun 𝔪 : ℝ => 𝔪 ^ (-a)) atTop (𝓝 0) := tendsto_rpow_neg_atTop ha
  have tHp : Tendsto (fun 𝔪 : ℝ => Hp 𝔪 / 𝔪) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
    have h2 := tInv.const_mul (Real.log 16)
    have h3 := h2.add h1
    rw [mul_zero, add_zero] at h3
    refine h3.congr fun 𝔪 => ?_
    simp only [hHp, pow_one, one_mul, add_zero]
    ring
  have tD : Tendsto D atTop (𝓝 0) := by
    rw [hD]
    simpa using ((((tHinv.const_mul (π / 2 + Real.log 4)).add tℓ).add (tPow.const_mul C₀)).add
      (tInv.const_mul (3 * C₀ / 2))).add ((tInv.pow 2).const_mul (256 * π ^ 4))
  have tR : Tendsto R atTop (𝓝 0) := by
    rw [hR]; simpa using tPow.add (tHp.const_mul (1 / π))
  have tErr : Tendsto Err atTop (𝓝 0) := by
    rw [hErr]; simpa using (tD.add (tR.const_mul C₀)).add ((tInv.pow 2).const_mul (16 * π))
  have tLL : Tendsto (fun 𝔪 => Real.log 16 / Real.log 𝔪) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tLog
  have t6 : Tendsto (fun 𝔪 => Err 𝔪 + ℓ 𝔪) atTop (𝓝 0) := by simpa using tErr.add tℓ
  have t7 : Tendsto (fun 𝔪 => 2 * π * Err 𝔪 + Real.log 16 / Real.log 𝔪) atTop (𝓝 0) := by
    simpa using (tErr.const_mul (2 * π)).add tLL
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 3 ≤ 𝔪 ∧ 2 * π ≤ Hm 𝔪 ∧ D 𝔪 ≤ 1 / 8 ∧ R 𝔪 ≤ r₀ ∧
      Err 𝔪 ≤ 1 / 4 ∧ Err 𝔪 + ℓ 𝔪 ≤ ε ∧ 2 * π * Err 𝔪 + Real.log 16 / Real.log 𝔪 ≤ ε := by
    filter_upwards [eventually_ge_atTop 3, tHm.eventually_ge_atTop (2 * π),
      tD.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      tR.eventually (Iic_mem_nhds hr₀),
      tErr.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      t6.eventually (Iic_mem_nhds hε), t7.eventually (Iic_mem_nhds hε)]
      with 𝔪 h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.mp hev
  refine ⟨𝔪₀, fun 𝔪 h𝔪 L _ hL E hE => ?_⟩
  obtain ⟨h3, hHm2π, hDle, hRle, hErr4, hErrε, hErr0⟩ := h𝔪₀ 𝔪 h𝔪
  exact central_at r₀ C₀ hC₀ hB (Hm := Hm 𝔪) (Hp := Hp 𝔪) (ℓ := ℓ 𝔪) (D := D 𝔪) (R := R 𝔪)
    (Err := Err 𝔪) ha'a ha'1 h3 L hL E hE (by rw [hHm]) (by rw [hHp]) (by rw [hℓ]) (by rw [hD])
    (by rw [hR]) (by rw [hErr]) hHm2π hDle hRle hErr4 hErrε hErr0

end Anderson2D.Free
