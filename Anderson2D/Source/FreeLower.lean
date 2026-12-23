module

public import Anderson2D.Source.Defs
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.Lists
public import Anderson2D.PathWarm.PathGram

/-!
# The free Gram on sites of small slope

The lower bound along the free level curves, §16.1 of Proposition 12 [pa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

open scoped Real ContDiff

/-! ### Two integrations by parts in one variable -/

/-- One integration by parts over a period: `‖∫ Gφ' e^{imφ}‖ = ‖∫ G' e^{imφ}‖/|m|`. -/
private theorem freeLower_ibp {φ φ1 G G1 : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ1 u) u)
    (hG : ∀ u, HasDerivAt G (G1 u) u) (hφ1 : Continuous φ1) (hG1 : Continuous G1)
    (hper : G (2 * π) = G 0) {m : ℝ} (hm : m ≠ 0)
    (hE : Complex.exp (Complex.I * ((m * φ (2 * π) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((m * φ 0 : ℝ) : ℂ))) :
    ‖∫ u in (0 : ℝ)..2 * π, ((G u * φ1 u : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ))‖ =
      ‖∫ u in (0 : ℝ)..2 * π, (G1 u : ℂ) * Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ))‖ /
        |m| := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun u => (hφ u).continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt
  have hd : ∀ u, HasDerivAt (fun u => (G u : ℂ) *
      Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ)))
      ((G1 u : ℂ) * Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ)) +
        (Complex.I * m) * (((G u * φ1 u : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ)))) u := by
    intro u
    have h1 := (hG u).ofReal_comp
    have h2 := ((((hφ u).const_mul m).ofReal_comp).const_mul Complex.I).cexp
    convert h1.mul h2 using 1
    push_cast
    ring
  have hc1 : Continuous fun u => (G1 u : ℂ) * Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ)) := by
    fun_prop
  have hc2 : Continuous fun u => ((G u * φ1 u : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ)) := by fun_prop
  have hc3 : Continuous fun u => (Complex.I * m) * (((G u * φ1 u : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((m * φ u : ℝ) : ℂ))) := continuous_const.mul hc2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun u _ => hd u) ((hc1.add hc3).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
    (hc3.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    hper, hE, sub_self] at hint
  have h3 := eq_neg_of_add_eq_zero_left hint
  rw [h3, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hm)]

/-- Decay of the entries at slope `n/m`: two integrations by parts against the phase
`mu + nζ(u)`, whose derivative divided by `m` is at least `1/2`. -/
private theorem freeLower_decay {χ χ1 χ2 ζ ζ1 ζ2 ζ3 : ℝ → ℝ} {X κ : ℝ} (hX : 1 ≤ X)
    (hχ : ∀ u, HasDerivAt χ (χ1 u) u) (hχ1 : ∀ u, HasDerivAt χ1 (χ2 u) u)
    (hχ2 : Continuous χ2) (hζ : ∀ u, HasDerivAt ζ (ζ1 u) u) (hζ1 : ∀ u, HasDerivAt ζ1 (ζ2 u) u)
    (hζ2 : ∀ u, HasDerivAt ζ2 (ζ3 u) u) (hζ3 : Continuous ζ3)
    (pχ : χ (2 * π) = χ 0) (pχ1 : χ1 (2 * π) = χ1 0) (pζ : ζ (2 * π) = ζ 0)
    (pζ1 : ζ1 (2 * π) = ζ1 0) (pζ2 : ζ2 (2 * π) = ζ2 0)
    (bχ : ∀ u, |χ u| ≤ 1) (bχ1 : ∀ u, |χ1 u| ≤ X) (bχ2 : ∀ u, |χ2 u| ≤ X)
    (bζ1 : ∀ u, |ζ1 u| ≤ κ) (bζ2 : ∀ u, |ζ2 u| ≤ κ) (bζ3 : ∀ u, |ζ3 u| ≤ κ)
    {m : ℤ} (hm : m ≠ 0) {n : ℝ} (hn : |n| * κ ≤ |(m : ℝ)| / 2) :
    ‖∫ u in (0 : ℝ)..2 * π, (χ u : ℂ) *
        Complex.exp (Complex.I * ((m * u + n * ζ u : ℝ) : ℂ))‖ ≤
      2 * π * (32 * X / (m : ℝ) ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hma : 0 < |(m : ℝ)| := abs_pos.mpr hm0
  set ρ : ℝ := n / m with hρ
  have hρb : ∀ y : ℝ, |y| ≤ κ → |ρ * y| ≤ 1 / 2 := by
    intro y hy
    rw [abs_mul, hρ, abs_div, div_mul_eq_mul_div, div_le_iff₀ hma]
    calc |n| * |y| ≤ |n| * κ := by gcongr
      _ ≤ 1 / 2 * |(m : ℝ)| := by linarith
  set φ : ℝ → ℝ := fun u => u + ρ * ζ u with hφdef
  set φ1 : ℝ → ℝ := fun u => 1 + ρ * ζ1 u with hφ1def
  have hφ : ∀ u, HasDerivAt φ (φ1 u) u := fun u => (hasDerivAt_id u).add ((hζ u).const_mul ρ)
  have hφ1 : ∀ u, HasDerivAt φ1 (ρ * ζ2 u) u := fun u => ((hζ1 u).const_mul ρ).const_add 1
  have hφ1p : ∀ u, 1 / 2 ≤ φ1 u := fun u => by
    have := (abs_le.mp (hρb _ (bζ1 u))).1
    simp only [hφ1def]; linarith
  have hφ10 : ∀ u, φ1 u ≠ 0 := fun u => by have := hφ1p u; positivity
  set q : ℝ → ℝ := fun u => (φ1 u)⁻¹ with hq
  set q1 : ℝ → ℝ := fun u => -(ρ * ζ2 u) * q u ^ 2 with hq1
  set q2 : ℝ → ℝ := fun u => -(ρ * ζ3 u) * q u ^ 2 + -(ρ * ζ2 u) * (2 * q u * q1 u) with hq2
  have dq : ∀ u, HasDerivAt q (q1 u) u := fun u => by
    have := (hφ1 u).inv (hφ10 u)
    convert this using 1
    simp only [hq1, hq]
    field_simp
  have dq1 : ∀ u, HasDerivAt q1 (q2 u) u := fun u => by
    have h1 := (((hζ2 u).const_mul ρ).neg).mul ((dq u).pow 2)
    convert h1 using 1
    simp only [hq2, Pi.pow_apply, Pi.neg_apply]
    push_cast
    ring
  have cont : ∀ {f f' : ℝ → ℝ}, (∀ u, HasDerivAt f (f' u) u) → Continuous f := fun h =>
    continuous_iff_continuousAt.mpr fun u => (h u).continuousAt
  have cζ1 := cont hζ1
  have cζ2 := cont hζ2
  have cq := cont dq
  have cq1 := cont dq1
  have cχ := cont hχ
  have cχ1 := cont hχ1
  have cq2 : Continuous q2 := by simp only [hq2]; fun_prop
  set g : ℝ → ℝ := fun u => χ1 u * q u + χ u * q1 u with hg
  set g1 : ℝ → ℝ := fun u => χ2 u * q u + χ1 u * q1 u + (χ1 u * q1 u + χ u * q2 u) with hg1
  have d1 : ∀ u, HasDerivAt (fun u => χ u * q u) (g u) u := fun u => (hχ u).mul (dq u)
  have dg : ∀ u, HasDerivAt g (g1 u) u := fun u =>
    ((hχ1 u).mul (dq u)).add ((hχ u).mul (dq1 u))
  have d2 : ∀ u, HasDerivAt (fun u => g u * q u) (g1 u * q u + g u * q1 u) u := fun u =>
    (dg u).mul (dq u)
  have cg := cont dg
  have cg1 : Continuous g1 := by simp only [hg1]; fun_prop
  have cφ1 : Continuous φ1 := cont hφ1
  have hE : Complex.exp (Complex.I * (((m : ℝ) * φ (2 * π) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((m : ℝ) * φ 0 : ℝ) : ℂ)) := by
    simp only [hφdef, pζ]
    have : Complex.I * (((m : ℝ) * (2 * π + ρ * ζ 0) : ℝ) : ℂ) =
        Complex.I * (((m : ℝ) * (0 + ρ * ζ 0) : ℝ) : ℂ) + m * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have pq : q (2 * π) = q 0 := by simp only [hq, hφ1def, pζ1]
  have pq1 : q1 (2 * π) = q1 0 := by simp only [hq1, pζ2, pq]
  have pg : g (2 * π) = g 0 := by simp only [hg, pχ, pχ1, pq, pq1]
  have s1 := freeLower_ibp hφ d1 cφ1 cg (by simp only [pχ, pq]) hm0 hE
  have s2 := freeLower_ibp hφ d2 cφ1 (by fun_prop) (by simp only [pg, pq]) hm0 hE
  have e1 : ∀ u, χ u * q u * φ1 u = χ u := fun u => by
    simp only [hq]; field_simp [hφ10 u]
  have e2 : ∀ u, g u * q u * φ1 u = g u := fun u => by
    rw [mul_assoc]; simp only [hq]; rw [inv_mul_cancel₀ (hφ10 u), mul_one]
  simp only [e1] at s1
  simp only [e2] at s2
  have hint : ∀ u, (χ u : ℂ) * Complex.exp (Complex.I * ((m * u + n * ζ u : ℝ) : ℂ)) =
      (χ u : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * φ u : ℝ) : ℂ)) := by
    intro u
    congr 4
    simp only [hφdef, hρ]
    field_simp
  simp only [hint]
  rw [s1, s2, div_div, ← sq, sq_abs]
  have bq : ∀ u, |q u| ≤ 2 := fun u => by
    simp only [hq]
    rw [abs_inv, inv_le_comm₀ (abs_pos.mpr (hφ10 u)) two_pos]
    calc (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      _ ≤ φ1 u := hφ1p u
      _ ≤ _ := le_abs_self _
  have bq1 : ∀ u, |q1 u| ≤ 2 := fun u => by
    simp only [hq1]
    rw [abs_mul, abs_neg, abs_pow]
    calc _ ≤ 1 / 2 * (2 : ℝ) ^ 2 := by
          gcongr
          · exact hρb _ (bζ2 u)
          · exact bq u
      _ = 2 := by norm_num
  have bq2 : ∀ u, |q2 u| ≤ 6 := fun u => by
    simp only [hq2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (-(ρ * ζ3 u)), abs_neg, abs_pow, abs_mul (-(ρ * ζ2 u)), abs_neg, abs_mul (2 * q u),
      abs_mul 2, abs_two]
    calc _ ≤ 1 / 2 * (2 : ℝ) ^ 2 + 1 / 2 * (2 * 2 * 2) := by
          gcongr
          · exact hρb _ (bζ3 u)
          · exact bq u
          · exact hρb _ (bζ2 u)
          · exact bq u
          · exact bq1 u
      _ = 6 := by norm_num
  have bg : ∀ u, |g u| ≤ 4 * X := fun u => by
    simp only [hg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ X * 2 + 1 * 2 := by
          gcongr
          exacts [bχ1 u, bq u, bχ u, bq1 u]
      _ ≤ 4 * X := by linarith
  have bg1 : ∀ u, |g1 u| ≤ 12 * X := fun u => by
    simp only [hg1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    calc _ ≤ X * 2 + X * 2 + (X * 2 + 1 * 6) := by
          gcongr
          exacts [bχ2 u, bq u, bχ1 u, bq1 u, bχ1 u, bq1 u, bχ u, bq2 u]
      _ ≤ 12 * X := by linarith
  have hfin : ‖∫ u in (0 : ℝ)..2 * π, ((g1 u * q u + g u * q1 u : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((m : ℝ) * φ u : ℝ) : ℂ))‖ ≤ 32 * X * |2 * π - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 12 * X * 2 + 4 * X * 2 := by
          gcongr
          exacts [bg1 u, bq u, bg u, bq1 u]
      _ = 32 * X := by ring
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hfin
  have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
  calc _ ≤ 32 * X * (2 * π) / (m : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

/-! ### The cutoff and the branch -/

/-- A smooth function of period `2π` has a bounded smooth derivative of the same period. -/
private theorem freeLower_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2 * π)) :
    ContDiff ℝ ∞ (deriv f) ∧ Function.Periodic (deriv f) (2 * π) ∧
      (∀ u, HasDerivAt f (deriv f u) u) ∧ ∃ M : ℝ, ∀ u, |f u| ≤ M := by
  refine ⟨(contDiff_infty_iff_deriv.mp hf).2, fun u => ?_,
    fun u => (hf.differentiable (by simp) u).hasDerivAt, ?_⟩
  · rw [← deriv_comp_add_const]
    congr 1
    funext x
    exact hp x
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨C, fun u => ?_⟩
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos u
    rw [e]
    exact hC y (Set.Ico_subset_Icc_self hy)

/-- The loss of the cutoff: a function with values in `[0,1]` which vanishes where
`|cos u| ≥ 2ε` has integral at most `4πε` over a period. -/
private theorem freeLower_loss {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hf : Continuous f) (hp : Function.Periodic f π) (h1 : ∀ u, f u ≤ 1)
    (h0 : ∀ u, 2 * ε ≤ |Real.cos u| → f u = 0) :
    ∫ u in (0 : ℝ)..2 * π, f u ≤ 4 * π * ε := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have hzero : ∀ a b : ℝ, a ≤ b → (∀ u ∈ Set.Icc a b, f u = 0) → ∫ u in a..b, f u = 0 := by
    intro a b hab h
    rw [intervalIntegral.integral_congr (g := fun _ => 0)
      (fun u hu => h u (by rwa [Set.uIcc_of_le hab] at hu))]
    simp
  have hs : ∀ x : ℝ, π * ε ≤ |x| → |x| ≤ π / 2 → f (π / 2 + x) = 0 := by
    intro x hx1 hx2
    apply h0
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
      abs_neg]
    have h2 : |Real.sin x| = Real.sin |x| := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi h
          (by rw [abs_of_nonneg h] at hx2; linarith [Real.pi_pos])
      · rw [abs_of_nonpos h] at hx2 ⊢
        rw [Real.sin_neg, abs_of_nonpos]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [Real.pi_pos])
    rw [h2]
    have := Real.mul_le_sin (abs_nonneg x) hx2
    calc 2 * ε = 2 / π * (π * ε) := by field_simp
      _ ≤ 2 / π * |x| := by gcongr
      _ ≤ _ := this
  have hπε : π * ε ≤ π / 2 := by nlinarith [Real.pi_pos]
  have hπε0 : 0 < π * ε := by positivity
  have hhalf : ∫ u in (0 : ℝ)..π, f u ≤ 2 * (π * ε) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / 2 - π * ε)) (hint _ π),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (π / 2 - π * ε) (π / 2 + π * ε))
        (hint _ π)]
    rw [hzero 0 _ (by linarith), hzero (π / 2 + π * ε) π (by linarith), zero_add, add_zero]
    · calc ∫ u in (π / 2 - π * ε)..(π / 2 + π * ε), f u
          ≤ ∫ u in (π / 2 - π * ε)..(π / 2 + π * ε), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
              fun u _ => h1 u
        _ = 2 * (π * ε) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · intro u hu
      have := hs (u - π / 2)
        (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])
        (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])
      rwa [add_sub_cancel] at this
    · intro u hu
      have := hs (u - π / 2)
        (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])
        (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.1])
      rwa [add_sub_cancel] at this
  have h2 : ∫ u in π..(2 * π), f u = ∫ u in (0 : ℝ)..π, f u := by
    have := hp.intervalIntegral_add_eq π 0
    rwa [zero_add, ← two_mul] at this
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π _), h2]
  linarith

/-- The cutoff `χ` of the free level curves and a smooth extension `h` of `1/cos u` from its
support, with two and three derivatives bounded by a constant of the scale `ε`. -/
private theorem freeLower_cut {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (X : ℝ) (χ χ1 χ2 h h1 h2 h3 : ℝ → ℝ), 1 ≤ X ∧
      ((∀ u, HasDerivAt χ (χ1 u) u) ∧ (∀ u, HasDerivAt χ1 (χ2 u) u) ∧ Continuous χ2) ∧
      ((∀ u, HasDerivAt h (h1 u) u) ∧ (∀ u, HasDerivAt h1 (h2 u) u) ∧
        (∀ u, HasDerivAt h2 (h3 u) u) ∧ Continuous h3) ∧
      (Function.Periodic χ (2 * π) ∧ Function.Periodic χ1 (2 * π)) ∧
      (Function.Periodic h (2 * π) ∧ Function.Periodic h1 (2 * π) ∧
        Function.Periodic h2 (2 * π)) ∧
      (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧ (∀ u, |χ1 u| ≤ X ∧ |χ2 u| ≤ X) ∧
      (∀ u, |h u| ≤ X ∧ |h1 u| ≤ X ∧ |h2 u| ≤ X ∧ |h3 u| ≤ X) ∧
      (∀ u, χ u ≠ 0 → h u * Real.cos u = 1) ∧
      ∫ u in (0 : ℝ)..2 * π, (1 - χ u) ≤ 4 * π * ε := by
  set χ : ℝ → ℝ := fun u => Real.smoothTransition ((Real.cos u ^ 2 - ε ^ 2) / (3 * ε ^ 2)) with hχ
  set H : ℝ → ℝ := fun u => Real.cos u ^ 2 +
    (1 - Real.smoothTransition (Real.cos u ^ 2 / ε ^ 2)) with hH
  set h : ℝ → ℝ := fun u => Real.cos u / H u with hh
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have cχ : ContDiff ℝ ∞ χ := by simp only [hχ]; fun_prop
  have cH : ContDiff ℝ ∞ H := by simp only [hH]; fun_prop
  have hH0 : ∀ u, H u ≠ 0 := by
    intro u
    have h1 := Real.smoothTransition.le_one (Real.cos u ^ 2 / ε ^ 2)
    have h2 := sq_nonneg (Real.cos u)
    simp only [hH]
    rcases eq_or_lt_of_le h2 with h3 | h3
    · rw [← h3]; simp
    · have : 0 < Real.cos u ^ 2 + (1 - Real.smoothTransition (Real.cos u ^ 2 / ε ^ 2)) := by
        linarith
      exact this.ne'
  have ch : ContDiff ℝ ∞ h := by
    simp only [hh]
    exact Real.contDiff_cos.div cH hH0
  have pχπ : Function.Periodic χ π := fun u => by simp [hχ, Real.cos_add_pi]
  have pχ : Function.Periodic χ (2 * π) := fun u => by simp only [hχ, Real.cos_add_two_pi]
  have ph : Function.Periodic h (2 * π) := fun u => by
    simp only [hh, hH, Real.cos_add_two_pi]
  obtain ⟨c1, p1, d1, -⟩ := freeLower_smooth cχ pχ
  obtain ⟨c2, p2, d2, M1, hM1⟩ := freeLower_smooth c1 p1
  obtain ⟨-, -, -, M2, hM2⟩ := freeLower_smooth c2 p2
  obtain ⟨k1, r1, e1, N0, hN0⟩ := freeLower_smooth ch ph
  obtain ⟨k2, r2, e2, N1, hN1⟩ := freeLower_smooth k1 r1
  obtain ⟨k3, r3, e3, N2, hN2⟩ := freeLower_smooth k2 r2
  obtain ⟨-, -, -, N3, hN3⟩ := freeLower_smooth k3 r3
  set X : ℝ := max (max 1 (max M1 M2)) (max (max N0 N1) (max N2 N3)) with hX
  refine ⟨X, χ, _, _, h, _, _, _, by simp [hX], ⟨d1, d2, c2.continuous⟩,
    ⟨e1, e2, e3, k3.continuous⟩, ⟨pχ, p1⟩, ⟨ph, r1, r2⟩, fun u =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun u => ⟨(hM1 u).trans (by simp [hX]), (hM2 u).trans (by simp [hX])⟩,
    fun u => ⟨(hN0 u).trans (by simp [hX]), (hN1 u).trans (by simp [hX]),
      (hN2 u).trans (by simp [hX]), (hN3 u).trans (by simp [hX])⟩, ?_, ?_⟩
  · intro u hu
    have hc : ε ^ 2 < Real.cos u ^ 2 := by
      by_contra hne
      push Not at hne
      exact hu (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    have h1 : Real.smoothTransition (Real.cos u ^ 2 / ε ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    have h2 : Real.cos u ≠ 0 := by
      intro h0
      rw [h0] at hc
      nlinarith [sq_nonneg ε]
    simp only [hh, hH, h1]
    field_simp
    ring
  · refine freeLower_loss hε hε1 (by have := cχ.continuous; fun_prop)
      (fun u => by simp only [pχπ u]) (fun u => ?_) (fun u hu => ?_)
    · have := Real.smoothTransition.nonneg ((Real.cos u ^ 2 - ε ^ 2) / (3 * ε ^ 2))
      simp only [hχ]; linarith
    · have h4 : (2 * ε) ^ 2 ≤ Real.cos u ^ 2 := by
        rw [← sq_abs (Real.cos u)]
        gcongr
      have : χ u = 1 := Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ (by positivity)]; nlinarith)
      rw [this, sub_self]

/-- The displacement `ζ(u) = s − arcsin(t h(u))` of a level curve from the line `π/2`: it and its
first three derivatives are small with `|t|` and `|s|`. -/
private theorem freeLower_branch {X : ℝ} (hX : 1 ≤ X) {h h1 h2 h3 : ℝ → ℝ}
    (dh : ∀ u, HasDerivAt h (h1 u) u) (dh1 : ∀ u, HasDerivAt h1 (h2 u) u)
    (dh2 : ∀ u, HasDerivAt h2 (h3 u) u) (ch3 : Continuous h3)
    (ph : Function.Periodic h (2 * π)) (ph1 : Function.Periodic h1 (2 * π))
    (ph2 : Function.Periodic h2 (2 * π))
    (bh : ∀ u, |h u| ≤ X ∧ |h1 u| ≤ X ∧ |h2 u| ≤ X ∧ |h3 u| ≤ X)
    {t s : ℝ} (ht : |t| * X ≤ 1 / 2) :
    ∃ ζ1 ζ2 ζ3 : ℝ → ℝ, (∀ u, HasDerivAt (fun u => s - Real.arcsin (t * h u)) (ζ1 u) u) ∧
      (∀ u, HasDerivAt ζ1 (ζ2 u) u) ∧ (∀ u, HasDerivAt ζ2 (ζ3 u) u) ∧ Continuous ζ3 ∧
      ζ1 (2 * π) = ζ1 0 ∧ ζ2 (2 * π) = ζ2 0 ∧
      (∀ u, |s - Real.arcsin (t * h u)| ≤ |s| + 2 * X * |t|) ∧
      ∀ u, |ζ1 u| ≤ 130 * X ^ 5 * |t| ∧ |ζ2 u| ≤ 130 * X ^ 5 * |t| ∧
        |ζ3 u| ≤ 130 * X ^ 5 * |t| := by
  have hX0 : 0 < X := by linarith
  have ht0 := abs_nonneg t
  have ht1 : |t| ≤ 1 := by nlinarith
  have hth : ∀ u, |t * h u| ≤ 1 / 2 := fun u => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (bh u).1 ht0).trans ht
  have hth2 : ∀ u, (t * h u) ^ 2 ≤ 1 / 4 := fun u => by
    rw [← sq_abs]
    calc |t * h u| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr; exact hth u
      _ = 1 / 4 := by norm_num
  have hpos : ∀ u, 0 < 1 - (t * h u) ^ 2 := fun u => by have := hth2 u; linarith
  set r : ℝ → ℝ := fun u => (√(1 - (t * h u) ^ 2))⁻¹ with hr
  set r1 : ℝ → ℝ := fun u => t ^ 2 * (h u * h1 u) * r u ^ 3 with hr1
  set r2 : ℝ → ℝ := fun u => t ^ 2 * (h1 u * h1 u + h u * h2 u) * r u ^ 3 +
    t ^ 2 * (h u * h1 u) * (3 * r u ^ 2 * r1 u) with hr2
  have dr : ∀ u, HasDerivAt r (r1 u) u := fun u => by
    have hs : √(1 - (t * h u) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos u)).ne'
    have e1 := ((((dh u).const_mul t).pow 2).const_sub 1).sqrt (hpos u).ne'
    have e2 := e1.inv hs
    convert e2 using 1
    simp only [hr1, hr, Pi.pow_apply]
    field_simp
    push_cast
    ring
  have dr1 : ∀ u, HasDerivAt r1 (r2 u) u := fun u => by
    have e1 := (((dh u).mul (dh1 u)).const_mul (t ^ 2)).mul ((dr u).pow 3)
    convert e1 using 1
  set ζ1 : ℝ → ℝ := fun u => -(t * (h1 u * r u)) with hζ1
  set ζ2 : ℝ → ℝ := fun u => -(t * (h2 u * r u + h1 u * r1 u)) with hζ2
  set ζ3 : ℝ → ℝ := fun u => -(t * ((h3 u * r u + h2 u * r1 u) + (h2 u * r1 u + h1 u * r2 u)))
    with hζ3
  have cont : ∀ {f f' : ℝ → ℝ}, (∀ u, HasDerivAt f (f' u) u) → Continuous f := fun h =>
    continuous_iff_continuousAt.mpr fun u => (h u).continuousAt
  have c0 := cont dh
  have c1 := cont dh1
  have c2 := cont dh2
  have c3 := cont dr
  have c4 := cont dr1
  have br : ∀ u, |r u| ≤ 2 := fun u => by
    simp only [hr]
    rw [abs_of_nonneg (by positivity), inv_le_comm₀ (Real.sqrt_pos.mpr (hpos u)) two_pos]
    apply Real.le_sqrt_of_sq_le
    have := hth2 u
    norm_num
    linarith
  have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
  have br1 : ∀ u, |r1 u| ≤ 8 * X ^ 2 := fun u => by
    simp only [hr1, abs_mul, abs_pow]
    calc _ ≤ 1 * (X * X) * (2 : ℝ) ^ 3 := by
          gcongr
          exacts [(bh u).1, (bh u).2.1, br u]
      _ = _ := by ring
  have br2 : ∀ u, |r2 u| ≤ 112 * X ^ 4 := fun u => by
    simp only [hr2]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_pow]
    have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
    rw [h3]
    have h4 : |h1 u * h1 u + h u * h2 u| ≤ X * X + X * X := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      gcongr
      exacts [(bh u).2.1, (bh u).2.1, (bh u).1, (bh u).2.2.1]
    calc _ ≤ 1 * (X * X + X * X) * (2 : ℝ) ^ 3 + 1 * (X * X) * (3 * 2 ^ 2 * (8 * X ^ 2)) := by
          gcongr
          exacts [br u, (bh u).1, (bh u).2.1, br u, br1 u]
      _ = 16 * X ^ 2 + 96 * X ^ 4 := by ring
      _ ≤ 112 * X ^ 4 := by
          have : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
          linarith
  have x1 : X ≤ X ^ 5 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 5 := pow_le_pow_right₀ hX (by norm_num)
  have x3 : X ^ 3 ≤ X ^ 5 := pow_le_pow_right₀ hX (by norm_num)
  refine ⟨ζ1, ζ2, ζ3, fun u => ?_, fun u => ?_, fun u => ?_, ?_, ?_, ?_, fun u => ?_, fun u => ?_⟩
  · have hne1 : t * h u ≠ -1 := by
      intro h0
      have := hth u
      rw [h0] at this
      norm_num at this
    have hne2 : t * h u ≠ 1 := by
      intro h0
      have := hth u
      rw [h0] at this
      norm_num at this
    have e1 := (Real.hasDerivAt_arcsin hne1 hne2).comp u ((dh u).const_mul t)
    have e2 : HasDerivAt (fun u => s - Real.arcsin (t * h u)) _ u := e1.const_sub s
    convert e2 using 1
    simp only [hζ1, hr, one_div]
    ring
  · exact (((dh1 u).mul (dr u)).const_mul t).neg
  · exact ((((dh2 u).mul (dr u)).add ((dh1 u).mul (dr1 u))).const_mul t).neg
  · fun_prop
  · have a := ph 0
    have b := ph1 0
    rw [zero_add] at a b
    simp only [hζ1, hr, a, b]
  · have a := ph 0
    have b := ph1 0
    have c := ph2 0
    rw [zero_add] at a b c
    simp only [hζ2, hr1, hr, a, b, c]
  · have e1 : |Real.arcsin (t * h u)| ≤ 2 * X * |t| := by
      set y := Real.arcsin (t * h u) with hy
      have y1 : |y| ≤ π / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,
        Real.arcsin_le_pi_div_two _⟩
      have y2 := Real.mul_abs_le_abs_sin y1
      rw [hy, Real.sin_arcsin (by linarith [(abs_le.mp (hth u)).1])
        (by linarith [(abs_le.mp (hth u)).2]), ← hy, abs_mul] at y2
      have y3 : |t| * |h u| ≤ |t| * X := by gcongr; exact (bh u).1
      have y4 : 1 / 2 * |y| ≤ 2 / π * |y| := by
        gcongr ?_ * _
        rw [div_le_div_iff₀ two_pos Real.pi_pos]
        linarith [Real.pi_le_four]
      linarith
    have := abs_sub s (Real.arcsin (t * h u))
    linarith
  · refine ⟨?_, ?_, ?_⟩
    · simp only [hζ1, abs_neg, abs_mul]
      calc _ ≤ |t| * (X * 2) := by
            gcongr
            exacts [(bh u).2.1, br u]
        _ ≤ |t| * (130 * X ^ 5) := mul_le_mul_of_nonneg_left (by linarith) ht0
        _ = _ := by ring
    · simp only [hζ2, abs_neg, abs_mul]
      have : |h2 u * r u + h1 u * r1 u| ≤ X * 2 + X * (8 * X ^ 2) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        exacts [(bh u).2.2.1, br u, (bh u).2.1, br1 u]
      calc _ ≤ |t| * (X * 2 + X * (8 * X ^ 2)) := by gcongr
        _ ≤ |t| * (130 * X ^ 5) := mul_le_mul_of_nonneg_left (by nlinarith) ht0
        _ = _ := by ring
    · simp only [hζ3, abs_neg, abs_mul]
      have : |(h3 u * r u + h2 u * r1 u) + (h2 u * r1 u + h1 u * r2 u)| ≤
          (X * 2 + X * (8 * X ^ 2)) + (X * (8 * X ^ 2) + X * (112 * X ^ 4)) := by
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
        simp only [abs_mul]
        gcongr
        exacts [(bh u).2.2.2, br u, (bh u).2.2.1, br1 u, (bh u).2.2.1, br1 u, (bh u).2.1, br2 u]
      calc _ ≤ |t| * ((X * 2 + X * (8 * X ^ 2)) + (X * (8 * X ^ 2) + X * (112 * X ^ 4))) := by
            gcongr
        _ ≤ |t| * (130 * X ^ 5) := mul_le_mul_of_nonneg_left (by nlinarith) ht0
        _ = _ := by ring

/-! ### The quadratic forms along a curve -/

/-- The trial function `Σ_i v_i e^{i(a_i u + b_i y)}` of §16.1 in the coordinates `(u, y)`. -/
def freeLower_wave {k : ℕ} (a b : Fin k → ℤ) (v : Fin k → ℝ) (u y : ℝ) : ℂ :=
  ∑ i, (v i : ℂ) * Complex.exp (Complex.I * ((a i * u + b i * y : ℝ) : ℂ))

private theorem freeLower_wave_cont {k : ℕ} (a b : Fin k → ℤ) (v : Fin k → ℝ) :
    Continuous fun p : ℝ × ℝ => freeLower_wave a b v p.1 p.2 := by
  unfold freeLower_wave
  fun_prop

private theorem freeLower_wave_sq {k : ℕ} (a b : Fin k → ℤ) (v : Fin k → ℝ) (u y : ℝ) :
    ‖freeLower_wave a b v u y‖ ^ 2 = ∑ i, ∑ j, v i * v j * (Complex.exp (Complex.I *
      ((((a i - a j : ℤ) : ℝ) * u + ((b i - b j : ℤ) : ℝ) * y : ℝ) : ℂ))).re := by
  have h1 : ((‖freeLower_wave a b v u y‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((((a i - a j : ℤ) : ℝ) * u + ((b i - b j : ℤ) : ℝ) * y : ℝ) : ℂ)) := by
    have h2 : ((‖freeLower_wave a b v u y‖ ^ 2 : ℝ) : ℂ) = freeLower_wave a b v u y *
        (starRingEnd ℂ) (freeLower_wave a b v u y) := by
      rw [Complex.mul_conj']
      push_cast
      ring
    rw [h2]
    simp only [freeLower_wave, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_mul_mul_comm,
      ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have h3 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h3
  rw [h3]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]

/-- The entry `∫ χ(u) e^{i(mu + n y(u))} du` of the matrices `B_θ`, `B_*` of §16.1, times `2π`. -/
def freeLower_entry (χ y : ℝ → ℝ) (m n : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..2 * π, (χ u : ℂ) * Complex.exp (Complex.I * ((m * u + n * y u : ℝ) : ℂ))

/-- The integral of `χ‖wave‖²` along the curve `y(u)` is the quadratic form of the entries. -/
private theorem freeLower_form_eq {k : ℕ} (a b : Fin k → ℤ) (v : Fin k → ℝ) {χ y : ℝ → ℝ}
    (hχ : Continuous χ) (hy : Continuous y) :
    ∫ u in (0 : ℝ)..2 * π, χ u * ‖freeLower_wave a b v u (y u)‖ ^ 2 =
      ∑ i, ∑ j, v i * v j * (freeLower_entry χ y (a i - a j) (b i - b j)).re := by
  have hre : ∀ m n : ℤ, (freeLower_entry χ y m n).re = ∫ u in (0 : ℝ)..2 * π,
      χ u * (Complex.exp (Complex.I * ((m * u + n * y u : ℝ) : ℂ))).re := by
    intro m n
    have hc : Continuous fun u => (χ u : ℂ) *
        Complex.exp (Complex.I * ((m * u + n * y u : ℝ) : ℂ)) := by fun_prop
    have := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 (2 * π))
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at this
    exact this.symm
  simp only [hre, freeLower_wave_sq, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  ring

/-- A constant phase factors out of an entry. -/
private theorem freeLower_entry_shift (χ ζ : ℝ → ℝ) (c : ℝ) (m n : ℤ) :
    ‖freeLower_entry χ (fun u => c + ζ u) m n‖ = ‖freeLower_entry χ ζ m n‖ := by
  have h : freeLower_entry χ (fun u => c + ζ u) m n =
      Complex.exp (((n * c : ℝ) : ℂ) * Complex.I) * freeLower_entry χ ζ m n := by
    unfold freeLower_entry
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The two bounds of an entry difference meet: `min(Ax, B/x²) ≤ δx^{−3/2}` once
`A ≤ δ⁶/B⁵`. -/
private theorem freeLower_min {A B δ x y : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hAB : A ≤ δ ^ 6 / B ^ 5) (hx : 0 < x) (h1 : y ≤ A * x) (h2 : y ≤ B / x ^ 2) :
    y ≤ δ * x ^ (-(3 / 2) : ℝ) := by
  set t := √x with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hx
  have hxt : x = t ^ 2 := (Real.sq_sqrt hx.le).symm
  have hr : x ^ (-(3 / 2) : ℝ) = (t ^ 3)⁻¹ := by
    rw [Real.rpow_neg hx.le, ht, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total t (B / δ) with h | h
  · calc y * t ^ 3 ≤ A * x * t ^ 3 := by gcongr
      _ = A * t ^ 5 := by rw [hxt]; ring
      _ ≤ δ ^ 6 / B ^ 5 * (B / δ) ^ 5 := by gcongr
      _ = δ := by field_simp
  · rw [div_le_iff₀ hδ] at h
    calc y * t ^ 3 ≤ B / x ^ 2 * t ^ 3 := by gcongr
      _ = B / t := by rw [hxt]; field_simp
      _ ≤ δ := by rw [div_le_iff₀ ht0]; linarith

/-- Schur's test for a real form with symmetric bounds. -/
private theorem freeLower_schur {k : ℕ} (M d : Fin k → Fin k → ℝ) {B : ℝ}
    (hM : ∀ i j, |M i j| ≤ d i j) (hsym : ∀ i j, d i j = d j i) (hrow : ∀ i, ∑ j, d i j ≤ B)
    (v : Fin k → ℝ) : |∑ i, ∑ j, v i * v j * M i j| ≤ B * ∑ i, v i ^ 2 := by
  have h1 : |∑ i, ∑ j, v i * v j * M i j| ≤ ∑ i, ∑ j, (v i ^ 2 / 2 + v j ^ 2 / 2) * d i j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have h2 : |v i * v j| ≤ v i ^ 2 / 2 + v j ^ 2 / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    exact mul_le_mul h2 (hM i j) (abs_nonneg _) (by positivity)
  have h2 : ∑ i, ∑ j, v j ^ 2 / 2 * d i j = ∑ i, ∑ j, v i ^ 2 / 2 * d i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]
  refine h1.trans ?_
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h2, ← two_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg (v i))]

/-- The row constant `Σ_{m ∈ ℤ} |m|^{−3/2}` (the term `m = 0` is `0`). -/
def freeLower_Z : ℝ := ∑' m : ℤ, |(m : ℝ)| ^ (-(3 / 2) : ℝ)

private theorem freeLower_row {k : ℕ} {a : Fin k → ℤ} (ha : Function.Injective a) (i : Fin k) :
    ∑ j, |((a i - a j : ℤ) : ℝ)| ^ (-(3 / 2) : ℝ) ≤ freeLower_Z := by
  have hinj : Function.Injective fun j => a i - a j := fun j j' h => ha (by simpa using h)
  have := (Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)).sum_le_tsum
    (Finset.univ.image fun j => a i - a j) fun m _ => by positivity
  rwa [Finset.sum_image fun x _ y _ h => hinj h] at this

/-- The difference `B_θ − B_*` of §16.1: the forms along `π/2 + ζ(u)` and along `π/2` differ by at
most `2π · δZ‖v‖²`. -/
private theorem freeLower_compare {χ χ1 χ2 ζ ζ1 ζ2 ζ3 : ℝ → ℝ} {X κ A δ : ℝ} (hX : 1 ≤ X)
    (hχ : ∀ u, HasDerivAt χ (χ1 u) u) (hχ1 : ∀ u, HasDerivAt χ1 (χ2 u) u)
    (hχ2 : Continuous χ2) (hζ : ∀ u, HasDerivAt ζ (ζ1 u) u) (hζ1 : ∀ u, HasDerivAt ζ1 (ζ2 u) u)
    (hζ2 : ∀ u, HasDerivAt ζ2 (ζ3 u) u) (hζ3 : Continuous ζ3)
    (pχ : χ (2 * π) = χ 0) (pχ1 : χ1 (2 * π) = χ1 0) (pζ : ζ (2 * π) = ζ 0)
    (pζ1 : ζ1 (2 * π) = ζ1 0) (pζ2 : ζ2 (2 * π) = ζ2 0)
    (bχ : ∀ u, |χ u| ≤ 1) (bχ1 : ∀ u, |χ1 u| ≤ X) (bχ2 : ∀ u, |χ2 u| ≤ X)
    (bζ1 : ∀ u, |ζ1 u| ≤ κ) (bζ2 : ∀ u, |ζ2 u| ≤ κ) (bζ3 : ∀ u, |ζ3 u| ≤ κ)
    {k : ℕ} {a b : Fin k → ℤ} (ha : Function.Injective a)
    (hκ : ∀ i j, |((b i - b j : ℤ) : ℝ)| * κ ≤ |((a i - a j : ℤ) : ℝ)| / 2)
    (hA : ∀ i j u, |((b i - b j : ℤ) : ℝ) * ζ u| ≤ A * |((a i - a j : ℤ) : ℝ)|)
    (hδ : 0 < δ) (hAδ : A ≤ δ ^ 6 / (64 * X) ^ 5) (v : Fin k → ℝ) :
    |(∫ u in (0 : ℝ)..2 * π, χ u * ‖freeLower_wave a b v u (π / 2 + ζ u)‖ ^ 2) -
      ∫ u in (0 : ℝ)..2 * π, χ u * ‖freeLower_wave a b v u (π / 2)‖ ^ 2| ≤
      2 * π * (δ * freeLower_Z) * ∑ i, v i ^ 2 := by
  have cont : ∀ {f f' : ℝ → ℝ}, (∀ u, HasDerivAt f (f' u) u) → Continuous f := fun h =>
    continuous_iff_continuousAt.mpr fun u => (h u).continuousAt
  have cχ := cont hχ
  have cζ := cont hζ
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (bζ1 0)
  rw [freeLower_form_eq a b v cχ (y := fun u => π / 2 + ζ u) (by fun_prop),
    freeLower_form_eq a b v cχ (y := fun _ => π / 2) continuous_const,
    ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, ← Complex.sub_re]
  refine freeLower_schur _
    (fun i j => 2 * π * (δ * |((a i - a j : ℤ) : ℝ)| ^ (-(3 / 2) : ℝ))) (fun i j => ?_)
    (fun i j => ?_) (fun i => ?_) v
  · refine (Complex.abs_re_le_norm _).trans ?_
    rcases eq_or_ne (a i - a j) 0 with h0 | h0
    · have hij : i = j := ha (sub_eq_zero.mp h0)
      subst hij
      have : freeLower_entry χ (fun u => π / 2 + ζ u) (a i - a i) (b i - b i) =
          freeLower_entry χ (fun _ => π / 2) (a i - a i) (b i - b i) := by
        simp [freeLower_entry]
      rw [this, sub_self, norm_zero]
      positivity
    · have hm : 0 < |((a i - a j : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h0)
      have near : ‖freeLower_entry χ (fun u => π / 2 + ζ u) (a i - a j) (b i - b j) -
          freeLower_entry χ (fun _ => π / 2) (a i - a j) (b i - b j)‖ ≤
          A * |((a i - a j : ℤ) : ℝ)| * |2 * π - 0| := by
        unfold freeLower_entry
        rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u _
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have e : Complex.exp (Complex.I * ((((a i - a j : ℤ) : ℝ) * u +
              ((b i - b j : ℤ) : ℝ) * (π / 2 + ζ u) : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((((a i - a j : ℤ) : ℝ) * u +
              ((b i - b j : ℤ) : ℝ) * (π / 2) : ℝ) : ℂ)) =
            Complex.exp ((((a i - a j : ℤ) : ℝ) * u +
              ((b i - b j : ℤ) : ℝ) * (π / 2) : ℝ) * Complex.I) *
            (Complex.exp (Complex.I * ((((b i - b j : ℤ) : ℝ) * ζ u : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2
          · push_cast; ring
          · ring
        rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        calc _ ≤ 1 * (A * |((a i - a j : ℤ) : ℝ)|) := by
              refine mul_le_mul (bχ u) ?_ (norm_nonneg _) zero_le_one
              exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hA i j u)
          _ = _ := one_mul _
      have far1 : ‖freeLower_entry χ (fun u => π / 2 + ζ u) (a i - a j) (b i - b j)‖ ≤
          2 * π * (32 * X / ((a i - a j : ℤ) : ℝ) ^ 2) := by
        rw [freeLower_entry_shift]
        exact freeLower_decay hX hχ hχ1 hχ2 hζ hζ1 hζ2 hζ3 pχ pχ1 pζ pζ1 pζ2 bχ bχ1 bχ2 bζ1 bζ2
          bζ3 h0 (hκ i j)
      have far2 : ‖freeLower_entry χ (fun _ => π / 2) (a i - a j) (b i - b j)‖ ≤
          2 * π * (32 * X / ((a i - a j : ℤ) : ℝ) ^ 2) := by
        have := freeLower_entry_shift χ (fun _ => 0) (π / 2) (a i - a j) (b i - b j)
        simp only [add_zero] at this
        rw [this]
        have hc : ∀ u : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ => 0) u) u := fun u =>
          hasDerivAt_const u 0
        exact freeLower_decay (ζ1 := fun _ => 0) (ζ2 := fun _ => 0) (ζ3 := fun _ => 0) hX hχ hχ1
          hχ2 hc hc hc continuous_const pχ pχ1 rfl rfl rfl bχ bχ1 bχ2 (by simpa using hκ0)
          (by simpa using hκ0) (by simpa using hκ0) h0 (hκ i j)
      set D := freeLower_entry χ (fun u => π / 2 + ζ u) (a i - a j) (b i - b j) -
          freeLower_entry χ (fun _ => π / 2) (a i - a j) (b i - b j) with hD
      have far : ‖D‖ ≤ 2 * π * (64 * X / |((a i - a j : ℤ) : ℝ)| ^ 2) := by
        rw [sq_abs]
        refine (norm_sub_le _ _).trans ((add_le_add far1 far2).trans_eq ?_)
        ring
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at near
      have key := freeLower_min (y := ‖D‖ / (2 * π)) (by positivity : 0 < 64 * X) hδ hAδ hm
        (by rw [div_le_iff₀ Real.two_pi_pos]; exact near)
        (by rw [div_le_iff₀ Real.two_pi_pos]; linarith)
      rw [div_le_iff₀ Real.two_pi_pos] at key
      linarith
  · rw [← abs_neg]
    congr 5
    push_cast
    ring
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    have := freeLower_row ha i
    gcongr

/-- Orthonormality without the cutoff: the form at a constant phase is `2π‖v‖²`. -/
private theorem freeLower_ortho {k : ℕ} {a b : Fin k → ℤ} (ha : Function.Injective a) (c : ℝ)
    (v : Fin k → ℝ) :
    ∫ u in (0 : ℝ)..2 * π, ‖freeLower_wave a b v u c‖ ^ 2 = 2 * π * ∑ i, v i ^ 2 := by
  have h := freeLower_form_eq a b v (χ := fun _ => 1) (y := fun _ => c) continuous_const
    continuous_const
  simp only [one_mul] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [freeLower_entry]
    ring
  · intro j _ hji
    have h0 : a i - a j ≠ 0 := fun h0 => hji (ha (sub_eq_zero.mp h0)).symm
    have h1 := freeLower_entry_shift (fun _ => 1) (fun _ => 0) c (a i - a j) (b i - b j)
    simp only [add_zero] at h1
    have h2 := freeLower_ibp (φ := fun u => u) (φ1 := fun _ => 1) (G := fun _ => 1)
      (G1 := fun _ => 0) (fun u => hasDerivAt_id u) (fun u => hasDerivAt_const u 1)
      continuous_const continuous_const rfl (m := ((a i - a j : ℤ) : ℝ))
      (Int.cast_ne_zero.mpr h0) (by
        have : Complex.I * ((((a i - a j : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) =
            Complex.I * ((((a i - a j : ℤ) : ℝ) * 0 : ℝ) : ℂ) +
              (a i - a j : ℤ) * (2 * π * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
    have h3 : freeLower_entry (fun _ => 1) (fun _ => c) (a i - a j) (b i - b j) = 0 := by
      rw [← norm_eq_zero, h1]
      simp only [freeLower_entry, mul_zero, add_zero]
      simp only [mul_one, Complex.ofReal_zero, zero_mul, intervalIntegral.integral_zero,
        norm_zero, zero_div] at h2
      exact h2
    rw [h3, Complex.zero_re, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-! ### Deletion of eigenvectors -/

/-- A nonnegative real symmetric matrix of trace at most `T` has form at most `½‖v‖²` on a
subspace of codimension at most `2T`. -/
private theorem freeLower_delete {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    (hpos : ∀ v : Fin k → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)) {T : ℝ} (hT : A.trace ≤ T) :
    ∃ W : Submodule ℝ (Fin k → ℝ), (k : ℝ) - 2 * T ≤ (Module.finrank ℝ W : ℝ) ∧
      ∀ v ∈ W, v ⬝ᵥ (A *ᵥ v) ≤ 1 / 2 * ∑ i, v i ^ 2 := by
  classical
  set U : Matrix (Fin k) (Fin k) ℝ := (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hform : ∀ v : Fin k → ℝ, v ⬝ᵥ (A *ᵥ v) = ∑ i, hA.eigenvalues i * (Uᵀ *ᵥ v) i ^ 2 := by
    intro v
    have h1 : A = U * diagonal hA.eigenvalues * Uᵀ := by
      have := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] at this
      exact this
    calc v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((U * diagonal hA.eigenvalues * Uᵀ) *ᵥ v) := by rw [← h1]
      _ = _ := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hpars : ∀ v : Fin k → ℝ, ∑ i, (Uᵀ *ᵥ v) i ^ 2 = ∑ i, v i ^ 2 := by
    intro v
    have : (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hUU,
        one_mulVec]
    simpa only [dotProduct, ← sq] using this
  have hnn : ∀ i, 0 ≤ hA.eigenvalues i := by
    have : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => by
      simpa using hpos x
    exact this.eigenvalues_nonneg
  set S : Finset (Fin k) := Finset.univ.filter fun i => 1 / 2 < hA.eigenvalues i with hS
  have hcard : (S.card : ℝ) ≤ 2 * T := by
    have h1 : A.trace = ∑ i, hA.eigenvalues i := by
      simpa using hA.trace_eq_sum_eigenvalues
    have h2 : (S.card : ℝ) * (1 / 2) ≤ ∑ i ∈ S, hA.eigenvalues i := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun i hi => (Finset.mem_filter.mp hi).2.le
    have h3 : ∑ i ∈ S, hA.eigenvalues i ≤ ∑ i, hA.eigenvalues i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hnn i
    linarith
  let f : (Fin k → ℝ) →ₗ[ℝ] (S → ℝ) := (LinearMap.funLeft ℝ ℝ (Subtype.val : S → Fin k)).comp
    (Matrix.mulVecLin Uᵀ)
  refine ⟨LinearMap.ker f, ?_, fun v hv => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : Module.finrank ℝ (LinearMap.range f) ≤ S.card := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    have h3 : (k : ℝ) = (Module.finrank ℝ (LinearMap.range f) : ℝ) +
        (Module.finrank ℝ (LinearMap.ker f) : ℝ) := by exact_mod_cast h1.symm
    have h4 : (Module.finrank ℝ (LinearMap.range f) : ℝ) ≤ S.card := by exact_mod_cast h2
    linarith
  · have hz : ∀ i ∈ S, (Uᵀ *ᵥ v) i = 0 := fun i hi =>
      congrFun (LinearMap.mem_ker.mp hv) (⟨i, hi⟩ : S)
    rw [hform, ← hpars v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [hz i hi]; simp
    · have : hA.eigenvalues i ≤ 1 / 2 := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp h⟩)
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- The comparison matrix `B_*` of §16.1: with a cutoff of loss `∫(1 − χ) ≤ 2πτ`, the form along
`π/2` is at least `π‖v‖²` on a subspace of codimension at most `2kτ`. -/
private theorem freeLower_star {χ : ℝ → ℝ} (hχ : Continuous χ) (h1 : ∀ u, χ u ≤ 1) {τ : ℝ}
    (hτ : ∫ u in (0 : ℝ)..2 * π, (1 - χ u) ≤ 2 * π * τ) {k : ℕ} {a : Fin k → ℤ}
    (ha : Function.Injective a) (b : Fin k → ℤ) :
    ∃ W : Submodule ℝ (Fin k → ℝ), (1 - 2 * τ) * k ≤ (Module.finrank ℝ W : ℝ) ∧
      ∀ v ∈ W, π * ∑ i, v i ^ 2 ≤
        ∫ u in (0 : ℝ)..2 * π, χ u * ‖freeLower_wave a b v u (π / 2)‖ ^ 2 := by
  have h2π := Real.two_pi_pos
  set M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => (2 * π)⁻¹ *
    (freeLower_entry (fun u => 1 - χ u) (fun _ => π / 2) (a i - a j) (b i - b j)).re with hM
  have hc : Continuous fun u => 1 - χ u := by fun_prop
  have hform : ∀ v : Fin k → ℝ, v ⬝ᵥ (M *ᵥ v) = (2 * π)⁻¹ *
      ∫ u in (0 : ℝ)..2 * π, (1 - χ u) * ‖freeLower_wave a b v u (π / 2)‖ ^ 2 := by
    intro v
    rw [freeLower_form_eq a b v hc continuous_const, Finset.mul_sum]
    simp only [dotProduct, mulVec, Finset.mul_sum, hM, of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsym : M.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, hM, of_apply]
    congr 1
    rw [← Complex.conj_re]
    congr 1
    unfold freeLower_entry
    rw [← intervalIntegral.intervalIntegral_conj]
    congr 1
    funext u
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    congr 2
    push_cast
    ring
  have hpos : ∀ v : Fin k → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
    intro v
    rw [hform]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg h2π.le fun u _ => ?_)
    exact mul_nonneg (by linarith [h1 u]) (by positivity)
  have htr : M.trace ≤ k * τ := by
    have hd : ∀ i, M i i ≤ τ := by
      intro i
      have e : freeLower_entry (fun u => 1 - χ u) (fun _ => π / 2) (a i - a i) (b i - b i) =
          ((∫ u in (0 : ℝ)..2 * π, (1 - χ u) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        simp [freeLower_entry]
      simp only [hM, of_apply, e, Complex.ofReal_re]
      rw [inv_mul_le_iff₀ h2π]
      exact hτ
    calc M.trace = ∑ i, M i i := rfl
      _ ≤ ∑ _i : Fin k, τ := Finset.sum_le_sum fun i _ => hd i
      _ = k * τ := by simp
  obtain ⟨W, hW, hWf⟩ := freeLower_delete hsym hpos htr
  refine ⟨W, by linarith, fun v hv => ?_⟩
  have h3 := hWf v hv
  rw [hform, inv_mul_le_iff₀ h2π] at h3
  have hw : Continuous fun u => ‖freeLower_wave a b v u (π / 2)‖ ^ 2 := by
    have := (freeLower_wave_cont a b v).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => π / 2))
    exact (this.norm).pow 2
  have hχw : Continuous fun u => χ u * ‖freeLower_wave a b v u (π / 2)‖ ^ 2 := hχ.mul hw
  have h4 : ∫ u in (0 : ℝ)..2 * π, (1 - χ u) * ‖freeLower_wave a b v u (π / 2)‖ ^ 2 =
      (∫ u in (0 : ℝ)..2 * π, ‖freeLower_wave a b v u (π / 2)‖ ^ 2) -
        ∫ u in (0 : ℝ)..2 * π, χ u * ‖freeLower_wave a b v u (π / 2)‖ ^ 2 := by
    rw [← intervalIntegral.integral_sub (hw.intervalIntegrable _ _)
      (hχw.intervalIntegrable _ _)]
    congr 1
    funext u
    ring
  rw [h4, freeLower_ortho ha] at h3
  linarith

/-! ### The torus average in the coordinates `(u, y)` -/

private theorem freeLower_inner_cont {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    Continuous fun x => ∫ y in a..b, F (x, y) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simpa [Function.uncurry_def] using hF

private theorem freeLower_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F (x, y) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  apply intervalIntegral_intervalIntegral_swap
  have hc : Continuous (Function.uncurry fun x y => F (x, y)) := by
    simpa [Function.uncurry_def] using hF
  exact (hc.continuousOn.integrableOn_compact
    ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_uIcc (a := c) (b := d)))).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- The double cover `(u, y) ↦ (u + y, u − y)` of the torus preserves the average. -/
private theorem freeLower_cover {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hp : PathWarm.PathGram_Per f) :
    ∫ u in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, f (u + y, u - y) =
      ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂) := by
  have p1 : ∀ x y, f (x + 2 * π, y) = f (x, y) := fun x y => by
    have := (hp (x, y)).1
    simpa only [Prod.mk_add_mk, add_zero] using this
  have p2 : ∀ x y, f (x, y + 2 * π) = f (x, y) := fun x y => by
    have := (hp (x, y)).2
    simpa only [Prod.mk_add_mk, add_zero] using this
  have h1 : ∀ u : ℝ, ∫ y in (0 : ℝ)..2 * π, f (u + y, u - y) =
      ∫ y in (0 : ℝ)..2 * π, f (y, 2 * u - y) := by
    intro u
    have hg : Function.Periodic (fun y => f (y, 2 * u - y)) (2 * π) := fun y => by
      have := p2 (y + 2 * π) (2 * u - (y + 2 * π))
      simp only
      rw [← this, p1]
      congr 2
      ring
    have e1 := intervalIntegral.integral_comp_add_left (a := 0) (b := 2 * π)
      (fun y => f (y, 2 * u - y)) u
    have e2 := hg.intervalIntegral_add_eq u 0
    rw [add_zero] at e1
    rw [zero_add] at e2
    rw [← e2, ← e1]
    congr 1
    funext y
    congr 2
    ring
  simp only [h1]
  rw [freeLower_swap (F := fun q => f (q.2, 2 * q.1 - q.2)) (by fun_prop)]
  congr 1
  funext y
  have hg : Function.Periodic (fun x => f (y, x)) (2 * π) := fun x => p2 y x
  have hgc : Continuous fun x => f (y, x) := by fun_prop
  have e1 := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 2 * π)
    (fun x => f (y, x)) two_ne_zero y
  have e2 := hg.intervalIntegral_add_eq (-y) 0
  have e3 := hg.intervalIntegral_add_eq (-y + 2 * π) 0
  rw [zero_add] at e2 e3
  have e4 : (2 : ℝ) * (2 * π) - y = -y + 2 * π + 2 * π := by ring
  have e5 : (2 : ℝ) * 0 - y = -y := by ring
  simp only
  rw [e1, e4, e5, ← intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (-y) (-y + 2 * π)) (hgc.intervalIntegrable _ _), e2, e3, smul_eq_mul]
  ring

/-- The lower bound along the free level curves: if along each curve `4 cos u cos y = α + O(η)`
the cutoff form is at least `V`, the integral against the Poisson weight is at least `V/4`. -/
private theorem freeLower_curves {z : ℂ} (hη : 0 < z.im) (hη1 : z.im ≤ 1) {χ h : ℝ → ℝ}
    {N : ℝ × ℝ → ℝ} (hχ : Continuous χ) (hh : Continuous h) (hN : Continuous N)
    (hN0 : ∀ p, 0 ≤ N p) (hNp : ∀ u, Function.Periodic (fun y => N (u, y)) (2 * π))
    (b01 : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hc : ∀ u, χ u ≠ 0 → h u * Real.cos u = 1)
    (hth : ∀ u, |z.re / 4 * h u| ≤ 1) {V : ℝ}
    (hV : ∀ s, |s| ≤ z.im / 4 → V ≤ ∫ u in (0 : ℝ)..2 * π,
      χ u * N (u, π / 2 + (s - Real.arcsin (z.re / 4 * h u)))) :
    V / 4 ≤ ∫ u in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
      PathWarm.PathGram_w z (u + y, u - y) * N (u, y) := by
  set η := z.im with hηdef
  set w : ℝ → ℝ → ℝ := fun u y => PathWarm.PathGram_w z (u + y, u - y) with hw
  have hweq : ∀ u y, w u y = η / ((4 * (Real.cos u * Real.cos y) - z.re) ^ 2 + η ^ 2) := by
    intro u y
    simp only [hw, PathWarm.PathGram_w, Fourier.symbol, Real.cos_add, Real.cos_sub, ← hηdef]
    congr 3
    ring
  have hw0 : ∀ u y, 0 ≤ w u y := fun u y => by rw [hweq]; positivity
  have hwc : Continuous fun p : ℝ × ℝ => w p.1 p.2 := by
    simp only [hweq]
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity
  have hwp : ∀ u y, w u (y + 2 * π) = w u y := fun u y => by
    simp only [hweq, Real.cos_add_two_pi]
  set y₀ : ℝ → ℝ := fun u => π / 2 - Real.arcsin (z.re / 4 * h u) with hy₀
  have hy₀c : Continuous y₀ := by simp only [hy₀]; fun_prop
  have hcurve : ∀ u s, π / 2 + (s - Real.arcsin (z.re / 4 * h u)) = s + y₀ u := fun u s => by
    simp only [hy₀]; ring
  -- the weight on the curves
  have hwl : ∀ u s, |s| ≤ η / 4 → χ u * (1 / (2 * η)) ≤ w u (s + y₀ u) := by
    intro u s hs
    by_cases hu : χ u = 0
    · rw [hu, zero_mul]; exact hw0 _ _
    have h1 : 4 * (Real.cos u * Real.cos (y₀ u)) = z.re := by
      simp only [hy₀]
      rw [Real.cos_pi_div_two_sub, Real.sin_arcsin (abs_le.mp (hth u)).1 (abs_le.mp (hth u)).2]
      linear_combination z.re * hc u hu
    have h2 : |4 * (Real.cos u * Real.cos (s + y₀ u)) - z.re| ≤ η := by
      have e : 4 * (Real.cos u * Real.cos (s + y₀ u)) - z.re =
          4 * (Real.cos u * (Real.cos (s + y₀ u) - Real.cos (y₀ u))) := by
        linear_combination h1
      rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have e1 := Real.abs_cos_sub_cos_le (s + y₀ u) (y₀ u)
      rw [add_sub_cancel_right] at e1
      calc 4 * (|Real.cos u| * |Real.cos (s + y₀ u) - Real.cos (y₀ u)|) ≤ 4 * (1 * (η / 4)) := by
            gcongr
            exacts [Real.abs_cos_le_one u, e1.trans hs]
        _ = η := by ring
    have h3 : (4 * (Real.cos u * Real.cos (s + y₀ u)) - z.re) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]
      gcongr
    rw [hweq]
    calc χ u * (1 / (2 * η)) ≤ 1 * (1 / (2 * η)) := by gcongr; exact (b01 u).2
      _ = η / (η ^ 2 + η ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hinner : ∀ u, ∫ s in (-(η / 4))..(η / 4), 1 / (2 * η) * (χ u * N (u, s + y₀ u)) ≤
      ∫ y in (0 : ℝ)..2 * π, w u y * N (u, y) := by
    intro u
    have hg : Function.Periodic (fun y => w u y * N (u, y)) (2 * π) := fun y => by
      have := hNp u y
      simp only at this ⊢
      rw [hwp, this]
    have hgc : Continuous fun y => w u y * N (u, y) :=
      (hwc.comp (continuous_const.prodMk continuous_id)).mul
        (hN.comp (continuous_const.prodMk continuous_id))
    have e1 := intervalIntegral.integral_comp_add_right (a := -π) (b := π)
      (fun y => w u y * N (u, y)) (y₀ u)
    have e2 := hg.intervalIntegral_add_eq (-π + y₀ u) 0
    rw [zero_add, show -π + y₀ u + 2 * π = π + y₀ u by ring, ← e1] at e2
    rw [← e2]
    have hgc' : Continuous fun s => w u (s + y₀ u) * N (u, s + y₀ u) :=
      hgc.comp (continuous_id.add continuous_const)
    have hπ := Real.pi_gt_three
    calc _ ≤ ∫ s in (-(η / 4))..(η / 4), w u (s + y₀ u) * N (u, s + y₀ u) := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) _ _) (hgc'.intervalIntegrable _ _)
          intro s hs
          have h1 := hwl u s (abs_le.mpr hs)
          calc _ = χ u * (1 / (2 * η)) * N (u, s + y₀ u) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hN0 _)
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          (Filter.Eventually.of_forall fun s => mul_nonneg (hw0 _ _) (hN0 _))
          (hgc'.intervalIntegrable _ _)
  calc V / 4 = ∫ _s in (-(η / 4))..(η / 4), 1 / (2 * η) * V := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        ring
    _ ≤ ∫ s in (-(η / 4))..(η / 4), ∫ u in (0 : ℝ)..2 * π,
          1 / (2 * η) * (χ u * N (u, s + y₀ u)) := by
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((freeLower_inner_cont (F := fun p => 1 / (2 * η) * (χ p.2 * N (p.2, p.1 + y₀ p.2)))
            (by fun_prop) _ _).intervalIntegrable _ _)
        intro s hs
        rw [intervalIntegral.integral_const_mul]
        have := hV s (abs_le.mpr hs)
        simp only [hcurve] at this
        gcongr
    _ = ∫ u in (0 : ℝ)..2 * π, ∫ s in (-(η / 4))..(η / 4),
          1 / (2 * η) * (χ u * N (u, s + y₀ u)) :=
        freeLower_swap (F := fun p => 1 / (2 * η) * (χ p.2 * N (p.2, p.1 + y₀ p.2)))
          (by fun_prop) _ _ _ _
    _ ≤ _ := by
        apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
          ((freeLower_inner_cont (F := fun p => 1 / (2 * η) * (χ p.1 * N (p.1, p.2 + y₀ p.1)))
            (by fun_prop) _ _).intervalIntegrable _ _)
          ((freeLower_inner_cont (F := fun p => w p.1 p.2 * N p)
            (hwc.mul hN) _ _).intervalIntegrable _ _)
        intro u _
        exact hinner u

open Anderson2D.Fourier Anderson2D.PathWarm

/-! ### The grid form and its quadrature -/

private theorem freeLower_cos_freq_neg {L : ℕ} [NeZero L] (j : ZMod L) :
    Real.cos (freq L (-j)) = Real.cos (freq L j) := by
  have h : ∀ j : ZMod L, (ZMod.stdAddChar j : ℂ) = Complex.exp ((freq L j : ℂ) * Complex.I) := by
    intro j
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    simp only [freq]
    push_cast
    ring
  have hre : ∀ j : ZMod L, Real.cos (freq L j) = (ZMod.stdAddChar j : ℂ).re := by
    intro j
    rw [h, Complex.exp_ofReal_mul_I_re]
  rw [hre, hre, AddChar.map_neg_eq_conj, Complex.conj_re]

private theorem freeLower_cos_freq_sign {L : ℕ} [NeZero L] {σ : ZMod L} (hσ : σ = 1 ∨ σ = -1)
    (j : ZMod L) : Real.cos (freq L (σ * j)) = Real.cos (freq L j) := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, freeLower_cos_freq_neg]

private theorem freeLower_sign_sq {L : ℕ} {σ : ZMod L} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> ring

/-- The kernel sum is invariant under the reflections `(a, b) ↦ (σa, τb)`, `σ, τ = ±1`. -/
private theorem freeLower_sum_refl {L : ℕ} [NeZero L] (z : ℂ) {σ τ : ZMod L}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (a b : ZMod L) :
    ∑ k : Site L, phase L k (σ * a, τ * b) * ((dispersion L k : ℂ) - z)⁻¹ =
      ∑ k : Site L, phase L k (a, b) * ((dispersion L k : ℂ) - z)⁻¹ := by
  have hinv : Function.Involutive fun k : Site L => (σ * k.1, τ * k.2) := by
    intro k
    change (σ * (σ * k.1), τ * (τ * k.2)) = k
    rw [← mul_assoc, ← mul_assoc, freeLower_sign_sq hσ, freeLower_sign_sq hτ, one_mul, one_mul]
  refine Fintype.sum_bijective _ hinv.bijective _ _ fun k => ?_
  have hd : dispersion L (σ * k.1, τ * k.2) = dispersion L k := by
    simp only [dispersion, symbol]
    rw [freeLower_cos_freq_sign hσ, freeLower_cos_freq_sign hτ]
  change phase L k (σ * a, τ * b) * ((dispersion L k : ℂ) - z)⁻¹ =
    phase L (σ * k.1, τ * k.2) (a, b) * ((dispersion L (σ * k.1, τ * k.2) : ℂ) - z)⁻¹
  rw [hd]
  have e1 : k.1 * (σ * a) = σ * k.1 * a := by ring
  have e2 : k.2 * (τ * b) = τ * k.2 * b := by ring
  simp only [phase]
  rw [e1, e2]

private theorem freeLower_phase_eq {L : ℕ} [NeZero L] (k : Site L) (d : ℤ × ℤ) :
    phase L k ((d.1 : ZMod L), (d.2 : ZMod L)) = PathGram_E d (freq L k.1, freq L k.2) := by
  have h1 : ∀ (j : ZMod L) (n : ℤ), j * (n : ZMod L) = ((j.val * n : ℤ) : ZMod L) := by
    intro j n
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only [phase, PathGram_E, freq, h1, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private theorem freeLower_E_sub (a b : ℤ × ℤ) (q : ℝ × ℝ) :
    PathGram_E (a - b) q = PathGram_E a q * (starRingEnd ℂ) (PathGram_E b q) := by
  simp only [PathGram_E, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Prod.fst_sub, Prod.snd_sub]
  congr 1
  push_cast
  ring

private theorem freeLower_im_sum2 {k : ℕ} (a : Fin k → Fin k → ℝ) (b : Fin k → Fin k → ℂ) :
    ∑ i, ∑ j, a i j * (b i j).im = (∑ i, ∑ j, (a i j : ℂ) * b i j).im := by
  simp [Complex.im_sum]

private theorem freeLower_w_lip {z : ℂ} (hz : 0 < z.im) (s s' : ℝ) :
    |z.im / ((s - z.re) ^ 2 + z.im ^ 2) - z.im / ((s' - z.re) ^ 2 + z.im ^ 2)| ≤
      |s - s'| / z.im ^ 2 := by
  set η := z.im
  set t := s - z.re
  set t' := s' - z.re
  have hD : 0 < t ^ 2 + η ^ 2 := by positivity
  have hD' : 0 < t' ^ 2 + η ^ 2 := by positivity
  have htt : s - s' = t - t' := by simp only [t, t']; ring
  rw [htt, div_sub_div _ _ hD.ne' hD'.ne', abs_div, abs_of_pos (mul_pos hD hD'),
    div_le_div_iff₀ (mul_pos hD hD') (by positivity)]
  have e : η * (t' ^ 2 + η ^ 2) - (t ^ 2 + η ^ 2) * η = η * (t' - t) * (t' + t) := by ring
  rw [e, abs_mul, abs_mul, abs_of_pos hz, abs_sub_comm t' t]
  have h1 : 2 * |t| * η ≤ t ^ 2 + η ^ 2 := by
    nlinarith [sq_nonneg (|t| - η), sq_abs t]
  have h2 : 2 * |t'| * η ≤ t' ^ 2 + η ^ 2 := by
    nlinarith [sq_nonneg (|t'| - η), sq_abs t']
  have h3 : |t' + t| ≤ |t'| + |t| := abs_add_le _ _
  have hη2 : η ^ 2 ≤ t ^ 2 + η ^ 2 := by nlinarith [sq_nonneg t]
  have hη2' : η ^ 2 ≤ t' ^ 2 + η ^ 2 := by nlinarith [sq_nonneg t']
  have k1 : η ^ 3 * (2 * |t'|) ≤ (t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2) := by
    have := mul_le_mul hη2 h2 (by positivity) (by positivity)
    nlinarith
  have k2 : η ^ 3 * (2 * |t|) ≤ (t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2) := by
    have := mul_le_mul h1 hη2' (by positivity) (by positivity)
    nlinarith
  have hab : 0 ≤ |t - t'| := abs_nonneg _
  calc η * |t - t'| * |t' + t| * η ^ 2 ≤ η * |t - t'| * (|t'| + |t|) * η ^ 2 := by gcongr
    _ = |t - t'| * (η ^ 3 * (2 * |t'|) + η ^ 3 * (2 * |t|)) / 2 := by ring
    _ ≤ |t - t'| * ((t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2) +
        (t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2)) / 2 := by
        gcongr
    _ = |t - t'| * ((t ^ 2 + η ^ 2) * (t' ^ 2 + η ^ 2)) := by ring

/-- The form of `Im G` on the sites `x` is the grid average of the Poisson weight against the
square of the trial function. -/
private theorem freeLower_grid {L : ℕ} [NeZero L] {k : ℕ} (z : ℂ)
    (p : Fin k → Site L) (x : Fin k → ℤ × ℤ) {σ τ : ZMod L} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1)
    (hx : ∀ i j, p i - p j = (σ * ((x i - x j).1 : ZMod L), τ * ((x i - x j).2 : ZMod L)))
    (v : Fin k → ℝ) :
    ∑ i, ∑ j, v i * (freeKernel L z (p i) (p j)).im * v j =
      (gridAvg L fun q => ((PathGram_w z q *
        ‖∑ i, (v i : ℂ) * PathGram_E (x i) q‖ ^ 2 : ℝ) : ℂ)).re := by
  set q : Site L → ℝ × ℝ := fun k => (freq L k.1, freq L k.2) with hq
  set F : Site L → ℂ := fun k => ∑ i, (v i : ℂ) * PathGram_E (x i) (q k) with hF
  have key : ∀ c : Site L → ℂ, ∑ i, ∑ j, (v i : ℂ) * (v j : ℂ) *
      ∑ k, c k * PathGram_E (x i - x j) (q k) = ∑ k, c k * ((‖F k‖ ^ 2 : ℝ) : ℂ) := by
    intro c
    have h1 : ∀ k, ((‖F k‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (F k) * F k := by
      intro k
      rw [mul_comm, Complex.mul_conj']
      push_cast
      ring
    simp only [h1]
    simp only [hF, map_sum, map_mul, Complex.conj_ofReal, freeLower_E_sub, Finset.mul_sum,
      Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hcL : ((L : ℂ) ^ 2)⁻¹ = (((L : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; ring
  have hG : ∀ i j, freeKernel L z (p i) (p j) = ((L : ℂ) ^ 2)⁻¹ *
      ∑ k, ((dispersion L k : ℂ) - z)⁻¹ * PathGram_E (x i - x j) (q k) := by
    intro i j
    change ((L : ℂ) ^ 2)⁻¹ * ∑ k, phase L k (p i - p j) * ((dispersion L k : ℂ) - z)⁻¹ = _
    rw [hx, freeLower_sum_refl z hσ hτ]
    simp only [freeLower_phase_eq, hq]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hsum : ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * freeKernel L z (p i) (p j) =
      ((L : ℂ) ^ 2)⁻¹ * ∑ k, ((dispersion L k : ℂ) - z)⁻¹ * ((‖F k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← key]
    simp only [hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have him : ∀ k, (((dispersion L k : ℂ) - z)⁻¹ * ((‖F k‖ ^ 2 : ℝ) : ℂ)).im =
      PathGram_w z (q k) * ‖F k‖ ^ 2 := by
    intro k
    rw [Complex.im_mul_ofReal, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      PathGram_w, hq, dispersion]
    ring
  calc ∑ i, ∑ j, v i * (freeKernel L z (p i) (p j)).im * v j
      = ∑ i, ∑ j, (v i * v j) * (freeKernel L z (p i) (p j)).im := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        rw [freeLower_im_sum2, hsum, hcL, Complex.im_ofReal_mul, Complex.im_sum, gridAvg, hcL,
          Complex.re_ofReal_mul, Complex.re_sum]
        simp only [him, Complex.ofReal_re]
        rfl

/-- The quadrature error of the whole form: at most
`(2π/L)(4/η² + 2R/η)(Σ|v_i|)²` for sites with `|x₁| + |x₂| ≤ R`. -/
private theorem freeLower_quad {L : ℕ} [NeZero L] {k : ℕ} {z : ℂ} (hz : 0 < z.im)
    (x : Fin k → ℤ × ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i, |((x i).1 : ℝ)| + |((x i).2 : ℝ)| ≤ R) (v : Fin k → ℝ) :
    ‖gridAvg L (fun q => ((PathGram_w z q *
        ‖∑ i, (v i : ℂ) * PathGram_E (x i) q‖ ^ 2 : ℝ) : ℂ)) -
      torusAvg (fun q => ((PathGram_w z q *
        ‖∑ i, (v i : ℂ) * PathGram_E (x i) q‖ ^ 2 : ℝ) : ℂ))‖ ≤
      2 * π / L * ((4 / z.im ^ 2 + 2 * R / z.im) * (∑ i, |v i|) ^ 2) := by
  set η := z.im
  set S : ℝ := ∑ i, |v i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  set F : ℝ × ℝ → ℂ := fun q => ∑ i, (v i : ℂ) * PathGram_E (x i) q with hF
  set K : ℝ := (4 / η ^ 2 + 2 * R / η) * S ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hE : ∀ d q, ‖PathGram_E d q‖ = 1 := by
    intro d q
    simp only [PathGram_E]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hFb : ∀ q, ‖F q‖ ≤ S := fun q => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, hE, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hw : ∀ q, 0 ≤ PathGram_w z q ∧ PathGram_w z q ≤ 1 / η := by
    intro q
    unfold PathGram_w
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) hz]
      nlinarith [sq_nonneg (symbol q - z.re)]
  have hlip : LipschitzWith K.toNNReal
      (fun q => ((PathGram_w z q * ‖F q‖ ^ 2 : ℝ) : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro p p'
    rw [Real.coe_toNNReal _ hK0, dist_eq_norm]
    have hd1 : |p.1 - p'.1| ≤ dist p p' := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2 - p'.2| ≤ dist p p' := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hdist0 : 0 ≤ dist p p' := dist_nonneg
    have hEd : ∀ i, ‖PathGram_E (x i) p - PathGram_E (x i) p'‖ ≤ R * dist p p' := by
      intro i
      set d := x i with hd
      have hsplit : PathGram_E d p - PathGram_E d p' = PathGram_E d p' *
          (Complex.exp (Complex.I * (((p.1 - p'.1) * d.1 + (p.2 - p'.2) * d.2 : ℝ) : ℂ)) - 1) := by
        simp only [PathGram_E]
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hsplit, norm_mul, hE, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ dist p p' * |(d.1 : ℝ)| + dist p p' * |(d.2 : ℝ)| := by gcongr
        _ = (|(d.1 : ℝ)| + |(d.2 : ℝ)|) * dist p p' := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hx i) hdist0
    have hFd : ‖F p - F p'‖ ≤ S * (R * dist p p') := by
      simp only [hF]
      rw [← Finset.sum_sub_distrib, hS, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hEd i) (abs_nonneg _)
    have hwd : |PathGram_w z p - PathGram_w z p'| ≤ 4 * dist p p' / η ^ 2 := by
      refine (freeLower_w_lip hz _ _).trans ?_
      gcongr
      have : symbol p - symbol p' = 2 * (Real.cos p.1 - Real.cos p'.1) +
          2 * (Real.cos p.2 - Real.cos p'.2) := by simp only [symbol]; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      have := Real.abs_cos_sub_cos_le p.1 p'.1
      have := Real.abs_cos_sub_cos_le p.2 p'.2
      linarith
    have hsq : |‖F p‖ ^ 2 - ‖F p'‖ ^ 2| ≤ S * (R * dist p p') * (S + S) := by
      have e : ‖F p‖ ^ 2 - ‖F p'‖ ^ 2 = (‖F p‖ - ‖F p'‖) * (‖F p‖ + ‖F p'‖) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖F p‖ + ‖F p'‖)]
      exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans hFd) (add_le_add (hFb p) (hFb p'))
        (by positivity) (by positivity)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsplit : PathGram_w z p * ‖F p‖ ^ 2 - PathGram_w z p' * ‖F p'‖ ^ 2 =
        (PathGram_w z p - PathGram_w z p') * ‖F p‖ ^ 2 +
          PathGram_w z p' * (‖F p‖ ^ 2 - ‖F p'‖ ^ 2) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hw p').1, abs_of_nonneg (sq_nonneg ‖F p‖)]
    calc _ ≤ 4 * dist p p' / η ^ 2 * S ^ 2 + 1 / η * (S * (R * dist p p') * (S + S)) := by
          gcongr
          exacts [hFb p, (hw p').2]
      _ = K * dist p p' := by rw [hK]; field_simp; ring
  have := gridAvg_sub_torusAvg_le (L := L) _ _ hlip
  rwa [Real.coe_toNNReal _ hK0] at this

private theorem freeLower_torus_re (f : ℝ × ℝ → ℝ) :
    (torusAvg fun q => (f q : ℂ)).re =
      (4 * π ^ 2)⁻¹ * ∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂) := by
  simp only [torusAvg, intervalIntegral.integral_ofReal]
  rw [show ((2 * π : ℂ) ^ 2)⁻¹ = (((4 * π ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.ofReal_re]

private theorem freeLower_E_per (d : ℤ × ℤ) : PathGram_Per (PathGram_E d) := fun p => by
  have key : ∀ (x : ℂ) (n : ℤ), Complex.exp (x + n * (2 * π * Complex.I)) = Complex.exp x := by
    intro x n
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  constructor
  · simp only [PathGram_E, Prod.fst_add, Prod.snd_add, add_zero]
    rw [← key (Complex.I * ((p.1 * d.1 + p.2 * d.2 : ℝ) : ℂ)) d.1]
    congr 1
    push_cast
    ring
  · simp only [PathGram_E, Prod.fst_add, Prod.snd_add, add_zero]
    rw [← key (Complex.I * ((p.1 * d.1 + p.2 * d.2 : ℝ) : ℂ)) d.2]
    congr 1
    push_cast
    ring

/-- The torus form in the coordinates `(u, y)`: the integral of the Poisson weight against the
trial function `freeLower_wave`. -/
private theorem freeLower_torus {k : ℕ} {z : ℂ} (hz : 0 < z.im) (x : Fin k → ℤ × ℤ)
    {a b : Fin k → ℤ} (ha : ∀ i, (x i).1 + (x i).2 = a i) (hb : ∀ i, (x i).1 - (x i).2 = b i)
    (v : Fin k → ℝ) :
    (torusAvg fun q => ((PathGram_w z q *
        ‖∑ i, (v i : ℂ) * PathGram_E (x i) q‖ ^ 2 : ℝ) : ℂ)).re =
      (4 * π ^ 2)⁻¹ * ∫ u in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        PathGram_w z (u + y, u - y) * ‖freeLower_wave a b v u y‖ ^ 2 := by
  rw [freeLower_torus_re]
  have hsymb : Continuous symbol := by unfold symbol; fun_prop
  have hwc : Continuous (PathGram_w z) := by
    unfold PathGram_w
    exact Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity
  have hEc : ∀ d, Continuous (PathGram_E d) := fun d => by unfold PathGram_E; fun_prop
  rw [← freeLower_cover (f := fun q => PathGram_w z q *
    ‖∑ i, (v i : ℂ) * PathGram_E (x i) q‖ ^ 2) (by fun_prop) fun p => ?_]
  · congr 3
    funext u
    congr 1
    funext y
    congr 3
    simp only [freeLower_wave, PathGram_E]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 3
    rw [← ha, ← hb]
    push_cast
    ring
  · constructor
    · simp only [(freeLower_E_per _ p).1, PathGram_w, symbol, Prod.fst_add, Prod.snd_add, add_zero,
        Real.cos_add_two_pi]
    · simp only [(freeLower_E_per _ p).2, PathGram_w, symbol, Prod.fst_add, Prod.snd_add, add_zero,
        Real.cos_add_two_pi]

/-! ### Assembly -/

/-- The lower bound of the torus form at fixed smallness: for each `δ > 0` there is `g₀ > 0` such
that `∫∫ w‖wave‖² ≥ (π/8)‖v‖²` on a subspace of codimension at most `δk`, whenever the slope `Λ`
and the size `r` of `z` satisfy `r ≤ g₀`, `Λr ≤ g₀`. -/
private theorem freeLower_core {δ : ℝ} (hδ : 0 < δ) : ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (Λ r : ℝ), r ≤ 1 → r ≤ g₀ → Λ * r ≤ g₀ → 0 ≤ Λ →
    ∀ z : ℂ, 0 < z.im → |z.re| ≤ 4 * r → z.im ≤ r →
    ∀ (k : ℕ) (a b : Fin k → ℤ), Function.Injective a →
      (∀ i j, |((b i - b j : ℤ) : ℝ)| ≤ Λ * |((a i - a j : ℤ) : ℝ)|) →
      ∃ W : Submodule ℝ (Fin k → ℝ), (1 - δ) * k ≤ (Module.finrank ℝ W : ℝ) ∧
        ∀ v ∈ W, π / 8 * ∑ i, v i ^ 2 ≤ ∫ u in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
          PathGram_w z (u + y, u - y) * ‖freeLower_wave a b v u y‖ ^ 2 := by
  set ε : ℝ := min δ 1 / 4 with hε
  have hε0 : 0 < ε := by have : 0 < min δ 1 := lt_min hδ one_pos; positivity
  have hε1 : ε ≤ 1 / 2 := by have := min_le_right δ 1; linarith
  have hεδ : 4 * ε ≤ δ := by have := min_le_left δ 1; linarith
  obtain ⟨X, χ, χ1, χ2, h, h1, h2, h3, hX, ⟨dχ, dχ1, cχ2⟩, ⟨dh, dh1, dh2, ch3⟩, ⟨pχ, pχ1⟩,
    ⟨ph, ph1, ph2⟩, b01, bχ, bh, hc, hloss⟩ := freeLower_cut hε0 hε1
  have hZ0 : 0 ≤ freeLower_Z := tsum_nonneg fun m => by positivity
  set δ₁ : ℝ := 1 / (4 * (freeLower_Z + 1)) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδZ : δ₁ * freeLower_Z ≤ 1 / 4 := by
    rw [hδ₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hX0 : 0 < X := by linarith
  set g₀ : ℝ := min (1 / (260 * X ^ 5)) (δ₁ ^ 6 / (64 * X) ^ 5 / (3 * X)) with hg₀
  have hg1 : 130 * X ^ 5 * g₀ ≤ 1 / 2 := by
    calc 130 * X ^ 5 * g₀ ≤ 130 * X ^ 5 * (1 / (260 * X ^ 5)) := by
          gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp; norm_num
  have hg2 : 3 * X * g₀ ≤ δ₁ ^ 6 / (64 * X) ^ 5 := by
    calc 3 * X * g₀ ≤ 3 * X * (δ₁ ^ 6 / (64 * X) ^ 5 / (3 * X)) := by
          gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  refine ⟨g₀, lt_min (by positivity) (by positivity), ?_⟩
  intro Λ r hr1 hrg hΛr hΛ z hz hzr hzi k a b ha hslope
  have cχ : Continuous χ := continuous_iff_continuousAt.mpr fun u => (dχ u).continuousAt
  have chh : Continuous h := continuous_iff_continuousAt.mpr fun u => (dh u).continuousAt
  have hr0 : 0 < r := hz.trans_le hzi
  have hg0 : 0 < g₀ := hr0.trans_le hrg
  obtain ⟨W, hW, hWf⟩ := freeLower_star (τ := 2 * ε) cχ (fun u => (b01 u).2)
    (hloss.trans_eq (by ring)) ha b
  refine ⟨W, le_trans ?_ hW, fun v hv => ?_⟩
  · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  set t : ℝ := z.re / 4 with ht
  have htr : |t| ≤ r := by
    rw [ht, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hX5 : X ≤ X ^ 5 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 5 := pow_le_pow_right₀ hX (by norm_num)
  have htX : |t| * X ≤ 1 / 2 := by
    calc |t| * X ≤ g₀ * X ^ 5 := by gcongr; exact htr.trans hrg
      _ ≤ 130 * X ^ 5 * g₀ := by nlinarith [mul_pos hg0 (pow_pos hX0 5)]
      _ ≤ 1 / 2 := hg1
  have hsum0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key := freeLower_curves (V := π / 2 * ∑ i, v i ^ 2) hz (hzi.trans hr1)
    (N := fun p => ‖freeLower_wave a b v p.1 p.2‖ ^ 2) cχ chh
    ((freeLower_wave_cont a b v).norm.pow 2) (fun p => by positivity) (fun u y => ?_) b01 hc
    (fun u => ?_) (fun s hs => ?_)
  · calc _ = π / 2 * ∑ i, v i ^ 2 / 4 := by rw [← Finset.sum_div]; ring
      _ = (π / 2 * ∑ i, v i ^ 2) / 4 := by rw [← Finset.sum_div]; ring
      _ ≤ _ := key
  · have : freeLower_wave a b v u (y + 2 * π) = freeLower_wave a b v u y := by
      unfold freeLower_wave
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Complex.I * ((a i * u + b i * (y + 2 * π) : ℝ) : ℂ) =
          Complex.I * ((a i * u + b i * y : ℝ) : ℂ) + b i * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [this]
  · rw [abs_mul]
    calc |t| * |h u| ≤ |t| * X := by gcongr; exact (bh u).1
      _ ≤ 1 := by linarith
  · obtain ⟨ζ1, ζ2, ζ3, dζ, dζ1, dζ2, cζ3, pζ1, pζ2, bζ, bζ'⟩ :=
      freeLower_branch (s := s) hX dh dh1 dh2 ch3 ph ph1 ph2 bh htX
    have hsr : |s| ≤ r := hs.trans (by linarith)
    have hcmp := freeLower_compare (b := b) (A := 3 * X * g₀) hX dχ dχ1 cχ2 dζ dζ1 dζ2 cζ3
      (by simpa using pχ 0) (by simpa using pχ1 0)
      (by have := ph 0; rw [zero_add] at this; rw [this]) pζ1 pζ2
      (fun u => abs_le.mpr ⟨by linarith [(b01 u).1], (b01 u).2⟩) (fun u => (bχ u).1)
      (fun u => (bχ u).2) (fun u => (bζ' u).1) (fun u => (bζ' u).2.1) (fun u => (bζ' u).2.2)
      ha (fun i j => ?_) (fun i j u => ?_) hδ₁0 hg2 v
    · have h4 := hWf v hv
      have h5 := (abs_le.mp hcmp).1
      have h6 : 2 * π * (δ₁ * freeLower_Z) * ∑ i, v i ^ 2 ≤ π / 2 * ∑ i, v i ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hsum0
        nlinarith [Real.pi_pos]
      linarith
    · calc _ ≤ Λ * |((a i - a j : ℤ) : ℝ)| * (130 * X ^ 5 * r) := by
            gcongr; exact hslope i j
        _ = 130 * X ^ 5 * (Λ * r) * |((a i - a j : ℤ) : ℝ)| := by ring
        _ ≤ 130 * X ^ 5 * g₀ * |((a i - a j : ℤ) : ℝ)| := by gcongr
        _ ≤ 1 / 2 * |((a i - a j : ℤ) : ℝ)| := by gcongr
        _ = _ := by ring
    · rw [abs_mul]
      have h7 : |s - Real.arcsin (t * h u)| ≤ 3 * X * r := by
        refine (bζ u).trans ?_
        calc |s| + 2 * X * |t| ≤ X * r + 2 * X * r := by
              gcongr
              nlinarith
          _ = _ := by ring
      calc _ ≤ Λ * |((a i - a j : ℤ) : ℝ)| * (3 * X * r) := by
            gcongr; exact hslope i j
        _ = 3 * X * (Λ * r) * |((a i - a j : ℤ) : ℝ)| := by ring
        _ ≤ 3 * X * g₀ * |((a i - a j : ℤ) : ℝ)| := by gcongr

/-- The quadrature error on the torus of side `L ≥ 𝔪^{32}` is at most `1/(64π)`. -/
private theorem freeLower_err {𝔪 η L K : ℝ} (h𝔪 : 8000 ≤ 𝔪) (hη : 1 / 𝔪 ^ 2 ≤ η)
    (hL : 𝔪 ^ 32 ≤ L) (hK0 : 0 ≤ K) (hK : K ≤ 𝔪) :
    2 * π / L * ((4 / η ^ 2 + 2 * 𝔪 ^ 3 / η) * K) ≤ 1 / (64 * π) := by
  have h1 : 1 ≤ 𝔪 := by linarith
  have h0 : 0 < 𝔪 := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hi : 1 / η ≤ 𝔪 ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hη ⊢
    linarith
  have hi0 : 0 ≤ 1 / η := by positivity
  have h2 : 4 / η ^ 2 + 2 * 𝔪 ^ 3 / η ≤ 6 * 𝔪 ^ 5 := by
    have e : 4 / η ^ 2 + 2 * 𝔪 ^ 3 / η = 4 * (1 / η) ^ 2 + 2 * 𝔪 ^ 3 * (1 / η) := by ring
    have h45 : 𝔪 ^ 4 ≤ 𝔪 ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    rw [e]
    calc _ ≤ 4 * (𝔪 ^ 2) ^ 2 + 2 * 𝔪 ^ 3 * 𝔪 ^ 2 := by gcongr
      _ = 4 * 𝔪 ^ 4 + 2 * 𝔪 ^ 5 := by ring
      _ ≤ _ := by linarith
  have h7 : 𝔪 ^ 7 ≤ 𝔪 ^ 32 := pow_le_pow_right₀ h1 (by norm_num)
  have hπ := Real.pi_pos
  have hπ2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  calc _ ≤ 2 * π / 𝔪 ^ 7 * (6 * 𝔪 ^ 5 * 𝔪) := by
        gcongr
        exact h7.trans hL
    _ = 12 * π / 𝔪 := by field_simp; ring
    _ ≤ 1 / (64 * π) := by
        rw [div_le_div_iff₀ h0 (by positivity)]
        nlinarith

/-- The lower bound along the free level curves: a sequence of sites in characteristic coordinates
with slope at most `𝔟^{.0002}` has, for `|Re z| ≤ 4𝔟^{−.003}`, a real subspace of codimension at
most `δk` on which `Im G_*` is at least a fixed constant. -/
theorem gram_of_slope : ∃ c : ℝ, 0 < c ∧ ∀ Ab δ : ℝ, 1 ≤ Ab → 0 < δ → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) →
    ∀ z : ℂ, |z.re| ≤ 4 * 𝔟 ^ (-(0.003 : ℝ)) → 1 / 𝔪 ^ 2 ≤ z.im → z.im ≤ 𝔟 ^ (-(0.003 : ℝ)) →
    ∀ (kk : ℕ) (a b : Fin kk → ℤ) (root : ℤ × ℤ) (σ τ : ℤ), (kk : ℝ) ≤ 𝔪 →
      (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → StrictMono a → Monotone b →
      (∀ i, Even (a i - b i)) → (∀ i, |(a i : ℝ)| ≤ 𝔪 ^ 3 ∧ |(b i : ℝ)| ≤ 𝔪 ^ 3) →
      (∀ i j, i < j → ((b j - b i : ℤ) : ℝ) ≤ 𝔟 ^ (0.0002 : ℝ) * ((a j - a i : ℤ) : ℝ)) →
      PathWarm.PathSubspace (freeKernel l z) (fun i => abSite l root σ τ (a i, b i))
        ((1 - δ) * kk) c := by
  have hπ := Real.pi_pos
  refine ⟨1 / (64 * π), by positivity, fun Ab δ hAb hδ => ?_⟩
  obtain ⟨g₀, hg₀, hcore⟩ := freeLower_core hδ
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.0028)).eventually_le_const hg₀)
  refine ⟨max 8000 ((max B 1) ^ Ab + 1), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 l _ _ hl z hre hlo hhi kk a b root σ τ hkk hσ hτ ha hb hpar hsize hslope
  have h𝔪1 : 8000 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪2 : (max B 1) ^ Ab + 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔟B : max B 1 ≤ 𝔟 := by
    by_contra hlt
    push Not at hlt
    have := Real.rpow_le_rpow h𝔟.le hlt.le (by linarith : 0 ≤ Ab)
    linarith
  have h𝔟1 : 1 ≤ 𝔟 := (le_max_right _ _).trans h𝔟B
  have hg := hB 𝔟 ((le_max_left _ _).trans h𝔟B)
  set r : ℝ := 𝔟 ^ (-(0.003 : ℝ)) with hr
  set Λ : ℝ := 𝔟 ^ (0.0002 : ℝ) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hz : 0 < z.im := lt_of_lt_of_le (by have : 0 < 𝔪 := by linarith
                                           positivity) hlo
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num)
  have hrg : r ≤ g₀ := le_trans (Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)) hg
  have hΛr : Λ * r ≤ g₀ := by
    rw [hΛ, hr, ← Real.rpow_add h𝔟]
    norm_num at hg ⊢
    exact hg
  have hslope' : ∀ i j, |((b i - b j : ℤ) : ℝ)| ≤ Λ * |((a i - a j : ℤ) : ℝ)| := by
    have hlt : ∀ i j, i < j → |((b j - b i : ℤ) : ℝ)| ≤ Λ * |((a j - a i : ℤ) : ℝ)| := by
      intro i j hij
      have h1 : (0 : ℝ) ≤ ((b j - b i : ℤ) : ℝ) := by
        exact_mod_cast sub_nonneg.mpr (hb hij.le)
      have h2 : (0 : ℝ) ≤ ((a j - a i : ℤ) : ℝ) := by
        exact_mod_cast sub_nonneg.mpr (ha hij).le
      rw [abs_of_nonneg h1, abs_of_nonneg h2]
      exact hslope i j hij
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have := hlt i j h
      rw [← abs_neg, ← abs_neg ((a i - a j : ℤ) : ℝ)]
      push_cast at this ⊢
      simpa only [neg_sub] using this
    · subst h; simp
    · exact hlt j i h
  obtain ⟨W, hW, hWf⟩ := hcore Λ r hr1 hrg hΛr hΛ0 z hz hre hhi kk a b ha.injective hslope'
  refine ⟨W, hW, fun v hv => ?_⟩
  -- the half sums
  set x : Fin kk → ℤ × ℤ := fun i => ((a i + b i) / 2, (a i - b i) / 2) with hx
  have hxa : ∀ i, (x i).1 + (x i).2 = a i := fun i => by
    obtain ⟨n, hn⟩ := hpar i
    simp only [hx]
    omega
  have hxb : ∀ i, (x i).1 - (x i).2 = b i := fun i => by
    obtain ⟨n, hn⟩ := hpar i
    simp only [hx]
    omega
  have hσ' : ((σ : ℤ) : ZMod l) = 1 ∨ ((σ : ℤ) : ZMod l) = -1 := by
    rcases hσ with h | h <;> simp [h]
  have hτ' : ((τ : ℤ) : ZMod l) = 1 ∨ ((τ : ℤ) : ZMod l) = -1 := by
    rcases hτ with h | h <;> simp [h]
  rw [freeLower_grid z (fun i => abSite l root σ τ (a i, b i)) x hσ' hτ' (fun i j => by
    simp only [abSite, toSite, hx, Prod.mk_sub_mk]
    push_cast
    congr 1 <;> ring) v]
  have hxR : ∀ i, |((x i).1 : ℝ)| + |((x i).2 : ℝ)| ≤ 𝔪 ^ 3 := by
    intro i
    have e1 : ((x i).1 : ℝ) + (x i).2 = a i := by exact_mod_cast hxa i
    have e2 : ((x i).1 : ℝ) - (x i).2 = b i := by exact_mod_cast hxb i
    have h1 := abs_le.mp (hsize i).1
    have h2 := abs_le.mp (hsize i).2
    rcases abs_cases ((x i).1 : ℝ) with h3 | h3 <;> rcases abs_cases ((x i).2 : ℝ) with h4 | h4 <;>
      linarith [h3.1, h4.1, h1.1, h1.2, h2.1, h2.2]
  have hq := freeLower_quad (L := l) hz x (by positivity) hxR v
  have hre1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hq)).1
  rw [Complex.sub_re, freeLower_torus hz x hxa hxb v] at hre1
  have hS : (∑ i, |v i|) ^ 2 ≤ kk * ∑ i, v i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
    simpa using this
  set V := ∑ i, v i ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have herr := freeLower_err h𝔪1 hlo hl (Nat.cast_nonneg kk) hkk
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h5 : 2 * π / l * ((4 / z.im ^ 2 + 2 * 𝔪 ^ 3 / z.im) * (∑ i, |v i|) ^ 2) ≤
      1 / (64 * π) * V := by
    calc _ ≤ 2 * π / l * ((4 / z.im ^ 2 + 2 * 𝔪 ^ 3 / z.im) * (kk * V)) := by gcongr
      _ = 2 * π / l * ((4 / z.im ^ 2 + 2 * 𝔪 ^ 3 / z.im) * kk) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right herr hV0
  have h6 := mul_le_mul_of_nonneg_left (hWf v hv) (by positivity : (0 : ℝ) ≤ (4 * π ^ 2)⁻¹)
  have h7 : (4 * π ^ 2)⁻¹ * (π / 8 * V) = 2 * (1 / (64 * π) * V) := by field_simp; ring
  linarith

end Anderson2D.Stage
