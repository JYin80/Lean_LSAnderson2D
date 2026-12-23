module

public import Anderson2D.Transmission.Resonant.WaveChart
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The wave packet along a diagonal, §37.5.3

A bounded solution of the free equation on the plane, concentrated in a tube of width `ρr` about
the diagonal of direction `(1, σ)`, with exponentially small mass outside the tube and flux at
least `c√r` through every vertical line.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

/-- The rectangle `|Re s − a| < h`, `|Im s| < v` about the base point of the chart of §37.5.3
[step:W3]. -/
def wavePacket_strip (a h v : ℝ) : Set ℂ := {s : ℂ | |s.re - a| < h ∧ |s.im| < v}

/-- The integrand of (37.16) [eq:W1] at a complex point `z`:
`e^{−r(z − s₀)²} e^{i(n K(z) + l z)}`, for a chart `K` of §37.5.3 [step:W3]. -/
def wavePacket_phase (r s₀ : ℝ) (K : ℂ → ℂ) (n l : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (-(r : ℂ) * (z - s₀) ^ 2 + Complex.I * ((n : ℂ) * K z + (l : ℂ) * z))

/-- The wave packet (37.16) [eq:W1] of §37.5.3 [step:W3]:
`w(n, l) = (√r / 2π) ∫_{s₀−h}^{s₀+h} e^{−r(s − s₀)²} e^{i(n K(s) + l s)} ds`. -/
def wavePacket_fun (r s₀ h : ℝ) (K : ℂ → ℂ) (x : Plane) : ℂ :=
  ((√r / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (s₀ - h)..(s₀ + h), wavePacket_phase r s₀ K x.1 x.2 t

private theorem wavePacket_strip_isOpen (a h v : ℝ) : IsOpen (wavePacket_strip a h v) :=
  IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)

private theorem wavePacket_strip_convex (a h v : ℝ) : Convex ℝ (wavePacket_strip a h v) := by
  have : wavePacket_strip a h v =
      (Complex.reLm ⁻¹' Set.Ioo (a - h) (a + h)) ∩ (Complex.imLm ⁻¹' Set.Ioo (-v) v) := by
    ext s
    simp only [wavePacket_strip, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Complex.reLm_coe, Complex.imLm_coe, Set.mem_Ioo, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

private theorem wavePacket_deriv_lip {K : ℂ → ℂ} {S : Set ℂ} {C : ℝ} (hS : IsOpen S)
    (hSc : Convex ℝ S) (hK : DifferentiableOn ℂ K S)
    (hK2 : ∀ s ∈ S, ‖deriv (deriv K) s‖ ≤ C) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ S) (h₂ : z₂ ∈ S) :
    ‖deriv K z₁ - deriv K z₂‖ ≤ C * ‖z₁ - z₂‖ := by
  have hd := hK.deriv hS
  exact hSc.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt (hS.mem_nhds hx)) hK2 h₂ h₁

/-- Second-order control of the chart of §37.5.3 [step:W3] near the real interval:
`|Im K(t + iy) + σy| ≤ C|y|(|t − s₀| + |y|)`. -/
private theorem wavePacket_taylor {K : ℂ → ℂ} {s₀ h v₀ C σ : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hK2 : ∀ s ∈ wavePacket_strip s₀ (h + v₀) v₀, ‖deriv (deriv K) s‖ ≤ C)
    (hK1 : deriv K s₀ = -σ) (hKr : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0)
    {t y : ℝ} (ht : |t - s₀| ≤ h) (hy : |y| < v₀) :
    |(K (t + y * Complex.I)).im + σ * y| ≤ C * |y| * (|t - s₀| + |y|) := by
  set S := wavePacket_strip s₀ (h + v₀) v₀ with hSdef
  have hS : IsOpen S := wavePacket_strip_isOpen _ _ _
  have hSc : Convex ℝ S := wavePacket_strip_convex _ _ _
  have hv₀ : 0 < v₀ := lt_of_le_of_lt (abs_nonneg _) hy
  have tS : (t : ℂ) ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_im, abs_zero]; exact hv₀
  have s0S : (s₀ : ℂ) ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [Complex.ofReal_re, sub_self, abs_zero]; linarith [abs_nonneg (t - s₀)]
    · simp only [Complex.ofReal_im, abs_zero]; exact hv₀
  have hball : ∀ p ∈ Metric.closedBall (t : ℂ) |y|, p ∈ S := by
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    have h1 := Complex.abs_re_le_norm (p - t)
    have h2 := Complex.abs_im_le_norm (p - t)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at h1 h2
    refine ⟨?_, ?_⟩
    · have := abs_sub_le p.re t s₀
      linarith
    · linarith
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hK2 _ tS)
  set G : ℂ → ℂ := fun p => K p - p * deriv K t with hG
  have hGd : ∀ p ∈ S, HasDerivAt G (deriv K p - deriv K t) p := by
    intro p hp
    have h1 := (hK.differentiableAt (hS.mem_nhds hp)).hasDerivAt
    have h2 := (hasDerivAt_id p).mul_const (deriv K t)
    have h3 := h1.sub h2
    rw [one_mul] at h3
    exact h3
  have hz : (t : ℂ) + y * Complex.I ∈ Metric.closedBall (t : ℂ) |y| := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hmv := (convex_closedBall (t : ℂ) |y|).norm_image_sub_le_of_norm_deriv_le
    (f := G) (C := C * |y|)
    (fun p hp => (hGd p (hball p hp)).differentiableAt)
    (fun p hp => by
      rw [(hGd p (hball p hp)).deriv]
      refine (wavePacket_deriv_lip hS hSc hK hK2 (hball p hp) tS).trans ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hp
      exact mul_le_mul_of_nonneg_left hp hC)
    (Metric.mem_closedBall_self (abs_nonneg y)) hz
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at hmv
  have hd1 := wavePacket_deriv_lip hS hSc hK hK2 tS s0S
  rw [hK1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd1
  have hKt := hKr t ht
  set E := G ((t : ℂ) + y * Complex.I) - G t with hE
  have hIm : (K ((t : ℂ) + y * Complex.I)).im + σ * y =
      y * (deriv K t - (-σ : ℂ)).re + E.im := by
    simp only [hE, hG, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.neg_re, hKt]
    ring
  rw [hIm]
  have hre := Complex.abs_re_le_norm (deriv K t - (-σ : ℂ))
  have hEim := Complex.abs_im_le_norm E
  calc |y * (deriv K t - (-σ : ℂ)).re + E.im|
      ≤ |y| * ‖deriv K t - (-σ : ℂ)‖ + ‖E‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        gcongr
    _ ≤ |y| * (C * |t - s₀|) + C * |y| * |y| := by
        gcongr
    _ = C * |y| * (|t - s₀| + |y|) := by ring

private theorem wavePacket_phase_norm (r s₀ : ℝ) (K : ℂ → ℂ) (n l : ℤ) (t y : ℝ) :
    ‖wavePacket_phase r s₀ K n l (t + y * Complex.I)‖ =
      Real.exp (-r * ((t - s₀) ^ 2 - y ^ 2) - n * (K (t + y * Complex.I)).im - l * y) := by
  rw [wavePacket_phase, Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    pow_two, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im, Complex.add_im, Complex.mul_im, Complex.neg_im]
  ring

private theorem wavePacket_phase_le {K : ℂ → ℂ} {s₀ h v₀ C σ r : ℝ} {n l : ℤ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hK2 : ∀ s ∈ wavePacket_strip s₀ (h + v₀) v₀, ‖deriv (deriv K) s‖ ≤ C)
    (hK1 : deriv K s₀ = -σ) (hKr : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0)
    (hr : 0 ≤ r) (hn : |(n : ℝ)| ≤ 2 * r) {t y : ℝ} (ht : |t - s₀| ≤ h) (hy : |y| < v₀)
    (hsign : 0 ≤ y * ((l : ℝ) - σ * n)) :
    ‖wavePacket_phase r s₀ K n l (t + y * Complex.I)‖ ≤
      Real.exp (-r * (t - s₀) ^ 2 + r * y ^ 2 + 2 * r * C * |y| * (|t - s₀| + |y|) -
        |y| * |(l : ℝ) - σ * n|) := by
  rw [wavePacket_phase_norm]
  apply Real.exp_le_exp.2
  have hT := wavePacket_taylor hK hK2 hK1 hKr ht hy
  set E := (K (t + y * Complex.I)).im + σ * y with hE
  have hC : 0 ≤ C * |y| * (|t - s₀| + |y|) := le_trans (abs_nonneg _) hT
  have hyx : y * ((l : ℝ) - σ * n) = |y| * |(l : ℝ) - σ * n| := by
    rw [← abs_mul, abs_of_nonneg hsign]
  have hnE : -(n * E) ≤ 2 * r * (C * |y| * (|t - s₀| + |y|)) := by
    have h1 : -(n * E) ≤ |(n : ℝ)| * |E| := by
      rw [← abs_mul]; exact neg_le_abs _
    exact h1.trans (mul_le_mul hn hT (abs_nonneg _) (by linarith))
  have : -r * ((t - s₀) ^ 2 - y ^ 2) - n * (K (t + y * Complex.I)).im - l * y =
      -r * (t - s₀) ^ 2 + r * y ^ 2 - n * E - y * ((l : ℝ) - σ * n) := by
    rw [hE]; ring
  rw [this, hyx]
  nlinarith

private theorem wavePacket_phase_diff {K : ℂ → ℂ} {S : Set ℂ} (hK : DifferentiableOn ℂ K S)
    (r s₀ : ℝ) (n l : ℤ) : DifferentiableOn ℂ (wavePacket_phase r s₀ K n l) S := by
  unfold wavePacket_phase
  apply DifferentiableOn.cexp
  fun_prop

/-- The vertical contour shift of §37.5.3 [step:W3]: Cauchy's theorem on the rectangle with base
`[s₀ − h₁, s₀ + h₁]` and height `y₀`. -/
private theorem wavePacket_contour {K : ℂ → ℂ} {s₀ h v₀ h₁ y₀ r : ℝ} {n l : ℤ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀)) (hh₁ : 0 ≤ h₁)
    (hh₁h : h₁ ≤ h) (hy₀ : |y₀| < v₀) :
    (∫ t in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K n l t) =
      (∫ t in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K n l (t + y₀ * Complex.I)) -
        Complex.I • (∫ y in (0 : ℝ)..y₀,
          wavePacket_phase r s₀ K n l ((s₀ + h₁ : ℝ) + y * Complex.I)) +
        Complex.I • (∫ y in (0 : ℝ)..y₀,
          wavePacket_phase r s₀ K n l ((s₀ - h₁ : ℝ) + y * Complex.I)) := by
  have hsub : Set.uIcc ((s₀ - h₁ : ℝ) : ℂ).re ((s₀ + h₁ : ℝ) + y₀ * Complex.I).re ×ℂ
      Set.uIcc ((s₀ - h₁ : ℝ) : ℂ).im ((s₀ + h₁ : ℝ) + y₀ * Complex.I).im ⊆
      wavePacket_strip s₀ (h + v₀) v₀ := by
    intro p hp
    rw [Complex.mem_reProdIm] at hp
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add] at hp
    obtain ⟨h1, h2⟩ := hp
    rw [Set.uIcc_of_le (by linarith)] at h1
    have h3 := Set.abs_sub_left_of_mem_uIcc h2
    simp only [sub_zero] at h3
    refine ⟨?_, by linarith⟩
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, abs_nonneg y₀]
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (wavePacket_phase r s₀ K n l) ((s₀ - h₁ : ℝ) : ℂ) ((s₀ + h₁ : ℝ) + y₀ * Complex.I)
    ((wavePacket_phase_diff hK r s₀ n l).mono hsub)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add, Complex.ofReal_zero, zero_mul] at H
  linear_combination H

private theorem wavePacket_exp_integral {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hc, integral_exp,
    smul_eq_mul]
  field_simp

/-- A joining segment of the contour of §37.5.3 [step:W3]: an integrand at most `M e^{−|y|D}`
gives at most `M / D`. -/
private theorem wavePacket_vert {f : ℝ → ℂ} {M D v s : ℝ} (hM : 0 ≤ M) (hD : 0 < D)
    (hv : 0 ≤ v) (hs : s = 1 ∨ s = -1)
    (hf : ∀ y ∈ Set.uIcc 0 (s * v), ‖f y‖ ≤ M * Real.exp (-(|y| * D))) :
    ‖∫ y in (0 : ℝ)..(s * v), f y‖ ≤ M / D := by
  have hexp : 0 < Real.exp (-(D * v)) := Real.exp_pos _
  rcases hs with rfl | rfl
  · rw [one_mul] at hf ⊢
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y => M * Real.exp (-D * y)) hv
      (Eventually.of_forall fun y hy => ?_) ?_).trans ?_
    · have hy' : y ∈ Set.uIcc 0 v := by
        rw [Set.uIcc_of_le hv]; exact Set.Ioc_subset_Icc_self hy
      have := hf y hy'
      rw [abs_of_nonneg hy.1.le] at this
      simpa [neg_mul, mul_comm] using this
    · exact (by fun_prop : Continuous fun y => M * Real.exp (-D * y)).intervalIntegrable _ _
    · rw [intervalIntegral.integral_const_mul, wavePacket_exp_integral (by linarith : -D ≠ 0),
        mul_zero, Real.exp_zero]
      have hexp' : 0 < Real.exp (-D * v) := Real.exp_pos _
      have : M * ((Real.exp (-D * v) - 1) / -D) = M * (1 - Real.exp (-D * v)) / D := by
        field_simp; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith) hD.le
  · rw [neg_one_mul, intervalIntegral.integral_symm, norm_neg]
    rw [neg_one_mul] at hf
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y => M * Real.exp (D * y))
      (by linarith) (Eventually.of_forall fun y hy => ?_) ?_).trans ?_
    · have hy' : y ∈ Set.uIcc 0 (-v) := by
        rw [Set.uIcc_of_ge (by linarith)]; exact Set.Ioc_subset_Icc_self hy
      have := hf y hy'
      rw [abs_of_nonpos hy.2] at this
      simpa [neg_mul, mul_comm] using this
    · exact (by fun_prop : Continuous fun y => M * Real.exp (D * y)).intervalIntegrable _ _
    · rw [intervalIntegral.integral_const_mul, wavePacket_exp_integral hD.ne',
        mul_zero, Real.exp_zero]
      have hexp' : 0 < Real.exp (D * -v) := Real.exp_pos _
      have : M * ((1 - Real.exp (D * -v)) / D) = M * (1 - Real.exp (D * -v)) / D := by
        ring
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith) hD.le

private theorem wavePacket_arith_line {r C u v D : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hDv : r * v * (1 + 2 * C + 2 * C ^ 2) ≤ D / 2) :
    -r * u ^ 2 + r * v ^ 2 + 2 * r * C * v * (|u| + v) - v * D ≤ -(v * D / 2) := by
  have h1 := mul_nonneg hr (sq_nonneg (|u| - C * v))
  have h2 := mul_le_mul_of_nonneg_left hDv hv
  have h3 := sq_abs u
  have h4 : 0 ≤ r * v ^ 2 * C ^ 2 := by positivity
  nlinarith

private theorem wavePacket_arith_side {r C h₁ m D : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmv : m ≤ h₁ / (8 * (1 + 2 * C))) :
    -r * h₁ ^ 2 + r * m ^ 2 + 2 * r * C * m * (h₁ + m) - m * D ≤
      -(r * h₁ ^ 2 / 2) + -(m * D) := by
  have hpos : 0 < 8 * (1 + 2 * C) := by positivity
  have hm8 : 8 * (1 + 2 * C) * m ≤ h₁ := by
    rw [le_div_iff₀ hpos] at hmv; linarith
  have hh : 0 ≤ h₁ := le_trans (by positivity) hm8
  have e1 : (1 + 2 * C) * m ^ 2 ≤ h₁ * m / 8 := by nlinarith
  have e2 : 16 * C * m ≤ h₁ := by nlinarith
  have e3 : 8 * m ≤ h₁ := by nlinarith
  have e4 : 2 * C * h₁ * m ≤ h₁ ^ 2 / 8 := by nlinarith
  have e5 : h₁ * m / 8 ≤ h₁ ^ 2 / 64 := by nlinarith
  have e6 : (1 + 2 * C) * m ^ 2 + 2 * C * h₁ * m ≤ h₁ ^ 2 / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e6 hr]

/-- The contour estimate behind (37.17) [eq:W2a]: off the diagonal the integral in
(37.16) [eq:W1] is `O(e^{−vD/2} + e^{−rh₁²/2}/D)`, `D = |l − σn|`. -/
private theorem wavePacket_decay {K : ℂ → ℂ} {s₀ h v₀ C σ r h₁ v : ℝ} {n l : ℤ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hK2 : ∀ s ∈ wavePacket_strip s₀ (h + v₀) v₀, ‖deriv (deriv K) s‖ ≤ C)
    (hK1 : deriv K s₀ = -σ) (hKr : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0)
    (hr : 0 ≤ r) (hh₁ : 0 < h₁) (hh₁h : h₁ ≤ h) (hv : 0 < v) (hvv : v < v₀)
    (hvh : v ≤ h₁ / (8 * (1 + 2 * C))) (hn : |(n : ℝ)| ≤ 2 * r)
    (hDpos : 0 < |(l : ℝ) - σ * n|)
    (hDv : r * v * (1 + 2 * C + 2 * C ^ 2) ≤ |(l : ℝ) - σ * n| / 2) :
    ‖∫ t in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K n l t‖ ≤
      2 * h₁ * Real.exp (-(v * |(l : ℝ) - σ * n| / 2)) +
        2 * (Real.exp (-(r * h₁ ^ 2 / 2)) / |(l : ℝ) - σ * n|) := by
  set D := |(l : ℝ) - σ * n| with hD
  have hS0 : (s₀ : ℂ) ∈ wavePacket_strip s₀ (h + v₀) v₀ := by
    refine ⟨?_, ?_⟩
    · simp only [Complex.ofReal_re, sub_self, abs_zero]; linarith
    · simp only [Complex.ofReal_im, abs_zero]; linarith
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hK2 _ hS0)
  set sg : ℝ := if 0 ≤ (l : ℝ) - σ * n then 1 else -1 with hsgdef
  have hsg : sg = 1 ∨ sg = -1 := by
    rw [hsgdef]; split_ifs <;> simp
  have hsgy : ∀ y ∈ Set.uIcc 0 (sg * v), 0 ≤ y * ((l : ℝ) - σ * n) ∧ |y| ≤ v := by
    intro y hy
    rw [hsgdef] at hy
    split_ifs at hy with hx
    · rw [one_mul, Set.uIcc_of_le hv.le] at hy
      exact ⟨mul_nonneg hy.1 hx, by rw [abs_of_nonneg hy.1]; exact hy.2⟩
    · rw [neg_one_mul, Set.uIcc_of_ge (by linarith)] at hy
      refine ⟨mul_nonneg_of_nonpos_of_nonpos hy.2 (by linarith), ?_⟩
      rw [abs_of_nonpos hy.2]; linarith [hy.1]
  have habs : |sg * v| = v := by
    rcases hsg with h | h <;> rw [h] <;> simp [abs_of_pos hv]
  have hy₀ : |sg * v| < v₀ := by rw [habs]; exact hvv
  rw [wavePacket_contour (r := r) (n := n) (l := l) hK hh₁.le hh₁h hy₀]
  have hline : ‖∫ t in (s₀ - h₁)..(s₀ + h₁),
      wavePacket_phase r s₀ K n l (t + (sg * v : ℝ) * Complex.I)‖ ≤
      Real.exp (-(v * D / 2)) * |(s₀ + h₁) - (s₀ - h₁)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : |t - s₀| ≤ h₁ := by
      have := Set.uIoc_subset_uIcc ht
      rw [Set.uIcc_of_le (by linarith)] at this
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hy := hsgy (sg * v) Set.right_mem_uIcc
    refine (wavePacket_phase_le hK hK2 hK1 hKr hr hn (ht'.trans hh₁h) hy₀ hy.1).trans ?_
    apply Real.exp_le_exp.2
    have hsq : (sg * v) ^ 2 = v ^ 2 := by rw [← sq_abs, habs]
    rw [habs, hsq, ← hD]
    exact wavePacket_arith_line (u := t - s₀) hr hv.le hDv
  have hside : ∀ t : ℝ, |t - s₀| = h₁ → ‖∫ y in (0 : ℝ)..(sg * v),
      wavePacket_phase r s₀ K n l (t + y * Complex.I)‖ ≤ Real.exp (-(r * h₁ ^ 2 / 2)) / D := by
    intro t ht
    refine wavePacket_vert (Real.exp_pos _).le hDpos hv.le hsg fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := hsgy y hy
    refine (wavePacket_phase_le hK hK2 hK1 hKr hr hn (by rw [ht]; exact hh₁h)
      (lt_of_le_of_lt hy2 hvv) hy1).trans ?_
    rw [← Real.exp_add, ht, ← hD]
    apply Real.exp_le_exp.2
    have := wavePacket_arith_side (D := D) hr hC (abs_nonneg y) (hy2.trans hvh)
    rw [sq_abs] at this
    have hsq : (t - s₀) ^ 2 = h₁ ^ 2 := by rw [← sq_abs, ht]
    rw [hsq]
    linarith
  have hR := hside (s₀ + h₁) (by rw [add_sub_cancel_left, abs_of_pos hh₁])
  have hL := hside (s₀ - h₁) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh₁])
  have habs2 : |(s₀ + h₁) - (s₀ - h₁)| = 2 * h₁ := by
    rw [show (s₀ + h₁) - (s₀ - h₁) = 2 * h₁ by ring, abs_of_pos (by linarith)]
  rw [habs2] at hline
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  linarith

private theorem wavePacket_real_mem {s₀ h v₀ h₁ t : ℝ} (hh₁ : 0 ≤ h₁) (hh₁h : h₁ ≤ h)
    (hv₀ : 0 < v₀) (ht : t ∈ Set.uIcc (s₀ - h₁) (s₀ + h₁)) :
    (t : ℂ) ∈ wavePacket_strip s₀ (h + v₀) v₀ ∧ |t - s₀| ≤ h₁ := by
  rw [Set.uIcc_of_le (by linarith)] at ht
  have h1 : |t - s₀| ≤ h₁ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  refine ⟨⟨?_, ?_⟩, h1⟩
  · simp only [Complex.ofReal_re]; linarith
  · simp only [Complex.ofReal_im, abs_zero]; exact hv₀

private theorem wavePacket_phase_contOn {K : ℂ → ℂ} {s₀ h v₀ h₁ r : ℝ} {n l : ℤ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀)) (hh₁ : 0 ≤ h₁)
    (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) :
    ContinuousOn (fun t : ℝ => wavePacket_phase r s₀ K n l t) (Set.uIcc (s₀ - h₁) (s₀ + h₁)) :=
  (wavePacket_phase_diff hK r s₀ n l).continuousOn.comp Complex.continuous_ofReal.continuousOn
    fun _ ht => (wavePacket_real_mem hh₁ hh₁h hv₀ ht).1

private theorem wavePacket_phase_shift (r s₀ : ℝ) (K : ℂ → ℂ) (n l : ℤ) (z : ℂ) :
    wavePacket_phase r s₀ K (n + 1) l z =
        wavePacket_phase r s₀ K n l z * Complex.exp (K z * Complex.I) ∧
      wavePacket_phase r s₀ K (n - 1) l z =
        wavePacket_phase r s₀ K n l z * Complex.exp (-K z * Complex.I) ∧
      wavePacket_phase r s₀ K n (l + 1) z =
        wavePacket_phase r s₀ K n l z * Complex.exp (z * Complex.I) ∧
      wavePacket_phase r s₀ K n (l - 1) z =
        wavePacket_phase r s₀ K n l z * Complex.exp (-z * Complex.I) := by
  unfold wavePacket_phase
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [← Complex.exp_add]; congr 1; push_cast; ring)

/-- The free equation `(Adj − e) w = 0` for the integral (37.16) [eq:W1], from
`2 cos K(s) + 2 cos s = e` on the real interval. -/
private theorem wavePacket_free {K : ℂ → ℂ} {s₀ h v₀ h₁ r e : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hKe : ∀ s ∈ wavePacket_strip s₀ (h + v₀) v₀,
      2 * Complex.cos (K s) + 2 * Complex.cos s = e)
    (hh₁ : 0 ≤ h₁) (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (x : Plane) :
    wavePacket_fun r s₀ h₁ K (x + (1, 0)) + wavePacket_fun r s₀ h₁ K (x - (1, 0)) +
        wavePacket_fun r s₀ h₁ K (x + (0, 1)) + wavePacket_fun r s₀ h₁ K (x - (0, 1)) =
      e * wavePacket_fun r s₀ h₁ K x := by
  obtain ⟨n, l⟩ := x
  simp only [wavePacket_fun, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  have hi : ∀ n' l' : ℤ, IntervalIntegrable (fun t : ℝ => wavePacket_phase r s₀ K n' l' t)
      volume (s₀ - h₁) (s₀ + h₁) := fun n' l' =>
    (wavePacket_phase_contOn hK hh₁ hh₁h hv₀).intervalIntegrable
  have key : (∫ t in (s₀ - h₁)..(s₀ + h₁), (wavePacket_phase r s₀ K (n + 1) l t +
      wavePacket_phase r s₀ K (n - 1) l t + wavePacket_phase r s₀ K n (l + 1) t +
      wavePacket_phase r s₀ K n (l - 1) t)) =
      (e : ℂ) * ∫ t in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K n l t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    obtain ⟨e1, e2, e3, e4⟩ := wavePacket_phase_shift r s₀ K n l t
    have hE := hKe t (wavePacket_real_mem hh₁ hh₁h hv₀ ht).1
    rw [e1, e2, e3, e4, ← hE, Complex.two_cos, Complex.two_cos]
    ring
  rw [intervalIntegral.integral_add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _),
    intervalIntegral.integral_add ((hi _ _).add (hi _ _)) (hi _ _),
    intervalIntegral.integral_add (hi _ _) (hi _ _)] at key
  rw [mul_left_comm, ← key]
  ring

private theorem wavePacket_phase_real {K : ℂ → ℂ} {s₀ r : ℝ} {n l : ℤ} {t : ℝ}
    (hKt : (K t).im = 0) :
    ‖wavePacket_phase r s₀ K n l t‖ = Real.exp (-r * (t - s₀) ^ 2) := by
  have := wavePacket_phase_norm r s₀ K n l t 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, hKt] at this
  rw [this]
  congr 1
  ring

/-- The Gaussian bound `∫_{s₀−h₁}^{s₀+h₁} e^{−r(t−s₀)²} dt ≤ √(π/r)`. -/
private theorem wavePacket_gauss {s₀ h₁ r : ℝ} (hr : 0 < r) (hh₁ : 0 ≤ h₁) :
    ∫ t in (s₀ - h₁)..(s₀ + h₁), Real.exp (-r * (t - s₀) ^ 2) ≤ √(Real.pi / r) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => Real.exp (-r * x ^ 2)),
    intervalIntegral.integral_of_le (by linarith), ← integral_gaussian]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hr)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)

private theorem wavePacket_le_one {K : ℂ → ℂ} {s₀ h v₀ h₁ r : ℝ}
    (hKr : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0)
    (hh₁ : 0 ≤ h₁) (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (hr : 0 < r) (x : Plane) :
    ‖wavePacket_fun r s₀ h₁ K x‖ ≤ 1 := by
  rw [wavePacket_fun, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h1 : ‖∫ t in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K x.1 x.2 t‖ ≤
      ∫ t in (s₀ - h₁)..(s₀ + h₁), Real.exp (-r * (t - s₀) ^ 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
    refine intervalIntegral.integral_congr fun t ht => ?_
    obtain ⟨-, ht'⟩ := wavePacket_real_mem hh₁ hh₁h hv₀ ht
    exact wavePacket_phase_real (hKr t (ht'.trans hh₁h))
  have h2 := (h1.trans (wavePacket_gauss hr hh₁))
  have hpi := Real.pi_pos
  have h3 : √r * √(Real.pi / r) = √Real.pi := by
    rw [← Real.sqrt_mul hr.le, mul_div_cancel₀ _ hr.ne']
  have h4 : √Real.pi ≤ 2 * Real.pi := by
    rw [Real.sqrt_le_left]
    · nlinarith [Real.pi_gt_three]
    · positivity
  calc √r / (2 * Real.pi) * ‖∫ t in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K x.1 x.2 t‖
      ≤ √r / (2 * Real.pi) * √(Real.pi / r) := by gcongr
    _ = √Real.pi / (2 * Real.pi) := by rw [div_mul_eq_mul_div, h3]
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h4

private theorem wavePacket_ind_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ∫ x in a..b, (Set.Ioc c d).indicator f x = ∫ x in c..d, f x := by
  rw [intervalIntegral.integral_of_le (hac.trans (hcd.trans hdb)),
    intervalIntegral.integral_of_le hcd, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 (Set.Ioc_subset_Ioc hac hdb)]

private theorem wavePacket_memLp {f : ℝ → ℂ} {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (hf : ContinuousOn f (Set.Icc c d)) :
    MemLp ((Set.Ioc c d).indicator f) 2 (volume.restrict (Set.Ioc a b)) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc hac hdb)]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc) C ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx)

private theorem wavePacket_hab (s₀ : ℝ) : s₀ - Real.pi < s₀ + Real.pi := by
  linarith [Real.pi_pos]

/-- Fourier coefficients on the period `[s₀ − π, s₀ + π]` of a function supported in
`(c, d]`. -/
private theorem wavePacket_coeff {f : ℝ → ℂ} {s₀ c d : ℝ} (hac : s₀ - Real.pi ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ s₀ + Real.pi) (j : ℤ) :
    fourierCoeffOn (wavePacket_hab s₀) ((Set.Ioc c d).indicator f) j =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x in c..d, Complex.exp (-(j : ℂ) * x * Complex.I) * f x := by
  rw [fourierCoeffOn_eq_integral]
  have hfun : (fun x : ℝ => fourier (-j) (x : AddCircle (s₀ + Real.pi - (s₀ - Real.pi))) •
      (Set.Ioc c d).indicator f x) = (Set.Ioc c d).indicator
        (fun x : ℝ => Complex.exp (-(j : ℂ) * x * Complex.I) * f x) := by
    funext x
    by_cases hx : x ∈ Set.Ioc c d
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, fourier_coe_apply, smul_eq_mul]
      congr 2
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  rw [hfun, wavePacket_ind_integral hac hcd hdb, Complex.real_smul]
  congr 2
  ring

private theorem wavePacket_fun_coeff {K : ℂ → ℂ} {s₀ h v₀ h₁ r : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀)) (hh₁ : 0 ≤ h₁)
    (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (hh₁π : h₁ ≤ Real.pi) (c : ℂ) (n l : ℤ) :
    wavePacket_fun r s₀ h₁ K (n, l) + c * wavePacket_fun r s₀ h₁ K (n + 1, l) =
      (√r : ℂ) * fourierCoeffOn (wavePacket_hab s₀) ((Set.Ioc (s₀ - h₁) (s₀ + h₁)).indicator
        (fun t : ℝ => wavePacket_phase r s₀ K n 0 t + c * wavePacket_phase r s₀ K (n + 1) 0 t))
        (-l) := by
  rw [wavePacket_coeff (by linarith) (by linarith) (by linarith)]
  have q : ∀ m : ℤ, ∀ x : ℝ, Complex.exp (-((-l : ℤ) : ℂ) * x * Complex.I) *
      wavePacket_phase r s₀ K m 0 x = wavePacket_phase r s₀ K m l x := by
    intro m x
    unfold wavePacket_phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hi : ∀ m : ℤ, IntervalIntegrable (fun t : ℝ => wavePacket_phase r s₀ K m l t)
      volume (s₀ - h₁) (s₀ + h₁) := fun m =>
    (wavePacket_phase_contOn hK hh₁ hh₁h hv₀).intervalIntegrable
  have hint : (∫ x in (s₀ - h₁)..(s₀ + h₁), Complex.exp (-((-l : ℤ) : ℂ) * x * Complex.I) *
      (wavePacket_phase r s₀ K n 0 x + c * wavePacket_phase r s₀ K (n + 1) 0 x)) =
      (∫ x in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K n l x) +
        c * ∫ x in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K (n + 1) l x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi _)
      ((hi _).const_mul c)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [mul_add, q, mul_left_comm, q]
  rw [hint]
  simp only [wavePacket_fun]
  push_cast
  ring

/-- Parseval's identity on the period `[s₀ − π, s₀ + π]` for the combination
`w(n, ·) + c w(n + 1, ·)` of two rows of the wave packet. -/
private theorem wavePacket_hasSum {K : ℂ → ℂ} {s₀ h v₀ h₁ r : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀)) (hh₁ : 0 ≤ h₁)
    (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (hh₁π : h₁ ≤ Real.pi) (hr : 0 ≤ r) (c : ℂ) (n : ℤ) :
    HasSum (fun l : ℤ => ‖wavePacket_fun r s₀ h₁ K (n, l) +
        c * wavePacket_fun r s₀ h₁ K (n + 1, l)‖ ^ 2)
      (r * ((2 * Real.pi)⁻¹ * ∫ t in (s₀ - h₁)..(s₀ + h₁),
        ‖wavePacket_phase r s₀ K n 0 t + c * wavePacket_phase r s₀ K (n + 1) 0 t‖ ^ 2)) := by
  set f : ℝ → ℂ := fun t => wavePacket_phase r s₀ K n 0 t +
    c * wavePacket_phase r s₀ K (n + 1) 0 t with hf
  have hcont : ContinuousOn f (Set.uIcc (s₀ - h₁) (s₀ + h₁)) :=
    (wavePacket_phase_contOn hK hh₁ hh₁h hv₀).add
      ((wavePacket_phase_contOn hK hh₁ hh₁h hv₀).const_smul c)
  have hcont' : ContinuousOn f (Set.Icc (s₀ - h₁) (s₀ + h₁)) := by
    rwa [Set.uIcc_of_le (by linarith)] at hcont
  have hm := wavePacket_memLp (a := s₀ - Real.pi) (b := s₀ + Real.pi) (by linarith)
    (by linarith) hcont'
  have H := ((Equiv.neg ℤ).hasSum_iff.2
    (hasSum_sq_fourierCoeffOn (wavePacket_hab s₀) hm)).mul_left r
  convert H using 1
  · funext l
    simp only [Function.comp_apply, Equiv.neg_apply]
    rw [wavePacket_fun_coeff hK hh₁ hh₁h hv₀ hh₁π c n l, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  · have hsq : (fun x : ℝ => ‖(Set.Ioc (s₀ - h₁) (s₀ + h₁)).indicator f x‖ ^ 2) =
        (Set.Ioc (s₀ - h₁) (s₀ + h₁)).indicator (fun x => ‖f x‖ ^ 2) := by
      funext x
      by_cases hx : x ∈ Set.Ioc (s₀ - h₁) (s₀ + h₁)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]; ring
    rw [hsq, wavePacket_ind_integral (by linarith) (by linarith) (by linarith), smul_eq_mul]
    congr 2
    ring

private theorem wavePacket_flux_alg (a b : ℂ) :
    star a * b - star b * a = Complex.I / 2 *
      ((‖a + -Complex.I * b‖ ^ 2 - ‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

private theorem wavePacket_sin_id {K : ℂ → ℂ} {s₀ r : ℝ} {n : ℤ} {t : ℝ} (hKt : (K t).im = 0) :
    ‖wavePacket_phase r s₀ K n 0 t + -Complex.I * wavePacket_phase r s₀ K (n + 1) 0 t‖ ^ 2 -
      ‖wavePacket_phase r s₀ K n 0 t + Complex.I * wavePacket_phase r s₀ K (n + 1) 0 t‖ ^ 2 =
      4 * (Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re) := by
  rw [(wavePacket_phase_shift r s₀ K n 0 t).1]
  have hk : K t = ((K t).re : ℂ) := by
    apply Complex.ext <;> simp [hKt]
  have hp := wavePacket_phase_real (n := n) (l := 0) (r := r) (s₀ := s₀) hKt
  set p := wavePacket_phase r s₀ K n 0 t
  rw [hk, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e1 : p + -Complex.I * (p * (↑(Real.cos (K ↑t).re) + ↑(Real.sin (K ↑t).re) * Complex.I)) =
      p * ((1 + Real.sin (K t).re : ℝ) - (Real.cos (K t).re : ℝ) * Complex.I) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have e2 : p + Complex.I * (p * (↑(Real.cos (K ↑t).re) + ↑(Real.sin (K ↑t).re) * Complex.I)) =
      p * ((1 - Real.sin (K t).re : ℝ) + (Real.cos (K t).re : ℝ) * Complex.I) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [e1, e2, norm_mul, norm_mul, mul_pow, mul_pow, hp, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im]
  have hexp : Real.exp (-r * (t - s₀) ^ 2) ^ 2 = Real.exp (-2 * r * (t - s₀) ^ 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hexp]
  ring_nf

private theorem wavePacket_sq_ii {K : ℂ → ℂ} {s₀ h v₀ h₁ r : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀)) (hh₁ : 0 ≤ h₁)
    (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (c : ℂ) (m : ℤ) :
    IntervalIntegrable (fun t : ℝ => ‖wavePacket_phase r s₀ K m 0 t +
      c * wavePacket_phase r s₀ K (m + 1) 0 t‖ ^ 2) volume (s₀ - h₁) (s₀ + h₁) := by
  have h1 := wavePacket_phase_contOn (r := r) (n := m) (l := 0) hK hh₁ hh₁h hv₀
  have h2 := wavePacket_phase_contOn (r := r) (n := m + 1) (l := 0) hK hh₁ hh₁h hv₀
  exact ((h1.add (continuousOn_const.mul h2)).norm.pow 2).intervalIntegrable

/-- The flux identity (37.19) [eq:W3] through the cut between `n` and `n + 1`, by Parseval. -/
private theorem wavePacket_flux {K : ℂ → ℂ} {s₀ h v₀ h₁ r : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hKr : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0) (hh₁ : 0 ≤ h₁)
    (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (hh₁π : h₁ ≤ Real.pi) (hr : 0 ≤ r) (n : ℤ) :
    ∑' l : ℤ, (star (wavePacket_fun r s₀ h₁ K (n, l)) * wavePacket_fun r s₀ h₁ K (n + 1, l) -
        star (wavePacket_fun r s₀ h₁ K (n + 1, l)) * wavePacket_fun r s₀ h₁ K (n, l)) =
      Complex.I / 2 * ((r * ((2 * Real.pi)⁻¹ * (4 * ∫ t in (s₀ - h₁)..(s₀ + h₁),
        Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re)) : ℝ) : ℂ) := by
  set w := wavePacket_fun r s₀ h₁ K with hw
  set J₁ := ∫ t in (s₀ - h₁)..(s₀ + h₁),
    ‖wavePacket_phase r s₀ K n 0 t + -Complex.I * wavePacket_phase r s₀ K (n + 1) 0 t‖ ^ 2
    with hJ₁
  set J₂ := ∫ t in (s₀ - h₁)..(s₀ + h₁),
    ‖wavePacket_phase r s₀ K n 0 t + Complex.I * wavePacket_phase r s₀ K (n + 1) 0 t‖ ^ 2
    with hJ₂
  have H := (wavePacket_hasSum hK hh₁ hh₁h hv₀ hh₁π hr (-Complex.I) n).sub
    (wavePacket_hasSum hK hh₁ hh₁h hv₀ hh₁π hr Complex.I n)
  have H' := (Complex.hasSum_ofReal.2 H).mul_left (Complex.I / 2)
  have hfun : (fun l : ℤ => star (w (n, l)) * w (n + 1, l) - star (w (n + 1, l)) * w (n, l)) =
      fun l : ℤ => Complex.I / 2 *
        ((‖w (n, l) + -Complex.I * w (n + 1, l)‖ ^ 2 - ‖w (n, l) + Complex.I * w (n + 1, l)‖ ^ 2
          : ℝ) : ℂ) :=
    funext fun l => wavePacket_flux_alg _ _
  rw [hfun, H'.tsum_eq]
  have hJ : J₁ - J₂ = 4 * ∫ t in (s₀ - h₁)..(s₀ + h₁),
      Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re := by
    rw [hJ₁, hJ₂, ← intervalIntegral.integral_sub (wavePacket_sq_ii hK hh₁ hh₁h hv₀ _ _)
      (wavePacket_sq_ii hK hh₁ hh₁h hv₀ _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    obtain ⟨-, ht'⟩ := wavePacket_real_mem hh₁ hh₁h hv₀ ht
    exact wavePacket_sin_id (hKr t (ht'.trans hh₁h))
  rw [← hJ, mul_sub, mul_sub]

/-- The lower bound behind (37.19) [eq:W3]: with `sin K ≥ c` on the real interval,
`∫ e^{−2r(t−s₀)²} sin K(t) dt ≥ c e^{−1} / √r`. -/
private theorem wavePacket_flux_lower {K : ℂ → ℂ} {s₀ h v₀ h₁ r cK : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hKs : ∀ t : ℝ, |t - s₀| ≤ h → cK ≤ Real.sin (K t).re) (hcK : 0 < cK)
    (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (hr : 0 < r) (hδ : 1 / (2 * √r) ≤ h₁) :
    cK * Real.exp (-1) / √r ≤ ∫ t in (s₀ - h₁)..(s₀ + h₁),
      Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re := by
  set δ := 1 / (2 * √r) with hδdef
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hδ0 : 0 < δ := by positivity
  have hh₁ : 0 ≤ h₁ := hδ0.le.trans hδ
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re)
      (Set.uIcc (s₀ - h₁) (s₀ + h₁)) := by
    have hKc : ContinuousOn (fun t : ℝ => K t) (Set.uIcc (s₀ - h₁) (s₀ + h₁)) :=
      hK.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun _ ht => (wavePacket_real_mem hh₁ hh₁h hv₀ ht).1
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * r * (t - s₀) ^ 2)).continuousOn.mul
      (Real.continuous_sin.comp_continuousOn (Complex.continuous_re.comp_continuousOn hKc))
  have hnn : ∀ t ∈ Set.uIcc (s₀ - h₁) (s₀ + h₁),
      0 ≤ Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re := by
    intro t ht
    obtain ⟨-, ht'⟩ := wavePacket_real_mem hh₁ hh₁h hv₀ ht
    exact mul_nonneg (Real.exp_pos _).le (hcK.le.trans (hKs t (ht'.trans hh₁h)))
  have hsub : Set.uIcc (s₀ - δ) (s₀ + δ) ⊆ Set.uIcc (s₀ - h₁) (s₀ + h₁) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  calc cK * Real.exp (-1) / √r = ∫ t in (s₀ - δ)..(s₀ + δ), cK * Real.exp (-1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hδdef]
        field_simp
        ring
    _ ≤ ∫ t in (s₀ - δ)..(s₀ + δ), Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hcont.mono hsub).intervalIntegrable) fun t ht => ?_
        have hu : |t - s₀| ≤ δ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h1 : Real.exp (-1) ≤ Real.exp (-2 * r * (t - s₀) ^ 2) := by
          apply Real.exp_le_exp.2
          have hsq : (t - s₀) ^ 2 ≤ δ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
          have hδ2 : 2 * r * δ ^ 2 = 1 / 2 := by
            rw [hδdef, div_pow, mul_pow, Real.sq_sqrt hr.le]; field_simp
          nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * r)]
        have h2 := hKs t (hu.trans (hδ.trans hh₁h))
        rw [mul_comm cK]
        exact mul_le_mul h1 h2 hcK.le (Real.exp_pos _).le
    _ ≤ ∫ t in (s₀ - h₁)..(s₀ + h₁), Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re :=
        intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
            hnn t (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_uIcc) ht))
          hcont.intervalIntegrable

private theorem wavePacket_summable : Summable (fun k : ℤ => 1 / (1 + |(k : ℝ)|) ^ 2) := by
  have hs := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)
  refine hs.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
  have hk : 1 / 2 ≤ |(k : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 k with hk | hk
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
  have hk2 : |(k : ℝ) + 1 / 2| ≤ 1 + |(k : ℝ)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  rw [Real.rpow_two]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hk2 2)

/-- The final arithmetic of (37.17) [eq:W2a]: the contour bound is at most
`C e^{−c r} / (1 + D)`. -/
private theorem wavePacket_arith_final {r D v h₁ ρ c : ℝ} (hr : 0 ≤ r) (hD1 : 1 ≤ D)
    (hDr : ρ * r / 8 ≤ D) (hv : 0 < v) (hh₁ : 0 < h₁) (hc : 0 < c)
    (hcv : 2 * c ≤ v * ρ / 32) (hch : 2 * c ≤ h₁ ^ 2 / 2) :
    √r / (2 * Real.pi) * (2 * h₁ * Real.exp (-(v * D / 2)) +
        2 * (Real.exp (-(r * h₁ ^ 2 / 2)) / D)) ≤
      (1 + 1 / c) * (2 * h₁ * (1 + 4 / v) + 4) * Real.exp (-(c * r)) / (1 + D) := by
  have hD0 : 0 < D := by linarith
  have hDD : 0 < 1 + D := by linarith
  have i1 : Real.exp (-(v * D / 2)) ≤ Real.exp (-(2 * c * r)) * Real.exp (-(v * D / 4)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hDr hv.le, mul_le_mul_of_nonneg_right hcv hr]
  have i2 : Real.exp (-(v * D / 4)) ≤ (1 + 4 / v) / (1 + D) := by
    have h1 := Real.add_one_le_exp (v * D / 4)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hDD]
    have h2 : 1 + D ≤ (1 + 4 / v) * (v * D / 4 + 1) := by
      have : 4 / v * (v * D / 4) = D := by field_simp
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hv, mul_pos hv hD0]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hv]
  have i3 : Real.exp (-(r * h₁ ^ 2 / 2)) ≤ Real.exp (-(2 * c * r)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_right hch hr]
  have i4 : 1 / D ≤ 2 / (1 + D) := by
    rw [div_le_div_iff₀ hD0 hDD]; linarith
  have i5 : √r / (2 * Real.pi) ≤ (1 + 1 / c) * Real.exp (c * r) := by
    have h1 : √r / (2 * Real.pi) ≤ √r := by
      apply div_le_self (Real.sqrt_nonneg _)
      linarith [Real.pi_gt_three]
    have h2 : √r ≤ 1 + r := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h3 := Real.add_one_le_exp (c * r)
    have h4 : 1 + r ≤ (1 + 1 / c) * (c * r + 1) := by
      have : 1 / c * (c * r) = r := by field_simp
      nlinarith [div_pos one_pos hc, mul_pos hc hc]
    calc √r / (2 * Real.pi) ≤ 1 + r := h1.trans h2
      _ ≤ (1 + 1 / c) * (c * r + 1) := h4
      _ ≤ (1 + 1 / c) * Real.exp (c * r) := by gcongr
  have hE : Real.exp (c * r) * Real.exp (-(2 * c * r)) = Real.exp (-(c * r)) := by
    rw [← Real.exp_add]; ring_nf
  have hB : 2 * h₁ * Real.exp (-(v * D / 2)) + 2 * (Real.exp (-(r * h₁ ^ 2 / 2)) / D) ≤
      Real.exp (-(2 * c * r)) * (2 * h₁ * (1 + 4 / v) + 4) / (1 + D) := by
    have e1 : 2 * h₁ * Real.exp (-(v * D / 2)) ≤
        2 * h₁ * (Real.exp (-(2 * c * r)) * ((1 + 4 / v) / (1 + D))) := by
      gcongr
      exact i1.trans (mul_le_mul_of_nonneg_left i2 (Real.exp_pos _).le)
    have e2 : 2 * (Real.exp (-(r * h₁ ^ 2 / 2)) / D) ≤
        2 * (Real.exp (-(2 * c * r)) * (2 / (1 + D))) := by
      gcongr
      rw [div_eq_mul_one_div]
      exact mul_le_mul i3 i4 (by positivity) (Real.exp_pos _).le
    calc _ ≤ 2 * h₁ * (Real.exp (-(2 * c * r)) * ((1 + 4 / v) / (1 + D))) +
          2 * (Real.exp (-(2 * c * r)) * (2 / (1 + D))) := add_le_add e1 e2
      _ = Real.exp (-(2 * c * r)) * (2 * h₁ * (1 + 4 / v) + 4) / (1 + D) := by
          field_simp; ring
  calc _ ≤ (1 + 1 / c) * Real.exp (c * r) *
        (Real.exp (-(2 * c * r)) * (2 * h₁ * (1 + 4 / v) + 4) / (1 + D)) :=
        mul_le_mul i5 hB (by positivity) (by positivity)
    _ = (1 + 1 / c) * (2 * h₁ * (1 + 4 / v) + 4) *
        (Real.exp (c * r) * Real.exp (-(2 * c * r))) / (1 + D) := by ring
    _ = _ := by rw [hE]

/-- The tube decay (37.17) [eq:W2a] for the integral (37.16) [eq:W1] at fixed constants. -/
private theorem wavePacket_tube {K : ℂ → ℂ} {s₀ h v₀ C σ r h₁ v ρ cρ : ℝ} {n l : ℤ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hK2 : ∀ s ∈ wavePacket_strip s₀ (h + v₀) v₀, ‖deriv (deriv K) s‖ ≤ C)
    (hK1 : deriv K s₀ = -σ) (hKr : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0)
    (hr : 0 < r) (hh₁ : 0 < h₁) (hh₁h : h₁ ≤ h) (hv : 0 < v) (hvv : v < v₀)
    (hvh : v ≤ h₁ / (8 * (1 + 2 * C))) (hvρ : v ≤ ρ / (16 * (1 + 2 * C + 2 * C ^ 2)))
    (hcρ : 0 < cρ) (hcv : 2 * cρ ≤ v * ρ / 32) (hch : 2 * cρ ≤ h₁ ^ 2 / 2)
    (hn : |(n : ℝ)| ≤ 2 * r) (hD1 : 1 ≤ |(l : ℝ) - σ * n|)
    (hD : ρ * r / 8 ≤ |(l : ℝ) - σ * n|) :
    ‖wavePacket_fun r s₀ h₁ K (n, l)‖ ≤
      (1 + 1 / cρ) * (2 * h₁ * (1 + 4 / v) + 4) * Real.exp (-(cρ * r)) /
        (1 + |(l : ℝ) - σ * n|) := by
  have hA : 0 < 1 + 2 * C + 2 * C ^ 2 := by nlinarith [sq_nonneg (C + 1 / 2)]
  have hDv : r * v * (1 + 2 * C + 2 * C ^ 2) ≤ |(l : ℝ) - σ * n| / 2 := by
    have h1 : v * (1 + 2 * C + 2 * C ^ 2) ≤ ρ / 16 := by
      rw [le_div_iff₀ (by positivity)] at hvρ; rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hr.le]
  have hdec := wavePacket_decay (n := n) (l := l) hK hK2 hK1 hKr hr.le hh₁ hh₁h hv hvv hvh
    hn (by linarith) hDv
  have hfin := wavePacket_arith_final hr.le hD1 hD hv hh₁ hcρ hcv hch
  calc ‖wavePacket_fun r s₀ h₁ K (n, l)‖ = √r / (2 * Real.pi) *
        ‖∫ t in (s₀ - h₁)..(s₀ + h₁), wavePacket_phase r s₀ K n l t‖ := by
        rw [wavePacket_fun, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    _ ≤ √r / (2 * Real.pi) * (2 * h₁ * Real.exp (-(v * |(l : ℝ) - σ * n| / 2)) +
        2 * (Real.exp (-(r * h₁ ^ 2 / 2)) / |(l : ℝ) - σ * n|)) := by gcongr
    _ ≤ _ := hfin

/-- The square sum (37.18) [eq:W2] from the pointwise bound (37.17) [eq:W2a]. -/
private theorem wavePacket_sqsum {w : Plane → ℂ} {C₀ c ρ r : ℝ} {σ n : ℤ} (hC₀ : 0 ≤ C₀)
    (hcr : 0 ≤ c * r)
    (h3 : ∀ l : ℤ, ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| →
      ‖w (n, l)‖ ≤ C₀ * Real.exp (-(c * r)) / (1 + |((l - σ * n : ℤ) : ℝ)|)) :
    ∑' l : ℤ, (if ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| then ‖w (n, l)‖ ^ 2 else 0) ≤
      max C₀ (C₀ ^ 2 * ∑' k : ℤ, 1 / (1 + |(k : ℝ)|) ^ 2) * Real.exp (-(c * r)) := by
  set S := ∑' k : ℤ, 1 / (1 + |(k : ℝ)|) ^ 2 with hSdef
  have hS : 0 ≤ S := tsum_nonneg fun k => by positivity
  have hshift : Summable (fun l : ℤ => 1 / (1 + |((l - σ * n : ℤ) : ℝ)|) ^ 2) := by
    have := (Equiv.subRight (σ * n)).summable_iff.2 wavePacket_summable
    exact this
  have htsum : ∑' l : ℤ, 1 / (1 + |((l - σ * n : ℤ) : ℝ)|) ^ 2 = S := by
    have := (Equiv.subRight (σ * n)).tsum_eq (fun k : ℤ => 1 / (1 + |(k : ℝ)|) ^ 2)
    exact this
  set E := Real.exp (-(c * r)) with hEdef
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 : 0 < E := Real.exp_pos _
  refine tsum_le_of_sum_le' (by positivity) fun s => ?_
  calc ∑ l ∈ s, (if ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| then ‖w (n, l)‖ ^ 2 else 0)
      ≤ ∑ l ∈ s, (C₀ * E) ^ 2 * (1 / (1 + |((l - σ * n : ℤ) : ℝ)|) ^ 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs with hl
        · refine (pow_le_pow_left₀ (norm_nonneg _) (h3 l hl) 2).trans_eq ?_
          rw [div_pow]; ring
        · positivity
    _ = (C₀ * E) ^ 2 * ∑ l ∈ s, 1 / (1 + |((l - σ * n : ℤ) : ℝ)|) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (C₀ * E) ^ 2 * S := by
        gcongr
        rw [← htsum]
        exact hshift.sum_le_tsum s fun _ _ => by positivity
    _ = C₀ ^ 2 * S * (E * E) := by ring
    _ ≤ C₀ ^ 2 * S * E := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ max C₀ (C₀ ^ 2 * S) * E := by gcongr; exact le_max_right _ _

/-- The flux bound (37.19) [eq:W3]: `|Σ_l (w̄(n, l) w(n + 1, l) − w̄(n + 1, l) w(n, l))| ≥ c√r / 12`
at every `n`, when `sin K ≥ c` on the real interval. -/
private theorem wavePacket_flux_bound {K : ℂ → ℂ} {s₀ h v₀ h₁ r cK : ℝ}
    (hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀))
    (hKr : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0)
    (hKs : ∀ t : ℝ, |t - s₀| ≤ h → cK ≤ Real.sin (K t).re) (hcK : 0 < cK) (hh₁ : 0 < h₁)
    (hh₁h : h₁ ≤ h) (hv₀ : 0 < v₀) (hh₁π : h₁ ≤ Real.pi) (hr : 0 < r) (hrh : 1 / h₁ ^ 2 ≤ r)
    (n : ℤ) :
    cK / 12 * √r ≤ ‖∑' l : ℤ, (star (wavePacket_fun r s₀ h₁ K (n, l)) *
      wavePacket_fun r s₀ h₁ K (n + 1, l) - star (wavePacket_fun r s₀ h₁ K (n + 1, l)) *
      wavePacket_fun r s₀ h₁ K (n, l))‖ := by
  rw [wavePacket_flux hK hKr hh₁.le hh₁h hv₀ hh₁π hr.le n]
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hδ : 1 / (2 * √r) ≤ h₁ := by
    have h1 : 1 / h₁ ≤ √r := by
      rw [Real.le_sqrt (by positivity) hr.le, div_pow, one_pow]; exact hrh
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hh₁] at h1
    nlinarith
  have hJ := wavePacket_flux_lower hK hKs hcK hh₁h hv₀ hr hδ
  set J := ∫ t in (s₀ - h₁)..(s₀ + h₁), Real.exp (-2 * r * (t - s₀) ^ 2) * Real.sin (K t).re
  have hJ0 : 0 ≤ J := le_trans (by positivity) hJ
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have he1 : 1 / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hpi4 := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hdiv : r / √r = √r := Real.div_sqrt
  have key : cK / 12 * √r ≤ r * (cK * Real.exp (-1) / √r) / Real.pi := by
    rw [show r * (cK * Real.exp (-1) / √r) = cK * Real.exp (-1) * (r / √r) by ring, hdiv,
      le_div_iff₀ hpi0]
    have : 0 ≤ cK * √r := by positivity
    nlinarith
  calc cK / 12 * √r ≤ r * (cK * Real.exp (-1) / √r) / Real.pi := key
    _ ≤ r * J / Real.pi := by gcongr
    _ = 1 / 2 * (r * ((2 * Real.pi)⁻¹ * (4 * J))) := by field_simp; ring

/-- The wave packet of §37.5.3: a bounded solution of `(Adj - e)w = 0` on `ℤ²` with
the tube decay (37.17), its square sum (37.18), and flux (37.19)
at least `c √r`; direction `(1, σ)`. -/
theorem wave_packet (κ' ρ : ℝ) (hκ' : 0 < κ') (hρ : 0 < ρ) (hρ' : ρ < 1 / 100) :
    ∃ c Cρ cρ : ℝ, ∃ r₀ : ℕ, 0 < c ∧ 0 < cρ ∧ ∀ e : ℝ, |e| ≤ 4 - κ' → ∀ σ : ℤ,
      (σ = 1 ∨ σ = -1) → ∀ r : ℕ, r₀ ≤ r → ∃ w : Plane → ℂ,
        (∀ x, w (x + (1, 0)) + w (x - (1, 0)) + w (x + (0, 1)) + w (x - (0, 1)) = e * w x) ∧
        (∀ x, ‖w x‖ ≤ 1) ∧
        (∀ n l : ℤ, -2 ≤ n → n ≤ r + 2 → ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| →
          ‖w (n, l)‖ ≤ Cρ * Real.exp (-(cρ * r)) / (1 + |((l - σ * n : ℤ) : ℝ)|)) ∧
        (∀ n : ℤ, -2 ≤ n → n ≤ r + 2 →
          ∑' l : ℤ, (if ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| then ‖w (n, l)‖ ^ 2 else 0) ≤
            Cρ * Real.exp (-(cρ * r))) ∧
        (∀ n : ℤ, c * Real.sqrt r ≤
          ‖∑' l : ℤ, (star (w (n, l)) * w (n + 1, l) - star (w (n + 1, l)) * w (n, l))‖) := by
  obtain ⟨h, v₀, cK, C', hh, hv₀, hcK, H⟩ := wave_chart κ' hκ'
  set C := max C' 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  set h₁ := min h 1 with hh₁def
  have hh₁ : 0 < h₁ := lt_min hh one_pos
  have hh₁h : h₁ ≤ h := min_le_left _ _
  have hh₁π : h₁ ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_gt_three])
  set v := min (v₀ / 2) (min (h₁ / (8 * (1 + 2 * C))) (ρ / (16 * (1 + 2 * C + 2 * C ^ 2))))
    with hvdef
  have hv : 0 < v := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hvv : v < v₀ := (min_le_left _ _).trans_lt (by linarith)
  have hvh : v ≤ h₁ / (8 * (1 + 2 * C)) := (min_le_right _ _).trans (min_le_left _ _)
  have hvρ : v ≤ ρ / (16 * (1 + 2 * C + 2 * C ^ 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set cρ := min (v * ρ / 32) (h₁ ^ 2 / 2) / 2 with hcρdef
  have hcρ : 0 < cρ := by positivity
  have hcv : 2 * cρ ≤ v * ρ / 32 := by
    rw [hcρdef]; linarith [min_le_left (v * ρ / 32) (h₁ ^ 2 / 2)]
  have hch : 2 * cρ ≤ h₁ ^ 2 / 2 := by
    rw [hcρdef]; linarith [min_le_right (v * ρ / 32) (h₁ ^ 2 / 2)]
  set C₀ := (1 + 1 / cρ) * (2 * h₁ * (1 + 4 / v) + 4) with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨cK / 12, max C₀ (C₀ ^ 2 * ∑' k : ℤ, 1 / (1 + |(k : ℝ)|) ^ 2), cρ,
    ⌈1 / h₁ ^ 2⌉₊ + 2, by positivity, hcρ, ?_⟩
  intro e he σ hσ r hr
  have hσR : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨K, hKd, hKs, -, hK1, hKr⟩ := H e he σ hσR
  set s₀ := (σ : ℝ) * Real.arccos (e / 4) with hs₀
  have hK : DifferentiableOn ℂ K (wavePacket_strip s₀ (h + v₀) v₀) := hKd
  have hK2 : ∀ s ∈ wavePacket_strip s₀ (h + v₀) v₀, ‖deriv (deriv K) s‖ ≤ C :=
    fun s hs => (hKs s hs.1 hs.2).2.2.trans (le_max_left _ _)
  have hKe : ∀ s ∈ wavePacket_strip s₀ (h + v₀) v₀,
      2 * Complex.cos (K s) + 2 * Complex.cos s = e := fun s hs => (hKs s hs.1 hs.2).1
  have hKr' : ∀ t : ℝ, |t - s₀| ≤ h → (K t).im = 0 := fun t ht => (hKr t ht).1
  have hKs' : ∀ t : ℝ, |t - s₀| ≤ h → cK ≤ Real.sin (K t).re := fun t ht => (hKr t ht).2
  have hrR : (⌈1 / h₁ ^ 2⌉₊ : ℝ) + 2 ≤ r := by exact_mod_cast hr
  have hr2 : (2 : ℝ) ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / h₁ ^ 2⌉₊]
  have hrpos : (0 : ℝ) < r := by linarith
  have hrh : 1 / h₁ ^ 2 ≤ r := by linarith [Nat.le_ceil (1 / h₁ ^ 2)]
  have h3 : ∀ n l : ℤ, -2 ≤ n → n ≤ r + 2 → ρ * r / 8 ≤ |((l - σ * n : ℤ) : ℝ)| →
      ‖wavePacket_fun r s₀ h₁ K (n, l)‖ ≤
        C₀ * Real.exp (-(cρ * r)) / (1 + |((l - σ * n : ℤ) : ℝ)|) := by
    intro n l hn1 hn2 hD
    have hn : |(n : ℝ)| ≤ 2 * r := by
      have h1 : (-2 : ℝ) ≤ n := by exact_mod_cast hn1
      have h2 : (n : ℝ) ≤ r + 2 := by exact_mod_cast hn2
      rw [abs_le]; constructor <;> linarith
    have hDeq : |((l - σ * n : ℤ) : ℝ)| = |(l : ℝ) - (σ : ℝ) * n| := by push_cast; ring_nf
    have hD1 : 1 ≤ |((l - σ * n : ℤ) : ℝ)| := by
      have hpos : 0 < |((l - σ * n : ℤ) : ℝ)| := lt_of_lt_of_le (by positivity) hD
      have hne : l - σ * n ≠ 0 := by
        intro h0; rw [h0] at hpos; simp at hpos
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    rw [hDeq] at hD hD1 ⊢
    exact wavePacket_tube hK hK2 hK1 hKr' hrpos hh₁ hh₁h hv hvv hvh hvρ hcρ hcv hch hn hD1 hD
  refine ⟨wavePacket_fun r s₀ h₁ K, wavePacket_free hK hKe hh₁.le hh₁h hv₀,
    wavePacket_le_one hKr' hh₁.le hh₁h hv₀ hrpos, ?_, ?_, ?_⟩
  · intro n l hn1 hn2 hD
    refine (h3 n l hn1 hn2 hD).trans ?_
    gcongr
    exact le_max_left _ _
  · intro n hn1 hn2
    exact wavePacket_sqsum hC₀.le (by positivity) fun l hl => h3 n l hn1 hn2 hl
  · exact wavePacket_flux_bound hK hKr' hKs' hcK hh₁ hh₁h hv₀ hh₁π hrpos hrh

end Anderson2D.Transmission.Resonant
