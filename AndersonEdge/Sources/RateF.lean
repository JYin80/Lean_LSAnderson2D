module

public import AndersonEdge.Sources.RateN

/-!
# The drift and the bracket of the fourth powers

(16.3) [eq:F60], third line, §16.2 [sub:sources-2]: `F_j = ‖R₀∂^jGξ‖⁴_{4,c}` with errors relative
to the powers themselves, and the form with the provisional ceilings.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The norms with the weight `1/c` -/

/-- `‖v‖_{4,c} ≥ 0`. -/
private theorem rateF_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p : ℝ)
    (v : Site l → ℂ) : 0 ≤ wNorm p c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖v‖⁴_{4,c} = ∑ |v|⁴/c`. -/
private theorem rateF_wNorm_four {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ a, (‖v a‖ ^ 2) ^ 2 / c a := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : wNorm 4 c v ^ 4 = ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) := by
    unfold wNorm
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ‖v a‖ ^ (4 : ℝ) = (‖v a‖ ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num
  rw [h2, show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, inv_mul_eq_div]

/-- `‖v‖²_{4,c} = (∑ |v|⁴/c)^{1/2}`. -/
private theorem rateF_wNorm_sq {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 2 = Real.sqrt (∑ a, (‖v a‖ ^ 2) ^ 2 / c a) := by
  rw [← rateF_wNorm_four hc, show ∀ t : ℝ, t ^ 4 = (t ^ 2) ^ 2 from fun t => by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-- `√F_a = ‖Z_a‖²_{4,c}`. -/
private theorem rateF_sqrt_outF (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) :
    Real.sqrt (outF d φ a rev ξ) = wNorm 4 d.mass (srcOut d φ a rev ξ) ^ 2 := by
  unfold outF
  rw [show ∀ t : ℝ, t ^ 4 = (t ^ 2) ^ 2 from fun t => by ring, Real.sqrt_sq (sq_nonneg _)]

/-- Cauchy–Schwarz with the weight `1/c`. -/
private theorem rateF_cs {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p q : Site l → ℝ) :
    ∑ a, p a * q a / c a ≤
      Real.sqrt (∑ a, p a ^ 2 / c a) * Real.sqrt (∑ a, q a ^ 2 / c a) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => p a / Real.sqrt (c a))
    (fun a => q a / Real.sqrt (c a))
  have e1 : ∀ a, p a / Real.sqrt (c a) * (q a / Real.sqrt (c a)) = p a * q a / c a := fun a => by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc a).le]
  have e2 : ∀ f : Site l → ℝ, ∑ a, (f a / Real.sqrt (c a)) ^ 2 = ∑ a, f a ^ 2 / c a := fun f =>
    Finset.sum_congr rfl fun a _ => by rw [div_pow, Real.sq_sqrt (hc a).le]
  simp only [e1, e2] at h
  exact h

/-- The triangle inequality in `ℓ²(1/c)` for a finite sum of real functions. -/
private theorem rateF_tri {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℝ) :
    Real.sqrt (∑ a, (∑ i ∈ s, f i a) ^ 2 / c a) ≤
      ∑ i ∈ s, Real.sqrt (∑ a, f i a ^ 2 / c a) := by
  have hn : ∀ g : Site l → ℝ,
      ‖(WithLp.toLp 2 (fun a => g a / Real.sqrt (c a)) : EuclideanSpace ℝ (Site l))‖ =
        Real.sqrt (∑ a, g a ^ 2 / c a) := by
    intro g
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hc a).le]
  have h := norm_sum_le s fun i =>
    (WithLp.toLp 2 (fun a => f i a / Real.sqrt (c a)) : EuclideanSpace ℝ (Site l))
  have e : ∑ i ∈ s,
        (WithLp.toLp 2 (fun a => f i a / Real.sqrt (c a)) : EuclideanSpace ℝ (Site l)) =
      WithLp.toLp 2 (fun a => (∑ i ∈ s, f i a) / Real.sqrt (c a)) := by
    rw [← WithLp.toLp_sum]
    refine congrArg (WithLp.toLp 2) (funext fun a => ?_)
    rw [Finset.sum_apply, Finset.sum_div]
  rw [e, hn] at h
  simpa only [hn] using h

/-- The norm of `ℓ²(1/c)` is monotone on nonnegative functions. -/
private theorem rateF_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {f g : Site l → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) :
    Real.sqrt (∑ a, f a ^ 2 / c a) ≤ Real.sqrt (∑ a, g a ^ 2 / c a) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hf a) (hfg a) 2) (hc a).le)

/-- The norm of `ℓ²(1/c)` is homogeneous. -/
private theorem rateF_scale {c : Site l → ℝ} {k : ℝ} (hk : 0 ≤ k) (f : Site l → ℝ) :
    Real.sqrt (∑ a, (k * f a) ^ 2 / c a) = k * Real.sqrt (∑ a, f a ^ 2 / c a) := by
  have e : ∑ a, (k * f a) ^ 2 / c a = k ^ 2 * ∑ a, f a ^ 2 / c a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]

/-- `‖|Z|²Z/c‖_{4/3,c} = ‖Z‖³_{4,c}`. -/
private theorem rateF_dual {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => ((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a) = wNorm 4 c z ^ 3 := by
  have h1 : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) *
      ‖((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a‖ ^ (4 / 3 : ℝ) = (‖z a‖ ^ 2) ^ 2 / c a := by
    intro a
    have hn : ‖((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a‖ = ‖z a‖ ^ 3 / c a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (hc a).le)]
      ring
    have h3 : (‖z a‖ ^ 3) ^ (4 / 3 : ℝ) = (‖z a‖ ^ 2) ^ 2 := by
      rw [← Real.rpow_natCast ‖z a‖ 3, ← Real.rpow_mul (norm_nonneg _), ← pow_mul,
        ← Real.rpow_natCast]
      norm_num
    have h4 : c a ^ (1 - (4 / 3 : ℝ) / 2) / c a ^ (4 / 3 : ℝ) = (c a)⁻¹ := by
      rw [← Real.rpow_sub (hc a), ← Real.rpow_neg_one]
      norm_num
    rw [hn, Real.div_rpow (pow_nonneg (norm_nonneg _) _) (hc a).le, h3,
      div_eq_mul_inv ((‖z a‖ ^ 2) ^ 2) (c a), ← h4]
    ring
  have h2 : wNorm (4 / 3) c (fun a => ((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a) =
      (∑ a, (‖z a‖ ^ 2) ^ 2 / c a) ^ (1 / (4 / 3) : ℝ) := by
    unfold wNorm
    rw [Finset.sum_congr rfl fun a _ => h1 a]
  rw [h2, ← rateF_wNorm_four hc, ← Real.rpow_natCast,
    ← Real.rpow_mul (rateF_wNorm_nonneg hc 4 z), ← Real.rpow_natCast]
  norm_num

/-- Cauchy–Schwarz for a sum with natural coefficients. -/
private theorem rateF_sq_sum (n : ℕ) (k : ℕ → ℕ) (y : ℕ → ℂ) :
    ‖∑ a ∈ Finset.range n, (k a : ℂ) * y a‖ ^ 2 ≤
      (∑ a ∈ Finset.range n, (k a : ℝ) ^ 2) * ∑ a ∈ Finset.range n, ‖y a‖ ^ 2 := by
  have h : ‖∑ a ∈ Finset.range n, (k a : ℂ) * y a‖ ≤
      ∑ a ∈ Finset.range n, (k a : ℝ) * ‖y a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_natCast]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The orders `j − a`, `a ≤ j`, are the orders `a ≤ j`. -/
private theorem rateF_reflect (j : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (j + 1), f (j - a) = ∑ a ∈ Finset.range (j + 1), f a := by
  have h := Finset.sum_range_reflect f (j + 1)
  simpa only [Nat.add_sub_cancel] using h

/-! ### The outputs of order `j` -/

/-- `Z_x = √(βy_x) (∂^jGξ)_x`. -/
private theorem rateF_out (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (x : Site l) :
    srcOut d φ j rev ξ x = (Real.sqrt (d.β * d.y x) : ℂ) * (srcDer d φ j rev *ᵥ ξ) x := by
  unfold srcOut Rmat
  rw [← mulVec_mulVec, mulVec_diagonal]

/-! ### The noise and the drift along the states -/

/-- `𝔪 = 1/γ` at every state. -/
private theorem rateF_state_m (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : (stateData' H0 E γ p).m = 1 / γ := by
  simp only [stateData']

/-- `∂^jG′ = 𝔪∂^jG` for `G′ = 𝔪G`, either orientation. -/
private theorem rateF_gj (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) :
    gj d (lipW d φ) j rev = (d.m : ℂ) • srcDer d φ j rev := by
  have h : (if rev then (gPr d)ᴴ else gPr d) = (d.m : ℂ) • (if rev then d.Gᴴ else d.G) := by
    cases rev
    · simp [gPr]
    · simp [gPr, conjTranspose_smul]
  unfold gj srcDer derIter
  rw [h]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    unfold commW der diagR
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The noise coefficients and the generator of a constant multiple. -/
private theorem rateF_const_mul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ i, noiseCoef γ (fun p' => c * F p') p i = c * noiseCoef γ F p i) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  have h0 : ∀ i, noiseCoef γ (fun _ : (Site l → ℝ) × ℝ => c) p i = 0 := fun i => by
    simp [noiseCoef]
  have h1 : gen γ (fun _ : (Site l → ℝ) × ℝ => c) p = 0 := by
    simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]
  refine ⟨fun i => by rw [h.1 i, h0 i, zero_mul, zero_add], ?_⟩
  rw [h.2, h1]
  simp [h0]

/-- The noise and the drift of (16.2) [eq:F59] for the entries of `∂^jG′ξ′` with `G′ = 𝔪G` and
`ξ′ = √γ ξ`, multiplied by `√(hy)`. -/
private theorem rateF_entry {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (x : Site l) :
    (Real.sqrt (d.h * d.y x) : ℂ) *
        gEnt H0 E γ φ j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) x (Z, s) =
          srcOut d φ j rev ξ x ∧
    (∀ i, (Real.sqrt (d.h * d.y x) : ℂ) *
        noiseCoef γ (gEnt H0 E γ φ j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) x) (Z, s) i =
          -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
            ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ)) x) ∧
    (Real.sqrt (d.h * d.y x) : ℂ) *
        gen γ (gEnt H0 E γ φ j rev (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹ • ξ) x) (Z, s) =
          -((j : ℂ) / 2) * srcOut d φ j rev ξ x + srcDrift d φ j rev ξ x := by
  obtain ⟨-, -, hm, hβ, ⟨-, -, hy⟩, -⟩ := commOps_root hH hγ hp
  rw [← hd] at hm hβ hy
  replace hy : ∀ a, 0 < d.y a := hy
  have hmγ : d.m = 1 / γ := by rw [hd]; exact rateF_state_m H0 E γ (Z, s)
  have hh : 0 < d.h := div_pos hβ hm
  set r := Real.sqrt (1 / γ) with hr
  have hr0 : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_div_pos.2 hγ)).ne'
  have hr2 : ((1 / γ : ℝ) : ℂ) = (r : ℂ) * (r : ℂ) := by
    rw [← Complex.ofReal_mul, hr, Real.mul_self_sqrt (one_div_pos.2 hγ).le]
  have hfun : gEnt H0 E γ φ j rev ((r : ℂ)⁻¹ • ξ) x =
      fun p => (r : ℂ) * (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x := by
    funext p
    unfold gEnt
    rw [rateF_gj, rateF_state_m, smul_mulVec, mulVec_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, hr2, mul_inv_cancel_right₀ hr0]
  have hF : ContDiffAt ℝ 2 (fun p => (srcDer (stateData' H0 E γ p) φ j rev *ᵥ ξ) x) (Z, s) := by
    have h := (contDiffAt_const (c := (r : ℂ)⁻¹)).mul
      (sgen_gEnt_smooth hH hγ hp φ j rev ((r : ℂ)⁻¹ • ξ) x)
    rw [hfun] at h
    simpa only [inv_mul_cancel_left₀ hr0] using h
  have hs : Real.sqrt (d.h * d.y x) * r = Real.sqrt (d.β * d.y x) := by
    have e : d.h * d.y x * (1 / γ) = d.β * d.y x := by
      have := hγ.ne'
      unfold RespData.h
      rw [hmγ]
      field_simp
    rw [hr, ← Real.sqrt_mul (mul_nonneg hh.le (hy x).le), e]
  have hsC : (Real.sqrt (d.h * d.y x) : ℂ) * (r : ℂ) = (Real.sqrt (d.β * d.y x) : ℂ) := by
    rw [← Complex.ofReal_mul, hs]
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [hfun]
    dsimp only
    rw [← mul_assoc, hsC, ← hd, rateF_out]
  · rw [hfun, (rateF_const_mul hγ _ hF).1 i, ← mul_assoc, hsC, hd]
    exact srcOut_noise hH hγ hp φ j rev ξ x i
  · rw [hfun, (rateF_const_mul hγ _ hF).2, ← mul_assoc, hsC, hd]
    exact srcOut_drift hH hγ hp φ j rev ξ x

/-- `‖rg‖² = r²‖g‖²` for real `r`. -/
private theorem rateF_norm_mul (r : ℝ) (g : ℂ) : ‖(r : ℂ) * g‖ ^ 2 = r ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `Re((rg)‾(rw)) = r² Re(g‾w)` for real `r`. -/
private theorem rateF_re_mul (r : ℝ) (g w : ℂ) :
    (star ((r : ℂ) * g) * ((r : ℂ) * w)).re = r ^ 2 * (star g * w).re := by
  have e : star ((r : ℂ) * g) * ((r : ℂ) * w) = ((r ^ 2 : ℝ) : ℂ) * (star g * w) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul]

/-- The drift of `h|g|⁴` at one site, written with `Z = rg`, `r² = hy`, `c = hy²`, and the drift
`D = rw + jZ/2` of (16.2) [eq:F59]. -/
private theorem rateF_point {h y r c : ℝ} (hh : 0 < h) (hy : 0 < y) (hr : r ^ 2 = h * y)
    (hc : c = h * y ^ 2) (j : ℕ) (g w : ℂ) (v : Site l → ℂ) :
    h * (-‖g‖ ^ 4 + 2 * ‖g‖ ^ 2 * (2 * (star g * w).re + ∑ i, ‖v i‖ ^ 2) +
        ∑ i, (2 * (star g * v i).re) ^ 2) =
      (-(1 + 2 * (j : ℝ)) * (‖(r : ℂ) * g‖ ^ 2) ^ 2 +
        4 * ‖(r : ℂ) * g‖ ^ 2 *
          (star ((r : ℂ) * g) * ((r : ℂ) * w + (j : ℂ) / 2 * ((r : ℂ) * g))).re +
        2 * ‖(r : ℂ) * g‖ ^ 2 * (∑ i, ‖(r : ℂ) * v i‖ ^ 2) +
        ∑ i, (2 * (star ((r : ℂ) * g) * ((r : ℂ) * v i)).re) ^ 2) / c := by
  have hD : (r : ℂ) * w + (j : ℂ) / 2 * ((r : ℂ) * g) = (r : ℂ) * (w + (j : ℂ) / 2 * g) := by
    ring
  have hg : (star g * ((j : ℂ) / 2 * g)).re = (j : ℝ) / 2 * ‖g‖ ^ 2 := by
    have e : star g * ((j : ℂ) / 2 * g) = (((j : ℝ) / 2 * ‖g‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def]
      push_cast
      rw [← Complex.conj_mul']
      ring
    rw [e, Complex.ofReal_re]
  have s1 : ∑ i, ‖(r : ℂ) * v i‖ ^ 2 = r ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => rateF_norm_mul r (v i)
  have s2 : ∑ i, (2 * (star ((r : ℂ) * g) * ((r : ℂ) * v i)).re) ^ 2 =
      (r ^ 2) ^ 2 * ∑ i, (2 * (star g * v i).re) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rateF_re_mul]
    ring
  rw [hD, rateF_re_mul, mul_add (star g), Complex.add_re, hg, s1, s2, rateF_norm_mul, hr, hc]
  have := hh.ne'
  have := hy.ne'
  field_simp
  ring

/-- The generator and the bracket rate of `F_j` in terms of `Z_j`, the drift sum and the noise
`n_i` of `Z_j`, §16.2 [sub:sources-2]. -/
private theorem rateF_formula {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : d = stateData' H0 E γ (Z, s)) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (n : Site l → Site l → ℂ)
    (hn : ∀ i, n i = -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
      ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ))) :
    genAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s =
        ∑ x, (-(1 + 2 * (j : ℝ)) * (‖srcOut d φ j rev ξ x‖ ^ 2) ^ 2 +
          4 * ‖srcOut d φ j rev ξ x‖ ^ 2 *
            (star (srcOut d φ j rev ξ x) * srcDrift d φ j rev ξ x).re +
          2 * ‖srcOut d φ j rev ξ x‖ ^ 2 * (∑ i, ‖n i x‖ ^ 2) +
          ∑ i, (2 * (star (srcOut d φ j rev ξ x) * n i x).re) ^ 2) / d.mass x ∧
      bracketAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s =
        ∑ i, (4 * ∑ x, ‖srcOut d φ j rev ξ x‖ ^ 2 *
          (star (srcOut d φ j rev ξ x) * n i x).re / d.mass x) ^ 2 := by
  obtain ⟨-, -, hm, hβ, ⟨-, -, hy⟩, -⟩ := commOps_root hH hγ hp
  rw [← hd] at hm hβ hy
  replace hy : ∀ a, 0 < d.y a := hy
  have hh : 0 < d.h := div_pos hβ hm
  set ξ' := (((Real.sqrt (1 / γ) : ℝ) : ℂ)⁻¹) • ξ with hξ'
  have hf : fOf H0 E γ (fun d' => outF d' φ j rev ξ) =
      fOf H0 E γ (fun d' => wNorm 4 d'.mass (zj d' (lipW d' φ) j rev ξ') ^ 4) := by
    funext t Y
    have h := (srcOut_dictionary (stateData' H0 E γ (Y, t))
      (by rw [rateF_state_m]; exact one_div_pos.2 hγ) φ j rev ξ ξ).1
    rw [rateF_state_m, ← hξ'] at h
    simp only [fOf, outF, h]
  have hg : genAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s =
      genAt H0 E γ (fun d' => wNorm 4 d'.mass (zj d' (lipW d' φ) j rev ξ') ^ 4) Z s := by
    unfold genAt
    rw [hf]
  have hb : bracketAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s =
      bracketAt H0 E γ (fun d' => wNorm 4 d'.mass (zj d' (lipW d' φ) j rev ξ') ^ 4) Z s := by
    unfold bracketAt
    rw [hf]
  obtain ⟨h1, h2⟩ := srcF_genAt H0 E γ Z s hH hγ hp φ j rev ξ'
  rw [hg, hb, h1, h2, ← hd]
  have hentry := fun x => rateF_entry hH hγ hp hd φ j rev ξ x
  have hr2 : ∀ x, Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := fun x =>
    Real.sq_sqrt (mul_pos hh (hy x)).le
  have hZn : ∀ x,
      (Real.sqrt (d.h * d.y x) : ℂ) * gEnt H0 E γ φ j rev ξ' x (Z, s) = srcOut d φ j rev ξ x ∧
      (∀ i, (Real.sqrt (d.h * d.y x) : ℂ) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) i = n i x) ∧
      (Real.sqrt (d.h * d.y x) : ℂ) * gen γ (gEnt H0 E γ φ j rev ξ' x) (Z, s) +
        (j : ℂ) / 2 * ((Real.sqrt (d.h * d.y x) : ℂ) * gEnt H0 E γ φ j rev ξ' x (Z, s)) =
          srcDrift d φ j rev ξ x := by
    intro x
    obtain ⟨e1, e2, e3⟩ := hentry x
    rw [← hξ'] at e1 e2 e3
    refine ⟨e1, fun i => ?_, ?_⟩
    · rw [e2 i, hn i]
      rfl
    · rw [e3, e1]
      ring
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨e1, e2, e3⟩ := hZn x
    simp only [← e1, ← e2, ← e3]
    exact rateF_point hh (hy x) (hr2 x) rfl j _ _ _
  · refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
    rw [mul_assoc]
    refine congrArg (4 * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨e1, e2, -⟩ := hZn x
    have hmc : d.mass x = d.h * d.y x ^ 2 := rfl
    rw [← e1, ← e2 i, rateF_norm_mul, rateF_re_mul, hr2, hmc]
    have := hh.ne'
    have := (hy x).ne'
    field_simp

/-! ### The response fields at a node -/

/-- At a state with the hypotheses of §16: `C` is symmetric, `∑_i |u_i|² ≤ C/u`, the covariance
of `ξ` of (14.3) [eq:F22], and `ξ = Z − u`. The constants depend on the guard only. -/
private theorem rateF_state (gp : GuardPar) (hq : 0 ≤ gp.q ∧ gp.q < 1) :
    ∃ Ku Kc : ℝ, 0 ≤ Ku ∧ 0 ≤ Kc ∧ ∀ (l : ℕ) [NeZero l] (sc : Schedule)
      (KV KJ : ℝ) (ν : ℕ) (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ)
      (G : Spatial.CellGrid l), SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d : RespData l,
      d = stateData' H0 E γ (Z, s) →
      d.Cᵀ = d.C ∧ (∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ Ku * γ) ∧
      (∀ h : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2 ≤
        Kc * γ * ∑ a, d.mass a * ‖h a‖ ^ 2) ∧
      ∀ i, d.ξ i = d.Zdir i - d.u i := by
  have h1q : 0 < 1 - gp.q := by linarith [hq.2]
  have hJ : 0 < max gp.J 1 := lt_max_of_lt_right one_pos
  set Ku := max gp.J 1 / (1 - gp.q) ^ 2 with hKu
  have hKu0 : 0 ≤ Ku := by positivity
  refine ⟨Ku, 2 / (1 - gp.q) ^ 2, hKu0, by positivity, ?_⟩
  intro l _ sc KV KJ ν H0 E γ s Z G hN d hd
  have hγ := hN.width.1
  obtain ⟨hHerm, hreal, hm, hβ, hroot, hG⟩ := commOps_root hN.sym hγ hN.dom
  rw [← hd] at hm hβ hroot hG
  have hmγ : d.m = 1 / γ := by rw [hd]; exact rateF_state_m H0 E γ (Z, s)
  have hg : RespGuard d gp.q gp.J gp.Ac gp.KV gp.K40 40 := by rw [hd]; exact hN.guard
  have hcov := noise_covariance (H := respHam' H0 Z) ⟨hHerm, hreal⟩ d hm hβ hroot hG hq hg.1
    (hg.2.1.trans (le_max_left gp.J 1))
  obtain ⟨hC, -, -, -, -, -, -, -, hdet, -⟩ :=
    resp_markov hHerm hreal d hm hβ hroot hG hq hg.1
  refine ⟨hC, fun x => ?_, fun h => ?_, (drift_matrix d hdet).1⟩
  · refine (hcov.2 x).trans_eq ?_
    rw [hmγ, hKu, div_div_eq_mul_div, div_one]
  · refine (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      ((hcov.1 h).trans_eq ?_)
    rw [hmγ, div_div_eq_mul_div, div_one]

/-! ### The two parts of the noise -/

/-- `(M diag f) z = M(fz)`. -/
private theorem rateF_mulVec_diag (M : Matrix (Site l) (Site l) ℂ) (f z : Site l → ℂ) :
    (M * diagonal f) *ᵥ z = M *ᵥ fun x => f x * z x := by
  rw [← mulVec_mulVec]
  refine congrArg (M *ᵥ ·) (funext fun x => ?_)
  rw [mulVec_diagonal]

/-- `|(M diag Z(i)) z|² = |M_xi|² |z_i|²/(𝔪c_i)` for the noise direction `Z(i)`. -/
private theorem rateF_dir (d : RespData l) (M : Matrix (Site l) (Site l) ℂ) (i : Site l)
    (hc : 0 ≤ d.m * d.mass i) (z : Site l → ℂ) (x : Site l) :
    ‖((M * diagonal (d.Zdir i)) *ᵥ z) x‖ ^ 2 =
      ‖M x i‖ ^ 2 / (d.m * d.mass i) * ‖z i‖ ^ 2 := by
  have h : ((M * diagonal (d.Zdir i)) *ᵥ z) x = M x i * (d.Zdir i i * z i) := by
    rw [rateF_mulVec_diag, mulVec, dotProduct, Finset.sum_eq_single i]
    · intro y _ hy
      simp [RespData.Zdir, hy]
    · simp
  have hZ : ‖d.Zdir i i‖ ^ 2 = 1 / (d.m * d.mass i) := by
    simp only [RespData.Zdir, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      one_pow, Real.sq_sqrt hc]
  rw [h, norm_mul, norm_mul, mul_pow, mul_pow, hZ]
  ring

/-- `(∂^aC′)_xy = (w_x − w_y)^a C′_xy` with `C′ = C` or `C*`. -/
private theorem rateF_cOp_apply (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool)
    (x y : Site l) :
    cOp d φ a rev x y = ((lipW d φ x - lipW d φ y : ℝ) : ℂ) ^ a *
      (if rev then d.Cᴴ else d.C) x y := by
  unfold cOp
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    simp only [commW, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `(∂^aC′)* = (−1)^a ∂^aC″`, `C″` in the opposite orientation. -/
private theorem rateF_cOp_adj (d : RespData l) (φ : Site l → ℝ) (a : ℕ) (rev : Bool) :
    (cOp d φ a rev)ᴴ = (-1 : ℂ) ^ a • cOp d φ a (!rev) := by
  ext x y
  rw [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, rateF_cOp_apply, rateF_cOp_apply]
  have h : star ((if rev then d.Cᴴ else d.C) y x) = (if !rev then d.Cᴴ else d.C) x y := by
    cases rev
    · simp [conjTranspose_apply]
    · simp [conjTranspose_apply]
  have e : ((lipW d φ y - lipW d φ x : ℝ) : ℂ) =
      -1 * ((lipW d φ x - lipW d φ y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [star_mul', h, star_pow, Complex.star_def, Complex.conj_ofReal, e, mul_pow]
  ring

/-- The column `i` of `∂^aC′` in `ℓ²(1/c)`: `∑_x (|(∂^aC′)_xi|²/(𝔪c_i))²/c_x ≤ J_{2a}`. -/
private theorem rateF_column (d : RespData l) (hC : d.Cᵀ = d.C) (hmass : ∀ x, 0 < d.mass x)
    (hm : 0 < d.m) {φ : Site l → ℝ} (hφ : IsLip φ) (a : ℕ) (rev : Bool) (i : Site l) :
    ∑ x, (‖cOp d φ a rev x i‖ ^ 2 / (d.m * d.mass i)) ^ 2 / d.mass x ≤ d.J (2 * a) := by
  have hsum : ∑ x, d.mass x * d.rho i x ^ (2 * (2 * a)) * d.D i x ^ 2 ≤ d.J (2 * a) :=
    le_ciSup (Finite.bddAbove_range
      (fun a' => ∑ b, d.mass b * d.rho a' b ^ (2 * (2 * a)) * d.D a' b ^ 2)) i
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) hsum
  have hsym : ‖(if rev then d.Cᴴ else d.C) x i‖ = ‖d.C i x‖ := by
    have h : d.C x i = d.C i x := congrFun (congrFun hC i) x
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, h]
    · simp only [↓reduceIte, conjTranspose_apply, norm_star]
  have hw : |lipW d φ x - lipW d φ i| ≤ d.rho i x := by
    unfold lipW RespData.rho
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (torusDist i x : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [abs_sub_comm]
    exact hφ i x
  have h1 : ‖cOp d φ a rev x i‖ ^ 2 ≤ d.rho i x ^ (2 * a) * ‖d.C i x‖ ^ 2 := by
    rw [rateF_cOp_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hsym, mul_pow,
      ← pow_mul, mul_comm a 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw _) (sq_nonneg _)
  have h0 : 0 ≤ ‖cOp d φ a rev x i‖ ^ 2 / (d.m * d.mass i) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hm.le (hmass i).le)
  have h2 : ‖cOp d φ a rev x i‖ ^ 2 / (d.m * d.mass i) ≤
      d.rho i x ^ (2 * a) * ‖d.C i x‖ ^ 2 / (d.m * d.mass i) :=
    div_le_div_of_nonneg_right h1 (mul_nonneg hm.le (hmass i).le)
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h2 2) (hmass x).le).trans_eq ?_
  have := (hmass x).ne'
  have := (hmass i).ne'
  have := hm.ne'
  unfold RespData.D
  rw [show 2 * (2 * a) = 2 * a * 2 by ring]
  field_simp
  ring

/-- The part of the noise with the white noise: in `ℓ²(1/c)`, `∑_i|b_i|²` is at most
`(∑_a C(j,a)²) K N_{≤j}` when every column of every `∂^aC′` has size at most `K`. -/
private theorem rateF_bare (d : RespData l) (hmass : ∀ x, 0 < d.mass x) (hm : 0 < d.m)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (K : ℝ)
    (hK : ∀ a ≤ j, ∀ i, Real.sqrt (∑ x,
      (‖cOp d φ a rev x i‖ ^ 2 / (d.m * d.mass i)) ^ 2 / d.mass x) ≤ K) :
    Real.sqrt (∑ x, (∑ i, ‖(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)) x‖ ^ 2) ^ 2 /
          d.mass x) ≤
      (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2) * K *
        ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ := by
  set Q := ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set f : ℕ × Site l → Site l → ℝ := fun p x =>
    ‖srcOut d φ (j - p.1) rev ξ p.2‖ ^ 2 *
      (‖cOp d φ p.1 rev x p.2‖ ^ 2 / (d.m * d.mass p.2)) with hf
  set T := Finset.range (j + 1) ×ˢ (Finset.univ : Finset (Site l)) with hT
  have hpt : ∀ x, ∑ i, ‖(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)) x‖ ^ 2 ≤
      Q * ∑ p ∈ T, f p x := by
    intro x
    have h1 : ∀ i, ‖(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
          ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)) x‖ ^ 2 ≤
        Q * ∑ a ∈ Finset.range (j + 1), f (a, i) x := by
      intro i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (rateF_sq_sum _ _ _).trans_eq (congrArg (Q * ·)
        (Finset.sum_congr rfl fun a _ => ?_))
      rw [rateF_dir d _ i (mul_pos hm (hmass i)).le, hf]
      exact mul_comm _ _
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm, hT, Finset.sum_product]
  have hcol : ∀ p ∈ T, Real.sqrt (∑ x, f p x ^ 2 / d.mass x) ≤
      ‖srcOut d φ (j - p.1) rev ξ p.2‖ ^ 2 * K := by
    intro p hp
    have hpj : p.1 ≤ j :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
    simp only [hf]
    rw [rateF_scale (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK p.1 hpj p.2) (sq_nonneg _)
  have hsum : ∑ p ∈ T, ‖srcOut d φ (j - p.1) rev ξ p.2‖ ^ 2 * K =
      K * ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ := by
    rw [← rateF_reflect j (fun a => outN d φ a rev ξ), hT, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold outN l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine (rateF_mono hmass (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hpt).trans ?_
  rw [rateF_scale hQ0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hQ0
  exact (rateF_tri hmass T f).trans ((Finset.sum_le_sum hcol).trans_eq hsum)

/-- The part of the noise with the response field: in `ℓ²(1/c)`, `∑_i|e_i|²` is at most
`(∑_a C(j,a)²) C² K N_{≤j}` when `∂^aC′ : ℓ² → ℓ^{4,c}` has norm at most `C` and
`∑_i |U_i|² ≤ K`. -/
private theorem rateF_resp (d : RespData l) (hmass : ∀ x, 0 < d.mass x) (φ : Site l → ℝ)
    (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (C K : ℝ)
    (hC : ∀ a ≤ j, ∀ v : Site l → ℂ,
      wNorm 4 d.mass (cOp d φ a rev *ᵥ v) ≤ C * Real.sqrt (l2sq v))
    (U : Site l → Site l → ℂ) (hU : ∀ x, ∑ i, ‖U i x‖ ^ 2 ≤ K) :
    Real.sqrt (∑ x, (∑ i, ‖(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (U i)) *ᵥ srcOut d φ (j - a) rev ξ)) x‖ ^ 2) ^ 2 /
          d.mass x) ≤
      (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2) * C ^ 2 * K *
        ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ := by
  set Q := ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set y : ℕ × Site l → Site l → ℂ := fun p =>
    cOp d φ p.1 rev *ᵥ fun x => U p.2 x * srcOut d φ (j - p.1) rev ξ x with hy
  set T := Finset.range (j + 1) ×ˢ (Finset.univ : Finset (Site l)) with hT
  have hpt : ∀ x, ∑ i, ‖(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (U i)) *ᵥ srcOut d φ (j - a) rev ξ)) x‖ ^ 2 ≤
      Q * ∑ p ∈ T, ‖y p x‖ ^ 2 := by
    intro x
    have h1 : ∀ i, ‖(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
          ((cOp d φ a rev * diagonal (U i)) *ᵥ srcOut d φ (j - a) rev ξ)) x‖ ^ 2 ≤
        Q * ∑ a ∈ Finset.range (j + 1), ‖y (a, i) x‖ ^ 2 := by
      intro i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rateF_mulVec_diag]
      exact rateF_sq_sum _ _ _
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm, hT, Finset.sum_product]
  have hcol : ∀ p ∈ T, Real.sqrt (∑ x, (‖y p x‖ ^ 2) ^ 2 / d.mass x) ≤
      C ^ 2 * l2sq (fun x => U p.2 x * srcOut d φ (j - p.1) rev ξ x) := by
    intro p hp
    have hpj : p.1 ≤ j :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
    have h := hC p.1 hpj fun x => U p.2 x * srcOut d φ (j - p.1) rev ξ x
    rw [← rateF_wNorm_sq hmass]
    refine (pow_le_pow_left₀ (rateF_wNorm_nonneg hmass 4 _) h 2).trans_eq ?_
    have h0 : 0 ≤ l2sq (fun x => U p.2 x * srcOut d φ (j - p.1) rev ξ x) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt h0]
  have hsum : ∑ p ∈ T, C ^ 2 * l2sq (fun x => U p.2 x * srcOut d φ (j - p.1) rev ξ x) ≤
      C ^ 2 * K * ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ := by
    rw [← rateF_reflect j (fun a => outN d φ a rev ξ), hT, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold outN l2sq
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∑ i, ‖U i x * srcOut d φ (j - a) rev ξ x‖ ^ 2 =
        (∑ i, ‖U i x‖ ^ 2) * ‖srcOut d φ (j - a) rev ξ x‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]
    rw [e]
    exact mul_le_mul_of_nonneg_right (hU x) (sq_nonneg _)
  refine (rateF_mono hmass (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hpt).trans ?_
  have e : Q * C ^ 2 * K * ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ =
      Q * (C ^ 2 * K * ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ) := by ring
  rw [rateF_scale hQ0, e]
  refine mul_le_mul_of_nonneg_left ?_ hQ0
  exact (rateF_tri hmass T fun p x => ‖y p x‖ ^ 2).trans ((Finset.sum_le_sum hcol).trans hsum)

/-- The noise splits into the part of the white noise and the part of the response. -/
private theorem rateF_split (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (hxi : ∀ i, d.ξ i = d.Zdir i - d.u i) (i : Site l) :
    (fun x => -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
          ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ)) x +
        (∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
          ((cOp d φ a rev * diagonal (if rev then star (d.u i) else d.u i)) *ᵥ
            srcOut d φ (j - a) rev ξ)) x) =
      -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
        ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ)) := by
  have hZ : star (d.Zdir i) = d.Zdir i := by
    funext x
    simp only [RespData.Zdir, Pi.star_apply]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal]
    · exact star_zero _
  have hXi : srcXi d rev i = fun x => d.Zdir i x - (if rev then star (d.u i) else d.u i) x := by
    funext x
    unfold srcXi
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, hxi i, Pi.sub_apply]
    · simp only [↓reduceIte, hxi i, star_sub, hZ, Pi.sub_apply]
  have hM : ∀ (M : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ),
      (M * diagonal (srcXi d rev i)) *ᵥ w = (M * diagonal (d.Zdir i)) *ᵥ w -
        (M * diagonal (if rev then star (d.u i) else d.u i)) *ᵥ w := by
    intro M w
    rw [hXi, ← sub_mulVec, ← Matrix.mul_sub, diagonal_sub]
  funext x
  simp only [hM, smul_sub, Finset.sum_sub_distrib, neg_sub, Pi.sub_apply, Pi.neg_apply]
  ring

/-! ### The covariance of the response field -/

/-- The covariance of (14.3) [eq:F22] tested with a product of two fields. -/
private theorem rateF_cov (d : RespData l) (hmass : ∀ a, 0 < d.mass a) (K : ℝ) (hK : 0 ≤ K)
    (hcov : ∀ h : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2 ≤
      K * ∑ a, d.mass a * ‖h a‖ ^ 2) (W Y : Site l → ℂ) :
    ∑ i, ‖∑ y, star (W y) * d.ξ i y * Y y‖ ^ 2 ≤
      K * (wNorm 4 d.mass W ^ 2 * wNorm 4 d.mass Y ^ 2) := by
  have h := hcov fun y => star (W y) * Y y / (d.mass y : ℂ)
  have e1 : ∀ i, ∑ a, (d.mass a : ℂ) * (star (W a) * Y a / (d.mass a : ℂ)) * d.ξ i a =
      ∑ y, star (W y) * d.ξ i y * Y y := fun i => by
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (d.mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hmass a).ne'
    field_simp
  have e2 : ∑ a, d.mass a * ‖star (W a) * Y a / (d.mass a : ℂ)‖ ^ 2 =
      ∑ a, ‖W a‖ ^ 2 * ‖Y a‖ ^ 2 / d.mass a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 := (hmass a).ne'
    rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hmass a), div_pow, mul_pow]
    field_simp
  simp only [e1] at h
  rw [e2] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [rateF_wNorm_sq hmass, rateF_wNorm_sq hmass]
  exact rateF_cs hmass (fun a => ‖W a‖ ^ 2) (fun a => ‖Y a‖ ^ 2)

/-- The covariance for the response field of either orientation. -/
private theorem rateF_cov_rev (d : RespData l) (hmass : ∀ a, 0 < d.mass a) (K : ℝ) (hK : 0 ≤ K)
    (hcov : ∀ h : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2 ≤
      K * ∑ a, d.mass a * ‖h a‖ ^ 2) (rev : Bool) (W Y : Site l → ℂ) :
    ∑ i, ‖∑ y, star (W y) * srcXi d rev i y * Y y‖ ^ 2 ≤
      K * (wNorm 4 d.mass W ^ 2 * wNorm 4 d.mass Y ^ 2) := by
  cases rev
  · exact rateF_cov d hmass K hK hcov W Y
  · have hs : ∀ v : Site l → ℂ, wNorm 4 d.mass (star v) = wNorm 4 d.mass v := fun v => by
      unfold wNorm
      simp only [Pi.star_apply, norm_star]
    have h := rateF_cov d hmass K hK hcov (star W) (star Y)
    rw [hs, hs] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
    have e : ∑ y, star (W y) * srcXi d true i y * Y y =
        star (∑ y, star ((star W) y) * d.ξ i y * (star Y) y) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [srcXi, ↓reduceIte, Pi.star_apply, star_mul', star_star]
    rw [e, norm_star]

/-- `⟨Z, M diag(f) Y⟩ = ∑_y (M*Z)‾_y f_y Y_y`. -/
private theorem rateF_pair (M : Matrix (Site l) (Site l) ℂ) (z f y : Site l → ℂ) :
    ∑ x, star (z x) * ((M * diagonal f) *ᵥ y) x = ∑ x, star ((Mᴴ *ᵥ z) x) * f x * y x := by
  have h : star z ⬝ᵥ (M *ᵥ fun x => f x * y x) =
      star (Mᴴ *ᵥ z) ⬝ᵥ fun x => f x * y x := by
    rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  rw [rateF_mulVec_diag]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

/-! ### The drift and the bracket -/

/-- The drift formula is at most `−(1+2j)‖Z‖⁴ + 4‖Z‖³‖D‖ + 6‖Z‖²‖S‖`, in `4,c` norms, with
`S = ∑_i|n_i|²` in `ℓ²(1/c)`. -/
private theorem rateF_drift_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (Z D : Site l → ℂ)
    (n : Site l → Site l → ℂ) (k : ℝ) :
    ∑ x, (-k * (‖Z x‖ ^ 2) ^ 2 + 4 * ‖Z x‖ ^ 2 * (star (Z x) * D x).re +
        2 * ‖Z x‖ ^ 2 * (∑ i, ‖n i x‖ ^ 2) + ∑ i, (2 * (star (Z x) * n i x).re) ^ 2) / c x ≤
      -k * wNorm 4 c Z ^ 4 + 4 * wNorm 4 c Z ^ 3 * wNorm 4 c D +
        6 * wNorm 4 c Z ^ 2 * Real.sqrt (∑ x, (∑ i, ‖n i x‖ ^ 2) ^ 2 / c x) := by
  set S : Site l → ℝ := fun x => ∑ i, ‖n i x‖ ^ 2 with hS
  have hS0 : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ wNorm 4 c Z := rateF_wNorm_nonneg hc 4 Z
  have hwD : 0 ≤ wNorm 4 c D := rateF_wNorm_nonneg hc 4 D
  have hZ : Real.sqrt (∑ x, (‖Z x‖ ^ 2) ^ 2 / c x) = wNorm 4 c Z ^ 2 :=
    (rateF_wNorm_sq hc Z).symm
  have hDn : Real.sqrt (∑ x, (‖D x‖ ^ 2) ^ 2 / c x) = wNorm 4 c D ^ 2 :=
    (rateF_wNorm_sq hc D).symm
  have hZD : ∑ x, (‖Z x‖ * ‖D x‖) ^ 2 / c x ≤ (wNorm 4 c Z * wNorm 4 c D) ^ 2 := by
    have h := rateF_cs hc (fun x => ‖Z x‖ ^ 2) (fun x => ‖D x‖ ^ 2)
    rw [hZ, hDn, ← mul_pow] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
    rw [mul_pow]
  have h2 : ∑ x, ‖Z x‖ ^ 2 * (‖Z x‖ * ‖D x‖) / c x ≤ wNorm 4 c Z ^ 3 * wNorm 4 c D := by
    refine (rateF_cs hc (fun x => ‖Z x‖ ^ 2) (fun x => ‖Z x‖ * ‖D x‖)).trans ?_
    have h3 : Real.sqrt (∑ x, (‖Z x‖ * ‖D x‖) ^ 2 / c x) ≤ wNorm 4 c Z * wNorm 4 c D :=
      (Real.sqrt_le_sqrt hZD).trans_eq (Real.sqrt_sq (mul_nonneg hw hwD))
    rw [hZ]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq ?_
    ring
  have h4 : ∑ x, ‖Z x‖ ^ 2 * S x / c x ≤
      wNorm 4 c Z ^ 2 * Real.sqrt (∑ x, S x ^ 2 / c x) := by
    refine (rateF_cs hc (fun x => ‖Z x‖ ^ 2) S).trans_eq ?_
    rw [hZ]
  have hpt : ∀ x, (-k * (‖Z x‖ ^ 2) ^ 2 + 4 * ‖Z x‖ ^ 2 * (star (Z x) * D x).re +
        2 * ‖Z x‖ ^ 2 * S x + ∑ i, (2 * (star (Z x) * n i x).re) ^ 2) / c x ≤
      -k * ((‖Z x‖ ^ 2) ^ 2 / c x) + 4 * (‖Z x‖ ^ 2 * (‖Z x‖ * ‖D x‖) / c x) +
        6 * (‖Z x‖ ^ 2 * S x / c x) := by
    intro x
    have hre : ∀ g : ℂ, |(star (Z x) * g).re| ≤ ‖Z x‖ * ‖g‖ := fun g => by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star]
    have hD : 4 * ‖Z x‖ ^ 2 * (star (Z x) * D x).re ≤
        4 * ‖Z x‖ ^ 2 * (‖Z x‖ * ‖D x‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hre _)) (by positivity)
    have hn : ∑ i, (2 * (star (Z x) * n i x).re) ^ 2 ≤ 4 * ‖Z x‖ ^ 2 * S x := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := pow_le_pow_left₀ (abs_nonneg _) (hre (n i x)) 2
      rw [sq_abs] at h
      nlinarith
    have e : -k * ((‖Z x‖ ^ 2) ^ 2 / c x) + 4 * (‖Z x‖ ^ 2 * (‖Z x‖ * ‖D x‖) / c x) +
          6 * (‖Z x‖ ^ 2 * S x / c x) =
        (-k * (‖Z x‖ ^ 2) ^ 2 + 4 * ‖Z x‖ ^ 2 * (‖Z x‖ * ‖D x‖) +
          6 * (‖Z x‖ ^ 2 * S x)) / c x := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (hc x).le
    linarith
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← rateF_wNorm_four hc]
  have h5 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 by norm_num)
  have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 6 by norm_num)
  linarith

/-- The bracket formula is at most `16(∑_a C(j,a)²) K C² ‖Z‖⁶_{4,c} ∑_{a≤j}√F_a` when `K` is the
covariance constant and `∂^aC″ : ℓ^{4/3,c} → ℓ^{4,c}` has norm at most `C` in the orientation
opposite to that of `Z`. -/
private theorem rateF_bracket (d : RespData l) (hmass : ∀ a, 0 < d.mass a) (K C : ℝ)
    (hK : 0 ≤ K)
    (hcov : ∀ h : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * h a * d.ξ j a‖ ^ 2 ≤
      K * ∑ a, d.mass a * ‖h a‖ ^ 2) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ)
    (hC : ∀ a ≤ j, ∀ v : Site l → ℂ,
      wNorm 4 d.mass (cOp d φ a (!rev) *ᵥ v) ≤ C * wNorm (4 / 3) d.mass v)
    (n : Site l → Site l → ℂ)
    (hn : ∀ i, n i = -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
      ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ))) :
    ∑ i, (4 * ∑ x, ‖srcOut d φ j rev ξ x‖ ^ 2 *
        (star (srcOut d φ j rev ξ x) * n i x).re / d.mass x) ^ 2 ≤
      16 * (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2) * K * C ^ 2 *
        wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 6 *
          ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) := by
  set Q := ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set w := wNorm 4 d.mass (srcOut d φ j rev ξ) with hw
  set f : Site l → ℂ := fun x =>
    ((‖srcOut d φ j rev ξ x‖ ^ 2 / d.mass x : ℝ) : ℂ) * srcOut d φ j rev ξ x with hf
  set Br : ℕ → Site l → ℂ := fun a i => ∑ y,
    star (((cOp d φ a rev)ᴴ *ᵥ f) y) * srcXi d rev i y * srcOut d φ (j - a) rev ξ y with hBr
  have hre : ∀ i, ∑ x, ‖srcOut d φ j rev ξ x‖ ^ 2 *
        (star (srcOut d φ j rev ξ x) * n i x).re / d.mass x =
      (∑ x, star (f x) * n i x).re := by
    intro i
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : star (f x) * n i x = ((‖srcOut d φ j rev ξ x‖ ^ 2 / d.mass x : ℝ) : ℂ) *
        (star (srcOut d φ j rev ξ x) * n i x) := by
      simp only [hf, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [e, Complex.re_ofReal_mul]
    ring
  have hBeq : ∀ i, ∑ x, star (f x) * n i x =
      -∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) * Br a i := by
    intro i
    have h1 : ∀ x, star (f x) * n i x =
        -∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) * (star (f x) *
          ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ) x) := by
      intro x
      simp only [hn, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
        Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
    simp only [h1]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.mul_sum, rateF_pair]
  have hW : ∀ a ∈ Finset.range (j + 1),
      wNorm 4 d.mass ((cOp d φ a rev)ᴴ *ᵥ f) ≤ C * w ^ 3 := by
    intro a ha
    have haj : a ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hsign : ∀ v : Site l → ℂ, wNorm 4 d.mass ((-1 : ℂ) ^ a • v) = wNorm 4 d.mass v := by
      intro v
      unfold wNorm
      simp only [Pi.smul_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [rateF_cOp_adj, smul_mulVec, hsign]
    refine (hC a haj f).trans_eq ?_
    rw [hf, rateF_dual hmass]
  have h2 : ∀ a ∈ Finset.range (j + 1), ∑ i, ‖Br a i‖ ^ 2 ≤
      K * ((C * w ^ 3) ^ 2 * Real.sqrt (outF d φ (j - a) rev ξ)) := by
    intro a ha
    refine (rateF_cov_rev d hmass K hK hcov rev _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [rateF_sqrt_outF]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (rateF_wNorm_nonneg hmass 4 _) (hW a ha) 2) (sq_nonneg _)
  have hterm : ∀ i, (4 * ∑ x, ‖srcOut d φ j rev ξ x‖ ^ 2 *
        (star (srcOut d φ j rev ξ x) * n i x).re / d.mass x) ^ 2 ≤
      16 * (Q * ∑ a ∈ Finset.range (j + 1), ‖Br a i‖ ^ 2) := by
    intro i
    have h3 : (∑ x, star (f x) * n i x).re ^ 2 ≤ ‖∑ x, star (f x) * n i x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have h4 : ‖∑ x, star (f x) * n i x‖ ^ 2 ≤
        Q * ∑ a ∈ Finset.range (j + 1), ‖Br a i‖ ^ 2 := by
      rw [hBeq i, norm_neg]
      exact rateF_sq_sum _ _ _
    rw [hre i, mul_pow]
    exact mul_le_mul (by norm_num) (h3.trans h4) (sq_nonneg _) (by norm_num)
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) hQ0)
    (show (0 : ℝ) ≤ 16 by norm_num)).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    rateF_reflect j (fun a => Real.sqrt (outF d φ a rev ξ))]
  ring

/-- (16.3) [eq:F60], third line, with errors relative to the powers in the place of `B²`: the drift
of `F_j` is at most `−(1+2j)F_j + C_j¹√F_j N_{≤j} + C(√F_j N_{≤j} + F_j^{3/4}N_{≤j}^{1/2})/√u`, the
bracket rate at most `CF_j^{3/2}∑_{d≤j}√F_d/u`. `C_j¹` depends on `K_V`, `K_J`, `j` only. These are
the forms used in (37.2) [eq:L23]. -/
theorem srcF_rate (KV KJ : ℝ) (j ν : ℕ) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev : Bool) (ξ : Site l → ℂ),
      let w := wNorm 4 d.mass (srcOut d φ j rev ξ)
      let N := ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ
      genAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s ≤
          -(1 + 2 * (j : ℝ)) * w ^ 4 + C1 * w ^ 2 * N +
            C * Real.sqrt γ * (w ^ 2 * N + w ^ 3 * Real.sqrt N) ∧
        bracketAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s ≤
          C * γ * w ^ 6 * ∑ a ∈ Finset.range (j + 1),
            Real.sqrt (outF d φ a rev ξ) := by
  set Q := ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set K := Real.sqrt (2 * max KJ 0) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨12 * Q * K + 1, by positivity, ?_⟩
  intro gp sc δ Amin hsc hq0 hq1 hjk
  obtain ⟨C0, hC0, hop⟩ := srcOp_bound gp sc δ Amin KV KJ hsc ⟨hq0, hq1⟩
  obtain ⟨CD, hCD, hdr⟩ := srcDrift_le gp sc δ Amin KV KJ hsc ⟨hq0, hq1⟩ j hjk
  obtain ⟨Ku, Kc, hKu, hKc, hst⟩ := rateF_state gp ⟨hq0, hq1⟩
  refine ⟨4 * CD + 12 * Q * C0 ^ 2 * Ku + 16 * Q * Kc * C0 ^ 2 + 1, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ rev ξ w N
  have hγ := hN.width.1.le
  obtain ⟨-, -, hm, hβ, ⟨-, -, hy⟩, -⟩ := commOps_root hN.sym hN.width.1 hN.dom
  rw [← hd] at hm hβ hy
  replace hy : ∀ a, 0 < d.y a := hy
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  obtain ⟨hCs, hu, hcov, hxi⟩ := hst l sc KV KJ ν H0 E γ s Z G hN d hd
  have hopd : ∀ (r : Bool), ∀ a ≤ j, ∀ v : Site l → ℂ,
      wNorm 4 d.mass (cOp d φ a r *ᵥ v) ≤ C0 * wNorm (4 / 3) d.mass v ∧
      wNorm 4 d.mass (cOp d φ a r *ᵥ v) ≤ C0 * Real.sqrt (l2sq v) := by
    intro r a ha v
    rw [hd]
    exact (hop l ν H0 E γ s Z G hN φ hφ r a (by omega)).2.2 v
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ w := rateF_wNorm_nonneg hmass 4 _
  have hcol : ∀ a ≤ j, ∀ i, Real.sqrt (∑ x,
      (‖cOp d φ a rev x i‖ ^ 2 / (d.m * d.mass i)) ^ 2 / d.mass x) ≤ K := by
    intro a ha i
    refine Real.sqrt_le_sqrt ((rateF_column d hCs hmass hm hφ a rev i).trans ?_)
    have h1 := moment_below d (div_pos hβ hm).le (show 2 * a ≤ ν by omega)
    have h2 : d.J 0 ≤ KJ ∧ d.J ν ≤ KJ := by
      rw [hd]
      exact hN.moments
    have := le_max_left KJ 0
    linarith [h2.1, h2.2]
  set b : Site l → Site l → ℂ := fun i => ∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
    ((cOp d φ a rev * diagonal (d.Zdir i)) *ᵥ srcOut d φ (j - a) rev ξ) with hbdef
  set e : Site l → Site l → ℂ := fun i => ∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
    ((cOp d φ a rev * diagonal (if rev then star (d.u i) else d.u i)) *ᵥ
      srcOut d φ (j - a) rev ξ) with hedef
  set n : Site l → Site l → ℂ := fun i x => -b i x + e i x with hndef
  have hn : ∀ i, n i = -(∑ a ∈ Finset.range (j + 1), (j.choose a : ℂ) •
      ((cOp d φ a rev * diagonal (srcXi d rev i)) *ᵥ srcOut d φ (j - a) rev ξ)) :=
    fun i => rateF_split d φ j rev ξ hxi i
  have hU : ∀ x, ∑ i, ‖(if rev then star (d.u i) else d.u i) x‖ ^ 2 ≤ Ku * γ := by
    intro x
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hu x)
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, Pi.star_apply, norm_star]
  obtain ⟨hgen, hbr⟩ := rateF_formula hN.sym hN.width.1 hN.dom hd φ j rev ξ n hn
  refine ⟨?_, ?_⟩
  · have hbare := rateF_bare d hmass hm φ j rev ξ K hcol
    have hresp := rateF_resp d hmass φ j rev ξ C0 (Ku * γ)
      (fun a ha v => (hopd rev a ha v).2) _ hU
    set σ := Real.sqrt (∑ x, (∑ i, ‖n i x‖ ^ 2) ^ 2 / d.mass x) with hσ
    have hσle : σ ≤ 2 * (Q * K * N) + 2 * (Q * C0 ^ 2 * (Ku * γ) * N) := by
      set Sb : Site l → ℝ := fun x => ∑ i, ‖b i x‖ ^ 2 with hSb
      set Se : Site l → ℝ := fun x => ∑ i, ‖e i x‖ ^ 2 with hSe
      have hpt : ∀ x, ∑ i, ‖n i x‖ ^ 2 ≤ 2 * Sb x + 2 * Se x := by
        intro x
        rw [hSb, hSe]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖n i x‖ ≤ ‖b i x‖ + ‖e i x‖ := by
          rw [hndef]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_neg]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖b i x‖ - ‖e i x‖)]
      have h2 := rateF_tri hmass (Finset.univ : Finset Bool)
        (fun t x => if t then 2 * Sb x else 2 * Se x)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h2
      rw [rateF_scale zero_le_two, rateF_scale zero_le_two] at h2
      refine (rateF_mono hmass (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hpt).trans
        (h2.trans (add_le_add (mul_le_mul_of_nonneg_left hbare zero_le_two)
          (mul_le_mul_of_nonneg_left hresp zero_le_two)))
    have hD : wNorm 4 d.mass (srcDrift d φ j rev ξ) ≤ CD * (Real.sqrt γ * Real.sqrt N) := by
      have h := hdr l ν H0 E γ s Z G hN φ hφ rev ξ
      rw [← hd, Real.sqrt_mul hγ] at h
      exact le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) h
    rw [hgen]
    refine (rateF_drift_le hmass (srcOut d φ j rev ξ) (srcDrift d φ j rev ξ) n
      (1 + 2 * (j : ℝ))).trans ?_
    rw [← hσ]
    have hg : γ ≤ Real.sqrt γ :=
      (Real.le_sqrt hγ hγ).2 (by nlinarith [hN.width.2])
    set g := Real.sqrt γ with hgdef
    have hg0 : 0 ≤ g := Real.sqrt_nonneg _
    set r := Real.sqrt N with hrdef
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have t1 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 4 * w ^ 3 by positivity)
    have t2 := mul_le_mul_of_nonneg_left hσle (show 0 ≤ 6 * w ^ 2 by positivity)
    have t3 : 12 * Q * C0 ^ 2 * Ku * γ * (w ^ 2 * N) ≤
        12 * Q * C0 ^ 2 * Ku * g * (w ^ 2 * N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
        (mul_nonneg (sq_nonneg _) hN0)
    have p1 : 0 ≤ g * (w ^ 2 * N) := mul_nonneg hg0 (mul_nonneg (sq_nonneg _) hN0)
    have p2 : 0 ≤ g * (w ^ 3 * r) := mul_nonneg hg0 (mul_nonneg (pow_nonneg hw _) hr0)
    have q1 : 0 ≤ (4 * CD + 16 * Q * Kc * C0 ^ 2 + 1) * (g * (w ^ 2 * N)) :=
      mul_nonneg (by positivity) p1
    have q2 : 0 ≤ (12 * Q * C0 ^ 2 * Ku + 16 * Q * Kc * C0 ^ 2 + 1) * (g * (w ^ 3 * r)) :=
      mul_nonneg (by positivity) p2
    have q3 : 0 ≤ w ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
    change -(1 + 2 * (j : ℝ)) * w ^ 4 + 4 * w ^ 3 * wNorm 4 d.mass (srcDrift d φ j rev ξ) +
      6 * w ^ 2 * σ ≤ _
    linarith
  · rw [hbr]
    refine (rateF_bracket d hmass (Kc * γ) C0 (mul_nonneg hKc hγ) hcov φ j rev ξ
      (fun a ha v => (hopd (!rev) a ha v).1) n hn).trans ?_
    have hS : 0 ≤ ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hC : 16 * Q * Kc * C0 ^ 2 ≤
        4 * CD + 12 * Q * C0 ^ 2 * Ku + 16 * Q * Kc * C0 ^ 2 + 1 := by
      have h1 : 0 ≤ 12 * Q * C0 ^ 2 * Ku := by positivity
      linarith
    have e : 16 * Q * (Kc * γ) * C0 ^ 2 * w ^ 6 *
          ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) =
        16 * Q * Kc * C0 ^ 2 * γ * w ^ 6 *
          ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) := by ring
    change 16 * Q * (Kc * γ) * C0 ^ 2 * w ^ 6 *
      ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) ≤ _
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hγ) (pow_nonneg hw _)) hS

/-- (16.3) [eq:F60], third line, under provisional ceilings `N_d ≤ H_dB`, `F_d ≤ H_dB²`, `d ≤ j`:
the drift error is at most `CB²/√u` and the bracket rate at most `CB⁴/u`. -/
theorem srcF_rate_ceil (KV KJ : ℝ) (j ν : ℕ) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∀ H : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ →
    ∀ (rev : Bool) (ξ : Site l → ℂ) (B : ℝ), 0 ≤ B →
      (∀ a ≤ j, outN d φ a rev ξ ≤ H a * B ∧
        outF d φ a rev ξ ≤ H a * B ^ 2) →
      genAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s ≤
          -(1 + 2 * (j : ℝ)) * outF d φ j rev ξ +
            C1 * Real.sqrt (outF d φ j rev ξ) *
              (∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ) +
            C * Real.sqrt γ * B ^ 2 ∧
        bracketAt H0 E γ (fun d' => outF d' φ j rev ξ) Z s ≤ C * γ * B ^ 4 := by
  obtain ⟨C1, hC1, h⟩ := srcF_rate KV KJ j ν hν
  refine ⟨C1, hC1, fun gp sc δ Amin hsc hq0 hq1 hjk H => ?_⟩
  obtain ⟨C, hC, hr⟩ := h gp sc δ Amin hsc hq0 hq1 hjk
  set A1 := ∑ a ∈ Finset.range (j + 1), |H a| with hA1
  set A2 := ∑ a ∈ Finset.range (j + 1), Real.sqrt |H a| with hA2
  have hA10 : 0 ≤ A1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA20 : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  set h1 := Real.sqrt |H j| with hh1
  have h10 : 0 ≤ h1 := Real.sqrt_nonneg _
  set K := 3 / 2 * h1 * A1 + |H j| / 2 + |H j| * h1 * A2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C * (K + 1), by positivity, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ rev ξ B hB hceil
  have hγ := hN.width.1.le
  obtain ⟨-, -, hm, hβ, ⟨-, -, hy⟩, -⟩ := commOps_root hN.sym hN.width.1 hN.dom
  rw [← hd] at hm hβ hy
  replace hy : ∀ a, 0 < d.y a := hy
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  obtain ⟨hdr, hbr⟩ := hr l H0 E γ s Z G hN d hd φ hφ rev ξ
  set w := wNorm 4 d.mass (srcOut d φ j rev ξ) with hwdef
  set N := ∑ a ∈ Finset.range (j + 1), outN d φ a rev ξ with hNdef
  have hw : 0 ≤ w := rateF_wNorm_nonneg hmass 4 _
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNle : N ≤ A1 * B := by
    rw [hNdef, hA1, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    exact (hceil a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hB)
  have hFle : ∀ a ∈ Finset.range (j + 1), outF d φ a rev ξ ≤ |H a| * B ^ 2 := fun a ha =>
    (hceil a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hFsum : ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) ≤ A2 * B := by
    rw [hA2, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    refine (Real.sqrt_le_sqrt (hFle a ha)).trans_eq ?_
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hB]
  have hF4 : outF d φ j rev ξ = w ^ 4 := rfl
  have hF2 : Real.sqrt (outF d φ j rev ξ) = w ^ 2 := by
    rw [hwdef]
    exact rateF_sqrt_outF d φ j rev ξ
  have hw4 : w ^ 4 ≤ |H j| * B ^ 2 := hF4 ▸ hFle j (Finset.self_mem_range_succ j)
  have hw2 : w ^ 2 ≤ h1 * B := by
    rw [← hF2]
    refine (Real.sqrt_le_sqrt (hFle j (Finset.self_mem_range_succ j))).trans_eq ?_
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hB]
  have hwN : w ^ 2 * N ≤ h1 * A1 * B ^ 2 := by
    refine (mul_le_mul hw2 hNle hN0 (mul_nonneg h10 hB)).trans_eq ?_
    ring
  have hw3 : w ^ 3 * Real.sqrt N ≤ (w ^ 4 + w ^ 2 * N) / 2 := by
    have h2 := Real.sq_sqrt hN0
    have h3 : 0 ≤ w ^ 2 * (w - Real.sqrt N) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  have hsum : w ^ 2 * N + w ^ 3 * Real.sqrt N ≤ K * B ^ 2 := by
    have h2 : 0 ≤ |H j| * h1 * A2 * B ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) h10) hA20) (sq_nonneg _)
    rw [hK]
    linarith
  have hsix : w ^ 6 * ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ) ≤
      K * B ^ 4 := by
    have h2 : w ^ 6 ≤ |H j| * B ^ 2 * (h1 * B) := by
      rw [show w ^ 6 = w ^ 4 * w ^ 2 by ring]
      exact mul_le_mul hw4 hw2 (sq_nonneg _) (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have h3 : |H j| * h1 * A2 ≤ K := by
      have h4 : 0 ≤ 3 / 2 * h1 * A1 + |H j| / 2 := by positivity
      rw [hK]
      linarith
    refine (mul_le_mul h2 hFsum (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (mul_nonneg h10 hB))).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (by positivity))
    ring
  have hK1 : K ≤ K + 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hF2, hF4]
    refine hdr.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hK1
      (sq_nonneg _))) (mul_nonneg hC.le (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  · refine hbr.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hsix.trans (mul_le_mul_of_nonneg_right hK1
      (by positivity : (0 : ℝ) ≤ B ^ 4))) (mul_nonneg hC.le hγ)
    calc C * γ * w ^ 6 * ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ)
        = C * γ * (w ^ 6 * ∑ a ∈ Finset.range (j + 1), Real.sqrt (outF d φ a rev ξ)) := by
          ring
      _ ≤ C * γ * ((K + 1) * B ^ 4) := h2
      _ = C * (K + 1) * γ * B ^ 4 := by ring

end AndersonEdge
