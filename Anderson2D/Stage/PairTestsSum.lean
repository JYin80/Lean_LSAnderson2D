module

public import Anderson2D.Stage.PairTestsSample

/-!
# The sums over the cells and the brackets of the pair tests

The bracket step of §14.9. For two fixed lists of draws the increment of the bilinear form of
`D_sC_sD_s` in a noise direction is a pairing with the field `ξ = 𝒮Z`, whose covariance is at most
`C²/K` in `L²(c)`. The mean of the bracket rate over the comparison law is a sum over the cells of
products of the norms `U_L(x)U_L(y)`. The file contains the two bounds of (14.21) [wa:sum], the
bracket on a pair of rectangles, the bracket for the global bound, and the lower bounds of the prior
probability with these brackets.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The covariance of the noise and the bracket rate -/

section Rate

/-- The covariance of the field noise `ξ = 𝒮Z`, §14.9: if `‖𝒮‖_{L²(c)} ≤ C₀`, then
`Σ_j|Σ_aφ_aξ(j)_a|² ≤ C₀²K^{−1}Σ_a|φ_a|²/c_a`. -/
theorem pair_cov {d : RespData l} {C₀ : ℝ} (hc : ∀ a, 0 < d.mass a) (hm : 0 < d.m)
    (h : L2cLe d.mass d.S C₀) (φ : Site l → ℂ) :
    ∑ j, ‖∑ a, φ a * d.ξ j a‖ ^ 2 ≤ C₀ ^ 2 / d.m * ∑ a, ‖φ a‖ ^ 2 / d.mass a := by
  set r : Site l → ℂ := fun j => ∑ a, φ a * d.S a j with hr
  set T := ∑ j, ‖r j‖ ^ 2 / d.mass j with hT
  set P := ∑ a, ‖φ a‖ ^ 2 / d.mass a with hP
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hξ : ∀ j a, d.ξ j a = d.S a j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
    intro j a
    simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j]
    simp
  have e1 : ∀ j, ‖∑ a, φ a * d.ξ j a‖ ^ 2 = ‖r j‖ ^ 2 / d.mass j / d.m := fun j => by
    have hmj := mul_pos hm (hc j)
    have e : ∑ a, φ a * d.ξ j a = r j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
      rw [hr, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [hξ]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
      one_pow, Real.sq_sqrt hmj.le]
    have := (hc j).ne'
    field_simp
  set f : Site l → ℂ := fun j => (starRingEnd ℂ) (r j) / (d.mass j : ℂ) with hf
  have hf2 : ∑ a, d.mass a * ‖f a‖ ^ 2 = T := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have := (hc a).ne'
    rw [hf]
    simp only [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hc a).le]
    field_simp
  have e2 : (T : ℂ) = ∑ a, φ a * (d.S *ᵥ f) a := by
    have e3 : ∑ a, φ a * (d.S *ᵥ f) a = ∑ j, r j * f j := by
      simp only [mulVec, dotProduct, Finset.mul_sum, hr, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e3, hT]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf, ← mul_div_assoc, Complex.mul_conj']
  have hS := h f
  rw [hf2] at hS
  have e4 : T ^ 2 ≤ P * (C₀ ^ 2 * T) := by
    have h1 : T ≤ ∑ a, (‖φ a‖ / Real.sqrt (d.mass a)) *
        (Real.sqrt (d.mass a) * ‖(d.S *ᵥ f) a‖) := by
      calc T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hT0]
        _ ≤ ∑ a, ‖φ a * (d.S *ᵥ f) a‖ := by rw [e2]; exact norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun a _ => by
            have := (Real.sqrt_pos.2 (hc a)).ne'
            rw [norm_mul]; field_simp
    calc T ^ 2 ≤ (∑ a, (‖φ a‖ / Real.sqrt (d.mass a)) *
          (Real.sqrt (d.mass a) * ‖(d.S *ᵥ f) a‖)) ^ 2 := pow_le_pow_left₀ hT0 h1 2
      _ ≤ (∑ a, (‖φ a‖ / Real.sqrt (d.mass a)) ^ 2) *
          ∑ a, (Real.sqrt (d.mass a) * ‖(d.S *ᵥ f) a‖) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = P * ∑ a, d.mass a * ‖(d.S *ᵥ f) a‖ ^ 2 := by
          congr 1
          · exact Finset.sum_congr rfl fun a _ => by rw [div_pow, Real.sq_sqrt (hc a).le]
          · exact Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hc a).le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hS hP0
  have e5 : T ≤ C₀ ^ 2 * P := by
    rcases hT0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      calc T * T = T ^ 2 := (sq T).symm
        _ ≤ _ := e4
        _ = _ := by ring
  calc _ = T / d.m := by rw [hT, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => e1 j
    _ ≤ C₀ ^ 2 * P / d.m := by gcongr
    _ = _ := by ring

/-- The vector `C_sD_sx` of §14.9. -/
def pair_img (d₀ d : RespData l) (x : Site l → ℂ) : Site l → ℂ :=
  d.C *ᵥ (ratioDiag d₀ d *ᵥ x)

/-- The bracket rate of §14.9 at the state `d` for two fixed lists of draws: the sum over the noise
directions `j` of the squared increments `Z·Y'ᵀD_sN(j)D_sX`, `N(j) = −C[ξ(j)]C`, for the averages
`X, Y'` of the lists in the frozen mass `c⁰`. -/
def pair_rate {N m : ℕ} (d₀ d : RespData l) (Z : ℝ)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) : ℝ :=
  ∑ j, ‖pair_val d₀.mass ((Z : ℂ) • (ratioDiag d₀ d * d.Nxi j * ratioDiag d₀ d)) w‖ ^ 2

/-- The density `|C_sD_sx|²/c + 3(K/m)∫g_x(z)D_{·z}dc⁰_z` that bounds the mean of `|C_sD_sX|²/c`
over the comparison law, §14.9. -/
def pair_dns (d₀ d : RespData l) (m : ℕ) (x : Site l → ℂ) (a : Site l) : ℝ :=
  ‖pair_img d₀ d x a‖ ^ 2 / d.mass a +
    ∑ z, 3 * (d.m / m) * (d₀.mass z * pair_g d₀.mass x z) * d.D a z

variable {d₀ d : RespData l}

/-- The bracket rate is nonnegative. -/
theorem pair_rate_nonneg {N m : ℕ} (d₀ d : RespData l) (Z : ℝ)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) : 0 ≤ pair_rate d₀ d Z w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The increment in the noise direction `j` as a pairing with the field `ξ(j)`:
`yᵀD_sN(j)D_sx = −Σ_a(CD_sy)_a(CD_sx)_aξ(j)_a`. -/
theorem pair_noise_form (hs : ∀ a b, d.C a b = d.C b a) (x y : Site l → ℂ) (j : Site l) :
    y ⬝ᵥ ((ratioDiag d₀ d * d.Nxi j * ratioDiag d₀ d) *ᵥ x) =
      -∑ a, pair_img d₀ d y a * pair_img d₀ d x a * d.ξ j a := by
  have e1 : (ratioDiag d₀ d * d.Nxi j * ratioDiag d₀ d) *ᵥ x =
      -(ratioDiag d₀ d *ᵥ (d.C *ᵥ (diagonal (d.ξ j) *ᵥ pair_img d₀ d x))) := by
    simp only [RespData.Nxi, Matrix.mul_neg, Matrix.neg_mul, neg_mulVec, pair_img, mulVec_mulVec,
      Matrix.mul_assoc]
  have hC : d.Cᵀ = d.C := by ext a b; exact hs b a
  have hD : (ratioDiag d₀ d)ᵀ = ratioDiag d₀ d := diagonal_transpose _
  have e2 : ∀ v : Site l → ℂ, y ⬝ᵥ (ratioDiag d₀ d *ᵥ (d.C *ᵥ v)) = pair_img d₀ d y ⬝ᵥ v := by
    intro v
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, hC, hD]
    rfl
  rw [e1, dotProduct_neg, e2]
  congr 1
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The bracket rate for two fixed lists:
at most `Z²C₀²K^{−1}Σ_a|CD_sX|_a²|CD_sY'|_a²/c_a`. -/
theorem pair_rate_le {N m : ℕ} {C₀ : ℝ} (h : RootState d) (hS : L2cLe d.mass d.S C₀) (Z : ℝ)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) :
    pair_rate d₀ d Z w ≤ Z ^ 2 * (C₀ ^ 2 / d.m) *
      ∑ a, ‖pair_img d₀ d (pair_mean d₀.mass w.1) a‖ ^ 2 *
        ‖pair_img d₀ d (pair_mean d₀.mass w.2) a‖ ^ 2 / d.mass a := by
  obtain ⟨-, hc, hs, -⟩ := pair_ward d h
  have e : pair_rate d₀ d Z w = Z ^ 2 * ∑ j, ‖∑ a, pair_img d₀ d (pair_mean d₀.mass w.2) a *
      pair_img d₀ d (pair_mean d₀.mass w.1) a * d.ξ j a‖ ^ 2 := by
    rw [pair_rate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pair_val, smul_mulVec, dotProduct_smul, pair_noise_form hs, norm_smul, norm_neg, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pair_cov hc h.2.1 hS _).trans (le_of_eq ?_)) (sq_nonneg _)
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow]; ring

/-- The density of `pair_dns` is nonnegative. -/
theorem pair_dns_nonneg (h0 : RootState d₀) (h : RootState d) (m : ℕ) (x : Site l → ℂ)
    (a : Site l) : 0 ≤ pair_dns d₀ d m x a := by
  have hc0 := (pair_ward d₀ h0).2.1
  have hc := (pair_ward d h).2.1
  have hm := h.2.1
  refine add_nonneg (div_nonneg (sq_nonneg _) (hc a).le) (Finset.sum_nonneg fun z _ => ?_)
  have h1 := pair_g_nonneg (c := d₀.mass) (x := x) z
  have h2 := (pair_D_symm h a z).2
  have h3 := (hc0 z).le
  positivity

/-- §14.9: the mean of `|C_sD_sX|²` over the comparison law of one list is at most `c` times
`pair_dns`. The factor `3` bounds `c_zD_s(z)²/c⁰_z` for `1/2 ≤ y ≤ 3/2`. -/
theorem pair_img_second {N m : ℕ} (h0 : RootState d₀) (h : RootState d) (hmm : d₀.m = d.m)
    (hy0 : ∀ z, 1 / 2 ≤ d₀.y z) (hy : ∀ z, d.y z ≤ 3 / 2) (hm : 0 < m)
    {x : Site l → ℂ} (hx : wNorm (4 / 3) d₀.mass x ≤ 1)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens d₀.mass x z) ∈ Finset.Icc (-(N : ℤ)) N) (a : Site l) :
    ∑ w : Fin m → Pair_Label l N, pair_pi (pair_cmp d₀.mass x) m w *
      ‖pair_img d₀ d (pair_mean d₀.mass w) a‖ ^ 2 ≤ d.mass a * pair_dns d₀ d m x a := by
  have hc0 := (pair_ward d₀ h0).2.1
  obtain ⟨hyp, hc, -⟩ := pair_ward d h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set v : Site l → ℂ := fun z => d.C a z * (pair_ratio d₀ d z : ℂ) with hv
  have e : ∀ u, pair_img d₀ d u a = v ⬝ᵥ u := fun u => by
    simp only [pair_img, mulVec, dotProduct, hv]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show (∑ i, ratioDiag d₀ d z i * u i) = (ratioDiag d₀ d *ᵥ u) z from rfl, pair_ratio_apply]
    ring
  simp only [e]
  refine (pair_mean_second hc0 hx hb hm v).trans ?_
  have hca := hc a
  rw [pair_dns, mul_add, mul_div_cancel₀ _ hca.ne', e]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hg := pair_g_nonneg (c := d₀.mass) (x := x) z
  have hD := (pair_D_symm h a z).2
  obtain ⟨p, q, r⟩ := pair_ratio_four h0 h hmm z
  -- `c_zD(z)² ≤ 3c⁰_z`
  have h3 : d.mass z * pair_ratio d₀ d z ^ 2 ≤ 3 * d₀.mass z := by
    rw [q, RespData.mass, RespData.mass, RespData.h, RespData.h, hmm]
    have b0 := h0.1
    have b1 := h.1
    have b2 := h.2.1
    have y1 := hyp z
    have y2 := hy0 z
    have y3 := hy z
    have e1 : d.β / d.m * d.y z ^ 2 * (d₀.β * d₀.y z / (d.β * d.y z)) =
        d₀.β / d.m * (d.y z * d₀.y z) := by field_simp
    have e2 : 3 * (d₀.β / d.m * d₀.y z ^ 2) = d₀.β / d.m * (3 * d₀.y z ^ 2) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have hvz : ‖v z‖ ^ 2 = d.m * d.mass a * d.D a z * (d.mass z * pair_ratio d₀ d z ^ 2) := by
    rw [hv]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg p.le]
    rw [pair_C_sq h]; ring
  rw [hvz]
  have hm0 := h.2.1
  calc _ ≤ (m : ℝ)⁻¹ * (d.m * d.mass a * d.D a z * (3 * d₀.mass z) * pair_g d₀.mass x z) := by
        gcongr
    _ = _ := by field_simp

/-- §14.9, the mean of the bracket rate over the comparison law of the two independent lists: at
most `Z²C₀²K^{−1}∫φ_xφ_ydc` for the densities `φ` of `pair_dns`. -/
theorem pair_rate_mean {N m : ℕ} {C₀ : ℝ} (h0 : RootState d₀) (h : RootState d)
    (hmm : d₀.m = d.m) (hy0 : ∀ z, 1 / 2 ≤ d₀.y z) (hy : ∀ z, d.y z ≤ 3 / 2)
    (hS : L2cLe d.mass d.S C₀) (hm : 0 < m) (Z : ℝ) {x y : Site l → ℂ}
    (hx : wNorm (4 / 3) d₀.mass x ≤ 1) (hy' : wNorm (4 / 3) d₀.mass y ≤ 1)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens d₀.mass x z) ∈ Finset.Icc (-(N : ℤ)) N)
    (hb' : ∀ z, y z ≠ 0 → pair_bin (pair_dens d₀.mass y z) ∈ Finset.Icc (-(N : ℤ)) N) :
    ∑ w, pair_cmp2 N m d₀.mass x y w * pair_rate d₀ d Z w ≤ Z ^ 2 * (C₀ ^ 2 / d.m) *
      ∑ a, d.mass a * pair_dns d₀ d m x a * pair_dns d₀ d m y a := by
  have hc0 := (pair_ward d₀ h0).2.1
  have hc := (pair_ward d h).2.1
  have hpi : ∀ {u : Site l → ℂ}, wNorm (4 / 3) d₀.mass u ≤ 1 →
      (∀ z, u z ≠ 0 → pair_bin (pair_dens d₀.mass u z) ∈ Finset.Icc (-(N : ℤ)) N) →
      ∀ w : Fin m → Pair_Label l N, 0 ≤ pair_pi (pair_cmp d₀.mass u) m w := fun h1 h2 w =>
    pair_pi_nonneg (pair_cmp_law hc0 h1 h2).1 w
  have hw : ∀ w, 0 ≤ pair_cmp2 N m d₀.mass x y w := fun w =>
    mul_nonneg (hpi hx hb _) (hpi hy' hb' _)
  have hm0 := h.2.1
  calc _ ≤ ∑ w, pair_cmp2 N m d₀.mass x y w * (Z ^ 2 * (C₀ ^ 2 / d.m) *
        ∑ a, ‖pair_img d₀ d (pair_mean d₀.mass w.1) a‖ ^ 2 *
          ‖pair_img d₀ d (pair_mean d₀.mass w.2) a‖ ^ 2 / d.mass a) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pair_rate_le h hS Z w) (hw w)
    _ = Z ^ 2 * (C₀ ^ 2 / d.m) * ∑ a, (∑ w, pair_cmp2 N m d₀.mass x y w *
          (‖pair_img d₀ d (pair_mean d₀.mass w.1) a‖ ^ 2 *
            ‖pair_img d₀ d (pair_mean d₀.mass w.2) a‖ ^ 2)) / d.mass a := by
        simp only [Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        have e := pair_two_mul (pair_pi (pair_cmp (N := N) d₀.mass x) m)
          (fun w => ‖pair_img d₀ d (pair_mean d₀.mass w) a‖ ^ 2)
          (pair_pi (pair_cmp (N := N) d₀.mass y) m)
          (fun w => ‖pair_img d₀ d (pair_mean d₀.mass w) a‖ ^ 2)
        have h1 := pair_img_second (d := d) h0 h hmm hy0 hy hm hx hb a
        have h2 := pair_img_second (d := d) h0 h hmm hy0 hy hm hy' hb' a
        have h3 : 0 ≤ ∑ w : Fin m → Pair_Label l N, pair_pi (pair_cmp d₀.mass y) m w *
            ‖pair_img d₀ d (pair_mean d₀.mass w) a‖ ^ 2 :=
          Finset.sum_nonneg fun w _ => mul_nonneg (hpi hy' hb' w) (sq_nonneg _)
        have h4 := pair_dns_nonneg h0 h m x a
        have hca := hc a
        rw [div_le_iff₀ hca]
        calc _ = _ := e
          _ ≤ (d.mass a * pair_dns d₀ d m x a) * (d.mass a * pair_dns d₀ d m y a) :=
              mul_le_mul h1 h2 h3 (by positivity)
          _ = _ := by ring

end Rate

/-! ### The norms `U_L` and the low moment -/

section Cells

variable {d₀ d : RespData l} {C₀ a M δ ζ b CM CL A : ℝ} {k : ℕ}

/-- `U_L(f) = (∫_Lf²dc)^{1/2}`, the norm of a density on a cell `L`, §14.9. -/
def pair_U (d : RespData l) (L : Finset (Site l)) (f : Site l → ℝ) : ℝ :=
  Real.sqrt (∑ a ∈ L, d.mass a * f a ^ 2)

/-- The low moment of §14.9: `sup_x∫(1 + ρ_xz)⁸e^{4(δ₁ζρ_xz)^b}D_xz²dc_z ≤ C_L`. -/
def Pair_Low (d : RespData l) (δ ζ b CL : ℝ) : Prop :=
  ∀ x, ∑ z, d.mass z * ((1 + d.rho x z) ^ 8 * Real.exp (4 * (δ * ζ * d.rho x z) ^ b)) *
    d.D x z ^ 2 ≤ CL

/-- `U_L ≥ 0`. -/
theorem pair_U_nonneg (d : RespData l) (L : Finset (Site l)) (f : Site l → ℝ) :
    0 ≤ pair_U d L f := Real.sqrt_nonneg _

/-- `U_L(f)` as the `ℓ²` norm of the vector `√c f` on `L`. -/
theorem pair_U_eq (hc : ∀ a, 0 < d.mass a) (L : Finset (Site l)) (f : Site l → ℝ) :
    pair_U d L f = wNorm 2 d.mass
      (restr L *ᵥ fun a => ((Real.sqrt (d.mass a) * f a : ℝ) : ℂ)) := by
  rw [← Real.sqrt_sq (pair_w_nonneg 2 hc _), pair_w_two_sq, pair_U,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
  congr 1
  have e2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ L), ‖(restr L *ᵥ fun a =>
      ((Real.sqrt (d.mass a) * f a : ℝ) : ℂ)) x‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [pair_restr_apply, ite_eq_right (Finset.mem_filter.1 hx).2]; simp
  rw [e2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [pair_restr_apply, ite_eq_left hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (hc x).le]

/-- Minkowski for `U_L`: `U_L(f + Σ_zt_zg_z) ≤ U_L(f) + Σ_zt_zU_L(g_z)` for `t_z ≥ 0`. -/
theorem pair_U_add {ι : Type*} [Fintype ι] (hc : ∀ a, 0 < d.mass a) (L : Finset (Site l))
    (f : Site l → ℝ) (t : ι → ℝ) (ht : ∀ z, 0 ≤ t z) (g : ι → Site l → ℝ) :
    pair_U d L (fun a => f a + ∑ z, t z * g z a) ≤ pair_U d L f + ∑ z, t z * pair_U d L (g z) := by
  simp only [pair_U_eq hc]
  have e : (fun a => ((Real.sqrt (d.mass a) * (f a + ∑ z, t z * g z a) : ℝ) : ℂ)) =
      (fun a => ((Real.sqrt (d.mass a) * f a : ℝ) : ℂ)) +
        ∑ z, (t z : ℂ) • fun a => ((Real.sqrt (d.mass a) * g z a : ℝ) : ℂ) := by
    funext a
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, mulVec_add, mulVec_sum]
  refine (pair_w_add (by norm_num) hc _ _).trans (add_le_add le_rfl
    ((pair_w_sum (by norm_num) hc _ _).trans (Finset.sum_le_sum fun z _ => le_of_eq ?_)))
  rw [mulVec_smul, pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg (ht z)]

/-- `U_L(|v|²/c) = ‖1_Lv‖²_{4,c}`. -/
theorem pair_U_sq (hc : ∀ a, 0 < d.mass a) (L : Finset (Site l)) (v : Site l → ℂ) :
    pair_U d L (fun a => ‖v a‖ ^ 2 / d.mass a) = wNorm 4 d.mass (restr L *ᵥ v) ^ 2 := by
  have h0 := pair_w_nonneg 4 hc (restr L *ᵥ v)
  rw [pair_U, Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun a _ =>
    mul_nonneg (hc a).le (sq_nonneg _)) (sq_nonneg _), ← pow_mul, pair_w_four_pow hc,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
  have e2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ L), ‖(restr L *ᵥ v) x‖ ^ 4 / d.mass x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [pair_restr_apply, ite_eq_right (Finset.mem_filter.1 hx).2]; simp
  rw [e2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := (hc x).ne'
  rw [pair_restr_apply, ite_eq_left hx]
  field_simp

/-- `∫fg dc ≤ Σ_LU_L(f)U_L(g)` over the cells of a partition. -/
theorem pair_U_mul {κ : Type*} [DecidableEq κ] (hc : ∀ a, 0 < d.mass a) (cell : Site l → κ)
    (f g : Site l → ℝ) : ∑ a, d.mass a * f a * g a ≤
      ∑ i ∈ Finset.univ.image cell,
        pair_U d (pair_cell cell i) f * pair_U d (pair_cell cell i) g := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image cell)
    (g := cell) (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ z))]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : Finset.univ.filter (fun z => cell z = i) = pair_cell cell i := by
    ext z; simp [pair_mem_cell]
  rw [e]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (pair_cell cell i)
    (fun a => Real.sqrt (d.mass a) * f a) (fun a => Real.sqrt (d.mass a) * g a)
  simp only [mul_pow, Real.sq_sqrt (hc _).le] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  linear_combination (-(f a * g a)) * Real.mul_self_sqrt (hc a).le

/-- The norm of `pair_dns` on a cell, §14.9: the mean part `‖1_LCD_sx‖²_{4,c}` and the covariance
part, by Minkowski over the input sites. -/
theorem pair_U_dns (h0 : RootState d₀) (h : RootState d) (m : ℕ) (x : Site l → ℂ)
    (L : Finset (Site l)) : pair_U d L (pair_dns d₀ d m x) ≤
      wNorm 4 d.mass (restr L *ᵥ pair_img d₀ d x) ^ 2 +
        ∑ z, 3 * (d.m / m) * (d₀.mass z * pair_g d₀.mass x z) * pair_U d L (fun a => d.D a z) := by
  have hc0 := (pair_ward d₀ h0).2.1
  have hc := (pair_ward d h).2.1
  have hm := h.2.1
  rw [← pair_U_sq hc]
  refine pair_U_add hc L _ (fun z => 3 * (d.m / m) * (d₀.mass z * pair_g d₀.mass x z))
    (fun z => ?_) (fun z a => d.D a z)
  have h1 := pair_g_nonneg (c := d₀.mass) (x := x) z
  have h3 := (hc0 z).le
  positivity

/-- `L₁` is monotone. -/
theorem pair_L_mono {σ r t : ℝ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hb : 0 ≤ b) (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (h : t ≤ r) : pair_L δ ζ b σ t ≤ pair_L δ ζ b σ r := by
  have h1 : 0 ≤ 1 + r := by linarith
  unfold pair_L
  gcongr

/-- The input of the first bound of (14.21) [wa:sum]: for every input site `z`,
`Σ_LL₁(ρ_{zL})²‖1_LD_{·z}‖_{L²(c)} ≤ (2592C_L)^{1/2}`, by Cauchy–Schwarz over the cells with the
extra factor `(1 + ρ)^{−2}`. -/
theorem Pair_State.pair_low_cells (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    (hL : Pair_Low d δ ζ b CL) {cell : Site l → ℕ × ℕ} (T : Pair_Cells d cell 144) (z : Site l) :
    ∑ i ∈ Finset.univ.image cell, pair_L δ ζ b (pair_sig b) (rhoPair d {z} (pair_cell cell i)) ^ 2 *
      pair_U d (pair_cell cell i) (fun a => d.D a z) ≤ Real.sqrt (2592 * CL) := by
  have hh : 0 < d.h := div_pos S.root.1 S.root.2.1
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  obtain ⟨p1, p2, p3, p4, p5⟩ := P.pair_basic
  set T0 := Finset.univ.image cell with hT0
  set r : ℕ × ℕ → ℝ := fun i => rhoPair d {z} (pair_cell cell i) with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => pair_rhoPair_nonneg d _ _
  set L1 : ℕ × ℕ → ℝ := fun i => pair_L δ ζ b (pair_sig b) (r i) with hL1
  have hsum : ∑ i ∈ T0, 1 / (1 + r i) ^ 4 ≤ 18 * 144 :=
    pair_cell_sum d (by norm_num : (0 : ℝ) ≤ 144) T.geom hh (Finset.singleton_nonempty z)
      (fun u hu v hv => by
        rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv, pair_rho_self]
        exact zero_le_one)
  have hmom : ∑ i ∈ T0, ((1 + r i) * L1 i) ^ 4 *
      pair_U d (pair_cell cell i) (fun a => d.D a z) ^ 2 ≤ CL := by
    refine le_trans ?_ (hL z)
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T0)
      (g := cell) (fun z _ => Finset.mem_image_of_mem _ (Finset.mem_univ z))]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : Finset.univ.filter (fun z => cell z = i) = pair_cell cell i := by
      ext z; simp [pair_mem_cell]
    rw [e, pair_U, Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 : r i ≤ d.rho z u := pair_rhoPair_le d (Finset.mem_singleton_self z) hu
    have h2 := pair_L_mono (b := b) (σ := pair_sig b) P.δ_pos.le P.ζ_nonneg P.b_pos.le p3.le
      (hr0 i) h1
    have h3 := pair_L_pow_four (b := b) P.δ_pos.le P.ζ_nonneg p4.le (pair_rho_nonneg d z u)
    have h4 : 1 ≤ L1 i := P.pair_one_le_L (hr0 i)
    have h5 : ((1 + r i) * L1 i) ^ 4 ≤ (1 + d.rho z u) ^ 8 *
        Real.exp (4 * (δ * ζ * d.rho z u) ^ b) := by
      refine le_trans (pow_le_pow_left₀ ?_ (mul_le_mul (by linarith) h2 (by linarith) ?_) 4) h3
      · have := hr0 i; positivity
      · have := hr0 i; linarith
    rw [(pair_D_symm S.root u z).1]
    calc _ = d.mass u * d.D z u ^ 2 * ((1 + r i) * L1 i) ^ 4 := by ring
      _ ≤ d.mass u * d.D z u ^ 2 * ((1 + d.rho z u) ^ 8 *
          Real.exp (4 * (δ * ζ * d.rho z u) ^ b)) :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg (hc u).le (sq_nonneg _))
      _ = _ := by ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt T0 (fun i => 1 / (1 + r i) ^ 2)
    (fun i => ((1 + r i) * L1 i) ^ 2 * pair_U d (pair_cell cell i) (fun a => d.D a z))
  calc _ = ∑ i ∈ T0, 1 / (1 + r i) ^ 2 *
        (((1 + r i) * L1 i) ^ 2 * pair_U d (pair_cell cell i) (fun a => d.D a z)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : 1 + r i ≠ 0 := by have := hr0 i; positivity
        field_simp
        rw [mul_comm]
    _ ≤ _ := hCS
    _ ≤ Real.sqrt 2592 * Real.sqrt CL := by
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
            (hsum.trans (by norm_num))
          rw [div_pow, one_pow, ← pow_mul]
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hmom
          rw [mul_pow, ← pow_mul]
    _ = _ := (Real.sqrt_mul (by norm_num) _).symm

/-- The input of the second bound of (14.21) [wa:sum]: `H₁(ρ_{zL})²‖1_LD_{·z}‖_{L²(c)} ≤ C_M^{1/2}`,
from the full weighted fourth row. -/
theorem Pair_State.pair_col_sup (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    (z : Site l) (L : Finset (Site l)) :
    pair_H δ ζ b k (rhoPair d {z} L) ^ 2 * pair_U d L (fun a => d.D a z) ≤ Real.sqrt CM := by
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rhoPair_nonneg d {z} L)
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (S.moment z))
  rw [mul_pow, pair_U, Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le
    (sq_nonneg _)), Finset.mul_sum]
  refine (Finset.sum_le_sum fun u hu => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ L) fun u _ _ => ?_)
  · have h1 := P.pair_H_mono (pair_rhoPair_nonneg d {z} L)
      (pair_rhoPair_le d (Finset.mem_singleton_self z) hu)
    have h2 : (pair_H δ ζ b k (rhoPair d {z} L) ^ 2) ^ 2 ≤ pair_H δ ζ b k (d.rho z u) ^ 5 := by
      rw [← pow_mul]
      exact (pow_le_pow_left₀ (by linarith) h1 4).trans
        (pow_le_pow_right₀ (hH.trans h1) (by norm_num))
    rw [(pair_D_symm S.root u z).1]
    calc _ = d.mass u * d.D z u ^ 2 * (pair_H δ ζ b k (rhoPair d {z} L) ^ 2) ^ 2 := by ring
      _ ≤ d.mass u * d.D z u ^ 2 * pair_H δ ζ b k (d.rho z u) ^ 5 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (hc u).le (sq_nonneg _))
      _ = _ := by ring
  · have := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rho_nonneg d z u)
    have h2 := (hc u).le
    positivity

end Cells

/-! ### The mean part -/

section Mean

variable {d : RespData l} {C₀ a M δ ζ b CM A : ℝ} {k : ℕ}

/-- The pair line on one block: `w₁(ρ_IJ)‖1_JC1_Ix‖_{4,c} ≤ A^{2.2}‖1_Ix‖_{4/3,c}` and
`‖1_JC1_Ix‖_{4,c} ≤ A²‖1_Ix‖_{4/3,c}`. -/
theorem Pair_State.pair_block_line (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    {I J : Finset (Site l)} (hI : Pair_Rect d 1 I) (hJ : Pair_Rect d 1 J) (x : Site l → ℂ) :
    pair_W δ ζ b k (rhoPair d I J) *
        wNorm 4 d.mass (restr J *ᵥ (d.C *ᵥ (restr I *ᵥ x))) ≤
      A ^ (2.2 : ℝ) * wNorm (4 / 3) d.mass (restr I *ᵥ x) ∧
    wNorm 4 d.mass (restr J *ᵥ (d.C *ᵥ (restr I *ᵥ x))) ≤
      A ^ 2 * wNorm (4 / 3) d.mass (restr I *ᵥ x) := by
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  obtain ⟨x₀, a₁, b₁, h1, h2, rfl⟩ := hI
  obtain ⟨y₀, a₂, b₂, h3, h4, rfl⟩ := hJ
  have hW := pair_W_nonneg (ζ := ζ) (b := b) (k := k) P.δ_pos.le
    (pair_rhoPair_nonneg d (rect x₀ a₁ b₁) (rect y₀ a₂ b₂))
  have e1 := S.line.2 x₀ y₀ a₁ b₁ a₂ b₂ h1 h2 h3 h4 (restr (rect x₀ a₁ b₁) *ᵥ x)
  rw [smul_mulVec, pair_w_smul (by norm_num) hc, Complex.norm_real, Real.norm_of_nonneg hW,
    Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, pair_restr_idem] at e1
  exact ⟨e1, (pair_restr_le (p := 4) (by norm_num) hc _ _).trans (S.line.1 _)⟩

/-- The constant of the mean part of the first bound of (14.21) [wa:sum]. It depends on `δ₁`
only. -/
def pair_Cm (δ : ℝ) : ℝ := 16 * (4 * Real.exp 1 ^ 2 * (2 / δ) ^ 6) * 2592

/-- §14.9, the mean part of (14.21) [wa:sum]: for a vector `u` supported in a rectangle `I` of sides
at most `3ℓ_s/2`, `Σ_LL₁(ρ_IL)²‖1_LCu‖²_{4,c} ≤ CA^{4+.4θ}‖u‖²_{4/3,c}` with `C = pair_Cm δ₁`, and
`H₁(ρ_IL)²‖1_LCu‖²_{4,c} ≤ 64A^{4.4}‖u‖²_{4/3,c}` for every cell `L`. -/
theorem Pair_State.pair_mean_cells (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    {θ : ℝ} (hσθ : pair_sig b ≤ θ) (hθ1 : θ ≤ 1) (hk : 3 ≤ θ * k)
    {cell : Site l → ℕ × ℕ} (T : Pair_Cells d cell 144) {I : Finset (Site l)}
    (hI : Pair_Rect d (3 / 2) I) {u : Site l → ℂ} (hu : ∀ z, z ∉ I → u z = 0) :
    ∑ i ∈ Finset.univ.image cell, pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i)) ^ 2 *
        wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ (d.C *ᵥ u)) ^ 2 ≤
      pair_Cm δ * A ^ (4 + 0.4 * θ) * wNorm (4 / 3) d.mass u ^ 2 ∧
    ∀ i ∈ Finset.univ.image cell, pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) ^ 2 *
        wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ (d.C *ᵥ u)) ^ 2 ≤
      64 * A ^ (4.4 : ℝ) * wNorm (4 / 3) d.mass u ^ 2 := by
  classical
  have hh : 0 < d.h := div_pos S.root.1 S.root.2.1
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  obtain ⟨p1, p2, p3, p4, p5⟩ := P.pair_basic
  have hA0 : 0 < A := by linarith [S.A_ge]
  obtain ⟨Ip, hIp, hIc⟩ := pair_rect_split hI le_rfl S.ell_ge
  choose! ψ hψ using hIc
  set t := wNorm (4 / 3) d.mass u with ht
  have ht0 : 0 ≤ t := pair_w_nonneg _ hc u
  set T0 := Finset.univ.image cell with hT0
  set up : Bool × Bool → Site l → ℂ := fun p => restr (I.filter fun z => ψ z = p) *ᵥ u with hup
  have hdec : u = ∑ p, up p := by
    funext z
    rw [Finset.sum_apply]
    simp only [hup, pair_restr_apply, Finset.mem_filter]
    by_cases hz : z ∈ I
    · simp [hz]
    · simp [hz, hu z hz]
  have hup1 : ∀ p, restr (Ip p) *ᵥ up p = up p := fun p => by
    funext z
    simp only [hup, pair_restr_apply, Finset.mem_filter]
    by_cases hz : z ∈ I ∧ ψ z = p
    · rw [ite_eq_left (hz.2 ▸ hψ z hz.1)]
    · rw [ite_eq_right hz]; simp
  have hupn : ∀ p, wNorm (4 / 3) d.mass (up p) ≤ t := fun p =>
    pair_restr_le (by norm_num) hc _ u
  set n : Bool × Bool → ℕ × ℕ → ℝ := fun p i =>
    wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ (d.C *ᵥ up p)) with hn
  have hn0 : ∀ p i, 0 ≤ n p i := fun p i => pair_w_nonneg 4 hc _
  have hsplit : ∀ i, wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ (d.C *ᵥ u)) ≤ ∑ p, n p i := by
    intro i
    conv_lhs => rw [hdec]
    rw [mulVec_sum, mulVec_sum]
    exact pair_w_sum (by norm_num) hc _ _
  have hzero : ∀ p, ¬ (Ip p).Nonempty → ∀ i, n p i = 0 := by
    intro p hp i
    have e : up p = 0 := by
      rw [← hup1 p, Finset.not_nonempty_iff_eq_empty.1 hp, pair_restr_empty, zero_mulVec]
    simp only [hn, e, mulVec_zero]
    exact pair_w_zero (by norm_num) _
  have hcellne : ∀ i ∈ T0, (pair_cell cell i).Nonempty := fun i hi => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨w, pair_mem_cell.2 rfl⟩
  have hcellr : ∀ i ∈ T0, Pair_Rect d 1 (pair_cell cell i) := fun i hi => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
    exact T.rect w
  have hρ : ∀ p, (Ip p).Nonempty → ∀ i ∈ T0,
      rhoPair d I (pair_cell cell i) ≤ rhoPair d (Ip p) (pair_cell cell i) := fun p hp i hi =>
    pair_rhoPair_anti d (hIp p).2 (Finset.Subset.refl _) hp (hcellne i hi)
  have hline : ∀ p, ∀ i ∈ T0, pair_W δ ζ b k (rhoPair d (Ip p) (pair_cell cell i)) * n p i ≤
      A ^ (2.2 : ℝ) * t ∧ n p i ≤ A ^ 2 * t := by
    intro p i hi
    have h1 := S.pair_block_line P (hIp p).1 (hcellr i hi) (up p)
    rw [hup1] at h1
    exact ⟨h1.1.trans (by have := hupn p; gcongr), h1.2.trans (by have := hupn p; gcongr)⟩
  have hsq : ∀ v : Bool × Bool → ℝ, (∑ p, v p) ^ 2 ≤ 4 * ∑ p, v p ^ 2 := fun v => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Bool × Bool))) (f := v)
    simpa using this
  constructor
  · set B := 4 * Real.exp 1 ^ 2 * (2 / δ) ^ 6 * A ^ (4 + 0.4 * θ) with hB
    have hB0 : 0 ≤ B := by have := P.δ_pos; positivity
    have hterm : ∀ p, ∀ i ∈ T0,
        (pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i)) * n p i) ^ 2 ≤
          B * t ^ 2 * (if (Ip p).Nonempty then
            1 / (1 + rhoPair d (Ip p) (pair_cell cell i)) ^ 4 else 0) := by
      intro p i hi
      by_cases hp : (Ip p).Nonempty
      swap
      · rw [hzero p hp, ite_eq_right hp]; simp
      rw [ite_eq_left hp]
      obtain ⟨g1, g2⟩ := hline p i hi
      have hr := pair_rhoPair_nonneg d (Ip p) (pair_cell cell i)
      have hL := pair_L_mono (b := b) (σ := pair_sig b) P.δ_pos.le P.ζ_nonneg P.b_pos.le p3.le
        (pair_rhoPair_nonneg d I _) (hρ p hp i hi)
      have hL0 := P.pair_one_le_L (pair_rhoPair_nonneg d I (pair_cell cell i))
      rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at g2
        rw [le_antisymm g2 (hn0 p i), ← h0]; simp
      have h5 := pair_cell_mean (k := k) (N := n p i / t) P.δ_pos p1 P.ζ_nonneg P.ζ_le P.b_pos.le
        p3.le hσθ hθ1 hk hr (div_nonneg (hn0 p i) ht0) S.A_ge (by rw [div_le_iff₀ h0]; exact g2)
        (by rw [← mul_div_assoc, div_le_iff₀ h0]; exact g1)
      calc _ ≤ (pair_L δ ζ b (pair_sig b) (rhoPair d (Ip p) (pair_cell cell i)) * n p i) ^ 2 := by
            have := hn0 p i
            refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hL this) 2
        _ = (pair_L δ ζ b (pair_sig b) (rhoPair d (Ip p) (pair_cell cell i)) *
              (n p i / t)) ^ 2 * t ^ 2 := by field_simp
        _ ≤ _ * t ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg t)
        _ = _ := by rw [hB]; ring
    have hpsum : ∀ p, ∑ i ∈ T0, (if (Ip p).Nonempty then
        1 / (1 + rhoPair d (Ip p) (pair_cell cell i)) ^ 4 else 0) ≤ 2592 := by
      intro p
      by_cases hp : (Ip p).Nonempty
      · simp only [ite_eq_left hp]
        obtain ⟨x₀, a₁, b₁, h1, h2, e⟩ := (hIp p).1
        refine (pair_cell_sum d (by norm_num : (0 : ℝ) ≤ 144) T.geom hh hp ?_).trans (by norm_num)
        rw [e]; exact pair_rect_diam d hh x₀ h1 h2
      · simp only [ite_eq_right hp, Finset.sum_const_zero]; norm_num
    calc _ ≤ ∑ i ∈ T0, 4 * ∑ p, (pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i)) *
          n p i) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := pow_le_pow_left₀ (pair_w_nonneg 4 hc _) (hsplit i) 2
          calc _ ≤ pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i)) ^ 2 *
                (4 * ∑ p, n p i ^ 2) :=
                mul_le_mul_of_nonneg_left (h1.trans (hsq _)) (sq_nonneg _)
            _ = _ := by
                simp only [mul_pow, Finset.mul_sum]
                exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ i ∈ T0, 4 * ∑ p, B * t ^ 2 * (if (Ip p).Nonempty then
            1 / (1 + rhoPair d (Ip p) (pair_cell cell i)) ^ 4 else 0) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ => hterm p i hi) (by norm_num)
      _ = 4 * (B * t ^ 2 * ∑ p, ∑ i ∈ T0, (if (Ip p).Nonempty then
            1 / (1 + rhoPair d (Ip p) (pair_cell cell i)) ^ 4 else 0)) := by
          rw [Finset.sum_comm, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ 4 * (B * t ^ 2 * ∑ _p : Bool × Bool, 2592) := by
          gcongr
          exact hpsum _
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
            nsmul_eq_mul, hB, pair_Cm]
          push_cast; ring
  · intro i hi
    have hterm : ∀ p, pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) * n p i ≤
        2 * A ^ (2.2 : ℝ) * t := by
      intro p
      by_cases hp : (Ip p).Nonempty
      swap
      · rw [hzero p hp, mul_zero]; positivity
      have h1 := S.pair_block P (hIp p).1 (hcellr i hi) (up p)
      rw [hup1] at h1
      exact ((mul_le_mul_of_nonneg_right (P.pair_H_mono (pair_rhoPair_nonneg d I _)
        (hρ p hp i hi)) (hn0 p i)).trans h1).trans (by have := hupn p; gcongr)
    have hH := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le
      (pair_rhoPair_nonneg d I (pair_cell cell i))
    have h2 : pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) *
        wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ (d.C *ᵥ u)) ≤ 8 * A ^ (2.2 : ℝ) * t := by
      calc _ ≤ pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) * ∑ p, n p i :=
            mul_le_mul_of_nonneg_left (hsplit i) (by linarith)
        _ ≤ ∑ _p : Bool × Bool, 2 * A ^ (2.2 : ℝ) * t := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ => hterm p
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
              nsmul_eq_mul]
            push_cast; ring
    have h3 := pow_le_pow_left₀ (mul_nonneg (by linarith) (pair_w_nonneg 4 hc _)) h2 2
    have e : (A ^ (2.2 : ℝ)) ^ 2 = A ^ (4.4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
    calc _ = (pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) *
          wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ (d.C *ᵥ u))) ^ 2 := by ring
      _ ≤ _ := h3
      _ = 64 * (A ^ (2.2 : ℝ)) ^ 2 * t ^ 2 := by ring
      _ = _ := by rw [e]

end Mean

/-! ### (14.21) [wa:sum] and the brackets with explicit constants -/

section Core

variable {d₀ d : RespData l} {C₀ a M δ ζ b CM CL A R : ℝ} {k : ℕ}

/-- The two states of a bracket at one time of a window, §14.9: the state `d₀` at the start `u`,
which freezes the coordinates, and the state `d` at the time `s` with the low moment `C_L`; equal
`𝔪` and widths `β ≤ β₀ ≤ Rβ`. -/
structure Pair_Pt (d₀ d : RespData l) (C₀ a M δ ζ b : ℝ) (k : ℕ) (CM A R CL : ℝ) : Prop where
  /-- The weight parameters. -/
  par : Pair_Par δ ζ b k
  /-- The state at the time `s`. -/
  state : Pair_State d C₀ a M δ ζ b k CM A
  /-- The low moment at the time `s`. -/
  low : Pair_Low d δ ζ b CL
  /-- The state at `u` is a positive solution. -/
  root₀ : RootState d₀
  /-- `y ≥ 1/2` at `u`. -/
  y₀ : ∀ z, 1 / 2 ≤ d₀.y z
  /-- The scale `𝔪` is constant. -/
  m_eq : d₀.m = d.m
  /-- The width decreases. -/
  β_le : d.β ≤ d₀.β
  /-- The window is short. -/
  β_ge : d₀.β ≤ R * d.β

/-- The two states of a bracket from a window. -/
theorem Pair_Window.pair_pt {ds : ℕ → RespData l} {n : ℕ} {ζ : ℕ → ℝ}
    (W : Pair_Window ds n C₀ a M δ b ζ k CM A R) {i : ℕ} (hi : i ≤ n)
    (hL : Pair_Low (ds i) δ (ζ i) b CL) :
    Pair_Pt (ds 0) (ds i) C₀ a M δ (ζ i) b k CM A R CL :=
  ⟨W.par i hi, W.state i hi, hL, (W.state 0 (Nat.zero_le n)).root,
    (W.state 0 (Nat.zero_le n)).y_ge, W.m_eq i hi, W.β_le i hi, W.β_ge i hi⟩

/-- `‖D_sx‖_{4/3,c} ≤ R` on the unit ball of `‖·‖_{4/3,c⁰}`, and `R ≥ 1`. -/
theorem Pair_Pt.pair_freeze_le (Q : Pair_Pt d₀ d C₀ a M δ ζ b k CM A R CL) {x : Site l → ℂ}
    (hx : wNorm (4 / 3) d₀.mass x ≤ 1) :
    wNorm (4 / 3) d.mass (ratioDiag d₀ d *ᵥ x) ≤ R ∧ 1 ≤ R := by
  have hb := Q.state.root.1
  have h1 : 1 ≤ d₀.β / d.β := by rw [le_div_iff₀ hb]; linarith [Q.β_le]
  have h2 : d₀.β / d.β ≤ R := by rw [div_le_iff₀ hb]; exact Q.β_ge
  rw [pair_freeze_fourThirds Q.root₀ Q.state.root Q.m_eq]
  have h3 : (d₀.β / d.β) ^ (1 / 4 : ℝ) ≤ d₀.β / d.β := by
    calc _ ≤ (d₀.β / d.β) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = _ := Real.rpow_one _
  refine ⟨?_, h1.trans h2⟩
  calc _ ≤ (d₀.β / d.β) ^ (1 / 4 : ℝ) * 1 := by gcongr
    _ ≤ R := by rw [mul_one]; exact h3.trans h2

/-- **(14.21) [wa:sum]** with explicit constants. For a test vector `x` in the unit ball, supported
in a rectangle `I` of sides at most `3ℓ_s/2`, with `∫g_xdc⁰ ≤ G`, the norms `U_L(x)` of `pair_dns`
on the cells satisfy `Σ_LL₁(ρ_IL)²U_L(x) ≤ CR²A^{4+.4θ} + 3(K/m)G(2592C_L)^{1/2}` with
`C = pair_Cm δ₁`, and `sup_LH₁(ρ_IL)²U_L(x) ≤ 64R²A^{4.4} + 3(K/m)GC_M^{1/2}`. -/
theorem Pair_Pt.pair_sum_core (Q : Pair_Pt d₀ d C₀ a M δ ζ b k CM A R CL)
    {θ : ℝ} (hσθ : pair_sig b ≤ θ) (hθ1 : θ ≤ 1) (hk : 3 ≤ θ * k)
    {cell : Site l → ℕ × ℕ} (T : Pair_Cells d cell 144) {I : Finset (Site l)}
    (hI : Pair_Rect d (3 / 2) I) {x : Site l → ℂ} (hxI : ∀ z, z ∉ I → x z = 0)
    (hx : wNorm (4 / 3) d₀.mass x ≤ 1) {G : ℝ} (hG : ∑ z, d₀.mass z * pair_g d₀.mass x z ≤ G)
    (m : ℕ) :
    ∑ i ∈ Finset.univ.image cell, pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i)) ^ 2 *
        pair_U d (pair_cell cell i) (pair_dns d₀ d m x) ≤
      pair_Cm δ * R ^ 2 * A ^ (4 + 0.4 * θ) + 3 * (d.m / m) * G * Real.sqrt (2592 * CL) ∧
    ∀ i ∈ Finset.univ.image cell, pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) ^ 2 *
        pair_U d (pair_cell cell i) (pair_dns d₀ d m x) ≤
      64 * R ^ 2 * A ^ (4.4 : ℝ) + 3 * (d.m / m) * G * Real.sqrt CM := by
  have P := Q.par
  have S := Q.state
  have hc0 := (pair_ward d₀ Q.root₀).2.1
  have hm0 := S.root.2.1
  have hA0 : 0 < A := by linarith [S.A_ge]
  obtain ⟨p1, p2, p3, p4, p5⟩ := P.pair_basic
  obtain ⟨hR, hR1⟩ := Q.pair_freeze_le hx
  have hDI : ∀ z, z ∉ I → (ratioDiag d₀ d *ᵥ x) z = 0 := fun z hz => by
    rw [pair_ratio_apply, hxI z hz, mul_zero]
  obtain ⟨M1, M2⟩ := S.pair_mean_cells P hσθ hθ1 hk T hI hDI
  have hR2 := pow_le_pow_left₀ (pair_w_nonneg (4 / 3) (pair_ward d S.root).2.1 _) hR 2
  set T0 := Finset.univ.image cell with hT0
  set τ : Site l → ℝ := fun z => 3 * (d.m / m) * (d₀.mass z * pair_g d₀.mass x z) with hτ
  have hτ0 : ∀ z, 0 ≤ τ z := fun z => by
    have h1 := pair_g_nonneg (c := d₀.mass) (x := x) z
    have h3 := (hc0 z).le
    simp only [hτ]; positivity
  have hτs : ∑ z, τ z ≤ 3 * (d.m / m) * G := by
    simp only [hτ, ← Finset.mul_sum]
    gcongr
  have hcellne : ∀ i ∈ T0, (pair_cell cell i).Nonempty := fun i hi => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨w, pair_mem_cell.2 rfl⟩
  have hρ : ∀ z ∈ I, ∀ i ∈ T0,
      rhoPair d I (pair_cell cell i) ≤ rhoPair d {z} (pair_cell cell i) := fun z hz i hi =>
    pair_rhoPair_anti d (Finset.singleton_subset_iff.2 hz) (Finset.Subset.refl _)
      (Finset.singleton_nonempty z) (hcellne i hi)
  have hτI : ∀ z, z ∉ I → τ z = 0 := fun z hz => by
    simp only [hτ]; rw [pair_g_zero (hxI z hz)]; ring
  have hU := fun i => pair_U_dns Q.root₀ S.root m x (pair_cell cell i)
  constructor
  · calc _ ≤ ∑ i ∈ T0, (pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i)) ^ 2 *
          wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ pair_img d₀ d x) ^ 2 +
          ∑ z, τ z * (pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i)) ^ 2 *
            pair_U d (pair_cell cell i) (fun a => d.D a z))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (mul_le_mul_of_nonneg_left (hU i) (sq_nonneg _)).trans (le_of_eq ?_)
          rw [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun z _ => by simp only [hτ]; ring
      _ ≤ pair_Cm δ * A ^ (4 + 0.4 * θ) * R ^ 2 + ∑ z, τ z * Real.sqrt (2592 * CL) := by
          rw [Finset.sum_add_distrib]
          refine add_le_add (M1.trans ?_) ?_
          · have : 0 ≤ pair_Cm δ := by have := P.δ_pos; unfold pair_Cm; positivity
            gcongr
          · rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun z _ => ?_
            rw [← Finset.mul_sum]
            by_cases hz : z ∈ I
            swap
            · rw [hτI z hz]; simp
            refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun i hi => ?_)
              (S.pair_low_cells P Q.low T z)) (hτ0 z)
            have h1 := P.pair_one_le_L (pair_rhoPair_nonneg d I (pair_cell cell i))
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
              (pair_L_mono P.δ_pos.le P.ζ_nonneg P.b_pos.le p3.le (pair_rhoPair_nonneg d I _)
                (hρ z hz i hi)) 2) (pair_U_nonneg _ _ _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          have := mul_le_mul_of_nonneg_right hτs (Real.sqrt_nonneg (2592 * CL))
          linarith
  · intro i hi
    calc _ ≤ pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) ^ 2 *
          wNorm 4 d.mass (restr (pair_cell cell i) *ᵥ pair_img d₀ d x) ^ 2 +
          ∑ z, τ z * (pair_H δ ζ b k (rhoPair d I (pair_cell cell i)) ^ 2 *
            pair_U d (pair_cell cell i) (fun a => d.D a z)) := by
          refine (mul_le_mul_of_nonneg_left (hU i) (sq_nonneg _)).trans (le_of_eq ?_)
          rw [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun z _ => by simp only [hτ]; ring
      _ ≤ 64 * A ^ (4.4 : ℝ) * R ^ 2 + ∑ z, τ z * Real.sqrt CM := by
          refine add_le_add ((M2 i hi).trans (by gcongr)) (Finset.sum_le_sum fun z _ => ?_)
          by_cases hz : z ∈ I
          swap
          · rw [hτI z hz]; simp
          refine mul_le_mul_of_nonneg_left (le_trans ?_
            (S.pair_col_sup P z (pair_cell cell i))) (hτ0 z)
          have h1 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le
            (pair_rhoPair_nonneg d I (pair_cell cell i))
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
            (P.pair_H_mono (pair_rhoPair_nonneg d I _) (hρ z hz i hi)) 2) (pair_U_nonneg _ _ _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          have := mul_le_mul_of_nonneg_right hτs (Real.sqrt_nonneg CM)
          linarith

/-- §14.9, the bracket on a pair of rectangles with explicit constants: for `0 ≤ Z ≤ H₁(ρ_IJ)` the
mean of the bracket rate over the comparison law is at most `4(C(1) + 1)²C₀²K^{−1}S₁S₂`, where
`C(1) = pair_C 1` is numerical and `S₁, S₂` are the right sides of (14.21) [wa:sum] in
`Pair_Pt.pair_sum_core`. -/
theorem Pair_Pt.pair_rate_core (Q : Pair_Pt d₀ d C₀ a M δ ζ b k CM A R CL)
    {θ : ℝ} (hσθ : pair_sig b ≤ θ) (hθ1 : θ ≤ 1) (hk : 3 ≤ θ * k) {I J : Finset (Site l)}
    (hI : Pair_Rect d (3 / 2) I) (hJ : Pair_Rect d (3 / 2) J) {Z : ℝ} (hZ : 0 ≤ Z)
    (hZH : Z ≤ pair_H δ ζ b k (rhoPair d I J)) {x y : Site l → ℂ} (hxI : ∀ z, z ∉ I → x z = 0)
    (hyJ : ∀ z, z ∉ J → y z = 0) (hx : wNorm (4 / 3) d₀.mass x ≤ 1)
    (hy : wNorm (4 / 3) d₀.mass y ≤ 1) {N m : ℕ} (hm : 0 < m)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens d₀.mass x z) ∈ Finset.Icc (-(N : ℤ)) N)
    (hb' : ∀ z, y z ≠ 0 → pair_bin (pair_dens d₀.mass y z) ∈ Finset.Icc (-(N : ℤ)) N) {G : ℝ}
    (hG : ∑ z, d₀.mass z * pair_g d₀.mass x z ≤ G)
    (hG' : ∑ z, d₀.mass z * pair_g d₀.mass y z ≤ G) :
    ∑ w, pair_cmp2 N m d₀.mass x y w * pair_rate d₀ d Z w ≤
      4 * (pair_C 1 + 1) ^ 2 * (C₀ ^ 2 / d.m) *
        ((pair_Cm δ * R ^ 2 * A ^ (4 + 0.4 * θ) + 3 * (d.m / m) * G * Real.sqrt (2592 * CL)) *
          (64 * R ^ 2 * A ^ (4.4 : ℝ) + 3 * (d.m / m) * G * Real.sqrt CM)) := by
  have P := Q.par
  have S := Q.state
  have hc := (pair_ward d S.root).2.1
  have hm0 := S.root.2.1
  obtain ⟨p1, p2, p3, p4, p5⟩ := P.pair_basic
  obtain ⟨p, T⟩ := pair_cells_exist d S.ell_ge S.ell_le
  set cell := arcCell l p
  obtain ⟨X1, X2⟩ := Q.pair_sum_core hσθ hθ1 hk T hI hxI hx hG m
  obtain ⟨Y1, Y2⟩ := Q.pair_sum_core hσθ hθ1 hk T hJ hyJ hy hG' m
  set T0 := Finset.univ.image cell with hT0
  set S1 := pair_Cm δ * R ^ 2 * A ^ (4 + 0.4 * θ) + 3 * (d.m / m) * G * Real.sqrt (2592 * CL)
  set S2 := 64 * R ^ 2 * A ^ (4.4 : ℝ) + 3 * (d.m / m) * G * Real.sqrt CM
  set Ux : ℕ × ℕ → ℝ := fun i => pair_U d (pair_cell cell i) (pair_dns d₀ d m x) with hUx
  set Uy : ℕ × ℕ → ℝ := fun i => pair_U d (pair_cell cell i) (pair_dns d₀ d m y) with hUy
  have hUx0 : ∀ i, 0 ≤ Ux i := fun i => pair_U_nonneg _ _ _
  have hUy0 : ∀ i, 0 ≤ Uy i := fun i => pair_U_nonneg _ _ _
  set Hx : ℕ × ℕ → ℝ := fun i => pair_H δ ζ b k (rhoPair d I (pair_cell cell i))
  set Hy : ℕ × ℕ → ℝ := fun i => pair_H δ ζ b k (rhoPair d J (pair_cell cell i))
  set Lx : ℕ × ℕ → ℝ := fun i => pair_L δ ζ b (pair_sig b) (rhoPair d I (pair_cell cell i))
  set Ly : ℕ × ℕ → ℝ := fun i => pair_L δ ζ b (pair_sig b) (rhoPair d J (pair_cell cell i))
  set κ := pair_C 1 + 1 with hκ
  have hκ0 : 0 ≤ κ := by have : 0 ≤ pair_C 1 := by unfold pair_C; positivity
                         linarith
  have hZi : ∀ i ∈ T0, Z ^ 2 ≤ 2 * κ ^ 2 * (Hx i ^ 2 * Ly i ^ 2 + Hy i ^ 2 * Lx i ^ 2) := by
    intro i hi
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hi
    have hdiam := (S.pair_cell_bounds T w).1
    have h1 := pair_rhoPair_triangle d (I := I) (J := J) ⟨w, pair_mem_cell.2 rfl⟩
      zero_le_one hdiam
    have h2 := pair_split_H (d' := 1) (σ := pair_sig b) P.b_pos P.b_lt.le P.δ_pos.le P.ζ_nonneg
      P.ζ_le p3.le le_rfl p2 P.kδ zero_le_one (by linarith [P.dδ, P.δ_pos])
      (pair_rhoPair_nonneg d I (pair_cell cell (cell w)))
      (pair_rhoPair_nonneg d (pair_cell cell (cell w)) J)
    rw [pair_rhoPair_comm d (pair_cell cell (cell w)) J] at h1 h2
    have h3 : Z ≤ κ * (Hx (cell w) * Ly (cell w) + Hy (cell w) * Lx (cell w)) :=
      hZH.trans ((P.pair_H_mono (pair_rhoPair_nonneg d I J) h1).trans h2)
    calc Z ^ 2 ≤ (κ * (Hx (cell w) * Ly (cell w) + Hy (cell w) * Lx (cell w))) ^ 2 :=
          pow_le_pow_left₀ hZ h3 2
      _ ≤ _ := by
          have := mul_nonneg (sq_nonneg κ)
            (sq_nonneg (Hx (cell w) * Ly (cell w) - Hy (cell w) * Lx (cell w)))
          nlinarith
  have hS2 : 0 ≤ S2 := by
    obtain ⟨w⟩ : Nonempty (Site l) := inferInstance
    exact (mul_nonneg (sq_nonneg _) (hUx0 _)).trans (X2 _ (Finset.mem_image_of_mem cell
      (Finset.mem_univ w)))
  have key : Z ^ 2 * ∑ i ∈ T0, Ux i * Uy i ≤ 4 * κ ^ 2 * (S1 * S2) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ i ∈ T0, 2 * κ ^ 2 * (S2 * (Ly i ^ 2 * Uy i) + S2 * (Lx i ^ 2 * Ux i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have u1 := hUx0 i
          have u2 := hUy0 i
          calc _ ≤ 2 * κ ^ 2 * (Hx i ^ 2 * Ly i ^ 2 + Hy i ^ 2 * Lx i ^ 2) * (Ux i * Uy i) :=
                mul_le_mul_of_nonneg_right (hZi i hi) (mul_nonneg u1 u2)
            _ = 2 * κ ^ 2 * ((Hx i ^ 2 * Ux i) * (Ly i ^ 2 * Uy i) +
                (Hy i ^ 2 * Uy i) * (Lx i ^ 2 * Ux i)) := by ring
            _ ≤ _ := by
                have v1 := X2 i hi
                have v2 := Y2 i hi
                gcongr
      _ = 2 * κ ^ 2 * (S2 * (∑ i ∈ T0, Ly i ^ 2 * Uy i) + S2 * ∑ i ∈ T0, Lx i ^ 2 * Ux i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * κ ^ 2 * (S2 * S1 + S2 * S1) := by gcongr
      _ = _ := by ring
  refine (pair_rate_mean Q.root₀ S.root Q.m_eq Q.y₀ S.y_le S.inv.2 hm Z hx hy hb hb').trans ?_
  calc _ ≤ Z ^ 2 * (C₀ ^ 2 / d.m) * ∑ i ∈ T0, Ux i * Uy i :=
        mul_le_mul_of_nonneg_left (pair_U_mul hc cell _ _) (by positivity)
    _ = C₀ ^ 2 / d.m * (Z ^ 2 * ∑ i ∈ T0, Ux i * Uy i) := by ring
    _ ≤ C₀ ^ 2 / d.m * (4 * κ ^ 2 * (S1 * S2)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- §14.9, the bracket for the global bound with explicit constants: the mean of the bracket rate at
`Z = 1` is at most `C₀²K^{−1}(R²A⁴ + 3(K/m)GC_M^{1/2})²`, by `‖C‖_mix ≤ A²` and
`‖𝒫g_x‖_{L²(c)} ≤ C_M^{1/2}‖g_x‖_{L¹}`. -/
theorem Pair_Pt.pair_rate_global_core (Q : Pair_Pt d₀ d C₀ a M δ ζ b k CM A R CL)
    {x y : Site l → ℂ} (hx : wNorm (4 / 3) d₀.mass x ≤ 1)
    (hy : wNorm (4 / 3) d₀.mass y ≤ 1) {N m : ℕ} (hm : 0 < m)
    (hb : ∀ z, x z ≠ 0 → pair_bin (pair_dens d₀.mass x z) ∈ Finset.Icc (-(N : ℤ)) N)
    (hb' : ∀ z, y z ≠ 0 → pair_bin (pair_dens d₀.mass y z) ∈ Finset.Icc (-(N : ℤ)) N) {G : ℝ}
    (hG : ∑ z, d₀.mass z * pair_g d₀.mass x z ≤ G)
    (hG' : ∑ z, d₀.mass z * pair_g d₀.mass y z ≤ G) :
    ∑ w, pair_cmp2 N m d₀.mass x y w * pair_rate d₀ d 1 w ≤
      C₀ ^ 2 / d.m * (R ^ 2 * A ^ 4 + 3 * (d.m / m) * G * Real.sqrt CM) ^ 2 := by
  have P := Q.par
  have S := Q.state
  have hc0 := (pair_ward d₀ Q.root₀).2.1
  have hc := (pair_ward d S.root).2.1
  have hm0 := S.root.2.1
  have hU : ∀ {u : Site l → ℂ}, wNorm (4 / 3) d₀.mass u ≤ 1 →
      ∑ z, d₀.mass z * pair_g d₀.mass u z ≤ G → pair_U d Finset.univ (pair_dns d₀ d m u) ≤
        R ^ 2 * A ^ 4 + 3 * (d.m / m) * G * Real.sqrt CM := by
    intro u hu hGu
    obtain ⟨hR, hR1⟩ := Q.pair_freeze_le hu
    refine (pair_U_dns Q.root₀ S.root m u Finset.univ).trans (add_le_add ?_ ?_)
    · have h1 : wNorm 4 d.mass (restr Finset.univ *ᵥ pair_img d₀ d u) ≤ A ^ 2 * R :=
        (pair_restr_le (by norm_num) hc _ _).trans ((S.line.1 _).trans (by gcongr))
      calc _ ≤ (A ^ 2 * R) ^ 2 := pow_le_pow_left₀ (pair_w_nonneg 4 hc _) h1 2
        _ = _ := by ring
    · calc _ ≤ ∑ z, 3 * (d.m / m) * (d₀.mass z * pair_g d₀.mass u z) * Real.sqrt CM := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ?_
            · refine le_trans ?_ (S.pair_col_sup P z Finset.univ)
              have h1 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le
                (pair_rhoPair_nonneg d {z} Finset.univ)
              exact le_mul_of_one_le_left (pair_U_nonneg _ _ _) (one_le_pow₀ h1)
            · have h1 := pair_g_nonneg (c := d₀.mass) (x := u) z
              have h3 := (hc0 z).le
              positivity
        _ ≤ _ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            gcongr
  refine (pair_rate_mean Q.root₀ S.root Q.m_eq Q.y₀ S.y_le S.inv.2 hm 1 hx hy hb hb').trans ?_
  have h1 := pair_U_mul hc (fun _ => ()) (pair_dns d₀ d m x) (pair_dns d₀ d m y)
  have e : pair_cell (fun _ : Site l => ()) () = Finset.univ := by ext z; simp [pair_mem_cell]
  rw [show Finset.univ.image (fun _ : Site l => ()) = {()} by ext; simp, Finset.sum_singleton,
    e] at h1
  have h2 := hU hx hG
  have h3 := hU hy hG'
  have h4 := pair_U_nonneg d Finset.univ (pair_dns d₀ d m y)
  have h5 := pair_U_nonneg d Finset.univ (pair_dns d₀ d m x)
  rw [one_pow, one_mul]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
  rw [sq]
  exact mul_le_mul h2 h3 h4 (h5.trans h2)

end Core

/-! ### The brackets above the floor -/

section Floor

/-- §14.9, **the bracket on pairs**. There is a constant `C₁`, which depends on the gap constant,
the low moment `C_L`, the window constant `R` and the ratio `κ` only, such that for the exponents
`θ, μ` and a floor `B₀` chosen after `δ₁` and the full weighted moment `C_M`, the mean of the
bracket rate over the comparison law is at most `C₁U²/m`, `U = A_u^{2.2}`, when `A_u ≥ B₀`, `A ≤
κA_u` and `K/(2A_u^μ) ≤ m ≤ K/A_u^μ`. The constant `C₁` does not depend on `k`, `δ₁`, `ζ`, `b` and
the floor. -/
theorem pair_rate_pair (C₀ CL R κ : ℝ) (hR : 1 ≤ R) (hκ : 1 ≤ κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (b θ μ δ CM : ℝ), Pair_Exp (pair_sig b) θ μ → 0 < δ →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (l : ℕ) [NeZero l] (d₀ d : RespData l) (a M ζ : ℝ) (k : ℕ) (A Au Z : ℝ)
      (I J : Finset (Site l)) (lam lam' : ℝ) (x y : Site l → ℂ) (N m : ℕ),
      Pair_Pt d₀ d C₀ a M δ ζ b k CM A R CL → 200 ≤ k → Pair_Rect d (3 / 2) I →
      Pair_Rect d (3 / 2) J → 0 ≤ Z → Z ≤ pair_H δ ζ b k (rhoPair d I J) →
      ∑ z ∈ I, d₀.mass z ≤ 81 / 16 → ∑ z ∈ J, d₀.mass z ≤ 81 / 16 →
      Pair_Arg d₀.mass I lam x → Pair_Arg d₀.mass J lam' y →
      (∀ z, x z ≠ 0 → pair_bin (pair_dens d₀.mass x z) ∈ Finset.Icc (-(N : ℤ)) N) →
      (∀ z, y z ≠ 0 → pair_bin (pair_dens d₀.mass y z) ∈ Finset.Icc (-(N : ℤ)) N) →
      0 < m → d.m / (2 * Au ^ μ) ≤ m → m ≤ d.m / Au ^ μ → B₀ ≤ Au → A ≤ κ * Au →
      ∑ w, pair_cmp2 N m d₀.mass x y w * pair_rate d₀ d Z w ≤ C₁ * (Au ^ (2.2 : ℝ)) ^ 2 / m := by
  set G : ℝ := 5184 * (81 / 16 + 1) with hG
  have hG0 : 0 < G := by rw [hG]; norm_num
  set s₁ := 1 + 6 * G * Real.sqrt (2592 * CL) with hs₁
  set s₂ := 64 * R ^ 2 * κ ^ 5 + 1 with hs₂
  have hs1 : 0 < s₁ := by positivity
  have hs2 : 0 < s₂ := by positivity
  have hC1 : 0 < pair_C 1 := by unfold pair_C; positivity
  refine ⟨4 * (pair_C 1 + 1) ^ 2 * (C₀ ^ 2 + 1) * (s₁ * s₂), by positivity, ?_⟩
  intro b θ μ δ CM E hδ
  have hCm : 0 < pair_Cm δ := by unfold pair_Cm; positivity
  obtain ⟨B₀, hB₀, hfl⟩ := E.pair_floor
    (pair_Cm δ * R ^ 2 * κ ^ 5 + 6 * G * Real.sqrt CM)
  refine ⟨B₀, hB₀, ?_⟩
  intro l _ d₀ d a M ζ k A Au Z I J lam lam' x y N m Q hk hI hJ hZ hZH hmI hmJ hx hy hb hb' hm hm1
    hm2 hAu hAκ
  have hc0 := (pair_ward d₀ Q.root₀).2.1
  have hK := Q.state.root.2.1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hA1 := Q.state.A_ge
  have hA0 : 0 < A := by linarith
  have hAu1 : 1 ≤ Au := hB₀.trans hAu
  have hAu0 : 0 < Au := by linarith
  have hAμ : 0 < Au ^ μ := Real.rpow_pos_of_pos hAu0 _
  have hθ := E.fraction_lt
  have hθ0 := E.fraction
  obtain ⟨f1, f2, -⟩ := hfl Au hAu
  have hpow : ∀ p : ℝ, 0 ≤ p → p ≤ 5 → A ^ p ≤ κ ^ 5 * Au ^ p := by
    intro p hp hp5
    calc A ^ p ≤ (κ * Au) ^ p := Real.rpow_le_rpow hA0.le hAκ hp
      _ = κ ^ p * Au ^ p := Real.mul_rpow (by linarith) hAu0.le
      _ ≤ κ ^ (5 : ℝ) * Au ^ p := by gcongr
      _ = _ := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hKm : d.m / m ≤ 2 * Au ^ μ := by
    rw [div_le_iff₀ (by positivity)] at hm1
    rw [div_le_iff₀ hmR]; linarith
  have h := Q.pair_rate_core E.sig_le hθ.le (by linarith [E.pair_rows.2.2.2 k hk]) hI hJ hZ hZH
    hx.supp hy.supp hx.norm hy.norm hm hb hb' (pair_g_one hc0 hx.norm hx.supp hmI)
    (pair_g_one hc0 hy.norm hy.supp hmJ)
  rw [← hG] at h
  refine h.trans ?_
  have hq0 := Real.sqrt_nonneg (2592 * CL)
  have hq1 := Real.sqrt_nonneg CM
  have t0 : 0 ≤ 6 * G * Real.sqrt CM := by positivity
  have t1 : 0 ≤ pair_Cm δ * R ^ 2 * κ ^ 5 := by positivity
  have t2 : 0 < Au ^ (4 + 0.4 * θ) := Real.rpow_pos_of_pos hAu0 _
  have t3 : 0 < Au ^ (4.4 : ℝ) := Real.rpow_pos_of_pos hAu0 _
  have g1 : pair_Cm δ * R ^ 2 * A ^ (4 + 0.4 * θ) + 3 * (d.m / m) * G * Real.sqrt (2592 * CL) ≤
      s₁ * Au ^ μ := by
    have e1 : pair_Cm δ * R ^ 2 * A ^ (4 + 0.4 * θ) ≤ Au ^ μ := by
      calc _ ≤ pair_Cm δ * R ^ 2 * (κ ^ 5 * Au ^ (4 + 0.4 * θ)) := by
            have := hpow (4 + 0.4 * θ) (by linarith) (by linarith)
            gcongr
        _ ≤ (pair_Cm δ * R ^ 2 * κ ^ 5 + 6 * G * Real.sqrt CM) * Au ^ (4 + 0.4 * θ) := by
            linarith [mul_nonneg t0 t2.le]
        _ ≤ _ := f1
    have e2 : 3 * (d.m / m) * G * Real.sqrt (2592 * CL) ≤
        3 * (2 * Au ^ μ) * G * Real.sqrt (2592 * CL) := by gcongr
    rw [hs₁]; linarith
  have g2 : 64 * R ^ 2 * A ^ (4.4 : ℝ) + 3 * (d.m / m) * G * Real.sqrt CM ≤
      s₂ * Au ^ (4.4 : ℝ) := by
    have e1 : 64 * R ^ 2 * A ^ (4.4 : ℝ) ≤ 64 * R ^ 2 * (κ ^ 5 * Au ^ (4.4 : ℝ)) := by
      have := hpow 4.4 (by norm_num) (by norm_num)
      gcongr
    have e2 : 3 * (d.m / m) * G * Real.sqrt CM ≤ 3 * (2 * Au ^ μ) * G * Real.sqrt CM := by gcongr
    have e3 : 6 * G * Real.sqrt CM * Au ^ μ ≤ Au ^ (4.4 : ℝ) := by
      linarith [mul_nonneg t1 hAμ.le]
    rw [hs₂]; linarith
  have g3 : 0 ≤ 64 * R ^ 2 * A ^ (4.4 : ℝ) + 3 * (d.m / m) * G * Real.sqrt CM := by positivity
  have g4 : Au ^ μ / d.m ≤ 1 / m := by
    rw [le_div_iff₀ hAμ] at hm2
    rw [div_le_div_iff₀ hK hmR]; linarith
  have e : (Au ^ (2.2 : ℝ)) ^ 2 = Au ^ (4.4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAu0.le]; norm_num
  rw [e]
  calc _ ≤ 4 * (pair_C 1 + 1) ^ 2 * (C₀ ^ 2 / d.m) * ((s₁ * Au ^ μ) * (s₂ * Au ^ (4.4 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul g1 g2 g3 (by positivity)) (by positivity)
    _ = 4 * (pair_C 1 + 1) ^ 2 * C₀ ^ 2 * (s₁ * s₂) * Au ^ (4.4 : ℝ) * (Au ^ μ / d.m) := by ring
    _ ≤ 4 * (pair_C 1 + 1) ^ 2 * (C₀ ^ 2 + 1) * (s₁ * s₂) * Au ^ (4.4 : ℝ) * (1 / m) := by
        gcongr
        linarith
    _ = _ := by ring

/-- §14.9, **the bracket for the global bound**: for test vectors with nonzero densities at least
`ε₀A_u³ ≥ 1`, `K/(2A_u^μ) ≤ m` and `μ ≤ 4.4`, `A ≤ κA_u`, the mean of the bracket rate over the
comparison law is at most `C₁A_u⁸/K`. -/
theorem pair_rate_global (C₀ CM R κ ε₀ : ℝ) (hR : 1 ≤ R) (hκ : 1 ≤ κ) (hε : 0 < ε₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (l : ℕ) [NeZero l] (d₀ d : RespData l) (a M δ ζ b : ℝ) (k : ℕ)
      (CL A Au μ : ℝ) (I J : Finset (Site l)) (x y : Site l → ℂ) (N m : ℕ),
      Pair_Pt d₀ d C₀ a M δ ζ b k CM A R CL → Pair_Arg d₀.mass I (ε₀ * Au ^ 3) x →
      Pair_Arg d₀.mass J (ε₀ * Au ^ 3) y →
      (∀ z, x z ≠ 0 → pair_bin (pair_dens d₀.mass x z) ∈ Finset.Icc (-(N : ℤ)) N) →
      (∀ z, y z ≠ 0 → pair_bin (pair_dens d₀.mass y z) ∈ Finset.Icc (-(N : ℤ)) N) →
      0 < m → μ ≤ 4.4 → d.m / (2 * Au ^ μ) ≤ m → 1 ≤ Au → 1 ≤ ε₀ * Au ^ 3 → A ≤ κ * Au →
      ∑ w, pair_cmp2 N m d₀.mass x y w * pair_rate d₀ d 1 w ≤ C₁ * Au ^ 8 / d.m := by
  set E := ε₀ ^ (-(1 / 3) : ℝ) with hE
  have hE0 : 0 < E := by positivity
  set s := R ^ 2 * κ ^ 4 + 6 * 2592 * E * Real.sqrt CM with hs
  have hs0 : 0 < s := by positivity
  refine ⟨(C₀ ^ 2 + 1) * s ^ 2, by positivity, ?_⟩
  intro l _ d₀ d a M δ ζ b k CL A Au μ I J x y N m Q hx hy hb hb' hm hμ hm1 hAu hεA hAκ
  have hc0 := (pair_ward d₀ Q.root₀).2.1
  have hK := Q.state.root.2.1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hA0 : 0 < A := by linarith [Q.state.A_ge]
  have hAu0 : 0 < Au := by linarith
  have hAμ : 0 < Au ^ μ := Real.rpow_pos_of_pos hAu0 _
  have hG : ∀ {I : Finset (Site l)} {u : Site l → ℂ}, Pair_Arg d₀.mass I (ε₀ * Au ^ 3) u →
      ∑ z, d₀.mass z * pair_g d₀.mass u z ≤ 2592 * (E / Au) := by
    intro I u hu
    refine (pair_g_one_high hc0 hεA hu).trans (le_of_eq ?_)
    rw [Real.mul_rpow hε.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hAu0.le, ← hE,
      show ((3 : ℕ) : ℝ) * -(1 / 3) = -1 by norm_num, Real.rpow_neg_one]
    ring
  refine (Q.pair_rate_global_core hx.norm hy.norm hm hb hb' (hG hx) (hG hy)).trans ?_
  have hKm : d.m / m ≤ 2 * Au ^ μ := by
    rw [div_le_iff₀ (by positivity)] at hm1
    rw [div_le_iff₀ hmR]; linarith
  have hq1 := Real.sqrt_nonneg CM
  have e1 : Au ^ μ / Au ≤ Au ^ 4 := by
    rw [div_le_iff₀ hAu0, ← pow_succ, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hAu (by push_cast; linarith)
  have g1 : R ^ 2 * A ^ 4 + 3 * (d.m / m) * (2592 * (E / Au)) * Real.sqrt CM ≤ s * Au ^ 4 := by
    calc _ ≤ R ^ 2 * (κ * Au) ^ 4 + 3 * (2 * Au ^ μ) * (2592 * (E / Au)) * Real.sqrt CM := by
          gcongr
      _ = R ^ 2 * κ ^ 4 * Au ^ 4 + 6 * 2592 * E * Real.sqrt CM * (Au ^ μ / Au) := by ring
      _ ≤ R ^ 2 * κ ^ 4 * Au ^ 4 + 6 * 2592 * E * Real.sqrt CM * Au ^ 4 := by gcongr
      _ = _ := by rw [hs]; ring
  calc _ ≤ C₀ ^ 2 / d.m * (s * Au ^ 4) ^ 2 := by gcongr
    _ = C₀ ^ 2 * s ^ 2 * Au ^ 8 / d.m := by ring
    _ ≤ _ := by gcongr; linarith

end Floor

/-! ### The prior probability with the brackets -/

section Weight

omit [NeZero l] in
private theorem pair_sum_card {c : Site l → ℝ} {I : Finset (Site l)} (hf : ∀ x z, c x ≤ 9 * c z)
    {V : ℝ} (hI : ∑ a ∈ I, c a ≤ V) (z : Site l) : (I.card : ℝ) * c z ≤ 9 * V := by
  calc (I.card : ℝ) * c z = ∑ _a ∈ I, c z := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ I, 9 * c a := Finset.sum_le_sum fun a _ => hf z a
    _ = 9 * ∑ a ∈ I, c a := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by linarith

private theorem pair_sum_log : Real.log (729 / 16) ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  calc (729 / 16 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith
    _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num

open Classical in
/-- §14.9, the two samples on a pair of rectangles of sides at most `3ℓ_u/2`, whose mass is at most
`81/16`, for the rectangles that are eligible at the mesh point `f`. The lower bound of the prior
weight is `e^{−13m}`. -/
theorem pair_sample_wide (Cs : ℝ) (hCs : 1 ≤ Cs) :
    ∃ g η : ℝ, 0 < g ∧ g ≤ 1 ∧ 0 < η ∧ ∀ (l : ℕ) [NeZero l] (c : Site l → ℝ)
      (I J : Finset (Site l)) (Y : Matrix (Site l) (Site l) ℂ) (U K : ℝ) (N m : ℕ),
      (∀ a, 0 < c a) → (∀ x z, c x ≤ 9 * c z) → ∑ a ∈ I, c a ≤ 81 / 16 →
      ∑ a ∈ J, c a ≤ 81 / 16 →
      (2 : ℝ) ^ (-(N : ℝ)) ≤ g → (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ c z) → 0 < m → 0 ≤ K →
      0 < U → MixLe c (restr J * Y * restr I) (Cs * U) →
      (∀ z ∈ I, wNorm 4 c (restr J *ᵥ fun a => Y a z) ≤ Cs * Real.sqrt (K * c z)) →
      Pair_Wit c Y I J 0 (U / 2) → (1 + N : ℝ) ^ 2 / m ≤ η →
      (1 + N : ℝ) ^ 2 * K / (m ^ 2 * U ^ 2) ≤ η →
      ∃ x y, Pair_Arg c I ((2 : ℝ) ^ (-(N : ℝ))) x ∧ Pair_Arg c J ((2 : ℝ) ^ (-(N : ℝ))) y ∧
        U / 4 ≤ ‖y ⬝ᵥ (Y *ᵥ x)‖ ∧
        ∀ Br : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N) → ℝ, (∀ w, 0 ≤ Br w) →
        ∀ B : ℝ, ∑ w, pair_cmp2 N m c x y w * Br w ≤ B → Real.exp (-(13 * m : ℝ)) ≤
          ∑ w ∈ Finset.univ.filter (fun w => U / 8 ≤ ‖pair_val c Y w‖ ∧ Br w ≤ 4 * B),
            pair_prior2 N m I J w := by
  have hCs0 : 0 < Cs := by linarith
  refine ⟨(1 / (16 * Cs)) ^ 3, 1 / (1024 * 16 * 31430 * Cs ^ 2), by positivity, ?_, by positivity,
    ?_⟩
  · refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  intro l _ c I J Y U K N m hc hf hI hJ hNg hN hm hK hU hmix hcol hwit h1 h2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨x, y, hx, hy, hv⟩ := hwit.pair_args hc hI hJ (by positivity) hmix
    (by positivity : 0 ≤ 1 / (16 * Cs))
  have hx' := hx.pair_lower hNg
  have hy' := hy.pair_lower hNg
  have hV4 : (81 / 16 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    rw [show (81 / 16 : ℝ) = (3 / 2) ^ (4 : ℝ) by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hv' : U / 4 ≤ ‖y ⬝ᵥ (Y *ᵥ x)‖ := by
    refine le_trans ?_ hv
    have : 2 * (Cs * U) * (81 / 16 : ℝ) ^ (1 / 4 : ℝ) * (1 / (16 * Cs)) ≤ U / 4 := by
      calc _ ≤ 2 * (Cs * U) * 2 * (1 / (16 * Cs)) := by gcongr
        _ = U / 4 := by field_simp; norm_num
    linarith
  refine ⟨x, y, hx', hy', hv', fun Br hBr B hB => ?_⟩
  have hG := pair_g_one hc hx.norm hx.supp hI
  have herr : 1024 * (1 + N : ℝ) ^ 2 * (2 * (Cs * U) ^ 2 / m +
      Cs ^ 2 * K * (5184 * (81 / 16 + 1)) / m ^ 2) ≤ (U / 4) ^ 2 := by
    calc _ = 1024 * Cs ^ 2 * U ^ 2 * (2 * ((1 + N : ℝ) ^ 2 / m) +
          31428 * ((1 + N : ℝ) ^ 2 * K / (m ^ 2 * U ^ 2))) := by field_simp; ring
      _ ≤ 1024 * Cs ^ 2 * U ^ 2 * (2 * (1 / (1024 * 16 * 31430 * Cs ^ 2)) +
          31428 * (1 / (1024 * 16 * 31430 * Cs ^ 2))) := by gcongr
      _ = _ := by field_simp; norm_num
  have h := pair_sample hc hx' hy' hN hm (V := 9 * (81 / 16)) (by norm_num)
    (fun z _ => pair_sum_card hf hI z) (fun z _ => pair_sum_card hf hJ z) (by positivity) hK hmix
    hcol hG (by positivity) hv' herr Br hBr hB
  rw [show U / 4 / 2 = U / 8 by ring] at h
  refine le_trans (Real.exp_le_exp.2 ?_) h
  have h3 := pair_sum_log
  rw [show (9 * (81 / 16) : ℝ) = 729 / 16 by norm_num]
  nlinarith

/-- The mean of the bracket over a window from the means of the rates. -/
private theorem pair_mean_window {N m : ℕ}
    {P : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N) → ℝ} {ds : ℕ → RespData l} {n : ℕ}
    {Δ : ℕ → ℝ} (hΔ : ∀ i < n, 0 ≤ Δ i) {Z B : ℝ}
    (h : ∀ i < n, ∑ w, P w * pair_rate (ds 0) (ds i) Z w ≤ B) :
    ∑ w, P w * ∑ i ∈ Finset.range n, Δ i * pair_rate (ds 0) (ds i) Z w ≤
      B * ∑ i ∈ Finset.range n, Δ i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  calc _ = Δ i * ∑ w, P w * pair_rate (ds 0) (ds i) Z w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    _ ≤ Δ i * B := mul_le_mul_of_nonneg_left (h i hi') (hΔ i hi')
    _ = _ := mul_comm _ _

open Classical in
/-- §14.9, **the prior weight with the bracket, on pairs**. Let `Y` satisfy the two bounds of
(14.19) [wa:bounds] on the admissible pair `I, J` with the constant `C_*` and have the value `U/2`
on test vectors in `I, J`, `U = A_u^{2.2}` (the conclusion of (14.20) [wa:detect]). Then the lists
of `m = ⌊K/A_u^μ⌋` draws with value at least `U/8` and with bracket over the window at most
`4C₁(U²/m)ΣΔ_i` have prior weight at least `e^{−13m}`, and `m ≥ K^{.25}`. The constants are chosen
in the order of §14.9: `C₁` depends on the gap constant, the low moment `C_L`, `R` and `κ`; `g` on
`C_*`; the floor `B₀` is chosen after `δ₁` and `C_M`; and `K` is large after `C`, the constant of
`A_u ≤ CK^{.17}` and of the number `N` of bins. -/
theorem pair_weight_pair (C₀ CL R κ : ℝ) (hR : 1 ≤ R) (hκ : 1 ≤ κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Cs : ℝ, 1 ≤ Cs → ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧
    ∀ (b θ μ δ CM : ℝ), Pair_Exp (pair_sig b) θ μ → 0 < δ →
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] (ds : ℕ → RespData l) (n : ℕ) (a M : ℝ) (ζ : ℕ → ℝ) (k : ℕ) (A Au Z : ℝ)
      (Δ : ℕ → ℝ) (I J : Finset (Site l)) (Y : Matrix (Site l) (Site l) ℂ) (N : ℕ),
      Pair_Window ds n C₀ a M δ b ζ k CM A R → (∀ i < n, Pair_Low (ds i) δ (ζ i) b CL) →
      200 ≤ k → (∀ i < n, 0 ≤ Δ i) → pair_adm ds n δ b ζ k I J Z → B₀ ≤ Au → A ≤ κ * Au →
      K₀ ≤ (ds 0).m → Au ≤ C * (ds 0).m ^ (0.17 : ℝ) →
      (1 + N : ℝ) ≤ C * (1 + Real.log (ds 0).m) → (2 : ℝ) ^ (-(N : ℝ)) ≤ g →
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (ds 0).mass z) →
      MixLe (ds 0).mass (restr J * Y * restr I) (Cs * Au ^ (2.2 : ℝ)) →
      (∀ z ∈ I, wNorm 4 (ds 0).mass (restr J *ᵥ fun a => Y a z) ≤
        Cs * Real.sqrt ((ds 0).m * (ds 0).mass z)) →
      Pair_Wit (ds 0).mass Y I J 0 (Au ^ (2.2 : ℝ) / 2) →
      (ds 0).m ^ (0.25 : ℝ) ≤ ⌊(ds 0).m / Au ^ μ⌋₊ ∧
      Real.exp (-(13 * ⌊(ds 0).m / Au ^ μ⌋₊ : ℝ)) ≤
        ∑ w ∈ Finset.univ.filter (fun w => Au ^ (2.2 : ℝ) / 8 ≤ ‖pair_val (ds 0).mass Y w‖ ∧
            ∑ i ∈ Finset.range n, Δ i * pair_rate (ds 0) (ds i) Z w ≤
              4 * (C₁ * (Au ^ (2.2 : ℝ)) ^ 2 / ⌊(ds 0).m / Au ^ μ⌋₊ * ∑ i ∈ Finset.range n, Δ i)),
          pair_prior2 N ⌊(ds 0).m / Au ^ μ⌋₊ I J w := by
  obtain ⟨C₁, hC₁, hrate⟩ := pair_rate_pair C₀ CL R κ hR hκ
  refine ⟨C₁, hC₁, fun Cs hCs => ?_⟩
  obtain ⟨g, η, hg, hg1, hη, hsam⟩ := pair_sample_wide Cs hCs
  refine ⟨g, hg, hg1, ?_⟩
  intro b θ μ δ CM E hδ
  obtain ⟨B₀, hB₀, hrate⟩ := hrate b θ μ δ CM E hδ
  refine ⟨B₀, hB₀, fun C hC => ?_⟩
  obtain ⟨K₀, hK₀, hsize⟩ := pair_sample_size C η hC hη
  refine ⟨K₀, hK₀, ?_⟩
  intro l _ ds n a M ζ k A Au Z Δ I J Y N W hL hk hΔ hadm hAu hAκ hK hAuK hNK hNg hN hmix hcol hwit
  have S0 := W.state 0 (Nat.zero_le n)
  have hc0 := (pair_ward _ S0.root).2.1
  have hh : 0 < (ds 0).h := div_pos S0.root.1 S0.root.2.1
  have hAu1 : 1 ≤ Au := hB₀.trans hAu
  have hU : 0 < Au ^ (2.2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := hsize (ds 0).m Au μ N hK hAu1 hAuK E.pair_rows.1.le
    E.sup.le hNK
  obtain ⟨hI0, hJ0, -⟩ := hadm.2 0 (Nat.zero_le n)
  have hy : ∀ x, 0 ≤ (ds 0).y x ∧ (ds 0).y x ≤ 3 / 2 := fun x =>
    ⟨by linarith [S0.y_ge x], S0.y_le x⟩
  have hmI := (pair_rect_mass_scaled hh hy (by norm_num : (0 : ℝ) < 3 / 2) hI0).trans
    (by norm_num : (9 / 4 * (3 / 2) ^ 2 : ℝ) ≤ 81 / 16)
  have hmJ := (pair_rect_mass_scaled hh hy (by norm_num : (0 : ℝ) < 3 / 2) hJ0).trans
    (by norm_num : (9 / 4 * (3 / 2) ^ 2 : ℝ) ≤ 81 / 16)
  refine ⟨m2, ?_⟩
  set m := ⌊(ds 0).m / Au ^ μ⌋₊ with hm
  obtain ⟨x, y, hx, hy', -, hfin⟩ := hsam l (ds 0).mass I J Y (Au ^ (2.2 : ℝ)) (ds 0).m N m hc0
    (pair_mass_flat hh.le S0.y_ge S0.y_le) hmI hmJ hNg hN m1 S0.root.2.1.le hU hmix hcol hwit m5 m6
  refine hfin (fun w => ∑ i ∈ Finset.range n, Δ i * pair_rate (ds 0) (ds i) Z w)
    (fun w => Finset.sum_nonneg fun i hi => mul_nonneg (hΔ i (Finset.mem_range.1 hi))
      (pair_rate_nonneg _ _ _ _)) _ (pair_mean_window hΔ fun i hi => ?_)
  obtain ⟨hIi, hJi, hZi⟩ := hadm.2 i hi.le
  have hmi := W.m_eq i hi.le
  rw [hmi] at m3 m4
  exact hrate l (ds 0) (ds i) a M (ζ i) k A Au Z I J _ _ x y N m (W.pair_pt hi.le (hL i hi)) hk hIi
    hJi hadm.1 hZi hmI hmJ hx hy' (fun z => hx.pair_bins hc0 hN (z := z))
    (fun z => hy'.pair_bins hc0 hN (z := z)) m1 m3 m4 hAu hAκ

open Classical in
/-- §14.9, **the prior weight with the bracket, for the global bound**. Let `Y` satisfy the two
bounds of (14.19) [wa:bounds] with the constant `C_*` and have the value `A_u²/400000` on test
vectors with nonzero densities at least `ε₀A_u³ ≥ 1` in two rectangles of mass at most `9A_u²/4`
(the conclusion of (14.20) [wa:detect]). Then the lists of `m = ⌊K/A_u^μ⌋` draws, `4 ≤ μ ≤ 4.4`,
with value at least `A_u²/800000` and with bracket over the window at most `4C₁(A_u⁸/K)ΣΔ_i` have
prior weight at least `e^{−13m(1 + log A_u)}`. -/
theorem pair_weight_global (C₀ CM R κ Cs ε₀ : ℝ) (hR : 1 ≤ R) (hκ : 1 ≤ κ) (hCs : 1 ≤ Cs)
    (hε : 0 < ε₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] (ds : ℕ → RespData l) (n : ℕ) (a M δ b CL μ : ℝ) (ζ : ℕ → ℝ) (k : ℕ)
      (A Au : ℝ) (Δ : ℕ → ℝ) (I J : Finset (Site l)) (Y : Matrix (Site l) (Site l) ℂ) (N : ℕ),
      Pair_Window ds n C₀ a M δ b ζ k CM A R → (∀ i < n, Pair_Low (ds i) δ (ζ i) b CL) →
      (∀ i < n, 0 ≤ Δ i) → 4 ≤ μ → μ ≤ 4.4 → 1 ≤ Au → 1 ≤ ε₀ * Au ^ 3 → A ≤ κ * Au →
      K₀ ≤ (ds 0).m → Au ≤ C * (ds 0).m ^ (0.17 : ℝ) →
      (1 + N : ℝ) ≤ C * (1 + Real.log (ds 0).m) →
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (ds 0).mass z) →
      ∑ z ∈ I, (ds 0).mass z ≤ 9 / 4 * Au ^ 2 → ∑ z ∈ J, (ds 0).mass z ≤ 9 / 4 * Au ^ 2 →
      MixLe (ds 0).mass Y (Cs * Au ^ 2) →
      (∀ z, wNorm 4 (ds 0).mass (fun a => Y a z) ≤ Cs * Real.sqrt ((ds 0).m * (ds 0).mass z)) →
      Pair_Wit (ds 0).mass Y I J (ε₀ * Au ^ 3) (Au ^ 2 / 400000) →
      (ds 0).m ^ (0.25 : ℝ) ≤ ⌊(ds 0).m / Au ^ μ⌋₊ ∧
      Real.exp (-(13 * ⌊(ds 0).m / Au ^ μ⌋₊ * (1 + Real.log Au) : ℝ)) ≤
        ∑ w ∈ Finset.univ.filter (fun w => Au ^ 2 / 800000 ≤ ‖pair_val (ds 0).mass Y w‖ ∧
            ∑ i ∈ Finset.range n, Δ i * pair_rate (ds 0) (ds i) 1 w ≤
              4 * (C₁ * Au ^ 8 / (ds 0).m * ∑ i ∈ Finset.range n, Δ i)),
          pair_prior2 N ⌊(ds 0).m / Au ^ μ⌋₊ I J w := by
  obtain ⟨C₁, hC₁, hrate⟩ := pair_rate_global C₀ CM R κ ε₀ hR hκ hε
  obtain ⟨η, hη, hsam⟩ := pair_sample_global Cs ε₀ hCs hε
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨K₀, hK₀, hsize⟩ := pair_sample_size C η hC hη
  refine ⟨K₀, hK₀, ?_⟩
  intro l _ ds n a M δ b CL μ ζ k A Au Δ I J Y N W hL hΔ hμ hμ' hAu hεA hAκ hK hAuK hNK hN hmI hmJ
    hmix hcol hwit
  have S0 := W.state 0 (Nat.zero_le n)
  have hc0 := (pair_ward _ S0.root).2.1
  have hh : 0 < (ds 0).h := div_pos S0.root.1 S0.root.2.1
  obtain ⟨m1, m2, m3, m4, m5, -, m7⟩ := hsize (ds 0).m Au μ N hK hAu hAuK hμ hμ' hNK
  refine ⟨m2, ?_⟩
  set m := ⌊(ds 0).m / Au ^ μ⌋₊ with hm
  obtain ⟨x, y, hx, hy, hb, hb', -, hfin⟩ := hsam l (ds 0).mass I J Y Au (ds 0).m N m hc0
    (pair_mass_flat hh.le S0.y_ge S0.y_le) hAu hεA hmI hmJ hN m1 S0.root.2.1.le hmix hcol hwit m5 m7
  refine hfin (fun w => ∑ i ∈ Finset.range n, Δ i * pair_rate (ds 0) (ds i) 1 w)
    (fun w => Finset.sum_nonneg fun i hi => mul_nonneg (hΔ i (Finset.mem_range.1 hi))
      (pair_rate_nonneg _ _ _ _)) _ (pair_mean_window hΔ fun i hi => ?_)
  have hmi := W.m_eq i hi.le
  rw [hmi] at m3 ⊢
  exact hrate l (ds 0) (ds i) a M δ (ζ i) b k CL A Au μ I J x y N m (W.pair_pt hi.le (hL i hi))
    hx hy hb hb' m1 hμ' m3 hAu hεA hAκ

/-- §14.9, the exponent of the maximal inequality on pairs: over a window with `kΣΔ_i ≤ 100`, the
value `U/8` against the bracket `4C₁(U²/m)T` has the exponent `v²/(2·bracket) ≥ km/(51200C₁)`, so it
is at least `qm` for `k ≥ 51200C₁q`. This is the choice of `k` after the low constants. -/
theorem pair_exponent_pair {C₁ U T q : ℝ} {k m : ℕ} (hC₁ : 0 < C₁) (hU : 0 < U) (hm : 0 < m)
    (hT : 0 < T) (hkT : k * T ≤ 100) (hk : 51200 * C₁ * q ≤ k) :
    q * m ≤ (U / 8) ^ 2 / (2 * (4 * (C₁ * U ^ 2 / m * T))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (U / 8) ^ 2 / (2 * (4 * (C₁ * U ^ 2 / m * T))) = m / (512 * C₁ * T) := by
    field_simp; norm_num
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : 512 * C₁ * q * T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hk hT.le
    linarith
  calc q * m * (512 * C₁ * T) = m * (512 * C₁ * q * T) := by ring
    _ ≤ m * 1 := by gcongr
    _ = m := mul_one _

/-- §14.9, the exponent of the maximal inequality for the global bound: the value `A_u²/800000`
against the bracket `4C₁(A_u⁸/K)T`, `T ≤ T₀`, has an exponent at least `qm(1 + log A_u)` when
`m ≤ K/A_u^μ` and `A_u` is above a floor. This is `K/A_u⁴ ≥ mA_u^{μ−4}`. -/
theorem Pair_Exp.pair_exponent_global {σ θ μ : ℝ} (E : Pair_Exp σ θ μ) (C₁ T₀ q : ℝ)
    (hC₁ : 0 < C₁) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (A K T : ℝ) (m : ℕ), B₀ ≤ A → 0 < K → 0 < T → T ≤ T₀ → m ≤ K / A ^ μ →
      q * m * (1 + Real.log A) ≤ (A ^ 2 / 800000) ^ 2 / (2 * (4 * (C₁ * A ^ 8 / K * T))) := by
  obtain ⟨B₀, hB₀, h⟩ := E.pair_floor (|q| * (800000 ^ 2 * 8 * C₁ * T₀))
  refine ⟨B₀, hB₀, fun A K T m hA hK hT hTT hm => ?_⟩
  have hA1 : 1 ≤ A := hB₀.trans hA
  have hA0 : 0 < A := by linarith
  have hAμ : 0 < A ^ μ := Real.rpow_pos_of_pos hA0 _
  have hlog := Real.log_nonneg hA1
  have h1 := (h A hA).2.2
  rw [show A ^ (4 : ℝ) = A ^ 4 by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at h1
  have e : (A ^ 2 / 800000) ^ 2 / (2 * (4 * (C₁ * A ^ 8 / K * T))) =
      K / (800000 ^ 2 * 8 * C₁ * T * A ^ 4) := by field_simp; norm_num
  rw [e, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hAμ] at hm
  refine le_of_mul_le_mul_right ?_ hAμ
  calc q * m * (1 + Real.log A) * (800000 ^ 2 * 8 * C₁ * T * A ^ 4) * A ^ μ
      ≤ |q| * m * (1 + Real.log A) * (800000 ^ 2 * 8 * C₁ * T₀ * A ^ 4) * A ^ μ := by
        gcongr
        exact le_abs_self q
    _ = m * A ^ μ * (|q| * (800000 ^ 2 * 8 * C₁ * T₀) * (1 + Real.log A) * A ^ 4) := by ring
    _ ≤ K * A ^ μ := by
        have h0 : 0 ≤ |q| * (800000 ^ 2 * 8 * C₁ * T₀) * (1 + Real.log A) * A ^ 4 := by
          have : 0 ≤ T₀ := hT.le.trans hTT
          positivity
        exact mul_le_mul hm h1 h0 hK.le

end Weight

/-! ### The low moment and the polynomial weight from the stopped bundle -/

section Bundle

/-- The constant of the low moment in terms of the rate `δ_{100}` of the fourth tests of §14.8 and
the bound `Q` of the fourth moments. It is fixed before `k`, `δ₁` and the floor. -/
def pair_CL (dl Q : ℝ) : ℝ := 1024 / dl ^ 8 * Q + 1

/-- `(1 + r)⁸ ≤ 256δ_l^{−8}(1 + (δ_lr)^{400})`. -/
theorem pair_eight_le {dl r : ℝ} (h0 : 0 < dl) (h1 : dl ≤ 1) (hr : 0 ≤ r) :
    (1 + r) ^ 8 ≤ 256 / dl ^ 8 * (1 + (dl * r) ^ 400) := by
  have hy : 0 ≤ dl * r := by positivity
  have h2 : (dl * (1 + r)) ^ 8 ≤ 256 * (1 + (dl * r) ^ 400) := by
    have h3 : dl * (1 + r) ≤ 2 * max 1 (dl * r) := by
      have := le_max_left 1 (dl * r)
      have := le_max_right 1 (dl * r)
      linarith
    refine (pow_le_pow_left₀ (by positivity) h3 8).trans ?_
    rcases le_total (dl * r) 1 with h | h
    · rw [max_eq_left h]
      have : 0 ≤ (dl * r) ^ 400 := by positivity
      norm_num; linarith
    · rw [max_eq_right h, mul_pow]
      have := pow_le_pow_right₀ h (show 8 ≤ 400 by norm_num)
      norm_num; linarith
  rw [mul_pow] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The low moment of the polynomial weight (`ζ = 0`) from `∫D² ≤ Q` and the fourth tests of §14.8
at the order `400`: `Pair_Low` with `C_L = pair_CL δ_{100} Q`, for every `δ₁`. -/
theorem pair_low_poly {d : RespData l} (hc : ∀ z, 0 ≤ d.mass z) {dl Q b : ℝ} (h0 : 0 < dl)
    (h1 : dl ≤ 1) (hb : 0 < b) (δ : ℝ) (hJ : ∀ x, ∑ z, d.mass z * d.D x z ^ 2 ≤ Q)
    (hF : ∀ x, ∑ z, d.mass z * (dl * d.rho x z) ^ 400 * d.D x z ^ 2 ≤ Q) :
    Pair_Low d δ 0 b (pair_CL dl Q) := by
  intro x
  have hQ : 0 ≤ Q := (Finset.sum_nonneg fun z _ => mul_nonneg (hc z) (sq_nonneg _)).trans (hJ x)
  calc _ ≤ ∑ z, 256 / dl ^ 8 * (d.mass z * d.D x z ^ 2 +
        d.mass z * (dl * d.rho x z) ^ 400 * d.D x z ^ 2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have e : Real.exp (4 * (δ * 0 * d.rho x z) ^ b) = 1 := by
          rw [mul_zero, zero_mul, Real.zero_rpow hb.ne', mul_zero, Real.exp_zero]
        rw [e, mul_one]
        have := mul_le_mul_of_nonneg_left (pair_eight_le h0 h1 (pair_rho_nonneg d x z))
          (mul_nonneg (hc z) (sq_nonneg (d.D x z)))
        linarith
    _ ≤ 256 / dl ^ 8 * (Q + Q) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have := hJ x
        have := hF x
        gcongr
    _ ≤ _ := by
        rw [pair_CL]
        have : 0 ≤ 512 / dl ^ 8 * Q := by positivity
        have e : 1024 / dl ^ 8 * Q = 256 / dl ^ 8 * (Q + Q) + 512 / dl ^ 8 * Q := by ring
        linarith

/-- The low moment of the exponential weight, §14.9: for `δ₁ ≤ δ_*` the moment with the factor
`e^{4(δ₁ζρ)^b}`, `0 ≤ ζ ≤ ζ' ≤ 1`, has the same constant `pair_CL δ_{100} Q`, by the row tests of
(14.12) [wa:decline] with the ramp value `ζ'`. The value of `Q` is known before `δ_*`. -/
theorem pair_low_exp {δR τ dl b : ℝ} (Q : ℝ) (hδR : 0 < δR) (h0 : 0 < dl) (h1 : dl ≤ 1)
    (hb : 0 < b) (hτ : 0 < τ) (hQ : 0 ≤ Q) :
    ∃ δs : ℝ, 0 < δs ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (δ ζ ζ' : ℝ), (∀ z, 0 ≤ d.mass z) →
      0 ≤ δ → δ ≤ δs → 0 ≤ ζ → ζ ≤ ζ' → ζ' ≤ 1 → (∀ x, ∑ z, d.mass z * d.D x z ^ 2 ≤ Q) →
      (∀ x, ∑ z, d.mass z * (dl * d.rho x z) ^ 400 * d.D x z ^ 2 ≤ Q) →
      (∀ x, ∑ z, d.mass z * rowWt δR ζ' b τ (rDist d 1 x z) ^ 4 * d.D x z ^ 2 ≤ Q) →
      Pair_Low d δ ζ b (pair_CL dl Q) := by
  obtain ⟨δs, hδs, h⟩ := pair_low_moment (δR := δR) (τ := τ) (η := 1 / (3 * (Q + 1))) hδR h0 h1 hb
    hτ (by positivity)
  refine ⟨δs, hδs, ?_⟩
  intro l _ d δ ζ ζ' hc hδ hδ' hζ hζζ hζ1 hJ hF hW x
  have e0 := pow_pos h0 8
  calc _ ≤ ∑ z, (2 * (256 / dl ^ 8) * (d.mass z * d.D x z ^ 2 +
        d.mass z * (dl * d.rho x z) ^ 400 * d.D x z ^ 2) +
        1 / (3 * (Q + 1)) * (d.mass z * d.D x z ^ 2 +
          d.mass z * (dl * d.rho x z) ^ 400 * d.D x z ^ 2 +
          d.mass z * rowWt δR ζ' b τ (rDist d 1 x z) ^ 4 * d.D x z ^ 2)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hr := pair_rho_nonneg d x z
        have e1 : (1 + d.rho x z) ^ 8 * Real.exp (4 * (δ * ζ * d.rho x z) ^ b) ≤
            (1 + d.rho x z) ^ 8 * Real.exp (4 * (δ * ζ' * d.rho x z) ^ b) := by gcongr
        have e2 := e1.trans (h δ ζ' (d.rho x z) hδ hδ' (hζ.trans hζζ) hζ1 hr)
        have e3 := pair_eight_le h0 h1 hr
        have e4 : (1 + d.rho x z) ^ 8 * Real.exp (4 * (δ * ζ * d.rho x z) ^ b) ≤
            2 * (256 / dl ^ 8 * (1 + (dl * d.rho x z) ^ 400)) +
              1 / (3 * (Q + 1)) * (1 + (dl * d.rho x z) ^ 400 +
                rowWt δR ζ' b τ (d.rho x z) ^ 4) := by linarith
        have e5 := mul_le_mul_of_nonneg_left e4 (mul_nonneg (hc z) (sq_nonneg (d.D x z)))
        rw [rDist, div_one]
        linarith
    _ ≤ 2 * (256 / dl ^ 8) * (Q + Q) + 1 / (3 * (Q + 1)) * (Q + Q + Q) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        have := hJ x
        have := hF x
        have := hW x
        gcongr
    _ ≤ _ := by
        have e1 : 1 / (3 * (Q + 1)) * (Q + Q + Q) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
        have e2 : 2 * (256 / dl ^ 8) * (Q + Q) = 1024 / dl ^ 8 * Q := by ring
        rw [pair_CL]; linarith

/-- §14.9: the three fourth moments of a state of the stopped bundle for `s ≥ 30Λ`, at the length
factor `1`: `∫D² ≤ Q`, `∫(δ_{l'}ρ)^{4l'}D² ≤ Q` for `100 ≤ l' ≤ fourthMax`, and the fourth row of
(14.12) [wa:decline] with the current ramp. -/
theorem pair_bundle_moments {t2 : Tier2} {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {c : Ctx} {Δ : ℝ}
    {Fam : Set (Site l → ℝ)} {Mo : ℕ} {d₀ : RespData l} {c₀ : ℝ} {m : ℂ} {dF : RespData l} {sF : ℝ}
    {d : RespData l} {s Q : ℝ} (hB : ProvBundleF t2 t4 t6 t8 c Δ Fam Mo d₀ c₀ m dF sF d s)
    (hs : c.j30 ≤ s) (hcap : capLen c.𝔟 c.s₀ s = 1) (hBQ : c.B s ≤ Q)
    (hB4 : rowB4 c.𝔪 c.j30 s ≤ Q) :
    (∀ x, ∑ z, d.mass z * d.D x z ^ 2 ≤ Q) ∧
      (∀ l' : ℕ, 100 ≤ l' → l' ≤ fourthMax t4 Mo → ∀ x,
        ∑ z, d.mass z * (t4.δl l' * d.rho x z) ^ (4 * l') * d.D x z ^ 2 ≤ Q) ∧
      ∀ x, ∑ z, d.mass z * rowWt t6.δR (zetaRamp t6.ζm sF s) t6.bS t6.τ (rDist d 1 x z) ^ 4 *
        d.D x z ^ 2 ≤ Q := by
  obtain ⟨hO, -, -, -, -, -, hrow, -, -, hfour, -⟩ := hB
  obtain ⟨-, -, -, -, -, hJ, -⟩ := hO
  refine ⟨fun x => ?_, fun l' hl' hl'M x => ?_, fun x => ?_⟩
  · refine le_trans ?_ (hJ.trans hBQ)
    have h1 := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    unfold RespData.J
    refine le_trans (le_of_eq ?_) h1
    simp only [mul_zero, pow_zero, mul_one]
  · exact ((hfour hs) l' hl' hl'M x).trans (by rw [one_mul]; exact hB4)
  · have h1 := hrow.2.2 hs x
    rw [hcap, one_mul] at h1
    exact h1.trans hB4

end Bundle

end Anderson2D.Stage
