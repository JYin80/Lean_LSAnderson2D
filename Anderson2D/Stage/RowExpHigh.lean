module

public import Anderson2D.Stage.BaseBranch
public import Anderson2D.Stage.BaseLocal
public import Anderson2D.Stage.RowExpShell

/-!
# The drift of `Z_h` in the exponential row tests

The functional `Z_h = ∑_xz h(r_xz)²|C_xz|²/(l²β)` of (14.11) [wa:high], §14.5 of Proposition 8
[wa:prop], along the internal flow of a stage: the generator and the noise of `Z_h` with the
smoothly declining lengths `r e^{−3(s−s_i)/16}`, the upper drift
`C_* Z_h − (3b/8)∑ h² log h |C|²/(l²β)`, its absorption into a constant by the factor `log h`, and
the comparison of the declining lengths with the lengths of (14.1) [wa:caps] at the later time.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The functional and the coefficients of `C` -/

/-- `∑_xz w_xz²|C_xz|²/(l²β)`, the functional `Z_h` of (14.11) [wa:high] for the weight `w`. -/
def rowExpHigh_Z (d : RespData l) (w : Site l → Site l → ℝ) : ℝ :=
  (∑ x, ∑ z, w x z ^ 2 * ‖d.C x z‖ ^ 2) / ((l : ℝ) ^ 2 * d.β)

/-- The exterior leg `½(Im u_x(j) + Im u_z(j))C_xz` of the noise of `C` in (13.2) [cl:coeff]. -/
def rowExpHigh_leg (d : RespData l) (j : Site l) : Matrix (Site l) (Site l) ℂ :=
  of fun x z => ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z

/-- The noise coefficient of `C` in the direction `j`: `N(j)` plus the exterior leg, (13.2)
[cl:coeff]. -/
def rowExpHigh_nC (d : RespData l) (j : Site l) : Matrix (Site l) (Site l) ℂ :=
  of fun x z => d.Nxi j x z + (((d.u j x).im + (d.u j z).im) / 2 : ℝ) * d.C x z

/-- The drift of `C`, (13.2) [cl:coeff]: `−C + C𝒱C`, the field drift and the mixed term. -/
def rowExpHigh_LC (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  of fun x z => -d.C x z + (d.C * d.Vc * d.C) x z +
    (((d.v x).im + (d.v z).im) / 2 -
      (∑ i, ((d.u i x).im - (d.u i z).im) ^ 2) / 8 : ℝ) * d.C x z +
    (∑ i, (((d.u i x).im + (d.u i z).im : ℝ) : ℂ) * d.Nxi i x z) / 2

section Pointwise

variable {d : RespData l} {h : Site l → Site l → ℝ} {ω η V : ℝ}

/-- `|N⁰(j)_xz|² = |C_xj|²|C_jz|²/(Kc_j)`. -/
private theorem rowExpHigh_N0_sq (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (j x z : Site l) :
    ‖d.N0 j x z‖ ^ 2 = ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j) := by
  have e : d.N0 j x z =
      -(d.C x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * d.C j z) := by
    simp only [RespData.N0, Matrix.neg_apply, Matrix.mul_apply (N := d.C), mul_diagonal,
      RespData.Zdir]
    rw [Finset.sum_eq_single j (fun y _ hy => by simp [hy]) (by simp)]
    simp only [ite_true]
  rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hc j)).le]
  ring

/-- `N(j) = N⁰(j) + N¹(j)`. -/
private theorem rowExpHigh_Nxi (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.Nxi j = d.N0 j + d.N1 j := by
  have e : d.ξ j = d.Zdir j - d.u j := funext fun x => by
    rw [Pi.sub_apply, loc_u_eq d hdet j x]
    ring
  rw [RespData.Nxi, RespData.N0, RespData.N1, e]
  have e2 : (diagonal (d.Zdir j - d.u j) : Matrix (Site l) (Site l) ℂ) =
      diagonal (d.Zdir j) - diagonal (d.u j) := (diagonal_sub _ _).symm
  rw [e2, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- The relative variance `η²` of the field gives `∑_j‖leg(j)‖_h² ≤ η²‖C‖_h²`. -/
theorem rowExpHigh_leg_le (hη : 0 ≤ η) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2) :
    Real.sqrt (∑ j, rowExpShell_nrm h (rowExpHigh_leg d j) ^ 2) ≤ η * rowExpShell_nrm h d.C := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hη (rowExpShell_nrm_nonneg _ _), ?_⟩
  simp only [mul_pow, rowExpShell_nrm_sq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 : ∀ j, h x z ^ 2 * ‖rowExpHigh_leg d j x z‖ ^ 2 ≤
      (h x z ^ 2 * ‖d.C x z‖ ^ 2) * (1 / 2 * ‖d.u j x‖ ^ 2 + 1 / 2 * ‖d.u j z‖ ^ 2) := fun j => by
    have a1 := sq_le_sq' (abs_le.1 (Complex.abs_im_le_norm (d.u j x))).1
      (abs_le.1 (Complex.abs_im_le_norm (d.u j x))).2
    have a2 := sq_le_sq' (abs_le.1 (Complex.abs_im_le_norm (d.u j z))).1
      (abs_le.1 (Complex.abs_im_le_norm (d.u j z))).2
    have a3 : (((d.u j x).im + (d.u j z).im) / 2) ^ 2 ≤
        1 / 2 * ‖d.u j x‖ ^ 2 + 1 / 2 * ‖d.u j z‖ ^ 2 := by
      nlinarith [sq_nonneg ((d.u j x).im - (d.u j z).im)]
    rw [rowExpHigh_leg, of_apply, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    calc _ = (h x z ^ 2 * ‖d.C x z‖ ^ 2) * (((d.u j x).im + (d.u j z).im) / 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a3 (by positivity)
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [hu x, hu z]) (by positivity)

/-- The internal noise square: the two-step bound `6‖C‖_h²` for `N⁰` and the insertion bound for
`N¹` give `(∑_j‖N(j)‖_h²)^{1/2} ≤ (√6 + ω)‖C‖_h`. -/
theorem rowExpHigh_Nxi_le (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hN0 : ∑ x, ∑ z, h x z ^ 2 * ∑ j, ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j) ≤
      6 * ∑ x, ∑ z, h x z ^ 2 * ‖d.C x z‖ ^ 2)
    (hN1 : Real.sqrt (∑ j, rowExpShell_nrm h (d.C * diagonal (d.u j) * d.C) ^ 2) ≤
      ω * rowExpShell_nrm h d.C) :
    Real.sqrt (∑ j, rowExpShell_nrm h (d.Nxi j) ^ 2) ≤
      (Real.sqrt 6 + ω) * rowExpShell_nrm h d.C := by
  have h0 : Real.sqrt (∑ j, rowExpShell_nrm h (d.N0 j) ^ 2) ≤
      Real.sqrt 6 * rowExpShell_nrm h d.C := by
    rw [rowExpShell_nrm, ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) hN0)
    simp only [rowExpShell_nrm_sq, rowExpHigh_N0_sq hm hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have h1 := rowExpShell_nrm_sum (w := h) Finset.univ fun (i : Bool) (j : Site l) =>
    cond i (d.N0 j) (d.N1 j)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← rowExpHigh_Nxi hdet] at h1
  rw [add_mul]
  exact h1.trans (add_le_add h0 hN1)

/-- The noise of `C` in the weighted Hilbert–Schmidt norm:
`(∑_j‖dC(j)‖_h²)^{1/2} ≤ (√6 + ω + η)‖C‖_h`. -/
theorem rowExpHigh_nC_le (hη : 0 ≤ η) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2)
    (hN : Real.sqrt (∑ j, rowExpShell_nrm h (d.Nxi j) ^ 2) ≤
      (Real.sqrt 6 + ω) * rowExpShell_nrm h d.C) :
    Real.sqrt (∑ j, rowExpShell_nrm h (rowExpHigh_nC d j) ^ 2) ≤
      (Real.sqrt 6 + ω + η) * rowExpShell_nrm h d.C := by
  have e : ∀ j, rowExpHigh_nC d j = d.Nxi j + rowExpHigh_leg d j := fun j => rfl
  have h1 := rowExpShell_nrm_sum (w := h) Finset.univ fun (i : Bool) (j : Site l) =>
    cond i (d.Nxi j) (rowExpHigh_leg d j)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← e] at h1
  rw [add_mul]
  exact h1.trans (add_le_add hN (rowExpHigh_leg_le hη hu))

/-- The pairing of `C` with its drift at one entry. -/
private theorem rowExpHigh_LC_pt (hv : ∀ x, ‖d.v x‖ ≤ V) (x z : Site l) :
    2 * ((starRingEnd ℂ) (d.C x z) * rowExpHigh_LC d x z).re ≤
      (-2 + 2 * V) * ‖d.C x z‖ ^ 2 + 2 * (‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖) +
        2 * ∑ i, ‖rowExpHigh_leg d i x z‖ * ‖d.Nxi i x z‖ := by
  set c := d.C x z with hc
  set T := (d.C * d.Vc * d.C) x z with hT
  set a : ℝ := ((d.v x).im + (d.v z).im) / 2 -
    (∑ i, ((d.u i x).im - (d.u i z).im) ^ 2) / 8 with ha
  have hcc : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj']
    push_cast
    ring
  have hle : ∀ w : ℂ, ((starRingEnd ℂ) c * w).re ≤ ‖c‖ * ‖w‖ := fun w =>
    (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have e : (starRingEnd ℂ) c * rowExpHigh_LC d x z = -((‖c‖ ^ 2 : ℝ) : ℂ) +
      (starRingEnd ℂ) c * T + ((a * ‖c‖ ^ 2 : ℝ) : ℂ) +
      ∑ i, (starRingEnd ℂ) c *
        ((((d.u i x).im + (d.u i z).im) / 2 : ℝ) * d.Nxi i x z) := by
    rw [rowExpHigh_LC, of_apply, ← Finset.mul_sum]
    have e1 : (∑ i, (((d.u i x).im + (d.u i z).im : ℝ) : ℂ) * d.Nxi i x z) / 2 =
        ∑ i, (((((d.u i x).im + (d.u i z).im) / 2 : ℝ)) : ℂ) * d.Nxi i x z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [e1, ← hc, ← hT, ← ha]
    have e2 : ((a * ‖c‖ ^ 2 : ℝ) : ℂ) = (a : ℂ) * ((starRingEnd ℂ) c * c) := by
      rw [hcc]
      push_cast
      ring
    rw [e2, ← hcc]
    ring
  have hleg : ∀ i, ((starRingEnd ℂ) c *
      ((((d.u i x).im + (d.u i z).im) / 2 : ℝ) * d.Nxi i x z)).re ≤
        ‖rowExpHigh_leg d i x z‖ * ‖d.Nxi i x z‖ := fun i => by
    refine (hle _).trans (le_of_eq ?_)
    rw [rowExpHigh_leg, of_apply, norm_mul, norm_mul]
    ring
  have hav : a ≤ V := by
    have h1 := (Complex.abs_im_le_norm (d.v x)).trans (hv x)
    have h2 := (Complex.abs_im_le_norm (d.v z)).trans (hv z)
    have h3 : 0 ≤ ∑ i, ((d.u i x).im - (d.u i z).im) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [ha]
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  rw [e]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_sum]
  have h1 := hle T
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hleg i
  have h3 := mul_le_mul_of_nonneg_right hav (sq_nonneg ‖c‖)
  linarith

/-- §14.5, the upper drift of `∑ h²|C|²` without the weight decline: with the insertion factor `ω`
of (14.13) [wa:shells], the relative variance `η²` of the field and `|v| ≤ V`,
`∑ h²(2Re(C̄ 𝓛C) + ∑_j|dC(j)|²) ≤ (−2 + 2V + 2ω + 2η(√6 + ω) + (√6 + ω + η)²)∑ h²|C|²`. -/
theorem rowExpHigh_state (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hω : 0 ≤ ω) (hη : 0 ≤ η) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2) (hv : ∀ x, ‖d.v x‖ ≤ V)
    (hN0 : ∑ x, ∑ z, h x z ^ 2 * ∑ j, ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j) ≤
      6 * ∑ x, ∑ z, h x z ^ 2 * ‖d.C x z‖ ^ 2)
    (hN1 : Real.sqrt (∑ j, rowExpShell_nrm h (d.C * diagonal (d.u j) * d.C) ^ 2) ≤
      ω * rowExpShell_nrm h d.C)
    (hT : rowExpShell_nrm h (d.C * d.Vc * d.C) ≤ ω * rowExpShell_nrm h d.C) :
    ∑ x, ∑ z, h x z ^ 2 * (2 * ((starRingEnd ℂ) (d.C x z) * rowExpHigh_LC d x z).re +
        ∑ j, ‖rowExpHigh_nC d j x z‖ ^ 2) ≤
      (-2 + 2 * V + 2 * ω + 2 * (η * (Real.sqrt 6 + ω)) + (Real.sqrt 6 + ω + η) ^ 2) *
        ∑ x, ∑ z, h x z ^ 2 * ‖d.C x z‖ ^ 2 := by
  set N := rowExpShell_nrm h d.C with hNdef
  have hNn : 0 ≤ N := rowExpShell_nrm_nonneg _ _
  have hNxi := rowExpHigh_Nxi_le hm hc hdet hN0 hN1
  have hnC := rowExpHigh_nC_le hη hu hNxi
  have hleg := rowExpHigh_leg_le (h := h) hη hu
  have hs6 := Real.sqrt_nonneg (6 : ℝ)
  have hNN : ∑ x, ∑ z, h x z ^ 2 * ‖d.C x z‖ ^ 2 = N ^ 2 := (rowExpShell_nrm_sq h d.C).symm
  have e1 : ∑ x, ∑ z, h x z ^ 2 * ∑ j, ‖rowExpHigh_nC d j x z‖ ^ 2 =
      ∑ j, rowExpShell_nrm h (rowExpHigh_nC d j) ^ 2 := by
    simp only [rowExpShell_nrm_sq, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have b1 : ∑ x, ∑ z, h x z ^ 2 * ∑ j, ‖rowExpHigh_nC d j x z‖ ^ 2 ≤
      (Real.sqrt 6 + ω + η) ^ 2 * N ^ 2 := by
    rw [e1, ← mul_pow, ← Real.sqrt_le_left (by positivity)]
    exact hnC
  have b2 := (rowExpShell_pair h d.C (d.C * d.Vc * d.C)).trans
    (mul_le_mul_of_nonneg_left hT hNn)
  have b3 : ∑ x, ∑ z, h x z ^ 2 * ∑ i, ‖rowExpHigh_leg d i x z‖ * ‖d.Nxi i x z‖ ≤
      (η * N) * ((Real.sqrt 6 + ω) * N) := by
    have e2 : ∑ x, ∑ z, h x z ^ 2 * ∑ i, ‖rowExpHigh_leg d i x z‖ * ‖d.Nxi i x z‖ =
        ∑ i, ∑ x, ∑ z, h x z ^ 2 * (‖rowExpHigh_leg d i x z‖ * ‖d.Nxi i x z‖) := by
      simp only [Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [e2]
    refine (Finset.sum_le_sum fun i _ =>
      rowExpShell_pair h (rowExpHigh_leg d i) (d.Nxi i)).trans ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    exact mul_le_mul hleg hNxi (Real.sqrt_nonneg _) (by positivity)
  have b4 : ∑ x, ∑ z, h x z ^ 2 * (2 * ((starRingEnd ℂ) (d.C x z) * rowExpHigh_LC d x z).re) ≤
      (-2 + 2 * V) * N ^ 2 + 2 * (∑ x, ∑ z, h x z ^ 2 *
        (‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖)) +
        2 * ∑ x, ∑ z, h x z ^ 2 * ∑ i, ‖rowExpHigh_leg d i x z‖ * ‖d.Nxi i x z‖ := by
    rw [← hNN]
    simp only [Finset.mul_sum (Finset.univ : Finset (Site l)) _ (-2 + 2 * V),
      Finset.mul_sum (Finset.univ : Finset (Site l)) _ (2 : ℝ), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    refine (mul_le_mul_of_nonneg_left (rowExpHigh_LC_pt hv x z) (sq_nonneg _)).trans
      (le_of_eq ?_)
    ring
  simp only [mul_add (h _ _ ^ 2), Finset.sum_add_distrib]
  rw [hNN]
  refine (add_le_add b4 b1).trans ?_
  nlinarith [b2, b3]

end Pointwise

/-! ### The generator and the noise of the declining functional -/

section Flow

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 δ ζ b : ℝ}
  {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
  {r : Site l → Site l → ℝ}

/-- The weight `h` at the time `t` with the lengths `r` of the time `s` declining as
`r e^{−3(t−s)/16}` (§14.5). -/
def rowExpHigh_wt (δ ζ b : ℝ) (r : Site l → Site l → ℝ) (s t : ℝ) (x z : Site l) : ℝ :=
  rowH δ ζ b (r x z * Real.exp (-(3 / 16 * (t - s))))

/-- `Z_h` along a branch from the time `s`, with the declining lengths. -/
def rowExpHigh_F (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (δ ζ b : ℝ) (r : Site l → Site l → ℝ) (s : ℝ)
    (p' : (Site l → ℝ) × ℝ) : ℝ :=
  rowExpHigh_Z (baseBranch H0 E γ Y ν p') (rowExpHigh_wt δ ζ b r s p'.2)

omit [NeZero l] in
/-- At the initial time the declining weight is `h`. -/
theorem rowExpHigh_wt_self (δ ζ b : ℝ) (r : Site l → Site l → ℝ) (s : ℝ) (x z : Site l) :
    rowExpHigh_wt δ ζ b r s s x z = rowH δ ζ b (r x z) := by
  rw [rowExpHigh_wt, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]

/-- At the initial state the declining functional is `Z_h`. -/
theorem rowExpHigh_F_self : rowExpHigh_F H0 E γ Y ν δ ζ b r p.2 p =
    rowExpHigh_Z (baseBranch H0 E γ Y ν p) fun x z => rowH δ ζ b (r x z) := by
  rw [rowExpHigh_F]
  exact congrArg _ (funext fun x => funext fun z => rowExpHigh_wt_self δ ζ b r p.2 x z)

/-- The coefficient `h²/(l²β)` of `|C_xz|²` as a function of time. -/
def rowExpHigh_w (l : ℕ) (γ Y δ ζ b r s t : ℝ) : ℝ :=
  rowH δ ζ b (r * Real.exp (-(3 / 16 * (t - s)))) ^ 2 / ((l : ℝ) ^ 2 * (Y ^ 2 * remVar γ t))

/-- The functional as a sum over the entries. -/
private theorem rowExpHigh_F_eq (s : ℝ) (p' : (Site l → ℝ) × ℝ) :
    rowExpHigh_F H0 E γ Y ν δ ζ b r s p' = ∑ i : Site l × Site l,
      rowExpHigh_w l γ Y δ ζ b (r i.1 i.2) s p'.2 * ‖(baseBranch H0 E γ Y ν p').C i.1 i.2‖ ^ 2 := by
  have e : ∀ x z, rowExpHigh_w l γ Y δ ζ b (r x z) s p'.2 *
      ‖(baseBranch H0 E γ Y ν p').C x z‖ ^ 2 =
        rowExpHigh_wt δ ζ b r s p'.2 x z ^ 2 * ‖(baseBranch H0 E γ Y ν p').C x z‖ ^ 2 /
          ((l : ℝ) ^ 2 * (baseBranch H0 E γ Y ν p').β) := fun x z => by
    change _ = _ * _ / ((l : ℝ) ^ 2 * (Y ^ 2 * remVar γ p'.2))
    rw [rowExpHigh_w, rowExpHigh_wt]
    ring
  rw [Fintype.sum_prod_type, rowExpHigh_F, rowExpHigh_Z]
  simp only [e, ← Finset.sum_div]

/-- The derivative of the coefficient: `(1 − (3b/8)log h)h²/(l²β)`. -/
private theorem rowExpHigh_w_deriv (hγ : 0 < γ) (hY : 0 < Y) (hb : 0 < b) (ha : 0 ≤ δ * ζ)
    {q : ℝ} (hq : 0 ≤ q) (s : ℝ) :
    HasDerivAt (rowExpHigh_w l γ Y δ ζ b q s)
      ((1 - 3 * b / 8 * Real.log (rowH δ ζ b q)) * rowH δ ζ b q ^ 2 /
        ((l : ℝ) ^ 2 * (Y ^ 2 * remVar γ s))) s := by
  have h1 := rowExpWeight_decay_h (κ := 3 / 16) hb ha hq s s
  have hβ : HasDerivAt (fun t => (l : ℝ) ^ 2 * (Y ^ 2 * remVar γ t))
      (-((l : ℝ) ^ 2 * (Y ^ 2 * remVar γ s))) s := by
    have h2 := (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul
      ((l : ℝ) ^ 2 * (Y ^ 2 * γ)))
    convert h2 using 1
    · funext t
      simp only [remVar, Function.comp_def]
      ring
    · simp only [remVar]
      ring
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hr : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hne : (l : ℝ) ^ 2 * (Y ^ 2 * remVar γ s) ≠ 0 := by positivity
  have h3 := h1.div hβ hne
  refine HasDerivAt.congr_deriv h3 ?_
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  field_simp
  ring

/-- The generator and the noise of the declining functional at a state of a base branch, from the
coefficients (13.2) [cl:coeff] of `C` and `β' = −β` (§14.5): with `h` at the lengths `r`,
`𝓛Z_h = ∑ (h²(2Re(C̄ 𝓛C) + ∑_j|dC(j)|²) + h²|C|² − (3b/8)log h h²|C|²)/(l²β)` and
`dZ_h(j) = ∑ h² 2Re(C̄ dC(j))/(l²β)`. -/
theorem rowExpHigh_gen (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (hb : 0 < b)
    (ha : 0 ≤ δ * ζ) (hr : ∀ x z, 0 ≤ r x z) :
    let d := baseBranch H0 E γ Y ν p
    let h : Site l → Site l → ℝ := fun x z => rowH δ ζ b (r x z)
    (∀ j, noiseCoef γ (fun p' => ((rowExpHigh_F H0 E γ Y ν δ ζ b r p.2 p' : ℝ) : ℂ)) p j =
        (((∑ x, ∑ z, h x z ^ 2 * (2 * ((starRingEnd ℂ) (d.C x z) * rowExpHigh_nC d j x z).re)) /
          ((l : ℝ) ^ 2 * d.β) : ℝ) : ℂ)) ∧
      gen γ (fun p' => ((rowExpHigh_F H0 E γ Y ν δ ζ b r p.2 p' : ℝ) : ℂ)) p =
        ((((∑ x, ∑ z, h x z ^ 2 * (2 * ((starRingEnd ℂ) (d.C x z) * rowExpHigh_LC d x z).re +
              ∑ j, ‖rowExpHigh_nC d j x z‖ ^ 2)) +
            ∑ x, ∑ z, (1 - 3 * b / 8 * Real.log (h x z)) * (h x z ^ 2 * ‖d.C x z‖ ^ 2)) /
          ((l : ℝ) ^ 2 * d.β) : ℝ) : ℂ) := by
  intro d h
  have ⟨_, hγ, hY, _, hν, hp, _, _⟩ := hst
  have hS := (loc_smooth hγ hY hν hp).1
  have hR := fun i : Site l × Site l => col_rgen_normSq (γ := γ) hγ (hS i.1 i.2)
    (nF := fun j => rowExpHigh_nC d j i.1 i.2) (LF := rowExpHigh_LC d i.1 i.2)
    (fun j => (loc_resp hst j i.1 i.2).2.2.2.2.1) (loc_resp hst i.1 i.1 i.2).2.2.2.2.2
  have hW := col_wsum hR (w := fun i => rowExpHigh_w l γ Y δ ζ b (r i.1 i.2) p.2)
    (fun i => rowExpHigh_w_deriv hγ hY hb ha (hr i.1 i.2) p.2)
  simp only [← rowExpHigh_F_eq] at hW
  have hβ : Y ^ 2 * remVar γ p.2 = d.β := rfl
  have hw : ∀ q, rowExpHigh_w l γ Y δ ζ b q p.2 p.2 =
      rowH δ ζ b q ^ 2 / ((l : ℝ) ^ 2 * d.β) := fun q => by
    rw [rowExpHigh_w, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, hβ]
  refine ⟨fun j => (hW.1 j).trans ?_, hW.2.trans ?_⟩
  · congr 1
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hw]
    ring
  · congr 1
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hw, hβ]
    ring

end Flow

/-! ### The absorption by `log h` -/

/-- §14.5: on `log h ≥ 8C/(3b)` the factor `(3b/8)log h` absorbs the positive part, and on the
complement `h² ≤ e^{16C/(3b)}`. -/
theorem rowExpHigh_absorb_pt {b C h : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hh : 1 ≤ h) :
    (C - 3 * b / 8 * Real.log h) * h ^ 2 ≤ C * Real.exp (16 * C / (3 * b)) := by
  have hh0 : 0 < h := by linarith
  have hlog := Real.log_nonneg hh
  rcases le_total (8 * C / (3 * b)) (Real.log h) with h1 | h1
  · have h2 : C ≤ 3 * b / 8 * Real.log h := by
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (by positivity)
  · have h2 : h ^ 2 ≤ Real.exp (16 * C / (3 * b)) := by
      rw [← Real.exp_log (pow_pos hh0 2), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      have e : 16 * C / (3 * b) = 2 * (8 * C / (3 * b)) := by ring
      rw [e]
      push_cast
      linarith
    have h3 : 0 ≤ 3 * b / 8 * Real.log h := by positivity
    exact mul_le_mul (by linarith) h2 (sq_nonneg _) hC

/-- Unit row mass: `∑_xz|C_xz|²/(l²β)` is the average of `y²`, at most `9/4` for `y ≤ 3/2`. -/
theorem rowExpHigh_mass {d : RespData l} (hd : RootState d) (hy : ∀ x, d.y x ≤ 3 / 2) :
    (∑ x, ∑ z, ‖d.C x z‖ ^ 2) / ((l : ℝ) ^ 2 * d.β) ≤ 9 / 4 := by
  obtain ⟨-, hP1, -, -, -, -, -⟩ := field_markov d hd
  have hy0 : ∀ x, 0 < d.y x := by
    obtain ⟨-, -, H, E, -, hroot, -⟩ := hd
    exact hroot.2.2
  have hβ := hd.1
  have hm := hd.2.1
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  rw [div_le_iff₀ (by positivity)]
  have h1 : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 ≤ 9 / 4 * d.β := fun x => by
    have e : ∑ z, ‖d.C x z‖ ^ 2 = d.β * d.y x ^ 2 := by
      simp only [rowExpWeight_normSq hd, ← Finset.mul_sum]
      have h2 : ∑ z, d.mass z * d.D x z = 1 := hP1 x
      rw [h2, RespData.mass, RespData.h]
      field_simp
    rw [e]
    have h3 : d.y x ^ 2 ≤ 9 / 4 := by nlinarith [hy x, hy0 x]
    nlinarith
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- The average of `h² log h |C|²` in the functional: `∑_xz log w_xz w_xz²|C_xz|²/(l²β)`. -/
def rowExpHigh_logZ (d : RespData l) (w : Site l → Site l → ℝ) : ℝ :=
  (∑ x, ∑ z, Real.log (w x z) * (w x z ^ 2 * ‖d.C x z‖ ^ 2)) / ((l : ℝ) ^ 2 * d.β)

/-- §14.5, the absorption: `C Z_h − (3b/8)∑ h² log h |C|²/(l²β) ≤ (9/4) C e^{16C/(3b)}` for a
weight `h ≥ 1` and `y ≤ 3/2`. -/
theorem rowExpHigh_absorb {d : RespData l} (hd : RootState d) (hy : ∀ x, d.y x ≤ 3 / 2)
    {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) {w : Site l → Site l → ℝ} (hw : ∀ x z, 1 ≤ w x z) :
    C * rowExpHigh_Z d w - 3 * b / 8 * rowExpHigh_logZ d w ≤
      9 / 4 * C * Real.exp (16 * C / (3 * b)) := by
  have hβ := hd.1
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hK : 0 ≤ C * Real.exp (16 * C / (3 * b)) := by positivity
  have e : C * rowExpHigh_Z d w - 3 * b / 8 * rowExpHigh_logZ d w =
      (∑ x, ∑ z, (C - 3 * b / 8 * Real.log (w x z)) * w x z ^ 2 * ‖d.C x z‖ ^ 2) /
        ((l : ℝ) ^ 2 * d.β) := by
    rw [rowExpHigh_Z, rowExpHigh_logZ, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [e]
  calc _ ≤ (∑ x, ∑ z, C * Real.exp (16 * C / (3 * b)) * ‖d.C x z‖ ^ 2) /
        ((l : ℝ) ^ 2 * d.β) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun z _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (rowExpHigh_absorb_pt hb hC (hw x z)) (sq_nonneg _)
    _ = C * Real.exp (16 * C / (3 * b)) *
        ((∑ x, ∑ z, ‖d.C x z‖ ^ 2) / ((l : ℝ) ^ 2 * d.β)) := by
        simp only [← Finset.mul_sum]
        rw [mul_div_assoc]
    _ ≤ C * Real.exp (16 * C / (3 * b)) * (9 / 4) :=
        mul_le_mul_of_nonneg_left (rowExpHigh_mass hd hy) hK
    _ = _ := by ring

/-! ### The upper drift -/

section Drift

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 δ ζ b τ R ω η V : ℝ}
  {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}

/-- The base data along a branch, in the units of §13 with width `Y`, are those of a positive
solution of (4.2) [eq:field] for a real symmetric matrix. -/
theorem rowExpHigh_rootState (hRS : RealSym H0) (hγ : 0 < γ) (hY : 0 < Y)
    (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) : RootState (baseBranch H0 E γ Y ν p) := by
  obtain ⟨hdet, hdiag, him⟩ := hν.2.2 p hp
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (ν p) with hPdef
  have hP : fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (baseBranch H0 E γ Y ν p).β
      (baseBranch H0 E γ Y ν p).ν = (Y : ℂ) • P := by
    have hβ : (baseBranch H0 E γ Y ν p).β = Y ^ 2 * remVar γ p.2 := rfl
    have hνe : ∀ x, (baseBranch H0 E γ Y ν p).ν x = ν p x / (Y : ℂ) := fun x => rfl
    ext x z
    rw [hPdef]
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, hβ, hνe, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne h,
        diagonal_apply_ne _ h, smul_eq_mul]
      ring
  have hinv : (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (baseBranch H0 E γ Y ν p).β
      (baseBranch H0 E γ Y ν p).ν)⁻¹ = (baseBranch H0 E γ Y ν p).G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  have hr : RealSym (respHam' H0 p.1) := by
    refine ⟨hRS.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (p.1 x))), fun x z => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hRS.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  refine ⟨mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _)),
    one_div_pos.2 (mul_pos hγ hY), (Y : ℂ) • respHam' H0 p.1, Y * E,
    ⟨hr.1.smul (Complex.conj_ofReal Y), fun x z => ?_⟩, ⟨?_, fun x => ?_, fun x => ?_⟩, hinv.symm⟩
  · simp [Complex.mul_im, hr.2 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x
    rw [Matrix.smul_apply, hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- §14.5, the drift and the noise of `Z_h` at a state of a base branch. The hypotheses are the row
test (14.11) [wa:high], the insertion bounds of (14.13) [wa:shells] with factor `ω`, the relative
variance `η²` of the field and `|v| ≤ V`. With
`C_* = −1 + 2V + 2ω + 2η(√6 + ω) + (√6 + ω + η)²` the generator of `Z_h` with declining lengths is
at most `C_*Z_h − (3b/8)∑ h² log h |C|²/(l²β)`, and the noise square is at most
`(2(√6 + ω + η)Z_h)²`. -/
theorem rowExpHigh_drift (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (hR : 0 < R) (hb0 : 0 < b)
    (hb1 : b ≤ 1) (hb : (3 : ℝ) ^ b - 1 ≤ 1 / 4) (hbτ : (3 : ℝ) ^ b - 1 ≤ τ) (ha : 0 ≤ δ * ζ)
    (hω : 0 ≤ ω) (hη : 0 ≤ η) :
    let d := baseBranch H0 E γ Y ν p
    let h : Site l → Site l → ℝ := fun x z => rowH δ ζ b (rDist d R x z)
    (∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) →
    rowExpShell_nrm h (d.C * d.Vc * d.C) ≤ ω * rowExpShell_nrm h d.C →
    Real.sqrt (∑ j, rowExpShell_nrm h (d.C * diagonal (d.u j) * d.C) ^ 2) ≤
      ω * rowExpShell_nrm h d.C →
    (∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ η ^ 2) → (∀ x, ‖d.v x‖ ≤ V) →
    ∃ (L : ℝ) (n : Site l → ℝ),
      (∀ j, noiseCoef γ (fun p' =>
        ((rowExpHigh_F H0 E γ Y ν δ ζ b (rDist d R) p.2 p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
      gen γ (fun p' => ((rowExpHigh_F H0 E γ Y ν δ ζ b (rDist d R) p.2 p' : ℝ) : ℂ)) p =
        ((L : ℝ) : ℂ) ∧
      L ≤ (-1 + 2 * V + 2 * ω + 2 * (η * (Real.sqrt 6 + ω)) + (Real.sqrt 6 + ω + η) ^ 2) *
          rowExpHigh_Z d h - 3 * b / 8 * rowExpHigh_logZ d h ∧
      ∑ j, n j ^ 2 ≤ (2 * (Real.sqrt 6 + ω + η) * rowExpHigh_Z d h) ^ 2 := by
  intro d h hW hT hN1 hu hv
  have ⟨hRS, hγ, hY, _, hν, hp, hinv, _⟩ := hst
  have hd : RootState d := rowExpHigh_rootState hRS hγ hY hν hp
  have hc := (field_markov d hd).2.2.2.2.1
  have hK := rowExpWeight_ker hd hR
  have hN0 := rowExpWeight_noise_high hd hR hb0 hb1 hb hbτ ha hW
  obtain ⟨g1, g2⟩ := rowExpHigh_gen (r := rDist d R) hst hb0 ha hK.r_nonneg
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hD : 0 < (l : ℝ) ^ 2 * d.β := mul_pos (by positivity) hd.1
  have hS := rowExpHigh_state (h := h) hd.2.1 hc hinv.1 hω hη hu hv hN0 hN1 hT
  have hnC := rowExpHigh_nC_le hη hu (rowExpHigh_Nxi_le hd.2.1 hc hinv.1 hN0 hN1)
  refine ⟨_, _, g1, g2, ?_, ?_⟩
  · rw [rowExpHigh_Z, rowExpHigh_logZ, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have e : ∑ x, ∑ z, (1 - 3 * b / 8 * Real.log (h x z)) * (h x z ^ 2 * ‖d.C x z‖ ^ 2) =
        (∑ x, ∑ z, h x z ^ 2 * ‖d.C x z‖ ^ 2) -
          3 * b / 8 * ∑ x, ∑ z, Real.log (h x z) * (h x z ^ 2 * ‖d.C x z‖ ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    refine (add_le_add hS e.le).trans (le_of_eq ?_)
    ring
  · set N := rowExpShell_nrm h d.C with hN
    have hNn : 0 ≤ N := rowExpShell_nrm_nonneg _ _
    have hs6 := Real.sqrt_nonneg (6 : ℝ)
    have hZ : rowExpHigh_Z d h = N ^ 2 / ((l : ℝ) ^ 2 * d.β) := by
      rw [rowExpHigh_Z, hN, rowExpShell_nrm_sq]
    have h1 : ∀ j, |∑ x, ∑ z, h x z ^ 2 *
        (2 * ((starRingEnd ℂ) (d.C x z) * rowExpHigh_nC d j x z).re)| ≤
          2 * (N * rowExpShell_nrm h (rowExpHigh_nC d j)) := fun j => by
      have h2 := rowExpShell_pair h d.C (rowExpHigh_nC d j)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 zero_le_two)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      have h3 : |((starRingEnd ℂ) (d.C x z) * rowExpHigh_nC d j x z).re| ≤
          ‖d.C x z‖ * ‖rowExpHigh_nC d j x z‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (h x z)), abs_two]
      nlinarith [sq_nonneg (h x z), mul_le_mul_of_nonneg_left h3 (sq_nonneg (h x z))]
    have h4 : ∑ j, rowExpShell_nrm h (rowExpHigh_nC d j) ^ 2 ≤
        ((Real.sqrt 6 + ω + η) * N) ^ 2 := by
      rw [← Real.sqrt_le_left (by positivity)]
      exact hnC
    rw [hZ]
    calc _ ≤ ∑ j, (2 * N / ((l : ℝ) ^ 2 * d.β)) ^ 2 *
          rowExpShell_nrm h (rowExpHigh_nC d j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [div_pow, div_pow, ← sq_abs, div_eq_mul_inv, div_eq_mul_inv]
          have h5 := pow_le_pow_left₀ (abs_nonneg _) (h1 j) 2
          have h6 : (2 * (N * rowExpShell_nrm h (rowExpHigh_nC d j))) ^ 2 *
              (((l : ℝ) ^ 2 * d.β) ^ 2)⁻¹ = (2 * N) ^ 2 * (((l : ℝ) ^ 2 * d.β) ^ 2)⁻¹ *
                rowExpShell_nrm h (rowExpHigh_nC d j) ^ 2 := by ring
          exact (mul_le_mul_of_nonneg_right h5 (by positivity)).trans h6.le
      _ ≤ (2 * N / ((l : ℝ) ^ 2 * d.β)) ^ 2 * ((Real.sqrt 6 + ω + η) * N) ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = _ := by
          field_simp

/-! ### The comparison of the lengths of one step -/

/-- §14.5, the lengths of (14.1) [wa:caps] at a later time: for `p'` in the branch with
`s ≤ s'`, `Z_h` at `p'` with the ramp `ζ(s')`, the length `ℓ(s')R(s')` and the same `δ`, `b` is at
most the declining functional started at `p`. -/
theorem rowExpHigh_step {p' : (Site l → ℝ) × ℝ} {ζm sF s₀ : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hs : p.2 ≤ p'.2) :
    rowExpHigh_Z (baseBranch H0 E γ Y ν p') (fun x z => rowH δ (zetaRamp ζm sF p'.2) b
        (rDist (baseBranch H0 E γ Y ν p') (capLen 𝔟 s₀ p'.2) x z)) ≤
      rowExpHigh_F H0 E γ Y ν δ (zetaRamp ζm sF p.2) b
        (rDist (baseBranch H0 E γ Y ν p) (capLen 𝔟 s₀ p.2)) p.2 p' := by
  have hh : (baseBranch H0 E γ Y ν p').h =
      Real.exp (-(p'.2 - p.2)) * (baseBranch H0 E γ Y ν p).h := by
    change Y ^ 2 * (γ * Real.exp (-p'.2)) / (1 / (γ * Y)) =
      Real.exp (-(p'.2 - p.2)) * (Y ^ 2 * (γ * Real.exp (-p.2)) / (1 / (γ * Y)))
    have e : Real.exp (-p'.2) = Real.exp (-(p'.2 - p.2)) * Real.exp (-p.2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    ring
  have hβ : 0 < (baseBranch H0 E γ Y ν p').β :=
    mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
  exact pow_le_pow_left₀ (rowExpWeight_rowH_pos _ _ _ _).le
    (rowExpWeight_wt_step (τ := 0) le_rfl hb hδ hζ hs hh x z).2 2

end Drift

/-! ### The drift in the frame -/

/-- The functional is nonnegative. -/
theorem rowExpHigh_Z_nonneg {d : RespData l} (hd : RootState d) (w : Site l → Site l → ℝ) :
    0 ≤ rowExpHigh_Z d w := by
  have := hd.1
  exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => by positivity)
    (by positivity)

/-- The constants of the drift when `ω`, `η` and `V` are at most `X`. -/
private theorem rowExpHigh_num {ω η V X : ℝ} (hω : 0 ≤ ω) (hη : 0 ≤ η) (h1 : ω ≤ X) (h2 : η ≤ X)
    (h3 : V ≤ X) : -1 + 2 * V + 2 * ω + 2 * (η * (Real.sqrt 6 + ω)) + (Real.sqrt 6 + ω + η) ^ 2 ≤
      6 * (1 + 2 * X) ^ 2 ∧ 2 * (Real.sqrt 6 + ω + η) ≤ 5 + 4 * X := by
  have h6 : Real.sqrt 6 ≤ 5 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h0 := Real.sqrt_nonneg (6 : ℝ)
  have hX : 0 ≤ X := hω.trans h1
  have a1 : η * (Real.sqrt 6 + ω) ≤ X * (5 / 2 + X) :=
    mul_le_mul h2 (by linarith) (by linarith) hX
  have a2 : (Real.sqrt 6 + ω + η) ^ 2 ≤ (5 / 2 + X + X) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact ⟨by nlinarith, by linarith⟩

/-- §14.5, the drift of `Z_h` in the frame, at a state of a base branch with the row tests
(14.11) [wa:high] and `ε = J/K`. With `X = A(1 + log 𝔪)⁵𝔟^{d/10000}√ε` the generator of `Z_h` with
declining lengths is at most `C_*Z_h − (3b/8)∑ h² log h |C|²/(l²β)`, `C_* = 6(1 + 2X)²`, hence at
most `(9/4)C_*e^{16C_*/(3b)}` when `y ≤ 3/2`; the noise square is at most `((5 + 4X)Z_h)²`. -/
theorem rowExpHigh_frame (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (𝔪 𝔟 Ab B₀ DS δ ζ b τ R j₀ s : ℝ), BranchState' H0 E γ Y a C₀ 𝔪 ν U p →
      let d := baseBranch H0 E γ Y ν p
      d.J 0 ≤ d.m → d.β ≤ 1 → d.β ≤ d.m → (∀ x, d.y x ≤ 3 / 2) → 1 ≤ R →
      0 < b → b ≤ 1 → (3 : ℝ) ^ b - 1 ≤ 1 / 4 → (3 : ℝ) ^ b - 1 ≤ τ → 0 ≤ δ * ζ → δ * ζ ≤ 1 →
      0 < Ab → 0 ≤ B₀ → 0 ≤ DS → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
      Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) < dExp / 10000 →
      RowLine d 𝔪 l DS R δ ζ b τ j₀ s 1 →
      let h : Site l → Site l → ℝ := fun x z => rowH δ ζ b (rDist d R x z)
      let X := A * (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) * Real.sqrt (d.J 0 / d.m)
      ∃ (L : ℝ) (n : Site l → ℝ),
        (∀ j, noiseCoef γ (fun p' =>
          ((rowExpHigh_F H0 E γ Y ν δ ζ b (rDist d R) p.2 p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
        gen γ (fun p' => ((rowExpHigh_F H0 E γ Y ν δ ζ b (rDist d R) p.2 p' : ℝ) : ℂ)) p =
          ((L : ℝ) : ℂ) ∧
        L ≤ 6 * (1 + 2 * X) ^ 2 * rowExpHigh_Z d h - 3 * b / 8 * rowExpHigh_logZ d h ∧
        L ≤ 9 / 4 * (6 * (1 + 2 * X) ^ 2) * Real.exp (16 * (6 * (1 + 2 * X) ^ 2) / (3 * b)) ∧
        ∑ j, n j ^ 2 ≤ ((5 + 4 * X) * rowExpHigh_Z d h) ^ 2 := by
  obtain ⟨A, hA, hF⟩ := rowExpShell_frame C₀ a hC₀ ha
  obtain ⟨C, hC, hI⟩ := warm_inverse C₀ a hC₀ ha
  refine ⟨A + C + 1, by linarith, ?_⟩
  intro l _ H0 E γ Y ν U p 𝔪 𝔟 Ab B₀ DS δ ζ b τ R j₀ s hst d hJ hβ1 hβm hy hR hb0 hb1 hb hbτ hδ hδ1
    hAb hB₀ hDS h𝔟 h𝔪𝔟 hl hexp hrow h X
  have ⟨hRS, hγ, hY, h𝔪, hν, hp, hinv, hPS⟩ := hst
  have hd : RootState d := rowExpHigh_rootState hRS hγ hY hν hp
  have hR0 : 0 < R := by linarith
  obtain ⟨hT, hN1⟩ := hF l d 𝔪 𝔟 Ab B₀ DS δ ζ b τ R j₀ s hd h𝔪 hinv hPS hJ hβ1 hβm hR hb0 hb1 hb
    hbτ hδ hδ1 hAb hB₀ hDS h𝔟 h𝔪𝔟 hl hexp hrow
  obtain ⟨-, -, H, E', hH, hν', hG⟩ := id hd
  obtain ⟨hu, -, -, -, -, hv, -⟩ := hI l H E' 𝔪 d hH.1 hH.2 hd.1 hd.2.1 h𝔪 hν' hG hinv hPS
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h1
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h1) hAb.le
    linarith
  have hlog : 0 < Real.log 𝔪 := Real.log_pos h𝔪
  set S := Real.sqrt (d.J 0 / d.m) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hP : 1 ≤ 𝔟 ^ (dExp / 10000) := Real.one_le_rpow h𝔟1.le (by norm_num [dExp])
  have hL5 : 1 + Real.log 𝔪 ≤ (1 + Real.log 𝔪) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ : 1 + Real.log 𝔪 ≤ (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) :=
    hL5.trans (le_mul_of_one_le_right (by positivity) hP)
  set Q := (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) with hQdef
  have hX : X = (A + C + 1) * (Q * S) := by
    change (A + C + 1) * (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) * S = _
    rw [hQdef]
    ring
  have hQS : 0 ≤ Q * S := mul_nonneg (by linarith) hS0
  have hω : A * (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) * S = A * (Q * S) := by
    rw [hQdef]
    ring
  rw [hω] at hT hN1
  have hη : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ ((C + 1) * S) ^ 2 := fun x => by
    have h0 : 0 ≤ d.J 0 / d.m := by
      have h1 := (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        sq_nonneg ‖d.u j x‖).trans (hu x)
      exact nonneg_of_mul_nonneg_right h1 hC
    refine (hu x).trans ?_
    rw [mul_pow, hSdef, Real.sq_sqrt h0]
    exact mul_le_mul_of_nonneg_right (by nlinarith) h0
  have hV : ∀ x, ‖d.v x‖ ≤ C * (Q * S) := fun x => (hv x).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ hS0) hC.le)
  have hω0 : 0 ≤ A * (Q * S) := mul_nonneg (by linarith) hQS
  have hη0 : 0 ≤ (C + 1) * S := mul_nonneg (by linarith) hS0
  obtain ⟨L, n, g1, g2, g3, g4⟩ := rowExpHigh_drift hst hR0 hb0 hb1 hb hbτ hδ hω0 hη0 hrow.2.1 hT
    hN1 hη hV
  have x1 : A * (Q * S) ≤ X := by
    rw [hX]
    exact mul_le_mul_of_nonneg_right (by linarith) hQS
  have x2 : (C + 1) * S ≤ X := by
    have h1 : S ≤ Q * S := le_mul_of_one_le_left hS0 (by linarith)
    rw [hX]
    exact mul_le_mul (by linarith) h1 hS0 (by linarith)
  have x3 : C * (Q * S) ≤ X := by
    rw [hX]
    exact mul_le_mul_of_nonneg_right (by linarith) hQS
  obtain ⟨c1, c2⟩ := rowExpHigh_num hω0 hη0 x1 x2 x3
  have hZ := rowExpHigh_Z_nonneg hd h
  have hL : L ≤ 6 * (1 + 2 * X) ^ 2 * rowExpHigh_Z d h - 3 * b / 8 * rowExpHigh_logZ d h :=
    g3.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right c1 hZ) _)
  have hK := rowExpWeight_ker hd hR0
  refine ⟨L, n, g1, g2, hL, hL.trans (rowExpHigh_absorb hd hy hb0 (by positivity) fun x z =>
    rowExpWeight_one_le_rowH b hδ (hK.r_nonneg x z)), g4.trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) hZ) (mul_le_mul_of_nonneg_right c2 hZ) 2

/-- §14.5, the constant drift of `Z_h`: for `𝔪` large, `𝔪 ≤ 𝔟^{A_b}` and `J ≤ K𝔟^{−d/12}`, at every
state of a base branch with the row tests (14.11) [wa:high] the generator of `Z_h` with declining
lengths is at most `54Z_h − (3b/8)∑ h² log h |C|²/(l²β)` and at most `(243/2)e^{288/b}`, a constant
depending only on `b`, and the noise square is at most `(9Z_h)²`. -/
theorem rowExpHigh_const (C₀ a Ab : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hAb : 0 < Ab) :
    ∃ 𝔪₁ : ℝ, 1 < 𝔪₁ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (𝔪 𝔟 B₀ DS δ ζ b τ R j₀ s : ℝ), 𝔪₁ ≤ 𝔪 → BranchState' H0 E γ Y a C₀ 𝔪 ν U p →
      let d := baseBranch H0 E γ Y ν p
      d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) → d.β ≤ 1 → d.β ≤ d.m → (∀ x, d.y x ≤ 3 / 2) → 1 ≤ R →
      0 < b → b ≤ 1 → (3 : ℝ) ^ b - 1 ≤ 1 / 4 → (3 : ℝ) ^ b - 1 ≤ τ → 0 ≤ δ * ζ → δ * ζ ≤ 1 →
      0 ≤ B₀ → 0 ≤ DS → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
      Ab * (3 * (B₀ + 1) * b + 2 * ((DS + 4) / 2 + B₀ + 1) * (3 ^ b - 1)) < dExp / 10000 →
      RowLine d 𝔪 l DS R δ ζ b τ j₀ s 1 →
      let h : Site l → Site l → ℝ := fun x z => rowH δ ζ b (rDist d R x z)
      ∃ (L : ℝ) (n : Site l → ℝ),
        (∀ j, noiseCoef γ (fun p' =>
          ((rowExpHigh_F H0 E γ Y ν δ ζ b (rDist d R) p.2 p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
        gen γ (fun p' => ((rowExpHigh_F H0 E γ Y ν δ ζ b (rDist d R) p.2 p' : ℝ) : ℂ)) p =
          ((L : ℝ) : ℂ) ∧
        L ≤ 54 * rowExpHigh_Z d h - 3 * b / 8 * rowExpHigh_logZ d h ∧
        L ≤ 243 / 2 * Real.exp (288 / b) ∧ ∑ j, n j ^ 2 ≤ (9 * rowExpHigh_Z d h) ^ 2 := by
  obtain ⟨A, hA, hF⟩ := rowExpHigh_frame C₀ a hC₀ ha
  obtain ⟨𝔪₁, h𝔪₁, hsm⟩ := rowExpShell_small A Ab hAb
  refine ⟨𝔪₁, h𝔪₁, ?_⟩
  intro l _ H0 E γ Y ν U p 𝔪 𝔟 B₀ DS δ ζ b τ R j₀ s h𝔪 hst d hJ hβ1 hβm hy hR hb0 hb1 hb hbτ hδ hδ1
    hB₀ hDS h𝔟 h𝔪𝔟 hl hexp hrow h
  have ⟨hRS, hγ, hY, h𝔪1, hν, hp, _, _⟩ := hst
  have hd : RootState d := rowExpHigh_rootState hRS hγ hY hν hp
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h1
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h1) hAb.le
    linarith
  have hneg : ∀ q : ℝ, 0 < q → 𝔟 ^ (-q) ≤ 1 := fun q hq =>
    Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by linarith)
  have hJ1 : d.J 0 ≤ d.m :=
    hJ.trans (mul_le_of_le_one_right hd.2.1.le (hneg _ (by norm_num [dExp])))
  obtain ⟨L, n, g1, g2, g3, -, g5⟩ := hF l H0 E γ Y ν U p 𝔪 𝔟 Ab B₀ DS δ ζ b τ R j₀ s hst hJ1 hβ1
    hβm hy hR hb0 hb1 hb hbτ hδ hδ1 hAb hB₀ hDS h𝔟 h𝔪𝔟 hl hexp hrow
  have hX := (hsm 𝔪 𝔟 (d.J 0) d.m h𝔪 h𝔟 h𝔪𝔟 hd.2.1 hJ).trans (hneg _ (by norm_num [dExp]))
  set X := A * (1 + Real.log 𝔪) ^ 5 * 𝔟 ^ (dExp / 10000) * Real.sqrt (d.J 0 / d.m) with hXdef
  have hX0 : 0 ≤ X := by
    have := Real.log_pos h𝔪1
    positivity
  have hZ := rowExpHigh_Z_nonneg hd h
  have c1 : 6 * (1 + 2 * X) ^ 2 ≤ 54 := by nlinarith
  have hL : L ≤ 54 * rowExpHigh_Z d h - 3 * b / 8 * rowExpHigh_logZ d h :=
    g3.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right c1 hZ) _)
  have hK := rowExpWeight_ker hd (by linarith : 0 < R)
  refine ⟨L, n, g1, g2, hL, ?_, g5.trans ?_⟩
  · refine (hL.trans (rowExpHigh_absorb hd hy hb0 (by norm_num) fun x z =>
      rowExpWeight_one_le_rowH b hδ (hK.r_nonneg x z))).trans (le_of_eq ?_)
    have e : 16 * 54 / (3 * b) = 288 / b := by
      field_simp
      norm_num
    rw [e]
    norm_num
  · exact pow_le_pow_left₀ (mul_nonneg (by linarith) hZ)
      (mul_le_mul_of_nonneg_right (by linarith) hZ) 2

end Anderson2D.Stage
