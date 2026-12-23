module

public import Anderson2D.Stage.BaseColumn
public import Anderson2D.Stage.RowExpHigh

/-!
# The two column tests of the exponential row tests

The row test of (14.11) [wa:high] and the fourth test (14.12) [wa:decline] of §14.5 of
Proposition 8 [wa:prop] along the internal flow of a stage: the bounds of the drift error and of
the directional error of (8.3) [eq-A11-11-428] at both exponents, without weight, with the weight
`h` and, by interpolation, with the weight `w`; the upper drifts and the noise of the two
normalized tests from (8.4) [eq-A11-11-429]; and the comparison of the declining lengths with the
lengths of (14.1) [wa:caps] at the later time.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Norms of columns -/

section Norms

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem rowExpColumn_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The Euclidean norm: `‖x‖_{2,c} = (Σ|x|²)^{1/2}`. -/
private theorem rowExpColumn_wNorm_two (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

/-- `‖g z‖_{4/3,c} ≤ ‖g‖_{2,c} (∑ |z|⁴/c)^{1/4}` (Hölder with exponents `3/2` and `3`). -/
private theorem rowExpColumn_holder {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (g z : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => g a * z a) ≤
      (∑ a, c a * ‖g a‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ a, ‖z a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  set F : Site l → ℝ := fun a => c a ^ (2 / 3 : ℝ) * ‖g a‖ ^ (4 / 3 : ℝ) with hFdef
  set G : Site l → ℝ := fun a => c a ^ (-(1 / 3) : ℝ) * ‖z a‖ ^ (4 / 3 : ℝ) with hGdef
  have hFG : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖g a * z a‖ ^ (4 / 3 : ℝ) = F a * G a := by
    intro a
    have e : c a ^ (1 - (4 / 3 : ℝ) / 2) = c a ^ (2 / 3 : ℝ) * c a ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add (hc a)]
      norm_num
    simp only [hFdef, hGdef]
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), e]
    ring
  have hF : ∀ a, F a ^ (3 / 2 : ℝ) = c a * ‖g a‖ ^ 2 := fun a => by
    simp only [hFdef]
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc a).le, ← Real.rpow_mul (norm_nonneg _),
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      show (4 / 3 : ℝ) * (3 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_one, Real.rpow_natCast]
  have hG : ∀ a, G a ^ (3 : ℝ) = ‖z a‖ ^ 4 / c a := fun a => by
    simp only [hGdef]
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc a).le, ← Real.rpow_mul (norm_nonneg _),
      show (-(1 / 3) : ℝ) * 3 = -1 by norm_num,
      show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg_one, Real.rpow_natCast,
      inv_mul_eq_div]
  have hF0 : ∀ a, 0 ≤ F a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hG0 : ∀ a, 0 ≤ G a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (f := F) (g := G)
    (fun a _ => hF0 a) (fun a _ => hG0 a)
  simp only [hF, hG] at h
  have hS1 : 0 ≤ ∑ a, c a * ‖g a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hS2 : 0 ≤ ∑ a, ‖z a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  unfold wNorm
  simp only [hFG]
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg (hF0 a) (hG0 a)) h
    (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hS1 _) (Real.rpow_nonneg hS2 _), ← Real.rpow_mul hS1,
    ← Real.rpow_mul hS2]
  norm_num

/-- The duality of `‖·‖_{4/3,c}` and `‖·‖_{4,c}`: `∑|f||g| ≤ ‖f‖_{4/3,c}‖g‖_{4,c}`. -/
private theorem rowExpColumn_dual {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f g : Site l → ℂ) :
    ∑ a, ‖f a‖ * ‖g a‖ ≤ wNorm (4 / 3) c f * wNorm 4 c g := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun a => c a ^ (1 / 4 : ℝ) * ‖f a‖) (g := fun a => c a ^ (-(1 / 4) : ℝ) * ‖g a‖)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have e1 : ∀ a, c a ^ (1 / 4 : ℝ) * ‖f a‖ * (c a ^ (-(1 / 4) : ℝ) * ‖g a‖) =
      ‖f a‖ * ‖g a‖ := fun a => by
    have : c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ) = 1 := by
      rw [← Real.rpow_add (hc a)]
      norm_num
    calc _ = c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ) * (‖f a‖ * ‖g a‖) := by ring
      _ = _ := by rw [this, one_mul]
  have e2 : ∀ a, (c a ^ (1 / 4 : ℝ) * ‖f a‖) ^ (4 / 3 : ℝ) =
      c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖f a‖ ^ (4 / 3 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  have e3 : ∀ a, (c a ^ (-(1 / 4) : ℝ) * ‖g a‖) ^ (4 : ℝ) =
      c a ^ (1 - (4 : ℝ) / 2) * ‖g a‖ ^ (4 : ℝ) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  simp only [e1, e2, e3] at h
  exact h

/-- A crude bound of `‖f‖_{2q,c}` from a supremum bound: with `c^{1−q} ≤ N`, at most `N` sites and
`N ≥ 1`, `‖f‖_{2q,c} ≤ N sup|f|`. -/
private theorem rowExpColumn_wNorm_sup {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {q : ℕ} (hq : 1 ≤ q)
    {N S : ℝ} (hN : 1 ≤ N) (hcard : (Fintype.card (Site l) : ℝ) ≤ N)
    (hcN : ∀ a, c a ^ (1 - (q : ℝ)) ≤ N) (hS : 0 ≤ S) {f : Site l → ℂ} (hf : ∀ a, ‖f a‖ ≤ S) :
    wNorm (2 * q) c f ≤ N * S := by
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < 2 * q := by linarith
  have hN0 : 0 ≤ N := by linarith
  unfold wNorm
  have h1 : ∑ a, c a ^ (1 - 2 * (q : ℝ) / 2) * ‖f a‖ ^ (2 * (q : ℝ)) ≤
      N ^ 2 * S ^ (2 * (q : ℝ)) := by
    have hS' : 0 ≤ S ^ (2 * (q : ℝ)) := Real.rpow_nonneg hS _
    calc _ ≤ ∑ _a : Site l, N * S ^ (2 * (q : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [show 1 - 2 * (q : ℝ) / 2 = 1 - (q : ℝ) by ring]
          exact mul_le_mul (hcN a) (Real.rpow_le_rpow (norm_nonneg _) (hf a) hp.le)
            (Real.rpow_nonneg (norm_nonneg _) _) hN0
      _ = (Fintype.card (Site l) : ℝ) * (N * S ^ (2 * (q : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * S ^ (2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hN0 hS')
      _ = _ := by ring
  have h0 : 0 ≤ ∑ a, c a ^ (1 - 2 * (q : ℝ) / 2) * ‖f a‖ ^ (2 * (q : ℝ)) :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine (Real.rpow_le_rpow h0 h1 (by positivity)).trans ?_
  rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hS _), ← Real.rpow_mul hS,
    mul_one_div_cancel hp.ne', Real.rpow_one]
  refine mul_le_mul_of_nonneg_right ?_ hS
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
  calc _ ≤ N ^ (1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hN ?_
        rw [mul_one_div, div_le_one hp]
        push_cast
        linarith
    _ = N := Real.rpow_one N

end Norms

/-! ### The data that enter the column quantities -/

section Same

variable {d d' : RespData l}

/-- The quantities of (8.3) [eq-A11-11-428] and (8.4) [eq-A11-11-429] depend on a state only through
`K`, the masses, `C` and `𝒬`. -/
private theorem rowExpColumn_same (hm : d'.m = d.m) (hc : d'.mass = d.mass) (hC : d'.C = d.C)
    (hQ : d'.Qd = d.Qd) :
    d'.S = d.S ∧ d'.J 0 = d.J 0 ∧ ∀ (q : ℕ) (b : Site l → ℝ) (a : Site l) (T : ℝ),
      Warm.colY d' q b a = Warm.colY d q b a ∧ colI d' q b a = colI d q b a ∧
      colE d' q b a T = colE d q b a T ∧ colD d' q b a T = colD d q b a T := by
  have hS : d'.S = d.S := by rw [RespData.S, RespData.S, hQ]
  have hZ : d'.Zdir = d.Zdir := by
    funext j a
    simp only [RespData.Zdir, hm, hc]
  have hu : d'.u = d.u := by
    funext j
    rw [RespData.u, RespData.u, hS, hQ, hZ]
  have hξ : d'.ξ = d.ξ := by
    funext j
    rw [RespData.ξ, RespData.ξ, hS, hZ]
  have hB : d'.B = d.B := by simp only [RespData.B, hu, hC, hZ]
  have hg : d'.gd = d.gd := by
    funext a
    simp only [RespData.gd, hC, hB, hm, hc]
  have hv : d'.v = d.v := by rw [RespData.v, RespData.v, hS, hg]
  have hV : d'.Vc = d.Vc := by rw [RespData.Vc, RespData.Vc, hv, hB]
  have hD : d'.D = d.D := by
    funext a b
    simp only [RespData.D, hC, hm, hc]
  have hP : d'.P = d.P := by
    funext a b
    simp only [RespData.P, hD, hc]
  have hz : colZ d' = colZ d := by
    funext a x
    simp only [colZ, hC, hm, hc]
  refine ⟨hS, ?_, fun q b a T => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [RespData.J, hc, hD, mul_zero, pow_zero, mul_one]
  · simp only [Warm.colY, hc, hz]
  · simp only [colI, hc, hD, hP]
  · simp only [colE, hc, hC, hV, hz, hu]
  · simp only [colD, hc, hC, hξ, hz]

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}

/-- The base data of a branch and its data at the mass scale `(γY)⁻¹` without the factors `Y` have
the same `K`, masses, `C` and `𝒬`. -/
private theorem rowExpColumn_data (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) :
    (branchData' H0 (1 / (γ * Y)) E γ ν p).m = (baseBranch H0 E γ Y ν p).m ∧
    (branchData' H0 (1 / (γ * Y)) E γ ν p).mass = (baseBranch H0 E γ Y ν p).mass ∧
    (branchData' H0 (1 / (γ * Y)) E γ ν p).C = (baseBranch H0 E γ Y ν p).C ∧
    (branchData' H0 (1 / (γ * Y)) E γ ν p).Qd = (baseBranch H0 E γ Y ν p).Qd := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  refine ⟨rfl, ?_, ?_, ?_⟩
  · funext a
    simp only [RespData.mass, RespData.h, RespData.y, branchData', baseBranch, baseData,
      Complex.div_ofReal_im]
    field_simp
  · ext a b
    have hs : (Real.sqrt Y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hY).ne'
    have hss : (Real.sqrt Y : ℂ) * (Real.sqrt Y : ℂ) = (Y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hY.le
    simp only [RespData.C, RespData.y, baseBranch, baseData, branchData', Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.div_ofReal_im, Real.sqrt_div' _ hY.le]
    push_cast
    field_simp
    rw [sq (Real.sqrt Y : ℂ), hss]
  · ext a b
    simp only [RespData.Qd, RespData.y, baseBranch, baseData, branchData', Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.div_ofReal_im]
    rw [div_div_div_cancel_right₀ hY.ne']
    push_cast
    field_simp

end Same

/-! ### The errors without weight -/

section Unweighted

variable {d : RespData l}

/-- `C` is symmetric and a contraction of `ℓ²` at a positive solution. -/
private theorem rowExpColumn_ward (hd : RootState d) :
    (∀ x z, d.C z x = d.C x z) ∧ OpNormLe d.C 1 := by
  have h1 := (field_markov d hd).2.2.2.2.2.2 1 le_rfl
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  refine ⟨fun x z => ?_, ?_⟩
  · have hGs : d.G z x = d.G x z := by
      rw [hG]
      exact root_resolvent_symm hH.1 hH.2 hν.1 x z
    simp only [RespData.C, of_apply, hGs]
    ring
  · have hGd : IsUnit d.G.det := by
      rw [hG]
      exact isUnit_nonsing_inv_det _ hν.1
    have hR : d.C = diagonal (fun a => ((d.β * Real.sqrt (d.y a) : ℝ) : ℂ)) * d.G *
        diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
      ext a b
      simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply]
      push_cast
      ring
    have hdet : IsUnit d.C.det := by
      rw [hR, det_mul, det_mul, det_diagonal, det_diagonal]
      refine ((IsUnit.mk0 _ ?_).mul hGd).mul (IsUnit.mk0 _ ?_)
      · exact Finset.prod_ne_zero_iff.2 fun a _ => Complex.ofReal_ne_zero.2
          (mul_pos hβ (Real.sqrt_pos.2 (hy a))).ne'
      · exact Finset.prod_ne_zero_iff.2 fun a _ => Complex.ofReal_ne_zero.2
          (Real.sqrt_pos.2 (hy a)).ne'
    have e : passiveC d.C 1 = d.C := by
      rw [passiveC, sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
      exact nonsing_inv_nonsing_inv _ hdet
    rwa [e, one_div_one] at h1

/-- `J ≥ 0`, and `∑_y |z_y|⁴/c_y ≤ J` for the normalized column `z`. -/
private theorem rowExpColumn_J (hd : RootState d) :
    0 ≤ d.J 0 ∧ ∀ x, ∑ y, ‖colZ d x y‖ ^ 4 / d.mass y ≤ d.J 0 := by
  have hc := (field_markov d hd).2.2.2.2.1
  have hrow : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ d.J 0 := fun x => by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using h
  refine ⟨(Finset.sum_nonneg fun y _ => mul_nonneg (hc y).le (sq_nonneg _)).trans (hrow 0),
    fun x => ?_⟩
  have h1 := rowExpWeight_colY_fourth hd (fun _ => 1) x
  simp only [one_pow, mul_one] at h1
  have h2 : ∑ y, ‖colZ d x y‖ ^ 4 / d.mass y = Warm.colY d 2 (fun _ => 1) x := by
    unfold Warm.colY
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [one_pow, mul_one, show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      div_eq_inv_mul]
  rw [h2, h1]
  exact hrow x

/-- The normalized column is a unit vector. -/
private theorem rowExpColumn_unit (hd : RootState d) (x : Site l) :
    ∑ y, ‖colZ d x y‖ ^ 2 = 1 := by
  have h1 := rowExpWeight_colY_row hd (fun _ => 1) x
  simp only [one_pow, one_mul, (field_markov d hd).2.1 x] at h1
  rw [← h1, Warm.colY]
  refine Finset.sum_congr rfl fun y _ => ?_
  norm_num

/-- The drift error of (8.3) [eq-A11-11-428] without weight, from a bound
`‖Cw‖_{2q,c} ≤ κ‖w‖₂`: `E_1 ≤ T^{−1/(2q)}κ(2C + √C)(1 + log M)√ε`. -/
private theorem rowExpColumn_E_one (hd : RootState d) {q : ℕ} {κ C L T : ℝ} (hκ : 0 ≤ κ)
    (hC : 0 < C) (hL : 1 ≤ L) (hT : 0 < T)
    (hop : ∀ w : Site l → ℂ, wNorm (2 * q) d.mass (d.C *ᵥ w) ≤ κ * Real.sqrt (∑ y, ‖w y‖ ^ 2))
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ C * (d.J 0 / d.m))
    (hv : ∀ x, ‖d.v x‖ ≤ C * L * Real.sqrt (d.J 0 / d.m))
    (hB : ∀ f : Site l → ℂ, wNorm 2 d.mass (d.B *ᵥ f) ≤
      C * Real.sqrt (d.J 0 / d.m) * wNorm 2 d.mass f) (x : Site l) :
    colE d q (fun _ => 1) x T ≤ T ^ (-(1 / (2 * (q : ℝ)))) *
      (κ * Real.sqrt (d.J 0 / d.m) * ((2 * C + Real.sqrt C) * L)) := by
  have hc := (field_markov d hd).2.2.2.2.1
  have hz := rowExpColumn_unit hd x
  set z := colZ d x with hzdef
  set ε := d.J 0 / d.m with hεdef
  have hε0 : 0 ≤ ε := div_nonneg (rowExpColumn_J hd).1 hd.2.1.le
  have hs := Real.sqrt_nonneg ε
  have hsC := Real.sqrt_nonneg C
  -- the field part
  have hVz : Real.sqrt (∑ y, ‖(d.Vc *ᵥ z) y‖ ^ 2) ≤ 2 * C * L * Real.sqrt ε := by
    have h1 : ∑ y, ‖d.v y * z y‖ ^ 2 ≤ (C * L * Real.sqrt ε) ^ 2 := by
      calc _ ≤ ∑ y, (C * L * Real.sqrt ε) ^ 2 * ‖z y‖ ^ 2 := Finset.sum_le_sum fun y _ => by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv y) 2)
              (sq_nonneg _)
        _ = _ := by rw [← Finset.mul_sum, hz, mul_one]
    have h2 : ∑ y, ‖(d.B *ᵥ z) y‖ ^ 2 ≤ (C * L * Real.sqrt ε) ^ 2 := by
      have h3 := hB z
      rw [rowExpColumn_wNorm_two, rowExpColumn_wNorm_two, hz, Real.sqrt_one, mul_one] at h3
      have h4 : C * Real.sqrt ε ≤ C * L * Real.sqrt ε :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hL) hs
      exact (Real.sqrt_le_left (by positivity)).1 (h3.trans h4)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ ∑ y, (2 * ‖d.v y * z y‖ ^ 2 + 2 * ‖(d.B *ᵥ z) y‖ ^ 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have e : (d.Vc *ᵥ z) y = d.v y * z y + (d.B *ᵥ z) y := by
            simp [RespData.Vc, add_mulVec, mulVec_diagonal]
          rw [e]
          have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (d.v y * z y) ((d.B *ᵥ z) y)) 2
          nlinarith [sq_nonneg (‖d.v y * z y‖ - ‖(d.B *ᵥ z) y‖)]
      _ ≤ (2 * C * L * Real.sqrt ε) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith
  -- the noise part
  have hUz : ∑ j, ∑ y, ‖d.u j y * z y‖ ^ 2 ≤ C * ε := by
    rw [Finset.sum_comm]
    calc ∑ y, ∑ j, ‖d.u j y * z y‖ ^ 2 = ∑ y, ‖z y‖ ^ 2 * ∑ j, ‖d.u j y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow, mul_comm]
      _ ≤ ∑ y, ‖z y‖ ^ 2 * (C * ε) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (sq_nonneg _)
      _ = C * ε := by rw [← Finset.sum_mul, hz, one_mul]
  have hU : Real.sqrt (∑ j, wNorm (2 * q) d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2) ≤
      κ * Real.sqrt C * Real.sqrt ε := by
    have h1 : ∑ j, wNorm (2 * q) d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2 ≤
        κ ^ 2 * (C * ε) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hUz (sq_nonneg κ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc _ ≤ (κ * Real.sqrt (∑ y, ‖d.u j y * z y‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (rowExpColumn_wNorm_nonneg _ hc _) (hop _) 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ, Real.sqrt_mul hC.le, mul_assoc]
  unfold colE
  simp only [Complex.ofReal_one, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hT.le _)
  have h1 := (hop (d.Vc *ᵥ z)).trans (mul_le_mul_of_nonneg_left hVz hκ)
  have h2 : κ * Real.sqrt C * Real.sqrt ε ≤ κ * Real.sqrt C * Real.sqrt ε * L :=
    le_mul_of_one_le_right (by positivity) hL
  linarith

/-- The powers of `ε ∈ [0, 1]` used here. -/
private theorem rowExpColumn_eps {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Real.sqrt ε ≤ ε ^ (1 / 3 : ℝ) ∧ ε ^ (1 / 3 : ℝ) ≤ ε ^ (1 / 6 : ℝ) ∧
      Real.sqrt ε ≤ ε ^ (1 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact ⟨Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num),
    Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num),
    Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num)⟩

/-- §14.5, the errors of (8.3) [eq-A11-11-428] without weight. At exponent one, for `ε = J/K ≤ 1`,
`E_1 ≤ A(1 + log M)ε^{1/3}` and `D_1 ≤ Aε^{1/6}`. At exponent two the same bounds hold with a
normalization `T ≥ 1` when `J ≤ C_J`. -/
theorem rowExpColumn_one (C₀ a CJ : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (M : ℝ), RootState d → 1 < M →
      InvBound d C₀ → PolySize d M a → d.J 0 ≤ d.m → ∀ x : Site l,
      (colE d 1 (fun _ => 1) x 1 ≤ A * (1 + Real.log M) * (d.J 0 / d.m) ^ (1 / 3 : ℝ) ∧
        colD d 1 (fun _ => 1) x 1 ≤ A * (d.J 0 / d.m) ^ (1 / 6 : ℝ)) ∧
      ∀ T : ℝ, 1 ≤ T → d.J 0 ≤ CJ →
        colE d 2 (fun _ => 1) x T ≤ A * (1 + Real.log M) * (d.J 0 / d.m) ^ (1 / 3 : ℝ) ∧
        colD d 2 (fun _ => 1) x T ≤ A * (d.J 0 / d.m) ^ (1 / 6 : ℝ) := by
  obtain ⟨Cm, hCm, hmix⟩ := cl_mixed
  obtain ⟨C, hC, hwi⟩ := warm_inverse C₀ a hC₀ ha
  have hsC := Real.sqrt_nonneg C
  have hC00 : 0 < C₀ := by linarith
  set c₁ : ℝ := 2 * C + Real.sqrt C with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨1 + c₁ + (1 + 2 * CJ) * c₁ + 2 * C₀ + Cm * C₀ * (1 + CJ), by
    have : 0 ≤ (1 + 2 * CJ) * c₁ := by positivity
    have : 0 ≤ Cm * C₀ * (1 + CJ) := by positivity
    linarith, ?_⟩
  intro l _ d M hd hM hIB hPS hJm x
  obtain ⟨hsym, hop⟩ := rowExpColumn_ward hd
  obtain ⟨hJ0, hz4⟩ := rowExpColumn_J hd
  have hc := (field_markov d hd).2.2.2.2.1
  have ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  obtain ⟨hu, hξ, -, -, -, hv, hB⟩ := hwi l H E M d hH.1 hH.2 hβ hm hM hν hG hIB hPS
  obtain ⟨h4, hMix⟩ := hmix l H E d hH.1 hH.2 hβ hm hν hG
  set ε := d.J 0 / d.m with hεdef
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := (div_le_one hm).2 hJm
  have hmε : d.m * ε = d.J 0 := by rw [hεdef, mul_div_cancel₀ _ hm.ne']
  obtain ⟨hp1, hp2, hp3⟩ := rowExpColumn_eps hε0 hε1
  set e3 := ε ^ (1 / 3 : ℝ) with he3
  set e6 := ε ^ (1 / 6 : ℝ) with he6
  have he30 : 0 ≤ e3 := Real.rpow_nonneg hε0 _
  have he60 : 0 ≤ e6 := Real.rpow_nonneg hε0 _
  have he33 : e3 ^ 3 = ε := by
    rw [he3, ← Real.rpow_natCast, ← Real.rpow_mul hε0]
    norm_num
  have hL : 1 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM.le]
  set L := 1 + Real.log M with hLdef
  have hrow : ∀ y, ∑ b, ‖d.C y b‖ ^ 2 = d.m * d.mass y := fun y => by
    simp only [rowExpWeight_normSq hd, ← Finset.mul_sum]
    have h1 : ∑ z, d.mass z * d.D y z = 1 := (field_markov d hd).2.1 y
    rw [h1, mul_one]
  have hcol : ∀ y, ∑ b, ‖d.C b y‖ ^ 2 = d.m * d.mass y := fun y => by
    rw [← hrow y]
    exact Finset.sum_congr rfl fun b _ => by rw [hsym]
  have hB2 : ∀ f : Site l → ℂ, wNorm 2 d.mass (d.B *ᵥ f) ≤
      C * Real.sqrt ε * wNorm 2 d.mass f := fun f => by
    have h5 := hB (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl (by norm_num)
      (fun y => by simp [hcol y]) (fun y => by simp [hcol y]) f
    simpa only [Complex.ofReal_one, one_mul, div_one, mul_one] using h5
  -- `‖Cw‖_{4,c} ≤ κ‖w‖₂`
  set κ : ℝ := (2 * d.m * e3) ^ (1 / 4 : ℝ) with hκdef
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  have hκ4 : κ ^ 4 = 2 * d.m * e3 := by
    rw [hκdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hC4 : ∀ w : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ w) ≤
      κ * Real.sqrt (∑ y, ‖w y‖ ^ 2) := fun w => by
    have h1 := h4 w
    rw [rowExpColumn_wNorm_two] at h1
    refine (pow_le_pow_iff_left₀ (rowExpColumn_wNorm_nonneg 4 hc _)
      (mul_nonneg hκ0 (Real.sqrt_nonneg _)) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hκ4]
    exact h1
  have hC2 : ∀ w : Site l → ℂ, wNorm 2 d.mass (d.C *ᵥ w) ≤
      1 * Real.sqrt (∑ y, ‖w y‖ ^ 2) := fun w => by
    rw [rowExpColumn_wNorm_two, one_mul]
    refine Real.sqrt_le_sqrt ((hop w).trans (le_of_eq ?_))
    rw [one_pow, one_mul]
  -- the directions
  have hdir : ∀ θ : {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1},
      wNorm (4 / 3) d.mass (fun y => (∑ j, (θ.val j : ℂ) * d.ξ j y) * colZ d x y) ≤
        C₀ / Real.sqrt d.m * d.J 0 ^ (1 / 4 : ℝ) := fun θ => by
    refine (rowExpColumn_holder hc _ (colZ d x)).trans ?_
    refine mul_le_mul ?_ (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
      div_nonneg (by positivity) (hc a).le) (hz4 x) (by norm_num)) (Real.rpow_nonneg
      (Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le) _) (by positivity)
    calc _ ≤ (C₀ ^ 2 / d.m) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun z _ =>
            mul_nonneg (hc z).le (sq_nonneg _)) (hξ θ.val θ.property) (by norm_num)
      _ = C₀ / Real.sqrt d.m := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hC00.le]
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have hJ4 : 0 ≤ d.J 0 ^ (1 / 4 : ℝ) := Real.rpow_nonneg hJ0 _
  have hne : Nonempty {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1} :=
    ⟨⟨Pi.single x 1, by simp [Pi.single_apply]⟩⟩
  have hone : ∀ g : Site l → ℂ, (fun y => (((fun _ : Site l => (1 : ℝ)) y : ℝ) : ℂ) * g y) = g :=
    fun g => by funext y; simp
  have hQ1 : 0 ≤ (1 + 2 * CJ) * c₁ := by positivity
  have hQ2 : 0 ≤ Cm * C₀ * (1 + CJ) := by positivity
  refine ⟨⟨?_, ?_⟩, fun T hT hJC => ⟨?_, ?_⟩⟩
  · have h1 := rowExpColumn_E_one (q := 1) hd zero_le_one hC hL one_pos
      (by simpa only [Nat.cast_one, mul_one] using hC2) hu hv hB2 x
    rw [Real.one_rpow, one_mul, one_mul] at h1
    refine h1.trans ?_
    calc _ ≤ e3 * (c₁ * L) := mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ = c₁ * (L * e3) := by ring
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- duality with `‖C‖_{2→4,c}`
    unfold colD
    rw [Real.one_rpow, one_mul]
    refine ciSup_le fun θ => ?_
    rw [hone]
    set g : Site l → ℂ := fun y => (∑ j, (θ.val j : ℂ) * d.ξ j y) * colZ d x y with hg
    have hgn : wNorm (4 / 3) d.mass g ≤ C₀ / Real.sqrt d.m * d.J 0 ^ (1 / 4 : ℝ) := hdir θ
    rw [show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num, rowExpColumn_wNorm_two]
    set W := Real.sqrt (∑ y, ‖(d.C *ᵥ g) y‖ ^ 2) with hW
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    have hW2 : W ^ 2 = ∑ y, ‖(d.C *ᵥ g) y‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)
    set f : Site l → ℂ := fun y => (starRingEnd ℂ) ((d.C *ᵥ g) y) with hf
    have e1 : ((W ^ 2 : ℝ) : ℂ) = ∑ y, g y * (d.C *ᵥ f) y := by
      rw [hW2]
      push_cast
      calc ∑ y, ((‖(d.C *ᵥ g) y‖ : ℝ) : ℂ) ^ 2 = ∑ y, (∑ z, d.C y z * g z) * f y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Complex.mul_conj']
            rfl
        _ = _ := by
            simp only [Finset.sum_mul, mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
            rw [hsym z y]
            ring
    have hfW : Real.sqrt (∑ y, ‖f y‖ ^ 2) = W := by
      rw [hW]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by rw [hf, Complex.norm_conj]
    have h2 : W ^ 2 ≤ wNorm (4 / 3) d.mass g * (κ * W) := by
      have h3 : W ^ 2 = ‖((W ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [h3, e1]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      refine (rowExpColumn_dual hc g (d.C *ᵥ f)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (rowExpColumn_wNorm_nonneg _ hc _)
      have h5 := hC4 f
      rwa [hfW] at h5
    have h6 : W ≤ C₀ / Real.sqrt d.m * d.J 0 ^ (1 / 4 : ℝ) * κ := by
      rcases hW0.eq_or_lt with h7 | h7
      · rw [← h7]
        positivity
      · have h8 : W ≤ wNorm (4 / 3) d.mass g * κ := by
          rw [sq, ← mul_assoc] at h2
          exact le_of_mul_le_mul_right h2 h7
        exact h8.trans (mul_le_mul_of_nonneg_right hgn hκ0)
    have h9 : 1 / Real.sqrt d.m * d.J 0 ^ (1 / 4 : ℝ) * κ ≤ 2 * e3 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      have h10 : (Real.sqrt d.m) ^ 4 = d.m ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hm.le]
      have h11 : (d.J 0 ^ (1 / 4 : ℝ)) ^ 4 = d.J 0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0]
        norm_num
      rw [mul_pow, mul_pow, div_pow, h10, h11, hκ4, ← hmε, one_pow, ← he33]
      have h12 : 1 / d.m ^ 2 * (d.m * e3 ^ 3) * (2 * d.m * e3) = 2 * e3 ^ 4 := by
        field_simp
      rw [h12, mul_pow]
      have : 0 ≤ e3 ^ 4 := by positivity
      linarith
    calc W ≤ C₀ * (1 / Real.sqrt d.m * d.J 0 ^ (1 / 4 : ℝ) * κ) := by
          refine h6.trans (le_of_eq ?_)
          ring
      _ ≤ C₀ * (2 * e3) := mul_le_mul_of_nonneg_left h9 hC00.le
      _ ≤ C₀ * (2 * e6) := by linarith [mul_le_mul_of_nonneg_left hp2 hC00.le]
      _ = 2 * C₀ * e6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he60
  · have h1 := rowExpColumn_E_one (q := 2) hd hκ0 hC hL (by linarith : 0 < T)
      (by simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hC4) hu hv hB2 x
    refine h1.trans ?_
    have hT1 : T ^ (-(1 / (2 * ((2 : ℕ) : ℝ)))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
    have h2 : κ * Real.sqrt ε ≤ (1 + 2 * CJ) * e3 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      have hs4 : (Real.sqrt ε) ^ 4 = ε ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hε0]
      rw [mul_pow, hκ4, hs4, mul_pow]
      have h3 : 2 * d.m * e3 * ε ^ 2 = 2 * d.J 0 * e3 ^ 4 := by
        calc _ = 2 * (d.m * ε) * (e3 * ε) := by ring
          _ = 2 * d.J 0 * (e3 * e3 ^ 3) := by rw [hmε, he33]
          _ = _ := by ring
      rw [h3]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h5 : 1 + 2 * CJ ≤ (1 + 2 * CJ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    calc _ ≤ 1 * (κ * Real.sqrt ε * (c₁ * L)) :=
          mul_le_mul_of_nonneg_right hT1 (by positivity)
      _ ≤ 1 * ((1 + 2 * CJ) * e3 * (c₁ * L)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
            zero_le_one
      _ = (1 + 2 * CJ) * c₁ * (L * e3) := by ring
      _ ≤ _ := by
          rw [mul_assoc _ L e3]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hT1 : T ^ (-(1 / (2 * ((2 : ℕ) : ℝ)))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
    have hsup : (⨆ θ : {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1},
        wNorm (2 * ((2 : ℕ) : ℝ)) d.mass (fun y => (((fun _ : Site l => (1 : ℝ)) y : ℝ) : ℂ) *
          (d.C *ᵥ fun z => (∑ j, (θ.val j : ℂ) * d.ξ j z) * colZ d x z) y)) ≤
        Cm * C₀ * (1 + CJ) * e6 := by
      refine ciSup_le fun θ => ?_
      rw [hone, show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num]
      refine (hMix _).trans ?_
      have h1 : d.J 0 ^ (1 / 4 : ℝ) ≤ 1 + CJ := by
        calc _ ≤ (1 + CJ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hJ0 (by linarith) (by norm_num)
          _ ≤ (1 + CJ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = _ := Real.rpow_one _
      calc _ ≤ Cm * Real.sqrt d.m * e6 * (C₀ / Real.sqrt d.m * (1 + CJ)) :=
            mul_le_mul_of_nonneg_left ((hdir θ).trans
              (mul_le_mul_of_nonneg_left h1 (by positivity))) (by positivity)
        _ = _ := by field_simp
    unfold colD
    calc _ ≤ 1 * (Cm * C₀ * (1 + CJ) * e6) :=
          mul_le_mul hT1 hsup (Real.iSup_nonneg fun θ => rowExpColumn_wNorm_nonneg _ hc _)
            zero_le_one
      _ = Cm * C₀ * (1 + CJ) * e6 := one_mul _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he60

end Unweighted

/-! ### The errors with the weight `h` -/

section Weighted

variable {d : RespData l}

/-- `h(r) ≤ h(r₁)h(r₂)` for `r ≤ r₁ + r₂`. -/
private theorem rowExpColumn_rowH_mul {δ ζ b r r₁ r₂ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (h : r ≤ r₁ + r₂) :
    rowH δ ζ b r ≤ rowH δ ζ b r₁ * rowH δ ζ b r₂ := by
  have hσ : (2 : ℝ) ^ b - 1 ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) hb1
    rw [Real.rpow_one] at this
    linarith
  rcases le_total r₂ r₁ with h3 | h3
  · have := rowExpWeight_rowH_add hb0 hb1 hσ ha hr h2 h3 h
    rwa [Real.rpow_one] at this
  · have := rowExpWeight_rowH_add hb0 hb1 hσ ha hr h1 h3 (by linarith : r ≤ r₂ + r₁)
    rw [Real.rpow_one] at this
    linarith

/-- §14.5, the entries of the drift matrix contain a factor `C`:
`|B_xz| ≤ |C_xz|(U² + 2NU)` if `Σ_j|u(j)_x|² ≤ U²` and `(Kc_x)^{−1/2} ≤ N`. -/
private theorem rowExpColumn_B_entry {U N : ℝ} (hU : 0 ≤ U) (hN : 0 ≤ N)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ U ^ 2)
    (hZ : ∀ x, 1 / Real.sqrt (d.m * d.mass x) ≤ N) (x z : Site l) :
    ‖d.B x z‖ ≤ ‖d.C x z‖ * (U ^ 2 + 2 * (N * U)) := by
  have hu1 : ∀ j x, ‖d.u j x‖ ≤ U := fun j x =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) hU two_ne_zero).1
      ((Finset.single_le_sum (f := fun j => ‖d.u j x‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (hu x))
  have e1 : d.B x z = d.C x z * ((∑ j, d.u j x * d.u j z) - (∑ j, d.Zdir j x * d.u j z) -
      ∑ j, d.u j x * d.Zdir j z) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, RespData.B,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    ring
  have e2 : ∀ (f : Site l → ℂ) (x : Site l), ∑ j, d.Zdir j x * f j =
      ((1 / Real.sqrt (d.m * d.mass x) : ℝ) : ℂ) * f x := fun f x => by
    rw [Finset.sum_eq_single x (fun j _ hj => by simp [RespData.Zdir, Ne.symm hj]) (by simp)]
    simp [RespData.Zdir]
  have e3 : ∑ j, d.u j x * d.Zdir j z = ∑ j, d.Zdir j z * d.u j x :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hr : ∀ x, ‖((1 / Real.sqrt (d.m * d.mass x) : ℝ) : ℂ)‖ ≤ N := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hZ x
  have b1 : ‖∑ j, d.u j x * d.u j z‖ ≤ U ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j, (‖d.u j x‖ ^ 2 + ‖d.u j z‖ ^ 2) / 2 := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          nlinarith [sq_nonneg (‖d.u j x‖ - ‖d.u j z‖)]
      _ ≤ _ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          linarith [hu x, hu z]
  have b2 : ‖∑ j, d.Zdir j x * d.u j z‖ ≤ N * U := by
    rw [e2 (fun j => d.u j z), norm_mul]
    exact mul_le_mul (hr x) (hu1 _ _) (norm_nonneg _) hN
  have b3 : ‖∑ j, d.u j x * d.Zdir j z‖ ≤ N * U := by
    rw [e3, e2 (fun j => d.u j x), norm_mul]
    exact mul_le_mul (hr z) (hu1 _ _) (norm_nonneg _) hN
  rw [e1, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3).trans
    (le_of_eq ?_))
  ring

/-- §14.5, the errors of (8.3) [eq-A11-11-428] with a submultiplicative weight `H ≥ 1` for which
every weighted entry of `C` is at most `P`: `E_H, D_H ≤ A N⁵P³`, with `N ≥ 1` a bound of the number
of sites, of `c^{1−q}` and of `(Kc)^{−1/2}`, and `|v| ≤ VP`. -/
private theorem rowExpColumn_poly (hd : RootState d) {H : Site l → Site l → ℝ} {q : ℕ}
    {U V N P C₀ T : ℝ} (hq : 1 ≤ q) (hU : 0 ≤ U) (hV : 0 ≤ V) (hN : 1 ≤ N) (hP : 1 ≤ P)
    (hC₀ : 0 ≤ C₀) (hT : 1 ≤ T) (hH0 : ∀ x z, 0 ≤ H x z) (hH1 : ∀ x, H x x = 1)
    (hHs : ∀ x z, H x z = H z x) (hHm : ∀ x y z, H x z ≤ H x y * H y z)
    (hHC : ∀ x z, H x z * ‖d.C x z‖ ≤ P) (hcard : (Fintype.card (Site l) : ℝ) ≤ N)
    (hcN : ∀ x, d.mass x ^ (1 - (q : ℝ)) ≤ N)
    (hZ : ∀ x, 1 / Real.sqrt (d.m * d.mass x) ≤ N)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ U ^ 2) (hv : ∀ x, ‖d.v x‖ ≤ V * P)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m) (x₀ : Site l) :
    colE d q (H x₀) x₀ T ≤ (V + U ^ 2 + 3 * U + C₀) * (N ^ 5 * P ^ 3) ∧
      colD d q (H x₀) x₀ T ≤ (V + U ^ 2 + 3 * U + C₀) * (N ^ 5 * P ^ 3) := by
  have hc := (field_markov d hd).2.2.2.2.1
  have hsym := (rowExpColumn_ward hd).1
  have hm := hd.2.1
  have hN0 : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hcardS : ∀ (f : Site l → ℝ) (S : ℝ), 0 ≤ S → (∀ y, f y ≤ S) → ∑ y, f y ≤ N * S :=
    fun f S hS hf => by
      calc _ ≤ ∑ _y : Site l, S := Finset.sum_le_sum fun y _ => hf y
        _ = (Fintype.card (Site l) : ℝ) * S := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard hS
  -- the weighted column
  have hz : ∀ y, H x₀ y * ‖colZ d x₀ y‖ ≤ P * N := fun y => by
    have h0 : 0 ≤ Real.sqrt (d.m * d.mass x₀) := Real.sqrt_nonneg _
    have e : ‖colZ d x₀ y‖ = ‖d.C x₀ y‖ * (1 / Real.sqrt (d.m * d.mass x₀)) := by
      rw [colZ, norm_div, Complex.norm_real, Real.norm_of_nonneg h0, hsym x₀ y]
      ring
    rw [e, ← mul_assoc]
    exact mul_le_mul (hHC x₀ y) (hZ x₀) (by positivity) hP0
  -- the weighted field
  have hVc : ∀ y w, H y w * ‖d.Vc y w‖ ≤ (V + U ^ 2 + 2 * U) * (N * P) := fun y w => by
    have hNP : P ≤ N * P := le_mul_of_one_le_left hP0 hN
    have h1 : H y w * ‖d.B y w‖ ≤ P * (U ^ 2 + 2 * (N * U)) := by
      refine (mul_le_mul_of_nonneg_left (rowExpColumn_B_entry hU hN0 hu hZ y w) (hH0 y w)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hHC y w) (by positivity)
    have h2 : H y w * ‖(diagonal d.v : Matrix (Site l) (Site l) ℂ) y w‖ ≤ V * P := by
      by_cases h : y = w
      · subst h
        rw [diagonal_apply_eq, hH1, one_mul]
        exact hv y
      · rw [diagonal_apply_ne _ h, norm_zero, mul_zero]
        positivity
    calc _ ≤ H y w * (‖(diagonal d.v : Matrix (Site l) (Site l) ℂ) y w‖ + ‖d.B y w‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (hH0 y w)
      _ ≤ V * P + P * (U ^ 2 + 2 * (N * U)) := by linarith
      _ = V * P + U ^ 2 * P + 2 * U * (N * P) := by ring
      _ ≤ V * (N * P) + U ^ 2 * (N * P) + 2 * U * (N * P) := by gcongr
      _ = _ := by ring
  -- a weighted product
  have hprod : ∀ (g : Site l → ℂ) (x : Site l), H x₀ x * ‖(d.C *ᵥ g) x‖ ≤
      P * ∑ y, H x₀ y * ‖g y‖ := fun g x => by
    calc _ ≤ H x₀ x * ∑ y, ‖d.C x y‖ * ‖g y‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (hH0 _ _)
          exact Finset.sum_le_sum fun y _ => (norm_mul _ _).le
      _ = ∑ y, H x₀ x * (‖d.C x y‖ * ‖g y‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ y, P * (H x₀ y * ‖g y‖) := by
          refine Finset.sum_le_sum fun y _ => ?_
          calc _ ≤ H x₀ y * H y x * (‖d.C x y‖ * ‖g y‖) :=
                mul_le_mul_of_nonneg_right (hHm x₀ y x) (by positivity)
            _ = H x y * ‖d.C x y‖ * (H x₀ y * ‖g y‖) := by rw [hHs y x]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hHC x y)
                (mul_nonneg (hH0 _ _) (norm_nonneg _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hwt : ∀ (g : Site l → ℂ) (x : Site l), ‖(H x₀ x : ℂ) * g x‖ = H x₀ x * ‖g x‖ :=
    fun g x => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH0 _ _)]
  have hT1 : T ^ (-(1 / (2 * (q : ℝ)))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hT (by
      have : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
      linarith)
  have hNP5 : N ^ 3 * P ^ 2 ≤ N ^ 5 * P ^ 3 :=
    mul_le_mul (pow_le_pow_right₀ hN (by norm_num)) (pow_le_pow_right₀ hP (by norm_num))
      (by positivity) (by positivity)
  have hNP4 : N ^ 4 * P ^ 2 ≤ N ^ 5 * P ^ 3 :=
    mul_le_mul (pow_le_pow_right₀ hN (by norm_num)) (pow_le_pow_right₀ hP (by norm_num))
      (by positivity) (by positivity)
  constructor
  · -- the field part
    have s1 : ∀ y, H x₀ y * ‖(d.Vc *ᵥ colZ d x₀) y‖ ≤
        N * ((V + U ^ 2 + 2 * U) * (N * P) * (P * N)) := fun y => by
      calc _ ≤ H x₀ y * ∑ w, ‖d.Vc y w‖ * ‖colZ d x₀ w‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (hH0 _ _)
            exact Finset.sum_le_sum fun y _ => (norm_mul _ _).le
        _ = ∑ w, H x₀ y * (‖d.Vc y w‖ * ‖colZ d x₀ w‖) := Finset.mul_sum _ _ _
        _ ≤ _ := by
            refine hcardS _ _ (by positivity) fun w => ?_
            calc _ ≤ H x₀ w * H w y * (‖d.Vc y w‖ * ‖colZ d x₀ w‖) :=
                  mul_le_mul_of_nonneg_right (hHm x₀ w y) (by positivity)
              _ = H y w * ‖d.Vc y w‖ * (H x₀ w * ‖colZ d x₀ w‖) := by rw [hHs w y]; ring
              _ ≤ _ := mul_le_mul (hVc y w) (hz w) (mul_nonneg (hH0 _ _) (norm_nonneg _))
                  (by positivity)
    have s2 : wNorm (2 * q) d.mass
        (fun x => (H x₀ x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ colZ d x₀)) x) ≤
        (V + U ^ 2 + 2 * U) * (N ^ 5 * P ^ 3) := by
      refine (rowExpColumn_wNorm_sup hc hq hN hcard hcN (S := P * (N * (N *
        ((V + U ^ 2 + 2 * U) * (N * P) * (P * N))))) (by positivity) fun x => ?_).trans
        (le_of_eq (by ring))
      rw [hwt]
      exact (hprod _ x).trans (mul_le_mul_of_nonneg_left (hcardS _ _ (by positivity) s1) hP0)
    -- the noise part
    have s3 : ∀ j, wNorm (2 * q) d.mass
        (fun x => (H x₀ x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ≤
        N * (P * (P * N) * ∑ y, ‖d.u j y‖) := fun j => by
      have h0 : 0 ≤ ∑ y, ‖d.u j y‖ := Finset.sum_nonneg fun y _ => norm_nonneg _
      refine rowExpColumn_wNorm_sup hc hq hN hcard hcN (by positivity) fun x => ?_
      rw [hwt]
      refine (hprod _ x).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hP0
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul]
      calc _ = H x₀ y * ‖colZ d x₀ y‖ * ‖d.u j y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hz y) (norm_nonneg _)
    have s4 : Real.sqrt (∑ j, wNorm (2 * q) d.mass
        (fun x => (H x₀ x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2) ≤
        U * (N ^ 5 * P ^ 3) := by
      refine le_trans (Real.sqrt_le_iff.2 ⟨(by positivity : 0 ≤ U * (N ^ 3 * P ^ 2)), ?_⟩)
        (mul_le_mul_of_nonneg_left hNP5 hU)
      calc _ ≤ ∑ j, (N * (P * (P * N))) ^ 2 * (N * ∑ y, ‖d.u j y‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : (∑ y, ‖d.u j y‖) ^ 2 ≤ N * ∑ y, ‖d.u j y‖ ^ 2 := by
              refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
                (f := fun y => ‖d.u j y‖)).trans ?_
              rw [Finset.card_univ]
              exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun y _ => sq_nonneg _)
            calc _ ≤ (N * (P * (P * N) * ∑ y, ‖d.u j y‖)) ^ 2 :=
                  pow_le_pow_left₀ (rowExpColumn_wNorm_nonneg _ hc _) (s3 j) 2
              _ = (N * (P * (P * N))) ^ 2 * (∑ y, ‖d.u j y‖) ^ 2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (N * (P * (P * N))) ^ 2 * (N * ∑ y, ∑ j, ‖d.u j y‖ ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (N * (P * (P * N))) ^ 2 * (N * (N * U ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hN0) (sq_nonneg _)
            exact hcardS _ _ (sq_nonneg _) hu
        _ = _ := by ring
    unfold colE
    calc _ ≤ 1 * ((V + U ^ 2 + 2 * U) * (N ^ 5 * P ^ 3) + U * (N ^ 5 * P ^ 3)) :=
          mul_le_mul hT1 (add_le_add s2 s4) (add_nonneg (rowExpColumn_wNorm_nonneg _ hc _)
            (Real.sqrt_nonneg _)) zero_le_one
      _ = (V + U ^ 2 + 3 * U) * (N ^ 5 * P ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hsup : (⨆ θ : {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1}, wNorm (2 * q) d.mass
        (fun x => (H x₀ x : ℂ) *
          (d.C *ᵥ fun y => (∑ j, (θ.val j : ℂ) * d.ξ j y) * colZ d x₀ y) x)) ≤
        C₀ * (N ^ 4 * P ^ 2) := by
      refine Real.iSup_le (fun θ => ?_) (by positivity)
      set g : Site l → ℂ := fun y => ∑ j, (θ.val j : ℂ) * d.ξ j y with hg
      have g1 : ∀ y, ‖g y‖ ≤ C₀ * N := fun y => by
        have h1 := (Finset.single_le_sum (f := fun x => d.mass x * ‖g x‖ ^ 2)
          (fun x _ => mul_nonneg (hc x).le (sq_nonneg _)) (Finset.mem_univ y)).trans
          (hξ θ.val θ.property)
        have hmc : 0 < d.m * d.mass y := mul_pos hm (hc y)
        have h2 : ‖g y‖ ^ 2 ≤ (C₀ * (1 / Real.sqrt (d.m * d.mass y))) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hmc.le, mul_one_div, le_div_iff₀ hmc]
          have h3 : d.mass y * ‖g y‖ ^ 2 * d.m ≤ C₀ ^ 2 := (le_div_iff₀ hm).1 h1
          linarith
        exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2).trans
          (mul_le_mul_of_nonneg_left (hZ y) hC₀)
      refine (rowExpColumn_wNorm_sup hc hq hN hcard hcN (S := P * (N * (C₀ * N * (P * N))))
        (by positivity) fun x => ?_).trans (le_of_eq (by ring))
      rw [hwt]
      refine (hprod _ x).trans (mul_le_mul_of_nonneg_left (hcardS _ _ (by positivity)
        fun y => ?_) hP0)
      rw [norm_mul]
      calc _ = ‖g y‖ * (H x₀ y * ‖colZ d x₀ y‖) := by ring
        _ ≤ _ := mul_le_mul (g1 y) (hz y) (mul_nonneg (hH0 _ _) (norm_nonneg _)) (by positivity)
    unfold colD
    calc _ ≤ 1 * (C₀ * (N ^ 4 * P ^ 2)) :=
          mul_le_mul hT1 hsup (Real.iSup_nonneg fun θ => rowExpColumn_wNorm_nonneg _ hc _)
            zero_le_one
      _ ≤ C₀ * (N ^ 5 * P ^ 3) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hNP4 hC₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg U]) (by positivity)

/-- The exponent `C''` of the full-weight bounds of §14.5, for data of polynomial size `a` with
`Z_h ≤ M^{D_*+4}`. -/
def rowExpColumn_exp (a DS : ℝ) : ℝ := 13 / 2 * a + 3 / 2 * (DS + 4)

/-- §14.5, the errors of (8.3) [eq-A11-11-428] with the full weight `h`: for data of polynomial size
`a` in `M` with `Z_h ≤ M^{D_*+4}`, `β ≤ 1`, `J ≤ K` and a normalization `T ≥ 1`, both errors are at
most `A M^{C''}` at both exponents, with `C'' = 13a/2 + 3(D_*+4)/2` independent of the weight
parameters. -/
theorem rowExpColumn_full (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (M DS δ ζ b R T : ℝ) (q : ℕ), RootState d → 1 < M →
      InvBound d C₀ → PolySize d M a → d.J 0 ≤ d.m → d.β ≤ 1 → 0 ≤ DS → 0 < R → 0 < b → b ≤ 1 →
      0 ≤ δ * ζ → 1 ≤ T → (q = 1 ∨ q = 2) →
      (∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2) / ((l : ℝ) ^ 2 * d.β) ≤
        M ^ (DS + 4) → ∀ x : Site l,
      colE d q (fun z => rowH δ ζ b (rDist d R x z)) x T ≤ A * M ^ rowExpColumn_exp a DS ∧
        colD d q (fun z => rowH δ ζ b (rDist d R x z)) x T ≤ A * M ^ rowExpColumn_exp a DS := by
  obtain ⟨C, hC, hwi⟩ := warm_inverse C₀ a hC₀ ha
  have hsC := Real.sqrt_nonneg C
  refine ⟨C + Real.sqrt C ^ 2 + 3 * Real.sqrt C + C₀, by nlinarith, ?_⟩
  intro l _ d M DS δ ζ b R T q hd hM hIB hPS hJm hβ1 hDS hR hb0 hb1 hδ hT hq hZh x
  have hc := (field_markov d hd).2.2.2.2.1
  have hJ0 := (rowExpColumn_J hd).1
  have hK := rowExpWeight_ker hd hR
  have ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  obtain ⟨hu, hξ, -, -, -, hv, -⟩ := hwi l H E M d hH.1 hH.2 hβ hm hM hν hG hIB hPS
  obtain ⟨hcard, hmass, hm1, -⟩ := hPS
  have hM0 : 0 < M := by linarith
  have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm.le
  have hε1 : d.J 0 / d.m ≤ 1 := (div_le_one hm).2 hJm
  set N := M ^ a with hNdef
  set P := M ^ ((DS + 4 + a) / 2) with hPdef
  have hN : 1 ≤ N := Real.one_le_rpow hM.le ha.le
  have hP : 1 ≤ P := Real.one_le_rpow hM.le (by linarith)
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have hl2 : (l : ℝ) ^ 2 ≤ N := by
    have h1 := hcard
    rw [Fintype.card_prod, ZMod.card] at h1
    push_cast at h1
    rwa [← sq] at h1
  have hPM : M ≤ P := by
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM.le (by linarith)
  have hlogM : 1 + Real.log M ≤ P := by linarith [Real.log_le_sub_one_of_pos hM0]
  have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hinv : M ^ (-a) = N⁻¹ := Real.rpow_neg hM0.le a
  have hcN : ∀ y, d.mass y ^ (1 - (q : ℝ)) ≤ N := fun y => by
    rcases hq with rfl | rfl
    · simpa using hN
    · rw [show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      have h1 := (hmass y).1
      rw [hinv] at h1
      exact inv_le_of_inv_le₀ (by linarith) h1
  have hZ : ∀ y, 1 / Real.sqrt (d.m * d.mass y) ≤ N := fun y => by
    have h1 : N⁻¹ * N⁻¹ ≤ d.m * d.mass y := by
      rw [← hinv]
      exact mul_le_mul hm1 (hmass y).1 (Real.rpow_nonneg hM0.le _) hm.le
    have h2 : N⁻¹ ≤ Real.sqrt (d.m * d.mass y) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact h1)
    rw [one_div]
    exact inv_le_of_inv_le₀ (by linarith) h2
  have hHC : ∀ y z, rowH δ ζ b (rDist d R y z) * ‖d.C y z‖ ≤ P := fun y z => by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (rowExpWeight_rowH_pos _ _ _ _).le (norm_nonneg _))
      (by linarith) two_ne_zero).1 ?_
    rw [div_le_iff₀ (by positivity)] at hZh
    have h1 : (rowH δ ζ b (rDist d R y z) * ‖d.C y z‖) ^ 2 ≤
        ∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2 := by
      rw [mul_pow]
      refine le_trans ?_ (Finset.single_le_sum (f := fun x =>
        ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2) (fun x _ =>
          Finset.sum_nonneg fun z _ => by positivity) (Finset.mem_univ y))
      exact Finset.single_le_sum (f := fun z =>
        rowH δ ζ b (rDist d R y z) ^ 2 * ‖d.C y z‖ ^ 2) (fun z _ => by positivity)
          (Finset.mem_univ z)
    have h2 : (l : ℝ) ^ 2 * d.β ≤ N := (mul_le_of_le_one_right (by positivity) hβ1).trans hl2
    refine (h1.trans hZh).trans ((mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg hM0.le _)).trans (le_of_eq ?_))
    rw [hNdef, hPdef, ← Real.rpow_add hM0, ← Real.rpow_mul_natCast hM0.le]
    congr 1
    push_cast
    ring
  have hu' : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Real.sqrt C ^ 2 := fun y => by
    rw [Real.sq_sqrt hC.le]
    exact (hu y).trans (mul_le_of_le_one_right hC.le hε1)
  have hv' : ∀ y, ‖d.v y‖ ≤ C * P := fun y => by
    refine (hv y).trans ?_
    have h1 : Real.sqrt (d.J 0 / d.m) ≤ 1 := Real.sqrt_le_one.2 hε1
    have hlog : 0 ≤ Real.log M := Real.log_nonneg hM.le
    exact (mul_le_of_le_one_right (by positivity) h1).trans
      (mul_le_mul_of_nonneg_left hlogM hC.le)
  have h := rowExpColumn_poly (H := fun x z => rowH δ ζ b (rDist d R x z)) (q := q) (T := T) hd
    hq1 hsC hC.le hN hP (by linarith : 0 ≤ C₀) hT (fun y z => (rowExpWeight_rowH_pos _ _ _ _).le)
    (fun y => by
      have h1 : rDist d R y y = 0 := by simp [rDist, RespData.rho, torusDist, cyclicDist]
      rw [h1, rowH, mul_zero, Real.zero_rpow hb0.ne', Real.exp_zero])
    (fun y z => by rw [hK.r_symm])
    (fun y w z => rowExpColumn_rowH_mul hb0 hb1 hδ (hK.r_nonneg _ _) (hK.r_nonneg _ _)
      (hK.r_nonneg _ _) (hK.r_tri _ _ _)) hHC hcard hcN hZ hu' hv' hξ x
  have e : N ^ 5 * P ^ 3 = M ^ rowExpColumn_exp a DS := by
    rw [hNdef, hPdef, ← Real.rpow_mul_natCast hM0.le, ← Real.rpow_mul_natCast hM0.le,
      ← Real.rpow_add hM0, rowExpColumn_exp]
    congr 1
    push_cast
    ring
  rwa [e] at h

end Weighted

/-! ### The errors with the weight `w` -/

section Interpolated

variable {d : RespData l}

/-- `E_b ≥ 0`. -/
private theorem rowExpColumn_E_nonneg (hc : ∀ x, 0 < d.mass x) (q : ℕ) (b : Site l → ℝ)
    (x : Site l) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ colE d q b x T :=
  mul_nonneg (Real.rpow_nonneg hT _)
    (add_nonneg (rowExpColumn_wNorm_nonneg _ hc _) (Real.sqrt_nonneg _))

/-- `D_b ≥ 0`. -/
private theorem rowExpColumn_D_nonneg (hc : ∀ x, 0 < d.mass x) (q : ℕ) (b : Site l → ℝ)
    (x : Site l) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ colD d q b x T :=
  mul_nonneg (Real.rpow_nonneg hT _)
    (Real.iSup_nonneg fun _ => rowExpColumn_wNorm_nonneg _ hc _)

/-- The Hölder step of §14.5 for one error: with `X ≤ K₁𝔟^{−α}`, `Y ≤ K₂𝔟^{A_bC''}` and
`2τA_b(C'' + 1) < d/50000`, the interpolated error keeps the inverse power
`𝔟^{−(α − d/50000)}`. -/
private theorem rowExpColumn_hoelder {W X Y Cw K₁ K₂ 𝔟 α τ Ab Cp : ℝ} (h𝔟 : 1 < 𝔟) (hCw : 0 ≤ Cw)
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hα1 : α ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4)
    (hAb : 1 ≤ Ab) (hexp : 2 * τ * Ab * (Cp + 1) < dExp / 50000) (hX0 : 0 ≤ X)
    (hY0 : 0 ≤ Y) (hX : X ≤ K₁ * 𝔟 ^ (-α)) (hY : Y ≤ K₂ * 𝔟 ^ (Ab * Cp))
    (hW : W ≤ Cw * (X ^ (1 - 2 * τ) * Y ^ (2 * τ))) :
    W ≤ Cw * K₁ * K₂ * 𝔟 ^ (-(α - dExp / 50000)) := by
  have h1 := rowExpWeight_interp_exp (V := 𝔟) (θ := 2 * τ) (by linarith) hK₁ hK₂ (by linarith)
    (by linarith) hX0 hY0 hX hY
  have h2 : 𝔟 ^ (-(α - 2 * τ * (α + Ab * Cp))) ≤ 𝔟 ^ (-(α - dExp / 50000)) := by
    refine Real.rpow_le_rpow_of_exponent_le h𝔟.le ?_
    have h3 : 2 * τ * (α + Ab * Cp) ≤ 2 * τ * (Ab * (Cp + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  refine hW.trans ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
    (by positivity))) hCw).trans (le_of_eq ?_))
  ring

/-- §14.5, the errors of (8.3) [eq-A11-11-428] with the weight `w(r_x·)`, by Hölder between the
errors without weight and those with the full weight `h`: with `C'' = 13a/2 + 3(D_*+4)/2`,
`2τA_b(C'' + 1) < d/50000`, `𝔪 ≤ 𝔟^{A_b}` and `J ≤ K𝔟^{−d/12}`, at exponent one
`E_w ≤ A(1 + log 𝔪)𝔟^{−(d/36 − d/50000)}` and `D_w ≤ A𝔟^{−(d/72 − d/50000)}`; at exponent two the
same bounds hold with a normalization `T ≥ 1` when `J ≤ C_J`. -/
theorem rowExpColumn_errors (C₀ a CJ DS b τ Ab : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hCJ : 0 ≤ CJ)
    (hDS : 0 ≤ DS) (hb0 : 0 < b) (hb1 : b ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 4) (hAb : 1 ≤ Ab)
    (hexp : 2 * τ * Ab * (rowExpColumn_exp a DS + 1) < dExp / 50000) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (𝔪 𝔟 δ ζ R : ℝ), RootState d →
      1 < 𝔪 → InvBound d C₀ → PolySize d 𝔪 a → d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) → d.β ≤ 1 →
      0 < R → 0 ≤ δ * ζ → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      (∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2) / ((l : ℝ) ^ 2 * d.β) ≤
        𝔪 ^ (DS + 4) → ∀ x : Site l,
      let w : Site l → ℝ := fun z => rowWt δ ζ b τ (rDist d R x z)
      (colE d 1 w x 1 ≤ A * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 36 - dExp / 50000)) ∧
        colD d 1 w x 1 ≤ A * 𝔟 ^ (-(dExp / 72 - dExp / 50000))) ∧
      ∀ T : ℝ, 1 ≤ T → d.J 0 ≤ CJ →
        colE d 2 w x T ≤ A * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 36 - dExp / 50000)) ∧
        colD d 2 w x T ≤ A * 𝔟 ^ (-(dExp / 72 - dExp / 50000)) := by
  obtain ⟨A₁, hA₁, h1⟩ := rowExpColumn_one C₀ a CJ hC₀ ha hCJ
  obtain ⟨A₂, hA₂, h2⟩ := rowExpColumn_full C₀ a hC₀ ha
  obtain ⟨Cw, hCw, hwh⟩ := rowExpWeight_rowWt_le_rowH hb0 hτ0
  have hCw0 : 0 ≤ Cw := by linarith
  refine ⟨Cw * A₁ * A₂, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCw hA₁) hA₂, ?_⟩
  intro l _ d 𝔪 𝔟 δ ζ R hd h𝔪 hIB hPS hJ hβ1 hR hδ h𝔟 h𝔪𝔟 hZ x w
  have hdE : 0 < dExp := by norm_num [dExp]
  have hdE1 : dExp ≤ 1 := by norm_num [dExp]
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h3
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h3) (by linarith : 0 ≤ Ab)
    linarith
  have hc := (field_markov d hd).2.2.2.2.1
  have hm := hd.2.1
  have hJ0 := (rowExpColumn_J hd).1
  have hr := (rowExpWeight_ker hd hR).r_nonneg x
  have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm.le
  have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm]
    linarith
  have hJm : d.J 0 ≤ d.m := hJ.trans (mul_le_of_le_one_right hm.le
    (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by linarith)))
  have hL : 1 ≤ 1 + Real.log 𝔪 := by linarith [Real.log_nonneg h𝔪.le]
  have hp3 : (d.J 0 / d.m) ^ (1 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 36)) := by
    refine (Real.rpow_le_rpow hε0 hε (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔟.le]
    congr 1
    ring
  have hp6 : (d.J 0 / d.m) ^ (1 / 6 : ℝ) ≤ 𝔟 ^ (-(dExp / 72)) := by
    refine (Real.rpow_le_rpow hε0 hε (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔟.le]
    congr 1
    ring
  have hCp : 0 ≤ rowExpColumn_exp a DS := by
    rw [rowExpColumn_exp]
    positivity
  have hpow : A₂ * 𝔪 ^ rowExpColumn_exp a DS ≤ A₂ * 𝔟 ^ (Ab * rowExpColumn_exp a DS) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [Real.rpow_mul h𝔟.le]
    exact Real.rpow_le_rpow (by linarith) h𝔪𝔟 hCp
  have hw0 : ∀ z, 0 ≤ w z := fun z => rowExpWeight_rowWt_nonneg b τ hδ (hr z)
  have hh0 : ∀ z, 0 ≤ rowH δ ζ b (rDist d R x z) := fun z => (rowExpWeight_rowH_pos _ _ _ _).le
  have hww : ∀ z, w z ≤ Cw * rowH δ ζ b (rDist d R x z) ^ (2 * τ) := fun z => hwh δ ζ _ hδ (hr z)
  have hK1 : 1 ≤ A₁ * (1 + Real.log 𝔪) := one_le_mul_of_one_le_of_one_le hA₁ hL
  -- both errors from the two endpoint bounds
  have key : ∀ (q : ℕ) (T : ℝ), (q = 1 ∨ q = 2) → 1 ≤ T →
      colE d q (fun _ => 1) x T ≤ A₁ * (1 + Real.log 𝔪) * (d.J 0 / d.m) ^ (1 / 3 : ℝ) →
      colD d q (fun _ => 1) x T ≤ A₁ * (d.J 0 / d.m) ^ (1 / 6 : ℝ) →
      colE d q w x T ≤ Cw * A₁ * A₂ * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 36 - dExp / 50000)) ∧
        colD d q w x T ≤ Cw * A₁ * A₂ * 𝔟 ^ (-(dExp / 72 - dExp / 50000)) := by
    intro q T hq hT hE hD
    have hq0 : 0 < q := by rcases hq with rfl | rfl <;> norm_num
    have hT0 : 0 < T := by linarith
    obtain ⟨f1, f2⟩ := h2 l d 𝔪 DS δ ζ b R T q hd h𝔪 hIB hPS hJm hβ1 hDS hR hb0 hb1 hδ hT hq hZ x
    have hsE := rowExpWeight_colE_interp hc hq0 (by linarith : 0 < 2 * τ) (by linarith) hCw0 hT0
      hw0 hh0 hww x
    have hsD := rowExpWeight_colD_interp hc hq0 (by linarith : 0 < 2 * τ) (by linarith) hCw0 hT0
      hw0 hh0 hww x
    constructor
    · refine (rowExpColumn_hoelder h𝔟1 hCw0 hK1 hA₂ (by linarith) hτ0 hτ1 hAb hexp
        (rowExpColumn_E_nonneg hc q _ x hT0.le) (rowExpColumn_E_nonneg hc q _ x hT0.le)
        (hE.trans (mul_le_mul_of_nonneg_left hp3 (by linarith))) (f1.trans hpow) hsE).trans
        (le_of_eq ?_)
      ring
    · exact rowExpColumn_hoelder h𝔟1 hCw0 hA₁ hA₂ (by linarith) hτ0 hτ1 hAb hexp
        (rowExpColumn_D_nonneg hc q _ x hT0.le) (rowExpColumn_D_nonneg hc q _ x hT0.le)
        (hD.trans (mul_le_mul_of_nonneg_left hp6 (by linarith))) (f2.trans hpow) hsD
  obtain ⟨⟨a1, a2⟩, a3⟩ := h1 l d 𝔪 hd h𝔪 hIB hPS hJm x
  exact ⟨key 1 1 (Or.inl rfl) le_rfl a1 a2, fun T hT hJC =>
    key 2 T (Or.inr rfl) hT (a3 T hT hJC).1 (a3 T hT hJC).2⟩

end Interpolated

/-! ### The normalized tests with declining lengths -/

section Functional

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y δ ζ b τ : ℝ}
  {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
  {r : Site l → Site l → ℝ}

/-- The weight `w` at the time `t` with the lengths `r` of the time `s` declining as
`r e^{−3(t−s)/16}` (§14.5). -/
def rowExpColumn_wt (δ ζ b τ : ℝ) (r : Site l → Site l → ℝ) (s t : ℝ) (x z : Site l) : ℝ :=
  rowWt δ ζ b τ (r x z * Real.exp (-(3 / 16 * (t - s))))

/-- The normalized column test at `x` along a branch from the time `s`, with the declining lengths:
`‖w(r_x·)z‖_{2q,c}^{2q}/T` for the normalized column `z = Ce_x/√(Kc_x)`. -/
def rowExpColumn_F (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (δ ζ b τ : ℝ) (r : Site l → Site l → ℝ) (q : ℕ)
    (T : ℝ → ℝ) (s : ℝ) (x : Site l) (p' : (Site l → ℝ) × ℝ) : ℝ :=
  Warm.colY (baseBranch H0 E γ Y ν p') q (rowExpColumn_wt δ ζ b τ r s p'.2 x) x / T p'.2

omit [NeZero l] in
/-- At the initial time the declining weight is `w`. -/
theorem rowExpColumn_wt_self (δ ζ b τ : ℝ) (r : Site l → Site l → ℝ) (s : ℝ) (x : Site l) :
    rowExpColumn_wt δ ζ b τ r s s x = fun z => rowWt δ ζ b τ (r x z) := by
  funext z
  rw [rowExpColumn_wt, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]

/-- At a positive solution the functional at exponent one is the row test of (14.11) [wa:high]. -/
theorem rowExpColumn_F_row {p' : (Site l → ℝ) × ℝ} (hd : RootState (baseBranch H0 E γ Y ν p'))
    (s : ℝ) (x : Site l) : rowExpColumn_F H0 E γ Y ν δ ζ b τ r 1 (fun _ => 1) s x p' =
      ∑ z, rowExpColumn_wt δ ζ b τ r s p'.2 x z ^ 2 * (baseBranch H0 E γ Y ν p').P x z := by
  rw [rowExpColumn_F, div_one, rowExpWeight_colY_row hd]

/-- At a positive solution the functional at exponent two is the fourth test (14.12) [wa:decline]
divided by the normalization. -/
theorem rowExpColumn_F_fourth {p' : (Site l → ℝ) × ℝ} (hd : RootState (baseBranch H0 E γ Y ν p'))
    (T : ℝ → ℝ) (s : ℝ) (x : Site l) : rowExpColumn_F H0 E γ Y ν δ ζ b τ r 2 T s x p' =
      (∑ z, (baseBranch H0 E γ Y ν p').mass z * rowExpColumn_wt δ ζ b τ r s p'.2 x z ^ 4 *
        (baseBranch H0 E γ Y ν p').D x z ^ 2) / T p'.2 := by
  rw [rowExpColumn_F, rowExpWeight_colY_fourth hd]

omit [NeZero l] in
/-- The declining weight is smooth in time. -/
private theorem rowExpColumn_wt_smooth (ha : 0 ≤ δ * ζ) (hr : ∀ x z, 0 ≤ r x z) (s t : ℝ)
    (x z : Site l) : ContDiffAt ℝ 2 (fun t => rowExpColumn_wt δ ζ b τ r s t x z) t := by
  have h0 : ContDiffAt ℝ 2 (fun t : ℝ => δ * ζ * (r x z * Real.exp (-(3 / 16 * (t - s))))) t :=
    (contDiff_const.mul (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).neg))).contDiffAt
  have h2 : ContDiffAt ℝ 2
      (fun t => (δ * ζ * (r x z * Real.exp (-(3 / 16 * (t - s))))) ^ b) t := by
    rcases (mul_nonneg ha (hr x z)).eq_or_lt with h1 | h1
    · have e : (fun t : ℝ => (δ * ζ * (r x z * Real.exp (-(3 / 16 * (t - s))))) ^ b) =
          fun _ => (0 : ℝ) ^ b := funext fun t => by
        rw [← mul_assoc, ← h1, zero_mul]
      rw [e]
      exact contDiffAt_const
    · refine h0.rpow_const_of_ne ?_
      rw [← mul_assoc]
      exact (mul_pos h1 (Real.exp_pos _)).ne'
  have e : (fun t => rowExpColumn_wt δ ζ b τ r s t x z) = fun t =>
      (δ * ζ * (r x z * Real.exp (-(3 / 16 * (t - s))))) ^ (400 : ℕ) *
        Real.exp (τ * (δ * ζ * (r x z * Real.exp (-(3 / 16 * (t - s))))) ^ b) := funext fun t => by
    rw [rowExpColumn_wt, rowWt, rowExpWeight_rowH_rpow]
  rw [e]
  exact (h0.pow 400).mul (Real.contDiff_exp.contDiffAt.comp t (contDiffAt_const.mul h2))

/-- The normalized test with declining lengths is `C²` at a state of a base branch. -/
theorem rowExpColumn_smooth (hRS : RealSym H0) (hγ : 0 < γ) (hY : 0 < Y)
    (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (ha : 0 ≤ δ * ζ) (hr : ∀ x z, 0 ≤ r x z) (q : ℕ)
    {T : ℝ → ℝ} (hT : ContDiffAt ℝ 2 T p.2) (hT0 : T p.2 ≠ 0) (s : ℝ) (x : Site l) :
    ContDiffAt ℝ 2 (rowExpColumn_F H0 E γ Y ν δ ζ b τ r q T s x) p := by
  have hd := rowExpHigh_rootState hRS hγ hY hν hp
  have hc := (field_markov _ hd).2.2.2.2.1
  obtain ⟨hC, -, hy, hβ⟩ := loc_smooth hγ hY hν hp
  have hy' : ∀ a, ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').y a) p := fun a =>
    Complex.reCLM.contDiff.contDiffAt.comp p (hy a)
  have hβ' : ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').β) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p hβ
  have hmass : ∀ a, ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').mass a) p := fun a =>
    (hβ'.div_const (1 / (γ * Y))).mul ((hy' a).pow 2)
  have hKc : 0 < 1 / (γ * Y) * (baseBranch H0 E γ Y ν p).mass x :=
    mul_pos (one_div_pos.2 (mul_pos hγ hY)) (hc x)
  have hsq : ContDiffAt ℝ 2 (fun p' =>
      Real.sqrt (1 / (γ * Y) * (baseBranch H0 E γ Y ν p').mass x)) p :=
    (contDiffAt_const.mul (hmass x)).sqrt hKc.ne'
  have hZ : ∀ a, ContDiffAt ℝ 2 (fun p' => colZ (baseBranch H0 E γ Y ν p') x a) p := fun a => by
    have h1 : ContDiffAt ℝ 2 (fun p' =>
        ((Real.sqrt (1 / (γ * Y) * (baseBranch H0 E γ Y ν p').mass x) : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p hsq
    have h2 := (hC a x).mul (h1.inv (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hKc).ne'))
    exact h2
  have hW : ∀ z, ContDiffAt ℝ 2
      (fun p' : (Site l → ℝ) × ℝ => rowExpColumn_wt δ ζ b τ r s p'.2 x z) p := fun z =>
    (rowExpColumn_wt_smooth ha hr s p.2 x z).comp p contDiffAt_snd
  have e : rowExpColumn_F H0 E γ Y ν δ ζ b τ r q T s x = fun p' => (∑ z,
      (baseBranch H0 E γ Y ν p').mass z ^ (1 - (q : ℝ)) *
        rowExpColumn_wt δ ζ b τ r s p'.2 x z ^ (2 * q) *
        (‖colZ (baseBranch H0 E γ Y ν p') x z‖ ^ 2) ^ q) / T p'.2 := funext fun p' => by
    simp only [rowExpColumn_F, Warm.colY, pow_mul ‖_‖]
  rw [e]
  refine ContDiffAt.div (ContDiffAt.sum fun z _ => ?_) (hT.comp p contDiffAt_snd) hT0
  exact (((hmass z).rpow_const_of_ne (hc z).ne').mul ((hW z).pow _)).mul
    (((hZ z).norm_sq ℝ).pow _)

/-- The noise and the generator of a real `C²` function of the state are real. -/
private theorem rowExpColumn_real {f : (Site l → ℝ) × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    (∀ j, noiseCoef γ (fun p' => ((f p' : ℝ) : ℂ)) p j =
      (((noiseCoef γ (fun p' => ((f p' : ℝ) : ℂ)) p j).re : ℝ) : ℂ)) ∧
    gen γ (fun p' => ((f p' : ℝ) : ℂ)) p =
      (((gen γ (fun p' => ((f p' : ℝ) : ℂ)) p).re : ℝ) : ℂ) := by
  have h := col_cgen_clm (γ := γ) (Complex.ofRealCLM.comp Complex.reCLM)
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p hf)
  exact ⟨fun j => h.2.1 j, h.2.2⟩

/-- (8.4) [eq-A11-11-429] for a normalized column test of §14.5 with declining lengths, at a state
of a base branch. With `X = Y/T` at the state, the generator is at most
`−(1 + 150q + T'/T)X + q(2q−1)𝓘/T + C(E_w + E_w² + (1 + log 𝔪)√ε)` and the standard deviation at
most `2qX^{1−1/(2q)}D_w + C√ε`. -/
theorem rowExpColumn_base (C₀ a KT : ℝ) (q : ℕ) (hq : q = 1 ∨ q = 2) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (𝔪 δ ζ b τ T' : ℝ) (r : Site l → Site l → ℝ) (T : ℝ → ℝ) (x : Site l),
      BranchState' H0 E γ Y a C₀ 𝔪 ν U p →
      let d := baseBranch H0 E γ Y ν p
      let w : Site l → ℝ := fun z => rowWt δ ζ b τ (r x z)
      d.J 0 ≤ d.m → 0 ≤ b → 0 ≤ τ → 0 ≤ δ * ζ → (∀ x z, 0 ≤ r x z) → ContDiffAt ℝ 2 T p.2 →
      0 < T p.2 → HasDerivAt T T' p.2 → Warm.colY d q w x + colI d q w x ≤ KT * T p.2 →
      let F := rowExpColumn_F H0 E γ Y ν δ ζ b τ r q T p.2 x
      ∃ (L : ℝ) (n : Site l → ℝ),
        (∀ j, noiseCoef γ (fun p' => ((F p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
        gen γ (fun p' => ((F p' : ℝ) : ℂ)) p = ((L : ℝ) : ℂ) ∧
        L ≤ -(1 + 150 * q + T' / T p.2) * F p + q * (2 * q - 1) * colI d q w x / T p.2 +
          C * (colE d q w x (T p.2) + colE d q w x (T p.2) ^ 2 +
            (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m)) ∧
        Real.sqrt (∑ j, n j ^ 2) ≤ 2 * q * F p ^ (1 - 1 / (2 * (q : ℝ))) * colD d q w x (T p.2) +
          C * Real.sqrt (d.J 0 / d.m) := by
  obtain ⟨C, hC, hbc⟩ := base_column C₀ a KT q hq hC₀ ha
  refine ⟨C, hC, ?_⟩
  intro l _ H0 E γ Y ν U p 𝔪 δ ζ b τ T' r T x hst d w hJ hb hτ hδ hr hTs hT0 hTd hYI F
  have ⟨hRS, hγ, hY, h𝔪, hν, hp, hIB, hPS⟩ := hst
  have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hN : 0 < 1 / (γ * Y) := one_div_pos.2 (mul_pos hγ hY)
  obtain ⟨e1, e2, e3, e4⟩ := rowExpColumn_data (H0 := H0) (E := E) (ν := ν) hγ hY p
  obtain ⟨eS, eJ, eq⟩ := rowExpColumn_same e1 e2 e3 e4
  have hIB' : InvBound (branchData' H0 (1 / (γ * Y)) E γ ν p) C₀ := by
    rw [InvBound, e4, e2, eS]
    exact hIB
  have hPS' : PolySize (branchData' H0 (1 / (γ * Y)) E γ ν p) 𝔪 a := by
    rw [PolySize, e2, e1]
    exact hPS
  have hF : ∀ p', Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν p') q
      (rowExpColumn_wt δ ζ b τ r p.2 p'.2 x) x / T p'.2 = F p' := fun p' => by
    obtain ⟨g1, g2, g3, g4⟩ := rowExpColumn_data (H0 := H0) (E := E) (ν := ν) hγ hY p'
    exact congrArg (· / T p'.2) ((rowExpColumn_same g1 g2 g3 g4).2.2 q _ x 1).1
  choose D hD1 hD2 using fun z => rowExpWeight_decay_wt (δ := δ) (b := b) (τ := τ) (ζ := ζ)
    (κ := 3 / 16) hτ hb (by norm_num) hδ (hr x z) hq1 p.2 p.2
  have hw : rowExpColumn_wt δ ζ b τ r p.2 p.2 x = w := rowExpColumn_wt_self δ ζ b τ r p.2 x
  have h := hbc l H0 (1 / (γ * Y)) E γ 𝔪 (150 * q) T' ν U p
    (fun t z => rowExpColumn_wt δ ζ b τ r p.2 t x z) D T x hRS hγ hN h𝔪 hν hp hIB' hPS'
    (by rw [eJ]; exact hJ)
    (fun z => rowExpWeight_rowWt_nonneg b τ hδ (mul_nonneg (hr x z) (Real.exp_pos _).le)) hD1
    (fun z => (hD2 z).trans (le_of_eq (by rw [rowExpColumn_wt]; ring))) hT0 hTd
    (by
      have h1 := eq q w x 1
      change Warm.colY _ q (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x +
        colI _ q (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x ≤ _
      rw [hw, h1.1, h1.2.1]
      exact hYI)
  change (gen γ (fun p' => ((Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν p') q
      (rowExpColumn_wt δ ζ b τ r p.2 p'.2 x) x / T p'.2 : ℝ) : ℂ)) p).re ≤
      -(1 + 150 * q + T' / T p.2) * (Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν p) q
        (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x / T p.2) +
      q * (2 * q - 1) * colI (branchData' H0 (1 / (γ * Y)) E γ ν p) q
        (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x / T p.2 +
      C * (colE (branchData' H0 (1 / (γ * Y)) E γ ν p) q
          (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x (T p.2) +
        colE (branchData' H0 (1 / (γ * Y)) E γ ν p) q
          (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x (T p.2) ^ 2 +
        (1 + Real.log 𝔪) * Real.sqrt ((branchData' H0 (1 / (γ * Y)) E γ ν p).J 0 /
          (1 / (γ * Y)))) ∧
    Real.sqrt (∑ j, ‖noiseCoef γ (fun p' => ((Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν p') q
      (rowExpColumn_wt δ ζ b τ r p.2 p'.2 x) x / T p'.2 : ℝ) : ℂ)) p j‖ ^ 2) ≤
      2 * q * (Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν p) q
        (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x / T p.2) ^ (1 - 1 / (2 * (q : ℝ))) *
        colD (branchData' H0 (1 / (γ * Y)) E γ ν p) q
          (rowExpColumn_wt δ ζ b τ r p.2 p.2 x) x (T p.2) +
      C * Real.sqrt ((branchData' H0 (1 / (γ * Y)) E γ ν p).J 0 / (1 / (γ * Y))) at h
  simp only [hF] at h
  have h1 := eq q w x (T p.2)
  rw [hw, h1.2.1, h1.2.2.1, h1.2.2.2, eJ] at h
  obtain ⟨r1, r2⟩ := rowExpColumn_real (γ := γ)
    (rowExpColumn_smooth (b := b) (τ := τ) hRS hγ hY hν hp hδ hr q hTs hT0.ne' p.2 x)
  refine ⟨_, _, r1, r2, h.1, ?_⟩
  refine le_trans (le_of_eq ?_) h.2
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real]
  exact congrArg (fun u : ℂ => ‖u‖ ^ 2) (r1 j).symm

/-- §14.5, the lengths of (14.1) [wa:caps] at a later time: for `p'` in the branch with `s ≤ s'`,
the row test of (14.11) [wa:high] at `p'` with the ramp `ζ(s')`, the length `ℓ(s')R(s')` and the
same `δ, b, τ` is at most the declining functional started at `p`; and the fourth test
(14.12) [wa:decline] is at most `T(s')` times the functional at exponent two. -/
theorem rowExpColumn_step {p' : (Site l → ℝ) × ℝ} {ζm sF s₀ 𝔟 : ℝ} (hRS : RealSym H0)
    (hγ : 0 < γ) (hY : 0 < Y) (hν : IsBranch' H0 E γ ν U) (hp' : p' ∈ U) (hτ : 0 ≤ τ) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hs : p.2 ≤ p'.2) (hR : 0 < capLen 𝔟 s₀ p'.2) {T : ℝ → ℝ}
    (hT : 0 < T p'.2) (x : Site l) :
    let d' := baseBranch H0 E γ Y ν p'
    let w' : Site l → ℝ := fun z =>
      rowWt δ (zetaRamp ζm sF p'.2) b τ (rDist d' (capLen 𝔟 s₀ p'.2) x z)
    let r := rDist (baseBranch H0 E γ Y ν p) (capLen 𝔟 s₀ p.2)
    ∑ z, w' z ^ 2 * d'.P x z ≤
        rowExpColumn_F H0 E γ Y ν δ (zetaRamp ζm sF p.2) b τ r 1 (fun _ => 1) p.2 x p' ∧
      ∑ z, d'.mass z * w' z ^ 4 * d'.D x z ^ 2 ≤
        T p'.2 * rowExpColumn_F H0 E γ Y ν δ (zetaRamp ζm sF p.2) b τ r 2 T p.2 x p' := by
  intro d' w' r
  have hd : RootState d' := rowExpHigh_rootState hRS hγ hY hν hp'
  obtain ⟨hP0, -, -, -, hc, -, -⟩ := field_markov d' hd
  have hh : d'.h = Real.exp (-(p'.2 - p.2)) * (baseBranch H0 E γ Y ν p).h := by
    change Y ^ 2 * (γ * Real.exp (-p'.2)) / (1 / (γ * Y)) =
      Real.exp (-(p'.2 - p.2)) * (Y ^ 2 * (γ * Real.exp (-p.2)) / (1 / (γ * Y)))
    have e : Real.exp (-p'.2) = Real.exp (-(p'.2 - p.2)) * Real.exp (-p.2) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    ring
  have hζ' : 0 ≤ zetaRamp ζm sF p'.2 :=
    le_min zero_le_one (mul_nonneg hζ (Real.exp_pos _).le)
  have hw0 : ∀ z, 0 ≤ w' z := fun z => rowExpWeight_rowWt_nonneg b τ (mul_nonneg hδ hζ')
    ((rowExpWeight_ker hd hR).r_nonneg x z)
  have hw : ∀ z, w' z ≤ rowExpColumn_wt δ (zetaRamp ζm sF p.2) b τ r p.2 p'.2 x z := fun z =>
    (rowExpWeight_wt_step hτ hb hδ hζ hs hh x z).1
  constructor
  · rw [rowExpColumn_F_row hd]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hw0 z) (hw z) 2) (hP0 x z)
  · rw [rowExpColumn_F_fourth hd, mul_div_cancel₀ _ hT.ne']
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hw0 z) (hw z) 4) (hc z).le) (sq_nonneg _)

end Functional

/-! ### The upper drifts in the frame -/

section Frame

/-- `B₄ ≥ 1`, and `−B₄'/B₄ ≤ 1` (§14.5). -/
private theorem rowExpColumn_B4 {𝔪 : ℝ} (h𝔪 : 0 ≤ 𝔪) (j₀ s : ℝ) :
    1 ≤ rowB4 𝔪 j₀ s ∧ ContDiffAt ℝ 2 (rowB4 𝔪 j₀) s ∧
      ∃ T' : ℝ, HasDerivAt (rowB4 𝔪 j₀) T' s ∧ -1 ≤ T' / rowB4 𝔪 j₀ s := by
  have h0 : 0 ≤ 𝔪 ^ (0.01 : ℝ) * Real.exp (-(s - j₀)) :=
    mul_nonneg (Real.rpow_nonneg h𝔪 _) (Real.exp_pos _).le
  have h1 : 1 ≤ rowB4 𝔪 j₀ s := by
    rw [rowB4]
    linarith
  refine ⟨h1, ?_, -(𝔪 ^ (0.01 : ℝ) * Real.exp (-(s - j₀))), ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_id.sub contDiff_const).neg))).contDiffAt
  · have h2 : HasDerivAt (fun t : ℝ => -(t - j₀)) (-1) s :=
      ((hasDerivAt_id s).sub_const j₀).neg
    refine HasDerivAt.congr_deriv ((h2.exp.const_mul (𝔪 ^ (0.01 : ℝ))).const_add 1) ?_
    ring
  · rw [le_div_iff₀ (by linarith), rowB4]
    linarith

/-- The assembly of the errors of (8.4) [eq-A11-11-429]: `E + E² + L√ε ≤ (A + A² + 1)L²v` for
`E ≤ ALv`, `√ε ≤ v ≤ 1` and `L ≥ 1`. -/
private theorem rowExpColumn_sum {A E L v s : ℝ} (hA : 1 ≤ A) (hL : 1 ≤ L) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hE0 : 0 ≤ E) (hE : E ≤ A * L * v) (hs : s ≤ v) :
    E + E ^ 2 + L * s ≤ (A + A ^ 2 + 1) * L ^ 2 * v := by
  have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL two_ne_zero
  have h1 : A * L * v ≤ A * L ^ 2 * v := by gcongr
  have h2 : E ^ 2 ≤ A ^ 2 * L ^ 2 * v := by
    calc E ^ 2 ≤ (A * L * v) ^ 2 := pow_le_pow_left₀ hE0 hE 2
      _ = A ^ 2 * L ^ 2 * (v * v) := by ring
      _ ≤ A ^ 2 * L ^ 2 * (v * 1) := by gcongr
      _ = _ := by ring
  have h3 : L * s ≤ L ^ 2 * v :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans (mul_le_mul_of_nonneg_right hL2 hv0)
  linarith

/-- §14.5, the drifts and the noise of the two normalized tests in the frame, at a state of a base
branch with the row tests (14.11) [wa:high], (14.12) [wa:decline] at ratio one, `J ≤ K𝔟^{−d/12}`,
`𝔪 ≤ 𝔟^{A_b}` and `2τA_b(C'' + 1) < d/50000`, `C'' = 13a/2 + 3(D_*+4)/2`. With declining lengths
the generator of the row test `X` is at most `−151X + 8`, and from `j₀` on, for `J ≤ C_J`, the
generator of the fourth test `X` divided by `B₄` is at most `−300X + 48`, both up to
`A(1 + log 𝔪)²𝔟^{−(d/36 − d/50000)}`; the standard deviations are at most
`A𝔟^{−(d/72 − d/50000)}`. -/
theorem rowExpColumn_frame (C₀ a CJ DS b τ Ab : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hCJ : 0 ≤ CJ)
    (hDS : 0 ≤ DS) (hb0 : 0 < b) (hb1 : b ≤ 1) (hb : (3 : ℝ) ^ b - 1 ≤ 1 / 4) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 4) (hAb : 1 ≤ Ab)
    (hexp : 2 * τ * Ab * (rowExpColumn_exp a DS + 1) < dExp / 50000) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (𝔪 𝔟 δ ζ R j₀ K₀ : ℝ) (n₀ : ℕ), BranchState' H0 E γ Y a C₀ 𝔪 ν U p →
      let d := baseBranch H0 E γ Y ν p
      d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) → d.β ≤ 1 → 0 < R → 0 ≤ δ * ζ → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      1 ≤ n₀ → DisplLine d R K₀ n₀ 1 → rowExpWeight_C * (δ * ζ) * (K₀ + 2) ≤ 1 / 2 →
      RowLine d 𝔪 l DS R δ ζ b τ j₀ p.2 1 → ∀ x : Site l,
      let e₁ := A * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36 - dExp / 50000))
      let e₂ := A * 𝔟 ^ (-(dExp / 72 - dExp / 50000))
      let F₁ := rowExpColumn_F H0 E γ Y ν δ ζ b τ (rDist d R) 1 (fun _ => 1) p.2 x
      let F₂ := rowExpColumn_F H0 E γ Y ν δ ζ b τ (rDist d R) 2 (rowB4 𝔪 j₀) p.2 x
      (∃ (L : ℝ) (n : Site l → ℝ),
        (∀ j, noiseCoef γ (fun p' => ((F₁ p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
        gen γ (fun p' => ((F₁ p' : ℝ) : ℂ)) p = ((L : ℝ) : ℂ) ∧
        L ≤ -151 * F₁ p + 8 + e₁ ∧ Real.sqrt (∑ j, n j ^ 2) ≤ e₂) ∧
      (j₀ ≤ p.2 → d.J 0 ≤ CJ → rowExpWeight_C * (δ * ζ) * (K₀ + 2) * (2 + CJ) ≤ 1 →
        ∃ (L : ℝ) (n : Site l → ℝ),
          (∀ j, noiseCoef γ (fun p' => ((F₂ p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
          gen γ (fun p' => ((F₂ p' : ℝ) : ℂ)) p = ((L : ℝ) : ℂ) ∧
          L ≤ -300 * F₂ p + 48 + e₁ ∧ Real.sqrt (∑ j, n j ^ 2) ≤ e₂) := by
  obtain ⟨A, hA, herr⟩ := rowExpColumn_errors C₀ a CJ DS b τ Ab hC₀ ha hCJ hDS hb0 hb1 hτ0 hτ1 hAb
    hexp
  obtain ⟨c₁, hc₁, hb₁⟩ := rowExpColumn_base C₀ a 9 1 (Or.inl rfl) hC₀ ha
  obtain ⟨c₂, hc₂, hb₂⟩ := rowExpColumn_base C₀ a 9 2 (Or.inr rfl) hC₀ ha
  have hA0 : 0 < A := by linarith
  have hS : 0 < A + A ^ 2 + 1 := by positivity
  refine ⟨(c₁ + c₂) * (A + A ^ 2 + 1) + (4 * A + c₁ + c₂), by
    have : 0 < (c₁ + c₂) * (A + A ^ 2 + 1) := by positivity
    linarith, ?_⟩
  intro l _ H0 E γ Y ν U p 𝔪 𝔟 δ ζ R j₀ K₀ n₀ hst d hJ hβ1 hR hδ h𝔟 h𝔪𝔟 hn hV hδ1 hrow x
    e₁ e₂ F₁ F₂
  have ⟨hRS, hγ, hY, h𝔪, hν, hp, hIB, hPS⟩ := hst
  have hd : RootState d := rowExpHigh_rootState hRS hγ hY hν hp
  have hdE : 0 < dExp := by norm_num [dExp]
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h3
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h3) (by linarith : 0 ≤ Ab)
    linarith
  have hm := hd.2.1
  have hJ0 := (rowExpColumn_J hd).1
  have hKr := (rowExpWeight_ker hd hR).r_nonneg
  have hc := (field_markov d hd).2.2.2.2.1
  have hP0 := (field_markov d hd).1
  have hJm : d.J 0 ≤ d.m := hJ.trans (mul_le_of_le_one_right hm.le
    (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by linarith)))
  have hL : 1 ≤ 1 + Real.log 𝔪 := by linarith [Real.log_nonneg h𝔪.le]
  set L := 1 + Real.log 𝔪 with hLdef
  set v := 𝔟 ^ (-(dExp / 36 - dExp / 50000)) with hvdef
  set u := 𝔟 ^ (-(dExp / 72 - dExp / 50000)) with hudef
  have hv0 : 0 ≤ v := Real.rpow_nonneg h𝔟.le _
  have hu0 : 0 ≤ u := Real.rpow_nonneg h𝔟.le _
  have hv1 : v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by linarith)
  have hsq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
    refine Real.sqrt_le_iff.2 ⟨Real.rpow_nonneg h𝔟.le _, ?_⟩
    rw [div_le_iff₀ hm, ← Real.rpow_mul_natCast h𝔟.le, mul_comm]
    refine hJ.trans (le_of_eq ?_)
    congr 2
    push_cast
    ring
  have hsv : Real.sqrt (d.J 0 / d.m) ≤ v :=
    hsq.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith))
  have hsu : Real.sqrt (d.J 0 / d.m) ≤ u :=
    hsq.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith))
  obtain ⟨⟨g1, g2⟩, g3⟩ := herr l d 𝔪 𝔟 δ ζ R hd h𝔪 hIB hPS hJ hβ1 hR hδ h𝔟 h𝔪𝔟 hrow.1 x
  have hW := hrow.2.1
  -- the final comparison of the constants
  have fin₁ : ∀ c, 0 < c → c ≤ c₁ + c₂ → ∀ e, 0 ≤ e → e ≤ A * L * v →
      c * (e + e ^ 2 + L * Real.sqrt (d.J 0 / d.m)) ≤ e₁ := fun c hc0 hcc e he0 he => by
    have h1 := rowExpColumn_sum hA hL hv0 hv1 he0 he hsv
    have h2 : 0 ≤ (A + A ^ 2 + 1) * L ^ 2 * v := by positivity
    calc _ ≤ c * ((A + A ^ 2 + 1) * L ^ 2 * v) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ ≤ (c₁ + c₂) * ((A + A ^ 2 + 1) * L ^ 2 * v) := mul_le_mul_of_nonneg_right hcc h2
      _ = (c₁ + c₂) * (A + A ^ 2 + 1) * (L ^ 2 * v) := by ring
      _ ≤ ((c₁ + c₂) * (A + A ^ 2 + 1) + (4 * A + c₁ + c₂)) * (L ^ 2 * v) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = e₁ := (mul_assoc _ _ _).symm
  have fin₂ : ∀ c, 0 < c → c ≤ c₁ + c₂ → ∀ X e k : ℝ, 0 ≤ X → X ≤ 1 → 0 ≤ e → e ≤ A * u →
      0 ≤ k → k ≤ 4 → k * X * e + c * Real.sqrt (d.J 0 / d.m) ≤ e₂ :=
    fun c hc0 hcc X e k hX0 hX1 he0 he hk0 hk => by
    have h1 : k * X * e ≤ 4 * (A * u) := by
      calc _ ≤ 4 * 1 * (A * u) := mul_le_mul (mul_le_mul hk hX1 hX0 (by norm_num)) he he0
            (by norm_num)
        _ = _ := by ring
    have h2 : c * Real.sqrt (d.J 0 / d.m) ≤ (c₁ + c₂) * u :=
      mul_le_mul hcc hsu (Real.sqrt_nonneg _) (by linarith)
    calc _ ≤ (4 * A + c₁ + c₂) * u := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have : 0 < (c₁ + c₂) * (A + A ^ 2 + 1) := by positivity
          linarith) hu0
  constructor
  · have hI := rowExpWeight_colI_row hd hR hb0 hb1 hb hτ0.le hτ1 hδ hW hn hV hδ1 x
    have hYv := rowExpWeight_colY_row hd (fun z => rowWt δ ζ b τ (rDist d R x z)) x
    have hY1 : Warm.colY d 1 (fun z => rowWt δ ζ b τ (rDist d R x z)) x ≤ 1 := by
      rw [hYv]
      exact hW x
    have hF : F₁ p = Warm.colY d 1 (fun z => rowWt δ ζ b τ (rDist d R x z)) x := by
      change Warm.colY d 1 (rowExpColumn_wt δ ζ b τ (rDist d R) p.2 p.2 x) x / 1 = _
      rw [rowExpColumn_wt_self, div_one]
    have hF0 : 0 ≤ F₁ p := by
      rw [hF, hYv]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hP0 x z)
    obtain ⟨Lr, n, k1, k2, k3, k4⟩ := hb₁ l H0 E γ Y ν U p 𝔪 δ ζ b τ 0 (rDist d R) (fun _ => 1) x
      hst hJm hb0.le hτ0.le hδ hKr contDiffAt_const one_pos (hasDerivAt_const _ _) (by linarith)
    refine ⟨Lr, n, k1, k2, k3.trans ?_, k4.trans ?_⟩
    · have h1 := fin₁ c₁ hc₁ (by linarith) _ (rowExpColumn_E_nonneg hc 1
        (fun z => rowWt δ ζ b τ (rDist d R x z)) x zero_le_one) g1
      have h2 : ((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1) *
          colI d 1 (fun z => rowWt δ ζ b τ (rDist d R x z)) x / 1 ≤ 8 := by
        norm_num
        exact hI
      have h3 : -(1 + 150 * ((1 : ℕ) : ℝ) + 0 / 1) * F₁ p = -151 * F₁ p := by
        push_cast
        ring
      exact add_le_add (add_le_add h3.le h2) h1
    · refine fin₂ c₁ hc₁ (by linarith) _ _ _ (Real.rpow_nonneg hF0 _)
        (Real.rpow_le_one hF0 (hF.le.trans hY1) (by norm_num))
        (rowExpColumn_D_nonneg hc 1 _ x zero_le_one) g2 (by norm_num) (by norm_num)
  · intro hj hJC hδ2
    obtain ⟨hT1, hTs, T', hTd, hT'⟩ := rowExpColumn_B4 (by linarith : 0 ≤ 𝔪) j₀ p.2
    have hT0 : 0 < rowB4 𝔪 j₀ p.2 := by linarith
    have hF4 : ∀ x, ∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤
        rowB4 𝔪 j₀ p.2 := fun x => (hrow.2.2 hj x).trans (le_of_eq (one_mul _))
    have hI := rowExpWeight_colI_fourth hd hR hb0 hb1 hb hτ0.le hτ1 hδ hW hn hV hT1 hF4 hJC hδ2 x
    have hYv := rowExpWeight_colY_fourth hd (fun z => rowWt δ ζ b τ (rDist d R x z)) x
    have hY1 : Warm.colY d 2 (fun z => rowWt δ ζ b τ (rDist d R x z)) x ≤ rowB4 𝔪 j₀ p.2 := by
      rw [hYv]
      exact hF4 x
    have hF : F₂ p = Warm.colY d 2 (fun z => rowWt δ ζ b τ (rDist d R x z)) x /
        rowB4 𝔪 j₀ p.2 := by
      change Warm.colY d 2 (rowExpColumn_wt δ ζ b τ (rDist d R) p.2 p.2 x) x / _ = _
      rw [rowExpColumn_wt_self]
    have hF0 : 0 ≤ F₂ p := by
      rw [hF, hYv]
      exact div_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hc z).le
        (pow_nonneg (rowExpWeight_rowWt_nonneg b τ hδ (hKr x z)) _)) (sq_nonneg _)) hT0.le
    have hF1 : F₂ p ≤ 1 := by
      rw [hF]
      exact (div_le_one hT0).2 hY1
    obtain ⟨g4, g5⟩ := g3 _ hT1 hJC
    obtain ⟨Lr, n, k1, k2, k3, k4⟩ := hb₂ l H0 E γ Y ν U p 𝔪 δ ζ b τ T' (rDist d R) (rowB4 𝔪 j₀) x
      hst hJm hb0.le hτ0.le hδ hKr hTs hT0 hTd (by linarith)
    refine ⟨Lr, n, k1, k2, k3.trans ?_, k4.trans ?_⟩
    · have h1 := fin₁ c₂ hc₂ (by linarith) _ (rowExpColumn_E_nonneg hc 2
        (fun z => rowWt δ ζ b τ (rDist d R x z)) x hT0.le) g4
      have h2 : ((2 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ) - 1) *
          colI d 2 (fun z => rowWt δ ζ b τ (rDist d R x z)) x / rowB4 𝔪 j₀ p.2 ≤ 48 := by
        rw [div_le_iff₀ hT0]
        push_cast
        linarith
      have h3 : -(1 + 150 * ((2 : ℕ) : ℝ) + T' / rowB4 𝔪 j₀ p.2) * F₂ p ≤ -300 * F₂ p := by
        refine mul_le_mul_of_nonneg_right ?_ hF0
        push_cast
        linarith
      exact add_le_add (add_le_add h3 h2) h1
    · refine fin₂ c₂ hc₂ (by linarith) _ _ _ (Real.rpow_nonneg hF0 _)
        (Real.rpow_le_one hF0 hF1 (by norm_num))
        (rowExpColumn_D_nonneg hc 2 _ x hT0.le) g5 (by norm_num) (by norm_num)

/-- Powers of `log 𝔪` are absorbed by a power of `𝔟` when `𝔪 ≤ 𝔟^{A_b}`:
`A(1 + log 𝔪)² ≤ 𝔟^κ` for large `𝔪`. -/
theorem rowExpColumn_log (A Ab κ : ℝ) (hAb : 0 < Ab) (hκ : 0 < κ) : ∃ 𝔪₁ : ℝ, 1 < 𝔪₁ ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → A * (1 + Real.log 𝔪) ^ 2 ≤ 𝔟 ^ κ := by
  have hκA : 0 < κ / Ab := div_pos hκ hAb
  have hlim : Filter.Tendsto (fun x : ℝ => |A| * (1 + Real.log x) ^ 2 / x ^ (κ / Ab))
      Filter.atTop (nhds 0) := by
    have h1 : (fun x : ℝ => 1 + Real.log x) =o[Filter.atTop] fun x => x ^ (κ / Ab / 2) :=
      ((Asymptotics.isLittleO_const_left.2 (Or.inr (Filter.tendsto_abs_atTop_atTop.comp
        (tendsto_rpow_atTop (by positivity))))).add (isLittleO_log_rpow_atTop (by positivity)))
    have h2 := ((h1.pow (by norm_num : 0 < 2)).const_mul_left |A|).tendsto_div_nhds_zero
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_mul_natCast hx.le]
    congr 2
    push_cast
    ring
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max M 2, lt_max_of_lt_right one_lt_two, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 => ?_⟩
  have h𝔪2 : 2 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h1 := hM 𝔪 ((le_max_left _ _).trans h𝔪)
  rw [div_lt_one (Real.rpow_pos_of_pos h𝔪0 _)] at h1
  have h2 : 𝔪 ^ (κ / Ab) ≤ 𝔟 ^ κ := by
    calc _ ≤ (𝔟 ^ Ab) ^ (κ / Ab) := Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 hκA.le
      _ = 𝔟 ^ κ := by rw [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb.ne']
  exact ((mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _)).trans h1.le).trans h2

/-- §14.5, the drifts and the noise of the two normalized tests for large `𝔪`: under the hypotheses
of the frame the generator of the row test `X` of (14.11) [wa:high] is at most
`−151X + 8 + 𝔟^{−d/40}`, from `j₀` on the generator of the fourth test `X` of (14.12) [wa:decline]
divided by `B₄` is at most `−300X + 48 + 𝔟^{−d/40}`, and both standard deviations are at most
`𝔟^{−d/80}`. -/
theorem rowExpColumn_const (C₀ a CJ DS b τ Ab : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hCJ : 0 ≤ CJ)
    (hDS : 0 ≤ DS) (hb0 : 0 < b) (hb1 : b ≤ 1) (hb : (3 : ℝ) ^ b - 1 ≤ 1 / 4) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 4) (hAb : 1 ≤ Ab)
    (hexp : 2 * τ * Ab * (rowExpColumn_exp a DS + 1) < dExp / 50000) :
    ∃ 𝔪₁ : ℝ, 1 < 𝔪₁ ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (𝔪 𝔟 δ ζ R j₀ K₀ : ℝ) (n₀ : ℕ), 𝔪₁ ≤ 𝔪 → BranchState' H0 E γ Y a C₀ 𝔪 ν U p →
      let d := baseBranch H0 E γ Y ν p
      d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) → d.β ≤ 1 → 0 < R → 0 ≤ δ * ζ → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      1 ≤ n₀ → DisplLine d R K₀ n₀ 1 → rowExpWeight_C * (δ * ζ) * (K₀ + 2) ≤ 1 / 2 →
      RowLine d 𝔪 l DS R δ ζ b τ j₀ p.2 1 → ∀ x : Site l,
      let F₁ := rowExpColumn_F H0 E γ Y ν δ ζ b τ (rDist d R) 1 (fun _ => 1) p.2 x
      let F₂ := rowExpColumn_F H0 E γ Y ν δ ζ b τ (rDist d R) 2 (rowB4 𝔪 j₀) p.2 x
      (∃ (L : ℝ) (n : Site l → ℝ),
        (∀ j, noiseCoef γ (fun p' => ((F₁ p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
        gen γ (fun p' => ((F₁ p' : ℝ) : ℂ)) p = ((L : ℝ) : ℂ) ∧
        L ≤ -151 * F₁ p + 8 + 𝔟 ^ (-(dExp / 40)) ∧
        Real.sqrt (∑ j, n j ^ 2) ≤ 𝔟 ^ (-(dExp / 80))) ∧
      (j₀ ≤ p.2 → d.J 0 ≤ CJ → rowExpWeight_C * (δ * ζ) * (K₀ + 2) * (2 + CJ) ≤ 1 →
        ∃ (L : ℝ) (n : Site l → ℝ),
          (∀ j, noiseCoef γ (fun p' => ((F₂ p' : ℝ) : ℂ)) p j = ((n j : ℝ) : ℂ)) ∧
          gen γ (fun p' => ((F₂ p' : ℝ) : ℂ)) p = ((L : ℝ) : ℂ) ∧
          L ≤ -300 * F₂ p + 48 + 𝔟 ^ (-(dExp / 40)) ∧
          Real.sqrt (∑ j, n j ^ 2) ≤ 𝔟 ^ (-(dExp / 80))) := by
  obtain ⟨A, hA, hF⟩ := rowExpColumn_frame C₀ a CJ DS b τ Ab hC₀ ha hCJ hDS hb0 hb1 hb hτ0 hτ1 hAb
    hexp
  obtain ⟨𝔪₁, h𝔪₁, hlog⟩ := rowExpColumn_log A Ab (dExp / 1000) (by linarith) (by norm_num [dExp])
  refine ⟨𝔪₁, h𝔪₁, ?_⟩
  intro l _ H0 E γ Y ν U p 𝔪 𝔟 δ ζ R j₀ K₀ n₀ h𝔪 hst d hJ hβ1 hR hδ h𝔟 h𝔪𝔟 hn hV hδ1 hrow x F₁ F₂
  have hdE : 0 < dExp := by norm_num [dExp]
  have h𝔪1 : 1 < 𝔪 := hst.2.2.2.1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h3
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h3) (by linarith : 0 ≤ Ab)
    linarith
  have h1 := hlog 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟
  have hL : 1 ≤ (1 + Real.log 𝔪) ^ 2 := one_le_pow₀ (by linarith [Real.log_nonneg h𝔪1.le])
  have h2 : A ≤ 𝔟 ^ (dExp / 1000) :=
    (le_mul_of_one_le_right (by linarith) hL).trans h1
  have a1 : A * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36 - dExp / 50000)) ≤
      𝔟 ^ (-(dExp / 40)) := by
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h𝔟.le _)).trans ?_
    rw [← Real.rpow_add h𝔟]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)
  have a2 : A * 𝔟 ^ (-(dExp / 72 - dExp / 50000)) ≤ 𝔟 ^ (-(dExp / 80)) := by
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h𝔟.le _)).trans ?_
    rw [← Real.rpow_add h𝔟]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)
  obtain ⟨⟨L₁, n₁, b1, b2, b3, b4⟩, h4⟩ := hF l H0 E γ Y ν U p 𝔪 𝔟 δ ζ R j₀ K₀ n₀ hst hJ hβ1 hR hδ
    h𝔟 h𝔪𝔟 hn hV hδ1 hrow x
  refine ⟨⟨L₁, n₁, b1, b2, b3.trans (add_le_add_right a1 _), b4.trans a2⟩, fun hj hJC hδ2 => ?_⟩
  obtain ⟨L₂, n₂, c1, c2, c3, c4⟩ := h4 hj hJC hδ2
  exact ⟨L₂, n₂, c1, c2, c3.trans (add_le_add_right a1 _), c4.trans a2⟩

end Frame

end Anderson2D.Stage
