module

public import Anderson2D.WarmEnd.Defs
public import Anderson2D.Unif.DynGenF
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# The rates of one direction

(26.6) [low:B:6] at one state.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists Anderson2D.Return
open Anderson2D.Stage Anderson2D.Regrade

noncomputable section

namespace Anderson2D.RLists

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### The state -/

/-- At a positive solution `C` is symmetric and `Im C = C*C`. -/
private theorem rates_ward (d : RespData l) (hd : SrcRoot d) (hdet : IsUnit d.C.det) :
    d.Cᵀ = d.C ∧ d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
  obtain ⟨-, -, -, -, hL, hC⟩ := hd
  set A : Matrix (Site l) (Site l) ℂ :=
    (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) with hA
  have hAC : A * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hdet
  have hAT : Aᵀ = A := by
    rw [hA, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hAH : Aᴴ - A = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    have hs : realL d b a = realL d a b := hL.apply a b
    by_cases h : a = b
    · subst h
      simp [hA]
      ring
    · simp [hA, h, hs]
  have hsym : d.Cᵀ = d.C := by
    have h1 : d.Cᵀ * A = 1 := by
      rw [← transpose_one, ← hAC, transpose_mul, hAT]
    calc d.Cᵀ = d.Cᵀ * (A * d.C) := by rw [hAC, Matrix.mul_one]
      _ = d.C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨hsym, ?_⟩
  have h1 : d.Cᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, hAC, conjTranspose_one]
  have h2 : d.Cᴴ * (Aᴴ - A) * d.C = d.C - d.Cᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, hAC, Matrix.mul_one]
  rw [← h2, hAH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The gap `‖Q‖ ≤ 1/2` gives `‖(1 − Q)⁻¹‖ ≤ 2`. -/
private theorem rates_gap {Q : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q (1 / 2)) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ 2 := by
  have key : ∀ v : Site l → ℂ, ∑ a, ‖v a‖ ^ 2 ≤ 2 ^ 2 * ∑ a, ‖((1 - Q) *ᵥ v) a‖ ^ 2 := by
    intro v
    set x : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 v with hx
    set y : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 ((1 - Q) *ᵥ v) with hy
    set z : EuclideanSpace ℂ (Site l) := WithLp.toLp 2 (Q *ᵥ v) with hz
    have hxe : ‖x‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    have hye : ‖y‖ ^ 2 = ∑ a, ‖((1 - Q) *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq y
    have hze : ‖z‖ ^ 2 = ∑ a, ‖(Q *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq z
    have hsum : x = y + z := by
      rw [hx, hy, hz, ← WithLp.toLp_add, sub_mulVec, one_mulVec, sub_add_cancel]
    have h1 : ‖z‖ ≤ 1 / 2 * ‖x‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hxe, hze]
      exact hQ v
    have h2 : ‖x‖ ≤ 2 * ‖y‖ := by
      have := norm_add_le y z
      rw [← hsum] at this
      linarith
    rw [← hxe, ← hye, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hdet : IsUnit (1 - Q).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := key v
    simp only [hv, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero] at h1
    refine hv0 (funext fun a => ?_)
    have h2 : ‖v a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖v b‖).1
        (le_antisymm h1 (Finset.sum_nonneg fun b _ => sq_nonneg _)) a (Finset.mem_univ a)
    simpa using h2
  refine ⟨hdet, fun b => ?_⟩
  have h1 := key ((1 - Q)⁻¹ *ᵥ b)
  rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1

/-- The covariance of the noise (5.12) on complex tests:
`Σ_j |Σ_x ξ_j(x) a_x|² ≤ 4 Σ_x |a_x|²/(Kc_x)`. -/
private theorem rates_noise (d : RespData l) (hd : SrcRoot d) (hdet : IsUnit d.C.det)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 2)) (a : Site l → ℂ) :
    ∑ j, ‖∑ x, d.ξ j x * a x‖ ^ 2 ≤ 4 * ∑ x, ‖a x‖ ^ 2 / (d.m * d.mass x) := by
  have hsym := (rates_ward d hd hdet).1
  obtain ⟨hm, hβ, hy, -, -, -⟩ := hd
  obtain ⟨hu, hT⟩ := rates_gap hQ
  set T := (1 - analyticQ d.G d.β)⁻¹ with hTdef
  have hy0 : ∀ x, (d.y x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hy x).ne'
  have hsβ : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
  have hGs : ∀ x z, d.G x z = d.G z x := fun x z => by
    have h := congrFun (congrFun hsym z) x
    simp only [transpose_apply, RespData.C, of_apply] at h
    have h0 : (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y z) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne')
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'))
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy z)).ne')
    refine mul_left_cancel₀ h0 ?_
    linear_combination h
  have hTs : Tᵀ = T := by
    have hQs : (analyticQ d.G d.β)ᵀ = analyticQ d.G d.β := by
      ext x z
      simp only [transpose_apply, analyticQ, of_apply, hGs z x]
    rw [hTdef, transpose_nonsing_inv, transpose_sub, transpose_one, hQs]
  set Y : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ) with hY
  set Yi : Matrix (Site l) (Site l) ℂ := diagonal fun a => (d.y a : ℂ)⁻¹ with hYi
  have hYY : Y * Yi = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hy0 a)
  have hYY' : Yi * Y = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hy0 a)
  have hQd : 1 - d.Qd = Yi * (1 - analyticQ d.G d.β) * Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hYY']
    congr 1
    ext a b
    rw [hY, hYi, mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, analyticQ, of_apply]
    push_cast
    ring
  have hr : (1 - d.Qd) * (Yi * T * Y) = 1 := by
    calc (1 - d.Qd) * (Yi * T * Y) =
        Yi * ((1 - analyticQ d.G d.β) * (Y * Yi) * T) * Y := by
          rw [hQd]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYY, Matrix.mul_one, hTdef, mul_nonsing_inv _ hu, Matrix.mul_one, hYY']
  have hS : d.S = Yi * T * Y := Matrix.inv_eq_right_inv hr
  have hsw : ∀ x, Real.sqrt (d.m * d.mass x) = Real.sqrt d.β * d.y x := fun x => by
    have : d.m * d.mass x = d.β * d.y x ^ 2 := by
      rw [RespData.mass, RespData.h]; field_simp
    rw [this, Real.sqrt_mul hβ.le, Real.sqrt_sq (hy x).le]
  set b : Site l → ℂ := fun x => a x / ((Real.sqrt d.β : ℂ) * (d.y x : ℂ)) with hb
  have hξ : ∀ j x, d.ξ j x = d.S x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) :=
    fun j x => by
    rw [RespData.ξ, mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [RespData.Zdir]
    · intro c _ hc
      simp [RespData.Zdir, hc]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hrow : ∀ j, ∑ x, d.ξ j x * a x = (T *ᵥ b) j := fun j => by
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hTx : T j x = T x j := congrFun (congrFun hTs x) j
    rw [hξ, hS, hY, hYi, mul_diagonal, diagonal_mul, hsw, hTx, hb]
    push_cast
    have := hy0 j
    have := hy0 x
    field_simp
  simp only [hrow]
  refine (hT b).trans_eq ?_
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : d.m * d.mass x = Real.sqrt (d.m * d.mass x) ^ 2 :=
    (Real.sq_sqrt (mul_nonneg hm.le (mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)))).symm
  rw [h1, hsw, hb, norm_div, div_pow, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (hy x).le]

/-! ### Sums -/

/-- Cauchy–Schwarz for the bilinear pairing of counting vectors. -/
private theorem rates_pair (u w : Site l → ℂ) :
    ‖∑ x, u x * w x‖ ^ 2 ≤ (∑ x, ‖u x‖ ^ 2) * ∑ x, ‖w x‖ ^ 2 := by
  have h1 : ‖∑ x, u x * w x‖ ≤ ∑ x, ‖u x‖ * ‖w x‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The derivative of `F_v` along `b` is `4 Re ⟨u, b⟩` with the dual vector `u = |z|²z/c`. -/
private theorem rates_dirDF (d : RespData l) (z b : Site l → ℂ) :
    dirDF d z b = 4 * (∑ x, star (((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * z x) * b x).re := by
  rw [dirDF, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : star (((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * z x) * b x =
      ((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * (star (z x) * b x) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h, Complex.re_ofReal_mul]
  ring

/-! ### The four rates -/

/-- (26.6) [low:B:6]: the four rates at a state of the terminal interval. -/
theorem dir_rates (Cst : ℝ) (hC : 1 ≤ Cst) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (𝔪 𝔟 : ℝ) (v : Site l → ℝ), Real.exp 1 ≤ 𝔪 →
    EndState d Cst 𝔪 𝔟 →
    let ξ := realVec v
    let Λ := Real.log 𝔪
    |rateA d ξ| ≤ C * Λ ^ 2 / Real.sqrt d.m * Rq d ξ ∧ brA d ξ ≤ C / d.m * Fq d ξ ∧
      rateF d ξ ≤ -Fq d ξ + C * Real.sqrt (Fq d ξ) * Rq d ξ +
        C * Λ ^ 2 / Real.sqrt d.m * Fq d ξ ^ (3 / 4 : ℝ) * Real.sqrt (Rq d ξ) ∧
      brF d ξ ≤ C / d.m * Fq d ξ ^ 2 := by
  have hC0 : 0 ≤ Cst := zero_le_one.trans hC
  have hC2 : Cst ≤ Cst ^ 2 := by nlinarith
  have h1C : (1 : ℝ) ≤ Cst ^ 2 := hC.trans hC2
  refine ⟨64 * Cst ^ 2, by linarith, ?_⟩
  intro l _ d 𝔪 𝔟 v h𝔪 hE ξ Λ
  obtain ⟨hd, -, hQ, hJ, hMix, hV, -, -, hdet, -⟩ := hE
  have hm : 0 < d.m := hd.1
  have hβ : 0 < d.β := hd.2.1
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hmass : ∀ x, 0 < d.mass x := fun x => mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)
  obtain ⟨hsym, hskew⟩ := rates_ward d hd hdet
  have hCs : ∀ x y, d.C x y = d.C y x := fun x y => congrFun (congrFun hsym y) x
  set z := dirZ d ξ with hz
  set A := Rq d ξ with hA
  set F := Fq d ξ with hF
  have hAz : A = ∑ x, ‖z x‖ ^ 2 := rfl
  have hFz : F = ∑ x, ‖z x‖ ^ 4 / d.mass x := rfl
  have hA0 : 0 ≤ A := hAz ▸ Finset.sum_nonneg fun x _ => sq_nonneg _
  have hF0 : 0 ≤ F := hFz ▸ Finset.sum_nonneg fun x _ =>
    div_nonneg (pow_nonneg (norm_nonneg _) _) (hmass x).le
  set t := Λ ^ 2 / Real.sqrt d.m with ht
  have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hCt : 64 * Cst ^ 2 * Λ ^ 2 / Real.sqrt d.m = 64 * Cst ^ 2 * t := by rw [ht]; ring
  have hVz : ∑ x, ‖(d.Vc *ᵥ z) x‖ ^ 2 ≤ t ^ 2 * A := hV z
  -- the dual vector
  set u : Site l → ℂ := fun x => ((‖z x‖ ^ 2 / d.mass x : ℝ) : ℂ) * z x with hu
  set W := wNorm (4 / 3) d.mass (star u) with hW
  have hun : ∀ x, ‖(star u) x‖ = ‖z x‖ ^ 3 / d.mass x := fun x => by
    rw [Pi.star_apply, norm_star, hu]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hmass x).le)]
    ring
  have hW0 : 0 ≤ W := Unif.dynGenF_wNorm43_nonneg _ hmass _
  have hW4 : W ^ 4 = F ^ 3 := by
    rw [hW, Unif.dynGenF_wNorm43_pow _ hmass, hFz]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc := hmass x
    have h3 : (‖z x‖ ^ 3) ^ (4 / 3 : ℝ) = ‖z x‖ ^ 4 := by
      rw [← Real.rpow_natCast ‖z x‖ 3, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have h4 : d.mass x ^ (4 / 3 : ℝ) = d.mass x ^ (1 / 3 : ℝ) * d.mass x := by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add_one hc.ne']
    have h5 : d.mass x ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [hun, Real.div_rpow (pow_nonneg (norm_nonneg _) _) hc.le, h3, h4]
    field_simp
  have hWF : W = F ^ (3 / 4 : ℝ) := by
    refine (pow_left_inj₀ hW0 (Real.rpow_nonneg hF0 _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hW4, ← Real.rpow_natCast (F ^ (3 / 4 : ℝ)), ← Real.rpow_mul hF0,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set w : Site l → ℂ := d.C *ᵥ star u with hw
  have hw2 : ∑ x, ‖w x‖ ^ 2 ≤ Cst * W ^ 2 := Unif.dynGenF_opSq hskew d.mass hmass hMix (star u)
  have hw4 : ∑ x, ‖w x‖ ^ 4 / d.mass x ≤ Cst ^ 4 * F ^ 3 := by
    have h1 : ∑ x, ‖w x‖ ^ 4 / d.mass x = wNorm 4 d.mass w ^ 4 := by
      rw [Unif.dynGenF_wNorm4_pow _ hmass]
      exact Finset.sum_congr rfl fun x _ => by rw [div_eq_inv_mul]
    rw [h1, ← hW4, ← mul_pow]
    exact pow_le_pow_left₀ (Unif.dynGenF_wNorm4_nonneg _ hmass _) (hMix (star u)) 4
  have hpair : ∀ b : Site l → ℂ, ∑ x, star (u x) * (d.C *ᵥ b) x = ∑ x, w x * b x := fun b => by
    change star u ⬝ᵥ (d.C *ᵥ b) = w ⬝ᵥ b
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
  have hDF : ∀ b : Site l → ℂ, dirDF d z b = 4 * (∑ x, star (u x) * b x).re :=
    fun b => rates_dirDF d z b
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the drift of `A_v`
    have h1 : |rateA d ξ| ≤ t * A := by
      have h2 : |rateA d ξ| ≤ ‖∑ x, z x * (d.Vc *ᵥ z) x‖ := Complex.abs_im_le_norm _
      refine h2.trans (le_of_sq_le_sq ?_ (mul_nonneg ht0 hA0))
      refine (rates_pair z (d.Vc *ᵥ z)).trans ?_
      rw [← hAz]
      exact (mul_le_mul_of_nonneg_left hVz hA0).trans_eq (by ring)
    rw [hCt]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hA0)
    exact le_mul_of_one_le_left ht0 (by linarith)
  · -- the bracket of `A_v`
    have h1 : brA d ξ ≤ ∑ j, ‖∑ x, d.ξ j x * (z x * z x)‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have e : dirZ d ξ ⬝ᵥ (diagonal (d.ξ j) *ᵥ dirZ d ξ) = ∑ x, d.ξ j x * (z x * z x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mulVec_diagonal, ← hz]
        ring
      rw [e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have h2 : ∑ x, ‖z x * z x‖ ^ 2 / (d.m * d.mass x) = F / d.m := by
      rw [hFz, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, div_div, mul_comm (d.mass x)]
      ring
    have h3 := h1.trans (rates_noise d hd hdet hQ fun x => z x * z x)
    rw [h2] at h3
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hF0 hm.le)
  · -- the drift of `F_v`
    have hins : dirDF d z ((d.C * d.Vc) *ᵥ z) ≤ 4 * Cst * t * W * Real.sqrt A := by
      have h1 : dirDF d z ((d.C * d.Vc) *ᵥ z) = 4 * (∑ x, w x * (d.Vc *ᵥ z) x).re := by
        rw [hDF, ← mulVec_mulVec, hpair]
      have h2 : ‖∑ x, w x * (d.Vc *ᵥ z) x‖ ≤ Cst * t * W * Real.sqrt A := by
        refine le_of_sq_le_sq ?_
          (mul_nonneg (mul_nonneg (mul_nonneg hC0 ht0) hW0) (Real.sqrt_nonneg _))
        refine (rates_pair w (d.Vc *ᵥ z)).trans ?_
        refine (mul_le_mul hw2 hVz (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg hC0 (sq_nonneg _))).trans ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA0]
        calc Cst * W ^ 2 * (t ^ 2 * A) ≤ Cst ^ 2 * W ^ 2 * (t ^ 2 * A) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _))
                (mul_nonneg (sq_nonneg _) hA0)
          _ = Cst ^ 2 * t ^ 2 * W ^ 2 * A := by ring
      rw [h1]
      have h3 := (Complex.re_le_norm _).trans h2
      linarith
    have hsec : ∑ x, (2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
        ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2) / d.mass x ≤
        24 * Cst * Real.sqrt F * A := by
      have hN : ∀ x, ∑ j, ‖dirN d ξ j x‖ ^ 2 ≤
          4 * d.mass x * ∑ y, d.D x y * ‖z y‖ ^ 2 := fun x => by
        have e : ∀ j, ‖dirN d ξ j x‖ = ‖∑ y, d.ξ j y * (d.C x y * z y)‖ := fun j => by
          have h1 : dirN d ξ j x = -∑ y, d.ξ j y * (d.C x y * z y) := by
            rw [dirN, Pi.neg_apply, mulVec, dotProduct]
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_diagonal, ← hz]
            ring
          rw [h1, norm_neg]
        simp only [e]
        refine (rates_noise d hd hdet hQ fun y => d.C x y * z y).trans_eq ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hcx := (hmass x).ne'
        have hcy := (hmass y).ne'
        have hm0 := hm.ne'
        rw [RespData.D, norm_mul]
        field_simp
      have hterm : ∀ x, (2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
          ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2) / d.mass x ≤
          24 * ∑ y, ‖z y‖ ^ 2 * (‖z x‖ ^ 2 * d.D x y) := fun x => by
        have h1 : ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2 ≤
            4 * ‖z x‖ ^ 2 * ∑ j, ‖dirN d ξ j x‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have h2 : |(star (z x) * dirN d ξ j x).re| ≤ ‖z x‖ * ‖dirN d ξ j x‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          rw [mul_pow, ← sq_abs (star (z x) * dirN d ξ j x).re]
          calc (2 : ℝ) ^ 2 * |(star (z x) * dirN d ξ j x).re| ^ 2 ≤
                2 ^ 2 * (‖z x‖ * ‖dirN d ξ j x‖) ^ 2 := by gcongr
            _ = 4 * ‖z x‖ ^ 2 * ‖dirN d ξ j x‖ ^ 2 := by ring
        have h3 : 2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
            ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2 ≤
            6 * ‖z x‖ ^ 2 * (4 * d.mass x * ∑ y, d.D x y * ‖z y‖ ^ 2) := by
          have h4 := mul_le_mul_of_nonneg_left (hN x)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg ‖z x‖))
          linarith
        rw [div_le_iff₀ (hmass x)]
        refine h3.trans_eq ?_
        have h5 : ∑ y, ‖z y‖ ^ 2 * (‖z x‖ ^ 2 * d.D x y) =
            ‖z x‖ ^ 2 * ∑ y, d.D x y * ‖z y‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [h5]
        ring
      have hD : ∀ x y, d.D x y = d.D y x := fun x y => by
        rw [RespData.D, RespData.D, hCs x y]
        ring
      have hD0 : ∀ x y, 0 ≤ d.D x y := fun x y => by
        rw [RespData.D]
        exact div_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg hm.le (hmass x).le) (hmass y).le)
      have hJy : ∀ y, ∑ x, d.mass x * d.D x y ^ 2 ≤ Cst := fun y => by
        refine le_trans ?_ hJ
        have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
          (Set.finite_range _).bddAbove y
        refine (le_of_eq ?_).trans h
        exact Finset.sum_congr rfl fun x _ => by rw [mul_zero, pow_zero, mul_one, hD x y]
      have hcol : ∀ y, ∑ x, ‖z x‖ ^ 2 * d.D x y ≤ Cst * Real.sqrt F := fun y => by
        refine le_of_sq_le_sq ?_ (mul_nonneg hC0 (Real.sqrt_nonneg _))
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun x => ‖z x‖ ^ 2 / Real.sqrt (d.mass x))
          (fun x => Real.sqrt (d.mass x) * d.D x y)
        have e1 : ∀ x, ‖z x‖ ^ 2 / Real.sqrt (d.mass x) * (Real.sqrt (d.mass x) * d.D x y) =
            ‖z x‖ ^ 2 * d.D x y := fun x => by
          have : Real.sqrt (d.mass x) ≠ 0 := (Real.sqrt_pos.2 (hmass x)).ne'
          field_simp
        have e2 : ∀ x, (‖z x‖ ^ 2 / Real.sqrt (d.mass x)) ^ 2 = ‖z x‖ ^ 4 / d.mass x :=
          fun x => by
          rw [div_pow, Real.sq_sqrt (hmass x).le]
          ring
        have e3 : ∀ x, (Real.sqrt (d.mass x) * d.D x y) ^ 2 = d.mass x * d.D x y ^ 2 :=
          fun x => by rw [mul_pow, Real.sq_sqrt (hmass x).le]
        simp only [e1, e2, e3, ← hFz] at h1
        refine h1.trans ?_
        rw [mul_pow, Real.sq_sqrt hF0]
        calc F * ∑ x, d.mass x * d.D x y ^ 2 ≤ F * Cst := mul_le_mul_of_nonneg_left (hJy y) hF0
          _ ≤ F * Cst ^ 2 := mul_le_mul_of_nonneg_left hC2 hF0
          _ = Cst ^ 2 * F := mul_comm _ _
      refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ y, ∑ x, ‖z y‖ ^ 2 * (‖z x‖ ^ 2 * d.D x y) ≤ A * (Cst * Real.sqrt F) := by
        rw [hAz, Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcol y) (sq_nonneg _)
      linarith
    have e : rateF d ξ = -F + dirDF d z ((d.C * d.Vc) *ᵥ z) +
        ∑ x, (2 * ‖z x‖ ^ 2 * (∑ j, ‖dirN d ξ j x‖ ^ 2) +
          ∑ j, (2 * (star (z x) * dirN d ξ j x).re) ^ 2) / d.mass x := rfl
    have h1 : 4 * Cst * t * W * Real.sqrt A ≤ 64 * Cst ^ 2 * t * W * Real.sqrt A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) ht0) hW0) (Real.sqrt_nonneg _)
    have h2 : 24 * Cst * Real.sqrt F * A ≤ 64 * Cst ^ 2 * Real.sqrt F * A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) hA0
    rw [e, hCt, ← hWF]
    linarith
  · -- the bracket of `F_v`
    have h1 : ∀ j, dirDF d z (dirN d ξ j) ^ 2 ≤
        16 * ‖∑ x, d.ξ j x * (w x * z x)‖ ^ 2 := fun j => by
      have e : ∑ x, star (u x) * dirN d ξ j x = -∑ x, d.ξ j x * (w x * z x) := by
        have h2 : dirN d ξ j = -(d.C *ᵥ (diagonal (d.ξ j) *ᵥ z)) := by
          rw [dirN, mulVec_mulVec]
        simp only [h2, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [hpair]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mulVec_diagonal]
        ring
      rw [hDF, e, Complex.neg_re, mul_pow, neg_sq]
      have h3 := pow_le_pow_left₀ (abs_nonneg _)
        (Complex.abs_re_le_norm (∑ x, d.ξ j x * (w x * z x))) 2
      rw [sq_abs] at h3
      linarith
    have h2 : ∑ x, ‖w x * z x‖ ^ 2 / (d.m * d.mass x) =
        (∑ x, ‖w x‖ ^ 2 * ‖z x‖ ^ 2 / d.mass x) / d.m := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, div_div, mul_comm (d.mass x)]
      ring
    have h3 : ∑ x, ‖w x‖ ^ 2 * ‖z x‖ ^ 2 / d.mass x ≤ Cst ^ 2 * F ^ 2 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x => ‖w x‖ ^ 2 / Real.sqrt (d.mass x))
        (fun x => ‖z x‖ ^ 2 / Real.sqrt (d.mass x))
      have e1 : ∀ x, ‖w x‖ ^ 2 / Real.sqrt (d.mass x) * (‖z x‖ ^ 2 / Real.sqrt (d.mass x)) =
          ‖w x‖ ^ 2 * ‖z x‖ ^ 2 / d.mass x := fun x => by
        rw [div_mul_div_comm, Real.mul_self_sqrt (hmass x).le]
      have e2 : ∀ (r : ℝ) x, (r ^ 2 / Real.sqrt (d.mass x)) ^ 2 = r ^ 4 / d.mass x :=
        fun r x => by
        rw [div_pow, Real.sq_sqrt (hmass x).le]
        ring
      simp only [e1, e2, ← hFz] at h4
      refine h4.trans ((mul_le_mul_of_nonneg_right hw4 hF0).trans_eq (by ring))
    have h5 : brF d ξ ≤ 16 * (4 * ((Cst ^ 2 * F ^ 2) / d.m)) := by
      have h6 : brF d ξ ≤ ∑ j, 16 * ‖∑ x, d.ξ j x * (w x * z x)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => h1 j
      rw [← Finset.mul_sum] at h6
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (rates_noise d hd hdet hQ fun x => w x * z x).trans ?_
      rw [h2]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hm.le) (by norm_num)
    exact h5.trans_eq (by ring)

/-! ### A state of the nine-site torus -/

/-- The kernel on the torus of side `3` with the value `p` at `0`, `q` at the four points with one
nonzero coordinate and `r` at the four points with two. -/
local notation3 "κ₃(" p ", " q ", " r ")" =>
  (fun t : Site 3 => if t = 0 then (p : ℂ) else if t.1 = 0 ∨ t.2 = 0 then (q : ℂ) else (r : ℂ))

end Anderson2D.RLists
