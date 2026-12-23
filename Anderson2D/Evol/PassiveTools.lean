module

public import Anderson2D.Evol.Late
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# The passive matrices and their deterministic bounds

The passive matrices `C_ω`, `N_ω` of Proposition 7, the passive bound (13.6) at a state, and the
deterministic tools of its proof in §13.10: the entries of the passive inverse, the column
bound, the free diagonal and the scalar inequality behind the last bound of (13.6).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The passive matrices and their deterministic bounds -/

section PassiveTools

/-- `C_ω = (C⁻¹ − i(ω − 1)I)⁻¹` of Proposition 7. -/
def passiveC (C : Matrix (Site l) (Site l) ℂ) (w : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹

/-- `N_ω = Im C_ω` of Proposition 7. -/
def passiveN (C : Matrix (Site l) (Site l) ℂ) (w : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (2 * Complex.I)⁻¹ • (passiveC C w - (passiveC C w)ᴴ)

/-- The three bounds (13.6) of Proposition 7 at the data `d` with the
constant `C_a`, for every width `ω ≥ 1` and every site `x`: `p_{ω,x} ≤ C_a`,
`‖N_ω‖_mix ≤ C_a√(K/ω)` and `(|C|^{1.02})_{xx} ≤ C_aKc_x`, with `K = d.m`, the masses `c` of
`d` and `|C|^{1.02} = (C*C)^{.51}`. -/
def PassiveBound (d : RespData l) (Ca : ℝ) : Prop :=
  ∀ w : ℝ, 1 ≤ w → ∀ x,
    (passiveN d.C w x x).re / (d.m * d.mass x) ≤ Ca ∧
    MixLe d.mass (passiveN d.C w) (Ca * Real.sqrt (d.m / w)) ∧
    (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) (d.Cᴴ * d.C) x x).re ≤ Ca * d.m * d.mass x

/-- The absorption identity of §13.10: for a Hermitian `H` and a diagonal `D`,
`−Im ⟨v, (H − D)v⟩ = Σ_z Im D_z |v_z|²`. -/
private theorem pt_absorb (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (v : Site l → ℂ) :
    -(star v ⬝ᵥ ((H - diagonal D) *ᵥ v)).im = ∑ z, (D z).im * ‖v z‖ ^ 2 := by
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  rw [sub_mulVec, dotProduct_sub, Complex.sub_im, h0, zero_sub, neg_neg, dotProduct,
    Complex.im_sum]
  simp_rw [mulVec_diagonal]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

/-- The norm bound of the column comparison of §13.10: for a Hermitian `H` and a diagonal `D`
with `Im D_z ≥ c ≥ 0`, `c‖v‖ ≤ ‖(H − D)v‖` in the Euclidean norm. -/
private theorem pt_lower (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (c : ℝ) (hD : ∀ z, c ≤ (D z).im) (v : Site l → ℂ) :
    c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ ≤
      ‖(WithLp.toLp 2 ((H - diagonal D) *ᵥ v) : EuclideanSpace ℂ (Site l))‖ := by
  set V := (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l)) with hV
  set W := (WithLp.toLp 2 ((H - diagonal D) *ᵥ v) : EuclideanSpace ℂ (Site l)) with hW
  have hlow : ‖V‖ * (c * ‖V‖) ≤ ‖V‖ * ‖W‖ := by
    calc ‖V‖ * (c * ‖V‖) = ∑ z, c * ‖v z‖ ^ 2 := by
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
          ring
      _ ≤ ∑ z, (D z).im * ‖v z‖ ^ 2 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hD z) (sq_nonneg _)
      _ = -(star v ⬝ᵥ ((H - diagonal D) *ᵥ v)).im := (pt_absorb H hH D v).symm
      _ ≤ ‖star v ⬝ᵥ ((H - diagonal D) *ᵥ v)‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      _ = ‖inner ℂ V W‖ := by rw [hV, hW, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
      _ ≤ ‖V‖ * ‖W‖ := norm_inner_le_norm _ _
  rcases (norm_nonneg V).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left hlow h

/-- A Hermitian matrix minus a diagonal with positive imaginary parts is invertible. -/
private theorem pt_isUnit (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (hD : ∀ z, 0 < (D z).im) : IsUnit (H - diagonal D).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hs := pt_absorb H hH D v
  rw [hMv, dotProduct_zero, Complex.zero_im, neg_zero] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (hD z).le (sq_nonneg ‖v z‖)).mp hs.symm
  apply hv
  funext z
  have := hz z (Finset.mem_univ z)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hD z).ne'
  · simpa using h

/-- The passive algebra of §13.10 at a positive root `ν` of the state `(Z, s)`, with `γ, Y > 0`
and `ρ = γe^{−s}`: `K > 0` and `c_x > 0` with `Kc_x = ρ(Im ν_x)²`; `C = (R − iI)⁻¹` for a
Hermitian `R`; and for `ω ≥ 1` the passive pencil `H − E − ρ diag(Re ν + iω Im ν)` is invertible
and the diagonal of `N_ω` is `ρ Im ν_x Im G^{(ω)}_{xx}` with `G^{(ω)}` its inverse. -/
theorem passive_entry (E γ Y s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ) (hγ : 0 < γ) (hY : 0 < Y)
    (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν) :
    let d := clData E γ Y (Z, s) ν
    0 < d.m ∧ (∀ x, 0 < d.mass x ∧ d.m * d.mass x = remVar γ s * (ν x).im ^ 2) ∧
    (∃ R : Matrix (Site l) (Site l) ℂ, R.IsHermitian ∧
      d.C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) ∧
    ∀ w : ℝ, 1 ≤ w →
      let νw : Site l → ℂ := fun x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ)
      IsUnit (fieldPencil (respHam Z) E (remVar γ s) νw).det ∧
      ∀ x, (passiveN d.C w x x).re =
        remVar γ s * (ν x).im * ((fieldPencil (respHam Z) E (remVar γ s) νw)⁻¹ x x).im := by
  intro d
  obtain ⟨hdet, -, hpos⟩ := hroot
  set ρ := remVar γ s with hρdef
  have hρ : 0 < ρ := mul_pos hγ (Real.exp_pos _)
  set H := respHam Z with hHdef
  have hy : ∀ x, d.y x = (ν x).im / Y := fun x => Complex.div_ofReal_im _ _
  have hm : d.m = 1 / (γ * Y) := rfl
  have hβ : d.β = Y ^ 2 * ρ := rfl
  have hmass : ∀ x, d.mass x = γ * ρ * Y * (ν x).im ^ 2 := by
    intro x
    simp only [RespData.mass, RespData.h, hy, hm, hβ]
    field_simp
  have hmpos : 0 < d.m := by
    rw [hm]
    positivity
  have hH : H.IsHermitian := by
    rw [hHdef, respHam]
    refine hopping_isHermitian.add (isHermitian_diagonal_of_self_adjoint _ ?_)
    funext x
    simp [Complex.conj_ofReal]
  have hsq : ∀ x, 0 < Real.sqrt (ν x).im := fun x => Real.sqrt_pos.mpr (hpos x)
  set S : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((Real.sqrt (ν x).im : ℝ) : ℂ) with hS
  set T : Matrix (Site l) (Site l) ℂ :=
    diagonal fun x => (((Real.sqrt (ν x).im)⁻¹ : ℝ) : ℂ) with hT
  have hTS : T * S = 1 := by
    rw [hT, hS, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hsq x).ne', Complex.ofReal_one]
  have hTyT : T * diagonal (fun x => (((ν x).im : ℝ) : ℂ)) * T = 1 := by
    rw [hT, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    have e : (Real.sqrt (ν x).im)⁻¹ * (ν x).im * (Real.sqrt (ν x).im)⁻¹ = 1 := by
      have := Real.mul_self_sqrt (hpos x).le
      have := (hsq x).ne'
      field_simp
      linarith
    exact_mod_cast e
  have hTh : Tᴴ = T := by
    rw [hT, diagonal_conjTranspose]
    congr 1
    funext x
    simp [Complex.conj_ofReal]
  set K0 : Matrix (Site l) (Site l) ℂ :=
    H - (E : ℂ) • 1 - (ρ : ℂ) • diagonal (fun x => ((ν x).re : ℂ)) with hK0
  have hE1 : ((E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hK0h : K0ᴴ = K0 := by
    rw [hK0, conjTranspose_sub, conjTranspose_sub, hH.eq, hE1.eq, conjTranspose_smul,
      diagonal_conjTranspose, Complex.star_def, Complex.conj_ofReal]
    congr 3
    funext x
    simp [Complex.conj_ofReal]
  set νw : ℝ → Site l → ℂ :=
    fun w x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ) with hνw
  have hPw : ∀ w : ℝ, fieldPencil H E ρ (νw w) =
      K0 - (Complex.I * ((ρ * w : ℝ) : ℂ)) • diagonal (fun x => (((ν x).im : ℝ) : ℂ)) := by
    intro w
    ext a b
    simp only [fieldPencil, hK0, hνw, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hν1 : νw 1 = ν := by
    funext x
    apply Complex.ext <;> simp [hνw]
  set R : Matrix (Site l) (Site l) ℂ := ((ρ⁻¹ : ℝ) : ℂ) • (T * K0 * T) with hR
  have hRh : R.IsHermitian := by
    rw [IsHermitian, hR, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, hTh, hK0h,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  have hclaim : ∀ w : ℝ, ((ρ⁻¹ : ℝ) : ℂ) • (T * fieldPencil H E ρ (νw w) * T) =
      R - (Complex.I * (w : ℂ)) • 1 := by
    intro w
    rw [hPw, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hTyT, smul_sub,
      smul_smul, hR,
      show ((ρ⁻¹ : ℝ) : ℂ) * (Complex.I * ((ρ * w : ℝ) : ℂ)) = Complex.I * (w : ℂ) by
        have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        push_cast
        field_simp]
  have hC : d.C = (ρ : ℂ) • (S * (fieldPencil H E ρ ν)⁻¹ * S) := by
    ext a b
    have hG : d.G a b = ((Y⁻¹ : ℝ) : ℂ) * (fieldPencil H E ρ ν)⁻¹ a b := rfl
    simp only [RespData.C, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hy, hS,
      diagonal_mul, mul_diagonal, hG, hβ]
    have key : Y ^ 2 * ρ * Real.sqrt ((ν a).im / Y) * Y⁻¹ * Real.sqrt ((ν b).im / Y) =
        ρ * Real.sqrt (ν a).im * Real.sqrt (ν b).im := by
      rw [Real.sqrt_div' _ hY.le, Real.sqrt_div' _ hY.le]
      have hsY := Real.mul_self_sqrt hY.le
      have hsYp : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
      field_simp
      linear_combination (-(Real.sqrt (ν a).im * Real.sqrt (ν b).im)) * hsY
    have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
    push_cast at keyC ⊢
    linear_combination ((fieldPencil H E ρ ν)⁻¹ a b) * keyC
  have hunit : ∀ w : ℝ, 0 < w → IsUnit (fieldPencil H E ρ (νw w)).det := by
    intro w hw
    have e : fieldPencil H E ρ (νw w) =
        (H - (E : ℂ) • 1) - diagonal (fun x => (ρ : ℂ) * νw w x) := by
      ext a b
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [e]
    refine pt_isUnit _ (hH.sub hE1) _ fun x => ?_
    simp only [hνw, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.mul_re]
    have := hpos x
    nlinarith [mul_pos hρ (mul_pos hw this)]
  have hmulT : ∀ P : Matrix (Site l) (Site l) ℂ, IsUnit P.det →
      (((ρ⁻¹ : ℝ) : ℂ) • (T * P * T)) * ((ρ : ℂ) • (S * P⁻¹ * S)) = 1 := by
    intro P hP
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e1 : T * P * T * (S * P⁻¹ * S) = 1 := by
      calc _ = T * (P * ((T * S) * P⁻¹)) * S := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hTS, Matrix.one_mul, mul_nonsing_inv _ hP, Matrix.mul_one, hTS]
    rw [e1, show ((ρ⁻¹ : ℝ) : ℂ) * (ρ : ℂ) = 1 by
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      push_cast
      field_simp, one_smul]
  have hRI : R - Complex.I • 1 = ((ρ⁻¹ : ℝ) : ℂ) • (T * fieldPencil H E ρ ν * T) := by
    have := hclaim 1
    rw [hν1] at this
    rw [this, Complex.ofReal_one, mul_one]
  have hRC : (R - Complex.I • 1) * d.C = 1 := by
    rw [hRI, hC]
    exact hmulT _ hdet
  have hCw : ∀ w : ℝ, 0 < w →
      passiveC d.C w = (ρ : ℂ) • (S * (fieldPencil H E ρ (νw w))⁻¹ * S) := by
    intro w hw
    have e : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 =
        ((ρ⁻¹ : ℝ) : ℂ) • (T * fieldPencil H E ρ (νw w) * T) := by
      rw [hclaim w, Matrix.inv_eq_left_inv hRC, sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [passiveC, e]
    exact Matrix.inv_eq_right_inv (hmulT _ (hunit w hw))
  have hreim : ∀ c : ℂ, ((2 * Complex.I)⁻¹ * (c - star c)).re = c.im := by
    intro c
    rw [Complex.star_def, Complex.sub_conj,
      show (2 * Complex.I)⁻¹ * (((2 * c.im : ℝ) : ℂ) * Complex.I) = (c.im : ℂ) by
        push_cast
        field_simp, Complex.ofReal_re]
  refine ⟨hmpos, fun x => ⟨?_, ?_⟩, ⟨R, hRh, (Matrix.inv_eq_right_inv hRC).symm⟩, fun w hw => ?_⟩
  · rw [hmass]
    have := hpos x
    positivity
  · rw [hm, hmass]
    field_simp
  · have hw0 : 0 < w := by linarith
    change IsUnit (fieldPencil H E ρ (νw w)).det ∧ ∀ x, (passiveN d.C w x x).re =
      ρ * (ν x).im * ((fieldPencil H E ρ (νw w))⁻¹ x x).im
    refine ⟨hunit w hw0, fun x => ?_⟩
    rw [passiveN, hCw w hw0]
    simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul, hS,
      diagonal_mul, mul_diagonal]
    rw [hreim]
    set g := (fieldPencil H E ρ (νw w))⁻¹ x x
    have e : (ρ : ℂ) * ((Real.sqrt (ν x).im : ℂ) * g * (Real.sqrt (ν x).im : ℂ)) =
        ((ρ * (ν x).im : ℝ) : ℂ) * g := by
      have h1 := Real.mul_self_sqrt (hpos x).le
      have h1C := congrArg (fun r : ℝ => (r : ℂ)) h1
      push_cast at h1C ⊢
      linear_combination (ρ : ℂ) * g * h1C
    rw [e, Complex.im_ofReal_mul]

/-- The column comparison of §13.10: for a Hermitian `H` and diagonal shifts `D_a`, `D_b` with
imaginary parts between `κ₋u` and `κ₊u` and `‖D_a − D_b‖_∞ ≤ δu`, both `H − D_a` and `H − D_b`
are invertible and `Im (H − D_a)⁻¹_{xx} ≤ (κ₊/κ₋)(1 + δ/κ₋)² Im (H − D_b)⁻¹_{xx}`. -/
theorem passive_column (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (Da Db : Site l → ℂ) (u κm κp δ : ℝ) (hu : 0 < u) (hκm : 0 < κm)
    (ha : ∀ z, κm * u ≤ (Da z).im ∧ (Da z).im ≤ κp * u)
    (hb : ∀ z, κm * u ≤ (Db z).im ∧ (Db z).im ≤ κp * u)
    (hd : ∀ z, ‖Da z - Db z‖ ≤ δ * u) (x : Site l) :
    IsUnit (H - diagonal Da).det ∧ IsUnit (H - diagonal Db).det ∧
    ((H - diagonal Da)⁻¹ x x).im ≤ κp / κm * (1 + δ / κm) ^ 2 * ((H - diagonal Db)⁻¹ x x).im := by
  have hκu : 0 < κm * u := mul_pos hκm hu
  have hκpu : 0 ≤ κp * u := (hκu.le.trans (ha x).1).trans (ha x).2
  have hκp : 0 ≤ κp := by
    by_contra hneg
    push Not at hneg
    linarith [mul_neg_of_neg_of_pos hneg hu]
  have hδu : 0 ≤ δ * u := (norm_nonneg _).trans (hd x)
  have hua : IsUnit (H - diagonal Da).det := pt_isUnit H hH Da fun z => hκu.trans_le (ha z).1
  have hub : IsUnit (H - diagonal Db).det := pt_isUnit H hH Db fun z => hκu.trans_le (hb z).1
  refine ⟨hua, hub, ?_⟩
  set Ga := (H - diagonal Da)⁻¹ with hGadef
  set Gb := (H - diagonal Db)⁻¹ with hGbdef
  have hGa : (H - diagonal Da) * Ga = 1 := mul_nonsing_inv _ hua
  have hGa' : Ga * (H - diagonal Da) = 1 := nonsing_inv_mul _ hua
  have hGb : (H - diagonal Db) * Gb = 1 := mul_nonsing_inv _ hub
  have hres : Ga = Gb + Ga * diagonal (Da - Db) * Gb := by
    have e : diagonal (Da - Db) = (H - diagonal Db) - (H - diagonal Da) := by
      rw [show Da - Db = fun i => Da i - Db i from rfl, ← diagonal_sub]
      abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Ga (H - diagonal Db), hGb, hGa',
      Matrix.mul_one, Matrix.one_mul]
    abel
  set ga : Site l → ℂ := fun z => Ga z x with hga
  set gb : Site l → ℂ := fun z => Gb z x with hgb
  set w : Site l → ℂ := fun y => (Da y - Db y) * Gb y x with hw
  have hcol : ga = gb + Ga *ᵥ w := by
    funext z
    simp only [hga, hgb, hw, Pi.add_apply]
    conv_lhs => rw [hres]
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Pi.sub_apply, mulVec, dotProduct, mul_assoc]
  let E2 : (Site l → ℂ) → EuclideanSpace ℂ (Site l) := fun v => WithLp.toLp 2 v
  have hE2 : ∀ v, ‖E2 v‖ ^ 2 = ∑ z, ‖v z‖ ^ 2 := fun v => EuclideanSpace.norm_sq_eq _
  have hwle : ‖E2 w‖ ≤ δ * u * ‖E2 gb‖ := by
    have hsq : ‖E2 w‖ ^ 2 ≤ (δ * u * ‖E2 gb‖) ^ 2 := by
      rw [mul_pow, hE2, hE2, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [hw, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd y) 2)
        (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hδu (norm_nonneg _))
      two_ne_zero).mp hsq
  have hGw : κm * u * ‖E2 (Ga *ᵥ w)‖ ≤ ‖E2 w‖ := by
    have := pt_lower H hH Da (κm * u) (fun z => (ha z).1) (Ga *ᵥ w)
    rwa [mulVec_mulVec, hGa, one_mulVec] at this
  have hgale : ‖E2 ga‖ ≤ (1 + δ / κm) * ‖E2 gb‖ := by
    have h1 : ‖E2 ga‖ ≤ ‖E2 gb‖ + ‖E2 (Ga *ᵥ w)‖ := by
      rw [hcol]
      exact norm_add_le (E2 gb) (E2 (Ga *ᵥ w))
    have h2 : ‖E2 (Ga *ᵥ w)‖ ≤ δ / κm * ‖E2 gb‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκm]
      have h3 : κm * u * ‖E2 (Ga *ᵥ w)‖ ≤ δ * u * ‖E2 gb‖ := hGw.trans hwle
      have h4 : u * (‖E2 (Ga *ᵥ w)‖ * κm) ≤ u * (δ * ‖E2 gb‖) := by linarith
      exact le_of_mul_le_mul_left h4 hu
    linarith
  have hA : (Ga x x).im ≤ κp * u * ‖E2 ga‖ ^ 2 := by
    rw [Ward.weighted_column hH hGa x, hE2, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ha z).2 (sq_nonneg _)
  have hB : κm * u * ‖E2 gb‖ ^ 2 ≤ (Gb x x).im := by
    rw [Ward.weighted_column hH hGb x, hE2, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hb z).1 (sq_nonneg _)
  calc (Ga x x).im ≤ κp * u * ‖E2 ga‖ ^ 2 := hA
    _ ≤ κp * u * ((1 + δ / κm) * ‖E2 gb‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgale 2) hκpu
    _ = κp / κm * (1 + δ / κm) ^ 2 * (κm * u * ‖E2 gb‖ ^ 2) := by
        field_simp
    _ ≤ κp / κm * (1 + δ / κm) ^ 2 * (Gb x x).im :=
        mul_le_mul_of_nonneg_left hB (by positivity)

/-- The free density bound used in §13.10 for widths above `𝔪^{−.35}`: there are `r₀, C₀ > 0`
such that for `0 < Im z` and `|z| ≤ r₀` the free resolvent `(A − z)⁻¹` on the torus of side `L`
exists and `Im (A − z)⁻¹_{xx} ≤ |m_log(z)| + C₀|z| + 8π/(L (Im z)²)`, with `m_log` the
logarithmic root of Lemma 2. -/
theorem passive_freeDiag : ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 < C₀ ∧
    ∀ (L : ℕ) [NeZero L] (z : ℂ), 0 < z.im → ‖z‖ ≤ r₀ →
    IsUnit (hopping L - z • (1 : Matrix (Site L) (Site L) ℂ)).det ∧
    ∀ x, ((hopping L - z • (1 : Matrix (Site L) (Site L) ℂ))⁻¹ x x).im ≤
      ‖logRoot z‖ + C₀ * ‖z‖ + 8 * Real.pi / (L * z.im ^ 2) := by
  obtain ⟨r₀, C₀, hr, hC, h⟩ := freeTorusAvg_sub_logRoot
  refine ⟨r₀, C₀, hr, hC, fun L _ z hz hzr => ?_⟩
  have hinv := hopping_sub_smul_mul_freeKernel (L := L) z hz.ne'
  refine ⟨Matrix.isUnit_det_of_right_inverse hinv, fun x => ?_⟩
  rw [Matrix.inv_eq_right_inv hinv, freeKernel_diag]
  calc (freeGreenAvg L z).im ≤ ‖freeGreenAvg L z‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
    _ = ‖logRoot z + (freeTorusAvg z - logRoot z) + (freeGreenAvg L z - freeTorusAvg z)‖ := by
        congr 1
        ring
    _ ≤ ‖logRoot z‖ + ‖freeTorusAvg z - logRoot z‖ + ‖freeGreenAvg L z - freeTorusAvg z‖ :=
        norm_add₃_le
    _ ≤ ‖logRoot z‖ + C₀ * ‖z‖ + 8 * Real.pi / (L * z.im ^ 2) := by
        gcongr
        · exact h z hz hzr
        · exact freeGreenAvg_sub_freeTorusAvg z hz

/-- The scalar inequality behind the last bound of (13.6): for `0 < t ≤ 1` and
`4^J ≥ 1/t`, `t^{.51} ≤ 5·2^{.02} Σ_{j ≤ J} 2^{−.02j} N_{2^j}(t)` with
`N_ω(t) = ωt/(1 + (ω² − 1)t)`. -/
theorem passive_power (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (J : ℕ) (hJ : t⁻¹ ≤ 4 ^ J) :
    t ^ (0.51 : ℝ) ≤ 5 * 2 ^ (0.02 : ℝ) * ∑ j ∈ Finset.range (J + 1),
      2 ^ (-(0.02 : ℝ) * j) * (2 ^ j * t / (1 + (4 ^ j - 1) * t)) := by
  classical
  have hex : ∃ k : ℕ, t⁻¹ ≤ 4 ^ k := ⟨J, hJ⟩
  set k := Nat.find hex with hkdef
  have hk1 : t⁻¹ ≤ 4 ^ k := Nat.find_spec hex
  have hkJ : k ≤ J := Nat.find_min' hex hJ
  have hlow : 1 ≤ (4 : ℝ) ^ k * t := by
    have := mul_le_mul_of_nonneg_right hk1 ht0.le
    rwa [inv_mul_cancel₀ ht0.ne'] at this
  have hup : (4 : ℝ) ^ k * t < 4 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero, one_mul]
      linarith
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hmin
      have e : (4 : ℝ) ^ k = 4 * 4 ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have h2 : (4 : ℝ) ^ (k - 1) * t < 1 := by
        have := mul_lt_mul_of_pos_right hmin ht0
        rwa [inv_mul_cancel₀ ht0.ne'] at this
      rw [e, mul_assoc]
      linarith
  have h4pos : (0 : ℝ) < 4 ^ k := by positivity
  have h2sq : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  set a : ℝ := 2 ^ k with ha
  have hapos : 0 < a := by positivity
  set Dn : ℝ := 1 + (4 ^ k - 1) * t with hDn
  have hDn1 : 1 ≤ Dn := by
    have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hDn5 : Dn ≤ 5 := by nlinarith
  -- the factor `2^{.02}2^{−.02k} ≥ t^{.01}`
  have hexp : t ^ (0.01 : ℝ) ≤ 2 ^ (0.02 : ℝ) * 2 ^ (-(0.02 : ℝ) * k) := by
    rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos,
      ← Real.exp_add, Real.exp_le_exp]
    have hlog : Real.log ((4 : ℝ) ^ k * t) < Real.log 4 :=
      Real.log_lt_log (by positivity) hup
    rw [Real.log_mul h4pos.ne' ht0.ne', Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  -- the factor `N_{2^k}(t) ≥ √t/5`
  have hsq : Real.sqrt t ≤ 5 * (a * t / Dn) := by
    have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have has : 1 ≤ a * Real.sqrt t := by
      have h1 : 1 ≤ (a * Real.sqrt t) ^ 2 := by
        rw [mul_pow, h2sq, sq, hst]
        exact hlow
      nlinarith [mul_nonneg hapos.le hs0]
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left has hs0]
  have hterm : t ^ (0.51 : ℝ) ≤
      5 * 2 ^ (0.02 : ℝ) * (2 ^ (-(0.02 : ℝ) * k) * (2 ^ k * t / (1 + (4 ^ k - 1) * t))) := by
    have e : t ^ (0.51 : ℝ) = t ^ (0.01 : ℝ) * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
      norm_num
    rw [e]
    calc t ^ (0.01 : ℝ) * Real.sqrt t ≤
        (2 ^ (0.02 : ℝ) * 2 ^ (-(0.02 : ℝ) * k)) * (5 * (a * t / Dn)) :=
          mul_le_mul hexp hsq (Real.sqrt_nonneg t) (by positivity)
      _ = _ := by
          rw [ha, hDn]
          ring
  have hnn : ∀ j ∈ Finset.range (J + 1),
      0 ≤ (2 : ℝ) ^ (-(0.02 : ℝ) * j) * (2 ^ j * t / (1 + (4 ^ j - 1) * t)) := by
    intro j _
    have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    have hd : 0 < 1 + ((4 : ℝ) ^ j - 1) * t := by nlinarith
    positivity
  have hmem : k ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  calc t ^ (0.51 : ℝ) ≤ _ := hterm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn hmem) (by positivity)

end PassiveTools

end Anderson2D.Evol
