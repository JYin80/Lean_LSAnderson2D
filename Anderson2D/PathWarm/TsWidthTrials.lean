module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps
public import Anderson2D.PathWarm.TsCompareSteps
public import Anderson2D.PathWarm.TsFreeDiag

/-!
# All widths at the end of the first proposal

The width bounds (19.5) [ts:width] of Proposition 15 [ts:clean] at `s₀`, from trials of all sizes on
the same path, §19.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The mixed norm of the passive matrices at small widths -/

/-- Cauchy–Schwarz for counting vectors: `|⟨u, v⟩|² ≤ ‖u‖²‖v‖²`. -/
private theorem twt_dot (u v : Site l → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ a, ‖u a‖ ^ 2) * ∑ a, ‖v a‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))
    (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ ^ 2 = ∑ a, ‖u a‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- `⟨v, v⟩ = ‖v‖²` for counting vectors. -/
private theorem twt_self (v : Site l → ℂ) : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- `⟨u, M*Mv⟩ = ⟨Mu, Mv⟩`. -/
private theorem twt_gram (M : Matrix (Site l) (Site l) ℂ) (u v : Site l → ℂ) :
    star u ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

/-- For a Hermitian `R` and real `t`, `‖(R − it)y‖² = ‖Ry‖² + t²‖y‖²`. -/
private theorem twt_shift_sq (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian) (t : ℝ)
    (y : Site l → ℂ) :
    ∑ a, ‖((R - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ y) a‖ ^ 2 =
      (∑ a, ‖(R *ᵥ y) a‖ ^ 2) + t ^ 2 * ∑ a, ‖y a‖ ^ 2 := by
  set M := R - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hM
  have hMh : Mᴴ = R + (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hM, conjTranspose_sub, hR.eq, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul, sub_neg_eq_add]
  have hMM : Mᴴ * M = Rᴴ * R + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hMh, hM, hR.eq, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul,
      show Complex.I * (t : ℂ) * (Complex.I * (t : ℂ)) = -((t ^ 2 : ℝ) : ℂ) by
        push_cast
        linear_combination (t : ℂ) ^ 2 * Complex.I_sq, neg_smul]
    abel
  have h1 := twt_gram M y y
  rw [hMM, Matrix.add_mulVec, dotProduct_add, twt_gram, twt_self, twt_self, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, twt_self, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add] at h1
  exact (Complex.ofReal_injective h1).symm

/-- `N_ω = ωC_ω*C_ω` and `‖C_ωv‖ ≤ ‖Cv‖` for `ω ≥ 1` and `C = (R − i)⁻¹`, `R` Hermitian. -/
private theorem twt_passive (C R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (w : ℝ) (hw : 1 ≤ w) :
    ∃ G : Matrix (Site l) (Site l) ℂ, passiveN C w = (w : ℂ) • (Gᴴ * G) ∧
      ∀ v : Site l → ℂ, ∑ a, ‖(G *ᵥ v) a‖ ^ 2 ≤ ∑ a, ‖(C *ᵥ v) a‖ ^ 2 := by
  have hw0 : w ≠ 0 := by linarith
  set M : ℝ → Matrix (Site l) (Site l) ℂ :=
    fun t => R - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hM
  have hM1 : M 1 = R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by simp [hM]
  have hu : ∀ t : ℝ, t ≠ 0 → IsUnit (M t).det := fun t ht => tsEvent_herm_unit hR ht
  have hu1 := hu 1 one_ne_zero
  have hCM : C = (M 1)⁻¹ := by rw [hM1, hC]
  have hCi : C⁻¹ = M 1 := by rw [hCM, Matrix.nonsing_inv_nonsing_inv _ hu1]
  have hPC : passiveC C w = (M w)⁻¹ := by
    rw [passiveC, hCi, hM1]
    congr 1
    rw [sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  set G := (M w)⁻¹ with hG
  have hGM : G * M w = 1 := nonsing_inv_mul _ (hu w hw0)
  have hMG : M w * G = 1 := mul_nonsing_inv _ (hu w hw0)
  have hMh : (M w)ᴴ - M w = (2 * Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [hM]
    rw [conjTranspose_sub, hR.eq, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, sub_sub_sub_cancel_left, ← sub_smul]
    congr 1
    ring
  have hGG : Gᴴ * (M w)ᴴ = 1 := by rw [← conjTranspose_mul, hMG, conjTranspose_one]
  refine ⟨G, ?_, fun v => ?_⟩
  · have h1 : G - Gᴴ = (2 * Complex.I * (w : ℂ)) • (Gᴴ * G) := by
      have h2 : Gᴴ * ((M w)ᴴ - M w) * G = G - Gᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hGG, Matrix.one_mul, Matrix.mul_assoc, hMG,
          Matrix.mul_one]
      rw [← h2, hMh, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [passiveN, hPC, h1, smul_smul]
    congr 1
    field_simp
  · -- `C_ωv = (R − i)q` with `q = C_ωCv`
    set z := C *ᵥ v with hz
    set q := G *ᵥ z with hq
    have hcomm : M w * M 1 = M 1 * M w := by
      simp only [hM, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
      rw [mul_comm (Complex.I * (w : ℂ))]
      abel
    have hGM1 : G * M 1 = M 1 * G := by
      calc G * M 1 = G * (M 1 * (M w * G)) := by rw [hMG, Matrix.mul_one]
        _ = G * (M w * M 1) * G := by rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = M 1 * G := by rw [← Matrix.mul_assoc G, hGM, Matrix.one_mul]
    have hv : v = M 1 *ᵥ z := by
      rw [hz, hCM, mulVec_mulVec, mul_nonsing_inv _ hu1, one_mulVec]
    have hy : G *ᵥ v = M 1 *ᵥ q := by
      rw [show G *ᵥ v = G *ᵥ (M 1 *ᵥ z) from congrArg _ hv, mulVec_mulVec, hGM1, ← mulVec_mulVec]
    have hz' : z = M w *ᵥ q := by rw [hq, mulVec_mulVec, hMG, one_mulVec]
    have e1 := twt_shift_sq R hR 1 q
    have e2 := twt_shift_sq R hR w q
    have hq0 : 0 ≤ ∑ a, ‖q a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    rw [hy, hz']
    simp only [hM]
    rw [e1, e2]
    have hw2 : (1 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ zero_le_one hw 2
    linarith [mul_le_mul_of_nonneg_right hw2 hq0]

/-- The pairing of the weighted norms: `|⟨x, y⟩| ≤ ‖x‖_{4/3,c}‖y‖_{4,c}`. -/
private theorem twt_holder (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (x y : Site l → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ wNorm (4 / 3) c x * wNorm 4 c y := by
  set f : Site l → ℝ := fun a => c a ^ (1 / 4 : ℝ) * ‖x a‖ with hf
  set g : Site l → ℝ := fun a => c a ^ (-(1 / 4) : ℝ) * ‖y a‖ with hg
  have hfg : ∀ a, ‖x a‖ * ‖y a‖ = f a * g a := by
    intro a
    have e : c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ) = 1 := by
      rw [← Real.rpow_add (hc a), add_neg_cancel, Real.rpow_zero]
    calc ‖x a‖ * ‖y a‖ = (c a ^ (1 / 4 : ℝ) * c a ^ (-(1 / 4) : ℝ)) * (‖x a‖ * ‖y a‖) := by
          rw [e, one_mul]
      _ = f a * g a := by rw [hf, hg]; ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate (4 / 3) 4)
    (f := f) (g := g)
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
    (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _))
  have ef : ∀ a, f a ^ (4 / 3 : ℝ) = c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := by
    intro a
    rw [hf, Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le]
    norm_num
  have eg : ∀ a, g a ^ (4 : ℝ) = c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) := by
    intro a
    rw [hg, Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _),
      ← Real.rpow_mul (hc a).le]
    norm_num
  simp only [ef, eg] at hholder
  calc ‖star x ⬝ᵥ y‖ ≤ ∑ a, ‖star x a * y a‖ := norm_sum_le _ _
    _ = ∑ a, f a * g a := Finset.sum_congr rfl fun a _ => by
        rw [norm_mul, Pi.star_apply, norm_star, hfg a]
    _ ≤ wNorm (4 / 3) c x * wNorm 4 c y := hholder

/-- The bound of §19.4 at small widths: `‖N_ω‖_mix ≤ ω‖C‖_mix` for `ω ≥ 1` and `C = (R − i)⁻¹`,
`R` Hermitian, by testing the positive forms and Cauchy–Schwarz. -/
theorem tsWidthTrials_mixN (C R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) (t : ℝ) (ht : 0 ≤ t) (h : MixLe c C t) (w : ℝ) (hw : 1 ≤ w) :
    MixLe c (passiveN C w) (w * t) := by
  obtain ⟨G, hN, hG⟩ := twt_passive C R hR hC w hw
  have hw0 : 0 < w := by linarith
  have hnn : ∀ (p : ℝ) (v : Site l → ℂ), 0 ≤ ∑ a, c a ^ (1 - p / 2) * ‖v a‖ ^ p := fun p v =>
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hX : ∀ (p : ℝ) (v : Site l → ℂ), 0 ≤ wNorm p c v := fun p v =>
    Real.rpow_nonneg (hnn p v) _
  -- `‖Cv‖² = |Im ⟨v, Cv⟩| ≤ t‖v‖²`
  have hCv : ∀ v : Site l → ℂ, ∑ a, ‖(C *ᵥ v) a‖ ^ 2 ≤ t * wNorm (4 / 3) c v ^ 2 := by
    intro v
    set z := C *ᵥ v with hz
    have hu : IsUnit (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)).det := by
      simpa using tsEvent_herm_unit hR (w := 1) one_ne_zero
    have hv : v = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ z := by
      rw [hz, hC, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have e1 : (star v ⬝ᵥ z).im = ∑ a, ‖z a‖ ^ 2 := by
      have h0 : (star z ⬝ᵥ (R *ᵥ z)).im = 0 := hR.im_star_dotProduct_mulVec_self z
      have h1 : star v ⬝ᵥ z = star z ⬝ᵥ (R *ᵥ z) + Complex.I * (star z ⬝ᵥ z) := by
        conv_lhs => rw [hv]
        rw [star_mulVec, ← dotProduct_mulVec, conjTranspose_sub, hR.eq, conjTranspose_smul,
          conjTranspose_one, Complex.star_def, Complex.conj_I, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      rw [h1, Complex.add_im, h0, twt_self, Complex.I_mul_im, Complex.ofReal_re, zero_add]
    calc ∑ a, ‖z a‖ ^ 2 = (star v ⬝ᵥ z).im := e1.symm
      _ ≤ ‖star v ⬝ᵥ z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      _ ≤ wNorm (4 / 3) c v * wNorm 4 c z := twt_holder c hc v z
      _ ≤ wNorm (4 / 3) c v * (t * wNorm (4 / 3) c v) := mul_le_mul_of_nonneg_left (h v) (hX _ _)
      _ = t * wNorm (4 / 3) c v ^ 2 := by ring
  intro x
  set y := passiveN C w *ᵥ x with hy
  set W := wNorm 4 c y with hW
  have hW0 : 0 ≤ W := hX _ _
  rcases hW0.eq_or_lt with h0 | hWpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hw0.le ht) (hX _ _)
  -- the dual vector `u = c⁻¹|y|²y`
  set S := ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) with hS
  have hS0 : 0 ≤ S := hnn 4 y
  have hWS : W = S ^ (1 / 4 : ℝ) := rfl
  have hW4 : W ^ 4 = S := by
    rw [hWS, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have hterm : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖y a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖y a‖ ^ 4 := by
    intro a
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set u : Site l → ℂ := fun a => (((c a)⁻¹ * ‖y a‖ ^ 2 : ℝ) : ℂ) * y a with hu
  have hun : ∀ a, ‖u a‖ = (c a)⁻¹ * ‖y a‖ ^ 3 := by
    intro a
    have : 0 ≤ (c a)⁻¹ * ‖y a‖ ^ 2 := mul_nonneg (inv_nonneg.2 (hc a).le) (sq_nonneg _)
    rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]
    ring
  have huW : wNorm (4 / 3) c u = W ^ 3 := by
    have e : ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖u a‖ ^ (4 / 3 : ℝ) = S := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hterm, hun, Real.mul_rpow (inv_nonneg.2 (hc a).le) (by positivity),
        ← Real.rpow_natCast (‖y a‖) 3, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_neg_one,
        ← Real.rpow_mul (hc a).le, ← mul_assoc, ← Real.rpow_add (hc a),
        ← Real.rpow_natCast (‖y a‖) 4]
      norm_num
    rw [wNorm, e, hWS, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have hpair : ‖star u ⬝ᵥ y‖ = W ^ 4 := by
    have e : star u ⬝ᵥ y = ((S : ℝ) : ℂ) := by
      rw [hS, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hterm, Pi.star_apply, hu, Complex.star_def, map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.conj_mul']
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0, hW4]
  have hform : ‖star u ⬝ᵥ y‖ ^ 2 ≤
      w ^ 2 * ((t * wNorm (4 / 3) c u ^ 2) * (t * wNorm (4 / 3) c x ^ 2)) := by
    have e : star u ⬝ᵥ y = (w : ℂ) * (star (G *ᵥ u) ⬝ᵥ (G *ᵥ x)) := by
      rw [hy, hN, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, twt_gram]
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_left ((twt_dot _ _).trans ?_) (sq_nonneg _)
    exact mul_le_mul ((hG u).trans (hCv u)) ((hG x).trans (hCv x))
      (Finset.sum_nonneg fun a _ => sq_nonneg _) (mul_nonneg ht (sq_nonneg _))
  rw [hpair, huW] at hform
  have hX0 := hX (4 / 3) x
  have h6 : W ^ 2 * W ^ 6 ≤ (w * t * wNorm (4 / 3) c x) ^ 2 * W ^ 6 := by
    calc W ^ 2 * W ^ 6 = (W ^ 4) ^ 2 := by ring
      _ ≤ _ := hform
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hW0 (mul_nonneg (mul_nonneg hw0.le ht) hX0) two_ne_zero).mp
    (le_of_mul_le_mul_right h6 (by positivity))

/-! ### The diagonal of the passive inverse -/

/-- The Ward bound: for a Hermitian `H` and a diagonal `D` with `Im D_z ≥ c > 0`,
`Im (H − D)⁻¹_{xx} ≤ 1/c`. -/
private theorem twt_ward (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian) (D : Site l → ℂ)
    (c : ℝ) (hc : 0 < c) (hD : ∀ z, c ≤ (D z).im) (hdet : IsUnit (H - diagonal D).det)
    (x : Site l) : ((H - diagonal D)⁻¹ x x).im ≤ 1 / c := by
  set G := (H - diagonal D)⁻¹ with hGdef
  have hG : (H - diagonal D) * G = 1 := Matrix.mul_nonsing_inv _ hdet
  have hw := Anderson2D.Ward.weighted_column hH hG x
  have h1 : c * ‖G x x‖ ^ 2 ≤ (G x x).im := by
    rw [hw]
    calc c * ‖G x x‖ ^ 2 ≤ (D x).im * ‖G x x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hD x) (sq_nonneg _)
      _ ≤ ∑ z, (D z).im * ‖G z x‖ ^ 2 :=
          Finset.single_le_sum (f := fun z => (D z).im * ‖G z x‖ ^ 2)
            (fun z _ => mul_nonneg (hc.le.trans (hD z)) (sq_nonneg _)) (Finset.mem_univ x)
  have h2 : (G x x).im ≤ ‖G x x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rcases le_or_gt (G x x).im 0 with h | h
  · exact h.trans (by positivity)
  · rw [le_div_iff₀ hc]
    have h3 : (G x x).im * (G x x).im ≤ ‖G x x‖ * ‖G x x‖ := mul_le_mul h2 h2 h.le (norm_nonneg _)
    nlinarith

/-- The diagonal estimate of §19.4 at every width `ω ≥ 1`, deterministically: at a positive root
`ν` of `H = A + diag X` with `Im ν ∈ [7Y/8, 9Y/8]`, `|Re ν| ≤ aY`, `Y ≥ c`, given the trial roots
at the dyadic widths `ρ_j = 2^jρ ≤ T` (`j ≥ 1`) with heights `Y_j ∈ [Y/b, bY]`, a diagonal
`|X| ≤ TY` and the free bound `FY` for `TY < u < r₀/2`, the passive inverse
`V_ω = (H − E − ρ[Re ν + iω Im ν])⁻¹` has `Im (V_ω)_{xx} ≤ BY` with `B = B(a, b, c, F, r₀)`. -/
private theorem twt_core (a b c F r₀ : ℝ) (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hF : 0 ≤ F)
    (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ (l : ℕ) [NeZero l] (E ρv Y T : ℝ) (X : Site l → ℝ) (ν : Site l → ℂ),
    0 < ρv → c ≤ Y → 0 < T → IsPositiveRoot (respHam X) E ρv ν →
    (∀ z, 7 / 8 * Y ≤ (ν z).im ∧ (ν z).im ≤ 9 / 8 * Y ∧ |(ν z).re| ≤ a * Y) →
    (∀ j : ℕ, 1 ≤ j → 2 ^ j * ρv ≤ T → ∃ (ν' : Site l → ℂ) (Y' : ℝ),
      Y ≤ b * Y' ∧ Y' ≤ b * Y ∧ IsPositiveRoot (respHam X) E (2 ^ j * ρv) ν' ∧
      ∀ z, 7 / 8 * Y' ≤ (ν' z).im ∧ (ν' z).im ≤ 9 / 8 * Y' ∧ |(ν' z).re| ≤ a * Y') →
    (∀ z, |X z| ≤ T * Y) →
    (∀ u : ℝ, T * Y < u → u < r₀ / 2 → ∀ x,
      ((hopping l - ((E : ℂ) + Complex.I * (u : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im ≤ F * Y) →
    ∀ w : ℝ, 1 ≤ w →
    IsUnit (fieldPencil (respHam X) E ρv
      (fun x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ))).det → ∀ x : Site l,
    ((fieldPencil (respHam X) E ρv
      (fun x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ)))⁻¹ x x).im ≤ B * Y := by
  have hb0 : 0 < b := by linarith
  obtain ⟨K0, hK0d⟩ : ∃ K : ℝ, K = 9 / 4 / (7 / 8) * (1 + 9 / 8 / (7 / 8)) ^ 2 * (9 / 8) := ⟨_, rfl⟩
  obtain ⟨κm, hκm⟩ : ∃ K : ℝ, K = 7 / (8 * b) := ⟨_, rfl⟩
  obtain ⟨κp, hκp⟩ : ∃ K : ℝ, K = 9 / 4 * b := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ K : ℝ, K = (2 + b) * (a + 9 / 8) := ⟨_, rfl⟩
  obtain ⟨K1, hK1d⟩ : ∃ K : ℝ, K = κp / κm * (1 + δ / κm) ^ 2 * (9 / 8 * b) := ⟨_, rfl⟩
  obtain ⟨K2, hK2d⟩ : ∃ K : ℝ, K = 9 / 8 / (7 / 8) * (1 + (a + 9 / 8) / (7 / 8)) ^ 2 * F := ⟨_, rfl⟩
  obtain ⟨K3, hK3d⟩ : ∃ K : ℝ, K = 16 / (7 * r₀ * c) := ⟨_, rfl⟩
  have hκm0 : 0 < κm := by rw [hκm]; positivity
  have hκp0 : 0 < κp := by rw [hκp]; positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hK0 : 0 < K0 := by rw [hK0d]; norm_num
  have hK1 : 0 ≤ K1 := by rw [hK1d]; positivity
  have hK2 : 0 ≤ K2 := by rw [hK2d]; positivity
  have hK3 : 0 ≤ K3 := by rw [hK3d]; positivity
  refine ⟨K0 + K1 + K2 + K3, by linarith, ?_⟩
  intro l _ E ρv Y T X ν hρv hYc hT hroot hν htrial hX hfree w hw hdet x
  have hY0 : 0 < Y := by linarith
  have hB : ∀ K : ℝ, K ≤ K0 + K1 + K2 + K3 → K * Y ≤ (K0 + K1 + K2 + K3) * Y := fun K hK =>
    mul_le_mul_of_nonneg_right hK hY0.le
  set νw : Site l → ℂ := fun x => ((ν x).re : ℂ) + Complex.I * ((w * (ν x).im : ℝ) : ℂ)
    with hνw
  have hH : (respHam X).IsHermitian := gen_herm X
  have hw0 : 0 < w := by linarith
  set Da : Site l → ℂ := fun z => (E : ℂ) + (ρv : ℂ) * νw z with hDa
  have hDa_im : ∀ z, (Da z).im = w * ρv * (ν z).im := fun z => by
    simp only [hDa, hνw, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul, mul_zero, add_zero]
    ring
  have hνw_norm : ∀ z, ‖νw z‖ ≤ w * ((a + 9 / 8) * Y) := fun z => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : (νw z).re = (ν z).re := by simp [hνw]
    have him : (νw z).im = w * (ν z).im := by simp [hνw]
    obtain ⟨h1, h2, h3⟩ := hν z
    rw [hre, him, abs_mul, abs_of_pos hw0, abs_of_pos (show 0 < (ν z).im by linarith)]
    have e1 := mul_le_mul_of_nonneg_left h2 hw0.le
    have e2 : a * Y ≤ w * (a * Y) := le_mul_of_one_le_left (by positivity) hw
    linarith
  have hpen := root_pencil_eq (respHam X) E ρv νw
  rw [hpen] at hdet ⊢
  by_cases hbig : r₀ / 2 ≤ w * ρv * Y
  · -- widths with `u ≥ r₀/2`: the Ward bound
    have hc' : 0 < 7 / 8 * (w * ρv * Y) := by positivity
    have hle := twt_ward (respHam X) hH Da (7 / 8 * (w * ρv * Y)) hc' (fun z => by
      rw [hDa_im]
      have := mul_le_mul_of_nonneg_left (hν z).1 (show 0 ≤ w * ρv by positivity)
      linarith) hdet x
    have h1 : 1 / (7 / 8 * (w * ρv * Y)) ≤ K3 * c := by
      rw [hK3d, show 16 / (7 * r₀ * c) * c = 16 / (7 * r₀) by field_simp,
        div_le_div_iff₀ hc' (by positivity)]
      linarith
    exact (hle.trans (h1.trans (mul_le_mul_of_nonneg_left hYc hK3))).trans (hB K3 (by linarith))
  push Not at hbig
  by_cases hdy : w * ρv ≤ T
  · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hw (one_lt_two : (1 : ℝ) < 2)
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · -- `1 ≤ ω < 2`: compare with the pencil `ρ[ν]` itself
      subst hj0
      simp only [pow_zero, zero_add, pow_one] at hj1 hj2
      set u := ρv * Y with hu
      have hu0 : 0 < u := by positivity
      set Db : Site l → ℂ := fun z => (E : ℂ) + (ρv : ℂ) * ν z with hDb
      have hlo : ∀ z, 7 / 8 * u ≤ ρv * (ν z).im := fun z => by
        have := mul_le_mul_of_nonneg_left (hν z).1 hρv.le
        rw [hu]
        linarith
      have hhi : ∀ z, ρv * (ν z).im ≤ 9 / 8 * u := fun z => by
        have := mul_le_mul_of_nonneg_left (hν z).2.1 hρv.le
        rw [hu]
        linarith
      have ha' : ∀ z, 7 / 8 * u ≤ (Da z).im ∧ (Da z).im ≤ 9 / 4 * u := fun z => by
        rw [hDa_im, mul_assoc]
        have h1 := hlo z
        have h2 := hhi z
        constructor <;> nlinarith
      have hb' : ∀ z, 7 / 8 * u ≤ (Db z).im ∧ (Db z).im ≤ 9 / 4 * u := fun z => by
        have e : (Db z).im = ρv * (ν z).im := by simp [hDb]
        rw [e]
        exact ⟨hlo z, (hhi z).trans (by linarith)⟩
      have hd : ∀ z, ‖Da z - Db z‖ ≤ 9 / 8 * u := fun z => by
        have e : Da z - Db z = (((w - 1) * (ρv * (ν z).im) : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [hDa, hDb, hνw]
          · simp [hDa, hDb, hνw]
            ring
        rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hlo z
        have h2 := hhi z
        rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
        nlinarith
      obtain ⟨-, -, hcol⟩ := passive_column (respHam X) hH Da Db u (7 / 8) (9 / 4) (9 / 8) hu0
        (by norm_num) ha' hb' hd x
      have hGb : ((respHam X - diagonal Db)⁻¹ x x).im = (ν x).im := by
        rw [hDb, ← root_pencil_eq, ← hroot.2.1 x]
      rw [hGb] at hcol
      refine hcol.trans (le_trans ?_ (hB K0 (by linarith)))
      rw [hK0d, mul_assoc _ (9 / 8 : ℝ) Y]
      exact mul_le_mul_of_nonneg_left (hν x).2.1 (by norm_num)
    · -- a trial `j ≥ 1`: compare with the trial pencil `ρ_j[ν^{(j)}]`
      have hjρ : 2 ^ j * ρv ≤ T := le_trans (mul_le_mul_of_nonneg_right hj1 hρv.le) hdy
      obtain ⟨ν', Y', hY'1, hY'2, hroot', hν'⟩ := htrial j hjpos hjρ
      set p : ℝ := 2 ^ j with hp_def
      have hp0 : 0 < p := by positivity
      have hw2 : w < 2 * p := by rw [hp_def, ← pow_succ']; exact hj2
      have hY'0 : 0 < Y' := by
        by_contra hneg
        have := mul_nonpos_of_nonneg_of_nonpos hb0.le (not_lt.mp hneg)
        linarith
      set u := p * ρv * Y with hu
      have hpρ : 0 < p * ρv := by positivity
      have hu0 : 0 < u := by positivity
      set Db : Site l → ℂ := fun z => (E : ℂ) + ((p * ρv : ℝ) : ℂ) * ν' z with hDb
      have hκm1 : κm ≤ 7 / 8 := by
        rw [hκm, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hκmY : κm * Y ≤ 7 / 8 * Y' := by
        have h1 : κm * Y ≤ κm * (b * Y') := mul_le_mul_of_nonneg_left hY'1 hκm0.le
        have h2 : κm * (b * Y') = 7 / 8 * Y' := by rw [hκm]; field_simp
        linarith
      have ha' : ∀ z, κm * u ≤ (Da z).im ∧ (Da z).im ≤ κp * u := fun z => by
        rw [hDa_im, hu]
        obtain ⟨h1, h2, -⟩ := hν z
        have hy0 : 0 < (ν z).im := by linarith
        constructor
        · calc κm * (p * ρv * Y) ≤ 7 / 8 * (p * ρv * Y) :=
                mul_le_mul_of_nonneg_right hκm1 (by positivity)
            _ = p * ρv * (7 / 8 * Y) := by ring
            _ ≤ w * ρv * (ν z).im :=
                mul_le_mul (mul_le_mul_of_nonneg_right hj1 hρv.le) h1 (by positivity)
                  (by positivity)
        · calc w * ρv * (ν z).im ≤ 2 * p * ρv * (9 / 8 * Y) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hw2.le hρv.le) h2 hy0.le (by positivity)
            _ = 9 / 4 * (p * ρv * Y) := by ring
            _ ≤ κp * (p * ρv * Y) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [hκp]
                linarith
      have hb' : ∀ z, κm * u ≤ (Db z).im ∧ (Db z).im ≤ κp * u := fun z => by
        have e : (Db z).im = p * ρv * (ν' z).im := by simp [hDb]
        rw [e, hu]
        obtain ⟨h1, h2, -⟩ := hν' z
        constructor
        · calc κm * (p * ρv * Y) = p * ρv * (κm * Y) := by ring
            _ ≤ p * ρv * (ν' z).im := mul_le_mul_of_nonneg_left (hκmY.trans h1) hpρ.le
        · have h3 : (ν' z).im ≤ κp * Y := by
            rw [hκp]
            have : 0 ≤ b * Y := by positivity
            linarith
          calc p * ρv * (ν' z).im ≤ p * ρv * (κp * Y) := mul_le_mul_of_nonneg_left h3 hpρ.le
            _ = κp * (p * ρv * Y) := by ring
      have hd' : ∀ z, ‖Da z - Db z‖ ≤ δ * u := fun z => by
        have e : Da z - Db z = (ρv : ℂ) * νw z - ((p * ρv : ℝ) : ℂ) * ν' z := by
          simp only [hDa, hDb]
          ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hρv, abs_of_pos hpρ]
        have h1 := hνw_norm z
        have h2 : ‖ν' z‖ ≤ (a + 9 / 8) * Y' := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          obtain ⟨h1, h2, h3⟩ := hν' z
          rw [abs_of_pos (by linarith : 0 < (ν' z).im)]
          linarith
        have h3 : ρv * ‖νw z‖ ≤ 2 * (a + 9 / 8) * u := by
          calc ρv * ‖νw z‖ ≤ ρv * (w * ((a + 9 / 8) * Y)) := mul_le_mul_of_nonneg_left h1 hρv.le
            _ ≤ ρv * (2 * p * ((a + 9 / 8) * Y)) := by
                refine mul_le_mul_of_nonneg_left ?_ hρv.le
                exact mul_le_mul_of_nonneg_right hw2.le (by positivity)
            _ = 2 * (a + 9 / 8) * u := by rw [hu]; ring
        have h4 : p * ρv * ‖ν' z‖ ≤ b * (a + 9 / 8) * u := by
          calc p * ρv * ‖ν' z‖ ≤ p * ρv * ((a + 9 / 8) * (b * Y)) := by
                refine mul_le_mul_of_nonneg_left (h2.trans ?_) hpρ.le
                exact mul_le_mul_of_nonneg_left hY'2 (by positivity)
            _ = b * (a + 9 / 8) * u := by rw [hu]; ring
        rw [hδ]
        linarith
      obtain ⟨-, -, hcol⟩ := passive_column (respHam X) hH Da Db u κm κp δ hu0 hκm0 ha' hb' hd' x
      have hGb : ((respHam X - diagonal Db)⁻¹ x x).im = (ν' x).im := by
        rw [hDb, ← root_pencil_eq, ← hroot'.2.1 x]
      rw [hGb] at hcol
      have hν'x : (ν' x).im ≤ 9 / 8 * b * Y := by
        have := (hν' x).2.1
        linarith
      refine hcol.trans (le_trans ?_ (hB K1 (by linarith)))
      rw [hK1d, mul_assoc _ (9 / 8 * b) Y]
      exact mul_le_mul_of_nonneg_left hν'x (by positivity)
  · -- the free range `ωρ > T`: compare with `(A − E − iu)⁻¹`
    push Not at hdy
    set u := w * ρv * Y with hu
    have hu0 : 0 < u := by positivity
    have huT : T * Y < u := by rw [hu]; exact mul_lt_mul_of_pos_right hdy hY0
    set Da' : Site l → ℂ := fun z => Da z - (X z : ℂ) with hDa'
    set Db : Site l → ℂ := fun _ => (E : ℂ) + Complex.I * (u : ℂ) with hDb
    have hrw : respHam X - diagonal Da = hopping l - diagonal Da' := by
      ext a b
      simp only [respHam, hDa', Matrix.sub_apply, Matrix.add_apply, diagonal_apply]
      split_ifs <;> ring
    have hrw2 : hopping l - ((E : ℂ) + Complex.I * (u : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
        hopping l - diagonal Db := by
      ext a b
      simp only [hDb, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, diagonal_apply,
        smul_eq_mul]
      split_ifs <;> ring
    have hDa'_im : ∀ z, (Da' z).im = w * ρv * (ν z).im := fun z => by
      simp only [hDa', Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hDa_im z
    have hwρ : 0 < w * ρv := by positivity
    have ha' : ∀ z, 7 / 8 * u ≤ (Da' z).im ∧ (Da' z).im ≤ 9 / 8 * u := fun z => by
      rw [hDa'_im, hu]
      obtain ⟨h1, h2, -⟩ := hν z
      have h1' := mul_le_mul_of_nonneg_left h1 hwρ.le
      have h2' := mul_le_mul_of_nonneg_left h2 hwρ.le
      constructor <;> linarith
    have hb' : ∀ z, 7 / 8 * u ≤ (Db z).im ∧ (Db z).im ≤ 9 / 8 * u := fun z => by
      have e : (Db z).im = u := by simp [hDb]
      rw [e]
      constructor <;> linarith
    have hd' : ∀ z, ‖Da' z - Db z‖ ≤ (a + 9 / 8) * u := fun z => by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hre : (Da' z - Db z).re = ρv * (ν z).re - X z := by
        change ((E : ℂ) + (ρv : ℂ) * νw z - (X z : ℂ) - ((E : ℂ) + Complex.I * (u : ℂ))).re = _
        simp only [hνw, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have him : (Da' z - Db z).im = w * ρv * ((ν z).im - Y) := by
        rw [Complex.sub_im, hDa'_im]
        simp only [hDb, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, hu]
        ring
      rw [hre, him]
      obtain ⟨h1, h2, h3⟩ := hν z
      have e1 : |ρv * (ν z).re - X z| ≤ ρv * (a * Y) + T * Y := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hX z))
        rw [abs_mul, abs_of_pos hρv]
        exact mul_le_mul_of_nonneg_left h3 hρv.le
      have e2 : |w * ρv * ((ν z).im - Y)| ≤ w * ρv * (Y / 8) := by
        rw [abs_mul, abs_of_pos hwρ]
        refine mul_le_mul_of_nonneg_left ?_ hwρ.le
        rw [abs_le]
        constructor <;> linarith
      have e3 : ρv * (a * Y) ≤ a * u := by
        have : ρv * (a * Y) ≤ w * (ρv * (a * Y)) := le_mul_of_one_le_left (by positivity) hw
        rw [hu]
        linarith
      have e5 : w * ρv * (Y / 8) = u / 8 := by rw [hu]; ring
      linarith
    obtain ⟨-, -, hcol⟩ := passive_column (hopping l) hopping_isHermitian Da' Db u (7 / 8) (9 / 8)
      (a + 9 / 8) hu0 (by norm_num) ha' hb' hd' x
    have hfr := hfree u huT hbig x
    rw [hrw2] at hfr
    rw [hrw]
    refine hcol.trans (le_trans ?_ (hB K2 (by linarith)))
    rw [hK2d, mul_assoc _ F Y]
    exact mul_le_mul_of_nonneg_left hfr (by positivity)

/-! ### Heights, trial roots and the free diagonal -/

/-- The heights of §1 at the trial sizes: `h_{𝔪'} ≤ h_𝔪 ≤ 2h_{𝔪'}` for `𝔪' ≤ 𝔪` and
`1/𝔪' ≤ |E|`. -/
private theorem twt_height {𝔪 𝔪' E : ℝ} (h𝔪' : 0 < 𝔪') (hle : 𝔪' ≤ 𝔪) (hE : 1 / 𝔪' ≤ |E|) :
    heightFn 𝔪' E ≤ heightFn 𝔪 E ∧ heightFn 𝔪 E ≤ 2 * heightFn 𝔪' E := by
  have h𝔪 : 0 < 𝔪 := h𝔪'.trans_le hle
  have hi : 1 / 𝔪 ≤ 1 / 𝔪' := one_div_le_one_div_of_le h𝔪' hle
  have hi0 : 0 < 1 / 𝔪 := by positivity
  have hi0' : 0 < 1 / 𝔪' := by positivity
  have hE0 : 0 < |E| := hi0'.trans_le hE
  have hp : 0 < |E| + 1 / 𝔪 := by linarith
  have hp' : 0 < |E| + 1 / 𝔪' := by linarith
  unfold heightFn
  constructor
  · refine add_le_add_right (max_le_max le_rfl ?_) _
    exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hp (by linarith))
  · have h2 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 2 + Real.log (1 / (|E| + 1 / 𝔪')) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [mul_one_div, div_le_div_iff₀ hp hp']
      linarith
    have hl2 := Real.log_two_lt_d9
    have h3 := le_max_left 0 (Real.log (1 / (|E| + 1 / 𝔪')))
    have h4 := le_max_right 0 (Real.log (1 / (|E| + 1 / 𝔪')))
    have h5 : max 0 (Real.log (1 / (|E| + 1 / 𝔪))) ≤
        1 + max 0 (Real.log (1 / (|E| + 1 / 𝔪'))) := max_le (by linarith) (by linarith)
    linarith

/-- The size of the logarithmic root of Lemma 2: `‖m_log(z)‖ ≤ (|log(16/|z|)| + π)/(2π)`. -/
private theorem twt_logRoot_norm (z : ℂ) :
    ‖logRoot z‖ ≤ (|Real.log (16 / ‖z‖)| + Real.pi) / (2 * Real.pi) := by
  unfold logRoot
  have hpi := Real.pi_pos
  have hn : ‖Complex.I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpi]
  have hw : ‖(16 : ℂ) / (-Complex.I * z)‖ = 16 / ‖z‖ := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
  rw [norm_mul, hn]
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (16 / (-Complex.I * z)))
  rw [Complex.log_re, Complex.log_im, hw] at h1
  have h2 := Complex.abs_arg_le_pi (16 / (-Complex.I * z))
  calc 1 / (2 * Real.pi) * ‖Complex.log (16 / (-Complex.I * z))‖ ≤
        1 / (2 * Real.pi) * (|Real.log (16 / ‖z‖)| + Real.pi) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
    _ = _ := by ring

/-- The free diagonal of §19.4 at the widths `c𝔪^{−.35} < u < r₀/2`: with `Y ≥ c h(E)`,
`1/𝔪 ≤ |E| ≤ 4 − κ/2` and `l ≥ 𝔪⁴`, `Im (A − E − iu)⁻¹_{xx} ≤ F Y`, by the logarithmic root near
zero and the bounded Cauchy integral away from it. -/
private theorem twt_free (κ c : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) :
    ∃ r₀ F : ℝ, 0 < r₀ ∧ 0 ≤ F ∧ ∀ (l : ℕ) [NeZero l] (𝔪 E Y : ℝ), 1 ≤ 𝔪 → 𝔪 ^ 4 ≤ (l : ℝ) →
    1 / 𝔪 ≤ |E| → |E| ≤ 4 - κ / 2 → c * heightFn 𝔪 E ≤ Y →
    ∀ u : ℝ, c * 𝔪 ^ (-(0.35 : ℝ)) < u → u < r₀ / 2 → ∀ x : Site l,
    ((hopping l - ((E : ℂ) + Complex.I * (u : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im ≤ F * Y := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hfd⟩ := passive_freeDiag
  obtain ⟨Cκ, hCκ, hreg⟩ := ts_freeDiag κ r₀ hκ hr₀
  have hpi := Real.pi_gt_three
  have hl16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 8 * Real.pi / c ^ 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ, F₁ = Real.log 16 + |Real.log r₀| + 1 + Real.pi + C₀ * r₀ + g :=
    ⟨_, rfl⟩
  have hF₁0 : 0 < F₁ := by
    rw [hF₁]
    have := abs_nonneg (Real.log r₀)
    positivity
  refine ⟨r₀, (F₁ + Cκ + g) / c, hr₀, by positivity, ?_⟩
  intro l _ 𝔪 E Y h𝔪1 hl hE1 hE2 hY u hu hur x
  have h𝔪pos : 0 < 𝔪 := by linarith
  have hh := Defs_one_le_heightFn 𝔪 E
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu
  have hE0 : 0 < |E| := lt_of_lt_of_le (by positivity) hE1
  set z : ℂ := (E : ℂ) + Complex.I * (u : ℂ) with hz
  have hzim : z.im = u := by simp [hz]
  have hzre : z.re = E := by simp [hz]
  -- it suffices to bound the diagonal by a multiple of the height
  have hfin : ∀ v : ℝ, v ≤ (F₁ + Cκ + g) * heightFn 𝔪 E → v ≤ (F₁ + Cκ + g) / c * Y := by
    intro v hv
    refine hv.trans ?_
    calc (F₁ + Cκ + g) * heightFn 𝔪 E = (F₁ + Cκ + g) / c * (c * heightFn 𝔪 E) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hY (by positivity)
  -- the grid term
  have hgrid : 8 * Real.pi / (l * u ^ 2) ≤ g := by
    have hT2 : c ^ 2 * 𝔪 ^ (-(0.7 : ℝ)) ≤ u ^ 2 := by
      have e : c ^ 2 * 𝔪 ^ (-(0.7 : ℝ)) = (c * 𝔪 ^ (-(0.35 : ℝ))) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (𝔪 ^ (-(0.35 : ℝ))), ← Real.rpow_mul h𝔪pos.le]
        norm_num
      rw [e]
      exact pow_le_pow_left₀ (by positivity) hu.le 2
    have h4 : 𝔪 ^ (4 : ℝ) * 𝔪 ^ (-(0.7 : ℝ)) = 𝔪 ^ (3.3 : ℝ) := by
      rw [← Real.rpow_add h𝔪pos]
      norm_num
    have h33 : 1 ≤ 𝔪 ^ (3.3 : ℝ) := Real.one_le_rpow h𝔪1 (by norm_num)
    have hl4' : 𝔪 ^ (4 : ℝ) ≤ (l : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hl
    have hlu : c ^ 2 ≤ (l : ℝ) * u ^ 2 := by
      calc c ^ 2 = c ^ 2 * 1 := (mul_one _).symm
        _ ≤ c ^ 2 * (𝔪 ^ (4 : ℝ) * 𝔪 ^ (-(0.7 : ℝ))) := by
            rw [h4]
            exact mul_le_mul_of_nonneg_left h33 (by positivity)
        _ = 𝔪 ^ (4 : ℝ) * (c ^ 2 * 𝔪 ^ (-(0.7 : ℝ))) := by ring
        _ ≤ (l : ℝ) * u ^ 2 := mul_le_mul hl4' hT2 (by positivity) (Nat.cast_nonneg _)
    rw [hg]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlu
  by_cases hnz : |E| ≤ r₀ / 2
  · -- near zero: the logarithmic root
    have hzn : ‖z‖ ≤ r₀ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      linarith
    have hzE : |E| ≤ ‖z‖ := by
      rw [← hzre]
      exact Complex.abs_re_le_norm z
    have hz0 : 0 < ‖z‖ := hE0.trans_le hzE
    obtain ⟨-, hb⟩ := hfd l z (by rw [hzim]; exact hu0) hzn
    have hbx := hb x
    rw [hzim] at hbx
    have hlz1 : Real.log ‖z‖ ≤ |Real.log r₀| := (Real.log_le_log hz0 hzn).trans (le_abs_self _)
    have hlz2 : -(heightFn 𝔪 E) ≤ Real.log ‖z‖ := by
      refine le_trans ?_ (Real.log_le_log hE0 hzE)
      have h1 : Real.log (1 / |E|) ≤ Real.log 2 + Real.log (1 / (|E| + 1 / 𝔪)) := by
        rw [← Real.log_mul two_ne_zero (by positivity)]
        refine Real.log_le_log (by positivity) ?_
        rw [mul_one_div, div_le_div_iff₀ hE0 (by positivity)]
        linarith
      rw [one_div, Real.log_inv] at h1
      have h2 := le_max_right 0 (Real.log (1 / (|E| + 1 / 𝔪)))
      have hl2 := Real.log_two_lt_d9
      unfold heightFn
      linarith
    have hlog16 : |Real.log (16 / ‖z‖)| ≤ Real.log 16 + |Real.log r₀| + heightFn 𝔪 E := by
      rw [Real.log_div (by norm_num) hz0.ne', abs_le]
      have := abs_nonneg (Real.log r₀)
      constructor <;> linarith
    have hlr : ‖logRoot z‖ ≤ Real.log 16 + |Real.log r₀| + heightFn 𝔪 E + Real.pi := by
      refine (twt_logRoot_norm z).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h0 := abs_nonneg (Real.log r₀)
      have h1 : 0 ≤ Real.log 16 + |Real.log r₀| + heightFn 𝔪 E + Real.pi := by linarith
      nlinarith
    have hCz : C₀ * ‖z‖ ≤ C₀ * r₀ := mul_le_mul_of_nonneg_left hzn hC₀.le
    refine hfin _ (hbx.trans ?_)
    have hF₁h : F₁ ≤ F₁ * heightFn 𝔪 E - (heightFn 𝔪 E - 1) := by
      have : 1 ≤ F₁ := by
        rw [hF₁]
        have := abs_nonneg (Real.log r₀)
        have : 0 ≤ C₀ * r₀ := by positivity
        linarith
      nlinarith
    have hrest : 0 ≤ (Cκ + g) * heightFn 𝔪 E := by positivity
    rw [hF₁] at hF₁h ⊢
    linarith
  · -- away from zero: the bounded Cauchy integral
    push Not at hnz
    obtain ⟨-, hb⟩ := hreg l z (by rw [hzim]; exact hu0) (by rw [hzim]; linarith)
      (by rw [hzre]; exact hnz.le) (by rw [hzre]; exact hE2)
    have hbx := hb x
    rw [hzim] at hbx
    refine hfin _ (hbx.trans ?_)
    have h1 : Cκ + g ≤ (Cκ + g) * heightFn 𝔪 E := le_mul_of_one_le_right (by positivity) hh
    have h2 : 0 ≤ F₁ * heightFn 𝔪 E := by positivity
    linarith

/-- The free root at every trial size `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪` of §19.4 exists on the transition
window. -/
private theorem twt_trialRoot (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], Even L →
    𝔪 ^ 7 ≤ (L : ℝ) → ∀ E : ℝ, 𝔪 ^ (-(0.003 : ℝ)) / 4 ≤ |E| → |E| ≤ 4 - κ / 2 →
    ∃ m' : ℂ, FreeRoot L E (1 / 𝔪') m' := by
  obtain ⟨e₀, _, _, 𝔪₁, he₀, -, -, hz⟩ := zero_root
  obtain ⟨_, _, 𝔪₂, -, -, hr⟩ := reg_root κ e₀ hκ he₀
  refine ⟨max 𝔪₁ (max 𝔪₂ 1 ^ 3), ?_⟩
  intro 𝔪 h𝔪 𝔪' h1 h2 L _ hev hL E hE1 hE2
  by_cases hnz : |E| ≤ e₀
  · exact (hz 𝔪 ((le_max_left _ _).trans h𝔪) 𝔪' h1 h2 L hev hL E hE1 hnz).1.exists
  · have hR1 : (1 : ℝ) ≤ max 𝔪₂ 1 := le_max_right _ _
    have hRm : max 𝔪₂ 1 ^ 3 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
    have h𝔪1 : 1 ≤ 𝔪 := (one_le_pow₀ hR1).trans hRm
    have hR : max 𝔪₂ 1 ≤ 𝔪 ^ (1 / 3 : ℝ) := by
      have e : max 𝔪₂ 1 = (max 𝔪₂ 1 ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [e]
      exact Real.rpow_le_rpow (by positivity) hRm (by norm_num)
    have h𝔪'0 : 0 ≤ 𝔪' := by linarith [hR.trans h1]
    have hL4 : 𝔪' ^ 4 ≤ (L : ℝ) := (pow_le_pow_left₀ h𝔪'0 h2 4).trans
      ((pow_le_pow_right₀ h𝔪1 (by norm_num : 4 ≤ 7)).trans hL)
    exact (hr 𝔪' ((le_max_left _ _).trans (hR.trans h1)) L hev hL4 E
      (by linarith [not_le.mp hnz]) hE2).1.exists

/-! ### The four bounds at a state -/

/-- At a positive root of (4.2) the data of §13 give a positive root of `YH`, `YE`. -/
private theorem twt_scaled {E γ Y : ℝ} (hY : 0 < Y) {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    ((Y : ℂ) • respHam q.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam q.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β (clData E γ Y q ν).ν ∧
      (clData E γ Y q ν).G = (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E)
        (clData E γ Y q ν).β (clData E γ Y q ν).ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hr
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν = (Y : ℂ) • fieldPencil (respHam q.1) E (remVar γ q.2) ν := by
    change fieldPencil _ (Y * E) (Y ^ 2 * remVar γ q.2) (fun x => ν x / (Y : ℂ)) = _
    ext x z
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp [fieldPencil, h]
  have hinv : (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν)⁻¹ = (clData E γ Y q ν).G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_,
    ⟨?_, fun x => ?_, fun x => ?_⟩, hinv.symm⟩
  · simp [Complex.mul_im, gen_real q.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam q.1) E (remVar γ q.2) ν)⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The mixed norms are monotone in the bound. -/
private theorem twt_mix_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (h : MixLe c M s) (hst : s ≤ t) : MixLe c M t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (Real.rpow_nonneg
    (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- The end of §19.4 at a state of time `s ≤ s₀` and height `Y ≥ c` with
`J ≤ 𝔟^{.0032}e^{7s}` and `(N_ω)_{xx} ≤ AKc_x` for every `ω ≥ 1`: for large `𝔪`,
`‖C‖_mix ≤ 𝔪^{.334}` by (13.8), `‖N_ω‖_mix ≤ 𝔪^{.445}` by splitting at `ω = 𝔪^{.1105}`, and the
diagonal bounds with any constant above `max(√A, 371A)`. -/
private theorem twt_clauses (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ,
    𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → ∀ (l : ℕ) [NeZero l] (E Y s : ℝ) (X : Site l → ℝ)
      (ν : Site l → ℂ), c ≤ Y → s ≤ dExp * Real.log 𝔟 →
    IsPositiveRoot (respHam X) E (remVar (1 / 𝔪) s) ν →
    (clData E (1 / 𝔪) Y (X, s) ν).J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s) →
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (clData E (1 / 𝔪) Y (X, s) ν).C w x x).re ≤
      A * ((clData E (1 / 𝔪) Y (X, s) ν).m * (clData E (1 / 𝔪) Y (X, s) ν).mass x)) →
    ∀ Ca : ℝ, max (Real.sqrt A) (371 * A) ≤ Ca →
    MixLe (clData E (1 / 𝔪) Y (X, s) ν).mass (clData E (1 / 𝔪) Y (X, s) ν).C
        (𝔪 ^ (0.334 : ℝ)) ∧
      (∀ w : ℝ, 1 ≤ w → MixLe (clData E (1 / 𝔪) Y (X, s) ν).mass
        (passiveN (clData E (1 / 𝔪) Y (X, s) ν).C w) (𝔪 ^ (0.445 : ℝ))) ∧
      (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (clData E (1 / 𝔪) Y (X, s) ν).C w x x).re /
        ((clData E (1 / 𝔪) Y (X, s) ν).m * (clData E (1 / 𝔪) Y (X, s) ν).mass x) ≤ Ca) ∧
      ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ))
        ((clData E (1 / 𝔪) Y (X, s) ν).Cᴴ * (clData E (1 / 𝔪) Y (X, s) ν).C) x x).re ≤
          Ca * (clData E (1 / 𝔪) Y (X, s) ν).m * (clData E (1 / 𝔪) Y (X, s) ν).mass x := by
  obtain ⟨CM, hCM, hmix⟩ := cl_mixed
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = max (Real.sqrt A) (371 * A) := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := hCw ▸ (Real.sqrt_nonneg A).trans (le_max_left _ _)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 0.0032 + 7 * dExp := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; norm_num [dExp]
  have hq1 : q ≤ 0.0033 := by rw [hq]; norm_num [dExp]
  have hev : ∀ᶠ 𝔪 : ℝ in Filter.atTop, 1 ≤ 𝔪 ∧
      CM * (1 / c) ^ (1 / 3 : ℝ) * 2 ≤ 𝔪 ^ (0.334 - 1 / 3 - q / 6 : ℝ) ∧
      Cw ^ 2 / c ≤ 𝔪 ^ (0.0005 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_rpow_atTop (show (0 : ℝ) < 0.334 - 1 / 3 - q / 6 by
        linarith [show (0.0033 : ℝ) / 6 < 0.334 - 1 / 3 by norm_num])).eventually_ge_atTop _,
      (tendsto_rpow_atTop (show (0 : ℝ) < 0.0005 by norm_num)).eventually_ge_atTop _]
      with 𝔪 a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨𝔪₀, h𝔪₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 l _ E Y s X ν hY hs hroot hJ hdiag Ca hCa
  obtain ⟨h𝔪1, hrow1, hrow3⟩ := h𝔪₀ 𝔪 h𝔪
  have h𝔪pos : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨hm0, hmass, ⟨R, hR, hC⟩, -⟩ := passive_entry E (1 / 𝔪) Y s X ν hγ hY0 hroot
  obtain ⟨hH, hHr, hroot', hG⟩ := twt_scaled (q := (X, s)) hY0 hroot
  set d := clData E (1 / 𝔪) Y (X, s) ν with hd
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar (1 / 𝔪) s
    unfold remVar
    positivity
  have hc' : ∀ x, 0 < d.mass x := fun x => (hmass x).1
  have hKle : d.m ≤ 1 / c * 𝔪 := by
    change 1 / (1 / 𝔪 * Y) ≤ 1 / c * 𝔪
    rw [show 1 / (1 / 𝔪 * Y) = 1 / Y * 𝔪 by field_simp]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc hY) h𝔪pos.le
  -- the first mixed bound
  have hM := (hmix l _ _ d hH hHr hβ hm0 hroot' hG).2
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc' b).le (by simp)) (sq_nonneg _)
  have hJle : d.J 0 ≤ 2 * 𝔪 ^ q := by
    have h1 : Real.exp (7 * s) ≤ 𝔟 ^ (7 * dExp) := by
      rw [Real.rpow_def_of_pos h𝔟]
      exact Real.exp_le_exp.mpr (by linarith)
    calc d.J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (7 * dExp) :=
          hJ.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = 𝔟 ^ q := by rw [← Real.rpow_add h𝔟, hq]
      _ ≤ (2 * 𝔪) ^ q := Real.rpow_le_rpow h𝔟.le h𝔟2 hq0.le
      _ = 2 ^ q * 𝔪 ^ q := Real.mul_rpow (by norm_num) h𝔪pos.le
      _ ≤ 2 * 𝔪 ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ q ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
  have hval : CM * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ) ≤ 𝔪 ^ (0.334 : ℝ) := by
    have e1 : Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ) =
        d.m ^ (1 / 3 : ℝ) * d.J 0 ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hJ0 hm0.le, mul_div_assoc', mul_div_right_comm,
        ← Real.rpow_sub hm0]
      norm_num
    have h1 : d.m ^ (1 / 3 : ℝ) ≤ (1 / c) ^ (1 / 3 : ℝ) * 𝔪 ^ (1 / 3 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) h𝔪pos.le]
      exact Real.rpow_le_rpow hm0.le hKle (by norm_num)
    have h2 : d.J 0 ^ (1 / 6 : ℝ) ≤ 2 * 𝔪 ^ (q / 6) := by
      calc d.J 0 ^ (1 / 6 : ℝ) ≤ (2 * 𝔪 ^ q) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hJ0 hJle (by norm_num)
        _ = 2 ^ (1 / 6 : ℝ) * 𝔪 ^ (q / 6) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul h𝔪pos.le]
            congr 2
            ring
        _ ≤ 2 * 𝔪 ^ (q / 6) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    rw [mul_assoc, e1]
    calc CM * (d.m ^ (1 / 3 : ℝ) * d.J 0 ^ (1 / 6 : ℝ)) ≤
          CM * ((1 / c) ^ (1 / 3 : ℝ) * 𝔪 ^ (1 / 3 : ℝ) * (2 * 𝔪 ^ (q / 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hCM.le
      _ = CM * (1 / c) ^ (1 / 3 : ℝ) * 2 * (𝔪 ^ (1 / 3 : ℝ) * 𝔪 ^ (q / 6)) := by ring
      _ ≤ 𝔪 ^ (0.334 - 1 / 3 - q / 6 : ℝ) * (𝔪 ^ (1 / 3 : ℝ) * 𝔪 ^ (q / 6)) :=
          mul_le_mul_of_nonneg_right hrow1 (by positivity)
      _ = 𝔪 ^ (0.334 : ℝ) := by
          rw [← Real.rpow_add h𝔪pos, ← Real.rpow_add h𝔪pos]
          congr 1
          ring
  have hC1 : MixLe d.mass d.C (𝔪 ^ (0.334 : ℝ)) := twt_mix_mono hc' hM hval
  -- the passive bounds
  have hP := passive_reduce d R hR hC hm0 hc' A hA hdiag
  rw [← hCw] at hP hCa
  refine ⟨hC1, fun w hw => ?_, fun w hw x => (hP w hw x).1.trans hCa, fun x => ?_⟩
  · have hw0 : 0 < w := by linarith
    rcases le_total w (𝔪 ^ (0.1105 : ℝ)) with hsm | hla
    · refine twt_mix_mono hc' (tsWidthTrials_mixN d.C R hR hC d.mass hc' _ (by positivity) hC1 w hw)
        ?_
      calc w * 𝔪 ^ (0.334 : ℝ) ≤ 𝔪 ^ (0.1105 : ℝ) * 𝔪 ^ (0.334 : ℝ) :=
            mul_le_mul_of_nonneg_right hsm (by positivity)
        _ = 𝔪 ^ (0.4445 : ℝ) := by rw [← Real.rpow_add h𝔪pos]; norm_num
        _ ≤ 𝔪 ^ (0.445 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
    · refine twt_mix_mono hc' (hP w hw 0).2.1 ?_
      refine le_of_sq_le_sq ?_ (by positivity)
      have hp : 0 < 𝔪 ^ (0.1105 : ℝ) := by positivity
      rw [mul_pow, Real.sq_sqrt (div_nonneg hm0.le hw0.le)]
      calc Cw ^ 2 * (d.m / w) ≤ Cw ^ 2 * (1 / c * 𝔪 / 𝔪 ^ (0.1105 : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hKle hp hla) (sq_nonneg _)
        _ = Cw ^ 2 / c * 𝔪 ^ (0.8895 : ℝ) := by
            have e : 𝔪 / 𝔪 ^ (0.1105 : ℝ) = 𝔪 ^ (0.8895 : ℝ) := by
              rw [show (0.8895 : ℝ) = 1 - 0.1105 by norm_num, Real.rpow_sub h𝔪pos, Real.rpow_one]
            rw [← e]
            ring
        _ ≤ 𝔪 ^ (0.0005 : ℝ) * 𝔪 ^ (0.8895 : ℝ) :=
            mul_le_mul_of_nonneg_right hrow3 (by positivity)
        _ = (𝔪 ^ (0.445 : ℝ)) ^ 2 := by
            rw [← Real.rpow_add h𝔪pos, ← Real.rpow_natCast (𝔪 ^ (0.445 : ℝ)),
              ← Real.rpow_mul h𝔪pos.le]
            norm_num
  · refine (hP 1 le_rfl x).2.2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa hm0.le) (hc' x).le

/-! ### The probability events -/

/-- The time of node `n` of a grid with `n` steps is its final time. -/
private theorem twt_gridTime {n : ℕ} (g : GridNodes n) : gridTime g n = g.time (Fin.last n) := by
  unfold gridTime
  congr 1
  ext
  simp

/-- The two-sided Gaussian tail: a centered Gaussian of variance `v ≤ V` exceeds `t ≥ 0` in
absolute value with probability at most `2e^{−t²/(2V)}`. -/
private theorem twt_gauss_tail (v : NNReal) (V t : ℝ) (hv : (v : ℝ) ≤ V)
    (ht : 0 ≤ t) :
    gaussianReal 0 v {y | t < |y|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * V)))) := by
  rcases eq_or_ne v 0 with h0 | h0
  · subst h0
    rw [gaussianReal_zero_var, Measure.dirac_apply,
      Set.indicator_of_notMem (by simpa using ht)]
    simp
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.coe_nonneg (Ne.symm (by exact_mod_cast h0))
  set μ := gaussianReal 0 v with hμ
  have hmgf : ∀ a, mgf id μ a = Real.exp (v * a ^ 2 / 2) := by
    intro a
    rw [hμ, mgf_id_gaussianReal]
    simp only [zero_mul, zero_add]
  have ha : 0 ≤ t / v := div_nonneg ht hvpos.le
  have hexp : Real.exp (-(t / v) * t) * Real.exp (v * (t / v) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hexp' : Real.exp (- -(t / v) * -t) * Real.exp (v * (-(t / v)) ^ 2 / 2) =
      Real.exp (-(t ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hup : μ.real {y | t ≤ id y} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) (μ := μ) t ha
      (integrable_exp_mul_gaussianReal (t / v))).trans_eq ?_
    rw [hmgf, hexp]
  have hlo : μ.real {y | id y ≤ -t} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (μ := μ) (t := -(t / v)) (-t)
      (neg_nonpos.2 ha) (integrable_exp_mul_gaussianReal (-(t / v)))).trans_eq ?_
    rw [hmgf, hexp']
  have hsub : {y : ℝ | t < |y|} ⊆ {y | t ≤ id y} ∪ {y | id y ≤ -t} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, id, Set.mem_union] at hy ⊢
    rcases le_or_gt 0 y with h | h
    · left
      rw [abs_of_nonneg h] at hy
      linarith
    · right
      rw [abs_of_neg h] at hy
      linarith
  have hmono : Real.exp (-(t ^ 2 / (2 * v))) ≤ Real.exp (-(t ^ 2 / (2 * V))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
  have he : 0 ≤ Real.exp (-(t ^ 2 / (2 * v))) := (Real.exp_pos _).le
  calc μ {y | t < |y|} ≤ μ ({y | t ≤ id y} ∪ {y | id y ≤ -t}) := measure_mono hsub
    _ ≤ μ {y | t ≤ id y} + μ {y | id y ≤ -t} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {y | t ≤ id y}) + ENNReal.ofReal (μ.real {y | id y ≤ -t}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) +
          ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hup) (ENNReal.ofReal_le_ofReal hlo)
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
        rw [← ENNReal.ofReal_add he he]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- The Gaussian event of §19.4: with `γ = 1/𝔪`, `𝔪 ≥ 1`, side `l ≤ 𝔪^{C_L}` and
`(𝔪^{.2})^{5(2C_L + D_*)}e^{−𝔪^{.2}/2} ≤ 1/4`, the native diagonal at the last node exceeds
`𝔪^{−.4}` at some site with probability at most `𝔪^{−D_*}/2`. -/
private theorem twt_gauss {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {𝔪 CL DS : ℝ}
    (h𝔪1 : 1 ≤ 𝔪) (hlC : (l : ℝ) ≤ 𝔪 ^ CL)
    (hexpb : (𝔪 ^ (0.2 : ℝ)) ^ (5 * (2 * CL + DS)) * Real.exp (-(1 / 2) * 𝔪 ^ (0.2 : ℝ)) ≤
      1 / 4) :
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs |
      ∃ x, 𝔪 ^ (-(0.4 : ℝ)) < |gridX g (1 / 𝔪) n ω x|} ≤ 𝔪 ^ (-DS) / 2 := by
  have h𝔪pos : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hP1 : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set t : ℝ := 𝔪 ^ (-(0.4 : ℝ)) with htdef
  have ht0 : 0 < t := by positivity
  set Gb : Set (GridSpace (Site l) n Ωs) := {ω | ∃ x, t < |gridX g (1 / 𝔪) n ω x|} with hGbdef
  have hmeas : Measurable (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) n ω) := by
    rw [measurable_pi_iff]
    intro x
    unfold gridX
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.mul ((measurable_pi_apply x).comp
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
    · exact measurable_const
  have hset : MeasurableSet {v : Site l → ℝ | ∃ x, t < |v x|} := by
    have e : {v : Site l → ℝ | ∃ x, t < |v x|} = ⋃ x, {v | t < |v x|} := by
      ext v
      simp
    rw [e]
    exact MeasurableSet.iUnion fun x =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply x))
  set v : NNReal := (1 / 𝔪 - remVar (1 / 𝔪) (g.time (Fin.last n))).toNNReal with hvdef
  have hlaw : (gridMeasure P).map (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) n ω) =
      Measure.pi fun _ : Site l => gaussianReal 0 v := gridX_law P g hγ (Fin.last n)
  have h1 : gridMeasure P Gb = (Measure.pi fun _ : Site l => gaussianReal 0 v)
      {v : Site l → ℝ | ∃ x, t < |v x|} := by
    rw [← hlaw, Measure.map_apply hmeas hset]
    rfl
  have hv : (v : ℝ) ≤ 1 / 𝔪 := by
    rw [hvdef, Real.coe_toNNReal']
    refine max_le ?_ hγ.le
    have : 0 ≤ remVar (1 / 𝔪) (g.time (Fin.last n)) := by unfold remVar; positivity
    linarith
  have h2 : (Measure.pi fun _ : Site l => gaussianReal 0 v) {v : Site l → ℝ | ∃ x, t < |v x|} ≤
      ∑ _x : Site l, ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * (1 / 𝔪))))) := by
    have e : {v : Site l → ℝ | ∃ x, t < |v x|} =
        ⋃ x, (Function.eval x) ⁻¹' {y : ℝ | t < |y|} := by
      ext v
      simp
    rw [e]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [(measurePreserving_eval (fun _ : Site l => gaussianReal 0 v) x).measure_preimage
      (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet]
    exact twt_gauss_tail v (1 / 𝔪) t hv ht0.le
  have hcard : Fintype.card (Site l) = l ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h2
  have hexp_eq : t ^ 2 / (2 * (1 / 𝔪)) = 1 / 2 * 𝔪 ^ (0.2 : ℝ) := by
    have e1 : t ^ 2 = 𝔪 ^ (-(0.8 : ℝ)) := by
      rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪pos.le]
      norm_num
    have e2 : 𝔪 ^ (-(0.8 : ℝ)) * 𝔪 = 𝔪 ^ (0.2 : ℝ) := by
      rw [← Real.rpow_add_one h𝔪pos.ne']
      norm_num
    rw [e1]
    field_simp
    linarith [e2]
  rw [hexp_eq] at h2
  have hl2 : ((l : ℝ) ^ 2) ≤ 𝔪 ^ (2 * CL) := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    calc (l : ℝ) ^ 2 ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ hl0 hlC 2
      _ = 𝔪 ^ (2 * CL) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪pos.le]
          norm_num
          ring_nf
  have hpow : (𝔪 ^ (0.2 : ℝ)) ^ (5 * (2 * CL + DS)) = 𝔪 ^ (2 * CL) * 𝔪 ^ DS := by
    rw [← Real.rpow_mul h𝔪pos.le, ← Real.rpow_add h𝔪pos]
    congr 1
    ring
  rw [hpow] at hexpb
  have hDSpos : 0 < 𝔪 ^ DS := by positivity
  have hneg : 𝔪 ^ (-DS) * 𝔪 ^ DS = 1 := by
    rw [← Real.rpow_add h𝔪pos]
    simp
  have hE0 : 0 < Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ))) := Real.exp_pos _
  have key : 𝔪 ^ (2 * CL) * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ))) ≤ 𝔪 ^ (-DS) / 4 := by
    have e : -(1 / 2) * 𝔪 ^ (0.2 : ℝ) = -(1 / 2 * 𝔪 ^ (0.2 : ℝ)) := by ring
    rw [e] at hexpb
    have h3 : 𝔪 ^ (2 * CL) * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ))) =
        𝔪 ^ (-DS) * (𝔪 ^ (2 * CL) * 𝔪 ^ DS * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) := by
      rw [← mul_assoc, ← mul_assoc, mul_comm (𝔪 ^ (-DS)) (𝔪 ^ (2 * CL)), mul_assoc _ (𝔪 ^ (-DS)),
        hneg, mul_one]
    rw [h3]
    have := mul_le_mul_of_nonneg_left hexpb (by positivity : (0 : ℝ) ≤ 𝔪 ^ (-DS))
    linarith
  have hfin : ((l : ℝ) ^ 2) * (2 * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) ≤ 𝔪 ^ (-DS) / 2 := by
    have h4 := mul_le_mul_of_nonneg_right hl2 hE0.le
    calc (l : ℝ) ^ 2 * (2 * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) =
          2 * ((l : ℝ) ^ 2 * Real.exp (-(1 / 2 * 𝔪 ^ (0.2 : ℝ)))) := by ring
      _ ≤ 2 * (𝔪 ^ (-DS) / 4) := by linarith
      _ = 𝔪 ^ (-DS) / 2 := by ring
  rw [Nat.cast_pow] at h2
  have h3 := h1 ▸ h2
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h3.trans ?_)
  rw [show ((l : ENNReal)) ^ 2 = ENNReal.ofReal ((l : ℝ) ^ 2) by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast],
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin

/-- The count of the union bound of §19.4: `N ≤ 3𝔪²` trials of failure `𝔪^{−(D_*+4)}` each and
a Gaussian event of probability `𝔪^{−D_*}/2` add up to at most `𝔪^{−D_*}` for `𝔪 ≥ 3`. -/
private theorem twt_count {𝔪 DS : ℝ} {N : ℕ} (h𝔪3 : 3 ≤ 𝔪) (hNle : (N : ℝ) ≤ 3 * 𝔪 ^ 2) :
    N * 𝔪 ^ (-(DS + 4)) + 𝔪 ^ (-DS) / 2 ≤ 𝔪 ^ (-DS) := by
  have h𝔪pos : 0 < 𝔪 := by linarith
  have e : 𝔪 ^ (-(DS + 4)) = 𝔪 ^ (-DS) * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹ := by
    rw [show -(DS + 4) = -DS + -2 + -2 by ring, Real.rpow_add h𝔪pos, Real.rpow_add h𝔪pos,
      Real.rpow_neg h𝔪pos.le (2 : ℝ), Real.rpow_two]
  have hp : 0 < 𝔪 ^ (-DS) := by positivity
  have h9 : 9 ≤ 𝔪 ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h𝔪3 2
    norm_num at this
    linarith
  have hq : 3 * 𝔪 ^ 2 * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_cancel_right₀ (by positivity : (𝔪 ^ 2) ≠ 0), ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  rw [e]
  have h0 : 0 ≤ (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹ := by positivity
  have h5 := mul_le_mul_of_nonneg_right hNle (mul_nonneg hp.le h0)
  have e3 := mul_le_mul_of_nonneg_left hq hp.le
  calc (N : ℝ) * (𝔪 ^ (-DS) * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹) + 𝔪 ^ (-DS) / 2 =
        N * (𝔪 ^ (-DS) * ((𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹)) + 𝔪 ^ (-DS) / 2 := by ring
    _ ≤ 3 * 𝔪 ^ 2 * (𝔪 ^ (-DS) * ((𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹)) + 𝔪 ^ (-DS) / 2 := by
        linarith
    _ = 𝔪 ^ (-DS) * (3 * 𝔪 ^ 2 * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹) + 𝔪 ^ (-DS) / 2 := by ring
    _ ≤ 𝔪 ^ (-DS) * (1 / 2) + 𝔪 ^ (-DS) / 2 := by linarith
    _ = 𝔪 ^ (-DS) := by ring

/-- A field within `Y/8` of a point `m` with `|m| ≤ CY`, `Y = Im m > 0`, in the units of §13:
`Im ν ∈ [7Y/8, 9Y/8]` and `|Re ν| ≤ (C + 1/8)Y` at every site. -/
private theorem twt_field {C : ℝ} (ν : Site l → ℂ) (m : ℂ) (hY : 0 < m.im) (hm : ‖m‖ ≤ C * m.im)
    (h : supNorm (fun x => ν x / (m.im : ℂ) - m / (m.im : ℂ)) ≤ 1 / 8) (z : Site l) :
    7 / 8 * m.im ≤ (ν z).im ∧ (ν z).im ≤ 9 / 8 * m.im ∧ |(ν z).re| ≤ (C + 1 / 8) * m.im := by
  have hz : ‖ν z / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
    (le_ciSup (Finite.bddAbove_range (fun x => ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖)) z).trans h
  have e : ν z / (m.im : ℂ) - m / (m.im : ℂ) = (ν z - m) / (m.im : ℂ) := by ring
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY, div_le_iff₀ hY] at hz
  have him : |(ν z).im - m.im| ≤ 1 / 8 * m.im := by
    have := Complex.abs_im_le_norm (ν z - m)
    rw [Complex.sub_im] at this
    linarith
  have hr : |(ν z).re - m.re| ≤ 1 / 8 * m.im := by
    have := Complex.abs_re_le_norm (ν z - m)
    rw [Complex.sub_re] at this
    linarith
  have hmr : |m.re| ≤ C * m.im := (Complex.abs_re_le_norm m).trans hm
  have h3 := abs_sub_abs_le_abs_sub (ν z).re m.re
  rw [abs_le] at him
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The trials -/

/-- The four bounds of (19.5) [ts:width] that §19.4 proves from the trials, at a node of a run
where the conditions of a trial hold (no form condition is needed): on the frame of
Proposition 15 [ts:clean], for a constant `C_w` that depends on `κ, c, C` only and every
`C_a ≥ C_w`, they fail at the last node with probability at most `𝔪^{−D_*}`. -/
theorem tsWidthTrials_node (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Cw ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | TsNode false E 𝔪 𝔟 c ρ m g ω n ∧
      ¬ (MixLe (tsDk E 𝔪 ρ m g ω n).mass (tsDk E 𝔪 ρ m g ω n).C (𝔪 ^ (0.334 : ℝ)) ∧
        (∀ w : ℝ, 1 ≤ w → MixLe (tsDk E 𝔪 ρ m g ω n).mass
          (passiveN (tsDk E 𝔪 ρ m g ω n).C w) (𝔪 ^ (0.445 : ℝ))) ∧
        (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (tsDk E 𝔪 ρ m g ω n).C w x x).re /
          ((tsDk E 𝔪 ρ m g ω n).m * (tsDk E 𝔪 ρ m g ω n).mass x) ≤ Ca) ∧
        ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ))
          ((tsDk E 𝔪 ρ m g ω n).Cᴴ * (tsDk E 𝔪 ρ m g ω n).C) x x).re ≤
            Ca * (tsDk E 𝔪 ρ m g ω n).m * (tsDk E 𝔪 ρ m g ω n).mass x)} ≤ 𝔪 ^ (-DS) := by
  obtain ⟨r₀, F, hr₀, hF, hfr⟩ := twt_free κ c hκ hc
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = max 1 (2 * C / c) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := hb ▸ le_max_left _ _
  have hbC : 2 * C ≤ b * c := by
    rw [← div_le_iff₀ hc]
    exact hb ▸ le_max_right _ _
  obtain ⟨B, hB0, hcore⟩ := twt_core (C + 1 / 8) b c F r₀ (by linarith) hb1 hc hF hr₀
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 / 7 * B := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨max (Real.sqrt A) (371 * A), lt_max_of_lt_right (by positivity), ?_⟩
  intro CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨Ag, 𝔪f, hF'⟩ := ts_compareTrial κ c C hκ hc hC CL (DS + 4) Ab aρ hCL (by linarith) hAb haρ
  obtain ⟨𝔪t, hTs⟩ := trial_scales
  obtain ⟨𝔪r, hrt⟩ := twt_trialRoot κ hκ
  obtain ⟨𝔪c, hcl⟩ := twt_clauses A c hA0.le hc
  -- every threshold on `𝔪` holds for large `𝔪`
  have hev : ∀ᶠ 𝔪 : ℝ in Filter.atTop, (3 ≤ 𝔪 ∧ 𝔪f ≤ 𝔪 ∧ 𝔪t ≤ 𝔪 ∧ 𝔪r ≤ 𝔪 ∧ 𝔪c ≤ 𝔪) ∧
      1 / c ≤ 𝔪 ^ (0.05 : ℝ) ∧ 4 ≤ 𝔪 ^ (1 / 3 - 0.003 : ℝ) ∧
      (𝔪 ^ (0.2 : ℝ)) ^ (5 * (2 * CL + DS)) * Real.exp (-(1 / 2) * 𝔪 ^ (0.2 : ℝ)) ≤ 1 / 4 := by
    have e4 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 * (2 * CL + DS)) (1 / 2)
      (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.2))).eventually_le_const
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [Filter.eventually_ge_atTop 3, Filter.eventually_ge_atTop 𝔪f,
      Filter.eventually_ge_atTop 𝔪t, Filter.eventually_ge_atTop 𝔪r, Filter.eventually_ge_atTop 𝔪c,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.05)).eventually_ge_atTop (1 / c),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3 - 0.003)).eventually_ge_atTop 4, e4]
      with 𝔪 a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7, a8⟩
  obtain ⟨𝔪₀, h𝔪₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Ag, 𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 L _ hLe hL7 hLC E hE m hm hfree n Ωs _ P _ g hT hmesh ρ Ca hCa
  obtain ⟨⟨h𝔪3, h𝔪f, h𝔪t, h𝔪r, h𝔪c⟩, h005, h033, hexpb⟩ := h𝔪₀ 𝔪 h𝔪
  have h𝔪pos : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hcube : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 :=
    (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans
      (Real.rpow_one 𝔪).le
  have hL4 : 𝔪 ^ 4 ≤ (L : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num : 4 ≤ 7)).trans hL7
  -- the window gives `|E| ≥ 𝔪^{−.003}/4 ≥ 𝔪^{−1/3}`
  have hE1 : 𝔪 ^ (-(0.003 : ℝ)) / 4 ≤ |E| := by
    have h2 : (1 : ℝ) / 2 ≤ 2 ^ (-(0.003 : ℝ)) := by
      calc (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ 2 ^ (-(0.003 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 * 𝔪) ^ (-(0.003 : ℝ)) ≤ 𝔟 ^ (-(0.003 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟2 (by norm_num)
    have h4 : (2 * 𝔪) ^ (-(0.003 : ℝ)) = 2 ^ (-(0.003 : ℝ)) * 𝔪 ^ (-(0.003 : ℝ)) :=
      Real.mul_rpow (by norm_num) h𝔪pos.le
    have h5 : 0 < 𝔪 ^ (-(0.003 : ℝ)) := by positivity
    have h6 := hE.1
    nlinarith
  have hE3 : ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 1 / 𝔪' ≤ |E| := by
    intro 𝔪' h
    refine le_trans ?_ hE1
    have hp : 0 < 𝔪 ^ (1 / 3 : ℝ) := by positivity
    refine (one_div_le_one_div_of_le hp h).trans ?_
    rw [div_le_div_iff₀ hp (by norm_num), ← Real.rpow_add h𝔪pos,
      show -(0.003 : ℝ) + 1 / 3 = 1 / 3 - 0.003 by ring]
    linarith
  -- the final time, the remaining variance `ρ_v` and the height `Y`
  have hsT : gridTime g n = g.time (Fin.last n) := twt_gridTime g
  have hs0 : 0 ≤ gridTime g n := tsEvent_time_nonneg g n
  have hTd : g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 := hT.le
  set ρv : ℝ := remVar (1 / 𝔪) (gridTime g n) with hρvdef
  have hρv : 0 < ρv := by rw [hρvdef]; unfold remVar; positivity
  have hroot𝔪 := (hfree.2 𝔪 hcube le_rfl m hm).1
  have hh1 := Defs_one_le_heightFn 𝔪 E
  set Y : ℝ := m.im with hYdef
  have hYh : c * heightFn 𝔪 E ≤ Y := hroot𝔪.2.1
  have hYh' : Y ≤ C * heightFn 𝔪 E := hroot𝔪.2.2.1
  have hYc : c ≤ Y := (le_mul_of_one_le_right hc.le hh1).trans hYh
  have hY0 : 0 < Y := by linarith
  have hP1 : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  set T : ℝ := 𝔪 ^ (-(0.35 : ℝ)) with hTdef
  have hT0 : 0 < T := by positivity
  -- the trials `j ≥ 1` with `2^jρ_v ≤ 𝔪^{−.35}` and their failure events
  have htrial : ∀ j : ℕ, ∃ S : Set (GridSpace (Site L) n Ωs),
      (gridMeasure P).real S ≤ 𝔪 ^ (-(DS + 4)) ∧ (1 ≤ j → 2 ^ j * ρv ≤ T → ∀ ω ∉ S,
        ∃ (ν' : Site L → ℂ) (Y' : ℝ), Y ≤ b * Y' ∧ Y' ≤ b * Y ∧
          IsPositiveRoot (respHam (gridX g (1 / 𝔪) n ω)) E (2 ^ j * ρv) ν' ∧
          ∀ z, 7 / 8 * Y' ≤ (ν' z).im ∧ (ν' z).im ≤ 9 / 8 * Y' ∧
            |(ν' z).re| ≤ (C + 1 / 8) * Y') := by
    intro j
    by_cases hj : 1 ≤ j ∧ 2 ^ j * ρv ≤ T
    swap
    · exact ⟨∅, by rw [measureReal_empty]; positivity, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    obtain ⟨hj1, hjT⟩ := hj
    set ρ' : ℝ := 2 ^ j * ρv with hρ'def
    have h2j : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj1
    have hρ'1 : 2 * remVar (1 / 𝔪) (gridTime g n) ≤ ρ' :=
      mul_le_mul_of_nonneg_right h2j hρv.le
    obtain ⟨h13, hle, -⟩ := hTs 𝔪 𝔟 (gridTime g n) ρ' h𝔪t h𝔟 h𝔟2 hs0 (hsT ▸ hTd) hρ'1 hjT
    set γ' : ℝ := 1 / 𝔪 - remVar (1 / 𝔪) (gridTime g n) + ρ' with hγ'def
    set 𝔪' : ℝ := 1 / γ' with h𝔪'def
    have h𝔪'pos : 0 < 𝔪' := lt_of_lt_of_le (by positivity) h13
    have hγ'inv : 1 / 𝔪' = γ' := by rw [h𝔪'def, one_div_one_div]
    -- the free root and the height at the trial size
    obtain ⟨m', hm'⟩ := hrt 𝔪 h𝔪r 𝔪' h13 hle L hLe hL7 E hE1 hE.2
    have hroot' := (hfree.2 𝔪' h13 hle m' hm').1
    obtain ⟨hh2, hh3⟩ := twt_height h𝔪'pos hle (hE3 𝔪' h13)
    have hh1' := Defs_one_le_heightFn 𝔪' E
    have hY'lo : c * heightFn 𝔪' E ≤ m'.im := hroot'.2.1
    have hY'hi : m'.im ≤ C * heightFn 𝔪' E := hroot'.2.2.1
    have hY'0 : 0 < m'.im := lt_of_lt_of_le (by positivity) hY'lo
    -- the trial grid
    have hγγ' : 1 / 𝔪 ≤ 1 / 𝔪' := one_div_le_one_div_of_le h𝔪'pos hle
    obtain ⟨g', hid, hstep, -⟩ := trialGrid_exists g (1 / 𝔪) (1 / 𝔪') hγ hγγ'
    have hgX : ∀ (k : ℕ) (ω : GridSpace (Site L) n Ωs),
        gridX g' (1 / 𝔪') k ω = gridX g (1 / 𝔪) k ω := fun k ω => by
      funext x
      simp only [gridX, hstep]
    have hsT' : gridTime g' n = g'.time (Fin.last n) := twt_gridTime g'
    have hρ'eq : remVar (1 / 𝔪') (gridTime g' n) = ρ' := by
      have h1 := hid (Fin.last n)
      rw [← hsT', ← hsT] at h1
      unfold remVar
      rw [hγ'inv] at h1 ⊢
      have : remVar (1 / 𝔪) (gridTime g n) = 1 / 𝔪 * Real.exp (-gridTime g n) := rfl
      rw [hγ'def] at h1 ⊢
      linarith
    refine ⟨_, hF' 𝔪 𝔟 h𝔪f h𝔟 h𝔟2 h𝔪𝔟 L hLe hL7 hLC E hE m hm hfree n Ωs P g hT hmesh 𝔪' h13 hle
      m' hm' g' hid, fun _ _ ω hω => ?_⟩
    -- the trial root on the good event
    have hω' : n < tsNodeStop false E 𝔪' 𝔟 c ρ m' g' ω := not_le.mp hω
    obtain ⟨-, ⟨hr, hsup, -⟩, -, -⟩ :=
      ((tsNodeStop_isStopIdx false E 𝔪' 𝔟 c ρ m' g').2 ω).1 n hω'
    dsimp only at hr
    rw [hgX, hρ'eq] at hr
    refine ⟨_, m'.im, ?_, ?_, hr, twt_field _ m' hY'0 hroot'.2.2.2.1 hsup⟩
    · calc Y ≤ C * (2 * heightFn 𝔪' E) := hYh'.trans (mul_le_mul_of_nonneg_left hh3 hC.le)
        _ = 2 * C * heightFn 𝔪' E := by ring
        _ ≤ b * c * heightFn 𝔪' E := mul_le_mul_of_nonneg_right hbC (by linarith)
        _ = b * (c * heightFn 𝔪' E) := by ring
        _ ≤ b * m'.im := mul_le_mul_of_nonneg_left hY'lo (by linarith)
    · calc m'.im ≤ C * heightFn 𝔪 E := hY'hi.trans (mul_le_mul_of_nonneg_left hh2 hC.le)
        _ ≤ b * c * heightFn 𝔪 E := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = b * (c * heightFn 𝔪 E) := by ring
        _ ≤ b * Y := mul_le_mul_of_nonneg_left hYh (by linarith)
  choose S hS hSok using htrial
  -- the Gaussian event `max_x |X_x| > 𝔪^{−.4}`
  set t : ℝ := 𝔪 ^ (-(0.4 : ℝ)) with htdef
  have ht0 : 0 < t := by positivity
  set Gb : Set (GridSpace (Site L) n Ωs) := {ω | ∃ x, t < |gridX g (1 / 𝔪) n ω x|} with hGbdef
  have hGb : (gridMeasure P).real Gb ≤ 𝔪 ^ (-DS) / 2 := twt_gauss P g h𝔪1 hLC hexpb
  -- the number of trials: `2^jρ_v ≤ 𝔪^{−.35}` forces `j < N = ⌈2𝔪²⌉`
  set N : ℕ := ⌈2 * 𝔪 ^ 2⌉₊ with hNdef
  have hNle : (N : ℝ) ≤ 3 * 𝔪 ^ 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * 𝔪 ^ 2 by positivity)
    have : (1 : ℝ) ≤ 𝔪 ^ 2 := one_le_pow₀ h𝔪1
    linarith
  have hjN : ∀ j : ℕ, 2 ^ j * ρv ≤ T → j < N := by
    intro j hj
    have hes : Real.exp (gridTime g n) ≤ 2 * 𝔪 := by
      have h1 : gridTime g n ≤ Real.log (2 * 𝔪) := by
        have h2 := Real.log_le_log h𝔟 h𝔟2
        have h3 : 0 ≤ Real.log (2 * 𝔪) := Real.log_nonneg (by linarith)
        rw [hsT]
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1e-10)
        linarith
      calc Real.exp (gridTime g n) ≤ Real.exp (Real.log (2 * 𝔪)) := Real.exp_le_exp.mpr h1
        _ = 2 * 𝔪 := Real.exp_log (by positivity)
    have hρlo : 1 ≤ 2 * 𝔪 ^ 2 * ρv := by
      rw [hρvdef]
      unfold remVar
      rw [Real.exp_neg]
      have he := Real.exp_pos (gridTime g n)
      rw [show 2 * 𝔪 ^ 2 * (1 / 𝔪 * (Real.exp (gridTime g n))⁻¹) =
        2 * 𝔪 / Real.exp (gridTime g n) by field_simp, le_div_iff₀ he]
      linarith
    have hT1 : T ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num)
    have h2j : (2 : ℝ) ^ j ≤ 2 * 𝔪 ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (hj.trans hT1) (by positivity : (0 : ℝ) ≤ 2 * 𝔪 ^ 2)
      calc (2 : ℝ) ^ j = 2 ^ j * 1 := (mul_one _).symm
        _ ≤ 2 ^ j * (2 * 𝔪 ^ 2 * ρv) := mul_le_mul_of_nonneg_left hρlo (by positivity)
        _ = 2 * 𝔪 ^ 2 * (2 ^ j * ρv) := by ring
        _ ≤ 2 * 𝔪 ^ 2 * 1 := h
        _ = 2 * 𝔪 ^ 2 := mul_one _
    have hjlt : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
    have : (j : ℝ) < N := lt_of_lt_of_le (hjlt.trans_le h2j) (Nat.le_ceil _)
    exact_mod_cast this
  -- the event is inside the union of the trial failures and the Gaussian event
  refine le_trans (measureReal_mono (s₂ := (⋃ j ∈ Finset.range N, S j) ∪ Gb) ?_) ?_
  · intro ω ⟨hnode, hnp⟩
    by_contra hout
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, not_or, not_exists] at hout
    obtain ⟨hS', hG'⟩ := hout
    apply hnp
    obtain ⟨-, ⟨hroot, hsup, -⟩, hJ, -⟩ := hnode
    dsimp only at hroot
    set ν : Site L → ℂ := (rootPath E (1 / 𝔪) ρ m g ω n).getD 0 with hν
    have hνb := twt_field ν m hY0 hroot𝔪.2.2.2.1 hsup
    have htT : t ≤ T * Y := by
      have e : T = t * 𝔪 ^ (0.05 : ℝ) := by
        rw [hTdef, htdef, ← Real.rpow_add h𝔪pos]
        norm_num
      have h1 : 1 ≤ 𝔪 ^ (0.05 : ℝ) * Y := by
        calc (1 : ℝ) = 1 / c * c := by field_simp
          _ ≤ _ := mul_le_mul h005 hYc hc.le (by positivity)
      rw [e, mul_assoc]
      exact le_mul_of_one_le_right ht0.le h1
    have hX : ∀ z, |gridX g (1 / 𝔪) n ω z| ≤ T * Y := fun z => by
      by_contra hz
      exact hG' ⟨z, htT.trans_lt (not_le.mp hz)⟩
    obtain ⟨hm0, hmass, -, hw⟩ := passive_entry E (1 / 𝔪) m.im (gridTime g n)
      (gridX g (1 / 𝔪) n ω) ν hγ hY0 hroot
    refine hcl 𝔪 𝔟 h𝔪c h𝔟 h𝔟2 L E m.im (gridTime g n) (gridX g (1 / 𝔪) n ω) ν hYc
      (hsT ▸ hT.le) hroot hJ (fun w hw1 x => ?_) Ca hCa
    obtain ⟨hdet, hN⟩ := hw w hw1
    have hdiag := hcore L E ρv Y T (gridX g (1 / 𝔪) n ω) ν hρv hYc hT0 hroot hνb
      (fun j hj1 hjT => hSok j hj1 hjT ω (hS' j (hjN j hjT))) hX
      (fun u hu hur => hfr L 𝔪 E Y h𝔪1 hL4 (hE3 𝔪 hcube) hE.2 hYh u
        (lt_of_le_of_lt (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hYc hT0.le) hu) hur) w hw1 hdet x
    rw [hN x, (hmass x).2]
    obtain ⟨h1, -, -⟩ := hνb x
    have hy0 : 0 < (ν x).im := by linarith
    have hρy : 0 ≤ ρv * (ν x).im := by positivity
    calc remVar (1 / 𝔪) (gridTime g n) * (ν x).im * _ ≤ ρv * (ν x).im * (B * Y) :=
          mul_le_mul_of_nonneg_left hdiag hρy
      _ ≤ ρv * (ν x).im * (B * (8 / 7 * (ν x).im)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hB0.le) hρy
          linarith
      _ = A * (ρv * (ν x).im ^ 2) := by rw [hA]; ring
  -- the union bound
  calc (gridMeasure P).real ((⋃ j ∈ Finset.range N, S j) ∪ Gb) ≤
        (gridMeasure P).real (⋃ j ∈ Finset.range N, S j) + (gridMeasure P).real Gb :=
        measureReal_union_le _ _
    _ ≤ (∑ j ∈ Finset.range N, (gridMeasure P).real (S j)) + 𝔪 ^ (-DS) / 2 :=
        add_le_add (measureReal_biUnion_finset_le _ _) hGb
    _ ≤ N * 𝔪 ^ (-(DS + 4)) + 𝔪 ^ (-DS) / 2 := by
        refine add_le_add_left ?_ _
        calc ∑ j ∈ Finset.range N, (gridMeasure P).real (S j) ≤
              ∑ _j ∈ Finset.range N, 𝔪 ^ (-(DS + 4)) := Finset.sum_le_sum fun j _ => hS j
          _ = N * 𝔪 ^ (-(DS + 4)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 𝔪 ^ (-DS) := twt_count h𝔪3 hNle

/-- The rest of (19.5) [ts:width] at `s₀` at `γ = 1/𝔪`: outside probability `𝔪^{−D_*}`, if the
stop of §19.2 is not reached, `‖C‖_mix ≤ 𝔪^{.334}`, `‖N_ω‖_mix ≤ 𝔪^{.445}`,
`p_{ω,x} ≤ C_a` for every `ω ≥ 1`, and `(|C|^{1.02})_{xx} ≤ C_aKc_x`, for every `C_a ≥ C_w`. -/
theorem ts_width (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Cw ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧
      ¬ (MixLe (tsDk E 𝔪 ρ m g ω n).mass (tsDk E 𝔪 ρ m g ω n).C (𝔪 ^ (0.334 : ℝ)) ∧
        (∀ w : ℝ, 1 ≤ w → MixLe (tsDk E 𝔪 ρ m g ω n).mass
          (passiveN (tsDk E 𝔪 ρ m g ω n).C w) (𝔪 ^ (0.445 : ℝ))) ∧
        (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (tsDk E 𝔪 ρ m g ω n).C w x x).re /
          ((tsDk E 𝔪 ρ m g ω n).m * (tsDk E 𝔪 ρ m g ω n).mass x) ≤ Ca) ∧
        ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ))
          ((tsDk E 𝔪 ρ m g ω n).Cᴴ * (tsDk E 𝔪 ρ m g ω n).C) x x).re ≤
            Ca * (tsDk E 𝔪 ρ m g ω n).m * (tsDk E 𝔪 ρ m g ω n).mass x)} ≤ 𝔪 ^ (-DS) := by
  obtain ⟨Cw, hCw, h⟩ := tsWidthTrials_node κ c C hκ hc hC
  refine ⟨Cw, hCw, fun CL DS Ab aρ hCL hDS hAb haρ => ?_⟩
  obtain ⟨Ag, 𝔪₀, h'⟩ := h CL DS Ab aρ hCL hDS hAb haρ
  refine ⟨Ag, 𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 L _ hLe hL7 hLC E hE m hm hfree n Ωs _ P _ g hT hmesh ρ Ca hCa
  have hP1 : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  refine (measureReal_mono ?_).trans
    (h' 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 L hLe hL7 hLC E hE m hm hfree n Ωs P g hT hmesh Ca hCa)
  intro ω hω
  refine ⟨?_, hω.2⟩
  obtain ⟨h1, h2, h3, -⟩ := ((tsNodeStop_isStopIdx true E 𝔪 𝔟 c ρ m g).2 ω).1 n hω.1
  exact ⟨h1, h2, h3, fun h => by cases h⟩

end Anderson2D.PathWarm
