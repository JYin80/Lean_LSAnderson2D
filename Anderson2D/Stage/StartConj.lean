module

public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.PassDiagNode

/-!
# The conjugation lines before the first join

The active and passive conjugation bounds of §14.6 of Proposition 8 [wa:prop] at the state before
the first join. There `C⁻¹ = L − i` with `L` Hermitian, `L` has the hopping entries off the
diagonal, and the weight is regularized at a scale `κ`, so that at every rate the conjugation
changes `C⁻¹` by a matrix of norm at most `1/8`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Norms on counting vectors -/

local notation "eN " v:max => ‖WithLp.toLp 2 v‖

private theorem stc_eN_sq (v : Site l → ℂ) : eN v ^ 2 = ∑ x, ‖v x‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

private theorem stc_eN_mono {u v : Site l → ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ a, ‖u a‖ ≤ q * ‖v a‖) : eN u ≤ q * eN v := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hq (norm_nonneg _)) ?_
  rw [mul_pow, stc_eN_sq, stc_eN_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2

private theorem stc_col (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    (fun z => A z x) = A *ᵥ Pi.single x 1 := by
  rw [Matrix.mulVec_single_one]
  rfl

/-- The Schur test: row and column sums of `‖E_xz‖` at most `a` give `‖E‖ ≤ a`. -/
private theorem stc_schur {E : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hr : ∀ x, ∑ z, ‖E x z‖ ≤ a) (hc : ∀ z, ∑ x, ‖E x z‖ ≤ a) (v : Site l → ℂ) :
    eN (E *ᵥ v) ≤ a * eN v := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg ha (norm_nonneg _)) ?_
  rw [mul_pow, stc_eN_sq, stc_eN_sq]
  have h1 : ∀ x, ‖(E *ᵥ v) x‖ ^ 2 ≤ a * ∑ z, ‖E x z‖ * ‖v z‖ ^ 2 := fun x => by
    have h2 : ‖(E *ᵥ v) x‖ ≤ ∑ z, ‖E x z‖ * ‖v z‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun z _ => norm_mul _ _)
    have h3 : (∑ z, ‖E x z‖ * ‖v z‖) ^ 2 ≤ (∑ z, ‖E x z‖) * ∑ z, ‖E x z‖ * ‖v z‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
        (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun z _ => le_of_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (h3.trans (mul_le_mul_of_nonneg_right
      (hr x) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  calc ∑ x, ‖(E *ᵥ v) x‖ ^ 2 ≤ ∑ x, a * ∑ z, ‖E x z‖ * ‖v z‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = a * ∑ z, (∑ x, ‖E x z‖) * ‖v z‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ a * ∑ z, a * ‖v z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (hc z) (sq_nonneg _)) ha
    _ = a ^ 2 * ∑ z, ‖v z‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

private theorem stc_w4_nonneg {p : ℝ} {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (u : Site l → ℂ) : 0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem stc_w4_pow {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖u‖_{4,c} ≤ B` from `Σ c⁻¹|u|⁴ ≤ B⁴`. -/
private theorem stc_w4_le {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {u : Site l → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 ≤ B ^ 4) : wNorm 4 c u ≤ B :=
  le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hB (by rw [stc_w4_pow hc]; exact h)

private theorem stc_w4_add {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  have e : ∀ u : Site l → ℂ, wNorm 4 c u =
      (∑ x, (c x ^ (-(1 / 4) : ℝ) * ‖u x‖) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := fun u => by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
    norm_num
  rw [e, e, e]
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg (p := 4) Finset.univ (by norm_num)
    (f := fun x => c x ^ (-(1 / 4) : ℝ) * ‖u x‖) (g := fun x => c x ^ (-(1 / 4) : ℝ) * ‖v x‖)
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (mul_nonneg
    (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)) _) (Finset.sum_le_sum fun x _ => ?_)
    (by norm_num)
  have h0 := Real.rpow_nonneg (hc x).le (-(1 / 4) : ℝ)
  refine Real.rpow_le_rpow (mul_nonneg h0 (norm_nonneg _)) ?_ (by norm_num)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h0

private theorem stc_w4_mono {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {u v : Site l → ℂ} {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ a, ‖u a‖ ≤ q * ‖v a‖) : wNorm 4 c u ≤ q * wNorm 4 c v := by
  refine stc_w4_le hc (mul_nonneg hq (stc_w4_nonneg hc v)) ?_
  rw [mul_pow, stc_w4_pow hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc (c x)⁻¹ * ‖u x‖ ^ 4 ≤ (c x)⁻¹ * (q * ‖v x‖) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x) 4)
          (inv_nonneg.2 (hc x).le)
    _ = _ := by ring

/-! ### The resolvents `(L − iω)⁻¹` of a Hermitian matrix -/

/-- `‖(L − iω)z‖² = ‖Lz‖² + ω²‖z‖²` for a Hermitian `L`. -/
private theorem stc_pyth {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) (w : ℝ)
    (z : Site l → ℂ) :
    eN ((L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ z) ^ 2 =
      eN (L *ᵥ z) ^ 2 + w ^ 2 * eN z ^ 2 := by
  have h0 : (inner ℂ (WithLp.toLp 2 (L *ᵥ z)) (WithLp.toLp 2 z) : ℂ).im = 0 := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_dotProduct, Complex.star_def,
      Complex.conj_im, neg_eq_zero]
    exact hL.im_star_dotProduct_mulVec_self z
  have h1 : RCLike.re (inner ℂ (WithLp.toLp 2 (L *ᵥ z))
      ((Complex.I * (w : ℂ)) • WithLp.toLp 2 z) : ℂ) = 0 := by
    rw [inner_smul_right]
    change (Complex.I * (w : ℂ) * _).re = 0
    simp [Complex.mul_re, Complex.mul_im, h0]
  rw [sub_mulVec, smul_mulVec, one_mulVec, WithLp.toLp_sub, WithLp.toLp_smul,
    @norm_sub_sq ℂ, h1, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem stc_low {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) (w : ℝ)
    (z : Site l → ℂ) :
    w * eN z ≤ eN ((L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ z) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, stc_pyth hL]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem stc_unit {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) {w : ℝ}
    (hw : 0 < w) :
    IsUnit (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 := stc_low hL w v
  rw [hv, WithLp.toLp_zero, norm_zero] at h1
  have h2 : eN v = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hw) (norm_nonneg _)
  exact hv0 ((WithLp.toLp_eq_zero 2).1 (norm_eq_zero.1 h2))

private theorem stc_unit_one {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) :
    IsUnit (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  simpa using stc_unit hL one_pos

/-- `C_ω = (L − iω)⁻¹` for `C = (L − i)⁻¹`. -/
private theorem stc_passiveC {L C : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian)
    (hC : C = (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (w : ℝ) :
    passiveC C w = (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
  unfold passiveC
  rw [hC, nonsing_inv_nonsing_inv _ (stc_unit_one hL)]
  congr 1
  push_cast
  module

/-- `‖C_ω‖_{2→4} ≤ ‖C‖_{2→4}`: `C_ωv = Cu` with `‖u‖ ≤ ‖v‖`. -/
private theorem stc_factor {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) {w : ℝ}
    (hw : 1 ≤ w) (v : Site l → ℂ) :
    ∃ u : Site l → ℂ, eN u ≤ eN v ∧
      (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ *ᵥ v =
        (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ *ᵥ u := by
  obtain ⟨M, hM⟩ : ∃ M, M = L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := ⟨_, rfl⟩
  have hMu : IsUnit M.det := by rw [hM]; exact stc_unit hL (lt_of_lt_of_le one_pos hw)
  have hM1u : IsUnit M1.det := by rw [hM1]; exact stc_unit_one hL
  rw [← hM, ← hM1]
  obtain ⟨y, hy⟩ : ∃ y, y = M⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hMy : M *ᵥ y = v := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
  refine ⟨M1 *ᵥ y, ?_, ?_⟩
  · have h1 := stc_pyth hL 1 y
    have h2 := stc_pyth hL w y
    rw [Complex.ofReal_one, mul_one, ← hM1] at h1
    rw [← hM, hMy] at h2
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [h1, h2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hw 2)
      (sq_nonneg _))
  · rw [mulVec_mulVec, nonsing_inv_mul _ hM1u, one_mulVec, hy]

/-- `‖C_ωe_x‖ ≤ ‖Ce_x‖`. -/
private theorem stc_colw {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) {w : ℝ}
    (hw : 1 ≤ w) (x : Site l) :
    eN (fun z => (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ z x) ≤
      eN (fun z => (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ z x) := by
  obtain ⟨M, hM⟩ : ∃ M, M = L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := ⟨_, rfl⟩
  have hMu : IsUnit M.det := by rw [hM]; exact stc_unit hL (lt_of_lt_of_le one_pos hw)
  have hM1u : IsUnit M1.det := by rw [hM1]; exact stc_unit_one hL
  rw [← hM, ← hM1]
  have hcomm : M1 * M = M * M1 := by
    have e : M = M1 - (Complex.I * ((w : ℂ) - 1)) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hM, hM1]
      module
    rw [e, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hcomm' : M⁻¹ * M1 = M1 * M⁻¹ := by
    calc M⁻¹ * M1 = M⁻¹ * M1 * (M * M⁻¹) := by rw [mul_nonsing_inv _ hMu, Matrix.mul_one]
      _ = M⁻¹ * (M1 * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M1 * M⁻¹ := by rw [hcomm, ← Matrix.mul_assoc M⁻¹, nonsing_inv_mul _ hMu, Matrix.one_mul]
  rw [stc_col, stc_col]
  obtain ⟨z, hz⟩ : ∃ z, z = M1⁻¹ *ᵥ Pi.single x (1 : ℂ) := ⟨_, rfl⟩
  have hz1 : M1 *ᵥ z = Pi.single x 1 := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ hM1u, one_mulVec]
  obtain ⟨t, ht⟩ : ∃ t, t = M⁻¹ *ᵥ z := ⟨_, rfl⟩
  have hMt : M *ᵥ t = z := by rw [ht, mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
  have h3 : M⁻¹ *ᵥ Pi.single x 1 = M1 *ᵥ t := by
    rw [← hz1, ht, mulVec_mulVec, mulVec_mulVec, hcomm']
  rw [h3, ← hz]
  have h1 := stc_pyth hL 1 t
  have h2 := stc_pyth hL w t
  rw [Complex.ofReal_one, mul_one, ← hM1] at h1
  rw [← hM, hMt] at h2
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [h1, h2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hw 2)
    (sq_nonneg _))

/-- `C_ω = C + i(ω − 1)C_ωC`. -/
private theorem stc_diff {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) {w : ℝ}
    (hw : 1 ≤ w) :
    (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ =
      (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ +
        (Complex.I * ((w - 1 : ℝ) : ℂ)) •
          ((L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ *
            (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) := by
  obtain ⟨M, hM⟩ : ∃ M, M = L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := ⟨_, rfl⟩
  have hMu : IsUnit M.det := by rw [hM]; exact stc_unit hL (lt_of_lt_of_le one_pos hw)
  have hM1u : IsUnit M1.det := by rw [hM1]; exact stc_unit_one hL
  rw [← hM, ← hM1]
  have h1 : M * M1⁻¹ = 1 - (Complex.I * ((w - 1 : ℝ) : ℂ)) • M1⁻¹ := by
    have e : M = M1 - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hM, hM1]
      push_cast
      module
    rw [e, sub_mul, mul_nonsing_inv _ hM1u, smul_mul_assoc, one_mul]
  have h2 : M1⁻¹ = M⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (M⁻¹ * M1⁻¹) := by
    calc M1⁻¹ = M⁻¹ * (M * M1⁻¹) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hMu, Matrix.one_mul]
      _ = _ := by rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  conv_rhs => arg 1; rw [h2]
  rw [sub_add_cancel]

/-- The Ward identity `Σ_y |(C_ω)_zy|² = (N_ω)_zz/ω`. -/
private theorem stc_ward {L C : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian)
    (hC : C = (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) {w : ℝ} (hw : 0 < w)
    (z : Site l) :
    ∑ y, ‖passiveC C w z y‖ ^ 2 = (passiveN C w z z).re / w := by
  obtain ⟨M, hM⟩ : ∃ M, M = L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) :=
    ⟨_, rfl⟩
  have hMu : IsUnit M.det := by rw [hM]; exact stc_unit hL hw
  have hP : passiveC C w = M⁻¹ := by rw [hM]; exact stc_passiveC hL hC w
  have hMH : Mᴴ = L + (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hL.eq, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    module
  have hMHu : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact hMu.star
  have hdiff : M⁻¹ - (M⁻¹)ᴴ = (2 * Complex.I * (w : ℂ)) • (M⁻¹ * (M⁻¹)ᴴ) := by
    rw [conjTranspose_nonsing_inv]
    have e : Mᴴ - M = (2 * Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hMH, hM]
      module
    have h1 : M⁻¹ * (Mᴴ - M) * Mᴴ⁻¹ = M⁻¹ - Mᴴ⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hMu, Matrix.one_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ hMHu, Matrix.mul_one]
    rw [← h1, e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hN : passiveN C w = (w : ℂ) • (M⁻¹ * (M⁻¹)ᴴ) := by
    unfold passiveN
    rw [hP, hdiff, smul_smul]
    congr 1
    have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [inv_mul_cancel_left₀ h2]
  have h3 : (M⁻¹ * (M⁻¹)ᴴ) z z = ((∑ y, ‖M⁻¹ z y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hP, hN, Matrix.smul_apply, h3, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
    mul_div_cancel_left₀ _ hw.ne']

/-! ### The conjugated resolvent -/

/-- The bounds of `T = WC_ωW⁻¹`, `W = e^{f+g}`, from those of `C_ω`, when `e^{g_x−g_z} ≤ 3/2` and
`e^f` changes `C⁻¹` by a matrix with row and column sums at most `1/8`. -/
private theorem stc_core {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) {w : ℝ}
    (hw : 1 ≤ w) (f g : Site l → ℝ) (hg : ∀ x z, Real.exp (g x - g z) ≤ 3 / 2)
    (hrow : ∀ x, ∑ z, ‖((Real.exp (f x - f z) - 1 : ℝ) : ℂ) * L x z‖ ≤ 1 / 8)
    (hcol : ∀ z, ∑ x, ‖((Real.exp (f x - f z) - 1 : ℝ) : ℂ) * L x z‖ ≤ 1 / 8)
    {M T : Matrix (Site l) (Site l) ℂ}
    (hM : M = L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))
    (hT : T = diagonal (fun x => ((Real.exp (f x + g x) : ℝ) : ℂ)) * M⁻¹ *
      diagonal (fun x => ((Real.exp (-(f x + g x)) : ℝ) : ℂ))) :
    (∀ v, eN (T *ᵥ v) ≤ 12 / 7 / w * eN v) ∧
    (∀ x, eN (fun z => T z x) ≤ 12 / 7 * eN (fun z => M⁻¹ z x)) ∧
    ∀ c : Site l → ℝ, (∀ a, 0 < c a) → ∀ B : ℝ, 0 ≤ B →
      (∀ v, wNorm 4 c (M⁻¹ *ᵥ v) ≤ B * eN v) →
      (∀ v, wNorm 4 c (T *ᵥ v) ≤ 12 / 7 * B * eN v) ∧
      ∀ x, wNorm 4 c (fun z => T z x) ≤
        3 / 2 * (wNorm 4 c (fun z => M⁻¹ z x) + B / 7 * eN (fun z => M⁻¹ z x)) := by
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw
  set E : Matrix (Site l) (Site l) ℂ :=
    of fun x z => ((Real.exp (f x - f z) - 1 : ℝ) : ℂ) * L x z with hEdef
  set W : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((Real.exp (f x) : ℝ) : ℂ)) with hW
  set Wi : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((Real.exp (-f x) : ℝ) : ℂ)) with hWi
  set S : Matrix (Site l) (Site l) ℂ := W * M⁻¹ * Wi with hS
  have hMu : IsUnit M.det := by rw [hM]; exact stc_unit hL hw0
  have hWW : W * Wi = 1 := by
    rw [hW, hWi, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun x => ?_)
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hWW' : Wi * W = 1 := by
    rw [hW, hWi, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun x => ?_)
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hME : M + E = W * M * Wi := by
    ext x z
    rw [Matrix.add_apply, hW, hWi, mul_diagonal, diagonal_mul, hEdef, of_apply]
    have e : ((Real.exp (f x) : ℝ) : ℂ) * M x z * ((Real.exp (-f z) : ℝ) : ℂ) =
        ((Real.exp (f x - f z) : ℝ) : ℂ) * M x z := by
      rw [sub_eq_add_neg, Real.exp_add]
      push_cast
      ring
    rw [e]
    by_cases h : x = z
    · subst h
      simp
    · have h1 : M x z = L x z := by
        rw [hM, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne h, smul_zero, sub_zero]
      rw [h1]
      push_cast
      ring
  have hl : (M + E) * S = 1 := by
    rw [hME, hS]
    calc W * M * Wi * (W * M⁻¹ * Wi) = W * M * (Wi * W) * M⁻¹ * Wi := by
          simp only [Matrix.mul_assoc]
      _ = W * (M * M⁻¹) * Wi := by rw [hWW', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hMu, Matrix.mul_one, hWW]
  have hr : S * (M + E) = 1 := mul_eq_one_comm.1 hl
  have hA : S = M⁻¹ - M⁻¹ * (E * S) := by
    have h1 : M * S = 1 - E * S := by
      rw [eq_sub_iff_add_eq, ← Matrix.add_mul]
      exact hl
    calc S = M⁻¹ * (M * S) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hMu, Matrix.one_mul]
      _ = _ := by rw [h1, Matrix.mul_sub, Matrix.mul_one]
  have hB : S = M⁻¹ - S * (E * M⁻¹) := by
    have h1 : S * M = 1 - S * E := by
      rw [eq_sub_iff_add_eq, ← Matrix.mul_add]
      exact hr
    calc S = S * M * M⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hMu, Matrix.mul_one]
      _ = _ := by rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hEn : ∀ v, eN (E *ᵥ v) ≤ 1 / 8 * eN v := fun v =>
    stc_schur (by norm_num) (fun x => by simpa only [hEdef, of_apply] using hrow x)
      (fun z => by simpa only [hEdef, of_apply] using hcol z) v
  -- the norm of `S = e^f C_ω e^{-f}`
  have hSn : ∀ v, eN (S *ᵥ v) ≤ 8 / 7 / w * eN v := fun v => by
    set u := S *ᵥ v with hu
    have h1 : M *ᵥ u + E *ᵥ u = v := by
      rw [← add_mulVec, hu, mulVec_mulVec, hl, one_mulVec]
    have h2 : w * eN u ≤ eN (M *ᵥ u) := by rw [hM]; exact stc_low hL w u
    have h3 : eN (M *ᵥ u) ≤ eN v + eN (E *ᵥ u) := by
      rw [eq_sub_of_add_eq h1, WithLp.toLp_sub]
      exact norm_sub_le _ _
    have h4 := hEn u
    have h5 : 0 ≤ eN u := norm_nonneg _
    have h6 : 7 / 8 * w * eN u ≤ eN v := by
      have := mul_le_mul_of_nonneg_right hw h5
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hw0]
    linarith
  have hS8 : ∀ v : Site l → ℂ, 8 / 7 / w * eN v ≤ 8 / 7 * eN v := fun v =>
    mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hw) (norm_nonneg _)
  -- the two weights
  have hTS : ∀ z x, T z x = ((Real.exp (g z - g x) : ℝ) : ℂ) * S z x := fun z x => by
    rw [hT, hS, hW, hWi, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
    have e : Real.exp (f z + g z) * Real.exp (-(f x + g x)) =
        Real.exp (g z - g x) * (Real.exp (f z) * Real.exp (-f x)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    push_cast at e' ⊢
    linear_combination (M⁻¹ z x) * e'
  have hent : ∀ z x, ‖T z x‖ ≤ 3 / 2 * ‖S z x‖ := fun z x => by
    rw [hTS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hg z x) (norm_nonneg _)
  have htr : ∀ v : Site l → ℂ, ∃ u : Site l → ℂ, (∀ a, ‖u a‖ ≤ 3 / 2 * ‖v a‖) ∧
      ∀ a, ‖(T *ᵥ v) a‖ ≤ 1 * ‖(S *ᵥ u) a‖ := fun v => by
    obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image (Finset.univ : Finset (Site l)) g
      Finset.univ_nonempty
    refine ⟨fun z => ((Real.exp (g xm - g z) : ℝ) : ℂ) * v z, fun a => ?_, fun a => ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hg xm a) (norm_nonneg _)
    · have e : (T *ᵥ v) a = ((Real.exp (g a - g xm) : ℝ) : ℂ) *
          (S *ᵥ fun z => ((Real.exp (g xm - g z) : ℝ) : ℂ) * v z) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have e1 : Real.exp (g a - g z) = Real.exp (g a - g xm) * Real.exp (g xm - g z) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hTS, e1]
        push_cast
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.exp_le_one_iff.2 (sub_nonpos.2 (hxm a (Finset.mem_univ _)))
  refine ⟨fun v => ?_, fun x => ?_, fun c hc B hB0 hCB => ?_⟩
  · obtain ⟨u, hu, hTu⟩ := htr v
    have h1 := stc_eN_mono zero_le_one hTu
    have h2 := stc_eN_mono (by norm_num : (0 : ℝ) ≤ 3 / 2) hu
    rw [one_mul] at h1
    refine (h1.trans (hSn u)).trans ?_
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 / 7 / w by positivity)
    refine h3.trans_eq ?_
    ring
  · have h1 : eN (fun z => T z x) ≤ 3 / 2 * eN (fun z => S z x) :=
      stc_eN_mono (by norm_num) fun z => hent z x
    have h2 : eN (fun z => S z x) ≤ 8 / 7 * eN (fun z => M⁻¹ z x) := by
      set e : Site l → ℂ := Pi.single x 1 with he
      have h3 : S *ᵥ e = M⁻¹ *ᵥ e - S *ᵥ (E *ᵥ (M⁻¹ *ᵥ e)) := by
        conv_lhs => rw [hB]
        simp only [sub_mulVec, mulVec_mulVec]
      rw [stc_col, stc_col, ← he, h3, WithLp.toLp_sub]
      refine (norm_sub_le _ _).trans ?_
      have h4 := (hSn (E *ᵥ (M⁻¹ *ᵥ e))).trans (hS8 _)
      have h5 := hEn (M⁻¹ *ᵥ e)
      linarith
    refine h1.trans ?_
    linarith
  · have hSB : ∀ v, wNorm 4 c (S *ᵥ v) ≤ 8 / 7 * B * eN v := fun v => by
      have h1 : S *ᵥ v = M⁻¹ *ᵥ (v - E *ᵥ (S *ᵥ v)) := by
        conv_lhs => rw [hA]
        simp only [sub_mulVec, mulVec_sub, mulVec_mulVec]
      rw [h1]
      refine (hCB _).trans ?_
      have h2 : eN (v - E *ᵥ (S *ᵥ v)) ≤ 8 / 7 * eN v := by
        rw [WithLp.toLp_sub]
        refine (norm_sub_le _ _).trans ?_
        have h3 := hEn (S *ᵥ v)
        have h4 := (hSn v).trans (hS8 _)
        linarith
      refine (mul_le_mul_of_nonneg_left h2 hB0).trans_eq ?_
      ring
    refine ⟨fun v => ?_, fun x => ?_⟩
    · obtain ⟨u, hu, hTu⟩ := htr v
      have h1 := stc_w4_mono hc zero_le_one hTu
      have h2 := stc_eN_mono (by norm_num : (0 : ℝ) ≤ 3 / 2) hu
      rw [one_mul] at h1
      refine (h1.trans (hSB u)).trans ?_
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 / 7 * B by positivity)
      refine h3.trans_eq ?_
      ring
    · have h1 : wNorm 4 c (fun z => T z x) ≤ 3 / 2 * wNorm 4 c (fun z => S z x) :=
        stc_w4_mono hc (by norm_num) fun z => hent z x
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      set e : Site l → ℂ := Pi.single x 1 with he
      have h3 : S *ᵥ e = M⁻¹ *ᵥ e + M⁻¹ *ᵥ (-(E *ᵥ (S *ᵥ e))) := by
        conv_lhs => rw [hA]
        simp only [sub_mulVec, mulVec_neg, ← sub_eq_add_neg, mulVec_mulVec]
      have h4 : eN (S *ᵥ e) ≤ 8 / 7 * eN (M⁻¹ *ᵥ e) := by
        have h5 : S *ᵥ e = M⁻¹ *ᵥ e - S *ᵥ (E *ᵥ (M⁻¹ *ᵥ e)) := by
          conv_lhs => rw [hB]
          simp only [sub_mulVec, mulVec_mulVec]
        rw [h5, WithLp.toLp_sub]
        refine (norm_sub_le _ _).trans ?_
        have h6 := (hSn (E *ᵥ (M⁻¹ *ᵥ e))).trans (hS8 _)
        have h7 := hEn (M⁻¹ *ᵥ e)
        linarith
      rw [stc_col S, stc_col M⁻¹, ← he]
      conv_lhs => rw [h3]
      refine (stc_w4_add hc _ _).trans (add_le_add le_rfl ((hCB _).trans ?_))
      rw [WithLp.toLp_neg, norm_neg]
      have h8 := hEn (S *ᵥ e)
      have h9 : eN (E *ᵥ (S *ᵥ e)) ≤ eN (M⁻¹ *ᵥ e) / 7 := by linarith
      exact (mul_le_mul_of_nonneg_left h9 hB0).trans_eq (by ring)

/-! ### The weight at the state before the first join -/

/-- `|(κ+u)^b − (κ+v)^b| ≤ bκ^{b−1}|u − v|` for `0 < b ≤ 1`. -/
private theorem stc_mvt {κ b u v : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : |(κ + u) ^ b - (κ + v) ^ b| ≤ b * κ ^ (b - 1) * |u - v| := by
  wlog h : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]
    exact this hv hu (le_of_not_ge h)
  have hκv : 0 < κ + v := by linarith
  have h1 : 0 ≤ (u - v) / (κ + v) := div_nonneg (by linarith) hκv.le
  have h2 : κ + u = (κ + v) * (1 + (u - v) / (κ + v)) := by
    field_simp
    ring
  have h3 := rpow_one_add_le_one_add_mul_self (s := (u - v) / (κ + v)) (by linarith) hb hb1
  have h4 : (κ + v) ^ b ≤ (κ + u) ^ b := Real.rpow_le_rpow hκv.le (by linarith) hb
  rw [abs_of_nonneg (sub_nonneg.2 h4), abs_of_nonneg (sub_nonneg.2 h)]
  have h5 : (κ + u) ^ b ≤ (κ + v) ^ b * (1 + b * ((u - v) / (κ + v))) := by
    rw [h2, Real.mul_rpow hκv.le (by linarith)]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hκv.le _)
  have h6 : (κ + v) ^ b * (1 + b * ((u - v) / (κ + v))) =
      (κ + v) ^ b + b * (κ + v) ^ (b - 1) * (u - v) := by
    rw [Real.rpow_sub_one hκv.ne']
    ring
  have h7 : (κ + v) ^ (b - 1) ≤ κ ^ (b - 1) :=
    Real.rpow_le_rpow_of_nonpos hκ (by linarith) (by linarith)
  have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hb) (sub_nonneg.2 h)
  linarith

/-- A nonzero hopping entry joins sites at distance at most one. -/
private theorem stc_hop_dist {x z : Site l} (h : hopping l x z ≠ 0) : torusDist x z ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h0 : ∀ a : ZMod l, cyclicDist a a = 0 := fun a => by simp [cyclicDist]
  have hp : ∀ a : ZMod l, cyclicDist a (a + 1) ≤ 1 := fun a =>
    le_trans (min_le_right _ _) (by rwa [add_sub_cancel_left])
  have hm : ∀ a : ZMod l, cyclicDist a (a - 1) ≤ 1 := fun a =>
    le_trans (min_le_left _ _) (by rwa [sub_sub_cancel])
  have h4 : z = x + (1, 0) ∨ z = x - (1, 0) ∨ z = x + (0, 1) ∨ z = x - (0, 1) := by
    by_contra h5
    simp only [not_or] at h5
    exact h (by simp [hopping, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2])
  unfold torusDist
  rcases h4 with h4 | h4 | h4 | h4 <;> subst h4 <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero, h0]
  · exact max_le (hp _) zero_le_one
  · exact max_le (hm _) zero_le_one
  · exact max_le zero_le_one (hp _)
  · exact max_le zero_le_one (hm _)

private theorem stc_hop_norm (x z : Site l) : ‖hopping l x z‖ ≤
    (if z = x + (1, 0) then 1 else 0) + (if z = x - (1, 0) then 1 else 0) +
      (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then (1 : ℝ) else 0) := by
  have e : ∀ (p : Prop) [Decidable p], ‖(if p then 1 else 0 : ℂ)‖ = if p then (1 : ℝ) else 0 :=
    fun p _ => by split_ifs <;> simp
  simp only [hopping, of_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (e _).le (e _).le)) (e _).le)) (e _).le)

private theorem stc_hop_row (x : Site l) : ∑ z, ‖hopping l x z‖ ≤ 4 := by
  refine (Finset.sum_le_sum fun z _ => stc_hop_norm x z).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

private theorem stc_hop_column (z : Site l) : ∑ x, ‖hopping l x z‖ ≤ 4 := by
  refine (Finset.sum_le_sum fun x _ => stc_hop_norm x z).trans ?_
  have h1 : ∀ e x : Site l, (z = x + e) = (x = z - e) := fun e x =>
    propext ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have h2 : ∀ e x : Site l, (z = x - e) = (x = z + e) := fun e x =>
    propext ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- The split `W = e^{f+g}` of the conjugation of §14.6 at the scale `κ`: `g` takes values in an
interval of length `log(3/2)`, and `e^f` changes `C⁻¹` by row and column sums at most `1/8`. -/
private theorem stc_weight (d : RespData l) (hh : 0 < d.h) {L : Matrix (Site l) (Site l) ℂ}
    {Y R a a' b ζ σ κ : ℝ} (hY : 0 < Y) (hR : 0 < R)
    (hsd : Real.sqrt d.h ≤ Real.sqrt (Y * R))
    (hoff : ∀ x z, x ≠ z →
      ‖L x z‖ * Real.sqrt d.h ≤ 2 * ‖hopping l x z‖ * Real.sqrt (Y * R))
    (ha0 : 0 ≤ a') (ha : a' ≤ a) (hb : 0 < b) (hb1 : b ≤ 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) {F : Site l → ℝ} (hF : LipOne F) (hκ : 0 < κ)
    (hκa : a * κ ^ b ≤ Real.log (3 / 2))
    (hsmall : (128 * (a * b * κ ^ (b - 1))) ^ 2 * Y ≤ R) :
    ∃ f g : Site l → ℝ,
      conjW d a' ζ b R σ F = diagonal (fun x => ((Real.exp (f x + g x) : ℝ) : ℂ)) ∧
      conjW d a' ζ b R (-σ) F = diagonal (fun x => ((Real.exp (-(f x + g x)) : ℝ) : ℂ)) ∧
      (∀ x z, Real.exp (g x - g z) ≤ 3 / 2) ∧
      (∀ x, ∑ z, ‖((Real.exp (f x - f z) - 1 : ℝ) : ℂ) * L x z‖ ≤ 1 / 8) ∧
      ∀ z, ∑ x, ‖((Real.exp (f x - f z) - 1 : ℝ) : ℂ) * L x z‖ ≤ 1 / 8 := by
  set φ : Site l → ℝ := fun x => F x * Real.sqrt d.h / R with hφ
  set lam : ℝ := σ * (a' * ζ ^ b) with hlam
  set ψ : Site l → ℝ := fun x => (κ + φ x) ^ b - κ ^ b with hψ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x =>
    div_nonneg (mul_nonneg (hF.1 x) (Real.sqrt_nonneg _)) hR.le
  have hζb : ζ ^ b ≤ 1 := Real.rpow_le_one hζ hζ1 hb.le
  have hζb0 : 0 ≤ ζ ^ b := Real.rpow_nonneg hζ _
  have ha00 : 0 ≤ a := ha0.trans ha
  have hlama : |lam| ≤ a := by
    have h1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [hlam, abs_mul, h1, one_mul, abs_of_nonneg (mul_nonneg ha0 hζb0)]
    exact (mul_le_mul ha hζb hζb0 ha00).trans_eq (mul_one _)
  refine ⟨fun x => lam * ψ x, fun x => lam * (φ x ^ b - ψ x), ?_, ?_, ?_, ?_⟩
  · refine congrArg diagonal (funext fun x => ?_)
    have e : σ * (a' * ζ ^ b) * (F x * Real.sqrt d.h / R) ^ b =
        lam * ψ x + lam * (φ x ^ b - ψ x) := by
      rw [hlam, hφ]
      ring
    rw [e]
  · refine congrArg diagonal (funext fun x => ?_)
    have e : -σ * (a' * ζ ^ b) * (F x * Real.sqrt d.h / R) ^ b =
        -(lam * ψ x + lam * (φ x ^ b - ψ x)) := by
      rw [hlam, hφ]
      ring
    rw [e]
  · intro x z
    have hu : ∀ x, 0 ≤ φ x ^ b - ψ x ∧ φ x ^ b - ψ x ≤ κ ^ b := fun x => by
      have h1 := Real.rpow_add_le_add_rpow hκ.le (hφ0 x) hb.le hb1
      have h2 : φ x ^ b ≤ (κ + φ x) ^ b :=
        Real.rpow_le_rpow (hφ0 x) (by linarith) hb.le
      simp only [hψ]
      constructor <;> linarith
    have h1 : lam * (φ x ^ b - ψ x) - lam * (φ z ^ b - ψ z) ≤ Real.log (3 / 2) := by
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul hlama ?_ (abs_nonneg _) ha00).trans hκa
      rw [abs_sub_le_iff]
      constructor <;> linarith [(hu x).1, (hu x).2, (hu z).1, (hu z).2]
    exact (Real.exp_le_exp.2 h1).trans_eq (Real.exp_log (by norm_num))
  · set c1 : ℝ := a * b * κ ^ (b - 1) with hc1
    have hc10 : 0 ≤ c1 := mul_nonneg (mul_nonneg ha00 hb.le) (Real.rpow_nonneg hκ.le _)
    set q : ℝ := c1 * Real.sqrt (Y * R) / R with hq
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hc10 (Real.sqrt_nonneg _)) hR.le
    have hq1 : q ≤ 1 / 128 := by
      have h1 : 128 * c1 * Real.sqrt (Y * R) ≤ R := by
        refine le_of_pow_le_pow_left₀ two_ne_zero hR.le ?_
        rw [mul_pow, Real.sq_sqrt (mul_pos hY hR).le]
        have := mul_le_mul_of_nonneg_right hsmall hR.le
        nlinarith
      rw [hq, div_le_iff₀ hR]
      linarith
    have hterm : ∀ x z, ‖((Real.exp (lam * ψ x - lam * ψ z) - 1 : ℝ) : ℂ) * L x z‖ ≤
        ‖hopping l x z‖ / 32 := fun x z => by
      have hrhs : 0 ≤ ‖hopping l x z‖ / 32 := by positivity
      by_cases hxz : x = z
      · subst hxz
        simpa using hrhs
      by_cases hhop : hopping l x z = 0
      · have h1 := hoff x z hxz
        rw [hhop, norm_zero, mul_zero, zero_mul] at h1
        have h2 : ‖L x z‖ = 0 := le_antisymm
          (nonpos_of_mul_nonpos_left h1 (Real.sqrt_pos.2 hh)) (norm_nonneg _)
        rw [norm_mul, h2, mul_zero]
        exact hrhs
      have hFxz : |F x - F z| ≤ 1 := (hF.2 x z).trans (by exact_mod_cast stc_hop_dist hhop)
      have hφxz : |φ x - φ z| ≤ Real.sqrt d.h / R := by
        have e : φ x - φ z = (F x - F z) * (Real.sqrt d.h / R) := by
          simp only [hφ]
          ring
        rw [e, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hR.le)]
        exact (mul_le_mul_of_nonneg_right hFxz
          (div_nonneg (Real.sqrt_nonneg _) hR.le)).trans_eq (one_mul _)
      have hfd : |lam * ψ x - lam * ψ z| ≤ c1 * (Real.sqrt d.h / R) := by
        have h1 : |ψ x - ψ z| ≤ b * κ ^ (b - 1) * |φ x - φ z| := by
          have := stc_mvt hκ hb.le hb1 (hφ0 x) (hφ0 z)
          simpa only [hψ, sub_sub_sub_cancel_right] using this
        rw [← mul_sub, abs_mul, hc1]
        refine (mul_le_mul hlama (h1.trans (mul_le_mul_of_nonneg_left hφxz
          (mul_nonneg hb.le (Real.rpow_nonneg hκ.le _)))) (abs_nonneg _) ha00).trans_eq ?_
        ring
      have hfq : c1 * (Real.sqrt d.h / R) ≤ q := by
        rw [hq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsd hR.le) hc10
      have h1 : |Real.exp (lam * ψ x - lam * ψ z) - 1| ≤ 2 * (c1 * (Real.sqrt d.h / R)) :=
        (Real.abs_exp_sub_one_le (hfd.trans (hfq.trans (hq1.trans (by norm_num))))).trans
          (mul_le_mul_of_nonneg_left hfd zero_le_two)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (hoff x z hxz) (div_nonneg hc10 hR.le)
      have h3 : 2 * (c1 * (Real.sqrt d.h / R)) * ‖L x z‖ =
          2 * (c1 / R * (‖L x z‖ * Real.sqrt d.h)) := by ring
      have h4 : c1 / R * (2 * ‖hopping l x z‖ * Real.sqrt (Y * R)) =
          2 * ‖hopping l x z‖ * q := by
        rw [hq]
        ring
      have h5 := mul_le_mul_of_nonneg_left hq1 (norm_nonneg (hopping l x z))
      rw [h3]
      linarith
    constructor
    · intro x
      refine (Finset.sum_le_sum fun z _ => hterm x z).trans ?_
      rw [← Finset.sum_div]
      have := stc_hop_row x
      linarith
    · intro z
      refine (Finset.sum_le_sum fun x _ => hterm x z).trans ?_
      rw [← Finset.sum_div]
      have := stc_hop_column z
      linarith

/-! ### The state before the first join -/

/-- At the state before the first join with `‖ν − m/Y‖ ≤ 1/2`: the positive solution exists,
`h ≤ Yb^d` and `|C⁻¹_xz|√h ≤ 2|H_xz|√(Yb^d)` off the diagonal, `H` the hopping matrix. -/
private theorem stc_state {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk : StrictMono k)
    (hks : gridTime g (k 0) = dExp * Real.log 𝔟) (h𝔪 : 0 < 𝔪) (h𝔟 : 1 < 𝔟) (hY : 0 < m.im)
    (hY𝔪 : m.im ≤ 𝔪) {Δ : ℝ} (hΔ : Δ ≤ 1 / 2)
    (hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ Δ) :
    let d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
    RootState d ∧ Real.sqrt d.h ≤ Real.sqrt (m.im * 𝔟 ^ dExp) ∧
      ∀ x z, x ≠ z → ‖d.C⁻¹ x z‖ * Real.sqrt d.h ≤
        2 * ‖hopping l x z‖ * Real.sqrt (m.im * 𝔟 ^ dExp) := by
  intro d
  have hd : d = clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) := stagePreE_zero E 𝔪 𝔟 ρ m g ℰ k ω
  have hνd : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ := hν
  have hY0 : m.im ≠ 0 := hY.ne'
  have hsome : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome := by
    by_contra h
    rw [Option.not_isSome_iff_eq_none] at h
    have h1 := hνd 0
    have h2 : d.ν 0 = 0 := by
      rw [hd, h]
      change (0 : ℂ) / (m.im : ℂ) = 0
      rw [zero_div]
    have h3 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY0]
    have h4 := Complex.abs_im_le_norm (m / (m.im : ℂ))
    rw [h3, abs_one] at h4
    rw [h2, zero_sub, norm_neg] at h1
    linarith
  have hRS : RootState d := by
    have h1 : RootState (stagePreE E 𝔪 𝔟 ρ m g
        (fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) => (0 : Matrix (Site l) (Site l) ℝ)) k ω 0) :=
      rowBarrier_preRS (fun _ _ => isSymm_zero) hk h𝔪 hY h𝔟 0 hsome
    rw [stagePreE_zero] at h1
    rwa [hd]
  obtain ⟨ν, hνs⟩ := Option.isSome_iff_exists.1 hsome
  have hroot := typicalImproveSteps_rootPath_root E (1 / 𝔪) ρ m g ω (k 0) hνs
  rw [hνs, Option.getD_some] at hd
  set X := gridX g (1 / 𝔪) (k 0) ω with hX
  set β := remVar (1 / 𝔪) (gridTime g (k 0)) with hβdef
  set R := 𝔟 ^ dExp with hRdef
  set Y := m.im with hYdef
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hR0 : 0 < R := Real.rpow_pos_of_pos h𝔟0 _
  have hR1 : 1 ≤ R := Real.one_le_rpow h𝔟.le (by norm_num [dExp])
  have hβ : 0 < β := mul_pos (one_div_pos.2 h𝔪) (Real.exp_pos _)
  have h𝔪β : 𝔪 * β * R = 1 := by
    have e : Real.exp (-(dExp * Real.log 𝔟)) = R⁻¹ := by
      rw [Real.exp_neg, hRdef, Real.rpow_def_of_pos h𝔟0, mul_comm]
    rw [hβdef, hks, remVar, e]
    field_simp
  have hy : ∀ x, d.y x = (ν x).im / Y := fun x => by
    rw [hd]
    change (ν x / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hIm : ∀ x, Y / 2 ≤ (ν x).im := fun x => by
    have h1 : (d.ν x - m / (Y : ℂ)).im = (ν x).im / Y - 1 := by
      rw [Complex.sub_im, Complex.div_ofReal_im m, hYdef, div_self hY0, ← hYdef]
      change d.y x - 1 = _
      rw [hy]
    have h2 := (Complex.abs_im_le_norm _).trans (hνd x)
    rw [h1, abs_le] at h2
    have h3 : 1 / 2 ≤ (ν x).im / Y := by linarith [h2.1]
    rw [le_div_iff₀ hY] at h3
    linarith
  have hdm : d.m = 1 / (1 / 𝔪 * Y) := by rw [hd]; rfl
  have hdβ : d.β = Y ^ 2 * β := by rw [hd]; rfl
  have hdh : d.h = Y ^ 3 * β / 𝔪 := by
    rw [RespData.h, hdm, hdβ]
    field_simp
  have hsh : Real.sqrt d.h = Real.sqrt (Y * R) * (Y * β) := by
    have h1 : d.h = Y * R * (Y * β) ^ 2 := by
      rw [hdh, div_eq_iff h𝔪.ne']
      linear_combination -(Y ^ 3 * β) * h𝔪β
    rw [h1, Real.sqrt_mul (mul_pos hY hR0).le, Real.sqrt_sq (mul_pos hY hβ).le]
  have hYβ : Y * β ≤ 1 := by
    have h1 : Y * β ≤ 𝔪 * β := mul_le_mul_of_nonneg_right hY𝔪 hβ.le
    have h2 : 𝔪 * β * 1 ≤ 𝔪 * β * R :=
      mul_le_mul_of_nonneg_left hR1 (mul_pos h𝔪 hβ).le
    linarith
  refine ⟨hRS, ?_, fun x z hxz => ?_⟩
  · rw [hsh]
    exact (mul_le_mul_of_nonneg_left hYβ (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  set P := fieldPencil (respHam X) E β ν with hP
  have hPu : IsUnit P.det := hroot.1
  set r : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hr
  have hdy : ∀ x, 0 < d.y x := fun x => by
    rw [hy]
    exact div_pos (lt_of_lt_of_le (half_pos hY) (hIm x)) hY
  have hdβ0 : 0 < d.β := by rw [hdβ]; positivity
  have hr0 : ∀ x, r x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hdβ0 (hdy x))).ne'
  have hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := by rw [hd]; rfl
  have hC : d.C = diagonal r * d.G * diagonal r := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdβ0.le]
    rw [mul_diagonal, diagonal_mul]
    simp only [hr, RespData.C, of_apply, Real.sqrt_mul hdβ0.le]
    push_cast
    linear_combination -((Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ)) * hsq
  set Ri : Matrix (Site l) (Site l) ℂ := diagonal (fun x => (r x)⁻¹) with hRi
  have hinv : d.C⁻¹ = Ri * ((Y : ℂ) • P) * Ri := by
    refine inv_eq_right_inv ?_
    have h1 : diagonal r * Ri = 1 := by
      rw [hRi, diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun a => mul_inv_cancel₀ (hr0 a))
    have h2 : d.G * ((Y : ℂ) • P) = 1 := by
      rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hPu,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hY0, Complex.ofReal_one, one_smul]
    rw [hC]
    calc diagonal r * d.G * diagonal r * (Ri * ((Y : ℂ) • P) * Ri)
        = diagonal r * d.G * (diagonal r * Ri) * ((Y : ℂ) • P) * Ri := by
          simp only [Matrix.mul_assoc]
      _ = diagonal r * (d.G * ((Y : ℂ) • P)) * Ri := by
          rw [h1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, h1]
  have hPxz : P x z = hopping l x z := by
    simp [hP, fieldPencil, respHam, hxz]
  have hrn : ∀ x, Y * Real.sqrt (β / 2) ≤ ‖r x‖ := fun x => by
    rw [hr]
    change _ ≤ ‖((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (half_pos hβ).le, hdβ, hy]
    have h1 := mul_le_mul_of_nonneg_left (hIm x) (mul_pos hY hβ).le
    have h2 : Y ^ 2 * β * ((ν x).im / Y) = Y * β * (ν x).im := by
      field_simp
    linarith
  have hrr : Y ^ 2 * β / 2 ≤ ‖r x‖ * ‖r z‖ := by
    have h0 : 0 ≤ Y * Real.sqrt (β / 2) := mul_nonneg hY.le (Real.sqrt_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul (hrn x) (hrn z) h0 (norm_nonneg _))
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (half_pos hβ).le]
    ring
  have hCn : ‖d.C⁻¹ x z‖ ≤ 2 * ‖hopping l x z‖ / (Y * β) := by
    have hnY : ‖(Y : ℂ)‖ = Y := by rw [Complex.norm_real, Real.norm_of_nonneg hY.le]
    have e : ‖d.C⁻¹ x z‖ = Y * ‖hopping l x z‖ / (‖r x‖ * ‖r z‖) := by
      rw [hinv, hRi, mul_diagonal, diagonal_mul, Matrix.smul_apply, hPxz, smul_eq_mul, norm_mul,
        norm_mul, norm_mul, norm_inv, norm_inv, hnY]
      ring
    rw [e]
    refine (div_le_div_of_nonneg_left (mul_nonneg hY.le (norm_nonneg _))
      (by positivity) hrr).trans_eq ?_
    field_simp
  rw [hsh]
  refine (mul_le_mul_of_nonneg_right hCn (mul_nonneg (Real.sqrt_nonneg _)
    (mul_pos hY hβ).le)).trans_eq ?_
  have := (mul_pos hY hβ).ne'
  field_simp

/-- The bounds of `T = WC_ωW⁻¹` at a positive solution whose `C⁻¹` has the hopping entries off
the diagonal, from the bounds of `C_ω`. -/
private theorem stc_T (d : RespData l) (hd : RootState d) {Y R a a' b ζ σ κ w : ℝ} (hY : 0 < Y)
    (hR : 0 < R) (hsd : Real.sqrt d.h ≤ Real.sqrt (Y * R))
    (hoff : ∀ x z, x ≠ z →
      ‖d.C⁻¹ x z‖ * Real.sqrt d.h ≤ 2 * ‖hopping l x z‖ * Real.sqrt (Y * R))
    (ha0 : 0 ≤ a') (ha : a' ≤ a) (hb : 0 < b) (hb1 : b ≤ 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) {F : Site l → ℝ} (hF : LipOne F) (hκ : 0 < κ)
    (hκa : a * κ ^ b ≤ Real.log (3 / 2))
    (hsmall : (128 * (a * b * κ ^ (b - 1))) ^ 2 * Y ≤ R) (hw : 1 ≤ w)
    {T : Matrix (Site l) (Site l) ℂ}
    (hT : T = conjW d a' ζ b R σ F * passiveC d.C w * conjW d a' ζ b R (-σ) F) :
    (∀ v, eN (T *ᵥ v) ≤ 12 / 7 / w * eN v) ∧
    (∀ x, eN (fun z => T z x) ≤ 12 / 7 * Real.sqrt (d.m * d.mass x)) ∧
    ∀ B : ℝ, 0 ≤ B → (∀ v, wNorm 4 d.mass (passiveC d.C w *ᵥ v) ≤ B * eN v) →
      (∀ v, wNorm 4 d.mass (T *ᵥ v) ≤ 12 / 7 * B * eN v) ∧
      ∀ x, wNorm 4 d.mass (fun z => T z x) ≤
        3 / 2 * (wNorm 4 d.mass (fun z => passiveC d.C w z x) +
          B / 7 * Real.sqrt (d.m * d.mass x)) := by
  obtain ⟨L, hL, hC, -, -⟩ := passDiagNode_rootState d hd
  obtain ⟨-, hPsum, hrev, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  have hh : 0 < d.h := div_pos hd.1 hm
  have hoffL : ∀ x z, x ≠ z →
      ‖L x z‖ * Real.sqrt d.h ≤ 2 * ‖hopping l x z‖ * Real.sqrt (Y * R) := by
    intro x z hxz
    have e : d.C⁻¹ x z = L x z := by
      rw [hC, nonsing_inv_nonsing_inv _ (stc_unit_one hL), Matrix.sub_apply, Matrix.smul_apply,
        one_apply_ne hxz, smul_zero, sub_zero]
    rw [← e]
    exact hoff x z hxz
  obtain ⟨f, g, hW, hWi, hg, hrow, hcol⟩ := stc_weight d hh hY hR hsd hoffL ha0 ha hb hb1 hζ hζ1
    hσ hF hκ hκa hsmall
  have hP : passiveC d.C w = (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ :=
    stc_passiveC hL hC w
  -- the columns of `C`
  have hcolC : ∀ x, eN (fun z => d.C z x) = Real.sqrt (d.m * d.mass x) := fun x => by
    have e : ∀ u v : Site l, d.mass u * d.P u v = ‖d.C u v‖ ^ 2 / d.m := by
      intro u v
      have := (hmass u).ne'
      have := (hmass v).ne'
      have := hm.ne'
      rw [RespData.P, RespData.D]
      field_simp
    have hsym : ∀ z, ‖d.C z x‖ ^ 2 = d.m * d.mass x * d.P x z := fun z => by
      have h1 := hrev x z
      rw [e x z, e z x, div_left_inj₀ hm.ne'] at h1
      rw [← h1, mul_assoc, e x z]
      field_simp
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
    rw [stc_eN_sq, Real.sq_sqrt (mul_pos hm (hmass x)).le]
    simp only [hsym, ← Finset.mul_sum, hPsum x, mul_one]
  have hcol1 : ∀ x, eN (fun z => passiveC d.C w z x) ≤ Real.sqrt (d.m * d.mass x) := fun x => by
    rw [← hcolC x, hP, hC]
    exact stc_colw hL hw x
  obtain ⟨h1, h2, h3⟩ := stc_core hL hw f g hg hrow hcol (M := _) (T := T) rfl
    (by rw [hT, hW, hWi, hP])
  refine ⟨h1, fun x => (h2 x).trans ?_, fun B hB hCB => ?_⟩
  · rw [← hP]
    exact mul_le_mul_of_nonneg_left (hcol1 x) (by norm_num)
  · rw [hP] at hCB
    obtain ⟨h4, h5⟩ := h3 d.mass hmass B hB hCB
    refine ⟨h4, fun x => (h5 x).trans ?_⟩
    rw [← hP]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcol1 x)
      (div_nonneg hB (by norm_num)))) (by norm_num)

/-- `‖Ce_x‖_{4,c} ≤ √(Kc_x) J₀^{1/4}`. -/
private theorem stc_col4 (d : RespData l) (hd : RootState d) {t : ℝ} (ht : 0 ≤ t)
    (hJ : d.J 0 ≤ t ^ 4) (x : Site l) :
    wNorm 4 d.mass (fun z => d.C z x) ≤ Real.sqrt (d.m * d.mass x) * t := by
  obtain ⟨-, -, hrev, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  have hmx : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  have e : ∀ u v : Site l, d.mass u * d.P u v = ‖d.C u v‖ ^ 2 / d.m := by
    intro u v
    have := (hmass u).ne'
    have := (hmass v).ne'
    have := hm.ne'
    rw [RespData.P, RespData.D]
    field_simp
  have hsym : ∀ z, ‖d.C z x‖ ^ 2 = ‖d.C x z‖ ^ 2 := fun z => by
    have h1 := hrev x z
    rw [e x z, e z x, div_left_inj₀ hm.ne'] at h1
    exact h1.symm
  have hsum : ∑ z, d.mass z * d.D x z ^ 2 ≤ d.J 0 := by
    have h1 : d.J 0 = ⨆ a, ∑ b, d.mass b * d.D a b ^ 2 := by
      unfold RespData.J
      simp
    rw [h1]
    exact le_ciSup (f := fun a => ∑ b, d.mass b * d.D a b ^ 2) (Set.finite_range _).bddAbove x
  refine stc_w4_le hmass (mul_nonneg (Real.sqrt_nonneg _) ht) ?_
  have h2 : ∑ z, (d.mass z)⁻¹ * ‖d.C z x‖ ^ 4 =
      (d.m * d.mass x) ^ 2 * ∑ z, d.mass z * d.D x z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := (hmass x).ne'
    have := (hmass z).ne'
    have := hm.ne'
    rw [show ‖d.C z x‖ ^ 4 = (‖d.C z x‖ ^ 2) ^ 2 by ring, hsym, RespData.D]
    field_simp
  have h3 : (Real.sqrt (d.m * d.mass x) * t) ^ 4 = (d.m * d.mass x) ^ 2 * t ^ 4 := by
    rw [mul_pow, show Real.sqrt (d.m * d.mass x) ^ 4 = (Real.sqrt (d.m * d.mass x) ^ 2) ^ 2 by
      ring, Real.sq_sqrt hmx.le]
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left (hsum.trans hJ) (sq_nonneg _)

/-- (14.7) [wa:scalar] as a bound from `ℓ²` to `L⁴(c)`. -/
private theorem stc_C4 (d : RespData l) (hd : RootState d) {B : ℝ} (hB : 0 ≤ B)
    (h : 2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) ≤ B ^ 4) (v : Site l → ℂ) :
    wNorm 4 d.mass (d.C *ᵥ v) ≤ B * eN v := by
  obtain ⟨C, -, hsc⟩ := wa_scalar
  have h1 := (hsc l d hd).1 v
  have h2 : wNorm 2 d.mass v = eN v := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    norm_num
  rw [h2] at h1
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg hB (norm_nonneg _)) ?_
  rw [mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) 4))

/-- The interpolation of the bound of `C_ω` from `ℓ²` to `L⁴(c)`: the bound of `C` and the Ward
bound `(C_PK/ω³)^{1/4}` from `p_{ω,x} ≤ C_P`, with weights `1/3` and `2/3`. -/
private theorem stc_Cw4 (d : RespData l) (hd : RootState d) {w CP B M : ℝ} (hw : 1 ≤ w)
    (hCP : 0 ≤ CP) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hC4 : ∀ v : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ v) ≤ B * eN v)
    (hpass : ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP)
    (hmix : B ^ 4 * (CP * d.m / w ^ 3) ^ 2 ≤ (M ^ 4) ^ 3) (v : Site l → ℂ) :
    wNorm 4 d.mass (passiveC d.C w *ᵥ v) ≤ M * eN v := by
  obtain ⟨L, hL, hC, -, -⟩ := passDiagNode_rootState d hd
  obtain ⟨-, -, -, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw
  set n := eN v with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  set f := passiveC d.C w *ᵥ v with hf
  set S := ∑ a, (d.mass a)⁻¹ * ‖f a‖ ^ 4 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ =>
    mul_nonneg (inv_nonneg.2 (hmass a).le) (by positivity)
  have hP := stc_passiveC hL hC w
  -- through `C`
  have h1 : S ≤ B ^ 4 * n ^ 4 := by
    obtain ⟨u, hu, he⟩ := stc_factor hL hw v
    have e : f = d.C *ᵥ u := by rw [hf, hP, he, ← hC]
    have h2 := pow_le_pow_left₀ (stc_w4_nonneg hmass _)
      ((hC4 u).trans (mul_le_mul_of_nonneg_left hu hB)) 4
    rwa [← e, stc_w4_pow hmass, mul_pow] at h2
  -- through the Ward identity
  have h3 : S ≤ CP * d.m / w ^ 3 * n ^ 4 := by
    have hfn : w * eN f ≤ n := by
      have h4 := stc_low hL w f
      have e : (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ f = v := by
        rw [hf, hP, mulVec_mulVec, mul_nonsing_inv _ (stc_unit hL hw0), one_mulVec]
      rwa [e, ← hn] at h4
    have hfz : ∀ z, ‖f z‖ ^ 2 ≤ CP * d.m * d.mass z / w * n ^ 2 := fun z => by
      have h5 : ‖f z‖ ≤ ∑ y, ‖passiveC d.C w z y‖ * ‖v y‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => norm_mul _ _)
      have h6 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖passiveC d.C w z y‖)
        (fun y => ‖v y‖)
      have h7 : ∑ y, ‖passiveC d.C w z y‖ ^ 2 ≤ CP * d.m * d.mass z / w := by
        rw [stc_ward hL hC hw0 z]
        refine div_le_div_of_nonneg_right ?_ hw0.le
        have h8 := (div_le_iff₀ (mul_pos hm (hmass z))).1 (hpass z)
        linarith
      rw [hn, stc_eN_sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans (h6.trans
        (mul_le_mul_of_nonneg_right h7 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have h9 : S ≤ CP * d.m / w * n ^ 2 * eN f ^ 2 := by
      rw [hS, stc_eN_sq f, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have h10 := mul_le_mul_of_nonneg_right (hfz z) (sq_nonneg ‖f z‖)
      have h11 := mul_le_mul_of_nonneg_left h10 (inv_nonneg.2 (hmass z).le)
      have := (hmass z).ne'
      have e : (d.mass z)⁻¹ * ‖f z‖ ^ 4 = (d.mass z)⁻¹ * (‖f z‖ ^ 2 * ‖f z‖ ^ 2) := by ring
      rw [e]
      refine h11.trans_eq ?_
      field_simp
    have h12 : eN f ≤ n / w := by
      rw [le_div_iff₀ hw0, mul_comm]
      exact hfn
    refine h9.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h12 2)
      (by positivity)).trans_eq ?_)
    ring
  refine stc_w4_le hmass (mul_nonneg hM hn0) ?_
  rw [← hS, mul_pow]
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  have h13 := mul_le_mul h1 (pow_le_pow_left₀ hS0 h3 2) (sq_nonneg _) (by positivity)
  have h14 := mul_le_mul_of_nonneg_right hmix (pow_nonneg hn0 12)
  calc S ^ 3 = S * S ^ 2 := by ring
    _ ≤ B ^ 4 * n ^ 4 * (CP * d.m / w ^ 3 * n ^ 4) ^ 2 := h13
    _ = B ^ 4 * (CP * d.m / w ^ 3) ^ 2 * n ^ 12 := by ring
    _ ≤ (M ^ 4) ^ 3 * n ^ 12 := h14
    _ = (M ^ 4 * n ^ 4) ^ 3 := by ring

/-! ### The thresholds -/

/-- The thresholds in `𝔪` of the two conjugation lines: `Y ≤ 𝔪`, the smallness `K²Y ≤ 𝔟^d` of
the conjugation and the two gains of the fourth norms. -/
private theorem stc_large {Ab : ℝ} (hAb : 1 ≤ Ab) (C₀ K Γ : ℝ) :
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 𝔟 Y : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 0 < Y →
      Y ≤ C₀ * (2 + Real.log 𝔪) → 0 < 𝔪 ∧ 1 < 𝔟 ∧ Y ≤ 𝔪 ∧ K ^ 2 * Y ≤ 𝔟 ^ dExp ∧
        6 ≤ 𝔟 ^ (dExp / 144 - dExp / 50000) ∧ Γ ≤ 𝔟 ^ (dExp / 432 - dExp / 10 ^ 8) := by
  have hAb0 : 0 < Ab := by linarith
  have hlog : ∀ (A p : ℝ), 0 < p → ∀ᶠ x : ℝ in Filter.atTop, A * (2 + Real.log x) ≤ x ^ p := by
    intro A p hp
    have h1 : Filter.Tendsto (fun x : ℝ => A * (2 * x ^ (-p) + Real.log x / x ^ p))
        Filter.atTop (nhds (A * (2 * 0 + 0))) :=
      (((tendsto_rpow_neg_atTop hp).const_mul 2).add
        (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).const_mul A
    rw [mul_zero, add_zero, mul_zero] at h1
    filter_upwards [h1.eventually_le_const one_pos, Filter.eventually_gt_atTop 0] with x hx hx0
    have h2 : 0 < x ^ p := Real.rpow_pos_of_pos hx0 _
    have e : A * (2 * x ^ (-p) + Real.log x / x ^ p) = A * (2 + Real.log x) / x ^ p := by
      rw [Real.rpow_neg hx0.le]
      ring
    rwa [e, div_le_one h2] at hx
  have hgain : ∀ (e c : ℝ), 0 < e → ∀ᶠ x : ℝ in Filter.atTop, c ≤ x ^ (1 / Ab * e) :=
    fun e c he =>
      (tendsto_rpow_atTop (mul_pos (one_div_pos.2 hAb0) he)).eventually_ge_atTop c
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  obtain ⟨𝔪₁, h⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop (2 : ℝ)).and
    ((hlog (K ^ 2 * C₀) (1 / Ab * dExp) (mul_pos (one_div_pos.2 hAb0) hd)).and
      ((hlog C₀ 1 one_pos).and
        ((hgain (dExp / 144 - dExp / 50000) 6 (by norm_num [dExp])).and
          (hgain (dExp / 432 - dExp / 10 ^ 8) Γ (by norm_num [dExp]))))))
  refine ⟨𝔪₁, fun 𝔪 𝔟 Y h𝔪 h𝔟 h𝔪𝔟 hY hYu => ?_⟩
  obtain ⟨h2, h3, h4, h5, h6⟩ := h 𝔪 h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hr : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
    have h7 := Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (one_div_pos.2 hAb0).le
    rwa [← Real.rpow_mul h𝔟.le, mul_one_div_cancel hAb0.ne', Real.rpow_one] at h7
  have hpow : ∀ e : ℝ, 0 ≤ e → 𝔪 ^ (1 / Ab * e) ≤ 𝔟 ^ e := fun e he => by
    rw [Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hr he
  have h𝔟1 : 1 < 𝔟 :=
    lt_of_lt_of_le (Real.one_lt_rpow (by linarith) (one_div_pos.2 hAb0)) hr
  rw [Real.rpow_one] at h4
  refine ⟨h𝔪0, h𝔟1, hYu.trans h4, ?_, h5.trans (hpow _ (by norm_num [dExp])),
    h6.trans (hpow _ (by norm_num [dExp]))⟩
  refine (mul_le_mul_of_nonneg_left hYu (sq_nonneg K)).trans (le_trans (le_of_eq ?_)
    (h3.trans (hpow _ hd.le)))
  ring

/-- `Γq ≤ 𝔟^{−e₂}` from `q ≤ 𝔟^{−e₁}` and `Γ ≤ 𝔟^{e₁−e₂}`. -/
private theorem stc_gain {𝔟 Γ q e₁ e₂ : ℝ} (h𝔟 : 0 < 𝔟) (hΓ : Γ ≤ 𝔟 ^ (e₁ - e₂))
    (hq : q ≤ 𝔟 ^ (-e₁)) (hq0 : 0 ≤ q) : Γ * q ≤ 𝔟 ^ (-e₂) := by
  refine (mul_le_mul hΓ hq hq0 (Real.rpow_nonneg h𝔟.le _)).trans_eq ?_
  rw [← Real.rpow_add h𝔟]
  congr 1
  ring

/-- `q = (J₀/K)^{1/36} ≤ 𝔟^{−d/432}` and `q³⁶K = J₀` from `J₀ ≤ K𝔟^{−d/12}`. -/
private theorem stc_q (d : RespData l) (hd : RootState d) {𝔟 : ℝ} (h𝔟 : 0 < 𝔟)
    (hJ : d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12))) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 𝔟 ^ (-(dExp / 432)) ∧ d.J 0 = q ^ 36 * d.m ∧
      (d.J 0 / d.m) ^ (1 / 3 : ℝ) = q ^ 12 := by
  obtain ⟨-, -, -, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hmass b).le (by simp)) (sq_nonneg _)
  set ε := d.J 0 / d.m with hε
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hεb : ε ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [hε, div_le_iff₀ hm, mul_comm]
    exact hJ
  refine ⟨ε ^ (1 / 36 : ℝ), Real.rpow_nonneg hε0 _, ?_, ?_, ?_⟩
  · refine (Real.rpow_le_rpow hε0 hεb (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul h𝔟.le]
    congr 1
    ring
  · have e : (ε ^ (1 / 36 : ℝ)) ^ 36 = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]
      norm_num
    rw [e, hε, div_mul_cancel₀ _ hm.ne']
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]
    congr 1
    norm_num

/-- The tail of a line at the state before the first join, past the thresholds of `stc_large` and
with `Δ ≤ 1/2`, at `C ≥ 2`. -/
private theorem stc_tail {U : UnitFrame} {c₀ C₀ cf Cf cg : ℝ} (hc₀ : 0 < c₀)
    (hU : U.OK c₀ C₀ cf Cf cg) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF L₀s K Γ : ℝ) {X : BodyFn}
    (h : ∀ (L₀ Cs : ℝ) (jmax : ℕ) (C ϑ 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
      (Fam : Finset (Site l → ℝ)), FamOK Fam CF → 2 ≤ C → 0 < 𝔪 → 1 < 𝔟 → 0 < m.im →
      m.im ≤ 𝔪 → K ^ 2 * m.im ≤ 𝔟 ^ dExp → 6 ≤ 𝔟 ^ (dExp / 144 - dExp / 50000) →
      Γ ≤ 𝔟 ^ (dExp / 432 - dExp / 10 ^ 8) → U.delta ⟨Cs, jmax, C, ϑ⟩ 𝔟 m.im ≤ 1 / 2 →
      StrictMono k → gridTime g (k 0) = dExp * Real.log 𝔟 →
      X L₀ Cs jmax C ϑ 𝔪 𝔟 l E m n Ωs P g N k Fam) : AsmTail U Ab B₀ CF L₀s X := by
  obtain ⟨hbase, hroot, -, -, hdelta, -⟩ := hU
  obtain ⟨𝔪b, hbase⟩ := hbase Ab
  obtain ⟨𝔪r, hroot⟩ := hroot Ab
  obtain ⟨𝔪l, hlarge⟩ := stc_large hAb C₀ K Γ
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨2, 1, two_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC, hϑ, -⟩ := hok
  simp only at hC hϑ
  obtain ⟨𝔪d, hdelta⟩ := hdelta ⟨Cs, jmax, C, ϑ⟩ hϑ (lt_of_lt_of_le two_pos hC) (1 / 2)
    one_half_pos Ab
  refine ⟨0, max (max 𝔪b 𝔪r) (max 𝔪l 𝔪d), fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := h𝔪
  obtain ⟨b1, -, b3, -, -, -, -, -, b9⟩ := hbase B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  obtain ⟨r1, r2, -⟩ := hroot B₀ L₀ 0 𝔪 𝔟 l E m n g N k m2 hf
  have hY : 0 < m.im := lt_of_lt_of_le hc₀ r1
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hlarge 𝔪 𝔟 m.im m3 b1 b3 hY r2
  exact h L₀ Cs jmax C ϑ 𝔪 𝔟 l E m n Ωs P g N k Fam hF hC t1 t2 hY t3 t4 t5 t6
    (hdelta B₀ L₀ 0 𝔪 𝔟 l E m n g N k m4 hf).2 b9.1 b9.2.2.1

/-- The scale `κ` of the regularized weight: `aκ^b ≤ log(3/2)`. -/
private theorem stc_kappa {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ κ : ℝ, 0 < κ ∧ a * κ ^ b ≤ Real.log (3 / 2) := by
  have hL : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h1 : 0 < Real.log (3 / 2) / (1 + a) := div_pos hL (by linarith)
  refine ⟨(Real.log (3 / 2) / (1 + a)) ^ b⁻¹, Real.rpow_pos_of_pos h1 _, ?_⟩
  rw [Real.rpow_inv_rpow h1.le hb.ne', mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-! ### The two lines -/

/-- The active conjugation line of §14.6 before the first join, over every frame, for `L₁ ≥ 2`. -/
theorem start_active : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK → 2 ≤ t6.L₁ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm s s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
        t6.L₁)) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU t2 _ Ab hAb B₀ DS aρ CF _ _ t6 h6 hL₁
  obtain ⟨-, -, hb, hb1, -, -, -, hζ, hζ1, haac, -⟩ := h6
  obtain ⟨κ, hκ, hκa⟩ := stc_kappa haac hb
  refine stc_tail hc₀ hU hAb B₀ CF t6.L₀s (128 * (t6.aac * t6.bS * κ ^ (t6.bS - 1))) 1 ?_
  intro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam hFam hC h𝔪 h𝔟 hY hY𝔪 hsmall h6 _ hΔ hk
    hks t8 s₀ A B _ c ω _ ℰ d hord
  obtain ⟨hν, -, -, -, -, hJ, hB, -, -, -, -, -⟩ := hord
  obtain ⟨hd, hsd, hoff⟩ := stc_state E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω hk hks h𝔪 h𝔟 hY
    hY𝔪 hΔ hν
  change RootState d at hd
  change Real.sqrt d.h ≤ _ at hsd
  change ∀ x z, x ≠ z → ‖d.C⁻¹ x z‖ * Real.sqrt d.h ≤ _ at hoff
  have h𝔟0 : 0 < 𝔟 := by linarith
  set R := 𝔟 ^ dExp with hRdef
  have hR : 0 < R := Real.rpow_pos_of_pos h𝔟0 _
  have hζs : zetaRamp t6.ζm (gridTime g (k 0)) (gridTime g (k 0)) = t6.ζm := by
    rw [zetaRamp, sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right hζ1]
  have hcap : capLen c.𝔟 c.s₀ (gridTime g (k 0)) = R := by
    change max 1 (𝔟 ^ dExp * Real.exp (-(gridTime g (k 0) - dExp * Real.log 𝔟) / 4)) = R
    rw [hks, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, ← hRdef]
    exact max_eq_right (Real.one_le_rpow h𝔟.le (by norm_num [dExp]))
  change ActiveConjLine d (↑Fam) 𝔟 t6.aac (zetaRamp t6.ζm (gridTime g (k 0)) (gridTime g (k 0)))
    t6.bS (capLen c.𝔟 c.s₀ (gridTime g (k 0))) C t6.L₁
  rw [hζs, hcap]
  have hJm : d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) := hJ.trans hB
  obtain ⟨q, hq0, hqb, hJq, hJ3⟩ := stc_q d hd h𝔟0 hJm
  obtain ⟨-, -, -, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  set κ4 := d.m ^ (1 / 4 : ℝ) with hκ4
  have hκ40 : 0 ≤ κ4 := Real.rpow_nonneg hm.le _
  have hκ4m : κ4 ^ 4 = d.m := by
    rw [hκ4, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  have hq1 : q ≤ 1 :=
    hqb.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔟.le (by norm_num [dExp]))
  have hq3 : q ^ 3 ≤ 𝔟 ^ (-(dExp / 144)) := by
    refine (pow_le_pow_left₀ hq0 hqb 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
    congr 1
    push_cast
    ring
  have hC4 : ∀ v : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ v) ≤ 2 * κ4 * q ^ 3 * eN v := by
    refine stc_C4 d hd (by positivity) ?_
    rw [hJ3, show (2 * κ4 * q ^ 3) ^ 4 = 16 * κ4 ^ 4 * q ^ 12 by ring, hκ4m]
    have : 0 ≤ d.m * q ^ 12 := mul_nonneg hm.le (pow_nonneg hq0 12)
    linarith
  intro a' ha0 ha F hF σ hσ T
  have hT : T = conjW d a' t6.ζm t6.bS R σ F * passiveC d.C 1 *
      conjW d a' t6.ζm t6.bS R (-σ) F := by
    obtain ⟨L, hL, hCL, -, -⟩ := passDiagNode_rootState d hd
    have e : passiveC d.C 1 = d.C := by
      rw [stc_passiveC hL hCL, Complex.ofReal_one, mul_one, ← hCL]
    rw [e]
  have hsmall' : (128 * (t6.aac * t6.bS * κ ^ (t6.bS - 1))) ^ 2 * m.im ≤ R := hsmall
  obtain ⟨h1, h2, h3⟩ := stc_T d hd hY hR hsd hoff ha0 ha hb hb1.le hζ.le hζ1 hσ (hFam.1 F hF)
    hκ hκa hsmall' le_rfl hT
  have hC1 : passiveC d.C 1 = d.C := by
    obtain ⟨L, hL, hCL, -, -⟩ := passDiagNode_rootState d hd
    rw [stc_passiveC hL hCL, Complex.ofReal_one, mul_one, ← hCL]
  rw [hC1] at h3
  obtain ⟨h4, h5⟩ := h3 (2 * κ4 * q ^ 3) (by positivity) hC4
  refine ⟨fun v => ?_, fun x => ?_, 12 / 7 * (2 * κ4 * q ^ 3), 27 / 14 * κ4 * q ^ 3, ?_,
    fun v => ?_, fun x => ?_⟩
  · have h7 : eN (T *ᵥ v) ≤ t6.L₁ * eN v := by
      refine (h1 v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      norm_num
      linarith
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    rwa [mul_pow, stc_eN_sq, stc_eN_sq] at h8
  · have h7 := h2 x
    rw [EuclideanSpace.norm_eq] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · have h7 : 6 * q ^ 3 ≤ 𝔟 ^ (-(dExp / 50000)) :=
      stc_gain h𝔟0 (e₁ := dExp / 144) (e₂ := dExp / 50000) h6 hq3 (pow_nonneg hq0 3)
    have h8 := mul_le_mul_of_nonneg_left h7 hκ40
    have h9 : 0 ≤ κ4 * q ^ 3 := mul_nonneg hκ40 (pow_nonneg hq0 3)
    linarith
  · have h7 := h4 v
    rwa [EuclideanSpace.norm_eq] at h7
  · have hJ4 : d.J 0 ≤ (κ4 * q ^ 9) ^ 4 := by
      rw [hJq, ← hκ4m]
      exact le_of_eq (by ring)
    have h7 := stc_col4 d hd (mul_nonneg hκ40 (pow_nonneg hq0 9)) hJ4 x
    refine (h5 x).trans ?_
    have h8 : κ4 * q ^ 9 ≤ κ4 * q ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by norm_num)) hκ40
    have h9 := mul_le_mul_of_nonneg_left h8 (Real.sqrt_nonneg (d.m * d.mass x))
    linarith

/-- The passive conjugation line of §14.6 before the first join, over every frame, for `L₂ > 32`. -/
theorem start_passive : FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK → 32 < t6.L₂ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      PassConjLine d Fam c.𝔪 c.𝔟 t6.ap (zetaRamp t6.ζm s s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C
        t6.L₂)) := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ _ _ _ hU t2 h2t Ab hAb B₀ DS aρ CF _ _ t6 h6 hL₂
  obtain ⟨-, -, hb, hb1, -, -, -, hζ, hζ1, -, hap, -⟩ := h6
  obtain ⟨κ, hκ, hκa⟩ := stc_kappa hap hb
  have hCP : 0 < t2.CP := lt_of_lt_of_le h2t.2.2.2.1 h2t.2.2.2.2
  set p := t2.CP ^ (1 / 6 : ℝ) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hCP.le _
  have hp6 : p ^ 6 = t2.CP := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hCP.le]
    norm_num
  refine stc_tail hc₀ hU hAb B₀ CF t6.L₀s (128 * (t6.ap * t6.bS * κ ^ (t6.bS - 1)))
    (2 * (1 + 2 * p)) ?_
  intro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam hFam hC h𝔪 h𝔟 hY hY𝔪 hsmall _ hΓ hΔ hk
    hks t8 s₀ A B _ c ω _ ℰ d hord
  obtain ⟨hν, -, -, -, -, hJ, hB, -, -, hpass, -, -⟩ := hord
  obtain ⟨hd, hsd, hoff⟩ := stc_state E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω hk hks h𝔪 h𝔟 hY
    hY𝔪 hΔ hν
  change RootState d at hd
  change Real.sqrt d.h ≤ _ at hsd
  change ∀ x z, x ≠ z → ‖d.C⁻¹ x z‖ * Real.sqrt d.h ≤ _ at hoff
  have h𝔟0 : 0 < 𝔟 := by linarith
  set R := 𝔟 ^ dExp with hRdef
  have hR : 0 < R := Real.rpow_pos_of_pos h𝔟0 _
  have hζs : zetaRamp t6.ζm (gridTime g (k 0)) (gridTime g (k 0)) = t6.ζm := by
    rw [zetaRamp, sub_self, zero_div, Real.exp_zero, mul_one, min_eq_right hζ1]
  have hcap : capLen c.𝔟 c.s₀ (gridTime g (k 0)) = R := by
    change max 1 (𝔟 ^ dExp * Real.exp (-(gridTime g (k 0) - dExp * Real.log 𝔟) / 4)) = R
    rw [hks, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, ← hRdef]
    exact max_eq_right (Real.one_le_rpow h𝔟.le (by norm_num [dExp]))
  change PassConjLine d (↑Fam) 𝔪 𝔟 t6.ap
    (zetaRamp t6.ζm (gridTime g (k 0)) (gridTime g (k 0)))
    t6.bS (capLen c.𝔟 c.s₀ (gridTime g (k 0))) C t6.L₂
  rw [hζs, hcap]
  have hJm : d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) := hJ.trans hB
  obtain ⟨q, hq0, hqb, hJq, hJ3⟩ := stc_q d hd h𝔟0 hJm
  obtain ⟨-, -, -, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  set κ4 := d.m ^ (1 / 4 : ℝ) with hκ4
  have hκ40 : 0 ≤ κ4 := Real.rpow_nonneg hm.le _
  have hκ4m : κ4 ^ 4 = d.m := by
    rw [hκ4, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  have hΓq : 2 * (1 + 2 * p) * q ≤ 𝔟 ^ (-(dExp / 10 ^ 8)) :=
    stc_gain h𝔟0 (e₁ := dExp / 432) (e₂ := dExp / 10 ^ 8) hΓ hqb hq0
  have hC4 : ∀ v : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ v) ≤ 2 * κ4 * q ^ 3 * eN v := by
    refine stc_C4 d hd (by positivity) ?_
    rw [hJ3, show (2 * κ4 * q ^ 3) ^ 4 = 16 * κ4 ^ 4 * q ^ 12 by ring, hκ4m]
    have : 0 ≤ d.m * q ^ 12 := mul_nonneg hm.le (pow_nonneg hq0 12)
    linarith
  intro w hw a' ha0 ha F hF σ hσ T
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw
  have hap' : a' ≤ t6.ap := by
    refine ha.trans ?_
    unfold passRate
    split_ifs
    · exact le_rfl
    · linarith
  have hsmall' : (128 * (t6.ap * t6.bS * κ ^ (t6.bS - 1))) ^ 2 * m.im ≤ R := hsmall
  obtain ⟨h1, -, h3⟩ := stc_T d hd hY hR hsd hoff ha0 hap' hb hb1.le hζ.le hζ1 hσ (hFam.1 F hF)
    hκ hκa hsmall' hw (rfl : T = _)
  set s := Real.sqrt w with hs
  have hs2 : s ^ 2 = w := Real.sq_sqrt hw0.le
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hw
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  set M := 2 * p * κ4 * q / s with hM
  have hM0 : 0 ≤ M := by positivity
  have hCw : ∀ v : Site l → ℂ, wNorm 4 d.mass (passiveC d.C w *ᵥ v) ≤ M * eN v := by
    refine stc_Cw4 d hd hw hCP.le (B := 2 * κ4 * q ^ 3) (by positivity) hM0 hC4
      (fun x => hpass w hw x) ?_
    have e1 : t2.CP * d.m / w ^ 3 = p ^ 6 * κ4 ^ 4 / s ^ 6 := by
      rw [hp6, hκ4m, ← hs2]
      ring
    have e2 : (2 * κ4 * q ^ 3) ^ 4 * (p ^ 6 * κ4 ^ 4 / s ^ 6) ^ 2 =
        16 * (p * κ4 * q / s) ^ 12 := by
      field_simp
      ring
    have e3 : (M ^ 4) ^ 3 = 4096 * (p * κ4 * q / s) ^ 12 := by
      rw [hM]
      ring
    rw [e1, e2, e3]
    have : 0 ≤ (p * κ4 * q / s) ^ 12 := by positivity
    linarith
  obtain ⟨h4, h5⟩ := h3 M hM0 hCw
  have hpow0 : 0 ≤ 𝔟 ^ (-(dExp / 10 ^ 8)) := Real.rpow_nonneg h𝔟0.le _
  have hCpow : 2 * 𝔟 ^ (-(dExp / 10 ^ 8)) ≤ C * 𝔟 ^ (-(dExp / 10 ^ 8)) :=
    mul_le_mul_of_nonneg_right hC hpow0
  have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
  refine ⟨?_, fun v => ?_, fun x => ?_⟩
  · have h7 : ∀ v : Site l → ℂ, eN (((w : ℂ) • T) *ᵥ v) ≤ t6.L₂ * eN v := fun v => by
      rw [smul_mulVec, WithLp.toLp_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hw0.le]
      refine (mul_le_mul_of_nonneg_left (h1 v) hw0.le).trans ?_
      have e : w * (12 / 7 / w * eN v) = 12 / 7 * eN v := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    intro v
    have h8 := pow_le_pow_left₀ (norm_nonneg _) (h7 v) 2
    rwa [mul_pow, stc_eN_sq, stc_eN_sq] at h8
  · have h7 := h4 v
    rw [EuclideanSpace.norm_eq] at h7
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    change 12 / 7 * M ≤ C * κ4 * 𝔟 ^ (-(dExp / 10 ^ 8)) / s
    have h8 : 12 / 7 * (2 * p * q) ≤ C * 𝔟 ^ (-(dExp / 10 ^ 8)) := by
      have h9 : 12 / 7 * (2 * p * q) ≤ 2 * (2 * (1 + 2 * p) * q) := by linarith
      linarith
    have h10 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hκ40) hs0.le
    calc 12 / 7 * M = κ4 * (12 / 7 * (2 * p * q)) / s := by
          rw [hM]
          ring
      _ ≤ κ4 * (C * 𝔟 ^ (-(dExp / 10 ^ 8))) / s := h10
      _ = C * κ4 * 𝔟 ^ (-(dExp / 10 ^ 8)) / s := by ring
  · set N0 := Real.sqrt (d.m * d.mass x) with hN0
    have hN00 : 0 ≤ N0 := Real.sqrt_nonneg _
    have hsq : Real.sqrt (w * d.m * d.mass x) = s * N0 := by
      rw [mul_assoc, Real.sqrt_mul hw0.le]
    have hq1 : q ≤ 1 :=
      hqb.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔟.le (by norm_num [dExp]))
    have hJ4 : d.J 0 ≤ (κ4 * q ^ 9) ^ 4 := by
      rw [hJq, ← hκ4m]
      exact le_of_eq (by ring)
    have hCx : wNorm 4 d.mass (fun z => d.C z x) ≤ N0 * (κ4 * q ^ 9) :=
      stc_col4 d hd (mul_nonneg hκ40 (pow_nonneg hq0 9)) hJ4 x
    have hGx : wNorm 4 d.mass (fun z => passiveC d.C w z x) ≤
        N0 * (κ4 * q ^ 9) + (w - 1) * (M * N0) := by
      obtain ⟨L, hL, hCL, -, -⟩ := passDiagNode_rootState d hd
      have hdiff : passiveC d.C w = d.C + (Complex.I * ((w - 1 : ℝ) : ℂ)) •
          (passiveC d.C w * d.C) := by
        rw [stc_passiveC hL hCL, hCL]
        exact stc_diff hL hw
      have hcx : eN (fun z => d.C z x) = N0 := by
        have h7 : ∑ z, ‖d.C z x‖ ^ 2 = d.m * d.mass x := by
          obtain ⟨-, hPsum, hrev, -, -, -, -⟩ := field_markov d hd
          have e : ∀ u v : Site l, d.mass u * d.P u v = ‖d.C u v‖ ^ 2 / d.m := by
            intro u v
            have := (hmass u).ne'
            have := (hmass v).ne'
            have := hm.ne'
            rw [RespData.P, RespData.D]
            field_simp
          have hsym : ∀ z, ‖d.C z x‖ ^ 2 = d.m * d.mass x * d.P x z := fun z => by
            have h1 := hrev x z
            rw [e x z, e z x, div_left_inj₀ hm.ne'] at h1
            rw [← h1, mul_assoc, e x z]
            field_simp
          simp only [hsym, ← Finset.mul_sum, hPsum x, mul_one]
        rw [EuclideanSpace.norm_eq, hN0, ← h7]
      have e : (fun z => passiveC d.C w z x) = (fun z => d.C z x) +
          (Complex.I * ((w - 1 : ℝ) : ℂ)) • (passiveC d.C w *ᵥ fun z => d.C z x) := by
        funext z
        conv_lhs => rw [hdiff]
        rw [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
        rfl
      rw [e]
      refine (stc_w4_add hmass _ _).trans (add_le_add hCx ?_)
      have h8 : wNorm 4 d.mass ((Complex.I * ((w - 1 : ℝ) : ℂ)) •
          (passiveC d.C w *ᵥ fun z => d.C z x)) ≤
          (w - 1) * wNorm 4 d.mass (passiveC d.C w *ᵥ fun z => d.C z x) :=
        stc_w4_mono hmass (by linarith) fun a => by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ w - 1)]
      have h9 := hCw fun z => d.C z x
      rw [hcx] at h9
      exact h8.trans (mul_le_mul_of_nonneg_left h9 (by linarith))
    refine (h5 x).trans ?_
    rw [← hN0]
    change _ ≤ C * κ4 * 𝔟 ^ (-(dExp / 10 ^ 8)) * Real.sqrt (w * d.m * d.mass x)
    rw [hsq]
    have hwM : w * M = 2 * p * κ4 * q * s := by
      rw [hM, ← hs2]
      field_simp
    have h10 : κ4 * q ^ 9 + (w - 1) * M + M / 7 ≤ κ4 * q * s * (1 + 2 * p) := by
      have h11 : κ4 * q ^ 9 ≤ κ4 * q * s := by
        have h12 : q ^ 9 ≤ q := pow_le_of_le_one hq0 hq1 (by norm_num)
        have h13 := mul_le_mul_of_nonneg_left h12 hκ40
        exact h13.trans (le_mul_of_one_le_right (mul_nonneg hκ40 hq0) hs1)
      nlinarith
    have h14 : 3 / 2 * (1 + 2 * p) * q ≤ C * 𝔟 ^ (-(dExp / 10 ^ 8)) := by
      have h15 : 0 ≤ (1 + 2 * p) * q := mul_nonneg (by linarith) hq0
      linarith
    have h16 : 3 / 2 * (N0 * (κ4 * q ^ 9) + (w - 1) * (M * N0) + M / 7 * N0) ≤
        C * κ4 * 𝔟 ^ (-(dExp / 10 ^ 8)) * (s * N0) := by
      have h17 := mul_le_mul_of_nonneg_left h10 hN00
      have h18 := mul_le_mul_of_nonneg_left h14 (mul_nonneg (mul_nonneg hN00 hκ40) hs0.le)
      linear_combination (3 / 2) * h17 + h18
    refine le_trans ?_ h16
    exact mul_le_mul_of_nonneg_left (add_le_add hGx le_rfl) (by norm_num)

end Anderson2D.Stage
