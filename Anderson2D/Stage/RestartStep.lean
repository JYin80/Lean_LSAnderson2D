module

public import Anderson2D.Stage.RestartWeight
public import Anderson2D.Stage.StepTests

/-!
# The spatial test at the state before a join

The first line of (14.3) [wa:spatial] at the incoming state of a join, from the conjugation caps and
the row test (14.11) [wa:high] at the last grid node of the stage (Proposition 8 [wa:prop], §14.7).
At two positive solutions over one base matrix, `C⁻¹` changes to `S C⁻¹ S + D₁ + i(S² − 1)` with
diagonal `S, D₁` close to `1, 0`, and the scaled distances shrink, so the conjugated bounds pass at
the same rate.  The draw of one grid step is tested by `‖w‖_∞ ≤ v^{−1/12}`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The inverse of `C` -/

private theorem rs_inv_of_conj {A P : Matrix (Site l) (Site l) ℂ} {R : Site l → ℂ}
    (hR : ∀ x, R x ≠ 0) (hP : IsUnit P.det) (hA : A = diagonal R * P⁻¹ * diagonal R) :
    A⁻¹ = diagonal (fun x => (R x)⁻¹) * P * diagonal (fun x => (R x)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have h1 : diagonal R * diagonal (fun x => (R x)⁻¹) = (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hR x))
  calc A * (diagonal (fun x => (R x)⁻¹) * P * diagonal (fun x => (R x)⁻¹))
      = diagonal R * P⁻¹ * (diagonal R * diagonal (fun x => (R x)⁻¹)) * P *
          diagonal (fun x => (R x)⁻¹) := by
        rw [hA]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h1, Matrix.mul_one, Matrix.mul_assoc (diagonal R), Matrix.nonsing_inv_mul _ hP,
          Matrix.mul_one, h1]

/-- At a positive solution `C⁻¹ = L − i` with a Hermitian `L`. -/
theorem restart_C_inv_root (d : RespData l) (hd : RootState d) :
    ∃ L : Matrix (Site l) (Site l) ℂ, L.IsHermitian ∧
      d.C⁻¹ = L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
  obtain ⟨hβ, -, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ x, 0 < d.y x := fun x => hν.2.2 x
  have hRpos : ∀ x, 0 < Real.sqrt (d.β * d.y x) := fun x => Real.sqrt_pos.2 (mul_pos hβ (hy x))
  set R : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hRdef
  have hR : ∀ x, R x ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hRpos x).ne'
  have hC : d.C = diagonal R * (fieldPencil H E d.β d.ν)⁻¹ * diagonal R := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, ← hG]
    simp only [hRdef, RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -((Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ)) * hsq
  set M : Matrix (Site l) (Site l) ℂ := H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
    diagonal (fun x => ((d.β * (d.ν x).re : ℝ) : ℂ)) with hMdef
  set Ri : Matrix (Site l) (Site l) ℂ := diagonal (fun x => (R x)⁻¹) with hRi
  have hRiH : Riᴴ = Ri := by
    rw [hRi, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun x => by simp [hRdef, ← Complex.ofReal_inv])
  have hMH : M.IsHermitian := by
    refine (hH.1.sub (isHermitian_one.smul
      (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))).sub ?_
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  refine ⟨Ri * M * Ri, ?_, ?_⟩
  · have h := Matrix.isHermitian_conjTranspose_mul_mul Ri hMH
    rwa [hRiH] at h
  · have hP : fieldPencil H E d.β d.ν =
        M - diagonal (fun x => Complex.I * ((d.β * d.y x : ℝ) : ℂ)) := by
      have hsplit : (d.β : ℂ) • diagonal d.ν =
          diagonal (fun x => ((d.β * (d.ν x).re : ℝ) : ℂ)) +
            diagonal (fun x => Complex.I * ((d.β * d.y x : ℝ) : ℂ)) := by
        rw [← diagonal_smul, diagonal_add]
        refine congrArg diagonal (funext fun x => ?_)
        rw [Pi.smul_apply, smul_eq_mul]
        conv_lhs => rw [← Complex.re_add_im (d.ν x)]
        rw [RespData.y]
        push_cast
        ring
      rw [fieldPencil, hsplit, hMdef]
      abel
    have hI : Ri * diagonal (fun x => Complex.I * ((d.β * d.y x : ℝ) : ℂ)) * Ri =
        Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hRi, diagonal_mul_diagonal, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg diagonal (funext fun x => ?_)
      have hsq : R x * R x = ((d.β * d.y x : ℝ) : ℂ) := by
        rw [hRdef]
        change ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) = _
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ (hy x)).le]
      have := hR x
      rw [← hsq]
      field_simp
    rw [rs_inv_of_conj hR hν.1 hC, hP, Matrix.mul_sub, Matrix.sub_mul, hI]

/-- At a positive root `ν` of the base `H₀` at `(Z, s)` the matrix `C` of the base data (11.1) has
`C⁻¹_xz = P_xz/(R_xR_z)`, where `P` is the pencil of (4.2) and `R_x = √(β_s Im ν_x)`. -/
theorem restart_C_inv_base {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (h : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) (x z : Site l) :
    (baseData H0 E γ Y p ν).C⁻¹ x z =
      fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν x z /
        (((Real.sqrt (remVar γ p.2 * (ν x).im) : ℝ) : ℂ) *
          ((Real.sqrt (remVar γ p.2 * (ν z).im) : ℝ) : ℂ)) := by
  set β := remVar γ p.2 with hβdef
  have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
  set P := fieldPencil (respHam' H0 p.1) E β ν with hPdef
  set R : Site l → ℂ := fun x => ((Real.sqrt (β * (ν x).im) : ℝ) : ℂ) with hRdef
  have hR : ∀ x, R x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (h.2.2 x))).ne'
  have hC : (baseData H0 E γ Y p ν).C = diagonal R * P⁻¹ * diagonal R := by
    ext a b
    have hy : ∀ x, (baseData H0 E γ Y p ν).y x = (ν x).im / Y := fun x => by
      change (ν x / (Y : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have hsY : (Real.sqrt Y : ℂ) * (Real.sqrt Y : ℂ) = (Y : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hY.le]
    have hsβ : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    have hsY0 : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hY).ne'
    have eC : (baseData H0 E γ Y p ν).C a b =
        ((Y ^ 2 * β : ℝ) : ℂ) * (Real.sqrt ((ν a).im / Y) : ℂ) *
          (((Y⁻¹ : ℝ) : ℂ) * P⁻¹ a b) * (Real.sqrt ((ν b).im / Y) : ℂ) := by
      rw [RespData.C, of_apply, hy, hy]
      rfl
    rw [eC, mul_diagonal, diagonal_mul]
    simp only [hRdef, Real.sqrt_div (h.2.2 _).le, Real.sqrt_mul hβ.le]
    push_cast
    field_simp
    rw [sq (Real.sqrt β : ℂ), hsβ, sq (Real.sqrt Y : ℂ), hsY]
    ring
  rw [rs_inv_of_conj hR h.1 hC, mul_diagonal, diagonal_mul]
  simp only [hRdef]
  rw [div_eq_mul_inv, mul_inv]
  ring

private theorem rs_diag_step {a b u v D : ℂ} (ha : a ^ 2 = u) (hb : b ^ 2 = v) (hv : v ≠ 0) :
    (D * v + Complex.I * (u - v)) / (b * b) = D + Complex.I * ((a / b) ^ 2 - 1) := by
  rw [← sq, hb, div_pow, ha, hb]
  field_simp

/-- Proposition 8 [wa:prop], §14.7: between two positive roots over one base `H₀`, at `(Z, s)` and
`(Z', s')`, `C'⁻¹ = S C⁻¹ S + D₁ + i(S² − 1)` with `S = R/R'`, `R_x² = β_s Im ν_x`, and the real
diagonal `D₁,x = ((Z' − Z)_x − (β_{s'} Re ν'_x − β_s Re ν_x))/R'_x²`. -/
theorem restart_C_inv_step {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y) (p p' : (Site l → ℝ) × ℝ) (ν ν' : Site l → ℂ)
    (h : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (h' : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) ν') (S D1 : Site l → ℝ)
    (hS : ∀ x, S x = Real.sqrt (remVar γ p.2 * (ν x).im) /
      Real.sqrt (remVar γ p'.2 * (ν' x).im))
    (hD : ∀ x, D1 x = (p'.1 x - p.1 x -
      (remVar γ p'.2 * (ν' x).re - remVar γ p.2 * (ν x).re)) / (remVar γ p'.2 * (ν' x).im)) :
    (baseData H0 E γ Y p' ν').C⁻¹ =
      diagonal (fun x => (S x : ℂ)) * (baseData H0 E γ Y p ν).C⁻¹ *
          diagonal (fun x => (S x : ℂ)) +
        diagonal (fun x => (D1 x : ℂ) + Complex.I * ((S x : ℂ) ^ 2 - 1)) := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hβ' : 0 < remVar γ p'.2 := mul_pos hγ (Real.exp_pos _)
  set R : Site l → ℂ := fun x => (Real.sqrt (remVar γ p.2 * (ν x).im) : ℂ) with hRdef
  set R' : Site l → ℂ := fun x => (Real.sqrt (remVar γ p'.2 * (ν' x).im) : ℂ) with hR'def
  have hR : ∀ x, R x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (h.2.2 x))).ne'
  have hR' : ∀ x, R' x ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ' (h'.2.2 x))).ne'
  have hsq : ∀ x, R x ^ 2 = ((remVar γ p.2 * (ν x).im : ℝ) : ℂ) := fun x => by
    rw [hRdef]
    change (Real.sqrt (remVar γ p.2 * (ν x).im) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hβ (h.2.2 x)).le]
  have hsq' : ∀ x, R' x ^ 2 = ((remVar γ p'.2 * (ν' x).im : ℝ) : ℂ) := fun x => by
    rw [hR'def]
    change (Real.sqrt (remVar γ p'.2 * (ν' x).im) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hβ' (h'.2.2 x)).le]
  have hSc : ∀ x, (S x : ℂ) = R x / R' x := fun x => by
    rw [hS x, Complex.ofReal_div]
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hPdef
  set Δ : Site l → ℂ := fun x => ((p'.1 x : ℂ) - (p.1 x : ℂ)) -
    ((remVar γ p'.2 : ℂ) * ν' x - (remVar γ p.2 : ℂ) * ν x) with hΔdef
  have hpen : ∀ x z, fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2) ν' x z =
      P x z + if x = z then Δ x else 0 := by
    intro x z
    simp only [hPdef, hΔdef, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hΔ : ∀ x, Δ x = (D1 x : ℂ) * ((remVar γ p'.2 * (ν' x).im : ℝ) : ℂ) +
      Complex.I * (((remVar γ p.2 * (ν x).im : ℝ) : ℂ) -
        ((remVar γ p'.2 * (ν' x).im : ℝ) : ℂ)) := fun x => by
    have h1 : D1 x * (remVar γ p'.2 * (ν' x).im) =
        p'.1 x - p.1 x - (remVar γ p'.2 * (ν' x).re - remVar γ p.2 * (ν x).re) := by
      rw [hD x, div_mul_cancel₀ _ (mul_pos hβ' (h'.2.2 x)).ne']
    rw [← Complex.ofReal_mul (D1 x), h1]
    apply Complex.ext
    · simp [hΔdef]
    · simp [hΔdef, Complex.mul_im]
  ext x z
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, restart_C_inv_base hγ hY p' ν' h',
    restart_C_inv_base hγ hY p ν h, hpen, diagonal_apply, hSc x, hSc z, add_div]
  have e1 : R x / R' x * (P x z / (R x * R z)) * (R z / R' z) = P x z / (R' x * R' z) := by
    have := hR x
    have := hR z
    have := hR' x
    have := hR' z
    field_simp
  change P x z / (R' x * R' z) + (if x = z then Δ x else 0) / (R' x * R' z) =
    R x / R' x * (P x z / (R x * R z)) * (R z / R' z) + _
  rw [e1]
  congr 1
  split_ifs with hxz
  · subst hxz
    have h5 : ((remVar γ p'.2 * (ν' x).im : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_pos hβ' (h'.2.2 x)).ne'
    rw [hΔ x]
    exact rs_diag_step (hsq x) (hsq' x) h5
  · exact zero_div _

/-! ### The conjugated bounds through the change of `C⁻¹` -/

private theorem rs_isUnit_det {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) {w : ℝ}
    (hw : 0 < w) :
    IsUnit (L - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hMv
  have h1 : (star v ⬝ᵥ (L *ᵥ v)).im = 0 := hL.im_star_dotProduct_mulVec_self v
  have h2 : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rw [hMv, dotProduct_smul, h2, smul_eq_mul] at h1
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, mul_zero, zero_add, sub_self] at h1
  have h3 : ∑ a, ‖v a‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hw.ne'
    · exact h
  apply hv
  funext a
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖v a‖).1 h3 a
    (Finset.mem_univ a)
  simpa using h4

private theorem rs_norm_sq (v : Site l → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private theorem rs_norm_le {u v : Site l → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, ‖u a‖ ≤ c * ‖v a‖) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ ≤
      c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, rs_norm_sq, rs_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2

private theorem rs_opNorm_apply {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (v : Site l → ℂ) :
    ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ (Site l))‖ ≤
      t * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, rs_norm_sq, rs_norm_sq]
  exact h v

private theorem rs_opNorm_of {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : ∀ v : Site l → ℂ, ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ (Site l))‖ ≤
      t * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖) : OpNormLe M t := by
  intro v
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
  rwa [mul_pow, rs_norm_sq, rs_norm_sq] at h1

private theorem rs_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The conjugated passive bounds through `C⁻¹ = L − i ↦ S C⁻¹ S + D₁ + i(S² − 1)`: for diagonal
`W` with inverse `Wi`, `‖WωC_ωWi‖ ≤ L₂`, `|S − 1| ≤ 1/8`, `|D₁| + |S² − 1| ≤ η` and `L₂η ≤ 1/4`,
the new matrices satisfy `‖WωC'_ωWi‖ ≤ 2L₂` and `‖WC'_ωWi e_x‖₂² ≤ 4‖WC_ωWi e_x‖₂²`. -/
theorem restart_conj_step {C C' L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian)
    (hC : C⁻¹ = L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) (S D1 : Site l → ℝ)
    (hC' : C'⁻¹ = diagonal (fun x => (S x : ℂ)) * C⁻¹ * diagonal (fun x => (S x : ℂ)) +
      diagonal (fun x => (D1 x : ℂ) + Complex.I * ((S x : ℂ) ^ 2 - 1)))
    {w : ℝ} (hw : 1 ≤ w) (W Wi : Site l → ℂ) (hW : ∀ x, W x * Wi x = 1) {L₂ η : ℝ}
    (hL₂ : 0 ≤ L₂) (hS : ∀ x, |S x - 1| ≤ 1 / 8) (hη : ∀ x, |D1 x| + |S x ^ 2 - 1| ≤ η)
    (hLη : L₂ * η ≤ 1 / 4)
    (hT : OpNormLe ((w : ℂ) • (diagonal W * passiveC C w * diagonal Wi)) L₂) :
    OpNormLe ((w : ℂ) • (diagonal W * passiveC C' w * diagonal Wi)) (2 * L₂) ∧
      ∀ x, ∑ z, ‖(diagonal W * passiveC C' w * diagonal Wi) z x‖ ^ 2 ≤
        4 * ∑ z, ‖(diagonal W * passiveC C w * diagonal Wi) z x‖ ^ 2 := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  set DS : Matrix (Site l) (Site l) ℂ := diagonal (fun x => (S x : ℂ)) with hDS
  set L' : Matrix (Site l) (Site l) ℂ := DS * L * DS + diagonal (fun x => (D1 x : ℂ)) with hL'def
  set M : Matrix (Site l) (Site l) ℂ := L - (Complex.I * (w : ℂ)) • 1 with hMdef
  set M' : Matrix (Site l) (Site l) ℂ := L' - (Complex.I * (w : ℂ)) • 1 with hM'def
  have hDSH : DSᴴ = DS := by
    rw [hDS, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun x => Complex.conj_ofReal _)
  have hL' : L'.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul DS hL
    rw [hDSH] at h
    exact h.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))
  have hMu : IsUnit M.det := rs_isUnit_det hL hw0
  have hM'u : IsUnit M'.det := rs_isUnit_det hL' hw0
  have hP : passiveC C w = M⁻¹ := by
    have e : C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) = M := by
      rw [hC, hMdef]
      push_cast
      module
    rw [passiveC, e]
  have hsplit : M' = DS * M * DS +
      diagonal (fun x => (D1 x : ℂ) + Complex.I * (w : ℂ) * ((S x : ℂ) ^ 2 - 1)) := by
    ext x z
    simp only [hM'def, hL'def, hMdef, hDS, Matrix.sub_apply, Matrix.add_apply, mul_diagonal,
      diagonal_mul, Matrix.smul_apply, Matrix.one_apply, diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      ring
    · ring
  have hP' : passiveC C' w = M'⁻¹ := by
    have e : C'⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) = M' := by
      rw [hC', hC, hM'def, hL'def]
      ext x z
      simp only [hDS, Matrix.sub_apply, Matrix.add_apply, mul_diagonal, diagonal_mul,
        Matrix.smul_apply, Matrix.one_apply, diagonal_apply, smul_eq_mul]
      split_ifs with h
      · subst h
        push_cast
        ring
      · push_cast
        ring
    rw [passiveC, e]
  set T : Matrix (Site l) (Site l) ℂ := diagonal W * M⁻¹ * diagonal Wi with hTdef
  set T' : Matrix (Site l) (Site l) ℂ := diagonal W * M'⁻¹ * diagonal Wi with hT'def
  rw [hP] at hT ⊢
  rw [hP']
  have hSlo : ∀ x, 7 / 8 ≤ S x := fun x => by
    have := (abs_le.1 (hS x)).1
    linarith
  have hS0 : ∀ x, (S x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2
    (lt_of_lt_of_le (by norm_num) (hSlo x)).ne'
  have hSn : ∀ x, ‖(S x : ℂ)‖ = S x := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) (hSlo x))]
  have hSinv : ∀ x, ‖((S x : ℂ))⁻¹‖ ≤ 8 / 7 := fun x => by
    rw [norm_inv, hSn, show (8 / 7 : ℝ) = (7 / 8)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (hSlo x)
  have hη0 : 0 ≤ η := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hη 0)
  set e : Site l → ℂ := fun x => (D1 x : ℂ) + Complex.I * (w : ℂ) * ((S x : ℂ) ^ 2 - 1) with hedef
  have he : ∀ x, ‖e x‖ ≤ w * η := fun x => by
    have h1 : ‖Complex.I * (w : ℂ) * ((S x : ℂ) ^ 2 - 1)‖ = w * |S x ^ 2 - 1| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hw0.le, ← Complex.ofReal_one, ← Complex.ofReal_pow,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(D1 x : ℂ)‖ ≤ w * |D1 x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) hw
    refine (norm_add_le _ _).trans ?_
    rw [h1]
    refine (add_le_add h2 le_rfl).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hη x) hw0.le
  have key : ∀ v : Site l → ℂ,
      33 / 56 * ‖(WithLp.toLp 2 (((w : ℂ) • T') *ᵥ v) : EuclideanSpace ℂ (Site l))‖ ≤
        ‖(WithLp.toLp 2 (((w : ℂ) • T) *ᵥ fun x => (S x : ℂ)⁻¹ * v x) :
          EuclideanSpace ℂ (Site l))‖ := by
    intro v
    set z : Site l → ℂ := M'⁻¹ *ᵥ fun x => Wi x * v x with hz
    set u : Site l → ℂ := ((w : ℂ) • T') *ᵥ v with hu
    have hWiv : (diagonal Wi *ᵥ v) = fun x => Wi x * v x := funext fun x => mulVec_diagonal _ _ _
    have huz : ∀ x, u x = (w : ℂ) * (W x * z x) := fun x => by
      rw [hu, hT'def, smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_diagonal, hWiv]
    have hMz : M' *ᵥ z = fun x => Wi x * v x := by
      rw [hz, mulVec_mulVec, mul_nonsing_inv _ hM'u, one_mulVec]
    set r : Site l → ℂ := fun x => (S x : ℂ)⁻¹ * (Wi x * v x - e x * z x) with hr
    have hMr : (M *ᵥ fun x => (S x : ℂ) * z x) = r := by
      funext x
      have h1 := congrFun hMz x
      have h2 : (DS *ᵥ z) = fun x => (S x : ℂ) * z x := funext fun x => mulVec_diagonal _ _ _
      rw [hsplit, add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, h2, hDS,
        mulVec_diagonal, mulVec_diagonal] at h1
      change (M *ᵥ fun x => (S x : ℂ) * z x) x = (S x : ℂ)⁻¹ * (Wi x * v x - e x * z x)
      rw [← h1, add_sub_cancel_right, inv_mul_cancel_left₀ (hS0 x)]
    have hSz : (fun x => (S x : ℂ) * z x) = M⁻¹ *ᵥ r := by
      rw [← hMr, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec]
    set y : Site l → ℂ := fun x => (S x : ℂ)⁻¹ * (e x * u x) with hydef
    have hTq : (T *ᵥ fun x => (w : ℂ) * ((S x : ℂ)⁻¹ * v x) - y x) =
        fun x => (S x : ℂ) * u x := by
      have h1 : (diagonal Wi *ᵥ fun x => (w : ℂ) * ((S x : ℂ)⁻¹ * v x) - y x) =
          (w : ℂ) • r := by
        funext x
        rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        have h2 := hW x
        simp only [hydef, hr, huz]
        linear_combination (-(w : ℂ) * (S x : ℂ)⁻¹ * (e x * z x)) * h2
      funext x
      rw [hTdef, ← mulVec_mulVec, ← mulVec_mulVec, h1, mulVec_diagonal, mulVec_smul, ← hSz,
        Pi.smul_apply, smul_eq_mul, huz]
      ring
    have hsub : (fun x => (S x : ℂ) * u x) =
        (((w : ℂ) • T) *ᵥ fun x => (S x : ℂ)⁻¹ * v x) - T *ᵥ y := by
      rw [← hTq, smul_mulVec, ← mulVec_smul, ← mulVec_sub]
      rfl
    have hTy : ‖(WithLp.toLp 2 (T *ᵥ y) : EuclideanSpace ℂ (Site l))‖ ≤
        2 / 7 * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ := by
      have h1 := rs_opNorm_apply hL₂ hT y
      rw [smul_mulVec, WithLp.toLp_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hw0.le] at h1
      have h2 : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Site l))‖ ≤
          8 / 7 * (w * η) * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ := by
        refine rs_norm_le (mul_nonneg (by norm_num) (mul_nonneg hw0.le hη0)) fun x => ?_
        simp only [hydef]
        rw [norm_mul, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hSinv x) (he x) (norm_nonneg _)
          (by norm_num)) (norm_nonneg _)
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hL₂)
      have h4 : w * ‖(WithLp.toLp 2 (T *ᵥ y) : EuclideanSpace ℂ (Site l))‖ ≤
          w * (8 / 7 * (L₂ * η) * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖) :=
        h3.trans_eq (by ring)
      refine (le_of_mul_le_mul_left h4 hw0).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith
    have hlow : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ ≤
        8 / 7 * ‖(WithLp.toLp 2 (fun x => (S x : ℂ) * u x) : EuclideanSpace ℂ (Site l))‖ := by
      refine rs_norm_le (by norm_num) fun x => ?_
      rw [norm_mul, hSn]
      have h1 := mul_le_mul_of_nonneg_right (hSlo x) (norm_nonneg (u x))
      linarith
    rw [hsub, WithLp.toLp_sub] at hlow
    have htri := norm_sub_le
      (WithLp.toLp 2 (((w : ℂ) • T) *ᵥ fun x => (S x : ℂ)⁻¹ * v x) : EuclideanSpace ℂ (Site l))
      (WithLp.toLp 2 (T *ᵥ y) : EuclideanSpace ℂ (Site l))
    linarith
  constructor
  · refine rs_opNorm_of fun v => ?_
    have h1 := key v
    have h2 := rs_opNorm_apply hL₂ hT (fun x => (S x : ℂ)⁻¹ * v x)
    have h3 : ‖(WithLp.toLp 2 (fun x => (S x : ℂ)⁻¹ * v x) : EuclideanSpace ℂ (Site l))‖ ≤
        8 / 7 * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ := by
      refine rs_norm_le (by norm_num) fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hSinv x) (norm_nonneg _)
    have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hL₂))
    have h5 := mul_nonneg hL₂ (norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l)))
    linarith
  · intro x
    set v : Site l → ℂ := Pi.single x 1 with hv
    have hSv : (fun y => (S y : ℂ)⁻¹ * v y) = (S x : ℂ)⁻¹ • v := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul, hv]
      by_cases h : y = x
      · rw [h]
      · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
    have h1 := key v
    rw [hSv, mulVec_smul, WithLp.toLp_smul, norm_smul] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (hSinv x) (norm_nonneg _))
    rw [smul_mulVec, smul_mulVec, WithLp.toLp_smul, WithLp.toLp_smul, norm_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hw0.le] at h2
    have h3 : ‖(WithLp.toLp 2 (T' *ᵥ v) : EuclideanSpace ℂ (Site l))‖ ≤
        2 * ‖(WithLp.toLp 2 (T *ᵥ v) : EuclideanSpace ℂ (Site l))‖ := by
      refine le_of_mul_le_mul_left ?_ hw0
      have h4 := mul_nonneg hw0.le
        (norm_nonneg (WithLp.toLp 2 (T *ᵥ v) : EuclideanSpace ℂ (Site l)))
      nlinarith
    have hcol : ∀ X : Matrix (Site l) (Site l) ℂ, (X *ᵥ v) = fun z => X z x := fun X => by
      rw [hv, mulVec_single_one]
      rfl
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_pow, rs_norm_sq, rs_norm_sq, hcol, hcol] at h5
    exact h5.trans_eq (by rw [show (2 : ℝ) ^ 2 = 4 by norm_num])

/-! ### `SpatialFirst` on the new state -/

/-- A shorter scaled distance is a smaller rate: if `√h'/R' = λ√h/R` with `λ ≥ 0`, the weight of
(14.3) [wa:spatial] at rate `a` for `d'` is the weight for `d` at rate `aλ^b`. -/
theorem restart_expWeight_scale {d d' : RespData l} {R R' lam : ℝ} (a b σ : ℝ) (hlam : 0 ≤ lam)
    (hR : 0 ≤ R) (h : Real.sqrt d'.h / R' = lam * (Real.sqrt d.h / R)) {F : Site l → ℝ}
    (hF : ∀ x, 0 ≤ F x) : expWeight d' a b R' σ F = expWeight d (a * lam ^ b) b R σ F := by
  unfold expWeight
  refine congrArg diagonal (funext fun x => ?_)
  have e : F x * Real.sqrt d'.h / R' = lam * (F x * Real.sqrt d.h / R) := by
    rw [mul_div_assoc, h, mul_div_assoc]
    ring
  rw [e, Real.mul_rpow hlam (div_nonneg (mul_nonneg (hF x) (Real.sqrt_nonneg _)) hR)]
  congr 2
  ring

/-- Proposition 8 [wa:prop], §14.7, the first line of (14.3) [wa:spatial] after a small change of
state. Let `d`, `d'` be positive solutions with equal `𝔪`, `c ≤ 2c'`,
`C'⁻¹ = S C⁻¹ S + D₁ + i(S² − 1)` with `|S − 1| ≤ 1/8`, `|D₁| + |S² − 1| ≤ η`, and distances
shrunk by `λ ≤ 1`. If `d` has `‖WωC_ωW⁻¹‖ ≤ L₂` at every rate up to `a/10`, with `L₂η ≤ 1/4`,
and the row test (14.11) [wa:high] with ratio `1` at ramp `1`, then `d'` satisfies the first line
of (14.3) at every rate `a_end ≤ min(τδ^b, a/10)`, with `C ≥ max(2L₂, 8(e^{2τ} + 1))`. -/
theorem restart_spatial_step {d d' : RespData l} (hd : RootState d) (hd' : RootState d')
    (hm : d'.m = d.m) (S D1 : Site l → ℝ)
    (hrel : d'.C⁻¹ = diagonal (fun x => (S x : ℂ)) * d.C⁻¹ * diagonal (fun x => (S x : ℂ)) +
      diagonal (fun x => (D1 x : ℂ) + Complex.I * ((S x : ℂ) ^ 2 - 1)))
    (hmass : ∀ x, d.mass x ≤ 2 * d'.mass x) {R R' lam : ℝ} (hR : 0 < R) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hscale : Real.sqrt d'.h / R' = lam * (Real.sqrt d.h / R))
    {δ b τ aEnd a L₂ η C : ℝ} {Fam : Set (Site l → ℝ)} (hFam : ∀ F ∈ Fam, ∀ x, 0 ≤ F x)
    (hdist : distFam ⊆ Fam) (hb : 0 < b) (hδ : 0 < δ) (haE : 0 < aEnd)
    (haτ : aEnd ≤ τ * δ ^ b) (haa : aEnd ≤ a / 10) (hS : ∀ x, |S x - 1| ≤ 1 / 8)
    (hη : ∀ x, |D1 x| + |S x ^ 2 - 1| ≤ η) (hL₂ : 0 ≤ L₂) (hLη : L₂ * η ≤ 1 / 4)
    (hcap : ∀ w : ℝ, 1 ≤ w → ∀ a' : ℝ, 0 ≤ a' → a' ≤ a / 10 → ∀ F ∈ Fam, ∀ σ : ℝ,
      σ = 1 ∨ σ = -1 →
      OpNormLe ((w : ℂ) • (expWeight d a' b R σ F * passiveC d.C w * expWeight d a' b R (-σ) F)) L₂)
    (hrow : ∀ x, ∑ z, rowWt δ 1 b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) (hC₁ : 2 * L₂ ≤ C)
    (hC₂ : 8 * (Real.exp (2 * τ) + 1) ≤ C) : SpatialFirst d' Fam aEnd b R' C := by
  obtain ⟨L, hL, hCL⟩ := restart_C_inv_root d hd
  have hlamb0 : 0 ≤ lam ^ b := Real.rpow_nonneg hlam0 _
  have hlamb1 : lam ^ b ≤ 1 := Real.rpow_le_one hlam0 hlam1 hb.le
  have hrate : ∀ q : ℝ, 0 ≤ q → q ≤ aEnd → 0 ≤ q * lam ^ b ∧ q * lam ^ b ≤ q := fun q hq _ =>
    ⟨mul_nonneg hq hlamb0, mul_le_of_le_one_right hq hlamb1⟩
  have hexpW : ∀ (q σ : ℝ) (F : Site l → ℝ), (∀ x, 0 ≤ F x) →
      expWeight d' q b R' σ F = expWeight d (q * lam ^ b) b R σ F := fun q σ F hF =>
    restart_expWeight_scale q b σ hlam0 hR.le hscale hF
  have hWinv : ∀ (q σ : ℝ) (F : Site l → ℝ) (x : Site l),
      ((Real.exp (σ * q * (F x * Real.sqrt d.h / R) ^ b) : ℝ) : ℂ) *
        ((Real.exp (-σ * q * (F x * Real.sqrt d.h / R) ^ b) : ℝ) : ℂ) = 1 := by
    intro q σ F x
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have : σ * q * (F x * Real.sqrt d.h / R) ^ b + -σ * q * (F x * Real.sqrt d.h / R) ^ b = 0 := by
      ring
    rw [this, Real.exp_zero, Complex.ofReal_one]
  have hstep : ∀ w : ℝ, 1 ≤ w → ∀ q : ℝ, 0 ≤ q → q ≤ a / 10 → ∀ F ∈ Fam, ∀ σ : ℝ,
      σ = 1 ∨ σ = -1 →
      OpNormLe ((w : ℂ) • (expWeight d q b R σ F * passiveC d'.C w * expWeight d q b R (-σ) F))
          (2 * L₂) ∧
        ∀ x, ∑ z, ‖(expWeight d q b R σ F * passiveC d'.C w * expWeight d q b R (-σ) F) z x‖ ^ 2 ≤
          4 * ∑ z,
            ‖(expWeight d q b R σ F * passiveC d.C w * expWeight d q b R (-σ) F) z x‖ ^ 2 := by
    intro w hw q hq0 hqa F hF σ hσ
    exact restart_conj_step hL hCL S D1 hrel hw _ _ (hWinv q σ F) hL₂ hS hη hLη
      (hcap w hw q hq0 hqa F hF σ hσ)
  refine ⟨fun x => ?_, fun w hw F hF σ hσ => ?_⟩
  swap
  · have hF0 := hFam F hF
    rw [hexpW aEnd σ F hF0, hexpW aEnd (-σ) F hF0, Matrix.mul_smul, Matrix.smul_mul]
    obtain ⟨h1, h2⟩ := hrate aEnd haE.le le_rfl
    exact rs_opNorm_mono (mul_nonneg zero_le_two hL₂) hC₁
      (hstep w hw _ h1 (h2.trans haa) F hF σ hσ).1
  set F : Site l → ℝ := fun z => (torusDist x z : ℝ) with hFdef
  have hF : F ∈ Fam := hdist ⟨x, rfl⟩
  have hF0 : ∀ z, 0 ≤ F z := fun z => Nat.cast_nonneg _
  have hFx : F x = 0 := by simp [hFdef, torusDist, cyclicDist]
  have haE2 : 0 ≤ aEnd / 2 := by linarith
  obtain ⟨h1, h2⟩ := hrate (aEnd / 2) haE2 (by linarith)
  have hcol := (hstep 1 le_rfl (aEnd / 2 * lam ^ b) h1 (by linarith) F hF 1 (Or.inl rfl)).2 x
  have hone : ∀ e : RespData l, RootState e → passiveC e.C 1 = e.C := by
    intro e he
    obtain ⟨Le, hLe, hCe⟩ := restart_C_inv_root e he
    have hdet : IsUnit e.C⁻¹.det := by
      have h := rs_isUnit_det hLe one_pos
      rwa [Complex.ofReal_one, mul_one, ← hCe] at h
    rw [passiveC, sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
    exact Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_nonsing_inv_det_iff.1 hdet)
  rw [hone d hd, hone d' hd'] at hcol
  have hentry : ∀ (e : RespData l), RootState e → ∀ (q R₀ : ℝ) (z : Site l),
      ‖(expWeight e q b R₀ 1 F * e.C * expWeight e q b R₀ (-1) F) z x‖ ^ 2 =
        Real.exp (2 * q * (F z * Real.sqrt e.h / R₀) ^ b) * (e.m * e.mass x * e.P x z) := by
    intro e he q R₀ z
    have hC : ‖e.C z x‖ ^ 2 = e.m * e.mass x * e.P x z := by
      have hm0 : 0 < e.m := he.2.1
      have hmx : 0 < e.mass x := (field_markov e he).2.2.2.2.1 x
      have h1 := restart_colY_norm_sq e he x z
      have h2 : ‖colY e x z‖ ^ 2 = ‖e.C z x‖ ^ 2 / (e.m * e.mass x) := by
        change ‖e.C z x / ((Real.sqrt (e.m * e.mass x) : ℝ) : ℂ)‖ ^ 2 = _
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (mul_pos hm0 hmx).le]
      rw [h2, div_eq_iff (mul_pos hm0 hmx).ne'] at h1
      rw [h1, mul_comm]
    have h0 : (0 * Real.sqrt e.h / R₀) ^ b = (0 : ℝ) := by
      rw [zero_mul, zero_div, Real.zero_rpow hb.ne']
    unfold expWeight
    rw [mul_diagonal, diagonal_mul, hFx, h0, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, mul_pow, hC,
      sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hnew : ∀ z, ‖(expWeight d (aEnd / 2 * lam ^ b) b R 1 F * d'.C *
        expWeight d (aEnd / 2 * lam ^ b) b R (-1) F) z x‖ ^ 2 =
      d'.m * d'.mass x * (Real.exp (aEnd * rDist d' R' x z ^ b) * d'.P x z) := by
    intro z
    rw [← hexpW (aEnd / 2) 1 F hF0, ← hexpW (aEnd / 2) (-1) F hF0, hentry d' hd' _ _ z]
    have e : F z * Real.sqrt d'.h / R' = rDist d' R' x z := by
      rw [rDist, RespData.rho]
    rw [e, show 2 * (aEnd / 2) = aEnd by ring]
    ring
  have hr0 : ∀ z, 0 ≤ rDist d R x z := fun z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR.le
  have hP0 : ∀ z, 0 ≤ d.P x z := fun z => (field_markov d hd).1 x z
  have hold : ∀ z, ‖(expWeight d (aEnd / 2 * lam ^ b) b R 1 F * d.C *
        expWeight d (aEnd / 2 * lam ^ b) b R (-1) F) z x‖ ^ 2 ≤
      d.m * d.mass x * (Real.exp (2 * τ) * d.P x z +
        rowWt δ 1 b τ (rDist d R x z) ^ 2 * d.P x z) := by
    intro z
    rw [hentry d hd _ _ z, ← add_mul]
    have e : F z * Real.sqrt d.h / R = rDist d R x z := by rw [rDist, RespData.rho]
    have hm0 : 0 ≤ d.m * d.mass x :=
      mul_nonneg hd.2.1.le ((field_markov d hd).2.2.2.2.1 x).le
    rw [e, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hP0 z)) hm0
    set r := rDist d R x z with hr
    have hrb : 0 ≤ r ^ b := Real.rpow_nonneg (hr0 z) _
    have hτ : 0 ≤ τ := by
      have h1 : 0 < δ ^ b := Real.rpow_pos_of_pos hδ _
      exact (pos_of_mul_pos_left (haE.trans_le haτ) h1.le).le
    have hq : 2 * (aEnd / 2 * lam ^ b) * r ^ b ≤ τ * (δ * r) ^ b := by
      rw [Real.mul_rpow hδ.le (hr0 z), ← mul_assoc τ]
      refine mul_le_mul_of_nonneg_right ?_ hrb
      calc 2 * (aEnd / 2 * lam ^ b) = aEnd * lam ^ b := by ring
        _ ≤ aEnd := mul_le_of_le_one_right haE.le hlamb1
        _ ≤ τ * δ ^ b := haτ
    have hδr : 0 ≤ δ * r := mul_nonneg hδ.le (hr0 z)
    have hu : 0 ≤ (δ * r) ^ b := Real.rpow_nonneg hδr _
    have hw2 : rowWt δ 1 b τ r ^ 2 = (δ * r) ^ (800 : ℕ) * Real.exp (2 * τ * (δ * r) ^ b) := by
      unfold rowWt rowH
      rw [mul_one, ← Real.exp_mul, mul_pow, ← pow_mul, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    rcases le_or_gt (δ * r) 1 with h | h
    · have h1 : (δ * r) ^ b ≤ 1 := Real.rpow_le_one hδr h hb.le
      have h2 : Real.exp (2 * (aEnd / 2 * lam ^ b) * r ^ b) ≤ Real.exp (2 * τ) := by
        refine Real.exp_le_exp.2 (hq.trans ?_)
        have := mul_le_mul_of_nonneg_left h1 hτ
        linarith
      have := sq_nonneg (rowWt δ 1 b τ r)
      linarith
    · have h1 : (1 : ℝ) ≤ (δ * r) ^ (800 : ℕ) := one_le_pow₀ h.le
      have h2 : Real.exp (2 * (aEnd / 2 * lam ^ b) * r ^ b) ≤ rowWt δ 1 b τ r ^ 2 := by
        rw [hw2]
        refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_nonneg _) h1)
        have := mul_nonneg hτ hu
        nlinarith
      have := Real.exp_nonneg (2 * τ)
      linarith
  have hsum := (Finset.sum_le_sum fun z _ => (hnew z).symm.le).trans
    (hcol.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hold z) zero_le_four))
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    (field_markov d hd).2.1 x, mul_one, hm] at hsum
  have hm0 : 0 < d.m := hd.2.1
  have hmx' : 0 < d'.mass x := (field_markov d' hd').2.2.2.2.1 x
  have hB : 0 ≤ Real.exp (2 * τ) + 1 := add_nonneg (Real.exp_nonneg _) zero_le_one
  have h3 : d.m * d.mass x * (Real.exp (2 * τ) +
        ∑ z, rowWt δ 1 b τ (rDist d R x z) ^ 2 * d.P x z) ≤
      d.m * (2 * d'.mass x) * (Real.exp (2 * τ) + 1) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hmass x) hm0.le) (by linarith [hrow x]) ?_
      (mul_nonneg hm0.le (mul_nonneg zero_le_two hmx'.le))
    exact add_nonneg (Real.exp_nonneg _)
      (Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _) (hP0 z))
  have h4 : d.m * d'.mass x * ∑ z, Real.exp (aEnd * rDist d' R' x z ^ b) * d'.P x z ≤
      d.m * d'.mass x * (8 * (Real.exp (2 * τ) + 1)) := by
    refine hsum.trans ?_
    calc 4 * (d.m * d.mass x * (Real.exp (2 * τ) +
          ∑ z, rowWt δ 1 b τ (rDist d R x z) ^ 2 * d.P x z))
        ≤ 4 * (d.m * (2 * d'.mass x) * (Real.exp (2 * τ) + 1)) :=
          mul_le_mul_of_nonneg_left h3 zero_le_four
      _ = d.m * d'.mass x * (8 * (Real.exp (2 * τ) + 1)) := by ring
  exact (le_of_mul_le_mul_left h4 (mul_pos hm0 hmx')).trans hC₂

/-! ### The test of one draw -/

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The test `‖w_i‖_∞ ≤ v_i^{−1/12}` of the draw of the last step `i = k_{j+1} − 1` of each stage:
it reads no correction, is measurable for the past at the end of the stage, and fails given the
past at the stage start with probability at most `2l²e^{−v_i^{−1/6}/2}`. -/
theorem restart_draw_test (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ → ℕ) (hk : StrictMono k) (N : ℕ)
    (hN : k N ≤ n) (𝔪 DS : ℝ)
    (Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop)
    (h : ∀ j < N, 2 * (l : ℝ) ^ 2 *
      Real.exp (-(g.stepVarN γ (k (j + 1) - 1) ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 64) :
    StepTestsE 𝔪 DS P k N Hyp fun _ j => {ω | ∀ y, |drawAt ω (k (j + 1) - 1) y| ≤
      g.stepVarN γ (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))} := by
  have hidx : ∀ j < N, k j ≤ k (j + 1) - 1 ∧ k (j + 1) - 1 < k (j + 1) ∧
      k (j + 1) - 1 + 1 = k (j + 1) ∧ k (j + 1) - 1 < n := by
    intro j hj
    have h1 : k j < k (j + 1) := hk (Nat.lt_succ_self j)
    have h2 : k (j + 1) ≤ k N := hk.monotone (Nat.succ_le_of_lt hj)
    omega
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨-, h2, -, h4⟩ := hidx j hj
    have hle : MeasurableSpace.comap
        (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k (j + 1) - 1, h4⟩) inferInstance ≤
        gridPast (k (j + 1)) :=
      le_sup_of_le_right (le_iSup₂_of_le (⟨k (j + 1) - 1, h4⟩ : Fin n) h2 le_rfl)
    refine hle _ ⟨{w : Site l → ℝ | ∀ y, |w y| ≤
      g.stepVarN γ (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))}, ?_, ?_⟩
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y => measurableSet_le
        (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
    · ext ω
      simp [drawAt, h4]
  · obtain ⟨h1, -, h3, h4⟩ := hidx j hj
    intro E hE
    set i := k (j + 1) - 1 with hi
    have hb := condDraw_test (l := l) P g hγ i (i + 1) E (gridPast_mono h1 _ hE)
    have hsum : ∑ m ∈ Finset.Ico i (min (i + 1) n),
        Real.exp (-(g.stepVarN γ m ^ (-(1 / 6 : ℝ))) / 2) =
          Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) := by
      rw [min_eq_left (Nat.succ_le_of_lt h4), Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [hsum, hcard] at hb
    refine le_trans (measure_mono (Set.inter_subset_inter_right E ?_)) (hb.trans ?_)
    · intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨y, hy⟩ := hω
      exact ⟨i, le_rfl, Nat.lt_succ_self i, h4, y, hy⟩
    · gcongr
      exact h j hj

end Anderson2D.Stage
