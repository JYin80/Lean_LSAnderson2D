module

public import AndersonEdge.Lift.Weighted
public import AndersonEdge.Lift.GapLift

/-!
# The passive widths up to a fixed power

§33.4 [sub:hybrid-4]: with `C̄ = JC'Jᵗ`, `J = P[n_a^{−1/2}]`, the passive diagonal of the physical
state at every width `1 ≤ ω ≤ u^A` follows from the one on the lattice of the construction.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.Stage

noncomputable section

namespace AndersonEdge

/-! ### Operators on `ℓ²` -/

section Operator

variable {l : ℕ} [NeZero l]

/-- An operator bound `‖A‖ ≤ t` in the norm of `ℓ²`, §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_op {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe A t ↔
      ∀ v : Site l → ℂ, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ t * ‖WithLp.toLp 2 v‖ := by
  refine forall_congr' fun v => ?_
  have h1 : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = ∑ a, ‖(A *ᵥ v) a‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  have h2 : (t * ‖WithLp.toLp 2 v‖) ^ 2 = t ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
  rw [← h1, ← h2]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _)) two_ne_zero

/-- If `Im ⟨v, Mv⟩ ≥ 0` then `1 − itM` is invertible with a contraction as inverse, for `t ≥ 0`:
the two inverses of §33.4 [sub:hybrid-4] are contractions. -/
private lemma passiveLow_contr {M : Matrix (Site l) (Site l) ℂ}
    (hM : ∀ v : Site l → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).im) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (1 - (Complex.I * (t : ℂ)) • M).det ∧
      OpNormLe (1 - (Complex.I * (t : ℂ)) • M)⁻¹ 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = 1 - (Complex.I * (t : ℂ)) • M := ⟨_, rfl⟩
  have low : ∀ v : Site l → ℂ, ∑ a, ‖v a‖ ^ 2 ≤ ∑ a, ‖(N *ᵥ v) a‖ ^ 2 := by
    intro v
    have e : ∀ a, (N *ᵥ v) a = v a - Complex.I * (t : ℂ) * (M *ᵥ v) a := fun a => by
      rw [hN, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have term : ∀ a, ‖(N *ᵥ v) a‖ ^ 2 = ‖v a‖ ^ 2 + t ^ 2 * ‖(M *ᵥ v) a‖ ^ 2 +
        2 * t * (star (v a) * (M *ᵥ v) a).im := fun a => by
      rw [e, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have h0 : 0 ≤ ∑ a, (star (v a) * (M *ᵥ v) a).im := by
      rw [← Complex.im_sum]
      exact hM v
    rw [Finset.sum_congr rfl fun a _ => term a, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_nonneg (mul_nonneg zero_le_two ht) h0
    have h2 : 0 ≤ t ^ 2 * ∑ a, ‖(M *ᵥ v) a‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    linarith
  have hdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := low v
    rw [hv] at h1
    have h2 : ∑ a, ‖v a‖ ^ 2 = 0 :=
      le_antisymm (h1.trans_eq (by simp)) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    refine hv0 (funext fun a => ?_)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖v a‖).1 h2 a
      (Finset.mem_univ a)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have hu : IsUnit N.det := isUnit_iff_ne_zero.2 hdet
  rw [← hN]
  refine ⟨hu, fun w => ?_⟩
  have h1 := low (N⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at h1
  rw [one_pow, one_mul]
  exact h1

/-! ### The matrix `C = (L − i)⁻¹` with a Hermitian `L` -/

/-- `Im ⟨v, Cv⟩ = ‖Cv‖²` for `C = (L − i)⁻¹`, Ward's identity of §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_im {L C : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian)
    (h : (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) * C = 1) (v : Site l → ℂ) :
    (star v ⬝ᵥ (C *ᵥ v)).im = ∑ a, ‖(C *ᵥ v) a‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = C *ᵥ v := ⟨_, rfl⟩
  have hv : (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ w = v := by
    rw [hw, mulVec_mulVec, h, one_mulVec]
  have hs : star w ⬝ᵥ w = ((∑ a, ‖w a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have h0 : (star w ⬝ᵥ (L *ᵥ w)).im = 0 := hL.im_star_dotProduct_mulVec_self w
  have h1 : star (L *ᵥ w) ⬝ᵥ w = star w ⬝ᵥ (L *ᵥ w) := by
    rw [star_mulVec, ← dotProduct_mulVec, hL.eq]
  rw [← hw, ← hv, sub_mulVec, smul_mulVec, one_mulVec, star_sub, star_smul, sub_dotProduct,
    smul_dotProduct, h1, hs, Complex.sub_im, h0, smul_eq_mul, Complex.star_def, Complex.conj_I,
    neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re, zero_sub, neg_neg]

/-- `C = (L − i)⁻¹` is a contraction, §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_normC {L C : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian)
    (h : (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) * C = 1) : OpNormLe C 1 := by
  rw [passiveLow_op zero_le_one]
  intro v
  rw [one_mul]
  have h1 : ‖WithLp.toLp 2 (C *ᵥ v)‖ ^ 2 = (star v ⬝ᵥ (C *ᵥ v)).im := by
    rw [passiveLow_im hL h, EuclideanSpace.norm_sq_eq]
  have h2 : (star v ⬝ᵥ (C *ᵥ v)).im ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (C *ᵥ v)‖ := by
    refine (Complex.im_le_norm _).trans ?_
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v) (WithLp.toLp 2 (C *ᵥ v))
    rwa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h3
  rcases (norm_nonneg (WithLp.toLp 2 (C *ᵥ v))).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq]
    exact h1.le.trans h2

/-- The passive matrices of `C = (L − i)⁻¹`, §33.4 [sub:hybrid-4]: `Im (C_ω)_{xx} = ω‖C_ωe_x‖²`,
and `C_ω = RC = CR` with the contraction `R = (1 − i(ω − 1)C)⁻¹`. -/
private lemma passiveLow_core {L C : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian)
    (h : (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) * C = 1) {ω : ℝ} (hω : 1 ≤ ω) :
    let R : Matrix (Site l) (Site l) ℂ := (1 - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • C)⁻¹
    (∀ x, (passiveN C ω x x).re = ω * ∑ z, ‖passiveC C ω z x‖ ^ 2) ∧ passiveC C ω = R * C ∧
      passiveC C ω = C * R ∧ OpNormLe R 1 := by
  intro R
  have ht : 0 ≤ ω - 1 := by linarith
  have hC : IsUnit C.det := isUnit_det_of_left_inverse h
  have hCi : C⁻¹ = L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := inv_eq_left_inv h
  obtain ⟨hN, hR⟩ := passiveLow_contr (M := C) (fun v => by
    rw [passiveLow_im hL h]
    exact Finset.sum_nonneg fun a _ => sq_nonneg _) ht
  have e1 : C⁻¹ - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • 1 =
      (1 - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • C) * C⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, mul_nonsing_inv _ hC]
  have e2 : C⁻¹ - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • 1 =
      C⁻¹ * (1 - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • C) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, nonsing_inv_mul _ hC]
  have p1 : passiveC C ω = C * R := by
    unfold passiveC
    rw [e1, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hC]
  have p2 : passiveC C ω = R * C := by
    unfold passiveC
    rw [e2, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hC]
  refine ⟨fun x => ?_, p2, p1, hR⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ, M = L - (Complex.I * (ω : ℂ)) • 1 :=
    ⟨_, rfl⟩
  have eM : C⁻¹ - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • 1 = M := by
    rw [hCi, hM]
    push_cast
    module
  have hP : passiveC C ω = M⁻¹ := by
    unfold passiveC
    rw [eM]
  have hMu : IsUnit M.det := by
    rw [← eM, e1, det_mul]
    exact hN.mul (isUnit_nonsing_inv_det _ hC)
  have hMH : Mᴴ - M = (2 * Complex.I * (ω : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hM, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hL.eq, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    module
  have hMHu : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact hMu.star
  have hd : M⁻¹ - (M⁻¹)ᴴ = (2 * Complex.I * (ω : ℂ)) • ((M⁻¹)ᴴ * M⁻¹) := by
    rw [conjTranspose_nonsing_inv]
    have h1 : Mᴴ⁻¹ * (Mᴴ - M) * M⁻¹ = M⁻¹ - Mᴴ⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hMHu, Matrix.one_mul, Matrix.mul_assoc,
        mul_nonsing_inv _ hMu, Matrix.mul_one]
    rw [← h1, hMH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hN2 : passiveN C ω = (ω : ℂ) • ((M⁻¹)ᴴ * M⁻¹) := by
    unfold passiveN
    rw [hP, hd, smul_smul]
    congr 1
    field_simp
  rw [hN2, hP, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-! ### States at a positive root -/

/-- At a positive root of a real symmetric `H` the matrix `C = β[√y]G[√y]` of a state is
`(L − i)⁻¹` with a Hermitian `L`, the representation `L_c = C⁻¹ + i` of §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_form (d : RespData l) {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    (hH : RealSym H) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    ∃ L : Matrix (Site l) (Site l) ℂ, L.IsHermitian ∧
      (L - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) * d.C = 1 := by
  have hy : ∀ x, 0 < d.y x := hν.2.2
  have hs : ∀ x, (Real.sqrt (d.y x) : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (Real.sqrt_pos.2 (hy x)).ne'
  have hss : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hb : (d.β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Site l) (Site l) ℂ,
      S = diagonal fun x => (Real.sqrt (d.y x) : ℂ) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Site l) (Site l) ℂ,
      T = diagonal fun x => (Real.sqrt (d.y x) : ℂ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Site l) (Site l) ℂ, A = H - (E : ℂ) • 1 -
      (d.β : ℂ) • diagonal (fun x => ((d.ν x).re : ℂ)) := ⟨_, rfl⟩
  have hTS : T * S = 1 := by
    rw [hT, hS, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => inv_mul_cancel₀ (hs x))
  have hTYT : T * diagonal (fun x => (d.y x : ℂ)) * T = 1 := by
    rw [hT, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun x => ?_)
    rw [← hss x]
    have := hs x
    field_simp
  have hM : fieldPencil H E d.β d.ν =
      A - (Complex.I * (d.β : ℂ)) • diagonal (fun x => (d.y x : ℂ)) := by
    have e : diagonal d.ν = diagonal (fun x => ((d.ν x).re : ℂ)) +
        Complex.I • diagonal (fun x => (d.y x : ℂ)) := by
      rw [← diagonal_smul, diagonal_add]
      refine congrArg diagonal (funext fun x => ?_)
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact (Complex.re_add_im _).symm
    rw [hA, fieldPencil, e]
    module
  have hAh : A.IsHermitian := by
    rw [hA]
    refine (hH.1.sub (isHermitian_one.smul
      (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))).sub ?_
    exact (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)).smul
      (show IsSelfAdjoint (d.β : ℂ) from Complex.conj_ofReal _)
  have hTh : Tᴴ = T := by
    rw [hT, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun x => ?_)
    rw [Pi.star_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  refine ⟨(d.β : ℂ)⁻¹ • (T * A * T), ?_, ?_⟩
  · have h1 := isHermitian_mul_mul_conjTranspose T hAh
    rw [hTh] at h1
    exact h1.smul (show IsSelfAdjoint ((d.β : ℂ)⁻¹) by
      rw [isSelfAdjoint_iff, star_inv₀, Complex.star_def, Complex.conj_ofReal])
  · have hC : d.C = (d.β : ℂ) • (S * d.G * S) := by
      ext a b
      rw [Matrix.smul_apply, hS, mul_diagonal, diagonal_mul]
      simp only [RespData.C, of_apply, smul_eq_mul]
      ring
    have hL : (d.β : ℂ)⁻¹ • (T * A * T) - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) =
        (d.β : ℂ)⁻¹ • (T * fieldPencil H E d.β d.ν * T) := by
      rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hTYT, smul_sub,
        smul_smul, mul_comm Complex.I, inv_mul_cancel_left₀ hb]
    have hMG : fieldPencil H E d.β d.ν * d.G = 1 := by
      rw [hG]
      exact mul_nonsing_inv _ hν.1
    rw [hL, hC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
    calc T * fieldPencil H E d.β d.ν * T * (S * d.G * S)
        = T * fieldPencil H E d.β d.ν * (T * S) * d.G * S := by
          simp only [Matrix.mul_assoc]
      _ = T * (fieldPencil H E d.β d.ν * d.G) * S := by
          rw [hTS, Matrix.mul_one, Matrix.mul_assoc T]
      _ = 1 := by rw [hMG, Matrix.mul_one, hTS]

/-- `m c_x = β y_x²` for the mass `c_x` of a state, before (23.15) [eq:G54]. -/
private lemma passiveLow_mass (d : RespData l) (hm : d.m ≠ 0) (x : Site l) :
    d.m * d.mass x = d.β * d.y x ^ 2 := by
  unfold RespData.mass RespData.h
  field_simp

/-- `‖Ce_x‖² = β y_x²` at a positive root, Ward's identity of §33.4 [sub:hybrid-4] at the
width one. -/
private lemma passiveLow_colC (d : RespData l) {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    (hH : RealSym H) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    ∑ z, ‖d.C z x‖ ^ 2 = d.β * d.y x ^ 2 := by
  obtain ⟨L, hL, h⟩ := passiveLow_form d hH hβ hν hG
  have h1 := passiveLow_im hL h (Pi.single x 1)
  have e : d.C *ᵥ Pi.single x 1 = fun z => d.C z x := by
    rw [mulVec_single_one]
    rfl
  have e' : star (Pi.single x (1 : ℂ) : Site l → ℂ) ⬝ᵥ (fun z => d.C z x) = d.C x x := by
    rw [← Pi.single_star, star_one, single_one_dotProduct]
  rw [e, e'] at h1
  rw [← h1]
  have hy : 0 < d.y x := hν.2.2 x
  have e2 : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.G x x := by
    have hsq : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hy.le]
    simp only [RespData.C, of_apply]
    rw [Complex.ofReal_mul, ← hsq]
    ring
  have e3 : (d.G x x).im = d.y x := by
    unfold RespData.y
    rw [hG, ← hν.2.1 x]
  rw [e2, Complex.im_ofReal_mul, e3]
  ring

end Operator

/-! ### The isometry `J` -/

section Isometry

variable {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}

omit [NeZero l'] in
/-- Every fiber of a surjective map of the grids is nonempty, before (23.3) [eq:G42]. -/
private lemma passiveLow_card (ha : Function.Surjective a₀) (b : Site l') :
    (0 : ℝ) < fibreCard a₀ b := by
  obtain ⟨s, hs⟩ := ha b.1
  obtain ⟨s', hs'⟩ := ha b.2
  have h : (s, s') ∈ Finset.univ.filter fun x => fibreSite a₀ x = b :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hs hs'⟩
  exact_mod_cast Finset.card_pos.2 ⟨_, h⟩

/-- A function of the image, divided by the fiber count, sums to the primed sum, `JᵗJ = 1` of
§33.4 [sub:hybrid-4]. -/
private lemma passiveLow_fibre {K : Type*} [Field K] [CharZero K] (ha : Function.Surjective a₀)
    (f : Site l' → K) :
    ∑ x : Site l, f (fibreSite a₀ x) / (fibreCard a₀ (fibreSite a₀ x) : K) = ∑ b, f b := by
  rw [← Finset.sum_fiberwise' Finset.univ (fibreSite a₀) fun b => f b / (fibreCard a₀ b : K)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : fibreCard a₀ b ≠ 0 := by
    have := passiveLow_card ha b
    exact_mod_cast this.ne'
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h)

/-- `‖JAJᵗe_z‖² = ‖Ae_{a(z)}‖²/N_{a(z)}`, §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_col (ha : Function.Surjective a₀) (A : Matrix (Site l') (Site l') ℂ)
    (z : Site l) : ∑ x, ‖liftJ a₀ A x z‖ ^ 2 =
      (∑ b, ‖A b (fibreSite a₀ z)‖ ^ 2) / fibreCard a₀ (fibreSite a₀ z) := by
  rw [Finset.sum_div, ← passiveLow_fibre ha fun b => ‖A b (fibreSite a₀ z)‖ ^ 2 /
    (fibreCard a₀ (fibreSite a₀ z) : ℝ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold liftJ
  rw [of_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), div_pow, mul_pow,
    Real.sq_sqrt (passiveLow_card ha _).le, Real.sq_sqrt (passiveLow_card ha _).le, div_div,
    mul_comm (fibreCard a₀ (fibreSite a₀ z) : ℝ)]

/-- `JAJᵗ · JBJᵗ = J(AB)Jᵗ`, since `JᵗJ = 1`, §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_mul (ha : Function.Surjective a₀) (A B : Matrix (Site l') (Site l') ℂ) :
    liftJ a₀ A * liftJ a₀ B = liftJ a₀ (A * B) := by
  ext x z
  simp only [Matrix.mul_apply, liftJ, of_apply]
  rw [Finset.sum_div, ← passiveLow_fibre ha fun b => A (fibreSite a₀ x) b * B b (fibreSite a₀ z) /
    ((Real.sqrt (fibreCard a₀ (fibreSite a₀ x)) *
      Real.sqrt (fibreCard a₀ (fibreSite a₀ z)) : ℝ) : ℂ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : (Real.sqrt (fibreCard a₀ (fibreSite a₀ y)) : ℂ) ^ 2 =
      (fibreCard a₀ (fibreSite a₀ y) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (passiveLow_card ha _).le, Complex.ofReal_natCast]
  rw [← h]
  push_cast
  field_simp

/-- `J(A + B)Jᵗ = JAJᵗ + JBJᵗ`, §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_add (A B : Matrix (Site l') (Site l') ℂ) :
    liftJ a₀ (A + B) = liftJ a₀ A + liftJ a₀ B := by
  ext x z
  simp only [liftJ, of_apply, Matrix.add_apply, add_div]

/-- `J(tA)Jᵗ = t JAJᵗ`, §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_smul (t : ℂ) (A : Matrix (Site l') (Site l') ℂ) :
    liftJ a₀ (t • A) = t • liftJ a₀ A := by
  ext x z
  simp only [liftJ, of_apply, Matrix.smul_apply, smul_eq_mul, mul_div_assoc]

/-- `Im JAJᵗ ≥ 0` if `Im A ≥ 0`, §33.4 [sub:hybrid-4]. -/
private lemma passiveLow_pos (A : Matrix (Site l') (Site l') ℂ)
    (hA : ∀ w : Site l' → ℂ, 0 ≤ (star w ⬝ᵥ (A *ᵥ w)).im) (v : Site l → ℂ) :
    0 ≤ (star v ⬝ᵥ (liftJ a₀ A *ᵥ v)).im := by
  obtain ⟨w, hw⟩ : ∃ w : Site l' → ℂ, w = fun b =>
      ∑ y with fibreSite a₀ y = b, v y / (Real.sqrt (fibreCard a₀ b) : ℂ) := ⟨_, rfl⟩
  have e1 : ∀ x, (liftJ a₀ A *ᵥ v) x =
      (A *ᵥ w) (fibreSite a₀ x) / (Real.sqrt (fibreCard a₀ (fibreSite a₀ x)) : ℂ) := fun x => by
    simp only [Matrix.mulVec, dotProduct, liftJ, Matrix.of_apply]
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀), Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hw]
    dsimp only
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
    push_cast
    ring
  have e2 : star v ⬝ᵥ (liftJ a₀ A *ᵥ v) = star w ⬝ᵥ (A *ᵥ w) := by
    simp only [dotProduct, Pi.star_apply]
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : star (w b) =
        ∑ y with fibreSite a₀ y = b, star (v y) / (Real.sqrt (fibreCard a₀ b) : ℂ) := by
      rw [hw, star_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [e1, (Finset.mem_filter.1 hy).2]
    ring
  rw [e2]
  exact hA w

end Isometry

/-! ### The two states -/

/-- `β_w = h²/u^{61}`, §23 [sec:warm-lift]. -/
private lemma passiveLow_beta {u h : ℝ} (hu : 0 < u) : warmBeta u h = h ^ 2 / u ^ 61 := by
  have e : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu]
  unfold warmBeta
  rw [e]
  field_simp

/-- The state of the lattice of the construction is at a positive root of the real symmetric
operator of §23.3 [sub:warm-lift-3], with `β = h'²/u^{61}` and `m = u`. -/
private lemma passiveLow_prim {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B : ℝ} (hu : 1 ≤ P.u) (hg : P.Grid c b B) (hH : P.Host c) :
    RealSym (respHam' P.base' P.X') ∧ P.dat'.β = P.h' ^ 2 / P.u ^ 61 ∧ P.dat'.m = P.u ∧
      IsPositiveRoot (respHam' P.base' P.X') (4 - P.d') P.dat'.β P.dat'.ν ∧
      P.dat'.G = (fieldPencil (respHam' P.base' P.X') (4 - P.d') P.dat'.β P.dat'.ν)⁻¹ := by
  obtain ⟨hreal, -, hν, hG, hm, hβ⟩ := point_host hc hu hg hH
  have hsym : RealSym (respHam' P.base' P.X') := by
    refine ⟨hreal.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (P.X' x))), fun x y => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hreal.2 x y, zero_add, diagonal_apply]
    split_ifs <;> simp
  refine ⟨hsym, by rw [hβ, passiveLow_beta (by linarith)], hm, ?_, ?_⟩
  · rw [hβ, hν]
    exact hH.root
  · rw [hG, hβ, hν, LiftData.pen']

/-- The physical state is at a positive root of the real symmetric operator `A − T_* + diag X` of
§23.3 [sub:warm-lift-3], with `β = h²/u^{61}` and `m = u`. -/
private lemma passiveLow_phys {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {b B C₀ D₆ : ℝ} (hg : P.Grid c b B) (hH : P.Host c) (hX : LiftOut P C₀ D₆) (hu : 16 ≤ P.u)
    (hB : 1 ≤ B) :
    RealSym (respHam' P.base P.X) ∧ P.dat.β = P.h ^ 2 / P.u ^ 61 ∧ P.dat.m = P.u ∧
      IsPositiveRoot (respHam' P.base P.X) (4 - P.d) P.dat.β P.dat.ν ∧
      P.dat.G = (fieldPencil (respHam' P.base P.X) (4 - P.d) P.dat.β P.dat.ν)⁻¹ := by
  have hu0 : 0 < P.u := by linarith
  have hη : P.η ≤ 1 / 2 := by
    have h1 : P.u ^ (-B) ≤ P.u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu
    linarith [hg.tol]
  have hD := (lift_layers hg.map hη hH.layers).real
  have hbase : RealSym P.base := by
    have hhop : ∀ x y, (Anderson2D.hopping l x y).im = 0 := fun x y => by
      simp only [Anderson2D.hopping, Matrix.of_apply]
      split_ifs <;> simp
    have hdiag : (diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ)).IsHermitian :=
      isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
    have hsum : (∑ j, liftMat P.a₀ (P.Bl j)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ => (hD j).1
    refine ⟨hopping_isHermitian.sub (hsum.add hdiag), fun x y => ?_⟩
    have h1 : ((diagonal fun x => ((liftDiag P.a₀ P.q x : ℝ) : ℂ)) x y).im = 0 := by
      rw [diagonal_apply]
      split_ifs <;> simp
    have h2 : ((∑ j, liftMat P.a₀ (P.Bl j)) x y).im = 0 := by
      rw [Matrix.sum_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun j _ => (hD j).2 x y
    unfold LiftData.base LiftData.resid residSum
    rw [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im, hhop, h1, h2,
      add_zero, sub_zero]
  have hsym : RealSym (respHam' P.base P.X) := by
    refine ⟨hbase.1.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal (P.X x))), fun x y => ?_⟩
    rw [respHam', Matrix.add_apply, Complex.add_im, hbase.2 x y, zero_add, diagonal_apply]
    split_ifs <;> simp
  obtain ⟨ν, q, hν⟩ := hX.mem
  have hfield : rootField' P.base (4 - P.d) (1 / P.u) (P.X, liftTime P.u P.h) = ν :=
    (rootField_eq' (p := (P.X, liftTime P.u P.h)) hbase hν (one_div_pos.2 hu0)).2
  have hrem : Anderson2D.Grid.remVar (1 / P.u) (liftTime P.u P.h) = warmBeta P.u P.h :=
    (point_scale (l := l) (by linarith) hg.scale.mesh.1).2.1.symm
  have eβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact hrem
  have em : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have eν : P.dat.ν = ν := by
    unfold LiftData.dat stateData'
    exact hfield
  have eG : P.dat.G =
      (fieldPencil (respHam' P.base P.X) (4 - P.d) (warmBeta P.u P.h) ν)⁻¹ := by
    unfold LiftData.dat stateData' stateG'
    simp only [hfield, hrem]
  refine ⟨hsym, by rw [eβ, passiveLow_beta hu0], em, ?_, ?_⟩
  · rw [eβ, eν, ← hrem]
    exact hν.1
  · rw [eG, eβ, eν]

/-! ### The passive widths -/

/-- A ratio whose fourth power is `(1 + θ)(1 + ξ)` is close to one, for the mass comparison of
§33.4 [sub:hybrid-4]. -/
private lemma passiveLow_ratio {r θ ξ e : ℝ} (hr : 0 ≤ r) (h : r ^ 4 = (1 + θ) * (1 + ξ))
    (hθ : |θ| ≤ 8 * e) (hξ : |ξ| ≤ e) (he : 8 * e ≤ 1) : |r - 1| ≤ 10 * e := by
  have h1 : |r ^ 4 - 1| ≤ 10 * e := by
    rw [h, show (1 + θ) * (1 + ξ) - 1 = θ + ξ + θ * ξ by ring]
    have a1 := abs_add_le (θ + ξ) (θ * ξ)
    have a2 := abs_add_le θ ξ
    have a3 : |θ * ξ| ≤ 1 * e := by
      rw [abs_mul]
      exact mul_le_mul (hθ.trans he) hξ (abs_nonneg _) zero_le_one
    linarith
  refine le_trans ?_ h1
  rw [show r ^ 4 - 1 = (r - 1) * ((r + 1) * (r ^ 2 + 1)) by ring, abs_mul]
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg r]

/-- `C − JC'Jᵗ` in operator norm and on every column, at any accuracy, §33.4 [sub:hybrid-4]: by the
order `j = 1` of (23.15) [eq:G54] with Schur's test, and by the order `j = 2`, with the mass
comparison. -/
theorem lift_active (c : LiftPar) (hc : c.Ok) (N : ℝ) (hN : 0 < N) :
    LiftFor c fun _ l _ _ _ P => P.MomIn' c 21 →
      OpNormLe (P.dat.C - liftJ P.a₀ P.dat'.C) (P.u ^ (-N)) ∧ ∀ x : Site l,
        ∑ z, ‖(P.dat.C - liftJ P.a₀ P.dat'.C) z x‖ ^ 2 ≤ P.u ^ (-N) * (P.dat.m * P.dat.mass x) := by
  obtain ⟨C₀, -, hX⟩ := lift_exact c hc
  have hN1 : 0 < N + 1 := by linarith
  have ym0 := hc.center.1
  have Yp0 : 0 < c.Yp := lt_of_lt_of_le ym0 hc.center.2
  obtain ⟨D, b₀, H⟩ := liftFor_and (lift_weighted c hc (N + 1) hN1)
    (liftFor_and (lift_mass c hc (N + 1) hN1) (hX 1 one_pos))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ (N + 1), fun B hB _ => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) 0
  have hBN : N + 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ (7200 + 8 * c.Yp + 32 * c.Yp / c.ym), fun l l' _ _ P hu hP hmom => ?_⟩
  have hu' := (le_max_right _ _).trans hu
  have q0 : 0 < 32 * c.Yp / c.ym := by positivity
  have hu7 : 7200 ≤ P.u := by linarith
  have hu8 : 8 * c.Yp ≤ P.u := by linarith
  have hu32 : 32 * c.Yp / c.ym ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hw, hmass, hXo⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  have hw := hw hmom
  obtain ⟨hsym, hβ, hm, hν, hG⟩ := passiveLow_phys hP.grid hP.host hXo (by linarith)
    (by linarith : 1 ≤ B)
  obtain ⟨hsym', hβ', hm', hν', hG'⟩ := passiveLow_prim hc hu1 hP.grid hP.host
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  have hβ0 : 0 < P.dat.β := by rw [hβ]; positivity
  have hβ0' : 0 < P.dat'.β := by rw [hβ']; positivity
  obtain ⟨L', hL', hLC'⟩ := passiveLow_form P.dat' hsym' hβ0' hν' hG'
  have ha := hP.grid.map.onto
  have hy : ∀ x, 0 < P.dat.y x := hν.2.2
  have hy' : ∀ a, 0 < P.dat'.y a := hν'.2.2
  obtain ⟨n, hn⟩ : ∃ n : Site l → ℝ,
      n = fun x => (fibreCard P.a₀ (fibreSite P.a₀ x) : ℝ) := ⟨_, rfl⟩
  have hn0 : ∀ x, 0 < n x := fun x => by rw [hn]; exact passiveLow_card ha _
  obtain ⟨e, hed⟩ : ∃ e, e = P.u ^ (-(N + 1)) := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = P.u ^ (-N) := ⟨_, rfl⟩
  have e0 : 0 < e := hed ▸ Real.rpow_pos_of_pos hu0 _
  have ε0 : 0 < ε := hεd ▸ Real.rpow_pos_of_pos hu0 _
  have heε : e = ε * P.u⁻¹ := by
    rw [hed, hεd, ← Real.rpow_neg_one P.u, ← Real.rpow_add hu0]
    exact congrArg (fun t : ℝ => P.u ^ t) (by ring)
  have heu : e ≤ P.u⁻¹ := by
    rw [hed, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have huinv : P.u⁻¹ ≤ 7200⁻¹ := inv_anti₀ (by norm_num) hu7
  have he8 : 8 * e ≤ 1 := by linarith
  have hδ1 : 10 * e ≤ 1 := by linarith
  -- the two matrices with the square roots of the local masses
  obtain ⟨s, hs⟩ : ∃ s : Site l → ℝ, s = fun x => Real.sqrt (P.dat.β * P.dat.y x) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Site l → ℝ,
      t = fun x => Real.sqrt (P.dat'.β * P.dat'.y (fibreSite P.a₀ x) / n x) := ⟨_, rfl⟩
  have hs2 : ∀ x, s x ^ 2 = P.dat.β * P.dat.y x := fun x => by
    rw [hs]
    exact Real.sq_sqrt (mul_pos hβ0 (hy x)).le
  have ht2 : ∀ x, t x ^ 2 = P.dat'.β * P.dat'.y (fibreSite P.a₀ x) / n x := fun x => by
    rw [ht]
    exact Real.sq_sqrt (div_nonneg (mul_pos hβ0' (hy' _)).le (hn0 x).le)
  have s0 : ∀ x, 0 ≤ s x := fun x => by rw [hs]; exact Real.sqrt_nonneg _
  have t0 : ∀ x, 0 < t x := fun x => by
    rw [ht]
    exact Real.sqrt_pos.2 (div_pos (mul_pos hβ0' (hy' _)) (hn0 x))
  have hCe : ∀ x z, P.dat.C x z = (s x : ℂ) * P.dat.G x z * (s z : ℂ) := fun x z => by
    have hb : (Real.sqrt P.dat.β : ℂ) ^ 2 = (P.dat.β : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hβ0.le]
    simp only [RespData.C, of_apply, hs, Real.sqrt_mul hβ0.le, Complex.ofReal_mul]
    rw [← hb]
    ring
  have hCb : ∀ x z, liftJ P.a₀ P.dat'.C x z = (t x : ℂ) *
      P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ z) * (t z : ℂ) := fun x z => by
    have hb : (Real.sqrt P.dat'.β : ℂ) ^ 2 = (P.dat'.β : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hβ0'.le]
    have ex : fibreCard P.a₀ (fibreSite P.a₀ x) = n x := by rw [hn]
    have ez : fibreCard P.a₀ (fibreSite P.a₀ z) = n z := by rw [hn]
    have hr : ∀ w, Real.sqrt (P.dat'.β * P.dat'.y (fibreSite P.a₀ w) / n w) =
        Real.sqrt P.dat'.β * Real.sqrt (P.dat'.y (fibreSite P.a₀ w)) / Real.sqrt (n w) :=
      fun w => by
        rw [Real.sqrt_div (mul_pos hβ0' (hy' _)).le, Real.sqrt_mul hβ0'.le]
    simp only [liftJ, RespData.C, of_apply, ht, hr, ex, ez]
    push_cast
    rw [← hb]
    ring
  -- the ratio of the two factors
  obtain ⟨Δ, hΔd⟩ : ∃ Δ : Site l → ℝ, Δ = fun x => s x / t x - 1 := ⟨_, rfl⟩
  have hst : ∀ x, s x = (1 + Δ x) * t x := fun x => by
    have := (t0 x).ne'
    rw [hΔd]
    field_simp
    ring
  have hmassx : ∀ x, P.dat.mass x = P.dat.β / P.u * P.dat.y x ^ 2 := fun x => by
    unfold RespData.mass RespData.h
    rw [hm]
  have hchat : ∀ x, P.chat x = P.dat'.β / P.u * P.dat'.y (fibreSite P.a₀ x) ^ 2 / n x :=
    fun x => by
      unfold LiftData.chat RespData.mass RespData.h
      rw [hm', hn]
  have hΔ : ∀ x, |Δ x| ≤ 10 * e := fun x => by
    obtain ⟨c0, c1, -, -⟩ := hmass x
    rw [← hed] at c1
    have hθ : |P.h ^ 2 * n x / P.h' ^ 2 - 1| ≤ 8 * e := by
      have h1 := hP.grid.map.count (fibreSite P.a₀ x)
      have h2 : (fibreCard P.a₀ (fibreSite P.a₀ x) : ℝ) = n x := by rw [hn]
      rw [h2] at h1
      have h3 : P.u ^ (-B) ≤ e := hed ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      have h4 : P.η ≤ 8 * e := hP.grid.tol.trans (by linarith)
      rw [div_sub_one (by positivity), abs_div, abs_of_pos (pow_pos hh' 2),
        div_le_iff₀ (pow_pos hh' 2)]
      exact h1.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
    have hξ : |P.dat.mass x / P.chat x - 1| ≤ e := by
      rw [div_sub_one c0.ne', abs_div, abs_of_pos c0, div_le_iff₀ c0]
      exact c1
    have h4 : (s x / t x) ^ 4 = (1 + (P.h ^ 2 * n x / P.h' ^ 2 - 1)) *
        (1 + (P.dat.mass x / P.chat x - 1)) := by
      have h2 : (s x / t x) ^ 2 =
          P.dat.β * P.dat.y x * n x / (P.dat'.β * P.dat'.y (fibreSite P.a₀ x)) := by
        rw [div_pow, hs2, ht2]
        have := (hn0 x).ne'
        have := (hy' (fibreSite P.a₀ x)).ne'
        have := hβ0'.ne'
        field_simp
      rw [show (s x / t x) ^ 4 = ((s x / t x) ^ 2) ^ 2 by ring, h2, add_sub_cancel,
        add_sub_cancel, hmassx, hchat, hβ, hβ']
      have := (hn0 x).ne'
      have := (hy' (fibreSite P.a₀ x)).ne'
      have := hh.ne'
      have := hh'.ne'
      have := hu0.ne'
      field_simp
    have := passiveLow_ratio (div_nonneg (s0 x) (t0 x).le) h4 hθ hξ he8
    rw [hΔd]
    exact this
  have hchat2 : ∀ x, P.chat x ≤ 2 * P.dat.mass x := fun x => by
    obtain ⟨c0, c1, -, -⟩ := hmass x
    rw [← hed] at c1
    have h1 := mul_le_mul_of_nonneg_right (by linarith : e ≤ 1 / 2) c0.le
    have h2 := (abs_le.1 c1).1
    linarith
  -- the primed kernel on the lattice of the construction
  have hCb1 : OpNormLe (liftJ P.a₀ P.dat'.C) 1 := liftJ_norm ha (passiveLow_normC hL' hLC')
  have hCbcol : ∀ z, ∑ x, ‖liftJ P.a₀ P.dat'.C x z‖ ^ 2 = P.u * P.chat z := fun z => by
    rw [passiveLow_col ha, passiveLow_colC P.dat' hsym' hβ0' hν' hG', hchat]
    have h2 : (fibreCard P.a₀ (fibreSite P.a₀ z) : ℝ) = n z := by rw [hn]
    rw [h2]
    have := hu0.ne'
    field_simp
  -- the two parts of the difference
  obtain ⟨M, hMd⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = of fun x z => (s x : ℂ) * P.err x z * (s z : ℂ) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : Matrix (Site l) (Site l) ℂ,
      K = diagonal (fun x => (Δ x : ℂ)) * liftJ P.a₀ P.dat'.C +
        liftJ P.a₀ P.dat'.C * diagonal (fun x => (Δ x : ℂ)) +
        diagonal (fun x => (Δ x : ℂ)) * liftJ P.a₀ P.dat'.C * diagonal (fun x => (Δ x : ℂ)) :=
    ⟨_, rfl⟩
  have hKe : ∀ x z, K x z =
      ((Δ x + Δ z + Δ x * Δ z : ℝ) : ℂ) * liftJ P.a₀ P.dat'.C x z := fun x z => by
    rw [hKd]
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul]
    push_cast
    ring
  have hsum : P.dat.C - liftJ P.a₀ P.dat'.C = M + K := by
    ext x z
    rw [Matrix.sub_apply, Matrix.add_apply, hKe, hMd, of_apply, hCe, hCb, hst x, hst z]
    unfold LiftData.err
    push_cast
    ring
  have hE : ∀ x z, P.err x z = P.err z x := fun x z => by
    unfold LiftData.err
    rw [hG, hG', root_resolvent_symm hsym.1 hsym.2 hν.1 x z,
      root_resolvent_symm hsym'.1 hsym'.2 hν'.1 (fibreSite P.a₀ x) (fibreSite P.a₀ z)]
  have hsum1 : ∀ x, ∑ z, ‖P.err x z‖ ≤ e / P.h ^ 2 := fun x => by
    have h1 := hw 1 (by simp) x
    simp only [pow_zero, one_mul, pow_one] at h1
    rw [le_div_iff₀ (pow_pos hh 2), mul_comm, hed]
    exact h1
  have hsum2 : ∀ x, ∑ z, ‖P.err x z‖ ^ 2 ≤ e / P.h ^ 2 := fun x => by
    have h1 := hw 2 (by simp) x
    simp only [pow_zero, one_mul] at h1
    rw [le_div_iff₀ (pow_pos hh 2), mul_comm, hed]
    exact h1
  have hsmax : ∀ x, s x ^ 2 ≤ 2 * c.Yp * P.dat.β := fun x => by
    rw [hs2, mul_comm (2 * c.Yp)]
    exact mul_le_mul_of_nonneg_left (hmass x).2.2.2 hβ0.le
  have hss : ∀ x z, s x * s z ≤ 2 * c.Yp * P.dat.β := fun x z => by
    nlinarith [sq_nonneg (s x - s z), hsmax x, hsmax z]
  have hMn : ∀ x z, ‖M x z‖ = s x * s z * ‖P.err x z‖ := fun x z => by
    rw [hMd, of_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (s0 x), Real.norm_of_nonneg (s0 z)]
    ring
  have hβh : P.dat.β / P.h ^ 2 = (P.u ^ 61)⁻¹ := by
    rw [hβ]
    have := hh.ne'
    field_simp
  have hrow : ∀ x, ∑ z, ‖M x z‖ ≤ ε / 4 := fun x => by
    have h1 : ∑ z, ‖M x z‖ ≤ 2 * c.Yp * P.dat.β * (e / P.h ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum1 x) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hMn]
      exact mul_le_mul_of_nonneg_right (hss x z) (norm_nonneg _)
    have h2 : 2 * c.Yp * P.dat.β * (e / P.h ^ 2) = 2 * c.Yp * (P.u ^ 61)⁻¹ * P.u⁻¹ * ε := by
      rw [← hβh, heε]
      ring
    have h3 : 2 * c.Yp * (P.u ^ 61)⁻¹ * P.u⁻¹ ≤ 1 / 4 := by
      have h4 : (P.u ^ 61)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      have h5 : 2 * c.Yp * P.u⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hu0]
        linarith
      calc 2 * c.Yp * (P.u ^ 61)⁻¹ * P.u⁻¹ = (P.u ^ 61)⁻¹ * (2 * c.Yp * P.u⁻¹) := by ring
        _ ≤ 1 * (1 / 4) := mul_le_mul h4 h5 (by positivity) zero_le_one
        _ = 1 / 4 := one_mul _
    have h6 := mul_le_mul_of_nonneg_right h3 ε0.le
    linarith
  have hMsym : ∀ x z, ‖M x z‖ = ‖M z x‖ := fun x z => by
    rw [hMn, hMn, hE x z, mul_comm (s x)]
  have hMop : OpNormLe M (ε / 4) := by
    refine Anderson2D.Return.transferSquares_schur M (ε / 4) (by positivity) hrow fun z => ?_
    rw [Finset.sum_congr rfl fun x _ => hMsym x z]
    exact hrow z
  have hKop : ∀ v : Site l → ℂ,
      ‖WithLp.toLp 2 (K *ᵥ v)‖ ≤ 30 * e * ‖WithLp.toLp 2 v‖ := fun v => by
    have hD : ∀ w : Site l → ℂ, ‖WithLp.toLp 2 (diagonal (fun x => (Δ x : ℂ)) *ᵥ w)‖ ≤
        10 * e * ‖WithLp.toLp 2 w‖ := by
      refine (passiveLow_op (by positivity)).1 fun w => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hΔ x) 2) (sq_nonneg _)
    have hC1 := (passiveLow_op zero_le_one).1 hCb1
    have h1 := hD (liftJ P.a₀ P.dat'.C *ᵥ v)
    have h2 := hC1 v
    have h3 := hC1 (diagonal (fun x => (Δ x : ℂ)) *ᵥ v)
    have h4 := hD (liftJ P.a₀ P.dat'.C *ᵥ (diagonal (fun x => (Δ x : ℂ)) *ᵥ v))
    have h5 := hD v
    rw [one_mul] at h2 h3
    rw [hKd, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, WithLp.toLp_add, WithLp.toLp_add]
    refine (norm_add₃_le).trans ?_
    have e10 : 0 ≤ 10 * e := by positivity
    have a1 := h1.trans (mul_le_mul_of_nonneg_left h2 e10)
    have a2 := h3.trans h5
    have a3 := h4.trans (mul_le_mul_of_nonneg_left a2 e10)
    have a4 := mul_le_mul_of_nonneg_right hδ1
      (mul_nonneg e10 (norm_nonneg (WithLp.toLp 2 v)))
    linarith
  have h30 : 30 * e ≤ ε / 4 := by
    have h1 : 120 * P.u⁻¹ ≤ 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ε0.le
    have h3 : 30 * e = 30 * (ε * P.u⁻¹) := by rw [heε]
    linarith
  rw [← hεd]
  refine ⟨?_, fun x => ?_⟩
  · rw [hsum, passiveLow_op ε0.le]
    intro v
    have h1 := (passiveLow_op (by positivity : 0 ≤ ε / 4)).1 hMop v
    have h2 := (hKop v).trans (mul_le_mul_of_nonneg_right h30 (norm_nonneg _))
    rw [add_mulVec, WithLp.toLp_add]
    refine (norm_add_le _ _).trans ?_
    have h3 := mul_nonneg ε0.le (norm_nonneg (WithLp.toLp 2 v))
    linarith
  · have hW : P.dat.m * P.dat.mass x = P.dat.β * P.dat.y x ^ 2 :=
      passiveLow_mass P.dat (by rw [hm]; exact hu0.ne') x
    have W0 : 0 ≤ P.dat.m * P.dat.mass x := by
      rw [hW]
      exact mul_nonneg hβ0.le (sq_nonneg _)
    have hMcol : ∑ z, ‖M z x‖ ^ 2 ≤ 2 * c.Yp * P.dat.β * s x ^ 2 * (e / P.h ^ 2) := by
      have h1 : ∑ z, ‖M z x‖ ^ 2 ≤ ∑ z, 2 * c.Yp * P.dat.β * s x ^ 2 * ‖P.err x z‖ ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hMn, hE z x, mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hsmax z) (sq_nonneg _)) (sq_nonneg _)
      rw [← Finset.mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hsum2 x) (by positivity))
    have hM2 : 2 * ∑ z, ‖M z x‖ ^ 2 ≤ ε / 2 * (P.dat.m * P.dat.mass x) := by
      have h1 : 2 * c.Yp * P.dat.β * s x ^ 2 * (e / P.h ^ 2) =
          2 * c.Yp / P.dat.y x * (P.u ^ 61)⁻¹ * P.u⁻¹ * ε * (P.dat.m * P.dat.mass x) := by
        rw [hW, hs2, ← hβh, heε]
        have := (hy x).ne'
        field_simp
      have h2 : 4 * c.Yp / P.dat.y x * (P.u ^ 61)⁻¹ * P.u⁻¹ ≤ 1 / 2 := by
        have h3 : (P.u ^ 61)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
        have h4 : 4 * c.Yp / P.dat.y x ≤ 16 * c.Yp / c.ym := by
          rw [div_le_div_iff₀ (hy x) ym0]
          have := mul_le_mul_of_nonneg_left (hmass x).2.2.1 (by positivity : 0 ≤ 16 * c.Yp)
          linarith
        have h5 : 16 * c.Yp / c.ym * P.u⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hu0]
          have : 16 * c.Yp / c.ym = (32 * c.Yp / c.ym) / 2 := by ring
          linarith
        have h6 : 0 ≤ 4 * c.Yp / P.dat.y x := div_nonneg (by positivity) (hy x).le
        calc 4 * c.Yp / P.dat.y x * (P.u ^ 61)⁻¹ * P.u⁻¹
            ≤ 4 * c.Yp / P.dat.y x * 1 * P.u⁻¹ := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h6) (by positivity)
          _ ≤ 16 * c.Yp / c.ym * P.u⁻¹ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right h4 (by positivity)
          _ ≤ 1 / 2 := h5
      have h7 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ε0.le W0)
      have h8 : 4 * c.Yp / P.dat.y x * (P.u ^ 61)⁻¹ * P.u⁻¹ * (ε * (P.dat.m * P.dat.mass x)) =
          2 * (2 * c.Yp / P.dat.y x * (P.u ^ 61)⁻¹ * P.u⁻¹ * ε * (P.dat.m * P.dat.mass x)) := by
        ring
      linarith
    have hKcol : ∑ z, ‖K z x‖ ^ 2 ≤ (30 * e) ^ 2 * (P.u * P.chat x) := by
      have h1 : ∑ z, ‖K z x‖ ^ 2 ≤ ∑ z, (30 * e) ^ 2 * ‖liftJ P.a₀ P.dat'.C z x‖ ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hKe, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
        have h2 := abs_add_le (Δ z + Δ x) (Δ z * Δ x)
        have h3 := abs_add_le (Δ z) (Δ x)
        have h4 : |Δ z * Δ x| ≤ 1 * (10 * e) := by
          rw [abs_mul]
          exact mul_le_mul ((hΔ z).trans hδ1) (hΔ x) (abs_nonneg _) zero_le_one
        linarith [hΔ x, hΔ z]
      rwa [← Finset.mul_sum, hCbcol] at h1
    have hK2 : 2 * ∑ z, ‖K z x‖ ^ 2 ≤ ε / 2 * (P.dat.m * P.dat.mass x) := by
      have h1 : P.u * P.chat x ≤ 2 * (P.dat.m * P.dat.mass x) := by
        rw [hm]
        have := mul_le_mul_of_nonneg_left (hchat2 x) hu0.le
        linarith
      have h2 := hKcol.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
      have h3 : 7200 * (30 * e) ^ 2 ≤ 900 * ε := by
        have h4 : e * (7200 * e) ≤ e * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) e0.le
        have h5 : e ≤ ε * 7200⁻¹ := heε ▸ mul_le_mul_of_nonneg_left huinv ε0.le
        linarith
      have h6 := mul_le_mul_of_nonneg_right h3 W0
      linarith
    have h1 : ∑ z, ‖(P.dat.C - liftJ P.a₀ P.dat'.C) z x‖ ^ 2 ≤
        ∑ z, (2 * ‖M z x‖ ^ 2 + 2 * ‖K z x‖ ^ 2) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hsum, Matrix.add_apply]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (M z x) (K z x)) 2
      nlinarith [sq_nonneg (‖M z x‖ - ‖K z x‖)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith

/-- The lift of the passive kernel of the construction, §33.4 [sub:hybrid-4]: for `C̄ = JC'Jᵗ` the
kernel `C̄_ω = (1 − i(ω − 1)C̄)⁻¹C̄` is `JC'_ωJᵗ`, the inverse is a contraction, and the column at
`x` satisfies `ω‖C̄_ωe_x‖² ≤ 2C_Puc_x`. -/
theorem lift_passive_main (c : LiftPar) (hc : c.Ok) :
    LiftFor c fun _ l _ _ _ P => ∀ Cp ω : ℝ, 1 ≤ ω → PassiveDiagLine P.dat' Cp →
      let R : Matrix (Site l) (Site l) ℂ :=
        (1 - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • liftJ P.a₀ P.dat'.C)⁻¹
      R * liftJ P.a₀ P.dat'.C = liftJ P.a₀ (passiveC P.dat'.C ω) ∧ OpNormLe R 1 ∧ ∀ x : Site l,
        ω * ∑ z, ‖liftJ P.a₀ (passiveC P.dat'.C ω) z x‖ ^ 2 ≤
          2 * Cp * (P.dat.m * P.dat.mass x) := by
  obtain ⟨D, b₀, H⟩ := lift_mass c hc 1 one_pos
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨B₀, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B hB j
  refine ⟨max u₀ 2, fun l l' _ _ P hu hP Cp ω hω hpas => ?_⟩
  have hu2 : 2 ≤ P.u := (le_max_right _ _).trans hu
  have hu0 : 0 < P.u := by linarith
  have hmass := H l l' P ((le_max_left _ _).trans hu) hP
  intro R
  have ha := hP.grid.map.onto
  obtain ⟨hsym', hβ', hm', hν', hG'⟩ := passiveLow_prim hc (by linarith) hP.grid hP.host
  have hh' := hP.grid.scale'.mesh.1
  have hβ0' : 0 < P.dat'.β := by rw [hβ']; positivity
  obtain ⟨L', hL', hLC'⟩ := passiveLow_form P.dat' hsym' hβ0' hν' hG'
  obtain ⟨hward, hp2, -, -⟩ := passiveLow_core hL' hLC' hω
  have ht : 0 ≤ ω - 1 := by linarith
  have hC' : ∀ w : Site l' → ℂ, 0 ≤ (star w ⬝ᵥ (P.dat'.C *ᵥ w)).im := fun w => by
    rw [passiveLow_im hL' hLC']
    exact Finset.sum_nonneg fun a _ => sq_nonneg _
  obtain ⟨-, hR⟩ := passiveLow_contr (passiveLow_pos (l := l) (a₀ := P.a₀) _ hC') ht
  obtain ⟨hN', -⟩ := passiveLow_contr hC' ht
  refine ⟨?_, hR, fun x => ?_⟩
  · obtain ⟨R', hR'⟩ : ∃ R' : Matrix (Site l') (Site l') ℂ,
        R' = (1 - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • P.dat'.C)⁻¹ := ⟨_, rfl⟩
    have h1 : R' - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • (P.dat'.C * R') = 1 := by
      have h2 := mul_nonsing_inv _ hN'
      rwa [← hR', Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at h2
    have h3 : liftJ P.a₀ R' - (Complex.I * ((ω - 1 : ℝ) : ℂ)) • liftJ P.a₀ (P.dat'.C * R') =
        liftJ (l := l) P.a₀ 1 := by
      rw [← passiveLow_smul, sub_eq_iff_eq_add', ← passiveLow_add, ← h1, add_sub_cancel]
    have hRe : R = liftJ P.a₀ R' + 1 - liftJ P.a₀ 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.mul_one, passiveLow_mul ha, passiveLow_mul ha, Matrix.mul_one, add_sub_cancel_right,
        ← h3]
      abel
    have h4 : passiveC P.dat'.C ω = R' * P.dat'.C := by rw [hp2, hR']
    rw [hRe, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, passiveLow_mul ha,
      passiveLow_mul ha, Matrix.one_mul, h4]
    abel
  · have hn : (0 : ℝ) < fibreCard P.a₀ (fibreSite P.a₀ x) := passiveLow_card ha _
    have hm : P.dat.m = P.u := by
      unfold LiftData.dat stateData'
      exact one_div_one_div _
    have hmass' : 0 < P.dat'.m * P.dat'.mass (fibreSite P.a₀ x) := by
      rw [passiveLow_mass P.dat' (by rw [hm']; exact hu0.ne')]
      exact mul_pos hβ0' (pow_pos (hν'.2.2 _) 2)
    have h1 := hpas ω hω (fibreSite P.a₀ x)
    rw [hward, div_le_iff₀ hmass'] at h1
    have hCp : 0 ≤ Cp := by
      refine nonneg_of_mul_nonneg_left (le_trans ?_ h1) hmass'
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have h2 : P.chat x ≤ 2 * P.dat.mass x := by
      obtain ⟨c0, c1, -, -⟩ := hmass x
      rw [Real.rpow_neg_one] at c1
      have h3 : P.u⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hu2
      have h4 := mul_le_mul_of_nonneg_right h3 c0.le
      have h5 := (abs_le.1 c1).1
      linarith
    rw [passiveLow_col ha, ← mul_div_assoc]
    refine (div_le_div_of_nonneg_right h1 hn.le).trans ?_
    have e1 : Cp * (P.dat'.m * P.dat'.mass (fibreSite P.a₀ x)) /
        (fibreCard P.a₀ (fibreSite P.a₀ x) : ℝ) = Cp * P.u * P.chat x := by
      unfold LiftData.chat
      rw [hm']
      ring
    rw [e1, hm]
    have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCp hu0.le)
    linarith

/-- The widths `1 ≤ ω ≤ u^A` of §33.4 [sub:hybrid-4]: if the passive diagonal on the lattice of the
construction is at most `C_P`, the physical one is at most `4C_P`; the accuracy of the lift is
chosen after `A`. -/
theorem lift_passive (c : LiftPar) (hc : c.Ok) (A : ℝ) (hA : 0 < A) :
    LiftFor c fun _ l _ _ _ P => P.MomIn' c 21 → ∀ Cp : ℝ, Cp ≤ Real.sqrt P.u →
      PassiveDiagLine P.dat' Cp → ∀ ω : ℝ, 1 ≤ ω → ω ≤ P.u ^ A → ∀ x : Site l,
        (passiveN P.dat.C ω x x).re / (P.dat.m * P.dat.mass x) ≤ 4 * Cp := by
  have hN : 0 < 2 * A + 2 := by linarith
  obtain ⟨C₀, -, hX⟩ := lift_exact c hc
  obtain ⟨D, b₀, H⟩ := liftFor_and (lift_active c hc (2 * A + 2) hN)
    (liftFor_and (lift_passive_main c hc) (hX 1 one_pos))
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, H⟩ := H b hb
  refine ⟨max B₀ 1, fun B hB j => ?_⟩
  obtain ⟨u₀, H⟩ := H B ((le_max_left _ _).trans hB) j
  have hB1 : 1 ≤ B := (le_max_right _ _).trans hB
  refine ⟨max u₀ 16, fun l l' _ _ P hu hP hmom Cp _ hpas ω hω hωu x => ?_⟩
  have hu16 : 16 ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hact, hmain, hXo⟩ := H l l' P ((le_max_left _ _).trans hu) hP
  obtain ⟨hop, hcol⟩ := hact hmom
  obtain ⟨hRC, -, hpass⟩ := hmain Cp ω hω hpas
  obtain ⟨hsym, hβ, hm, hν, hG⟩ := passiveLow_phys hP.grid hP.host hXo hu16 hB1
  obtain ⟨hsym', hβ', hm', hν', hG'⟩ := passiveLow_prim hc hu1 hP.grid hP.host
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  have hβ0 : 0 < P.dat.β := by rw [hβ]; positivity
  have hβ0' : 0 < P.dat'.β := by rw [hβ']; positivity
  obtain ⟨L, hL, hLC⟩ := passiveLow_form P.dat hsym hβ0 hν hG
  obtain ⟨L', hL', hLC'⟩ := passiveLow_form P.dat' hsym' hβ0' hν' hG'
  obtain ⟨hward, hp2, -, hR⟩ := passiveLow_core hL hLC hω
  have ha := hP.grid.map.onto
  have ht : 0 ≤ ω - 1 := by linarith
  -- `C_P ≥ 1` by the passive diagonal at the width one
  have hCp : 1 ≤ Cp := by
    obtain ⟨hw1, -, -, -⟩ := passiveLow_core hL' hLC' (le_refl (1 : ℝ))
    have hP1 : passiveC P.dat'.C 1 = P.dat'.C := by
      unfold passiveC
      rw [sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero,
        nonsing_inv_nonsing_inv _ (isUnit_det_of_left_inverse hLC')]
    have h1 := hpas 1 le_rfl 0
    have h2 : 0 < P.dat'.m * P.dat'.mass 0 := by
      rw [passiveLow_mass P.dat' (by rw [hm']; exact hu0.ne')]
      exact mul_pos hβ0' (pow_pos (hν'.2.2 _) 2)
    rw [hw1, one_mul, hP1, passiveLow_colC P.dat' hsym' hβ0' hν' hG',
      ← passiveLow_mass P.dat' (by rw [hm']; exact hu0.ne'), div_self h2.ne'] at h1
    exact h1
  have hC' : ∀ w : Site l' → ℂ, 0 ≤ (star w ⬝ᵥ (P.dat'.C *ᵥ w)).im := fun w => by
    rw [passiveLow_im hL' hLC']
    exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have hC : ∀ w : Site l → ℂ, 0 ≤ (star w ⬝ᵥ (P.dat.C *ᵥ w)).im := fun w => by
    rw [passiveLow_im hL hLC]
    exact Finset.sum_nonneg fun a _ => sq_nonneg _
  obtain ⟨hNb, -⟩ := passiveLow_contr (passiveLow_pos (l := l) (a₀ := P.a₀) _ hC') ht
  obtain ⟨hNc, -⟩ := passiveLow_contr hC ht
  have hRb := (passiveLow_contr (passiveLow_pos (l := l) (a₀ := P.a₀) _ hC') ht).2
  -- the resolvent identity `C_ω − C̄_ω = R(C − C̄)R̄`
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = Complex.I * ((ω - 1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hTn : ‖T‖ = ω - 1 := by
    rw [hT, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  rw [← hT] at hNb hNc hRb hRC hp2 hR
  obtain ⟨Cb, hCbd⟩ : ∃ Cb : Matrix (Site l) (Site l) ℂ, Cb = liftJ P.a₀ P.dat'.C := ⟨_, rfl⟩
  rw [← hCbd] at hNb hRb hRC hop hcol
  obtain ⟨Rb, hRbd⟩ : ∃ Rb : Matrix (Site l) (Site l) ℂ, Rb = (1 - T • Cb)⁻¹ := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : Matrix (Site l) (Site l) ℂ, R = (1 - T • P.dat.C)⁻¹ := ⟨_, rfl⟩
  rw [← hRbd] at hRb hRC
  rw [← hRd] at hp2 hR
  have r1 : Rb * (1 - T • Cb) = 1 := hRbd ▸ nonsing_inv_mul _ hNb
  have r2 : (1 - T • Cb) * Rb = 1 := hRbd ▸ mul_nonsing_inv _ hNb
  have r3 : R * (1 - T • P.dat.C) = 1 := hRd ▸ nonsing_inv_mul _ hNc
  have r4 : (1 - T • P.dat.C) * R = 1 := hRd ▸ mul_nonsing_inv _ hNc
  have hcomm : Cb * Rb = Rb * Cb := by
    have h1 : Cb * (1 - T • Cb) = (1 - T • Cb) * Cb := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    calc Cb * Rb = Rb * (1 - T • Cb) * (Cb * Rb) := by rw [r1, Matrix.one_mul]
      _ = Rb * ((1 - T • Cb) * Cb) * Rb := by simp only [Matrix.mul_assoc]
      _ = Rb * Cb * ((1 - T • Cb) * Rb) := by rw [← h1]; simp only [Matrix.mul_assoc]
      _ = Rb * Cb := by rw [r2, Matrix.mul_one]
  have hres : passiveC P.dat.C ω - Rb * Cb = R * (P.dat.C - Cb) * Rb := by
    have h1 : (1 - T • P.dat.C) * (passiveC P.dat.C ω - Rb * Cb) * (1 - T • Cb) =
        P.dat.C - Cb := by
      have a1 : (1 - T • P.dat.C) * passiveC P.dat.C ω = P.dat.C := by
        rw [hp2, ← Matrix.mul_assoc, r4, Matrix.one_mul]
      have a2 : Rb * Cb * (1 - T • Cb) = Cb := by
        rw [← hcomm, Matrix.mul_assoc, r1, Matrix.mul_one]
      rw [Matrix.mul_sub (1 - T • P.dat.C) (passiveC P.dat.C ω) (Rb * Cb), a1, Matrix.sub_mul,
        Matrix.mul_assoc (1 - T • P.dat.C), a2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [← h1]
    calc passiveC P.dat.C ω - Rb * Cb
        = R * (1 - T • P.dat.C) * (passiveC P.dat.C ω - Rb * Cb) * ((1 - T • Cb) * Rb) := by
          rw [r3, r2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hRb1 : Rb = 1 + T • (Rb * Cb) := by
    have h1 := r1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add] at h1
    exact h1
  -- the column at `x`
  obtain ⟨ex, hex⟩ : ∃ ex : Site l → ℂ, ex = Pi.single x 1 := ⟨_, rfl⟩
  have hcolv : ∀ M : Matrix (Site l) (Site l) ℂ,
      ‖WithLp.toLp 2 (M *ᵥ ex)‖ ^ 2 = ∑ z, ‖M z x‖ ^ 2 := fun M => by
    have e : M *ᵥ ex = fun z => M z x := by
      rw [hex, mulVec_single_one]
      rfl
    rw [EuclideanSpace.norm_sq_eq, e]
  have hvec : passiveC P.dat.C ω *ᵥ ex = (Rb * Cb) *ᵥ ex + R *ᵥ ((P.dat.C - Cb) *ᵥ ex) +
      T • (R *ᵥ ((P.dat.C - Cb) *ᵥ ((Rb * Cb) *ᵥ ex))) := by
    have h1 : Rb *ᵥ ex = ex + T • ((Rb * Cb) *ᵥ ex) := by
      conv_lhs => rw [hRb1]
      rw [add_mulVec, one_mulVec, smul_mulVec]
    have h2 : passiveC P.dat.C ω = Rb * Cb + R * (P.dat.C - Cb) * Rb := by
      rw [← hres, add_sub_cancel]
    rw [h2, add_mulVec, ← mulVec_mulVec ex (R * (P.dat.C - Cb)), h1, mulVec_add, mulVec_smul,
      ← mulVec_mulVec ex R, ← mulVec_mulVec _ R, add_assoc]
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = P.u ^ (-(2 * A + 2)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := hεd ▸ Real.rpow_pos_of_pos hu0 _
  rw [← hεd] at hop hcol
  obtain ⟨a, had⟩ : ∃ a, a = ‖WithLp.toLp 2 ((Rb * Cb) *ᵥ ex)‖ := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = ‖WithLp.toLp 2 ((P.dat.C - Cb) *ᵥ ex)‖ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := had ▸ norm_nonneg _
  have d0 : 0 ≤ d := hdd ▸ norm_nonneg _
  have hRn : ∀ v : Site l → ℂ, ‖WithLp.toLp 2 (R *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := fun v => by
    have := (passiveLow_op zero_le_one).1 hR v
    rwa [one_mul] at this
  have hbound : ‖WithLp.toLp 2 (passiveC P.dat.C ω *ᵥ ex)‖ ≤ a * (1 + (ω - 1) * ε) + d := by
    rw [hvec, WithLp.toLp_add, WithLp.toLp_add, WithLp.toLp_smul]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, hTn, ← had]
    have h1 := (hRn ((P.dat.C - Cb) *ᵥ ex)).trans_eq hdd.symm
    have h2 := (hRn ((P.dat.C - Cb) *ᵥ ((Rb * Cb) *ᵥ ex))).trans
      ((passiveLow_op ε0.le).1 hop ((Rb * Cb) *ᵥ ex))
    rw [← had] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 ht
    linarith
  have hW : P.dat.m * P.dat.mass x = P.dat.β * P.dat.y x ^ 2 :=
    passiveLow_mass P.dat (by rw [hm]; exact hu0.ne') x
  have W0 : 0 < P.dat.m * P.dat.mass x := by
    rw [hW]
    exact mul_pos hβ0 (pow_pos (hν.2.2 x) 2)
  have haW : ω * a ^ 2 ≤ 2 * Cp * (P.dat.m * P.dat.mass x) := by
    rw [had, hcolv, hRC]
    exact hpass x
  have hdW : d ^ 2 ≤ ε * (P.dat.m * P.dat.mass x) := by
    rw [hdd, hcolv]
    exact hcol x
  have hωε : ω * ε ≤ 1 / 256 := by
    have h1 : ω * ε ≤ P.u ^ A * ε := mul_le_mul_of_nonneg_right hωu ε0.le
    have h2 : P.u ^ A * ε ≤ P.u ^ (-2 : ℝ) := by
      rw [hεd, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h3 : P.u ^ (-2 : ℝ) ≤ 1 / 256 := by
      rw [Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hu16 2
      linarith
    linarith
  have htε0 : 0 ≤ (ω - 1) * ε := mul_nonneg ht ε0.le
  have htε : (ω - 1) * ε ≤ 1 / 256 := by linarith
  have hfinal : ω * ‖WithLp.toLp 2 (passiveC P.dat.C ω *ᵥ ex)‖ ^ 2 ≤
      4 * Cp * (P.dat.m * P.dat.mass x) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have h2 : (a * (1 + (ω - 1) * ε) + d) ^ 2 ≤
        5 / 4 * (a * (1 + (ω - 1) * ε)) ^ 2 + 5 * d ^ 2 := by
      nlinarith [sq_nonneg (a * (1 + (ω - 1) * ε) - 4 * d)]
    have h3 : (1 + (ω - 1) * ε) ^ 2 ≤ 65 / 64 := by
      have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + (ω - 1) * ε ≤ 257 / 256) 2
      linarith
    have h4 : (a * (1 + (ω - 1) * ε)) ^ 2 ≤ a ^ 2 * (65 / 64) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    have h5 : ω * d ^ 2 ≤ 1 / 256 * (P.dat.m * P.dat.mass x) := by
      have h6 := mul_le_mul_of_nonneg_left hdW (by linarith : 0 ≤ ω)
      have h7 := mul_le_mul_of_nonneg_right hωε W0.le
      linarith
    have h8 := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith : 0 ≤ ω)
    have h9 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ ω)
    have h10 := mul_le_mul_of_nonneg_right hCp W0.le
    linarith
  rw [hcolv] at hfinal
  rw [div_le_iff₀ W0, hward]
  exact hfinal

end AndersonEdge
