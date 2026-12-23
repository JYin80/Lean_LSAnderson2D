module

public import Anderson2D.Evol.Comparison
public import Anderson2D.Evol.BranchStep
public import Anderson2D.Evol.InverseRule
public import Anderson2D.Grid.Chaos
public import Anderson2D.Grid.Azuma
public import Anderson2D.Free.GapLower
public import Anderson2D.Free.Moments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Grid.Dilation

/-!
# The comparison with the reference evolution on a stopped prefix

The claim after (13.7): on a prefix stopped while the two integrals of (13.7) stay within
their tolerances, outside a small probability the positive solution continues and (13.3) holds
at every node.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Operator bounds in counting coordinates -/

/-- The triangle inequality of the counting `ℓ²` norm. -/
private theorem cc_l2_add (x y : Site l → ℂ) :
    Real.sqrt (∑ a, ‖x a + y a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖x a‖ ^ 2) + Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq] using h

/-- `‖M‖ ≤ t` in the square-root form. -/
private theorem cc_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

/-- The square-root form gives `‖M‖ ≤ t`. -/
private theorem cc_op_of_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (_ht : 0 ≤ t)
    (h : ∀ x : Site l → ℂ,
      Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :
    OpNormLe M t := by
  intro x
  have h0 : 0 ≤ ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h x) 2
  rwa [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1] at h2

/-- A vector of zero counting norm vanishes. -/
private theorem cc_l2_eq_zero {x : Site l → ℂ} (h : Real.sqrt (∑ a, ‖x a‖ ^ 2) ≤ 0) : x = 0 := by
  have h0 : ∑ a, ‖x a‖ ^ 2 = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm h (Real.sqrt_nonneg _)))
      (Finset.sum_nonneg fun a _ => sq_nonneg _)
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖x b‖).mp h0 a
    (Finset.mem_univ a)
  simpa using this

/-- Perturbation of `(I − A)⁻¹` in operator norm: for `‖(I − A)⁻¹‖ ≤ a`, `‖B − A‖ ≤ t` and
`at < 1`, `I − B` is invertible with `‖(I − B)⁻¹‖ ≤ a/(1 − at)`. -/
private theorem cc_inv_perturb {A B : Matrix (Site l) (Site l) ℂ} {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hat : a * t < 1) (hA : IsUnit (1 - A).det) (hAi : OpNormLe (1 - A)⁻¹ a)
    (hBA : OpNormLe (B - A) t) :
    IsUnit (1 - B).det ∧ OpNormLe (1 - B)⁻¹ (a / (1 - a * t)) := by
  have h1 : 0 < 1 - a * t := by linarith
  have key : ∀ x : Site l → ℂ, (1 - a * t) * Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤
      a * Real.sqrt (∑ i, ‖((1 - B) *ᵥ x) i‖ ^ 2) := by
    intro x
    set u : Site l → ℂ := (1 - B) *ᵥ x with hu
    set w : Site l → ℂ := (B - A) *ᵥ x with hw
    have e1 : (1 - A) *ᵥ x = fun i => u i + w i := by
      rw [hu, hw, ← Pi.add_def, ← add_mulVec]; congr 1; abel
    have e2 : x = (1 - A)⁻¹ *ᵥ ((1 - A) *ᵥ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
    have s1 := cc_op_sqrt ha hAi ((1 - A) *ᵥ x)
    rw [← e2, e1] at s1
    have s2 := cc_l2_add u w
    have s3 : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ t * Real.sqrt (∑ i, ‖x i‖ ^ 2) :=
      cc_op_sqrt ht hBA x
    have s4 := mul_le_mul_of_nonneg_left (s2.trans (add_le_add le_rfl s3)) ha
    nlinarith
  have hunit : IsUnit (1 - B).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have k := key x
    rw [hx] at k
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero, mul_zero] at k
    exact hx0 (cc_l2_eq_zero (by nlinarith [Real.sqrt_nonneg (∑ i, ‖x i‖ ^ 2)]))
  refine ⟨hunit, cc_op_of_sqrt (div_nonneg ha h1.le) fun y => ?_⟩
  have k := key ((1 - B)⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec] at k
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith

/-- Operator bounds multiply. -/
private theorem cc_op_mul {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) := by
  refine cc_op_of_sqrt (mul_nonneg hs ht) fun x => ?_
  rw [← mulVec_mulVec]
  calc _ ≤ s * Real.sqrt (∑ a, ‖(B *ᵥ x) a‖ ^ 2) := cc_op_sqrt hs hA _
    _ ≤ s * (t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) := mul_le_mul_of_nonneg_left (cc_op_sqrt ht hB x) hs
    _ = _ := by ring

/-- An operator bound can be raised. -/
private theorem cc_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))


/-! ### The projections `Π`, `Π₀` and the quadratic form order -/

private theorem cc_card_ne : (Fintype.card (Site l) : ℝ) ≠ 0 := by
  simp [Fintype.card_prod, ZMod.card, NeZero.ne l]

private theorem cc_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

private theorem cc_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
  have hN := cc_card_ne (l := l)
  ext a b
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem cc_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b; rfl

private theorem cc_offT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  rw [offConst, transpose_sub, transpose_one, cc_PT]

private theorem cc_offoff : (offConst : Matrix (Site l) (Site l) ℝ) * offConst = offConst := by
  rw [offConst, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, cc_PP]
  abel

private theorem cc_PX {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0) :
    constProj * X = 0 := by
  have h := congrArg transpose hXP
  rwa [transpose_mul, cc_PT, hX, transpose_zero] at h

/-- The inverse on the range of `Π₀` of a symmetric `X` killing constants, with `X + Π`
invertible. -/
private theorem cc_K {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0)
    (hdet : IsUnit (X + constProj).det) :
    (X + constProj)⁻¹ = offConstInv X + constProj ∧
      offConstInv X * constProj = 0 ∧ constProj * offConstInv X = 0 ∧
      X * offConstInv X = offConst ∧ offConstInv X * X = offConst ∧
      (offConstInv X)ᵀ = offConstInv X := by
  have hPX := cc_PX hX hXP
  set Y := (X + constProj)⁻¹ with hY
  have h1 : Y * (X + constProj) = 1 := nonsing_inv_mul _ hdet
  have h2 : (X + constProj) * Y = 1 := mul_nonsing_inv _ hdet
  have hYP : Y * constProj = constProj := by
    have e : (X + constProj) * constProj = constProj := by
      rw [Matrix.add_mul, hXP, zero_add, cc_PP]
    calc Y * constProj = Y * ((X + constProj) * constProj) := by rw [e]
      _ = constProj := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hPY : constProj * Y = constProj := by
    have e : constProj * (X + constProj) = constProj := by
      rw [Matrix.mul_add, hPX, zero_add, cc_PP]
    calc constProj * Y = (constProj * (X + constProj)) * Y := by rw [e]
      _ = constProj := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have hXY : X * Y = 1 - constProj := by
    rw [Matrix.add_mul, hPY] at h2; rw [← h2]; abel
  have hYX : Y * X = 1 - constProj := by
    rw [Matrix.mul_add, hYP] at h1; rw [← h1]; abel
  refine ⟨by rw [offConstInv, ← hY]; abel, ?_, ?_, ?_, ?_, ?_⟩
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYP, cc_PP, sub_self]
  · rw [offConstInv, ← hY, Matrix.mul_sub, hPY, cc_PP, sub_self]
  · rw [offConstInv, ← hY, Matrix.mul_sub, hXY, hXP, sub_zero, offConst]
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYX, hPX, sub_zero, offConst]
  · unfold offConstInv
    rw [transpose_sub, transpose_nonsing_inv, transpose_add, hX, cc_PT]

/-- `offConstInv X = Y` once `(X + Π)(Y + Π) = I`. -/
private theorem cc_offInv_eq {X Y : Matrix (Site l) (Site l) ℝ}
    (h : (X + constProj) * (Y + constProj) = 1) : offConstInv X = Y := by
  rw [offConstInv, Matrix.inv_eq_right_inv h, add_sub_cancel_right]

/-- `offConstInv (tX) = t⁻¹ offConstInv X` for `t ≠ 0`. -/
private theorem cc_offInv_smul {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) {t : ℝ} (ht : t ≠ 0) :
    offConstInv (t • X) = t⁻¹ • offConstInv X ∧ IsUnit (t • X + constProj).det := by
  obtain ⟨-, hKP, hPK, hXK, -, -⟩ := cc_K hX hXP hdet
  have hPX := cc_PX hX hXP
  have h : (t • X + constProj) * (t⁻¹ • offConstInv X + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, hXK, hXP, hPK, cc_PP, smul_smul, mul_inv_cancel₀ ht,
      one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst, sub_add_cancel]
  exact ⟨cc_offInv_eq h, Matrix.isUnit_det_of_right_inverse h⟩

/-- `offConstInv` is an involution on symmetric matrices killing constants with `X + Π`
invertible. -/
private theorem cc_offInv_offInv {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) :
    offConstInv (offConstInv X) = X ∧ IsUnit (offConstInv X + constProj).det := by
  obtain ⟨-, hKP, hPK, -, hKX, -⟩ := cc_K hX hXP hdet
  have hPX := cc_PX hX hXP
  have h : (offConstInv X + constProj) * (X + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hKX, hKP, hPX, cc_PP, add_zero, zero_add,
      offConst, sub_add_cancel]
  exact ⟨cc_offInv_eq h, Matrix.isUnit_det_of_right_inverse h⟩

/-- `u·(Mv) = v·(Mu)` for symmetric `M`. -/
private theorem cc_dot_symm {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (u v : Site l → ℝ) :
    v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- `f·(SᵀMS f) = (Sf)·(M(Sf))`. -/
private theorem cc_dot_conj (S M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((Sᵀ * M * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (M *ᵥ (S *ᵥ f)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The form of `Π₀`: `f·Π₀f = (Π₀f)·(Π₀f)`. -/
private theorem cc_off_form (f : Site l → ℝ) :
    f ⬝ᵥ (offConst *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (offConst *ᵥ f) := by
  have h := cc_dot_conj offConst 1 f
  rw [cc_offT, Matrix.mul_one, cc_offoff, Matrix.one_mulVec] at h
  exact h

private theorem cc_dot_self_nonneg (v : Site l → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem cc_off_nonneg : LoewnerLe 0 (offConst : Matrix (Site l) (Site l) ℝ) := by
  intro f
  rw [Matrix.zero_mulVec, dotProduct_zero, cc_off_form]
  exact cc_dot_self_nonneg _

private theorem cc_off_le_one : LoewnerLe (offConst : Matrix (Site l) (Site l) ℝ) 1 := by
  intro f
  have h := cc_off_form f
  have h2 : f ⬝ᵥ (1 *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (offConst *ᵥ f) +
      (constProj *ᵥ f) ⬝ᵥ (constProj *ᵥ f) := by
    have e : (1 : Matrix (Site l) (Site l) ℝ) = offConst + constProj := by
      rw [offConst, sub_add_cancel]
    have hc := cc_dot_conj constProj 1 f
    rw [cc_PT, Matrix.mul_one, cc_PP, Matrix.one_mulVec] at hc
    rw [e, add_mulVec, dotProduct_add, ← h, ← hc]
  rw [h2, ← h]
  linarith [cc_dot_self_nonneg (constProj *ᵥ f)]

private theorem cc_le_trans {A B C : Matrix (Site l) (Site l) ℝ} (h1 : LoewnerLe A B)
    (h2 : LoewnerLe B C) : LoewnerLe A C := fun f => (h1 f).trans (h2 f)

/-- The form of `tA`. -/
private theorem cc_form_smul (t : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((t • A) *ᵥ f) = t * (f ⬝ᵥ (A *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The form of `A + B`. -/
private theorem cc_form_add (A B : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A + B) *ᵥ f) = f ⬝ᵥ (A *ᵥ f) + f ⬝ᵥ (B *ᵥ f) := by
  rw [add_mulVec, dotProduct_add]

/-- The form of `A − B`. -/
private theorem cc_form_sub (A B : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A - B) *ᵥ f) = f ⬝ᵥ (A *ᵥ f) - f ⬝ᵥ (B *ᵥ f) := by
  rw [sub_mulVec, dotProduct_sub]

/-- Scaling a nonnegative form. -/
private theorem cc_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [cc_form_smul, cc_form_smul]
  exact mul_le_mul_of_nonneg_right hst h

/-! ### The Ward identities and the Laplacian at a positive root -/

/-- The Ward identities (5.11) at a positive root of a real symmetric `H` with no gap: `c > 0`,
`C` symmetric and `∑_b|C_ab|² = 𝔪c_a`. -/
private theorem cc_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e := congrFun (congrFun hskew' a) a
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul,
      Matrix.mul_apply] at e
    have e2 : ∑ b, d.C a b * d.Cᴴ b a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    rw [e2] at e
    generalize (∑ b, ‖d.C a b‖ ^ 2) = r at e ⊢
    have e3 := congrArg Complex.im e
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im] at e3
    simp [Complex.mul_im] at e3
    rw [← hdiag a]
    linarith
  exact ⟨hmass, hsym, hrow⟩

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem cc_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a positive root `ν` of (4.2), the data of §13 are those of a positive root of `YH`,
`YE`. -/
private theorem cc_root {E γ Y : ℝ} (hY : 0 < Y) {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    ((Y : ℂ) • respHam q.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam q.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
        (clData E γ Y q ν).ν ∧
      (clData E γ Y q ν).G = (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E)
        (clData E γ Y q ν).β (clData E γ Y q ν).ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hr
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν = (Y : ℂ) • fieldPencil (respHam q.1) E (remVar γ q.2) ν :=
    cc_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) (clData E γ Y q ν).β
      (clData E γ Y q ν).ν)⁻¹ = (clData E γ Y q ν).G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real q.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam q.1) E (remVar γ q.2)
      ν)⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- At a positive root of (4.2), `𝓛` of the data of §13 is symmetric and kills constants, and
`c > 0` ((5.11)). -/
private theorem cc_lap {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    (∀ a, 0 < (clData E γ Y q ν).mass a) ∧ (clData E γ Y q ν).Lapᵀ = (clData E γ Y q ν).Lap ∧
      (clData E γ Y q ν).Lap * constProj = 0 := by
  obtain ⟨hH, hHr, hroot, hG⟩ := cc_root hY hr
  set d := clData E γ Y q ν with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ q.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hmass, hsym, hrow⟩ := cc_ward hH hHr d hm hβ hroot hG
  refine ⟨hmass, ?_, ?_⟩
  · rw [RespData.Lap, transpose_sub, diagonal_transpose]
    congr 1
    ext a b
    simp only [transpose_apply, of_apply, RespData.T0, hsym]
  · have hrow' : ∀ a, ∑ c, d.T0 a c = d.mass a := fun a => by
      simp only [RespData.T0, ← Finset.sum_div, hrow a]
      field_simp
    ext a b
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, RespData.Lap,
      Matrix.sub_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow', sub_self, zero_mul]


/-! ### Sums, scalings and entries of operator bounds -/

private theorem cc_op_zero : OpNormLe (0 : Matrix (Site l) (Site l) ℂ) 0 := by
  intro x
  simp

private theorem cc_op_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (s + t) := by
  refine cc_op_of_sqrt (add_nonneg hs ht) fun x => ?_
  simp only [add_mulVec, Pi.add_apply]
  calc _ ≤ Real.sqrt (∑ a, ‖(A *ᵥ x) a‖ ^ 2) + Real.sqrt (∑ a, ‖(B *ᵥ x) a‖ ^ 2) :=
        cc_l2_add _ _
    _ ≤ s * Real.sqrt (∑ a, ‖x a‖ ^ 2) + t * Real.sqrt (∑ a, ‖x a‖ ^ 2) :=
        add_le_add (cc_op_sqrt hs hA x) (cc_op_sqrt ht hB x)
    _ = _ := by ring

private theorem cc_op_smul {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (c : ℂ)
    (hA : OpNormLe A t) : OpNormLe (c • A) (‖c‖ * t) := by
  intro x
  rw [smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  calc ‖c‖ ^ 2 * ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ‖c‖ ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hA x) (sq_nonneg _)
    _ = _ := by ring

private theorem cc_op_neg {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hA : OpNormLe A t) :
    OpNormLe (-A) t := by
  intro x
  simpa [neg_mulVec] using hA x

private theorem cc_op_sub {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A - B) (s + t) := by
  rw [sub_eq_add_neg]
  exact cc_op_add hs ht hA (cc_op_neg hB)

private theorem cc_op_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (hA : ∀ i ∈ s, OpNormLe (A i) (t i)) :
    OpNormLe (∑ i ∈ s, A i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cc_op_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact cc_op_add (ht i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg fun j hj => ht j (Finset.mem_insert_of_mem hj))
      (hA i (Finset.mem_insert_self i s))
      (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
        fun j hj => hA j (Finset.mem_insert_of_mem hj))

/-- Entrywise bounds give a Hilbert operator bound with the factor `|Site l| = l²`. -/
private theorem cc_op_entry {M : Matrix (Site l) (Site l) ℂ} {η : ℝ}
    (h : ∀ a b, ‖M a b‖ ≤ η) : OpNormLe M ((l : ℝ) ^ 2 * η) := by
  intro x
  have hcard : ∑ _b : Site l, (1 : ℝ) = (l : ℝ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, cc_card]
  have hrow : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ((l : ℝ) ^ 2 * η ^ 2) * ∑ b, ‖x b‖ ^ 2 := by
    intro a
    have h1 : ‖(M *ᵥ x) a‖ ≤ ∑ b, ‖M a b‖ * ‖x b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => ‖M a b‖) (fun b => ‖x b‖)
    have h3 : ∑ b, ‖M a b‖ ^ 2 ≤ (l : ℝ) ^ 2 * η ^ 2 := by
      calc ∑ b, ‖M a b‖ ^ 2 ≤ ∑ _b : Site l, η ^ 2 :=
            Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h a b) 2
        _ = (∑ _b : Site l, (1 : ℝ)) * η ^ 2 := by rw [Finset.sum_mul, one_mul]
        _ = _ := by rw [hcard]
    calc ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ b, ‖M a b‖ * ‖x b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (Real.sqrt (∑ b, ‖M a b‖ ^ 2) * Real.sqrt (∑ b, ‖x b‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 2
      _ = (∑ b, ‖M a b‖ ^ 2) * ∑ b, ‖x b‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ _a : Site l, ((l : ℝ) ^ 2 * η ^ 2) * ∑ b, ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = (∑ _a : Site l, (1 : ℝ)) * (((l : ℝ) ^ 2 * η ^ 2) * ∑ b, ‖x b‖ ^ 2) := by
        rw [Finset.sum_mul, one_mul]
    _ = _ := by rw [hcard]; ring

/-- The entries of `M` are at most a Hilbert operator bound. -/
private theorem cc_entry_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (a b : Site l) : ‖M a b‖ ≤ t := by
  have h1 := h (Pi.single b 1)
  have e1 : ∑ c, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) c‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Pi.single_apply, hc]) (by simp)]
    simp
  have e2 : ‖(M *ᵥ Pi.single b (1 : ℂ)) a‖ ^ 2 ≤ ∑ c, ‖(M *ᵥ Pi.single b (1 : ℂ)) c‖ ^ 2 :=
    Finset.single_le_sum (f := fun c => ‖(M *ᵥ Pi.single b (1 : ℂ)) c‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  rw [e1, mul_one] at h1
  have e3 : (M *ᵥ Pi.single b (1 : ℂ)) a = M a b := by simp [mulVec_single]
  rw [e3] at e2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by norm_num)).mp (e2.trans h1)

private theorem cc_opNorm_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) : opNorm M ≤ t :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨ht, h⟩

/-- Cauchy–Schwarz for the counting pairing. -/
private theorem cc_dot_cs (x y : Site l → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  calc ‖star x ⬝ᵥ y‖ ≤ ∑ a, ‖x a‖ * ‖y a‖ := by
        simp only [dotProduct, Pi.star_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A form bounded by an operator bound. -/
private theorem cc_form_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) : ‖star x ⬝ᵥ (M *ᵥ x)‖ ≤ t * ∑ a, ‖x a‖ ^ 2 := by
  have h0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) := cc_dot_cs _ _
    _ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * (t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (cc_op_sqrt ht h x) (Real.sqrt_nonneg _)
    _ = t * (Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖x a‖ ^ 2)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt h0]

private theorem cc_star_dot_self (v : Site l → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- A bracket bound from an operator bound of `v ∑_y B_y*B_y`, `v ≥ 0`. -/
private theorem cc_bracket {ι : Type*} [Fintype ι] (B : ι → Matrix (Site l) (Site l) ℂ) {v t : ℝ}
    (hv : 0 ≤ v) (ht : 0 ≤ t) (h : OpNormLe ((v : ℂ) • ∑ y, (B y)ᴴ * B y) t)
    (w : Site l → ℂ) : v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  have e : star w ⬝ᵥ (((v : ℂ) • ∑ y, (B y)ᴴ * B y) *ᵥ w) =
      ((v * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum]
    have : ∀ y, star w ⬝ᵥ (((B y)ᴴ * B y) *ᵥ w) = ((∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) :=
      fun y => by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, cc_star_dot_self]
    simp only [this, smul_eq_mul]
    push_cast
    ring
  have h2 := cc_form_op ht h w
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

/-! ### Symmetry of the data of §13 -/

/-- `G` of the data of §13 is symmetric at every state. -/
private theorem cc_G_symm (E γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (a b : Site l) :
    (clData E γ Y q ν).G b a = (clData E γ Y q ν).G a b := by
  simp only [clData, Matrix.smul_apply]
  congr 1
  by_cases h : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) ν).det
  · exact root_resolvent_symm (gen_herm q.1) (gen_real q.1) h a b
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ h]

/-- `𝓛` of the data of §13 is symmetric at every state. -/
private theorem cc_lapT (E γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E γ Y q ν).Lapᵀ = (clData E γ Y q ν).Lap := by
  have hC : ∀ a b, (clData E γ Y q ν).C b a = (clData E γ Y q ν).C a b := fun a b => by
    simp only [RespData.C, of_apply, cc_G_symm E γ Y q ν a b]
    ring
  rw [RespData.Lap, transpose_sub, diagonal_transpose]
  congr 1
  ext a b
  simp only [transpose_apply, of_apply, RespData.T0, hC]

private theorem cc_offInvT {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) :
    (offConstInv X)ᵀ = offConstInv X := by
  unfold offConstInv
  rw [transpose_sub, transpose_nonsing_inv, transpose_add, hX, cc_PT]

/-- The free root is a positive root of (4.2) at the state `(0, 0)`. -/
private theorem cc_root0 (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    IsPositiveRoot (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) := by
  obtain ⟨hz, hroot⟩ := hm
  set z : ℂ := E + γ * m with hzdef
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hzdef]
      ring
    · simp [h]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z hz.ne'
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv hK
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [hpen]
    exact Matrix.isUnit_det_of_right_inverse hK
  · rw [hinv, freeKernel_diag]
    exact hroot
  · have h1 : z.im = γ * m.im := by simp [hzdef]
    rw [h1] at hz
    exact pos_of_mul_pos_right hz hγ.le

/-! ### Discrete Duhamel, Abel summation and Gronwall for the matrix `Q` -/

/-- Discrete Duhamel for a matrix sequence with `D₀ = 0`. -/
private theorem cc_duhamelM (Δ : ℕ → ℝ) (D : ℕ → Matrix (Site l) (Site l) ℂ) (hD0 : D 0 = 0)
    (m : ℕ) :
    D m = ∑ k ∈ Finset.range m, ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) •
      (D (k + 1) - ((1 - Δ k : ℝ) : ℂ) • D k) := by
  ext a b
  have h := (grid_duhamel).1 ℂ Δ (fun k => D k a b)
    (fun k => D (k + 1) a b - ((1 - Δ k : ℝ) : ℂ) * D k a b)
    (fun k => by rw [Complex.real_smul]; ring) m
  rw [hD0] at h
  simp only [Matrix.zero_apply, smul_zero, zero_add] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]

/-- The damping weights `π_k = ∏_{k<i<m}(1 − Δ_i)` lie in `[0, 1]` and increase in `k`. -/
private theorem cc_pi_facts {Δ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ 1) (m : ℕ) :
    (∀ k, 0 ≤ ∏ i ∈ Finset.Ioo k m, (1 - Δ i)) ∧ (∀ k, ∏ i ∈ Finset.Ioo k m, (1 - Δ i) ≤ 1) ∧
      Monotone fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i) := by
  have hf0 : ∀ i, 0 ≤ 1 - Δ i := fun i => by linarith [h1 i]
  have hf1 : ∀ i, 1 - Δ i ≤ 1 := fun i => by linarith [h0 i]
  refine ⟨fun k => Finset.prod_nonneg fun i _ => hf0 i,
    fun k => Finset.prod_le_one₀ (fun i _ => hf0 i) fun i _ => hf1 i, ?_⟩
  intro k k' hkk'
  have hsub : Finset.Ioo k' m ⊆ Finset.Ioo k m := Finset.Ioo_subset_Ioo_left hkk'
  show ∏ i ∈ Finset.Ioo k m, (1 - Δ i) ≤ ∏ i ∈ Finset.Ioo k' m, (1 - Δ i)
  rw [← Finset.prod_sdiff hsub]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => hf0 i)
    (Finset.prod_le_one₀ (fun i _ => hf0 i) fun i _ => hf1 i)

/-- `∑_{k<m} π_kΔ_k = 1 − ∏_{k<m}(1 − Δ_k) ≤ 1`. -/
private theorem cc_sum_pi {Δ : ℕ → ℝ} (h1 : ∀ k, Δ k ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, (∏ i ∈ Finset.Ioo k m, (1 - Δ i)) * Δ k ≤ 1 := by
  have h := (grid_duhamel).1 ℝ Δ (fun k => 1 - ∏ i ∈ Finset.range k, (1 - Δ i)) Δ
    (fun k => by rw [Finset.prod_range_succ]; simp only [smul_eq_mul]; ring) m
  simp only [Finset.range_zero, Finset.prod_empty, sub_self, smul_eq_mul, mul_zero,
    zero_add] at h
  have hp : 0 ≤ ∏ i ∈ Finset.range m, (1 - Δ i) :=
    Finset.prod_nonneg fun i _ => by linarith [h1 i]
  linarith

private theorem cc_Ioo_last (m : ℕ) (hm : 0 < m) : Finset.Ioo (m - 1) m = ∅ := by
  ext i
  simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and, not_lt]
  omega

/-- Abel summation of a damped matrix primitive in operator norm. -/
private theorem cc_abel_op {Δ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ 1)
    (N : ℕ → Matrix (Site l) (Site l) ℂ) (hN0 : N 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ)
    (hN : ∀ k ≤ m, OpNormLe (N k) lam) :
    OpNormLe (∑ k ∈ Finset.range m, ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) •
      (N (k + 1) - N k)) (2 * lam) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using cc_op_mono le_rfl (by linarith) cc_op_zero (l := l)
  obtain ⟨hπ0, -, hπm⟩ := cc_pi_facts h0 h1 m
  refine cc_op_of_sqrt (by linarith) fun x => ?_
  let N' : ℕ → EuclideanSpace ℂ (Site l) := fun k => WithLp.toLp 2 (N k *ᵥ x)
  have hN'0 : N' 0 = 0 := by simp [N', hN0]
  have hN'C : ∀ k ≤ m, ‖N' k‖ ≤ lam * Real.sqrt (∑ a, ‖x a‖ ^ 2) := fun k hk => by
    simpa [N', EuclideanSpace.norm_eq] using cc_op_sqrt hlam (hN k hk) x
  have hab := (grid_duhamel).2 (EuclideanSpace ℂ (Site l))
    (fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i)) N' m _ hm hN'0 hπ0 hπm hN'C
  simp only [cc_Ioo_last m hm, Finset.prod_empty, mul_one] at hab
  have e : ∑ k ∈ Finset.range m, (∏ i ∈ Finset.Ioo k m, (1 - Δ i)) • (N' (k + 1) - N' k) =
      WithLp.toLp 2 ((∑ k ∈ Finset.range m, ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) •
        (N (k + 1) - N k)) *ᵥ x) := by
    rw [sum_mulVec, WithLp.toLp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [N', smul_mulVec, sub_mulVec, WithLp.toLp_smul, WithLp.toLp_sub, Complex.coe_smul]
  rw [e] at hab
  simpa [EuclideanSpace.norm_eq, mul_assoc] using hab

/-- Abel summation of a damped scalar primitive. -/
private theorem cc_abel_C {Δ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ Δ k) (h1 : ∀ k, Δ k ≤ 1)
    (S : ℕ → ℂ) (hS0 : S 0 = 0) {C : ℝ} (m : ℕ) (hS : ∀ k ≤ m, ‖S k‖ ≤ C) :
    ‖∑ k ∈ Finset.range m, ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) * (S (k + 1) - S k)‖ ≤
      2 * C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := (norm_nonneg _).trans (hS 0 le_rfl)
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    linarith
  obtain ⟨hπ0, -, hπm⟩ := cc_pi_facts h0 h1 m
  have hab := (grid_duhamel).2 ℂ (fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i)) S m C hm hS0 hπ0
    hπm hS
  simp only [cc_Ioo_last m hm, Finset.prod_empty, mul_one, Complex.real_smul] at hab
  exact hab

/-- The Gronwall profile `Ψ_m = (8/7)a∏_{i<m}(1 + (8/7)b_i)` solves
`(7/8)Ψ_m = a + ∑_{k<m} b_kΨ_k`. -/
private theorem cc_gron_id (a : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    7 / 8 * (8 / 7 * a * ∏ i ∈ Finset.range m, (1 + 8 / 7 * b i)) =
      a + ∑ k ∈ Finset.range m, b k * (8 / 7 * a * ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i)) := by
  induction m with
  | zero => simp only [Finset.prod_range_zero, Finset.sum_range_zero, mul_one, add_zero]; ring
  | succ m ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ← add_assoc, ← ih]; ring

private theorem cc_gron_mono {a : ℝ} (ha : 0 ≤ a) {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) :
    Monotone fun k => 8 / 7 * a * ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hp : 0 ≤ ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) :=
    Finset.prod_nonneg fun i _ => by linarith [hb i]
  simp only [Finset.prod_range_succ]
  have := hb k
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) ha) hp]

/-- One step of the Riccati subtraction for `D = Q − Q̄` (§13.2, after (13.14)
[cl:primitive]): from the damped recursion
`D_{k+1} = (1 − Δ_k)D_k + Δ_k((D_k + Q̄_k)D_k + D_kQ̄_k) + (N_{k+1} − N_k) + R_k`, the damped
martingale and error bounds `2λ`, `ε`, `‖Q̄_k‖ ≤ q_k` and the Gronwall profile at the earlier
nodes, the profile holds at node `m`. -/
private theorem cc_Qstep {D Qb N Er : ℕ → Matrix (Site l) (Site l) ℂ} {Δ q : ℕ → ℝ} {m : ℕ}
    {lam ε : ℝ} (hΔ0 : ∀ k, 0 ≤ Δ k) (hΔ1 : ∀ k, Δ k ≤ 1) (hq : ∀ k, 0 ≤ q k) (hlam : 0 ≤ lam)
    (hε : 0 ≤ ε) (hD0 : D 0 = 0)
    (hrec : ∀ k < m, D (k + 1) = ((1 - Δ k : ℝ) : ℂ) • D k +
      ((Δ k : ℝ) : ℂ) • ((D k + Qb k) * D k + D k * Qb k) + (N (k + 1) - N k) + Er k)
    (hQb : ∀ k < m, OpNormLe (Qb k) (q k))
    (hN : OpNormLe (∑ k ∈ Finset.range m,
      ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) • (N (k + 1) - N k)) (2 * lam))
    (hEr : OpNormLe (∑ k ∈ Finset.range m,
      ((∏ i ∈ Finset.Ioo k m, (1 - Δ i) : ℝ) : ℂ) • Er k) ε)
    (hIH : ∀ k < m, OpNormLe (D k)
      (8 / 7 * (2 * lam + ε) * ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * Δ i * q i))))
    (hsmall : 8 / 7 * (2 * lam + ε) * ∏ i ∈ Finset.range m, (1 + 8 / 7 * (2 * Δ i * q i)) ≤
      1 / 8) :
    OpNormLe (D m) (8 / 7 * (2 * lam + ε) * ∏ i ∈ Finset.range m, (1 + 8 / 7 * (2 * Δ i * q i))) :=
    by
  set a : ℝ := 2 * lam + ε with ha
  have ha0 : 0 ≤ a := by positivity
  set b : ℕ → ℝ := fun i => 2 * Δ i * q i with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => by have := hΔ0 i; have := hq i; simp only [hb]; positivity
  set Ψ : ℕ → ℝ := fun k => 8 / 7 * a * ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) with hΨ
  have hIH' : ∀ k < m, OpNormLe (D k) (Ψ k) := fun k hk => hIH k hk
  have hΨm : Ψ m ≤ 1 / 8 := hsmall
  have hΨmono : Monotone Ψ := cc_gron_mono ha0 hb0
  have hΨ0 : ∀ k, 0 ≤ Ψ k := fun k => by
    have : 0 ≤ ∏ i ∈ Finset.range k, (1 + 8 / 7 * b i) :=
      Finset.prod_nonneg fun i _ => by linarith [hb0 i]
    simp only [hΨ]
    positivity
  have hid : 7 / 8 * Ψ m = a + ∑ k ∈ Finset.range m, b k * Ψ k := cc_gron_id a b m
  set π : ℕ → ℝ := fun k => ∏ i ∈ Finset.Ioo k m, (1 - Δ i) with hπ
  obtain ⟨hπ0, hπ1, -⟩ := cc_pi_facts hΔ0 hΔ1 m
  have hpi : ∑ k ∈ Finset.range m, π k * Δ k ≤ 1 := cc_sum_pi hΔ1 m
  set G : ℕ → Matrix (Site l) (Site l) ℂ := fun k => (D k + Qb k) * D k + D k * Qb k with hG
  have hDm : D m = ∑ k ∈ Finset.range m, ((π k : ℝ) : ℂ) •
      (D (k + 1) - ((1 - Δ k : ℝ) : ℂ) • D k) := cc_duhamelM Δ D hD0 m
  have hF : ∀ k ∈ Finset.range m, ((π k : ℝ) : ℂ) • (D (k + 1) - ((1 - Δ k : ℝ) : ℂ) • D k) =
      ((π k * Δ k : ℝ) : ℂ) • G k + (((π k : ℝ) : ℂ) • (N (k + 1) - N k) +
        ((π k : ℝ) : ℂ) • Er k) := by
    intro k hk
    rw [hrec k (Finset.mem_range.1 hk)]
    simp only [hG, Complex.ofReal_mul, ← smul_smul, ← smul_add]
    congr 1
    abel
  rw [Finset.sum_congr rfl hF, Finset.sum_add_distrib, Finset.sum_add_distrib] at hDm
  have hc0 : ∀ k, 0 ≤ π k * Δ k * ((Ψ k + q k) * Ψ k + Ψ k * q k) := fun k => by
    have := hΨ0 k; have := hq k; have := hπ0 k; have := hΔ0 k; positivity
  have hGb : ∀ k ∈ Finset.range m, OpNormLe (((π k * Δ k : ℝ) : ℂ) • G k)
      (π k * Δ k * ((Ψ k + q k) * Ψ k + Ψ k * q k)) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have h1 := cc_op_add (hΨ0 k) (hq k) (hIH' k hk') (hQb k hk')
    have h2 := cc_op_add (mul_nonneg (add_nonneg (hΨ0 k) (hq k)) (hΨ0 k))
      (mul_nonneg (hΨ0 k) (hq k)) (cc_op_mul (add_nonneg (hΨ0 k) (hq k)) (hΨ0 k) h1 (hIH' k hk'))
      (cc_op_mul (hΨ0 k) (hq k) (hIH' k hk') (hQb k hk'))
    have h3 := cc_op_smul ((π k * Δ k : ℝ) : ℂ) h2
    have e : ‖((π k * Δ k : ℝ) : ℂ)‖ = π k * Δ k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hπ0 k) (hΔ0 k))]
    rw [e] at h3
    exact h3
  have hsum := cc_op_sum _ _ _ (fun k _ => hc0 k) hGb
  have htot := cc_op_add (Finset.sum_nonneg fun k _ => hc0 k)
    (by positivity : (0 : ℝ) ≤ 2 * lam + ε) hsum (cc_op_add (by positivity) hε hN hEr)
  rw [← hDm] at htot
  refine cc_op_mono (add_nonneg (Finset.sum_nonneg fun k _ => hc0 k) (by positivity)) ?_ htot
  -- the numerical closing of the Gronwall step
  have hterm : ∀ k ∈ Finset.range m, π k * Δ k * ((Ψ k + q k) * Ψ k + Ψ k * q k) ≤
      1 / 8 * Ψ m * (π k * Δ k) + b k * Ψ k := by
    intro k hk
    have hkm : Ψ k ≤ Ψ m := hΨmono (Finset.mem_range.1 hk).le
    have hπΔ : 0 ≤ π k * Δ k := mul_nonneg (hπ0 k) (hΔ0 k)
    have e1 : π k * Δ k * (Ψ k * Ψ k) ≤ π k * Δ k * (1 / 8 * Ψ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hkm.trans hΨm) hkm (hΨ0 k) (by norm_num)) hπΔ
    have e2 : π k * (Δ k * (2 * q k * Ψ k)) ≤ 1 * (Δ k * (2 * q k * Ψ k)) :=
      mul_le_mul_of_nonneg_right (hπ1 k)
        (by have := hq k; have := hΨ0 k; have := hΔ0 k; positivity)
    have e3 : b k = 2 * Δ k * q k := rfl
    rw [e3]
    nlinarith
  have hsum2 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum2
  have h18 : 1 / 8 * Ψ m * ∑ k ∈ Finset.range m, π k * Δ k ≤ 1 / 8 * Ψ m := by
    have := hΨ0 m
    nlinarith
  show (∑ i ∈ Finset.range m, π i * Δ i * ((Ψ i + q i) * Ψ i + Ψ i * q i)) + (2 * lam + ε) ≤
    Ψ m
  rw [← ha]
  linarith

/-! ### Forms, real parts and the reference flow -/

/-- `offConstInv A ≽ 0` for symmetric `A ≽ 0` killing constants and invertible on the range
of `Π₀`. -/
private theorem cc_offInv_nonneg {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hA0 : LoewnerLe 0 A) (hAP : A * constProj = 0) (hdet : IsUnit (A + constProj).det) :
    LoewnerLe 0 (offConstInv A) := by
  obtain ⟨-, hKP, -, hAK, -, -⟩ := cc_K hA hAP hdet
  have hKT : (offConstInv A)ᵀ = offConstInv A := cc_offInvT hA
  intro f
  have e : offConstInv A * A * offConstInv A = offConstInv A := by
    rw [Matrix.mul_assoc, hAK, offConst, Matrix.mul_sub, Matrix.mul_one, hKP, sub_zero]
  have h := cc_dot_conj (offConstInv A) A f
  rw [hKT, e] at h
  rw [h]
  have := hA0 (offConstInv A *ᵥ f)
  simpa using this

/-- An operator bound from the bound on unit vectors. -/
private theorem cc_op_of_unit {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 → Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) ≤ t) :
    OpNormLe M t := by
  refine cc_op_of_sqrt ht fun x => ?_
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ a, ‖x a‖ ^ 2)) with h0 | h0
  · have hx : x = 0 := cc_l2_eq_zero h0.symm.le
    subst hx
    simp
  · set n := Real.sqrt (∑ a, ‖x a‖ ^ 2) with hn
    have hn0 : n ≠ 0 := h0.ne'
    have hs : ∑ a, ‖x a‖ ^ 2 = n ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg
        _)).symm
    set w : Site l → ℂ := ((n⁻¹ : ℝ) : ℂ) • x with hw
    have hwn : ∑ p, ‖w p‖ ^ 2 = 1 := by
      simp only [hw, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, mul_pow, ← Finset.mul_sum, hs, abs_of_pos h0]
      field_simp [hn0]
    have h1 := h w hwn
    have e : M *ᵥ x = ((n : ℝ) : ℂ) • (M *ᵥ w) := by
      rw [hw, mulVec_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn0,
        Complex.ofReal_one, one_smul]
    rw [e]
    have hn0' : 0 < n := h0
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hn0', mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn0'.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hn0'.le

/-- The real part of a complex quadratic chaos term at a real vector. -/
private theorem cc_re_quad (H : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).re =
      w ⬝ᵥ (H.map Complex.re *ᵥ w) - (H.map Complex.re).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_re,
    Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_mul_ofReal]

/-- The imaginary part of a complex quadratic chaos term at a real vector. -/
private theorem cc_im_quad (H : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).im =
      w ⬝ᵥ (H.map Complex.im *ᵥ w) - (H.map Complex.im).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_im,
    Complex.im_sum, Complex.im_ofReal_mul, Finset.mul_sum, Complex.im_mul_ofReal]

/-- A complex number is bounded by its real and imaginary parts. -/
private theorem cc_norm_le_re_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  exact h

/-- A complex operator bound of a real matrix bounds its real form. -/
private theorem cc_form_of_op {M : Matrix (Site l) (Site l) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe (M.map fun r => (r : ℂ)) t) (f : Site l → ℝ) :
    |f ⬝ᵥ (M *ᵥ f)| ≤ t * (f ⬝ᵥ f) := by
  have h1 := cc_form_op ht h (fun a => (f a : ℂ))
  have e1 : star (fun a => (f a : ℂ)) ⬝ᵥ ((M.map fun r => (r : ℂ)) *ᵥ fun a => (f a : ℂ)) =
      ((f ⬝ᵥ (M *ᵥ f) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have e2 : ∑ a, ‖(f a : ℂ)‖ ^ 2 = f ⬝ᵥ f := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, dotProduct]
    exact Finset.sum_congr rfl fun a _ => sq a |>.trans rfl |> fun _ => by ring
  rw [e1, Complex.norm_real, Real.norm_eq_abs, e2] at h1
  exact h1

/-- The weighted bracket of real symmetric matrices at a complex vector, from a form bound. -/
private theorem cc_bracket_real {ι : Type*} [Fintype ι] (B : ι → Matrix (Site l) (Site l) ℝ)
    (hB : ∀ y, (B y)ᵀ = B y) {v c : ℝ}
    (h : ∀ f : Site l → ℝ, v * ∑ y, f ⬝ᵥ ((B y * B y) *ᵥ f) ≤ c * (f ⬝ᵥ f)) (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖((B y).map (fun r => (r : ℂ)) *ᵥ w) p‖ ^ 2 ≤ c * ∑ p, ‖w p‖ ^ 2 := by
  set u : Site l → ℝ := fun p => (w p).re
  set v' : Site l → ℝ := fun p => (w p).im
  have hsq : ∀ (M : Matrix (Site l) (Site l) ℝ), Mᵀ = M → ∀ f : Site l → ℝ,
      f ⬝ᵥ ((M * M) *ᵥ f) = ∑ p, (M *ᵥ f) p ^ 2 := by
    intro M hM f
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hM]
    simp only [dotProduct, sq]
  have hent : ∀ (M : Matrix (Site l) (Site l) ℝ) p,
      ‖((M.map fun r => (r : ℂ)) *ᵥ w) p‖ ^ 2 = (M *ᵥ u) p ^ 2 + (M *ᵥ v') p ^ 2 := by
    intro M p
    have e : ((M.map fun r => (r : ℂ)) *ᵥ w) p = ⟨(M *ᵥ u) p, (M *ᵥ v') p⟩ := by
      apply Complex.ext <;>
      simp [mulVec, dotProduct, Complex.re_sum, Complex.im_sum, u, v']
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  have hw : ∑ p, ‖w p‖ ^ 2 = u ⬝ᵥ u + v' ⬝ᵥ v' := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have e : ∑ y, ∑ p, ‖((B y).map (fun r => (r : ℂ)) *ᵥ w) p‖ ^ 2 =
      (∑ y, u ⬝ᵥ ((B y * B y) *ᵥ u)) + ∑ y, v' ⬝ᵥ ((B y * B y) *ᵥ v') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hsq _ (hB y), hsq _ (hB y), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hent _ p
  rw [e, hw, mul_add, mul_add]
  exact add_le_add (h u) (h v')

/-- The diagonal case of the second bracket: `‖B*w‖ = ‖Bw‖` for diagonal `B`. -/
private theorem cc_diag_bracket {B : Matrix (Site l) (Site l) ℂ} (hB : ∀ a b, a ≠ b → B a b = 0)
    (w : Site l → ℂ) : ∑ p, ‖(Bᴴ *ᵥ w) p‖ ^ 2 = ∑ p, ‖(B *ᵥ w) p‖ ^ 2 := by
  have h1 : ∀ p, (B *ᵥ w) p = B p p * w p := fun p => by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single p (fun b _ hb => by rw [hB p b (Ne.symm hb), zero_mul]) (by simp)]
  have h2 : ∀ p, (Bᴴ *ᵥ w) p = star (B p p) * w p := fun p => by
    simp only [mulVec, dotProduct, conjTranspose_apply]
    rw [Finset.sum_eq_single p (fun b _ hb => by rw [hB b p hb, star_zero, zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h1, h2, norm_mul, norm_mul, norm_star]

omit [NeZero l] in
/-- `∑_{j<n} 1_{j<K} f_j = ∑_{j<K} f_j` for `K ≤ n`. -/
private theorem cc_sum_ite (f : ℕ → ℝ) {K n : ℕ} (hK : K ≤ n) :
    ∑ j ∈ Finset.range n, (if j < K then f j else 0) = ∑ j ∈ Finset.range K, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- `ε = J₀/K ≥ 0` for the data of §13 at any state and field, `γ, Y > 0`. -/
private theorem cc_eps_nonneg {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : 0 ≤ (clData E γ Y p ν).J 0 / (clData E γ Y p ν).m := by
  have hm : 0 < (clData E γ Y p ν).m := by simp only [clData]; positivity
  refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm.le
  have hβ : 0 ≤ (clData E γ Y p ν).β := by simp only [clData, remVar]; positivity
  have hmass : 0 ≤ (clData E γ Y p ν).mass b := by
    simp only [RespData.mass, RespData.h]
    exact mul_nonneg (div_nonneg hβ hm.le) (sq_nonneg _)
  simp only [mul_zero, pow_zero, mul_one]
  exact mul_nonneg hmass (sq_nonneg _)

/-- `U_s` is monotone in `s` in the quadratic form, for `c₀ > 0`. -/
private theorem cc_refU_mono (L₀ : Matrix (Site l) (Site l) ℝ) {c₀ : ℝ} (hc : 0 < c₀) {s r : ℝ}
    (hsr : s ≤ r) (f : Site l → ℝ) :
    f ⬝ᵥ (refU L₀ c₀ s *ᵥ f) ≤ f ⬝ᵥ (refU L₀ c₀ r *ᵥ f) := by
  simp only [refU, cc_form_add, cc_form_smul]
  have h0 : 0 ≤ f ⬝ᵥ (offConst *ᵥ f) := by
    have := cc_off_nonneg (l := l) f
    simpa using this
  have : c₀⁻¹ * (Real.exp s - 1) ≤ c₀⁻¹ * (Real.exp r - 1) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.2 hsr]) (inv_nonneg.2 hc.le)
  nlinarith

/-- `U_s = U_0 + c₀⁻¹(e^s − 1)Π₀`, in the form. -/
private theorem cc_refU_form (L₀ : Matrix (Site l) (Site l) ℝ) (c₀ s : ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ (refU L₀ c₀ s *ᵥ f) =
      f ⬝ᵥ (refU L₀ c₀ 0 *ᵥ f) + c₀⁻¹ * (Real.exp s - 1) * (f ⬝ᵥ (offConst *ᵥ f)) := by
  simp only [refU, cc_form_add, cc_form_smul, Real.exp_zero, sub_self, mul_zero, zero_mul,
    add_zero]

/-! ### Elementary inequalities -/

private theorem cc_exp_step {x s : ℝ} :
    x * Real.exp s ≤ Real.exp (s + x) - Real.exp s := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_add]
  have := Real.exp_pos s
  nlinarith

private theorem cc_exp_step2 {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (s + x) - Real.exp s - x * Real.exp s| ≤ x ^ 2 * Real.exp s := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have e : Real.exp (s + x) - Real.exp s - x * Real.exp s =
      Real.exp s * (Real.exp x - 1 - x) := by rw [Real.exp_add]; ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos s)]
  nlinarith [Real.exp_pos s]

private theorem cc_exp_neg_step {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * Real.exp (-s) ≤ 3 * (Real.exp (-s) - Real.exp (-(s + x))) := by
  have e : Real.exp (-(s + x)) = Real.exp (-s) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hes := Real.exp_pos (-s)
  have h1 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.add_one_le_exp x
    nlinarith [Real.exp_pos (-x)]
  have h3 : 0 ≤ 3 * (1 - Real.exp (-x)) - x := by nlinarith [Real.exp_pos (-x)]
  nlinarith [mul_nonneg hes.le h3]

/-- `∏(1 + a_i) ≤ exp(∑ a_i)` for `a_i ≥ 0`. -/
private theorem cc_prod_le_exp {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    ∏ i ∈ Finset.range m, (1 + a i) ≤ Real.exp (∑ i ∈ Finset.range m, a i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [ha i]) fun i _ => by
    have := Real.add_one_le_exp (a i)
    linarith

/-- The left-point discretization of the reference flow `Ẋ = −X + X²` of (13.12): for a
matrix flow with `‖X_u‖ ≤ q` for `u ≥ 0`, the error of one step `h ≥ 0` from `s ≥ 0` is at
most `V²(1 + 2q)(q + q²)h²`, `V = l²`. -/
private theorem cc_disc {f : ℝ → Matrix (Site l) (Site l) ℂ} {q s h : ℝ} (hq : 0 ≤ q)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hf : ∀ u, 0 ≤ u → OpNormLe (f u) q)
    (hd : ∀ u, 0 ≤ u → ∀ a b, HasDerivAt (fun r => f r a b) ((-f u + f u * f u) a b) u) :
    OpNormLe (f (s + h) - f s - ((h : ℝ) : ℂ) • (-f s + f s * f s))
      ((l : ℝ) ^ 2 * ((1 + 2 * q) * ((l : ℝ) ^ 2 * (q + q ^ 2)) * h * h)) := by
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hq2 : 0 ≤ q + q ^ 2 := by positivity
  have hder : ∀ u, 0 ≤ u → OpNormLe (-f u + f u * f u) (q + q ^ 2) := fun u hu => by
    have := cc_op_add hq (mul_nonneg hq hq) (cc_op_neg (hf u hu)) (cc_op_mul hq hq (hf u hu) (hf u
        hu))
    simpa [sq] using this
  -- the flow moves by at most `V(q + q²)(u − s)`
  have hmove : ∀ u ∈ Set.Icc s (s + h), OpNormLe (f u - f s) (V * ((q + q ^ 2) * (u - s))) := by
    intro u hu
    refine cc_op_entry fun a b => ?_
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => f r a b)
      (f' := fun r => (-f r + f r * f r) a b) (C := q + q ^ 2) (a := s) (b := s + h)
      (fun x hx => (hd x (hs.trans hx.1) a b).hasDerivWithinAt)
      (fun x hx => cc_entry_op hq2 (hder x (hs.trans hx.1)) a b) u hu
    simpa [Matrix.sub_apply] using hmvt
  have hdiff : ∀ u ∈ Set.Icc s (s + h), OpNormLe ((-f u + f u * f u) - (-f s + f s * f s))
      ((1 + 2 * q) * (V * (q + q ^ 2)) * h) := by
    intro u hu
    have hus : 0 ≤ u - s := sub_nonneg.2 hu.1
    have hush : u - s ≤ h := by linarith [hu.2]
    have hm := cc_op_mono (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hush hq2) hV0) (hmove u hu)
    set t := V * ((q + q ^ 2) * h) with ht
    have ht0 : 0 ≤ t := by positivity
    have e : (-f u + f u * f u) - (-f s + f s * f s) =
        -(f u - f s) + (f u * (f u - f s) + (f u - f s) * f s) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [e]
    have h1 := cc_op_add ht0 (add_nonneg (mul_nonneg hq ht0) (mul_nonneg ht0 hq)) (cc_op_neg hm)
      (cc_op_add (mul_nonneg hq ht0) (mul_nonneg ht0 hq)
        (cc_op_mul hq ht0 (hf u (hs.trans hu.1)) hm) (cc_op_mul ht0 hq hm (hf s hs)))
    refine cc_op_mono (by positivity) (le_of_eq ?_) h1
    rw [ht]; ring
  refine cc_op_entry fun a b => ?_
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r => f r a b - (r : ℂ) * (-f s + f s * f s) a b)
    (f' := fun r => (-f r + f r * f r) a b - (-f s + f s * f s) a b)
    (C := (1 + 2 * q) * (V * (q + q ^ 2)) * h) (a := s) (b := s + h)
    (fun x hx => by
      have h1 := (hd x (hs.trans hx.1) a b).hasDerivWithinAt (s := Set.Icc s (s + h))
      have h2 := ((hasDerivAt_id x).ofReal_comp.mul_const
        ((-f s + f s * f s) a b)).hasDerivWithinAt (s := Set.Icc s (s + h))
      convert h1.sub h2 using 1
      · rfl
      · simp)
    (fun x hx => by
      have := cc_entry_op (by positivity) (hdiff x (Set.Ico_subset_Icc_self hx)) a b
      simpa [Matrix.sub_apply] using this)
    (s + h) ⟨by linarith, le_rfl⟩
  have e : f (s + h) a b - ((s + h : ℝ) : ℂ) * (-f s + f s * f s) a b -
      (f s a b - (s : ℂ) * (-f s + f s * f s) a b) =
      (f (s + h) - f s - ((h : ℝ) : ℂ) • (-f s + f s * f s)) a b := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add]
    ring
  rw [e] at hmvt
  refine hmvt.trans (le_of_eq ?_)
  ring

/-- The reference `Q̄` at the free root solves the flow `Ẋ = −X + X²` for `s ≥ 0`. -/
private theorem cc_refQ_deriv {Q₀ : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q₀ 1) (u : ℝ)
    (hu : 0 ≤ u) (a b : Site l) :
    HasDerivAt (fun r => refQ Q₀ r a b) ((-refQ Q₀ u + refQ Q₀ u * refQ Q₀ u) a b) u := by
  refine refQ_hasDerivAt Q₀ u ?_ a b
  have ht0 : 0 ≤ 1 - Real.exp (-u) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
    linarith
  have ht1 : 1 - Real.exp (-u) < 1 := by linarith [Real.exp_pos (-u)]
  have h1 : IsUnit (1 - (0 : Matrix (Site l) (Site l) ℂ)).det := by simp
  have h2 : OpNormLe (1 - (0 : Matrix (Site l) (Site l) ℂ))⁻¹ 1 := by
    intro x; simp
  have h3 : OpNormLe (((1 - Real.exp (-u) : ℝ) : ℂ) • Q₀ - 0) (1 - Real.exp (-u)) := by
    rw [sub_zero]
    have := cc_op_smul (((1 - Real.exp (-u) : ℝ) : ℂ)) hQ
    rwa [Complex.norm_real, Real.norm_of_nonneg ht0, mul_one] at this
  exact (cc_inv_perturb zero_le_one ht0 (by linarith) h1 h2 h3).1

/-- The recursion of `D = Q − Q̄` (§13.2, after (13.14) [cl:primitive]): from the step
`Q_{k+1} = Q_k + Δ_k(−Q_k + Q_k²) + (N_{k+1} − N_k) + R_k` and the step
`Q̄_{k+1} = Q̄_k + Δ_k(−Q̄_k + Q̄_k²) + R̄_k`. -/
private theorem cc_Drec {Q Qb N Q' Qb' N' R Rb : Matrix (Site l) (Site l) ℂ}
    (Δ : ℝ) (hQ : Q' = Q + ((Δ : ℝ) : ℂ) • (-Q + Q * Q) + (N' - N) + R)
    (hQb : Qb' = Qb + ((Δ : ℝ) : ℂ) • (-Qb + Qb * Qb) + Rb) :
    Q' - Qb' = ((1 - Δ : ℝ) : ℂ) • (Q - Qb) +
      ((Δ : ℝ) : ℂ) • ((Q - Qb + Qb) * (Q - Qb) + (Q - Qb) * Qb) + (N' - N) + (R - Rb) := by
  rw [hQ, hQb]
  simp only [sub_add_cancel, Matrix.mul_sub, Matrix.sub_mul, Complex.ofReal_sub,
    Complex.ofReal_one, sub_smul, one_smul, smul_add, smul_sub, smul_neg]
  abel

/-! ### Large `𝔪` -/

omit [NeZero l] in
/-- For large `x`: `x ≥ 3`, `x ≥ K` and `7 log x ≤ x^{1/6}`. -/
private theorem cc_large (K : ℝ) : ∃ M : ℝ, ∀ x : ℝ, M ≤ x →
    3 ≤ x ∧ K ≤ x ∧ 7 * Real.log x ≤ x ^ (1 / 6 : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).bound
    (by norm_num : (0 : ℝ) < 1 / 7)
  have h2 := (h1.and (Filter.eventually_ge_atTop (max 3 K)))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 h2
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨hl, h3⟩ := hM x hx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans h3
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hl
  exact ⟨hx3, (le_max_right _ _).trans h3, by linarith⟩

omit [NeZero l] in
/-- `V^{−a} ≤ 𝔪^{−a}` for `V ≥ 𝔪 ≥ 1`, `a ≥ 0`. -/
private theorem cc_rpow_anti {V x a : ℝ} (hx : 1 ≤ x) (hV : x ≤ V) (ha : 0 ≤ a) :
    V ^ (-a) ≤ x ^ (-a) :=
  Real.rpow_le_rpow_of_nonpos (by linarith) hV (by linarith)

/-! ### Telescoping the grid expansion -/

omit [NeZero l] in
/-- Real parts of real combinations of complex matrices. -/
private theorem cc_re_comb {ι κ : Type*} [Fintype κ] (s : Finset ι) (c : ι → ℝ) (d : ι → κ → ℝ)
    (M : ι → κ → Matrix (Site l) (Site l) ℂ) :
    (∑ j ∈ s, ((c j : ℝ) : ℂ) • ∑ y, ((d j y : ℝ) : ℂ) • M j y).map Complex.re =
      ∑ j ∈ s, c j • ∑ y, d j y • (M j y).map Complex.re := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, Finset.mul_sum]

omit [NeZero l] in
/-- Real combinations of real matrices cast to `ℂ`. -/
private theorem cc_ofReal_comb {ι κ : Type*} [Fintype κ] (s : Finset ι) (c : ι → ℝ)
    (d : ι → κ → ℝ) (A : ι → κ → Matrix (Site l) (Site l) ℝ) :
    ∑ j ∈ s, ((c j : ℝ) : ℂ) • ∑ y, ((d j y : ℝ) : ℂ) • (A j y).map (fun r => (r : ℂ)) =
      (∑ j ∈ s, c j • ∑ y, d j y • A j y).map (fun r => (r : ℂ)) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- Sandwiching a real combination. -/
private theorem cc_sand_comb {ι κ : Type*} [Fintype κ] (s : Finset ι) (c : ι → ℝ)
    (d : ι → κ → ℝ) (A : ι → κ → Matrix (Site l) (Site l) ℝ) (W : Matrix (Site l) (Site l) ℝ) :
    W * (∑ j ∈ s, c j • ∑ y, d j y • A j y) * W = ∑ j ∈ s, c j • ∑ y, d j y • (W * A j y * W) := by
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The real form of a complex matrix is bounded by its operator norm. -/
private theorem cc_re_form_op {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (f : Site l → ℝ) : |f ⬝ᵥ (M.map Complex.re *ᵥ f)| ≤ t * (f ⬝ᵥ f) := by
  have h1 := cc_form_op ht h (fun a => (f a : ℂ))
  have e1 : f ⬝ᵥ (M.map Complex.re *ᵥ f) =
      (star (fun a => (f a : ℂ)) ⬝ᵥ (M *ᵥ fun a => (f a : ℂ))).re := by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.map_apply, Complex.re_sum, Complex.re_ofReal_mul, Complex.re_mul_ofReal,
      Finset.mul_sum]
  have e2 : ∑ a, ‖(f a : ℂ)‖ ^ 2 = f ⬝ᵥ f := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1]
  rw [e2] at h1
  exact (Complex.abs_re_le_norm _).trans h1

/-! ### Node times -/

omit [NeZero l] in
/-- The node times of a grid: `s_0 = 0`, nondecreasing, bounded by the last node, steps at
most the mesh, `∑_{j<k} Δs_j = s_k`, and `0 ≤ v_j ≤ γΔs_j`. -/
private theorem cc_grid {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) :
    gridTime g 0 = 0 ∧ 0 ≤ g.mesh ∧
      (∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j) ∧
      (∀ j, gridTime g (j + 1) - gridTime g j ≤ g.mesh) ∧
      (∀ j, 0 ≤ gridTime g j ∧ gridTime g j ≤ g.time (Fin.last n)) ∧
      (∀ j k, j ≤ k → gridTime g j ≤ gridTime g k) ∧
      (∀ k, ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) = gridTime g k) ∧
      (∀ j, 0 ≤ g.stepVarN γ j ∧ g.stepVarN γ j ≤ γ * (gridTime g (j + 1) - gridTime g j)) := by
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime]
    rw [← g.time_zero]
    congr 1
  have hmono : ∀ j k, j ≤ k → gridTime g j ≤ gridTime g k := fun j k hjk => by
    simp only [gridTime]
    exact g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hjk))
  have hstep : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := fun j =>
    sub_nonneg.2 (hmono j (j + 1) (Nat.le_succ j))
  have hΔ : ∀ k : Fin n, 0 ≤ g.time k.succ - g.time k.castSucc := fun k =>
    sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hmesh : 0 ≤ g.mesh := Real.iSup_nonneg hΔ
  have hle : ∀ k : Fin n, g.time k.succ - g.time k.castSucc ≤ g.mesh := fun k =>
    le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove k
  refine ⟨h0, hmesh, hstep, fun j => ?_, fun j => ⟨?_, ?_⟩, hmono, fun k => ?_, fun j => ?_⟩
  · by_cases hj : j < n
    · rw [gridTime_succ_sub g ⟨j, hj⟩]
      exact hle ⟨j, hj⟩
    · have e : gridTime g (j + 1) = gridTime g j := by
        simp only [gridTime]
        congr 2
        omega
      rw [e, sub_self]
      exact hmesh
  · rw [← h0]; exact hmono 0 j (Nat.zero_le _)
  · simp only [gridTime]
    exact g.strictMono.monotone (Fin.mk_le_mk.2 (by simp [Fin.last]))
  · rw [Finset.sum_range_sub (fun j => gridTime g j), h0, sub_zero]
  · by_cases hj : j < n
    · have h := stepVar_sub_le g hγ ⟨j, hj⟩
      have hv : g.stepVarN γ j = g.stepVar γ ⟨j, hj⟩ := by simp [GridNodes.stepVarN, hj]
      have hrem : remVar γ (g.time (⟨j, hj⟩ : Fin n).castSucc) ≤ γ := by
        simp only [remVar]
        have hs : 0 ≤ g.time (⟨j, hj⟩ : Fin n).castSucc := by
          rw [← g.time_zero]
          exact g.strictMono.monotone (Fin.zero_le _)
        have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs)
        nlinarith
      rw [hv, gridTime_succ_sub g ⟨j, hj⟩]
      have hd := hΔ ⟨j, hj⟩
      have hrem0 : 0 ≤ remVar γ (g.time (⟨j, hj⟩ : Fin n).castSucc) := by
        simp only [remVar]; positivity
      have hv0 : 0 ≤ g.stepVar γ ⟨j, hj⟩ := by
        simp only [GridNodes.stepVar, remVar]
        have := g.strictMono (Fin.castSucc_lt_succ (i := (⟨j, hj⟩ : Fin n)))
        have := Real.exp_le_exp.2 (neg_le_neg this.le)
        nlinarith
      constructor
      · exact hv0
      · nlinarith [mul_le_mul_of_nonneg_right hrem hd]
    · have hv : g.stepVarN γ j = 0 := by simp [GridNodes.stepVarN, hj]
      rw [hv]
      exact ⟨le_rfl, mul_nonneg hγ (hstep j)⟩

/-! ### The failure budget -/

omit [NeZero l] in
/-- The failure budget of the claim after (13.7): the step ball, the six second-order chaos
families, the cubic sum and the `2 + N_r` dilation tails add up to at most `𝔪^{−D_*}`, for the
mesh `δ_g ≤ V^{−A_g}`, `A_g = 4(A₁ + A_h) + 2D_* + 40`. -/
private theorem cc_budget {𝔪 V γ mesh C₁ A₁ Ch Ah DS CL Λ S2 S32 lam σ Nr : ℝ}
    (h𝔪 : 64 ≤ 𝔪) (hV : 𝔪 ≤ V) (hVL : V ≤ 𝔪 ^ (2 * CL)) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hm0 : 0 ≤ mesh) (hmesh : mesh ≤ V ^ (-(4 * (A₁ + Ah) + 2 * DS + 40)))
    (hC₁ : 1 ≤ C₁) (hA₁ : 0 ≤ A₁) (hCh : 1 ≤ Ch) (hAh : 0 ≤ Ah) (hDS : 0 < DS)
    (h1 : 2048 * C₁ ^ 4 ≤ 𝔪) (h2 : 576 * Ch ^ 2 ≤ 𝔪) (h3 : 16 * C₁ ≤ 𝔪)
    (hΛ : Λ = Real.log 𝔪) (hNr : Nr ≤ 7 * Λ + 1)
    (hS2 : S2 ≤ γ ^ 2 * mesh) (hS32 : S32 ≤ γ ^ (3 / 2 : ℝ) * Real.sqrt mesh) (hS20 : 0 ≤ S2)
    (hS320 : 0 ≤ S32) (hσ : 0 < σ) (hlam : lam ^ 2 = 2 * σ ^ 2 * ((2 * CL + DS + 3) * Λ)) :
    256 * V * S2 / (1 / C₁ * V ^ (-A₁)) ^ 4 +
      6 * (V ^ 2 * (12 * V ^ 4 * (Ch * V ^ Ah) ^ 2 * S2 / (V ^ (-4 : ℝ)) ^ 2)) +
      2 * Real.sqrt (2 / Real.pi) * V * S32 / (V ^ (-A₁ - 4) / C₁) +
      (2 + Nr) * (2 * V * Real.exp (-lam ^ 2 / (2 * σ ^ 2))) ≤ 𝔪 ^ (-DS) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  set Ag := 4 * (A₁ + Ah) + 2 * DS + 40 with hAg
  set W : ℝ := V ^ (-(DS + 1)) with hW
  have hW𝔪 : W ≤ 𝔪 ^ (-DS) / 𝔪 := by
    have := cc_rpow_anti (V := V) (x := 𝔪) (a := DS + 1) h𝔪1 hV (by linarith)
    rw [hW]
    refine this.trans (le_of_eq ?_)
    rw [show -(DS + 1) = -DS + (-1) by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    ring
  have hrp : ∀ a b : ℝ, V ^ a * V ^ b = V ^ (a + b) := fun a b => (Real.rpow_add hV0 a b).symm
  have hle : ∀ a : ℝ, a ≤ -(DS + 1) → V ^ a ≤ W := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hV1 ha
  have hnat : ∀ k : ℕ, V ^ k = V ^ (k : ℝ) := fun k => (Real.rpow_natCast V k).symm
  have hpos : ∀ a : ℝ, 0 < V ^ a := fun a => Real.rpow_pos_of_pos hV0 a
  have hsq : Real.sqrt mesh ≤ V ^ (-Ag / 2) := by
    rw [show -Ag / 2 = (-Ag) * (1 / 2) by ring, Real.rpow_mul hV0.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hmesh
  -- the step ball
  have hT1 : 256 * V * S2 / (1 / C₁ * V ^ (-A₁)) ^ 4 ≤ 256 * C₁ ^ 4 * W := by
    have e : (1 / C₁ * V ^ (-A₁)) ^ 4 = V ^ (-A₁ * 4) / C₁ ^ 4 := by
      rw [Real.rpow_mul hV0.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e, div_div_eq_mul_div]
    have hS2' : S2 ≤ V ^ (-Ag) := hS2.trans ((mul_le_of_le_one_left hm0
      (pow_le_one₀ hγ.le hγ1)).trans hmesh)
    have hk : V * V ^ (-Ag) / V ^ (-A₁ * 4) ≤ W := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le, show V * V ^ (-Ag) = V ^ (1 : ℝ) * V ^ (-Ag) by
        rw [Real.rpow_one], hrp, hrp]
      exact hle _ (by rw [hAg]; nlinarith)
    have hC4 : 0 < C₁ ^ 4 := by positivity
    calc 256 * V * S2 * C₁ ^ 4 / V ^ (-A₁ * 4)
        ≤ 256 * V * V ^ (-Ag) * C₁ ^ 4 / V ^ (-A₁ * 4) := by
          gcongr
      _ = 256 * C₁ ^ 4 * (V * V ^ (-Ag) / V ^ (-A₁ * 4)) := by ring
      _ ≤ 256 * C₁ ^ 4 * W := by gcongr
  -- the chaos families
  have hT2 : 6 * (V ^ 2 * (12 * V ^ 4 * (Ch * V ^ Ah) ^ 2 * S2 / (V ^ (-4 : ℝ)) ^ 2)) ≤
      72 * Ch ^ 2 * W := by
    have hS2' : S2 ≤ V ^ (-Ag) := hS2.trans ((mul_le_of_le_one_left hm0
      (pow_le_one₀ hγ.le hγ1)).trans hmesh)
    have e : V ^ 2 * (12 * V ^ 4 * (Ch * V ^ Ah) ^ 2 * S2 / (V ^ (-4 : ℝ)) ^ 2) =
        12 * Ch ^ 2 * (V ^ (14 : ℝ) * V ^ (2 * Ah) * S2) := by
      have e1 : (V ^ (-4 : ℝ)) ^ 2 = (V ^ (8 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le, ← Real.rpow_neg hV0.le]; norm_num
      have e2 : (V ^ Ah) ^ 2 = V ^ (2 * Ah) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]; ring_nf
      have e3 : V ^ (14 : ℝ) = V ^ 2 * V ^ 4 * V ^ (8 : ℝ) := by
        rw [hnat 2, hnat 4, hrp, hrp]; norm_num
      rw [e1, mul_pow, e2, e3]
      field_simp
    rw [e]
    have hk : V ^ (14 : ℝ) * V ^ (2 * Ah) * S2 ≤ W := by
      calc V ^ (14 : ℝ) * V ^ (2 * Ah) * S2 ≤ V ^ (14 : ℝ) * V ^ (2 * Ah) * V ^ (-Ag) := by
            gcongr
        _ ≤ W := by rw [hrp, hrp]; exact hle _ (by rw [hAg]; nlinarith)
    nlinarith
  -- the cubic sum
  have hT3 : 2 * Real.sqrt (2 / Real.pi) * V * S32 / (V ^ (-A₁ - 4) / C₁) ≤ 2 * C₁ * W := by
    have hpi : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hγ32 : γ ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by norm_num)
    have hS32' : S32 ≤ V ^ (-Ag / 2) := hS32.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _)
      hγ32).trans hsq)
    have hk : V * V ^ (-Ag / 2) / V ^ (-A₁ - 4) ≤ W := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le, show V * V ^ (-Ag / 2) =
        V ^ (1 : ℝ) * V ^ (-Ag / 2) by rw [Real.rpow_one], hrp, hrp]
      exact hle _ (by rw [hAg]; nlinarith)
    calc 2 * Real.sqrt (2 / Real.pi) * V * S32 / (V ^ (-A₁ - 4) / C₁)
        ≤ 2 * 1 * V * V ^ (-Ag / 2) / (V ^ (-A₁ - 4) / C₁) := by
          gcongr
      _ = 2 * C₁ * (V * V ^ (-Ag / 2) / V ^ (-A₁ - 4)) := by field_simp
      _ ≤ 2 * C₁ * W := by gcongr
  -- the dilation tails
  have hT4 : (2 + Nr) * (2 * V * Real.exp (-lam ^ 2 / (2 * σ ^ 2))) ≤
      (7 * 𝔪 + 3) * (2 * 𝔪 ^ (-DS) / 𝔪 ^ 3) := by
    have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact Real.log_nonneg h𝔪1
    have hΛ𝔪 : Λ ≤ 𝔪 := by rw [hΛ]; have := Real.log_le_sub_one_of_pos h𝔪0; linarith
    have he : Real.exp (-lam ^ 2 / (2 * σ ^ 2)) = 𝔪 ^ (-(2 * CL + DS + 3)) := by
      rw [hlam, Real.rpow_def_of_pos h𝔪0, ← hΛ]
      congr 1
      field_simp
    rw [he]
    have hV2 : V * 𝔪 ^ (-(2 * CL + DS + 3)) ≤ 𝔪 ^ (-DS) / 𝔪 ^ 3 := by
      calc V * 𝔪 ^ (-(2 * CL + DS + 3)) ≤ 𝔪 ^ (2 * CL) * 𝔪 ^ (-(2 * CL + DS + 3)) := by
            gcongr
        _ = 𝔪 ^ (-DS) / 𝔪 ^ 3 := by
            rw [← Real.rpow_add h𝔪0, ← Real.rpow_natCast, div_eq_mul_inv,
              ← Real.rpow_neg h𝔪0.le, ← Real.rpow_add h𝔪0]
            norm_num
            ring_nf
    have hNr0 : 0 ≤ 2 + Nr ∨ 2 + Nr < 0 := le_or_gt 0 (2 + Nr)
    have hNr' : 2 + Nr ≤ 7 * 𝔪 + 3 := by linarith
    have hpos' : 0 ≤ 2 * V * 𝔪 ^ (-(2 * CL + DS + 3)) := by
      have := Real.rpow_pos_of_pos h𝔪0 (-(2 * CL + DS + 3)); positivity
    rcases hNr0 with h | h
    · calc (2 + Nr) * (2 * V * 𝔪 ^ (-(2 * CL + DS + 3)))
          ≤ (7 * 𝔪 + 3) * (2 * V * 𝔪 ^ (-(2 * CL + DS + 3))) :=
            mul_le_mul_of_nonneg_right hNr' hpos'
        _ ≤ (7 * 𝔪 + 3) * (2 * 𝔪 ^ (-DS) / 𝔪 ^ 3) := by
            have : (0 : ℝ) ≤ 7 * 𝔪 + 3 := by linarith
            have e : 2 * 𝔪 ^ (-DS) / 𝔪 ^ 3 = 2 * (𝔪 ^ (-DS) / 𝔪 ^ 3) := by ring
            rw [e, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV2 (by norm_num)) this
    · have : (0 : ℝ) ≤ (7 * 𝔪 + 3) * (2 * 𝔪 ^ (-DS) / 𝔪 ^ 3) := by
        have := Real.rpow_pos_of_pos h𝔪0 (-DS); positivity
      nlinarith
  -- the total
  have hD : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
  have hW1 : 256 * C₁ ^ 4 * W ≤ 𝔪 ^ (-DS) / 8 := by
    have : 256 * C₁ ^ 4 * W ≤ 256 * C₁ ^ 4 * (𝔪 ^ (-DS) / 𝔪) := by gcongr
    refine this.trans ?_
    have e : 256 * C₁ ^ 4 * (𝔪 ^ (-DS) / 𝔪) = 𝔪 ^ (-DS) * (256 * C₁ ^ 4 / 𝔪) := by ring
    have hk : 256 * C₁ ^ 4 / 𝔪 ≤ 1 / 8 := by rw [div_le_iff₀ h𝔪0]; linarith
    rw [e]
    calc 𝔪 ^ (-DS) * (256 * C₁ ^ 4 / 𝔪) ≤ 𝔪 ^ (-DS) * (1 / 8) := mul_le_mul_of_nonneg_left hk hD.le
      _ = 𝔪 ^ (-DS) / 8 := by ring
  have hW2 : 72 * Ch ^ 2 * W ≤ 𝔪 ^ (-DS) / 8 := by
    have : 72 * Ch ^ 2 * W ≤ 72 * Ch ^ 2 * (𝔪 ^ (-DS) / 𝔪) := by gcongr
    refine this.trans ?_
    have e : 72 * Ch ^ 2 * (𝔪 ^ (-DS) / 𝔪) = 𝔪 ^ (-DS) * (72 * Ch ^ 2 / 𝔪) := by ring
    have hk : 72 * Ch ^ 2 / 𝔪 ≤ 1 / 8 := by rw [div_le_iff₀ h𝔪0]; linarith
    rw [e]
    calc 𝔪 ^ (-DS) * (72 * Ch ^ 2 / 𝔪) ≤ 𝔪 ^ (-DS) * (1 / 8) := mul_le_mul_of_nonneg_left hk hD.le
      _ = 𝔪 ^ (-DS) / 8 := by ring
  have hW3 : 2 * C₁ * W ≤ 𝔪 ^ (-DS) / 8 := by
    have : 2 * C₁ * W ≤ 2 * C₁ * (𝔪 ^ (-DS) / 𝔪) := by gcongr
    refine this.trans ?_
    have e : 2 * C₁ * (𝔪 ^ (-DS) / 𝔪) = 𝔪 ^ (-DS) * (2 * C₁ / 𝔪) := by ring
    have hk : 2 * C₁ / 𝔪 ≤ 1 / 8 := by rw [div_le_iff₀ h𝔪0]; linarith
    rw [e]
    calc 𝔪 ^ (-DS) * (2 * C₁ / 𝔪) ≤ 𝔪 ^ (-DS) * (1 / 8) := mul_le_mul_of_nonneg_left hk hD.le
      _ = 𝔪 ^ (-DS) / 8 := by ring
  have hW4 : (7 * 𝔪 + 3) * (2 * 𝔪 ^ (-DS) / 𝔪 ^ 3) ≤ 𝔪 ^ (-DS) / 2 := by
    have h3 : 0 < 𝔪 ^ 3 := by positivity
    have h64 : 4 * (7 * 𝔪 + 3) ≤ 𝔪 ^ 3 := by
      clear * - h𝔪
      have : 64 * 64 ≤ 𝔪 * 𝔪 := by nlinarith
      nlinarith
    have hk : 2 * (7 * 𝔪 + 3) / 𝔪 ^ 3 ≤ 1 / 2 := by rw [div_le_iff₀ h3]; linarith
    have e : (7 * 𝔪 + 3) * (2 * 𝔪 ^ (-DS) / 𝔪 ^ 3) = 𝔪 ^ (-DS) * (2 * (7 * 𝔪 + 3) / 𝔪 ^ 3) := by
      ring
    rw [e]
    calc 𝔪 ^ (-DS) * (2 * (7 * 𝔪 + 3) / 𝔪 ^ 3) ≤ 𝔪 ^ (-DS) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hk hD.le
      _ = 𝔪 ^ (-DS) / 2 := by ring
  linarith

/-! ### The claim after (13.7) at fixed parameters

The objects of the claim after (13.7) [cl:integrals] at fixed `𝔪, l, E, m` and a fixed grid:
the stopped first- and second-order coefficient processes, their dilation primitives and the
failure events of the union bound. -/

section Claim

variable {aE cg Cg CL DS CT aρ C₁ A₁ C₂ Ch Ah Cb 𝔪 E dM bM x₀ lam σ r₁ tc : ℝ} {m : ℂ}
  {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {g : GridNodes n}
  {τ : GridSpace (Site l) n Ωs → ℕ} {Nr : ℕ} {SR WR : ℕ → Matrix (Site l) (Site l) ℝ}
  {Bs : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ → Site l → GridSpace (Site l) n Ωs →
    Matrix (Site l) (Site l) ℂ}
  {BK : ℕ → ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
  {Hs : (RespData l → Matrix (Site l) (Site l) ℂ) → (ℂ → ℝ) → Site l → Site l → ℕ →
    GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
  {Nm : (ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) → ℕ →
    GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
  {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)]
  {Eball Ecube : Set (GridSpace (Site l) n Ωs)}
  {Ech : (RespData l → Matrix (Site l) (Site l) ℂ) → (ℂ → ℝ) → Set (GridSpace (Site l) n Ωs)}
  {Edil : (ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) →
    Set (GridSpace (Site l) n Ωs)}
  (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m)
  (hfix : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) p ν₀).getD 0 = ν₀)
  (hmult : ∀ s : ℝ, 0 ≤ s →
    OpNormLe (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) 1 ∧
    OpNormLe (refQ (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) s) (Real.exp (-s) / min 1 cg) ∧
    IsUnit (1 - refQ (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) s).det ∧
    OpNormLe (1 - refQ (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) s)⁻¹ (2 / min 1 cg))
  (hLq : 16 * ((1 + 2 * (1 / min 1 cg)) * (1 / min 1 cg + (1 / min 1 cg) ^ 2)) ≤ 𝔪) (hgap :
  FreeGapHyp l 𝔪 E m cg Cg)
  (h𝔪64 : 64 ≤ 𝔪) (hΛ1 : 1 ≤ Real.log 𝔪) (hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2)
  (hVCL : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * CL)) (hY : 0 < m.im) (hCT : 0 < CT) (hCT7 : CT ≤ 7)
  (hDS : 0 < DS) (hCL : 0 ≤ CL) (hC₁ : 1 ≤ C₁) (hA₁ : 0 ≤ A₁) (hC₂ : 0 < C₂) (hCh : 1 ≤ Ch) (hAh :
  0 ≤ Ah)
  (hCb : 0 < Cb) (hbM : 0 ≤ bM) (hdM : 0 ≤ dM)
  (hlog7 : 7 * Real.log 𝔪 ≤ 𝔪 ^ (1 / 6 : ℝ))
  (h2048 : 2048 * C₁ ^ 4 ≤ 𝔪) (h576 : 576 * Ch ^ 2 ≤ 𝔪) (h16 : 16 * C₁ ≤ 𝔪)
  (hT : g.time (Fin.last n) ≤ CT * Real.log 𝔪)
  (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + Ah) + 2 * DS + 40)))
  (hτ : IsStopIdx 0 τ)
  (hint : ∀ ω, ∀ k ≤ min (τ ω) n,
    (comparisonInts E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).1 ≤ dM ∧
      (comparisonInts E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).2 ≤ bM)
  (hSW : ∀ r : ℕ, (SR r)ᵀ = SR r ∧ (WR r)ᵀ = WR r ∧
    SR r * SR r = refU (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
      ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) ((r : ℝ) + 1) ∧
    WR r * WR r = offConstInv (refU (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
      ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) ((r : ℝ) + 1)) ∧
    SR r * WR r = offConst ∧ SR r * constProj = 0 ∧ WR r * constProj = 0)
  (hBs : ∀ X j y ω, Bs X j y ω = if j < min (τ ω) n then
    comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g X j y ω else 0)
  (hBK : ∀ r j y ω, BK r j y ω = if gridTime g j ≤ (r : ℝ) + 1 then
    (WR r * (Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re *
      WR r).map (fun t => (t : ℂ)) else 0)
  (hHs : ∀ X pt a b j ω, Hs X pt a b j ω = if j < min (τ ω) n then
    (comparisonStep_quadProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g X j a b ω).map pt else 0)
  (hNm : ∀ B k ω, Nm B k ω = ∑ j ∈ Finset.range k,
    ((boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω)
  (hx₀ : x₀ = ∑ j ∈ Finset.range n, r₁ * (Real.sqrt (g.stepVarN (1 / 𝔪) j))⁻¹)
  (hr₁ : r₁ = 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁))
  (htc : tc = ((l : ℝ) ^ 2) ^ (-A₁ - 4) / C₁)
  (hσ : σ = Real.sqrt (Cb * (bM + 𝔪 ^ (-(1 / 3 : ℝ)))))
  (hlam : lam = Real.sqrt (2 * Cb * (2 * CL + DS + 3)) *
    Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪))
  (hNr : Nr = ⌊CT * Real.log 𝔪⌋₊ + 1)
  (hEball : Eball = {ω | ∃ k : Fin n,
    r₁ ≤ ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
      (g.time k.succ - g.time k.castSucc)})
  (hEch : ∀ X pt, Ech X pt = ⋃ a, ⋃ b, {ω | ∃ k ≤ n,
    ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (Hs X pt a b j ω *ᵥ drawAt ω j) - Matrix.trace (Hs X pt a b j ω))|})
  (hEcube : Ecube = {ω | tc ≤ ∑ j ∈ Finset.range n,
    ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3})
  (hEdil : ∀ B, Edil B = {ω | ∃ k ≤ n, ∃ w : Site l → ℂ,
    ∑ p, ‖w p‖ ^ 2 = 1 ∧ lam ≤ Real.sqrt (∑ p, ‖(Nm B k ω *ᵥ w) p‖ ^ 2)})
  (hdrift :
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let γ := 1 / 𝔪
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let d := clData E γ m.im p ν₀
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ε := d.J 0 / d.m
    let b₂ := ε ^ (2 / 3 : ℝ) + ε
    let Fν := comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν) ν₀
    let FQ := comparisonNode_fn E γ m.im ρ (fun d => analyticQ d.G d.β) ν₀
    let FK := comparisonNode_fn E γ m.im ρ (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀
    let e := C₂ * (supNorm d.v + Real.sqrt ε + b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))
    let Γi := offConst * diagonal (fun x => (d.mass x)⁻¹) * offConst
    (∀ x, ‖genM γ Fν p x x‖ ≤ 2 * supNorm d.v) ∧
      (∀ x, ∑ y, ‖noiseM γ Fν p y x x‖ ^ 2 ≤ C₂ * ε) ∧
      OpNormLe (genM γ FQ p - (-FQ p + FQ p * FQ p)) (C₂ * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ y, (noiseM γ FQ p y)ᴴ * noiseM γ FQ p y) (C₂ * b₂) ∧
      OpNormLe (∑ y, noiseM γ FQ p y * (noiseM γ FQ p y)ᴴ) (C₂ * b₂) ∧
      LoewnerLe (Γi - e • refU d0.Lap c₀ p.2) ((genM γ FK p).map Complex.re) ∧
      LoewnerLe ((genM γ FK p).map Complex.re) (Γi + e • refU d0.Lap c₀ p.2) ∧
      ∀ r : ℝ, p.2 ≤ r → ∀ W : Matrix (Site l) (Site l) ℝ, Wᵀ = W →
        W * W = refL d0.Lap c₀ r →
        LoewnerLe (∑ y, (W * (noiseM γ FK p y).map Complex.re * W) *
            (W * (noiseM γ FK p y).map Complex.re * W))
          ((C₂ * (b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))) • offConst))
  (hU :
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    ∀ s : ℝ, 0 ≤ s → s ≤ CT * Real.log 𝔪 →
      LoewnerLe offConst (refU d0.Lap c₀ s) ∧
        LoewnerLe (refU d0.Lap c₀ s) ((((l : ℝ) ^ 2) ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)))
  (hstep :
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (ω : GridSpace (Site l) n Ωs) (k : ℕ), k < n → comparisonStep_good E 𝔪 cg ρ m g ω k →
    let ν₀ := (rootPath E γ ρ m g ω k).getD 0
    let p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k)
    let ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω
    let Δs := gridTime g (k + 1) - gridTime g k
    let w : Site l → ℂ := fun y => (drawAt ω k y : ℂ)
    ‖ΔZ‖ + Δs < 1 / C₁ * V ^ (-A₁) →
    rootPath E γ ρ m g ω (k + 1) =
        some ((contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) ν₀).getD 0) ∧
      ∀ X ∈ comparisonNode_obs, ∀ a b : Site l,
        let F := comparisonNode_fn E γ m.im ρ X ν₀
        let H := comparisonStep_quad F p a b
        ‖X (clData E γ m.im (gridX g γ (k + 1) ω, gridTime g (k + 1))
              ((rootPath E γ ρ m g ω (k + 1)).getD 0)) a b -
            X (clData E γ m.im p ν₀) a b - (Δs : ℂ) * genM γ F p a b -
            (∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b) -
            ((g.stepVarN γ k / 2 : ℝ) : ℂ) * (w ⬝ᵥ (H *ᵥ w) - H.trace)‖ ≤
          C₁ * V ^ A₁ * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)))
  (hpred :
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ j : ℕ, MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs |
        comparisonStep_good E 𝔪 cg ρ m g ω j} ∧
      ∀ X ∈ comparisonNode_obs (l := l),
        (∀ y, Measurable[gridPast j] (comparisonStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g X j y)) ∧
        ∀ a b, Measurable[gridPast j] (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 cg ρ m g X j a b))
  (hcap :
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ),
      let d := clData E γ m.im (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)
      let ε := d.J 0 / d.m
      let b₂ := ε ^ (2 / 3 : ℝ) + ε
      let Δs := gridTime g (j + 1) - gridTime g j
      let v : ℂ := (g.stepVarN γ j : ℂ)
      let B := comparisonStep_linProc E 𝔪 cg ρ m g
      (∀ X ∈ comparisonNode_obs, ∀ a b y y' : Site l,
        ‖comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω y y'‖ ≤ Ch * V ^ Ah) ∧
      OpNormLe (v • ∑ y, (B (fun d => diagonal d.ν) j y ω)ᴴ * B (fun d => diagonal d.ν) j y ω)
        (Cb * Δs * ε) ∧
      OpNormLe (v • ∑ y, (B (fun d => analyticQ d.G d.β) j y ω)ᴴ *
          B (fun d => analyticQ d.G d.β) j y ω) (Cb * Δs * b₂) ∧
      OpNormLe (v • ∑ y, B (fun d => analyticQ d.G d.β) j y ω *
          (B (fun d => analyticQ d.G d.β) j y ω)ᴴ) (Cb * Δs * b₂) ∧
      ∀ r : ℝ, gridTime g j ≤ r → ∀ W : Matrix (Site l) (Site l) ℝ, Wᵀ = W →
        W * W = refL d0.Lap c₀ r →
        let BK : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
          W * (B (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W
        LoewnerLe (g.stepVarN γ j • ∑ y, BK y * BK y)
          ((Cb * Δs * (b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))) • offConst))

include hτ in
/-- The stopped indicator `j < min(τ, n)` is predictable. -/
private theorem cc_stop (j : ℕ) :
    MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs | j < min (τ ω) n} := by
  have h := (hτ j).compl
  rw [Nat.zero_add] at h
  by_cases hj : j < n
  · convert h using 1
    ext ω
    simp [hj]
  · have he : {ω : GridSpace (Site l) n Ωs | j < min (τ ω) n} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (min_le_right _ _).trans (not_lt.mp hj)
    rw [he]
    exact @MeasurableSet.empty _ (gridPast j)

omit [NeZero l] in
/-- Summing weighted brackets: per-node bounds `c_j` with `∑_j c_j ≤ σ²`. -/
private theorem cc_brsum {α : Type*} (v : ℕ → ℝ) (Q : ℕ → α → ℝ) (cf : ℕ → α → ℝ) (σ2 : ℝ)
    (N : ℕ) (W : ℝ) (hW : 0 ≤ W) (h1 : ∀ j ω, v j * Q j ω ≤ cf j ω * W)
    (h2 : ∀ ω, ∑ j ∈ Finset.range N, cf j ω ≤ σ2) (ω : α) :
    ∑ j ∈ Finset.range N, v j * Q j ω ≤ σ2 * W := by
  calc _ ≤ ∑ j ∈ Finset.range N, cf j ω * W := Finset.sum_le_sum fun j _ => h1 j ω
    _ = (∑ j ∈ Finset.range N, cf j ω) * W := by rw [Finset.sum_mul]
    _ ≤ σ2 * W := mul_le_mul_of_nonneg_right (h2 ω) hW

include hint hcap hBs hσ hCb hY hbM h𝔪64 in
/-- The brackets of the stopped first-order coefficients of the field (13.14) [cl:primitive],
both orders, along the stopped prefix: at most `σ² = C_b(b_M + 𝔪^{−1/3})`. -/
private theorem cc_br_field (ω : GridSpace (Site l) n Ωs) (w : Site l → ℂ) :
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖(Bs (fun d => diagonal d.ν) j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 ∧
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖((Bs (fun d => diagonal d.ν) j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, -, hΔ0, -, -, -, -, hv⟩ := cc_grid g hγ.le
  have hσ2 : σ ^ 2 = Cb * (bM + 𝔪 ^ (-(1 / 3 : ℝ))) := by
    rw [hσ]; exact Real.sq_sqrt (by positivity)
  have hm13 : 0 < 𝔪 ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
  have hw : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiag : ∀ j y a b, a ≠ b → Bs (fun d => diagonal d.ν) j y ω a b = 0 := by
    intro j y a b hab
    simp only [hBs, comparisonStep_linProc, comparisonStep_lin, comparisonNode_fn]
    split_ifs <;> simp [Matrix.diagonal_apply_ne _ hab]
  have hmain : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖(Bs (fun d => diagonal d.ν) j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    refine cc_brsum (fun j => g.stepVarN (1 / 𝔪) j)
      (fun j ω => ∑ y, ∑ p, ‖(Bs (fun d => diagonal d.ν) j y ω *ᵥ w) p‖ ^ 2)
      (fun j ω => if j < min (τ ω) n then
        Cb * ((gridTime g (j + 1) - gridTime g j) *
          (((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m)) else 0)
      _ n _ hw ?_ ?_ ω
    · intro j ω'
      have hε := cc_eps_nonneg (l := l) (E := E) hγ hY (gridX g (1 / 𝔪) j ω', gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)
      by_cases hj : j < min (τ ω') n
      · simp only [hBs, hj, ite_true]
        have h := cc_bracket (fun y => comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
          (fun d => diagonal d.ν) j y ω') (hv j).1
          (mul_nonneg (mul_nonneg hCb.le (hΔ0 j)) hε) (hcap ω' j).2.1 w
        refine h.trans (mul_le_mul_of_nonneg_right ?_ hw)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hε _))
          (mul_nonneg hCb.le (hΔ0 j))
      · simp only [hBs, hj, ite_false, zero_mulVec, Pi.zero_apply, norm_zero]
        simp
    · intro ω'
      rw [cc_sum_ite _ (min_le_right _ _), ← Finset.mul_sum, hσ2]
      exact mul_le_mul_of_nonneg_left (((hint ω' _ le_rfl).2).trans (by linarith)) hCb.le
  refine ⟨hmain, ?_⟩
  have e : ∀ j y, ∑ p, ‖((Bs (fun d => diagonal d.ν) j y ω)ᴴ *ᵥ w) p‖ ^ 2 =
      ∑ p, ‖(Bs (fun d => diagonal d.ν) j y ω *ᵥ w) p‖ ^ 2 :=
    fun j y => cc_diag_bracket (hdiag j y) w
  simp only [e]
  exact hmain

include hint hcap hBs hσ hCb hY hbM h𝔪64 in
/-- The brackets of the stopped first-order coefficients of `Q` (13.14) [cl:primitive], both
orders, along the stopped prefix: at most `σ²`. -/
private theorem cc_br_Q (ω : GridSpace (Site l) n Ωs) (w : Site l → ℂ) :
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖(Bs (fun d => analyticQ d.G d.β) j y ω *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2 ∧
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖((Bs (fun d => analyticQ d.G d.β) j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, -, hΔ0, -, -, -, -, hv⟩ := cc_grid g hγ.le
  have hσ2 : σ ^ 2 = Cb * (bM + 𝔪 ^ (-(1 / 3 : ℝ))) := by
    rw [hσ]; exact Real.sq_sqrt (by positivity)
  have hm13 : 0 < 𝔪 ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
  have hw : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ (o : Bool), ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖((if o then (Bs (fun d => analyticQ d.G d.β) j y ω)ᴴ else
        Bs (fun d => analyticQ d.G d.β) j y ω) *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro o
    refine cc_brsum (fun j => g.stepVarN (1 / 𝔪) j)
      (fun j ω => ∑ y, ∑ p, ‖((if o then (Bs (fun d => analyticQ d.G d.β) j y ω)ᴴ else
        Bs (fun d => analyticQ d.G d.β) j y ω) *ᵥ w) p‖ ^ 2)
      (fun j ω => if j < min (τ ω) n then
        Cb * ((gridTime g (j + 1) - gridTime g j) *
          (((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m)) else 0)
      _ n _ hw ?_ ?_ ω
    · intro j ω'
      have hε := cc_eps_nonneg (l := l) (E := E) hγ hY (gridX g (1 / 𝔪) j ω', gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)
      by_cases hj : j < min (τ ω') n
      · simp only [hj, ite_true]
        have hb : 0 ≤ Cb * (gridTime g (j + 1) - gridTime g j) *
            (((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
              ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).J 0 /
              (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
              ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).m) ^ (2 / 3 : ℝ) +
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
              ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).J 0 /
              (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
              ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).m) :=
          mul_nonneg (mul_nonneg hCb.le (hΔ0 j)) (add_nonneg (Real.rpow_nonneg hε _) hε)
        cases o
        · simp only [Bool.false_eq_true, ite_false, hBs, hj, ite_true]
          refine (cc_bracket (fun y => comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
            (fun d => analyticQ d.G d.β) j y ω') (hv j).1 hb (hcap ω' j).2.2.1 w).trans
            (le_of_eq ?_)
          ring
        · simp only [ite_true, hBs, hj]
          refine (cc_bracket (fun y => (comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
            (fun d => analyticQ d.G d.β) j y ω')ᴴ) (hv j).1 hb
            (by simpa only [conjTranspose_conjTranspose] using (hcap ω' j).2.2.2.1) w).trans
            (le_of_eq ?_)
          ring
      · have h0 : ∀ y, Bs (fun d => analyticQ d.G d.β) j y ω' = 0 := fun y => by
          simp only [hBs, hj, ite_false]
        cases o <;> simp [h0, hj]
    · intro ω'
      rw [cc_sum_ite _ (min_le_right _ _), ← Finset.mul_sum, hσ2]
      exact mul_le_mul_of_nonneg_left (((hint ω' _ le_rfl).2).trans (by linarith)) hCb.le
  exact ⟨by simpa using key false, by simpa using key true⟩

include hBs in
/-- The first-order coefficients of `𝒦` are symmetric: `𝒦` is symmetric at every state. -/
private theorem cc_symK (j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) (a b : Site l) :
    Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω a b =
      Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω b a := by
  simp only [hBs, comparisonStep_linProc]
  split_ifs <;> try simp only [Matrix.zero_apply]
  simp only [comparisonStep_lin, of_apply]
  congr 2
  funext Z
  simp only [comparisonNode_fn, map_apply]
  have h := congrFun (congrFun (cc_offInvT (cc_lapT E (1 / 𝔪) m.im (Z, gridTime g j)
    ((contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) (Z, gridTime g j)
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).getD 0))) b) a
  rw [transpose_apply] at h
  rw [h]

include hBs hSW in
/-- The sandwiched first-order coefficients `W_r B^𝒦 W_r` are symmetric. -/
private theorem cc_symWK (r j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) :
    (WR r * (Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re *
      WR r)ᵀ = WR r * (Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map
        Complex.re * WR r := by
  have hM : ((Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re)ᵀ =
      (Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re := by
    ext a b
    simp only [transpose_apply, map_apply, cc_symK hBs j y ω b a]
  rw [transpose_mul, transpose_mul, (hSW r).2.1, hM, Matrix.mul_assoc]

include hBs hSW hBK in
/-- The sandwiched coefficients cast to `ℂ` are self-adjoint. -/
private theorem cc_BKsym (r j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) :
    (BK r j y ω)ᴴ = BK r j y ω := by
  rw [hBK]
  split_ifs
  · ext a b
    have h := congrFun (congrFun (cc_symWK hSW hBs r j y ω) a) b
    rw [transpose_apply] at h
    simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal, h]
  · simp

include hint hcap hBs hBK hSW hσ hCb hY hbM h𝔪64 hT hCT7 hlog7 hΛ1 in
/-- The brackets of `W_r B^𝒦 W_r` along the stopped prefix (13.14) [cl:primitive], both orders:
at most `σ²`, from `∑ Δs_j(b₂ + 𝔪^{−1/2}) ≤ b_M + 𝔪^{−1/3}`. -/
private theorem cc_br_K (r : ℕ) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℂ) :
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(BK r j y ω *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2 ∧
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((BK r j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, -, hΔ0, -, hsb, -, hssum, hv⟩ := cc_grid g hγ.le
  have hσ2 : σ ^ 2 = Cb * (bM + 𝔪 ^ (-(1 / 3 : ℝ))) := by
    rw [hσ]; exact Real.sq_sqrt (by positivity)
  have hw : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm16 : 𝔪 ^ (-(1 / 2 : ℝ)) * (7 * Real.log 𝔪) ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
    calc 𝔪 ^ (-(1 / 2 : ℝ)) * (7 * Real.log 𝔪) ≤ 𝔪 ^ (-(1 / 2 : ℝ)) * 𝔪 ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog7 (Real.rpow_nonneg h𝔪0.le _)
      _ = 𝔪 ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add h𝔪0]; norm_num
  have hmain : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, ∑ p, ‖(BK r j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    refine cc_brsum (fun j => g.stepVarN (1 / 𝔪) j)
      (fun j ω => ∑ y, ∑ p, ‖(BK r j y ω *ᵥ w) p‖ ^ 2)
      (fun j ω => if j < min (τ ω) n then
        Cb * ((gridTime g (j + 1) - gridTime g j) *
          ((((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) +
            𝔪 ^ (-(1 / 2 : ℝ)))) else 0)
      _ n _ hw ?_ ?_ ω
    · intro j ω'
      have hε := cc_eps_nonneg (l := l) (E := E) hγ hY (gridX g (1 / 𝔪) j ω', gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)
      set c : ℝ := Cb * (gridTime g (j + 1) - gridTime g j) *
          ((((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).m) ^ (2 / 3 : ℝ) +
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).J 0 /
            (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω', gridTime g j)
            ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω' j).getD 0)).m) +
            𝔪 ^ (-(1 / 2 : ℝ))) with hc
      have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hCb.le (hΔ0 j))
        (add_nonneg (add_nonneg (Real.rpow_nonneg hε _) hε) (Real.rpow_nonneg h𝔪0.le _))
      by_cases hj : j < min (τ ω') n
      · simp only [hj, ite_true]
        rw [← mul_assoc, ← hc]
        by_cases ht : gridTime g j ≤ (r : ℝ) + 1
        · have hL := (hcap ω' j).2.2.2.2 ((r : ℝ) + 1) ht (WR r) (hSW r).2.1 (hSW r).2.2.2.1
          have hBeq : ∀ y, Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω' =
              comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
                (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω' :=
            fun y => by rw [hBs]; simp only [hj, ite_true]
          simp only [hBK, ht, ite_true]
          refine cc_bracket_real (fun y => WR r *
            (Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω').map Complex.re * WR r)
            (fun y => cc_symWK hSW hBs r j y ω') (v := g.stepVarN (1 / 𝔪) j) (c := c)
            (fun f => ?_) w
          have h1 := hL f
          simp only [← hBeq] at h1
          rw [cc_form_smul, sum_mulVec, dotProduct_sum, cc_form_smul] at h1
          have h2 : f ⬝ᵥ (offConst *ᵥ f) ≤ f ⬝ᵥ f := by
            have := cc_off_le_one (l := l) f
            rwa [one_mulVec] at this
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hc0)
        · simp only [hBK, ht, ite_false, zero_mulVec, Pi.zero_apply, norm_zero]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero, mul_zero]
          exact mul_nonneg hc0 hw
      · have h0 : ∀ y, BK r j y ω' = 0 := fun y => by
          rw [hBK, hBs]
          simp only [hj, ite_false, Matrix.map_zero, Matrix.mul_zero, Matrix.zero_mul]
          split_ifs <;> simp
        simp [h0, hj]
    · intro ω'
      rw [cc_sum_ite _ (min_le_right _ _), ← Finset.mul_sum, hσ2]
      refine mul_le_mul_of_nonneg_left ?_ hCb.le
      rw [show ∀ (a b : ℕ → ℝ) (t : ℝ) (N : ℕ), ∑ j ∈ Finset.range N, a j * (b j + t) =
          (∑ j ∈ Finset.range N, a j * b j) + t * ∑ j ∈ Finset.range N, a j from
            fun a b t N => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring]
      rw [hssum]
      have h1 := (hint ω' _ le_rfl).2
      have h2 : 𝔪 ^ (-(1 / 2 : ℝ)) * gridTime g (min (τ ω') n) ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
        refine le_trans (mul_le_mul_of_nonneg_left (((hsb _).2.trans hT).trans ?_)
          (Real.rpow_nonneg h𝔪0.le _)) hm16
        exact mul_le_mul_of_nonneg_right hCT7 (by linarith)
      exact add_le_add h1 h2
  refine ⟨hmain, ?_⟩
  simp only [cc_BKsym hSW hBs hBK]
  exact hmain

include hcg hm hgap h𝔪64 hΛ1 hV𝔪 hVCL hY hCT hCT7 hDS hCL hC₁ hA₁ hCh hAh hCb hbM h2048 h576
  h16 hT hmesh hτ hint hSW hBs hBK hHs hNm hx₀ hr₁ htc hσ hlam hNr hEball hEch hEcube hEdil
  hpred hcap hlog7 in
/-- The union bound of the claim after (13.7) [cl:integrals]: the step ball, the six
second-order chaos families, the cubic sum and the dilation events of the field, of `Q` and of
`W_r 𝒦 W_r` for the `N_r` integer endpoints `r + 1 ≤ C_T log 𝔪 + 1` have total probability at
most `𝔪^{−D_*}`. -/
private theorem cc_probBad :
    (gridMeasure P).real (Eball ∪
      ((Ech (fun d => diagonal d.ν) Complex.re ∪ Ech (fun d => diagonal d.ν) Complex.im) ∪
        (Ech (fun d => analyticQ d.G d.β) Complex.re ∪ Ech (fun d => analyticQ d.G d.β) Complex.im)
        ∪
        (Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.re ∪
          Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.im)) ∪ Ecube ∪
      (Edil (Bs fun d => diagonal d.ν) ∪ Edil (Bs fun d => analyticQ d.G d.β) ∪
        ⋃ r ∈ Finset.range Nr, Edil (BK r))) ≤ 𝔪 ^ (-DS) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; linarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hCh0 : 0 < Ch := by linarith
  have hm13 : 0 < 𝔪 ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
  obtain ⟨-, hmesh0, -, -, -, -, -, hv⟩ := cc_grid g hγ.le
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := cc_card
  obtain ⟨hS2, hS32⟩ := stepVar_sum_pow_le g hγ
  have hS20 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS320 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hv j).1 _
  have hr₁0 : 0 < r₁ := by rw [hr₁]; exact mul_pos (one_div_pos.mpr hC₁0) (Real.rpow_pos_of_pos hV0
      _)
  have htc0 : 0 < tc := by rw [htc]; exact div_pos (Real.rpow_pos_of_pos hV0 _) hC₁0
  have hσ0 : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.2 (mul_pos hCb (by positivity))
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam2 : lam ^ 2 = 2 * σ ^ 2 * ((2 * CL + DS + 3) * Real.log 𝔪) := by
    have e1 : Real.sqrt (2 * Cb * (2 * CL + DS + 3)) ^ 2 = 2 * Cb * (2 * CL + DS + 3) :=
      Real.sq_sqrt (by positivity)
    have e2 : Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ^ 2 =
        (bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪 := Real.sq_sqrt (by positivity)
    have e3 : σ ^ 2 = Cb * (bM + 𝔪 ^ (-(1 / 3 : ℝ))) := by
      rw [hσ]; exact Real.sq_sqrt (by positivity)
    rw [hlam, mul_pow, e1, e2, e3]
    ring
  have hmr : g.mesh ≤ r₁ / 2 := by
    have h1 : ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + Ah) + 2 * DS + 40)) ≤
        ((l : ℝ) ^ 2) ^ (-A₁) * ((l : ℝ) ^ 2) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hV0]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : ((l : ℝ) ^ 2) ^ (-1 : ℝ) ≤ 1 / (2 * C₁) := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hV0.le (-A₁))
    calc g.mesh ≤ _ := hmesh
      _ ≤ _ := h1.trans h3
      _ = r₁ / 2 := by rw [hr₁]; field_simp
  have hPball : (gridMeasure P).real Eball ≤
      256 * (l : ℝ) ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) / r₁ ^ 4 := by
    have h := grid_stepBall (ι := Site l) P g (1 / 𝔪) hr₁0 hmr
    rw [hcard] at h
    rw [hEball]
    exact h
  have hPch : ∀ X ∈ comparisonNode_obs (l := l), ∀ pt : ℂ → ℝ, Continuous pt →
      (∀ z, |pt z| ≤ ‖z‖) → (gridMeasure P).real (Ech X pt) ≤
        ((l : ℝ) ^ 2) ^ 2 * (12 * ((l : ℝ) ^ 2) ^ 4 * (Ch * ((l : ℝ) ^ 2) ^ Ah) ^ 2 *
          (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) / (((l : ℝ) ^ 2) ^ (-4 : ℝ)) ^ 2) := by
    intro X hX pt hpt hpt1
    set B0 : ℝ := 12 * ((l : ℝ) ^ 2) ^ 4 * (Ch * ((l : ℝ) ^ 2) ^ Ah) ^ 2 *
      (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) / (((l : ℝ) ^ 2) ^ (-4 : ℝ)) ^ 2
    have hb : ∀ a b, (gridMeasure P).real {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n,
        ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
          (drawAt ω j ⬝ᵥ (Hs X pt a b j ω *ᵥ drawAt ω j) - Matrix.trace (Hs X pt a b j ω))|} ≤
        B0 := fun a b => by
      have hHm : ∀ j, Measurable[gridPast j] (Hs X pt a b j) := fun j => by
        have e : Hs X pt a b j = fun ω => if j < min (τ ω) n then
            (comparisonStep_quadProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g X j a b ω).map pt
            else 0 := funext fun ω => hHs X pt a b j ω
        rw [e]
        exact Measurable.ite (cc_stop hτ j)
          ((continuous_id.matrix_map hpt).measurable.comp (((hpred j).2 X hX).2 a b))
          measurable_const
      have h := grid_quadChaos P g (γ := 1 / 𝔪) (h := Ch * ((l : ℝ) ^ 2) ^ Ah)
        (r := ((l : ℝ) ^ 2) ^ (-4 : ℝ)) (Real.rpow_pos_of_pos hV0 _) (Hs X pt a b) hHm
        (fun j ω y y' => by
          rw [hHs]
          by_cases hj : j < min (τ ω) n
          · simp only [hj, ite_true, map_apply]
            exact (hpt1 _).trans ((hcap ω j).1 X hX a b y y')
          · simp only [hj, ite_false]
            show |(0 : Matrix (Site l) (Site l) ℝ) y y'| ≤ _
            rw [Matrix.zero_apply, abs_zero]
            exact mul_nonneg hCh0.le (Real.rpow_nonneg hV0.le _))
      rw [hcard] at h
      exact h
    rw [hEch]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ a, (gridMeasure P).real (⋃ b, {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n,
        ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
          (drawAt ω j ⬝ᵥ (Hs X pt a b j ω *ᵥ drawAt ω j) - Matrix.trace (Hs X pt a b j ω))|})
        ≤ ∑ _a : Site l, ∑ _b : Site l, B0 := Finset.sum_le_sum fun a _ =>
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun b _ => hb a b)
      _ = ((l : ℝ) ^ 2) ^ 2 * B0 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          ring
  have hPcube : (gridMeasure P).real Ecube ≤ 2 * Real.sqrt (2 / Real.pi) * (l : ℝ) ^ 2 *
      (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ)) / tc := by
    have h := grid_cubeSum (ι := Site l) P g (1 / 𝔪) htc0
    rw [hcard] at h
    rw [hEcube]
    exact h
  have hPdil : ∀ B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      (∀ j y, Measurable[gridPast j] (B j y)) →
      (∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) →
      (∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) →
      (gridMeasure P).real (Edil B) ≤ 2 * (l : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) := by
    intro B hB h1 h2
    have h := grid_dilation (Site l) n Ωs P g (1 / 𝔪) x₀ σ lam (Site l) B hγ hσ0 hlam0 hB h1 h2
    rw [hcard] at h
    rw [hEdil B]
    simp only [hNm]
    exact h
  have hBsm : ∀ X ∈ comparisonNode_obs (l := l), ∀ j y, Measurable[gridPast j] (Bs X j y) :=
    fun X hX j y => by
      have e : Bs X j y = fun ω => if j < min (τ ω) n then
          comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g X j y ω else 0 :=
        funext fun ω => hBs X j y ω
      rw [e]
      exact Measurable.ite (cc_stop hτ j) (((hpred j).2 X hX).1 y) measurable_const
  have hXKo : (fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ)) ∈
      comparisonNode_obs (l := l) := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hBKm : ∀ r j y, Measurable[gridPast j] (BK r j y) := fun r j y => by
    have e : BK r j y = fun ω => if gridTime g j ≤ (r : ℝ) + 1 then
        (WR r * (Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re *
          WR r).map (fun t => (t : ℂ)) else 0 := funext fun ω => hBK r j y ω
    rw [e]
    by_cases ht : gridTime g j ≤ (r : ℝ) + 1
    · simp only [ht, ite_true]
      exact (((continuous_const.matrix_mul (continuous_id.matrix_map
          Complex.continuous_re)).matrix_mul
        continuous_const).matrix_map Complex.continuous_ofReal).measurable.comp (hBsm _ hXKo j y)
    · simp only [ht, ite_false]
      exact measurable_const
  have hPν := hPdil _ (hBsm _ (Set.mem_insert _ _))
    (fun ω w =>
      (cc_br_field (hint := hint) (hcap := hcap) (hBs := hBs) (hσ := hσ) (hCb := hCb) (hY := hY)
      (hbM := hbM) (h𝔪64 := h𝔪64) ω w).1)
    (fun ω w =>
      (cc_br_field (hint := hint) (hcap := hcap) (hBs := hBs) (hσ := hσ) (hCb := hCb) (hY := hY)
      (hbM := hbM) (h𝔪64 := h𝔪64) ω w).2)
  have hPQ := hPdil _ (hBsm _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (fun ω w =>
      (cc_br_Q (hint := hint) (hcap := hcap) (hBs := hBs) (hσ := hσ) (hCb := hCb) (hY := hY)
      (hbM := hbM) (h𝔪64 := h𝔪64) ω w).1)
    (fun ω w =>
      (cc_br_Q (hint := hint) (hcap := hcap) (hBs := hBs) (hσ := hσ) (hCb := hCb) (hY := hY)
      (hbM := hbM) (h𝔪64 := h𝔪64) ω w).2)
  have hPK : ∀ r, (gridMeasure P).real (Edil (BK r)) ≤
      2 * (l : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) := fun r =>
    hPdil _ (hBKm r)
      (fun ω w =>
      (cc_br_K (hint := hint) (hcap := hcap) (hBs := hBs) (hσ := hσ) (hCb := hCb) (hY := hY)
      (hbM := hbM) (h𝔪64 := h𝔪64) (hBK := hBK) (hSW := hSW) (hT := hT) (hCT7 := hCT7) (hlog7 :=
      hlog7) (hΛ1 := hΛ1) r ω w).1)
      (fun ω w =>
      (cc_br_K (hint := hint) (hcap := hcap) (hBs := hBs) (hσ := hσ) (hCb := hCb) (hY := hY)
      (hbM := hbM) (h𝔪64 := h𝔪64) (hBK := hBK) (hSW := hSW) (hT := hT) (hCT7 := hCT7) (hlog7 :=
      hlog7) (hΛ1 := hΛ1) r ω w).2)
  have hre : Continuous Complex.re := Complex.continuous_re
  have him : Continuous Complex.im := Complex.continuous_im
  have hre1 : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  have him1 : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hXνo : (fun d : RespData l => diagonal d.ν) ∈ comparisonNode_obs (l := l) :=
    Set.mem_insert _ _
  have hXQo : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  set Pc : ℝ := ((l : ℝ) ^ 2) ^ 2 * (12 * ((l : ℝ) ^ 2) ^ 4 * (Ch * ((l : ℝ) ^ 2) ^ Ah) ^ 2 *
    (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) / (((l : ℝ) ^ 2) ^ (-4 : ℝ)) ^ 2) with hPc
  set Pd : ℝ := 2 * (l : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) with hPd
  have hU : ∀ s t : Set (GridSpace (Site l) n Ωs), (gridMeasure P).real (s ∪ t) ≤
      (gridMeasure P).real s + (gridMeasure P).real t := fun s t => measureReal_union_le s t
  have hch : (gridMeasure P).real
      ((Ech (fun d => diagonal d.ν) Complex.re ∪ Ech (fun d => diagonal d.ν) Complex.im) ∪
        (Ech (fun d => analyticQ d.G d.β) Complex.re ∪ Ech (fun d => analyticQ d.G d.β) Complex.im)
        ∪
        (Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.re ∪
          Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.im)) ≤ 6 * Pc := by
    have a1 := hPch _ hXνo _ hre hre1
    have a2 := hPch _ hXνo _ him him1
    have a3 := hPch _ hXQo _ hre hre1
    have a4 := hPch _ hXQo _ him him1
    have a5 := hPch _ hXKo _ hre hre1
    have a6 := hPch _ hXKo _ him him1
    refine (hU _ _).trans ?_
    have b1 := (hU _ _).trans (add_le_add ((hU _ _).trans (add_le_add a1 a2))
      ((hU _ _).trans (add_le_add a3 a4)))
    have b2 := (hU (Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.re)
      (Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.im)).trans (add_le_add a5 a6)
    linarith
  have hdil : (gridMeasure P).real (Edil (Bs fun d => diagonal d.ν) ∪
      Edil (Bs fun d => analyticQ d.G d.β) ∪ ⋃ r ∈ Finset.range Nr, Edil (BK r)) ≤
      (2 + Nr) * Pd := by
    refine (hU _ _).trans ?_
    have b1 := (hU _ _).trans (add_le_add hPν hPQ)
    have b2 := (measureReal_biUnion_finset_le (μ := gridMeasure (ι := Site l) P) (Finset.range Nr)
      (fun r => Edil (BK r))).trans (Finset.sum_le_sum fun r _ => hPK r)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b2
    linarith
  have hNr7 : (Nr : ℝ) ≤ 7 * Real.log 𝔪 + 1 := by
    rw [hNr]
    push_cast
    have h1 := Nat.floor_le (mul_nonneg hCT.le (by linarith : (0 : ℝ) ≤ Real.log 𝔪))
    have h2 : CT * Real.log 𝔪 ≤ 7 * Real.log 𝔪 := mul_le_mul_of_nonneg_right hCT7 (by linarith)
    linarith
  have hB := cc_budget h𝔪64 hV𝔪 hVCL hγ hγ1 hmesh0 hmesh hC₁ hA₁ hCh hAh hDS h2048 h576 h16 rfl
    hNr7 hS2 hS32 hS20 hS320 hσ0 hlam2
  refine (hU _ _).trans ?_
  have c1 := (hU _ _).trans (add_le_add ((hU _ _).trans (add_le_add hPball hch)) hPcube)
  rw [hr₁, htc] at c1
  linarith

/-! ### The deterministic comparison off the failure events -/

set_option hygiene false
/-- The data of §13 at node `k` along the grid path. -/
local notation "§D[" k "]" => clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
  ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).getD 0)

/-- The function of the state near the root at node `k`. -/
local notation "§F[" X ";" k "]" => comparisonNode_fn E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ)) X
  ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).getD 0)

/-- The state at node `k`. -/
local notation "§P[" k "]" => ((gridX g (1 / 𝔪) k ω, gridTime g k) : (Site l → ℝ) × ℝ)

/-- The increment of the dilation primitive of `B` at node `j`. -/
local notation "§N[" B ";" j "]" => (Nm B (j + 1) ω - Nm B j ω)

set_option hygiene true

include hNm in
/-- The increment of the dilation primitive (13.14) [cl:primitive]. -/
private theorem cc_Nm_succ (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Nm B (j + 1) ω - Nm B j ω = ((boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) : ℝ) :
      ℂ) • ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω := by
  rw [hNm, hNm, Finset.sum_range_succ, add_sub_cancel_left]

include hNm in
private theorem cc_Nm_zero (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (ω : GridSpace (Site l) n Ωs) : Nm B 0 ω = 0 := by
  rw [hNm, Finset.sum_range_zero]

include hEball hr₁ hx₀ in
/-- Off the step-ball event, every step is inside the ball `‖ΔZ‖ + Δs < r₁` and the box
indicator of the dilation primitive equals one where the step variance is positive. -/
private theorem cc_ball {ω : GridSpace (Site l) n Ωs} (hω : ω ∉ Eball) {j : ℕ} (hj : j < n) :
    ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < r₁ ∧
      boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) =
        Real.sqrt (g.stepVarN (1 / 𝔪) j) := by
  have h1 : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < r₁ := by
    rw [hEball] at hω
    simp only [Set.mem_setOf_eq, not_exists, not_le] at hω
    have h := hω ⟨j, hj⟩
    rw [← gridTime_succ_sub g ⟨j, hj⟩] at h
    exact h
  refine ⟨h1, ?_⟩
  by_cases hv : Real.sqrt (g.stepVarN (1 / 𝔪) j) = 0
  · rw [hv, mul_zero]
  have hv0 : 0 < Real.sqrt (g.stepVarN (1 / 𝔪) j) :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
  have hb : boxInd x₀ (drawAt ω j) = 1 := by
    simp only [boxInd]
    rw [if_pos]
    intro y
    have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j := (cc_grid g (γ := 0) le_rfl).2.2.1 j
    have hZ := gridX_succ_sub g (1 / 𝔪) j hj ω
    have hy : |Real.sqrt (g.stepVarN (1 / 𝔪) j) * drawAt ω j y| < r₁ := by
      have := norm_le_pi_norm (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y
      rw [hZ, Real.norm_eq_abs] at this
      rw [hZ] at h1
      linarith
    rw [abs_mul, abs_of_pos hv0] at hy
    have hy' : |drawAt ω j y| ≤ r₁ * (Real.sqrt (g.stepVarN (1 / 𝔪) j))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hv0]
      linarith
    refine hy'.trans ?_
    rw [hx₀]
    have hr : 0 ≤ r₁ := (mul_nonneg hv0.le (abs_nonneg _)).trans hy.le
    exact Finset.single_le_sum (f := fun i => r₁ * (Real.sqrt (g.stepVarN (1 / 𝔪) i))⁻¹)
      (fun i _ => mul_nonneg hr (inv_nonneg.2 (Real.sqrt_nonneg _))) (Finset.mem_range.2 hj)
  rw [hb, one_mul]


include hEball hr₁ hx₀ hNm hBs hstep in
/-- One grid step from a good node `j` before the stop, off the step-ball event: the root
continues, and the increment of each tracked quantity is drift plus dilation increment plus the
second-order chaos term, up to a cubic error (the grid form of the differentials of §13.2). -/
private theorem cc_step {ω : GridSpace (Site l) n Ωs} (hω : ω ∉ Eball)
    {X : RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ comparisonNode_obs (l := l))
    {j : ℕ} (hjK : j < min (τ ω) n)
    (hg : comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j) :
    rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (j + 1) =
        some ((contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g (1 / 𝔪) (j + 1) ω, gridTime g (j + 1))
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).getD 0) ∧
      ∀ a b : Site l, ‖(X §D[j + 1] - X §D[j] -
          (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[X; j] §P[j] -
          §N[Bs X; j]) a b - ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
          ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ (comparisonStep_quad §F[X; j] §P[j] a b *ᵥ
            fun y => (drawAt ω j y : ℂ)) - (comparisonStep_quad §F[X; j] §P[j] a b).trace)‖ ≤
        C₁ * ((l : ℝ) ^ 2) ^ A₁ * (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
          (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
  have hjn : j < n := lt_of_lt_of_le hjK (min_le_right _ _)
  obtain ⟨hb1, hb2⟩ := cc_ball (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) hω hjn
  have hball : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    rw [← hr₁]; exact hb1
  obtain ⟨h1, h2⟩ := hstep ω j hjn hg hball
  refine ⟨h1, fun a b => ?_⟩
  have h := h2 X hX a b
  dsimp only at h
  have hN : (§N[Bs X; j]) a b = ∑ y, (((gridX g (1 / 𝔪) (j + 1) ω -
      gridX g (1 / 𝔪) j ω) y : ℝ) : ℂ) * comparisonStep_lin §F[X; j] §P[j] y a b := by
    rw [cc_Nm_succ hNm, hb2, gridX_succ_sub g (1 / 𝔪) j hjn ω]
    have hB : ∀ y, Bs X j y ω = comparisonStep_lin §F[X; j] §P[j] y := fun y => by
      rw [hBs, if_pos hjK]
      simp only [comparisonStep_linProc, if_pos hg]
    simp only [hB, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hN]
  exact h

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc in
/-- The time part of the cubic error budget: `∑_j Δs_j^{3/2} ≤ V^{−A₁−4}/C₁`. -/
private theorem cc_s32 :
    ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤ tc := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  obtain ⟨-, hmesh0, hΔ0, hΔmesh, hsb, -, hssum, -⟩ := cc_grid g (γ := 0) le_rfl
  set Ag : ℝ := 4 * (A₁ + Ah) + 2 * DS + 40 with hAg
  have hsq : Real.sqrt g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag / 2) := by
    rw [show -Ag / 2 = (-Ag) * (1 / 2) by ring, Real.rpow_mul hV0.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hmesh
  have h1 : ∀ j, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
      (gridTime g (j + 1) - gridTime g j) * Real.sqrt g.mesh := fun j => by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (hΔ0 j) (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hΔmesh j)) (hΔ0 j)
  have h2 : ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
      gridTime g n * Real.sqrt g.mesh := by
    rw [← hssum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => h1 j
  have h3 : gridTime g n ≤ (l : ℝ) ^ 2 := by
    have h7 : CT * Real.log 𝔪 ≤ 7 * Real.log 𝔪 := mul_le_mul_of_nonneg_right hCT7 (by linarith)
    have h6 : 𝔪 ^ (1 / 6 : ℝ) ≤ 𝔪 := by
      calc 𝔪 ^ (1 / 6 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 𝔪 := Real.rpow_one 𝔪
    linarith [(hsb n).2]
  have hC₁V : C₁ ≤ (l : ℝ) ^ 2 := by linarith
  have h4 : gridTime g n * Real.sqrt g.mesh ≤ (l : ℝ) ^ 2 * ((l : ℝ) ^ 2) ^ (-Ag / 2) :=
    mul_le_mul h3 hsq (Real.sqrt_nonneg _) hV0.le
  refine h2.trans (h4.trans ?_)
  rw [htc, le_div_iff₀ (by linarith)]
  calc (l : ℝ) ^ 2 * ((l : ℝ) ^ 2) ^ (-Ag / 2) * C₁ ≤
        (l : ℝ) ^ 2 * ((l : ℝ) ^ 2) ^ (-Ag / 2) * (l : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hC₁V (by positivity)
    _ = ((l : ℝ) ^ 2) ^ ((1 : ℝ) + -Ag / 2 + 1) := by
        rw [Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_one]
    _ ≤ ((l : ℝ) ^ 2) ^ (-A₁ - 4) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc hEcube in
/-- The cubic error budget of the grid step expansion of §13.2 off the cubic event:
`C₁V^{A₁} ∑_j (‖ΔZ_j‖³ + Δs_j^{3/2}) ≤ 2V^{−4}`. -/
private theorem cc_cube {ω : GridSpace (Site l) n Ωs} (hω : ω ∉ Ecube) (k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ Finset.range k, C₁ * ((l : ℝ) ^ 2) ^ A₁ *
      (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
        (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) ≤ 2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨-, -, hΔ0, -, -, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hc : ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 ≤ tc := by
    rw [hEcube] at hω
    simp only [Set.mem_ofPred_eq, not_le] at hω
    exact hω.le
  have hs := cc_s32 (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7) (hDS := hDS)
    (hC₁ := hC₁) (hA₁ := hA₁) (hAh := hAh) (h16 := h16) (hT := hT) (hmesh := hmesh)
    (hlog7 := hlog7) (hΛ1 := hΛ1) (htc := htc)
  have hsub : ∑ j ∈ Finset.range k, (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
      (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) ≤
      ∑ j ∈ Finset.range n, (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
      (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk) fun j _ _ =>
      add_nonneg (by positivity) (Real.rpow_nonneg (hΔ0 j) _)
  rw [← Finset.mul_sum]
  have hsub' : ∑ j ∈ Finset.range k, (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
      (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) ≤ tc + tc := by
    refine hsub.trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add hc hs
  have htc' : C₁ * ((l : ℝ) ^ 2) ^ A₁ * tc = ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
    rw [htc, mul_div_assoc', mul_comm C₁, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hC₁0.ne',
      ← Real.rpow_add hV0]
    ring_nf
  refine (mul_le_mul_of_nonneg_left hsub' (by positivity)).trans (le_of_eq ?_)
  rw [mul_add, htc']
  ring

include hEch hHs in
/-- Off the two chaos events of `X`, the partial sums of the second-order terms of
the grid step expansion of §13.2 before the stop are at most `V^{−4}` entrywise. -/
private theorem cc_chaos {ω : GridSpace (Site l) n Ωs} {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hre : ω ∉ Ech X Complex.re) (him : ω ∉ Ech X Complex.im) {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j) (a b : Site l)
    (k' : ℕ) (hk' : k' ≤ k) :
    ‖∑ j ∈ Finset.range k', ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
        ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ (comparisonStep_quad §F[X; j] §P[j] a b *ᵥ
          fun y => (drawAt ω j y : ℂ)) - (comparisonStep_quad §F[X; j] §P[j] a b).trace)‖ ≤
      ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
  have hkn : k' ≤ n := hk'.trans (hk.trans (min_le_right _ _))
  have hH : ∀ pt : ℂ → ℝ, ∀ j < k', Hs X pt a b j ω =
      (comparisonStep_quad §F[X; j] §P[j] a b).map pt := fun pt j hj => by
    rw [hHs, if_pos (lt_of_lt_of_le hj (hk'.trans hk))]
    simp only [comparisonStep_quadProc, if_pos (hg j (lt_of_lt_of_le hj hk'))]
  have hb : ∀ pt : ℂ → ℝ, ω ∉ Ech X pt → |∑ j ∈ Finset.range k', g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ ((comparisonStep_quad §F[X; j] §P[j] a b).map pt *ᵥ drawAt ω j) -
        Matrix.trace ((comparisonStep_quad §F[X; j] §P[j] a b).map pt))| <
      ((l : ℝ) ^ 2) ^ (-4 : ℝ) := fun pt hω => by
    rw [hEch] at hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
    have h := hω a b k' hkn
    rwa [Finset.sum_congr rfl fun j hj => by rw [hH pt j (Finset.mem_range.1 hj)]] at h
  have h1 := hb _ hre
  have h2 := hb _ him
  refine (cc_norm_le_re_im _).trans ?_
  rw [Complex.re_sum, Complex.im_sum]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, cc_re_quad, cc_im_quad]
  have e : ∀ pt : ℂ → ℝ, ∑ j ∈ Finset.range k', g.stepVarN (1 / 𝔪) j / 2 *
      (drawAt ω j ⬝ᵥ ((comparisonStep_quad §F[X; j] §P[j] a b).map pt *ᵥ drawAt ω j) -
        Matrix.trace ((comparisonStep_quad §F[X; j] §P[j] a b).map pt)) =
      (∑ j ∈ Finset.range k', g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ ((comparisonStep_quad §F[X; j] §P[j] a b).map pt *ᵥ drawAt ω j) -
        Matrix.trace ((comparisonStep_quad §F[X; j] §P[j] a b).map pt))) / 2 := fun pt => by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, e, abs_div, abs_div, abs_two]
  linarith

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc hEcube hEch hHs hEball hr₁
  hx₀ hNm hBs hstep in
/-- The remainders of the grid step expansion of §13.2 after drift and dilation increment, summed
before the stop with the weights `∏_{j<i<k}(1 − Δ_i)`, are at most `4V^{−4}` entrywise. -/
private theorem cc_rem {ω : GridSpace (Site l) n Ωs} (hb : ω ∉ Eball) (hc : ω ∉ Ecube)
    {X : RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ comparisonNode_obs (l := l))
    (hre : ω ∉ Ech X Complex.re) (him : ω ∉ Ech X Complex.im) {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j)
    {Δ : ℕ → ℝ} (hΔ0 : ∀ i, 0 ≤ Δ i) (hΔ1 : ∀ i, Δ i ≤ 1) (a b : Site l) :
    ‖(∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ioo j k, (1 - Δ i) : ℝ) : ℂ) •
      (X §D[j + 1] - X §D[j] -
          (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[X; j] §P[j] -
          §N[Bs X; j])) a b‖ ≤ 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
  set Qd : ℕ → ℂ := fun j => ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
    ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ (comparisonStep_quad §F[X; j] §P[j] a b *ᵥ
      fun y => (drawAt ω j y : ℂ)) - (comparisonStep_quad §F[X; j] §P[j] a b).trace) with hQd
  set R : ℕ → ℂ := fun j => (X §D[j + 1] - X §D[j] -
    (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[X; j] §P[j] -
    §N[Bs X; j]) a b with hR
  set π : ℕ → ℝ := fun j => ∏ i ∈ Finset.Ioo j k, (1 - Δ i) with hπ
  obtain ⟨hπ0, hπ1, -⟩ := cc_pi_facts hΔ0 hΔ1 k
  have e : (∑ j ∈ Finset.range k, ((π j : ℝ) : ℂ) •
      (X §D[j + 1] - X §D[j] -
          (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[X; j] §P[j] -
          §N[Bs X; j])) a b = (∑ j ∈ Finset.range k, ((π j : ℝ) : ℂ) * (R j - Qd j)) +
      ∑ j ∈ Finset.range k, ((π j : ℝ) : ℂ) * (Qd j) := by
    rw [Matrix.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, hR]
    ring
  rw [e]
  have h1 : ‖∑ j ∈ Finset.range k, ((π j : ℝ) : ℂ) * (R j - Qd j)‖ ≤
      2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (cc_cube (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7)
      (hDS := hDS) (hC₁ := hC₁) (hA₁ := hA₁) (hAh := hAh) (h16 := h16) (hT := hT)
      (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1) (htc := htc) (hEcube := hEcube) hc k
      (hk.trans (min_le_right _ _)))
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk := Finset.mem_range.1 hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hπ0 j)]
    have hs := (cc_step (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) (hNm := hNm) (hBs := hBs)
      (hstep := hstep) hb hX (lt_of_lt_of_le hjk hk) (hg j hjk)).2 a b
    have hn : 0 ≤ ‖R j - Qd j‖ := norm_nonneg _
    calc π j * ‖R j - Qd j‖ ≤ 1 * ‖R j - Qd j‖ := mul_le_mul_of_nonneg_right (hπ1 j) hn
      _ = ‖R j - Qd j‖ := one_mul _
      _ ≤ _ := hs
  have h2 : ‖∑ j ∈ Finset.range k, ((π j : ℝ) : ℂ) * (Qd j)‖ ≤ 2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
    have h := cc_abel_C hΔ0 hΔ1 (fun k' => ∑ j ∈ Finset.range k', Qd j) (Finset.sum_range_zero _) k
      (fun k' hk' => cc_chaos (hEch := hEch) (hHs := hHs) hre him hk hg a b k' hk')
    simp only [Finset.sum_range_succ_sub_sum] at h
    exact h
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) + 2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := add_le_add h1 h2
    _ = 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by ring

include hEdil hlam hbM h𝔪64 hΛ1 in
/-- Off the dilation event of `B`, the dilation primitive (13.14) [cl:primitive] has operator
norm at most `λ` at every node. -/
private theorem cc_dil {B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∉ Edil B) {k : ℕ} (hk : k ≤ n) :
    OpNormLe (Nm B k ω) lam := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  refine cc_op_of_unit hlam0 fun w hw => ?_
  rw [hEdil] at hω
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
  exact (hω k hk w hw).le

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc hEcube hEch hHs hEball hr₁
  hx₀ hNm hBs hstep in
/-- The telescoped grid step expansion of §13.2: `X_k − X_0 − ∑_j Δs_j 𝒢X_j − 𝔐_k` is at most
`4V^{−4}` entrywise before the stop. -/
private theorem cc_tel {ω : GridSpace (Site l) n Ωs} (hb : ω ∉ Eball) (hc : ω ∉ Ecube)
    {X : RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ comparisonNode_obs (l := l))
    (hre : ω ∉ Ech X Complex.re) (him : ω ∉ Ech X Complex.im) {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j) (a b : Site l) :
    ‖(X §D[k] - X §D[0] - (∑ j ∈ Finset.range k,
      (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[X; j] §P[j]) -
      Nm (Bs X) k ω) a b‖ ≤ 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
  have h := cc_rem (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7)
      (hDS := hDS) (hC₁ := hC₁) (hA₁ := hA₁) (hAh := hAh) (h16 := h16) (hT := hT)
      (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1) (htc := htc) (hEcube := hEcube)
      (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) (hNm := hNm)
      (hBs := hBs) (hstep := hstep) hb hc hX hre him hk hg (Δ := fun _ => 0) (fun _ => le_rfl)
      (fun _ => zero_le_one) a b
  simp only [sub_zero, Finset.prod_const_one, Complex.ofReal_one, one_smul] at h
  have e : ∑ j ∈ Finset.range k, (X §D[j + 1] - X §D[j] -
      (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[X; j] §P[j] -
      (Nm (Bs X) (j + 1) ω - Nm (Bs X) j ω)) = X §D[k] - X §D[0] - (∑ j ∈ Finset.range k,
      (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[X; j] §P[j]) -
      Nm (Bs X) k ω := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j => X §D[j]), Finset.sum_range_sub (fun j => Nm (Bs X) j ω),
      cc_Nm_zero hNm, sub_zero]
  rw [← e]
  exact h

include hint in
/-- The drift integral of (13.7) [cl:integrals] bounds `∑_j Δs_j ‖v_j‖_∞` before the stop. -/
private theorem cc_vsum {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k ≤ min (τ ω) n) :
    ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * supNorm (§D[j]).v ≤ dM := by
  refine le_trans ?_ (hint ω k hk).1
  simp only [comparisonInts]
  obtain ⟨-, -, hΔ0, -, -, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (hΔ0 j)

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc hEcube hEch hHs hEball hr₁
  hx₀ hNm hBs hstep hEdil hlam hbM hint hdrift in
/-- The field part of (13.3) [cl:comparison]: off the failure events, before the stop and while
the nodes are good, `|ν_k(x)/Y − m/Y| ≤ 2d_M + λ + 4V^{−4}`. -/
private theorem cc_field {ω : GridSpace (Site l) n Ωs} (hb : ω ∉ Eball) (hc : ω ∉ Ecube)
    (hre : ω ∉ Ech (fun d => diagonal d.ν) Complex.re)
    (him : ω ∉ Ech (fun d => diagonal d.ν) Complex.im)
    (hd : ω ∉ Edil (Bs fun d => diagonal d.ν)) {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j)
    (h0 : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0).getD 0 = fun _ => m) (x : Site l) :
    ‖(§D[k]).ν x - m / (m.im : ℂ)‖ ≤ 2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
  have hX : (fun d : RespData l => diagonal d.ν) ∈ comparisonNode_obs (l := l) :=
    Set.mem_insert _ _
  have ht := cc_tel (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7)
      (hDS := hDS) (hC₁ := hC₁) (hA₁ := hA₁) (hAh := hAh) (h16 := h16) (hT := hT)
      (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1) (htc := htc) (hEcube := hEcube)
      (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) (hNm := hNm)
      (hBs := hBs) (hstep := hstep) hb hc hX hre him hk hg x x
  have hN := cc_entry_op (by rw [hlam]; positivity) (cc_dil (hEdil := hEdil) (hlam := hlam)
    (hbM := hbM) (h𝔪64 := h𝔪64) (hΛ1 := hΛ1) hd (hk.trans (min_le_right _ _))) x x
  obtain ⟨-, -, hΔ0, -, hsb, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hG : ‖(∑ j ∈ Finset.range k, (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) •
      genM (1 / 𝔪) §F[fun d : RespData l => diagonal d.ν; j] §P[j]) x x‖ ≤ 2 * dM := by
    rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hv := cc_vsum (hint := hint) hk
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv zero_le_two).trans_eq' (Finset.mul_sum _ _ _))
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk := Finset.mem_range.1 hj
    have hd := (hdrift §P[j] ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)
      (hsb j).1 ((hsb j).2.trans hT) (hg j hjk).2).1 x
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hΔ0 j)]
    calc _ ≤ (gridTime g (j + 1) - gridTime g j) * (2 * supNorm (§D[j]).v) :=
          mul_le_mul_of_nonneg_left hd (hΔ0 j)
      _ = 2 * ((gridTime g (j + 1) - gridTime g j) * supNorm (§D[j]).v) := by ring
  have e0 : (§D[0]).ν x = m / (m.im : ℂ) := by simp only [clData, h0]
  have e : (§D[k]).ν x - m / (m.im : ℂ) = ((fun d : RespData l => diagonal d.ν) §D[k] -
      (fun d : RespData l => diagonal d.ν) §D[0] - (∑ j ∈ Finset.range k,
      (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) •
        genM (1 / 𝔪) §F[fun d : RespData l => diagonal d.ν; j] §P[j]) -
      Nm (Bs fun d => diagonal d.ν) k ω) x x +
      (∑ j ∈ Finset.range k, (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) •
        genM (1 / 𝔪) §F[fun d : RespData l => diagonal d.ν; j] §P[j]) x x +
      Nm (Bs fun d => diagonal d.ν) k ω x x := by
    simp only [Matrix.sub_apply, diagonal_apply_eq, e0]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hN).trans ?_
  linarith

set_option hygiene false
/-- The data of §13 at the origin. -/
local notation "§D0" => clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)

/-- `Q` at node `k`. -/
local notation "§Q[" k "]" => analyticQ (§D[k]).G (§D[k]).β

/-- The reference `Q̄` of (13.1) at node `k`. -/
local notation "§B[" k "]" => refQ (analyticQ (§D0).G (§D0).β) (gridTime g k)
set_option hygiene true

include hT hfix in
/-- At a good node the tracked function of the state at the node is the tracked quantity of the
node's data. -/
private theorem cc_Fp {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hg : comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) : §F[X; j] §P[j] = X §D[j] := by
  obtain ⟨-, -, -, -, hsb, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  simp only [comparisonNode_fn]
  rw [hfix §P[j] _ (hsb j).1 ((hsb j).2.trans hT) hg.2]

/-- The data at the first node are the data at the origin. -/
private theorem cc_D0 {ω : GridSpace (Site l) n Ωs}
    (h0 : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0).getD 0 = fun _ => m) :
    §D[0] = §D0 := by
  obtain ⟨hs0, -, -, -, -, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hx : gridX g (1 / 𝔪) 0 ω = 0 := by
    funext x
    simp [gridX]
  rw [h0, hx, hs0]

include hT hfix hdrift hint hC₂ hY h𝔪64 in
/-- The drift defect of `Q` of (13.12) [cl:analytic] summed before the stop:
`∑_j Δs_j ‖𝒢Q_j − (−Q_j + Q_j²)‖ ≤ C₂(d_M + b_M)`, with any weights in `[0, 1]`. -/
private theorem cc_driftQ {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j)
    (π : ℕ → ℝ) (hπ0 : ∀ j, 0 ≤ π j) (hπ1 : ∀ j, π j ≤ 1) :
    OpNormLe (∑ j ∈ Finset.range k, ((π j : ℝ) : ℂ) •
      ((((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) •
        (genM (1 / 𝔪) §F[fun d : RespData l => analyticQ d.G d.β; j] §P[j] -
          (-§Q[j] + §Q[j] * §Q[j])))) (C₂ * (dM + bM)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨-, -, hΔ0, -, hsb, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hε : ∀ j, 0 ≤ (§D[j]).J 0 / (§D[j]).m := fun j =>
    cc_eps_nonneg (l := l) (E := E) (by positivity) hY _ _
  have hsn : ∀ j, 0 ≤ supNorm (§D[j]).v := fun j => Real.iSup_nonneg fun _ => norm_nonneg _
  set t : ℕ → ℝ := fun j => (gridTime g (j + 1) - gridTime g j) * (C₂ * (supNorm (§D[j]).v +
    Real.sqrt ((§D[j]).J 0 / (§D[j]).m) + (§D[j]).J 0 / (§D[j]).m)) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => by
    have := hε j; have := hsn j; have := hΔ0 j
    simp only [ht]; positivity
  have hop := cc_op_sum (Finset.range k) _ t (fun j _ => ht0 j) fun j hj => by
    have hjk := Finset.mem_range.1 hj
    have hd := (hdrift §P[j] ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)
      (hsb j).1 ((hsb j).2.trans hT) (hg j hjk).2).2.2.1
    rw [cc_Fp (hT := hT) (hfix := hfix) (hg j hjk)] at hd
    have h2 := cc_op_smul (((π j : ℝ) : ℂ)) (cc_op_smul
      (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) hd)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hπ0 j), abs_of_nonneg (hΔ0 j)] at h2
    refine cc_op_mono (mul_nonneg (hπ0 j) (ht0 j)) ?_ h2
    calc π j * ((gridTime g (j + 1) - gridTime g j) * _) ≤
        1 * ((gridTime g (j + 1) - gridTime g j) * _) :=
          mul_le_mul_of_nonneg_right (hπ1 j) (ht0 j)
      _ = t j := one_mul _
  refine cc_op_mono (Finset.sum_nonneg fun j _ => ht0 j) ?_ hop
  have h1 := (hint ω k hk).1
  have h2 := (hint ω k hk).2
  simp only [comparisonInts] at h1 h2
  have e : ∑ j ∈ Finset.range k, t j = C₂ * ((∑ j ∈ Finset.range k,
      (gridTime g (j + 1) - gridTime g j) * (Real.sqrt ((§D[j]).J 0 / (§D[j]).m) +
        supNorm (§D[j]).v)) + ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          ((§D[j]).J 0 / (§D[j]).m)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [ht]; ring
  have h3 : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
      ((§D[j]).J 0 / (§D[j]).m) ≤ bM := le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (hε j) _)) (hΔ0 j)) h2
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h3) hC₂.le

include hmult hLq hcg h𝔪64 hV𝔪 hDS hA₁ hAh hmesh hT hCT7 hΛ1 hlog7 in
/-- The discretization error of the reference `Q̄` of (13.1) along the grid, summed with any
weights in `[0, 1]`: at most `V^{−3}`. -/
private theorem cc_discQ {k : ℕ} (π : ℕ → ℝ) (hπ0 : ∀ j, 0 ≤ π j) (hπ1 : ∀ j, π j ≤ 1) :
    OpNormLe (∑ j ∈ Finset.range k, ((π j : ℝ) : ℂ) • (§B[j + 1] - §B[j] -
      (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • (-§B[j] + §B[j] * §B[j])))
      (((l : ℝ) ^ 2) ^ (-3 : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hc : 0 < min 1 cg := lt_min one_pos hcg
  obtain ⟨-, hmesh0, hΔ0, hΔmesh, hsb, -, hssum, -⟩ := cc_grid g (γ := 0) le_rfl
  set q : ℝ := 1 / min 1 cg with hq
  have hq0 : 0 ≤ q := by positivity
  set L : ℝ := (l : ℝ) ^ 2 * ((1 + 2 * q) * ((l : ℝ) ^ 2 * (q + q ^ 2))) with hL
  have hL0 : 0 ≤ L := by positivity
  have hf : ∀ u : ℝ, 0 ≤ u → OpNormLe (refQ (analyticQ (§D0).G (§D0).β) u) q := fun u hu => by
    refine cc_op_mono (by positivity) ?_ (hmult u hu).2.1
    rw [hq, div_le_div_iff_of_pos_right hc]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hd := cc_refQ_deriv (hmult 0 le_rfl).1
  set t : ℕ → ℝ := fun j => L * (gridTime g (j + 1) - gridTime g j) *
    (gridTime g (j + 1) - gridTime g j) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => by have := hΔ0 j; simp only [ht]; positivity
  have hop := cc_op_sum (Finset.range k) _ t (fun j _ => ht0 j) fun j _ => by
    have h := cc_disc hq0 (hsb j).1 (hΔ0 j) hf hd
    rw [add_sub_cancel] at h
    have h2 := cc_op_smul (((π j : ℝ) : ℂ)) h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hπ0 j)] at h2
    have e : (l : ℝ) ^ 2 * ((1 + 2 * q) * ((l : ℝ) ^ 2 * (q + q ^ 2)) *
        (gridTime g (j + 1) - gridTime g j) * (gridTime g (j + 1) - gridTime g j)) = t j := by
      simp only [ht, hL]; ring
    rw [e] at h2
    refine cc_op_mono (mul_nonneg (hπ0 j) (ht0 j)) ?_ h2
    calc π j * t j ≤ 1 * t j := mul_le_mul_of_nonneg_right (hπ1 j) (ht0 j)
      _ = t j := one_mul _
  refine cc_op_mono (Finset.sum_nonneg fun j _ => ht0 j) ?_ hop
  -- `∑ t_j ≤ L δ_g s_k ≤ V^{−3}`
  have h1 : ∑ j ∈ Finset.range k, t j ≤ L * g.mesh * gridTime g k := by
    rw [← hssum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc t j = (L * (gridTime g (j + 1) - gridTime g j)) * (gridTime g (j + 1) - gridTime g j) :=
          rfl
      _ ≤ (L * (gridTime g (j + 1) - gridTime g j)) * g.mesh :=
          mul_le_mul_of_nonneg_left (hΔmesh j) (mul_nonneg hL0 (hΔ0 j))
      _ = L * g.mesh * (gridTime g (j + 1) - gridTime g j) := by ring
  have hsk : gridTime g k ≤ (l : ℝ) ^ 2 := by
    have h7 : CT * Real.log 𝔪 ≤ 7 * Real.log 𝔪 := mul_le_mul_of_nonneg_right hCT7 (by linarith)
    have h6 : 𝔪 ^ (1 / 6 : ℝ) ≤ 𝔪 := by
      calc 𝔪 ^ (1 / 6 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 𝔪 := Real.rpow_one 𝔪
    linarith [(hsb k).2]
  have hLV : L ≤ ((l : ℝ) ^ 2) ^ 3 := by
    have hLq' : (1 + 2 * q) * (q + q ^ 2) ≤ (l : ℝ) ^ 2 := by
      have : (1 + 2 * q) * (q + q ^ 2) ≤ 𝔪 / 16 := by rw [hq]; linarith
      linarith
    calc L = ((l : ℝ) ^ 2) ^ 2 * ((1 + 2 * q) * (q + q ^ 2)) := by simp only [hL]; ring
      _ ≤ ((l : ℝ) ^ 2) ^ 2 * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hLq' (by positivity)
      _ = ((l : ℝ) ^ 2) ^ 3 := by ring
  have hm : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-7 : ℝ) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  refine h1.trans ?_
  calc L * g.mesh * gridTime g k ≤ ((l : ℝ) ^ 2) ^ 3 * ((l : ℝ) ^ 2) ^ (-7 : ℝ) * (l : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul hLV hm hmesh0 (by positivity)) hsk (hsb k).1 (by positivity)
    _ = ((l : ℝ) ^ 2) ^ (3 : ℝ) * ((l : ℝ) ^ 2) ^ (-7 : ℝ) * ((l : ℝ) ^ 2) ^ (1 : ℝ) := by
        rw [Real.rpow_one, ← Real.rpow_natCast]; norm_num
    _ = ((l : ℝ) ^ 2) ^ ((3 : ℝ) + -7 + 1) := by rw [Real.rpow_add hV0, Real.rpow_add hV0]
    _ = ((l : ℝ) ^ 2) ^ (-3 : ℝ) := by norm_num

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc hEcube hEch hHs hEball hr₁
  hx₀ hNm hBs hstep hEdil hlam hbM hint hdrift hfix hmult hLq hcg hC₂ hY hdM in
/-- The `Q` part of (13.3) [cl:comparison] by the discrete Duhamel–Grönwall argument of §13.2
for (13.12) [cl:analytic]: if the bound
`‖Q_j − Q̄_{s_j}‖ ≤ (8/7)(2λ + ε_Q)∏_{i<j}(1 + (16/7)Δs_i e^{−s_i}/c)`,
`ε_Q = C₂(d_M + b_M) + 5V^{−3}`, holds at the earlier nodes and its value at `k` is at most `1/8`,
it holds at `k`. -/
private theorem cc_Q {ω : GridSpace (Site l) n Ωs} (hb : ω ∉ Eball) (hc : ω ∉ Ecube)
    (hre : ω ∉ Ech (fun d => analyticQ d.G d.β) Complex.re)
    (him : ω ∉ Ech (fun d => analyticQ d.G d.β) Complex.im)
    (hd : ω ∉ Edil (Bs fun d => analyticQ d.G d.β)) {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j)
    (h0 : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0).getD 0 = fun _ => m)
    (hIH : ∀ j < k, OpNormLe (§Q[j] - §B[j]) (8 / 7 * (2 * lam + (C₂ * (dM + bM) +
      5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) * ∏ i ∈ Finset.range j, (1 + 8 / 7 * (2 *
        (gridTime g (i + 1) - gridTime g i) * (Real.exp (-gridTime g i) / min 1 cg)))))
    (hsmall : 8 / 7 * (2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) *
      ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg))) ≤ 1 / 8) :
    OpNormLe (§Q[k] - §B[k]) (8 / 7 * (2 * lam + (C₂ * (dM + bM) +
      5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) * ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 *
        (gridTime g (i + 1) - gridTime g i) * (Real.exp (-gridTime g i) / min 1 cg)))) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  obtain ⟨hs0, hmesh0, hΔ0, hΔmesh, hsb, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hΔ1 : ∀ j, gridTime g (j + 1) - gridTime g j ≤ 1 := fun j =>
    (hΔmesh j).trans (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)))
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hX : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hdb : 0 ≤ C₂ * (dM + bM) := mul_nonneg hC₂.le (add_nonneg hdM hbM)
  have hεQ : 0 ≤ C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) := add_nonneg hdb (by positivity)
  set G : ℕ → Matrix (Site l) (Site l) ℂ := fun j =>
    genM (1 / 𝔪) §F[fun d : RespData l => analyticQ d.G d.β; j] §P[j] with hG
  set N : ℕ → Matrix (Site l) (Site l) ℂ := fun j => Nm (Bs fun d => analyticQ d.G d.β) j ω
    with hN
  set Δ : ℕ → ℝ := fun j => gridTime g (j + 1) - gridTime g j with hΔ
  set Rem : ℕ → Matrix (Site l) (Site l) ℂ := fun j => §Q[j + 1] - §Q[j] -
    ((Δ j : ℝ) : ℂ) • G j - (N (j + 1) - N j) with hRem
  set Rb : ℕ → Matrix (Site l) (Site l) ℂ := fun j => §B[j + 1] - §B[j] -
    ((Δ j : ℝ) : ℂ) • (-§B[j] + §B[j] * §B[j]) with hRb
  set R : ℕ → Matrix (Site l) (Site l) ℂ := fun j => §Q[j + 1] - §Q[j] -
    ((Δ j : ℝ) : ℂ) • (-§Q[j] + §Q[j] * §Q[j]) - (N (j + 1) - N j) with hR
  have hER : ∀ j, R j - Rb j = Rem j + ((Δ j : ℝ) : ℂ) • (G j - (-§Q[j] + §Q[j] * §Q[j])) -
      Rb j := fun j => by
    simp only [hR, hRem, smul_sub]
    abel
  refine cc_Qstep (D := fun j => §Q[j] - §B[j]) (Qb := fun j => §B[j]) (N := N)
    (Er := fun j => R j - Rb j) (Δ := Δ) (q := fun j => Real.exp (-gridTime g j) / min 1 cg)
    hΔ0 hΔ1 (fun j => by positivity) hlam0 hεQ ?_ ?_ ?_ ?_ ?_ hIH hsmall
  · -- the first node
    show §Q[0] - §B[0] = 0
    rw [cc_D0 h0, hs0]
    simp [refQ]
  · intro j _
    exact cc_Drec (Δ j) (by simp only [hR]; abel) (by simp only [hRb]; abel)
  · intro j _
    exact (hmult _ (hsb j).1).2.1
  · exact cc_abel_op hΔ0 hΔ1 N (cc_Nm_zero hNm _ ω) hlam0 k fun j hj =>
      cc_dil (hEdil := hEdil) (hlam := hlam) (hbM := hbM) (h𝔪64 := h𝔪64) (hΛ1 := hΛ1) hd
        (hj.trans (hk.trans (min_le_right _ _)))
  · -- the remainders
    obtain ⟨hπ0, hπ1, -⟩ := cc_pi_facts hΔ0 hΔ1 k
    have e : ∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ioo j k, (1 - Δ i) : ℝ) : ℂ) • (R j - Rb j) =
        (∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ioo j k, (1 - Δ i) : ℝ) : ℂ) • Rem j) +
        (∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ioo j k, (1 - Δ i) : ℝ) : ℂ) •
          (((Δ j : ℝ) : ℂ) • (G j - (-§Q[j] + §Q[j] * §Q[j])))) -
        ∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ioo j k, (1 - Δ i) : ℝ) : ℂ) • Rb j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hER, smul_sub, smul_add]
    rw [e]
    have h1 : OpNormLe (∑ j ∈ Finset.range k, ((∏ i ∈ Finset.Ioo j k, (1 - Δ i) : ℝ) : ℂ) •
        Rem j) ((l : ℝ) ^ 2 * (4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ))) :=
      cc_op_entry fun a b => cc_rem (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7)
        (hDS := hDS) (hC₁ := hC₁) (hA₁ := hA₁) (hAh := hAh) (h16 := h16) (hT := hT)
        (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1) (htc := htc) (hEcube := hEcube)
        (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) (hNm := hNm)
        (hBs := hBs) (hstep := hstep) hb hc hX hre him hk hg hΔ0 hΔ1 a b
    have h2 := cc_driftQ (hT := hT) (hfix := hfix) (hdrift := hdrift) (hint := hint) (hC₂ := hC₂)
      (hY := hY) (h𝔪64 := h𝔪64) hk hg _ hπ0 hπ1
    have h3 := cc_discQ (hmult := hmult) (hLq := hLq) (hcg := hcg) (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪)
      (hDS := hDS) (hA₁ := hA₁) (hAh := hAh) (hmesh := hmesh) (hT := hT) (hCT7 := hCT7)
      (hΛ1 := hΛ1) (hlog7 := hlog7) (k := k) _ hπ0 hπ1
    have h4 := cc_op_sub (add_nonneg (by positivity) hdb) (by positivity)
      (cc_op_add (by positivity) hdb h1 h2) h3
    have e2 : (l : ℝ) ^ 2 * (4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) = 4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_one_add' hV0.le (by norm_num)]
      norm_num
    rw [e2] at h4
    refine cc_op_mono (add_nonneg (add_nonneg (by positivity) hdb) (by positivity))
      (le_of_eq ?_) h4
    ring

/-- The real-part form `f·(Re M)f` is additive. -/
private theorem cc_Φ_add (A B : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A + B).map Complex.re *ᵥ f) =
      f ⬝ᵥ (A.map Complex.re *ᵥ f) + f ⬝ᵥ (B.map Complex.re *ᵥ f) := by
  rw [show (A + B).map Complex.re = A.map Complex.re + B.map Complex.re by ext; simp,
    add_mulVec, dotProduct_add]

/-- The real-part form `f·(Re M)f` is subtractive. -/
private theorem cc_Φ_sub (A B : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A - B).map Complex.re *ᵥ f) =
      f ⬝ᵥ (A.map Complex.re *ᵥ f) - f ⬝ᵥ (B.map Complex.re *ᵥ f) := by
  rw [show (A - B).map Complex.re = A.map Complex.re - B.map Complex.re by ext; simp,
    sub_mulVec, dotProduct_sub]

/-- The real-part form `f·(Re M)f` is real-homogeneous. -/
private theorem cc_Φ_smul (r : ℝ) (A : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ (((r : ℂ) • A).map Complex.re *ᵥ f) = r * f ⬝ᵥ (A.map Complex.re *ᵥ f) := by
  rw [show ((r : ℂ) • A).map Complex.re = r • A.map Complex.re by ext; simp,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The real-part form `f·(Re M)f` commutes with finite sums. -/
private theorem cc_Φ_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℝ) :
    f ⬝ᵥ ((∑ i ∈ s, A i).map Complex.re *ᵥ f) = ∑ i ∈ s, f ⬝ᵥ ((A i).map Complex.re *ᵥ f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cc_Φ_add, ih]

omit [NeZero l] in
/-- The real part of a real matrix cast to `ℂ`. -/
private theorem cc_re_ofReal (A : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)).map Complex.re = A := by
  ext; simp

include hNm hBK hSW hEdil hlam hbM h𝔪64 hΛ1 hNr hT hCT hcg hm hgap in
/-- The dilation primitive of `𝒦` against `U_{s_k}` (13.14) [cl:primitive]: off the dilation
events of `W_r 𝒦 W_r`, `|f·(Re 𝔐^𝒦_k)f| ≤ C_U λ f·U_{s_k}f` on the range of `Π₀`, with
`C_U = 1 + 4(e − 1)`. -/
private theorem cc_mgK {ω : GridSpace (Site l) n Ωs}
    (hd : ω ∉ ⋃ r ∈ Finset.range Nr, Edil (BK r)) {k : ℕ} (hk : k ≤ n)
    (f : Site l → ℝ) (hf : offConst *ᵥ f = f) :
    |f ⬝ᵥ ((Nm (Bs fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) k ω).map Complex.re *ᵥ f)| ≤
      (1 + 4 * (Real.exp 1 - 1)) * lam *
        (f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k) *ᵥ f)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  obtain ⟨-, -, -, -, hsb, hsmono, -, -⟩ := cc_grid g (γ := 0) le_rfl
  set r : ℕ := ⌊gridTime g k⌋₊ with hr
  have hr1 : (r : ℝ) ≤ gridTime g k := Nat.floor_le (hsb k).1
  have hr2 : gridTime g k < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrN : r ∈ Finset.range Nr := by
    rw [Finset.mem_range, hNr, Nat.lt_succ_iff]
    exact Nat.floor_le_floor ((hsb k).2.trans hT)
  have hdr : ω ∉ Edil (BK r) := fun h => hd (Set.mem_biUnion hrN h)
  have hop := cc_dil (hEdil := hEdil) (hlam := hlam) (hbM := hbM) (h𝔪64 := h𝔪64) (hΛ1 := hΛ1)
    hdr hk
  set Nk := Nm (Bs fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) k ω with hNk
  have e : Nm (BK r) k ω = (WR r * Nk.map Complex.re * WR r).map fun t => (t : ℂ) := by
    rw [hNk, hNm, hNm, cc_re_comb, cc_sand_comb, ← cc_ofReal_comb]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hBK, if_pos ((hsmono j k (Finset.mem_range.1 hj).le).trans hr2.le)]
  rw [e] at hop
  have hform := cc_form_of_op hlam0 hop (SR r *ᵥ f)
  obtain ⟨hS, hW, hSS, -, hSW', -, -⟩ := hSW r
  have hWS : WR r * SR r = offConst := by
    have := congrArg Matrix.transpose hSW'
    rwa [transpose_mul, hS, hW, cc_offT] at this
  have hf' : WR r *ᵥ (SR r *ᵥ f) = f := by rw [mulVec_mulVec, hWS, hf]
  have e1 : f ⬝ᵥ (Nk.map Complex.re *ᵥ f) =
      (SR r *ᵥ f) ⬝ᵥ ((WR r * Nk.map Complex.re * WR r) *ᵥ (SR r *ᵥ f)) := by
    have := cc_dot_conj (WR r) (Nk.map Complex.re) (SR r *ᵥ f)
    rw [hW, hf'] at this
    exact this.symm
  have e2 : (SR r *ᵥ f) ⬝ᵥ (SR r *ᵥ f) = f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m)
      ((r : ℝ) + 1) *ᵥ f) := by
    have := cc_dot_conj (SR r) 1 f
    rw [hS, Matrix.mul_one, one_mulVec, hSS] at this
    exact this.symm
  have hcmp := (refU_comparable 𝔪 h𝔪0 l E m cg Cg hcg hm hgap (hsb k).1 hr2.le
    (by linarith)).2 f
  rw [cc_form_smul] at hcmp
  rw [e1]
  refine hform.trans ?_
  rw [e2]
  calc lam * (f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) ((r : ℝ) + 1) *ᵥ f)) ≤
      lam * ((1 + 4 * (Real.exp 1 - 1)) *
        (f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k) *ᵥ f))) :=
        mul_le_mul_of_nonneg_left hcmp hlam0
    _ = _ := by ring

include h𝔪64 hY hT hU in
/-- `c₀ > 0` and the reference `U_s` dominates `Π₀` on the window. -/
private theorem cc_Ufacts : 0 < (§D0).β / (§D0).m ∧ ∀ j (f : Site l → ℝ), offConst *ᵥ f = f →
    f ⬝ᵥ f ≤ f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g j) *ᵥ f) ∧
    0 ≤ f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) 0 *ᵥ f) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  obtain ⟨-, -, -, -, hsb, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  refine ⟨by simp only [clData, remVar]; positivity, fun j f hf => ⟨?_, ?_⟩⟩
  · have h := (hU (gridTime g j) (hsb j).1 ((hsb j).2.trans hT)).1 f
    rw [hf] at h
    exact h
  · have hCT0 : 0 ≤ CT * Real.log 𝔪 := (hsb 0).1.trans ((hsb 0).2.trans hT)
    have h := (hU 0 le_rfl hCT0).1 f
    rw [hf] at h
    exact (cc_dot_self_nonneg f).trans h

include h𝔪64 hY hT hU hdrift hint hC₂ hlog7 hCT7 hΛ1 hmesh hV𝔪 hDS hA₁ hAh in
/-- The drift of `𝒦` against the reference by (13.11) [cl:forms] and (13.13) [cl:inverse]: with
`|y_j − 1| ≤ δ` at the earlier
nodes, `|∑_j Δs_j f·(Re 𝒢𝒦_j)f − (e^{s_k} − 1)/c₀ |f|²|` is at most
`(3δ + δ_g + C₂(d_M + b_M + 𝔪^{−1/3})) f·U_{s_k}f` on the range of `Π₀`. -/
private theorem cc_Kdrift {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hy : ∀ j < k, ∀ x, |(§D[j]).y x - 1| ≤ δ)
    (f : Site l → ℝ) (hf : offConst *ᵥ f = f) :
    |(∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
        f ⬝ᵥ ((genM (1 / 𝔪) §F[fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ); j]
          §P[j]).map Complex.re *ᵥ f)) -
      ((§D0).β / (§D0).m)⁻¹ * (Real.exp (gridTime g k) - 1) * (f ⬝ᵥ f)| ≤
      (3 * δ + g.mesh + C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ)))) *
        (f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k) *ᵥ f)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  obtain ⟨hc0, hUf⟩ := cc_Ufacts (h𝔪64 := h𝔪64) (hY := hY) (hT := hT) (hU := hU)
  set c₀ := (§D0).β / (§D0).m with hc₀
  set U : ℝ → Matrix (Site l) (Site l) ℝ := fun s => refU (§D0).Lap c₀ s with hUdef
  obtain ⟨hs0, hmesh0, hΔ0, hΔmesh, hsb, hsmono, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hΔ1 : ∀ j, gridTime g (j + 1) - gridTime g j ≤ 1 := fun j =>
    (hΔmesh j).trans (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)))
  have hff : 0 ≤ f ⬝ᵥ f := cc_dot_self_nonneg f
  have hoff : ∀ a : ℝ, f ⬝ᵥ ((a • offConst) *ᵥ f) = a * (f ⬝ᵥ f) := fun a => by
    rw [cc_form_smul, hf]
  set uk := f ⬝ᵥ (U (gridTime g k) *ᵥ f) with huk
  have hε : ∀ j, 0 ≤ (§D[j]).J 0 / (§D[j]).m := fun j =>
    cc_eps_nonneg (l := l) (E := E) (by positivity) hY _ _
  have hsn : ∀ j, 0 ≤ supNorm (§D[j]).v := fun j => Real.iSup_nonneg fun _ => norm_nonneg _
  set e : ℕ → ℝ := fun j => C₂ * (supNorm (§D[j]).v + Real.sqrt ((§D[j]).J 0 / (§D[j]).m) +
    (((§D[j]).J 0 / (§D[j]).m) ^ (2 / 3 : ℝ) + (§D[j]).J 0 / (§D[j]).m) +
      𝔪 ^ (-(1 / 2 : ℝ))) with he
  have he0 : ∀ j, 0 ≤ e j := fun j => by
    have := hε j; have := hsn j
    simp only [he]
    exact mul_nonneg hC₂.le (by positivity)
  set E' : ℕ → ℝ := fun j => Real.exp (gridTime g j) with hE'
  have hstep : ∀ j < k, |(gridTime g (j + 1) - gridTime g j) *
      f ⬝ᵥ ((genM (1 / 𝔪) §F[fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ); j]
        §P[j]).map Complex.re *ᵥ f) - c₀⁻¹ * (E' (j + 1) - E' j) * (f ⬝ᵥ f)| ≤
      (3 * δ + g.mesh) * (c₀⁻¹ * (E' (j + 1) - E' j) * (f ⬝ᵥ f)) +
        (gridTime g (j + 1) - gridTime g j) * e j * uk := by
    intro j hj
    have hdr := hdrift §P[j] ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)
      (hsb j).1 ((hsb j).2.trans hT) (hg j hj).2
    have hlo : f ⬝ᵥ ((offConst * diagonal (fun x => ((§D[j]).mass x)⁻¹) * offConst -
        e j • U (gridTime g j)) *ᵥ f) ≤ f ⬝ᵥ ((genM (1 / 𝔪)
        §F[fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ); j]
          §P[j]).map Complex.re *ᵥ f) := hdr.2.2.2.2.2.1 f
    have hhi : f ⬝ᵥ ((genM (1 / 𝔪)
        §F[fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ); j]
          §P[j]).map Complex.re *ᵥ f) ≤
        f ⬝ᵥ ((offConst * diagonal (fun x => ((§D[j]).mass x)⁻¹) * offConst +
        e j • U (gridTime g j)) *ᵥ f) := hdr.2.2.2.2.2.2.1 f
    have hmi := clData_massInv (E := E) (by positivity : (0 : ℝ) < 1 / 𝔪) hY m §P[j]
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0) hδ (hy j hj)
    have hm1 : (1 - 3 * δ) * (Real.exp (gridTime g j) / c₀) * (f ⬝ᵥ f) ≤
        f ⬝ᵥ ((offConst * diagonal (fun x => ((§D[j]).mass x)⁻¹) * offConst) *ᵥ f) := by
      rw [← hoff]; exact hmi.1 f
    have hm2 : f ⬝ᵥ ((offConst * diagonal (fun x => ((§D[j]).mass x)⁻¹) * offConst) *ᵥ f) ≤
        (1 + 3 * δ) * (Real.exp (gridTime g j) / c₀) * (f ⬝ᵥ f) := by
      rw [← hoff]; exact hmi.2 f
    rw [cc_form_sub, cc_form_smul] at hlo
    rw [cc_form_add, cc_form_smul] at hhi
    have hu : f ⬝ᵥ (U (gridTime g j) *ᵥ f) ≤ uk :=
      cc_refU_mono _ hc0 (hsmono j k hj.le) f
    have hu0 : 0 ≤ f ⬝ᵥ (U (gridTime g j) *ᵥ f) := hff.trans (hUf j f hf).1
    have heu : e j * f ⬝ᵥ (U (gridTime g j) *ᵥ f) ≤ e j * uk := mul_le_mul_of_nonneg_left hu (he0 j)
    have hexp1 := cc_exp_step (x := gridTime g (j + 1) - gridTime g j) (s := gridTime g j)
    have hexp2 := cc_exp_step2 (s := gridTime g j) (hΔ0 j) (hΔ1 j)
    rw [add_sub_cancel] at hexp1 hexp2
    have hE : E' (j + 1) - E' j = Real.exp (gridTime g (j + 1)) - Real.exp (gridTime g j) := rfl
    rw [hE]
    set Δ := gridTime g (j + 1) - gridTime g j with hΔ
    set Φ := f ⬝ᵥ ((genM (1 / 𝔪)
        §F[fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ); j]
          §P[j]).map Complex.re *ᵥ f) with hΦ
    set Ej := Real.exp (gridTime g j) with hEj
    set Ej1 := Real.exp (gridTime g (j + 1)) with hEj1
    have hci : 0 < c₀⁻¹ := inv_pos.2 hc0
    have hEj0 : 0 < Ej := Real.exp_pos _
    -- `|ΔΦ − Δ e^{s_j}/c₀|f|²| ≤ Δ(3δ e^{s_j}/c₀ |f|² + e_j u_k)`
    have hA : |Δ * Φ - Δ * (Ej / c₀) * (f ⬝ᵥ f)| ≤
        Δ * (3 * δ * (Ej / c₀) * (f ⬝ᵥ f) + e j * uk) := by
      rw [show Δ * Φ - Δ * (Ej / c₀) * (f ⬝ᵥ f) = Δ * (Φ - Ej / c₀ * (f ⬝ᵥ f)) by ring,
        abs_mul, abs_of_nonneg (hΔ0 j)]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (hΔ0 j)
      · linarith [hlo, hm1, heu]
      · linarith [hhi, hm2, heu]
    -- `|Δ e^{s_j} − (e^{s_{j+1}} − e^{s_j})| ≤ Δ² e^{s_j} ≤ δ_g (e^{s_{j+1}} − e^{s_j})`
    have hB : |Δ * (Ej / c₀) * (f ⬝ᵥ f) - c₀⁻¹ * (Ej1 - Ej) * (f ⬝ᵥ f)| ≤
        g.mesh * (c₀⁻¹ * (Ej1 - Ej) * (f ⬝ᵥ f)) := by
      have e1 : Δ * (Ej / c₀) * (f ⬝ᵥ f) - c₀⁻¹ * (Ej1 - Ej) * (f ⬝ᵥ f) =
          -(c₀⁻¹ * (f ⬝ᵥ f)) * (Ej1 - Ej - Δ * Ej) := by rw [div_eq_mul_inv]; ring
      rw [e1, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hci.le hff)]
      have h2 : Δ ^ 2 * Ej ≤ g.mesh * (Ej1 - Ej) := by
        calc Δ ^ 2 * Ej = Δ * (Δ * Ej) := by ring
          _ ≤ g.mesh * (Δ * Ej) := mul_le_mul_of_nonneg_right (hΔmesh j)
              (mul_nonneg (hΔ0 j) hEj0.le)
          _ ≤ g.mesh * (Ej1 - Ej) := mul_le_mul_of_nonneg_left hexp1 hmesh0
      calc c₀⁻¹ * (f ⬝ᵥ f) * |Ej1 - Ej - Δ * Ej| ≤ c₀⁻¹ * (f ⬝ᵥ f) * (Δ ^ 2 * Ej) :=
            mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hci.le hff)
        _ ≤ c₀⁻¹ * (f ⬝ᵥ f) * (g.mesh * (Ej1 - Ej)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hci.le hff)
        _ = g.mesh * (c₀⁻¹ * (Ej1 - Ej) * (f ⬝ᵥ f)) := by ring
    have hC : Δ * (3 * δ * (Ej / c₀) * (f ⬝ᵥ f)) ≤ 3 * δ * (c₀⁻¹ * (Ej1 - Ej) * (f ⬝ᵥ f)) := by
      have := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
        hδ0) (mul_nonneg hci.le hff))
      calc Δ * (3 * δ * (Ej / c₀) * (f ⬝ᵥ f)) = 3 * δ * (c₀⁻¹ * (f ⬝ᵥ f)) * (Δ * Ej) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ 3 * δ * (c₀⁻¹ * (f ⬝ᵥ f)) * (Ej1 - Ej) := this
        _ = _ := by ring
    calc _ ≤ |Δ * Φ - Δ * (Ej / c₀) * (f ⬝ᵥ f)| +
          |Δ * (Ej / c₀) * (f ⬝ᵥ f) - c₀⁻¹ * (Ej1 - Ej) * (f ⬝ᵥ f)| := abs_sub_le _ _ _
      _ ≤ Δ * (3 * δ * (Ej / c₀) * (f ⬝ᵥ f) + e j * uk) +
          g.mesh * (c₀⁻¹ * (Ej1 - Ej) * (f ⬝ᵥ f)) := add_le_add hA hB
      _ ≤ _ := by linarith [hC]
  have huk0 : 0 ≤ uk := hff.trans (hUf k f hf).1
  have hci : 0 < c₀⁻¹ := inv_pos.2 hc0
  have htel : c₀⁻¹ * (Real.exp (gridTime g k) - 1) * (f ⬝ᵥ f) =
      ∑ j ∈ Finset.range k, c₀⁻¹ * (E' (j + 1) - E' j) * (f ⬝ᵥ f) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_range_sub (fun j => E' j)]
    simp only [hE', hs0, Real.exp_zero]
  have hEk : c₀⁻¹ * (Real.exp (gridTime g k) - 1) * (f ⬝ᵥ f) ≤ uk := by
    have h := cc_refU_form (§D0).Lap c₀ (gridTime g k) f
    rw [hf] at h
    have h0 := (hUf k f hf).2
    simp only [huk, hUdef]
    linarith
  have hsum : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * e j ≤
      C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) := by
    have h1 := (hint ω k hk).1
    have h2 := (hint ω k hk).2
    simp only [comparisonInts] at h1 h2
    have e1 : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * e j =
        C₂ * ((∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          (Real.sqrt ((§D[j]).J 0 / (§D[j]).m) + supNorm (§D[j]).v)) +
          (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          (((§D[j]).J 0 / (§D[j]).m) ^ (2 / 3 : ℝ) + (§D[j]).J 0 / (§D[j]).m)) +
          𝔪 ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [he]; ring
    rw [e1, (cc_grid g (γ := 0) le_rfl).2.2.2.2.2.2.1 k]
    have hm16 : 𝔪 ^ (-(1 / 2 : ℝ)) * gridTime g k ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
      have h7 : gridTime g k ≤ 7 * Real.log 𝔪 :=
        ((hsb k).2.trans hT).trans (mul_le_mul_of_nonneg_right hCT7 (by linarith))
      calc 𝔪 ^ (-(1 / 2 : ℝ)) * gridTime g k ≤ 𝔪 ^ (-(1 / 2 : ℝ)) * 𝔪 ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left (h7.trans hlog7) (Real.rpow_nonneg h𝔪0.le _)
        _ = 𝔪 ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add h𝔪0]; norm_num
    exact mul_le_mul_of_nonneg_left (by linarith) hC₂.le
  rw [htel, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.1 hj)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htel, ← Finset.sum_mul]
  have hδm : 0 ≤ 3 * δ + g.mesh := by linarith
  have h1 := mul_le_mul_of_nonneg_left hEk hδm
  have h2 := mul_le_mul_of_nonneg_right hsum huk0
  linarith

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc hEcube hEch hHs hEball hr₁
  hx₀ hNm hBs hstep hEdil hlam hbM hint hdrift hY hU hC₂ hBK hSW hNr hcg hm hgap in
/-- The `𝒦` part of (13.3) [cl:comparison] by the inverse rule of §13.2: off the failure events,
before the
stop, with `|y_j − 1| ≤ δ` at the earlier nodes, on the range of `Π₀`
`|f·𝒦_k f − f·U_{s_k}f| ≤ η f·U_{s_k}f` with
`η = 3δ + δ_g + C₂(d_M + b_M + 𝔪^{−1/3}) + C_Uλ + 4V^{−3}`. -/
private theorem cc_Kcmp {ω : GridSpace (Site l) n Ωs} (hb : ω ∉ Eball) (hc : ω ∉ Ecube)
    (hre : ω ∉ Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.re)
    (him : ω ∉ Ech (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) Complex.im)
    (hd : ω ∉ ⋃ r ∈ Finset.range Nr, Edil (BK r)) {k : ℕ} (hk : k ≤ min (τ ω) n)
    (hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j)
    (h0 : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0).getD 0 = fun _ => m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hy : ∀ j < k, ∀ x, |(§D[j]).y x - 1| ≤ δ)
    (f : Site l → ℝ) (hf : offConst *ᵥ f = f) :
    |f ⬝ᵥ (offConstInv (§D[k]).Lap *ᵥ f) -
        f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k) *ᵥ f)| ≤
      (3 * δ + g.mesh + C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) + (1 + 4 * (Real.exp 1 - 1)) * lam +
        4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ)) *
        (f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k) *ᵥ f)) := by
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hX : (fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ)) ∈
      comparisonNode_obs (l := l) := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  obtain ⟨hc0, hUf⟩ := cc_Ufacts (h𝔪64 := h𝔪64) (hY := hY) (hT := hT) (hU := hU)
  set c₀ := (§D0).β / (§D0).m with hc₀
  set uk := f ⬝ᵥ (refU (§D0).Lap c₀ (gridTime g k) *ᵥ f) with huk
  have hff : 0 ≤ f ⬝ᵥ f := cc_dot_self_nonneg f
  have hffu : f ⬝ᵥ f ≤ uk := (hUf k f hf).1
  have huk0 : 0 ≤ uk := hff.trans hffu
  set XK : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => (offConstInv d.Lap).map fun r => (r : ℂ) with hXK
  set Rem := XK §D[k] - XK §D[0] - (∑ j ∈ Finset.range k,
      (((gridTime g (j + 1) - gridTime g j : ℝ)) : ℂ) • genM (1 / 𝔪) §F[XK; j] §P[j]) -
      Nm (Bs XK) k ω with hRem
  have hR : OpNormLe Rem ((l : ℝ) ^ 2 * (4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ))) :=
    cc_op_entry fun a b => cc_tel (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7)
      (hDS := hDS) (hC₁ := hC₁) (hA₁ := hA₁) (hAh := hAh) (h16 := h16) (hT := hT)
      (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1) (htc := htc) (hEcube := hEcube)
      (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) (hNm := hNm)
      (hBs := hBs) (hstep := hstep) hb hc hX hre him hk hg a b
  have e2 : (l : ℝ) ^ 2 * (4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) = 4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_one_add' hV0.le (by norm_num)]
    norm_num
  rw [e2] at hR
  have hRf := cc_re_form_op (by positivity) hR f
  have hΦ : f ⬝ᵥ (Rem.map Complex.re *ᵥ f) = f ⬝ᵥ (offConstInv (§D[k]).Lap *ᵥ f) -
      f ⬝ᵥ (offConstInv (§D[0]).Lap *ᵥ f) - (∑ j ∈ Finset.range k,
        (gridTime g (j + 1) - gridTime g j) *
          f ⬝ᵥ ((genM (1 / 𝔪) §F[XK; j] §P[j]).map Complex.re *ᵥ f)) -
      f ⬝ᵥ ((Nm (Bs XK) k ω).map Complex.re *ᵥ f) := by
    rw [hRem, cc_Φ_sub, cc_Φ_sub, cc_Φ_sub, cc_Φ_sum]
    simp only [hXK, cc_re_ofReal, cc_Φ_smul]
  have hK0 : f ⬝ᵥ (offConstInv (§D[0]).Lap *ᵥ f) =
      f ⬝ᵥ (refU (§D0).Lap c₀ 0 *ᵥ f) := by
    rw [cc_D0 h0]
    simp [refU]
  have hUk := cc_refU_form (§D0).Lap c₀ (gridTime g k) f
  rw [hf] at hUk
  have hdr := cc_Kdrift (h𝔪64 := h𝔪64) (hY := hY) (hT := hT) (hU := hU) (hdrift := hdrift)
    (hint := hint) (hC₂ := hC₂) (hlog7 := hlog7) (hCT7 := hCT7) (hΛ1 := hΛ1) (hmesh := hmesh)
    (hV𝔪 := hV𝔪) (hDS := hDS) (hA₁ := hA₁) (hAh := hAh) hk hg hδ0 hδ hy f hf
  have hmg := cc_mgK (hNm := hNm) (hBK := hBK) (hSW := hSW) (hEdil := hEdil) (hlam := hlam)
    (hbM := hbM) (h𝔪64 := h𝔪64) (hΛ1 := hΛ1) (hNr := hNr) (hT := hT) (hCT := hCT) (hcg := hcg)
    (hm := hm) (hgap := hgap) hd (hk.trans (min_le_right _ _)) f hf
  have e : f ⬝ᵥ (offConstInv (§D[k]).Lap *ᵥ f) - uk =
      f ⬝ᵥ (Rem.map Complex.re *ᵥ f) +
      ((∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          f ⬝ᵥ ((genM (1 / 𝔪) §F[XK; j] §P[j]).map Complex.re *ᵥ f)) -
        c₀⁻¹ * (Real.exp (gridTime g k) - 1) * (f ⬝ᵥ f)) +
      f ⬝ᵥ ((Nm (Bs XK) k ω).map Complex.re *ᵥ f) := by
    rw [hΦ, hK0, huk, hUk]
    ring
  rw [e]
  have h4 : |f ⬝ᵥ (Rem.map Complex.re *ᵥ f)| ≤ 4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) * uk :=
    hRf.trans (mul_le_mul_of_nonneg_left hffu (by positivity))
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  have := add_le_add (add_le_add h4 hdr) hmg
  linarith

/-- A symmetric matrix vanishing on constants has the same form at `f` and at `Π₀f`. -/
private theorem cc_reduce {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hAP : A * constProj = 0)
    (f : Site l → ℝ) : f ⬝ᵥ (A *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (A *ᵥ (offConst *ᵥ f)) := by
  have h1 : A *ᵥ (offConst *ᵥ f) = A *ᵥ f := by
    rw [mulVec_mulVec, offConst, Matrix.mul_sub, Matrix.mul_one, hAP, sub_zero]
  rw [h1, cc_dot_symm hA f (offConst *ᵥ f), h1]

/-- The Loewner order between symmetric matrices vanishing on constants is decided on the range
of `Π₀`. -/
private theorem cc_loewner_off {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hAP : A * constProj = 0) (hBP : B * constProj = 0)
    (h : ∀ f : Site l → ℝ, offConst *ᵥ f = f → f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f)) :
    LoewnerLe A B := fun f => by
  rw [cc_reduce hA hAP, cc_reduce hB hBP]
  exact h _ (by rw [mulVec_mulVec, cc_offoff])

/-- A smul of a symmetric matrix vanishing on constants. -/
private theorem cc_smul_facts {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hAP : A * constProj = 0) (t : ℝ) : (t • A)ᵀ = t • A ∧ (t • A) * constProj = 0 := by
  refine ⟨by rw [transpose_smul, hA], by rw [Matrix.smul_mul, hAP, smul_zero]⟩

include h𝔪64 hV𝔪 in
/-- A nonzero vector in the range of `Π₀`. -/
private theorem cc_off_vec : ∃ f : Site l → ℝ, offConst *ᵥ f = f ∧ 0 < f ⬝ᵥ f := by
  have hV : (2 : ℝ) ≤ (Fintype.card (Site l) : ℝ) := by rw [cc_card]; linarith
  obtain ⟨a⟩ : Nonempty (Site l) := inferInstance
  refine ⟨offConst *ᵥ Pi.single a 1, by rw [mulVec_mulVec, cc_offoff], ?_⟩
  have hfa : (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a = 1 - (Fintype.card (Site l) : ℝ)⁻¹ := by
    simp [offConst, constProj, sub_mulVec, mulVec_single]
  have hne : (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a ≠ 0 := by
    rw [hfa]
    have : (Fintype.card (Site l) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  calc 0 < (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a *
        (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a := mul_self_pos.2 hne
    _ ≤ _ := Finset.single_le_sum (f := fun i => (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) i *
        (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ a)

include h𝔪64 hV𝔪 hY hT hU hcg hm hgap in
/-- Inverting the comparison of `𝒦 = 𝓛⁻¹` with `U_s` of (13.1) [cl:reference]: if
`|f·𝒦f − f·U_sf| ≤ η f·U_sf` on the range of `Π₀` with `η ≤ 1/4`, then `𝓛 + Π` is invertible and
`(1 − 2η)𝓛̄_s ≼ 𝓛 ≼ (1 + 2η)𝓛̄_s`. -/
private theorem cc_Lap {ω : GridSpace (Site l) n Ωs} {k : ℕ}
    (hroot : IsPositiveRoot (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).getD 0))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hcmp : ∀ f : Site l → ℝ, offConst *ᵥ f = f →
      |f ⬝ᵥ (offConstInv (§D[k]).Lap *ᵥ f) -
        f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k) *ᵥ f)| ≤
      η * (f ⬝ᵥ (refU (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k) *ᵥ f))) :
    IsUnit ((§D[k]).Lap + constProj).det ∧
      LoewnerLe ((1 - 2 * η) • refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k)) (§D[k]).Lap ∧
      LoewnerLe (§D[k]).Lap ((1 + 2 * η) • refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨-, -, -, -, hsb, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  obtain ⟨hc0, hUf⟩ := cc_Ufacts (h𝔪64 := h𝔪64) (hY := hY) (hT := hT) (hU := hU)
  set c₀ := (§D0).β / (§D0).m with hc₀
  set U := refU (§D0).Lap c₀ (gridTime g k) with hUdef
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap (gridTime g k) (hsb k).1
  obtain ⟨-, hLT, hLP⟩ := cc_lap (E := E) (Y := m.im) (q := §P[k]) (by positivity : (0 : ℝ) < 1 /
      𝔪) hY hroot
  set L := (§D[k]).Lap with hL
  have hPf : ∀ f : Site l → ℝ, offConst *ᵥ f = f → constProj *ᵥ f = 0 := fun f hf => by
    have : constProj = (1 : Matrix (Site l) (Site l) ℝ) - offConst := by rw [offConst]; abel
    rw [this, sub_mulVec, one_mulVec, hf, sub_self]
  have hdet : IsUnit (L + constProj).det := by
    by_contra hd
    have hK : offConstInv L = -constProj := by
      rw [offConstInv, nonsing_inv_apply_not_isUnit _ hd, zero_sub]
    obtain ⟨f, hf, hff⟩ := cc_off_vec (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪)
    have h := hcmp f hf
    rw [hK, neg_mulVec, hPf f hf, neg_zero, dotProduct_zero, zero_sub, abs_neg] at h
    have hu := (hUf k f hf).1
    have hu0 : 0 ≤ f ⬝ᵥ (U *ᵥ f) := hff.le.trans hu
    rw [abs_of_nonneg hu0] at h
    have := mul_le_mul_of_nonneg_right hη hu0
    linarith
  obtain ⟨-, hKP, -, -, -, hKT⟩ := cc_K hLT hLP hdet
  obtain ⟨hKK, hKdet⟩ := cc_offInv_offInv hLT hLP hdet
  set K := offConstInv L with hKdef
  have hlow : LoewnerLe ((1 - η) • U) K := by
    obtain ⟨h1, h2⟩ := cc_smul_facts hUT hUP (1 - η)
    refine cc_loewner_off h1 hKT h2 hKP fun f hf => ?_
    have h := hcmp f hf
    rw [cc_form_smul]
    have := (abs_le.1 h).1
    linarith
  have hup : LoewnerLe K ((1 + η) • U) := by
    obtain ⟨h1, h2⟩ := cc_smul_facts hUT hUP (1 + η)
    refine cc_loewner_off hKT h1 hKP h2 fun f hf => ?_
    have h := hcmp f hf
    rw [cc_form_smul]
    have := (abs_le.1 h).2
    linarith
  have hA0 : LoewnerLe 0 ((1 - η) • U) := fun f => by
    rw [cc_form_smul, zero_mulVec, dotProduct_zero]
    have h := hU0 f
    rw [zero_mulVec, dotProduct_zero] at h
    exact mul_nonneg (by linarith) h
  have hRL0 : LoewnerLe 0 (refL (§D0).Lap c₀ (gridTime g k)) := cc_offInv_nonneg hUT hU0 hUP hUdet
  obtain ⟨hsm1, hsm1d⟩ := cc_offInv_smul hUT hUP hUdet (t := 1 - η) (by linarith)
  obtain ⟨hsm2, hsm2d⟩ := cc_offInv_smul hUT hUP hUdet (t := 1 + η) (by linarith)
  obtain ⟨hAT, hAP⟩ := cc_smul_facts hUT hUP (1 - η)
  obtain ⟨hBT, hBP⟩ := cc_smul_facts hUT hUP (1 + η)
  have a1 := loewner_offConstInv_anti hAT hKT hA0 hAP hKP hsm1d hlow
  have a2 := loewner_offConstInv_anti hKT hBT (cc_le_trans hA0 hlow) hKP hBP hKdet hup
  rw [hKK, hsm1] at a1
  rw [hKK, hsm2] at a2
  refine ⟨hdet, cc_le_trans (cc_smul_mono hRL0 ?_) a2, cc_le_trans a1 (cc_smul_mono hRL0 ?_)⟩
  · rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    linarith [mul_nonneg hη0 hη0]
  · rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith [mul_nonneg hη0 (by linarith : (0 : ℝ) ≤ 1 - 2 * η)]

include h𝔪64 hT hcg hm hgap in
/-- The margin of (13.3) at a node from the bounds of the claim, when these are small. -/
private theorem cc_margin {ω : GridSpace (Site l) n Ωs} {k : ℕ} {δ ψ η : ℝ}
    (hroot : IsPositiveRoot (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).getD 0))
    (hδ : δ ≤ 1 / 8) (hν : ∀ x, ‖(§D[k]).ν x - m / (m.im : ℂ)‖ ≤ δ)
    (hψ : ψ ≤ min 1 cg / 8) (hψ0 : 0 ≤ ψ) (hQ : OpNormLe (§Q[k] - §B[k]) ψ)
    (hη : η ≤ 1 / 16)
    (hlo : LoewnerLe ((1 - 2 * η) • refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k))
      (§D[k]).Lap)
    (hhi : LoewnerLe (§D[k]).Lap
      ((1 + 2 * η) • refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k))) :
    comparisonNode_margin E 𝔪 cg m §P[k]
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).getD 0) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨-, -, -, -, hsb, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap (gridTime g k) (hsb k).1
  have hRL0 : LoewnerLe 0 (refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k)) :=
    cc_offInv_nonneg hUT hU0 hUP hUdet
  refine ⟨hroot, ciSup_le fun x => (hν x).trans hδ, cc_op_mono hψ0 hψ hQ,
    cc_le_trans (cc_smul_mono hRL0 (by linarith)) hlo,
    cc_le_trans hhi (cc_smul_mono hRL0 (by linarith))⟩

include h𝔪64 hV𝔪 hC₁ hA₁ hAh hDS h16 hT hmesh hCT hCT7 hΛ1 hlog7 htc hEcube hEch hHs hEball hr₁
  hx₀ hNm hBs hstep hEdil hlam hbM hint hdrift hY hU hC₂ hBK hSW hNr hcg hm hgap hfix hmult hLq
  hdM in
/-- The induction of the claim after (13.7) [cl:integrals]: off the failure events, at every node
before the stop the root continues, `|ν_k/Y − m/Y| ≤ δ_f`, the Grönwall bound of §13.2 on
`Q_k − Q̄_{s_k}` holds, and `(1 − 2η)𝓛̄_{s_k} ≼ 𝓛_k ≼ (1 + 2η)𝓛̄_{s_k}`, where
`δ_f = 2d_M + λ + 4V^{−4}` and `η = 3δ_f + δ_g + C₂(d_M + b_M + 𝔪^{−1/3}) + C_Uλ + 4V^{−3}`,
provided these are small. -/
private theorem cc_core {ω : GridSpace (Site l) n Ωs} (hb : ω ∉ Eball) (hc : ω ∉ Ecube)
    (hch : ∀ X ∈ comparisonNode_obs (l := l), ω ∉ Ech X Complex.re ∧ ω ∉ Ech X Complex.im)
    (hdν : ω ∉ Edil (Bs fun d => diagonal d.ν))
    (hdQ : ω ∉ Edil (Bs fun d => analyticQ d.G d.β))
    (hdK : ω ∉ ⋃ r ∈ Finset.range Nr, Edil (BK r))
    (h0 : rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0 = some fun _ => m)
    (hr0 : IsPositiveRoot (respHam (gridX g (1 / 𝔪) 0 ω)) E (remVar (1 / 𝔪) (gridTime g 0))
      fun _ => m)
    (hsf : 2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ 1 / 8)
    (hsQ : ∀ k ≤ n, 8 / 7 * (2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) *
      ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg))) ≤ min 1 cg / 8)
    (hsK : 3 * (2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) + g.mesh +
      C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) + (1 + 4 * (Real.exp 1 - 1)) * lam +
      4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) ≤ 1 / 16) :
    ∀ k ≤ min (τ ω) n,
      (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).isSome = true ∧
      IsPositiveRoot (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).getD 0) ∧
      (∀ x, ‖(§D[k]).ν x - m / (m.im : ℂ)‖ ≤ 2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) ∧
      OpNormLe (§Q[k] - §B[k]) (8 / 7 * (2 * lam + (C₂ * (dM + bM) +
        5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) * ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 *
          (gridTime g (i + 1) - gridTime g i) * (Real.exp (-gridTime g i) / min 1 cg)))) ∧
      IsUnit ((§D[k]).Lap + constProj).det ∧
      LoewnerLe ((1 - 2 * (3 * (2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) + g.mesh +
          C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) + (1 + 4 * (Real.exp 1 - 1)) * lam +
          4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) •
        refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k)) (§D[k]).Lap ∧
      LoewnerLe (§D[k]).Lap ((1 + 2 * (3 * (2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) +
          g.mesh + C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) + (1 + 4 * (Real.exp 1 - 1)) * lam +
          4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) •
        refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hc1 : min 1 cg ≤ 1 := min_le_left _ _
  have h0' : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0).getD 0 = fun _ => m := by
    rw [h0]; rfl
  have hδf0 : 0 ≤ 2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) :=
    add_nonneg (add_nonneg (by linarith) hlam0) (by positivity)
  obtain ⟨-, hmesh0, -, -, -, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hη0 : 0 ≤ 3 * (2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) + g.mesh +
      C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) + (1 + 4 * (Real.exp 1 - 1)) * lam +
      4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) := by
    have h1 : 0 ≤ C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) :=
      mul_nonneg hC₂.le (add_nonneg (add_nonneg hdM hbM) (by positivity))
    have h2 : 0 ≤ (1 + 4 * (Real.exp 1 - 1)) * lam := by
      have := Real.add_one_le_exp 1
      exact mul_nonneg (by linarith) hlam0
    have h3 : (0 : ℝ) ≤ 4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) := by positivity
    linarith
  have hψ0 : ∀ k, 0 ≤ 8 / 7 * (2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) *
      ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg))) := fun k => by
    obtain ⟨-, -, hΔ0, -, -, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
    refine mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (by linarith)
      (add_nonneg (mul_nonneg hC₂.le (add_nonneg hdM hbM)) (by positivity))))
      (Finset.prod_nonneg fun i _ => ?_)
    have := hΔ0 i
    positivity
  have hXν : (fun d : RespData l => diagonal d.ν) ∈ comparisonNode_obs (l := l) :=
    Set.mem_insert _ _
  have hXQ : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hXK : (fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ)) ∈
      comparisonNode_obs (l := l) := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hg : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j := fun j hj => by
    obtain ⟨hs, hr, hν, hQ, -, hlo, hhi⟩ := ih j hj (hj.le.trans hk)
    exact ⟨hs, cc_margin (h𝔪64 := h𝔪64) (hT := hT) (hcg := hcg) (hm := hm) (hgap := hgap) hr hsf
      hν ((hsQ j ((hj.le.trans hk).trans (min_le_right _ _)))) (hψ0 j) hQ hsK hlo hhi⟩
  have hroot : (rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).isSome = true ∧
      IsPositiveRoot (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω k).getD 0) := by
    cases k with
    | zero => rw [h0']; exact ⟨by rw [h0]; rfl, hr0⟩
    | succ j =>
      have hjK : j < min (τ ω) n := hk
      have hs := (cc_step (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) (hNm := hNm) (hBs := hBs)
        (hstep := hstep) hb hXQ hjK (hg j (Nat.lt_succ_self j))).1
      obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 (hg j (Nat.lt_succ_self j)).1
      have hbind : rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (j + 1) =
          contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ))
            (gridX g (1 / 𝔪) (j + 1) ω, gridTime g (j + 1)) ν := by
        simp only [rootPath, hν, Option.bind_some]
      rw [hbind] at hs
      rw [hbind, hs]
      exact ⟨rfl, (contStep_spec hs).1⟩
  have hfield := cc_field (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7) (hDS := hDS)
      (hC₁ := hC₁) (hA₁ := hA₁)
      (hAh := hAh) (h16 := h16) (hT := hT) (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1)
      (htc := htc) (hEcube := hEcube) (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁)
      (hx₀ := hx₀) (hNm := hNm) (hBs := hBs) (hstep := hstep) (hEdil := hEdil) (hlam := hlam)
      (hbM := hbM) (hint := hint)
    (hdrift := hdrift) hb hc (hch _ hXν).1 (hch _ hXν).2 hdν hk hg h0'
  have hQk := cc_Q (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7) (hDS := hDS) (hC₁ :=
      hC₁) (hA₁ := hA₁)
      (hAh := hAh) (h16 := h16) (hT := hT) (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1)
      (htc := htc) (hEcube := hEcube) (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁)
      (hx₀ := hx₀) (hNm := hNm) (hBs := hBs) (hstep := hstep) (hEdil := hEdil) (hlam := hlam)
      (hbM := hbM) (hint := hint)
    (hdrift := hdrift) (hfix := hfix) (hmult := hmult) (hLq := hLq) (hcg := hcg) (hC₂ := hC₂)
    (hY := hY) (hdM := hdM) hb hc (hch _ hXQ).1 (hch _ hXQ).2 hdQ hk hg h0'
    (fun j hj => (ih j hj (hj.le.trans hk)).2.2.2.1)
    ((hsQ k (hk.trans (min_le_right _ _))).trans (by linarith))
  have hy : ∀ j < k, ∀ x, |(§D[j]).y x - 1| ≤ 2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) :=
    fun j hj x => by
      have h := (ih j hj (hj.le.trans hk)).2.2.1 x
      have e : (§D[j]).y x - 1 = ((§D[j]).ν x - m / (m.im : ℂ)).im := by
        rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
        rfl
      rw [e]
      exact (Complex.abs_im_le_norm _).trans h
  have hK := cc_Kcmp (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hCT := hCT) (hCT7 := hCT7) (hDS := hDS) (hC₁ :=
      hC₁) (hA₁ := hA₁)
      (hAh := hAh) (h16 := h16) (hT := hT) (hmesh := hmesh) (hlog7 := hlog7) (hΛ1 := hΛ1)
      (htc := htc) (hEcube := hEcube) (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁)
      (hx₀ := hx₀) (hNm := hNm) (hBs := hBs) (hstep := hstep) (hEdil := hEdil) (hlam := hlam)
      (hbM := hbM) (hint := hint)
    (hdrift := hdrift) (hY := hY) (hU := hU) (hC₂ := hC₂) (hBK := hBK) (hSW := hSW) (hNr := hNr)
    (hcg := hcg) (hm := hm) (hgap := hgap) hb hc (hch _ hXK).1 (hch _ hXK).2 hdK hk hg h0'
    hδf0 (hsf) hy
  have hL := cc_Lap (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hY := hY) (hT := hT) (hU := hU) (hcg := hcg)
    (hm := hm) (hgap := hgap) hroot.2 hη0 (hsK.trans (by norm_num)) hK
  exact ⟨hroot.1, hroot.2, hfield, hQk, hL⟩

include h𝔪64 hY hcg hm hgap in
/-- The margin of (13.3) holds at the origin with the free root. -/
private theorem cc_origin : comparisonNode_margin E 𝔪 cg m ((0 : Site l → ℝ), 0) fun _ => m := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hr := cc_root0 (l := l) E (1 / 𝔪) (by positivity) m hm
  obtain ⟨-, hLT, hLP⟩ := cc_lap (E := E) (Y := m.im) (q := ((0 : Site l → ℝ), 0))
    (by positivity : (0 : ℝ) < 1 / 𝔪) hY hr
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap 0 le_rfl
  have hLdet : IsUnit ((§D0).Lap + constProj).det := by
    have e : refU (§D0).Lap ((§D0).β / (§D0).m) 0 + constProj = ((§D0).Lap + constProj)⁻¹ := by
      simp [refU, offConstInv]
    rw [e] at hUdet
    exact isUnit_nonsing_inv_det_iff.mp hUdet
  have hRL : refL (§D0).Lap ((§D0).β / (§D0).m) 0 = (§D0).Lap := by
    rw [refL, show refU (§D0).Lap ((§D0).β / (§D0).m) 0 = offConstInv (§D0).Lap by simp [refU]]
    exact (cc_offInv_offInv hLT hLP hLdet).1
  have hL0 : LoewnerLe 0 (§D0).Lap := by
    rw [← hRL]; exact cc_offInv_nonneg hUT hU0 hUP hUdet
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · refine ciSup_le fun x => ?_
    simp [clData]
  · refine cc_op_mono le_rfl (by positivity) ?_
    show OpNormLe (analyticQ (§D0).G (§D0).β - refQ (analyticQ (§D0).G (§D0).β) 0) 0
    simpa [refQ] using cc_op_zero (l := l)
  · show LoewnerLe ((7 / 8 : ℝ) • refL (§D0).Lap ((§D0).β / (§D0).m) 0) (§D0).Lap
    rw [hRL]
    simpa using cc_smul_mono hL0 (by norm_num : (7 / 8 : ℝ) ≤ 1)
  · show LoewnerLe (§D0).Lap ((9 / 8 : ℝ) • refL (§D0).Lap ((§D0).β / (§D0).m) 0)
    rw [hRL]
    simpa using cc_smul_mono hL0 (by norm_num : (1 : ℝ) ≤ 9 / 8)

include hcg h𝔪64 hV𝔪 hmesh hA₁ hAh hDS in
/-- The Grönwall factor of the comparison of `Q` in §13.2 is at most `exp(48/(7c))`. -/
private theorem cc_prodQ (k : ℕ) :
    ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
      (Real.exp (-gridTime g i) / min 1 cg))) ≤ Real.exp (48 / (7 * min 1 cg)) := by
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  obtain ⟨hs0, -, hΔ0, hΔmesh, -, -, -, -⟩ := cc_grid g (γ := 0) le_rfl
  have hΔ1 : ∀ j, gridTime g (j + 1) - gridTime g j ≤ 1 := fun j =>
    (hΔmesh j).trans (hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)))
  refine (cc_prod_le_exp (fun i => by have := hΔ0 i; positivity) k).trans
    (Real.exp_le_exp.2 ?_)
  have h1 : ∀ i, 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
      (Real.exp (-gridTime g i) / min 1 cg)) ≤ 48 / (7 * min 1 cg) *
        (Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1))) := fun i => by
    have h := cc_exp_neg_step (s := gridTime g i) (hΔ0 i) (hΔ1 i)
    rw [add_sub_cancel] at h
    have e : 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg)) = 16 / (7 * min 1 cg) *
          ((gridTime g (i + 1) - gridTime g i) * Real.exp (-gridTime g i)) := by
      field_simp
      ring
    rw [e]
    calc 16 / (7 * min 1 cg) * ((gridTime g (i + 1) - gridTime g i) * Real.exp (-gridTime g i))
        ≤ 16 / (7 * min 1 cg) *
          (3 * (Real.exp (-gridTime g i) - Real.exp (-gridTime g (i + 1)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp; ring
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => Real.exp (-gridTime g i)), hs0, neg_zero,
    Real.exp_zero]
  have := Real.exp_pos (-gridTime g k)
  have h48 : 0 < 48 / (7 * min 1 cg) := by positivity
  nlinarith

end Claim

/-! ### The claim after (13.7) -/

/-- The claim after (13.7): on a prefix `s ≤ C_T log 𝔪` stopped while the
two integrals of (13.7) stay within `d_M` and `b_M`, with `Δ' = d_M + √((b_M + 𝔪^{−1/3}) log 𝔪)`,
outside probability `𝔪^{−D_*}` the positive solution continues and at every node (13.3)
 holds with both errors `C_*Δ'` and `‖(I − Q)⁻¹‖ ≤ C_a`. -/
theorem cl_comparison (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ CL DS CT aρ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cs δ₀ Ag 𝔪₀ : ℝ, 0 < Cs ∧ 0 < δ₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ dM bM : ℝ, 0 ≤ dM → 0 ≤ bM →
    dM + Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) ≤ δ₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Δ := dM + Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (∀ ω, ∀ k ≤ min (τ ω) n, (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ dM ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ bM) →
    (gridMeasure P).real {ω | ∃ k ≤ min (τ ω) n,
      let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
      let s := gridTime g k
      let Q := analyticQ d.G d.β
      (rootPath E (1 / 𝔪) ρ m g ω k).isNone ∨
        Cs * Δ < supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
          opNorm (Q - refQ (analyticQ d0.G d0.β) s) ∨
        ¬ (IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca) ∨
        ¬ (LoewnerLe ((1 - Cs * Δ) • refL d0.Lap c₀ s) d.Lap ∧
          LoewnerLe d.Lap ((1 + Cs * Δ) • refL d0.Lap c₀ s))} ≤ 𝔪 ^ (-DS) := by
  have hc : 0 < min 1 cg := lt_min one_pos hcg
  have hc1 : min 1 cg ≤ 1 := min_le_left _ _
  refine ⟨4 / min 1 cg, by positivity, ?_⟩
  intro CL DS CT aρ hCL hDS hCT hCT7 haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨C₂, 𝔪d, hC₂, hdrift⟩ := comparisonNode_drift aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨𝔪u, -, hrefU⟩ := refU_window aE cg Cg CT haE hcg hCT7
  obtain ⟨C₁, A₁, 𝔪e, hC₁, hA₁, hexp⟩ :=
    comparisonStep_expand aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨𝔪s, hmeas⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨Ch, Ah, Cb, 𝔪c, hCh, hAh, hCb, hcaps⟩ :=
    comparisonStep_procCaps aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  have hCh0 : 0 < Ch := lt_of_lt_of_le one_pos hCh
  -- the constants of the claim
  set c : ℝ := min 1 cg with hcdef
  set Clam : ℝ := Real.sqrt (2 * Cb * (2 * CL + DS + 3)) with hClam
  set Cf : ℝ := Clam + 5 with hCf
  set CQ : ℝ := 8 / 7 * (2 * Clam + 2 * C₂ + 6) * Real.exp (48 / (7 * c)) with hCQ
  set CU : ℝ := 1 + 4 * (Real.exp 1 - 1) with hCU
  set CK : ℝ := 3 * Cf + 3 * C₂ + 2 + CU * Clam with hCK
  set Cs : ℝ := Cf + CQ + 2 * CK + 1 with hCs
  set Ag : ℝ := 4 * (A₁ + Ah) + 2 * DS + 40 with hAg
  set Lq : ℝ := (1 + 2 * (1 / c)) * (1 / c + (1 / c) ^ 2) with hLq
  have hClam0 : 0 ≤ Clam := Real.sqrt_nonneg _
  have hCU0 : 0 < CU := by have := Real.add_one_le_exp 1; rw [hCU]; linarith
  have hCf0 : 0 < Cf := by rw [hCf]; linarith
  have hCQ0 : 0 < CQ := by rw [hCQ]; have := Real.exp_pos (48 / (7 * c)); positivity
  have hCK0 : 0 < CK := by rw [hCK]; positivity
  have hCs0 : 0 < Cs := by rw [hCs]; positivity
  have hCs1 : 1 ≤ Cs := by rw [hCs]; linarith
  have hLq0 : 0 ≤ Lq := by rw [hLq]; positivity
  obtain ⟨M, hM⟩ := cc_large (2048 * C₁ ^ 4 + 576 * Ch ^ 2 + 16 * C₁ + 16 * Lq + 64)
  refine ⟨Cs, c / (8 * Cs), Ag, max M (max (max 𝔪b 𝔪d) (max (max 𝔪u 𝔪e) (max 𝔪s 𝔪c))),
    hCs0, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap dM bM hdM hbM hΔ n Ωs _ P _ g hT hmesh ρ Δ d0 c₀ τ hτ
    hint
  obtain ⟨h𝔪3, h𝔪K, hlog7⟩ := hM 𝔪 ((le_max_left _ _).trans h𝔪)
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪u : 𝔪u ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (by simp) h𝔪

  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hK0 : 0 ≤ 2048 * C₁ ^ 4 + 576 * Ch ^ 2 + 16 * C₁ + 16 * Lq := by positivity
  have h𝔪64 : 64 ≤ 𝔪 := by linarith
  have hC4 : 0 ≤ C₁ ^ 4 := by positivity
  have hCh2 : 0 ≤ Ch ^ 2 := by positivity
  have h2048 : 2048 * C₁ ^ 4 ≤ 𝔪 := by linarith
  have h576 : 576 * Ch ^ 2 ≤ 𝔪 := by linarith
  have h16 : 16 * C₁ ≤ 𝔪 := by linarith
  have hLq𝔪 : 16 * Lq ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; linarith
  have hΛ1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hΛ𝔪 : Real.log 𝔪 ≤ 𝔪 := by have := Real.log_le_sub_one_of_pos h𝔪0; linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hV8 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl 2
    rw [← pow_mul] at this
    exact this
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hV8
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV𝔪
  have hVCL : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * CL) := by
    rw [mul_comm, Real.rpow_mul h𝔪0.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact pow_le_pow_left₀ hl0.le hlC 2
  have hY : 0 < m.im := by
    have h := hm.1
    have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
    rw [e] at h
    exact pos_of_mul_pos_right h hγ.le
  have hmesh' : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
  obtain ⟨hs0, hmesh0, hΔ0, hΔmesh, hsb, hsmono, hssum, hv⟩ := cc_grid g hγ.le
  have hsT : ∀ j, gridTime g j ≤ CT * Real.log 𝔪 := fun j => (hsb j).2.trans hT
  -- the deviation `Δ` and its parts
  have hm13 : 0 < 𝔪 ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
  set R : ℝ := Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hΔR : Δ = dM + R := rfl
  have hδ₀ : c / (8 * Cs) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hΔ1 : Δ ≤ 1 / 8 := hΔ.trans hδ₀
  have hR1 : R ≤ 1 := by linarith
  have hRlow : 𝔪 ^ (-(1 / 6 : ℝ)) ≤ R := by
    rw [hR]
    have e : 𝔪 ^ (-(1 / 6 : ℝ)) = Real.sqrt (𝔪 ^ (-(1 / 3 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔪0.le]; norm_num
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    calc 𝔪 ^ (-(1 / 3 : ℝ)) ≤ bM + 𝔪 ^ (-(1 / 3 : ℝ)) := by linarith
      _ ≤ (bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪 := le_mul_of_one_le_right (by positivity) hΛ1
  have hbMR : bM ≤ R := by
    have h1 : bM ≤ (bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪 :=
      (by linarith : bM ≤ bM + 𝔪 ^ (-(1 / 3 : ℝ))).trans
        (le_mul_of_one_le_right (by positivity) hΛ1)
    have h2 : (bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪 = R * R := by
      rw [hR, Real.mul_self_sqrt (by positivity)]
    have h3 : R * R ≤ 1 * R := mul_le_mul_of_nonneg_right hR1 hR0
    linarith
  have hm16 : 𝔪 ^ (-(1 / 2 : ℝ)) * (7 * Real.log 𝔪) ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
    calc 𝔪 ^ (-(1 / 2 : ℝ)) * (7 * Real.log 𝔪) ≤ 𝔪 ^ (-(1 / 2 : ℝ)) * 𝔪 ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog7 (Real.rpow_nonneg h𝔪0.le _)
      _ = 𝔪 ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add h𝔪0]; norm_num
  have hm13R : 𝔪 ^ (-(1 / 3 : ℝ)) ≤ R :=
    (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans hRlow
  -- tiny powers of `V`
  have hVtiny : ∀ a : ℝ, 1 / 6 ≤ a → ((l : ℝ) ^ 2) ^ (-a) ≤ R := fun a ha =>
    ((cc_rpow_anti h𝔪1 hV𝔪 (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith))).trans hRlow

  -- node and step results at the objects of the claim
  have hU := hrefU 𝔪 h𝔪u l hl E hE m hm hgap
  have hstep := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT
  have hpred := hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT
  have hcap := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap n Ωs g hT
  have hdr := hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap
  have hfix : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
      comparisonNode_margin E 𝔪 cg m p ν₀ →
      (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) p ν₀).getD 0 = ν₀ := fun p ν₀ h1 h2 h3 =>
    (hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ h1 h2 h3).2.1
  have hmult := fun (s : ℝ) (hs : 0 ≤ s) => refQ_multiplier 𝔪 h𝔪0 l E m cg Cg hcg hm hgap s hs
  -- the square roots of `U_r` at the integer endpoints
  have hWex : ∀ r : ℕ, ∃ S W : Matrix (Site l) (Site l) ℝ, Sᵀ = S ∧ Wᵀ = W ∧
      S * S = refU d0.Lap c₀ ((r : ℝ) + 1) ∧ W * W = offConstInv (refU d0.Lap c₀ ((r : ℝ) + 1)) ∧
      S * W = offConst ∧ S * constProj = 0 ∧ W * constProj = 0 := fun r => by
    obtain ⟨h1, h2, h3, h4⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap ((r : ℝ) + 1)
      (by positivity)
    exact offConst_sqrt h1 h2 h3 h4
  choose SR WR hSW using hWex
  -- the root at the first node
  have hor := cc_origin (l := l) (h𝔪64 := h𝔪64) (hY := hY) (hcg := hcg) (hm := hm) (hgap := hgap)
  have hx0 : ∀ ω : GridSpace (Site l) n Ωs, gridX g (1 / 𝔪) 0 ω = 0 := fun ω => by
    funext x; simp [gridX]
  have hΛ0 : 0 ≤ CT * Real.log 𝔪 := mul_nonneg hCT.le (by linarith)
  obtain ⟨-, hfix0, hsome0, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap ((0 : Site l → ℝ), 0)
    (fun _ => m) le_rfl hΛ0 hor
  have hc0 : contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) ((0 : Site l → ℝ), 0) (fun _ => m) =
      some fun _ => m := by
    have hs := hsome0 ((0 : Site l → ℝ), 0) (by
      show ‖(0 : Site l → ℝ) - 0‖ + |(0 : ℝ) - 0| < _
      simp only [sub_self, norm_zero, abs_zero, add_zero]
      exact mul_pos (mul_pos (div_pos one_pos (mul_pos (by norm_num) (div_pos (by norm_num) hc)))
        (Real.rpow_pos_of_pos hV0 _)) (Real.rpow_pos_of_pos hV0 _))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    have hv' : v = fun _ => m := by
      have h := hfix0
      simp only [hv, Option.getD_some] at h
      exact h
    rw [hv, hv']
  have h0 : ∀ ω : GridSpace (Site l) n Ωs, rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω 0 =
      some fun _ => m :=
    fun ω => by
      show contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) (gridX g (1 / 𝔪) 0 ω, gridTime g 0)
        (fun _ => m) = _
      rw [hx0, hs0]; exact hc0
  have hr0 : ∀ ω : GridSpace (Site l) n Ωs, IsPositiveRoot (respHam (gridX g (1 / 𝔪) 0 ω)) E
      (remVar (1 / 𝔪) (gridTime g 0)) fun _ => m := fun ω => by
    rw [hx0, hs0]; exact cc_root0 E (1 / 𝔪) hγ m hm
  -- the objects of the union bound
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := ⟨_, rfl⟩
  obtain ⟨tc, htc⟩ : ∃ tc : ℝ, tc = ((l : ℝ) ^ 2) ^ (-A₁ - 4) / C₁ := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ,
      x₀ = ∑ j ∈ Finset.range n, r₁ * (Real.sqrt (g.stepVarN (1 / 𝔪) j))⁻¹ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt (Cb * (bM + 𝔪 ^ (-(1 / 3 : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.sqrt (2 * Cb * (2 * CL + DS + 3)) *
      Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪) := ⟨_, rfl⟩
  obtain ⟨Nr, hNr⟩ : ∃ Nr : ℕ, Nr = ⌊CT * Real.log 𝔪⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ → Site l →
      GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ, ∀ X j y ω, Bs X j y ω =
        if j < min (τ ω) n then comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g X j y ω
        else 0 := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨BK, hBK⟩ : ∃ BK : ℕ → ℕ → Site l → GridSpace (Site l) n Ωs →
      Matrix (Site l) (Site l) ℂ, ∀ r j y ω, BK r j y ω = if gridTime g j ≤ (r : ℝ) + 1 then
        (WR r * (Bs (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re *
          WR r).map (fun t => (t : ℂ)) else 0 := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ Hs : (RespData l → Matrix (Site l) (Site l) ℂ) → (ℂ → ℝ) → Site l →
      Site l → ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, ∀ X pt a b j ω,
        Hs X pt a b j ω = if j < min (τ ω) n then
          (comparisonStep_quadProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g X j a b ω).map pt
        else 0 := ⟨_, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨Nm, hNm⟩ : ∃ Nm : (ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) →
      ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ, ∀ B k ω,
        Nm B k ω = ∑ j ∈ Finset.range k,
          ((boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Eball, hEball⟩ : ∃ Eball : Set (GridSpace (Site l) n Ωs), Eball = {ω | ∃ k : Fin n,
      r₁ ≤ ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
        (g.time k.succ - g.time k.castSucc)} := ⟨_, rfl⟩
  obtain ⟨Ech, hEch⟩ : ∃ Ech : (RespData l → Matrix (Site l) (Site l) ℂ) → (ℂ → ℝ) →
      Set (GridSpace (Site l) n Ωs), ∀ X pt, Ech X pt = ⋃ a, ⋃ b, {ω | ∃ k ≤ n,
        ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
          (drawAt ω j ⬝ᵥ (Hs X pt a b j ω *ᵥ drawAt ω j) - Matrix.trace (Hs X pt a b j ω))|} :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ecube, hEcube⟩ : ∃ Ecube : Set (GridSpace (Site l) n Ωs), Ecube = {ω | tc ≤
      ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3} := ⟨_, rfl⟩
  obtain ⟨Edil, hEdil⟩ : ∃ Edil : (ℕ → Site l → GridSpace (Site l) n Ωs →
      Matrix (Site l) (Site l) ℂ) → Set (GridSpace (Site l) n Ωs), ∀ B, Edil B =
        {ω | ∃ k ≤ n, ∃ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 ∧
          lam ≤ Real.sqrt (∑ p, ‖(Nm B k ω *ᵥ w) p‖ ^ 2)} := ⟨_, fun _ => rfl⟩
  -- the probability of the failure events
  have hP := cc_probBad (hcg := hcg) (hm := hm) (hgap := hgap) (h𝔪64 := h𝔪64) (hΛ1 := hΛ1)
    (hV𝔪 := hV𝔪) (hVCL := hVCL) (hY := hY) (hCT := hCT) (hCT7 := hCT7) (hDS := hDS)
    (hCL := by linarith) (hC₁ := hC₁) (hA₁ := hA₁) (hCh := hCh) (hAh := hAh) (hCb := hCb)
    (hbM := hbM) (h2048 := h2048) (h576 := h576) (h16 := h16) (hT := hT) (hmesh := hmesh')
    (hτ := hτ) (hint := hint) (hSW := hSW) (hBs := hBs) (hBK := hBK) (hHs := hHs) (hNm := hNm)
    (hx₀ := hx₀) (hr₁ := hr₁) (htc := htc) (hσ := hσ) (hlam := hlam) (hNr := hNr)
    (hEball := hEball) (hEch := hEch) (hEcube := hEcube) (hEdil := hEdil) (hpred := hpred)
    (hcap := hcap) (hlog7 := hlog7) (P := P)
  -- the smallness of the bounds of the claim in terms of `Δ`
  have hΔnn : 0 ≤ Δ := by rw [hΔR]; linarith
  have hCsΔ : Cs * Δ ≤ c / 8 := by
    calc Cs * Δ ≤ Cs * (c / (8 * Cs)) := mul_le_mul_of_nonneg_left hΔ hCs0.le
      _ = c / 8 := by field_simp
  have hc8 : c / 8 ≤ 1 / 8 := by linarith
  have hlamR : lam = Clam * R := hlam
  have hV4 : ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ R := hVtiny 4 (by norm_num)
  have hV3 : ((l : ℝ) ^ 2) ^ (-3 : ℝ) ≤ R := hVtiny 3 (by norm_num)
  have hmR : g.mesh ≤ R := hmesh'.trans (hVtiny Ag (by rw [hAg]; linarith))
  have hCfΔ : Cf * Δ = Clam * dM + 5 * dM + Clam * R + 5 * R := by rw [hΔR, hCf]; ring
  have hδf : 2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ Cf * Δ := by
    rw [hCfΔ, hlamR]
    have := mul_nonneg hClam0 hdM
    linarith
  have hCfCs : Cf * Δ ≤ Cs * Δ := mul_le_mul_of_nonneg_right (by rw [hCs]; linarith) hΔnn
  have hsf : 2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) ≤ 1 / 8 := by linarith
  have hprod := cc_prodQ (hcg := hcg) (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪) (hmesh := hmesh') (hA₁ := hA₁)
    (hAh := hAh) (hDS := hDS)
  have hψ : ∀ k, 0 ≤ 8 / 7 * (2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) *
      ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg))) ∧
      8 / 7 * (2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) *
      ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg))) ≤ CQ * Δ := fun k => by
    have hA0 : 0 ≤ 2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ)) := by
      rw [hlamR]
      have := mul_nonneg hClam0 hR0
      have := mul_nonneg hC₂.le (add_nonneg hdM hbM)
      have : (0 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-3 : ℝ) := by positivity
      linarith
    have hA : 2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ)) ≤
        (2 * Clam + 2 * C₂ + 6) * Δ := by
      rw [hlamR, hΔR]
      have h1 := mul_le_mul_of_nonneg_left (by linarith : dM + bM ≤ dM + R) hC₂.le
      have := mul_nonneg hClam0 hdM
      have := mul_nonneg hC₂.le hdM
      have := mul_nonneg hC₂.le hR0
      linarith
    have hP0 : 0 ≤ ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg))) :=
      Finset.prod_nonneg fun i _ => by have := hΔ0 i; positivity
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) hA0) hP0, ?_⟩
    calc _ ≤ 8 / 7 * ((2 * Clam + 2 * C₂ + 6) * Δ) * Real.exp (48 / (7 * min 1 cg)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) (hprod k) hP0
            (by positivity)
      _ = CQ * Δ := by rw [hCQ]; ring
  have hCQCs : CQ * Δ ≤ Cs * Δ := mul_le_mul_of_nonneg_right (by rw [hCs]; linarith) hΔnn
  have hsQ : ∀ k ≤ n, 8 / 7 * (2 * lam + (C₂ * (dM + bM) + 5 * ((l : ℝ) ^ 2) ^ (-3 : ℝ))) *
      ∏ i ∈ Finset.range k, (1 + 8 / 7 * (2 * (gridTime g (i + 1) - gridTime g i) *
        (Real.exp (-gridTime g i) / min 1 cg))) ≤ min 1 cg / 8 := fun k _ =>
    ((hψ k).2.trans hCQCs).trans hCsΔ
  have hCKΔ : CK * Δ = 3 * Clam * dM + 17 * dM + 3 * C₂ * dM + CU * Clam * dM +
      3 * Clam * R + 17 * R + 3 * C₂ * R + CU * Clam * R := by
    rw [hΔR, hCK, hCf]; ring
  have hη : 3 * (2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) + g.mesh +
      C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) + (1 + 4 * (Real.exp 1 - 1)) * lam +
      4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) ≤ CK * Δ := by
    rw [hCKΔ, hlamR]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : dM + bM + 𝔪 ^ (-(1 / 3 : ℝ)) ≤
      dM + 2 * R) hC₂.le
    have e1 : (1 + 4 * (Real.exp 1 - 1)) * (Clam * R) = CU * Clam * R := by rw [hCU]; ring
    have := mul_nonneg hClam0 hdM
    have := mul_nonneg hC₂.le hdM
    have := mul_nonneg hC₂.le hR0
    have := mul_nonneg (mul_nonneg hCU0.le hClam0) hdM
    have := mul_nonneg hClam0 hR0
    linarith
  have hCKCs : 2 * (CK * Δ) ≤ Cs * Δ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hCs]; linarith) hΔnn
  have hsK : 3 * (2 * dM + lam + 4 * ((l : ℝ) ^ 2) ^ (-4 : ℝ)) + g.mesh +
      C₂ * (dM + bM + 𝔪 ^ (-(1 / 3 : ℝ))) + (1 + 4 * (Real.exp 1 - 1)) * lam +
      4 * ((l : ℝ) ^ 2) ^ (-3 : ℝ) ≤ 1 / 16 := by linarith
  -- the claim off the failure events
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hP
  intro ω hω
  by_contra hB
  simp only [Set.mem_union, not_or] at hB
  obtain ⟨⟨⟨hb, ⟨⟨hνr, hνi⟩, hQr, hQi⟩, hKr, hKi⟩, hc'⟩, ⟨hdν, hdQ⟩, hdK⟩ := hB
  have hch : ∀ X ∈ comparisonNode_obs (l := l), ω ∉ Ech X Complex.re ∧ ω ∉ Ech X Complex.im := by
    intro X hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨hνr, hνi⟩
    · exact ⟨hQr, hQi⟩
    · exact ⟨hKr, hKi⟩
  obtain ⟨k, hk, hdisj⟩ := hω
  obtain ⟨hsome, -, hfield, hQk, -, hlo, hhi⟩ := cc_core (h𝔪64 := h𝔪64) (hV𝔪 := hV𝔪)
    (hC₁ := hC₁) (hA₁ := hA₁) (hAh := hAh) (hDS := hDS) (h16 := h16) (hT := hT) (hmesh := hmesh')
    (hCT := hCT) (hCT7 := hCT7) (hΛ1 := hΛ1) (hlog7 := hlog7) (htc := htc) (hEcube := hEcube)
    (hEch := hEch) (hHs := hHs) (hEball := hEball) (hr₁ := hr₁) (hx₀ := hx₀) (hNm := hNm)
    (hBs := hBs) (hstep := hstep) (hEdil := hEdil) (hlam := hlam) (hbM := hbM) (hint := hint)
    (hdrift := hdr) (hY := hY) (hU := hU) (hC₂ := hC₂) (hBK := hBK) (hSW := hSW) (hNr := hNr)
    (hcg := hcg) (hm := hm) (hgap := hgap) (hfix := hfix) (hmult := hmult) (hLq := hLq𝔪)
    (hdM := hdM) hb hc' hch hdν hdQ hdK (h0 ω) (hr0 ω) hsf hsQ hsK k hk
  have hkn : k ≤ n := hk.trans (min_le_right _ _)
  dsimp only [ρ, d0, c₀] at hdisj
  have hCsS : Cf * Δ + CQ * Δ + 2 * (CK * Δ) ≤ Cs * Δ := by
    have e : Cs * Δ = Cf * Δ + CQ * Δ + 2 * (CK * Δ) + Δ := by rw [hCs]; ring
    linarith
  rcases hdisj with h | h | h | h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hsome
    exact absurd hsome (by simp)
  · have h1 : supNorm (fun x => (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).ν x - m / (m.im : ℂ)) ≤ Cf * Δ :=
      (ciSup_le hfield).trans hδf
    have h2 := (cc_opNorm_le (hψ k).1 hQk).trans (hψ k).2
    have hCK0 : 0 ≤ CK * Δ := mul_nonneg hCK0.le hΔnn
    have h3 : Cs * Δ < Cf * Δ + CQ * Δ := lt_of_lt_of_le h (add_le_add h1 h2)
    linarith
  · obtain ⟨hAu, hAi⟩ := (hmult (gridTime g k) (hsb k).1).2.2
    have hBA := cc_op_mono (hψ k).1 (hsQ k hkn) hQk
    have e : 2 / c * (c / 8) = 1 / 4 := by field_simp; ring
    have hinv := cc_inv_perturb (a := 2 / c) (t := c / 8) (div_pos two_pos hc).le
      (div_pos hc (by norm_num)).le (by rw [e]; norm_num) hAu hAi hBA
    refine h ⟨hinv.1, cc_op_mono (div_pos (div_pos two_pos hc) (by rw [e]; norm_num)).le ?_
      hinv.2⟩
    rw [e, div_le_div_iff₀ (by norm_num) hc, div_mul_cancel₀ _ hc.ne']
    norm_num
  · obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap (gridTime g k)
      (hsb k).1
    have hRL0 := cc_offInv_nonneg hUT hU0 hUP hUdet
    refine h ⟨cc_le_trans (cc_smul_mono hRL0 ?_) hlo, cc_le_trans hhi (cc_smul_mono hRL0 ?_)⟩
    · linarith
    · linarith

end Anderson2D.Evol
