module

public import Anderson2D.Growth.Schedule
public import Anderson2D.Resp.Defs
public import Anderson2D.Return.Witness
public import Anderson2D.TwoGauss.Witness
public import Anderson2D.Return.PathDet

/-!
# The exact equation on a patch

(33.16) [low:I:12] and (33.17) [low:I:13].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.TwoGauss Anderson2D.Resp Anderson2D.Growth
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

section Local

variable {L : ℕ} [NeZero L]

/-- The coordinate inclusion `P_F` of an enumeration. -/
def inc {N : ℕ} (e : Fin N → Site L) : Matrix (Site L) (Fin N) ℂ :=
  of fun z i => if e i = z then 1 else 0

/-- `B_G^F` in the form `R_TG_TP_F`: its Gram matrix is that of `(Im G_T)^{1/2}P_F` by the Ward
identity. -/
def bF (d : RespData L) {N : ℕ} (e : Fin N → Site L) :
    Matrix (Fin (Fintype.card (Site L))) (Fin N) ℂ :=
  (Rmat d * d.G * inc e).submatrix (Fintype.equivFin (Site L)).symm id

end Local

section Exact

variable {L : ℕ} [NeZero L] {N : ℕ}

/-- `f = −D_Sw + 1_small P_F^*χ/A`. -/
def eqF (DS : Matrix (Fin N) (Fin N) ℂ) (isNorm : Bool) (e : Fin N → Site L) (χ v : Site L → ℂ)
    (a : ℝ) : Fin N → ℂ :=
  -(DS *ᵥ ((inc e)ᴴ *ᵥ v)) + if isNorm then 0 else ((a⁻¹ : ℝ) : ℂ) • ((inc e)ᴴ *ᵥ χ)

/-- `η = f − [d + X + Z]w`, `d = d_S − X^𝔞 − Z^𝔞`. -/
def eqEta (DS : Matrix (Fin N) (Fin N) ℂ) (isNorm : Bool) (e : Fin N → Site L) (χ v : Site L → ℂ)
    (a : ℝ) (dS X Z Xa Za : Fin N → ℝ) : Fin N → ℂ :=
  eqF DS isNorm e χ v a - rdiag (dS - Xa - Za + X + Z) *ᵥ ((inc e)ᴴ *ᵥ v)

/-- Algebra: (33.16) [low:I:12]. -/
theorem inner_exact_eq (H Ha Dfar : Matrix (Site L) (Site L) ℂ) (E β : ℝ) (ν νa : Site L → ℂ)
    (e : Fin N → Site L) (DS : Matrix (Fin N) (Fin N) ℂ) (dS X Z Xa Za : Fin N → ℝ)
    (isNorm : Bool) (χ v : Site L → ℂ) (a : ℝ)
    (hH : H - Ha = inc e * rdiag (X - Xa + Z - Za) * (inc e)ᴴ + Dfar)
    (hv : (fieldPencil H E β ν + inc e * (DS + rdiag dS) * (inc e)ᴴ) *ᵥ v = ((a⁻¹ : ℝ) : ℂ) • χ)
    (hχ : isNorm = false → inc e *ᵥ ((inc e)ᴴ *ᵥ χ) = χ) :
    fieldPencil Ha E β νa *ᵥ v = inc e *ᵥ eqEta DS isNorm e χ v a dS X Z Xa Za +
      ((if isNorm then ((a⁻¹ : ℝ) : ℂ) • χ else 0) - Dfar *ᵥ v +
        (β : ℂ) • (diagonal (ν - νa) *ᵥ v)) := by
  have hQ : fieldPencil Ha E β νa = fieldPencil H E β ν - (H - Ha) +
      (β : ℂ) • diagonal (ν - νa) := by
    have hd : (diagonal (ν - νa) : Matrix (Site L) (Site L) ℂ) = diagonal ν - diagonal νa := by
      ext i j
      by_cases h : i = j <;> simp [diagonal, h]
    rw [hd]
    unfold fieldPencil
    module
  have hr : ∀ (p q : Fin N → ℝ), (rdiag (p + q) : Matrix (Fin N) (Fin N) ℂ) =
      rdiag p + rdiag q := by
    intro p q
    ext i j
    by_cases h : i = j <;> simp [rdiag, diagonal, h]
  have hr' : ∀ (p q : Fin N → ℝ), (rdiag (p - q) : Matrix (Fin N) (Fin N) ℂ) =
      rdiag p - rdiag q := by
    intro p q
    ext i j
    by_cases h : i = j <;> simp [rdiag, diagonal, h]
  have hv' : fieldPencil H E β ν *ᵥ v = ((a⁻¹ : ℝ) : ℂ) • χ -
      inc e *ᵥ ((DS + rdiag dS) *ᵥ ((inc e)ᴴ *ᵥ v)) := by
    rw [← hv, add_mulVec, mulVec_mulVec, mulVec_mulVec]
    abel
  have hD : (H - Ha) *ᵥ v = inc e *ᵥ (rdiag (X - Xa + Z - Za) *ᵥ ((inc e)ᴴ *ᵥ v)) + Dfar *ᵥ v := by
    rw [hH, add_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [hQ, add_mulVec, sub_mulVec, hv', hD, smul_mulVec]
  unfold eqEta eqF
  set w := (inc e)ᴴ *ᵥ v with hw
  cases isNorm with
  | true =>
    simp only [ite_true, hr, hr', add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, mulVec_neg,
      add_zero]
    abel
  | false =>
    have := hχ rfl
    simp only [hr, hr', add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, mulVec_neg, mulVec_smul,
      this, Bool.false_eq_true, ite_false]
    abel

end Exact

/-! ### Norms and the Ward identity -/

section Norms

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The Euclidean norm of a coordinate vector. -/
local notation "nrm " f:max => ‖(WithLp.toLp 2 f : EuclideanSpace ℂ _)‖

omit [DecidableEq ι] in
private lemma nrm_sq (f : ι → ℂ) : (nrm f) ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

omit [DecidableEq ι] in
private lemma nrm_le {f : ι → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, ‖f i‖ ^ 2 ≤ c ^ 2) :
    nrm f ≤ c := by
  rw [← nrm_sq] at h
  exact le_of_sq_le_sq h hc

omit [DecidableEq ι] in
private lemma nrm_apply_le (f : ι → ℂ) (i : ι) : ‖f i‖ ≤ nrm f :=
  PiLp.norm_apply_le (WithLp.toLp 2 f : EuclideanSpace ℂ ι) i

omit [DecidableEq ι] in
private lemma nrm_add (f g : ι → ℂ) : nrm (f + g) ≤ nrm f + nrm g := by
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

omit [DecidableEq ι] in
private lemma nrm_sub (f g : ι → ℂ) : nrm (f - g) ≤ nrm f + nrm g := by
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

omit [DecidableEq ι] in
private lemma nrm_neg (f : ι → ℂ) : nrm (-f) = nrm f := by
  rw [WithLp.toLp_neg, norm_neg]

omit [DecidableEq ι] in
private lemma nrm_smul (c : ℂ) (f : ι → ℂ) : nrm (c • f) = ‖c‖ * nrm f := by
  rw [WithLp.toLp_smul, norm_smul]

omit [DecidableEq κ] in
private lemma nrm_mulVec (A : Matrix κ ι ℂ) (f : ι → ℂ) : nrm (A *ᵥ f) ≤ ‖A‖ * nrm f :=
  l2_opNorm_mulVec A (WithLp.toLp 2 f)

/-- A real diagonal matrix with entries at most `c`. -/
private lemma nrm_rdiag (p : ι → ℝ) (f : ι → ℂ) : nrm (rdiag p *ᵥ f) ≤ ‖p‖ * nrm f := by
  refine (nrm_mulVec _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [rdiag, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [Complex.norm_real]
  exact norm_le_pi_norm p i

omit [DecidableEq ι] in
/-- A vector with entries at most `c`. -/
private lemma nrm_le_card {f : ι → ℂ} {c M : ℝ} (hc : 0 ≤ c) (hM : (Fintype.card ι : ℝ) ≤ M ^ 2)
    (hM0 : 0 ≤ M) (h : ∀ i, ‖f i‖ ≤ c) : nrm f ≤ M * c := by
  refine nrm_le (mul_nonneg hM0 hc) ?_
  calc ∑ i, ‖f i‖ ^ 2 ≤ ∑ _i : ι, c ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = Fintype.card ι * c ^ 2 := by simp
    _ ≤ M ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg c)
    _ = (M * c) ^ 2 := by ring

omit [DecidableEq ι] in
private lemma nrm_dot (f g : ι → ℂ) : ‖star f ⬝ᵥ g‖ ≤ nrm f * nrm g := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 f : EuclideanSpace ℂ ι) (WithLp.toLp 2 g)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Cauchy–Schwarz for one row. -/
private lemma row_apply_le (A : Matrix κ ι ℂ) (f : ι → ℂ) (k : κ) :
    ‖(A *ᵥ f) k‖ ^ 2 ≤ (∑ z, ‖A k z‖ ^ 2) * (nrm f) ^ 2 := by
  rw [nrm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Norms

section State

variable {L : ℕ} [NeZero L]

/-- The Euclidean norm of a coordinate vector. -/
local notation "nrm " f:max => ‖(WithLp.toLp 2 f : EuclideanSpace ℂ _)‖

private lemma state_inv {H : Matrix (Site L) (Site L) ℂ} {d : RespData L} (h : StatePt H 0 d) :
    fieldPencil H 0 d.β d.ν * d.G = 1 ∧ d.G * fieldPencil H 0 d.β d.ν = 1 := by
  obtain ⟨-, -, -, hroot, hG⟩ := h
  rw [hG]
  exact ⟨Matrix.mul_nonsing_inv _ hroot.1, Matrix.nonsing_inv_mul _ hroot.1⟩

/-- `Im ⟨ξ, v⟩ = β ∑ Im ν_x |v_x|²` when `(H' − β[ν]) v = ξ`, for Hermitian `H'`. -/
private lemma im_form {H' : Matrix (Site L) (Site L) ℂ} (hH : H'.IsHermitian) (β : ℝ)
    (ν : Site L → ℂ) {ξ v : Site L → ℂ} (h : fieldPencil H' 0 β ν *ᵥ v = ξ) :
    (star ξ ⬝ᵥ v).im = ∑ x, β * (ν x).im * ‖v x‖ ^ 2 := by
  have h1 : star v ⬝ᵥ ξ = star v ⬝ᵥ (H' *ᵥ v) - ∑ x, ((β * ‖v x‖ ^ 2 : ℝ) : ℂ) * ν x := by
    rw [← h]
    simp only [fieldPencil, Complex.ofReal_zero, zero_smul, sub_zero, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    push_cast at h2 ⊢
    linear_combination ((β : ℂ) * ν x) * h2
  have h3 : star ξ ⬝ᵥ v = star (star v ⬝ᵥ ξ) := by
    exact Matrix.star_dotProduct _ _
  have h0 : (star v ⬝ᵥ (H' *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  rw [h3, show ∀ w : ℂ, (star w).im = -w.im from fun w => Complex.conj_im w, h1, Complex.sub_im,
    h0, zero_sub, neg_neg, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.im_ofReal_mul]
  ring

private lemma nrm_R_sq {d : RespData L} (h : ∀ x, 0 ≤ d.β * (d.ν x).im) (u : Site L → ℂ) :
    (nrm (Rmat d *ᵥ u)) ^ 2 = ∑ x, d.β * (d.ν x).im * ‖u x‖ ^ 2 := by
  rw [nrm_sq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Rmat, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by exact h x)]
  rfl

/-- The absorption is at least `M⁻²`. -/
private lemma nrm_le_R {d : RespData L} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, 1 ≤ M ^ 2 * (d.β * (d.ν x).im)) (h0 : ∀ x, 0 ≤ d.β * (d.ν x).im) (u : Site L → ℂ) :
    nrm u ≤ M * nrm (Rmat d *ᵥ u) := by
  refine nrm_le (mul_nonneg hM (norm_nonneg _)) ?_
  rw [mul_pow, nrm_R_sq h0, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  nlinarith [mul_le_mul_of_nonneg_right (h x) (sq_nonneg ‖u x‖)]

private lemma nrm_RG_sq {H : Matrix (Site L) (Site L) ℂ} {d : RespData L} (hd : StatePt H 0 d)
    (h0 : ∀ x, 0 ≤ d.β * (d.ν x).im) (g : Site L → ℂ) :
    (nrm (Rmat d *ᵥ (d.G *ᵥ g))) ^ 2 = (star g ⬝ᵥ (d.G *ᵥ g)).im := by
  rw [nrm_R_sq h0, im_form hd.1.1 d.β d.ν (ξ := g)]
  rw [mulVec_mulVec, (state_inv hd).1, one_mulVec]

private lemma nrm_RG_le {H : Matrix (Site L) (Site L) ℂ} {d : RespData L} (hd : StatePt H 0 d)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, 1 ≤ M ^ 2 * (d.β * (d.ν x).im))
    (h0 : ∀ x, 0 ≤ d.β * (d.ν x).im) (g : Site L → ℂ) :
    nrm (Rmat d *ᵥ (d.G *ᵥ g)) ≤ M * nrm g := by
  set r := nrm (Rmat d *ᵥ (d.G *ᵥ g)) with hr
  have h1 : r ^ 2 ≤ nrm g * (M * r) := by
    rw [hr, nrm_RG_sq hd h0]
    refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ((nrm_dot _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (nrm_le_R hM h h0 _) (norm_nonneg _)
  have hr0 : 0 ≤ r := norm_nonneg _
  rcases hr0.eq_or_lt with h2 | h2
  · rw [← h2]
    exact mul_nonneg hM (norm_nonneg _)
  · refine le_of_mul_le_mul_left ?_ h2
    nlinarith

private lemma row_sq_le {H : Matrix (Site L) (Site L) ℂ} {d : RespData L} (hd : StatePt H 0 d)
    {M : ℝ} (h : ∀ x, 1 ≤ M ^ 2 * (d.β * (d.ν x).im)) (x : Site L) :
    ∑ z, ‖d.G x z‖ ^ 2 ≤ M ^ 2 * (d.G x x).im := by
  have hG := (state_inv hd).1
  rw [root_pencil_eq] at hG
  rw [Ward.weighted_row hd.1.1 hG x, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have h2 : ((((0 : ℝ) : ℂ) + (d.β : ℂ) * d.ν z)).im = d.β * (d.ν z).im := by simp
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right (h z) (sq_nonneg ‖d.G x z‖)]

end State

section Patch

variable {L : ℕ} [NeZero L] {N : ℕ}

/-- The Euclidean norm of a coordinate vector. -/
local notation "nrm " f:max => ‖(WithLp.toLp 2 f : EuclideanSpace ℂ _)‖

omit [NeZero L] in
private lemma inc_apply (e : Fin N → Site L) (w : Fin N → ℂ) (z : Site L) :
    (inc e *ᵥ w) z = ∑ i, if e i = z then w i else 0 := by
  simp [inc, mulVec, dotProduct]

private lemma incH_apply (e : Fin N → Site L) (v : Site L → ℂ) (i : Fin N) :
    ((inc e)ᴴ *ᵥ v) i = v (e i) := by
  simp [inc, mulVec, dotProduct, apply_ite]

omit [NeZero L] in
private lemma inc_apply_e {e : Fin N → Site L} (he : Function.Injective e) (w : Fin N → ℂ)
    (i : Fin N) : (inc e *ᵥ w) (e i) = w i := by
  rw [inc_apply]
  simp [he.eq_iff]

omit [NeZero L] in
private lemma inc_apply_off {e : Fin N → Site L} (w : Fin N → ℂ) {z : Site L}
    (hz : z ∉ Finset.univ.image e) : (inc e *ᵥ w) z = 0 := by
  rw [inc_apply]
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hz ?_
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩

private lemma nrm_incH_sq {e : Fin N → Site L} (he : Function.Injective e) (v : Site L → ℂ) :
    (nrm ((inc e)ᴴ *ᵥ v)) ^ 2 = ∑ z ∈ Finset.univ.image e, ‖v z‖ ^ 2 := by
  rw [nrm_sq, Finset.sum_image fun i _ j _ h => he h]
  simp only [incH_apply]

private lemma nrm_incH_le {e : Fin N → Site L} (he : Function.Injective e) (v : Site L → ℂ) :
    nrm ((inc e)ᴴ *ᵥ v) ≤ nrm v := by
  refine nrm_le (norm_nonneg _) ?_
  rw [← nrm_sq, nrm_incH_sq he, nrm_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

private lemma nrm_inc {e : Fin N → Site L} (he : Function.Injective e) (w : Fin N → ℂ) :
    nrm (inc e *ᵥ w) ≤ nrm w := by
  refine nrm_le (norm_nonneg _) (le_of_eq ?_)
  rw [nrm_sq, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun z _ hz => by
    rw [inc_apply_off w hz]; simp, Finset.sum_image fun i _ j _ h => he h]
  simp only [inc_apply_e he]

/-- A vector that vanishes off the patch is reproduced by the inclusion. -/
private lemma inc_incH {e : Fin N → Site L} (he : Function.Injective e) {χ : Site L → ℂ}
    (h : ∀ z ∉ Finset.univ.image e, χ z = 0) : inc e *ᵥ ((inc e)ᴴ *ᵥ χ) = χ := by
  funext z
  by_cases hz : z ∈ Finset.univ.image e
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rw [inc_apply_e he, incH_apply]
  · rw [inc_apply_off _ hz, h z hz]

private lemma patchC_mulVec (d : RespData L) (e : Fin N → Site L) (η : Fin N → ℂ) :
    patchC d e *ᵥ η = (inc e)ᴴ *ᵥ (d.G *ᵥ (inc e *ᵥ η)) := by
  funext i
  rw [incH_apply, mulVec_mulVec]
  simp only [mulVec, dotProduct, patchC, of_apply, Matrix.mul_apply, inc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma nrm_bF (d : RespData L) (e : Fin N → Site L) (η : Fin N → ℂ) :
    nrm (bF d e *ᵥ η) = nrm (Rmat d *ᵥ (d.G *ᵥ (inc e *ᵥ η))) := by
  have h : bF d e *ᵥ η =
      fun k => (Rmat d *ᵥ (d.G *ᵥ (inc e *ᵥ η))) ((Fintype.equivFin (Site L)).symm k) := by
    funext k
    rw [mulVec_mulVec, mulVec_mulVec]
    simp [bF, mulVec, dotProduct]
  rw [h]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [nrm_sq, nrm_sq]
  exact Equiv.sum_comp (Fintype.equivFin (Site L)).symm
    fun z => ‖(Rmat d *ᵥ (d.G *ᵥ (inc e *ᵥ η))) z‖ ^ 2

/-- `‖P_F^*G‖` from the row bound. -/
private lemma nrm_incH_G {H : Matrix (Site L) (Site L) ℂ} {d : RespData L} (hd : StatePt H 0 d)
    {M Z : ℝ} (hM : 0 ≤ M) (hZ : 0 ≤ Z) (h : ∀ x, 1 ≤ M ^ 2 * (d.β * (d.ν x).im))
    (hG : ∀ x z, ‖d.G x z‖ ≤ Z) (hN : (N : ℝ) ≤ Z) (e : Fin N → Site L) (g : Site L → ℂ) :
    nrm ((inc e)ᴴ *ᵥ (d.G *ᵥ g)) ≤ Z * M * nrm g := by
  refine nrm_le (by positivity) ?_
  have h1 : ∀ i, ‖((inc e)ᴴ *ᵥ (d.G *ᵥ g)) i‖ ^ 2 ≤ M ^ 2 * Z * (nrm g) ^ 2 := by
    intro i
    rw [incH_apply]
    refine (row_apply_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    refine (row_sq_le hd h _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hG _ _))
  calc _ ≤ ∑ _i : Fin N, M ^ 2 * Z * (nrm g) ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = N * (M ^ 2 * Z * (nrm g) ^ 2) := by simp
    _ ≤ Z * (M ^ 2 * Z * (nrm g) ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

/-- The two maps on a unit vector supported on the patch. -/
private lemma forcing_le {H : Matrix (Site L) (Site L) ℂ} {d : RespData L} (hd : StatePt H 0 d)
    {Z : ℝ} (hZ : 1 ≤ Z) (h0 : ∀ x, 0 ≤ d.β * (d.ν x).im)
    (hG : ∀ x z, ‖d.G x z‖ ≤ Z) (hN : (N : ℝ) ≤ Z) (e : Fin N → Site L) {χ : Site L → ℂ}
    (hχ : ∀ z ∉ Finset.univ.image e, χ z = 0) (hχ1 : ∑ z, ‖χ z‖ ^ 2 = 1) :
    nrm ((inc e)ᴴ *ᵥ (d.G *ᵥ χ)) ≤ Z ^ 3 ∧ nrm (Rmat d *ᵥ (d.G *ᵥ χ)) ≤ Z ^ 2 := by
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have h1 : ∀ z, ‖χ z‖ ≤ 1 := by
    intro z
    have := Finset.single_le_sum (f := fun z => ‖χ z‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
    rw [hχ1] at this
    nlinarith [norm_nonneg (χ z)]
  have hs : ∑ z, ‖χ z‖ ≤ Z := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun z _ hz => by
      rw [hχ z hz, norm_zero]]
    calc _ ≤ ∑ _z ∈ Finset.univ.image e, (1 : ℝ) := Finset.sum_le_sum fun z _ => h1 z
      _ = ((Finset.univ.image e).card : ℝ) := by simp
      _ ≤ (N : ℝ) := by
        exact_mod_cast Finset.card_image_le.trans (by simp)
      _ ≤ Z := hN
  have h2 : ∀ x, ‖(d.G *ᵥ χ) x‖ ≤ Z ^ 2 := by
    intro x
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z, ‖d.G x z * χ z‖ ≤ ∑ z, Z * ‖χ z‖ := Finset.sum_le_sum fun z _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hG x z) (norm_nonneg _)
      _ = Z * ∑ z, ‖χ z‖ := by rw [Finset.mul_sum]
      _ ≤ Z * Z := mul_le_mul_of_nonneg_left hs hZ0
      _ = Z ^ 2 := by ring
  constructor
  · refine (nrm_le_card (c := Z ^ 2) (M := Z) (by positivity) ?_ hZ0 fun i => ?_).trans
      (le_of_eq (by ring))
    · rw [Fintype.card_fin]
      nlinarith
    · rw [incH_apply]
      exact h2 _
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [nrm_RG_sq hd h0]
    refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z, ‖(star χ) z * (d.G *ᵥ χ) z‖ ≤ ∑ z, ‖χ z‖ * Z ^ 2 := Finset.sum_le_sum fun z _ => by
          rw [norm_mul, Pi.star_apply, norm_star]
          exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
      _ = (∑ z, ‖χ z‖) * Z ^ 2 := by rw [Finset.sum_mul]
      _ ≤ Z * Z ^ 2 := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ (Z ^ 2) ^ 2 := by nlinarith [pow_nonneg hZ0 3]

end Patch

section ExactNorm

/-- The Euclidean norm of a coordinate vector. -/
local notation "nrm " f:max => ‖(WithLp.toLp 2 f : EuclideanSpace ℂ _)‖

/-- The bounds of the common event at one state, with `M = Ye^{T/2}`. -/
private lemma state_bounds {L : ℕ} [NeZero L] {H : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    {ζ T : ℝ} (hd : StatePt H 0 d) (hβ : d.β = Real.exp (-T) / d.m)
    (hm : Real.log d.m ≤ ζ) (hcap : LogCapLe d ζ) :
    (∀ x, (Real.exp ζ)⁻¹ ≤ (d.ν x).im) ∧ (∀ x, ‖d.ν x‖ ≤ Real.exp ζ) ∧
      (∀ x z, ‖d.G x z‖ ≤ Real.exp ζ) ∧ (∀ x, 0 ≤ d.β * (d.ν x).im) ∧
      ∀ x, 1 ≤ (Real.exp ζ * Real.exp (T / 2)) ^ 2 * (d.β * (d.ν x).im) := by
  obtain ⟨-, hm0, hβ0, hroot, -⟩ := hd
  have hm' : d.m ≤ Real.exp ζ := (Real.log_le_iff_le_exp hm0).1 hm
  have hc := fun x x' z => (le_max_right _ _).trans (hcap x x' z)
  have h1 : ∀ x, ‖d.ν x‖ + 1 / (d.ν x).im ≤ Real.exp ζ := fun x =>
    (le_max_left _ _).trans (hc x x x)
  have hy : ∀ x, (Real.exp ζ)⁻¹ ≤ (d.ν x).im := by
    intro x
    have h2 := h1 x
    have h3 := hroot.2.2 x
    rw [inv_le_comm₀ (Real.exp_pos _) h3, ← one_div]
    linarith [norm_nonneg (d.ν x)]
  refine ⟨hy, fun x => ?_, fun x z => (le_max_right _ _).trans (hc x x z), fun x =>
    (mul_pos hβ0 (hroot.2.2 x)).le, fun x => ?_⟩
  · have := h1 x
    have h3 := one_div_pos.2 (hroot.2.2 x)
    linarith
  · have hY := Real.exp_pos ζ
    have h4 : (Real.exp ζ * Real.exp (T / 2)) ^ 2 * (d.β * (Real.exp ζ)⁻¹) =
        Real.exp ζ / d.m := by
      have h5 : Real.exp (T / 2) ^ 2 * Real.exp (-T) = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        norm_num
        ring
      rw [hβ]
      field_simp
      linear_combination h5
    calc (1 : ℝ) ≤ Real.exp ζ / d.m := (one_le_div hm0).2 hm'
      _ = _ := h4.symm
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (hy x) hβ0.le

/-- The remote part: a source on few sites far from the support of the columns of `D`. -/
private lemma remote_le {L : ℕ} [NeZero L] {H D : Matrix (Site L) (Site L) ℂ} {d : RespData L}
    {ζ T R₁ b : ℝ} (hd : StatePt H 0 d) (hβ : d.β = Real.exp (-T) / d.m)
    (hm : Real.log d.m ≤ ζ) (hy : ∀ x, (Real.exp ζ)⁻¹ ≤ (d.ν x).im) (hT : 1 ≤ T)
    (hhop : HopRange H R₁) (hR₁ : R₁ ≤ Real.exp (T / 8)) (hsm : 2 + 2 * ζ ≤ T / 4)
    (A : Finset (Site L)) (hA : (A.card : ℝ) ≤ Real.exp ζ) {g : Site L → ℂ} (hb : 0 ≤ b)
    (hg : ∀ z ∉ A, g z = 0) (hgb : ∀ z, ‖g z‖ ≤ b)
    (hfar : ∀ z z', D z z' ≠ 0 → ∀ y ∈ A, Real.exp (10 * T) / 2 ≤ torusDist z' y) :
    nrm (D *ᵥ (d.G *ᵥ g)) ≤ ‖D‖ * (L * (Real.exp ζ * (2 * Real.exp ζ ^ 2 * Real.exp T *
      Real.exp (-(Real.exp (-(3 * T / 2)) * (Real.exp (10 * T) / 2))) * b))) := by
  classical
  have hm0 := hd.2.1
  have hβ0 := hd.2.2.1
  have hm' : d.m ≤ Real.exp ζ := (Real.log_le_iff_le_exp hm0).1 hm
  have hR0 : 0 ≤ R₁ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hhop.2 0)
  have hYi : 0 < (Real.exp ζ)⁻¹ := inv_pos.2 (Real.exp_pos _)
  set σ := Real.exp (-(3 * T / 2)) with hσ
  have hσ0 : 0 < σ := Real.exp_pos _
  -- the condition on the rate
  have hby : Real.exp (-T) * (Real.exp ζ)⁻¹ ^ 2 ≤ d.β * (Real.exp ζ)⁻¹ := by
    rw [hβ, div_eq_mul_inv, sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hYi.le
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hm0 hm') (Real.exp_pos _).le
  have hCT : R₁ * (Real.exp (σ * R₁) - 1) ≤ d.β * (Real.exp ζ)⁻¹ / 2 := by
    have h1 : σ * R₁ ≤ 1 := by
      calc σ * R₁ ≤ σ * Real.exp (T / 8) := mul_le_mul_of_nonneg_left hR₁ hσ0.le
        _ = Real.exp (-(3 * T / 2) + T / 8) := by rw [hσ, ← Real.exp_add]
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h0 : 0 ≤ σ * R₁ := mul_nonneg hσ0.le hR0
    have h2 : Real.exp (σ * R₁) - 1 ≤ 2 * (σ * R₁) := by
      have := Real.abs_exp_sub_one_le (x := σ * R₁) (by rwa [abs_of_nonneg h0])
      rw [abs_of_nonneg h0] at this
      exact (le_abs_self _).trans this
    have h3 : R₁ ^ 2 ≤ Real.exp (T / 4) := by
      calc R₁ ^ 2 ≤ Real.exp (T / 8) ^ 2 := pow_le_pow_left₀ hR0 hR₁ 2
        _ = Real.exp (T / 4) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h4 : 4 * (σ * Real.exp (T / 4)) ≤ Real.exp (-T) * (Real.exp ζ)⁻¹ ^ 2 := by
      have h5 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h6]; nlinarith
      calc 4 * (σ * Real.exp (T / 4)) ≤ Real.exp 2 * (σ * Real.exp (T / 4)) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = Real.exp (2 + (-(3 * T / 2) + T / 4)) := by rw [hσ, ← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (-T + 2 * (-ζ)) := Real.exp_le_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_add, ← Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
    calc R₁ * (Real.exp (σ * R₁) - 1) ≤ R₁ * (2 * (σ * R₁)) := mul_le_mul_of_nonneg_left h2 hR0
      _ = 2 * σ * R₁ ^ 2 := by ring
      _ ≤ 2 * σ * Real.exp (T / 4) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ d.β * (Real.exp ζ)⁻¹ / 2 := by linarith
  have hdec := (joint_localize (σ := σ) hd.1 hhop.1 hhop.2 hβ0 hYi hy hσ0.le hCT).2
  have hGr : Host.green H d.β d.ν = d.G := hd.2.2.2.2.symm
  rw [hGr] at hdec
  have hpre : 2 / (d.β * (Real.exp ζ)⁻¹) ≤ 2 * Real.exp ζ ^ 2 * Real.exp T := by
    have h1 : 0 < Real.exp (-T) * (Real.exp ζ)⁻¹ ^ 2 := by positivity
    calc 2 / (d.β * (Real.exp ζ)⁻¹) ≤ 2 / (Real.exp (-T) * (Real.exp ζ)⁻¹ ^ 2) :=
          div_le_div_of_nonneg_left zero_le_two h1 hby
      _ = _ := by rw [Real.exp_neg]; field_simp
  set q := Real.exp (-(σ * (Real.exp (10 * T) / 2))) with hq
  set f := d.G *ᵥ g with hf
  set S : Finset (Site L) := Finset.univ.filter fun z' => ∃ z, D z z' ≠ 0 with hS
  set f' : Site L → ℂ := fun z => if z ∈ S then f z else 0 with hf'
  have hDf : D *ᵥ f = D *ᵥ f' := by
    funext z
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z' _ => ?_
    by_cases hz : D z z' = 0
    · rw [hz, zero_mul, zero_mul]
    · have : z' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, z, hz⟩
      simp only [hf', this, ite_true]
  have hc0 : 0 ≤ Real.exp ζ * (2 * Real.exp ζ ^ 2 * Real.exp T * q * b) := by positivity
  have hent : ∀ z, ‖f' z‖ ≤ Real.exp ζ * (2 * Real.exp ζ ^ 2 * Real.exp T * q * b) := by
    intro z'
    by_cases hz : z' ∈ S
    · obtain ⟨-, z, hz0⟩ := Finset.mem_filter.1 hz
      have h1 : f z' = ∑ y ∈ A, d.G z' y * g y := by
        simp only [hf, mulVec, dotProduct]
        refine (Finset.sum_subset (Finset.subset_univ A) fun y _ hy => ?_).symm
        rw [hg y hy, mul_zero]
      simp only [hf', hz, ite_true]
      rw [h1]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y ∈ A, ‖d.G z' y * g y‖
          ≤ ∑ _y ∈ A, 2 * Real.exp ζ ^ 2 * Real.exp T * q * b := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [norm_mul]
            refine mul_le_mul ((hdec z' y).trans ?_) (hgb y) (norm_nonneg _) (by positivity)
            refine mul_le_mul hpre ?_ (Real.exp_pos _).le (by positivity)
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left (hfar z z' hz0 y hy) hσ0.le
            linarith
        _ = A.card * (2 * Real.exp ζ ^ 2 * Real.exp T * q * b) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
    · simp only [hf', hz, ite_false, norm_zero]
      exact hc0
  rw [hDf]
  refine (nrm_mulVec _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine nrm_le_card hc0 (le_of_eq ?_) (Nat.cast_nonneg _) hent
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- The exponents of the remote part. -/
private lemma remote_scalar {C₀ ζ θT T p l D : ℝ} (hT : |C₀| + 40 ≤ T) (hζ : 0 ≤ ζ)
    (hζT : 13 * ζ ≤ T) (hθ : θT ≤ T) (hp : p ≤ Real.exp T) (hp0 : 0 ≤ p) (hl0 : 0 ≤ l)
    (hl : l ≤ Real.exp p) (hD : D ≤ Real.exp (C₀ * p)) :
    Real.exp ζ * (Real.exp ζ * Real.exp (T / 2)) * (D * (l * (Real.exp ζ *
      (2 * Real.exp ζ ^ 2 * Real.exp T *
        Real.exp (-(Real.exp (-(3 * T / 2)) * (Real.exp (10 * T) / 2))) *
          (2 * Real.exp ζ ^ 8))))) ≤ Real.exp (-θT) := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h6]; nlinarith
  set q := Real.exp (-(3 * T / 2)) * (Real.exp (10 * T) / 2) with hq
  have hq' : q = Real.exp T * Real.exp (15 * T / 2) / 2 := by
    rw [hq, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have h1 : D * l ≤ Real.exp (C₀ * p) * Real.exp p :=
    mul_le_mul hD hl hl0 (Real.exp_pos _).le
  have e13 : Real.exp ζ ^ 13 = Real.exp (13 * ζ) := by rw [← Real.exp_natCast_mul]; norm_num
  calc _ = 4 * (D * l) * (Real.exp ζ ^ 13 * Real.exp (T / 2) * Real.exp T * Real.exp (-q)) := by
        ring
    _ ≤ Real.exp 2 * (Real.exp (C₀ * p) * Real.exp p) *
        (Real.exp ζ ^ 13 * Real.exp (T / 2) * Real.exp T * Real.exp (-q)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = Real.exp (2 + (C₀ * p + p) + (13 * ζ + T / 2 + T + -q)) := by
        rw [e13]; simp only [Real.exp_add]
    _ ≤ Real.exp (-θT) := by
        refine Real.exp_le_exp.2 ?_
        have ha := abs_nonneg C₀
        have h2 : C₀ * p ≤ |C₀| * Real.exp T :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) hp0).trans
            (mul_le_mul_of_nonneg_left hp ha)
        have hE := Real.add_one_le_exp T
        have hF := Real.add_one_le_exp (15 * T / 2)
        have h3 : Real.exp T * (15 * T / 2 + 1) ≤ Real.exp T * Real.exp (15 * T / 2) :=
          mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
        have h5 : Real.exp T * (|C₀| + 40) ≤ Real.exp T * T :=
          mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
        rw [hq']
        nlinarith

set_option maxHeartbeats 1000000 in
-- one long chain of norm estimates
/-- Norm part: (33.17) [low:I:13]. At `R = θT/1000`, a witness (33.13) [low:I:9] at a state `d` of
the matrix `H`, a comparison state `da` of `Ha` with (33.15) [low:I:11], entries of both at most
`Z` with `C log Z ≤ θT`, and a set `D₀` of sites of modulus at least `2e^{−R}`: the pair `(X, Z₂)`
is in the exceptional set (31.4) of the data at `da`. -/
theorem inner_exact (C₀ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (N : ℕ) (e : Fin N → Site L)
    (H Ha Dfar : Matrix (Site L) (Site L) ℂ) (d da : RespData L) (F₀ : Finset (Site L))
    (DS : Matrix (Fin N) (Fin N) ℂ) (dS X Z Xa Za : Fin N → ℝ) (ζ θ T R₁ : ℝ) (isNorm : Bool)
    (x : Site L) (χ : Site L → ℂ) (D₀ : Finset (Fin N)),
    let Δ := inc e * (DS + rdiag dS) * (inc e)ᴴ
    let v := jointWitnessVec (gB d Δ) F₀ χ
    let R := θ * T / 1000
    Function.Injective e → insert x F₀ ⊆ Finset.univ.image e →
    StatePt H 0 d → StatePt Ha 0 da → da.m = d.m → da.β = d.β → d.β = Real.exp (-T) / d.m →
    1 ≤ d.m → Real.log d.m ≤ ζ → LogCapLe d ζ → LogCapLe da ζ → 0 < θ → θ ≤ 1 → 1 ≤ ζ →
    C * ζ ≤ θ * T → pVol L ≤ Real.exp T →
    (∀ M' ∈ ({H, Ha} : Set (Matrix (Site L) (Site L) ℂ)), HopRange M' R₁) → R₁ ≤ Real.exp (T / 8) →
    RealSym Δ → (∀ i, e i ∉ F₀ → (∀ i', DS i i' = 0 ∧ DS i' i = 0) ∧ dS i = 0) →
    ‖DS‖ + ‖dS‖ + ‖X‖ + ‖Z‖ + ‖Xa‖ + ‖Za‖ + N ≤ Real.exp ζ →
    H - Ha = inc e * rdiag (X - Xa + Z - Za) * (inc e)ᴴ + Dfar → RealSym Dfar →
    ‖Dfar‖ ≤ Real.exp (C₀ * pVol L) →
    (∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ F₀, Real.exp (10 * T) < torusDist z y ∧
      Real.exp (10 * T) < torusDist z' y) →
    JointWitness (gB d Δ) F₀ (Finset.univ.image e) (Real.exp ζ) θ T isNorm x χ →
    (∀ i ∈ D₀, 2 * Real.exp (-R) ≤ ‖v (e i)‖) →
    ∀ 𝒟 : Finset (Finset (Fin N)), D₀ ∈ 𝒟 →
      (X, Z) ∈ witnessSet R (patchC da e) (bF da e) 𝒟 (dS - Xa - Za)
        (LinearMap.range (toEuclideanLin DS) ⊔
          Submodule.span ℂ {WithLp.toLp 2 ((inc e)ᴴ *ᵥ Pi.single x 1)}) := by
  refine ⟨2000000 + |C₀|, by linarith [abs_nonneg C₀], ?_⟩
  intro L _ N e H Ha Dfar d da F₀ DS dS X Z Xa Za ζ θ T R₁ isNorm x χ D₀ Δ v R he hF hd hda hm hβ
    hβT hm1 hmζ hcap hcapa hθ hθ1 hζ hCζ hp hhop hR₁ hΔ hsupp hnorms hHH _ hDn hDsup hW hD₀ 𝒟 h𝒟
  -- scalars
  have hC0 := abs_nonneg C₀
  have hζ0 : 0 ≤ ζ := zero_le_one.trans hζ
  have hθT : 2000000 * ζ + |C₀| ≤ θ * T := by nlinarith
  have hTpos : 0 < T := by
    by_contra hcon
    nlinarith [mul_nonneg hθ.le (neg_nonneg.2 (not_lt.1 hcon))]
  have hθT' : θ * T ≤ T := by nlinarith
  have hY2 : 2 ≤ Real.exp ζ := by linarith [Real.add_one_le_exp ζ]
  obtain ⟨hy, hν, hG, h0, hM⟩ := state_bounds hd hβT hmζ hcap
  obtain ⟨hya, hνa, hGa, h0a, hMa⟩ := state_bounds (T := T) hda (by rw [hβ, hm]; exact hβT)
    (by rw [hm]; exact hmζ) hcapa
  have hp0 : 0 ≤ pVol L := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
      nlinarith
    unfold pVol
    linarith [Real.log_nonneg this]
  have hLp : (L : ℝ) ≤ Real.exp (pVol L) := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    have h2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    rw [pVol, Real.exp_add, Real.exp_log h2]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hscal := fun D hD => remote_scalar (C₀ := C₀) (ζ := ζ) (θT := θ * T) (T := T)
    (p := pVol L) (l := L) (D := D) (by linarith) hζ0 (by linarith) hθT' hp hp0
    (Nat.cast_nonneg _) hLp hD
  have hYpow : ∀ k : ℕ, Real.exp ζ ^ k = Real.exp (k * ζ) :=
    fun k => (Real.exp_natCast_mul k ζ).symm
  have hs1 : 5 * Real.exp ζ ^ 8 ≤ Real.exp (R / 100) := by
    calc 5 * Real.exp ζ ^ 8 ≤ Real.exp ζ ^ 3 * Real.exp ζ ^ 8 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [pow_le_pow_left₀ (by norm_num) hY2 3]
      _ = Real.exp ((11 : ℕ) * ζ) := by rw [← hYpow]; ring
      _ ≤ Real.exp (R / 100) := Real.exp_le_exp.2 (by push_cast; simp only [R]; linarith)
  have hs2 : 9 * Real.exp ζ ^ 11 * Real.exp (-(θ * T)) ≤ Real.exp (-(90 * R)) := by
    calc 9 * Real.exp ζ ^ 11 * Real.exp (-(θ * T))
        ≤ Real.exp ζ ^ 4 * Real.exp ζ ^ 11 * Real.exp (-(θ * T)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [pow_le_pow_left₀ (by norm_num) hY2 4]
      _ = Real.exp ((15 : ℕ) * ζ + -(θ * T)) := by rw [Real.exp_add, ← hYpow]; ring
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; simp only [R]; linarith)
  have hs3 : 4 * Real.exp ζ ^ 10 * Real.exp (-(θ * T)) ≤ Real.exp (-R) := by
    calc 4 * Real.exp ζ ^ 10 * Real.exp (-(θ * T))
        ≤ Real.exp ζ ^ 2 * Real.exp ζ ^ 10 * Real.exp (-(θ * T)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [pow_le_pow_left₀ (by norm_num) hY2 2]
      _ = Real.exp ((12 : ℕ) * ζ + -(θ * T)) := by rw [Real.exp_add, ← hYpow]; ring
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; simp only [R]; linarith)
  have hs4 : Real.exp (-(5 * θ * T)) ≤ Real.exp (-(θ * T)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hMβ : (Real.exp ζ * Real.exp (T / 2)) ^ 2 * Real.exp (-T) = Real.exp ζ ^ 2 := by
    have h5 : Real.exp (T / 2) ^ 2 * Real.exp (-T) = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
      ring
    linear_combination Real.exp ζ ^ 2 * h5
  have hβle : d.β ≤ Real.exp (-T) := by
    rw [hβT]
    exact div_le_self (Real.exp_pos _).le hm1
  obtain ⟨hnear, hχs, hχ1, hχx, hapos, hainv, hJ, hanorm, hvA⟩ := hW
  generalize hYdef : Real.exp ζ = Y at *
  generalize hMdef : Y * Real.exp (T / 2) = M at *
  generalize hεdef : Real.exp (-(θ * T)) = ε at *
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by rw [← hMdef]; positivity
  have hε0 : 0 < ε := by rw [← hεdef]; exact Real.exp_pos _
  -- sizes of the coefficients
  have hN : (N : ℝ) ≤ Y := by
    linarith [norm_nonneg DS, norm_nonneg dS, norm_nonneg X, norm_nonneg Z, norm_nonneg Xa,
      norm_nonneg Za]
  have hDSn : ‖DS‖ + ‖dS‖ ≤ Y := by
    linarith [norm_nonneg X, norm_nonneg Z, norm_nonneg Xa, norm_nonneg Za,
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hdiag : ‖dS - Xa - Za + X + Z‖ ≤ Y := by
    have h1 := norm_add_le (dS - Xa - Za + X) Z
    have h2 := norm_add_le (dS - Xa - Za) X
    have h3 := norm_sub_le (dS - Xa) Za
    have h4 := norm_sub_le dS Xa
    linarith [norm_nonneg DS, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  -- the witness vector
  obtain ⟨hQG, hGQ⟩ := state_inv hd
  obtain ⟨hQGa, hGQa⟩ := state_inv hda
  have hGinv : d.G⁻¹ = fieldPencil H 0 d.β d.ν := Matrix.inv_eq_left_inv hQG
  have hpen : fieldPencil (H + Δ) 0 d.β d.ν = fieldPencil H 0 d.β d.ν + Δ := by
    unfold fieldPencil
    abel
  have hherm : (H + Δ).IsHermitian := hd.1.1.add hΔ.1
  have hdet := root_det_ne_zero hherm (E := 0) hd.2.2.1 hd.2.2.2.1.2.2
  set a := jointWitnessMax (gB d Δ) F₀ χ with ha
  have hvdef : v = ((a⁻¹ : ℝ) : ℂ) • (gB d Δ *ᵥ χ) := rfl
  have hgb : gB d Δ = (fieldPencil (H + Δ) 0 d.β d.ν)⁻¹ := by rw [gB, hGinv, hpen]
  have hv0 : fieldPencil (H + Δ) 0 d.β d.ν *ᵥ v = ((a⁻¹ : ℝ) : ℂ) • χ := by
    rw [hvdef, mulVec_smul, mulVec_mulVec, hgb,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  have hv1 := hv0
  rw [hpen] at hv1
  have hai0 : 0 < a⁻¹ := inv_pos.2 hapos
  have hχF : ∀ z ∉ Finset.univ.image e, χ z = 0 := fun z hz => hχs z fun h => hz (hF h)
  have hnχ : nrm χ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [nrm_sq, hχ1, one_pow]
  have haχ : ∀ c : ℝ, 0 ≤ c → nrm (((c : ℝ) : ℂ) • χ) = c := by
    intro c hc
    rw [nrm_smul, hnχ, mul_one, Complex.norm_real, Real.norm_of_nonneg hc]
  -- sizes of the witness vector
  have hRv : nrm (Rmat d *ᵥ v) ≤ Y ^ 6 * ε := by
    refine le_trans ?_ hJ
    have h1 : (nrm (Rmat d *ᵥ v)) ^ 2 = a⁻¹ ^ 2 * jointImForm (gB d Δ) χ := by
      rw [nrm_R_sq h0, ← im_form hherm d.β d.ν hv0, hvdef, jointImForm, star_smul,
        smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
        smul_eq_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      ring
    have h2 : 0 ≤ jointImForm (gB d Δ) χ := by
      have h3 : 0 ≤ a⁻¹ ^ 2 * jointImForm (gB d Δ) χ := h1 ▸ sq_nonneg _
      exact nonneg_of_mul_nonneg_right h3 (by positivity)
    have h4 : nrm (Rmat d *ᵥ v) = Real.sqrt (jointImForm (gB d Δ) χ) / a := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [h1, div_pow, Real.sq_sqrt h2]
      field_simp
    rw [h4]
    refine div_le_div_of_nonneg_right ?_ hapos.le
    split_ifs <;> linarith
  have hnv : nrm v ≤ M * (Y ^ 6 * ε) :=
    (nrm_le_R hM0.le hM h0 v).trans (mul_le_mul_of_nonneg_left hRv hM0.le)
  have hRav : nrm (Rmat da *ᵥ v) ≤ Y * (Y ^ 6 * ε) := by
    refine le_trans (le_of_sq_le_sq ?_ (mul_nonneg hY0.le (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left hRv hY0.le)
    rw [mul_pow, nrm_R_sq h0a, nrm_R_sq h0, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 : (da.ν z).im ≤ Y ^ 2 * (d.ν z).im := by
      calc (da.ν z).im ≤ Y := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hνa z))
        _ = Y ^ 2 * Y⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hy z) (sq_nonneg _)
    rw [hβ]
    calc d.β * (da.ν z).im * ‖v z‖ ^ 2 ≤ d.β * (Y ^ 2 * (d.ν z).im) * ‖v z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hd.2.2.1.le) (sq_nonneg _)
      _ = _ := by ring
  set w := (inc e)ᴴ *ᵥ v with hw
  have hnw : nrm w ≤ Y ^ 7 := by
    refine le_trans (le_of_eq ?_) hvA
    rw [← nrm_incH_sq he, Real.sqrt_sq (norm_nonneg _)]
  -- the source of the native equation
  have hΔv : Δ *ᵥ v = inc e *ᵥ ((DS + rdiag dS) *ᵥ w) := by
    simp only [Δ, hw, mulVec_mulVec, Matrix.mul_assoc]
  set g := ((a⁻¹ : ℝ) : ℂ) • χ - Δ *ᵥ v with hg
  have hvG : v = d.G *ᵥ g := by
    have h1 : fieldPencil H 0 d.β d.ν *ᵥ v = g := by
      rw [hg, ← hv1, add_mulVec]
      abel
    rw [← h1, mulVec_mulVec, hGQ, one_mulVec]
  have hDSw : nrm (DS *ᵥ w) + nrm (rdiag dS *ᵥ w) ≤ Y ^ 8 := by
    have h1 := (nrm_mulVec DS w).trans (mul_le_mul_of_nonneg_left hnw (norm_nonneg _))
    have h2 := (nrm_rdiag dS w).trans (mul_le_mul_of_nonneg_left hnw (norm_nonneg _))
    calc _ ≤ (‖DS‖ + ‖dS‖) * Y ^ 7 := by linarith
      _ ≤ Y * Y ^ 7 := mul_le_mul_of_nonneg_right hDSn (by positivity)
      _ = Y ^ 8 := by ring
  have hY38 : Y ^ 3 ≤ Y ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hng : nrm g ≤ 2 * Y ^ 8 := by
    refine (nrm_sub _ _).trans ?_
    rw [haχ _ hai0.le, hΔv]
    have h1 := nrm_inc he ((DS + rdiag dS) *ᵥ w)
    have h2 := nrm_add (DS *ᵥ w) (rdiag dS *ᵥ w)
    rw [← add_mulVec] at h2
    linarith
  have hgs : ∀ z ∉ insert x F₀, g z = 0 := by
    intro z hz
    have hzF : z ∉ F₀ := fun h => hz (Finset.mem_insert_of_mem h)
    have h1 : (Δ *ᵥ v) z = 0 := by
      rw [hΔv]
      by_cases hzi : z ∈ Finset.univ.image e
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hzi
        rw [inc_apply_e he]
        obtain ⟨h2, h3⟩ := hsupp i hzF
        rw [add_mulVec, Pi.add_apply, rdiag, mulVec_diagonal, h3]
        simp [mulVec, dotProduct, (h2 _).1]
      · exact inc_apply_off _ hzi
    rw [hg, Pi.sub_apply, Pi.smul_apply, hχs z hz, h1, smul_zero, sub_zero]
  have hcardA : ((insert x F₀).card : ℝ) ≤ Y := by
    refine le_trans ?_ hN
    have h1 := (Finset.card_le_card hF).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hfar : ∀ z z', Dfar z z' ≠ 0 → ∀ y ∈ insert x F₀,
      Real.exp (10 * T) / 2 ≤ torusDist z' y := by
    intro z z' hzz y hyA
    rcases Finset.mem_insert.1 hyA with rfl | hyF
    · obtain ⟨z₀, hz₀, hd₀⟩ := hnear
      have h1 := (hDsup z z' hzz z₀ hz₀).2
      have h2 : (torusDist z' z₀ : ℝ) ≤ torusDist z' y + torusDist y z₀ := by
        exact_mod_cast transferSquares_torusDist_triangle z' y z₀
      have h3 : 2 * Real.exp (3 * T) ≤ Real.exp (10 * T) := by
        have h4 : Real.exp (10 * T) = Real.exp (3 * T) * Real.exp (7 * T) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h4, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (7 * T)]
      linarith
    · have := (hDsup z z' hzz y hyF).2
      linarith [Real.exp_pos (10 * T)]
  have hrem : Y * M * nrm (Dfar *ᵥ v) ≤ ε := by
    have h1 := remote_le (b := 2 * Y ^ 8) hd hβT hmζ (by rw [hYdef]; exact hy) (by linarith)
      (hhop H (by simp)) hR₁ (by linarith) (insert x F₀) (by rw [hYdef]; exact hcardA)
      (by positivity) hgs (fun z => (nrm_apply_le g z).trans hng) hfar
    rw [← hvG, hYdef] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hscal _ hDn)
  have hrem' : M * nrm (Dfar *ᵥ v) ≤ ε := by
    refine le_trans ?_ hrem
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg hM0.le (norm_nonneg _)) (by linarith only [hY2])
  -- the field part
  set e3 := (d.β : ℂ) • (diagonal (d.ν - da.ν) *ᵥ v) with he3
  have hfld : M * nrm e3 ≤ 2 * Y ^ 9 * ε := by
    have h1 : nrm (diagonal (d.ν - da.ν) *ᵥ v) ≤ 2 * Y * nrm v := by
      refine (nrm_mulVec _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
      intro z
      exact (norm_sub_le _ _).trans (by linarith [hν z, hνa z])
    have h2 : nrm e3 ≤ Real.exp (-T) * (2 * Y * (M * (Y ^ 6 * ε))) := by
      rw [he3, nrm_smul, Complex.norm_real, Real.norm_of_nonneg hd.2.2.1.le]
      refine mul_le_mul hβle (h1.trans ?_) (norm_nonneg _) (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hnv (by positivity)
    calc M * nrm e3 ≤ M * (Real.exp (-T) * (2 * Y * (M * (Y ^ 6 * ε)))) :=
          mul_le_mul_of_nonneg_left h2 hM0.le
      _ = M ^ 2 * Real.exp (-T) * (2 * Y ^ 7 * ε) := by ring
      _ = _ := by rw [hMβ]; ring
  -- the forcing
  set e1 : Site L → ℂ := if isNorm then ((a⁻¹ : ℝ) : ℂ) • χ else 0 with he1
  obtain ⟨hf1, hf2⟩ := forcing_le hda (by linarith) h0a hGa hN e hχF hχ1
  have hain : isNorm = true → a⁻¹ ≤ Y ^ 4 * ε := by
    intro hn
    have h1 := hanorm hn
    have h2 : 0 < Real.exp (5 * θ * T) * (Y ^ 4)⁻¹ := by positivity
    refine (inv_anti₀ h2 h1).trans ?_
    rw [mul_inv, inv_inv, ← Real.exp_neg, mul_comm]
    exact mul_le_mul_of_nonneg_left hs4 (by positivity)
  have hforce : nrm ((inc e)ᴴ *ᵥ (da.G *ᵥ e1)) ≤ Y ^ 7 * ε ∧
      nrm (Rmat da *ᵥ (da.G *ᵥ e1)) ≤ Y ^ 6 * ε := by
    cases hisn : isNorm with
    | false =>
      have : e1 = 0 := by rw [he1, hisn]; rfl
      rw [this]
      simp only [mulVec_zero, WithLp.toLp_zero, norm_zero]
      constructor <;> positivity
    | true =>
      have h1 : e1 = ((a⁻¹ : ℝ) : ℂ) • χ := by rw [he1, hisn]; rfl
      have h2 := hain hisn
      rw [h1]
      simp only [mulVec_smul, nrm_smul, Complex.norm_real, Real.norm_of_nonneg hai0.le]
      constructor
      · calc _ ≤ (Y ^ 4 * ε) * Y ^ 3 := mul_le_mul h2 hf1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · calc _ ≤ (Y ^ 4 * ε) * Y ^ 2 := mul_le_mul h2 hf2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
  -- the exact equation
  set η := eqEta DS isNorm e χ v a dS X Z Xa Za with hη
  set f := eqF DS isNorm e χ v a with hf
  have hηf : η = f - rdiag (dS - Xa - Za + X + Z) *ᵥ w := rfl
  have hex : fieldPencil Ha 0 d.β da.ν *ᵥ v = inc e *ᵥ η + (e1 - Dfar *ᵥ v + e3) :=
    inner_exact_eq H Ha Dfar 0 d.β d.ν da.ν e DS dS X Z Xa Za isNorm χ v a hHH hv1
      fun _ => inc_incH he hχF
  have hvGa : v = da.G *ᵥ (inc e *ᵥ η) + da.G *ᵥ (e1 - Dfar *ᵥ v + e3) := by
    rw [← mulVec_add, ← hex, ← hβ, mulVec_mulVec, hGQa, one_mulVec]
  have hCη : patchC da e *ᵥ η - w = -((inc e)ᴴ *ᵥ (da.G *ᵥ (e1 - Dfar *ᵥ v + e3))) := by
    rw [patchC_mulVec, hw]
    conv_lhs => rw [hvGa]
    rw [mulVec_add]
    abel
  have hBη : Rmat da *ᵥ (da.G *ᵥ (inc e *ᵥ η)) =
      Rmat da *ᵥ v - Rmat da *ᵥ (da.G *ᵥ (e1 - Dfar *ᵥ v + e3)) := by
    have h1 := congrArg (fun u => Rmat da *ᵥ u) hvGa
    rw [mulVec_add (Rmat da)] at h1
    exact eq_sub_of_add_eq h1.symm
  have hPG := nrm_incH_G hda hM0.le hY0.le hMa hGa hN e
  have hRG := nrm_RG_le hda hM0.le hMa h0a
  have hest1 : nrm (patchC da e *ᵥ η - w) ≤ 4 * Y ^ 10 * ε := by
    rw [hCη, nrm_neg]
    simp only [mulVec_add, mulVec_sub]
    refine (nrm_add _ _).trans ?_
    have h1 := nrm_sub ((inc e)ᴴ *ᵥ (da.G *ᵥ e1)) ((inc e)ᴴ *ᵥ (da.G *ᵥ (Dfar *ᵥ v)))
    have h2 := (hPG (Dfar *ᵥ v)).trans hrem
    have h3 : nrm ((inc e)ᴴ *ᵥ (da.G *ᵥ e3)) ≤ 2 * Y ^ 10 * ε := by
      refine (hPG e3).trans ?_
      calc Y * M * nrm e3 = Y * (M * nrm e3) := by ring
        _ ≤ Y * (2 * Y ^ 9 * ε) := mul_le_mul_of_nonneg_left hfld hY0.le
        _ = _ := by ring
    have h4 : Y ^ 7 * ε ≤ Y ^ 10 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hε0.le
    have h5 : 1 * ε ≤ Y ^ 10 * ε :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) hε0.le
    linarith [hforce.1]
  have hest2 : nrm (bF da e *ᵥ η) ≤ 5 * Y ^ 9 * ε := by
    rw [nrm_bF, hBη]
    refine (nrm_sub _ _).trans ?_
    simp only [mulVec_add, mulVec_sub]
    have h0' := nrm_add (Rmat da *ᵥ (da.G *ᵥ e1) - Rmat da *ᵥ (da.G *ᵥ (Dfar *ᵥ v)))
      (Rmat da *ᵥ (da.G *ᵥ e3))
    have h1 := nrm_sub (Rmat da *ᵥ (da.G *ᵥ e1)) (Rmat da *ᵥ (da.G *ᵥ (Dfar *ᵥ v)))
    have h2 := (hRG (Dfar *ᵥ v)).trans hrem'
    have h3 := (hRG e3).trans hfld
    have h4 : Y ^ 7 * ε ≤ Y ^ 9 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hε0.le
    have h6 : Y ^ 6 * ε ≤ Y ^ 9 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hε0.le
    have h5 : 1 * ε ≤ Y ^ 9 * ε :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) hε0.le
    have h7 : Y * (Y ^ 6 * ε) = Y ^ 7 * ε := by ring
    linarith [hforce.2]
  -- sizes of `f` and `η`
  have hnf : nrm f ≤ 2 * Y ^ 8 := by
    rw [hf, eqF]
    refine (nrm_add _ _).trans ?_
    rw [nrm_neg]
    have h1 : nrm (if isNorm then (0 : Fin N → ℂ) else ((a⁻¹ : ℝ) : ℂ) • ((inc e)ᴴ *ᵥ χ)) ≤
        Y ^ 8 := by
      split_ifs
      · rw [WithLp.toLp_zero, norm_zero]
        positivity
      · rw [nrm_smul, Complex.norm_real, Real.norm_of_nonneg hai0.le]
        have h2 := nrm_incH_le he χ
        rw [hnχ] at h2
        calc a⁻¹ * _ ≤ a⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 hai0.le
          _ ≤ Y ^ 8 := by linarith
    linarith [norm_nonneg (WithLp.toLp 2 (rdiag dS *ᵥ w) : EuclideanSpace ℂ (Fin N))]
  have hnη : nrm η ≤ 3 * Y ^ 8 := by
    rw [hηf]
    refine (nrm_sub _ _).trans ?_
    have h1 : nrm (rdiag (dS - Xa - Za + X + Z) *ᵥ w) ≤ Y * Y ^ 7 :=
      (nrm_rdiag _ _).trans (mul_le_mul hdiag hnw (norm_nonneg _) hY0.le)
    have h2 : Y * Y ^ 7 = Y ^ 8 := by ring
    linarith
  -- membership in the exceptional set
  refine ⟨WithLp.toLp 2 η, WithLp.toLp 2 f, ?_, D₀, h𝒟, ?_, ?_, ?_⟩
  · rw [hf, eqF, WithLp.toLp_add]
    refine Submodule.add_mem_sup ?_ ?_
    · refine ⟨WithLp.toLp 2 (-w), ?_⟩
      change WithLp.toLp 2 (DS *ᵥ (-w)) = _
      rw [mulVec_neg]
    · cases hisn : isNorm with
      | true => exact Submodule.zero_mem _
      | false =>
        rw [hχx hisn]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · linarith
  · change nrm (bF da e *ᵥ η) + nrm ((1 + rdiag (dS - Xa - Za + X) * patchC da e +
      rdiag Z * patchC da e) *ᵥ η - f) ≤ _
    have h1 : (1 + rdiag (dS - Xa - Za + X) * patchC da e + rdiag Z * patchC da e) *ᵥ η - f =
        rdiag (dS - Xa - Za + X + Z) *ᵥ (patchC da e *ᵥ η - w) := by
      have h2 : (rdiag (dS - Xa - Za + X + Z) : Matrix (Fin N) (Fin N) ℂ) =
          rdiag (dS - Xa - Za + X) + rdiag Z := by
        ext i j
        by_cases h : i = j <;> simp [rdiag, diagonal, h]
      rw [mulVec_sub, add_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        h2, add_mulVec, ← h2]
      nth_rewrite 1 [hηf]
      abel
    rw [h1]
    have h3 : nrm (rdiag (dS - Xa - Za + X + Z) *ᵥ (patchC da e *ᵥ η - w)) ≤
        Y * (4 * Y ^ 10 * ε) :=
      (nrm_rdiag _ _).trans (mul_le_mul hdiag hest1 (norm_nonneg _) hY0.le)
    refine le_trans ?_ hs2
    have h4 : Y ^ 9 * ε ≤ Y ^ 11 * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hε0.le
    have h5 : Y * (4 * Y ^ 10 * ε) = 4 * Y ^ 11 * ε := by ring
    linarith
  · intro i hi
    change _ ≤ ‖(patchC da e *ᵥ η) i‖
    have h1 := hD₀ i hi
    have h2 := (nrm_apply_le (patchC da e *ᵥ η - w) i).trans (hest1.trans hs3)
    have h3 : v (e i) = w i := (incH_apply e v i).symm
    rw [h3] at h1
    have h4 : ‖w i‖ ≤ ‖(patchC da e *ᵥ η) i‖ + ‖(patchC da e *ᵥ η - w) i‖ := by
      have := norm_sub_le ((patchC da e *ᵥ η) i) ((patchC da e *ᵥ η - w) i)
      simpa using this
    linarith

end ExactNorm

end Anderson2D.Inner
