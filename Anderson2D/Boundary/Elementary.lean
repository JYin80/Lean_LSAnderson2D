module

public import Anderson2D.Warm.Wide
public import Anderson2D.Scatter.Matrix
public import Anderson2D.Transmission.Resonant.Cell

/-!
# Elementary estimates and Schur elimination, §38.1

Squared norms, absorption and passivity of a complex matrix, the imaginary part of the inverse,
the projected inverse bound and the weight comparison, the Schur complement of a block matrix
and its passivity, inverse and solution, and the off-diagonal entries of the scattering matrix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared Euclidean norm `‖v‖²` of a complex vector. -/
def vecSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- `-Im A ⪰ a P`: the absorption of `A` is at least `a` on the range of `P`, §38.1.2. -/
def AbsorbsOn (A P : Matrix ι ι ℂ) (a : ℝ) : Prop :=
  ∀ v : ι → ℂ, a * vecSq (P *ᵥ v) ≤ -(star v ⬝ᵥ (A *ᵥ v)).im

/-- `A` is passive: `-Im A ⪰ 0`. -/
def IsPassive (A : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, 0 ≤ -(star v ⬝ᵥ (A *ᵥ v)).im

omit [DecidableEq ι] in
/-- The squared Euclidean norm is nonnegative. -/
private theorem elementary_vecSq_nonneg (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
/-- Squared Euclidean norm as the square of the `ℓ²` norm. -/
private theorem elementary_vecSq_eq (v : ι → ℂ) :
    vecSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecSq]

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for the pairing `star z ⬝ᵥ w`. -/
private theorem elementary_norm_dot_le (z w : ι → ℂ) :
    ‖star z ⬝ᵥ w‖ ≤
      ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 z : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)
  convert this using 2
  simp [dotProduct, PiLp.inner_apply, mul_comm]

omit [DecidableEq ι] in
/-- Triangle inequality for the `ℓ²` norm on `ι → ℂ`, for a difference. -/
private theorem elementary_norm_sub_le (x y : ι → ℂ) :
    ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℂ ι)‖ ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ + ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ := by
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

omit [DecidableEq ι] in
/-- `resOpLe` for a nonnegative bound, in terms of the `ℓ²` norm. -/
private theorem elementary_resOpLe_norm {B : Matrix ι ι ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : resOpLe B t) (u : ι → ℂ) :
    ‖(WithLp.toLp 2 (B *ᵥ u) : EuclideanSpace ℂ ι)‖ ≤
      t * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ := by
  have h1 := h u
  have e1 : vecSq (B *ᵥ u) = ∑ i, ‖(B *ᵥ u) i‖ ^ 2 := rfl
  have e2 : vecSq u = ∑ i, ‖u i‖ ^ 2 := rfl
  rw [← e1, ← e2, elementary_vecSq_eq, elementary_vecSq_eq] at h1
  have h2 : ‖(WithLp.toLp 2 (B *ᵥ u) : EuclideanSpace ℂ ι)‖ ^ 2 ≤
      (t * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg ht (norm_nonneg _))).2

/-- Absorption `a > 0` on the range of a projection `P` bounds `‖P G P‖ ≤ 1/a`,
§38.1.2. -/
theorem proj_inv_le {A P : Matrix ι ι ℂ} {a : ℝ} (ha : 0 < a) (hP : P * P = P) (hPh : Pᴴ = P)
    (hA : IsUnit A.det) (habs : AbsorbsOn A P a) :
    resOpLe (P * A⁻¹ * P) (1 / a) := by
  intro v
  have e1 : vecSq ((P * A⁻¹ * P) *ᵥ v) = ∑ i, ‖((P * A⁻¹ * P) *ᵥ v) i‖ ^ 2 := rfl
  have e2 : vecSq v = ∑ i, ‖v i‖ ^ 2 := rfl
  rw [← e1, ← e2]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, y = A⁻¹ *ᵥ (P *ᵥ v) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ι → ℂ, z = P *ᵥ y := ⟨_, rfl⟩
  have hzv : (P * A⁻¹ * P) *ᵥ v = z := by
    rw [hz, hy, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hAy : A *ᵥ y = P *ᵥ v := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hsz : star z = star y ᵥ* P := by rw [hz, Matrix.star_mulVec, hPh]
  have hpair : star y ⬝ᵥ (A *ᵥ y) = star z ⬝ᵥ v := by
    rw [hAy, Matrix.dotProduct_mulVec, hsz]
  have h1 := habs y
  rw [hpair, ← hz] at h1
  have h2 : -(star z ⬝ᵥ v).im ≤ ‖star z ⬝ᵥ v‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have h3 := elementary_norm_dot_le z v
  rw [hzv]
  rw [elementary_vecSq_eq z, elementary_vecSq_eq v]
  rw [elementary_vecSq_eq z] at h1
  have hX := norm_nonneg (WithLp.toLp 2 z : EuclideanSpace ℂ ι)
  have hV := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
  generalize ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ι)‖ = X at *
  generalize ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = V at *
  have h4 : a * X ^ 2 ≤ X * V := by nlinarith
  have h5 : X * a ≤ V := by
    rcases hX.eq_or_lt with h0 | hpos
    · rw [← h0]; simpa using hV
    · by_contra hlt
      rw [not_le] at hlt
      nlinarith [mul_lt_mul_of_pos_left hlt hpos]
  have h6 : X ≤ V / a := (le_div_iff₀ ha).2 h5
  have h7 := pow_le_pow_left₀ hX h6 2
  calc X ^ 2 ≤ (V / a) ^ 2 := h7
    _ = (1 / a) ^ 2 * V ^ 2 := by rw [div_pow, one_div, inv_pow]; ring


/-- One direction of the weight comparison, for a matrix `B₂` with absorption at least `P`. -/
private theorem elementary_weight_le {B₁ B₂ P D : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : P * P = P) (hPh : Pᴴ = P) (h₁ : IsUnit B₁.det) (h₂ : IsUnit B₂.det)
    (habs₂ : AbsorbsOn B₂ P 1) (hdiff : B₂ - B₁ = P * D * P) (hD : resOpLe D δ)
    (k : ι → ℂ) :
    vecSq (P *ᵥ (B₂⁻¹ *ᵥ k)) ≤ (1 + δ) ^ 2 * vecSq (P *ᵥ (B₁⁻¹ *ᵥ k)) := by
  obtain ⟨x₁, hx₁⟩ : ∃ x : ι → ℂ, x = B₁⁻¹ *ᵥ k := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x : ι → ℂ, x = B₂⁻¹ *ᵥ k := ⟨_, rfl⟩
  rw [← hx₁, ← hx₂]
  have e₁ : B₁ *ᵥ x₁ = k := by
    rw [hx₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B₁ h₁, Matrix.one_mulVec]
  have e₂ : B₂ *ᵥ x₂ = k := by
    rw [hx₂, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B₂ h₂, Matrix.one_mulVec]
  have hd : B₂ *ᵥ (x₂ - x₁) = -(P *ᵥ (D *ᵥ (P *ᵥ x₁))) := by
    have h1 : (B₂ - B₁) *ᵥ x₁ = P *ᵥ (D *ᵥ (P *ᵥ x₁)) := by
      rw [hdiff, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_sub, e₂, ← e₁, ← h1, Matrix.sub_mulVec]
    abel
  have hx : x₂ - x₁ = -(B₂⁻¹ *ᵥ (P *ᵥ (D *ᵥ (P *ᵥ x₁)))) := by
    have : x₂ - x₁ = B₂⁻¹ *ᵥ (B₂ *ᵥ (x₂ - x₁)) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B₂ h₂, Matrix.one_mulVec]
    rw [this, hd, Matrix.mulVec_neg]
  have hPx : P *ᵥ x₂ = P *ᵥ x₁ - (P * B₂⁻¹ * P) *ᵥ (D *ᵥ (P *ᵥ x₁)) := by
    have h1 : x₂ = x₁ + (x₂ - x₁) := by abel
    rw [h1, hx, Matrix.mulVec_add, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, sub_eq_add_neg]
  have hB : resOpLe (P * B₂⁻¹ * P) (1 / 1) := proj_inv_le one_pos hP hPh h₂ habs₂
  have hn1 := elementary_resOpLe_norm zero_le_one (by simpa using hB)
    (D *ᵥ (P *ᵥ x₁))
  have hn2 := elementary_resOpLe_norm hδ hD (P *ᵥ x₁)
  have hn3 := elementary_norm_sub_le (P *ᵥ x₁) ((P * B₂⁻¹ * P) *ᵥ (D *ᵥ (P *ᵥ x₁)))
  rw [← hPx] at hn3
  have hn4 : ‖(WithLp.toLp 2 (P *ᵥ x₂) : EuclideanSpace ℂ ι)‖ ≤
      (1 + δ) * ‖(WithLp.toLp 2 (P *ᵥ x₁) : EuclideanSpace ℂ ι)‖ := by
    linarith
  rw [elementary_vecSq_eq, elementary_vecSq_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hn4 2

/-- (38.2): two matrices with absorption at least `P` that differ by `P Δ P` give
comparable weights `‖P A_i⁻¹ k‖²`, within the factor `(1 + ‖Δ‖)²`. -/
theorem weight_compare {A₁ A₂ P Δ : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hP : P * P = P)
    (hPh : Pᴴ = P) (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det) (habs₁ : AbsorbsOn A₁ P 1)
    (habs₂ : AbsorbsOn A₂ P 1) (hdiff : A₂ - A₁ = P * Δ * P) (hΔ : resOpLe Δ δ)
    (k : ι → ℂ) :
    vecSq (P *ᵥ (A₂⁻¹ *ᵥ k)) ≤ (1 + δ) ^ 2 * vecSq (P *ᵥ (A₁⁻¹ *ᵥ k)) ∧
      vecSq (P *ᵥ (A₁⁻¹ *ᵥ k)) ≤ (1 + δ) ^ 2 * vecSq (P *ᵥ (A₂⁻¹ *ᵥ k)) := by
  refine ⟨elementary_weight_le hδ hP hPh h₁ h₂ habs₂ hdiff hΔ k, ?_⟩
  refine elementary_weight_le (D := -Δ) hδ hP hPh h₂ h₁ habs₁ ?_ ?_ k
  · rw [Matrix.mul_neg, Matrix.neg_mul, ← hdiff, neg_sub]
  · intro u
    simpa [Matrix.neg_mulVec] using hΔ u

end Generic

section Schur

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The Schur complement `M₁₁ - M₁₂ M₂₂⁻¹ M₂₁` onto the first block. -/
def schurC (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix α α ℂ :=
  M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁

/-- The transformed source `k₁ - M₁₂ M₂₂⁻¹ k₂`. -/
def schurK (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) (k : α ⊕ β → ℂ) : α → ℂ :=
  (fun a => k (Sum.inl a)) - M.toBlocks₁₂ *ᵥ (M.toBlocks₂₂⁻¹ *ᵥ fun b => k (Sum.inr b))

/-- Schur elimination preserves symmetry and an absorption bound `δ I`, §38.1.2. -/
theorem schur_passive {M : Matrix (α ⊕ β) (α ⊕ β) ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hM : Mᵀ = M)
    (habs : AbsorbsOn M 1 δ) (h₂₂ : IsUnit M.toBlocks₂₂.det) :
    (schurC M)ᵀ = schurC M ∧ AbsorbsOn (schurC M) 1 δ := by
  have h11 : (M.toBlocks₁₁)ᵀ = M.toBlocks₁₁ := by
    ext i j
    have := congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.toBlocks₁₁, Matrix.transpose_apply] using this
  have h22 : (M.toBlocks₂₂)ᵀ = M.toBlocks₂₂ := by
    ext i j
    have := congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.toBlocks₂₂, Matrix.transpose_apply] using this
  have h21 : (M.toBlocks₂₁)ᵀ = M.toBlocks₁₂ := by
    ext i j
    have := congrFun (congrFun hM (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.transpose_apply] using this
  have h12 : (M.toBlocks₁₂)ᵀ = M.toBlocks₂₁ := by rw [← h21, Matrix.transpose_transpose]
  have hinv : (M.toBlocks₂₂⁻¹)ᵀ = M.toBlocks₂₂⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, h22]
  refine ⟨?_, ?_⟩
  · rw [schurC, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h11, hinv, h21,
      h12, Matrix.mul_assoc]
  · intro u
    obtain ⟨w, hw⟩ : ∃ w : β → ℂ, w = -(M.toBlocks₂₂⁻¹ *ᵥ (M.toBlocks₂₁ *ᵥ u)) := ⟨_, rfl⟩
    have hMv : M *ᵥ Sum.elim u w = Sum.elim (schurC M *ᵥ u) 0 := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
      rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      have hD : M.toBlocks₂₂ *ᵥ w = -(M.toBlocks₂₁ *ᵥ u) := by
        rw [hw, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h₂₂,
          Matrix.one_mulVec]
      have hA : M.toBlocks₁₂ *ᵥ w = -((M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁) *ᵥ u) := by
        rw [hw, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      · rw [hA, schurC, Matrix.sub_mulVec]
        abel
      · rw [hD]
        simp
    have h1 := habs (Sum.elim u w)
    rw [hMv] at h1
    have hstar : star (Sum.elim u w) = Sum.elim (star u) (star w) := by
      ext (a | b) <;> rfl
    rw [hstar, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero] at h1
    have hvs : vecSq (Sum.elim u w) = vecSq u + vecSq w := by
      simp [vecSq, Fintype.sum_sum_type]
    rw [Matrix.one_mulVec, hvs] at h1
    rw [Matrix.one_mulVec]
    have := elementary_vecSq_nonneg w
    nlinarith


/-- The first identity of (38.16): `T̂⁻¹ = Π H⁻¹ Π`. -/
theorem schur_inv {M : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hM : IsUnit M.det)
    (h₂₂ : IsUnit M.toBlocks₂₂.det) :
    IsUnit (schurC M).det ∧ (schurC M)⁻¹ = (M⁻¹).toBlocks₁₁ := by
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  generalize M⁻¹ = X at h1 ⊢
  have e : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ =
      Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ) := by
    rw [Matrix.fromBlocks_one, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks]
    exact h1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at e
  obtain ⟨e11, -, e21, -⟩ := e
  have hD : M.toBlocks₂₂⁻¹ * M.toBlocks₂₂ = 1 := Matrix.nonsing_inv_mul _ h₂₂
  have hSX : schurC M * X.toBlocks₁₁ = 1 := by
    have h3 : M.toBlocks₂₁ * X.toBlocks₁₁ = -(M.toBlocks₂₂ * X.toBlocks₂₁) :=
      eq_neg_of_add_eq_zero_left e21
    rw [schurC, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h3, Matrix.mul_neg,
      ← Matrix.mul_assoc M.toBlocks₂₂⁻¹, hD, Matrix.one_mul, Matrix.mul_neg, sub_neg_eq_add]
    exact e11
  exact ⟨Matrix.isUnit_det_of_right_inverse hSX, Matrix.inv_eq_right_inv hSX⟩


/-- Solving through the Schur complement: `T̂⁻¹ k̂ = (M⁻¹ k)` on the first block. With
`M - i P₁` in place of `M` this is the second identity of (38.16); with a source
supported on the second block it is the elimination of the exterior behind a port. -/
theorem schur_solve {M : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hM : IsUnit M.det)
    (h₂₂ : IsUnit M.toBlocks₂₂.det) (k : α ⊕ β → ℂ) :
    (schurC M)⁻¹ *ᵥ schurK M k = fun a => (M⁻¹ *ᵥ k) (Sum.inl a) := by
  rw [(schur_inv hM h₂₂).2]
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  generalize M⁻¹ = X at h1 ⊢
  have e : Matrix.fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ *
      Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ =
      Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ) := by
    rw [Matrix.fromBlocks_one, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks]
    exact h1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at e
  obtain ⟨-, e12, -, -⟩ := e
  have hD : M.toBlocks₂₂ * M.toBlocks₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ h₂₂
  have h3 : X.toBlocks₁₂ = -(X.toBlocks₁₁ * M.toBlocks₁₂ * M.toBlocks₂₂⁻¹) := by
    have h4 : X.toBlocks₁₂ * M.toBlocks₂₂ = -(X.toBlocks₁₁ * M.toBlocks₁₂) :=
      eq_neg_of_add_eq_zero_right e12
    calc X.toBlocks₁₂ = X.toBlocks₁₂ * M.toBlocks₂₂ * M.toBlocks₂₂⁻¹ := by
          rw [Matrix.mul_assoc, hD, Matrix.mul_one]
      _ = _ := by rw [h4, Matrix.neg_mul]
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks X, Matrix.fromBlocks_mulVec]
  have h5 : X.toBlocks₁₁ *ᵥ schurK M k =
      X.toBlocks₁₁ *ᵥ (k ∘ Sum.inl) + X.toBlocks₁₂ *ᵥ (k ∘ Sum.inr) := by
    rw [h3, Matrix.neg_mulVec, schurK, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, sub_eq_add_neg]
    rfl
  funext a
  rw [h5]
  rfl


omit [Fintype α] in

/-- Subtracting `i` on the retained block commutes with the Schur complement. -/
theorem schurC_sub_proj (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) (z : ℂ) :
    schurC (M - z • Matrix.fromBlocks 1 0 0 0) = schurC M - z • 1 ∧
      schurK (M - z • Matrix.fromBlocks 1 0 0 0) = schurK M := by
  have h12 : (M - z • Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ)).toBlocks₁₂ =
      M.toBlocks₁₂ := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have h21 : (M - z • Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ)).toBlocks₂₁ =
      M.toBlocks₂₁ := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h22 : (M - z • Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ)).toBlocks₂₂ =
      M.toBlocks₂₂ := by
    ext i j; simp [Matrix.toBlocks₂₂]
  have h11 : (M - z • Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ)).toBlocks₁₁ =
      M.toBlocks₁₁ - z • 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  constructor
  · rw [schurC, schurC, h11, h12, h21, h22]
    abel
  · funext k
    simp [schurK, h12, h22]

end Schur

/-- The symmetric matrix `[[c - i, 1], [1, -2i]]` on two points, with `c` real. -/
local notation "exA(" c ")" =>
  (!![((c : ℝ) : ℂ) - Complex.I, 1; 1, -2 * Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The coordinate projection onto the first point of two. -/
local notation "exP" => (Matrix.diagonal ![(1 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ)

/-- The symmetric `2 × 2` block matrix `[[-i, 1], [1, -2i]]` with `1 × 1` blocks. -/
local notation "exB" =>
  (Matrix.fromBlocks (Matrix.of fun _ _ => -Complex.I : Matrix Unit Unit ℂ)
    (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
    (Matrix.of fun _ _ => -2 * Complex.I : Matrix Unit Unit ℂ))

end Anderson2D.Boundary
