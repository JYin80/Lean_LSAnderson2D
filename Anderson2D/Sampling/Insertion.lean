module

public import Anderson2D.Sampling.InsertLower
public import Anderson2D.Sampling.InsertUpper
public import Anderson2D.Boundary.GaussLayer
public import Anderson2D.Boundary.DeletedArc
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Insertion at a marked site, (39.5)

The law of the potential on `𝒟`, the exterior layer and the strength at the centre, over both
branches of the cell law, and the insertion bound (39.5) conditional on the data beyond
`𝒟 ∪ ℬ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Sampling

open Anderson2D.Transmission Anderson2D.Transmission.Resonant Anderson2D.Boundary

/-- The law on `𝒟 ⊕ ℬ` with the strength at the centre: the marked branch (subdensity `p f`,
status `(t, d) ∼ st`, strength `σ t`, root shifted by `d`) plus the unmarked branch
(subdensity `φ_M - p f_c`, strength `0`), with i.i.d. `N(0, M⁻¹)` streets and layer. -/
def insertLaw (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ) (cc : CellChoice (cellSide M))
    (st : Measure (ℝ × ℝ)) :
    Measure ((SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ) :=
  ((((volume.withDensity fun y =>
        ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y)).prod st).prod
      ((Measure.pi fun _ : SqIdx (8 * cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
        (gaussLayer (80 * (8 * cellSide M) - 12) M))).map
      fun p => (sqPot (cellSide M) (rootShift (cellSide M) p.1.2.2 p.1.1) p.2.1, p.2.2,
        markProb M * p.1.2.1)) +
  (((volume.withDensity fun y => ENNReal.ofReal (gaussDens M y -
        markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y)).prod
      ((Measure.pi fun _ : SqIdx (8 * cellSide M) => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
        (gaussLayer (80 * (8 * cellSide M) - 12) M))).map
      fun p => (sqPot (cellSide M) p.1 p.2.1, p.2.2, 0))

/-! ### Resolvent bounds under absorption -/

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Absorption `δ > 0` makes a matrix invertible. -/
private theorem insertion_isUnit {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ) (h : AbsorbsOn A 1 δ) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := h v
  rw [hAv, dotProduct_zero, Complex.zero_im, neg_zero, Matrix.one_mulVec] at h1
  have hnn : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : vecSq v = 0 := le_antisymm (by nlinarith) hnn
  apply hv
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i (Finset.mem_univ _)
  simpa using this

/-- Absorption `δ > 0` bounds the solution: `‖A⁻¹ b‖² ≤ δ⁻² ‖b‖²`. -/
private theorem insertion_inv_le {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 < δ) (h : AbsorbsOn A 1 δ)
    (b : ι → ℂ) : vecSq (A⁻¹ *ᵥ b) ≤ vecSq b / δ ^ 2 := by
  have h1 := proj_inv_le hδ (Matrix.mul_one 1) Matrix.conjTranspose_one (insertion_isUnit hδ h)
    h b
  rw [Matrix.one_mul, Matrix.mul_one] at h1
  calc vecSq (A⁻¹ *ᵥ b) ≤ (1 / δ) ^ 2 * vecSq b := h1
    _ = vecSq b / δ ^ 2 := by field_simp

omit [DecidableEq ι] in
/-- The pairing `v* v` is the squared norm of `v`. -/
private theorem insertion_star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = (vecSq v : ℂ) := by
  simp only [dotProduct, vecSq, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for the pairing `v* w`. -/
private theorem insertion_cs (v w : ι → ℂ) : ‖star v ⬝ᵥ w‖ ^ 2 ≤ vecSq v * vecSq w := by
  have h1 : ‖star v ⬝ᵥ w‖ ≤ ∑ j, ‖v j‖ * ‖w j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [Pi.star_apply, norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖w j‖)
  calc ‖star v ⬝ᵥ w‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖w j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- The quadratic form of a real diagonal matrix is real. -/
private theorem insertion_dot_diag (d : ι → ℝ) (x : ι → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ x) =
      ((∑ p, d p * ‖x p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, show (starRingEnd ℂ) (x p) * ((d p : ℂ) * x p) =
    (d p : ℂ) * ((starRingEnd ℂ) (x p) * x p) by ring, Complex.conj_mul']
  push_cast
  ring

end Generic

/-! ### The weight `ρ` is at most `δ⁻¹ ‖k‖²` -/

section Weight
variable {m : ℕ}

private theorem insertion_proj_herm (fr : LayerFrame) :
    (layerProj (m := m) fr)ᴴ = layerProj fr := by
  ext p q
  simp only [layerProj, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The complex lift of the adapted basis has orthonormal columns. -/
private theorem insertion_basis (fr : LayerFrame) :
    ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ *
        (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) = 1 := by
  obtain ⟨h1, -⟩ := layerBasis_orthogonal (m := m) fr
  ext c c'
  have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (congrFun h1 c) c')
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
  push_cast at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
  rw [this]
  split_ifs <;> simp

/-- `Π = O E₁ Oᵀ`, with `E₁` the projection onto the retained coordinates. -/
private theorem insertion_proj_eq (fr : LayerFrame) :
    layerProj (m := m) fr = (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) *
      Matrix.fromBlocks (1 : Matrix (RetIdx m) (RetIdx m) ℂ) 0 0 (0 : Matrix (Fin 4) (Fin 4) ℂ) *
      ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ := by
  ext p q
  simp [layerProj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private theorem insertion_proj_idem (fr : LayerFrame) :
    layerProj (m := m) fr * layerProj fr = layerProj fr := by
  have h1 := insertion_basis (m := m) fr
  set O := (layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ)
  set E := Matrix.fromBlocks (1 : Matrix (RetIdx m) (RetIdx m) ℂ) 0 0
    (0 : Matrix (Fin 4) (Fin 4) ℂ)
  have hE : E * E = E := by simp [E, Matrix.fromBlocks_multiply]
  rw [insertion_proj_eq]
  have e : O * E * Oᵀ * (O * E * Oᵀ) = O * (E * (Oᵀ * O) * E) * Oᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e, h1, Matrix.mul_one, hE]

/-- `v* Π v = ‖Π v‖²`. -/
private theorem insertion_proj_quad (fr : LayerFrame) (v : LayerIdx m → ℂ) :
    star v ⬝ᵥ (layerProj fr *ᵥ v) = (vecSq (layerProj fr *ᵥ v) : ℂ) := by
  conv_lhs => rw [← insertion_proj_idem fr, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← insertion_star_dot_self]
  congr 1
  rw [Matrix.star_mulVec, insertion_proj_herm]

/-- `ρ = ‖Π (T + diag(β) - iΠ)⁻¹ k‖² ≤ δ⁻¹ ‖k‖²` when `-Im T ⪰ δ`. -/
private theorem insertion_weight_le (fr : LayerFrame) (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hT : AbsorbsOn T 1 δ) (k : LayerIdx m → ℂ) (β : LayerIdx m → ℝ) :
    gaussWeight T fr k β ≤ vecSq k / δ := by
  set A := T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj fr with hA
  have hquad : ∀ v : LayerIdx m → ℂ,
      δ * vecSq v + vecSq (layerProj fr *ᵥ v) ≤ -(star v ⬝ᵥ (A *ᵥ v)).im := by
    intro v
    have h1 := hT v
    rw [Matrix.one_mulVec] at h1
    rw [hA, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, insertion_dot_diag, insertion_proj_quad]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, smul_eq_mul, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero]
    linarith
  have hK0 : 0 ≤ vecSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiv : 0 ≤ vecSq k / δ := div_nonneg hK0 hδ.le
  by_cases hU : IsUnit A.det
  · set z := A⁻¹ *ᵥ k
    have hAz : A *ᵥ z = k := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hU, Matrix.one_mulVec]
    have h1 := hquad z
    rw [hAz] at h1
    have h2 := insertion_cs z k
    have h3 : -(star z ⬝ᵥ k).im ≤ ‖star z ⬝ᵥ k‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    have hX : 0 ≤ vecSq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hY : 0 ≤ vecSq (layerProj fr *ᵥ z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hN := norm_nonneg (star z ⬝ᵥ k)
    change vecSq (layerProj fr *ᵥ z) ≤ vecSq k / δ
    set X := vecSq z
    set Y := vecSq (layerProj fr *ᵥ z)
    set K := vecSq k
    set N := ‖star z ⬝ᵥ k‖
    -- `δ X + Y ≤ N` and `N² ≤ X K`
    have h4 : δ * X + Y ≤ N := h1.trans h3
    have h5 : (δ * X + Y) ^ 2 ≤ X * K := (pow_le_pow_left₀ (by positivity) h4 2).trans h2
    have hδX : 0 ≤ δ * X := mul_nonneg hδ.le hX
    have h6 : δ ^ 2 * X ≤ K := by
      rcases hX.eq_or_lt with h0 | hpos
      · rw [← h0]; simpa using hK0
      · have : (δ * X) ^ 2 ≤ X * K :=
          le_trans (pow_le_pow_left₀ hδX (by linarith) 2) h5
        nlinarith
    have h7 : Y ^ 2 ≤ (K / δ) ^ 2 := by
      have : Y ^ 2 ≤ X * K := le_trans (pow_le_pow_left₀ hY (by linarith) 2) h5
      have e : (K / δ) ^ 2 = K / δ ^ 2 * K := by field_simp
      rw [e]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hK0)
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (abs_le_of_sq_le_sq' h7 hdiv).2
  · have : A⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit A hU
    change vecSq (layerProj fr *ᵥ (A⁻¹ *ᵥ k)) ≤ vecSq k / δ
    rw [this, Matrix.zero_mulVec, Matrix.mulVec_zero]
    simpa [vecSq] using hdiv

end Weight

/-! ### The local solution is at most `δ⁻¹ ‖k‖` -/

private theorem insertion_adj_symm (L : ℕ) : (sqAdj L)ᵀ = sqAdj L := by
  ext i j
  simp only [Matrix.transpose_apply, sqAdj, planeAdj]
  congr 1
  apply propext
  omega

private theorem insertion_split (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) :
    localMat L x E D T β =
      (Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E) (sqCoupling L)
        (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.fromBlocks (Matrix.diagonal fun i => -(Complex.I * D i)) 0 0 T := by
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · by_cases h : p = q
    · subst h; simp [localMat]; ring
    · simp [localMat, Matrix.diagonal_apply_ne _ h]
  · simp [localMat]
  · simp [localMat]
  · by_cases h : p = q
    · subst h; simp [localMat]; ring
    · simp [localMat, Matrix.diagonal_apply_ne _ h]

private theorem insertion_herm (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ)
    (β : LayerIdx (80 * L - 12) → ℝ) :
    ((Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E) (sqCoupling L)
        (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ))).IsHermitian := by
  have hA := insertion_adj_symm L
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · have := congrFun (congrFun hA p) q
    simp only [Matrix.transpose_apply] at this
    by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, this, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · by_cases h : p = q
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- `Im ⟨ψ, 𝒦⁻¹ψ⟩ = -Σ D |ψ_𝒟|² + Im ⟨ψ_ℬ, T ψ_ℬ⟩`. -/
private theorem insertion_quad (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (ψ : SqIdx L ⊕ LayerIdx (80 * L - 12) → ℂ) :
    (star ψ ⬝ᵥ (localMat L x E D T β *ᵥ ψ)).im =
      -(∑ a, D a * ‖ψ (Sum.inl a)‖ ^ 2) +
        (star (ψ ∘ Sum.inr) ⬝ᵥ (T *ᵥ (ψ ∘ Sum.inr))).im := by
  have h0 : (star ψ ⬝ᵥ (((Matrix.fromBlocks (sqAdj L + Matrix.diagonal fun i => x i - E)
      (sqCoupling L) (sqCoupling L)ᵀ (Matrix.diagonal β)).map (fun t : ℝ => (t : ℂ))) *ᵥ ψ)).im =
      0 := (insertion_herm L x E β).im_star_dotProduct_mulVec_self ψ
  rw [insertion_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im, h0, zero_add]
  rw [Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    add_zero, zero_add, Pi.star_apply, Function.comp_apply, Complex.add_im, Complex.im_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_diagonal, Complex.star_def, mul_comm, mul_assoc, Function.comp_apply,
    Complex.mul_conj']
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Absorption of the local matrix: `-Im 𝒦⁻¹ ⪰ δ`. -/
private theorem insertion_absorb (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) {δ : ℝ} (hT : AbsorbsOn T 1 δ) (hD : ∀ a, δ ≤ D a) :
    AbsorbsOn (localMat L x E D T β) 1 δ := by
  intro ψ
  rw [Matrix.one_mulVec, insertion_quad]
  have h1 := hT (ψ ∘ Sum.inr)
  rw [Matrix.one_mulVec] at h1
  have h2 : δ * ∑ a, ‖ψ (Sum.inl a)‖ ^ 2 ≤ ∑ a, D a * ‖ψ (Sum.inl a)‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hD a) (sq_nonneg _)
  have h3 : vecSq ψ = (∑ a, ‖ψ (Sum.inl a)‖ ^ 2) + vecSq (ψ ∘ Sum.inr) := by
    simp only [vecSq, Fintype.sum_sum_type, Function.comp_apply]
  rw [h3]
  linarith

/-- `‖1_X u‖² ≤ δ⁻² ‖k‖²` for the local solution with dampings at least `δ > 0`. -/
private theorem insertion_sol_le (L : ℕ) (x : SqIdx L → ℝ) (E : ℝ) (D : SqIdx L → ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (β : LayerIdx (80 * L - 12) → ℝ) (k : LayerIdx (80 * L - 12) → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hT : AbsorbsOn T 1 δ) (hD : ∀ a, δ ≤ D a) (X : Finset (SqIdx L)) :
    ∑ i ∈ X, ‖localSol L x E D T β k (Sum.inl i)‖ ^ 2 ≤ vecSq k / δ ^ 2 := by
  have h := insertion_inv_le hδ (insertion_absorb L x E D T β hT hD)
    (Sum.elim (0 : SqIdx L → ℂ) k)
  have e : vecSq (Sum.elim (0 : SqIdx L → ℂ) k) = vecSq k := by
    simp [vecSq, Fintype.sum_sum_type]
  rw [e] at h
  refine le_trans ?_ h
  change ∑ i ∈ X, ‖(localSol L x E D T β k) (Sum.inl i)‖ ^ 2 ≤
    ∑ j, ‖(localSol L x E D T β k) j‖ ^ 2
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i ∈ X, ‖(localSol L x E D T β k) (Sum.inl i)‖ ^ 2 ≤
      ∑ i, ‖(localSol L x E D T β k) (Sum.inl i)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun _ _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ q, ‖(localSol L x E D T β k) (Sum.inr q)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ### `𝒟` as the cell slots and the streets -/

private theorem insertion_mem_cell (L : ℕ) (x : Plane) : x ∈ cellSet L ↔
    x.1.natAbs ≤ 10 * L ∧ x.2.natAbs ≤ 10 * L ∧ ¬ (x.1.natAbs = 10 * L ∧ x.2.natAbs = 10 * L) := by
  simp only [cellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The plane points of the cell slots are distinct. -/
private theorem insertion_slotPlane_inj (Lc : ℕ) (hLc : 1 ≤ Lc) :
    Function.Injective (slotPlane Lc) := by
  have hL := layerSite_spec Lc hLc
  have h0 : (0 : Plane) ∈ cellSet Lc := by
    rw [insertion_mem_cell]; simp; omega
  have hlay : ∀ q, layerSite Lc q ∉ cellSet Lc := fun q => by
    have : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [hL.2] at this; exact this.1
  have hx : ∀ x : punctSet Lc, (x : Plane) ∈ cellSet Lc ∧ (x : Plane) ≠ 0 := fun x =>
    ⟨(Finset.mem_erase.1 x.property).2, (Finset.mem_erase.1 x.property).1⟩
  rintro (_ | (x | q)) (_ | (x' | q')) h <;> simp only [slotPlane] at h
  · rfl
  · exact absurd h.symm (hx x').2
  · exact absurd (h ▸ h0) (hlay q')
  · exact absurd h (hx x).2
  · exact congrArg (fun z => some (Sum.inl z)) (Subtype.ext h)
  · exact absurd (h ▸ (hx x).1) (hlay q')
  · exact absurd (h ▸ h0 : layerSite Lc q ∈ cellSet Lc) (hlay q)
  · exact absurd (h.symm ▸ (hx x').1) (hlay q)
  · exact congrArg (fun z => some (Sum.inr z)) (hL.1 h)

/-- The cell slots other than the root lie in the punctured square of radius `80 L_c`. -/
private theorem insertion_slot_mem (Lc : ℕ) (hLc : 1 ≤ Lc)
    (s : punctSet Lc ⊕ LayerIdx (80 * Lc - 12)) : slotPlane Lc (some s) ∈ punctSet (8 * Lc) := by
  have hL := layerSite_spec Lc hLc
  rw [punctSet, Finset.mem_erase, insertion_mem_cell]
  rcases s with x | q
  · have hx := (Finset.mem_erase.1 x.property)
    have hc := hx.2
    rw [insertion_mem_cell] at hc
    simp only [slotPlane]
    exact ⟨hx.1, by omega, by omega, by omega⟩
  · have : layerSite Lc q ∈ Set.range (layerSite Lc) := ⟨q, rfl⟩
    rw [hL.2] at this
    obtain ⟨hy, x, hxc, hadj⟩ := this
    simp only [slotPlane]
    rw [insertion_mem_cell] at hxc
    unfold planeAdj at hadj
    refine ⟨fun h0 => hy ?_, by omega, by omega, by omega⟩
    rw [h0, insertion_mem_cell]; simp; omega

private theorem insertion_sqPlane_inj (L : ℕ) : Function.Injective (sqPlane L) := by
  have hne : ∀ y : punctSet L, (y : Plane) ≠ 0 := fun y h => by
    have := y.property; rw [h] at this; simp [punctSet] at this
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm (hne b)
  · exact absurd h (hne a)
  · exact congrArg some (Subtype.ext h)

/-- The cell slots embed into `𝒟`, compatibly with their positions in the plane. -/
private theorem insertion_pos_ex (Lc : ℕ) (hLc : 1 ≤ Lc) :
    ∃ pos : CellSlot Lc → SqIdx (8 * Lc), Function.Injective pos ∧
      ∀ σ, sqPlane (8 * Lc) (pos σ) = slotPlane Lc σ := by
  let pos : CellSlot Lc → SqIdx (8 * Lc) := fun σ => match σ with
    | none => none
    | some s => some ⟨slotPlane Lc (some s), insertion_slot_mem Lc hLc s⟩
  have hplane : ∀ σ, sqPlane (8 * Lc) (pos σ) = slotPlane Lc σ := by
    intro σ
    rcases σ with _ | s <;> rfl
  refine ⟨pos, fun a b h => ?_, hplane⟩
  have := congrArg (sqPlane (8 * Lc)) h
  rw [hplane, hplane] at this
  exact insertion_slotPlane_inj Lc hLc this

/-- The potential on `𝒟` at a cell slot is the cell coordinate. -/
private theorem insertion_sqPot_slot (Lc : ℕ) (hLc : 1 ≤ Lc) (y : CellCoord Lc)
    (g : SqIdx (8 * Lc) → ℝ) (s : CellSlot Lc) (i : SqIdx (8 * Lc))
    (h : slotPlane Lc s = sqPlane (8 * Lc) i) : sqPot Lc y g i = y s := by
  have hinj := insertion_slotPlane_inj Lc hLc
  unfold sqPot
  split_ifs with h'
  · exact congrArg y (hinj (h'.choose_spec.trans h.symm))
  · exact absurd ⟨s, h⟩ h'

/-- The potential on `𝒟` off the cell slots is the street value. -/
private theorem insertion_sqPot_street (Lc : ℕ) (y : CellCoord Lc) (g : SqIdx (8 * Lc) → ℝ)
    (i : SqIdx (8 * Lc)) (h : ¬ ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i) :
    sqPot Lc y g i = g i := by
  unfold sqPot
  split_ifs
  rfl

/-- Shifting the root shifts the potential at the centre of `𝒟`. -/
private theorem insertion_sqPot_shift (Lc : ℕ) (hLc : 1 ≤ Lc) (d : ℝ) (y : CellCoord Lc)
    (g : SqIdx (8 * Lc) → ℝ) :
    sqPot Lc (rootShift Lc d y) g = sqPot Lc y g + Pi.single none d := by
  funext i
  rw [Pi.add_apply]
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · obtain ⟨s, hs⟩ := h
    rw [insertion_sqPot_slot Lc hLc _ g s i hs, insertion_sqPot_slot Lc hLc _ g s i hs]
    rcases i with _ | p
    · have : s = none := insertion_slotPlane_inj Lc hLc hs
      subst this
      simp [rootShift]
    · have hs0 : s ≠ none := by
        rintro rfl
        have hp := (Finset.mem_erase.1 p.property).1
        exact hp hs.symm
      simp [rootShift, Function.update_of_ne hs0]
  · rw [insertion_sqPot_street Lc _ g i h, insertion_sqPot_street Lc _ g i h]
    have hi : i ≠ none := by
      rintro rfl
      exact h ⟨none, rfl⟩
    simp [hi]

/-- The map from the cell coordinates and the streets to the potential on `𝒟` is measurable. -/
private theorem insertion_sqPot_meas (Lc : ℕ) :
    Measurable fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · have : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc p.1 p.2 i) =
        fun p => p.1 h.choose := by
      funext p; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp measurable_fst
  · have : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc p.1 p.2 i) =
        fun p => p.2 i := by
      funext p; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp measurable_snd

/-- The potential on `𝒟` reads every coordinate of a product law once: the image of the product
of `N` over the cell slots and over `𝒟` is the product of `N` over `𝒟`. -/
private theorem insertion_sqPot_map (Lc : ℕ) (hLc : 1 ≤ Lc) (N : Measure ℝ)
    [IsProbabilityMeasure N] :
    ((Measure.pi fun _ : CellSlot Lc => N).prod (Measure.pi fun _ : SqIdx (8 * Lc) => N)).map
        (fun p => sqPot Lc p.1 p.2) = Measure.pi fun _ : SqIdx (8 * Lc) => N := by
  classical
  obtain ⟨pos, hpinj, hpos⟩ := insertion_pos_ex Lc hLc
  let P : SqIdx (8 * Lc) → Prop := fun i => ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  have hP : ∀ i, P i ↔ ∃ σ, pos σ = i := by
    intro i
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, insertion_sqPlane_inj _ ?_⟩
      rw [hpos]; exact hσ
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, (hpos σ).symm⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (insertion_sqPot_meas Lc) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc p.1 p.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun σ => s (pos σ)) ×ˢ
        Set.univ.pi (fun i => if P i then Set.univ else s i) := by
    ext ⟨y, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun σ => ?_, fun i => ?_⟩
      · have := h (pos σ)
        rwa [insertion_sqPot_slot Lc hLc y g σ (pos σ) (hpos σ).symm]
          at this
      · split_ifs with hi
        · trivial
        · have := h i
          rwa [insertion_sqPot_street Lc y g i hi] at this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : P i
      · obtain ⟨σ, rfl⟩ := (hP i).1 hi
        rw [insertion_sqPot_slot Lc hLc y g σ (pos σ) (hpos σ).symm]
        exact h1 σ
      · rw [insertion_sqPot_street Lc y g i hi]
        simpa [hi] using h2 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have h1 : ∏ i, N (if P i then Set.univ else s i) =
      ∏ i ∈ Finset.univ.filter fun i => ¬ P i, N (s i) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp_all
  have h2 : ∏ σ, N (s (pos σ)) = ∏ i ∈ Finset.univ.filter P, N (s i) := by
    have himg : Finset.univ.filter P = Finset.univ.image pos := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact hP i
    rw [himg, Finset.prod_image fun a _ b _ h => hpinj h]
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]

/-! ### The branch laws on `𝒟` are dominated by the Gaussian product -/

section Laws
variable {ι : Type*} [Fintype ι]

/-- The product of `N(0, v)` laws, `v ≠ 0`, has the product of the one-dimensional densities. -/
private lemma insertion_pi_gauss {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : ι => gaussianReal 0 v) =
      volume.withDensity fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have key : (Set.univ.pi s).indicator
      (fun z : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 v) (z i)) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 v)) :=
    fun i => (integrable_gaussianPDFReal 0 v).indicator (hs i)
  have hnn : ∀ i x, 0 ≤ (s i).indicator (gaussianPDFReal 0 v) x :=
    fun i x => Set.indicator_nonneg (fun y _ => gaussianPDFReal_nonneg 0 v y) x
  rw [withDensity_apply _ hpi, ← lintegral_indicator hpi, key,
    ← ofReal_integral_eq_lintegral_ofReal
      (show Integrable _ (volume : Measure (ι → ℝ)) from Integrable.fintype_prod hint)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hnn i (z i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply 0 hv, ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall (hnn i))]
  congr 1
  funext x
  by_cases hx : x ∈ s i
  · simp [Set.indicator_of_mem hx, gaussianPDF]
  · simp [Set.indicator_of_notMem hx]

/-- `φ_M` is the density of i.i.d. `N(0, M⁻¹)` coordinates. -/
private lemma insertion_gaussDens {M : ℝ} (hM : 0 < M) :
    volume.withDensity (fun z : ι → ℝ => ENNReal.ofReal (gaussDens M z)) =
      Measure.pi fun _ : ι => gaussianReal 0 (Real.toNNReal M⁻¹) := by
  have hv : Real.toNNReal M⁻¹ ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  rw [insertion_pi_gauss hv]
  rfl

end Laws

/-- The bump law of positive half-width is a probability measure. -/
private theorem insertion_bumpLaw_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hint : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
  refine ⟨?_⟩
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => div_nonneg (h2 _) hw.le),
    integral_div, Measure.integral_comp_div, h1, smul_eq_mul, abs_of_pos hw, mul_one,
    div_self hw.ne', ENNReal.ofReal_one]

/-- `unif[-r, r]` is a probability measure. -/
private theorem insertion_unif_prob {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (unifLaw r) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hr]

/-- The marked law of a cell with positive response is a probability measure. -/
private theorem insertion_cellMarked_prob (L : ℕ) (hL : 1 ≤ L) (D₁ D₂ Db : ℝ) (cc : CellChoice L)
    (hε : 0 < shellResp L cc.v₀ cc.E) : IsProbabilityMeasure (cellMarked L D₁ D₂ Db cc) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set ε := shellResp L cc.v₀ cc.E
  have hw0 : 0 < (L : ℝ) ^ (-D₂) := Real.rpow_pos_of_pos hLpos _
  have hb0 : 0 < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  have ha0 : 0 < (L : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
  have : ∀ x, IsProbabilityMeasure (bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x)) := by
    intro x
    refine insertion_bumpLaw_prob ?_
    unfold jitterWidth; split_ifs
    · exact mul_pos hε hw0
    · exact hw0
  have : IsProbabilityMeasure (bumpLaw 1) := insertion_bumpLaw_prob one_pos
  have : IsProbabilityMeasure (bumpLaw ((L : ℝ) ^ (-Db))) := insertion_bumpLaw_prob hb0
  have : IsProbabilityMeasure (unifLaw ((L : ℝ) ^ (-Db))) := insertion_unif_prob hb0
  have : IsProbabilityMeasure (unifLaw ((L : ℝ) ^ (-D₁))) := insertion_unif_prob ha0
  have : IsProbabilityMeasure (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))) := by
    change IsProbabilityMeasure ((Measure.pi fun _ : LayerVar => unifLaw ((L : ℝ) ^ (-Db))).prod
      (Measure.pi fun _ : LayerIdx (80 * L - 12) => bumpLaw ((L : ℝ) ^ (-Db))))
    infer_instance
  unfold cellMarked markedLaw markedPrior
  infer_instance

/-- The marked subdensity `p f` is `p` times the marked law. -/
private theorem insertion_marked_eq (L : ℕ) (D₁ D₂ Db : ℝ) (cc : CellChoice L)
    [IsFiniteMeasure (cellMarked L D₁ D₂ Db cc)] (hac : cellMarked L D₁ D₂ Db cc ≪ volume)
    {p : ℝ} (hp : 0 ≤ p) :
    volume.withDensity (fun y => ENNReal.ofReal (p * markedDens L D₁ D₂ Db cc y)) =
      ENNReal.ofReal p • cellMarked L D₁ D₂ Db cc := by
  have hfin := Measure.rnDeriv_lt_top (cellMarked L D₁ D₂ Db cc) volume
  have : (cellMarked L D₁ D₂ Db cc).HaveLebesgueDecomposition volume :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  rw [← withDensity_smul _ (Measure.measurable_rnDeriv _ _)]
  refine withDensity_congr_ae ?_
  filter_upwards [hfin] with y hy
  simp only [markedDens, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal hy.ne]

/-- The sampling map of the marked branch on `𝒟` is measurable. -/
private theorem insertion_shiftPot_meas (Lc : ℕ) (d : ℝ) :
    Measurable fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) =>
      sqPot Lc (rootShift Lc d p.1) p.2 := by
  have hr : Measurable fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => rootShift Lc d p.1 :=
    (density_rootShift_meas Lc).comp (measurable_fst.prodMk measurable_const)
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · have : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc (rootShift Lc d p.1) p.2 i) =
        fun p => rootShift Lc d p.1 h.choose := by
      funext p; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hr
  · have : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) => sqPot Lc (rootShift Lc d p.1) p.2 i) =
        fun p => p.2 i := by
      funext p; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp measurable_snd

/-- `(x, r) ↦ x + r e_o` is measurable. -/
private theorem insertion_pair_meas (L : ℕ) :
    Measurable fun p : (SqIdx L → ℝ) × ℝ => p.1 + Pi.single none p.2 := by
  have hs1 : Measurable fun r : ℝ => (Pi.single none r : SqIdx L → ℝ) :=
    measurable_pi_iff.mpr fun j => by
      by_cases hj : j = none
      · subst hj; simp only [Pi.single_eq_same]; exact measurable_id
      · simp [hj]
  exact measurable_fst.add (hs1.comp measurable_snd)

/-- A cell law below `φ_M`, with i.i.d. `N(0, M⁻¹)` streets and the root shifted by `d`, is
dominated on `𝒟` with mass `1`. -/
private theorem insertion_dom (Lc : ℕ) (hLc : 1 ≤ Lc) {M : ℝ} (hM : 0 < M)
    (ν : Measure (CellCoord Lc))
    (hν : ν ≤ volume.withDensity fun y => ENNReal.ofReal (gaussDens M y)) (d : ℝ) :
    SqDominated (8 * Lc) ((ν.prod (Measure.pi fun _ : SqIdx (8 * Lc) =>
      gaussianReal 0 (Real.toNNReal M⁻¹))).map fun p => sqPot Lc (rootShift Lc d p.1) p.2) M 1 := by
  set N := gaussianReal 0 (Real.toNNReal M⁻¹)
  set gp := Measure.pi fun _ : SqIdx (8 * Lc) => N
  refine ⟨Measure.dirac d, inferInstance, by simp, ?_⟩
  have hadd : Measurable fun x : SqIdx (8 * Lc) → ℝ => x + Pi.single none d :=
    measurable_id.add_const _
  have hpair := insertion_pair_meas (8 * Lc)
  calc ((ν.prod gp).map fun p => sqPot Lc (rootShift Lc d p.1) p.2)
      ≤ (((Measure.pi fun _ : CellSlot Lc => N).prod gp).map
          fun p => sqPot Lc (rootShift Lc d p.1) p.2) :=
        Measure.map_mono (Measure.prod_mono (hν.trans (insertion_gaussDens hM).le) le_rfl)
          (insertion_shiftPot_meas Lc d)
    _ = ((((Measure.pi fun _ : CellSlot Lc => N).prod gp).map fun p => sqPot Lc p.1 p.2).map
          fun x => x + Pi.single none d) := by
        have hf : (fun p : CellCoord Lc × (SqIdx (8 * Lc) → ℝ) =>
            sqPot Lc (rootShift Lc d p.1) p.2) =
            (fun x => x + Pi.single none d) ∘ (fun p => sqPot Lc p.1 p.2) := by
          funext p
          exact insertion_sqPot_shift Lc hLc d p.1 p.2
        rw [hf, Measure.map_map hadd (insertion_sqPot_meas Lc)]
    _ = gp.map fun x => x + Pi.single none d := by rw [insertion_sqPot_map Lc hLc N]
    _ = (gp.prod (Measure.dirac d)).map fun p => p.1 + Pi.single none p.2 := by
        have hf : (fun x : SqIdx (8 * Lc) → ℝ => x + Pi.single none d) =
            (fun p : (SqIdx (8 * Lc) → ℝ) × ℝ => p.1 + Pi.single none p.2) ∘
              fun x => (x, d) := by
          funext x
          simp only [Function.comp_apply]
        rw [Measure.prod_dirac, Measure.map_map hpair measurable_prodMk_right, hf]

/-- A law dominated with mass `K` has total mass at most `K`. -/
private theorem insertion_dom_mass {L : ℕ} {μ : Measure (SqIdx L → ℝ)} {M K : ℝ}
    (h : SqDominated L μ M K) : μ Set.univ ≤ ENNReal.ofReal K := by
  obtain ⟨ν, hν, hνK, hle⟩ := h
  have hpair := insertion_pair_meas L
  calc μ Set.univ ≤ (((Measure.pi fun _ : SqIdx L => gaussianReal 0 (Real.toNNReal M⁻¹)).prod
        ν).map fun p => p.1 + Pi.single none p.2) Set.univ := Measure.le_iff'.1 hle _
    _ = ν Set.univ := by
        rw [Measure.map_apply hpair MeasurableSet.univ, Set.preimage_univ, ← Set.univ_prod_univ,
          Measure.prod_prod, measure_univ, one_mul]
    _ ≤ _ := hνK

/-! ### Measurability of the local solution -/

/-- Entries of `A(a)⁻¹ b` are measurable in `a` for a continuous family `A`. -/
private theorem insertion_meas_solve {α n : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [Fintype n] [DecidableEq n] {A : α → Matrix n n ℂ}
    (hA : Continuous A) (b : n → ℂ) (j : n) : Measurable fun a => ((A a)⁻¹ *ᵥ b) j := by
  have he : (fun a => ((A a)⁻¹ *ᵥ b) j) =
      fun a => ∑ l, (A a).det⁻¹ * (A a).adjugate j l * b l := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]
  rw [he]
  refine Finset.measurable_sum _ fun l _ => ?_
  exact ((hA.matrix_det.measurable.inv).mul (((continuous_apply l).comp
    ((continuous_apply j).comp hA.matrix_adjugate)).measurable)).mul_const _

/-- The local matrix is continuous in the potentials, the dampings and the layer values. -/
private theorem insertion_localMat_cont {α : Type*} [TopologicalSpace α] (L : ℕ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) {x : α → SqIdx L → ℝ}
    {D : α → SqIdx L → ℝ} {β : α → LayerIdx (80 * L - 12) → ℝ} (hx : Continuous x)
    (hD : Continuous D) (hβ : Continuous β) :
    Continuous fun a => localMat L (x a) E (D a) T (β a) := by
  unfold localMat
  refine Continuous.matrix_fromBlocks (continuous_const.add (Continuous.matrix_diagonal ?_))
    continuous_const continuous_const (continuous_const.add (Continuous.matrix_diagonal ?_))
  · refine continuous_pi fun i => ?_
    have h1 : Continuous fun a => x a i := (continuous_apply i).comp hx
    have h2 : Continuous fun a => D a i := (continuous_apply i).comp hD
    fun_prop
  · refine continuous_pi fun q => ?_
    have h1 : Continuous fun a => β a q := (continuous_apply q).comp hβ
    fun_prop

/-- The dampings `c + a 1_o + e` are continuous in the strength `a`. -/
private theorem insertion_damp_cont {α : Type*} [TopologicalSpace α] {L : ℕ}
    (c e : SqIdx L → ℝ) {a : α → ℝ} (ha : Continuous a) :
    Continuous fun x => fun i : SqIdx L => c i + (if i = none then a x else 0) + e i := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = none
  · simp only [hi, ite_true]; fun_prop
  · simp only [hi, ite_false]; fun_prop

/-- The dampings `c + a 1_o` are continuous in the strength `a`. -/
private theorem insertion_damp_cont' {α : Type*} [TopologicalSpace α] {L : ℕ}
    (c : SqIdx L → ℝ) {a : α → ℝ} (ha : Continuous a) :
    Continuous fun x => fun i : SqIdx L => c i + (if i = none then a x else 0) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = none
  · simp only [hi, ite_true]; fun_prop
  · simp only [hi, ite_false]; fun_prop

/-! ### Iterated integrals over the two branches -/

section Fubini
variable {Y S G B W : Type*} [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace G]
  [MeasurableSpace B] [MeasurableSpace W]

/-- The marked branch as an iterated integral: the layer outside, then the status, then the
cell and the streets. -/
private theorem insertion_iter₁ (νY : Measure Y) (νS : Measure S) (νG : Measure G)
    (νB : Measure B) [SFinite νY] [SFinite νS] [SFinite νG] [SFinite νB]
    (Φ : (Y × S) × (G × B) → W) (hΦ : Measurable Φ) (H : W → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ w, H w ∂((νY.prod νS).prod (νG.prod νB)).map Φ =
      ∫⁻ b, ∫⁻ s, ∫⁻ yg, H (Φ ((yg.1, s), (yg.2, b))) ∂(νY.prod νG) ∂νS ∂νB := by
  set f := H ∘ Φ with hf
  have hfm : Measurable f := hH.comp hΦ
  rw [lintegral_map hH hΦ]
  change ∫⁻ ω, f ω ∂((νY.prod νS).prod (νG.prod νB)) = _
  rw [lintegral_prod_symm _ hfm.aemeasurable]
  rw [lintegral_prod_symm _ (hfm.lintegral_prod_left').aemeasurable]
  refine lintegral_congr fun b => ?_
  have h1 : ∀ g, ∫⁻ ys, f (ys, (g, b)) ∂(νY.prod νS) = ∫⁻ s, ∫⁻ y, f ((y, s), (g, b)) ∂νY ∂νS :=
    fun g => lintegral_prod_symm _ (hfm.comp (measurable_id.prodMk measurable_const)).aemeasurable
  simp_rw [h1]
  have hm : Measurable fun q : (G × S) × Y => f ((q.2, q.1.2), (q.1.1, b)) :=
    hfm.comp ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_const))
  rw [lintegral_lintegral_swap (f := fun g s => ∫⁻ y, f ((y, s), (g, b)) ∂νY)
    hm.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun s => ?_
  exact (lintegral_prod_symm _ (hfm.comp ((measurable_fst.prodMk measurable_const).prodMk
    (measurable_snd.prodMk measurable_const))).aemeasurable).symm

/-- The unmarked branch as an iterated integral: the layer outside, then the cell and the
streets. -/
private theorem insertion_iter₀ (νY : Measure Y) (νG : Measure G) (νB : Measure B)
    [SFinite νY] [SFinite νG] [SFinite νB]
    (Φ : Y × (G × B) → W) (hΦ : Measurable Φ) (H : W → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ w, H w ∂(νY.prod (νG.prod νB)).map Φ =
      ∫⁻ b, ∫⁻ yg, H (Φ (yg.1, (yg.2, b))) ∂(νY.prod νG) ∂νB := by
  set f := H ∘ Φ with hf
  have hfm : Measurable f := hH.comp hΦ
  rw [lintegral_map hH hΦ]
  change ∫⁻ ω, f ω ∂(νY.prod (νG.prod νB)) = _
  rw [lintegral_prod_symm _ hfm.aemeasurable]
  rw [lintegral_prod_symm _ (hfm.lintegral_prod_left').aemeasurable]
  refine lintegral_congr fun b => ?_
  exact (lintegral_prod_symm _ (hfm.comp (measurable_fst.prodMk
    (measurable_snd.prodMk measurable_const))).aemeasurable).symm

end Fubini

/-- The sampling map of the marked branch, jointly in the cell, the shift and the streets. -/
private theorem insertion_shiftPot_comp {α : Type*} [MeasurableSpace α] (Lc : ℕ)
    {y : α → CellCoord Lc} {d : α → ℝ} {g : α → SqIdx (8 * Lc) → ℝ} (hy : Measurable y)
    (hd : Measurable d) (hg : Measurable g) :
    Measurable fun a => sqPot Lc (rootShift Lc (d a) (y a)) (g a) := by
  have hr : Measurable fun a => rootShift Lc (d a) (y a) :=
    (density_rootShift_meas Lc).comp (hy.prodMk hd)
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · have : (fun a => sqPot Lc (rootShift Lc (d a) (y a)) (g a) i) =
        fun a => rootShift Lc (d a) (y a) h.choose := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hr
  · have : (fun a => sqPot Lc (rootShift Lc (d a) (y a)) (g a) i) = fun a => g a i := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hg

/-- The sampling map of the unmarked branch, jointly in the cell and the streets. -/
private theorem insertion_sqPot_comp {α : Type*} [MeasurableSpace α] (Lc : ℕ)
    {y : α → CellCoord Lc} {g : α → SqIdx (8 * Lc) → ℝ} (hy : Measurable y)
    (hg : Measurable g) : Measurable fun a => sqPot Lc (y a) (g a) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : ∃ s : CellSlot Lc, slotPlane Lc s = sqPlane (8 * Lc) i
  · have : (fun a => sqPot Lc (y a) (g a) i) = fun a => y a h.choose := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hy
  · have : (fun a => sqPot Lc (y a) (g a) i) = fun a => g a i := by
      funext a; unfold sqPot; split_ifs; rfl
    rw [this]
    exact (measurable_pi_apply _).comp hg

/-! ### Tails of the layer -/

section Tail
variable {m : ℕ}

/-- The Chernoff bound for a linear form of the Gaussian layer with coefficient square sum
at most `1`: `Pr(Σ a_p β_p ≥ R) ≤ e^{-M R²/2}`. -/
private theorem insertion_chernoff {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (a : LayerIdx m → ℝ)
    (ha : ∑ p, a p ^ 2 ≤ 1) :
    (gaussLayer m M).real {β | R ≤ ∑ p, a p * β p} ≤ Real.exp (-(M * R ^ 2) / 2) := by
  set v : ℝ≥0 := Real.toNNReal M⁻¹ with hv
  have hvr : (v : ℝ) = M⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hM.le)
  have : IsProbabilityMeasure (gaussLayer m M) := by
    unfold gaussLayer
    infer_instance
  have hprod : ∀ t : ℝ, (fun β : LayerIdx m → ℝ => Real.exp (t * ∑ p, a p * β p)) =
      fun β => ∏ p, (fun (p : LayerIdx m) (x : ℝ) => Real.exp (t * a p * x)) p (β p) := by
    intro t
    funext β
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => by ring_nf
  have hint : Integrable (fun β : LayerIdx m → ℝ => Real.exp ((M * R) * ∑ p, a p * β p))
      (gaussLayer m M) := by
    rw [hprod]
    unfold gaussLayer
    exact Integrable.fintype_prod fun p => integrable_exp_mul_gaussianReal _
  have h := measure_ge_le_exp_mul_mgf (μ := gaussLayer m M) (X := fun β => ∑ p, a p * β p) R
    (by positivity : 0 ≤ M * R) hint
  have hmgf : mgf (fun β => ∑ p, a p * β p) (gaussLayer m M) (M * R) =
      Real.exp (M⁻¹ * (M * R) ^ 2 * (∑ p, a p ^ 2) / 2) := by
    unfold mgf
    rw [hprod]
    unfold gaussLayer
    rw [integral_fintype_prod_eq_prod (fun (p : LayerIdx m) (x : ℝ) => Real.exp (M * R * a p * x))]
    have h1 : ∀ p, ∫ x, Real.exp (M * R * a p * x) ∂gaussianReal 0 (Real.toNNReal M⁻¹) =
        Real.exp (M⁻¹ * (M * R * a p) ^ 2 / 2) := by
      intro p
      have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal M⁻¹)) (M * R * a p)
      simp only [mgf, zero_mul, zero_add] at this
      rw [this, ← hv, hvr]
    simp only [h1, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hmgf, ← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have e : -(M * R) * R + M⁻¹ * (M * R) ^ 2 * (∑ p, a p ^ 2) / 2 =
      -(M * R ^ 2) + M * R ^ 2 * (∑ p, a p ^ 2) / 2 := by
    field_simp
  rw [e]
  have : 0 ≤ M * R ^ 2 := by positivity
  nlinarith

/-- `Pr(max_q |β_q| > R) ≤ 2 |ℬ| e^{-M R²/2}` for the Gaussian layer. -/
private theorem insertion_box_tail {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) :
    (gaussLayer m M).real {β | ∀ q, |β q| ≤ R}ᶜ ≤
      Fintype.card (LayerIdx m) * (2 * Real.exp (-(M * R ^ 2) / 2)) := by
  have : IsProbabilityMeasure (gaussLayer m M) := by
    unfold gaussLayer
    infer_instance
  have hsum : ∀ (q : LayerIdx m) (c : ℝ) (β : LayerIdx m → ℝ),
      ∑ p, (c * (Pi.single q (1 : ℝ) : LayerIdx m → ℝ) p) * β p = c * β q := by
    intro q c β
    simp [Pi.single_apply]
  have hsq : ∀ (q : LayerIdx m) (c : ℝ), c ^ 2 = 1 →
      ∑ p, (c * (Pi.single q (1 : ℝ) : LayerIdx m → ℝ) p) ^ 2 = 1 := by
    intro q c hc
    simp [Pi.single_apply, hc]
  have hsub : {β : LayerIdx m → ℝ | ∀ q, |β q| ≤ R}ᶜ ⊆ ⋃ q : LayerIdx m,
      ({β | R ≤ ∑ p, (1 * (Pi.single q (1 : ℝ) : LayerIdx m → ℝ) p) * β p} ∪
        {β | R ≤ ∑ p, ((-1) * (Pi.single q (1 : ℝ) : LayerIdx m → ℝ) p) * β p}) := by
    intro β hβ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hβ
    obtain ⟨q, hq⟩ := hβ
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, hsum]
    refine ⟨q, ?_⟩
    rcases lt_abs.mp hq with h | h
    · left; linarith
    · right; linarith
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have h1 : ∀ q : LayerIdx m, (gaussLayer m M).real
      ({β | R ≤ ∑ p, (1 * (Pi.single q (1 : ℝ) : LayerIdx m → ℝ) p) * β p} ∪
        {β | R ≤ ∑ p, ((-1) * (Pi.single q (1 : ℝ) : LayerIdx m → ℝ) p) * β p}) ≤
      2 * Real.exp (-(M * R ^ 2) / 2) := by
    intro q
    refine (measureReal_union_le _ _).trans ?_
    have h2 := insertion_chernoff hM hR _ (hsq q 1 (by norm_num)).le
    have h3 := insertion_chernoff hM hR _ (hsq q (-1) (by norm_num)).le
    linarith
  refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
  simp

end Tail

/-! ### Counting and the eventual inequalities -/

/-- `|𝒟| ≤ (20 L + 1)² + 1` and `|𝒵| ≤ (20 L + 1)²`. -/
private theorem insertion_card (L : ℕ) :
    (Fintype.card (SqIdx L) : ℝ) ≤ (20 * L + 1) ^ 2 + 1 ∧
      ((rimSet L).card : ℝ) ≤ (20 * L + 1) ^ 2 := by
  have hcell : (cellSet L).card ≤ (20 * L + 1) ^ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Int.card_Icc]
    have : (10 * (L : ℤ) + 1 - -(10 * (L : ℤ))).toNat = 20 * L + 1 := by omega
    rw [this, sq]
  have hp : (punctSet L).card ≤ (20 * L + 1) ^ 2 :=
    (Finset.card_erase_le).trans hcell
  have hr : (rimSet L).card ≤ (20 * L + 1) ^ 2 := (Finset.card_filter_le _ _).trans hcell
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_coe]
    exact_mod_cast Nat.add_le_add_right hp 1
  · exact_mod_cast hr

/-- `L_c ≤ 2M` for `M ≥ 1`. -/
private theorem insertion_side_le {M : ℝ} (hM : 1 ≤ M) : (cellSide M : ℝ) ≤ 2 * M := by
  have h1 : (cellSide M : ℝ) < M ^ (1 / 5 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  have h2 : M ^ (1 / 5 : ℝ) ≤ M := by
    calc M ^ (1 / 5 : ℝ) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      _ = M := Real.rpow_one M
  linarith

/-- The factor `C |𝒟| √M (1 + |𝒵|/M)` of (39.7) is at most `10¹¹ C M⁴`. -/
private theorem insertion_factor_le {M C : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) :
    C * Fintype.card (SqIdx (8 * cellSide M)) * Real.sqrt M *
        (1 + ((rimSet (8 * cellSide M)).card : ℝ) / M) * 1 ≤ 10 ^ 11 * C * M ^ 4 := by
  obtain ⟨h1, h2⟩ := insertion_card (8 * cellSide M)
  have hL := insertion_side_le hM
  have hM0 : 0 < M := by linarith
  have hLM : ((8 * cellSide M : ℕ) : ℝ) ≤ 16 * M := by push_cast; linarith
  have hb : (20 * ((8 * cellSide M : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * 10 ^ 5 * M ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((8 * cellSide M : ℕ) : ℝ) := Nat.cast_nonneg _
    have : 20 * ((8 * cellSide M : ℕ) : ℝ) + 1 ≤ 321 * M := by linarith
    calc (20 * ((8 * cellSide M : ℕ) : ℝ) + 1) ^ 2 ≤ (321 * M) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
      _ ≤ 2 * 10 ^ 5 * M ^ 2 := by nlinarith
  have hc1 : (Fintype.card (SqIdx (8 * cellSide M)) : ℝ) ≤ 3 * 10 ^ 5 * M ^ 2 := by
    have : (1 : ℝ) ≤ M ^ 2 := by nlinarith
    linarith
  have hc2 : 1 + ((rimSet (8 * cellSide M)).card : ℝ) / M ≤ 3 * 10 ^ 5 * M := by
    have : ((rimSet (8 * cellSide M)).card : ℝ) / M ≤ 2 * 10 ^ 5 * M := by
      rw [div_le_iff₀ hM0]; nlinarith
    linarith
  have hs : Real.sqrt M ≤ M := by
    rw [Real.sqrt_le_left hM0.le]; nlinarith
  have hc0 : (0 : ℝ) ≤ Fintype.card (SqIdx (8 * cellSide M)) := Nat.cast_nonneg _
  have hr0 : 0 ≤ 1 + ((rimSet (8 * cellSide M)).card : ℝ) / M := by positivity
  calc C * Fintype.card (SqIdx (8 * cellSide M)) * Real.sqrt M *
        (1 + ((rimSet (8 * cellSide M)).card : ℝ) / M) * 1
      ≤ C * (3 * 10 ^ 5 * M ^ 2) * M * (3 * 10 ^ 5 * M) * 1 := by
        gcongr
    _ = 9 * 10 ^ 10 * (C * M ^ 4) := by ring
    _ ≤ 10 ^ 11 * C * M ^ 4 := by
        have : 0 ≤ C * M ^ 4 := by positivity
        nlinarith

/-- `K M⁴ ≤ e^{εP/2}` for large `M`. -/
private theorem insertion_poly_exp (ε K : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → K * M ^ 4 ≤ Real.exp (ε * transP M / 2) := by
  refine ⟨max 1 (K * (Nat.factorial 10 : ℝ) / (ε / 2) ^ 10), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_of_max_le_left hM
  have hMK : K * (Nat.factorial 10 : ℝ) / (ε / 2) ^ 10 ≤ M := le_of_max_le_right hM
  have hM0 : 0 < M := by linarith
  have hsq : Real.sqrt M ≤ transP M := by
    rw [transP_eq_rpow hM0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hs0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have hy : ε * Real.sqrt M / 2 ≤ ε * transP M / 2 := by gcongr
  have hy0 : 0 ≤ ε * Real.sqrt M / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hy0 10
  have h10 : (ε * Real.sqrt M / 2) ^ 10 = (ε / 2) ^ 10 * M ^ 5 := by
    have : Real.sqrt M ^ 10 = M ^ 5 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hM0.le]
    rw [show ε * Real.sqrt M / 2 = ε / 2 * Real.sqrt M by ring, mul_pow, this]
  rw [h10] at h1
  have hf : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  have he : (0 : ℝ) < (ε / 2) ^ 10 := by positivity
  have h2 : K * (Nat.factorial 10 : ℝ) ≤ (ε / 2) ^ 10 * M := by
    rw [div_le_iff₀ he] at hMK; linarith
  have h3 : K * M ^ 4 ≤ (ε / 2) ^ 10 * M ^ 5 / (Nat.factorial 10 : ℝ) := by
    rw [le_div_iff₀ hf]
    have hM4 : 0 ≤ M ^ 4 := by positivity
    calc K * M ^ 4 * (Nat.factorial 10 : ℝ) = (K * (Nat.factorial 10 : ℝ)) * M ^ 4 := by ring
      _ ≤ ((ε / 2) ^ 10 * M) * M ^ 4 := mul_le_mul_of_nonneg_right h2 hM4
      _ = (ε / 2) ^ 10 * M ^ 5 := by ring
  exact h3.trans (h1.trans (Real.exp_le_exp.2 hy))

/-- The discarded boxes: `K M⁵ L^{C_δ} e^{-M (M^{C_b})²/2} ≤ L^{-κ_e}/2` for large `M`, uniformly
in `L ≥ 1` with `log L ≤ M^A`, when `A ≤ 2 C_b`. -/
private theorem insertion_box_small (A Cδ κe K Cb : ℝ) (hCδ : 0 < Cδ) (hκe : 0 < κe)
    (hK : 0 ≤ K) (hACb : A ≤ 2 * Cb) (hA : 0 < A) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ L : ℝ, 1 ≤ L → Real.log L ≤ M ^ A →
      K * M ^ 5 * L ^ Cδ * Real.exp (-(M * (M ^ Cb) ^ 2) / 2) ≤ L ^ (-κe) / 2 := by
  refine ⟨max (max 1 (4 * (Cδ + κe))) (2 * K * (4 ^ 6 * 720)), fun M hM L hL hlog => ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_of_max_le_left hM)
  have hMc : 4 * (Cδ + κe) ≤ M := le_trans (le_max_right _ _) (le_of_max_le_left hM)
  have hMK : 2 * K * (4 ^ 6 * 720) ≤ M := le_of_max_le_right hM
  have hM0 : 0 < M := by linarith
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hMA : 1 ≤ M ^ A := Real.one_le_rpow hM1 hA.le
  have hCb : M ^ A ≤ (M ^ Cb) ^ 2 := by
    rw [sq, ← Real.rpow_add hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  -- `2 K M⁵ ≤ e^{M/4}`
  have hexp : 2 * K * M ^ 5 ≤ Real.exp (M / 4) := by
    have h1 := Real.pow_div_factorial_le_exp _ (by positivity : (0 : ℝ) ≤ M / 4) 6
    have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hf] at h1
    have h2 : 2 * K * M ^ 5 ≤ (M / 4) ^ 6 / 720 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 720), div_pow,
        le_div_iff₀ (by norm_num : (0 : ℝ) < 4 ^ 6)]
      have hM5 : 0 ≤ M ^ 5 := by positivity
      calc 2 * K * M ^ 5 * 720 * 4 ^ 6 = (2 * K * (4 ^ 6 * 720)) * M ^ 5 := by ring
        _ ≤ M * M ^ 5 := mul_le_mul_of_nonneg_right hMK hM5
        _ = M ^ 6 := by ring
    linarith
  -- the exponent
  have hkey : Cδ * Real.log L - M * (M ^ Cb) ^ 2 / 2 ≤ -(κe * Real.log L) - M / 4 := by
    have h1 : (Cδ + κe) * Real.log L ≤ (Cδ + κe) * M ^ A :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have h2 : (Cδ + κe) * M ^ A ≤ M / 4 * M ^ A :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : M / 4 ≤ M / 4 * M ^ A := by nlinarith
    have h4 : M * M ^ A ≤ M * (M ^ Cb) ^ 2 := mul_le_mul_of_nonneg_left hCb hM0.le
    nlinarith
  have e1 : L ^ Cδ = Real.exp (Cδ * Real.log L) := by
    rw [Real.rpow_def_of_pos hL0, mul_comm]
  have e2 : L ^ (-κe) = Real.exp (-(κe * Real.log L)) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  rw [e1, e2]
  have hE : 0 < Real.exp (M / 4) := Real.exp_pos _
  calc K * M ^ 5 * Real.exp (Cδ * Real.log L) * Real.exp (-(M * (M ^ Cb) ^ 2) / 2)
      = K * M ^ 5 * Real.exp (Cδ * Real.log L - M * (M ^ Cb) ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ K * M ^ 5 * Real.exp (-(κe * Real.log L) - M / 4) := by
        gcongr
    _ = K * M ^ 5 / Real.exp (M / 4) * Real.exp (-(κe * Real.log L)) := by
        rw [Real.exp_sub]; ring
    _ ≤ 1 / 2 * Real.exp (-(κe * Real.log L)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_le_iff₀ hE]; linarith
    _ = Real.exp (-(κe * Real.log L)) / 2 := by ring

/-- The final bookkeeping of (39.5) in `ℝ≥0∞`. -/
private theorem insertion_assemble {LHS I g R e₁ e₂ : ℝ≥0∞} {s c₃ cL u v t r q E : ℝ}
    (hs : 0 ≤ s) (hc₃ : 0 < c₃) (hcL : 0 < cL) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hr : 0 ≤ r)
    (h1 : LHS ≤ 2 * (ENNReal.ofReal s * I + ENNReal.ofReal v * e₂))
    (h2 : ENNReal.ofReal c₃ * I ≤ g + ENNReal.ofReal u * e₁)
    (h3 : ENNReal.ofReal cL * g ≤ R) (he₁ : e₁ ≤ ENNReal.ofReal t)
    (he₂ : e₂ ≤ ENNReal.ofReal r) (hq : 2 * s / (c₃ * cL) ≤ q)
    (hE : 2 * s / c₃ * u * t + 2 * v * r ≤ E) :
    LHS ≤ ENNReal.ofReal q * R + ENNReal.ofReal E := by
  have hinv : ∀ c : ℝ, 0 < c → ENNReal.ofReal (1 / c) * ENNReal.ofReal c = 1 := by
    intro c hc
    rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one]
  have hI : I ≤ ENNReal.ofReal (1 / c₃) * (g + ENNReal.ofReal u * ENNReal.ofReal t) := by
    calc I = ENNReal.ofReal (1 / c₃) * (ENNReal.ofReal c₃ * I) := by
          rw [← mul_assoc, hinv c₃ hc₃, one_mul]
      _ ≤ _ := by gcongr; exact h2.trans (by gcongr)
  have hg : g ≤ ENNReal.ofReal (1 / cL) * R := by
    calc g = ENNReal.ofReal (1 / cL) * (ENNReal.ofReal cL * g) := by
          rw [← mul_assoc, hinv cL hcL, one_mul]
      _ ≤ _ := by gcongr
  have hc₃' : 0 ≤ 1 / c₃ := by positivity
  have hcL' : 0 ≤ 1 / cL := by positivity
  calc LHS ≤ 2 * (ENNReal.ofReal s * I + ENNReal.ofReal v * e₂) := h1
    _ ≤ 2 * (ENNReal.ofReal s * (ENNReal.ofReal (1 / c₃) *
          (ENNReal.ofReal (1 / cL) * R + ENNReal.ofReal u * ENNReal.ofReal t)) +
          ENNReal.ofReal v * ENNReal.ofReal r) := by
        gcongr
        exact hI.trans (by gcongr)
    _ = ENNReal.ofReal (2 * s / (c₃ * cL)) * R +
          ENNReal.ofReal (2 * s / c₃ * u * t + 2 * v * r) := by
        have e1 : 2 * s / (c₃ * cL) = 2 * s * (1 / c₃) * (1 / cL) := by
          field_simp
        have e2 : 2 * s / c₃ * u * t = 2 * s * (1 / c₃) * u * t := by
          field_simp
        rw [e1, e2, ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * v),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * s),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * s * (1 / c₃)),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * s * (1 / c₃) * u),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
        ring
    _ ≤ _ := by gcongr

/-! ### The insertion bound (39.5) -/

/-- (39.5), conditional on all data beyond `𝒟 ∪ ℬ` (eliminated into `T`, `k` on `ℬ`):
`E ‖1_X u‖² ≤ e^{εP}/q E a_o |v_o|² + L^{-κ_e} ‖k‖²`, `q = E a_o`, for `δ = L^{-C_δ}`, probes in
`[0, 1]` off the candidate square, `X` within radius `60 L_c`, and any status law with
`E[t 1_{|d| ≤ 1}] ≥ E t/2`. -/
theorem insertion {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db A Cδ κe : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (hA : 0 < A) (hCδ : 0 < Cδ) (hκe : 0 < κe) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M),
      CellAdmissible κ C₀ C c M cc → ∀ L : ℝ, 1000 * (cellSide M : ℝ) ≤ L →
      Real.log L ≤ M ^ A → ∀ st : Measure (ℝ × ℝ), IsProbabilityMeasure st →
      (∀ᵐ p ∂st, 0 ≤ p.1 ∧ p.1 ≤ 1) → 0 < ∫ p, p.1 ∂st →
      (∫ p, p.1 ∂st) / 2 ≤ ∫ p, (if |p.2| ≤ 1 then p.1 else 0) ∂st →
      ∀ γ : SqIdx (8 * cellSide M) → ℝ, (∀ i, 0 ≤ γ i ∧ γ i ≤ 1) →
      (∀ i, planeDist (sqPlane _ i) 0 ≤ 10 * cellSide M + 1 → γ i = 0) →
      ∀ X : Finset (SqIdx (8 * cellSide M)),
      (∀ i ∈ X, planeDist (sqPlane _ i) 0 ≤ 60 * cellSide M) →
      ∀ T : Matrix (LayerIdx (80 * (8 * cellSide M) - 12))
        (LayerIdx (80 * (8 * cellSide M) - 12)) ℂ, Tᵀ = T → AbsorbsOn T 1 (L ^ (-Cδ)) →
      ∀ k : LayerIdx (80 * (8 * cellSide M) - 12) → ℂ,
        ∫⁻ w, ENNReal.ofReal (∑ i ∈ X, ‖localSol (8 * cellSide M) w.1 cc.E
            (fun i => L ^ (-Cδ) + γ i + (if i = none then w.2.2 else 0) +
              (if i ∈ X then 1 else 0)) T w.2.1 k (Sum.inl i)‖ ^ 2)
            ∂insertLaw χ M D₁ D₂ Db cc st ≤
          ENNReal.ofReal (Real.exp (ε * transP M) /
              (markProb M * markProb M * ∫ p, p.1 ∂st)) *
            ∫⁻ w, ENNReal.ofReal (w.2.2 * ‖localSol (8 * cellSide M) w.1 cc.E
              (fun i => L ^ (-Cδ) + γ i + (if i = none then w.2.2 else 0)) T w.2.1 k
                (Sum.inl none)‖ ^ 2) ∂insertLaw χ M D₁ D₂ Db cc st +
          ENNReal.ofReal (L ^ (-κe) * vecSq k) := by
  intro ε hε
  -- the constants fixed before `M₀`
  set B₀ : ℝ := 3 * A + 31 with hB₀
  set Cb : ℝ := 5 * B₀ + 1 with hCbdef
  have hB₀A : 3 * A + 30 < B₀ := by rw [hB₀]; linarith
  have hCb0 : 0 < Cb := by rw [hCbdef, hB₀]; linarith
  have hACb : A ≤ 2 * Cb := by rw [hCbdef, hB₀]; linarith
  obtain ⟨Cu, hCu, hup⟩ := insert_upper
  obtain ⟨c₃, hc₃, hlay⟩ := insert_layer
  obtain ⟨M₁, hM₁⟩ := hlay A B₀ hA hB₀A
  obtain ⟨M₂, hM₂⟩ := insert_lower hχ κ C₀ C c D₁ D₂ Db Cb hκ hC₀ hC hc hD₁ hD₂ hDb hCb0
    (ε / 2) (by positivity)
  obtain ⟨M₃, hM₃⟩ := density_bounds hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb 1 one_pos
  obtain ⟨M₄, hM₄⟩ := layer_tail A B₀ Cδ (κe + 1) hA hB₀A hCδ (by linarith)
  obtain ⟨M₅, hM₅⟩ := insert_layer_size
  set K₀ : ℝ := 10 ^ 11 * Cu with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  obtain ⟨M₆, hM₆⟩ := insertion_poly_exp ε (4 * K₀ / c₃) hε
  obtain ⟨M₇, hM₇⟩ := insertion_box_small A Cδ κe (2 * K₀ / c₃ * 26) Cb hCδ hκe
    (by positivity) hACb hA
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max (max M₅ M₆) (max M₇ 1)), ?_⟩
  intro M hM cc hcc L hL hlogL st hst hst01 hEt hstd γ hγ hγ0 X hX T hTs hTa k
  have hM1' : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_of_max_le_left hM)
  have hM2' : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_of_max_le_left hM)
  have hM3' : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_of_max_le_left hM)
  have hM4' : M₄ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_of_max_le_left hM)
  have hM5' : M₅ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_of_max_le_right hM)
  have hM6' : M₆ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_of_max_le_right hM)
  have hM7' : M₇ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_of_max_le_right hM)
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_of_max_le_right hM)
  have hM0 : 0 < M := by linarith
  -- elementary facts at `M`
  have hLc : 1 ≤ cellSide M := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hM0 _)))
  have hLcR : (1 : ℝ) ≤ cellSide M := by exact_mod_cast hLc
  have hL8 : 1 ≤ 8 * cellSide M := by omega
  have hL1000 : 1000 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hδ0 : 0 < L ^ (-Cδ) := Real.rpow_pos_of_pos hL0 _
  have hδ1 : L ^ (-Cδ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hP0 : 0 ≤ transP M := by rw [transP_eq_rpow hM0]; positivity
  have hp0 : 0 < markProb M := Real.exp_pos _
  have hp1 : markProb M ≤ 1 := by
    unfold markProb; rw [Real.exp_le_one_iff]; linarith
  have hE : |cc.E| ≤ 4 := by linarith [hcc.energy]
  have hPas : IsPassive T := fun v => by
    have h1 := hTa v
    rw [Matrix.one_mulVec] at h1
    have : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hX' : ∀ i ∈ X, planeDist (sqPlane (8 * cellSide M) i) 0 < 10 * (8 * cellSide M) := by
    intro i hi; have := hX i hi; omega
  obtain ⟨hm1, hmM⟩ := hM₅ M hM5'
  have hK0 : 0 ≤ vecSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the laws
  set N := gaussianReal 0 (Real.toNNReal M⁻¹) with hN
  set gp := Measure.pi fun _ : SqIdx (8 * cellSide M) => N with hgp
  set gL := gaussLayer (80 * (8 * cellSide M) - 12) M with hgL
  have : IsProbabilityMeasure gL := by rw [hgL]; unfold gaussLayer; infer_instance
  set νm := volume.withDensity fun y =>
    ENNReal.ofReal (markProb M * markedDens (cellSide M) D₁ D₂ Db cc y) with hνm
  set νu := volume.withDensity fun y => ENNReal.ofReal (gaussDens M y -
    markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y) with hνu
  obtain ⟨hac, -, hdens⟩ := hM₃ M hM3' cc hcc
  have hcm : IsProbabilityMeasure (cellMarked (cellSide M) D₁ D₂ Db cc) :=
    insertion_cellMarked_prob (cellSide M) hLc D₁ D₂ Db cc
      (lt_of_lt_of_le (Real.exp_pos _) hcc.resp_lower)
  have hνm_le : νm ≤ volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) := by
    refine withDensity_mono ?_
    filter_upwards [hdens] with y hy
    refine ENNReal.ofReal_le_ofReal (hy.2.2.2.trans ?_)
    rw [show -transP M + 1 * transP M = 0 by ring, Real.exp_zero, one_mul]
  have hνu_le : νu ≤ volume.withDensity fun y => ENNReal.ofReal (gaussDens M y) := by
    refine withDensity_mono (Filter.Eventually.of_forall fun y => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ markProb M * completedDens (cellSide M) χ M D₁ D₂ Db cc y :=
      mul_nonneg hp0.le ENNReal.toReal_nonneg
    linarith
  have hνm_eq : νm = ENNReal.ofReal (markProb M) • cellMarked (cellSide M) D₁ D₂ Db cc :=
    insertion_marked_eq (cellSide M) D₁ D₂ Db cc hac hp0.le
  set xl₁ : ℝ → Measure (SqIdx (8 * cellSide M) → ℝ) := fun d =>
    (νm.prod gp).map fun yg => sqPot (cellSide M) (rootShift (cellSide M) d yg.1) yg.2 with hxl₁
  set xl₀ : Measure (SqIdx (8 * cellSide M) → ℝ) :=
    (νu.prod gp).map fun yg => sqPot (cellSide M) yg.1 yg.2 with hxl₀
  have hdom₁ : ∀ d, SqDominated (8 * cellSide M) (xl₁ d) M 1 := fun d =>
    insertion_dom (cellSide M) hLc hM0 νm hνm_le d
  have hdom₀ : SqDominated (8 * cellSide M) xl₀ M 1 := by
    have h := insertion_dom (cellSide M) hLc hM0 νu hνu_le 0
    have e : (fun p : CellCoord (cellSide M) × (SqIdx (8 * cellSide M) → ℝ) =>
        sqPot (cellSide M) (rootShift (cellSide M) 0 p.1) p.2) =
        fun p => sqPot (cellSide M) p.1 p.2 := by
      funext p
      congr 1
      funext s
      simp [rootShift]
    rw [e] at h
    exact h
  have hxl₁_eq : ∀ d, xl₁ d = ENNReal.ofReal (markProb M) • sqMarkedLaw M D₁ D₂ Db cc d := by
    intro d
    rw [hxl₁]
    simp only
    rw [hνm_eq, Measure.prod_smul_left, Measure.map_smul]
    · rfl
    · exact (insertion_shiftPot_meas _ d).aemeasurable
  -- the integrands as functions of `(x, β, a)`
  set Fw : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
      ℝ≥0∞ := fun w => ENNReal.ofReal (∑ i ∈ X, ‖localSol (8 * cellSide M) w.1 cc.E
        (fun i => L ^ (-Cδ) + γ i + (if i = none then w.2.2 else 0) +
          (if i ∈ X then 1 else 0)) T w.2.1 k (Sum.inl i)‖ ^ 2) with hFw_def
  set Gw : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ →
      ℝ≥0∞ := fun w => ENNReal.ofReal (w.2.2 * ‖localSol (8 * cellSide M) w.1 cc.E
        (fun i => L ^ (-Cδ) + γ i + (if i = none then w.2.2 else 0)) T w.2.1 k
          (Sum.inl none)‖ ^ 2) with hGw_def
  have hFw : Measurable Fw := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => ?_)
    refine Measurable.pow_const (Measurable.norm ?_) 2
    exact insertion_meas_solve (A := fun w : (SqIdx (8 * cellSide M) → ℝ) ×
        (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ =>
        localMat (8 * cellSide M) w.1 cc.E (fun i => L ^ (-Cδ) + γ i +
          (if i = none then w.2.2 else 0) + (if i ∈ X then 1 else 0)) T w.2.1)
      (insertion_localMat_cont _ _ _ continuous_fst
        (insertion_damp_cont (fun i => L ^ (-Cδ) + γ i) (fun i => if i ∈ X then 1 else 0)
          (continuous_snd.comp continuous_snd)) (continuous_fst.comp continuous_snd)) _ _
  have hGw : Measurable Gw := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact measurable_snd.comp measurable_snd
    refine Measurable.pow_const (Measurable.norm ?_) 2
    exact insertion_meas_solve (A := fun w : (SqIdx (8 * cellSide M) → ℝ) ×
        (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ =>
        localMat (8 * cellSide M) w.1 cc.E (fun i => L ^ (-Cδ) + γ i +
          (if i = none then w.2.2 else 0)) T w.2.1)
      (insertion_localMat_cont _ _ _ continuous_fst
        (insertion_damp_cont' (fun i => L ^ (-Cδ) + γ i)
          (continuous_snd.comp continuous_snd)) (continuous_fst.comp continuous_snd)) _ _
  -- the sampling maps of the two branches
  set φ₁ : (CellCoord (cellSide M) × (ℝ × ℝ)) × ((SqIdx (8 * cellSide M) → ℝ) ×
      (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)) →
      (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ :=
    fun p => (sqPot (cellSide M) (rootShift (cellSide M) p.1.2.2 p.1.1) p.2.1, p.2.2,
      markProb M * p.1.2.1) with hφ₁_def
  set φ₀ : CellCoord (cellSide M) × ((SqIdx (8 * cellSide M) → ℝ) ×
      (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)) →
      (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × ℝ :=
    fun p => (sqPot (cellSide M) p.1 p.2.1, p.2.2, 0) with hφ₀_def
  have hφ₁ : Measurable φ₁ := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact insertion_shiftPot_comp (y := fun p : (CellCoord (cellSide M) × (ℝ × ℝ)) ×
          ((SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)) =>
          p.1.1) (d := fun p => p.1.2.2) (g := fun p => p.2.1) (cellSide M)
        (by fun_prop) (by fun_prop) (by fun_prop)
    · fun_prop
    · fun_prop
  have hφ₀ : Measurable φ₀ := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact insertion_sqPot_comp (y := fun p : CellCoord (cellSide M) ×
          ((SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)) =>
          p.1) (g := fun p => p.2.1) (cellSide M) (by fun_prop) (by fun_prop)
    · fun_prop
    · fun_prop
  have hlaw : insertLaw χ M D₁ D₂ Db cc st =
      ((νm.prod st).prod (gp.prod gL)).map φ₁ + (νu.prod (gp.prod gL)).map φ₀ := rfl
  -- fibres of the two branches
  have hconv₁ : ∀ H : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) →
      ℝ) × ℝ → ℝ≥0∞, Measurable H → ∀ (β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ)
      (s : ℝ × ℝ), ∫⁻ yg, H (φ₁ ((yg.1, s), (yg.2, β))) ∂(νm.prod gp) =
        ∫⁻ x, H (x, β, markProb M * s.1) ∂xl₁ s.2 := by
    intro H hH β s
    have hf : Measurable fun x : SqIdx (8 * cellSide M) → ℝ => H (x, β, markProb M * s.1) :=
      hH.comp (measurable_id.prodMk measurable_const)
    exact (lintegral_map hf (insertion_shiftPot_meas _ s.2)).symm
  have hconv₀ : ∀ H : (SqIdx (8 * cellSide M) → ℝ) × (LayerIdx (80 * (8 * cellSide M) - 12) →
      ℝ) × ℝ → ℝ≥0∞, Measurable H → ∀ β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ,
      ∫⁻ yg, H (φ₀ (yg.1, (yg.2, β))) ∂(νu.prod gp) = ∫⁻ x, H (x, β, 0) ∂xl₀ := by
    intro H hH β
    have hf : Measurable fun x : SqIdx (8 * cellSide M) → ℝ => H (x, β, 0) :=
      hH.comp (measurable_id.prodMk measurable_const)
    exact (lintegral_map hf (insertion_sqPot_meas _)).symm
  -- the dampings lie in `[δ, 3]`
  have hDv : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ i, L ^ (-Cδ) ≤ L ^ (-Cδ) + γ i +
      (if i = none then a else 0) ∧ L ^ (-Cδ) + γ i + (if i = none then a else 0) ≤ 3 := by
    intro a ha0 ha1 i
    have := hγ i
    split_ifs <;> constructor <;> linarith
  have hpt1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → markProb M * t ≤ 1 := fun t h0 h1 => by nlinarith
  set S' : ℝ := Cu * Fintype.card (SqIdx (8 * cellSide M)) * Real.sqrt M *
    (1 + ((rimSet (8 * cellSide M)).card : ℝ) / M) * 1 with hS'
  have hS'0 : 0 ≤ S' := by positivity
  have hρ0 : ∀ β, 0 ≤ gaussWeight T cc.fr k β := fun β => by
    unfold gaussWeight vecSq; positivity
  have hρle : ∀ β, gaussWeight T cc.fr k β ≤ vecSq k / L ^ (-Cδ) := fun β =>
    insertion_weight_le cc.fr T hδ0 hTa k β
  -- upper bounds on a fibre: (39.7) and the absorption bound
  have hFa : ∀ (β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) (a : ℝ), 0 ≤ a → a ≤ 1 →
      ∀ μ, SqDominated (8 * cellSide M) μ M 1 →
        ∫⁻ x, Fw (x, β, a) ∂μ ≤ ENNReal.ofReal (S' * gaussWeight T cc.fr k β) := by
    intro β a ha0 ha1 μ hμ
    exact hup (8 * cellSide M) hL8 M hM1 cc.fr cc.E (L ^ (-Cδ)) 1 hδ0 zero_le_one T hTs hTa hE k
      β (fun i => L ^ (-Cδ) + γ i + (if i = none then a else 0)) (hDv a ha0 ha1) X hX' μ hμ
  have hFb : ∀ (β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) (a : ℝ), 0 ≤ a →
      ∀ μ, SqDominated (8 * cellSide M) μ M 1 →
        ∫⁻ x, Fw (x, β, a) ∂μ ≤ ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) := by
    intro β a ha0 μ hμ
    have hpt : ∀ x, Fw (x, β, a) ≤ ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) := by
      intro x
      rw [hFw_def]
      refine ENNReal.ofReal_le_ofReal ?_
      refine insertion_sol_le _ _ _ _ T β k hδ0 hTa (fun i => ?_) X
      have := hγ i
      split_ifs <;> linarith
    calc ∫⁻ x, Fw (x, β, a) ∂μ ≤ ∫⁻ _, ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) * μ Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) * 1 := by
          gcongr
          simpa using insertion_dom_mass hμ
      _ = _ := mul_one _
  -- the left side, branch by branch
  set Φ₁ := fun β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ =>
    ∫⁻ s, ∫⁻ yg, Fw (φ₁ ((yg.1, s), (yg.2, β))) ∂(νm.prod gp) ∂st with hΦ₁
  set Φ₀ := fun β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ =>
    ∫⁻ yg, Fw (φ₀ (yg.1, (yg.2, β))) ∂(νu.prod gp) with hΦ₀
  have hLHS : ∫⁻ w, Fw w ∂insertLaw χ M D₁ D₂ Db cc st =
      ∫⁻ β, Φ₁ β ∂gL + ∫⁻ β, Φ₀ β ∂gL := by
    rw [hlaw, lintegral_add_measure, insertion_iter₁ νm st gp gL φ₁ hφ₁ Fw hFw,
      insertion_iter₀ νu gp gL φ₀ hφ₀ Fw hFw]
  have hΦ₁a : ∀ β, Φ₁ β ≤ ENNReal.ofReal (S' * gaussWeight T cc.fr k β) := fun β => by
    calc Φ₁ β ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (S' * gaussWeight T cc.fr k β) ∂st := by
          refine lintegral_mono_ae ?_
          filter_upwards [hst01] with s hs
          rw [hconv₁ Fw hFw β s]
          exact hFa β _ (mul_nonneg hp0.le hs.1) (hpt1 _ hs.1 hs.2) _ (hdom₁ s.2)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hΦ₁b : ∀ β, Φ₁ β ≤ ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) := fun β => by
    calc Φ₁ β ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) ∂st := by
          refine lintegral_mono_ae ?_
          filter_upwards [hst01] with s hs
          rw [hconv₁ Fw hFw β s]
          exact hFb β _ (mul_nonneg hp0.le hs.1) _ (hdom₁ s.2)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hΦ₀a : ∀ β, Φ₀ β ≤ ENNReal.ofReal (S' * gaussWeight T cc.fr k β) := fun β => by
    rw [hΦ₀]
    dsimp only
    rw [hconv₀ Fw hFw β]
    exact hFa β 0 le_rfl zero_le_one _ hdom₀
  have hΦ₀b : ∀ β, Φ₀ β ≤ ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) := fun β => by
    rw [hΦ₀]
    dsimp only
    rw [hconv₀ Fw hFw β]
    exact hFb β 0 le_rfl _ hdom₀
  set 𝒜 := layerCoord cc.fr ⁻¹' layerCubes M B₀ with h𝒜
  set I𝒜 := ∫⁻ β in 𝒜, ENNReal.ofReal (gaussWeight T cc.fr k β) ∂gL with hI𝒜
  have hsplit : ∀ Φ : (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) → ℝ≥0∞,
      (∀ β, Φ β ≤ ENNReal.ofReal (S' * gaussWeight T cc.fr k β)) →
      (∀ β, Φ β ≤ ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2)) →
      ∫⁻ β, Φ β ∂gL ≤ ENNReal.ofReal S' * I𝒜 +
        ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) * gL 𝒜ᶜ := by
    intro Φ h1 h2
    calc ∫⁻ β, Φ β ∂gL = ∫⁻ β in 𝒜 ∪ 𝒜ᶜ, Φ β ∂gL := by
          rw [Set.union_compl_self, Measure.restrict_univ]
      _ ≤ ∫⁻ β in 𝒜, Φ β ∂gL + ∫⁻ β in 𝒜ᶜ, Φ β ∂gL := lintegral_union_le _ _ _
      _ ≤ ∫⁻ β in 𝒜, ENNReal.ofReal (S' * gaussWeight T cc.fr k β) ∂gL +
          ∫⁻ _ in 𝒜ᶜ, ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) ∂gL :=
          add_le_add (lintegral_mono fun β => h1 β) (lintegral_mono fun β => h2 β)
      _ = _ := by
          rw [setLIntegral_const, hI𝒜, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun β => ?_
          rw [ENNReal.ofReal_mul hS'0]
  have h1 : ∫⁻ w, Fw w ∂insertLaw χ M D₁ D₂ Db cc st ≤
      2 * (ENNReal.ofReal S' * I𝒜 + ENNReal.ofReal (vecSq k / (L ^ (-Cδ)) ^ 2) * gL 𝒜ᶜ) := by
    rw [hLHS, two_mul]
    exact add_le_add (hsplit Φ₁ hΦ₁a hΦ₁b) (hsplit Φ₀ hΦ₀a hΦ₀b)
  -- measurability of `ρ` and of the box event
  have hρm : Measurable fun β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ =>
      ENNReal.ofReal (gaussWeight T cc.fr k β) := by
    have hAc : Continuous fun β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ =>
        T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj cc.fr := by
      refine (continuous_const.add (Continuous.matrix_diagonal ?_)).sub continuous_const
      refine continuous_pi fun q => ?_
      fun_prop
    have hw : Measurable fun β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ =>
        (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)) - Complex.I • layerProj cc.fr)⁻¹ *ᵥ k :=
      measurable_pi_iff.2 fun j => insertion_meas_solve hAc k j
    have hP : Continuous fun w : LayerIdx (80 * (8 * cellSide M) - 12) → ℂ =>
        layerProj cc.fr *ᵥ w := continuous_const.matrix_mulVec continuous_id
    refine ENNReal.measurable_ofReal.comp ?_
    unfold gaussWeight vecSq
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (hP.measurable.comp hw)).norm.pow_const 2
  set Bx : Set (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) := {β | ∀ q, |β q| ≤ M ^ Cb}
    with hBx
  have hBxm : MeasurableSet Bx := by
    rw [hBx, Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_le (by fun_prop) measurable_const
  set S := 𝒜 ∩ {β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ |
      IsUnit (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ))).det ∧
      resOpLe (layerProj cc.fr * (T + Matrix.diagonal (fun p => ((β p : ℝ) : ℂ)))⁻¹ *
        layerProj cc.fr) (M ^ Cb)} with hS
  have hlayer : ENNReal.ofReal c₃ * I𝒜 ≤
      ∫⁻ β in S, ENNReal.ofReal (gaussWeight T cc.fr k β) ∂gL :=
    hM₁ M hM1' cc.fr T hTs hPas k
  set fg : (LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) → ℝ≥0∞ :=
    Bx.indicator fun β => ENNReal.ofReal (gaussWeight T cc.fr k β) with hfg
  set u : ℝ := vecSq k / L ^ (-Cδ) with hu
  have hfgm : Measurable fg := hρm.indicator hBxm
  have h2 : ENNReal.ofReal c₃ * I𝒜 ≤ ∫⁻ β in S, fg β ∂gL + ENNReal.ofReal u * gL Bxᶜ := by
    refine hlayer.trans ?_
    calc ∫⁻ β in S, ENNReal.ofReal (gaussWeight T cc.fr k β) ∂gL
        ≤ ∫⁻ β in S, (fg β + Bxᶜ.indicator (fun _ => ENNReal.ofReal u) β) ∂gL := by
          refine lintegral_mono fun β => ?_
          by_cases hb : β ∈ Bx
          · have hb' : β ∉ Bxᶜ := fun h => h hb
            simp only [hfg, Set.indicator, hb, hb', ite_true, ite_false, add_zero, le_refl]
          · have hb' : β ∈ Bxᶜ := hb
            simp only [hfg, Set.indicator, hb, hb', ite_true, ite_false, zero_add]
            exact ENNReal.ofReal_le_ofReal (hρle β)
      _ = ∫⁻ β in S, fg β ∂gL + ∫⁻ β in S, Bxᶜ.indicator (fun _ => ENNReal.ofReal u) β ∂gL :=
          lintegral_add_left hfgm _
      _ ≤ _ := by
          gcongr
          calc _ ≤ ∫⁻ β, Bxᶜ.indicator (fun _ => ENNReal.ofReal u) β ∂gL :=
                setLIntegral_le_lintegral _ _
            _ = _ := lintegral_indicator_const hBxm.compl _
  -- the lower bound (39.6) on the good event
  set Et : ℝ := ∫ p, p.1 ∂st with hEtdef
  set Ψ := fun β : LayerIdx (80 * (8 * cellSide M) - 12) → ℝ =>
    ∫⁻ s, ∫⁻ yg, Gw (φ₁ ((yg.1, s), (yg.2, β))) ∂(νm.prod gp) ∂st with hΨ
  have hΨR : ∫⁻ β, Ψ β ∂gL ≤ ∫⁻ w, Gw w ∂insertLaw χ M D₁ D₂ Db cc st := by
    rw [hlaw, lintegral_add_measure, insertion_iter₁ νm st gp gL φ₁ hφ₁ Gw hGw]
    exact le_self_add
  have hΨm : Measurable Ψ := by
    have h0 : Measurable fun q : ((LayerIdx (80 * (8 * cellSide M) - 12) → ℝ) × (ℝ × ℝ)) ×
        (CellCoord (cellSide M) × (SqIdx (8 * cellSide M) → ℝ)) =>
        Gw (φ₁ ((q.2.1, q.1.2), (q.2.2, q.1.1))) := hGw.comp (hφ₁.comp (by fun_prop))
    exact (h0.lintegral_prod_right' (ν := νm.prod gp)).lintegral_prod_right' (ν := st)
  set ite₁ : ℝ × ℝ → ℝ := fun s => if |s.2| ≤ 1 then s.1 else 0 with hite₁
  have hEt2 : 0 < Et / 2 := by linarith
  have hite_int : ∫ s, ite₁ s ∂st ≠ 0 := by
    have : Et / 2 ≤ ∫ s, ite₁ s ∂st := hstd
    linarith
  have hite_nn : 0 ≤ᵐ[st] ite₁ := by
    filter_upwards [hst01] with s hs
    simp only [hite₁, Pi.zero_apply]
    split_ifs
    · exact hs.1
    · exact le_rfl
  have hstat : ENNReal.ofReal (markProb M * (Et / 2)) ≤
      ∫⁻ s, ENNReal.ofReal (markProb M * ite₁ s) ∂st := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Integrable.of_integral_ne_zero hite_int).const_mul _)
      (by filter_upwards [hite_nn] with s hs; exact mul_nonneg hp0.le hs),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hstd hp0.le)
  set cL : ℝ := markProb M * (Et / 2) * (markProb M * Real.exp (-(ε / 2 * transP M)))
    with hcL
  have hcL0 : 0 < cL := by positivity
  have hfiber : ∀ β ∈ S, ∀ hβ : β ∈ Bx, ∀ s : ℝ × ℝ, 0 ≤ s.1 → s.1 ≤ 1 →
      ENNReal.ofReal (markProb M * ite₁ s) *
        ENNReal.ofReal (markProb M * Real.exp (-(ε / 2 * transP M)) *
          gaussWeight T cc.fr k β) ≤
        ∫⁻ yg, Gw (φ₁ ((yg.1, s), (yg.2, β))) ∂(νm.prod gp) := by
    intro β hβS hβ s hs0 hs1
    by_cases hd : |s.2| ≤ 1
    · have hi : ite₁ s = s.1 := by simp only [hite₁, hd, ite_true]
      rw [hi, hconv₁ Gw hGw β s, hxl₁_eq, lintegral_smul_measure]
      have hGx : ∀ x, Gw (x, β, markProb M * s.1) = ENNReal.ofReal (markProb M * s.1) *
          ENNReal.ofReal (‖localSol (8 * cellSide M) x cc.E
            (fun i => L ^ (-Cδ) + γ i + (if i = none then markProb M * s.1 else 0)) T β k
              (Sum.inl none)‖ ^ 2) := fun x =>
        ENNReal.ofReal_mul (mul_nonneg hp0.le hs0)
      simp_rw [hGx]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hlow := hM₂ M hM2' cc hcc cc.fr (L ^ (-Cδ)) hδ0 hδ1 T hTs hTa k β hβ hβS.2.1 hβS.2.2
        (fun i => L ^ (-Cδ) + γ i + (if i = none then markProb M * s.1 else 0))
        (hDv _ (mul_nonneg hp0.le hs0) (hpt1 _ hs0 hs1)) s.2 hd
      have hX : ENNReal.ofReal (markProb M * Real.exp (-(ε / 2 * transP M)) *
          gaussWeight T cc.fr k β) = ENNReal.ofReal (markProb M) *
            ENNReal.ofReal (Real.exp (-(ε / 2 * transP M)) * gaussWeight T cc.fr k β) := by
        rw [mul_assoc, ENNReal.ofReal_mul hp0.le]
      rw [hX, smul_eq_mul, mul_left_comm (ENNReal.ofReal (markProb M))]
      gcongr
    · have hi : ite₁ s = 0 := by simp only [hite₁, hd, ite_false]
      rw [hi, mul_zero, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  have h3 : ENNReal.ofReal cL * ∫⁻ β in S, fg β ∂gL ≤
      ∫⁻ w, Gw w ∂insertLaw χ M D₁ D₂ Db cc st := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ ((setLIntegral_le_lintegral S Ψ).trans hΨR)
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff (measurableSet_le (hfgm.const_mul _) hΨm)]
    refine Filter.Eventually.of_forall fun β hβS => ?_
    by_cases hβ : β ∈ Bx
    · have hf : fg β = ENNReal.ofReal (gaussWeight T cc.fr k β) := by
        simp only [hfg, Set.indicator, hβ, ite_true]
      rw [hf]
      calc ENNReal.ofReal cL * ENNReal.ofReal (gaussWeight T cc.fr k β)
          = ENNReal.ofReal (markProb M * (Et / 2)) * ENNReal.ofReal (markProb M *
              Real.exp (-(ε / 2 * transP M)) * gaussWeight T cc.fr k β) := by
            rw [← ENNReal.ofReal_mul hcL0.le, ← ENNReal.ofReal_mul (by positivity), hcL]
            ring_nf
        _ ≤ (∫⁻ s, ENNReal.ofReal (markProb M * ite₁ s) ∂st) * ENNReal.ofReal (markProb M *
              Real.exp (-(ε / 2 * transP M)) * gaussWeight T cc.fr k β) := by gcongr
        _ = ∫⁻ s, ENNReal.ofReal (markProb M * ite₁ s) * ENNReal.ofReal (markProb M *
              Real.exp (-(ε / 2 * transP M)) * gaussWeight T cc.fr k β) ∂st :=
            (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ Ψ β := by
            refine lintegral_mono_ae ?_
            filter_upwards [hst01] with s hs
            exact hfiber β hβS hβ s hs.1 hs.2
    · have hf : fg β = 0 := by simp only [hfg, Set.indicator, hβ, ite_false]
      rw [hf, mul_zero]
      exact zero_le
  -- the two error events
  set t : ℝ := (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) *
    (2 * Real.exp (-(M * (M ^ Cb) ^ 2) / 2)) with ht
  set r : ℝ := gL.real 𝒜ᶜ with hr
  have he₁ : gL Bxᶜ ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top gL _)]
    exact ENNReal.ofReal_le_ofReal (insertion_box_tail hM0 (by positivity))
  have he₂ : gL 𝒜ᶜ ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top gL _)]
    exact le_rfl
  have hr0 : 0 ≤ r := measureReal_nonneg
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by positivity
  -- the constants
  have hS'K : S' ≤ K₀ * M ^ 4 := by
    have := insertion_factor_le (C := Cu) hM1 hCu.le
    rw [hS', hK₀]; linarith
  have hcard : (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) ≤ 13 * M := by
    have e : Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) =
        (80 * (8 * cellSide M) - 12) + 12 := by simp [LayerIdx]
    rw [e]
    push_cast
    have h14 : M ^ (1 / 4 : ℝ) ≤ M := by
      calc M ^ (1 / 4 : ℝ) ≤ M ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        _ = M := Real.rpow_one M
    linarith
  set X : ℝ := Real.exp (ε * transP M / 2) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hXX : Real.exp (ε * transP M) = X * X := by
    rw [hX, ← Real.exp_add]; ring_nf
  have hXi : Real.exp (-(ε / 2 * transP M)) = X⁻¹ := by
    rw [hX, ← Real.exp_neg]; ring_nf
  have hq : 2 * S' / (c₃ * cL) ≤ Real.exp (ε * transP M) /
      (markProb M * markProb M * ∫ p, p.1 ∂st) := by
    have hEt' : 0 < Et := hEt
    have e : 2 * S' / (c₃ * cL) = (4 * S' / c₃) * X / (markProb M * markProb M * Et) := by
      rw [hcL, hXi]
      field_simp
      ring
    rw [e, hXX]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hX0.le
    calc 4 * S' / c₃ ≤ 4 * (K₀ * M ^ 4) / c₃ := by gcongr
      _ = 4 * K₀ / c₃ * M ^ 4 := by ring
      _ ≤ X := hM₆ M hM6'
  have hLpos : ∀ x : ℝ, 0 < L ^ x := fun x => Real.rpow_pos_of_pos hL0 x
  have hδinv : L ^ (-Cδ) = (L ^ Cδ)⁻¹ := Real.rpow_neg hL0.le Cδ
  have hu' : u = vecSq k * L ^ Cδ := by rw [hu, hδinv, div_inv_eq_mul]
  have hv' : vecSq k / (L ^ (-Cδ)) ^ 2 = vecSq k * L ^ (2 * Cδ) := by
    rw [hδinv, inv_pow, div_inv_eq_mul, show 2 * Cδ = Cδ + Cδ by ring,
      Real.rpow_add hL0, sq]
  have hEbound : 2 * S' / c₃ * u * t + 2 * (vecSq k / (L ^ (-Cδ)) ^ 2) * r ≤
      L ^ (-κe) * vecSq k := by
    -- the boxes
    have hT1 : 2 * S' / c₃ * u * t ≤ vecSq k * (L ^ (-κe) / 2) := by
      have hb := hM₇ M hM7' L hL1 hlogL
      have hS2 : 2 * S' / c₃ ≤ 2 * K₀ / c₃ * M ^ 4 := by
        calc 2 * S' / c₃ ≤ 2 * (K₀ * M ^ 4) / c₃ := by gcongr
          _ = _ := by ring
      have hcd2 : (Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) * 2 ≤ 26 * M := by
        linarith
      have hex : 0 < Real.exp (-(M * (M ^ Cb) ^ 2) / 2) := Real.exp_pos _
      have hcd0 : (0 : ℝ) ≤ Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) := by positivity
      calc 2 * S' / c₃ * u * t = vecSq k * ((2 * S' / c₃) *
            ((Fintype.card (LayerIdx (80 * (8 * cellSide M) - 12)) : ℝ) * 2) * L ^ Cδ *
              Real.exp (-(M * (M ^ Cb) ^ 2) / 2)) := by rw [hu', ht]; ring
        _ ≤ vecSq k * ((2 * K₀ / c₃ * M ^ 4) * (26 * M) * L ^ Cδ *
              Real.exp (-(M * (M ^ Cb) ^ 2) / 2)) := by
            gcongr
        _ = vecSq k * (2 * K₀ / c₃ * 26 * M ^ 5 * L ^ Cδ *
              Real.exp (-(M * (M ^ Cb) ^ 2) / 2)) := by ring
        _ ≤ vecSq k * (L ^ (-κe) / 2) := by gcongr
    -- the cubes
    have hT2 : 2 * (vecSq k / (L ^ (-Cδ)) ^ 2) * r ≤ vecSq k * (L ^ (-κe) / 2) := by
      have hl := hM₄ M hM4' L hL1 hlogL _ hm1 cc.fr
      have hsplitL : L ^ (-(κe + 1)) = L ^ (-κe) * L⁻¹ := by
        rw [show -(κe + 1) = -κe + -1 by ring, Real.rpow_add hL0, Real.rpow_neg_one]
      have hLi : L⁻¹ ≤ 1 / 4 := by
        rw [inv_le_comm₀ hL0 (by norm_num)]; linarith
      have hl' : L ^ (2 * Cδ) * r ≤ L ^ (-κe) / 4 := by
        calc L ^ (2 * Cδ) * r ≤ L ^ (-(κe + 1)) := hl
          _ = L ^ (-κe) * L⁻¹ := hsplitL
          _ ≤ L ^ (-κe) * (1 / 4) := by gcongr
          _ = L ^ (-κe) / 4 := by ring
      calc 2 * (vecSq k / (L ^ (-Cδ)) ^ 2) * r = 2 * vecSq k * (L ^ (2 * Cδ) * r) := by
            rw [hv']; ring
        _ ≤ 2 * vecSq k * (L ^ (-κe) / 4) := by gcongr
        _ = vecSq k * (L ^ (-κe) / 2) := by ring
    linarith
  exact insertion_assemble hS'0 hc₃ hcL0 hu0 (by positivity) ht0 hr0 h1 h2 h3 he₁ he₂ hq
    hEbound

end Anderson2D.Sampling
