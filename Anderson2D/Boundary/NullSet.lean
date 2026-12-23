module

public import Anderson2D.Boundary.Layer
public import Anderson2D.Model.Finite
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Null sets and the Schur form on the boundary layer, §38.1.2 and §38.1.5

For almost every draw of the structured shifts the layer Hamiltonian and its two compressions
are invertible, and the Schur complement on the retained coordinates carries the projected
inverse and the weight.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

variable {m : ℕ}

/-! ### Null sets along a line, §38.1.2 [step:I2] -/

/-- For a fixed complex square matrix `A`, the matrix `A + s I` is singular for only finitely
many real `s`. -/
private theorem nullSet_shift_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : {s : ℝ | (A + (s : ℂ) • (1 : Matrix ι ι ℂ)).det = 0}.Finite := by
  have hroot : {z : ℂ | A.charpoly.IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic A).ne_zero
  refine (hroot.preimage (f := fun s : ℝ => -((s : ℂ))) ?_).subset ?_
  · intro s _ t _ h
    exact Complex.ofReal_injective (neg_injective h)
  · intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have hB : Matrix.scalar ι (-(s : ℂ)) - A = -(A + (s : ℂ) • (1 : Matrix ι ι ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
        ring
      · simp [hij]
    rw [hB, Matrix.det_neg, hs, mul_zero]

/-- A continuous family of complex matrices on `ℝ^κ` that moves by `s I` along a fixed
direction `w` is invertible at Lebesgue-almost every point. -/
private theorem nullSet_ae_of_line {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : (κ → ℝ) → Matrix ι ι ℂ) (hA : Continuous A) (w : κ → ℝ)
    (hw : ∀ (ω : κ → ℝ) (s : ℝ), A (ω + s • w) = A ω + (s : ℂ) • (1 : Matrix ι ι ℂ)) :
    ∀ᵐ ω : κ → ℝ, IsUnit (A ω).det := by
  set f : (κ → ℝ) → ℂ := fun ω => (A ω).det with hf_def
  have hf : Continuous f := hA.matrix_det
  set Z : Set (κ → ℝ) := {ω | f ω = 0} with hZ_def
  set S : Set ((κ → ℝ) × ℝ) := {p | f (p.1 + p.2 • w) = 0} with hS_def
  have hS : MeasurableSet S :=
    (isClosed_eq (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
      continuous_const).measurableSet
  have hfibre : ∀ ω : κ → ℝ, (Prod.mk ω ⁻¹' S).Finite := by
    intro ω
    refine (nullSet_shift_finite (A ω)).subset ?_
    intro s hs
    simp only [Set.mem_preimage, hS_def, Set.mem_ofPred_eq, hf_def, hw] at hs
    exact hs
  have hprod1 : (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) S = 0 := by
    simp [Measure.prod_apply hS, Measure.restrict_apply' measurableSet_Icc,
      measure_mono_null Set.inter_subset_left ((hfibre _).measure_zero _)]
  have hprod2 : (volume.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) S = volume Z := by
    rw [Measure.prod_apply_symm hS]
    have : ∀ s : ℝ, volume ((fun ω : κ → ℝ => (ω, s)) ⁻¹' S) = volume Z := fun s =>
      measure_preimage_add_right volume (s • w) Z
    simp [this]
  have hZ : volume Z = 0 := by rw [← hprod2, hprod1]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hZ
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hω
  exact hω

/-! ### The layer Hamiltonian along the common shift -/

/-- `ω ↦ H_x` is continuous. -/
private theorem nullSet_layerHam_continuous (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) : Continuous fun ω : LayerVar → ℝ => layerHam T fr ω := by
  unfold layerHam cornerHam
  refine (continuous_const.add (Continuous.matrix_diagonal ?_)).add
    ((Complex.continuous_ofReal.comp (continuous_apply none)).smul continuous_const)
  refine continuous_pi fun p => ?_
  rcases p with i | c
  · simp only [cornerDiag, Sum.elim_inl]
    exact continuous_const
  · simp only [cornerDiag, Sum.elim_inr]
    fun_prop

/-- Moving `x` and every `s_ν` by `s` moves `H_x` by `s I`. -/
private theorem nullSet_layerHam_shift (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (ω : LayerVar → ℝ) (s : ℝ) :
    layerHam T fr (ω + s • fun v => Option.elim v 1 fun c => if c.2 = 0 then 1 else 0) =
      layerHam T fr ω + (s : ℂ) • (1 : Matrix (LayerIdx m) (LayerIdx m) ℂ) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    rcases p with i | ⟨ν, a⟩
    · simp [layerHam, cornerHam, cornerDiag, singleProj]
      ring
    · simp [layerHam, cornerHam, cornerDiag, singleProj]
      ring
  · simp [layerHam, cornerHam, singleProj, hpq]

/-! ### The adapted basis over `ℂ` -/

/-- The adapted basis `O`, real and orthogonal, as a complex matrix: `Oᵀ O = 1`, `O Oᵀ = 1`,
`Oᴴ = Oᵀ`. -/
private theorem nullSet_basis (fr : LayerFrame) :
    ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ *
        (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) = 1 ∧
      (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) *
        ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ = 1 ∧
      ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᴴ =
        ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ := by
  obtain ⟨h1, h2⟩ := layerBasis_orthogonal (m := m) fr
  refine ⟨?_, ?_, ?_⟩
  · ext c c'
    have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (congrFun h1 c) c')
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    push_cast at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
    rw [this]
    split_ifs <;> simp
  · ext p q
    have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (congrFun h2 p) q)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
    push_cast at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
    rw [this]
    split_ifs <;> simp
  · ext p q
    simp [Matrix.conjTranspose_apply]

/-- `vecSq v = v* v`. -/
private theorem nullSet_vecSq_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (vecSq v : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, vecSq, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

/-- A matrix with `Qᴴ Q = 1` preserves `vecSq`. -/
private theorem nullSet_vecSq_isometry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι κ ℂ) (hQ : Qᴴ * Q = 1) (v : κ → ℂ) : vecSq (Q *ᵥ v) = vecSq v := by
  apply Complex.ofReal_injective
  rw [nullSet_vecSq_eq, nullSet_vecSq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- `vecSq v = 0` only for `v = 0`. -/
private theorem nullSet_vecSq_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (h : vecSq v = 0) :
    v = 0 := by
  have h' := (Fintype.sum_eq_zero_iff_of_nonneg fun i => sq_nonneg ‖v i‖).1 h
  funext i
  have := congrFun h' i
  simpa using this

/-- Absorption `a > 0` everywhere makes a matrix invertible. -/
private theorem nullSet_unit_of_absorbs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {a : ℝ} (ha : 0 < a) (h : AbsorbsOn A 1 a) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h v
  rw [hAv, dotProduct_zero, Complex.zero_im, neg_zero, Matrix.one_mulVec] at h1
  have h2 : vecSq v = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 ha) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact hv (nullSet_vecSq_eq_zero h2)

/-- `v* D v` is real for a real diagonal `D`. -/
private theorem nullSet_im_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (w : ι → ℂ) : (star w ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ w)).im = 0 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Complex.im_sum, Pi.star_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `H_x = T + D` with `D` real diagonal. -/
private theorem nullSet_layerHam_diag (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (ω : LayerVar → ℝ) :
    layerHam T fr ω = T + Matrix.diagonal (fun p => ((cornerDiag fr (fun c => ω (some c)) p +
      ω none * Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p : ℝ) : ℂ)) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    rcases p with i | ⟨ν, a⟩
    · simp [layerHam, cornerHam, singleProj]
      ring
    · simp [layerHam, cornerHam, singleProj]
  · simp [layerHam, cornerHam, singleProj, hpq]

/-- Absorption of `T` passes to `Oᵀ H_x O`. -/
private theorem nullSet_adapted_absorbs {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (fr : LayerFrame) (ω : LayerVar → ℝ) {a : ℝ} (hT : AbsorbsOn T 1 a) :
    AbsorbsOn (layerAdapted T fr ω) 1 a := by
  obtain ⟨h1, -, h3⟩ := nullSet_basis (m := m) fr
  set O := (layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ) with hO
  intro v
  have hv := hT (O *ᵥ v)
  rw [Matrix.one_mulVec, nullSet_vecSq_isometry O (by rw [h3, h1]) v] at hv
  rw [Matrix.one_mulVec]
  have hpair : star v ⬝ᵥ (layerAdapted T fr ω *ᵥ v) =
      star (O *ᵥ v) ⬝ᵥ (layerHam T fr ω *ᵥ (O *ᵥ v)) := by
    rw [layerAdapted, ← hO, Matrix.star_mulVec, h3, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hpair, nullSet_layerHam_diag, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    nullSet_im_diag, add_zero]
  exact hv

/-- `Oᵀ A O` is invertible iff `A` is, and then `(Oᵀ A O)⁻¹ = Oᵀ A⁻¹ O`. -/
private theorem nullSet_conj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (O : Matrix ι κ ℂ) (h1 : Oᵀ * O = 1) (h2 : O * Oᵀ = 1)
    (A : Matrix ι ι ℂ) :
    (IsUnit (Oᵀ * A * O).det ↔ IsUnit A.det) ∧
      (IsUnit A.det → (Oᵀ * A * O)⁻¹ = Oᵀ * A⁻¹ * O) := by
  have hright : IsUnit A.det → Oᵀ * A * O * (Oᵀ * A⁻¹ * O) = 1 := by
    intro hA
    have e : Oᵀ * A * O * (Oᵀ * A⁻¹ * O) = Oᵀ * (A * (O * Oᵀ) * A⁻¹) * O := by
      simp only [Matrix.mul_assoc]
    rw [e, h2, Matrix.mul_one, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one, h1]
  refine ⟨⟨fun hM => ?_, fun hA => Matrix.isUnit_det_of_right_inverse (hright hA)⟩,
    fun hA => Matrix.inv_eq_right_inv (hright hA)⟩
  set M := Oᵀ * A * O with hM_def
  have hAeq : A = O * M * Oᵀ := by
    have e : O * (Oᵀ * A * O) * Oᵀ = (O * Oᵀ) * A * (O * Oᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [hM_def, e, h2, Matrix.one_mul, Matrix.mul_one]
  refine Matrix.isUnit_det_of_right_inverse (B := O * M⁻¹ * Oᵀ) ?_
  have e : O * M * Oᵀ * (O * M⁻¹ * Oᵀ) = O * (M * (Oᵀ * O) * M⁻¹) * Oᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hAeq, e, h1, Matrix.mul_one, Matrix.mul_nonsing_inv _ hM, Matrix.mul_one, h2]

/-! ### The null sets, §38.1.2 [step:I2] -/

/-- The null sets of §38.1.2: `H_x`, its corner compression and its missing
compression are invertible for almost every draw. -/
theorem ae_layer_unit (fr : LayerFrame) (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) :
    ∀ᵐ ω : LayerVar → ℝ, IsUnit (layerHam T fr ω).det ∧
      IsUnit ((layerHam T fr ω).submatrix Sum.inr Sum.inr).det ∧
      IsUnit (layerAdapted T fr ω).toBlocks₂₂.det := by
  set w : LayerVar → ℝ := fun v => Option.elim v 1 fun c => if c.2 = 0 then 1 else 0 with hw
  have hc := nullSet_layerHam_continuous T fr
  have hs := nullSet_layerHam_shift T fr
  obtain ⟨h1, -, -⟩ := nullSet_basis (m := m) fr
  set O := (layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ) with hO
  have e1 : ∀ᵐ ω : LayerVar → ℝ, IsUnit (layerHam T fr ω).det :=
    nullSet_ae_of_line _ hc w (hs ·)
  have e2 : ∀ᵐ ω : LayerVar → ℝ, IsUnit ((layerHam T fr ω).submatrix Sum.inr Sum.inr).det := by
    refine nullSet_ae_of_line _ (hc.matrix_submatrix _ _) w fun ω s => ?_
    rw [hs]
    ext a b
    simp [Matrix.one_apply]
  have e3 : ∀ᵐ ω : LayerVar → ℝ, IsUnit (layerAdapted T fr ω).toBlocks₂₂.det := by
    have hcA : Continuous fun ω : LayerVar → ℝ => layerAdapted T fr ω :=
      (continuous_const.matrix_mul hc).matrix_mul continuous_const
    refine nullSet_ae_of_line (fun ω => (layerAdapted T fr ω).toBlocks₂₂)
      (continuous_pi fun i => continuous_pi fun j =>
        (hcA.matrix_elem (Sum.inr i) (Sum.inr j))) w fun ω s => ?_
    have hM : layerAdapted T fr (ω + s • w) = layerAdapted T fr ω + (s : ℂ) • 1 := by
      rw [layerAdapted, layerAdapted, ← hO, hs, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
    rw [hM]
    ext a b
    simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  filter_upwards [e1, e2, e3] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### The Schur form on the layer, §38.1.5 [step:I5] -/

/-- `Π = O E₁ Oᵀ`, with `E₁` the projection onto the retained coordinates. -/
private theorem nullSet_proj (fr : LayerFrame) :
    layerProj (m := m) fr = (layerBasis (m := m) fr).map (fun t : ℝ => (t : ℂ)) *
      Matrix.fromBlocks (1 : Matrix (RetIdx m) (RetIdx m) ℂ) 0 0 (0 : Matrix (Fin 4) (Fin 4) ℂ) *
      ((layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ))ᵀ := by
  ext p q
  simp [layerProj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Conjugation by `Q` with `Qᴴ Q = 1`, `Q Qᴴ = 1` preserves `resOpLe`. -/
private theorem nullSet_resOpLe_conj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (Q : Matrix ι κ ℂ) (h1 : Qᴴ * Q = 1) (h2 : Q * Qᴴ = 1)
    (B : Matrix κ κ ℂ) (t : ℝ) : resOpLe (Q * B * Qᴴ) t ↔ resOpLe B t := by
  have hv : ∀ v : κ → ℂ, vecSq (Q *ᵥ v) = vecSq v := nullSet_vecSq_isometry Q h1
  have hv' : ∀ v : ι → ℂ, vecSq (Qᴴ *ᵥ v) = vecSq v :=
    nullSet_vecSq_isometry Qᴴ (by rw [Matrix.conjTranspose_conjTranspose, h2])
  constructor
  · intro h u
    have h' : vecSq ((Q * B * Qᴴ) *ᵥ (Q *ᵥ u)) ≤ t ^ 2 * vecSq (Q *ᵥ u) := h (Q *ᵥ u)
    have e : (Q * B * Qᴴ) *ᵥ (Q *ᵥ u) = Q *ᵥ (B *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [e, hv, hv] at h'
    exact h'
  · intro h v
    have h' : vecSq (B *ᵥ (Qᴴ *ᵥ v)) ≤ t ^ 2 * vecSq (Qᴴ *ᵥ v) := h (Qᴴ *ᵥ v)
    change vecSq _ ≤ t ^ 2 * vecSq _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, ← hv' v]
    exact h'

/-- `resOpLe` of `E₁ B E₁` is `resOpLe` of the retained block of `B`. -/
private theorem nullSet_resOpLe_block {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : Matrix (α ⊕ β) (α ⊕ β) ℂ) (t : ℝ) :
    resOpLe (Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ) * B *
      Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ)) t ↔
        resOpLe B.toBlocks₁₁ t := by
  have hE : Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ) * B *
      Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix β β ℂ) =
        Matrix.fromBlocks B.toBlocks₁₁ 0 0 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
    simp [Matrix.fromBlocks_multiply]
  rw [hE]
  constructor
  · intro h u
    have h' := h (Sum.elim u 0)
    simpa [Matrix.fromBlocks_mulVec, Fintype.sum_sum_type] using h'
  · intro h v
    have h1 := h (fun a => v (Sum.inl a))
    have h0 : 0 ≤ t ^ 2 * ∑ i, ‖v (Sum.inr i)‖ ^ 2 :=
      mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [Matrix.fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.zero_mulVec, add_zero, Pi.zero_apply, norm_zero] at h1 ⊢
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero, mul_add]
    exact h1.trans (le_add_of_nonneg_right h0)

/-- A block matrix whose lower-right block and Schur complement are invertible is
invertible. -/
private theorem nullSet_unit_of_schur {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) (h₂₂ : IsUnit M.toBlocks₂₂.det)
    (hS : IsUnit (schurC M).det) : IsUnit M.det := by
  let := Matrix.invertibleOfIsUnitDet _ h₂₂
  rw [← Matrix.fromBlocks_toBlocks M, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
  exact h₂₂.mul hS

/-- A passive `A` has `A - i` with absorption `1`. -/
private theorem nullSet_sub_I_absorbs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsPassive A) : AbsorbsOn (A - Complex.I • 1) 1 1 := by
  intro v
  have h := hA v
  have e : star v ⬝ᵥ ((A - Complex.I • 1) *ᵥ v) =
      star v ⬝ᵥ (A *ᵥ v) - Complex.I * (vecSq v : ℂ) := by
    rw [nullSet_vecSq_eq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e, Matrix.one_mulVec, one_mul]
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linarith

/-- (38.16) on the layer: `‖T̂⁻¹‖ = ‖Π H_x⁻¹ Π‖` and `ρ_x = ‖(T̂ - i)⁻¹ k̂‖²`; `T̂` is
symmetric and passive. -/
theorem layerSchur_eq (fr : LayerFrame) (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (hT : Tᵀ = T)
    (hP : IsPassive T) (k : LayerIdx m → ℂ) (ω : LayerVar → ℝ)
    (hH : IsUnit (layerHam T fr ω).det) (hU : IsUnit (layerAdapted T fr ω).toBlocks₂₂.det)
    (t : ℝ) :
    (layerSchurT T fr ω)ᵀ = layerSchurT T fr ω ∧ IsPassive (layerSchurT T fr ω) ∧
      IsUnit (layerSchurT T fr ω).det ∧
      (ProjInvLe T fr ω t ↔ resOpLe (layerSchurT T fr ω)⁻¹ t) ∧
      layerWeight T fr k ω =
        vecSq ((layerSchurT T fr ω - Complex.I • 1)⁻¹ *ᵥ layerSchurK T fr k ω) := by
  obtain ⟨h1, h2, h3⟩ := nullSet_basis (m := m) fr
  set O := (layerBasis (m := m) fr).map fun t : ℝ => (t : ℂ) with hO
  set E : Matrix (RetIdx m ⊕ Fin 4) (RetIdx m ⊕ Fin 4) ℂ := Matrix.fromBlocks 1 0 0 0 with hE
  have hPi : layerProj (m := m) fr = O * E * Oᵀ := nullSet_proj fr
  have hMdef : layerAdapted T fr ω = Oᵀ * layerHam T fr ω * O := rfl
  have hHsym : (layerHam T fr ω)ᵀ = layerHam T fr ω := by
    rw [nullSet_layerHam_diag, Matrix.transpose_add, hT, Matrix.diagonal_transpose]
  have hMsym : (layerAdapted T fr ω)ᵀ = layerAdapted T fr ω := by
    rw [hMdef]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hHsym, Matrix.mul_assoc]
  have hPas : AbsorbsOn (layerAdapted T fr ω) 1 0 :=
    nullSet_adapted_absorbs fr ω fun v => by simpa using hP v
  obtain ⟨hTs, hTa⟩ := schur_passive le_rfl hMsym hPas hU
  have hTpas : IsPassive (layerSchurT T fr ω) := by
    intro v
    have := hTa v
    rw [Matrix.one_mulVec, zero_mul] at this
    exact this
  have hMu : IsUnit (layerAdapted T fr ω).det := by
    rw [hMdef]
    exact (nullSet_conj O h1 h2 _).1.2 hH
  obtain ⟨hTu, hTinv⟩ := schur_inv hMu hU
  have hMinv : (layerAdapted T fr ω)⁻¹ = Oᵀ * (layerHam T fr ω)⁻¹ * O := by
    rw [hMdef]
    exact (nullSet_conj O h1 h2 _).2 hH
  refine ⟨hTs, hTpas, hTu, ?_, ?_⟩
  · have e : layerProj fr * (layerHam T fr ω)⁻¹ * layerProj fr =
        O * (E * (layerAdapted T fr ω)⁻¹ * E) * Oᴴ := by
      rw [hPi, hMinv, h3]
      simp only [Matrix.mul_assoc]
    unfold ProjInvLe
    rw [e, nullSet_resOpLe_conj O (by rw [h3, h1]) (by rw [h3, h2]), hE,
      nullSet_resOpLe_block, layerSchurT, hTinv]
    exact ⟨fun h => h.2, fun h => ⟨hH, h⟩⟩
  · set A' := layerHam T fr ω - Complex.I • layerProj fr with hA'
    have hM' : Oᵀ * A' * O = layerAdapted T fr ω - Complex.I • E := by
      have e : Oᵀ * (O * E * Oᵀ) * O = (Oᵀ * O) * E * (Oᵀ * O) := by
        simp only [Matrix.mul_assoc]
      rw [hA', hPi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e, h1,
        Matrix.one_mul, Matrix.mul_one, hMdef]
    obtain ⟨hC, hK⟩ := schurC_sub_proj (layerAdapted T fr ω) Complex.I
    have h22 : (layerAdapted T fr ω - Complex.I • E).toBlocks₂₂ =
        (layerAdapted T fr ω).toBlocks₂₂ := by
      ext i j
      simp [hE, Matrix.toBlocks₂₂]
    have hCu : IsUnit (schurC (layerAdapted T fr ω - Complex.I • E)).det := by
      rw [hE, hC]
      exact nullSet_unit_of_absorbs one_pos (nullSet_sub_I_absorbs hTpas)
    have hU' : IsUnit (layerAdapted T fr ω - Complex.I • E).toBlocks₂₂.det := by
      rw [h22]
      exact hU
    have hM'u : IsUnit (layerAdapted T fr ω - Complex.I • E).det :=
      nullSet_unit_of_schur _ hU' hCu
    have hA'u : IsUnit A'.det := (nullSet_conj O h1 h2 A').1.1 (by rw [hM']; exact hM'u)
    have hsolve := schur_solve hM'u hU' (Oᵀ *ᵥ k)
    rw [hE, hC, hK] at hsolve
    have hinv' : (layerAdapted T fr ω - Complex.I • E)⁻¹ = Oᵀ * A'⁻¹ * O := by
      rw [← hM']
      exact (nullSet_conj O h1 h2 A').2 hA'u
    have hy : (layerAdapted T fr ω - Complex.I • E)⁻¹ *ᵥ (Oᵀ *ᵥ k) = Oᵀ *ᵥ (A'⁻¹ *ᵥ k) := by
      rw [hinv', Matrix.mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [hE] at hy
    change vecSq (layerProj fr *ᵥ (A'⁻¹ *ᵥ k)) =
      vecSq ((schurC (layerAdapted T fr ω) - Complex.I • 1)⁻¹ *ᵥ
        schurK (layerAdapted T fr ω) (Oᵀ *ᵥ k))
    rw [hsolve, hy, hPi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      nullSet_vecSq_isometry O (by rw [h3, h1])]
    generalize Oᵀ *ᵥ (A'⁻¹ *ᵥ k) = z
    simp [hE, vecSq, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type]

end Anderson2D.Boundary
