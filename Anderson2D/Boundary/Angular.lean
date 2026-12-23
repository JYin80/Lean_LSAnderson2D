module

public import Anderson2D.Boundary.MarkedResponse
public import Anderson2D.Boundary.DeletedArc
public import Anderson2D.Boundary.Response

/-!
# Parallel copies and the angular estimate, §38.2.5

The relative angular estimate (38.27) for one copy of strength `b ≤ a` at a marked root, with an
abstract law of the displacement, and the scale bound (38.28) in cell units.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-! ### Passivity of the exterior and the root entry -/

/-- The quadratic form of a real diagonal matrix is real. -/
private theorem angular_dot_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (x : ι → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ x) =
      ((∑ p, d p * ‖x p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, show (starRingEnd ℂ) (x p) * ((d p : ℂ) * x p) =
    (d p : ℂ) * ((starRingEnd ℂ) (x p) * x p) by ring, Complex.conj_mul']
  push_cast
  ring

/-- Adding a real diagonal to a symmetric passive matrix keeps it symmetric and passive. -/
private theorem angular_absorb {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}
    (hT : Tᵀ = T) (hP : IsPassive T) (d : ι → ℝ) :
    (T + Matrix.diagonal fun p => (d p : ℂ))ᵀ = (T + Matrix.diagonal fun p => (d p : ℂ)) ∧
      IsPassive (T + Matrix.diagonal fun p => (d p : ℂ)) := by
  refine ⟨by rw [Matrix.transpose_add, hT, Matrix.diagonal_transpose], fun v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, angular_dot_diag, Complex.ofReal_im,
    add_zero]
  exact hP v

/-- The boundary matrix `𝒯` is the exterior matrix plus a real diagonal. -/
private theorem angular_boundaryHam_eq {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    boundaryHam T fr ω β = T + Matrix.diagonal fun p =>
      ((cornerDiag fr (fun c => ω (some c)) p +
        ω none * Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p + bumpDiag fr β p : ℝ) : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    rcases i with i | i <;>
      simp [boundaryHam, layerHam, cornerHam, singleProj, Matrix.add_apply] <;> ring
  · simp [boundaryHam, layerHam, cornerHam, singleProj, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]

/-- The boundary matrix of a symmetric passive exterior is symmetric and passive. -/
private theorem angular_boundaryHam_passive {m : ℕ} {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hT : Tᵀ = T) (hP : IsPassive T) (fr : LayerFrame) (ω : LayerVar → ℝ)
    (β : LayerIdx m → ℝ) :
    (boundaryHam T fr ω β)ᵀ = boundaryHam T fr ω β ∧ IsPassive (boundaryHam T fr ω β) := by
  rw [angular_boundaryHam_eq]
  exact angular_absorb hT hP _

/-- A real change of basis `Oᵀ 𝒯 O` keeps symmetry and passivity. -/
private theorem angular_conj_passive {ι κ : Type*} [Fintype ι] [Fintype κ]
    (O : Matrix ι κ ℝ) {H : Matrix ι ι ℂ} (hH : Hᵀ = H) (hP : IsPassive H) :
    ((O.map fun t : ℝ => (t : ℂ))ᵀ * H * O.map fun t : ℝ => (t : ℂ))ᵀ =
        (O.map fun t : ℝ => (t : ℂ))ᵀ * H * (O.map fun t : ℝ => (t : ℂ)) ∧
      IsPassive ((O.map fun t : ℝ => (t : ℂ))ᵀ * H * O.map fun t : ℝ => (t : ℂ)) := by
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, hH, Matrix.transpose_transpose,
    Matrix.mul_assoc], fun v => ?_⟩
  have hstar : (O.map fun t : ℝ => (t : ℂ)) *ᵥ star v =
      star ((O.map fun t : ℝ => (t : ℂ)) *ᵥ v) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.map_apply, star_sum, star_mul',
      Complex.star_def, Complex.conj_ofReal]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hstar]
  exact hP _

/-- The Schur complement of a symmetric passive matrix is symmetric and passive, whether or not
the eliminated block is invertible. -/
private theorem angular_schur_passive {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hM : Mᵀ = M) (hP : IsPassive M) :
    (schurC M)ᵀ = schurC M ∧ IsPassive (schurC M) := by
  classical
  by_cases h : IsUnit M.toBlocks₂₂.det
  · have habs : AbsorbsOn M 1 0 := fun v => by simpa using hP v
    obtain ⟨h1, h2⟩ := schur_passive le_rfl hM habs h
    exact ⟨h1, fun v => by simpa using h2 v⟩
  · have hinv : M.toBlocks₂₂⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ h
    have hS : schurC M = M.toBlocks₁₁ := by simp [schurC, hinv]
    rw [hS]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      have := congrFun (congrFun hM (Sum.inl i)) (Sum.inl j)
      simpa [Matrix.toBlocks₁₁, Matrix.transpose_apply] using this
    · have h1 := hP (Sum.elim v 0)
      have hMv : M *ᵥ Sum.elim v 0 = Sum.elim (M.toBlocks₁₁ *ᵥ v) (M.toBlocks₂₁ *ᵥ v) := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
        rw [Matrix.fromBlocks_mulVec]
        simp
      have hstar : star (Sum.elim v (0 : β → ℂ)) = Sum.elim (star v) 0 := by
        ext (a | b) <;> simp
      rw [hMv, hstar, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero] at h1
      exact h1

/-- The cell matrix is symmetric. -/
private theorem angular_cellMat_symm (L : ℕ) (v : punctSet L → ℝ) (E : ℝ) (x y : punctSet L) :
    cellMat L v E y x = cellMat L v E x y := by
  have h : planeAdj (y : Plane) (x : Plane) ↔ planeAdj (x : Plane) (y : Plane) := by
    unfold planeAdj; omega
  by_cases hxy : x = y
  · rw [hxy]
  · simp [cellMat, cellAdj, Matrix.sub_apply, Matrix.add_apply, h,
      Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ (Ne.symm hxy),
      Matrix.one_apply_ne hxy, Matrix.one_apply_ne (Ne.symm hxy)]

/-- The root entry of a response matrix with passive exterior: `Im G₀₀ ≥ a |G₀₀|²`. -/
private theorem angular_root_im {L : ℕ} {ιP : Type*} [Fintype ιP] [DecidableEq ιP]
    (v : punctSet L → ℝ) (E r a : ℝ) (N : Matrix (punctSet L) ιP ℝ) (Th : Matrix ιP ιP ℂ)
    (hTh : IsPassive Th) :
    a * ‖(respMat L v E r a N Th)⁻¹ (Sum.inl ()) (Sum.inl ())‖ ^ 2 ≤
      ((respMat L v E r a N Th)⁻¹ (Sum.inl ()) (Sum.inl ())).im := by
  set M := respMat L v E r a N Th with hMdef
  by_cases hM : IsUnit M.det
  swap
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]
    simp
  set M₀ := respMat L v E r 0 N 0 with hM₀def
  set M₁ : Matrix (Unit ⊕ (punctSet L ⊕ ιP)) (Unit ⊕ (punctSet L ⊕ ιP)) ℂ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => -(Complex.I * a)) 0 0 (Matrix.fromBlocks 0 0 0 Th)
    with hM₁def
  have hsplit : M = M₀ + M₁ := by
    rw [hMdef, hM₀def, hM₁def, respMat, respMat, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
    congr 1
    · ext i j
      simp only [Matrix.of_apply, Matrix.add_apply]
      push_cast
      ring
    · simp
    · simp
    · simp
  have hherm : M₀.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [hM₀def, respMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, angular_cellMat_symm]
  set u : Unit ⊕ (punctSet L ⊕ ιP) → ℂ := M⁻¹ *ᵥ Pi.single (Sum.inl ()) 1 with hudef
  have hu0 : u (Sum.inl ()) = M⁻¹ (Sum.inl ()) (Sum.inl ()) := by
    simp [hudef, Matrix.mulVec_single]
  have hMu : M *ᵥ u = Pi.single (Sum.inl ()) 1 := by
    rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  have hz : star u ⬝ᵥ (M *ᵥ u) = star (M⁻¹ (Sum.inl ()) (Sum.inl ())) := by
    rw [hMu, dotProduct_single, mul_one, Pi.star_apply, hu0]
  have h0 : (star u ⬝ᵥ (M₀ *ᵥ u)).im = 0 := hherm.im_star_dotProduct_mulVec_self u
  have hpas := hTh (fun p => u (Sum.inr (Sum.inr p)))
  have h1 : (star u ⬝ᵥ (M₁ *ᵥ u)).im =
      -(a * ‖u (Sum.inl ())‖ ^ 2) +
        (star (fun p => u (Sum.inr (Sum.inr p))) ⬝ᵥ
          (Th *ᵥ fun p => u (Sum.inr (Sum.inr p)))).im := by
    have e : star u ⬝ᵥ (M₁ *ᵥ u) = -(Complex.I * a) * (star (u (Sum.inl ())) * u (Sum.inl ())) +
        star (fun p => u (Sum.inr (Sum.inr p))) ⬝ᵥ (Th *ᵥ fun p => u (Sum.inr (Sum.inr p))) := by
      simp [hM₁def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      ring
    rw [e, Complex.add_im, Complex.star_def, Complex.conj_mul']
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
    ring
  have hq : (star u ⬝ᵥ (M *ᵥ u)).im =
      (star u ⬝ᵥ (M₀ *ᵥ u)).im + (star u ⬝ᵥ (M₁ *ᵥ u)).im := by
    rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_im]
  rw [hz, h0, h1, Complex.star_def, Complex.conj_im, ← hu0] at hq
  rw [← hu0]
  linarith

/-- `H_x` of the exterior matrix with the bumps absorbed is the boundary matrix `𝒯`. -/
private theorem angular_layerHam {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr ω =
      boundaryHam T fr ω β := by
  simp only [layerHam, cornerHam, boundaryHam]
  abel

/-- The exterior matrix `T̂` at the marked variables is symmetric and passive for every boundary
draw. -/
private theorem angular_Th_passive {m : ℕ} {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hT : Tᵀ = T) (hP : IsPassive T) (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    (schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)))ᵀ =
      schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)) ∧
    IsPassive (schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
        (layerBasis fr).map fun t : ℝ => (t : ℂ))) := by
  obtain ⟨h1, h2⟩ := angular_boundaryHam_passive hT hP fr ω β
  obtain ⟨h3, h4⟩ := angular_conj_passive (layerBasis fr) h1 h2
  exact angular_schur_passive h3 h4

/-- The hypothesis `b |G₀₀|² ≤ Im G₀₀` of (38.25) [eq:AC8] holds at every marked draw for
`b ≤ a` and a symmetric passive exterior. -/
private theorem angular_arc_hyp {L : ℕ} (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    {T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ} (hT : Tᵀ = T)
    (hP : IsPassive T) {a b : ℝ} (hba : b ≤ a) (d : ℝ) (X : MarkedVar L) :
    b * ‖markedG L fr v₀ E T d a X‖ ^ 2 ≤ (markedG L fr v₀ E T d a X).im := by
  have h := angular_root_im (branchPot L v₀ X.1 X.2.1) E
    (rootPot L (branchPot L v₀ X.1 X.2.1) E (shellResp L v₀ E ^ 2) X.2.2.1 d) a
    (retCoupling L fr) _ (angular_Th_passive hT hP fr X.2.2.2.1 X.2.2.2.2).2
  exact le_trans (mul_le_mul_of_nonneg_right hba (sq_nonneg _)) h

/-! ### Measurability on the marked variables and the displacement -/

section Measurable

variable {α n 𝕜 : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] [Field 𝕜]
  [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableInv 𝕜]

omit [MeasurableInv 𝕜] in
/-- The determinant of a matrix family with measurable entries is measurable. -/
private theorem angular_meas_det {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) : Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a matrix family with measurable entries are measurable. -/
private theorem angular_meas_inv {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (i j : n) : Measurable fun a => (M a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (angular_meas_det hM).inv.mul (angular_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hM _ _

end Measurable

section Schur

variable {α A B : Type*} [MeasurableSpace α] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
/-- The entries of the Schur complement of a matrix family with measurable entries are
measurable. -/
private theorem angular_meas_schurC {M : α → Matrix (A ⊕ B) (A ⊕ B) ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : A) :
    Measurable fun x => schurC (M x) i j := by
  have h22 : ∀ a b : B, Measurable fun x => (M x).toBlocks₂₂ a b := fun a b =>
    hM (Sum.inr a) (Sum.inr b)
  simp only [schurC, Matrix.sub_apply, Matrix.mul_apply]
  exact (hM _ _).sub (Finset.measurable_sum _ fun b _ =>
    (Finset.measurable_sum _ fun a _ => (hM _ _).mul (angular_meas_inv h22 a b)).mul (hM _ _))

omit [Fintype A] [DecidableEq A] in
/-- The entries of the transformed source of a matrix family with measurable entries are
measurable. -/
private theorem angular_meas_schurK {M : α → Matrix (A ⊕ B) (A ⊕ B) ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (k : A ⊕ B → ℂ) (j : A) :
    Measurable fun x => schurK (M x) k j := by
  have h22 : ∀ a b : B, Measurable fun x => (M x).toBlocks₂₂ a b := fun a b =>
    hM (Sum.inr a) (Sum.inr b)
  simp only [schurK, Pi.sub_apply, Matrix.mulVec, dotProduct]
  exact measurable_const.sub (Finset.measurable_sum _ fun a _ => (hM _ _).mul
    (Finset.measurable_sum _ fun b _ => (angular_meas_inv h22 a b).mul measurable_const))

end Schur

/-- The boundary matrix is jointly continuous in the uniforms and the bumps. -/
private theorem angular_ham_cont {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) :
    Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => boundaryHam T fr p.1 p.2 := by
  unfold boundaryHam layerHam cornerHam
  refine (((continuous_const.add (Continuous.matrix_diagonal (continuous_pi fun q => ?_))).add
    ((Complex.continuous_ofReal.comp ((continuous_apply none).comp continuous_fst)).smul
      continuous_const)).add (Continuous.matrix_diagonal (continuous_pi fun q => ?_)))
  · refine Complex.continuous_ofReal.comp ?_
    rcases q with i | ⟨ν, a⟩
    · simp only [cornerDiag, Sum.elim_inl]
      exact continuous_const
    · simp only [cornerDiag, Sum.elim_inr]
      fun_prop
  · refine Complex.continuous_ofReal.comp ?_
    rcases q with i | ⟨ν, a⟩
    · simp only [bumpDiag, Sum.elim_inl]
      fun_prop
    · simp only [bumpDiag, Sum.elim_inr]
      fun_prop

/-- The boundary matrix in the adapted basis is jointly continuous. -/
private theorem angular_adapt_cont {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) :
    Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ) :=
  (continuous_const.matrix_mul (angular_ham_cont T fr)).matrix_mul continuous_const

/-- The entries of the cell matrix are measurable in the shift and the jitters. -/
private theorem angular_meas_cellMat {L : ℕ} (v₀ : punctSet L → ℝ) (E : ℝ)
    (x y : punctSet L) :
    Measurable fun X : MarkedVar L => cellMat L (branchPot L v₀ X.1 X.2.1) E x y := by
  simp only [cellMat, branchPot, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> fun_prop

/-- The calibrated root is measurable in the shift and the jitters. -/
private theorem angular_meas_calRoot {L : ℕ} (v₀ : punctSet L → ℝ) (E : ℝ) :
    Measurable fun X : MarkedVar L => calRoot L (branchPot L v₀ X.1 X.2.1) E := by
  unfold calRoot
  refine measurable_const.add ?_
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun x _ => measurable_const.mul
    (Finset.measurable_sum _ fun y _ => (angular_meas_inv
      (fun i j => angular_meas_cellMat v₀ E i j) x y).mul measurable_const)

/-- The entries of the response matrix are measurable in the marked variables and the
displacement. -/
private theorem angular_meas_resp (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) (a : ℝ)
    (i j : Unit ⊕ (punctSet L ⊕ RetIdx (80 * L - 12))) :
    Measurable fun Y : MarkedVar L × ℝ => markedResp L fr v₀ E T Y.2 a Y.1 i j := by
  have hq : Measurable fun Y : MarkedVar L × ℝ => Y.1.2.2.2 := by fun_prop
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [markedResp, respMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.map_apply] <;>
    try exact measurable_const
  · refine (Complex.measurable_ofReal.comp ?_).sub_const _
    unfold rootPot
    exact ((((angular_meas_calRoot v₀ E).comp measurable_fst).add
      (measurable_const.mul (by fun_prop))).add measurable_snd).sub_const _
  · exact Complex.measurable_ofReal.comp ((angular_meas_cellMat v₀ E i j).comp measurable_fst)
  · refine (angular_meas_schurC (M := fun q : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ) =>
      ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr q.1 q.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)) (fun i j => ?_) i j).comp hq
    exact ((angular_adapt_cont T fr).matrix_elem i j).measurable

/-- `G₀₀` is measurable in the marked variables and the displacement. -/
private theorem angular_meas_G (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) (a : ℝ) :
    Measurable fun Y : MarkedVar L × ℝ => markedG L fr v₀ E T Y.2 a Y.1 :=
  angular_meas_inv (fun i j => angular_meas_resp L fr v₀ E T a i j) _ _

/-- The amplitude `t` is measurable in the marked variables and the displacement. -/
private theorem angular_meas_amp (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (k : LayerIdx (80 * L - 12) → ℂ) (a : ℝ) :
    Measurable fun Y : MarkedVar L × ℝ => markedAmp L fr v₀ E T k Y.2 a Y.1 := by
  have hq : Measurable fun Y : MarkedVar L × ℝ => Y.1.2.2.2 := by fun_prop
  unfold markedAmp
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
  refine Measurable.mul ?_ (measurable_const.mul ?_)
  · unfold markedSource
    refine (angular_meas_schurK (M := fun q : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ) =>
      ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr q.1 q.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)) (fun i j => ?_) _ j).comp hq
    exact ((angular_adapt_cont T fr).matrix_elem i j).measurable
  · exact angular_meas_inv (fun i j => angular_meas_resp L fr v₀ E T a i j) _ _

/-- The boundary weight `ρ` is jointly measurable. -/
private theorem angular_weight_meas {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) :
    Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => boundaryWeight T fr k p.1 p.2 := by
  have hc : Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      boundaryHam T fr p.1 p.2 - Complex.I • layerProj fr :=
    (angular_ham_cont T fr).sub continuous_const
  have hI := fun i j => angular_meas_inv
    (M := fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      boundaryHam T fr p.1 p.2 - Complex.I • layerProj fr)
    (fun i j => (hc.matrix_elem i j).measurable) i j
  unfold boundaryWeight vecSq
  refine Finset.measurable_sum _ fun i _ => (Measurable.norm ?_).pow_const 2
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul
    (Finset.measurable_sum _ fun l _ => (hI j l).mul measurable_const)

/-! ### The laws of the marked variables -/

/-- The bump law of positive half-width is a probability measure. -/
private theorem angular_bumpLaw_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
  refine ⟨?_⟩
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall fun y =>
      div_nonneg (h2 _) hw.le), integral_div, Measure.integral_comp_div, h1, smul_eq_mul,
    abs_of_pos hw, mul_one, div_self hw.ne', ENNReal.ofReal_one]

/-- A draw of the bump law of half-width `w > 0` lies in `[-w, w]` almost surely. -/
private theorem angular_bumpLaw_ae {w : ℝ} (hw : 0 < w) : ∀ᵐ y ∂bumpLaw w, |y| ≤ w := by
  have hmeas : MeasurableSet {y : ℝ | ¬ |y| ≤ w} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  rw [ae_iff, bumpLaw, withDensity_apply _ hmeas]
  refine (setLIntegral_congr_fun hmeas (g := fun _ => 0) fun y hy => ?_).trans lintegral_zero
  have hy' : 1 ≤ |y / w| := by
    simp only [Set.mem_ofPred_eq, not_le] at hy
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
    exact hy.le
  rw [bumpF_spec.2.2.1 _ hy', zero_div, ENNReal.ofReal_zero]

/-- The uniform law of positive half-width is a probability measure. -/
private theorem angular_unifLaw_prob {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (unifLaw h) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hh]

/-- The product of the 13 uniform laws is a constant multiple of the Lebesgue measure on the box
`layerBox h`. -/
private theorem angular_unif_pi {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ≥0∞, (Measure.pi fun _ : LayerVar => unifLaw h) =
      κ • volume.restrict (layerBox h) := by
  have := angular_unifLaw_prob hh
  have hmeas : MeasurableSet (Set.Icc (-h) h) := measurableSet_Icc
  refine ⟨∏ _i : LayerVar, (volume (Set.Icc (-h) h))⁻¹, Measure.pi_eq fun s hs => ?_⟩
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), layerBox,
    ← Set.pi_inter_distrib, volume_pi_pi, smul_eq_mul]
  simp only [unifLaw, cond_apply hmeas, Finset.prod_mul_distrib, Set.inter_comm (s _)]

/-- The event that `𝒯` and the missing block of `Oᵀ 𝒯 O` are invertible is measurable. -/
private theorem angular_unit_meas {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) :
    MeasurableSet {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (boundaryHam T fr p.1 p.2).det ∧
        IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
          (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det} := by
  have hc := angular_adapt_cont T fr
  have h22 : Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂ :=
    continuous_pi fun i => continuous_pi fun j => hc.matrix_elem (Sum.inr i) (Sum.inr j)
  simp only [isUnit_iff_ne_zero]
  exact ((isOpen_ne_fun (angular_ham_cont T fr).matrix_det continuous_const).inter
    (isOpen_ne_fun h22.matrix_det continuous_const)).measurableSet

/-- `𝒯` and the missing block of `Oᵀ 𝒯 O` are invertible for almost every boundary draw,
§38.1.2 [step:I2]. -/
private theorem angular_ae_unit {m : ℕ} {h : ℝ} (hh : 0 < h)
    (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) :
    ∀ᵐ p ∂boundaryLaw m h, IsUnit (boundaryHam T fr p.1 p.2).det ∧
      IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *
        boundaryHam T fr p.1 p.2 * (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det := by
  have hS := angular_unit_meas T fr
  have := angular_bumpLaw_prob hh
  have := angular_unifLaw_prob hh
  obtain ⟨κ, hκ⟩ := angular_unif_pi hh
  rw [ae_iff, boundaryLaw, ← Set.compl_ofPred, Measure.prod_apply_symm hS.compl]
  refine (lintegral_congr fun β => ?_).trans lintegral_zero
  have hz := ae_iff.1 (ae_layer_unit fr (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)))
  have hsub : (fun ω : LayerVar → ℝ => (ω, β)) ⁻¹'
      {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) | IsUnit (boundaryHam T fr p.1 p.2).det ∧
        IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
          (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det}ᶜ ⊆
      {ω | ¬ (IsUnit (layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).det ∧
          IsUnit ((layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).submatrix Sum.inr Sum.inr).det ∧
          IsUnit (layerAdapted (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).toBlocks₂₂.det)} := by
    intro ω hω hall
    apply hω
    have h1 := hall.1
    have h3 := hall.2.2
    rw [angular_layerHam] at h1
    rw [layerAdapted, angular_layerHam] at h3
    exact ⟨h1, h3⟩
  rw [hκ, smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right κ (le_antisymm ?_ zero_le)
  exact (Measure.le_iff'.1 Measure.restrict_le_self _).trans (measure_mono_null hsub hz).le

/-! ### Fubini over the marked variables and the displacement -/

/-- A lower bound on the fibres `d ∈ S` integrates to `ν(S)` times the bound. -/
private theorem angular_lower_avg {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] {F : α × ℝ → ℝ≥0∞} (hF : Measurable F) {S : Set ℝ}
    (hS : MeasurableSet S) {K : ℝ≥0∞} (hK : ∀ d ∈ S, K ≤ ∫⁻ x, F (x, d) ∂μ) :
    ν S * K ≤ ∫⁻ y, F y ∂μ.prod ν := by
  rw [lintegral_prod_symm' F hF]
  calc ν S * K = ∫⁻ d, S.indicator (fun _ => K) d ∂ν := by
        rw [lintegral_indicator_const hS, mul_comm]
    _ ≤ _ := lintegral_mono fun d => by
        by_cases hd : d ∈ S
        · rw [Set.indicator_of_mem hd]
          exact hK d hd
        · rw [Set.indicator_of_notMem hd]
          exact zero_le

/-- An upper bound on the innermost integral, valid for almost every value of the middle
variables and every displacement, integrates over a probability law of the displacement. -/
private theorem angular_upper_avg {β : Type*} [MeasurableSpace β] (μ : Measure ℝ) [SFinite μ]
    (R : Measure β) [SFinite R] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {g : (ℝ × β) × ℝ → ℝ≥0∞} (hg : Measurable g) {h : β → ℝ≥0∞}
    (hb : ∀ᵐ r ∂R, ∀ d, ∫⁻ u, g ((u, r), d) ∂μ ≤ h r) :
    ∫⁻ Y, g Y ∂(μ.prod R).prod ν ≤ ∫⁻ r, h r ∂R := by
  rw [lintegral_prod_symm' g hg]
  calc ∫⁻ d, ∫⁻ X, g (X, d) ∂μ.prod R ∂ν ≤ ∫⁻ d, ∫⁻ r, h r ∂R ∂ν := lintegral_mono fun d => by
        rw [lintegral_prod_symm' (fun X => g (X, d))
          (hg.comp (measurable_id.prodMk measurable_const))]
        exact lintegral_mono_ae (hb.mono fun r hr => hr d)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Integrating a function of the middle variables over a probability law of the first. -/
private theorem angular_avg_fst {β : Type*} [MeasurableSpace β] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (R : Measure β) [SFinite R] {h : β → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ X, h X.2 ∂μ.prod R = ∫⁻ r, h r ∂R := by
  rw [lintegral_prod_symm' (fun X => h X.2) (hh.comp measurable_snd)]
  simp only [lintegral_const, measure_univ, mul_one]

/-! ### The bounded `Z⁺` rows -/

/-- `CellData` and the jitter widths give the `Z⁺` row bound `|v + ζ - E| ≤ 7` of
(38.22) [eq:AC4] on the whole support of the jitters. -/
private theorem angular_rim_bound {L : ℕ} (hL : 1 ≤ L) {C₀ κw D₂ E a₀ : ℝ} (hκ : 0 < κw)
    (hD₂ : 0 ≤ D₂) {v₀ ζ : punctSet L → ℝ} (hcell : CellData L C₀ κw v₀ E a₀)
    (hζ : ∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) :
    ∀ x : punctSet L, (x : Plane) ∈ rimPlus L → |v₀ x + ζ x - E| ≤ 7 := by
  intro x hx
  have hcore : (x : Plane) ∉ coreSet L := by
    intro hc
    rw [rimPlus, Finset.mem_filter] at hx
    have h5 := hx.2
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at h5
    simp only [coreSet, Finset.mem_product, Finset.mem_Icc] at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    have ha : (x : Plane).1.natAbs ≤ L := by omega
    have hb : (x : Plane).2.natAbs ≤ L := by omega
    have : max (x : Plane).1.natAbs (x : Plane).2.natAbs ≤ L := max_le ha hb
    omega
  have hw : jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x ≤ 1 := by
    rw [jitterWidth, ite_eq_right_of_eq_false _ _ (eq_false hcore)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by linarith)
  have hv : v₀ x = a₀ := hcell.shell_const x hcore
  have he := hcell.energy
  have hz := (hζ x).trans hw
  rw [hv]
  calc |a₀ + ζ x - E| = |-(E - a₀) + ζ x| := by ring_nf
    _ ≤ |E - a₀| + |ζ x| := by rw [← abs_neg (E - a₀)]; exact abs_add_le _ _
    _ ≤ 7 := by linarith

/-! ### The pointwise bound and its integration -/

/-- The pointwise form of the second line of (38.27) [eq:AC10]: with
`|μ| ≤ C min(1, 1/(A_* |G|))`, `(|μ| + 1_{|g| ≤ q}) |t|² ≤ C (κ_c/(A_* q)) |t|² +
(C + 1) 1_{|g| ≤ q} |t|²`, where `g = κ_c G`. -/
private theorem angular_pointwise {α : Type*} {s : Set α} {y : α} {μ G κ' : ℂ}
    {Cda κ A q t2 : ℝ} (hCda : 0 < Cda) (hκ' : ‖κ'‖ = κ) (hκ : 0 < κ) (hA : 0 < A) (hq : 0 < q)
    (ht : 0 ≤ t2) (hs : y ∈ s ↔ ‖κ' * G‖ ≤ q) (hμ : ‖μ‖ ≤ Cda * min 1 (1 / (A * ‖G‖))) :
    (‖μ‖ + s.indicator (fun _ => (1 : ℝ)) y) * t2 ≤
      Cda * (κ / (A * q)) * t2 + (Cda + 1) * (s.indicator (fun _ => (1 : ℝ)) y * t2) := by
  have hk : 0 ≤ Cda * (κ / (A * q)) := by positivity
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy]
    have hm : Cda * min 1 (1 / (A * ‖G‖)) ≤ Cda :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hCda.le).trans_eq (mul_one _)
    have h1 : ‖μ‖ ≤ Cda := hμ.trans hm
    have h2 : (‖μ‖ + 1) * t2 ≤ (Cda + 1) * t2 := mul_le_mul_of_nonneg_right (by linarith) ht
    nlinarith [mul_nonneg hk ht]
  · rw [Set.indicator_of_notMem hy]
    have hgt : q < κ * ‖G‖ := by
      rw [hs, not_le, norm_mul, hκ'] at hy
      exact hy
    have hG : 0 < ‖G‖ := by
      by_contra h
      have : ‖G‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [this, mul_zero] at hgt
      linarith
    have h2 : min 1 (1 / (A * ‖G‖)) ≤ κ / (A * q) := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : ‖μ‖ ≤ Cda * (κ / (A * q)) := hμ.trans (mul_le_mul_of_nonneg_left h2 hCda.le)
    have h4 : ‖μ‖ * t2 ≤ Cda * (κ / (A * q)) * t2 := mul_le_mul_of_nonneg_right h3 ht
    simp only [add_zero, zero_mul, mul_zero]
    exact h4

/-- The integration of the pointwise bound: the term `1_{|g| ≤ q} |t|²` is compared with the
lower bound on `E|t|²`. -/
private theorem angular_combine {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g t2 : Ω → ℝ} {c₁ c₂ K₀ K₂ : ℝ} {I : ℝ≥0∞} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hK₂ : 0 ≤ K₂) (ht : ∀ Y, 0 ≤ t2 Y) (hg : ∀ Y, 0 ≤ g Y * t2 Y)
    (hpt : ∀ Y, f Y * t2 Y ≤ c₁ * t2 Y + c₂ * (g Y * t2 Y))
    (hm : Measurable fun Y => ENNReal.ofReal (t2 Y))
    (hsmall : ∫⁻ Y, ENNReal.ofReal (g Y * t2 Y) ∂P ≤ ENNReal.ofReal (K₂ * K₀) * I)
    (hlow : ENNReal.ofReal K₀ * I ≤ ∫⁻ Y, ENNReal.ofReal (t2 Y) ∂P) :
    ∫⁻ Y, ENNReal.ofReal (f Y * t2 Y) ∂P ≤
      ENNReal.ofReal (c₁ + c₂ * K₂) * ∫⁻ Y, ENNReal.ofReal (t2 Y) ∂P := by
  calc ∫⁻ Y, ENNReal.ofReal (f Y * t2 Y) ∂P
      ≤ ∫⁻ Y, (ENNReal.ofReal c₁ * ENNReal.ofReal (t2 Y) +
          ENNReal.ofReal c₂ * ENNReal.ofReal (g Y * t2 Y)) ∂P := lintegral_mono fun Y => by
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
          ← ENNReal.ofReal_add (mul_nonneg hc₁ (ht Y)) (mul_nonneg hc₂ (hg Y))]
        exact ENNReal.ofReal_le_ofReal (hpt Y)
    _ = ENNReal.ofReal c₁ * ∫⁻ Y, ENNReal.ofReal (t2 Y) ∂P +
          ENNReal.ofReal c₂ * ∫⁻ Y, ENNReal.ofReal (g Y * t2 Y) ∂P := by
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c₁ * ∫⁻ Y, ENNReal.ofReal (t2 Y) ∂P +
          ENNReal.ofReal c₂ * (ENNReal.ofReal K₂ * ∫⁻ Y, ENNReal.ofReal (t2 Y) ∂P) := by
        gcongr
        calc _ ≤ ENNReal.ofReal (K₂ * K₀) * I := hsmall
          _ = ENNReal.ofReal K₂ * (ENNReal.ofReal K₀ * I) := by
            rw [ENNReal.ofReal_mul hK₂, mul_assoc]
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal (c₁ + c₂ * K₂) * ∫⁻ Y, ENNReal.ofReal (t2 Y) ∂P := by
        rw [ENNReal.ofReal_add hc₁ (mul_nonneg hc₂ hK₂), ENNReal.ofReal_mul hc₂, add_mul, mul_assoc]

/-- On the event where `𝒯` and the missing block are invertible, `ρ = ‖(T̂ - i)⁻¹ k̂‖²` at the
marked variables, (38.16) [eq:I16]. -/
private theorem angular_ext_eq {m : ℕ} (fr : LayerFrame) {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hT : Tᵀ = T) (hP : IsPassive T) (k : LayerIdx m → ℂ) (ω : LayerVar → ℝ)
    (β : LayerIdx m → ℝ) (hH : IsUnit (boundaryHam T fr ω β).det)
    (hU : IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
      (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det) :
    extWeight (schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)))
      (schurK (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
        (layerBasis fr).map fun t : ℝ => (t : ℂ))
        (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k)) =
      boundaryWeight T fr k ω β := by
  obtain ⟨hs, hp⟩ := angular_absorb hT hP (bumpDiag fr β)
  have hH' : IsUnit (layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
      fr ω).det := by
    rw [angular_layerHam]
    exact hH
  have hU' : IsUnit (layerAdapted (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
      fr ω).toBlocks₂₂.det := by
    rw [layerAdapted, angular_layerHam]
    exact hU
  obtain ⟨-, -, -, -, h5⟩ := layerSchur_eq fr
    (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) hs hp k ω hH' hU' 0
  simp only [layerWeight, layerSchurT, layerSchurK, layerAdapted, angular_layerHam] at h5
  rw [extWeight, boundaryWeight]
  exact h5.symm

/-! ### The angular estimate, §38.2.5 [step:AC5] -/

/-- (38.27): for a fixed exterior, a copy of strength `b ≤ a`, any law of the
displacement with `Pr(|d| ≤ C_d κ_c) ≥ 1/2`, and `0 < q ≤ 1`: the lower bound on
`𝓔 = E|t|²` and `E[(|μ| + 1_{|g| ≤ q}) |t|²] ≤ C (κ_c/(A_* q) + L^C q e^{L^{.02}}) 𝓔`. -/
theorem angular_relative {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κw C₀ D₁ Db C₀' C₁ Cd : ℝ)
    (L₁ : ℕ) (hκ : 0 < κw) (hC₀ : 0 ≤ C₀) (hD₁ : C₀ + 5 < D₁) (hDb : 4 ≤ Db)
    (h₁ : 5 * Db + 3 ≤ C₀') (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀') (hCd : 0 ≤ Cd)
    (hpath : ShellPathHyp (1 / 100) C₀' (κw / 4) 6 C₁ L₁) :
    ∃ c₀ C D₂₀ : ℝ, 0 < c₀ ∧ ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ fr : LayerFrame, ∀ (v₀ : punctSet L → ℝ) (E a₀ : ℝ), CellData L C₀ κw v₀ E a₀ →
      ∀ T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ, Tᵀ = T → IsPassive T →
      ∀ (k : LayerIdx (80 * L - 12) → ℂ) (a b Astar q : ℝ), 0 < b → b ≤ a →
        a ≤ shellResp L v₀ E ^ 2 → 0 < Astar → b / Astar ≤ c₀ → 0 < q → q ≤ 1 →
      ∀ νd : Measure ℝ, IsProbabilityMeasure νd →
        1 / 2 ≤ νd.real {d | |d| ≤ Cd * shellResp L v₀ E ^ 2} →
        let P := (markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd
        let 𝓔 := ∫⁻ Y, ENNReal.ofReal (‖markedAmp L fr v₀ E T k Y.2 a Y.1‖ ^ 2) ∂P
        ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) / 2 *
            (a / shellResp L v₀ E ^ 2)) *
            ∫⁻ X, ENNReal.ofReal (boundaryWeight T fr k X.2.2.2.1 X.2.2.2.2)
              ∂markedPrior L D₁ D₂ Db (shellResp L v₀ E) ≤ 𝓔 ∧
          ∫⁻ Y, ENNReal.ofReal ((‖closeMean (shiftLaw χ Astar b.toNNReal) b
                (1 + 2 * Complex.I * b * markedG L fr v₀ E T Y.2 a Y.1)‖ +
              Set.indicator {Y : MarkedVar L × ℝ |
                  ‖(shellResp L v₀ E ^ 2 : ℂ) * markedG L fr v₀ E T Y.2 a Y.1‖ ≤ q}
                (fun _ => (1 : ℝ)) Y) * ‖markedAmp L fr v₀ E T k Y.2 a Y.1‖ ^ 2) ∂P ≤
            ENNReal.ofReal (C * (shellResp L v₀ E ^ 2 / (Astar * q) +
              (L : ℝ) ^ C * q * Real.exp ((L : ℝ) ^ (1 / 50 : ℝ)))) * 𝓔 := by
  obtain ⟨c₀, Cda, hc₀, hCda, hArc⟩ := deleted_arc hχ
  obtain ⟨Csr, hSR⟩ := small_response C₀ D₁ hC₀ hD₁
  obtain ⟨D₂lt, hLT⟩ := lower_transmission κw C₀ D₁ Db C₀' C₁ Cd L₁ hκ hC₀ hD₁ hDb h₁ h₂ hCd
    hpath
  refine ⟨c₀, max (max Cda (2 * (Cda + 1))) Csr, max D₂lt (2 * C₀ + 5), hc₀, fun D₂ hD₂ => ?_⟩
  obtain ⟨Llt, hLLt⟩ := hLT D₂ ((le_max_left _ _).trans hD₂)
  obtain ⟨Lsr, hLSr⟩ := hSR D₂ ((le_max_right _ _).trans hD₂)
  refine ⟨max 1 (max Llt Lsr), fun L hL fr v₀ E a₀ hcd T hTs hTp k a b Astar q hb hba haκ hA
    hbA hq hq1 νd hνd hhalf => ?_⟩
  intro P 𝓔
  -- elementary facts
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLlt : Llt ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLsr : Lsr ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hκ0 : 0 < shellResp L v₀ E ^ 2 := lt_of_lt_of_le ha haκ
  have hε0 : 0 < shellResp L v₀ E := lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => by
    rw [← h] at hκ0
    simp at hκ0
  have hD₂0 : 0 ≤ D₂ := by
    have := (le_max_right D₂lt (2 * C₀ + 5)).trans hD₂
    linarith
  -- the laws are probability measures
  have hr : (0 : ℝ) < (L : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
  have hh : (0 : ℝ) < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  have hwd : ∀ x, 0 < jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x := fun x => by
    have : (0 : ℝ) < (L : ℝ) ^ (-D₂) := Real.rpow_pos_of_pos hLpos _
    simp only [jitterWidth]
    split_ifs <;> positivity
  have := angular_unifLaw_prob hr
  have := angular_unifLaw_prob hh
  have := angular_bumpLaw_prob hh
  have := angular_bumpLaw_prob one_pos
  have : ∀ x, IsProbabilityMeasure
      (bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)) := fun x =>
    angular_bumpLaw_prob (hwd x)
  have : IsProbabilityMeasure (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))) := by
    unfold boundaryLaw
    infer_instance
  have : IsProbabilityMeasure (markedPrior L D₁ D₂ Db (shellResp L v₀ E)) := by
    unfold markedPrior
    infer_instance
  -- measurability
  have hFm : Measurable fun Y : MarkedVar L × ℝ =>
      ENNReal.ofReal (‖markedAmp L fr v₀ E T k Y.2 a Y.1‖ ^ 2) :=
    ((angular_meas_amp L fr v₀ E T k a).norm.pow_const 2).ennreal_ofReal
  have hSgm : MeasurableSet {Y : MarkedVar L × ℝ |
      ‖(shellResp L v₀ E ^ 2 : ℂ) * markedG L fr v₀ E T Y.2 a Y.1‖ ≤ q} :=
    measurableSet_le (measurable_const.mul (angular_meas_G L fr v₀ E T a)).norm measurable_const
  have hgm : Measurable fun Y : MarkedVar L × ℝ =>
      ENNReal.ofReal (Set.indicator {Y : MarkedVar L × ℝ |
        ‖(shellResp L v₀ E ^ 2 : ℂ) * markedG L fr v₀ E T Y.2 a Y.1‖ ≤ q}
          (fun _ => (1 : ℝ)) Y * ‖markedAmp L fr v₀ E T k Y.2 a Y.1‖ ^ 2) :=
    ((measurable_const.indicator hSgm).mul
      ((angular_meas_amp L fr v₀ E T k a).norm.pow_const 2)).ennreal_ofReal
  have hρm : Measurable fun r : (punctSet L → ℝ) × ℝ × (LayerVar → ℝ) ×
      (LayerIdx (80 * L - 12) → ℝ) => ENNReal.ofReal (boundaryWeight T fr k r.2.2.1 r.2.2.2) :=
    ((angular_weight_meas T fr k).comp (by fun_prop)).ennreal_ofReal
  -- the first line: (38.23) on the event `|d| ≤ C_d κ_c`
  have hS : MeasurableSet {d : ℝ | |d| ≤ Cd * shellResp L v₀ E ^ 2} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hfirst : ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) / 2 *
        (a / shellResp L v₀ E ^ 2)) *
        ∫⁻ X, ENNReal.ofReal (boundaryWeight T fr k X.2.2.2.1 X.2.2.2.2)
          ∂markedPrior L D₁ D₂ Db (shellResp L v₀ E) ≤
      ∫⁻ Y, ENNReal.ofReal (‖markedAmp L fr v₀ E T k Y.2 a Y.1‖ ^ 2)
        ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd := by
    have hlow := angular_lower_avg (markedPrior L D₁ D₂ Db (shellResp L v₀ E)) νd hFm hS
      (fun d hd => hLLt L hLlt fr v₀ E a₀ hcd T hTs hTp k d a hd ha haκ)
    refine le_trans ?_ hlow
    have hhalf' : ENNReal.ofReal (1 / 2) ≤ νd {d | |d| ≤ Cd * shellResp L v₀ E ^ 2} :=
      ENNReal.ofReal_le_of_le_toReal hhalf
    rw [show Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) / 2 * (a / shellResp L v₀ E ^ 2) =
        1 / 2 * (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) * (a / shellResp L v₀ E ^ 2)) by ring,
      ENNReal.ofReal_mul (by norm_num), mul_assoc]
    gcongr
  -- the boundary weight integrated over the remaining variables
  have hIρ : ∫⁻ X, ENNReal.ofReal (boundaryWeight T fr k X.2.2.2.1 X.2.2.2.2)
        ∂markedPrior L D₁ D₂ Db (shellResp L v₀ E) =
      ∫⁻ r, ENNReal.ofReal (boundaryWeight T fr k r.2.2.1 r.2.2.2)
        ∂(Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)).prod
          ((bumpLaw 1).prod (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)))) :=
    angular_avg_fst _ _ hρm
  -- the good event of the remaining variables
  have hζae : ∀ᵐ ζ ∂(Measure.pi fun x => bumpLaw
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)),
      ∀ x, |ζ x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x := by
    rw [ae_all_iff]
    intro x
    exact (measurePreserving_eval (fun x => bumpLaw
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)) x).quasiMeasurePreserving.ae
      (angular_bumpLaw_ae (hwd x))
  have hgood : ∀ᵐ r ∂(Measure.pi fun x => bumpLaw
      (jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x)).prod
        ((bumpLaw 1).prod (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)))),
      (∀ x, |r.1 x| ≤ jitterWidth L ((L : ℝ) ^ (-D₂)) (shellResp L v₀ E) x) ∧
        IsUnit (boundaryHam T fr r.2.2.1 r.2.2.2).det ∧
        IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr r.2.2.1 r.2.2.2 *
          (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det :=
    (Measure.quasiMeasurePreserving_fst.ae hζae).and
    (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (angular_ae_unit hh T fr)))
  -- the small-`g` term: (38.22) at every good draw and every displacement
  have hsmall : ∫⁻ Y, ENNReal.ofReal (Set.indicator {Y : MarkedVar L × ℝ |
        ‖(shellResp L v₀ E ^ 2 : ℂ) * markedG L fr v₀ E T Y.2 a Y.1‖ ≤ q}
          (fun _ => (1 : ℝ)) Y * ‖markedAmp L fr v₀ E T k Y.2 a Y.1‖ ^ 2)
        ∂(markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd ≤
      ENNReal.ofReal ((L : ℝ) ^ Csr * q * (a / shellResp L v₀ E ^ 2)) *
        ∫⁻ X, ENNReal.ofReal (boundaryWeight T fr k X.2.2.2.1 X.2.2.2.2)
          ∂markedPrior L D₁ D₂ Db (shellResp L v₀ E) := by
    have hK : 0 ≤ (L : ℝ) ^ Csr * q * (a / shellResp L v₀ E ^ 2) := by positivity
    rw [hIρ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (angular_upper_avg (unifLaw ((L : ℝ) ^ (-D₁))) _ νd hgm
      (h := fun r => ENNReal.ofReal ((L : ℝ) ^ Csr * q * (a / shellResp L v₀ E ^ 2) *
        boundaryWeight T fr k r.2.2.1 r.2.2.2)) ?_).trans_eq
      (lintegral_congr fun r => ENNReal.ofReal_mul hK)
    filter_upwards [hgood] with r hr
    intro d
    obtain ⟨ζ, b₀, ω, β⟩ := r
    obtain ⟨hζ, hH, hU⟩ := hr
    obtain ⟨hThs, hThp⟩ := angular_Th_passive hTs hTp fr ω β
    have key := hLSr L hLsr v₀ E hcd.unit hcd.inv_le ζ hζ
      (angular_rim_bound hL1 hκ hD₂0 hcd hζ) b₀ d a ha haκ (retCoupling L fr) _
      (schurK (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
        (layerBasis fr).map fun t : ℝ => (t : ℂ))
        (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k))
      (retCoupling_spec L hL1 fr).2 hThs hThp q hq hq1
    rw [angular_ext_eq fr hTs hTp k ω β hH hU] at key
    refine le_of_eq_of_le (lintegral_congr fun υ => ?_) key
    have hR : respRoot L (branchPot L v₀ υ ζ) E
        (rootPot L (branchPot L v₀ υ ζ) E (shellResp L v₀ E ^ 2) b₀ d) a
        (shellResp L v₀ E ^ 2) (retCoupling L fr)
        (schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
          (layerBasis fr).map fun t : ℝ => (t : ℂ))) =
        (shellResp L v₀ E ^ 2 : ℂ) * markedG L fr v₀ E T d a (υ, ζ, b₀, ω, β) := by
      simp only [respRoot, markedG, markedResp]
      push_cast
      rfl
    have hA : respAmp L (branchPot L v₀ υ ζ) E
        (rootPot L (branchPot L v₀ υ ζ) E (shellResp L v₀ E ^ 2) b₀ d) a
        (shellResp L v₀ E ^ 2) (retCoupling L fr)
        (schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
          (layerBasis fr).map fun t : ℝ => (t : ℂ)))
        (schurK (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
          (layerBasis fr).map fun t : ℝ => (t : ℂ))
          (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k)) =
        markedAmp L fr v₀ E T k d a (υ, ζ, b₀, ω, β) := by
      simp only [respAmp, markedAmp, markedSource, markedResp]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hR, hA]
    split_ifs <;> simp
  -- the comparison constant `2 L^C q e^{L^{1/50}}`
  have hKK : 2 * (L : ℝ) ^ Csr * q * Real.exp ((L : ℝ) ^ (1 / 50 : ℝ)) *
      (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) / 2 * (a / shellResp L v₀ E ^ 2)) =
      (L : ℝ) ^ Csr * q * (a / shellResp L v₀ E ^ 2) := by
    rw [Real.exp_neg]
    field_simp
  have hsecond := angular_combine ((markedPrior L D₁ D₂ Db (shellResp L v₀ E)).prod νd)
    (f := fun Y => ‖closeMean (shiftLaw χ Astar b.toNNReal) b
                (1 + 2 * Complex.I * b * markedG L fr v₀ E T Y.2 a Y.1)‖ +
              Set.indicator {Y : MarkedVar L × ℝ |
                  ‖(shellResp L v₀ E ^ 2 : ℂ) * markedG L fr v₀ E T Y.2 a Y.1‖ ≤ q}
                (fun _ => (1 : ℝ)) Y)
    (g := fun Y => Set.indicator {Y : MarkedVar L × ℝ |
                  ‖(shellResp L v₀ E ^ 2 : ℂ) * markedG L fr v₀ E T Y.2 a Y.1‖ ≤ q}
                (fun _ => (1 : ℝ)) Y)
    (t2 := fun Y => ‖markedAmp L fr v₀ E T k Y.2 a Y.1‖ ^ 2)
    (c₁ := Cda * (shellResp L v₀ E ^ 2 / (Astar * q))) (c₂ := Cda + 1)
    (K₀ := Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) / 2 * (a / shellResp L v₀ E ^ 2))
    (K₂ := 2 * (L : ℝ) ^ Csr * q * Real.exp ((L : ℝ) ^ (1 / 50 : ℝ)))
    (by positivity) (by linarith) (by positivity) (fun Y => sq_nonneg _)
    (fun Y => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
    (fun Y => angular_pointwise hCda
      (by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]) hκ0 hA hq (sq_nonneg _)
      Iff.rfl (hArc b Astar hb hA hbA _ (angular_arc_hyp fr v₀ E hTs hTp hba Y.2 Y.1)))
    hFm (by rw [hKK]; exact hsmall) hfirst
  refine ⟨hfirst, hsecond.trans ?_⟩
  -- the constants
  have hCCda : Cda ≤ max (max Cda (2 * (Cda + 1))) Csr :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : 2 * (Cda + 1) ≤ max (max Cda (2 * (Cda + 1))) Csr :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hCsr : Csr ≤ max (max Cda (2 * (Cda + 1))) Csr := le_max_right _ _
  have hLC : (L : ℝ) ^ Csr ≤ (L : ℝ) ^ max (max Cda (2 * (Cda + 1))) Csr :=
    Real.rpow_le_rpow_of_exponent_le hL1' hCsr
  have hx : 0 ≤ shellResp L v₀ E ^ 2 / (Astar * q) := by positivity
  have hy : 0 ≤ q * Real.exp ((L : ℝ) ^ (1 / 50 : ℝ)) := by positivity
  have e1 := mul_le_mul_of_nonneg_right hCCda hx
  have e2 : 2 * (Cda + 1) * (L : ℝ) ^ Csr ≤
      max (max Cda (2 * (Cda + 1))) Csr * (L : ℝ) ^ max (max Cda (2 * (Cda + 1))) Csr :=
    mul_le_mul hC2 hLC (by positivity) (by linarith)
  have e3 := mul_le_mul_of_nonneg_right e2 hy
  gcongr
  nlinarith [e1, e3]

/-- (38.28) in cell units: for `ε_c ≤ e^{-cL^{.1}}` and `A_* ≥ L^{-3100}`
(`A_* = M^{-620}`, `L = ⌈M^{1/5}⌉`), with `q = √κ_c = ε_c`,
`C(√κ_c/A_* + L^C √κ_c e^{L^{.02}}) ≤ e^{-(c/2) L^{.1}}`. -/
theorem angular_total (c C : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ε Astar : ℝ, 0 ≤ ε →
      ε ≤ Real.exp (-(c * (L : ℝ) ^ (1 / 10 : ℝ))) → (L : ℝ) ^ (-(3100 : ℝ)) ≤ Astar →
        C * (ε / Astar + (L : ℝ) ^ C * ε * Real.exp ((L : ℝ) ^ (1 / 50 : ℝ))) ≤
          Real.exp (-(c / 2 * (L : ℝ) ^ (1 / 10 : ℝ))) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 3100 C := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max 0 (Real.log (2 * C)) := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = max 1 (2 * (50 * K + 1 + B) / c) := ⟨_, rfl⟩
  refine ⟨⌈T₀ ^ 50⌉₊, fun L hL ε Astar hε0 hε hA => ?_⟩
  have hT1 : 1 ≤ T₀ := hT₀ ▸ le_max_left _ _
  have hT0 : (0 : ℝ) ≤ T₀ := by linarith
  have hLT : T₀ ^ 50 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have hL1 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hT1) hLT
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (L : ℝ) ^ (1 / 50 : ℝ) := ⟨_, rfl⟩
  have htT : T₀ ≤ t := by
    have := Real.rpow_le_rpow (pow_nonneg hT0 50) hLT (by norm_num : (0 : ℝ) ≤ ((50 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hT0 (by norm_num)] at this
    rwa [show ((50 : ℕ) : ℝ)⁻¹ = (1 / 50 : ℝ) by norm_num, ← ht] at this
  have ht1 : 1 ≤ t := hT1.trans htT
  have ht5 : (L : ℝ) ^ (1 / 10 : ℝ) = t ^ 5 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  have hlogL : Real.log L = 50 * Real.log t := by
    rw [ht, Real.log_rpow hLpos]
    ring
  have hA0 : 0 < Astar := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hA
  rw [← ht, ht5]
  rw [ht5] at hε
  have hbr : 0 ≤ ε / Astar + (L : ℝ) ^ C * ε * Real.exp t := by positivity
  rcases le_or_gt C 0 with hC | hC
  · have h1 : C * (ε / Astar + (L : ℝ) ^ C * ε * Real.exp t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC hbr
    exact h1.trans (Real.exp_pos _).le
  have hK3100 : (3100 : ℝ) ≤ K := hK ▸ le_max_left _ _
  have hKC : C ≤ K := hK ▸ le_max_right _ _
  have hLK : 0 < (L : ℝ) ^ K := Real.rpow_pos_of_pos hLpos _
  have hinv : 1 / Astar ≤ (L : ℝ) ^ K := by
    rw [div_le_iff₀ hA0]
    have h31 : (L : ℝ) ^ (3100 : ℝ) * (L : ℝ) ^ (-(3100 : ℝ)) = 1 := by
      rw [← Real.rpow_add hLpos]
      simp
    have hK1 : (L : ℝ) ^ (3100 : ℝ) ≤ (L : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le hL1 hK3100
    have := mul_le_mul_of_nonneg_left hA (Real.rpow_pos_of_pos hLpos (3100 : ℝ)).le
    nlinarith
  have h1 : ε / Astar ≤ (L : ℝ) ^ K * ε := by
    calc ε / Astar = ε * (1 / Astar) := by ring
      _ ≤ ε * (L : ℝ) ^ K := mul_le_mul_of_nonneg_left hinv hε0
      _ = _ := mul_comm _ _
  have h2 : (L : ℝ) ^ C ≤ (L : ℝ) ^ K := Real.rpow_le_rpow_of_exponent_le hL1 hKC
  have het : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hbr2 : ε / Astar + (L : ℝ) ^ C * ε * Real.exp t ≤
      2 * (L : ℝ) ^ K * Real.exp t * ε := by
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hε0 (Real.exp_pos t).le)
    have h4 : (L : ℝ) ^ K * ε ≤ (L : ℝ) ^ K * ε * Real.exp t :=
      le_mul_of_one_le_right (mul_nonneg hLK.le hε0) het
    nlinarith
  have key : 2 * C * (L : ℝ) ^ K * Real.exp t * Real.exp (-(c * t ^ 5)) ≤
      Real.exp (-(c / 2 * t ^ 5)) := by
    have hLKe : (L : ℝ) ^ K = Real.exp (K * (50 * Real.log t)) := by
      rw [Real.rpow_def_of_pos hLpos, hlogL, mul_comm]
    have h2C : 2 * C = Real.exp (Real.log (2 * C)) := (Real.exp_log (by linarith)).symm
    rw [hLKe, h2C, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hlog : Real.log t ≤ t := Real.log_le_self (by linarith)
    have hK0 : 0 ≤ K := by linarith
    have hB1 : Real.log (2 * C) ≤ B := hB ▸ le_max_right _ _
    have hB0 : 0 ≤ B := hB ▸ le_max_left _ _
    have hT : 2 * (50 * K + 1 + B) ≤ c * T₀ := by
      have := hT₀ ▸ le_max_right 1 (2 * (50 * K + 1 + B) / c)
      rw [div_le_iff₀ hc] at this
      linarith
    have ht4 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
    have ht5' : T₀ * t ≤ t ^ 5 := by
      have : T₀ * t ≤ t ^ 4 * t := mul_le_mul_of_nonneg_right (htT.trans ht4) (by linarith)
      linarith [show t ^ 4 * t = t ^ 5 by ring]
    have e1 : K * Real.log t ≤ K * t := mul_le_mul_of_nonneg_left hlog hK0
    have e2 : B ≤ B * t := le_mul_of_one_le_right hB0 ht1
    have e3 : 2 * (50 * K + 1 + B) * t ≤ c * T₀ * t :=
      mul_le_mul_of_nonneg_right hT (by linarith)
    have e4 : c * (T₀ * t) ≤ c * t ^ 5 := mul_le_mul_of_nonneg_left ht5' hc.le
    nlinarith
  calc C * (ε / Astar + (L : ℝ) ^ C * ε * Real.exp t)
      ≤ C * (2 * (L : ℝ) ^ K * Real.exp t * ε) := mul_le_mul_of_nonneg_left hbr2 hC.le
    _ ≤ C * (2 * (L : ℝ) ^ K * Real.exp t * Real.exp (-(c * t ^ 5))) := by gcongr
    _ = 2 * C * (L : ℝ) ^ K * Real.exp t * Real.exp (-(c * t ^ 5)) := by ring
    _ ≤ _ := key

end Anderson2D.Boundary
