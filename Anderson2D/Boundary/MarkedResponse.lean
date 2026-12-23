module

public import Anderson2D.Boundary.Transmission
public import Anderson2D.Boundary.Marked
public import Anderson2D.Boundary.NullSet

/-!
# The marked response and the lower transmission, §38.2.4

The response matrix, the source, the root resolvent entry and the transmission amplitude at the
marked variables, and the lower bound (38.23) averaged over the marked prior.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

/-- The response matrix of (38.21) at the marked variables, with displacement `d` and
root strength `a`. -/
def markedResp (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) (d a : ℝ)
    (X : MarkedVar L) :
    Matrix (Unit ⊕ (punctSet L ⊕ RetIdx (80 * L - 12)))
      (Unit ⊕ (punctSet L ⊕ RetIdx (80 * L - 12))) ℂ :=
  respMat L (branchPot L v₀ X.1 X.2.1) E
    (rootPot L (branchPot L v₀ X.1 X.2.1) E (shellResp L v₀ E ^ 2) X.2.2.1 d) a
    (retCoupling L fr)
    (schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr X.2.2.2.1 X.2.2.2.2 *
      (layerBasis fr).map fun t : ℝ => (t : ℂ)))

/-- `k̂` at the marked variables. -/
def markedSource (L : ℕ) (fr : LayerFrame)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (k : LayerIdx (80 * L - 12) → ℂ) (X : MarkedVar L) : RetIdx (80 * L - 12) → ℂ :=
  schurK (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr X.2.2.2.1 X.2.2.2.2 *
    (layerBasis fr).map fun t : ℝ => (t : ℂ)) (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k)

/-- `G₀₀` at the marked variables. -/
def markedG (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) (d a : ℝ)
    (X : MarkedVar L) : ℂ :=
  (markedResp L fr v₀ E T d a X)⁻¹ (Sum.inl ()) (Sum.inl ())

/-- `t` at the marked variables: `√(a/κ_c) k̂ᵀ u_Π = √a Σ_j k̂_j G_{j0}`. -/
def markedAmp (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (k : LayerIdx (80 * L - 12) → ℂ) (d a : ℝ) (X : MarkedVar L) : ℂ :=
  (Real.sqrt (a / shellResp L v₀ E ^ 2) : ℂ) * ∑ j, markedSource L fr T k X j *
    ((Real.sqrt (shellResp L v₀ E ^ 2) : ℂ) *
      (markedResp L fr v₀ E T d a X)⁻¹ (Sum.inr (Sum.inr j)) (Sum.inl ()))

/-! ### The bumps absorbed into the exterior matrix -/

/-- The quadratic form of a real diagonal matrix is real. -/
private theorem markedResp_dot_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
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
private theorem markedResp_absorb {m : ℕ} {T : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hT : Tᵀ = T) (hP : IsPassive T) (d : LayerIdx m → ℝ) :
    (T + Matrix.diagonal fun p => (d p : ℂ))ᵀ = (T + Matrix.diagonal fun p => (d p : ℂ)) ∧
      IsPassive (T + Matrix.diagonal fun p => (d p : ℂ)) := by
  refine ⟨by rw [Matrix.transpose_add, hT, Matrix.diagonal_transpose], fun v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im, markedResp_dot_diag, Complex.ofReal_im,
    add_zero]
  exact hP v

/-- `H_x` of the absorbed exterior matrix is the boundary matrix `𝒯`. -/
private theorem markedResp_layerHam {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr ω =
      boundaryHam T fr ω β := by
  simp only [layerHam, cornerHam, boundaryHam]
  abel

/-- The weight `ρ_x` of the absorbed exterior matrix is the boundary weight. -/
private theorem markedResp_layerWeight {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) :
    layerWeight (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr k ω =
      boundaryWeight T fr k ω β := by
  simp only [layerWeight, boundaryWeight, markedResp_layerHam]

/-! ### Measurability on the product space -/

section Measurable

variable {α n 𝕜 : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] [Field 𝕜]
  [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableInv 𝕜]

omit [MeasurableInv 𝕜] in
/-- The determinant of a matrix family with measurable entries is measurable. -/
private theorem markedResp_meas_det {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) : Measurable fun a => (M a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hM _ _).const_mul _

/-- The entries of the inverse of a matrix family with measurable entries are measurable. -/
private theorem markedResp_meas_inv {M : α → Matrix n n 𝕜}
    (hM : ∀ i j, Measurable fun a => M a i j) (i j : n) : Measurable fun a => (M a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (markedResp_meas_det hM).inv.mul (markedResp_meas_det fun k l => ?_)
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
private theorem markedResp_meas_schurC {M : α → Matrix (A ⊕ B) (A ⊕ B) ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (i j : A) :
    Measurable fun x => schurC (M x) i j := by
  have h22 : ∀ a b : B, Measurable fun x => (M x).toBlocks₂₂ a b := fun a b =>
    hM (Sum.inr a) (Sum.inr b)
  simp only [schurC, Matrix.sub_apply, Matrix.mul_apply]
  exact (hM _ _).sub (Finset.measurable_sum _ fun b _ =>
    (Finset.measurable_sum _ fun a _ => (hM _ _).mul (markedResp_meas_inv h22 a b)).mul (hM _ _))

omit [Fintype A] [DecidableEq A] in
/-- The entries of the transformed source of a matrix family with measurable entries are
measurable. -/
private theorem markedResp_meas_schurK {M : α → Matrix (A ⊕ B) (A ⊕ B) ℂ}
    (hM : ∀ i j, Measurable fun x => M x i j) (k : A ⊕ B → ℂ) (j : A) :
    Measurable fun x => schurK (M x) k j := by
  have h22 : ∀ a b : B, Measurable fun x => (M x).toBlocks₂₂ a b := fun a b =>
    hM (Sum.inr a) (Sum.inr b)
  simp only [schurK, Pi.sub_apply, Matrix.mulVec, dotProduct]
  exact measurable_const.sub (Finset.measurable_sum _ fun a _ => (hM _ _).mul
    (Finset.measurable_sum _ fun b _ => (markedResp_meas_inv h22 a b).mul measurable_const))

end Schur

/-- The boundary matrix is jointly continuous in the uniforms and the bumps. -/
private theorem markedResp_ham_cont {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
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
private theorem markedResp_adapt_cont {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) :
    Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ) :=
  (continuous_const.matrix_mul (markedResp_ham_cont T fr)).matrix_mul continuous_const

/-- The entries of the cell matrix are measurable in the shift and the jitters. -/
private theorem markedResp_meas_cellMat {L : ℕ} (v₀ : punctSet L → ℝ) (E : ℝ)
    (x y : punctSet L) :
    Measurable fun X : MarkedVar L => cellMat L (branchPot L v₀ X.1 X.2.1) E x y := by
  simp only [cellMat, branchPot, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> fun_prop

/-- The calibrated root is measurable in the shift and the jitters. -/
private theorem markedResp_meas_calRoot {L : ℕ} (v₀ : punctSet L → ℝ) (E : ℝ) :
    Measurable fun X : MarkedVar L => calRoot L (branchPot L v₀ X.1 X.2.1) E := by
  unfold calRoot
  refine measurable_const.add ?_
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum _ fun x _ => measurable_const.mul
    (Finset.measurable_sum _ fun y _ => (markedResp_meas_inv
      (fun i j => markedResp_meas_cellMat v₀ E i j) x y).mul measurable_const)

/-- The entries of the response matrix at the marked variables are measurable. -/
private theorem markedResp_meas_resp (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ) (d a : ℝ)
    (i j : Unit ⊕ (punctSet L ⊕ RetIdx (80 * L - 12))) :
    Measurable fun X : MarkedVar L => markedResp L fr v₀ E T d a X i j := by
  have hq : Measurable fun X : MarkedVar L => X.2.2.2 := by fun_prop
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [markedResp, respMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.map_apply] <;>
    try exact measurable_const
  · refine (Complex.measurable_ofReal.comp ?_).sub_const _
    unfold rootPot
    exact (((markedResp_meas_calRoot v₀ E).add (measurable_const.mul (by fun_prop))).add_const
      _).sub_const _
  · exact Complex.measurable_ofReal.comp (markedResp_meas_cellMat v₀ E i j)
  · refine (markedResp_meas_schurC (M := fun q : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ) =>
      ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr q.1 q.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)) (fun i j => ?_) i j).comp hq
    exact ((markedResp_adapt_cont T fr).matrix_elem i j).measurable

/-- The squared amplitude is a measurable function of the marked variables. -/
private theorem markedResp_meas_amp (L : ℕ) (fr : LayerFrame) (v₀ : punctSet L → ℝ) (E : ℝ)
    (T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ)
    (k : LayerIdx (80 * L - 12) → ℂ) (d a : ℝ) :
    Measurable fun X : MarkedVar L => ENNReal.ofReal (‖markedAmp L fr v₀ E T k d a X‖ ^ 2) := by
  have hq : Measurable fun X : MarkedVar L => X.2.2.2 := by fun_prop
  refine ((Measurable.norm ?_).pow_const 2).ennreal_ofReal
  unfold markedAmp
  refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
  refine Measurable.mul ?_ (measurable_const.mul ?_)
  · unfold markedSource
    refine (markedResp_meas_schurK (M := fun q : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ) =>
      ((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr q.1 q.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)) (fun i j => ?_) _ j).comp hq
    exact ((markedResp_adapt_cont T fr).matrix_elem i j).measurable
  · exact markedResp_meas_inv (fun i j => markedResp_meas_resp L fr v₀ E T d a i j) _ _

/-- On the set where `A` is invertible, `A⁻¹` is continuous. -/
private theorem markedResp_inv_contOn {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : X → Matrix ι ι ℂ} (hA : Continuous A) :
    ContinuousOn (fun x => (A x)⁻¹) {x | (A x).det ≠ 0} := by
  refine ((hA.matrix_det.continuousOn.inv₀ fun x hx => hx).smul
    hA.matrix_adjugate.continuousOn).congr fun x _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

/-- The boundary weight `ρ` is jointly measurable. -/
private theorem markedResp_weight_meas {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (k : LayerIdx m → ℂ) :
    Measurable fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) => boundaryWeight T fr k p.1 p.2 := by
  have hc : Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      boundaryHam T fr p.1 p.2 - Complex.I • layerProj fr :=
    (markedResp_ham_cont T fr).sub continuous_const
  have hI := fun i j => markedResp_meas_inv
    (M := fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      boundaryHam T fr p.1 p.2 - Complex.I • layerProj fr)
    (fun i j => (hc.matrix_elem i j).measurable) i j
  unfold boundaryWeight vecSq
  refine Finset.measurable_sum _ fun i _ => (Measurable.norm ?_).pow_const 2
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul
    (Finset.measurable_sum _ fun l _ => (hI j l).mul measurable_const)

/-- The event `‖Π 𝒯⁻¹ Π‖ ≤ t` with `𝒯` invertible is measurable in the uniforms and the
bumps. -/
private theorem markedResp_good_meas {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (t : ℝ) :
    MeasurableSet {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (boundaryHam T fr p.1 p.2).det ∧
        resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr) t} := by
  have hc := markedResp_ham_cont (m := m) T fr
  set U := {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) | (boundaryHam T fr p.1 p.2).det ≠ 0}
    with hU
  have hUo : IsOpen U := isOpen_ne_fun hc.matrix_det continuous_const
  set C := {N : Matrix (LayerIdx m) (LayerIdx m) ℂ | resOpLe N t} with hC
  have hCc : IsClosed C := by
    have e : C = ⋂ u : LayerIdx m → ℂ,
        {N : Matrix (LayerIdx m) (LayerIdx m) ℂ |
          ∑ i, ‖(N *ᵥ u) i‖ ^ 2 ≤ t ^ 2 * ∑ i, ‖u i‖ ^ 2} := by
      ext N
      simp [hC, resOpLe]
    rw [e]
    exact isClosed_iInter fun u => isClosed_le (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2)
      continuous_const
  set F := fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
    layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr with hF
  have hFc : ContinuousOn F U := by
    have hg : Continuous fun R : Matrix (LayerIdx m) (LayerIdx m) ℂ =>
        layerProj fr * R * layerProj fr :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hg.comp_continuousOn (markedResp_inv_contOn hc)
  have hO := hFc.isOpen_inter_preimage hUo hCc.isOpen_compl
  have e : {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (boundaryHam T fr p.1 p.2).det ∧
        resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr) t} =
      U \ (U ∩ F ⁻¹' Cᶜ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, hU, hC, hF, isUnit_iff_ne_zero]
    tauto
  rw [e]
  exact hUo.measurableSet.diff hO.measurableSet

/-- The event that the missing block of the boundary matrix in the adapted basis is invertible is
measurable. -/
private theorem markedResp_unit_meas {m : ℕ} (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) :
    MeasurableSet {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det} := by
  have hc := markedResp_adapt_cont T fr
  have h22 : Continuous fun p : (LayerVar → ℝ) × (LayerIdx m → ℝ) =>
      (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂ :=
    continuous_pi fun i => continuous_pi fun j => hc.matrix_elem (Sum.inr i) (Sum.inr j)
  have e : {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) |
      IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det} =
      {p | (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det ≠ 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero]
  rw [e]
  exact (isOpen_ne_fun h22.matrix_det continuous_const).measurableSet

/-! ### The laws of the boundary variables -/

/-- The bump law of positive half-width is a probability measure. -/
private theorem markedResp_bumpLaw_prob {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (bumpLaw w) := by
  obtain ⟨h1, h2, -, -⟩ := bumpF_spec
  have hi : Integrable bumpF := Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hi' : Integrable fun y : ℝ => bumpF (y / w) / w := (hi.comp_div hw.ne').div_const w
  refine ⟨?_⟩
  rw [bumpLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall fun y =>
      div_nonneg (h2 _) hw.le), integral_div, Measure.integral_comp_div, h1, smul_eq_mul,
    abs_of_pos hw, mul_one, div_self hw.ne', ENNReal.ofReal_one]

/-- The bump law of half-width `1` gives mass `1` to `[-1, 1]`. -/
private theorem markedResp_bumpLaw_one : bumpLaw 1 {y : ℝ | |y| ≤ 1} = 1 := by
  have := markedResp_bumpLaw_prob one_pos
  have hmeas : MeasurableSet {y : ℝ | |y| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [← prob_compl_eq_zero_iff hmeas, bumpLaw, withDensity_apply _ hmeas.compl]
  refine (setLIntegral_congr_fun hmeas.compl (g := fun _ => 0) fun y hy => ?_).trans lintegral_zero
  have hy' : 1 ≤ |y| := by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
    exact hy.le
  rw [div_one, div_one, bumpF_spec.2.2.1 y hy', ENNReal.ofReal_zero]

/-- The uniform law of positive half-width is a probability measure. -/
private theorem markedResp_unifLaw_prob {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (unifLaw h) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;>
    rw [Real.volume_Icc] <;> simp [ENNReal.ofReal_eq_zero, hh]

/-- The product of the 13 uniform laws is a constant multiple of the Lebesgue measure on the box
`layerBox h`. -/
private theorem markedResp_unif_pi {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ≥0∞, (Measure.pi fun _ : LayerVar => unifLaw h) =
      κ • volume.restrict (layerBox h) := by
  have := markedResp_unifLaw_prob hh
  have hmeas : MeasurableSet (Set.Icc (-h) h) := measurableSet_Icc
  refine ⟨∏ _i : LayerVar, (volume (Set.Icc (-h) h))⁻¹, Measure.pi_eq fun s hs => ?_⟩
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), layerBox,
    ← Set.pi_inter_distrib, volume_pi_pi, smul_eq_mul]
  simp only [unifLaw, cond_apply hmeas, Finset.prod_mul_distrib, Set.inter_comm (s _)]

/-- The missing block of the boundary matrix in the adapted basis is invertible for almost every
boundary draw, §38.1.2 [step:I2]. -/
private theorem markedResp_ae_unit {m : ℕ} {h : ℝ} (hh : 0 < h)
    (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) :
    ∀ᵐ p ∂boundaryLaw m h, IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *
      boundaryHam T fr p.1 p.2 * (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det := by
  have hS := markedResp_unit_meas T fr
  have := markedResp_bumpLaw_prob hh
  have := markedResp_unifLaw_prob hh
  obtain ⟨κ, hκ⟩ := markedResp_unif_pi hh
  have hS' : MeasurableSet {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) | ¬ IsUnit
      (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
        (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det} := hS.compl
  rw [ae_iff, boundaryLaw, Measure.prod_apply_symm hS']
  refine (lintegral_congr fun β => ?_).trans lintegral_zero
  have hz := ae_iff.1 (ae_layer_unit fr (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)))
  have hsub : (fun ω : LayerVar → ℝ => (ω, β)) ⁻¹'
      {p : (LayerVar → ℝ) × (LayerIdx m → ℝ) | ¬ IsUnit
        (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
          (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det} ⊆
      {ω | ¬ (IsUnit (layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).det ∧
          IsUnit ((layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).submatrix Sum.inr Sum.inr).det ∧
          IsUnit (layerAdapted (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
            fr ω).toBlocks₂₂.det)} := by
    intro ω hω hall
    apply hω
    have := hall.2.2
    rwa [layerAdapted, markedResp_layerHam] at this
  rw [hκ, smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right κ (le_antisymm ?_ zero_le)
  exact (Measure.le_iff'.1 Measure.restrict_le_self _).trans (measure_mono_null hsub hz).le

/-- Change of the order of integration over `(υ, ζ)` and the remaining marked variables. -/
private theorem markedResp_split {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν]
    [SFinite τ] {g : α × β × γ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂μ.prod (ν.prod τ) = ∫⁻ z, ∫⁻ p, g (p.1, p.2, z) ∂μ.prod ν ∂τ := by
  rw [← (measurePreserving_prodAssoc μ ν τ).lintegral_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding g]
  exact lintegral_prod_symm (fun z => g (MeasurableEquiv.prodAssoc z))
    (hg.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable

/-- Schur reduction of the boundary matrix on the retained coordinates, §38.1.5 [step:I5]: for
boundary variables on the retained event, the matrix `T̂` and the source `k̂` of the marked
response are symmetric, passive, invertible with `‖T̂⁻¹‖ ≤ t`, and carry the boundary weight. -/
private theorem markedResp_bridge {m : ℕ} (fr : LayerFrame)
    (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (hTs : Tᵀ = T) (hTp : IsPassive T)
    (k : LayerIdx m → ℂ) (ω : LayerVar → ℝ) (β : LayerIdx m → ℝ) (t : ℝ)
    (hH : IsUnit (boundaryHam T fr ω β).det)
    (hP : resOpLe (layerProj fr * (boundaryHam T fr ω β)⁻¹ * layerProj fr) t)
    (hU : IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
      (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det) :
    ∃ (Th : Matrix (RetIdx m) (RetIdx m) ℂ) (kh : RetIdx m → ℂ),
      Thᵀ = Th ∧ IsPassive Th ∧ IsUnit Th.det ∧ resOpLe Th⁻¹ t ∧
        extWeight Th kh = boundaryWeight T fr k ω β ∧
        schurC (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
          (layerBasis fr).map fun t : ℝ => (t : ℂ)) = Th ∧
        schurK (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr ω β *
          (layerBasis fr).map fun t : ℝ => (t : ℂ))
          (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ *ᵥ k) = kh := by
  obtain ⟨hs, hp⟩ := markedResp_absorb hTs hTp (bumpDiag fr β)
  have hH' : IsUnit (layerHam (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
      fr ω).det := by
    rw [markedResp_layerHam]
    exact hH
  have hU' : IsUnit (layerAdapted (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ))
      fr ω).toBlocks₂₂.det := by
    rw [layerAdapted, markedResp_layerHam]
    exact hU
  obtain ⟨h1, h2, h3, h4, h5⟩ := layerSchur_eq fr
    (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) hs hp k ω hH' hU' t
  refine ⟨layerSchurT (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr ω,
    layerSchurK (T + Matrix.diagonal fun p => ((bumpDiag fr β p : ℝ) : ℂ)) fr k ω, h1, h2, h3,
    h4.1 ⟨hH', ?_⟩, ?_, ?_, ?_⟩
  · rw [markedResp_layerHam]
    exact hP
  · rw [extWeight, ← h5, markedResp_layerWeight]
  · simp only [layerSchurT, layerAdapted, markedResp_layerHam]
  · simp only [layerSchurK, layerAdapted, markedResp_layerHam]

/-- (38.23): `E_{B,υ,ζ} |t|² ≥ e^{-L^{.02}} (a/κ_c) E_B ρ`. -/
theorem lower_transmission (κw C₀ D₁ Db C₀' C₁ Cd : ℝ) (L₁ : ℕ) (hκ : 0 < κw) (hC₀ : 0 ≤ C₀)
    (hD₁ : C₀ + 5 < D₁) (hDb : 4 ≤ Db) (h₁ : 5 * Db + 3 ≤ C₀') (h₂ : 2 * C₀ + D₁ + 4 ≤ C₀')
    (hCd : 0 ≤ Cd) (hpath : ShellPathHyp (1 / 100) C₀' (κw / 4) 6 C₁ L₁) :
    ∃ D₂₀ : ℝ, ∀ D₂ : ℝ, D₂₀ ≤ D₂ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ fr : LayerFrame,
      ∀ (v₀ : punctSet L → ℝ) (E a₀ : ℝ), CellData L C₀ κw v₀ E a₀ →
      ∀ T : Matrix (LayerIdx (80 * L - 12)) (LayerIdx (80 * L - 12)) ℂ, Tᵀ = T → IsPassive T →
      ∀ (k : LayerIdx (80 * L - 12) → ℂ) (d a : ℝ), |d| ≤ Cd * shellResp L v₀ E ^ 2 → 0 < a →
        a ≤ shellResp L v₀ E ^ 2 →
        ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) * (a / shellResp L v₀ E ^ 2)) *
            ∫⁻ X, ENNReal.ofReal (boundaryWeight T fr k X.2.2.2.1 X.2.2.2.2)
              ∂markedPrior L D₁ D₂ Db (shellResp L v₀ E) ≤
          ∫⁻ X, ENNReal.ofReal (‖markedAmp L fr v₀ E T k d a X‖ ^ 2)
            ∂markedPrior L D₁ D₂ Db (shellResp L v₀ E) := by
  obtain ⟨D₂₀, hD₂₀⟩ := lower_transmission_fixed κw C₀ D₁ Db C₀' C₁ Cd L₁ hκ hC₀ hD₁ hDb h₁ h₂
    hCd hpath
  obtain ⟨c, hc, Hb⟩ := boundary_estimate
  have hDb0 : 0 < Db := by linarith
  obtain ⟨Lb, HLb⟩ := Hb Db hDb0
  refine ⟨D₂₀, fun D₂ hD₂ => ?_⟩
  obtain ⟨Lf, HLf⟩ := hD₂₀ D₂ hD₂
  refine ⟨max (max 1 (max Lf Lb)) ⌈(max 0 (-2 * Real.log c)) ^ 50⌉₊, fun L hL fr v₀ E a₀ hcd T hTs
    hTp k d a hd ha haε => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLf : Lf ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  have hLb : Lb ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL)
  have hLc : (max 0 (-2 * Real.log c)) ^ 50 ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  -- the constant `e^{-L^{1/50}} ≤ c e^{-L^{1/50}/2}`
  have hconst : Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) ≤
      c * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) := by
    have h0 : (0 : ℝ) ≤ max 0 (-2 * Real.log c) := le_max_left _ _
    have hs : max 0 (-2 * Real.log c) ≤ (L : ℝ) ^ (1 / 50 : ℝ) := by
      have := Real.rpow_le_rpow (pow_nonneg h0 50) hLc (by norm_num : (0 : ℝ) ≤ ((50 : ℕ) : ℝ)⁻¹)
      rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at this
      rwa [show ((50 : ℕ) : ℝ)⁻¹ = (1 / 50 : ℝ) by norm_num] at this
    have hlog : -((L : ℝ) ^ (1 / 50 : ℝ)) / 2 ≤ Real.log c := by
      have := (le_max_right 0 (-2 * Real.log c)).trans hs
      linarith
    have hexp : Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) ≤ c := by
      have := Real.exp_le_exp.2 hlog
      rwa [Real.exp_log hc] at this
    calc Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) =
        Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ c * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  -- the laws are probability measures
  set ε := shellResp L v₀ E with hεdef
  have hε2 : 0 < ε ^ 2 := lt_of_lt_of_le ha haε
  have hε : 0 < ε := lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => by
    rw [← h] at hε2
    simp at hε2
  have hr : (0 : ℝ) < (L : ℝ) ^ (-D₁) := Real.rpow_pos_of_pos hLpos _
  have hw : (0 : ℝ) < (L : ℝ) ^ (-D₂) := Real.rpow_pos_of_pos hLpos _
  have hh : (0 : ℝ) < (L : ℝ) ^ (-Db) := Real.rpow_pos_of_pos hLpos _
  have hwd : ∀ x, 0 < jitterWidth L ((L : ℝ) ^ (-D₂)) ε x := fun x => by
    simp only [jitterWidth]
    split_ifs <;> positivity
  have := markedResp_unifLaw_prob hr
  have := markedResp_unifLaw_prob hh
  have := markedResp_bumpLaw_prob hh
  have := markedResp_bumpLaw_prob one_pos
  have : ∀ x, IsProbabilityMeasure
      (bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x)) := fun x => markedResp_bumpLaw_prob (hwd x)
  have : IsProbabilityMeasure (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))) := by
    unfold boundaryLaw
    infer_instance
  have hq : Measurable fun X : MarkedVar L => X.2.2.2 := by fun_prop
  -- the right side of the bound integrates `ρ` over the boundary law
  have hρmeas := markedResp_weight_meas T fr k
  have hIρ : ∫⁻ X, ENNReal.ofReal (boundaryWeight T fr k X.2.2.2.1 X.2.2.2.2)
        ∂markedPrior L D₁ D₂ Db ε =
      ∫⁻ q, ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)
        ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)) := by
    have hg : Measurable fun X : MarkedVar L =>
        ENNReal.ofReal (boundaryWeight T fr k X.2.2.2.1 X.2.2.2.2) :=
      (hρmeas.comp hq).ennreal_ofReal
    unfold markedPrior
    rw [markedResp_split _ _ _ hg]
    simp only [lintegral_const, measure_univ, mul_one]
    have := lintegral_prod_mul (μ := bumpLaw 1)
      (ν := boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))) (f := fun _ => 1)
      (g := fun q => ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)) aemeasurable_const
      hρmeas.ennreal_ofReal.aemeasurable
    simpa using this
  -- the retained boundary event and the invertibility of the missing block
  set Gset : Set ((LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ)) :=
    {p | IsUnit (boundaryHam T fr p.1 p.2).det ∧
      resOpLe (layerProj fr * (boundaryHam T fr p.1 p.2)⁻¹ * layerProj fr)
        ((L : ℝ) ^ (5 * Db + 2))} with hGdef
  set Sset : Set ((LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ)) :=
    {p | IsUnit (((layerBasis fr).map fun t : ℝ => (t : ℂ))ᵀ * boundaryHam T fr p.1 p.2 *
      (layerBasis fr).map fun t : ℝ => (t : ℂ)).toBlocks₂₂.det} with hSdef
  have hG : MeasurableSet Gset := markedResp_good_meas T fr _
  have hS : MeasurableSet Sset := markedResp_unit_meas T fr
  have hae : ∀ᵐ q ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)), q ∈ Sset :=
    markedResp_ae_unit hh T fr
  -- the fixed-exterior bound at boundary variables on the retained event
  have hfib : ∀ b₀ : ℝ, |b₀| ≤ 1 → ∀ q : (LayerVar → ℝ) × (LayerIdx (80 * L - 12) → ℝ),
      q ∈ Gset → q ∈ Sset →
      ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2) *
          boundaryWeight T fr k q.1 q.2) ≤
        ∫⁻ p, ENNReal.ofReal (‖markedAmp L fr v₀ E T k d a (p.1, p.2, b₀, q)‖ ^ 2)
          ∂(unifLaw ((L : ℝ) ^ (-D₁))).prod
            (Measure.pi fun x => bumpLaw (jitterWidth L ((L : ℝ) ^ (-D₂)) ε x)) := by
    intro b₀ hb q hqG hqS
    obtain ⟨Th, kh, hsym, hpas, hunit, hnorm, hw, hT, hK⟩ :=
      markedResp_bridge fr T hTs hTp k q.1 q.2 _ hqG.1 hqG.2 hqS
    have key := HLf L hLf v₀ E a₀ hcd b₀ d a hb hd ha haε (retCoupling L fr) Th kh
      (retCoupling_spec L hL1 fr).2 hsym hpas hunit hnorm
    rw [hw] at key
    refine key.trans (le_of_eq (lintegral_congr fun p => ?_))
    simp only [markedAmp, markedSource, markedResp, respAmp]
    rw [hT, hK]
  -- the integral over the marked variables
  have hKc0 : 0 ≤ Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2) := by positivity
  have hF := markedResp_meas_amp L fr v₀ E T k d a
  have hIb : MeasurableSet {y : ℝ | |y| ≤ 1} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hlow : ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2)) *
        ∫⁻ q in Gset, ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)
          ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)) ≤
      ∫⁻ X, ENNReal.ofReal (‖markedAmp L fr v₀ E T k d a X‖ ^ 2)
        ∂markedPrior L D₁ D₂ Db ε := by
    unfold markedPrior
    rw [markedResp_split _ _ _ hF]
    calc ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2)) *
          ∫⁻ q in Gset, ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)
            ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))
        = ∫⁻ q, Gset.indicator (fun q => ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) *
              (a / ε ^ 2) * boundaryWeight T fr k q.1 q.2)) q
            ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)) := by
          rw [lintegral_indicator hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun q => (ENNReal.ofReal_mul hKc0).symm
      _ ≤ ∫⁻ q, (Gset ∩ Sset).indicator (fun q => ENNReal.ofReal
            (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2) *
              boundaryWeight T fr k q.1 q.2)) q
            ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with q hq
          by_cases hqG : q ∈ Gset
          · have hqGS : q ∈ Gset ∩ Sset := ⟨hqG, hq⟩
            rw [Set.indicator_of_mem hqG, Set.indicator_of_mem hqGS]
          · rw [Set.indicator_of_notMem hqG]
            exact zero_le
      _ = ∫⁻ z, ({y : ℝ | |y| ≤ 1}.indicator 1 z.1 : ℝ≥0∞) * (Gset ∩ Sset).indicator
            (fun q => ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2) *
              boundaryWeight T fr k q.1 q.2)) z.2
            ∂(bumpLaw 1).prod (boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))) := by
          rw [lintegral_prod_mul (f := {y : ℝ | |y| ≤ 1}.indicator 1)
              (g := (Gset ∩ Sset).indicator (fun q => ENNReal.ofReal
                (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2) *
                  boundaryWeight T fr k q.1 q.2)))
              (measurable_const.indicator hIb).aemeasurable
              (((hρmeas.const_mul _).ennreal_ofReal).indicator (hG.inter hS)).aemeasurable,
            lintegral_indicator_one hIb, markedResp_bumpLaw_one, one_mul]
      _ ≤ _ := by
          refine lintegral_mono fun z => ?_
          by_cases hb : z.1 ∈ {y : ℝ | |y| ≤ 1}
          · by_cases hqq : z.2 ∈ Gset ∩ Sset
            · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hqq, Pi.one_apply, one_mul]
              exact hfib z.1 hb z.2 hqq.1 hqq.2
            · rw [Set.indicator_of_notMem hqq, mul_zero]
              exact zero_le
          · rw [Set.indicator_of_notMem hb, zero_mul]
            exact zero_le
  -- the retained event carries a fixed fraction of the weight
  have hBE := HLb L hLb (80 * L - 12) (by omega) fr T hTs hTp k
  rw [hIρ]
  calc ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) * (a / ε ^ 2)) *
        ∫⁻ q, ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)
          ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))
      ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) *
          (a / ε ^ 2)) * ∫⁻ q, ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)
          ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)) := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_mul hc.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ))) * (a / ε ^ 2) ≤
            (c * Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2)) * (a / ε ^ 2) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = c * (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2)) := by ring
    _ = ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2)) *
        (ENNReal.ofReal c * ∫⁻ q, ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)
          ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db))) := by
        rw [mul_comm (ENNReal.ofReal c), mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp (-((L : ℝ) ^ (1 / 50 : ℝ)) / 2) * (a / ε ^ 2)) *
        ∫⁻ q in Gset, ENNReal.ofReal (boundaryWeight T fr k q.1 q.2)
          ∂boundaryLaw (80 * L - 12) ((L : ℝ) ^ (-Db)) := mul_le_mul_right hBE _
    _ ≤ _ := hlow

end Anderson2D.Boundary
