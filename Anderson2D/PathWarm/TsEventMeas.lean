module

public import Anderson2D.PathWarm.TsEvent

/-!
# The success event of Proposition 15 is measurable

The derivative clauses of the start tests (13.14) [cl:primitive] and of the late primitive tests
of §13.9, the `cfc` clause of (19.5) [ts:width], and the assembly of
`tsGood_measurable` for the success event of Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Differentiability of entries -/

section Diff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- The determinant of a matrix family with differentiable entries is differentiable. -/
theorem tsEventMeas_det_diff {M : X → Matrix (Site l) (Site l) ℂ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x) :
    DifferentiableAt ℝ (fun z => (M z).det) x := by
  simp_rw [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt

/-- The entries of the inverse of a matrix family with differentiable entries are
differentiable at a point where the determinant is nonzero. -/
theorem tsEventMeas_inv_diff {M : X → Matrix (Site l) (Site l) ℂ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x) (hdet : (M x).det ≠ 0)
    (a b : Site l) : DifferentiableAt ℝ (fun z => (M z)⁻¹ a b) x := by
  have e : ∀ z, (M z)⁻¹ a b = ((M z).det)⁻¹ * (M z).adjugate a b := fun z => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [e]
  have h1 : DifferentiableAt ℝ (fun z => ((M z).det)⁻¹) x :=
    (tsEventMeas_det_diff hM).inv hdet
  refine h1.mul ?_
  simp_rw [Matrix.adjugate_apply]
  refine tsEventMeas_det_diff fun i j => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : i = b
  · simp only [h, ite_true]
    exact differentiableAt_const _
  · simp only [h, ite_false]
    exact hM i j

/-- The entries of a product of matrix families with differentiable entries are
differentiable. -/
theorem tsEventMeas_mul_diff {M N : X → Matrix (Site l) (Site l) ℂ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x)
    (hN : ∀ a b, DifferentiableAt ℝ (fun z => N z a b) x) (a b : Site l) :
    DifferentiableAt ℝ (fun z => (M z * N z) a b) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (hM a c).mul (hN c b)

/-- The entries of a power of a matrix family with differentiable entries are
differentiable. -/
theorem tsEventMeas_pow_diff {M : X → Matrix (Site l) (Site l) ℂ}
    (hM : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x) (j : ℕ) (a b : Site l) :
    DifferentiableAt ℝ (fun z => (M z ^ j) a b) x := by
  induction j generalizing a b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> exact differentiableAt_const _
  | succ j ih =>
    simp only [pow_succ]
    exact tsEventMeas_mul_diff ih hM a b

/-- The entries of the field pencil along a field with differentiable entries are
differentiable in the potential. -/
theorem tsEventMeas_pencil_diff {Z₀ : Site l → ℝ} {ν : (Site l → ℝ) → Site l → ℂ} (E β : ℝ)
    (hν : ∀ a, DifferentiableAt ℝ (fun Z => ν Z a) Z₀) (a b : Site l) :
    DifferentiableAt ℝ (fun Z => fieldPencil (respHam Z) E β (ν Z) a b) Z₀ := by
  have hZ : ∀ a, DifferentiableAt ℝ (fun Z : Site l → ℝ => ((Z a : ℝ) : ℂ)) Z₀ := fun a =>
    Complex.ofRealCLM.differentiableAt.comp Z₀ (differentiableAt_pi.1 differentiableAt_id a)
  simp only [fieldPencil, respHam, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : a = b
  · simp only [h, ite_true]
    exact (((differentiableAt_const _).add (hZ b)).sub (differentiableAt_const _)).sub
      ((differentiableAt_const _).mul (hν b))
  · simp only [h, ite_false]
    exact (((differentiableAt_const _).add (differentiableAt_const _)).sub
      (differentiableAt_const _)).sub ((differentiableAt_const _).mul (differentiableAt_const _))

end Diff

/-! ### Differentiability at a node -/

section Node

/-- The local smoothness at a state `p` with the previous root `ν₀`: the continuation is a
positive root at `p`, and the continued field, the resolvent and `𝒦` are differentiable in the
potential at `p`. -/
def TsEventMeas_Node (E γ Y ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) : Prop :=
  IsPositiveRoot (respHam p.1) E (remVar γ p.2) (localRoot E γ ρ p.2 ν₀ p.1) ∧
    (∀ a, DifferentiableAt ℝ (fun Z => localRoot E γ ρ p.2 ν₀ Z a) p.1) ∧
    (∀ a b, DifferentiableAt ℝ (fun Z => (fieldPencil (respHam Z) E (remVar γ p.2)
      (localRoot E γ ρ p.2 ν₀ Z))⁻¹ a b) p.1) ∧
    (∀ a b, DifferentiableAt ℝ (fun Z => ((offConstInv
      (clData E γ Y (Z, p.2) (localRoot E γ ρ p.2 ν₀ Z)).Lap).map fun t : ℝ => (t : ℂ)) a b)
      p.1)

/-- At a state where the continuation succeeds and the tracked quantities are `C³` on a step
ball, the local smoothness holds. -/
theorem tsEventMeas_node_diff {E γ Y ρ r : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hY : 0 < Y) (hr : 0 < r) (hsome : (contStep E γ ρ p ν₀).isSome = true)
    (hcd : ∀ X ∈ comparisonNode_obs (l := l), ∀ a b : Site l,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ X ν₀ q a b)
        {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}) :
    TsEventMeas_Node E γ Y ρ p ν₀ := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp hsome
  have hroot := (contStep_spec hν).1
  have hloc : localRoot E γ ρ p.2 ν₀ p.1 = ν := by
    simp only [localRoot, Prod.mk.eta, hν, Option.getD_some]
  have hslice : ∀ X ∈ comparisonNode_obs (l := l), ∀ a b,
      DifferentiableAt ℝ (fun Z => comparisonNode_fn E γ Y ρ X ν₀ (Z, p.2) a b) p.1 :=
    fun X hX a b => (tsEvent_slice (hcd X hX a b) (by simpa using hr)).differentiableAt
      (by norm_num)
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have h1 : ∀ a, DifferentiableAt ℝ (fun Z => localRoot E γ ρ p.2 ν₀ Z a) p.1 := by
    intro a
    have h := hslice (fun d => diagonal d.ν) (by unfold comparisonNode_obs; simp) a a
    have e : (fun Z => localRoot E γ ρ p.2 ν₀ Z a) = fun Z => (Y : ℂ) *
        comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ (Z, p.2) a a := by
      funext Z
      simp only [comparisonNode_fn, clData, diagonal_apply_eq, localRoot]
      field_simp
    rw [e]
    exact h.const_mul _
  refine ⟨hloc ▸ hroot, h1, fun a b => ?_, fun a b => ?_⟩
  · refine tsEventMeas_inv_diff (tsEventMeas_pencil_diff E _ h1) ?_ a b
    rw [hloc]
    exact isUnit_iff_ne_zero.mp hroot.1
  · exact hslice (fun d => (offConstInv d.Lap).map fun t : ℝ => (t : ℂ))
      (by unfold comparisonNode_obs; simp) a b

/-- The entries of `𝒬` of the data along the continuation are differentiable in the
potential. -/
theorem tsEventMeas_node_Qd {E γ Y ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hY : 0 < Y) (h : TsEventMeas_Node E γ Y ρ p ν₀) (a b : Site l) :
    DifferentiableAt ℝ (fun Z => (clData E γ Y (Z, p.2)
      (localRoot E γ ρ p.2 ν₀ Z)).Qd a b) p.1 := by
  obtain ⟨hroot, h1, h3, -⟩ := h
  have hy : ∀ a, DifferentiableAt ℝ (fun Z => (clData E γ Y (Z, p.2)
      (localRoot E γ ρ p.2 ν₀ Z)).y a) p.1 := fun a => by
    simp only [RespData.y, clData, div_eq_mul_inv]
    exact Complex.imCLM.differentiableAt.comp p.1 ((h1 a).mul_const _)
  have hy0 : ∀ a, (clData E γ Y (p.1, p.2) (localRoot E γ ρ p.2 ν₀ p.1)).y a ≠ 0 := fun a => by
    simp only [RespData.y, clData]
    rw [Complex.div_ofReal_im]
    exact (div_pos (hroot.2.2 a) hY).ne'
  have hG : DifferentiableAt ℝ (fun Z => (clData E γ Y (Z, p.2)
      (localRoot E γ ρ p.2 ν₀ Z)).G a b) p.1 := by
    simp only [clData, Matrix.smul_apply, smul_eq_mul]
    exact (h3 a b).const_mul _
  simp only [RespData.Qd, of_apply, div_eq_mul_inv]
  refine (differentiableAt_const ((Y ^ 2 * remVar γ p.2 : ℝ) : ℂ) |>.fun_mul
    (hG.fun_pow 2)).fun_mul ?_
  exact Complex.ofRealCLM.differentiableAt.comp p.1 ((hy b).fun_mul ((hy a).fun_inv (hy0 a)))

end Node

/-! ### Measurability of the primitives -/

section Prim

omit [NeZero l] in
/-- A draw of a step before node `k` is measurable for the past at `k`. -/
theorem tsEventMeas_draw {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    {j k : ℕ} (hjk : j < k) (y : Site l) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => drawAt ω j y := by
  by_cases h : j < n
  · have he : (fun ω : GridSpace (Site l) n Ωs => drawAt ω j y) = fun ω => ω.2.1 ⟨j, h⟩ y := by
      funext ω
      simp [drawAt, h]
    rw [he]
    have h1 : Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨j, h⟩) := by
      rw [measurable_iff_comap_le]
      exact le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) hjk le_rfl)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact (measurable_pi_apply y).comp h1
  · have he : (fun ω : GridSpace (Site l) n Ωs => drawAt ω j y) = fun _ => 0 := by
      funext ω
      simp [drawAt, h]
    rw [he]
    exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

open scoped Classical in
/-- The derivative of a family of matrix functions of the potential, taken on a measurable set
where all entries are differentiable and `0` elsewhere, is measurable. -/
theorem tsEventMeas_coef_meas {F : Ω → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ}
    {x : Ω → Site l → ℝ} {S : Set Ω} (hx : Measurable x)
    (hF : ∀ z : Ω → Site l → ℝ, Measurable z → ∀ a b, Measurable fun ω => F ω (z ω) a b)
    (hS : MeasurableSet S)
    (hd : ∀ ω ∈ S, ∀ a b, DifferentiableAt ℝ (fun Z => F ω Z a b) (x ω)) (y : Site l) :
    Measurable fun ω => if ω ∈ S then (of fun a b => fderiv ℝ (fun Z => F ω Z a b) (x ω)
      (Pi.single y 1) : Matrix (Site l) (Site l) ℂ) else 0 := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have h := tsEvent_meas_fderiv (f := fun ω Z => F ω Z a b) (x := x) hS (Pi.single y 1)
    (fun t => hF _ (hx.add measurable_const) a b) (fun ω hω => hd ω hω a b)
  convert h using 1
  funext ω
  by_cases hω : ω ∈ S <;> simp [hω]

end Prim

/-- The martingale primitive with the regularized derivative of matrix functions of the potential
along the grid path, with the good set a measurable set where all entries are differentiable, is
measurable for the past at `n`. -/
theorem tsEventMeas_prim_meas {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) (k₁ k₂ : ℕ) (hk : k₂ ≤ n)
    (F : GridSpace (Site l) n Ωs → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (G : ℕ → Set (GridSpace (Site l) n Ωs))
    (hG : ∀ i, i < k₂ → MeasurableSet[gridPast n] (G i))
    (hF : ∀ i, i < k₂ → ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast n] z →
      ∀ a b, Measurable[gridPast n] fun ω => F ω i (z ω) a b)
    (hd : ∀ i, i < k₂ → ∀ ω ∈ G i, ∀ a b,
      DifferentiableAt ℝ (fun Z => F ω i Z a b) (gridX g γ i ω)) :
    Measurable[gridPast n] fun ω : GridSpace (Site l) n Ωs =>
      regPrimitive g γ (fun i => ω ∈ G i) (F ω) ω k₁ k₂ := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [regPrimitive, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun i hi => measurable_const.mul
    (Finset.measurable_sum _ fun y _ => ?_)
  have hi' : i < k₂ := (Finset.mem_Ico.mp hi).2
  refine (Complex.measurable_ofReal.comp (tsEventMeas_draw (lt_of_lt_of_le hi' hk) y)).mul ?_
  exact (tsEventMeas_coef_meas (tsEvent_gridX_measurable g γ (hi'.le.trans hk)) (hF i hi')
    (hG i hi') (hd i hi') y).eval_matrix

/-! ### Measurability of the node data along a measurable potential -/

section State

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state at node `i` with a measurable potential, together with the root at node `i`, is
measurable for the past at `n ≥ i`. -/
theorem tsEventMeas_state_meas (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n)
    {z : GridSpace (Site l) n Ωs → Site l → ℝ} (hz : Measurable[gridPast n] z) :
    Measurable[gridPast n] fun ω => (((z ω, gridTime g i),
      (rootPath E γ ρ m g ω i).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) := by
  obtain ⟨-, hν, -⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E γ ρ m g i
  exact (hz.prodMk measurable_const).prodMk (hν.mono (gridPast_mono hi) le_rfl)

/-- The continuation from the root at node `i` at a measurable potential is measurable for the
past at `n ≥ i`. -/
theorem tsEventMeas_loc_meas (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n)
    {z : GridSpace (Site l) n Ωs → Site l → ℝ} (hz : Measurable[gridPast n] z) :
    Measurable[gridPast n] fun ω => localRoot E γ ρ (gridTime g i)
      ((rootPath E γ ρ m g ω i).getD 0) (z ω) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  have hq := tsEventMeas_state_meas E γ ρ m g hi hz
  have h := (contStep_measurable E γ ρ).2.comp hq
  exact h

/-- A tracked quantity of the data along the continuation at a measurable potential is
measurable. -/
theorem tsEventMeas_obs_meas (E γ Y ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n)
    {z : GridSpace (Site l) n Ωs → Site l → ℝ} (hz : Measurable[gridPast n] z)
    {X : RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ comparisonNode_obs (l := l)) :
    Measurable[gridPast n] fun ω => X (clData E γ Y (z ω, gridTime g i)
      (localRoot E γ ρ (gridTime g i) ((rootPath E γ ρ m g ω i).getD 0) (z ω))) :=
  (tsEvent_fn_measurable E γ Y ρ hX).comp (tsEventMeas_state_meas E γ ρ m g hi hz)

/-- The data along the continuation at a measurable potential is a measurable family. -/
theorem tsEventMeas_dat_ok (E γ Y ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n)
    {z : GridSpace (Site l) n Ωs → Site l → ℝ} (hz : Measurable[gridPast n] z) :
    @TsEvent_DatOK l _ (GridSpace (Site l) n Ωs) (gridPast n) (fun ω => clData E γ Y
      (z ω, gridTime g i) (localRoot E γ ρ (gridTime g i) ((rootPath E γ ρ m g ω i).getD 0)
        (z ω))) (1 / (γ * Y)) (Y ^ 2 * remVar γ (gridTime g i)) :=
  @tsEvent_clDat_ok l _ (GridSpace (Site l) n Ωs) (gridPast n) E γ Y (gridTime g i) _ _ hz
    (tsEventMeas_loc_meas E γ ρ m g hi hz)

/-- The matrix `U_r 𝒦 U_r` of the data along the continuation at a measurable potential is
measurable. -/
theorem tsEventMeas_K_meas (E γ Y ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n)
    {z : GridSpace (Site l) n Ωs → Site l → ℝ} (hz : Measurable[gridPast n] z)
    (U : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    Measurable[gridPast n] fun ω => (U * ((offConstInv (clData E γ Y (z ω, gridTime g i)
      (localRoot E γ ρ (gridTime g i) ((rootPath E γ ρ m g ω i).getD 0) (z ω))).Lap).map
        fun t : ℝ => (t : ℂ)) * U) a b := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  have hK := tsEventMeas_obs_meas E γ Y ρ m g hi hz
    (X := fun d => (offConstInv d.Lap).map fun t : ℝ => (t : ℂ))
    (by unfold comparisonNode_obs; simp)
  exact (tsEvent_mul_meas (tsEvent_mul_meas measurable_const hK) measurable_const).eval_matrix

/-- The matrix `diag(𝒬^j 1)` of the data along the continuation at a measurable potential is
measurable. -/
theorem tsEventMeas_Qpow_meas (E γ Y ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n)
    {z : GridSpace (Site l) n Ωs → Site l → ℝ} (hz : Measurable[gridPast n] z) (j : ℕ)
    (a b : Site l) :
    Measurable[gridPast n] fun ω => (diagonal ((clData E γ Y (z ω, gridTime g i)
      (localRoot E γ ρ (gridTime g i) ((rootPath E γ ρ m g ω i).getD 0) (z ω))).Qd ^ j *ᵥ
        fun _ => (1 : ℂ)) : Matrix (Site l) (Site l) ℂ) a b := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  have hQ := tsEvent_Qd (tsEventMeas_dat_ok E γ Y ρ m g hi hz)
  have hpow : ∀ j : ℕ, Measurable fun ω => (clData E γ Y (z ω, gridTime g i)
      (localRoot E γ ρ (gridTime g i) ((rootPath E γ ρ m g ω i).getD 0) (z ω))).Qd ^ j := by
    intro j
    induction j with
    | zero => simp only [pow_zero]; exact measurable_const
    | succ j ih => simp only [pow_succ]; exact tsEvent_mul_meas ih hQ
  exact (tsEvent_diag_meas (tsEvent_mulVec_meas (hpow j) measurable_const)).eval_matrix

end State

/-! ### The start tests and the late primitive tests -/

section Tests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A countable family of conditions, each measurable on a measurable set, is measurable
there. -/
theorem tsEventMeas_forall_meas {Ω ι : Type*} [MeasurableSpace Ω] {R : Set ι} (hR : R.Countable)
    {A : Set Ω} (hA : MeasurableSet A) {Q : ι → Set Ω}
    (hQ : ∀ i ∈ R, MeasurableSet (A ∩ Q i)) : MeasurableSet (A ∩ {ω | ∀ i ∈ R, ω ∈ Q i}) := by
  have e : A ∩ {ω | ∀ i ∈ R, ω ∈ Q i} = A ∩ ⋂ i ∈ R, (Aᶜ ∪ (A ∩ Q i)) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨hω, h⟩
      exact ⟨hω, fun i hi => Or.inr ⟨hω, h i hi⟩⟩
    · rintro ⟨hω, h⟩
      refine ⟨hω, fun i hi => ?_⟩
      rcases h i hi with h | h
      · exact absurd hω h
      · exact h.2
  rw [e]
  exact hA.inter (MeasurableSet.biInter hR fun i hi => hA.compl.union (hQ i hi))

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The martingale primitive with the regularized derivative depends on the good set only
through the nodes of the window. -/
theorem tsEventMeas_reg_congr (g : GridNodes n) (γ : ℝ) {P Q : ℕ → Prop}
    (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs)
    (k₁ k₂ : ℕ) (h : ∀ i ∈ Finset.Ico k₁ k₂, P i ↔ Q i) :
    regPrimitive g γ P F ω k₁ k₂ = regPrimitive g γ Q F ω k₁ k₂ := by
  classical
  unfold regPrimitive
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hP : P i
  · have hQ := (h i hi).1 hP
    simp only [hP, hQ, ite_true]
  · have hQ : ¬ Q i := fun hq => hP ((h i hi).2 hq)
    simp only [hP, hQ, ite_false]

/-- The primitive with the regularized derivative on a good set that is measurable on a
measurable set where the entries are differentiable has a measurable norm bound there. -/
theorem tsEventMeas_reg_set (g : GridNodes n) (γ t : ℝ) (k₁ k₂ : ℕ) (hk : k₂ ≤ n)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (good : GridSpace (Site l) n Ωs → ℕ → Prop)
    (F : GridSpace (Site l) n Ωs → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (hG : ∀ i, i < k₂ → MeasurableSet[gridPast n] (A ∩ {ω | good ω i}))
    (hF : ∀ i, i < k₂ → ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast n] z →
      ∀ a b, Measurable[gridPast n] fun ω => F ω i (z ω) a b)
    (hd : ∀ i, i < k₂ → ∀ ω ∈ A, good ω i → ∀ a b,
      DifferentiableAt ℝ (fun Z => F ω i Z a b) (gridX g γ i ω)) :
    MeasurableSet[gridPast n] (A ∩ {ω | opNorm (regPrimitive g γ (good ω) (F ω) ω k₁ k₂) ≤ t}) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  have hm := tsEventMeas_prim_meas g γ k₁ k₂ hk F (fun i => A ∩ {ω | good ω i}) hG hF
    (fun i hi ω hω a b => hd i hi ω hω.1 hω.2 a b)
  have e : A ∩ {ω | opNorm (regPrimitive g γ (good ω) (F ω) ω k₁ k₂) ≤ t} =
      A ∩ {ω | opNorm (regPrimitive g γ (fun i => ω ∈ A ∩ {ω | good ω i}) (F ω) ω k₁ k₂) ≤ t} := by
    ext ω
    refine ⟨fun ⟨hω, h⟩ => ⟨hω, ?_⟩, fun ⟨hω, h⟩ => ⟨hω, ?_⟩⟩
    · have hc := tsEventMeas_reg_congr g γ (F ω) ω k₁ k₂ (P := good ω)
        (Q := fun i => ω ∈ A ∩ {ω | good ω i}) (fun i _ => ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩)
      change opNorm (regPrimitive g γ (fun i => ω ∈ A ∩ {ω | good ω i}) (F ω) ω k₁ k₂) ≤ t
      rw [← hc]
      exact h
    · have hc := tsEventMeas_reg_congr g γ (F ω) ω k₁ k₂ (P := good ω)
        (Q := fun i => ω ∈ A ∩ {ω | good ω i}) (fun i _ => ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩)
      change opNorm (regPrimitive g γ (good ω) (F ω) ω k₁ k₂) ≤ t
      rw [hc]
      exact h
  rw [e]
  exact hA.inter (measurableSet_le (tsEvent_opNorm_meas.comp hm) measurable_const)

/-- The data at the potential `Z` along the continuation from the root at node `i`. -/
def tsEventMeas_dZ (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (Z : Site l → ℝ) : RespData l :=
  clData E (1 / 𝔪) m.im (Z, gridTime g i)
    (localRoot E (1 / 𝔪) ρ (gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z)

/-- The good node `i` of the start tests: the root continues and `‖Q‖ < 1`. -/
def tsEventMeas_good (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : Prop :=
  (rootPath E (1 / 𝔪) ρ m g ω i).isSome = true ∧
    opNorm (analyticQ (tsDk E 𝔪 ρ m g ω i).G (tsDk E 𝔪 ρ m g ω i).β) < 1

/-- The normalization `U_r^{−1/2}` of (13.14) [cl:primitive] on `ℂ`. -/
def tsEventMeas_Uh (E 𝔪 : ℝ) (m : ℂ) (r : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (cfc (fun t : ℝ => (Real.sqrt t)⁻¹)
    (refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), (0 : ℝ)) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), (0 : ℝ)) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), (0 : ℝ)) (fun _ => m)).m) r)).map
    Complex.ofReal

/-- On the set `A` every node `i ≤ n` continues and has the local smoothness. -/
def TsEventMeas_OnNodes (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (A : Set (GridSpace (Site l) n Ωs)) : Prop :=
  ∀ ω ∈ A, ∀ i ≤ n, (rootPath E (1 / 𝔪) ρ m g ω i).isSome = true ∧
    TsEventMeas_Node E (1 / 𝔪) m.im ρ (gridX g (1 / 𝔪) i ω, gridTime g i)
      ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)

/-- The good nodes of the start tests form an event of the past at the node. -/
theorem tsEventMeas_good_meas (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n) :
    MeasurableSet[gridPast n] {ω : GridSpace (Site l) n Ωs | tsEventMeas_good E 𝔪 ρ m g ω i} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  obtain ⟨-, -, hS⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g i
  have hdk := tsEvent_dk_ok (l := l) (Ωs := Ωs) E 𝔪 ρ m g hi
  exact (gridPast_mono hi _ hS).inter (measurableSet_lt
    (tsEvent_opNorm_meas.comp (tsEvent_Q hdk)) measurable_const)

/-- The first start test at one window: the norm bound of the primitive of `U𝒦U` is Borel on
a set where the nodes continue with local smoothness. -/
theorem tsEventMeas_start1 (E 𝔪 ρ t : ℝ) (m : ℂ) (g : GridNodes n)
    (U : Matrix (Site l) (Site l) ℂ) (k₁ k₂ : ℕ) (hk : k₂ ≤ n)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A) :
    MeasurableSet[gridPast n] (A ∩ {ω | opNorm (regPrimitive g (1 / 𝔪)
      (tsEventMeas_good E 𝔪 ρ m g ω) (fun i Z => U *
        (offConstInv (tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Lap).map Complex.ofReal * U)
      ω k₁ k₂) ≤ t}) := by
  refine tsEventMeas_reg_set g (1 / 𝔪) t k₁ k₂ hk hA (tsEventMeas_good E 𝔪 ρ m g)
    (fun ω i Z => U * (offConstInv (tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Lap).map Complex.ofReal * U)
    (fun i hi => hA.inter (tsEventMeas_good_meas E 𝔪 ρ m g (hi.le.trans hk)))
    (fun i hi z hz a b => tsEventMeas_K_meas E (1 / 𝔪) m.im ρ m g (hi.le.trans hk) hz U a b)
    (fun i hi ω hω _ a b => ?_)
  obtain ⟨-, hN⟩ := hnode ω hω i (hi.le.trans hk)
  exact tsEventMeas_mul_diff (M := fun Z => U * (offConstInv
      (tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Lap).map Complex.ofReal) (N := fun _ => U)
    (tsEventMeas_mul_diff (fun _ _ => differentiableAt_const _) hN.2.2.2) (fun _ _ =>
      differentiableAt_const _) a b

/-- The second start test at one window: the norm bound of the primitive of `diag(𝒬^j 1)` is
Borel on a set where the nodes continue with local smoothness. -/
theorem tsEventMeas_start2 (E 𝔪 ρ t : ℝ) (m : ℂ) (hY : 0 < m.im) (g : GridNodes n) (j k₁ k₂ : ℕ)
    (hk : k₂ ≤ n) {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A) :
    MeasurableSet[gridPast n] (A ∩ {ω | opNorm (regPrimitive g (1 / 𝔪)
      (tsEventMeas_good E 𝔪 ρ m g ω) (fun i Z =>
        diagonal ((tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Qd ^ j *ᵥ fun _ => (1 : ℂ)))
      ω k₁ k₂) ≤ t}) := by
  refine tsEventMeas_reg_set g (1 / 𝔪) t k₁ k₂ hk hA (tsEventMeas_good E 𝔪 ρ m g)
    (fun ω i Z => diagonal ((tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Qd ^ j *ᵥ fun _ => (1 : ℂ)))
    (fun i hi => hA.inter (tsEventMeas_good_meas E 𝔪 ρ m g (hi.le.trans hk)))
    (fun i hi z hz a b => tsEventMeas_Qpow_meas E (1 / 𝔪) m.im ρ m g (hi.le.trans hk) hz j a b)
    (fun i hi ω hω _ a b => ?_)
  obtain ⟨-, hN⟩ := hnode ω hω i (hi.le.trans hk)
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq, Matrix.mulVec, dotProduct, mul_one]
    exact DifferentiableAt.fun_sum fun c _ => tsEventMeas_pow_diff
      (M := fun Z => (tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Qd)
      (fun a b => tsEventMeas_node_Qd hY hN a b) j a c
  · simp only [diagonal_apply_ne _ hab]
    exact differentiableAt_const _

/-- The start tests of (13.14) [cl:primitive] and (14.6) [wa:triangular] form an event of the past
at the last node on a set where the nodes continue with local smoothness. -/
theorem tsEventMeas_start_meas (E 𝔪 𝔟 ρ : ℝ) (jmax : ℕ) (m : ℂ) (hY : 0 < m.im)
    (g : GridNodes n) {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A) :
    MeasurableSet[gridPast n] (A ∩ startTests E 𝔪 𝔟 ρ jmax m g) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  let R₁ : Set (ℝ × ℕ × ℕ) := {p | (p.1 = dExp * Real.log 𝔟 ∨ (∃ q : ℤ, p.1 = q) ∧
    dExp * Real.log 𝔟 / 2 ≤ p.1 ∧ p.1 ≤ dExp * Real.log 𝔟) ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ n ∧
    dExp * Real.log 𝔟 / 2 ≤ gridTime g p.2.1 ∧ p.1 - 1 ≤ gridTime g p.2.1 ∧
    gridTime g p.2.2 ≤ p.1}
  let Q₁ : ℝ × ℕ × ℕ → Set (GridSpace (Site l) n Ωs) := fun p => {ω | opNorm (regPrimitive g
    (1 / 𝔪) (tsEventMeas_good E 𝔪 ρ m g ω) (fun i Z => tsEventMeas_Uh E 𝔪 m p.1 *
      (offConstInv (tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Lap).map Complex.ofReal *
        tsEventMeas_Uh E 𝔪 m p.1) ω p.2.1 p.2.2) ≤ 𝔟 ^ (-(dExp / 100))}
  let R₂ : Set (ℕ × ℕ × ℕ) := {q | 1 ≤ q.1 ∧ q.1 < jmax ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ n ∧
    dExp * Real.log 𝔟 / 2 ≤ gridTime g q.2.1}
  let Q₂ : ℕ × ℕ × ℕ → Set (GridSpace (Site l) n Ωs) := fun q => {ω | opNorm (regPrimitive g
    (1 / 𝔪) (tsEventMeas_good E 𝔪 ρ m g ω) (fun i Z =>
      diagonal ((tsEventMeas_dZ E 𝔪 ρ m g ω i Z).Qd ^ q.1 *ᵥ fun _ => (1 : ℂ)))
      ω q.2.1 q.2.2) ≤ 𝔟 ^ (-(dExp / 100))}
  have hR₁ : R₁.Countable := by
    refine (((Set.countable_range (Int.cast : ℤ → ℝ)).insert (dExp * Real.log 𝔟)).prod
      (Set.countable_univ (α := ℕ × ℕ))).mono ?_
    rintro ⟨r, k₁, k₂⟩ ⟨hr, -⟩
    refine ⟨?_, Set.mem_univ _⟩
    rcases hr with hr | ⟨⟨q, hq⟩, -⟩
    · exact Set.mem_insert_iff.mpr (Or.inl hr)
    · exact Set.mem_insert_of_mem _ ⟨q, hq.symm⟩
  have hR₂ : R₂.Countable := Set.to_countable _
  have h1 := tsEventMeas_forall_meas hR₁ hA (Q := Q₁) fun p hp =>
    tsEventMeas_start1 E 𝔪 ρ _ m g _ p.2.1 p.2.2 hp.2.2.1 hA hnode
  have h2 := tsEventMeas_forall_meas hR₂ hA (Q := Q₂) fun q hq =>
    tsEventMeas_start2 E 𝔪 ρ _ m hY g q.1 q.2.1 q.2.2 hq.2.2.2.1 hA hnode
  have e : A ∩ startTests E 𝔪 𝔟 ρ jmax m g =
      (A ∩ {ω | ∀ p ∈ R₁, ω ∈ Q₁ p}) ∩ (A ∩ {ω | ∀ q ∈ R₂, ω ∈ Q₂ q}) := by
    ext ω
    simp only [startTests, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hω, hr, hj⟩
      exact ⟨⟨hω, fun p hp => hr p.1 hp.1 p.2.1 p.2.2 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
        hp.2.2.2.2.2⟩, ⟨hω, fun q hq => hj q.1 hq.1 hq.2.1 q.2.1 q.2.2 hq.2.2.1 hq.2.2.2.1
        hq.2.2.2.2⟩⟩
    · rintro ⟨⟨hω, hr⟩, -, hj⟩
      exact ⟨hω, fun r hr' k₁ k₂ h1 h2 h3 h4 h5 => hr (r, k₁, k₂) ⟨hr', h1, h2, h3, h4, h5⟩,
        fun j hj1 hj2 k₁ k₂ h1 h2 h3 => hj (j, k₁, k₂) ⟨hj1, hj2, h1, h2, h3⟩⟩
  rw [e]
  exact h1.inter h2

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The primitive without a good set is the primitive with the regularized derivative on every
node. -/
theorem tsEventMeas_grid_eq (g : GridNodes n) (γ : ℝ)
    (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs)
    (k₁ k₂ : ℕ) :
    gridPrimitive g γ F ω k₁ k₂ = regPrimitive g γ (fun _ => True) F ω k₁ k₂ := by
  simp [gridPrimitive, regPrimitive]

/-- The pencil along the continuation at a measurable potential is measurable. -/
theorem tsEventMeas_pencil_meas (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) {i : ℕ} (hi : i ≤ n)
    {z : GridSpace (Site l) n Ωs → Site l → ℝ} (hz : Measurable[gridPast n] z) :
    Measurable[gridPast n] fun ω => (fieldPencil (respHam (z ω)) E (remVar γ (gridTime g i))
      (localRoot E γ ρ (gridTime g i) ((rootPath E γ ρ m g ω i).getD 0) (z ω)))⁻¹ := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
  have hPc : Continuous fun q : (Site l → ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1) E (remVar γ (gridTime g i)) q.2 := by
    simp only [fieldPencil, respHam]
    fun_prop
  have hq := hz.prodMk (tsEventMeas_loc_meas E γ ρ m g hi hz)
  have h := hPc.measurable.comp hq
  exact tsEvent_meas_inv h

/-- The first late primitive test (the field) at one window. -/
theorem tsEventMeas_late1 (E 𝔪 ρ t : ℝ) (m : ℂ) (g : GridNodes n) (k₁ k₂ : ℕ) (hk : k₂ ≤ n)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A) :
    MeasurableSet[gridPast n] (A ∩ {ω | opNorm (gridPrimitive g (1 / 𝔪) (fun i Z =>
      diagonal fun a => localRoot E (1 / 𝔪) ρ (gridTime g i)
        ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z a /
          (((rootPath E (1 / 𝔪) ρ m g ω i).getD 0 a).im : ℂ)) ω k₁ k₂) ≤ t}) := by
  simp only [tsEventMeas_grid_eq]
  refine tsEventMeas_reg_set g (1 / 𝔪) t k₁ k₂ hk hA (fun _ _ => True) (fun ω i Z =>
      diagonal fun a => localRoot E (1 / 𝔪) ρ (gridTime g i)
        ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z a /
          (((rootPath E (1 / 𝔪) ρ m g ω i).getD 0 a).im : ℂ))
    (fun i hi => by simpa using hA) (fun i hi z hz a b => ?_) (fun i hi ω hω _ a b => ?_)
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
    obtain ⟨-, hν, -⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g i
    have hν' := hν.mono (gridPast_mono (hi.le.trans hk)) le_rfl
    have hloc := tsEventMeas_loc_meas E (1 / 𝔪) ρ m g (hi.le.trans hk) hz
    simp only [Matrix.diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ite_true]
      exact ((measurable_pi_apply b).comp hloc).div (Complex.measurable_ofReal.comp
        (Complex.measurable_im.comp ((measurable_pi_apply b).comp hν')))
    · simp only [hab, ite_false]
      exact measurable_const
  · obtain ⟨-, hN⟩ := hnode ω hω i (hi.le.trans hk)
    simp only [Matrix.diagonal_apply]
    by_cases hab : a = b
    · simp only [hab, ite_true, div_eq_mul_inv]
      exact (hN.2.1 b).mul_const _
    · simp only [hab, ite_false]
      exact differentiableAt_const _

/-- The second late primitive test (`Q`) at one window. -/
theorem tsEventMeas_late2 (E 𝔪 ρ t : ℝ) (m : ℂ) (g : GridNodes n) (k₁ k₂ : ℕ) (hk : k₂ ≤ n)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A) :
    MeasurableSet[gridPast n] (A ∩ {ω | opNorm (gridPrimitive g (1 / 𝔪) (fun i Z =>
      analyticQ (fieldPencil (respHam Z) E (remVar (1 / 𝔪) (gridTime g i))
        (localRoot E (1 / 𝔪) ρ (gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹
        (remVar (1 / 𝔪) (gridTime g i))) ω k₁ k₂) ≤ t}) := by
  simp only [tsEventMeas_grid_eq]
  refine tsEventMeas_reg_set g (1 / 𝔪) t k₁ k₂ hk hA (fun _ _ => True) (fun ω i Z =>
      analyticQ (fieldPencil (respHam Z) E (remVar (1 / 𝔪) (gridTime g i))
        (localRoot E (1 / 𝔪) ρ (gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹
        (remVar (1 / 𝔪) (gridTime g i)))
    (fun i hi => by simpa using hA) (fun i hi z hz a b => ?_) (fun i hi ω hω _ a b => ?_)
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
    have hG := tsEventMeas_pencil_meas E (1 / 𝔪) ρ m g (hi.le.trans hk) hz
    simp only [analyticQ, of_apply]
    exact measurable_const.mul (hG.eval_matrix.pow_const 2)
  · obtain ⟨-, hN⟩ := hnode ω hω i (hi.le.trans hk)
    simp only [analyticQ, of_apply]
    exact (differentiableAt_const _).fun_mul ((hN.2.2.1 a b).fun_pow 2)

/-- The third late primitive test (`‖G‖²`) at one window. -/
theorem tsEventMeas_late3 (E 𝔪 ρ t : ℝ) (m : ℂ) (g : GridNodes n) (k₁ k₂ : ℕ) (hk : k₂ ≤ n)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A) :
    MeasurableSet[gridPast n] (A ∩ {ω | opNorm (gridPrimitive g (1 / 𝔪) (fun i Z =>
      of fun a b => ((remVar (1 / 𝔪) (gridTime g i) * ‖(fieldPencil (respHam Z) E
        (remVar (1 / 𝔪) (gridTime g i)) (localRoot E (1 / 𝔪) ρ (gridTime g i)
          ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) ω k₁ k₂) ≤ t}) := by
  simp only [tsEventMeas_grid_eq]
  refine tsEventMeas_reg_set g (1 / 𝔪) t k₁ k₂ hk hA (fun _ _ => True) (fun ω i Z =>
      of fun a b => ((remVar (1 / 𝔪) (gridTime g i) * ‖(fieldPencil (respHam Z) E
        (remVar (1 / 𝔪) (gridTime g i)) (localRoot E (1 / 𝔪) ρ (gridTime g i)
          ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ))
    (fun i hi => by simpa using hA) (fun i hi z hz a b => ?_) (fun i hi ω hω _ a b => ?_)
  · let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast n
    have hG := tsEventMeas_pencil_meas E (1 / 𝔪) ρ m g (hi.le.trans hk) hz
    simp only [of_apply]
    exact Complex.measurable_ofReal.comp (measurable_const.mul
      (hG.eval_matrix.norm.pow_const 2))
  · obtain ⟨-, hN⟩ := hnode ω hω i (hi.le.trans hk)
    simp only [of_apply]
    exact Complex.ofRealCLM.differentiableAt.comp _ ((differentiableAt_const _).fun_mul
      (DifferentiableAt.norm_sq ℝ (hN.2.2.1 a b)))

/-- The late primitive tests of §13.9 at one window form an event of the past at the last node
on a set where the nodes continue with local smoothness. -/
theorem tsEventMeas_late_meas (E 𝔪 ρ t : ℝ) (m : ℂ) (g : GridNodes n) (k₁ k₂ : ℕ) (hk : k₂ ≤ n)
    {A : Set (GridSpace (Site l) n Ωs)} (hA : MeasurableSet[gridPast n] A)
    (hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A) :
    MeasurableSet[gridPast n] (A ∩ {ω | LatePrimTests E (1 / 𝔪) ρ t m g ω k₁ k₂}) := by
  have e : A ∩ {ω | LatePrimTests E (1 / 𝔪) ρ t m g ω k₁ k₂} =
      (A ∩ {ω | opNorm (gridPrimitive g (1 / 𝔪) (fun i Z =>
        diagonal fun a => localRoot E (1 / 𝔪) ρ (gridTime g i)
          ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z a /
            (((rootPath E (1 / 𝔪) ρ m g ω i).getD 0 a).im : ℂ)) ω k₁ k₂) ≤ t}) ∩
      (A ∩ {ω | opNorm (gridPrimitive g (1 / 𝔪) (fun i Z =>
        analyticQ (fieldPencil (respHam Z) E (remVar (1 / 𝔪) (gridTime g i))
          (localRoot E (1 / 𝔪) ρ (gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹
          (remVar (1 / 𝔪) (gridTime g i))) ω k₁ k₂) ≤ t}) ∩
      (A ∩ {ω | opNorm (gridPrimitive g (1 / 𝔪) (fun i Z =>
        of fun a b => ((remVar (1 / 𝔪) (gridTime g i) * ‖(fieldPencil (respHam Z) E
          (remVar (1 / 𝔪) (gridTime g i)) (localRoot E (1 / 𝔪) ρ (gridTime g i)
            ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) ω k₁ k₂) ≤ t}) := by
    ext ω
    simp only [LatePrimTests, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [e]
  exact ((tsEventMeas_late1 E 𝔪 ρ t m g k₁ k₂ hk hA hnode).inter
    (tsEventMeas_late2 E 𝔪 ρ t m g k₁ k₂ hk hA hnode)).inter
    (tsEventMeas_late3 E 𝔪 ρ t m g k₁ k₂ hk hA hnode)

end Tests

/-! ### The functional calculus clause of (19.5) [ts:width] -/

section Cfc

open Filter Topology Polynomial

/-- A continuous function on `ℝ` is the pointwise limit of polynomials. -/
theorem tsEventMeas_poly_approx {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ p : ℕ → ℝ[X], ∀ t : ℝ, Tendsto (fun k => (p k).eval t) atTop (𝓝 (g t)) := by
  choose p hp using fun k : ℕ => exists_polynomial_near_of_continuousOn
    (-((k : ℝ) + 1)) ((k : ℝ) + 1) g hg.continuousOn (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨p, fun t => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with k hk
  have hk' : |t| ≤ (k : ℝ) + 1 := by
    have h1 := Nat.le_ceil |t|
    have h2 : (⌈|t|⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hmem : t ∈ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := ⟨by linarith [abs_le.1 hk'],
    (abs_le.1 hk').2⟩
  rw [Real.dist_eq]
  exact (hp k t hmem).le

/-- The continuous functional calculus of a continuous function on complex matrices is Borel. -/
theorem tsEventMeas_cfc_meas {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable fun V : Matrix (Site l) (Site l) ℂ => cfc g V := by
  obtain ⟨p, hp⟩ := tsEventMeas_poly_approx hg
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Site l → Site l → ℂ))
  have hH : MeasurableSet {V : Matrix (Site l) (Site l) ℂ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine measurable_of_tendsto_metrizable (f := fun k V => cfc (fun t => (p k).eval t) V)
    (fun k => ?_) (tendsto_pi_nhds.2 fun V => ?_)
  · have h : (fun V : Matrix (Site l) (Site l) ℂ => cfc (fun t => (p k).eval t) V) =
        fun V => if V.IsHermitian then aeval V (p k) else 0 := by
      funext V
      split_ifs with hV
      · exact cfc_polynomial (p k) V hV
      · exact cfc_apply_of_not_predicate V hV
    rw [h]
    exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const
  · by_cases hV : V.IsHermitian
    · set U : Matrix (Site l) (Site l) ℂ := (hV.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
        with hU
      have e : ∀ f : ℝ → ℝ, cfc f V = U * diagonal (fun i => ((f (hV.eigenvalues i) : ℝ) : ℂ)) *
          star U := fun f => by
        rw [hV.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
        rfl
      simp only [e]
      have hc : Continuous fun D : Site l → ℝ => U * diagonal (fun i => ((D i : ℝ) : ℂ)) *
          star U :=
        (continuous_const.matrix_mul (continuous_id.matrix_diagonal.comp
          (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)))).matrix_mul
          continuous_const
      exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hp _)
    · have h0 : ∀ f : ℝ → ℝ, cfc f V = 0 := fun f => cfc_apply_of_not_predicate V hV
      simp only [h0]
      exact tendsto_const_nhds

variable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The last clause of (19.5) [ts:width] is Borel. -/
theorem tsEventMeas_width5_meas (h : TsEvent_DatOK d m₀ β₀) (Ca : ℝ) :
    MeasurableSet {ω | ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) ((d ω).Cᴴ * (d ω).C) x x).re ≤
      Ca * (d ω).m * (d ω).mass x} := by
  have hC : Measurable fun ω => (d ω).C := Measurable.of_eval_matrix _ (tsEvent_C h)
  have hcfc := tsEventMeas_cfc_meas (l := l) (Real.continuous_rpow_const (q := 0.51)
    (by norm_num))
  have hCC : Measurable fun ω => (d ω).Cᴴ * (d ω).C :=
    tsEvent_mul_meas ((continuous_id.matrix_conjTranspose).measurable.comp hC) hC
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => measurableSet_le
    (Complex.measurable_re.comp ((hcfc.comp hCC).eval_matrix)) ?_
  simp only [h.m]
  exact measurable_const.mul (tsEvent_mass h x)

end Cfc

/-! ### The success event -/

section Good

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The continued root at a node where it succeeds is a positive root of (4.2). -/
theorem tsEventMeas_root (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) (h : (rootPath E γ ρ m g ω k).isSome = true) :
    IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k))
      ((rootPath E γ ρ m g ω k).getD 0) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.mp h
  rw [hν, Option.getD_some]
  exact typicalImproveSteps_rootPath_root E γ ρ m g ω k hν

end Good

/-- The success event of Proposition 15 [ts:clean] is measurable for the past at the last node,
for a finite family `𝓕`, on the window (19.1) [ts:range] with the free estimates. -/
theorem tsGood_measurable (κ c C CL Ab aρ : ℝ) :
    0 < κ ∧ κ < 4 → 0 < c → 0 < C → 7 ≤ CL → 1 ≤ Ab → 19 ≤ aρ → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 →
    ∀ (Ca ϑ aS bS Csp : ℝ) (jmax : ℕ) (Fam : Set (Site L → ℝ)), Fam.Finite →
    MeasurableSet[gridPast n] (TsGood (l := L) (Ωs := Ωs) E 𝔪 𝔟 (((L : ℝ) ^ 2) ^ (-aρ)) Ca ϑ
      aS bS Csp jmax m g Fam) := by
  intro hκ hc hC hCL hAb haρ
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁2, hcaps⟩ := tsEvent_node_caps c C CL aρ hc hC hCL haρ
  refine ⟨𝔪₁, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hAb' L _ hev hL1 hL2 E hwin m hFR hFree n Ωs _ g hT Ca ϑ aS bS Csp jmax Fam
    hFam
  classical
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast n
  have h𝔪2 : 2 ≤ 𝔪 := h𝔪₁2.trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := one_div_pos.mpr h𝔪0
  have hE : |E| ≤ 4 := hwin.2.trans (by linarith [hκ.1])
  have hY : 0 < m.im := by
    have h := hFR.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
      zero_mul] at h
    have h' : 0 < (1 / 𝔪) * m.im := by simpa using h
    exact (mul_pos_iff_of_pos_left hγ).mp h'
  -- the time cap `s_n = d log 𝔟 ≤ log 𝔪`
  have hlog : g.time (Fin.last n) ≤ Real.log 𝔪 := by
    rw [hT]
    have hl2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪2
    have hl𝔟 : Real.log 𝔟 ≤ Real.log 2 + Real.log 𝔪 := by
      rw [← Real.log_mul (by norm_num) h𝔪0.ne']
      exact Real.log_le_log h𝔟 h𝔟2
    have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
    have hd : dExp = 1e-10 := rfl
    rw [hd]
    nlinarith
  set ρ : ℝ := ((L : ℝ) ^ 2) ^ (-aρ) with hρ
  have hL0 : (0 : ℝ) < (L : ℝ) := by
    have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    exact_mod_cast this
  have hr0 : 0 < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  set A : Set (GridSpace (Site L) n Ωs) :=
    tsEvent_goodSet (l := L) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca m g n with hAdef
  have hA : MeasurableSet A := tsEvent_goodSet_meas E 𝔪 𝔟 ρ Ca m g n
  have hnode : TsEventMeas_OnNodes E 𝔪 ρ m g A := by
    intro ω hω i hi
    obtain ⟨hsome, hflow⟩ := hω i hi
    have hroot := tsEventMeas_root E (1 / 𝔪) ρ m g ω i hsome
    obtain ⟨-, hW, hcd⟩ := hcaps 𝔪 h𝔪 𝔟 L hev hL1 hL2 E m hE hFR hFree
      (gridX g (1 / 𝔪) i ω, gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Ca
      (bSum g (tsDk E 𝔪 ρ m g ω) i) (tsEvent_time_nonneg g i)
      ((tsEvent_time_le g i).trans hlog) (tsEvent_bSum_nonneg g _ i) hroot hflow
    refine ⟨hsome, tsEventMeas_node_diff hY hr0 (hW _ ?_) hcd⟩
    simpa using hr0
  have hpos : ∀ ω ∈ A, TsEvent_Pos (tsDk E 𝔪 ρ m g ω n) := fun ω hω =>
    tsEvent_pos_of_root hγ hY (tsEventMeas_root E (1 / 𝔪) ρ m g ω n (hω n le_rfl).1)
  have hdk : ∀ {k : ℕ}, k ≤ n → @TsEvent_DatOK L _ (GridSpace (Site L) n Ωs) (gridPast n)
      (fun ω => tsDk E 𝔪 ρ m g ω k) (1 / ((1 / 𝔪) * m.im))
      (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g k)) := fun hk => tsEvent_dk_ok E 𝔪 ρ m g hk
  -- the clauses of `TsGood`
  have h1 := tsEventMeas_start_meas E 𝔪 𝔟 ρ jmax m hY g hA hnode
  have h2 : MeasurableSet {ω : GridSpace (Site L) n Ωs | ∀ k : ℕ, k ≤ n →
      dExp * Real.log 𝔟 / 2 ≤ gridTime g k →
      SmoothSplit (tsDk E 𝔪 ρ m g ω k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : k ≤ n
    · by_cases hk' : dExp * Real.log 𝔟 / 2 ≤ gridTime g k
      · simpa [hk, hk'] using tsEvent_smooth_meas (hdk hk) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))
      · simp [hk']
    · simp [hk]
  have h3 : MeasurableSet (A ∩ {ω : GridSpace (Site L) n Ωs | ∀ p ∈ {p : ℕ × ℕ | p.1 ≤ p.2 ∧
      p.2 ≤ n ∧ dExp * Real.log 𝔟 / 2 ≤ gridTime g p.1},
      ω ∈ {ω | LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω p.1 p.2}}) :=
    tsEventMeas_forall_meas (Set.to_countable _) hA
      (Q := fun p : ℕ × ℕ => {ω | LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω
        p.1 p.2}) fun p hp => tsEventMeas_late_meas E 𝔪 ρ _ m g p.1 p.2 hp.2.1 hA hnode
  have h4 := (tsEvent_width_meas (hdk le_rfl) hA hpos 𝔪 𝔟 Ca ϑ).inter
    (tsEventMeas_width5_meas (hdk le_rfl) Ca)
  have h5 := tsEvent_spatial_meas (hdk le_rfl) hA hpos aS bS (𝔟 ^ dExp) Csp hFam
  have e : TsGood (l := L) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca ϑ aS bS Csp jmax m g Fam =
      (A ∩ startTests E 𝔪 𝔟 ρ jmax m g) ∩ {ω : GridSpace (Site L) n Ωs | ∀ k : ℕ, k ≤ n →
        dExp * Real.log 𝔟 / 2 ≤ gridTime g k →
        SmoothSplit (tsDk E 𝔪 ρ m g ω k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))} ∩
      (A ∩ {ω : GridSpace (Site L) n Ωs | ∀ p ∈ {p : ℕ × ℕ | p.1 ≤ p.2 ∧
        p.2 ≤ n ∧ dExp * Real.log 𝔟 / 2 ≤ gridTime g p.1},
        ω ∈ {ω | LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω p.1 p.2}}) ∩
      ((A ∩ {ω | (∀ x, ‖((tsDk E 𝔪 ρ m g ω n).Qd *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-ϑ)) ∧
          MixLe (tsDk E 𝔪 ρ m g ω n).mass (tsDk E 𝔪 ρ m g ω n).C (𝔪 ^ (0.334 : ℝ)) ∧
          (∀ w : ℝ, 1 ≤ w → MixLe (tsDk E 𝔪 ρ m g ω n).mass
            (passiveN (tsDk E 𝔪 ρ m g ω n).C w) (𝔪 ^ (0.445 : ℝ))) ∧
          (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (tsDk E 𝔪 ρ m g ω n).C w x x).re /
            ((tsDk E 𝔪 ρ m g ω n).m * (tsDk E 𝔪 ρ m g ω n).mass x) ≤ Ca)}) ∩
        {ω | ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) ((tsDk E 𝔪 ρ m g ω n).Cᴴ *
          (tsDk E 𝔪 ρ m g ω n).C) x x).re ≤ Ca * (tsDk E 𝔪 ρ m g ω n).m *
            (tsDk E 𝔪 ρ m g ω n).mass x}) ∩
      (A ∩ {ω | SpatialFirst (tsDk E 𝔪 ρ m g ω n) Fam aS bS (𝔟 ^ dExp) Csp}) := by
    ext ω
    simp only [TsGood, TsWidth, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hst, h0, hsm, hlp, ⟨w1, w2, w3, w4, w5⟩, hsp⟩
      exact ⟨⟨⟨⟨⟨h0, hst⟩, hsm⟩, ⟨h0, fun p hp => hlp p.1 p.2 hp.1 hp.2.1 hp.2.2⟩⟩,
        ⟨⟨h0, w1, w2, w3, w4⟩, w5⟩⟩, ⟨h0, hsp⟩⟩
    · rintro ⟨⟨⟨⟨⟨h0, hst⟩, hsm⟩, -, hlp⟩, ⟨-, w1, w2, w3, w4⟩, w5⟩, -, hsp⟩
      exact ⟨hst, h0, hsm, fun k₁ k₂ h1 h2 h3 => hlp (k₁, k₂) ⟨h1, h2, h3⟩,
        ⟨w1, w2, w3, w4, w5⟩, hsp⟩
  rw [e]
  exact ((h1.inter h2).inter h3).inter h4 |>.inter h5

end Anderson2D.PathWarm
