module

public import Anderson2D.Evol.ComparisonNode

/-!
# The grid step of the claim after (13.7) [cl:integrals]

The first- and second-order coefficients of a matrix function of the state, the good nodes
along the continued positive solution, the stopped coefficient processes and their
measurability, and the one-step expansion with its caps on the grid.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The first-order coefficient `∂_{Z_y}F(p)` of a matrix function of the state, entrywise. -/
def comparisonStep_lin (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (y : Site l) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)

/-- The second-order coefficient of the entry `(a, b)`: the matrix `(∂²_{Z_yZ_y'}F_ab(p))`. -/
def comparisonStep_quad (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) : Matrix (Site l) (Site l) ℂ :=
  of fun y y' => iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
    ![Pi.single y 1, Pi.single y' 1]

/-! ### Derivatives as limits of measurable difference quotients -/

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
private theorem cs_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u : E')
    (hf : ∀ t : ℝ, Measurable fun ω => f ω (x ω + t • u))
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (f ω) (x ω)) :
    Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) u) := by
  have h0 : Measurable fun ω => f ω (x ω) := by simpa using hf 0
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => S.indicator fun ω =>
    ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω))) (fun N => ?_) ?_
  · exact (((hf _).sub h0).const_smul ((N : ℝ) + 1)).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact ((hd ω hω).hasFDerivAt.lim_real u).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

/-- A second directional derivative, taken where the function is differentiable near the
point and its derivative is differentiable at the point, and `0` elsewhere, is measurable
when every translate along the two directions is. -/
private theorem cs_meas_fderiv2 {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u v : E') {r : ℝ} (hr : 0 < r)
    (hf : ∀ t t' : ℝ, Measurable fun ω => f ω (x ω + t • u + t' • v))
    (hd : ∀ ω ∈ S, ∀ z, ‖z - x ω‖ < r → DifferentiableAt ℝ (f ω) z)
    (hd2 : ∀ ω ∈ S, DifferentiableAt ℝ (fderiv ℝ (f ω)) (x ω)) :
    Measurable (S.indicator fun ω => iteratedFDeriv ℝ 2 (f ω) (x ω) ![u, v]) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖u‖ / r)
  have hc : ∀ N : ℕ, ‖((N : ℝ) + N₀ + 1)⁻¹ • u‖ < r := by
    intro N
    have hpos : (0 : ℝ) < (N : ℝ) + N₀ + 1 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at hN₀
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hmeas : ∀ c : ℝ, ‖c • u‖ < r →
      Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω + c • u) v) := fun c hcu =>
    cs_meas_fderiv hS v (fun t => hf c t) fun ω hω => hd ω hω _ (by simpa using hcu)
  have h0 : Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) v) := by
    simpa using hmeas 0 (by simpa using hr)
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => fun ω =>
    ((N : ℝ) + N₀ + 1) • (S.indicator (fun ω => fderiv ℝ (f ω)
      (x ω + ((N : ℝ) + N₀ + 1)⁻¹ • u) v) ω - S.indicator (fun ω => fderiv ℝ (f ω) (x ω) v) ω))
    (fun N => ((hmeas _ (hc N)).sub h0).const_smul ((N : ℝ) + N₀ + 1)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω]
    rw [iteratedFDeriv_two_apply]
    have hlim := ((hd2 ω hω).hasFDerivAt.lim_real u).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ)
        (tendsto_atTop_add_const_right _ (N₀ : ℝ) tendsto_natCast_atTop_atTop))
    have happ := ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp hlim
    refine happ.congr fun N => ?_
    simp [Function.comp_def]
  · simp only [Set.indicator_of_notMem hω, sub_zero, smul_zero]
    exact tendsto_const_nhds

end Limits

/-! ### Borel measurability of the node quantities -/

/-- Complex matrix inversion is Borel. -/
private theorem cs_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

/-- Real matrix inversion is Borel. -/
private theorem cs_meas_invR {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℝ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℝ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℝ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

/-- The resolvent, the width, the field and `𝓛` of the data of §13 are Borel functions of the
state and the field. -/
private theorem cs_clData_measurable (E γ Y : ℝ) :
    Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).G) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).β) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).ν) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).Lap) := by
  set d := fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => clData E γ Y q.1 q.2 with hd
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q => (d q).G := by
    simp only [hd, clData]
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (cs_meas_inv hP.measurable)
  have hβ : Measurable fun q => (d q).β := by
    simp only [hd, clData, remVar]
    fun_prop
  have hν : Measurable fun q => (d q).ν := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [hd, clData]
    fun_prop
  have hm : ∀ q, (d q).m = 1 / (γ * Y) := fun q => rfl
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => by
    simp only [RespData.y]
    exact Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm]
    exact ((hβ.div_const _)).mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply]
    have := hG.eval_matrix (i := a) (j := b)
    have h1 := (Real.continuous_sqrt.measurable.comp (hy a))
    have h2 := (Real.continuous_sqrt.measurable.comp (hy b))
    fun_prop
  have hL : Measurable fun q => (d q).Lap := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [RespData.Lap, RespData.T0, Matrix.sub_apply, diagonal_apply, of_apply, hm]
    refine Measurable.sub ?_ (((hC a b).norm.pow_const 2).div_const _)
    split_ifs
    · exact hmass a
    · exact measurable_const
  exact ⟨hG, hβ, hν, hL⟩

/-- Each tracked quantity of the data of §13 is a Borel function of the state and the field. -/
private theorem cs_obs_measurable (E γ Y : ℝ) {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X ∈ comparisonNode_obs) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => X (clData E γ Y q.1 q.2) := by
  obtain ⟨hG, hβ, hν, hL⟩ := cs_clData_measurable (l := l) E γ Y
  simp only [comparisonNode_obs, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl
  · exact (continuous_id.matrix_diagonal).measurable.comp hν
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [analyticQ, of_apply]
    have := hG.eval_matrix (i := a) (j := b)
    fun_prop
  · have hS : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (clData E γ Y q.1 q.2).Lap + constProj := by
      refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [Matrix.add_apply]
      exact hL.eval_matrix.add measurable_const
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.map_apply, offConstInv, Matrix.sub_apply]
    exact Complex.measurable_ofReal.comp ((cs_meas_invR hS).eval_matrix.sub measurable_const)

/-- A tracked quantity along the continuation step is a Borel function of the state and the
previous root. -/
private theorem cs_fn_measurable (E γ Y ρ : ℝ) {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X ∈ comparisonNode_obs) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ X q.2 q.1 :=
  (cs_obs_measurable E γ Y hX).comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2)

/-- The node conditions form a Borel set of states and roots. -/
private theorem cs_margin_measurable (E 𝔪 cg : ℝ) (m : ℂ) :
    MeasurableSet {q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) |
      comparisonNode_margin E 𝔪 cg m q.1 q.2} := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  obtain ⟨hG, hβ, hν, hL⟩ := cs_clData_measurable (l := l) E (1 / 𝔪) m.im
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar (1 / 𝔪) q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have h1 : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      IsPositiveRoot (respHam q.1.1) E (remVar (1 / 𝔪) q.1.2) q.2 := by
    simp only [IsPositiveRoot, isUnit_iff_ne_zero]
    refine Measurable.and (Measurable.not ?_) (Measurable.and ?_ ?_)
    · exact measurableSet_setOfPred.mp
        (measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp hP.measurable)
          measurable_const)
    · refine Measurable.forall fun x => measurableSet_setOfPred.mp (measurableSet_eq_fun ?_ ?_)
      · exact (measurable_pi_apply x).comp measurable_snd
      · exact (cs_meas_inv hP.measurable).eval_matrix
    · exact Measurable.forall fun x => measurableSet_setOfPred.mp
        (measurableSet_lt measurable_const
          (Complex.measurable_im.comp ((measurable_pi_apply x).comp measurable_snd)))
  have h2 : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      supNorm (fun x => (clData E (1 / 𝔪) m.im q.1 q.2).ν x - m / (m.im : ℂ)) ≤ 1 / 8 := by
    refine measurableSet_setOfPred.mp (measurableSet_le ?_ measurable_const)
    simp only [supNorm]
    exact Measurable.iSup fun x => (((measurable_pi_apply x).comp hν).sub_const _).norm
  have hOp : ∀ t : ℝ, IsClosed {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := fun t => by
    simp only [OpNormLe, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp (continuous_id.matrix_mulVec continuous_const)).norm.pow 2)
      continuous_const
  have hLw : IsClosed {M : Matrix (Site l) (Site l) ℝ × Matrix (Site l) (Site l) ℝ |
      LoewnerLe M.1 M.2} := by
    simp only [LoewnerLe, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le
      (continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const))
      (continuous_const.dotProduct (continuous_snd.matrix_mulVec continuous_const))
  set d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), (0 : ℝ)) (fun _ => m) with hd0
  have hQ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      analyticQ (clData E (1 / 𝔪) m.im q.1 q.2).G (clData E (1 / 𝔪) m.im q.1 q.2).β -
        refQ (analyticQ d0.G d0.β) q.1.2 := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.sub_apply, analyticQ, of_apply]
    refine Measurable.sub ?_ ?_
    · have := hG.eval_matrix (i := a) (j := b)
      fun_prop
    · refine Measurable.eval_matrix (M := fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        refQ (of fun x z => (d0.β : ℂ) * d0.G x z ^ 2) q.1.2) ?_
      simp only [refQ]
      refine continuous_mul.measurable2 ?_ (cs_meas_inv ?_)
      · exact (Continuous.smul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_snd.comp continuous_fst).neg)) continuous_const).measurable
      · exact (continuous_const.sub (Continuous.smul (Complex.continuous_ofReal.comp
          (continuous_const.sub (Real.continuous_exp.comp (continuous_snd.comp
            continuous_fst).neg))) continuous_const)).measurable
  have h3 : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      OpNormLe (analyticQ (clData E (1 / 𝔪) m.im q.1 q.2).G (clData E (1 / 𝔪) m.im q.1 q.2).β -
        refQ (analyticQ d0.G d0.β) q.1.2) (min 1 cg / 8) :=
    measurableSet_setOfPred.mp (hQ (hOp _).measurableSet)
  have hrefL : ∀ c₀ : ℝ, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      refL d0.Lap c₀ q.1.2 := fun c₀ => by
    simp only [refL, offConstInv]
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.sub_apply]
    refine Measurable.sub (Measurable.eval_matrix (cs_meas_invR ?_)) measurable_const
    simp only [refU]
    exact (Continuous.add (Continuous.add continuous_const
      (Continuous.smul (continuous_const.mul ((Real.continuous_exp.comp
        (continuous_snd.comp continuous_fst)).sub continuous_const)) continuous_const))
      continuous_const).measurable
  have h45 : ∀ (A B : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → Matrix (Site l) (Site l) ℝ),
      Measurable A → Measurable B → Measurable fun q => LoewnerLe (A q) (B q) :=
    fun A B hA hB => measurableSet_setOfPred.mp ((hA.prodMk hB) hLw.measurableSet)
  have hsm : ∀ (c : ℝ) {A : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → Matrix (Site l) (Site l) ℝ},
      Measurable A → Measurable fun q => c • A q := fun c A hA =>
    (continuous_const_smul c).measurable.comp hA
  simp only [comparisonNode_margin]
  refine measurableSet_setOfPred.mpr (h1.and (h2.and (h3.and ((h45 _ _ (hsm _ (hrefL _)) hL).and
    (h45 _ _ hL (hsm _ (hrefL _)))))))

section Grid

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- A good node `j` of the continued positive solution: it succeeds at `j`, and the node
conditions hold at `(X_j, s_j)`. -/
def comparisonStep_good (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  (rootPath E (1 / 𝔪) ρ m g ω j).isSome = true ∧
    comparisonNode_margin E 𝔪 cg m (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)

/-- The stopped first-order coefficient of `X` at node `j`: `∂_{Z_y}` of `X` along the
continuation step from the root at node `j`, at `(X_j, s_j)`, on a good node, and `0`
otherwise. -/
def comparisonStep_linProc (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    comparisonStep_lin (comparisonNode_fn E (1 / 𝔪) m.im ρ X
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j) y
  else 0

/-- The stopped second-order coefficient of the entry `(a, b)` of `X` at node `j`, on a good
node, and `0` otherwise. -/
def comparisonStep_quadProc (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (j : ℕ) (a b : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    comparisonStep_quad (comparisonNode_fn E (1 / 𝔪) m.im ρ X
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j) a b
  else 0

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem cs_gridX_measurable (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- Binding an option: success and value through `isSome` and `getD`. -/
private theorem cs_bind {α β : Type*} (o : Option α) (f : α → Option β) (a : α) (b : β) :
    (o.bind f).isSome = (o.isSome && (f (o.getD a)).isSome) ∧
      (o.bind f).getD b = if o.isSome = true then (f (o.getD a)).getD b else b := by
  cases o <;> simp

/-- The continued positive solution at node `k`, its success and its value (`0` on failure),
is measurable for the past at `k`. -/
theorem rootPath_measurable (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω k).isSome) ∧
      Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
        (rootPath E γ ρ m g ω k).getD 0) := by
  obtain ⟨hS, hV⟩ := contStep_measurable (l := l) E γ ρ
  have hq : ∀ k, ∀ {ν : GridSpace (Site l) n Ωs → Site l → ℂ}, Measurable[gridPast k] ν →
      Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
        (((gridX g γ k ω, gridTime g k), ν ω) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun k ν hν => ((cs_gridX_measurable g γ le_rfl).prodMk measurable_const).prodMk hν
  induction k with
  | zero =>
    have e1 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω 0).isSome) =
        fun ω => (contStep E γ ρ (gridX g γ 0 ω, gridTime g 0) (fun _ => m)).isSome :=
      funext fun ω => by rw [rootPath]
    have e2 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω 0).getD 0) =
        fun ω => (contStep E γ ρ (gridX g γ 0 ω, gridTime g 0) (fun _ => m)).getD 0 :=
      funext fun ω => by rw [rootPath]
    rw [e1, e2]
    have h0 := hq 0 (ν := fun _ _ => m) measurable_const
    have h1 := hS.comp h0
    have h2 := hV.comp h0
    exact ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨ihS, ihV⟩ := ih
    have hmono : gridPast (ι := Site l) (n := n) (Ωs := Ωs) k ≤ gridPast (k + 1) :=
      gridPast_mono (Nat.le_succ k)
    have ihS' := ihS.mono hmono le_rfl
    have ihV' := ihV.mono hmono le_rfl
    have e1 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω (k + 1)).isSome) =
        fun ω => ((rootPath E γ ρ m g ω k).isSome && (contStep E γ ρ
          (gridX g γ (k + 1) ω, gridTime g (k + 1)) ((rootPath E γ ρ m g ω k).getD 0)).isSome) :=
      funext fun ω => by rw [rootPath]; exact (cs_bind _ _ 0 0).1
    have e2 : (fun ω : GridSpace (Site l) n Ωs => (rootPath E γ ρ m g ω (k + 1)).getD 0) =
        fun ω => if (rootPath E γ ρ m g ω k).isSome = true then (contStep E γ ρ
          (gridX g γ (k + 1) ω, gridTime g (k + 1)) ((rootPath E γ ρ m g ω k).getD 0)).getD 0
        else 0 :=
      funext fun ω => by rw [rootPath]; exact (cs_bind _ _ 0 0).2
    rw [e1, e2]
    refine ⟨?_, ?_⟩
    · have h2 := hS.comp (hq (k + 1) ihV')
      have h3 := (measurable_of_countable fun p : Bool × Bool => p.1 && p.2).comp (ihS'.prodMk h2)
      exact h3
    · have hset : MeasurableSet[gridPast (k + 1)]
          {ω : GridSpace (Site l) n Ωs | (rootPath E γ ρ m g ω k).isSome = true} :=
        ihS' (measurableSet_singleton true)
      have h2 := hV.comp (hq (k + 1) ihV')
      exact @Measurable.ite _ _ _ _ _ _ _ (fun ω => inferInstance) hset h2 measurable_const

end Grid

/-! ### Node times, step variances and the step ball -/

section Nodes

variable {n : ℕ}

/-- The node time at `k` is a node time of the grid, `s_{min(k, n)}`. -/
private theorem cs_time_eq (g : GridNodes n) {k : ℕ} (hk : k < n) :
    gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
  simp only [gridTime]
  congr 1
  ext
  simp [min_eq_left hk.le]

/-- Node times increase along `ℕ`. -/
private theorem cs_time_mono (g : GridNodes n) {j k : ℕ} (hjk : j ≤ k) :
    gridTime g j ≤ gridTime g k := by
  simp only [gridTime]
  refine g.strictMono.monotone ?_
  rw [Fin.mk_le_mk]
  exact min_le_min_right n hjk

/-- Node times are nonnegative. -/
private theorem cs_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := cs_time_mono g (Nat.zero_le k)
  simp only [gridTime, Nat.zero_min] at h
  rw [← g.time_zero]
  exact h

/-- Node times are at most the last node time. -/
private theorem cs_time_le (g : GridNodes n) (k : ℕ) : gridTime g k ≤ g.time (Fin.last n) := by
  simp only [gridTime]
  exact g.strictMono.monotone (Fin.le_last _)

/-- The step variance at node `k`: `0 ≤ v_k ≤ β_kΔs_k` and `β_kΔs_k − v_k ≤ β_kΔs_k²/2`, with
`β_k = γe^{−s_k}` and `Δs_k = s_{k+1} − s_k`; for `k ≥ n` both `v_k` and `Δs_k` vanish. -/
private theorem cs_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ∧
      remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) - g.stepVarN γ k ≤
        remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ^ 2 / 2 := by
  by_cases hk : k < n
  · have hv : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := by simp [GridNodes.stepVarN, hk]
    have hd := gridTime_succ_sub g ⟨k, hk⟩
    have he := cs_time_eq g hk
    simp only at hd
    obtain ⟨h1, h2⟩ := stepVar_sub_le g hγ ⟨k, hk⟩
    rw [hv, hd, he]
    have hmono : g.time (⟨k, hk⟩ : Fin n).castSucc ≤ g.time (⟨k, hk⟩ : Fin n).succ :=
      g.strictMono.monotone (Fin.castSucc_le_succ _)
    refine ⟨?_, by linarith, h2⟩
    simp only [GridNodes.stepVar, remVar]
    have := Real.exp_le_exp.mpr (neg_le_neg hmono)
    nlinarith
  · have hv : g.stepVarN γ k = 0 := by simp [GridNodes.stepVarN, hk]
    have hs : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime]
      congr 2
      omega
    rw [hv, hs]
    simp

end Nodes

/-- The step ball `{‖Z' − Z‖_∞ + |s' − s| < r}` is open and convex. -/
private theorem cs_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} ∧
      Convex ℝ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  obtain rfl : b = 1 - a := by linarith
  have e1 : (a • x + (1 - a) • y).1 - p.1 = a • (x.1 - p.1) + (1 - a) • (y.1 - p.1) := by
    simp only [Prod.fst_add, Prod.smul_fst]; module
  have e2 : (a • x + (1 - a) • y).2 - p.2 = a * (x.2 - p.2) + (1 - a) * (y.2 - p.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
  have n1 : ‖(a • x + (1 - a) • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + (1 - a) * ‖y.1 - p.1‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have n2 : |(a • x + (1 - a) • y).2 - p.2| ≤ a * |x.2 - p.2| + (1 - a) * |y.2 - p.2| := by
    rw [e2]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases le_total (‖x.1 - p.1‖ + |x.2 - p.2|) (‖y.1 - p.1‖ + |y.2 - p.2|) with h | h
  · nlinarith
  · nlinarith

/-- The number of sites is `V = l²`. -/
private theorem cs_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- `V = l² ≥ 1`. -/
private theorem cs_V1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
  one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem cs_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- A function of the state that is `C³` on a step ball is `C³` in `Z` at fixed `s` inside it. -/
private theorem cs_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} {r : ℝ}
    (hF : ContDiffOn ℝ 3 F {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}) {Z : Site l → ℝ}
    (hZ : ‖Z - p.1‖ < r) : ContDiffAt ℝ 3 (fun Z' => F (Z', p.2)) Z := by
  have hW := (cs_W p r).1
  have hmem : (Z, p.2) ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
    simpa using hZ
  exact (hF.contDiffAt (hW.mem_nhds hmem)).comp Z (contDiffAt_id.prodMk contDiffAt_const)

/-- One grid step from a good node `k < n` whose step lies in the ball of radius
`V^{−A₁}/C₁`, `V = l²`: the positive solution continues through the continuation step, and
each entry of the field, `Q` and `𝒦` moves by `Δs·𝓛X + ∑_y ΔZ_y∂_yX + (v/2)(wᵀHw − tr H)`
plus a remainder at most `C₁V^{A₁}(‖ΔZ‖_∞³ + Δs^{3/2})`, `H = (∂²_{yy'}X)`, `ΔZ = √v w`
(the grid form of the Itô differentials of §13.2). -/
theorem comparisonStep_expand (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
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
          C₁ * V ^ A₁ * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨3 * C₁, A₁ + 1, max (max 𝔪c 𝔪b) 1, by linarith, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT γ V ρ ω k hk hgood ν₀ p ΔZ Δs w hball
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hγ0 : 0 ≤ γ := by positivity
  have hs0 : 0 ≤ p.2 := cs_time_nonneg g k
  have hsT : p.2 ≤ CT * Real.log 𝔪 := (cs_time_le g k).trans hT
  have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
  obtain ⟨hsome, hc⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, hνp, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have hνp' : (contStep E γ ρ p ν₀).getD 0 = ν₀ := hνp
  have hV1 : 1 ≤ V := cs_V1
  have hC0 : 0 < C₁ := by linarith
  set r := 1 / C₁ * V ^ (-A₁) with hr
  have hr0 : 0 < r := by positivity
  have hrad : 1 / (3 * C₁) * V ^ (-(A₁ + 1)) ≤ r := by
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)) (by positivity)
      (by positivity)
    rw [div_le_div_iff₀ (by positivity) hC0]
    linarith
  have hrad1 : 1 / (3 * C₁) * V ^ (-(A₁ + 1)) ≤ 1 := by
    have h1 : 1 / (3 * C₁) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : V ^ (-(A₁ + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  set q : (Site l → ℝ) × ℝ := (gridX g γ (k + 1) ω, gridTime g (k + 1)) with hq
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  obtain ⟨hWo, hWc⟩ := cs_W p r
  obtain ⟨hv0, hvle, hvsub⟩ := cs_stepVar g hγ0 k
  have hΔs0 : 0 ≤ Δs := sub_nonneg.mpr (cs_time_mono g (Nat.le_succ k))
  have hball' : ‖ΔZ‖ + Δs < 1 / (3 * C₁) * V ^ (-(A₁ + 1)) := hball
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqW : q ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |q.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact lt_of_lt_of_le hball' hrad
  have hroot : rootPath E γ ρ m g ω k = some ν₀ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hgood.1
    change rootPath E γ ρ m g ω k = some ((rootPath E γ ρ m g ω k).getD 0)
    rw [hv]
    rfl
  have hsucc := rootPath_succ_eq E γ ρ m g ω k ν₀ hroot (hsome q hqW)
  refine ⟨hsucc, ?_⟩
  intro X hX a b F H
  obtain ⟨hFd, hFb⟩ := hc X hX a b
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    have := norm_nonneg ΔZ
    change Δs ≤ 1
    linarith
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤ remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := q) (γ := γ)
    (K := C₁ * V ^ A₁) (v := g.stepVarN γ k) hWo hWc hFd hpW hqW
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hγ0 hΔs0 hΔs1 hv
  have e1 : X (clData E γ m.im (gridX g γ (k + 1) ω, gridTime g (k + 1))
      ((rootPath E γ ρ m g ω (k + 1)).getD 0)) a b = F q a b := by
    rw [hsucc]
    rfl
  have e2 : X (clData E γ m.im p ν₀) a b = F p a b := by
    change _ = X (clData E γ m.im p ((contStep E γ ρ p ν₀).getD 0)) a b
    rw [hνp']
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) =
      ∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b := by
    change fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 ΔZ = _
    conv_lhs => rw [← Finset.univ_sum_single ΔZ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (ΔZ y) = ΔZ y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := gridX_succ_sub g γ k hk ω
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => q.1 - p.1) =
      (g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) := by
    change iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => ΔZ) = _
    rw [iteratedFDeriv_two_apply, cs_bilin, hZ]
    simp only [dotProduct, mulVec, Finset.mul_sum, H, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have hs : ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * (Real.sqrt (g.stepVarN γ k) : ℝ) =
        (g.stepVarN γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    push_cast
    linear_combination (↑(drawAt ω k y) * ↑(drawAt ω k y') *
      (fderiv ℝ (fderiv ℝ fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)) (Pi.single y' 1)) * hs
  have e6 : H.trace = ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
      (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, H, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e1, e2, e3, ← e4, e6]
  rw [e5] at ht
  have hcard := cs_card (l := l)
  have hβ1 : remVar γ p.2 ≤ 1 := by
    simp only [remVar]
    have h1 : γ ≤ 1 := by
      change 1 / 𝔪 ≤ 1
      rw [div_le_one (by linarith)]
      exact h𝔪1
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-p.2)]
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0 (Real.exp_pos _).le
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) := by positivity
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (C₁ * V ^ A₁) ≤
      3 * C₁ * V ^ (A₁ + 1) := by
    rw [hcard, Real.rpow_add_one (by positivity)]
    have hVA : 0 ≤ C₁ * V ^ A₁ := by positivity
    have : (2 + V * remVar γ p.2) ≤ 3 * V := by nlinarith
    nlinarith
  have eΔ : ((q.2 - p.2 : ℝ) : ℂ) = (Δs : ℂ) := rfl
  rw [eΔ] at ht
  calc _ = ‖F q a b - F p a b - (Δs : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) -
        (1 / 2 : ℂ) * ((g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) -
          (g.stepVarN γ k : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
            (fun _ => Pi.single y 1))‖ := by
        congr 1
        push_cast
        ring
    _ ≤ _ := ht
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hR

/-- The good nodes and the stopped coefficient processes are predictable: the good set at
node `j` and the stopped first- and second-order coefficients at node `j` of the field, `Q`
and `𝒦` are measurable for the past at `j`. -/
theorem comparisonStep_measurable (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ j : ℕ, MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs |
        comparisonStep_good E 𝔪 cg ρ m g ω j} ∧
      ∀ X ∈ comparisonNode_obs (l := l),
        (∀ y, Measurable[gridPast j] (comparisonStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g X j y)) ∧
        ∀ a b, Measurable[gridPast j] (comparisonStep_quadProc (Ωs := Ωs) E 𝔪 cg ρ m g X j a b) :=
  by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨𝔪c, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT ρ j
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    cs_gridX_measurable g _ le_rfl
  obtain ⟨hsome, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
  have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
  have hS : MeasurableSet[gridPast j] S :=
    (hsome (measurableSet_singleton true)).inter (hpν _ hZ (cs_margin_measurable E 𝔪 cg m))
  refine ⟨hS, fun X hX => ?_⟩
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := cs_V1
  have hr0 : 0 < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  have hcs : ∀ ω ∈ S, ∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im ρ X
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q a b)
      {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
        |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁)} :=
    fun ω hω a b => ((hcaps 𝔪 h𝔪 l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (cs_time_nonneg g j)
      ((cs_time_le g j).trans hT) hω.2).2 X hX a b).1
  have hfm : ∀ a b, ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ X
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
    fun a b z hz => ((cs_fn_measurable E (1 / 𝔪) m.im ρ hX).comp (hpν z hz)).eval_matrix
  refine ⟨fun y => ?_, fun a b => ?_⟩
  · refine Measurable.of_eval_matrix _ fun a b => ?_
    have e : (fun ω => comparisonStep_linProc E 𝔪 cg ρ m g X j y ω a b) =
        S.indicator (fun ω => fderiv ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [comparisonStep_linProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [comparisonStep_linProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine cs_meas_fderiv hS _ (fun t => hfm a b _ (hZ.add measurable_const)) fun ω hω => ?_
    exact (cs_slice (hcs ω hω a b) (by simpa using hr0)).differentiableAt (by norm_num)
  · refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ X
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [comparisonStep_quadProc, h, ↓reduceIte]
        rfl
    rw [e]
    refine cs_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm a b _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (cs_slice (hcs ω hω a b) hz).differentiableAt (by norm_num))
      fun ω hω => ?_
    exact ((cs_slice (hcs ω hω a b) (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)

/-! ### Caps and brackets -/

section Affine

variable {F' G' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem cs_iFD_affine (L : F' →L[ℝ] G') (c : G') {X : G' → H'} {W : Set G'}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F'} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

end Affine

/-- A second-order coefficient in `Z` is at most the norm of the full second derivative. -/
private theorem cs_quad_le {F : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 3 F W) {p : (Site l → ℝ) × ℝ} (hp : p ∈ W)
    (y y' : Site l) :
    ‖iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 ![Pi.single y 1, Pi.single y' 1]‖ ≤
      ‖iteratedFDeriv ℝ 2 F p‖ := by
  have e : (fun Z => F (Z, p.2)) =
      fun Z => F (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z + ((0 : Site l → ℝ), p.2)) := by
    funext Z
    simp
  have hx : ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ p.1 + ((0 : Site l → ℝ), p.2) = p := by
    simp
  rw [e, cs_iFD_affine _ _ hW hF (by rw [hx]; exact hp) (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  have hn : ∀ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    intro i
    fin_cases i <;> simp [Prod.norm_def, Pi.norm_single]
  have hp1 : ∏ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    simp only [hn, Finset.prod_const_one]
  rw [hp1, mul_one]

/-- Scaling an operator bound by `c ≥ 0`. -/
private theorem cs_op_smul {M : Matrix (Site l) (Site l) ℂ} {t c : ℝ} (h : OpNormLe M t)
    (hc : 0 ≤ c) : OpNormLe (((c : ℝ) : ℂ) • M) (c * t) := by
  intro x
  have e : ∀ a, ‖((((c : ℝ) : ℂ) • M) *ᵥ x) a‖ ^ 2 = c ^ 2 * ‖(M *ᵥ x) a‖ ^ 2 := fun a => by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc]
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum]
  calc c ^ 2 * _ ≤ c ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h x) (sq_nonneg c)
    _ = _ := by ring

/-- An operator bound can be raised. -/
private theorem cs_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))

/-- A diagonal matrix with entries at most `t` in modulus has operator norm at most `t`. -/
private theorem cs_op_diag {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (hM : ∀ a b, a ≠ b → M a b = 0) (ht : ∀ a, ‖M a a‖ ≤ t) : OpNormLe M t := by
  intro x
  have e : ∀ a, (M *ᵥ x) a = M a a * x a := fun a => by
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_single a (fun b _ hb => by rw [hM a b (Ne.symm hb), zero_mul])
      (by simp)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [e, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ht a) 2) (sq_nonneg _)

/-- The form of `Π₀` is nonnegative. -/
private theorem cs_off_nonneg (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f) := by
  have hN : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hP : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f =
      fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b := by
    ext a
    simp [constProj, mulVec, dotProduct, Finset.mul_sum]
  rw [offConst, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hP]
  have hcs : (∑ a, f a) ^ 2 ≤ (Fintype.card (Site l) : ℝ) * ∑ a, f a ^ 2 := by
    have h2 : 0 ≤ ∑ a, ∑ b, (f a - f b) ^ 2 := by positivity
    have e : ∑ a, ∑ b, (f a - f b) ^ 2 =
        2 * ((Fintype.card (Site l) : ℝ) * ∑ a, f a ^ 2) - 2 * (∑ a, f a) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have e1 : f ⬝ᵥ (fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b) =
      (Fintype.card (Site l) : ℝ)⁻¹ * (∑ b, f b) ^ 2 := by
    simp only [dotProduct]
    rw [← Finset.sum_mul]
    ring
  have e2 : f ⬝ᵥ f = ∑ a, f a ^ 2 := by
    simp only [dotProduct, sq]
  rw [e1, e2, sub_nonneg, inv_mul_le_iff₀ hN]
  exact hcs

/-- Scaling a bracket against `Π₀`. -/
private theorem cs_loewner_scale {A : Matrix (Site l) (Site l) ℝ} {k t K : ℝ}
    (h : LoewnerLe A (k • offConst)) (ht : 0 ≤ t) (htk : t * k ≤ K) :
    LoewnerLe (t • A) (K • offConst) := by
  intro f
  have h1 := h f
  have h0 := cs_off_nonneg f
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
  calc t * (f ⬝ᵥ (A *ᵥ f)) ≤ t * (k * (f ⬝ᵥ (offConst *ᵥ f))) := mul_le_mul_of_nonneg_left h1 ht
    _ = (t * k) * (f ⬝ᵥ (offConst *ᵥ f)) := by ring
    _ ≤ K * (f ⬝ᵥ (offConst *ᵥ f)) := mul_le_mul_of_nonneg_right htk h0

/-- The two brackets of coefficients `B_y` against those of `cB_y`, `c ≠ 0` real. -/
private theorem cs_bracket {c v : ℝ} (hc : c ≠ 0) (B : Site l → Matrix (Site l) (Site l) ℂ) :
    (v : ℂ) • ∑ y, (B y)ᴴ * B y =
        ((v / c ^ 2 : ℝ) : ℂ) • ∑ y, ((c : ℂ) • B y)ᴴ * ((c : ℂ) • B y) ∧
      (v : ℂ) • ∑ y, B y * (B y)ᴴ =
        ((v / c ^ 2 : ℝ) : ℂ) • ∑ y, ((c : ℂ) • B y) * ((c : ℂ) • B y)ᴴ := by
  have hs : star (c : ℂ) = c := Complex.conj_ofReal c
  have hk : ((v / c ^ 2 : ℝ) : ℂ) * ((c : ℂ) * (c : ℂ)) = v := by
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    push_cast
    field_simp
  refine ⟨?_, ?_⟩ <;> simp only [conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Finset.smul_sum, hk]

/-- The bracket of `W(B_y)_ℜW` against that of `W(cB_y)_ℜW`, `c ≠ 0` real. -/
private theorem cs_bracketK {c v : ℝ} (hc : c ≠ 0) (W : Matrix (Site l) (Site l) ℝ)
    (B : Site l → Matrix (Site l) (Site l) ℂ) :
    v • ∑ y, (W * (B y).map Complex.re * W) * (W * (B y).map Complex.re * W) =
      (v / c ^ 2) • ∑ y, (W * ((c : ℂ) • B y).map Complex.re * W) *
        (W * ((c : ℂ) • B y).map Complex.re * W) := by
  have hm : ∀ y, ((c : ℂ) • B y).map Complex.re = c • (B y).map Complex.re := fun y => by
    ext a b
    simp
  have hk : v / c ^ 2 * (c * c) = v := by
    field_simp
  simp only [hm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum, hk]

/-- The bracket `∑_y N_y^*N_y` of diagonal matrices `N_y` with `∑_y|(N_y)_aa|² ≤ t` for every
`a` has operator norm at most `t`. -/
private theorem cs_diag_bracket {N : Site l → Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (hd : ∀ y a b, a ≠ b → N y a b = 0) (h : ∀ a, ∑ y, ‖N y a a‖ ^ 2 ≤ t) :
    OpNormLe (∑ y, (N y)ᴴ * N y) t := by
  have hcol : ∀ y a b, ((N y)ᴴ * N y) a b = star (N y a a) * N y a b := by
    intro y a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rfl
    · intro k _ hk
      rw [conjTranspose_apply, hd y k a hk, star_zero, zero_mul]
    · simp
  refine cs_op_diag (fun a b hab => ?_) fun a => ?_
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [hcol, hd y a b hab, mul_zero]
  · rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (h a))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcol, norm_mul, norm_star, sq]

/-- `ε = J₀/K ≥ 0` for the data of §13 with `γ, Y ≥ 0`. -/
private theorem cs_eps_nonneg {E γ Y : ℝ} (hγ : 0 ≤ γ) (hY : 0 ≤ Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : 0 ≤ (clData E γ Y p ν).J 0 / (clData E γ Y p ν).m := by
  set d := clData E γ Y p ν with hd
  have hm : 0 ≤ d.m := by
    change 0 ≤ 1 / (γ * Y)
    positivity
  have hβ : 0 ≤ d.β := by
    change 0 ≤ Y ^ 2 * remVar γ p.2
    exact mul_nonneg (sq_nonneg Y) (mul_nonneg hγ (Real.exp_pos _).le)
  refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm
  have hmass : 0 ≤ d.mass b := mul_nonneg (div_nonneg hβ hm) (sq_nonneg _)
  have hrho : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  exact mul_nonneg (mul_nonneg hmass (pow_nonneg hrho _)) (sq_nonneg _)

/-- Caps and brackets of the stopped coefficient processes, for every sample and node: the
second-order coefficients are at most `C₁V^{A₁}`; with `v_j` the step variance, `Δs_j` the
step and `ε, b₂` at node `j`, the field bracket `v_j∑_yB_y*B_y ≤ C₂Δs_jε`, both brackets of
`Q` at most `C₂Δs_jb₂`, and for `r ≥ s_j`, `W` symmetric with `W² = 𝓛̄_r`, the bracket of
`W B^𝒦 W` at most `C₂Δs_j(b₂ + 𝔪^{−1/2})Π₀` (§13.2, (13.14) [cl:primitive]). -/
theorem comparisonStep_procCaps (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ C₂ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₂ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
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
        ‖comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω y y'‖ ≤ C₁ * V ^ A₁) ∧
      OpNormLe (v • ∑ y, (B (fun d => diagonal d.ν) j y ω)ᴴ * B (fun d => diagonal d.ν) j y ω)
        (C₂ * Δs * ε) ∧
      OpNormLe (v • ∑ y, (B (fun d => analyticQ d.G d.β) j y ω)ᴴ *
          B (fun d => analyticQ d.G d.β) j y ω) (C₂ * Δs * b₂) ∧
      OpNormLe (v • ∑ y, B (fun d => analyticQ d.G d.β) j y ω *
          (B (fun d => analyticQ d.G d.β) j y ω)ᴴ) (C₂ * Δs * b₂) ∧
      ∀ r : ℝ, gridTime g j ≤ r → ∀ W : Matrix (Site l) (Site l) ℝ, Wᵀ = W →
        W * W = refL d0.Lap c₀ r →
        let BK : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
          W * (B (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W
        LoewnerLe (g.stepVarN γ j • ∑ y, BK y * BK y)
          ((C₂ * Δs * (b₂ + 𝔪 ^ (-(1 / 2 : ℝ)))) • offConst) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ :=
    comparisonNode_caps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C₂, 𝔪d, hC2, hdrift⟩ := comparisonNode_drift aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨3 * C₁, A₁ + 1, C₂, max (max 𝔪c 𝔪d) 1, by linarith, by linarith, hC2, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT γ V ρ d0 c₀ ω j d ε b₂ Δs v B
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have hγ : 0 < γ := one_div_pos.mpr (by linarith)
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add] at h
    exact pos_of_mul_pos_right h hγ.le
  have hε : 0 ≤ ε := cs_eps_nonneg hγ.le hY.le _ _
  have hb₂ : 0 ≤ b₂ := add_nonneg (Real.rpow_nonneg hε _) hε
  obtain ⟨hv0, hvle, -⟩ := cs_stepVar g hγ.le j
  have hΔs : 0 ≤ Δs := sub_nonneg.mpr (cs_time_mono g (Nat.le_succ j))
  have hV1 : 1 ≤ V := cs_V1
  have hcap0 : 0 ≤ 3 * C₁ * V ^ (A₁ + 1) := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hm12 : 0 ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hK0 : 0 ≤ C₂ * Δs * (b₂ + 𝔪 ^ (-(1 / 2 : ℝ))) := by
    have := hC2.le
    positivity
  by_cases hgood : comparisonStep_good E 𝔪 cg ρ m g ω j
  swap
  · have hB0 : ∀ X y, B X j y ω = 0 := fun X y => by
      simp only [B, comparisonStep_linProc, hgood, ↓reduceIte]
    have hQ0 : ∀ X a b, comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω = 0 := fun X a b => by
      simp only [comparisonStep_quadProc, hgood, ↓reduceIte]
    have hop0 : ∀ t : ℝ, OpNormLe (0 : Matrix (Site l) (Site l) ℂ) t := fun t x => by
      simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
    refine ⟨fun X _ a b y y' => ?_, ?_, ?_, ?_, fun r _ W _ _ => ?_⟩
    · rw [hQ0]
      simpa using hcap0
    · simpa only [hB0, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]
        using hop0 _
    · simpa only [hB0, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]
        using hop0 _
    · simpa only [hB0, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]
        using hop0 _
    · intro BK f
      simp only [BK, hB0, Matrix.map_zero, Complex.zero_re, Matrix.mul_zero, Matrix.zero_mul,
        Finset.sum_const_zero, smul_zero, Matrix.zero_mulVec, dotProduct_zero,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hK0 (cs_off_nonneg f)
  set p : (Site l → ℝ) × ℝ := (gridX g γ j ω, gridTime g j) with hp
  set ν₀ := (rootPath E γ ρ m g ω j).getD 0 with hν₀
  have hs0 : 0 ≤ p.2 := cs_time_nonneg g j
  have hsT : p.2 ≤ CT * Real.log 𝔪 := (cs_time_le g j).trans hT
  have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
  obtain ⟨-, hc⟩ := hcaps 𝔪 h𝔪c l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, hfn, -, hQ1, hQ2, -, -, hKW⟩ :=
    hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  set β := remVar γ p.2 with hβdef
  have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
  set c := Real.sqrt β with hcdef
  have hc0 : 0 < c := Real.sqrt_pos.mpr hβ
  have hcc : c ^ 2 = β := Real.sq_sqrt hβ.le
  have hBN : ∀ X y, noiseM γ (comparisonNode_fn E γ m.im ρ X ν₀) p y =
      ((c : ℝ) : ℂ) • B X j y ω := by
    intro X y
    ext a b
    simp only [B, comparisonStep_linProc, hgood, ↓reduceIte, noiseM, noiseCoef,
      comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hvβ : 0 ≤ g.stepVarN γ j / c ^ 2 := by
    rw [hcc]
    exact div_nonneg hv0 hβ.le
  have hvβΔ : g.stepVarN γ j / c ^ 2 ≤ Δs := by
    rw [hcc, div_le_iff₀ hβ]
    linarith
  have hfin : ∀ {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}, 0 ≤ t → OpNormLe M t →
      OpNormLe (((g.stepVarN γ j / c ^ 2 : ℝ) : ℂ) • M) (C₂ * Δs * (t / C₂)) := by
    intro M t ht h
    refine cs_op_mono (mul_nonneg hvβ ht) ?_ (cs_op_smul h hvβ)
    have e : C₂ * Δs * (t / C₂) = Δs * t := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hvβΔ ht
  refine ⟨fun X hX a b y y' => ?_, ?_, ?_, ?_, fun r hr W hWT hWW => ?_⟩
  · have hW := cs_W p (1 / C₁ * V ^ (-A₁))
    have hpW : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)} := by
      simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
      have : 0 < C₁ := by linarith
      positivity
    obtain ⟨hFd, hFb⟩ := hc X hX a b
    have e : comparisonStep_quadProc E 𝔪 cg ρ m g X j a b ω y y' =
        iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E γ m.im ρ X ν₀ (Z, p.2) a b) p.1
          ![Pi.single y 1, Pi.single y' 1] := by
      simp only [comparisonStep_quadProc, hgood, ↓reduceIte, comparisonStep_quad, of_apply]
      rfl
    rw [e]
    refine (cs_quad_le hW.1 hFd hpW y y').trans ((hFb p hpW 2 (by simp)).trans ?_)
    have h1 : V ^ A₁ ≤ V ^ (A₁ + 1) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have : 0 ≤ V ^ A₁ := by positivity
    nlinarith
  · have hdiag : ∀ y a b, a ≠ b →
        noiseM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν) ν₀) p y a b = 0 := by
      intro y a b hab
      simp [noiseM, noiseCoef, comparisonNode_fn, Matrix.diagonal_apply_ne _ hab]
    have hop := cs_diag_bracket hdiag hfn
    have h := hfin (mul_nonneg hC2.le hε) hop
    rw [mul_div_cancel_left₀ _ hC2.ne'] at h
    rw [(cs_bracket hc0.ne' _).1]
    simp only [← hBN]
    exact h
  · have h := hfin (mul_nonneg hC2.le hb₂) hQ1
    rw [mul_div_cancel_left₀ _ hC2.ne'] at h
    rw [(cs_bracket hc0.ne' _).1]
    simp only [← hBN]
    exact h
  · have h := hfin (mul_nonneg hC2.le hb₂) hQ2
    rw [mul_div_cancel_left₀ _ hC2.ne'] at h
    rw [(cs_bracket hc0.ne' _).2]
    simp only [← hBN]
    exact h
  · have h := hKW r hr W hWT hWW
    change LoewnerLe (g.stepVarN γ j • ∑ y,
      (W * (B (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W) *
        (W * (B (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W)) _
    rw [cs_bracketK hc0.ne' W]
    simp only [← hBN]
    refine cs_loewner_scale h hvβ ?_
    have := mul_le_mul_of_nonneg_right hvβΔ (mul_nonneg hC2.le (add_nonneg hb₂ hm12))
    linarith

end Anderson2D.Evol
