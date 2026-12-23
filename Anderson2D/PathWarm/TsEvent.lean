module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The stopped trial processes, the success event and the stop

The stopped good node and the stopped coefficients of a trial run of §19.2, the success event
of Proposition 15 [ts:clean] with the flow (19.4) [ts:flow] and the widths (19.5) [ts:width],
and the first node at which a trial leaves its node conditions.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Measurability and one-step helpers -/

/-! ### Derivatives as limits of measurable difference quotients -/

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
theorem tsEvent_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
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
theorem tsEvent_meas_fderiv2 {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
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
    tsEvent_meas_fderiv hS v (fun t => hf c t) fun ω hω => hd ω hω _ (by simpa using hcu)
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
theorem tsEvent_meas_inv {α : Type*} [MeasurableSpace α]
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
theorem tsEvent_meas_invR {α : Type*} [MeasurableSpace α]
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
theorem tsEvent_clData_measurable (E γ Y : ℝ) :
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
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (tsEvent_meas_inv hP.measurable)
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
theorem tsEvent_obs_measurable (E γ Y : ℝ) {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X ∈ comparisonNode_obs) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => X (clData E γ Y q.1 q.2) := by
  obtain ⟨hG, hβ, hν, hL⟩ := tsEvent_clData_measurable (l := l) E γ Y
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
    exact Complex.measurable_ofReal.comp ((tsEvent_meas_invR hS).eval_matrix.sub measurable_const)

/-- A tracked quantity along the continuation step is a Borel function of the state and the
previous root. -/
theorem tsEvent_fn_measurable (E γ Y ρ : ℝ) {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X ∈ comparisonNode_obs) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      comparisonNode_fn E γ Y ρ X q.2 q.1 :=
  (tsEvent_obs_measurable E γ Y hX).comp (measurable_fst.prodMk (contStep_measurable E γ ρ).2)

/-- The node conditions of a trial and of the original variance form Borel sets of states and
roots. -/
theorem tsEvent_margin_measurable (E 𝔪 cg : ℝ) (m : ℂ) :
    MeasurableSet {q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) | tsMargin E 𝔪 cg m q.1 q.2} ∧
    MeasurableSet {q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) |
      comparisonNode_margin E 𝔪 cg m q.1 q.2} := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  obtain ⟨hG, hβ, hν, hL⟩ := tsEvent_clData_measurable (l := l) E (1 / 𝔪) m.im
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
      · exact (tsEvent_meas_inv hP.measurable).eval_matrix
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
      refine continuous_mul.measurable2 ?_ (tsEvent_meas_inv ?_)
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
    refine Measurable.sub (Measurable.eval_matrix (tsEvent_meas_invR ?_)) measurable_const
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
  refine ⟨?_, ?_⟩
  · simp only [tsMargin]
    exact measurableSet_setOfPred.mpr (h1.and (h2.and h3))
  · simp only [comparisonNode_margin]
    refine measurableSet_setOfPred.mpr (h1.and (h2.and (h3.and ((h45 _ _ (hsm _ (hrefL _)) hL).and
      (h45 _ _ hL (hsm _ (hrefL _)))))))

section Grid

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
theorem tsEvent_gridX_measurable (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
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
end Grid

section Nodes

variable {n : ℕ}

/-- The node time at `k` is a node time of the grid, `s_{min(k, n)}`. -/
theorem tsEvent_time_eq (g : GridNodes n) {k : ℕ} (hk : k < n) :
    gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
  simp only [gridTime]
  congr 1
  ext
  simp [min_eq_left hk.le]

/-- Node times increase along `ℕ`. -/
theorem tsEvent_time_mono (g : GridNodes n) {j k : ℕ} (hjk : j ≤ k) :
    gridTime g j ≤ gridTime g k := by
  simp only [gridTime]
  refine g.strictMono.monotone ?_
  rw [Fin.mk_le_mk]
  exact min_le_min_right n hjk

/-- Node times are nonnegative. -/
theorem tsEvent_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := tsEvent_time_mono g (Nat.zero_le k)
  simp only [gridTime, Nat.zero_min] at h
  rw [← g.time_zero]
  exact h

/-- Node times are at most the last node time. -/
theorem tsEvent_time_le (g : GridNodes n) (k : ℕ) : gridTime g k ≤ g.time (Fin.last n) := by
  simp only [gridTime]
  exact g.strictMono.monotone (Fin.le_last _)

/-- The step variance at node `k`: `0 ≤ v_k ≤ β_kΔs_k` and `β_kΔs_k − v_k ≤ β_kΔs_k²/2`, with
`β_k = γe^{−s_k}` and `Δs_k = s_{k+1} − s_k`; for `k ≥ n` both `v_k` and `Δs_k` vanish. -/
theorem tsEvent_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ∧
      remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) - g.stepVarN γ k ≤
        remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ^ 2 / 2 := by
  by_cases hk : k < n
  · have hv : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := by simp [GridNodes.stepVarN, hk]
    have hd := gridTime_succ_sub g ⟨k, hk⟩
    have he := tsEvent_time_eq g hk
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
theorem tsEvent_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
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
theorem tsEvent_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- `V = l² ≥ 1`. -/
theorem tsEvent_V1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
  one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
theorem tsEvent_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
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
theorem tsEvent_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} {r : ℝ}
    (hF : ContDiffOn ℝ 3 F {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}) {Z : Site l → ℝ}
    (hZ : ‖Z - p.1‖ < r) : ContDiffAt ℝ 3 (fun Z' => F (Z', p.2)) Z := by
  have hW := (tsEvent_W p r).1
  have hmem : (Z, p.2) ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
    simpa using hZ
  exact (hF.contDiffAt (hW.mem_nhds hmem)).comp Z (contDiffAt_id.prodMk contDiffAt_const)

section Affine

variable {F' G' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
theorem tsEvent_iFD_affine (L : F' →L[ℝ] G') (c : G') {X : G' → H'} {W : Set G'}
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
theorem tsEvent_quad_le {F : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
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
  rw [e, tsEvent_iFD_affine _ _ hW hF (by rw [hx]; exact hp) (by norm_num),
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
theorem tsEvent_op_smul {M : Matrix (Site l) (Site l) ℂ} {t c : ℝ} (h : OpNormLe M t)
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
theorem tsEvent_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))

/-- A diagonal matrix with entries at most `t` in modulus has operator norm at most `t`. -/
theorem tsEvent_op_diag {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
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
theorem tsEvent_off_nonneg (f : Site l → ℝ) :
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
theorem tsEvent_loewner_scale {A : Matrix (Site l) (Site l) ℝ} {k t K : ℝ}
    (h : LoewnerLe A (k • offConst)) (ht : 0 ≤ t) (htk : t * k ≤ K) :
    LoewnerLe (t • A) (K • offConst) := by
  intro f
  have h1 := h f
  have h0 := tsEvent_off_nonneg f
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
  calc t * (f ⬝ᵥ (A *ᵥ f)) ≤ t * (k * (f ⬝ᵥ (offConst *ᵥ f))) := mul_le_mul_of_nonneg_left h1 ht
    _ = (t * k) * (f ⬝ᵥ (offConst *ᵥ f)) := by ring
    _ ≤ K * (f ⬝ᵥ (offConst *ᵥ f)) := mul_le_mul_of_nonneg_right htk h0

/-- The two brackets of coefficients `B_y` against those of `cB_y`, `c ≠ 0` real. -/
theorem tsEvent_bracket {c v : ℝ} (hc : c ≠ 0) (B : Site l → Matrix (Site l) (Site l) ℂ) :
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
theorem tsEvent_bracketK {c v : ℝ} (hc : c ≠ 0) (W : Matrix (Site l) (Site l) ℝ)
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
theorem tsEvent_diag_bracket {N : Site l → Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (hd : ∀ y a b, a ≠ b → N y a b = 0) (h : ∀ a, ∑ y, ‖N y a a‖ ^ 2 ≤ t) :
    OpNormLe (∑ y, (N y)ᴴ * N y) t := by
  have hcol : ∀ y a b, ((N y)ᴴ * N y) a b = star (N y a a) * N y a b := by
    intro y a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rfl
    · intro k _ hk
      rw [conjTranspose_apply, hd y k a hk, star_zero, zero_mul]
    · simp
  refine tsEvent_op_diag (fun a b hab => ?_) fun a => ?_
  · rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [hcol, hd y a b hab, mul_zero]
  · rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (h a))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcol, norm_mul, norm_star, sq]

/-- `ε = J₀/K ≥ 0` for the data of §13 with `γ, Y ≥ 0`. -/
theorem tsEvent_eps_nonneg {E γ Y : ℝ} (hγ : 0 ≤ γ) (hY : 0 ≤ Y) (p : (Site l → ℝ) × ℝ)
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

/-- The tracked quantities of a trial are among those of the original variance. -/
theorem tsEvent_obs_sub {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X ∈ tsNodeObs (l := l)) : X ∈ comparisonNode_obs (l := l) := by
  simp only [tsNodeObs, comparisonNode_obs, Set.mem_insert_iff, Set.mem_singleton_iff] at hX ⊢
  rcases hX with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- The node conditions of the original variance contain those of a trial. -/
theorem tsEvent_margin_ts {E 𝔪 cg : ℝ} {m : ℂ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : comparisonNode_margin E 𝔪 cg m p ν₀) : tsMargin E 𝔪 cg m p ν₀ :=
  ⟨h.1, h.2.1, h.2.2.1⟩

section Stopped

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The first-order coefficient of a tracked quantity along the continuation step, taken on a
set of the past at `j` where the quantity is `C³` on the step ball and `0` elsewhere, is
measurable for the past at `j`. -/
theorem tsEvent_lin_meas (E γ Y ρ : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ)
    {X : RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ comparisonNode_obs (l := l))
    {S : Set (GridSpace (Site l) n Ωs)} (hS : MeasurableSet[gridPast j] S) {r : ℝ} (hr : 0 < r)
    (hcs : ∀ ω ∈ S, ∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ X
      ((rootPath E γ ρ m g ω j).getD 0) q a b)
      {q | ‖q.1 - (gridX g γ j ω, gridTime g j).1‖ +
        |q.2 - (gridX g γ j ω, gridTime g j).2| < r}) (y : Site l) (a b : Site l) :
    Measurable[gridPast j] (S.indicator fun ω => fderiv ℝ (fun Z => comparisonNode_fn E γ Y ρ X
      ((rootPath E γ ρ m g ω j).getD 0) (Z, gridTime g j) a b) (gridX g γ j ω)
      (Pi.single y 1)) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g γ j ω) :=
    tsEvent_gridX_measurable g _ le_rfl
  obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E γ ρ m g j
  have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E γ ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  have hfm : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => comparisonNode_fn E γ Y ρ X
        ((rootPath E γ ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
    fun z hz => ((tsEvent_fn_measurable E γ Y ρ hX).comp (hpν z hz)).eval_matrix
  refine tsEvent_meas_fderiv hS _ (fun t => hfm _ (hZ.add measurable_const)) fun ω hω => ?_
  exact (tsEvent_slice (hcs ω hω a b) (by simpa using hr)).differentiableAt (by norm_num)

/-- The second-order coefficient of a tracked quantity along the continuation step, taken on a
set of the past at `j` where the quantity is `C³` on the step ball and `0` elsewhere, is
measurable for the past at `j`. -/
theorem tsEvent_quad_meas (E γ Y ρ : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ)
    {X : RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ comparisonNode_obs (l := l))
    {S : Set (GridSpace (Site l) n Ωs)} (hS : MeasurableSet[gridPast j] S) {r : ℝ} (hr : 0 < r)
    (hcs : ∀ ω ∈ S, ∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ Y ρ X
      ((rootPath E γ ρ m g ω j).getD 0) q a b)
      {q | ‖q.1 - (gridX g γ j ω, gridTime g j).1‖ +
        |q.2 - (gridX g γ j ω, gridTime g j).2| < r}) (a b y y' : Site l) :
    Measurable[gridPast j] (S.indicator fun ω => iteratedFDeriv ℝ 2
      (fun Z => comparisonNode_fn E γ Y ρ X ((rootPath E γ ρ m g ω j).getD 0)
        (Z, gridTime g j) a b) (gridX g γ j ω) ![Pi.single y 1, Pi.single y' 1]) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g γ j ω) :=
    tsEvent_gridX_measurable g _ le_rfl
  obtain ⟨-, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E γ ρ m g j
  have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E γ ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  have hfm : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => comparisonNode_fn E γ Y ρ X
        ((rootPath E γ ρ m g ω j).getD 0) (z ω, gridTime g j) a b) :=
    fun z hz => ((tsEvent_fn_measurable E γ Y ρ hX).comp (hpν z hz)).eval_matrix
  refine tsEvent_meas_fderiv2 hS _ _ hr
    (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
    (fun ω hω z hz => (tsEvent_slice (hcs ω hω a b) hz).differentiableAt (by norm_num))
    fun ω hω => ?_
  exact ((tsEvent_slice (hcs ω hω a b) (by simpa using hr)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)

end Stopped

section Data

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The product of two measurable matrix families is measurable. -/
theorem tsEvent_mul_meas {A B : Ω → Matrix (Site l) (Site l) ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun ω => A ω * B ω := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => hA.eval_matrix.mul hB.eval_matrix

/-- A matrix family applied to a vector family is measurable. -/
theorem tsEvent_mulVec_meas {A : Ω → Matrix (Site l) (Site l) ℂ} {x : Ω → Site l → ℂ}
    (hA : Measurable A) (hx : Measurable x) : Measurable fun ω => A ω *ᵥ x ω := by
  refine measurable_pi_iff.mpr fun a => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ =>
    (hA.eval_matrix).mul ((measurable_pi_apply k).comp hx)

/-- The diagonal matrix of a measurable vector family is measurable. -/
theorem tsEvent_diag_meas {x : Ω → Site l → ℂ} (hx : Measurable x) :
    Measurable fun ω => (diagonal (x ω) : Matrix (Site l) (Site l) ℂ) :=
  (continuous_id.matrix_diagonal).measurable.comp hx

/-- The inverse of a measurable matrix family is measurable. -/
theorem tsEvent_inv_meas {M : Ω → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) :
    Measurable fun ω => (M ω)⁻¹ := by
  have hdet : ∀ {N : Ω → Matrix (Site l) (Site l) ℂ}, (∀ i j, Measurable fun a => N a i j) →
      Measurable fun a => (N a).det := fun hN => by
    simp_rw [Matrix.det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_prod _ fun i _ => hN _ _).const_mul _
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (hdet fun _ _ => hM.eval_matrix).inv.mul (hdet fun k l' => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [h, ite_false]
    exact hM.eval_matrix

/-- The Hilbert operator norm is Borel. -/
theorem tsEvent_opNormLe_closed (t : ℝ) :
    IsClosed {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := by
  have e : {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} =
      ⋂ x : Site l → ℂ, {M | ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext M
    simp [OpNormLe]
  rw [e]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  have : Continuous fun M : Matrix (Site l) (Site l) ℂ => M *ᵥ x :=
    Continuous.matrix_mulVec continuous_id continuous_const
  fun_prop


/-- The data of a family of states: fixed `𝔪` and `β`, measurable resolvent and field. -/
structure TsEvent_DatOK {Ω : Type*} [MeasurableSpace Ω] (d : Ω → RespData l) (m₀ β₀ : ℝ) :
    Prop where
  /-- The mass scale is constant. -/
  m : ∀ ω, (d ω).m = m₀
  /-- The width is constant. -/
  β : ∀ ω, (d ω).β = β₀
  /-- The resolvent is measurable. -/
  G : Measurable fun ω => (d ω).G
  /-- The field is measurable. -/
  ν : Measurable fun ω => (d ω).ν

section Resp

variable {d : Ω → RespData l} {m₀ β₀ : ℝ}

theorem tsEvent_y (h : TsEvent_DatOK d m₀ β₀) (a : Site l) :
    Measurable fun ω => (d ω).y a := by
  simp only [RespData.y]
  exact Complex.measurable_im.comp ((measurable_pi_apply a).comp h.ν)

theorem tsEvent_mass (h : TsEvent_DatOK d m₀ β₀) (a : Site l) :
    Measurable fun ω => (d ω).mass a := by
  have := tsEvent_y h a
  simp only [RespData.mass, RespData.h, h.m, h.β]
  fun_prop

theorem tsEvent_C (h : TsEvent_DatOK d m₀ β₀) (a b : Site l) :
    Measurable fun ω => (d ω).C a b := by
  have e1 := tsEvent_y h a
  have e2 := tsEvent_y h b
  have e3 : Measurable fun ω => (d ω).G a b := h.G.eval_matrix
  simp only [RespData.C, of_apply, h.β]
  have := Real.continuous_sqrt.measurable.comp e1
  have := Real.continuous_sqrt.measurable.comp e2
  fun_prop

theorem tsEvent_D (h : TsEvent_DatOK d m₀ β₀) (a b : Site l) :
    Measurable fun ω => (d ω).D a b := by
  have := tsEvent_C h a b
  have := tsEvent_mass h a
  have := tsEvent_mass h b
  simp only [RespData.D, h.m]
  fun_prop

theorem tsEvent_P (h : TsEvent_DatOK d m₀ β₀) (a b : Site l) :
    Measurable fun ω => (d ω).P a b := by
  have := tsEvent_D h a b
  have := tsEvent_mass h b
  simp only [RespData.P]
  fun_prop

theorem tsEvent_J (h : TsEvent_DatOK d m₀ β₀) (k : ℕ) : Measurable fun ω => (d ω).J k := by
  simp only [RespData.J]
  refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
  have h1 := tsEvent_mass h b
  have h2 := tsEvent_D h a b
  have h3 : Measurable fun ω => (d ω).rho a b := by
    simp only [RespData.rho, RespData.h, h.m, h.β]
    exact measurable_const
  exact (h1.mul (h3.pow_const _)).mul (h2.pow_const 2)

theorem tsEvent_Lap (h : TsEvent_DatOK d m₀ β₀) : Measurable fun ω => (d ω).Lap := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  simp only [RespData.Lap]
  have h1 : Measurable fun ω => (diagonal (d ω).mass : Matrix (Site l) (Site l) ℝ) :=
    (continuous_id.matrix_diagonal).measurable.comp (measurable_pi_iff.mpr (tsEvent_mass h))
  have h2 : Measurable fun ω => (of ((d ω).T0) : Matrix (Site l) (Site l) ℝ) := by
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
    have := tsEvent_C h a b
    simp only [of_apply, RespData.T0, h.m]
    fun_prop
  exact continuous_sub.measurable2 h1 h2

theorem tsEvent_Q (h : TsEvent_DatOK d m₀ β₀) :
    Measurable fun ω => analyticQ (d ω).G (d ω).β := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have e3 : Measurable fun ω => (d ω).G a b := h.G.eval_matrix
  simp only [analyticQ, of_apply, h.β]
  fun_prop

theorem tsEvent_Qd (h : TsEvent_DatOK d m₀ β₀) : Measurable fun ω => (d ω).Qd := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have e3 : Measurable fun ω => (d ω).G a b := h.G.eval_matrix
  have := tsEvent_y h a
  have := tsEvent_y h b
  simp only [RespData.Qd, of_apply, h.β]
  fun_prop

theorem tsEvent_S (h : TsEvent_DatOK d m₀ β₀) : Measurable fun ω => (d ω).S := by
  simp only [RespData.S]
  have h1 : Measurable fun ω => (1 - (d ω).Qd : Matrix (Site l) (Site l) ℂ) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.sub_apply]
    exact measurable_const.sub (tsEvent_Qd h).eval_matrix
  exact tsEvent_inv_meas h1

theorem tsEvent_Zdir (h : TsEvent_DatOK d m₀ β₀) (j : Site l) :
    Measurable fun ω => (d ω).Zdir j := by
  refine measurable_pi_iff.mpr fun a => ?_
  simp only [RespData.Zdir]
  split_ifs with ha
  · have := tsEvent_mass h j
    simp only [h.m]
    fun_prop
  · exact measurable_const

theorem tsEvent_u (h : TsEvent_DatOK d m₀ β₀) (j : Site l) : Measurable fun ω => (d ω).u j := by
  simp only [RespData.u]
  exact (tsEvent_mulVec_meas (tsEvent_mul_meas (tsEvent_S h) (tsEvent_Qd h)) (tsEvent_Zdir h j)).neg

theorem tsEvent_B (h : TsEvent_DatOK d m₀ β₀) : Measurable fun ω => (d ω).B := by
  have hC : Measurable fun ω => (d ω).C := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => tsEvent_C h a b
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply]
  refine Finset.measurable_sum _ fun j _ => ?_
  have hu := tsEvent_diag_meas (tsEvent_u h j)
  have hz := tsEvent_diag_meas (tsEvent_Zdir h j)
  exact (((tsEvent_mul_meas (tsEvent_mul_meas hu hC) hu).eval_matrix).sub
    ((tsEvent_mul_meas (tsEvent_mul_meas hz hC) hu).eval_matrix)).sub
    ((tsEvent_mul_meas (tsEvent_mul_meas hu hC) hz).eval_matrix)

theorem tsEvent_v (h : TsEvent_DatOK d m₀ β₀) : Measurable fun ω => (d ω).v := by
  have hC : Measurable fun ω => (d ω).C := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => tsEvent_C h a b
  have hg : Measurable fun ω => (d ω).gd := by
    refine measurable_pi_iff.mpr fun a => ?_
    have h1 : Measurable fun ω => ((d ω).C * (d ω).B * (d ω).C) a a :=
      (tsEvent_mul_meas (tsEvent_mul_meas hC (tsEvent_B h)) hC).eval_matrix
    have h2 : Measurable fun ω => (((m₀ * (d ω).mass a : ℝ)) : ℂ) :=
      Complex.measurable_ofReal.comp ((tsEvent_mass h a).const_mul m₀)
    have e : (fun ω => (d ω).gd a) = fun ω => ((d ω).C * (d ω).B * (d ω).C) a a /
        (((m₀ * (d ω).mass a : ℝ)) : ℂ) := funext fun ω => by simp only [RespData.gd, h.m]
    rw [e]
    exact h1.div h2
  simp only [RespData.v]
  exact tsEvent_mulVec_meas (tsEvent_S h) hg

theorem tsEvent_Vc (h : TsEvent_DatOK d m₀ β₀) : Measurable fun ω => (d ω).Vc := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [RespData.Vc, Matrix.add_apply]
  exact ((tsEvent_diag_meas (tsEvent_v h)).eval_matrix).add (tsEvent_B h).eval_matrix

end Resp

end Data

/-- The data of a continuation node of a family of states and fields is measurable. -/
theorem tsEvent_clDat_ok {Ω : Type*} [MeasurableSpace Ω] (E γ Y s : ℝ)
    {X : Ω → Site l → ℝ} {ν : Ω → Site l → ℂ} (hX : Measurable X) (hν : Measurable ν) :
    TsEvent_DatOK (fun ω => clData E γ Y (X ω, s) (ν ω)) (1 / (γ * Y)) (Y ^ 2 * remVar γ s) where
  m := fun ω => rfl
  β := fun ω => rfl
  G := by
    have h1 := (tsEvent_clData_measurable (l := l) E γ Y).1
    have h2 : Measurable fun ω => (((X ω, s), ν ω) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
      (hX.prodMk (measurable_const (a := s))).prodMk hν
    have h3 := h1.comp h2
    exact h3
  ν := by
    have h1 := (tsEvent_clData_measurable (l := l) E γ Y).2.2.1
    have h2 : Measurable fun ω => (((X ω, s), ν ω) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
      (hX.prodMk (measurable_const (a := s))).prodMk hν
    have h3 := h1.comp h2
    exact h3

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The node data of a run at node `k`, the diagonal `X_k` and the root `ν_k`, are measurable
for the past at `k`. -/
theorem tsEvent_node_data (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => gridX g γ k ω) ∧
      Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
        (rootPath E γ ρ m g ω k).getD 0) ∧
      MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
        (rootPath E γ ρ m g ω k).isSome = true} := by
  obtain ⟨hS, hV⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E γ ρ m g k
  exact ⟨tsEvent_gridX_measurable g γ le_rfl, hV, hS (measurableSet_singleton true)⟩

end Node

/-! ### The node conditions from the flow (19.4) -/

/-- A power `𝔪^{−a}` with `a ≥ 1/10` is at most `r > 0` for large `𝔪`. -/
theorem tsEvent_small (r : ℝ) (hr : 0 < r) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ 𝔪 : ℝ, M ≤ 𝔪 → ∀ a : ℝ, 0.19 ≤ a → 𝔪 ^ (-a) ≤ r := by
  refine ⟨max 1 ((r⁻¹) ^ (1 / 0.19 : ℝ)), le_max_left _ _, fun 𝔪 h𝔪 a ha => ?_⟩
  have h1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have h2 : (r⁻¹) ^ (1 / 0.19 : ℝ) ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h3 : r⁻¹ ≤ 𝔪 ^ (0.19 : ℝ) := by
    calc r⁻¹ = ((r⁻¹) ^ (1 / 0.19 : ℝ)) ^ (0.19 : ℝ) := by
          rw [← Real.rpow_mul (inv_pos.mpr hr).le]
          norm_num
      _ ≤ 𝔪 ^ (0.19 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have h4 : 𝔪 ^ (0.19 : ℝ) ≤ 𝔪 ^ a := Real.rpow_le_rpow_of_exponent_le h1 ha
  rw [Real.rpow_neg h0.le]
  exact (inv_le_comm₀ (by positivity) hr).mpr (h3.trans h4)

/-- The free gap data of (19.3) [ts:freq] at one size: the two forms of `a₀` bound the
hypotheses of Lemma 3 with constants that depend on the size. -/
theorem tsEvent_freeGap {L : ℕ} [NeZero L] {𝔪 E : ℝ} {m : ℂ} {c C : ℝ} (hc : 0 < c)
    (h𝔪 : 1 ≤ 𝔪) (hY : 0 < m.im) (hO : TsGapOrig L 𝔪 E m c C) (hA : TsGapAux L 𝔪 E m c) :
    ∃ cg Cg : ℝ, 0 < cg ∧ FreeGapHyp L 𝔪 E m cg Cg := by
  set K : ℝ := 𝔪 ^ (0.0001 : ℝ) with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow h𝔪 (by norm_num)
  set Λ : ℝ := Real.log (1 + K ^ 2) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by nlinarith)
  set cg : ℝ := c / ((1 + Λ) * (1 + m.im)) with hcg
  have hcg0 : 0 < cg := by positivity
  have hden : 1 ≤ (1 + Λ) * (1 + m.im) := by nlinarith
  have hcgc : cg ≤ c := div_le_self hc.le hden
  refine ⟨cg, C, hcg0, fun ξ => ?_⟩
  obtain ⟨hq, hp⟩ := hA ξ
  obtain ⟨h1, h2, h3⟩ := hO.1 ξ
  simp only [freeZ] at hq hp h1 h2 h3
  have hzim : 0 < ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im := by
    have : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = (1 / 𝔪) * m.im := by simp
    rw [this]
    have : 0 < 𝔪 := by linarith
    positivity
  set v := freqNorm L ξ / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im with hvdef
  have hv0 : 0 ≤ v := div_nonneg (by simp only [freqNorm]; positivity) hzim.le
  refine ⟨hcgc.trans hq, hcgc.trans hp, h3, fun hv => ?_, fun hv => ?_⟩
  · have hnum : cg * Real.log (1 + v ^ 2) ≤ c * min 1 (v ^ 2) := by
      by_cases hv1 : v ≤ 1
      · have hl : Real.log (1 + v ^ 2) ≤ v ^ 2 := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + v ^ 2 by positivity)
          linarith
        have hm : min 1 (v ^ 2) = v ^ 2 := min_eq_right (by nlinarith)
        rw [hm]
        calc cg * Real.log (1 + v ^ 2) ≤ cg * v ^ 2 := mul_le_mul_of_nonneg_left hl hcg0.le
          _ ≤ c * v ^ 2 := mul_le_mul_of_nonneg_right hcgc (sq_nonneg _)
      · have hv1' : 1 ≤ v := (not_le.mp hv1).le
        have hm : min 1 (v ^ 2) = 1 := min_eq_left (by nlinarith)
        rw [hm]
        have hl : Real.log (1 + v ^ 2) ≤ Λ := by
          refine Real.log_le_log (by positivity) ?_
          have : v ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hv0 hv 2
          linarith
        calc cg * Real.log (1 + v ^ 2) ≤ cg * Λ := mul_le_mul_of_nonneg_left hl hcg0.le
          _ = c * (Λ / ((1 + Λ) * (1 + m.im))) := by rw [hcg]; ring
          _ ≤ c * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hc.le
            rw [div_le_one (by positivity)]
            nlinarith
    exact (div_le_div_of_nonneg_right hnum hY.le).trans h2
  · have hv1 : 1 ≤ v := hK1.trans hv.le
    have hm : min 1 (v ^ 2) = 1 := min_eq_left (by nlinarith)
    rw [hm, mul_one] at h2
    refine le_trans ?_ h2
    rw [le_div_iff₀ hY]
    calc cg * m.im = c * (m.im / ((1 + Λ) * (1 + m.im))) := by rw [hcg]; ring
      _ ≤ c * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        rw [div_le_one (by positivity)]
        nlinarith
      _ = c := mul_one c

section Steps

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A good node `j` of a trial run of §19.2: the continued positive solution succeeds at `j`,
and the node conditions of a trial hold at `(X_j, s_j)`. -/
def tsStep_good (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : Prop :=
  (rootPath E (1 / 𝔪) ρ m g ω j).isSome = true ∧
    tsMargin E 𝔪 cg m (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)

/-- The stopped first-order coefficient of `X` at node `j` of a trial run: `∂_{Z_y}` of `X`
along the continuation step at `(X_j, s_j)` on a good node, `0` otherwise. -/
def tsStep_linProc (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if tsStep_good E 𝔪 cg ρ m g ω j then
    comparisonStep_lin (comparisonNode_fn E (1 / 𝔪) m.im ρ X
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j) y
  else 0

/-- The stopped second-order coefficient of the entry `(a, b)` of `X` at node `j` of a trial
run, on a good node, `0` otherwise. -/
def tsStep_quadProc (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (j : ℕ) (a b : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if tsStep_good E 𝔪 cg ρ m g ω j then
    comparisonStep_quad (comparisonNode_fn E (1 / 𝔪) m.im ρ X
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j) a b
  else 0

end Steps

/-- §19.2 on the grid: the good nodes of a trial and its stopped coefficients of `ν/Y` and `Q`
are measurable for the past; at a size with the rest of (19.3) [ts:freq], so are the good
nodes and the stopped coefficients of all three quantities with the form conditions. -/
theorem tsStep_measurable (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ j : ℕ, MeasurableSet[gridPast j] {ω : GridSpace (Site L) n Ωs |
        tsStep_good E 𝔪' c ρ m g ω j} ∧
      (∀ X ∈ tsNodeObs (l := L),
        (∀ y, Measurable[gridPast j] (tsStep_linProc (Ωs := Ωs) E 𝔪' c ρ m g X j y)) ∧
        ∀ a b, Measurable[gridPast j] (tsStep_quadProc (Ωs := Ωs) E 𝔪' c ρ m g X j a b)) ∧
      (TsGapOrig L 𝔪' E m c C →
        MeasurableSet[gridPast j] {ω : GridSpace (Site L) n Ωs |
          comparisonStep_good E 𝔪' c ρ m g ω j} ∧
        ∀ X ∈ comparisonNode_obs (l := L),
          (∀ y, Measurable[gridPast j] (comparisonStep_linProc (Ωs := Ωs) E 𝔪' c ρ m g X j y)) ∧
          ∀ a b, Measurable[gridPast j]
            (comparisonStep_quadProc (Ωs := Ωs) E 𝔪' c ρ m g X j a b)) := by
  intro hc hC hCL haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  refine ⟨𝔪c, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ hev hl hlC E m hfr n Ωs _ g hT ρ j
  let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site L) n Ωs => gridX g (1 / 𝔪') j ω) :=
    tsEvent_gridX_measurable g _ le_rfl
  obtain ⟨hsome, hν⟩ := rootPath_measurable (l := L) (Ωs := Ωs) E (1 / 𝔪') ρ m g j
  have hpν : ∀ z : GridSpace (Site L) n Ωs → Site L → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪') ρ m g ω j).getD 0) : ((Site L → ℝ) × ℝ) × (Site L → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  obtain ⟨hmT, hmC⟩ := tsEvent_margin_measurable (l := L) E 𝔪' c m
  have hA : MeasurableSet[gridPast j] {ω : GridSpace (Site L) n Ωs |
      (rootPath E (1 / 𝔪') ρ m g ω j).isSome = true} :=
    hsome (measurableSet_singleton true)
  have hV1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := tsEvent_V1
  have hr0 : 0 < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  have hs0 := tsEvent_time_nonneg g j
  have hsT : gridTime g j ≤ Real.log 𝔪 := (tsEvent_time_le g j).trans hT
  refine ⟨hA.inter (hpν _ hZ hmT), fun X hX => ?_, fun hgap => ⟨hA.inter (hpν _ hZ hmC),
    fun X hX => ?_⟩⟩
  · have hXc := tsEvent_obs_sub hX
    have hS : MeasurableSet[gridPast j] {ω : GridSpace (Site L) n Ωs |
        tsStep_good E 𝔪' c ρ m g ω j} := hA.inter (hpν _ hZ hmT)
    have hcs : ∀ ω ∈ {ω : GridSpace (Site L) n Ωs | tsStep_good E 𝔪' c ρ m g ω j}, ∀ a b,
        ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪') m.im ρ X
          ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) q a b)
          {q | ‖q.1 - (gridX g (1 / 𝔪') j ω, gridTime g j).1‖ +
            |q.2 - (gridX g (1 / 𝔪') j ω, gridTime g j).2| < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁)} :=
      fun ω hω a b => ((hcaps 𝔪 h𝔪 𝔪' L hev hl hlC E m hfr (gridX g (1 / 𝔪') j ω, gridTime g j)
        ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) hs0 hsT hω.2).2 X hXc (Or.inl hX) a b).1
    refine ⟨fun y => ?_, fun a b => ?_⟩
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      have e : (fun ω => tsStep_linProc E 𝔪' c ρ m g X j y ω a b) =
          {ω : GridSpace (Site L) n Ωs | tsStep_good E 𝔪' c ρ m g ω j}.indicator
            (fun ω => fderiv ℝ (fun Z => comparisonNode_fn E (1 / 𝔪') m.im ρ X
              ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) (Z, gridTime g j) a b)
              (gridX g (1 / 𝔪') j ω) (Pi.single y 1)) := by
        funext ω
        by_cases h : tsStep_good E 𝔪' c ρ m g ω j
        · rw [Set.indicator_of_mem (show ω ∈ {ω | tsStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [tsStep_linProc, h, ↓reduceIte]
          rfl
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | tsStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [tsStep_linProc, h, ↓reduceIte]
          rfl
      rw [e]
      exact tsEvent_lin_meas E (1 / 𝔪') m.im ρ m g j hXc hS hr0 hcs y a b
    · refine Measurable.of_eval_matrix _ fun y y' => ?_
      have e : (fun ω => tsStep_quadProc E 𝔪' c ρ m g X j a b ω y y') =
          {ω : GridSpace (Site L) n Ωs | tsStep_good E 𝔪' c ρ m g ω j}.indicator
            (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪') m.im ρ X
              ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) (Z, gridTime g j) a b)
              (gridX g (1 / 𝔪') j ω) ![Pi.single y 1, Pi.single y' 1]) := by
        funext ω
        by_cases h : tsStep_good E 𝔪' c ρ m g ω j
        · rw [Set.indicator_of_mem (show ω ∈ {ω | tsStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [tsStep_quadProc, h, ↓reduceIte]
          rfl
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | tsStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [tsStep_quadProc, h, ↓reduceIte]
          rfl
      rw [e]
      exact tsEvent_quad_meas E (1 / 𝔪') m.im ρ m g j hXc hS hr0 hcs a b y y'
  · have hS : MeasurableSet[gridPast j] {ω : GridSpace (Site L) n Ωs |
        comparisonStep_good E 𝔪' c ρ m g ω j} := hA.inter (hpν _ hZ hmC)
    have hcs : ∀ ω ∈ {ω : GridSpace (Site L) n Ωs | comparisonStep_good E 𝔪' c ρ m g ω j},
        ∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪') m.im ρ X
          ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) q a b)
          {q | ‖q.1 - (gridX g (1 / 𝔪') j ω, gridTime g j).1‖ +
            |q.2 - (gridX g (1 / 𝔪') j ω, gridTime g j).2| < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁)} :=
      fun ω hω a b => ((hcaps 𝔪 h𝔪 𝔪' L hev hl hlC E m hfr (gridX g (1 / 𝔪') j ω, gridTime g j)
        ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) hs0 hsT (tsEvent_margin_ts hω.2)).2 X hX
        (Or.inr ⟨hgap, hω.2⟩) a b).1
    refine ⟨fun y => ?_, fun a b => ?_⟩
    · refine Measurable.of_eval_matrix _ fun a b => ?_
      have e : (fun ω => comparisonStep_linProc E 𝔪' c ρ m g X j y ω a b) =
          {ω : GridSpace (Site L) n Ωs | comparisonStep_good E 𝔪' c ρ m g ω j}.indicator
            (fun ω => fderiv ℝ (fun Z => comparisonNode_fn E (1 / 𝔪') m.im ρ X
              ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) (Z, gridTime g j) a b)
              (gridX g (1 / 𝔪') j ω) (Pi.single y 1)) := by
        funext ω
        by_cases h : comparisonStep_good E 𝔪' c ρ m g ω j
        · rw [Set.indicator_of_mem (show ω ∈ {ω | comparisonStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [comparisonStep_linProc, h, ↓reduceIte]
          rfl
        · rw [Set.indicator_of_notMem
            (show ω ∉ {ω | comparisonStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [comparisonStep_linProc, h, ↓reduceIte]
          rfl
      rw [e]
      exact tsEvent_lin_meas E (1 / 𝔪') m.im ρ m g j hX hS hr0 hcs y a b
    · refine Measurable.of_eval_matrix _ fun y y' => ?_
      have e : (fun ω => comparisonStep_quadProc E 𝔪' c ρ m g X j a b ω y y') =
          {ω : GridSpace (Site L) n Ωs | comparisonStep_good E 𝔪' c ρ m g ω j}.indicator
            (fun ω => iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E (1 / 𝔪') m.im ρ X
              ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0) (Z, gridTime g j) a b)
              (gridX g (1 / 𝔪') j ω) ![Pi.single y 1, Pi.single y' 1]) := by
        funext ω
        by_cases h : comparisonStep_good E 𝔪' c ρ m g ω j
        · rw [Set.indicator_of_mem (show ω ∈ {ω | comparisonStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [comparisonStep_quadProc, h, ↓reduceIte]
          rfl
        · rw [Set.indicator_of_notMem
            (show ω ∉ {ω | comparisonStep_good E 𝔪' c ρ m g ω j} from h)]
          simp only [comparisonStep_quadProc, h, ↓reduceIte]
          rfl
      rw [e]
      exact tsEvent_quad_meas E (1 / 𝔪') m.im ρ m g j hX hS hr0 hcs a b y y'

/-- §19.2 on the grid, the one-step caps of a trial: the stopped second-order coefficients of
`ν/Y` and `Q` are at most `C₁V^{A₁}`, the field bracket is `≤ C₂Δs ε` and both `Q` brackets
`≤ C₂Δs b₂`; at a size with the rest of (19.3) [ts:freq], the stopped coefficients of all three
quantities are capped and the `𝒦` bracket of (13.14) [cl:primitive] is
`≤ C₂Δs(b₂ + 𝔪'^{−1/2})Π₀`. -/
theorem tsStep_procCaps (c C CL aρ : ℝ) :
    0 < c → 0 < C → 7 ≤ CL → 19 ≤ aρ →
    ∃ C₁ A₁ C₂ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₂ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    let γ := 1 / 𝔪'
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let d0 := clData E γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    ∀ (ω : GridSpace (Site L) n Ωs) (j : ℕ),
      let d := clData E γ m.im (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)
      let ε := d.J 0 / d.m
      let b₂ := ε ^ (2 / 3 : ℝ) + ε
      let Δs := gridTime g (j + 1) - gridTime g j
      let v : ℂ := (g.stepVarN γ j : ℂ)
      let B := tsStep_linProc (Ωs := Ωs) E 𝔪' c ρ m g
      let BK := comparisonStep_linProc (Ωs := Ωs) E 𝔪' c ρ m g
      (∀ X ∈ tsNodeObs (l := L), ∀ a b y y' : Site L,
        ‖tsStep_quadProc E 𝔪' c ρ m g X j a b ω y y'‖ ≤ C₁ * V ^ A₁) ∧
      OpNormLe (v • ∑ y, (B (fun d => diagonal d.ν) j y ω)ᴴ * B (fun d => diagonal d.ν) j y ω)
        (C₂ * Δs * ε) ∧
      OpNormLe (v • ∑ y, (B (fun d => analyticQ d.G d.β) j y ω)ᴴ *
          B (fun d => analyticQ d.G d.β) j y ω) (C₂ * Δs * b₂) ∧
      OpNormLe (v • ∑ y, B (fun d => analyticQ d.G d.β) j y ω *
          (B (fun d => analyticQ d.G d.β) j y ω)ᴴ) (C₂ * Δs * b₂) ∧
      (TsGapOrig L 𝔪' E m c C →
        (∀ X ∈ comparisonNode_obs (l := L), ∀ a b y y' : Site L,
          ‖comparisonStep_quadProc E 𝔪' c ρ m g X j a b ω y y'‖ ≤ C₁ * V ^ A₁) ∧
        ∀ r : ℝ, gridTime g j ≤ r → ∀ W : Matrix (Site L) (Site L) ℝ, Wᵀ = W →
          W * W = refL d0.Lap c₀ r →
          let BKW : Site L → Matrix (Site L) (Site L) ℝ := fun y =>
            W * (BK (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W
          LoewnerLe (g.stepVarN γ j • ∑ y, BKW y * BKW y)
            ((C₂ * Δs * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ)))) • offConst)) := by
  intro hc hC hCL haρ
  obtain ⟨C₁, A₁, 𝔪c, hC1, hA1, hcaps⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  obtain ⟨C₂, 𝔪d, hC2, hdrift⟩ := tsNode_drift c C CL aρ hc hC hCL haρ
  refine ⟨3 * C₁, A₁ + 1, C₂, max (max 𝔪c 𝔪d) 1, by linarith, by linarith, hC2, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ hev hl hlC E m hfr n Ωs _ g hT γ V ρ d0 c₀ ω j d ε b₂ Δs v B BK
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪'0 : 0 < 𝔪' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hfr.1
  have hγ : 0 < γ := one_div_pos.mpr h𝔪'0
  have hY : 0 < m.im := lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos
    (Defs_one_le_heightFn 𝔪' E))) hfr.2.2.2.2.1.2.1
  have hε : 0 ≤ ε := tsEvent_eps_nonneg hγ.le hY.le _ _
  have hb₂ : 0 ≤ b₂ := add_nonneg (Real.rpow_nonneg hε _) hε
  obtain ⟨hv0, hvle, -⟩ := tsEvent_stepVar g hγ.le j
  have hΔs : 0 ≤ Δs := sub_nonneg.mpr (tsEvent_time_mono g (Nat.le_succ j))
  have hV1 : 1 ≤ V := tsEvent_V1
  have hcap0 : 0 ≤ 3 * C₁ * V ^ (A₁ + 1) := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hm12 : 0 ≤ 𝔪' ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h𝔪'0.le _
  have hK0 : 0 ≤ C₂ * Δs * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ))) := by
    have := hC2.le
    positivity
  have hop0 : ∀ t : ℝ, 0 ≤ t → OpNormLe (0 : Matrix (Site L) (Site L) ℂ) t := fun t ht x => by
    simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  have hs0 : 0 ≤ gridTime g j := tsEvent_time_nonneg g j
  have hsT : gridTime g j ≤ Real.log 𝔪 := (tsEvent_time_le g j).trans hT
  set p : (Site L → ℝ) × ℝ := (gridX g γ j ω, gridTime g j) with hp
  set ν₀ := (rootPath E γ ρ m g ω j).getD 0 with hν₀
  set β := remVar γ p.2 with hβdef
  have hβ : 0 < β := mul_pos hγ (Real.exp_pos _)
  set cc := Real.sqrt β with hcdef
  have hc0 : 0 < cc := Real.sqrt_pos.mpr hβ
  have hcc : cc ^ 2 = β := Real.sq_sqrt hβ.le
  have hvβ : 0 ≤ g.stepVarN γ j / cc ^ 2 := by
    rw [hcc]
    exact div_nonneg hv0 hβ.le
  have hvβΔ : g.stepVarN γ j / cc ^ 2 ≤ Δs := by
    rw [hcc, div_le_iff₀ hβ]
    linarith
  have hfin : ∀ {M : Matrix (Site L) (Site L) ℂ} {t : ℝ}, 0 ≤ t → OpNormLe M t →
      OpNormLe (((g.stepVarN γ j / cc ^ 2 : ℝ) : ℂ) • M) (C₂ * Δs * (t / C₂)) := by
    intro M t ht h
    refine tsEvent_op_mono (mul_nonneg hvβ ht) ?_ (tsEvent_op_smul h hvβ)
    have e : C₂ * Δs * (t / C₂) = Δs * t := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hvβΔ ht
  have hW := tsEvent_W p (1 / C₁ * V ^ (-A₁))
  have hpW : p ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)} := by
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    have : 0 < C₁ := by linarith
    positivity
  have hquad : ∀ X ∈ comparisonNode_obs (l := L), ∀ a b y y' : Site L,
      (∀ a b, ContDiffOn ℝ 3 (fun q => comparisonNode_fn E γ m.im ρ X ν₀ q a b)
        {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)} ∧
        ∀ q ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)},
          ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (fun q' => comparisonNode_fn E γ m.im ρ X ν₀
            q' a b) q‖ ≤ C₁ * V ^ A₁) →
      ‖iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E γ m.im ρ X ν₀ (Z, p.2) a b) p.1
          ![Pi.single y 1, Pi.single y' 1]‖ ≤ 3 * C₁ * V ^ (A₁ + 1) := by
    intro X hX a b y y' hcX
    obtain ⟨hFd, hFb⟩ := hcX a b
    refine (tsEvent_quad_le hW.1 hFd hpW y y').trans ((hFb p hpW 2 (by simp)).trans ?_)
    have h1 : V ^ A₁ ≤ V ^ (A₁ + 1) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have : 0 ≤ V ^ A₁ := by positivity
    nlinarith
  have hcmp : TsGapOrig L 𝔪' E m c C →
      (∀ X ∈ comparisonNode_obs (l := L), ∀ a b y y' : Site L,
        ‖comparisonStep_quadProc E 𝔪' c ρ m g X j a b ω y y'‖ ≤ 3 * C₁ * V ^ (A₁ + 1)) ∧
      ∀ r : ℝ, gridTime g j ≤ r → ∀ W : Matrix (Site L) (Site L) ℝ, Wᵀ = W →
        W * W = refL d0.Lap c₀ r →
        LoewnerLe (g.stepVarN γ j • ∑ y,
          (W * (BK (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W) *
          (W * (BK (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W))
          ((C₂ * Δs * (b₂ + 𝔪' ^ (-(1 / 2 : ℝ)))) • offConst) := by
    intro hgap
    by_cases hgood : comparisonStep_good E 𝔪' c ρ m g ω j
    swap
    · have hB0 : ∀ X y, BK X j y ω = 0 := fun X y => by
        simp only [BK, comparisonStep_linProc, hgood, ↓reduceIte]
      have hQ0 : ∀ X a b, comparisonStep_quadProc E 𝔪' c ρ m g X j a b ω = 0 := fun X a b => by
        simp only [comparisonStep_quadProc, hgood, ↓reduceIte]
      refine ⟨fun X _ a b y y' => ?_, fun r _ W _ _ => ?_⟩
      · rw [hQ0]
        simpa using hcap0
      · intro f
        simp only [hB0, Matrix.map_zero, Complex.zero_re, Matrix.mul_zero, Matrix.zero_mul,
          Finset.sum_const_zero, smul_zero, Matrix.zero_mulVec, dotProduct_zero,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg hK0 (tsEvent_off_nonneg f)
    have hmargC : comparisonNode_margin E 𝔪' c m p ν₀ := hgood.2
    have hmarg : tsMargin E 𝔪' c m p ν₀ := tsEvent_margin_ts hmargC
    obtain ⟨-, -, -, -, -, hKfull⟩ :=
      hdrift 𝔪 h𝔪d 𝔪' L hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
    obtain ⟨-, -, hKW⟩ := hKfull hgap hmargC
    have hBN : ∀ X y, noiseM γ (comparisonNode_fn E γ m.im ρ X ν₀) p y =
        ((cc : ℝ) : ℂ) • BK X j y ω := by
      intro X y
      ext a b
      simp only [BK, comparisonStep_linProc, hgood, ↓reduceIte, noiseM, noiseCoef,
        comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    refine ⟨fun X hX a b y y' => ?_, fun r hr W hWT hWW => ?_⟩
    · have e : comparisonStep_quadProc E 𝔪' c ρ m g X j a b ω y y' =
          iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E γ m.im ρ X ν₀ (Z, p.2) a b) p.1
            ![Pi.single y 1, Pi.single y' 1] := by
        simp only [comparisonStep_quadProc, hgood, ↓reduceIte, comparisonStep_quad, of_apply]
        rfl
      rw [e]
      exact hquad X hX a b y y'
        (fun a b => (hcaps 𝔪 h𝔪c 𝔪' L hev hl hlC E m hfr p ν₀ hs0 hsT hmarg).2 X hX
          (Or.inr ⟨hgap, hmargC⟩) a b)
    · have h := hKW r hr W hWT hWW
      change LoewnerLe (g.stepVarN γ j • ∑ y,
        (W * (BK (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W) *
          (W * (BK (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re * W))
        _
      rw [tsEvent_bracketK hc0.ne' W]
      simp only [← hBN]
      refine tsEvent_loewner_scale h hvβ ?_
      have := mul_le_mul_of_nonneg_right hvβΔ (mul_nonneg hC2.le (add_nonneg hb₂ hm12))
      linarith
  by_cases hgood : tsStep_good E 𝔪' c ρ m g ω j
  swap
  · have hB0 : ∀ X y, B X j y ω = 0 := fun X y => by
      simp only [B, tsStep_linProc, hgood, ↓reduceIte]
    have hQ0 : ∀ X a b, tsStep_quadProc E 𝔪' c ρ m g X j a b ω = 0 := fun X a b => by
      simp only [tsStep_quadProc, hgood, ↓reduceIte]
    refine ⟨fun X _ a b y y' => ?_, ?_, ?_, ?_, hcmp⟩
    · rw [hQ0]
      simpa using hcap0
    · simpa only [hB0, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]
        using hop0 _ (by have := hC2.le; positivity)
    · simpa only [hB0, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]
        using hop0 _ (by have := hC2.le; positivity)
    · simpa only [hB0, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, smul_zero]
        using hop0 _ (by have := hC2.le; positivity)
  have hmarg : tsMargin E 𝔪' c m p ν₀ := hgood.2
  obtain ⟨-, hfn, -, hQ1, hQ2, -⟩ :=
    hdrift 𝔪 h𝔪d 𝔪' L hev hl hlC E m hfr p ν₀ hs0 hsT hmarg
  have hBN : ∀ X y, noiseM γ (comparisonNode_fn E γ m.im ρ X ν₀) p y =
      ((cc : ℝ) : ℂ) • B X j y ω := by
    intro X y
    ext a b
    simp only [B, tsStep_linProc, hgood, ↓reduceIte, noiseM, noiseCoef,
      comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  refine ⟨fun X hX a b y y' => ?_, ?_, ?_, ?_, hcmp⟩
  · have e : tsStep_quadProc E 𝔪' c ρ m g X j a b ω y y' =
        iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E γ m.im ρ X ν₀ (Z, p.2) a b) p.1
          ![Pi.single y 1, Pi.single y' 1] := by
      simp only [tsStep_quadProc, hgood, ↓reduceIte, comparisonStep_quad, of_apply]
      rfl
    rw [e]
    exact hquad X (tsEvent_obs_sub hX) a b y y'
      (fun a b => (hcaps 𝔪 h𝔪c 𝔪' L hev hl hlC E m hfr p ν₀ hs0 hsT hmarg).2 X
        (tsEvent_obs_sub hX) (Or.inl hX) a b)
  · have hdiag : ∀ y a b, a ≠ b →
        noiseM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν) ν₀) p y a b = 0 := by
      intro y a b hab
      simp [noiseM, noiseCoef, comparisonNode_fn, Matrix.diagonal_apply_ne _ hab]
    have hop := tsEvent_diag_bracket hdiag hfn
    have h := hfin (mul_nonneg hC2.le hε) hop
    rw [mul_div_cancel_left₀ _ hC2.ne'] at h
    rw [(tsEvent_bracket hc0.ne' _).1]
    simp only [← hBN]
    exact h
  · have h := hfin (mul_nonneg hC2.le hb₂) hQ1
    rw [mul_div_cancel_left₀ _ hC2.ne'] at h
    rw [(tsEvent_bracket hc0.ne' _).1]
    simp only [← hBN]
    exact h
  · have h := hfin (mul_nonneg hC2.le hb₂) hQ2
    rw [mul_div_cancel_left₀ _ hC2.ne'] at h
    rw [(tsEvent_bracket hc0.ne' _).2]
    simp only [← hBN]
    exact h

/-- The Hilbert operator norm is nonnegative. -/
theorem tsEvent_opNorm_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ h => h.1

/-- `opNorm M ≤ t` exactly when `‖M‖_{2→2} ≤ t`, for `t ≥ 0`. -/
theorem tsEvent_opNorm_le_iff (M : Matrix (Site l) (Site l) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    opNorm M ≤ t ↔ OpNormLe M t := by
  constructor
  · intro h
    exact lateSteps_opNormLe_mono (opNormLe_opNorm M) (tsEvent_opNorm_nonneg M) h
  · intro h
    exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

/-- The Hilbert operator norm is Borel. -/
theorem tsEvent_opNorm_meas : Measurable (opNorm : Matrix (Site l) (Site l) ℂ → ℝ) := by
  refine measurable_of_Iic fun t => ?_
  by_cases ht : 0 ≤ t
  · have : (opNorm : Matrix (Site l) (Site l) ℂ → ℝ) ⁻¹' Set.Iic t = {M | OpNormLe M t} := by
      ext M
      exact tsEvent_opNorm_le_iff M ht
    rw [this]
    exact (tsEvent_opNormLe_closed t).measurableSet
  · have : (opNorm : Matrix (Site l) (Site l) ℂ → ℝ) ⁻¹' Set.Iic t =
        (∅ : Set (Matrix (Site l) (Site l) ℂ)) := by
      ext M
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp ht) (tsEvent_opNorm_nonneg M)
    rw [this]
    exact MeasurableSet.empty

/-- The supremum norm is nonnegative. -/
theorem tsEvent_supNorm_nonneg (v : Site l → ℂ) : 0 ≤ supNorm v :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- The quantity `b` of Proposition 7 is nonnegative. -/
theorem tsEvent_bQty_nonneg (d : RespData l) : 0 ≤ bQty d :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) (tsEvent_opNorm_nonneg _)) (tsEvent_supNorm_nonneg _)


section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The left Riemann sum `Σ_{k'<k} Δs·b(s_{k'})` of `∫₀^s b`. -/
def bSum (g : GridNodes n) (dk : ℕ → RespData l) (k : ℕ) : ℝ :=
  ∑ k' ∈ Finset.range k, (gridTime g (k' + 1) - gridTime g k') * bQty (dk k')

/-- (19.4) [ts:flow] at one node of time `s`, with the reference state `d₀`, the constant `C_a`
of `‖(I − Q)⁻¹‖ ≲ 1` and the Riemann sum `bInt` of `∫₀^s b`. -/
def TsFlowAt (d d₀ : RespData l) (m : ℂ) (s 𝔪 𝔟 Ca bInt : ℝ) : Prop :=
  let Q := analyticQ d.G d.β
  let c₀ := d₀.β / d₀.m
  d.J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s) ∧ d.J 0 / d.m ≤ 𝔪 ^ (-(0.99 : ℝ)) ∧
    bQty d + bInt + supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 𝔪 ^ (-(0.45 : ℝ)) ∧
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca ∧
    opNorm (Q - refQ (analyticQ d₀.G d₀.β) s) ≤ 𝔪 ^ (-(0.29 : ℝ)) ∧
    LoewnerLe ((1 - 𝔪 ^ (-(0.19 : ℝ))) • refL d₀.Lap c₀ s) d.Lap ∧
    LoewnerLe d.Lap ((1 + 𝔪 ^ (-(0.19 : ℝ))) • refL d₀.Lap c₀ s)

/-- (19.5) [ts:width] at one state, with `𝔟^{−ϑ}` for the `o(1)` and `C_a` for `≲`. -/
def TsWidth (d : RespData l) (𝔪 𝔟 Ca ϑ : ℝ) : Prop :=
  (∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-ϑ)) ∧ MixLe d.mass d.C (𝔪 ^ (0.334 : ℝ)) ∧
    (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (𝔪 ^ (0.445 : ℝ))) ∧
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ Ca) ∧
    ∀ x, (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) (d.Cᴴ * d.C) x x).re ≤ Ca * d.m * d.mass x

/-- The successful first proposal of Proposition 15 [ts:clean] on a grid ending at
`s₀ = d log 𝔟`: the start tests on `[s₀/2, s₀]`; at every node the root continues and (19.4)
[ts:flow] holds; on `[s₀/2, s₀]` the split (13.5) [cl:smooth] and the primitive tests; at the
last node (19.5) [ts:width] and the first line of (14.3) [wa:spatial] with `R^len = 𝔟^d`. -/
def TsGood (E 𝔪 𝔟 ρ Ca ϑ aS bS Csp : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n)
    (Fam : Set (Site l → ℝ)) : Set (GridSpace (Site l) n Ωs) :=
  startTests E 𝔪 𝔟 ρ jmax m g ∩
    {ω |
      let γ := 1 / 𝔪
      let s₀ := dExp * Real.log 𝔟
      let d₀ := clData E γ m.im (0, 0) (fun _ => m)
      let dk : ℕ → RespData l := fun k =>
        clData E γ m.im (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0)
      (∀ k : ℕ, k ≤ n → (rootPath E γ ρ m g ω k).isSome ∧
        TsFlowAt (dk k) d₀ m (gridTime g k) 𝔪 𝔟 Ca (bSum g dk k)) ∧
      (∀ k : ℕ, k ≤ n → s₀ / 2 ≤ gridTime g k →
        SmoothSplit (dk k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))) ∧
      (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ →
        LatePrimTests E γ ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω k₁ k₂) ∧
      TsWidth (dk n) 𝔪 𝔟 Ca ϑ ∧ SpatialFirst (dk n) Fam aS bS (𝔟 ^ dExp) Csp}

/-- The data `(K, β, G, ν/Y)` of §13 at node `k` of a run at size `𝔪` (`0` after a failed
continuation). -/
def tsDk (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    RespData l :=
  clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k) ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)

/-- The stop of §19.2 at node `k` is not reached: the solution continues, the node conditions
of a trial hold, `J ≤ B = 𝔟^{.0032}e^{7s}`, and for the original variance (`orig`) also the
form conditions `(7/8)𝓛̄_s ≼ 𝓛 ≼ (9/8)𝓛̄_s`. -/
def TsNode (orig : Bool) (E 𝔪 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  (rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
    tsMargin E 𝔪 cg m (gridX g (1 / 𝔪) k ω, gridTime g k) ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) ∧
    (tsDk E 𝔪 ρ m g ω k).J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k) ∧
    (orig = true → comparisonNode_margin E 𝔪 cg m (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0))

/-- The stopping index of §19.2: the first node `k ≤ n` at which `TsNode` fails, and `n + 1`
if it holds at every node. -/
def tsNodeStop (orig : Bool) (E 𝔪 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) : ℕ := by
  classical
  exact ((Finset.range (n + 2)).filter fun k =>
    ∀ i : ℕ, i < k → TsNode orig E 𝔪 𝔟 cg ρ m g ω i).sup id

/-- The node conditions of §19.2 at node `k` form an event of the past at `k`. -/
theorem tsEvent_tsNode_meas (orig : Bool) (E 𝔪 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ) :
    MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | TsNode orig E 𝔪 𝔟 cg ρ m g ω k} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  obtain ⟨hZ, hν, hA⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k
  obtain ⟨hmT, hmC⟩ := tsEvent_margin_measurable (l := l) E 𝔪 cg m
  have hq : Measurable (fun ω : GridSpace (Site l) n Ωs =>
      (((gridX g (1 / 𝔪) k ω, gridTime g k), (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) :
        ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    (hZ.prodMk measurable_const).prodMk hν
  have hok := tsEvent_clDat_ok E (1 / 𝔪) m.im (gridTime g k) hZ hν
  have hJ : MeasurableSet {ω : GridSpace (Site l) n Ωs |
      (tsDk E 𝔪 ρ m g ω k).J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k)} :=
    measurableSet_le (tsEvent_J hok 0) measurable_const
  have hO : MeasurableSet {ω : GridSpace (Site l) n Ωs | orig = true →
      comparisonNode_margin E 𝔪 cg m (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)} := by
    cases orig
    · simp
    · convert hq hmC using 1
      ext ω
      simp
  have e : {ω : GridSpace (Site l) n Ωs | TsNode orig E 𝔪 𝔟 cg ρ m g ω k} =
      {ω | (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true} ∩
        ((fun ω : GridSpace (Site l) n Ωs =>
          (((gridX g (1 / 𝔪) k ω, gridTime g k), (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) :
            ((Site l → ℝ) × ℝ) × (Site l → ℂ))) ⁻¹'
          {q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) | tsMargin E 𝔪 cg m q.1 q.2}) ∩
      {ω | (tsDk E 𝔪 ρ m g ω k).J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k)} ∩
      {ω | orig = true → comparisonNode_margin E 𝔪 cg m (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)} := by
    ext ω
    simp only [TsNode, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, and_assoc]
  rw [e]
  exact ((hA.inter (hq hmT)).inter hJ).inter hO

/-- The stop of §19.2 is a stopping index from node `0`; `TsNode` holds before it; it is
`n + 1` when `TsNode` holds at every node. -/
theorem tsNodeStop_isStopIdx (orig : Bool) (E 𝔪 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) :
    IsStopIdx (ι := Site l) 0 (tsNodeStop (Ωs := Ωs) orig E 𝔪 𝔟 cg ρ m g) ∧
      ∀ ω : GridSpace (Site l) n Ωs,
        (∀ k : ℕ, k < tsNodeStop orig E 𝔪 𝔟 cg ρ m g ω → TsNode orig E 𝔪 𝔟 cg ρ m g ω k) ∧
        ((∀ k : ℕ, k ≤ n → TsNode orig E 𝔪 𝔟 cg ρ m g ω k) →
          tsNodeStop orig E 𝔪 𝔟 cg ρ m g ω = n + 1) := by
  classical
  -- `τ ≤ j` exactly when `j ≥ n + 1` or the conditions fail at some node `i ≤ j`
  have hle : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), tsNodeStop orig E 𝔪 𝔟 cg ρ m g ω ≤ j ↔
      (n + 1 ≤ j ∨ ∃ i, i ≤ j ∧ ¬ TsNode orig E 𝔪 𝔟 cg ρ m g ω i) := fun ω j => by
    unfold tsNodeStop
    rw [Finset.sup_le_iff]
    constructor
    · intro h
      by_cases hn : n + 1 ≤ j
      · exact Or.inl hn
      · refine Or.inr ?_
        by_contra hall
        push Not at hall
        have hmem := h (j + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          fun i hi => hall i (by omega)⟩)
        simp only [id] at hmem
        omega
    · intro h k hk
      obtain ⟨hkr, hkP⟩ := Finset.mem_filter.1 hk
      have hkn := Finset.mem_range.1 hkr
      simp only [id]
      rcases h with hn | ⟨i, hij, hi⟩
      · omega
      · by_contra hkj
        exact hi (hkP i (by omega))
  -- the stop is attained
  have hmax : ∀ ω : GridSpace (Site l) n Ωs,
      tsNodeStop orig E 𝔪 𝔟 cg ρ m g ω ∈ (Finset.range (n + 2)).filter
        fun k => ∀ i : ℕ, i < k → TsNode orig E 𝔪 𝔟 cg ρ m g ω i := fun ω => by
    have h0 : 0 ∈ (Finset.range (n + 2)).filter
        fun k => ∀ i : ℕ, i < k → TsNode orig E 𝔪 𝔟 cg ρ m g ω i :=
      Finset.mem_filter.2 ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
    have hst : tsNodeStop orig E 𝔪 𝔟 cg ρ m g ω = k₁ := by
      unfold tsNodeStop
      exact he
    rw [hst]
    exact hk₁
  refine ⟨fun j => ?_, fun ω => ⟨fun k hk => (Finset.mem_filter.1 (hmax ω)).2 k hk,
    fun hall => ?_⟩⟩
  · rw [Nat.zero_add]
    have e : {ω : GridSpace (Site l) n Ωs | tsNodeStop orig E 𝔪 𝔟 cg ρ m g ω ≤ j} =
        {_ω | n + 1 ≤ j} ∪ ⋃ i ∈ Finset.range (j + 1),
          {ω : GridSpace (Site l) n Ωs | TsNode orig E 𝔪 𝔟 cg ρ m g ω i}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
        Set.mem_compl_iff, exists_prop, hle]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
    rw [e]
    refine (MeasurableSet.const _).union (Finset.measurableSet_biUnion _ fun i hi => ?_)
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (gridPast_mono hij _ (tsEvent_tsNode_meas orig E 𝔪 𝔟 cg ρ m g i)).compl
  · have h1 : n + 1 ≤ tsNodeStop orig E 𝔪 𝔟 cg ρ m g ω := by
      unfold tsNodeStop
      exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        fun i hi => hall i (by omega)⟩)
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 (hmax ω)).1
    omega


omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The start tests of the orders below `j_max'` contain those below `j_max ≤ j_max'`. -/
theorem startTests_mono (E 𝔪 𝔟 ρ : ℝ) {jmax jmax' : ℕ} (h : jmax ≤ jmax') (m : ℂ)
    (g : GridNodes n) :
    startTests (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ jmax' m g ⊆ startTests E 𝔪 𝔟 ρ jmax m g := by
  intro ω hω
  simp only [startTests, Set.mem_ofPred_eq] at hω ⊢
  exact ⟨hω.1, fun j hj hlt => hω.2 j hj (lt_of_lt_of_le hlt h)⟩

end Run

/-! ### The node conditions from the flow (19.4) [ts:flow] -/

/-- The Riemann sum of the nonnegative quantity `b` is nonnegative. -/
theorem tsEvent_bSum_nonneg {n : ℕ} (g : GridNodes n) (dk : ℕ → RespData l) (k : ℕ) :
    0 ≤ bSum g dk k := by
  refine Finset.sum_nonneg fun k' _ => mul_nonneg ?_ (tsEvent_bQty_nonneg _)
  have := tsEvent_time_mono g (Nat.le_succ k')
  linarith

/-- `(7/8)A ≼ B` from `(1 − ε)A ≼ B`, `A ≽ 0` and `ε ≤ 1/8`. -/
theorem tsEvent_loewner_lower {A B : Matrix (Site l) (Site l) ℝ} {ε : ℝ}
    (hA : LoewnerLe 0 A) (hε : ε ≤ 1 / 8) (h : LoewnerLe ((1 - ε) • A) B) :
    LoewnerLe ((7 / 8 : ℝ) • A) B := by
  intro f
  have h1 := h f
  have h2 := hA f
  simp only [Matrix.zero_mulVec, dotProduct_zero] at h2
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
  nlinarith

/-- `A ≼ (9/8)B` from `A ≼ (1 + ε)B`, `B ≽ 0` and `ε ≤ 1/8`. -/
theorem tsEvent_loewner_upper {A B : Matrix (Site l) (Site l) ℝ} {ε : ℝ}
    (hB : LoewnerLe 0 B) (hε : ε ≤ 1 / 8) (h : LoewnerLe A ((1 + ε) • B)) :
    LoewnerLe A ((9 / 8 : ℝ) • B) := by
  intro f
  have h1 := h f
  have h2 := hB f
  simp only [Matrix.zero_mulVec, dotProduct_zero] at h2
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
  nlinarith

/-- The node conditions of the original variance from the flow bounds (19.4) [ts:flow] at one
node, once `𝔪^{−.45} ≤ 1/8`, `𝔪^{−.29} ≤ min(1,c)/8`, `𝔪^{−.19} ≤ 1/8` and the reference form
is nonnegative. -/
theorem tsEvent_margin_of_flow {E 𝔪 𝔟 Ca bInt c : ℝ} {m : ℂ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h45 : 𝔪 ^ (-(0.45 : ℝ)) ≤ 1 / 8) (h29 : 𝔪 ^ (-(0.29 : ℝ)) ≤ min 1 c / 8)
    (h19 : 𝔪 ^ (-(0.19 : ℝ)) ≤ 1 / 8) (hbI : 0 ≤ bInt)
    (hroot : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)
    (hflow : TsFlowAt (clData E (1 / 𝔪) m.im p ν₀) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m
      p.2 𝔪 𝔟 Ca bInt)
    (href : LoewnerLe 0 (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2)) :
    comparisonNode_margin E 𝔪 c m p ν₀ := by
  obtain ⟨-, -, h3, -, -, h6, h7, h8⟩ := hflow
  refine ⟨hroot, ?_, ?_, ?_, ?_⟩
  · have := tsEvent_bQty_nonneg (clData E (1 / 𝔪) m.im p ν₀)
    linarith
  · exact lateSteps_opNormLe_mono (opNormLe_opNorm _) (tsEvent_opNorm_nonneg _) (h6.trans h29)
  · exact tsEvent_loewner_lower href h19 h7
  · exact tsEvent_loewner_upper href h19 h8

/-- At a positive root of a node of `TsGood` the continuation succeeds on the step ball, the
tracked quantities `ν/Y`, `Q` and `𝒦` are `C³` there, and the node conditions of the original
variance hold. -/
theorem tsEvent_node_caps (c C CL aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hCL : 7 ≤ CL)
    (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 2 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 → ∀ 𝔟 : ℝ,
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), |E| ≤ 4 → FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ) (Ca bInt : ℝ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
    0 ≤ bInt → IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ →
    TsFlowAt (clData E (1 / 𝔪) m.im p ν₀) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m p.2 𝔪 𝔟
      Ca bInt →
    comparisonNode_margin E 𝔪 c m p ν₀ ∧
    (∀ q ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁)},
      (contStep E (1 / 𝔪) (((L : ℝ) ^ 2) ^ (-aρ)) q ν₀).isSome) ∧
    ∀ X ∈ comparisonNode_obs (l := L), ∀ a b : Site L,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E (1 / 𝔪) m.im (((L : ℝ) ^ 2) ^ (-aρ)) X ν₀ q a b)
        {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁)} := by
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, hcaps⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  obtain ⟨M₁, hM₁, hs1⟩ := tsEvent_small (1 / 8) (by norm_num)
  obtain ⟨M₂, hM₂, hs2⟩ := tsEvent_small (min 1 c / 8) (by positivity)
  refine ⟨C₁, A₁, max (max 𝔪₁ (max M₁ M₂)) 2, hC₁, hA₁, le_max_right _ _,
    fun 𝔪 h𝔪 𝔟 L _ hev hL1 hL2 E m hE hFR hFree p ν₀ Ca bInt hs0 hsT hbI hroot hflow => ?_⟩
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪M1 : M₁ ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪M2 : M₂ ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪))
  have h𝔪2 : 2 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h45 : 𝔪 ^ (-(0.45 : ℝ)) ≤ 1 / 8 := hs1 𝔪 h𝔪M1 0.45 (by norm_num)
  have h19 : 𝔪 ^ (-(0.19 : ℝ)) ≤ 1 / 8 := hs1 𝔪 h𝔪M1 0.19 le_rfl
  have h29 : 𝔪 ^ (-(0.29 : ℝ)) ≤ min 1 c / 8 := hs2 𝔪 h𝔪M2 0.29 (by norm_num)
  have hcube : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 :=
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  obtain ⟨hroot', hAux, -⟩ := hFree.2 𝔪 hcube le_rfl m hFR
  have hframe : TsNodeFrame L 𝔪 𝔪 E m c C := ⟨hcube, le_rfl, hE, hFR, hroot', hAux⟩
  have hY : 0 < m.im := by
    have h := hFR.1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
      zero_mul] at h
    have h' : 0 < (1 / 𝔪) * m.im := by simpa using h
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h'
  obtain ⟨cg, Cg, hcg, hgap⟩ := tsEvent_freeGap hc h𝔪1 hY hFree.1 hAux
  have href := lateSteps_refL_nonneg h𝔪0 hcg hFR hgap hs0
  have hmarg := tsEvent_margin_of_flow h45 h29 h19 hbI hroot hflow href
  obtain ⟨hsome, hcd⟩ := hcaps 𝔪 h𝔪₁ 𝔪 L hev hL1 hL2 E m hframe p ν₀ hs0 hsT
    (tsEvent_margin_ts hmarg)
  exact ⟨hmarg, hsome, fun X hX a b => (hcd X hX (Or.inr ⟨hFree.1, hmarg⟩) a b).1⟩

/-- The Loewner order is a closed relation. -/
theorem tsEvent_loewner_closed :
    IsClosed {M : Matrix (Site l) (Site l) ℝ × Matrix (Site l) (Site l) ℝ | LoewnerLe M.1 M.2} := by
  simp only [LoewnerLe, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_le
    (continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const))
    (continuous_const.dotProduct (continuous_snd.matrix_mulVec continuous_const))

section FlowSet

variable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The sup norm of a measurable field is measurable. -/
theorem tsEvent_supNorm_meas {v : Ω → Site l → ℂ} (hv : Measurable v) :
    Measurable fun ω => supNorm (v ω) := by
  simp only [supNorm]
  exact Measurable.iSup fun x => ((measurable_pi_apply x).comp hv).norm

/-- The quantity `b` of Proposition 7 along a family of states is measurable. -/
theorem tsEvent_bQty_meas (h : TsEvent_DatOK d m₀ β₀) : Measurable fun ω => bQty (d ω) := by
  simp only [bQty]
  have h1 : Measurable fun ω => (d ω).J 0 / (d ω).m := by
    simp only [h.m]
    exact (tsEvent_J h 0).div_const _
  refine ((h1.sqrt).add (tsEvent_opNorm_meas.comp (tsEvent_Vc h))).add
    (tsEvent_supNorm_meas (tsEvent_v h))

/-- (19.4) [ts:flow] at one node is a Borel condition of the node data. -/
theorem tsEvent_flowAt_meas (h : TsEvent_DatOK d m₀ β₀) (d₀ : RespData l) (m : ℂ)
    (s 𝔪 𝔟 Ca : ℝ) {bInt : Ω → ℝ} (hb : Measurable bInt) :
    MeasurableSet {ω | TsFlowAt (d ω) d₀ m s 𝔪 𝔟 Ca (bInt ω)} := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  have hQ := tsEvent_Q h
  have hdet : ∀ {M : Ω → Matrix (Site l) (Site l) ℂ}, Measurable M →
      MeasurableSet {ω | IsUnit (M ω).det} := fun {M} hM => by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_singleton (0 : ℂ)).compl.preimage
      (continuous_id.matrix_det.measurable.comp hM)
  have hQ1 : Measurable fun ω => (1 - analyticQ (d ω).G (d ω).β : Matrix (Site l) (Site l) ℂ) :=
    measurable_const.sub hQ
  have hrefL : Measurable fun (_ : Ω) => refL d₀.Lap (d₀.β / d₀.m) s := measurable_const
  have hlw : ∀ (A B : Ω → Matrix (Site l) (Site l) ℝ), Measurable A → Measurable B →
      MeasurableSet {ω | LoewnerLe (A ω) (B ω)} := fun A B hA hB =>
    (hA.prodMk hB) tsEvent_loewner_closed.measurableSet
  simp only [TsFlowAt, Set.ofPred_and]
  refine (measurableSet_le (tsEvent_J h 0) measurable_const).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter (hdet hQ1)
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))))))
  · have : Measurable fun ω => (d ω).J 0 / (d ω).m := by
      simp only [h.m]
      exact (tsEvent_J h 0).div_const _
    exact measurableSet_le this measurable_const
  · refine measurableSet_le ((((tsEvent_bQty_meas h).add hb).add ?_)) measurable_const
    exact tsEvent_supNorm_meas (v := fun ω => fun x => (d ω).ν x - m / (m.im : ℂ))
      (measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp h.ν).sub_const _)
  · exact (tsEvent_opNormLe_closed Ca).measurableSet.preimage (tsEvent_meas_inv hQ1)
  · refine measurableSet_le (tsEvent_opNorm_meas.comp (hQ.sub_const _)) measurable_const
  · exact hlw _ _ measurable_const (tsEvent_Lap h)
  · exact hlw _ _ (tsEvent_Lap h) measurable_const

end FlowSet

section GoodSet

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The nodes up to `i` continue with a positive root and satisfy (19.4) [ts:flow]. -/
def tsEvent_goodSet (E 𝔪 𝔟 ρ Ca : ℝ) (m : ℂ) (g : GridNodes n) (i : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ k : ℕ, k ≤ i → (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true ∧
    TsFlowAt (tsDk E 𝔪 ρ m g ω k) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m (gridTime g k)
      𝔪 𝔟 Ca (bSum g (tsDk E 𝔪 ρ m g ω) k)}

/-- The node data at node `k ≤ i` is a measurable family for the past at `i`. -/
theorem tsEvent_dk_ok (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) {k i : ℕ} (hki : k ≤ i) :
    @TsEvent_DatOK l _ (GridSpace (Site l) n Ωs) (gridPast i) (fun ω => tsDk E 𝔪 ρ m g ω k)
      (1 / ((1 / 𝔪) * m.im)) (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g k)) := by
  obtain ⟨hZ, hν, -⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k
  exact @tsEvent_clDat_ok l _ (GridSpace (Site l) n Ωs) (gridPast i) E (1 / 𝔪) m.im
    (gridTime g k) _ _
    (hZ.mono (gridPast_mono hki) le_rfl) (hν.mono (gridPast_mono hki) le_rfl)

/-- The set of the first `i` nodes succeeding with (19.4) [ts:flow] is an event of the past at
`i`. -/
theorem tsEvent_goodSet_meas (E 𝔪 𝔟 ρ Ca : ℝ) (m : ℂ) (g : GridNodes n) (i : ℕ) :
    MeasurableSet[gridPast i] (tsEvent_goodSet (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca m g i) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have e : tsEvent_goodSet (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca m g i = ⋂ k ∈ Finset.range (i + 1),
      ({ω | (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true} ∩
        {ω | TsFlowAt (tsDk E 𝔪 ρ m g ω k) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m
          (gridTime g k) 𝔪 𝔟 Ca (bSum g (tsDk E 𝔪 ρ m g ω) k)}) := by
    ext ω
    simp only [tsEvent_goodSet, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Set.mem_inter_iff, Nat.lt_succ_iff]
  rw [e]
  refine Finset.measurableSet_biInter _ fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨-, -, hS⟩ := tsEvent_node_data (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k
  refine (gridPast_mono hki _ hS).inter ?_
  refine tsEvent_flowAt_meas (tsEvent_dk_ok E 𝔪 ρ m g hki) _ m _ 𝔪 𝔟 Ca ?_
  refine Finset.measurable_sum _ fun k' hk' => ?_
  have hk'k : k' ≤ i := by
    have := Finset.mem_range.mp hk'
    omega
  exact measurable_const.mul (tsEvent_bQty_meas (tsEvent_dk_ok E 𝔪 ρ m g hk'k))

end GoodSet

section Passive

/-- A Hermitian matrix minus `iw` times the identity, `w ≠ 0`, is invertible. -/
theorem tsEvent_herm_unit {R : Matrix (Site l) (Site l) ℂ} (hR : R.IsHermitian) {w : ℝ}
    (hw : w ≠ 0) : IsUnit (R - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 : (star v ⬝ᵥ (R *ᵥ v)).im = 0 := hR.im_star_dotProduct_mulVec_self v
  have h2 : R *ᵥ v = (Complex.I * (w : ℂ)) • v := by
    have := hMv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact sub_eq_zero.mp this
  rw [h2, dotProduct_smul, smul_eq_mul] at h1
  have h3 : star v ⬝ᵥ v = ((∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  rw [h3, show Complex.I * (w : ℂ) * ((∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) =
    ((w * ∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re] at h1
  simp only [zero_mul, mul_one, zero_add, mul_zero, add_zero] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact hw h
  · apply hv
    funext z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg ‖v z‖).mp h z
      (Finset.mem_univ z)
    simpa using this

/-- The inverse of a continuous family of matrices with nonzero determinant is continuous. -/
theorem tsEvent_contOn_inv {M : ℝ → Matrix (Site l) (Site l) ℂ} {s : Set ℝ}
    (hM : ContinuousOn M s) (hdet : ∀ w ∈ s, (M w).det ≠ 0) :
    ContinuousOn (fun w => (M w)⁻¹) s := by
  have e : (fun w => (M w)⁻¹) = fun w => ((M w).det)⁻¹ • (M w).adjugate := by
    funext w
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ hdet) ?_
  · exact (continuous_id.matrix_det).comp_continuousOn hM
  · exact (continuous_id.matrix_adjugate).comp_continuousOn hM

/-- The passive data of a positive root: `m > 0`, all masses positive and `C = (R − iI)⁻¹` for a
Hermitian `R`. -/
def TsEvent_Pos (D : RespData l) : Prop :=
  (∀ x, 0 < D.mass x) ∧ ∃ R : Matrix (Site l) (Site l) ℂ, R.IsHermitian ∧
    D.C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹

/-- A positive root has passive data. -/
theorem tsEvent_pos_of_root {E γ Y s : ℝ} {Z : Site l → ℝ} {ν : Site l → ℂ} (hγ : 0 < γ)
    (hY : 0 < Y) (hroot : IsPositiveRoot (respHam Z) E (remVar γ s) ν) :
    TsEvent_Pos (clData E γ Y (Z, s) ν) := by
  obtain ⟨-, hmass, hR, -⟩ := passive_entry E γ Y s Z ν hγ hY hroot
  exact ⟨fun x => (hmass x).1, hR⟩

/-- The passive resolvent of a state with passive data is continuous in the width `w ≥ 1`. -/
theorem tsEvent_passiveC_cont {D : RespData l} (h : TsEvent_Pos D) :
    ContinuousOn (fun w : ℝ => passiveC D.C w) (Set.Ici 1) := by
  obtain ⟨-, R, hR, hC⟩ := h
  have hu1 := tsEvent_herm_unit hR (w := 1) one_ne_zero
  have hR1 : IsUnit (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)).det := by
    simpa using hu1
  have hCi : D.C⁻¹ = R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hC]
    exact Matrix.nonsing_inv_nonsing_inv _ hR1
  have e : ∀ w : ℝ, D.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      R - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := fun w => by
    rw [hCi, sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  unfold passiveC
  refine tsEvent_contOn_inv ?_ fun w hw => ?_
  · refine Continuous.continuousOn ?_
    exact continuous_const.sub (Continuous.smul (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))) continuous_const)
  · rw [e]
    exact (isUnit_iff_ne_zero.mp (tsEvent_herm_unit hR (by
      have : (1 : ℝ) ≤ w := hw
      linarith)))

/-- The passive noise matrix of a state with passive data is continuous in the width
`w ≥ 1`. -/
theorem tsEvent_passiveN_cont {D : RespData l} (h : TsEvent_Pos D) :
    ContinuousOn (fun w : ℝ => passiveN D.C w) (Set.Ici 1) := by
  have h1 := tsEvent_passiveC_cont h
  unfold passiveN
  exact (h1.sub ((continuous_id.matrix_conjTranspose).comp_continuousOn h1)).const_smul
    ((2 * Complex.I)⁻¹)

/-- A closed condition on a matrix that holds along the rationals `q ≥ 1` of a family continuous
on `[1, ∞)` holds for every `w ≥ 1`. -/
theorem tsEvent_all_w {Ψ : Matrix (Site l) (Site l) ℂ → Prop}
    (hΨ : IsClosed {A | Ψ A}) {M : ℝ → Matrix (Site l) (Site l) ℂ}
    (hM : ContinuousOn M (Set.Ici 1)) (h : ∀ q : ℚ, 1 ≤ (q : ℝ) → Ψ (M q)) :
    ∀ w : ℝ, 1 ≤ w → Ψ (M w) := by
  intro w hw
  have hpos : ∀ k : ℕ, (0 : ℝ) < w + 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hex : ∀ k : ℕ, ∃ q : ℚ, w < (q : ℝ) ∧ (q : ℝ) < w + 1 / ((k : ℝ) + 1) := fun k =>
    exists_rat_btwn (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                        linarith)
  choose q hq1 hq2 using hex
  have h2 : Filter.Tendsto (fun k : ℕ => w + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds w) := by
    simpa using (tendsto_const_nhds (x := w)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Filter.Tendsto (fun k : ℕ => ((q k : ℚ) : ℝ)) Filter.atTop
      (nhdsWithin w (Set.Ici 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun k => (hq1 k).le) (fun k => (hq2 k).le)
    · exact Set.mem_Ici.mpr (le_trans hw (hq1 k).le)
  have hc := (hM w hw).tendsto.comp hlim
  exact hΨ.mem_of_tendsto hc (Filter.Eventually.of_forall fun k =>
    h (q k) (le_trans hw (hq1 k).le))

end Passive

section Mixed

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The weighted norm is continuous in the weights and the vector where the weights are
positive. -/
theorem tsEvent_wNorm_cont {α : Type*} [TopologicalSpace α] (p : ℝ) (hp : 0 < p)
    {s : Set α} {c : α → Site l → ℝ} {x : α → Site l → ℂ} (hc : ContinuousOn c s)
    (hcpos : ∀ a ∈ s, ∀ z, 0 < c a z) (hx : ContinuousOn x s) :
    ContinuousOn (fun a => wNorm p (c a) (x a)) s := by
  unfold wNorm
  refine ContinuousOn.rpow_const (continuousOn_finsetSum _ fun z _ => ?_)
    fun a _ => Or.inr (by positivity)
  exact (ContinuousOn.rpow_const ((continuous_apply z).comp_continuousOn hc)
    fun a ha => Or.inl (hcpos a ha z).ne').mul
    (ContinuousOn.rpow_const ((continuous_apply z).comp_continuousOn hx).norm
      fun a _ => Or.inr hp.le)

/-- The mixed-norm bound with positive weights is a Borel condition of the weights and the
matrix. -/
theorem tsEvent_mixLe_meas {c : Ω → Site l → ℝ} {M : Ω → Matrix (Site l) (Site l) ℂ}
    (hc : Measurable c) (hM : Measurable M) (t : ℝ) :
    MeasurableSet {ω | (∀ x, 0 < c ω x) ∧ MixLe (c ω) (M ω) t} := by
  let O : Set ((Site l → ℝ) × Matrix (Site l) (Site l) ℂ) := {p | ∀ x, 0 < p.1 x}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_lt continuous_const ((continuous_apply x).comp continuous_fst)
  have hcont : ∀ x : Site l → ℂ, ContinuousOn (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
      t * wNorm (4 / 3) p.1 x - wNorm 4 p.1 (p.2 *ᵥ x)) O := fun x => by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul (tsEvent_wNorm_cont (4 / 3) (by norm_num)
        continuous_fst.continuousOn (fun p hp z => hp z) continuousOn_const)
    · exact tsEvent_wNorm_cont 4 (by norm_num) continuous_fst.continuousOn (fun p hp z => hp z)
        (Continuous.continuousOn (Continuous.matrix_mulVec continuous_snd continuous_const))
  choose u hu using fun x => continuousOn_iff_isClosed.mp (hcont x) (Set.Ici 0) isClosed_Ici
  have e : {ω | (∀ x, 0 < c ω x) ∧ MixLe (c ω) (M ω) t} =
      (fun ω => (c ω, M ω)) ⁻¹' (O ∩ ⋂ x, u x) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, O]
    constructor
    · rintro ⟨hpos, hmix⟩
      refine ⟨hpos, fun x => ?_⟩
      have h1 : (c ω, M ω) ∈ (fun p : (Site l → ℝ) × Matrix (Site l) (Site l) ℂ =>
          t * wNorm (4 / 3) p.1 x - wNorm 4 p.1 (p.2 *ᵥ x)) ⁻¹' Set.Ici 0 ∩ O :=
        ⟨sub_nonneg.mpr (hmix x), hpos⟩
      rw [(hu x).2] at h1
      exact h1.1
    · rintro ⟨hpos, hu'⟩
      refine ⟨hpos, fun x => ?_⟩
      have h1 : (c ω, M ω) ∈ u x ∩ O := ⟨hu' x, hpos⟩
      rw [← (hu x).2] at h1
      exact sub_nonneg.mp h1.1
  rw [e]
  exact (hc.prodMk hM) (hO.measurableSet.inter (isClosed_iInter fun x => (hu x).1).measurableSet)

/-- The passive resolvent of a measurable family is measurable for each width. -/
theorem tsEvent_passiveC_meas {C : Ω → Matrix (Site l) (Site l) ℂ} (hC : Measurable C)
    (w : ℝ) : Measurable fun ω => passiveC (C ω) w := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  unfold passiveC
  exact tsEvent_inv_meas ((tsEvent_inv_meas hC).sub measurable_const)

/-- The passive noise matrix of a measurable family is measurable for each width. -/
theorem tsEvent_passiveN_meas {C : Ω → Matrix (Site l) (Site l) ℂ} (hC : Measurable C)
    (w : ℝ) : Measurable fun ω => passiveN (C ω) w := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  unfold passiveN
  have h := tsEvent_passiveC_meas hC w
  refine (continuous_const_smul _).measurable.comp (h.sub ?_)
  exact (continuous_id.matrix_conjTranspose).measurable.comp h

end Mixed

section Clauses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mixed-norm bound at positive weights is a closed condition on the matrix. -/
theorem tsEvent_mixLe_closed {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (t : ℝ) :
    IsClosed {A : Matrix (Site l) (Site l) ℂ | MixLe c A t} := by
  simp only [MixLe, Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  have := tsEvent_wNorm_cont 4 (by norm_num) (s := Set.univ)
    (c := fun _ : Matrix (Site l) (Site l) ℂ => c) (x := fun A => A *ᵥ x) continuousOn_const
    (fun _ _ z => hc z)
    (Continuous.continuousOn (Continuous.matrix_mulVec continuous_id continuous_const))
  exact continuousOn_univ.mp this

/-- A condition for every width `w ≥ 1` that is closed along a family continuous in `w` is
measurable on a measurable set when each rational width gives a measurable condition. -/
theorem tsEvent_forall_rat {U : Set Ω} (hU : MeasurableSet U) {P : Ω → ℝ → Prop}
    (hP : ∀ q : ℚ, 1 ≤ (q : ℝ) → MeasurableSet (U ∩ {ω | P ω q}))
    (hcl : ∀ ω ∈ U, (∀ q : ℚ, 1 ≤ (q : ℝ) → P ω q) → ∀ w : ℝ, 1 ≤ w → P ω w) :
    MeasurableSet (U ∩ {ω | ∀ w : ℝ, 1 ≤ w → P ω w}) := by
  have e : U ∩ {ω | ∀ w : ℝ, 1 ≤ w → P ω w} = ⋂ q : ℚ,
      (if 1 ≤ (q : ℝ) then U ∩ {ω | P ω q} else U) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hω, hall⟩ q
      split_ifs with hq
      · exact ⟨hω, hall q hq⟩
      · exact hω
    · intro h
      have hω : ω ∈ U := by
        have := h 0
        split_ifs at this with hq
        · exact this.1
        · exact this
      refine ⟨hω, hcl ω hω (fun q hq => ?_)⟩
      have := h q
      rw [if_pos hq] at this
      exact this.2
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  split_ifs with hq
  · exact hP q hq
  · exact hU

variable {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The clauses of (19.5) [ts:width] other than the `cfc` bound are Borel on a set of positive
root data. -/
theorem tsEvent_width_meas (h : TsEvent_DatOK d m₀ β₀) {U : Set Ω} (hU : MeasurableSet U)
    (hpos : ∀ ω ∈ U, TsEvent_Pos (d ω)) (𝔪 𝔟 Ca ϑ : ℝ) :
    MeasurableSet (U ∩ {ω | (∀ x, ‖((d ω).Qd *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-ϑ)) ∧
      MixLe (d ω).mass (d ω).C (𝔪 ^ (0.334 : ℝ)) ∧
      (∀ w : ℝ, 1 ≤ w → MixLe (d ω).mass (passiveN (d ω).C w) (𝔪 ^ (0.445 : ℝ))) ∧
      (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ Ca)}) := by
  have hmass : Measurable fun ω => (d ω).mass := measurable_pi_iff.mpr (tsEvent_mass h)
  have hC : Measurable fun ω => (d ω).C := Measurable.of_eval_matrix _ (tsEvent_C h)
  have hupos : ∀ ω ∈ U, ∀ x, 0 < (d ω).mass x := fun ω hω => (hpos ω hω).1
  -- the four clauses, each on `U`
  have h1 : MeasurableSet {ω | ∀ x, ‖((d ω).Qd *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-ϑ)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le
      ((measurable_pi_apply x).comp (tsEvent_mulVec_meas (tsEvent_Qd h) measurable_const)).norm
      measurable_const
  have h2 : MeasurableSet (U ∩ {ω | MixLe (d ω).mass (d ω).C (𝔪 ^ (0.334 : ℝ))}) := by
    have := hU.inter (tsEvent_mixLe_meas hmass hC (𝔪 ^ (0.334 : ℝ)))
    convert this using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, b⟩ => ⟨a, hupos ω a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  have h3 : MeasurableSet (U ∩ {ω | ∀ w : ℝ, 1 ≤ w →
      MixLe (d ω).mass (passiveN (d ω).C w) (𝔪 ^ (0.445 : ℝ))}) := by
    refine tsEvent_forall_rat hU (fun q _ => ?_) (fun ω hω hq w hw => ?_)
    · have := hU.inter (tsEvent_mixLe_meas hmass (tsEvent_passiveN_meas hC (q : ℝ))
        (𝔪 ^ (0.445 : ℝ)))
      convert this using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hupos ω a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
    · have hcont := tsEvent_passiveN_cont (hpos ω hω)
      exact tsEvent_all_w (Ψ := fun A => MixLe (d ω).mass A (𝔪 ^ (0.445 : ℝ)))
        (tsEvent_mixLe_closed (hupos ω hω) _) hcont hq w hw
  have h4 : MeasurableSet (U ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ x,
      (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ Ca}) := by
    refine tsEvent_forall_rat hU (fun q _ => ?_) (fun ω hω hq w hw => ?_)
    · refine hU.inter ?_
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
      refine (Complex.measurable_re.comp (tsEvent_passiveN_meas hC (q : ℝ)).eval_matrix).div ?_
      simp only [h.m]
      exact (tsEvent_mass h x).const_mul _
    · have hcont := tsEvent_passiveN_cont (hpos ω hω)
      refine tsEvent_all_w (Ψ := fun A => ∀ x, (A x x).re / ((d ω).m * (d ω).mass x) ≤ Ca) ?_
        hcont hq w hw
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le
        ((Complex.continuous_re.comp ((continuous_apply x).comp (continuous_apply x))).div_const _)
        continuous_const
  have e : U ∩ {ω | (∀ x, ‖((d ω).Qd *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-ϑ)) ∧
      MixLe (d ω).mass (d ω).C (𝔪 ^ (0.334 : ℝ)) ∧
      (∀ w : ℝ, 1 ≤ w → MixLe (d ω).mass (passiveN (d ω).C w) (𝔪 ^ (0.445 : ℝ))) ∧
      (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ Ca)} =
      (U ∩ {ω | ∀ x, ‖((d ω).Qd *ᵥ fun _ => 1) x‖ ≤ 𝔟 ^ (-ϑ)}) ∩
        (U ∩ {ω | MixLe (d ω).mass (d ω).C (𝔪 ^ (0.334 : ℝ))}) ∩
        ((U ∩ {ω | ∀ w : ℝ, 1 ≤ w → MixLe (d ω).mass (passiveN (d ω).C w) (𝔪 ^ (0.445 : ℝ))}) ∩
          (U ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ x,
            (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ Ca})) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [e]
  exact ((hU.inter h1).inter h2).inter (h3.inter h4)

end Clauses

section Spatial

variable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The first line of (14.3) [wa:spatial] is Borel on a set of positive root data, for a finite
family. -/
theorem tsEvent_spatial_meas (h : TsEvent_DatOK d m₀ β₀) {U : Set Ω} (hU : MeasurableSet U)
    (hpos : ∀ ω ∈ U, TsEvent_Pos (d ω)) (aS bS R Csp : ℝ) {Fam : Set (Site l → ℝ)}
    (hFam : Fam.Finite) :
    MeasurableSet (U ∩ {ω | SpatialFirst (d ω) Fam aS bS R Csp}) := by
  have hC : Measurable fun ω => (d ω).C := Measurable.of_eval_matrix _ (tsEvent_C h)
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  let W : ℝ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun σ F =>
    diagonal fun x => ((Real.exp (σ * aS * (F x * Real.sqrt (β₀ / m₀) / R) ^ bS) : ℝ) : ℂ)
  have hW : ∀ ω σ F, expWeight (d ω) aS bS R σ F = W σ F := fun ω σ F => by
    unfold expWeight
    simp only [RespData.h, h.m ω, h.β ω, W]
  -- the first clause
  have h1 : MeasurableSet {ω | ∀ x, ∑ z, Real.exp (aS * rDist (d ω) R x z ^ bS) * (d ω).P x z ≤
      Csp} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
    refine Finset.measurable_sum _ fun z _ => ?_
    have e : ∀ ω, rDist (d ω) R x z = (torusDist x z : ℝ) * Real.sqrt (β₀ / m₀) / R := fun ω => by
      simp only [rDist, RespData.rho, RespData.h, h.m ω, h.β ω]
    simp only [e]
    exact measurable_const.mul (tsEvent_P h x z)
  -- the second clause
  have h2 : MeasurableSet (U ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      OpNormLe (expWeight (d ω) aS bS R σ F * ((w : ℂ) • passiveC (d ω).C w) *
        expWeight (d ω) aS bS R (-σ) F) Csp}) := by
    simp only [hW]
    refine tsEvent_forall_rat hU (fun q _ => ?_) (fun ω hω hq w hw F hF σ hσ => ?_)
    · refine hU.inter ?_
      have e : {ω | ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          OpNormLe (W σ F * (((q : ℝ) : ℂ) • passiveC (d ω).C (q : ℝ)) * W (-σ) F) Csp} =
          ⋂ F ∈ Fam, ({ω | OpNormLe (W 1 F * (((q : ℝ) : ℂ) • passiveC (d ω).C (q : ℝ)) *
              W (-1) F) Csp} ∩
            {ω | OpNormLe (W (-1) F * (((q : ℝ) : ℂ) • passiveC (d ω).C (q : ℝ)) *
              W (- -1) F) Csp}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
        refine forall₂_congr fun F _ => ?_
        constructor
        · intro hh
          exact ⟨hh 1 (Or.inl rfl), hh (-1) (Or.inr rfl)⟩
        · rintro ⟨h1', h2'⟩ σ (rfl | rfl)
          · exact h1'
          · exact h2'
      rw [e]
      refine MeasurableSet.biInter hFam.countable fun F _ => ?_
      have hM : ∀ σ : ℝ, Measurable fun ω => W σ F * (((q : ℝ) : ℂ) • passiveC (d ω).C (q : ℝ)) *
          W (-σ) F := fun σ =>
        tsEvent_mul_meas (tsEvent_mul_meas measurable_const
          ((continuous_const_smul _).measurable.comp (tsEvent_passiveC_meas hC _))) measurable_const
      exact ((tsEvent_opNormLe_closed Csp).measurableSet.preimage (hM 1)).inter
        ((tsEvent_opNormLe_closed Csp).measurableSet.preimage (hM (-1)))
    · have hcont : ContinuousOn (fun w : ℝ => W σ F * ((w : ℂ) • passiveC (d ω).C w) *
          W (-σ) F) (Set.Ici 1) := by
        have h1 := tsEvent_passiveC_cont (hpos ω hω)
        refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
        exact (Complex.continuous_ofReal.continuousOn).smul h1
      exact tsEvent_all_w (Ψ := fun A => OpNormLe A Csp) (tsEvent_opNormLe_closed Csp) hcont
        (fun q hq' => hq q hq' F hF σ hσ) w hw
  have e : U ∩ {ω | SpatialFirst (d ω) Fam aS bS R Csp} =
      (U ∩ {ω | ∀ x, ∑ z, Real.exp (aS * rDist (d ω) R x z ^ bS) * (d ω).P x z ≤ Csp}) ∩
      (U ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        OpNormLe (expWeight (d ω) aS bS R σ F * ((w : ℂ) • passiveC (d ω).C w) *
          expWeight (d ω) aS bS R (-σ) F) Csp}) := by
    ext ω
    simp only [SpatialFirst, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [e]
  exact (hU.inter h1).inter h2

end Spatial

section Split

/-- The constraints of the decomposition (13.5) [cl:smooth] on `(P, c, q)` with the pieces
`T` and `e`, the remainder being `P − T`. -/
def TsEvent_SplitRel (Ct t : ℝ) (P : Matrix (Site l) (Site l) ℝ) (c : Site l → ℝ) (q : ℝ)
    (T : Matrix (Site l) (Site l) ℝ) (e : ℝ) : Prop :=
  (∀ a b, 0 ≤ T a b) ∧ (∀ a b, c a * T a b = c b * T b a) ∧
    (∀ a b, c a * (P - T) a b = c b * (P - T) b a) ∧
    (∀ (f : Site l → ℝ) a, |(T *ᵥ f) a| ≤ Ct * Real.sqrt (∑ b, c b * f b ^ 2)) ∧
    (∀ f : Site l → ℝ, ∑ a, c a * ((P - T) *ᵥ f) a ^ 2 ≤ e ^ 2 * ∑ a, c a * f a ^ 2) ∧
    0 ≤ e ∧ e + q ≤ t

/-- The constraints of the decomposition form a closed set. -/
theorem tsEvent_splitRel_closed (Ct t : ℝ) :
    IsClosed {p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
        (Matrix (Site l) (Site l) ℝ × ℝ) |
      TsEvent_SplitRel Ct t p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2} := by
  simp only [TsEvent_SplitRel, Set.ofPred_and, Set.ofPred_forall]
  have cP : Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => p.1.1 := continuous_fst.comp continuous_fst
  have cc : ∀ a, Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => p.1.2.1 a :=
    fun a => (continuous_apply a).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have cq : Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => p.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have cT : ∀ a b, Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => p.2.1 a b :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp
      (continuous_fst.comp continuous_snd))
  have cTm : Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => p.2.1 := continuous_fst.comp continuous_snd
  have ce : Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
  have cPT : ∀ a b, Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => (p.1.1 - p.2.1) a b := fun a b =>
    ((continuous_apply b).comp ((continuous_apply a).comp cP)).sub (cT a b)
  have cPTm : Continuous fun p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) ×
      (Matrix (Site l) (Site l) ℝ × ℝ) => p.1.1 - p.2.1 := cP.sub cTm
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_le continuous_const (cT a b)) (IsClosed.inter (isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_eq ((cc a).mul (cT a b)) ((cc b).mul (cT b a)))
    (IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((cc a).mul (cPT a b)) ((cc b).mul (cPT b a)))
    (IsClosed.inter (isClosed_iInter fun f => isClosed_iInter fun a => isClosed_le
      ((continuous_apply a).comp (Continuous.matrix_mulVec cTm continuous_const)).abs
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_finsetSum _ fun b _ =>
        (cc b).mul continuous_const))))
    (IsClosed.inter (isClosed_iInter fun f => isClosed_le
      (continuous_finsetSum _ fun a _ => (cc a).mul
        (((continuous_apply a).comp (Continuous.matrix_mulVec cPTm continuous_const)).pow 2))
      ((ce.pow 2).mul (continuous_finsetSum _ fun a _ => (cc a).mul continuous_const)))
    (IsClosed.inter (isClosed_le continuous_const ce)
      (isClosed_le (ce.add cq) continuous_const))))))

/-- The decomposition (13.5) [cl:smooth] of the data is a Borel condition of `(P, c, ‖Q‖)`. -/
theorem tsEvent_split_meas {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Matrix (Site l) (Site l) ℝ} {c : Ω → Site l → ℝ} {q : Ω → ℝ} (hP : Measurable P)
    (hc : Measurable c) (hq : Measurable q) (hq0 : ∀ ω, 0 ≤ q ω) (Ct t : ℝ) :
    MeasurableSet {ω | ∃ (T : Matrix (Site l) (Site l) ℝ) (e : ℝ),
      TsEvent_SplitRel Ct t (P ω) (c ω) (q ω) T e} := by
  -- the pieces lie in a box determined by a bound on the masses
  let B : ℕ → ℝ := fun k => |Ct| * Real.sqrt k
  let K : ℕ → Set (Matrix (Site l) (Site l) ℝ × ℝ) := fun k =>
    (Set.univ.pi fun a : Site l => Set.univ.pi fun b : Site l => Set.Icc (0 : ℝ) (B k)) ×ˢ
      Set.Icc (0 : ℝ) t
  have hK : ∀ k, IsCompact (K k) := fun k =>
    (isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_Icc).prod isCompact_Icc
  let S : ℕ → Set (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) := fun k =>
    {π | 0 ≤ π.2.2 ∧ (∀ a, |π.2.1 a| ≤ (k : ℝ)) ∧
      ∃ y ∈ K k, TsEvent_SplitRel Ct t π.1 π.2.1 π.2.2 y.1 y.2}
  have hS : ∀ k, IsClosed (S k) := fun k => by
    haveI : CompactSpace (K k) := isCompact_iff_compactSpace.mp (hK k)
    have hA : IsClosed {p : (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) × K k |
        TsEvent_SplitRel Ct t p.1.1 p.1.2.1 p.1.2.2 (p.2 : Matrix (Site l) (Site l) ℝ × ℝ).1
          (p.2 : Matrix (Site l) (Site l) ℝ × ℝ).2} :=
      (tsEvent_splitRel_closed Ct t).preimage (continuous_fst.prodMk (continuous_subtypeVal.comp
        continuous_snd))
    have himg := isClosedMap_fst_of_compactSpace _ hA
    have h0 : IsClosed {π : Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ | 0 ≤ π.2.2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    have h1 : IsClosed {π : Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ |
        ∀ a, |π.2.1 a| ≤ (k : ℝ)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_le
        ((continuous_apply a).comp (continuous_fst.comp continuous_snd)).abs continuous_const
    have e : S k = {π | 0 ≤ π.2.2} ∩ {π | ∀ a, |π.2.1 a| ≤ (k : ℝ)} ∩ Prod.fst '' {p :
        (Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ) × K k |
        TsEvent_SplitRel Ct t p.1.1 p.1.2.1 p.1.2.2 (p.2 : Matrix (Site l) (Site l) ℝ × ℝ).1
          (p.2 : Matrix (Site l) (Site l) ℝ × ℝ).2} := by
      ext π
      constructor
      · rintro ⟨h0', h1', y, hy, hr⟩
        exact ⟨⟨h0', h1'⟩, (π, ⟨y, hy⟩), hr, rfl⟩
      · rintro ⟨⟨h0', h1'⟩, ⟨π', ⟨y, hy⟩⟩, hr, rfl⟩
        exact ⟨h0', h1', y, hy, hr⟩
    rw [e]
    exact (h0.inter h1).inter himg
  -- the set is the union of the pieces, by the bound on the masses
  have hU : ∀ π : Matrix (Site l) (Site l) ℝ × (Site l → ℝ) × ℝ, 0 ≤ π.2.2 →
      ((∃ (T : Matrix (Site l) (Site l) ℝ) (e : ℝ), TsEvent_SplitRel Ct t π.1 π.2.1 π.2.2 T e) ↔
        π ∈ ⋃ k, S k) := by
    intro π hπ
    constructor
    · rintro ⟨T, e, hr⟩
      obtain ⟨k, hk⟩ := exists_nat_ge (∑ a, |π.2.1 a|)
      refine Set.mem_iUnion.mpr ⟨k, hπ, fun a => ?_, (T, e), ?_, hr⟩
      · exact (Finset.single_le_sum (f := fun a => |π.2.1 a|) (fun a _ => abs_nonneg _)
          (Finset.mem_univ a)).trans hk
      · obtain ⟨hT0, -, -, hTf, -, he0, heq⟩ := hr
        have hck : ∀ b, π.2.1 b ≤ k := fun b => (le_abs_self _).trans
          ((Finset.single_le_sum (f := fun a => |π.2.1 a|) (fun a _ => abs_nonneg _)
            (Finset.mem_univ b)).trans hk)
        refine ⟨fun a _ b _ => ⟨hT0 a b, ?_⟩, ⟨he0, by linarith⟩⟩
        have h1 := hTf (Pi.single b 1) a
        have e1 : (T *ᵥ (Pi.single b 1 : Site l → ℝ)) a = T a b := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have e2 : ∑ b', π.2.1 b' * (Pi.single b 1 : Site l → ℝ) b' ^ 2 = π.2.1 b := by
          simp [Pi.single_apply]
        rw [e1, e2, abs_of_nonneg (hT0 a b)] at h1
        refine h1.trans ?_
        exact mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt (hck b)) (Real.sqrt_nonneg _)
          (abs_nonneg _)
    · intro h
      obtain ⟨k, -, -, y, -, hr⟩ := Set.mem_iUnion.mp h
      exact ⟨y.1, y.2, hr⟩
  have e : {ω | ∃ (T : Matrix (Site l) (Site l) ℝ) (e : ℝ),
      TsEvent_SplitRel Ct t (P ω) (c ω) (q ω) T e} =
      (fun ω => (P ω, c ω, q ω)) ⁻¹' ⋃ k, S k := by
    ext ω
    exact hU (P ω, c ω, q ω) (hq0 ω)
  rw [e]
  exact (hP.prodMk (hc.prodMk hq)) (MeasurableSet.iUnion fun k => (hS k).measurableSet)

end Split

section SplitData

variable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The decomposition (13.5) [cl:smooth] in terms of its closed constraints. -/
theorem tsEvent_smooth_iff (D : RespData l) (Ct t : ℝ) :
    SmoothSplit D Ct t ↔ ∃ (T : Matrix (Site l) (Site l) ℝ) (e : ℝ),
      TsEvent_SplitRel Ct t (of fun a b => D.P a b) D.mass (opNorm (analyticQ D.G D.β)) T e := by
  constructor
  · rintro ⟨T, R, e, hP, hT0, hTs, hRs, hTb, hRb, he0, he⟩
    have hR : R = (of fun a b => D.P a b) - T := by
      ext a b
      simp only [Matrix.sub_apply, of_apply]
      linarith [hP a b]
    subst hR
    exact ⟨T, e, hT0, hTs, hRs, hTb, hRb, he0, he⟩
  · rintro ⟨T, e, hT0, hTs, hRs, hTb, hRb, he0, he⟩
    refine ⟨T, (of fun a b => D.P a b) - T, e, fun a b => ?_, hT0, hTs, hRs, hTb, hRb, he0, he⟩
    simp only [Matrix.sub_apply, of_apply]
    ring

/-- The decomposition (13.5) [cl:smooth] of a family of states is Borel. -/
theorem tsEvent_smooth_meas (h : TsEvent_DatOK d m₀ β₀) (Ct t : ℝ) :
    MeasurableSet {ω | SmoothSplit (d ω) Ct t} := by
  have e : {ω | SmoothSplit (d ω) Ct t} = {ω | ∃ (T : Matrix (Site l) (Site l) ℝ) (e : ℝ),
      TsEvent_SplitRel Ct t (of fun a b => (d ω).P a b) (d ω).mass
        (opNorm (analyticQ (d ω).G (d ω).β)) T e} := by
    ext ω
    exact tsEvent_smooth_iff (d ω) Ct t
  rw [e]
  exact tsEvent_split_meas (Measurable.of_eval_matrix _ fun a b => by
      simpa only [of_apply] using tsEvent_P h a b)
    (measurable_pi_iff.mpr (tsEvent_mass h)) (tsEvent_opNorm_meas.comp (tsEvent_Q h))
    (fun ω => tsEvent_opNorm_nonneg _) Ct t

end SplitData

end Anderson2D.PathWarm
