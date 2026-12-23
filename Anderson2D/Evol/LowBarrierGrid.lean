module

public import Anderson2D.Evol.LowDecay
public import Anderson2D.Evol.TypicalMixtureSteps

/-!
# The entries of `G̃` along a grid step, §13.8

The entries of `G̃` along a grid step with their stopped first- and second-order coefficients,
their measurability and the exact noise of (13.21), and the tail of a scalar process driven by a
Gaussian sum and a Gaussian chaos with increasing weights.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The entries of `G̃` along a grid step -/

/-- `G̃ = (H(Z) − E − β̃_s diag ν(q))⁻¹` along the continuation step from the root `ν₀`, as a
function of the state `q = (Z, s)`, with `β̃_s = γe^{−s}`, `γ = 1/𝔪` and `ν(q)` the continued
positive solution (§13.4). -/
def lowBarrierGrid_fn (E 𝔪 ρ : ℝ) (ν₀ : Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    Site l → Site l → ℂ :=
  (branchData 𝔪 E (1 / 𝔪) (fun q' => (contStep E (1 / 𝔪) ρ q' ν₀).getD 0) q).G

/-- The first-order coefficient `∂_{Z_y}F(p)` of a complex function of the state. -/
def lowBarrierGrid_d1 (F : (Site l → ℝ) × ℝ → ℂ) (p : (Site l → ℝ) × ℝ) (y : Site l) : ℂ :=
  fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1)

/-- The second-order coefficient `(∂²_{Z_yZ_y'}F(p))_{y,y'}` of a complex function of the
state. -/
def lowBarrierGrid_d2 (F : (Site l → ℝ) × ℝ → ℂ) (p : (Site l → ℝ) × ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  of fun y y' => iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 ![Pi.single y 1, Pi.single y' 1]

section Stopped

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The stopped first-order coefficient of `Φ(G̃)` at node `j`: `∂_{Z_y}Φ(G̃)` along the
continuation step from the root at node `j`, at `(X_j, s_j)`, on a good node, and `0`
otherwise. -/
def lowBarrierGrid_lin (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (Φ : (Site l → Site l → ℂ) → ℂ) (j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) : ℂ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    lowBarrierGrid_d1 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q)) (gridX g (1 / 𝔪) j ω, gridTime g j) y
  else 0

/-- The stopped second-order coefficient of `Φ(G̃)` at node `j`, on a good node, and `0`
otherwise. -/
def lowBarrierGrid_quad (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (Φ : (Site l → Site l → ℂ) → ℂ) (j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Matrix (Site l) (Site l) ℂ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j then
    lowBarrierGrid_d2 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q)) (gridX g (1 / 𝔪) j ω, gridTime g j)
  else 0

end Stopped

/-! ### Derivatives as limits of measurable difference quotients -/

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
private theorem lbg_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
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
private theorem lbg_meas_fderiv2 {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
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
    lbg_meas_fderiv hS v (fun t => hf c t) fun ω hω => hd ω hω _ (by simpa using hcu)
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
private theorem lbg_meas_inv {α : Type*} [MeasurableSpace α]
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
private theorem lbg_meas_invR {α : Type*} [MeasurableSpace α]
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
private theorem lbg_clData_measurable (E γ Y : ℝ) :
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
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (lbg_meas_inv hP.measurable)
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

/-- The node conditions form a Borel set of states and roots. -/
private theorem lbg_margin_measurable (E 𝔪 cg : ℝ) (m : ℂ) :
    MeasurableSet {q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) |
      comparisonNode_margin E 𝔪 cg m q.1 q.2} := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
  obtain ⟨hG, hβ, hν, hL⟩ := lbg_clData_measurable (l := l) E (1 / 𝔪) m.im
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
      · exact (lbg_meas_inv hP.measurable).eval_matrix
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
      refine continuous_mul.measurable2 ?_ (lbg_meas_inv ?_)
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
    refine Measurable.sub (Measurable.eval_matrix (lbg_meas_invR ?_)) measurable_const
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

/-- `G̃` along the continuation step is a Borel function of the state and the previous root. -/
private theorem lbg_fn_measurable (E 𝔪 ρ : ℝ) (a b : Site l) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => lowBarrierGrid_fn E 𝔪 ρ q.2 q.1 a b :=
  by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar (1 / 𝔪) q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hq : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((q.1, (contStep E (1 / 𝔪) ρ q.1 q.2).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
    measurable_fst.prodMk (contStep_measurable E (1 / 𝔪) ρ).2
  exact (lbg_meas_inv (hP.measurable.comp hq)).eval_matrix

section Grid

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem lbg_gridX_measurable (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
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

/-! ### Node times, step variances and the step ball -/

section Nodes

variable {n : ℕ}

/-- The node time at `k` is a node time of the grid, `s_{min(k, n)}`. -/
private theorem lbg_time_eq (g : GridNodes n) {k : ℕ} (hk : k < n) :
    gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
  simp only [gridTime]
  congr 1
  ext
  simp [min_eq_left hk.le]

/-- Node times increase along `ℕ`. -/
private theorem lbg_time_mono (g : GridNodes n) {j k : ℕ} (hjk : j ≤ k) :
    gridTime g j ≤ gridTime g k := by
  simp only [gridTime]
  refine g.strictMono.monotone ?_
  rw [Fin.mk_le_mk]
  exact min_le_min_right n hjk

/-- Node times are nonnegative. -/
private theorem lbg_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := lbg_time_mono g (Nat.zero_le k)
  simp only [gridTime, Nat.zero_min] at h
  rw [← g.time_zero]
  exact h

/-- Node times are at most the last node time. -/
private theorem lbg_time_le (g : GridNodes n) (k : ℕ) : gridTime g k ≤ g.time (Fin.last n) := by
  simp only [gridTime]
  exact g.strictMono.monotone (Fin.le_last _)

/-- The step variance at node `k`: `0 ≤ v_k ≤ β_kΔs_k` and `β_kΔs_k − v_k ≤ β_kΔs_k²/2`, with
`β_k = γe^{−s_k}` and `Δs_k = s_{k+1} − s_k`; for `k ≥ n` both `v_k` and `Δs_k` vanish. -/
private theorem lbg_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧
      g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ∧
      remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) - g.stepVarN γ k ≤
        remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ^ 2 / 2 := by
  by_cases hk : k < n
  · have hv : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := by simp [GridNodes.stepVarN, hk]
    have hd := gridTime_succ_sub g ⟨k, hk⟩
    have he := lbg_time_eq g hk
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
private theorem lbg_W (p : (Site l → ℝ) × ℝ) (r : ℝ) :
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
private theorem lbg_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- `V = l² ≥ 1`. -/
private theorem lbg_V1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
  one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem lbg_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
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
private theorem lbg_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} {r : ℝ}
    (hF : ContDiffOn ℝ 3 F {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}) {Z : Site l → ℝ}
    (hZ : ‖Z - p.1‖ < r) : ContDiffAt ℝ 3 (fun Z' => F (Z', p.2)) Z := by
  have hW := (lbg_W p r).1
  have hmem : (Z, p.2) ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r} := by
    simpa using hZ
  exact (hF.contDiffAt (hW.mem_nhds hmem)).comp Z (contDiffAt_id.prodMk contDiffAt_const)

section Affine

variable {F' G' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem lbg_iFD_affine (L : F' →L[ℝ] G') (c : G') {X : G' → H'} {W : Set G'}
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
private theorem lbg_quad_le {F : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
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
  rw [e, lbg_iFD_affine _ _ hW hF (by rw [hx]; exact hp) (by norm_num),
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

/-! ### Caps of a function of `G̃` -/

/-- Entrywise caps `c` of the `i`-th derivative of a matrix function of the state, `C³` on an
open set, cap the `i`-th derivative of the matrix function in the sup norm. -/
private theorem lbg_iFD_le {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {G : (Site l → ℝ) × ℝ → Site l → Site l → ℂ}
    (hG : ∀ a b, ContDiffOn ℝ 3 (fun q => G q a b) W) {c : ℝ} (hc : 0 ≤ c)
    {q : (Site l → ℝ) × ℝ} (hq : q ∈ W) {i : ℕ} (hi : i ≤ 3)
    (hGc : ∀ a b, ‖iteratedFDeriv ℝ i (fun q => G q a b) q‖ ≤ c) :
    ‖iteratedFDeriv ℝ i G q‖ ≤ c := by
  have hGW : ContDiffOn ℝ 3 G W := contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => hG a b
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  let L : (Site l → Site l → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℂ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => Site l → ℂ) a)
  have e : iteratedFDeriv ℝ i (fun q => G q a b) q =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ i G q) := by
    rw [← iteratedFDerivWithin_of_isOpen i hW hq, ← iteratedFDerivWithin_of_isOpen i hW hq]
    exact L.iteratedFDerivWithin_comp_left (hGW q hq) hW.uniqueDiffOn hq (by exact_mod_cast hi)
  have h1 : iteratedFDeriv ℝ i G q v a b = iteratedFDeriv ℝ i (fun q => G q a b) q v := by
    rw [e]
    rfl
  rw [h1]
  exact ((iteratedFDeriv ℝ i (fun q => G q a b) q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hGc a b) (by positivity))

/-- `Φ ∘ G` is `C³` on an open set where the entries of `G` are, for `Φ` of class `C³`. -/
private theorem lbg_comp {W : Set ((Site l → ℝ) × ℝ)}
    {G : (Site l → ℝ) × ℝ → Site l → Site l → ℂ}
    (hG : ∀ a b, ContDiffOn ℝ 3 (fun q => G q a b) W) {Φ : (Site l → Site l → ℂ) → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) : ContDiffOn ℝ 3 (fun q => Φ (G q)) W :=
  hΦ.comp_contDiffOn (contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => hG a b)

/-- Caps of `Φ ∘ G` (Faà di Bruno): if the entries of `G` are `C³` on an open set `W` with
derivatives of order `≤ 3` at most `c ≥ 1`, and the derivatives of order `≤ 3` of `Φ` are at
most `K` on the ball of radius `c`, then those of `Φ ∘ G` are at most `6Kc³` on `W`. -/
private theorem lbg_comp_caps {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {G : (Site l → ℝ) × ℝ → Site l → Site l → ℂ}
    (hG : ∀ a b, ContDiffOn ℝ 3 (fun q => G q a b) W) {Φ : (Site l → Site l → ℂ) → ℂ}
    (hΦ : ContDiff ℝ 3 Φ) {c K : ℝ} (hc : 1 ≤ c)
    (hGc : ∀ a b, ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => G q a b) q‖ ≤ c)
    (hΦK : ∀ M : Site l → Site l → ℂ, ‖M‖ ≤ c → ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i Φ M‖ ≤ K) :
    0 ≤ K ∧ ∀ q ∈ W, ∀ i ≤ (3 : ℕ), ‖iteratedFDeriv ℝ i (fun q => Φ (G q)) q‖ ≤ 6 * K * c ^ 3 := by
  have hGW : ContDiffOn ℝ 3 G W := contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => hG a b
  have hc0 : 0 ≤ c := by linarith
  have hGq : ∀ q ∈ W, ‖G q‖ ≤ c := fun q hq => by
    have := lbg_iFD_le hW hG hc0 hq (i := 0) (by norm_num) fun a b => hGc a b q hq 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at this
  have hK0 : 0 ≤ K := by
    by_cases hWe : W.Nonempty
    · obtain ⟨q, hq⟩ := hWe
      exact (norm_nonneg _).trans (hΦK _ (hGq q hq) 0 (by norm_num))
    · exact (norm_nonneg _).trans (hΦK 0 (by simpa using hc0) 0 (by norm_num))
  refine ⟨hK0, fun q hq i hi => ?_⟩
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Φ) (f := G) (n := i) (s := W)
    (t := Set.univ) (x := q) hΦ.contDiffOn hGW (by exact_mod_cast hi) uniqueDiffOn_univ
    hW.uniqueDiffOn (Set.mapsTo_univ _ _) hq (C := K) (D := c) ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen i hW hq] at h
    refine h.trans ?_
    have hf : (i.factorial : ℝ) ≤ 6 := by
      interval_cases i <;> norm_num [Nat.factorial]
    have hci : c ^ i ≤ c ^ 3 := pow_le_pow_right₀ hc hi
    have hci0 : 0 ≤ c ^ i := pow_nonneg hc0 i
    calc (i.factorial : ℝ) * K * c ^ i ≤ 6 * K * c ^ i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hK0) hci0
      _ ≤ 6 * K * c ^ 3 := mul_le_mul_of_nonneg_left hci (by positivity)
  · intro i' hi'
    rw [iteratedFDerivWithin_univ]
    exact hΦK _ (hGq q hq) i' (hi'.trans hi)
  · intro i' h1 hi'
    rw [iteratedFDerivWithin_of_isOpen i' hW hq]
    refine (lbg_iFD_le hW hG hc0 hq (hi'.trans hi) fun a b =>
      hGc a b q hq i' (hi'.trans hi)).trans ?_
    exact le_self_pow₀ hc (by omega)

/-! ### Grid step, predictability and noise -/

/-- One grid step of a function `Φ(G̃)` from a good node `k < n`, for `Φ` of class `C³` with
derivatives of order `≤ 3` at most `K` on the ball of radius `C₁V^{A₁}`, `V = l²`: the
second-order coefficients `H` are at most `K·C₁V^{A₁}`; and if the step lies in the ball of
radius `V^{−A₁}/C₁`, `G̃` at nodes `k` and `k + 1` is `G̃` along the continuation step from the
root at node `k`, and `Φ(G̃)` moves by
`Δs·𝓛Φ(G̃) + ∑_y ΔZ_y∂_yΦ(G̃) + (v/2)(wᵀHw − tr H)` plus a remainder at most
`K·C₁V^{A₁}(‖ΔZ‖_∞³ + Δs^{3/2})`, `ΔZ = √v w` (the grid form of (13.21) ). -/
theorem lowBarrierGrid_expand (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (Φ : (Site l → Site l → ℂ) → ℂ) (K : ℝ), ContDiff ℝ 3 Φ →
    (∀ M : Site l → Site l → ℂ, ‖M‖ ≤ C₁ * V ^ A₁ → ∀ i ≤ (3 : ℕ),
      ‖iteratedFDeriv ℝ i Φ M‖ ≤ K) →
    ∀ (ω : GridSpace (Site l) n Ωs) (k : ℕ), k < n → comparisonStep_good E 𝔪 cg ρ m g ω k →
    let ν₀ := (rootPath E γ ρ m g ω k).getD 0
    let F : (Site l → ℝ) × ℝ → ℂ := fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ ν₀ q)
    let p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k)
    let p' : (Site l → ℝ) × ℝ := (gridX g γ (k + 1) ω, gridTime g (k + 1))
    let ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω
    let Δs := gridTime g (k + 1) - gridTime g k
    let w : Site l → ℂ := fun y => (drawAt ω k y : ℂ)
    let H := lowBarrierGrid_d2 F p
    (∀ y y', ‖H y y'‖ ≤ K * (C₁ * V ^ A₁)) ∧
    (‖ΔZ‖ + Δs < 1 / C₁ * V ^ (-A₁) →
      (typData E 𝔪 ρ m g ω k).G = lowBarrierGrid_fn E 𝔪 ρ ν₀ p ∧
      (typData E 𝔪 ρ m g ω (k + 1)).G = lowBarrierGrid_fn E 𝔪 ρ ν₀ p' ∧
      ‖F p' - F p - (Δs : ℂ) * gen γ F p - (∑ y, (ΔZ y : ℂ) * lowBarrierGrid_d1 F p y) -
          ((g.stepVarN γ k / 2 : ℝ) : ℂ) * (w ⬝ᵥ (H *ᵥ w) - H.trace)‖ ≤
        K * (C₁ * V ^ A₁ * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)))) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₀, A₀, 𝔪₀, hC₀, hA₀, -, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hC₀3 : 1 ≤ C₀ ^ 3 := one_le_pow₀ hC₀
  refine ⟨18 * C₀ ^ 3, 3 * A₀ + 1, 𝔪₀, by linarith, by linarith, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT γ V ρ Φ K hΦ hΦK ω k hk hgood ν₀ F p p' ΔZ
    Δs w H
  have hs0 : 0 ≤ p.2 := lbg_time_nonneg g k
  have hsT : p.2 ≤ CT * Real.log 𝔪 := (lbg_time_le g k).trans hT
  have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
  obtain ⟨hY, hY𝔪, hβ1, -, hsome, hcont, hcapG, hGp, -⟩ :=
    hnode 𝔪 h𝔪 l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have hV1 : 1 ≤ V := lbg_V1
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C₀ := by linarith
  set c := C₀ * V ^ A₀ with hcdef
  have hVA0 : 1 ≤ V ^ A₀ := Real.one_le_rpow hV1 hA₀
  have hc1 : 1 ≤ c := by nlinarith
  have hpow : V ^ (3 * A₀ + 1) = (V ^ A₀) ^ 3 * V := by
    rw [Real.rpow_add hV0, Real.rpow_one, mul_comm 3 A₀, Real.rpow_mul hV0.le]
    norm_cast
  have hcap1 : 18 * V * c ^ 3 = 18 * C₀ ^ 3 * V ^ (3 * A₀ + 1) := by
    rw [hpow, hcdef]
    ring
  have hcC : c ≤ 18 * C₀ ^ 3 * V ^ (3 * A₀ + 1) := by
    rw [← hcap1]
    have : c ≤ c ^ 3 := le_self_pow₀ hc1 (by norm_num)
    nlinarith
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₀ * V ^ (-A₀)}
    with hW
  obtain ⟨hWo, hWc⟩ := lbg_W p (1 / C₀ * V ^ (-A₀))
  have hr0 : 0 < 1 / C₀ * V ^ (-A₀) := by positivity
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hΦK' : ∀ M : Site l → Site l → ℂ, ‖M‖ ≤ c → ∀ i ≤ (3 : ℕ),
      ‖iteratedFDeriv ℝ i Φ M‖ ≤ K := fun M hM i hi => hΦK M (hM.trans hcC) i hi
  have hFd : ContDiffOn ℝ 3 F W := lbg_comp hcont hΦ
  obtain ⟨hK0, hFcap⟩ := lbg_comp_caps hWo hcont hΦ hc1 hcapG hΦK'
  have hK6 : 6 * K * c ^ 3 ≤ K * (18 * C₀ ^ 3 * V ^ (3 * A₀ + 1)) := by
    rw [← hcap1]
    have : 0 ≤ K * c ^ 3 := by positivity
    nlinarith
  refine ⟨fun y y' => ?_, fun hball => ?_⟩
  · calc ‖H y y'‖ ≤ ‖iteratedFDeriv ℝ 2 F p‖ := lbg_quad_le hWo hFd hpW y y'
      _ ≤ 6 * K * c ^ 3 := hFcap p hpW 2 (by norm_num)
      _ ≤ _ := hK6
  have hγ0 : 0 ≤ γ := by
    have : 0 < 𝔪 := by linarith
    positivity
  obtain ⟨hv0, hvle, hvsub⟩ := lbg_stepVar g hγ0 k
  have hΔs0 : 0 ≤ Δs := sub_nonneg.mpr (lbg_time_mono g (Nat.le_succ k))
  have hrad : 1 / (18 * C₀ ^ 3) * V ^ (-(3 * A₀ + 1)) ≤ 1 / C₀ * V ^ (-A₀) := by
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)) (by positivity)
      (by positivity)
    rw [div_le_div_iff₀ (by positivity) hC0]
    have : C₀ ≤ C₀ ^ 3 := le_self_pow₀ hC₀ (by norm_num)
    linarith
  have hrad1 : 1 / C₀ * V ^ (-A₀) ≤ 1 := by
    have h1 : 1 / C₀ ≤ 1 := by rw [div_le_one hC0]; exact hC₀
    have h2 : V ^ (-A₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hball' : ‖ΔZ‖ + Δs < 1 / C₀ * V ^ (-A₀) := lt_of_lt_of_le hball hrad
  have hp'W : p' ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |p'.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact hball'
  have hroot : rootPath E γ ρ m g ω k = some ν₀ := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hgood.1
    change rootPath E γ ρ m g ω k = some ((rootPath E γ ρ m g ω k).getD 0)
    rw [hv]
    rfl
  have hsucc := rootPath_succ_eq E γ ρ m g ω k ν₀ hroot (hsome p' hp'W)
  refine ⟨hGp.symm, ?_, ?_⟩
  · change (branchData 𝔪 E (1 / 𝔪) (fun _ => (rootPath E γ ρ m g ω (k + 1)).getD 0) p').G = _
    rw [hsucc]
    rfl
  have hΔs1 : p'.2 - p.2 ≤ 1 := by
    have := norm_nonneg ΔZ
    change Δs ≤ 1
    linarith
  have hv : |g.stepVarN γ k - remVar γ p.2 * (p'.2 - p.2)| ≤
      remVar γ p.2 * (p'.2 - p.2) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub
  have ht := branch_step_taylor (X := F) (W := W) (p := p) (q := p') (γ := γ)
    (K := 6 * K * c ^ 3) (v := g.stepVarN γ k) hWo hWc hFd hpW hp'W
    (fun r hr => ⟨hFcap r hr 2 (by norm_num), hFcap r hr 3 le_rfl⟩) hγ0 hΔs0 hΔs1 hv
  have e4 : fderiv ℝ (fun Z => F (Z, p.2)) p.1 (p'.1 - p.1) =
      ∑ y, (ΔZ y : ℂ) * lowBarrierGrid_d1 F p y := by
    change fderiv ℝ (fun Z => F (Z, p.2)) p.1 ΔZ = _
    conv_lhs => rw [← Finset.univ_sum_single ΔZ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (ΔZ y) = ΔZ y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := gridX_succ_sub g γ k hk ω
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => p'.1 - p.1) =
      (g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) := by
    change iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => ΔZ) = _
    rw [iteratedFDeriv_two_apply, lbg_bilin, hZ]
    simp only [dotProduct, mulVec, Finset.mul_sum, H, lowBarrierGrid_d2, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have hs : ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * (Real.sqrt (g.stepVarN γ k) : ℝ) =
        (g.stepVarN γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    push_cast
    linear_combination (↑(drawAt ω k y) * ↑(drawAt ω k y') *
      (fderiv ℝ (fderiv ℝ fun Z => F (Z, p.2)) p.1 (Pi.single y 1)) (Pi.single y' 1)) * hs
  have e6 : H.trace = ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1
      (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, H, lowBarrierGrid_d2, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← e4, e6]
  rw [e5] at ht
  have hcard := lbg_card (l := l)
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0 (Real.exp_pos _).le
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) := by positivity
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (6 * K * c ^ 3) ≤
      K * (18 * C₀ ^ 3 * V ^ (3 * A₀ + 1)) := by
    rw [hcard, ← hcap1]
    have h1 : (2 + V * remVar γ p.2) ≤ 3 * V := by nlinarith
    have h2 : 0 ≤ K * c ^ 3 := by positivity
    nlinarith
  have eΔ : ((p'.2 - p.2 : ℝ) : ℂ) = (Δs : ℂ) := rfl
  rw [eΔ] at ht
  calc _ = ‖F p' - F p - (Δs : ℂ) * gen γ F p -
        fderiv ℝ (fun Z => F (Z, p.2)) p.1 (p'.1 - p.1) -
        (1 / 2 : ℂ) * ((g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) -
          (g.stepVarN γ k : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1
            (fun _ => Pi.single y 1))‖ := by
        congr 1
        push_cast
        ring
    _ ≤ _ := ht
    _ ≤ K * (18 * C₀ ^ 3 * V ^ (3 * A₀ + 1)) * (‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hK hR
    _ = _ := by ring

/-- The stopped coefficients of `Φ(G̃)` are predictable: for `Φ` of class `C³`, the stopped
first- and second-order coefficients at node `j` are measurable for the past at `j`. -/
theorem lowBarrierGrid_measurable (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ Φ : (Site l → Site l → ℂ) → ℂ, ContDiff ℝ 3 Φ → ∀ j : ℕ,
      (∀ y, Measurable[gridPast j] (lowBarrierGrid_lin (Ωs := Ωs) E 𝔪 cg ρ m g Φ j y)) ∧
      Measurable[gridPast j] (lowBarrierGrid_quad (Ωs := Ωs) E 𝔪 cg ρ m g Φ j) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₀, A₀, 𝔪₀, hC₀, -, -, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨𝔪₀, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT ρ Φ hΦ j
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  have hZ : Measurable[gridPast j] (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    lbg_gridX_measurable g _ le_rfl
  obtain ⟨hsome, hν⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j
  have hpν : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    fun z hz => (hz.prodMk measurable_const).prodMk hν
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j} with hSdef
  have hS : MeasurableSet[gridPast j] S :=
    (hsome (measurableSet_singleton true)).inter (hpν _ hZ (lbg_margin_measurable E 𝔪 cg m))
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := lbg_V1
  have hr0 : 0 < 1 / C₀ * ((l : ℝ) ^ 2) ^ (-A₀) := by
    have : 0 < C₀ := by linarith
    positivity
  have hcs : ∀ ω ∈ S, ContDiffOn ℝ 3 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
      {q | ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
        |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| < 1 / C₀ * ((l : ℝ) ^ 2) ^ (-A₀)} :=
    fun ω hω => lbg_comp (hnode 𝔪 h𝔪 l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (lbg_time_nonneg g j)
      ((lbg_time_le g j).trans hT) hω.2).2.2.2.2.2.1 hΦ
  have hfm : ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable[gridPast j] z →
      Measurable[gridPast j] (fun ω => Φ (lowBarrierGrid_fn E 𝔪 ρ
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j))) :=
    fun z hz => by
      have h0 := hpν z hz
      have h1 : Measurable[gridPast j] (fun ω => lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j)) := by
        refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
        have h2 : Measurable[gridPast j] ((fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
            lowBarrierGrid_fn E 𝔪 ρ q.2 q.1 a b) ∘ (fun ω : GridSpace (Site l) n Ωs =>
              (((z ω, gridTime g j), (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) :
                ((Site l → ℝ) × ℝ) × (Site l → ℂ)))) := by
          have h3 := lbg_fn_measurable (l := l) E 𝔪 ρ a b
          exact Measurable.comp h3 h0
        exact h2
      exact Measurable.comp (g := Φ) hΦ.continuous.measurable h1
  refine ⟨fun y => ?_, ?_⟩
  · have e : (fun ω => lowBarrierGrid_lin E 𝔪 cg ρ m g Φ j y ω) =
        S.indicator (fun ω => fderiv ℝ (fun Z => Φ (lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j)))
          (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [lowBarrierGrid_lin, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [lowBarrierGrid_lin, h, ↓reduceIte]
    change Measurable (fun ω => lowBarrierGrid_lin E 𝔪 cg ρ m g Φ j y ω)
    rw [e]
    refine lbg_meas_fderiv hS _ (fun t => hfm _ (hZ.add measurable_const)) fun ω hω => ?_
    exact (lbg_slice (hcs ω hω) (by simpa using hr0)).differentiableAt (by norm_num)
  · refine Measurable.of_eval_matrix _ fun y y' => ?_
    have e : (fun ω => lowBarrierGrid_quad E 𝔪 cg ρ m g Φ j ω y y') =
        S.indicator (fun ω => iteratedFDeriv ℝ 2 (fun Z => Φ (lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j)))
          (gridX g (1 / 𝔪) j ω) ![Pi.single y 1, Pi.single y' 1]) := by
      funext ω
      by_cases h : comparisonStep_good E 𝔪 cg ρ m g ω j
      · rw [Set.indicator_of_mem (show ω ∈ S from h)]
        simp only [lowBarrierGrid_quad, h, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
        simp only [lowBarrierGrid_quad, h, ↓reduceIte]
        rfl
    rw [e]
    refine lbg_meas_fderiv2 hS _ _ hr0
      (fun t t' => hfm _ ((hZ.add measurable_const).add measurable_const))
      (fun ω hω z hz => (lbg_slice (hcs ω hω) hz).differentiableAt (by norm_num))
      fun ω hω => ?_
    exact ((lbg_slice (hcs ω hω) (by simpa using hr0)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)

/-- The exact noise of (13.21) for the entries of `G̃`: at a state `p` with
`0 ≤ s ≤ C_T log 𝔪` where the node conditions hold at the root `ν₀`, the first-order
coefficient of `G̃_ab` in the direction `Z_y` is `−(G̃ diag(Se_y) G̃)_ab`, `S = (I − Q)⁻¹`, and
`‖S‖ ≤ C_S`. -/
theorem lowBarrierGrid_noise (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ CS 𝔪₁ : ℝ, 0 < CS ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    (∀ a b y : Site l, lowBarrierGrid_d1 (fun q => lowBarrierGrid_fn E 𝔪 ρ ν₀ q a b) p y =
        -(d.G * diagonal (fun i => physS d i y) * d.G) a b) ∧
      OpNormLe (physS d) CS := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪b, -, hbr⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C₀, A₀, 𝔪₀, -, -, -, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  refine ⟨4 / min 1 cg, max 𝔪b 𝔪₀, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg ρ d
  have h𝔪b : 𝔪b ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪₀ : 𝔪₀ ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  obtain ⟨hY, hY𝔪, -⟩ := hnode 𝔪 h𝔪₀ l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨hst, hνp, -⟩ := hbr 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have hY0 : 0 < m.im := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hroot : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ := hmarg.1
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0
    with hνdef
  have hνp' : ν p = ν₀ := hνp
  have hinvcl : InvBound (clData E (1 / 𝔪) m.im p ν₀) (4 / min 1 cg) := by
    have h := hst.2.2.2.2.2.1
    have e : branchCl E (1 / 𝔪) m.im ν p = clData E (1 / 𝔪) m.im p ν₀ := by
      simp only [branchCl]
      exact congrArg (clData E (1 / 𝔪) m.im p) hνp'
    rw [e] at h
    exact h
  have hQeq : analyticQ (clData E (1 / 𝔪) m.im p ν₀).G (clData E (1 / 𝔪) m.im p ν₀).β =
      analyticQ d.G d.β := by
    ext a b
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0.ne'
    simp only [analyticQ, of_apply, clData, d, branchData, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  have hh1 : 0 < (clData E (1 / 𝔪) m.im p ν₀).h := by
    change 0 < m.im ^ 2 * remVar (1 / 𝔪) p.2 / (1 / (1 / 𝔪 * m.im))
    have : 0 < remVar (1 / 𝔪) p.2 := mul_pos (by positivity) (Real.exp_pos _)
    positivity
  have hy1 : ∀ x, 0 < (clData E (1 / 𝔪) m.im p ν₀).y x := fun x => by
    change 0 < (ν₀ x / (m.im : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY0
  rw [invBound_iff_opNormLe _ _ hh1 hy1, hQeq] at hinvcl
  obtain ⟨hdet, hS⟩ := hinvcl
  refine ⟨fun a b y => ?_, hS⟩
  have hdd : branchData (1 / (1 / 𝔪)) E (1 / 𝔪) ν p = d := by
    simp only [one_div_one_div, d, branchData, hνp']
  have hh2 : 0 < (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) ν p).h := by
    change 0 < remVar (1 / 𝔪) p.2 / (1 / (1 / 𝔪))
    have : 0 < remVar (1 / 𝔪) p.2 := mul_pos (by positivity) (Real.exp_pos _)
    positivity
  have hy2 : ∀ x, 0 < (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) ν p).y x := fun x => by
    change 0 < (ν p x).im
    rw [hνp']
    exact hroot.2.2 x
  have hinvb : InvBound (branchData (1 / (1 / 𝔪)) E (1 / 𝔪) ν p) (4 / min 1 cg) := by
    rw [invBound_iff_opNormLe _ _ hh2 hy2, hdd]
    exact ⟨hdet, hS⟩
  have hphys := cl_physical (by positivity : (0 : ℝ) < 1 / 𝔪) hst.2.2.2.1 (p := p)
    hst.2.2.2.2.1 hinvb.1
  simp only [hdd] at hphys
  have hn := congrFun (congrFun (hphys.1 y) a) b
  simp only [noiseM, noiseCoef, of_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul] at hn
  have hβ : d.β = remVar (1 / 𝔪) p.2 := rfl
  have hβ0 : 0 < remVar (1 / 𝔪) p.2 := mul_pos (by positivity) (Real.exp_pos _)
  have hsq : ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ0).ne'
  rw [hβ] at hn
  refine mul_left_cancel₀ hsq ?_
  change _ * fderiv ℝ (fun Z => (branchData 𝔪 E (1 / 𝔪) ν (Z, p.2)).G a b) p.1
    (Pi.single y 1) = _
  convert hn using 1
  · rfl
  · rw [mul_neg]

/-! ### The normalized maximal step -/

/-- Abel summation with increasing weights `0 ≤ b_{k₀} ≤ ⋯ ≤ b_k`: if `|X_i| ≤ c` on
`k₀ ≤ i ≤ k`, then `∑_{k₀≤j<k} b_j(X_{j+1} − X_j) ≤ 2b_kc`. -/
private theorem lbg_abel (b X : ℕ → ℝ) (hbm : Monotone b) (hb : ∀ j, 0 ≤ b j) {c : ℝ}
    {k₀ k : ℕ} (hk : k₀ ≤ k) (hX : ∀ i, k₀ ≤ i → i ≤ k → |X i| ≤ c) :
    ∑ j ∈ Finset.Ico k₀ k, b j * (X (j + 1) - X j) ≤ 2 * b k * c := by
  have key : ∀ k', k₀ ≤ k' → k' ≤ k →
      |(∑ j ∈ Finset.Ico k₀ k', b j * (X (j + 1) - X j)) - b k' * X k'| ≤ b k' * c := by
    intro k' hk'
    induction k', hk' using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.Ico_self, Finset.sum_empty, zero_sub, abs_neg, abs_mul, abs_of_nonneg (hb _)]
      exact mul_le_mul_of_nonneg_left (hX k₀ le_rfl hk) (hb _)
    | succ k' hk' ih =>
      intro hk'1
      rw [Finset.sum_Ico_succ_top hk']
      have h1 := ih (by omega)
      have h2 := hX (k' + 1) (by omega) hk'1
      have hb' : b k' ≤ b (k' + 1) := hbm (Nat.le_succ k')
      have e : (∑ j ∈ Finset.Ico k₀ k', b j * (X (j + 1) - X j)) + b k' * (X (k' + 1) - X k') -
          b (k' + 1) * X (k' + 1) = ((∑ j ∈ Finset.Ico k₀ k', b j * (X (j + 1) - X j)) -
            b k' * X k') + (b k' - b (k' + 1)) * X (k' + 1) := by ring
      rw [e]
      calc _ ≤ |(∑ j ∈ Finset.Ico k₀ k', b j * (X (j + 1) - X j)) - b k' * X k'| +
            |(b k' - b (k' + 1)) * X (k' + 1)| := abs_add_le _ _
        _ ≤ b k' * c + (b (k' + 1) - b k') * c := by
            rw [abs_mul, abs_of_nonpos (a := b k' - b (k' + 1)) (by linarith)]
            have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ -(b k' - b (k' + 1)))
            linarith
        _ = b (k' + 1) * c := by ring
  have h := key k hk le_rfl
  have h2 : |b k * X k| ≤ b k * c := by
    rw [abs_mul, abs_of_nonneg (hb _)]
    exact mul_le_mul_of_nonneg_left (hX k hk le_rfl) (hb _)
  have := (abs_le.mp h).2
  have := (abs_le.mp h2).2
  linarith

/-- The normalized maximal step of §13.8, for a scalar process: for predictable
coefficients `a_j` with bracket cap `∑_jv_j∑_ya_j(y)² ≤ σ²`, predictable real matrices `H_j`
with entries at most `h`, and weights `0 < b_0 ≤ b_1 ≤ ⋯`, outside probability
`2e^{−r²/(2σ²)} + 12V⁴h²(∑_jv_j²)/r′²`, `V = l²`, no real sequence `F` with
`F_{j+1} − F_j ≤ b_j(√v_j∑_ya_j(y)g_j(y) + (v_j/2)(g_jᵀH_jg_j − tr H_j)) + e_j`, `e_j ≥ 0`, on
`k₀ ≤ j < k ≤ n` has `F_k > F_{k₀} + b_k(4r + 2r′ + ∑_{k₀≤j<k}e_j/b_j)` (Abel summation with
weights `b_j`, "twice the primitive maximum", and the maximal inequalities of the Gaussian sum
and chaos). -/
theorem lowBarrierGrid_scalarTail {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ}
    (hγ : 0 < γ) (a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ)
    (ha : ∀ j, Measurable[gridPast j] (a j))
    (H : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hHm : ∀ j, Measurable[gridPast j] (H j)) {σ h r r' : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hr' : 0 < r')
    (hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2)
    (hH : ∀ j ω y y', |H j ω y y'| ≤ h) (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (hbm : Monotone b) :
    (gridMeasure P).real {ω | ∃ (k₀ k : ℕ) (F e : ℕ → ℝ), k₀ ≤ k ∧ k ≤ n ∧
        (∀ j, k₀ ≤ j → j < k → 0 ≤ e j ∧
          F (j + 1) - F j ≤ b j * (Real.sqrt (g.stepVarN γ j) * (∑ y, a j ω y * drawAt ω j y) +
            g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - (H j ω).trace)) + e j) ∧
        F k₀ + b k * (4 * r + 2 * r' + ∑ j ∈ Finset.Ico k₀ k, e j / b j) < F k} ≤
      2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) +
        12 * (Fintype.card (Site l) : ℝ) ^ 4 * h ^ 2 *
          (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r' ^ 2 := by
  set M : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => ∑ j ∈ Finset.range i,
    Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * drawAt ω j y with hM
  set Q : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => ∑ j ∈ Finset.range i,
    g.stepVarN γ j * (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - Matrix.trace (H j ω)) with hQ
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ (k₀ k : ℕ) (F e : ℕ → ℝ), k₀ ≤ k ∧ k ≤ n ∧
        (∀ j, k₀ ≤ j → j < k → 0 ≤ e j ∧
          F (j + 1) - F j ≤ b j * (Real.sqrt (g.stepVarN γ j) * (∑ y, a j ω y * drawAt ω j y) +
            g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - (H j ω).trace)) + e j) ∧
        F k₀ + b k * (4 * r + 2 * r' + ∑ j ∈ Finset.Ico k₀ k, e j / b j) < F k} ⊆
      {ω | ∃ _c : Unit, ∃ k ≤ n, r ≤ |M k ω|} ∪ {ω | ∃ _c : Unit, ∃ k ≤ n, r' ≤ |Q k ω|} := by
    intro ω hω
    obtain ⟨k₀, k, F, e, hkk, hkn, hinc, hlt⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    obtain ⟨hA, hB⟩ := hcon
    have hb0 : ∀ j, 0 ≤ b j := fun j => (hb j).le
    have h1 := lbg_abel b (fun i => M i ω) hbm hb0 hkk
      (fun i _ hi => (hA () i (hi.trans hkn)).le)
    have h2 := lbg_abel b (fun i => Q i ω / 2) hbm hb0 (c := r' / 2) hkk
      (fun i _ hi => by
        rw [abs_div, abs_two]
        linarith [hB () i (hi.trans hkn)])
    have he : ∑ j ∈ Finset.Ico k₀ k, e j ≤ b k * ∑ j ∈ Finset.Ico k₀ k, e j / b j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have he0 := (hinc j hj1 hj2).1
      have hbj : b j ≤ b k := hbm hj2.le
      rw [mul_div_assoc']
      rw [le_div_iff₀ (hb j)]
      nlinarith
    have htel : F k - F k₀ = ∑ j ∈ Finset.Ico k₀ k, (F (j + 1) - F j) :=
      (Finset.sum_Ico_sub F hkk).symm
    have hsum : ∑ j ∈ Finset.Ico k₀ k, (F (j + 1) - F j) ≤
        ∑ j ∈ Finset.Ico k₀ k, (b j * (M (j + 1) ω - M j ω) +
          b j * (Q (j + 1) ω / 2 - Q j ω / 2) + e j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have h := (hinc j hj1 hj2).2
      have eM : M (j + 1) ω - M j ω =
          Real.sqrt (g.stepVarN γ j) * ∑ y, a j ω y * drawAt ω j y := by
        simp only [hM, Finset.sum_range_succ]
        ring
      have eQ : Q (j + 1) ω / 2 - Q j ω / 2 = g.stepVarN γ j / 2 *
          (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - (H j ω).trace) := by
        simp only [hQ, Finset.sum_range_succ]
        ring
      rw [eM, eQ]
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hr0 : 0 ≤ b k * r := mul_nonneg (hb0 k) hr
    have hr0' : 0 ≤ b k * r' := mul_nonneg (hb0 k) hr'.le
    have : F k ≤ F k₀ + b k * (4 * r + 2 * r' + ∑ j ∈ Finset.Ico k₀ k, e j / b j) := by
      nlinarith
    linarith
  have hA := typicalImproveSteps_mart P g hγ (κ := Unit) (fun _ => a) (fun _ => ha) hσ hr
    (fun _ => hcap)
  have hB := typicalImproveSteps_chaos P g (γ := γ) hr' (κ := Unit) (fun _ => H)
    (fun _ => hHm) (fun _ => hH)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one, one_mul] at hA hB
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hA hB

end Anderson2D.Evol
