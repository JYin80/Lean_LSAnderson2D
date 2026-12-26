module

public import AndersonEdge.Stage.ProcessRoot
public import Anderson2D.Stage.Displacement

/-!
# The observables of the displacement tests at the variance `γ` (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- The observable `V_j` of the tests of §18.2 [inw:12.2] at the length factor of the node, whose
time `log(Y²γ/β)` is read from the width `β` of the state. -/
def displacement_obsV (Y γ 𝔟 s₀ : ℝ) (j : ℕ) (d₀ d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  displacementDrift_obs (capLen 𝔟 s₀ (Real.log (Y ^ 2 * γ / d₀.β))) j d

/-- The width `β = Y²γe^{−t}` of a state gives back its time `t`. -/
theorem displacementTest_time {Y γ t : ℝ} (hY : Y ≠ 0) (hγ : γ ≠ 0) :
    Real.log (Y ^ 2 * γ / (Y ^ 2 * remVar γ t)) = t := by
  have : Y ^ 2 * γ / (Y ^ 2 * remVar γ t) = Real.exp t := by
    rw [remVar, Real.exp_neg]
    field_simp
  rw [this, Real.log_exp]

/-! ### Measurability of the data of a state -/

/-- A measurable family of inequalities between continuous functions of a vector is a measurable
condition. -/
private theorem displacementTest_meas_forall {α : Type*} {mα : MeasurableSpace α}
    (f g : α → (Site l → ℂ) → ℝ) (hf : ∀ v, Measurable fun a => f a v)
    (hg : ∀ v, Measurable fun a => g a v) (hfc : ∀ a, Continuous (f a))
    (hgc : ∀ a, Continuous (g a)) : MeasurableSet {a | ∀ v, f a v ≤ g a v} := by
  have e : {a | ∀ v, f a v ≤ g a v} = ⋂ n, {a | f a (TopologicalSpace.denseSeq (Site l → ℂ) n) ≤
      g a (TopologicalSpace.denseSeq (Site l → ℂ) n)} := by
    ext a
    refine ⟨fun h => Set.mem_iInter.2 fun n => h _, fun h v => ?_⟩
    exact (TopologicalSpace.denseRange_denseSeq (Site l → ℂ)).induction_on
      (p := fun v => f a v ≤ g a v) v (isClosed_le (hfc a) (hgc a))
      fun n => (Set.mem_iInter.1 h n :)
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_le (hf _) (hg _)

/-- The entries of a power of a measurable matrix are measurable. -/
private theorem displacementTest_meas_pow {α : Type*} {mα : MeasurableSpace α}
    {M : α → Matrix (Site l) (Site l) ℝ} (h : ∀ a b, Measurable fun x => M x a b) (j : ℕ) :
    ∀ a b, Measurable fun x => (M x ^ j) a b := by
  induction j with
  | zero => exact fun a b => by simp only [pow_zero]; exact measurable_const
  | succ j ih =>
    intro a b
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun y _ => (ih a y).mul (h y b)

/-- The masses, `C`, `D` and `𝒫` of a state with measurable `G` and `ν` are measurable. -/
private theorem displacementTest_meas_data {α : Type*} {mα : MeasurableSpace α} (M β : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ}
    (hG : ∀ a b, Measurable fun x => G x a b) (hν : ∀ a, Measurable fun x => ν x a) :
    (∀ a, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).mass a) ∧
    (∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).C a b) ∧
    (∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).D a b) ∧
    ∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).P a b := by
  have hy : ∀ a, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).y a := fun a =>
    Complex.measurable_im.comp (hν a)
  have hmass : ∀ a, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).mass a := fun a => by
    simp only [RespData.mass, RespData.h]
    exact measurable_const.mul ((hy a).pow_const 2)
  have hsq : ∀ a, Measurable fun x =>
      ((Real.sqrt ((⟨M, β, G x, ν x⟩ : RespData l).y a) : ℝ) : ℂ) := fun a =>
    Complex.measurable_ofReal.comp (hy a).sqrt
  have hC : ∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).C a b := fun a b => by
    simp only [RespData.C, of_apply]
    exact ((measurable_const.mul (hsq a)).mul (hG a b)).mul (hsq b)
  have hD : ∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).D a b := fun a b => by
    simp only [RespData.D]
    exact ((hC a b).norm.pow_const 2).div ((measurable_const.mul (hmass a)).mul (hmass b))
  refine ⟨hmass, hC, hD, fun a b => ?_⟩
  simp only [RespData.P]
  exact (hmass b).mul (hD a b)

/-- The mass scale of the state with the data `(K, β, G, ν)`. -/
private theorem displacementTest_state_m (M β : ℝ) (G : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) : (⟨M, β, G, ν⟩ : RespData l).m = M := rfl

/-- The width of the state with the data `(K, β, G, ν)`. -/
private theorem displacementTest_state_beta (M β : ℝ) (G : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) : (⟨M, β, G, ν⟩ : RespData l).β = β := rfl

/-- The distances `ρ` and `r` of a state are those of the state with the same `K` and `β` and zero
resolvent and field. -/
private theorem displacementTest_frozen (M β : ℝ) (G : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    (∀ x z, (⟨M, β, G, ν⟩ : RespData l).rho x z = (⟨M, β, 0, 0⟩ : RespData l).rho x z) ∧
      ∀ (R : ℝ) (x z : Site l), rDist (⟨M, β, G, ν⟩ : RespData l) R x z =
        rDist (⟨M, β, 0, 0⟩ : RespData l) R x z := by
  have h := state_scale_eq (d := (⟨M, β, 0, 0⟩ : RespData l))
    (d' := (⟨M, β, G, ν⟩ : RespData l))
    ((displacementTest_state_m M β G ν).trans (displacementTest_state_m M β 0 0).symm)
    ((displacementTest_state_beta M β G ν).trans (displacementTest_state_beta M β 0 0).symm)
  exact ⟨h.2.1, h.2.2.1⟩

/-- The observables `V_j` are Borel functions of the two states at fixed `K` and `β`. -/
theorem displacementTest_measObs (Y γ 𝔟 s₀ : ℝ) (j : ℕ) :
    stepTestProb_ObsBorel (displacement_obsV (l := l) Y γ 𝔟 s₀ j) := by
  intro m₁ β₁ m₂ β₂
  refine stp_meas_matrix.2 fun a b => ?_
  have hG : ∀ a b : Site l, Measurable fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
      (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) => q.2.1 a b := fun a b =>
    stp_meas_matrix.1 (measurable_fst.comp measurable_snd) a b
  have hν : ∀ a : Site l, Measurable fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
      (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) => q.2.2 a := fun a =>
    (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  obtain ⟨-, -, -, hP⟩ := displacementTest_meas_data m₂ β₂ hG hν
  unfold displacement_obsV displacementDrift_obs
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq, displacementDrift_V, (displacementTest_frozen m₂ β₂ _ _).2]
    refine Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun z _ => ?_)
    exact (displacementTest_meas_pow (fun u v => hP u v) j a z).mul measurable_const
  · simp only [diagonal_apply_ne _ hab]
    exact measurable_const

/-- The conditions `displacement_Good` of a node are measurable in `(G, ν)` at fixed `K` and
`β`. -/
theorem displacementTest_measGood {α : Type*} {mα : MeasurableSpace α} (𝔟 R KW : ℝ) (m : ℂ)
    (K β : ℝ) {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ}
    (hG : ∀ a b, Measurable fun x => G x a b) (hν : ∀ a, Measurable fun x => ν x a) :
    MeasurableSet {x | displacement_Good 𝔟 R KW m ⟨K, β, G x, ν x⟩} := by
  obtain ⟨hmass, hC, hD, hP⟩ := displacementTest_meas_data K β hG hν
  have hmul : ∀ (v : Site l → ℂ) (a : Site l),
      Measurable fun x => ((⟨K, β, G x, ν x⟩ : RespData l).C *ᵥ v) a := fun v a =>
    Finset.measurable_sum _ fun b _ => (hC a b).mul_const _
  have h1 : MeasurableSet {x | ∀ a, ‖(⟨K, β, G x, ν x⟩ : RespData l).ν a - m / (m.im : ℂ)‖ ≤
      1 / 4} := by
    have e : {x | ∀ a, ‖(⟨K, β, G x, ν x⟩ : RespData l).ν a - m / (m.im : ℂ)‖ ≤ 1 / 4} =
        ⋂ a, {x | ‖ν x a - m / (m.im : ℂ)‖ ≤ 1 / 4} := by
      ext x
      exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [e]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le ((hν a).sub_const _).norm measurable_const
  have h2 : MeasurableSet {x | OpNormLe (analyticQ (⟨K, β, G x, ν x⟩ : RespData l).G
      (⟨K, β, G x, ν x⟩ : RespData l).β) (1 / 4)} := by
    refine displacementTest_meas_forall
      (fun x v => ∑ a, ‖(analyticQ (G x) β *ᵥ v) a‖ ^ 2)
      (fun _ v => (1 / 4) ^ 2 * ∑ a, ‖v a‖ ^ 2) (fun v => ?_) (fun v => measurable_const)
      (fun x => ?_) (fun x => by fun_prop)
    · refine Finset.measurable_sum _ fun a _ => ((Finset.measurable_sum _ fun b _ => ?_).norm
        ).pow_const 2
      exact (measurable_const.mul ((hG a b).pow_const 2)).mul_const _
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
  have h3 : MeasurableSet {x | (⟨K, β, G x, ν x⟩ : RespData l).J 0 ≤
      (⟨K, β, G x, ν x⟩ : RespData l).m * 𝔟 ^ (-(dExp / 12))} := by
    refine measurableSet_le (Measurable.iSup fun a => ?_)
      (measurable_const : Measurable fun _ : α => K * 𝔟 ^ (-(dExp / 12)))
    simp only [(displacementTest_frozen K β _ _).1]
    exact Finset.measurable_sum _ fun b _ =>
      ((hmass b).mul measurable_const).mul ((hD a b).pow_const 2)
  have h4 : MeasurableSet {x | ∀ a, ∑ z,
      (1 + rDist (⟨K, β, G x, ν x⟩ : RespData l) R a z) ^ (800 : ℕ) *
        (⟨K, β, G x, ν x⟩ : RespData l).P a z ≤ KW} := by
    have e : {x | ∀ a, ∑ z, (1 + rDist (⟨K, β, G x, ν x⟩ : RespData l) R a z) ^ (800 : ℕ) *
        (⟨K, β, G x, ν x⟩ : RespData l).P a z ≤ KW} = ⋂ a, {x | ∑ z,
        (1 + rDist (⟨K, β, G x, ν x⟩ : RespData l) R a z) ^ (800 : ℕ) *
        (⟨K, β, G x, ν x⟩ : RespData l).P a z ≤ KW} := by
      ext x
      exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [e]
    refine MeasurableSet.iInter fun a => measurableSet_le
      (Finset.measurable_sum _ fun z _ => ?_) measurable_const
    simp only [(displacementTest_frozen K β _ _).2]
    exact measurable_const.mul (hP a z)
  have h5 : MeasurableSet {x | ∀ v : Site l → ℂ,
      wNorm 4 (⟨K, β, G x, ν x⟩ : RespData l).mass ((⟨K, β, G x, ν x⟩ : RespData l).C *ᵥ v) ≤
        (⟨K, β, G x, ν x⟩ : RespData l).m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) *
          Real.sqrt (∑ a, ‖v a‖ ^ 2)} := by
    refine displacementTest_meas_forall
      (fun x v => wNorm 4 (⟨K, β, G x, ν x⟩ : RespData l).mass
        ((⟨K, β, G x, ν x⟩ : RespData l).C *ᵥ v))
      (fun _ v => K ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) * Real.sqrt (∑ a, ‖v a‖ ^ 2))
      (fun v => ?_) (fun v => measurable_const) (fun x => ?_) (fun x => by fun_prop)
    · exact (Finset.measurable_sum _ fun a _ =>
        ((hmass a).pow_const _).mul ((hmul v a).norm.pow_const _)).pow_const _
    · unfold wNorm
      refine Continuous.rpow_const (continuous_finsetSum _ fun a _ => continuous_const.mul
        (Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num))) fun _ => Or.inr (by norm_num)
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-! ### The continuation branch at a node -/

/-- The continuation branch at a node and the caps of its derivatives, at the inverse cap `4/3`. -/
theorem displacementTest_branch : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ V ρ : ℝ)
      (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → (l : ℝ) ^ 2 ≤ V → 4000 / 3 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    ∃ U : Set ((Site l → ℝ) × ℝ),
      IsBranch' H0 E γ (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) U ∧ p ∈ U ∧
      (baseStep H0 E γ ρ p ν₀).getD 0 = ν₀ ∧
      BaseExpand_Prim H0 E γ (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) U V
        ((Cd + 16) * V ^ (A + 2)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch (4 / 3) (by norm_num)
  refine ⟨Cd, A, hCd, hA, ?_⟩
  intro l _ H0 E γ V ρ p ν₀ hH hγ hV hV4 hβV hroot hinv hcap hρ hρle
  obtain ⟨hbranch, hpU, hνp, hstep, -, hder⟩ := hbr l H0 E γ V ρ p ν₀ hH hγ hV hβV hroot hinv
    hcap hρ hρle
  have hV1 : 1 ≤ V := le_trans (by norm_num) hV4
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hV18' : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg hV0.le _
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ} with hU
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hst : ∀ q ∈ U, ∀ x, ‖(baseStep H0 E γ ρ q ν₀).getD 0 x - ν₀ x‖ ≤ ρ / 2 :=
    fun q hq => (hstep q hq).2
  obtain ⟨h, -⟩ := be_prim (H0 := H0) (E := E) (γ := γ) (V := V) (ρ := ρ) (Cd := Cd) (A := A)
    (p := p) (ν₀ := ν₀) (ν := fun q => (baseStep H0 E γ ρ q ν₀).getD 0) (U := U) hH hγ hV hβV
    hroot hcap hρV hCd hA hbranch hds hst hder
  exact ⟨U, hbranch, hpU, hνp, h⟩

/-! ### Caps of the derivatives of the moments along a base branch -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem displacementTest_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem displacementTest_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  have h := mul_le_mul hL1 (hfb q hq j hj) (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The cap of a finite sum. -/
private theorem displacementTest_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 : branchStep_cap U (fun q => f i q + ∑ k ∈ s, f k q) (T + s.card * T) := by
      refine ⟨add_nonneg h1.1 h2.1, h1.2.1.add h2.2.1, fun q hq j hj => ?_⟩
      have c1 : ContDiffAt ℝ j (f i) q :=
        (h1.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
      have c2 : ContDiffAt ℝ j (fun q => ∑ k ∈ s, f k q) q :=
        (h2.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
      rw [show (fun q => f i q + ∑ k ∈ s, f k q) = f i + fun q => ∑ k ∈ s, f k q from rfl,
        iteratedFDeriv_add_apply c1 c2]
      exact (norm_add_le _ _).trans (add_le_add (h1.2.2 q hq j hj) (h2.2.2 q hq j hj))
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem displacementTest_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t)
    {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv (𝕜 := ℝ) i t
  rw [show (fun t : ℝ => t⁻¹) = Inv.inv from rfl, h]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
    rw [e]
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  have hz0 : 0 ≤ t ^ (-1 - i : ℤ) := (zpow_pos ht0 _).le
  calc (i.factorial : ℝ) * t ^ (-1 - i : ℤ) ≤ 6 * δ⁻¹ ^ 4 :=
        mul_le_mul hf hz hz0 (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem displacementTest_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  have hK0 : 0 ≤ 36 * T ^ 3 * δ⁻¹ ^ 4 := by positivity
  refine ⟨hK0, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => displacementTest_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

end Caps

section CapsData

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The entries of `P^k` have caps `(8NK)^k` when those of `P` have caps `K`. -/
private theorem displacementTest_cap_mpow {U : Set E'} (hU : IsOpen U)
    {Pr : E' → Site l → Site l → ℝ} {K : ℝ}
    (hK : ∀ a b, branchStep_cap U (fun q => ((Pr q a b : ℝ) : ℂ)) K) (k : ℕ) (a b : Site l) :
    branchStep_cap U (fun q => ((((of (Pr q)) ^ k) a b : ℝ) : ℂ))
      ((8 * (Fintype.card (Site l) : ℝ) * K) ^ k) := by
  induction k generalizing b with
  | zero =>
    have h : branchStep_cap U (fun _ : E' => (((if a = b then 1 else 0 : ℝ)) : ℂ)) 1 :=
      be_cap_const (by split_ifs <;> simp)
    rw [pow_zero]
    refine displacementTest_cap_congr hU h fun q _ => ?_
    rw [pow_zero, Matrix.one_apply]
  | succ k ih =>
    have h1 : ∀ y ∈ (Finset.univ : Finset (Site l)), branchStep_cap U
        (fun q => ((((of (Pr q)) ^ k) a y : ℝ) : ℂ) * ((Pr q y b : ℝ) : ℂ))
        (8 * (8 * (Fintype.card (Site l) : ℝ) * K) ^ k * K) :=
      fun y _ => be_cap_mul hU (ih y) (hK y b)
    have h2 := displacementTest_cap_sum hU Finset.univ h1
    refine displacementTest_cap_congr hU (be_cap_mono h2 (le_of_eq ?_)) fun q _ => ?_
    · rw [Finset.card_univ, pow_succ]
      ring
    · rw [pow_succ, Matrix.mul_apply]
      push_cast
      simp only [of_apply]

/-- The cap of `∑_z (P^j)_az w_z` for constants `‖w_z‖ ≤ C`, when the entries of `P` have caps
`B`. -/
private theorem displacementTest_cap_row {U : Set E'} (hU : IsOpen U)
    {Pr : E' → Site l → Site l → ℝ} {B C : ℝ}
    (hB : ∀ a b, branchStep_cap U (fun q => ((Pr q a b : ℝ) : ℂ)) B) {w : Site l → ℂ}
    (hw : ∀ z, ‖w z‖ ≤ C) (j : ℕ) (a : Site l) :
    branchStep_cap U (fun q => ∑ z, ((((of (Pr q)) ^ j) a z : ℝ) : ℂ) * w z)
      ((Fintype.card (Site l) : ℝ) * (8 * (8 * (Fintype.card (Site l) : ℝ) * B) ^ j * C)) := by
  have h := displacementTest_cap_sum hU Finset.univ
    (f := fun z q => ((((of (Pr q)) ^ j) a z : ℝ) : ℂ) * w z)
    (T := 8 * (8 * (Fintype.card (Site l) : ℝ) * B) ^ j * C)
    fun z _ => be_cap_mul hU (displacementTest_cap_mpow hU hB j a z) (be_cap_const (hw z))
  rwa [Finset.card_univ] at h

/-- `𝒫_ab = β|G_ab|² y_b/y_a` when `K`, `β`, `y_a` and `y_b` are positive. -/
private theorem displacementTest_P_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (a b : Site l) (ha : 0 < d.y a) (hb : 0 < d.y b) :
    d.P a b = d.β * ‖d.G a b‖ ^ 2 * d.y b * (d.y a)⁻¹ := by
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * ‖d.G a b‖ ^ 2 * d.y b := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [RespData.P, RespData.D, hC, RespData.mass, RespData.mass, RespData.h]
  have := hm.ne'
  have := hβ.ne'
  have := ha.ne'
  have := hb.ne'
  field_simp

/-- The caps of `𝒫` of the states along a base branch. -/
private theorem displacementTest_cap_P {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (a b : Site l) :
    branchStep_cap U (fun q => (((Anderson2D.Stage.baseData H0 E γ Y q (ν q)).P a b : ℝ) : ℂ))
      (4718592 * T ^ 9) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hδ : 0 < (2 * V)⁻¹ := by positivity
  have hδ1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have him : ∀ x, branchStep_cap U (fun q => (ν q x).im) T := fun x =>
    displacementTest_cap_clm h.isOpen (h.cap_nu x) Complex.imCLM fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z
  have hrec : branchStep_cap U (fun q => ((ν q a).im)⁻¹) (576 * T ^ 5) := by
    have := displacementTest_cap_inv h.isOpen (him a) hT1 hδ hδ1 (fun q hq => (h.field q hq a).2)
    refine be_cap_mono this ?_
    rw [inv_inv]
    have h4 : (2 * V) ^ 4 ≤ 16 * T ^ 2 := by
      have e : (2 * V) ^ 4 = 16 * (V ^ 2) ^ 2 := by ring
      have : (V ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h.sq_le 2
      rw [e]
      linarith
    calc 36 * T ^ 3 * (2 * V) ^ 4 ≤ 36 * T ^ 3 * (16 * T ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 576 * T ^ 5 := by ring
  have hreal : ∀ {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ}, branchStep_cap U f K →
      branchStep_cap U (fun q => ((f q : ℝ) : ℂ)) K := fun {f K} hf =>
    displacementTest_cap_clm h.isOpen hf Complex.ofRealCLM fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real]
  have hc := be_cap_mul h.isOpen (be_cap_mul h.isOpen (be_obs_pNat h hY a b) (hreal (him b)))
    (hreal hrec)
  refine displacementTest_cap_congr h.isOpen (be_cap_mono hc (le_of_eq (by ring))) fun q hq => ?_
  have hy : ∀ x, (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).y x = (ν q x).im / Y := fun x => by
    simp only [RespData.y, Anderson2D.Stage.baseData, Complex.div_ofReal_im]
  have hy0 : ∀ x, 0 < (ν q x).im := fun x => lt_of_lt_of_le hδ (h.field q hq x).2
  have hm : 0 < (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).m := by
    simp only [Anderson2D.Stage.baseData]
    positivity
  have hβ : 0 < (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).β := by
    simp only [Anderson2D.Stage.baseData]
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hP := displacementTest_P_eq (Anderson2D.Stage.baseData H0 E γ Y q (ν q)) hm hβ a b
    (by rw [hy]; exact div_pos (hy0 a) hY) (by rw [hy]; exact div_pos (hy0 b) hY)
  rw [hP, hy, hy]
  simp only [pNat, of_apply]
  have h1 := (hy0 a).ne'
  have h2 : (ν q b).im / Y * ((ν q a).im / Y)⁻¹ = (ν q b).im * ((ν q a).im)⁻¹ := by
    field_simp
  have h3 : (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).β *
      ‖(Anderson2D.Stage.baseData H0 E γ Y q (ν q)).G a b‖ ^ 2 *
      ((ν q b).im / Y) * ((ν q a).im / Y)⁻¹ =
      (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).β *
        ‖(Anderson2D.Stage.baseData H0 E γ Y q (ν q)).G a b‖ ^ 2 *
        (ν q b).im * ((ν q a).im)⁻¹ := by
    rw [mul_assoc, h2, ← mul_assoc]
  rw [h3]
  push_cast
  ring

/-- `r_xz² ≤ l²` when `h ≤ 1` and `R ≥ 1`. -/
private theorem displacementTest_rDist_sq (d : RespData l) (hh : d.h ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    (x z : Site l) : rDist d R x z ^ 2 ≤ (l : ℝ) ^ 2 := by
  have hdist : torusDist x z ≤ l := by
    unfold torusDist cyclicDist
    exact max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
      ((min_le_left _ _).trans (ZMod.val_lt _).le)
  have h0 : 0 ≤ d.rho x z := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  refine pow_le_pow_left₀ (div_nonneg h0 (zero_le_one.trans hR)) ?_ 2
  calc rDist d R x z ≤ d.rho x z := div_le_self h0 hR
    _ ≤ (l : ℝ) * 1 := mul_le_mul (by exact_mod_cast hdist) (Real.sqrt_le_one.2 hh)
      (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    _ = l := mul_one _

/-- The lengths `r_xz` of the state of a base matrix at the time `s` are those of any state with
`K = 1/(γY)` and `β = Y²γe^{−s}`, whatever the potential and the root. -/
private theorem displacementTest_rDist_base {d : RespData l} {γ Y s : ℝ} (hm : d.m = 1 / (γ * Y))
    (hβ : d.β = Y ^ 2 * remVar γ s) (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (Z : Site l → ℝ)
    (ν : Site l → ℂ) (R : ℝ) (x z : Site l) :
    rDist (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν) R x z = rDist d R x z := by
  have h1 : (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν).m = 1 / (γ * Y) := by
    simp only [Anderson2D.Stage.baseData]
  have h2 : (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν).β = Y ^ 2 * remVar γ s := by
    simp only [Anderson2D.Stage.baseData]
  exact (state_scale_eq (d := d) (d' := Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν)
    (h1.trans hm.symm) (h2.trans hβ.symm)).2.2.1 R x z

/-- A cap on an open set of states `(Z, s)` bounds, on the slice of fixed `s`, the first and the
second derivatives in the potential. -/
private theorem displacementTest_slice {F : (Site l → ℝ) × ℝ → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) {K : ℝ} (hF : branchStep_cap U F K) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 ∧
      (∀ y, ‖fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1)‖ ≤ K) ∧
      ∀ y y', ‖iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1
        ![Pi.single y 1, Pi.single y' 1]‖ ≤ K := by
  obtain ⟨-, hcd, hb⟩ := hF
  have hat : ContDiffAt ℝ 3 F p := hcd.contDiffAt (hU.mem_nhds hp)
  have hι : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, p.2)) p.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨(hat.comp p.1 hι).of_le (by norm_num), fun y => ?_, fun y y' => ?_⟩
  · have h1 : ‖fderiv ℝ F p‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]
      exact hb p hp 1 (by norm_num)
    have hD : fderiv ℝ (fun Z => F (Z, p.2)) p.1 =
        (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) :=
      ((hat.differentiableAt (by norm_num)).hasFDerivAt.comp p.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv
    have h2 : ‖fderiv ℝ (fun Z => F (Z, p.2)) p.1‖ ≤ K := by
      rw [hD]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have := mul_le_mul h1 (ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ)
        (norm_nonneg _) ((norm_nonneg _).trans h1)
      rwa [mul_one] at this
    have h3 : ‖(Pi.single y 1 : Site l → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
    have := (fderiv ℝ (fun Z => F (Z, p.2)) p.1).le_of_opNorm_le_of_le h2 h3
    rwa [mul_one] at this
  · exact (stb_quad_le hU hcd hp y y').trans (hb p hp 2 (by norm_num))

end CapsData

/-- The jet of the moment observable along a base branch: at fixed time the entries of `V_j` are
`C²` in the potential, with first and second derivatives bounded by `K`. The lengths `r_xz` read a
state through its mass and width only (`state_scale_eq`), so they are constant in the potential. -/
theorem displacementTest_jet {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y V T R ρ : ℝ}
    {ν₀ : Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) U V T)
    (hγ : 0 < γ) (hY : 0 < Y) (hV : (l : ℝ) ^ 2 ≤ V) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hh : Y ^ 3 * γ ^ 2 * Real.exp (-p.2) ≤ 1) (hR : 1 ≤ R) {j n₀ : ℕ} (hj : j ≤ n₀) :
    let F := baseObsFn H0 E γ Y ρ (displacementDrift_obs R j) ν₀
    let K := 8 * (8 * 4718592 * T ^ 9 * V) ^ n₀ * V ^ 201
    ∀ a b : Site l, ContDiffAt ℝ 2 (fun Z => F (Z, p.2) a b) p.1 ∧
      (∀ y, ‖fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)‖ ≤ K) ∧
      ∀ y y', ‖iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
        ![Pi.single y 1, Pi.single y' 1]‖ ≤ K := by
  intro F K a b
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 ≤ V := by linarith
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨d₁, hm₁, hβ₁⟩ : ∃ d₁ : RespData l, d₁.m = 1 / (γ * Y) ∧ d₁.β = Y ^ 2 * remVar γ p.2 :=
    ⟨⟨1 / (γ * Y), Y ^ 2 * remVar γ p.2, 0, 0⟩, displacementTest_state_m _ _ _ _,
      displacementTest_state_beta _ _ _ _⟩
  have hh1 : d₁.h ≤ 1 := by
    have e : d₁.h = Y ^ 3 * γ ^ 2 * Real.exp (-p.2) := by
      simp only [RespData.h, hm₁, hβ₁, remVar]
      field_simp
    rw [e]
    exact hh
  have hw : ∀ z, ‖(if a = b then ((rDist d₁ R a z ^ (400 : ℕ) : ℝ) : ℂ) else 0)‖ ≤ V ^ 200 := by
    intro z
    split_ifs
    · rw [Complex.ofReal_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        show (400 : ℕ) = 2 * 200 by norm_num, pow_mul, sq_abs]
      exact pow_le_pow_left₀ (sq_nonneg _) ((displacementTest_rDist_sq d₁ hh1 hR a z).trans hV) _
    · rw [norm_zero]
      exact pow_nonneg hV0 _
  have hcap := displacementTest_cap_row h.isOpen
    (Pr := fun q u v => (Anderson2D.Stage.baseData H0 E γ Y q
      ((baseStep H0 E γ ρ q ν₀).getD 0)).P u v)
    (fun u v => displacementTest_cap_P h hγ hY u v) hw j a
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    rw [stb_card]
    exact hV
  have hbase : 1 ≤ 8 * 4718592 * T ^ 9 * V :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hT1)) hV1
  have hpow : (8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)) ^ j ≤
      (8 * 4718592 * T ^ 9 * V) ^ n₀ := by
    refine (pow_le_pow_left₀ (by positivity) ?_ j).trans (pow_le_pow_right₀ hbase hj)
    calc 8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)
        ≤ 8 * V * (4718592 * T ^ 9) := by gcongr
      _ = 8 * 4718592 * T ^ 9 * V := by ring
  have hK : (Fintype.card (Site l) : ℝ) *
      (8 * (8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)) ^ j * V ^ 200) ≤ K := by
    have e : K = V * (8 * (8 * 4718592 * T ^ 9 * V) ^ n₀ * V ^ 200) := by
      simp only [K]
      ring
    rw [e]
    gcongr
  have e : (fun Z => F (Z, p.2) a b) = fun Z => ∑ z, ((((of fun u v =>
      (Anderson2D.Stage.baseData H0 E γ Y (Z, p.2)
        ((baseStep H0 E γ ρ (Z, p.2) ν₀).getD 0)).P u v) ^ j) a z : ℝ) : ℂ) *
      (if a = b then ((rDist d₁ R a z ^ (400 : ℕ) : ℝ) : ℂ) else 0) := by
    funext Z
    simp only [F, baseObsFn, displacementDrift_obs, displacementDrift_V, diagonal_apply, pKer,
      displacementTest_rDist_base hm₁ hβ₁]
    split_ifs
    · rw [Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    · simp only [mul_zero, Finset.sum_const_zero]
  rw [e]
  exact displacementTest_slice h.isOpen (be_cap_mono hcap hK) hp

end

end AndersonEdge
