module

public import Anderson2D.Flow.BaseMassMaximal
public import Anderson2D.Flow.BaseSpatial
public import Anderson2D.Flow.GapMaximal

/-!
# The gap along the frozen process for a general base matrix

The maximal bound (5.35) for the analytic gap along the frozen process for `H₀ + diag Z`, with
`H₀` a real symmetric function of the history at the start node.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l] {n : ℕ}


/-! ### Measurability of the guard -/

/-- A condition `f a x ≤ g a x` for all `x` in a separable space, measurable in `a` and
continuous in `x`, cuts out a measurable set. -/
private theorem bgm_forall_measurable {α X : Type*} [MeasurableSpace α] [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] (f g : α → X → ℝ) (hf : ∀ x, Measurable fun a => f a x)
    (hg : ∀ x, Measurable fun a => g a x) (hfc : ∀ a, Continuous (f a))
    (hgc : ∀ a, Continuous (g a)) : MeasurableSet {a | ∀ x, f a x ≤ g a x} := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense X
  have e : {a | ∀ x, f a x ≤ g a x} = ⋂ x ∈ S, {a | f a x ≤ g a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hC : IsClosed {x | f a x ≤ g a x} := isClosed_le (hfc a) (hgc a)
    have hsub : closure S ⊆ {x | f a x ≤ g a x} := closure_minimal (fun x hx => h x hx) hC
    rw [hd.closure_eq] at hsub
    exact hsub (Set.mem_univ x)
  rw [e]
  exact MeasurableSet.biInter hS fun x _ => measurableSet_le (hf x) (hg x)


omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem bgm_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem bgm_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]
/-- The §5 guard for `H₀ + diag Z` at a fixed time is a Borel set of pairs of a real symmetric
`H₀` and a potential `Z`. -/
private theorem bgm_guard_measurable0 {E γ q J Ac KV KI V : ℝ} {kI : ℕ} (hγ : 0 < γ)
    (hq : 0 ≤ q ∧ q < 1) (s : ℝ) :
    MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      (p.2, s) ∈ rootDomain' p.1.1 E γ ∧
      RespGuard (stateData' p.1.1 E γ (p.2, s)) q J Ac KV KI kI ∧
      FieldCap (stateData' p.1.1 E γ (p.2, s)) V} := by
  obtain ⟨-, hmeas, hGmeas⟩ := rootField_smooth' (l := l) E γ hγ
  have hpair : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (p.1, (p.2, s)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hrf := hmeas.comp hpair
  have hGf := hGmeas.comp hpair
  have hν : ∀ a, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => rootField' p.1.1 E γ (p.2, s) a := fun a => hrf.eval
  have hG : ∀ i j, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.1 E γ (p.2, s)).G i j := fun i j => hGf.eval_matrix
  have hP : ∀ i j, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) =>
      fieldPencil (respHam' p.1.1 p.2) E (remVar γ s) (rootField' p.1.1 E γ (p.2, s)) i j := by
    intro i j
    have hH : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ) => p.1.1 i j :=
      (measurable_subtypeVal.comp measurable_fst).eval_matrix
    by_cases h : i = j
    · subst h
      simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
      exact ((hH.add (Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp
        measurable_snd))).sub measurable_const).sub (measurable_const.mul (hν i))
    · simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, smul_eq_mul, mul_zero, add_zero,
        sub_zero]
      exact hH
  have hdet : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) =>
      (fieldPencil (respHam' p.1.1 p.2) E (remVar γ s) (rootField' p.1.1 E γ (p.2, s))).det := by
    have hA : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ) => (fun i j =>
          fieldPencil (respHam' p.1.1 p.2) E (remVar γ s) (rootField' p.1.1 E γ (p.2, s)) i j :
            Site l → Site l → ℂ) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => hP i j
    have hc : Continuous fun f : Site l → Site l → ℂ => (Matrix.of f).det :=
      Continuous.matrix_det continuous_id
    exact hc.measurable.comp hA
  have hpos : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      IsPositiveRoot (respHam' p.1.1 p.2) E (remVar γ s) (rootField' p.1.1 E γ (p.2, s))} := by
    have h1 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        IsUnit (fieldPencil (respHam' p.1.1 p.2) E (remVar γ s)
          (rootField' p.1.1 E γ (p.2, s))).det} := by
      simp only [isUnit_iff_ne_zero]
      exact (measurableSet_eq_fun hdet measurable_const).compl
    have h2 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        ∀ x, rootField' p.1.1 E γ (p.2, s) x = (stateData' p.1.1 E γ (p.2, s)).G x x} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x => measurableSet_eq_fun (hν x) (hG x x)
    have h3 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        ∀ x, 0 < (rootField' p.1.1 E γ (p.2, s) x).im} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x =>
        measurableSet_lt measurable_const (Complex.measurable_im.comp (hν x))
    exact h1.inter (h2.inter h3)
  have hy : ∀ a, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.1 E γ (p.2, s)).y a := fun a =>
    Complex.measurable_im.comp (hν a)
  have hmass : ∀ a, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.1 E γ (p.2, s)).mass a := fun a => by
    change Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      remVar γ s / (1 / γ) * (stateData' p.1.1 E γ (p.2, s)).y a ^ 2
    exact ((hy a).pow_const 2).const_mul _
  have hC : ∀ a b, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.1 E γ (p.2, s)).C a b := fun a b => by
    change Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      ((remVar γ s : ℝ) : ℂ) * (Real.sqrt ((stateData' p.1.1 E γ (p.2, s)).y a) : ℂ) *
        (stateData' p.1.1 E γ (p.2, s)).G a b *
        (Real.sqrt ((stateData' p.1.1 E γ (p.2, s)).y b) : ℂ)
    exact (((Complex.measurable_ofReal.comp (hy a).sqrt).const_mul _).mul (hG a b)).mul
      (Complex.measurable_ofReal.comp (hy b).sqrt)
  have hD : ∀ a b, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.1 E γ (p.2, s)).D a b := fun a b =>
    ((hC a b).norm.pow_const 2).div (((hmass a).const_mul _).mul (hmass b))
  have hrho : ∀ (H : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) a b,
      (stateData' H E γ (Z, s)).rho a b =
        (torusDist a b : ℝ) * Real.sqrt (remVar γ s / (1 / γ)) := fun _ _ _ _ => rfl
  have hJm : ∀ k : ℕ, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.1 E γ (p.2, s)).J k := fun k => by
    change Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      ⨆ a, ∑ b, (stateData' p.1.1 E γ (p.2, s)).mass b *
        (stateData' p.1.1 E γ (p.2, s)).rho a b ^ (2 * k) *
          (stateData' p.1.1 E γ (p.2, s)).D a b ^ 2
    simp only [hrho]
    exact Measurable.iSup fun a => Finset.measurable_sum _ fun b _ =>
      ((hmass b).mul_const _).mul ((hD a b).pow_const 2)
  have hIm : ∀ k : ℕ, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.1 E γ (p.2, s)).I k := fun k => by
    change Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      ⨆ a, ∑ b, (stateData' p.1.1 E γ (p.2, s)).mass b *
        (1 + (stateData' p.1.1 E γ (p.2, s)).rho a b) ^ k *
          (stateData' p.1.1 E γ (p.2, s)).D a b
    simp only [hrho]
    exact Measurable.iSup fun a => Finset.measurable_sum _ fun b _ =>
      ((hmass b).mul_const _).mul (hD a b)
  have h2 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      OpNormLe (analyticQ (stateData' p.1.1 E γ (p.2, s)).G
        (stateData' p.1.1 E γ (p.2, s)).β) q} := by
    have hβ : ∀ (H : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ),
        (stateData' H E γ (Z, s)).β = remVar γ s := fun _ _ => rfl
    simp only [OpNormLe, analyticQ, mulVec, dotProduct, of_apply, hβ]
    refine bgm_forall_measurable _ _ (fun x => ?_) (fun x => measurable_const)
      (fun Z => by fun_prop) (fun Z => by fun_prop)
    exact Finset.measurable_sum _ fun a _ => (Finset.measurable_sum _ fun b _ =>
      (((hG a b).pow_const 2).const_mul _).mul_const _).norm.pow_const 2
  have h3 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      (stateData' p.1.1 E γ (p.2, s)).J 0 ≤ J} :=
    measurableSet_le (hJm 0) measurable_const
  have h4 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      ∀ x, wNorm 4 (stateData' p.1.1 E γ (p.2, s)).mass ((stateData' p.1.1 E γ (p.2, s)).C *ᵥ x) ≤
        Ac ^ 2 * wNorm (4 / 3) (stateData' p.1.1 E γ (p.2, s)).mass x} := by
    simp only [wNorm, mulVec, dotProduct]
    refine bgm_forall_measurable _ _ (fun x => ?_) (fun x => ?_) (fun Z => ?_) (fun Z => ?_)
    · exact (Finset.measurable_sum _ fun a _ => ((hmass a).pow_const _).mul
        ((Finset.measurable_sum _ fun b _ => (hC a b).mul_const _).norm.pow_const _)).pow_const _
    · exact ((Finset.measurable_sum _ fun a _ => ((hmass a).pow_const _).mul_const _).pow_const
        _).const_mul _
    · refine Continuous.rpow_const (continuous_finsetSum _ fun a _ => continuous_const.mul
        (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)))
        fun _ => Or.inr (by norm_num)
    · refine continuous_const.mul (Continuous.rpow_const (continuous_finsetSum _ fun a _ =>
        continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)))
        fun _ => Or.inr (by norm_num))
  have h5 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      (stateData' p.1.1 E γ (p.2, s)).I kI ≤ KI} :=
    measurableSet_le (hIm kI) measurable_const
  have h6 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      ∀ a, ∀ R : ℝ, 1 ≤ R → ∑ b, (if (stateData' p.1.1 E γ (p.2, s)).rho a b ≤ R then
        (stateData' p.1.1 E γ (p.2, s)).mass b else 0) ≤ KV * R ^ 2} := by
    simp only [hrho]
    have hc : IsClosed {c : Site l → ℝ | ∀ a, ∀ R : ℝ, 1 ≤ R →
        ∑ b, (if (torusDist a b : ℝ) * Real.sqrt (remVar γ s / (1 / γ)) ≤ R then c b else 0) ≤
          KV * R ^ 2} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun R => isClosed_iInter fun _ =>
        isClosed_le (continuous_finsetSum _ fun b _ => ?_) continuous_const
      exact continuous_if_const _ (fun _ => continuous_apply b) (fun _ => continuous_const)
    exact hc.measurableSet.preimage (Measurable.of_eval fun b => hmass b)
  have h7 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      1 / (stateData' p.1.1 E γ (p.2, s)).h ≤ (l : ℝ) ^ 2} := by
    change MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      1 / (remVar γ s / (1 / γ)) ≤ (l : ℝ) ^ 2}
    exact MeasurableSet.const _
  have h8 : MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      FieldCap (stateData' p.1.1 E γ (p.2, s)) V} := by
    simp only [FieldCap, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le ((hν a).norm.add (measurable_const.div (hy a))) measurable_const
  have e : {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      (p.2, s) ∈ rootDomain' p.1.1 E γ ∧
      RespGuard (stateData' p.1.1 E γ (p.2, s)) q J Ac KV KI kI ∧
      FieldCap (stateData' p.1.1 E γ (p.2, s)) V} =
      {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      IsPositiveRoot (respHam' p.1.1 p.2) E (remVar γ s) (rootField' p.1.1 E γ (p.2, s)) ∧
      RespGuard (stateData' p.1.1 E γ (p.2, s)) q J Ac KV KI kI ∧
      FieldCap (stateData' p.1.1 E γ (p.2, s)) V} := by
    ext p
    constructor
    · rintro ⟨⟨ν, q', hν⟩, hg, hc⟩
      refine ⟨?_, hg, hc⟩
      rw [(rootField_eq' p.1.2 hν hγ).2]
      exact hν.1
    · rintro ⟨hpos, hg, hc⟩
      exact ⟨⟨_, q, hpos, hq.1, hq.2, hg.1⟩, hg, hc⟩
  rw [e]
  exact hpos.inter ((h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7))))).inter h8)

/-- The §5 guard for `H₀ + diag Z` at node `k` is a Borel set of pairs of a real symmetric `H₀`
and a potential `Z`. -/
theorem bgm_guard_measurable {E γ q J Ac KV KI V : ℝ} {kI : ℕ} (hγ : 0 < γ)
    (hq : 0 ≤ q ∧ q < 1) (g : GridNodes n) (k : ℕ) :
    MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ respGuardSet' p.1.1 E γ q J Ac KV KI V kI g k} := by
  simp only [respGuardSet', Set.mem_ofPred_eq]
  exact bgm_guard_measurable0 hγ hq (gridTime g k)
/-! ### The guard bounds on `log Im ν_a` -/

/-- The derivative of a real function read as a complex one. -/
private theorem bgm_fderiv_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {Z : X} (hg : DifferentiableAt ℝ g Z) (v : X) :
    fderiv ℝ (fun Z' => ((g Z' : ℝ) : ℂ)) Z v = ((fderiv ℝ g Z v : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := g Z)).comp Z hg.hasFDerivAt
  have e : (fun Z' => ((g Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [e, h.fderiv]
  rfl

/-- The second derivative of a real function read as a complex one. -/
private theorem bgm_iter_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {Z : X} (hg : ContDiffAt ℝ 2 g Z) (m : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun Z' => ((g Z' : ℝ) : ℂ)) Z m =
      ((iteratedFDeriv ℝ 2 g Z m : ℝ) : ℂ) := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left Complex.ofRealCLM hg (i := 2) le_rfl
  have e : (fun Z' => ((g Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [e, h]
  rfl
/-! ### Node times and step variances -/

section Times


/-- Node times are monotone on `ℕ`. -/
theorem bgm_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ hab =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

/-- Node times are nonnegative. -/
private theorem bgm_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := bgm_time_mono g (Nat.zero_le k)
  have h0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  linarith

/-- The step variance is the drop of `β = γ e^{−s}` over the step, on all of `ℕ`. -/
private theorem bgm_stepVar_eq (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar gridTime
    congr 3
    · ext
      simp [min_eq_left h.le]
    · ext
      simp [min_eq_left (Nat.succ_le_of_lt h)]
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]

/-- A time step is at most the mesh. -/
theorem bgm_step_le_mesh (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh := by
    unfold GridNodes.mesh
    exact Real.iSup_nonneg fun i => sub_nonneg.2 (g.strictMono.monotone Fin.castSucc_lt_succ.le)
  by_cases h : k < n
  · have e : gridTime g (k + 1) - gridTime g k =
        g.time (Fin.succ ⟨k, h⟩) - g.time (Fin.castSucc ⟨k, h⟩) := by
      unfold gridTime
      congr 2
      · ext
        simp [min_eq_left (Nat.succ_le_of_lt h)]
      · ext
        simp [min_eq_left h.le]
    rw [e]
    exact le_ciSup (Finite.bddAbove_range
      (fun i : Fin n => g.time i.succ - g.time i.castSucc)) ⟨k, h⟩
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]
    exact hnn

/-- `0 ≤ v_k ≤ γ (s_{k+1} − s_k)`. -/
theorem bgm_stepVar_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := by
  rw [bgm_stepVar_eq]
  have hmono := bgm_time_mono g (Nat.le_succ k)
  have h0 := bgm_time_nonneg g k
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have he : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-(s' - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - (s' - s) ≤ Real.exp (-(s' - s)) := by
    linarith [Real.add_one_le_exp (-(s' - s))]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 < Real.exp (-s) := Real.exp_pos _
  unfold remVar
  rw [he]
  constructor
  · have : 0 ≤ Real.exp (-s) * (1 - Real.exp (-(s' - s))) := mul_nonneg h4.le (by linarith)
    nlinarith
  · have : Real.exp (-s) * (1 - Real.exp (-(s' - s))) ≤ 1 * (s' - s) :=
      mul_le_mul h3 (by linarith) (by linarith) zero_le_one
    nlinarith

/-- `Σ_{k ∈ [a, b)} (s_{k+1} − s_k) = s_b − s_a`. -/
private theorem bgm_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (gridTime g (k + 1) - gridTime g k) = gridTime g b - gridTime g a :=
  Finset.sum_Ico_sub (gridTime g) hab

/-- `Σ_{k ∈ [a, b)} v_k ≤ γ`. -/
private theorem bgm_sum_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k ≤ γ := by
  have e : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k =
      (-remVar γ (gridTime g b)) - (-remVar γ (gridTime g a)) := by
    rw [← Finset.sum_Ico_sub (fun k => -remVar γ (gridTime g k)) hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bgm_stepVar_eq]
    ring
  rw [e]
  have h1 : 0 ≤ remVar γ (gridTime g b) := mul_nonneg hγ (Real.exp_pos _).le
  have h2 : remVar γ (gridTime g a) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (bgm_time_nonneg g a))
    nlinarith
  linarith

/-- `v_k / β_{k+1} ≤ 3 (s_{k+1} − s_k)` for steps of length at most `1/2`. -/
private theorem bgm_stepVar_div (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (h1 : gridTime g (k + 1) - gridTime g k ≤ 1 / 2) :
    g.stepVarN γ k / remVar γ (gridTime g (k + 1)) ≤ 3 * (gridTime g (k + 1) - gridTime g k) := by
  have hβ : 0 < remVar γ (gridTime g (k + 1)) := mul_pos hγ (Real.exp_pos _)
  rw [div_le_iff₀ hβ, bgm_stepVar_eq]
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have hmono : s ≤ s' := bgm_time_mono g (Nat.le_succ k)
  unfold remVar
  have he : Real.exp (-s) = Real.exp (-s') * Real.exp (s' - s) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have h2 : Real.exp (s' - s) ≤ 1 + (s' - s) * Real.exp (s' - s) := by
    have := Real.add_one_le_exp (-(s' - s))
    have h3 : Real.exp (-(s' - s)) * Real.exp (s' - s) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s' - s)]
  have h4 : Real.exp (s' - s) ≤ 3 := by
    have h5 := Real.add_one_le_exp (-(s' - s))
    have h3 : Real.exp (-(s' - s)) * Real.exp (s' - s) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s' - s)]
  have h6 : 0 < γ * Real.exp (-s') := mul_pos hγ (Real.exp_pos _)
  have h7 : (s' - s) * Real.exp (s' - s) ≤ (s' - s) * 3 :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  nlinarith

end Times

/-! ### The frozen process and the box indicator -/

section Frozen

variable {ι : Type} [Fintype ι] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem bgm_succ (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ G x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ G x k₀ z₀ ω m).2 ∈ G (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ G x k₀ z₀ ω m).2) :=
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the frozen process. -/
private theorem bgm_move (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)) := by
  rw [bgm_succ, ite_eq_left ⟨hact.1, hact.2, hbox⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the frozen process stays and dies. -/
private theorem bgm_stay (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (false, (frozenSeq g γ G x k₀ z₀ ω m).2) := by
  rw [bgm_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at `j`: every earlier step was active with a bounded draw. -/
private theorem bgm_alive (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (j : ℕ)
    (h : (frozenSeq g γ G x k₀ z₀ ω j).1 = true) :
    ∀ t < j, frozenActive g γ G x k₀ z₀ t ω ∧ ∀ y, |drawAt ω (k₀ + t) y| ≤ x := by
  induction j with
  | zero => intro t ht; omega
  | succ j ih =>
    have hj : frozenActive g γ G x k₀ z₀ j ω ∧ ∀ y, |drawAt ω (k₀ + j) y| ≤ x := by
      by_contra hc
      rw [bgm_stay g γ G x k₀ z₀ ω j hc] at h
      exact Bool.false_ne_true h
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact ih hj.1.1 t ht
    · exact ht ▸ hj

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem bgm_drawAt_meas (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The box indicator is Borel. -/
private theorem bgm_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
private theorem bgm_integral_boxInd (x : ℝ) (y : ι) :
    ∫ w, boxInd x w * w y ∂stdGauss ι = 0 := by
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have h := hneg.integral_comp hemb (fun w => boxInd x w * w y)
  have hb : ∀ w : ι → ℝ, boxInd x (-w) = boxInd x w := fun w => by simp [boxInd, abs_neg]
  simp only [hb, Pi.neg_apply, mul_neg, integral_neg] at h
  linarith

/-- A linear functional of a box-truncated Gaussian step has mean `0` given the past. -/
private theorem bgm_lin_condExp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) (x c Kb : ℝ) (A : GridSpace ι n Ωs → ι → ℝ) (hA : Measurable[gridPast k] A)
    (hAb : ∀ ω y, |A ω y| ≤ Kb) :
    (gridMeasure P)[fun ω => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y |
      gridPast k] =ᵐ[gridMeasure P] 0 := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  by_cases h : k < n
  · set f : (ι → ℝ) → (ι → ℝ) → ℝ := fun a w => boxInd x w * c * ∑ y, a y * w y with hf
    have hd : ∀ ω : GridSpace ι n Ωs, drawAt ω k = ω.2.1 ⟨k, h⟩ := fun ω => dite_eq_left h
    have hfm : Measurable (Function.uncurry f) := by
      refine (((bgm_boxInd_meas x).comp measurable_snd).mul_const c).mul ?_
      exact Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp measurable_fst).mul
          ((measurable_pi_apply y).comp measurable_snd)
    have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 ⟨k, h⟩ :=
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    have hbd : ∀ ω, |f (A ω) (ω.2.1 ⟨k, h⟩)| ≤ |c| * ∑ y : ι, Kb * max x 0 := fun ω => by
      simp only [hf, boxInd]
      split_ifs with hb
      · rw [one_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ => ?_)) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul (hAb ω y) ((hb y).trans (le_max_left _ _)) (abs_nonneg _)
          ((abs_nonneg _).trans (hAb ω y))
      · rw [zero_mul, zero_mul, abs_zero]
        refine mul_nonneg (abs_nonneg _)
          (Finset.sum_nonneg fun y _ => mul_nonneg ?_ (le_max_right _ _))
        exact (abs_nonneg _).trans (hAb ω y)
    have hint : Integrable (fun ω => f (A ω) (ω.2.1 ⟨k, h⟩)) (gridMeasure P) :=
      Integrable.of_bound
        (hfm.comp ((hA.mono (gridPast_le _) le_rfl).prodMk hG)).aestronglyMeasurable
        _ (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hbd ω))
    have hce := grid_freeze P ⟨k, h⟩ A hA f hfm hint
    have e : (fun ω => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => f (A ω) (ω.2.1 ⟨k, h⟩) := funext fun ω => by simp only [hf, hd]
    rw [e]
    refine hce.trans (ae_of_all _ fun ω => ?_)
    simp only [hf, Pi.zero_apply]
    have hint2 : ∀ y, Integrable (fun w : ι → ℝ => boxInd x w * w y) (stdGauss ι) := fun y => by
      refine Integrable.of_bound
        ((bgm_boxInd_meas x).mul (measurable_pi_apply y)).aestronglyMeasurable
        (max x 0) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      unfold boxInd
      split_ifs with hb
      · rw [one_mul]; exact (hb y).trans (le_max_left _ _)
      · simp
    have e2 : (fun w : ι → ℝ => boxInd x w * c * ∑ y, A ω y * w y) =
        fun w => ∑ y, (c * A ω y) * (boxInd x w * w y) := funext fun w => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [e2, integral_finsetSum _ fun y _ => (hint2 y).const_mul _]
    exact Finset.sum_eq_zero fun y _ => by
      rw [integral_const_mul, bgm_integral_boxInd, mul_zero]
  · have e : (fun ω : GridSpace ι n Ωs => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => boxInd x (drawAt ω k) * c * 0 := funext fun ω => by
      simp [drawAt, dite_eq_right h]
    rw [e]
    simp only [mul_zero]
    rw [show (fun _ : GridSpace ι n Ωs => (0 : ℝ)) = 0 from rfl, condExp_zero]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the value of the frozen process. -/
private theorem bgm_move2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) := by
  rw [bgm_move g γ G x k₀ z₀ ω m hact hbox]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the value of the frozen process stays. -/
private theorem bgm_stay2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 := by
  rw [bgm_stay g γ G x k₀ z₀ ω m h]

/-- A draw in the box of half-width `x`, scaled by `√v`, has sup norm at most `√v · x`. -/
private theorem bgm_norm_le (v : ℝ) {x : ℝ} (hx : 0 ≤ x) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- The segment from `b` to `b + √v • w`, with `w` in the box, stays in the closed ball of radius
`√v · x`. -/
private theorem bgm_mem_ball (b : ι → ℝ) (v : ℝ) {x u : ℝ} (hx : 0 ≤ x)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    b + u • (Real.sqrt v • w) ∈ Metric.closedBall b (Real.sqrt v * x) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (bgm_norm_le v hx hw)

/-- Mean value bound: on a closed ball inside `U` where `‖DF‖ ≤ K`, `|F(y) − F(b)| ≤ K r`. -/
private theorem bgm_incr_le {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {b y : ι → ℝ} {r K : ℝ}
    (hball : Metric.closedBall b r ⊆ U)
    (hK : ∀ z ∈ Metric.closedBall b r, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F z‖ ≤ K)
    (hy : y ∈ Metric.closedBall b r) : |F y - F b| ≤ K * r := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.1 hy)
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self hr
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK b hb 1 (by simp))
  have hd : ∀ z ∈ Metric.closedBall b r, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hball hz))
  have hD : ∀ z ∈ Metric.closedBall b r, ‖fderiv ℝ F z‖ ≤ K := fun z hz => by
    rw [← norm_iteratedFDeriv_one]
    exact hK z hz 1 (by simp)
  have h := (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le hd hD hb hy
  rw [Real.norm_eq_abs, ← dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hy) hK0)

/-- A function `F(θ, Z)` that is Borel jointly, at measurable `θ` and `Z`, is measurable. -/
private theorem bgm_meas2 {α Θ X : Type*} {mα : MeasurableSpace α} [MeasurableSpace Θ]
    [MeasurableSpace X] {F : Θ → X → ℝ} (hF : Measurable fun p : Θ × X => F p.1 p.2)
    {a : α → Θ} {b : α → X} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => F (a x) (b x) :=
  hF.comp (ha.prodMk hb)

open scoped Classical in
/-- The frozen process whose guard depends on the history through a parameter `θ` measurable
for the past at the start node is adapted, and its active events are predictable. -/
private theorem bgm_adapted {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    (x : ℝ) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀) (m : ℕ) :
    Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) ∧
    MeasurableSet[gridPast (k₀ + m)] {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} := by
  have hmem : ∀ j (Zj : GridSpace ι n Ωs → ι → ℝ), Measurable[gridPast (k₀ + j)] Zj →
      MeasurableSet[gridPast (k₀ + j)] {ω | Zj ω ∈ G (θ ω) (k₀ + j)} := fun j Zj hZj =>
    ((hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl).prodMk hZj) (hG (k₀ + j))
  have key : Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) ∧
      MeasurableSet[gridPast (k₀ + m)]
        {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true} := by
    induction m with
    | zero => exact ⟨hz₀, @MeasurableSet.const _ (gridPast (k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + (m + 1)) :=
        gridPast_mono (Nat.le_succ _)
      have hgm := hmem m _ ih.1
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (m + 1))
      have hZ : Measurable (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) :=
        ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m)) :=
        bgm_drawAt_meas (k₀ + m)
      have hbox : MeasurableSet
          {ω : GridSpace ι n Ωs | ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} :=
        (hle _ ih.2).inter ((hle _ hgm).inter hbox)
      have hval : (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2) = fun ω =>
          if (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
              (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
              ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 +
              Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)
          else (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := by
        funext ω
        rw [bgm_succ]
        split_ifs <;> rfl
      have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
        rw [bgm_succ]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false id h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ
  exact ⟨key.1, key.2.inter (hmem m _ key.1)⟩

open scoped Classical in
/-- Conditioning on the past at node `k`, for an observable `F(θ, ·)` whose parameter `θ` is
measurable for the past: on a past event `A` on which the ball conditions hold at `Z`, the
conditional mean of the frozen increment `D` is `(v/2) ΔF(θ, Z)` on `A` up to
`K · taylorErr(|ι|, v, x)`. -/
private theorem bgm_cond {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (k : Fin n) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k] θ) (Z : GridSpace ι n Ωs → ι → ℝ)
    (hZ : Measurable[gridPast k] Z) (A : Set (GridSpace ι n Ωs))
    (hA : MeasurableSet[gridPast k] A) {F : Θ → (ι → ℝ) → ℝ}
    (hFm : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) {U : Θ → Set (ι → ℝ)}
    (hU : ∀ t, IsOpen (U t)) (hF : ∀ t, ContDiffOn ℝ 3 (F t) (U t)) {v x K : ℝ} (hv : 0 ≤ v)
    (hx : 1 ≤ x) (hK0 : 0 ≤ K)
    (hball : ∀ ω ∈ A, Metric.closedBall (Z ω) (Real.sqrt v * x) ⊆ U (θ ω))
    (hK : ∀ ω ∈ A, ∀ z ∈ Metric.closedBall (Z ω) (Real.sqrt v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (F (θ ω)) z‖ ≤ K)
    (D : GridSpace ι n Ωs → ℝ)
    (hD : ∀ ω, D ω = A.indicator (fun _ => (1 : ℝ)) ω *
      ((if ω.2.1 k ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • ω.2.1 k)
        else F (θ ω) (Z ω)) - F (θ ω) (Z ω))) :
    ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[D | gridPast k] ω - v / 2 * laplacianAt (F (θ ω)) (Z ω)| ≤
        K * taylorErr (Fintype.card ι) v x := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hx0 : 0 ≤ x := by linarith
  have hFt : ∀ t, Measurable (F t) := fun t => bgm_meas2 hFm measurable_const measurable_id
  set f : ℝ × Θ × (ι → ℝ) → (ι → ℝ) → ℝ := fun p w => p.1 *
    ((if w ∈ gaussFreezeSet x then F p.2.1 (p.2.2 + Real.sqrt v • w) else F p.2.1 p.2.2) -
      F p.2.1 p.2.2) with hfdef
  set Y : GridSpace ι n Ωs → ℝ × Θ × (ι → ℝ) :=
    fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, θ ω, Z ω) with hYdef
  have hDf : D = fun ω => f (Y ω) (ω.2.1 k) := funext hD
  have hY : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact (measurable_const.indicator hA).prodMk (hθ.prodMk hZ)
  have hfreeze : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
    have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        F q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2) :=
      bgm_meas2 hFm (by fun_prop) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) => F q.1.2.1 q.1.2.2 :=
      bgm_meas2 hFm (by fun_prop) (by fun_prop)
    have h3 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then F q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2)
        else F q.1.2.1 q.1.2.2 :=
      Measurable.ite (hfreeze.preimage measurable_snd) h1 h2
    exact (measurable_fst.comp measurable_fst).mul (h3.sub h2)
  -- on `A` the one-step increment is bounded by `K √v x`, at every draw
  have hstep : ∀ ω ∈ A, ∀ w : ι → ℝ,
      |(if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω)) -
        F (θ ω) (Z ω)| ≤ K * (Real.sqrt v * x) := by
    intro ω hω w
    split_ifs with hw
    · have hmem := bgm_mem_ball (Z ω) v hx0 (Set.right_mem_Icc.2 zero_le_one) hw
      rw [one_smul] at hmem
      exact bgm_incr_le (hU _) (hF _) (hball ω hω) (hK ω hω) hmem
    · rw [sub_self, abs_zero]
      exact mul_nonneg hK0 (mul_nonneg (Real.sqrt_nonneg v) hx0)
  have hint : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) := by
    have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    refine Integrable.of_bound
      (hf.comp ((hY.mono (gridPast_le _) le_rfl).prodMk hG)).aestronglyMeasurable
      (K * (Real.sqrt v * x)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ A
    · simp only [hfdef, hYdef, Set.indicator_of_mem hω, one_mul]
      exact hstep ω hω _
    · simp only [hfdef, hYdef, Set.indicator_of_notMem hω, zero_mul, abs_zero]
      exact mul_nonneg hK0 (mul_nonneg (Real.sqrt_nonneg v) hx0)
  have hce := grid_freeze P k Y hY f hf hint
  rw [hDf]
  filter_upwards [hce] with ω hω hmem
  rw [hω]
  have hYω : ∀ w, f (Y ω) w =
      (if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω)) -
        F (θ ω) (Z ω) := fun w => by
    simp only [hfdef, hYdef, Set.indicator_of_mem hmem, one_mul]
  have hint2 : Integrable
      (fun w => if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω))
      (stdGauss ι) := by
    refine Integrable.of_bound (Measurable.ite hfreeze ((hFt _).comp (by fun_prop))
      measurable_const).aestronglyMeasurable (K * (Real.sqrt v * x) + |F (θ ω) (Z ω)|)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
      (add_le_add (hstep ω hmem w) le_rfl)
  rw [integral_congr_ae (ae_of_all _ hYω), integral_sub hint2 (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact gaussStep_taylor (hU _) (hF _) (Z ω) hv hx (hball ω hmem) (hK ω hmem)

open scoped Classical in
/-- On an active step of the frozen process whose guard and observable depend on a parameter `θ`
measurable for the past at the start node, the conditional mean of the increment is
`(v_k/2)ΔF_{k+1}(θ, Z_j)` up to `K · taylorErr(|ι|, v_k, x)`. -/
private theorem bgm_condMean {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    {x K : ℝ} (hx : 1 ≤ x) (hK0 : 0 ≤ K) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k₀] θ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (hz₀ : Measurable[gridPast k₀] z₀) (F : Θ → ℕ → (ι → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2) (U : Θ → ℕ → Set (ι → ℝ))
    (hU : ∀ t k, IsOpen (U t k)) (hF : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k)) (j : ℕ)
    (hball : ∀ ω, ∀ z ∈ G (θ ω) (k₀ + j),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x) ⊆ U (θ ω) (k₀ + j + 1))
    (hK : ∀ ω, ∀ z ∈ G (θ ω) (k₀ + j),
      ∀ z' ∈ Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x), ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (F (θ ω) (k₀ + j + 1)) z'‖ ≤ K) :
    ∀ᵐ ω ∂gridMeasure P, frozenActive g γ (G (θ ω)) x k₀ z₀ j ω →
      |(gridMeasure P)[fun ω' =>
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2 | gridPast (k₀ + j)] ω -
        g.stepVarN γ (k₀ + j) / 2 *
          laplacianAt (F (θ ω) (k₀ + j + 1)) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2| ≤
      K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + j)) x := by
  have hx0 : 0 ≤ x := by linarith
  have hv : 0 ≤ g.stepVarN γ (k₀ + j) := (bgm_stepVar_le g hγ.le _).1
  by_cases h : k₀ + j < n
  · obtain ⟨hZ, hA⟩ := bgm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ j
    refine bgm_cond P ⟨k₀ + j, h⟩ θ (hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl)
      (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2) hZ
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} hA (F := fun t => F t (k₀ + j + 1)) (hFm _)
      (U := fun t => U t (k₀ + j + 1)) (fun t => hU t _) (fun t => hF t _) hv hx hK0
      (fun ω hω => hball ω _ hω.2) (fun ω hω => hK ω _ hω.2) _ fun ω => ?_
    have hd : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, h⟩ := dite_eq_left h
    by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ j ω
    · rw [Set.indicator_of_mem
        (show ω ∈ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact), one_mul]
      by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
      · rw [bgm_move2 g γ (G (θ ω)) x k₀ z₀ ω j hact hbox, ite_eq_left, hd]
        exact hd ▸ hbox
      · rw [bgm_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hbox h'.2, ite_eq_right]
        exact hd ▸ hbox
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact),
        zero_mul, bgm_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hact h'.1, sub_self]
  · have hv0 : g.stepVarN γ (k₀ + j) = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have hinc : (fun ω' => F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
        F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2) = 0 := by
      funext ω'
      have hstay : (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 =
          (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2 := by
        by_cases hm : frozenActive g γ (G (θ ω')) x k₀ z₀ j ω' ∧
            ∀ y, |drawAt ω' (k₀ + j) y| ≤ x
        · rw [bgm_move2 g γ (G (θ ω')) x k₀ z₀ ω' j hm.1 hm.2, hv0, Real.sqrt_zero, zero_smul,
            add_zero]
        · exact bgm_stay2 g γ (G (θ ω')) x k₀ z₀ ω' j hm
      rw [hstay, sub_self, Pi.zero_apply]
    refine Filter.Eventually.of_forall fun ω _ => ?_
    rw [hinc, condExp_zero, Pi.zero_apply, hv0, zero_div, zero_mul, sub_self, abs_zero]
    refine mul_nonneg hK0 ?_
    unfold taylorErr gaussTail
    have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) (3 / 2)
    have h1 := Real.rpow_nonneg (le_refl (0 : ℝ)) (3 / 2)
    positivity

/-- The partial derivative `∂_y F(θ, ·)` agrees, wherever `F(θ, ·)` is differentiable, with a
function that is Borel jointly in `(θ, Z)` (the lower limit of the difference quotients). -/
private theorem bgm_fderiv_meas [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → (ι → ℝ) → ℝ)
    (hF : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) (y : ι) :
    ∃ Φ : Θ × (ι → ℝ) → ℝ, Measurable Φ ∧ ∀ t Z, DifferentiableAt ℝ (F t) Z →
      Φ (t, Z) = fderiv ℝ (F t) Z (Pi.single y 1) := by
  classical
  refine ⟨fun p => Filter.liminf (fun i : ℕ => ((i : ℝ) + 1) *
    (F p.1 (p.2 + (1 / ((i : ℝ) + 1)) • (Pi.single y 1 : ι → ℝ)) - F p.1 p.2)) Filter.atTop,
    ?_, ?_⟩
  · refine Measurable.liminf fun i => measurable_const.mul ((bgm_meas2 hF measurable_fst
      (by fun_prop)).sub hF)
  · intro t Z hd
    have hl : HasDerivAt (fun u : ℝ => Z + u • (Pi.single y 1 : ι → ℝ)) (Pi.single y 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single y 1 : ι → ℝ)).const_add Z
    have hd' : HasFDerivAt (F t) (fderiv ℝ (F t) Z)
        ((fun u : ℝ => Z + u • (Pi.single y 1 : ι → ℝ)) 0) := by
      simp only [zero_smul, add_zero]
      exact hd.hasFDerivAt
    have h1 := hd'.comp_hasDerivAt (0 : ℝ) hl
    have h2 := h1.tendsto_slope_zero
    have h3 : Filter.Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) Filter.atTop
        (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun i =>
          (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity).ne'⟩
    have h4 := h2.comp h3
    dsimp only
    refine Filter.Tendsto.liminf_eq (h4.congr fun i => ?_)
    simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero]


/-- The complex partial derivative `∂_y f(θ, ·)` agrees, wherever `f(θ, ·)` is differentiable,
with a function that is Borel jointly in `(θ, Z)`. -/
private theorem bgm_fderiv_measC [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → (ι → ℝ) → ℂ) (hf : Measurable fun p : Θ × (ι → ℝ) => f p.1 p.2) (y : ι) :
    ∃ Φ : Θ × (ι → ℝ) → ℂ, Measurable Φ ∧ ∀ t Z, DifferentiableAt ℝ (f t) Z →
      Φ (t, Z) = fderiv ℝ (f t) Z (Pi.single y 1) := by
  obtain ⟨Φr, hΦrm, hΦr⟩ := bgm_fderiv_meas (fun t Z => (f t Z).re)
    (Complex.measurable_re.comp hf) y
  obtain ⟨Φi, hΦim, hΦi⟩ := bgm_fderiv_meas (fun t Z => (f t Z).im)
    (Complex.measurable_im.comp hf) y
  refine ⟨fun p => (Φr p : ℂ) + (Φi p : ℂ) * Complex.I,
    (Complex.measurable_ofReal.comp hΦrm).add ((Complex.measurable_ofReal.comp hΦim).mul_const _),
    fun t Z hd => ?_⟩
  have hdr : DifferentiableAt ℝ (fun Z' => (f t Z').re) Z :=
    Complex.reCLM.differentiableAt.comp Z hd
  have hdi : DifferentiableAt ℝ (fun Z' => (f t Z').im) Z :=
    Complex.imCLM.differentiableAt.comp Z hd
  have hre : fderiv ℝ (fun Z' => (f t Z').re) Z (Pi.single y 1) =
      (fderiv ℝ (f t) Z (Pi.single y 1)).re := by
    have e : (fun Z' => (f t Z').re) = Complex.reCLM ∘ f t := rfl
    rw [e, fderiv_comp Z Complex.reCLM.differentiableAt hd, ContinuousLinearMap.fderiv]
    rfl
  have him : fderiv ℝ (fun Z' => (f t Z').im) Z (Pi.single y 1) =
      (fderiv ℝ (f t) Z (Pi.single y 1)).im := by
    have e : (fun Z' => (f t Z').im) = Complex.imCLM ∘ f t := rfl
    rw [e, fderiv_comp Z Complex.imCLM.differentiableAt hd, ContinuousLinearMap.fderiv]
    rfl
  dsimp only
  rw [hΦr t Z hdr, hΦi t Z hdi, hre, him]
  exact Complex.re_add_im _

end Frozen
section Clm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A linear functional on `ι → ℝ` in coordinates. -/
private theorem bgm_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (ξ : ι → ℝ) :
    L ξ = ∑ y, L (Pi.single y 1) * ξ y := by
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : ι → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, map_smul, mul_comm]

/-- A coordinate of a linear functional is at most its norm. -/
private theorem bgm_clm_coord (L : (ι → ℝ) →L[ℝ] ℝ) (y : ι) : |L (Pi.single y 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single y 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- On a box `‖ξ‖_∞ ≤ x`, a linear functional is at most `‖L‖ x`. -/
private theorem bgm_clm_box (L : (ι → ℝ) →L[ℝ] ℝ) {ξ : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hξ : ∀ y, |ξ y| ≤ x) : |∑ y, L (Pi.single y 1) * ξ y| ≤ ‖L‖ * x := by
  rw [← bgm_clm_apply, ← Real.norm_eq_abs]
  refine (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hx).2 fun y => by rw [Real.norm_eq_abs]; exact hξ y

end Clm

/-- `|v_k − β_k Δs_k| ≤ Δs_k²` for `γ ≤ 1` and `Δs_k ≤ 1`. -/
private theorem bgm_vβ (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ)
    (hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1) :
    |g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k)| ≤
      (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k))
  have hx : Real.exp (-gridTime g (k + 1)) =
      Real.exp (-gridTime g k) * Real.exp (-(gridTime g (k + 1) - gridTime g k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e : g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) =
      -(γ * Real.exp (-gridTime g k)) * (Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)) := by
    rw [bgm_stepVar_eq]
    unfold remVar
    rw [hx]
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := -(gridTime g (k + 1) - gridTime g k))
    (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
  rw [neg_sq] at h1
  have h2 : γ * Real.exp (-gridTime g k) ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (bgm_time_nonneg g k))
    nlinarith [Real.exp_pos (-gridTime g k)]
  calc γ * Real.exp (-gridTime g k) * |Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)| ≤ 1 * (gridTime g (k + 1) - gridTime g k) ^ 2 :=
        mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _
open scoped Classical in
/-- `|ΔF(Z)| ≤ d ‖D²F(Z)‖`. -/
private theorem bgm_lap_le {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℝ)
    (Z : ι → ℝ) : |laplacianAt F Z| ≤ Fintype.card ι * ‖iteratedFDeriv ℝ 2 F Z‖ := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ y ∈ (Finset.univ : Finset ι),
      |iteratedFDeriv ℝ 2 F Z (fun _ => Pi.single y 1)| ≤ ‖iteratedFDeriv ℝ 2 F Z‖ := by
    intro y _
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F Z).le_opNorm _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- `K² δ = N^{-10}` for `K = N^A`, `δ = N^{-(2A+10)}`. -/
theorem bgm_Kδ {N A : ℝ} (hN : 0 < N) :
    (N ^ A) ^ 2 * N ^ (-(2 * A + 10)) = 1 / N ^ 10 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN,
    show A * ((2 : ℕ) : ℝ) + -(2 * A + 10) = -((10 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hN.le, Real.rpow_natCast, one_div]

/-- The linear tail summed over the `V` sites: `V · 2(⌊1 + log V⌋ + 1) e^{−(D₀+3)(1 + log V)}
≤ V^{−D₀}/2`. -/
private theorem bgm_tail1 {V D0 : ℝ} (hV : 1 ≤ V) (hD0 : 0 < D0) :
    V * (2 * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-((D0 + 3) * (1 + Real.log V)))) ≤
      V ^ (-D0) / 2 := by
  have hV0 : 0 < V := by linarith
  have hlog : 0 ≤ Real.log V := Real.log_nonneg hV
  have hlogV : Real.log V ≤ V - 1 := Real.log_le_sub_one_of_pos hV0
  have hfl : ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * V := by
    push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 + Real.log V)
    linarith
  set w := V ^ D0 with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hV0 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hV hD0.le
  have e1 : Real.exp (-((D0 + 3) * (1 + Real.log V))) =
      Real.exp (-(D0 + 3)) / (w * V ^ 3) := by
    have : Real.exp ((D0 + 3) * Real.log V) = w * V ^ 3 := by
      rw [mul_comm, ← Real.rpow_def_of_pos hV0, Real.rpow_add hV0, hw,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show -((D0 + 3) * (1 + Real.log V)) = -(D0 + 3) - (D0 + 3) * Real.log V by ring,
      Real.exp_sub, this]
  have e3 : Real.exp (-(D0 + 3)) ≤ 1 / 8 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (8 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith
    have h3 : Real.exp (-(D0 + 3)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-(D0 + 3)) ≤ Real.exp (-3) := h3
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ 8⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 8 := by norm_num
  rw [e1, Real.rpow_neg hV0.le, ← hw]
  have hE0 : 0 ≤ Real.exp (-(D0 + 3)) := (Real.exp_pos _).le
  calc V * (2 * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) * (Real.exp (-(D0 + 3)) / (w * V ^ 3)))
      ≤ V * (2 * (2 * V) * ((1 / 8) / (w * V ^ 3))) := by
        gcongr
    _ = 1 / (2 * w * V) := by field_simp; ring
    _ ≤ w⁻¹ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
/-- The torus of side `l` has `l²` sites. -/
theorem bgm_card : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring
open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem bgm_gen_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem bgm_gen_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := bgm_gen_jet_deriv h
  obtain ⟨b1, b2⟩ := bgm_gen_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- The jet of a constant. -/
private theorem bgm_gen_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a sum. -/
private theorem bgm_gen_jet_add {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) : Jet2 (fun t => f t + g t) (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, by beta_reduce; rw [hf0, hg0], hf2.add hg2⟩
  filter_upwards [hfe, hge] with t h1 h2
  exact h1.add h2

/-- The jet of a product. -/
private theorem bgm_gen_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) :
    Jet2 (fun t => f t * g t) (f₁ * g 0 + f 0 * g₁) (f₂ * g 0 + 2 * (f₁ * g₁) + f 0 * g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  have hfd : HasDerivAt f (f' 0) 0 := hfe.self_of_nhds
  have hgd : HasDerivAt g (g' 0) 0 := hge.self_of_nhds
  refine ⟨fun t => f' t * g t + f t * g' t, ?_, by beta_reduce; rw [hf0, hg0], ?_⟩
  · filter_upwards [hfe, hge] with t h1 h2
    exact h1.mul h2
  · have := (hf2.mul hgd).add (hfd.mul hg2)
    convert this using 1
    rw [hf0, hg0]
    ring

/-- The jet of a product, with the values at `0` named. -/
private theorem bgm_gen_jet_mul' {f g : ℝ → 𝕂} {f₀ g₀ f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) (hf0 : f 0 = f₀) (hg0 : g 0 = g₀) :
    Jet2 (fun t => f t * g t) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * (f₁ * g₁) + f₀ * g₂) := by
  subst hf0 hg0
  exact bgm_gen_jet_mul hf hg

/-- The jet of `c • f` for a real constant `c`. -/
private theorem bgm_gen_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := bgm_gen_jet_mul (bgm_gen_jet_const c) hf
  simpa using this

/-- The jet of a composition with a scalar function whose derivative is differentiable at the
point. -/
private theorem bgm_gen_jet_comp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) {φ φ' : ℝ → ℝ}
    {φ₂ : ℝ}
    (hφ : ∀ᶠ x in 𝓝 (f 0), HasDerivAt φ (φ' x) x) (hφ' : HasDerivAt φ' φ₂ (f 0)) :
    Jet2 (fun t => φ (f t)) (φ' (f 0) * f₁) (φ₂ * f₁ * f₁ + φ' (f 0) * f₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  have hfd : HasDerivAt f (f' 0) 0 := hfe.self_of_nhds
  have hfc : Tendsto f (𝓝 0) (𝓝 (f 0)) := hfd.continuousAt.tendsto
  refine ⟨fun t => φ' (f t) * f' t, ?_, by beta_reduce; rw [hf0], ?_⟩
  · filter_upwards [hfe, hfc.eventually hφ] with t h1 h2
    exact h2.comp t h1
  · have := (hφ'.comp 0 hfd).mul hf2
    rw [hf0] at this
    exact this.congr_deriv (by simp only [Function.comp])

/-- The jet of the real cast. -/
private theorem bgm_gen_jet_ofReal {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => ((f t : ℝ) : ℂ)) (f₁ : ℂ) (f₂ : ℂ) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => ((f' t : ℝ) : ℂ), ?_, by beta_reduce; rw [hf0], hf2.ofReal_comp⟩
  filter_upwards [hfe] with t h1
  exact h1.ofReal_comp

/-- The jet of the exponential. -/
private theorem bgm_gen_jet_exp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => Real.exp (f t)) (Real.exp (f 0) * f₁)
      (Real.exp (f 0) * f₁ * f₁ + Real.exp (f 0) * f₂) :=
  bgm_gen_jet_comp hf (Eventually.of_forall fun x => Real.hasDerivAt_exp x)
    (Real.hasDerivAt_exp _)

/-- Near a positive point the square root is `exp (log x / 2)`. -/
private theorem bgm_gen_sqrt_eq {x : ℝ} (hx : 0 < x) :
    Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem bgm_gen_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
    {x : E} (hF : ContDiffAt ℝ 2 F x) (v : E) :
    Jet2 (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) (iteratedFDeriv ℝ 2 F x (fun _ => v)) := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (x + t • v) := by
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      have := (hline 0).continuousAt.tendsto
      simpa using this
    exact ht.eventually hev
  refine ⟨fun t => fderiv ℝ F (x + t • v) v, ?_, by simp, ?_⟩
  · filter_upwards [hev'] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hline t)
  · have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have h2 := h1.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
    rw [iteratedFDeriv_two_apply]
    convert h2 using 1
    all_goals first | rfl | simp

end Jet

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem bgm_gen_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
private theorem bgm_gen_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp
/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem bgm_gen_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  bgm_gen_jet_unique (bgm_gen_jet_line (bgm_gen_slice hF) _) h
/-- The product rule for the noise coefficient and the generator:
`n_j(FG) = n_j F·G + F·n_j G` and `𝓛(FG) = 𝓛F·G + F·𝓛G + ∑_j n_j F·n_j G`. -/
private theorem bgm_gen_prod_rule {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' * G p') p j =
      noiseCoef γ F p j * G p + F p * noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' * G p') p =
      gen γ F p * G p + F p * gen γ G p + ∑ j, noiseCoef γ F p j * noiseCoef γ G p j := by
  have hFG : ContDiffAt ℝ 2 (fun p' => F p' * G p') p := hF.mul hG
  have hv := fun j => bgm_gen_jet_vals hFG j (bgm_gen_jet_mul'
    (bgm_gen_jet_line (bgm_gen_slice hF) (Pi.single j 1))
    (bgm_gen_jet_line (bgm_gen_slice hG) (Pi.single j 1)) (by rw [bgm_gen_line0])
    (by rw [bgm_gen_line0]))
  have hsl : ∀ {H : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 H p →
      HasDerivAt (fun s => H (p.1, s)) (deriv (fun s => H (p.1, s)) p.2) p.2 := fun {H} hH =>
    ((hH.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
  have hs := (hsl hF).fun_mul (hsl hG)
  have hβ : 0 ≤ remVar γ p.2 := (mul_pos hγ (Real.exp_pos _)).le
  have hsq : (Real.sqrt (remVar γ p.2) : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) =
      (remVar γ p.2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1]
    ring
  · simp only [gen, noiseCoef]
    rw [hs.deriv]
    simp only [fun j => (hv j).2, Prod.mk.eta]
    have e : ∑ j, (Real.sqrt (remVar γ p.2) : ℂ) *
        fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) *
        ((Real.sqrt (remVar γ p.2) : ℂ) * fderiv ℝ (fun Z => G (Z, p.2)) p.1 (Pi.single j 1)) =
        (remVar γ p.2 : ℂ) * ∑ j, fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) *
          fderiv ℝ (fun Z => G (Z, p.2)) p.1 (Pi.single j 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hsq]; ring
    rw [e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum]
    push_cast
    ring


/-- `log y_a` is smooth at a state of `𝒰`. -/
private theorem bgm_logY_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => Real.log (rootField' H0 E γ p' a).im) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have h1 : ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' a) p :=
    (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) a).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiffAt ℝ 2 (fun p' => (rootField' H0 E γ p' a).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p h1
  obtain ⟨ν, q', hν⟩ := hp
  have hy : 0 < (rootField' H0 E γ p a).im := by
    rw [(rootField_eq' hH hν hγ).2]
    exact hν.1.2.2 a
  exact h2.log hy.ne'
/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem bgm_gen_pencil {H0 : Matrix (Site l) (Site l) ℂ}
    (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

/-- At a state of `𝒰` the root field is a gapped positive root. -/
private theorem bgm_gen_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  refine ⟨he ▸ hν.1, q, hν.2.1, hν.2.2.1, ?_⟩
  unfold stateG'
  rw [he]
  exact hν.2.2.2

/-- The resolvent of a state through the pencil. -/
private theorem bgm_gen_stateG {H0 : Matrix (Site l) (Site l) ℂ}
    (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    stateG' H0 E γ p = ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField' H0 E γ p x))⁻¹ := by
  rw [stateG', bgm_gen_pencil]
/-- The entries of the root field are smooth at a state of `𝒰`. -/
private theorem bgm_gen_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' x) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  exact (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) x).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are smooth at a state of `𝒰`. -/
private theorem bgm_gen_stateG_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * rootField' H0 E γ p' x with hw
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have hν : ContDiffAt ℝ 2 (rootField' H0 E γ) p :=
    (hs.contDiffAt (ho.mem_nhds hp)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (bgm_gen_root hH hγ hp).1.1
    rw [bgm_gen_pencil] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => stateG' H0 E γ p' a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, bgm_gen_stateG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The square root is smooth at a positive point. -/
private theorem bgm_gen_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => bgm_gen_sqrt_eq hy)


/-! ### Calculus of the generator -/

/-- The noise coefficients and the generator depend only on the germ at the state. -/
private theorem bgm_gen_congr {γ : ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) :
    (∀ j, noiseCoef γ F p j = noiseCoef γ G p j) ∧ gen γ F p = gen γ G p := by
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := by
    have hc : ContinuousAt (fun Z : Site l → ℝ => (Z, p.2)) p.1 := by fun_prop
    have hc' : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
      simpa using hc.tendsto
    exact hc'.eventually h
  have hs : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) := by
    have hc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    have hc' : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := by
      simpa using hc.tendsto
    exact hc'.eventually h
  refine ⟨fun j => by simp only [noiseCoef, hZ.fderiv_eq], ?_⟩
  simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

/-- The derivative in `s` of a smooth function of the state. -/
private theorem bgm_hasDeriv_s {H : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hH : ContDiffAt ℝ 2 H p) :
    HasDerivAt (fun s => H (p.1, s)) (deriv (fun s => H (p.1, s)) p.2) p.2 :=
  ((hH.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by norm_num)).hasDerivAt

/-- Linearity of the noise coefficients and of the generator. -/
private theorem bgm_gen_lin {γ : ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (c e : ℂ) :
    (∀ j, noiseCoef γ (fun p' => c * F p' + e * G p') p j =
      c * noiseCoef γ F p j + e * noiseCoef γ G p j) ∧
    gen γ (fun p' => c * F p' + e * G p') p = c * gen γ F p + e * gen γ G p := by
  have hFG : ContDiffAt ℝ 2 (fun p' => c * F p' + e * G p') p :=
    (contDiffAt_const.mul hF).add (contDiffAt_const.mul hG)
  have hv := fun j => bgm_gen_jet_vals hFG j (bgm_gen_jet_add
    (bgm_gen_jet_const_mul c (bgm_gen_jet_line (bgm_gen_slice hF) (Pi.single j 1)))
    (bgm_gen_jet_const_mul e (bgm_gen_jet_line (bgm_gen_slice hG) (Pi.single j 1))))
  have hs : HasDerivAt (fun s => c * F (p.1, s) + e * G (p.1, s))
      (c * deriv (fun s => F (p.1, s)) p.2 + e * deriv (fun s => G (p.1, s)) p.2) p.2 :=
    ((bgm_hasDeriv_s hF).const_mul c).add ((bgm_hasDeriv_s hG).const_mul e)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1]
    ring
  · simp only [gen]
    rw [hs.deriv]
    simp only [fun j => (hv j).2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- The noise coefficients and the generator of `e^ψ` for a real `ψ`:
`n_j e^ψ = e^ψ n_jψ`, `𝓛e^ψ = e^ψ(𝓛ψ + ½∑_j (n_jψ)²)`. -/
private theorem bgm_gen_exp {γ : ℝ} (hγ : 0 < γ) {ψ : (Site l → ℝ) × ℝ → ℝ}
    {p : (Site l → ℝ) × ℝ} (hψ : ContDiffAt ℝ 2 ψ p) :
    (∀ j, noiseCoef γ (fun p' => ((Real.exp (ψ p') : ℝ) : ℂ)) p j =
      ((Real.exp (ψ p) : ℝ) : ℂ) * noiseCoef γ (fun p' => ((ψ p' : ℝ) : ℂ)) p j) ∧
    gen γ (fun p' => ((Real.exp (ψ p') : ℝ) : ℂ)) p =
      ((Real.exp (ψ p) : ℝ) : ℂ) * (gen γ (fun p' => ((ψ p' : ℝ) : ℂ)) p +
        (∑ j, noiseCoef γ (fun p' => ((ψ p' : ℝ) : ℂ)) p j ^ 2) / 2) := by
  have hf : ContDiffAt ℝ 2 (fun Z => ψ (Z, p.2)) p.1 :=
    hψ.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hE : ContDiffAt ℝ 2 (fun p' => ((Real.exp (ψ p') : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (Real.contDiff_exp.contDiffAt.comp p hψ)
  have hC : ContDiffAt ℝ 2 (fun p' => ((ψ p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hψ
  have h0 : ∀ j : Site l, ψ (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) = ψ p := fun j => by
    rw [bgm_gen_line0]
  have hv := fun j => bgm_gen_jet_vals hE j
    (bgm_gen_jet_ofReal (bgm_gen_jet_exp (bgm_gen_jet_line hf (Pi.single j 1))))
  simp only [h0] at hv
  have hd1 : ∀ j, fderiv ℝ (fun Z => ((ψ (Z, p.2) : ℝ) : ℂ)) p.1 (Pi.single j 1) =
      ((fderiv ℝ (fun Z => ψ (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ) := fun j =>
    bgm_fderiv_ofReal (hf.differentiableAt (by norm_num)) _
  have hd2 : ∀ j, iteratedFDeriv ℝ 2 (fun Z => ((ψ (Z, p.2) : ℝ) : ℂ)) p.1
      (fun _ => Pi.single j 1) =
      ((iteratedFDeriv ℝ 2 (fun Z => ψ (Z, p.2)) p.1 (fun _ => Pi.single j 1) : ℝ) : ℂ) :=
    fun j => bgm_iter_ofReal hf _
  have hsr : HasDerivAt (fun s => ψ (p.1, s)) (deriv (fun s => ψ (p.1, s)) p.2) p.2 :=
    ((hψ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
  have hsE := hsr.exp.ofReal_comp
  have hsC := hsr.ofReal_comp
  have hβ : 0 ≤ remVar γ p.2 := (mul_pos hγ (Real.exp_pos _)).le
  have hsq : (Real.sqrt (remVar γ p.2) : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) =
      (remVar γ p.2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1, hd1 j]
    push_cast
    ring
  · simp only [gen]
    rw [hsE.deriv, hsC.deriv]
    simp only [fun j => (hv j).2, hd2, noiseCoef, hd1]
    push_cast
    have e : ∀ j, ((Real.sqrt (remVar γ p.2) : ℂ) *
        ((fderiv ℝ (fun Z => ψ (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ)) ^ 2 =
        (remVar γ p.2 : ℂ) * ((fderiv ℝ (fun Z => ψ (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ) *
          ((fderiv ℝ (fun Z => ψ (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ) := fun j => by
      rw [mul_pow, sq (Real.sqrt _ : ℂ), hsq]
      ring
    simp only [e, Prod.mk.eta, mul_add, Finset.mul_sum, Finset.sum_div, add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring


/-! ### The drift and the noise of `Q` -/

/-- The entries of `C = β[√y]G[√y]` are smooth at a state of `𝒰`. -/
private theorem bgm_C_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C a b) p := by
  have hy : ∀ x, 0 < (rootField' H0 E γ p x).im := fun x => (bgm_gen_root hH hγ hp).1.2.2 x
  have hY : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (rootField' H0 E γ p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p ((bgm_gen_sqrt_smooth (hy x)).comp p
      (Complex.imCLM.contDiff.contDiffAt.comp p (bgm_gen_smooth hH hγ hp x)))
  have hB : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  exact ((hB.mul (hY a)).mul (bgm_gen_stateG_smooth hH hγ hp a b)).mul (hY b)

/-- The algebra of the drift of `Q_ab = C_ab² e^ψ`. -/
private theorem bgm_Q_alg {ι : Type*} [Fintype ι] (R c M va vb : ℂ) (A B N : ι → ℂ) :
    ((-c + M + ((va + vb) / 2 - (∑ x, (A x - B x) ^ 2) / 8) * c +
          (∑ x, (A x + B x) * N x) / 2) * c +
        c * (-c + M + ((va + vb) / 2 - (∑ x, (A x - B x) ^ 2) / 8) * c +
          (∑ x, (A x + B x) * N x) / 2) +
        ∑ x, (N x + (A x + B x) / 2 * c) * (N x + (A x + B x) / 2 * c)) * R +
      c * c * (R * (1 * 1 + -1 * (1 * (va - (∑ x, A x ^ 2) / 2) + 1 * (vb - (∑ x, B x ^ 2) / 2)) +
        (∑ x, (1 * 0 + -1 * (1 * A x + 1 * B x)) ^ 2) / 2)) +
      ∑ x, ((N x + (A x + B x) / 2 * c) * c + c * (N x + (A x + B x) / 2 * c)) *
        (R * (1 * 0 + -1 * (1 * A x + 1 * B x))) =
    R * (-c ^ 2 + 2 * c * M + ∑ x, N x ^ 2) := by
  have F1 : ∑ x, (A x - B x) ^ 2 = (∑ x, A x ^ 2) + (∑ x, B x ^ 2) - 2 * ∑ x, A x * B x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have F2 : ∑ x, (A x + B x) * N x = (∑ x, A x * N x) + ∑ x, B x * N x := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have F3 : ∑ x, (N x + (A x + B x) / 2 * c) * (N x + (A x + B x) / 2 * c) =
      (∑ x, N x ^ 2) + c * ((∑ x, A x * N x) + ∑ x, B x * N x) +
        c ^ 2 / 4 * ((∑ x, A x ^ 2) + (∑ x, B x ^ 2) + 2 * ∑ x, A x * B x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have F4 : ∑ x, (1 * 0 + -1 * (1 * A x + 1 * B x)) ^ 2 =
      (∑ x, A x ^ 2) + (∑ x, B x ^ 2) + 2 * ∑ x, A x * B x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have F5 : ∑ x, ((N x + (A x + B x) / 2 * c) * c + c * (N x + (A x + B x) / 2 * c)) *
        (R * (1 * 0 + -1 * (1 * A x + 1 * B x))) =
      -(2 * c * R) * ((∑ x, A x * N x) + ∑ x, B x * N x) -
        c ^ 2 * R * ((∑ x, A x ^ 2) + (∑ x, B x ^ 2) + 2 * ∑ x, A x * B x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  linear_combination (-(c ^ 2 * R / 4)) * F1 + (c * R) * F2 + R * F3 + (c * c * R / 2) * F4 + F5

/-- The drift and the noise of `Q_ab = βG_ab²` at a state of `𝒰`, in the proof of (5.35):
`n_jQ_ab = 2C_ab N(j)_ab/(βy_ay_b)` and
`𝓛Q_ab = (−C_ab² + 2C_ab(C𝒱C)_ab + ∑_j N(j)_ab²)/(βy_ay_b)`. -/
private theorem bgm_Q_response {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    (∀ j, noiseCoef γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b) p j =
      2 * ((1 / ((stateData' H0 E γ p).β * (stateData' H0 E γ p).y a *
        (stateData' H0 E γ p).y b) : ℝ) : ℂ) *
        (stateData' H0 E γ p).C a b * (stateData' H0 E γ p).Nxi j a b) ∧
    gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b) p =
      ((1 / ((stateData' H0 E γ p).β * (stateData' H0 E γ p).y a *
        (stateData' H0 E γ p).y b) : ℝ) : ℂ) *
        (-(stateData' H0 E γ p).C a b ^ 2 +
          2 * (stateData' H0 E γ p).C a b *
            ((stateData' H0 E γ p).C * (stateData' H0 E γ p).Vc * (stateData' H0 E γ p).C) a b +
          ∑ j, (stateData' H0 E γ p).Nxi j a b ^ 2) := by
  set d := stateData' H0 E γ p with hd
  set ψ : (Site l → ℝ) × ℝ → ℝ := fun p' => p'.2 - Real.log γ -
    Real.log (rootField' H0 E γ p' a).im - Real.log (rootField' H0 E γ p' b).im with hψdef
  have hLa := bgm_logY_smooth hH hγ hp a
  have hLb := bgm_logY_smooth hH hγ hp b
  have hψ : ContDiffAt ℝ 2 ψ p :=
    (((contDiff_snd.contDiffAt).sub contDiffAt_const).sub hLa).sub hLb
  have hC := bgm_C_smooth hH hγ hp a b
  -- the local form `Q_ab = C_ab² e^ψ`
  have hloc : (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b) =ᶠ[𝓝 p]
      fun p' => (stateData' H0 E γ p').C a b * (stateData' H0 E γ p').C a b *
        ((Real.exp (ψ p') : ℝ) : ℂ) := by
    filter_upwards [((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp] with p' hp'
    have hya := (bgm_gen_root hH hγ hp').1.2.2 a
    have hyb := (bgm_gen_root hH hγ hp').1.2.2 b
    have he : Real.exp (ψ p') =
        Real.exp p'.2 / (γ * (rootField' H0 E γ p' a).im * (rootField' H0 E γ p' b).im) := by
      simp only [hψdef, Real.exp_sub, Real.exp_log hγ, Real.exp_log hya, Real.exp_log hyb]
      field_simp
    simp only [analyticQ, of_apply, stateData', RespData.C, RespData.y, he, remVar]
    have hes : Real.exp p'.2 * Real.exp (-p'.2) = 1 := by rw [← Real.exp_add]; simp
    generalize Real.exp p'.2 = E1 at hes ⊢
    generalize Real.exp (-p'.2) = E2 at hes ⊢
    generalize stateG' H0 E γ p' a b = g
    have hsa := Real.sq_sqrt hya.le
    have hsb := Real.sq_sqrt hyb.le
    generalize (rootField' H0 E γ p' a).im = ya at hya hsa ⊢
    generalize (rootField' H0 E γ p' b).im = yb at hyb hsb ⊢
    generalize Real.sqrt ya = sa at hsa ⊢
    generalize Real.sqrt yb = sb at hsb ⊢
    have hR : E1 / (γ * ya * yb) * (γ * E2 * ya * yb) = 1 := by
      field_simp
      linarith
    have hR' : ((E1 / (γ * ya * yb) : ℝ) : ℂ) * ((γ * E2 : ℝ) : ℂ) * (ya : ℂ) * (yb : ℂ) = 1 := by
      rw [← Complex.ofReal_one, ← hR]
      push_cast
      ring
    have hsa' : (sa : ℂ) ^ 2 = (ya : ℂ) := by rw [← Complex.ofReal_pow, hsa]
    have hsb' : (sb : ℂ) ^ 2 = (yb : ℂ) := by rw [← Complex.ofReal_pow, hsb]
    linear_combination (-(((γ * E2 : ℝ) : ℂ) * g ^ 2)) * hR' -
      ((γ * E2 : ℝ) : ℂ) ^ 2 * g ^ 2 * ((E1 / (γ * ya * yb) : ℝ) : ℂ) *
        ((sb : ℂ) ^ 2 * hsa' + (ya : ℂ) * hsb')
  obtain ⟨hn0, hg0⟩ := bgm_gen_congr (γ := γ) hloc
  set S : (Site l → ℝ) × ℝ → ℂ := fun p' => ((p'.2 - Real.log γ : ℝ) : ℂ) with hSdef
  set La : (Site l → ℝ) × ℝ → ℂ := fun p' => ((Real.log (rootField' H0 E γ p' a).im : ℝ) : ℂ)
    with hLadef
  set Lb : (Site l → ℝ) × ℝ → ℂ := fun p' => ((Real.log (rootField' H0 E γ p' b).im : ℝ) : ℂ)
    with hLbdef
  have hSs : ContDiffAt ℝ 2 S p := Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (contDiff_snd.contDiffAt.sub contDiffAt_const)
  have hLas : ContDiffAt ℝ 2 La p := Complex.ofRealCLM.contDiff.contDiffAt.comp p hLa
  have hLbs : ContDiffAt ℝ 2 Lb p := Complex.ofRealCLM.contDiff.contDiffAt.comp p hLb
  have hS : (∀ j, noiseCoef γ S p j = 0) ∧ gen γ S p = 1 := by
    refine ⟨fun j => by simp [noiseCoef, hSdef], ?_⟩
    have hd : HasDerivAt (fun s => S (p.1, s)) 1 p.2 := by
      have := ((hasDerivAt_id p.2).sub_const (Real.log γ)).ofReal_comp
      simpa [hSdef] using this
    simp only [gen, hd.deriv]
    simp [hSdef, iteratedFDeriv_const_of_ne]
  have hψeq : (fun p' => ((ψ p' : ℝ) : ℂ)) =
      fun p' => 1 * S p' + (-1) * (1 * La p' + 1 * Lb p') := by
    funext p'
    simp only [hψdef, hSdef, hLadef, hLbdef]
    push_cast
    ring
  have hL2 : ContDiffAt ℝ 2 (fun p' => 1 * La p' + 1 * Lb p') p :=
    (contDiffAt_const.mul hLas).add (contDiffAt_const.mul hLbs)
  obtain ⟨hnL, hgL⟩ := bgm_gen_lin (γ := γ) hLas hLbs 1 1
  obtain ⟨hnψ, hgψ⟩ := bgm_gen_lin (γ := γ) hSs hL2 1 (-1)
  obtain ⟨hnR, hgR⟩ := bgm_gen_exp hγ hψ
  rw [hψeq] at hnR hgR
  have hRs : ContDiffAt ℝ 2 (fun p' => ((Real.exp (ψ p') : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (Real.contDiff_exp.contDiffAt.comp p hψ)
  obtain ⟨hn1, hg1⟩ := bgm_gen_prod_rule hγ hC hC
  obtain ⟨hn2, hg2⟩ := bgm_gen_prod_rule hγ (hC.mul hC) hRs
  have hya := (bgm_gen_root hH hγ hp).1.2.2 a
  have hyb := (bgm_gen_root hH hγ hp).1.2.2 b
  have hRv : Real.exp (ψ p) = 1 / (d.β * d.y a * d.y b) := by
    have hes : Real.exp p.2 * Real.exp (-p.2) = 1 := by rw [← Real.exp_add]; simp
    simp only [hψdef, Real.exp_sub, Real.exp_log hγ, Real.exp_log hya, Real.exp_log hyb, hd,
      stateData', RespData.y, remVar]
    field_simp
    linarith
  have hYa := fun j => logY_response' hH hγ hp j a
  have hYb := fun j => logY_response' hH hγ hp j b
  have hnA : ∀ j, noiseCoef γ La p j = (((stateData' H0 E γ p).u j a).im : ℂ) := fun j => (hYa j).1
  have hnB : ∀ j, noiseCoef γ Lb p j = (((stateData' H0 E γ p).u j b).im : ℂ) := fun j => (hYb j).1
  have hCr := fun j => C_response' hH hγ hp j a b
  refine ⟨fun j => ?_, ?_⟩
  · rw [hn0, hn2, hn1, hnR, hnψ, hnL, hS.1, (hYa j).1, (hYb j).1, (hCr j).1, hRv]
    push_cast
    ring
  · rw [hg0, hg2, hg1, hgR, hgψ, hgL, hS.2, (hYa a).2.1, (hYb a).2.1]
    simp only [hn1, hnR, hnψ, hnL, hS.1, hnA, hnB, fun j => (hCr j).1, (hCr a).2, hRv]
    push_cast
    exact bgm_Q_alg _ _ _ _ _ (fun x => (((stateData' H0 E γ p).u x a).im : ℂ))
      (fun x => (((stateData' H0 E γ p).u x b).im : ℂ)) (fun x => (stateData' H0 E γ p).Nxi x a b)


/-- The resolvent of every state is symmetric. -/
private theorem bgm_stateG_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    stateG' H0 E γ p b a = stateG' H0 E γ p a b := by
  have hT : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p))ᵀ =
      fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
    rw [fieldPencil, transpose_sub, transpose_sub,
      root_transpose_eq (bgm_herm hH _) (bgm_real hH _), transpose_smul, transpose_one,
      transpose_smul, diagonal_transpose]
  unfold stateG'
  rw [← transpose_apply
      (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p))⁻¹ a b,
    transpose_nonsing_inv, hT]

/-- The `Z`-gradient of `Q` from its noise coefficients: `∂_y Q_ab = 2C_ab N(y)_ab/(√β βy_ay_b)`. -/
private theorem bgm_dQ {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (a b y : Site l) :
    fderiv ℝ (fun Z' => analyticQ (stateG' H0 E γ (Z', s)) (remVar γ s) a b) Z (Pi.single y 1) =
      2 * ((1 / (Real.sqrt (stateData' H0 E γ (Z, s)).β * ((stateData' H0 E γ (Z, s)).β *
        (stateData' H0 E γ (Z, s)).y a * (stateData' H0 E γ (Z, s)).y b)) : ℝ) : ℂ) *
        (stateData' H0 E γ (Z, s)).C a b * (stateData' H0 E γ (Z, s)).Nxi y a b := by
  have h := (bgm_Q_response hH hγ hp a b).1 y
  simp only [noiseCoef] at h
  have hβ : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hs : (Real.sqrt (remVar γ s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
  have hsq : (Real.sqrt (remVar γ s) : ℂ) ≠ 0 := hs
  rw [← mul_right_inj' hs, h]
  change 2 * ((1 / (remVar γ s * (stateData' H0 E γ (Z, s)).y a *
    (stateData' H0 E γ (Z, s)).y b) : ℝ) :
    ℂ) * _ * _ = (Real.sqrt (remVar γ s) : ℂ) * (2 * ((1 / (Real.sqrt (remVar γ s) *
      (remVar γ s * (stateData' H0 E γ (Z, s)).y a * (stateData' H0 E γ (Z, s)).y b)) : ℝ) :
        ℂ) * _ * _)
  push_cast
  field_simp

/-- At a guard state the `Z`-gradient of `Q` has bracket at most `4√J𝒜²γ/((1 − q)²β)`, for `Q`
and for `Q*` (§5.3.4, the bracket of `d𝒩` from (5.21)). -/
private theorem bgm_grad {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ q J Ac KV C8 : ℝ} (hγ : 0 < γ) (hq : 0 < q ∧ q < 1)
    {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (hguard : RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV C8 8) (w : Site l → ℂ) :
    ∑ y, ∑ a, ‖∑ b, fderiv ℝ (fun Z' => analyticQ (stateG' H0 E γ (Z', s)) (remVar γ s) a b) Z
        (Pi.single y 1) * w b‖ ^ 2 ≤
      4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2 / remVar γ s * ∑ a, ‖w a‖ ^ 2 := by
  set d := stateData' H0 E γ (Z, s) with hd
  obtain ⟨ν, q', hν⟩ := hp
  have hrf : rootField' H0 E γ (Z, s) = ν := (rootField_eq' hH hν hγ).2
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : 0 < d.m := one_div_pos.2 hγ
  have hνd : IsPositiveRoot (respHam' H0 Z) E d.β d.ν := by
    change IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s))
    rw [hrf]
    exact hν.1
  have hG : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := rfl
  obtain ⟨hsym, -, -, -, -, hrow, hmass', -⟩ := resp_markov (bgm_herm hH Z) (bgm_real hH Z) d hm hβ
    hνd hG ⟨hq.1.le, hq.2⟩ hguard.1
  have hy : ∀ a, 0 < d.y a := hνd.2.2
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hmass : ∀ a, d.mass a = d.h * d.y a ^ 2 := fun a => rfl
  have hh : 0 < d.h := div_pos hβ hm
  have hDs : ∀ a b, d.D b a = d.D a b := fun a b => by
    have : d.C b a = d.C a b := by
      have := congrFun (congrFun hsym a) b
      rwa [transpose_apply] at this
    simp only [RespData.D, this]
    ring
  set K0 := Real.sqrt J * Ac ^ 2 / (d.m * (1 - q) ^ 2) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  -- one row
  have hT : ∀ a, ∑ y, ‖∑ b, fderiv ℝ (fun Z' => analyticQ (stateG' H0 E γ (Z', s)) (remVar γ s) a b)
      Z (Pi.single y 1) * w b‖ ^ 2 ≤
        K0 * ∑ b, d.P a b * (4 * ‖w b‖ ^ 2 * (d.y a ^ 2 / (d.β * d.y b ^ 2))) := fun a => by
    set f : Site l → ℂ := fun b => 2 * w b * ((d.y a / (Real.sqrt d.β * d.y b) : ℝ) : ℂ) with hf
    have h := (resp_noiseTest (bgm_herm hH Z) (bgm_real hH Z) d hm hβ hνd hG ⟨hq.1.le, hq.2⟩
      hguard.1 hguard.2.1 hguard.2.2.1 f a).2
    have e1 : ∀ y, ∑ b, fderiv ℝ (fun Z' => analyticQ (stateG' H0 E γ (Z', s)) (remVar γ s) a b) Z
        (Pi.single y 1) * w b = ∑ b, (d.mass b : ℂ) * f b * d.Phi a b * d.Nxi y a b /
          ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ) := fun y => by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [bgm_dQ hH hγ ⟨ν, q', hν⟩ a b y]
      have hma := mul_pos hm (mul_pos hh (pow_pos (hy a) 2))
      have hmb := mul_pos hh (pow_pos (hy b) 2)
      have hsq : Real.sqrt (d.m * d.mass a * d.mass b) * Real.sqrt (d.m * d.mass a * d.mass b) =
          d.m * d.mass a * d.mass b := Real.mul_self_sqrt (by rw [hmass, hmass]; positivity)
      have hspos : 0 < Real.sqrt (d.m * d.mass a * d.mass b) :=
        Real.sqrt_pos.2 (by rw [hmass, hmass]; positivity)
      have hsb : 0 < Real.sqrt d.β := Real.sqrt_pos.2 hβ
      simp only [RespData.Phi, hf]
      rw [← hd]
      have hsq' : ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ) *
          ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ) =
            ((d.m * d.mass a * d.mass b : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hsq]
      have hne : ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 hspos.ne'
      have hmab : (((d.m * d.mass a * d.mass b : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by rw [hmass, hmass]; positivity)
      rw [hmass, hmass] at hsq' hmab ⊢
      have hβm : (d.β : ℂ) = (d.m : ℂ) * (d.h : ℂ) := by rw [← Complex.ofReal_mul, hmh]
      push_cast at hsq' hmab ⊢
      field_simp
      rw [hβm] at *
      have hX : ((Real.sqrt (d.m * d.h ^ 2 * d.y a ^ 2 * d.y b ^ 2) : ℝ) : ℂ) ^ 2 =
          (d.m : ℂ) * (d.h : ℂ) ^ 2 * (d.y a : ℂ) ^ 2 * (d.y b : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
        push_cast
        ring
      have h1 : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
      have h2 : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy b).ne'
      have h3 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
      have h4 : (d.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
      have h5 : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsb.ne'
      rw [hX]
      field_simp
    simp only [e1]
    refine h.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsb : 0 < Real.sqrt d.β := Real.sqrt_pos.2 hβ
    have hn : ‖f b‖ = 2 * ‖w b‖ * (d.y a / (Real.sqrt d.β * d.y b)) := by
      simp only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (hy a) (mul_pos hsb (hy b)))]
      norm_num
    rw [hn, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hβ.le]
    ring
  have hP : ∀ a b, d.P a b * (d.y a ^ 2 / (d.β * d.y b ^ 2)) = d.P b a / d.β := fun a b => by
    simp only [RespData.P, hmass, hDs b a]
    have := (hy b).ne'
    field_simp
  calc ∑ y, ∑ a, ‖∑ b, fderiv ℝ (fun Z' => analyticQ (stateG' H0 E γ (Z', s)) (remVar γ s) a b) Z
        (Pi.single y 1) * w b‖ ^ 2
      = ∑ a, ∑ y, ‖∑ b, fderiv ℝ (fun Z' => analyticQ (stateG' H0 E γ (Z', s)) (remVar γ s) a b) Z
        (Pi.single y 1) * w b‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ a, K0 * ∑ b, d.P a b * (4 * ‖w b‖ ^ 2 * (d.y a ^ 2 / (d.β * d.y b ^ 2))) :=
        Finset.sum_le_sum fun a _ => hT a
    _ = 4 * K0 / d.β * ∑ b, ‖w b‖ ^ 2 * ∑ a, d.P b a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        have := hP a b
        rw [show d.P a b * (4 * ‖w b‖ ^ 2 * (d.y a ^ 2 / (d.β * d.y b ^ 2))) =
          4 * ‖w b‖ ^ 2 * (d.P a b * (d.y a ^ 2 / (d.β * d.y b ^ 2))) by ring, this]
        ring
    _ = 4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2 / remVar γ s * ∑ a, ‖w a‖ ^ 2 := by
        have hrow' : ∀ b, ∑ a, d.P b a = 1 := fun b => hrow b
        simp only [hrow', mul_one, hK0]
        have hmγ : d.m = 1 / γ := rfl
        have hrv : d.β = remVar γ s := rfl
        rw [hmγ, hrv]
        have := hq.2
        have h1q : (1 - q) ≠ 0 := by linarith
        field_simp


/-! ### Operator-norm bounds -/

section OpNorm

/-- The `ℓ²` norm of a vector of `Site l → ℂ`. -/
private theorem bgm_l2_eq (u : Site l → ℂ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖ = Real.sqrt (∑ x, ‖u x‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]

/-- `AnalyticGap A s` in square-root form. -/
private theorem bgm_gap_iff {A : Matrix (Site l) (Site l) ℂ} {s : ℝ} (hs : 0 ≤ s) :
    AnalyticGap A s ↔ ∀ v : Site l → ℂ,
      Real.sqrt (∑ x, ‖(A *ᵥ v) x‖ ^ 2) ≤ s * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
  refine forall_congr' fun v => ?_
  have e : s * Real.sqrt (∑ x, ‖v x‖ ^ 2) = Real.sqrt (s ^ 2 * ∑ x, ‖v x‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
  rw [e, Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))]

/-- The gap level is monotone. -/
theorem bgm_gap_mono {A : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : AnalyticGap A s) : AnalyticGap A t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The gap level of a sum. -/
private theorem bgm_gap_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : AnalyticGap A s) (hB : AnalyticGap B t) : AnalyticGap (A + B) (s + t) := by
  rw [bgm_gap_iff hs] at hA
  rw [bgm_gap_iff ht] at hB
  rw [bgm_gap_iff (add_nonneg hs ht)]
  intro v
  have h := norm_add_le (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Site l))
    (WithLp.toLp 2 (B *ᵥ v))
  rw [← WithLp.toLp_add, bgm_l2_eq, bgm_l2_eq, bgm_l2_eq, ← add_mulVec] at h
  linarith [hA v, hB v]

/-- The gap level of a real multiple. -/
private theorem bgm_gap_smul {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (c : ℝ)
    (hA : AnalyticGap A t) : AnalyticGap (((c : ℝ) : ℂ) • A) (|c| * t) := fun v => by
  have e : ∀ x, ‖((((c : ℝ) : ℂ) • A) *ᵥ v) x‖ ^ 2 = c ^ 2 * ‖(A *ᵥ v) x‖ ^ 2 := fun x => by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  simp only [e, ← Finset.mul_sum]
  rw [mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA v) (sq_nonneg c)

/-- The gap level of a finite sum. -/
private theorem bgm_gap_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix (Site l) (Site l) ℂ)
    (t : κ → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (h : ∀ i ∈ s, AnalyticGap (A i) (t i)) :
    AnalyticGap (∑ i ∈ s, A i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact bgm_gap_add (ht i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg fun j hj => ht j (Finset.mem_insert_of_mem hj))
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
        fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A matrix with entries at most `ε` has gap level `|Λ| ε`. -/
private theorem bgm_gap_entry {A : Matrix (Site l) (Site l) ℂ} {ε : ℝ}
    (h : ∀ a b, ‖A a b‖ ≤ ε) : AnalyticGap A (Fintype.card (Site l) * ε) := fun v => by
  have hrow : ∀ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ Fintype.card (Site l) * ε ^ 2 * ∑ x, ‖v x‖ ^ 2 := fun a => by
    have h1 : ‖(A *ᵥ v) a‖ ≤ ∑ b, ‖A a b‖ * ‖v b‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖A a b‖) fun b => ‖v b‖
    have h3 : ∑ b, ‖A a b‖ ^ 2 ≤ Fintype.card (Site l) * ε ^ 2 := by
      calc ∑ b, ‖A a b‖ ^ 2 ≤ ∑ _b : Site l, ε ^ 2 :=
            Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (h a b) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 : 0 ≤ ‖(A *ᵥ v) a‖ := norm_nonneg _
    calc ‖(A *ᵥ v) a‖ ^ 2 ≤ (∑ b, ‖A a b‖ * ‖v b‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ (∑ b, ‖A a b‖ ^ 2) * ∑ b, ‖v b‖ ^ 2 := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ a, ‖(A *ᵥ v) a‖ ^ 2 ≤ ∑ _a : Site l, Fintype.card (Site l) * ε ^ 2 * ∑ x, ‖v x‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [NeZero l] in
/-- Unrolling the recursion `Q_{m+1} = e^{−(S_{m+1} − S_m)} Q_m + R_m`. -/
private theorem bgm_unroll (S : ℕ → ℝ) (Q R : ℕ → Matrix (Site l) (Site l) ℂ) (J : ℕ)
    (h : ∀ m < J, Q (m + 1) = ((Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • Q m + R m) :
    Q J = ((Real.exp (-(S J - S 0)) : ℝ) : ℂ) • Q 0 +
      ∑ m ∈ Finset.range J, ((Real.exp (-(S J - S (m + 1))) : ℝ) : ℂ) • R m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [h J (Nat.lt_succ_self J), ih fun m hm => h m (Nat.lt_succ_of_lt hm),
      Finset.sum_range_succ, smul_add, Finset.smul_sum, smul_smul]
    simp only [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, sub_self, neg_zero, Real.exp_zero,
      Complex.ofReal_one, one_smul]
    have e1 : -(S (J + 1) - S J) + -(S J - S 0) = -(S (J + 1) - S 0) := by ring
    have e2 : ∀ m, -(S (J + 1) - S J) + -(S J - S (m + 1)) = -(S (J + 1) - S (m + 1)) :=
      fun m => by ring
    simp only [e1, e2, add_assoc]

/-- The pathwise bound: unrolling the recursion, the gap level of `Q_J` is at most the
interpolated level plus the martingale, last-step, second-order and error contributions. -/
private theorem bgm_path (S : ℕ → ℝ) (hS : Monotone S)
    (Q W L L' Y E : ℕ → Matrix (Site l) (Site l) ℂ) (J : ℕ) {q₀ X r ρ rY ε₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hX : 0 ≤ X) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hrY : 0 ≤ rY) (hε : 0 ≤ ε₀)
    (hrec : ∀ m < J, Q (m + 1) = ((Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • Q m +
      ((1 - Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • W m + L m + Y m + E m)
    (hQ0 : AnalyticGap (Q 0) q₀) (hW : ∀ m < J, AnalyticGap (W m) X)
    (hL : AnalyticGap (∑ m ∈ Finset.range J,
      ((Real.exp (-(S J - S (m + 1))) : ℝ) : ℂ) • L' m) r)
    (hLL : ∀ m, m + 1 < J → L m = L' m) (hLL' : ∀ a b, ‖(L (J - 1) - L' (J - 1)) a b‖ ≤ ρ)
    (hY : ∀ k ≤ J, ∀ a b, ‖(∑ m ∈ Finset.range k, Y m) a b‖ ≤ rY)
    (hE : ∀ a b, ∑ m ∈ Finset.range J, ‖E m a b‖ ≤ ε₀) :
    AnalyticGap (Q J) (Real.exp (-(S J - S 0)) * q₀ + (1 - Real.exp (-(S J - S 0))) * X + r +
      Fintype.card (Site l) * ρ + Fintype.card (Site l) * (2 * rY) +
      Fintype.card (Site l) * ε₀) := by
  set w : ℕ → ℝ := fun m => Real.exp (-(S J - S (m + 1))) with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => (Real.exp_pos _).le
  have hwm : Monotone w := fun a b hab => Real.exp_le_exp.2 (by
    have := hS (Nat.succ_le_succ hab); linarith)
  have hw1 : ∀ m < J, w m ≤ 1 := fun m hm => Real.exp_le_one_iff.2 (by
    have := hS (Nat.succ_le_of_lt hm); linarith)
  have hu := bgm_unroll S Q (fun m => ((1 - Real.exp (-(S (m + 1) - S m)) : ℝ) : ℂ) • W m +
    L m + Y m + E m) J (fun m hm => by rw [hrec m hm]; abel)
  have hsplit : Q J = ((Real.exp (-(S J - S 0)) : ℝ) : ℂ) • Q 0 +
      (∑ m ∈ Finset.range J, (((w m * (1 - Real.exp (-(S (m + 1) - S m))) : ℝ) : ℂ) • W m)) +
      (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • L' m) +
      (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • (L m - L' m)) +
      (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • Y m) +
      ∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • E m := by
    rw [hu]
    simp only [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_mul, mul_smul, hw]
    simp only [smul_add, smul_sub]
    abel
  rw [hsplit]
  set V : ℝ := (Fintype.card (Site l) : ℝ)
  have hV : 0 ≤ V := Nat.cast_nonneg _
  -- the initial term
  have h1 := bgm_gap_smul (Real.exp (-(S J - S 0))) hQ0
  rw [abs_of_pos (Real.exp_pos _)] at h1
  -- the drift term
  have htel : ∑ m ∈ Finset.range J, w m * (1 - Real.exp (-(S (m + 1) - S m))) =
      1 - Real.exp (-(S J - S 0)) := by
    have e : ∀ m, w m * (1 - Real.exp (-(S (m + 1) - S m))) =
        Real.exp (-(S J - S (m + 1))) - Real.exp (-(S J - S m)) := fun m => by
      simp only [hw, mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_range_sub
      (fun m => Real.exp (-(S J - S m)))]
    simp
  have h2 : AnalyticGap (∑ m ∈ Finset.range J,
      (((w m * (1 - Real.exp (-(S (m + 1) - S m))) : ℝ) : ℂ) • W m))
      ((1 - Real.exp (-(S J - S 0))) * X) := by
    have hc : ∀ m, 0 ≤ w m * (1 - Real.exp (-(S (m + 1) - S m))) := fun m =>
      mul_nonneg (hw0 m) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by
        have := hS (Nat.le_succ m); linarith)))
    have h := bgm_gap_sum (Finset.range J) _ _
      (fun m _ => mul_nonneg (abs_nonneg _) hX)
      fun m hm => bgm_gap_smul (w m * (1 - Real.exp (-(S (m + 1) - S m))))
        (hW m (Finset.mem_range.1 hm))
    simp only [abs_of_nonneg (hc _), ← Finset.sum_mul, htel] at h
    exact h
  -- the last-step term
  have h4 : AnalyticGap (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • (L m - L' m)) (V * ρ) := by
    refine bgm_gap_entry fun a b => ?_
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · subst hJ; simp [hρ]
    · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
        rw [hLL m (by have := Finset.mem_range.1 hm; omega), sub_self, smul_zero], zero_add]
      have hw1' : w J' = 1 := by simp [hw]
      rw [hw1', Complex.ofReal_one, one_smul]
      simpa using hLL' a b
  -- the second-order term, by Abel summation
  have h5 : AnalyticGap (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • Y m) (V * (2 * rY)) := by
    refine bgm_gap_entry fun a b => ?_
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · subst hJ; simp [hrY]
    · have hA := (grid_duhamel).2 ℂ w (fun k => (∑ m ∈ Finset.range k, Y m) a b) J rY hJ
        (by simp) hw0 hwm fun k hk => hY k hk a b
      have e : (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • Y m) a b =
          ∑ k ∈ Finset.range J, w k • ((∑ m ∈ Finset.range (k + 1), Y m) a b -
            (∑ m ∈ Finset.range k, Y m) a b) := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_range_succ, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul]
      rw [e]
      refine hA.trans ?_
      have := hw1 (J - 1) (by omega)
      nlinarith
  -- the error term
  have h6 : AnalyticGap (∑ m ∈ Finset.range J, ((w m : ℝ) : ℂ) • E m) (V * ε₀) := by
    refine bgm_gap_entry fun a b => ?_
    rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm => ?_).trans (hE a b))
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 m)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 m (Finset.mem_range.1 hm))
  have hq0' : 0 ≤ Real.exp (-(S J - S 0)) * q₀ := mul_nonneg (Real.exp_pos _).le hq₀
  have hX' : 0 ≤ (1 - Real.exp (-(S J - S 0))) * X := mul_nonneg (sub_nonneg.2
    (Real.exp_le_one_iff.2 (by have := hS (Nat.zero_le J); linarith))) hX
  exact bgm_gap_add (by positivity) (by positivity) (bgm_gap_add (by positivity)
    (by positivity) (bgm_gap_add (by positivity) (by positivity) (bgm_gap_add
      (by positivity) hr (bgm_gap_add hq0' hX' h1 h2) hL) h4) h5) h6

omit [NeZero l] in
/-- Cauchy–Schwarz for finite real sums in square-root form. -/
private theorem bgm_cs {κ : Type*} [Fintype κ] (f g : κ → ℝ) :
    ∑ i, f i * g i ≤ Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ i, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Cauchy–Schwarz for double sums. -/
private theorem bgm_cs2 (f g : Site l → Site l → ℝ) :
    ∑ a, ∑ b, f a b * g a b ≤
      Real.sqrt (∑ a, ∑ b, f a b ^ 2) * Real.sqrt (∑ a, ∑ b, g a b ^ 2) := by
  have h := bgm_cs (fun p : Site l × Site l => f p.1 p.2) fun p => g p.1 p.2
  simpa only [Fintype.sum_prod_type] using h

/-- Cauchy–Schwarz for triple sums. -/
private theorem bgm_cs3 (f g : Site l → Site l → Site l → ℝ) :
    ∑ a, ∑ b, ∑ j, f a b j * g a b j ≤
      Real.sqrt (∑ a, ∑ b, ∑ j, f a b j ^ 2) * Real.sqrt (∑ a, ∑ b, ∑ j, g a b j ^ 2) := by
  have h := bgm_cs (fun p : Site l × Site l × Site l => f p.1 p.2.1 p.2.2)
    fun p => g p.1 p.2.1 p.2.2
  simpa only [Fintype.sum_prod_type] using h

/-- A bound on the bilinear form `∑_ab x̄_a A_ab z_b` bounds the gap level. -/
private theorem bgm_gap_of_bil {A : Matrix (Site l) (Site l) ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x z : Site l → ℂ, ‖∑ a, ∑ b, star (x a) * A a b * z b‖ ≤
      s * Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ b, ‖z b‖ ^ 2)) : AnalyticGap A s := by
  rw [bgm_gap_iff hs]
  intro z
  have e : ∑ a, ∑ b, star ((A *ᵥ z) a) * A a b * z b = ((∑ a, ‖(A *ᵥ z) a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.mul_conj', mul_comm, Complex.star_def]
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h1 := h (A *ᵥ z) z
  rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
  set y := Real.sqrt (∑ a, ‖(A *ᵥ z) a‖ ^ 2)
  have hy : y ^ 2 = ∑ a, ‖(A *ᵥ z) a‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hz0 : 0 ≤ Real.sqrt (∑ b, ‖z b‖ ^ 2) := Real.sqrt_nonneg _
  rw [← hy] at h1
  by_contra hc
  have hc' := lt_of_not_ge hc
  have hyp : 0 < y := lt_of_le_of_lt (mul_nonneg hs hz0) hc'
  nlinarith [mul_lt_mul_of_pos_left hc' hyp]

/-- The second-order remainder of the drift of `Q`: for a symmetric contraction `C` with
`∑_b |C_ab|² = α_a^{−2}`, the matrix
`α_aα_b(2C_ab M_ab + ∑_j(2N⁰(j)_ab N¹(j)_ab + N¹(j)_ab²))`, with `N⁰(j)_ab = −ζ_jC_ajC_jb`,
`ζ_j² = α_j²`, `N¹(j) = C[u(j)]C`, `∑_j |u(j)_c|² ≤ U` and `α_b²∑_a|M_ab|² ≤ t²`, has gap level
`2t + 2√U + U` (the remainder `𝓔` in the proof of (5.35)). -/
private theorem bgm_Egap (C M : Matrix (Site l) (Site l) ℂ) (α ζ : Site l → ℝ)
    (u : Site l → Site l → ℂ) {t U : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) (hCt : ∀ a b, C b a = C a b)
    (hC1 : OpNormLe C 1) (hα : ∀ a, 0 < α a) (hrow : ∀ a, α a ^ 2 * ∑ b, ‖C a b‖ ^ 2 = 1)
    (hζ : ∀ j, ζ j ^ 2 = α j ^ 2) (hu : ∀ c, ∑ j, ‖u j c‖ ^ 2 ≤ U)
    (hM : ∀ b, α b ^ 2 * ∑ a, ‖M a b‖ ^ 2 ≤ t ^ 2) :
    AnalyticGap (of fun a b => ((α a * α b : ℝ) : ℂ) * (2 * C a b * M a b +
      ∑ j, (2 * (-((ζ j : ℂ) * C a j * C j b)) * (∑ c, C a c * u j c * C c b) +
        (∑ c, C a c * u j c * C c b) ^ 2))) (2 * t + 2 * Real.sqrt U + U) := by
  have hcol : ∀ b, α b ^ 2 * ∑ a, ‖C a b‖ ^ 2 = 1 := fun b => by
    rw [← hrow b]; congr 1; exact Finset.sum_congr rfl fun a _ => by rw [hCt]
  set N1 : Site l → Site l → Site l → ℂ := fun j a b => ∑ c, C a c * u j c * C c b with hN1
  set N0 : Site l → Site l → Site l → ℂ := fun j a b => -((ζ j : ℂ) * C a j * C j b) with hN0
  -- the row and column bounds of `N¹` and `N⁰`
  have hN1r : ∀ a, α a ^ 2 * ∑ j, ∑ b, ‖N1 j a b‖ ^ 2 ≤ U := fun a => by
    have h1 : ∀ j, ∑ b, ‖N1 j a b‖ ^ 2 ≤ ∑ c, ‖C a c‖ ^ 2 * ‖u j c‖ ^ 2 := fun j => by
      have h := hC1 (fun c => C a c * u j c)
      have e : ∀ b, N1 j a b = (C *ᵥ fun c => C a c * u j c) b := fun b => by
        simp only [hN1, mulVec, dotProduct]
        exact Finset.sum_congr rfl fun c _ => by rw [hCt b c]; ring
      simp only [e, one_pow, one_mul, norm_mul, mul_pow] at h ⊢
      exact h
    calc α a ^ 2 * ∑ j, ∑ b, ‖N1 j a b‖ ^ 2
        ≤ α a ^ 2 * ∑ j, ∑ c, ‖C a c‖ ^ 2 * ‖u j c‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h1 j) (sq_nonneg _)
      _ = α a ^ 2 * ∑ c, ‖C a c‖ ^ 2 * ∑ j, ‖u j c‖ ^ 2 := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ α a ^ 2 * ∑ c, ‖C a c‖ ^ 2 * U :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (hu c) (sq_nonneg _)) (sq_nonneg _)
      _ = U := by rw [← Finset.sum_mul, ← mul_assoc, hrow, one_mul]
  have hN1c : ∀ b, α b ^ 2 * ∑ j, ∑ a, ‖N1 j a b‖ ^ 2 ≤ U := fun b => by
    have h1 : ∀ j, ∑ a, ‖N1 j a b‖ ^ 2 ≤ ∑ c, ‖C c b‖ ^ 2 * ‖u j c‖ ^ 2 := fun j => by
      have h := hC1 (fun c => u j c * C c b)
      have e : ∀ a, N1 j a b = (C *ᵥ fun c => u j c * C c b) a := fun a => by
        simp only [hN1, mulVec, dotProduct]
        exact Finset.sum_congr rfl fun c _ => by ring
      simp only [e, one_pow, one_mul, norm_mul, mul_pow] at h ⊢
      refine h.trans (le_of_eq (Finset.sum_congr rfl fun c _ => by ring))
    calc α b ^ 2 * ∑ j, ∑ a, ‖N1 j a b‖ ^ 2
        ≤ α b ^ 2 * ∑ j, ∑ c, ‖C c b‖ ^ 2 * ‖u j c‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h1 j) (sq_nonneg _)
      _ = α b ^ 2 * ∑ c, ‖C c b‖ ^ 2 * ∑ j, ‖u j c‖ ^ 2 := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ α b ^ 2 * ∑ c, ‖C c b‖ ^ 2 * U :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (hu c) (sq_nonneg _)) (sq_nonneg _)
      _ = U := by rw [← Finset.sum_mul, ← mul_assoc, hcol, one_mul]
  have hN0c : ∀ b, α b ^ 2 * ∑ j, ∑ a, ‖N0 j a b‖ ^ 2 ≤ 1 := fun b => by
    have e : ∀ j, ∑ a, ‖N0 j a b‖ ^ 2 = ‖C j b‖ ^ 2 := fun j => by
      have hj := hcol j
      simp only [hN0, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hζ]
      have : α j ^ 2 * ∑ a, ‖C a j‖ ^ 2 = 1 := hj
      rw [this, one_mul]
    simp only [e]
    rw [show ∑ j, ‖C j b‖ ^ 2 = ∑ a, ‖C a b‖ ^ 2 from rfl, hcol]
  refine bgm_gap_of_bil (by positivity) fun x z => ?_
  set xn : Site l → ℝ := fun a => ‖x a‖ * α a with hxn
  set zn : Site l → ℝ := fun b => ‖z b‖ * α b with hzn
  have hx2 : ∑ a, ∑ b, (xn a * ‖C a b‖) ^ 2 = ∑ a, ‖x a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hrow a
    simp only [hxn, mul_pow, ← Finset.mul_sum]
    rw [mul_assoc, this, mul_one]
  have hxN1 : ∑ a, ∑ b, ∑ j, (xn a * ‖N1 j a b‖) ^ 2 ≤ U * ∑ a, ‖x a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have := hN1r a
    rw [Finset.sum_comm]
    simp only [hxn, mul_pow, ← Finset.mul_sum]
    nlinarith [sq_nonneg ‖x a‖]
  have hzN1 : ∑ a, ∑ b, ∑ j, (zn b * ‖N1 j a b‖) ^ 2 ≤ U * ∑ b, ‖z b‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have := hN1c b
    rw [Finset.sum_comm]
    simp only [hzn, mul_pow, ← Finset.mul_sum]
    nlinarith [sq_nonneg ‖z b‖]
  have hzN0 : ∑ a, ∑ b, ∑ j, (zn b * ‖N0 j a b‖) ^ 2 ≤ ∑ b, ‖z b‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    have := hN0c b
    rw [Finset.sum_comm]
    simp only [hzn, mul_pow, ← Finset.mul_sum]
    nlinarith [sq_nonneg ‖z b‖]
  have hzM : ∑ a, ∑ b, (zn b * ‖M a b‖) ^ 2 ≤ t ^ 2 * ∑ b, ‖z b‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have := hM b
    simp only [hzn, mul_pow, ← Finset.mul_sum]
    nlinarith [sq_nonneg ‖z b‖]
  -- the entrywise bound
  have hent : ∀ a b, ‖star (x a) * (of fun a b => ((α a * α b : ℝ) : ℂ) * (2 * C a b * M a b +
      ∑ j, (2 * (-((ζ j : ℂ) * C a j * C j b)) * (∑ c, C a c * u j c * C c b) +
        (∑ c, C a c * u j c * C c b) ^ 2))) a b * z b‖ ≤
      2 * ((xn a * ‖C a b‖) * (zn b * ‖M a b‖)) +
        2 * (∑ j, (xn a * ‖N1 j a b‖) * (zn b * ‖N0 j a b‖)) +
        ∑ j, (xn a * ‖N1 j a b‖) * (zn b * ‖N1 j a b‖) := fun a b => by
    rw [of_apply, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (hα a) (hα b)).le]
    have h1 : ‖2 * C a b * M a b + ∑ j, (2 * (-((ζ j : ℂ) * C a j * C j b)) *
        (∑ c, C a c * u j c * C c b) + (∑ c, C a c * u j c * C c b) ^ 2)‖ ≤
        2 * (‖C a b‖ * ‖M a b‖) + 2 * (∑ j, ‖N1 j a b‖ * ‖N0 j a b‖) +
          ∑ j, ‖N1 j a b‖ * ‖N1 j a b‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [add_assoc]
      refine add_le_add (le_of_eq (by rw [norm_mul, norm_mul]; norm_num; ring)) ?_
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_
      simp only [hN0, hN1, norm_mul, norm_pow]
      norm_num
      nlinarith [norm_nonneg (∑ c, C a c * u j c * C c b),
        norm_nonneg ((ζ j : ℂ) * C a j * C j b)]
    have h0 : 0 ≤ ‖x a‖ * (α a * α b) * ‖z b‖ := by
      have := hα a; have := hα b; positivity
    calc ‖x a‖ * (α a * α b * ‖2 * C a b * M a b + ∑ j, (2 * (-((ζ j : ℂ) * C a j * C j b)) *
          (∑ c, C a c * u j c * C c b) + (∑ c, C a c * u j c * C c b) ^ 2)‖) * ‖z b‖
        = (‖x a‖ * (α a * α b) * ‖z b‖) * ‖2 * C a b * M a b + ∑ j,
          (2 * (-((ζ j : ℂ) * C a j * C j b)) * (∑ c, C a c * u j c * C c b) +
            (∑ c, C a c * u j c * C c b) ^ 2)‖ := by ring
      _ ≤ (‖x a‖ * (α a * α b) * ‖z b‖) * (2 * (‖C a b‖ * ‖M a b‖) +
          2 * (∑ j, ‖N1 j a b‖ * ‖N0 j a b‖) + ∑ j, ‖N1 j a b‖ * ‖N1 j a b‖) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by
          simp only [hxn, hzn, mul_add, Finset.mul_sum]
          congr 1
          · congr 1
            · ring
            · exact Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  set X2 := ∑ a, ‖x a‖ ^ 2
  set Z2 := ∑ b, ‖z b‖ ^ 2
  have hX0 : 0 ≤ X2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ0 : 0 ≤ Z2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS1 := (bgm_cs2 (fun a b => xn a * ‖C a b‖) fun a b => zn b * ‖M a b‖).trans
    (mul_le_mul (le_of_eq (congrArg Real.sqrt hx2)) (Real.sqrt_le_sqrt hzM)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hS2 := (bgm_cs3 (fun a b j => xn a * ‖N1 j a b‖) fun a b j => zn b * ‖N0 j a b‖).trans
    (mul_le_mul (Real.sqrt_le_sqrt hxN1) (Real.sqrt_le_sqrt hzN0)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hS3 := (bgm_cs3 (fun a b j => xn a * ‖N1 j a b‖) fun a b j => zn b * ‖N1 j a b‖).trans
    (mul_le_mul (Real.sqrt_le_sqrt hxN1) (Real.sqrt_le_sqrt hzN1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul' _ hZ0, Real.sqrt_sq ht] at hS1
  rw [Real.sqrt_mul' _ hX0] at hS2 hS3
  rw [Real.sqrt_mul' _ hZ0] at hS3
  have hUU : Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hent a b))
  refine hsum.trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hxs := Real.sqrt_nonneg X2
  have hzs := Real.sqrt_nonneg Z2
  have hus := Real.sqrt_nonneg U
  nlinarith [mul_nonneg hxs hzs, mul_nonneg (mul_nonneg hxs hzs) hus]

end OpNorm

/-- At a state of `𝒰`, `Q_ab = C_ab²/(βy_ay_b)`. -/
private theorem bgm_Q_eq {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b =
      ((1 / ((stateData' H0 E γ p).β * (stateData' H0 E γ p).y a *
        (stateData' H0 E γ p).y b) : ℝ) : ℂ) *
        (stateData' H0 E γ p).C a b ^ 2 := by
  have hya := (bgm_gen_root hH hγ hp).1.2.2 a
  have hyb := (bgm_gen_root hH hγ hp).1.2.2 b
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  simp only [analyticQ, of_apply, stateData', RespData.C, RespData.y]
  have hsa : ((Real.sqrt (rootField' H0 E γ p a).im : ℝ) : ℂ) ^ 2 =
      (((rootField' H0 E γ p a).im : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hya.le]
  have hsb : ((Real.sqrt (rootField' H0 E γ p b).im : ℝ) : ℂ) ^ 2 =
      (((rootField' H0 E γ p b).im : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hyb.le]
  have h1 : (((rootField' H0 E γ p a).im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hya.ne'
  have h2 : (((rootField' H0 E γ p b).im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hyb.ne'
  have h3 : ((remVar γ p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  rw [mul_pow, mul_pow, mul_pow, hsa, hsb]
  push_cast
  field_simp

/-- The drift of `Q` at a guard state (the proof of (5.35)): with
`OpNormLe 𝒱 t₂`, `t₂ ≤ C₀J√γ`, the matrix `W = 𝓛Q + Q` has gap level
`q² + (2C₀ + 2/(1 − q) + 1/(1 − q)²)J√γ`. -/
private theorem bgm_drift {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ q J Ac KV C8 C0 : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (hguard : RespGuard (stateData' H0 E γ p) q J Ac KV C8 8)
    (hsup : ∃ t₂ : ℝ, 0 ≤ t₂ ∧ t₂ ≤ C0 * J * Real.sqrt γ ∧ OpNormLe (stateData' H0 E γ p).Vc t₂) :
    AnalyticGap (of fun a b =>
      gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b) p +
        analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b)
      (q ^ 2 + (2 * C0 + 2 / (1 - q) + 1 / (1 - q) ^ 2) * J * Real.sqrt γ) := by
  obtain ⟨t₂, ht₂, ht₂C, hVc⟩ := hsup
  set d := stateData' H0 E γ p with hd
  obtain ⟨ν, q', hν⟩ := hp
  have hp' : p ∈ rootDomain' H0 E γ := ⟨ν, q', hν⟩
  have hrf : rootField' H0 E γ p = ν := (rootField_eq' hH hν hγ).2
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : 0 < d.m := one_div_pos.2 hγ
  have hνd : IsPositiveRoot (respHam' H0 p.1) E d.β d.ν := by
    change IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hG : d.G = (fieldPencil (respHam' H0 p.1) E d.β d.ν)⁻¹ := rfl
  have hq' : 0 ≤ q ∧ q < 1 := ⟨hq.1.le, hq.2⟩
  obtain ⟨hsym, hCC, -, hC1, him, -, hmass', -, hdet, -⟩ :=
    resp_markov (bgm_herm hH p.1) (bgm_real hH p.1) d hm hβ hνd hG hq' hguard.1
  obtain ⟨-, -, hwu, -⟩ := resp_white (bgm_herm hH p.1) (bgm_real hH p.1) d hm hβ hνd hG hq'
    hguard.1
  have hy : ∀ a, 0 < d.y a := hνd.2.2
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have h1q : 0 < 1 - q := by linarith
  have hCt : ∀ a b, d.C b a = d.C a b := fun a b => by
    have := congrFun (congrFun hsym a) b
    rwa [transpose_apply] at this
  -- the row sums `∑_b |C_ab|² = βy_a²`
  have hrow0 : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.β * d.y a ^ 2 := fun a => by
    have h := congrFun (congrFun hCC a) a
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul,
      Matrix.mul_apply] at h
    simp only [conjTranspose_apply, Complex.star_def] at h
    rw [Complex.sub_conj] at h
    have h4 : ∑ b, d.C a b * (starRingEnd ℂ) (d.C a b) = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun b _ => Complex.mul_conj' _
    rw [h4, him a] at h
    have h5 : ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) = ((d.m * d.mass a : ℝ) : ℂ) := by
      have hI : (2 * Complex.I) ≠ 0 := by simp
      push_cast at h ⊢
      exact (mul_left_cancel₀ hI (by linear_combination h)).symm
    rw [Complex.ofReal_injective h5, RespData.mass, ← mul_assoc, hmh]
  have hcol0 : ∀ b, ∑ a, ‖d.C a b‖ ^ 2 = d.β * d.y b ^ 2 := fun b => by
    rw [← hrow0 b]; exact Finset.sum_congr rfl fun a _ => by rw [hCt]
  set α : Site l → ℝ := fun a => 1 / (Real.sqrt d.β * d.y a) with hα
  have hαp : ∀ a, 0 < α a := fun a => one_div_pos.2 (mul_pos (Real.sqrt_pos.2 hβ) (hy a))
  have hα2 : ∀ a, α a ^ 2 = 1 / (d.β * d.y a ^ 2) := fun a => by
    simp only [hα, div_pow, mul_pow, Real.sq_sqrt hβ.le, one_pow]
  have hrow : ∀ a, α a ^ 2 * ∑ b, ‖d.C a b‖ ^ 2 = 1 := fun a => by
    rw [hα2, hrow0]
    have := hy a
    field_simp
  set ζ : Site l → ℝ := fun j => 1 / Real.sqrt (d.m * d.mass j) with hζ
  have hζ2 : ∀ j, ζ j ^ 2 = α j ^ 2 := fun j => by
    have hmj : 0 < d.m * d.mass j := mul_pos hm (hmass' j).1
    rw [hα2, hζ]
    simp only [div_pow, one_pow, RespData.mass, ← mul_assoc, hmh]
    rw [Real.sq_sqrt (mul_pos hβ (pow_pos (hy j) 2)).le]
  -- the white-noise bound on `u`
  set U := J * γ / (1 - q) ^ 2 with hU
  have hU0 : 0 ≤ U := by positivity
  have hu : ∀ c, ∑ j, ‖d.u j c‖ ^ 2 ≤ U := fun c => by
    refine (hwu c).trans ?_
    have hJc : ∑ b, d.mass b * d.D c b ^ 2 ≤ J := by
      refine le_trans ?_ hguard.2.1
      simp only [RespData.J, mul_zero, pow_zero, mul_one]
      exact le_ciSup (f := fun a => ∑ b, d.mass b * d.D a b ^ 2) (Set.finite_range _).bddAbove c
    have e : d.m = 1 / γ := rfl
    rw [e, hU, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 / γ) * (1 - q) ^ 2 * (J * γ) = J * (1 - q) ^ 2 := by field_simp
    nlinarith [sq_nonneg (1 - q)]
  -- the column bound on `M = C𝒱C`
  have hM : ∀ b, α b ^ 2 * ∑ a, ‖(d.C * d.Vc * d.C) a b‖ ^ 2 ≤ t₂ ^ 2 := fun b => by
    have e : ∀ a, (d.C * d.Vc * d.C) a b = (d.C *ᵥ (d.Vc *ᵥ (d.C *ᵥ Pi.single b 1))) a :=
      fun a => by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
    have h1 := hC1 (d.Vc *ᵥ (d.C *ᵥ Pi.single b 1))
    have h2 := hVc (d.C *ᵥ Pi.single b 1)
    have e2 : ∑ a, ‖(d.C *ᵥ Pi.single b 1) a‖ ^ 2 = ∑ a, ‖d.C a b‖ ^ 2 := by
      rw [mulVec_single_one]; rfl
    simp only [e]
    rw [one_pow, one_mul] at h1
    rw [e2] at h2
    rw [hcol0] at h2
    have hα' := hα2 b
    have hb0 : 0 < d.β * d.y b ^ 2 := mul_pos hβ (pow_pos (hy b) 2)
    rw [hα']
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb0]
    linarith
  -- `N(j) = N⁰(j) + N¹(j)`
  have hξ : ∀ j, d.ξ j = d.Zdir j - d.u j := fun j => by
    have hS : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet
    have hS' : d.S = 1 + d.S * d.Qd := by
      rw [Matrix.mul_sub, Matrix.mul_one] at hS
      rw [← hS]; abel
    change d.S *ᵥ d.Zdir j = d.Zdir j - -((d.S * d.Qd) *ᵥ d.Zdir j)
    conv_lhs => rw [hS']
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    abel
  have hNxi : ∀ j a b, d.Nxi j a b =
      -((ζ j : ℂ) * d.C a j * d.C j b) + ∑ c, d.C a c * d.u j c * d.C c b := fun j a b => by
    have e : ∀ c, d.Zdir j c = if c = j then (ζ j : ℂ) else 0 := fun c => by
      simp only [RespData.Zdir, hζ]
    change (-(d.C * diagonal (d.ξ j) * d.C)) a b = _
    rw [Matrix.neg_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, hξ, Pi.sub_apply, e, mul_sub, sub_mul,
      Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  -- `W = Q² + E`
  have hR : ∀ a b, (1 / (d.β * d.y a * d.y b) : ℝ) = α a * α b := fun a b => by
    simp only [hα]
    have hsb := Real.sqrt_pos.2 hβ
    have := hy a; have := hy b
    field_simp
    rw [Real.sq_sqrt hβ.le]
  have hsq : ∀ j, ((ζ j : ℝ) : ℂ) ^ 2 = ((α j : ℝ) : ℂ) ^ 2 := fun j => by
    rw [← Complex.ofReal_pow, hζ2, Complex.ofReal_pow]
  have hWeq : (of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b) p +
      analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b) =
      analyticQ (stateG' H0 E γ p) (remVar γ p.2) ^ 2 +
      of fun a b => ((α a * α b : ℝ) : ℂ) * (2 * d.C a b * (d.C * d.Vc * d.C) a b +
        ∑ j, (2 * (-((ζ j : ℂ) * d.C a j * d.C j b)) * (∑ c, d.C a c * d.u j c * d.C c b) +
          (∑ c, d.C a c * d.u j c * d.C c b) ^ 2)) := by
    ext a b
    rw [of_apply, (bgm_Q_response hH hγ hp' a b).2, Matrix.add_apply,
      pow_two (analyticQ (stateG' H0 E γ p) (remVar γ p.2)),
      Matrix.mul_apply (M := analyticQ (stateG' H0 E γ p) (remVar γ p.2)), of_apply]
    simp only [bgm_Q_eq hH hγ hp', ← hd, hR, hNxi]
    have e1 : ∑ j, (-((ζ j : ℂ) * d.C a j * d.C j b) + ∑ c, d.C a c * d.u j c * d.C c b) ^ 2 =
        (∑ j, ((α j : ℝ) : ℂ) ^ 2 * d.C a j ^ 2 * d.C j b ^ 2) +
        ∑ j, (2 * (-((ζ j : ℂ) * d.C a j * d.C j b)) * (∑ c, d.C a c * d.u j c * d.C c b) +
          (∑ c, d.C a c * d.u j c * d.C c b) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hsq j]
      ring
    have e2 : ∑ c, ((α a * α c : ℝ) : ℂ) * d.C a c ^ 2 * (((α c * α b : ℝ) : ℂ) * d.C c b ^ 2) =
        ((α a * α b : ℝ) : ℂ) * ∑ j, ((α j : ℝ) : ℂ) ^ 2 * d.C a j ^ 2 * d.C j b ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      push_cast
      ring
    rw [e1, e2]
    ring
  have hQ2 : AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2) ^ 2) (q ^ 2) := fun v =>
    root_gap_pow hguard.1 2 v
  have hE := bgm_Egap d.C (d.C * d.Vc * d.C) α ζ d.u ht₂ hU0 hCt hC1 hαp hrow hζ2 hu hM
  rw [hWeq]
  refine bgm_gap_mono (by positivity) ?_ (bgm_gap_add (sq_nonneg q) (by positivity) hQ2 hE)
  -- the level
  have hsU : Real.sqrt U ≤ J * Real.sqrt γ / (1 - q) := by
    rw [hU, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h1q.le, Real.sqrt_mul (by linarith)]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h1q.le
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hUle : U ≤ J * Real.sqrt γ / (1 - q) ^ 2 := by
    rw [hU]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
    rw [Real.le_sqrt hγ.le hγ.le]
    nlinarith
  have e : (2 * C0 + 2 / (1 - q) + 1 / (1 - q) ^ 2) * J * Real.sqrt γ =
      2 * (C0 * J * Real.sqrt γ) + 2 * (J * Real.sqrt γ / (1 - q)) +
        J * Real.sqrt γ / (1 - q) ^ 2 := by
    field_simp
  rw [e]
  linarith

section Scalar

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
/-- For a real coordinate `F(θ, ·)` whose parameter `θ` is measurable for the past at the start
node, with `C³` bounds `K` along the frozen process, the step increment splits into the linear
part, a martingale increment `Y_{m+1} − Y_m` whose maximal partial sum exceeds `r_A` with
probability at most `2e^{−r_A²/(2(2K²x⁴γ²δ + 2η²))}`, and the clipped conditional mean `c_m`,
which is `v/2 ΔF` up to `K τ(d, v, x)` (the second-order Taylor step of the proof of (5.35)). -/
private theorem bgm_scalar {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    {x : ℝ} (hx : 1 ≤ x) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀)
    (F : Θ → ℕ → (ι → ℝ) → ℝ) (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2)
    {K δ rA η : ℝ} (hK : 0 ≤ K) (hδ : g.mesh ≤ δ) (hrA : 0 < rA) (hη : 0 < η)
    (h3 : ∀ ω k, ∀ Z ∈ G (θ ω) k, ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (F (θ ω) (k + 1)) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ ω) (k + 1)) Z'‖ ≤ K) :
    ∃ Y c : ℕ → GridSpace ι n Ωs → ℝ, (∀ ω, Y 0 ω = 0) ∧
      gridMeasure P {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|} ≤ ENNReal.ofReal (2 * Real.exp (-rA ^ 2 /
        (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) ∧
      ∀ᵐ ω ∂(gridMeasure P), ∀ m, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
        (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
        F (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2 -
            F (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 =
          Real.sqrt (g.stepVarN γ (k₀ + m)) * fderiv ℝ (F (θ ω) (k₀ + m + 1))
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 (drawAt ω (k₀ + m)) + (Y (m + 1) ω - Y m ω) +
            c m ω ∧
        |c m ω - g.stepVarN γ (k₀ + m) / 2 *
          laplacianAt (F (θ ω) (k₀ + m + 1)) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2| ≤
            K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + m)) x := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := ι) P with hμdef
  have hx0 : 0 ≤ x := by linarith
  have hδ0 : 0 ≤ δ := (bgm_step_le_mesh g n).trans hδ |>.trans' (by
    rw [sub_nonneg]; exact bgm_time_mono g (Nat.le_succ n))
  set d := Fintype.card ι with hd
  have hv : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * δ := fun k => by
    obtain ⟨h1, h2⟩ := bgm_stepVar_le g hγ.le k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ((bgm_step_le_mesh g k).trans hδ) hγ.le)⟩
  have hΔ : ∀ k, 0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ δ :=
    fun k => ⟨sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k)),
      (bgm_step_le_mesh g k).trans hδ⟩
  -- the open sets where `F_k(t, ·)` is `C³`
  set U : Θ → ℕ → Set (ι → ℝ) := fun t k => {Z | ContDiffAt ℝ 3 (F t k) Z} with hUdef
  have hU : ∀ t k, IsOpen (U t k) := fun t k => isOpen_iff_mem_nhds.2 fun Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).eventually (by decide)
  have hF3 : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k) := fun t k Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).contDiffWithinAt
  have hball : ∀ ω m, ∀ z ∈ G (θ ω) (k₀ + m),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) ⊆ U (θ ω) (k₀ + m + 1) :=
    fun ω m z hz z' hz' => (h3 ω _ z hz z' hz').1
  have hK1 : ∀ ω m, ∀ z ∈ G (θ ω) (k₀ + m), ‖fderiv ℝ (F (θ ω) (k₀ + m + 1)) z‖ ≤ K :=
    fun ω m z hz => by
      have := (h3 ω _ z hz z (Metric.mem_closedBall_self
        (mul_nonneg (Real.sqrt_nonneg _) hx0))).2 1 (by simp)
      rwa [norm_iteratedFDeriv_one] at this
  -- the process, its active events and the draws
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → GridSpace ι n Ωs → ι → ℝ,
      Zs = fun m ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := ⟨_, rfl⟩
  have hZm : ∀ m, Measurable[gridPast (k₀ + m)] (Zs m) := fun m => by
    rw [hZs]; exact (bgm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).1
  have hAm : ∀ m, MeasurableSet[gridPast (k₀ + m)]
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} :=
    fun m => (bgm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).2
  have hθm : ∀ m, Measurable[gridPast (k₀ + m)] θ := fun m =>
    hθ.mono (gridPast_mono (Nat.le_add_right k₀ m)) le_rfl
  have hactG : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → Zs m ω ∈ G (θ ω) (k₀ + m) :=
    fun m ω h => by rw [hZs]; exact h.2
  obtain ⟨A, hA⟩ : ∃ A : ℕ → GridSpace ι n Ωs → ι → ℝ, A = fun m ω y =>
      if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (Pi.single y 1)
      else 0 := ⟨_, rfl⟩
  obtain ⟨Lin, hLin⟩ : ∃ Lin : ℕ → GridSpace ι n Ωs → ℝ, Lin = fun m ω =>
      boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) *
        ∑ y, A m ω y * drawAt ω (k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → GridSpace ι n Ωs → ℝ, D = fun m ω =>
      F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) - F (θ ω) (k₀ + m + 1) (Zs m ω) := ⟨_, rfl⟩
  have hAmeas : ∀ m, Measurable[gridPast (k₀ + m)] (A m) := fun m => by
    choose Φ hΦm hΦ using fun y => bgm_fderiv_meas (fun t => F t (k₀ + m + 1)) (hFm _) y
    have e : A m = fun ω y => if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        Φ y (θ ω, Zs m ω) else 0 := by
      rw [hA]
      funext ω y
      by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hact, ite_true]
        refine (hΦ y (θ ω) (Zs m ω) ?_).symm
        exact (h3 ω _ _ (hactG m ω hact) _ (Metric.mem_closedBall_self
          (mul_nonneg (Real.sqrt_nonneg _) hx0))).1.differentiableAt (by norm_num)
      · simp only [hact, ite_false]
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    rw [e]
    exact Measurable.of_eval fun y => Measurable.ite (hAm m)
      ((hΦm y).comp ((hθm m).prodMk (hZm m))) measurable_const
  have hpast : ∀ m, gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + m + 1) :=
    fun m => gridPast_mono (Nat.le_succ _)
  have hLinmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (Lin m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m + 1)
    have hdr : Measurable fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m) := bgm_drawAt_meas _
    rw [hLin]
    exact (((bgm_boxInd_meas x).comp hdr).mul_const _).mul (Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((hAmeas m).mono (hpast m) le_rfl)).mul
        ((measurable_pi_apply y).comp hdr))
  have hDmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (D m) := fun m => by
    rw [hD]
    exact (bgm_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1)) (hZm (m + 1))).sub
      (bgm_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1))
        ((hZm m).mono (hpast m) le_rfl))
  -- one step of the process
  have hmove : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω + Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) :=
    fun m ω h1 h2 => by rw [hZs]; simp only [bgm_move g γ (G (θ ω)) x k₀ z₀ ω m h1 h2]
  have hstay : ∀ m ω, ¬(frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω :=
    fun m ω h => by rw [hZs]; simp only [bgm_stay g γ (G (θ ω)) x k₀ z₀ ω m h]
  -- the linear parts are at most `√v K x`
  have hLinle : ∀ m ω, |Lin m ω| ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x := fun m ω => by
    have h0 : 0 ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
    rw [hLin]
    simp only [boxInd]
    split_ifs with hb
    · by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hA, hact, ite_true]
        rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (bgm_clm_box _ hx0 hb).trans
          (mul_le_mul_of_nonneg_right (hK1 ω m _ (hactG m ω hact)) hx0)
      · simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
        exact h0
    · rw [zero_mul, zero_mul, abs_zero]
      exact h0
  -- the nonlinear part `X = D − Lin` is at most `K v x²/2`
  have hXle : ∀ m ω, |D m ω - Lin m ω| ≤ K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := fun m ω => by
    have h0 : 0 ≤ K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := by
      have := (hv (k₀ + m)).1
      positivity
    by_cases hab : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x
    · have hp := resp_step_pathwise g hγ.le (G (θ ω)) hx0 k₀ z₀ (F (θ ω)) (U (θ ω)) (hU (θ ω))
        (fun k => (hF3 (θ ω) k).of_le (by norm_num)) m (hball ω m)
        (fun z hz z' hz' => (h3 ω _ z hz z' hz').2 2 (by simp)) ω hab.1 hab.2
      have eL : Lin m ω = Real.sqrt (g.stepVarN γ (k₀ + m)) *
          fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) := by
        rw [hLin]
        simp only [hA, hab.1, ite_true, boxInd, hab.2, implies_true, ite_true, one_mul]
        rw [bgm_clm_apply (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω))]
      rw [hD, eL]
      simp only [hZs] at hp ⊢
      exact hp
    · rw [hD]
      simp only
      rw [hstay m ω hab, sub_self, zero_sub, abs_neg]
      have e : Lin m ω = 0 := by
        rw [hLin]
        by_cases hb : ∀ y, |drawAt ω (k₀ + m) y| ≤ x
        · have hact : ¬frozenActive g γ (G (θ ω)) x k₀ z₀ m ω := fun h => hab ⟨h, hb⟩
          simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
        · simp only [boxInd, hb, ite_false, zero_mul]
      rw [e, abs_zero]
      exact h0
  -- integrability
  have hXint : ∀ m, Integrable (fun ω => D m ω - Lin m ω) μ := fun m =>
    Integrable.of_bound ((((hDmeas m).sub (hLinmeas m)).mono (gridPast_le _)
      le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hXle m ω))
  have hLinint : ∀ m, Integrable (Lin m) μ := fun m =>
    Integrable.of_bound (((hLinmeas m).mono (gridPast_le _) le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hLinle m ω))
  have hDint : ∀ m, Integrable (D m) μ := fun m =>
    ((hXint m).add (hLinint m)).congr (ae_of_all _ fun ω => by simp)
  -- the clipped conditional mean of the nonlinear part
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun m => K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := ⟨_, rfl⟩
  have hb0 : ∀ m, 0 ≤ b m := fun m => by
    rw [hb]; have := (hv (k₀ + m)).1; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℕ → GridSpace ι n Ωs → ℝ, c = fun m ω =>
      max (-b m) (min (b m) (μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] ω)) := ⟨_, rfl⟩
  have hcmeas : ∀ m, Measurable[gridPast (k₀ + m)] (c m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    rw [hc]
    exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hcle : ∀ m ω, |c m ω| ≤ b m := fun m ω => by
    rw [hc, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hb0 m]) (min_le_left _ _)⟩
  have hcint : ∀ m, Integrable (c m) μ := fun m =>
    Integrable.of_bound (((hcmeas m).mono (gridPast_le _) le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hcle m ω))
  have hclip : ∀ m, c m =ᵐ[μ] μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] := fun m => by
    have h := ae_bdd_abs_condExp_of_ae_bdd_abs (m := gridPast (k₀ + m)) (μ := μ)
      (ae_of_all μ fun ω => (show |D m ω - Lin m ω| ≤ b m by rw [hb]; exact hXle m ω))
    filter_upwards [h] with ω hω
    rw [hc]
    have h1 := abs_le.1 hω
    simp only
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hAbd : ∀ m ω y, |A m ω y| ≤ K := fun m ω y => by
    rw [hA]
    simp only
    split_ifs with hact
    · exact (bgm_clm_coord _ y).trans (hK1 ω m _ (hactG m ω hact))
    · rw [abs_zero]; exact hK
  have hLin0 : ∀ m, μ[Lin m | gridPast (k₀ + m)] =ᵐ[μ] 0 := fun m => by
    have h := bgm_lin_condExp P (k₀ + m) x (Real.sqrt (g.stepVarN γ (k₀ + m))) K (A m)
      (hAmeas m) (hAbd m)
    rw [hLin]
    exact h
  have hXD : ∀ m, μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] =ᵐ[μ]
      μ[D m | gridPast (k₀ + m)] - μ[Lin m | gridPast (k₀ + m)] := fun m =>
    condExp_sub (hDint m) (hLinint m) _
  have hcond : ∀ m, ∀ᵐ ω ∂μ, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
      |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
        laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤ K * taylorErr d (g.stepVarN γ (k₀ + m)) x :=
    fun m => by
      have h := bgm_condMean P g hγ G hG hx hK k₀ θ hθ z₀ hz₀ F hFm U hU hF3 m
        (fun ω => hball ω m) (fun ω z hz z' hz' => (h3 ω _ z hz z' hz').2)
      have e : (fun ω' => F (θ ω') (k₀ + m + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (m + 1)).2 -
          F (θ ω') (k₀ + m + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' m).2) = D m := by
        rw [hD, hZs]
      rw [e] at h
      rw [hZs]
      exact h
  have hAE : ∀ᵐ ω ∂μ, ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
      (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
        |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
          laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
            K * taylorErr d (g.stepVarN γ (k₀ + m)) x) := by
    refine ae_all_iff.2 fun m => ?_
    filter_upwards [hclip m, hXD m, hLin0 m, hcond m] with ω h1 h2 h3 h4
    refine ⟨?_, h4⟩
    rw [h1, h2, Pi.sub_apply, h3, Pi.zero_apply, sub_zero]
  -- the Azuma martingale of the nonlinear parts
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace ι n Ωs → ℝ,
      Y = fun j ω => ∑ t ∈ Finset.range j, ((D t ω - Lin t ω) - c t ω) := ⟨_, rfl⟩
  have hYsucc : ∀ j ω, Y (j + 1) ω - Y j ω = (D j ω - Lin j ω) - c j ω := fun j ω => by
    rw [hY]; simp only [Finset.sum_range_succ, add_sub_cancel_left]
  have hYmeas : ∀ j, Measurable[gridPast (k₀ + j)] (Y j) := fun j => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j)
    rw [hY]
    refine Finset.measurable_sum _ fun t ht => ?_
    have htj : k₀ + t + 1 ≤ k₀ + j := by have := Finset.mem_range.1 ht; omega
    exact (((hDmeas t).sub (hLinmeas t)).mono (gridPast_mono htj) le_rfl).sub
      ((hcmeas t).mono (gridPast_mono (by omega)) le_rfl)
  obtain ⟨cA, hcA⟩ : ∃ cA : ℕ → ℝ,
      cA = fun t => K * g.stepVarN γ (k₀ + t) * x ^ 2 + (if t = 0 then η else 0) := ⟨_, rfl⟩
  have hinc : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ cA j := fun j ω => by
    rw [hYsucc]
    have h1 := hXle j ω
    have h2 := hcle j ω
    have h3 : |(D j ω - Lin j ω) - c j ω| ≤ K * g.stepVarN γ (k₀ + j) * x ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [hb] at h2
      linarith
    rw [hcA]
    simp only
    split_ifs <;> linarith
  have hmart : ∀ j, μ[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)] =ᵐ[μ] 0 := fun j => by
    have e : (fun ω => Y (j + 1) ω - Y j ω) = (fun ω => D j ω - Lin j ω) - c j :=
      funext fun ω => by rw [hYsucc]; rfl
    rw [e]
    refine (condExp_sub (hXint j) (hcint j) _).trans ?_
    rw [condExp_of_stronglyMeasurable (gridPast_le _) (hcmeas j).stronglyMeasurable (hcint j)]
    filter_upwards [hclip j] with ω h
    rw [Pi.sub_apply, h, sub_self, Pi.zero_apply]
  have hazuma := grid_azuma ι n Ωs P k₀ (n + 1) Y cA hYmeas
    (fun ω => by rw [hY]; simp) hinc hmart rA hrA
  -- the bracket of the nonlinear increments
  have hsumv : ∀ N : ℕ, ∑ t ∈ Finset.range N, g.stepVarN γ (k₀ + t) ≤ γ := fun N => by
    have := bgm_sum_stepVar g hγ.le (Nat.le_add_right k₀ N)
    rwa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
  have hSc : ∑ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
      2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2 := by
    have hterm : ∀ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
        2 * K ^ 2 * x ^ 4 * (γ * δ) * g.stepVarN γ (k₀ + t) + 2 * (if t = 0 then η ^ 2 else 0) :=
      fun t _ => by
        rw [hcA]
        simp only
        have hv1 := hv (k₀ + t)
        have hsq : g.stepVarN γ (k₀ + t) ^ 2 ≤ (γ * δ) * g.stepVarN γ (k₀ + t) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hv1.2 hv1.1
        have hK2 : 0 ≤ K ^ 2 * x ^ 4 := by positivity
        split_ifs
        · nlinarith [sq_nonneg (K * g.stepVarN γ (k₀ + t) * x ^ 2 - η),
            mul_le_mul_of_nonneg_left hsq hK2]
        · nlinarith [mul_le_mul_of_nonneg_left hsq hK2]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.zero_lt_succ, ite_true]
    have := mul_le_mul_of_nonneg_left (hsumv (n + 1))
      (show 0 ≤ 2 * K ^ 2 * x ^ 4 * (γ * δ) by positivity)
    nlinarith
  refine ⟨Y, c, fun ω => by rw [hY]; simp, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal (hazuma.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    rw [neg_div, neg_div, neg_le_neg_iff]
    have hScpos : 0 < ∑ t ∈ Finset.range (n + 1), cA t ^ 2 := by
      have h0 : cA 0 ^ 2 ≤ ∑ t ∈ Finset.range (n + 1), cA t ^ 2 :=
        Finset.single_le_sum (f := fun t => cA t ^ 2) (fun t _ => sq_nonneg _)
          (Finset.mem_range.2 (Nat.zero_lt_succ n))
      have h1 : 0 < cA 0 := by
        rw [hcA]; simp only [ite_true]
        have : 0 ≤ K * g.stepVarN γ (k₀ + 0) * x ^ 2 := by
          have := (hv (k₀ + 0)).1; positivity
        linarith
      nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  · filter_upwards [hAE] with ω hω
    intro m hact hbox
    obtain ⟨hc1, hc2⟩ := hω m
    have eL : Lin m ω = Real.sqrt (g.stepVarN γ (k₀ + m)) *
        fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) := by
      rw [hLin]
      simp only [hA, hact, ite_true, boxInd, hbox, implies_true, ite_true, one_mul]
      rw [bgm_clm_apply (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω))]
    have hYs := hYsucc m ω
    have hZ : ∀ j, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2 = Zs j ω := fun j => by rw [hZs]
    simp only [hZ]
    refine ⟨?_, ?_⟩
    · have eD : D m ω = F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) - F (θ ω) (k₀ + m + 1) (Zs m ω) := by
        rw [hD]
      rw [← eD, ← eL]
      linarith
    · rw [hc1]
      exact hc2 hact

end Scalar



/-! ### Tools for the matrix martingale -/

/-- The `C³` bounds pass to `L ∘ f` for a real functional `L` of norm at most `1`. -/
private theorem bgm_comp3 {f : (Site l → ℝ) → ℂ} {Z : Site l → ℝ} {K : ℝ} (L : ℂ →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1)
    (hf : ContDiffAt ℝ 3 f Z ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i f Z‖ ≤ K) :
    ContDiffAt ℝ 3 (L ∘ f) Z ∧ ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (L ∘ f) Z‖ ≤ K := by
  refine ⟨L.contDiff.contDiffAt.comp Z hf.1, fun i hi => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by
    have := (Finset.mem_Icc.1 hi).2
    exact_mod_cast this
  refine (L.norm_iteratedFDeriv_comp_left hf.1 hi3).trans ?_
  have h := hf.2 i hi
  have := norm_nonneg (iteratedFDeriv ℝ i f Z)
  nlinarith [norm_nonneg L]

/-- The derivative of `L ∘ f`. -/
private theorem bgm_fderiv_comp {f : (Site l → ℝ) → ℂ} {Z : Site l → ℝ} (L : ℂ →L[ℝ] ℝ)
    (hf : DifferentiableAt ℝ f Z) (h : Site l → ℝ) :
    fderiv ℝ (L ∘ f) Z h = L (fderiv ℝ f Z h) := by
  rw [fderiv_comp Z L.differentiableAt hf, ContinuousLinearMap.fderiv]
  rfl

/-- A complex-valued linear functional on `Site l → ℝ` in coordinates. -/
private theorem bgm_clmC (L : (Site l → ℝ) →L[ℝ] ℂ) (ξ : Site l → ℝ) :
    L ξ = ∑ y, ((ξ y : ℝ) : ℂ) * L (Pi.single y 1) := by
  classical
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : Site l → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Complex.real_smul]

/-- The gap level from unit vectors. -/
private theorem bgm_gap_unit {A : Matrix (Site l) (Site l) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 → Real.sqrt (∑ p, ‖(A *ᵥ w) p‖ ^ 2) < r) :
    AnalyticGap A r := by
  rw [bgm_gap_iff hr]
  intro v
  have hs0 : 0 ≤ ∑ p, ‖v p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hs0 with hc | hc
  · have hv : v = 0 := by
      ext p
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hc.symm p
        (Finset.mem_univ p)
      simpa using this
    simp [hv]
  · set c := Real.sqrt (∑ p, ‖v p‖ ^ 2) with hcdef
    have hcp : 0 < c := Real.sqrt_pos.2 hc
    have hn : ∀ (a : ℝ) (u : Site l → ℂ), ∑ p, ‖(((a : ℝ) : ℂ) • u) p‖ ^ 2 =
        a ^ 2 * ∑ p, ‖u p‖ ^ 2 := fun a u => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
    have hw := h ((((1 / c) : ℝ) : ℂ) • v) (by
      rw [hn, div_pow, one_pow, hcdef, Real.sq_sqrt hs0, one_div_mul_cancel hc.ne'])
    rw [mulVec_smul, hn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hw
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hcp] at hw
    exact hw.le

/-- The window sum `∑_{j ∈ [k₀, u)} e^{2(s_{j+1} − s_{k₀} − t)}(s_{j+1} − s_j) ≤ e²` for steps
at most `1/2` and `s_u ≤ s_{k₀} + t + 1`. -/
private theorem bgm_window (g : GridNodes n) {k₀ u : ℕ} (hku : k₀ ≤ u) {t : ℝ}
    (hu : gridTime g u ≤ gridTime g k₀ + t + 1)
    (hΔ : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j ∧ gridTime g (j + 1) - gridTime g j ≤ 1 / 2) :
    ∑ j ∈ Finset.Ico k₀ u, Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
      (gridTime g (j + 1) - gridTime g j) ≤ Real.exp 2 := by
  have hterm : ∀ j, Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
      (gridTime g (j + 1) - gridTime g j) ≤
        Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) -
          Real.exp (2 * (gridTime g j - gridTime g k₀ - t)) := fun j => by
    obtain ⟨h0, h1⟩ := hΔ j
    set Δ := gridTime g (j + 1) - gridTime g j
    have e : Real.exp (2 * (gridTime g j - gridTime g k₀ - t)) =
        Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) * Real.exp (-(2 * Δ)) := by
      rw [← Real.exp_add]; congr 1; simp only [Δ]; ring
    rw [e]
    have h2 : Δ ≤ 1 - Real.exp (-(2 * Δ)) := by
      have h3 := Real.add_one_le_exp (2 * Δ)
      have h4 : Real.exp (-(2 * Δ)) * Real.exp (2 * Δ) = 1 := by
        rw [← Real.exp_add]; simp
      have h5 := Real.exp_pos (-(2 * Δ))
      nlinarith
    have := Real.exp_pos (2 * (gridTime g (j + 1) - gridTime g k₀ - t))
    nlinarith
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_Ico_sub (fun j => Real.exp (2 * (gridTime g j - gridTime g k₀ - t))) hku]
  have h1 : Real.exp (2 * (gridTime g u - gridTime g k₀ - t)) ≤ Real.exp 2 :=
    Real.exp_le_exp.2 (by linarith)
  have h2 := Real.exp_pos (2 * (gridTime g k₀ - gridTime g k₀ - t))
  linarith

/-- The bracket of a family `B` within `ε` entrywise of a family `B₁` with bracket `β₁`. -/
private theorem bgm_bracket_shift (B B1 : Site l → Matrix (Site l) (Site l) ℂ) {β1 ε : ℝ}
    (hε : ∀ y a b, ‖B y a b - B1 y a b‖ ≤ ε)
    (h1 : ∀ w : Site l → ℂ, ∑ y, ∑ p, ‖(B1 y *ᵥ w) p‖ ^ 2 ≤ β1 * ∑ p, ‖w p‖ ^ 2)
    (w : Site l → ℂ) :
    ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤
      (2 * β1 + 2 * (Fintype.card (Site l) : ℝ) ^ 3 * ε ^ 2) * ∑ p, ‖w p‖ ^ 2 := by
  set V : ℝ := (Fintype.card (Site l) : ℝ)
  have hd : ∀ y, ∑ p, ‖((B y - B1 y) *ᵥ w) p‖ ^ 2 ≤ (V * ε) ^ 2 * ∑ p, ‖w p‖ ^ 2 := fun y =>
    bgm_gap_entry (A := B y - B1 y) (fun a b => by rw [Matrix.sub_apply]; exact hε y a b) w
  have hp : ∀ y p, ‖(B y *ᵥ w) p‖ ^ 2 ≤
      2 * ‖(B1 y *ᵥ w) p‖ ^ 2 + 2 * ‖((B y - B1 y) *ᵥ w) p‖ ^ 2 := fun y p => by
    have e : (B y *ᵥ w) p = (B1 y *ᵥ w) p + ((B y - B1 y) *ᵥ w) p := by
      rw [sub_mulVec, Pi.sub_apply]; ring
    rw [e]
    have := norm_add_le ((B1 y *ᵥ w) p) (((B y - B1 y) *ᵥ w) p)
    nlinarith [norm_nonneg ((B1 y *ᵥ w) p + ((B y - B1 y) *ᵥ w) p),
      sq_nonneg (‖(B1 y *ᵥ w) p‖ - ‖((B y - B1 y) *ᵥ w) p‖), norm_nonneg ((B1 y *ᵥ w) p),
      norm_nonneg (((B y - B1 y) *ᵥ w) p)]
  calc ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2
      ≤ ∑ y, ∑ p, (2 * ‖(B1 y *ᵥ w) p‖ ^ 2 + 2 * ‖((B y - B1 y) *ᵥ w) p‖ ^ 2) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun p _ => hp y p
    _ = 2 * (∑ y, ∑ p, ‖(B1 y *ᵥ w) p‖ ^ 2) + 2 * ∑ y, ∑ p, ‖((B y - B1 y) *ᵥ w) p‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (β1 * ∑ p, ‖w p‖ ^ 2) + 2 * ∑ _y : Site l, (V * ε) ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
        gcongr with y
        · exact h1 w
        · exact hd y
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring


/-- The coordinates of the gradient move by at most `Kρ` on a ball of radius `ρ` where the
second derivative is at most `K`. -/
private theorem bgm_grad_diff {f : (Site l → ℝ) → ℂ} {Z Z' : Site l → ℝ} {ρ K : ℝ}
    (h3 : ∀ Z'' ∈ Metric.closedBall Z ρ, ContDiffAt ℝ 3 f Z'' ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i f Z''‖ ≤ K)
    (hZ' : ‖Z' - Z‖ ≤ ρ) (y : Site l) :
    ‖fderiv ℝ f Z (Pi.single y 1) - fderiv ℝ f Z' (Pi.single y 1)‖ ≤ K * ρ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hZ'
  have hmem0 : Z ∈ Metric.closedBall Z ρ := Metric.mem_closedBall_self hρ
  have hmem1 : Z' ∈ Metric.closedBall Z ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hZ'
  have hK : 0 ≤ K := (norm_nonneg _).trans ((h3 Z hmem0).2 1 (by simp))
  have hmv := (convex_closedBall Z ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := fderiv ℝ f) (C := K)
    (fun z hz => ((h3 z hz).1.fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num))
    (fun z hz => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (h3 z hz).2 2 (by simp)) hmem0 hmem1
  have e : fderiv ℝ f Z (Pi.single y 1) - fderiv ℝ f Z' (Pi.single y 1) =
      (fderiv ℝ f Z - fderiv ℝ f Z') (Pi.single y 1) := rfl
  rw [e]
  refine ((fderiv ℝ f Z - fderiv ℝ f Z').le_opNorm _).trans ?_
  rw [norm_sub_rev]
  have h1 : ‖(Pi.single y 1 : Site l → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    by_cases h : z = y
    · subst h; simp
    · simp [h]
  calc ‖fderiv ℝ f Z' - fderiv ℝ f Z‖ * ‖(Pi.single y 1 : Site l → ℝ)‖
      ≤ (K * ‖Z' - Z‖) * 1 := mul_le_mul hmv h1 (norm_nonneg _) (by positivity)
    _ ≤ K * ρ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hZ' hK

section Core

variable {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
/-- The core of (5.35) on the grid, with the guard and the observable depending on the history
through a parameter `θ` measurable for the past at the start node: an operator-valued observable
`F_k(θ, Z)` with `C³` entries, whose drift is `e^{−Δs}`-mean-reverting towards a matrix `W` of gap
level `X` up to `E_d Δs²`, and whose gradient has bracket `B_g/β` for `F` and `F*` on the guard,
stays at gap level `e^{−(s_j − s_{k₀})}q₀ + (1 − e^{−(s_j − s_{k₀})})X + r` plus the last-step,
second-order and Taylor terms, at every reached node, outside the dilation tails of the unit time
windows and the Azuma tails of the `2|Λ|²` real coordinates. -/
theorem bgm_core {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (Site l → ℝ))
    (hG : ∀ k, MeasurableSet {p : Θ × (Site l → ℝ) | p.2 ∈ G p.1 k}) {x : ℝ} (hx : 1 ≤ x)
    {k₀ : ℕ} (hk₀ : k₀ ≤ n) (θ : GridSpace (Site l) n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ) (hz₀ : Measurable[gridPast k₀] z₀)
    (F : Θ → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (hFm : ∀ k a b, Measurable fun p : Θ × (Site l → ℝ) => F p.1 k p.2 a b)
    {K δ Ed Bg r rA σ η T q₀ X : ℝ}
    (hK : 0 ≤ K) (hδ : g.mesh ≤ δ) (hδ1 : δ ≤ 1 / 2) (hBg : 0 ≤ Bg) (hr : 0 < r) (hrA : 0 < rA)
    (hσ : 0 < σ) (hη : 0 < η) (hq₀ : 0 ≤ q₀) (hX : 0 ≤ X) (hEd : 0 ≤ Ed)
    (hσ2 : 6 * Real.exp 2 * Bg +
      2 * Real.exp 2 * (Fintype.card (Site l) : ℝ) ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ σ ^ 2)
    (hT : gridTime g n - gridTime g k₀ ≤ T)
    (h0 : ∀ ω, AnalyticGap (F (θ ω) k₀ (z₀ ω)) q₀)
    (h3 : ∀ ω k a b, ∀ Z ∈ G (θ ω) k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z'‖ ≤ K)
    (hdrift : ∀ ω k, ∀ Z ∈ G (θ ω) k, ∃ W, AnalyticGap W X ∧ ∀ a b,
      ‖F (θ ω) (k + 1) Z a b - F (θ ω) k Z a b +
          (((g.stepVarN γ k / 2 *
              laplacianAt (fun Z'' => (F (θ ω) (k + 1) Z'' a b).re) Z : ℝ) : ℂ) +
            ((g.stepVarN γ k / 2 *
              laplacianAt (fun Z'' => (F (θ ω) (k + 1) Z'' a b).im) Z : ℝ) : ℂ) * Complex.I) -
          ((1 - Real.exp (-(gridTime g (k + 1) - gridTime g k)) : ℝ) : ℂ) *
            (W a b - F (θ ω) k Z a b)‖ ≤
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2)
    (hgrad : ∀ ω k, ∀ Z ∈ G (θ ω) (k + 1), ∀ w : Site l → ℂ,
      ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z
          (Pi.single y 1)) *ᵥ w) p‖ ^ 2 ≤ Bg / remVar γ (gridTime g (k + 1)) * ∑ p, ‖w p‖ ^ 2 ∧
      ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => F (θ ω) (k + 1) Z'' a b) Z
          (Pi.single y 1))ᴴ *ᵥ w) p‖ ^ 2 ≤ Bg / remVar γ (gridTime g (k + 1)) * ∑ p, ‖w p‖ ^ 2) :
    gridMeasure P {ω | ∃ j : ℕ, k₀ + j ≤ n ∧ (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).1 = true ∧
      ¬ AnalyticGap (F (θ ω) (k₀ + j) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2)
        (Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
          (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) * X + r +
          (Fintype.card (Site l) : ℝ) * (Real.sqrt (γ * δ) * K * x) +
          (Fintype.card (Site l) : ℝ) * (2 * (2 * rA)) +
          (Fintype.card (Site l) : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
            (2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
              Ed * (gridTime g (k + 1) - gridTime g k) ^ 2))} ≤
      ENNReal.ofReal (((⌊T⌋₊ + 1 : ℕ) : ℝ) * (2 * (Fintype.card (Site l) : ℝ) *
        Real.exp (-r ^ 2 / (2 * σ ^ 2)))) +
      ENNReal.ofReal (2 * (Fintype.card (Site l) : ℝ) ^ 2 * (2 * Real.exp (-rA ^ 2 /
        (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))))) := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμdef
  set V : ℝ := (Fintype.card (Site l) : ℝ) with hVdef
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hx0 : 0 ≤ x := by linarith
  have hδ0 : 0 ≤ δ := (bgm_step_le_mesh g n).trans hδ |>.trans' (by
    rw [sub_nonneg]; exact bgm_time_mono g (Nat.le_succ n))
  have hv : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * δ := fun k => by
    obtain ⟨h1, h2⟩ := bgm_stepVar_le g hγ.le k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ((bgm_step_le_mesh g k).trans hδ) hγ.le)⟩
  have hΔ : ∀ k, 0 ≤ gridTime g (k + 1) - gridTime g k ∧
      gridTime g (k + 1) - gridTime g k ≤ δ := fun k =>
    ⟨sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k)), (bgm_step_le_mesh g k).trans hδ⟩
  -- the process
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ,
      Zs = fun m ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := ⟨_, rfl⟩
  have hZm : ∀ m, Measurable[gridPast (k₀ + m)] (Zs m) := fun m => by
    rw [hZs]; exact (bgm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).1
  have hAm : ∀ m, MeasurableSet[gridPast (k₀ + m)]
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} :=
    fun m => (bgm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).2
  have hθm : ∀ m, Measurable[gridPast (k₀ + m)] θ := fun m =>
    hθ.mono (gridPast_mono (Nat.le_add_right k₀ m)) le_rfl
  have hactG : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → Zs m ω ∈ G (θ ω) (k₀ + m) :=
    fun m ω h => by rw [hZs]; exact h.2
  have hmove : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω + Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) :=
    fun m ω h1 h2 => by rw [hZs]; simp only [bgm_move g γ (G (θ ω)) x k₀ z₀ ω m h1 h2]
  -- the real coordinates and their second-order parts
  set Lc : Bool → ℂ →L[ℝ] ℝ := fun t => if t then Complex.reCLM else Complex.imCLM with hLc
  have hLc1 : ∀ t, ‖Lc t‖ ≤ 1 := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    cases t
    · simpa [hLc] using Complex.abs_im_le_norm z
    · simpa [hLc] using Complex.abs_re_le_norm z
  set Fr : Site l × Site l × Bool → Θ → ℕ → (Site l → ℝ) → ℝ :=
    fun e t k => Lc e.2.2 ∘ fun Z => F t k Z e.1 e.2.1 with hFr
  have hFrm : ∀ e k, Measurable fun p : Θ × (Site l → ℝ) => Fr e p.1 k p.2 := fun e k =>
    (Lc e.2.2).continuous.measurable.comp (hFm k e.1 e.2.1)
  have h3r : ∀ e ω k, ∀ Z ∈ G (θ ω) k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (Fr e (θ ω) (k + 1)) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (Fr e (θ ω) (k + 1)) Z'‖ ≤ K :=
    fun e ω k Z hZ Z' hZ' => bgm_comp3 (Lc e.2.2) (hLc1 _) (h3 ω k e.1 e.2.1 Z hZ Z' hZ')
  choose Y c hY0 hYbad hYae using fun e => bgm_scalar P g hγ G hG hx k₀ θ hθ z₀ hz₀ (Fr e)
    (hFrm e) hK hδ hrA hη (h3r e)
  -- the gradient matrices, their truncation, and the linear parts
  obtain ⟨DF, hDF⟩ : ∃ DF : ℕ → GridSpace (Site l) n Ωs → Site l → Matrix (Site l) (Site l) ℂ,
      DF = fun m ω y => if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        of fun a b => fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (Pi.single y 1)
      else 0 := ⟨_, rfl⟩
  obtain ⟨bm, hbm⟩ : ∃ bm : ℕ → ℝ, bm = fun m =>
      2 * (Bg / remVar γ (gridTime g (k₀ + m + 1))) +
        2 * V ^ 3 * (K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cnd, hCnd⟩ : ∃ Cnd : ℕ → GridSpace (Site l) n Ωs → Prop, Cnd = fun m ω =>
      ∀ w : Site l → ℂ, ∑ y, ∑ p, ‖(DF m ω y *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2 ∧
        ∑ y, ∑ p, ‖((DF m ω y)ᴴ *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨DF', hDF'⟩ : ∃ DF' : ℕ → GridSpace (Site l) n Ωs → Site l → Matrix (Site l) (Site l) ℂ,
      DF' = fun m ω y => if Cnd m ω then DF m ω y else 0 := ⟨_, rfl⟩
  obtain ⟨Lin, hLin⟩ : ∃ Lin : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      Lin = fun m ω => ((boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) : ℝ) :
        ℂ) • ∑ y, ((drawAt ω (k₀ + m) y : ℝ) : ℂ) • DF m ω y := ⟨_, rfl⟩
  obtain ⟨Lin', hLin'⟩ : ∃ Lin' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      Lin' = fun m ω => ((boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) : ℝ) :
        ℂ) • ∑ y, ((drawAt ω (k₀ + m) y : ℝ) : ℂ) • DF' m ω y := ⟨_, rfl⟩
  have hDFm : ∀ m y, Measurable[gridPast (k₀ + m)] fun ω => DF m ω y := fun m y => by
    have hent : ∀ a b, ∃ Φ : Θ × (Site l → ℝ) → ℂ, Measurable Φ ∧ ∀ t Z,
        DifferentiableAt ℝ (fun Z'' => F t (k₀ + m + 1) Z'' a b) Z →
        Φ (t, Z) = fderiv ℝ (fun Z'' => F t (k₀ + m + 1) Z'' a b) Z (Pi.single y 1) :=
      fun a b => bgm_fderiv_measC (fun t Z'' => F t (k₀ + m + 1) Z'' a b) (hFm _ a b) y
    choose Φ hΦm hΦ using hent
    have e : (fun ω => DF m ω y) = fun ω => if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        of (fun a b => Φ a b (θ ω, Zs m ω)) else 0 := by
      funext ω
      rw [hDF]
      by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hact, ite_true]
        ext a b
        rw [of_apply, of_apply]
        refine (hΦ a b (θ ω) (Zs m ω) ?_).symm
        exact (h3 ω _ a b _ (hactG m ω hact) _ (Metric.mem_closedBall_self
          (mul_nonneg (Real.sqrt_nonneg _) hx0))).1.differentiableAt (by norm_num)
      · simp only [hact, ite_false]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    rw [e]
    refine Measurable.ite (hAm m) (Matrix.measurable_iff.2 fun a b => ?_) measurable_const
    simp only [of_apply]
    exact (hΦm a b).comp ((hθm m).prodMk (hZm m))
  have hmv : ∀ m y (w : Site l → ℂ) (p : Site l),
      Measurable[gridPast (k₀ + m)] (fun ω => (DF m ω y *ᵥ w) p) ∧
      Measurable[gridPast (k₀ + m)] (fun ω => ((DF m ω y)ᴴ *ᵥ w) p) := fun m y w p => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    have h := hDFm m y
    simp only [mulVec, dotProduct, conjTranspose_apply]
    exact ⟨Finset.measurable_sum _ fun q _ => h.eval_matrix.mul_const _,
      Finset.measurable_sum _ fun q _ =>
        (Complex.continuous_conj.measurable.comp h.eval_matrix).mul_const _⟩
  have hCndm : ∀ m, MeasurableSet[gridPast (k₀ + m)] {ω | Cnd m ω} := fun m => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    have e : {ω | Cnd m ω} =
        {ω | ∀ w : Site l → ℂ, ∑ y, ∑ p, ‖(DF m ω y *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2} ∩
        {ω | ∀ w : Site l → ℂ, ∑ y, ∑ p, ‖((DF m ω y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          bm m * ∑ p, ‖w p‖ ^ 2} := by
      ext ω
      simp only [hCnd, Set.mem_ofPred_eq, Set.mem_inter_iff, forall_and]
    rw [e]
    have hg : ∀ w : Site l → ℂ, Measurable fun _ : GridSpace (Site l) n Ωs =>
        bm m * ∑ p, ‖w p‖ ^ 2 := fun w => measurable_const
    have hgc : ∀ _ω : GridSpace (Site l) n Ωs, Continuous fun w : Site l → ℂ =>
        bm m * ∑ p, ‖w p‖ ^ 2 := fun _ => by fun_prop
    refine MeasurableSet.inter (bgm_forall_measurable _ _ (fun w => ?_) hg (fun ω => ?_) hgc)
      (bgm_forall_measurable _ _ (fun w => ?_) hg (fun ω => ?_) hgc)
    · exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun p _ =>
        ((hmv m y w p).1.norm).pow_const 2
    · exact continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (Continuous.matrix_mulVec continuous_const
          continuous_id)).norm.pow 2
    · exact Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun p _ =>
        ((hmv m y w p).2.norm).pow_const 2
    · exact continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (Continuous.matrix_mulVec continuous_const
          continuous_id)).norm.pow 2
  have hDF'm : ∀ m y, Measurable[gridPast (k₀ + m)] fun ω => DF' m ω y := fun m y => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + m)
    rw [hDF']
    exact Measurable.ite (hCndm m) (hDFm m y) measurable_const
  -- the unit time windows
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ,
      u = fun t : ℕ => Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + (t : ℝ)) n :=
    ⟨_, rfl⟩
  have hP0 : ∀ t : ℕ, gridTime g k₀ ≤ gridTime g k₀ + t := fun t => by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hku : ∀ t, k₀ ≤ u t := fun t => by rw [hu]; exact Nat.le_findGreatest hk₀ (hP0 t)
  have hun : ∀ t, u t ≤ n := fun t => by rw [hu]; exact Nat.findGreatest_le n
  have huT : ∀ t : ℕ, gridTime g (u t) ≤ gridTime g k₀ + t := fun t => by
    rw [hu]
    exact Nat.findGreatest_spec (P := fun k => gridTime g k ≤ gridTime g k₀ + (t : ℝ)) hk₀
      (hP0 t)
  obtain ⟨Bt, hBt⟩ : ∃ Bt : ℕ → ℕ → Site l → GridSpace (Site l) n Ωs →
      Matrix (Site l) (Site l) ℂ, Bt = fun t j y ω => if k₀ ≤ j ∧ j < u (t + 1) then
        ((Real.exp (gridTime g (j + 1) - gridTime g k₀ - t) : ℝ) : ℂ) • DF' (j - k₀) ω y
      else 0 := ⟨_, rfl⟩
  have hBtm : ∀ t j y, Measurable[gridPast j] (Bt t j y) := fun t j y => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    rw [hBt]
    by_cases h : k₀ ≤ j ∧ j < u (t + 1)
    · simp only [h, and_self, ite_true]
      have hm := hDF'm (j - k₀) y
      rw [Nat.add_sub_cancel' h.1] at hm
      refine Matrix.measurable_iff.2 fun a b => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact measurable_const.mul hm.eval_matrix
    · simp only [h, ite_false]
      exact measurable_const
  -- the brackets of the windows
  have hβp : ∀ j, 0 < remVar γ (gridTime g j) := fun j => mul_pos hγ (Real.exp_pos _)
  have hΔ12 : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j ∧
      gridTime g (j + 1) - gridTime g j ≤ 1 / 2 := fun j => ⟨(hΔ j).1, (hΔ j).2.trans hδ1⟩
  have hDF'b : ∀ m ω (w : Site l → ℂ),
      ∑ y, ∑ p, ‖(DF' m ω y *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2 ∧
      ∑ y, ∑ p, ‖((DF' m ω y)ᴴ *ᵥ w) p‖ ^ 2 ≤ bm m * ∑ p, ‖w p‖ ^ 2 := fun m ω w => by
    have hb0 : 0 ≤ bm m := by
      rw [hbm]; have := hβp (k₀ + m + 1); positivity
    by_cases hc : Cnd m ω
    · simp only [hDF', hc, ite_true]
      rw [hCnd] at hc
      exact hc w
    · simp only [hDF', hc, ite_false, conjTranspose_zero, zero_mulVec, Pi.zero_apply, norm_zero]
      norm_num
      exact mul_nonneg hb0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hwin : ∀ t : ℕ, ∑ j ∈ Finset.Ico k₀ (u (t + 1)), g.stepVarN γ j *
      ((Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 * bm (j - k₀)) ≤ σ ^ 2 := fun t => by
    have hterm : ∀ j ∈ Finset.Ico k₀ (u (t + 1)), g.stepVarN γ j *
        ((Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 * bm (j - k₀)) ≤
          6 * Bg * (Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
            (gridTime g (j + 1) - gridTime g j)) +
          2 * Real.exp 2 * V ^ 3 * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j := fun j hj => by
      have hj' := Finset.mem_Ico.1 hj
      have hkj : k₀ + (j - k₀) = j := Nat.add_sub_cancel' hj'.1
      have e2 : (Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 =
          Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) := by
        rw [← Real.exp_natCast_mul]; norm_num
      have hc2 : Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) ≤ Real.exp 2 := by
        refine Real.exp_le_exp.2 ?_
        have h1 : gridTime g (j + 1) ≤ gridTime g (u (t + 1)) := bgm_time_mono g hj'.2
        have h2 := huT (t + 1)
        push_cast at h2
        linarith
      rw [e2, hbm]
      simp only [hkj]
      have hvj := hv j
      have hβj := hβp (j + 1)
      have hdiv := bgm_stepVar_div g hγ j (hΔ12 j).2
      have hce := Real.exp_pos (2 * (gridTime g (j + 1) - gridTime g k₀ - t))
      have hsq : (K * (Real.sqrt (g.stepVarN γ j) * x)) ^ 2 = K ^ 2 * x ^ 2 * g.stepVarN γ j := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hvj.1]; ring
      rw [hsq]
      have h1 : g.stepVarN γ j * (2 * (Bg / remVar γ (gridTime g (j + 1)))) ≤
          6 * Bg * (gridTime g (j + 1) - gridTime g j) := by
        calc g.stepVarN γ j * (2 * (Bg / remVar γ (gridTime g (j + 1))))
            = 2 * Bg * (g.stepVarN γ j / remVar γ (gridTime g (j + 1))) := by ring
          _ ≤ 2 * Bg * (3 * (gridTime g (j + 1) - gridTime g j)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = _ := by ring
      have h2 : g.stepVarN γ j * (2 * V ^ 3 * (K ^ 2 * x ^ 2 * g.stepVarN γ j)) ≤
          2 * V ^ 3 * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j := by
        have : 0 ≤ 2 * V ^ 3 * K ^ 2 * x ^ 2 * g.stepVarN γ j := by
          have := hvj.1; positivity
        nlinarith [mul_le_mul_of_nonneg_left hvj.2 this]
      have h3 : 0 ≤ 2 * V ^ 3 * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j := by
        have := hvj.1; have := mul_nonneg hγ.le hδ0; positivity
      calc g.stepVarN γ j * (Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
            (2 * (Bg / remVar γ (gridTime g (j + 1))) +
              2 * V ^ 3 * (K ^ 2 * x ^ 2 * g.stepVarN γ j)))
          = Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
              (g.stepVarN γ j * (2 * (Bg / remVar γ (gridTime g (j + 1))))) +
            Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
              (g.stepVarN γ j * (2 * V ^ 3 * (K ^ 2 * x ^ 2 * g.stepVarN γ j))) := by ring
        _ ≤ Real.exp (2 * (gridTime g (j + 1) - gridTime g k₀ - t)) *
              (6 * Bg * (gridTime g (j + 1) - gridTime g j)) +
            Real.exp 2 * (2 * V ^ 3 * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hce.le)
            ((mul_le_mul_of_nonneg_left h2 hce.le).trans (mul_le_mul_of_nonneg_right hc2 h3))
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hw := bgm_window g (hku (t + 1)) (t := (t : ℝ)) (by
      have h2 := huT (t + 1); push_cast at h2; linarith) hΔ12
    have hs := bgm_sum_stepVar g hγ.le (hku (t + 1))
    have h4 : 0 ≤ 2 * Real.exp 2 * V ^ 3 * K ^ 2 * x ^ 2 * (γ * δ) := by
      have := mul_nonneg hγ.le hδ0; positivity
    nlinarith [mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ 6 * Bg),
      mul_le_mul_of_nonneg_left hs h4]
  have hbr : ∀ t : ℕ, ∀ ω (w : Site l → ℂ),
      (∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p, ‖(Bt t j y ω *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2) ∧
      (∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p, ‖((Bt t j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2) := fun t ω w => by
    have hsm : ∀ (c : ℝ) (M : Matrix (Site l) (Site l) ℂ),
        ∑ p, ‖((((c : ℝ) : ℂ) • M) *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(M *ᵥ w) p‖ ^ 2 ∧
        ∑ p, ‖((((c : ℝ) : ℂ) • M)ᴴ *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(Mᴴ *ᵥ w) p‖ ^ 2 :=
      fun c M => by
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        constructor <;>
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]
    have hfilter : (Finset.range n).filter (fun j => k₀ ≤ j ∧ j < u (t + 1)) =
        Finset.Ico k₀ (u (t + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have := hun (t + 1)
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have key : ∀ (f : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℂ),
        (∀ j, ∑ y, ∑ p, ‖(f (Bt t j y ω) *ᵥ w) p‖ ^ 2 ≤
          (if k₀ ≤ j ∧ j < u (t + 1) then (Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 *
            bm (j - k₀) else 0) * ∑ p, ‖w p‖ ^ 2) →
        ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p, ‖(f (Bt t j y ω) *ᵥ w) p‖ ^ 2 ≤
          σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := fun f hf => by
      calc ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p, ‖(f (Bt t j y ω) *ᵥ w) p‖ ^ 2
          ≤ ∑ j ∈ Finset.range n, g.stepVarN γ j * ((if k₀ ≤ j ∧ j < u (t + 1) then
              (Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 * bm (j - k₀) else 0) *
                ∑ p, ‖w p‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (hv j).1
        _ = (∑ j ∈ Finset.Ico k₀ (u (t + 1)), g.stepVarN γ j *
              ((Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 * bm (j - k₀))) *
              ∑ p, ‖w p‖ ^ 2 := by
            rw [Finset.sum_mul, ← hfilter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        _ ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := mul_le_mul_of_nonneg_right (hwin t) hW0
    have hj : ∀ j, (∑ y, ∑ p, ‖(Bt t j y ω *ᵥ w) p‖ ^ 2 ≤
        (if k₀ ≤ j ∧ j < u (t + 1) then (Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 *
          bm (j - k₀) else 0) * ∑ p, ‖w p‖ ^ 2) ∧
        (∑ y, ∑ p, ‖((Bt t j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        (if k₀ ≤ j ∧ j < u (t + 1) then (Real.exp (gridTime g (j + 1) - gridTime g k₀ - t)) ^ 2 *
          bm (j - k₀) else 0) * ∑ p, ‖w p‖ ^ 2) := fun j => by
      rw [hBt]
      by_cases h : k₀ ≤ j ∧ j < u (t + 1)
      · simp only [h, and_self, ite_true]
        simp only [(hsm _ _).1, (hsm _ _).2, ← Finset.mul_sum]
        obtain ⟨h1, h2⟩ := hDF'b (j - k₀) ω w
        have hc := sq_nonneg (Real.exp (gridTime g (j + 1) - gridTime g k₀ - t))
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc]
      · simp only [h, ite_false, conjTranspose_zero, zero_mulVec, Pi.zero_apply, norm_zero]
        norm_num
    exact ⟨key (fun M => M) fun j => (hj j).1, key (fun M => Mᴴ) fun j => (hj j).2⟩
  have hdil : ∀ t : ℕ, μ {ω | ∃ k ≤ n, ∃ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 ∧
      r ≤ Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • Bt t j y ω) *ᵥ w) p‖ ^ 2)} ≤
      ENNReal.ofReal (2 * V * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := fun t => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (grid_dilation (Site l) n Ωs P g γ x σ r (Site l) (Bt t) hγ hσ
      hr.le (hBtm t) (fun ω w => (hbr t ω w).1) (fun ω w => (hbr t ω w).2))
  -- the bad events
  set B1 : Set (GridSpace (Site l) n Ωs) := ⋃ t ∈ Finset.range (⌊T⌋₊ + 1),
    {ω | ∃ k ≤ n, ∃ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 ∧
      r ≤ Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • Bt t j y ω) *ᵥ w) p‖ ^ 2)} with hB1
  set B2 : Set (GridSpace (Site l) n Ωs) :=
    ⋃ e : Site l × Site l × Bool, {ω | ∃ j ≤ n + 1, rA ≤ |Y e j ω|} with hB2
  set B3 : Set (GridSpace (Site l) n Ωs) := {ω | ¬ ∀ e : Site l × Site l × Bool, ∀ m,
    frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Fr e (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2 -
          Fr e (θ ω) (k₀ + m + 1) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 =
        Real.sqrt (g.stepVarN γ (k₀ + m)) * fderiv ℝ (Fr e (θ ω) (k₀ + m + 1))
          (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 (drawAt ω (k₀ + m)) + (Y e (m + 1) ω - Y e m ω) +
          c e m ω ∧
      |c e m ω - g.stepVarN γ (k₀ + m) / 2 *
        laplacianAt (Fr e (θ ω) (k₀ + m + 1)) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2| ≤
          K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ (k₀ + m)) x} with hB3
  have hμB3 : μ B3 = 0 := ae_iff.1 (ae_all_iff.2 hYae)
  have hμB1 : μ B1 ≤ ENNReal.ofReal (((⌊T⌋₊ + 1 : ℕ) : ℝ) *
      (2 * V * Real.exp (-r ^ 2 / (2 * σ ^ 2)))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => hdil t).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hμB2 : μ B2 ≤ ENNReal.ofReal (2 * V ^ 2 * (2 * Real.exp (-rA ^ 2 /
      (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))))) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => hYbad e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : ((Fintype.card (Site l × Site l × Bool) : ℕ) : ℝ) = 2 * V ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_bool, hVdef]
      push_cast
      ring
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
  have hfin : μ (B1 ∪ B2 ∪ B3) ≤ ENNReal.ofReal (((⌊T⌋₊ + 1 : ℕ) : ℝ) *
      (2 * V * Real.exp (-r ^ 2 / (2 * σ ^ 2)))) + ENNReal.ofReal (2 * V ^ 2 *
        (2 * Real.exp (-rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))))) := by
    refine (measure_union_le _ _).trans ?_
    rw [hμB3, add_zero]
    exact (measure_union_le _ _).trans (add_le_add hμB1 hμB2)
  refine le_trans (measure_mono fun ω hω => ?_) hfin
  obtain ⟨J, hJn, halive, hgap⟩ := hω
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨⟨hω1, hω2⟩, hω3⟩ := hnot
  apply hgap
  -- the good event
  have hpath := bgm_alive g γ (G (θ ω)) x k₀ z₀ ω J halive
  have hZj : ∀ m, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 = Zs m ω := fun m => by rw [hZs]
  have hgood1 : ∀ t < ⌊T⌋₊ + 1, ∀ k ≤ n, ∀ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 →
      Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • Bt t j y ω) *ᵥ w) p‖ ^ 2) < r :=
    fun t ht k hk w hw => not_le.1 fun h =>
      hω1 (Set.mem_biUnion (Finset.mem_range.2 ht) ⟨k, hk, w, hw, h⟩)
  have hgood2 : ∀ e, ∀ j ≤ n + 1, |Y e j ω| < rA := fun e j hj =>
    not_le.1 fun h => hω2 (Set.mem_iUnion.2 ⟨e, j, hj, h⟩)
  have hgood3 := not_not.1 hω3
  simp only [hZj] at hgood3
  rw [hZj]
  -- the pathwise recursion
  set W : ℕ → Matrix (Site l) (Site l) ℂ := fun m => if h : Zs m ω ∈ G (θ ω) (k₀ + m) then
    Classical.choose (hdrift ω (k₀ + m) (Zs m ω) h) else 0 with hWdef
  set Ym : ℕ → Matrix (Site l) (Site l) ℂ := fun m => of fun a b =>
    ((Y (a, b, true) (m + 1) ω - Y (a, b, true) m ω : ℝ) : ℂ) +
      ((Y (a, b, false) (m + 1) ω - Y (a, b, false) m ω : ℝ) : ℂ) * Complex.I with hYm
  set Q : ℕ → Matrix (Site l) (Site l) ℂ := fun m => F (θ ω) (k₀ + m) (Zs m ω) with hQ
  set Em : ℕ → Matrix (Site l) (Site l) ℂ := fun m => Q (m + 1) -
    (((Real.exp (-(gridTime g (k₀ + (m + 1)) - gridTime g (k₀ + m))) : ℝ) : ℂ) • Q m +
      ((1 - Real.exp (-(gridTime g (k₀ + (m + 1)) - gridTime g (k₀ + m))) : ℝ) : ℂ) • W m +
      Lin m ω + Ym m) with hEm
  have hQ0 : AnalyticGap (Q 0) q₀ := by
    have e : Zs 0 ω = z₀ ω := by rw [hZs]; rfl
    simp only [hQ, Nat.add_zero, e]
    exact h0 ω
  have hW : ∀ m < J, AnalyticGap (W m) X := fun m hm => by
    have hG' := hactG m ω (hpath m hm).1
    simp only [hWdef, hG', dite_true]
    exact (Classical.choose_spec (hdrift ω (k₀ + m) (Zs m ω) hG')).1
  have hL : AnalyticGap (∑ m ∈ Finset.range J,
      ((Real.exp (-(gridTime g (k₀ + J) - gridTime g (k₀ + (m + 1)))) : ℝ) : ℂ) • Lin' m ω) r := by
    set t := ⌊gridTime g (k₀ + J) - gridTime g k₀⌋₊ with htdef
    have hτ0 : 0 ≤ gridTime g (k₀ + J) - gridTime g k₀ :=
      sub_nonneg.2 (bgm_time_mono g (Nat.le_add_right k₀ J))
    have htT : t < ⌊T⌋₊ + 1 := Nat.lt_succ_of_le (Nat.floor_le_floor (by
      linarith [bgm_time_mono g hJn]))
    have htle : (t : ℝ) ≤ gridTime g (k₀ + J) - gridTime g k₀ := Nat.floor_le hτ0
    have hJu : k₀ + J ≤ u (t + 1) := by
      rw [hu]
      refine Nat.le_findGreatest hJn ?_
      have := Nat.lt_floor_add_one (gridTime g (k₀ + J) - gridTime g k₀)
      push_cast
      linarith
    have hN := bgm_gap_unit hr.le (hgood1 t htT (k₀ + J) hJn)
    have hs := bgm_gap_smul (Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t))) hN
    rw [abs_of_pos (Real.exp_pos _)] at hs
    have heq : ∑ m ∈ Finset.range J,
        ((Real.exp (-(gridTime g (k₀ + J) - gridTime g (k₀ + (m + 1)))) : ℝ) : ℂ) • Lin' m ω =
        ((Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t)) : ℝ) : ℂ) •
          ∑ j ∈ Finset.range (k₀ + J), ((boxInd x (drawAt ω j) *
            Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) • ∑ y, ((drawAt ω j y : ℝ) : ℂ) • Bt t j y ω := by
      rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range k₀) fun j hj => by
        have hj' := Finset.mem_range.1 hj
        have hc : ¬(k₀ ≤ j ∧ j < u (t + 1)) := fun h => by omega
        simp only [hBt, hc, ite_false, smul_zero, Finset.sum_const_zero], zero_add,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      have hc : k₀ ≤ k₀ + m ∧ k₀ + m < u (t + 1) := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hBt, hc, and_self, ite_true, Nat.add_sub_cancel_left, smul_smul,
        Finset.smul_sum, hLin']
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have hidx : k₀ + (m + 1) = k₀ + m + 1 := (Nat.add_assoc _ _ _).symm
      have he : Real.exp (-(gridTime g (k₀ + J) - gridTime g (k₀ + (m + 1)))) =
          Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t)) *
            Real.exp (gridTime g (k₀ + m + 1) - gridTime g k₀ - t) := by
        rw [← Real.exp_add, hidx]; congr 1; ring
      rw [he, Complex.ofReal_mul]
      ring
    rw [heq]
    refine bgm_gap_mono (by positivity) ?_ hs
    calc Real.exp (-(gridTime g (k₀ + J) - gridTime g k₀ - t)) * r ≤ 1 * r :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by linarith)) hr.le
      _ = r := one_mul r
  have hLL : ∀ m, m + 1 < J → Lin m ω = Lin' m ω := fun m hm => by
    have hp0 := hpath m (by omega)
    have hp1 := hpath (m + 1) hm
    have hZG := hactG m ω hp0.1
    have hZG1 : Zs (m + 1) ω ∈ G (θ ω) (k₀ + m + 1) := hactG (m + 1) ω hp1.1
    have hstep : ‖Zs (m + 1) ω - Zs m ω‖ ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * x := by
      rw [hZs]; exact frozenSeq_step_le g γ (G (θ ω)) hx0 k₀ z₀ ω m
    set B1 : Site l → Matrix (Site l) (Site l) ℂ := fun y => of fun a b =>
      fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs (m + 1) ω) (Pi.single y 1) with hB1def
    have hdiff : ∀ y a b, ‖DF m ω y a b - B1 y a b‖ ≤
        K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) := fun y a b => by
      simp only [hDF, hp0.1, ite_true, of_apply, hB1def]
      exact bgm_grad_diff (fun Z'' hZ'' => h3 ω (k₀ + m) a b (Zs m ω) hZG Z'' hZ'') hstep y
    have hg := hgrad ω (k₀ + m) (Zs (m + 1) ω) hZG1
    have hc : Cnd m ω := by
      rw [hCnd]
      intro w
      refine ⟨?_, ?_⟩
      · have := bgm_bracket_shift (DF m ω) B1 hdiff (fun w => (hg w).1) w
        rw [hbm]
        exact this
      · have := bgm_bracket_shift (fun y => (DF m ω y)ᴴ) (fun y => (B1 y)ᴴ)
          (fun y a b => by
            rw [conjTranspose_apply, conjTranspose_apply, ← star_sub, norm_star]
            exact hdiff y b a) (fun w => (hg w).2) w
        rw [hbm]
        exact this
    simp only [hLin, hLin', hDF', hc, ite_true]
  have hLin'eq : ∀ m, Lin' m ω = Lin m ω ∨ Lin' m ω = 0 := fun m => by
    by_cases hc : Cnd m ω
    · left; simp only [hLin', hLin, hDF', hc, ite_true]
    · right; simp only [hLin', hDF', hc, ite_false, smul_zero, Finset.sum_const_zero]
  have hLinact : ∀ m a b, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
      (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Lin m ω a b = ((Real.sqrt (g.stepVarN γ (k₀ + m)) : ℝ) : ℂ) *
        fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m)) :=
    fun m a b hact hbox => by
      simp only [hLin, hDF, hact, ite_true, boxInd, hbox, implies_true, one_mul,
        Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul]
      rw [bgm_clmC]
  have hLinle : ∀ m a b, ‖Lin m ω a b‖ ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x :=
    fun m a b => by
      have h0 : 0 ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x := by positivity
      by_cases hab : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x
      · rw [hLinact m a b hab.1 hab.2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hZG := hactG m ω hab.1
        have hK1 := (h3 ω (k₀ + m) a b (Zs m ω) hZG (Zs m ω)
          (Metric.mem_closedBall_self (by positivity))).2 1 (by simp)
        rw [norm_iteratedFDeriv_one] at hK1
        have hd : ‖drawAt ω (k₀ + m)‖ ≤ x :=
          (pi_norm_le_iff_of_nonneg hx0).2 fun y => (Real.norm_eq_abs _).le.trans (hab.2 y)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hK1 hd (norm_nonneg _) hK)
      · have e : Lin m ω a b = 0 := by
          by_cases hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x
          · have hact : ¬frozenActive g γ (G (θ ω)) x k₀ z₀ m ω := fun h => hab ⟨h, hbox⟩
            simp [hLin, hDF, hact]
          · rw [hLin]
            simp only [boxInd, hbox, ite_false, zero_mul, Complex.ofReal_zero, zero_smul,
              Matrix.zero_apply]
        rw [e, norm_zero]
        exact h0
  have hLL' : ∀ a b, ‖(Lin (J - 1) ω - Lin' (J - 1) ω) a b‖ ≤ Real.sqrt (γ * δ) * K * x :=
    fun a b => by
      have h1 : Real.sqrt (g.stepVarN γ (k₀ + (J - 1))) * K * x ≤ Real.sqrt (γ * δ) * K * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (hv _).2) hK) hx0
      rcases hLin'eq (J - 1) with h | h
      · rw [h, sub_self, Matrix.zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
      · rw [h, sub_zero]
        exact (hLinle (J - 1) a b).trans h1
  have hYb : ∀ k ≤ J, ∀ a b, ‖(∑ m ∈ Finset.range k, Ym m) a b‖ ≤ 2 * rA := fun k hk a b => by
    have e : (∑ m ∈ Finset.range k, Ym m) a b =
        ((Y (a, b, true) k ω : ℝ) : ℂ) + ((Y (a, b, false) k ω : ℝ) : ℂ) * Complex.I := by
      rw [Matrix.sum_apply]
      simp only [hYm, of_apply]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
        Finset.sum_range_sub (fun m => Y (a, b, true) m ω),
        Finset.sum_range_sub (fun m => Y (a, b, false) m ω), hY0, hY0, sub_zero, sub_zero]
    rw [e]
    have h1 := hgood2 (a, b, true) k (by omega)
    have h2 := hgood2 (a, b, false) k (by omega)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hE : ∀ a b, ∑ m ∈ Finset.range J, ‖Em m a b‖ ≤ ∑ k ∈ Finset.Ico k₀ n,
      (2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := fun a b => by
    have hte : ∀ k, 0 ≤ taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x := fun k => by
      unfold taylorErr gaussTail
      have h1 := Real.rpow_nonneg (hv k).1 (3 / 2)
      have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Site l)) : (0 : ℝ) ≤ _) (3 / 2)
      have h3 := (hv k).1
      positivity
    have hf0 : ∀ k, 0 ≤ 2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2 := fun k =>
      add_nonneg (mul_nonneg zero_le_two (mul_nonneg hK (hte k))) (mul_nonneg hEd (sq_nonneg _))
    have hm : ∀ m < J, ‖Em m a b‖ ≤ 2 * (K * taylorErr (Fintype.card (Site l))
        (g.stepVarN γ (k₀ + m)) x) + Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2 := by
      intro m hmJ
      obtain ⟨hact, hbox⟩ := hpath m hmJ
      have hZG := hactG m ω hact
      have hidx : k₀ + (m + 1) = k₀ + m + 1 := (Nat.add_assoc _ _ _).symm
      have hdr := (Classical.choose_spec (hdrift ω (k₀ + m) (Zs m ω) hZG)).2 a b
      have hWm : W m = Classical.choose (hdrift ω (k₀ + m) (Zs m ω) hZG) := by
        simp only [hWdef, hZG, dite_true]
      obtain ⟨sre, cre⟩ := hgood3 (a, b, true) m hact hbox
      obtain ⟨sim, cim⟩ := hgood3 (a, b, false) m hact hbox
      have hdiff : DifferentiableAt ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) :=
        ((h3 ω (k₀ + m) a b (Zs m ω) hZG (Zs m ω) (Metric.mem_closedBall_self
          (by positivity))).1).differentiableAt (by norm_num)
      have hFre : Fr (a, b, true) (θ ω) (k₀ + m + 1) =
          fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).re :=
        funext fun Z'' => by simp [hFr, hLc]
      have hFim : Fr (a, b, false) (θ ω) (k₀ + m + 1) =
          fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).im :=
        funext fun Z'' => by simp [hFr, hLc]
      have hdre : fderiv ℝ (Fr (a, b, true) (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) =
          (fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m))).re := by
        simp only [hFr]
        rw [bgm_fderiv_comp _ hdiff]
        simp [hLc]
      have hdim : fderiv ℝ (Fr (a, b, false) (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) =
          (fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m))).im := by
        simp only [hFr]
        rw [bgm_fderiv_comp _ hdiff]
        simp [hLc]
      rw [hdre, hFre] at sre
      rw [hdim, hFim] at sim
      rw [hFre] at cre
      rw [hFim] at cim
      simp only at sre sim
      set L := fderiv ℝ (fun Z'' => F (θ ω) (k₀ + m + 1) Z'' a b) (Zs m ω) (drawAt ω (k₀ + m))
      set sv := Real.sqrt (g.stepVarN γ (k₀ + m))
      have hD : F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) a b - F (θ ω) (k₀ + m + 1) (Zs m ω) a b =
          (sv : ℂ) * L + ((Y (a, b, true) (m + 1) ω - Y (a, b, true) m ω : ℝ) : ℂ) +
            ((Y (a, b, false) (m + 1) ω - Y (a, b, false) m ω : ℝ) : ℂ) * Complex.I +
            ((c (a, b, true) m ω : ℝ) : ℂ) + ((c (a, b, false) m ω : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linarith
        · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linarith
      have hEe : Em m a b = (F (θ ω) (k₀ + m + 1) (Zs m ω) a b - F (θ ω) (k₀ + m) (Zs m ω) a b +
          (((g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).re) (Zs m ω) : ℝ) : ℂ) +
            ((g.stepVarN γ (k₀ + m) / 2 *
              laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).im) (Zs m ω) : ℝ) : ℂ) *
              Complex.I) -
          ((1 - Real.exp (-(gridTime g (k₀ + m + 1) - gridTime g (k₀ + m))) : ℝ) : ℂ) *
            (Classical.choose (hdrift ω (k₀ + m) (Zs m ω) hZG) a b -
              F (θ ω) (k₀ + m) (Zs m ω) a b)) +
          ((c (a, b, true) m ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).re) (Zs m ω) : ℝ) : ℂ) +
          ((c (a, b, false) m ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (fun Z'' => (F (θ ω) (k₀ + m + 1) Z'' a b).im) (Zs m ω) : ℝ) : ℂ) *
            Complex.I := by
        simp only [hEm, hQ, hYm, ← hWm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, of_apply, hidx]
        rw [hLinact m a b hact hbox]
        push_cast at hD ⊢
        linear_combination hD
      rw [hEe]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    calc ∑ m ∈ Finset.range J, ‖Em m a b‖
        ≤ ∑ m ∈ Finset.range J, (2 * (K * taylorErr (Fintype.card (Site l))
            (g.stepVarN γ (k₀ + m)) x) +
            Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2) :=
          Finset.sum_le_sum fun m hmr => hm m (Finset.mem_range.1 hmr)
      _ = ∑ k ∈ Finset.Ico k₀ (k₀ + J), (2 * (K * taylorErr (Fintype.card (Site l))
            (g.stepVarN γ k) x) + Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hJn)
          fun k _ _ => hf0 k
  have hε0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n,
      (2 * (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) :=
    (Finset.sum_nonneg fun m _ => norm_nonneg _).trans (hE (Classical.arbitrary _)
      (Classical.arbitrary _)) |>.trans' (le_of_eq rfl)
  have hres := bgm_path (fun m => gridTime g (k₀ + m))
    (fun a b hab => bgm_time_mono g (by omega)) Q W (fun m => Lin m ω) (fun m => Lin' m ω)
    Ym Em J hq₀ hX hr.le (by positivity) (by positivity) hε0
    (fun m _ => by simp only [hEm]; abel) hQ0 hW hL hLL hLL' hYb hE
  simp only [Nat.add_zero] at hres
  exact hres

end Core

/-- The entries of `Q` at a fixed time are Borel jointly in a real symmetric `H₀` and `Z`. -/
theorem bgm_Q_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (a b : Site l) :
    Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      analyticQ (stateG' p.1.1 E γ (p.2, s)) (remVar γ s) a b := by
  obtain ⟨-, -, hGmeas⟩ := rootField_smooth' (l := l) E γ hγ
  have hpair : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (p.1, (p.2, s)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hG : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      stateG' p.1.1 E γ (p.2, s) a b := (hGmeas.comp hpair).eval_matrix
  simp only [analyticQ, of_apply]
  exact measurable_const.mul (hG.pow_const 2)


/-- An entry of a matrix is bounded by its `ℓ²` operator bound. -/
private theorem bgm_entry_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ v : Site l → ℂ, ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ t ^ 2 * ∑ x, ‖v x‖ ^ 2) (a b : Site l) :
    ‖M a b‖ ≤ t := by
  classical
  have h1 := h (Pi.single b 1)
  have hs : ∑ x, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
    simp
  rw [hs, mul_one] at h1
  have h2 : ‖M a b‖ ^ 2 ≤ ∑ x, ‖(M *ᵥ Pi.single b 1) x‖ ^ 2 := by
    have e : (M *ᵥ Pi.single b 1) a = M a b := by simp
    rw [← e]
    exact Finset.single_le_sum (f := fun x => ‖(M *ᵥ Pi.single b 1) x‖ ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ a)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).1 (h2.trans h1)

/-- The coordinate Laplacian of a complex function is that of its real part plus `i` times that
of its imaginary part. -/
private theorem bgm_lapC {f : (Site l → ℝ) → ℂ} {Z : Site l → ℝ} (hf : ContDiffAt ℝ 2 f Z) :
    ∑ j, iteratedFDeriv ℝ 2 f Z (fun _ => Pi.single j 1) =
      ((laplacianAt (fun Z' => (f Z').re) Z : ℝ) : ℂ) +
        ((laplacianAt (fun Z' => (f Z').im) Z : ℝ) : ℂ) * Complex.I := by
  have hre : (fun Z' => (f Z').re) = Complex.reCLM ∘ f := rfl
  have him : (fun Z' => (f Z').im) = Complex.imCLM ∘ f := rfl
  unfold laplacianAt
  rw [hre, him, Complex.reCLM.iteratedFDeriv_comp_left hf le_rfl,
    Complex.imCLM.iteratedFDeriv_comp_left hf le_rfl]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  apply Complex.ext <;> simp only [Complex.re_add_im] <;> convert rfl

/-- `|Δ f| ≤ d K` for the real and imaginary parts of `f` when `‖D²f‖ ≤ K`. -/
private theorem bgm_lap_part {f : (Site l → ℝ) → ℂ} {Z : Site l → ℝ} {K : ℝ}
    (hf : ContDiffAt ℝ 2 f Z) (hK : ‖iteratedFDeriv ℝ 2 f Z‖ ≤ K) :
    |laplacianAt (fun Z' => (f Z').re) Z| ≤ (Fintype.card (Site l) : ℝ) * K ∧
      |laplacianAt (fun Z' => (f Z').im) Z| ≤ (Fintype.card (Site l) : ℝ) * K := by
  have hre : (fun Z' => (f Z').re) = Complex.reCLM ∘ f := rfl
  have him : (fun Z' => (f Z').im) = Complex.imCLM ∘ f := rfl
  have hc : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  have h1 : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z => by simpa using Complex.abs_re_le_norm z
  have h2 : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z => by simpa using Complex.abs_im_le_norm z
  have hn := norm_nonneg (iteratedFDeriv ℝ 2 f Z)
  refine ⟨(bgm_lap_le _ Z).trans (mul_le_mul_of_nonneg_left ?_ hc),
    (bgm_lap_le _ Z).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  · rw [hre]
    refine (Complex.reCLM.norm_iteratedFDeriv_comp_left hf le_rfl).trans ?_
    nlinarith [norm_nonneg (Complex.reCLM : ℂ →L[ℝ] ℝ)]
  · rw [him]
    refine (Complex.imCLM.norm_iteratedFDeriv_comp_left hf le_rfl).trans ?_
    nlinarith [norm_nonneg (Complex.imCLM : ℂ →L[ℝ] ℝ)]

/-- The algebra of one step: the increment minus the drift splits into the time remainder, the
exponential mismatch, the Laplacian increment and the variance mismatch. -/
private theorem bgm_step_alg (Q1 Q0 D L1 L0 : ℂ) (Δ v β em r1 i1 r0 i0 : ℝ)
    (h1 : L1 = (r1 : ℂ) + (i1 : ℂ) * Complex.I) (h0 : L0 = (r0 : ℂ) + (i0 : ℂ) * Complex.I) :
    Q1 - Q0 + (((v / 2 * r1 : ℝ) : ℂ) + ((v / 2 * i1 : ℝ) : ℂ) * Complex.I) -
        ((1 - em : ℝ) : ℂ) * (D + ((β / 2 : ℝ) : ℂ) * L0) =
      (Q1 - Q0 - (Δ : ℂ) * D) + ((Δ - (1 - em) : ℝ) : ℂ) * D + ((v / 2 : ℝ) : ℂ) * (L1 - L0) +
        (((v - β * Δ) / 2 : ℝ) : ℂ) * L0 + (((Δ - (1 - em)) * β / 2 : ℝ) : ℂ) * L0 := by
  subst h1 h0
  push_cast
  ring

/-- The norm of the five terms of `bgm_step_alg`. -/
private theorem bgm_step_norm (A D M L0 : ℂ) (c1 c2 c3 c4 : ℝ) :
    ‖A + (c1 : ℂ) * D + (c2 : ℂ) * M + (c3 : ℂ) * L0 + (c4 : ℂ) * L0‖ ≤
      ‖A‖ + |c1| * ‖D‖ + |c2| * ‖M‖ + |c3| * ‖L0‖ + |c4| * ‖L0‖ := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_))
      ?_)) ?_) <;> rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- One frozen step of `Q`: with `W = 𝓛Q + Q`, the time Taylor remainder, the Laplacian
increments and `|v_k − β_kΔs_k| ≤ Δs_k²` give the drift `(1 − e^{−Δs})(W − Q)` up to
`((3V + 5)K + X + q)Δs²`. -/
theorem bgm_step {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (g : GridNodes n) (k : ℕ)
    {Z : Site l → ℝ} (hp : (Z, gridTime g k) ∈ rootDomain' H0 E γ) {K X q : ℝ} (hK : 0 ≤ K)
    (hq0 : 0 ≤ q) (hX : 0 ≤ X)
    (hQ : OpNormLe (analyticQ (stateG' H0 E γ (Z, gridTime g k)) (remVar γ (gridTime g k))) q)
    (hW : AnalyticGap (of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p')
      (remVar γ p'.2) a b) (Z, gridTime g k) + analyticQ (stateG' H0 E γ (Z, gridTime g k))
        (remVar γ (gridTime g k)) a b) X)
    (hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1) (a b : Site l)
    (h2 : ContDiffAt ℝ 2 (fun Z'' => analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
        (remVar γ (gridTime g (k + 1))) a b) Z ∧
      ‖iteratedFDeriv ℝ 2 (fun Z'' => analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
        (remVar γ (gridTime g (k + 1))) a b) Z‖ ≤ K)
    (htime : ‖analyticQ (stateG' H0 E γ (Z, gridTime g (k + 1))) (remVar γ (gridTime g (k + 1)))
              a b -
            analyticQ (stateG' H0 E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s) a b) (gridTime g k)‖ ≤
          K * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).re) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).re) Z| ≤
          K * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).im) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).im) Z| ≤
          K * (gridTime g (k + 1) - gridTime g k)) :
    ‖analyticQ (stateG' H0 E γ (Z, gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b -
        analyticQ (stateG' H0 E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b +
        (((g.stepVarN γ k / 2 * laplacianAt (fun Z'' => (analyticQ
            (stateG' H0 E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b).re) Z :
              ℝ) : ℂ) +
          ((g.stepVarN γ k / 2 * laplacianAt (fun Z'' => (analyticQ
            (stateG' H0 E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b).im) Z :
              ℝ) : ℂ) * Complex.I) -
        ((1 - Real.exp (-(gridTime g (k + 1) - gridTime g k)) : ℝ) : ℂ) *
          ((of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b)
            (Z, gridTime g k) + analyticQ (stateG' H0 E γ (Z, gridTime g k))
              (remVar γ (gridTime g k)) a b) a b -
            analyticQ (stateG' H0 E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b)‖ ≤
      ((3 * (Fintype.card (Site l) : ℝ) + 5) * K + X + q) *
        (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  set s0 := gridTime g k with hs0
  set s1 := gridTime g (k + 1) with hs1
  set Δ := s1 - s0 with hΔ
  set V : ℝ := (Fintype.card (Site l) : ℝ) with hV
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k))
  set f0 : (Site l → ℝ) → ℂ := fun Z'' => analyticQ (stateG' H0 E γ (Z'', s0)) (remVar γ s0) a b
    with hf0
  set f1 : (Site l → ℝ) → ℂ := fun Z'' => analyticQ (stateG' H0 E γ (Z'', s1)) (remVar γ s1) a b
    with hf1
  have hc0 : ContDiffAt ℝ 2 f0 Z := by
    have hpr : ContDiffAt ℝ 2 (fun Z'' : Site l → ℝ => (Z'', s0)) Z :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    have hG := (bgm_gen_stateG_smooth hH hγ hp a b).comp Z hpr
    exact contDiffAt_const.mul (hG.pow 2)
  obtain ⟨hc1, hK1⟩ := h2
  obtain ⟨hT1, hre, him⟩ := htime
  set D := deriv (fun s => analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s) a b) s0 with hD
  set r1 := laplacianAt (fun Z' => (f1 Z').re) Z with hr1
  set i1 := laplacianAt (fun Z' => (f1 Z').im) Z with hi1
  set r0 := laplacianAt (fun Z' => (f0 Z').re) Z with hr0
  set i0 := laplacianAt (fun Z' => (f0 Z').im) Z with hi0
  set β := remVar γ s0 with hβ
  set v := g.stepVarN γ k with hv
  set em := Real.exp (-Δ) with hem
  have hgen : gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b) (Z, s0) =
      D + ((β / 2 : ℝ) : ℂ) * ((r0 : ℂ) + (i0 : ℂ) * Complex.I) := by
    rw [← bgm_lapC hc0]
    rfl
  have hWe : (of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b)
      (Z, s0) + analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b) a b -
        analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b =
      D + ((β / 2 : ℝ) : ℂ) * ((r0 : ℂ) + (i0 : ℂ) * Complex.I) := by
    rw [of_apply, hgen]
    ring
  rw [hWe, bgm_step_alg _ _ D ((r1 : ℂ) + (i1 : ℂ) * Complex.I)
    ((r0 : ℂ) + (i0 : ℂ) * Complex.I) Δ v β em r1 i1 r0 i0 rfl rfl]
  refine (bgm_step_norm _ _ _ _ _ _ _ _).trans ?_
  -- the scalar bounds
  have hβ0 : 0 ≤ β := (mul_pos hγ (Real.exp_pos _)).le
  have hβ1 : β ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (bgm_time_nonneg g k))
    have h := mul_le_mul hγ1 this (Real.exp_pos _).le zero_le_one
    rw [one_mul] at h
    exact h
  obtain ⟨hv0, hvγ⟩ := bgm_stepVar_le g hγ.le k
  have hvΔ : v ≤ Δ := hvγ.trans (by nlinarith)
  have hvβ : |v - β * Δ| ≤ Δ ^ 2 := bgm_vβ g hγ hγ1 k hΔ1
  have hcΔ : |Δ - (1 - em)| ≤ Δ ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -Δ)
      (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
    rw [neg_sq] at h
    have e : Δ - (1 - em) = Real.exp (-Δ) - 1 - -Δ := by rw [hem]; ring
    rw [e]
    exact h
  -- the Laplacian bounds
  obtain ⟨hr1b, hi1b⟩ := bgm_lap_part hc1 hK1
  have hL1 : ‖(r1 : ℂ) + (i1 : ℂ) * Complex.I‖ ≤ 2 * V * K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hL10 : ‖(r1 : ℂ) + (i1 : ℂ) * Complex.I - ((r0 : ℂ) + (i0 : ℂ) * Complex.I)‖ ≤
      2 * K * Δ := by
    have e : (r1 : ℂ) + (i1 : ℂ) * Complex.I - ((r0 : ℂ) + (i0 : ℂ) * Complex.I) =
        ((r1 - r0 : ℝ) : ℂ) + ((i1 - i0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hL0 : ‖(r0 : ℂ) + (i0 : ℂ) * Complex.I‖ ≤ 2 * V * K + 2 * K := by
    have h := norm_sub_le ((r1 : ℂ) + (i1 : ℂ) * Complex.I)
      ((r1 : ℂ) + (i1 : ℂ) * Complex.I - ((r0 : ℂ) + (i0 : ℂ) * Complex.I))
    rw [sub_sub_cancel] at h
    nlinarith
  -- the generator bound
  have hWn : ‖(of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b)
      (Z, s0) + analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b) a b‖ ≤ X :=
    bgm_entry_le hX hW a b
  have hQn : ‖analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b‖ ≤ q :=
    bgm_entry_le hq0 hQ a b
  have hDn : ‖D‖ ≤ X + q + (V + 1) * K := by
    have e : D = ((of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b)
        (Z, s0) + analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b) a b -
          analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b) -
        ((β / 2 : ℝ) : ℂ) * ((r0 : ℂ) + (i0 : ℂ) * Complex.I) := by rw [hWe]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := norm_sub_le ((of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p')
      (remVar γ p'.2) a b) (Z, s0) + analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b) a b)
      (analyticQ (stateG' H0 E γ (Z, s0)) (remVar γ s0) a b)
    have h2 : β / 2 * ‖(r0 : ℂ) + (i0 : ℂ) * Complex.I‖ ≤ (V + 1) * K := by
      have := mul_le_mul (by linarith : β / 2 ≤ 1 / 2) hL0 (norm_nonneg _) (by norm_num)
      linarith
    linarith
  -- assembling
  have hD0 := norm_nonneg D
  have hL00 := norm_nonneg ((r0 : ℂ) + (i0 : ℂ) * Complex.I)
  have t2 : |Δ - (1 - em)| * ‖D‖ ≤ Δ ^ 2 * (X + q + (V + 1) * K) :=
    mul_le_mul hcΔ hDn hD0 (sq_nonneg _)
  have t3 : |v / 2| * ‖(r1 : ℂ) + (i1 : ℂ) * Complex.I - ((r0 : ℂ) + (i0 : ℂ) * Complex.I)‖ ≤
      K * Δ ^ 2 := by
    rw [abs_of_nonneg (by linarith)]
    have := mul_le_mul (by linarith : v / 2 ≤ Δ / 2) hL10 (norm_nonneg _) (by linarith)
    nlinarith
  have t4 : |(v - β * Δ) / 2| * ‖(r0 : ℂ) + (i0 : ℂ) * Complex.I‖ ≤ Δ ^ 2 * ((V + 1) * K) := by
    rw [abs_div, abs_two]
    have := mul_le_mul (by linarith : |v - β * Δ| / 2 ≤ Δ ^ 2 / 2) hL0 hL00 (by positivity)
    nlinarith
  have t5 : |(Δ - (1 - em)) * β / 2| * ‖(r0 : ℂ) + (i0 : ℂ) * Complex.I‖ ≤
      Δ ^ 2 * ((V + 1) * K) := by
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg hβ0]
    have h1 : |Δ - (1 - em)| * β ≤ Δ ^ 2 :=
      (mul_le_mul_of_nonneg_left hβ1 (abs_nonneg _)).trans (by rw [mul_one]; exact hcΔ)
    have := mul_le_mul (by linarith : |Δ - (1 - em)| * β / 2 ≤ Δ ^ 2 / 2) hL0 hL00
      (by positivity)
    linarith
  linarith


/-- The leftover terms after the last step: `√(γδ)Kx ≤ N^{−4}`, the summed Taylor and
second-order time errors are at most `7N^{−3}`, for `N_g ≥ 4`. -/
private theorem bgm_errBase (g : GridNodes n) {γ x N A : ℝ} {d k₀ : ℕ} (hN : 4 ≤ N)
    (hA : 0 ≤ A) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : (d : ℝ) ≤ N)
    (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N)
    (hcap : truncCap d n N (A + 4) ≤ x) (hmesh : g.mesh ≤ N ^ (-(2 * A + 10)))
    (hT : gridTime g n - gridTime g k₀ ≤ 1 + Real.log d) (hk₀ : k₀ ≤ n) :
    Real.sqrt (γ * N ^ (-(2 * A + 10))) * N ^ A * x ≤ 1 / N ^ 4 ∧
      ∑ k ∈ Finset.Ico k₀ n, (N ^ A * taylorErr d (g.stepVarN γ k) x +
          3 * d * N ^ A * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤ 7 / N ^ 3 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set K := N ^ A with hKdef
  set ε := N ^ (-(A + 5)) with hεdef
  have hK1 : 1 ≤ K := Real.one_le_rpow hN1 hA
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hN0 _
  have hδ : N ^ (-(2 * A + 10)) = ε ^ 2 := by
    rw [hεdef, sq, ← Real.rpow_add hN0]
    ring_nf
  have hKε : K * ε = 1 / N ^ 5 := by
    rw [hKdef, hεdef, ← Real.rpow_add hN0, show A + -(A + 5) = -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have hxN' : x ≤ N := by nlinarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hstep : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ ε ^ 2 ∧
      0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ ε ^ 2 := by
    intro k
    obtain ⟨h1, h2⟩ := bgm_stepVar_le g hγ.le k
    have h3 := (bgm_step_le_mesh g k).trans hmesh
    rw [hδ] at h3
    have h4 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k))
    refine ⟨h1, ?_, h4, h3⟩
    calc g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := h2
      _ ≤ 1 * ε ^ 2 := mul_le_mul hγ1 h3 h4 zero_le_one
      _ = ε ^ 2 := one_mul _
  -- the last step
  have hE1 : Real.sqrt (γ * N ^ (-(2 * A + 10))) * K * x ≤ 1 / N ^ 4 := by
    have h1 : Real.sqrt (γ * N ^ (-(2 * A + 10))) ≤ ε := by
      rw [hδ, Real.sqrt_le_left hε0.le]
      nlinarith [sq_nonneg ε]
    calc Real.sqrt (γ * N ^ (-(2 * A + 10))) * K * x ≤ ε * K * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) hx0
      _ = x / N ^ 5 := by rw [mul_comm ε, hKε]; ring
      _ ≤ N / N ^ 5 := div_le_div_of_nonneg_right hxN' (by positivity)
      _ = 1 / N ^ 4 := by field_simp
  -- the summed errors
  have hE2 : ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr d (g.stepVarN γ k) x +
      3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤ 7 / N ^ 3 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : k₀ = 0 := by omega
      subst this
      simp only [Finset.Ico_self, Finset.sum_empty]
      positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2nd : 0 < 2 * (n : ℝ) * d := by positivity
    -- the Gaussian tail at the cap
    have hgt : Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * n * d) := by
      have hlog0 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg (by nlinarith)
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
      have ht : 0 ≤ 2 * Real.log (2 * n * d) + 2 * (A + 4 + 2) * Real.log N := by positivity
      have hx2 : 2 * Real.log (2 * n * d) + 2 * (A + 4 + 2) * Real.log N ≤ x ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcap 2
        rwa [Real.sq_sqrt ht] at h
      have h1 : -x ^ 2 / 2 ≤ -Real.log (2 * n * d) := by nlinarith
      calc Real.exp (-x ^ 2 / 2) ≤ Real.exp (-Real.log (2 * n * d)) := Real.exp_le_exp.2 h1
        _ = 1 / (2 * n * d) := by rw [Real.exp_neg, Real.exp_log h2nd, one_div]
    have hterm : ∀ k ∈ Finset.Ico k₀ n, K * taylorErr d (g.stepVarN γ k) x +
        3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2 ≤
          (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) + 3 * N / (n * N ^ 5) +
            3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 := fun k _ => by
      obtain ⟨hv0, hvε, hΔ0, hΔε⟩ := hstep k
      set v := g.stepVarN γ k
      set Δ := gridTime g (k + 1) - gridTime g k
      have hsv : Real.sqrt v ≤ ε := by
        rw [Real.sqrt_le_left hε0.le]; exact hvε
      have hv32 : v ^ (3 / 2 : ℝ) ≤ v * ε := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hv0 (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left hsv hv0
      have hd32 : (d : ℝ) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd0 (by norm_num)
      have hgT : 0 ≤ gaussTail d x := by unfold gaussTail; positivity
      have hgT2 : gaussTail d x ≤ (d : ℝ) * (3 * N) * (1 / (2 * n * d)) := by
        unfold gaussTail
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hgt
          (Real.exp_pos _).le (by positivity)
      have hc : Real.sqrt v / x + v / 2 ≤ 2 * ε := by
        have h1 : Real.sqrt v / x ≤ Real.sqrt v := div_le_self (Real.sqrt_nonneg _) hx
        nlinarith
      have hT1 : taylorErr d v x ≤ (d : ℝ) ^ 2 * (v * ε) / 2 +
          2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d))) := by
        unfold taylorErr
        have h1 : (d : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ 2 * (v * ε) :=
          mul_le_mul hd32 hv32 (Real.rpow_nonneg hv0 _) (by positivity)
        have h2 : (Real.sqrt v / x + v / 2) * gaussTail d x ≤
            2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d))) :=
          mul_le_mul hc hgT2 hgT (by positivity)
        linarith
      have hT2 : 3 * d * K * Δ ^ 2 ≤ 3 * d * Δ / N ^ 5 := by
        have h1 : Δ ^ 2 ≤ ε ^ 2 * Δ := by rw [sq]; exact mul_le_mul_of_nonneg_right hΔε hΔ0
        have h2 : K * ε ^ 2 ≤ 1 / N ^ 5 := by
          rw [sq, ← mul_assoc, hKε]
          exact mul_le_of_le_one_right (by positivity) hε1
        calc 3 * d * K * Δ ^ 2 ≤ 3 * d * K * (ε ^ 2 * Δ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 * d * Δ * (K * ε ^ 2) := by ring
          _ ≤ 3 * d * Δ * (1 / N ^ 5) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 3 * d * Δ / N ^ 5 := by ring
      have hT1' : K * taylorErr d v x ≤ (d : ℝ) ^ 2 * v / (2 * N ^ 5) + 3 * N / (n * N ^ 5) := by
        have e : K * ((d : ℝ) ^ 2 * (v * ε) / 2 + 2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d)))) =
            (K * ε) * ((d : ℝ) ^ 2 * v / 2 + 3 * N / n) := by
          field_simp
        calc K * taylorErr d v x ≤ K * ((d : ℝ) ^ 2 * (v * ε) / 2 +
              2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d)))) :=
              mul_le_mul_of_nonneg_left hT1 (by linarith)
          _ = _ := by rw [e, hKε]; field_simp
      linarith
    have h1 : ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k ≤ 1 :=
      (bgm_sum_stepVar g hγ.le hk₀).trans hγ1
    have h0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k :=
      Finset.sum_nonneg fun k _ => (hstep k).1
    have h2 : (((n - k₀ : ℕ) : ℝ)) ≤ n := by exact_mod_cast Nat.sub_le n k₀
    have h3 : 1 + Real.log d ≤ d := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < d)]
    have hN5 : 0 < N ^ 5 := by positivity
    have S1 : ∑ k ∈ Finset.Ico k₀ n, (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) ≤
        1 / (2 * N ^ 3) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have hd2 : (d : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hdN 2
      calc ((d : ℝ) ^ 2 * ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k) / (2 * N ^ 5)
          ≤ N ^ 2 * 1 / (2 * N ^ 5) :=
            div_le_div_of_nonneg_right (mul_le_mul hd2 h1 h0 (by positivity)) (by positivity)
        _ = 1 / (2 * N ^ 3) := by field_simp
    have S2 : ∑ k ∈ Finset.Ico k₀ n, 3 * N / (n * N ^ 5) ≤ 1 / N ^ 3 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc (((n - k₀ : ℕ) : ℝ)) * (3 * N / (n * N ^ 5)) ≤ n * (3 * N / (n * N ^ 5)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 3 / N ^ 4 := by field_simp
        _ ≤ 1 / N ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [pow_pos hN0 3]
    have S3 : ∑ k ∈ Finset.Ico k₀ n, 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 ≤
        3 / N ^ 3 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, bgm_sum_step g hk₀]
      have h4 : gridTime g n - gridTime g k₀ ≤ N := by linarith
      have h5 : 0 ≤ gridTime g n - gridTime g k₀ := sub_nonneg.2 (bgm_time_mono g hk₀)
      calc 3 * d * (gridTime g n - gridTime g k₀) / N ^ 5 ≤ 3 * N * N / N ^ 5 :=
            div_le_div_of_nonneg_right (mul_le_mul (by linarith) h4 h5 (by positivity))
              (by positivity)
        _ = 3 / N ^ 3 := by field_simp
    calc ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr d (g.stepVarN γ k) x +
          3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2)
        ≤ ∑ k ∈ Finset.Ico k₀ n, ((d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) +
            3 * N / (n * N ^ 5) + 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico k₀ n, (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5)) +
            (∑ k ∈ Finset.Ico k₀ n, 3 * N / (n * N ^ 5)) +
            ∑ k ∈ Finset.Ico k₀ n, 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 1 / (2 * N ^ 3) + 1 / N ^ 3 + 3 / N ^ 3 := add_le_add (add_le_add S1 S2) S3
      _ ≤ 7 / N ^ 3 := by
          have : 0 < N ^ 3 := by positivity
          rw [div_add_div _ _ (by positivity) this.ne', div_add_div _ _ (by positivity) this.ne',
            div_le_div_iff₀ (by positivity) this]
          nlinarith [pow_pos hN0 6]
  exact ⟨hE1, hE2⟩


/-- The drift level at the guard: with `C₀` of the sup-norm bound (5.31), the matrix
`W = 𝓛Q + Q` has gap level `q² + C_s J√γ`, `C_s = 2C₀ + 2/(1 − q) + 1/(1 − q)²`. -/
theorem bgm_facts (q J Ac KV C8 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ), RealSym H0 →
      ∀ (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ),
      0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV C8 8 →
      AnalyticGap (of fun a b => gen γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b)
        (Z, s) + analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s) a b)
        (q ^ 2 + Cs * J * Real.sqrt γ) := by
  obtain ⟨C0, hC0, hsup⟩ := resp_supNorm q KV C8 ⟨hq.1.le, hq.2⟩
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨2 * C0 + 2 / (1 - q) + 1 / (1 - q) ^ 2, by positivity, ?_⟩
  intro l _ H0 hH E γ Z s hγ hγ1 hp hguard
  set d := stateData' H0 E γ (Z, s) with hd
  have hp' := hp
  obtain ⟨ν, q', hν⟩ := hp'
  have hrf : rootField' H0 E γ (Z, s) = ν := (rootField_eq' hH hν hγ).2
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hνd : IsPositiveRoot (respHam' H0 Z) E d.β d.ν := by
    change IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s))
    rw [hrf]
    exact hν.1
  have hG : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := rfl
  obtain ⟨-, t₁, t₂, ht₂, ht, hv, hVc⟩ :=
    hsup l (respHam' H0 Z) E J Ac d (bgm_herm hH Z) (bgm_real hH Z) hβ0 hm0 hJ hνd hG hguard
  have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hv ⟨0, 0⟩)
  have hsm : C0 * J / Real.sqrt d.m = C0 * J * Real.sqrt γ := by
    rw [hm, Real.sqrt_div' 1 hγ.le, Real.sqrt_one]
    have := Real.sqrt_pos.2 hγ
    field_simp
  have h := bgm_drift hH (C0 := C0) hγ hγ1 hq hJ hp hguard
    ⟨t₂, ht₂, by rw [← hsm]; linarith, hVc⟩
  exact h

/-- The gradient bracket of `Q` at a guard state, in the matrix form of the core: for `∂_yQ` and
for `(∂_yQ)*`, by the symmetry `Q_ba = Q_ab`. -/
theorem bgm_hgrad {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ q J Ac KV C8 : ℝ} (hγ : 0 < γ) (hq : 0 < q ∧ q < 1)
    {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (hguard : RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV C8 8) (w : Site l → ℂ) :
    ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => analyticQ (stateG' H0 E γ (Z'', s))
        (remVar γ s) a b) Z (Pi.single y 1)) *ᵥ w) p‖ ^ 2 ≤
      4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2 / remVar γ s * ∑ p, ‖w p‖ ^ 2 ∧
    ∑ y, ∑ p, ‖((of fun a b => fderiv ℝ (fun Z'' => analyticQ (stateG' H0 E γ (Z'', s))
        (remVar γ s) a b) Z (Pi.single y 1))ᴴ *ᵥ w) p‖ ^ 2 ≤
      4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2 / remVar γ s * ∑ p, ‖w p‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := bgm_grad hH hγ hq hp hguard w
    simpa only [mulVec, dotProduct, of_apply] using h
  · have h := bgm_grad hH hγ hq hp hguard (star w)
    have hs : ∑ p, ‖(star w) p‖ ^ 2 = ∑ p, ‖w p‖ ^ 2 := by
      simp only [Pi.star_apply, norm_star]
    rw [hs] at h
    refine le_of_eq_of_le ?_ h
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
    have hsym : ∀ a b : Site l, (fun Z'' : Site l → ℝ => analyticQ (stateG' H0 E γ (Z'', s))
        (remVar γ s) b a) =
          fun Z'' : Site l → ℝ => analyticQ (stateG' H0 E γ (Z'', s)) (remVar γ s) a b := fun a b =>
      funext fun Z'' => by simp only [analyticQ, of_apply, bgm_stateG_symm hH]
    have e : ((of fun a b => fderiv ℝ (fun Z'' => analyticQ (stateG' H0 E γ (Z'', s))
        (remVar γ s) a b) Z (Pi.single y 1))ᴴ *ᵥ w) p =
        star (∑ b, fderiv ℝ (fun Z' => analyticQ (stateG' H0 E γ (Z', s)) (remVar γ s) p b) Z
          (Pi.single y 1) * (star w) b) := by
      simp only [mulVec, dotProduct, conjTranspose_apply, of_apply, star_sum, star_mul',
        Pi.star_apply, star_star]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hsym p b]
    rw [e, norm_star]

/-- The leftover terms of the gap bound, weighted by `V = d`: at most `√γ/4` once `N_g ≥ 100`
and `E₁ ≤ N_g`. -/
theorem bgm_err (g : GridNodes n) {γ x N A E1 : ℝ} {d k₀ : ℕ} (hN : 100 ≤ N)
    (hA : 0 ≤ A) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : (d : ℝ) ≤ N)
    (hγd : 1 / γ ≤ d) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N)
    (hcap : truncCap d n N (A + 4) ≤ x) (hmesh : g.mesh ≤ N ^ (-(2 * A + 10)))
    (hT : gridTime g n - gridTime g k₀ ≤ 1 + Real.log d) (hk₀ : k₀ ≤ n) (hE1N : E1 ≤ N) :
    (d : ℝ) * (Real.sqrt (γ * N ^ (-(2 * A + 10))) * N ^ A * x) +
      (d : ℝ) * ∑ k ∈ Finset.Ico k₀ n, (2 * (N ^ A * taylorErr d (g.stepVarN γ k) x) +
        ((3 * (d : ℝ) + 5) * N ^ A + E1) * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤
      Real.sqrt γ / 4 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨hE1, hE2⟩ := bgm_errBase g (by linarith) hA hγ hγ1 hd1 hdN hx hxN hcap hmesh hT hk₀
  set K := N ^ A with hKdef
  have hK1 : 1 ≤ K := Real.one_le_rpow hN1 hA
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hte : ∀ k, 0 ≤ taylorErr d (g.stepVarN γ k) x := fun k => by
    unfold taylorErr gaussTail
    have hv := (bgm_stepVar_le g hγ.le k).1
    have h1 := Real.rpow_nonneg hv (3 / 2)
    have h2 := Real.rpow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ _) (3 / 2)
    have hx0 : 0 ≤ x := by linarith
    positivity
  have hΔ : ∀ k, 0 ≤ gridTime g (k + 1) - gridTime g k ∧
      gridTime g (k + 1) - gridTime g k ≤ 1 / N ^ 10 := by
    intro k
    refine ⟨sub_nonneg.2 (bgm_time_mono g (Nat.le_succ k)), ?_⟩
    refine (bgm_step_le_mesh g k).trans (hmesh.trans ?_)
    rw [show (1 : ℝ) / N ^ 10 = N ^ (-((10 : ℕ) : ℝ)) by
      rw [Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hterm : ∀ k ∈ Finset.Ico k₀ n, 2 * (K * taylorErr d (g.stepVarN γ k) x) +
      ((3 * (d : ℝ) + 5) * K + E1) * (gridTime g (k + 1) - gridTime g k) ^ 2 ≤
      3 * (K * taylorErr d (g.stepVarN γ k) x +
        3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2) +
      N / N ^ 10 * (gridTime g (k + 1) - gridTime g k) := fun k _ => by
    obtain ⟨hΔ0, hΔ1⟩ := hΔ k
    set Δ := gridTime g (k + 1) - gridTime g k
    have h1 : Δ ^ 2 ≤ Δ / N ^ 10 := by
      rw [sq, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hΔ1 hΔ0
    have h3 : 0 ≤ K * taylorErr d (g.stepVarN γ k) x := mul_nonneg (by linarith) (hte k)
    have h5 : (3 * (d : ℝ) + 5) * K * Δ ^ 2 ≤ 9 * d * K * Δ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (sq_nonneg _)
    have h4 : E1 * Δ ^ 2 ≤ N * (Δ / N ^ 10) := mul_le_mul hE1N h1 (sq_nonneg _) hN0.le
    have e : N / N ^ 10 * Δ = N * (Δ / N ^ 10) := by ring
    rw [e]
    linarith
  have hsumΔ : ∑ k ∈ Finset.Ico k₀ n, (gridTime g (k + 1) - gridTime g k) ≤ N := by
    rw [bgm_sum_step g hk₀]
    have h3 : 1 + Real.log d ≤ d := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < d)]
    linarith
  have hsum : ∑ k ∈ Finset.Ico k₀ n, (2 * (K * taylorErr d (g.stepVarN γ k) x) +
      ((3 * (d : ℝ) + 5) * K + E1) * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤
      3 * (7 / N ^ 3) + N / N ^ 10 * N := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hE2 (by norm_num))
      (mul_le_mul_of_nonneg_left hsumΔ (by positivity))
  have hb0 : 0 ≤ 3 * (7 / N ^ 3) + N / N ^ 10 * N := by positivity
  have hd0' : (0 : ℝ) ≤ d := by linarith
  have hA1 : (d : ℝ) * (Real.sqrt (γ * N ^ (-(2 * A + 10))) * K * x) ≤ N * (1 / N ^ 4) :=
    (mul_le_mul_of_nonneg_left hE1 hd0').trans
      (mul_le_mul_of_nonneg_right hdN (by positivity))
  have hA2 : (d : ℝ) * ∑ k ∈ Finset.Ico k₀ n, (2 * (K * taylorErr d (g.stepVarN γ k) x) +
      ((3 * (d : ℝ) + 5) * K + E1) * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤
      N * (3 * (7 / N ^ 3) + N / N ^ 10 * N) :=
    (mul_le_mul_of_nonneg_left hsum hd0').trans (mul_le_mul_of_nonneg_right hdN hb0)
  have hfin : N * (1 / N ^ 4) + N * (3 * (7 / N ^ 3) + N / N ^ 10 * N) ≤ Real.sqrt γ / 4 := by
    set t := Real.sqrt N with ht
    have ht10 : 10 ≤ t := by
      rw [ht, show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN
    have htN : N = t ^ 2 := (Real.sq_sqrt hN0.le).symm
    have ht0 : 0 < t := by linarith
    have hγt : 1 / t ≤ Real.sqrt γ := by
      have h1 : 1 / N ≤ γ := by
        rw [one_div_le hN0 hγ]
        rw [one_div] at hγd
        calc 1 / γ = γ⁻¹ := one_div γ
          _ ≤ d := hγd
          _ ≤ N := hdN
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_div' 1 hN0.le, Real.sqrt_one, ← ht] at h2
    have e : N * (1 / N ^ 4) + N * (3 * (7 / N ^ 3) + N / N ^ 10 * N) =
        (t ^ 10 + 21 * t ^ 12 + t ^ 2) / t ^ 16 := by
      rw [htN]
      field_simp
      ring
    have h3 : (t ^ 10 + 21 * t ^ 12 + t ^ 2) / t ^ 16 ≤ 1 / (4 * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : t ^ 10 ≤ t ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 : t ^ 2 ≤ t ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : 23 * t ^ 12 * (4 * t) ≤ t ^ 16 := by
        have : (1000 : ℝ) ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht10 3]
        nlinarith [pow_pos ht0 13]
      nlinarith [pow_pos ht0 12, pow_pos ht0 10]
    have h4 : 1 / (4 * t) ≤ Real.sqrt γ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ ht0] at hγt
      linarith
    rw [e]
    linarith
  linarith

/-- The Azuma tail summed over the `2V²` real coordinates: `2V² · 2e^{−X} ≤ V^{−D₀}/2` once
`X ≥ N/128`, `V ≤ N` and `N^{D₀+2} e^{−N/128} < 1/8`. -/
theorem bgm_tail2 {V N D0 X : ℝ} (hV : 1 ≤ V) (hVN : V ≤ N) (hD0 : 0 < D0)
    (hN : N ^ (D0 + 2) * Real.exp (-(1 / 128) * N) < 1 / 8) (hX : N / 128 ≤ X) :
    2 * V ^ 2 * (2 * Real.exp (-X)) ≤ V ^ (-D0) / 2 := by
  have hV0 : 0 < V := by linarith
  have h1 : V ^ (D0 + 2) ≤ N ^ (D0 + 2) := Real.rpow_le_rpow hV0.le hVN (by linarith)
  have h2 : Real.exp (-X) ≤ Real.exp (-(1 / 128) * N) := Real.exp_le_exp.2 (by linarith)
  have hN0 : 0 ≤ N ^ (D0 + 2) := Real.rpow_nonneg (by linarith) _
  have h3 : V ^ (D0 + 2) * Real.exp (-X) < 1 / 8 :=
    (mul_le_mul h1 h2 (Real.exp_pos _).le hN0).trans_lt hN
  rw [show D0 + 2 = D0 + 1 + 1 by ring, Real.rpow_add_one hV0.ne',
    Real.rpow_add_one hV0.ne'] at h3
  rw [Real.rpow_neg hV0.le]
  have hw : 0 < V ^ D0 := Real.rpow_pos_of_pos hV0 _
  have he := Real.exp_pos (-X)
  have key : 2 * V ^ 2 * (2 * Real.exp (-X)) * (2 * V ^ D0) ≤ 1 := by nlinarith
  calc 2 * V ^ 2 * (2 * Real.exp (-X)) =
        (2 * V ^ 2 * (2 * Real.exp (-X)) * (2 * V ^ D0)) * ((V ^ D0)⁻¹ / 2) := by
        field_simp
    _ ≤ 1 * ((V ^ D0)⁻¹ / 2) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = (V ^ D0)⁻¹ / 2 := one_mul _


/-! ### The constants of the maximal bound -/

/-- The variance of the dilation: `6e²B + 2e²V³K²x²γ²δ ≤ 12e²B` once `B ≥ 4γ`. -/
theorem bgm_sigma {V Ng K δ x γ Bg : ℝ} (hN : 100 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (hxN : x ^ 2 ≤ Ng) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKδ : K ^ 2 * δ = 1 / Ng ^ 10)
    (hBg : 4 * γ ≤ Bg) :
    6 * Real.exp 2 * Bg + 2 * Real.exp 2 * V ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤
      12 * Real.exp 2 * Bg := by
  have hNpos : 0 < Ng := by linarith
  have hγ2 : γ ^ 2 ≤ γ := by nlinarith
  have h1 : V ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ γ := by
    have e : V ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ = V ^ 3 * x ^ 2 * γ ^ 2 * (K ^ 2 * δ) := by ring
    rw [e, hKδ]
    have h5 : V ^ 3 * x ^ 2 ≤ Ng ^ 3 * Ng :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hVN 3) hxN (sq_nonneg _) (by positivity)
    have h6 : Ng ^ 3 * Ng * (1 / Ng ^ 10) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      have h7 : Ng ^ 3 * Ng = Ng ^ 4 := by ring
      rw [h7]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    calc V ^ 3 * x ^ 2 * γ ^ 2 * (1 / Ng ^ 10) = (V ^ 3 * x ^ 2) * (1 / Ng ^ 10) * γ ^ 2 := by
          ring
      _ ≤ (Ng ^ 3 * Ng) * (1 / Ng ^ 10) * γ := mul_le_mul (mul_le_mul_of_nonneg_right h5
          (by positivity)) hγ2 (sq_nonneg _) (by positivity)
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right h6 hγ.le
      _ = γ := one_mul _
  have he := Real.exp_pos 2
  have e : 2 * Real.exp 2 * V ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ =
      2 * Real.exp 2 * (V ^ 3 * K ^ 2 * x ^ 2 * γ ^ 2 * δ) := by ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 2)
  have := mul_le_mul_of_nonneg_left hBg (by positivity : (0 : ℝ) ≤ Real.exp 2)
  nlinarith

/-- The Azuma exponent: `N/128 ≤ r_A²/(2(2K²x⁴γ²δ + 2η²))` for `r_A = √γ/(16V)`,
`η = √γ/N⁴`. -/
theorem bgm_az {V Ng K δ x γ : ℝ} (hN : 100 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (hxN : x ^ 2 ≤ Ng) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKδ : K ^ 2 * δ = 1 / Ng ^ 10)
    (hδ : 0 ≤ δ) :
    Ng / 128 ≤ (Real.sqrt γ / (16 * V)) ^ 2 /
      (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * (Real.sqrt γ / Ng ^ 4) ^ 2)) := by
  have hNpos : 0 < Ng := by linarith
  have hV0 : 0 < V := by linarith
  have hγ2 : γ ^ 2 ≤ γ := by nlinarith
  have hη2 : (Real.sqrt γ / Ng ^ 4) ^ 2 = γ / Ng ^ 8 := by
    rw [div_pow, Real.sq_sqrt hγ.le]
    ring
  have hx4 : x ^ 4 ≤ Ng ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg x) hxN 2
    rw [← pow_mul] at this
    exact this
  have hKx : K ^ 2 * x ^ 4 * γ ^ 2 * δ ≤ γ / Ng ^ 8 := by
    have e : K ^ 2 * x ^ 4 * γ ^ 2 * δ = x ^ 4 * γ ^ 2 * (K ^ 2 * δ) := by ring
    rw [e, hKδ]
    calc x ^ 4 * γ ^ 2 * (1 / Ng ^ 10) ≤ Ng ^ 2 * γ * (1 / Ng ^ 10) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx4 hγ2 (sq_nonneg _) (by positivity))
            (by positivity)
      _ = γ / Ng ^ 8 := by field_simp
  have hden : 0 < 2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * (Real.sqrt γ / Ng ^ 4) ^ 2) := by
    have h2 : 0 ≤ K ^ 2 * x ^ 4 * γ ^ 2 * δ := by positivity
    rw [hη2]
    have : 0 < γ / Ng ^ 8 := by positivity
    linarith
  rw [div_le_div_iff₀ (by norm_num) hden]
  have hrA2 : (Real.sqrt γ / (16 * V)) ^ 2 = γ / (256 * V ^ 2) := by
    rw [div_pow, Real.sq_sqrt hγ.le]
    ring
  have h1 : Ng * (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * (Real.sqrt γ / Ng ^ 4) ^ 2)) ≤
      8 * γ / Ng ^ 7 := by
    rw [hη2]
    have : Ng * (2 * (2 * (γ / Ng ^ 8) + 2 * (γ / Ng ^ 8))) = 8 * γ / Ng ^ 7 := by
      field_simp
      ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left (by linarith) hNpos.le
  have h2 : 8 * γ / Ng ^ 7 ≤ (Real.sqrt γ / (16 * V)) ^ 2 * 128 := by
    rw [hrA2, div_le_iff₀ (by positivity)]
    have h3 : V ^ 2 ≤ Ng ^ 2 := pow_le_pow_left₀ hV0.le hVN 2
    have h4 : 16 * Ng ^ 2 ≤ Ng ^ 7 := by
      have h5 : (100 : ℝ) ^ 5 ≤ Ng ^ 5 := pow_le_pow_left₀ (by norm_num) hN 5
      have e : Ng ^ 7 = Ng ^ 5 * Ng ^ 2 := by ring
      rw [e]
      have := pow_pos hNpos 2
      nlinarith
    have e : γ / (256 * V ^ 2) * 128 * Ng ^ 7 = γ * Ng ^ 7 / (2 * V ^ 2) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have hV2 := pow_pos hV0 2
    have : 8 * γ * (2 * V ^ 2) ≤ γ * (16 * Ng ^ 2) := by nlinarith
    nlinarith
  linarith

/-- The dilation exponent: `r²/(2σ²) = (D₀ + 3)p` for `r = c_r𝒜J^{1/4}√(pγ)`,
`c_r = √(96e²(D₀+3))/(1 − q)` and `σ² = 12e²·4√J𝒜²γ/(1 − q)²`. -/
theorem bgm_rσ {q J Ac D0 γ p : ℝ} (hq : q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac)
    (hD0 : 0 < D0) (hγ : 0 < γ) (hp : 1 ≤ p) :
    -(Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) * Ac * J ^ (1 / 4 : ℝ) *
        Real.sqrt (p * γ)) ^ 2 /
      (2 * Real.sqrt (12 * Real.exp 2 * (4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2)) ^ 2) =
      -((D0 + 3) * p) := by
  have h1q : 0 < 1 - q := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ2 : (J ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt J := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le, Real.sqrt_eq_rpow]
    norm_num
  have hsJ : 0 < Real.sqrt J := Real.sqrt_pos.2 hJ0
  have hA0 : 0 < Ac := by linarith
  rw [mul_pow, mul_pow, mul_pow, hJ2, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have he := Real.exp_pos 2
  field_simp
  ring

/-- The comparison of the levels: the core level is below `e^{−τ}q₀ + (1 − e^{−τ})X +
(c_r + 1)𝒜J^{1/4}√(pγ)`. -/
theorem bgm_level {e q₀ X r V a S rA sγ cr AJ sp : ℝ}
    (hr : r = cr * AJ * sp) (hrA : V * (2 * (2 * rA)) = sγ / 4) (herr : V * a + V * S ≤ sγ / 4)
    (hs : sγ ≤ AJ * sp) (hs0 : 0 ≤ sγ) :
    e * q₀ + (1 - e) * X + r + V * a + V * (2 * (2 * rA)) + V * S ≤
      e * q₀ + (1 - e) * X + (cr + 1) * AJ * sp := by
  rw [hr]
  nlinarith

/-- The total failure probability: the dilation tail over `⌊p⌋ + 1` windows and the Azuma tail
over `2V²` coordinates sum to at most `V^{−D₀}`. -/
theorem bgm_prob {V D0 r σ Y : ℝ} (hV : 1 ≤ V) (hD0 : 0 < D0)
    (hrσ : -r ^ 2 / (2 * σ ^ 2) = -((D0 + 3) * (1 + Real.log V)))
    (h2 : 2 * V ^ 2 * (2 * Real.exp (-Y)) ≤ V ^ (-D0) / 2) :
    ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) * (2 * V * Real.exp (-r ^ 2 / (2 * σ ^ 2))) +
      2 * V ^ 2 * (2 * Real.exp (-Y)) ≤ V ^ (-D0) := by
  have t1 := bgm_tail1 hV hD0
  rw [hrσ]
  have e : ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
      (2 * V * Real.exp (-((D0 + 3) * (1 + Real.log V)))) =
      V * (2 * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
        Real.exp (-((D0 + 3) * (1 + Real.log V)))) := by ring
  rw [e]
  linarith

/-- (5.35) on the grid for `H₀ + diag Z`, `H₀` a real symmetric function of the history at `k₀`:
the analytic gap along the frozen process from `‖Q(0)‖ ≤ q₀ < q`, at every reached node. -/
theorem resp_gapMaximal' (q₀ q J Ac KV C8 D0 : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ Cs CD : ℝ, 0 < Cs ∧ 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l]
      (E γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ ω, AnalyticGap (analyticQ (stateG' (H0 ω) E γ (z₀ ω, gridTime g k₀))
        (remVar γ (gridTime g k₀))) q₀) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3 (fun Z'' => analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
            (remVar γ (gridTime g (k + 1))) a b) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' => analyticQ
            (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b)
              Z'‖ ≤ Ng ^ AF) →
      (∀ ω k a b, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ‖analyticQ (stateG' (H0 ω) E γ (Z, gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a
              b -
            analyticQ (stateG' (H0 ω) E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => analyticQ (stateG' (H0 ω) E γ (Z, s)) (remVar γ s) a b)
                (gridTime g k)‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).re) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).re) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).im) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' (H0 ω) E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      gridMeasure P {ω | ∃ j : ℕ, k₀ + j ≤ n ∧
        (frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω
          j).1 = true ∧
        ¬ AnalyticGap (analyticQ (stateG' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω j).2,
            gridTime g (k₀ + j))) (remVar γ (gridTime g (k₀ + j))))
          (Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
            (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
              (q ^ 2 + Cs * J * Real.sqrt γ) +
            CD * Ac * J ^ (1 / 4 : ℝ) * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D0)) := by
  have hq' : 0 < q ∧ q < 1 := ⟨by linarith [hq.1, hq.2.1], hq.2.2⟩
  obtain ⟨Cs, hCs, hgf⟩ := bgm_facts q J Ac KV C8 hq' hJ
  have h1q : 0 < 1 - q := by linarith [hq.2.2]
  have hcr0 : 0 < Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) :=
    div_pos (Real.sqrt_pos.2 (by positivity)) h1q
  refine ⟨Cs, Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) + 1, hCs, by positivity,
    fun AF hAF => ?_⟩
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D0 + 2) (1 / 128) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  refine ⟨max (max N1 100) (q + q ^ 2 + Cs * J), ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 hγ hγ1 hγl hN0 hlN hmesh hx hcap hxN hz₀ hH0 hHs hT
    h0 h3 h2
  have hN100 : 100 ≤ Ng := (le_max_right _ _).trans ((le_max_left _ _).trans hN0)
  have hNt := hN1 Ng ((le_max_left _ _).trans ((le_max_left _ _).trans hN0))
  have hE1N : q + q ^ 2 + Cs * J ≤ Ng := (le_max_right _ _).trans hN0
  have hNpos : 0 < Ng := by linarith
  by_cases hk₀ : k₀ ≤ n
  swap
  · refine le_trans (measure_mono (μ := gridMeasure P) (t := ∅) ?_) (by simp)
    rintro ω ⟨j, hjn, -⟩
    omega
  have hcV : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := bgm_card
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by nlinarith
  have hd1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hK0 : 0 ≤ Ng ^ AF := Real.rpow_nonneg hNpos.le _
  have hKδ : (Ng ^ AF) ^ 2 * Ng ^ (-(2 * AF + 10)) = 1 / Ng ^ 10 := bgm_Kδ hNpos
  have hδ0 : 0 ≤ Ng ^ (-(2 * AF + 10)) := Real.rpow_nonneg hNpos.le _
  have hδ1 : Ng ^ (-(2 * AF + 10)) ≤ 1 / 2 := by
    have hK1 : 1 ≤ Ng ^ AF := Real.one_le_rpow (by linarith) hAF
    have h1 : Ng ^ (-(2 * AF + 10)) ≤ (Ng ^ AF) ^ 2 * Ng ^ (-(2 * AF + 10)) :=
      le_mul_of_one_le_left hδ0 (one_le_pow₀ hK1)
    have hN10 : 1 / Ng ^ 10 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ Ng ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hN100 10)
      linarith
    linarith
  have hp1 : 1 ≤ 1 + Real.log ((l : ℝ) ^ 2) := by have := Real.log_nonneg hV1; linarith
  have hsJ : 1 ≤ Real.sqrt J := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hJ
  have hJ4 : 1 ≤ J ^ (1 / 4 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hsγ : Real.sqrt γ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hγ1
  have hγ0 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hBgγ : 4 * γ ≤ 4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2 := by
    have h1q1 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hq'.1, hq'.2]
    rw [le_div_iff₀ (by positivity)]
    have hA2 : 1 ≤ Ac ^ 2 := one_le_pow₀ hA
    have h1 : 1 ≤ Real.sqrt J * Ac ^ 2 := one_le_mul_of_one_le_of_one_le hsJ hA2
    have h4 : 0 ≤ 4 * γ := by positivity
    calc 4 * γ * (1 - q) ^ 2 ≤ 4 * γ * 1 := mul_le_mul_of_nonneg_left h1q1 h4
      _ ≤ 4 * γ * (Real.sqrt J * Ac ^ 2) := mul_le_mul_of_nonneg_left h1 h4
      _ = 4 * Real.sqrt J * Ac ^ 2 * γ := by ring
  have hσ2 : Real.sqrt (12 * Real.exp 2 * (4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2)) ^ 2 =
      12 * Real.exp 2 * (4 * Real.sqrt J * Ac ^ 2 * γ / (1 - q) ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hσ2' := bgm_sigma hN100 hV1 hlN hxN hγ hγ1 hKδ hBgγ
  rw [← hcV, ← hσ2] at hσ2'
  have hr0 : 0 < Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) * Ac * J ^ (1 / 4 : ℝ) *
      Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) := by
    have : 0 < Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) := Real.sqrt_pos.2 (by positivity)
    have : 0 < Ac := by linarith
    positivity
  have hX0 : 0 ≤ q ^ 2 + Cs * J * Real.sqrt γ := by positivity
  have hE10 : 0 ≤ q + q ^ 2 + Cs * J := by
    have : 0 ≤ Cs * J := by positivity
    nlinarith [hq'.1]
  have hEd0 : 0 ≤ (3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF +
      (q + q ^ 2 + Cs * J) := by positivity
  -- the core
  have hcore := bgm_core (Θ := {H : Matrix (Site l) (Site l) ℂ // RealSym H}) P g hγ
    (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (k : ℕ) =>
      respGuardSet' t.1 E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k)
    (fun k => bgm_guard_measurable hγ ⟨hq'.1.le, hq'.2⟩ g k) hx hk₀
    (fun ω => (⟨H0 ω, hHs ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}))
    hH0.subtype_mk z₀ hz₀
    (fun t k Z => analyticQ (stateG' t.1 E γ (Z, gridTime g k)) (remVar γ (gridTime g k)))
    (fun k a b => bgm_Q_meas hγ _ a b) hK0 hmesh hδ1 (by positivity) hr0
    (by positivity : 0 < Real.sqrt γ / (16 * (l : ℝ) ^ 2))
    (Real.sqrt_pos.2 (by positivity)) (by positivity : 0 < Real.sqrt γ / Ng ^ 4) hq.1 hX0 hEd0
    hσ2' hT h0 (fun ω k a b Z hZ Z' hZ' => h3 ω k a b Z hZ Z' hZ')
    (fun ω k Z hZ => by
      obtain ⟨hp, hguard, -⟩ := id hZ
      have hW := hgf l (H0 ω) (hHs ω) E γ Z (gridTime g k) hγ hγ1 hp hguard
      refine ⟨_, hW, fun a b => ?_⟩
      have hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1 :=
        ((bgm_step_le_mesh g k).trans hmesh).trans (by linarith)
      have h3Z := h3 ω k a b Z hZ Z (Metric.mem_closedBall_self (by positivity))
      refine (bgm_step (hHs ω) hγ hγ1 g k hp hK0 hq'.1.le hX0 hguard.1 hW hΔ1 a b
        ⟨h3Z.1.of_le (by norm_num), h3Z.2 2 (by simp)⟩ (h2 ω k a b Z hZ)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : Cs * J * Real.sqrt γ ≤ Cs * J := by
        have := mul_le_mul_of_nonneg_left hsγ (by positivity : 0 ≤ Cs * J)
        linarith
      linarith)
    (fun ω k Z hZ w => by
      obtain ⟨hp, hguard, -⟩ := hZ
      exact bgm_hgrad (hHs ω) hγ hq' hp hguard w)
  -- the leftover terms
  have herr := bgm_err g hN100 hAF hγ hγ1 hd1 (by rw [hcV]; exact hlN)
    (by rw [hcV]; exact hγl) hx hxN hcap hmesh (by rw [hcV]; exact hT) hk₀ hE1N
  refine (measure_mono (μ := gridMeasure P) ?_).trans (hcore.trans ?_)
  · rintro ω ⟨j, hjn, halive, hng⟩
    refine ⟨j, hjn, halive, fun hg => hng ?_⟩
    have hτ : 0 ≤ gridTime g (k₀ + j) - gridTime g k₀ :=
      sub_nonneg.2 (bgm_time_mono g (Nat.le_add_right k₀ j))
    have he1 : Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have hx0 : 0 ≤ x := by linarith
    have hsum0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n,
        (2 * (Ng ^ AF * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
          ((3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF + (q + q ^ 2 + Cs * J)) *
            (gridTime g (k + 1) - gridTime g k) ^ 2) := by
      refine Finset.sum_nonneg fun k _ => ?_
      have hv := (bgm_stepVar_le g hγ.le k).1
      have hte : 0 ≤ taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x := by
        unfold taylorErr gaussTail
        have h1 := Real.rpow_nonneg hv (3 / 2)
        have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Site l)) : (0 : ℝ) ≤ _)
          (3 / 2)
        positivity
      positivity
    have hlev0 : 0 ≤ Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀)) * q₀ +
        (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
          (q ^ 2 + Cs * J * Real.sqrt γ) +
        Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) * Ac * J ^ (1 / 4 : ℝ) *
          Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) +
        (Fintype.card (Site l) : ℝ) * (Real.sqrt (γ * Ng ^ (-(2 * AF + 10))) * Ng ^ AF * x) +
        (Fintype.card (Site l) : ℝ) * (2 * (2 * (Real.sqrt γ / (16 * (l : ℝ) ^ 2)))) +
        (Fintype.card (Site l) : ℝ) * ∑ k ∈ Finset.Ico k₀ n,
          (2 * (Ng ^ AF * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x) +
            ((3 * ((Fintype.card (Site l) : ℕ) : ℝ) + 5) * Ng ^ AF + (q + q ^ 2 + Cs * J)) *
              (gridTime g (k + 1) - gridTime g k) ^ 2) := by
      have : 0 ≤ (1 - Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) *
          (q ^ 2 + Cs * J * Real.sqrt γ) := mul_nonneg (by linarith) hX0
      have := hq.1
      positivity
    refine bgm_gap_mono hlev0 ?_ hg
    have hVrA : (Fintype.card (Site l) : ℝ) * (2 * (2 * (Real.sqrt γ / (16 * (l : ℝ) ^ 2)))) =
        Real.sqrt γ / 4 := by
      rw [hcV]
      field_simp
      ring
    have hpγ : Real.sqrt γ ≤ Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ.le hp1)
    have hfin : Real.sqrt γ ≤ Ac * J ^ (1 / 4 : ℝ) *
        Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ) := by
      have h1 : 1 ≤ Ac * J ^ (1 / 4 : ℝ) := one_le_mul_of_one_le_of_one_le hA hJ4
      have := mul_le_mul h1 hpγ hγ0.le (by positivity)
      linarith
    have hlev := bgm_level (e := Real.exp (-(gridTime g (k₀ + j) - gridTime g k₀))) (q₀ := q₀)
      (X := q ^ 2 + Cs * J * Real.sqrt γ)
      (r := Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q) * Ac * J ^ (1 / 4 : ℝ) *
        Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ))
      (cr := Real.sqrt (96 * Real.exp 2 * (D0 + 3)) / (1 - q)) (AJ := Ac * J ^ (1 / 4 : ℝ))
      (sp := Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * γ)) (by ring) hVrA herr hfin hγ0.le
    refine hlev.trans (le_of_eq ?_)
    ring
  -- the probabilities
  have hrσ := bgm_rσ hq'.2 hJ hA hD0 hγ hp1
  have hAz := bgm_az hN100 hV1 hlN hxN hγ hγ1 hKδ hδ0
  have t2 := bgm_tail2 hV1 hlN hD0 hNt hAz
  have hP := bgm_prob hV1 hD0 hrσ t2
  rw [← neg_div] at hP
  rw [hcV, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hP

end Anderson2D.Flow
