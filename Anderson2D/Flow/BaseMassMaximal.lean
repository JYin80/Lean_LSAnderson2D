module

public import Anderson2D.Flow.BaseContinuation
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Flow.MassMaximal

/-!
# The mass field along the frozen process for a general base matrix

The maximal bound (5.34) for the logarithm of the mass field `Im ν_a` along the frozen process
for `H₀ + diag Z`, with `H₀` a real symmetric function of the history at the start node.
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
private theorem bmm_forall_measurable {α X : Type*} [MeasurableSpace α] [TopologicalSpace X]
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
private theorem bmm_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem bmm_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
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
private theorem bmm_guard_measurable0 {E γ q J Ac KV KI V : ℝ} {kI : ℕ} (hγ : 0 < γ)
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
    refine bmm_forall_measurable _ _ (fun x => ?_) (fun x => measurable_const)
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
    refine bmm_forall_measurable _ _ (fun x => ?_) (fun x => ?_) (fun Z => ?_) (fun Z => ?_)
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
private theorem bmm_guard_measurable {E γ q J Ac KV KI V : ℝ} {kI : ℕ} (hγ : 0 < γ)
    (hq : 0 ≤ q ∧ q < 1) (g : GridNodes n) (k : ℕ) :
    MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ respGuardSet' p.1.1 E γ q J Ac KV KI V kI g k} := by
  simp only [respGuardSet', Set.mem_ofPred_eq]
  exact bmm_guard_measurable0 hγ hq (gridTime g k)


/-! ### The guard bounds on `log Im ν_a` -/

/-- The derivative of a real function read as a complex one. -/
private theorem bmm_fderiv_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {Z : X} (hg : DifferentiableAt ℝ g Z) (v : X) :
    fderiv ℝ (fun Z' => ((g Z' : ℝ) : ℂ)) Z v = ((fderiv ℝ g Z v : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := g Z)).comp Z hg.hasFDerivAt
  have e : (fun Z' => ((g Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [e, h.fderiv]
  rfl

/-- The second derivative of a real function read as a complex one. -/
private theorem bmm_iter_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {Z : X} (hg : ContDiffAt ℝ 2 g Z) (m : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun Z' => ((g Z' : ℝ) : ℂ)) Z m =
      ((iteratedFDeriv ℝ 2 g Z m : ℝ) : ℂ) := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left Complex.ofRealCLM hg (i := 2) le_rfl
  have e : (fun Z' => ((g Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [e, h]
  rfl


/-- `log y_a` is smooth at a state of the domain for `H₀ + diag Z`, `H₀` real symmetric. -/
private theorem bmm_logY_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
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

/-- At a state of the guard for `H₀ + diag Z`, `H₀` real symmetric, `|∂_c log y_a|²` sums to at
most `Jγ/((1 − q)²β)` and the generator of `log y_a` is at most `C J √γ` (from (5.13), (5.14)
and (5.33)). -/
private theorem bmm_guard_facts (q J Ac KV C8 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ), RealSym H0 →
      ∀ (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ) (a : Site l),
      0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV C8 8 →
      (∑ c, (fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z
        (Pi.single c 1)) ^ 2 ≤ J * γ / ((1 - q) ^ 2 * remVar γ s)) ∧
      |deriv (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s + remVar γ s / 2 *
          laplacianAt (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z| ≤
        Cs * J * Real.sqrt γ := by
  obtain ⟨Cs₀, hCs₀, hsup⟩ := resp_supNorm q KV C8 ⟨hq.1.le, hq.2⟩
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨Cs₀ + 1 / (2 * (1 - q) ^ 2), by positivity, ?_⟩
  intro l _ H0 hH E γ Z s a hγ hγ1 hp hguard
  set p : (Site l → ℝ) × ℝ := (Z, s) with hpdef
  set d := stateData' H0 E γ p with hd
  have hp' := hp
  obtain ⟨ν, q', hν⟩ := hp'
  have hrf : rootField' H0 E γ p = ν := (rootField_eq' hH hν hγ).2
  have hβ : d.β = remVar γ s := rfl
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hνd : IsPositiveRoot (respHam' H0 Z) E d.β d.ν := by
    change IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hG : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := rfl
  obtain ⟨-, t₁, t₂, ht₂, ht, hv, -⟩ :=
    hsup l (respHam' H0 Z) E J Ac d (bmm_herm hH Z) (bmm_real hH Z) hβ0 hm0 hJ hνd hG hguard
  obtain ⟨-, -, hwu, -⟩ := resp_white (bmm_herm hH Z) (bmm_real hH Z) d hm0 hβ0 hνd hG
    ⟨hq.1.le, hq.2⟩ hguard.1
  -- the white bound with `J₀ ≤ J`
  have hJ0 : ∑ b, d.mass b * d.D a b ^ 2 ≤ J := by
    refine le_trans ?_ hguard.2.1
    have hle := le_ciSup (Finite.bddAbove_range fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) *
      d.D a b ^ 2) a
    simpa [RespData.J] using hle
  have hu : ∑ j, ‖d.u j a‖ ^ 2 ≤ J * γ / (1 - q) ^ 2 := by
    refine (hwu a).trans ?_
    rw [hm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (∑ b, d.mass b * d.D a b ^ 2) * (1 - q) ^ 2 ≤ J * (1 - q) ^ 2 :=
      mul_le_mul_of_nonneg_right hJ0 (sq_nonneg _)
    field_simp
    nlinarith
  have hf := bmm_logY_smooth hH hγ hp a
  have hgZ : ContDiffAt ℝ 2 (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z :=
    hf.comp Z (contDiff_id.prodMk contDiff_const).contDiffAt
  have hφ : DifferentiableAt ℝ (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s :=
    (hf.differentiableAt (by norm_num)).comp s
      ((differentiable_const _).prodMk differentiable_id).differentiableAt
  -- the noise coefficients: `√β ∂_c log y_a = Im u(c)_a`
  have hnoise : ∀ c, Real.sqrt d.β *
      fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z (Pi.single c 1) =
        (d.u c a).im := fun c => by
    have h := (logY_response' hH hγ hp c a).1
    simp only [noiseCoef] at h
    rw [bmm_fderiv_ofReal (hgZ.differentiableAt (by norm_num))] at h
    exact_mod_cast h
  -- the generator: `∂_s log y_a + (β/2) Δ log y_a = Im v_a − ½ ∑ (Im u)²`
  have hgen : deriv (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s + remVar γ s / 2 *
      laplacianAt (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z =
        (d.v a).im - (∑ i, (d.u i a).im ^ 2) / 2 := by
    have h := (logY_response' hH hγ hp a a).2.1
    simp only [gen, show p.2 = s from rfl, show p.1 = Z from rfl] at h
    rw [(hφ.hasDerivAt.ofReal_comp).deriv] at h
    simp only [bmm_iter_ofReal hgZ] at h
    unfold laplacianAt
    norm_cast at h
    convert h using 6
    congr!
  refine ⟨?_, ?_⟩
  · have hterm : ∀ c, (fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z
        (Pi.single c 1)) ^ 2 ≤ ‖d.u c a‖ ^ 2 / d.β := fun c => by
      rw [le_div_iff₀ hβ0]
      have h1 := hnoise c
      have h2 : (d.u c a).im ^ 2 ≤ ‖d.u c a‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      have h3 : (Real.sqrt d.β) ^ 2 = d.β := Real.sq_sqrt hβ0.le
      have h4 : (d.u c a).im ^ 2 =
          d.β * (fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z
            (Pi.single c 1)) ^ 2 := by
        rw [← h1, mul_pow, h3]
      linarith
    refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
    rw [← Finset.sum_div, ← hβ, ← div_div]
    exact div_le_div_of_nonneg_right hu hβ0.le
  · rw [hgen]
    have hv1 : |(d.v a).im| ≤ Cs₀ * J * Real.sqrt γ := by
      refine (Complex.abs_im_le_norm _).trans ((hv a).trans ?_)
      have : Cs₀ * J / Real.sqrt d.m = Cs₀ * J * Real.sqrt γ := by
        rw [hm, one_div, Real.sqrt_inv, div_inv_eq_mul]
      linarith
    have hu2 : ∑ i, (d.u i a).im ^ 2 ≤ J * γ / (1 - q) ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hu
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have hu0 : 0 ≤ ∑ i, (d.u i a).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hγs : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith)
    have hJγ : J * γ / (1 - q) ^ 2 ≤ J * Real.sqrt γ / (1 - q) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγs (by linarith)) (sq_nonneg _)
    have e : (Cs₀ + 1 / (2 * (1 - q) ^ 2)) * J * Real.sqrt γ =
        Cs₀ * J * Real.sqrt γ + J * Real.sqrt γ / (1 - q) ^ 2 / 2 := by
      field_simp
    rw [e, abs_le]
    constructor <;> linarith [abs_le.1 hv1]


/-! ### Node times and step variances -/

section Times


/-- Node times are monotone on `ℕ`. -/
private theorem bmm_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ hab =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

/-- Node times are strictly increasing up to the last node. -/
private theorem bmm_time_lt (g : GridNodes n) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    gridTime g a < gridTime g b := by
  refine g.strictMono (Fin.mk_lt_mk.2 ?_)
  rw [min_eq_left (hab.le.trans hb), min_eq_left hb]
  exact hab

/-- Node times are nonnegative. -/
private theorem bmm_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := bmm_time_mono g (Nat.zero_le k)
  have h0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  linarith

/-- The step variance is the drop of `β = γ e^{−s}` over the step, on all of `ℕ`. -/
private theorem bmm_stepVar_eq (g : GridNodes n) (γ : ℝ) (k : ℕ) :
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
private theorem bmm_step_le_mesh (g : GridNodes n) (k : ℕ) :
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
private theorem bmm_stepVar_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := by
  rw [bmm_stepVar_eq]
  have hmono := bmm_time_mono g (Nat.le_succ k)
  have h0 := bmm_time_nonneg g k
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
private theorem bmm_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (gridTime g (k + 1) - gridTime g k) = gridTime g b - gridTime g a :=
  Finset.sum_Ico_sub (gridTime g) hab

/-- `Σ_{k ∈ [a, b)} v_k ≤ γ`. -/
private theorem bmm_sum_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k ≤ γ := by
  have e : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k =
      (-remVar γ (gridTime g b)) - (-remVar γ (gridTime g a)) := by
    rw [← Finset.sum_Ico_sub (fun k => -remVar γ (gridTime g k)) hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bmm_stepVar_eq]
    ring
  rw [e]
  have h1 : 0 ≤ remVar γ (gridTime g b) := mul_nonneg hγ (Real.exp_pos _).le
  have h2 : remVar γ (gridTime g a) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (bmm_time_nonneg g a))
    nlinarith
  linarith

/-- `v_k / β_{k+1} ≤ 3 (s_{k+1} − s_k)` for steps of length at most `1/2`. -/
private theorem bmm_stepVar_div (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (h1 : gridTime g (k + 1) - gridTime g k ≤ 1 / 2) :
    g.stepVarN γ k / remVar γ (gridTime g (k + 1)) ≤ 3 * (gridTime g (k + 1) - gridTime g k) := by
  have hβ : 0 < remVar γ (gridTime g (k + 1)) := mul_pos hγ (Real.exp_pos _)
  rw [div_le_iff₀ hβ, bmm_stepVar_eq]
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have hmono : s ≤ s' := bmm_time_mono g (Nat.le_succ k)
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

/-- The block bound: if the partial sums of `L` restarted at the block starts `u_t` (the last node
at time `≤ s_{k₀} + t`) stay below `r` on every block `t ≤ ⌊T⌋`, then every window sum from a
node `I₁ ≥ k₀` to a node `J₁ ≤ n` is at most `(3 + s_{J₁} − s_{I₁}) r`. -/
private theorem bmm_blocks (g : GridNodes n) {k₀ : ℕ} (hk₀ : k₀ ≤ n) {T r : ℝ}
    (hT : gridTime g n - gridTime g k₀ ≤ T) (L : ℕ → ℝ)
    (hL : ∀ t < ⌊T⌋₊ + 1, ∀ k,
      Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + t) n ≤ k →
      k ≤ Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + (t + 1 : ℕ)) n →
      |∑ j ∈ Finset.Ico (Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + t) n) k,
        L j| < r)
    {I₁ J₁ : ℕ} (hI : k₀ ≤ I₁) (hIJ : I₁ ≤ J₁) (hJ : J₁ ≤ n) :
    |∑ j ∈ Finset.Ico I₁ J₁, L j| ≤ (3 + (gridTime g J₁ - gridTime g I₁)) * r := by
  set u : ℕ → ℕ := fun t => Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + t) n
    with hu
  have hmono : Monotone u := fun a b hab => Nat.findGreatest_mono_left
    (fun k hk => le_trans hk (by gcongr)) n
  have hP0 : ∀ t : ℕ, gridTime g k₀ ≤ gridTime g k₀ + t := fun t => by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  -- the block of a node
  have hblk : ∀ k, k₀ ≤ k → k ≤ n →
      u ⌊gridTime g k - gridTime g k₀⌋₊ ≤ k ∧ k ≤ u (⌊gridTime g k - gridTime g k₀⌋₊ + 1) ∧
        ⌊gridTime g k - gridTime g k₀⌋₊ < ⌊T⌋₊ + 1 := by
    intro k hk hkn
    set b := ⌊gridTime g k - gridTime g k₀⌋₊
    have hd : 0 ≤ gridTime g k - gridTime g k₀ := sub_nonneg.2 (bmm_time_mono g hk)
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      have hlt := not_le.1 hlt
      have hspec : gridTime g (u b) ≤ gridTime g k₀ + b :=
        Nat.findGreatest_spec (P := fun k => gridTime g k ≤ gridTime g k₀ + b) hk₀ (hP0 b)
      have hle : u b ≤ n := Nat.findGreatest_le n
      have h1 := bmm_time_lt g hlt hle
      have h2 : (b : ℝ) ≤ gridTime g k - gridTime g k₀ := Nat.floor_le hd
      linarith
    · refine Nat.le_findGreatest hkn ?_
      have h2 := Nat.lt_floor_add_one (gridTime g k - gridTime g k₀)
      push_cast
      linarith
    · refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      linarith [bmm_time_mono g hkn]
  obtain ⟨hI1, hI2, hI3⟩ := hblk I₁ hI (hIJ.trans hJ)
  obtain ⟨hJ1, hJ2, hJ3⟩ := hblk J₁ (hI.trans hIJ) hJ
  set bI := ⌊gridTime g I₁ - gridTime g k₀⌋₊
  set bJ := ⌊gridTime g J₁ - gridTime g k₀⌋₊
  have hdI : 0 ≤ gridTime g I₁ - gridTime g k₀ := sub_nonneg.2 (bmm_time_mono g hI)
  have hdJ : 0 ≤ gridTime g J₁ - gridTime g k₀ := sub_nonneg.2 (bmm_time_mono g (hI.trans hIJ))
  have hbIJ : bI ≤ bJ := Nat.floor_le_floor (by linarith [bmm_time_mono g hIJ])
  have hcount : ((bJ - bI : ℕ) : ℝ) ≤ gridTime g J₁ - gridTime g I₁ + 1 := by
    rw [Nat.cast_sub hbIJ]
    have h1 : (bJ : ℝ) ≤ gridTime g J₁ - gridTime g k₀ := Nat.floor_le hdJ
    have h2 := Nat.lt_floor_add_one (gridTime g I₁ - gridTime g k₀)
    linarith
  -- prefix sums
  set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, L j with hS
  have hIco : ∀ a b, a ≤ b → ∑ j ∈ Finset.Ico a b, L j = S b - S a := fun a b hab =>
    Finset.sum_Ico_eq_sub _ hab
  have hsplit : ∑ j ∈ Finset.Ico I₁ J₁, L j =
      (∑ j ∈ Finset.Ico (u bJ) J₁, L j) - (∑ j ∈ Finset.Ico (u bI) I₁, L j) +
        ∑ t ∈ Finset.Ico bI bJ, ∑ j ∈ Finset.Ico (u t) (u (t + 1)), L j := by
    rw [hIco _ _ hIJ, hIco _ _ hJ1, hIco _ _ hI1,
      Finset.sum_congr rfl fun t _ => hIco _ _ (hmono (Nat.le_succ t)),
      Finset.sum_Ico_sub (fun t => S (u t)) hbIJ]
    ring
  rw [hsplit]
  have hblock : ∀ t ∈ Finset.Ico bI bJ,
      |∑ j ∈ Finset.Ico (u t) (u (t + 1)), L j| ≤ r := fun t ht => by
    have ht' := Finset.mem_Ico.1 ht
    exact (hL t (by omega) (u (t + 1)) (hmono (Nat.le_succ t)) le_rfl).le
  have h1 : |∑ j ∈ Finset.Ico (u bJ) J₁, L j| ≤ r := (hL bJ hJ3 J₁ hJ1 hJ2).le
  have h2 : |∑ j ∈ Finset.Ico (u bI) I₁, L j| ≤ r := (hL bI hI3 I₁ hI1 hI2).le
  have h3 : |∑ t ∈ Finset.Ico bI bJ, ∑ j ∈ Finset.Ico (u t) (u (t + 1)), L j| ≤
      (bJ - bI : ℕ) * r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hblock).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hr : 0 ≤ r := (abs_nonneg _).trans h1
  calc |(∑ j ∈ Finset.Ico (u bJ) J₁, L j) - (∑ j ∈ Finset.Ico (u bI) I₁, L j) +
        ∑ t ∈ Finset.Ico bI bJ, ∑ j ∈ Finset.Ico (u t) (u (t + 1)), L j|
      ≤ r + r + (bJ - bI : ℕ) * r := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
    _ ≤ (3 + (gridTime g J₁ - gridTime g I₁)) * r := by
        nlinarith [mul_le_mul_of_nonneg_right hcount hr]

end Times

/-! ### The frozen process and the box indicator -/

section Frozen

variable {ι : Type} [Fintype ι] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem bmm_succ (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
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
private theorem bmm_move (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)) := by
  rw [bmm_succ, ite_eq_left ⟨hact.1, hact.2, hbox⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the frozen process stays and dies. -/
private theorem bmm_stay (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (false, (frozenSeq g γ G x k₀ z₀ ω m).2) := by
  rw [bmm_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at `j`: every earlier step was active with a bounded draw. -/
private theorem bmm_alive (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (j : ℕ)
    (h : (frozenSeq g γ G x k₀ z₀ ω j).1 = true) :
    ∀ t < j, frozenActive g γ G x k₀ z₀ t ω ∧ ∀ y, |drawAt ω (k₀ + t) y| ≤ x := by
  induction j with
  | zero => intro t ht; omega
  | succ j ih =>
    have hj : frozenActive g γ G x k₀ z₀ j ω ∧ ∀ y, |drawAt ω (k₀ + j) y| ≤ x := by
      by_contra hc
      rw [bmm_stay g γ G x k₀ z₀ ω j hc] at h
      exact Bool.false_ne_true h
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact ih hj.1.1 t ht
    · exact ht ▸ hj

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem bmm_drawAt_meas (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The box indicator is Borel. -/
private theorem bmm_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
private theorem bmm_integral_boxInd (x : ℝ) (y : ι) :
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
private theorem bmm_lin_condExp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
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
      refine (((bmm_boxInd_meas x).comp measurable_snd).mul_const c).mul ?_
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
        ((bmm_boxInd_meas x).mul (measurable_pi_apply y)).aestronglyMeasurable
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
      rw [integral_const_mul, bmm_integral_boxInd, mul_zero]
  · have e : (fun ω : GridSpace ι n Ωs => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => boxInd x (drawAt ω k) * c * 0 := funext fun ω => by
      simp [drawAt, dite_eq_right h]
    rw [e]
    simp only [mul_zero]
    rw [show (fun _ : GridSpace ι n Ωs => (0 : ℝ)) = 0 from rfl, condExp_zero]



omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the value of the frozen process. -/
private theorem bmm_move2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) := by
  rw [bmm_move g γ G x k₀ z₀ ω m hact hbox]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the value of the frozen process stays. -/
private theorem bmm_stay2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 := by
  rw [bmm_stay g γ G x k₀ z₀ ω m h]

/-- A draw in the box of half-width `x`, scaled by `√v`, has sup norm at most `√v · x`. -/
private theorem bmm_norm_le (v : ℝ) {x : ℝ} (hx : 0 ≤ x) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- The segment from `b` to `b + √v • w`, with `w` in the box, stays in the closed ball of radius
`√v · x`. -/
private theorem bmm_mem_ball (b : ι → ℝ) (v : ℝ) {x u : ℝ} (hx : 0 ≤ x)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    b + u • (Real.sqrt v • w) ∈ Metric.closedBall b (Real.sqrt v * x) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (bmm_norm_le v hx hw)

/-- Mean value bound: on a closed ball inside `U` where `‖DF‖ ≤ K`, `|F(y) − F(b)| ≤ K r`. -/
private theorem bmm_incr_le {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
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
private theorem bmm_meas2 {α Θ X : Type*} {mα : MeasurableSpace α} [MeasurableSpace Θ]
    [MeasurableSpace X] {F : Θ → X → ℝ} (hF : Measurable fun p : Θ × X => F p.1 p.2)
    {a : α → Θ} {b : α → X} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => F (a x) (b x) :=
  hF.comp (ha.prodMk hb)

open scoped Classical in
/-- The frozen process whose guard depends on the history through a parameter `θ` measurable
for the past at the start node is adapted, and its active events are predictable. -/
private theorem bmm_adapted {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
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
        bmm_drawAt_meas (k₀ + m)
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
        rw [bmm_succ]
        split_ifs <;> rfl
      have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
        rw [bmm_succ]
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
private theorem bmm_cond {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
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
  have hFt : ∀ t, Measurable (F t) := fun t => bmm_meas2 hFm measurable_const measurable_id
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
      bmm_meas2 hFm (by fun_prop) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) => F q.1.2.1 q.1.2.2 :=
      bmm_meas2 hFm (by fun_prop) (by fun_prop)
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
    · have hmem := bmm_mem_ball (Z ω) v hx0 (Set.right_mem_Icc.2 zero_le_one) hw
      rw [one_smul] at hmem
      exact bmm_incr_le (hU _) (hF _) (hball ω hω) (hK ω hω) hmem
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
private theorem bmm_condMean {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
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
  have hv : 0 ≤ g.stepVarN γ (k₀ + j) := (bmm_stepVar_le g hγ.le _).1
  by_cases h : k₀ + j < n
  · obtain ⟨hZ, hA⟩ := bmm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ j
    refine bmm_cond P ⟨k₀ + j, h⟩ θ (hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl)
      (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2) hZ
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} hA (F := fun t => F t (k₀ + j + 1)) (hFm _)
      (U := fun t => U t (k₀ + j + 1)) (fun t => hU t _) (fun t => hF t _) hv hx hK0
      (fun ω hω => hball ω _ hω.2) (fun ω hω => hK ω _ hω.2) _ fun ω => ?_
    have hd : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, h⟩ := dite_eq_left h
    by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ j ω
    · rw [Set.indicator_of_mem
        (show ω ∈ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact), one_mul]
      by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
      · rw [bmm_move2 g γ (G (θ ω)) x k₀ z₀ ω j hact hbox, ite_eq_left, hd]
        exact hd ▸ hbox
      · rw [bmm_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hbox h'.2, ite_eq_right]
        exact hd ▸ hbox
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact),
        zero_mul, bmm_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hact h'.1, sub_self]
  · have hv0 : g.stepVarN γ (k₀ + j) = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have hinc : (fun ω' => F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
        F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2) = 0 := by
      funext ω'
      have hstay : (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 =
          (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2 := by
        by_cases hm : frozenActive g γ (G (θ ω')) x k₀ z₀ j ω' ∧
            ∀ y, |drawAt ω' (k₀ + j) y| ≤ x
        · rw [bmm_move2 g γ (G (θ ω')) x k₀ z₀ ω' j hm.1 hm.2, hv0, Real.sqrt_zero, zero_smul,
            add_zero]
        · exact bmm_stay2 g γ (G (θ ω')) x k₀ z₀ ω' j hm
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
private theorem bmm_fderiv_meas [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → (ι → ℝ) → ℝ)
    (hF : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) (y : ι) :
    ∃ Φ : Θ × (ι → ℝ) → ℝ, Measurable Φ ∧ ∀ t Z, DifferentiableAt ℝ (F t) Z →
      Φ (t, Z) = fderiv ℝ (F t) Z (Pi.single y 1) := by
  classical
  refine ⟨fun p => Filter.liminf (fun i : ℕ => ((i : ℝ) + 1) *
    (F p.1 (p.2 + (1 / ((i : ℝ) + 1)) • (Pi.single y 1 : ι → ℝ)) - F p.1 p.2)) Filter.atTop,
    ?_, ?_⟩
  · refine Measurable.liminf fun i => measurable_const.mul ((bmm_meas2 hF measurable_fst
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


end Frozen


/-! ### One label -/

section Label

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- A linear functional on `ι → ℝ` in coordinates. -/
private theorem bmm_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (ξ : ι → ℝ) :
    L ξ = ∑ y, L (Pi.single y 1) * ξ y := by
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : ι → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, map_smul, mul_comm]

/-- A coordinate of a linear functional is at most its norm. -/
private theorem bmm_clm_coord (L : (ι → ℝ) →L[ℝ] ℝ) (y : ι) : |L (Pi.single y 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single y 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- On a box `‖ξ‖_∞ ≤ x`, a linear functional is at most `‖L‖ x`. -/
private theorem bmm_clm_box (L : (ι → ℝ) →L[ℝ] ℝ) {ξ : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hξ : ∀ y, |ξ y| ≤ x) : |∑ y, L (Pi.single y 1) * ξ y| ≤ ‖L‖ * x := by
  rw [← bmm_clm_apply, ← Real.norm_eq_abs]
  refine (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hx).2 fun y => by rw [Real.norm_eq_abs]; exact hξ y



set_option maxHeartbeats 1000000 in
-- the proof assembles the pathwise and the probabilistic parts in one context
open scoped Classical in
/-- One label, with the guard and the observable depending on the history through a parameter
`θ` measurable for the past at the start node: the maximal bound for an observable `F_k(θ, ·)`
along the frozen process, at all pairs of reached nodes, from the one-step regularity and drift
of `F` on the guard and the gradient bound on the guard. -/
private theorem bmm_label {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    {x : ℝ} (hx : 1 ≤ x) {k₀ : ℕ} (hk₀ : k₀ ≤ n) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k₀] θ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (hz₀ : Measurable[gridPast k₀] z₀) (F : Θ → ℕ → (ι → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2) {K δ Dr Ed Bg r rA σ η T : ℝ}
    (hK : 0 ≤ K) (hδ : g.mesh ≤ δ) (hδ1 : δ ≤ 1 / 2) (hEd : 0 ≤ Ed) (hBg : 0 ≤ Bg)
    (hr : 0 < r) (hrA : 0 < rA) (hσ : 0 < σ) (hη : 0 < η)
    (hσ2 : 12 * Bg + 2 * Fintype.card ι * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ σ ^ 2)
    (hT : gridTime g n - gridTime g k₀ ≤ T)
    (h3 : ∀ ω k, ∀ Z ∈ G (θ ω) k, ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (F (θ ω) (k + 1)) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ ω) (k + 1)) Z'‖ ≤ K)
    (hdrift : ∀ ω k, ∀ Z ∈ G (θ ω) k,
      |F (θ ω) (k + 1) Z - F (θ ω) k Z +
          g.stepVarN γ k / 2 * laplacianAt (F (θ ω) (k + 1)) Z| ≤
        (gridTime g (k + 1) - gridTime g k) * Dr + Ed * (gridTime g (k + 1) - gridTime g k) ^ 2)
    (hgrad : ∀ ω k, ∀ Z ∈ G (θ ω) (k + 1),
      ∑ y, (fderiv ℝ (F (θ ω) (k + 1)) Z (Pi.single y 1)) ^ 2 ≤
        Bg / remVar γ (gridTime g (k + 1))) :
    gridMeasure P {ω | ∃ i j : ℕ, i ≤ j ∧ k₀ + j ≤ n ∧
      (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).1 = true ∧
      (3 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) * r + Real.sqrt (γ * δ) * K * x +
          2 * rA + Dr * (gridTime g (k₀ + j) - gridTime g (k₀ + i)) +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) <
        |F (θ ω) (k₀ + j) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2 -
          F (θ ω) (k₀ + i) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω i).2|} ≤
      ENNReal.ofReal (2 * ((⌊T⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) +
        ENNReal.ofReal (2 * Real.exp (-rA ^ 2 /
          (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := ι) P with hμdef
  have hx0 : 0 ≤ x := by linarith
  have hδ0 : 0 ≤ δ := (bmm_step_le_mesh g n).trans hδ |>.trans' (by
    rw [sub_nonneg]; exact bmm_time_mono g (Nat.le_succ n))
  set d := Fintype.card ι with hd
  have hv : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * δ := fun k => by
    obtain ⟨h1, h2⟩ := bmm_stepVar_le g hγ.le k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ((bmm_step_le_mesh g k).trans hδ) hγ.le)⟩
  have hΔ : ∀ k, 0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ δ :=
    fun k => ⟨sub_nonneg.2 (bmm_time_mono g (Nat.le_succ k)),
      (bmm_step_le_mesh g k).trans hδ⟩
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
    rw [hZs]; exact (bmm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).1
  have hAm : ∀ m, MeasurableSet[gridPast (k₀ + m)]
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} :=
    fun m => (bmm_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).2
  have hθm : ∀ m, Measurable[gridPast (k₀ + m)] θ := fun m =>
    hθ.mono (gridPast_mono (Nat.le_add_right k₀ m)) le_rfl
  have hactG : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → Zs m ω ∈ G (θ ω) (k₀ + m) :=
    fun m ω h => by rw [hZs]; exact h.2
  -- the gradient coefficient, its truncation, and the linear parts
  obtain ⟨A, hA⟩ : ∃ A : ℕ → GridSpace ι n Ωs → ι → ℝ, A = fun m ω y =>
      if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (Pi.single y 1)
      else 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun m => 2 * Bg / remVar γ (gridTime g (k₀ + m + 1)) +
      2 * d * K ^ 2 * g.stepVarN γ (k₀ + m) * x ^ 2 := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℕ → GridSpace ι n Ωs → ι → ℝ, A' = fun m ω y =>
      if ∑ y', A m ω y' ^ 2 ≤ B m then A m ω y else 0 := ⟨_, rfl⟩
  obtain ⟨Lin, hLin⟩ : ∃ Lin : ℕ → GridSpace ι n Ωs → ℝ, Lin = fun m ω =>
      boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) *
        ∑ y, A m ω y * drawAt ω (k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨Lin', hLin'⟩ : ∃ Lin' : ℕ → GridSpace ι n Ωs → ℝ, Lin' = fun m ω =>
      boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) *
        ∑ y, A' m ω y * drawAt ω (k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → GridSpace ι n Ωs → ℝ, D = fun m ω =>
      F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) - F (θ ω) (k₀ + m + 1) (Zs m ω) := ⟨_, rfl⟩
  have hAmeas : ∀ m, Measurable[gridPast (k₀ + m)] (A m) := fun m => by
    choose Φ hΦm hΦ using fun y => bmm_fderiv_meas (fun t => F t (k₀ + m + 1)) (hFm _) y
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
  have hA'meas : ∀ m, Measurable[gridPast (k₀ + m)] (A' m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    have hs : MeasurableSet {ω : GridSpace ι n Ωs | ∑ y', A m ω y' ^ 2 ≤ B m} :=
      measurableSet_le (Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp (hAmeas m)).pow_const 2) measurable_const
    rw [hA']
    exact Measurable.of_eval fun y => Measurable.ite hs
      ((measurable_pi_apply y).comp (hAmeas m)) measurable_const
  have hpast : ∀ m, gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + m + 1) :=
    fun m => gridPast_mono (Nat.le_succ _)
  have hLinmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (Lin m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m + 1)
    have hdr : Measurable fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m) := bmm_drawAt_meas _
    rw [hLin]
    exact (((bmm_boxInd_meas x).comp hdr).mul_const _).mul (Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((hAmeas m).mono (hpast m) le_rfl)).mul
        ((measurable_pi_apply y).comp hdr))
  have hDmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (D m) := fun m => by
    rw [hD]
    exact (bmm_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1)) (hZm (m + 1))).sub
      (bmm_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1))
        ((hZm m).mono (hpast m) le_rfl))
  -- one step of the process
  have hmove : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
      (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω + Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) :=
    fun m ω h1 h2 => by rw [hZs]; simp only [bmm_move g γ (G (θ ω)) x k₀ z₀ ω m h1 h2]
  have hstay : ∀ m ω, ¬(frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧
      ∀ y, |drawAt ω (k₀ + m) y| ≤ x) → Zs (m + 1) ω = Zs m ω :=
    fun m ω h => by rw [hZs]; simp only [bmm_stay g γ (G (θ ω)) x k₀ z₀ ω m h]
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
        exact (bmm_clm_box _ hx0 hb).trans
          (mul_le_mul_of_nonneg_right (hK1 ω m _ (hactG m ω hact)) hx0)
      · simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
        exact h0
    · rw [zero_mul, zero_mul, abs_zero]
      exact h0
  have hLin'le : ∀ m ω, |Lin m ω - Lin' m ω| ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x :=
    fun m ω => by
      by_cases hb : ∑ y', A m ω y' ^ 2 ≤ B m
      · have e : Lin' m ω = Lin m ω := by
          rw [hLin', hLin]
          simp only [hA', hb, ite_true]
        rw [e, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
      · have e : Lin' m ω = 0 := by
          rw [hLin']
          simp only [hA', hb, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
        rw [e, sub_zero]
        exact hLinle m ω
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
        rw [bmm_clm_apply (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω))]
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
    · exact (bmm_clm_coord _ y).trans (hK1 ω m _ (hactG m ω hact))
    · rw [abs_zero]; exact hK
  have hLin0 : ∀ m, μ[Lin m | gridPast (k₀ + m)] =ᵐ[μ] 0 := fun m => by
    have h := bmm_lin_condExp P (k₀ + m) x (Real.sqrt (g.stepVarN γ (k₀ + m))) K (A m)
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
      have h := bmm_condMean P g hγ G hG hx hK k₀ θ hθ z₀ hz₀ F hFm U hU hF3 m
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
    have := bmm_sum_stepVar g hγ.le (Nat.le_add_right k₀ N)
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
  have hScpos : 0 < ∑ t ∈ Finset.range (n + 1), cA t ^ 2 := by
    have h0 : cA 0 ^ 2 ≤ ∑ t ∈ Finset.range (n + 1), cA t ^ 2 :=
      Finset.single_le_sum (f := fun t => cA t ^ 2) (fun t _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.zero_lt_succ n))
    have h1 : 0 < cA 0 := by
      rw [hcA]; simp only [ite_true]
      have := (hv k₀).1
      have : 0 ≤ K * g.stepVarN γ (k₀ + 0) * x ^ 2 := by
        have := (hv (k₀ + 0)).1; positivity
      linarith
    nlinarith
  -- the linear part on node blocks
  have hB0 : ∀ m, 0 ≤ B m := fun m => by
    rw [hB]
    have h1 : 0 < remVar γ (gridTime g (k₀ + m + 1)) := mul_pos hγ (Real.exp_pos _)
    have h2 := (hv (k₀ + m)).1
    positivity
  have hA'le : ∀ m ω, ∑ y, A' m ω y ^ 2 ≤ B m := fun m ω => by
    rw [hA']
    simp only
    split_ifs with hb
    · exact hb
    · simp [hB0 m]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ,
      u = fun t : ℕ => Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + (t : ℝ)) n :=
    ⟨_, rfl⟩
  have hmono : Monotone u := fun a b hab => by
    rw [hu]
    exact Nat.findGreatest_mono_left (fun k hk => le_trans hk (by gcongr)) n
  have hP0 : ∀ t : ℕ, gridTime g k₀ ≤ gridTime g k₀ + t := fun t => by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hku : ∀ t, k₀ ≤ u t := fun t => by rw [hu]; exact Nat.le_findGreatest hk₀ (hP0 t)
  have hun : ∀ t, u t ≤ n := fun t => by rw [hu]; exact Nat.findGreatest_le n
  have hlen : ∀ t, gridTime g (u (t + 1)) - gridTime g (u t) ≤ 2 := fun t => by
    rcases lt_or_eq_of_le (hun t) with hlt | heq
    · have h1 : ¬ gridTime g (u t + 1) ≤ gridTime g k₀ + t := by
        have hlt' := hlt
        rw [hu] at hlt' ⊢
        exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (Nat.succ_le_of_lt hlt')
      have h2 : gridTime g (u (t + 1)) ≤ gridTime g k₀ + (t + 1 : ℕ) := by
        rw [hu]
        exact Nat.findGreatest_spec (P := fun k => gridTime g k ≤ gridTime g k₀ + (t + 1 : ℕ))
          hk₀ (hP0 (t + 1))
      have h3 := (hΔ (u t)).2
      push_cast at h2
      linarith
    · have h1 : u (t + 1) = u t := le_antisymm (heq ▸ hun (t + 1)) (hmono (Nat.le_succ t))
      rw [h1, sub_self]
      norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℕ → GridSpace ι n Ωs → ι → ℝ,
      a = fun j ω y => if k₀ ≤ j then A' (j - k₀) ω y else 0 := ⟨_, rfl⟩
  have hameas : ∀ j y, Measurable[gridPast j] fun ω => a j ω y := fun j y => by
    rw [ha]
    by_cases h : k₀ ≤ j
    · simp only [h, ite_true]
      have hm := hA'meas (j - k₀)
      rw [Nat.add_sub_cancel' h] at hm
      exact @Measurable.comp _ _ _ (gridPast j) _ _ _ _ (measurable_pi_apply y) hm
    · simp only [h, ite_false]
      exact @measurable_const _ _ _ (gridPast j) _
  have hbracket : ∀ t < ⌊T⌋₊ + 1, ∀ ω, ∑ j ∈ Finset.Ico (u t) (u (t + 1)),
      g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2 := fun t _ ω => by
    have hterm : ∀ j ∈ Finset.Ico (u t) (u (t + 1)), g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤
        2 * Bg * (3 * (gridTime g (j + 1) - gridTime g j)) +
          2 * d * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j := fun j hj => by
      have hkj : k₀ ≤ j := (hku t).trans (Finset.mem_Ico.1 hj).1
      have e : ∑ y, a j ω y ^ 2 = ∑ y, A' (j - k₀) ω y ^ 2 := by
        rw [ha]; simp only [hkj, ite_true]
      have h1 := hA'le (j - k₀) ω
      rw [hB] at h1
      simp only [Nat.add_sub_cancel' hkj] at h1
      rw [e]
      have hvj := hv j
      have hβ : 0 < remVar γ (gridTime g (j + 1)) := mul_pos hγ (Real.exp_pos _)
      have hdiv := bmm_stepVar_div g hγ j ((hΔ j).2.trans hδ1)
      rw [div_le_iff₀ hβ] at hdiv
      have h2 : g.stepVarN γ j * (2 * Bg / remVar γ (gridTime g (j + 1))) ≤
          2 * Bg * (3 * (gridTime g (j + 1) - gridTime g j)) := by
        rw [mul_div_assoc', div_le_iff₀ hβ]
        nlinarith
      have h3 : g.stepVarN γ j * (2 * d * K ^ 2 * g.stepVarN γ j * x ^ 2) ≤
          2 * d * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j := by
        have : 0 ≤ 2 * (d : ℝ) * K ^ 2 * x ^ 2 * g.stepVarN γ j :=
          mul_nonneg (by positivity) hvj.1
        nlinarith [mul_le_mul_of_nonneg_left hvj.2 this]
      calc g.stepVarN γ j * ∑ y, A' (j - k₀) ω y ^ 2
          ≤ g.stepVarN γ j * (2 * Bg / remVar γ (gridTime g (j + 1)) +
              2 * d * K ^ 2 * g.stepVarN γ j * x ^ 2) := mul_le_mul_of_nonneg_left h1 hvj.1
        _ ≤ _ := by rw [mul_add]; exact add_le_add h2 h3
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      bmm_sum_step g (hmono (Nat.le_succ t))]
    have h1 := hlen t
    have h2 := bmm_sum_stepVar g hγ.le (hmono (Nat.le_succ t))
    have h3 : 0 ≤ 2 * (d : ℝ) * K ^ 2 * x ^ 2 * (γ * δ) :=
      mul_nonneg (by positivity) (mul_nonneg hγ.le hδ0)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hunit := grid_unitMax ι n Ωs P g γ x σ r (⌊T⌋₊ + 1) u a hγ hσ hr.le hmono hameas hbracket
  -- before the last step of a path that stays in the guard, the truncation is inactive
  have hAB : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      frozenActive g γ (G (θ ω)) x k₀ z₀ (m + 1) ω → ∑ y, A m ω y ^ 2 ≤ B m :=
        fun m ω hact hbox hact1 => by
    have hZG := hactG m ω hact
    have hZG1 : Zs (m + 1) ω ∈ G (θ ω) (k₀ + m + 1) := hactG (m + 1) ω hact1
    set s := Metric.closedBall (Zs m ω) (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) with hs
    have hmem0 : Zs m ω ∈ s := Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) hx0)
    have hstep : ‖Zs (m + 1) ω - Zs m ω‖ ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * x := by
      rw [hZs]; exact frozenSeq_step_le g γ (G (θ ω)) hx0 k₀ z₀ ω m
    have hmem1 : Zs (m + 1) ω ∈ s := by
      rw [hs, Metric.mem_closedBall, dist_eq_norm]; exact hstep
    have hmv := (convex_closedBall (Zs m ω) _).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ (F (θ ω) (k₀ + m + 1))) (C := K)
      (fun z hz => (((h3 ω _ _ hZG z hz).1).fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by norm_num))
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (h3 ω _ _ hZG z hz).2 2 (by simp)) hmem1 hmem0
    have hcoord : ∀ y, |A m ω y - fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)| ≤
        K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) := fun y => by
      rw [hA]
      simp only [hact, ite_true]
      rw [← sub_apply]
      refine (bmm_clm_coord _ y).trans (hmv.trans ?_)
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hstep hK
    have hg := hgrad ω (k₀ + m) (Zs (m + 1) ω) hZG1
    rw [hB]
    have hterm : ∀ y, A m ω y ^ 2 ≤
        2 * (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)) ^ 2 +
          2 * (K ^ 2 * g.stepVarN γ (k₀ + m) * x ^ 2) := fun y => by
      have h1 := hcoord y
      have h2 : (K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x)) ^ 2 =
          K ^ 2 * g.stepVarN γ (k₀ + m) * x ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hv _).1]; ring
      have h3' := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      rw [h2] at h3'
      nlinarith [sq_nonneg (A m ω y -
        2 * fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1))]
    refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hβ : 0 < remVar γ (gridTime g (k₀ + m + 1)) := mul_pos hγ (Real.exp_pos _)
    simp only
    rw [← hd, mul_div_assoc]
    nlinarith [hg]
  -- the deterministic bound on the good event
  have hsub : {ω | ∃ i j : ℕ, i ≤ j ∧ k₀ + j ≤ n ∧ (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).1 = true ∧
      (3 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) * r + Real.sqrt (γ * δ) * K * x +
          2 * rA + Dr * (gridTime g (k₀ + j) - gridTime g (k₀ + i)) +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) <
        |F (θ ω) (k₀ + j) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2 -
          F (θ ω) (k₀ + i) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω i).2|} ⊆
      ({ω | ∃ t < ⌊T⌋₊ + 1, ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
        r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y|} ∪ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ∪
      {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
        (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
          |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
              K * taylorErr d (g.stepVarN γ (k₀ + m)) x)} := by
    intro ω hω
    obtain ⟨i, j, hij, hjn, halive, hlt⟩ := hω
    by_cases h1 : ∃ t < ⌊T⌋₊ + 1, ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
        r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y|
    · exact Or.inl (Or.inl h1)
    by_cases h2 : ∃ j ≤ n + 1, rA ≤ |Y j ω|
    · exact Or.inl (Or.inr h2)
    by_cases h3e : ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
        (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
          |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
              K * taylorErr d (g.stepVarN γ (k₀ + m)) x)
    swap
    · exact Or.inr h3e
    exfalso
    have hL : ∀ t < ⌊T⌋₊ + 1, ∀ k, u t ≤ k → k ≤ u (t + 1) →
        |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y| < r :=
      fun t ht k hk1 hk2 => not_le.1 fun h => h1 ⟨t, ht, k, hk1, hk2, h⟩
    have hYb : ∀ j' ≤ n + 1, |Y j' ω| < rA := fun j' hj' => not_le.1 fun h => h2 ⟨j', hj', h⟩
    have hpath := bmm_alive g γ (G (θ ω)) x k₀ z₀ ω j halive
    have hZj : ∀ m, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 = Zs m ω := fun m => by rw [hZs]
    rw [hZj, hZj] at hlt
    -- telescoping into the four parts
    have htel : F (θ ω) (k₀ + j) (Zs j ω) - F (θ ω) (k₀ + i) (Zs i ω) =
        (∑ m ∈ Finset.Ico i j, Lin' m ω) + (∑ m ∈ Finset.Ico i j, (Lin m ω - Lin' m ω)) +
          (∑ m ∈ Finset.Ico i j, (Y (m + 1) ω - Y m ω)) +
          ∑ m ∈ Finset.Ico i j,
            (c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_Ico_sub (fun m => F (θ ω) (k₀ + m) (Zs m ω)) hij]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hYsucc, hD]
      simp only [← add_assoc]
      ring
    -- the linear part on blocks
    obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, L = fun k => boxInd x (drawAt ω k) *
        Real.sqrt (g.stepVarN γ k) * ∑ y, a k ω y * drawAt ω k y := ⟨_, rfl⟩
    have hS1 : |∑ m ∈ Finset.Ico i j, Lin' m ω| ≤
        (3 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) * r := by
      have e : ∑ m ∈ Finset.Ico i j, Lin' m ω = ∑ k ∈ Finset.Ico (k₀ + i) (k₀ + j), L k := by
        rw [add_comm k₀ i, add_comm k₀ j, ← Finset.sum_Ico_add L i j k₀]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hLdef, hLin', ha]
        simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
      rw [e]
      refine bmm_blocks g hk₀ hT L (fun t ht k hk1 hk2 => ?_) (Nat.le_add_right k₀ i)
        (Nat.add_le_add_left hij k₀) hjn
      have := hL t ht k (by rw [hu]; exact hk1) (by rw [hu]; exact hk2)
      rw [hu] at this
      rw [hLdef]
      exact this
    -- the truncation acts only at the last step
    have hS2 : |∑ m ∈ Finset.Ico i j, (Lin m ω - Lin' m ω)| ≤ Real.sqrt (γ * δ) * K * x := by
      have h0 : 0 ≤ Real.sqrt (γ * δ) * K * x :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
      rcases Nat.eq_or_lt_of_le hij with hij' | hij'
      · rw [hij', Finset.Ico_self, Finset.sum_empty, abs_zero]
        exact h0
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hz : ∑ m ∈ Finset.Ico i j', (Lin m ω - Lin' m ω) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm' := Finset.mem_Ico.1 hm
        have hpm := hpath m (by omega)
        have hpm1 := hpath (m + 1) (by omega)
        have hb := hAB m ω hpm.1 hpm.2 hpm1.1
        rw [hLin', hLin]
        simp only [hA', hb, ite_true, sub_self]
      rw [hz, zero_add]
      refine (hLin'le j' ω).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK) hx0
      exact Real.sqrt_le_sqrt (hv _).2
    -- the martingale part
    have hS3 : |∑ m ∈ Finset.Ico i j, (Y (m + 1) ω - Y m ω)| < 2 * rA := by
      rw [Finset.sum_Ico_sub (fun m => Y m ω) hij]
      have := hYb j (by omega)
      have := hYb i (by omega)
      refine (abs_sub _ _).trans_lt ?_
      linarith
    -- the drift part
    have hS4 : |∑ m ∈ Finset.Ico i j,
        (c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω)))| ≤
        Dr * (gridTime g (k₀ + j) - gridTime g (k₀ + i)) +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
      have hterm : ∀ m ∈ Finset.Ico i j,
          |c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω))| ≤
            (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) * Dr +
              (K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + m)) x +
                Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2) := fun m hm => by
        have hpm := hpath m (Finset.mem_Ico.1 hm).2
        obtain ⟨hc1, hc2⟩ := h3e m
        have hdr := hdrift ω (k₀ + m) (Zs m ω) (hactG m ω hpm.1)
        have hcm := hc2 hpm.1
        rw [← hc1] at hcm
        have e : c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω)) =
            (c m ω - g.stepVarN γ (k₀ + m) / 2 * laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)) +
              (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω) +
                g.stepVarN γ (k₀ + m) / 2 * laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        linarith
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have e1 : ∑ m ∈ Finset.Ico i j, (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) =
          gridTime g (k₀ + j) - gridTime g (k₀ + i) := by
        exact Finset.sum_Ico_sub (fun m => gridTime g (k₀ + m)) hij
      have e2 : ∑ m ∈ Finset.Ico i j, (K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + m)) x +
            Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2) =
          ∑ k ∈ Finset.Ico (k₀ + i) (k₀ + j), (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
        rw [add_comm k₀ i, add_comm k₀ j, ← Finset.sum_Ico_add (fun k =>
          K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) i j k₀]
      rw [e1, mul_comm, e2]
      refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_)
      · intro k hk
        have := Finset.mem_Ico.1 hk
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      · have hte : 0 ≤ taylorErr (Fintype.card ι) (g.stepVarN γ k) x := by
          unfold taylorErr gaussTail
          have h1 := Real.rpow_nonneg (hv k).1 (3 / 2)
          have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) (3 / 2)
          have h3 := (hv k).1
          positivity
        exact add_nonneg (mul_nonneg hK hte) (mul_nonneg hEd (sq_nonneg _))
    rw [htel] at hlt
    have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hS1 hS2)) hS3.le)) hS4)
    have hlt2 := hlt.trans_le this
    have h3' := hS3
    linarith [(abs_add_le ((∑ m ∈ Finset.Ico i j, Lin' m ω) +
          (∑ m ∈ Finset.Ico i j, (Lin m ω - Lin' m ω)) +
          ∑ m ∈ Finset.Ico i j, (Y (m + 1) ω - Y m ω))
          (∑ m ∈ Finset.Ico i j,
            (c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω))))),
      (abs_add_le ((∑ m ∈ Finset.Ico i j, Lin' m ω) +
          ∑ m ∈ Finset.Ico i j, (Lin m ω - Lin' m ω))
          (∑ m ∈ Finset.Ico i j, (Y (m + 1) ω - Y m ω))),
      (abs_add_le (∑ m ∈ Finset.Ico i j, Lin' m ω) (∑ m ∈ Finset.Ico i j, (Lin m ω - Lin' m ω)))]
  -- the measure of the bad events
  have hLbad : μ {ω | ∃ t < ⌊T⌋₊ + 1, ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
      r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
        ∑ y, a j ω y * drawAt ω j y|} ≤
      ENNReal.ofReal (2 * ((⌊T⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hunit
  have hAbad : μ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|} ≤ ENNReal.ofReal (2 * Real.exp (-rA ^ 2 /
      (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal (hazuma.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  calc μ _ ≤ μ (({ω | ∃ t < ⌊T⌋₊ + 1, ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
        r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y|} ∪ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ∪
        {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
          (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
            |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
              laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
                K * taylorErr d (g.stepVarN γ (k₀ + m)) x)}) := measure_mono hsub
    _ ≤ μ {ω | ∃ t < ⌊T⌋₊ + 1, ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
          r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
            ∑ y, a j ω y * drawAt ω j y|} + μ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|} + 0 := by
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_)
        exact (ae_iff.1 hAE).le
    _ ≤ _ := by
        rw [add_zero]
        exact add_le_add hLbad hAbad

end Label



/-! ### The leftover terms -/

section Err

/-- The leftover terms of the one-label bound (last step, Taylor errors, second-order time
errors) are at most `J √γ / 4` once `N_g ≥ 4`. -/
private theorem bmm_err (g : GridNodes n) {γ x N A J : ℝ} {d k₀ : ℕ} (hN : 4 ≤ N)
    (hA : 0 ≤ A) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : (d : ℝ) ≤ N)
    (hγd : 1 / γ ≤ d) (hJ : 1 ≤ J) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N)
    (hcap : truncCap d n N (A + 4) ≤ x) (hmesh : g.mesh ≤ N ^ (-(2 * A + 10)))
    (hT : gridTime g n - gridTime g k₀ ≤ 1 + Real.log d) (hk₀ : k₀ ≤ n) :
    Real.sqrt (γ * N ^ (-(2 * A + 10))) * N ^ A * x +
        ∑ k ∈ Finset.Ico k₀ n, (N ^ A * taylorErr d (g.stepVarN γ k) x +
          3 * d * N ^ A * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤
      J * Real.sqrt γ / 4 := by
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
    obtain ⟨h1, h2⟩ := bmm_stepVar_le g hγ.le k
    have h3 := (bmm_step_le_mesh g k).trans hmesh
    rw [hδ] at h3
    have h4 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (bmm_time_mono g (Nat.le_succ k))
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
      (bmm_sum_stepVar g hγ.le hk₀).trans hγ1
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
      rw [← Finset.sum_div, ← Finset.mul_sum, bmm_sum_step g hk₀]
      have h4 : gridTime g n - gridTime g k₀ ≤ N := by linarith
      have h5 : 0 ≤ gridTime g n - gridTime g k₀ := sub_nonneg.2 (bmm_time_mono g hk₀)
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
  -- the comparison with `J √γ / 4`
  have hfin : 1 / N ^ 4 + 7 / N ^ 3 ≤ J * Real.sqrt γ / 4 := by
    set t := Real.sqrt N with ht
    have ht2 : 2 ≤ t := by
      rw [ht, show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN
    have htN : N = t ^ 2 := (Real.sq_sqrt hN0.le).symm
    have hγt : 1 / t ≤ Real.sqrt γ := by
      have h1 : 1 / N ≤ γ := by
        rw [one_div_le hN0 hγ]
        rw [one_div] at hγd
        calc 1 / γ = γ⁻¹ := one_div γ
          _ ≤ d := hγd
          _ ≤ N := hdN
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_div' 1 hN0.le, Real.sqrt_one, ← ht] at h2
    have hJγ : Real.sqrt γ ≤ J * Real.sqrt γ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hJ
    have ht0 : 0 < t := by linarith
    have h3 : 1 / N ^ 4 + 7 / N ^ 3 ≤ 1 / (4 * t) := by
      have hN4 : 1 / N ^ 4 ≤ 1 / N ^ 3 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hN1 (by norm_num))
      have h5 : (2 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht2 5
      have h6 : 8 / N ^ 3 ≤ 1 / (4 * t) := by
        rw [htN, div_le_div_iff₀ (by positivity) (by positivity)]
        have e : (t ^ 2) ^ 3 = t * t ^ 5 := by ring
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left h5 ht0.le]
      have e8 : 7 / N ^ 3 + 1 / N ^ 3 = 8 / N ^ 3 := by ring
      linarith
    have h4 : 1 / (4 * t) ≤ Real.sqrt γ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ ht0] at hγt
      have := mul_le_mul_of_nonneg_left hγt (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    linarith
  linarith [hE1, hE2, hfin]

/-- `|v_k − β_k Δs_k| ≤ Δs_k²` for `γ ≤ 1` and `Δs_k ≤ 1`. -/
private theorem bmm_vβ (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ)
    (hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1) :
    |g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k)| ≤
      (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (bmm_time_mono g (Nat.le_succ k))
  have hx : Real.exp (-gridTime g (k + 1)) =
      Real.exp (-gridTime g k) * Real.exp (-(gridTime g (k + 1) - gridTime g k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e : g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) =
      -(γ * Real.exp (-gridTime g k)) * (Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)) := by
    rw [bmm_stepVar_eq]
    unfold remVar
    rw [hx]
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := -(gridTime g (k + 1) - gridTime g k))
    (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
  rw [neg_sq] at h1
  have h2 : γ * Real.exp (-gridTime g k) ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (bmm_time_nonneg g k))
    nlinarith [Real.exp_pos (-gridTime g k)]
  calc γ * Real.exp (-gridTime g k) * |Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)| ≤ 1 * (gridTime g (k + 1) - gridTime g k) ^ 2 :=
        mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _


end Err

/-! ### Arithmetic of the constants -/

open scoped Classical in
/-- `|ΔF(Z)| ≤ d ‖D²F(Z)‖`. -/
private theorem bmm_lap_le {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℝ)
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

/-- The one-step drift: `F₁ − F₀ + (v/2)ΔF₁` from the second-order time expansion, the
generator bound `|∂_sF + (β/2)ΔF| ≤ C` and `|v − βΔ| ≤ Δ²`. -/
private theorem bmm_drift_step {F0 F1 Dt L0 L1 v β Δ K C d : ℝ} (hd : 1 ≤ d) (hK : 0 ≤ K)
    (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2) (hv : 0 ≤ v) (hvΔ : v ≤ Δ) (hvβ : |v - β * Δ| ≤ Δ ^ 2)
    (h1 : |F1 - F0 - Δ * Dt| ≤ K * Δ ^ 2) (h2 : |L1 - L0| ≤ K * Δ)
    (h3 : |Dt + β / 2 * L0| ≤ C) (hL1 : |L1| ≤ d * K) :
    |F1 - F0 + v / 2 * L1| ≤ Δ * C + 3 * d * K * Δ ^ 2 := by
  have e : F1 - F0 + v / 2 * L1 = (F1 - F0 - Δ * Dt) + Δ * (Dt + β / 2 * L0) +
      (v - β * Δ) / 2 * L0 + v / 2 * (L1 - L0) := by ring
  have hL0 : |L0| ≤ d * K + K * Δ := by
    have := abs_sub_abs_le_abs_sub L0 L1
    rw [abs_sub_comm L0 L1] at this
    linarith
  have t2 : |Δ * (Dt + β / 2 * L0)| ≤ Δ * C := by
    rw [abs_mul, abs_of_nonneg hΔ]; exact mul_le_mul_of_nonneg_left h3 hΔ
  have t3 : |(v - β * Δ) / 2 * L0| ≤ Δ ^ 2 / 2 * (d * K + K * Δ) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul (div_le_div_of_nonneg_right hvβ zero_le_two) hL0 (abs_nonneg _)
      (by positivity)
  have t4 : |v / 2 * (L1 - L0)| ≤ Δ / 2 * (K * Δ) := by
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg hv]
    exact mul_le_mul (div_le_div_of_nonneg_right hvΔ zero_le_two) h2 (abs_nonneg _)
      (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 t2)) t3)
  have hdK : K ≤ d * K := le_mul_of_one_le_left hK hd
  have hΔK : K * Δ ≤ K / 2 := by nlinarith
  have hfin : K * Δ ^ 2 + Δ ^ 2 / 2 * (d * K + K * Δ) + Δ / 2 * (K * Δ) ≤ 3 * d * K * Δ ^ 2 := by
    have hΔ2 : 0 ≤ Δ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hΔK hΔ2, mul_le_mul_of_nonneg_left hdK hΔ2]
  linarith

/-- `K² δ = N^{-10}` for `K = N^A`, `δ = N^{-(2A+10)}`. -/
private theorem bmm_Kδ {N A : ℝ} (hN : 0 < N) :
    (N ^ A) ^ 2 * N ^ (-(2 * A + 10)) = 1 / N ^ 10 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN,
    show A * ((2 : ℕ) : ℝ) + -(2 * A + 10) = -((10 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hN.le, Real.rpow_natCast, one_div]

/-- The linear tail summed over the `V` sites: `V · 2(⌊1 + log V⌋ + 1) e^{−(D₀+3)(1 + log V)}
≤ V^{−D₀}/2`. -/
private theorem bmm_tail1 {V D0 : ℝ} (hV : 1 ≤ V) (hD0 : 0 < D0) :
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

/-- The martingale tail summed over the `V` sites: `V · 2e^{−X} ≤ V^{−D₀}/2` once
`X ≥ N/128`, `V ≤ N` and `N^{D₀+1} e^{−N/128} < 1/4`. -/
private theorem bmm_tail2 {V N D0 X : ℝ} (hV : 1 ≤ V) (hVN : V ≤ N) (hD0 : 0 < D0)
    (hN : N ^ (D0 + 1) * Real.exp (-(1 / 128) * N) < 1 / 4) (hX : N / 128 ≤ X) :
    V * (2 * Real.exp (-X)) ≤ V ^ (-D0) / 2 := by
  have hV0 : 0 < V := by linarith
  have h1 : V ^ (D0 + 1) ≤ N ^ (D0 + 1) := Real.rpow_le_rpow hV0.le hVN (by linarith)
  have h2 : Real.exp (-X) ≤ Real.exp (-(1 / 128) * N) := Real.exp_le_exp.2 (by linarith)
  have hN0 : 0 ≤ N ^ (D0 + 1) := Real.rpow_nonneg (by linarith) _
  have h3 : V ^ (D0 + 1) * Real.exp (-X) < 1 / 4 :=
    (mul_le_mul h1 h2 (Real.exp_pos _).le hN0).trans_lt hN
  rw [Real.rpow_add_one hV0.ne'] at h3
  rw [Real.rpow_neg hV0.le]
  have hw : 0 < V ^ D0 := Real.rpow_pos_of_pos hV0 _
  have he := Real.exp_pos (-X)
  have key : V * (2 * Real.exp (-X)) * (2 * V ^ D0) ≤ 1 := by nlinarith
  calc V * (2 * Real.exp (-X)) = (V * (2 * Real.exp (-X)) * (2 * V ^ D0)) * ((V ^ D0)⁻¹ / 2) := by
        field_simp
    _ ≤ 1 * ((V ^ D0)⁻¹ / 2) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = (V ^ D0)⁻¹ / 2 := one_mul _

/-- The torus of side `l` has `l²` sites. -/
private theorem bmm_card : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring



/-- `(H₀, Z) ↦ log Im ν_a(Z, s)` for `H₀ + diag Z` is Borel jointly in a real symmetric `H₀` and
the potential `Z`. -/
private theorem bmm_F_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (a : Site l) :
    Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      Real.log (rootField' p.1.1 E γ (p.2, s) a).im := by
  obtain ⟨-, hmeas, -⟩ := rootField_smooth' (l := l) E γ hγ
  have hrf := hmeas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    (f := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => p.1)
    (g := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => (p.2, s)))
  have hν : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      rootField' p.1.1 E γ (p.2, s) a := hrf.eval
  exact (Complex.measurable_im.comp hν).log


/-- The label threshold `(3 + Δt) r + A + 2r_A + C_s J√γ Δt + Y` with `A + Y ≤ J√γ/4` is at
most `C_{D₀}(S + J√γ)(1 + Δt)` for `r = c_r S`, `r_A = J√γ/4`. -/
private theorem bmm_threshold {cr Cs S Jr Δt A Y : ℝ} (hcr : 0 ≤ cr) (hCs : 0 ≤ Cs)
    (hS : 0 ≤ S) (hJr : 0 ≤ Jr) (hΔt : 0 ≤ Δt) (hAY : A + Y ≤ Jr / 4) :
    (3 + Δt) * (cr * S) + A + 2 * (Jr / 4) + Cs * Jr * Δt + Y ≤
      (3 * cr + Cs + 1) * (S + Jr) * (1 + Δt) := by
  have h1 := mul_nonneg (mul_nonneg hcr hS) hΔt
  have h2 := mul_nonneg hcr hJr
  have h3 := mul_nonneg (mul_nonneg hcr hJr) hΔt
  have h4 := mul_nonneg hCs hS
  have h5 := mul_nonneg (mul_nonneg hCs hS) hΔt
  have h6 := mul_nonneg hCs hJr
  have h7 := mul_nonneg hS hΔt
  have h8 := mul_nonneg hJr hΔt
  nlinarith


/-! ### One site of the root field for a base matrix given by the history -/

section RootLabel

variable {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- One site `a`: the one-label bound for `F_k = log Im ν_a(·, s_k)` for `H₀(ω) + diag Z` along
the frozen process on the guard, with `H₀` real symmetric and measurable for the past at the
start node, from the guard bounds of `log Im ν_a` and the regularity hypotheses of (5.34). -/
private theorem bmm_root_label {q J Ac KV C8 Cs E γ V x K δ r rA σ η T : ℝ} {k₀ : ℕ}
    (hq : 0 < q ∧ q < 1) (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hHs : ∀ ω, RealSym (H0 ω))
    (a : Site l)
    (hgf : ∀ ω (Z : Site l → ℝ) (s : ℝ), (Z, s) ∈ rootDomain' (H0 ω) E γ →
      RespGuard (stateData' (H0 ω) E γ (Z, s)) q J Ac KV C8 8 →
      (∑ c, (fderiv ℝ (fun Z' => Real.log (rootField' (H0 ω) E γ (Z', s) a).im) Z
        (Pi.single c 1)) ^ 2 ≤ J * γ / ((1 - q) ^ 2 * remVar γ s)) ∧
      |deriv (fun s' => Real.log (rootField' (H0 ω) E γ (Z, s') a).im) s + remVar γ s / 2 *
          laplacianAt (fun Z' => Real.log (rootField' (H0 ω) E γ (Z', s) a).im) Z| ≤
        Cs * J * Real.sqrt γ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hx : 1 ≤ x) (hk₀ : k₀ ≤ n) (hz₀ : Measurable[gridPast k₀] z₀)
    (hH0 : Measurable[gridPast k₀] H0)
    (hK : 0 ≤ K) (hmesh : g.mesh ≤ δ) (hδ1 : δ ≤ 1 / 2) (hr : 0 < r) (hrA : 0 < rA)
    (hσ : 0 < σ) (hη : 0 < η) (hJq : 0 ≤ J * γ / (1 - q) ^ 2)
    (hσ2 : 12 * (J * γ / (1 - q) ^ 2) +
      2 * (Fintype.card (Site l) : ℝ) * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ σ ^ 2)
    (hT : gridTime g n - gridTime g k₀ ≤ T)
    (h3 : ∀ ω k, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
        ContDiffAt ℝ 3
          (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
          (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z'‖ ≤ K)
    (h2 : ∀ ω k, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g k,
      |Real.log (rootField' (H0 ω) E γ (Z, gridTime g (k + 1)) a).im -
          Real.log (rootField' (H0 ω) E γ (Z, gridTime g k) a).im -
          (gridTime g (k + 1) - gridTime g k) *
            deriv (fun s => Real.log (rootField' (H0 ω) E γ (Z, s) a).im) (gridTime g k)| ≤
        K * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
      |laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im)
            Z -
          laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g k) a).im) Z| ≤
        K * (gridTime g (k + 1) - gridTime g k)) :
    gridMeasure P {ω | ∃ i j : ℕ, i ≤ j ∧ k₀ + j ≤ n ∧
      (frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω j).1 = true ∧
      (3 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) * r + Real.sqrt (γ * δ) * K * x +
          2 * rA + Cs * J * Real.sqrt γ * (gridTime g (k₀ + j) - gridTime g (k₀ + i)) +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
            3 * (Fintype.card (Site l) : ℝ) * K * (gridTime g (k + 1) - gridTime g k) ^ 2) <
        |Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω j).2,
            gridTime g (k₀ + j)) a).im -
          Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω i).2,
            gridTime g (k₀ + i)) a).im|} ≤
      ENNReal.ofReal (2 * ((⌊T⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) +
        ENNReal.ofReal (2 * Real.exp (-rA ^ 2 /
          (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) := by
  have hd1 : (1 : ℝ) ≤ Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hdrift : ∀ ω k, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g k,
      |Real.log (rootField' (H0 ω) E γ (Z, gridTime g (k + 1)) a).im -
          Real.log (rootField' (H0 ω) E γ (Z, gridTime g k) a).im +
          g.stepVarN γ k / 2 * laplacianAt
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z| ≤
        (gridTime g (k + 1) - gridTime g k) * (Cs * J * Real.sqrt γ) +
          3 * (Fintype.card (Site l) : ℝ) * K * (gridTime g (k + 1) - gridTime g k) ^ 2 := by
    intro ω k Z hZ
    obtain ⟨hA1, hA2⟩ := h2 ω k Z hZ
    have hgen := (hgf ω Z (gridTime g k) hZ.1 hZ.2.1).2
    have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (bmm_time_mono g (Nat.le_succ k))
    have hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1 / 2 :=
      (bmm_step_le_mesh g k).trans (hmesh.trans hδ1)
    have hL1 := (bmm_lap_le
      (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z).trans
      (mul_le_mul_of_nonneg_left ((h3 ω k Z hZ Z (Metric.mem_closedBall_self
        (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))).2 2 (by simp)) (Nat.cast_nonneg _))
    have hvb := bmm_vβ g hγ hγ1 k (by linarith)
    obtain ⟨hv0, hvΔ⟩ := bmm_stepVar_le g hγ.le k
    have hvΔ' : g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k :=
      hvΔ.trans (mul_le_of_le_one_left hΔ0 hγ1)
    exact bmm_drift_step hd1 hK hΔ0 hΔ1 hv0 hvΔ' hvb hA1 hA2 hgen hL1
  have hgrad : ∀ ω k, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g (k + 1),
      ∑ y, (fderiv ℝ
        (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z
        (Pi.single y 1)) ^ 2 ≤ J * γ / (1 - q) ^ 2 / remVar γ (gridTime g (k + 1)) := by
    intro ω k Z hZ
    rw [div_div]
    exact (hgf ω Z (gridTime g (k + 1)) hZ.1 hZ.2.1).1
  exact bmm_label (Θ := {H : Matrix (Site l) (Site l) ℂ // RealSym H}) P g hγ
    (fun (t : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (k : ℕ) =>
      respGuardSet' t.1 E γ q J Ac KV C8 V 8 g k)
    (fun k => bmm_guard_measurable hγ ⟨hq.1.le, hq.2⟩ g k) hx hk₀
    (fun ω => (⟨H0 ω, hHs ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}))
    hH0.subtype_mk z₀ hz₀
    (fun t k Z => Real.log (rootField' t.1 E γ (Z, gridTime g k) a).im)
    (fun k => bmm_F_meas hγ _ a) (K := K) (δ := δ) (Dr := Cs * J * Real.sqrt γ)
    (Ed := 3 * (Fintype.card (Site l) : ℝ) * K) (Bg := J * γ / (1 - q) ^ 2)
    (r := r) (rA := rA) (σ := σ) (η := η) (T := T) hK hmesh hδ1
    (by positivity) hJq hr hrA hσ hη hσ2 hT h3 hdrift hgrad

end RootLabel

set_option maxHeartbeats 1000000 in
-- the constants and the union over sites are handled in one context
/-- The bound (5.34) on the grid for `H₀ + diag Z`, `H₀` a real symmetric function of the history
at `k₀`, with the constants `C_{D₀} = 3c_r + C_s + 1`, `c_r = √(28(D₀+3))/(1 − q)`. -/
private theorem bmm_main (q J Ac KV C8 D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (_hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ CD : ℝ, 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ)
      (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z'‖ ≤
              Ng ^ AF) →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        |Real.log (rootField' (H0 ω) E γ (Z, gridTime g (k + 1)) a).im -
            Real.log (rootField' (H0 ω) E γ (Z, gridTime g k) a).im -
            (gridTime g (k + 1) - gridTime g k) *
              deriv (fun s => Real.log (rootField' (H0 ω) E γ (Z, s) a).im) (gridTime g k)| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im)
              Z -
            laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g k) a).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      gridMeasure P {ω | ∃ i j : ℕ, i ≤ j ∧ k₀ + j ≤ n ∧
        (frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω
          j).1 = true ∧
        ∃ a, CD * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ) *
            (1 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) <
          |Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
              (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω j).2,
              gridTime g (k₀ + j)) a).im -
            Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
              (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω i).2,
              gridTime g (k₀ + i)) a).im|} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D0)) := by
  obtain ⟨Cs, hCs, hgf⟩ := bmm_guard_facts q J Ac KV C8 hq hJ
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have h1q1 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
  set cr := Real.sqrt (28 * (D0 + 3)) / (1 - q) with hcr
  have hcr0 : 0 < cr := div_pos (Real.sqrt_pos.2 (by positivity)) h1q
  refine ⟨3 * cr + Cs + 1, by positivity, fun AF hAF => ?_⟩
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D0 + 1) (1 / 128) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max N1 4, ?_⟩
  intro l _ E γ n Ωs _ P _ g Ng x k₀ z₀ H0 hγ hγ1 hγl hN0 hlN hmesh hx hcap hxN hz₀ hH0 hHs hT
    h3 h2
  have hN4 : 4 ≤ Ng := (le_max_right _ _).trans hN0
  have hNpos : 0 < Ng := by linarith
  have hNt := hN1 Ng ((le_max_left _ _).trans hN0)
  by_cases hk₀ : k₀ ≤ n
  swap
  · refine le_trans (measure_mono (μ := gridMeasure P) (t := ∅) ?_) (by simp)
    rintro ω ⟨i, j, -, hjn, -⟩
    omega
  have hcard := bmm_card (l := l)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by nlinarith
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hd1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  set K := Ng ^ AF with hKdef
  set δ := Ng ^ (-(2 * AF + 10)) with hδdef
  have hK0 : 0 ≤ K := Real.rpow_nonneg hNpos.le _
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith) hAF
  have hKδ : K ^ 2 * δ = 1 / Ng ^ 10 := bmm_Kδ hNpos
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hNpos.le _
  have hN10 : 1 / Ng ^ 10 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hN4 10]
  have hδ1 : δ ≤ 1 / 2 := by
    have : δ ≤ K ^ 2 * δ := le_mul_of_one_le_left hδ0 (by nlinarith)
    linarith
  have hcV : ((Fintype.card (Site l) : ℕ) : ℝ) = V := hcard
  have hVN : V ≤ Ng := hlN
  have hp1 : 1 ≤ 1 + Real.log V := by have := Real.log_nonneg hV1; linarith
  set r := cr * Real.sqrt ((1 + Real.log V) * J * γ) with hr
  set rA := J * Real.sqrt γ / 4 with hrA
  set σ := Real.sqrt (14 * J * γ) / (1 - q) with hσ
  set η := Real.sqrt γ / Ng ^ 4 with hη
  set Bg := J * γ / (1 - q) ^ 2 with hBg
  set Ed := 3 * ((Fintype.card (Site l) : ℕ) : ℝ) * K with hEd
  set Dr := Cs * J * Real.sqrt γ with hDr
  have hJ0 : 0 < J := by linarith
  have hσ2 : σ ^ 2 = 14 * J * γ / (1 - q) ^ 2 := by
    rw [hσ, div_pow, Real.sq_sqrt (by positivity)]
  have hr2 : r ^ 2 = 28 * (D0 + 3) / (1 - q) ^ 2 * ((1 + Real.log V) * J * γ) := by
    rw [hr, mul_pow, hcr, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hrσ : -r ^ 2 / (2 * σ ^ 2) = -((D0 + 3) * (1 + Real.log V)) := by
    rw [hr2, hσ2]
    field_simp
    ring
  have hγ2 : γ ^ 2 ≤ γ := by nlinarith
  have hx4 : x ^ 4 ≤ Ng ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg x) hxN 2
    rw [← pow_mul] at this
    exact this
  have hBgγ : γ ≤ Bg := by
    rw [hBg, le_div_iff₀ (by positivity)]
    calc γ * (1 - q) ^ 2 ≤ γ * 1 := mul_le_mul_of_nonneg_left h1q1 hγ.le
      _ ≤ J * γ := by rw [mul_one]; exact le_mul_of_one_le_left hγ.le hJ
  have hη2 : η ^ 2 = γ / Ng ^ 8 := by
    rw [hη, div_pow, Real.sq_sqrt hγ.le]
    ring
  have hKx : K ^ 2 * x ^ 4 * γ ^ 2 * δ ≤ γ / Ng ^ 8 := by
    have e : K ^ 2 * x ^ 4 * γ ^ 2 * δ = x ^ 4 * γ ^ 2 * (K ^ 2 * δ) := by ring
    rw [e, hKδ]
    calc x ^ 4 * γ ^ 2 * (1 / Ng ^ 10) ≤ Ng ^ 2 * γ * (1 / Ng ^ 10) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx4 hγ2 (sq_nonneg _) (by positivity))
            (by positivity)
      _ = γ / Ng ^ 8 := by field_simp
  have hDen : 0 < 2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2) := by
    have h1 : 0 < η := by positivity
    have h2 : 0 ≤ K ^ 2 * x ^ 4 * γ ^ 2 * δ := by positivity
    have h3 := pow_pos h1 2
    linarith
  have hAz : Ng / 128 ≤ rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)) := by
    rw [div_le_div_iff₀ (by norm_num) hDen, hη2]
    have h1 : Ng * (2 * (2 * (γ / Ng ^ 8) + 2 * (γ / Ng ^ 8))) ≤ 8 * γ := by
      have : Ng * (2 * (2 * (γ / Ng ^ 8) + 2 * (γ / Ng ^ 8))) = 8 * γ / Ng ^ 7 := by
        field_simp
        ring
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Ng) (n := 7)]
    have h2 : rA ^ 2 * 128 = 8 * J ^ 2 * γ := by
      rw [hrA, div_pow, mul_pow, Real.sq_sqrt hγ.le]
      ring
    have h3' : Ng * (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * (γ / Ng ^ 8))) ≤
        Ng * (2 * (2 * (γ / Ng ^ 8) + 2 * (γ / Ng ^ 8))) :=
      mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    have h4 : γ ≤ J ^ 2 * γ := le_mul_of_one_le_left hγ.le (by nlinarith)
    linarith
  have hmesh' : g.mesh ≤ δ := hmesh
  have hlabel : ∀ a : Site l, gridMeasure P {ω | ∃ i j : ℕ, i ≤ j ∧ k₀ + j ≤ n ∧
      (frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω j).1 = true ∧
      (3 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) * r + Real.sqrt (γ * δ) * K * x +
          2 * rA + Dr * (gridTime g (k₀ + j) - gridTime g (k₀ + i)) +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) <
        |Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω j).2,
            gridTime g (k₀ + j)) a).im -
          Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω i).2,
            gridTime g (k₀ + i)) a).im|} ≤
      ENNReal.ofReal (2 * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
        Real.exp (-((D0 + 3) * (1 + Real.log V))) + 2 * Real.exp (-(Ng / 128))) := by
    intro a
    have hσ2' : 12 * Bg + 2 * (Fintype.card (Site l) : ℝ) * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤
        σ ^ 2 := by
      have h1 : (Fintype.card (Site l) : ℝ) * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ γ := by
        have e : (Fintype.card (Site l) : ℝ) * K ^ 2 * x ^ 2 * γ ^ 2 * δ =
            (Fintype.card (Site l) : ℝ) * x ^ 2 * γ ^ 2 * (K ^ 2 * δ) := by ring
        rw [e, hKδ, hcV]
        have h5 : V * x ^ 2 ≤ Ng * Ng := mul_le_mul hVN hxN (sq_nonneg _) hNpos.le
        have h6 : Ng * Ng * (1 / Ng ^ 10) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Ng) (n := 8)]
        calc V * x ^ 2 * γ ^ 2 * (1 / Ng ^ 10) = (V * x ^ 2) * (1 / Ng ^ 10) * γ ^ 2 := by ring
          _ ≤ (Ng * Ng) * (1 / Ng ^ 10) * γ := mul_le_mul (mul_le_mul_of_nonneg_right h5
              (by positivity)) hγ2 (sq_nonneg _) (by positivity)
          _ ≤ 1 * γ := mul_le_mul_of_nonneg_right h6 hγ.le
          _ = γ := one_mul _
      rw [hσ2]
      have : 14 * J * γ / (1 - q) ^ 2 = 14 * Bg := by rw [hBg]; ring
      rw [this]
      linarith
    have hmain := bmm_root_label hq P g z₀ H0 hHs a
      (fun ω Z s h1 h2 => hgf l (H0 ω) (hHs ω) E γ Z s a hγ hγ1 h1 h2) hγ hγ1 hx hk₀ hz₀ hH0
      hK0 hmesh' hδ1 (r := r) (rA := rA) (σ := σ) (η := η) (T := 1 + Real.log V)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      hσ2' hT (fun ω k Z hZ => h3 ω k a Z hZ) (fun ω k Z hZ => h2 ω k a Z hZ)
    refine hmain.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), hrσ]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    rw [neg_div]
    exact neg_le_neg hAz
  -- the label thresholds sit below `C_{D₀}(√(pJγ) + J√γ)(1 + Δt)`
  have herr := bmm_err g hN4 hAF hγ hγ1 hd1 (by rw [hcV]; exact hVN)
    (by rw [hcV]; exact hγl) hJ hx hxN hcap hmesh (by rw [hcV]; exact hT) hk₀
  have hS0 : 0 ≤ Real.sqrt ((1 + Real.log V) * J * γ) := Real.sqrt_nonneg _
  have hJr : 0 ≤ J * Real.sqrt γ := by positivity
  refine (measure_mono (μ := gridMeasure P) (t := ⋃ a : Site l, {ω | ∃ i j : ℕ, i ≤ j ∧
      k₀ + j ≤ n ∧
      (frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω j).1 = true ∧
      (3 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) * r + Real.sqrt (γ * δ) * K * x +
          2 * rA + Dr * (gridTime g (k₀ + j) - gridTime g (k₀ + i)) +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) <
        |Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω j).2,
            gridTime g (k₀ + j)) a).im -
          Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
            (respGuardSet' (H0 ω) E γ q J Ac KV C8 V 8 g) x k₀ z₀ ω i).2,
            gridTime g (k₀ + i)) a).im|}) ?_).trans ?_
  · rintro ω ⟨i, j, hij, hjn, halive, a, hlt⟩
    refine Set.mem_iUnion.2 ⟨a, i, j, hij, hjn, halive, lt_of_le_of_lt ?_ hlt⟩
    have hΔt : 0 ≤ gridTime g (k₀ + j) - gridTime g (k₀ + i) :=
      sub_nonneg.2 (bmm_time_mono g (by omega))
    have := bmm_threshold hcr0.le hCs.le hS0 hJr hΔt herr
    rw [hr, hrA, hDr]
    convert this using 2
    ring
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => hlabel a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hcV, mul_add]
  have t1 := bmm_tail1 hV1 hD0
  have t2 := bmm_tail2 hV1 hVN hD0 hNt le_rfl
  linarith

/-- (5.34) on the grid for `H₀ + diag Z`, `H₀` a real symmetric function of the history at `k₀`:
the mass field along the frozen process at all pairs of reached nodes. -/
theorem resp_massMaximal' (q J Ac KV C8 D0 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hD0 : 0 < D0) :
    ∃ CD : ℝ, 0 < CD ∧ ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (E γ : ℝ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ)
      (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → 1 ≤ x → truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x →
      x ^ 2 ≤ Ng → Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, RealSym (H0 ω)) →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z'‖ ≤
              Ng ^ AF) →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g k,
        |Real.log (rootField' (H0 ω) E γ (Z, gridTime g (k + 1)) a).im -
            Real.log (rootField' (H0 ω) E γ (Z, gridTime g k) a).im -
            (gridTime g (k + 1) - gridTime g k) *
              deriv (fun s => Real.log (rootField' (H0 ω) E γ (Z, s) a).im) (gridTime g k)| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im)
              Z -
            laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g k) a).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) →
      gridMeasure P {ω | ∃ i j : ℕ, i ≤ j ∧ k₀ + j ≤ n ∧
        (frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω
          j).1 = true ∧
        ∃ a, CD * (Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * J * γ) + J * Real.sqrt γ) *
            (1 + (gridTime g (k₀ + j) - gridTime g (k₀ + i))) <
          |Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
              (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω j).2,
              gridTime g (k₀ + j)) a).im -
            Real.log (rootField' (H0 ω) E γ ((frozenSeq g γ
              (respGuardSet' (H0 ω) E γ q J Ac KV C8 ((l : ℝ) ^ 2) 8 g) x k₀ z₀ ω i).2,
              gridTime g (k₀ + i)) a).im|} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D0)) :=
  bmm_main q J Ac KV C8 D0 hq hJ hA hD0


end Anderson2D.Flow
