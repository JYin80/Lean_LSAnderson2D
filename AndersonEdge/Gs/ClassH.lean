module

public import AndersonEdge.MainDefs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The space `H¹(ℝ²)`

The variational class of (5.3) [pt:action] at mesh zero, as the closure of the test functions in the
graph norm, and the integrals that enter the quotient.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The derivative of `f` at `x` in the direction `e`. -/
def pd (e : ℝ × ℝ) (f : ℝ × ℝ → 𝕜) (x : ℝ × ℝ) : 𝕜 := fderiv ℝ f x e

/-- Smooth functions of compact support on the plane. -/
def IsTest (φ : ℝ × ℝ → 𝕜) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ

/-- `f` is in `H¹(ℝ²)` with gradient `(f₁, f₂)`: the triple is an `L²` limit of `(φ, ∂₁φ, ∂₂φ)`
with `φ` smooth of compact support. -/
def MemH (f f₁ f₂ : ℝ × ℝ → 𝕜) : Prop :=
  MemLp f 2 ∧ MemLp f₁ 2 ∧ MemLp f₂ 2 ∧ ∃ φ : ℕ → ℝ × ℝ → 𝕜, (∀ n, IsTest (φ n)) ∧
    Tendsto (fun n => eLpNorm (φ n - f) 2) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (pd (1, 0) (φ n) - f₁) 2) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (pd (0, 1) (φ n) - f₂) 2) atTop (𝓝 0)

/-- The mass `‖f‖₂²`. -/
def cMass (f : ℝ × ℝ → 𝕜) : ℝ := ∫ x, ‖f x‖ ^ 2

/-- The kinetic energy `‖∇f‖₂²`. -/
def cKin (f₁ f₂ : ℝ × ℝ → 𝕜) : ℝ := ∫ x, (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2)

/-- The quartic integral `‖f‖₄⁴`. -/
def cQuart (f : ℝ × ℝ → 𝕜) : ℝ := ∫ x, ‖f x‖ ^ 4

/-- The quotient in (5.3) [pt:action] at mesh `h = 0`. -/
def cAction (τ : ℝ) (f f₁ f₂ : ℝ × ℝ → 𝕜) : ℝ := (τ + cKin f₁ f₂) ^ 2 / (2 * cQuart f)

/-- An optimizer of the inequality that defines `gnConst`, normalized as in §6.2 [ext:5.2] at
`τ_* = 1`. -/
def IsOptimizer (f f₁ f₂ : ℝ × ℝ → 𝕜) : Prop :=
  MemH f f₁ f₂ ∧ cMass f = 1 ∧ cKin f₁ f₂ = 1 ∧ cQuart f = gnConst

/-! ### Test functions of the class of (5.3) [pt:action] -/

/-- Lebesgue measure on the plane is a Haar measure, as used in the integrations by parts for the
class of (5.3) [pt:action]. -/
private lemma isAddHaarMeasure_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] isAddHaarMeasure_plane

/-- A directional derivative of a test function is continuous. -/
private lemma isTest_continuous_pd {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (e : ℝ × ℝ) :
    Continuous (pd e φ) :=
  (h.1.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A directional derivative of a test function has compact support. -/
private lemma isTest_compact_pd {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (e : ℝ × ℝ) :
    HasCompactSupport (pd e φ) :=
  h.2.fderiv_apply (𝕜 := ℝ) e

/-- A test function is square integrable. -/
private lemma memLp_of_isTest {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) : MemLp φ 2 :=
  h.1.continuous.memLp_of_hasCompactSupport h.2

/-- A directional derivative of a test function is square integrable. -/
private lemma memLp_pd_of_isTest {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) (e : ℝ × ℝ) :
    MemLp (pd e φ) 2 :=
  (isTest_continuous_pd h e).memLp_of_hasCompactSupport (isTest_compact_pd h e)

/-- Test functions form a linear space. -/
private lemma isTest_add_smul {φ χ : ℝ × ℝ → 𝕜} (h : IsTest φ) (h' : IsTest χ) (c : 𝕜) :
    IsTest (φ + c • χ) :=
  ⟨h.1.add (h'.1.const_smul c), h.2.add (h'.2.comp_left (g := fun t : 𝕜 => c • t) (smul_zero c))⟩

/-- The directional derivative is linear on test functions. -/
private lemma pd_add_smul {φ χ : ℝ × ℝ → 𝕜} (h : IsTest φ) (h' : IsTest χ) (c : 𝕜) (e : ℝ × ℝ) :
    pd e (φ + c • χ) = pd e φ + c • pd e χ := by
  funext x
  have d : DifferentiableAt ℝ φ x := (h.1.differentiable (by simp)).differentiableAt
  have d' : DifferentiableAt ℝ χ x := (h'.1.differentiable (by simp)).differentiableAt
  simp only [pd, Pi.add_apply, Pi.smul_apply]
  rw [fderiv_add d (d'.const_smul c), fderiv_const_smul d' c]
  rfl

/-! ### Limits in `L²`, for the class of (5.3) [pt:action] -/

/-- Integration against a square integrable weight is continuous for convergence in `L²`. -/
private lemma tendsto_integral_smul_of_L2 {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2)
    {u : ℕ → ℝ × ℝ → 𝕜} {v : ℝ × ℝ → 𝕜} (hu : ∀ n, MemLp (u n) 2) (hv : MemLp v 2)
    (h : Tendsto (fun n => eLpNorm (u n - v) 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ψ x • u n x) atTop (𝓝 (∫ x, ψ x • v x)) := by
  refine tendsto_integral_of_L1' (fun x => ψ x • v x)
    (Eventually.of_forall fun n => memLp_one_iff_integrable.1 (hψ.smul (hu n))) ?_
  have hb : Tendsto (fun n => eLpNorm ψ 2 volume * eLpNorm (u n - v) 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hψ.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
    fun n => ?_
  have e : (fun x => ψ x • u n x) - (fun x => ψ x • v x) = ψ • (u n - v) := by
    funext x
    simp [smul_sub]
  dsimp only
  rw [e]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hψ.aestronglyMeasurable
    ((hu n).aestronglyMeasurable.sub hv.aestronglyMeasurable)

/-- The integration by parts identity of the class of (5.3) [pt:action]: an `L²` limit `(f, g)`
of pairs `(φ, ∂_e φ)` satisfies `∫ ψ g = -∫ (∂_e ψ) f` for every test function `ψ`. -/
private lemma integral_smul_grad_of_tendsto {f g : ℝ × ℝ → 𝕜} {e : ℝ × ℝ} (hf : MemLp f 2)
    (hg : MemLp g 2) {φ : ℕ → ℝ × ℝ → 𝕜} (hφ : ∀ n, IsTest (φ n))
    (h0 : Tendsto (fun n => eLpNorm (φ n - f) 2) atTop (𝓝 0))
    (h1 : Tendsto (fun n => eLpNorm (pd e (φ n) - g) 2) atTop (𝓝 0))
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) :
    ∫ x, ψ x • g x = -∫ x, pd e ψ x • f x := by
  have A := tendsto_integral_smul_of_L2 (memLp_of_isTest hψ)
    (fun n => memLp_pd_of_isTest (hφ n) e) hg h1
  have B := tendsto_integral_smul_of_L2 (memLp_pd_of_isTest hψ e)
    (fun n => memLp_of_isTest (hφ n)) hf h0
  have C : ∀ n, ∫ x, ψ x • pd e (φ n) x = -∫ x, pd e ψ x • φ n x := fun n => by
    refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) ?_ ?_ ?_
      (fun x _ => (hψ.1.differentiable (by simp)).differentiableAt)
      (fun x _ => ((hφ n).1.differentiable (by simp)).differentiableAt)
    · exact ((isTest_continuous_pd hψ e).smul (hφ n).1.continuous).integrable_of_hasCompactSupport
        (isTest_compact_pd hψ e).smul_right
    · exact (hψ.1.continuous.smul (isTest_continuous_pd (hφ n) e)).integrable_of_hasCompactSupport
        hψ.2.smul_right
    · exact (hψ.1.continuous.smul (hφ n).1.continuous).integrable_of_hasCompactSupport
        hψ.2.smul_right
  exact tendsto_nhds_unique A (B.neg.congr fun n => (C n).symm)

/-- Convergence in `L²` is compatible with linear combinations. -/
private lemma tendsto_eLpNorm_add_smul {u v : ℕ → ℝ × ℝ → 𝕜} {a b : ℝ × ℝ → 𝕜}
    (h : Tendsto (fun n => eLpNorm (u n - a) 2) atTop (𝓝 0))
    (h' : Tendsto (fun n => eLpNorm (v n - b) 2) atTop (𝓝 0)) (c : 𝕜) :
    Tendsto (fun n => eLpNorm ((u n + c • v n) - (a + c • b)) 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => eLpNorm (u n - a) 2 + ‖c‖ₑ * eLpNorm (v n - b) 2) atTop (𝓝 0) := by
    simpa using h.add (ENNReal.Tendsto.const_mul h' (Or.inr eNorm_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => ?_
  have e : (u n + c • v n) - (a + c • b) = (u n - a) + c • (v n - b) := by
    rw [smul_sub]
    abel
  dsimp only
  rw [e]
  refine (eLpNorm_add_le one_le_two).trans ?_
  exact (congrArg (eLpNorm (u n - a) 2 volume + ·) (eLpNorm_const_smul c (v n - b) 2 volume)).le

/-- A sequence that is `o(1)` close in `L²` to a convergent sequence has the same limit. -/
private lemma tendsto_eLpNorm_sub_of_close {φ g : ℕ → ℝ × ℝ → 𝕜} {f : ℝ × ℝ → 𝕜}
    (k : ∀ n, eLpNorm (φ n - g n) 2 < (n : ℝ≥0∞)⁻¹)
    (t : Tendsto (fun n => eLpNorm (g n - f) 2) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (φ n - f) 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ + eLpNorm (g n - f) 2) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_inv_nat_nhds_zero.add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    fun n => ?_
  calc eLpNorm (φ n - f) 2 = eLpNorm ((φ n - g n) + (g n - f)) 2 := by rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (φ n - g n) 2 + eLpNorm (g n - f) 2 := eLpNorm_add_le one_le_two
    _ ≤ (n : ℝ≥0∞)⁻¹ + eLpNorm (g n - f) 2 := add_le_add (k n).le le_rfl

/-- The class of (5.3) [pt:action] at mesh zero is closed for convergence in `L²` of the function
and of both entries of its gradient. -/
private lemma memH_of_tendsto {f f₁ f₂ : ℝ × ℝ → 𝕜} {g g₁ g₂ : ℕ → ℝ × ℝ → 𝕜}
    (hf : MemLp f 2) (hf1 : MemLp f₁ 2) (hf2 : MemLp f₂ 2) (hg : ∀ n, MemH (g n) (g₁ n) (g₂ n))
    (t0 : Tendsto (fun n => eLpNorm (g n - f) 2) atTop (𝓝 0))
    (t1 : Tendsto (fun n => eLpNorm (g₁ n - f₁) 2) atTop (𝓝 0))
    (t2 : Tendsto (fun n => eLpNorm (g₂ n - f₂) 2) atTop (𝓝 0)) : MemH f f₁ f₂ := by
  have key : ∀ n : ℕ, ∃ φ : ℝ × ℝ → 𝕜, IsTest φ ∧ eLpNorm (φ - g n) 2 < (n : ℝ≥0∞)⁻¹ ∧
      eLpNorm (pd (1, 0) φ - g₁ n) 2 < (n : ℝ≥0∞)⁻¹ ∧
      eLpNorm (pd (0, 1) φ - g₂ n) 2 < (n : ℝ≥0∞)⁻¹ := by
    intro n
    obtain ⟨-, -, -, φ, hφ, s0, s1, s2⟩ := hg n
    have hpos : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
    obtain ⟨m, hm0, hm1, hm2⟩ := ((s0.eventually_lt_const hpos).and
      ((s1.eventually_lt_const hpos).and (s2.eventually_lt_const hpos))).exists
    exact ⟨φ m, hφ m, hm0, hm1, hm2⟩
  choose φ hφ k0 k1 k2 using key
  refine ⟨hf, hf1, hf2, φ, hφ, ?_, ?_, ?_⟩
  exacts [tendsto_eLpNorm_sub_of_close k0 t0, tendsto_eLpNorm_sub_of_close k1 t1,
    tendsto_eLpNorm_sub_of_close k2 t2]

/-- Dominated convergence in `L²` with a square integrable majorant of the errors. -/
private lemma tendsto_eLpNorm_sub_of_dominated {F : ℕ → ℝ × ℝ → 𝕜} {g : ℝ × ℝ → 𝕜}
    {b : ℝ × ℝ → ℝ} (hF : ∀ n, AEStronglyMeasurable (F n)) (hg : AEStronglyMeasurable g)
    (hb : MemLp b 2) (hle : ∀ n x, ‖F n x - g x‖ ≤ b x)
    (hlim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (F n - g) 2) atTop (𝓝 0) := by
  have hm : ∀ n, AEMeasurable (fun x => ‖F n x - g x‖ₑ ^ (2 : ℝ)) := fun n =>
    ((hF n).sub hg).eNorm.pow_const _
  have hfin : ∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hb.eLpNorm_lt_top
    simpa using this.ne
  have hb' : ∀ n, (fun x => ‖F n x - g x‖ₑ ^ (2 : ℝ)) ≤ᵐ[volume] fun x => ‖b x‖ₑ ^ (2 : ℝ) :=
    fun n => Eventually.of_forall fun x => by
      refine ENNReal.rpow_le_rpow ?_ zero_le_two
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hle n x).trans (le_abs_self _))
  have hl : ∀ᵐ x, Tendsto (fun n => ‖F n x - g x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have t : Tendsto (fun n => ‖F n x - g x‖ₑ) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hx)
      simpa [ofReal_norm] using this
    simpa [Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := 2)).tendsto 0).comp t
  have key := tendsto_lintegral_of_dominated_convergence' _ hm hb' hfin hl
  rw [lintegral_zero] at key
  have key' := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp key
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at key'
  refine key'.congr fun n => ?_
  rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top ((hF n).sub hg)]
  simp

/-! ### The gradient and the linear structure of the class of (5.3) [pt:action] -/

/-- Membership in `H¹` depends only on the almost everywhere classes. -/
theorem memH_congr {f f₁ f₂ g g₁ g₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) (h0 : f =ᵐ[volume] g)
    (h1 : f₁ =ᵐ[volume] g₁) (h2 : f₂ =ᵐ[volume] g₂) : MemH g g₁ g₂ := by
  obtain ⟨hf, hf1, hf2, φ, hφ, t0, t1, t2⟩ := h
  refine ⟨hf.ae_eq h0, hf1.ae_eq h1, hf2.ae_eq h2, φ, hφ, ?_, ?_, ?_⟩
  · exact t0.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub h0)
  · exact t1.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub h1)
  · exact t2.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub h2)

/-- `H¹` is a linear space. -/
theorem memH_add_smul {f f₁ f₂ g g₁ g₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) (h' : MemH g g₁ g₂)
    (c : 𝕜) : MemH (f + c • g) (f₁ + c • g₁) (f₂ + c • g₂) := by
  obtain ⟨hf, hf1, hf2, φ, hφ, t0, t1, t2⟩ := h
  obtain ⟨hg, hg1, hg2, χ, hχ, s0, s1, s2⟩ := h'
  refine ⟨hf.add (hg.const_smul c), hf1.add (hg1.const_smul c), hf2.add (hg2.const_smul c),
    fun n => φ n + c • χ n, fun n => isTest_add_smul (hφ n) (hχ n) c, ?_, ?_, ?_⟩
  · exact tendsto_eLpNorm_add_smul t0 s0 c
  · refine (tendsto_eLpNorm_add_smul t1 s1 c).congr fun n => ?_
    rw [pd_add_smul (hφ n) (hχ n) c]
  · refine (tendsto_eLpNorm_add_smul t2 s2 c).congr fun n => ?_
    rw [pd_add_smul (hφ n) (hχ n) c]

/-- `H¹` is a closed subspace of `L² × L² × L²`. -/
theorem memH_closed : ∃ K : Submodule 𝕜 (PiLp 2 fun _ : Fin 3 => Lp 𝕜 2 (volume : Measure (ℝ × ℝ))),
    IsClosed (K : Set (PiLp 2 fun _ : Fin 3 => Lp 𝕜 2 (volume : Measure (ℝ × ℝ)))) ∧
      ∀ v, v ∈ K ↔ MemH (v 0 : ℝ × ℝ → 𝕜) (v 1) (v 2) := by
  have hpz : ∀ e, pd e (0 : ℝ × ℝ → 𝕜) = 0 := fun e => by
    funext x
    simp [pd]
  have hz : MemH (0 : ℝ × ℝ → 𝕜) 0 0 :=
    ⟨MemLp.zero, MemLp.zero, MemLp.zero, fun _ => 0,
      fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, by simp, by simp [hpz], by simp [hpz]⟩
  refine ⟨{ carrier := {v | MemH (v 0 : ℝ × ℝ → 𝕜) (v 1) (v 2)}
            add_mem' := ?_
            zero_mem' := ?_
            smul_mem' := ?_ }, ?_, fun v => Iff.rfl⟩
  · intro a b ha hb
    have := memH_add_smul ha hb (1 : 𝕜)
    simp only [one_smul] at this
    exact memH_congr this (Lp.coeFn_add _ _).symm (Lp.coeFn_add _ _).symm (Lp.coeFn_add _ _).symm
  · exact memH_congr hz (Lp.coeFn_zero _ _ _).symm (Lp.coeFn_zero _ _ _).symm
      (Lp.coeFn_zero _ _ _).symm
  · intro c a ha
    have := memH_add_smul hz ha c
    simp only [zero_add] at this
    exact memH_congr this (Lp.coeFn_smul _ _).symm (Lp.coeFn_smul _ _).symm
      (Lp.coeFn_smul _ _).symm
  · refine IsSeqClosed.isClosed fun v w hv hw => ?_
    have t : ∀ i, Tendsto (fun n => eLpNorm ((v n i : ℝ × ℝ → 𝕜) - (w i : ℝ × ℝ → 𝕜)) 2)
        atTop (𝓝 0) := fun i =>
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
        (((PiLp.continuous_apply 2 _ i).tendsto w).comp hw)
    exact memH_of_tendsto (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) hv (t 0) (t 1) (t 2)

/-- The gradient of a `C¹` element of `H¹` is its classical gradient. -/
theorem memH_grad {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) (h1 : ContDiff ℝ 1 f) :
    f₁ =ᵐ[volume] pd (1, 0) f ∧ f₂ =ᵐ[volume] pd (0, 1) f := by
  obtain ⟨hf, hf1, hf2, φ, hφ, t0, t1, t2⟩ := h
  have key : ∀ (e : ℝ × ℝ) (g : ℝ × ℝ → 𝕜), MemLp g 2 →
      Tendsto (fun n => eLpNorm (pd e (φ n) - g) 2) atTop (𝓝 0) → g =ᵐ[volume] pd e f := by
    intro e g hg t
    have hc : Continuous (pd e f) :=
      (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine ae_eq_of_integral_contDiff_smul_eq (hg.locallyIntegrable one_le_two)
      hc.locallyIntegrable fun ψ hψ hψs => ?_
    have hψt : IsTest ψ := ⟨hψ, hψs⟩
    rw [integral_smul_grad_of_tendsto hf hg hφ t0 t hψt]
    refine (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (f := ψ) (g := f)
      (v := e) ?_ ?_ ?_ (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
      (fun x _ => (h1.differentiable one_ne_zero).differentiableAt)).symm
    · exact ((isTest_continuous_pd hψt e).smul h1.continuous).integrable_of_hasCompactSupport
        (isTest_compact_pd hψt e).smul_right
    · exact (hψ.continuous.smul hc).integrable_of_hasCompactSupport hψs.smul_right
    · exact (hψ.continuous.smul h1.continuous).integrable_of_hasCompactSupport hψs.smul_right
  exact ⟨key _ _ hf1 t1, key _ _ hf2 t2⟩

/-! ### Density of the test functions in the class of (5.3) [pt:action] -/

/-- A directional derivative of a compactly supported Lipschitz function is square integrable. -/
private lemma memLp_pd_of_lipschitz {u : ℝ × ℝ → 𝕜} {K : ℝ≥0} (h : LipschitzWith K u)
    (h0 : HasCompactSupport u) (e : ℝ × ℝ) : MemLp (pd e u) 2 := by
  refine (h0.fderiv_apply (𝕜 := ℝ) e).memLp_of_bound
    (measurable_fderiv_apply_const ℝ u e).aestronglyMeasurable (K * ‖e‖)
    (Eventually.of_forall fun x => ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ h) (norm_nonneg _))

/-- The derivative of the mollification of a Lipschitz function is the mollification of its
almost everywhere derivative. -/
private lemma pd_convolution_of_lipschitz {u : ℝ × ℝ → 𝕜} {K : ℝ≥0} (h : LipschitzWith K u)
    (φ : ContDiffBump (0 : ℝ × ℝ))
    (hv : Differentiable ℝ (convolution (φ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ)
      volume)) (e x : ℝ × ℝ) :
    pd e (convolution (φ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume) x =
      convolution (φ.normed volume) (pd e u) (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  have hη : Continuous (φ.normed volume) := φ.continuous_normed
  have hηc : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (ℝ × ℝ)) x
  have hae : ∀ᵐ t : ℝ × ℝ, DifferentiableAt ℝ u (x - t) :=
    hmp.quasiMeasurePreserving.ae h.ae_differentiableAt
  have hc : ∀ s : ℝ, Continuous fun t : ℝ × ℝ => φ.normed volume t • u (x + s • e - t) :=
    fun s => hη.smul (h.continuous.comp (continuous_const.sub continuous_id))
  have H := (hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := volume)
    (F := fun (s : ℝ) t => φ.normed volume t • u (x + s • e - t))
    (F' := fun t => φ.normed volume t • pd e u (x - t)) (x₀ := 0) (s := Set.univ)
    (bound := fun t => K * ‖e‖ * φ.normed volume t) univ_mem
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport hηc.smul_right)
    (hη.aestronglyMeasurable.smul ((measurable_fderiv_apply_const ℝ u e).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun a _ b _ => by
      have hn : 0 ≤ φ.normed volume t := φ.nonneg_normed _
      have hd : dist (x + a • e - t) (x + b • e - t) = dist a b * ‖e‖ := by
        rw [dist_sub_right, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
      have hl := h.dist_le_mul (x + a • e - t) (x + b • e - t)
      rw [hd] at hl
      rw [dist_smul₀, Real.norm_of_nonneg hn, Real.coe_nnabs,
        abs_of_nonneg (mul_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg e)) hn)]
      exact (mul_le_mul_of_nonneg_left hl hn).trans_eq (by ring))
    ((hη.integrable_of_hasCompactSupport hηc).const_mul _)
    (by
      filter_upwards [hae] with t ht
      have l : HasDerivAt (fun s : ℝ => x + s • e - t) e 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x).sub_const t
      have hfd : HasFDerivAt u (fderiv ℝ u (x - t)) (x + (0 : ℝ) • e - t) := by
        rw [zero_smul, add_zero]
        exact ht.hasFDerivAt
      exact (hfd.comp_hasDerivAt (0 : ℝ) l).const_smul (φ.normed volume t))).2
  have l : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hfd : HasFDerivAt (convolution (φ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume)
      (fderiv ℝ (convolution (φ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume) x)
      (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact (hv x).hasFDerivAt
  have hfun : (fun s : ℝ => ∫ t, φ.normed volume t • u (x + s • e - t)) =
      convolution (φ.normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume ∘
        fun s => x + s • e := by
    funext s
    rw [Function.comp_apply, convolution_lsmul]
  rw [hfun, ← convolution_lsmul] at H
  exact (hfd.comp_hasDerivAt (0 : ℝ) l).unique H

/-- A Lipschitz function of compact support is in `H¹`. -/
theorem memH_of_lipschitz {u : ℝ × ℝ → 𝕜} {K : ℝ≥0} (h : LipschitzWith K u)
    (h0 : HasCompactSupport u) : MemH u (pd (1, 0) u) (pd (0, 1) u) := by
  have hu : MemLp u 2 := h.continuous.memLp_of_hasCompactSupport h0
  have hd := memLp_pd_of_lipschitz h h0
  have hr : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have hr1 : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  let φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun n =>
    ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, half_pos (hr n), half_lt_self (hr n)⟩
  let v : ℕ → ℝ × ℝ → 𝕜 := fun n =>
    convolution ((φ n).normed volume) u (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hv : ∀ n, IsTest (v n) := fun n =>
    ⟨(φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      h.continuous.locallyIntegrable, (φ n).hasCompactSupport_normed.convolution _ h0⟩
  have hD : ∀ (n : ℕ) (e x : ℝ × ℝ), pd e (v n) x =
      convolution ((φ n).normed volume) (pd e u) (ContinuousLinearMap.lsmul ℝ ℝ) volume x :=
    fun n e x => pd_convolution_of_lipschitz h (φ n) ((hv n).1.differentiable (by simp)) e x
  -- the supports of all mollifications lie in one compact set
  have hSc : IsCompact (Metric.cthickening 1 (tsupport u)) := IsCompact.cthickening h0
  have hfar : ∀ x ∉ Metric.cthickening 1 (tsupport u), ∀ n,
      ∀ y ∈ Metric.ball x (φ n).rOut, y ∉ tsupport u := by
    intro x hx n y hy hy'
    refine hx (Metric.mem_cthickening_of_dist_le x y 1 _ hy' ?_)
    rw [dist_comm]
    exact (Metric.mem_ball.1 hy).le.trans (hr1 n)
  have hbound : ∀ c : ℝ, MemLp ((Metric.cthickening 1 (tsupport u)).indicator fun _ => c) 2
      (volume : Measure (ℝ × ℝ)) := fun c =>
    memLp_indicator_const 2 hSc.measurableSet.nullMeasurableSet c (Or.inr hSc.measure_lt_top.ne)
  have hrout : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hnear : ∀ (n : ℕ) (x : ℝ × ℝ), dist (v n x) (u x) ≤ K * (φ n).rOut := fun n x =>
    (φ n).dist_normed_convolution_le h.continuous.aestronglyMeasurable fun y hy =>
      (h.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hy).le K.coe_nonneg)
  have h0v : Tendsto (fun n => eLpNorm (v n - u) 2) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_dominated (fun n => (memLp_of_isTest (hv n)).aestronglyMeasurable)
      hu.aestronglyMeasurable
      (hbound K) (fun n x => ?_) (Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ Metric.cthickening 1 (tsupport u)
      · rw [Set.indicator_of_mem hx, ← dist_eq_norm]
        exact (hnear n x).trans
          (le_of_le_of_eq (mul_le_mul_of_nonneg_left (hr1 n) K.coe_nonneg) (mul_one _))
      · have hux : u x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hx' => hx (Metric.self_subset_cthickening _ hx')
        have : v n x = u x := (φ n).normed_convolution_eq_right fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport (hfar x hx n y hy), hux]
        rw [Set.indicator_of_notMem hx, this, sub_self, norm_zero]
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => hnear n x) ?_
      simpa using hrout.const_mul (K : ℝ)
  have h1v : ∀ e : ℝ × ℝ, Tendsto (fun n => eLpNorm (pd e (v n) - pd e u) 2) atTop (𝓝 0) := by
    intro e
    have hB : ∀ y, ‖pd e u y‖ ≤ K * ‖e‖ := fun y =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ h) (norm_nonneg _))
    refine tendsto_eLpNorm_sub_of_dominated
      (fun n => (memLp_pd_of_isTest (hv n) e).aestronglyMeasurable)
      (hd e).aestronglyMeasurable
      (hbound (2 * (K * ‖e‖))) (fun n x => ?_) ?_
    · by_cases hx : x ∈ Metric.cthickening 1 (tsupport u)
      · rw [Set.indicator_of_mem hx]
        have hv' : ‖pd e (v n) x‖ ≤ K * ‖e‖ := by
          rw [hD n e x, convolution_def]
          refine (norm_integral_le_of_norm_le
            (g := fun t => (φ n).normed volume t * (K * ‖e‖))
            ((φ n).integrable_normed.mul_const _)
            (Eventually.of_forall fun t => ?_)).trans_eq ?_
          · rw [ContinuousLinearMap.lsmul_apply, norm_smul,
              Real.norm_of_nonneg ((φ n).nonneg_normed _)]
            exact mul_le_mul_of_nonneg_left (hB _) ((φ n).nonneg_normed _)
          · rw [integral_mul_const, (φ n).integral_normed, one_mul]
        exact (norm_sub_le _ _).trans (by linarith [hB x])
      · have hz : ∀ y, y ∉ tsupport u → pd e u y = 0 := fun y hy => by
          simp [pd, fderiv_of_notMem_tsupport ℝ hy]
        have hux : pd e u x = 0 := hz x fun hx' => hx (Metric.self_subset_cthickening _ hx')
        have : pd e (v n) x = pd e u x := by
          rw [hD n e x]
          exact (φ n).normed_convolution_eq_right fun y hy => by
            rw [hz y (hfar x hx n y hy), hux]
        rw [Set.indicator_of_notMem hx, this, sub_self, norm_zero]
    · have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
        (φ := φ) (l := atTop) (K := 2) hrout
        (Eventually.of_forall fun n => by
          change ((n : ℝ) + 1)⁻¹ ≤ 2 * (((n : ℝ) + 1)⁻¹ / 2)
          linarith)
        ((hd e).locallyIntegrable one_le_two)
      filter_upwards [this] with x hx
      exact hx.congr fun n => (hD n e x).symm
  exact ⟨hu, hd _, hd _, v, hv, h0v, h1v _, h1v _⟩

/-- A `C¹` function that is square integrable with its gradient is in `H¹`. -/
theorem memH_of_contDiff {u : ℝ × ℝ → 𝕜} (h : ContDiff ℝ 1 u) (h0 : MemLp u 2)
    (h1 : MemLp (pd (1, 0) u) 2) (h2 : MemLp (pd (0, 1) u) 2) :
    MemH u (pd (1, 0) u) (pd (0, 1) u) := by
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let w : ℕ → ℝ × ℝ → 𝕜 := fun n x => χ (a n • x) • u x
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hχ : ContDiff ℝ 1 (χ : ℝ × ℝ → ℝ) := χ.contDiff
  have hχa : ∀ n, ContDiff ℝ 1 fun x => χ (a n • x) := fun n =>
    hχ.comp (contDiff_id.const_smul (a n))
  have hc : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hχa n).smul h
  have hs : ∀ n, HasCompactSupport (w n) := fun n =>
    (χ.hasCompactSupport.comp_smul (ha0 n).ne').smul_right
  have hw : ∀ n, MemH (w n) (pd (1, 0) (w n)) (pd (0, 1) (w n)) := fun n => by
    obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hs n) (hc n)
      one_ne_zero
    exact memH_of_lipschitz hC (hs n)
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv one_ne_zero)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hpd : ∀ n (e x : ℝ × ℝ), pd e (w n) x =
      χ (a n • x) • pd e u x + (a n * fderiv ℝ χ (a n • x) e) • u x := by
    intro n e x
    have d1 : DifferentiableAt ℝ (fun y => χ (a n • y)) x :=
      ((hχa n).differentiable one_ne_zero).differentiableAt
    have d2 : DifferentiableAt ℝ u x := (h.differentiable one_ne_zero).differentiableAt
    change fderiv ℝ (fun y => χ (a n • y) • u y) x e = _
    rw [fderiv_fun_smul d1 d2]
    rw [show (fun y => χ (a n • y)) = (fun y => (χ : ℝ × ℝ → ℝ) (a n • y)) from rfl,
      fderiv_comp_smul]
    rfl
  -- near every point the cut-off function is eventually equal to one
  have hev : ∀ x, ∀ᶠ n in atTop, w n =ᶠ[𝓝 x] u := fun x => by
    have t : Tendsto (fun n => a n • x) atTop (𝓝 0) := by
      simpa [a, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    filter_upwards [t.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
    have : ∀ᶠ y in 𝓝 x, a n • y ∈ Metric.ball (0 : ℝ × ℝ) 1 :=
      (continuous_const_smul (a n)).continuousAt.eventually (Metric.isOpen_ball.mem_nhds hn)
    filter_upwards [this] with y hy
    change χ (a n • y) • u y = u y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
  have hχ01 : ∀ y, ‖χ y - 1‖ ≤ 1 := fun y => by
    have p : 0 ≤ χ y := χ.nonneg
    have q : χ y ≤ 1 := χ.le_one
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsub : ∀ (c : ℝ) (z : 𝕜), c • z - z = (c - 1) • z := fun c z => by
    rw [sub_smul, one_smul]
  have h0w : Tendsto (fun n => eLpNorm (w n - u) 2) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_sub_of_dominated (fun n => (hw n).1.aestronglyMeasurable)
      h0.aestronglyMeasurable h0.norm (fun n x => ?_)
      (Eventually.of_forall fun x => ?_)
    · change ‖χ (a n • x) • u x - u x‖ ≤ ‖u x‖
      rw [hsub, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 _)
    · exact tendsto_const_nhds.congr' ((hev x).mono fun n hn => hn.self_of_nhds.symm)
  have h1w : ∀ e : ℝ × ℝ, MemLp (pd e u) 2 →
      Tendsto (fun n => eLpNorm (pd e (w n) - pd e u) 2) atTop (𝓝 0) := by
    intro e he
    have hm : ∀ n, AEStronglyMeasurable (pd e (w n)) := fun n =>
      (((hc n).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
    refine tendsto_eLpNorm_sub_of_dominated hm he.aestronglyMeasurable
      (he.norm.add (h0.norm.const_mul (C * ‖e‖)))
      (fun n x => ?_) (Eventually.of_forall fun x => ?_)
    · have hk : ‖a n * fderiv ℝ χ (a n • x) e‖ ≤ C * ‖e‖ := by
        rw [norm_mul, Real.norm_of_nonneg (ha0 n).le]
        refine (mul_le_of_le_one_left (norm_nonneg _) (ha1 n)).trans ?_
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
      change _ ≤ ‖pd e u x‖ + C * ‖e‖ * ‖u x‖
      rw [hpd n e x, add_sub_right_comm, hsub]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 _)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ((hev x).mono fun n hn => ?_)
      simp only [pd, hn.fderiv_eq]
  exact memH_of_tendsto h0 h1 h2 hw h0w (h1w _ h1) (h1w _ h2)

end

end AndersonEdge
