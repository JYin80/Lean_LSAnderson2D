module

public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.Response
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuation of the root field for a general base matrix

Openness, smoothness and joint measurability of the root field for `H₀ + diag Z`, the quantitative
continuation of a gapped root and the derivative bounds on the continuation ball.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- A base matrix: real symmetric with `‖H₀‖ ≤ V^{a_H}`. -/
def BaseMat (H0 : Matrix (Site l) (Site l) ℂ) (aH V : ℝ) : Prop :=
  RealSym H0 ∧ OpNormLe H0 (V ^ aH)

open scoped ContDiff

/-! ### The shifted base matrix -/

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem bcont_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem bcont_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- The complex matrix with the real entries `a`. -/
def baseContinuation_ofRe (a : Site l → Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  Matrix.of fun x z => ((a x z : ℝ) : ℂ)

/-- The coordinates `(H₀ + diag Z − M₀, γ e^{−s})` of a state `(H₀, Z, s)` relative to a real base
matrix `M₀`, read through the real parts of the entries. -/
def baseContinuation_psi (M0 : Matrix (Site l) (Site l) ℂ) (γ : ℝ)
    (H0 : Matrix (Site l) (Site l) ℂ) (p : (Site l → ℝ) × ℝ) : (Site l → Site l → ℝ) × ℝ :=
  (fun x z => (respHam' H0 p.1 x z).re - (M0 x z).re, remVar γ p.2)

/-! ### The local branch in a real matrix shift and the width -/

section Branch

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- In a real matrix shift `a` of `H`, the width and the unknown, the diagonal resolvent map is real
analytic wherever the pencil is invertible. -/
private theorem bcont_field_contDiffAt {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {p₀ : (Site l → Site l → ℝ) × ℝ} {w₀ : Site l → ℂ}
    (hdet : (fieldPencil (H + baseContinuation_ofRe p₀.1) E p₀.2 w₀).det ≠ 0) :
    ContDiffAt ℝ ω (fun pw : ((Site l → Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      root_field (H + baseContinuation_ofRe pw.1.1) E pw.1.2 pw.2) (p₀, w₀) := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A : (Site l → Site l → ℝ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := baseContinuation_ofRe
        map_add' := fun a b => by ext x z; simp [baseContinuation_ofRe]
        map_smul' := fun c a => by ext x z; simp [baseContinuation_ofRe, Complex.real_smul] }
  set K : ((Site l → Site l → ℝ) × ℝ) × (Site l → ℂ) → Matrix (Site l) (Site l) ℂ := fun pw =>
    fieldPencil (H + baseContinuation_ofRe pw.1.1) E pw.1.2 pw.2
  have hb : ContDiff ℝ ω (fun pw : ((Site l → Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      baseContinuation_ofRe pw.1.1) :=
    A.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hw : ContDiff ℝ ω (fun pw : ((Site l → Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((pw.1.2 : ℝ) : ℂ) • diagonal pw.2) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).fun_smul
      (D.contDiff.comp contDiff_snd)
  have hK : ContDiff ℝ ω K :=
    ((contDiff_const.add hb).sub contDiff_const).sub hw
  have hU : IsUnit (K (p₀, w₀)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hfun : (fun pw : ((Site l → Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      root_field (H + baseContinuation_ofRe pw.1.1) E pw.1.2 pw.2) =
      fun pw x => Ring.inverse (K pw) x x :=
    funext fun pw => funext fun x => root_field_eq_entry _ E _ _ x
  rw [hfun]
  refine contDiffAt_pi.mpr fun x => ?_
  have hinv : ContDiffAt ℝ ω Ring.inverse (K (p₀, w₀)) := by
    have := contDiffAt_ringInverse ℝ (n := ω) hU.unit
    rwa [hU.unit_spec] at this
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ x x)).contDiff.contDiffAt.comp
    (p₀, w₀) (hinv.comp (p₀, w₀) hK.contDiffAt)

/-- The analytic local branch through a gapped positive root of a real symmetric `H`, in a real
matrix shift `a` of `H` and the width `β` (Jacobian `I − Q`, §5.2.2). -/
private theorem bcont_branch {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    {ν : Site l → ℂ} (hν : IsPositiveRoot H E β ν)
    (hgap : AnalyticGap (analyticQ (fieldPencil H E β ν)⁻¹ β) q) :
    ∃ U ∈ nhds ((0 : Site l → Site l → ℝ), β), ∃ f : (Site l → Site l → ℝ) × ℝ → (Site l → ℂ),
      ContDiffAt ℝ ω f ((0 : Site l → Site l → ℝ), β) ∧ f (0, β) = ν ∧
      ∀ p ∈ U, IsPositiveRoot (H + baseContinuation_ofRe p.1) E p.2 (f p) := by
  classical
  set R : ((Site l → Site l → ℝ) × ℝ) × (Site l → ℂ) → (Site l → ℂ) := fun pw =>
    pw.2 - root_field (H + baseContinuation_ofRe pw.1.1) E pw.1.2 pw.2 with hR_def
  set u₀ : ((Site l → Site l → ℝ) × ℝ) × (Site l → ℂ) := (((0 : Site l → Site l → ℝ), β), ν)
    with hu₀
  have hH0 : H + baseContinuation_ofRe (0 : Site l → Site l → ℝ) = H := by
    ext x z
    simp [baseContinuation_ofRe]
  have hfix : root_field H E β ν = ν := funext fun x => (hν.2.1 x).symm
  have hRu : R u₀ = 0 := by
    simp only [hR_def, hu₀, hH0, hfix, sub_self]
  have hdet0 : (fieldPencil (H + baseContinuation_ofRe u₀.1.1) E u₀.1.2 u₀.2).det ≠ 0 := by
    simp only [hu₀, hH0]
    exact isUnit_iff_ne_zero.mp hν.1
  have hRc : ContDiffAt ℝ ω R u₀ := contDiffAt_snd.sub (bcont_field_contDiffAt hdet0)
  obtain ⟨L, hL, hLQ⟩ := root_field_hasFDerivAt hH hHr hν.1
  have hRw : HasFDerivAt (fun w => R (u₀.1, w))
      (ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ) ν := by
    have hfun : (fun w => R (u₀.1, w)) = fun w => w - root_field H E β w := by
      funext w
      simp only [hR_def, hu₀, hH0]
    rw [hfun]
    exact (hasFDerivAt_id ν).sub (hL.restrictScalars ℝ)
  have hRw' : HasFDerivAt (fun w => R (u₀.1, w))
      ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)) ν :=
    (hRc.differentiableAt (by simp)).hasFDerivAt.comp ν (hasFDerivAt_prodMk_right u₀.1 ν)
  have hEq := hRw'.unique hRw
  set M := ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ with hM
  have hinj : Function.Injective M := by
    intro v₁ v₂ hv
    set v := v₁ - v₂
    have hv0 : M v = 0 := by rw [map_sub, hv, sub_self]
    have hvQ : analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ v = v := by
      rw [← hLQ]
      have : v - L v = 0 := hv0
      exact (sub_eq_zero.mp this).symm
    have hg := hgap v
    rw [hvQ] at hg
    have h0 : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq2 : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
    have hS : ∑ x, ‖v x‖ ^ 2 = 0 := by
      by_contra hpos
      have hp : 0 < ∑ x, ‖v x‖ ^ 2 := lt_of_le_of_ne h0 (Ne.symm hpos)
      have := mul_lt_mul_of_pos_right hq2 hp
      linarith
    have hv00 : v = 0 := funext fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hS x
        (Finset.mem_univ _)
      simpa using this
    exact sub_eq_zero.mp hv00
  have hinv : ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)).IsInvertible := by
    rw [hEq]
    refine ⟨(LinearEquiv.ofInjectiveEndo (M : (Site l → ℂ) →ₗ[ℝ] (Site l → ℂ))
      hinj).toContinuousLinearEquiv, ?_⟩
    ext v
    simp
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set f := hRc.implicitFunction pn hinv with hf_def
  have hf0 : f u₀.1 = u₀.2 := hRc.implicitFunction_apply_self pn hinv
  have hfc : ContDiffAt ℝ ω f u₀.1 := hRc.contDiffAt_implicitFunction pn hinv
  have h1 := hRc.eventually_apply_implicitFunction pn hinv
  have h4 : ∀ᶠ p in nhds u₀.1, ∀ x, 0 < (f p x).im := by
    rw [Filter.eventually_all]
    intro x
    have ht : Filter.Tendsto (fun p => (f p x).im) (nhds u₀.1) (nhds (ν x).im) := by
      have := (Complex.continuous_im.tendsto _).comp
        (((continuous_apply x).tendsto _).comp hfc.continuousAt.tendsto)
      rwa [Function.comp_def, Function.comp_def, hf0] at this
    exact ht.eventually (lt_mem_nhds (hν.2.2 x))
  refine ⟨{p | R (p, f p) = R u₀ ∧ ∀ x, 0 < (f p x).im}, h1.and h4, f, hfc, hf0, ?_⟩
  rintro p ⟨hp1, hp4⟩
  rw [hRu] at hp1
  have hfix' : ∀ x, f p x = root_field (H + baseContinuation_ofRe p.1) E p.2 (f p) x :=
    fun x => congrFun (sub_eq_zero.mp hp1) x
  have hdet : IsUnit (fieldPencil (H + baseContinuation_ofRe p.1) E p.2 (f p)).det := by
    by_contra hn
    have hnu : ¬ IsUnit (fieldPencil (H + baseContinuation_ofRe p.1) E p.2 (f p)) :=
      fun hu => hn ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    have h0 := hfix' 0
    rw [root_field_eq_entry, Ring.inverse_non_unit _ hnu] at h0
    have h5 := hp4 0
    rw [h0] at h5
    simp at h5
  exact ⟨hdet, fun x => hfix' x, hp4⟩

end Branch

/-! ### Joint continuity in the base matrix and the state -/

/-- `‖M v‖² ≤ (Σ |M_xz|²) ‖v‖²` (Frobenius). -/
private theorem bcont_frob (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ (∑ x, ∑ z, ‖M x z‖ ^ 2) * ∑ z, ‖v z‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖(M *ᵥ v) x‖ ≤ ∑ z, ‖M x z‖ * ‖v z‖ := by
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun z _ => norm_mul _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- A perturbation of small Frobenius norm keeps an analytic gap below `1`. -/
private theorem bcont_gap_perturb {Q Q' : Matrix (Site l) (Site l) ℂ} {q₀ t ε : ℝ}
    (hgap : AnalyticGap Q q₀) (ht : 0 < t) (hε : 0 ≤ ε)
    (hF : ∑ x, ∑ z, ‖Q' x z - Q x z‖ ^ 2 ≤ ε) :
    AnalyticGap Q' (Real.sqrt ((1 + t) * q₀ ^ 2 + (1 + 1 / t) * ε)) := by
  intro v
  have hu : t * (1 / t) = 1 := mul_one_div_cancel ht.ne'
  have hu0 : 0 < 1 / t := one_div_pos.mpr ht
  have hpt : ∀ x, ‖(Q' *ᵥ v) x‖ ^ 2 ≤
      (1 + t) * ‖(Q *ᵥ v) x‖ ^ 2 + (1 + 1 / t) * ‖((Q' - Q) *ᵥ v) x‖ ^ 2 := fun x => by
    have he : (Q' *ᵥ v) x = (Q *ᵥ v) x + ((Q' - Q) *ᵥ v) x := by
      rw [sub_mulVec, Pi.sub_apply]
      ring
    have htri := norm_add_le ((Q *ᵥ v) x) (((Q' - Q) *ᵥ v) x)
    rw [← he] at htri
    set a := ‖(Q *ᵥ v) x‖
    set b := ‖((Q' - Q) *ᵥ v) x‖
    have h0 : 0 ≤ ‖(Q' *ᵥ v) x‖ := norm_nonneg _
    have hsq := pow_le_pow_left₀ h0 htri 2
    nlinarith [mul_nonneg hu0.le (sq_nonneg (t * a - b))]
  have hS : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfro := bcont_frob (Q' - Q) v
  simp only [Matrix.sub_apply] at hfro
  have h2 : ∑ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 ≤ ε * ∑ x, ‖v x‖ ^ 2 :=
    hfro.trans (mul_le_mul_of_nonneg_right hF hS)
  rw [Real.sq_sqrt (by positivity)]
  calc ∑ x, ‖(Q' *ᵥ v) x‖ ^ 2
      ≤ ∑ x, ((1 + t) * ‖(Q *ᵥ v) x‖ ^ 2 + (1 + 1 / t) * ‖((Q' - Q) *ᵥ v) x‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (1 + t) * (∑ x, ‖(Q *ᵥ v) x‖ ^ 2) + (1 + 1 / t) * ∑ x, ‖((Q' - Q) *ᵥ v) x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 + t) * (q₀ ^ 2 * ∑ x, ‖v x‖ ^ 2) + (1 + 1 / t) * (ε * ∑ x, ‖v x‖ ^ 2) := by
        gcongr
        exact hgap v
    _ = ((1 + t) * q₀ ^ 2 + (1 + 1 / t) * ε) * ∑ x, ‖v x‖ ^ 2 := by ring

omit [NeZero l] in
/-- `(H₀, Z, s) ↦ H₀ + diag Z` is continuous on real symmetric base matrices. -/
private theorem bcont_ham_continuous :
    Continuous fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      respHam' x.1.1 x.2.1 :=
  (continuous_subtypeVal.comp continuous_fst).add (Continuous.matrix_diagonal
    (continuous_pi fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))

omit [NeZero l] in
/-- The coordinates of a state relative to `M₀` depend continuously on the state. -/
private theorem bcont_psi_continuous (M0 : Matrix (Site l) (Site l) ℂ) (γ : ℝ) :
    Continuous fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      baseContinuation_psi M0 γ x.1.1 x.2 :=
  (continuous_pi fun i => continuous_pi fun j =>
    (Complex.continuous_re.comp (bcont_ham_continuous.matrix_elem i j)).sub continuous_const).prodMk
    (continuous_const.mul (Real.continuous_exp.comp (continuous_snd.comp continuous_snd).neg))

/-- Near a state `(H₀, Z₀, s₀)` of the domain, the root field is the analytic branch through the
gapped root, read in the coordinates relative to `H₀ + diag Z₀`, and the states stay in the
domain. -/
private theorem bcont_joint {E γ : ℝ} (hγ : 0 < γ) {H₀ : Matrix (Site l) (Site l) ℂ}
    (hH₀ : RealSym H₀) {p₀ : (Site l → ℝ) × ℝ} (hp₀ : p₀ ∈ rootDomain' H₀ E γ) :
    ∃ f : (Site l → Site l → ℝ) × ℝ → (Site l → ℂ),
      ContDiffAt ℝ ω f (baseContinuation_psi (respHam' H₀ p₀.1) γ H₀ p₀) ∧
      ∀ᶠ x in nhds ((⟨H₀, hH₀⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), p₀),
        x.2 ∈ rootDomain' x.1.1 E γ ∧
          rootField' x.1.1 E γ x.2 = f (baseContinuation_psi (respHam' H₀ p₀.1) γ x.1.1 x.2) := by
  obtain ⟨ν₀, q₀, hr, hq0, hq1, hgap⟩ := hp₀
  set M₀ := respHam' H₀ p₀.1 with hM₀
  set β₀ := remVar γ p₀.2 with hβ₀def
  obtain ⟨U, hU, f, hf, hf0, hfr⟩ :=
    bcont_branch (bcont_herm hH₀ p₀.1) (bcont_real hH₀ p₀.1) ⟨hq0, hq1⟩ hr hgap
  set x₀ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) := (⟨H₀, hH₀⟩, p₀)
  set Ψ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) →
      (Site l → Site l → ℝ) × ℝ := fun x => baseContinuation_psi M₀ γ x.1.1 x.2 with hΨdef
  have hΨc : Continuous Ψ := bcont_psi_continuous M₀ γ
  have hΨ0 : Ψ x₀ = (0, β₀) := by
    simp only [hΨdef, baseContinuation_psi, x₀, hM₀, sub_self, β₀]
    rfl
  have hU' : U ∈ nhds (Ψ x₀) := by rwa [hΨ0]
  have hUΨ : ∀ᶠ x in nhds x₀, Ψ x ∈ U := hΨc.continuousAt.preimage_mem_nhds hU'
  have hH : ∀ x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ),
      M₀ + baseContinuation_ofRe (Ψ x).1 = respHam' x.1.1 x.2.1 := fun x => by
    ext i j
    apply Complex.ext
    · simp [hΨdef, baseContinuation_ofRe, baseContinuation_psi]
    · simp only [Matrix.add_apply, baseContinuation_ofRe, Matrix.of_apply, Complex.add_im,
        Complex.ofReal_im, add_zero, hM₀]
      rw [bcont_real hH₀ p₀.1 i j, bcont_real x.1.2 x.2.1 i j]
  have hroot : ∀ᶠ x in nhds x₀,
      IsPositiveRoot (respHam' x.1.1 x.2.1) E (remVar γ x.2.2) (f (Ψ x)) :=
    hUΨ.mono fun x hx => by
      have := hfr _ hx
      rwa [hH] at this
  set K : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) →
      Matrix (Site l) (Site l) ℂ :=
    fun x => fieldPencil (respHam' x.1.1 x.2.1) E (remVar γ x.2.2) (f (Ψ x)) with hKdef
  set Qp : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) →
      Matrix (Site l) (Site l) ℂ :=
    fun x => analyticQ (K x)⁻¹ (remVar γ x.2.2) with hQdef
  have hfΨ : f (Ψ x₀) = ν₀ := by rw [hΨ0, hf0]
  have hK0 : K x₀ = fieldPencil M₀ E β₀ ν₀ := by simp only [hKdef, hfΨ, x₀, hM₀, β₀]
  have hQ0 : Qp x₀ = analyticQ (fieldPencil M₀ E β₀ ν₀)⁻¹ β₀ := by
    simp only [hQdef, hK0, β₀, x₀]
  have hfa : ContinuousAt f (Ψ x₀) := by rw [hΨ0]; exact hf.continuousAt
  have hfc : ContinuousAt (fun x => f (Ψ x)) x₀ := hfa.comp hΨc.continuousAt
  have hβc : Continuous fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => remVar γ x.2.2 :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_snd.comp continuous_snd).neg)
  have hKc : ContinuousAt K x₀ := by
    have hd : ContinuousAt (fun x => diagonal (f (Ψ x))) x₀ := by
      have hdc : Continuous fun w : Site l → ℂ => diagonal w :=
        Continuous.matrix_diagonal continuous_id
      exact hdc.continuousAt.comp hfc
    exact ((bcont_ham_continuous.continuousAt.sub continuous_const.continuousAt).sub
      ((Complex.continuous_ofReal.comp hβc).continuousAt.smul hd))
  have hdet : (K x₀).det ≠ 0 := by
    rw [hK0]
    exact isUnit_iff_ne_zero.mp hr.1
  have hinvc : ContinuousAt (fun x => (K x)⁻¹) x₀ := by
    refine (continuousAt_matrix_inv _ ?_).comp hKc
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hQc : ∀ x z, ContinuousAt (fun y => Qp y x z) x₀ := fun x z => by
    have hentry : Continuous fun M : Matrix (Site l) (Site l) ℂ => M x z :=
      (continuous_apply z).comp (continuous_apply x)
    have he : ContinuousAt (fun y => (K y)⁻¹ x z) x₀ := hentry.continuousAt.comp hinvc
    exact (Complex.continuous_ofReal.comp hβc).continuousAt.mul (he.pow 2)
  set Fp : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) → ℝ :=
    fun y => ∑ x, ∑ z, ‖Qp y x z - Qp x₀ x z‖ ^ 2 with hFdef
  have hFc : ContinuousAt Fp x₀ := by
    have : ∀ x z, ContinuousAt (fun y => ‖Qp y x z - Qp x₀ x z‖ ^ 2) x₀ :=
      fun x z => ((hQc x z).sub continuousAt_const).norm.pow 2
    exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun z _ => this x z
  have hF0 : Fp x₀ = 0 := by simp [hFdef]
  have hq2 : q₀ ^ 2 < 1 := by nlinarith
  set t : ℝ := (1 - q₀ ^ 2) / 2 with htdef
  have ht : 0 < t := by rw [htdef]; linarith
  set ε : ℝ := (1 - q₀ ^ 2) / 4 / (1 + 1 / t) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hFε : ∀ᶠ y in nhds x₀, Fp y < ε := hFc.eventually (gt_mem_nhds (by rw [hF0]; exact hε))
  set q' := Real.sqrt ((1 + t) * q₀ ^ 2 + (1 + 1 / t) * ε) with hq'def
  have hq'0 : 0 ≤ q' := Real.sqrt_nonneg _
  have hq'1 : q' < 1 := by
    rw [hq'def, Real.sqrt_lt' one_pos, one_pow]
    have he : (1 + 1 / t) * ε = (1 - q₀ ^ 2) / 4 := by
      rw [hεdef]
      field_simp
    rw [he, htdef]
    nlinarith [sq_nonneg q₀]
  have hΨp : baseContinuation_psi (respHam' H₀ p₀.1) γ H₀ p₀ = Ψ x₀ := rfl
  refine ⟨f, by rw [hΨp, hΨ0]; exact hf, ?_⟩
  filter_upwards [hroot, hFε] with x h1 h2
  have hg : AnalyticGap (Qp x) q' :=
    bcont_gap_perturb (by rw [hQ0]; exact hgap) ht hε.le h2.le
  exact rootField_eq' (p := x.2) x.1.2 ⟨h1, hq'0, hq'1, hg⟩ hγ

/-- For fixed real symmetric `H₀`, the coordinates of `(H₀, Z, s)` are smooth in `(Z, s)`. -/
private theorem bcont_psi_contDiff (M0 H0 : Matrix (Site l) (Site l) ℂ) (γ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : (Site l → ℝ) × ℝ => baseContinuation_psi M0 γ H0 p := by
  unfold baseContinuation_psi
  refine ContDiff.prodMk (contDiff_pi.mpr fun x => contDiff_pi.mpr fun z => ?_)
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))
  have e : (fun p : (Site l → ℝ) × ℝ => (respHam' H0 p.1 x z).re - (M0 x z).re) =
      fun p => (H0 x z).re + (if x = z then p.1 x else 0) - (M0 x z).re := by
    funext p
    by_cases h : x = z
    · subst h
      simp [respHam']
    · simp [respHam', h]
  rw [e]
  by_cases h : x = z
  · simp only [h, ↓reduceIte]
    exact (contDiff_const.add ((contDiff_pi.mp contDiff_id z).comp contDiff_fst)).sub contDiff_const
  · simp only [h, ↓reduceIte, add_zero]
    exact contDiff_const

/-- For real symmetric `H₀` the domain is open and the root field is smooth on it. -/
private theorem bcont_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) :
    IsOpen (rootDomain' H0 E γ) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (rootField' H0 E γ) (rootDomain' H0 E γ) :=
        by
  have hloc : ∀ p₀ ∈ rootDomain' H0 E γ, ∃ g : (Site l → ℝ) × ℝ → (Site l → ℂ),
      ContDiffAt ℝ (⊤ : ℕ∞) g p₀ ∧
        ∀ᶠ p in nhds p₀, p ∈ rootDomain' H0 E γ ∧ rootField' H0 E γ p = g p := by
    intro p₀ hp₀
    obtain ⟨f, hf, hev⟩ := bcont_joint hγ hH hp₀
    have hι : Continuous fun p : (Site l → ℝ) × ℝ =>
        ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), p) :=
      continuous_const.prodMk continuous_id
    refine ⟨fun p => f (baseContinuation_psi (respHam' H0 p₀.1) γ H0 p),
      (hf.of_le le_top).comp p₀ (bcont_psi_contDiff _ H0 γ).contDiffAt,
      (hι.tendsto p₀).eventually hev⟩
  have hopen : IsOpen (rootDomain' H0 E γ) := by
    refine isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => ?_
    obtain ⟨g, -, hg⟩ := hloc p₀ hp₀
    exact Filter.mem_of_superset hg fun p hp => hp.1
  refine ⟨hopen, fun p₀ hp₀ => ?_⟩
  obtain ⟨g, hgc, hg⟩ := hloc p₀ hp₀
  exact (hgc.congr_of_eventuallyEq (hg.mono fun p hp => hp.2)).contDiffWithinAt

/-- The root field is Borel jointly in the real symmetric base matrix and the state. -/
private theorem bcont_measurable {E γ : ℝ} (hγ : 0 < γ) :
    Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      rootField' q.1.1 E γ q.2 := by
  classical
  set D : Set ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ)) :=
    {x | x.2 ∈ rootDomain' x.1.1 E γ} with hD
  have hopen : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr fun x₀ hx₀ => ?_
    obtain ⟨f, -, hev⟩ := bcont_joint hγ x₀.1.2 hx₀
    exact Filter.mem_of_superset hev fun x hx => hx.1
  have hcont : ContinuousOn (fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => rootField' x.1.1 E γ x.2) D := fun x₀ hx₀ => by
    obtain ⟨f, hf, hev⟩ := bcont_joint hγ x₀.1.2 hx₀
    have hc : ContinuousAt (fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℝ) × ℝ) => f (baseContinuation_psi (respHam' x₀.1.1 x₀.2.1) γ x.1.1 x.2))
        x₀ :=
      ContinuousAt.comp (x := x₀) (f := fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        ((Site l → ℝ) × ℝ) => baseContinuation_psi (respHam' x₀.1.1 x₀.2.1) γ x.1.1 x.2)
        hf.continuousAt (bcont_psi_continuous _ γ).continuousAt
    exact (hc.congr (hev.mono fun x hx => hx.2.symm)).continuousWithinAt
  have he : (fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      rootField' x.1.1 E γ x.2) = D.piecewise (fun x => rootField' x.1.1 E γ x.2) 0 := by
    funext x
    by_cases hx : x ∈ D
    · simp [Set.piecewise, hx]
    · have hx' : x.2 ∉ rootDomain' x.1.1 E γ := hx
      simp only [Set.piecewise, hx, ↓reduceIte, Pi.zero_apply]
      unfold rootField'
      rw [dite_eq_right_of_eq_false (eq_false hx')]
  rw [he]
  exact hcont.measurable_piecewise continuousOn_const hopen.measurableSet

/-- Matrix inversion is Borel. -/
private theorem bcont_inv_measurable :
    Measurable fun M : Matrix (Site l) (Site l) ℂ => M⁻¹ := by
  classical
  set s : Set (Matrix (Site l) (Site l) ℂ) := {M | M.det ≠ 0} with hs
  have hso : IsOpen s := isOpen_ne.preimage (continuous_id.matrix_det)
  have he : (fun M : Matrix (Site l) (Site l) ℂ => M⁻¹) = s.piecewise (fun M => M⁻¹) 0 := by
    funext M
    by_cases hM : M ∈ s
    · simp [Set.piecewise, hM]
    · simp only [Set.piecewise, hM, ↓reduceIte, Pi.zero_apply]
      have : ¬ IsUnit M.det := fun hu => hM hu.ne_zero
      exact Matrix.nonsing_inv_apply_not_isUnit M this
  rw [he]
  refine ContinuousOn.measurable_piecewise (fun M hM => ?_) continuousOn_const hso.measurableSet
  refine (continuousAt_matrix_inv _ ?_).continuousWithinAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hM

/-- For real symmetric `H₀` the domain is open and the root field is smooth on it; the root field
and the resolvent are Borel jointly in the real symmetric base matrix and the state. -/
theorem rootField_smooth' {l : ℕ} [NeZero l] (E γ : ℝ) (hγ : 0 < γ) :
    (∀ H0 : Matrix (Site l) (Site l) ℂ, RealSym H0 → IsOpen (rootDomain' H0 E γ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (rootField' H0 E γ) (rootDomain' H0 E γ)) ∧
    (Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      rootField' q.1.1 E γ q.2) ∧
    Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      stateG' q.1.1 E γ q.2 := by
  have hrf := bcont_measurable (l := l) (E := E) hγ
  refine ⟨fun H0 hH => bcont_smooth hH hγ, hrf, ?_⟩
  have hP : Continuous fun xw : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ)) × (Site l → ℂ) =>
      fieldPencil (respHam' xw.1.1.1 xw.1.2.1) E (remVar γ xw.1.2.2) xw.2 := by
    unfold fieldPencil
    exact ((bcont_ham_continuous.comp continuous_fst).sub continuous_const).sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst)).neg))).smul
        (Continuous.matrix_diagonal continuous_snd))
  exact bcont_inv_measurable.comp (hP.measurable.comp (measurable_id.prodMk hrf))

/-! ## Quantitative continuation -/

section Cont

open scoped Matrix.Norms.L2Operator

variable {H0 : Matrix (Site l) (Site l) ℂ}

local notation "l2n " v:max => ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖

/-! ### Euclidean operator norms of matrices -/

private theorem bcont_l2_sq (v : Site l → ℂ) : (l2n v) ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private theorem bcont_mulVec_le (A : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    l2n (A *ᵥ v) ≤ ‖A‖ * l2n v := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

private theorem bcont_gap_of_norm {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (h : ‖A‖ ≤ c) :
    AnalyticGap A c := by
  intro v
  have h1 : l2n (A *ᵥ v) ≤ c * l2n v :=
    (bcont_mulVec_le A v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← bcont_l2_sq, ← bcont_l2_sq]
  calc (l2n (A *ᵥ v)) ^ 2 ≤ (c * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = c ^ 2 * (l2n v) ^ 2 := by ring

private theorem bcont_norm_of_gap {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : AnalyticGap A c) : ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  have e1 : Matrix.toEuclideanCLM (n := Site l) (𝕜 := ℂ) A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  have e2 : (WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ (Site l)) = x := rfl
  rw [← bcont_l2_sq, ← bcont_l2_sq, e2] at h1
  rw [e1]
  have h2 : (l2n (A *ᵥ x.ofLp)) ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp h2

private theorem bcont_l2_single (x : Site l) : l2n (Pi.single x (1 : ℂ)) = 1 := by
  simp

/-- Column sums of squares are at most the squared operator norm. -/
private theorem bcont_col_sq (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, ‖A z x‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := bcont_mulVec_le A (Pi.single x 1)
  rw [bcont_l2_single, mul_one] at h
  have e : A *ᵥ Pi.single x 1 = fun z => A z x := by
    funext z
    simp [mulVec_single]
  rw [e] at h
  rw [← bcont_l2_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem bcont_row_sq (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, ‖A x z‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := bcont_col_sq Aᴴ x
  rw [Matrix.l2_opNorm_conjTranspose] at h
  simpa [conjTranspose_apply] using h

private theorem bcont_entry_le (A : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ‖A x z‖ ≤ ‖A‖ := by
  have h1 : ‖A x z‖ ^ 2 ≤ ∑ z', ‖A x z'‖ ^ 2 :=
    Finset.single_le_sum (f := fun z' => ‖A x z'‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (h1.trans (bcont_row_sq A x))

/-- If `K G = 1` and `a ‖v‖ ≤ ‖K v‖` for all `v`, then `‖G‖ ≤ 1/a`. -/
private theorem bcont_inv_norm {K G : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hKG : K * G = 1) (hlow : ∀ v, a * l2n v ≤ l2n (K *ᵥ v)) : ‖G‖ ≤ 1 / a := by
  refine bcont_norm_of_gap (by positivity) fun v => ?_
  have h1 := hlow (G *ᵥ v)
  rw [mulVec_mulVec, hKG, one_mulVec] at h1
  have h2 : l2n (G *ᵥ v) ≤ 1 / a * l2n v := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]
    linarith
  rw [← bcont_l2_sq, ← bcont_l2_sq]
  calc (l2n (G *ᵥ v)) ^ 2 ≤ (1 / a * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (1 / a) ^ 2 * (l2n v) ^ 2 := by ring

/-- Schur test: row and column sums of absolute values at most `a` give `‖M‖ ≤ a`. -/
private theorem bcont_schur (M : Matrix (Site l) (Site l) ℂ) {a : ℝ}
    (hr : ∀ x, ∑ z, ‖M x z‖ ≤ a) (hc : ∀ z, ∑ x, ‖M x z‖ ≤ a) : ‖M‖ ≤ a := by
  have ha : 0 ≤ a := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hr 0)
  refine bcont_norm_of_gap ha fun v => ?_
  have hx : ∀ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := fun x => by
    have h1 : ‖(M *ᵥ v) x‖ ≤ ∑ z, ‖M x z‖ * ‖v z‖ := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun z _ => norm_mul _ _
    have h2 : (∑ z, ‖M x z‖ * ‖v z‖) ^ 2 ≤
        (∑ z, ‖M x z‖) * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => Real.sqrt ‖M x z‖)
        (fun z => Real.sqrt ‖M x z‖ * ‖v z‖)
      have e1 : ∀ z, Real.sqrt ‖M x z‖ * (Real.sqrt ‖M x z‖ * ‖v z‖) = ‖M x z‖ * ‖v z‖ :=
        fun z => by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ z, Real.sqrt ‖M x z‖ ^ 2 = ‖M x z‖ := fun z => Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ z, (Real.sqrt ‖M x z‖ * ‖v z‖) ^ 2 = ‖M x z‖ * ‖v z‖ ^ 2 := fun z => by
        rw [mul_pow, e2]
      simp only [e1, e2, e3] at this
      exact this
    have h3 : 0 ≤ ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    calc ‖(M *ᵥ v) x‖ ^ 2 ≤ (∑ z, ‖M x z‖ * ‖v z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ z, ‖M x z‖) * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := h2
      _ ≤ a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := mul_le_mul_of_nonneg_right (hr x) h3
  calc ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ ∑ x, a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => hx x
    _ = a * ∑ z, (∑ x, ‖M x z‖) * ‖v z‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ a * ∑ z, a * ‖v z‖ ^ 2 := by
        gcongr with z
        exact hc z
    _ = a ^ 2 * ∑ x, ‖v x‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The entrywise product obeys `‖A ∘ B‖ ≤ ‖A‖ ‖B‖`. -/
private theorem bcont_hadamard (A B : Matrix (Site l) (Site l) ℂ) :
    ‖Matrix.of fun x z => A x z * B x z‖ ≤ ‖A‖ * ‖B‖ := by
  have key : ∀ (f g : Site l → ℂ), ∑ z, ‖f z‖ ^ 2 ≤ ‖A‖ ^ 2 → ∑ z, ‖g z‖ ^ 2 ≤ ‖B‖ ^ 2 →
      ∑ z, ‖f z * g z‖ ≤ ‖A‖ * ‖B‖ := fun f g hf hg => by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => ‖f z‖) (fun z => ‖g z‖)
    simp only [← norm_mul] at this
    refine this.trans ?_
    gcongr
    · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hf⟩
    · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hg⟩
  refine bcont_schur _ (fun x => ?_) (fun z => ?_)
  · simpa using key (fun z => A x z) (fun z => B x z) (bcont_row_sq A x) (bcont_row_sq B x)
  · simpa using key (fun x => A x z) (fun x => B x z) (bcont_col_sq A z) (bcont_col_sq B z)

/-- `‖Q(G', b') − Q(G, b)‖ ≤ |b'| ‖G' − G‖ (‖G'‖ + ‖G‖) + |b' − b| ‖G‖²`. -/
private theorem bcont_Q_sub (G G' : Matrix (Site l) (Site l) ℂ) (b b' : ℝ) :
    ‖analyticQ G' b' - analyticQ G b‖ ≤
      |b'| * (‖G' - G‖ * (‖G'‖ + ‖G‖)) + |b' - b| * (‖G‖ * ‖G‖) := by
  have e : analyticQ G' b' - analyticQ G b =
      (b' : ℂ) • (Matrix.of fun x z => (G' - G) x z * (G' + G) x z) +
        ((b' - b : ℝ) : ℂ) • (Matrix.of fun x z => G x z * G x z) := by
    ext x z
    simp only [analyticQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact (bcont_hadamard _ _).trans (by gcongr; exact norm_add_le _ _)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact bcont_hadamard _ _

/-! ### The pencil and its resolvent -/

/-- `η ‖v‖ ≤ ‖(H − E − b[w]) v‖` when `η ≤ b Im w` coordinatewise and `H` is Hermitian. -/
private theorem bcont_pencil_low {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E b η : ℝ} {w : Site l → ℂ} (hη : ∀ z, η ≤ b * (w z).im) (v : Site l → ℂ) :
    η * l2n v ≤ l2n (fieldPencil H E b w *ᵥ v) := by
  set K := fieldPencil H E b w with hK
  have hHv : (star v ⬝ᵥ H *ᵥ v).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH v
  have hdv : (star v ⬝ᵥ (diagonal (fun z => (E : ℂ) + (b : ℂ) * w z) *ᵥ v)).im =
      ∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  have him : (star v ⬝ᵥ K *ᵥ v).im = -∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    rw [hK, root_pencil_eq, sub_mulVec, dotProduct_sub, Complex.sub_im, hHv, hdv, zero_sub]
  have hinner : ‖star v ⬝ᵥ K *ᵥ v‖ ≤ l2n v * l2n (K *ᵥ v) := by
    have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
      (WithLp.toLp 2 (K *ᵥ v))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have hsum : η * (l2n v) ^ 2 ≤ ∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    rw [bcont_l2_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hη i) (sq_nonneg _)
  have h2 : η * (l2n v) ^ 2 ≤ l2n v * l2n (K *ᵥ v) := by
    refine hsum.trans ?_
    have := Complex.abs_im_le_norm (star v ⬝ᵥ K *ᵥ v)
    rw [him, abs_neg] at this
    exact (le_abs_self _).trans (this.trans hinner)
  rcases (norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have : l2n v * (η * l2n v) ≤ l2n v * l2n (K *ᵥ v) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- The resolvent bound `‖(H − E − b[w])⁻¹‖ ≤ 1/η` when `0 < η ≤ b Im w`. -/
private theorem bcont_resolvent_le {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E b η : ℝ} {w : Site l → ℂ} (hη0 : 0 < η) (hη : ∀ z, η ≤ b * (w z).im)
    (hdet : IsUnit (fieldPencil H E b w).det) : ‖(fieldPencil H E b w)⁻¹‖ ≤ 1 / η :=
  bcont_inv_norm hη0 (mul_nonsing_inv _ hdet) (bcont_pencil_low hH hη)

/-- A lower bound `a ‖v‖ ≤ ‖M v‖` with `a > 0` makes `M` invertible. -/
private theorem bcont_det_of_low {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ v, a * l2n v ≤ l2n (M *ᵥ v)) : IsUnit M.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hlow v
  rw [hv] at h1
  have h2 : l2n v = 0 := by
    have : a * l2n v ≤ 0 := by simpa using h1
    have hn := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
    nlinarith
  apply hv0
  have := (norm_eq_zero.mp h2)
  simpa using congrArg WithLp.ofLp this

/-! ### Algebra of pencils and resolvents -/

private theorem bcont_inv_sub {K K' : Matrix (Site l) (Site l) ℂ} (hK : IsUnit K.det)
    (hK' : IsUnit K'.det) : K⁻¹ - K'⁻¹ = K⁻¹ * (K' - K) * K'⁻¹ := by
  rw [mul_sub, sub_mul, nonsing_inv_mul _ hK, one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hK',
    mul_one]

omit [NeZero l] in
private theorem bcont_pencil_sub (Y Y' : Site l → ℝ) (E b b' : ℝ) (w w' : Site l → ℂ) :
    fieldPencil (respHam' H0 Y) E b w - fieldPencil (respHam' H0 Y') E b' w' =
      diagonal (fun z => ((Y z - Y' z : ℝ) : ℂ) - ((b : ℂ) * w z - (b' : ℂ) * w' z)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', diagonal_apply_ne _ h, one_apply_ne h]

private theorem bcont_pencil_sub_norm (Y Y' : Site l → ℝ) (E b b' : ℝ) (w w' : Site l → ℂ)
    {c : ℝ} (h : ∀ z, |Y z - Y' z| + ‖(b : ℂ) * w z - (b' : ℂ) * w' z‖ ≤ c) :
    ‖fieldPencil (respHam' H0 Y) E b w - fieldPencil (respHam' H0 Y') E b' w'‖ ≤ c := by
  have hc : 0 ≤ c := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans (h 0)
  rw [bcont_pencil_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun z => ?_
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h z

omit [NeZero l] in
private theorem bcont_smul_sub (b b' : ℝ) (a a' : ℂ) :
    ‖(b : ℂ) * a - (b' : ℂ) * a'‖ ≤ |b| * ‖a - a'‖ + |b - b'| * ‖a'‖ := by
  have e : (b : ℂ) * a - (b' : ℂ) * a' = (b : ℂ) * (a - a') + ((b - b' : ℝ) : ℂ) * a' := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- Row sums bound the sup-norm action. -/
private theorem bcont_rows_mulVec {R : Matrix (Site l) (Site l) ℂ} {B : ℝ}
    (hR : ∀ x, ∑ z, ‖R x z‖ ≤ B) (v : Site l → ℂ) : ‖R *ᵥ v‖ ≤ B * ‖v‖ := by
  have hB : 0 ≤ B := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hR 0)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr fun x => ?_
  simp only [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z, ‖R x z * v z‖ ≤ ∑ z, ‖R x z‖ * ‖v‖ := Finset.sum_le_sum fun z _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v z) (norm_nonneg _)
    _ = (∑ z, ‖R x z‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _)

/-- The diagonal of a matrix has sup norm at most its operator norm. -/
private theorem bcont_diag_le (M : Matrix (Site l) (Site l) ℂ) : ‖fun x => M x x‖ ≤ ‖M‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => bcont_entry_le M x x

/-- For symmetric `G`, `(β G∘G) v = diag (β G diag(v) G)`. -/
private theorem bcont_Q_mulVec {G : Matrix (Site l) (Site l) ℂ} (hsym : ∀ x z, G z x = G x z)
    (b : ℝ) (v : Site l → ℂ) :
    analyticQ G b *ᵥ v = fun x => ((b : ℂ) • (G * diagonal v * G)) x x := by
  funext x
  rw [Matrix.smul_apply, Matrix.mul_apply]
  simp only [mulVec, dotProduct, analyticQ, Matrix.of_apply, smul_eq_mul, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hsym z x]
  ring

/-! ### Base data and the Newton–Kantorovich step -/

/-- Base data of the continuation for `H₀ + diag Z`: a positive root `ν` at the state `(Z, β)` with
analytic gap `0 ≤ q < 1`, a scale `Λ ≥ 1` bounding `1/β`, `1/Im ν`, `|ν|`, `1/(1 − q)` and the side
`l`, with `β ≤ 1`, and `H₀` real symmetric. -/
def baseContinuation_Base (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) (E β q Λ : ℝ)
    (ν : Site l → ℂ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ 1 ≤ Λ ∧ 1 ≤ Λ * β ∧ 0 ≤ q ∧ 1 ≤ Λ * (1 - q) ∧
    IsPositiveRoot (respHam' H0 Z) E β ν ∧ (∀ x, 1 ≤ Λ * (ν x).im) ∧ (∀ x, ‖ν x‖ ≤ Λ) ∧
    AnalyticGap (analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β) q ∧ RealSym H0 ∧ (l : ℝ) ≤ Λ

private theorem bcont_base_facts {Z : Site l → ℝ} {E β q Λ : ℝ} {ν : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E β q Λ ν) :
    IsUnit (fieldPencil (respHam' H0 Z) E β ν).det ∧
      ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹‖ ≤ Λ ^ 2 ∧
      (∀ x z, (fieldPencil (respHam' H0 Z) E β ν)⁻¹ z x = (fieldPencil (respHam' H0 Z) E β ν)⁻¹ x z)
          ∧
      ‖analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β‖ ≤ q ∧
      IsUnit (1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β).det ∧
      (∀ x, ∑ z, ‖(1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β)⁻¹ x z‖ ≤ 512 * Λ ^ 8) :=
          by
  obtain ⟨hβ0, hβ1, hΛ, hΛβ, hq0, hΛq, hν, hm, -, hgap, hH, hl⟩ := h
  set K := fieldPencil (respHam' H0 Z) E β ν
  set G := K⁻¹
  set Q := analyticQ G β
  have hΛ0 : 0 < Λ := by linarith
  have hdet : IsUnit K.det := hν.1
  have hη : ∀ z, 1 / Λ ^ 2 ≤ β * (ν z).im := fun z => by
    have h1 : 1 / Λ ≤ β := by rw [div_le_iff₀ hΛ0]; linarith
    have h2 : 1 / Λ ≤ (ν z).im := by rw [div_le_iff₀ hΛ0]; linarith [hm z]
    calc 1 / Λ ^ 2 = 1 / Λ * (1 / Λ) := by ring
      _ ≤ β * (ν z).im := mul_le_mul h1 h2 (by positivity) hβ0.le
  have hη0 : (0 : ℝ) < 1 / Λ ^ 2 := by positivity
  have hη1 : 1 / Λ ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hG : ‖G‖ ≤ Λ ^ 2 := by
    have := bcont_resolvent_le (bcont_herm hH Z) hη0 hη hdet
    rwa [one_div_one_div] at this
  have hsym : ∀ x z, G z x = G x z := root_resolvent_symm (bcont_herm hH Z) (bcont_real hH Z) hdet
  have hq1 : q < 1 := by nlinarith
  have hQ : ‖Q‖ ≤ q := bcont_norm_of_gap hq0 hgap
  have hlowQ : ∀ v, (1 - q) * l2n v ≤ l2n ((1 - Q) *ᵥ v) := fun v => by
    have h1 : l2n v ≤ l2n ((1 - Q) *ᵥ v) + l2n (Q *ᵥ v) := by
      have : v = (1 - Q) *ᵥ v + Q *ᵥ v := by rw [sub_mulVec, one_mulVec]; abel
      conv_lhs => rw [this]
      rw [WithLp.toLp_add]
      exact norm_add_le _ _
    have h2 : l2n (Q *ᵥ v) ≤ q * l2n v :=
      (bcont_mulVec_le Q v).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    linarith
  have hdetQ : IsUnit (1 - Q).det := bcont_det_of_low (a := 1 - q) (by linarith) hlowQ
  refine ⟨hdet, hG, hsym, hQ, hdetQ, fun x => ?_⟩
  -- the row sums of `(I − Q)⁻¹` are at most `√(l²) ‖(I − Q)⁻¹‖ ≤ l/(1 − q)`
  have h2 : (0 : ℝ) < 1 - q := by linarith
  have hRn : ‖(1 - Q)⁻¹‖ ≤ 1 / (1 - q) :=
    bcont_inv_norm h2 (mul_nonsing_inv _ hdetQ) hlowQ
  have hrow := bcont_row_sq (1 - Q)⁻¹ x
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Site l => (1 : ℝ))
    (fun z => ‖(1 - Q)⁻¹ x z‖)
  have hcard : ∑ _z : Site l, (1 : ℝ) ^ 2 = (l : ℝ) ^ 2 := by
    simp [Fintype.card_prod, ZMod.card]
    ring
  rw [hcard, Real.sqrt_sq (Nat.cast_nonneg l)] at hcs
  simp only [one_mul] at hcs
  have hsq : Real.sqrt (∑ z, ‖(1 - Q)⁻¹ x z‖ ^ 2) ≤ 1 / (1 - q) :=
    (Real.sqrt_le_sqrt hrow).trans (by rw [Real.sqrt_sq (norm_nonneg _)]; exact hRn)
  have hqΛ : 1 / (1 - q) ≤ Λ := by rw [div_le_iff₀ h2]; linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  calc ∑ z, ‖(1 - Q)⁻¹ x z‖ ≤ l * (1 / (1 - q)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hsq hl0)
    _ ≤ Λ * Λ := mul_le_mul hl hqΛ (by positivity) (by linarith)
    _ ≤ 512 * Λ ^ 8 := by
        have : Λ * Λ ≤ Λ ^ 8 := by
          rw [← sq]
          exact pow_le_pow_right₀ hΛ (by norm_num)
        nlinarith

/-- Scale facts derived from the radius conditions. -/
private theorem bcont_scale {Λ r ε : ℝ} (hΛ : 1 ≤ Λ) (hr0 : 0 < r) (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1)
    (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r) :
    2 * Λ * r ≤ 1 ∧ Λ * ε ≤ r ∧ ε ≤ r ∧ 2 ^ 17 * Λ ^ 14 * r ≤ 1 / 2 ∧
      322 * Λ ^ 7 * r ≤ 1 := by
  have h1 : Λ ≤ Λ ^ 13 := le_self_pow₀ hΛ (by norm_num)
  have h2 : Λ ≤ Λ ^ 15 := le_self_pow₀ hΛ (by norm_num)
  have h3 : Λ ^ 14 ≤ Λ ^ 15 := pow_le_pow_right₀ hΛ (by norm_num)
  have h4 : Λ ^ 7 ≤ Λ ^ 15 := pow_le_pow_right₀ hΛ (by norm_num)
  have hΛε : Λ * ε ≤ r := by nlinarith
  refine ⟨by nlinarith, hΛε, by nlinarith, by nlinarith, by nlinarith⟩

/-- On the closed ball of radius `r` around the base root, for states within `ε`: the width stays
in `(0, 2]`, `b Im w ≥ 1/(4Λ²)`, `|w| ≤ 2Λ`, the pencil is invertible with resolvent norm at
most `4Λ²`, and the resolvent moves by at most `16Λ⁴ r`. -/
private theorem bcont_ball {Z Y : Site l → ℝ} {E β q Λ b r ε : ℝ} {ν w : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E β q Λ ν) (hr0 : 0 < r) (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1)
    (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r)
    (hY : ‖Y - Z‖ ≤ ε) (hb : |b - β| ≤ ε) (hw : ‖w - ν‖ ≤ r) :
    0 < b ∧ b ≤ 2 ∧ (∀ z, 1 / (4 * Λ ^ 2) ≤ b * (w z).im) ∧ (∀ z, 0 < (w z).im) ∧
      (∀ z, ‖w z‖ ≤ 2 * Λ) ∧ IsUnit (fieldPencil (respHam' H0 Y) E b w).det ∧
      ‖(fieldPencil (respHam' H0 Y) E b w)⁻¹‖ ≤ 4 * Λ ^ 2 ∧
      ‖(fieldPencil (respHam' H0 Y) E b w)⁻¹ - (fieldPencil (respHam' H0 Z) E β ν)⁻¹‖ ≤
        16 * Λ ^ 4 * r := by
  obtain ⟨hdet0, hG0, -, -, -, -⟩ := bcont_base_facts h
  obtain ⟨hβ0, hβ1, hΛ, hΛβ, -, -, -, hm, hV, -, hH, -⟩ := h
  obtain ⟨h2r, hΛε, hεr', -, -⟩ := bcont_scale hΛ hr0 hr hε0 hεr
  have hΛ0 : 0 < Λ := by linarith
  have hβΛ : 1 / Λ ≤ β := by rw [div_le_iff₀ hΛ0]; linarith
  have hb' := abs_le.mp hb
  have hb0 : β / 2 ≤ b := by
    have : 1 / (2 * Λ) ≤ β / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : r ≤ 1 / (2 * Λ) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hbpos : 0 < b := by linarith
  have hb2 : b ≤ 2 := by
    have : r ≤ 1 := by nlinarith
    linarith
  have hwz : ∀ z, ‖w z - ν z‖ ≤ r := fun z => (norm_le_pi_norm (w - ν) z).trans hw
  have him : ∀ z, 1 / (2 * Λ) ≤ (w z).im := fun z => by
    have h1 : |(w z).im - (ν z).im| ≤ r := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hwz z)
    have h2 : 1 / Λ ≤ (ν z).im := by rw [div_le_iff₀ hΛ0]; linarith [hm z]
    have h3 : r ≤ 1 / (2 * Λ) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h4 : 1 / (2 * Λ) = 1 / Λ - 1 / (2 * Λ) := by field_simp; ring
    linarith [(abs_le.mp h1).1]
  have hη : ∀ z, 1 / (4 * Λ ^ 2) ≤ b * (w z).im := fun z => by
    have h1 : 1 / (2 * Λ) ≤ b := by
      have : 1 / (2 * Λ) = (1 / Λ) / 2 := by field_simp
      linarith
    calc 1 / (4 * Λ ^ 2) = 1 / (2 * Λ) * (1 / (2 * Λ)) := by field_simp; ring
      _ ≤ b * (w z).im := mul_le_mul h1 (him z) (by positivity) hbpos.le
  have himpos : ∀ z, 0 < (w z).im := fun z => lt_of_lt_of_le (by positivity) (him z)
  have hwn : ∀ z, ‖w z‖ ≤ 2 * Λ := fun z => by
    have h1 : ‖w z‖ ≤ ‖ν z‖ + ‖w z - ν z‖ := by
      have := norm_add_le (ν z) (w z - ν z)
      rwa [add_sub_cancel] at this
    have : r ≤ 1 := by nlinarith
    linarith [hV z, hwz z]
  have hdet : IsUnit (fieldPencil (respHam' H0 Y) E b w).det :=
    isUnit_iff_ne_zero.mpr (root_det_ne_zero (bcont_herm hH Y) hbpos himpos)
  have hG : ‖(fieldPencil (respHam' H0 Y) E b w)⁻¹‖ ≤ 4 * Λ ^ 2 := by
    have := bcont_resolvent_le (bcont_herm hH Y) (by positivity) hη hdet
    rwa [one_div_one_div] at this
  refine ⟨hbpos, hb2, hη, himpos, hwn, hdet, hG, ?_⟩
  rw [bcont_inv_sub hdet hdet0]
  have hK : ‖fieldPencil (respHam' H0 Z) E β ν - fieldPencil (respHam' H0 Y) E b w‖ ≤ 4 * r := by
    refine bcont_pencil_sub_norm _ _ _ _ _ _ _ fun z => ?_
    have h1 : |Z z - Y z| ≤ ε := by
      rw [abs_sub_comm]
      exact (norm_le_pi_norm (Y - Z) z).trans hY
    have h2 := bcont_smul_sub β b (ν z) (w z)
    have h3 : |β| * ‖ν z - w z‖ ≤ r := by
      rw [abs_of_pos hβ0, norm_sub_rev]
      nlinarith [hwz z, norm_nonneg (w z - ν z)]
    have h4 : |β - b| * ‖w z‖ ≤ ε * (2 * Λ) := by
      rw [abs_sub_comm]
      exact mul_le_mul hb (hwn z) (norm_nonneg _) hε0
    nlinarith
  calc ‖(fieldPencil (respHam' H0 Y) E b w)⁻¹ *
        (fieldPencil (respHam' H0 Z) E β ν - fieldPencil (respHam' H0 Y) E b w) *
          (fieldPencil (respHam' H0 Z) E β ν)⁻¹‖
      ≤ ‖(fieldPencil (respHam' H0 Y) E b w)⁻¹‖ *
          ‖fieldPencil (respHam' H0 Z) E β ν - fieldPencil (respHam' H0 Y) E b w‖ *
            ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 4 * Λ ^ 2 * (4 * r) * Λ ^ 2 := by gcongr
    _ = 16 * Λ ^ 4 * r := by ring

private theorem bcont_norm_mul3 (A B C : Matrix (Site l) (Site l) ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
    (norm_nonneg _))

/-- The coefficient bound of the Newton–Kantorovich step:
`‖diag (b G_w diag(δ) G_w' − β G₀ diag(δ) G₀)‖ ≤ 161 Λ⁶ r ‖δ‖` on the ball. -/
private theorem bcont_coef {Z Y : Site l → ℝ} {E β q Λ b r ε : ℝ} {ν w w' : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E β q Λ ν) (hr0 : 0 < r) (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1)
    (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r)
    (hY : ‖Y - Z‖ ≤ ε) (hb : |b - β| ≤ ε) (hw : ‖w - ν‖ ≤ r) (hw' : ‖w' - ν‖ ≤ r)
    (δ : Site l → ℂ) :
    ‖fun x => ((b : ℂ) • ((fieldPencil (respHam' H0 Y) E b w)⁻¹ * diagonal δ *
        (fieldPencil (respHam' H0 Y) E b w')⁻¹) -
      (β : ℂ) • ((fieldPencil (respHam' H0 Z) E β ν)⁻¹ * diagonal δ *
        (fieldPencil (respHam' H0 Z) E β ν)⁻¹)) x x‖ ≤ 161 * Λ ^ 6 * r * ‖δ‖ := by
  obtain ⟨-, hG0, -, -, -, -⟩ := bcont_base_facts h
  have hΛ : 1 ≤ Λ := h.2.2.1
  obtain ⟨-, -, hεr', -, -⟩ := bcont_scale hΛ hr0 hr hε0 hεr
  obtain ⟨hb0, hb2, -, -, -, -, hGw, hdw⟩ := bcont_ball h hr0 hr hε0 hεr hY hb hw
  obtain ⟨-, -, -, -, -, -, hGw', hdw'⟩ := bcont_ball h hr0 hr hε0 hεr hY hb hw'
  set G₀ := (fieldPencil (respHam' H0 Z) E β ν)⁻¹
  set A := (fieldPencil (respHam' H0 Y) E b w)⁻¹
  set B := (fieldPencil (respHam' H0 Y) E b w')⁻¹
  set D := diagonal δ
  refine (bcont_diag_le _).trans ?_
  have e : (b : ℂ) • (A * D * B) - (β : ℂ) • (G₀ * D * G₀) =
      (b : ℂ) • ((A - G₀) * D * B) + (b : ℂ) • (G₀ * D * (B - G₀)) +
        ((b - β : ℝ) : ℂ) • (G₀ * D * G₀) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  rw [e]
  have hD : ‖D‖ = ‖δ‖ := Matrix.l2_opNorm_diagonal δ
  have hn : ∀ (c : ℝ) (M : Matrix (Site l) (Site l) ℂ), ‖(c : ℂ) • M‖ = |c| * ‖M‖ := fun c M => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have t1 : ‖(b : ℂ) • ((A - G₀) * D * B)‖ ≤ 2 * (16 * Λ ^ 4 * r * ‖δ‖ * (4 * Λ ^ 2)) := by
    calc ‖(b : ℂ) • ((A - G₀) * D * B)‖ = b * ‖(A - G₀) * D * B‖ := by rw [hn, abs_of_pos hb0]
      _ ≤ 2 * ‖(A - G₀) * D * B‖ := mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)
      _ ≤ 2 * (‖A - G₀‖ * ‖D‖ * ‖B‖) := by gcongr; exact bcont_norm_mul3 _ _ _
      _ ≤ 2 * (16 * Λ ^ 4 * r * ‖δ‖ * (4 * Λ ^ 2)) := by rw [hD]; gcongr
  have t2 : ‖(b : ℂ) • (G₀ * D * (B - G₀))‖ ≤ 2 * (Λ ^ 2 * ‖δ‖ * (16 * Λ ^ 4 * r)) := by
    calc ‖(b : ℂ) • (G₀ * D * (B - G₀))‖ = b * ‖G₀ * D * (B - G₀)‖ := by
          rw [hn, abs_of_pos hb0]
      _ ≤ 2 * ‖G₀ * D * (B - G₀)‖ := mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)
      _ ≤ 2 * (‖G₀‖ * ‖D‖ * ‖B - G₀‖) := by gcongr; exact bcont_norm_mul3 _ _ _
      _ ≤ 2 * (Λ ^ 2 * ‖δ‖ * (16 * Λ ^ 4 * r)) := by rw [hD]; gcongr
  have t3 : ‖((b - β : ℝ) : ℂ) • (G₀ * D * G₀)‖ ≤ ε * (Λ ^ 2 * ‖δ‖ * Λ ^ 2) := by
    calc ‖((b - β : ℝ) : ℂ) • (G₀ * D * G₀)‖ = |b - β| * ‖G₀ * D * G₀‖ := hn _ _
      _ ≤ ε * ‖G₀ * D * G₀‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ ≤ ε * (‖G₀‖ * ‖D‖ * ‖G₀‖) := by gcongr; exact bcont_norm_mul3 _ _ _
      _ ≤ ε * (Λ ^ 2 * ‖δ‖ * Λ ^ 2) := by rw [hD]; gcongr
  have t4 : ε * Λ ^ 4 ≤ r * Λ ^ 6 := by
    have : Λ ^ 4 ≤ Λ ^ 6 := pow_le_pow_right₀ hΛ (by norm_num)
    exact mul_le_mul hεr' this (by positivity) hr0.le
  have hδ := norm_nonneg δ
  calc _ ≤ ‖(b : ℂ) • ((A - G₀) * D * B)‖ + ‖(b : ℂ) • (G₀ * D * (B - G₀))‖ +
        ‖((b - β : ℝ) : ℂ) • (G₀ * D * G₀)‖ := norm_add₃_le
    _ ≤ 2 * (16 * Λ ^ 4 * r * ‖δ‖ * (4 * Λ ^ 2)) + 2 * (Λ ^ 2 * ‖δ‖ * (16 * Λ ^ 4 * r)) +
        ε * (Λ ^ 2 * ‖δ‖ * Λ ^ 2) := add_le_add (add_le_add t1 t2) t3
    _ ≤ 161 * Λ ^ 6 * r * ‖δ‖ := by nlinarith [mul_le_mul_of_nonneg_right t4 hδ]

/-- The Newton–Kantorovich map `T w = w − R₀ (w − diag G_w)` contracts by `1/2` on the ball. -/
private theorem bcont_contract {Z Y : Site l → ℝ} {E β q Λ b r ε : ℝ} {ν w w' : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E β q Λ ν) (hr0 : 0 < r) (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1)
    (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r)
    (hY : ‖Y - Z‖ ≤ ε) (hb : |b - β| ≤ ε) (hw : ‖w - ν‖ ≤ r) (hw' : ‖w' - ν‖ ≤ r) :
    ‖(w - (1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β)⁻¹ *ᵥ
        (w - fun x => (fieldPencil (respHam' H0 Y) E b w)⁻¹ x x)) -
      (w' - (1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β)⁻¹ *ᵥ
        (w' - fun x => (fieldPencil (respHam' H0 Y) E b w')⁻¹ x x))‖ ≤ 1 / 2 * ‖w - w'‖ := by
  obtain ⟨-, -, hsym0, -, hdetQ, hR⟩ := bcont_base_facts h
  have hΛ : 1 ≤ Λ := h.2.2.1
  obtain ⟨-, -, -, h17, -⟩ := bcont_scale hΛ hr0 hr hε0 hεr
  obtain ⟨-, -, -, -, -, hdw, -, -⟩ := bcont_ball h hr0 hr hε0 hεr hY hb hw
  obtain ⟨-, -, -, -, -, hdw', -, -⟩ := bcont_ball h hr0 hr hε0 hεr hY hb hw'
  set G₀ := (fieldPencil (respHam' H0 Z) E β ν)⁻¹
  set Q₀ := analyticQ G₀ β
  set R₀ := (1 - Q₀)⁻¹
  set A := (fieldPencil (respHam' H0 Y) E b w)⁻¹
  set B := (fieldPencil (respHam' H0 Y) E b w')⁻¹
  have hRQ : R₀ * (1 - Q₀) = 1 := nonsing_inv_mul _ hdetQ
  set δ := w - w'
  have hdiff : (fun x => A x x) - (fun x => B x x) =
      fun x => ((b : ℂ) • (A * diagonal δ * B)) x x := by
    have e1 : A - B = A * (fieldPencil (respHam' H0 Y) E b w' - fieldPencil (respHam' H0 Y) E b w) *
        B :=
      bcont_inv_sub hdw hdw'
    have e2 : fieldPencil (respHam' H0 Y) E b w' - fieldPencil (respHam' H0 Y) E b w =
        (b : ℂ) • diagonal δ := by
      rw [bcont_pencil_sub]
      ext x z
      by_cases hxz : x = z
      · subst hxz
        simp [δ]
        ring
      · simp [diagonal_apply_ne _ hxz]
    funext x
    have := congrFun (congrFun e1 x) x
    rw [Matrix.sub_apply] at this
    rw [Pi.sub_apply, this, e2, Matrix.mul_smul, Matrix.smul_mul]
  have hexpr : (w - R₀ *ᵥ (w - fun x => A x x)) - (w' - R₀ *ᵥ (w' - fun x => B x x)) =
      R₀ *ᵥ fun x => ((b : ℂ) • (A * diagonal δ * B) - (β : ℂ) • (G₀ * diagonal δ * G₀)) x x := by
    have k1 : R₀ *ᵥ δ - R₀ *ᵥ (Q₀ *ᵥ δ) = δ := by
      rw [← mulVec_sub, show δ - Q₀ *ᵥ δ = (1 - Q₀) *ᵥ δ by rw [sub_mulVec, one_mulVec],
        mulVec_mulVec, hRQ, one_mulVec]
    have k2 : (fun x => ((b : ℂ) • (A * diagonal δ * B) - (β : ℂ) • (G₀ * diagonal δ * G₀)) x x) =
        ((fun x => A x x) - (fun x => B x x)) - Q₀ *ᵥ δ := by
      rw [hdiff, bcont_Q_mulVec hsym0]
      funext x
      simp [Matrix.sub_apply]
    have k3 : (w - R₀ *ᵥ (w - fun x => A x x)) - (w' - R₀ *ᵥ (w' - fun x => B x x)) =
        δ - R₀ *ᵥ δ + R₀ *ᵥ ((fun x => A x x) - (fun x => B x x)) := by
      simp only [δ, mulVec_sub]
      abel
    have k4 : δ - R₀ *ᵥ δ = -(R₀ *ᵥ (Q₀ *ᵥ δ)) := by
      nth_rewrite 1 [← k1]
      abel
    rw [k3, k4, k2, mulVec_sub R₀ ((fun x => A x x) - fun x => B x x) (Q₀ *ᵥ δ)]
    exact neg_add_eq_sub _ _
  rw [hexpr]
  refine (bcont_rows_mulVec hR _).trans ?_
  have hc := bcont_coef h hr0 hr hε0 hεr hY hb hw hw' δ
  have hδ := norm_nonneg δ
  calc 512 * Λ ^ 8 * ‖fun x => ((b : ℂ) • (A * diagonal δ * B) -
        (β : ℂ) • (G₀ * diagonal δ * G₀)) x x‖
      ≤ 512 * Λ ^ 8 * (161 * Λ ^ 6 * r * ‖δ‖) := by gcongr
    _ ≤ 1 / 2 * ‖δ‖ := by nlinarith

/-- The Newton–Kantorovich map moves the base root by at most `r/2`. -/
private theorem bcont_selfmap {Z Y : Site l → ℝ} {E β q Λ b r ε : ℝ} {ν : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E β q Λ ν) (hr0 : 0 < r) (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1)
    (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r)
    (hY : ‖Y - Z‖ ≤ ε) (hb : |b - β| ≤ ε) :
    ‖(ν - (1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β)⁻¹ *ᵥ
        (ν - fun x => (fieldPencil (respHam' H0 Y) E b ν)⁻¹ x x)) - ν‖ ≤ r / 2 := by
  obtain ⟨hdet0, hG0, -, -, -, hR⟩ := bcont_base_facts h
  have hΛ : 1 ≤ Λ := h.2.2.1
  have hνr := h.2.2.2.2.2.2.1
  have hV := h.2.2.2.2.2.2.2.2.1
  have hν0 : ‖ν - ν‖ ≤ r := by rw [sub_self, norm_zero]; exact hr0.le
  obtain ⟨-, -, -, -, -, hdν, hGν, -⟩ := bcont_ball h hr0 hr hε0 hεr hY hb hν0
  set G₀ := (fieldPencil (respHam' H0 Z) E β ν)⁻¹
  set Gν := (fieldPencil (respHam' H0 Y) E b ν)⁻¹
  have hdiag : ν - (fun x => Gν x x) = fun x => (G₀ - Gν) x x := by
    funext x
    simp only [Pi.sub_apply, Matrix.sub_apply]
    rw [hνr.2.1 x]
  have e : (ν - (1 - analyticQ G₀ β)⁻¹ *ᵥ (ν - fun x => Gν x x)) - ν =
      -((1 - analyticQ G₀ β)⁻¹ *ᵥ fun x => (G₀ - Gν) x x) := by
    rw [hdiag]
    abel
  rw [e, norm_neg]
  refine (bcont_rows_mulVec hR _).trans ?_
  have hK : ‖fieldPencil (respHam' H0 Y) E b ν - fieldPencil (respHam' H0 Z) E β ν‖ ≤ 2 * Λ * ε :=
      by
    refine bcont_pencil_sub_norm _ _ _ _ _ _ _ fun z => ?_
    have h1 : |Y z - Z z| ≤ ε := (norm_le_pi_norm (Y - Z) z).trans hY
    have h2 := bcont_smul_sub b β (ν z) (ν z)
    rw [sub_self, norm_zero, mul_zero, zero_add] at h2
    have h3 : |b - β| * ‖ν z‖ ≤ ε * Λ := mul_le_mul hb (hV z) (norm_nonneg _) hε0
    nlinarith
  have hD : ‖G₀ - Gν‖ ≤ Λ ^ 2 * (2 * Λ * ε) * (4 * Λ ^ 2) := by
    rw [bcont_inv_sub hdet0 hdν]
    refine (bcont_norm_mul3 _ _ _).trans ?_
    gcongr
  have := bcont_diag_le (G₀ - Gν)
  calc 512 * Λ ^ 8 * ‖fun x => (G₀ - Gν) x x‖ ≤
        512 * Λ ^ 8 * (Λ ^ 2 * (2 * Λ * ε) * (4 * Λ ^ 2)) := by
        gcongr
        exact this.trans hD
    _ = 4096 * Λ ^ 13 * ε := by ring
    _ ≤ r / 2 := by nlinarith

/-- Existence of a positive root in the ball for every state within `ε` of the base. -/
private theorem bcont_exists {Z Y : Site l → ℝ} {E β q Λ b r ε : ℝ} {ν : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E β q Λ ν) (hr0 : 0 < r) (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1)
    (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r)
    (hY : ‖Y - Z‖ ≤ ε) (hb : |b - β| ≤ ε) :
    ∃ w, ‖w - ν‖ ≤ r ∧ IsPositiveRoot (respHam' H0 Y) E b w := by
  obtain ⟨-, -, -, -, hdetQ, -⟩ := bcont_base_facts h
  set R₀ := (1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β)⁻¹
  set T : (Site l → ℂ) → (Site l → ℂ) :=
    fun w => w - R₀ *ᵥ (w - fun x => (fieldPencil (respHam' H0 Y) E b w)⁻¹ x x) with hT
  set S := Metric.closedBall ν r
  have hmem : ∀ w, w ∈ S ↔ ‖w - ν‖ ≤ r := fun w => by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hmaps : Set.MapsTo T S S := fun w hw => by
    rw [hmem] at hw ⊢
    have h1 := bcont_contract h hr0 hr hε0 hεr hY hb hw
      (by rw [sub_self, norm_zero]; exact hr0.le : ‖ν - ν‖ ≤ r)
    have h2 := bcont_selfmap h hr0 hr hε0 hεr hY hb
    have h3 : T w - ν = (T w - T ν) + (T ν - ν) := by abel
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖T w - T ν‖ ≤ 1 / 2 * ‖w - ν‖ := h1
    have h5 : ‖T ν - ν‖ ≤ r / 2 := h2
    linarith
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict T S S) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a c => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have ha := (hmem a).mp a.property
    have hc := (hmem c).mp c.property
    have := bcont_contract h hr0 hr hε0 hεr hY hb ha hc
    simpa [Set.MapsTo.val_restrict_apply] using this
  obtain ⟨w, hwS, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hmaps hcontr (Metric.mem_closedBall_self hr0.le)
    (edist_ne_top _ _)
  have hw : ‖w - ν‖ ≤ r := (hmem w).mp hwS
  obtain ⟨-, -, -, him, -, hdet, -, -⟩ := bcont_ball h hr0 hr hε0 hεr hY hb hw
  refine ⟨w, hw, hdet, fun x => ?_, him⟩
  have h1 : R₀ *ᵥ (w - fun x => (fieldPencil (respHam' H0 Y) E b w)⁻¹ x x) = 0 := by
    have : T w = w := hfix
    rw [hT] at this
    simpa using this
  have h2 : (w - fun x => (fieldPencil (respHam' H0 Y) E b w)⁻¹ x x) = 0 := by
    have hQR : (1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β) * R₀ = 1 :=
      mul_nonsing_inv _ hdetQ
    have := congrArg (fun v => (1 - analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β) *ᵥ v) h1
    simp only [mulVec_mulVec, hQR, one_mulVec, mulVec_zero] at this
    exact this
  have := congrFun h2 x
  simpa [sub_eq_zero] using this

/-- On the ball, `‖Q_w‖ ≤ (1 + q)/2`. -/
private theorem bcont_gapw {Z Y : Site l → ℝ} {E β q Λ b r ε : ℝ} {ν w : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E β q Λ ν) (hr0 : 0 < r) (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1)
    (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r)
    (hY : ‖Y - Z‖ ≤ ε) (hb : |b - β| ≤ ε) (hw : ‖w - ν‖ ≤ r) :
    ‖analyticQ (fieldPencil (respHam' H0 Y) E b w)⁻¹ b‖ ≤ (1 + q) / 2 := by
  obtain ⟨-, hG0, -, hQ0, -, -⟩ := bcont_base_facts h
  have hΛ : 1 ≤ Λ := h.2.2.1
  have hΛq : 1 ≤ Λ * (1 - q) := h.2.2.2.2.2.1
  obtain ⟨-, -, hεr', -, h322⟩ := bcont_scale hΛ hr0 hr hε0 hεr
  obtain ⟨hb0, hb2, -, -, -, -, hGw, hdw⟩ := bcont_ball h hr0 hr hε0 hεr hY hb hw
  have hd := bcont_Q_sub (fieldPencil (respHam' H0 Z) E β ν)⁻¹ (fieldPencil (respHam' H0 Y) E b w)⁻¹
      β b
  rw [abs_of_pos hb0] at hd
  have h1 : ‖analyticQ (fieldPencil (respHam' H0 Y) E b w)⁻¹ b -
      analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β‖ ≤ 161 * Λ ^ 6 * r := by
    refine hd.trans ?_
    have t1 : b * (‖(fieldPencil (respHam' H0 Y) E b w)⁻¹ - (fieldPencil (respHam' H0 Z) E β ν)⁻¹‖ *
        (‖(fieldPencil (respHam' H0 Y) E b w)⁻¹‖ + ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹‖)) ≤
        2 * (16 * Λ ^ 4 * r * (4 * Λ ^ 2 + Λ ^ 2)) := by gcongr
    have t2 : |b - β| * (‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹‖ *
        ‖(fieldPencil (respHam' H0 Z) E β ν)⁻¹‖) ≤ ε * (Λ ^ 2 * Λ ^ 2) := by gcongr
    have t4 : ε * Λ ^ 4 ≤ r * Λ ^ 6 := by
      have : Λ ^ 4 ≤ Λ ^ 6 := pow_le_pow_right₀ hΛ (by norm_num)
      exact mul_le_mul hεr' this (by positivity) hr0.le
    nlinarith
  have h2 : 161 * Λ ^ 6 * r ≤ (1 - q) / 2 := by
    have : Λ * (161 * Λ ^ 6 * r) ≤ Λ * ((1 - q) / 2) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have : analyticQ (fieldPencil (respHam' H0 Y) E b w)⁻¹ b =
      analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β +
        (analyticQ (fieldPencil (respHam' H0 Y) E b w)⁻¹ b -
          analyticQ (fieldPencil (respHam' H0 Z) E β ν)⁻¹ β) := by abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ### From the field cap to the base data -/

omit [NeZero l] in
private theorem bcont_remVar_sub {γ s t : ℝ} (hγ : 0 < γ) (ht : |t - s| ≤ 1) :
    |remVar γ t - remVar γ s| ≤ 2 * remVar γ s * |t - s| := by
  have e : remVar γ t - remVar γ s = remVar γ s * (Real.exp (-(t - s)) - 1) := by
    simp only [remVar]
    rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
    ring_nf
  have h0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  rw [e, abs_mul, abs_of_pos h0]
  have h1 : |-(t - s)| ≤ 1 := by rwa [abs_neg]
  have := Real.abs_exp_sub_one_le h1
  rw [abs_neg] at this
  nlinarith

/-- The hypotheses of the continuation, with `l² ≤ V`, give base data with `Λ = 3V²/(1 − q)`. -/
private theorem bcont_base_of_cap {Z : Site l → ℝ} {E γ V s q : ℝ} {ν : Site l → ℂ}
    (hH : RealSym H0) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hV : 1 ≤ V) (hγV : 1 / γ ≤ V)
    (hl : (l : ℝ) ^ 2 ≤ V) (hs : 0 ≤ s)
    (hsV : s ≤ 1 + Real.log V) (hroot : IsGappedRoot (respHam' H0 Z) E (remVar γ s) q ν)
    (hcap : ∀ a, ‖ν a‖ + 1 / (ν a).im ≤ V) :
    baseContinuation_Base H0 Z E (remVar γ s) q (3 * V ^ 2 / (1 - q)) ν := by
  obtain ⟨hν, hq0, hq1, hgap⟩ := hroot
  have hq : 0 < 1 - q := by linarith
  have hq' : 1 - q ≤ 1 := by linarith
  have hV0 : 0 < V := by linarith
  set Λ := 3 * V ^ 2 / (1 - q) with hΛ
  have hΛ3 : 3 * V ^ 2 ≤ Λ := by rw [hΛ, le_div_iff₀ hq]; nlinarith
  have hΛq : Λ * (1 - q) = 3 * V ^ 2 := by rw [hΛ]; field_simp
  have hβ0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hβ1 : remVar γ s ≤ 1 := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc remVar γ s = γ * Real.exp (-s) := rfl
      _ ≤ 1 * 1 := mul_le_mul hγ1 this (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have he3 : Real.exp 1 ≤ 3 := by
    have := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
    rw [abs_le] at this
    norm_num at this
    linarith [this.2]
  have hβl : 1 / (3 * V ^ 2) ≤ remVar γ s := by
    have hγl : 1 / V ≤ γ := by
      rw [div_le_iff₀ hV0]
      rw [div_le_iff₀ hγ] at hγV
      linarith
    have hel : 1 / (3 * V) ≤ Real.exp (-s) := by
      have h1 : Real.exp (-(1 + Real.log V)) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(1 + Real.log V)) = Real.exp (-1) / V := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log V), Real.exp_log hV0]
        ring
      have h3 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        norm_num
        exact he3
      rw [h2] at h1
      calc 1 / (3 * V) = (1 / 3) / V := by ring
        _ ≤ Real.exp (-1) / V := by gcongr
        _ ≤ Real.exp (-s) := h1
    calc 1 / (3 * V ^ 2) = 1 / V * (1 / (3 * V)) := by field_simp
      _ ≤ γ * Real.exp (-s) := mul_le_mul hγl hel (by positivity) hγ.le
  have himV : ∀ a, 1 / V ≤ (ν a).im := fun a => by
    have h1 := hcap a
    have h2 : 0 < (ν a).im := hν.2.2 a
    have h3 : 1 / (ν a).im ≤ V := by linarith [norm_nonneg (ν a)]
    rw [div_le_iff₀ h2] at h3
    rw [div_le_iff₀ hV0]
    linarith
  refine ⟨hβ0, hβ1, by nlinarith, ?_, hq0, by rw [hΛq]; nlinarith, hν, fun x => ?_, fun x => ?_,
    hgap, hH, ?_⟩
  · have h1 : Λ * (1 / (3 * V ^ 2)) ≤ Λ * remVar γ s :=
      mul_le_mul_of_nonneg_left hβl (by nlinarith)
    have h2 : Λ * (1 / (3 * V ^ 2)) = 1 / (1 - q) := by rw [hΛ]; field_simp
    have h3 : 1 ≤ 1 / (1 - q) := by rw [le_div_iff₀ hq]; linarith
    linarith
  · have h1 := himV x
    have h2 : Λ * (1 / V) ≤ Λ * (ν x).im := mul_le_mul_of_nonneg_left h1 (by nlinarith)
    have h3 : 1 ≤ Λ * (1 / V) := by
      rw [mul_one_div, le_div_iff₀ hV0]
      nlinarith
    linarith
  · have h1 := hcap x
    have h2 : 0 ≤ 1 / (ν x).im := (one_div_pos.mpr (hν.2.2 x)).le
    nlinarith
  · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    nlinarith

/-- Every state within `ε/2` of `(Z, s)` lies in `𝒰`, and its root lies in the ball of radius `r`
and is a positive root of the shifted pencil. -/
private theorem bcont_pt {Z Y : Site l → ℝ} {E γ s t q Λ r ε : ℝ} {ν : Site l → ℂ}
    (h : baseContinuation_Base H0 Z E (remVar γ s) q Λ ν) (hγ : 0 < γ) (hr0 : 0 < r)
    (hr : 2 ^ 18 * Λ ^ 15 * r ≤ 1) (hε0 : 0 ≤ ε) (hεr : 2 ^ 13 * Λ ^ 13 * ε ≤ r)
    (hY : ‖Y - Z‖ ≤ ε) (ht : |t - s| ≤ ε / 2) :
    |remVar γ t - remVar γ s| ≤ ε ∧ (Y, t) ∈ rootDomain' H0 E γ ∧
      ‖rootField' H0 E γ (Y, t) - ν‖ ≤ r ∧
      IsPositiveRoot (respHam' H0 Y) E (remVar γ t) (rootField' H0 E γ (Y, t)) ∧
      ‖analyticQ (stateG' H0 E γ (Y, t)) (remVar γ t)‖ ≤ (1 + q) / 2 := by
  have hΛ : 1 ≤ Λ := h.2.2.1
  have hβ1 : remVar γ s ≤ 1 := h.2.1
  have hβ0 : 0 < remVar γ s := h.1
  obtain ⟨-, -, hεr', -, -⟩ := bcont_scale hΛ hr0 hr hε0 hεr
  have hε1 : ε ≤ 1 := by nlinarith [le_self_pow₀ hΛ (by norm_num : (15 : ℕ) ≠ 0)]
  have hb : |remVar γ t - remVar γ s| ≤ ε := by
    have h1 := bcont_remVar_sub hγ (ht.trans (by linarith) : |t - s| ≤ 1)
    have h2 : 2 * remVar γ s * |t - s| ≤ 2 * 1 * (ε / 2) :=
      mul_le_mul (by linarith) ht (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨w, hw, hrw⟩ := bcont_exists h hr0 hr hε0 hεr hY hb
  have hg := bcont_gapw h hr0 hr hε0 hεr hY hb hw
  have hq0 : 0 ≤ q := h.2.2.2.2.1
  have hq1 : q < 1 := by have := h.2.2.2.2.2.1; nlinarith
  have hgr : IsGappedRoot (respHam' H0 Y) E (remVar γ t) ((1 + q) / 2) w :=
    ⟨hrw, by linarith, by linarith, bcont_gap_of_norm hg⟩
  obtain ⟨hmem, hrf⟩ := rootField_eq' (p := (Y, t)) h.2.2.2.2.2.2.2.2.2.2.1 hgr hγ
  refine ⟨hb, hmem, by rw [hrf]; exact hw, by rw [hrf]; exact hrw, ?_⟩
  have : stateG' H0 E γ (Y, t) = (fieldPencil (respHam' H0 Y) E (remVar γ t) w)⁻¹ := by
    simp only [stateG']
    rw [hrf]
  rw [this]
  exact hg

/-- The radius identities for `Λ = 3V²/(1 − q)`, `r = 1/(2¹⁸ Λ¹⁵)`, `ε = 1/(2³¹ Λ²⁸)`. -/
private theorem bcont_radii {V q : ℝ} (hV : 1 ≤ V) (hq1 : q < 1) :
    let Λ := 3 * V ^ 2 / (1 - q)
    0 < 1 / (2 ^ 18 * Λ ^ 15) ∧ 2 ^ 18 * Λ ^ 15 * (1 / (2 ^ 18 * Λ ^ 15)) ≤ 1 ∧
      0 ≤ 1 / (2 ^ 31 * Λ ^ 28) ∧
      2 ^ 13 * Λ ^ 13 * (1 / (2 ^ 31 * Λ ^ 28)) ≤ 1 / (2 ^ 18 * Λ ^ 15) ∧
      (1 - q) ^ 28 / (2 ^ 33 * 3 ^ 28) * V ^ (-(56 : ℝ)) = 1 / (2 ^ 31 * Λ ^ 28) / 4 := by
  intro Λ
  have hq : 0 < 1 - q := by linarith
  have hV0 : 0 < V := by linarith
  have hΛ0 : 0 < Λ := by positivity
  refine ⟨by positivity, by field_simp; rfl, by positivity, le_of_eq ?_, ?_⟩
  · field_simp
  · rw [Real.rpow_neg hV0.le, show (56 : ℝ) = ((56 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [Λ]
    field_simp
    ring

end Cont

/-- Quantitative continuation for `H₀ + diag Z` with `‖H₀‖ ≤ V^{a_H}`: a gapped root at `(Z, s)`
under the field cap `V` extends with gap `(1 + q)/2` to a sup-ball of radius `c V^{−a₀}`. -/
theorem rootField_continuation' (q : ℝ) (hq : q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ →
      γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V →
      IsGappedRoot (respHam' H0 Z) E (remVar γ s) q ν →
      (∀ a, ‖ν a‖ + 1 / (ν a).im ≤ V) → ∀ (Z' : Site l → ℝ) (s' : ℝ),
      ‖Z' - Z‖ ≤ c * V ^ (-a₀) → |s' - s| ≤ c * V ^ (-a₀) →
      (Z', s') ∈ rootDomain' H0 E γ ∧
        AnalyticGap (analyticQ (stateG' H0 E γ (Z', s')) (remVar γ s')) ((1 + q) / 2) := by
  have hq' : 0 < 1 - q := by linarith
  refine ⟨(1 - q) ^ 28 / (2 ^ 33 * 3 ^ 28), by positivity, 56, ?_⟩
  intro l _ H0 E γ V s Z ν hB _ hγ hγ1 hV hγV hl hs hsV hroot hcap Z' s' hZ' hs'
  have hbase := bcont_base_of_cap hB.1 hγ hγ1 hV hγV hl hs hsV hroot hcap
  obtain ⟨hr0, hr, hε0, hεr, hc⟩ := bcont_radii hV hq
  rw [hc] at hZ' hs'
  obtain ⟨-, hmem, -, -, hg⟩ := bcont_pt hbase hγ hr0 hr hε0 hεr
    (hZ'.trans (by linarith)) (hs'.trans (by linarith))
  exact ⟨hmem, bcont_gap_of_norm hg⟩

end Anderson2D.Flow
