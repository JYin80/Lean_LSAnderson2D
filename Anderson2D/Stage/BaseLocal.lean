module

public import Anderson2D.Stage.StepTests

/-!
# The drift lemmas for a real symmetric base

The scaled data along a base branch, (13.10) [cl:row], (13.11) [cl:forms] and the field
coefficients of (13.2) [cl:coeff] for a real symmetric base `H₀ + diag Z`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The scaled data `baseData` along a branch for the base `H₀` (the base form of `branchCl`). -/
def baseBranch (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (p : (Site l → ℝ) × ℝ) : RespData l :=
  baseData H0 E γ Y p (ν p)

/-- `𝓛` of the base data along a branch, as a complex matrix (the base form of `branchLap`). -/
def baseLap (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (p : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  (baseBranch H0 E γ Y ν p).Lap.map fun r => (r : ℂ)

/-- The hypotheses of the base drift lemmas (the base form of `BranchState`): a real symmetric base,
a branch for `H₀ + diag Z`, the inverse cap and polynomial size of the base data. -/
def BranchState' (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y a C₀ 𝔟 : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ) :
    Prop :=
  RealSym H0 ∧ 0 < γ ∧ 0 < Y ∧ 1 < 𝔟 ∧ IsBranch' H0 E γ ν U ∧ p ∈ U ∧
    InvBound (baseBranch H0 E γ Y ν p) C₀ ∧ PolySize (baseBranch H0 E γ Y ν p) 𝔟 a
section Helpers

variable {H0 : Matrix (Site l) (Site l) ℂ}

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem bl_herm (hH : RealSym H0) (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem bl_real (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem br_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem br_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := br_jet_deriv h
  obtain ⟨b1, b2⟩ := br_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- Jets of functions that agree near `0` agree. -/
private theorem br_jet_congr {g h : ℝ → 𝕂} {d₁ d₂ : 𝕂} (hj : Jet2 g d₁ d₂)
    (he : g =ᶠ[𝓝 0] h) : Jet2 h d₁ d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := hj
  refine ⟨g', ?_, h0, h2⟩
  filter_upwards [hev, he.eventuallyEq_nhds] with t ht hte
  exact ht.congr_of_eventuallyEq hte.symm

/-- The jet of a constant. -/
private theorem br_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a product. -/
private theorem br_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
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

/-- The jet of `c • f` for a real constant `c`. -/
private theorem br_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := br_jet_mul (br_jet_const c) hf
  simpa using this

/-- The jet of a composition with a scalar function whose derivative is differentiable at the
point. -/
private theorem br_jet_comp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) {φ φ' : ℝ → ℝ} {φ₂ : ℝ}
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
private theorem br_jet_ofReal {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => ((f t : ℝ) : ℂ)) (f₁ : ℂ) (f₂ : ℂ) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => ((f' t : ℝ) : ℂ), ?_, by beta_reduce; rw [hf0], hf2.ofReal_comp⟩
  filter_upwards [hfe] with t h1
  exact h1.ofReal_comp

/-- The jet of the imaginary part. -/
private theorem br_jet_im {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => (f t).im) f₁.im f₂.im := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  have him : ∀ {g : ℝ → ℂ} {g₁ : ℂ} {t : ℝ}, HasDerivAt g g₁ t →
      HasDerivAt (fun t => (g t).im) g₁.im t := fun {g g₁ t} h => by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t => (f' t).im, ?_, by beta_reduce; rw [hf0], him hf2⟩
  filter_upwards [hfe] with t h1
  exact him h1

/-- The values of a jet may be rewritten. -/
private theorem br_jet_val {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂) (h₁ : d₁ = e₁)
    (h₂ : d₂ = e₂) : Jet2 g e₁ e₂ := by
  subst h₁ h₂
  exact h

/-- The jet of the logarithm of a positive function. -/
private theorem br_jet_log {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.log (f t)) (f₁ / f 0) (f₂ / f 0 - f₁ ^ 2 / f 0 ^ 2) := by
  have hφ : ∀ᶠ x in 𝓝 (f 0), HasDerivAt Real.log (x⁻¹) x :=
    (lt_mem_nhds h0).mono fun x hx => Real.hasDerivAt_log hx.ne'
  have hφ' : HasDerivAt (fun x : ℝ => x⁻¹) (-(f 0 ^ 2)⁻¹) (f 0) := hasDerivAt_inv h0.ne'
  refine br_jet_val (br_jet_comp hf hφ hφ') ?_ ?_
  · field_simp
  · field_simp
    ring

/-- The jet of the exponential. -/
private theorem br_jet_exp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => Real.exp (f t)) (Real.exp (f 0) * f₁)
      (Real.exp (f 0) * f₁ * f₁ + Real.exp (f 0) * f₂) :=
  br_jet_comp hf (Eventually.of_forall fun x => Real.hasDerivAt_exp x) (Real.hasDerivAt_exp _)

/-- Near a positive point the square root is `exp (log x / 2)`. -/
private theorem br_sqrt_eq {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- The jet of the square root of a positive function. -/
private theorem br_jet_sqrt {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.sqrt (f t)) (Real.sqrt (f 0) * (f₁ / (2 * f 0)))
      (Real.sqrt (f 0) * (f₂ / (2 * f 0) - f₁ ^ 2 / (4 * f 0 ^ 2))) := by
  have hc : ContinuousAt f 0 := by
    obtain ⟨f', hfe, -, -⟩ := hf
    exact hfe.self_of_nhds.continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := hc.eventually (lt_mem_nhds h0)
  have hj := br_jet_exp (br_jet_const_mul (1 / 2 : ℝ) (br_jet_log hf h0))
  have he : (fun t => Real.exp (1 / 2 * Real.log (f t))) =ᶠ[𝓝 0] fun t => Real.sqrt (f t) :=
    hpos.mono fun t ht => by
      beta_reduce
      rw [br_sqrt_eq ht]
      ring_nf
  have h2 : Real.exp (1 / 2 * Real.log (f 0)) = Real.sqrt (f 0) := by
    rw [br_sqrt_eq h0]
    ring_nf
  refine br_jet_val (br_jet_congr hj he) ?_ ?_
  · simp only [h2]
    field_simp
  · simp only [h2]
    field_simp
    ring

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem br_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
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

/-! ### The resolvent along a curve -/

section Inverse

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `d(A + diag w)⁻¹ = −(A + diag w)⁻¹ (diag w') (A + diag w)⁻¹` entrywise along a curve `w`. -/
private theorem br_inv_hasDerivAt (A : Matrix (Site l) (Site l) ℂ) {w : ℝ → Site l → ℂ}
    {w' : Site l → ℂ} {t : ℝ} (hw : ∀ x, HasDerivAt (fun t => w t x) (w' x) t)
    (hdet : IsUnit (A + diagonal (w t)).det) (a b : Site l) :
    HasDerivAt (fun t => (A + diagonal (w t))⁻¹ a b)
      (-((A + diagonal (w t))⁻¹ * diagonal w' * (A + diagonal (w t))⁻¹) a b) t := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  have hw' : HasDerivAt w w' t := hasDerivAt_pi.2 hw
  have hK : HasDerivAt (fun t => A + D (w t)) (D w') t :=
    (D.hasFDerivAt.comp_hasDerivAt t hw').const_add A
  have hU : IsUnit (A + diagonal (w t)) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit
  have hui : ((hU.unit⁻¹ : (Matrix (Site l) (Site l) ℂ)ˣ) : Matrix (Site l) (Site l) ℂ) =
      (A + diagonal (w t))⁻¹ := by
    rw [← Ring.inverse_unit, hU.unit_spec, nonsing_inv_eq_ringInverse]
  rw [hU.unit_spec, hui] at hinv
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).hasFDerivAt.comp_hasDerivAt
      t (hinv.comp_hasDerivAt t hK)
  have hfun : (fun t => (A + diagonal (w t))⁻¹ a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun t => A + D (w t)) := by
    funext s
    simp [D, nonsing_inv_eq_ringInverse]
  rw [hfun]
  convert hc using 1
  simp [D]
  rfl

end Inverse

omit [NeZero l] in
/-- The pencil of a state is the base part `H₀ − E` plus a diagonal. -/
private theorem br_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

/-- The resolvent of a branch at `p` through the pencil. -/
private theorem br_G (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    (branchData' H0 (1 / γ) E γ ν p).G = ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x))⁻¹ := by
  change (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (ν p))⁻¹ = _
  rw [br_pencil]

/-- On a branch the pencil is invertible. -/
private theorem br_det {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    IsUnit ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x)).det := by
  have := (hν.2.2 p hp).1
  rwa [br_pencil] at this

/-- On a branch the root is the diagonal of the resolvent. -/
private theorem br_diag {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ν p x = (branchData' H0 (1 / γ) E γ ν p).G x x :=
  (hν.2.2 p hp).2.1 x

/-- The entries of a branch are `C²` at a state of `U`. -/
private theorem br_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le (by norm_num)

/-- The frozen data of a branch at `p` with `I − 𝒬` invertible: `𝔪, β > 0`, `y > 0`, `G`
symmetric, `I − 𝒬` invertible, `G_aa = ν_a`. -/
private theorem br_data {E γ : ℝ} (hRS : RealSym H0) (hγ : 0 < γ)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData' H0 (1 / γ) E γ ν p).Qd).det) :
    0 < (branchData' H0 (1 / γ) E γ ν p).m ∧ 0 < (branchData' H0 (1 / γ) E γ ν p).β ∧
      (∀ a, 0 < (branchData' H0 (1 / γ) E γ ν p).y a) ∧
      (∀ a b, (branchData' H0 (1 / γ) E γ ν p).G b a = (branchData' H0 (1 / γ) E γ ν p).G a b) ∧
      IsUnit (1 - (branchData' H0 (1 / γ) E γ ν p).Qd).det ∧
      (∀ a, (branchData' H0 (1 / γ) E γ ν p).G a a = (branchData' H0 (1 / γ) E γ ν p).ν a) := by
  have hroot := hν.2.2 p hp
  exact ⟨one_div_pos.mpr hγ, mul_pos hγ (Real.exp_pos _), hroot.2.2,
    fun a b => root_resolvent_symm (bl_herm hRS p.1) (bl_real hRS p.1) hroot.1 a b, hinv,
    fun a => (hroot.2.1 a).symm⟩

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem br_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Entry of a product through a diagonal. -/
private theorem br_mdm_apply (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ x, M a x * w x * N x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The second derivative of `G` along a curve, from the product rule. -/
private theorem br_second (G : Matrix (Site l) (Site l) ℂ) (W V : Site l → ℂ) (a b : Site l) :
    -∑ i, (((-∑ x, G a x * W x * G x i) * W i + G a i * -V i) * G i b +
        G a i * W i * -∑ x, G i x * W x * G x b) =
      2 * (∑ x, ∑ y, G a x * W x * G x y * W y * G y b) + ∑ x, G a x * V x * G x b := by
  have h1 : ∑ i, (∑ x, G a x * W x * G x i) * W i * G i b =
      ∑ x, ∑ y, G a x * W x * G x y * W y * G y b := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  have h2 : ∑ i, G a i * W i * (∑ x, G i x * W x * G x b) =
      ∑ x, ∑ y, G a x * W x * G x y * W y * G y b := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  rw [two_mul]
  nth_rewrite 1 [← h1]
  rw [← h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Along the direction `Z_j`, the jet of the resolvent from the jet of the root field. -/
private theorem br_jet_G {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (j : Site l)
    {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) (a b : Site l) :
    Jet2 (fun t : ℝ => (branchData' H0 (1 / γ) E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a b)
      (-∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x *
        (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData' H0 (1 / γ) E γ ν p).G x b)
      (2 * (∑ x, ∑ y, (branchData' H0 (1 / γ) E γ ν p).G a x *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData' H0 (1 / γ) E γ ν p).G x y *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData' H0 (1 / γ) E γ ν p).G y b) +
        ∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData' H0 (1 / γ) E γ ν p).G x b) := by
  set β := remVar γ p.2 with hβdef
  set e : Site l → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site l → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := (branchData' H0 (1 / γ) E γ ν p).G with hGdef
  set W : Site l → ℂ := fun x => ((e x : ℝ) : ℂ) - (β : ℂ) * n₁ x with hW
  choose g' hev h0 h2 using hn
  have hc0 : c 0 = p := by simp [c]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := by
    have hcc : ContinuousAt c 0 := by fun_prop
    have ht : Tendsto c (𝓝 0) (𝓝 p) := by
      have := hcc.tendsto
      rwa [hc0] at this
    exact ht.eventually (hν.1.mem_nhds hp)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, HasDerivAt (fun t => ν (c t) x) (g' x t) t :=
    eventually_all.2 hev
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) - (β : ℂ) * ν (c t) x
    with hw
  have hGw : ∀ t, (branchData' H0 (1 / γ) E γ ν (c t)).G = (A + diagonal (w t))⁻¹ := fun t =>
    br_G E γ ν (c t)
  set Wt : ℝ → Site l → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b,
      HasDerivAt (fun t => (branchData' H0 (1 / γ) E γ ν (c t)).G a b)
      (-∑ x, (branchData' H0 (1 / γ) E γ ν (c t)).G a x * Wt t x *
        (branchData' H0 (1 / γ) E γ ν (c t)).G x b) t := by
    filter_upwards [hmem, hall] with t hm hd
    intro a b
    have hwd : ∀ x, HasDerivAt (fun t => w t x) (Wt t x) t := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
        simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
      have h1' : HasDerivAt (fun t : ℝ => (((c t).1 x : ℝ) : ℂ)) ((e x : ℝ) : ℂ) t := by
        simpa [c] using h1.ofReal_comp
      exact h1'.sub ((hd x).const_mul (β : ℂ))
    have hdet : IsUnit (A + diagonal (w t)).det := br_det hν hm
    have := br_inv_hasDerivAt A hwd hdet a b
    rw [br_mdm_apply] at this
    simp only [hGw]
    exact this
  have hG0 : ∀ a b, HasDerivAt (fun t => (branchData' H0 (1 / γ) E γ ν (c t)).G a b)
      (-∑ x, G a x * W x * G x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, (branchData' H0 (1 / γ) E γ ν (c t)).G a x * Wt t x *
      (branchData' H0 (1 / γ) E γ ν (c t)).G x b,
    hGd.mono fun t ht => ht a b, ?_, ?_⟩
  · simp [hc0, hWt, h0, G]
  · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      ((hG0 a x).mul (hW0 x)).mul (hG0 x b)).neg
    convert hs using 1
    have hWt0 : Wt 0 = W := funext fun i => by simp [hWt, hW, h0]
    simp only [hc0, Pi.mul_apply, hWt0, ← hGdef]
    exact (br_second G W (fun x => (β : ℂ) * n₂ x) a b).symm

/-- Near `t = 0` the line `(Z + t e_j, s)` stays in `U`. -/
private theorem br_line_mem {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (v : Site l → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ U := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually (hν.1.mem_nhds hp)

/-- Along `Z_j`, the first two derivatives of the root field solve the differentiated root
equation. -/
private theorem br_Z_eqs {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (j : Site l)
    {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) :
    (∀ a, n₁ a = -∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (branchData' H0 (1 / γ) E γ ν p).G x a) ∧
    (∀ a, n₂ a = 2 * (∑ x, ∑ y, (branchData' H0 (1 / γ) E γ ν p).G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData' H0 (1 / γ) E γ ν p).G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData' H0 (1 / γ) E γ ν p).G y a) +
        ∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData' H0 (1 / γ) E γ ν p).G x a) := by
  have h : ∀ a, _ := fun a => by
    have hG := br_jet_G hν hp j hn a a
    have he : (fun t : ℝ =>
        (branchData' H0 (1 / γ) E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a a) =ᶠ[𝓝 0]
        fun t => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
      (br_line_mem hν hp _).mono fun t ht => (br_diag hν ht a).symm
    exact br_jet_unique (br_jet_congr hG he) (hn a)
  exact ⟨fun a => (h a).1.symm, fun a => (h a).2.symm⟩

/-- Along `s`, the derivative of the resolvent, and the differentiated root equation. -/
private theorem br_s_eqs {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) {ns : Site l → ℂ}
    (hns : ∀ x, HasDerivAt (fun s => ν (p.1, s) x) (ns x) p.2) :
    (∀ a b, HasDerivAt (fun s => (branchData' H0 (1 / γ) E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData' H0 (1 / γ) E γ ν p).G x b) p.2) ∧
    (∀ a, ns a = -∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData' H0 (1 / γ) E γ ν p).G x a) := by
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun s x => ((p.1 x : ℝ) : ℂ) -
    (remVar γ s : ℂ) * ν (p.1, s) x with hw
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  have hwd : ∀ x, HasDerivAt (fun s => w s x) ((remVar γ p.2 : ℂ) * ν p x -
      (remVar γ p.2 : ℂ) * ns x) p.2 := fun x => by
    have := (hr.ofReal_comp.mul (hns x)).const_sub ((p.1 x : ℝ) : ℂ)
    convert this using 1
    simp only [Prod.mk.eta]
    push_cast
    ring
  have hdet : IsUnit (A + diagonal (w p.2)).det := br_det hν hp
  have hG : ∀ a b, HasDerivAt (fun s => (branchData' H0 (1 / γ) E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData' H0 (1 / γ) E γ ν p).G x b) p.2 := fun a b => by
    have := br_inv_hasDerivAt A hwd hdet a b
    rw [br_mdm_apply] at this
    have hfun : (fun s => (branchData' H0 (1 / γ) E γ ν (p.1, s)).G a b) =
        fun s => (A + diagonal (w s))⁻¹ a b :=
      funext fun s => by rw [br_G]
    rw [hfun]
    convert this using 4
    all_goals rw [br_G]
  refine ⟨hG, fun a => ?_⟩
  have hmem : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U := by
    have hcc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact hcc.tendsto.eventually (hν.1.mem_nhds hp)
  have he : (fun s => (branchData' H0 (1 / γ) E γ ν (p.1, s)).G a a) =ᶠ[𝓝 p.2]
      fun s => ν (p.1, s) a :=
    hmem.mono fun s hs => (br_diag hν hs a).symm
  exact ((hG a a).congr_of_eventuallyEq he.symm).unique (hns a) |>.symm

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are smooth at a state of `U`. -/
private theorem br_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData' H0 (1 / γ) E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν' : ContDiffAt ℝ 2 ν p := (hν.2.1.contDiffAt (hν.1.mem_nhds hp)).of_le (by norm_num)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν' x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (br_det hν hp)
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData' H0 (1 / γ) E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    rw [Function.comp_apply, Function.comp_apply, br_G]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The square root is smooth at a positive point. -/
private theorem br_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => br_sqrt_eq hy)

omit [NeZero l] in
/-- The derivative of the square root of a positive function. -/
private theorem br_hasDeriv_sqrt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h0 : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (Real.sqrt (f x) * (f' / (2 * f x))) x := by
  have h1 := ((hf.log h0.ne').div_const 2).exp
  have he : (fun t => Real.sqrt (f t)) =ᶠ[𝓝 x] fun t => Real.exp (Real.log (f t) / 2) :=
    (hf.continuousAt.eventually (lt_mem_nhds h0)).mono fun t ht => br_sqrt_eq ht
  refine (h1.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← br_sqrt_eq h0]
  field_simp

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
private theorem br_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp

/-! ### Algebra of the frozen state -/

/-- `𝔪 c_a = β y_a²`. -/
private theorem br_mmass (d : RespData l) (hm : 0 < d.m) (a : Site l) :
    d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `√β e_j = β y Z(j)` entrywise. -/
private theorem br_e_Zdir (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (j x : Site l) :
    (Real.sqrt d.β : ℂ) * (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) =
      (d.β : ℂ) * (d.y x : ℂ) * d.Zdir j x := by
  by_cases h : x = j
  · subst h
    have hs : 0 < Real.sqrt d.β := Real.sqrt_pos.mpr hβ
    have hyx := hy x
    simp only [RespData.Zdir, ite_true, Pi.single_eq_same]
    rw [br_mmass d hm, Real.sqrt_mul hβ.le, Real.sqrt_sq hyx.le]
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have h1 : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h2 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyx.ne'
    push_cast
    field_simp
    linear_combination hsq
  · simp [RespData.Zdir, h]

/-- The first-order equation in the form `n = −G_{·j}² + Q n`. -/
private theorem br_first_Q (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b) (j : Site l)
    (n : Site l → ℂ) (a : Site l) :
    -∑ x, d.G a x * ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) *
        d.G x a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := by
  have e : ∀ x, d.G a x * ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) *
      d.G x a = (if x = j then d.G a j ^ 2 else 0) - (d.β : ℂ) * d.G a x ^ 2 * n x := fun x => by
    rw [hsym a x]
    by_cases h : x = j
    · subst h
      simp
      ring
    · simp [h]
      ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The noise of the root field: if `n = −G_{·j}² + Q n`, then `√β n_a = y_a u(j)_a`. -/
private theorem br_alg_u (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a : Site l) : (Real.sqrt d.β : ℂ) * n a = (d.y a : ℂ) * d.u j a := by
  have hn : ∀ a, n a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := fun a => by
    rw [← br_first_Q d hsym j n a]
    exact h1 a
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  set w : Site l → ℂ := fun a => (Real.sqrt d.β : ℂ) * n a / (d.y a : ℂ) with hw
  have hQw : (1 - d.Qd) *ᵥ w = -(d.Qd *ᵥ d.Zdir j) := by
    funext b
    have hZ : (d.Qd *ᵥ d.Zdir j) b = d.Qd b j * d.Zdir j j := by
      simp only [mulVec, dotProduct, RespData.Zdir]
      simp
    have hsum : ∑ x, d.Qd b x * w x =
        (Real.sqrt d.β : ℂ) / (d.y b : ℂ) * ∑ x, (d.β : ℂ) * d.G b x ^ 2 * n x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RespData.Qd, of_apply, hw]
      have := hyc x
      have := hyc b
      push_cast
      field_simp
    have hZj := br_e_Zdir d hm hβ hy j j
    simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.neg_apply, hZ]
    rw [show (d.Qd *ᵥ w) b = ∑ x, d.Qd b x * w x from rfl, hsum]
    have hnb := hn b
    have := hyc b
    have := hyc j
    simp only [RespData.Qd, of_apply, hw]
    have hs : (Real.sqrt d.β : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
    have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hZ' : d.Zdir j j = (Real.sqrt d.β : ℂ) / ((d.β : ℂ) * (d.y j : ℂ)) := by
      field_simp
      linear_combination hZj.symm
    rw [hZ']
    push_cast
    field_simp
    linear_combination hnb
  have hSw : w = d.u j := by
    have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    calc w = (d.S * (1 - d.Qd)) *ᵥ w := by rw [hSQ, one_mulVec]
      _ = d.S *ᵥ ((1 - d.Qd) *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = d.u j := by rw [hQw, mulVec_neg, mulVec_mulVec]; rfl
  rw [← hSw, hw]
  field_simp [hyc a]

/-- `C_ab = β √y_a G_ab √y_b`. -/
private theorem br_C_apply (d : RespData l) (a b : Site l) :
    d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) := rfl

/-- The entries of `CBC`. -/
private theorem br_CBC (d : RespData l) (a b : Site l) :
    (d.C * d.B * d.C) a b = ∑ j, ∑ x, ∑ y, d.C a x * d.C x y * d.C y b *
      (d.u j x * d.u j y - d.Zdir j x * d.u j y - d.u j x * d.Zdir j y) := by
  have hB : ∀ x y, d.B x y = ∑ j, (d.u j x * d.C x y * d.u j y - d.Zdir j x * d.C x y * d.u j y -
      d.u j x * d.C x y * d.Zdir j y) := fun x y => by
    simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, hB, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ x, ∑ y, ∑ j, d.C a x * (d.u j x * d.C x y * d.u j y - d.Zdir j x * d.C x y * d.u j y -
        d.u j x * d.C x y * d.Zdir j y) * d.C y b := Finset.sum_comm
    _ = ∑ x, ∑ j, ∑ y, d.C a x * (d.u j x * d.C x y * d.u j y - d.Zdir j x * d.C x y * d.u j y -
        d.u j x * d.C x y * d.Zdir j y) * d.C y b := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

/-- The pure-square term: `∑ C_ax C_xy C_yb Z(j)_x Z(j)_y = C_aj (ν_j/y_j) C_jb`. -/
private theorem br_ZZ (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGν : ∀ a, d.G a a = d.ν a) (j a b : Site l) :
    ∑ x, ∑ y, d.C a x * d.C x y * d.C y b * (d.Zdir j x * d.Zdir j y) =
      d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hZ0 : ∀ x, x ≠ j → d.Zdir j x = 0 := fun x h => by simp [RespData.Zdir, h]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hZ0 x hx]) (by simp)]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hZ0 y hy]) (by simp)]
  have hZj := br_e_Zdir d hm hβ hy j j
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y j) : ℂ) = (d.y j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy j).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyj : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hCjj : d.C j j = (d.β : ℂ) * (d.y j : ℂ) * d.ν j := by
    rw [br_C_apply, hGν, ← hσ]
    ring
  rw [hCjj]
  have hZ2 : d.Zdir j j * d.Zdir j j = 1 / ((d.β : ℂ) * (d.y j : ℂ) ^ 2) := by
    have h3 : (d.β : ℂ) * ((d.β : ℂ) * (d.y j : ℂ) ^ 2 * (d.Zdir j j * d.Zdir j j)) =
        (d.β : ℂ) * 1 := by
      linear_combination (-((Real.sqrt d.β : ℂ) + (d.β : ℂ) * (d.y j : ℂ) * d.Zdir j j)) * hZj + hs
    have h4 := mul_left_cancel₀ hb h3
    field_simp
    linear_combination h4
  calc d.C a j * ((d.β : ℂ) * (d.y j : ℂ) * d.ν j) * d.C j b * (d.Zdir j j * d.Zdir j j) = _ := by
        rw [hZ2]
        field_simp

/-- The first variation in terms of `X = Z(j) − u(j)`: `e_j − β n = √β y X`. -/
private theorem br_W_X (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (x : Site l) :
    (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x =
      (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * (d.Zdir j x - d.u j x) := by
  have hu := br_alg_u d hm hβ hy hsym hdet j h1 x
  have he := br_e_Zdir d hm hβ hy j x
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  refine mul_left_cancel₀ hs0 ?_
  linear_combination he - (d.β : ℂ) * hu - (d.y x : ℂ) * (d.Zdir j x - d.u j x) * hs

/-- The second-order term in `C`-form:
`β √y_a (β ∑_j G[W_j]G[W_j]G)_ab √y_b = (CBC)_ab + ∑_j C_aj (ν_j/y_j) C_jb`. -/
private theorem br_alg_K (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (hGν : ∀ a, d.G a a = d.ν a) {n : Site l → Site l → ℂ}
    (h1 : ∀ j a, n j a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n j x) * d.G x a)
    (a b : Site l) :
    (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * ((d.β : ℂ) * ∑ j, ∑ x, ∑ y, d.G a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n j x) * d.G x y *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n j y) * d.G y b) *
        (Real.sqrt (d.y b) : ℂ) =
      (d.C * d.B * d.C) a b + ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hW := fun j => br_W_X d hm hβ hy hsym hdet j (h1 j)
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [br_CBC]
  simp_rw [← br_ZZ d hm hβ hy hGν]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hW j x, hW j y]
  simp only [br_C_apply]
  rw [← hσ x, ← hσ y, ← hs]
  ring

/-- The drift of the root field: `∂_s ν_a + (β/2) ∑_j ∂²_j ν_a = y_a v_a`. -/
private theorem br_alg_v (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (hGν : ∀ a, d.G a a = d.ν a) {n₁ n₂ : Site l → Site l → ℂ} {ns : Site l → ℂ}
    (h1 : ∀ j a, n₁ j a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x a)
    (h2 : ∀ j a, n₂ j a = 2 * (∑ x, ∑ y, d.G a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y a) +
      ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x a)
    (hs : ∀ a, ns a = -∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x a)
    (a : Site l) :
    ns a + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j a = (d.y a : ℂ) * d.v a := by
  set T : Site l → Site l → ℂ := fun j a => ∑ x, ∑ y, d.G a x *
    ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
    ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y a with hT
  set L : Site l → ℂ := fun a => ns a + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j a with hL
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  -- the equations in `Q`-form
  have hs' : ∀ a, ns a = -(∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x) +
      ∑ x, (d.β : ℂ) * d.G a x ^ 2 * ns x := fun a => by
    rw [hs a, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym a x]; ring
  have h2' : ∀ j a, n₂ j a = 2 * T j a + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n₂ j x := fun j a => by
    rw [h2 j a]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hsym a x]; ring
  -- `L − QL`
  have hLQ : ∀ a, L a - ∑ x, (d.β : ℂ) * d.G a x ^ 2 * L x =
      -(∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x) + (d.β : ℂ) * ∑ j, T j a := fun a => by
    have e1 : ∑ x, (d.β : ℂ) * d.G a x ^ 2 * L x = (∑ x, (d.β : ℂ) * d.G a x ^ 2 * ns x) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ j, ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n₂ j x := by
      simp only [hL, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ j, n₂ j a = 2 * (∑ j, T j a) + ∑ j, ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n₂ j x := by
      simp only [h2' _ a, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e1, show L a = ns a + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j a from rfl, e2, hs' a]
    push_cast
    ring
  -- the second-order term through `K`
  have hK : ∀ a, (d.β : ℂ) * ∑ j, T j a = (d.C * d.B * d.C) a a / ((d.β : ℂ) * (d.y a : ℂ)) +
      ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := fun a => by
    have hk := br_alg_K d hm hβ hy hsym hdet hGν h1 a a
    have e : ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j a =
        (d.β : ℂ) * (d.y a : ℂ) * ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [br_C_apply]
      rw [hsym a x]
      have := hyc x
      field_simp
      rw [← hσ x, ← hσ a]
      ring
    rw [e] at hk
    have hya := hyc a
    rw [div_add' _ _ _ (mul_ne_zero hb hya), eq_div_iff (mul_ne_zero hb hya)]
    rw [← hσ a] at hk ⊢
    linear_combination hk
  -- `(1 − 𝒬)(L/y) = g`
  set w : Site l → ℂ := fun a => L a / (d.y a : ℂ) with hw
  have hQw : (1 - d.Qd) *ᵥ w = d.gd := by
    funext b
    have hsum : ∑ x, d.Qd b x * w x = (∑ x, (d.β : ℂ) * d.G b x ^ 2 * L x) / (d.y b : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [RespData.Qd, of_apply, hw]
      have := hyc x
      have := hyc b
      push_cast
      field_simp
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, show (d.Qd *ᵥ w) b = ∑ x, d.Qd b x * w x from rfl,
      hsum, hw]
    simp only
    rw [← sub_div, hLQ b, ← sub_eq_neg_add, hK b]
    simp only [RespData.gd]
    rw [br_mmass d hm]
    have := hyc b
    push_cast
    field_simp
    ring
  have hwv : w = d.v := by
    have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    calc w = (d.S * (1 - d.Qd)) *ᵥ w := by rw [hSQ, one_mulVec]
      _ = d.S *ᵥ ((1 - d.Qd) *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = d.v := by rw [hQw]; rfl
  rw [← hwv, hw]
  simp only [hL]
  field_simp [hyc a]

/-- `ξ(j) = Z(j) − u(j)`. -/
private theorem br_xi (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

/-- The noise of the resolvent in `C`-form: `√β β √y_a (n_j G)_ab √y_b = N(j)_ab`. -/
private theorem br_alg_N (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a b : Site l) :
    (Real.sqrt d.β : ℂ) * ((d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * (-∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x b) *
      (Real.sqrt (d.y b) : ℂ)) = d.Nxi j a b := by
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [RespData.Nxi, Matrix.neg_apply, br_mdm_apply, br_xi d hdet]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [br_W_X d hm hβ hy hsym hdet j h1 x]
  simp only [br_C_apply, Pi.sub_apply]
  rw [← hσ x, ← hs]
  ring

/-- The drift of the resolvent in `C`-form: `β √y_a (𝓛G)_ab √y_b = (C𝒱C)_ab`. -/
private theorem br_alg_V (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (hGν : ∀ a, d.G a a = d.ν a) {n₁ n₂ : Site l → Site l → ℂ} {ns : Site l → ℂ}
    (h1 : ∀ j a, n₁ j a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x a)
    (h2 : ∀ j a, n₂ j a = 2 * (∑ x, ∑ y, d.G a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y a) +
      ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x a)
    (hs : ∀ a, ns a = -∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x a)
    (a b : Site l) :
    (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) *
      (-(∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x b) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ j, (2 * (∑ x, ∑ y, d.G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y b) +
        ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x b)) * (Real.sqrt (d.y b) : ℂ) =
      (d.C * d.Vc * d.C) a b := by
  have hv := br_alg_v d hm hβ hy hsym hdet hGν h1 h2 hs
  have hK := br_alg_K d hm hβ hy hsym hdet hGν h1 a b
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hyc : ∀ a, (d.y a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hVc : (d.C * d.Vc * d.C) a b = (d.C * diagonal d.v * d.C) a b + (d.C * d.B * d.C) a b := by
    rw [RespData.Vc, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  have e1 : ∑ j, ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x b =
      ∑ x, d.G a x * ((d.β : ℂ) * ∑ j, n₂ j x) * d.G x b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  have hin : -(∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x b) +
      ((d.β / 2 : ℝ) : ℂ) * ∑ j, (2 * (∑ x, ∑ y, d.G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y b) +
        ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x b) =
      -(∑ x, d.G a x * ((d.β : ℂ) * d.ν x) * d.G x b) +
        (∑ x, d.G a x * ((d.β : ℂ) * ((d.y x : ℂ) * d.v x)) * d.G x b) +
        (d.β : ℂ) * ∑ j, ∑ x, ∑ y, d.G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y b := by
    simp only [← hv]
    rw [Finset.sum_add_distrib, e1, ← Finset.mul_sum]
    have e2 : ∑ x, d.G a x * ((d.β : ℂ) * (ns x + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j x)) * d.G x b =
        (∑ x, d.G a x * ((d.β : ℂ) * ns x) * d.G x b) +
          ((d.β / 2 : ℝ) : ℂ) * ∑ x, d.G a x * ((d.β : ℂ) * ∑ j, n₂ j x) * d.G x b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e3 : ∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x b =
        (∑ x, d.G a x * ((d.β : ℂ) * d.ν x) * d.G x b) -
          ∑ x, d.G a x * ((d.β : ℂ) * ns x) * d.G x b := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e2, e3]
    push_cast
    ring
  have eA : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * (∑ x, d.G a x * ((d.β : ℂ) * d.ν x) * d.G x b) *
      (Real.sqrt (d.y b) : ℂ) = ∑ x, d.C a x * (d.ν x / (d.y x : ℂ)) * d.C x b := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [br_C_apply]
    have := hyc x
    field_simp
    rw [← hσ x]
    ring
  have eB : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) *
      (∑ x, d.G a x * ((d.β : ℂ) * ((d.y x : ℂ) * d.v x)) * d.G x b) * (Real.sqrt (d.y b) : ℂ) =
      (d.C * diagonal d.v * d.C) a b := by
    rw [br_mdm_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [br_C_apply]
    rw [← hσ x]
    ring
  rw [hin, hVc]
  linear_combination -eA + eB + hK

/-- The jets of the root field along `Z_j`. -/
private theorem br_jet_nu {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (j x : Site l) :
    Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x)
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) :=
  br_jet_line (br_slice (br_smooth hν hp x)) _

/-- The derivative of the root field in `s`. -/
private theorem br_hasDeriv_s {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (x : Site l) :
    HasDerivAt (fun s => ν (p.1, s) x)
      (deriv (fun s => ν (p.1, s) x) p.2) p.2 := by
  have h := (br_smooth hν hp x).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by norm_num)).hasDerivAt

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem br_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  br_jet_unique (br_jet_line (br_slice hF) _) h

/-- The imaginary part of the root field along `Z_j`. -/
private theorem br_jet_y {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (j a : Site l) :
    Jet2 (fun t : ℝ => (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a).im)
      (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single j 1)).im
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1 (fun _ => Pi.single j 1)).im :=
  br_jet_im (br_jet_nu hν hp j a)

/-- The value at `0` of `y_a` along `Z_j`. -/
private theorem br_y0 {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    (j a : Site l) :
    (ν (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) a).im = (branchData' H0 (1 / γ) E γ ν p).y a := by
  rw [br_line0]
  rfl

/-- The derivative of `y_a` in `s`. -/
private theorem br_hasDeriv_y {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (a : Site l) :
    HasDerivAt (fun s => (ν (p.1, s) a).im)
      (deriv (fun s => ν (p.1, s) a) p.2).im p.2 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 (br_hasDeriv_s hν hp a)

/-- `y_a` is smooth at a state of `U`. -/
private theorem br_y_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (ν p' a).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (br_smooth hν hp a)

/-- The noise coefficients and the generator of an entry of the resolvent. -/
private theorem br_G_vals {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U) (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => (branchData' H0 (1 / γ) E γ ν p').G a b) p i =
      (Real.sqrt (remVar γ p.2) : ℂ) *
      -∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x *
        ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
        (branchData' H0 (1 / γ) E γ ν p).G x b) ∧
    gen γ (fun p' => (branchData' H0 (1 / γ) E γ ν p').G a b) p =
      -(∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2) *
          (branchData' H0 (1 / γ) E γ ν p).G x b) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, (branchData' H0 (1 / γ) E γ ν p).G a x *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
          (branchData' H0 (1 / γ) E γ ν p).G x y *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single i 1)) *
          (branchData' H0 (1 / γ) E γ ν p).G y b) +
        ∑ x, (branchData' H0 (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) *
          (branchData' H0 (1 / γ) E γ ν p).G x b) := by
  have h := fun i => br_jet_vals (br_G_smooth hν hp a b) i
    (br_jet_G hν hp i (br_jet_nu hν hp i) a b)
  refine ⟨fun i => by simp only [noiseCoef, (h i).1], ?_⟩
  simp only [gen, ((br_s_eqs hν hp (br_hasDeriv_s hν hp)).1 a b).deriv, fun i => (h i).2]

/-- The final collection of terms in the drift of `C_ab`. -/
private theorem br_C_alg (β σa σb G LG sβ va vb : ℂ) (ra rb X : Site l → ℂ) :
    ((-β * σa + β * (σa * (va / 2 - (∑ x, ra x ^ 2) / 8)) + ∑ x, 0 * (σa * (ra x / 2))) * G +
        β * σa * LG + ∑ x, (0 * σa + β * (σa * (ra x / 2))) * (sβ * X x)) * σb +
      β * σa * G * (σb * (vb / 2 - (∑ x, rb x ^ 2) / 8)) +
      ∑ x, ((0 * σa + β * (σa * (ra x / 2))) * G + β * σa * (sβ * X x)) * (σb * (rb x / 2)) =
    -(β * σa * G * σb) + β * σa * LG * σb +
      ((va + vb) / 2 - (∑ x, (ra x - rb x) ^ 2) / 8) * (β * σa * G * σb) +
      (∑ x, (ra x + rb x) * (sβ * ((β * σa * X x) * σb))) / 2 := by
  have E1 : ∑ x, (0 * σa + β * (σa * (ra x / 2))) * (sβ * X x) =
      β * σa * sβ / 2 * ∑ x, ra x * X x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have E2 : ∑ x, ((0 * σa + β * (σa * (ra x / 2))) * G + β * σa * (sβ * X x)) * (σb * (rb x / 2)) =
      β * σa * G * σb / 4 * (∑ x, ra x * rb x) + β * σa * sβ * σb / 2 * ∑ x, rb x * X x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have E3 : ∑ x, (ra x + rb x) * (sβ * ((β * σa * X x) * σb)) =
      sβ * β * σa * σb * ((∑ x, ra x * X x) + ∑ x, rb x * X x) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have E4 : ∑ x, (ra x - rb x) ^ 2 =
      (∑ x, ra x ^ 2) + (∑ x, rb x ^ 2) - 2 * ∑ x, ra x * rb x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add] at E1 E2 ⊢
  rw [E1, E2, E3, E4]
  ring

/-- The noise and drift of `C_ab` along a branch, in the form (5.13). -/
private theorem br_C_response {E γ : ℝ} (hRS : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    (hp : p ∈ U) (hinv : IsUnit (1 - (branchData' H0 (1 / γ) E γ ν p).Qd).det) (j a b : Site l) :
    noiseCoef γ (fun p' => (branchData' H0 (1 / γ) E γ ν p').C a b) p j =
        (branchData' H0 (1 / γ) E γ ν p).Nxi j a b + ((((branchData' H0 (1 / γ) E γ ν p).u j a).im +
          ((branchData' H0 (1 / γ) E γ ν p).u j b).im) / 2 : ℝ) *
          (branchData' H0 (1 / γ) E γ ν p).C a b ∧
      gen γ (fun p' => (branchData' H0 (1 / γ) E γ ν p').C a b) p =
        -(branchData' H0 (1 / γ) E γ ν p).C a b +
          ((branchData' H0 (1 / γ) E γ ν p).C * (branchData' H0 (1 / γ) E γ ν p).Vc *
            (branchData' H0 (1 / γ) E γ ν p).C) a b +
          ((((branchData' H0 (1 / γ) E γ ν p).v a).im +
            ((branchData' H0 (1 / γ) E γ ν p).v b).im) / 2 -
            (∑ i, (((branchData' H0 (1 / γ) E γ ν p).u i a).im -
              ((branchData' H0 (1 / γ) E γ ν p).u i b).im) ^ 2) / 8 : ℝ) *
            (branchData' H0 (1 / γ) E γ ν p).C a b +
          (∑ i, ((((branchData' H0 (1 / γ) E γ ν p).u i a).im +
              ((branchData' H0 (1 / γ) E γ ν p).u i b).im : ℝ) : ℂ) *
            (branchData' H0 (1 / γ) E γ ν p).Nxi i a b) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := br_data hRS hγ hν hp hinv
  set d := branchData' H0 (1 / γ) E γ ν p with hd
  have hZ := fun j => br_Z_eqs hν hp j (br_jet_nu hν hp j)
  have hS := br_s_eqs hν hp (br_hasDeriv_s hν hp)
  have hβd : d.β = remVar γ p.2 := rfl
  have hu : ∀ i x, Real.sqrt d.β *
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im =
      d.y x * (d.u i x).im := fun i x => by
    have := congrArg Complex.im (br_alg_u _ hm hβ hy hsym hdet i (hZ i).1 x)
    simpa [Complex.mul_im] using this
  have hv : ∀ x, (deriv (fun s => ν (p.1, s) x) p.2).im + d.β / 2 *
      ∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
        (fun _ => Pi.single i 1)).im = d.y x * (d.v x).im := fun x => by
    have := congrArg Complex.im
      (br_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 x)
    simpa [Complex.mul_im, Complex.im_sum] using this
  have hsq : ∀ i x, d.β *
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2 =
      d.y x ^ 2 * (d.u i x).im ^ 2 := fun i x => by
    rw [← Real.sq_sqrt hβ.le, ← mul_pow, hu i x, mul_pow]
  -- the factor `β`
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hNB : ∀ i, noiseCoef γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p i = 0 :=
    fun i => by simp [noiseCoef]
  have hLB : gen γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p =
      -((d.β : ℝ) : ℂ) := by
    have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
      have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
      convert this using 1
      · simp only [remVar, Function.comp_def]
      · simp only [remVar]
        ring
    simp only [gen, hr.ofReal_comp.deriv, iteratedFDeriv_const_of_ne two_ne_zero]
    simp [hβd]
  -- the factors `√y_x`
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((br_sqrt_smooth (hy x)).comp p (br_y_smooth hν hp x))
  have hNS : ∀ i x, noiseCoef γ (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p i =
      ((Real.sqrt (d.y x) * ((d.u i x).im / 2) : ℝ) : ℂ) := fun i x => by
    have h := br_jet_vals (hSs x) i
      (br_jet_ofReal (br_jet_sqrt (br_jet_y hν hp i x)
        (by rw [br_y0 (H0 := H0) (E := E) (γ := γ)]; exact hy x)))
    simp only [br_y0 (H0 := H0) (E := E) (γ := γ), ← hd] at h
    simp only [noiseCoef, h.1]
    rw [← Complex.ofReal_mul]
    congr 1
    have := hy x
    rw [← hβd]
    field_simp
    linear_combination hu i x
  have hLS : ∀ x, gen γ (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p =
      ((Real.sqrt (d.y x) * ((d.v x).im / 2 - (∑ i, (d.u i x).im ^ 2) / 8) : ℝ) : ℂ) :=
    fun x => by
    have h := fun i => br_jet_vals (hSs x) i
      (br_jet_ofReal (br_jet_sqrt (br_jet_y hν hp i x)
        (by rw [br_y0 (H0 := H0) (E := E) (γ := γ)]; exact hy x)))
    simp only [br_y0 (H0 := H0) (E := E) (γ := γ), ← hd] at h
    have hD := (br_hasDeriv_sqrt (br_hasDeriv_y hν hp x) (hy x)).ofReal_comp
    simp only [gen, hD.deriv, fun i => (h i).2]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have hyd : (ν (p.1, p.2) x).im = d.y x := rfl
    have e3 : d.β * ∑ i, (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2 =
        d.y x ^ 2 * ∑ i, (d.u i x).im ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hsq i x
    have hyx := (hy x).ne'
    rw [hyd, ← hβd, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    calc _ = Real.sqrt (d.y x) / (2 * d.y x) * ((deriv (fun s => ν (p.1, s) x) p.2).im +
          d.β / 2 * ∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
            (fun _ => Pi.single i 1)).im) - Real.sqrt (d.y x) / (8 * d.y x ^ 2) *
          (d.β * ∑ i,
            (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2) := by
          field_simp
          ring
      _ = Real.sqrt (d.y x) / (2 * d.y x) * (d.y x * (d.v x).im) - Real.sqrt (d.y x) /
          (8 * d.y x ^ 2) * (d.y x ^ 2 * ∑ i, (d.u i x).im ^ 2) := by rw [hv x, e3]
      _ = _ := by
          field_simp
  -- the factor `G_ab`
  have hGd : (branchData' H0 (1 / γ) E γ ν p).G = d.G := rfl
  have hya : ∀ x, (ν p x).im = d.y x := fun x => rfl
  have hNG := (br_G_vals hν hp a b).1
  have hLG := (br_G_vals hν hp a b).2
  have hN := fun i => br_alg_N d hm hβ hy hsym hdet i (hZ i).1 a b
  have hV := br_alg_V d hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a b
  -- the product rule
  have hGs := br_G_smooth hν hp a b
  have P1 := gen_prod_rule hγ hBs (hSs a)
  have P2 := gen_prod_rule hγ (hBs.mul (hSs a)) hGs
  have P3 := gen_prod_rule hγ ((hBs.mul (hSs a)).mul hGs) (hSs b)
  have hCfun : (fun p' => (branchData' H0 (1 / γ) E γ ν p').C a b) = fun p' =>
      ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
        (branchData' H0 (1 / γ) E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := rfl
  rw [hCfun]
  refine ⟨?_, ?_⟩
  · rw [P3.1 j, P2.1 j, P1.1 j, hNB, hNS, hNS, hNG]
    simp only [hya, hGd, ← hβd]
    rw [← hN j, br_C_apply]
    push_cast
    ring
  · rw [P3.2, P2.2, P1.2, hLB, hLS, hLS, hLG]
    simp only [P2.1, P1.1, hNB, hNS, hNG, hya, hGd, ← hβd]
    rw [← hV]
    simp only [← hN, br_C_apply]
    push_cast
    exact br_C_alg _ _ _ _ _ _ _ _ (fun x => ((d.u x a).im : ℂ)) (fun x => ((d.u x b).im : ℂ)) _

/-- (13.2) at a branch of positive roots of `H₀ + diag Z` without gap, with `I − 𝒬` invertible:
the noise and drift of `ν_a` are `y_a u_a` and `y_a v_a`, and those of `C_ab` are as in (5.13). -/
private theorem br_response {E γ : ℝ} (hRS : RealSym H0) (hγ : 0 < γ)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData' H0 (1 / γ) E γ ν p).Qd).det) (j a b : Site l) :
    let d := branchData' H0 (1 / γ) E γ ν p
    noiseCoef γ (fun p' => ν p' a) p j = (d.y a : ℂ) * d.u j a ∧
      gen γ (fun p' => ν p' a) p = (d.y a : ℂ) * d.v a ∧
      noiseCoef γ (fun p' => (branchData' H0 (1 / γ) E γ ν p').C a b) p j =
        d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b ∧
      gen γ (fun p' => (branchData' H0 (1 / γ) E γ ν p').C a b) p =
        -d.C a b + (d.C * d.Vc * d.C) a b +
          (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
            d.C a b +
          (∑ i, ((((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b)) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := br_data hRS hγ hν hp hinv
  have hZ := fun j => br_Z_eqs hν hp j (br_jet_nu hν hp j)
  have hS := br_s_eqs hν hp (br_hasDeriv_s hν hp)
  have hC := br_C_response hRS hγ hν hp hinv j a b
  exact ⟨br_alg_u _ hm hβ hy hsym hdet j (hZ j).1 a,
    br_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a, hC.1, hC.2⟩

/-! ### Finite inequalities -/

/-- Cauchy–Schwarz for complex sums: `|∑ xy|² ≤ (∑|x|²)(∑|y|²)`. -/
private theorem loc_ccs {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2) * ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Weighted Cauchy–Schwarz for complex sums: `|∑ xy|² ≤ (∑|x|²/c)(∑ c|y|²)`. -/
private theorem loc_ccs_w {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2 / c i) * ∑ i ∈ s, c i * ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖x i‖ / Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * ‖y i‖)
  have e1 : ∀ i, ‖x i‖ / Real.sqrt (c i) * (Real.sqrt (c i) * ‖y i‖) = ‖x i‖ * ‖y i‖ :=
    fun i => by
      have := Real.sqrt_pos.2 (hc i)
      field_simp
  have e2 : ∀ i, (‖x i‖ / Real.sqrt (c i)) ^ 2 = ‖x i‖ ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (Real.sqrt (c i) * ‖y i‖) ^ 2 = c i * ‖y i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- `|u + v|² ≤ 2|u|² + 2|v|²`. -/
theorem loc_sq_add (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- From `S² ≤ t S` with `S ≥ 0` and `t ≥ 0`: `S ≤ t`. -/
theorem loc_sq_le {S t : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) (h : S ^ 2 ≤ t * S) : S ≤ t := by
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0] at h ⊢
    nlinarith
  · nlinarith

/-! ### Operator bounds in counting coordinates -/

/-- `‖AB‖ ≤ ‖A‖‖B‖`. -/
theorem loc_op_mul {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hA : OpNormLe A s)
    (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) := by
  intro x
  rw [← mulVec_mulVec]
  calc _ ≤ s ^ 2 * ∑ a, ‖(B *ᵥ x) a‖ ^ 2 := hA _
    _ ≤ s ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg s)
    _ = _ := by ring

/-- `‖A + B‖ ≤ 2(‖A‖ + ‖B‖)`. -/
theorem loc_op_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (2 * (s + t)) := by
  intro x
  rw [add_mulVec]
  have hX : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc ∑ a, ‖(A *ᵥ x + B *ᵥ x) a‖ ^ 2 ≤
        ∑ a, (2 * ‖(A *ᵥ x) a‖ ^ 2 + 2 * ‖(B *ᵥ x) a‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => loc_sq_add _ _
    _ = 2 * (∑ a, ‖(A *ᵥ x) a‖ ^ 2) + 2 * ∑ a, ‖(B *ᵥ x) a‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (s ^ 2 * ∑ a, ‖x a‖ ^ 2) + 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := by
        linarith [hA x, hB x]
    _ ≤ (2 * (s + t)) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by nlinarith [mul_nonneg hs ht]

/-- `‖[v]‖ ≤ ‖v‖_∞`. -/
theorem loc_op_diag (v : Site l → ℂ) : OpNormLe (diagonal v) (supNorm v) := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  have h : ‖v a‖ ≤ supNorm v := by
    unfold supNorm
    exact le_ciSup (f := fun x => ‖v x‖) (Finite.bddAbove_range _) a
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

/-- `‖Aᵀ‖ = ‖A‖` (one direction). -/
theorem loc_op_T {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hA : OpNormLe A t) :
    OpNormLe Aᵀ t := by
  intro x
  set y := Aᵀ *ᵥ x with hy
  set S := ∑ a, ‖y a‖ ^ 2 with hS
  set X := ∑ a, ‖x a‖ ^ 2 with hX
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hyS : ∑ a, ‖star y a‖ ^ 2 = S := Finset.sum_congr rfl fun a _ => by
    rw [Pi.star_apply, norm_star]
  have e : (S : ℂ) = ∑ k, x k * (A *ᵥ star y) k := by
    have ey : ∀ a, y a = ∑ k, A k a * x k := fun a => by
      simp only [hy, mulVec, dotProduct, transpose_apply]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm, hS]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.conj_mul', ey a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, ey a, Complex.star_def]
    ring
  have h1 : S ≤ ∑ k, ‖x k‖ * ‖(A *ᵥ star y) k‖ := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hS0] at this
    rw [this]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
  have h2 : S ^ 2 ≤ X * (t ^ 2 * S) := by
    calc S ^ 2 ≤ (∑ k, ‖x k‖ * ‖(A *ᵥ star y) k‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      _ ≤ X * ∑ k, ‖(A *ᵥ star y) k‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ X * (t ^ 2 * S) := by
        rw [← hyS]
        exact mul_le_mul_of_nonneg_left (hA _) hX0
  have h3 : S ^ 2 ≤ (t ^ 2 * X) * S := by nlinarith
  exact loc_sq_le hS0 (mul_nonneg (sq_nonneg t) hX0) h3

/-! ### White covariance of `𝒮Z` -/

/-- `ξ(j)_k = 𝒮_kj/√(𝔪c_j)`. -/
private theorem loc_xi_apply (d : RespData l) (j k : Site l) :
    d.ξ j k = d.S k j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
  simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The noise `Z` is white with variance `1/𝔪` in `L²(c)`: under `‖𝒮‖_{L²(c)} ≤ C₀`,
`∑ⱼ|∑ₖ ρₖ ξ(j)ₖ|² ≤ C₀²𝔪⁻¹∑ₖ|ρₖ|²/cₖ`. -/
private theorem loc_white (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) {C₀ : ℝ}
    (hS : L2cLe d.mass d.S C₀) (ρ : Site l → ℂ) :
    ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 ≤ C₀ ^ 2 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := by
  set τ : Site l → ℂ := fun j => ∑ k, ρ k * d.S k j with hτ
  set T := ∑ j, ‖τ j‖ ^ 2 / d.mass j with hT
  set R := ∑ k, ‖ρ k‖ ^ 2 / d.mass k with hR
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hL : ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 = T / d.m := by
    rw [hT, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∑ k, ρ k * d.ξ j k = τ j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
      rw [hτ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [loc_xi_apply]; ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (mul_pos hm (hc j)).le]
    field_simp
  set g : Site l → ℂ := fun j => star (τ j) / (d.mass j : ℂ) with hg
  have hgT : ∑ j, d.mass j * ‖g j‖ ^ 2 = T := Finset.sum_congr rfl fun j _ => by
    rw [hg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc j).le]
    have := (hc j).ne'
    field_simp
  have e : (T : ℂ) = ∑ k, ρ k * (d.S *ᵥ g) k := by
    have e1 : (T : ℂ) = ∑ j, τ j * g j := by
      rw [hT]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg, Complex.star_def, mul_div_assoc', Complex.mul_conj']
    rw [e1]
    simp only [hτ, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : T ^ 2 ≤ R * (C₀ ^ 2 * T) := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hT0] at this
    rw [show T ^ 2 = ‖∑ k, ρ k * (d.S *ᵥ g) k‖ ^ 2 by rw [← this]]
    calc _ ≤ R * ∑ k, d.mass k * ‖(d.S *ᵥ g) k‖ ^ 2 := loc_ccs_w _ _ hc _ _
      _ ≤ R * (C₀ ^ 2 * T) := by
        rw [← hgT]
        exact mul_le_mul_of_nonneg_left (hS g) hR0
  have h2 : T ≤ C₀ ^ 2 * R := loc_sq_le hT0 (by positivity) (by nlinarith)
  rw [hL, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
  linarith

/-! ### Noise and generator calculus -/

open Filter Topology

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem loc_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem loc_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

omit [NeZero l] in
/-- The noise of a constant vanishes. -/
private theorem loc_nz_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    noiseCoef γ (fun _ => c) p j = 0 := by
  simp [noiseCoef]

/-- The generator of a constant vanishes. -/
private theorem loc_gen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 := by
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise is additive. -/
private theorem loc_nz_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_add ((loc_sZ hF).differentiableAt (by norm_num))
    ((loc_sZ hG).differentiableAt (by norm_num))]
  simp [mul_add]

/-- The generator is additive. -/
private theorem loc_gen_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  simp only [gen]
  rw [deriv_fun_add (loc_sS hF) (loc_sS hG),
    show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
      from rfl, iteratedFDeriv_add_apply (loc_sZ hF) (loc_sZ hG)]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

/-- The noise of a finite sum. -/
private theorem loc_nz_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) (j : Site l) :
    noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using loc_nz_const γ 0 p j
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [loc_nz_add γ (hF i) (ContDiffAt.sum fun k _ => hF k) j, ih]

/-- The generator of a finite sum. -/
private theorem loc_gen_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using loc_gen_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [loc_gen_add γ (hF i) (ContDiffAt.sum fun k _ => hF k), ih]

/-- The noise commutes with a real-linear map. -/
private theorem loc_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (loc_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

/-- The generator commutes with a real-linear map. -/
private theorem loc_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt p.2 (loc_sS hF).hasDerivAt).deriv
  simp only [Function.comp_def] at h1
  have h2 := L.iteratedFDeriv_comp_left (loc_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

omit [NeZero l] in
/-- The noise only depends on the germ at `p`. -/
theorem loc_nz_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) (j : Site l) : noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  simp only [noiseCoef, hZ.fderiv_eq]

/-- The generator only depends on the germ at `p`. -/
theorem loc_gen_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) : gen γ F p = gen γ G p := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hs : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := by
    have : Continuous (fun s : ℝ => (p.1, s)) := by fun_prop
    simpa using this.tendsto p.2
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  have hS : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) := h.comp_tendsto hs
  simp only [gen, hS.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The noise of a real multiple. -/
private theorem loc_nz_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => (r : ℂ) * F p') p j = (r : ℂ) * noiseCoef γ F p j := by
  have h := loc_nz_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF j
  simpa [Complex.real_smul] using h

/-- The generator of a real multiple. -/
private theorem loc_gen_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => (r : ℂ) * F p') p = (r : ℂ) * gen γ F p := by
  have h := loc_gen_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF
  simpa [Complex.real_smul] using h

/-- The noise of a difference. -/
private theorem loc_nz_sub (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' - G p') p j = noiseCoef γ F p j - noiseCoef γ G p j := by
  have e : (fun p' => F p' - G p') = fun p' => F p' + ((-1 : ℝ) : ℂ) * G p' := by
    funext p'
    push_cast
    ring
  rw [e, loc_nz_add γ hF (contDiffAt_const.mul hG), loc_nz_rsmul γ (-1) hG]
  push_cast
  ring

/-- The generator of a difference. -/
private theorem loc_gen_sub (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' - G p') p = gen γ F p - gen γ G p := by
  have e : (fun p' => F p' - G p') = fun p' => F p' + ((-1 : ℝ) : ℂ) * G p' := by
    funext p'
    push_cast
    ring
  rw [e, loc_gen_add γ hF (contDiffAt_const.mul hG), loc_gen_rsmul γ (-1) hG]
  push_cast
  ring

/-- The product rule for `F·σ(F)` with `σ` real-linear. -/
theorem loc_prod_clm {γ : ℝ} (hγ : 0 < γ) (σ : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => F p' * σ (F p')) p j =
      noiseCoef γ F p j * σ (F p) + F p * σ (noiseCoef γ F p j)) ∧
    gen γ (fun p' => F p' * σ (F p')) p =
      gen γ F p * σ (F p) + F p * σ (gen γ F p) +
        ∑ j, noiseCoef γ F p j * σ (noiseCoef γ F p j) := by
  have hσ : ContDiffAt ℝ 2 (fun p' => σ (F p')) p := σ.contDiff.contDiffAt.comp p hF
  have P := gen_prod_rule hγ hF hσ
  refine ⟨fun j => ?_, ?_⟩
  · rw [P.1 j, loc_nz_clm γ σ hF j]
  · rw [P.2, loc_gen_clm γ σ hF]
    simp only [loc_nz_clm γ σ hF]

/-! ### Ward identities in the units of §13 -/

/-- The squared `ℓ²` norm of `v` is the pairing of `v̄` with `v`. -/
private theorem loc_star_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- A matrix with `M − Mᴴ = 2i Mᴴ M` is a contraction of `ℓ²`. -/
private theorem loc_opNormLe_one {M : Matrix (Site l) (Site l) ℂ}
    (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M)) : OpNormLe M 1 := by
  intro x
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set T := ∑ a, ‖x a‖ ^ 2 with hT
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    rw [hS, ← loc_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hadj : star x ⬝ᵥ (Mᴴ *ᵥ x) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have him : S = z.im := by
    have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
      rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h, sub_mulVec,
        dotProduct_sub, hadj]
    have e' := congrArg Complex.im e
    simp [Complex.mul_im] at e'
    linarith
  have hzle : z.im ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖ := by
    refine (Complex.im_le_norm z).trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
  have hCS : (∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖) ^ 2 ≤ T * S :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSS : S ^ 2 ≤ T * S := (pow_le_pow_left₀ hS0 (him.le.trans hzle) 2).trans hCS
  rw [one_pow, one_mul]
  exact loc_sq_le hS0 hT0 hSS

/-- The Ward identities at a positive root of a real symmetric `H` with no gap: `c > 0`, `C`
symmetric and a contraction of `ℓ²`, `|(CCᴴ)_ab| ≤ |C_ab|` and `∑_b|C_ab|² = 𝔪c_a`
((5.11)). -/
private theorem loc_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧ OpNormLe d.C 1 ∧
      (∀ a b, ‖(d.C * d.Cᴴ) a b‖ ≤ ‖d.C a b‖) ∧ (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hCC : ∀ a b, ‖(d.C * d.Cᴴ) a b‖ ≤ ‖d.C a b‖ := fun a b => by
    have e := congrFun (congrFun hskew' a) b
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, hsym a b, smul_eq_mul] at e
    have h2 : ‖(2 * Complex.I) * (d.C * d.Cᴴ) a b‖ = 2 * ‖(d.C * d.Cᴴ) a b‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
    have h3 : ‖d.C a b - star (d.C a b)‖ ≤ 2 * ‖d.C a b‖ := by
      calc _ ≤ ‖d.C a b‖ + ‖star (d.C a b)‖ := norm_sub_le _ _
        _ = 2 * ‖d.C a b‖ := by rw [norm_star]; ring
    rw [e, h2] at h3
    linarith
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e := congrFun (congrFun hskew' a) a
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul,
      Matrix.mul_apply] at e
    have e2 : ∑ b, d.C a b * d.Cᴴ b a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    rw [e2] at e
    generalize (∑ b, ‖d.C a b‖ ^ 2) = r at e ⊢
    have e3 := congrArg Complex.im e
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im] at e3
    simp [Complex.mul_im] at e3
    rw [← hdiag a]
    linarith
  exact ⟨hmass, hsym, loc_opNormLe_one hskew, hCC, hrow⟩

/-- The rows of `J₀`: `∑_b |C_ab|⁴/c_b ≤ 𝔪²c_a²J₀` ((5.10)). -/
private theorem loc_Jrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (a : Site l) : ∑ b, ‖d.C a b‖ ^ 4 / d.mass b ≤ d.m ^ 2 * d.mass a ^ 2 * d.J 0 := by
  have hterm : ∀ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 =
      ‖d.C a b‖ ^ 4 / d.mass b / (d.m ^ 2 * d.mass a ^ 2) := fun b => by
    have := (hc a).ne'
    have := (hc b).ne'
    have := hm.ne'
    rw [RespData.D, mul_zero, pow_zero, mul_one]
    field_simp
  have hJ : ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_div] at hJ
  have hpos : 0 < d.m ^ 2 * d.mass a ^ 2 := by
    have := hc a
    positivity
  rw [div_le_iff₀ hpos] at hJ
  linarith

/-! ### The branch in the units of §13 -/

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem loc_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a state of a branch, the §13 data are those of a positive root of `Y(H₀ + diag Z)`, `YE`.
-/
private theorem loc_root {E γ Y : ℝ} (hRS : RealSym H0) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (hν : IsBranch' H0 E γ ν U) {p' : (Site l → ℝ) × ℝ}
    (hp' : p' ∈ U) :
    ((Y : ℂ) • respHam' H0 p'.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam' H0 p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
        (baseBranch H0 E γ Y ν p').ν ∧
      (baseBranch H0 E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E)
        (baseBranch H0 E γ Y ν p').β (baseBranch H0 E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hν.2.2 p' hp'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν =
        (Y : ℂ) • fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2) (ν p') :=
    loc_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν)⁻¹ = (baseBranch H0 E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(bl_herm hRS _).smul (Complex.conj_ofReal Y), fun x z => ?_,
    ⟨?_, fun x => ?_, fun x => ?_⟩, hinv.symm⟩
  · simp [Complex.mul_im, bl_real hRS p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2)
      (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The data of §13 and of the branch at a state agree in `C`, `𝒬` and `𝔪c`; `y` and `c`
scale by `Y`. -/
private theorem loc_units0 (H0 : Matrix (Site l) (Site l) ℂ) {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (baseBranch H0 E γ Y ν p').C = (branchData' H0 (1 / γ) E γ ν p').C ∧
      (baseBranch H0 E γ Y ν p').Qd = (branchData' H0 (1 / γ) E γ ν p').Qd ∧
      (∀ a, (baseBranch H0 E γ Y ν p').m * (baseBranch H0 E γ Y ν p').mass a =
        (branchData' H0 (1 / γ) E γ ν p').m * (branchData' H0 (1 / γ) E γ ν p').mass a) ∧
      (∀ a, (baseBranch H0 E γ Y ν p').y a = (branchData' H0 (1 / γ) E γ ν p').y a / Y) ∧
      (∀ a, (baseBranch H0 E γ Y ν p').mass a = Y * (branchData' H0 (1 / γ) E γ ν p').mass a) := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hy : ∀ a, (baseBranch H0 E γ Y ν p').y a =
      (branchData' H0 (1 / γ) E γ ν p').y a / Y := fun a => by
    simp only [RespData.y, baseBranch, baseData, branchData', Complex.div_ofReal_im]
  have hs : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY.le
  have hs0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY).ne'
  refine ⟨?_, ?_, fun a => ?_, hy, fun a => ?_⟩
  · ext a b
    simp only [RespData.C, of_apply, hy, Real.sqrt_div' _ hY.le]
    simp only [baseBranch, baseData, branchData', Matrix.smul_apply, smul_eq_mul, RespData.y]
    push_cast
    have hs' : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hs]
    have hs0' : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    field_simp
    rw [hs']
    ring
  · ext a b
    simp only [RespData.Qd, of_apply, hy]
    simp only [baseBranch, baseData, branchData', Matrix.smul_apply, smul_eq_mul, RespData.y]
    rw [div_div_div_cancel_right₀ hY0]
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    push_cast
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [baseBranch, baseData, branchData', RespData.y]
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [baseBranch, baseData, branchData', RespData.y]
    field_simp

/-- The noise, drift and coefficient data of (5.12) are unit free. -/
private theorem loc_units (H0 : Matrix (Site l) (Site l) ℂ) {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (baseBranch H0 E γ Y ν p').Zdir = (branchData' H0 (1 / γ) E γ ν p').Zdir ∧
      (baseBranch H0 E γ Y ν p').S = (branchData' H0 (1 / γ) E γ ν p').S ∧
      (baseBranch H0 E γ Y ν p').u = (branchData' H0 (1 / γ) E γ ν p').u ∧
      (baseBranch H0 E γ Y ν p').ξ = (branchData' H0 (1 / γ) E γ ν p').ξ ∧
      (baseBranch H0 E γ Y ν p').Nxi = (branchData' H0 (1 / γ) E γ ν p').Nxi ∧
      (baseBranch H0 E γ Y ν p').B = (branchData' H0 (1 / γ) E γ ν p').B ∧
      (baseBranch H0 E γ Y ν p').v = (branchData' H0 (1 / γ) E γ ν p').v ∧
      (baseBranch H0 E γ Y ν p').Vc = (branchData' H0 (1 / γ) E γ ν p').Vc := by
  obtain ⟨hC, hQ, hM, -, -⟩ := loc_units0 H0 (E := E) hγ hY ν p'
  have hZ : (baseBranch H0 E γ Y ν p').Zdir = (branchData' H0 (1 / γ) E γ ν p').Zdir := by
    funext j a
    simp only [RespData.Zdir, hM]
  have hS : (baseBranch H0 E γ Y ν p').S = (branchData' H0 (1 / γ) E γ ν p').S := by
    simp only [RespData.S, hQ]
  have hu : (baseBranch H0 E γ Y ν p').u = (branchData' H0 (1 / γ) E γ ν p').u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hξ : (baseBranch H0 E γ Y ν p').ξ = (branchData' H0 (1 / γ) E γ ν p').ξ := by
    funext j
    simp only [RespData.ξ, hS, hZ]
  have hN : (baseBranch H0 E γ Y ν p').Nxi = (branchData' H0 (1 / γ) E γ ν p').Nxi := by
    funext j
    simp only [RespData.Nxi, hC, hξ]
  have hB : (baseBranch H0 E γ Y ν p').B = (branchData' H0 (1 / γ) E γ ν p').B := by
    simp only [RespData.B, hu, hC, hZ]
  have hv : (baseBranch H0 E γ Y ν p').v = (branchData' H0 (1 / γ) E γ ν p').v := by
    have hg : (baseBranch H0 E γ Y ν p').gd = (branchData' H0 (1 / γ) E γ ν p').gd := by
      funext a
      simp only [RespData.gd, hC, hB, hM]
    simp only [RespData.v, hS, hg]
  have hV : (baseBranch H0 E γ Y ν p').Vc = (branchData' H0 (1 / γ) E γ ν p').Vc := by
    simp only [RespData.Vc, hv, hB]
  exact ⟨hZ, hS, hu, hξ, hN, hB, hv, hV⟩

/-! ### Smoothness along a branch -/

omit [NeZero l] in
/-- The square root is `C²` at a positive point. -/
private theorem loc_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- `remVar γ s` as a complex function of the state is `C²`. -/
private theorem loc_rv_smooth (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
  (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt

/-- The §13 data along a branch are `C²` at a state of `U`: `C_ab`, `G_ab`, `y_a` and `β`. -/
theorem loc_smooth {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ a b, ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').C a b) p) ∧
      (∀ a b, ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').G a b) p) ∧
      (∀ a, ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').y a : ℝ) : ℂ)) p) ∧
      ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ)) p := by
  have hy := (hν.2.2 p hp).2.2
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((loc_sqrt_smooth (hy x)).comp p
        (Complex.imCLM.contDiff.contDiffAt.comp p (br_smooth hν hp x)))
  refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_, ?_⟩
  · have hfun : (fun p' => (baseBranch H0 E γ Y ν p').C a b) = fun p' =>
        ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
          (branchData' H0 (1 / γ) E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := by
      funext p'
      rw [(loc_units0 H0 hγ hY ν p').1]
      rfl
    rw [hfun]
    exact (((loc_rv_smooth γ p).mul (hSs a)).mul (br_G_smooth hν hp a b)).mul (hSs b)
  · have hfun : (fun p' => (baseBranch H0 E γ Y ν p').G a b) = fun p' =>
        ((Y⁻¹ : ℝ) : ℂ) * (branchData' H0 (1 / γ) E γ ν p').G a b := rfl
    rw [hfun]
    exact contDiffAt_const.mul (br_G_smooth hν hp a b)
  · have hfun : (fun p' => (((baseBranch H0 E γ Y ν p').y a : ℝ) : ℂ)) = fun p' =>
        Complex.ofRealCLM (Complex.imCLM (((Y⁻¹ : ℝ) : ℂ) * ν p' a)) := by
      funext p'
      simp only [RespData.y, baseBranch, baseData, Complex.ofRealCLM_apply, Complex.imCLM_apply]
      congr 1
      rw [div_eq_inv_mul, Complex.ofReal_inv]
    rw [hfun]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (Complex.imCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.mul (br_smooth hν hp a)))
  · have hfun : (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
        ((Y ^ 2 : ℝ) : ℂ) * ((remVar γ p'.2 : ℝ) : ℂ) := by
      funext p'
      simp only [baseBranch, baseData]
      push_cast
      ring
    rw [hfun]
    exact contDiffAt_const.mul (loc_rv_smooth γ p)

/-- (13.2) in the units of §13 at a state of `BranchState'`: the noise and drift of `y_a`, `β`
and `C_ab`. -/
theorem loc_resp {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (j x z : Site l) :
    noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((baseBranch H0 E γ Y ν p).y x * ((baseBranch H0 E γ Y ν p).u j x).im : ℝ) : ℂ) ∧
      gen γ (fun p' => (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p =
        (((baseBranch H0 E γ Y ν p).y x * ((baseBranch H0 E γ Y ν p).v x).im : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ)) p j = 0 ∧
      gen γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ)) p =
        -(((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j =
        (baseBranch H0 E γ Y ν p).Nxi j x z + ((((baseBranch H0 E γ Y ν p).u j x).im +
          ((baseBranch H0 E γ Y ν p).u j z).im) / 2 : ℝ) * (baseBranch H0 E γ Y ν p).C x z ∧
      gen γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p =
        -(baseBranch H0 E γ Y ν p).C x z +
          ((baseBranch H0 E γ Y ν p).C * (baseBranch H0 E γ Y ν p).Vc *
            (baseBranch H0 E γ Y ν p).C) x z +
          ((((baseBranch H0 E γ Y ν p).v x).im + ((baseBranch H0 E γ Y ν p).v z).im) / 2 -
            (∑ i, (((baseBranch H0 E γ Y ν p).u i x).im -
              ((baseBranch H0 E γ Y ν p).u i z).im) ^ 2) / 8 : ℝ) *
            (baseBranch H0 E γ Y ν p).C x z +
          (∑ i, (((((baseBranch H0 E γ Y ν p).u i x).im +
            ((baseBranch H0 E γ Y ν p).u i z).im : ℝ) : ℂ) *
            (baseBranch H0 E γ Y ν p).Nxi i x z)) / 2 := by
  obtain ⟨hRS, hγ, hY, -, hν, hp, hinv, -⟩ := hst
  obtain ⟨hC, hQ, -, hy, -⟩ := loc_units0 H0 (E := E) hγ hY ν p
  obtain ⟨-, -, hu, -, hN, -, hv, hV⟩ := loc_units H0 (E := E) hγ hY ν p
  have hinv' : IsUnit (1 - (branchData' H0 (1 / γ) E γ ν p).Qd).det := by
    rw [← hQ]
    exact hinv.1
  have R := br_response hRS hγ hν hp hinv' j x z
  have hνs := br_smooth hν hp x
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (Y⁻¹ • Complex.imCLM) with hL
  have hLz : ∀ w : ℂ, L w = ((Y⁻¹ * w.im : ℝ) : ℂ) := fun w => by
    simp [hL]
  have hyfun : (fun p' => (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) = fun p' => L (ν p' x) := by
    funext p'
    rw [hLz]
    simp only [RespData.y, baseBranch, baseData, Complex.div_ofReal_im]
    rw [div_eq_inv_mul]
  have hyx : (baseBranch H0 E γ Y ν p).y x = (branchData' H0 (1 / γ) E γ ν p).y x / Y := hy x
  have hY0 : Y ≠ 0 := hY.ne'
  have hβfun : (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
      ((Y ^ 2 * remVar γ p'.2 : ℝ) : ℂ) := rfl
  have hCfun : (fun p' => (baseBranch H0 E γ Y ν p').C x z) = fun p' =>
      (branchData' H0 (1 / γ) E γ ν p').C x z := by
    funext p'
    rw [(loc_units0 H0 hγ hY ν p').1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyfun, loc_nz_clm γ L hνs, R.1, hLz, hyx, hu]
    congr 1
    rw [Complex.im_ofReal_mul]
    field_simp
  · rw [hyfun, loc_gen_clm γ L hνs, R.2.1, hLz, hyx, hv]
    congr 1
    rw [Complex.im_ofReal_mul]
    field_simp
  · rw [hβfun]
    simp [noiseCoef]
  · have hr : HasDerivAt (fun s => Y ^ 2 * remVar γ s) (-(Y ^ 2 * remVar γ p.2)) p.2 := by
      have := (((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ).const_mul
        (Y ^ 2)
      convert this using 1
      · simp only [remVar, Function.comp_def]
      · simp only [remVar]
        ring
    rw [hβfun]
    simp only [gen, hr.ofReal_comp.deriv, iteratedFDeriv_const_of_ne two_ne_zero]
    simp [baseBranch, baseData]
  · rw [hCfun, R.2.2.1, hC, hu, hN]
  · rw [hCfun, R.2.2.2, hC, hu, hN, hv, hV]

/-! ### The deterministic inputs at a state -/

/-- `‖w‖_{4,c}⁴ = ∑ |w|⁴/c` for `c ≥ 0`. -/
private theorem loc_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  rw [e, ← Real.rpow_mul_natCast hS]
  norm_num

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem loc_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- The deterministic inputs at a state of `BranchState'`, `ε = J₀/𝔪`: Ward identities ((5.11)),
the inverse cap, `E_s|u_x|² ≲ ε` and `‖B‖ ≲ √ε` ((13.9)), the first clause of (13.8) and the
rows of `J₀`. -/
theorem loc_facts (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ CW : ℝ, 0 < CW ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState' H0 E γ Y a C₀ 𝔟 ν U p →
    0 < (baseBranch H0 E γ Y ν p).m ∧ (∀ x, 0 < (baseBranch H0 E γ Y ν p).mass x) ∧
      (∀ x z, (baseBranch H0 E γ Y ν p).C z x = (baseBranch H0 E γ Y ν p).C x z) ∧
      OpNormLe (baseBranch H0 E γ Y ν p).C 1 ∧
      (∀ x z, ‖((baseBranch H0 E γ Y ν p).C * (baseBranch H0 E γ Y ν p).Cᴴ) x z‖ ≤
        ‖(baseBranch H0 E γ Y ν p).C x z‖) ∧
      (∀ x, ∑ z, ‖(baseBranch H0 E γ Y ν p).C x z‖ ^ 2 =
        (baseBranch H0 E γ Y ν p).m * (baseBranch H0 E γ Y ν p).mass x) ∧
      IsUnit (1 - (baseBranch H0 E γ Y ν p).Qd).det ∧
      L2cLe (baseBranch H0 E γ Y ν p).mass (baseBranch H0 E γ Y ν p).S C₀ ∧
      (∀ x, ∑ j, ‖(baseBranch H0 E γ Y ν p).u j x‖ ^ 2 ≤
        CW * ((baseBranch H0 E γ Y ν p).J 0 / (baseBranch H0 E γ Y ν p).m)) ∧
      OpNormLe (baseBranch H0 E γ Y ν p).B
        (CW * Real.sqrt ((baseBranch H0 E γ Y ν p).J 0 / (baseBranch H0 E γ Y ν p).m)) ∧
      (∀ q : Site l → ℂ, ∑ k, ‖((baseBranch H0 E γ Y ν p).C *ᵥ q) k‖ ^ 4 /
          (baseBranch H0 E γ Y ν p).mass k ≤ 2 * (baseBranch H0 E γ Y ν p).m *
          ((baseBranch H0 E γ Y ν p).J 0 / (baseBranch H0 E γ Y ν p).m) ^ (1 / 3 : ℝ) *
          (∑ k, ‖q k‖ ^ 2) ^ 2) ∧
      (∀ x, ∑ z, ‖(baseBranch H0 E γ Y ν p).C x z‖ ^ 4 / (baseBranch H0 E γ Y ν p).mass z ≤
        (baseBranch H0 E γ Y ν p).m ^ 2 * (baseBranch H0 E γ Y ν p).mass x ^ 2 *
          (baseBranch H0 E γ Y ν p).J 0) ∧
      0 ≤ (baseBranch H0 E γ Y ν p).J 0 / (baseBranch H0 E γ Y ν p).m := by
  obtain ⟨CW, hCW, hW⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨CM, -, hM⟩ := cl_mixed
  refine ⟨CW, hCW, ?_⟩
  intro l _ H0 E γ Y 𝔟 ν U p hst
  obtain ⟨hRS, hγ, hY, h𝔟, hν, hp, hinv, hsize⟩ := hst
  obtain ⟨hH, hHr, hroot, hG⟩ := loc_root hRS hY hν hp
  set d := baseBranch H0 E γ Y ν p with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hc, hsym, hop, hCC, hrow⟩ := loc_ward hH hHr d hm hβ hroot hG
  have W := hW l ((Y : ℂ) • respHam' H0 p.1) (Y * E) 𝔟 d hH hHr hβ hm h𝔟 hroot hG hinv hsize
  have M := (hM l ((Y : ℂ) • respHam' H0 p.1) (Y * E) d hH hHr hβ hm hroot hG).1
  have hJ := loc_Jrow d hm hc
  have hε : 0 ≤ d.J 0 / d.m := by
    have h1 : 0 ≤ ∑ z, ‖d.C 0 z‖ ^ 4 / d.mass z :=
      Finset.sum_nonneg fun z _ => div_nonneg (by positivity) (hc z).le
    have h2 : 0 < d.m ^ 2 * d.mass 0 ^ 2 := by
      have := hc 0
      positivity
    have h0 : 0 ≤ d.J 0 := (mul_nonneg_iff_of_pos_left h2).1 (h1.trans (hJ 0))
    exact div_nonneg h0 hm.le
  refine ⟨hm, hc, hsym, hop, hCC, hrow, hinv.1, hinv.2, W.1, ?_, fun q => ?_, hJ, hε⟩
  · intro f
    have hcol : ∀ x, ∑ y, ‖(((fun _ : Site l => (1 : ℝ)) y / (fun _ : Site l => (1 : ℝ)) x : ℝ) :
        ℂ) * d.C y x‖ ^ 2 ≤ 1 ^ 2 * (d.m * d.mass x) := fun x => by
      simp only [div_one, Complex.ofReal_one, one_mul, one_pow]
      rw [← hrow x]
      exact le_of_eq (Finset.sum_congr rfl fun y _ => by rw [hsym])
    have h := W.2.2.2.2.2.2 (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl one_le_two hcol hcol f
    simp only [Complex.ofReal_one, one_mul, div_one, mul_one, loc_w2] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at h2
    exact h2
  · have := M q
    rw [loc_w4 (fun k => (hc k).le), loc_w2,
      show Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 4 = (Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at this
    exact this

/-! ### Noise and drift of `𝓛` -/

/-- The Ward identities at every state of a branch, in the units of §13: `C` symmetric and
`∑_z|C_xz|² = 𝔪c_x`. -/
theorem loc_wardU {E γ Y : ℝ} (hRS : RealSym H0) (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p' : (Site l → ℝ) × ℝ} (hp' : p' ∈ U) :
    (∀ x z, (baseBranch H0 E γ Y ν p').C z x = (baseBranch H0 E γ Y ν p').C x z) ∧
      (∀ x, ∑ z, ‖(baseBranch H0 E γ Y ν p').C x z‖ ^ 2 =
        (baseBranch H0 E γ Y ν p').m * (baseBranch H0 E γ Y ν p').mass x) ∧
      (∀ x, 0 < (baseBranch H0 E γ Y ν p').y x) := by
  obtain ⟨hH, hHr, hroot, hG⟩ := loc_root hRS hY hν hp'
  have hm : 0 < (baseBranch H0 E γ Y ν p').m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < (baseBranch H0 E γ Y ν p').β := by
    change 0 < Y ^ 2 * remVar γ p'.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨-, hsym, -, -, hrow⟩ := loc_ward hH hHr _ hm hβ hroot hG
  exact ⟨hsym, hrow, hroot.2.2⟩

/-- `T⁰_xz = |C_xz|²/𝔪 = γY·C_xz·C̄_xz` as a complex function of the state. -/
private theorem loc_T0fun (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (x z : Site l) :
    (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) = fun p' =>
      ((γ * Y : ℝ) : ℂ) * ((baseBranch H0 E γ Y ν p').C x z *
        star ((baseBranch H0 E γ Y ν p').C x z)) := by
  funext p'
  change ((‖(baseBranch H0 E γ Y ν p').C x z‖ ^ 2 / (1 / (γ * Y)) : ℝ) : ℂ) = _
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  field_simp

/-- The noise and drift of `T⁰_xz` from those of `C_xz`. -/
private theorem loc_T0 {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p j =
      ((γ * Y : ℝ) : ℂ) * (noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j *
        star ((baseBranch H0 E γ Y ν p).C x z) + (baseBranch H0 E γ Y ν p).C x z *
        star (noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j))) ∧
    gen γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p =
      ((γ * Y : ℝ) : ℂ) * (gen γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p *
        star ((baseBranch H0 E γ Y ν p).C x z) + (baseBranch H0 E γ Y ν p).C x z *
        star (gen γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p) +
        ∑ j, noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j *
          star (noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j)) := by
  have hC := (loc_smooth hγ hY hν hp).1 x z
  have P := loc_prod_clm hγ (Complex.conjCLE : ℂ →L[ℝ] ℂ) hC
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at P
  have hW : ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').C x z *
      starRingEnd ℂ ((baseBranch H0 E γ Y ν p').C x z)) p :=
    hC.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p hC)
  rw [loc_T0fun]
  simp only [Complex.star_def]
  refine ⟨contDiffAt_const.mul hW, fun j => ?_, ?_⟩
  · rw [loc_nz_rsmul γ _ hW, P.1 j]
  · rw [loc_gen_rsmul γ _ hW, P.2]

/-- The noise and drift of the entries of `𝓛` from those of `T⁰`; both are symmetric. -/
private theorem loc_lapM {E γ Y : ℝ} (hRS : RealSym H0) (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ j x b, noiseM γ (baseLap H0 E γ Y ν) p j x b =
      (if x = b then ∑ z, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p j
        else 0) - noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x b : ℝ) : ℂ)) p j) ∧
    (∀ x b, genM γ (baseLap H0 E γ Y ν) p x b =
      (if x = b then ∑ z, gen γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p
        else 0) - gen γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x b : ℝ) : ℂ)) p) ∧
    (∀ j x z, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 z x : ℝ) : ℂ)) p j =
      noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p j) ∧
    (∀ x z, gen γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 z x : ℝ) : ℂ)) p =
      gen γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p) := by
  have hU : ∀ᶠ p' in 𝓝 p, p' ∈ U := hν.1.mem_nhds hp
  have hT := fun x z => (loc_T0 hγ hY hν hp x z).1
  have hlap : ∀ x b, (fun p' => baseLap H0 E γ Y ν p' x b) =ᶠ[𝓝 p] fun p' =>
      (if x = b then ∑ z, (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ) else 0) -
        (((baseBranch H0 E γ Y ν p').T0 x b : ℝ) : ℂ) := fun x b =>
    hU.mono fun p' hp' => by
      have hrow := (loc_wardU hRS hγ hY hν hp').2.1 x
      have hm : (baseBranch H0 E γ Y ν p').m ≠ 0 := by
        change 1 / (γ * Y) ≠ 0
        positivity
      simp only [baseLap, Matrix.map_apply, RespData.Lap, Matrix.sub_apply, diagonal_apply,
        of_apply]
      by_cases h : x = b
      · subst h
        simp only [ite_true]
        push_cast
        congr 1
        rw [← Complex.ofReal_sum]
        congr 1
        simp only [RespData.T0, ← Finset.sum_div, hrow]
        field_simp
      · simp [h]
  have hsym : ∀ x z, (fun p' => (((baseBranch H0 E γ Y ν p').T0 z x : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ) := fun x z =>
    hU.mono fun p' hp' => by
      simp only [RespData.T0, (loc_wardU hRS hγ hY hν hp').1 x z]
  refine ⟨fun j x b => ?_, fun x b => ?_, fun j x z => loc_nz_congr γ (hsym x z) j,
    fun x z => loc_gen_congr γ (hsym x z)⟩
  · simp only [noiseM, of_apply]
    rw [loc_nz_congr γ (hlap x b) j]
    by_cases h : x = b
    · simp only [h, ite_true]
      rw [loc_nz_sub γ (ContDiffAt.sum fun z _ => hT b z) (hT b b),
        loc_nz_sum γ _ (fun z => hT b z)]
    · simp only [h, ite_false]
      rw [loc_nz_sub γ contDiffAt_const (hT x b), loc_nz_const]
  · simp only [genM, of_apply]
    rw [loc_gen_congr γ (hlap x b)]
    by_cases h : x = b
    · simp only [h, ite_true]
      rw [loc_gen_sub γ (ContDiffAt.sum fun z _ => hT b z) (hT b b),
        loc_gen_sum γ _ (fun z => hT b z)]
    · simp only [h, ite_false]
      rw [loc_gen_sub γ contDiffAt_const (hT x b), loc_gen_const]

/-! ### Row estimates -/

omit [NeZero l] in
/-- `ε·ε^{1/3} = (ε^{2/3})²`. -/
private theorem loc_eps {ε : ℝ} (hε : 0 ≤ ε) : ε * ε ^ (1 / 3 : ℝ) = (ε ^ (2 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
  calc ε * ε ^ (1 / 3 : ℝ) = ε ^ (1 : ℝ) * ε ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
    _ = ε ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add' hε (by norm_num)).symm
    _ = _ := by norm_num

omit [NeZero l] in
/-- `(∑ ab/c)² ≤ (∑ a²/c)(∑ b²/c)`. -/
private theorem loc_cs_c {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    (∑ i ∈ s, a i * b i / c i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 / c i) * ∑ i ∈ s, b i ^ 2 / c i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (c i))
    (fun i => b i / Real.sqrt (c i))
  have e1 : ∀ i, a i / Real.sqrt (c i) * (b i / Real.sqrt (c i)) = a i * b i / c i := fun i => by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc i).le]
  have e2 : ∀ i, (a i / Real.sqrt (c i)) ^ 2 = a i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (b i / Real.sqrt (c i)) ^ 2 = b i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h
  exact h

omit [NeZero l] in
/-- `(∑ p a b)² ≤ (∑ p a²)(∑ p b²)` for `p ≥ 0`. -/
private theorem loc_cs_p {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i * a i * b i) ^ 2 ≤ (∑ i ∈ s, p i * a i ^ 2) * ∑ i ∈ s, p i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i) * a i)
    (fun i => Real.sqrt (p i) * b i)
  have e1 : ∀ i, Real.sqrt (p i) * a i * (Real.sqrt (p i) * b i) = p i * a i * b i := fun i => by
    have := Real.mul_self_sqrt (hp i)
    linear_combination a i * b i * this
  have e2 : ∀ i, (Real.sqrt (p i) * a i) ^ 2 = p i * a i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hp i)]
  have e3 : ∀ i, (Real.sqrt (p i) * b i) ^ 2 = p i * b i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hp i)]
  simp only [e1, e2, e3] at h
  exact h

/-- Entry of a product through a diagonal. -/
theorem loc_mdm (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ k, M a k * w k * N k b := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal]

/-- The internal row bound behind (13.10): for every row `x` and weights `q`,
`∑ⱼ|∑_z N(j)_xz q_z|² ≤ 2C₀²𝔪c_xε^{2/3}∑|q|²`, from the white covariance of `ξ`, Hölder and the
first clause of (13.8). -/
theorem loc_int (d : RespData l) {C₀ : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hS : L2cLe d.mass d.S C₀)
    (hM : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (x : Site l) (q : Site l → ℂ) :
    ∑ j, ‖∑ z, d.Nxi j x z * q z‖ ^ 2 ≤
      2 * C₀ ^ 2 * d.m * d.mass x * (d.J 0 / d.m) ^ (2 / 3 : ℝ) * ∑ z, ‖q z‖ ^ 2 := by
  set ε := d.J 0 / d.m with hεd
  set ρ : Site l → ℂ := fun k => -(d.C x k * (d.C *ᵥ q) k) with hρ
  have hI : ∀ j, ∑ z, d.Nxi j x z * q z = ∑ k, ρ k * d.ξ j k := fun j => by
    simp only [RespData.Nxi, Matrix.neg_apply, loc_mdm, hρ, mulVec, dotProduct]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by
      ring)
  have hW := loc_white d hm hc hS ρ
  simp only [← hI] at hW
  set Q := ∑ z, ‖q z‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hR : ∑ k, ‖ρ k‖ ^ 2 / d.mass k ≤ 2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q := by
    have e : ∑ k, ‖ρ k‖ ^ 2 / d.mass k =
        ∑ k, ‖d.C x k‖ ^ 2 * ‖(d.C *ᵥ q) k‖ ^ 2 / d.mass k :=
      Finset.sum_congr rfl fun k _ => by rw [hρ, norm_neg, norm_mul, mul_pow]
    rw [e]
    have h1 := loc_cs_c Finset.univ (fun k => ‖d.C x k‖ ^ 2) (fun k => ‖(d.C *ᵥ q) k‖ ^ 2)
      d.mass hc
    simp only [← pow_mul] at h1
    have h2 : (∑ k, ‖d.C x k‖ ^ 2 * ‖(d.C *ᵥ q) k‖ ^ 2 / d.mass k) ^ 2 ≤
        (2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q) ^ 2 := by
      refine h1.trans ?_
      have hJx := hJ x
      have hMq := hM q
      have hJe : d.J 0 = ε * d.m := by rw [hεd]; field_simp
      have e3 := loc_eps hε
      have hA : 0 ≤ ∑ k, ‖d.C x k‖ ^ 4 / d.mass k :=
        Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
      have hB : 0 ≤ ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k :=
        Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
      have hr : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε _
      calc (∑ k, ‖d.C x k‖ ^ 4 / d.mass k) * ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
            (d.m ^ 2 * d.mass x ^ 2 * d.J 0) * (2 * d.m * ε ^ (1 / 3 : ℝ) * Q ^ 2) :=
            mul_le_mul hJx hMq hB (le_trans hA hJx)
        _ = 2 * d.m ^ 4 * d.mass x ^ 2 * (ε * ε ^ (1 / 3 : ℝ)) * Q ^ 2 := by rw [hJe]; ring
        _ = 2 * d.m ^ 4 * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ)) ^ 2 * Q ^ 2 := by rw [e3]
        _ ≤ (2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q) ^ 2 := by
          have : 0 ≤ d.m ^ 4 * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ)) ^ 2 * Q ^ 2 := by positivity
          nlinarith
    have hpos : 0 ≤ 2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q := by
      have := hc x
      have := Real.rpow_nonneg hε (2 / 3 : ℝ)
      positivity
    exact le_of_pow_le_pow_left₀ two_ne_zero hpos h2
  calc _ ≤ C₀ ^ 2 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := hW
    _ ≤ C₀ ^ 2 / d.m * (2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q) :=
        mul_le_mul_of_nonneg_left hR (div_nonneg (sq_nonneg _) hm.le)
    _ = _ := by field_simp

/-- `P_xz = |C_xz|²/(𝔪c_x)`. -/
private theorem loc_P (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (x z : Site l) :
    d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := by
  have := (hc x).ne'
  have := (hc z).ne'
  have := hm.ne'
  simp only [RespData.P, RespData.D]
  field_simp

/-- `V_x(f)` for a real test. -/
private theorem loc_var (d : RespData l) (f : Site l → ℝ) (x : Site l) :
    d.varAt (fun i => (f i : ℂ)) x = ∑ z, d.P x z * (f z - f x) ^ 2 := by
  simp only [RespData.varAt]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The first row bound of (13.10) before division by `c_x²`. -/
private theorem loc_row1 (d : RespData l) {C₀ CW : ℝ} (hCW : 0 ≤ CW) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ CW * (d.J 0 / d.m))
    (hM : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (f : Site l → ℝ) (x : Site l) :
    ∑ j, ‖∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
        d.C x z) * star (d.C x z) + d.C x z * star (d.Nxi j x z +
        ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z)) * ((f x : ℂ) - f z)‖ ^ 2 ≤
      (16 * C₀ ^ 2 + 8 * CW) * d.mass x ^ 2 * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) *
        ∑ z, d.P x z * (f z - f x) ^ 2 := by
  set ε := d.J 0 / d.m with hεd
  set V := ∑ z, d.P x z * (f z - f x) ^ 2 with hV
  have hP0 : ∀ z, 0 ≤ d.P x z := fun z => by
    rw [loc_P d hm hc]
    exact div_nonneg (sq_nonneg _) (mul_pos hm (hc x)).le
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun z _ => mul_nonneg (hP0 z) (sq_nonneg _)
  have hP1 : ∑ z, d.P x z = 1 := by
    simp only [loc_P d hm hc, ← Finset.sum_div, hrow x]
    exact div_self (mul_pos hm (hc x)).ne'
  set I : Site l → ℂ := fun j => ∑ z, d.Nxi j x z * (star (d.C x z) * ((f x - f z : ℝ) : ℂ))
    with hI
  set Ex : Site l → ℝ := fun j => d.mass x * ∑ z, d.P x z *
    ((d.u j x).im + (d.u j z).im) * (f x - f z) with hEx
  have hsplit : ∀ j, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
      ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) + d.C x z *
      star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z)) *
      ((f x : ℂ) - f z) = ((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j)) + (Ex j : ℂ) := fun j => by
    simp only [hI, hEx, star_sum]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [loc_P d hm hc]
    have hm' : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hc' : (d.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc x).ne'
    simp only [star_add, star_mul', star_sub, star_div₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, map_ofNat]
    have hcc' : d.C x z * (starRingEnd ℂ) (d.C x z) = ((‖d.C x z‖ : ℂ)) ^ 2 := by
      rw [Complex.mul_conj']
    push_cast
    field_simp
    linear_combination (((d.u j x).im + (d.u j z).im : ℂ) * (f x - f z) * 2) * hcc'
  simp only [hsplit]
  have hq : ∑ z, ‖star (d.C x z) * ((f x - f z : ℝ) : ℂ)‖ ^ 2 = d.m * d.mass x * V := by
    rw [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, loc_P d hm hc]
    have := (hc x).ne'
    have := hm.ne'
    field_simp
    ring
  have hI2 : ∑ j, ‖I j‖ ^ 2 ≤
      2 * C₀ ^ 2 * d.m * d.mass x * ε ^ (2 / 3 : ℝ) * (d.m * d.mass x * V) := by
    have h := loc_int d hm hc hS hM hJ hε x (fun z => star (d.C x z) * ((f x - f z : ℝ) : ℂ))
    rw [hq] at h
    exact h
  have hw : ∀ y, ∑ j, (d.u j y).im ^ 2 ≤ CW * ε := fun y =>
    (Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hu y)
  have hE2 : ∑ j, Ex j ^ 2 ≤ d.mass x ^ 2 * (4 * CW * ε) * V := by
    have h1 : ∀ j, Ex j ^ 2 ≤ d.mass x ^ 2 *
        ((∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2) * V) := fun j => by
      rw [hEx]
      simp only
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h := loc_cs_p Finset.univ (d.P x) (fun z => (d.u j x).im + (d.u j z).im)
        (fun z => f x - f z) hP0
      have hb : ∑ z, d.P x z * (f x - f z) ^ 2 = V := by
        rw [hV]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hb] at h
      exact h
    have h2 : ∑ j, ∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2 ≤ 4 * CW * ε := by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ z, d.P x z * (4 * CW * ε) := Finset.sum_le_sum fun z _ => by
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (hP0 z)
              calc ∑ j, ((d.u j x).im + (d.u j z).im) ^ 2 ≤
                    ∑ j, (2 * (d.u j x).im ^ 2 + 2 * (d.u j z).im ^ 2) :=
                    Finset.sum_le_sum fun j _ => by
                      nlinarith [sq_nonneg ((d.u j x).im - (d.u j z).im)]
                _ = 2 * (∑ j, (d.u j x).im ^ 2) + 2 * ∑ j, (d.u j z).im ^ 2 := by
                    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
                _ ≤ 4 * CW * ε := by linarith [hw x, hw z]
        _ = 4 * CW * ε := by rw [← Finset.sum_mul, hP1, one_mul]
    calc ∑ j, Ex j ^ 2 ≤ ∑ j, d.mass x ^ 2 *
          ((∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2) * V) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = d.mass x ^ 2 * (∑ j, ∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2) * V := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ d.mass x ^ 2 * (4 * CW * ε) * V := by
          have := sq_nonneg (d.mass x)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 this) hV0
  have hmi : 0 ≤ d.m⁻¹ := inv_nonneg.2 hm.le
  have hstep : ∀ j, ‖((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j)) + (Ex j : ℂ)‖ ^ 2 ≤
      8 * d.m⁻¹ ^ 2 * ‖I j‖ ^ 2 + 2 * Ex j ^ 2 := fun j => by
    have h1 := loc_sq_add (((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j))) (Ex j : ℂ)
    have h3 : ‖I j + star (I j)‖ ≤ 2 * ‖I j‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      linarith
    have h2 : ‖((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j))‖ ^ 2 ≤ 4 * d.m⁻¹ ^ 2 * ‖I j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmi, mul_pow]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg d.m⁻¹]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    linarith
  have he : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  calc ∑ j, ‖((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j)) + (Ex j : ℂ)‖ ^ 2 ≤
        ∑ j, (8 * d.m⁻¹ ^ 2 * ‖I j‖ ^ 2 + 2 * Ex j ^ 2) := Finset.sum_le_sum fun j _ => hstep j
    _ = 8 * d.m⁻¹ ^ 2 * (∑ j, ‖I j‖ ^ 2) + 2 * ∑ j, Ex j ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 8 * d.m⁻¹ ^ 2 * (2 * C₀ ^ 2 * d.m * d.mass x * ε ^ (2 / 3 : ℝ) *
          (d.m * d.mass x * V)) + 2 * (d.mass x ^ 2 * (4 * CW * ε) * V) := by
        have := sq_nonneg d.m⁻¹
        nlinarith
    _ = 16 * C₀ ^ 2 * d.mass x ^ 2 * ε ^ (2 / 3 : ℝ) * V + 8 * CW * d.mass x ^ 2 * ε * V := by
        field_simp
        ring
    _ ≤ (16 * C₀ ^ 2 + 8 * CW) * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ) + ε) * V := by
        have h1 : 0 ≤ C₀ ^ 2 * d.mass x ^ 2 * ε * V := by positivity
        have h2 : 0 ≤ CW * d.mass x ^ 2 * ε ^ (2 / 3 : ℝ) * V := by positivity
        nlinarith

/-- A matrix of Laplacian shape `M_xb = δ_xb∑_z τ_xz − τ_xb` acts by
`(Mf)_x = ∑_z τ_xz(f_x − f_z)`. -/
private theorem loc_lapvec {R : Type*} [CommRing R] (M : Matrix (Site l) (Site l) R)
    (τ : Site l → Site l → R)
    (hM : ∀ x b, M x b = (if x = b then ∑ z, τ x z else 0) - τ x b) (f : Site l → R)
    (x : Site l) : (M *ᵥ f) x = ∑ z, τ x z * (f x - f z) := by
  simp only [mulVec, dotProduct, hM, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub, Finset.sum_mul]

/-- The quadratic form of a symmetric matrix of Laplacian shape:
`f·Mh = ½∑_{x,z} τ_xz(f_x − f_z)(h_x − h_z)`. -/
private theorem loc_lapform {R : Type*} [Field R] [CharZero R] (M : Matrix (Site l) (Site l) R)
    (τ : Site l → Site l → R)
    (hM : ∀ x b, M x b = (if x = b then ∑ z, τ x z else 0) - τ x b)
    (hτ : ∀ x z, τ z x = τ x z) (f h : Site l → R) :
    f ⬝ᵥ (M *ᵥ h) = (1 / 2 : R) * ∑ x, ∑ z, τ x z * (f x - f z) * (h x - h z) := by
  have h1 : f ⬝ᵥ (M *ᵥ h) = ∑ x, ∑ z, f x * τ x z * (h x - h z) := by
    simp only [dotProduct, loc_lapvec M τ hM h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h2 : f ⬝ᵥ (M *ᵥ h) = -∑ x, ∑ z, f z * τ x z * (h x - h z) := by
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ => by rw [hτ]; ring
  have h3 : ∑ x, ∑ z, τ x z * (f x - f z) * (h x - h z) =
      (∑ x, (∑ z, f x * τ x z * (h x - h z))) - ∑ x, ∑ z, f z * τ x z * (h x - h z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h3]
  linear_combination (1 / 2 : R) * h1 + (1 / 2 : R) * h2

/-- `𝔪⁻¹ = γY` for the §13 data. -/
private theorem loc_minv (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (p : (Site l → ℝ) × ℝ) : (baseBranch H0 E γ Y ν p).m⁻¹ = γ * Y := by
  change (1 / (γ * Y))⁻¹ = γ * Y
  rw [one_div, inv_inv]

/-- `u(j) = Z(j) − ξ(j)` when `I − 𝒬` is invertible. -/
theorem loc_u_eq (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j x : Site l) :
    d.u j x = d.Zdir j x - d.ξ j x := by
  have h : d.S * d.Qd = d.S - 1 := by
    have e : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    rw [mul_sub, mul_one] at e
    rw [← e]
    abel
  simp only [RespData.u, RespData.ξ, h, sub_mulVec, one_mulVec, neg_sub, Pi.sub_apply]

/-- `Z(j)_x = δ_xj/√(𝔪c_j)`. -/
private theorem loc_Zdir_sum (d : RespData l) (α : Site l → ℂ) (j : Site l) :
    ∑ x, α x * d.Zdir j x = α j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
  simp only [RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The exterior noise `Im u` is white up to the inverse cap:
`∑ⱼ(∑ₓ αₓ Im u(j)ₓ)² ≤ 2(1 + C₀²)𝔪⁻¹∑ₓ αₓ²/cₓ` for real `α`. -/
private theorem loc_white_u (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) {C₀ : ℝ}
    (hdet : IsUnit (1 - d.Qd).det) (hS : L2cLe d.mass d.S C₀) (α : Site l → ℝ) :
    ∑ j, (∑ x, α x * (d.u j x).im) ^ 2 ≤ 2 * (1 + C₀ ^ 2) / d.m * ∑ x, α x ^ 2 / d.mass x := by
  have hW := loc_white d hm hc hS (fun x => (α x : ℂ))
  have h1 : ∀ j, (∑ x, α x * (d.u j x).im) ^ 2 ≤
      2 * (α j ^ 2 / (d.m * d.mass j)) + 2 * ‖∑ x, (α x : ℂ) * d.ξ j x‖ ^ 2 := fun j => by
    have e : ∑ x, α x * (d.u j x).im = (∑ x, (α x : ℂ) * d.u j x).im := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Complex.im_ofReal_mul]
    have e2 : ∑ x, (α x : ℂ) * d.u j x = (α j : ℂ) * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) -
        ∑ x, (α x : ℂ) * d.ξ j x := by
      simp only [loc_u_eq d hdet, mul_sub, Finset.sum_sub_distrib, loc_Zdir_sum]
    have h3 : (∑ x, α x * (d.u j x).im) ^ 2 ≤ ‖∑ x, (α x : ℂ) * d.u j x‖ ^ 2 := by
      rw [e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    refine h3.trans ?_
    rw [e2, sub_eq_add_neg]
    refine (loc_sq_add _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs,
      sq_abs, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (mul_pos hm (hc j)).le]
    rw [mul_one_div]
  calc ∑ j, (∑ x, α x * (d.u j x).im) ^ 2 ≤
        ∑ j, (2 * (α j ^ 2 / (d.m * d.mass j)) + 2 * ‖∑ x, (α x : ℂ) * d.ξ j x‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 2 / d.m * (∑ x, α x ^ 2 / d.mass x) + 2 * ∑ j, ‖∑ x, (α x : ℂ) * d.ξ j x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have := (hc x).ne'
        have := hm.ne'
        field_simp
    _ ≤ 2 / d.m * (∑ x, α x ^ 2 / d.mass x) + 2 * (C₀ ^ 2 / d.m * ∑ x, α x ^ 2 / d.mass x) := by
        have e : ∑ k, ‖(α k : ℂ)‖ ^ 2 / d.mass k = ∑ x, α x ^ 2 / d.mass x :=
          Finset.sum_congr rfl fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [e] at hW
        linarith
    _ = 2 * (1 + C₀ ^ 2) / d.m * ∑ x, α x ^ 2 / d.mass x := by ring

/-- The internal coefficient of the second clause of (13.10) for tests centred at `b`:
`|∑_{x,z} C_xb C_bz C̄_xz (φ_x − φ_z)(ψ_x − ψ_z)|² ≤ 16(∑|C_bx|²φ²)(∑|C_bx|²ψ²)`. -/
private theorem loc_kappa (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (hCC : ∀ x z, ‖(d.C * d.Cᴴ) x z‖ ≤ ‖d.C x z‖) (b : Site l)
    (φ ψ : Site l → ℝ) :
    ‖∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * (((φ x - φ z) * (ψ x - ψ z) : ℝ) : ℂ)‖ ^ 2 ≤
      16 * ((∑ x, ‖d.C b x‖ ^ 2 * φ x ^ 2) * ∑ x, ‖d.C b x‖ ^ 2 * ψ x ^ 2) := by
  set A := ∑ x, ‖d.C b x‖ ^ 2 * φ x ^ 2 with hA
  set B := ∑ x, ‖d.C b x‖ ^ 2 * ψ x ^ 2 with hB
  set S1 := ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ x * ψ x : ℝ) : ℂ) with hS1
  set S2 := ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ x * ψ z : ℝ) : ℂ) with hS2
  have hswap : ∀ g : Site l → Site l → ℂ, ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * g z x =
      ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * g x z := fun g => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym b z, hsym x b, hsym x z]
    ring
  have hκ : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) *
      (((φ x - φ z) * (ψ x - ψ z) : ℝ) : ℂ) = 2 * S1 - 2 * S2 := by
    have e1 : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ z : ℝ) : ℂ) = S1 :=
      hswap fun x z => ((φ x * ψ x : ℝ) : ℂ)
    have e2 : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ x : ℝ) : ℂ) = S2 :=
      hswap fun x z => ((φ x * ψ z : ℝ) : ℂ)
    have e : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) *
        (((φ x - φ z) * (ψ x - ψ z) : ℝ) : ℂ) =
        S1 - S2 - (∑ x, (∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ x : ℝ) : ℂ))) +
          ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ z : ℝ) : ℂ) := by
      rw [hS1, hS2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      push_cast
      ring
    rw [e, e2, e1]
    ring
  have hT1 : ‖S1‖ ^ 2 ≤ A * B := by
    have e : S1 = ∑ x, d.C x b * ((φ x * ψ x : ℝ) : ℂ) * (d.C * d.Cᴴ) b x := by
      rw [hS1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [conjTranspose_apply]
      ring
    have h1 : ‖S1‖ ≤ ∑ x, ‖d.C b x‖ ^ 2 * |φ x| * |ψ x| := by
      rw [e]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsym b x]
      have := hCC b x
      have h0 : 0 ≤ |φ x| * |ψ x| := by positivity
      calc ‖d.C b x‖ * (|φ x| * |ψ x|) * ‖(d.C * d.Cᴴ) b x‖ ≤
            ‖d.C b x‖ * (|φ x| * |ψ x|) * ‖d.C b x‖ :=
            mul_le_mul_of_nonneg_left this (mul_nonneg (norm_nonneg _) h0)
        _ = _ := by ring
    have h2 := loc_cs_p Finset.univ (fun x => ‖d.C b x‖ ^ 2) (fun x => |φ x|) (fun x => |ψ x|)
      (fun x => sq_nonneg _)
    simp only [sq_abs] at h2
    calc ‖S1‖ ^ 2 ≤ (∑ x, ‖d.C b x‖ ^ 2 * |φ x| * |ψ x|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ A * B := h2
  have hT2 : ‖S2‖ ^ 2 ≤ A * B := by
    set q : Site l → ℂ := fun z => d.C b z * (ψ z : ℂ) with hq
    have e : S2 = ∑ x, (d.C x b * (φ x : ℂ)) * star ((d.C *ᵥ star q) x) := by
      rw [hS2]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mulVec, dotProduct, star_sum, star_mul', star_star, Finset.mul_sum, hq,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      push_cast
      ring
    have h1 := loc_ccs Finset.univ (fun x => d.C x b * (φ x : ℂ))
      (fun x => star ((d.C *ᵥ star q) x))
    rw [← e] at h1
    have h2 : ∑ x, ‖star ((d.C *ᵥ star q) x)‖ ^ 2 ≤ B := by
      simp only [norm_star]
      have := hop (star q)
      rw [one_pow, one_mul] at this
      refine this.trans (le_of_eq ?_)
      rw [hB]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Pi.star_apply, norm_star, hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
    have h3 : ∑ x, ‖d.C x b * (φ x : ℂ)‖ ^ 2 = A := by
      rw [hA]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hsym b x]
    rw [h3] at h1
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hA0)
  rw [hκ, sub_eq_add_neg]
  refine (loc_sq_add _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_two, mul_pow, mul_pow]
  nlinarith

/-- `∑_x |C_bx|²(f_x − f_b)² = 𝔪c_b V_b(f)`. -/
private theorem loc_var' (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (f : Site l → ℝ) (b : Site l) :
    ∑ x, ‖d.C b x‖ ^ 2 * (f x - f b) ^ 2 = d.m * d.mass b * ∑ z, d.P b z * (f z - f b) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [loc_P d hm hc]
  have := (hc b).ne'
  have := hm.ne'
  field_simp

/-- The second clause of (13.10) before the identification of `f·𝓛h`. -/
private theorem loc_row2 (d : RespData l) {C₀ : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hCC : ∀ x z, ‖(d.C * d.Cᴴ) x z‖ ≤ ‖d.C x z‖) (hdet : IsUnit (1 - d.Qd).det)
    (hS : L2cLe d.mass d.S C₀) (f h : Site l → ℝ) :
    ∑ j, ‖(1 / 2 : ℂ) * ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
        ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
        d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
        d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z))‖ ^ 2 ≤
      (36 * C₀ ^ 2 + 4) / d.m * ∑ x, d.mass x * (∑ z, d.P x z * (f z - f x) ^ 2) *
        ∑ z, d.P x z * (h z - h x) ^ 2 := by
  set δ : Site l → Site l → ℝ := fun x z => (f x - f z) * (h x - h z) with hδ
  set Vf : Site l → ℝ := fun x => ∑ z, d.P x z * (f z - f x) ^ 2 with hVf
  set Vh : Site l → ℝ := fun x => ∑ z, d.P x z * (h z - h x) ^ 2 with hVh
  have hP0 : ∀ x z, 0 ≤ d.P x z := fun x z => by
    rw [loc_P d hm hc]
    exact div_nonneg (sq_nonneg _) (mul_pos hm (hc x)).le
  have hVf0 : ∀ x, 0 ≤ Vf x := fun x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hP0 x z) (sq_nonneg _)
  have hVh0 : ∀ x, 0 ≤ Vh x := fun x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hP0 x z) (sq_nonneg _)
  set SV := ∑ x, d.mass x * Vf x * Vh x with hSV
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hc x).le (hVf0 x)) (hVh0 x)
  set κ : Site l → ℂ := fun k => ∑ x, ∑ z, d.C x k * d.C k z * star (d.C x z) * (δ x z : ℂ)
    with hκ
  set S : Site l → ℂ := fun j => ∑ x, ∑ z, d.Nxi j x z * star (d.C x z) * (δ x z : ℂ) with hS'
  set α : Site l → ℝ := fun x => d.m⁻¹ * ∑ z, ‖d.C x z‖ ^ 2 * δ x z with hα
  set X : Site l → ℝ := fun j => ∑ x, α x * (d.u j x).im with hX
  have hsplit : ∀ j, (1 / 2 : ℂ) * ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
      ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
      d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
      d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z)) =
      ((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j)) + (X j : ℂ) := fun j => by
    have hcc : ∀ x z, d.C x z * star (d.C x z) = ((‖d.C x z‖ ^ 2 : ℝ) : ℂ) := fun x z => by
      rw [Complex.star_def, Complex.mul_conj']
      push_cast
      ring
    have e1 : ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
        ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
        d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
        d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z)) =
        ((d.m⁻¹ : ℝ) : ℂ) * (S j + star (S j)) +
        (∑ x, (∑ z, ((d.m⁻¹ * ((d.u j x).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ))) +
        ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j z).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) := by
      simp only [hS', star_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      have := hcc x z
      rw [Complex.star_def] at this
      simp only [hδ]
      push_cast at this ⊢
      linear_combination (((d.u j x).im + (d.u j z).im : ℂ) * ((f x : ℂ) - f z) *
        ((h x : ℂ) - h z) * ((d.m : ℂ)⁻¹)) * this
    have e2 : ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j z).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) =
        ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j x).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hsym z x]
      simp only [hδ]
      push_cast
      ring
    have e3 : ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j x).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) =
        (X j : ℂ) := by
      simp only [hX, hα]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [e1, e2, e3]
    push_cast
    ring
  -- the internal part
  have hSk : ∀ j, S j = ∑ k, (-κ k) * d.ξ j k := fun j => by
    calc S j = ∑ x, ∑ z, ∑ k, -(d.C x k * d.ξ j k * d.C k z * star (d.C x z) * (δ x z : ℂ)) := by
          simp only [hS', RespData.Nxi, Matrix.neg_apply, loc_mdm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      _ = ∑ x, ∑ k, ∑ z, -(d.C x k * d.ξ j k * d.C k z * star (d.C x z) * (δ x z : ℂ)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ k, ∑ x, ∑ z, -(d.C x k * d.ξ j k * d.C k z * star (d.C x z) * (δ x z : ℂ)) :=
          Finset.sum_comm
      _ = _ := by
          simp only [hκ, Finset.sum_mul, neg_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
  have hκb : ∀ b, ‖κ b‖ ^ 2 ≤ 16 * (d.m * d.mass b * Vf b) * (d.m * d.mass b * Vh b) := by
    intro b
    have hk := loc_kappa d hsym hop hCC b (fun x => f x - f b) (fun x => h x - h b)
    simp only [sub_sub_sub_cancel_right, loc_var' d hm hc] at hk
    have e : κ b = ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) *
        (((f x - f z) * (h x - h z) : ℝ) : ℂ) := rfl
    rw [e]
    refine hk.trans (le_of_eq ?_)
    ring
  have hSS : ∑ j, ‖S j‖ ^ 2 ≤ 16 * C₀ ^ 2 * d.m * SV := by
    have hW := loc_white d hm hc hS (fun k => -κ k)
    simp only [← hSk] at hW
    refine hW.trans ?_
    have h2 : ∑ k, ‖-κ k‖ ^ 2 / d.mass k ≤ ∑ k, 16 * d.m ^ 2 * (d.mass k * Vf k * Vh k) :=
      Finset.sum_le_sum fun k _ => by
        rw [norm_neg, div_le_iff₀ (hc k)]
        refine (hκb k).trans (le_of_eq ?_)
        ring
    rw [← Finset.mul_sum] at h2
    calc C₀ ^ 2 / d.m * ∑ k, ‖-κ k‖ ^ 2 / d.mass k ≤ C₀ ^ 2 / d.m * (16 * d.m ^ 2 * SV) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg _) hm.le)
      _ = 16 * C₀ ^ 2 * d.m * SV := by field_simp
  -- the exterior part
  have hXX : ∑ j, X j ^ 2 ≤ 2 * (1 + C₀ ^ 2) / d.m * SV := by
    refine (loc_white_u d hm hc hdet hS α).trans (mul_le_mul_of_nonneg_left ?_ (by
      have := hm.le
      positivity))
    refine Finset.sum_le_sum fun x _ => ?_
    have eα : α x = d.mass x * ∑ z, d.P x z * (f x - f z) * (h x - h z) := by
      simp only [hα, hδ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [loc_P d hm hc]
      have := (hc x).ne'
      have := hm.ne'
      field_simp
    have hcs := loc_cs_p Finset.univ (d.P x) (fun z => f x - f z) (fun z => h x - h z) (hP0 x)
    have ef : ∑ z, d.P x z * (f x - f z) ^ 2 = Vf x :=
      Finset.sum_congr rfl fun z _ => by ring
    have eh : ∑ z, d.P x z * (h x - h z) ^ 2 = Vh x :=
      Finset.sum_congr rfl fun z _ => by ring
    rw [ef, eh] at hcs
    rw [eα, div_le_iff₀ (hc x), mul_pow]
    have := hc x
    calc d.mass x ^ 2 * (∑ z, d.P x z * (f x - f z) * (h x - h z)) ^ 2 ≤
          d.mass x ^ 2 * (Vf x * Vh x) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  have hstep : ∀ j, ‖((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j)) + (X j : ℂ)‖ ^ 2 ≤
      2 * d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 + 2 * X j ^ 2 := fun j => by
    have h1 := loc_sq_add (((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j))) (X j : ℂ)
    have h3 : ‖S j + star (S j)‖ ≤ 2 * ‖S j‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      linarith
    have hmi : 0 ≤ d.m⁻¹ / 2 := by
      have := inv_nonneg.2 hm.le
      positivity
    have h2 : ‖((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j))‖ ^ 2 ≤ d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmi, mul_pow]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have : (d.m⁻¹ / 2) ^ 2 * (2 * ‖S j‖) ^ 2 = d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    linarith
  simp only [hsplit]
  calc ∑ j, ‖((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j)) + (X j : ℂ)‖ ^ 2 ≤
        ∑ j, (2 * d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 + 2 * X j ^ 2) := Finset.sum_le_sum fun j _ => hstep j
    _ = 2 * d.m⁻¹ ^ 2 * (∑ j, ‖S j‖ ^ 2) + 2 * ∑ j, X j ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * d.m⁻¹ ^ 2 * (16 * C₀ ^ 2 * d.m * SV) + 2 * (2 * (1 + C₀ ^ 2) / d.m * SV) := by
        have := sq_nonneg d.m⁻¹
        nlinarith
    _ = (36 * C₀ ^ 2 + 4) / d.m * SV := by
        field_simp
        ring

/-! ### The row bounds (13.10) -/

/-- The noise coefficient of `𝓛` acting on a real test at a row:
`(d𝒩(j)f)_x = ∑_z 𝔪⁻¹(N_xz C̄_xz + C_xz N̄_xz)(f_x − f_z)` with `N = dC(j)` of (13.2). -/
private theorem loc_noiseLap {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (j x z : Site l) :
    noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p j =
      (((baseBranch H0 E γ Y ν p).m⁻¹ : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).Nxi j x z +
        ((((baseBranch H0 E γ Y ν p).u j x).im + ((baseBranch H0 E γ Y ν p).u j z).im) / 2 : ℝ) *
          (baseBranch H0 E γ Y ν p).C x z) * star ((baseBranch H0 E γ Y ν p).C x z) +
        (baseBranch H0 E γ Y ν p).C x z * star ((baseBranch H0 E γ Y ν p).Nxi j x z +
        ((((baseBranch H0 E γ Y ν p).u j x).im + ((baseBranch H0 E γ Y ν p).u j z).im) / 2 : ℝ) *
          (baseBranch H0 E γ Y ν p).C x z)) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _⟩ := hst
  rw [(loc_T0 hγ hY hν hp x z).2.1 j, (loc_resp hst j x z).2.2.2.2.1, loc_minv]

/-! ### Hilbert–Schmidt sums -/

/-- `‖PQ‖_HS ≤ ‖P‖‖Q‖_HS`. -/
private theorem loc_hs_left {P : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hP : OpNormLe P t)
    (Q : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(P * Q) x z‖ ^ 2 ≤ t ^ 2 * ∑ x, ∑ z, ‖Q x z‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x z => ‖Q x z‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have := hP (fun k => Q k z)
  simp only [mulVec, dotProduct] at this
  simpa only [Matrix.mul_apply] using this

/-- `‖QP‖_HS ≤ ‖Pᵀ‖‖Q‖_HS`. -/
private theorem loc_hs_right {P : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hP : OpNormLe Pᵀ t)
    (Q : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(Q * P) x z‖ ^ 2 ≤ t ^ 2 * ∑ x, ∑ z, ‖Q x z‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hP (fun k => Q x k)
  simp only [mulVec, dotProduct, transpose_apply] at this
  refine le_of_eq_of_le ?_ this
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply]
  simp only [mul_comm]

/-- Cauchy–Schwarz for sums over a finite type, in the form used for the forms. -/
private theorem loc_cs_fin {κ : Type*} [Fintype κ] (X Y : κ → ℂ) {s t Φ : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hΦ : 0 ≤ Φ) (hX : ∑ k, ‖X k‖ ^ 2 ≤ s ^ 2 * Φ)
    (hY : ∑ k, ‖Y k‖ ^ 2 ≤ t ^ 2 * Φ) : ‖∑ k, X k * Y k‖ ≤ s * t * Φ := by
  have h := loc_ccs Finset.univ X Y
  have h2 : ‖∑ k, X k * Y k‖ ^ 2 ≤ (s * t * Φ) ^ 2 := by
    refine h.trans ?_
    calc (∑ k, ‖X k‖ ^ 2) * ∑ k, ‖Y k‖ ^ 2 ≤ (s ^ 2 * Φ) * (t ^ 2 * Φ) :=
          mul_le_mul hX hY (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (s * t * Φ) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2

/-- Cauchy–Schwarz for double sums. -/
private theorem loc_cs2 (X Y : Site l → Site l → ℂ) {s t Φ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hΦ : 0 ≤ Φ) (hX : ∑ x, ∑ z, ‖X x z‖ ^ 2 ≤ s ^ 2 * Φ)
    (hY : ∑ x, ∑ z, ‖Y x z‖ ^ 2 ≤ t ^ 2 * Φ) :
    ‖∑ x, ∑ z, X x z * Y x z‖ ≤ s * t * Φ := by
  simp only [← Fintype.sum_prod_type'] at hX hY ⊢
  exact loc_cs_fin (fun q : Site l × Site l => X q.1 q.2) (fun q => Y q.1 q.2) hs ht hΦ hX hY

/-- Cauchy–Schwarz for triple sums. -/
private theorem loc_cs3 (X Y : Site l → Site l → Site l → ℂ) {s t Φ : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hΦ : 0 ≤ Φ) (hX : ∑ i, ∑ x, ∑ z, ‖X i x z‖ ^ 2 ≤ s ^ 2 * Φ)
    (hY : ∑ i, ∑ x, ∑ z, ‖Y i x z‖ ^ 2 ≤ t ^ 2 * Φ) :
    ‖∑ i, ∑ x, ∑ z, X i x z * Y i x z‖ ≤ s * t * Φ := by
  simp only [← Fintype.sum_prod_type'] at hX hY ⊢
  exact loc_cs_fin (fun q : Site l × Site l × Site l => X q.1 q.2.1 q.2.2)
    (fun q => Y q.1 q.2.1 q.2.2) hs ht hΦ hX hY

/-- A white noise `η` (`∑ᵢ|∑ₖ ρₖ ηᵢₖ|² ≤ K𝔪⁻¹∑ₖ|ρₖ|²/cₖ`) acts on Hilbert–Schmidt sums:
`∑ᵢ‖M[ηᵢ]C‖²_HS ≤ K‖M‖²_HS` and `∑ᵢ‖C[ηᵢ]M‖²_HS ≤ K‖M‖²_HS`. -/
private theorem loc_hs_white (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (η : Site l → Site l → ℂ) {K : ℝ}
    (hη : ∀ ρ : Site l → ℂ, ∑ i, ‖∑ k, ρ k * η i k‖ ^ 2 ≤ K / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k)
    (M : Matrix (Site l) (Site l) ℂ) :
    ∑ i, ∑ x, ∑ z, ‖∑ k, M x k * η i k * d.C k z‖ ^ 2 ≤ K * ∑ x, ∑ z, ‖M x z‖ ^ 2 ∧
      ∑ i, ∑ x, ∑ z, ‖∑ k, d.C x k * η i k * M k z‖ ^ 2 ≤ K * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
  have hcol : ∀ k, ∑ x, ‖d.C x k‖ ^ 2 = d.m * d.mass k := fun k => by
    rw [← hrow k]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym]
  constructor
  · rw [Finset.sum_comm]
    calc ∑ x, ∑ i, ∑ z, ‖∑ k, M x k * η i k * d.C k z‖ ^ 2 =
          ∑ x, ∑ z, ∑ i, ‖∑ k, (M x k * d.C k z) * η i k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by
            congr 2
            exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ x, ∑ z, K / d.m * ∑ k, ‖M x k * d.C k z‖ ^ 2 / d.mass k :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hη _
      _ = K * ∑ x, ∑ k, ‖M x k‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [norm_mul, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, hrow k]
          have := (hc k).ne'
          have := hm.ne'
          field_simp
  · rw [Finset.sum_comm]
    calc ∑ x, ∑ i, ∑ z, ‖∑ k, d.C x k * η i k * M k z‖ ^ 2 =
          ∑ x, ∑ z, ∑ i, ‖∑ k, (d.C x k * M k z) * η i k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by
            congr 2
            exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ x, ∑ z, K / d.m * ∑ k, ‖d.C x k * M k z‖ ^ 2 / d.mass k :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hη _
      _ = ∑ x, ∑ z, ∑ k, K / d.m * (‖d.C x k‖ ^ 2 * ‖M k z‖ ^ 2 / d.mass k) := by
          simp only [Finset.mul_sum, norm_mul, mul_pow]
      _ = ∑ k, ∑ z, ∑ x, K / d.m * (‖d.C x k‖ ^ 2 * ‖M k z‖ ^ 2 / d.mass k) := by
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = K * ∑ k, ∑ z, ‖M k z‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have e : ∑ x, K / d.m * (‖d.C x k‖ ^ 2 * ‖M k z‖ ^ 2 / d.mass k) =
              K / d.m * (‖M k z‖ ^ 2 / d.mass k) * ∑ x, ‖d.C x k‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [e, hcol k]
          have := (hc k).ne'
          have := hm.ne'
          field_simp

/-- `‖u + v‖²_HS ≤ 2‖u‖²_HS + 2‖v‖²_HS` for triple sums. -/
private theorem loc_hs_add (X Y : Site l → Site l → Site l → ℂ) :
    ∑ i, ∑ x, ∑ z, ‖X i x z + Y i x z‖ ^ 2 ≤
      2 * (∑ i, (∑ x, (∑ z, ‖X i x z‖ ^ 2))) + 2 * ∑ i, ∑ x, ∑ z, ‖Y i x z‖ ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
    loc_sq_add _ _

/-- `F_xz(C[η]C)_xz = (M[η]C)_xz + (C[η]M)_xz` for `M_xz = F_xzC_xz`, `F_xz = f_x − f_z`. -/
private theorem loc_Fsplit (d : RespData l) (f : Site l → ℝ) (η : Site l → ℂ) (x z : Site l) :
    ((f x - f z : ℝ) : ℂ) * (d.C * diagonal η * d.C) x z =
      (∑ k, ((f x - f k : ℝ) : ℂ) * d.C x k * η k * d.C k z) +
        ∑ k, d.C x k * η k * (((f k - f z : ℝ) : ℂ) * d.C k z) := by
  rw [loc_mdm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- `Z` is white: `∑ⱼ|∑ₖ ρₖ Z(j)ₖ|² = 𝔪⁻¹∑ₖ|ρₖ|²/cₖ`. -/
private theorem loc_Zwhite (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (ρ : Site l → ℂ) :
    ∑ j, ‖∑ k, ρ k * d.Zdir j k‖ ^ 2 ≤ 1 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := by
  refine le_of_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
    one_pow, Real.sq_sqrt (mul_pos hm (hc j)).le]
  have := (hc j).ne'
  have := hm.ne'
  field_simp

/-- The Hilbert–Schmidt sum of `F∘(C[η]C)` for a white noise `η` with constant `K`:
`∑ᵢ‖F∘(C[ηᵢ]C)‖²_HS ≤ 4K‖M‖²_HS`. -/
private theorem loc_hs_FN (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (f : Site l → ℝ) (η : Site l → Site l → ℂ) {K : ℝ}
    (hη : ∀ ρ : Site l → ℂ, ∑ i, ‖∑ k, ρ k * η i k‖ ^ 2 ≤ K / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k) :
    ∑ i, ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (η i) * d.C) x z‖ ^ 2 ≤
      4 * K * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  have h := loc_hs_white d hm hc hsym hrow η hη M
  simp only [loc_Fsplit]
  refine (loc_hs_add _ _).trans ?_
  have e1 : ∀ i x z, ∑ k, ((f x - f k : ℝ) : ℂ) * d.C x k * η i k * d.C k z =
      ∑ k, M x k * η i k * d.C k z := fun i x z => by simp [hM]
  have e2 : ∀ i x z, ∑ k, d.C x k * η i k * (((f k - f z : ℝ) : ℂ) * d.C k z) =
      ∑ k, d.C x k * η i k * M k z := fun i x z => by simp [hM]
  have e3 : ∑ x, ∑ z, ‖M x z‖ ^ 2 = ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
    simp [hM]
  simp only [e1, e2]
  rw [← e3]
  linarith [h.1, h.2]

/-- For a noise with `∑ᵢ|ηᵢₖ|² ≤ s` at every site: `∑ᵢ‖F∘(C[ηᵢ]C)‖²_HS ≤ 4s‖M‖²_HS`. -/
private theorem loc_hs_Fu (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (f : Site l → ℝ) (η : Site l → Site l → ℂ) {s : ℝ}
    (hη : ∀ k, ∑ i, ‖η i k‖ ^ 2 ≤ s) :
    ∑ i, ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (η i) * d.C) x z‖ ^ 2 ≤
      4 * s * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  have hCT : d.Cᵀ = d.C := by
    ext a b
    rw [transpose_apply, hsym]
  have hopT : OpNormLe d.Cᵀ 1 := by rw [hCT]; exact hop
  have hdiag : ∀ (i : Site l) (N : Matrix (Site l) (Site l) ℂ),
      ∑ x, ∑ z, ‖(N * diagonal (η i)) x z‖ ^ 2 = ∑ x, ∑ z, ‖N x z‖ ^ 2 * ‖η i z‖ ^ 2 :=
    fun i N => by simp only [mul_diagonal, norm_mul, mul_pow]
  have hdiag' : ∀ (i : Site l) (N : Matrix (Site l) (Site l) ℂ),
      ∑ x, ∑ z, ‖(diagonal (η i) * N) x z‖ ^ 2 = ∑ x, ∑ z, ‖η i x‖ ^ 2 * ‖N x z‖ ^ 2 :=
    fun i N => by simp only [diagonal_mul, norm_mul, mul_pow]
  have hΦ0 : ∀ x z, 0 ≤ ‖M x z‖ ^ 2 := fun _ _ => sq_nonneg _
  have h1 : ∑ i, ∑ x, ∑ z, ‖∑ k, M x k * η i k * d.C k z‖ ^ 2 ≤ s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
    calc _ = ∑ i, ∑ x, ∑ z, ‖(M * diagonal (η i) * d.C) x z‖ ^ 2 := by
          simp only [loc_mdm]
      _ ≤ ∑ i, 1 ^ 2 * ∑ x, ∑ z, ‖(M * diagonal (η i)) x z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => loc_hs_right hopT _
      _ = ∑ x, ∑ z, ‖M x z‖ ^ 2 * ∑ i, ‖η i z‖ ^ 2 := by
          simp only [one_pow, one_mul, hdiag, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
      _ ≤ ∑ x, ∑ z, ‖M x z‖ ^ 2 * s := Finset.sum_le_sum fun x _ => Finset.sum_le_sum
          fun z _ => mul_le_mul_of_nonneg_left (hη z) (hΦ0 x z)
      _ = s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h2 : ∑ i, ∑ x, ∑ z, ‖∑ k, d.C x k * η i k * M k z‖ ^ 2 ≤ s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
    calc _ = ∑ i, ∑ x, ∑ z, ‖(d.C * (diagonal (η i) * M)) x z‖ ^ 2 := by
          simp only [← Matrix.mul_assoc, loc_mdm]
      _ ≤ ∑ i, 1 ^ 2 * ∑ x, ∑ z, ‖(diagonal (η i) * M) x z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => loc_hs_left hop _
      _ = ∑ x, ∑ z, ‖M x z‖ ^ 2 * ∑ i, ‖η i x‖ ^ 2 := by
          simp only [one_pow, one_mul, hdiag', Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ x, ∑ z, ‖M x z‖ ^ 2 * s := Finset.sum_le_sum fun x _ => Finset.sum_le_sum
          fun z _ => mul_le_mul_of_nonneg_left (hη x) (hΦ0 x z)
      _ = s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  simp only [loc_Fsplit]
  refine (loc_hs_add _ _).trans ?_
  have e1 : ∀ i x z, ∑ k, ((f x - f k : ℝ) : ℂ) * d.C x k * η i k * d.C k z =
      ∑ k, M x k * η i k * d.C k z := fun i x z => by simp [hM]
  have e2 : ∀ i x z, ∑ k, d.C x k * η i k * (((f k - f z : ℝ) : ℂ) * d.C k z) =
      ∑ k, d.C x k * η i k * M k z := fun i x z => by simp [hM]
  have e3 : ∑ x, ∑ z, ‖M x z‖ ^ 2 = ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
    simp [hM]
  simp only [e1, e2]
  rw [← e3]
  linarith

/-! ### The remainder of (13.11) -/

omit [NeZero l] in
/-- `‖F·C‖² = F²|C|²` entrywise. -/
private theorem loc_Mnorm (f : Site l → ℝ) (c : ℂ) (x z : Site l) :
    ‖((f x - f z : ℝ) : ℂ) * c‖ ^ 2 = (f x - f z) ^ 2 * ‖c‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The `v`-part of the remainder: `|∑F²(Im v_x + Im v_z)|C|²| ≤ 2‖v‖_∞‖M‖²_HS`. -/
private theorem loc_R2 (d : RespData l) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
      ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ)‖ ≤
      2 * supNorm d.v * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hv : ∀ x, |(d.v x).im| ≤ supNorm d.v := fun x =>
    (Complex.abs_im_le_norm _).trans (le_ciSup (f := fun x => ‖d.v x‖)
      (Finite.bddAbove_range _) x)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [loc_Mnorm, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg ‖d.C x z‖)]
  have h1 : |(d.v x).im + (d.v z).im| ≤ 2 * supNorm d.v :=
    (abs_add_le _ _).trans (by linarith [hv x, hv z])
  have h2 : 0 ≤ (f x - f z) ^ 2 * ‖d.C x z‖ ^ 2 := by positivity
  nlinarith

/-- The cross part of the remainder: `|∑F²∑ᵢ w_{ix}w_{iz}|C|²| ≤ s‖M‖²_HS` when
`∑ᵢ|u(i)_x|² ≤ s`. -/
private theorem loc_R3 (d : RespData l) (f : Site l → ℝ) {s : ℝ}
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
      (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ)‖ ≤
      s * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hw : ∀ y, ∑ i, (d.u i y).im ^ 2 ≤ s := fun y =>
    (Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hu y)
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hw 0)
  have hww : ∀ x z, |∑ i, (d.u i x).im * (d.u i z).im| ≤ s := fun x z => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (d.u i x).im)
      (fun i => (d.u i z).im)
    have h2 : (∑ i, (d.u i x).im * (d.u i z).im) ^ 2 ≤ s ^ 2 := by
      refine h.trans ?_
      have := hw x
      have := hw z
      have h0 : 0 ≤ ∑ i, (d.u i z).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    exact (sq_le_sq₀ (abs_nonneg _) hs).1 (by rw [sq_abs]; exact h2)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [loc_Mnorm, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg ‖d.C x z‖)]
  have h2 : 0 ≤ (f x - f z) ^ 2 * ‖d.C x z‖ ^ 2 := by positivity
  have := hww x z
  nlinarith

/-- `Im u` against a Hilbert–Schmidt sum: `∑ᵢ‖(w_{ix} + w_{iz})M_xz‖² ≤ 4s‖M‖²_HS`. -/
private theorem loc_hs_w (d : RespData l) {s : ℝ}
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (M : Site l → Site l → ℂ) :
    ∑ i, ∑ x, ∑ z, ‖((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) * M x z‖ ^ 2 ≤
      4 * s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
  have hw : ∀ y, ∑ i, (d.u i y).im ^ 2 ≤ s := fun y =>
    (Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hu y)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ∑ i, ((d.u i x).im + (d.u i z).im) ^ 2 ≤
        ∑ i, (2 * (d.u i x).im ^ 2 + 2 * (d.u i z).im ^ 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg ((d.u i x).im - (d.u i z).im)]
    _ = 2 * (∑ i, (d.u i x).im ^ 2) + 2 * ∑ i, (d.u i z).im ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * s := by linarith [hw x, hw z]

/-- Reordering a triple sum. -/
private theorem loc_sum3 {β : Type*} [AddCommMonoid β] (g : Site l → Site l → Site l → β) :
    ∑ x, ∑ z, ∑ i, g i x z = ∑ i, ∑ x, ∑ z, g i x z := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]

/-- The `Im u × N` part of the remainder:
`|∑F²∑ᵢ(w_{ix} + w_{iz})(N(i)C̄ + CN̄(i))| ≤ 8C₀√s‖M‖²_HS`. -/
private theorem loc_R4 (d : RespData l) {C₀ s : ℝ} (hC₀ : 0 ≤ C₀) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
      (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))‖ ≤
      8 * C₀ * Real.sqrt s * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set W : Site l → Site l → Site l → ℂ := fun i x z => ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ)
    with hW
  set Mm : Site l → Site l → ℂ := fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hMm
  set G : Site l → Site l → Site l → ℂ := fun i x z => ((f x - f z : ℝ) : ℂ) * d.Nxi i x z
    with hG
  have e : ∀ x z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
      (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z)) =
      ∑ i, (W i x z * star (Mm x z) * G i x z + W i x z * Mm x z * star (G i x z)) :=
    fun x z => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hW, hMm, hG, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
  simp only [e, Finset.sum_add_distrib]
  rw [loc_sum3 (fun i x z => W i x z * star (Mm x z) * G i x z),
    loc_sum3 (fun i x z => W i x z * Mm x z * star (G i x z))]
  have hX1 : ∑ i, ∑ x, ∑ z, ‖W i x z * star (Mm x z)‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    have h := loc_hs_w d hu (fun x z => star (Mm x z))
    simp only [norm_star] at h
    rw [mul_pow, Real.sq_sqrt hs]
    simpa only [hMm] using h.trans_eq (by ring)
  have hX2 : ∑ i, ∑ x, ∑ z, ‖W i x z * Mm x z‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    have h := loc_hs_w d hu Mm
    rw [mul_pow, Real.sq_sqrt hs]
    simpa only [hMm] using h.trans_eq (by ring)
  have hY : ∑ i, ∑ x, ∑ z, ‖G i x z‖ ^ 2 ≤ (2 * C₀) ^ 2 * Φ := by
    have h := loc_hs_FN d hm hc hsym hrow f d.ξ (K := C₀ ^ 2) (fun ρ => loc_white d hm hc hS ρ)
    have e2 : ∀ i x z, ‖G i x z‖ = ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (d.ξ i) * d.C) x z‖ :=
      fun i x z => by simp only [hG, RespData.Nxi, Matrix.neg_apply, mul_neg, norm_neg]
    simp only [e2]
    exact h.trans_eq (by ring)
  have hY' : ∑ i, ∑ x, ∑ z, ‖star (G i x z)‖ ^ 2 ≤ (2 * C₀) ^ 2 * Φ := by
    simpa only [norm_star] using hY
  have h1 := loc_cs3 _ _ (by positivity) (by positivity) hΦ0 hX1 hY
  have h2 := loc_cs3 _ _ (by positivity) (by positivity) hΦ0 hX2 hY'
  refine (norm_add_le _ _).trans ?_
  have := Real.sqrt_nonneg s
  linarith

/-- The `N(j)` part of the remainder: `|∑F²∑ⱼ(|N(j)|² − |N⁰(j)|²)| ≤ (8√s + 4s)‖M‖²_HS`. -/
private theorem loc_R5 (d : RespData l) {s : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
      d.N0 j x z * star (d.N0 j x z))‖ ≤
      (8 * Real.sqrt s + 4 * s) * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set G0 : Site l → Site l → Site l → ℂ := fun j x z => ((f x - f z : ℝ) : ℂ) * d.N0 j x z
    with hG0
  set G1 : Site l → Site l → Site l → ℂ := fun j x z =>
    ((f x - f z : ℝ) : ℂ) * (d.C * diagonal (d.u j) * d.C) x z with hG1
  have hN : ∀ j x z, d.Nxi j x z = d.N0 j x z + (d.C * diagonal (d.u j) * d.C) x z :=
    fun j x z => by
      simp only [RespData.Nxi, RespData.N0, Matrix.neg_apply, loc_mdm]
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [loc_u_eq d hdet]
      ring
  have e : ∀ x z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
      d.N0 j x z * star (d.N0 j x z)) = ∑ j, (G0 j x z * star (G1 j x z) +
        G1 j x z * star (G0 j x z) + G1 j x z * star (G1 j x z)) := fun x z => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hG0, hG1, hN, star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [e, Finset.sum_add_distrib]
  rw [loc_sum3 (fun j x z => G0 j x z * star (G1 j x z)),
    loc_sum3 (fun j x z => G1 j x z * star (G0 j x z)),
    loc_sum3 (fun j x z => G1 j x z * star (G1 j x z))]
  have hX0 : ∑ j, ∑ x, ∑ z, ‖G0 j x z‖ ^ 2 ≤ 2 ^ 2 * Φ := by
    have h := loc_hs_FN d hm hc hsym hrow f d.Zdir (K := 1) (fun ρ => loc_Zwhite d hm hc ρ)
    have e2 : ∀ j x z, ‖G0 j x z‖ =
        ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (d.Zdir j) * d.C) x z‖ :=
      fun j x z => by simp only [hG0, RespData.N0, Matrix.neg_apply, mul_neg, norm_neg]
    simp only [e2]
    exact h.trans_eq (by ring)
  have hX1 : ∑ j, ∑ x, ∑ z, ‖G1 j x z‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    have h := loc_hs_Fu d hsym hop f d.u hu
    rw [mul_pow, Real.sq_sqrt hs]
    exact h.trans_eq (by ring)
  have hX0' : ∑ j, ∑ x, ∑ z, ‖star (G0 j x z)‖ ^ 2 ≤ 2 ^ 2 * Φ := by
    simpa only [norm_star] using hX0
  have hX1' : ∑ j, ∑ x, ∑ z, ‖star (G1 j x z)‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    simpa only [norm_star] using hX1
  have h1 := loc_cs3 _ _ (by norm_num) (by positivity) hΦ0 hX0 hX1'
  have h2 := loc_cs3 _ _ (by positivity) (by norm_num) hΦ0 hX1 hX0'
  have h3 : ‖∑ j, ∑ x, ∑ z, G1 j x z * star (G1 j x z)‖ ≤ 4 * s * Φ := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (hX1.trans_eq (by rw [mul_pow, Real.sq_sqrt hs]; ring))
    refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)))
    rw [norm_mul, norm_star, sq]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_add_le (∑ j, ∑ x, ∑ z, G0 j x z * star (G1 j x z))
    (∑ j, ∑ x, ∑ z, G1 j x z * star (G0 j x z))
  have := Real.sqrt_nonneg s
  nlinarith

/-- The trace form of a sandwiched Hilbert–Schmidt pairing:
`∑_{x,z}(CXC)_xz M̄_xz = ∑_{k,l} X_kl (CMᴴC)_lk`. -/
private theorem loc_trace (C X M : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, (C * X * C) x z * star (M x z) = ∑ k, ∑ l, X k l * (C * Mᴴ * C) l k := by
  have e1 : ∑ x, ∑ z, (C * X * C) x z * star (M x z) = (C * X * C * Mᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := C * X * C), conjTranspose_apply]
  have e2 : ∑ k, ∑ l, X k l * (C * Mᴴ * C) l k = (X * (C * Mᴴ * C)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := X)]
  rw [e1, e2]
  calc (C * X * C * Mᴴ).trace = (Mᴴ * (C * X * C)).trace := Matrix.trace_mul_comm _ _
    _ = (C * (Mᴴ * C * X)).trace := by
        rw [show Mᴴ * (C * X * C) = Mᴴ * C * X * C by simp only [Matrix.mul_assoc]]
        exact Matrix.trace_mul_comm _ _
    _ = (X * (C * Mᴴ * C)).trace := by
        rw [show C * (Mᴴ * C * X) = C * Mᴴ * C * X by simp only [Matrix.mul_assoc]]
        exact Matrix.trace_mul_comm _ _

/-- The `B` part of the drift pairing:
`|∑_{x,z}(C(F∘B)C)_xz M̄_xz| ≤ (s + 2√s)‖M‖²_HS`. -/
private theorem loc_T (d : RespData l) {s : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (d.C * (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) * d.C) x z *
      star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ≤
      (s + 2 * Real.sqrt s) * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  set Φ := ∑ x, ∑ z, ‖M x z‖ ^ 2 with hΦ
  have hΦe : ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 = Φ := by simp [hΦ, hM]
  rw [hΦe]
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCT : d.Cᵀ = d.C := by
    ext a b
    rw [transpose_apply, hsym]
  have hopT : OpNormLe d.Cᵀ 1 := by rw [hCT]; exact hop
  have hcol : ∀ k, ∑ x, ‖d.C x k‖ ^ 2 = d.m * d.mass k := fun k => by
    rw [← hrow k]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym]
  set V := d.C * Mᴴ * d.C with hV
  have hMH : ∑ x, ∑ z, ‖Mᴴ x z‖ ^ 2 = Φ := by
    simp only [conjTranspose_apply, norm_star]
    exact Finset.sum_comm
  have hCM : ∑ x, ∑ z, ‖(d.C * Mᴴ) x z‖ ^ 2 ≤ Φ := by
    have := loc_hs_left hop Mᴴ
    rw [hMH, one_pow, one_mul] at this
    exact this
  have hMC : ∑ x, ∑ z, ‖(Mᴴ * d.C) x z‖ ^ 2 ≤ Φ := by
    have := loc_hs_right hopT Mᴴ
    rw [hMH, one_pow, one_mul] at this
    exact this
  have hVV : ∑ x, ∑ z, ‖V x z‖ ^ 2 ≤ Φ := by
    have := loc_hs_right hopT (d.C * Mᴴ)
    rw [one_pow, one_mul] at this
    exact this.trans hCM
  have eT : ∑ x, ∑ z, (d.C * (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) * d.C) x z *
      star (((f x - f z : ℝ) : ℂ) * d.C x z) =
      ∑ k, ∑ l, (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) k l * V l k :=
    loc_trace d.C _ M
  rw [eT]
  -- the entries of `F∘B`
  have hB : ∀ k l, ((f k - f l : ℝ) : ℂ) * d.B k l =
      (∑ j, d.u j k * d.u j l) * M k l - (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ)) *
        M k l - (d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ)) * M k l := fun k l => by
    simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Finset.sum_sub_distrib, hM, of_apply, RespData.Zdir]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e : ∑ x, d.u x k * d.C k l * d.u x l = (∑ j, d.u j k * d.u j l) * d.C k l := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    ring
  simp only [of_apply, hB, sub_mul, Finset.sum_sub_distrib]
  -- the three pairings
  have h1 : ‖∑ k, ∑ l, (∑ j, d.u j k * d.u j l) * M k l * V l k‖ ≤ s * 1 * Φ := by
    refine loc_cs2 (fun k l => (∑ j, d.u j k * d.u j l) * M k l) (fun k l => V l k) hs
      zero_le_one hΦ0 ?_ ?_
    · rw [hΦ, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h := loc_ccs Finset.univ (fun j => d.u j k) (fun j => d.u j l)
      have := hu k
      have := hu l
      have h0 : 0 ≤ ∑ j, ‖d.u j l‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · rw [one_pow, one_mul, Finset.sum_comm]
      exact hVV
  have h2 : ‖∑ k, ∑ l, M k l * (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k)‖ ≤
      1 * Real.sqrt s * Φ := by
    refine loc_cs2 M _ zero_le_one (Real.sqrt_nonneg _) hΦ0 (by rw [one_pow, one_mul]) ?_
    rw [Real.sq_sqrt hs]
    have hV : ∀ k l, ‖V l k‖ ^ 2 ≤ (∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * (d.m * d.mass k) :=
      fun k l => by
        have := loc_ccs Finset.univ (fun x => (d.C * Mᴴ) l x) (fun x => d.C x k)
        rw [hV, Matrix.mul_apply (M := d.C * Mᴴ)]
        rw [hcol k] at this
        exact this
    calc ∑ k, ∑ l, ‖d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k‖ ^ 2 ≤
          ∑ k, ∑ l, ‖d.u k l‖ ^ 2 * ∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
            rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), div_pow, one_pow,
              Real.sq_sqrt (mul_pos hm (hc k)).le]
            have h0 := mul_pos hm (hc k)
            calc ‖d.u k l‖ ^ 2 * (1 / (d.m * d.mass k)) * ‖V l k‖ ^ 2 ≤
                  ‖d.u k l‖ ^ 2 * (1 / (d.m * d.mass k)) *
                    ((∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * (d.m * d.mass k)) :=
                  mul_le_mul_of_nonneg_left (hV k l) (by positivity)
              _ = _ := by
                have := (hc k).ne'
                have := hm.ne'
                field_simp
      _ = ∑ l, (∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * ∑ k, ‖d.u k l‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ l, (∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * s := Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hu l) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ s * Φ := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hCM hs
  have h3 : ‖∑ k, ∑ l, M k l * (d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * V l k)‖ ≤
      1 * Real.sqrt s * Φ := by
    refine loc_cs2 M _ zero_le_one (Real.sqrt_nonneg _) hΦ0 (by rw [one_pow, one_mul]) ?_
    rw [Real.sq_sqrt hs]
    have hV : ∀ k l, ‖V l k‖ ^ 2 ≤ (d.m * d.mass l) * ∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2 :=
      fun k l => by
        have := loc_ccs Finset.univ (fun z => d.C l z) (fun z => (Mᴴ * d.C) z k)
        rw [hV, Matrix.mul_assoc, Matrix.mul_apply (M := d.C)]
        rw [hrow l] at this
        exact this
    calc ∑ k, ∑ l, ‖d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * V l k‖ ^ 2 ≤
          ∑ k, ∑ l, ‖d.u l k‖ ^ 2 * ∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
            rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), div_pow, one_pow,
              Real.sq_sqrt (mul_pos hm (hc l)).le]
            have h0 := mul_pos hm (hc l)
            calc ‖d.u l k‖ ^ 2 * (1 / (d.m * d.mass l)) * ‖V l k‖ ^ 2 ≤
                  ‖d.u l k‖ ^ 2 * (1 / (d.m * d.mass l)) *
                    ((d.m * d.mass l) * ∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hV k l) (by positivity)
              _ = _ := by
                have := (hc l).ne'
                have := hm.ne'
                field_simp
      _ = ∑ k, (∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2) * ∑ l, ‖d.u l k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ k, (∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2) * s := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hu k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ s * Φ := by
          rw [← Finset.sum_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq Finset.sum_comm) hMC) hs
  have e2 : ∀ k l, d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * M k l * V l k =
      M k l * (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k) :=
    fun k l => by ring
  have e3 : ∀ k l, d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * M k l * V l k =
      M k l * (d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * V l k) :=
    fun k l => by ring
  simp only [e2, e3]
  refine (norm_sub_le _ _).trans ?_
  have h4 := norm_sub_le (∑ k, ∑ l, (∑ j, d.u j k * d.u j l) * M k l * V l k)
    (∑ k, ∑ l, M k l * (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k))
  linarith

/-- The `𝒱` part of the remainder:
`|∑F²((C𝒱C)C̄ + C(C𝒱C)‾)| ≤ 2(2t + s + 2√s)‖M‖²_HS` for `‖𝒱‖ ≤ t`. -/
private theorem loc_R1 (d : RespData l) {s t : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (ht : 0 ≤ t) (hVc : OpNormLe d.Vc t) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
      d.C x z * star ((d.C * d.Vc * d.C) x z))‖ ≤
      2 * (2 * t + s + 2 * Real.sqrt s) * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hΦM : ∑ x, ∑ z, ‖M x z‖ ^ 2 = Φ := by simp [hΦ, hM]
  set X : Matrix (Site l) (Site l) ℂ := of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l with hX
  set Q := ∑ x, ∑ z, (((f x - f z : ℝ) : ℂ) * (d.C * d.Vc * d.C) x z) *
    star (((f x - f z : ℝ) : ℂ) * d.C x z) with hQ
  have hR : ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
      d.C x z * star ((d.C * d.Vc * d.C) x z)) = Q + star Q := by
    simp only [hQ, star_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  have hsplit : ∀ x z, ((f x - f z : ℝ) : ℂ) * (d.C * d.Vc * d.C) x z =
      (M * d.Vc * d.C) x z + (d.C * d.Vc * M) x z + (d.C * X * d.C) x z := fun x z => by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, hM, hX,
      of_apply]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [RespData.Vc, Matrix.add_apply, diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, sub_self, Complex.ofReal_zero, zero_mul]
      push_cast
      ring
    · simp only [hkl, ite_false, zero_add]
      push_cast
      ring
  have hQs : Q = (∑ x, (∑ z, (M * d.Vc * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))) +
      (∑ x, (∑ z, (d.C * d.Vc * M) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))) +
      ∑ x, ∑ z, (d.C * X * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z) := by
    simp only [hQ, hsplit, add_mul, Finset.sum_add_distrib]
  have hstar : ∑ x, ∑ z, ‖star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ^ 2 ≤ 1 ^ 2 * Φ := by
    simp only [norm_star, one_pow, one_mul, hΦ, le_refl]
  have h1 : ‖∑ x, ∑ z, (M * d.Vc * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ≤
      t * 1 * Φ := by
    refine loc_cs2 _ _ ht zero_le_one hΦ0 ?_ hstar
    have hP := loc_op_T (loc_op_mul hVc hop)
    rw [mul_one] at hP
    have := loc_hs_right hP M
    rw [hΦM, ← Matrix.mul_assoc] at this
    exact this
  have h2 : ‖∑ x, ∑ z, (d.C * d.Vc * M) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ≤
      t * 1 * Φ := by
    refine loc_cs2 _ _ ht zero_le_one hΦ0 ?_ hstar
    have hP := loc_op_mul hop hVc
    rw [one_mul] at hP
    have := loc_hs_left hP M
    rw [hΦM] at this
    exact this
  have h3 := loc_T d hm hc hsym hop hrow hu f
  rw [hR]
  have hQb : ‖Q‖ ≤ (2 * t + s + 2 * Real.sqrt s) * Φ := by
    rw [hQs]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_add_le (∑ x, ∑ z, (M * d.Vc * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))
      (∑ x, ∑ z, (d.C * d.Vc * M) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))
    have e3 : ∑ x, ∑ z, (d.C * X * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z) =
        ∑ x, ∑ z, (d.C * (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) * d.C) x z *
          star (((f x - f z : ℝ) : ℂ) * d.C x z) := rfl
    rw [e3]
    nlinarith
  calc ‖Q + star Q‖ ≤ ‖Q‖ + ‖star Q‖ := norm_add_le _ _
    _ = 2 * ‖Q‖ := by rw [norm_star]; ring
    _ ≤ _ := by linarith

/-! ### The cancellation in (13.11) -/

/-- The exact cancellation of (13.11): with `a` symmetric and row sums `K`,
`∑_{x,z}(f_x − f_z)²(−2a_xz + ∑ⱼa_xja_jz/Kⱼ) + 2∑ⱼ(∑_z a_jz(fⱼ − f_z))²/Kⱼ = 0`. -/
private theorem loc_cancel (a : Site l → Site l → ℝ) (K : Site l → ℝ) (hK : ∀ x, 0 < K x)
    (hsym : ∀ x z, a z x = a x z) (hrow : ∀ x, ∑ z, a x z = K x) (f : Site l → ℝ) :
    (∑ x, (∑ z, (f x - f z) ^ 2 * (-2 * a x z + ∑ j, a x j * a j z / K j))) +
      2 * ∑ j, (∑ z, a j z * (f j - f z)) ^ 2 / K j = 0 := by
  set S1 : Site l → ℝ := fun j => ∑ z, a j z * f z with hS1
  set S2 : Site l → ℝ := fun j => ∑ z, a j z * f z ^ 2 with hS2
  have hcol : ∀ z, ∑ x, a x z = K z := fun z => by
    rw [← hrow z]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym]
  have i1 : ∀ j, ∑ z, a j z * (f j - f z) = K j * f j - S1 j := fun j => by
    simp only [hS1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow j]
  have i2 : ∑ x, ∑ z, (f x - f z) ^ 2 * a x z = 2 * (∑ x, K x * f x ^ 2) - 2 * ∑ x, f x * S1 x := by
    have e : ∀ x z, (f x - f z) ^ 2 * a x z =
        a x z * f x ^ 2 - 2 * (f x * (a x z * f z)) + a x z * f z ^ 2 := fun x z => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hrow, hS1]
    rw [Finset.sum_comm (f := fun x z => a x z * f z ^ 2)]
    simp only [← Finset.sum_mul, hcol]
    ring
  have i3 : ∀ j, ∑ x, ∑ z, (f x - f z) ^ 2 * (a j x * a j z) = 2 * K j * S2 j - 2 * S1 j ^ 2 :=
    fun j => by
      have e : ∀ x z, (f x - f z) ^ 2 * (a j x * a j z) = (a j x * f x ^ 2) * a j z -
          2 * ((a j x * f x) * (a j z * f z)) + a j x * (a j z * f z ^ 2) := fun x z => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hrow, hS1, hS2]
      ring
  have i4 : ∑ j, S2 j = ∑ x, K x * f x ^ 2 := by
    simp only [hS2]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol]
  have i5 : ∑ x, ∑ z, (f x - f z) ^ 2 * ∑ j, a x j * a j z / K j =
      ∑ j, (2 * K j * S2 j - 2 * S1 j ^ 2) / K j := by
    simp only [Finset.mul_sum]
    rw [loc_sum3 (fun j x z => (f x - f z) ^ 2 * (a x j * a j z / K j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← i3 j, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by rw [hsym j x]; ring
  have e : ∑ x, ∑ z, (f x - f z) ^ 2 * (-2 * a x z + ∑ j, a x j * a j z / K j) =
      -2 * (∑ x, (∑ z, (f x - f z) ^ 2 * a x z)) +
        ∑ x, ∑ z, (f x - f z) ^ 2 * ∑ j, a x j * a j z / K j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, i2, i5]
  simp only [i1]
  have e2 : ∀ j, (2 * K j * S2 j - 2 * S1 j ^ 2) / K j + 2 * ((K j * f j - S1 j) ^ 2 / K j) =
      2 * S2 j + 2 * (K j * f j ^ 2) - 4 * (f j * S1 j) := fun j => by
    have := (hK j).ne'
    field_simp
    ring
  have e3 : (∑ j, (2 * K j * S2 j - 2 * S1 j ^ 2) / K j) + 2 * ∑ j, (K j * f j - S1 j) ^ 2 / K j =
      2 * (∑ j, S2 j) + 2 * (∑ j, K j * f j ^ 2) - 4 * ∑ j, f j * S1 j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => e2 j,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
  linarith [e3, i4]

omit [NeZero l] in
/-- The drift of `|C_xz|²` in terms of the drift and noise of `C_xz` of (13.2): the entrywise
identity behind (13.11). -/
private theorem loc_alg {ι : Type*} [Fintype ι] (c A : ℂ) (vx vz : ℝ) (w w' : ι → ℝ)
    (N N0 : ι → ℂ) :
    (-c + A + (((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * c +
        (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) / 2) * star c +
      c * star (-c + A + (((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * c +
        (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) / 2) +
      ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) *
        star (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) =
    ((-2 * ‖c‖ ^ 2 + ∑ j, ‖N0 j‖ ^ 2 : ℝ) : ℂ) + (A * star c + c * star A) +
      (((vx + vz) * ‖c‖ ^ 2 : ℝ) : ℂ) + (((∑ i, w i * w' i) * ‖c‖ ^ 2 : ℝ) : ℂ) +
      (∑ i, ((w i + w' i : ℝ) : ℂ) * (N i * star c + c * star (N i))) +
      ∑ j, (N j * star (N j) - N0 j * star (N0 j)) := by
  have hcc : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * star c := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    ring
  have hN0 : ((∑ j, ‖N0 j‖ ^ 2 : ℝ) : ℂ) = ∑ j, N0 j * star (N0 j) := by
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.mul_conj']
  have F1 : ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) *
      star (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) =
      (∑ j, N j * star (N j)) + (1 / 2) * ((∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) * star c +
        c * ∑ i, (((w i + w' i : ℝ)) : ℂ) * star (N i)) +
        (1 / 4) * (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) * (c * star c) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have F2 : (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) =
      4 * ((∑ i, w i * w' i : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have F3 : star (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) =
      ∑ i, (((w i + w' i : ℝ)) : ℂ) * star (N i) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [star_mul', show star (((w i + w' i : ℝ)) : ℂ) = (((w i + w' i : ℝ)) : ℂ) by
        rw [Complex.star_def, Complex.conj_ofReal]]
  have F4 : ∑ i, ((w i + w' i : ℝ) : ℂ) * (N i * star c + c * star (N i)) =
      (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) * star c +
        c * ∑ i, (((w i + w' i : ℝ)) : ℂ) * star (N i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have F5 : ∑ j, (N j * star (N j) - N0 j * star (N0 j)) =
      (∑ j, N j * star (N j)) - ∑ j, N0 j * star (N0 j) := Finset.sum_sub_distrib _ _
  have hst : star ((((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ)) =
      (((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [F1, F4, F5]
  simp only [star_add, star_neg, star_mul', star_div₀, F3, hst]
  rw [show star (2 : ℂ) = 2 from by simp]
  have F2' := F2
  rw [show (((-2 * ‖c‖ ^ 2 + ∑ j, ‖N0 j‖ ^ 2 : ℝ)) : ℂ) =
    -2 * ((‖c‖ ^ 2 : ℝ) : ℂ) + ((∑ j, ‖N0 j‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, hN0,
    show ((((vx + vz) * ‖c‖ ^ 2 : ℝ)) : ℂ) = ((vx + vz : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    show ((((∑ i, w i * w' i) * ‖c‖ ^ 2 : ℝ)) : ℂ) =
      ((∑ i, w i * w' i : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, hcc]
  rw [show ((((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ)) : ℂ) =
    ((vx + vz : ℝ) : ℂ) / 2 - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) / 8 by push_cast; ring]
  linear_combination (1 / 4 : ℂ) * (c * star c) * F2'

/-- `|N⁰(j)_xz|² = |C_xj|²|C_jz|²/(𝔪cⱼ)`. -/
theorem loc_N0norm (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (j x z : Site l) :
    ‖d.N0 j x z‖ ^ 2 = ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j) := by
  simp only [RespData.N0, Matrix.neg_apply, loc_mdm, RespData.Zdir, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, norm_neg, norm_mul, mul_pow,
    Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity), div_pow, one_pow,
    Real.sq_sqrt (mul_pos hm (hc j)).le]
  ring

/-- The drift of `T⁰_xz` at a state of `BranchState'`, split as in (13.11):
`𝔪 dT⁰_xz = −2|C_xz|² + ∑ⱼ|N⁰(j)_xz|² + (remainder)`. -/
private theorem loc_genT {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    gen γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p =
      (((baseBranch H0 E γ Y ν p).m⁻¹ : ℝ) : ℂ) *
        (((-2 * ‖(baseBranch H0 E γ Y ν p).C x z‖ ^ 2 +
            ∑ j, ‖(baseBranch H0 E γ Y ν p).N0 j x z‖ ^ 2 : ℝ) : ℂ) +
          (((baseBranch H0 E γ Y ν p).C * (baseBranch H0 E γ Y ν p).Vc *
              (baseBranch H0 E γ Y ν p).C) x z *
              star ((baseBranch H0 E γ Y ν p).C x z) + (baseBranch H0 E γ Y ν p).C x z *
              star (((baseBranch H0 E γ Y ν p).C * (baseBranch H0 E γ Y ν p).Vc *
                (baseBranch H0 E γ Y ν p).C) x z)) +
          (((((baseBranch H0 E γ Y ν p).v x).im + ((baseBranch H0 E γ Y ν p).v z).im) *
            ‖(baseBranch H0 E γ Y ν p).C x z‖ ^ 2 : ℝ) : ℂ) +
          (((∑ i, ((baseBranch H0 E γ Y ν p).u i x).im * ((baseBranch H0 E γ Y ν p).u i z).im) *
            ‖(baseBranch H0 E γ Y ν p).C x z‖ ^ 2 : ℝ) : ℂ) +
          (∑ i, (((((baseBranch H0 E γ Y ν p).u i x).im +
            ((baseBranch H0 E γ Y ν p).u i z).im) : ℝ) : ℂ) *
            ((baseBranch H0 E γ Y ν p).Nxi i x z * star ((baseBranch H0 E γ Y ν p).C x z) +
              (baseBranch H0 E γ Y ν p).C x z * star ((baseBranch H0 E γ Y ν p).Nxi i x z))) +
          ∑ j, ((baseBranch H0 E γ Y ν p).Nxi j x z * star ((baseBranch H0 E γ Y ν p).Nxi j x z) -
            (baseBranch H0 E γ Y ν p).N0 j x z * star ((baseBranch H0 E γ Y ν p).N0 j x z))) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _⟩ := hst
  have hn : ∀ j, noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').C x z) p j = _ :=
    fun j => (loc_resp hst j x z).2.2.2.2.1
  rw [(loc_T0 hγ hY hν hp x z).2.2, loc_minv, (loc_resp hst x x z).2.2.2.2.2]
  simp only [hn]
  set d := baseBranch H0 E γ Y ν p
  have h := loc_alg (d.C x z) ((d.C * d.Vc * d.C) x z) (d.v x).im (d.v z).im
    (fun i => (d.u i x).im) (fun i => (d.u i z).im) (fun i => d.Nxi i x z) (fun j => d.N0 j x z)
  beta_reduce at h
  rw [h]

/-- The forms equation (13.11) for a matrix `𝓜` of Laplacian shape whose entries `G` have the
split of (13.11): `|f*(𝓜 + 𝓛Γ⁻¹𝓛)f| ≤ K(‖v‖_∞ + √ε + ε) f*𝓛f`. -/
private theorem loc_forms_core (d : RespData l) {C₀ CW : ℝ} (hC₀ : 0 ≤ C₀) (hCW : 0 < CW)
    (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hdet : IsUnit (1 - d.Qd).det) (hS : L2cLe d.mass d.S C₀)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ CW * (d.J 0 / d.m))
    (hB : OpNormLe d.B (CW * Real.sqrt (d.J 0 / d.m))) (hε : 0 ≤ d.J 0 / d.m)
    (G : Site l → Site l → ℂ) (hGs : ∀ x z, G z x = G x z)
    (hG : ∀ x z, G x z = ((d.m⁻¹ : ℝ) : ℂ) *
      (((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2 : ℝ) : ℂ) +
        ((d.C * d.Vc * d.C) x z * star (d.C x z) + d.C x z * star ((d.C * d.Vc * d.C) x z)) +
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
        (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
          (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))) +
        ∑ j, (d.Nxi j x z * star (d.Nxi j x z) - d.N0 j x z * star (d.N0 j x z))))
    (Mg Lc : Matrix (Site l) (Site l) ℂ)
    (hMg : ∀ x b, Mg x b = (if x = b then ∑ z, G x z else 0) - G x b)
    (hLc : ∀ x b, Lc x b = ((d.Lap x b : ℝ) : ℂ)) (f : Site l → ℝ) :
    ‖(fun i => (f i : ℂ)) ⬝ᵥ ((Mg + Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Lc) *ᵥ
        fun i => (f i : ℂ))‖ ≤
      (10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) *
        (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  set Ex : Site l → Site l → ℂ := fun x z => ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)) +
      ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))) +
      ∑ j, (d.Nxi j x z * star (d.Nxi j x z) - d.N0 j x z * star (d.N0 j x z)) with hEx'
  have hEx : ∀ x z, Ex x z = ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)) +
      ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))) +
      ∑ j, (d.Nxi j x z * star (d.Nxi j x z) - d.N0 j x z * star (d.N0 j x z)) :=
    fun x z => rfl
  have hG' : ∀ x z, G x z = ((d.m⁻¹ : ℝ) : ℂ) *
      (((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2 : ℝ) : ℂ) + Ex x z) := fun x z => by
    rw [hG, hEx]
    ring
  set ε := d.J 0 / d.m with hεd
  set s := CW * ε with hsd
  have hs : 0 ≤ s := mul_nonneg hCW.le hε
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT0 : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
    simp only [RespData.T0, ← Finset.sum_div, hrow x]
    have := hm.ne'
    field_simp
  have hT0s : ∀ x z, d.T0 z x = d.T0 x z := fun x z => by simp only [RespData.T0, hsym]
  have hLr : ∀ x b, d.Lap x b = (if x = b then ∑ z, d.T0 x z else 0) - d.T0 x b := fun x b => by
    simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, hT0]
  have hLc' : ∀ x b, Lc x b =
      (if x = b then ∑ z, ((d.T0 x z : ℝ) : ℂ) else 0) - ((d.T0 x b : ℝ) : ℂ) := fun x b => by
    rw [hLc, hLr]
    split_ifs <;> push_cast <;> ring
  -- the three forms
  have h1 : (fun i => (f i : ℂ)) ⬝ᵥ (Mg *ᵥ fun i => (f i : ℂ)) =
      (1 / 2 : ℂ) * ∑ x, ∑ z, G x z * ((f x : ℂ) - f z) * ((f x : ℂ) - f z) :=
    loc_lapform _ _ hMg hGs _ _
  set g : Site l → ℝ := fun b => ∑ z, d.T0 b z * (f b - f z) with hg
  have hLf : (Lc *ᵥ fun i => (f i : ℂ)) = fun b => ((g b : ℝ) : ℂ) := by
    funext b
    rw [loc_lapvec _ _ hLc', hg]
    push_cast
    rfl
  have hLsym : Lcᵀ = Lc := by
    ext x b
    rw [transpose_apply, hLc', hLc']
    by_cases h : x = b
    · subst h; rfl
    · simp only [h, Ne.symm h, ite_false, hT0s]
  have h2 : (fun i => (f i : ℂ)) ⬝ᵥ ((Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Lc) *ᵥ
      fun i => (f i : ℂ)) = ((∑ b, g b ^ 2 / d.mass b : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hLsym, hLf]
    simp only [dotProduct, mulVec_diagonal]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 : f ⬝ᵥ (d.Lap *ᵥ f) = d.m⁻¹ / 2 * Φ := by
    rw [loc_lapform _ _ hLr hT0s, hΦ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [loc_Mnorm, RespData.T0]
    ring
  -- the cancellation
  have hcan : (1 / 2 : ℝ) * (∑ x, (∑ z, d.m⁻¹ *
      ((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2) * (f x - f z) ^ 2))) +
      ∑ b, g b ^ 2 / d.mass b = 0 := by
    have h := loc_cancel (fun x z => ‖d.C x z‖ ^ 2) (fun x => d.m * d.mass x)
      (fun x => mul_pos hm (hc x)) (fun x z => by simp only [hsym]) hrow f
    have e1 : ∑ x, ∑ z, d.m⁻¹ * ((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2) * (f x - f z) ^ 2) =
        d.m⁻¹ * ∑ x, ∑ z, (f x - f z) ^ 2 *
          (-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [loc_N0norm d hm hc]
      ring
    have e2 : ∑ b, g b ^ 2 / d.mass b =
        d.m⁻¹ * ∑ j, (∑ z, ‖d.C j z‖ ^ 2 * (f j - f z)) ^ 2 / (d.m * d.mass j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have eg : g j = d.m⁻¹ * ∑ z, ‖d.C j z‖ ^ 2 * (f j - f z) := by
        simp only [hg, RespData.T0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [eg]
      have := (hc j).ne'
      have := hm.ne'
      field_simp
    rw [e1, e2]
    linear_combination (d.m⁻¹ / 2) * h
  -- the split
  set R := ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * Ex x z with hR
  have hsplit : (fun i => (f i : ℂ)) ⬝ᵥ ((Mg + Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) *
      Lc) *ᵥ fun i => (f i : ℂ)) = ((d.m⁻¹ / 2 : ℝ) : ℂ) * R := by
    rw [add_mulVec, dotProduct_add, h1, h2]
    have eG : ∀ x z, G x z * ((f x : ℂ) - f z) * ((f x : ℂ) - f z) =
        ((d.m⁻¹ * ((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2) * (f x - f z) ^ 2) : ℝ) : ℂ) +
          ((d.m⁻¹ : ℝ) : ℂ) * ((((f x - f z) ^ 2 : ℝ) : ℂ) * Ex x z) := fun x z => by
      rw [hG']
      push_cast
      ring
    simp only [eG, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc' := congrArg (fun r : ℝ => (r : ℂ)) hcan
    push_cast at hc'
    rw [hR]
    push_cast
    linear_combination hc'
  -- the bounds
  have hu' : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ s := hu
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hsq : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le (Real.sqrt_nonneg _)
  have hVc : OpNormLe d.Vc (2 * (supNorm d.v + CW * Real.sqrt ε)) :=
    loc_op_add hsv hsq (loc_op_diag d.v) hB
  have r1 := loc_R1 d hm hc hsym hop hrow hu' (by positivity) hVc f
  have r2 := loc_R2 d f
  have r3 := loc_R3 d f hu'
  have r4 := loc_R4 d hC₀ hm hc hsym hrow hS hu' f
  have r5 := loc_R5 d hm hc hsym hop hrow hdet hu' f
  have hRs : R = (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((d.C * d.Vc * d.C) x z * star (d.C x z) + d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
        d.N0 j x z * star (d.N0 j x z)) := by
    simp only [hR, hEx, mul_add, Finset.sum_add_distrib]
  have hsqs : Real.sqrt s = Real.sqrt CW * Real.sqrt ε := Real.sqrt_mul hCW.le ε
  have hRb : ‖R‖ ≤ (10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) *
      (supNorm d.v + Real.sqrt ε + ε) * Φ := by
    rw [hRs]
    have t1 := norm_add_le
      ((∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z)))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
        d.N0 j x z * star (d.N0 j x z)))
    have t2 := norm_add_le
      ((∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z)))
    have t3 := norm_add_le
      ((∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
    have t4 := norm_add_le
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
    have hbound : 2 * (2 * (2 * (supNorm d.v + CW * Real.sqrt ε)) + s + 2 * Real.sqrt s) +
        2 * supNorm d.v + s + 8 * C₀ * Real.sqrt s + (8 * Real.sqrt s + 4 * s) ≤
        (10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) * (supNorm d.v + Real.sqrt ε + ε) := by
      rw [hsqs, hsd]
      have a1 := Real.sqrt_nonneg CW
      have a2 := Real.sqrt_nonneg ε
      have a3 : 0 ≤ C₀ * Real.sqrt CW * Real.sqrt ε := by positivity
      have a4 : 0 ≤ CW * supNorm d.v := mul_nonneg hCW.le hsv
      have a5 : 0 ≤ Real.sqrt CW * supNorm d.v := mul_nonneg a1 hsv
      have a6 : 0 ≤ C₀ * Real.sqrt CW * supNorm d.v := by positivity
      have a7 : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le a2
      have a8 : 0 ≤ Real.sqrt CW * ε := mul_nonneg a1 hε
      have a9 : 0 ≤ C₀ * Real.sqrt CW * ε := by positivity
      have a10 : 0 ≤ Real.sqrt CW * Real.sqrt ε := mul_nonneg a1 a2
      nlinarith
    calc _ ≤ 2 * (2 * (2 * (supNorm d.v + CW * Real.sqrt ε)) + s + 2 * Real.sqrt s) * Φ +
          2 * supNorm d.v * Φ + s * Φ + 8 * C₀ * Real.sqrt s * Φ +
          (8 * Real.sqrt s + 4 * s) * Φ := by linarith [t1, t2, t3, t4, r1, r2, r3, r4, r5]
      _ = (2 * (2 * (2 * (supNorm d.v + CW * Real.sqrt ε)) + s + 2 * Real.sqrt s) +
          2 * supNorm d.v + s + 8 * C₀ * Real.sqrt s + (8 * Real.sqrt s + 4 * s)) * Φ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound hΦ0
  rw [hsplit, h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hm2 : 0 ≤ d.m⁻¹ / 2 := by positivity
  calc d.m⁻¹ / 2 * ‖R‖ ≤ d.m⁻¹ / 2 * ((10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) *
        (supNorm d.v + Real.sqrt ε + ε) * Φ) := mul_le_mul_of_nonneg_left hRb hm2
    _ = _ := by ring

end Helpers

/-- (13.10) [cl:row] for a real symmetric base (the base form of `cl_row`). -/
theorem cl_row' (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState' H0 E γ Y a C₀ 𝔟 ν U p →
    let d := baseBranch H0 E γ Y ν p
    let ε := d.J 0 / d.m
    (∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(noiseM γ (baseLap H0 E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        C * (ε ^ (2 / 3 : ℝ) + ε) * d.varAt (fun i => (f i : ℂ)) x) ∧
    ∀ f h : Site l → ℝ,
      ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ
          (noiseM γ (baseLap H0 E γ Y ν) p j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        C / d.m * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x *
          d.varAt (fun i => (h i : ℂ)) x := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts C₀ a hC₀ ha
  refine ⟨16 * C₀ ^ 2 + 8 * CW + (36 * C₀ ^ 2 + 4), by positivity, ?_⟩
  intro l _ H0 E γ Y 𝔟 ν U p hst d ε
  obtain ⟨hm, hc, hsym, hop, hCC, hrow, hdet, hS, hu, -, hM, hJ, hε⟩ :=
    hF l H0 E γ Y 𝔟 ν U p hst
  have ⟨hRS, hγ, hY, _, hν, hp, _⟩ := hst
  have L := loc_lapM hRS hγ hY hν hp
  have hP0 : ∀ x z, 0 ≤ d.P x z := fun x z => by
    rw [loc_P d hm hc]
    exact div_nonneg (sq_nonneg _) (mul_pos hm (hc x)).le
  have hV0 : ∀ (f : Site l → ℝ) x, 0 ≤ ∑ z, d.P x z * (f z - f x) ^ 2 := fun f x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hP0 x z) (sq_nonneg _)
  refine ⟨fun f x => ?_, fun f h => ?_⟩
  · rw [loc_var]
    have e : ∀ j, (noiseM γ (baseLap H0 E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x =
        ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) :
          ℂ) * d.C x z) * star (d.C x z) + d.C x z * star (d.Nxi j x z +
          ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z)) * ((f x : ℂ) - f z) :=
      fun j => by
        rw [loc_lapvec _ _ (L.1 j)]
        exact Finset.sum_congr rfl fun z _ => by rw [loc_noiseLap hst j x z]
    have h1 := loc_row1 d hCW.le hm hc hrow hS hu hM hJ hε f x
    simp only [← e] at h1
    have e2 : ∀ j, ‖(noiseM γ (baseLap H0 E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x /
        (d.mass x : ℂ)‖ ^ 2 = ‖(noiseM γ (baseLap H0 E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x‖ ^ 2 /
        d.mass x ^ 2 := fun j => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hc x).le, div_pow]
    simp only [e2, ← Finset.sum_div]
    have hx := hc x
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have hb : 0 ≤ (ε ^ (2 / 3 : ℝ) + ε) * (∑ z, d.P x z * (f z - f x) ^ 2) * d.mass x ^ 2 :=
      mul_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg hε _) hε) (hV0 f x)) (sq_nonneg _)
    have : 0 ≤ 36 * C₀ ^ 2 + 4 := by positivity
    calc (16 * C₀ ^ 2 + 8 * CW) * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ) + ε) *
          ∑ z, d.P x z * (f z - f x) ^ 2 = (16 * C₀ ^ 2 + 8 * CW) *
          ((ε ^ (2 / 3 : ℝ) + ε) * (∑ z, d.P x z * (f z - f x) ^ 2) * d.mass x ^ 2) := by ring
      _ ≤ (16 * C₀ ^ 2 + 8 * CW + (36 * C₀ ^ 2 + 4)) *
          ((ε ^ (2 / 3 : ℝ) + ε) * (∑ z, d.P x z * (f z - f x) ^ 2) * d.mass x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hb
      _ = _ := by ring
  · simp only [loc_var]
    have e : ∀ j, (fun i => (f i : ℂ)) ⬝ᵥ (noiseM γ (baseLap H0 E γ Y ν) p j *ᵥ
        fun i => (h i : ℂ)) = (1 / 2 : ℂ) * ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
          ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
          d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
          d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z)) := fun j => by
      rw [loc_lapform _ _ (L.1 j) (fun x z => L.2.2.1 j x z)]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
        rw [loc_noiseLap hst j x z, mul_assoc]
    simp only [e]
    refine (loc_row2 d hm hc hsym hop hCC hdet hS f h).trans ?_
    have hSV : 0 ≤ (∑ x, d.mass x * (∑ z, d.P x z * (f z - f x) ^ 2) *
        ∑ z, d.P x z * (h z - h x) ^ 2) / d.m :=
      div_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (mul_nonneg (hc x).le (hV0 f x)) (hV0 h x)) hm.le
    calc (36 * C₀ ^ 2 + 4) / d.m * ∑ x, d.mass x * (∑ z, d.P x z * (f z - f x) ^ 2) *
          ∑ z, d.P x z * (h z - h x) ^ 2 = (36 * C₀ ^ 2 + 4) * ((∑ x, d.mass x *
          (∑ z, d.P x z * (f z - f x) ^ 2) * ∑ z, d.P x z * (h z - h x) ^ 2) / d.m) := by ring
      _ ≤ (16 * C₀ ^ 2 + 8 * CW + (36 * C₀ ^ 2 + 4)) * ((∑ x, d.mass x *
          (∑ z, d.P x z * (f z - f x) ^ 2) * ∑ z, d.P x z * (h z - h x) ^ 2) / d.m) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hSV
      _ = _ := by ring

/-- (13.11) [cl:forms] for a real symmetric base (the base form of `cl_forms`). -/
theorem cl_forms' (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState' H0 E γ Y a C₀ 𝔟 ν U p →
    let d := baseBranch H0 E γ Y ν p
    let ε := d.J 0 / d.m
    let Lc := baseLap H0 E γ Y ν p
    ∀ f : Site l → ℝ,
      ‖(fun i => (f i : ℂ)) ⬝ᵥ ((genM γ (baseLap H0 E γ Y ν) p +
          Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Lc) *ᵥ fun i => (f i : ℂ))‖ ≤
        C * (supNorm d.v + Real.sqrt ε + ε) * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts C₀ a hC₀ ha
  refine ⟨10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW, by positivity, ?_⟩
  intro l _ H0 E γ Y 𝔟 ν U p hst d ε Lc f
  obtain ⟨hm, hc, hsym, hop, -, hrow, hdet, hS, hu, hB, -, -, hε⟩ := hF l H0 E γ Y 𝔟 ν U p hst
  have ⟨hRS, hγ, hY, _, hν, hp, _⟩ := hst
  have L := loc_lapM hRS hγ hY hν hp
  exact loc_forms_core d (by linarith) hCW hm hc hsym hop hrow hdet hS hu hB hε
    (fun x z => gen γ (fun p' => (((baseBranch H0 E γ Y ν p').T0 x z : ℝ) : ℂ)) p)
    (fun x z => L.2.2.2 x z) (fun x z => loc_genT hst x z) (genM γ (baseLap H0 E γ Y ν) p) Lc
    L.2.1 (fun x b => rfl) f

/-- The field coefficients of (13.2) [cl:coeff] along a base branch,
`dν/Im ν = u + v ds`, with `u, v` of the scaled base data. -/
theorem baseBranch_coeff {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (j x : Site l) :
    noiseCoef γ (fun p' => ν p' x) p j =
        (((ν p x).im : ℝ) : ℂ) * (baseBranch H0 E γ Y ν p).u j x ∧
      gen γ (fun p' => ν p' x) p = (((ν p x).im : ℝ) : ℂ) * (baseBranch H0 E γ Y ν p).v x := by
  obtain ⟨hRS, hγ, hY, -, hν, hp, hinv, -⟩ := hst
  obtain ⟨-, hQ, -, -, -⟩ := loc_units0 H0 (E := E) hγ hY ν p
  obtain ⟨-, -, hu, -, -, -, hv, -⟩ := loc_units H0 (E := E) hγ hY ν p
  have hinv' : IsUnit (1 - (branchData' H0 (1 / γ) E γ ν p).Qd).det := by
    rw [← hQ]
    exact hinv.1
  have R := br_response hRS hγ hν hp hinv' j x x
  exact ⟨by rw [R.1, hu]; rfl, by rw [R.2.1, hv]; rfl⟩

end Anderson2D.Stage
