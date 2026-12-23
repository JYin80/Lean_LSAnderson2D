module

public import Anderson2D.Evol.Reference
public import Anderson2D.Warm.Inverse
public import Anderson2D.Flow.Generator
public import Anderson2D.Flow.Chain
public import Anderson2D.Flow.Response

/-!
# Local equations at a branch without gap

Matrix-valued noise and generator, the counting matrix `𝒫^♮`, the §13 data along a branch of
positive roots without gap, the response law (13.2) there, and the mixed-norm bound (13.8).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The entrywise noise coefficient `√β ∂_{Z_j}F` of a matrix function of the state. -/
def noiseM (γ : ℝ) (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) (j : Site l) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => noiseCoef γ (fun p' => F p' a b) p j

/-- The entrywise generator `∂_sF + (β/2)∑_j ∂²_{Z_j}F` of a matrix function of the state. -/
def genM (γ : ℝ) (F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ)
    (p : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => gen γ (fun p' => F p' a b) p

/-- The counting matrix `𝒫^♮ = β|G|^{∘2}` of §13.1. -/
def pNat (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => ((d.β * ‖d.G a b‖ ^ 2 : ℝ) : ℂ)

/-- The paper data `clData` along a branch `ν` as a function of the state. -/
def branchCl (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    RespData l :=
  clData E γ Y p (ν p)

/-- `𝓛 = Γ(I − 𝒫)` of the paper data along a branch, as a complex matrix. -/
def branchLap (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  (branchCl E γ Y ν p).Lap.map fun r => (r : ℂ)

/-- The hypotheses of the deterministic pins at a state `p` of a branch `ν` without gap:
`0 < γ`, `0 < Y`, a branch on `U ∋ p`, the inverse cap `C₀` and polynomial size in `𝔟`. -/
def BranchState (E γ Y a C₀ 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ) : Prop :=
  0 < γ ∧ 0 < Y ∧ 1 < 𝔟 ∧ IsBranch E γ ν U ∧ p ∈ U ∧ InvBound (branchCl E γ Y ν p) C₀ ∧
    PolySize (branchCl E γ Y ν p) 𝔟 a

open Filter Topology

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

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

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem br_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The resolvent of a branch at `p` through the pencil. -/
private theorem br_G (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p : (Site l → ℝ) × ℝ) :
    (branchData (1 / γ) E γ ν p).G = ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x))⁻¹ := by
  change (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ = _
  rw [br_pencil]

/-- On a branch the pencil is invertible. -/
private theorem br_det {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    IsUnit ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x)).det := by
  have := (hν.2.2 p hp).1
  rwa [br_pencil] at this

/-- On a branch the root is the diagonal of the resolvent. -/
private theorem br_diag {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ν p x = (branchData (1 / γ) E γ ν p).G x x :=
  (hν.2.2 p hp).2.1 x

/-- The entries of a branch are `C²` at a state of `U`. -/
private theorem br_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le (by norm_num)

/-- The frozen data of a branch at `p` with `I − 𝒬` invertible: `𝔪, β > 0`, `y > 0`, `G`
symmetric, `I − 𝒬` invertible, `G_aa = ν_a`. -/
private theorem br_data {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) :
    0 < (branchData (1 / γ) E γ ν p).m ∧ 0 < (branchData (1 / γ) E γ ν p).β ∧
      (∀ a, 0 < (branchData (1 / γ) E γ ν p).y a) ∧
      (∀ a b, (branchData (1 / γ) E γ ν p).G b a = (branchData (1 / γ) E γ ν p).G a b) ∧
      IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det ∧
      (∀ a, (branchData (1 / γ) E γ ν p).G a a = (branchData (1 / γ) E γ ν p).ν a) := by
  have hroot := hν.2.2 p hp
  exact ⟨one_div_pos.mpr hγ, mul_pos hγ (Real.exp_pos _), hroot.2.2,
    fun a b => root_resolvent_symm (gen_herm p.1) (gen_real p.1) hroot.1 a b, hinv,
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
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (j : Site l)
    {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) (a b : Site l) :
    Jet2 (fun t : ℝ => (branchData (1 / γ) E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a b)
      (-∑ x, (branchData (1 / γ) E γ ν p).G a x *
        (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData (1 / γ) E γ ν p).G x b)
      (2 * (∑ x, ∑ y, (branchData (1 / γ) E γ ν p).G a x *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData (1 / γ) E γ ν p).G x y *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData (1 / γ) E γ ν p).G y b) +
        ∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData (1 / γ) E γ ν p).G x b) := by
  set β := remVar γ p.2 with hβdef
  set e : Site l → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site l → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := (branchData (1 / γ) E γ ν p).G with hGdef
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
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) - (β : ℂ) * ν (c t) x
    with hw
  have hGw : ∀ t, (branchData (1 / γ) E γ ν (c t)).G = (A + diagonal (w t))⁻¹ := fun t =>
    br_G E γ ν (c t)
  set Wt : ℝ → Site l → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, HasDerivAt (fun t => (branchData (1 / γ) E γ ν (c t)).G a b)
      (-∑ x, (branchData (1 / γ) E γ ν (c t)).G a x * Wt t x *
        (branchData (1 / γ) E γ ν (c t)).G x b) t := by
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
  have hG0 : ∀ a b, HasDerivAt (fun t => (branchData (1 / γ) E γ ν (c t)).G a b)
      (-∑ x, G a x * W x * G x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, (branchData (1 / γ) E γ ν (c t)).G a x * Wt t x *
      (branchData (1 / γ) E γ ν (c t)).G x b,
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
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (v : Site l → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ U := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually (hν.1.mem_nhds hp)

/-- Along `Z_j`, the first two derivatives of the root field solve the differentiated root
equation. -/
private theorem br_Z_eqs {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (j : Site l)
    {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) :
    (∀ a, n₁ a = -∑ x, (branchData (1 / γ) E γ ν p).G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (branchData (1 / γ) E γ ν p).G x a) ∧
    (∀ a, n₂ a = 2 * (∑ x, ∑ y, (branchData (1 / γ) E γ ν p).G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData (1 / γ) E γ ν p).G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData (1 / γ) E γ ν p).G y a) +
        ∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData (1 / γ) E γ ν p).G x a) := by
  have h : ∀ a, _ := fun a => by
    have hG := br_jet_G hν hp j hn a a
    have he : (fun t : ℝ => (branchData (1 / γ) E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a a)
        =ᶠ[𝓝 0]
        fun t => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
      (br_line_mem hν hp _).mono fun t ht => (br_diag hν ht a).symm
    exact br_jet_unique (br_jet_congr hG he) (hn a)
  exact ⟨fun a => (h a).1.symm, fun a => (h a).2.symm⟩

/-- Along `s`, the derivative of the resolvent, and the differentiated root equation. -/
private theorem br_s_eqs {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) {ns : Site l → ℂ}
    (hns : ∀ x, HasDerivAt (fun s => ν (p.1, s) x) (ns x) p.2) :
    (∀ a b, HasDerivAt (fun s => (branchData (1 / γ) E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData (1 / γ) E γ ν p).G x b) p.2) ∧
    (∀ a, ns a = -∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData (1 / γ) E γ ν p).G x a) := by
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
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
  have hG : ∀ a b, HasDerivAt (fun s => (branchData (1 / γ) E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData (1 / γ) E γ ν p).G x b) p.2 := fun a b => by
    have := br_inv_hasDerivAt A hwd hdet a b
    rw [br_mdm_apply] at this
    have hfun : (fun s => (branchData (1 / γ) E γ ν (p.1, s)).G a b) =
        fun s => (A + diagonal (w s))⁻¹ a b :=
      funext fun s => by rw [br_G]
    rw [hfun]
    convert this using 4
    all_goals rw [br_G]
  refine ⟨hG, fun a => ?_⟩
  have hmem : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U := by
    have hcc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact hcc.tendsto.eventually (hν.1.mem_nhds hp)
  have he : (fun s => (branchData (1 / γ) E γ ν (p.1, s)).G a a) =ᶠ[𝓝 p.2] fun s => ν (p.1, s) a :=
    hmem.mono fun s hs => (br_diag hν hs a).symm
  exact ((hG a a).congr_of_eventuallyEq he.symm).unique (hns a) |>.symm

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are smooth at a state of `U`. -/
private theorem br_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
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
  have hfun : (fun p' => (branchData (1 / γ) E γ ν p').G a b) =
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
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (j x : Site l) :
    Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x)
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) :=
  br_jet_line (br_slice (br_smooth hν hp x)) _

/-- The derivative of the root field in `s`. -/
private theorem br_hasDeriv_s {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (x : Site l) :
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
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (j a : Site l) :
    Jet2 (fun t : ℝ => (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a).im)
      (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single j 1)).im
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1 (fun _ => Pi.single j 1)).im :=
  br_jet_im (br_jet_nu hν hp j a)

/-- The value at `0` of `y_a` along `Z_j`. -/
private theorem br_y0 {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    (j a : Site l) :
    (ν (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) a).im = (branchData (1 / γ) E γ ν p).y a := by
  rw [br_line0]
  rfl

/-- The derivative of `y_a` in `s`. -/
private theorem br_hasDeriv_y {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a : Site l) :
    HasDerivAt (fun s => (ν (p.1, s) a).im)
      (deriv (fun s => ν (p.1, s) a) p.2).im p.2 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 (br_hasDeriv_s hν hp a)

/-- `y_a` is smooth at a state of `U`. -/
private theorem br_y_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (ν p' a).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (br_smooth hν hp a)

/-- The noise coefficients and the generator of an entry of the resolvent. -/
private theorem br_G_vals {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => (branchData (1 / γ) E γ ν p').G a b) p i =
      (Real.sqrt (remVar γ p.2) : ℂ) *
      -∑ x, (branchData (1 / γ) E γ ν p).G a x * ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
        (branchData (1 / γ) E γ ν p).G x b) ∧
    gen γ (fun p' => (branchData (1 / γ) E γ ν p').G a b) p =
      -(∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2) *
          (branchData (1 / γ) E γ ν p).G x b) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, (branchData (1 / γ) E γ ν p).G a x *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
          (branchData (1 / γ) E γ ν p).G x y *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single i 1)) *
          (branchData (1 / γ) E γ ν p).G y b) +
        ∑ x, (branchData (1 / γ) E γ ν p).G a x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) *
          (branchData (1 / γ) E γ ν p).G x b) := by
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
private theorem br_C_response {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    (hp : p ∈ U) (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (j a b : Site l) :
    noiseCoef γ (fun p' => (branchData (1 / γ) E γ ν p').C a b) p j =
        (branchData (1 / γ) E γ ν p).Nxi j a b + ((((branchData (1 / γ) E γ ν p).u j a).im +
          ((branchData (1 / γ) E γ ν p).u j b).im) / 2 : ℝ) * (branchData (1 / γ) E γ ν p).C a b ∧
      gen γ (fun p' => (branchData (1 / γ) E γ ν p').C a b) p =
        -(branchData (1 / γ) E γ ν p).C a b +
          ((branchData (1 / γ) E γ ν p).C * (branchData (1 / γ) E γ ν p).Vc *
            (branchData (1 / γ) E γ ν p).C) a b +
          ((((branchData (1 / γ) E γ ν p).v a).im + ((branchData (1 / γ) E γ ν p).v b).im) / 2 -
            (∑ i, (((branchData (1 / γ) E γ ν p).u i a).im -
              ((branchData (1 / γ) E γ ν p).u i b).im) ^ 2) / 8 : ℝ) *
            (branchData (1 / γ) E γ ν p).C a b +
          (∑ i, ((((branchData (1 / γ) E γ ν p).u i a).im +
              ((branchData (1 / γ) E γ ν p).u i b).im : ℝ) : ℂ) *
            (branchData (1 / γ) E γ ν p).Nxi i a b) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := br_data hγ hν hp hinv
  set d := branchData (1 / γ) E γ ν p with hd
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
        (by rw [br_y0 (E := E) (γ := γ)]; exact hy x)))
    simp only [br_y0 (E := E) (γ := γ), ← hd] at h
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
        (by rw [br_y0 (E := E) (γ := γ)]; exact hy x)))
    simp only [br_y0 (E := E) (γ := γ), ← hd] at h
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
  have hGd : (branchData (1 / γ) E γ ν p).G = d.G := rfl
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
  have hCfun : (fun p' => (branchData (1 / γ) E γ ν p').C a b) = fun p' =>
      ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
        (branchData (1 / γ) E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := rfl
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

/-- (13.2) at a branch of positive roots without gap, with `I − 𝒬` invertible: the noise
and drift of `ν_a` are `y_a u_a` and `y_a v_a`, and those of `C_ab` are as in (5.13). -/
theorem branch_response {E γ : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hinv : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det) (j a b : Site l) :
    let d := branchData (1 / γ) E γ ν p
    noiseCoef γ (fun p' => ν p' a) p j = (d.y a : ℂ) * d.u j a ∧
      gen γ (fun p' => ν p' a) p = (d.y a : ℂ) * d.v a ∧
      noiseCoef γ (fun p' => (branchData (1 / γ) E γ ν p').C a b) p j =
        d.Nxi j a b + (((d.u j a).im + (d.u j b).im) / 2 : ℝ) * d.C a b ∧
      gen γ (fun p' => (branchData (1 / γ) E γ ν p').C a b) p =
        -d.C a b + (d.C * d.Vc * d.C) a b +
          (((d.v a).im + (d.v b).im) / 2 - (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) *
            d.C a b +
          (∑ i, ((((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b)) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := br_data hγ hν hp hinv
  have hZ := fun j => br_Z_eqs hν hp j (br_jet_nu hν hp j)
  have hS := br_s_eqs hν hp (br_hasDeriv_s hν hp)
  have hC := br_C_response hγ hν hp hinv j a b
  exact ⟨br_alg_u _ hm hβ hy hsym hdet j (hZ j).1 a,
    br_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a, hC.1, hC.2⟩


/-! ### The mixed norm (13.8) at a positive root -/

/-- The squared `ℓ²` norm of `v` is the pairing of `v̄` with `v`. -/
private theorem mix_star_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- A matrix with `M − Mᴴ = 2i Mᴴ M` is a contraction of `ℓ²`. -/
private theorem mix_opNormLe_one {M : Matrix (Site l) (Site l) ℂ}
    (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M)) : OpNormLe M 1 := by
  intro x
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set T := ∑ a, ‖x a‖ ^ 2 with hT
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    rw [hS, ← mix_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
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
  have hSS : S * S ≤ T * S := by
    rw [← sq]
    exact (pow_le_pow_left₀ hS0 (him.le.trans hzle) 2).trans hCS
  rw [one_pow, one_mul]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact hT0
  · exact le_of_mul_le_mul_right hSS h0

/-- The Ward identities at a positive root of a real symmetric `H`, with no gap: `c > 0`, `C`
symmetric and a contraction of `ℓ²`, `|(CCᴴ)_ab| ≤ |C_ab|` and `𝔪c_a ≤ |C_aa|` ((5.11)). -/
private theorem mix_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧ OpNormLe d.C 1 ∧
      (∀ a b, ‖(d.C * d.Cᴴ) a b‖ ≤ ‖d.C a b‖) ∧ (∀ a, d.m * d.mass a ≤ ‖d.C a a‖) := by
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
  have hdiag' : ∀ a, d.m * d.mass a ≤ ‖d.C a a‖ := fun a => by
    rw [← hdiag a]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  exact ⟨hmass, hsym, mix_opNormLe_one hskew, hCC, hdiag'⟩

/-- The rows of `J₀`: `∑_b |C_ab|⁴/c_b ≤ 𝔪²c_a²J₀` ((5.10)). -/
private theorem mix_Jrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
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

/-- Cauchy–Schwarz for double sums. -/
private theorem mix_cs2 (r f g : Site l → Site l → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hg : ∀ a b, 0 ≤ g a b) (h : ∀ a b, r a b ^ 2 ≤ f a b * g a b) :
    (∑ a, ∑ b, r a b) ^ 2 ≤ (∑ a, ∑ b, f a b) * ∑ a, ∑ b, g a b := by
  have e : ∀ F : Site l → Site l → ℝ, ∑ a, ∑ b, F a b =
      ∑ q ∈ Finset.univ ×ˢ Finset.univ, F q.1 q.2 := fun F =>
    (Finset.sum_product Finset.univ Finset.univ (fun q : Site l × Site l => F q.1 q.2)).symm
  rw [e r, e f, e g]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun q _ => hf _ _) (fun q _ => hg _ _)
    (fun q _ => h _ _)

/-- Cauchy–Schwarz for single sums. -/
private theorem mix_cs1 (r f g : Site l → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (h : ∀ a, r a ^ 2 ≤ f a * g a) : (∑ a, r a) ^ 2 ≤ (∑ a, f a) * ∑ a, g a :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => hf a) (fun a _ => hg a)
    (fun a _ => h a)

/-- `(x + y)⁴ ≤ 8(x⁴ + y⁴)`. -/
private theorem mix_add_pow_four (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have h3 : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
  rw [h3]
  calc ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 8 * (x ^ 4 + y ^ 4) := by linarith

/-- The level-set bound behind (13.8): for a symmetric contraction `C` with
`|(CCᴴ)_ab| ≤ |C_ab|` and columns `∑_a |C_ab|⁴/c_a ≤ K²c_b²J`,
`(∑ |Cx|⁴/c)³ ≤ 8K²J‖x‖₂¹²`. -/
private theorem mix_first {C : Matrix (Site l) (Site l) ℂ} {c : Site l → ℝ} {K J : ℝ}
    (hc : ∀ a, 0 < c a) (hJ : 0 ≤ J)
    (hop : ∀ x : Site l → ℂ, ∑ a, ‖(C *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2)
    (hCC : ∀ a b, ‖(C * Cᴴ) a b‖ ≤ ‖C a b‖)
    (hcol : ∀ b, ∑ a, ‖C a b‖ ^ 4 / c a ≤ K ^ 2 * c b ^ 2 * J) (x : Site l → ℂ) :
    (∑ a, ‖(C *ᵥ x) a‖ ^ 4 / c a) ^ 3 ≤ 8 * K ^ 2 * J * (∑ a, ‖x a‖ ^ 2) ^ 6 := by
  set w := C *ᵥ x with hw
  set X := ∑ a, ‖x a‖ ^ 2 with hX
  set T := ∑ a, ‖w a‖ ^ 4 / c a with hT
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hw2 : ∑ a, ‖w a‖ ^ 2 ≤ X := hop x
  clear_value w X T
  have hR0 : 0 ≤ 8 * K ^ 2 * J * X ^ 6 :=
    mul_nonneg (mul_nonneg (by positivity) hJ) (by positivity)
  rcases hT0.eq_or_lt with hT' | hTpos
  · rw [← hT']
    simpa using hR0
  have hXpos : 0 < X := by
    rcases hX0.eq_or_lt with h | h
    · exfalso
      have hz : ∀ a, ‖w a‖ ^ 2 = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).mp
          (le_antisymm (hw2.trans h.symm.le) (Finset.sum_nonneg fun a _ => sq_nonneg _)) a
            (Finset.mem_univ a)
      have : T = 0 := by
        rw [hT]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [show ‖w a‖ ^ 4 = (‖w a‖ ^ 2) ^ 2 by ring, hz a]
        simp
      linarith
    · exact h
  set φ : Site l → ℝ := fun a => ‖w a‖ ^ 2 / c a with hφ
  have hφ0 : ∀ a, 0 ≤ φ a := fun a => div_nonneg (sq_nonneg _) (hc a).le
  have hφc : ∀ a, φ a * c a = ‖w a‖ ^ 2 := fun a => by
    simp only [hφ]
    field_simp [(hc a).ne']
  set ψ : Site l → ℝ := fun a => if T ≤ 2 * X * φ a then φ a else 0 with hψ
  have hψ0 : ∀ a, 0 ≤ ψ a := fun a => by
    simp only [hψ]
    split_ifs
    · exact hφ0 a
    · exact le_rfl
  set cB : ℝ := ∑ a, if T ≤ 2 * X * φ a then c a else 0 with hcB
  set S : ℝ := ∑ a, ψ a * ‖w a‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (hψ0 a) (sq_nonneg _)
  have hψc' : ∀ a, ψ a ^ 2 * c a = ψ a * ‖w a‖ ^ 2 := fun a => by
    simp only [hψ]
    split_ifs
    · rw [← hφc a]
      ring
    · ring
  clear_value φ ψ cB S
  -- `T ≤ 2S`
  have hTS : T ≤ 2 * S := by
    have hTφ : T = ∑ a, φ a * ‖w a‖ ^ 2 := by
      rw [hT]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hφ]
      ring
    have key : ∀ a, 2 * X * (φ a * ‖w a‖ ^ 2 - ψ a * ‖w a‖ ^ 2) ≤ T * ‖w a‖ ^ 2 := fun a => by
      simp only [hψ]
      split_ifs with h
      · simp only [sub_self, mul_zero]
        positivity
      · push Not at h
        have := mul_le_mul_of_nonneg_right h.le (sq_nonneg ‖w a‖)
        nlinarith
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hTφ, ← hS] at hsum
    have h2 : 2 * X * (T - S) ≤ T * X := hsum.trans (mul_le_mul_of_nonneg_left hw2 hT0)
    nlinarith
  have hSpos : 0 < S := by linarith
  -- `c(B) T ≤ 2X²`
  have hcBT : cB * T ≤ 2 * X ^ 2 := by
    have key : ∀ a, (if T ≤ 2 * X * φ a then c a else 0) * T ≤ 2 * X * ‖w a‖ ^ 2 := fun a => by
      split_ifs with h
      · rw [← hφc a]
        nlinarith [hc a]
      · rw [zero_mul]
        positivity
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hcB] at hsum
    nlinarith
  -- the pairing `S = ⟨Cᴴ(ψw), x⟩`
  set v : Site l → ℂ := fun a => (ψ a : ℂ) * w a with hv
  set u := Cᴴ *ᵥ v with hu
  set Q := ∑ b, ‖u b‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hvn : ∀ a, ‖v a‖ = ψ a * ‖w a‖ := fun a => by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ0 a)]
  have hSv : star v ⬝ᵥ w = ((S : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hv, hS]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.conj_mul']
  have hstaru : star u = star v ᵥ* C := by
    rw [hu, star_mulVec, conjTranspose_conjTranspose]
  have hSQ : S ^ 2 ≤ X * Q := by
    have e : ((S : ℝ) : ℂ) = star u ⬝ᵥ x := by
      rw [← hSv, hw, dotProduct_mulVec, hstaru]
    have h1 : S ≤ ∑ b, ‖u b‖ * ‖x b‖ := by
      have : S = ‖((S : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
      rw [this, e]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
      rw [norm_mul, Pi.star_apply, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖u b‖) (fun b => ‖x b‖)
    calc S ^ 2 ≤ (∑ b, ‖u b‖ * ‖x b‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      _ ≤ Q * X := by rw [hQ, hX]; exact h2
      _ = X * Q := mul_comm _ _
  -- `Q ≤ ∑ |v_a||C_ab||v_b|`
  have hQr : Q ≤ ∑ a, ∑ b, ‖v a‖ * ‖C a b‖ * ‖v b‖ := by
    have e : ((Q : ℝ) : ℂ) = star v ⬝ᵥ ((C * Cᴴ) *ᵥ v) := by
      rw [hQ, ← mix_star_dot, hstaru, ← dotProduct_mulVec, mulVec_mulVec]
    have : Q = ‖((Q : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ0]
    rw [this, e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
    have h1 : ‖((C * Cᴴ) *ᵥ v) a‖ ≤ ∑ b, ‖C a b‖ * ‖v b‖ := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hCC a b) (norm_nonneg _)
    calc _ ≤ ‖v a‖ * ∑ b, ‖C a b‖ * ‖v b‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
  -- Cauchy–Schwarz: `(∑ |v_a||C_ab||v_b|)² ≤ S² R`
  set R := ∑ a, ∑ b, ψ a * ψ b * ‖C a b‖ ^ 2 with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hψ0 a) (hψ0 b)) (sq_nonneg _)
  have hr : (∑ a, ∑ b, ‖v a‖ * ‖C a b‖ * ‖v b‖) ^ 2 ≤ S ^ 2 * R := by
    have h := mix_cs2 (fun a b => ‖v a‖ * ‖C a b‖ * ‖v b‖)
      (fun a b => ψ a * ‖w a‖ ^ 2 * (ψ b * ‖w b‖ ^ 2)) (fun a b => ψ a * ψ b * ‖C a b‖ ^ 2)
      (fun a b => mul_nonneg (mul_nonneg (hψ0 a) (sq_nonneg _))
        (mul_nonneg (hψ0 b) (sq_nonneg _)))
      (fun a b => mul_nonneg (mul_nonneg (hψ0 a) (hψ0 b)) (sq_nonneg _))
      (fun a b => le_of_eq (by rw [hvn, hvn]; ring))
    have e : ∑ a, ∑ b, ψ a * ‖w a‖ ^ 2 * (ψ b * ‖w b‖ ^ 2) = S ^ 2 := by
      rw [sq, hS, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [e] at h
    exact h
  -- Cauchy–Schwarz: `R² ≤ S c(B) K²J S`
  have hR2 : R ^ 2 ≤ S * cB * (K ^ 2 * J * S) := by
    have h := mix_cs2 (fun a b => ψ a * ψ b * ‖C a b‖ ^ 2)
      (fun a b => ψ a ^ 2 * c a * (if T ≤ 2 * X * φ b then c b else 0))
      (fun a b => ψ b ^ 2 * (‖C a b‖ ^ 4 / (c a * c b)))
      (fun a b => mul_nonneg (mul_nonneg (sq_nonneg _) (hc a).le) (by
        split_ifs
        · exact (hc b).le
        · exact le_rfl))
      (fun a b => mul_nonneg (sq_nonneg _)
        (div_nonneg (by positivity) (mul_pos (hc a) (hc b)).le))
      (fun a b => by
        have ha := (hc a).ne'
        have hb := (hc b).ne'
        simp only [hψ]
        split_ifs with h1 h2 h2
        · apply le_of_eq
          field_simp
        · simp
        · simp
        · simp)
    have e1 : ∑ a, ∑ b, ψ a ^ 2 * c a * (if T ≤ 2 * X * φ b then c b else 0) = S * cB := by
      rw [hcB, hS, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hψc' a]
    have e2 : ∑ a, ∑ b, ψ b ^ 2 * (‖C a b‖ ^ 4 / (c a * c b)) ≤ K ^ 2 * J * S := by
      rw [Finset.sum_comm]
      have hb : ∀ b, ∑ a, ψ b ^ 2 * (‖C a b‖ ^ 4 / (c a * c b)) ≤
          K ^ 2 * J * (ψ b * ‖w b‖ ^ 2) := fun b => by
        have e : ∑ a, ψ b ^ 2 * (‖C a b‖ ^ 4 / (c a * c b)) =
            ψ b ^ 2 / c b * ∑ a, ‖C a b‖ ^ 4 / c a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          field_simp [(hc a).ne', (hc b).ne']
        rw [e]
        have hψc : ψ b ^ 2 / c b * (c b ^ 2) = ψ b * ‖w b‖ ^ 2 := by
          rw [← hψc' b]
          field_simp [(hc b).ne']
        calc ψ b ^ 2 / c b * ∑ a, ‖C a b‖ ^ 4 / c a ≤ ψ b ^ 2 / c b * (K ^ 2 * c b ^ 2 * J) :=
              mul_le_mul_of_nonneg_left (hcol b) (div_nonneg (sq_nonneg _) (hc b).le)
          _ = K ^ 2 * J * (ψ b ^ 2 / c b * c b ^ 2) := by ring
          _ = K ^ 2 * J * (ψ b * ‖w b‖ ^ 2) := by rw [hψc]
      refine (Finset.sum_le_sum fun b _ => hb b).trans_eq ?_
      rw [← Finset.mul_sum, hS]
    have hcB0 : 0 ≤ cB := by
      rw [hcB]
      refine Finset.sum_nonneg fun a _ => ?_
      split_ifs
      · exact (hc a).le
      · exact le_rfl
    rw [e1] at h
    exact h.trans (mul_le_mul_of_nonneg_left e2 (mul_nonneg hS0 hcB0))
  -- combine
  have hQ2 : Q ^ 2 ≤ S ^ 2 * R := (pow_le_pow_left₀ hQ0 hQr 2).trans hr
  have hS2R : S ^ 2 ≤ X ^ 2 * R := by
    have h4 : S ^ 2 * S ^ 2 ≤ (X ^ 2 * R) * S ^ 2 := by
      calc S ^ 2 * S ^ 2 = (S ^ 2) ^ 2 := by ring
        _ ≤ (X * Q) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hSQ 2
        _ = X ^ 2 * Q ^ 2 := by ring
        _ ≤ X ^ 2 * (S ^ 2 * R) := mul_le_mul_of_nonneg_left hQ2 (sq_nonneg _)
        _ = (X ^ 2 * R) * S ^ 2 := by ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hS2 : S ^ 2 ≤ X ^ 4 * cB * K ^ 2 * J := by
    have h4 : S ^ 2 * S ^ 2 ≤ (X ^ 4 * cB * K ^ 2 * J) * S ^ 2 := by
      calc S ^ 2 * S ^ 2 = (S ^ 2) ^ 2 := by ring
        _ ≤ (X ^ 2 * R) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hS2R 2
        _ = X ^ 4 * R ^ 2 := by ring
        _ ≤ X ^ 4 * (S * cB * (K ^ 2 * J * S)) := mul_le_mul_of_nonneg_left hR2 (by positivity)
        _ = (X ^ 4 * cB * K ^ 2 * J) * S ^ 2 := by ring
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hT2 : T ^ 2 ≤ 4 * (X ^ 4 * cB * K ^ 2 * J) := by
    have := pow_le_pow_left₀ hT0 hTS 2
    nlinarith
  have hKJ : 0 ≤ 4 * X ^ 4 * K ^ 2 * J := mul_nonneg (by positivity) hJ
  calc T ^ 3 = T * T ^ 2 := by ring
    _ ≤ T * (4 * (X ^ 4 * cB * K ^ 2 * J)) := mul_le_mul_of_nonneg_left hT2 hT0
    _ = 4 * X ^ 4 * K ^ 2 * J * (cB * T) := by ring
    _ ≤ 4 * X ^ 4 * K ^ 2 * J * (2 * X ^ 2) := mul_le_mul_of_nonneg_left hcBT hKJ
    _ = 8 * K ^ 2 * J * X ^ 6 := by ring

/-- The upper part of the split behind (13.8): if `|x_b|² = c_bθ_b³` and only the entries with
`θ_b > κ` are kept, then `κ² ∑ |Cx|⁴/c ≤ K²J(∑ cθ²)⁴`. -/
private theorem mix_upper {C : Matrix (Site l) (Site l) ℂ} {c : Site l → ℝ} {K J : ℝ}
    (hc : ∀ a, 0 < c a) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hcol : ∀ b, ∑ a, ‖C a b‖ ^ 4 / c a ≤ K ^ 2 * c b ^ 2 * J) (θ : Site l → ℝ)
    (hθ : ∀ b, 0 ≤ θ b) {κ : ℝ} (hκ : 0 < κ) (x : Site l → ℂ)
    (hx : ∀ b, ‖x b‖ ^ 2 = c b * θ b ^ 3) :
    (∑ a, ‖(C *ᵥ fun b => if θ b ≤ κ then 0 else x b) a‖ ^ 4 / c a) * κ ^ 2 ≤
      K ^ 2 * J * (∑ b, c b * θ b ^ 2) ^ 4 := by
  set xg : Site l → ℂ := fun b => if θ b ≤ κ then 0 else x b with hxg
  set w := C *ᵥ xg with hw
  set W := ∑ a, ‖w a‖ ^ 4 / c a with hWdef
  set N := ∑ b, c b * θ b ^ 2 with hN
  set ind : Site l → ℝ := fun b => if θ b ≤ κ then 0 else 1 with hind
  clear_value W N
  have hind0 : ∀ b, 0 ≤ ind b := fun b => by
    simp only [hind]
    split_ifs <;> norm_num
  have hxg2 : ∀ b, ‖xg b‖ ^ 2 = ind b * (c b * θ b ^ 3) := fun b => by
    simp only [hxg, hind]
    split_ifs
    · simp
    · rw [hx b, one_mul]
  have hW0 : 0 ≤ W := by
    rw [hWdef]
    exact Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hc b).le (sq_nonneg _)
  have hR0 : 0 ≤ K ^ 2 * J * N ^ 4 := mul_nonneg (mul_nonneg (sq_nonneg _) hJ) (by positivity)
  rcases hW0.eq_or_lt with h0 | hWpos
  · rw [← h0, zero_mul]
    exact hR0
  -- the pointwise bound `|w_a| ≤ ∑_b |C_ab||x_b|`
  have hwa : ∀ a, ‖w a‖ ≤ ∑ b, ‖C a b‖ * ‖xg b‖ := fun a => by
    rw [hw]
    simp only [mulVec, dotProduct]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
  have hWr : W ≤ ∑ a, ∑ b, ‖w a‖ ^ 3 * ‖C a b‖ * ‖xg b‖ / c a := by
    rw [hWdef]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : ∑ b, ‖w a‖ ^ 3 * ‖C a b‖ * ‖xg b‖ / c a =
        ‖w a‖ ^ 3 / c a * ∑ b, ‖C a b‖ * ‖xg b‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    calc ‖w a‖ ^ 4 / c a = ‖w a‖ ^ 3 / c a * ‖w a‖ := by ring
      _ ≤ ‖w a‖ ^ 3 / c a * ∑ b, ‖C a b‖ * ‖xg b‖ :=
          mul_le_mul_of_nonneg_left (hwa a) (div_nonneg (by positivity) (hc a).le)
  -- Cauchy–Schwarz over the pairs
  have hcs := mix_cs2 (fun a b => ‖w a‖ ^ 3 * ‖C a b‖ * ‖xg b‖ / c a)
    (fun a b => ‖w a‖ ^ 4 / c a * (ind b * (c b * θ b)))
    (fun a b => ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a * (ind b * θ b ^ 2))
    (fun a b => mul_nonneg (div_nonneg (by positivity) (hc a).le)
      (mul_nonneg (hind0 b) (mul_nonneg (hc b).le (hθ b))))
    (fun a b => mul_nonneg (div_nonneg (by positivity) (hc a).le)
      (mul_nonneg (hind0 b) (sq_nonneg _)))
    (fun a b => by
      apply le_of_eq
      have hca := (hc a).ne'
      rw [div_pow, mul_pow, mul_pow, hxg2 b]
      simp only [hind]
      split_ifs
      · simp
      · field_simp)
  -- the two factors
  set Ib := ∑ b, ind b * (c b * θ b) with hIb
  have hF : ∑ a, ∑ b, ‖w a‖ ^ 4 / c a * (ind b * (c b * θ b)) = W * Ib := by
    rw [hWdef, hIb, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hκIb : κ * Ib ≤ N := by
    rw [hIb, hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [hind]
    split_ifs with h
    · simp only [zero_mul, mul_zero]
      exact mul_nonneg (hc b).le (sq_nonneg _)
    · push Not at h
      have := mul_le_mul_of_nonneg_left h.le (mul_nonneg (hc b).le (hθ b))
      nlinarith
  set s := Real.sqrt (W * J) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = W * J := Real.sq_sqrt (mul_nonneg hW0 hJ)
  have hG : ∑ a, ∑ b, ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a * (ind b * θ b ^ 2) ≤ K * s * N := by
    rw [Finset.sum_comm]
    have hb : ∀ b, ∑ a, ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a * (ind b * θ b ^ 2) ≤
        K * s * (c b * θ b ^ 2) := fun b => by
      have hin : ∑ a, ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a ≤ K * c b * s := by
        have h2 := mix_cs1 (fun a => ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a) (fun a => ‖w a‖ ^ 4 / c a)
          (fun a => ‖C a b‖ ^ 4 / c a) (fun a => div_nonneg (by positivity) (hc a).le)
          (fun a => div_nonneg (by positivity) (hc a).le) (fun a => by
            apply le_of_eq
            field_simp [(hc a).ne'])
        rw [← hWdef] at h2
        have h3 : (∑ a, ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a) ^ 2 ≤ (K * c b * s) ^ 2 := by
          calc _ ≤ W * ∑ a, ‖C a b‖ ^ 4 / c a := h2
            _ ≤ W * (K ^ 2 * c b ^ 2 * J) := mul_le_mul_of_nonneg_left (hcol b) hW0
            _ = (K * c b * s) ^ 2 := by rw [mul_pow, hs2]; ring
        exact le_of_pow_le_pow_left₀ two_ne_zero
          (mul_nonneg (mul_nonneg hK (hc b).le) hs0) h3
      calc ∑ a, ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a * (ind b * θ b ^ 2) =
            (∑ a, ‖w a‖ ^ 2 * ‖C a b‖ ^ 2 / c a) * (ind b * θ b ^ 2) := by
            rw [Finset.sum_mul]
        _ ≤ K * c b * s * (ind b * θ b ^ 2) :=
            mul_le_mul_of_nonneg_right hin (mul_nonneg (hind0 b) (sq_nonneg _))
        _ ≤ K * s * (c b * θ b ^ 2) := by
            have hi1 : ind b ≤ 1 := by
              simp only [hind]
              split_ifs <;> norm_num
            have : 0 ≤ K * c b * s * θ b ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg hK (hc b).le) hs0) (sq_nonneg _)
            nlinarith
    refine (Finset.sum_le_sum fun b _ => hb b).trans_eq ?_
    rw [← Finset.mul_sum, hN]
  -- combine
  have hr0 : W ^ 2 ≤ (∑ a, ∑ b, ‖w a‖ ^ 3 * ‖C a b‖ * ‖xg b‖ / c a) ^ 2 :=
    pow_le_pow_left₀ hW0 hWr 2
  have hmain : W ^ 2 ≤ W * Ib * (K * s * N) := by
    rw [hF] at hcs
    refine hr0.trans (hcs.trans ?_)
    exact mul_le_mul_of_nonneg_left hG (mul_nonneg hW0 (by
      rw [hIb]; exact Finset.sum_nonneg fun b _ =>
        mul_nonneg (hind0 b) (mul_nonneg (hc b).le (hθ b))))
  have h1 : κ * W ≤ K * s * N ^ 2 := by
    have h2 : W * (κ * W) ≤ W * (K * s * N ^ 2) := by
      have hKs : 0 ≤ K * s * N := mul_nonneg (mul_nonneg hK hs0) hN0
      calc W * (κ * W) = κ * W ^ 2 := by ring
        _ ≤ κ * (W * Ib * (K * s * N)) := mul_le_mul_of_nonneg_left hmain hκ.le
        _ = W * (K * s * N) * (κ * Ib) := by ring
        _ ≤ W * (K * s * N) * N := mul_le_mul_of_nonneg_left hκIb (mul_nonneg hW0 hKs)
        _ = W * (K * s * N ^ 2) := by ring
    exact le_of_mul_le_mul_left h2 hWpos
  have h3 : (κ * W) ^ 2 ≤ (K * s * N ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hκ.le hW0) h1 2
  have h4 : W * (W * κ ^ 2) ≤ W * (K ^ 2 * J * N ^ 4) := by
    calc W * (W * κ ^ 2) = (κ * W) ^ 2 := by ring
      _ ≤ (K * s * N ^ 2) ^ 2 := h3
      _ = K ^ 2 * s ^ 2 * N ^ 4 := by ring
      _ = W * (K ^ 2 * J * N ^ 4) := by rw [hs2]; ring
  exact le_of_mul_le_mul_left h4 hWpos

/-- `(a + b)³ ≤ 4(a³ + b³)` for `a, b ≥ 0`. -/
private theorem mix_add_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- `(y^α)ⁿ = yᵏ` when `αn = k`. -/
private theorem mix_rpow_pow {y : ℝ} (hy : 0 ≤ y) (α : ℝ) (n k : ℕ) (h : α * n = k) :
    (y ^ α) ^ n = y ^ k := by
  rw [← Real.rpow_mul_natCast hy, h, Real.rpow_natCast]

/-- The split behind the mixed bound of (13.8): if `|x_b|² = c_bθ_b³`, then
`(∑ |Cx|⁴/c)³ ≤ 18432 K⁴J²(∑ cθ²)⁹`. -/
private theorem mix_second {C : Matrix (Site l) (Site l) ℂ} {c : Site l → ℝ} {K J : ℝ}
    (hc : ∀ a, 0 < c a) (hJ : 0 < J) (hK : 0 < K)
    (hop : ∀ x : Site l → ℂ, ∑ a, ‖(C *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2)
    (hCC : ∀ a b, ‖(C * Cᴴ) a b‖ ≤ ‖C a b‖)
    (hcol : ∀ b, ∑ a, ‖C a b‖ ^ 4 / c a ≤ K ^ 2 * c b ^ 2 * J) (θ : Site l → ℝ)
    (hθ : ∀ b, 0 ≤ θ b) (x : Site l → ℂ) (hx : ∀ b, ‖x b‖ ^ 2 = c b * θ b ^ 3) :
    (∑ a, ‖(C *ᵥ x) a‖ ^ 4 / c a) ^ 3 ≤ 18432 * K ^ 4 * J ^ 2 * (∑ b, c b * θ b ^ 2) ^ 9 := by
  have hN0 : 0 ≤ ∑ b, c b * θ b ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hc b).le (sq_nonneg _)
  rcases hN0.eq_or_lt with h0 | hNpos
  · have hθ0 : ∀ b, θ b = 0 := fun b => by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => mul_nonneg (hc b).le (sq_nonneg (θ b)))).mp h0.symm b (Finset.mem_univ b)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hc b).ne'
      · exact (pow_eq_zero_iff two_ne_zero).mp h
    have hx0 : x = 0 := funext fun b => by
      have := hx b
      rw [hθ0 b] at this
      simpa using this
    rw [hx0, ← h0]
    simp
  set N := ∑ b, c b * θ b ^ 2 with hN
  have hP : 0 < K ^ 2 * J * N ^ 3 := by positivity
  set κ := (K ^ 2 * J * N ^ 3) ^ (1 / 6 : ℝ) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hP _
  have hκ6 : κ ^ 6 = K ^ 2 * J * N ^ 3 := by
    rw [hκ, mix_rpow_pow hP.le _ 6 1 (by norm_num), pow_one]
  clear_value N κ
  set xl : Site l → ℂ := fun b => if θ b ≤ κ then x b else 0 with hxl
  have hsplit : x = xl + fun b => if θ b ≤ κ then 0 else x b := funext fun b => by
    simp only [hxl, Pi.add_apply]
    split_ifs <;> simp
  -- the lower part
  have hXl : ∑ b, ‖xl b‖ ^ 2 ≤ κ * N := by
    rw [hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [hxl]
    split_ifs with h
    · rw [hx b]
      have := mul_le_mul_of_nonneg_left h (mul_nonneg (hc b).le (sq_nonneg (θ b)))
      nlinarith
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hκ0.le (mul_nonneg (hc b).le (sq_nonneg _))
  have hl : (∑ a, ‖(C *ᵥ xl) a‖ ^ 4 / c a) ^ 3 ≤ 8 * K ^ 4 * J ^ 2 * N ^ 9 := by
    calc (∑ a, ‖(C *ᵥ xl) a‖ ^ 4 / c a) ^ 3 ≤ 8 * K ^ 2 * J * (∑ b, ‖xl b‖ ^ 2) ^ 6 :=
          mix_first hc hJ.le hop hCC hcol xl
      _ ≤ 8 * K ^ 2 * J * (κ * N) ^ 6 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => sq_nonneg _) hXl 6) (by positivity)
      _ = 8 * K ^ 2 * J * κ ^ 6 * N ^ 6 := by ring
      _ = 8 * K ^ 4 * J ^ 2 * N ^ 9 := by rw [hκ6]; ring
  -- the upper part
  have hg0 := mix_upper hc hJ.le hK.le hcol θ hθ hκ0 x hx
  rw [← hN] at hg0
  set Wg := ∑ a, ‖(C *ᵥ fun b => if θ b ≤ κ then 0 else x b) a‖ ^ 4 / c a with hWg
  have hWg0 : 0 ≤ Wg := Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hg : Wg ^ 3 ≤ K ^ 4 * J ^ 2 * N ^ 9 := by
    have h1 : (Wg * κ ^ 2) ^ 3 ≤ (K ^ 2 * J * N ^ 4) ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg hWg0 (sq_nonneg _)) hg0 3
    have h2 : Wg ^ 3 * (K ^ 2 * J * N ^ 3) ≤ (K ^ 4 * J ^ 2 * N ^ 9) * (K ^ 2 * J * N ^ 3) := by
      calc Wg ^ 3 * (K ^ 2 * J * N ^ 3) = (Wg * κ ^ 2) ^ 3 := by rw [← hκ6]; ring
        _ ≤ (K ^ 2 * J * N ^ 4) ^ 3 := h1
        _ = (K ^ 4 * J ^ 2 * N ^ 9) * (K ^ 2 * J * N ^ 3) := by ring
    exact le_of_mul_le_mul_right h2 hP
  -- the sum
  set Wl := ∑ a, ‖(C *ᵥ xl) a‖ ^ 4 / c a with hWl
  have hWl0 : 0 ≤ Wl := Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hW8 : ∑ a, ‖(C *ᵥ x) a‖ ^ 4 / c a ≤ 8 * (Wl + Wg) := by
    rw [hWl, hWg, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← add_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hc a).le
    conv_lhs => rw [hsplit, mulVec_add, Pi.add_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans (mix_add_pow_four _ _)
  have hW0 : 0 ≤ ∑ a, ‖(C *ᵥ x) a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  have hKJN : 0 ≤ K ^ 4 * J ^ 2 * N ^ 9 := by positivity
  calc (∑ a, ‖(C *ᵥ x) a‖ ^ 4 / c a) ^ 3 ≤ (8 * (Wl + Wg)) ^ 3 := pow_le_pow_left₀ hW0 hW8 3
    _ = 512 * (Wl + Wg) ^ 3 := by ring
    _ ≤ 512 * (4 * (Wl ^ 3 + Wg ^ 3)) :=
        mul_le_mul_of_nonneg_left (mix_add_cube hWl0 hWg0) (by norm_num)
    _ ≤ 512 * (4 * (8 * K ^ 4 * J ^ 2 * N ^ 9 + K ^ 4 * J ^ 2 * N ^ 9)) := by
        have := add_le_add hl hg
        nlinarith
    _ = 18432 * K ^ 4 * J ^ 2 * N ^ 9 := by ring

/-- `‖w‖_{4,c} = (∑ |w|⁴/c)^{1/4}`. -/
private theorem mix_w4 (c : Site l → ℝ) (w : Site l → ℂ) :
    wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
  rw [wNorm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]

/-- `‖x‖_{2,c}⁴ = (∑ |x|²)²`. -/
private theorem mix_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x ^ 4 = (∑ a, ‖x a‖ ^ 2) ^ 2 := by
  have e : wNorm 2 c x = (∑ a, ‖x a‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]
  rw [e, mix_rpow_pow (Finset.sum_nonneg fun a _ => sq_nonneg _) _ 4 2 (by norm_num)]

/-- `‖x‖_{4/3,c} = (∑ c θ²)^{3/4}` with `θ = (|x|²/c)^{1/3}`. -/
private theorem mix_w43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm (4 / 3) c x = (∑ a, c a * ((‖x a‖ ^ 2 / c a) ^ (1 / 3 : ℝ)) ^ 2) ^ (3 / 4 : ℝ) := by
  rw [wNorm, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hca := hc a
  have hx0 := norm_nonneg (x a)
  have e1 : ((‖x a‖ ^ 2 / c a) ^ (1 / 3 : ℝ)) ^ 2 = ‖x a‖ ^ (4 / 3 : ℝ) / c a ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast (div_nonneg (sq_nonneg _) hca.le),
      Real.div_rpow (sq_nonneg _) hca.le, ← Real.rpow_natCast (‖x a‖) 2, ← Real.rpow_mul hx0]
    norm_num
  have e2 : c a ^ (1 - 4 / 3 / 2 : ℝ) = c a / c a ^ (2 / 3 : ℝ) := by
    rw [show (1 - 4 / 3 / 2 : ℝ) = 1 - 2 / 3 by norm_num, Real.rpow_sub hca, Real.rpow_one]
  rw [e1, e2]
  ring

/-- (13.8) at a positive root: `A₄⁴ ≤ 2Kε^{1/3}` for `A₄ = ‖C‖_{2→4,c}` and
`‖C‖_{4/3,c→4,c} ≲ √K ε^{1/6}`, `ε = J₀/K`. -/
theorem cl_mixed : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E : ℝ)
    (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m →
    IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
    (∀ x : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ x) ^ 4 ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * wNorm 2 d.mass x ^ 4) ∧
    MixLe d.mass d.C (C * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro l _ H E d hH hHr hβ hm hν hG
  obtain ⟨hc, hsym, hop, hCC, hdiag⟩ := mix_ward hH hHr d hm hβ hν hG
  have hop' : ∀ x : Site l → ℂ, ∑ a, ‖(d.C *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖x a‖ ^ 2 := fun x => by
    simpa using hop x
  have hcol : ∀ b, ∑ a, ‖d.C a b‖ ^ 4 / d.mass a ≤ d.m ^ 2 * d.mass b ^ 2 * d.J 0 := fun b =>
    calc ∑ a, ‖d.C a b‖ ^ 4 / d.mass a = ∑ a, ‖d.C b a‖ ^ 4 / d.mass a :=
          Finset.sum_congr rfl fun a _ => by rw [hsym a b]
      _ ≤ _ := mix_Jrow d hm hc b
  have hJpos : 0 < d.J 0 := by
    have h := mix_Jrow d hm hc 0
    have h1 : ‖d.C 0 0‖ ^ 4 / d.mass 0 ≤ ∑ b, ‖d.C 0 b‖ ^ 4 / d.mass b :=
      Finset.single_le_sum (f := fun b => ‖d.C 0 b‖ ^ 4 / d.mass b)
        (fun b _ => div_nonneg (by positivity) (hc b).le) (Finset.mem_univ 0)
    have h2 : 0 < ‖d.C 0 0‖ := lt_of_lt_of_le (mul_pos hm (hc 0)) (hdiag 0)
    have h3 : 0 < ‖d.C 0 0‖ ^ 4 / d.mass 0 := div_pos (by positivity) (hc 0)
    by_contra hJ
    push Not at hJ
    have : d.m ^ 2 * d.mass 0 ^ 2 * d.J 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hJ
    linarith
  have hε : 0 ≤ d.J 0 / d.m := div_nonneg hJpos.le hm.le
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 := mix_first hc hJpos.le hop' hCC hcol x
    have hT0 : 0 ≤ ∑ a, ‖(d.C *ᵥ x) a‖ ^ 4 / d.mass a :=
      Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
    rw [mix_w4, mix_w2, mix_rpow_pow hT0 _ 4 1 (by norm_num), pow_one]
    have hX0 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hr : 0 ≤ (d.J 0 / d.m) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε _
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm.le) hr) (sq_nonneg _)) ?_
    calc (∑ a, ‖(d.C *ᵥ x) a‖ ^ 4 / d.mass a) ^ 3 ≤
          8 * d.m ^ 2 * d.J 0 * (∑ a, ‖x a‖ ^ 2) ^ 6 := h1
      _ = (2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ a, ‖x a‖ ^ 2) ^ 2) ^ 3 := by
        rw [mul_pow, mul_pow, mix_rpow_pow hε _ 3 1 (by norm_num), pow_one]
        field_simp
        ring
  · have hθ0 : ∀ b, 0 ≤ (‖x b‖ ^ 2 / d.mass b) ^ (1 / 3 : ℝ) := fun b =>
      Real.rpow_nonneg (div_nonneg (sq_nonneg _) (hc b).le) _
    have hx3 : ∀ b, ‖x b‖ ^ 2 = d.mass b * ((‖x b‖ ^ 2 / d.mass b) ^ (1 / 3 : ℝ)) ^ 3 :=
      fun b => by
        rw [mix_rpow_pow (div_nonneg (sq_nonneg _) (hc b).le) _ 3 1 (by norm_num), pow_one]
        field_simp [(hc b).ne']
    have h2 := mix_second hc hJpos hm hop' hCC hcol
      (fun b => (‖x b‖ ^ 2 / d.mass b) ^ (1 / 3 : ℝ)) hθ0 x hx3
    beta_reduce at h2
    rw [mix_w4, mix_w43 hc]
    set W := ∑ a, ‖(d.C *ᵥ x) a‖ ^ 4 / d.mass a with hW
    set N := ∑ a, d.mass a * ((‖x a‖ ^ 2 / d.mass a) ^ (1 / 3 : ℝ)) ^ 2 with hN
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
    have hR : 0 ≤ 4 * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ) * N ^ (3 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hε _)) (Real.rpow_nonneg hN0 _)
    refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) hR ?_
    have hs : Real.sqrt d.m ^ 12 = d.m ^ 6 := by
      rw [show 12 = 2 * 6 by rfl, pow_mul, Real.sq_sqrt hm.le]
    have e : (4 * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ) * N ^ (3 / 4 : ℝ)) ^ 12 =
        4 ^ 12 * (d.m ^ 4 * d.J 0 ^ 2 * N ^ 9) := by
      rw [mul_pow, mul_pow, mul_pow, hs, mix_rpow_pow hε _ 12 2 (by norm_num),
        mix_rpow_pow hN0 _ 12 9 (by norm_num)]
      field_simp
    have hp : 0 ≤ d.m ^ 4 * d.J 0 ^ 2 * N ^ 9 := by positivity
    rw [e, mix_rpow_pow hW0 _ 12 3 (by norm_num)]
    calc W ^ 3 ≤ 18432 * d.m ^ 4 * d.J 0 ^ 2 * N ^ 9 := h2
      _ = 18432 * (d.m ^ 4 * d.J 0 ^ 2 * N ^ 9) := by ring
      _ ≤ 4 ^ 12 * (d.m ^ 4 * d.J 0 ^ 2 * N ^ 9) := mul_le_mul_of_nonneg_right (by norm_num) hp

end Anderson2D.Evol
