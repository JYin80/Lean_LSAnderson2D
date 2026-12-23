module

public import Anderson2D.Flow.RootField
public import Anderson2D.Flow.White

/-!
# Noise coefficients and generator of the root field

The noise coefficient `n_j F = √β ∂_{Z_j} F` and the generator
`𝓛F = ∂_s F + (β/2) ∑_j ∂²_{Z_j Z_j} F` along the flow `Z(s)`, `β = γe^{−s}`, and their values
on the root field, on `log y_a`, on `c_a` and on `C_ab` (the response equations (5.12)–(5.13)).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D.Grid

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- The noise coefficient `n_j F = √β ∂_{Z_j} F` at the state `p = (Z, s)`. -/
def noiseCoef (γ : ℝ) (F : (Site l → ℝ) × ℝ → ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) : ℂ :=
  (Real.sqrt (remVar γ p.2) : ℂ) * fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1)

/-- The generator `𝓛F = ∂_s F + (β/2) ∑_j ∂²_{Z_j Z_j} F` at the state `p = (Z, s)`. -/
def gen (γ : ℝ) (F : (Site l → ℝ) × ℝ → ℂ) (p : (Site l → ℝ) × ℝ) : ℂ :=
  deriv (fun s => F (p.1, s)) p.2 + ((remVar γ p.2 / 2 : ℝ) : ℂ) *
    ∑ j, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1)

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem gen_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem gen_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := gen_jet_deriv h
  obtain ⟨b1, b2⟩ := gen_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- Jets of functions that agree near `0` agree. -/
private theorem gen_jet_congr {g h : ℝ → 𝕂} {d₁ d₂ : 𝕂} (hj : Jet2 g d₁ d₂)
    (he : g =ᶠ[𝓝 0] h) : Jet2 h d₁ d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := hj
  refine ⟨g', ?_, h0, h2⟩
  filter_upwards [hev, he.eventuallyEq_nhds] with t ht hte
  exact ht.congr_of_eventuallyEq hte.symm

/-- The jet of a constant. -/
private theorem gen_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a product. -/
private theorem gen_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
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
private theorem gen_jet_mul' {f g : ℝ → 𝕂} {f₀ g₀ f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) (hf0 : f 0 = f₀) (hg0 : g 0 = g₀) :
    Jet2 (fun t => f t * g t) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * (f₁ * g₁) + f₀ * g₂) := by
  subst hf0 hg0
  exact gen_jet_mul hf hg

/-- The jet of `c • f` for a real constant `c`. -/
private theorem gen_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := gen_jet_mul (gen_jet_const c) hf
  simpa using this

/-- The jet of a composition with a scalar function whose derivative is differentiable at the
point. -/
private theorem gen_jet_comp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) {φ φ' : ℝ → ℝ} {φ₂ : ℝ}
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
private theorem gen_jet_ofReal {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => ((f t : ℝ) : ℂ)) (f₁ : ℂ) (f₂ : ℂ) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => ((f' t : ℝ) : ℂ), ?_, by beta_reduce; rw [hf0], hf2.ofReal_comp⟩
  filter_upwards [hfe] with t h1
  exact h1.ofReal_comp

/-- The jet of the imaginary part. -/
private theorem gen_jet_im {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => (f t).im) f₁.im f₂.im := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  have him : ∀ {g : ℝ → ℂ} {g₁ : ℂ} {t : ℝ}, HasDerivAt g g₁ t →
      HasDerivAt (fun t => (g t).im) g₁.im t := fun {g g₁ t} h => by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t => (f' t).im, ?_, by beta_reduce; rw [hf0], him hf2⟩
  filter_upwards [hfe] with t h1
  exact him h1

/-- The values of a jet may be rewritten. -/
private theorem gen_jet_val {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂) (h₁ : d₁ = e₁)
    (h₂ : d₂ = e₂) : Jet2 g e₁ e₂ := by
  subst h₁ h₂
  exact h

/-- The jet of the logarithm of a positive function. -/
private theorem gen_jet_log {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.log (f t)) (f₁ / f 0) (f₂ / f 0 - f₁ ^ 2 / f 0 ^ 2) := by
  have hφ : ∀ᶠ x in 𝓝 (f 0), HasDerivAt Real.log (x⁻¹) x :=
    (lt_mem_nhds h0).mono fun x hx => Real.hasDerivAt_log hx.ne'
  have hφ' : HasDerivAt (fun x : ℝ => x⁻¹) (-(f 0 ^ 2)⁻¹) (f 0) := hasDerivAt_inv h0.ne'
  refine gen_jet_val (gen_jet_comp hf hφ hφ') ?_ ?_
  · field_simp
  · field_simp
    ring

/-- The jet of the exponential. -/
private theorem gen_jet_exp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => Real.exp (f t)) (Real.exp (f 0) * f₁)
      (Real.exp (f 0) * f₁ * f₁ + Real.exp (f 0) * f₂) :=
  gen_jet_comp hf (Eventually.of_forall fun x => Real.hasDerivAt_exp x) (Real.hasDerivAt_exp _)

/-- Near a positive point the square root is `exp (log x / 2)`. -/
private theorem gen_sqrt_eq {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- The jet of the square root of a positive function. -/
private theorem gen_jet_sqrt {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.sqrt (f t)) (Real.sqrt (f 0) * (f₁ / (2 * f 0)))
      (Real.sqrt (f 0) * (f₂ / (2 * f 0) - f₁ ^ 2 / (4 * f 0 ^ 2))) := by
  have hc : ContinuousAt f 0 := by
    obtain ⟨f', hfe, -, -⟩ := hf
    exact hfe.self_of_nhds.continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := hc.eventually (lt_mem_nhds h0)
  have hj := gen_jet_exp (gen_jet_const_mul (1 / 2 : ℝ) (gen_jet_log hf h0))
  have he : (fun t => Real.exp (1 / 2 * Real.log (f t))) =ᶠ[𝓝 0] fun t => Real.sqrt (f t) :=
    hpos.mono fun t ht => by
      beta_reduce
      rw [gen_sqrt_eq ht]
      ring_nf
  have h2 : Real.exp (1 / 2 * Real.log (f 0)) = Real.sqrt (f 0) := by
    rw [gen_sqrt_eq h0]
    ring_nf
  refine gen_jet_val (gen_jet_congr hj he) ?_ ?_
  · simp only [h2]
    field_simp
  · simp only [h2]
    field_simp
    ring

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem gen_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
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
private theorem gen_inv_hasDerivAt (A : Matrix (Site l) (Site l) ℂ) {w : ℝ → Site l → ℂ}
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

/-! ### The root field along the coordinate directions -/

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem gen_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The hopping matrix is Hermitian. -/
private theorem gen_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
theorem gen_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  gen_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
theorem gen_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
  intro x z
  rw [respHam, Matrix.add_apply, Complex.add_im]
  have h1 : (hopping l x z).im = 0 := by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [h1, h2, add_zero]

/-- At a state of `𝒰` the root field is a gapped positive root. -/
theorem gen_root {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) :
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) (rootField E γ p) ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateG E γ p) (remVar γ p.2)) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq hν hγ).2
  refine ⟨he ▸ hν.1, q, hν.2.1, hν.2.2.1, ?_⟩
  unfold stateG
  rw [he]
  exact hν.2.2.2

/-- The resolvent of a state through the pencil. -/
private theorem gen_stateG (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    stateG E γ p = ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField E γ p x))⁻¹ := by
  rw [stateG, gen_pencil]

/-- On `𝒰` the root field is the diagonal of the resolvent. -/
private theorem gen_diag {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (x : Site l) : rootField E γ p x = stateG E γ p x x :=
  (gen_root hγ hp).1.2.1 x

/-- The entries of the root field are smooth at a state of `𝒰`. -/
theorem gen_smooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => rootField E γ p' x) p := by
  obtain ⟨ho, hs, -⟩ := rootField_smooth (l := l) E γ hγ
  exact (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) x).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem gen_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Entry of a product through a diagonal. -/
private theorem gen_mdm_apply (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ x, M a x * w x * N x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The second derivative of `G` along a curve, from the product rule. -/
private theorem gen_second (G : Matrix (Site l) (Site l) ℂ) (W V : Site l → ℂ) (a b : Site l) :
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
private theorem gen_jet_G {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => rootField E γ (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) (a b : Site l) :
    Jet2 (fun t : ℝ => stateG E γ (p.1 + t • Pi.single j (1 : ℝ), p.2) a b)
      (-∑ x, stateG E γ p a x *
        (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) * stateG E γ p x b)
      (2 * (∑ x, ∑ y, stateG E γ p a x *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          stateG E γ p x y *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          stateG E γ p y b) +
        ∑ x, stateG E γ p a x * ((remVar γ p.2 : ℂ) * n₂ x) * stateG E γ p x b) := by
  set β := remVar γ p.2 with hβdef
  set e : Site l → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site l → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := stateG E γ p with hGdef
  set W : Site l → ℂ := fun x => ((e x : ℝ) : ℂ) - (β : ℂ) * n₁ x with hW
  choose g' hev h0 h2 using hn
  have hc0 : c 0 = p := by simp [c]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ rootDomain E γ := by
    have hcc : ContinuousAt c 0 := by fun_prop
    have ht : Tendsto c (𝓝 0) (𝓝 p) := by
      have := hcc.tendsto
      rwa [hc0] at this
    exact ht.eventually ((rootField_smooth (l := l) E γ hγ).1.mem_nhds hp)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, HasDerivAt (fun t => rootField E γ (c t) x) (g' x t) t :=
    eventually_all.2 hev
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) - (β : ℂ) * rootField E γ (c t) x
    with hw
  have hGw : ∀ t, stateG E γ (c t) = (A + diagonal (w t))⁻¹ := fun t => gen_stateG E γ (c t)
  set Wt : ℝ → Site l → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, HasDerivAt (fun t => stateG E γ (c t) a b)
      (-∑ x, stateG E γ (c t) a x * Wt t x * stateG E γ (c t) x b) t := by
    filter_upwards [hmem, hall] with t hm hd
    intro a b
    have hwd : ∀ x, HasDerivAt (fun t => w t x) (Wt t x) t := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
        simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
      have h1' : HasDerivAt (fun t : ℝ => (((c t).1 x : ℝ) : ℂ)) ((e x : ℝ) : ℂ) t := by
        simpa [c] using h1.ofReal_comp
      exact h1'.sub ((hd x).const_mul (β : ℂ))
    have hdet : IsUnit (A + diagonal (w t)).det := by
      have := (gen_root hγ hm).1.1
      rwa [gen_pencil] at this
    have := gen_inv_hasDerivAt A hwd hdet a b
    rw [gen_mdm_apply] at this
    simp only [hGw]
    exact this
  have hG0 : ∀ a b, HasDerivAt (fun t => stateG E γ (c t) a b)
      (-∑ x, G a x * W x * G x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, stateG E γ (c t) a x * Wt t x * stateG E γ (c t) x b,
    hGd.mono fun t ht => ht a b, ?_, ?_⟩
  · simp [hc0, hWt, h0, G]
  · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      ((hG0 a x).mul (hW0 x)).mul (hG0 x b)).neg
    convert hs using 1
    have hWt0 : Wt 0 = W := funext fun i => by simp [hWt, hW, h0]
    simp only [hc0, Pi.mul_apply, hWt0, ← hGdef]
    exact (gen_second G W (fun x => (β : ℂ) * n₂ x) a b).symm

/-- Near `t = 0` the line `(Z + t e_j, s)` stays in `𝒰`. -/
private theorem gen_line_mem {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (v : Site l → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ rootDomain E γ := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually ((rootField_smooth (l := l) E γ hγ).1.mem_nhds hp)

/-- Along `Z_j`, the first two derivatives of the root field solve the differentiated root
equation. -/
private theorem gen_Z_eqs {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => rootField E γ (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) :
    (∀ a, n₁ a = -∑ x, stateG E γ p a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        stateG E γ p x a) ∧
    (∀ a, n₂ a = 2 * (∑ x, ∑ y, stateG E γ p a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          stateG E γ p x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          stateG E γ p y a) +
        ∑ x, stateG E γ p a x * ((remVar γ p.2 : ℂ) * n₂ x) * stateG E γ p x a) := by
  have h : ∀ a, _ := fun a => by
    have hG := gen_jet_G hγ hp j hn a a
    have he : (fun t : ℝ => stateG E γ (p.1 + t • Pi.single j (1 : ℝ), p.2) a a) =ᶠ[𝓝 0]
        fun t => rootField E γ (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
      (gen_line_mem hγ hp _).mono fun t ht => (gen_diag hγ ht a).symm
    exact gen_jet_unique (gen_jet_congr hG he) (hn a)
  exact ⟨fun a => (h a).1.symm, fun a => (h a).2.symm⟩

/-- Along `s`, the derivative of the resolvent, and the differentiated root equation. -/
private theorem gen_s_eqs {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) {ns : Site l → ℂ}
    (hns : ∀ x, HasDerivAt (fun s => rootField E γ (p.1, s) x) (ns x) p.2) :
    (∀ a b, HasDerivAt (fun s => stateG E γ (p.1, s) a b)
      (-∑ x, stateG E γ p a x * ((remVar γ p.2 : ℂ) * rootField E γ p x -
        (remVar γ p.2 : ℂ) * ns x) * stateG E γ p x b) p.2) ∧
    (∀ a, ns a = -∑ x, stateG E γ p a x * ((remVar γ p.2 : ℂ) * rootField E γ p x -
        (remVar γ p.2 : ℂ) * ns x) * stateG E γ p x a) := by
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun s x => ((p.1 x : ℝ) : ℂ) -
    (remVar γ s : ℂ) * rootField E γ (p.1, s) x with hw
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  have hwd : ∀ x, HasDerivAt (fun s => w s x) ((remVar γ p.2 : ℂ) * rootField E γ p x -
      (remVar γ p.2 : ℂ) * ns x) p.2 := fun x => by
    have := (hr.ofReal_comp.mul (hns x)).const_sub ((p.1 x : ℝ) : ℂ)
    convert this using 1
    simp only [Prod.mk.eta]
    push_cast
    ring
  have hdet : IsUnit (A + diagonal (w p.2)).det := by
    have := (gen_root hγ hp).1.1
    rwa [gen_pencil] at this
  have hG : ∀ a b, HasDerivAt (fun s => stateG E γ (p.1, s) a b)
      (-∑ x, stateG E γ p a x * ((remVar γ p.2 : ℂ) * rootField E γ p x -
        (remVar γ p.2 : ℂ) * ns x) * stateG E γ p x b) p.2 := fun a b => by
    have := gen_inv_hasDerivAt A hwd hdet a b
    rw [gen_mdm_apply] at this
    have hfun : (fun s => stateG E γ (p.1, s) a b) = fun s => (A + diagonal (w s))⁻¹ a b :=
      funext fun s => by rw [gen_stateG]
    rw [hfun]
    convert this using 4
    all_goals rw [gen_stateG]
  refine ⟨hG, fun a => ?_⟩
  have hmem : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ rootDomain E γ := by
    have hcc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact hcc.tendsto.eventually ((rootField_smooth (l := l) E γ hγ).1.mem_nhds hp)
  have he : (fun s => stateG E γ (p.1, s) a a) =ᶠ[𝓝 p.2] fun s => rootField E γ (p.1, s) a :=
    hmem.mono fun s hs => (gen_diag hγ hs a).symm
  exact ((hG a a).congr_of_eventuallyEq he.symm).unique (hns a) |>.symm

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are smooth at a state of `𝒰`. -/
theorem gen_stateG_smooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => stateG E γ p' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * rootField E γ p' x with hw
  obtain ⟨ho, hs, -⟩ := rootField_smooth (l := l) E γ hγ
  have hν : ContDiffAt ℝ 2 (rootField E γ) p :=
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
    have := (gen_root hγ hp).1.1
    rw [gen_pencil] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => stateG E γ p' a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, gen_stateG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The square root is smooth at a positive point. -/
private theorem gen_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => gen_sqrt_eq hy)

omit [NeZero l] in
/-- The derivative of the square root of a positive function. -/
private theorem gen_hasDeriv_sqrt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h0 : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (Real.sqrt (f x) * (f' / (2 * f x))) x := by
  have h1 := ((hf.log h0.ne').div_const 2).exp
  have he : (fun t => Real.sqrt (f t)) =ᶠ[𝓝 x] fun t => Real.exp (Real.log (f t) / 2) :=
    (hf.continuousAt.eventually (lt_mem_nhds h0)).mono fun t ht => gen_sqrt_eq ht
  refine (h1.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← gen_sqrt_eq h0]
  field_simp

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
private theorem gen_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp

/-! ### Algebra of the frozen state -/

/-- `𝔪 c_a = β y_a²`. -/
private theorem gen_mmass (d : RespData l) (hm : 0 < d.m) (a : Site l) :
    d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `√β e_j = β y Z(j)` entrywise. -/
private theorem gen_e_Zdir (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (j x : Site l) :
    (Real.sqrt d.β : ℂ) * (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) =
      (d.β : ℂ) * (d.y x : ℂ) * d.Zdir j x := by
  by_cases h : x = j
  · subst h
    have hs : 0 < Real.sqrt d.β := Real.sqrt_pos.mpr hβ
    have hyx := hy x
    simp only [RespData.Zdir, ite_true, Pi.single_eq_same]
    rw [gen_mmass d hm, Real.sqrt_mul hβ.le, Real.sqrt_sq hyx.le]
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have h1 : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h2 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyx.ne'
    push_cast
    field_simp
    linear_combination hsq
  · simp [RespData.Zdir, h]

/-- The first-order equation in the form `n = −G_{·j}² + Q n`. -/
private theorem gen_first_Q (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b) (j : Site l)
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
private theorem gen_alg_u (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a : Site l) : (Real.sqrt d.β : ℂ) * n a = (d.y a : ℂ) * d.u j a := by
  have hn : ∀ a, n a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := fun a => by
    rw [← gen_first_Q d hsym j n a]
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
    have hZj := gen_e_Zdir d hm hβ hy j j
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
private theorem gen_C_apply (d : RespData l) (a b : Site l) :
    d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) := rfl

/-- The entries of `CBC`. -/
private theorem gen_CBC (d : RespData l) (a b : Site l) :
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
private theorem gen_ZZ (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGν : ∀ a, d.G a a = d.ν a) (j a b : Site l) :
    ∑ x, ∑ y, d.C a x * d.C x y * d.C y b * (d.Zdir j x * d.Zdir j y) =
      d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hZ0 : ∀ x, x ≠ j → d.Zdir j x = 0 := fun x h => by simp [RespData.Zdir, h]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hZ0 x hx]) (by simp)]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hZ0 y hy]) (by simp)]
  have hZj := gen_e_Zdir d hm hβ hy j j
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y j) : ℂ) = (d.y j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy j).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyj : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hCjj : d.C j j = (d.β : ℂ) * (d.y j : ℂ) * d.ν j := by
    rw [gen_C_apply, hGν, ← hσ]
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
private theorem gen_W_X (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (x : Site l) :
    (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x =
      (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * (d.Zdir j x - d.u j x) := by
  have hu := gen_alg_u d hm hβ hy hsym hdet j h1 x
  have he := gen_e_Zdir d hm hβ hy j x
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  refine mul_left_cancel₀ hs0 ?_
  linear_combination he - (d.β : ℂ) * hu - (d.y x : ℂ) * (d.Zdir j x - d.u j x) * hs

/-- The second-order term in `C`-form:
`β √y_a (β ∑_j G[W_j]G[W_j]G)_ab √y_b = (CBC)_ab + ∑_j C_aj (ν_j/y_j) C_jb`. -/
private theorem gen_alg_K (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  have hW := fun j => gen_W_X d hm hβ hy hsym hdet j (h1 j)
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [gen_CBC]
  simp_rw [← gen_ZZ d hm hβ hy hGν]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hW j x, hW j y]
  simp only [gen_C_apply]
  rw [← hσ x, ← hσ y, ← hs]
  ring

/-- The drift of the root field: `∂_s ν_a + (β/2) ∑_j ∂²_j ν_a = y_a v_a`. -/
private theorem gen_alg_v (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
    have hk := gen_alg_K d hm hβ hy hsym hdet hGν h1 a a
    have e : ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j a =
        (d.β : ℂ) * (d.y a : ℂ) * ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [gen_C_apply]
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
    rw [gen_mmass d hm]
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
private theorem gen_xi (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

/-- The noise of the resolvent in `C`-form: `√β β √y_a (n_j G)_ab √y_b = N(j)_ab`. -/
private theorem gen_alg_N (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  rw [RespData.Nxi, Matrix.neg_apply, gen_mdm_apply, gen_xi d hdet]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [gen_W_X d hm hβ hy hsym hdet j h1 x]
  simp only [gen_C_apply, Pi.sub_apply]
  rw [← hσ x, ← hs]
  ring

/-- The drift of the resolvent in `C`-form: `β √y_a (𝓛G)_ab √y_b = (C𝒱C)_ab`. -/
private theorem gen_alg_V (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  have hv := gen_alg_v d hm hβ hy hsym hdet hGν h1 h2 hs
  have hK := gen_alg_K d hm hβ hy hsym hdet hGν h1 a b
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
    simp only [gen_C_apply]
    have := hyc x
    field_simp
    rw [← hσ x]
    ring
  have eB : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) *
      (∑ x, d.G a x * ((d.β : ℂ) * ((d.y x : ℂ) * d.v x)) * d.G x b) * (Real.sqrt (d.y b) : ℂ) =
      (d.C * diagonal d.v * d.C) a b := by
    rw [gen_mdm_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [gen_C_apply]
    rw [← hσ x]
    ring
  rw [hin, hVc]
  linear_combination -eA + eB + hK

/-- The frozen data of a state of `𝒰`: `𝔪, β > 0`, `y > 0`, `G` symmetric, `I − 𝒬` invertible,
`G_aa = ν_a`. -/
private theorem gen_data {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) :
    0 < (stateData E γ p).m ∧ 0 < (stateData E γ p).β ∧ (∀ a, 0 < (stateData E γ p).y a) ∧
      (∀ a b, (stateData E γ p).G b a = (stateData E γ p).G a b) ∧
      IsUnit (1 - (stateData E γ p).Qd).det ∧
      (∀ a, (stateData E γ p).G a a = (stateData E γ p).ν a) := by
  obtain ⟨hroot, q, hq0, hq1, hgap⟩ := gen_root hγ hp
  have hm : 0 < (stateData E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData E γ p).β := mul_pos hγ (Real.exp_pos _)
  have hM := resp_markov (gen_herm p.1) (gen_real p.1) (stateData E γ p) hm hβ hroot rfl ⟨hq0, hq1⟩
    hgap
  exact ⟨hm, hβ, hroot.2.2,
    fun a b => root_resolvent_symm (gen_herm p.1) (gen_real p.1) hroot.1 a b,
    hM.2.2.2.2.2.2.2.2.1, fun a => (hroot.2.1 a).symm⟩

/-- The jets of the root field along `Z_j`. -/
private theorem gen_jet_nu {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j x : Site l) :
    Jet2 (fun t : ℝ => rootField E γ (p.1 + t • Pi.single j (1 : ℝ), p.2) x)
      (fderiv ℝ (fun Z => rootField E γ (Z, p.2) x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) :=
  gen_jet_line (gen_slice (gen_smooth hγ hp x)) _

/-- The derivative of the root field in `s`. -/
private theorem gen_hasDeriv_s {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (x : Site l) :
    HasDerivAt (fun s => rootField E γ (p.1, s) x)
      (deriv (fun s => rootField E γ (p.1, s) x) p.2) p.2 := by
  have h := (gen_smooth hγ hp x).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by norm_num)).hasDerivAt

/-- (5.12) in generator form: `n_j ν_a/y_a = u(j)_a`, `𝓛ν_a/y_a = (𝒮g)_a`. -/
theorem rootField_response {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j a : Site l) :
    noiseCoef γ (fun p' => rootField E γ p' a) p j =
        ((stateData E γ p).y a : ℂ) * (stateData E γ p).u j a ∧
      gen γ (fun p' => rootField E γ p' a) p =
        ((stateData E γ p).y a : ℂ) * (stateData E γ p).v a := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := gen_data hγ hp
  have hZ := fun j => gen_Z_eqs hγ hp j (gen_jet_nu hγ hp j)
  have hS := gen_s_eqs hγ hp (gen_hasDeriv_s hγ hp)
  exact ⟨gen_alg_u _ hm hβ hy hsym hdet j (hZ j).1 a,
    gen_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a⟩

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem gen_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  gen_jet_unique (gen_jet_line (gen_slice hF) _) h

/-- The imaginary part of the root field along `Z_j`. -/
private theorem gen_jet_y {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j a : Site l) :
    Jet2 (fun t : ℝ => (rootField E γ (p.1 + t • Pi.single j (1 : ℝ), p.2) a).im)
      (fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single j 1)).im
      (iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) a) p.1 (fun _ => Pi.single j 1)).im :=
  gen_jet_im (gen_jet_nu hγ hp j a)

/-- The value at `0` of `y_a` along `Z_j`. -/
private theorem gen_y0 {E γ : ℝ} {p : (Site l → ℝ) × ℝ} (j a : Site l) :
    (rootField E γ (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) a).im = (stateData E γ p).y a := by
  rw [gen_line0]
  rfl

/-- The derivative of `y_a` in `s`. -/
private theorem gen_hasDeriv_y {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a : Site l) :
    HasDerivAt (fun s => (rootField E γ (p.1, s) a).im)
      (deriv (fun s => rootField E γ (p.1, s) a) p.2).im p.2 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 (gen_hasDeriv_s hγ hp a)

/-- `y_a` is smooth at a state of `𝒰`. -/
theorem gen_y_smooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (rootField E γ p' a).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (gen_smooth hγ hp a)

/-- (5.13), scalar laws: `log y_a` and `c_a`. -/
theorem logY_response {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (j a : Site l) :
    noiseCoef γ (fun p' => ((Real.log (rootField E γ p' a).im : ℝ) : ℂ)) p j =
        (((stateData E γ p).u j a).im : ℂ) ∧
      gen γ (fun p' => ((Real.log (rootField E γ p' a).im : ℝ) : ℂ)) p =
        ((((stateData E γ p).v a).im - (∑ i, ((stateData E γ p).u i a).im ^ 2) / 2 : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (((stateData E γ p').mass a : ℝ) : ℂ)) p j =
        (((stateData E γ p).mass a * (2 * ((stateData E γ p).u j a).im) : ℝ) : ℂ) ∧
      gen γ (fun p' => (((stateData E γ p').mass a : ℝ) : ℂ)) p =
        (((stateData E γ p).mass a * (-1 + 2 * ((stateData E γ p).v a).im +
          ∑ i, ((stateData E γ p).u i a).im ^ 2) : ℝ) : ℂ) := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := gen_data hγ hp
  set d := stateData E γ p with hd
  have hZ := fun j => gen_Z_eqs hγ hp j (gen_jet_nu hγ hp j)
  have hS := gen_s_eqs hγ hp (gen_hasDeriv_s hγ hp)
  -- the response identities, imaginary parts
  have hu : ∀ i, Real.sqrt d.β *
      (fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single i 1)).im =
      d.y a * (d.u i a).im := fun i => by
    have := congrArg Complex.im (gen_alg_u _ hm hβ hy hsym hdet i (hZ i).1 a)
    simpa [Complex.mul_im] using this
  have hv : (deriv (fun s => rootField E γ (p.1, s) a) p.2).im + d.β / 2 *
      ∑ i, (iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) a) p.1
        (fun _ => Pi.single i 1)).im = d.y a * (d.v a).im := by
    have := congrArg Complex.im
      (gen_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a)
    simpa [Complex.mul_im, Complex.im_sum] using this
  have hsq : ∀ i, d.β * (fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2 =
      d.y a ^ 2 * (d.u i a).im ^ 2 := fun i => by
    rw [← Real.sq_sqrt hβ.le, ← mul_pow, hu i, mul_pow]
  have hya : 0 < d.y a := hy a
  have hya' : d.y a ≠ 0 := hya.ne'
  -- `log y_a`
  have hl : ContDiffAt ℝ 2 (fun p' => Real.log (rootField E γ p' a).im) p :=
    (gen_y_smooth hγ hp a).log hya'
  have hFl : ContDiffAt ℝ 2 (fun p' => ((Real.log (rootField E γ p' a).im : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hl
  have hJl := fun i => gen_jet_vals hFl i
    (gen_jet_ofReal (gen_jet_log (gen_jet_y hγ hp i a) (by rw [gen_y0]; exact hya)))
  simp only [gen_y0, ← hd] at hJl
  have hDl : HasDerivAt (fun s => ((Real.log (rootField E γ (p.1, s) a).im : ℝ) : ℂ))
      ((((deriv (fun s => rootField E γ (p.1, s) a) p.2).im / d.y a : ℝ) : ℂ)) p.2 :=
    ((gen_hasDeriv_y hγ hp a).log hya').ofReal_comp
  -- `c_a = h y_a²`
  have hmass : ∀ p' : (Site l → ℝ) × ℝ, ((stateData E γ p').mass a : ℝ) =
      remVar γ p'.2 / (1 / γ) * ((rootField E γ p' a).im * (rootField E γ p' a).im) := fun p' => by
    simp only [stateData, RespData.mass, RespData.h, RespData.y, sq]
  have hFm' : (fun p' => (((stateData E γ p').mass a : ℝ) : ℂ)) = fun p' =>
      ((remVar γ p'.2 / (1 / γ) * ((rootField E γ p' a).im * (rootField E γ p' a).im) : ℝ) : ℂ) :=
    funext fun p' => by rw [hmass]
  have hFm : ContDiffAt ℝ 2 (fun p' =>
      ((remVar γ p'.2 / (1 / γ) * ((rootField E γ p' a).im * (rootField E γ p' a).im) : ℝ) :
        ℂ)) p := by
    have hr : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) :=
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).div_const _
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (hr.contDiffAt.mul ((gen_y_smooth hγ hp a).mul (gen_y_smooth hγ hp a)))
  have hJm := fun i => gen_jet_vals hFm i
    (gen_jet_ofReal (gen_jet_const_mul (remVar γ p.2 / (1 / γ))
      (gen_jet_mul' (gen_jet_y hγ hp i a) (gen_jet_y hγ hp i a) (gen_y0 i a) (gen_y0 i a))))
  simp only [← hd] at hJm
  have hr : HasDerivAt (fun s => remVar γ s / (1 / γ)) (-remVar γ p.2 / (1 / γ)) p.2 := by
    have := (((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ).div_const
      (1 / γ)
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  have hDm := (hr.mul ((gen_hasDeriv_y hγ hp a).mul (gen_hasDeriv_y hγ hp a))).ofReal_comp
  have hβd : d.β = remVar γ p.2 := rfl
  have hh : d.β / (1 / γ) * (d.y a * d.y a) = d.mass a := (hmass p).symm
  have hyd : (rootField E γ p a).im = d.y a := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [noiseCoef, (hJl j).1]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← mul_div_assoc, div_eq_iff hya', ← hβd, hu j]
    ring
  · simp only [gen, hDl.deriv, fun i => (hJl i).2]
    rw [← hβd]
    have e : ∑ i, ((fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2 /
        d.y a ^ 2) = (∑ i, (d.u i a).im ^ 2) / d.β := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
      linear_combination hsq i
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [Finset.sum_sub_distrib, e, ← Finset.sum_div]
    have hβ' : d.β ≠ 0 := hβ.ne'
    field_simp
    linear_combination 2 * hv
  · simp only [noiseCoef, hmass, (hJm j).1]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← hh, ← hβd]
    linear_combination (2 * (d.β / (1 / γ)) * d.y a) * hu j
  · have hDm' : HasDerivAt (fun s => ((remVar γ (p.1, s).2 / (1 / γ) *
        ((rootField E γ (p.1, s) a).im * (rootField E γ (p.1, s) a).im) : ℝ) : ℂ)) _ p.2 := hDm
    simp only [gen, hmass, hDm'.deriv, fun i => (hJm i).2]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    simp only [Pi.mul_apply, Prod.mk.eta, hyd, ← hβd]
    have e2 : ∑ i, d.β / (1 / γ) * ((iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) a) p.1
          (fun _ => Pi.single i 1)).im * d.y a +
        2 * ((fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single i 1)).im *
          (fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single i 1)).im) +
        d.y a * (iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) a) p.1
          (fun _ => Pi.single i 1)).im) =
        d.β / (1 / γ) * (2 * d.y a * (∑ i, (iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) a)
          p.1 (fun _ => Pi.single i 1)).im) +
          2 * ∑ i, (fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : d.β * ∑ i, (fderiv ℝ (fun Z => rootField E γ (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2 =
        d.y a ^ 2 * ∑ i, (d.u i a).im ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hsq i
    rw [e2, ← hh]
    linear_combination (2 * (d.β / (1 / γ)) * d.y a) * hv + d.β / (1 / γ) * e3

/-- The product rule for the noise coefficient and the generator:
`n_j(FG) = n_j F·G + F·n_j G` and `𝓛(FG) = 𝓛F·G + F·𝓛G + ∑_j n_j F·n_j G`. -/
theorem gen_prod_rule {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' * G p') p j =
      noiseCoef γ F p j * G p + F p * noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' * G p') p =
      gen γ F p * G p + F p * gen γ G p + ∑ j, noiseCoef γ F p j * noiseCoef γ G p j := by
  have hFG : ContDiffAt ℝ 2 (fun p' => F p' * G p') p := hF.mul hG
  have hv := fun j => gen_jet_vals hFG j (gen_jet_mul' (gen_jet_line (gen_slice hF) (Pi.single j 1))
    (gen_jet_line (gen_slice hG) (Pi.single j 1)) (by rw [gen_line0]) (by rw [gen_line0]))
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

/-- The noise coefficients and the generator of an entry of the resolvent. -/
theorem gen_G_vals {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => stateG E γ p' a b) p i = (Real.sqrt (remVar γ p.2) : ℂ) *
      -∑ x, stateG E γ p a x * ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => rootField E γ (Z, p.2) x) p.1 (Pi.single i 1)) *
        stateG E γ p x b) ∧
    gen γ (fun p' => stateG E γ p' a b) p =
      -(∑ x, stateG E γ p a x * ((remVar γ p.2 : ℂ) * rootField E γ p x -
        (remVar γ p.2 : ℂ) * deriv (fun s => rootField E γ (p.1, s) x) p.2) * stateG E γ p x b) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, stateG E γ p a x *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => rootField E γ (Z, p.2) x) p.1 (Pi.single i 1)) *
          stateG E γ p x y *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => rootField E γ (Z, p.2) y) p.1 (Pi.single i 1)) *
          stateG E γ p y b) +
        ∑ x, stateG E γ p a x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) *
          stateG E γ p x b) := by
  have h := fun i => gen_jet_vals (gen_stateG_smooth hγ hp a b) i
    (gen_jet_G hγ hp i (gen_jet_nu hγ hp i) a b)
  refine ⟨fun i => by simp only [noiseCoef, (h i).1], ?_⟩
  simp only [gen, ((gen_s_eqs hγ hp (gen_hasDeriv_s hγ hp)).1 a b).deriv, fun i => (h i).2]

/-- The final collection of terms in the drift of `C_ab`. -/
private theorem gen_C_alg (β σa σb G LG sβ va vb : ℂ) (ra rb X : Site l → ℂ) :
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

/-- (5.13), first line: noise and drift of `C_ab`. -/
theorem C_response {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (j a b : Site l) :
    noiseCoef γ (fun p' => (stateData E γ p').C a b) p j =
        (stateData E γ p).Nxi j a b + ((((stateData E γ p).u j a).im +
          ((stateData E γ p).u j b).im) / 2 : ℝ) * (stateData E γ p).C a b ∧
      gen γ (fun p' => (stateData E γ p').C a b) p =
        -(stateData E γ p).C a b +
          ((stateData E γ p).C * (stateData E γ p).Vc * (stateData E γ p).C) a b +
          ((((stateData E γ p).v a).im + ((stateData E γ p).v b).im) / 2 -
            (∑ i, (((stateData E γ p).u i a).im - ((stateData E γ p).u i b).im) ^ 2) / 8 : ℝ) *
            (stateData E γ p).C a b +
          (∑ i, ((((stateData E γ p).u i a).im + ((stateData E γ p).u i b).im : ℝ) : ℂ) *
            (stateData E γ p).Nxi i a b) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := gen_data hγ hp
  set d := stateData E γ p with hd
  have hZ := fun j => gen_Z_eqs hγ hp j (gen_jet_nu hγ hp j)
  have hS := gen_s_eqs hγ hp (gen_hasDeriv_s hγ hp)
  have hβd : d.β = remVar γ p.2 := rfl
  have hu : ∀ i x, Real.sqrt d.β *
      (fderiv ℝ (fun Z => rootField E γ (Z, p.2) x) p.1 (Pi.single i 1)).im =
      d.y x * (d.u i x).im := fun i x => by
    have := congrArg Complex.im (gen_alg_u _ hm hβ hy hsym hdet i (hZ i).1 x)
    simpa [Complex.mul_im] using this
  have hv : ∀ x, (deriv (fun s => rootField E γ (p.1, s) x) p.2).im + d.β / 2 *
      ∑ i, (iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) x) p.1
        (fun _ => Pi.single i 1)).im = d.y x * (d.v x).im := fun x => by
    have := congrArg Complex.im
      (gen_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 x)
    simpa [Complex.mul_im, Complex.im_sum] using this
  have hsq : ∀ i x, d.β *
      (fderiv ℝ (fun Z => rootField E γ (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2 =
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
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (rootField E γ p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((gen_sqrt_smooth (hy x)).comp p (gen_y_smooth hγ hp x))
  have hNS : ∀ i x, noiseCoef γ (fun p' => ((Real.sqrt (rootField E γ p' x).im : ℝ) : ℂ)) p i =
      ((Real.sqrt (d.y x) * ((d.u i x).im / 2) : ℝ) : ℂ) := fun i x => by
    have h := gen_jet_vals (hSs x) i
      (gen_jet_ofReal (gen_jet_sqrt (gen_jet_y hγ hp i x) (by rw [gen_y0]; exact hy x)))
    simp only [gen_y0, ← hd] at h
    simp only [noiseCoef, h.1]
    rw [← Complex.ofReal_mul]
    congr 1
    have := hy x
    rw [← hβd]
    field_simp
    linear_combination hu i x
  have hLS : ∀ x, gen γ (fun p' => ((Real.sqrt (rootField E γ p' x).im : ℝ) : ℂ)) p =
      ((Real.sqrt (d.y x) * ((d.v x).im / 2 - (∑ i, (d.u i x).im ^ 2) / 8) : ℝ) : ℂ) :=
    fun x => by
    have h := fun i => gen_jet_vals (hSs x) i
      (gen_jet_ofReal (gen_jet_sqrt (gen_jet_y hγ hp i x) (by rw [gen_y0]; exact hy x)))
    simp only [gen_y0, ← hd] at h
    have hD := (gen_hasDeriv_sqrt (gen_hasDeriv_y hγ hp x) (hy x)).ofReal_comp
    simp only [gen, hD.deriv, fun i => (h i).2]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have hyd : (rootField E γ (p.1, p.2) x).im = d.y x := rfl
    have e3 : d.β * ∑ i, (fderiv ℝ (fun Z => rootField E γ (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2 =
        d.y x ^ 2 * ∑ i, (d.u i x).im ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hsq i x
    have hyx := (hy x).ne'
    rw [hyd, ← hβd, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    calc _ = Real.sqrt (d.y x) / (2 * d.y x) * ((deriv (fun s => rootField E γ (p.1, s) x) p.2).im +
          d.β / 2 * ∑ i, (iteratedFDeriv ℝ 2 (fun Z => rootField E γ (Z, p.2) x) p.1
            (fun _ => Pi.single i 1)).im) - Real.sqrt (d.y x) / (8 * d.y x ^ 2) *
          (d.β * ∑ i,
            (fderiv ℝ (fun Z => rootField E γ (Z, p.2) x) p.1 (Pi.single i 1)).im ^ 2) := by
          field_simp
          ring
      _ = Real.sqrt (d.y x) / (2 * d.y x) * (d.y x * (d.v x).im) - Real.sqrt (d.y x) /
          (8 * d.y x ^ 2) * (d.y x ^ 2 * ∑ i, (d.u i x).im ^ 2) := by rw [hv x, e3]
      _ = _ := by
          field_simp
  -- the factor `G_ab`
  have hGd : stateG E γ p = d.G := rfl
  have hya : ∀ x, (rootField E γ p x).im = d.y x := fun x => rfl
  have hNG := (gen_G_vals hγ hp a b).1
  have hLG := (gen_G_vals hγ hp a b).2
  have hN := fun i => gen_alg_N d hm hβ hy hsym hdet i (hZ i).1 a b
  have hV := gen_alg_V d hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a b
  -- the product rule
  have hGs := gen_stateG_smooth hγ hp a b
  have P1 := gen_prod_rule hγ hBs (hSs a)
  have P2 := gen_prod_rule hγ (hBs.mul (hSs a)) hGs
  have P3 := gen_prod_rule hγ ((hBs.mul (hSs a)).mul hGs) (hSs b)
  have hCfun : (fun p' => (stateData E γ p').C a b) = fun p' =>
      ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (rootField E γ p' a).im : ℝ) : ℂ) *
        stateG E γ p' a b * ((Real.sqrt (rootField E γ p' b).im : ℝ) : ℂ) := rfl
  rw [hCfun]
  refine ⟨?_, ?_⟩
  · rw [P3.1 j, P2.1 j, P1.1 j, hNB, hNS, hNS, hNG]
    simp only [hya, hGd, ← hβd]
    rw [← hN j, gen_C_apply]
    push_cast
    ring
  · rw [P3.2, P2.2, P1.2, hLB, hLS, hLS, hLG]
    simp only [P2.1, P1.1, hNB, hNS, hNG, hya, hGd, ← hβd]
    rw [← hV]
    simp only [← hN, gen_C_apply]
    push_cast
    exact gen_C_alg _ _ _ _ _ _ _ _ (fun x => ((d.u x a).im : ℂ)) (fun x => ((d.u x b).im : ℂ)) _

end Anderson2D.Flow
