module

public import Anderson2D.Warm.Inverse
public import Anderson2D.Flow.Spatial

/-!
# Displacement bounds on a branch

The drift and noise of the transition matrix `P` and of the Laplacian on a branch of positive
roots without gap, the displacement moments with a moving length, and the mass of long
transitions under an energy bound on cutoffs (§8.2).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Warm

section Objects

variable {l : ℕ} [NeZero l]

/-- The cutoff equal to one on the square of side `b` (in units `a_r`) at `o`, decreasing
linearly to zero at its triple (§8.2, "Mass of long transitions"). -/
def cutoff (ar b : ℝ) (o x : Site l) : ℝ :=
  min 1 (max 0 ((3 * b / 2 - (torusDist x o : ℝ) / ar) / b))

/-- The energy `½∑_{x,z} c_xP_xz|φ_x − φ_z|²`. -/
def pEnergy (d : RespData l) (φ : Site l → ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ z, d.mass x * d.P x z * (φ x - φ z) ^ 2

/-- The restricted transition `P'` of (8.7): endpoints in the ball of radius
`2nU` at `o`, lengths at least `U/n` (units `a_r`). -/
def restrictedP (d : RespData l) (ar U : ℝ) (n : ℕ) (o x z : Site l) : ℝ :=
  if (torusDist x o : ℝ) / ar ≤ 2 * n * U ∧ (torusDist z o : ℝ) / ar ≤ 2 * n * U ∧
      U / n ≤ (torusDist x z : ℝ) / ar then d.P x z else 0

end Objects

section BranchCalculus

variable {l : ℕ} [NeZero l]
variable {N E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}

open Filter Topology


open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem dg_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem dg_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := dg_jet_deriv h
  obtain ⟨b1, b2⟩ := dg_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- Jets of functions that agree near `0` agree. -/
private theorem dg_jet_congr {g h : ℝ → 𝕂} {d₁ d₂ : 𝕂} (hj : Jet2 g d₁ d₂)
    (he : g =ᶠ[𝓝 0] h) : Jet2 h d₁ d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := hj
  refine ⟨g', ?_, h0, h2⟩
  filter_upwards [hev, he.eventuallyEq_nhds] with t ht hte
  exact ht.congr_of_eventuallyEq hte.symm

/-- The jet of a constant. -/
private theorem dg_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a sum. -/
private theorem dg_jet_add {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) : Jet2 (fun t => f t + g t) (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, by beta_reduce; rw [hf0, hg0], hf2.add hg2⟩
  filter_upwards [hfe, hge] with t h1 h2
  exact h1.add h2

/-- The jet of a finite sum. -/
private theorem dg_jet_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂} {f₁ f₂ : ι → 𝕂}
    (hf : ∀ i, Jet2 (f i) (f₁ i) (f₂ i)) :
    Jet2 (fun t => ∑ i ∈ s, f i t) (s.sum f₁) (s.sum f₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dg_jet_const (0 : 𝕂)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact dg_jet_add (hf i) ih

/-- The jet of a product. -/
private theorem dg_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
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
private theorem dg_jet_mul' {f g : ℝ → 𝕂} {f₀ g₀ f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) (hf0 : f 0 = f₀) (hg0 : g 0 = g₀) :
    Jet2 (fun t => f t * g t) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * (f₁ * g₁) + f₀ * g₂) := by
  subst hf0 hg0
  exact dg_jet_mul hf hg

/-- The jet of `c • f` for a real constant `c`. -/
private theorem dg_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := dg_jet_mul (dg_jet_const c) hf
  simpa using this

/-- The jet of a composition with a scalar function whose derivative is differentiable at the
point. -/
private theorem dg_jet_comp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) {φ φ' : ℝ → ℝ} {φ₂ : ℝ}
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
private theorem dg_jet_ofReal {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => ((f t : ℝ) : ℂ)) (f₁ : ℂ) (f₂ : ℂ) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => ((f' t : ℝ) : ℂ), ?_, by beta_reduce; rw [hf0], hf2.ofReal_comp⟩
  filter_upwards [hfe] with t h1
  exact h1.ofReal_comp

/-- The jet of the imaginary part. -/
private theorem dg_jet_im {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => (f t).im) f₁.im f₂.im := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  have him : ∀ {g : ℝ → ℂ} {g₁ : ℂ} {t : ℝ}, HasDerivAt g g₁ t →
      HasDerivAt (fun t => (g t).im) g₁.im t := fun {g g₁ t} h => by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t => (f' t).im, ?_, by beta_reduce; rw [hf0], him hf2⟩
  filter_upwards [hfe] with t h1
  exact him h1

/-- The values of a jet may be rewritten. -/
private theorem dg_jet_val {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂) (h₁ : d₁ = e₁)
    (h₂ : d₂ = e₂) : Jet2 g e₁ e₂ := by
  subst h₁ h₂
  exact h

/-- The jet of the logarithm of a positive function. -/
private theorem dg_jet_log {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.log (f t)) (f₁ / f 0) (f₂ / f 0 - f₁ ^ 2 / f 0 ^ 2) := by
  have hφ : ∀ᶠ x in 𝓝 (f 0), HasDerivAt Real.log (x⁻¹) x :=
    (lt_mem_nhds h0).mono fun x hx => Real.hasDerivAt_log hx.ne'
  have hφ' : HasDerivAt (fun x : ℝ => x⁻¹) (-(f 0 ^ 2)⁻¹) (f 0) := hasDerivAt_inv h0.ne'
  refine dg_jet_val (dg_jet_comp hf hφ hφ') ?_ ?_
  · field_simp
  · field_simp
    ring

/-- The jet of the exponential. -/
private theorem dg_jet_exp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => Real.exp (f t)) (Real.exp (f 0) * f₁)
      (Real.exp (f 0) * f₁ * f₁ + Real.exp (f 0) * f₂) :=
  dg_jet_comp hf (Eventually.of_forall fun x => Real.hasDerivAt_exp x) (Real.hasDerivAt_exp _)

/-- Near a positive point the square root is `exp (log x / 2)`. -/
private theorem dg_sqrt_eq {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- The jet of the square root of a positive function. -/
private theorem dg_jet_sqrt {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.sqrt (f t)) (Real.sqrt (f 0) * (f₁ / (2 * f 0)))
      (Real.sqrt (f 0) * (f₂ / (2 * f 0) - f₁ ^ 2 / (4 * f 0 ^ 2))) := by
  have hc : ContinuousAt f 0 := by
    obtain ⟨f', hfe, -, -⟩ := hf
    exact hfe.self_of_nhds.continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := hc.eventually (lt_mem_nhds h0)
  have hj := dg_jet_exp (dg_jet_const_mul (1 / 2 : ℝ) (dg_jet_log hf h0))
  have he : (fun t => Real.exp (1 / 2 * Real.log (f t))) =ᶠ[𝓝 0] fun t => Real.sqrt (f t) :=
    hpos.mono fun t ht => by
      beta_reduce
      rw [dg_sqrt_eq ht]
      ring_nf
  have h2 : Real.exp (1 / 2 * Real.log (f 0)) = Real.sqrt (f 0) := by
    rw [dg_sqrt_eq h0]
    ring_nf
  refine dg_jet_val (dg_jet_congr hj he) ?_ ?_
  · simp only [h2]
    field_simp
  · simp only [h2]
    field_simp
    ring

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem dg_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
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
private theorem dg_inv_hasDerivAt (A : Matrix (Site l) (Site l) ℂ) {w : ℝ → Site l → ℂ}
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
private theorem dg_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The hopping matrix is Hermitian. -/
private theorem dg_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
private theorem dg_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  dg_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private theorem dg_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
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

/-- On the branch the field is a positive root. -/
private theorem dg_root (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) :
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) (ν p) ∧ True :=
  ⟨hb.2.2 p hp, trivial⟩

/-- The resolvent of a state through the pencil. -/
private theorem dg_stateG (p : (Site l → ℝ) × ℝ) :
    (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ = ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x))⁻¹ := by
  rw [dg_pencil]

/-- On `𝒰` the root field is the diagonal of the resolvent. -/
private theorem dg_diag (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (x : Site l) : ν p x = (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x x :=
  (dg_root hγ hb hp).1.2.1 x

/-- The entries of the root field are smooth at a state of `𝒰`. -/
private theorem dg_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => ν p' x) p := by
  obtain ⟨ho, hs, -⟩ := id hb
  exact (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) x).of_le
    (by norm_num)

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem dg_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Entry of a product through a diagonal. -/
private theorem dg_mdm_apply (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ x, M a x * w x * N x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The second derivative of `G` along a curve, from the product rule. -/
private theorem dg_second (G : Matrix (Site l) (Site l) ℂ) (W V : Site l → ℂ) (a b : Site l) :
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
private theorem dg_jet_G (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) (a b : Site l) :
    Jet2 (fun t : ℝ => (fieldPencil (respHam (p.1 + t • Pi.single j (1 : ℝ), p.2).1) E (remVar γ (p.1 + t • Pi.single j (1 : ℝ), p.2).2) (ν (p.1 + t • Pi.single j (1 : ℝ), p.2)))⁻¹ a b)
      (-∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x *
        (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) * (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x b)
      (2 * (∑ x, ∑ y, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x y *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ y b) +
        ∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((remVar γ p.2 : ℂ) * n₂ x) * (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x b) := by
  set β := remVar γ p.2 with hβdef
  set e : Site l → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site l → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ with hGdef
  set W : Site l → ℂ := fun x => ((e x : ℝ) : ℂ) - (β : ℂ) * n₁ x with hW
  choose g' hev h0 h2 using hn
  have hc0 : c 0 = p := by simp [c]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := by
    have hcc : ContinuousAt c 0 := by fun_prop
    have ht : Tendsto c (𝓝 0) (𝓝 p) := by
      have := hcc.tendsto
      rwa [hc0] at this
    exact ht.eventually ((hb).1.mem_nhds hp)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, HasDerivAt (fun t => ν (c t) x) (g' x t) t :=
    eventually_all.2 hev
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) - (β : ℂ) * ν (c t) x
    with hw
  have hGw : ∀ t, (fieldPencil (respHam (c t).1) E (remVar γ (c t).2) (ν (c t)))⁻¹ = (A + diagonal (w t))⁻¹ := fun t => dg_stateG (c t)
  set Wt : ℝ → Site l → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, HasDerivAt (fun t => (fieldPencil (respHam (c t).1) E (remVar γ (c t).2) (ν (c t)))⁻¹ a b)
      (-∑ x, (fieldPencil (respHam (c t).1) E (remVar γ (c t).2) (ν (c t)))⁻¹ a x * Wt t x * (fieldPencil (respHam (c t).1) E (remVar γ (c t).2) (ν (c t)))⁻¹ x b) t := by
    filter_upwards [hmem, hall] with t hm hd
    intro a b
    have hwd : ∀ x, HasDerivAt (fun t => w t x) (Wt t x) t := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
        simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
      have h1' : HasDerivAt (fun t : ℝ => (((c t).1 x : ℝ) : ℂ)) ((e x : ℝ) : ℂ) t := by
        simpa [c] using h1.ofReal_comp
      exact h1'.sub ((hd x).const_mul (β : ℂ))
    have hdet : IsUnit (A + diagonal (w t)).det := by
      have := (dg_root hγ hb hm).1.1
      rwa [dg_pencil] at this
    have := dg_inv_hasDerivAt A hwd hdet a b
    rw [dg_mdm_apply] at this
    simp only [hGw]
    exact this
  have hG0 : ∀ a b, HasDerivAt (fun t => (fieldPencil (respHam (c t).1) E (remVar γ (c t).2) (ν (c t)))⁻¹ a b)
      (-∑ x, G a x * W x * G x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, (fieldPencil (respHam (c t).1) E (remVar γ (c t).2) (ν (c t)))⁻¹ a x * Wt t x * (fieldPencil (respHam (c t).1) E (remVar γ (c t).2) (ν (c t)))⁻¹ x b,
    hGd.mono fun t ht => ht a b, ?_, ?_⟩
  · simp [hc0, hWt, h0, G]
  · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      ((hG0 a x).mul (hW0 x)).mul (hG0 x b)).neg
    convert hs using 1
    have hWt0 : Wt 0 = W := funext fun i => by simp [hWt, hW, h0]
    simp only [hc0, Pi.mul_apply, hWt0, ← hGdef]
    exact (dg_second G W (fun x => (β : ℂ) * n₂ x) a b).symm

/-- Near `t = 0` the line `(Z + t e_j, s)` stays in `𝒰`. -/
private theorem dg_line_mem (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (v : Site l → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ U := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually ((hb).1.mem_nhds hp)

/-- Along `Z_j`, the first two derivatives of the root field solve the differentiated root
equation. -/
private theorem dg_Z_eqs (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x)
      (n₂ x)) :
    (∀ a, n₁ a = -∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x a) ∧
    (∀ a, n₂ a = 2 * (∑ x, ∑ y, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ y a) +
        ∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((remVar γ p.2 : ℂ) * n₂ x) * (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x a) := by
  have h : ∀ a, _ := fun a => by
    have hG := dg_jet_G hγ hb hp j hn a a
    have he : (fun t : ℝ => (fieldPencil (respHam (p.1 + t • Pi.single j (1 : ℝ), p.2).1) E (remVar γ (p.1 + t • Pi.single j (1 : ℝ), p.2).2) (ν (p.1 + t • Pi.single j (1 : ℝ), p.2)))⁻¹ a a) =ᶠ[𝓝 0]
        fun t => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
      (dg_line_mem hγ hb hp _).mono fun t ht => (dg_diag hγ hb ht a).symm
    exact dg_jet_unique (dg_jet_congr hG he) (hn a)
  exact ⟨fun a => (h a).1.symm, fun a => (h a).2.symm⟩

/-- Along `s`, the derivative of the resolvent, and the differentiated root equation. -/
private theorem dg_s_eqs (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) {ns : Site l → ℂ}
    (hns : ∀ x, HasDerivAt (fun s => ν (p.1, s) x) (ns x) p.2) :
    (∀ a b, HasDerivAt (fun s => (fieldPencil (respHam (p.1, s).1) E (remVar γ (p.1, s).2) (ν (p.1, s)))⁻¹ a b)
      (-∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x b) p.2) ∧
    (∀ a, ns a = -∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x a) := by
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
  have hdet : IsUnit (A + diagonal (w p.2)).det := by
    have := (dg_root hγ hb hp).1.1
    rwa [dg_pencil] at this
  have hG : ∀ a b, HasDerivAt (fun s => (fieldPencil (respHam (p.1, s).1) E (remVar γ (p.1, s).2) (ν (p.1, s)))⁻¹ a b)
      (-∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x b) p.2 := fun a b => by
    have := dg_inv_hasDerivAt A hwd hdet a b
    rw [dg_mdm_apply] at this
    have hfun : (fun s => (fieldPencil (respHam (p.1, s).1) E (remVar γ (p.1, s).2) (ν (p.1, s)))⁻¹ a b) = fun s => (A + diagonal (w s))⁻¹ a b :=
      funext fun s => by rw [dg_stateG]
    rw [hfun]
    convert this using 4
    all_goals rw [dg_stateG]
  refine ⟨hG, fun a => ?_⟩
  have hmem : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U := by
    have hcc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact hcc.tendsto.eventually ((hb).1.mem_nhds hp)
  have he : (fun s => (fieldPencil (respHam (p.1, s).1) E (remVar γ (p.1, s).2) (ν (p.1, s)))⁻¹ a a) =ᶠ[𝓝 p.2] fun s => ν (p.1, s) a :=
    hmem.mono fun s hs => (dg_diag hγ hb hs a).symm
  exact ((hG a a).congr_of_eventuallyEq he.symm).unique (hns a) |>.symm

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are smooth at a state of `𝒰`. -/
private theorem dg_stateG_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  obtain ⟨ho, hs, -⟩ := id hb
  have hν : ContDiffAt ℝ 2 (ν) p :=
    (hs.contDiffAt (ho.mem_nhds hp)).of_le (by norm_num)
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
    have := (dg_root hγ hb hp).1.1
    rw [dg_pencil] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, dg_pencil, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The square root is smooth at a positive point. -/
private theorem dg_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => dg_sqrt_eq hy)

omit [NeZero l] in
/-- The derivative of the square root of a positive function. -/
private theorem dg_hasDeriv_sqrt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h0 : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (Real.sqrt (f x) * (f' / (2 * f x))) x := by
  have h1 := ((hf.log h0.ne').div_const 2).exp
  have he : (fun t => Real.sqrt (f t)) =ᶠ[𝓝 x] fun t => Real.exp (Real.log (f t) / 2) :=
    (hf.continuousAt.eventually (lt_mem_nhds h0)).mono fun t ht => dg_sqrt_eq ht
  refine (h1.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← dg_sqrt_eq h0]
  field_simp

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
private theorem dg_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp

/-! ### Algebra of the frozen state -/

/-- `𝔪 c_a = β y_a²`. -/
private theorem dg_mmass (d : RespData l) (hm : 0 < d.m) (a : Site l) :
    d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `√β e_j = β y Z(j)` entrywise. -/
private theorem dg_e_Zdir (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (j x : Site l) :
    (Real.sqrt d.β : ℂ) * (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) =
      (d.β : ℂ) * (d.y x : ℂ) * d.Zdir j x := by
  by_cases h : x = j
  · subst h
    have hs : 0 < Real.sqrt d.β := Real.sqrt_pos.mpr hβ
    have hyx := hy x
    simp only [RespData.Zdir, ite_true, Pi.single_eq_same]
    rw [dg_mmass d hm, Real.sqrt_mul hβ.le, Real.sqrt_sq hyx.le]
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have h1 : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h2 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyx.ne'
    push_cast
    field_simp
    linear_combination hsq
  · simp [RespData.Zdir, h]

/-- The first-order equation in the form `n = −G_{·j}² + Q n`. -/
private theorem dg_first_Q (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b) (j : Site l)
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
private theorem dg_alg_u (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a : Site l) : (Real.sqrt d.β : ℂ) * n a = (d.y a : ℂ) * d.u j a := by
  have hn : ∀ a, n a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := fun a => by
    rw [← dg_first_Q d hsym j n a]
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
    have hZj := dg_e_Zdir d hm hβ hy j j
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
private theorem dg_C_apply (d : RespData l) (a b : Site l) :
    d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) := rfl

/-- The entries of `CBC`. -/
private theorem dg_CBC (d : RespData l) (a b : Site l) :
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
private theorem dg_ZZ (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGν : ∀ a, d.G a a = d.ν a) (j a b : Site l) :
    ∑ x, ∑ y, d.C a x * d.C x y * d.C y b * (d.Zdir j x * d.Zdir j y) =
      d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hZ0 : ∀ x, x ≠ j → d.Zdir j x = 0 := fun x h => by simp [RespData.Zdir, h]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hZ0 x hx]) (by simp)]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hZ0 y hy]) (by simp)]
  have hZj := dg_e_Zdir d hm hβ hy j j
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y j) : ℂ) = (d.y j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy j).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyj : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hCjj : d.C j j = (d.β : ℂ) * (d.y j : ℂ) * d.ν j := by
    rw [dg_C_apply, hGν, ← hσ]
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
private theorem dg_W_X (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (x : Site l) :
    (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x =
      (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * (d.Zdir j x - d.u j x) := by
  have hu := dg_alg_u d hm hβ hy hsym hdet j h1 x
  have he := dg_e_Zdir d hm hβ hy j x
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  refine mul_left_cancel₀ hs0 ?_
  linear_combination he - (d.β : ℂ) * hu - (d.y x : ℂ) * (d.Zdir j x - d.u j x) * hs

/-- The second-order term in `C`-form:
`β √y_a (β ∑_j G[W_j]G[W_j]G)_ab √y_b = (CBC)_ab + ∑_j C_aj (ν_j/y_j) C_jb`. -/
private theorem dg_alg_K (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  have hW := fun j => dg_W_X d hm hβ hy hsym hdet j (h1 j)
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [dg_CBC]
  simp_rw [← dg_ZZ d hm hβ hy hGν]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hW j x, hW j y]
  simp only [dg_C_apply]
  rw [← hσ x, ← hσ y, ← hs]
  ring

/-- The drift of the root field: `∂_s ν_a + (β/2) ∑_j ∂²_j ν_a = y_a v_a`. -/
private theorem dg_alg_v (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
    have hk := dg_alg_K d hm hβ hy hsym hdet hGν h1 a a
    have e : ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j a =
        (d.β : ℂ) * (d.y a : ℂ) * ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [dg_C_apply]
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
    rw [dg_mmass d hm]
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
private theorem dg_xi (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

/-- The noise of the resolvent in `C`-form: `√β β √y_a (n_j G)_ab √y_b = N(j)_ab`. -/
private theorem dg_alg_N (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  rw [RespData.Nxi, Matrix.neg_apply, dg_mdm_apply, dg_xi d hdet]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dg_W_X d hm hβ hy hsym hdet j h1 x]
  simp only [dg_C_apply, Pi.sub_apply]
  rw [← hσ x, ← hs]
  ring

/-- The drift of the resolvent in `C`-form: `β √y_a (𝓛G)_ab √y_b = (C𝒱C)_ab`. -/
private theorem dg_alg_V (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  have hv := dg_alg_v d hm hβ hy hsym hdet hGν h1 h2 hs
  have hK := dg_alg_K d hm hβ hy hsym hdet hGν h1 a b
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
    simp only [dg_C_apply]
    have := hyc x
    field_simp
    rw [← hσ x]
    ring
  have eB : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) *
      (∑ x, d.G a x * ((d.β : ℂ) * ((d.y x : ℂ) * d.v x)) * d.G x b) * (Real.sqrt (d.y b) : ℂ) =
      (d.C * diagonal d.v * d.C) a b := by
    rw [dg_mdm_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dg_C_apply]
    rw [← hσ x]
    ring
  rw [hin, hVc]
  linear_combination -eA + eB + hK

/-- The frozen data of a state of `𝒰`: `𝔪, β > 0`, `y > 0`, `G` symmetric, `I − 𝒬` invertible,
`G_aa = ν_a`. -/
private theorem dg_data (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (hN : 0 < N) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det) :
    0 < (branchData N E γ ν p).m ∧ 0 < (branchData N E γ ν p).β ∧ (∀ a, 0 < (branchData N E γ ν p).y a) ∧
      (∀ a b, (branchData N E γ ν p).G b a = (branchData N E γ ν p).G a b) ∧
      IsUnit (1 - (branchData N E γ ν p).Qd).det ∧
      (∀ a, (branchData N E γ ν p).G a a = (branchData N E γ ν p).ν a) := by
  have hroot := (dg_root hγ hb hp).1
  have hm : 0 < (branchData N E γ ν p).m := hN
  have hβ : 0 < (branchData N E γ ν p).β := mul_pos hγ (Real.exp_pos _)
  exact ⟨hm, hβ, hroot.2.2,
    fun a b => root_resolvent_symm (dg_herm p.1) (dg_real p.1) hroot.1 a b,
    hdet, fun a => (hroot.2.1 a).symm⟩

/-- The jets of the root field along `Z_j`. -/
private theorem dg_jet_nu (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (j x : Site l) :
    Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x)
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) :=
  dg_jet_line (dg_slice (dg_smooth hγ hb hp x)) _

/-- The derivative of the root field in `s`. -/
private theorem dg_hasDeriv_s (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (x : Site l) :
    HasDerivAt (fun s => ν (p.1, s) x)
      (deriv (fun s => ν (p.1, s) x) p.2) p.2 := by
  have h := (dg_smooth hγ hb hp x).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by norm_num)).hasDerivAt

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem dg_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  dg_jet_unique (dg_jet_line (dg_slice hF) _) h

/-- The imaginary part of the root field along `Z_j`. -/
private theorem dg_jet_y (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (j a : Site l) :
    Jet2 (fun t : ℝ => (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a).im)
      (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single j 1)).im
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1 (fun _ => Pi.single j 1)).im :=
  dg_jet_im (dg_jet_nu hγ hb hp j a)

/-- The value at `0` of `y_a` along `Z_j`. -/
private theorem dg_y0 {E γ : ℝ} {p : (Site l → ℝ) × ℝ} (j a : Site l) :
    (ν (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) a).im = (branchData N E γ ν p).y a := by
  rw [dg_line0]
  rfl

/-- The derivative of `y_a` in `s`. -/
private theorem dg_hasDeriv_y (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) :
    HasDerivAt (fun s => (ν (p.1, s) a).im)
      (deriv (fun s => ν (p.1, s) a) p.2).im p.2 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 (dg_hasDeriv_s hγ hb hp a)

/-- `y_a` is smooth at a state of `𝒰`. -/
private theorem dg_y_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (ν p' a).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (dg_smooth hγ hb hp a)

/-- (5.13), scalar laws: `log y_a` and `c_a`. -/
private theorem dg_logY_response (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (hN : 0 < N)
    (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det) (j a : Site l) :
    noiseCoef γ (fun p' => ((Real.log (ν p' a).im : ℝ) : ℂ)) p j =
        (((branchData N E γ ν p).u j a).im : ℂ) ∧
      gen γ (fun p' => ((Real.log (ν p' a).im : ℝ) : ℂ)) p =
        ((((branchData N E γ ν p).v a).im - (∑ i, ((branchData N E γ ν p).u i a).im ^ 2) / 2 : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (((branchData N E γ ν p').mass a : ℝ) : ℂ)) p j =
        (((branchData N E γ ν p).mass a * (2 * ((branchData N E γ ν p).u j a).im) : ℝ) : ℂ) ∧
      gen γ (fun p' => (((branchData N E γ ν p').mass a : ℝ) : ℂ)) p =
        (((branchData N E γ ν p).mass a * (-1 + 2 * ((branchData N E γ ν p).v a).im +
          ∑ i, ((branchData N E γ ν p).u i a).im ^ 2) : ℝ) : ℂ) := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := dg_data hγ hb hp hN hdet
  set d := branchData N E γ ν p with hd
  have hZ := fun j => dg_Z_eqs hγ hb hp j (dg_jet_nu hγ hb hp j)
  have hS := dg_s_eqs hγ hb hp (dg_hasDeriv_s hγ hb hp)
  -- the response identities, imaginary parts
  have hu : ∀ i, Real.sqrt d.β *
      (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single i 1)).im =
      d.y a * (d.u i a).im := fun i => by
    have := congrArg Complex.im (dg_alg_u _ hm hβ hy hsym hdet i (hZ i).1 a)
    simpa [Complex.mul_im] using this
  have hv : (deriv (fun s => ν (p.1, s) a) p.2).im + d.β / 2 *
      ∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1
        (fun _ => Pi.single i 1)).im = d.y a * (d.v a).im := by
    have := congrArg Complex.im
      (dg_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a)
    simpa [Complex.mul_im, Complex.im_sum] using this
  have hsq : ∀ i, d.β * (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2 =
      d.y a ^ 2 * (d.u i a).im ^ 2 := fun i => by
    rw [← Real.sq_sqrt hβ.le, ← mul_pow, hu i, mul_pow]
  have hya : 0 < d.y a := hy a
  have hya' : d.y a ≠ 0 := hya.ne'
  -- `log y_a`
  have hl : ContDiffAt ℝ 2 (fun p' => Real.log (ν p' a).im) p :=
    (dg_y_smooth hγ hb hp a).log hya'
  have hFl : ContDiffAt ℝ 2 (fun p' => ((Real.log (ν p' a).im : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hl
  have hJl := fun i => dg_jet_vals hFl i
    (dg_jet_ofReal (dg_jet_log (dg_jet_y hγ hb hp i a) (by rw [dg_y0 (N := N) (ν := ν) (E := E) (γ := γ)]; exact hya)))
  simp only [dg_y0 (N := N) (ν := ν) (E := E) (γ := γ), ← hd] at hJl
  have hDl : HasDerivAt (fun s => ((Real.log (ν (p.1, s) a).im : ℝ) : ℂ))
      ((((deriv (fun s => ν (p.1, s) a) p.2).im / d.y a : ℝ) : ℂ)) p.2 :=
    ((dg_hasDeriv_y hγ hb hp a).log hya').ofReal_comp
  -- `c_a = h y_a²`
  have hmass : ∀ p' : (Site l → ℝ) × ℝ, ((branchData N E γ ν p').mass a : ℝ) =
      remVar γ p'.2 / N * ((ν p' a).im * (ν p' a).im) := fun p' => by
    simp only [branchData, RespData.mass, RespData.h, RespData.y, sq]
  have hFm' : (fun p' => (((branchData N E γ ν p').mass a : ℝ) : ℂ)) = fun p' =>
      ((remVar γ p'.2 / N * ((ν p' a).im * (ν p' a).im) : ℝ) : ℂ) :=
    funext fun p' => by rw [hmass]
  have hFm : ContDiffAt ℝ 2 (fun p' =>
      ((remVar γ p'.2 / N * ((ν p' a).im * (ν p' a).im) : ℝ) :
        ℂ)) p := by
    have hr : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / N) :=
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).div_const _
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (hr.contDiffAt.mul ((dg_y_smooth hγ hb hp a).mul (dg_y_smooth hγ hb hp a)))
  have hJm := fun i => dg_jet_vals hFm i
    (dg_jet_ofReal (dg_jet_const_mul (remVar γ p.2 / N)
      (dg_jet_mul' (dg_jet_y hγ hb hp i a) (dg_jet_y hγ hb hp i a) (dg_y0 (N := N) (ν := ν) (E := E) (γ := γ) i a) (dg_y0 (N := N) (ν := ν) (E := E) (γ := γ) i a))))
  simp only [← hd] at hJm
  have hr : HasDerivAt (fun s => remVar γ s / N) (-remVar γ p.2 / N) p.2 := by
    have := (((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ).div_const
      N
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  have hDm := (hr.mul ((dg_hasDeriv_y hγ hb hp a).mul (dg_hasDeriv_y hγ hb hp a))).ofReal_comp
  have hβd : d.β = remVar γ p.2 := rfl
  have hh : d.β / N * (d.y a * d.y a) = d.mass a := (hmass p).symm
  have hyd : (ν p a).im = d.y a := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [noiseCoef, (hJl j).1]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← mul_div_assoc, div_eq_iff hya', ← hβd, hu j]
    ring
  · simp only [gen, hDl.deriv, fun i => (hJl i).2]
    rw [← hβd]
    have e : ∑ i, ((fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2 /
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
    linear_combination (2 * (d.β / N) * d.y a) * hu j
  · have hDm' : HasDerivAt (fun s => ((remVar γ (p.1, s).2 / N *
        ((ν (p.1, s) a).im * (ν (p.1, s) a).im) : ℝ) : ℂ)) _ p.2 := hDm
    simp only [gen, hmass, hDm'.deriv, fun i => (hJm i).2]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    simp only [Pi.mul_apply, Prod.mk.eta, hyd, ← hβd]
    have e2 : ∑ i, d.β / N * ((iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1
          (fun _ => Pi.single i 1)).im * d.y a +
        2 * ((fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single i 1)).im *
          (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single i 1)).im) +
        d.y a * (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1
          (fun _ => Pi.single i 1)).im) =
        d.β / N * (2 * d.y a * (∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a)
          p.1 (fun _ => Pi.single i 1)).im) +
          2 * ∑ i, (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : d.β * ∑ i, (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single i 1)).im ^ 2 =
        d.y a ^ 2 * ∑ i, (d.u i a).im ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hsq i
    rw [e2, ← hh]
    linear_combination (2 * (d.β / N) * d.y a) * hv + d.β / N * e3

/-- The product rule for the noise coefficient and the generator:
`n_j(FG) = n_j F·G + F·n_j G` and `𝓛(FG) = 𝓛F·G + F·𝓛G + ∑_j n_j F·n_j G`. -/
private theorem dg_prod_rule {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' * G p') p j =
      noiseCoef γ F p j * G p + F p * noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' * G p') p =
      gen γ F p * G p + F p * gen γ G p + ∑ j, noiseCoef γ F p j * noiseCoef γ G p j := by
  have hFG : ContDiffAt ℝ 2 (fun p' => F p' * G p') p := hF.mul hG
  have hv := fun j => dg_jet_vals hFG j (dg_jet_mul' (dg_jet_line (dg_slice hF) (Pi.single j 1))
    (dg_jet_line (dg_slice hG) (Pi.single j 1)) (by rw [dg_line0]) (by rw [dg_line0]))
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
private theorem dg_G_vals (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b) p i = (Real.sqrt (remVar γ p.2) : ℂ) *
      -∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
        (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x b) ∧
    gen γ (fun p' => (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b) p =
      -(∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2) * (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x b) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
          (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x y *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single i 1)) *
          (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ y b) +
        ∑ x, (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ a x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) *
          (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ x b) := by
  have h := fun i => dg_jet_vals (dg_stateG_smooth hγ hb hp a b) i
    (dg_jet_G hγ hb hp i (dg_jet_nu hγ hb hp i) a b)
  refine ⟨fun i => by simp only [noiseCoef, (h i).1], ?_⟩
  simp only [gen, ((dg_s_eqs hγ hb hp (dg_hasDeriv_s hγ hb hp)).1 a b).deriv, fun i => (h i).2]

/-- The final collection of terms in the drift of `C_ab`. -/
private theorem dg_C_alg (β σa σb G LG sβ va vb : ℂ) (ra rb X : Site l → ℂ) :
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
private theorem dg_C_response (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hN : 0 < N)
    (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (j a b : Site l) :
    noiseCoef γ (fun p' => (branchData N E γ ν p').C a b) p j =
        (branchData N E γ ν p).Nxi j a b + ((((branchData N E γ ν p).u j a).im +
          ((branchData N E γ ν p).u j b).im) / 2 : ℝ) * (branchData N E γ ν p).C a b ∧
      gen γ (fun p' => (branchData N E γ ν p').C a b) p =
        -(branchData N E γ ν p).C a b +
          ((branchData N E γ ν p).C * (branchData N E γ ν p).Vc * (branchData N E γ ν p).C) a b +
          ((((branchData N E γ ν p).v a).im + ((branchData N E γ ν p).v b).im) / 2 -
            (∑ i, (((branchData N E γ ν p).u i a).im - ((branchData N E γ ν p).u i b).im) ^ 2) / 8 : ℝ) *
            (branchData N E γ ν p).C a b +
          (∑ i, ((((branchData N E γ ν p).u i a).im + ((branchData N E γ ν p).u i b).im : ℝ) : ℂ) *
            (branchData N E γ ν p).Nxi i a b) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := dg_data hγ hb hp hN hdet
  set d := branchData N E γ ν p with hd
  have hZ := fun j => dg_Z_eqs hγ hb hp j (dg_jet_nu hγ hb hp j)
  have hS := dg_s_eqs hγ hb hp (dg_hasDeriv_s hγ hb hp)
  have hβd : d.β = remVar γ p.2 := rfl
  have hu : ∀ i x, Real.sqrt d.β *
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im =
      d.y x * (d.u i x).im := fun i x => by
    have := congrArg Complex.im (dg_alg_u _ hm hβ hy hsym hdet i (hZ i).1 x)
    simpa [Complex.mul_im] using this
  have hv : ∀ x, (deriv (fun s => ν (p.1, s) x) p.2).im + d.β / 2 *
      ∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
        (fun _ => Pi.single i 1)).im = d.y x * (d.v x).im := fun x => by
    have := congrArg Complex.im
      (dg_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 x)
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
      ((dg_sqrt_smooth (hy x)).comp p (dg_y_smooth hγ hb hp x))
  have hNS : ∀ i x, noiseCoef γ (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p i =
      ((Real.sqrt (d.y x) * ((d.u i x).im / 2) : ℝ) : ℂ) := fun i x => by
    have h := dg_jet_vals (hSs x) i
      (dg_jet_ofReal (dg_jet_sqrt (dg_jet_y hγ hb hp i x) (by rw [dg_y0 (N := N) (ν := ν) (E := E) (γ := γ)]; exact hy x)))
    simp only [dg_y0 (N := N) (ν := ν) (E := E) (γ := γ), ← hd] at h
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
    have h := fun i => dg_jet_vals (hSs x) i
      (dg_jet_ofReal (dg_jet_sqrt (dg_jet_y hγ hb hp i x) (by rw [dg_y0 (N := N) (ν := ν) (E := E) (γ := γ)]; exact hy x)))
    simp only [dg_y0 (N := N) (ν := ν) (E := E) (γ := γ), ← hd] at h
    have hD := (dg_hasDeriv_sqrt (dg_hasDeriv_y hγ hb hp x) (hy x)).ofReal_comp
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
  have hGd : (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ = d.G := rfl
  have hGd' : (fieldPencil (respHam p.1) E d.β (ν p))⁻¹ = d.G := rfl
  have hya : ∀ x, (ν p x).im = d.y x := fun x => rfl
  have hNG := (dg_G_vals hγ hb hp a b).1
  have hLG := (dg_G_vals hγ hb hp a b).2
  have hN := fun i => dg_alg_N d hm hβ hy hsym hdet i (hZ i).1 a b
  have hV := dg_alg_V d hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a b
  -- the product rule
  have hGs := dg_stateG_smooth hγ hb hp a b
  have P1 := dg_prod_rule hγ hBs (hSs a)
  have P2 := dg_prod_rule hγ (hBs.mul (hSs a)) hGs
  have P3 := dg_prod_rule hγ ((hBs.mul (hSs a)).mul hGs) (hSs b)
  have hCfun : (fun p' => (branchData N E γ ν p').C a b) = fun p' =>
      ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
        (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := rfl
  rw [hCfun]
  refine ⟨?_, ?_⟩
  · rw [P3.1 j, P2.1 j, P1.1 j, hNB, hNS, hNS, hNG]
    simp only [hya, hGd, hGd', ← hβd]
    rw [← hN j, dg_C_apply]
    push_cast
    ring
  · rw [P3.2, P2.2, P1.2, hLB, hLS, hLS, hLG]
    simp only [P2.1, P1.1, hNB, hNS, hNG, hya, hGd, hGd', ← hβd]
    rw [← hV]
    simp only [← hN, dg_C_apply]
    push_cast
    exact dg_C_alg _ _ _ _ _ _ _ _ (fun x => ((d.u x a).im : ℂ)) (fun x => ((d.u x b).im : ℂ)) _

end BranchCalculus

section BranchWard

variable {l : ℕ} [NeZero l]
variable {N E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}

open Filter Topology ComplexConjugate

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

/-- The derivative of the complex conjugate. -/
private theorem ds_hasDeriv_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => conj (f t)) (conj f') t := by
  have := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  exact this

/-- The jet of the complex conjugate. -/
private theorem ds_jet_conj {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => conj (f t)) (conj f₁) (conj f₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => conj (f' t), ?_, by beta_reduce; rw [hf0], ds_hasDeriv_conj hf2⟩
  filter_upwards [hfe] with t h1
  exact ds_hasDeriv_conj h1

/-! ### Rules for the noise coefficients and the generator -/

/-- The derivative in `s` of a smooth function of the state. -/
private theorem ds_hasDeriv_s {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    HasDerivAt (fun s => F (p.1, s)) (deriv (fun s => F (p.1, s)) p.2) p.2 :=
  ((hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by norm_num)).hasDerivAt

/-- The sum rule for the noise coefficient and the generator. -/
private theorem ds_sum_rule {γ : ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    (∀ j, noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j) ∧
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  have hS : ContDiffAt ℝ 2 (fun p' => ∑ i ∈ s, F i p') p := ContDiffAt.sum fun i _ => hF i
  have hv := fun j => dg_jet_vals hS j (dg_jet_sum s fun i =>
    dg_jet_line (dg_slice (hF i)) (Pi.single j 1))
  have hs : HasDerivAt (fun s' => ∑ i ∈ s, F i (p.1, s'))
      (∑ i ∈ s, deriv (fun s' => F i (p.1, s')) p.2) p.2 :=
    HasDerivAt.fun_sum fun i _ => ds_hasDeriv_s (hF i)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1, Finset.mul_sum]
  · simp only [gen]
    rw [hs.deriv]
    simp only [fun j => (hv j).2]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The noise coefficient and the generator of a constant vanish. -/
private theorem ds_const_rule (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise coefficient and the generator depend only on the germ at the state. -/
private theorem ds_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) :
    (∀ j, noiseCoef γ F p j = noiseCoef γ G p j) ∧ gen γ F p = gen γ G p := by
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := by
    have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
      have := (continuous_id.prodMk (continuous_const (y := p.2))).continuousAt
        (x := p.1)
      simpa using this.tendsto
    exact ht.eventually h
  have hs : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) := by
    have ht : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := by
      have := ((continuous_const (y := p.1)).prodMk continuous_id).continuousAt (x := p.2)
      simpa using this.tendsto
    exact ht.eventually h
  refine ⟨fun j => by simp only [noiseCoef, hZ.fderiv_eq], ?_⟩
  simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The noise coefficient and the generator commute with complex conjugation. -/
private theorem ds_conj_rule (γ : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => conj (F p')) p j = conj (noiseCoef γ F p j)) ∧
    gen γ (fun p' => conj (F p')) p = conj (gen γ F p) := by
  have hc : ContDiffAt ℝ 2 (fun p' => conj (F p')) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hF
  have hv := fun j => dg_jet_vals hc j (ds_jet_conj (dg_jet_line (dg_slice hF)
    (Pi.single j 1)))
  have hs : HasDerivAt (fun s => conj (F (p.1, s))) (conj (deriv (fun s => F (p.1, s)) p.2))
      p.2 := ds_hasDeriv_conj (ds_hasDeriv_s hF)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hv j).1, map_mul, Complex.conj_ofReal]
  · simp only [gen, hs.deriv, fun j => (hv j).2, map_add, map_mul, map_sum, Complex.conj_ofReal]



/-- The rule for a constant multiple. -/
private theorem ds_smul_rule {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
    gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := dg_prod_rule hγ (contDiffAt_const (c := c)) hF
  have h0 := ds_const_rule γ c p
  refine ⟨fun j => ?_, ?_⟩
  · rw [h.1 j, h0.1 j]
    ring
  · rw [h.2, h0.2]
    simp [h0.1]

/-- The rule for `|F|² = F F̄`. -/
private theorem ds_normSq_rule {γ : ℝ} (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => F p' * conj (F p')) p j =
      noiseCoef γ F p j * conj (F p) + F p * conj (noiseCoef γ F p j)) ∧
    gen γ (fun p' => F p' * conj (F p')) p =
      gen γ F p * conj (F p) + F p * conj (gen γ F p) +
        ∑ j, noiseCoef γ F p j * conj (noiseCoef γ F p j) := by
  have hc : ContDiffAt ℝ 2 (fun p' => conj (F p')) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hF
  have h := dg_prod_rule hγ hF hc
  have hk := ds_conj_rule γ hF
  refine ⟨fun j => by rw [h.1 j, hk.1 j], ?_⟩
  rw [h.2, hk.2]
  simp only [hk.1]

/-- The squared `ℓ²` norm of `v` is the pairing of `v̄` with `v`. -/
private theorem ds_star_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- A matrix with `M − Mᴴ = 2i Mᴴ M` is a contraction of `ℓ²`. -/
private theorem ds_opNormLe_one {M : Matrix (Site l) (Site l) ℂ}
    (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M)) : OpNormLe M 1 := by
  intro x
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set T := ∑ a, ‖x a‖ ^ 2 with hT
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    rw [hS, ← ds_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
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
symmetric, `‖C‖ ≤ 1`, `∑_b |C_ab|² = 𝔪c_a`, and `diag(c)𝒬` symmetric. -/
private theorem dw_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧ OpNormLe d.C 1 ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) ∧
      (∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a) := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  -- the resolvent is symmetric
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : d.Cᵀ = d.C := by
    ext a b
    simp only [transpose_apply, RespData.C, of_apply, hGsym a b]
    ring
  -- `C = RGR` with `R = diag(√(β y))`, so the Ward identities apply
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
  -- the diagonal and the rows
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
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e : (d.C * d.Cᴴ) a a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    have e2 := congrArg Complex.im (congrFun (congrFun hskew' a) a)
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, e, smul_eq_mul] at e2
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat] at e2
    rw [← hdiag a]
    linarith
  have hQs : ∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a := fun a b => by
    have hya : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy a).ne'
    have hyb : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy b).ne'
    simp only [RespData.Qd, RespData.mass, of_apply, hGsym a b]
    push_cast
    field_simp
  refine ⟨hmass, fun a b => ?_, ds_opNormLe_one hskew, hrow, hQs⟩
  have := congrFun (congrFun hsym a) b
  rwa [transpose_apply] at this

end BranchWard

section BranchP

variable {l : ℕ} [NeZero l]
variable {N E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}

open Filter Topology ComplexConjugate

private theorem dw_y_pos (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (a : Site l) :
    0 < (ν p a).im :=
  (hb.2.2 p hp).2.2 a

private theorem dw_C_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) : ContDiffAt ℝ 2 (fun p' => (branchData N E γ ν p').C a b) p := by
  have hy : ∀ x, 0 < (ν p x).im := fun x => dw_y_pos hb hp x
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((dg_sqrt_smooth (hy x)).comp p (dg_y_smooth hγ hb hp x))
  exact ((hBs.mul (hSs a)).mul (dg_stateG_smooth hγ hb hp a b)).mul (hSs b)

private theorem dw_mass_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) : ContDiffAt ℝ 2 (fun p' => (branchData N E γ ν p').mass a) p := by
  have hr : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / N) p :=
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).div_const _).contDiffAt
  exact hr.mul ((dg_y_smooth hγ hb hp a).pow 2)

private theorem dw_normSq_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => ‖(branchData N E γ ν p').C a b‖ ^ 2) p := by
  have hC := dw_C_smooth (N := N) hγ hb hp a b
  have h0 : ContDiffAt ℝ 2 (fun p' => ((branchData N E γ ν p').C a b *
      conj ((branchData N E γ ν p').C a b)).re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p
      (hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC))
  have he : (fun p' => ((branchData N E γ ν p').C a b * conj ((branchData N E γ ν p').C a b)).re) =
      fun p' => ‖(branchData N E γ ν p').C a b‖ ^ 2 := funext fun p' => by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact he ▸ h0

private theorem dw_mass_pos (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (hN : 0 < N) (a : Site l) : 0 < (branchData N E γ ν p).mass a := by
  have h1 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have h2 := dw_y_pos hb hp a
  exact mul_pos (div_pos h1 hN) (pow_pos h2 2)

private theorem dw_P_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (hN : 0 < N) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData N E γ ν p').P x z) p := by
  have hm := fun a => dw_mass_smooth (N := N) hγ hb hp a
  have hn := dw_normSq_smooth (N := N) hγ hb hp x z
  have hpos := fun a => dw_mass_pos hγ hb hp hN a
  have hd : ContDiffAt ℝ 2 (fun p' => (branchData N E γ ν p').m *
      (branchData N E γ ν p').mass x * (branchData N E γ ν p').mass z) p :=
    (contDiffAt_const.mul (hm x)).mul (hm z)
  exact (hm z).mul (hn.div hd (by
    have := mul_pos (mul_pos hN (hpos x)) (hpos z)
    exact this.ne'))

private theorem dw_PC_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (hN : 0 < N) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p (dw_P_smooth hγ hb hp hN x z)

private theorem dw_massC_smooth (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((branchData N E γ ν p').mass a : ℝ) : ℂ)) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p (dw_mass_smooth hγ hb hp a)

/-- Near a state of the branch, `P_xz c_x = C_xz C̄_xz / N`. -/
private theorem dw_Pmass_ev (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (hN : 0 < N) (x z : Site l) :
    (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ) *
      (((branchData N E γ ν p').mass x : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun p' => (N : ℂ)⁻¹ * ((branchData N E γ ν p').C x z *
        conj ((branchData N E γ ν p').C x z)) := by
  filter_upwards [hb.1.mem_nhds hp] with p' hp'
  have hx := dw_mass_pos hγ hb hp' hN x
  have hz := dw_mass_pos hγ hb hp' hN z
  have hm : (branchData N E γ ν p').m = N := rfl
  rw [Complex.mul_conj', ← Complex.ofReal_pow]
  simp only [RespData.P, RespData.D, hm]
  push_cast
  have hx' : ((branchData N E γ ν p').mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hz' : ((branchData N E γ ν p').mass z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  field_simp

omit [NeZero l] in
private theorem dw_P_alg {ι : Type*} [Fintype ι] (Nn c P C Cb K Kb gP gc gC gCb vx vz : ℂ)
    (a b X Xb nP nc nC nCb : ι → ℂ) (hc : c ≠ 0) (hNn : Nn ≠ 0)
    (hPc : Nn * P * c = C * Cb)
    (hnc : ∀ j, nc j = c * (2 * a j))
    (hgc : gc = c * (-1 + 2 * vx + ∑ j, a j ^ 2))
    (hnC : ∀ j, nC j = X j + (a j + b j) / 2 * C)
    (hnCb : ∀ j, nCb j = Xb j + (a j + b j) / 2 * Cb)
    (hgC : gC = -C + K + ((vx + vz) / 2 - (∑ j, (a j - b j) ^ 2) / 8) * C +
      (∑ j, (a j + b j) * X j) / 2)
    (hgCb : gCb = -Cb + Kb + ((vx + vz) / 2 - (∑ j, (a j - b j) ^ 2) / 8) * Cb +
      (∑ j, (a j + b j) * Xb j) / 2)
    (key1 : ∀ j, nP j * c + P * nc j = Nn⁻¹ * (nC j * Cb + C * nCb j))
    (key2 : gP * c + P * gc + ∑ j, nP j * nc j =
      Nn⁻¹ * (gC * Cb + C * gCb + ∑ j, nC j * nCb j)) :
    (∀ j, Nn * c * nP j = Cb * X j + C * Xb j + (b j - a j) * (C * Cb)) ∧
    Nn * c * (gP + P) = Cb * K + C * Kb + C * Cb * (vz - vx) +
      ∑ j, (X j * Xb j + (b j - a j) * (Cb * X j + C * Xb j) + C * Cb * (a j * (a j - b j))) := by
  have h1 : ∀ j, Nn * c * nP j = Cb * X j + C * Xb j + (b j - a j) * (C * Cb) := fun j => by
    have k : Nn * (nP j * c + P * nc j) = nC j * Cb + C * nCb j := by
      rw [key1 j, ← mul_assoc, mul_inv_cancel₀ hNn, one_mul]
    rw [hnc, hnC, hnCb] at k
    linear_combination k - 2 * a j * hPc
  refine ⟨h1, ?_⟩
  have k2 : Nn * (gP * c + P * gc + ∑ j, nP j * nc j) =
      gC * Cb + C * gCb + ∑ j, nC j * nCb j := by
    rw [key2, ← mul_assoc, mul_inv_cancel₀ hNn, one_mul]
  have r6 : Nn * ∑ j, nP j * nc j = ∑ j, (Cb * X j + C * Xb j + (b j - a j) * (C * Cb)) *
      (2 * a j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h1 j, hnc]
    ring
  have r5 : ∑ j, nC j * nCb j = ∑ j, (X j + (a j + b j) / 2 * C) * (Xb j + (a j + b j) / 2 * Cb) :=
    Finset.sum_congr rfl fun j _ => by rw [hnC, hnCb]
  have rT : ∑ j, (X j * Xb j + (b j - a j) * (Cb * X j + C * Xb j) +
      C * Cb * (a j * (a j - b j))) =
      (∑ j, (X j + (a j + b j) / 2 * C) * (Xb j + (a j + b j) / 2 * Cb)) -
        (∑ j, (Cb * X j + C * Xb j + (b j - a j) * (C * Cb)) * (2 * a j)) +
        (Cb * (∑ j, (a j + b j) * X j) + C * ∑ j, (a j + b j) * Xb j) / 2 -
        C * Cb * (∑ j, (a j - b j) ^ 2) / 4 - C * Cb * ∑ j, a j ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hgc, hgC, hgCb, r5] at k2
  rw [rT]
  linear_combination k2 - r6 + (2 - 2 * vx - ∑ j, a j ^ 2) * hPc

/-- The noise and drift of `P_xz` on a branch, multiplied by `N c_x`. -/
private theorem dw_P_jets (hγ : 0 < γ) (hb : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hN : 0 < N) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det) {d : RespData l}
    (hd : branchData N E γ ν p = d) (x z : Site l) :
    (∀ j, (N : ℂ) * (d.mass x : ℂ) *
        noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j =
      conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))) ∧
    (N : ℂ) * (d.mass x : ℂ) *
        (gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p + (d.P x z : ℂ)) =
      conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z) +
        d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
        ∑ j, (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))) := by
  have hC := dw_C_smooth (N := N) hγ hb hp x z
  have hCC : ContDiffAt ℝ 2 (fun p' => (branchData N E γ ν p').C x z *
      conj ((branchData N E γ ν p').C x z)) p :=
    hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC)
  have hR := fun j => dg_C_response hγ hb hp hN hdet j x z
  have hM := fun j => dg_logY_response hγ hb hp hN hdet j x
  have hS := ds_normSq_rule hγ hC
  have hK := ds_smul_rule hγ ((N : ℂ)⁻¹) hCC
  have hE := ds_congr γ (dw_Pmass_ev hγ hb hp hN x z)
  have hPr := dg_prod_rule hγ (dw_PC_smooth hγ hb hp hN x z) (dw_massC_smooth (N := N) hγ hb hp x)
  have hPc : (N : ℂ) * (d.P x z : ℂ) * (d.mass x : ℂ) = d.C x z * conj (d.C x z) := by
    have := (dw_Pmass_ev hγ hb hp hN x z).eq_of_nhds
    simp only [hd] at this
    rw [mul_assoc, this, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hN.ne'),
      one_mul]
  have hc0 : (d.mass x : ℂ) ≠ 0 := by
    rw [← hd]
    exact Complex.ofReal_ne_zero.mpr (dw_mass_pos hγ hb hp hN x).ne'
  have alg := dw_P_alg (N : ℂ) (d.mass x : ℂ) (d.P x z : ℂ) (d.C x z) (conj (d.C x z))
    ((d.C * d.Vc * d.C) x z) (conj ((d.C * d.Vc * d.C) x z))
    (gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p)
    (gen γ (fun p' => (((branchData N E γ ν p').mass x : ℝ) : ℂ)) p)
    (gen γ (fun p' => (branchData N E γ ν p').C x z) p)
    (conj (gen γ (fun p' => (branchData N E γ ν p').C x z) p))
    ((d.v x).im : ℂ) ((d.v z).im : ℂ) (fun j => ((d.u j x).im : ℂ)) (fun j => ((d.u j z).im : ℂ))
    (fun j => d.Nxi j x z) (fun j => conj (d.Nxi j x z))
    (fun j => noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j)
    (fun j => noiseCoef γ (fun p' => (((branchData N E γ ν p').mass x : ℝ) : ℂ)) p j)
    (fun j => noiseCoef γ (fun p' => (branchData N E γ ν p').C x z) p j)
    (fun j => conj (noiseCoef γ (fun p' => (branchData N E γ ν p').C x z) p j))
    hc0 (Complex.ofReal_ne_zero.mpr hN.ne') hPc
    (fun j => by rw [(hM j).2.2.1, hd]; push_cast; ring)
    (by rw [(hM x).2.2.2, hd]; push_cast; ring)
    (fun j => by rw [(hR j).1, hd]; push_cast; ring)
    (fun j => by rw [(hR j).1, hd]; simp only [map_add, map_mul, Complex.conj_ofReal]; push_cast; ring)
    (by rw [(hR x).2, hd]; push_cast; ring)
    (by
      rw [(hR x).2, hd]
      simp only [map_add, map_mul, map_neg, map_div₀, map_sum, Complex.conj_ofReal,
        map_ofNat]
      push_cast; ring)
    (fun j => by
      subst hd
      rw [← hPr.1 j, hE.1 j, hK.1 j, hS.1 j])
    (by
      subst hd
      rw [← hPr.2, hE.2, hK.2, hS.2])
  exact ⟨fun j => by simpa using alg.1 j, by simpa using alg.2⟩

end BranchP

section RowBounds

open Filter Topology ComplexConjugate

section Generic

variable {L : ℕ} [NeZero L]

private theorem dw_min_sub (u w : ZMod L) : min (u - w).val (w - u).val ≤ u.val + w.val := by
  rcases le_total w.val u.val with h | h
  · rw [ZMod.val_sub h]
    exact (min_le_left _ _).trans (by omega)
  · rw [ZMod.val_sub h]
    exact (min_le_right _ _).trans (by omega)

private theorem dw_cyc_comm (a b : ZMod L) : cyclicDist a b = cyclicDist b a := by
  rw [cyclicDist, cyclicDist, min_comm]

private theorem dw_cyc_triangle (x y z : ZMod L) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  unfold cyclicDist
  have e1 : x - z = (x - y) + (y - z) := by ring
  have e2 : z - x = (y - x) + (z - y) := by ring
  have e3 : x - z = (x - y) - (z - y) := by ring
  have e4 : z - x = (z - y) - (x - y) := by ring
  have e5 : x - z = (y - z) - (y - x) := by ring
  have e6 : z - x = (y - x) - (y - z) := by ring
  rcases min_cases (x - y).val (y - x).val with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
  rcases min_cases (y - z).val (z - y).val with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2]
  · exact (min_le_left _ _).trans (e1 ▸ ZMod.val_add_le _ _)
  · have := dw_min_sub (x - y) (z - y)
    rwa [← e3, ← e4] at this
  · have := dw_min_sub (y - x) (y - z)
    rwa [← e6, ← e5, min_comm] at this
  · exact (min_le_right _ _).trans (e2 ▸ ZMod.val_add_le _ _)

private theorem dw_dist_comm (x y : Site L) : torusDist x y = torusDist y x := by
  rw [torusDist, torusDist, dw_cyc_comm x.1, dw_cyc_comm x.2]

private theorem dw_dist_triangle (x y z : Site L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := dw_cyc_triangle x.1 y.1 z.1
  have h2 := dw_cyc_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

private theorem dw_dist_self (x : Site L) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- Submultiplicativity of the weights `(1 + r)^k`. -/
private theorem dw_weight_sub {ar : ℝ} (har : 0 < ar) (k : ℕ) (x y z : Site L) :
    (1 + (torusDist x z : ℝ) / ar) ^ k ≤
      (1 + (torusDist x y : ℝ) / ar) ^ k * (1 + (torusDist y z : ℝ) / ar) ^ k := by
  rw [← mul_pow]
  have h0 : 0 ≤ (torusDist x y : ℝ) / ar := by positivity
  have h1 : 0 ≤ (torusDist y z : ℝ) / ar := by positivity
  have ht : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
    exact_mod_cast dw_dist_triangle x y z
  have h2 : (torusDist x z : ℝ) / ar ≤ (torusDist x y : ℝ) / ar + (torusDist y z : ℝ) / ar := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right ht har.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg h0 h1]

end Generic

section Ineq

variable {ι κ : Type*} [Fintype ι]

/-- Minkowski's inequality for the `ℓ²` norm of a finite sum of vectors. -/
private theorem dw_mink (s : Finset κ) (h : κ → ι → ℂ) :
    Real.sqrt (∑ j, ‖∑ z ∈ s, h z j‖ ^ 2) ≤ ∑ z ∈ s, Real.sqrt (∑ j, ‖h z j‖ ^ 2) := by
  classical
  have key : ∀ (a : ι → ℂ), ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ =
      Real.sqrt (∑ j, ‖a j‖ ^ 2) := fun a => by
    rw [EuclideanSpace.norm_eq]
  have hs : (WithLp.toLp 2 (fun j => ∑ z ∈ s, h z j) : EuclideanSpace ℂ ι) =
      ∑ z ∈ s, (WithLp.toLp 2 (h z) : EuclideanSpace ℂ ι) := by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [← ih, ← WithLp.toLp_add]
      rfl
  rw [← key, hs]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun z _ => key (h z)

/-- A vector whose pairings with real unit vectors are at most `M` has `ℓ²` norm at most
`√2 M`. -/
private theorem dw_dual (L : ι → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ θ : ι → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * L j‖ ≤ M) :
    ∑ j, ‖L j‖ ^ 2 ≤ 2 * M ^ 2 := by
  have part : ∀ R : ι → ℝ, (∀ θ : ι → ℝ, ∑ j, θ j ^ 2 = 1 → |∑ j, θ j * R j| ≤ M) →
      ∑ j, R j ^ 2 ≤ M ^ 2 := fun R hR => by
    set s := ∑ j, R j ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have hq := Real.sqrt_pos.2 h0
      have hθ : ∑ j, (R j / Real.sqrt s) ^ 2 = 1 := by
        simp only [div_pow]
        rw [← Finset.sum_div, Real.sq_sqrt hs0, ← hs]
        exact div_self h0.ne'
      have h1 := hR _ hθ
      have e : ∑ j, R j / Real.sqrt s * R j = Real.sqrt s := by
        have : ∑ j, R j / Real.sqrt s * R j = s / Real.sqrt s := by
          rw [hs, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, Real.div_sqrt]
      rw [e, abs_of_pos hq] at h1
      have := pow_le_pow_left₀ hq.le h1 2
      rwa [Real.sq_sqrt hs0] at this
  have hre := part (fun j => (L j).re) fun θ hθ => by
    have h1 := h θ hθ
    have e : ∑ j, θ j * (L j).re = (∑ j, (θ j : ℂ) * L j).re := by
      simp [Complex.re_sum, Complex.mul_re]
    rw [e]
    exact (Complex.abs_re_le_norm _).trans h1
  have him := part (fun j => (L j).im) fun θ hθ => by
    have h1 := h θ hθ
    have e : ∑ j, θ j * (L j).im = (∑ j, (θ j : ℂ) * L j).im := by
      simp [Complex.im_sum, Complex.mul_im]
    rw [e]
    exact (Complex.abs_im_le_norm _).trans h1
  have e : ∀ j, ‖L j‖ ^ 2 = (L j).re ^ 2 + (L j).im ^ 2 := fun j => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [e, Finset.sum_add_distrib]
  linarith

end Ineq

/-- Minkowski's inequality for two vectors. -/
private theorem dw_mink2 {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    Real.sqrt (∑ j, ‖a j + b j‖ ^ 2) ≤
      Real.sqrt (∑ j, ‖a j‖ ^ 2) + Real.sqrt (∑ j, ‖b j‖ ^ 2) := by
  have h := dw_mink (Finset.univ : Finset (Fin 2)) (fun i j => if i = 0 then a j else b j)
  simpa [Fin.sum_univ_two] using h

section Bounds

variable {l : ℕ} [NeZero l] (d : RespData l)

private theorem dw_P_eq (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := by
  have h1 := (hmass x).ne'
  have h2 := (hmass z).ne'
  simp only [RespData.P, RespData.D]
  field_simp

private theorem dw_P_nonneg (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    0 ≤ d.P x z := by
  rw [dw_P_eq d hm hmass]
  have := hmass x
  positivity

private theorem dw_P_row (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) (x : Site l) :
    ∑ z, d.P x z = 1 := by
  simp only [dw_P_eq d hm hmass, ← Finset.sum_div, hrow x]
  exact div_self (mul_pos hm (hmass x)).ne'

private theorem dw_C_sq (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    ‖d.C x z‖ ^ 2 = d.m * d.mass x * d.P x z := by
  rw [dw_P_eq d hm hmass]
  have := mul_pos hm (hmass x)
  have := (hmass x).ne'
  field_simp

private theorem dw_N0_sq (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (j x z : Site l) :
    ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x * (d.P x j * d.P j z) := by
  have e : d.N0 j x z = -(d.C x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * d.C j z) := by
    rw [RespData.N0, Matrix.neg_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    rw [Finset.sum_eq_single j]
    · simp [RespData.Zdir]
    · intro b _ hb
      simp [RespData.Zdir, hb]
    · simp
  have hj := mul_pos hm (hmass j)
  have hj' := (hmass j).ne'
  rw [e, norm_neg, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_pow, Real.sq_sqrt hj.le, dw_C_sq d hm hmass, dw_C_sq d hm hmass]
  field_simp

/-- The pairing of the noise directions `ξ(j)` with a vector `φ`. -/
private theorem dw_xi_pair {C₀ : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (φ : Site l → ℂ) :
    ∑ j, ‖∑ a, φ a * d.ξ j a‖ ^ 2 ≤ 2 * (C₀ ^ 2 / d.m * ∑ a, ‖φ a‖ ^ 2 / d.mass a) := by
  have hA : 0 ≤ ∑ a, ‖φ a‖ ^ 2 / d.mass a :=
    Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hmass a).le
  have hB : 0 ≤ C₀ ^ 2 / d.m := div_nonneg (sq_nonneg _) hm.le
  have h := dw_dual (fun j => ∑ a, φ a * d.ξ j a)
    (M := Real.sqrt (C₀ ^ 2 / d.m * ∑ a, ‖φ a‖ ^ 2 / d.mass a)) (Real.sqrt_nonneg _)
    fun θ hθ => by
      have e : ∑ j, (θ j : ℂ) * ∑ a, φ a * d.ξ j a =
          ∑ a, φ a * ∑ j, (θ j : ℂ) * d.ξ j a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      set X : Site l → ℂ := fun a => ∑ j, (θ j : ℂ) * d.ξ j a
      have h1 : ‖∑ a, φ a * X a‖ ≤ ∑ a, (‖φ a‖ / Real.sqrt (d.mass a)) *
          (Real.sqrt (d.mass a) * ‖X a‖) := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        have := Real.sqrt_pos.2 (hmass a)
        rw [norm_mul]
        field_simp
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖φ a‖ / Real.sqrt (d.mass a))
        (fun a => Real.sqrt (d.mass a) * ‖X a‖)
      have e1 : ∑ a, (‖φ a‖ / Real.sqrt (d.mass a)) ^ 2 = ∑ a, ‖φ a‖ ^ 2 / d.mass a :=
        Finset.sum_congr rfl fun a _ => by rw [div_pow, Real.sq_sqrt (hmass a).le]
      have e2 : ∑ a, (Real.sqrt (d.mass a) * ‖X a‖) ^ 2 = ∑ a, d.mass a * ‖X a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt (hmass a).le]
      rw [e1, e2] at h2
      refine h1.trans (h2.trans ?_)
      calc Real.sqrt (∑ a, ‖φ a‖ ^ 2 / d.mass a) * Real.sqrt (∑ a, d.mass a * ‖X a‖ ^ 2) ≤
          Real.sqrt (∑ a, ‖φ a‖ ^ 2 / d.mass a) * Real.sqrt (C₀ ^ 2 / d.m) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hξ θ hθ)) (Real.sqrt_nonneg _)
        _ = _ := by rw [Real.sqrt_mul hB, mul_comm]
  rwa [Real.sq_sqrt (mul_nonneg hB hA)] at h

private theorem dw_Nxi_split (hdet : IsUnit (1 - d.Qd).det) (j a b : Site l) :
    d.Nxi j a b = d.N0 j a b + d.N1 j a b := by
  have e : d.Nxi j = d.N0 j + d.N1 j := by
    simp only [RespData.Nxi, RespData.N0, RespData.N1, dg_xi d hdet j]
    have hdg : diagonal (d.Zdir j - d.u j) = diagonal (d.Zdir j) - diagonal (d.u j) :=
      (diagonal_sub _ _).symm
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [e, Matrix.add_apply]

private theorem dw_mdm (M M' : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * M') a b = ∑ x, M a x * w x * M' x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

private theorem dw_Nxi_sq {C₀ : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m) (x z : Site l) :
    ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ 2 * C₀ ^ 2 * (d.m * d.mass x * ∑ y, d.P x y * d.P y z) := by
  have e : ∀ j, ‖d.Nxi j x z‖ = ‖∑ a, (d.C x a * d.C a z) * d.ξ j a‖ := fun j => by
    rw [RespData.Nxi, Matrix.neg_apply, norm_neg, dw_mdm]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  refine (dw_xi_pair d hm hmass hξ _).trans (le_of_eq ?_)
  have e2 : ∀ a, ‖d.C x a * d.C a z‖ ^ 2 / d.mass a =
      d.m * d.m * d.mass x * (d.P x a * d.P a z) := fun a => by
    have := (hmass a).ne'
    rw [norm_mul, mul_pow, dw_C_sq d hm hmass, dw_C_sq d hm hmass]
    field_simp
  simp only [e2, ← Finset.mul_sum]
  field_simp

private theorem dw_N1_row {Cw ε : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C b a = d.C a b) (hop : OpNormLe d.C 1)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε) (x : Site l) :
    ∑ z, ∑ j, ‖d.N1 j x z‖ ^ 2 ≤ Cw * ε * (d.m * d.mass x) := by
  rw [Finset.sum_comm]
  have h1 : ∀ j, ∑ z, ‖d.N1 j x z‖ ^ 2 ≤ ∑ a, ‖d.C x a‖ ^ 2 * ‖d.u j a‖ ^ 2 := fun j => by
    have e : ∀ z, d.N1 j x z = (d.C *ᵥ fun a => d.C x a * d.u j a) z := fun z => by
      rw [RespData.N1, dw_mdm, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun a _ => by rw [hCs a z]; ring
    simp only [e]
    refine (hop _).trans (le_of_eq ?_)
    rw [one_pow, one_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  calc ∑ a, ‖d.C x a‖ ^ 2 * ∑ j, ‖d.u j a‖ ^ 2 ≤ ∑ a, ‖d.C x a‖ ^ 2 * (Cw * ε) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hu a) (sq_nonneg _)
    _ = Cw * ε * (d.m * d.mass x) := by rw [← Finset.sum_mul, hrow x, mul_comm]

private theorem dw_B_symm (hCs : ∀ a b, d.C b a = d.C a b) (a b : Site l) : d.B b a = d.B a b := by
  simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hCs]; ring

private theorem dw_K_row {V Bn : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hCs : ∀ a b, d.C b a = d.C a b) (hop : OpNormLe d.C 1)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hv : ∀ y, ‖d.v y‖ ≤ V) (hB : OpNormLe d.B Bn) (hBn : 0 ≤ Bn) (x : Site l) :
    ∑ z, ‖(d.C * d.Vc * d.C) x z‖ ^ 2 ≤ (V + Bn) ^ 2 * (d.m * d.mass x) := by
  set g : Site l → ℂ := fun a => (d.C * d.Vc) x a with hg
  have e : ∀ z, (d.C * d.Vc * d.C) x z = (d.C *ᵥ g) z := fun z => by
    rw [Matrix.mul_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by rw [hCs]; ring
  simp only [e]
  refine (hop g).trans ?_
  rw [one_pow, one_mul]
  have eg : ∀ a, g a = d.v a * d.C x a + (d.B *ᵥ fun b => d.C x b) a := fun a => by
    simp only [hg, Matrix.mul_apply, RespData.Vc, Matrix.add_apply, diagonal_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mulVec, dotProduct]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ => by rw [dw_B_symm d hCs]; ring
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv x)
  have hc0 : 0 ≤ d.m * d.mass x := (mul_pos hm (hmass x)).le
  have h1 : Real.sqrt (∑ a, ‖d.v a * d.C x a‖ ^ 2) ≤ V * Real.sqrt (d.m * d.mass x) := by
    rw [← hrow x, ← Real.sqrt_sq hV, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)
  have h2 : Real.sqrt (∑ a, ‖(d.B *ᵥ fun b => d.C x b) a‖ ^ 2) ≤
      Bn * Real.sqrt (d.m * d.mass x) := by
    rw [← hrow x, ← Real.sqrt_sq hBn, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hB _)
  have h3 := (dw_mink2 (fun a => d.v a * d.C x a) (d.B *ᵥ fun b => d.C x b)).trans
    (add_le_add h1 h2)
  simp only [← eg] at h3
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), ← add_mul, mul_pow,
    Real.sq_sqrt hc0] at h4
  exact h4

private theorem dw_WP {W : Site l → Site l → ℝ} {KW : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (hW0 : ∀ x z, 0 ≤ W x z) (x : Site l) :
    ∑ z, W x z * d.P x z ≤ Real.sqrt KW := by
  have hP := dw_P_nonneg d hm hmass
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => W x z * Real.sqrt (d.P x z))
    (fun z => Real.sqrt (d.P x z))
  have e1 : ∀ z, W x z * Real.sqrt (d.P x z) * Real.sqrt (d.P x z) = W x z * d.P x z :=
    fun z => by rw [mul_assoc, Real.mul_self_sqrt (hP x z)]
  have e2 : ∀ z, (W x z * Real.sqrt (d.P x z)) ^ 2 = W x z ^ 2 * d.P x z := fun z => by
    rw [mul_pow, Real.sq_sqrt (hP x z)]
  have e3 : ∀ z, Real.sqrt (d.P x z) ^ 2 = d.P x z := fun z => Real.sq_sqrt (hP x z)
  simp only [e1, e2, e3, dw_P_row d hm hmass hrow x, Real.sqrt_one, mul_one] at h
  exact h.trans (Real.sqrt_le_sqrt (hKW x))

private theorem dw_WP2 {W : Site l → Site l → ℝ} {KW : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (hW0 : ∀ x z, 0 ≤ W x z)
    (hWs : ∀ x y z, W x z ≤ W x y * W y z) (x : Site l) :
    ∑ z, W x z ^ 2 * ∑ y, d.P x y * d.P y z ≤ KW ^ 2 := by
  have hP := dw_P_nonneg d hm hmass
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  calc ∑ z, W x z ^ 2 * ∑ y, d.P x y * d.P y z
      ≤ ∑ z, ∑ y, (W x y ^ 2 * d.P x y) * (W y z ^ 2 * d.P y z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have h1 : W x z ^ 2 ≤ W x y ^ 2 * W y z ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hW0 x z) (hWs x y z) 2
        have := mul_nonneg (hP x y) (hP y z)
        nlinarith
    _ = ∑ y, (W x y ^ 2 * d.P x y) * ∑ z, W y z ^ 2 * d.P y z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ ≤ ∑ y, (W x y ^ 2 * d.P x y) * KW :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hKW y)
          (mul_nonneg (sq_nonneg _) (hP x y))
    _ ≤ KW ^ 2 := by rw [← Finset.sum_mul, sq]; exact mul_le_mul_of_nonneg_right (hKW x) hK0

private theorem dw_P2_row (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) (x : Site l) :
    ∑ z, ∑ y, d.P x y * d.P y z = 1 := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, dw_P_row d hm hmass hrow, mul_one]

private theorem dw_mconj (X : ℂ) : X * conj X = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem dw_sqdiff (X Y : ℂ) : ‖X * conj X - Y * conj Y‖ ≤ ‖X - Y‖ * (‖X‖ + ‖Y‖) := by
  rw [dw_mconj, dw_mconj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e : ‖X‖ ^ 2 - ‖Y‖ ^ 2 = (‖X‖ - ‖Y‖) * (‖X‖ + ‖Y‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg X) (norm_nonneg Y))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le X Y)
    (add_nonneg (norm_nonneg X) (norm_nonneg Y))

/-- The pointwise form of the drift bound of `P`. -/
private theorem dw_line1_pt {V : ℝ} (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hdet : IsUnit (1 - d.Qd).det) (hv : ∀ y, ‖d.v y‖ ≤ V) (x z : Site l) (g : ℂ)
    (hg : (d.m : ℂ) * (d.mass x : ℂ) * (g + (d.P x z : ℂ)) =
      conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z) +
        d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
        ∑ j, (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ))))) :
    d.m * d.mass x * |g.re + d.P x z - ∑ y, d.P x y * d.P y z| ≤
      2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ + 2 * V * ‖d.C x z‖ ^ 2 +
        (∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖)) +
        (∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖)) +
        ‖d.C x z‖ ^ 2 * ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im| := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set w : ℂ := (d.m : ℂ) * (d.mass x : ℂ) * (g + (d.P x z : ℂ)) -
    ∑ j, d.N0 j x z * conj (d.N0 j x z) with hw
  have hN0 : ∑ j, ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x * ∑ y, d.P x y * d.P y z := by
    simp only [dw_N0_sq d hm hmass, ← Finset.mul_sum]
  have hre : w.re = d.m * d.mass x * (g.re + d.P x z - ∑ y, d.P x y * d.P y z) := by
    rw [hw, Complex.sub_re, Complex.re_sum]
    simp only [dw_mconj, Complex.ofReal_re, hN0]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    ring
  have hw2 : w = (conj (d.C x z) * (d.C * d.Vc * d.C) x z +
        d.C x z * conj ((d.C * d.Vc * d.C) x z)) +
      d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
      ∑ j, ((d.Nxi j x z * conj (d.Nxi j x z) - d.N0 j x z * conj (d.N0 j x z)) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
        d.C x z * conj (d.C x z) *
          (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))) := by
    rw [hw, hg]
    have e : ∀ j, (d.Nxi j x z * conj (d.Nxi j x z) - d.N0 j x z * conj (d.N0 j x z)) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
        d.C x z * conj (d.C x z) *
          (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ))) =
        (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))) -
          d.N0 j x z * conj (d.N0 j x z) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib]
    ring
  have b1 : ‖conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z)‖ ≤
      2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_conj]
    ring
  have b2 : ‖d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ))‖ ≤
      2 * V * ‖d.C x z‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : |(d.v z).im - (d.v x).im| ≤ 2 * V := by
      have := Complex.abs_im_le_norm (d.v z)
      have := Complex.abs_im_le_norm (d.v x)
      have := hv z
      have := hv x
      rw [abs_le] at *
      constructor <;> linarith
    nlinarith [norm_nonneg (d.C x z), sq_nonneg ‖d.C x z‖]
  have b3 : ∀ j, ‖(d.Nxi j x z * conj (d.Nxi j x z) - d.N0 j x z * conj (d.N0 j x z)) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
        d.C x z * conj (d.C x z) *
          (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ)))‖ ≤
      ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) +
        |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) +
        ‖d.C x z‖ ^ 2 * (|(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) := fun j => by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · have := dw_sqdiff (d.Nxi j x z) (d.N0 j x z)
      rwa [dw_Nxi_split d hdet j x z, add_sub_cancel_left, ← dw_Nxi_split d hdet j x z] at this
    · rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
      simp only [norm_mul, Complex.norm_conj]
      ring
    · rw [norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      ring_nf
      exact le_refl _
  have hmw : d.m * d.mass x * |g.re + d.P x z - ∑ y, d.P x y * d.P y z| = |w.re| := by
    rw [hre, abs_mul, abs_of_pos hmc]
  rw [hmw]
  refine (Complex.abs_re_le_norm w).trans ?_
  rw [hw2]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => b3 j))).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  ring

omit [NeZero l] in
private theorem dw_cs {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    ∑ j, f j * g j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, g j ^ 2) :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem dw_im_sq {Cw ε : ℝ} (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε) (y : Site l) :
    ∑ j, (d.u j y).im ^ 2 ≤ Cw * ε := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hu y)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

/-- The drift error of `P` in the weighted row norm. -/
private theorem dw_line1 {C₀ Cw ε V Bn KW : ℝ} {W : Site l → Site l → ℝ}
    (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (hCs : ∀ a b, d.C b a = d.C a b)
    (hop : OpNormLe d.C 1) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hdet : IsUnit (1 - d.Qd).det) (hC₀ : 0 ≤ C₀)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (hCw : 0 ≤ Cw * ε) (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε)
    (hv : ∀ y, ‖d.v y‖ ≤ V) (hB : OpNormLe d.B Bn) (hBn : 0 ≤ Bn)
    (hW0 : ∀ x z, 0 ≤ W x z) (hWs : ∀ x y z, W x z ≤ W x y * W y z)
    (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (x : Site l) (gP : Site l → ℂ)
    (hg : ∀ z, (d.m : ℂ) * (d.mass x : ℂ) * (gP z + (d.P x z : ℂ)) =
      conj (d.C x z) * (d.C * d.Vc * d.C) x z + d.C x z * conj ((d.C * d.Vc * d.C) x z) +
        d.C x z * conj (d.C x z) * (((d.v z).im : ℂ) - ((d.v x).im : ℂ)) +
        ∑ j, (d.Nxi j x z * conj (d.Nxi j x z) +
          (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
            (conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) +
          d.C x z * conj (d.C x z) *
            (((d.u j x).im : ℂ) * (((d.u j x).im : ℂ) - ((d.u j z).im : ℂ))))) :
    ∑ z, W x z * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z| ≤
      2 * Real.sqrt KW * (V + Bn) + 2 * V * Real.sqrt KW +
        (2 * C₀ + 1) * KW * Real.sqrt (Cw * ε) +
        8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε) + 2 * Real.sqrt KW * (Cw * ε) := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set mc := d.m * d.mass x with hmcdef
  have hP := dw_P_nonneg d hm hmass
  have hV : 0 ≤ V := (norm_nonneg _).trans (hv x)
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  set P2 : Site l → ℝ := fun z => ∑ y, d.P x y * d.P y z with hP2
  have hP20 : ∀ z, 0 ≤ P2 z := fun z => Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (hP y z)
  have hWP := dw_WP d hm hmass hrow hKW hW0 x
  have hWP2 : ∑ z, W x z ^ 2 * P2 z ≤ KW ^ 2 := dw_WP2 d hm hmass hKW hW0 hWs x
  have hP2r : ∑ z, P2 z = 1 := dw_P2_row d hm hmass hrow x
  have hWC : ∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ mc * KW := by
    simp only [dw_C_sq d hm hmass]
    calc ∑ z, W x z ^ 2 * (mc * d.P x z) = mc * ∑ z, W x z ^ 2 * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * KW := mul_le_mul_of_nonneg_left (hKW x) hmc.le
  have hWC1 : ∑ z, W x z * ‖d.C x z‖ ^ 2 ≤ mc * Real.sqrt KW := by
    simp only [dw_C_sq d hm hmass]
    calc ∑ z, W x z * (mc * d.P x z) = mc * ∑ z, W x z * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * Real.sqrt KW := mul_le_mul_of_nonneg_left hWP hmc.le
  have hsN0 : ∀ z, Real.sqrt (∑ j, ‖d.N0 j x z‖ ^ 2) = Real.sqrt mc * Real.sqrt (P2 z) := by
    intro z
    simp only [dw_N0_sq d hm hmass, ← Finset.mul_sum]
    exact Real.sqrt_mul hmc.le _
  have hsNxi : ∀ z, Real.sqrt (∑ j, ‖d.Nxi j x z‖ ^ 2) ≤
      2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z)) := by
    intro z
    have h := dw_Nxi_sq d hm hmass hξ x z
    have h2 : ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hmc.le, Real.sq_sqrt (hP20 z)]
      have := mul_nonneg hmc.le (hP20 z)
      nlinarith [sq_nonneg C₀, mul_nonneg (sq_nonneg C₀) this]
    exact (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have hab : ∀ z, ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤ 4 * (Cw * ε) := by
    intro z
    have h1 := dw_im_sq d hu z
    have h2 := dw_im_sq d hu x
    calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
        ∑ j, (2 * (d.u j z).im ^ 2 + 2 * (d.u j x).im ^ 2) :=
          Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((d.u j z).im + (d.u j x).im)]
      _ ≤ 4 * (Cw * ε) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith
  have haa : ∀ z, ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im| ≤ 2 * (Cw * ε) := by
    intro z
    have h1 := dw_im_sq d hu z
    have h2 := dw_im_sq d hu x
    calc ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im| ≤
        ∑ j, (3 / 2 * (d.u j x).im ^ 2 + 1 / 2 * (d.u j z).im ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← abs_mul]
          refine (abs_le.2 ⟨?_, ?_⟩)
          · nlinarith [sq_nonneg ((d.u j x).im + (d.u j z).im),
              sq_nonneg ((d.u j x).im - (d.u j z).im)]
          · nlinarith [sq_nonneg ((d.u j x).im + (d.u j z).im),
              sq_nonneg ((d.u j x).im - (d.u j z).im)]
      _ ≤ 2 * (Cw * ε) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          linarith
  -- the five sums
  have A1 : ∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖) ≤
      mc * (2 * Real.sqrt KW * (V + Bn)) := by
    have h := dw_cs (fun z => W x z * ‖d.C x z‖) (fun z => ‖(d.C * d.Vc * d.C) x z‖)
    have hK := dw_K_row d hm hmass hCs hop hrow hv hB hBn x
    simp only [mul_pow] at h
    have e : ∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖) =
        2 * ∑ z, W x z * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    have h3 : Real.sqrt (∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2) *
        Real.sqrt (∑ z, ‖(d.C * d.Vc * d.C) x z‖ ^ 2) ≤
        Real.sqrt (mc * KW) * Real.sqrt ((V + Bn) ^ 2 * mc) :=
      mul_le_mul (Real.sqrt_le_sqrt hWC) (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have e2 : Real.sqrt (mc * KW) * Real.sqrt ((V + Bn) ^ 2 * mc) =
        mc * (Real.sqrt KW * (V + Bn)) := by
      rw [Real.sqrt_mul hmc.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have := Real.mul_self_sqrt hmc.le
      linear_combination (Real.sqrt KW * (V + Bn)) * this
    nlinarith
  have A2 : ∑ z, W x z * (2 * V * ‖d.C x z‖ ^ 2) ≤ mc * (2 * V * Real.sqrt KW) := by
    have e : ∑ z, W x z * (2 * V * ‖d.C x z‖ ^ 2) = 2 * V * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hWC1 (by linarith : 0 ≤ 2 * V)]
  have A3 : ∑ z, W x z * ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) ≤
      mc * ((2 * C₀ + 1) * KW * Real.sqrt (Cw * ε)) := by
    have hpt : ∀ z, ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) ≤
        Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * ((2 * C₀ + 1) * Real.sqrt mc * Real.sqrt (P2 z)) := by
      intro z
      have h1 := dw_cs (fun j => ‖d.N1 j x z‖) (fun j => ‖d.Nxi j x z‖)
      have h2 := dw_cs (fun j => ‖d.N1 j x z‖) (fun j => ‖d.N0 j x z‖)
      have e : ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖) =
          (∑ j, ‖d.N1 j x z‖ * ‖d.Nxi j x z‖) + ∑ j, ‖d.N1 j x z‖ * ‖d.N0 j x z‖ := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      have h3 := hsNxi z
      have h4 := hsN0 z
      have h0 := Real.sqrt_nonneg (∑ j, ‖d.N1 j x z‖ ^ 2)
      nlinarith [mul_le_mul_of_nonneg_left h3 h0]
    have hsum : ∑ z, W x z * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * Real.sqrt (P2 z) ≤
        KW * Real.sqrt (Cw * ε * mc) := by
      have h := dw_cs (fun z => W x z * Real.sqrt (P2 z))
        (fun z => Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2))
      have e1 : ∑ z, (W x z * Real.sqrt (P2 z)) ^ 2 = ∑ z, W x z ^ 2 * P2 z :=
        Finset.sum_congr rfl fun z _ => by rw [mul_pow, Real.sq_sqrt (hP20 z)]
      have e2 : ∑ z, Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) ^ 2 = ∑ z, ∑ j, ‖d.N1 j x z‖ ^ 2 :=
        Finset.sum_congr rfl fun z _ => Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      rw [e1, e2] at h
      have hN1 := dw_N1_row d hm hmass hCs hop hrow hu x
      have h5 : Real.sqrt (∑ z, W x z ^ 2 * P2 z) ≤ KW := by
        rw [← Real.sqrt_sq hK0]; exact Real.sqrt_le_sqrt hWP2
      calc ∑ z, W x z * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * Real.sqrt (P2 z)
          = ∑ z, W x z * Real.sqrt (P2 z) * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) :=
            Finset.sum_congr rfl fun z _ => by ring
        _ ≤ _ := h
        _ ≤ KW * Real.sqrt (Cw * ε * mc) :=
            mul_le_mul h5 (Real.sqrt_le_sqrt hN1) (Real.sqrt_nonneg _) hK0
    calc ∑ z, W x z * ∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖)
        ≤ ∑ z, W x z * (Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) *
            ((2 * C₀ + 1) * Real.sqrt mc * Real.sqrt (P2 z))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 x z)
      _ = (2 * C₀ + 1) * Real.sqrt mc *
            ∑ z, W x z * Real.sqrt (∑ j, ‖d.N1 j x z‖ ^ 2) * Real.sqrt (P2 z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (2 * C₀ + 1) * Real.sqrt mc * (KW * Real.sqrt (Cw * ε * mc)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = mc * ((2 * C₀ + 1) * KW * Real.sqrt (Cw * ε)) := by
          rw [Real.sqrt_mul hCw]
          have := Real.mul_self_sqrt hmc.le
          linear_combination ((2 * C₀ + 1) * KW * Real.sqrt (Cw * ε)) * this
  have A4 : ∑ z, W x z * ∑ j, |(d.u j z).im - (d.u j x).im| *
      (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) ≤ mc * (8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
    have hpt : ∀ z, ∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) ≤
        2 * ‖d.C x z‖ * (2 * Real.sqrt (Cw * ε) * (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z)))) := by
      intro z
      have h := dw_cs (fun j => |(d.u j z).im - (d.u j x).im|) (fun j => ‖d.Nxi j x z‖)
      simp only [sq_abs] at h
      have hs : Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) ≤ 2 * Real.sqrt (Cw * ε) := by
        have : Real.sqrt (4 * (Cw * ε)) = 2 * Real.sqrt (Cw * ε) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [← this]; exact Real.sqrt_le_sqrt (hab z)
      have e : ∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖) =
          2 * ‖d.C x z‖ * ∑ j, |(d.u j z).im - (d.u j x).im| * ‖d.Nxi j x z‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
      exact mul_le_mul hs (hsNxi z) (Real.sqrt_nonneg _) (by positivity)
    have hsum : ∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z) ≤ Real.sqrt (mc * KW) := by
      have h := dw_cs (fun z => W x z * ‖d.C x z‖) (fun z => Real.sqrt (P2 z))
      have e2 : ∑ z, Real.sqrt (P2 z) ^ 2 = 1 := by
        rw [← hP2r]; exact Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP20 z)
      simp only [mul_pow, e2, Real.sqrt_one, mul_one] at h
      exact h.trans (Real.sqrt_le_sqrt hWC)
    calc ∑ z, W x z * ∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖)
        ≤ ∑ z, W x z * (2 * ‖d.C x z‖ *
            (2 * Real.sqrt (Cw * ε) * (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 x z)
      _ = 8 * C₀ * Real.sqrt (Cw * ε) * Real.sqrt mc *
            ∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 8 * C₀ * Real.sqrt (Cw * ε) * Real.sqrt mc * Real.sqrt (mc * KW) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = mc * (8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
          rw [Real.sqrt_mul hmc.le]
          have := Real.mul_self_sqrt hmc.le
          linear_combination (8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε)) * this
  have A5 : ∑ z, W x z * (‖d.C x z‖ ^ 2 *
      ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) ≤
      mc * (2 * Real.sqrt KW * (Cw * ε)) := by
    calc ∑ z, W x z * (‖d.C x z‖ ^ 2 * ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|)
        ≤ ∑ z, W x z * (‖d.C x z‖ ^ 2 * (2 * (Cw * ε))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (haa z) (sq_nonneg _)) (hW0 x z)
      _ = 2 * (Cw * ε) * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 2 * (Cw * ε) * (mc * Real.sqrt KW) := mul_le_mul_of_nonneg_left hWC1 (by positivity)
      _ = mc * (2 * Real.sqrt KW * (Cw * ε)) := by ring
  have htot : mc * ∑ z, W x z * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z| ≤
      mc * (2 * Real.sqrt KW * (V + Bn) + 2 * V * Real.sqrt KW +
        (2 * C₀ + 1) * KW * Real.sqrt (Cw * ε) +
        8 * C₀ * Real.sqrt KW * Real.sqrt (Cw * ε) + 2 * Real.sqrt KW * (Cw * ε)) := by
    rw [Finset.mul_sum]
    calc ∑ z, mc * (W x z * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z|)
        = ∑ z, W x z * (mc * |(gP z).re + d.P x z - ∑ y, d.P x y * d.P y z|) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖ + 2 * V * ‖d.C x z‖ ^ 2 +
          (∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖)) +
          (∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖)) +
          ‖d.C x z‖ ^ 2 * ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (dw_line1_pt d hm hmass hdet hv x z (gP z) (hg z)) (hW0 x z)
      _ = (∑ z, W x z * (2 * ‖d.C x z‖ * ‖(d.C * d.Vc * d.C) x z‖)) +
          (∑ z, W x z * (2 * V * ‖d.C x z‖ ^ 2)) +
          (∑ z, W x z * (∑ j, ‖d.N1 j x z‖ * (‖d.Nxi j x z‖ + ‖d.N0 j x z‖))) +
          (∑ z, W x z * (∑ j, |(d.u j z).im - (d.u j x).im| * (2 * ‖d.C x z‖ * ‖d.Nxi j x z‖))) +
          ∑ z, W x z * (‖d.C x z‖ ^ 2 *
            ∑ j, |(d.u j x).im| * |(d.u j x).im - (d.u j z).im|) := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left htot hmc

/-- The noise of `P` in the weighted row norm. -/
private theorem dw_line2 {C₀ Cw ε KW : ℝ} {W : Site l → Site l → ℝ}
    (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hC₀ : 0 ≤ C₀)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (hCw : 0 ≤ Cw * ε) (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε)
    (hW0 : ∀ x z, 0 ≤ W x z) (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW) (x : Site l)
    (nP : Site l → Site l → ℂ)
    (hn : ∀ z j, (d.m : ℂ) * (d.mass x : ℂ) * nP z j =
      conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))) :
    ∑ z, W x z * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) ≤
      4 * C₀ * Real.sqrt KW + 2 * Real.sqrt KW * Real.sqrt (Cw * ε) := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set mc := d.m * d.mass x with hmcdef
  have hP := dw_P_nonneg d hm hmass
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  set P2 : Site l → ℝ := fun z => ∑ y, d.P x y * d.P y z with hP2
  have hP20 : ∀ z, 0 ≤ P2 z := fun z => Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (hP y z)
  have hP2r : ∑ z, P2 z = 1 := dw_P2_row d hm hmass hrow x
  have hWP := dw_WP d hm hmass hrow hKW hW0 x
  have hWC : ∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ mc * KW := by
    simp only [dw_C_sq d hm hmass]
    calc ∑ z, W x z ^ 2 * (mc * d.P x z) = mc * ∑ z, W x z ^ 2 * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * KW := mul_le_mul_of_nonneg_left (hKW x) hmc.le
  have hWC1 : ∑ z, W x z * ‖d.C x z‖ ^ 2 ≤ mc * Real.sqrt KW := by
    simp only [dw_C_sq d hm hmass]
    calc ∑ z, W x z * (mc * d.P x z) = mc * ∑ z, W x z * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * Real.sqrt KW := mul_le_mul_of_nonneg_left hWP hmc.le
  have hsNxi : ∀ z, Real.sqrt (∑ j, ‖d.Nxi j x z‖ ^ 2) ≤
      2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z)) := by
    intro z
    have h := dw_Nxi_sq d hm hmass hξ x z
    have h2 : ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hmc.le, Real.sq_sqrt (hP20 z)]
      have := mul_nonneg hmc.le (hP20 z)
      nlinarith [sq_nonneg C₀, mul_nonneg (sq_nonneg C₀) this]
    exact (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have hsab : ∀ z, Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) ≤
      2 * Real.sqrt (Cw * ε) := by
    intro z
    have h1 := dw_im_sq d hu z
    have h2 := dw_im_sq d hu x
    have hab : ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤ 4 * (Cw * ε) := by
      calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
          ∑ j, (2 * (d.u j z).im ^ 2 + 2 * (d.u j x).im ^ 2) :=
            Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((d.u j z).im + (d.u j x).im)]
        _ ≤ 4 * (Cw * ε) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            linarith
    have : Real.sqrt (4 * (Cw * ε)) = 2 * Real.sqrt (Cw * ε) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt hab
  have hpt : ∀ z, mc * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) ≤
      2 * ‖d.C x z‖ * (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) +
        ‖d.C x z‖ ^ 2 * (2 * Real.sqrt (Cw * ε)) := by
    intro z
    have e : mc * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) = Real.sqrt (∑ j, ‖(conj (d.C x z) *
        d.Nxi j x z + d.C x z * conj (d.Nxi j x z)) + (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (d.C x z * conj (d.C x z))‖ ^ 2) := by
      simp only [← hn z]
      have e1 : ∀ j, ‖(d.m : ℂ) * (d.mass x : ℂ) * nP z j‖ ^ 2 = mc ^ 2 * ‖nP z j‖ ^ 2 :=
        fun j => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hm, abs_of_pos (hmass x)]
          ring
      simp only [e1, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmc.le]
    rw [e]
    refine (dw_mink2 _ _).trans (add_le_add ?_ ?_)
    · have h1 : ∀ j, ‖conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)‖ ^ 2 ≤
          (2 * ‖d.C x z‖) ^ 2 * ‖d.Nxi j x z‖ ^ 2 := fun j => by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_of_eq ?_)) 2
        simp only [norm_mul, Complex.norm_conj]
        ring
      calc Real.sqrt (∑ j, ‖conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z)‖ ^ 2)
          ≤ Real.sqrt (∑ j, (2 * ‖d.C x z‖) ^ 2 * ‖d.Nxi j x z‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => h1 j)
        _ = 2 * ‖d.C x z‖ * Real.sqrt (∑ j, ‖d.Nxi j x z‖ ^ 2) := by
            rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsNxi z) (by positivity)
    · have e2 : ∀ j, ‖(((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (d.C x z * conj (d.C x z))‖ ^ 2 =
          (‖d.C x z‖ ^ 2) ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 := fun j => by
        rw [dw_mconj, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        ring
      simp only [e2, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hsab z) (sq_nonneg _)
  have hsum : ∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z) ≤ Real.sqrt (mc * KW) := by
    have h := dw_cs (fun z => W x z * ‖d.C x z‖) (fun z => Real.sqrt (P2 z))
    have e2 : ∑ z, Real.sqrt (P2 z) ^ 2 = 1 := by
      rw [← hP2r]; exact Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hP20 z)
    simp only [mul_pow, e2, Real.sqrt_one, mul_one] at h
    exact h.trans (Real.sqrt_le_sqrt hWC)
  have htot : mc * ∑ z, W x z * Real.sqrt (∑ j, ‖nP z j‖ ^ 2) ≤
      mc * (4 * C₀ * Real.sqrt KW + 2 * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
    rw [Finset.mul_sum]
    calc ∑ z, mc * (W x z * Real.sqrt (∑ j, ‖nP z j‖ ^ 2))
        = ∑ z, W x z * (mc * Real.sqrt (∑ j, ‖nP z j‖ ^ 2)) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z, W x z * (2 * ‖d.C x z‖ * (2 * C₀ * (Real.sqrt mc * Real.sqrt (P2 z))) +
          ‖d.C x z‖ ^ 2 * (2 * Real.sqrt (Cw * ε))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 x z)
      _ = 4 * C₀ * Real.sqrt mc * (∑ z, W x z * ‖d.C x z‖ * Real.sqrt (P2 z)) +
          2 * Real.sqrt (Cw * ε) * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 4 * C₀ * Real.sqrt mc * Real.sqrt (mc * KW) +
          2 * Real.sqrt (Cw * ε) * (mc * Real.sqrt KW) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
            (mul_le_mul_of_nonneg_left hWC1 (by positivity))
      _ = mc * (4 * C₀ * Real.sqrt KW + 2 * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
          rw [Real.sqrt_mul hmc.le]
          have := Real.mul_self_sqrt hmc.le
          linear_combination (4 * C₀ * Real.sqrt KW) * this
  exact le_of_mul_le_mul_left htot hmc

private theorem dw_wNorm4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (F : Site l → ℂ) :
    wNorm 4 c F ^ 4 = ∑ a, ‖F a‖ ^ 4 / c a := by
  have e : ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖F a‖ ^ (4 : ℝ) = ∑ a, ‖F a‖ ^ 4 / c a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have h0 : 0 ≤ ∑ a, ‖F a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rw [wNorm, e, show (1 / (4 : ℝ)) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow h0 (by norm_num)]

/-- The noise of `P` tested against a weight-bounded function. -/
private theorem dw_line3 {C₀ Cw ε KW Ac J0 : ℝ} {W : Site l → Site l → ℝ}
    (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hC₀ : 0 ≤ C₀)
    (hξ : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m)
    (hCw : 0 ≤ Cw * ε) (hu : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * ε)
    (hW0 : ∀ x z, 0 ≤ W x z) (hKW : ∀ y, ∑ z, W y z ^ 2 * d.P y z ≤ KW)
    (hAc0 : 0 ≤ Ac)
    (hAc : ∀ y, wNorm 4 d.mass (d.C *ᵥ y) ≤ Ac * Real.sqrt (∑ x, ‖y x‖ ^ 2))
    (x : Site l) (hJ : ∑ b, d.mass b * d.D x b ^ 2 ≤ J0)
    (nP : Site l → Site l → ℂ)
    (hn : ∀ z j, (d.m : ℂ) * (d.mass x : ℂ) * nP z j =
      conj (d.C x z) * d.Nxi j x z + d.C x z * conj (d.Nxi j x z) +
        (((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z)))
    (g : Site l → ℝ) (hg : ∀ z, |g z| ≤ W x z) :
    Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) ≤
      4 * C₀ * Ac * Real.sqrt KW * Real.sqrt (Real.sqrt J0) / Real.sqrt d.m +
        2 * Real.sqrt KW * Real.sqrt (Cw * ε) := by
  have hmc : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  set mc := d.m * d.mass x with hmcdef
  have hP := dw_P_nonneg d hm hmass
  have hK0 : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg (W x z)) (hP x z)).trans (hKW x)
  have hJ0 : 0 ≤ J0 := (Finset.sum_nonneg fun b _ =>
    mul_nonneg (hmass b).le (sq_nonneg _)).trans hJ
  have hWP := dw_WP d hm hmass hrow hKW hW0 x
  have hWC : ∑ z, W x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ mc * KW := by
    simp only [dw_C_sq d hm hmass]
    calc ∑ z, W x z ^ 2 * (mc * d.P x z) = mc * ∑ z, W x z ^ 2 * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * KW := mul_le_mul_of_nonneg_left (hKW x) hmc.le
  have hWC1 : ∑ z, W x z * ‖d.C x z‖ ^ 2 ≤ mc * Real.sqrt KW := by
    simp only [dw_C_sq d hm hmass]
    calc ∑ z, W x z * (mc * d.P x z) = mc * ∑ z, W x z * d.P x z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ mc * Real.sqrt KW := mul_le_mul_of_nonneg_left hWP hmc.le
  have hsab : ∀ z, Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) ≤
      2 * Real.sqrt (Cw * ε) := by
    intro z
    have h1 := dw_im_sq d hu z
    have h2 := dw_im_sq d hu x
    have hab : ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤ 4 * (Cw * ε) := by
      calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
          ∑ j, (2 * (d.u j z).im ^ 2 + 2 * (d.u j x).im ^ 2) :=
            Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((d.u j z).im + (d.u j x).im)]
        _ ≤ 4 * (Cw * ε) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            linarith
    have : Real.sqrt (4 * (Cw * ε)) = 2 * Real.sqrt (Cw * ε) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← this]; exact Real.sqrt_le_sqrt hab
  -- the decomposition `𝔪c_x L_j = Q_j + Q̄_j + R_j`
  set f : Site l → ℂ := fun z => (g z : ℂ) * conj (d.C x z) with hf
  set F : Site l → ℂ := d.C *ᵥ f with hF
  set Q : Site l → ℂ := fun j => ∑ z, (g z : ℂ) * conj (d.C x z) * d.Nxi j x z with hQ
  set R : Site l → ℂ := fun j => ∑ z, (g z : ℂ) *
    ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))) with hR
  have hsplit : ∀ j, (mc : ℂ) * ∑ z, (g z : ℂ) * nP z j = (Q j + conj (Q j)) + R j := by
    intro j
    have e1 : (mc : ℂ) = (d.m : ℂ) * (d.mass x : ℂ) := by rw [hmcdef]; push_cast; ring
    rw [e1, Finset.mul_sum]
    simp only [hQ, hR, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show (d.m : ℂ) * (d.mass x : ℂ) * ((g z : ℂ) * nP z j) =
      (g z : ℂ) * ((d.m : ℂ) * (d.mass x : ℂ) * nP z j) by ring, hn z j]
    ring
  have hQform : ∀ j, Q j = -∑ a, (d.C x a * F a) * d.ξ j a := by
    intro j
    simp only [hQ, hF, hf, RespData.Nxi, Matrix.neg_apply, dw_mdm, mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  -- the `Q` part
  have hFf : ∑ z, ‖f z‖ ^ 2 ≤ mc * KW := by
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) hWC
    rw [hf, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg z) 2) (sq_nonneg _)
  have hF4 : ∑ a, ‖F a‖ ^ 4 / d.mass a ≤ Ac ^ 4 * (mc * KW) ^ 2 := by
    rw [← dw_wNorm4 hmass F]
    have h1 := hAc f
    have h2 : Ac * Real.sqrt (∑ z, ‖f z‖ ^ 2) ≤ Ac * Real.sqrt (mc * KW) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFf) hAc0
    have h3 := pow_le_pow_left₀ (by
      unfold wNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
        (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
      (h1.trans h2) 4
    rw [mul_pow, show Real.sqrt (mc * KW) ^ 4 = (Real.sqrt (mc * KW) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (mul_nonneg hmc.le hK0)] at h3
    exact h3
  have hC4 : ∑ a, ‖d.C x a‖ ^ 4 / d.mass a ≤ mc ^ 2 * J0 := by
    have e : ∀ a, ‖d.C x a‖ ^ 4 / d.mass a = mc ^ 2 * (d.mass a * d.D x a ^ 2) := fun a => by
      have ha := (hmass a).ne'
      have hx := (hmass x).ne'
      have hm' := hm.ne'
      rw [show ‖d.C x a‖ ^ 4 = (‖d.C x a‖ ^ 2) ^ 2 by ring, RespData.D]
      field_simp
      rw [hmcdef]
      ring
    simp only [e, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
  have hphi : ∑ a, ‖d.C x a * F a‖ ^ 2 / d.mass a ≤ mc ^ 2 * Ac ^ 2 * KW * Real.sqrt J0 := by
    have h := dw_cs (fun a => ‖d.C x a‖ ^ 2 / Real.sqrt (d.mass a))
      (fun a => ‖F a‖ ^ 2 / Real.sqrt (d.mass a))
    have e1 : ∀ a, ‖d.C x a‖ ^ 2 / Real.sqrt (d.mass a) * (‖F a‖ ^ 2 / Real.sqrt (d.mass a)) =
        ‖d.C x a * F a‖ ^ 2 / d.mass a := fun a => by
      rw [norm_mul, mul_pow, div_mul_div_comm, Real.mul_self_sqrt (hmass a).le]
    have e2 : ∀ (t : ℝ) a, (t ^ 2 / Real.sqrt (d.mass a)) ^ 2 = t ^ 4 / d.mass a := fun t a => by
      rw [div_pow, Real.sq_sqrt (hmass a).le]; ring
    simp only [e1, e2] at h
    refine h.trans ?_
    have h1 := Real.sqrt_le_sqrt hC4
    have h2 := Real.sqrt_le_sqrt hF4
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmc.le] at h1
    rw [Real.sqrt_mul (by positivity), show Ac ^ 4 = (Ac ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (mul_nonneg hmc.le hK0)] at h2
    calc Real.sqrt (∑ a, ‖d.C x a‖ ^ 4 / d.mass a) * Real.sqrt (∑ a, ‖F a‖ ^ 4 / d.mass a)
        ≤ (mc * Real.sqrt J0) * (Ac ^ 2 * (mc * KW)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = mc ^ 2 * Ac ^ 2 * KW * Real.sqrt J0 := by ring
  set T := C₀ * mc * Ac * Real.sqrt KW * Real.sqrt (Real.sqrt J0) / Real.sqrt d.m with hT
  have hT0 : 0 ≤ T := by positivity
  have hQ2 : ∑ j, ‖Q j‖ ^ 2 ≤ 2 * T ^ 2 := by
    have h := dw_xi_pair d hm hmass hξ (fun a => d.C x a * F a)
    simp only [hQform, norm_neg]
    refine h.trans ?_
    have hT2 : T ^ 2 = C₀ ^ 2 / d.m * (mc ^ 2 * Ac ^ 2 * KW * Real.sqrt J0) := by
      rw [hT, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK0,
        Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hm.le]
      ring
    rw [hT2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphi
      (div_nonneg (sq_nonneg _) hm.le)) (by norm_num)
  have hQs : Real.sqrt (∑ j, ‖Q j + conj (Q j)‖ ^ 2) ≤ 4 * T := by
    have h1 : ∑ j, ‖Q j + conj (Q j)‖ ^ 2 ≤ ∑ j, 4 * ‖Q j‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        have := (norm_add_le (Q j) (conj (Q j))).trans (le_of_eq (by rw [Complex.norm_conj]))
        have h0 := norm_nonneg (Q j + conj (Q j))
        nlinarith
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ j, ‖Q j + conj (Q j)‖ ^ 2 ≤ (4 * T) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  -- the `R` part
  have hRs : Real.sqrt (∑ j, ‖R j‖ ^ 2) ≤ 2 * Real.sqrt (Cw * ε) * (mc * Real.sqrt KW) := by
    have h := dw_mink (Finset.univ : Finset (Site l)) (fun z j => (g z : ℂ) *
      ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) * (d.C x z * conj (d.C x z))))
    refine h.trans ?_
    have e : ∀ z, Real.sqrt (∑ j, ‖(g z : ℂ) * ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
        (d.C x z * conj (d.C x z)))‖ ^ 2) =
        |g z| * ‖d.C x z‖ ^ 2 * Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2) := fun z => by
      have e2 : ∀ j, ‖(g z : ℂ) * ((((d.u j z).im : ℂ) - ((d.u j x).im : ℂ)) *
          (d.C x z * conj (d.C x z)))‖ ^ 2 =
          (|g z| * ‖d.C x z‖ ^ 2) ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 := fun j => by
        rw [dw_mconj, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_pow (|g z|), sq_abs]
        ring
      simp only [e2, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    simp only [e]
    calc ∑ z, |g z| * ‖d.C x z‖ ^ 2 * Real.sqrt (∑ j, ((d.u j z).im - (d.u j x).im) ^ 2)
        ≤ ∑ z, W x z * ‖d.C x z‖ ^ 2 * (2 * Real.sqrt (Cw * ε)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul (mul_le_mul_of_nonneg_right (hg z)
            (sq_nonneg _)) (hsab z) (Real.sqrt_nonneg _) (mul_nonneg (hW0 x z) (sq_nonneg _))
      _ = 2 * Real.sqrt (Cw * ε) * ∑ z, W x z * ‖d.C x z‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWC1 (by positivity)
  -- assembly
  have htot : mc * Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) ≤
      4 * T + 2 * Real.sqrt (Cw * ε) * (mc * Real.sqrt KW) := by
    have e : mc * Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) =
        Real.sqrt (∑ j, ‖(Q j + conj (Q j)) + R j‖ ^ 2) := by
      simp only [← hsplit]
      have e1 : ∀ j, ‖(mc : ℂ) * ∑ z, (g z : ℂ) * nP z j‖ ^ 2 =
          mc ^ 2 * ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2 := fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmc]; ring
      simp only [e1, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmc.le]
    rw [e]
    exact (dw_mink2 _ _).trans (add_le_add hQs hRs)
  have hfin : mc * Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) * nP z j‖ ^ 2) ≤
      mc * (4 * C₀ * Ac * Real.sqrt KW * Real.sqrt (Real.sqrt J0) / Real.sqrt d.m +
        2 * Real.sqrt KW * Real.sqrt (Cw * ε)) := by
    refine htot.trans (le_of_eq ?_)
    rw [hT]
    ring
  exact le_of_mul_le_mul_left hfin hmc

end Bounds

end RowBounds

section Displacement

open Filter Topology ComplexConjugate

private theorem dw_wNorm2 {l : ℕ} [NeZero l] (c : Site l → ℝ) (g : Site l → ℂ) :
    wNorm 2 c g = Real.sqrt (∑ a, ‖g a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - (2 : ℝ) / 2) = 0 by norm_num, Real.rpow_zero, one_mul,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The frozen data at a state of a branch with the bounds (8.1)–(8.2). -/
private theorem dw_setup (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ (l : ℕ) [NeZero l] (N E γ M : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
      (d : RespData l), branchData N E γ ν p = d →
      0 < γ → 0 < N → 1 < M → IsBranch E γ ν U → p ∈ U → InvBound d C₀ → PolySize d M a →
      d.m = N ∧ (∀ x, 0 < d.mass x) ∧ (∀ x z, d.C z x = d.C x z) ∧ OpNormLe d.C 1 ∧
      (∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) ∧ IsUnit (1 - d.Qd).det ∧
      (∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw * (d.J 0 / d.m)) ∧
      (∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
        ∑ x, d.mass x * ‖∑ j, (θ j : ℂ) * d.ξ j x‖ ^ 2 ≤ C₀ ^ 2 / d.m) ∧
      (∀ y, ‖d.v y‖ ≤ Cw * (1 + Real.log M) * Real.sqrt (d.J 0 / d.m)) ∧
      OpNormLe d.B (Cw * Real.sqrt (d.J 0 / d.m)) ∧
      (∀ x, ∑ b, d.mass b * d.D x b ^ 2 ≤ d.J 0) ∧ 0 ≤ d.J 0 := by
  obtain ⟨Cw, hCw, hI⟩ := warm_inverse C₀ a hC₀ ha
  refine ⟨Cw, hCw, ?_⟩
  intro l _ N E γ M ν U p d hd hγ hN hM hb hp hinv hsize
  subst hd
  have hroot := hb.2.2 p hp
  have hβ : 0 < (branchData N E γ ν p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hmass, hCs, hop, hrow, -⟩ :=
    dw_ward (dg_herm p.1) (dg_real p.1) (branchData N E γ ν p) hN hβ hroot rfl
  obtain ⟨hu, hξ, -, -, -, hv, hBw⟩ :=
    hI l (respHam p.1) E M _ (dg_herm p.1) (dg_real p.1) hβ hN hM hroot rfl hinv hsize
  have hJx : ∀ x, ∑ b, (branchData N E γ ν p).mass b * (branchData N E γ ν p).D x b ^ 2 ≤
      (branchData N E γ ν p).J 0 := fun x => by
    have h := le_ciSup (f := fun a => ∑ b, (branchData N E γ ν p).mass b *
      (branchData N E γ ν p).rho a b ^ (2 * 0) * (branchData N E γ ν p).D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simpa [RespData.J] using h
  have hJ0 : 0 ≤ (branchData N E γ ν p).J 0 := by
    have x : Site l := 0
    exact (Finset.sum_nonneg fun b _ => mul_nonneg (hmass b).le (sq_nonneg _)).trans (hJx x)
  have hB : OpNormLe (branchData N E γ ν p).B
      (Cw * Real.sqrt ((branchData N E γ ν p).J 0 / (branchData N E γ ν p).m)) := by
    intro f
    have h := hBw (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl (by norm_num)
      (fun x => by
        simp only [div_self one_ne_zero, Complex.ofReal_one, one_mul, one_pow]
        rw [← hrow x]
        exact le_of_eq (Finset.sum_congr rfl fun y _ => by rw [hCs]))
      (fun x => by
        simp only [div_self one_ne_zero, Complex.ofReal_one, one_mul, one_pow]
        rw [← hrow x]
        exact le_of_eq (Finset.sum_congr rfl fun y _ => by rw [hCs])) f
    simp only [Complex.ofReal_one, one_mul, div_one, dw_wNorm2, mul_one] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at h2
    exact h2
  exact ⟨rfl, hmass, hCs, hop, hrow, hinv.1, hu, hξ, hv, hB, hJx, hJ0⟩

private theorem dw_rpow4 {J : ℝ} (hJ : 0 ≤ J) : Real.sqrt (Real.sqrt J) = J ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hJ]
  norm_num

private theorem dw_Ac_nonneg {l : ℕ} [NeZero l] {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {S : Matrix (Site l) (Site l) ℂ} {Ac : ℝ}
    (h : ∀ y, wNorm 4 c (S *ᵥ y) ≤ Ac * Real.sqrt (∑ x, ‖y x‖ ^ 2)) : 0 ≤ Ac := by
  have h1 := h (fun _ => 1)
  have h0 : 0 ≤ wNorm 4 c (S *ᵥ fun _ => 1) := by
    unfold wNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
      (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
  have hpos : 0 < Real.sqrt (∑ x : Site l, ‖(1 : ℂ)‖ ^ 2) := by
    apply Real.sqrt_pos.2
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  by_contra hA
  push_neg at hA
  nlinarith

private theorem dw_sub_rule {l : ℕ} [NeZero l] {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' - G p') p j = noiseCoef γ F p j - noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' - G p') p = gen γ F p - gen γ G p := by
  have hG' := ds_smul_rule hγ (-1) hG
  have h := ds_sum_rule (γ := γ) Finset.univ (F := ![F, fun p' => -1 * G p']) (p := p)
    (fun i => by
      fin_cases i
      · exact hF
      · exact contDiffAt_const.mul hG)
  have e : (fun p' => ∑ i, (![F, fun p' => -1 * G p'] : Fin 2 → _) i p') =
      fun p' => F p' - G p' := funext fun p' => by simp [Fin.sum_univ_two]; ring
  rw [e] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine ⟨fun j => ?_, ?_⟩
  · rw [h.1 j]
    rw [hG'.1 j]; ring
  · rw [h.2]
    rw [hG'.2]; ring

/-- The drift of `ℒ_xz` on a branch. -/
private theorem dw_Lap_gen {l : ℕ} [NeZero l] {N E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hγ : 0 < γ) (hb : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hN : 0 < N)
    (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det) (x z : Site l) :
    (gen γ (fun p' => (((branchData N E γ ν p').Lap x z : ℝ) : ℂ)) p).re =
      (branchData N E γ ν p).mass x * (-1 + 2 * ((branchData N E γ ν p).v x).im +
          ∑ i, ((branchData N E γ ν p).u i x).im ^ 2) *
          ((if x = z then 1 else 0) - (branchData N E γ ν p).P x z) -
        (branchData N E γ ν p).mass x *
          (gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p).re -
        ∑ j, (branchData N E γ ν p).mass x * (2 * ((branchData N E γ ν p).u j x).im) *
          (noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j).re := by
  have hev : (fun p' => (((branchData N E γ ν p').Lap x z : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun p' => (((branchData N E γ ν p').mass x : ℝ) : ℂ) *
        (((if x = z then 1 else 0 : ℝ) : ℂ) - (((branchData N E γ ν p').P x z : ℝ) : ℂ)) := by
    filter_upwards [hb.1.mem_nhds hp] with p' hp'
    have hx := dw_mass_pos hγ hb hp' hN x
    have hz := dw_mass_pos hγ hb hp' hN z
    have hm : (branchData N E γ ν p').m = N := rfl
    simp only [RespData.Lap, RespData.T0, RespData.P, RespData.D, hm, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply]
    have hx' : ((branchData N E γ ν p').mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hz' : ((branchData N E γ ν p').mass z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
    split_ifs with hxz
    · subst hxz; push_cast; field_simp
    · push_cast; field_simp; ring
  have hc := ds_congr γ hev
  have hδ : ContDiffAt ℝ 2 (fun _ : (Site l → ℝ) × ℝ =>
      (((if x = z then 1 else 0 : ℝ) : ℂ))) p := contDiffAt_const
  have hPs := dw_PC_smooth hγ hb hp hN x z
  have hsub := dw_sub_rule hγ hδ hPs
  have hprod := dg_prod_rule hγ (dw_massC_smooth (N := N) hγ hb hp x) (hδ.sub hPs)
  have h0 := ds_const_rule γ (((if x = z then 1 else 0 : ℝ) : ℂ)) p
  have hY := fun j => dg_logY_response hγ hb hp hN hdet j x
  rw [hc.2, hprod.2, hsub.2, h0.2]
  simp only [hsub.1, h0.1, (hY 0).2.2.2, fun j => (hY j).2.2.1]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, mul_zero, Complex.re_sum,
    zero_sub, Complex.neg_re, Complex.neg_im]
  push_cast
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

private theorem dw_Lap_eq {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m)
    (hmass : ∀ a, 0 < d.mass a) (x y : Site l) :
    d.Lap x y = d.mass x * ((if x = y then 1 else 0) - d.P x y) := by
  have hx := (hmass x).ne'
  have hy := (hmass y).ne'
  have hm' := hm.ne'
  simp only [RespData.Lap, RespData.T0, RespData.P, RespData.D, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply]
  split_ifs with hxy
  · subst hxy; field_simp
  · field_simp; ring

private theorem dw_LGL {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m)
    (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    (d.Lap * diagonal (fun y => 1 / d.mass y) * d.Lap) x z =
      d.mass x * ((if x = z then 1 else 0) - 2 * d.P x z + ∑ y, d.P x y * d.P y z) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, dw_Lap_eq d hm hmass]
  have e : ∀ y, d.mass x * ((if x = y then 1 else 0) - d.P x y) * (1 / d.mass y) *
      (d.mass y * ((if y = z then 1 else 0) - d.P y z)) =
      d.mass x * (((if x = y then 1 else 0) * (if y = z then 1 else 0) -
        (if x = y then 1 else 0) * d.P y z) - (d.P x y * (if y = z then 1 else 0)) +
          d.P x y * d.P y z) := fun y => by
    have := (hmass y).ne'
    field_simp
    ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with h
  · subst h; ring
  · ring

private theorem dw_ar1 {Cw sK sC K C₀ Lg s ε : ℝ} (hCw : 0 ≤ Cw) (hsK : 0 ≤ sK) (hsC : 0 ≤ sC)
    (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hL : 1 ≤ Lg) (hε : ε = s * s) :
    2 * sK * (Cw * Lg * s + Cw * s) + 2 * (Cw * Lg * s) * sK +
        (2 * C₀ + 1) * K * (sC * s) + 8 * C₀ * sK * (sC * s) + 2 * sK * (Cw * ε) ≤
      (6 * Cw * sK + (2 * C₀ + 1) * K * sC + 8 * C₀ * sK * sC + 2 * sK * Cw) * (Lg * s) := by
  have ht : s ≤ Lg * s := by nlinarith
  have hε' : ε ≤ Lg * s := by rw [hε]; nlinarith
  have a1 := mul_le_mul_of_nonneg_left ht (mul_nonneg hCw hsK)
  have a2 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 * C₀ + 1) * K * sC)
  have a3 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8 * C₀ * sK * sC)
  have a4 := mul_le_mul_of_nonneg_left hε' (mul_nonneg hsK hCw)
  linear_combination 2 * a1 + a2 + a3 + 2 * a4

private theorem dw_ar2 {sK sC s C₀ X : ℝ} (hsK : 0 ≤ sK) (hsC : 0 ≤ sC) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) :
    4 * C₀ * sK * X + 2 * sK * (sC * s) ≤ (4 * C₀ * sK + 2 * sK * sC) * (s + X) ∧
    4 * C₀ * sK + 2 * sK * (sC * s) ≤ 4 * C₀ * sK + 2 * sK * sC := by
  have b1 := mul_nonneg (mul_nonneg (mul_nonneg hC₀ hsK) hs0) (by norm_num : (0:ℝ) ≤ 4)
  have b2 := mul_nonneg (mul_nonneg (mul_nonneg hsK hsC) hX) (by norm_num : (0:ℝ) ≤ 2)
  have b3 := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hsK hsC)
  constructor
  · nlinarith
  · nlinarith

/-- The first two bounds of (8.5) on a branch. -/
private theorem dw_disp12 (C₀ a KW : ℝ) (m : ℕ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hm : 1 ≤ m) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (N E γ M ar : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
      0 < γ → 0 < N → 1 < M → 0 < ar → IsBranch E γ ν U → p ∈ U →
      InvBound (branchData N E γ ν p) C₀ → PolySize (branchData N E γ ν p) M a →
      (branchData N E γ ν p).J 0 ≤ N →
      (∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ (2 * m) * (branchData N E γ ν p).P x z ≤ KW) →
      (∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m *
        |(gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p).re +
          (branchData N E γ ν p).P x z -
          ∑ y, (branchData N E γ ν p).P x y * (branchData N E γ ν p).P y z| ≤
        Cst * (1 + Real.log M) * Real.sqrt ((branchData N E γ ν p).J 0 / N)) ∧
      (∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m * Real.sqrt (∑ j,
        ‖noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j‖ ^ 2) ≤ Cst) := by
  obtain ⟨Cw, hCw, hS⟩ := dw_setup C₀ a hC₀ ha
  have hsK : 0 ≤ Real.sqrt |KW| := Real.sqrt_nonneg _
  have hsC : 0 ≤ Real.sqrt Cw := Real.sqrt_nonneg _
  have hK0 : 0 ≤ |KW| := abs_nonneg _
  have hC0 : 0 ≤ C₀ := by linarith
  have hC1n : 0 ≤ 6 * Cw * Real.sqrt |KW| + (2 * C₀ + 1) * |KW| * Real.sqrt Cw +
      8 * C₀ * Real.sqrt |KW| * Real.sqrt Cw + 2 * Real.sqrt |KW| * Cw := by positivity
  have hC2n : 0 ≤ 4 * C₀ * Real.sqrt |KW| + 2 * Real.sqrt |KW| * Real.sqrt Cw := by positivity
  refine ⟨(6 * Cw * Real.sqrt |KW| + (2 * C₀ + 1) * |KW| * Real.sqrt Cw +
      8 * C₀ * Real.sqrt |KW| * Real.sqrt Cw + 2 * Real.sqrt |KW| * Cw) +
      (4 * C₀ * Real.sqrt |KW| + 2 * Real.sqrt |KW| * Real.sqrt Cw) + 1, by linarith, ?_⟩
  intro l _ N E γ M ar ν U p hγ hN hM har hb hp hinv hsize hJN hKW
  obtain ⟨hdm, hmass, hCs, hop, hrow, hdet, hu, hξ, hv, hB, hJx, hJ0⟩ :=
    hS l N E γ M ν U p (branchData N E γ ν p) rfl hγ hN hM hb hp hinv hsize
  have hmN : 0 < (branchData N E γ ν p).m := hN
  rw [hdm] at hu hv hB
  have hε0 : 0 ≤ (branchData N E γ ν p).J 0 / N := div_nonneg hJ0 hN.le
  have hε1 : (branchData N E γ ν p).J 0 / N ≤ 1 := (div_le_one hN).2 hJN
  have hs0 := Real.sqrt_nonneg ((branchData N E γ ν p).J 0 / N)
  have hs1 : Real.sqrt ((branchData N E γ ν p).J 0 / N) ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hss := (Real.mul_self_sqrt hε0).symm
  have hL1 : 1 ≤ 1 + Real.log M := by have := Real.log_pos hM; linarith
  have hCwe : 0 ≤ Cw * ((branchData N E γ ν p).J 0 / N) := mul_nonneg hCw.le hε0
  have hsCe : Real.sqrt (Cw * ((branchData N E γ ν p).J 0 / N)) =
      Real.sqrt Cw * Real.sqrt ((branchData N E γ ν p).J 0 / N) := Real.sqrt_mul hCw.le _
  have hW0 : ∀ x z : Site l, 0 ≤ (1 + (torusDist x z : ℝ) / ar) ^ m := fun x z => by positivity
  have hWs : ∀ x y z : Site l, (1 + (torusDist x z : ℝ) / ar) ^ m ≤
      (1 + (torusDist x y : ℝ) / ar) ^ m * (1 + (torusDist y z : ℝ) / ar) ^ m :=
    fun x y z => dw_weight_sub har m x y z
  have hKW' : ∀ y, ∑ z, ((1 + (torusDist y z : ℝ) / ar) ^ m) ^ 2 *
      (branchData N E γ ν p).P y z ≤ KW := fun y => by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) (hKW y)
    rw [← pow_mul, mul_comm m 2]
  have hP := dw_P_nonneg (branchData N E γ ν p) hmN hmass
  have hKWn : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg _) (hP 0 z)).trans (hKW' 0)
  rw [← abs_of_nonneg hKWn] at hKW'
  have hjet := fun x z => dw_P_jets hγ hb hp hN hdet (d := branchData N E γ ν p) rfl x z
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h := dw_line1 (branchData N E γ ν p) hmN hmass hCs hop hrow hdet hC0 hξ hCwe hu hv hB
      (by positivity) hW0 hWs hKW' x _ fun z => (hjet x z).2
    rw [hsCe] at h
    refine h.trans ((dw_ar1 hCw.le hsK hsC hK0 hC0 hs0 hs1 hL1 hss).trans ?_)
    have hLs := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log M) hs0
    have := mul_nonneg (add_nonneg hC2n zero_le_one) hLs
    linarith
  · have h := dw_line2 (branchData N E γ ν p) hmN hmass hrow hC0 hξ hCwe hu hW0 hKW' x _
      fun z j => (hjet x z).1 j
    rw [hsCe] at h
    refine h.trans (((dw_ar2 hsK hsC hs0 hs1 hC0 le_rfl).2).trans ?_)
    linarith

/-- (8.5) on a branch: with `W_xz = (1 + r_xz)^m`, `r = dist/a_r`,
`sup_x∑_zW_xz²P_xz ≤ K_W`, `ε ≤ 1` and `𝒜 = max_{S = C, C*}‖S‖_{2→4,c}`, the drift error
`ℛ_P = 𝓛P + P − P²` and the noise of `P` satisfy the three bounds of (8.5). -/
theorem warm_displacement (C₀ a KW : ℝ) (m : ℕ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hm : 1 ≤ m) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (N E γ M ar Ac : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
      0 < γ → 0 < N → 1 < M → 0 < ar → IsBranch E γ ν U → p ∈ U →
      InvBound (branchData N E γ ν p) C₀ → PolySize (branchData N E γ ν p) M a →
      (branchData N E γ ν p).J 0 ≤ N →
      (∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ (2 * m) * (branchData N E γ ν p).P x z ≤ KW) →
      (∀ S ∈ ({(branchData N E γ ν p).C, (branchData N E γ ν p).Cᴴ} :
          Set (Matrix (Site l) (Site l) ℂ)),
        ∀ y, wNorm 4 (branchData N E γ ν p).mass (S *ᵥ y) ≤ Ac * Real.sqrt (∑ x, ‖y x‖ ^ 2)) →
      (∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m *
        |(gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p).re +
          (branchData N E γ ν p).P x z -
          ∑ y, (branchData N E γ ν p).P x y * (branchData N E γ ν p).P y z| ≤
        Cst * (1 + Real.log M) * Real.sqrt ((branchData N E γ ν p).J 0 / N)) ∧
      (∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m * Real.sqrt (∑ j,
        ‖noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j‖ ^ 2) ≤ Cst) ∧
      ∀ (x : Site l) (g : Site l → ℝ), (∀ z, |g z| ≤ (1 + (torusDist x z : ℝ) / ar) ^ m) →
        Real.sqrt (∑ j, ‖∑ z, (g z : ℂ) *
          noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j‖ ^ 2) ≤
          Cst * (Real.sqrt ((branchData N E γ ν p).J 0 / N) +
            Ac * (branchData N E γ ν p).J 0 ^ (1 / 4 : ℝ) / Real.sqrt N) := by
  obtain ⟨Cw, hCw, hS⟩ := dw_setup C₀ a hC₀ ha
  have hsK : 0 ≤ Real.sqrt |KW| := Real.sqrt_nonneg _
  have hsC : 0 ≤ Real.sqrt Cw := Real.sqrt_nonneg _
  have hK0 : 0 ≤ |KW| := abs_nonneg _
  have hC0 : 0 ≤ C₀ := by linarith
  have hC1n : 0 ≤ 6 * Cw * Real.sqrt |KW| + (2 * C₀ + 1) * |KW| * Real.sqrt Cw +
      8 * C₀ * Real.sqrt |KW| * Real.sqrt Cw + 2 * Real.sqrt |KW| * Cw := by positivity
  have hC2n : 0 ≤ 4 * C₀ * Real.sqrt |KW| + 2 * Real.sqrt |KW| * Real.sqrt Cw := by positivity
  refine ⟨(6 * Cw * Real.sqrt |KW| + (2 * C₀ + 1) * |KW| * Real.sqrt Cw +
      8 * C₀ * Real.sqrt |KW| * Real.sqrt Cw + 2 * Real.sqrt |KW| * Cw) +
      (4 * C₀ * Real.sqrt |KW| + 2 * Real.sqrt |KW| * Real.sqrt Cw) + 1, by linarith, ?_⟩
  intro l _ N E γ M ar Ac ν U p hγ hN hM har hb hp hinv hsize hJN hKW hAc
  obtain ⟨hdm, hmass, hCs, hop, hrow, hdet, hu, hξ, hv, hB, hJx, hJ0⟩ :=
    hS l N E γ M ν U p (branchData N E γ ν p) rfl hγ hN hM hb hp hinv hsize
  have hmN : 0 < (branchData N E γ ν p).m := hN
  rw [hdm] at hu hv hB
  have hε0 : 0 ≤ (branchData N E γ ν p).J 0 / N := div_nonneg hJ0 hN.le
  have hε1 : (branchData N E γ ν p).J 0 / N ≤ 1 := (div_le_one hN).2 hJN
  have hs0 := Real.sqrt_nonneg ((branchData N E γ ν p).J 0 / N)
  have hs1 : Real.sqrt ((branchData N E γ ν p).J 0 / N) ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hss := (Real.mul_self_sqrt hε0).symm
  have hL1 : 1 ≤ 1 + Real.log M := by have := Real.log_pos hM; linarith
  have hCwe : 0 ≤ Cw * ((branchData N E γ ν p).J 0 / N) := mul_nonneg hCw.le hε0
  have hsCe : Real.sqrt (Cw * ((branchData N E γ ν p).J 0 / N)) =
      Real.sqrt Cw * Real.sqrt ((branchData N E γ ν p).J 0 / N) := Real.sqrt_mul hCw.le _
  have hW0 : ∀ x z : Site l, 0 ≤ (1 + (torusDist x z : ℝ) / ar) ^ m := fun x z => by positivity
  have hWs : ∀ x y z : Site l, (1 + (torusDist x z : ℝ) / ar) ^ m ≤
      (1 + (torusDist x y : ℝ) / ar) ^ m * (1 + (torusDist y z : ℝ) / ar) ^ m :=
    fun x y z => dw_weight_sub har m x y z
  have hKW' : ∀ y, ∑ z, ((1 + (torusDist y z : ℝ) / ar) ^ m) ^ 2 *
      (branchData N E γ ν p).P y z ≤ KW := fun y => by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) (hKW y)
    rw [← pow_mul, mul_comm m 2]
  have hP := dw_P_nonneg (branchData N E γ ν p) hmN hmass
  have hKWn : 0 ≤ KW := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (sq_nonneg _) (hP 0 z)).trans (hKW' 0)
  rw [← abs_of_nonneg hKWn] at hKW'
  have hAc0 : 0 ≤ Ac := dw_Ac_nonneg hmass (hAc _ (Set.mem_insert _ _))
  have hjet := fun x z => dw_P_jets hγ hb hp hN hdet (d := branchData N E γ ν p) rfl x z
  refine ⟨fun x => ?_, fun x => ?_, fun x g hg => ?_⟩
  · have h := dw_line1 (branchData N E γ ν p) hmN hmass hCs hop hrow hdet hC0 hξ hCwe hu hv hB
      (by positivity) hW0 hWs hKW' x _ fun z => (hjet x z).2
    rw [hsCe] at h
    refine h.trans ((dw_ar1 hCw.le hsK hsC hK0 hC0 hs0 hs1 hL1 hss).trans ?_)
    have hLs := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log M) hs0
    have := mul_nonneg (add_nonneg hC2n zero_le_one) hLs
    linarith
  · have h := dw_line2 (branchData N E γ ν p) hmN hmass hrow hC0 hξ hCwe hu hW0 hKW' x _
      fun z j => (hjet x z).1 j
    rw [hsCe] at h
    refine h.trans (((dw_ar2 hsK hsC hs0 hs1 hC0 le_rfl).2).trans ?_)
    linarith
  · have h := dw_line3 (branchData N E γ ν p) hmN hmass hrow hC0 hξ hCwe hu hW0 hKW' hAc0
      (hAc _ (Set.mem_insert _ _)) x (hJx x) _ (fun z j => (hjet x z).1 j) g hg
    rw [hsCe, dw_rpow4 hJ0, hdm] at h
    have hT : 0 ≤ Ac * (branchData N E γ ν p).J 0 ^ (1 / 4 : ℝ) / Real.sqrt N := by positivity
    have e1 : 4 * C₀ * Ac * Real.sqrt |KW| * (branchData N E γ ν p).J 0 ^ (1 / 4 : ℝ) /
        Real.sqrt N = 4 * C₀ * Real.sqrt |KW| *
          (Ac * (branchData N E γ ν p).J 0 ^ (1 / 4 : ℝ) / Real.sqrt N) := by ring
    rw [e1] at h
    refine h.trans (((dw_ar2 hsK hsC hs0 hs1 hC0 hT).1).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- (8.6) on a branch: `ℛ = 𝓛ℒ + ℒΓ⁻¹ℒ` has
`∑_zW_xz|ℛ_xz| ≤ C_*c_xl√ε`. -/
theorem warm_spatialEq (C₀ a KW : ℝ) (m : ℕ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hm : 1 ≤ m) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (N E γ M ar : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
      0 < γ → 0 < N → 1 < M → 0 < ar → IsBranch E γ ν U → p ∈ U →
      InvBound (branchData N E γ ν p) C₀ → PolySize (branchData N E γ ν p) M a →
      (branchData N E γ ν p).J 0 ≤ N →
      (∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ (2 * m) * (branchData N E γ ν p).P x z ≤ KW) →
      ∀ x, ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m *
        |(gen γ (fun p' => (((branchData N E γ ν p').Lap x z : ℝ) : ℂ)) p).re +
          ((branchData N E γ ν p).Lap *
            diagonal (fun y => 1 / (branchData N E γ ν p).mass y) *
            (branchData N E γ ν p).Lap) x z| ≤
        Cst * (branchData N E γ ν p).mass x * (1 + Real.log M) *
          Real.sqrt ((branchData N E γ ν p).J 0 / N) := by
  obtain ⟨Cw, hCw, hS⟩ := dw_setup C₀ a hC₀ ha
  obtain ⟨C12, hC12, h12⟩ := dw_disp12 C₀ a KW m hC₀ ha hm
  have hsK : 0 ≤ Real.sqrt |KW| := Real.sqrt_nonneg _
  have hsC : 0 ≤ Real.sqrt Cw := Real.sqrt_nonneg _
  refine ⟨3 * Cw * (1 + Real.sqrt |KW|) + C12 + 2 * Real.sqrt Cw * C12 + 1, by positivity, ?_⟩
  intro l _ N E γ M ar ν U p hγ hN hM har hb hp hinv hsize hJN hKW x
  obtain ⟨hdm, hmass, hCs, hop, hrow, hdet, hu, hξ, hv, hB, hJx, hJ0⟩ :=
    hS l N E γ M ν U p (branchData N E γ ν p) rfl hγ hN hM hb hp hinv hsize
  obtain ⟨hl1, hl2⟩ := h12 l N E γ M ar ν U p hγ hN hM har hb hp hinv hsize hJN hKW
  have hmN : 0 < (branchData N E γ ν p).m := hN
  rw [hdm] at hu hv
  set d := branchData N E γ ν p with hd
  set ε := d.J 0 / N with hε
  set s := Real.sqrt ε with hs
  set Lg := 1 + Real.log M with hLg
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hN.le
  have hε1 : ε ≤ 1 := (div_le_one hN).2 hJN
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hss : s * s = ε := Real.mul_self_sqrt hε0
  have hL1 : 1 ≤ Lg := by have := Real.log_pos hM; linarith
  have hLs : s ≤ Lg * s := by nlinarith
  have hεLs : ε ≤ Lg * s := by nlinarith
  have hcx := hmass x
  have hP := dw_P_nonneg d hmN hmass
  have hW0 : ∀ z : Site l, 0 ≤ (1 + (torusDist x z : ℝ) / ar) ^ m := fun z => by positivity
  have hKW' : ∀ y, ∑ z, ((1 + (torusDist y z : ℝ) / ar) ^ m) ^ 2 * d.P y z ≤ |KW| := fun y => by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) ((hKW y).trans (le_abs_self _))
    rw [← pow_mul, mul_comm m 2]
  have hWP := dw_WP d hmN hmass hrow hKW' (fun x z => by positivity) x
  have hWxx : (1 + (torusDist x x : ℝ) / ar) ^ m = 1 := by simp [dw_dist_self]
  have hsum_δ : ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m *
      ((if x = z then 1 else 0) + d.P x z) ≤ 1 + Real.sqrt |KW| := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, hWxx]
    linarith
  have ha2 : ∑ j, (d.u j x).im ^ 2 ≤ Cw * ε := dw_im_sq d hu x
  have ha2' : Real.sqrt (∑ j, (d.u j x).im ^ 2) ≤ Real.sqrt Cw * s := by
    rw [← Real.sqrt_mul hCw.le]; exact Real.sqrt_le_sqrt ha2
  have hvx : |(d.v x).im| ≤ Cw * Lg * s := (Complex.abs_im_le_norm _).trans (hv x)
  have hcoef : |2 * (d.v x).im + ∑ j, (d.u j x).im ^ 2| ≤ 3 * Cw * Lg * s := by
    have h0 : 0 ≤ ∑ j, (d.u j x).im ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 : Cw * ε ≤ Cw * (Lg * s) := mul_le_mul_of_nonneg_left hεLs hCw.le
    rw [abs_le]
    constructor <;> nlinarith [abs_le.1 hvx]
  have hpt : ∀ z, |(gen γ (fun p' => (((branchData N E γ ν p').Lap x z : ℝ) : ℂ)) p).re +
      (d.Lap * diagonal (fun y => 1 / d.mass y) * d.Lap) x z| ≤
      d.mass x * (3 * Cw * Lg * s * ((if x = z then 1 else 0) + d.P x z) +
        |(gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p).re + d.P x z -
          ∑ y, d.P x y * d.P y z| +
        2 * (Real.sqrt Cw * s) * Real.sqrt (∑ j,
          ‖noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j‖ ^ 2)) := by
    intro z
    rw [dw_Lap_gen hγ hb hp hN hdet x z, dw_LGL d hmN hmass x z]
    set gP := (gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p).re
    set nP := fun j => noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j
    set δ : ℝ := if x = z then 1 else 0 with hδ
    have hδ0 : 0 ≤ δ := by rw [hδ]; split_ifs <;> norm_num
    have hcs : |∑ j, (d.u j x).im * (nP j).re| ≤ Real.sqrt Cw * s *
        Real.sqrt (∑ j, ‖nP j‖ ^ 2) := by
      have h := dw_cs (fun j => |(d.u j x).im|) (fun j => |(nP j).re|)
      simp only [sq_abs] at h
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul]
      refine h.trans (mul_le_mul ha2' (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_))
        (Real.sqrt_nonneg _) (by positivity))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have e : d.mass x * (-1 + 2 * (d.v x).im + ∑ i, (d.u i x).im ^ 2) * (δ - d.P x z) -
        d.mass x * gP - (∑ j, d.mass x * (2 * (d.u j x).im) * (nP j).re) +
        d.mass x * (δ - 2 * d.P x z + ∑ y, d.P x y * d.P y z) =
        d.mass x * ((2 * (d.v x).im + ∑ i, (d.u i x).im ^ 2) * (δ - d.P x z) -
          (gP + d.P x z - ∑ y, d.P x y * d.P y z) - 2 * ∑ j, (d.u j x).im * (nP j).re) := by
      have hs : ∑ j, d.mass x * (2 * (d.u j x).im) * (nP j).re =
          d.mass x * (2 * ∑ j, (d.u j x).im * (nP j).re) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs]; ring
    rw [e, abs_mul, abs_of_pos hcx]
    refine mul_le_mul_of_nonneg_left ?_ hcx.le
    have hδP : |δ - d.P x z| ≤ δ + d.P x z := by
      rw [abs_le]; constructor <;> linarith [hP x z]
    have t1 : |(2 * (d.v x).im + ∑ i, (d.u i x).im ^ 2) * (δ - d.P x z)| ≤
        3 * Cw * Lg * s * (δ + d.P x z) := by
      rw [abs_mul]
      exact mul_le_mul hcoef hδP (abs_nonneg _) (by positivity)
    have t3 : |2 * ∑ j, (d.u j x).im * (nP j).re| ≤
        2 * (Real.sqrt Cw * s) * Real.sqrt (∑ j, ‖nP j‖ ^ 2) := by
      rw [abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (by norm_num)
    calc _ ≤ _ := abs_sub _ _
      _ ≤ |(2 * (d.v x).im + ∑ i, (d.u i x).im ^ 2) * (δ - d.P x z)| +
          |gP + d.P x z - ∑ y, d.P x y * d.P y z| + |2 * ∑ j, (d.u j x).im * (nP j).re| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by linarith
  have hS1 := hl1 x
  have hS2 := hl2 x
  calc ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m *
        |(gen γ (fun p' => (((branchData N E γ ν p').Lap x z : ℝ) : ℂ)) p).re +
          (d.Lap * diagonal (fun y => 1 / d.mass y) * d.Lap) x z|
      ≤ ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m * (d.mass x * (3 * Cw * Lg * s *
          ((if x = z then 1 else 0) + d.P x z) +
        |(gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p).re + d.P x z -
          ∑ y, d.P x y * d.P y z| +
        2 * (Real.sqrt Cw * s) * Real.sqrt (∑ j,
          ‖noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j‖ ^ 2))) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hW0 z)
    _ = d.mass x * (3 * Cw * Lg * s * (∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m *
          ((if x = z then 1 else 0) + d.P x z)) +
        (∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m *
          |(gen γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p).re + d.P x z -
          ∑ y, d.P x y * d.P y z|) +
        2 * (Real.sqrt Cw * s) * ∑ z, (1 + (torusDist x z : ℝ) / ar) ^ m * Real.sqrt (∑ j,
          ‖noiseCoef γ (fun p' => (((branchData N E γ ν p').P x z : ℝ) : ℂ)) p j‖ ^ 2)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ d.mass x * (3 * Cw * Lg * s * (1 + Real.sqrt |KW|) + C12 * Lg * s +
          2 * (Real.sqrt Cw * s) * C12) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ hS1) ?_) hcx.le
        · exact mul_le_mul_of_nonneg_left hsum_δ (by positivity)
        · exact mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ ≤ (3 * Cw * (1 + Real.sqrt |KW|) + C12 + 2 * Real.sqrt Cw * C12 + 1) * d.mass x * Lg * s := by
        have h1 : 2 * (Real.sqrt Cw * s) * C12 ≤ 2 * Real.sqrt Cw * C12 * (Lg * s) := by
          have := mul_le_mul_of_nonneg_left hLs (by positivity : 0 ≤ 2 * Real.sqrt Cw * C12)
          linarith
        have h2 := mul_nonneg hcx.le (mul_nonneg (by linarith : (0:ℝ) ≤ Lg) hs0)
        nlinarith

end Displacement

section LongTransitions

section Long

variable {L : ℕ} [NeZero L]

private theorem dw_cyc_le_int (a b : ZMod L) (t : ℤ) (ht : ((t : ℤ) : ZMod L) = a - b) :
    (cyclicDist a b : ℤ) ≤ |t| := by
  rcases le_or_gt 0 t with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e : a - b = ((k : ℕ) : ZMod L) := by rw [← ht]; push_cast; rfl
    have h1 : cyclicDist a b ≤ k := (min_le_left _ _).trans (by
      rw [e, ZMod.val_natCast]; exact Nat.mod_le _ _)
    rw [abs_of_nonneg h]; exact_mod_cast h1
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -t)
    have e : b - a = ((k : ℕ) : ZMod L) := by
      have : ((-t : ℤ) : ZMod L) = b - a := by push_cast; rw [ht]; ring
      rw [← this, hk]; push_cast; rfl
    have h1 : cyclicDist a b ≤ k := (min_le_right _ _).trans (by
      rw [e, ZMod.val_natCast]; exact Nat.mod_le _ _)
    rw [abs_of_neg h]; omega

private theorem dw_cyc_int (a b : ZMod L) :
    ∃ t : ℤ, ((t : ℤ) : ZMod L) = a - b ∧ |t| = cyclicDist a b := by
  unfold cyclicDist
  rcases min_cases (a - b).val (b - a).val with ⟨h1, -⟩ | ⟨h1, -⟩
  · refine ⟨((a - b).val : ℤ), ?_, ?_⟩
    · push_cast; exact ZMod.natCast_zmod_val _
    · rw [h1, abs_of_nonneg (by positivity)]
  · refine ⟨-((b - a).val : ℤ), ?_, ?_⟩
    · push_cast; rw [ZMod.natCast_zmod_val]; ring
    · rw [h1, abs_neg, abs_of_nonneg (by positivity)]

/-- One coordinate of the cover of a ball by squares. -/
private theorem dw_cover1 {ρ R : ℝ} (n : ℕ) (hρ : 0 ≤ ρ) (hR : R = 40 * n ^ 2 * ρ) (a o : ZMod L)
    (h : (cyclicDist a o : ℝ) ≤ R) :
    ∃ k : ℤ, k ∈ Finset.Icc (-(80 * n ^ 2 + 1 : ℤ)) (80 * n ^ 2 + 1) ∧
      (cyclicDist a (o + ((k * (max 1 ⌊ρ⌋₊ : ℕ) : ℤ) : ZMod L)) : ℝ) ≤ ρ := by
  obtain ⟨t, ht, hta⟩ := dw_cyc_int a o
  set s : ℕ := max 1 ⌊ρ⌋₊ with hs
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs1
  set k := t / (s : ℤ) with hk
  set r := t % (s : ℤ) with hr
  have htr : r + s * k = t := Int.emod_add_mul_ediv t s
  have hr0 : 0 ≤ r := Int.emod_nonneg t hs0.ne'
  have hrs : r < s := Int.emod_lt_of_pos t hs0
  -- the side of the steps
  have hsρ : ((s : ℝ) - 1) ≤ ρ := by
    rcases le_or_gt 1 ⌊ρ⌋₊ with hf | hf
    · have : s = ⌊ρ⌋₊ := max_eq_right hf
      rw [this]; have := Nat.floor_le hρ; linarith
    · have : s = 1 := by rw [hs]; omega
      rw [this]; norm_num; exact hρ
  have hRs : R ≤ 80 * n ^ 2 * s := by
    rcases le_or_gt 1 ⌊ρ⌋₊ with hf | hf
    · have e : s = ⌊ρ⌋₊ := max_eq_right hf
      have h1 := Nat.lt_floor_add_one ρ
      have h2 : (1 : ℝ) ≤ ⌊ρ⌋₊ := by exact_mod_cast hf
      rw [hR, e]
      have : ρ ≤ 2 * (⌊ρ⌋₊ : ℝ) := by linarith
      have hn0 : (0 : ℝ) ≤ n ^ 2 := by positivity
      nlinarith
    · have e : s = 1 := by rw [hs]; omega
      have h1 : ρ < 1 := by
        have := Nat.floor_eq_zero.1 (by omega : ⌊ρ⌋₊ = 0); exact this
      rw [hR, e]
      have hn0 : (0 : ℝ) ≤ n ^ 2 := by positivity
      push_cast; nlinarith
  have htR : |(t : ℝ)| ≤ R := by
    have : ((|t| : ℤ) : ℝ) = (cyclicDist a o : ℝ) := by rw [hta]; push_cast; rfl
    rw [← Int.cast_abs, this]; exact h
  refine ⟨k, ?_, ?_⟩
  · have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
    have e1 : (r : ℝ) + s * k = t := by exact_mod_cast htr
    have e2 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
    have e3 : (r : ℝ) < s := by exact_mod_cast hrs
    have ht1 := (abs_le.1 htR)
    have hk1 : (s : ℝ) * k ≤ 80 * n ^ 2 * s := by linarith
    have hk2 : (s : ℝ) * (-(80 * n ^ 2 + 1)) < s * k := by linarith
    have hk1' : (k : ℝ) ≤ 80 * n ^ 2 := by nlinarith
    have hk2' : (-(80 * n ^ 2 + 1) : ℝ) < k := by nlinarith
    rw [Finset.mem_Icc]
    constructor
    · have : (-(80 * n ^ 2 + 1 : ℤ) : ℝ) < k := by push_cast; exact hk2'
      exact_mod_cast this.le
    · have : (k : ℝ) ≤ ((80 * n ^ 2 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · have hc : ((r : ℤ) : ZMod L) = a - (o + ((k * (s : ℕ) : ℤ) : ZMod L)) := by
      have : r = t - k * s := by linarith
      rw [this]; push_cast; rw [ht]; ring
    have h1 := dw_cyc_le_int _ _ r hc
    rw [abs_of_nonneg hr0] at h1
    have h2 : (cyclicDist a (o + ((k * (s : ℕ) : ℤ) : ZMod L)) : ℝ) ≤ r := by exact_mod_cast h1
    have h3 : (r : ℝ) ≤ s - 1 := by
      have : r ≤ s - 1 := by omega
      exact_mod_cast this
    linarith

end Long

private theorem dw_cut_one {l : ℕ} [NeZero l] {ar b : ℝ} (har : 0 < ar) (hb : 0 < b) (o x : Site l)
    (h : (torusDist x o : ℝ) / ar ≤ b / 2) : cutoff ar b o x = 1 := by
  unfold cutoff
  have : 1 ≤ (3 * b / 2 - (torusDist x o : ℝ) / ar) / b := by
    rw [le_div_iff₀ hb]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

private theorem dw_cut_zero {l : ℕ} [NeZero l] {ar b : ℝ} (hb : 0 < b) (o x : Site l)
    (h : 3 * b / 2 ≤ (torusDist x o : ℝ) / ar) : cutoff ar b o x = 0 := by
  unfold cutoff
  have : (3 * b / 2 - (torusDist x o : ℝ) / ar) / b ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  rw [max_eq_left this, min_eq_right zero_le_one]

private theorem dw_pEnergy_nonneg {l : ℕ} [NeZero l] (d : RespData l) (hmass : ∀ x, 0 < d.mass x)
    (hP : ∀ x z, 0 ≤ d.P x z) (φ : Site l → ℝ) : 0 ≤ pEnergy d φ := by
  unfold pEnergy
  have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => Finset.sum_nonneg
    fun z (_ : z ∈ Finset.univ) => mul_nonneg (mul_nonneg (hmass x).le (hP x z)) (sq_nonneg (φ x - φ z))
  positivity

/-- The energy of `φ` bounds the mass of transitions from `{φ = 1}` to `{φ = 0}`. -/
private theorem dw_energy_lb {l : ℕ} [NeZero l] (d : RespData l) (hmass : ∀ x, 0 < d.mass x)
    (hP : ∀ x z, 0 ≤ d.P x z) (hrev : ∀ x z, d.mass x * d.P x z = d.mass z * d.P z x)
    (φ : Site l → ℝ) :
    ∑ x, ∑ z, (if φ x = 1 ∧ φ z = 0 then d.mass x * d.P x z else 0) ≤ pEnergy d φ := by
  set A := ∑ x, ∑ z, (if φ x = 1 ∧ φ z = 0 then d.mass x * d.P x z else 0)
  have hA' : ∑ x, ∑ z, (if φ z = 1 ∧ φ x = 0 then d.mass x * d.P x z else 0) = A := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
      split_ifs <;> simp [hrev]
  have hpt : ∀ x z, (if φ x = 1 ∧ φ z = 0 then d.mass x * d.P x z else 0) +
      (if φ z = 1 ∧ φ x = 0 then d.mass x * d.P x z else 0) ≤
      d.mass x * d.P x z * (φ x - φ z) ^ 2 := fun x z => by
    have h0 := mul_nonneg (hmass x).le (hP x z)
    split_ifs with h1 h2 h2
    · exact absurd (h1.1.symm.trans h2.2) one_ne_zero
    · rw [h1.1, h1.2]; norm_num
    · rw [h2.1, h2.2]; norm_num
    · simp only [add_zero]; exact mul_nonneg h0 (sq_nonneg _)
  have h2 : A + A ≤ ∑ x, ∑ z, d.mass x * d.P x z * (φ x - φ z) ^ 2 := by
    nth_rewrite 2 [← hA']
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun z _ => hpt x z
  unfold pEnergy
  linarith

end LongTransitions

/-- (8.7): if every cutoff of a square of side `b ≥ 1` (units `a_r`) has energy
at most `K_e`, the restricted transition `P'` (ball `2nU`, lengths `≥ U/n`, `U ≥ 10n`) has
`∫P'1 dc ≤ C_n` and `‖P'1‖²_{L²(c)} ≤ C_n`. -/
theorem warm_longTransitions (n : ℕ) (Ke : ℝ) (hn : 1 ≤ n) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (ar U : ℝ) (o : Site l),
      0 < ar → 10 * n ≤ U → (∀ x, 0 < d.mass x) → (∀ x z, 0 ≤ d.P x z) →
      (∀ x, ∑ z, d.P x z = 1) → (∀ x z, d.mass x * d.P x z = d.mass z * d.P z x) →
      (∀ (o' : Site l) (b : ℝ), 1 ≤ b → pEnergy d (cutoff ar b o') ≤ Ke) →
      ∑ x, d.mass x * ∑ z, restrictedP d ar U n o x z ≤ Cn ∧
        ∑ x, d.mass x * (∑ z, restrictedP d ar U n o x z) ^ 2 ≤ Cn := by
  refine ⟨(160 * n ^ 2 + 3) ^ 2 * max Ke 0 + 1, by positivity, ?_⟩
  intro l _ d ar U o har hU hmass hP hrow hrev hE
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU0 : 0 < U := by linarith
  set b := U / (10 * n) with hb
  have hb1 : 1 ≤ b := by rw [hb, le_div_iff₀ (by positivity)]; linarith
  have hb0 : 0 < b := by linarith
  set ρ := b * ar / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set s : ℕ := max 1 ⌊ρ⌋₊
  set K : ℤ := 80 * n ^ 2 + 1 with hK
  set S := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K with hS
  let cen : ℤ × ℤ → Site l := fun k =>
    (o.1 + ((k.1 * (s : ℕ) : ℤ) : ZMod l), o.2 + ((k.2 * (s : ℕ) : ℤ) : ZMod l))
  have hcard : (S.card : ℝ) = (160 * n ^ 2 + 3) ^ 2 := by
    rw [hS, Finset.card_product, Int.card_Icc]
    have : (0 : ℤ) ≤ K + 1 - -K := by
      have : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
      rw [hK]; linarith
    push_cast
    rw [show ((K + 1 - -K).toNat : ℝ) = ((K + 1 - -K : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg this]
    rw [hK]; push_cast; ring
  have hcov : ∀ x z, restrictedP d ar U n o x z ≤
      ∑ k ∈ S, (if cutoff ar b (cen k) x = 1 ∧ cutoff ar b (cen k) z = 0 then d.P x z else 0) := by
    intro x z
    unfold restrictedP
    split_ifs with h
    · obtain ⟨hx, -, hxz⟩ := h
      have hR : (torusDist x o : ℝ) ≤ 40 * n ^ 2 * ρ := by
        have := (div_le_iff₀ har).1 hx
        rw [hρ, hb]; field_simp; nlinarith
      have h1 : (cyclicDist x.1 o.1 : ℝ) ≤ 40 * n ^ 2 * ρ :=
        le_trans (by exact_mod_cast le_max_left _ _) hR
      have h2 : (cyclicDist x.2 o.2 : ℝ) ≤ 40 * n ^ 2 * ρ :=
        le_trans (by exact_mod_cast le_max_right _ _) hR
      obtain ⟨k1, hk1, hc1⟩ := dw_cover1 n hρ0 rfl x.1 o.1 h1
      obtain ⟨k2, hk2, hc2⟩ := dw_cover1 n hρ0 rfl x.2 o.2 h2
      have hxc : (torusDist x (cen (k1, k2)) : ℝ) ≤ ρ := by
        have : torusDist x (cen (k1, k2)) = max (cyclicDist x.1 (o.1 + ((k1 * (s : ℕ) : ℤ) : ZMod l)))
            (cyclicDist x.2 (o.2 + ((k2 * (s : ℕ) : ℤ) : ZMod l))) := rfl
        rw [this, Nat.cast_max]
        exact max_le hc1 hc2
      have hxc' : (torusDist x (cen (k1, k2)) : ℝ) / ar ≤ b / 2 := by
        rw [div_le_iff₀ har]; rw [hρ] at hxc; linarith
      have hzc : 3 * b / 2 ≤ (torusDist z (cen (k1, k2)) : ℝ) / ar := by
        have ht : (torusDist x z : ℝ) ≤ torusDist x (cen (k1, k2)) + torusDist (cen (k1, k2)) z := by
          exact_mod_cast dw_dist_triangle x (cen (k1, k2)) z
        rw [dw_dist_comm (cen (k1, k2)) z] at ht
        have h10 : U / n = 10 * b := by rw [hb]; field_simp
        rw [h10] at hxz
        have e : (torusDist x z : ℝ) / ar ≤ (torusDist x (cen (k1, k2)) : ℝ) / ar +
            (torusDist z (cen (k1, k2)) : ℝ) / ar := by
          rw [← add_div]; exact div_le_div_of_nonneg_right ht har.le
        linarith
      have hmem : (k1, k2) ∈ S := Finset.mem_product.2 ⟨hk1, hk2⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
        if cutoff ar b (cen k) x = 1 ∧ cutoff ar b (cen k) z = 0 then d.P x z else 0)
        (fun k _ => by split_ifs <;> simp [hP x z]) hmem)
      rw [if_pos ⟨dw_cut_one har hb0 _ _ hxc', dw_cut_zero hb0 _ _ hzc⟩]
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hP x z]
  have hKe : 0 ≤ Ke := (dw_pEnergy_nonneg d hmass hP _).trans (hE o 1 le_rfl)
  have hfirst : ∑ x, d.mass x * ∑ z, restrictedP d ar U n o x z ≤ (160 * n ^ 2 + 3) ^ 2 * Ke := by
    calc ∑ x, d.mass x * ∑ z, restrictedP d ar U n o x z
        ≤ ∑ x, d.mass x * ∑ z, ∑ k ∈ S, (if cutoff ar b (cen k) x = 1 ∧
            cutoff ar b (cen k) z = 0 then d.P x z else 0) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z _ => hcov x z) (hmass x).le
      _ = ∑ k ∈ S, ∑ x, ∑ z, (if cutoff ar b (cen k) x = 1 ∧
            cutoff ar b (cen k) z = 0 then d.mass x * d.P x z else 0) := by
          rw [← Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm (t := S)]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ k ∈ S, Ke := Finset.sum_le_sum fun k _ =>
          (dw_energy_lb d hmass hP hrev _).trans (hE _ b hb1)
      _ = (160 * n ^ 2 + 3) ^ 2 * Ke := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hmax : (160 * n ^ 2 + 3 : ℝ) ^ 2 * Ke ≤ (160 * n ^ 2 + 3) ^ 2 * max Ke 0 + 1 := by
    have := mul_le_mul_of_nonneg_left (le_max_left Ke 0) (by positivity : (0 : ℝ) ≤ (160 * n ^ 2 + 3) ^ 2)
    linarith
  refine ⟨hfirst.trans hmax, le_trans ?_ (hfirst.trans hmax)⟩
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hmass x).le
  have h0 : 0 ≤ ∑ z, restrictedP d ar U n o x z := Finset.sum_nonneg fun z _ => by
    unfold restrictedP; split_ifs <;> simp [hP x z]
  have h1 : ∑ z, restrictedP d ar U n o x z ≤ 1 := by
    rw [← hrow x]
    exact Finset.sum_le_sum fun z _ => by unfold restrictedP; split_ifs <;> simp [hP x z]
  nlinarith

end Anderson2D.Warm
