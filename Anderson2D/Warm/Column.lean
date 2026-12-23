module

public import Anderson2D.Warm.Inverse
public import Anderson2D.Flow.Generator

/-!
# Column moments on a branch

The normalized column of the resolvent on a branch of positive roots without gap, its weighted
moments `Y`, `𝓘`, the errors `E_b`, `D_b` of (8.3), and (8.4) as generator inequalities.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Warm

section Objects

variable {l : ℕ} [NeZero l]

/-- The normalized column `z = Ce_a/√(Nc_a)` of §8.1.3. -/
def colZ (d : RespData l) (a : Site l) : Site l → ℂ :=
  fun x => d.C x a / ((Real.sqrt (d.m * d.mass a) : ℝ) : ℂ)

/-- `Y = ‖[b]z‖_{2q,c}^{2q} = ∑_x c_x^{1−q} b_x^{2q}|z_x|^{2q}`. -/
def colY (d : RespData l) (q : ℕ) (b : Site l → ℝ) (a : Site l) : ℝ :=
  ∑ x, d.mass x ^ (1 - (q : ℝ)) * b x ^ (2 * q) * ‖colZ d a x‖ ^ (2 * q)

/-- `𝓘 = ∫ b^{2q} f^{q−1} Pf dc`, `f_x = D_xa`. -/
def colI (d : RespData l) (q : ℕ) (b : Site l → ℝ) (a : Site l) : ℝ :=
  ∑ x, d.mass x * b x ^ (2 * q) * d.D x a ^ (q - 1) * ∑ y, d.P x y * d.D y a

/-- `E_b` of (8.3). -/
def colE (d : RespData l) (q : ℕ) (b : Site l → ℝ) (a : Site l) (T : ℝ) : ℝ :=
  T ^ (-(1 / (2 * (q : ℝ)))) *
    (wNorm (2 * q) d.mass (fun x => (b x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x) +
      Real.sqrt (∑ j, wNorm (2 * q) d.mass
        (fun x => (b x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d a y) x) ^ 2))

/-- `D_b` of (8.3), over real unit directions `θ`. -/
def colD (d : RespData l) (q : ℕ) (b : Site l → ℝ) (a : Site l) (T : ℝ) : ℝ :=
  T ^ (-(1 / (2 * (q : ℝ)))) * ⨆ θ : {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1},
    wNorm (2 * q) d.mass (fun x => (b x : ℂ) *
      (d.C *ᵥ fun y => (∑ j, (θ.1 j : ℂ) * d.ξ j y) * colZ d a y) x)

end Objects

variable {l : ℕ} [NeZero l]

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem col_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
theorem col_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := col_jet_deriv h
  obtain ⟨b1, b2⟩ := col_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- Jets of functions that agree near `0` agree. -/
theorem col_jet_congr {g h : ℝ → 𝕂} {d₁ d₂ : 𝕂} (hj : Jet2 g d₁ d₂)
    (he : g =ᶠ[𝓝 0] h) : Jet2 h d₁ d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := hj
  refine ⟨g', ?_, h0, h2⟩
  filter_upwards [hev, he.eventuallyEq_nhds] with t ht hte
  exact ht.congr_of_eventuallyEq hte.symm

/-- The jet of a constant. -/
private theorem col_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a sum. -/
private theorem col_jet_add {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) : Jet2 (fun t => f t + g t) (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, by beta_reduce; rw [hf0, hg0], hf2.add hg2⟩
  filter_upwards [hfe, hge] with t h1 h2
  exact h1.add h2

/-- The jet of a finite sum. -/
private theorem col_jet_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂} {f₁ f₂ : ι → 𝕂}
    (hf : ∀ i, Jet2 (f i) (f₁ i) (f₂ i)) :
    Jet2 (fun t => ∑ i ∈ s, f i t) (s.sum f₁) (s.sum f₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using col_jet_const (0 : 𝕂)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact col_jet_add (hf i) ih

/-- The jet of a product. -/
private theorem col_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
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
private theorem col_jet_mul' {f g : ℝ → 𝕂} {f₀ g₀ f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) (hf0 : f 0 = f₀) (hg0 : g 0 = g₀) :
    Jet2 (fun t => f t * g t) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * (f₁ * g₁) + f₀ * g₂) := by
  subst hf0 hg0
  exact col_jet_mul hf hg

/-- The jet of `c • f` for a real constant `c`. -/
private theorem col_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := col_jet_mul (col_jet_const c) hf
  simpa using this

/-- The jet of a composition with a scalar function whose derivative is differentiable at the
point. -/
private theorem col_jet_comp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) {φ φ' : ℝ → ℝ} {φ₂ : ℝ}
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
theorem col_jet_ofReal {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => ((f t : ℝ) : ℂ)) (f₁ : ℂ) (f₂ : ℂ) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => ((f' t : ℝ) : ℂ), ?_, by beta_reduce; rw [hf0], hf2.ofReal_comp⟩
  filter_upwards [hfe] with t h1
  exact h1.ofReal_comp

/-- The jet of the imaginary part. -/
theorem col_jet_im {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => (f t).im) f₁.im f₂.im := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  have him : ∀ {g : ℝ → ℂ} {g₁ : ℂ} {t : ℝ}, HasDerivAt g g₁ t →
      HasDerivAt (fun t => (g t).im) g₁.im t := fun {g g₁ t} h => by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t => (f' t).im, ?_, by beta_reduce; rw [hf0], him hf2⟩
  filter_upwards [hfe] with t h1
  exact him h1

/-- The values of a jet may be rewritten. -/
private theorem col_jet_val {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂) (h₁ : d₁ = e₁)
    (h₂ : d₂ = e₂) : Jet2 g e₁ e₂ := by
  subst h₁ h₂
  exact h

/-- The jet of the logarithm of a positive function. -/
private theorem col_jet_log {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.log (f t)) (f₁ / f 0) (f₂ / f 0 - f₁ ^ 2 / f 0 ^ 2) := by
  have hφ : ∀ᶠ x in 𝓝 (f 0), HasDerivAt Real.log (x⁻¹) x :=
    (lt_mem_nhds h0).mono fun x hx => Real.hasDerivAt_log hx.ne'
  have hφ' : HasDerivAt (fun x : ℝ => x⁻¹) (-(f 0 ^ 2)⁻¹) (f 0) := hasDerivAt_inv h0.ne'
  refine col_jet_val (col_jet_comp hf hφ hφ') ?_ ?_
  · field_simp
  · field_simp
    ring

/-- The jet of the exponential. -/
private theorem col_jet_exp {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => Real.exp (f t)) (Real.exp (f 0) * f₁)
      (Real.exp (f 0) * f₁ * f₁ + Real.exp (f 0) * f₂) :=
  col_jet_comp hf (Eventually.of_forall fun x => Real.hasDerivAt_exp x) (Real.hasDerivAt_exp _)

/-- Near a positive point the square root is `exp (log x / 2)`. -/
private theorem col_sqrt_eq {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  ring_nf

/-- The jet of the square root of a positive function. -/
theorem col_jet_sqrt {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) (h0 : 0 < f 0) :
    Jet2 (fun t => Real.sqrt (f t)) (Real.sqrt (f 0) * (f₁ / (2 * f 0)))
      (Real.sqrt (f 0) * (f₂ / (2 * f 0) - f₁ ^ 2 / (4 * f 0 ^ 2))) := by
  have hc : ContinuousAt f 0 := by
    obtain ⟨f', hfe, -, -⟩ := hf
    exact hfe.self_of_nhds.continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t := hc.eventually (lt_mem_nhds h0)
  have hj := col_jet_exp (col_jet_const_mul (1 / 2 : ℝ) (col_jet_log hf h0))
  have he : (fun t => Real.exp (1 / 2 * Real.log (f t))) =ᶠ[𝓝 0] fun t => Real.sqrt (f t) :=
    hpos.mono fun t ht => by
      beta_reduce
      rw [col_sqrt_eq ht]
      ring_nf
  have h2 : Real.exp (1 / 2 * Real.log (f 0)) = Real.sqrt (f 0) := by
    rw [col_sqrt_eq h0]
    ring_nf
  refine col_jet_val (col_jet_congr hj he) ?_ ?_
  · simp only [h2]
    field_simp
  · simp only [h2]
    field_simp
    ring

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
theorem col_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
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
theorem col_inv_hasDerivAt (A : Matrix (Site l) (Site l) ℂ) {w : ℝ → Site l → ℂ}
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
private theorem col_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The hopping matrix is Hermitian. -/
private theorem col_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
private theorem col_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  col_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private theorem col_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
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

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
theorem col_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Entry of a product through a diagonal. -/
theorem col_mdm_apply (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ x, M a x * w x * N x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The second derivative of `G` along a curve, from the product rule. -/
theorem col_second (G : Matrix (Site l) (Site l) ℂ) (W V : Site l → ℂ) (a b : Site l) :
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

/-- The square root is smooth at a positive point. -/
theorem col_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => col_sqrt_eq hy)

omit [NeZero l] in
/-- The derivative of the square root of a positive function. -/
theorem col_hasDeriv_sqrt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h0 : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (Real.sqrt (f x) * (f' / (2 * f x))) x := by
  have h1 := ((hf.log h0.ne').div_const 2).exp
  have he : (fun t => Real.sqrt (f t)) =ᶠ[𝓝 x] fun t => Real.exp (Real.log (f t) / 2) :=
    (hf.continuousAt.eventually (lt_mem_nhds h0)).mono fun t ht => col_sqrt_eq ht
  refine (h1.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← col_sqrt_eq h0]
  field_simp

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
theorem col_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp

/-! ### Algebra of the frozen state -/

/-- `𝔪 c_a = β y_a²`. -/
private theorem col_mmass (d : RespData l) (hm : 0 < d.m) (a : Site l) :
    d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `√β e_j = β y Z(j)` entrywise. -/
private theorem col_e_Zdir (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (j x : Site l) :
    (Real.sqrt d.β : ℂ) * (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) =
      (d.β : ℂ) * (d.y x : ℂ) * d.Zdir j x := by
  by_cases h : x = j
  · subst h
    have hs : 0 < Real.sqrt d.β := Real.sqrt_pos.mpr hβ
    have hyx := hy x
    simp only [RespData.Zdir, ite_true, Pi.single_eq_same]
    rw [col_mmass d hm, Real.sqrt_mul hβ.le, Real.sqrt_sq hyx.le]
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have h1 : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h2 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyx.ne'
    push_cast
    field_simp
    linear_combination hsq
  · simp [RespData.Zdir, h]

/-- The first-order equation in the form `n = −G_{·j}² + Q n`. -/
private theorem col_first_Q (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b) (j : Site l)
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
theorem col_alg_u (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a : Site l) : (Real.sqrt d.β : ℂ) * n a = (d.y a : ℂ) * d.u j a := by
  have hn : ∀ a, n a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := fun a => by
    rw [← col_first_Q d hsym j n a]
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
    have hZj := col_e_Zdir d hm hβ hy j j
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
theorem col_C_apply (d : RespData l) (a b : Site l) :
    d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) := rfl

/-- The entries of `CBC`. -/
private theorem col_CBC (d : RespData l) (a b : Site l) :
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
private theorem col_ZZ (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGν : ∀ a, d.G a a = d.ν a) (j a b : Site l) :
    ∑ x, ∑ y, d.C a x * d.C x y * d.C y b * (d.Zdir j x * d.Zdir j y) =
      d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hZ0 : ∀ x, x ≠ j → d.Zdir j x = 0 := fun x h => by simp [RespData.Zdir, h]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hZ0 x hx]) (by simp)]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hZ0 y hy]) (by simp)]
  have hZj := col_e_Zdir d hm hβ hy j j
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y j) : ℂ) = (d.y j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy j).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyj : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hCjj : d.C j j = (d.β : ℂ) * (d.y j : ℂ) * d.ν j := by
    rw [col_C_apply, hGν, ← hσ]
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
private theorem col_W_X (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (x : Site l) :
    (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x =
      (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * (d.Zdir j x - d.u j x) := by
  have hu := col_alg_u d hm hβ hy hsym hdet j h1 x
  have he := col_e_Zdir d hm hβ hy j x
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  refine mul_left_cancel₀ hs0 ?_
  linear_combination he - (d.β : ℂ) * hu - (d.y x : ℂ) * (d.Zdir j x - d.u j x) * hs

/-- The second-order term in `C`-form:
`β √y_a (β ∑_j G[W_j]G[W_j]G)_ab √y_b = (CBC)_ab + ∑_j C_aj (ν_j/y_j) C_jb`. -/
private theorem col_alg_K (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  have hW := fun j => col_W_X d hm hβ hy hsym hdet j (h1 j)
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [col_CBC]
  simp_rw [← col_ZZ d hm hβ hy hGν]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hW j x, hW j y]
  simp only [col_C_apply]
  rw [← hσ x, ← hσ y, ← hs]
  ring

/-- The drift of the root field: `∂_s ν_a + (β/2) ∑_j ∂²_j ν_a = y_a v_a`. -/
theorem col_alg_v (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
    have hk := col_alg_K d hm hβ hy hsym hdet hGν h1 a a
    have e : ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j a =
        (d.β : ℂ) * (d.y a : ℂ) * ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [col_C_apply]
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
    rw [col_mmass d hm]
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
theorem col_xi (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j : Site l) :
    d.ξ j = d.Zdir j - d.u j := by
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
    rw [sub_mulVec, one_mulVec, sub_add_cancel]
  simp only [RespData.ξ, RespData.u]
  conv_lhs => rw [hZ]
  rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]

/-- The noise of the resolvent in `C`-form: `√β β √y_a (n_j G)_ab √y_b = N(j)_ab`. -/
theorem col_alg_N (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  rw [RespData.Nxi, Matrix.neg_apply, col_mdm_apply, col_xi d hdet]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [col_W_X d hm hβ hy hsym hdet j h1 x]
  simp only [col_C_apply, Pi.sub_apply]
  rw [← hσ x, ← hs]
  ring

/-- The drift of the resolvent in `C`-form: `β √y_a (𝓛G)_ab √y_b = (C𝒱C)_ab`. -/
theorem col_alg_V (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  have hv := col_alg_v d hm hβ hy hsym hdet hGν h1 h2 hs
  have hK := col_alg_K d hm hβ hy hsym hdet hGν h1 a b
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
    simp only [col_C_apply]
    have := hyc x
    field_simp
    rw [← hσ x]
    ring
  have eB : (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) *
      (∑ x, d.G a x * ((d.β : ℂ) * ((d.y x : ℂ) * d.v x)) * d.G x b) * (Real.sqrt (d.y b) : ℂ) =
      (d.C * diagonal d.v * d.C) a b := by
    rw [col_mdm_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [col_C_apply]
    rw [← hσ x]
    ring
  rw [hin, hVc]
  linear_combination -eA + eB + hK

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
theorem col_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  col_jet_unique (col_jet_line (col_slice hF) _) h


/-- The product rule for the noise coefficient and the generator:
`n_j(FG) = n_j F·G + F·n_j G` and `𝓛(FG) = 𝓛F·G + F·𝓛G + ∑_j n_j F·n_j G`. -/
theorem col_prod_rule {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' * G p') p j =
      noiseCoef γ F p j * G p + F p * noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' * G p') p =
      gen γ F p * G p + F p * gen γ G p + ∑ j, noiseCoef γ F p j * noiseCoef γ G p j := by
  have hFG : ContDiffAt ℝ 2 (fun p' => F p' * G p') p := hF.mul hG
  have hv := fun j => col_jet_vals hFG j (col_jet_mul' (col_jet_line (col_slice hF) (Pi.single j 1))
    (col_jet_line (col_slice hG) (Pi.single j 1)) (by rw [col_line0]) (by rw [col_line0]))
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

/-- The final collection of terms in the drift of `C_ab`. -/
theorem col_C_alg (β σa σb G LG sβ va vb : ℂ) (ra rb X : Site l → ℂ) :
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

/-! ### Real generator calculus -/

/-- `f` is `C²` at `p`, and the real cast of `f` has noise coefficients `n` and generator `L`. -/
local macro "RGen " γ:term:max ppSpace p:term:max ppSpace f:term:max ppSpace n:term:max ppSpace
    L:term:max : term =>
  `(ContDiffAt ℝ 2 $f $p ∧
    (∀ j, noiseCoef $γ (fun p' => (($f p' : ℝ) : ℂ)) $p j = (($n j : ℝ) : ℂ)) ∧
    gen $γ (fun p' => (($f p' : ℝ) : ℂ)) $p = (($L : ℝ) : ℂ))

section Calculus

variable {γ : ℝ} {p : (Site l → ℝ) × ℝ}

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem col_slice' {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {F : (Site l → ℝ) × ℝ → F'} (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The directional derivatives of a function whose `Z`-slice is `C²`, read off a jet. -/
private theorem col_jet_vals' {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    {F : (Site l → ℝ) × ℝ → 𝕂}
    (hF : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1) (j : Site l) {d₁ d₂ : 𝕂}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  col_jet_unique (col_jet_line hF _) h

/-- A `C²` function of the state is differentiable in `s`. -/
private theorem col_hasDeriv_slice {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    {F : (Site l → ℝ) × ℝ → 𝕂} (hF : ContDiffAt ℝ 2 F p) :
    HasDerivAt (fun s => F (p.1, s)) (deriv (fun s => F (p.1, s)) p.2) p.2 :=
  ((hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by norm_num)).hasDerivAt

/-- The noise coefficients and generator of the real cast of a `C²` real function. -/
private theorem col_rgen_of {f : (Site l → ℝ) × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    RGen γ p f (fun j => Real.sqrt (remVar γ p.2) *
        fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1))
      (deriv (fun s => f (p.1, s)) p.2 + remVar γ p.2 / 2 *
        ∑ j, iteratedFDeriv ℝ 2 (fun Z => f (Z, p.2)) p.1 (fun _ => Pi.single j 1)) := by
  have hF : ContDiffAt ℝ 2 (fun p' => ((f p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hf
  have hv := fun j => col_jet_vals hF j
    (col_jet_ofReal (col_jet_line (col_slice' hf) (Pi.single j (1 : ℝ))))
  have hs := (col_hasDeriv_slice hf).ofReal_comp
  refine ⟨hf, fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hv j).1]
    push_cast
    ring
  · simp only [gen, hs.deriv, fun j => (hv j).2]
    push_cast
    ring

/-- The values of a real generator. -/
private theorem col_rgen_vals {f : (Site l → ℝ) × ℝ → ℝ} {n : Site l → ℝ} {L : ℝ}
    (h : RGen γ p f n L) :
    (∀ j, n j = Real.sqrt (remVar γ p.2) * fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1)) ∧
      L = deriv (fun s => f (p.1, s)) p.2 + remVar γ p.2 / 2 *
        ∑ j, iteratedFDeriv ℝ 2 (fun Z => f (Z, p.2)) p.1 (fun _ => Pi.single j 1) := by
  have h' := col_rgen_of (γ := γ) h.1
  refine ⟨fun j => Complex.ofReal_injective ?_, Complex.ofReal_injective ?_⟩
  · rw [← h.2.1 j, h'.2.1 j]
  · rw [← h.2.2, h'.2.2]

/-- The product rule for real generators. -/
theorem col_rgen_mul (hγ : 0 < γ) {f g : (Site l → ℝ) × ℝ → ℝ} {nf ng : Site l → ℝ}
    {Lf Lg : ℝ} (hf : RGen γ p f nf Lf) (hg : RGen γ p g ng Lg) :
    RGen γ p (fun p' => f p' * g p') (fun j => nf j * g p + f p * ng j)
      (Lf * g p + f p * Lg + ∑ j, nf j * ng j) := by
  have hF : ContDiffAt ℝ 2 (fun p' => ((f p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hf.1
  have hG : ContDiffAt ℝ 2 (fun p' => ((g p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hg.1
  have P := col_prod_rule hγ hF hG
  have he : (fun p' => (((f p' * g p' : ℝ)) : ℂ)) =
      fun p' => ((f p' : ℝ) : ℂ) * ((g p' : ℝ) : ℂ) := funext fun p' => by push_cast; ring
  refine ⟨hf.1.mul hg.1, fun j => ?_, ?_⟩
  · rw [he, P.1 j, hf.2.1 j, hg.2.1 j]
    push_cast
    ring
  · rw [he, P.2, hf.2.2, hg.2.2]
    simp only [hf.2.1, hg.2.1]
    push_cast
    ring

/-- A constant has no noise and no drift. -/
theorem col_rgen_const (c : ℝ) : RGen γ p (fun _ => c) (fun _ => 0) 0 := by
  have h := col_rgen_of (γ := γ) (p := p) (contDiffAt_const (c := c))
  refine ⟨contDiffAt_const, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    simp
  · rw [h.2.2]
    simp [iteratedFDeriv_const_of_ne two_ne_zero]

/-- The chain rule for a real function of a real generator. -/
private theorem col_rgen_comp (hγ : 0 < γ) {f : (Site l → ℝ) × ℝ → ℝ} {n : Site l → ℝ}
    {L : ℝ} (hf : RGen γ p f n L) {φ φ' : ℝ → ℝ} {φ₂ : ℝ} (hφc : ContDiffAt ℝ 2 φ (f p))
    (hφ : ∀ᶠ x in 𝓝 (f p), HasDerivAt φ (φ' x) x) (hφ' : HasDerivAt φ' φ₂ (f p)) :
    RGen γ p (fun p' => φ (f p')) (fun j => φ' (f p) * n j)
      (φ' (f p) * L + φ₂ / 2 * ∑ j, n j ^ 2) := by
  obtain ⟨hn, hL⟩ := col_rgen_vals hf
  have hc : ContDiffAt ℝ 2 (fun p' => φ (f p')) p := hφc.comp p hf.1
  have h := col_rgen_of (γ := γ) hc
  have hsl : ContDiffAt ℝ 2 (fun Z => f (Z, p.2)) p.1 := col_slice' hf.1
  have hjet : ∀ j, Jet2 (fun t : ℝ => φ (f (p.1 + t • Pi.single j (1 : ℝ), p.2)))
      (φ' (f p) * fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1))
      (φ₂ * fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1) *
          fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1) +
        φ' (f p) * iteratedFDeriv ℝ 2 (fun Z => f (Z, p.2)) p.1 (fun _ => Pi.single j 1)) :=
    fun j => by
    have hj := col_jet_line hsl (Pi.single j (1 : ℝ))
    have h0 : f (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) = f p := by
      rw [col_line0]
    have hφ0 : ∀ᶠ x in 𝓝 (f (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2)),
        HasDerivAt φ (φ' x) x := by rw [h0]; exact hφ
    have hφ'0 : HasDerivAt φ' φ₂ (f (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2)) := by
      rw [h0]; exact hφ'
    exact col_jet_val (col_jet_comp hj hφ0 hφ'0) (by simp only [h0]) (by simp only [h0])
  have hv := fun j => col_jet_vals' (col_slice' hc) j (hjet j)
  have hds : HasDerivAt (fun s => φ (f (p.1, s)))
      (φ' (f p) * deriv (fun s => f (p.1, s)) p.2) p.2 := by
    have h1 := (hφ.self_of_nhds).comp p.2 (col_hasDeriv_slice hf.1)
    exact h1
  have hβ : 0 ≤ remVar γ p.2 := (mul_pos hγ (Real.exp_pos _)).le
  have hsq : Real.sqrt (remVar γ p.2) ^ 2 = remVar γ p.2 := Real.sq_sqrt hβ
  refine ⟨hc, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    beta_reduce
    rw [(hv j).1, hn j]
    ring_nf
  · rw [h.2.2, hds.deriv]
    simp only [fun j => (hv j).2]
    rw [hL]
    simp only [hn]
    congr 1
    simp only [Finset.mul_sum]
    rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, hsq]
    ring

/-- The power rule in relative form: if `n_j f = f α_j` and `𝓛f = fΛ` with `f > 0`, then
`n_j f^r = f^r rα_j` and `𝓛f^r = f^r (rΛ + r(r − 1)/2 ∑_j α_j²)`. -/
theorem col_rgen_rpow (hγ : 0 < γ) {f : (Site l → ℝ) × ℝ → ℝ} {α : Site l → ℝ}
    {Λ : ℝ} (hf : RGen γ p f (fun j => f p * α j) (f p * Λ)) (hpos : 0 < f p) (r : ℝ) :
    RGen γ p (fun p' => f p' ^ r) (fun j => f p ^ r * (r * α j))
      (f p ^ r * (r * Λ + r * (r - 1) / 2 * ∑ j, α j ^ 2)) := by
  have hφc : ContDiffAt ℝ 2 (fun x : ℝ => x ^ r) (f p) :=
    Real.contDiffAt_rpow_const_of_ne hpos.ne'
  have hφ : ∀ᶠ x in 𝓝 (f p), HasDerivAt (fun x : ℝ => x ^ r) (r * x ^ (r - 1)) x :=
    (lt_mem_nhds hpos).mono fun x hx => Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hφ' : HasDerivAt (fun x : ℝ => r * x ^ (r - 1)) (r * ((r - 1) * f p ^ (r - 1 - 1)))
      (f p) := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul r
  have h := col_rgen_comp hγ hf hφc hφ hφ'
  have e1 : f p ^ (r - 1) * f p = f p ^ r := by
    rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']
  have e2 : f p ^ (r - 1 - 1) * f p ^ 2 = f p ^ r := by
    rw [Real.rpow_sub_one hpos.ne', Real.rpow_sub_one hpos.ne']
    field_simp
  refine ⟨h.1, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    congr 1
    linear_combination (r * α j) * e1
  · rw [h.2.2]
    congr 1
    simp only [mul_pow, ← Finset.mul_sum]
    linear_combination (r * Λ) * e1 + (r * (r - 1) / 2 * ∑ j, α j ^ 2) * e2

/-- Jets are carried by a continuous `ℝ`-linear map. -/
private theorem col_jet_clm {f : ℝ → ℂ} {f₁ f₂ : ℂ} (P : ℂ →L[ℝ] ℂ) (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => P (f t)) (P f₁) (P f₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => P (f' t), ?_, by simp only [hf0], P.hasFDerivAt.comp_hasDerivAt _ hf2⟩
  filter_upwards [hfe] with t h
  exact P.hasFDerivAt.comp_hasDerivAt t h

/-- Noise coefficients and generator commute with a continuous `ℝ`-linear map. -/
theorem col_cgen_clm (P : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun p' => P (F p')) p ∧
      (∀ j, noiseCoef γ (fun p' => P (F p')) p j = P (noiseCoef γ F p j)) ∧
      gen γ (fun p' => P (F p')) p = P (gen γ F p) := by
  have hc : ContDiffAt ℝ 2 (fun p' => P (F p')) p := P.contDiff.contDiffAt.comp p hF
  have hv := fun j => col_jet_vals hc j (col_jet_clm P (col_jet_line (col_slice hF)
    (Pi.single j (1 : ℝ))))
  have hs : HasDerivAt (fun s => P (F (p.1, s))) (P (deriv (fun s => F (p.1, s)) p.2)) p.2 :=
    P.hasFDerivAt.comp_hasDerivAt _ (col_hasDeriv_slice hF)
  refine ⟨hc, fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hv j).1]
    rw [← Complex.real_smul, ← Complex.real_smul, P.map_smul]
  · simp only [gen, hs.deriv, fun j => (hv j).2]
    rw [← Complex.real_smul, ← Complex.real_smul, P.map_add, P.map_smul, map_sum]

/-- The squared modulus of a complex function: `n_j|F|² = 2Re(F̄ n_jF)` and
`𝓛|F|² = 2Re(F̄ 𝓛F) + ∑_j |n_jF|²`. -/
theorem col_rgen_normSq (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℂ}
    (hF : ContDiffAt ℝ 2 F p) {nF : Site l → ℂ} {LF : ℂ}
    (hn : ∀ j, noiseCoef γ F p j = nF j) (hL : gen γ F p = LF) :
    RGen γ p (fun p' => ‖F p'‖ ^ 2) (fun j => 2 * ((starRingEnd ℂ) (F p) * nF j).re)
      (2 * ((starRingEnd ℂ) (F p) * LF).re + ∑ j, ‖nF j‖ ^ 2) := by
  have hC := col_cgen_clm (γ := γ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) hF
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hC
  have P := col_prod_rule hγ hF hC.1
  have he : (fun p' => ((‖F p'‖ ^ 2 : ℝ) : ℂ)) = fun p' => F p' * (starRingEnd ℂ) (F p') :=
    funext fun p' => by rw [Complex.mul_conj']; push_cast; ring
  have hK : ContDiffAt ℝ 2 (fun p' => ‖F p'‖ ^ 2) p := by
    have h1 : ContDiffAt ℝ 2 (fun p' => (F p').re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p hF
    have h2 : ContDiffAt ℝ 2 (fun p' => (F p').im) p :=
      Complex.imCLM.contDiff.contDiffAt.comp p hF
    have e : (fun p' => ‖F p'‖ ^ 2) = fun p' => (F p').re * (F p').re + (F p').im * (F p').im :=
      funext fun p' => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [e]
    exact (h1.mul h1).add (h2.mul h2)
  refine ⟨hK, fun j => ?_, ?_⟩
  · rw [he, P.1 j, hC.2.1 j, hn j]
    rw [← Complex.add_conj]
    simp only [map_mul, Complex.conj_conj]
    ring
  · rw [he, P.2, hC.2.2, hL]
    simp only [hC.2.1, hn]
    have e2 : ∀ j, nF j * (starRingEnd ℂ) (nF j) = ((‖nF j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [Complex.mul_conj']; push_cast; ring
    simp only [e2]
    have e3 : LF * (starRingEnd ℂ) (F p) + F p * (starRingEnd ℂ) LF =
        ((2 * ((starRingEnd ℂ) (F p) * LF).re : ℝ) : ℂ) := by
      rw [← Complex.add_conj]
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [e3]
    push_cast
    ring

/-- Weighted sums with weights depending on `s` only and differentiable in `s`. -/
theorem col_wsum {ι : Type*} [Fintype ι] {h : ι → (Site l → ℝ) × ℝ → ℝ}
    {nh : ι → Site l → ℝ} {Lh : ι → ℝ} (hh : ∀ i, RGen γ p (h i) (nh i) (Lh i))
    {w : ι → ℝ → ℝ} {w' : ι → ℝ} (hw : ∀ i, HasDerivAt (w i) (w' i) p.2) :
    (∀ j, noiseCoef γ (fun p' => ((∑ i, w i p'.2 * h i p' : ℝ) : ℂ)) p j =
      ((∑ i, w i p.2 * nh i j : ℝ) : ℂ)) ∧
    gen γ (fun p' => ((∑ i, w i p'.2 * h i p' : ℝ) : ℂ)) p =
      ((∑ i, (w' i * h i p + w i p.2 * Lh i) : ℝ) : ℂ) := by
  have hv := fun i => col_rgen_vals (hh i)
  have hsl : ∀ i, ContDiffAt ℝ 2 (fun Z => h i (Z, p.2)) p.1 := fun i => col_slice' (hh i).1
  have hS : ContDiffAt ℝ 2 (fun Z => (((∑ i, w i p.2 * h i (Z, p.2)) : ℝ) : ℂ)) p.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p.1
      (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hsl i))
  have hjet : ∀ j, Jet2 (fun t : ℝ => (((∑ i, w i p.2 * h i (p.1 + t • Pi.single j (1 : ℝ), p.2))
      : ℝ) : ℂ)) ((∑ i, w i p.2 * fderiv ℝ (fun Z => h i (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ)
      ((∑ i, w i p.2 * iteratedFDeriv ℝ 2 (fun Z => h i (Z, p.2)) p.1 (fun _ => Pi.single j 1) :
        ℝ) : ℂ) := fun j =>
    col_jet_ofReal (col_jet_sum Finset.univ fun i =>
      col_jet_const_mul (w i p.2) (col_jet_line (hsl i) (Pi.single j (1 : ℝ))))
  have hvals := fun j => col_jet_vals' (F := fun p' => (((∑ i, w i p'.2 * h i p') : ℝ) : ℂ))
    hS j (hjet j)
  have hs : HasDerivAt (fun s => ∑ i, w i s * h i (p.1, s))
      (∑ i, (w' i * h i p + w i p.2 * deriv (fun s => h i (p.1, s)) p.2)) p.2 :=
    HasDerivAt.fun_sum fun i _ => (hw i).mul (col_hasDeriv_slice (hh i).1)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hvals j).1]
    simp only [(hv _).1 j]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [gen, hs.ofReal_comp.deriv, fun j => (hvals j).2]
    simp only [(hv _).2]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring

end Calculus

/-! ### Weighted Hölder bounds at a frozen state -/

section Holder

/-- `N = T^{−1/(2q)}‖f‖_{2q,c}` satisfies `N ≥ 0` and `N^{2q} = T⁻¹∑_x c_x^{1−q}|f_x|^{2q}`. -/
theorem col_wn_pow {q : ℕ} (hq : 0 < q) {T : ℝ} (hT : 0 < T) (c : Site l → ℝ)
    (hc : ∀ x, 0 ≤ c x) (f : Site l → ℂ) :
    0 ≤ T ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) c f ∧
      (T ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) c f) ^ (2 * q) =
        (∑ x, c x ^ (1 - (q : ℝ)) * ‖f x‖ ^ (2 * q)) / T := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hS : ∑ x, c x ^ (1 - 2 * (q : ℝ) / 2) * ‖f x‖ ^ (2 * (q : ℝ)) =
      ∑ x, c x ^ (1 - (q : ℝ)) * ‖f x‖ ^ (2 * q) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (2 * (q : ℝ)) = ((2 * q : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.rpow_natCast]
    congr 2
    push_cast
    ring
  have hS0 : 0 ≤ ∑ x, c x ^ (1 - (q : ℝ)) * ‖f x‖ ^ (2 * q) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hc x) _) (by positivity)
  have hw : wNorm (2 * q) c f =
      (∑ x, c x ^ (1 - (q : ℝ)) * ‖f x‖ ^ (2 * q)) ^ (1 / (2 * (q : ℝ))) := by
    rw [wNorm, hS]
  refine ⟨mul_nonneg (Real.rpow_nonneg hT.le _) (by rw [hw]; exact Real.rpow_nonneg hS0 _), ?_⟩
  rw [hw, mul_pow, ← Real.rpow_mul_natCast hT.le, ← Real.rpow_mul_natCast hS0]
  have e1 : -(1 / (2 * (q : ℝ))) * ((2 * q : ℕ) : ℝ) = -1 := by
    push_cast
    field_simp
  have e2 : 1 / (2 * (q : ℝ)) * ((2 * q : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [e1, e2, Real.rpow_neg_one, Real.rpow_one]
  ring

/-- `Ŷ^r ≤ L` for `0 ≤ r ≤ 1`, `0 ≤ Ŷ ≤ L`, `1 ≤ L`. -/
theorem col_rpow_le {Y L r : ℝ} (hY : 0 ≤ Y) (hYL : Y ≤ L) (hL : 1 ≤ L) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : Y ^ r ≤ L := by
  rcases le_total Y 1 with h | h
  · exact (Real.rpow_le_one hY h hr0).trans hL
  · calc Y ^ r ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hr1
      _ = Y := Real.rpow_one Y
      _ ≤ L := hYL

/-- Hölder for the weights `ω_x = b_x^{2q}T⁻¹c_x^{1−q}K_x^{q−1}`, `q ∈ {1, 2}`:
`∑_x ω_x √K_x |Θ_x| ≤ Ŷ^{1−1/(2q)} T^{−1/(2q)}‖bΘ‖_{2q,c}` with `Ŷ = ∑_x b^{2q}T⁻¹c^{1−q}K^q`. -/
theorem col_holder1 {q : ℕ} (hq : q = 1 ∨ q = 2) {T : ℝ} (hT : 0 < T)
    {c b K : Site l → ℝ} (hc : ∀ x, 0 < c x) (hb : ∀ x, 0 ≤ b x) (hK : ∀ x, 0 ≤ K x)
    (Θ : Site l → ℂ) :
    ∑ x, b x ^ (2 * q) / T * (c x ^ (1 - (q : ℝ)) * K x ^ (q - 1)) *
        (Real.sqrt (K x) * ‖Θ x‖) ≤
      (∑ x, b x ^ (2 * q) / T * (c x ^ (1 - (q : ℝ)) * K x ^ q)) ^ (1 - 1 / (2 * (q : ℝ))) *
        (T ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) c (fun x => (b x : ℂ) * Θ x)) := by
  have hq0 : 0 < q := by rcases hq with rfl | rfl <;> norm_num
  obtain ⟨hN0, hN⟩ := col_wn_pow hq0 hT c (fun x => (hc x).le) (fun x => (b x : ℂ) * Θ x)
  generalize T ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) c (fun x => (b x : ℂ) * Θ x) = Nn
    at hN0 hN ⊢
  have hbΘ : ∀ x, ‖(b x : ℂ) * Θ x‖ = b x * ‖Θ x‖ := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb x)]
  simp only [hbΘ] at hN
  have hsK : ∀ x, Real.sqrt (K x) ^ 2 = K x := fun x => Real.sq_sqrt (hK x)
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 hT.le
  rcases hq with rfl | rfl
  · simp only [Nat.cast_one, Nat.reduceSub, sub_self, Real.rpow_zero, pow_zero,
      pow_one, one_mul, mul_one] at hN ⊢
    norm_num
    rw [← Real.sqrt_eq_rpow]
    have hY0 : 0 ≤ ∑ x, b x ^ 2 / T * K x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) hT.le) (hK x)
    have hS0 : 0 ≤ ∑ x, b x ^ 2 / T * (Real.sqrt (K x) * ‖Θ x‖) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) hT.le)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hcs : (∑ x, b x ^ 2 / T * (Real.sqrt (K x) * ‖Θ x‖)) ^ 2 ≤
        (∑ x, b x ^ 2 / T * K x) * ∑ x, (b x * ‖Θ x‖) ^ 2 / T := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_)
        (fun x _ => ?_)
      · exact mul_nonneg (div_nonneg (sq_nonneg _) hT.le) (hK x)
      · exact div_nonneg (sq_nonneg _) hT.le
      · apply le_of_eq
        rw [mul_pow, mul_pow, hsK]
        field_simp
    rw [← Finset.sum_div, ← hN] at hcs
    refine (pow_le_pow_iff_left₀ hS0 (mul_nonneg (Real.sqrt_nonneg _) hN0) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hY0]
    exact hcs
  · simp only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceSub, pow_one] at hN ⊢
    norm_num at hN ⊢
    simp only [Real.rpow_neg_one] at hN ⊢
    have hci : ∀ x, 0 ≤ (c x)⁻¹ := fun x => inv_nonneg.2 (hc x).le
    have hY0 : 0 ≤ ∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x ^ 2) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (pow_nonneg (hb x) _) hT.le)
        (mul_nonneg (hci x) (sq_nonneg _))
    have hS0 : 0 ≤ ∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x) * (Real.sqrt (K x) * ‖Θ x‖) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (hb x) _)
        hT.le) (mul_nonneg (hci x) (hK x))) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have h1 : (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x) * (Real.sqrt (K x) * ‖Θ x‖)) ^ 2 ≤
        (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x ^ 2)) *
          ∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x) * ‖Θ x‖ ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_)
        (fun x _ => ?_)
      · exact mul_nonneg (div_nonneg (pow_nonneg (hb x) _) hT.le)
          (mul_nonneg (hci x) (sq_nonneg _))
      · exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (hb x) _) hT.le)
          (mul_nonneg (hci x) (hK x))) (sq_nonneg _)
      · apply le_of_eq
        rw [mul_pow, mul_pow, mul_pow (Real.sqrt (K x)), hsK]
        ring
    have h2 : (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x) * ‖Θ x‖ ^ 2) ^ 2 ≤
        (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x ^ 2)) * Nn ^ 4 := by
      rw [hN, Finset.sum_div]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_)
        (fun x _ => ?_)
      · exact mul_nonneg (div_nonneg (pow_nonneg (hb x) _) hT.le)
          (mul_nonneg (hci x) (sq_nonneg _))
      · exact div_nonneg (mul_nonneg (hci x) (by positivity)) hT.le
      · apply le_of_eq
        ring
    have h3 : (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x) * (Real.sqrt (K x) * ‖Θ x‖)) ^ 4 ≤
        (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x ^ 2)) ^ 3 * Nn ^ 4 := by
      have h4 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x ^ 2)))
      rw [← pow_mul] at h4
      nlinarith
    refine (pow_le_pow_iff_left₀ hS0 (mul_nonneg (Real.rpow_nonneg hY0 _) hN0)
      (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hY0]
    norm_num
    exact h3

/-- Hölder for the same weights in square form:
`∑_x ω_x |W_x|² ≤ Ŷ^{1−1/q} (T^{−1/(2q)}‖bW‖_{2q,c})²`. -/
theorem col_holder2 {q : ℕ} (hq : q = 1 ∨ q = 2) {T : ℝ} (hT : 0 < T)
    {c b K : Site l → ℝ} (hc : ∀ x, 0 < c x) (hb : ∀ x, 0 ≤ b x) (hK : ∀ x, 0 ≤ K x)
    (W : Site l → ℂ) :
    ∑ x, b x ^ (2 * q) / T * (c x ^ (1 - (q : ℝ)) * K x ^ (q - 1)) * ‖W x‖ ^ 2 ≤
      (∑ x, b x ^ (2 * q) / T * (c x ^ (1 - (q : ℝ)) * K x ^ q)) ^ (1 - 1 / (q : ℝ)) *
        (T ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) c (fun x => (b x : ℂ) * W x)) ^ 2 := by
  have hq0 : 0 < q := by rcases hq with rfl | rfl <;> norm_num
  obtain ⟨hN0, hN⟩ := col_wn_pow hq0 hT c (fun x => (hc x).le) (fun x => (b x : ℂ) * W x)
  generalize T ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) c (fun x => (b x : ℂ) * W x) = Nn
    at hN0 hN ⊢
  have hbW : ∀ x, ‖(b x : ℂ) * W x‖ = b x * ‖W x‖ := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb x)]
  simp only [hbW] at hN
  rcases hq with rfl | rfl
  · simp only [Nat.cast_one, Nat.reduceSub, sub_self, Real.rpow_zero, pow_zero,
      pow_one, one_mul, mul_one] at hN ⊢
    norm_num
    rw [hN, Finset.sum_div]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => by ring)
  · simp only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceSub, pow_one] at hN ⊢
    norm_num at hN ⊢
    simp only [Real.rpow_neg_one] at hN ⊢
    have hci : ∀ x, 0 ≤ (c x)⁻¹ := fun x => inv_nonneg.2 (hc x).le
    have hY0 : 0 ≤ ∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x ^ 2) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (pow_nonneg (hb x) _) hT.le)
        (mul_nonneg (hci x) (sq_nonneg _))
    have hM0 : 0 ≤ ∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x) * ‖W x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (hb x) _)
        hT.le) (mul_nonneg (hci x) (hK x))) (sq_nonneg _)
    have h2 : (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x) * ‖W x‖ ^ 2) ^ 2 ≤
        (∑ x, b x ^ 4 / T * ((c x)⁻¹ * K x ^ 2)) * Nn ^ 4 := by
      rw [hN, Finset.sum_div]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_)
        (fun x _ => ?_)
      · exact mul_nonneg (div_nonneg (pow_nonneg (hb x) _) hT.le)
          (mul_nonneg (hci x) (sq_nonneg _))
      · exact div_nonneg (mul_nonneg (hci x) (by positivity)) hT.le
      · apply le_of_eq
        ring
    rw [← Real.sqrt_eq_rpow]
    refine (pow_le_pow_iff_left₀ hM0 (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hY0, ← pow_mul]
    exact h2

/-- `|z_x|² = c_x D_xa`. -/
private theorem col_K_eq (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (a x : Site l) : ‖colZ d a x‖ ^ 2 = d.mass x * d.D x a := by
  have h0 : 0 < d.m * d.mass a := mul_pos hm (hc a)
  rw [colZ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt h0.le, RespData.D]
  have := hc x
  field_simp

/-- `∑_j |(C[Z(j)]z)_x|² = c_x (Pf)_x` with `f = D_{·a}`. -/
private theorem col_X_eq (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (a x : Site l) :
    ∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * colZ d a y) x‖ ^ 2 =
      d.mass x * ∑ y, d.P x y * d.D y a := by
  have h1 : ∀ j, (d.C *ᵥ fun y => d.Zdir j y * colZ d a y) x =
      d.C x j * (((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * colZ d a j) := fun j => by
    simp only [mulVec, dotProduct, RespData.Zdir, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 0 < d.m * d.mass j := mul_pos hm (hc j)
  rw [h1, norm_mul, norm_mul, mul_pow, mul_pow, col_K_eq d hm hc, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt hj.le]
  simp only [RespData.P, RespData.D]
  have := hc x
  have := hc a
  field_simp

/-- `∑_j|X_j − W_j|² ≤ X + 2√X√W + W` with `X = ∑_j|X_j|²`, `W = ∑_j|W_j|²`. -/
theorem col_S2_bound (X W : Site l → ℂ) :
    ∑ j, ‖X j - W j‖ ^ 2 ≤ (∑ j, ‖X j‖ ^ 2) +
      2 * (Real.sqrt (∑ j, ‖X j‖ ^ 2) * Real.sqrt (∑ j, ‖W j‖ ^ 2)) + ∑ j, ‖W j‖ ^ 2 := by
  have h1 : ∑ j, ‖X j - W j‖ ^ 2 ≤ ∑ j, (‖X j‖ ^ 2 + 2 * (‖X j‖ * ‖W j‖) + ‖W j‖ ^ 2) :=
    Finset.sum_le_sum fun j _ => by
      have := norm_sub_le (X j) (W j)
      have h0 := norm_nonneg (X j - W j)
      nlinarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖X j‖) (fun j => ‖W j‖)
  linarith

/-- `‖f‖_{p,c}` is monotone in `|f|`. -/
private theorem col_wNorm_mono {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {f g : Site l → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : wNorm p c f ≤ wNorm p c g := by
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hc x) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (h x) hp.le)
    (Real.rpow_nonneg (hc x) _)

/-- Summation of the pointwise drift bounds against weights `ω ≥ 0`, with `Ŷ = ∑ωK ≤ L`,
`Î = ∑ωX ≤ L`, `∑ω SW ≤ L E_W²`, `∑ω√K V ≤ L E_V`. -/
theorem col_assemble {ω K X SW S2 Vn : Site l → ℝ} {L EV EW Q1 Q2 η θ C s ℓ : ℝ}
    (hω : ∀ x, 0 ≤ ω x) (hK : ∀ x, 0 ≤ K x) (hX : ∀ x, 0 ≤ X x) (hSW : ∀ x, 0 ≤ SW x)
    (hS2 : ∀ x, S2 x ≤ X x + 2 * (Real.sqrt (X x) * Real.sqrt (SW x)) + SW x)
    (hL : 1 ≤ L) (hY : ∑ x, ω x * K x ≤ L) (hI : ∑ x, ω x * X x ≤ L)
    (hW : ∑ x, ω x * SW x ≤ L * EW ^ 2) (hV : ∑ x, ω x * (Real.sqrt (K x) * Vn x) ≤ L * EV)
    (hEV : 0 ≤ EV) (hEW : 0 ≤ EW) (hQ1 : 0 ≤ Q1) (hQ1' : Q1 ≤ 6) (hQ2 : 0 ≤ Q2) (hQ2' : Q2 ≤ 4)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hC : 0 < C) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hℓ : 1 ≤ ℓ)
    (hηs : Real.sqrt η ≤ (C + 1) * s) (hθs : θ ≤ C * ℓ * s) (hηs' : η ≤ C * s) :
    ∑ x, ω x * (-K x + Q1 * S2 x + Q2 * Real.sqrt (K x) * Vn x +
        13 * Real.sqrt η * (K x + S2 x) + (10 * θ + 30 * η) * K x) ≤
      -(∑ x, ω x * K x) + Q1 * (∑ x, ω x * X x) +
        100 * (C + 1) * L ^ 2 * ((EV + EW) + (EV + EW) ^ 2 + ℓ * s) := by
  set Y := ∑ x, ω x * K x with hYd
  set I := ∑ x, ω x * X x with hId
  have e : ∑ x, ω x * (-K x + Q1 * S2 x + Q2 * Real.sqrt (K x) * Vn x +
      13 * Real.sqrt η * (K x + S2 x) + (10 * θ + 30 * η) * K x) =
      (-1 + 13 * Real.sqrt η + (10 * θ + 30 * η)) * Y +
        (Q1 + 13 * Real.sqrt η) * (∑ x, ω x * S2 x) +
        Q2 * ∑ x, ω x * (Real.sqrt (K x) * Vn x) := by
    rw [hYd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => mul_nonneg (hω x) (hK x)
  have hcr : ∑ x, ω x * (Real.sqrt (X x) * Real.sqrt (SW x)) ≤ L * EW := by
    have h1 : (∑ x, ω x * (Real.sqrt (X x) * Real.sqrt (SW x))) ^ 2 ≤
        (∑ x, ω x * X x) * ∑ x, ω x * SW x := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hω x) (hX x))
        (fun x _ => mul_nonneg (hω x) (hSW x)) (fun x _ => le_of_eq ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt (hX x), Real.sq_sqrt (hSW x)]
      ring
    have hI0 : 0 ≤ I := Finset.sum_nonneg fun x _ => mul_nonneg (hω x) (hX x)
    have h2 : I * ∑ x, ω x * SW x ≤ L * (L * EW ^ 2) :=
      mul_le_mul hI hW (Finset.sum_nonneg fun x _ => mul_nonneg (hω x) (hSW x)) (by linarith)
    have h3 : (∑ x, ω x * (Real.sqrt (X x) * Real.sqrt (SW x))) ^ 2 ≤ (L * EW) ^ 2 := by
      linarith
    exact (abs_le_of_sq_le_sq h3 (by positivity)).trans' (le_abs_self _)
  have hS2s : ∑ x, ω x * S2 x ≤ I + 2 * (L * EW) + L * EW ^ 2 := by
    have h1 : ∑ x, ω x * S2 x ≤
        ∑ x, ω x * (X x + 2 * (Real.sqrt (X x) * Real.sqrt (SW x)) + SW x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hS2 x) (hω x)
    have e2 : ∑ x, ω x * (X x + 2 * (Real.sqrt (X x) * Real.sqrt (SW x)) + SW x) =
        I + 2 * (∑ x, ω x * (Real.sqrt (X x) * Real.sqrt (SW x))) + ∑ x, ω x * SW x := by
      rw [hId, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  set E := EV + EW with hE
  have hE0 : 0 ≤ E := by positivity
  have hEW1 : EW ≤ E := by linarith
  have hEW2 : EW ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hEW hEW1 2
  have hEV1 : EV ≤ E := by linarith
  have hsq0 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have ha1 : 13 * Real.sqrt η ≤ 13 * (C + 1) := by
    have := mul_le_mul_of_nonneg_left hs1 (by linarith : 0 ≤ C + 1)
    linarith
  have hb : 10 * θ + 30 * η ≤ 40 * C * ℓ * s := by
    have := mul_le_mul_of_nonneg_left hℓ (by positivity : 0 ≤ C * s)
    linarith
  have hL2 : L ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ L)
    linarith
  have hℓs : 0 ≤ ℓ * s := by positivity
  -- the pieces
  have p1 : (-1 + 13 * Real.sqrt η + (10 * θ + 30 * η)) * Y ≤
      -Y + (13 * Real.sqrt η + (10 * θ + 30 * η)) * L := by
    have := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 13 * Real.sqrt η + (10 * θ + 30 * η))
    linarith
  have p2 : (Q1 + 13 * Real.sqrt η) * ∑ x, ω x * S2 x ≤
      Q1 * I + Q1 * (2 * (L * EW) + L * EW ^ 2) +
        13 * Real.sqrt η * (L + 2 * (L * EW) + L * EW ^ 2) := by
    have := mul_le_mul_of_nonneg_left hS2s (by positivity : 0 ≤ Q1 + 13 * Real.sqrt η)
    have h' := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 13 * Real.sqrt η)
    linarith
  have p3 : Q2 * ∑ x, ω x * (Real.sqrt (K x) * Vn x) ≤ 4 * (L * E) := by
    have h1 := mul_le_mul_of_nonneg_left hV hQ2
    have h2 : Q2 * (L * EV) ≤ 4 * (L * E) :=
      mul_le_mul hQ2' (mul_le_mul_of_nonneg_left hEV1 (by linarith)) (by positivity)
        (by norm_num)
    linarith
  have p4 : Q1 * (2 * (L * EW) + L * EW ^ 2) ≤ 6 * (2 * (L * E) + L * E ^ 2) := by
    have h1 : 2 * (L * EW) + L * EW ^ 2 ≤ 2 * (L * E) + L * E ^ 2 := by
      have := mul_le_mul_of_nonneg_left hEW1 (by linarith : 0 ≤ L)
      have := mul_le_mul_of_nonneg_left hEW2 (by linarith : 0 ≤ L)
      linarith
    exact mul_le_mul hQ1' h1 (by positivity) (by norm_num)
  have p5 : 13 * Real.sqrt η * (L + 2 * (L * EW) + L * EW ^ 2) ≤
      13 * (C + 1) * s * L + 13 * (C + 1) * (2 * (L * E) + L * E ^ 2) := by
    have h1 : 2 * (L * EW) + L * EW ^ 2 ≤ 2 * (L * E) + L * E ^ 2 := by
      have := mul_le_mul_of_nonneg_left hEW1 (by linarith : 0 ≤ L)
      have := mul_le_mul_of_nonneg_left hEW2 (by linarith : 0 ≤ L)
      linarith
    have h2 : 13 * Real.sqrt η * L ≤ 13 * ((C + 1) * s) * L := by
      have := mul_le_mul_of_nonneg_right hηs (by linarith : 0 ≤ L)
      linarith
    have h3 : 13 * Real.sqrt η * (2 * (L * EW) + L * EW ^ 2) ≤
        13 * (C + 1) * (2 * (L * E) + L * E ^ 2) :=
      mul_le_mul ha1 h1 (by positivity) (by positivity)
    linarith
  have p6 : (13 * Real.sqrt η + (10 * θ + 30 * η)) * L ≤ 13 * (C + 1) * s * L +
      40 * C * ℓ * s * L := by
    have h2 : 13 * Real.sqrt η * L ≤ 13 * ((C + 1) * s) * L := by
      have := mul_le_mul_of_nonneg_right hηs (by linarith : 0 ≤ L)
      linarith
    have := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ L)
    linarith
  have hs' : s ≤ ℓ * s := by
    have := mul_le_mul_of_nonneg_right hℓ hs
    linarith
  have final : 13 * (C + 1) * s * L + 40 * C * ℓ * s * L + 13 * (C + 1) * s * L +
      6 * (2 * (L * E) + L * E ^ 2) + 13 * (C + 1) * (2 * (L * E) + L * E ^ 2) +
      4 * (L * E) ≤ 100 * (C + 1) * L ^ 2 * (E + E ^ 2 + ℓ * s) := by
    have hLE : L * E ≤ L ^ 2 * E := mul_le_mul_of_nonneg_right hL2 hE0
    have hLE2 : L * E ^ 2 ≤ L ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_right hL2 (sq_nonneg _)
    have hLs : L * (ℓ * s) ≤ L ^ 2 * (ℓ * s) := mul_le_mul_of_nonneg_right hL2 hℓs
    have hsL : s * L ≤ ℓ * s * L := mul_le_mul_of_nonneg_right hs' (by linarith)
    have hC1 : 0 ≤ C + 1 := by linarith
    have q1 : (C + 1) * (L * E) ≤ (C + 1) * (L ^ 2 * E) := mul_le_mul_of_nonneg_left hLE hC1
    have q2 : (C + 1) * (L * E ^ 2) ≤ (C + 1) * (L ^ 2 * E ^ 2) :=
      mul_le_mul_of_nonneg_left hLE2 hC1
    have q3 : (C + 1) * (L * (ℓ * s)) ≤ (C + 1) * (L ^ 2 * (ℓ * s)) :=
      mul_le_mul_of_nonneg_left hLs hC1
    have q4 : (C + 1) * (s * L) ≤ (C + 1) * (ℓ * s * L) := mul_le_mul_of_nonneg_left hsL hC1
    have q5 : 0 ≤ C * (L ^ 2 * E) := by positivity
    have q6 : 0 ≤ C * (L ^ 2 * E ^ 2) := by positivity
    have q7 : 0 ≤ L ^ 2 * E := by positivity
    have q8 : 0 ≤ L ^ 2 * E ^ 2 := by positivity
    have q10 : 0 ≤ L * (ℓ * s) := by positivity
    have q11 : 0 ≤ C * (L ^ 2 * (ℓ * s)) := by positivity
    have q12 : 0 ≤ L ^ 2 * (ℓ * s) := by positivity
    linarith
  linarith

/-- `|n|_{ℓ²} ≤ B` once `∑_j θ_j n_j ≤ B` for every real unit vector `θ`. -/
theorem col_norm_sup {n : Site l → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ∑ j, θ j * n j ≤ B) :
    Real.sqrt (∑ j, n j ^ 2) ≤ B := by
  have hS0 : 0 ≤ ∑ j, n j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, Real.sqrt_zero]
    exact hB
  · have hr : 0 < Real.sqrt (∑ j, n j ^ 2) := Real.sqrt_pos.2 hS
    have hsq := Real.sq_sqrt hS0
    have h1 : ∑ j, (n j / Real.sqrt (∑ j, n j ^ 2)) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div, hsq]
      exact div_self hS.ne'
    have h2 := h _ h1
    have e : ∑ j, n j / Real.sqrt (∑ j, n j ^ 2) * n j = Real.sqrt (∑ j, n j ^ 2) := by
      have e1 : ∑ j, n j / Real.sqrt (∑ j, n j ^ 2) * n j =
          (∑ j, n j ^ 2) / Real.sqrt (∑ j, n j ^ 2) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, div_eq_iff hr.ne', ← sq, hsq]
    linarith

/-- `Ŷ = Y/T` and `Î = 𝓘/T` as sums against `ω_x = b_x^{2q}T⁻¹c_x^{1−q}K_x^{q−1}`,
`K_x = |z_x|²`, and both lie in `[0, 1 + |K_T|]` when `Y + 𝓘 ≤ K_T T`. -/
theorem col_YI (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) {q : ℕ}
    (hq : q = 1 ∨ q = 2) {bb : Site l → ℝ} (hb : ∀ x, 0 ≤ bb x) {TT KT : ℝ} (hT : 0 < TT)
    (a : Site l) (hYI : colY d q bb a + colI d q bb a ≤ KT * TT) :
    colY d q bb a / TT = ∑ x, bb x ^ (2 * q) / TT *
        (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d a x‖ ^ 2) ^ q) ∧
      colI d q bb a / TT = ∑ x, bb x ^ (2 * q) / TT *
        (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d a x‖ ^ 2) ^ (q - 1)) *
          ∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * colZ d a y) x‖ ^ 2 ∧
      0 ≤ colY d q bb a / TT ∧ colY d q bb a / TT ≤ 1 + |KT| ∧
      0 ≤ colI d q bb a / TT ∧ colI d q bb a / TT ≤ 1 + |KT| := by
  have e1 : colY d q bb a / TT = ∑ x, bb x ^ (2 * q) / TT *
      (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d a x‖ ^ 2) ^ q) := by
    rw [colY, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pow_mul]
    ring
  have e2 : colI d q bb a / TT = ∑ x, bb x ^ (2 * q) / TT *
      (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d a x‖ ^ 2) ^ (q - 1)) *
        ∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * colZ d a y) x‖ ^ 2 := by
    rw [colI, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [col_X_eq d hm hc, col_K_eq d hm hc]
    have hcx := hc x
    rcases hq with rfl | rfl
    · simp only [Nat.cast_one, sub_self, Real.rpow_zero]
      ring
    · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      field_simp
  have hY0 : 0 ≤ colY d q bb a / TT := by
    rw [e1]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (pow_nonneg (hb x) _) hT.le)
      (mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (sq_nonneg _) _))
  have hI0 : 0 ≤ colI d q bb a / TT := by
    rw [e2]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (hb x) _)
      hT.le) (mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (sq_nonneg _) _)))
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hsum : colY d q bb a / TT + colI d q bb a / TT ≤ KT := by
    rw [← add_div, div_le_iff₀ hT]
    exact hYI
  have hK : KT ≤ |KT| := le_abs_self KT
  exact ⟨e1, e2, hY0, by linarith, hI0, by linarith⟩

/-- The constants of the two branch estimates: with `ε = J₀/N ≤ 1`, `s = √ε`, `ℓ = 1 + log M`,
`η = Cε`, `θ = Cℓs`, the bounds of `warm_inverse` give `∑_j (Im u(j)_x)² ≤ η`,
`|Im v_x| ≤ θ`, `√η ≤ (C + 1)s`, `η ≤ Cs`. -/
theorem col_prep (d : RespData l) {C N M : ℝ} (hC : 0 < C) (hN : 0 < N) (hM : 1 < M)
    (x₀ : Site l) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ C * (d.J 0 / N))
    (hv : ∀ x, ‖d.v x‖ ≤ C * (1 + Real.log M) * Real.sqrt (d.J 0 / N)) (hJ : d.J 0 ≤ N) :
    0 ≤ Real.sqrt (d.J 0 / N) ∧ Real.sqrt (d.J 0 / N) ≤ 1 ∧ 1 ≤ 1 + Real.log M ∧
      (∀ x, ∑ j, (d.u j x).im ^ 2 ≤ C * (d.J 0 / N)) ∧
      (∀ x, |(d.v x).im| ≤ C * (1 + Real.log M) * Real.sqrt (d.J 0 / N)) ∧
      Real.sqrt (C * (d.J 0 / N)) ≤ (C + 1) * Real.sqrt (d.J 0 / N) ∧
      C * (d.J 0 / N) ≤ C * Real.sqrt (d.J 0 / N) := by
  have hε0 : 0 ≤ d.J 0 / N := by
    have h1 : 0 ≤ ∑ j, ‖d.u j x₀‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2 := (h1.trans (hu x₀))
    by_contra hneg
    have := mul_neg_of_pos_of_neg hC (not_le.1 hneg)
    linarith
  have hε1 : d.J 0 / N ≤ 1 := (div_le_one hN).2 hJ
  set ε := d.J 0 / N with hε
  have hs1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
  have hs0 := Real.sqrt_nonneg ε
  refine ⟨hs0, hs1, by linarith [Real.log_pos hM], fun x => ?_, fun x => ?_, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hu x)
    have h := Complex.abs_im_le_norm (d.u j x)
    have h0 := abs_nonneg (d.u j x).im
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 h 2
  · exact (Complex.abs_im_le_norm _).trans (hv x)
  · rw [Real.sqrt_mul hC.le]
    refine mul_le_mul_of_nonneg_right ?_ hs0
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  · refine mul_le_mul_of_nonneg_left ?_ hC.le
    nlinarith

/-- The directions `θ ↦ ‖b C[θ·ξ]z‖_{2q,c}` over real unit vectors are bounded. -/
theorem col_bdd (d : RespData l) (hc : ∀ x, 0 < d.mass x) {q : ℕ} (hq0 : 0 < q)
    (bb : Site l → ℝ) (a : Site l) :
    BddAbove (Set.range fun θ : {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1} =>
      wNorm (2 * q) d.mass (fun x => (bb x : ℂ) *
        (d.C *ᵥ fun y => (∑ j, (θ.val j : ℂ) * d.ξ j y) * colZ d a y) x)) := by
  refine ⟨wNorm (2 * q) d.mass (fun x => (bb x : ℂ) *
    ((∑ y, ‖d.C x y‖ * ((∑ j, ‖d.ξ j y‖) * ‖colZ d a y‖) : ℝ) : ℂ)), ?_⟩
  rintro _ ⟨θ, rfl⟩
  have hq' : (0 : ℝ) < 2 * q := by positivity
  refine col_wNorm_mono hq' (fun x => (hc x).le) fun x => ?_
  have hθ1 : ∀ j, |θ.val j| ≤ 1 := fun j => by
    rw [← sq_le_one_iff_abs_le_one]
    have h := Finset.single_le_sum (f := fun j => θ.val j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)
    have h2 := θ.property
    linarith
  have hS0 : 0 ≤ ∑ y, ‖d.C x y‖ * ((∑ j, ‖d.ξ j y‖) * ‖colZ d a y‖) := by positivity
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hS0]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 j)

/-- `∑_j θ_j Re(w̄ (C[ξ(j)]z)_x) = Re(w̄ (C[θ·ξ]z)_x)` for real `θ`. -/
theorem col_theta_R (d : RespData l) (θ : Site l → ℝ) (w : ℂ) (z : Site l → ℂ)
    (x : Site l) :
    ∑ j, θ j * ((starRingEnd ℂ) w * (d.C *ᵥ fun y => d.ξ j y * z y) x).re =
      ((starRingEnd ℂ) w * (d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * z y) x).re := by
  have e : (d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * z y) x =
      ∑ j, (θ j : ℂ) * (d.C *ᵥ fun y => d.ξ j y * z y) x := by
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, Complex.re_ofReal_mul]

/-- Exchange of the sums in `∑_j θ_j n_j` for `n_j = ∑_x w_x P_x(−2qR_jx + K_xκ_jx)`. -/
theorem col_noise_lin (θ w P K : Site l → ℝ) (R κ : Site l → Site l → ℝ) (q : ℝ) :
    ∑ j, θ j * ∑ x, w x * (P x * (-2 * q * R j x + K x * κ j x)) =
      ∑ x, w x * P x * (-2 * q * (∑ j, θ j * R j x) + K x * ∑ j, θ j * κ j x) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end Holder

/-! ### The resolvent along a branch -/

section Branch

variable {N E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}

/-- The resolvent of the branch data through the pencil. -/
private theorem col_bG (p : (Site l → ℝ) × ℝ) :
    (branchData N E γ ν p).G = ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x))⁻¹ := by
  change (fieldPencil (respHam p.1) E (remVar γ p.2) (ν p))⁻¹ = _
  rw [col_pencil]

/-- On a branch the pencil is invertible. -/
private theorem col_bdet (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    IsUnit ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x)).det := by
  have := (hbr.2.2 p hp).1
  rwa [col_pencil] at this

/-- On a branch the field is the diagonal of the resolvent. -/
private theorem col_bdiag (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ν p x = (branchData N E γ ν p).G x x :=
  (hbr.2.2 p hp).2.1 x

/-- The branch is `C²` at its states. -/
private theorem col_bsmooth' (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    ContDiffAt ℝ 2 ν p :=
  (hbr.2.1.contDiffAt (hbr.1.mem_nhds hp)).of_le (by norm_num)

/-- The entries of the branch are `C²` at its states. -/
private theorem col_bsmooth (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  contDiffAt_pi.1 (col_bsmooth' hbr hp) x

/-- Near `t = 0` the line `(Z + t v, s)` stays in `U`. -/
private theorem col_bline (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (v : Site l → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ U := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually (hbr.1.mem_nhds hp)

/-- Along the direction `Z_j`, the jet of the resolvent from the jet of the branch. -/
private theorem col_jet_G (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x) (n₂ x))
    (a b : Site l) :
    Jet2 (fun t : ℝ => (branchData N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a b)
      (-∑ x, (branchData N E γ ν p).G a x *
        (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (branchData N E γ ν p).G x b)
      (2 * (∑ x, ∑ y, (branchData N E γ ν p).G a x *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData N E γ ν p).G x y *
          (((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData N E γ ν p).G y b) +
        ∑ x, (branchData N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData N E γ ν p).G x b) := by
  set β := remVar γ p.2 with hβdef
  set e : Site l → ℝ := Pi.single j 1 with he
  set c : ℝ → (Site l → ℝ) × ℝ := fun t => (p.1 + t • e, p.2) with hc
  set G := (branchData N E γ ν p).G with hGdef
  set W : Site l → ℂ := fun x => ((e x : ℝ) : ℂ) - (β : ℂ) * n₁ x with hW
  choose g' hev h0 h2 using hn
  have hc0 : c 0 = p := by simp [c]
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := col_bline hbr hp e
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, HasDerivAt (fun t => ν (c t) x) (g' x t) t :=
    eventually_all.2 hev
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x => (((c t).1 x : ℝ) : ℂ) - (β : ℂ) * ν (c t) x
    with hw
  have hGw : ∀ t, (branchData N E γ ν (c t)).G = (A + diagonal (w t))⁻¹ := fun t => col_bG (c t)
  set Wt : ℝ → Site l → ℂ := fun t x => ((e x : ℝ) : ℂ) - (β : ℂ) * g' x t with hWt
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, HasDerivAt
      (fun t => (branchData N E γ ν (c t)).G a b)
      (-∑ x, (branchData N E γ ν (c t)).G a x * Wt t x * (branchData N E γ ν (c t)).G x b) t := by
    filter_upwards [hmem, hall] with t hm hd
    intro a b
    have hwd : ∀ x, HasDerivAt (fun t => w t x) (Wt t x) t := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
        simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
      have h1' : HasDerivAt (fun t : ℝ => (((c t).1 x : ℝ) : ℂ)) ((e x : ℝ) : ℂ) t := by
        simpa [c] using h1.ofReal_comp
      exact h1'.sub ((hd x).const_mul (β : ℂ))
    have hdet : IsUnit (A + diagonal (w t)).det := col_bdet hbr hm
    have := col_inv_hasDerivAt A hwd hdet a b
    rw [col_mdm_apply] at this
    simp only [hGw]
    exact this
  have hG0 : ∀ a b, HasDerivAt (fun t => (branchData N E γ ν (c t)).G a b)
      (-∑ x, G a x * W x * G x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [hc0] at this
    convert this using 3 with x
    simp [hWt, hW, h0, hGdef]
  have hW0 : ∀ x, HasDerivAt (fun t => Wt t x) (-((β : ℂ) * n₂ x)) 0 := fun x => by
    have := ((h2 x).const_mul (β : ℂ)).const_sub ((e x : ℝ) : ℂ)
    simpa [hWt] using this
  refine ⟨fun t => -∑ x, (branchData N E γ ν (c t)).G a x * Wt t x *
      (branchData N E γ ν (c t)).G x b, hGd.mono fun t ht => ht a b, ?_, ?_⟩
  · simp [hc0, hWt, h0, G]
  · have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      ((hG0 a x).mul (hW0 x)).mul (hG0 x b)).neg
    convert hs using 1
    have hWt0 : Wt 0 = W := funext fun i => by simp [hWt, hW, h0]
    simp only [hc0, Pi.mul_apply, hWt0, ← hGdef]
    exact (col_second G W (fun x => (β : ℂ) * n₂ x) a b).symm

/-- Along `Z_j`, the first two derivatives of the branch solve the differentiated root
equation. -/
private theorem col_Z_eqs (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (j : Site l) {n₁ n₂ : Site l → ℂ}
    (hn : ∀ x, Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x) (n₁ x) (n₂ x)) :
    (∀ a, n₁ a = -∑ x, (branchData N E γ ν p).G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
        (branchData N E γ ν p).G x a) ∧
    (∀ a, n₂ a = 2 * (∑ x, ∑ y, (branchData N E γ ν p).G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ x) *
          (branchData N E γ ν p).G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * n₁ y) *
          (branchData N E γ ν p).G y a) +
        ∑ x, (branchData N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * n₂ x) *
          (branchData N E γ ν p).G x a) := by
  have h : ∀ a, _ := fun a => by
    have hG := col_jet_G (N := N) hbr hp j hn a a
    have he : (fun t : ℝ => (branchData N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)).G a a)
        =ᶠ[𝓝 0] fun t => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
      (col_bline hbr hp _).mono fun t ht => (col_bdiag hbr ht a).symm
    exact col_jet_unique (col_jet_congr hG he) (hn a)
  exact ⟨fun a => (h a).1.symm, fun a => (h a).2.symm⟩

/-- Along `s`, the derivative of the resolvent, and the differentiated root equation. -/
private theorem col_s_eqs (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    {ns : Site l → ℂ} (hns : ∀ x, HasDerivAt (fun s => ν (p.1, s) x) (ns x) p.2) :
    (∀ a b, HasDerivAt (fun s => (branchData N E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData N E γ ν p).G x b) p.2) ∧
    (∀ a, ns a = -∑ x, (branchData N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData N E γ ν p).G x a) := by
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
  have hdet : IsUnit (A + diagonal (w p.2)).det := col_bdet hbr hp
  have hG : ∀ a b, HasDerivAt (fun s => (branchData N E γ ν (p.1, s)).G a b)
      (-∑ x, (branchData N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * ns x) * (branchData N E γ ν p).G x b) p.2 := fun a b => by
    have := col_inv_hasDerivAt A hwd hdet a b
    rw [col_mdm_apply] at this
    have hfun : (fun s => (branchData N E γ ν (p.1, s)).G a b) =
        fun s => (A + diagonal (w s))⁻¹ a b :=
      funext fun s => by rw [col_bG]
    rw [hfun]
    convert this using 4
    all_goals rw [col_bG]
  refine ⟨hG, fun a => ?_⟩
  have hmem : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U := by
    have hcc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
    exact hcc.tendsto.eventually (hbr.1.mem_nhds hp)
  have he : (fun s => (branchData N E γ ν (p.1, s)).G a a) =ᶠ[𝓝 p.2]
      fun s => ν (p.1, s) a :=
    hmem.mono fun s hs => (col_bdiag hbr hs a).symm
  exact ((hG a a).congr_of_eventuallyEq he.symm).unique (hns a) |>.symm

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are `C²` at a state of the branch. -/
private theorem col_G_smooth (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) : ContDiffAt ℝ 2 (fun p' => (branchData N E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν : ContDiffAt ℝ 2 ν p := col_bsmooth' hbr hp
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
  have hU : IsUnit (A + D (w p)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (col_bdet hbr hp)
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData N E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, col_bG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The frozen data of a state of the branch: `𝔪, β > 0`, `y > 0`, `G` symmetric, `I − 𝒬`
invertible, `G_aa = ν_a`. -/
private theorem col_data (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det) :
    0 < (branchData N E γ ν p).m ∧ 0 < (branchData N E γ ν p).β ∧
      (∀ a, 0 < (branchData N E γ ν p).y a) ∧
      (∀ a b, (branchData N E γ ν p).G b a = (branchData N E γ ν p).G a b) ∧
      IsUnit (1 - (branchData N E γ ν p).Qd).det ∧
      (∀ a, (branchData N E γ ν p).G a a = (branchData N E γ ν p).ν a) := by
  have hroot := hbr.2.2 p hp
  exact ⟨hN, mul_pos hγ (Real.exp_pos _), hroot.2.2,
    fun a b => root_resolvent_symm (col_herm p.1) (col_real p.1) hroot.1 a b, hdet,
    fun a => (hroot.2.1 a).symm⟩

/-- The jets of the branch along `Z_j`. -/
private theorem col_jet_nu (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (j x : Site l) :
    Jet2 (fun t : ℝ => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x)
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1))
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) :=
  col_jet_line (col_slice (col_bsmooth hbr hp x)) _

/-- The derivative of the branch in `s`. -/
private theorem col_hasDeriv_s (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) :
    HasDerivAt (fun s => ν (p.1, s) x) (deriv (fun s => ν (p.1, s) x) p.2) p.2 := by
  have h := (col_bsmooth hbr hp x).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by norm_num)).hasDerivAt

/-- The noise coefficients and the generator of an entry of the resolvent on a branch. -/
private theorem col_G_vals (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => (branchData N E γ ν p').G a b) p i =
      (Real.sqrt (remVar γ p.2) : ℂ) *
      -∑ x, (branchData N E γ ν p).G a x * ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
        (branchData N E γ ν p).G x b) ∧
    gen γ (fun p' => (branchData N E γ ν p').G a b) p =
      -(∑ x, (branchData N E γ ν p).G a x * ((remVar γ p.2 : ℂ) * ν p x -
        (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2) *
        (branchData N E γ ν p).G x b) +
      ((remVar γ p.2 / 2 : ℝ) : ℂ) * ∑ i, (2 * (∑ x, ∑ y, (branchData N E γ ν p).G a x *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)) *
          (branchData N E γ ν p).G x y *
          ((((Pi.single i (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single i 1)) *
          (branchData N E γ ν p).G y b) +
        ∑ x, (branchData N E γ ν p).G a x * ((remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single i 1)) *
          (branchData N E γ ν p).G x b) := by
  have h := fun i => col_jet_vals (col_G_smooth (N := N) hbr hp a b) i
    (col_jet_G hbr hp i (col_jet_nu hbr hp i) a b)
  refine ⟨fun i => by simp only [noiseCoef, (h i).1], ?_⟩
  simp only [gen, ((col_s_eqs (N := N) hbr hp (col_hasDeriv_s hbr hp)).1 a b).deriv,
    fun i => (h i).2]

/-- (5.12) in generator form: `n_j ν_a/y_a = u(j)_a`, `𝓛ν_a/y_a = (𝒮g)_a`. -/
private theorem col_nu_response (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (j a : Site l) :
    noiseCoef γ (fun p' => ν p' a) p j =
        ((branchData N E γ ν p).y a : ℂ) * (branchData N E γ ν p).u j a ∧
      gen γ (fun p' => ν p' a) p =
        ((branchData N E γ ν p).y a : ℂ) * (branchData N E γ ν p).v a := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := col_data hγ hN hbr hp hdet
  have hZ := fun j => col_Z_eqs (N := N) hbr hp j (col_jet_nu hbr hp j)
  have hS := col_s_eqs (N := N) hbr hp (col_hasDeriv_s hbr hp)
  exact ⟨col_alg_u _ hm hβ hy hsym hdet j (hZ j).1 a,
    col_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a⟩

/-- The imaginary part of the branch along `Z_j`. -/
private theorem col_jet_y (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (j a : Site l) :
    Jet2 (fun t : ℝ => (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a).im)
      (fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single j 1)).im
      (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1 (fun _ => Pi.single j 1)).im :=
  col_jet_im (col_jet_nu hbr hp j a)

/-- The value at `0` of `y_a` along `Z_j`. -/
private theorem col_y0 {p : (Site l → ℝ) × ℝ} (j a : Site l) :
    (ν (p.1 + (0 : ℝ) • Pi.single j (1 : ℝ), p.2) a).im = (branchData N E γ ν p).y a := by
  rw [col_line0]
  rfl

/-- The derivative of `y_a` in `s`. -/
private theorem col_hasDeriv_y (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) :
    HasDerivAt (fun s => (ν (p.1, s) a).im)
      (deriv (fun s => ν (p.1, s) a) p.2).im p.2 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 (col_hasDeriv_s hbr hp a)

/-- `y_a` is `C²` at a state of the branch. -/
private theorem col_y_smooth (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ U) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (ν p' a).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (col_bsmooth hbr hp a)

/-- (5.13), first line: noise and drift of `C_ab`. -/
private theorem col_C_response (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (j a b : Site l) :
    noiseCoef γ (fun p' => (branchData N E γ ν p').C a b) p j =
        (branchData N E γ ν p).Nxi j a b + ((((branchData N E γ ν p).u j a).im +
          ((branchData N E γ ν p).u j b).im) / 2 : ℝ) * (branchData N E γ ν p).C a b ∧
      gen γ (fun p' => (branchData N E γ ν p').C a b) p =
        -(branchData N E γ ν p).C a b +
          ((branchData N E γ ν p).C * (branchData N E γ ν p).Vc * (branchData N E γ ν p).C) a b +
          ((((branchData N E γ ν p).v a).im + ((branchData N E γ ν p).v b).im) / 2 -
            (∑ i, (((branchData N E γ ν p).u i a).im -
              ((branchData N E γ ν p).u i b).im) ^ 2) / 8 : ℝ) *
            (branchData N E γ ν p).C a b +
          (∑ i, ((((branchData N E γ ν p).u i a).im + ((branchData N E γ ν p).u i b).im : ℝ) : ℂ) *
            (branchData N E γ ν p).Nxi i a b) / 2 := by
  obtain ⟨hm, hβ, hy, hsym, hdet, hGν⟩ := col_data hγ hN hbr hp hdet
  set d := branchData N E γ ν p with hd
  have hZ := fun j => col_Z_eqs (N := N) hbr hp j (col_jet_nu hbr hp j)
  have hS := col_s_eqs (N := N) hbr hp (col_hasDeriv_s hbr hp)
  have hβd : d.β = remVar γ p.2 := rfl
  have hu : ∀ i x, Real.sqrt d.β *
      (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single i 1)).im =
      d.y x * (d.u i x).im := fun i x => by
    have := congrArg Complex.im (col_alg_u _ hm hβ hy hsym hdet i (hZ i).1 x)
    simpa [Complex.mul_im] using this
  have hv : ∀ x, (deriv (fun s => ν (p.1, s) x) p.2).im + d.β / 2 *
      ∑ i, (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
        (fun _ => Pi.single i 1)).im = d.y x * (d.v x).im := fun x => by
    have := congrArg Complex.im
      (col_alg_v _ hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 x)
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
      ((col_sqrt_smooth (hy x)).comp p (col_y_smooth hbr hp x))
  have hNS : ∀ i x, noiseCoef γ (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p i =
      ((Real.sqrt (d.y x) * ((d.u i x).im / 2) : ℝ) : ℂ) := fun i x => by
    have h := col_jet_vals (hSs x) i
      (col_jet_ofReal (col_jet_sqrt (col_jet_y hbr hp i x)
        (by rw [col_y0 (N := N) (E := E) (γ := γ)]; exact hy x)))
    simp only [col_y0 (N := N) (E := E) (γ := γ), ← hd] at h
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
    have h := fun i => col_jet_vals (hSs x) i
      (col_jet_ofReal (col_jet_sqrt (col_jet_y hbr hp i x)
        (by rw [col_y0 (N := N) (E := E) (γ := γ)]; exact hy x)))
    simp only [col_y0 (N := N) (E := E) (γ := γ), ← hd] at h
    have hD := (col_hasDeriv_sqrt (col_hasDeriv_y hbr hp x) (hy x)).ofReal_comp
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
  have hGd : (branchData N E γ ν p).G = d.G := rfl
  have hya : ∀ x, (ν p x).im = d.y x := fun x => rfl
  have hNG := (col_G_vals (N := N) hbr hp a b).1
  have hLG := (col_G_vals (N := N) hbr hp a b).2
  have hN := fun i => col_alg_N d hm hβ hy hsym hdet i (hZ i).1 a b
  have hV := col_alg_V d hm hβ hy hsym hdet hGν (fun j => (hZ j).1) (fun j => (hZ j).2) hS.2 a b
  -- the product rule
  have hGs := col_G_smooth (N := N) hbr hp a b
  have P1 := col_prod_rule hγ hBs (hSs a)
  have P2 := col_prod_rule hγ (hBs.mul (hSs a)) hGs
  have P3 := col_prod_rule hγ ((hBs.mul (hSs a)).mul hGs) (hSs b)
  have hCfun : (fun p' => (branchData N E γ ν p').C a b) = fun p' =>
      ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
        (branchData N E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := rfl
  rw [hCfun]
  refine ⟨?_, ?_⟩
  · rw [P3.1 j, P2.1 j, P1.1 j, hNB, hNS, hNS, hNG]
    simp only [hya, hGd, ← hβd]
    rw [← hN j, col_C_apply]
    push_cast
    ring
  · rw [P3.2, P2.2, P1.2, hLB, hLS, hLS, hLG]
    simp only [P2.1, P1.1, hNB, hNS, hNG, hya, hGd, ← hβd]
    rw [← hV]
    simp only [← hN, col_C_apply]
    push_cast
    exact col_C_alg _ _ _ _ _ _ _ _ (fun x => ((d.u x a).im : ℂ)) (fun x => ((d.u x b).im : ℂ)) _

/-! ### Real responses on a branch -/

/-- `β = γe^{−s}`: no noise, drift `−β`. -/
theorem col_rgen_beta {p : (Site l → ℝ) × ℝ} :
    RGen γ p (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2) (fun _ => 0) (-remVar γ p.2) := by
  have hc : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2) p :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).contDiffAt
  have h := col_rgen_of (γ := γ) hc
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  refine ⟨hc, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    simp
  · rw [h.2.2]
    simp only [hr.deriv, iteratedFDeriv_const_of_ne two_ne_zero]
    simp

/-- `y_x = Im ν_x`: `n_j y_x = y_x Im u(j)_x`, `𝓛y_x = y_x Im v_x`. -/
private theorem col_rgen_y (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (x : Site l) :
    RGen γ p (fun p' => (ν p' x).im)
      (fun j => (branchData N E γ ν p).y x * ((branchData N E γ ν p).u j x).im)
      ((branchData N E γ ν p).y x * ((branchData N E γ ν p).v x).im) := by
  have hc := col_cgen_clm (γ := γ) (Complex.ofRealCLM.comp Complex.imCLM) (col_bsmooth hbr hp x)
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply] at hc
  have hr := col_nu_response (N := N) hγ hN hbr hp hdet
  refine ⟨col_y_smooth hbr hp x, fun j => ?_, ?_⟩
  · rw [hc.2.1 j, (hr j x).1]
    simp
  · rw [hc.2.2, (hr x x).2]
    simp

/-- `g_x = βy_x²`: `n_j g_x = g_x · 2Im u(j)_x`, `𝓛g_x = g_x(−1 + 2Im v_x + ∑_i (Im u(i)_x)²)`. -/
private theorem col_rgen_g (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (x : Site l) :
    RGen γ p (fun p' => remVar γ p'.2 * ((ν p' x).im * (ν p' x).im))
      (fun j => remVar γ p.2 * ((ν p x).im * (ν p x).im) *
        (2 * ((branchData N E γ ν p).u j x).im))
      (remVar γ p.2 * ((ν p x).im * (ν p x).im) *
        (-1 + 2 * ((branchData N E γ ν p).v x).im +
          ∑ i, ((branchData N E γ ν p).u i x).im ^ 2)) := by
  have hy := col_rgen_y hγ hN hbr hp hdet x
  have hyy := col_rgen_mul hγ hy hy
  have h := col_rgen_mul hγ col_rgen_beta hyy
  have hyd : (branchData N E γ ν p).y x = (ν p x).im := rfl
  refine ⟨h.1, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    congr 1
    rw [hyd]
    ring
  · rw [h.2.2]
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero, hyd]
    have e : ∑ j, (ν p x).im * ((branchData N E γ ν p).u j x).im *
        ((ν p x).im * ((branchData N E γ ν p).u j x).im) =
        (ν p x).im * (ν p x).im * ∑ j, ((branchData N E γ ν p).u j x).im ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    ring


/-- The entries of `C` are `C²` at a state of the branch. -/
private theorem col_C_smooth (hbr : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (a b : Site l) : ContDiffAt ℝ 2 (fun p' => (branchData N E γ ν p').C a b) p := by
  have hy : ∀ x, 0 < (ν p x).im := (hbr.2.2 p hp).2.2
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((col_sqrt_smooth (hy x)).comp p (col_y_smooth hbr hp x))
  exact ((hBs.mul (hSs a)).mul (col_G_smooth hbr hp a b)).mul (hSs b)

/-- The normalized column through `C`: `z_x = C_xa (βy_a²)^{−1/2}`. -/
private theorem col_colZ_eq (hγ : 0 < γ) (hN : 0 < N) (p : (Site l → ℝ) × ℝ) (a x : Site l) :
    colZ (branchData N E γ ν p) a x = (branchData N E γ ν p).C x a *
      (((remVar γ p.2 * ((ν p a).im * (ν p a).im)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have ht : 0 ≤ remVar γ p.2 * ((ν p a).im * (ν p a).im) :=
    mul_nonneg hβ.le (mul_self_nonneg _)
  have hm : (branchData N E γ ν p).m * (branchData N E γ ν p).mass a =
      remVar γ p.2 * ((ν p a).im * (ν p a).im) := by
    change N * (remVar γ p.2 / N * (ν p a).im ^ 2) = _
    field_simp
  rw [colZ, hm, div_eq_mul_inv, ← Complex.ofReal_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht]

/-- The normalized column on a branch: with `τ_j = (Im u(j)_x − Im u(j)_a)/2`,
`n_j z_x = −(C[ξ(j)]z)_x + τ_j z_x` and
`𝓛z_x = −z_x/2 + (C𝒱z)_x − ∑_j τ_j (C[ξ(j)]z)_x + ρ' z_x`. -/
private theorem col_zresp (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (a x : Site l) {τ : Site l → ℝ} {ρ' : ℝ}
    (hτ : ∀ j, τ j = (((branchData N E γ ν p).u j x).im - ((branchData N E γ ν p).u j a).im) / 2)
    (hρ : ρ' = (((branchData N E γ ν p).v x).im + ((branchData N E γ ν p).v a).im) / 2 -
      (∑ i, (((branchData N E γ ν p).u i x).im - ((branchData N E γ ν p).u i a).im) ^ 2) / 8 -
      ((branchData N E γ ν p).v a).im + (∑ i, ((branchData N E γ ν p).u i a).im ^ 2) -
      ∑ i, (((branchData N E γ ν p).u i x).im + ((branchData N E γ ν p).u i a).im) / 2 *
        ((branchData N E γ ν p).u i a).im) :
    ContDiffAt ℝ 2 (fun p' => colZ (branchData N E γ ν p') a x) p ∧
    (∀ j, noiseCoef γ (fun p' => colZ (branchData N E γ ν p') a x) p j =
      -((branchData N E γ ν p).C *ᵥ fun y => (branchData N E γ ν p).ξ j y *
        colZ (branchData N E γ ν p) a y) x + (τ j : ℂ) * colZ (branchData N E γ ν p) a x) ∧
    gen γ (fun p' => colZ (branchData N E γ ν p') a x) p =
      -(1 / 2 : ℂ) * colZ (branchData N E γ ν p) a x +
        ((branchData N E γ ν p).C *ᵥ ((branchData N E γ ν p).Vc *ᵥ
          colZ (branchData N E γ ν p) a)) x -
        (∑ j, (τ j : ℂ) * ((branchData N E γ ν p).C *ᵥ fun y => (branchData N E γ ν p).ξ j y *
          colZ (branchData N E γ ν p) a y) x) + (ρ' : ℂ) * colZ (branchData N E γ ν p) a x := by
  set d := branchData N E γ ν p with hd
  have hy : ∀ x, 0 < (ν p x).im := (hbr.2.2 p hp).2.2
  set φ : (Site l → ℝ) × ℝ → ℝ := fun p' =>
    (remVar γ p'.2 * ((ν p' a).im * (ν p' a).im)) ^ (-(1 / 2) : ℝ) with hφdef
  have hfun : (fun p' => colZ (branchData N E γ ν p') a x) =
      fun p' => (branchData N E γ ν p').C x a * ((φ p' : ℝ) : ℂ) :=
    funext fun p' => col_colZ_eq hγ hN p' a x
  have hz : ∀ y, colZ d a y = d.C y a * ((φ p : ℝ) : ℂ) := fun y => col_colZ_eq hγ hN p a y
  have hgpos : 0 < remVar γ p.2 * ((ν p a).im * (ν p a).im) :=
    mul_pos (mul_pos hγ (Real.exp_pos _)) (mul_pos (hy a) (hy a))
  have hφ := col_rgen_rpow hγ (col_rgen_g hγ hN hbr hp hdet a) hgpos (-(1 / 2))
  have hF := col_C_smooth (N := N) hbr hp x a
  have hG : ContDiffAt ℝ 2 (fun p' => ((φ p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hφ.1
  have P := col_prod_rule hγ hF hG
  have hC := col_C_response hγ hN hbr hp hdet
  have hΞ : ∀ j, (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x = -(d.Nxi j x a) * ((φ p : ℝ) : ℂ) :=
    fun j => by
    simp only [mulVec, dotProduct, RespData.Nxi, Matrix.neg_apply, col_mdm_apply, hz, neg_neg,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hV : (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x = (d.C * d.Vc * d.C) x a * ((φ p : ℝ) : ℂ) := by
    have e : colZ d a = fun y => d.C y a * ((φ p : ℝ) : ℂ) := funext hz
    rw [e, Matrix.mulVec_mulVec]
    simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun _ _ => by ring
  have hφp : φ p = (remVar γ p.2 * ((ν p a).im * (ν p a).im)) ^ (-(1 / 2) : ℝ) := rfl
  refine ⟨hfun ▸ hF.mul hG, fun j => ?_, ?_⟩
  · rw [hfun, P.1 j, (hC j x a).1, hφ.2.1 j, hΞ j, hz x, hτ j]
    rw [← hφp]
    push_cast
    ring
  · rw [hfun, P.2, (hC x x a).2, hφ.2.2]
    have hφn : ∀ j, noiseCoef γ (fun p' => ((φ p' : ℝ) : ℂ)) p j =
        ((φ p * (-(1 / 2) * (2 * (d.u j a).im)) : ℝ) : ℂ) := fun j => hφ.2.1 j
    simp only [hφn, hΞ, hz x, hV, hτ, fun j => (hC j x a).1]
    rw [← hφp, hρ]
    push_cast
    rw [← hd]
    set f : ℂ := ((φ p : ℝ) : ℂ) with hf
    set c : ℂ := d.C x a with hc
    have e : f / 2 * (∑ i, (((d.u i x).im : ℂ) + ((d.u i a).im : ℂ)) * d.Nxi i x a) -
        3 / 2 * c * f * (∑ i, ((d.u i a).im : ℂ) ^ 2) +
        3 / 8 * c * f * (∑ i, (2 * ((d.u i a).im : ℂ)) ^ 2) +
        (∑ i, (d.Nxi i x a + (((d.u i x).im : ℂ) + ((d.u i a).im : ℂ)) / 2 * c) *
          (f * (-(1 / 2) * (2 * ((d.u i a).im : ℂ))))) +
        (∑ i, (((d.u i x).im : ℂ) - ((d.u i a).im : ℂ)) / 2 * (-d.Nxi i x a * f)) +
        c * f * ∑ i, (((d.u i x).im : ℂ) + ((d.u i a).im : ℂ)) / 2 * ((d.u i a).im : ℂ) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by ring
    linear_combination e


omit [NeZero l] in
/-- `|−u + t w|² = |u|² − 2t Re(w̄u) + t²|w|²`. -/
theorem col_norm_comb (u w : ℂ) (t : ℝ) :
    ‖-u + (t : ℂ) * w‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * t * ((starRingEnd ℂ) w * u).re + t ^ 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

omit [NeZero l] in
/-- `Re(w̄(−u + t w)) = −Re(w̄u) + t|w|²`. -/
theorem col_re_comb (u w : ℂ) (t : ℝ) :
    ((starRingEnd ℂ) w * (-u + (t : ℂ) * w)).re = -((starRingEnd ℂ) w * u).re + t * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `K_x = |z_x|²` on a branch: `n_j K = −2R_j + 2τ_j K` and
`𝓛K = −K + ∑_j|Ξ_j|² + 2Re(z̄V) − 4∑_j τ_j R_j + (2ρ' + ∑_j τ_j²)K`, with
`Ξ_j = (C[ξ(j)]z)_x`, `R_j = Re(z̄_x Ξ_j)`, `V = (C𝒱z)_x`. -/
private theorem col_Kresp (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (a x : Site l) {τ : Site l → ℝ} {ρ' : ℝ}
    (hτ : ∀ j, τ j = (((branchData N E γ ν p).u j x).im - ((branchData N E γ ν p).u j a).im) / 2)
    (hρ : ρ' = (((branchData N E γ ν p).v x).im + ((branchData N E γ ν p).v a).im) / 2 -
      (∑ i, (((branchData N E γ ν p).u i x).im - ((branchData N E γ ν p).u i a).im) ^ 2) / 8 -
      ((branchData N E γ ν p).v a).im + (∑ i, ((branchData N E γ ν p).u i a).im ^ 2) -
      ∑ i, (((branchData N E γ ν p).u i x).im + ((branchData N E γ ν p).u i a).im) / 2 *
        ((branchData N E γ ν p).u i a).im) :
    RGen γ p (fun p' => ‖colZ (branchData N E γ ν p') a x‖ ^ 2)
      (fun j => -2 * ((starRingEnd ℂ) (colZ (branchData N E γ ν p) a x) *
          ((branchData N E γ ν p).C *ᵥ fun y => (branchData N E γ ν p).ξ j y *
            colZ (branchData N E γ ν p) a y) x).re +
        2 * τ j * ‖colZ (branchData N E γ ν p) a x‖ ^ 2)
      (-‖colZ (branchData N E γ ν p) a x‖ ^ 2 +
        (∑ j, ‖((branchData N E γ ν p).C *ᵥ fun y => (branchData N E γ ν p).ξ j y *
            colZ (branchData N E γ ν p) a y) x‖ ^ 2) +
        2 * ((starRingEnd ℂ) (colZ (branchData N E γ ν p) a x) *
          ((branchData N E γ ν p).C *ᵥ ((branchData N E γ ν p).Vc *ᵥ
            colZ (branchData N E γ ν p) a)) x).re -
        4 * (∑ j, τ j * ((starRingEnd ℂ) (colZ (branchData N E γ ν p) a x) *
          ((branchData N E γ ν p).C *ᵥ fun y => (branchData N E γ ν p).ξ j y *
            colZ (branchData N E γ ν p) a y) x).re) +
        (2 * ρ' + ∑ j, τ j ^ 2) * ‖colZ (branchData N E γ ν p) a x‖ ^ 2) := by
  set d := branchData N E γ ν p with hd
  have hz := col_zresp hγ hN hbr hp hdet a x hτ hρ
  have h := col_rgen_normSq hγ hz.1 hz.2.1 hz.2.2
  rw [← hd] at h
  set w := colZ d a x
  set Ξ : Site l → ℂ := fun j => (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x with hΞ
  set V := (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x
  refine ⟨h.1, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    beta_reduce
    congr 1
    rw [col_re_comb]
    ring
  · rw [h.2.2]
    congr 1
    simp only [col_norm_comb]
    have e1 : ((starRingEnd ℂ) w * (-(1 / 2 : ℂ) * w + V - (∑ j, (τ j : ℂ) * Ξ j) +
        (ρ' : ℂ) * w)).re = -(1 / 2) * ‖w‖ ^ 2 + ((starRingEnd ℂ) w * V).re -
        (∑ j, τ j * ((starRingEnd ℂ) w * Ξ j).re) + ρ' * ‖w‖ ^ 2 := by
      rw [mul_add, mul_sub, mul_add, Finset.mul_sum, Complex.add_re, Complex.sub_re,
        Complex.add_re, Complex.re_sum]
      have h1 : ∀ c : ℝ, ((starRingEnd ℂ) w * ((c : ℂ) * w)).re = c * ‖w‖ ^ 2 := fun c => by
        rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm ((starRingEnd ℂ) w), Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 : ∀ j, ((starRingEnd ℂ) w * ((τ j : ℂ) * Ξ j)).re =
          τ j * ((starRingEnd ℂ) w * Ξ j).re := fun j => by
        rw [mul_left_comm, Complex.re_ofReal_mul]
      have h3 : -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, h1, h1]
      simp only [h2]
    rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have e2 : ∑ j, 2 * τ j * ((starRingEnd ℂ) w * (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x).re =
        2 * ∑ j, τ j * ((starRingEnd ℂ) w * (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination (-1 : ℝ) * e2

/-- `c_x = (βy_x²)/N`: `n_j c_x = c_x · 2Im u(j)_x` and
`𝓛c_x = c_x(−1 + 2Im v_x + ∑_j(Im u(j)_x)²)`. -/
private theorem col_rgen_mass (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (x : Site l) :
    RGen γ p (fun p' => (branchData N E γ ν p').mass x)
      (fun j => (branchData N E γ ν p).mass x * (2 * ((branchData N E γ ν p).u j x).im))
      ((branchData N E γ ν p).mass x *
        (-1 + 2 * ((branchData N E γ ν p).v x).im +
          ∑ i, ((branchData N E γ ν p).u i x).im ^ 2)) := by
  have hg := col_rgen_g hγ hN hbr hp hdet x
  have h := col_rgen_mul hγ (col_rgen_const (γ := γ) (p := p) (1 / N)) hg
  have he : ∀ p' : (Site l → ℝ) × ℝ, (branchData N E γ ν p').mass x =
      1 / N * (remVar γ p'.2 * ((ν p' x).im * (ν p' x).im)) := fun p' => by
    change remVar γ p'.2 / N * (ν p' x).im ^ 2 = _
    ring
  have hfun : (fun p' => (branchData N E γ ν p').mass x) =
      fun p' => 1 / N * (remVar γ p'.2 * ((ν p' x).im * (ν p' x).im)) := funext he
  rw [hfun, he p]
  refine ⟨h.1, fun j => ?_, ?_⟩
  · rw [h.2.1 j]
    congr 1
    ring
  · rw [h.2.2]
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    ring

/-- Cauchy–Schwarz in the form `∑_j R_j κ_j ≤ 13√η (K + S)` when `∑ R² ≤ KS`, `∑ κ² ≤ 676η`. -/
theorem col_cs_bound {R κ : Site l → ℝ} {K S η : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hη : 0 ≤ η) (hR : ∑ j, R j ^ 2 ≤ K * S) (hκ : ∑ j, κ j ^ 2 ≤ 676 * η) :
    ∑ j, R j * κ j ≤ 13 * Real.sqrt η * (K + S) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ R κ
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη
  have h2 : (∑ j, R j * κ j) ^ 2 ≤ (13 * Real.sqrt η * (K + S)) ^ 2 := by
    have h3 : (∑ j, R j ^ 2) * ∑ j, κ j ^ 2 ≤ K * S * (676 * η) :=
      mul_le_mul hR hκ (Finset.sum_nonneg fun j _ => sq_nonneg _) (mul_nonneg hK hS)
    have h4 : K * S * (676 * η) ≤ (13 * Real.sqrt η * (K + S)) ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
      nlinarith [sq_nonneg (K - S)]
    linarith
  exact (abs_le_of_sq_le_sq h2 (by positivity)).trans' (le_abs_self _)

/-- Elementary bounds on the sums of `A_j = Im u(j)_x`, `B_j = Im u(j)_a` and `τ = (A − B)/2`. -/
theorem col_AB_bounds {A B : Site l → ℝ} {η : ℝ} (hA : ∑ j, A j ^ 2 ≤ η)
    (hB : ∑ j, B j ^ 2 ≤ η) :
    |∑ j, A j * B j| ≤ η ∧ ∑ j, ((A j - B j) / 2) ^ 2 ≤ η ∧
      ∑ j, (A j - B j) ^ 2 ≤ 4 * η ∧ |∑ j, A j * ((A j - B j) / 2)| ≤ η := by
  have e1 : ∑ j, (A j - B j) ^ 2 = (∑ j, A j ^ 2) - 2 * (∑ j, A j * B j) + ∑ j, B j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, (A j + B j) ^ 2 = (∑ j, A j ^ 2) + 2 * (∑ j, A j * B j) + ∑ j, B j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, ((A j - B j) / 2) ^ 2 = (∑ j, (A j - B j) ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ j, A j * ((A j - B j) / 2) = ((∑ j, A j ^ 2) - ∑ j, A j * B j) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have p1 : 0 ≤ ∑ j, (A j - B j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have p2 : 0 ≤ ∑ j, (A j + B j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have p3 : 0 ≤ ∑ j, A j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have p4 : 0 ≤ ∑ j, B j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by rw [e3]; linarith, by linarith,
    abs_le.2 ⟨by rw [e4]; linarith, by rw [e4]; linarith⟩⟩

/-- The summand `h_x = c_x^{1−q}|z_x|^{2q}` of `Y` on a branch, `q ∈ {1, 2}`: its noise
coefficients are `c^{1−q}K^{q−1}(−2qR_j + K(q(A_j − B_j) + 2(1 − q)A_j))` and its generator is at
most `c^{1−q}K^{q−1}(−K + q(2q−1)∑_j|Ξ_j|² + 2q√K|V| + 13√η(K + ∑_j|Ξ_j|²) + (10θ + 30η)K)`,
where `K = |z_x|²`, `A_j = Im u(j)_x`, `B_j = Im u(j)_a`, `∑A², ∑B² ≤ η`,
`|Im v_x|, |Im v_a| ≤ θ`. -/
private theorem col_hresp (hγ : 0 < γ) (hN : 0 < N) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    (a x : Site l) (q : ℕ) (hq : q = 1 ∨ q = 2) {η θ : ℝ}
    (hA : ∑ j, ((branchData N E γ ν p).u j x).im ^ 2 ≤ η)
    (hB : ∑ j, ((branchData N E γ ν p).u j a).im ^ 2 ≤ η)
    (hvx : |((branchData N E γ ν p).v x).im| ≤ θ) (hva : |((branchData N E γ ν p).v a).im| ≤ θ) :
    ∃ L, RGen γ p (fun p' => (branchData N E γ ν p').mass x ^ (1 - (q : ℝ)) *
        ‖colZ (branchData N E γ ν p') a x‖ ^ (2 * q))
      (fun j => (branchData N E γ ν p).mass x ^ (1 - (q : ℝ)) *
        (‖colZ (branchData N E γ ν p) a x‖ ^ 2) ^ (q - 1) *
        (-2 * q * ((starRingEnd ℂ) (colZ (branchData N E γ ν p) a x) *
          ((branchData N E γ ν p).C *ᵥ fun y => (branchData N E γ ν p).ξ j y *
            colZ (branchData N E γ ν p) a y) x).re +
          ‖colZ (branchData N E γ ν p) a x‖ ^ 2 *
            (q * (((branchData N E γ ν p).u j x).im - ((branchData N E γ ν p).u j a).im) +
              2 * (1 - (q : ℝ)) * ((branchData N E γ ν p).u j x).im)))
      L ∧
    L ≤ (branchData N E γ ν p).mass x ^ (1 - (q : ℝ)) *
        (‖colZ (branchData N E γ ν p) a x‖ ^ 2) ^ (q - 1) *
        (-‖colZ (branchData N E γ ν p) a x‖ ^ 2 +
          q * (2 * q - 1) * (∑ j, ‖((branchData N E γ ν p).C *ᵥ fun y =>
            (branchData N E γ ν p).ξ j y * colZ (branchData N E γ ν p) a y) x‖ ^ 2) +
          2 * q * Real.sqrt (‖colZ (branchData N E γ ν p) a x‖ ^ 2) *
            ‖((branchData N E γ ν p).C *ᵥ ((branchData N E γ ν p).Vc *ᵥ
              colZ (branchData N E γ ν p) a)) x‖ +
          13 * Real.sqrt η * (‖colZ (branchData N E γ ν p) a x‖ ^ 2 +
            ∑ j, ‖((branchData N E γ ν p).C *ᵥ fun y =>
              (branchData N E γ ν p).ξ j y * colZ (branchData N E γ ν p) a y) x‖ ^ 2) +
          (10 * θ + 30 * η) * ‖colZ (branchData N E γ ν p) a x‖ ^ 2) := by
  set d := branchData N E γ ν p with hd
  have hK := col_Kresp (τ := fun j => ((d.u j x).im - (d.u j a).im) / 2)
    (ρ' := ((d.v x).im + (d.v a).im) / 2 - (∑ i, ((d.u i x).im - (d.u i a).im) ^ 2) / 8 -
      (d.v a).im + (∑ i, (d.u i a).im ^ 2) - ∑ i, ((d.u i x).im + (d.u i a).im) / 2 * (d.u i a).im)
    hγ hN hbr hp hdet a x (fun j => rfl) rfl
  rw [← hd] at hK
  obtain ⟨A, hAd⟩ : ∃ A : Site l → ℝ, ∀ j, A j = (d.u j x).im := ⟨_, fun j => rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Site l → ℝ, ∀ j, B j = (d.u j a).im := ⟨_, fun j => rfl⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Site l → ℂ, ∀ j, Ξ j = (d.C *ᵥ fun y => d.ξ j y * colZ d a y) x :=
    ⟨_, fun j => rfl⟩
  simp only [← hAd, ← hBd, ← hΞ] at hK hA hB ⊢
  set w := colZ d a x with hw
  set V := (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x with hV
  obtain ⟨R, hR⟩ : ∃ R : Site l → ℝ, ∀ j, R j = ((starRingEnd ℂ) w * Ξ j).re := ⟨_, fun j => rfl⟩
  simp only [← hR] at hK ⊢
  set K := ‖w‖ ^ 2 with hKdef
  set S2 := ∑ j, ‖Ξ j‖ ^ 2 with hS2
  set vx := (d.v x).im with hvxd
  set va := (d.v a).im with hvad
  have hη : 0 ≤ η := (Finset.sum_nonneg fun j _ => sq_nonneg _).trans hA
  have hθ : 0 ≤ θ := (abs_nonneg _).trans hvx
  have hKn : 0 ≤ K := sq_nonneg _
  have hSn : 0 ≤ S2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hRR : ∑ j, R j ^ 2 ≤ K * S2 := by
    rw [hS2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : |R j| ≤ ‖w‖ * ‖Ξ j‖ := by
      rw [hR]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
    have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    rw [hKdef]
    nlinarith
  have hg : ((starRingEnd ℂ) w * V).re ≤ Real.sqrt K * ‖V‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hKdef, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hAB, hT2, hAmB, hAτ⟩ := col_AB_bounds (A := A) (B := B) hA hB
  have hAB' : |∑ i, (A i + B i) / 2 * B i| ≤ η := by
    have e : ∑ i, (A i + B i) / 2 * B i = ((∑ i, A i * B i) + ∑ i, B i ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB0 : 0 ≤ ∑ i, B i ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [e, abs_le]
    constructor <;> linarith [abs_le.1 hAB]
  have hρb : |(vx + va) / 2 - (∑ i, (A i - B i) ^ 2) / 8 - va + (∑ i, B i ^ 2) -
      ∑ i, (A i + B i) / 2 * B i| ≤ 2 * θ + 3 * η := by
    have hB0 : 0 ≤ ∑ i, B i ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hAB0 : 0 ≤ ∑ i, (A i - B i) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [abs_le]
    constructor <;> linarith [abs_le.1 hvx, abs_le.1 hva, abs_le.1 hAB']
  have hT0 : 0 ≤ ∑ j, ((A j - B j) / 2) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs : ∀ κ : Site l → ℝ, ∑ j, κ j ^ 2 ≤ 676 * η →
      ∑ j, R j * κ j ≤ 13 * Real.sqrt η * (K + S2) := fun κ hκ =>
    col_cs_bound hKn hSn hη hRR hκ
  rcases hq with rfl | rfl
  · have hfun : ∀ p' : (Site l → ℝ) × ℝ, (branchData N E γ ν p').mass x ^ (1 - ((1 : ℕ) : ℝ)) *
        ‖colZ (branchData N E γ ν p') a x‖ ^ (2 * 1) =
        ‖colZ (branchData N E γ ν p') a x‖ ^ 2 := fun p' => by simp
    simp only [hfun]
    refine ⟨_, ⟨hK.1, fun j => ?_, hK.2.2⟩, ?_⟩
    · rw [hK.2.1 j]
      congr 1
      simp only [Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
      ring
    · simp only [Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
      have hc := hcs (fun j => -4 * ((A j - B j) / 2)) (by
        have e : ∑ j, (-4 * ((A j - B j) / 2)) ^ 2 = 16 * ∑ j, ((A j - B j) / 2) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        linarith)
      have e2 : ∑ j, R j * (-4 * ((A j - B j) / 2)) = -4 * ∑ j, (A j - B j) / 2 * R j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : (2 * ((vx + va) / 2 - (∑ x, (A x - B x) ^ 2) / 8 - va + (∑ x, B x ^ 2) -
          ∑ x, (A x + B x) / 2 * B x) + ∑ x, ((A x - B x) / 2) ^ 2) * K ≤
          (10 * θ + 30 * η) * K :=
        mul_le_mul_of_nonneg_right (by linarith [abs_le.1 hρb]) hKn
      linarith
  · obtain ⟨hm0, hβ0, hy0, -⟩ := col_data hγ hN hbr hp hdet
    have hcpos : 0 < d.mass x := by
      simp only [RespData.mass, RespData.h]
      have := hy0 x
      positivity
    have hm := col_rgen_mass hγ hN hbr hp hdet x
    rw [← hd] at hm
    simp only [← hAd, ← hvxd] at hm
    have hQ := col_rgen_rpow hγ hm hcpos (1 - ((2 : ℕ) : ℝ))
    have hK2 := col_rgen_mul hγ hK hK
    have hh := col_rgen_mul hγ hQ hK2
    simp only [← hd, ← hw, ← hKdef] at hh
    have hfun : ∀ p' : (Site l → ℝ) × ℝ,
        (branchData N E γ ν p').mass x ^ (1 - ((2 : ℕ) : ℝ)) *
          ‖colZ (branchData N E γ ν p') a x‖ ^ (2 * 2) =
        (branchData N E γ ν p').mass x ^ (1 - ((2 : ℕ) : ℝ)) *
          (‖colZ (branchData N E γ ν p') a x‖ ^ 2 * ‖colZ (branchData N E γ ν p') a x‖ ^ 2) :=
      fun p' => by ring
    simp only [hfun]
    refine ⟨_, ⟨hh.1, fun j => ?_, hh.2.2⟩, ?_⟩
    · rw [hh.2.1 j]
      congr 1
      push_cast
      ring
    · set Q := d.mass x ^ (1 - ((2 : ℕ) : ℝ)) with hQd
      have hQn : 0 ≤ Q := Real.rpow_nonneg hcpos.le _
      have s1 : ∑ x, Q * ((1 - ((2 : ℕ) : ℝ)) * (2 * A x)) *
          ((-2 * R x + 2 * ((A x - B x) / 2) * K) * K +
            K * (-2 * R x + 2 * ((A x - B x) / 2) * K)) =
          Q * (8 * K * (∑ j, A j * R j) - 8 * K ^ 2 * ∑ j, A j * ((A j - B j) / 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      have s2 : ∑ j, (-2 * R j + 2 * ((A j - B j) / 2) * K) *
          (-2 * R j + 2 * ((A j - B j) / 2) * K) =
          4 * (∑ j, R j ^ 2) - 8 * K * (∑ x, (A x - B x) / 2 * R x) +
            4 * K ^ 2 * ∑ x, ((A x - B x) / 2) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have s3 : ∑ j, (2 * A j) ^ 2 = 4 * ∑ j, A j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have s4 : ∑ j, R j * (8 * A j - 16 * ((A j - B j) / 2)) =
          8 * (∑ j, A j * R j) - 16 * ∑ x, (A x - B x) / 2 * R x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hκ : ∑ j, (8 * A j - 16 * ((A j - B j) / 2)) ^ 2 ≤ 676 * η := by
        have h1 : ∑ j, (8 * A j - 16 * ((A j - B j) / 2)) ^ 2 ≤
            ∑ j, (128 * A j ^ 2 + 512 * ((A j - B j) / 2) ^ 2) :=
          Finset.sum_le_sum fun j _ => by
            nlinarith [sq_nonneg (8 * A j + 16 * ((A j - B j) / 2))]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
        linarith
      have hc := hcs _ hκ
      rw [s4] at hc
      rw [s1, s2, s3]
      set g := ((starRingEnd ℂ) w * V).re with hgd
      set τR := ∑ x, (A x - B x) / 2 * R x with hτR
      set T2 := ∑ x, ((A x - B x) / 2) ^ 2 with hT2d
      set A2 := ∑ x, A x ^ 2 with hA2
      set ρ := (vx + va) / 2 - (∑ x, (A x - B x) ^ 2) / 8 - va + (∑ x, B x ^ 2) -
        ∑ x, (A x + B x) / 2 * B x with hρd
      set AR := ∑ j, A j * R j with hAR
      set Aτ := ∑ j, A j * ((A j - B j) / 2) with hAτd
      set RR := ∑ j, R j ^ 2 with hRRd
      have he : -2 * vx + 3 * A2 + 4 * ρ + 6 * T2 - 8 * Aτ ≤ 10 * θ + 30 * η := by
        linarith [abs_le.1 hvx, abs_le.1 hρb, abs_le.1 hAτ]
      have P1 : 4 * K * g ≤ 4 * K * (Real.sqrt K * ‖V‖) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      have P2 : K * (8 * AR - 16 * τR) ≤ K * (13 * Real.sqrt η * (K + S2)) :=
        mul_le_mul_of_nonneg_left hc hKn
      have P3 : K ^ 2 * (-2 * vx + 3 * A2 + 4 * ρ + 6 * T2 - 8 * Aτ) ≤
          K ^ 2 * (10 * θ + 30 * η) := mul_le_mul_of_nonneg_left he (sq_nonneg K)
      have hBr : (1 - 2 * vx + 3 * A2) * K ^ 2 + 2 * K * (-K + S2 + 2 * g - 4 * τR +
          (2 * ρ + T2) * K) + (4 * RR - 8 * K * τR + 4 * K ^ 2 * T2) + 8 * K * AR -
          8 * K ^ 2 * Aτ ≤ K * (-K + 6 * S2 + 4 * (Real.sqrt K * ‖V‖) +
            13 * Real.sqrt η * (K + S2) + (10 * θ + 30 * η) * K) := by
        linarith [P1, P2, P3, hRR]
      calc
        _ = Q * ((1 - 2 * vx + 3 * A2) * K ^ 2 + 2 * K * (-K + S2 + 2 * g - 4 * τR +
            (2 * ρ + T2) * K) + (4 * RR - 8 * K * τR + 4 * K ^ 2 * T2) + 8 * K * AR -
            8 * K ^ 2 * Aτ) := by
          push_cast
          ring
        _ ≤ Q * (K * (-K + 6 * S2 + 4 * (Real.sqrt K * ‖V‖) +
            13 * Real.sqrt η * (K + S2) + (10 * θ + 30 * η) * K)) :=
          mul_le_mul_of_nonneg_left hBr hQn
        _ = _ := by
          push_cast
          ring

/-- The time-derivative part of the weights: `∑_x w'_x h_x ≤ −(μ + T'/T)Ŷ` for
`w_x = b_x^{2q}/T`, `(b^{2q})' ≤ −μb^{2q}`, `h ≥ 0`. -/
theorem col_wpart {μ T' TT : ℝ} {B b' H : Site l → ℝ} (hT : 0 < TT)
    (hH : ∀ x, 0 ≤ H x) (hbμ : ∀ x, b' x ≤ -μ * B x) :
    ∑ x, (b' x * TT - B x * T') / TT ^ 2 * H x ≤ -(μ + T' / TT) * ∑ x, B x / TT * H x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have key : (b' x * TT - B x * T') / TT ^ 2 * H x =
      b' x / TT * H x - T' / TT * (B x / TT * H x) := by
    field_simp
  have h1 : b' x / TT * H x ≤ (-μ * B x) / TT * H x :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbμ x) hT.le) (hH x)
  have e : -(μ + T' / TT) * (B x / TT * H x) =
      (-μ * B x) / TT * H x - T' / TT * (B x / TT * H x) := by
    ring
  rw [key, e]
  linarith

/-- (8.4), drift inequality, on a branch. -/
private theorem col_drift {M μ T' KT C : ℝ} {q : ℕ} (hq : q = 1 ∨ q = 2) (hC : 0 < C)
    (hγ : 0 < γ) (hN : 0 < N) (hM : 1 < M) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    {b : ℝ → Site l → ℝ} {b' : Site l → ℝ} {T : ℝ → ℝ} (x₀ : Site l)
    (hu : ∀ x, ∑ j, ‖(branchData N E γ ν p).u j x‖ ^ 2 ≤ C * ((branchData N E γ ν p).J 0 / N))
    (hv : ∀ x, ‖(branchData N E γ ν p).v x‖ ≤
      C * (1 + Real.log M) * Real.sqrt ((branchData N E γ ν p).J 0 / N))
    (hJ : (branchData N E γ ν p).J 0 ≤ N) (hb0 : ∀ x, 0 ≤ b p.2 x)
    (hbd : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q)) (b' x) p.2)
    (hbμ : ∀ x, b' x ≤ -μ * b p.2 x ^ (2 * q)) (hT : 0 < T p.2) (hTd : HasDerivAt T T' p.2)
    (hYI : colY (branchData N E γ ν p) q (b p.2) x₀ + colI (branchData N E γ ν p) q (b p.2) x₀ ≤
        KT * T p.2) :
    (gen γ (fun p' => ((colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p).re ≤
      -(1 + μ + T' / T p.2) * (colY (branchData N E γ ν p) q (b p.2) x₀ / T p.2) +
        q * (2 * q - 1) * colI (branchData N E γ ν p) q (b p.2) x₀ / T p.2 +
        100 * (C + 1) * (1 + |KT|) ^ 2 * (colE (branchData N E γ ν p) q (b p.2) x₀ (T p.2) +
          colE (branchData N E γ ν p) q (b p.2) x₀ (T p.2) ^ 2 +
          (1 + Real.log M) * Real.sqrt ((branchData N E γ ν p).J 0 / N)) := by
  obtain ⟨hm, hβ, hy, -, -, -⟩ := col_data hγ hN hbr hp hdet
  have hc : ∀ x, 0 < (branchData N E γ ν p).mass x := fun x => by
    have := hy x
    simp only [RespData.mass, RespData.h]
    positivity
  obtain ⟨hs0, hs1, hℓ, hA, hvθ, hηs, hηs'⟩ := col_prep _ hC hN hM x₀ hu hv hJ
  choose L hRG hLb using fun x =>
    col_hresp hγ hN hbr hp hdet x₀ x q hq (hA x) (hA x₀) (hvθ x) (hvθ x₀)
  have hw : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q) / T s)
      ((b' x * T p.2 - b p.2 x ^ (2 * q) * T') / T p.2 ^ 2) p.2 := fun x =>
    (hbd x).div hTd hT.ne'
  have hs := col_wsum hRG hw
  have hFeq : ∀ p' : (Site l → ℝ) × ℝ, colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 =
      ∑ x, b p'.2 x ^ (2 * q) / T p'.2 * ((branchData N E γ ν p').mass x ^ (1 - (q : ℝ)) *
        ‖colZ (branchData N E γ ν p') x₀ x‖ ^ (2 * q)) := fun p' => by
    rw [colY, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hgen : gen γ (fun p' => ((colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p =
      ((∑ x, ((b' x * T p.2 - b p.2 x ^ (2 * q) * T') / T p.2 ^ 2 *
        ((branchData N E γ ν p).mass x ^ (1 - (q : ℝ)) *
          ‖colZ (branchData N E γ ν p) x₀ x‖ ^ (2 * q)) +
        b p.2 x ^ (2 * q) / T p.2 * L x) : ℝ) : ℂ) := by
    simp only [hFeq]
    exact hs.2
  rw [hgen, Complex.ofReal_re, Finset.sum_add_distrib]
  set d := branchData N E γ ν p with hd
  obtain ⟨eY, eI, hY0, hYL, hI0, hIL⟩ := col_YI d hm hc hq hb0 hT x₀ hYI
  have hq1 : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hH : ∀ x, 0 ≤ d.mass x ^ (1 - (q : ℝ)) * ‖colZ d x₀ x‖ ^ (2 * q) := fun x =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (norm_nonneg _) _)
  have hP1 := col_wpart (T' := T') hT hH hbμ
  rw [← hFeq p, ← hd] at hP1
  have hw0 : ∀ x, 0 ≤ b p.2 x ^ (2 * q) / T p.2 := fun x =>
    div_nonneg (pow_nonneg (hb0 x) _) hT.le
  have hP2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hLb x) (hw0 x)
  rw [Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm] at hP2
  -- the column split `ξ = Z − u`
  have hS2 : ∀ x, ∑ j, ‖(d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x‖ ^ 2 ≤
      (∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * colZ d x₀ y) x‖ ^ 2) +
      2 * (Real.sqrt (∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * colZ d x₀ y) x‖ ^ 2) *
        Real.sqrt (∑ j, ‖(d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x‖ ^ 2)) +
      ∑ j, ‖(d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x‖ ^ 2 := fun x => by
    have e : ∀ j, (d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x =
        (d.C *ᵥ fun y => d.Zdir j y * colZ d x₀ y) x -
          (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x := fun j => by
      rw [col_xi d hdet j]
      simp only [mulVec, dotProduct, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp only [e]
    exact col_S2_bound _ _
  -- Hölder bounds
  have hq0 : 0 < q := hq1
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hK0 : ∀ x, 0 ≤ ‖colZ d x₀ x‖ ^ 2 := fun x => sq_nonneg _
  have hL1 : (1 : ℝ) ≤ 1 + |KT| := by linarith [abs_nonneg KT]
  have hV := col_holder1 hq hT hc hb0 hK0 (fun x => (d.C *ᵥ (d.Vc *ᵥ colZ d x₀)) x)
  rw [← eY] at hV
  obtain ⟨hEV0, -⟩ := col_wn_pow hq0 hT d.mass (fun x => (hc x).le)
    (fun x => (b p.2 x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ colZ d x₀)) x)
  have hV' := hV.trans (mul_le_mul_of_nonneg_right (col_rpow_le hY0 hYL hL1
    (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) (by
      have : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
      linarith)) hEV0)
  have hWj := fun j => col_holder2 hq hT hc hb0 hK0
    (fun x => (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x)
  simp only [← eY] at hWj
  have hrq : (colY d q (b p.2) x₀ / T p.2) ^ (1 - 1 / (q : ℝ)) ≤ 1 + |KT| :=
    col_rpow_le hY0 hYL hL1 (by rw [sub_nonneg, div_le_one (by positivity)]; exact hqr)
      (by have : 0 ≤ 1 / (q : ℝ) := by positivity
          linarith)
  have hW : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) *
        ∑ j, ‖(d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x‖ ^ 2 ≤
      (1 + |KT|) * (T p.2 ^ (-(1 / (2 * (q : ℝ)))) * Real.sqrt (∑ j, wNorm (2 * q) d.mass
        (fun x => (b p.2 x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2)) ^ 2 := by
    have hW0 : 0 ≤ ∑ j, wNorm (2 * q) d.mass (fun x => (b p.2 x : ℂ) *
        (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hW0, Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => (hWj j).trans ?_
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right hrq (sq_nonneg _)
  have hEW0 : 0 ≤ T p.2 ^ (-(1 / (2 * (q : ℝ)))) * Real.sqrt (∑ j, wNorm (2 * q) d.mass
      (fun x => (b p.2 x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2) :=
    mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _)
  have hQ : 0 ≤ (q : ℝ) * (2 * q - 1) ∧ (q : ℝ) * (2 * q - 1) ≤ 6 ∧ 0 ≤ 2 * (q : ℝ) ∧
      2 * (q : ℝ) ≤ 4 := by
    rcases hq with rfl | rfl <;> norm_num
  have hY : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * ‖colZ d x₀ x‖ ^ 2 =
      colY d q (b p.2) x₀ / T p.2 := by
    rw [eY]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pow_sub_one_mul hq0.ne' (‖colZ d x₀ x‖ ^ 2)]
    ring
  have hω : ∀ x, 0 ≤ b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) := fun x =>
    mul_nonneg (hw0 x) (mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (hK0 x) _))
  have hAs := col_assemble hω hK0 (fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (fun x => Finset.sum_nonneg fun j _ => sq_nonneg _) hS2 hL1 (hY.le.trans hYL)
    (eI ▸ hIL) hW hV' hEV0 hEW0 hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2
    ((Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hA x₀))
    (mul_nonneg (mul_nonneg hC.le (by linarith)) hs0) hC hs0 hs1 hℓ hηs le_rfl hηs'
  rw [hY] at hAs
  rw [← eI] at hAs
  have hE : colE d q (b p.2) x₀ (T p.2) =
      T p.2 ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) d.mass
        (fun x => (b p.2 x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ colZ d x₀)) x) +
      T p.2 ^ (-(1 / (2 * (q : ℝ)))) * Real.sqrt (∑ j, wNorm (2 * q) d.mass
        (fun x => (b p.2 x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d x₀ y) x) ^ 2) := by
    rw [colE, mul_add]
  rw [hE]
  have hdiv : (q : ℝ) * (2 * q - 1) * colI d q (b p.2) x₀ / T p.2 =
      (q : ℝ) * (2 * q - 1) * (colI d q (b p.2) x₀ / T p.2) := by ring
  rw [hdiv]
  linarith

/-- (8.4), noise inequality, on a branch. -/
private theorem col_noise {M KT C : ℝ} {q : ℕ} (hq : q = 1 ∨ q = 2) (hC : 0 < C)
    (hγ : 0 < γ) (hN : 0 < N) (hM : 1 < M) (hbr : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det)
    {b : ℝ → Site l → ℝ} {b' : Site l → ℝ} {T : ℝ → ℝ} {T' : ℝ} (x₀ : Site l)
    (hu : ∀ x, ∑ j, ‖(branchData N E γ ν p).u j x‖ ^ 2 ≤ C * ((branchData N E γ ν p).J 0 / N))
    (hv : ∀ x, ‖(branchData N E γ ν p).v x‖ ≤
      C * (1 + Real.log M) * Real.sqrt ((branchData N E γ ν p).J 0 / N))
    (hJ : (branchData N E γ ν p).J 0 ≤ N) (hb0 : ∀ x, 0 ≤ b p.2 x)
    (hbd : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q)) (b' x) p.2)
    (hT : 0 < T p.2) (hTd : HasDerivAt T T' p.2)
    (hYI : colY (branchData N E γ ν p) q (b p.2) x₀ + colI (branchData N E γ ν p) q (b p.2) x₀ ≤
        KT * T p.2) :
    Real.sqrt (∑ j, ‖noiseCoef γ
        (fun p' => ((colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p j‖ ^ 2) ≤
      2 * q * (colY (branchData N E γ ν p) q (b p.2) x₀ / T p.2) ^ (1 - 1 / (2 * (q : ℝ))) *
          colD (branchData N E γ ν p) q (b p.2) x₀ (T p.2) +
        100 * (C + 1) * (1 + |KT|) ^ 2 * Real.sqrt ((branchData N E γ ν p).J 0 / N) := by
  obtain ⟨hm, hβ, hy, -, -, -⟩ := col_data hγ hN hbr hp hdet
  have hc : ∀ x, 0 < (branchData N E γ ν p).mass x := fun x => by
    have := hy x
    simp only [RespData.mass, RespData.h]
    positivity
  obtain ⟨hs0, hs1, hℓ, hA, hvθ, hηs, hηs'⟩ := col_prep _ hC hN hM x₀ hu hv hJ
  choose L hRG hLb using fun x =>
    col_hresp hγ hN hbr hp hdet x₀ x q hq (hA x) (hA x₀) (hvθ x) (hvθ x₀)
  have hw : ∀ x, HasDerivAt (fun s => b s x ^ (2 * q) / T s)
      ((b' x * T p.2 - b p.2 x ^ (2 * q) * T') / T p.2 ^ 2) p.2 := fun x =>
    (hbd x).div hTd hT.ne'
  have hs := col_wsum hRG hw
  have hFeq : ∀ p' : (Site l → ℝ) × ℝ, colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 =
      ∑ x, b p'.2 x ^ (2 * q) / T p'.2 * ((branchData N E γ ν p').mass x ^ (1 - (q : ℝ)) *
        ‖colZ (branchData N E γ ν p') x₀ x‖ ^ (2 * q)) := fun p' => by
    rw [colY, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hn : ∀ j, noiseCoef γ
      (fun p' => ((colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p j =
      (((∑ x, b p.2 x ^ (2 * q) / T p.2 *
        ((branchData N E γ ν p).mass x ^ (1 - (q : ℝ)) *
          (‖colZ (branchData N E γ ν p) x₀ x‖ ^ 2) ^ (q - 1) *
        (-2 * q * ((starRingEnd ℂ) (colZ (branchData N E γ ν p) x₀ x) *
          ((branchData N E γ ν p).C *ᵥ fun y => (branchData N E γ ν p).ξ j y *
            colZ (branchData N E γ ν p) x₀ y) x).re +
          ‖colZ (branchData N E γ ν p) x₀ x‖ ^ 2 *
            (q * (((branchData N E γ ν p).u j x).im - ((branchData N E γ ν p).u j x₀).im) +
              2 * (1 - (q : ℝ)) * ((branchData N E γ ν p).u j x).im)))) : ℝ) : ℂ) :=
      fun j => by
    simp only [hFeq]
    exact hs.1 j
  simp only [hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set d := branchData N E γ ν p with hd
  obtain ⟨eY, -, hY0, hYL, -, -⟩ := col_YI d hm hc hq hb0 hT x₀ hYI
  have hq0 : 0 < q := by rcases hq with rfl | rfl <;> norm_num
  have hK0 : ∀ x, 0 ≤ ‖colZ d x₀ x‖ ^ 2 := fun x => sq_nonneg _
  have hL1 : (1 : ℝ) ≤ 1 + |KT| := by linarith [abs_nonneg KT]
  have hη0 : 0 ≤ C * (d.J 0 / N) := (Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hA x₀)
  have hY : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * ‖colZ d x₀ x‖ ^ 2 =
      colY d q (b p.2) x₀ / T p.2 := by
    rw [eY]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pow_sub_one_mul hq0.ne' (‖colZ d x₀ x‖ ^ 2)]
    ring
  have hω : ∀ x, 0 ≤ b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
      (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) := fun x =>
    mul_nonneg (div_nonneg (pow_nonneg (hb0 x) _) hT.le)
      (mul_nonneg (Real.rpow_nonneg (hc x).le _) (pow_nonneg (hK0 x) _))
  have hκ : ∀ x, ∑ j, ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
      2 * (1 - (q : ℝ)) * (d.u j x).im) ^ 2 ≤ 4 * (C * (d.J 0 / N)) := fun x => by
    obtain ⟨-, -, hAmB, -⟩ := col_AB_bounds (hA x) (hA x₀)
    rcases hq with rfl | rfl
    · simp only [Nat.cast_one, one_mul, sub_self, mul_zero, zero_mul, add_zero]
      exact hAmB
    · have e : ∑ j, (((2 : ℕ) : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
          2 * (1 - ((2 : ℕ) : ℝ)) * (d.u j x).im) ^ 2 = 4 * ∑ j, (d.u j x₀).im ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [e]
      linarith [hA x₀]
  have hYr0 : 0 ≤ (colY d q (b p.2) x₀ / T p.2) ^ (1 - 1 / (2 * (q : ℝ))) :=
    Real.rpow_nonneg hY0 _
  have hD0 : 0 ≤ colD d q (b p.2) x₀ (T p.2) :=
    mul_nonneg (Real.rpow_nonneg hT.le _) (Real.iSup_nonneg fun θ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg
        (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
  have hbdd := col_bdd d hc hq0 (b p.2) x₀
  have key : Real.sqrt (∑ j, (∑ x, b p.2 x ^ (2 * q) / T p.2 *
      (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d x₀ x‖ ^ 2) ^ (q - 1) *
        (-2 * q * ((starRingEnd ℂ) (colZ d x₀ x) *
          (d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x).re +
          ‖colZ d x₀ x‖ ^ 2 * (q * ((d.u j x).im - (d.u j x₀).im) +
            2 * (1 - (q : ℝ)) * (d.u j x).im)))) ^ 2) ≤
      2 * q * (colY d q (b p.2) x₀ / T p.2) ^ (1 - 1 / (2 * (q : ℝ))) *
        colD d q (b p.2) x₀ (T p.2) +
      2 * Real.sqrt (C * (d.J 0 / N)) * (colY d q (b p.2) x₀ / T p.2) := by
    refine col_norm_sup (by positivity) fun θ hθ => ?_
    rw [col_noise_lin θ (fun x => b p.2 x ^ (2 * q) / T p.2)
      (fun x => d.mass x ^ (1 - (q : ℝ)) * (‖colZ d x₀ x‖ ^ 2) ^ (q - 1))
      (fun x => ‖colZ d x₀ x‖ ^ 2)
      (fun j x => ((starRingEnd ℂ) (colZ d x₀ x) * (d.C *ᵥ fun y => d.ξ j y * colZ d x₀ y) x).re)
      (fun j x => (q : ℝ) * ((d.u j x).im - (d.u j x₀).im) + 2 * (1 - (q : ℝ)) * (d.u j x).im)]
    simp only [col_theta_R]
    have hpt : ∀ x, -2 * q * ((starRingEnd ℂ) (colZ d x₀ x) * (d.C *ᵥ fun y =>
        (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x).re + ‖colZ d x₀ x‖ ^ 2 *
        ∑ j, θ j * ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) + 2 * (1 - (q : ℝ)) * (d.u j x).im) ≤
        2 * q * (Real.sqrt (‖colZ d x₀ x‖ ^ 2) * ‖(d.C *ᵥ fun y =>
          (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖) +
        ‖colZ d x₀ x‖ ^ 2 * (2 * Real.sqrt (C * (d.J 0 / N))) := fun x => by
      have h1 : -((starRingEnd ℂ) (colZ d x₀ x) * (d.C *ᵥ fun y =>
          (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x).re ≤
          Real.sqrt (‖colZ d x₀ x‖ ^ 2) * ‖(d.C *ᵥ fun y =>
            (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖ := by
        rw [Real.sqrt_sq (norm_nonneg _), ← Complex.norm_conj (colZ d x₀ x), ← norm_mul]
        exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      have h2 : ∑ j, θ j * ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
          2 * (1 - (q : ℝ)) * (d.u j x).im) ≤ 2 * Real.sqrt (C * (d.J 0 / N)) := by
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
        rw [hθ, Real.sqrt_one, one_mul]
        calc Real.sqrt (∑ j, ((q : ℝ) * ((d.u j x).im - (d.u j x₀).im) +
              2 * (1 - (q : ℝ)) * (d.u j x).im) ^ 2)
            ≤ Real.sqrt (4 * (C * (d.J 0 / N))) := Real.sqrt_le_sqrt (hκ x)
          _ = 2 * Real.sqrt (C * (d.J 0 / N)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      have hq2 : (0 : ℝ) ≤ 2 * q := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 hq2
      have h4 := mul_le_mul_of_nonneg_left h2 (hK0 x)
      linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt x) (hω x)
    refine hsum.trans ?_
    have e : ∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
        (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) *
        (2 * q * (Real.sqrt (‖colZ d x₀ x‖ ^ 2) * ‖(d.C *ᵥ fun y =>
          (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖) +
        ‖colZ d x₀ x‖ ^ 2 * (2 * Real.sqrt (C * (d.J 0 / N)))) =
        2 * q * (∑ x, b p.2 x ^ (2 * q) / T p.2 * (d.mass x ^ (1 - (q : ℝ)) *
          (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * (Real.sqrt (‖colZ d x₀ x‖ ^ 2) *
            ‖(d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x‖)) +
        2 * Real.sqrt (C * (d.J 0 / N)) * ∑ x, b p.2 x ^ (2 * q) / T p.2 *
          (d.mass x ^ (1 - (q : ℝ)) * (‖colZ d x₀ x‖ ^ 2) ^ (q - 1)) * ‖colZ d x₀ x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hY]
    have hH := col_holder1 hq hT hc hb0 hK0
      (fun x => (d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x)
    rw [← eY] at hH
    have hND : T p.2 ^ (-(1 / (2 * (q : ℝ)))) * wNorm (2 * q) d.mass (fun x => (b p.2 x : ℂ) *
        (d.C *ᵥ fun y => (∑ j, (θ j : ℂ) * d.ξ j y) * colZ d x₀ y) x) ≤
        colD d q (b p.2) x₀ (T p.2) :=
      mul_le_mul_of_nonneg_left (le_ciSup hbdd ⟨θ, hθ⟩) (Real.rpow_nonneg hT.le _)
    have h5 := hH.trans (mul_le_mul_of_nonneg_left hND hYr0)
    have hq2 : (0 : ℝ) ≤ 2 * q := by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 hq2
    linarith
  have hfin : 2 * Real.sqrt (C * (d.J 0 / N)) * (colY d q (b p.2) x₀ / T p.2) ≤
      100 * (C + 1) * (1 + |KT|) ^ 2 * Real.sqrt (d.J 0 / N) := by
    have h1 : Real.sqrt (C * (d.J 0 / N)) * (colY d q (b p.2) x₀ / T p.2) ≤
        (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) :=
      mul_le_mul hηs hYL hY0 (by positivity)
    have h2 : (1 + |KT|) ≤ (1 + |KT|) ^ 2 := by nlinarith
    have h3 : (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) ≤
        (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 0 ≤ (C + 1) * Real.sqrt (d.J 0 / N) * (1 + |KT|) ^ 2 := by positivity
    nlinarith
  linarith

end Branch

/-- (8.4) as generator inequalities on a branch, with the explicit errors of its
proof: for `q ∈ {1, 2}`, a deterministic multiplier `b(s)` with
`∂_sb^{2q} ≤ −μb^{2q}`, a scale `T(s) > 0` with `Y + 𝓘 ≤ K_TT`, `E_b, D_b` of (8.3), and
`ε = J_0/N ≤ 1` (the smallness used for the exterior factors),
`Re 𝓛(Y/T) ≤ −(1 + μ + T'/T)Y/T + q(2q − 1)𝓘/T + C_*(E_b + E_b² + l√ε)` and
`sd(Y/T) ≤ 2q(Y/T)^{1−1/(2q)}D_b + C_*√ε`. -/
theorem warm_column (C₀ a KT : ℝ) (q : ℕ) (hq : q = 1 ∨ q = 2) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (N E γ M μ T' : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (b : ℝ → Site l → ℝ) (b' : Site l → ℝ) (T : ℝ → ℝ) (x₀ : Site l),
      0 < γ → 0 < N → 1 < M → IsBranch E γ ν U → p ∈ U →
      InvBound (branchData N E γ ν p) C₀ → PolySize (branchData N E γ ν p) M a →
      (branchData N E γ ν p).J 0 ≤ N → (∀ x, 0 ≤ b p.2 x) →
          (∀ x, HasDerivAt (fun s => b s x ^ (2 * q)) (b' x) p.2) →
      (∀ x, b' x ≤ -μ * b p.2 x ^ (2 * q)) → 0 < T p.2 → HasDerivAt T T' p.2 →
      colY (branchData N E γ ν p) q (b p.2) x₀ + colI (branchData N E γ ν p) q (b p.2) x₀ ≤
        KT * T p.2 →
      (gen γ (fun p' => ((colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p).re ≤
          -(1 + μ + T' / T p.2) * (colY (branchData N E γ ν p) q (b p.2) x₀ / T p.2) +
            q * (2 * q - 1) * colI (branchData N E γ ν p) q (b p.2) x₀ / T p.2 +
            Cst * (colE (branchData N E γ ν p) q (b p.2) x₀ (T p.2) +
              colE (branchData N E γ ν p) q (b p.2) x₀ (T p.2) ^ 2 +
              (1 + Real.log M) * Real.sqrt ((branchData N E γ ν p).J 0 / N)) ∧
        Real.sqrt (∑ j, ‖noiseCoef γ
          (fun p' => ((colY (branchData N E γ ν p') q (b p'.2) x₀ / T p'.2 : ℝ) : ℂ)) p j‖ ^ 2) ≤
          2 * q * (colY (branchData N E γ ν p) q (b p.2) x₀ / T p.2) ^ (1 - 1 / (2 * (q : ℝ))) *
              colD (branchData N E γ ν p) q (b p.2) x₀ (T p.2) +
            Cst * Real.sqrt ((branchData N E γ ν p).J 0 / N) :=
  by
  obtain ⟨C, hC, hinv⟩ := warm_inverse C₀ a hC₀ ha
  refine ⟨100 * (C + 1) * (1 + |KT|) ^ 2, by positivity, ?_⟩
  intro l _ N E γ M μ T' ν U p b b' T x₀ hγ hN hM hbr hp hIB hPS hJ hb0 hbd hbμ hT hTd hYI
  obtain ⟨hu, -, -, -, -, hv, -⟩ := hinv l (respHam p.1) E M (branchData N E γ ν p)
    (col_herm p.1) (col_real p.1) (mul_pos hγ (Real.exp_pos _)) hN hM (hbr.2.2 p hp) rfl hIB hPS
  exact ⟨col_drift hq hC hγ hN hM hbr hp hIB.1 x₀ hu hv hJ hb0 hbd hbμ hT hTd hYI,
    col_noise hq hC hγ hN hM hbr hp hIB.1 x₀ hu hv hJ hb0 hbd hT hTd hYI⟩

end Anderson2D.Warm
