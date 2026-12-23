module

public import Anderson2D.Warm.Inverse
public import Anderson2D.Flow.Generator

/-!
# The widened resolvent

The resolvent `G_{v'} = (G⁻¹ − iv'diag(y))⁻¹` on a branch, its drift and noise (8.8), the bounds
(8.9) and a variant with fixed absorption, and the identities (8.11) at a common `N` (§8.3).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Warm

section Objects

variable {l : ℕ} [NeZero l]

/-- The widened resolvent `G_{v'} = (G⁻¹ − iv'[y])⁻¹` of §8.3.1. -/
def wideG (d : RespData l) (v' : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (d.G⁻¹ - (Complex.I * v') • diagonal fun x => ((d.y x : ℝ) : ℂ))⁻¹

/-- `λ = 1 + v'/β`. -/
def wideLam (d : RespData l) (v' : ℝ) : ℝ := 1 + v' / d.β

/-- `C_λ = RG_{v'}R`. -/
def wideC (d : RespData l) (v' : ℝ) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * wideG d v' a b * (Real.sqrt (d.y b) : ℂ)

/-- `p_{λ,x} = (N_λ)_xx/(Nc_x)`. -/
def wideP (d : RespData l) (v' : ℝ) (x : Site l) : ℝ := (wideC d v' x x).im / (d.m * d.mass x)

/-- `z_x = (G_{v'}(x, x) − ν_x)/y_x`. -/
def wideZ (d : RespData l) (v' : ℝ) (x : Site l) : ℂ := (wideG d v' x x - d.ν x) / (d.y x : ℂ)

/-- `U = u + i(λ − 1)Im u` in the Brownian direction `j`. -/
def wideU (d : RespData l) (v' : ℝ) (j : Site l) : Site l → ℂ :=
  fun x => d.u j x + Complex.I * ((wideLam d v' - 1) * (d.u j x).im : ℝ)

/-- `𝓑_λ` of (8.8). -/
def wideB (d : RespData l) (v' : ℝ) : Matrix (Site l) (Site l) ℂ :=
  ∑ j, (diagonal (wideU d v' j) * wideC d v' * diagonal (wideU d v' j) -
    diagonal (d.Zdir j) * wideC d v' * diagonal (wideU d v' j) -
    diagonal (wideU d v' j) * wideC d v' * diagonal (d.Zdir j))

/-- `V_λ = diag(z) + [v + i(λ − 1)Im v] + 𝓑_λ` of (8.8). -/
def wideV (d : RespData l) (v' : ℝ) : Matrix (Site l) (Site l) ℂ :=
  diagonal (wideZ d v') +
    diagonal (fun x => d.v x + Complex.I * ((wideLam d v' - 1) * (d.v x).im : ℝ)) + wideB d v'

/-- The imaginary part `(M − M*)/(2i)` of a matrix. -/
def imPart {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (2 * Complex.I)⁻¹ • (M - Mᴴ)

/-- The mixed norm `‖M‖_{4/3,c→4,c}` as a supremum of quotients. -/
def mixedNorm (c : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) : ℝ :=
  ⨆ x : Site l → ℂ, wNorm 4 c (M *ᵥ x) / wNorm (4 / 3) c x

end Objects

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

section Helpers

variable {l : ℕ} [NeZero l]

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem wide_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem wide_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := wide_jet_deriv h
  obtain ⟨b1, b2⟩ := wide_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- Jets of functions that agree near `0` agree. -/
private theorem wide_jet_congr {g h : ℝ → 𝕂} {d₁ d₂ : 𝕂} (hj : Jet2 g d₁ d₂)
    (he : g =ᶠ[𝓝 0] h) : Jet2 h d₁ d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := hj
  refine ⟨g', ?_, h0, h2⟩
  filter_upwards [hev, he.eventuallyEq_nhds] with t ht hte
  exact ht.congr_of_eventuallyEq hte.symm

/-- The jet of a constant. -/
private theorem wide_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a sum. -/
private theorem wide_jet_add {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) : Jet2 (fun t => f t + g t) (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, by beta_reduce; rw [hf0, hg0], hf2.add hg2⟩
  filter_upwards [hfe, hge] with t h1 h2
  exact h1.add h2

/-- The jet of a product. -/
private theorem wide_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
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
private theorem wide_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := wide_jet_mul (wide_jet_const c) hf
  simpa using this

/-- The jet of the real cast. -/
private theorem wide_jet_ofReal {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => ((f t : ℝ) : ℂ)) (f₁ : ℂ) (f₂ : ℂ) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => ((f' t : ℝ) : ℂ), ?_, by beta_reduce; rw [hf0], hf2.ofReal_comp⟩
  filter_upwards [hfe] with t h1
  exact h1.ofReal_comp

/-- The jet of the imaginary part. -/
private theorem wide_jet_im {f : ℝ → ℂ} {f₁ f₂ : ℂ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => (f t).im) f₁.im f₂.im := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  have him : ∀ {g : ℝ → ℂ} {g₁ : ℂ} {t : ℝ}, HasDerivAt g g₁ t →
      HasDerivAt (fun t => (g t).im) g₁.im t := fun {g g₁ t} h => by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t => (f' t).im, ?_, by beta_reduce; rw [hf0], him hf2⟩
  filter_upwards [hfe] with t h1
  exact him h1

/-- The values of a jet may be rewritten. -/
private theorem wide_jet_val {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂) (h₁ : d₁ = e₁)
    (h₂ : d₂ = e₂) : Jet2 g e₁ e₂ := by
  subst h₁ h₂
  exact h

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem wide_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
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
private theorem wide_inv_hasDerivAt (A : Matrix (Site l) (Site l) ℂ) {w : ℝ → Site l → ℂ}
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
private theorem wide_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The hopping matrix is Hermitian. -/
private theorem wide_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
private theorem wide_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  wide_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private theorem wide_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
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

/-- Entry of a product through a diagonal. -/
private theorem wide_mdm_apply (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ x, M a x * w x * N x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The second derivative of `G` along a curve, from the product rule. -/
private theorem wide_second (G : Matrix (Site l) (Site l) ℂ) (W V : Site l → ℂ) (a b : Site l) :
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

/-! ### Algebra of the frozen state -/

/-- `𝔪 c_a = β y_a²`. -/
private theorem wide_mmass (d : RespData l) (hm : 0 < d.m) (a : Site l) :
    d.m * d.mass a = d.β * d.y a ^ 2 := by
  simp only [RespData.mass, RespData.h]
  field_simp

/-- `√β e_j = β y Z(j)` entrywise. -/
private theorem wide_e_Zdir (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (j x : Site l) :
    (Real.sqrt d.β : ℂ) * (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) =
      (d.β : ℂ) * (d.y x : ℂ) * d.Zdir j x := by
  by_cases h : x = j
  · subst h
    have hs : 0 < Real.sqrt d.β := Real.sqrt_pos.mpr hβ
    have hyx := hy x
    simp only [RespData.Zdir, ite_true, Pi.single_eq_same]
    rw [wide_mmass d hm, Real.sqrt_mul hβ.le, Real.sqrt_sq hyx.le]
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    have h1 : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h2 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyx.ne'
    push_cast
    field_simp
    linear_combination hsq
  · simp [RespData.Zdir, h]

/-- The first-order equation in the form `n = −G_{·j}² + Q n`. -/
private theorem wide_first_Q (d : RespData l) (hsym : ∀ a b, d.G b a = d.G a b) (j : Site l)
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
private theorem wide_alg_u (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a : Site l) : (Real.sqrt d.β : ℂ) * n a = (d.y a : ℂ) * d.u j a := by
  have hn : ∀ a, n a = -d.G a j ^ 2 + ∑ x, (d.β : ℂ) * d.G a x ^ 2 * n x := fun a => by
    rw [← wide_first_Q d hsym j n a]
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
    have hZj := wide_e_Zdir d hm hβ hy j j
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
private theorem wide_C_apply (d : RespData l) (a b : Site l) :
    d.C a b = (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) := rfl

/-- The entries of `CBC`. -/
private theorem wide_CBC (d : RespData l) (a b : Site l) :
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
private theorem wide_ZZ (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hGν : ∀ a, d.G a a = d.ν a) (j a b : Site l) :
    ∑ x, ∑ y, d.C a x * d.C x y * d.C y b * (d.Zdir j x * d.Zdir j y) =
      d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j b := by
  have hZ0 : ∀ x, x ≠ j → d.Zdir j x = 0 := fun x h => by simp [RespData.Zdir, h]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hZ0 x hx]) (by simp)]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hZ0 y hy]) (by simp)]
  have hZj := wide_e_Zdir d hm hβ hy j j
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y j) : ℂ) = (d.y j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy j).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyj : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hCjj : d.C j j = (d.β : ℂ) * (d.y j : ℂ) * d.ν j := by
    rw [wide_C_apply, hGν, ← hσ]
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
private theorem wide_W_X (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det) (j : Site l)
    {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (x : Site l) :
    (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x =
      (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * (d.Zdir j x - d.u j x) := by
  have hu := wide_alg_u d hm hβ hy hsym hdet j h1 x
  have he := wide_e_Zdir d hm hβ hy j x
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  refine mul_left_cancel₀ hs0 ?_
  linear_combination he - (d.β : ℂ) * hu - (d.y x : ℂ) * (d.Zdir j x - d.u j x) * hs

/-- The second-order term in `C`-form:
`β √y_a (β ∑_j G[W_j]G[W_j]G)_ab √y_b = (CBC)_ab + ∑_j C_aj (ν_j/y_j) C_jb`. -/
private theorem wide_alg_K (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
  have hW := fun j => wide_W_X d hm hβ hy hsym hdet j (h1 j)
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [wide_CBC]
  simp_rw [← wide_ZZ d hm hβ hy hGν]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hW j x, hW j y]
  simp only [wide_C_apply]
  rw [← hσ x, ← hσ y, ← hs]
  ring

/-- The drift of the root field: `∂_s ν_a + (β/2) ∑_j ∂²_j ν_a = y_a v_a`. -/
private theorem wide_alg_v (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
    have hk := wide_alg_K d hm hβ hy hsym hdet hGν h1 a a
    have e : ∑ j, d.C a j * (d.ν j / (d.y j : ℂ)) * d.C j a =
        (d.β : ℂ) * (d.y a : ℂ) * ∑ x, (d.β : ℂ) * d.G a x ^ 2 * d.ν x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [wide_C_apply]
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
    rw [wide_mmass d hm]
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

/-- The column and row identities `Im G_xx = ∑_z β Im w_z |G_zx|² = ∑_z β Im w_z |G_xz|²` for
`G = (H − E − β[w])⁻¹`. -/
private theorem wide_ward_col {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β : ℝ}
    {w : Site l → ℂ} (hdet : IsUnit (fieldPencil H E β w).det) (x : Site l) :
    ((fieldPencil H E β w)⁻¹ x x).im =
        ∑ z, β * (w z).im * ‖(fieldPencil H E β w)⁻¹ z x‖ ^ 2 ∧
      ((fieldPencil H E β w)⁻¹ x x).im =
        ∑ z, β * (w z).im * ‖(fieldPencil H E β w)⁻¹ x z‖ ^ 2 := by
  have hKG : (H - diagonal (fun z => (E : ℂ) + (β : ℂ) * w z)) * (fieldPencil H E β w)⁻¹ = 1 := by
    rw [← root_pencil_eq]
    exact mul_nonsing_inv _ hdet
  have him : ∀ z, ((E : ℂ) + (β : ℂ) * w z).im = β * (w z).im := fun z => by simp
  refine ⟨?_, ?_⟩
  · rw [Ward.weighted_column hH hKG x]
    simp only [him]
  · rw [Ward.weighted_row hH hKG x]
    simp only [him]

/-- The widened pencil: `G⁻¹ − iv'[y⁰] = H − E − β[ν + i(v'/β)y⁰]`. -/
private theorem wide_shift {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} (d : RespData l)
    (hβ : 0 < d.β) (hdet : IsUnit (fieldPencil H E d.β d.ν).det)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (v' : ℝ) (y0 : Site l → ℝ) :
    d.G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ)) =
      fieldPencil H E d.β (fun x => d.ν x + Complex.I * ((v' / d.β * y0 x : ℝ) : ℂ)) := by
  rw [hG, nonsing_inv_nonsing_inv _ hdet]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  ext a b
  by_cases h : a = b
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    push_cast
    field_simp
    ring
  · simp [fieldPencil, diagonal_apply_ne _ h]

/-- The resolvent identity `G⁰ − G = G⁰(iv'[y⁰])G` for `G⁰ = (G⁻¹ − iv'[y⁰])⁻¹`. -/
private theorem wide_resolvent (G : Matrix (Site l) (Site l) ℂ) (hG : IsUnit G.det) (v' : ℝ)
    (y0 : Site l → ℝ)
    (h0 : IsUnit (G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ))).det) :
    (G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ)))⁻¹ - G =
      (G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ)))⁻¹ *
        ((Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ))) * G := by
  set K := G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ)) with hK
  have h1 : K⁻¹ * K = 1 := nonsing_inv_mul _ h0
  have h2 : G⁻¹ * G = 1 := nonsing_inv_mul _ hG
  have e : (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ)) = G⁻¹ - K := by
    rw [hK]
    abel
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one, h1,
    Matrix.one_mul]

/-- `|G⁰_xx − G_xx| ≤ v' ∑_w |G⁰_xw| y⁰_w |G_wx|`. -/
private theorem wide_diff_le (G : Matrix (Site l) (Site l) ℂ) (hG : IsUnit G.det) {v' : ℝ}
    (hv' : 0 ≤ v') {y0 : Site l → ℝ} (hy0 : ∀ w, 0 ≤ y0 w)
    (h0 : IsUnit (G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ))).det)
    (x : Site l) :
    ‖(G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ)))⁻¹ x x - G x x‖ ≤
      v' * ∑ w, ‖(G⁻¹ - (Complex.I * v') • diagonal (fun w => ((y0 w : ℝ) : ℂ)))⁻¹ x w‖ *
        y0 w * ‖G w x‖ := by
  have h := congrFun (congrFun (wide_resolvent G hG v' y0 h0) x) x
  rw [Matrix.sub_apply] at h
  rw [h, Matrix.mul_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => le_of_eq ?_)
  simp only [Matrix.mul_smul, Matrix.smul_apply, mul_diagonal, smul_eq_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv', abs_of_nonneg (hy0 w)]
  ring

/-- `X ≤ Y√Z` from `X² ≤ Y²Z`, `X, Y ≥ 0`. -/
private theorem wide_le_of_sq {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2 * Z) :
    X ≤ Y * Real.sqrt Z := by
  calc X = Real.sqrt (X ^ 2) := (Real.sqrt_sq hX).symm
    _ ≤ Real.sqrt (Y ^ 2 * Z) := Real.sqrt_le_sqrt h
    _ = Y * Real.sqrt Z := by rw [Real.sqrt_mul (sq_nonneg Y), Real.sqrt_sq hY]

/-- Weighted Cauchy–Schwarz: `(∑ a_w y_w b_w)² ≤ (∑ y_w a_w²)(∑ y_w b_w²)` for `y ≥ 0`. -/
private theorem wide_cs (a b y : Site l → ℝ) (hy : ∀ w, 0 ≤ y w) :
    (∑ w, a w * y w * b w) ^ 2 ≤ (∑ w, y w * a w ^ 2) * ∑ w, y w * b w ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun w => Real.sqrt (y w) * a w)
    (fun w => Real.sqrt (y w) * b w)
  have e1 : ∀ w, Real.sqrt (y w) * a w * (Real.sqrt (y w) * b w) = a w * y w * b w := fun w => by
    have := Real.mul_self_sqrt (hy w)
    linear_combination a w * b w * this
  have e2 : ∀ w (c : ℝ), (Real.sqrt (y w) * c) ^ 2 = y w * c ^ 2 := fun w c => by
    rw [mul_pow, Real.sq_sqrt (hy w)]
  simp only [e1, e2] at h
  exact h

/-- `C_λ = RG_{v'}R` with `R = diag(√(βy))`. -/
private theorem wide_C_eq (d : RespData l) (hβ : 0 ≤ d.β) (v' : ℝ) :
    wideC d v' = diagonal (fun a => ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ)) * wideG d v' *
      diagonal (fun a => ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ)) := by
  ext a b
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  simp only [wideC, of_apply, mul_diagonal, diagonal_mul, Real.sqrt_mul hβ, Complex.ofReal_mul]
  rw [← hs]
  ring

/-! ### The widened resolvent along a branch -/

/-- Along a curve, the jet of `(A + diag w)⁻¹` from the jet of `w`. -/
private theorem wide_jet_inv (A : Matrix (Site l) (Site l) ℂ) {w : ℝ → Site l → ℂ}
    {w₁ w₂ : Site l → ℂ} (hw : ∀ x, Jet2 (fun t => w t x) (w₁ x) (w₂ x))
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (A + diagonal (w t)).det) (a b : Site l) :
    Jet2 (fun t => (A + diagonal (w t))⁻¹ a b)
      (-∑ x, (A + diagonal (w 0))⁻¹ a x * w₁ x * (A + diagonal (w 0))⁻¹ x b)
      (2 * (∑ x, ∑ y, (A + diagonal (w 0))⁻¹ a x * w₁ x * (A + diagonal (w 0))⁻¹ x y * w₁ y *
          (A + diagonal (w 0))⁻¹ y b) +
        ∑ x, (A + diagonal (w 0))⁻¹ a x * (-w₂ x) * (A + diagonal (w 0))⁻¹ x b) := by
  choose g' hev h0 h2 using hw
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, HasDerivAt (fun t => w t x) (g' x t) t :=
    eventually_all.2 hev
  have hGd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, HasDerivAt (fun t => (A + diagonal (w t))⁻¹ a b)
      (-∑ x, (A + diagonal (w t))⁻¹ a x * g' x t * (A + diagonal (w t))⁻¹ x b) t := by
    filter_upwards [hall, hdet] with t hd hu
    intro a b
    have := wide_inv_hasDerivAt A hd hu a b
    rw [wide_mdm_apply] at this
    exact this
  have hG0 : ∀ a b, HasDerivAt (fun t => (A + diagonal (w t))⁻¹ a b)
      (-∑ x, (A + diagonal (w 0))⁻¹ a x * w₁ x * (A + diagonal (w 0))⁻¹ x b) 0 := fun a b => by
    have := hGd.self_of_nhds a b
    simp only [h0] at this
    exact this
  refine ⟨fun t => -∑ x, (A + diagonal (w t))⁻¹ a x * g' x t * (A + diagonal (w t))⁻¹ x b,
    hGd.mono fun t ht => ht a b, by simp only [h0], ?_⟩
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    ((hG0 a x).mul (h2 x)).mul (hG0 x b)).neg
  convert hs using 1
  simp only [Pi.mul_apply, h0]
  have := wide_second (A + diagonal (w 0))⁻¹ w₁ (fun x => -w₂ x) a b
  simp only [neg_neg] at this
  exact this.symm

/-- The widened pencil `G⁻¹ − iv'[y]` of a state of the branch, and its invertibility. -/
private theorem wide_K {E γ N v' : ℝ} (hγ : 0 < γ) (hv' : 0 ≤ v')
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    wideG (branchData N E γ ν p) v' =
        ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal (fun x =>
          ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x -
            Complex.I * ((v' * (ν p x).im : ℝ) : ℂ)))⁻¹ ∧
      IsUnit ((hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal (fun x =>
          ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x -
            Complex.I * ((v' * (ν p x).im : ℝ) : ℂ))).det := by
  have hroot := hν.2.2 p hp
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  set d := branchData N E γ ν p with hd
  have hdG : d.G = (fieldPencil (respHam p.1) E d.β d.ν)⁻¹ := rfl
  have hsh := wide_shift (H := respHam p.1) d hβ hroot.1 hdG v' d.y
  have heq : fieldPencil (respHam p.1) E d.β
      (fun x => d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ)) =
      (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal (fun x =>
        ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x -
          Complex.I * ((v' * (ν p x).im : ℝ) : ℂ)) := by
    rw [wide_pencil]
    refine congrArg (fun f : Site l → ℂ =>
      (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal f) (funext fun x => ?_)
    have hb : (remVar γ p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    simp only [hd, branchData, RespData.y]
    push_cast
    field_simp
    ring
  have hpos : ∀ x, 0 < (d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ)).im := fun x => by
    have hy : 0 < (d.ν x).im := hroot.2.2 x
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, RespData.y]
    have : 0 ≤ v' / d.β * (d.ν x).im := mul_nonneg (div_nonneg hv' hβ.le) hy.le
    exact lt_of_lt_of_le hy (by linarith)
  refine ⟨?_, ?_⟩
  · unfold wideG
    rw [hsh, heq]
  · rw [← heq]
    exact isUnit_iff_ne_zero.mpr (root_det_ne_zero (wide_herm p.1) hβ hpos)

/-- At `v' = 0` the widened resolvent of a state of the branch is its resolvent. -/
private theorem wide_K0 {E γ N : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : wideG (branchData N E γ ν p) 0 x x = ν p x := by
  have hroot := hν.2.2 p hp
  have hu : IsUnit (branchData N E γ ν p).G.det := isUnit_nonsing_inv_det _ hroot.1
  unfold wideG
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  rw [nonsing_inv_nonsing_inv _ hu]
  exact (hroot.2.1 x).symm

/-- The branch is `C²` at a point of `U`. -/
private theorem wide_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le
    (by exact WithTop.coe_le_coe.mpr (by norm_num))

omit [NeZero l] in
/-- Near `t = 0` the line `(Z + t e_j, s)` stays in `U`. -/
private theorem wide_line_mem {U : Set ((Site l → ℝ) × ℝ)} (hU : IsOpen U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (v : Site l → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 + t • v, p.2) ∈ U := by
  have hcc : ContinuousAt (fun t : ℝ => (p.1 + t • v, p.2)) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => (p.1 + t • v, p.2)) (𝓝 0) (𝓝 p) := by
    have := hcc.tendsto
    simpa using this
  exact ht.eventually (hU.mem_nhds hp)

omit [NeZero l] in
/-- Near `s` the states `(Z, s')` stay in `U`. -/
private theorem wide_s_mem {U : Set ((Site l → ℝ) × ℝ)} (hU : IsOpen U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U := by
  have hcc : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 := by fun_prop
  exact hcc.tendsto.eventually (hU.mem_nhds hp)

omit [NeZero l] in
/-- The jet of the coordinate `Z_x` along `Z + t e_j`. -/
private theorem wide_jet_coord (p : (Site l → ℝ) × ℝ) (e : Site l → ℝ) (x : Site l) :
    Jet2 (fun t : ℝ => ((((p.1 + t • e, p.2) : (Site l → ℝ) × ℝ).1 x : ℝ) : ℂ))
      ((e x : ℝ) : ℂ) 0 := by
  refine ⟨fun _ => ((e x : ℝ) : ℂ), Eventually.of_forall fun t => ?_, rfl, hasDerivAt_const _ _⟩
  have h1 : HasDerivAt (fun t : ℝ => p.1 x + t * e x) (e x) t := by
    simpa using ((hasDerivAt_id t).mul_const (e x)).const_add (p.1 x)
  simpa using h1.ofReal_comp

/-- The jet of the widened pencil diagonal along `Z_j`. -/
private theorem wide_jet_w {E γ v' : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (j x : Site l) :
    Jet2 (fun t : ℝ => ((((p.1 + t • Pi.single j (1 : ℝ), p.2) : (Site l → ℝ) × ℝ).1 x : ℝ) : ℂ) -
        (remVar γ (p.1 + t • Pi.single j (1 : ℝ), p.2).2 : ℂ) *
          ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x -
        Complex.I * ((v' * (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x).im : ℝ) : ℂ))
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1) -
        Complex.I * ((v' * (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)).im : ℝ) : ℂ))
      (0 - (remVar γ p.2 : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1) -
        Complex.I * ((v' * (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
          (fun _ => Pi.single j 1)).im : ℝ) : ℂ)) := by
  have hsl : ContDiffAt ℝ 2 (fun Z => ν (Z, p.2) x) p.1 :=
    (wide_smooth hν hp x).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hn := wide_jet_line hsl (Pi.single j (1 : ℝ))
  have h1 := wide_jet_const_mul (remVar γ p.2 : ℂ) hn
  have h2 := wide_jet_const_mul Complex.I (wide_jet_ofReal (wide_jet_const_mul v' (wide_jet_im hn)))
  have h3 := wide_jet_add (wide_jet_add (wide_jet_coord p (Pi.single j 1) x)
    (wide_jet_const_mul (-1 : ℂ) h1)) (wide_jet_const_mul (-1 : ℂ) h2)
  refine wide_jet_val (wide_jet_congr h3 (Eventually.of_forall fun t => ?_)) ?_ ?_
  · beta_reduce
    ring
  · ring
  · ring

/-- At `v' = 0` the widened resolvent is the resolvent, `wideG d 0 = G`. -/
private theorem wide_G0 (d : RespData l) (hG : IsUnit d.G.det) : wideG d 0 = d.G := by
  unfold wideG
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  exact nonsing_inv_nonsing_inv _ hG

/-- Along `Z_j`, the jet of the widened resolvent of the branch. -/
private theorem wide_jet_wG {E γ N v' : ℝ} (hγ : 0 < γ) (hv' : 0 ≤ v')
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (j a b : Site l) :
    Jet2 (fun t : ℝ => wideG (branchData N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)) v' a b)
      (-∑ x, wideG (branchData N E γ ν p) v' a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
          (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1) -
          Complex.I * ((v' * (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)).im : ℝ) : ℂ)) *
        wideG (branchData N E γ ν p) v' x b)
      (2 * (∑ x, ∑ y, wideG (branchData N E γ ν p) v' a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1) -
            Complex.I * ((v' * (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)).im : ℝ) :
              ℂ)) *
          wideG (branchData N E γ ν p) v' x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single j 1) -
            Complex.I * ((v' * (fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single j 1)).im : ℝ) :
              ℂ)) *
          wideG (branchData N E γ ν p) v' y b) +
        ∑ x, wideG (branchData N E γ ν p) v' a x *
          ((remVar γ p.2 : ℂ) *
              iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1) +
            Complex.I * ((v' * (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
              (fun _ => Pi.single j 1)).im : ℝ) : ℂ)) *
          wideG (branchData N E γ ν p) v' x b) := by
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x =>
    ((((p.1 + t • Pi.single j (1 : ℝ), p.2) : (Site l → ℝ) × ℝ).1 x : ℝ) : ℂ) -
      (remVar γ (p.1 + t • Pi.single j (1 : ℝ), p.2).2 : ℂ) *
        ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x -
      Complex.I * ((v' * (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x).im : ℝ) : ℂ) with hw
  have hmem := wide_line_mem hν.1 hp (Pi.single j (1 : ℝ))
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (A + diagonal (w t)).det :=
    hmem.mono fun t ht => (wide_K (N := N) hγ hv' hν ht).2
  have hJ := wide_jet_inv A (w := w) (fun x => wide_jet_w (v' := v') hν hp j x) hdet a b
  have hw0 : (A + diagonal (w 0))⁻¹ = wideG (branchData N E γ ν p) v' := by
    rw [(wide_K (N := N) hγ hv' hν hp).1]
    simp only [hw, zero_smul, add_zero, Prod.mk.eta]
    rfl
  rw [hw0] at hJ
  have he : (fun t => (A + diagonal (w t))⁻¹ a b) =ᶠ[𝓝 0]
      fun t => wideG (branchData N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)) v' a b :=
    hmem.mono fun t ht => by beta_reduce; rw [(wide_K (N := N) hγ hv' hν ht).1]
  refine wide_jet_val (wide_jet_congr hJ he) rfl ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Along `s`, the derivative of the widened resolvent of the branch. -/
private theorem wide_s_wG {E γ N v' : ℝ} (hγ : 0 < γ) (hv' : 0 ≤ v')
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (a b : Site l) :
    HasDerivAt (fun s => wideG (branchData N E γ ν (p.1, s)) v' a b)
      (-∑ x, wideG (branchData N E γ ν p) v' a x *
        ((remVar γ p.2 : ℂ) * ν p x - (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2 -
          Complex.I * ((v' * (deriv (fun s => ν (p.1, s) x) p.2).im : ℝ) : ℂ)) *
        wideG (branchData N E γ ν p) v' x b) p.2 := by
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun s x => ((p.1 x : ℝ) : ℂ) - (remVar γ s : ℂ) * ν (p.1, s) x -
    Complex.I * ((v' * (ν (p.1, s) x).im : ℝ) : ℂ) with hw
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]
      ring
  have hns : ∀ x, HasDerivAt (fun s => ν (p.1, s) x) (deriv (fun s => ν (p.1, s) x) p.2) p.2 :=
    fun x => by
      have h := (wide_smooth hν hp x).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
      exact (h.differentiableAt (by norm_num)).hasDerivAt
  have hwd : ∀ x, HasDerivAt (fun s => w s x) ((remVar γ p.2 : ℂ) * ν p x -
      (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2 -
      Complex.I * ((v' * (deriv (fun s => ν (p.1, s) x) p.2).im : ℝ) : ℂ)) p.2 := fun x => by
    have him : HasDerivAt (fun s => ((v' * (ν (p.1, s) x).im : ℝ) : ℂ))
        ((v' * (deriv (fun s => ν (p.1, s) x) p.2).im : ℝ) : ℂ) p.2 :=
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 (hns x)).const_mul v').ofReal_comp
    have := ((hr.ofReal_comp.mul (hns x)).const_sub ((p.1 x : ℝ) : ℂ)).sub (him.const_mul Complex.I)
    convert this using 1
    simp only [Prod.mk.eta]
    push_cast
    ring
  have hdet : IsUnit (A + diagonal (w p.2)).det := (wide_K (N := N) hγ hv' hν hp).2
  have hG := wide_inv_hasDerivAt A hwd hdet a b
  rw [wide_mdm_apply] at hG
  have hw0 : (A + diagonal (w p.2))⁻¹ = wideG (branchData N E γ ν p) v' :=
    (wide_K (N := N) hγ hv' hν hp).1.symm
  rw [hw0] at hG
  have he : (fun s => (A + diagonal (w s))⁻¹ a b) =ᶠ[𝓝 p.2]
      fun s => wideG (branchData N E γ ν (p.1, s)) v' a b :=
    (wide_s_mem hν.1 hp).mono fun s hs => by beta_reduce; rw [(wide_K (N := N) hγ hv' hν hs).1]
  exact hG.congr_of_eventuallyEq he.symm

section WideSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the widened resolvent are `C²` along the branch. -/
private theorem wide_wG_smooth {E γ N v' : ℝ} (hγ : 0 < γ) (hv' : 0 ≤ v')
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => wideG (branchData N E γ ν p') v' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x - Complex.I * ((v' * (ν p' x).im : ℝ) : ℂ) with hw
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    have h3 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((v' * (ν p' x).im : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p (wide_smooth hν hp x)))
    exact (h1.sub (h2.mul (wide_smooth hν hp x))).sub (contDiffAt_const.mul h3)
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (wide_K (N := N) hγ hv' hν hp).2
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  refine hc.congr_of_eventuallyEq (Filter.eventually_of_mem (hν.1.mem_nhds hp) fun p' hp' => ?_)
  simp only [Function.comp_apply]
  rw [(wide_K (N := N) hγ hv' hν hp').1]
  simp [D, w, A, nonsing_inv_eq_ringInverse]
  rfl

end WideSmooth

/-- The differentiated root equations of the branch at `p`: along `Z_j` to second order, and
along `s`. -/
private theorem wide_root_eqs {E γ N : ℝ} (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ j a, fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single j 1) =
      -∑ x, (branchData N E γ ν p).G a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
          ((branchData N E γ ν p).β : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)) *
        (branchData N E γ ν p).G x a) ∧
    (∀ j a, iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1 (fun _ => Pi.single j 1) =
      2 * (∑ x, ∑ y, (branchData N E γ ν p).G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            ((branchData N E γ ν p).β : ℂ) *
              fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)) *
          (branchData N E γ ν p).G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            ((branchData N E γ ν p).β : ℂ) *
              fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single j 1)) *
          (branchData N E γ ν p).G y a) +
        ∑ x, (branchData N E γ ν p).G a x * (((branchData N E γ ν p).β : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) *
          (branchData N E γ ν p).G x a) ∧
    ∀ a, deriv (fun s => ν (p.1, s) a) p.2 =
      -∑ x, (branchData N E γ ν p).G a x * (((branchData N E γ ν p).β : ℂ) *
        (branchData N E γ ν p).ν x - ((branchData N E γ ν p).β : ℂ) *
          deriv (fun s => ν (p.1, s) x) p.2) * (branchData N E γ ν p).G x a := by
  have hroot := hν.2.2 p hp
  have hG0 := wide_G0 (branchData N E γ ν p) (isUnit_nonsing_inv_det _ hroot.1)
  have hZ : ∀ j a, _ := fun j a => by
    have hJ := wide_jet_wG (N := N) (v' := 0) hγ le_rfl hν hp j a a
    have he : (fun t : ℝ => wideG (branchData N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)) 0 a a)
        =ᶠ[𝓝 0] fun t => ν (p.1 + t • Pi.single j (1 : ℝ), p.2) a :=
      (wide_line_mem hν.1 hp _).mono fun t ht => wide_K0 hν ht a
    have hsl : ContDiffAt ℝ 2 (fun Z => ν (Z, p.2) a) p.1 :=
      (wide_smooth hν hp a).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    exact wide_jet_unique (wide_jet_congr hJ he) (wide_jet_line hsl (Pi.single j (1 : ℝ)))
  refine ⟨fun j a => ?_, fun j a => ?_, fun a => ?_⟩
  · rw [← (hZ j a).1, hG0]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, sub_zero]
    rfl
  · rw [← (hZ j a).2, hG0]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, sub_zero, add_zero]
    rfl
  · have hS := wide_s_wG (N := N) (v' := 0) hγ le_rfl hν hp a a
    have he : (fun s => wideG (branchData N E γ ν (p.1, s)) 0 a a) =ᶠ[𝓝 p.2]
        fun s => ν (p.1, s) a :=
      (wide_s_mem hν.1 hp).mono fun s hs => wide_K0 hν hs a
    have hns : HasDerivAt (fun s => ν (p.1, s) a) (deriv (fun s => ν (p.1, s) a) p.2) p.2 := by
      have h := (wide_smooth hν hp a).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
      exact (h.differentiableAt (by norm_num)).hasDerivAt
    rw [(hS.congr_of_eventuallyEq he.symm).unique hns |>.symm, hG0]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, sub_zero]
    rfl

/-! ### Algebra of the widened response -/

/-- Conjugating `G_{v'}[f]G_{v'}` by `R = diag(√(βy))`: `R G_{v'}[f]G_{v'} R = C_λ[f/(βy)]C_λ`. -/
private theorem wide_E1 (d : RespData l) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (v' : ℝ)
    (f : Site l → ℂ) (a b : Site l) :
    ((Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) : ℝ) : ℂ) *
        ∑ x, wideG d v' a x * f x * wideG d v' x b =
      ∑ x, wideC d v' a x * (f x / ((d.β : ℂ) * (d.y x : ℂ))) * wideC d v' x b := by
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy x).ne'
  simp only [wideC, of_apply, Real.sqrt_mul hβ.le, Complex.ofReal_mul]
  field_simp
  rw [← hσ x, ← hs]
  ring

/-- The second-order term: with `W = √β y D`,
`R (β G_{v'}[W]G_{v'}[W]G_{v'}) R = ∑ C_λ C_λ C_λ D D`. -/
private theorem wide_E2 (d : RespData l) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (v' : ℝ)
    (W D : Site l → ℂ) (hW : ∀ x, W x = (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * D x) (a b : Site l) :
    ((Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) : ℝ) : ℂ) * ((d.β : ℂ) *
        ∑ x, ∑ y, wideG d v' a x * W x * wideG d v' x y * W y * wideG d v' y b) =
      ∑ x, ∑ y, wideC d v' a x * wideC d v' x y * wideC d v' y b * (D x * D y) := by
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : ∀ x, (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [wideC, of_apply, Real.sqrt_mul hβ.le, Complex.ofReal_mul, hW]
  rw [← hσ x, ← hσ y, ← hs]
  ring

/-- The entries of `C_λ𝓑_λC_λ`. -/
private theorem wide_CBCw (d : RespData l) (v' : ℝ) (a b : Site l) :
    (wideC d v' * wideB d v' * wideC d v') a b = ∑ j, ∑ x, ∑ y,
      wideC d v' a x * wideC d v' x y * wideC d v' y b *
        (wideU d v' j x * wideU d v' j y - d.Zdir j x * wideU d v' j y -
          wideU d v' j x * d.Zdir j y) := by
  have hB : ∀ x y, wideB d v' x y = ∑ j, (wideU d v' j x * wideC d v' x y * wideU d v' j y -
      d.Zdir j x * wideC d v' x y * wideU d v' j y -
      wideU d v' j x * wideC d v' x y * d.Zdir j y) := fun x y => by
    simp only [wideB, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, hB, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ x, ∑ y, ∑ j, wideC d v' a x * (wideU d v' j x * wideC d v' x y * wideU d v' j y -
        d.Zdir j x * wideC d v' x y * wideU d v' j y -
        wideU d v' j x * wideC d v' x y * d.Zdir j y) * wideC d v' y b := Finset.sum_comm
    _ = ∑ x, ∑ j, ∑ y, wideC d v' a x * (wideU d v' j x * wideC d v' x y * wideU d v' j y -
        d.Zdir j x * wideC d v' x y * wideU d v' j y -
        wideU d v' j x * wideC d v' x y * d.Zdir j y) * wideC d v' y b :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

/-- The pure-square term: `∑_j ∑ C_λ C_λ C_λ Z(j) Z(j) = ∑_x C_λ(·,x)(G_{v'}(x,x)/y_x)C_λ(x,·)`. -/
private theorem wide_ZZw (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (v' : ℝ) (a b : Site l) :
    ∑ j, ∑ x, ∑ y, wideC d v' a x * wideC d v' x y * wideC d v' y b * (d.Zdir j x * d.Zdir j y) =
      ∑ x, wideC d v' a x * (wideG d v' x x / (d.y x : ℂ)) * wideC d v' x b := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hZ0 : ∀ x, x ≠ j → d.Zdir j x = 0 := fun x h => by simp [RespData.Zdir, h]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [hZ0 x hx]) (by simp)]
  rw [Finset.sum_eq_single j (fun y _ hy => by simp [hZ0 y hy]) (by simp)]
  have hZj := wide_e_Zdir d hm hβ hy j j
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one] at hZj
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hσ : (Real.sqrt (d.y j) : ℂ) * (Real.sqrt (d.y j) : ℂ) = (d.y j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy j).le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyj : (d.y j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy j).ne'
  have hCjj : wideC d v' j j = (d.β : ℂ) * (d.y j : ℂ) * wideG d v' j j := by
    simp only [wideC, of_apply]
    rw [← hσ]
    ring
  rw [hCjj]
  have hZ2 : d.Zdir j j * d.Zdir j j = 1 / ((d.β : ℂ) * (d.y j : ℂ) ^ 2) := by
    have h3 : (d.β : ℂ) * ((d.β : ℂ) * (d.y j : ℂ) ^ 2 * (d.Zdir j j * d.Zdir j j)) =
        (d.β : ℂ) * 1 := by
      linear_combination (-((Real.sqrt d.β : ℂ) + (d.β : ℂ) * (d.y j : ℂ) * d.Zdir j j)) * hZj + hs
    have h4 := mul_left_cancel₀ hb h3
    field_simp
    linear_combination h4
  rw [hZ2]
  field_simp

/-- The first variation of the widened pencil in the direction `j`:
`e_j − βn − iv' Im n = √β y (Z(j) − U(j))` when `√β n = y u(j)`. -/
private theorem wide_P1 (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (v' : ℝ) (j : Site l) {n : Site l → ℂ}
    (hu : ∀ a, (Real.sqrt d.β : ℂ) * n a = (d.y a : ℂ) * d.u j a) (x : Site l) :
    (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x -
        Complex.I * ((v' * (n x).im : ℝ) : ℂ) =
      (Real.sqrt d.β : ℂ) * (d.y x : ℂ) * (d.Zdir j x - wideU d v' j x) := by
  have he := wide_e_Zdir d hm hβ hy j x
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hs0 : (Real.sqrt d.β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  have him : Real.sqrt d.β * (n x).im = d.y x * (d.u j x).im := by
    have := congrArg Complex.im (hu x)
    simpa only [Complex.im_ofReal_mul] using this
  have himc : (Real.sqrt d.β : ℂ) * ((n x).im : ℂ) = (d.y x : ℂ) * ((d.u j x).im : ℂ) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) him
  obtain ⟨t, rfl⟩ : ∃ t, v' = d.β * t := ⟨v' / d.β, by field_simp⟩
  have hlam : wideLam d (d.β * t) - 1 = t := by
    simp only [wideLam]
    field_simp
    ring
  refine mul_left_cancel₀ hs0 ?_
  simp only [wideU, hlam]
  push_cast
  linear_combination he - (d.β : ℂ) * hu x - Complex.I * (d.β : ℂ) * (t : ℂ) * himc +
    ((d.y x : ℂ) * Complex.I * (t : ℂ) * ((d.u j x).im : ℂ)) * hs -
    ((d.y x : ℂ) * (d.Zdir j x - d.u j x)) * hs

/-- The diagonal of the drift: `(−W_s + (β/2)∑_j V_j)/(βy) + G_{v'}(x,x)/y_x = z_x +
v_x + i(λ − 1)Im v_x` when `n_s + (β/2)∑_j n₂(j) = y v`. -/
private theorem wide_P2 (d : RespData l) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a) (v' : ℝ)
    {n₂ : Site l → Site l → ℂ} {ns : Site l → ℂ}
    (hL : ∀ a, ns a + ((d.β / 2 : ℝ) : ℂ) * ∑ j, n₂ j a = (d.y a : ℂ) * d.v a) (x : Site l) :
    (-((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x - Complex.I * ((v' * (ns x).im : ℝ) : ℂ)) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ j, ((d.β : ℂ) * n₂ j x +
          Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ))) / ((d.β : ℂ) * (d.y x : ℂ)) +
      wideG d v' x x / (d.y x : ℂ) =
    wideZ d v' x + (d.v x + Complex.I * ((wideLam d v' - 1) * (d.v x).im : ℝ)) := by
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hyx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy x).ne'
  have hLx := hL x
  have him : (ns x).im + d.β / 2 * ∑ j, (n₂ j x).im = d.y x * (d.v x).im := by
    have := congrArg Complex.im hLx
    simpa only [Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum] using this
  have himc : ((ns x).im : ℂ) + ((d.β / 2 : ℝ) : ℂ) * ∑ j, ((n₂ j x).im : ℂ) =
      (d.y x : ℂ) * ((d.v x).im : ℂ) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) him
  have hsum : ∑ j, ((d.β : ℂ) * n₂ j x + Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ)) =
      (d.β : ℂ) * (∑ j, n₂ j x) + Complex.I * (v' : ℂ) * ∑ j, ((n₂ j x).im : ℂ) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : -((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x - Complex.I * ((v' * (ns x).im : ℝ) : ℂ)) +
      ((d.β / 2 : ℝ) : ℂ) * ((d.β : ℂ) * (∑ j, n₂ j x) +
        Complex.I * (v' : ℂ) * ∑ j, ((n₂ j x).im : ℂ)) =
      -((d.β : ℂ) * d.ν x) + (d.β : ℂ) * ((d.y x : ℂ) * d.v x) +
        Complex.I * (v' : ℂ) * ((d.y x : ℂ) * ((d.v x).im : ℂ)) := by
    push_cast at hLx himc ⊢
    linear_combination (d.β : ℂ) * hLx + Complex.I * (v' : ℂ) * himc
  rw [hsum, key]
  simp only [wideZ, wideLam]
  push_cast
  field_simp
  ring

/-- The noise of `G_{v'}` in `C_λ`-form: `R √β (−G_{v'}[W]G_{v'}) R = −C_λ[Z(j) − U(j)]C_λ`. -/
private theorem wide_alg_noise (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (v' : ℝ) (j : Site l) {n : Site l → ℂ}
    (h1 : ∀ a, n a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n x) * d.G x a)
    (a b : Site l) :
    ((Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) : ℝ) : ℂ) * ((Real.sqrt d.β : ℂ) *
      -∑ x, wideG d v' a x * ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
        (d.β : ℂ) * n x - Complex.I * ((v' * (n x).im : ℝ) : ℂ)) * wideG d v' x b) =
      -(wideC d v' * diagonal (d.Zdir j - wideU d v' j) * wideC d v') a b := by
  have hu := wide_alg_u d hm hβ hy hsym hdet j h1
  have hW := wide_P1 d hm hβ hy v' j hu
  have hs : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hsum : ∀ x, wideG d v' a x * ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
      (d.β : ℂ) * n x - Complex.I * ((v' * (n x).im : ℝ) : ℂ)) * wideG d v' x b =
      wideG d v' a x * ((Real.sqrt d.β : ℂ) * (d.y x : ℂ) *
        (d.Zdir j - wideU d v' j) x) * wideG d v' x b := fun x => by
    rw [hW x, Pi.sub_apply]
  rw [Finset.sum_congr rfl fun x _ => hsum x]
  rw [wide_mdm_apply, mul_neg, mul_neg, mul_left_comm, wide_E1 d hβ hy v', Finset.mul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
  have hx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy x).ne'
  have key : (Real.sqrt d.β : ℂ) * ((Real.sqrt d.β : ℂ) * (d.y x : ℂ) *
      (d.Zdir j - wideU d v' j) x / ((d.β : ℂ) * (d.y x : ℂ))) = (d.Zdir j - wideU d v' j) x := by
    rw [mul_div_assoc', ← mul_assoc, ← mul_assoc, hs]
    field_simp
  calc (Real.sqrt d.β : ℂ) * (wideC d v' a x * ((Real.sqrt d.β : ℂ) * (d.y x : ℂ) *
        (d.Zdir j - wideU d v' j) x / ((d.β : ℂ) * (d.y x : ℂ))) * wideC d v' x b) =
      wideC d v' a x * ((Real.sqrt d.β : ℂ) * ((Real.sqrt d.β : ℂ) * (d.y x : ℂ) *
        (d.Zdir j - wideU d v' j) x / ((d.β : ℂ) * (d.y x : ℂ)))) * wideC d v' x b := by ring
    _ = _ := by rw [key]

/-- The drift of `G_{v'}` in `C_λ`-form:
`R(∂_sG_{v'} + (β/2)∑_j ∂²_jG_{v'})R = C_λV_λC_λ`. -/
private theorem wide_alg_drift (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hsym : ∀ a b, d.G b a = d.G a b) (hdet : IsUnit (1 - d.Qd).det)
    (hGν : ∀ a, d.G a a = d.ν a) (v' : ℝ) {n₁ n₂ : Site l → Site l → ℂ} {ns : Site l → ℂ}
    (h1 : ∀ j a, n₁ j a = -∑ x, d.G a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x a)
    (h2 : ∀ j a, n₂ j a = 2 * (∑ x, ∑ y, d.G a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x) * d.G x y *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y) * d.G y a) +
      ∑ x, d.G a x * ((d.β : ℂ) * n₂ j x) * d.G x a)
    (hs : ∀ a, ns a = -∑ x, d.G a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x) * d.G x a)
    (a b : Site l) :
    ((Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) : ℝ) : ℂ) *
      (-(∑ x, wideG d v' a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x -
          Complex.I * ((v' * (ns x).im : ℝ) : ℂ)) * wideG d v' x b) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ j, (2 * (∑ x, ∑ y, wideG d v' a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x -
            Complex.I * ((v' * (n₁ j x).im : ℝ) : ℂ)) * wideG d v' x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y -
            Complex.I * ((v' * (n₁ j y).im : ℝ) : ℂ)) * wideG d v' y b) +
          ∑ x, wideG d v' a x * ((d.β : ℂ) * n₂ j x +
            Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ)) * wideG d v' x b)) =
      (wideC d v' * wideV d v' * wideC d v') a b := by
  have hv := wide_alg_v d hm hβ hy hsym hdet hGν h1 h2 hs
  have hW := fun j => wide_P1 d hm hβ hy v' j (wide_alg_u d hm hβ hy hsym hdet j (h1 j))
  set s := ((Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y b) : ℝ) : ℂ) with hsdef
  set F : Site l → ℂ := fun x => -((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x -
      Complex.I * ((v' * (ns x).im : ℝ) : ℂ)) + ((d.β / 2 : ℝ) : ℂ) * ∑ j, ((d.β : ℂ) * n₂ j x +
        Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ)) with hF
  -- the left side as a first-order and a second-order part
  have hL : -(∑ x, wideG d v' a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x -
          Complex.I * ((v' * (ns x).im : ℝ) : ℂ)) * wideG d v' x b) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ j, (2 * (∑ x, ∑ y, wideG d v' a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x -
            Complex.I * ((v' * (n₁ j x).im : ℝ) : ℂ)) * wideG d v' x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y -
            Complex.I * ((v' * (n₁ j y).im : ℝ) : ℂ)) * wideG d v' y b) +
          ∑ x, wideG d v' a x * ((d.β : ℂ) * n₂ j x +
            Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ)) * wideG d v' x b) =
      (∑ x, wideG d v' a x * F x * wideG d v' x b) +
        ∑ j, (d.β : ℂ) * ∑ x, ∑ y, wideG d v' a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x -
            Complex.I * ((v' * (n₁ j x).im : ℝ) : ℂ)) * wideG d v' x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y -
            Complex.I * ((v' * (n₁ j y).im : ℝ) : ℂ)) * wideG d v' y b := by
    have e1 : ∑ j, ∑ x, wideG d v' a x * ((d.β : ℂ) * n₂ j x +
        Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ)) * wideG d v' x b =
        ∑ x, wideG d v' a x * (∑ j, ((d.β : ℂ) * n₂ j x +
          Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ))) * wideG d v' x b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : ∑ x, wideG d v' a x * F x * wideG d v' x b =
        -(∑ x, wideG d v' a x * ((d.β : ℂ) * d.ν x - (d.β : ℂ) * ns x -
          Complex.I * ((v' * (ns x).im : ℝ) : ℂ)) * wideG d v' x b) +
        ((d.β / 2 : ℝ) : ℂ) * ∑ x, wideG d v' a x * (∑ j, ((d.β : ℂ) * n₂ j x +
          Complex.I * ((v' * (n₂ j x).im : ℝ) : ℂ))) * wideG d v' x b := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hF]
      ring
    have hc : ((d.β / 2 : ℝ) : ℂ) * 2 = (d.β : ℂ) := by push_cast; ring
    rw [e2, ← e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination (∑ j, ∑ x, ∑ y, wideG d v' a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x -
            Complex.I * ((v' * (n₁ j x).im : ℝ) : ℂ)) * wideG d v' x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y -
            Complex.I * ((v' * (n₁ j y).im : ℝ) : ℂ)) * wideG d v' y b) * hc
  rw [hL, mul_add, wide_E1 d hβ hy v', Finset.mul_sum]
  have hE2 : ∀ j, s * ((d.β : ℂ) * ∑ x, ∑ y, wideG d v' a x *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) - (d.β : ℂ) * n₁ j x -
        Complex.I * ((v' * (n₁ j x).im : ℝ) : ℂ)) * wideG d v' x y *
      ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) - (d.β : ℂ) * n₁ j y -
        Complex.I * ((v' * (n₁ j y).im : ℝ) : ℂ)) * wideG d v' y b) =
      ∑ x, ∑ y, wideC d v' a x * wideC d v' x y * wideC d v' y b *
        ((d.Zdir j - wideU d v' j) x * (d.Zdir j - wideU d v' j) y) := fun j => by
    have := wide_E2 d hβ hy v' (fun x => (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
      (d.β : ℂ) * n₁ j x - Complex.I * ((v' * (n₁ j x).im : ℝ) : ℂ))
      (d.Zdir j - wideU d v' j) (fun x => by rw [hW j x, Pi.sub_apply]) a b
    exact this
  rw [Finset.sum_congr rfl fun j _ => hE2 j]
  -- the right side
  have hR : (wideC d v' * wideV d v' * wideC d v') a b =
      (∑ x, wideC d v' a x * wideZ d v' x * wideC d v' x b) +
      (∑ x, wideC d v' a x * (d.v x + Complex.I * ((wideLam d v' - 1) * (d.v x).im : ℝ)) *
        wideC d v' x b) + (wideC d v' * wideB d v' * wideC d v') a b := by
    rw [wideV, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_apply,
      Matrix.add_apply, wide_mdm_apply, wide_mdm_apply]
  rw [hR, wide_CBCw]
  have hDD : ∀ j, ∑ x, ∑ y, wideC d v' a x * wideC d v' x y * wideC d v' y b *
      ((d.Zdir j - wideU d v' j) x * (d.Zdir j - wideU d v' j) y) =
      (∑ x, ∑ y, wideC d v' a x * wideC d v' x y * wideC d v' y b * (d.Zdir j x * d.Zdir j y)) +
      ∑ x, ∑ y, wideC d v' a x * wideC d v' x y * wideC d v' y b *
        (wideU d v' j x * wideU d v' j y - d.Zdir j x * wideU d v' j y -
          wideU d v' j x * d.Zdir j y) := fun j => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Pi.sub_apply]
    ring
  simp only [hDD, Finset.sum_add_distrib]
  rw [wide_ZZw d hm hβ hy v' a b]
  have hP : ∀ x, wideC d v' a x * (F x / ((d.β : ℂ) * (d.y x : ℂ))) * wideC d v' x b +
      wideC d v' a x * (wideG d v' x x / (d.y x : ℂ)) * wideC d v' x b =
      wideC d v' a x * wideZ d v' x * wideC d v' x b +
      wideC d v' a x * (d.v x + Complex.I * ((wideLam d v' - 1) * (d.v x).im : ℝ)) *
        wideC d v' x b := fun x => by
    have h : F x / ((d.β : ℂ) * (d.y x : ℂ)) + wideG d v' x x / (d.y x : ℂ) =
        wideZ d v' x + (d.v x + Complex.I * ((wideLam d v' - 1) * (d.v x).im : ℝ)) :=
      wide_P2 d hβ hy v' hv x
    calc wideC d v' a x * (F x / ((d.β : ℂ) * (d.y x : ℂ))) * wideC d v' x b +
        wideC d v' a x * (wideG d v' x x / (d.y x : ℂ)) * wideC d v' x b =
        wideC d v' a x * (F x / ((d.β : ℂ) * (d.y x : ℂ)) + wideG d v' x x / (d.y x : ℂ)) *
          wideC d v' x b := by ring
      _ = _ := by rw [h]; ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun x (_ : x ∈ Finset.univ) => hP x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linear_combination hsum

end Helpers

/-- (8.8) on a branch, at fixed `v' ≥ 0`: with the exterior factors `R` frozen,
the noise of `G_{v'}` in the direction `j` is `−C_λ[Z(j) − U(j)]C_λ` and its drift is
`C_λV_λC_λ`. -/
theorem warm_wideEq (l : ℕ) [NeZero l] (N E γ v' : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ) (hγ : 0 < γ) (hN : 0 < N)
    (hv' : 0 ≤ v') (hν : IsBranch E γ ν U) (hp : p ∈ U)
    (hdet : IsUnit (1 - (branchData N E γ ν p).Qd).det) :
    (∀ j x y, ((Real.sqrt ((branchData N E γ ν p).β * (branchData N E γ ν p).y x) *
        Real.sqrt ((branchData N E γ ν p).β * (branchData N E γ ν p).y y) : ℝ) : ℂ) *
        noiseCoef γ (fun p' => wideG (branchData N E γ ν p') v' x y) p j =
      -(wideC (branchData N E γ ν p) v' *
          diagonal ((branchData N E γ ν p).Zdir j - wideU (branchData N E γ ν p) v' j) *
          wideC (branchData N E γ ν p) v') x y) ∧
    ∀ x y, ((Real.sqrt ((branchData N E γ ν p).β * (branchData N E γ ν p).y x) *
        Real.sqrt ((branchData N E γ ν p).β * (branchData N E γ ν p).y y) : ℝ) : ℂ) *
        gen γ (fun p' => wideG (branchData N E γ ν p') v' x y) p =
      (wideC (branchData N E γ ν p) v' * wideV (branchData N E γ ν p) v' *
        wideC (branchData N E γ ν p) v') x y :=
  by
  have hroot := hν.2.2 p hp
  have hm : 0 < (branchData N E γ ν p).m := hN
  have hβ : 0 < (branchData N E γ ν p).β := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ a, 0 < (branchData N E γ ν p).y a := fun a => hroot.2.2 a
  have hsym : ∀ a b, (branchData N E γ ν p).G b a = (branchData N E γ ν p).G a b := fun a b =>
    root_resolvent_symm (wide_herm p.1) (wide_real p.1) hroot.1 a b
  have hGν : ∀ a, (branchData N E γ ν p).G a a = (branchData N E γ ν p).ν a := fun a =>
    (hroot.2.1 a).symm
  obtain ⟨h1, h2, hs⟩ := wide_root_eqs (N := N) hγ hν hp
  have hval : ∀ j x y, _ := fun j x y => by
    have hsl : ContDiffAt ℝ 2 (fun Z => wideG (branchData N E γ ν (Z, p.2)) v' x y) p.1 :=
      (wide_wG_smooth hγ hv' hν hp x y).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    exact wide_jet_unique (wide_jet_line hsl (Pi.single j (1 : ℝ)))
      (wide_jet_wG (N := N) hγ hv' hν hp j x y)
  refine ⟨fun j x y => ?_, fun x y => ?_⟩
  · rw [noiseCoef, (hval j x y).1]
    exact wide_alg_noise _ hm hβ hy hsym hdet v' j (h1 j) x y
  · rw [gen, (wide_s_wG (N := N) hγ hv' hν hp x y).deriv]
    simp only [fun j => (hval j x y).2]
    exact wide_alg_drift _ hm hβ hy hsym hdet hGν v' h1 h2 hs x y

section Bounds

variable {l : ℕ} [NeZero l]

/-- `(∑ w x)² ≤ (∑ w)(∑ w x²)` for `w ≥ 0`. -/
private theorem wide_cs_w {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = w i * x i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * x i) ^ 2 = w i * x i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2, e3] at h
  exact h

/-! ### The Ward identities at a positive root -/

/-- At a positive root of a real symmetric `H`, with no gap: `c > 0`, `C` symmetric,
`∑_b |C_ab|² = 𝔪c_a`, `|C_ab|² = 𝔪c_a|𝒬_ab|`, and `diag(c)𝒬` symmetric ((5.11)). -/
private theorem wide_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) ∧
      (∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * ‖d.Qd a b‖) ∧
      (∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a) := by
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
  have hCQ : ∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * ‖d.Qd a b‖ := fun a b => by
    have hya := hy a
    have hyb := hy b
    simp only [RespData.C, RespData.Qd, RespData.mass, of_apply, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (div_pos hyb hya)]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hya.le, Real.sq_sqrt hyb.le, ← mul_assoc d.m,
      hmh]
    field_simp
  have hQs : ∀ a b, (d.mass a : ℂ) * d.Qd a b = (d.mass b : ℂ) * d.Qd b a := fun a b => by
    have hya : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy a).ne'
    have hyb : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy b).ne'
    simp only [RespData.Qd, RespData.mass, of_apply, hGsym a b]
    push_cast
    field_simp
  exact ⟨hmass, hsym, hrow, hCQ, hQs⟩

/-- The Markov structure of `|𝒬|` at a positive root, with no gap: row sums `1`, reversibility
in `c`, and `∑_b |𝒬_ab|²/c_b ≤ J₀` ((5.10)–(5.11)). -/
private theorem wide_markov {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, ∑ b, ‖d.Qd a b‖ = 1) ∧ (∀ a b, d.mass a * ‖d.Qd a b‖ = d.mass b * ‖d.Qd b a‖) ∧
      (∀ a, ∑ b, ‖d.Qd a b‖ ^ 2 / d.mass b ≤ d.J 0) ∧ 0 ≤ d.J 0 := by
  obtain ⟨hmass, hsym, hrow, hCQ, -⟩ := wide_ward hH hHr d hm hβ hν hG
  have hrow1 : ∀ a, ∑ b, ‖d.Qd a b‖ = 1 := fun a => by
    have hpos := mul_pos hm (hmass a)
    have h := hrow a
    rw [Finset.sum_congr rfl fun b _ => hCQ a b, ← Finset.mul_sum] at h
    exact mul_left_cancel₀ hpos.ne' (h.trans (mul_one _).symm)
  have hrev : ∀ a b, d.mass a * ‖d.Qd a b‖ = d.mass b * ‖d.Qd b a‖ := fun a b => by
    have h1 := hCQ a b
    have h2 := hCQ b a
    rw [hsym] at h2
    have h3 : d.m * (d.mass a * ‖d.Qd a b‖) = d.m * (d.mass b * ‖d.Qd b a‖) := by
      rw [← mul_assoc, ← mul_assoc, ← h1, ← h2]
    exact mul_left_cancel₀ hm.ne' h3
  have hterm : ∀ a b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 = ‖d.Qd a b‖ ^ 2 / d.mass b :=
    fun a b => by
      have ha := (hmass a).ne'
      have hb := (hmass b).ne'
      have hm' := hm.ne'
      rw [RespData.D, hCQ a b, mul_zero, pow_zero, mul_one]
      field_simp
  have hJ : ∀ a, ∑ b, ‖d.Qd a b‖ ^ 2 / d.mass b ≤ d.J 0 := fun a => by
    rw [← Finset.sum_congr rfl fun b _ => hterm a b]
    exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  refine ⟨hrow1, hrev, hJ, ?_⟩
  exact (Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hmass b).le).trans (hJ 0)

/-- Minkowski's inequality in `ℓ²`. -/
private theorem wide_mink (f g : Site l → ℂ) :
    Real.sqrt (∑ a, ‖f a + g a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖f a‖ ^ 2) + Real.sqrt (∑ a, ‖g a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 g)
  simpa [EuclideanSpace.norm_eq] using h

/-- `‖M‖_{2→2} ≤ t` in square-root form. -/
private theorem wide_op_iff {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe M t ↔ ∀ x : Site l → ℂ,
      Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  have e : ∀ x : Site l → ℂ, t * Real.sqrt (∑ a, ‖x a‖ ^ 2) =
      Real.sqrt (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := fun x => by
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  simp only [e]
  constructor
  · intro h x
    exact Real.sqrt_le_sqrt (h x)
  · intro h x
    exact (Real.sqrt_le_sqrt_iff (by positivity)).mp (h x)

/-- The triangle inequality for `‖·‖_{2→2}`. -/
private theorem wide_op_add {M₁ M₂ : Matrix (Site l) (Site l) ℂ} {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁)
    (h₂ : 0 ≤ t₂) (hM₁ : OpNormLe M₁ t₁) (hM₂ : OpNormLe M₂ t₂) :
    OpNormLe (M₁ + M₂) (t₁ + t₂) := by
  rw [wide_op_iff (add_nonneg h₁ h₂)]
  rw [wide_op_iff h₁] at hM₁
  rw [wide_op_iff h₂] at hM₂
  intro x
  rw [add_mulVec]
  calc Real.sqrt (∑ a, ‖(M₁ *ᵥ x + M₂ *ᵥ x) a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖(M₁ *ᵥ x) a‖ ^ 2) + Real.sqrt (∑ a, ‖(M₂ *ᵥ x) a‖ ^ 2) :=
        wide_mink (M₁ *ᵥ x) (M₂ *ᵥ x)
    _ ≤ t₁ * Real.sqrt (∑ a, ‖x a‖ ^ 2) + t₂ * Real.sqrt (∑ a, ‖x a‖ ^ 2) :=
        add_le_add (hM₁ x) (hM₂ x)
    _ = (t₁ + t₂) * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by ring

/-- `‖−M‖ = ‖M‖`. -/
private theorem wide_op_neg {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpNormLe M t) :
    OpNormLe (-M) t := by
  intro x
  simpa [neg_mulVec] using h x

/-- Monotonicity of the bound. -/
private theorem wide_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : OpNormLe M t)
    (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe M t' := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun a _ => sq_nonneg _))

/-- A diagonal matrix has norm at most the supremum of its entries. -/
private theorem wide_op_diag {f : Site l → ℂ} {t : ℝ} (hf : ∀ a, ‖f a‖ ≤ t) :
    OpNormLe (diagonal f) t := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf a) 2) (sq_nonneg _)

/-- The Schur test with weight `w`: `∑_b k_ab w_b ≤ αw_a` and `∑_a k_ab w_a ≤ αw_b` give
`‖M‖_{2→2} ≤ α` when `|M_ab| ≤ k_ab`. -/
private theorem wide_schur {M : Matrix (Site l) (Site l) ℂ} {k : Site l → Site l → ℝ}
    {w : Site l → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ a, 0 < w a) (hk : ∀ a b, ‖M a b‖ ≤ k a b)
    (hrow : ∀ a, ∑ b, k a b * w b ≤ α * w a) (hcol : ∀ b, ∑ a, k a b * w a ≤ α * w b) :
    OpNormLe M α := by
  intro x
  have hk0 : ∀ a b, 0 ≤ k a b := fun a b => (norm_nonneg _).trans (hk a b)
  have hpt : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ α * w a * ∑ b, k a b * ‖x b‖ ^ 2 / w b := fun a => by
    have h1 : ‖(M *ᵥ x) a‖ ≤ ∑ b, (k a b * w b) * (‖x b‖ / w b) := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul, mul_assoc, mul_div_cancel₀ _ (hw b).ne']
      exact mul_le_mul_of_nonneg_right (hk a b) (norm_nonneg _)
    have h2 := wide_cs_w (fun b => k a b * w b) (fun b => ‖x b‖ / w b)
      fun b => mul_nonneg (hk0 a b) (hw b).le
    have e : ∀ b, k a b * w b * (‖x b‖ / w b) ^ 2 = k a b * ‖x b‖ ^ 2 / w b := fun b => by
      have := (hw b).ne'
      field_simp
    simp only [e] at h2
    calc ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ b, (k a b * w b) * (‖x b‖ / w b)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ b, k a b * w b) * ∑ b, k a b * ‖x b‖ ^ 2 / w b := h2
      _ ≤ α * w a * ∑ b, k a b * ‖x b‖ ^ 2 / w b :=
          mul_le_mul_of_nonneg_right (hrow a) (Finset.sum_nonneg fun b _ =>
            div_nonneg (mul_nonneg (hk0 a b) (sq_nonneg _)) (hw b).le)
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ a, α * w a * ∑ b, k a b * ‖x b‖ ^ 2 / w b :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = α * ∑ b, (‖x b‖ ^ 2 / w b) * ∑ a, k a b * w a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ α * ∑ b, (‖x b‖ ^ 2 / w b) * (α * w b) := by
        gcongr with b
        · exact div_nonneg (sq_nonneg _) (hw b).le
        · exact hcol b
    _ = α ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hw b).ne'
        field_simp

/-- `‖∑_j diag(U_j) C diag(U_j)‖ ≤ s‖C‖` when `∑_j |U_j(a)|² ≤ s`. -/
private theorem wide_op_sandwich {C : Matrix (Site l) (Site l) ℂ} {U : Site l → Site l → ℂ}
    {c s : ℝ} (hs : 0 ≤ s) (hC : OpNormLe C c) (hU : ∀ a, ∑ j, ‖U j a‖ ^ 2 ≤ s) :
    OpNormLe (∑ j, diagonal (U j) * C * diagonal (U j)) (s * c) := by
  intro x
  have happ : ∀ a, ((∑ j, diagonal (U j) * C * diagonal (U j)) *ᵥ x) a =
      ∑ j, U j a * (C *ᵥ fun b => U j b * x b) a := fun a => by
    rw [sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hx : diagonal (U j) *ᵥ x = fun b => U j b * x b := funext fun b => mulVec_diagonal _ _ _
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hx]
  have hpt : ∀ a, ‖((∑ j, diagonal (U j) * C * diagonal (U j)) *ᵥ x) a‖ ^ 2 ≤
      s * ∑ j, ‖(C *ᵥ fun b => U j b * x b) a‖ ^ 2 := fun a => by
    rw [happ]
    have h1 : ‖∑ j, U j a * (C *ᵥ fun b => U j b * x b) a‖ ≤
        ∑ j, ‖U j a‖ * ‖(C *ᵥ fun b => U j b * x b) a‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    calc _ ≤ (∑ j, ‖U j a‖ * ‖(C *ᵥ fun b => U j b * x b) a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j, ‖U j a‖ ^ 2) * ∑ j, ‖(C *ᵥ fun b => U j b * x b) a‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ s * ∑ j, ‖(C *ᵥ fun b => U j b * x b) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hU a) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  calc ∑ a, ‖((∑ j, diagonal (U j) * C * diagonal (U j)) *ᵥ x) a‖ ^ 2 ≤
      ∑ a, s * ∑ j, ‖(C *ᵥ fun b => U j b * x b) a‖ ^ 2 := Finset.sum_le_sum fun a _ => hpt a
    _ = s * ∑ j, ∑ a, ‖(C *ᵥ fun b => U j b * x b) a‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ s * ∑ j, c ^ 2 * ∑ a, ‖U j a * x a‖ ^ 2 := by
        gcongr with j
        exact hC _
    _ = s * c ^ 2 * ∑ a, ‖x a‖ ^ 2 * ∑ j, ‖U j a‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, mul_pow]
        ring
    _ ≤ s * c ^ 2 * ∑ a, ‖x a‖ ^ 2 * s := by
        gcongr with a
        exact hU a
    _ = (s * c) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- `|Re z + iλ Im z| ≤ λ|z|` for `λ ≥ 1`. -/
private theorem wide_norm_U {lam : ℝ} (hl : 1 ≤ lam) (z : ℂ) :
    ‖z + Complex.I * (((lam - 1) * z.im : ℝ) : ℂ)‖ ≤ lam * ‖z‖ := by
  have e : z + Complex.I * (((lam - 1) * z.im : ℝ) : ℂ) = ⟨z.re, lam * z.im⟩ := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [e]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only
  nlinarith [sq_nonneg z.re, sq_nonneg z.im,
    mul_nonneg (sq_nonneg z.re) (by nlinarith : (0:ℝ) ≤ lam ^ 2 - 1)]

/-- `‖C_λ‖_{2→2} ≤ 1/λ` at a positive root with no gap (§8.3.1). -/
private theorem wide_C_op {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E v' : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hv' : 0 ≤ v') (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    OpNormLe (wideC d v') (1 / wideLam d v') := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hlam0 : 0 < wideLam d v' := by
    simp only [wideLam]
    have := div_nonneg hv' hβ.le
    linarith
  set w' : Site l → ℂ := fun x => d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ) with hw'
  have hsh := wide_shift (H := H) d hβ hν.1 hG v' d.y
  have hw'im : ∀ x, (w' x).im = wideLam d v' * d.y x := fun x => by
    simp only [hw', wideLam, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, RespData.y]
    ring
  have hdet' : IsUnit (fieldPencil H E d.β w').det :=
    isUnit_iff_ne_zero.mpr (root_det_ne_zero hH hβ fun x => by
      rw [hw'im]; exact mul_pos hlam0 (hy x))
  have hG' : wideG d v' = (fieldPencil H E d.β w')⁻¹ := by
    unfold wideG
    rw [hsh]
  set dd : Site l → ℂ := fun z => (E : ℂ) + (d.β : ℂ) * w' z with hdd
  have hKG : (H - diagonal dd) * wideG d v' = 1 := by
    rw [hG', hdd, ← root_pencil_eq]
    exact mul_nonsing_inv _ hdet'
  set R : Matrix (Site l) (Site l) ℂ := diagonal (fun a => ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ))
    with hR
  intro x
  set φ := wideG d v' *ᵥ (R *ᵥ x) with hφ
  have hCx : wideC d v' *ᵥ x = R *ᵥ φ := by
    rw [wide_C_eq d hβ.le, hφ, ← mulVec_mulVec, ← mulVec_mulVec]
  have hKφ : (H - diagonal dd) *ᵥ φ = R *ᵥ x := by
    rw [hφ, mulVec_mulVec, hKG, one_mulVec]
  -- the imaginary part of `⟨φ, Kφ⟩`
  have him := congrArg (fun t => (star φ ⬝ᵥ t).im) hKφ
  have hHv : (star φ ⬝ᵥ H *ᵥ φ).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH φ
  simp only [sub_mulVec, dotProduct_sub, Complex.sub_im, hHv, zero_sub] at him
  have hdv : (star φ ⬝ᵥ (diagonal dd *ᵥ φ)).im =
      ∑ i, wideLam d v' * (d.β * d.y i * ‖φ i‖ ^ 2) := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (dd i).im = d.β * (wideLam d v' * d.y i) := by
      simp only [hdd, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add, hw'im]
    rw [Complex.sq_norm, Complex.normSq_apply, Pi.star_apply, Complex.star_def]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, h1]
    ring
  rw [hdv] at him
  -- `Q = ∑ βy|φ|² = ‖Rφ‖²`
  set Q := ∑ i, d.β * d.y i * ‖φ i‖ ^ 2 with hQ
  have hRφ : ∀ i, ‖(R *ᵥ φ) i‖ ^ 2 = d.β * d.y i * ‖φ i‖ ^ 2 := fun i => by
    rw [hR, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (mul_pos hβ (hy i)).le]
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => by have := hy i; positivity
  set X := ∑ i, ‖x i‖ ^ 2 with hX
  -- `λQ ≤ |⟨φ, Rx⟩| ≤ √Q √X`
  have hdot : ‖star φ ⬝ᵥ (R *ᵥ x)‖ ^ 2 ≤ Q * X := by
    have h1 : ‖star φ ⬝ᵥ (R *ᵥ x)‖ ≤ ∑ i, ‖(R *ᵥ φ) i‖ * ‖x i‖ := by
      simp only [dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [hR, mulVec_diagonal, mulVec_diagonal, norm_mul, norm_mul, norm_mul, Pi.star_apply,
        norm_star]
      ring
    calc _ ≤ (∑ i, ‖(R *ᵥ φ) i‖ * ‖x i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ i, ‖(R *ᵥ φ) i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = Q * X := by simp only [hRφ, hQ, hX]
  have hlamQ : wideLam d v' * Q ≤ ‖star φ ⬝ᵥ (R *ᵥ x)‖ := by
    have e : ∑ i, wideLam d v' * (d.β * d.y i * ‖φ i‖ ^ 2) = wideLam d v' * Q := by
      rw [hQ, Finset.mul_sum]
    rw [e] at him
    have := Complex.abs_im_le_norm (star φ ⬝ᵥ (R *ᵥ x))
    linarith [neg_abs_le (star φ ⬝ᵥ (R *ᵥ x)).im]
  have hfin : wideLam d v' ^ 2 * Q ≤ X := by
    rcases hQ0.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · have h3 : (wideLam d v' * Q) ^ 2 ≤ Q * X :=
        (pow_le_pow_left₀ (by positivity) hlamQ 2).trans hdot
      nlinarith
  rw [hCx]
  simp only [hRφ]
  rw [← hQ, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

end Bounds

/-- (8.9): `‖z‖_∞ ≤ (λ − 1)√(p_*/λ)` and
`‖V_λ − diag(z)‖/λ ≤ C_*(l√ε + √(εp_*/λ) + ε)`, `p_* = max_x p_{λ,x}`. -/
theorem warm_wideBounds (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E M v' : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m →
      1 < M → 0 ≤ v' → IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      InvBound d C₀ → PolySize d M a → d.J 0 ≤ d.m →
      (∀ x, ‖wideZ d v' x‖ ≤
        (wideLam d v' - 1) * Real.sqrt ((⨆ y, wideP d v' y) / wideLam d v')) ∧
      OpNormLe (wideV d v' - diagonal (wideZ d v'))
        (wideLam d v' * Cst * ((1 + Real.log M) * Real.sqrt (d.J 0 / d.m) +
          Real.sqrt (d.J 0 / d.m * (⨆ y, wideP d v' y) / wideLam d v') + d.J 0 / d.m)) :=
  by
  obtain ⟨Ci, hCi, hinv⟩ := warm_inverse C₀ a hC₀ ha
  refine ⟨Ci + 2 * C₀, by linarith, ?_⟩
  intro l _ H E M v' d hH hHr hβ hm hM hv' hν hG hIB hPS _
  obtain ⟨hu, -, -, -, -, hvb, -⟩ := hinv l H E M d hH hHr hβ hm hM hν hG hIB hPS
  obtain ⟨hmass, -, -, -, hQsym⟩ := wide_ward hH hHr d hm hβ hν hG
  obtain ⟨-, hrev, hJ, hJ0⟩ := wide_markov hH hHr d hm hβ hν hG
  obtain ⟨hdet, hS⟩ := hIB
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hC0 : 0 < C₀ := by linarith
  set lam := wideLam d v' with hlam
  have hlam1 : 1 ≤ lam := by
    simp only [hlam, wideLam]
    have := div_nonneg hv' hβ.le
    linarith
  have hlam0 : 0 < lam := by linarith
  have hlamv : lam - 1 = v' / d.β := by simp only [hlam, wideLam]; ring
  set w' : Site l → ℂ := fun x => d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ) with hw'
  have hsh := wide_shift (H := H) d hβ hν.1 hG v' d.y
  have hw'im : ∀ x, (w' x).im = lam * d.y x := fun x => by
    simp only [hw', hlam, wideLam, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, RespData.y]
    ring
  have hdet' : IsUnit (fieldPencil H E d.β w').det :=
    isUnit_iff_ne_zero.mpr (root_det_ne_zero hH hβ fun x => by
      rw [hw'im]; exact mul_pos hlam0 (hy x))
  have hG' : wideG d v' = (fieldPencil H E d.β w')⁻¹ := by
    unfold wideG
    rw [hsh]
  have hGdet : IsUnit d.G.det := by rw [hG]; exact isUnit_nonsing_inv_det _ hν.1
  have hGν : ∀ x, d.G x x = d.ν x := fun x => by rw [hG]; exact (hν.2.1 x).symm
  set G' := wideG d v' with hG'def
  have hG'sym : ∀ a b, G' b a = G' a b := fun a b => by
    rw [hG']
    exact root_resolvent_symm hH hHr hdet' a b
  have hrowG' : ∀ x, (G' x x).im = ∑ z, d.β * lam * d.y z * ‖G' x z‖ ^ 2 := fun x => by
    rw [hG', (wide_ward_col hH hdet' x).2]
    exact Finset.sum_congr rfl fun z _ => by rw [hw'im]; ring
  have hcolG : ∀ x, ∑ z, d.y z * ‖d.G z x‖ ^ 2 = d.y x / d.β := fun x => by
    have h := (wide_ward_col hH hν.1 x).1
    rw [← hG, hGν] at h
    rw [eq_div_iff hβ.ne', Finset.sum_mul, show d.y x = (d.ν x).im from rfl, h]
    exact Finset.sum_congr rfl fun z _ => by simp only [RespData.y]; ring
  have hmm : ∀ x, d.m * d.mass x = d.β * d.y x ^ 2 := fun x => by
    simp only [RespData.mass, RespData.h]
    field_simp
  -- `p_x = Im G'_xx / y_x`
  have hp : ∀ x, wideP d v' x = (G' x x).im / d.y x := fun x => by
    have hσ : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have hC : wideC d v' x x = ((d.β * d.y x : ℝ) : ℂ) * G' x x := by
      simp only [wideC, of_apply]
      push_cast
      linear_combination (d.β : ℂ) * G' x x * hσ
    rw [wideP, hC, Complex.im_ofReal_mul, hmm]
    have := (hy x).ne'
    have := hβ.ne'
    field_simp
  have hImG' : ∀ x, 0 ≤ (G' x x).im := fun x => by
    rw [hrowG']
    exact Finset.sum_nonneg fun z _ => by have := hy z; positivity
  have hp0 : ∀ x, 0 ≤ wideP d v' x := fun x => by
    rw [hp]
    exact div_nonneg (hImG' x) (hy x).le
  set ps := ⨆ y, wideP d v' y with hps
  have hpsx : ∀ x, wideP d v' x ≤ ps := fun x =>
    le_ciSup (f := fun y => wideP d v' y) (Set.finite_range _).bddAbove x
  have hps0 : 0 ≤ ps := (hp0 0).trans (hpsx 0)
  set ε := d.J 0 / d.m with hε
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  -- the row of `G'`
  have hrowG'' : ∀ x, ∑ z, d.y z * ‖G' x z‖ ^ 2 = wideP d v' x * d.y x / (d.β * lam) :=
    fun x => by
      rw [hp, div_mul_cancel₀ _ (hy x).ne', hrowG', eq_div_iff (by positivity), Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
  refine ⟨fun x => ?_, ?_⟩
  · -- the first line of (8.9)
    have h0 : IsUnit (d.G⁻¹ - (Complex.I * v') • diagonal fun w => ((d.y w : ℝ) : ℂ)).det := by
      rw [hsh]
      exact hdet'
    have hdiff : ‖G' x x - d.ν x‖ ≤ v' * ∑ w, ‖G' x w‖ * d.y w * ‖d.G w x‖ := by
      rw [← hGν]
      exact wide_diff_le d.G hGdet hv' (fun w => (hy w).le) h0 x
    set S := ∑ w, ‖G' x w‖ * d.y w * ‖d.G w x‖ with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => by have := hy w; positivity
    have hS2 : S ^ 2 ≤ (wideP d v' x * d.y x / (d.β * lam)) * (d.y x / d.β) := by
      rw [← hrowG'', ← hcolG]
      exact wide_cs (fun w => ‖G' x w‖) (fun w => ‖d.G w x‖) d.y (fun w => (hy w).le)
    have hyx := hy x
    have key : v' * S ≤ (lam - 1) * d.y x * Real.sqrt (ps / lam) := by
      refine wide_le_of_sq (by positivity) (by rw [hlamv]; positivity) ?_
      rw [hlamv]
      calc (v' * S) ^ 2 = v' ^ 2 * S ^ 2 := by ring
        _ ≤ v' ^ 2 * ((wideP d v' x * d.y x / (d.β * lam)) * (d.y x / d.β)) := by gcongr
        _ ≤ v' ^ 2 * ((ps * d.y x / (d.β * lam)) * (d.y x / d.β)) := by
            gcongr
            exact hpsx x
        _ = (v' / d.β * d.y x) ^ 2 * (ps / lam) := by
            have := hβ.ne'
            have := hlam0.ne'
            field_simp
    have hz : wideZ d v' x = (G' x x - d.ν x) / (d.y x : ℂ) := rfl
    rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyx, div_le_iff₀ hyx]
    calc ‖G' x x - d.ν x‖ ≤ v' * S := hdiff
      _ ≤ (lam - 1) * d.y x * Real.sqrt (ps / lam) := key
      _ = (lam - 1) * Real.sqrt (ps / lam) * d.y x := by ring
  · -- the operator bound of (8.9)
    set SQ := d.S * d.Qd with hSQ
    have hcpos : ∀ a, 0 < d.mass a := hmass
    -- the structure of `𝒮𝒬`
    have hSQcol : ∀ a, ∑ b, d.mass b * ‖SQ b a‖ ^ 2 ≤ C₀ ^ 2 * (d.mass a ^ 2 * d.J 0) := fun a => by
      have h := hS (fun k => d.Qd k a)
      have e : ∀ b, (d.S *ᵥ fun k => d.Qd k a) b = SQ b a := fun b => by
        simp only [hSQ, mulVec, dotProduct, Matrix.mul_apply]
      simp only [e] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have e2 : ∀ b, d.mass b * ‖d.Qd b a‖ ^ 2 = d.mass a ^ 2 * (‖d.Qd a b‖ ^ 2 / d.mass b) :=
        fun b => by
          have h1 := hrev a b
          rw [mul_div_assoc', eq_div_iff (hcpos b).ne']
          linear_combination (-(d.mass b * ‖d.Qd b a‖ + d.mass a * ‖d.Qd a b‖)) * h1
      simp only [e2, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hJ a) (sq_nonneg _)
    have hSQsym : ∀ a b, d.mass a * ‖SQ a b‖ = d.mass b * ‖SQ b a‖ := fun a b => by
      set D : Matrix (Site l) (Site l) ℂ := diagonal (fun a => (d.mass a : ℂ)) with hD
      have hDQ : D * d.Qd = d.Qdᵀ * D := by
        ext a b
        simp only [hD, diagonal_mul, mul_diagonal, transpose_apply]
        rw [hQsym a b]
        ring
      have hS1 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
      have hS2 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
      have hcomm : d.S * d.Qd = d.Qd * d.S := by
        have e1 : d.S * d.Qd = d.S - 1 := by
          rw [← hS2, mul_sub, mul_one, sub_sub_cancel]
        have e2 : d.Qd * d.S = d.S - 1 := by
          rw [← hS1, sub_mul, one_mul, sub_sub_cancel]
        rw [e1, e2]
      have hT : d.Sᵀ * (1 - d.Qd)ᵀ = 1 := by rw [← transpose_mul, hS1, transpose_one]
      have hD1 : D * (1 - d.Qd) = (1 - d.Qd)ᵀ * D := by
        rw [Matrix.mul_sub, Matrix.mul_one, transpose_sub, transpose_one, Matrix.sub_mul,
          Matrix.one_mul, hDQ]
      have hDS : D * d.S = d.Sᵀ * D := by
        calc D * d.S = d.Sᵀ * (1 - d.Qd)ᵀ * D * d.S := by rw [hT, Matrix.one_mul]
          _ = d.Sᵀ * (D * (1 - d.Qd)) * d.S := by rw [hD1]; simp only [Matrix.mul_assoc]
          _ = d.Sᵀ * D * ((1 - d.Qd) * d.S) := by simp only [Matrix.mul_assoc]
          _ = d.Sᵀ * D := by rw [hS1, Matrix.mul_one]
      have hDSQ : D * SQ = SQᵀ * D := by
        calc D * SQ = D * d.S * d.Qd := by rw [hSQ, Matrix.mul_assoc]
          _ = d.Sᵀ * (D * d.Qd) := by rw [hDS, Matrix.mul_assoc]
          _ = (d.Qd * d.S)ᵀ * D := by rw [hDQ, transpose_mul, Matrix.mul_assoc]
          _ = SQᵀ * D := by rw [hSQ, hcomm]
      have h := congrFun (congrFun hDSQ a) b
      simp only [hD, diagonal_mul, mul_diagonal, transpose_apply] at h
      have h2 := congrArg norm h
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (hcpos a), abs_of_pos (hcpos b)] at h2
      linarith
    have hSQrow : ∀ b, ∑ a, ‖SQ b a‖ ^ 2 / d.mass a ≤ C₀ ^ 2 * d.J 0 := fun b => by
      have e : ∀ a, ‖SQ b a‖ ^ 2 / d.mass a = d.mass a * ‖SQ a b‖ ^ 2 / d.mass b ^ 2 :=
        fun a => by
          have h1 := hSQsym b a
          rw [div_eq_div_iff (hcpos a).ne' (pow_pos (hcpos b) 2).ne']
          linear_combination (d.mass b * ‖SQ b a‖ + d.mass a * ‖SQ a b‖) * h1
      simp only [e, ← Finset.sum_div]
      rw [div_le_iff₀ (pow_pos (hcpos b) 2)]
      linarith [hSQcol b]
    -- the structure of `C_λ`
    have hCsym : ∀ a b, wideC d v' b a = wideC d v' a b := fun a b => by
      simp only [wideC, of_apply]
      rw [← hG'def, hG'sym a b]
      ring
    have hCnorm : ∀ a b, ‖wideC d v' a b‖ ^ 2 = d.β ^ 2 * d.y a * (d.y b * ‖G' a b‖ ^ 2) :=
      fun a b => by
        simp only [wideC, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [← hG'def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
        ring
    have hCrow : ∀ a, ∑ b, ‖wideC d v' a b‖ ^ 2 = d.m * d.mass a * wideP d v' a / lam :=
      fun a => by
        simp only [hCnorm, ← Finset.mul_sum, hrowG'', hmm]
        have := hβ.ne'
        have := hlam0.ne'
        field_simp
    have hCcol : ∀ b, ∑ a, ‖wideC d v' a b‖ ^ 2 = d.m * d.mass b * wideP d v' b / lam :=
      fun b => by
        rw [← hCrow b]
        exact Finset.sum_congr rfl fun a _ => by rw [hCsym]
    -- the entries of the cross terms
    have hZn : ∀ a, ‖d.Zdir a a‖ ^ 2 = 1 / (d.m * d.mass a) := fun a => by
      have hp := mul_pos hm (hcpos a)
      simp only [RespData.Zdir, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        one_pow, Real.sq_sqrt hp.le]
    have huE : ∀ j b, d.u j b = -(SQ b j * d.Zdir j j) := fun j b => by
      simp only [RespData.u, Pi.neg_apply, mulVec, dotProduct, hSQ]
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [RespData.Zdir, hk]) (by simp)]
    have hUle : ∀ j b, ‖wideU d v' j b‖ ≤ lam * (‖SQ b j‖ * ‖d.Zdir j j‖) := fun j b =>
      (wide_norm_U hlam1 (d.u j b)).trans (le_of_eq (by rw [huE, norm_neg, norm_mul]))
    set k1 : Site l → Site l → ℝ := fun a b =>
      lam * ‖wideC d v' a b‖ * ‖SQ b a‖ / (d.m * d.mass a) with hk1
    have hT1 : ∀ a b, ‖(∑ j, diagonal (d.Zdir j) * wideC d v' * diagonal (wideU d v' j)) a b‖ ≤
        k1 a b := fun a b => by
      rw [Matrix.sum_apply]
      simp only [mul_diagonal, diagonal_mul]
      rw [Finset.sum_eq_single a (fun j _ hj => by simp [RespData.Zdir, Ne.symm hj]) (by simp)]
      rw [norm_mul, norm_mul]
      calc ‖d.Zdir a a‖ * ‖wideC d v' a b‖ * ‖wideU d v' a b‖ ≤
          ‖d.Zdir a a‖ * ‖wideC d v' a b‖ * (lam * (‖SQ b a‖ * ‖d.Zdir a a‖)) := by
            gcongr
            exact hUle a b
        _ = lam * ‖wideC d v' a b‖ * ‖SQ b a‖ * ‖d.Zdir a a‖ ^ 2 := by ring
        _ = k1 a b := by rw [hZn, hk1]; ring
    have hT2 : ∀ a b, ‖(∑ j, diagonal (wideU d v' j) * wideC d v' * diagonal (d.Zdir j)) a b‖ ≤
        k1 b a := fun a b => by
      rw [Matrix.sum_apply]
      simp only [mul_diagonal, diagonal_mul]
      rw [Finset.sum_eq_single b (fun j _ hj => by simp [RespData.Zdir, Ne.symm hj]) (by simp)]
      rw [norm_mul, norm_mul]
      calc ‖wideU d v' b a‖ * ‖wideC d v' a b‖ * ‖d.Zdir b b‖ ≤
          (lam * (‖SQ a b‖ * ‖d.Zdir b b‖)) * ‖wideC d v' a b‖ * ‖d.Zdir b b‖ := by
            gcongr
            exact hUle b a
        _ = lam * ‖wideC d v' b a‖ * ‖SQ a b‖ * ‖d.Zdir b b‖ ^ 2 := by rw [hCsym]; ring
        _ = k1 b a := by rw [hZn, hk1]; ring
    -- the Schur sums with weight `√c`
    set α := lam * C₀ * Real.sqrt (ε * ps / lam) with hα
    have hα0 : 0 ≤ α := by positivity
    have hα2 : ∀ a, (α * Real.sqrt (d.mass a)) ^ 2 =
        lam ^ 2 * C₀ ^ 2 * (ε * ps / lam) * d.mass a := fun a => by
      rw [hα, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (hcpos a).le]
    have hrow : ∀ a, ∑ b, k1 a b * Real.sqrt (d.mass b) ≤ α * Real.sqrt (d.mass a) := fun a => by
      have hca := hcpos a
      have e1 : ∑ b, k1 a b * Real.sqrt (d.mass b) = lam / (d.m * d.mass a) *
          ∑ b, ‖wideC d v' a b‖ * (‖SQ b a‖ * Real.sqrt (d.mass b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [hk1]; ring
      have e2 : ∑ b, (‖SQ b a‖ * Real.sqrt (d.mass b)) ^ 2 = ∑ b, d.mass b * ‖SQ b a‖ ^ 2 :=
        Finset.sum_congr rfl fun b _ => by rw [mul_pow, Real.sq_sqrt (hcpos b).le]; ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖wideC d v' a b‖)
        (fun b => ‖SQ b a‖ * Real.sqrt (d.mass b))
      rw [e2, hCrow] at hcs
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [e1, hα2, mul_pow]
      calc (lam / (d.m * d.mass a)) ^ 2 *
            (∑ b, ‖wideC d v' a b‖ * (‖SQ b a‖ * Real.sqrt (d.mass b))) ^ 2 ≤
          (lam / (d.m * d.mass a)) ^ 2 * (d.m * d.mass a * wideP d v' a / lam *
            (C₀ ^ 2 * (d.mass a ^ 2 * d.J 0))) := by
            gcongr
            exact hcs.trans (mul_le_mul_of_nonneg_left (hSQcol a) (by
              have := hp0 a; positivity))
        _ ≤ (lam / (d.m * d.mass a)) ^ 2 * (d.m * d.mass a * ps / lam *
            (C₀ ^ 2 * (d.mass a ^ 2 * d.J 0))) := by
            gcongr
            exact hpsx a
        _ = lam ^ 2 * C₀ ^ 2 * (ε * ps / lam) * d.mass a := by
            rw [hε]
            have := hm.ne'
            have := hca.ne'
            have := hlam0.ne'
            field_simp
    have hcol : ∀ b, ∑ a, k1 a b * Real.sqrt (d.mass a) ≤ α * Real.sqrt (d.mass b) := fun b => by
      have hcb := hcpos b
      have e1 : ∑ a, k1 a b * Real.sqrt (d.mass a) = lam / d.m *
          ∑ a, ‖wideC d v' a b‖ * (‖SQ b a‖ / Real.sqrt (d.mass a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hs := (Real.sqrt_pos.mpr (hcpos a)).ne'
        have hss := Real.mul_self_sqrt (hcpos a).le
        have := hm.ne'
        calc k1 a b * Real.sqrt (d.mass a) = lam * ‖wideC d v' a b‖ * ‖SQ b a‖ /
              (d.m * (Real.sqrt (d.mass a) * Real.sqrt (d.mass a))) * Real.sqrt (d.mass a) := by
              rw [hss, hk1]
          _ = lam / d.m * (‖wideC d v' a b‖ * (‖SQ b a‖ / Real.sqrt (d.mass a))) := by
              field_simp
      have e2 : ∑ a, (‖SQ b a‖ / Real.sqrt (d.mass a)) ^ 2 = ∑ a, ‖SQ b a‖ ^ 2 / d.mass a :=
        Finset.sum_congr rfl fun a _ => by rw [div_pow, Real.sq_sqrt (hcpos a).le]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖wideC d v' a b‖)
        (fun a => ‖SQ b a‖ / Real.sqrt (d.mass a))
      rw [e2, hCcol] at hcs
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [e1, hα2, mul_pow]
      calc (lam / d.m) ^ 2 * (∑ a, ‖wideC d v' a b‖ * (‖SQ b a‖ / Real.sqrt (d.mass a))) ^ 2 ≤
          (lam / d.m) ^ 2 * (d.m * d.mass b * wideP d v' b / lam * (C₀ ^ 2 * d.J 0)) := by
            gcongr
            exact hcs.trans (mul_le_mul_of_nonneg_left (hSQrow b) (by
              have := hp0 b; positivity))
        _ ≤ (lam / d.m) ^ 2 * (d.m * d.mass b * ps / lam * (C₀ ^ 2 * d.J 0)) := by
            gcongr
            exact hpsx b
        _ = lam ^ 2 * C₀ ^ 2 * (ε * ps / lam) * d.mass b := by
            rw [hε]
            have := hm.ne'
            have := hcb.ne'
            have := hlam0.ne'
            field_simp
    have hw : ∀ a, 0 < Real.sqrt (d.mass a) := fun a => Real.sqrt_pos.mpr (hcpos a)
    have hT1op := wide_schur hα0 hw hT1 hrow hcol
    have hT2op := wide_schur (k := fun a b => k1 b a) hα0 hw hT2 hcol hrow
    -- the diagonal term and the double response
    have hD : OpNormLe (diagonal fun x => d.v x +
        Complex.I * ((wideLam d v' - 1) * (d.v x).im : ℝ))
        (lam * (Ci * (1 + Real.log M) * Real.sqrt ε)) :=
      wide_op_diag fun x => (wide_norm_U hlam1 (d.v x)).trans
        (mul_le_mul_of_nonneg_left (hvb x) hlam0.le)
    have hUU : OpNormLe (∑ j, diagonal (wideU d v' j) * wideC d v' * diagonal (wideU d v' j))
        (lam ^ 2 * (Ci * ε) * (1 / lam)) := by
      refine wide_op_sandwich (by positivity) (wide_C_op hH d hβ hv' hν hG) fun a => ?_
      calc ∑ j, ‖wideU d v' j a‖ ^ 2 ≤ ∑ j, lam ^ 2 * ‖d.u j a‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (wide_norm_U hlam1 (d.u j a)) 2
        _ = lam ^ 2 * ∑ j, ‖d.u j a‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ lam ^ 2 * (Ci * ε) := mul_le_mul_of_nonneg_left (hu a) (by positivity)
    have hdec : wideV d v' - diagonal (wideZ d v') =
        (diagonal fun x => d.v x + Complex.I * ((wideLam d v' - 1) * (d.v x).im : ℝ)) +
          ((∑ j, diagonal (wideU d v' j) * wideC d v' * diagonal (wideU d v' j)) +
            (-(∑ j, diagonal (d.Zdir j) * wideC d v' * diagonal (wideU d v' j)) +
              -(∑ j, diagonal (wideU d v' j) * wideC d v' * diagonal (d.Zdir j)))) := by
      unfold wideV wideB
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      abel
    rw [hdec]
    have hlog : 0 < 1 + Real.log M := by have := Real.log_pos hM; linarith
    have htot := wide_op_add (by positivity) (by positivity) hD
      (wide_op_add (by positivity) (by positivity) hUU
        (wide_op_add hα0 hα0 (wide_op_neg hT1op) (wide_op_neg hT2op)))
    refine wide_op_mono htot (by positivity) ?_
    have e : lam ^ 2 * (Ci * ε) * (1 / lam) = lam * Ci * ε := by
      field_simp
    rw [e, hα]
    have h1 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt (ε * ps / lam) := Real.sqrt_nonneg _
    have h3 : 0 ≤ lam * C₀ * ((1 + Real.log M) * Real.sqrt ε) := by positivity
    have h4 : 0 ≤ lam * Ci * Real.sqrt (ε * ps / lam) := by positivity
    have h5 : 0 ≤ lam * C₀ * ε := by positivity
    nlinarith


/-- The fixed-absorption variant of (8.9): with
`G_{v'} = (G⁻¹ − iv'[y⁰])⁻¹`, `y⁰/y ∈ [1/K, K]` and new columns `‖C_λe_x‖ ≤ K√(Nc_x/λ)`,
`‖z‖_∞ ≤ C(λ − 1)/√λ`. -/
theorem warm_wideFixed (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E v' : ℝ)
      (d : RespData l) (y0 : Site l → ℝ), H.IsHermitian → (∀ x z, (H x z).im = 0) →
      0 < d.β → 0 < d.m → 0 ≤ v' → IsPositiveRoot H E d.β d.ν →
      d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      (∀ x, 0 < y0 x ∧ y0 x / d.y x ≤ K ∧ d.y x / y0 x ≤ K) →
      IsUnit (d.G⁻¹ - (Complex.I * v') • diagonal fun w => ((y0 w : ℝ) : ℂ)).det →
      (∀ x, ∑ z, ‖(d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) *
          (d.G⁻¹ - (Complex.I * v') • diagonal fun w => ((y0 w : ℝ) : ℂ))⁻¹ z x *
          (Real.sqrt (d.y x) : ℂ)‖ ^ 2 ≤ K ^ 2 * (d.m * d.mass x / (1 + v' / d.β))) →
      ∀ x, ‖((d.G⁻¹ - (Complex.I * v') • diagonal fun w => ((y0 w : ℝ) : ℂ))⁻¹ x x - d.ν x) /
          (d.y x : ℂ)‖ ≤ C * (v' / d.β) / Real.sqrt (1 + v' / d.β) :=
  by
  refine ⟨K ^ 2, by positivity, ?_⟩
  intro l _ H E v' d y0 hH hHr hβ hm hv' hν hG hy0 h0 hcol x
  set G0 := (d.G⁻¹ - (Complex.I * v') • diagonal fun w => ((y0 w : ℝ) : ℂ))⁻¹ with hG0
  have hK0 : 0 < K := by linarith
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGdet : IsUnit d.G.det := by rw [hG]; exact isUnit_nonsing_inv_det _ hν.1
  have hGν : d.G x x = d.ν x := by rw [hG]; exact (hν.2.1 x).symm
  -- the widened pencil and the symmetry of `G⁰`
  have hsh := wide_shift (H := H) d hβ hν.1 hG v' y0
  have h0' : IsUnit (fieldPencil H E d.β
      (fun x => d.ν x + Complex.I * ((v' / d.β * y0 x : ℝ) : ℂ))).det := by rw [← hsh]; exact h0
  have hsym : ∀ a b, G0 b a = G0 a b := fun a b => by
    rw [hG0, hsh]
    exact root_resolvent_symm hH hHr h0' a b
  -- the column of `G⁰` from the hypothesis
  have hcolG : ∑ z, d.y z * ‖G0 z x‖ ^ 2 ≤ K ^ 2 * d.y x / (d.β * (1 + v' / d.β)) := by
    have hc := hcol x
    have hlam : 0 < 1 + v' / d.β := by positivity
    have e : ∀ z, ‖(d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * G0 z x * (Real.sqrt (d.y x) : ℂ)‖ ^ 2 =
        d.β ^ 2 * d.y x * (d.y z * ‖G0 z x‖ ^ 2) := fun z => by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hy z).le, Real.sq_sqrt (hy x).le]
      ring
    simp only [e, ← Finset.mul_sum] at hc
    have hmm : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]
      field_simp
    rw [hmm] at hc
    have hpos : 0 < d.β ^ 2 * d.y x := by have := hy x; positivity
    rw [le_div_iff₀ (by positivity)]
    have : d.β ^ 2 * d.y x * (∑ z, d.y z * ‖G0 z x‖ ^ 2) * (d.β * (1 + v' / d.β)) ≤
        d.β ^ 2 * d.y x * (K ^ 2 * d.y x) := by
      calc d.β ^ 2 * d.y x * (∑ z, d.y z * ‖G0 z x‖ ^ 2) * (d.β * (1 + v' / d.β)) =
          (d.β ^ 2 * d.y x * ∑ z, d.y z * ‖G0 z x‖ ^ 2) * (1 + v' / d.β) * d.β := by ring
        _ ≤ K ^ 2 * (d.β * d.y x ^ 2 / (1 + v' / d.β)) * (1 + v' / d.β) * d.β := by gcongr
        _ = d.β ^ 2 * d.y x * (K ^ 2 * d.y x) := by field_simp
    nlinarith
  -- the column of `G`
  have hcolG' : ∑ z, d.y z * ‖d.G z x‖ ^ 2 = d.y x / d.β := by
    have h := (wide_ward_col hH hν.1 x).1
    rw [← hG, hGν] at h
    rw [eq_div_iff hβ.ne', Finset.sum_mul, show d.y x = (d.ν x).im from rfl, h]
    exact Finset.sum_congr rfl fun z _ => by simp only [RespData.y]; ring
  -- the bound
  have hdiff : ‖G0 x x - d.ν x‖ ≤ v' * ∑ w, ‖G0 x w‖ * y0 w * ‖d.G w x‖ := by
    rw [← hGν]
    exact wide_diff_le d.G hGdet hv' (fun w => (hy0 w).1.le) h0 x
  set S := ∑ w, ‖G0 w x‖ * d.y w * ‖d.G w x‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => by have := hy w; positivity
  have hSle : ∑ w, ‖G0 x w‖ * y0 w * ‖d.G w x‖ ≤ K * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [hsym]
    have h1 : y0 w ≤ K * d.y w := by
      have := (hy0 w).2.1
      rwa [div_le_iff₀ (hy w)] at this
    have := norm_nonneg (G0 w x)
    have := norm_nonneg (d.G w x)
    calc ‖G0 w x‖ * y0 w * ‖d.G w x‖ ≤ ‖G0 w x‖ * (K * d.y w) * ‖d.G w x‖ := by gcongr
      _ = K * (‖G0 w x‖ * d.y w * ‖d.G w x‖) := by ring
  have hS2 : S ^ 2 ≤ (K ^ 2 * d.y x / (d.β * (1 + v' / d.β))) * (d.y x / d.β) := by
    have := wide_cs (fun w => ‖G0 w x‖) (fun w => ‖d.G w x‖) d.y (fun w => (hy w).le)
    rw [← hcolG']
    exact this.trans (mul_le_mul_of_nonneg_right hcolG
      (Finset.sum_nonneg fun w _ => by have := hy w; positivity))
  have hyx := hy x
  have hlam : 0 < 1 + v' / d.β := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyx, div_le_iff₀ hyx]
  have key : v' * (K * S) ≤ K ^ 2 * (v' / d.β) / Real.sqrt (1 + v' / d.β) * d.y x := by
    have hsq : Real.sqrt (1 + v' / d.β) ^ 2 = 1 + v' / d.β := Real.sq_sqrt hlam.le
    have hsp : 0 < Real.sqrt (1 + v' / d.β) := Real.sqrt_pos.mpr hlam
    rw [div_mul_eq_mul_div, le_div_iff₀ hsp]
    have hrhs : 0 ≤ K ^ 2 * (v' / d.β) * d.y x := by positivity
    refine le_of_pow_le_pow_left₀ two_ne_zero hrhs ?_
    have hb := hβ.ne'
    calc (v' * (K * S) * Real.sqrt (1 + v' / d.β)) ^ 2 =
        v' ^ 2 * K ^ 2 * (1 + v' / d.β) * S ^ 2 := by rw [mul_pow, hsq]; ring
      _ ≤ v' ^ 2 * K ^ 2 * (1 + v' / d.β) *
          ((K ^ 2 * d.y x / (d.β * (1 + v' / d.β))) * (d.y x / d.β)) := by gcongr
      _ = (K ^ 2 * (v' / d.β) * d.y x) ^ 2 := by field_simp
  calc ‖G0 x x - d.ν x‖ ≤ v' * ∑ w, ‖G0 x w‖ * y0 w * ‖d.G w x‖ := hdiff
    _ ≤ v' * (K * S) := mul_le_mul_of_nonneg_left hSle hv'
    _ ≤ _ := key

section Freeze

variable {l : ℕ} [NeZero l]

/-- Scaling of the weighted norm: if `c'^{1−p/2}Dᵖ = k c^{1−p/2}` sitewise, then
`‖Dx‖_{p,c'} = k^{1/p}‖x‖_{p,c}`. -/
private theorem wide_wNorm_scale {p k : ℝ} (hk : 0 ≤ k) {c c' D : Site l → ℝ}
    (hc : ∀ a, 0 < c a) (hD : ∀ a, 0 ≤ D a)
    (hrel : ∀ a, c' a ^ (1 - p / 2) * D a ^ p = k * c a ^ (1 - p / 2)) (x : Site l → ℂ) :
    wNorm p c' (fun a => (D a : ℂ) * x a) = k ^ (1 / p) * wNorm p c x := by
  unfold wNorm
  have hsum : ∑ a, c' a ^ (1 - p / 2) * ‖(D a : ℂ) * x a‖ ^ p =
      k * ∑ a, c a ^ (1 - p / 2) * ‖x a‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD a),
      Real.mul_rpow (hD a) (norm_nonneg _), ← mul_assoc, hrel a, mul_assoc]
  rw [hsum, Real.mul_rpow hk (Finset.sum_nonneg fun a _ => mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))]

/-- `imPart` commutes with conjugation by a real diagonal matrix. -/
private theorem wide_imPart_diag (r : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) :
    imPart (diagonal (fun a => (r a : ℂ)) * M * diagonal (fun a => (r a : ℂ))) =
      diagonal (fun a => (r a : ℂ)) * imPart M * diagonal (fun a => (r a : ℂ)) := by
  ext a b
  simp only [imPart, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, mul_diagonal,
    diagonal_mul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

end Freeze

/-- (8.11): with `D_t = R_iR_t⁻¹` and `β_t = β_ie^{−(t−i)}` at a common `N`,
`‖D_tx‖_{4/3,c_t} = e^{(t−i)/4}‖x‖_{4/3,c_i}` and
`‖R_i Im G_{v'}(t) R_i‖_{4/3,c_i→4,c_i} = e^{(t−i)/2}‖N_{λ(t)}‖_{4/3,c_t→4,c_t}`. -/
theorem warm_freezeIdentities (l : ℕ) [NeZero l] (di dt : RespData l) (i t v' : ℝ)
    (hβ : 0 < di.β) (hβt : dt.β = di.β * Real.exp (-(t - i))) (hm : dt.m = di.m) (hm0 : 0 < di.m)
    (hyi : ∀ x, 0 < di.y x) (hyt : ∀ x, 0 < dt.y x) :
    (∀ x : Site l → ℂ, wNorm (4 / 3) dt.mass (fun a =>
        ((Real.sqrt (di.β * di.y a / (dt.β * dt.y a)) : ℝ) : ℂ) * x a) =
      Real.exp ((t - i) / 4) * wNorm (4 / 3) di.mass x) ∧
    mixedNorm di.mass (diagonal (fun a => ((Real.sqrt (di.β * di.y a) : ℝ) : ℂ)) *
        imPart (wideG dt v') * diagonal (fun a => ((Real.sqrt (di.β * di.y a) : ℝ) : ℂ))) =
      Real.exp ((t - i) / 2) * mixedNorm dt.mass (imPart (wideC dt v')) :=
  by
  have hβt' : 0 < dt.β := by rw [hβt]; exact mul_pos hβ (Real.exp_pos _)
  set D : Site l → ℝ := fun a => Real.sqrt (di.β * di.y a / (dt.β * dt.y a)) with hDdef
  have hBpos : ∀ a, 0 < di.β * di.y a / (dt.β * dt.y a) := fun a =>
    div_pos (mul_pos hβ (hyi a)) (mul_pos hβt' (hyt a))
  have hDpos : ∀ a, 0 < D a := fun a => Real.sqrt_pos.mpr (hBpos a)
  have hD2 : ∀ a, D a ^ 2 = di.β * di.y a / (dt.β * dt.y a) := fun a =>
    Real.sq_sqrt (hBpos a).le
  have hmi : ∀ a, 0 < di.mass a := fun a =>
    mul_pos (div_pos hβ hm0) (pow_pos (hyi a) 2)
  have hmt : ∀ a, 0 < dt.mass a := fun a =>
    mul_pos (div_pos hβt' (hm ▸ hm0)) (pow_pos (hyt a) 2)
  have hratio : di.β / dt.β = Real.exp (t - i) := by
    rw [hβt, div_mul_cancel_left₀ hβ.ne', ← Real.exp_neg, neg_neg]
  -- the key sitewise identity `c_t D² ⋅ D² = e^{t−i} c_i`, `c_i⁻¹ D⁴ = e^{t−i} c_t⁻¹`
  have hkey : ∀ a, dt.mass a * (D a ^ 2) ^ 2 = Real.exp (t - i) * di.mass a := fun a => by
    rw [hD2, ← hratio]
    simp only [RespData.mass, RespData.h, hm]
    have := (hyi a).ne'
    have := (hyt a).ne'
    have := hβt'.ne'
    have := hm0.ne'
    field_simp
  have h1 : ∀ x : Site l → ℂ, wNorm (4 / 3) dt.mass (fun a => (D a : ℂ) * x a) =
      Real.exp ((t - i) / 4) * wNorm (4 / 3) di.mass x := fun x => by
    have hrel : ∀ a, dt.mass a ^ (1 - 4 / 3 / 2 : ℝ) * D a ^ (4 / 3 : ℝ) =
        Real.exp ((t - i) / 3) * di.mass a ^ (1 - 4 / 3 / 2 : ℝ) := fun a => by
      have e1 : (1 - 4 / 3 / 2 : ℝ) = 1 / 3 := by norm_num
      have e2 : D a ^ (4 / 3 : ℝ) = ((D a ^ 2) ^ 2) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hDpos a).le,
          ← Real.rpow_mul (hDpos a).le]
        norm_num
      have e3 : Real.exp ((t - i) / 3) = Real.exp (t - i) ^ (1 / 3 : ℝ) := by
        rw [← Real.exp_mul]
        ring_nf
      rw [e1, e2, e3, ← Real.mul_rpow (hmt a).le (by positivity), hkey a,
        Real.mul_rpow (Real.exp_pos _).le (hmi a).le]
    rw [wide_wNorm_scale (Real.exp_pos _).le hmi (fun a => (hDpos a).le) hrel x,
      ← Real.exp_mul]
    ring_nf
  refine ⟨h1, ?_⟩
  -- the weighted `L⁴` norm
  have h4 : ∀ z : Site l → ℂ, wNorm 4 di.mass (fun a => (D a : ℂ) * z a) =
      Real.exp ((t - i) / 4) * wNorm 4 dt.mass z := fun z => by
    have hrel : ∀ a, di.mass a ^ (1 - 4 / 2 : ℝ) * D a ^ (4 : ℝ) =
        Real.exp (t - i) * dt.mass a ^ (1 - 4 / 2 : ℝ) := fun a => by
      have e1 : (1 - 4 / 2 : ℝ) = -1 := by norm_num
      have e2 : D a ^ (4 : ℝ) = (D a ^ 2) ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [e1, e2, Real.rpow_neg_one, Real.rpow_neg_one]
      have hk := hkey a
      have := (hmi a).ne'
      have := (hmt a).ne'
      field_simp
      linarith
    rw [wide_wNorm_scale (Real.exp_pos _).le hmt (fun a => (hDpos a).le) hrel z,
      ← Real.exp_mul]
    ring_nf
  -- the matrix identity `R_i Im G R_i = D Im C D`
  have hR : ∀ a, Real.sqrt (di.β * di.y a) = D a * Real.sqrt (dt.β * dt.y a) := fun a => by
    rw [hDdef]
    simp only
    rw [← Real.sqrt_mul (hBpos a).le, div_mul_cancel₀ _ (mul_pos hβt' (hyt a)).ne']
  have hM : diagonal (fun a => ((Real.sqrt (di.β * di.y a) : ℝ) : ℂ)) * imPart (wideG dt v') *
      diagonal (fun a => ((Real.sqrt (di.β * di.y a) : ℝ) : ℂ)) =
      diagonal (fun a => (D a : ℂ)) * imPart (wideC dt v') * diagonal (fun a => (D a : ℂ)) := by
    rw [wide_C_eq dt hβt'.le, wide_imPart_diag]
    ext a b
    simp only [mul_diagonal, diagonal_mul, hR, Complex.ofReal_mul]
    ring
  rw [hM]
  set N := imPart (wideC dt v') with hN
  have hq : ∀ x : Site l → ℂ,
      wNorm 4 di.mass ((diagonal (fun a => (D a : ℂ)) * N * diagonal (fun a => (D a : ℂ))) *ᵥ x) /
        wNorm (4 / 3) di.mass x =
      Real.exp ((t - i) / 2) * (wNorm 4 dt.mass (N *ᵥ fun a => (D a : ℂ) * x a) /
        wNorm (4 / 3) dt.mass (fun a => (D a : ℂ) * x a)) := fun x => by
    have hv : (diagonal (fun a => (D a : ℂ)) * N * diagonal (fun a => (D a : ℂ))) *ᵥ x =
        fun a => (D a : ℂ) * (N *ᵥ fun b => (D b : ℂ) * x b) a := by
      have hx : diagonal (fun a => (D a : ℂ)) *ᵥ x = fun b => (D b : ℂ) * x b :=
        funext fun b => mulVec_diagonal _ _ _
      funext a
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hx]
    rw [hv, h4, h1]
    have he : Real.exp ((t - i) / 2) = Real.exp ((t - i) / 4) * Real.exp ((t - i) / 4) := by
      rw [← Real.exp_add]
      ring_nf
    have hx := (Real.exp_pos ((t - i) / 4)).ne'
    rw [he]
    by_cases hW : wNorm (4 / 3) di.mass x = 0
    · simp [hW]
    · field_simp
  have hsurj : Function.Surjective (fun x : Site l → ℂ => fun a => (D a : ℂ) * x a) := by
    intro y
    refine ⟨fun a => y a / (D a : ℂ), funext fun a => ?_⟩
    have : (D a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hDpos a).ne'
    field_simp
  set g : (Site l → ℂ) → ℝ := fun y => wNorm 4 dt.mass (N *ᵥ y) / wNorm (4 / 3) dt.mass y with hg
  calc mixedNorm di.mass (diagonal (fun a => (D a : ℂ)) * N * diagonal (fun a => (D a : ℂ))) =
        ⨆ x : Site l → ℂ, Real.exp ((t - i) / 2) * g (fun a => (D a : ℂ) * x a) := iSup_congr hq
    _ = Real.exp ((t - i) / 2) * ⨆ x : Site l → ℂ, g (fun a => (D a : ℂ) * x a) :=
        (Real.mul_iSup_of_nonneg (Real.exp_pos _).le _).symm
    _ = Real.exp ((t - i) / 2) * ⨆ y, g y := by rw [hsurj.iSup_comp g]
    _ = Real.exp ((t - i) / 2) * mixedNorm dt.mass N := rfl

end Anderson2D.Warm
