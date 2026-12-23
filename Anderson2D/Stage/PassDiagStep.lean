module

public import Anderson2D.Warm.Wide
public import Anderson2D.Stage.StepTests
public import Anderson2D.Stage.PassDiagBase

/-!
# The step unit of the passive diagonals

The widened resolvent `G_{v'} = (G⁻¹ − iv'[y])⁻¹` of §14.2 of Proposition 8 [wa:prop] along a
continuation branch of positive roots for `H₀ + diag Z`, where `H₀` is real symmetric:
* the base form of the drift and noise identities (8.8);
* the passive diagonal `p_{ω,x} = Im G_{v'}(x, x)/y_x` at `ω = 1 + v'/β`;
* the width-one column norm `‖Ce_x‖_{4,c}` from the diagonals at all widths, by the dyadic
  spectral windows of `L`;
* the upper drift and the bracket bound of `log(p_{ω,x} + .01)` at a state of the branch.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

/-! ### The base form of the widened identities -/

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

omit [NeZero l] in
/-- The pencil of a state is `H₀ − E` plus a diagonal. -/
private theorem wide_pencil (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ)
    (H0 : Matrix (Site l) (Site l) ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian. -/
private theorem wide_herm {H0 : Matrix (Site l) (Site l) ℂ} [hH0 : Fact (RealSym H0)]
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH0.out.1.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries. -/
private theorem wide_real {H0 : Matrix (Site l) (Site l) ℂ} [hH0 : Fact (RealSym H0)]
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH0.out.2 x z, h2, add_zero]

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

variable {H0 : Matrix (Site l) (Site l) ℂ} [Fact (RealSym H0)]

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
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    wideG (branchData' H0 N E γ ν p) v' =
        ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal (fun x =>
          ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x -
            Complex.I * ((v' * (ν p x).im : ℝ) : ℂ)))⁻¹ ∧
      IsUnit ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal (fun x =>
          ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x -
            Complex.I * ((v' * (ν p x).im : ℝ) : ℂ))).det := by
  have hroot := hν.2.2 p hp
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  set d := branchData' H0 N E γ ν p with hd
  have hdG : d.G = (fieldPencil (respHam' H0 p.1) E d.β d.ν)⁻¹ := rfl
  have hsh := wide_shift (H := respHam' H0 p.1) d hβ hroot.1 hdG v' d.y
  have heq : fieldPencil (respHam' H0 p.1) E d.β
      (fun x => d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ)) =
      (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal (fun x =>
        ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * ν p x -
          Complex.I * ((v' * (ν p x).im : ℝ) : ℂ)) := by
    rw [wide_pencil _ _ _ _ H0]
    refine congrArg (fun f : Site l → ℂ =>
      (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) + diagonal f) (funext fun x => ?_)
    have hb : (remVar γ p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    simp only [hd, branchData', RespData.y]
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

omit [Fact (RealSym H0)] in
/-- At `v' = 0` the widened resolvent of a state of the branch is its resolvent. -/
private theorem wide_K0 {E γ N : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : wideG (branchData' H0 N E γ ν p) 0 x x = ν p x := by
  have hroot := hν.2.2 p hp
  have hu : IsUnit (branchData' H0 N E γ ν p).G.det := isUnit_nonsing_inv_det _ hroot.1
  unfold wideG
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  rw [nonsing_inv_nonsing_inv _ hu]
  exact (hroot.2.1 x).symm

omit [Fact (RealSym H0)] in
/-- The branch is `C²` at a point of `U`. -/
private theorem wide_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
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

omit [Fact (RealSym H0)] in
/-- The jet of the widened pencil diagonal along `Z_j`. -/
private theorem wide_jet_w {E γ v' : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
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
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (j a b : Site l) :
    Jet2 (fun t : ℝ => wideG (branchData' H0 N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)) v' a b)
      (-∑ x, wideG (branchData' H0 N E γ ν p) v' a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
          (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1) -
          Complex.I * ((v' * (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)).im : ℝ) : ℂ)) *
        wideG (branchData' H0 N E γ ν p) v' x b)
      (2 * (∑ x, ∑ y, wideG (branchData' H0 N E γ ν p) v' a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1) -
            Complex.I * ((v' * (fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)).im : ℝ) :
              ℂ)) *
          wideG (branchData' H0 N E γ ν p) v' x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            (remVar γ p.2 : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single j 1) -
            Complex.I * ((v' * (fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single j 1)).im : ℝ) :
              ℂ)) *
          wideG (branchData' H0 N E γ ν p) v' y b) +
        ∑ x, wideG (branchData' H0 N E γ ν p) v' a x *
          ((remVar γ p.2 : ℂ) *
              iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1) +
            Complex.I * ((v' * (iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1
              (fun _ => Pi.single j 1)).im : ℝ) : ℂ)) *
          wideG (branchData' H0 N E γ ν p) v' x b) := by
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set w : ℝ → Site l → ℂ := fun t x =>
    ((((p.1 + t • Pi.single j (1 : ℝ), p.2) : (Site l → ℝ) × ℝ).1 x : ℝ) : ℂ) -
      (remVar γ (p.1 + t • Pi.single j (1 : ℝ), p.2).2 : ℂ) *
        ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x -
      Complex.I * ((v' * (ν (p.1 + t • Pi.single j (1 : ℝ), p.2) x).im : ℝ) : ℂ) with hw
  have hmem := wide_line_mem hν.1 hp (Pi.single j (1 : ℝ))
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (A + diagonal (w t)).det :=
    hmem.mono fun t ht => (wide_K (N := N) hγ hv' hν ht).2
  have hJ := wide_jet_inv A (w := w) (fun x => wide_jet_w (v' := v') hν hp j x) hdet a b
  have hw0 : (A + diagonal (w 0))⁻¹ = wideG (branchData' H0 N E γ ν p) v' := by
    rw [(wide_K (N := N) hγ hv' hν hp).1]
    simp only [hw, zero_smul, add_zero, Prod.mk.eta]
    rfl
  rw [hw0] at hJ
  have he : (fun t => (A + diagonal (w t))⁻¹ a b) =ᶠ[𝓝 0]
      fun t => wideG (branchData' H0 N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)) v' a b :=
    hmem.mono fun t ht => by beta_reduce; rw [(wide_K (N := N) hγ hv' hν ht).1]
  refine wide_jet_val (wide_jet_congr hJ he) rfl ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Along `s`, the derivative of the widened resolvent of the branch. -/
private theorem wide_s_wG {E γ N v' : ℝ} (hγ : 0 < γ) (hv' : 0 ≤ v')
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (a b : Site l) :
    HasDerivAt (fun s => wideG (branchData' H0 N E γ ν (p.1, s)) v' a b)
      (-∑ x, wideG (branchData' H0 N E γ ν p) v' a x *
        ((remVar γ p.2 : ℂ) * ν p x - (remVar γ p.2 : ℂ) * deriv (fun s => ν (p.1, s) x) p.2 -
          Complex.I * ((v' * (deriv (fun s => ν (p.1, s) x) p.2).im : ℝ) : ℂ)) *
        wideG (branchData' H0 N E γ ν p) v' x b) p.2 := by
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hA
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
  have hw0 : (A + diagonal (w p.2))⁻¹ = wideG (branchData' H0 N E γ ν p) v' :=
    (wide_K (N := N) hγ hv' hν hp).1.symm
  rw [hw0] at hG
  have he : (fun s => (A + diagonal (w s))⁻¹ a b) =ᶠ[𝓝 p.2]
      fun s => wideG (branchData' H0 N E γ ν (p.1, s)) v' a b :=
    (wide_s_mem hν.1 hp).mono fun s hs => by beta_reduce; rw [(wide_K (N := N) hγ hv' hν hs).1]
  exact hG.congr_of_eventuallyEq he.symm

section WideSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the widened resolvent are `C²` along the branch. -/
private theorem wide_wG_smooth {E γ N v' : ℝ} (hγ : 0 < γ) (hv' : 0 ≤ v')
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => wideG (branchData' H0 N E γ ν p') v' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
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
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch' H0 E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ j a, fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single j 1) =
      -∑ x, (branchData' H0 N E γ ν p).G a x *
        ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
          ((branchData' H0 N E γ ν p).β : ℂ) *
            fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)) *
        (branchData' H0 N E γ ν p).G x a) ∧
    (∀ j a, iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) a) p.1 (fun _ => Pi.single j 1) =
      2 * (∑ x, ∑ y, (branchData' H0 N E γ ν p).G a x *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℝ) : ℂ) -
            ((branchData' H0 N E γ ν p).β : ℂ) *
              fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)) *
          (branchData' H0 N E γ ν p).G x y *
          ((((Pi.single j (1 : ℝ) : Site l → ℝ) y : ℝ) : ℂ) -
            ((branchData' H0 N E γ ν p).β : ℂ) *
              fderiv ℝ (fun Z => ν (Z, p.2) y) p.1 (Pi.single j 1)) *
          (branchData' H0 N E γ ν p).G y a) +
        ∑ x, (branchData' H0 N E γ ν p).G a x * (((branchData' H0 N E γ ν p).β : ℂ) *
          iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1)) *
          (branchData' H0 N E γ ν p).G x a) ∧
    ∀ a, deriv (fun s => ν (p.1, s) a) p.2 =
      -∑ x, (branchData' H0 N E γ ν p).G a x * (((branchData' H0 N E γ ν p).β : ℂ) *
        (branchData' H0 N E γ ν p).ν x - ((branchData' H0 N E γ ν p).β : ℂ) *
          deriv (fun s => ν (p.1, s) x) p.2) * (branchData' H0 N E γ ν p).G x a := by
  have hroot := hν.2.2 p hp
  have hG0 := wide_G0 (branchData' H0 N E γ ν p) (isUnit_nonsing_inv_det _ hroot.1)
  have hZ : ∀ j a, _ := fun j a => by
    have hJ := wide_jet_wG (N := N) (v' := 0) hγ le_rfl hν hp j a a
    have he : (fun t : ℝ =>
          wideG (branchData' H0 N E γ ν (p.1 + t • Pi.single j (1 : ℝ), p.2)) 0 a a)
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
    have he : (fun s => wideG (branchData' H0 N E γ ν (p.1, s)) 0 a a) =ᶠ[𝓝 p.2]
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

/-- The base form of (8.8) for `H₀ + diag Z` on a branch, at fixed `v' ≥ 0`: with the exterior
factors `R` frozen, the noise of `G_{v'}` in the direction `j` is `−C_λ[Z(j) − U(j)]C_λ` and its
drift is `C_λV_λC_λ`. -/
theorem passDiagStep_wideEq (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (hH0 : RealSym H0) (N E γ v' : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ) (hγ : 0 < γ) (hN : 0 < N)
    (hv' : 0 ≤ v') (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U)
    (hdet : IsUnit (1 - (branchData' H0 N E γ ν p).Qd).det) :
    (∀ j x y, ((Real.sqrt ((branchData' H0 N E γ ν p).β * (branchData' H0 N E γ ν p).y x) *
        Real.sqrt ((branchData' H0 N E γ ν p).β * (branchData' H0 N E γ ν p).y y) : ℝ) : ℂ) *
        noiseCoef γ (fun p' => wideG (branchData' H0 N E γ ν p') v' x y) p j =
      -(wideC (branchData' H0 N E γ ν p) v' *
          diagonal ((branchData' H0 N E γ ν p).Zdir j - wideU (branchData' H0 N E γ ν p) v' j) *
          wideC (branchData' H0 N E γ ν p) v') x y) ∧
    ∀ x y, ((Real.sqrt ((branchData' H0 N E γ ν p).β * (branchData' H0 N E γ ν p).y x) *
        Real.sqrt ((branchData' H0 N E γ ν p).β * (branchData' H0 N E γ ν p).y y) : ℝ) : ℂ) *
        gen γ (fun p' => wideG (branchData' H0 N E γ ν p') v' x y) p =
      (wideC (branchData' H0 N E γ ν p) v' * wideV (branchData' H0 N E γ ν p) v' *
        wideC (branchData' H0 N E γ ν p) v') x y :=
  by
  have : Fact (RealSym H0) := ⟨hH0⟩
  have hroot := hν.2.2 p hp
  have hm : 0 < (branchData' H0 N E γ ν p).m := hN
  have hβ : 0 < (branchData' H0 N E γ ν p).β := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ a, 0 < (branchData' H0 N E γ ν p).y a := fun a => hroot.2.2 a
  have hsym : ∀ a b,
      (branchData' H0 N E γ ν p).G b a = (branchData' H0 N E γ ν p).G a b := fun a b =>
    root_resolvent_symm (wide_herm p.1) (wide_real p.1) hroot.1 a b
  have hGν : ∀ a, (branchData' H0 N E γ ν p).G a a = (branchData' H0 N E γ ν p).ν a := fun a =>
    (hroot.2.1 a).symm
  obtain ⟨h1, h2, hs⟩ := wide_root_eqs (N := N) hγ hν hp
  have hval : ∀ j x y, _ := fun j x y => by
    have hsl : ContDiffAt ℝ 2 (fun Z => wideG (branchData' H0 N E γ ν (Z, p.2)) v' x y) p.1 :=
      (wide_wG_smooth hγ hv' hν hp x y).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    exact wide_jet_unique (wide_jet_line hsl (Pi.single j (1 : ℝ)))
      (wide_jet_wG (N := N) hγ hv' hν hp j x y)
  refine ⟨fun j x y => ?_, fun x y => ?_⟩
  · rw [noiseCoef, (hval j x y).1]
    exact wide_alg_noise _ hm hβ hy hsym hdet v' j (h1 j) x y
  · rw [gen, (wide_s_wG (N := N) hγ hv' hν hp x y).deriv]
    simp only [fun j => (hval j x y).2]
    exact wide_alg_drift _ hm hβ hy hsym hdet hGν v' h1 h2 hs x y

/-! ### The frozen state -/

variable {l : ℕ} [NeZero l]

section State

variable {H : Matrix (Site l) (Site l) ℂ} {E v' : ℝ} {d : RespData l}

/-- At a positive root the widened resolvent is the resolvent of the pencil in which the
imaginary part of the root is multiplied by `λ = 1 + v'/β`; that pencil is invertible. -/
private theorem step_pencil (hH : H.IsHermitian) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hv' : 0 ≤ v') :
    wideG d v' = (fieldPencil H E d.β
        (fun x => d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ)))⁻¹ ∧
      IsUnit (fieldPencil H E d.β
        (fun x => d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ))).det ∧
      ∀ x, (d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ)).im = wideLam d v' * d.y x := by
  have him : ∀ x, (d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ)).im =
      wideLam d v' * d.y x := fun x => by
    simp only [wideLam, RespData.y, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    ring
  have hlam : 0 < wideLam d v' := by
    have := div_nonneg hv' hβ.le
    unfold wideLam
    linarith
  refine ⟨?_, ?_, him⟩
  · unfold wideG
    rw [wide_shift (H := H) d hβ hroot.1 hG v' d.y]
  · refine isUnit_iff_ne_zero.mpr (root_det_ne_zero hH hβ fun x => ?_)
    rw [him]
    exact mul_pos hlam (hroot.2.2 x)

/-- The squared modulus of an entry of `C_λ = RG_{v'}R`. -/
private theorem step_normSq_C (hβ : 0 ≤ d.β) (hy : ∀ a, 0 ≤ d.y a) (v' : ℝ) (a b : Site l) :
    ‖wideC d v' a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖wideG d v' a b‖ ^ 2 := by
  simp only [wideC, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hy a), Real.sq_sqrt (hy b)]
  ring

/-- The diagonal of `C_λ` is `βy_x G_{v'}(x, x)`. -/
private theorem step_C_diag (hy : ∀ a, 0 ≤ d.y a) (v' : ℝ) (x : Site l) :
    wideC d v' x x = ((d.β * d.y x : ℝ) : ℂ) * wideG d v' x x := by
  have hσ : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x)]
  simp only [wideC, of_apply]
  push_cast
  linear_combination (d.β : ℂ) * wideG d v' x x * hσ

/-- The Ward identity of `C_λ` at a positive root: `Im (C_λ)_{xx} = λ∑_a|(C_λ)_{ax}|²`,
`Im G_{v'}(x, x) > 0`, and `C_λ` is complex symmetric. -/
theorem passDiagStep_ward (H : Matrix (Site l) (Site l) ℂ) (E v' : ℝ) (d : RespData l)
    (hH : H.IsHermitian) (hHr : ∀ x z, (H x z).im = 0) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hv' : 0 ≤ v') :
    (∀ x, (wideC d v' x x).im = wideLam d v' * ∑ a, ‖wideC d v' a x‖ ^ 2) ∧
      (∀ x, 0 < (wideG d v' x x).im) ∧ ∀ a b, wideC d v' a b = wideC d v' b a := by
  obtain ⟨hw, hdet, him⟩ := step_pencil hH hβ hroot hG hv'
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  have hlam : 0 < wideLam d v' := by
    have := div_nonneg hv' hβ.le
    unfold wideLam
    linarith
  set K := fieldPencil H E d.β (fun x => d.ν x + Complex.I * ((v' / d.β * d.y x : ℝ) : ℂ))
    with hK
  have hcol : ∀ x, (wideG d v' x x).im =
      ∑ z, d.β * (wideLam d v' * d.y z) * ‖wideG d v' z x‖ ^ 2 := fun x => by
    rw [hw, (wide_ward_col hH hdet x).1]
    exact Finset.sum_congr rfl fun z _ => by rw [him]
  refine ⟨fun x => ?_, fun x => ?_, fun a b => ?_⟩
  · rw [step_C_diag (fun a => (hy a).le), Complex.im_ofReal_mul, hcol, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by
      rw [step_normSq_C hβ.le (fun a => (hy a).le)]
      ring
  · have hne : ∃ z, wideG d v' z x ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : (K * K⁻¹) x x = 1 := by rw [mul_nonsing_inv _ hdet, one_apply_eq]
      rw [← hw, Matrix.mul_apply] at h1
      simp [h] at h1
    obtain ⟨z, hz⟩ := hne
    rw [hcol]
    refine Finset.sum_pos' (fun a _ => ?_) ⟨z, Finset.mem_univ _, ?_⟩
    · have := hy a
      positivity
    · have h1 := hy z
      have h2 : 0 < ‖wideG d v' z x‖ := norm_pos_iff.2 hz
      positivity
  · have hsym : wideG d v' a b = wideG d v' b a := by
      rw [hw]
      exact root_resolvent_symm hH hHr hdet b a
    simp only [wideC, of_apply, hsym]
    ring

/-- At a positive root the passive matrix of width `λ = 1 + v'/β` is `C_λ = RG_{v'}R`, and the
passive diagonal is `p_{λ,x} = Im G_{v'}(x, x)/y_x` (§14.2). -/
theorem passDiagStep_passive (H : Matrix (Site l) (Site l) ℂ) (E v' : ℝ) (d : RespData l)
    (hH : H.IsHermitian) (hβ : 0 < d.β) (hm : 0 < d.m) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (hv' : 0 ≤ v') :
    passiveC d.C (wideLam d v') = wideC d v' ∧
      ∀ x, (passiveN d.C (wideLam d v') x x).re / (d.m * d.mass x) =
        (wideG d v' x x).im / d.y x := by
  obtain ⟨hw, hdet, -⟩ := step_pencil hH hβ hroot hG hv'
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  have hGdet : IsUnit d.G.det := by rw [hG]; exact isUnit_nonsing_inv_det _ hroot.1
  set r : Site l → ℂ := fun a => ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) with hr
  have hr0 : ∀ a, r a ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (mul_pos hβ (hy a))).ne'
  set R := diagonal r with hR
  set Ri := diagonal (fun a => (r a)⁻¹) with hRi
  have hRRi : R * Ri = 1 := by
    rw [hR, hRi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a => mul_inv_cancel₀ (hr0 a))
  set Y := diagonal (fun w => ((d.y w : ℝ) : ℂ)) with hY
  have key : ∀ u : ℝ, IsUnit (wideG d u).det →
      (wideG d u)⁻¹ = d.G⁻¹ - (Complex.I * u) • Y →
      (wideC d u)⁻¹ = Ri * d.G⁻¹ * Ri - (Complex.I * ((u / d.β : ℝ) : ℂ)) • 1 ∧
        IsUnit (wideC d u).det := by
    intro u hu hinv
    have h1 : wideC d u * (Ri * (wideG d u)⁻¹ * Ri) = 1 := by
      rw [wide_C_eq d hβ.le u]
      change R * wideG d u * R * (Ri * (wideG d u)⁻¹ * Ri) = 1
      calc R * wideG d u * R * (Ri * (wideG d u)⁻¹ * Ri)
          = R * wideG d u * (R * Ri) * (wideG d u)⁻¹ * Ri := by simp only [Matrix.mul_assoc]
        _ = R * (wideG d u * (wideG d u)⁻¹) * Ri := by
            rw [hRRi, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv _ hu, Matrix.mul_one, hRRi]
    refine ⟨?_, isUnit_det_of_right_inverse h1⟩
    rw [inv_eq_right_inv h1, hinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    have h2 : Ri * Y * Ri = ((d.β : ℂ)⁻¹) • (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hRi, hY, diagonal_mul_diagonal, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg diagonal (funext fun a => ?_)
      have h3 : r a * r a = (d.β : ℂ) * (d.y a : ℂ) := by
        simp only [hr]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ (hy a)).le, Complex.ofReal_mul]
      have h4 : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy a).ne'
      have h5 : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      calc (r a)⁻¹ * (d.y a : ℂ) * (r a)⁻¹ = (d.y a : ℂ) / (r a * r a) := by
            field_simp
        _ = (d.β : ℂ)⁻¹ := by
            rw [h3]
            field_simp
    rw [h2, smul_smul]
    congr 2
    push_cast
    ring
  have hG0 : wideG d 0 = d.G := wide_G0 d hGdet
  have hwu : IsUnit (wideG d v').det := by
    rw [hw]
    exact isUnit_nonsing_inv_det _ hdet
  have hwinv : (wideG d v')⁻¹ = d.G⁻¹ - (Complex.I * v') • Y := by
    have h1 : wideG d v' = (d.G⁻¹ - (Complex.I * v') • Y)⁻¹ := rfl
    have h2 : IsUnit (d.G⁻¹ - (Complex.I * v') • Y).det := by
      rw [wide_shift (H := H) d hβ hroot.1 hG v' d.y]
      exact hdet
    rw [h1, nonsing_inv_nonsing_inv _ h2]
  have h0 := key 0 (by rw [hG0]; exact hGdet) (by rw [hG0]; simp)
  have hv := key v' hwu hwinv
  have hC0 : wideC d 0 = d.C := by
    ext a b
    simp only [wideC, RespData.C, of_apply, hG0]
  have hpass : passiveC d.C (wideLam d v') = wideC d v' := by
    have h1 : d.C⁻¹ - (Complex.I * ((wideLam d v' - 1 : ℝ) : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ) =
        (wideC d v')⁻¹ := by
      rw [← hC0, h0.1, hv.1]
      simp [wideLam]
    unfold passiveC
    rw [h1, nonsing_inv_nonsing_inv _ hv.2]
  refine ⟨hpass, fun x => ?_⟩
  have hN : (passiveN d.C (wideLam d v') x x).re = (wideC d v' x x).im := by
    unfold passiveN
    rw [hpass, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
      Complex.star_def, Complex.sub_conj]
    have h2 : (2 * Complex.I)⁻¹ * (((2 * (wideC d v' x x).im : ℝ) : ℂ) * Complex.I) =
        ((wideC d v' x x).im : ℂ) := by
      have := Complex.I_ne_zero
      push_cast
      field_simp
    rw [h2, Complex.ofReal_re]
  rw [hN, step_C_diag (fun a => (hy a).le), Complex.im_ofReal_mul, wide_mmass d hm]
  have := (hy x).ne'
  have := hβ.ne'
  field_simp

end State

/-! ### The width-one column -/

/-- `‖∑_k v_k‖_{4,c} ≤ ∑_k‖v_k‖_{4,c}`. -/
private theorem step_w4_sum {ι : Type*} (s : Finset ι) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (v : ι → Site l → ℂ) : wNorm 4 c (∑ k ∈ s, v k) ≤ ∑ k ∈ s, wNorm 4 c (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : wNorm 4 c (0 : Site l → ℂ) = 0 := by
      have h4 := passDiagBase_w4_pow c hc (0 : Site l → ℂ)
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, Finset.sum_const_zero] at h4
      exact eq_zero_of_pow_eq_zero h4
    simp [h]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (passDiagBase_w4_add c hc _ _).trans (add_le_add le_rfl ih)

/-- The interpolation `min(A, B) ≤ A^{1/5}B^{4/5}` for `B` the diagonal bound at the width `4^k`:
it leaves the factor `(2^{−1/10})^k` after the window weight `2^{k/2}`. -/
private theorem step_min_le {A KP r α : ℝ} (hA : 0 ≤ A) (hKP : 0 ≤ KP) (hα : 0 ≤ α)
    (hr0 : 0 < r) (hr : r ^ 10 = 1 / 2) (k : ℕ) (h1 : α ≤ A)
    (h2 : α ^ 4 ≤ KP / ((2 : ℝ) ^ k) ^ 3) :
    α * Real.sqrt ((2 : ℝ) ^ k) ≤ (A * KP) ^ (1 / 5 : ℝ) * r ^ k := by
  have h20 : (0 : ℝ) < 2 ^ k := by positivity
  set s := Real.sqrt ((2 : ℝ) ^ k) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt h20.le
  have hr2 : r ^ (10 * k) = 1 / (2 : ℝ) ^ k := by
    rw [pow_mul, hr, div_pow, one_pow]
  have h5 : (α * s) ^ 5 ≤ A * KP * (r ^ k) ^ 5 := by
    have h3 : (r ^ k) ^ 5 = 1 / s := by
      have h4 : ((r ^ k) ^ 5) ^ 2 = (1 / s) ^ 2 := by
        rw [← pow_mul, ← pow_mul, show k * (5 * 2) = 10 * k by ring, hr2, div_pow, one_pow, hs2]
      exact (sq_eq_sq₀ (by positivity) (by positivity)).1 h4
    have hs1 : 0 < s := Real.sqrt_pos.2 h20
    have h6 : α ^ 4 * s ^ 6 ≤ KP := by
      have h7 : s ^ 6 = ((2 : ℝ) ^ k) ^ 3 := by rw [← hs2, ← pow_mul]
      rw [h7]
      exact (le_div_iff₀ (by positivity)).1 h2
    have h8 : α ^ 5 * s ^ 6 ≤ A * KP := by
      calc α ^ 5 * s ^ 6 = α * (α ^ 4 * s ^ 6) := by ring
        _ ≤ A * KP := mul_le_mul h1 h6 (by positivity) hA
    rw [h3, mul_pow, mul_one_div, le_div_iff₀ hs1]
    calc α ^ 5 * s ^ 5 * s = α ^ 5 * s ^ 6 := by ring
      _ ≤ A * KP := h8
  have hAKP : 0 ≤ A * KP := mul_nonneg hA hKP
  have h9 : ((A * KP) ^ (1 / 5 : ℝ) * r ^ k) ^ 5 = A * KP * (r ^ k) ^ 5 := by
    rw [mul_pow, ← Real.rpow_natCast ((A * KP) ^ (1 / 5 : ℝ)), ← Real.rpow_mul hAKP]
    norm_num
  rw [← h9] at h5
  exact (pow_le_pow_iff_left₀ (mul_nonneg hα hs0)
    (mul_nonneg (Real.rpow_nonneg hAKP _) (by positivity)) (by norm_num : (5 : ℕ) ≠ 0)).1 h5

/-- The width-one column of §14.2 from the diagonal bound: if `‖C‖_{2→4,c} ≤ A` and
`(N_w)_{yy} ≤ PKc_y` at every width and site, then
`‖Ce_x‖_{4,c} ≤ 4(AKP)^{1/5}√P/(1 − r)·√(Kc_x)` with `r^{10} = 1/2`. -/
theorem passDiagStep_columnOne (R : Matrix (Site l) (Site l) ℂ) (hR : R.IsHermitian)
    (C : Matrix (Site l) (Site l) ℂ)
    (hC : C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹) (c : Site l → ℝ)
    (hc : ∀ a, 0 < c a) (K P A r : ℝ) (hK : 0 ≤ K) (hP0 : 0 ≤ P) (hA0 : 0 ≤ A)
    (hP : ∀ w : ℝ, 1 ≤ w → ∀ y, (passiveN C w y y).re ≤ P * (K * c y))
    (hA : ∀ v, wNorm 4 c (C *ᵥ v) ≤ A * wNorm 2 c v) (hr0 : 0 < r) (hr : r ^ 10 = 1 / 2)
    (x : Site l) :
    wNorm 4 c (fun z => C z x) ≤
      4 * ((A * K * P) ^ (1 / 5 : ℝ) * Real.sqrt P / (1 - r)) * Real.sqrt (K * c x) := by
  obtain ⟨hr1, -⟩ := passDiagBase_root_ten hr0 hr
  obtain ⟨U, hU, hU', lam, hRU⟩ := passDiagBase_spec R hR
  have hne : ∀ (j : Site l) (w : ℝ), 0 < w → (lam j : ℂ) - Complex.I * (w : ℂ) ≠ 0 := by
    intro j w hw h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne1 : ∀ j : Site l, (lam j : ℂ) - Complex.I ≠ 0 := fun j => by
    simpa using hne j 1 one_pos
  have hres : ∀ w : ℝ, 0 < w →
      (R - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ =
        U * diagonal (fun j => ((lam j : ℂ) - Complex.I * w)⁻¹) * Uᴴ := by
    intro w hw
    refine inv_eq_right_inv ?_
    rw [passDiagBase_udiag_const U hU, hRU, passDiagBase_udiag_sub,
      passDiagBase_udiag_mul U hU']
    have h1 : (fun k => ((lam k : ℂ) - Complex.I * w) * ((lam k : ℂ) - Complex.I * w)⁻¹) =
        fun _ => (1 : ℂ) := funext fun k => mul_inv_cancel₀ (hne k w hw)
    rw [h1, diagonal_one, Matrix.mul_one, hU]
  have hCU : C = U * diagonal (fun j => ((lam j : ℂ) - Complex.I)⁻¹) * Uᴴ := by
    have h := hres 1 one_pos
    simp only [Complex.ofReal_one, mul_one] at h
    rw [hC, h]
  -- the windows `4^k ≤ λ² + 1 < 4^{k+1}`
  set idx : Site l → ℕ := fun j => Nat.log 4 ⌊lam j ^ 2 + 1⌋₊ with hidx
  have hwin : ∀ j, ((2 : ℝ) ^ idx j) ^ 2 ≤ lam j ^ 2 + 1 ∧
      lam j ^ 2 + 1 < 4 * ((2 : ℝ) ^ idx j) ^ 2 := by
    intro j
    have h1 : (1 : ℝ) ≤ lam j ^ 2 + 1 := by nlinarith [sq_nonneg (lam j)]
    have hfl : ⌊lam j ^ 2 + 1⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊lam j ^ 2 + 1⌋₊ := Nat.le_floor (by simpa using h1)
      omega
    have h4 : ((2 : ℝ) ^ idx j) ^ 2 = (4 : ℝ) ^ idx j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    constructor
    · have h2 := Nat.pow_log_le_self 4 hfl
      have h3 : ((4 ^ idx j : ℕ) : ℝ) ≤ (⌊lam j ^ 2 + 1⌋₊ : ℝ) := by exact_mod_cast h2
      push_cast at h3
      exact h3.trans (Nat.floor_le (by linarith))
    · have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) ⌊lam j ^ 2 + 1⌋₊
      have h3 : ⌊lam j ^ 2 + 1⌋₊ + 1 ≤ 4 ^ (idx j + 1) := h2
      have h5 : (⌊lam j ^ 2 + 1⌋₊ : ℝ) + 1 ≤ (4 : ℝ) ^ (idx j + 1) := by exact_mod_cast h3
      have h6 := Nat.lt_floor_add_one (lam j ^ 2 + 1)
      rw [pow_succ (4 : ℝ)] at h5
      linarith
  set S := Finset.univ.image idx with hS
  set θ : ℕ → Site l → ℂ := fun k j => if idx j = k then
    ((lam j : ℂ) - Complex.I * (((2 : ℝ) ^ k : ℝ) : ℂ)) / ((lam j : ℂ) - Complex.I) else 0 with hθ
  set e : Site l → ℂ := Pi.single x 1 with he
  set wk : ℕ → Site l → ℂ := fun k => (U * diagonal (θ k) * Uᴴ) *ᵥ e with hwk
  set Cw : ℕ → Matrix (Site l) (Site l) ℂ := fun k => passiveC C ((2 : ℝ) ^ k) with hCw
  have h2k : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k => one_le_pow₀ (by norm_num)
  have hCwU : ∀ k, Cw k =
      U * diagonal (fun j => ((lam j : ℂ) - Complex.I * (((2 : ℝ) ^ k : ℝ) : ℂ))⁻¹) * Uᴴ := by
    intro k
    have hw0 : (0 : ℝ) < 2 ^ k := by positivity
    obtain ⟨U', lam', -, -, -, hinv, -⟩ := passDiagBase_passive R hR C hC
    rw [← hres _ hw0]
    simp only [hCw, passiveC]
    rw [hinv]
    congr 1
    rw [sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  have hsum : (fun z => C z x) = ∑ k ∈ S, Cw k *ᵥ wk k := by
    have h1 : ∀ k, Cw k *ᵥ wk k = (U * diagonal (fun j => if idx j = k then
        ((lam j : ℂ) - Complex.I)⁻¹ else 0) * Uᴴ) *ᵥ e := by
      intro k
      simp only [hwk]
      rw [hCwU, Matrix.mulVec_mulVec, passDiagBase_udiag_mul U hU']
      congr 3
      refine congrArg diagonal (funext fun j => ?_)
      simp only [hθ]
      split_ifs
      · rw [div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ (hne j _ (by positivity : (0 : ℝ) < 2 ^ k)), one_mul]
      · rw [mul_zero]
    rw [passDiagBase_col_eq]
    simp only [h1]
    rw [← Matrix.sum_mulVec, ← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 3
    rw [hCU]
    congr 2
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq]
      rw [Finset.sum_ite_eq]
      simp [hS]
    · simp [diagonal_apply_ne _ hab]
  -- the mass of a window
  have hmassk : ∀ k, ∑ a, ‖wk k a‖ ^ 2 ≤ 10 * (2 : ℝ) ^ k * (P * (K * c x)) := by
    intro k
    have hw0 : (0 : ℝ) < 2 ^ k := by positivity
    have hcoord : ∀ f : Site l → ℂ, ∑ a, ‖((U * diagonal f * Uᴴ) *ᵥ e) a‖ ^ 2 =
        ∑ j, ‖f j‖ ^ 2 * ‖U x j‖ ^ 2 := by
      intro f
      have e1 : (U * diagonal f * Uᴴ) *ᵥ e = U *ᵥ (diagonal f *ᵥ (Uᴴ *ᵥ e)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [e1, passDiagBase_unitary_norm U hU']
      refine Finset.sum_congr rfl fun j _ => ?_
      have e2 : (Uᴴ *ᵥ e) j = star (U x j) := by
        rw [he, ← passDiagBase_col_eq]
        rfl
      rw [mulVec_diagonal, e2, norm_mul, norm_star, mul_pow]
    have hN : (passiveN C ((2 : ℝ) ^ k) x x).re =
        ∑ j, (2 : ℝ) ^ k / (lam j ^ 2 + ((2 : ℝ) ^ k) ^ 2) * ‖U x j‖ ^ 2 := by
      have hcw := passDiagBase_col_w2 R hR C hC c hw0 x
      rw [eq_div_iff hw0.ne', passDiagBase_w2_sq] at hcw
      have hcol : ∑ a, ‖passiveC C ((2 : ℝ) ^ k) a x‖ ^ 2 =
          ∑ a, ‖(passiveC C ((2 : ℝ) ^ k) *ᵥ e) a‖ ^ 2 := by
        rw [he, ← passDiagBase_col_eq]
      have h1 : passiveC C ((2 : ℝ) ^ k) = Cw k := rfl
      rw [← hcw, hcol, h1, hCwU, hcoord, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_inv, inv_pow, passDiagBase_norm_sq]
      ring
    have hb := hP ((2 : ℝ) ^ k) (h2k k) x
    rw [hN] at hb
    simp only [hwk]
    rw [hcoord]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 10 * 2 ^ k))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hrhs : (0 : ℝ) ≤ 10 * 2 ^ k * (2 ^ k / (lam j ^ 2 + (2 ^ k) ^ 2) * ‖U x j‖ ^ 2) := by
      positivity
    simp only [hθ]
    split_ifs with hj
    swap
    · simpa using hrhs
    obtain ⟨hl, hu⟩ := hwin j
    rw [hj] at hl hu
    have hn1 : ‖(lam j : ℂ) - Complex.I‖ ^ 2 = lam j ^ 2 + 1 := by
      have := passDiagBase_norm_sq (lam j) 1
      simpa using this
    have hn : ‖((lam j : ℂ) - Complex.I * (((2 : ℝ) ^ k : ℝ) : ℂ)) /
        ((lam j : ℂ) - Complex.I)‖ ^ 2 = (lam j ^ 2 + (2 ^ k) ^ 2) / (lam j ^ 2 + 1) := by
      rw [norm_div, div_pow, passDiagBase_norm_sq, hn1]
    rw [hn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hd1 : (0 : ℝ) < lam j ^ 2 + 1 := by positivity
    have hd2 : (0 : ℝ) < lam j ^ 2 + (2 ^ k) ^ 2 := by positivity
    rw [show 10 * (2 : ℝ) ^ k * (2 ^ k / (lam j ^ 2 + (2 ^ k) ^ 2)) =
      10 * (2 ^ k) ^ 2 / (lam j ^ 2 + (2 ^ k) ^ 2) by ring,
      div_le_div_iff₀ hd1 hd2]
    have h1 : lam j ^ 2 + (2 ^ k) ^ 2 ≤ 2 * (lam j ^ 2 + 1) := by linarith
    have h2 : lam j ^ 2 + (2 ^ k) ^ 2 ≤ 5 * (2 ^ k) ^ 2 := by linarith
    calc (lam j ^ 2 + (2 ^ k) ^ 2) * (lam j ^ 2 + (2 ^ k) ^ 2)
        ≤ 5 * (2 ^ k) ^ 2 * (2 * (lam j ^ 2 + 1)) := mul_le_mul h2 h1 hd2.le (by positivity)
      _ = 10 * (2 ^ k) ^ 2 * (lam j ^ 2 + 1) := by ring
  -- one window
  set κ : ℝ := (A * (K * P)) ^ (1 / 5 : ℝ) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (mul_nonneg hA0 (mul_nonneg hK hP0)) _
  set T : ℝ := Real.sqrt (10 * P * (K * c x)) with hT
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hone : ∀ k, wNorm 4 c (Cw k *ᵥ wk k) ≤ κ * r ^ k * T := by
    intro k
    have hw0 : (0 : ℝ) < 2 ^ k := by positivity
    set α : ℝ := min A ((K * P / ((2 : ℝ) ^ k) ^ 3) ^ (1 / 4 : ℝ)) with hα
    have hQ : 0 ≤ K * P / ((2 : ℝ) ^ k) ^ 3 := div_nonneg (mul_nonneg hK hP0) (by positivity)
    have hα0 : 0 ≤ α := le_min hA0 (Real.rpow_nonneg hQ _)
    have hα4 : ((K * P / ((2 : ℝ) ^ k) ^ 3) ^ (1 / 4 : ℝ)) ^ 4 =
        K * P / ((2 : ℝ) ^ k) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ]
      norm_num
    have hW : 0 ≤ wNorm 2 c (wk k) := passDiagBase_wNorm_nonneg 2 c hc _
    have hb1 : wNorm 4 c (Cw k *ᵥ wk k) ≤ A * wNorm 2 c (wk k) :=
      passDiagBase_op24_one R hR C hC c hc hA0 hA (h2k k) _
    have hb2 : wNorm 4 c (Cw k *ᵥ wk k) ≤
        (K * P / ((2 : ℝ) ^ k) ^ 3) ^ (1 / 4 : ℝ) * wNorm 2 c (wk k) := by
      have h := passDiagBase_op24_two R hR C hC c hc K P hK hP0 hw0
        (fun y => hP _ (h2k k) y) (wk k)
      rw [← hα4, ← mul_pow] at h
      exact (pow_le_pow_iff_left₀ (passDiagBase_wNorm_nonneg 4 c hc _)
        (mul_nonneg (Real.rpow_nonneg hQ _) hW) (by norm_num : (4 : ℕ) ≠ 0)).1 h
    have hb : wNorm 4 c (Cw k *ᵥ wk k) ≤ α * wNorm 2 c (wk k) := by
      rw [hα, min_mul_of_nonneg _ _ hW]
      exact le_min hb1 hb2
    have hwk2 : wNorm 2 c (wk k) ≤ Real.sqrt ((2 : ℝ) ^ k) * T := by
      have h1 : wNorm 2 c (wk k) ^ 2 ≤ (Real.sqrt ((2 : ℝ) ^ k) * T) ^ 2 := by
        rw [passDiagBase_w2_sq, mul_pow, Real.sq_sqrt hw0.le, hT, Real.sq_sqrt
          (mul_nonneg (by positivity) (mul_nonneg hK (hc x).le))]
        exact (hmassk k).trans (le_of_eq (by ring))
      exact (pow_le_pow_iff_left₀ hW (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h1
    have hmin := step_min_le hA0 (mul_nonneg hK hP0) hα0 hr0 hr k (min_le_left _ _)
      ((pow_le_pow_left₀ hα0 (min_le_right _ _) 4).trans hα4.le)
    calc wNorm 4 c (Cw k *ᵥ wk k) ≤ α * (Real.sqrt ((2 : ℝ) ^ k) * T) :=
          hb.trans (mul_le_mul_of_nonneg_left hwk2 hα0)
      _ = α * Real.sqrt ((2 : ℝ) ^ k) * T := by ring
      _ ≤ κ * r ^ k * T := mul_le_mul_of_nonneg_right hmin hT0
  have hgeo : ∑ k ∈ S, r ^ k ≤ 1 / (1 - r) := by
    have h := Summable.sum_le_tsum S (fun k _ => by positivity)
      (summable_geometric_of_lt_one hr0.le hr1)
    rwa [tsum_geometric_of_lt_one hr0.le hr1, ← one_div] at h
  have hTle : T ≤ 4 * Real.sqrt P * Real.sqrt (K * c x) := by
    have hKc : 0 ≤ K * c x := mul_nonneg hK (hc x).le
    rw [hT, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]
    have h4 : Real.sqrt 10 ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    gcongr
  have h1r : 0 < 1 - r := by linarith
  calc wNorm 4 c (fun z => C z x) ≤ ∑ k ∈ S, wNorm 4 c (Cw k *ᵥ wk k) := by
        rw [hsum]
        exact step_w4_sum S c hc _
    _ ≤ ∑ k ∈ S, κ * r ^ k * T := Finset.sum_le_sum fun k _ => hone k
    _ = κ * (∑ k ∈ S, r ^ k) * T := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ κ * (1 / (1 - r)) * (4 * Real.sqrt P * Real.sqrt (K * c x)) := by
        gcongr
    _ = 4 * ((A * K * P) ^ (1 / 5 : ℝ) * Real.sqrt P / (1 - r)) * Real.sqrt (K * c x) := by
        rw [hκ, show A * (K * P) = A * K * P by ring]
        ring

/-! ### The logarithm along the branch -/

section Log

variable {γ : ℝ} {p : (Site l → ℝ) × ℝ}

/-- The generator `∂_s h + (β/2)∑_j∂²_jh` of a real function `h` of the state. -/
local macro "genR " γ:term:max ppSpace h:term:max ppSpace p:term:max : term =>
  `(deriv (fun s => $h (($p).1, s)) ($p).2 + remVar $γ ($p).2 / 2 *
    ∑ j, iteratedFDeriv ℝ 2 (fun Z => $h (Z, ($p).2)) ($p).1 (fun _ => Pi.single j 1))

/-- The two slices of a function that is `C²` at the state. -/
private theorem step_slices {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : (Site l → ℝ) × ℝ → E'} (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 ∧ ContDiffAt ℝ 2 (fun s => F (p.1, s)) p.2 :=
  ⟨hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const),
    hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)⟩

/-- On a real function the generator is the real generator. -/
private theorem step_gen_ofReal {h : (Site l → ℝ) × ℝ → ℝ} (hh : ContDiffAt ℝ 2 h p) :
    gen γ (fun q => ((h q : ℝ) : ℂ)) p = ((genR γ h p : ℝ) : ℂ) := by
  obtain ⟨hZ, hs⟩ := step_slices hh
  have h1 := ((hs.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).deriv
  have hZc : ContDiffAt ℝ 2 (fun Z => ((h (Z, p.2) : ℝ) : ℂ)) p.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p.1 hZ
  have h2 : ∀ j : Site l,
      iteratedFDeriv ℝ 2 (fun Z => ((h (Z, p.2) : ℝ) : ℂ)) p.1 (fun _ => Pi.single j 1) =
        ((iteratedFDeriv ℝ 2 (fun Z => h (Z, p.2)) p.1 (fun _ => Pi.single j 1) : ℝ) : ℂ) :=
    fun j => (wide_jet_unique (wide_jet_line hZc (Pi.single j (1 : ℝ)))
      (wide_jet_ofReal (wide_jet_line hZ (Pi.single j (1 : ℝ))))).2
  simp only [gen, h1, h2]
  push_cast
  rfl

/-- The jet of the logarithm of a positive function. -/
private theorem step_jet_log {g : ℝ → ℝ} {a b : ℝ} (h : Jet2 g a b) (h0 : 0 < g 0) :
    Jet2 (fun t => Real.log (g t)) (a / g 0) (b / g 0 - (a / g 0) ^ 2) := by
  obtain ⟨g', hev, hg0, hg2⟩ := h
  have hgd : HasDerivAt g (g' 0) 0 := hev.self_of_nhds
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t := hgd.continuousAt.eventually (lt_mem_nhds h0)
  refine ⟨fun t => g' t / g t, ?_, by beta_reduce; rw [hg0], ?_⟩
  · filter_upwards [hev, hpos] with t h1 h2
    exact h1.log h2.ne'
  · have := hg2.div hgd h0.ne'
    convert this using 1
    rw [hg0]
    field_simp

/-- The chain rule of the logarithm: the derivative along `Z_j` and the generator. -/
private theorem step_log {h : (Site l → ℝ) × ℝ → ℝ} (hh : ContDiffAt ℝ 2 h p) (hpos : 0 < h p) :
    (∀ j : Site l, fderiv ℝ (fun Z => Real.log (h (Z, p.2))) p.1 (Pi.single j 1) =
      fderiv ℝ (fun Z => h (Z, p.2)) p.1 (Pi.single j 1) / h p) ∧
    genR γ (fun q => Real.log (h q)) p = genR γ h p / h p -
      remVar γ p.2 / 2 * ∑ j, (fderiv ℝ (fun Z => h (Z, p.2)) p.1 (Pi.single j 1) / h p) ^ 2 := by
  obtain ⟨hZ, hs⟩ := step_slices hh
  have hlZ : ContDiffAt ℝ 2 (fun Z => Real.log (h (Z, p.2))) p.1 := hZ.log hpos.ne'
  have hj : ∀ j : Site l, _ := fun j => by
    have h1 := step_jet_log (wide_jet_line hZ (Pi.single j (1 : ℝ)))
      (by simpa using hpos)
    have h2 := wide_jet_unique (wide_jet_line hlZ (Pi.single j (1 : ℝ))) h1
    simpa using h2
  refine ⟨fun j => (hj j).1, ?_⟩
  have hd : deriv (fun s => Real.log (h (p.1, s))) p.2 =
      deriv (fun s => h (p.1, s)) p.2 / h p :=
    ((hs.differentiableAt (by norm_num)).hasDerivAt.log hpos.ne').deriv
  simp only [hd, fun j => (hj j).2, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- The derivative along `Z_j` and the generator of `Im A + c Im B`. -/
private theorem step_im_add {A B : (Site l → ℝ) × ℝ → ℂ} (c : ℝ) (hA : ContDiffAt ℝ 2 A p)
    (hB : ContDiffAt ℝ 2 B p) :
    (∀ j : Site l, fderiv ℝ (fun Z => (A (Z, p.2)).im + c * (B (Z, p.2)).im) p.1
        (Pi.single j 1) =
      (fderiv ℝ (fun Z => A (Z, p.2)) p.1 (Pi.single j 1)).im +
        c * (fderiv ℝ (fun Z => B (Z, p.2)) p.1 (Pi.single j 1)).im) ∧
    genR γ (fun q => (A q).im + c * (B q).im) p =
      (gen γ A p).im + c * (gen γ B p).im := by
  obtain ⟨hAZ, hAs⟩ := step_slices hA
  obtain ⟨hBZ, hBs⟩ := step_slices hB
  have hsum : ContDiffAt ℝ 2 (fun Z => (A (Z, p.2)).im + c * (B (Z, p.2)).im) p.1 :=
    (Complex.imCLM.contDiff.contDiffAt.comp p.1 hAZ).add
      (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p.1 hBZ))
  have hj : ∀ j : Site l, _ := fun j =>
    wide_jet_unique (wide_jet_line hsum (Pi.single j (1 : ℝ)))
      (wide_jet_add (wide_jet_im (wide_jet_line hAZ (Pi.single j (1 : ℝ))))
        (wide_jet_const_mul c (wide_jet_im (wide_jet_line hBZ (Pi.single j (1 : ℝ))))))
  refine ⟨fun j => (hj j).1, ?_⟩
  have him : ∀ {g : ℝ → ℂ} {g₁ : ℂ} {t : ℝ}, HasDerivAt g g₁ t →
      HasDerivAt (fun t => (g t).im) g₁.im t := fun {g g₁ t} h =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hd : deriv (fun s => (A (p.1, s)).im + c * (B (p.1, s)).im) p.2 =
      (deriv (fun s => A (p.1, s)) p.2).im + c * (deriv (fun s => B (p.1, s)) p.2).im :=
    ((him (hAs.differentiableAt (by norm_num)).hasDerivAt).add
      ((him (hBs.differentiableAt (by norm_num)).hasDerivAt).const_mul c)).deriv
  unfold gen
  simp only [hd, fun j => (hj j).2, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_sum]
  ring

/-- The upper drift and the bracket of `log(Im A + .01 Im B) − log Im B` from the drifts and
brackets of `A` and `B`: the nonpositive correction of the first logarithm is discarded. -/
private theorem step_obs (hγ : 0 < γ) {A B : (Site l → ℝ) × ℝ → ℂ} (hA : ContDiffAt ℝ 2 A p)
    (hB : ContDiffAt ℝ 2 B p) (hA0 : 0 < (A p).im) (hB0 : 0 < (B p).im) {t t₀ a c b : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hgA : ‖gen γ A p‖ ≤ t * (A p).im) (hgB : ‖gen γ B p‖ ≤ t₀ * (B p).im)
    (hnA : ∑ j, ‖noiseCoef γ A p j‖ ^ 2 ≤ a * (B p).im ^ 2 + c * (A p).im ^ 2)
    (hnB : ∑ j, ‖noiseCoef γ B p j‖ ^ 2 ≤ b * (B p).im ^ 2) :
    (gen γ (fun q => ((Real.log ((A q).im + 0.01 * (B q).im) : ℝ) : ℂ)) p -
        gen γ (fun q => ((Real.log (B q).im : ℝ) : ℂ)) p).re ≤ t + 2 * t₀ + b / 2 ∧
      ∑ j, ‖noiseCoef γ (fun q => ((Real.log ((A q).im + 0.01 * (B q).im) : ℝ) : ℂ)) p j -
          noiseCoef γ (fun q => ((Real.log (B q).im : ℝ) : ℂ)) p j‖ ^ 2 ≤
        40000 * a + 4 * c + 6 * b := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  set f : (Site l → ℝ) × ℝ → ℝ := fun q => (A q).im + 0.01 * (B q).im with hf
  set y : (Site l → ℝ) × ℝ → ℝ := fun q => 0 + 1 * (B q).im with hy
  have hye : (fun q => Real.log (B q).im) = fun q => Real.log (y q) := by
    funext q
    simp [hy]
  have hfC : ContDiffAt ℝ 2 f p :=
    (Complex.imCLM.contDiff.contDiffAt.comp p hA).add
      (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p hB))
  have hyC : ContDiffAt ℝ 2 y p :=
    contDiffAt_const.add (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p hB))
  have hfp : 0 < f p := by simp only [hf]; linarith
  have hyp : y p = (B p).im := by simp [hy]
  have hyp0 : 0 < y p := hyp ▸ hB0
  obtain ⟨hfd, hfg⟩ := step_im_add (γ := γ) (0.01 : ℝ) hA hB
  have hBye : y = fun q => (B q).im := by
    funext q
    simp [hy]
  have hzero : ContDiffAt ℝ 2 (fun _ : (Site l → ℝ) × ℝ => (0 : ℂ)) p := contDiffAt_const
  obtain ⟨hyd, hyg⟩ := step_im_add (γ := γ) (1 : ℝ) hzero hB
  have hg0 : gen γ (fun _ : (Site l → ℝ) × ℝ => (0 : ℂ)) p = 0 := by
    simp [gen]
  simp only [Complex.zero_im, zero_add, one_mul, fderiv_fun_const, Pi.zero_apply,
    zero_apply, hg0] at hyd hyg
  have hBg : genR γ (fun q => (B q).im) p = (gen γ B p).im := hyg
  have hlf := step_log (γ := γ) hfC hfp
  have hly := step_log (γ := γ) (h := fun q => (B q).im) (hBye ▸ hyC) hB0
  set nA : Site l → ℂ := fun j => noiseCoef γ A p j with hnAd
  set nB : Site l → ℂ := fun j => noiseCoef γ B p j with hnBd
  set sq : ℝ := Real.sqrt (remVar γ p.2) with hsq
  have hsq2 : sq ^ 2 = remVar γ p.2 := Real.sq_sqrt hβ.le
  have hnAim : ∀ j, sq * (fderiv ℝ (fun Z => A (Z, p.2)) p.1 (Pi.single j 1)).im = (nA j).im :=
    fun j => by simp only [hnAd, noiseCoef, Complex.im_ofReal_mul, hsq]
  have hnBim : ∀ j, sq * (fderiv ℝ (fun Z => B (Z, p.2)) p.1 (Pi.single j 1)).im = (nB j).im :=
    fun j => by simp only [hnBd, noiseCoef, Complex.im_ofReal_mul, hsq]
  have hfB : 0.01 * (B p).im ≤ f p := by simp only [hf]; linarith
  have hfA : (A p).im ≤ f p := by simp only [hf]; linarith
  constructor
  · have h1 := step_gen_ofReal (γ := γ) (hfC.log hfp.ne')
    have h2 := step_gen_ofReal (γ := γ) (h := fun q => Real.log (B q).im)
      ((hBye ▸ hyC : ContDiffAt ℝ 2 (fun q => (B q).im) p).log hB0.ne')
    rw [h1, h2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, hlf.2, hly.2, hfg, hBg]
    have hgAim : (gen γ A p).im / f p ≤ t := by
      rw [div_le_iff₀ hfp]
      exact (Complex.im_le_norm _).trans (hgA.trans (mul_le_mul_of_nonneg_left hfA ht))
    have hBim : |(gen γ B p).im| ≤ t₀ * (B p).im := (Complex.abs_im_le_norm _).trans hgB
    have ht₀ : 0 ≤ t₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hBim) hB0
    have h3 : 0.01 * (gen γ B p).im / f p ≤ t₀ := by
      rw [div_le_iff₀ hfp]
      calc 0.01 * (gen γ B p).im ≤ 0.01 * (t₀ * (B p).im) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hBim) (by norm_num)
        _ = t₀ * (0.01 * (B p).im) := by ring
        _ ≤ t₀ * f p := mul_le_mul_of_nonneg_left hfB ht₀
    have h4 : -(t₀) ≤ (gen γ B p).im / (B p).im := by
      rw [le_div_iff₀ hB0]
      have := (abs_le.1 hBim).1
      linarith
    have h5 : remVar γ p.2 / 2 *
        ∑ j, (fderiv ℝ (fun Z => (B (Z, p.2)).im) p.1 (Pi.single j 1) / (B p).im) ^ 2 ≤
        b / 2 := by
      have h6 : ∀ j, fderiv ℝ (fun Z => (B (Z, p.2)).im) p.1 (Pi.single j 1) =
          (fderiv ℝ (fun Z => B (Z, p.2)) p.1 (Pi.single j 1)).im := hyd
      have h7 : remVar γ p.2 / 2 *
          ∑ j, (fderiv ℝ (fun Z => (B (Z, p.2)).im) p.1 (Pi.single j 1) / (B p).im) ^ 2 =
          (∑ j, (nB j).im ^ 2) / (B p).im ^ 2 / 2 := by
        rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h6, ← hnBim, ← hsq2]
        ring
      rw [h7]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) hnB
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have h8 : 0 ≤ remVar γ p.2 / 2 *
        ∑ j, (fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1) / f p) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [add_div]
    linarith
  · have hn : ∀ j, noiseCoef γ (fun q => ((Real.log (f q) : ℝ) : ℂ)) p j -
        noiseCoef γ (fun q => ((Real.log (B q).im : ℝ) : ℂ)) p j =
        ((((nA j).im + 0.01 * (nB j).im) / f p - (nB j).im / (B p).im : ℝ) : ℂ) := by
      intro j
      have hcast : ∀ h : (Site l → ℝ) × ℝ → ℝ, ContDiffAt ℝ 2 h p →
          noiseCoef γ (fun q => ((h q : ℝ) : ℂ)) p j =
            ((sq * fderiv ℝ (fun Z => h (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ) := by
        intro h hh
        have hd := ((step_slices hh).1.differentiableAt (by norm_num)).hasFDerivAt
        have hd2 := (Complex.ofRealCLM.hasFDerivAt.comp p.1 hd).fderiv
        have hd3 : fderiv ℝ (fun Z => ((h (Z, p.2) : ℝ) : ℂ)) p.1 =
            Complex.ofRealCLM.comp (fderiv ℝ (fun Z => h (Z, p.2)) p.1) := hd2
        unfold noiseCoef
        rw [hd3]
        push_cast
        rfl
      rw [hcast (fun q => Real.log (f q)) (hfC.log hfp.ne'),
        hcast (fun q => Real.log (B q).im)
          ((hBye ▸ hyC : ContDiffAt ℝ 2 (fun q => (B q).im) p).log hB0.ne'),
        hlf.1, hly.1, hfd, hyd, ← hnAim, ← hnBim]
      push_cast
      ring
    change ∑ j, ‖noiseCoef γ (fun q => ((Real.log (f q) : ℝ) : ℂ)) p j -
      noiseCoef γ (fun q => ((Real.log (B q).im : ℝ) : ℂ)) p j‖ ^ 2 ≤ _
    simp only [hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsA : ∑ j, (nA j).im ^ 2 ≤ a * (B p).im ^ 2 + c * (A p).im ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) hnA
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have hsB : ∑ j, (nB j).im ^ 2 ≤ b * (B p).im ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) hnB
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have hsq3 : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
      nlinarith [sq_nonneg (u + v)]
    have hsq4 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
      nlinarith [sq_nonneg (u - v)]
    have h1 : ∀ j, (((nA j).im + 0.01 * (nB j).im) / f p - (nB j).im / (B p).im) ^ 2 ≤
        (4 / f p ^ 2) * (nA j).im ^ 2 +
          (0.0004 / f p ^ 2 + 2 / (B p).im ^ 2) * (nB j).im ^ 2 := by
      intro j
      refine (hsq3 _ _).trans ?_
      have h2 := hsq4 (nA j).im (0.01 * (nB j).im)
      have h3 : 2 * (((nA j).im + 0.01 * (nB j).im) / f p) ^ 2 ≤
          2 * ((2 * (nA j).im ^ 2 + 2 * (0.01 * (nB j).im) ^ 2) / f p ^ 2) := by
        rw [div_pow]
        gcongr
      refine (add_le_add h3 le_rfl).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hb0 : 0 ≤ b := nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hsB) (pow_pos hB0 2)
    have hfa : (B p).im ^ 2 / f p ^ 2 ≤ 10000 := by
      rw [div_le_iff₀ (pow_pos hfp 2)]
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 0.01 * (B p).im) hfB 2
      nlinarith
    have hfc : (A p).im ^ 2 / f p ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hfp 2)]
      exact pow_le_pow_left₀ hA0.le hfA 2
    have h4 : 4 / f p ^ 2 * ∑ j, (nA j).im ^ 2 ≤ 40000 * a + 4 * c := by
      refine (mul_le_mul_of_nonneg_left hsA (by positivity)).trans ?_
      have e : 4 / f p ^ 2 * (a * (B p).im ^ 2 + c * (A p).im ^ 2) =
          4 * a * ((B p).im ^ 2 / f p ^ 2) + 4 * c * ((A p).im ^ 2 / f p ^ 2) := by ring
      rw [e]
      have h5 := mul_le_mul_of_nonneg_left hfa (by positivity : (0 : ℝ) ≤ 4 * a)
      have h6 := mul_le_mul_of_nonneg_left hfc (by positivity : (0 : ℝ) ≤ 4 * c)
      linarith
    have h7 : (0.0004 / f p ^ 2 + 2 / (B p).im ^ 2) * ∑ j, (nB j).im ^ 2 ≤ 6 * b := by
      refine (mul_le_mul_of_nonneg_left hsB (by positivity)).trans ?_
      have e : (0.0004 / f p ^ 2 + 2 / (B p).im ^ 2) * (b * (B p).im ^ 2) =
          0.0004 * b * ((B p).im ^ 2 / f p ^ 2) + 2 * b := by
        have := hB0.ne'
        field_simp
      rw [e]
      have h5 := mul_le_mul_of_nonneg_left hfa (by positivity : (0 : ℝ) ≤ 0.0004 * b)
      nlinarith
    linarith

end Log

/-! ### The step unit at a state of the branch -/

/-- `‖M‖ ≤ ζ + e` from `M = diag(z) + (M − diag(z))` with `|z| ≤ ζ`. -/
private theorem step_opNorm {M : Matrix (Site l) (Site l) ℂ} {z : Site l → ℂ} {ζ e : ℝ}
    (hζ : 0 ≤ ζ) (he : 0 ≤ e) (hz : ∀ x, ‖z x‖ ≤ ζ) (hM : OpNormLe (M - diagonal z) e) :
    OpNormLe M (ζ + e) := by
  intro v
  have h1 : M *ᵥ v = diagonal z *ᵥ v + (M - diagonal z) *ᵥ v := by
    rw [← add_mulVec, add_sub_cancel]
  have htri : ∀ u w : Site l → ℂ, Real.sqrt (∑ a, ‖(u + w) a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖u a‖ ^ 2) + Real.sqrt (∑ a, ‖w a‖ ^ 2) := by
    intro u w
    have h := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 w)
    simpa [EuclideanSpace.norm_eq] using h
  set S := ∑ a, ‖v a‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ a, ‖(diagonal z *ᵥ v) a‖ ^ 2 ≤ ζ ^ 2 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz a) 2) (sq_nonneg _)
  have h3 : Real.sqrt (∑ a, ‖(M *ᵥ v) a‖ ^ 2) ≤ (ζ + e) * Real.sqrt S := by
    rw [h1]
    refine (htri _ _).trans ?_
    have h4 : Real.sqrt (∑ a, ‖(diagonal z *ᵥ v) a‖ ^ 2) ≤ ζ * Real.sqrt S := by
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hζ]
    have h5 : Real.sqrt (∑ a, ‖((M - diagonal z) *ᵥ v) a‖ ^ 2) ≤ e * Real.sqrt S := by
      refine (Real.sqrt_le_sqrt (hM v)).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he]
    linarith
  have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, Real.sq_sqrt hS0] at h6

/-- The drift insertion: `|(CVC)_{xx}| ≤ t∑_a|C_{ax}|²` for symmetric `C` and `‖V‖ ≤ t`. -/
private theorem step_insert {C V : Matrix (Site l) (Site l) ℂ} (hC : ∀ a b, C a b = C b a)
    {t : ℝ} (ht : 0 ≤ t) (hV : OpNormLe V t) (x : Site l) :
    ‖(C * V * C) x x‖ ≤ t * ∑ a, ‖C a x‖ ^ 2 := by
  set f : Site l → ℂ := fun a => C a x with hf
  set S := ∑ a, ‖f a‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (C * V * C) x x = ∑ a, f a * (V *ᵥ f) a := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hC x a]
    rfl
  have h2 : Real.sqrt (∑ a, ‖(V *ᵥ f) a‖ ^ 2) ≤ t * Real.sqrt S := by
    refine (Real.sqrt_le_sqrt (hV f)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  rw [h1]
  calc ‖∑ a, f a * (V *ᵥ f) a‖ ≤ ∑ a, ‖f a‖ * ‖(V *ᵥ f) a‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
    _ ≤ Real.sqrt S * Real.sqrt (∑ a, ‖(V *ᵥ f) a‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt S * (t * Real.sqrt S) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = t * S := by
        rw [mul_left_comm, Real.mul_self_sqrt hS0]

/-- `C⁻¹ = L − i` with `L` Hermitian at a positive root (§14.2). -/
theorem passDiagStep_lorentz {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    {d : RespData l} (hβ : 0 < d.β) (hroot : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    ∃ R : Matrix (Site l) (Site l) ℂ, R.IsHermitian ∧
      d.C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ ∧ IsUnit d.C.det := by
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  have hGdet : IsUnit d.G.det := by rw [hG]; exact isUnit_nonsing_inv_det _ hroot.1
  have hGi : d.G⁻¹ = fieldPencil H E d.β d.ν := by rw [hG, nonsing_inv_nonsing_inv _ hroot.1]
  set r : Site l → ℂ := fun a => ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) with hr
  have hr0 : ∀ a, r a ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (mul_pos hβ (hy a))).ne'
  set D := diagonal r with hD
  set Di := diagonal (fun a => (r a)⁻¹) with hDi
  have hDDi : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a => mul_inv_cancel₀ (hr0 a))
  have hC : d.C = D * d.G * D := by
    have h1 : wideC d 0 = d.C := by
      ext a b
      simp only [wideC, RespData.C, of_apply, wide_G0 d hGdet]
    rw [← h1, wide_C_eq d hβ.le 0, wide_G0 d hGdet]
  have h1 : d.C * (Di * d.G⁻¹ * Di) = 1 := by
    rw [hC]
    calc D * d.G * D * (Di * d.G⁻¹ * Di)
        = D * d.G * (D * Di) * d.G⁻¹ * Di := by simp only [Matrix.mul_assoc]
      _ = D * (d.G * d.G⁻¹) * Di := by
          rw [hDDi, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hGdet, Matrix.mul_one, hDDi]
  have hCdet : IsUnit d.C.det := isUnit_det_of_right_inverse h1
  set Q := H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
    diagonal (fun a => ((d.β * (d.ν a).re : ℝ) : ℂ)) with hQ
  have hQh : Q.IsHermitian := by
    refine (hH.sub ?_).sub (isHermitian_diagonal_of_self_adjoint _
      (funext fun a => Complex.conj_ofReal _))
    rw [smul_one_eq_diagonal]
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal E)
  have hDih : Diᴴ = Di := by
    rw [hDi, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun a => ?_)
    simp [hr, Complex.conj_ofReal]
  refine ⟨Di * Q * Di, ?_, ?_, hCdet⟩
  · change (Di * Q * Di)ᴴ = Di * Q * Di
    rw [conjTranspose_mul, conjTranspose_mul, hDih, hQh.eq, Matrix.mul_assoc]
  · have h2 : Di * d.G⁻¹ * Di =
        Di * Q * Di - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
      have h3 : d.G⁻¹ = Q - Complex.I • (D * D) := by
        rw [hGi, hQ, fieldPencil, hD, diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab
          have h4 : r a * r a = (d.β : ℂ) * (d.y a : ℂ) := by
            simp only [hr]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hβ (hy a)).le,
              Complex.ofReal_mul]
          have h5 : d.ν a = ((d.ν a).re : ℂ) + (d.y a : ℂ) * Complex.I :=
            (Complex.re_add_im (d.ν a)).symm
          simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, h4]
          push_cast
          linear_combination (-(d.β : ℂ)) * h5
        · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
      have h6 : Di * (D * D) * Di = 1 := by
        have h7 : Di * D = 1 := by
          rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
          exact congrArg diagonal (funext fun a => inv_mul_cancel₀ (hr0 a))
        rw [← Matrix.mul_assoc, h7, Matrix.one_mul, hDDi]
      rw [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h6]
    rw [← h2, inv_eq_left_inv h1]

/-- The drift and the bracket of the entry `G_{v'}(x, x)` along the branch, from the bound on
`‖V_λ‖`, the column norm of `C_λ` and the response variance. -/
private theorem step_entry {H0 : Matrix (Site l) (Site l) ℂ} (hH0 : RealSym H0)
    {E γ m v' t cu : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    {p : (Site l → ℝ) × ℝ} (hγ : 0 < γ) (hm : 0 < m) (hv' : 0 ≤ v')
    (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U)
    (hdet : IsUnit (1 - (branchData' H0 m E γ ν p).Qd).det) (ht : 0 ≤ t)
    (hV : OpNormLe (wideV (branchData' H0 m E γ ν p) v') t)
    (hu : ∀ a, ∑ j, ‖(branchData' H0 m E γ ν p).u j a‖ ^ 2 ≤ cu) (x : Site l) :
    ‖gen γ (fun q => wideG (branchData' H0 m E γ ν q) v' x x) p‖ ≤
        t / wideLam (branchData' H0 m E γ ν p) v' *
          (wideG (branchData' H0 m E γ ν p) v' x x).im ∧
      ∑ j, ‖noiseCoef γ (fun q => wideG (branchData' H0 m E γ ν q) v' x x) p j‖ ^ 2 ≤
        2 * wNorm 4 (branchData' H0 m E γ ν p).mass
              (fun a => wideC (branchData' H0 m E γ ν p) v' a x) ^ 4 /
            (m * ((branchData' H0 m E γ ν p).β * (branchData' H0 m E γ ν p).y x) ^ 2) +
          2 * cu * (wideG (branchData' H0 m E γ ν p) v' x x).im ^ 2 := by
  have : Fact (RealSym H0) := ⟨hH0⟩
  obtain ⟨hn, hg⟩ := passDiagStep_wideEq l H0 hH0 m E γ v' ν U p hγ hm hv' hν hp hdet
  set d := branchData' H0 m E γ ν p with hd
  have hroot := hν.2.2 p hp
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  have hdm : d.m = m := rfl
  obtain ⟨hW, hpos, hsym⟩ := passDiagStep_ward (respHam' H0 p.1) E v' d (wide_herm p.1)
    (wide_real p.1) hβ hroot rfl hv'
  have hlam : 0 < wideLam d v' := by
    have := div_nonneg hv' hβ.le
    unfold wideLam
    linarith
  have hw : 0 < d.β * d.y x := mul_pos hβ (hy x)
  have hsq : ((Real.sqrt (d.β * d.y x) * Real.sqrt (d.β * d.y x) : ℝ) : ℂ) =
      ((d.β * d.y x : ℝ) : ℂ) := by
    rw [Real.mul_self_sqrt hw.le]
  set S := ∑ a, ‖wideC d v' a x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSG : wideLam d v' * S = d.β * d.y x * (wideG d v' x x).im := by
    rw [← hW x, step_C_diag (fun a => (hy a).le), Complex.im_ofReal_mul]
  have hSG' : S = d.β * d.y x * ((wideG d v' x x).im / wideLam d v') := by
    rw [mul_div_assoc', eq_div_iff hlam.ne', ← hSG, mul_comm]
  constructor
  · have h1 := hg x x
    rw [hsq] at h1
    have h2 := step_insert hsym ht hV x
    rw [← h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, ← hS, hSG'] at h2
    rw [div_mul_eq_mul_div, ← mul_div_assoc']
    exact le_of_mul_le_mul_left (h2.trans_eq (by ring)) hw
  · set e : Site l → ℂ := fun a => wideC d v' a x ^ 2 with he
    have hne : ∀ j, ‖noiseCoef γ (fun q => wideG (branchData' H0 m E γ ν q) v' x x) p j‖ ^ 2 ≤
        (2 * ‖∑ a, e a * d.Zdir j a‖ ^ 2 + 2 * ‖∑ a, e a * wideU d v' j a‖ ^ 2) /
          (d.β * d.y x) ^ 2 := by
      intro j
      have h1 := hn j x x
      rw [hsq] at h1
      have h2 : (wideC d v' * diagonal (d.Zdir j - wideU d v' j) * wideC d v') x x =
          (∑ a, e a * d.Zdir j a) - ∑ a, e a * wideU d v' j a := by
        rw [wide_mdm_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsym x a, Pi.sub_apply]
        simp only [he]
        ring
      rw [h2] at h1
      have h3 := congrArg (fun z : ℂ => ‖z‖) h1
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
        abs_of_pos (hy x)] at h3
      rw [le_div_iff₀ (pow_pos hw 2), ← mul_pow, mul_comm, h3]
      have h4 := norm_sub_le (∑ a, e a * d.Zdir j a) (∑ a, e a * wideU d v' j a)
      refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
      nlinarith [sq_nonneg (‖∑ a, e a * d.Zdir j a‖ - ‖∑ a, e a * wideU d v' j a‖)]
    have hc : ∀ a, 0 < d.mass a := fun a => by
      have h1 : 0 < d.h := div_pos hβ (hdm ▸ hm)
      exact mul_pos h1 (pow_pos (hy a) 2)
    have hZ : ∑ j, ‖∑ a, e a * d.Zdir j a‖ ^ 2 =
        wNorm 4 d.mass (fun a => wideC d v' a x) ^ 4 / m := by
      rw [passDiagBase_w4_pow d.mass hc, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∑ a, e a * d.Zdir j a =
          e j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
        simp only [RespData.Zdir, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      have h2 : 0 < d.m * d.mass j := mul_pos (hdm ▸ hm) (hc j)
      rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        one_pow, Real.sq_sqrt h2.le]
      simp only [he, norm_pow]
      rw [hdm]
      have := (hc j).ne'
      have := hm.ne'
      field_simp
    have hUj : ∀ j, ‖∑ a, e a * wideU d v' j a‖ ^ 2 ≤
        S * ∑ a, ‖wideC d v' a x‖ ^ 2 * (wideLam d v' ^ 2 * ‖d.u j a‖ ^ 2) := by
      intro j
      have h1 : ∀ a, ‖wideU d v' j a‖ ≤ wideLam d v' * ‖d.u j a‖ := by
        intro a
        have h2 : 0 ≤ wideLam d v' - 1 := by
          have := div_nonneg hv' hβ.le
          unfold wideLam
          linarith
        unfold wideU
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg h2]
        have h3 := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (d.u j a)) h2
        linarith
      have h4 : ‖∑ a, e a * wideU d v' j a‖ ≤
          ∑ a, ‖wideC d v' a x‖ * (‖wideC d v' a x‖ * ‖wideU d v' j a‖) := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
        simp only [he, norm_mul, norm_pow]
        ring
      have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => ‖wideC d v' a x‖)
        (fun a => ‖wideC d v' a x‖ * ‖wideU d v' j a‖)
      refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (h5.trans ?_)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hS0
      rw [mul_pow, ← mul_pow (wideLam d v')]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h1 a) 2) (sq_nonneg _)
    have hU : ∑ j, ‖∑ a, e a * wideU d v' j a‖ ^ 2 ≤ cu * (wideLam d v' * S) ^ 2 := by
      refine (Finset.sum_le_sum fun j _ => hUj j).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ a, ∑ j, ‖wideC d v' a x‖ ^ 2 * (wideLam d v' ^ 2 * ‖d.u j a‖ ^ 2) ≤
          ∑ a, ‖wideC d v' a x‖ ^ 2 * (wideLam d v' ^ 2 * cu) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu a) (sq_nonneg _))
          (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h1 hS0).trans_eq ?_
      rw [← Finset.sum_mul, ← hS]
      ring
    refine (Finset.sum_le_sum fun j _ => hne j).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hZ]
    have hw2 : 0 < (d.β * d.y x) ^ 2 := pow_pos hw 2
    rw [div_le_iff₀ hw2]
    have h1 : ∑ j, ‖∑ a, e a * wideU d v' j a‖ ^ 2 ≤
        cu * (d.β * d.y x * (wideG d v' x x).im) ^ 2 := hSG ▸ hU
    have h2 : (2 * wNorm 4 d.mass (fun a => wideC d v' a x) ^ 4 / (m * (d.β * d.y x) ^ 2) +
          2 * cu * (wideG d v' x x).im ^ 2) * (d.β * d.y x) ^ 2 =
        2 * (wNorm 4 d.mass (fun a => wideC d v' a x) ^ 4 / m) +
          2 * (cu * (d.β * d.y x * (wideG d v' x x).im) ^ 2) := by
      have := hm.ne'
      have := hβ.ne'
      have := (hy x).ne'
      field_simp
    rw [h2]
    linarith

/-- The step unit of §14.2 at a state of a branch for `H₀ + diag Z`: with the passive diagonals
provisionally at most `P` at every width, and at most `P_v` at the width `λ = 1 + v'/β`, the
logarithm `log(p_{λ,x} + .01) = log(Im G_{v'}(x, x) + .01y_x) − log y_x` has the upper drift
`(λ − 1)λ^{−3/2}√P_v + C((1 + log M)√ε + √(εP_v) + ε + P³ε^{1/15})` and bracket at most
`C(P³ε^{1/15} + ε)`, `ε = J₀/𝔪`. -/
theorem passDiagStep_bounds (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ m M v' Pv P : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ), RealSym H0 → 0 < γ → 0 < m → 1 < M → IsBranch' H0 E γ ν U →
      p ∈ U → 0 ≤ v' → InvBound (branchData' H0 m E γ ν p) C₀ →
      PolySize (branchData' H0 m E γ ν p) M a → (branchData' H0 m E γ ν p).J 0 ≤ m → 1 ≤ P →
      (∀ w : ℝ, 1 ≤ w → ∀ z, (passiveN (branchData' H0 m E γ ν p).C w z z).re /
        (m * (branchData' H0 m E γ ν p).mass z) ≤ P) →
      (∀ z, (wideG (branchData' H0 m E γ ν p) v' z z).im /
        (branchData' H0 m E γ ν p).y z ≤ Pv) →
      ∀ x : Site l,
        let d := branchData' H0 m E γ ν p
        let lam := wideLam d v'
        let ε := d.J 0 / m
        let A := fun q => wideG (branchData' H0 m E γ ν q) v' x x
        let B := fun q => wideG (branchData' H0 m E γ ν q) 0 x x
        let F := fun q => ((Real.log ((A q).im + 0.01 * (B q).im) : ℝ) : ℂ)
        let Y := fun q => ((Real.log (B q).im : ℝ) : ℂ)
        (gen γ F p - gen γ Y p).re ≤ (lam - 1) / lam * Real.sqrt (Pv / lam) +
            Cst * ((1 + Real.log M) * Real.sqrt ε + Real.sqrt (ε * Pv) + ε +
              P ^ 3 * ε ^ (1 / 15 : ℝ)) ∧
          ∑ j, ‖noiseCoef γ F p j - noiseCoef γ Y p j‖ ^ 2 ≤
            Cst * (P ^ 3 * ε ^ (1 / 15 : ℝ) + ε) ∧
          ((A p).im + 0.01 * (B p).im) / (B p).im =
            (passiveN d.C lam x x).re / (m * d.mass x) + 0.01 := by
  obtain ⟨Cw, hCw, hwb⟩ := warm_wideBounds C₀ a hC₀ ha
  obtain ⟨Cu, hCu, hinv⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨Cmix, -, hwa⟩ := wa_scalar
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / 10 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr10 : r ^ 10 = 1 / 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  obtain ⟨hr1, -⟩ := passDiagBase_root_ten hr0 hr10
  have h1r : 0 < 1 - r := by linarith
  set κ : ℝ := 1250 / (1 - r) ^ 4 with hκ
  have hκ0 : 0 < κ := div_pos (by norm_num) (pow_pos h1r 4)
  refine ⟨5 * Cw + 20 * Cu + 80013 * κ, by positivity, ?_⟩
  intro l _ H0 E γ m M v' Pv P ν U p hH0 hγ hm hM hν hp hv' hIB hPS hJm hP1 hP hPv x d lam ε
    A B F Y
  have : Fact (RealSym H0) := ⟨hH0⟩
  have hroot := hν.2.2 p hp
  have hH : (respHam' H0 p.1).IsHermitian := wide_herm p.1
  have hHr : ∀ x z, (respHam' H0 p.1 x z).im = 0 := wide_real p.1
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ a, 0 < d.y a := fun a => hroot.2.2 a
  have hdm : d.m = m := rfl
  have hm' : 0 < d.m := hm
  have hdG : d.G = (fieldPencil (respHam' H0 p.1) E d.β d.ν)⁻¹ := rfl
  have hGdet : IsUnit d.G.det := by rw [hdG]; exact isUnit_nonsing_inv_det _ hroot.1
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have h1 : 0 < d.h := div_pos hβ hm'
    exact mul_pos h1 (pow_pos (hy a) 2)
  have hRS : RootState d := ⟨hβ, hm', respHam' H0 p.1, E, ⟨hH, hHr⟩, hroot, hdG⟩
  have hL0 : 0 < Real.log M := Real.log_pos hM
  set L : ℝ := 1 + Real.log M with hL
  have hL1 : 1 ≤ L := by linarith
  have hJ0 : 0 ≤ d.J 0 := by
    refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
    simp only [mul_zero, pow_zero, mul_one]
    exact mul_nonneg (hc b).le (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := (div_le_one hm).2 hJm
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  -- the column of `C_λ` from the provisional diagonals
  obtain ⟨R, hR, hCR, hCdet⟩ := passDiagStep_lorentz hH hβ hroot hdG
  set A2 : ℝ := (2 * m * ε ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) with hA2
  have hA0 : 0 ≤ 2 * m * ε ^ (1 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hm.le) (Real.rpow_nonneg hε0 _)
  have hA20 : 0 ≤ A2 := Real.rpow_nonneg hA0 _
  have hA24 : A2 ^ 4 = 2 * m * ε ^ (1 / 3 : ℝ) := by
    rw [hA2, ← Real.rpow_natCast, ← Real.rpow_mul hA0]
    norm_num
  have hA : ∀ v, wNorm 4 d.mass (d.C *ᵥ v) ≤ A2 * wNorm 2 d.mass v := by
    intro v
    have h1 := (hwa l d hRS).1 v
    rw [hdm, show d.J 0 / m = ε from rfl, ← hA24, ← mul_pow] at h1
    exact (pow_le_pow_iff_left₀ (passDiagBase_wNorm_nonneg 4 _ hc _)
      (mul_nonneg hA20 (passDiagBase_wNorm_nonneg 2 _ hc _)) (by norm_num : (4 : ℕ) ≠ 0)).1 h1
  have hP' : ∀ w : ℝ, 1 ≤ w → ∀ z, (passiveN d.C w z z).re ≤ P * (m * d.mass z) := by
    intro w hw z
    exact (div_le_iff₀ (mul_pos hm (hc z))).1 (hP w hw z)
  set X : ℝ := (A2 * m * P) ^ (1 / 5 : ℝ) * Real.sqrt P / (1 - r) with hX
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg (Real.rpow_nonneg
    (mul_nonneg (mul_nonneg hA20 hm.le) hP0) _) (Real.sqrt_nonneg _)) h1r.le
  have hcol : ∀ w : ℝ, 1 ≤ w →
      wNorm 4 d.mass (fun z => passiveC d.C w z x) ≤ 5 * X * Real.sqrt (m * d.mass x) := by
    intro w hw
    have h1 := passDiagStep_columnOne R hR d.C hCR d.mass hc m P A2 r hm.le hP0 hA20 hP' hA
      hr0 hr10 x
    have h2 : passiveC d.C 1 = d.C := by
      unfold passiveC
      simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
      rw [nonsing_inv_nonsing_inv _ hCdet]
    rw [← hX] at h1
    have h3 := passDiagBase_fourth_concrete R hR d.C hCR d.mass hc m P A2 hm.le hP0 hA20 hP' hA
      r hr0 hr10 x (mul_pos hm (hc x)) (4 * X) (by rw [h2]; exact h1) hw
    rw [mul_div_assoc] at hX
    refine h3.trans (le_of_eq ?_)
    rw [show (A2 * m * P) ^ (1 / 5 : ℝ) * Real.sqrt P / (1 - r) = X by rw [hX, mul_div_assoc]]
    ring
  have hB4 : (5 * X) ^ 4 / m ≤ κ * (P ^ 3 * ε ^ (1 / 15 : ℝ)) := by
    set Z : ℝ := (A2 * m * P) ^ (1 / 5 : ℝ) with hZ
    have hAKP : 0 ≤ A2 * m * P := mul_nonneg (mul_nonneg hA20 hm.le) hP0
    have hZ0 : 0 ≤ Z := Real.rpow_nonneg hAKP _
    have hZ5 : Z ^ 5 = A2 * m * P := by
      rw [hZ, ← Real.rpow_natCast, ← Real.rpow_mul hAKP]
      norm_num
    have he5 : (ε ^ (1 / 15 : ℝ)) ^ 5 = ε ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]
      norm_num
    have he0 : 0 ≤ ε ^ (1 / 15 : ℝ) := Real.rpow_nonneg hε0 _
    have hZ4 : Z ^ 4 ≤ 2 * m * ε ^ (1 / 15 : ℝ) * P := by
      refine (pow_le_pow_iff_left₀ (pow_nonneg hZ0 4)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm.le) he0) hP0)
        (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
      have h1 : (Z ^ 4) ^ 5 = 2 * m ^ 5 * ε ^ (1 / 3 : ℝ) * P ^ 4 := by
        rw [← pow_mul, show 4 * 5 = 5 * 4 by norm_num, pow_mul, hZ5, mul_pow, mul_pow, hA24]
        ring
      have h2 : (2 * m * ε ^ (1 / 15 : ℝ) * P) ^ 5 =
          32 * m ^ 5 * ε ^ (1 / 3 : ℝ) * P ^ 5 := by
        rw [mul_pow, mul_pow, mul_pow, he5]
        ring
      rw [h1, h2]
      have h3 : 0 ≤ m ^ 5 * ε ^ (1 / 3 : ℝ) :=
        mul_nonneg (pow_nonneg hm.le 5) (Real.rpow_nonneg hε0 _)
      have h4 : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
      have h5 := mul_le_mul (by linarith : 2 * (m ^ 5 * ε ^ (1 / 3 : ℝ)) ≤
        32 * (m ^ 5 * ε ^ (1 / 3 : ℝ))) h4 (pow_nonneg hP0 4) (by positivity)
      linarith
    have h6 : (5 * X) ^ 4 = 625 * (Z ^ 4 * P ^ 2) / (1 - r) ^ 4 := by
      have h7 : Real.sqrt P ^ 4 = P ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hP0]
      rw [hX, mul_pow, div_pow, mul_pow, h7]
      ring
    rw [div_le_iff₀ hm, h6, hκ]
    have h8 := mul_le_mul_of_nonneg_right hZ4 (pow_nonneg hP0 2)
    calc 625 * (Z ^ 4 * P ^ 2) / (1 - r) ^ 4
        ≤ 625 * (2 * m * ε ^ (1 / 15 : ℝ) * P * P ^ 2) / (1 - r) ^ 4 := by
          gcongr
      _ = 1250 / (1 - r) ^ 4 * (P ^ 3 * ε ^ (1 / 15 : ℝ)) * m := by ring
  -- the two widths
  have hu : ∀ z, ∑ j, ‖d.u j z‖ ^ 2 ≤ Cu * ε :=
    (hinv l (respHam' H0 p.1) E M d hH hHr hβ hm' hM hroot hdG hIB hPS).1
  have hwide : ∀ u Q : ℝ, 0 ≤ u → (∀ z, (wideG d u z z).im / d.y z ≤ Q) →
      OpNormLe (wideV d u) ((wideLam d u - 1) * Real.sqrt (Q / wideLam d u) +
        wideLam d u * (Cw * (L * Real.sqrt ε + Real.sqrt (ε * Q / wideLam d u) + ε))) ∧
      0 ≤ (wideLam d u - 1) * Real.sqrt (Q / wideLam d u) +
        wideLam d u * (Cw * (L * Real.sqrt ε + Real.sqrt (ε * Q / wideLam d u) + ε)) := by
    intro u Q hu0 hQ
    obtain ⟨hz, hV⟩ := hwb l (respHam' H0 p.1) E M u d hH hHr hβ hm' hM hu0 hroot hdG hIB hPS hJm
    have hlam1 : 1 ≤ wideLam d u := by
      have := div_nonneg hu0 hβ.le
      unfold wideLam
      linarith
    have hlam0 : 0 < wideLam d u := by linarith
    have hP2 : ∀ z, wideP d u z = (wideG d u z z).im / d.y z := by
      intro z
      rw [wideP, step_C_diag (fun a => (hy a).le), Complex.im_ofReal_mul, wide_mmass d hm']
      have := (hy z).ne'
      have := hβ.ne'
      field_simp
    have hpos := (passDiagStep_ward (respHam' H0 p.1) E u d hH hHr hβ hroot hdG hu0).2.1
    set S := ⨆ y, wideP d u y with hS
    have hSQ : S ≤ Q := ciSup_le fun z => (hP2 z).le.trans (hQ z)
    have hS0 : 0 ≤ S := by
      have h1 : wideP d u 0 ≤ S :=
        le_ciSup (f := fun y => wideP d u y) (Set.finite_range _).bddAbove 0
      refine le_trans ?_ h1
      rw [hP2]
      exact div_nonneg (hpos 0).le (hy 0).le
    have hQ0 : 0 ≤ Q := hS0.trans hSQ
    have hζ : 0 ≤ (wideLam d u - 1) * Real.sqrt (Q / wideLam d u) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have he : 0 ≤ wideLam d u * (Cw * (L * Real.sqrt ε + Real.sqrt (ε * Q / wideLam d u) + ε)) :=
      mul_nonneg hlam0.le (mul_nonneg hCw.le (by
        have h1 := Real.sqrt_nonneg ε
        have h2 := Real.sqrt_nonneg (ε * Q / wideLam d u)
        have h3 := mul_nonneg (zero_le_one.trans hL1) h1
        linarith))
    have hV' : OpNormLe (wideV d u - diagonal (wideZ d u))
        (wideLam d u * Cw * (L * Real.sqrt ε + Real.sqrt (ε * S / wideLam d u) + ε)) := hV
    refine ⟨step_opNorm (z := wideZ d u) hζ he (fun z => (hz z).trans ?_) ?_, add_nonneg hζ he⟩
    · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith)
      exact div_le_div_of_nonneg_right hSQ hlam0.le
    · intro v
      refine (hV' v).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have h0 : 0 ≤ wideLam d u * Cw *
          (L * Real.sqrt ε + Real.sqrt (ε * S / wideLam d u) + ε) := by
        have h1 := Real.sqrt_nonneg (ε * S / wideLam d u)
        have h3 := mul_nonneg (zero_le_one.trans hL1) (Real.sqrt_nonneg ε)
        exact mul_nonneg (mul_nonneg hlam0.le hCw.le) (by linarith)
      refine pow_le_pow_left₀ h0 ?_ 2
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCw.le) hlam0.le
      have h1 : Real.sqrt (ε * S / wideLam d u) ≤ Real.sqrt (ε * Q / wideLam d u) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSQ hε0)
          hlam0.le)
      linarith
  have hlam0' : wideLam d 0 = 1 := by simp [wideLam]
  have hG0 : wideG d 0 = d.G := wide_G0 d hGdet
  have hB0 : (B p).im = d.y x := by
    change (wideG d 0 x x).im = d.y x
    rw [hG0]
    exact congrArg Complex.im (hroot.2.1 x).symm
  have hQ1 : ∀ z, (wideG d 0 z z).im / d.y z ≤ 1 := by
    intro z
    have h1 : (wideG d 0 z z).im = d.y z := by
      rw [hG0]
      exact congrArg Complex.im (hroot.2.1 z).symm
    rw [h1, div_self (hy z).ne']
  have hdet := hIB.1
  obtain ⟨hVv, htv⟩ := hwide v' Pv hv' hPv
  obtain ⟨hV0, ht0⟩ := hwide 0 1 le_rfl hQ1
  have hgv := step_entry hH0 (cu := Cu * ε) hγ hm hv' hν hp hdet htv hVv hu x
  have hg0 := step_entry hH0 (cu := Cu * ε) hγ hm le_rfl hν hp hdet ht0 hV0 hu x
  obtain ⟨-, hposv, -⟩ := passDiagStep_ward (respHam' H0 p.1) E v' d hH hHr hβ hroot hdG hv'
  have hA0' : 0 < (A p).im := hposv x
  have hB0' : 0 < (B p).im := hB0 ▸ hy x
  have hβy : 0 < d.β * d.y x := mul_pos hβ (hy x)
  have hmc : m * d.mass x = d.β * d.y x ^ 2 := wide_mmass d hm' x
  have hcolw : ∀ u : ℝ, 0 ≤ u →
      2 * wNorm 4 d.mass (fun z => wideC d u z x) ^ 4 / (m * (d.β * d.y x) ^ 2) ≤
        2 * ((5 * X) ^ 4 / m) * d.y x ^ 2 := by
    intro u hu0
    have hlam1 : 1 ≤ wideLam d u := by
      have := div_nonneg hu0 hβ.le
      unfold wideLam
      linarith
    have h1 := hcol _ hlam1
    rw [(passDiagStep_passive (respHam' H0 p.1) E u d hH hβ hm' hroot hdG hu0).1] at h1
    have h2 := pow_le_pow_left₀ (passDiagBase_wNorm_nonneg 4 _ hc _) h1 4
    have h3 : (5 * X * Real.sqrt (m * d.mass x)) ^ 4 = (5 * X) ^ 4 * (d.β * d.y x ^ 2) ^ 2 := by
      rw [mul_pow, show Real.sqrt (m * d.mass x) ^ 4 = (m * d.mass x) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
          Real.sq_sqrt (mul_nonneg hm.le (hc x).le)], hmc]
    rw [h3] at h2
    rw [div_le_iff₀ (mul_pos hm (pow_pos hβy 2))]
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    have := hm.ne'
    field_simp
  have hnA : ∑ j, ‖noiseCoef γ A p j‖ ^ 2 ≤
      2 * ((5 * X) ^ 4 / m) * (B p).im ^ 2 + 2 * (Cu * ε) * (A p).im ^ 2 := by
    rw [hB0]
    exact hgv.2.trans (add_le_add (hcolw v' hv') le_rfl)
  have hnB : ∑ j, ‖noiseCoef γ B p j‖ ^ 2 ≤
      (2 * ((5 * X) ^ 4 / m) + 2 * (Cu * ε)) * (B p).im ^ 2 := by
    rw [hB0, add_mul]
    have h1 : (wideG d 0 x x).im = d.y x := hB0
    refine hg0.2.trans (add_le_add (hcolw 0 le_rfl) ?_)
    rw [← h1]
  have hW0 : 0 ≤ (5 * X) ^ 4 / m := div_nonneg (pow_nonneg (by linarith) 4) hm.le
  have hcu : 0 ≤ Cu * ε := mul_nonneg hCu.le hε0
  have hlam1 : 1 ≤ lam := by
    have := div_nonneg hv' hβ.le
    change 1 ≤ 1 + v' / d.β
    linarith
  have hlam0 : 0 < lam := by linarith
  have hsmA : ContDiffAt ℝ 2 A p := wide_wG_smooth hγ hv' hν hp x x
  have hsmB : ContDiffAt ℝ 2 B p := wide_wG_smooth hγ le_rfl hν hp x x
  have hobs := step_obs hγ hsmA hsmB hA0' hB0' (div_nonneg htv hlam0.le)
    (mul_nonneg (by norm_num) hW0) (mul_nonneg (by norm_num) hcu) hgv.1 hg0.1 hnA hnB
  have hPv0 : 0 ≤ Pv := le_trans (div_nonneg (hposv 0).le (hy 0).le) (hPv 0)
  have hsε := Real.sqrt_nonneg ε
  have hsεP := Real.sqrt_nonneg (ε * Pv)
  have he15 : 0 ≤ P ^ 3 * ε ^ (1 / 15 : ℝ) :=
    mul_nonneg (pow_nonneg hP0 3) (Real.rpow_nonneg hε0 _)
  refine ⟨hobs.1.trans ?_, hobs.2.trans ?_, ?_⟩
  · have h1 : ((lam - 1) * Real.sqrt (Pv / lam) +
          lam * (Cw * (L * Real.sqrt ε + Real.sqrt (ε * Pv / lam) + ε))) / lam =
        (lam - 1) / lam * Real.sqrt (Pv / lam) +
          Cw * (L * Real.sqrt ε + Real.sqrt (ε * Pv / lam) + ε) := by
      field_simp
    have h2 : Real.sqrt (ε * Pv / lam) ≤ Real.sqrt (ε * Pv) :=
      Real.sqrt_le_sqrt (div_le_self (mul_nonneg hε0 hPv0) hlam1)
    have h3 : ((wideLam d 0 - 1) * Real.sqrt (1 / wideLam d 0) +
        wideLam d 0 * (Cw * (L * Real.sqrt ε + Real.sqrt (ε * 1 / wideLam d 0) + ε))) /
          wideLam d 0 = Cw * (L * Real.sqrt ε + Real.sqrt ε + ε) := by
      rw [hlam0']
      simp
    have h4 : Real.sqrt ε ≤ L * Real.sqrt ε := le_mul_of_one_le_left hsε hL1
    change ((lam - 1) * Real.sqrt (Pv / lam) +
          lam * (Cw * (L * Real.sqrt ε + Real.sqrt (ε * Pv / lam) + ε))) / lam +
        2 * (((wideLam d 0 - 1) * Real.sqrt (1 / wideLam d 0) +
          wideLam d 0 * (Cw * (L * Real.sqrt ε + Real.sqrt (ε * 1 / wideLam d 0) + ε))) /
            wideLam d 0) +
        (2 * ((5 * X) ^ 4 / m) + 2 * (Cu * ε)) / 2 ≤ _
    rw [h1, h3]
    have h5 := mul_le_mul_of_nonneg_left h2 hCw.le
    have h6 := mul_le_mul_of_nonneg_left h4 hCw.le
    have hLs : 0 ≤ L * Real.sqrt ε := mul_nonneg (zero_le_one.trans hL1) hsε
    have e1 := mul_nonneg hCu.le hLs
    have e2 := mul_nonneg hCu.le hsεP
    have e3 := mul_nonneg hCu.le he15
    have e4 := mul_nonneg hκ0.le hLs
    have e5 := mul_nonneg hκ0.le hsεP
    have e6 := mul_nonneg hκ0.le hε0
    have e7 := mul_nonneg hκ0.le he15
    have e8 := mul_nonneg hCw.le hsεP
    have e9 := mul_nonneg hCw.le hε0
    have e10 := mul_nonneg hCw.le he15
    have e11 := mul_nonneg hCu.le hε0
    linarith only [h5, h6, hB4, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  · have e3 := mul_nonneg hCu.le he15
    have e10 := mul_nonneg hCw.le he15
    have e9 := mul_nonneg hCw.le hε0
    have e6 := mul_nonneg hκ0.le hε0
    have e7 := mul_nonneg hκ0.le he15
    have e11 := mul_nonneg hCu.le hε0
    linarith only [hB4, e3, e10, e9, e6, e7, e11]
  · rw [hB0]
    change ((wideG d v' x x).im + 0.01 * d.y x) / d.y x =
      (passiveN d.C (wideLam d v') x x).re / (d.m * d.mass x) + 0.01
    rw [(passDiagStep_passive (respHam' H0 p.1) E v' d hH hβ hm' hroot hdG hv').2 x,
      add_div, mul_div_assoc, div_self (hy x).ne', mul_one]

/-! ### Checks -/

/-- The free state on the side-2 torus: `𝔪 = β = 1`, `G = i`, `ν ≡ i`. -/
local notation "stepFree" =>
  (RespData.mk (l := 2) 1 1 (Complex.I • (1 : Matrix (Site 2) (Site 2) ℂ)) fun _ => Complex.I)

end Anderson2D.Stage
