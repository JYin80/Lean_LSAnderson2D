module

public import Anderson2D.SiteTest.Scalar
public import Anderson2D.SiteTest.Coords
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Flow.BaseContinuation

/-!
# The scalar probe bounds for the base `H₀ + diag Z`

Regularity of the coordinates of the state for a real symmetric base matrix, and the generator
and bracket bounds (7.14), (7.15) of the probe ratios for that base.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Probe

section Aux

variable {l : ℕ} [NeZero l]

open Filter Topology

/-! ### The base `H₀ + diag Z` at a state of the root domain -/

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem sb_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem sb_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

omit [NeZero l] in
/-- The pencil of a state is the base part plus a diagonal. -/
private theorem sb_pencil (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) (E β : ℝ)
    (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

/-- At a state of the root domain the root field is a gapped positive root. -/
private theorem sb_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  refine ⟨he ▸ hν.1, q, hν.2.1, hν.2.2.1, ?_⟩
  unfold stateG'
  rw [he]
  exact hν.2.2.2

/-- The entries of the root field are `C²` at a state of the root domain. -/
private theorem sb_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' x) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  exact (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) x).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)

/-- `y_a = Im ν_a` is `C²` at a state of the root domain. -/
private theorem sb_y_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (rootField' H0 E γ p' a).im) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (sb_smooth hH hγ hp a)

/-- The resolvent of a state through the pencil. -/
private theorem sb_stateG (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    stateG' H0 E γ p = ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField' H0 E γ p x))⁻¹ := by
  rw [stateG', sb_pencil]

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are `C²` at a state of the root domain. -/
private theorem sb_stateG_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * rootField' H0 E γ p' x with hw
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have hν : ContDiffAt ℝ 2 (rootField' H0 E γ) p :=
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
    have := (sb_root hH hγ hp).1.1
    rw [sb_pencil] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => stateG' H0 E γ p' a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, sb_stateG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-! ### Calculus of the noise coefficient and the generator -/

/-- The `Z`-slice of a function that is `C²` at a state is `C²`. -/
private theorem sbc_sliceZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The `s`-slice of a function that is `C²` at a state is differentiable. -/
private theorem sbc_sliceS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The complex lift of a real function that is `C²` at a state is `C²`. -/
private theorem sbc_ofReal {f : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ((f p' : ℝ) : ℂ)) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p hf

/-- Composition with a real-linear map commutes with the first two derivatives. -/
private theorem sbc_clmZ (L : ℂ →L[ℝ] ℂ) {f : (Site l → ℝ) → ℂ} {x : Site l → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (v : Site l → ℝ) :
    fderiv ℝ (fun Z => L (f Z)) x v = L (fderiv ℝ f x v) ∧
      iteratedFDeriv ℝ 2 (fun Z => L (f Z)) x (fun _ => v) =
        L (iteratedFDeriv ℝ 2 f x (fun _ => v)) := by
  refine ⟨?_, ?_⟩
  · rw [show (fun Z => L (f Z)) = L ∘ f from rfl,
      fderiv_comp x L.differentiableAt (hf.differentiableAt (by norm_num))]
    simp
  · rw [show (fun Z => L (f Z)) = L ∘ f from rfl, L.iteratedFDeriv_comp_left hf le_rfl]
    rfl

/-- The noise coefficient and the generator commute with a real-linear map. -/
private theorem sbc_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j)) ∧
      gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  have hZ := sbc_sliceZ hF
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (sbc_clmZ L hZ _).1]
    rw [← Complex.real_smul, ← Complex.real_smul, L.map_smul]
  · have hs : HasDerivAt (fun s => L (F (p.1, s))) (L (deriv (fun s => F (p.1, s)) p.2)) p.2 :=
      L.hasFDerivAt.comp_hasDerivAt p.2 (sbc_sliceS hF).hasDerivAt
    simp only [gen, hs.deriv, (sbc_clmZ L hZ _).2]
    rw [← map_sum, ← Complex.real_smul, ← Complex.real_smul, map_add, L.map_smul]

/-- The noise coefficient and the generator of a constant vanish. -/
private theorem sbc_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => ?_, ?_⟩ <;> simp [noiseCoef, gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- Functions that agree near a state have the same noise coefficients and generator. -/
private theorem sbc_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) :
    (∀ j, noiseCoef γ F p j = noiseCoef γ G p j) ∧ gen γ F p = gen γ G p := by
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) :=
    h.comp_tendsto ((Continuous.prodMk_left p.2).tendsto p.1)
  have hs : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) :=
    h.comp_tendsto ((Continuous.prodMk_right p.1).tendsto p.2)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, hZ.fderiv_eq]
  · simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- Linearity over a finite sum, under slice regularity. -/
private theorem sbc_sum (γ : ℝ) {ι : Type*} [Fintype ι] (F : ι → (Site l → ℝ) × ℝ → ℂ)
    {p : (Site l → ℝ) × ℝ} (hZ : ∀ i, ContDiffAt ℝ 2 (fun Z => F i (Z, p.2)) p.1)
    (hs : ∀ i, DifferentiableAt ℝ (fun s => F i (p.1, s)) p.2) :
    (∀ j, noiseCoef γ (fun p' => ∑ i, F i p') p j = ∑ i, noiseCoef γ (F i) p j) ∧
      gen γ (fun p' => ∑ i, F i p') p = ∑ i, gen γ (F i) p := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [fderiv_fun_sum fun i _ => (hZ i).differentiableAt (by norm_num)]
    simp [Finset.mul_sum]
  · simp only [gen]
    rw [deriv_fun_sum fun i _ => hs i,
      iteratedFDeriv_fun_sum_apply (f := fun i Z => F i (Z, p.2)) fun i _ => hZ i]
    simp only [sum_apply]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- A factor depending on `s` alone: `n_j(aF) = a·n_jF` and `𝓛(aF) = a'F + a·𝓛F`. -/
private theorem sbc_sfac (γ : ℝ) {a : ℝ → ℝ} {a' : ℝ} {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (ha : HasDerivAt a a' p.2) (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => (a p'.2 : ℂ) * F p') p j = (a p.2 : ℂ) * noiseCoef γ F p j) ∧
      gen γ (fun p' => (a p'.2 : ℂ) * F p') p = (a' : ℂ) * F p + (a p.2 : ℂ) * gen γ F p := by
  have hZ := sbc_sliceZ hF
  have hL := fun v => sbc_clmZ (ContinuousLinearMap.mul ℝ ℂ (a p.2 : ℂ)) hZ v
  simp only [ContinuousLinearMap.mul_apply'] at hL
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hL _).1]
    ring
  · have hs : HasDerivAt (fun s => (a s : ℂ) * F (p.1, s))
        ((a' : ℂ) * F (p.1, p.2) + (a p.2 : ℂ) * deriv (fun s => F (p.1, s)) p.2) p.2 :=
      ha.ofReal_comp.mul (sbc_sliceS hF).hasDerivAt
    simp only [gen, hs.deriv, (hL _).2, Prod.mk.eta]
    rw [← Finset.mul_sum]
    ring

/-- The inverse rule: if `FG = 1` near `p`, then `n_jF = −F²n_jG` and
`𝓛F = −F²𝓛G + F³∑_j(n_jG)²`. -/
private theorem sbc_inv {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (h1 : ∀ᶠ p' in 𝓝 p, F p' * G p' = 1) :
    (∀ j, noiseCoef γ F p j = -(F p ^ 2 * noiseCoef γ G p j)) ∧
      gen γ F p = -(F p ^ 2 * gen γ G p) + F p ^ 3 * ∑ j, noiseCoef γ G p j ^ 2 := by
  obtain ⟨hn, hg⟩ := gen_prod_rule hγ hF hG
  have hc := sbc_congr γ (h1 : (fun p' => F p' * G p') =ᶠ[𝓝 p] fun _ => (1 : ℂ))
  obtain ⟨cn, cg⟩ := sbc_const γ (1 : ℂ) p
  have hp1 : F p * G p = 1 := h1.self_of_nhds
  have hN : ∀ j, noiseCoef γ F p j = -(F p ^ 2 * noiseCoef γ G p j) := fun j => by
    have e := ((hc.1 j).trans (cn j))
    rw [hn j] at e
    linear_combination F p * e - noiseCoef γ F p j * hp1
  refine ⟨hN, ?_⟩
  have hS : ∑ j, noiseCoef γ F p j * noiseCoef γ G p j =
      -(F p ^ 2 * ∑ j, noiseCoef γ G p j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hN j]; ring
  have e := hc.2.trans cg
  rw [hg, hS] at e
  linear_combination F p * e - gen γ F p * hp1

/-- The square rule: if `F² = G` near `p`, then `n_jG = 2F·n_jF` and
`𝓛G = 2F·𝓛F + ∑_j(n_jF)²`. -/
private theorem sbc_sq {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (h1 : ∀ᶠ p' in 𝓝 p, F p' * F p' = G p') :
    (∀ j, noiseCoef γ G p j = 2 * F p * noiseCoef γ F p j) ∧
      gen γ G p = 2 * F p * gen γ F p + ∑ j, noiseCoef γ F p j ^ 2 := by
  obtain ⟨hn, hg⟩ := gen_prod_rule hγ hF hF
  have hc := sbc_congr γ (h1 : (fun p' => F p' * F p') =ᶠ[𝓝 p] G)
  refine ⟨fun j => ?_, ?_⟩
  · rw [← hc.1 j, hn j]
    ring
  · rw [← hc.2, hg]
    simp only [sq]
    ring

/-- A constant factor: `n_j(cF) = c·n_jF` and `𝓛(cF) = c·𝓛F`. -/
private theorem sbc_cmul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  obtain ⟨hn, hg⟩ := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  obtain ⟨cn, cg⟩ := sbc_const γ c p
  refine ⟨fun j => by rw [hn j, cn j]; ring, by rw [hg, cg]; simp [cn]⟩

/-- `‖f‖²` is `C²` where `f` is. -/
private theorem sbc_normSq {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ‖f p'‖ ^ 2) p := by
  have h : (fun p' => ‖f p'‖ ^ 2) = fun p' => (f p').re ^ 2 + (f p').im ^ 2 :=
    funext fun p' => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p hf).pow 2)

/-! ### The state data -/

/-- `h = β/𝔪` as a function of `s`: `γe^{−s}/(1/γ)`, with derivative `−h`. -/
private theorem sbc_hderiv (γ s : ℝ) :
    HasDerivAt (fun s => remVar γ s / (1 / γ)) (-(remVar γ s / (1 / γ))) s := by
  have := (((hasDerivAt_neg s).exp).const_mul γ).div_const (1 / γ)
  simp only [remVar]
  convert this using 1
  ring

/-- The square root is `C²` at a positive point. -/
private theorem sbc_sqrtAt {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- The square root of a positive `C²` function is `C²`. -/
private theorem sbc_sqrt {f : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : 0 < f p) :
    ContDiffAt ℝ 2 (fun p' => Real.sqrt (f p')) p :=
  (sbc_sqrtAt h0).comp p hf

/-- `h = β/𝔪` is smooth in the state. -/
private theorem sbc_hsmooth (γ : ℝ) :
    ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) := by
  simp only [remVar]
  fun_prop

/-- At a state of the root domain: `𝔪, β > 0`, `y > 0`, the Ward identity `C − C* = 2iCC*`,
normality, `Im C_aa = 𝔪c_a`, `c > 0`, and `I − 𝒬` invertible. -/
private theorem sbc_data {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).m ∧ 0 < (stateData' H0 E γ p).β ∧
      (∀ a, 0 < (stateData' H0 E γ p).y a) ∧
      (stateData' H0 E γ p).C - (stateData' H0 E γ p).Cᴴ =
        (2 * Complex.I) • ((stateData' H0 E γ p).C * (stateData' H0 E γ p).Cᴴ) ∧
      (stateData' H0 E γ p).C * (stateData' H0 E γ p).Cᴴ
        = (stateData' H0 E γ p).Cᴴ * (stateData' H0 E γ p).C ∧
      (∀ a, ((stateData' H0 E γ p).C a a).im =
        (stateData' H0 E γ p).m * (stateData' H0 E γ p).mass a) ∧
      (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧ IsUnit (1 - (stateData' H0 E γ p).Qd).det := by
  obtain ⟨hroot, q, hq0, hq1, hgap⟩ := sb_root hH hγ hp
  have hm : 0 < (stateData' H0 E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData' H0 E γ p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨-, hsk, hcm, -, hdg, -, hms, -, hdet, -⟩ :=
    resp_markov (sb_herm hH p.1) (sb_real hH p.1) (stateData' H0 E γ p)
      hm hβ hroot rfl ⟨hq0, hq1⟩ hgap
  exact ⟨hm, hβ, hroot.2.2, hsk, hcm, hdg, fun a => (hms a).1, hdet⟩

/-- `n_jy_a = y_a Im u(j)_a` and `𝓛y_a = y_a Im v_a`. -/
private theorem sbc_y {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    (∀ j, noiseCoef γ (fun p' => (((stateData' H0 E γ p').y a : ℝ) : ℂ)) p j =
      (((stateData' H0 E γ p).y a * ((stateData' H0 E γ p).u j a).im : ℝ) : ℂ)) ∧
      gen γ (fun p' => (((stateData' H0 E γ p').y a : ℝ) : ℂ)) p =
        (((stateData' H0 E γ p).y a * ((stateData' H0 E γ p).v a).im : ℝ) : ℂ) := by
  have hc := sbc_clm γ (Complex.ofRealCLM.comp Complex.imCLM) (sb_smooth hH hγ hp a)
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply] at hc
  have hr := rootField_response' hH hγ hp
  refine ⟨fun j => ?_, ?_⟩
  · change noiseCoef γ (fun p' => (((rootField' H0 E γ p' a).im : ℝ) : ℂ)) p j = _
    rw [hc.1 j, (hr j a).1, Complex.im_ofReal_mul]
  · change gen γ (fun p' => (((rootField' H0 E γ p' a).im : ℝ) : ℂ)) p = _
    rw [hc.2, (hr a a).2, Complex.im_ofReal_mul]

/-- The weight `r_b = (h y_b)^{−1/2}` is `C²`, with `n_jr_b = −r_b Im u(j)_b/2` and
`𝓛r_b = r_b(1/2 − Im v_b/2 + 3∑_i(Im u(i)_b)²/8)`. -/
private theorem sbc_r {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (b : Site l) :
    ContDiffAt ℝ 2 (fun p' =>
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' =>
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)) p j =
      -((((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y b))⁻¹ : ℝ) : ℂ) *
        ((((stateData' H0 E γ p).u j b).im / 2 : ℝ) : ℂ))) ∧
    gen γ (fun p' =>
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)) p =
      (((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y b))⁻¹ : ℝ) : ℂ) *
        ((1 / 2 - ((stateData' H0 E γ p).v b).im / 2 +
          3 * (∑ i, ((stateData' H0 E γ p).u i b).im ^ 2) / 8 : ℝ) : ℂ) := by
  have hY : ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').y b) p := sb_y_smooth hH hγ hp b
  have hy0 : 0 < (stateData' H0 E γ p).y b := (sbc_data hH hγ hp).2.2.1 b
  have hev : ∀ᶠ p' in 𝓝 p, 0 < (stateData' H0 E γ p').y b :=
    hY.continuousAt.eventually (lt_mem_nhds hy0)
  have hpos : ∀ s, 0 < remVar γ s / (1 / γ) := fun s =>
    div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.mpr hγ)
  set g : (Site l → ℝ) × ℝ → ℝ := fun p' => (stateData' H0 E γ p').h * (stateData' H0 E γ p').y b
    with hgdef
  have hgc : ContDiffAt ℝ 2 g p := (sbc_hsmooth γ).contDiffAt.mul hY
  have hg0 : 0 < g p := mul_pos (hpos _) hy0
  have hgev : ∀ᶠ p' in 𝓝 p, 0 < g p' := hev.mono fun p' h => mul_pos (hpos _) h
  have hσc : ContDiffAt ℝ 2 (fun p' => Real.sqrt (g p')) p := sbc_sqrt hgc hg0
  have hrc : ContDiffAt ℝ 2 (fun p' => (Real.sqrt (g p'))⁻¹) p :=
    hσc.inv (Real.sqrt_pos.mpr hg0).ne'
  refine ⟨sbc_ofReal hrc, ?_⟩
  -- noise and drift of `g`
  have hG := sbc_sfac γ (sbc_hderiv γ p.2) (sbc_ofReal hY)
  have hyv := sbc_y hH hγ hp b
  have hgfun : (fun p' => ((g p' : ℝ) : ℂ)) =
      fun p' => ((remVar γ p'.2 / (1 / γ) : ℝ) : ℂ) * (((stateData' H0 E γ p').y b : ℝ) : ℂ) := by
    funext p'
    simp only [hgdef, Complex.ofReal_mul]
    rfl
  -- the square root and its inverse
  have hS := sbc_sq hγ (sbc_ofReal hσc) (G := fun p' => ((g p' : ℝ) : ℂ))
    (hgev.mono fun p' h => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt h.le])
  have hR := sbc_inv hγ (sbc_ofReal hrc) (sbc_ofReal hσc)
    (hgev.mono fun p' h => by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne', Complex.ofReal_one])
  rw [hgfun] at hS
  simp only [hG.1, hG.2, hyv.1, hyv.2] at hS
  have hdh : remVar γ p.2 / (1 / γ) = (stateData' H0 E γ p).h := rfl
  rw [hdh] at hS
  set d := stateData' H0 E γ p with hd
  set S := Real.sqrt (g p) with hSdef
  have hgp : g p = d.h * d.y b := rfl
  have hS0 : 0 < S := Real.sqrt_pos.mpr hg0
  have hSS : (S : ℂ) * (S : ℂ) = (d.h : ℂ) * (d.y b : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hSdef, Real.mul_self_sqrt hg0.le]
  have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS0.ne'
  have hnσ : ∀ j, noiseCoef γ (fun p' => ((Real.sqrt (g p') : ℝ) : ℂ)) p j =
      (S : ℂ) * (((d.u j b).im / 2 : ℝ) : ℂ) := fun j => by
    have e := hS.1 j
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hSc)
    rw [← e]
    push_cast
    linear_combination (-((d.u j b).im : ℂ)) * hSS
  have hsum : ∑ j, ((S : ℂ) * (((d.u j b).im / 2 : ℝ) : ℂ)) ^ 2 =
      (S : ℂ) * (S : ℂ) * ((∑ j, (d.u j b).im ^ 2 : ℝ) : ℂ) / 4 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hLσ : gen γ (fun p' => ((Real.sqrt (g p') : ℝ) : ℂ)) p =
      (S : ℂ) * (((d.v b).im / 2 - 1 / 2 - (∑ i, (d.u i b).im ^ 2) / 8 : ℝ) : ℂ) := by
    have e := hS.2
    simp only [hnσ] at e
    rw [hsum] at e
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hSc)
    push_cast at e ⊢
    linear_combination -e - (((d.v b).im : ℂ) - 1) * hSS
  change (∀ j, noiseCoef γ (fun p' => (((Real.sqrt (g p'))⁻¹ : ℝ) : ℂ)) p j = _) ∧
    gen γ (fun p' => (((Real.sqrt (g p'))⁻¹ : ℝ) : ℂ)) p = _
  refine ⟨fun j => ?_, ?_⟩
  · rw [hR.1 j, hnσ j]
    push_cast
    field_simp
  · rw [hR.2, hLσ]
    simp only [hnσ]
    rw [hsum]
    push_cast
    field_simp
    ring


end Aux

/-- The coordinates of `stateData'` are `C²` at a state of the root domain of `H₀ + diag Z`,
`H₀` real symmetric. -/
theorem stateData_contDiff' {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ξ : Site l → ℂ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').G a b) p ∧
      ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').ν a) p ∧
      ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').mass a) p ∧
      ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C a b) p ∧
      ContDiffAt ℝ 2 (fun p' => probeZ (stateData' H0 E γ p') ξ a) p ∧
      ContDiffAt ℝ 2 (fun p' => probeZhat (stateData' H0 E γ p') ξ a) p := by
  have hY := fun x => sb_y_smooth hH hγ hp x
  have hy := (sbc_data hH hγ hp).2.2.1
  have hG : ∀ a b, ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').G a b) p :=
    fun a b => sb_stateG_smooth hH hγ hp a b
  have hHt : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (stateData' H0 E γ p').h) p :=
    (sbc_hsmooth γ).contDiffAt
  have hB : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (stateData' H0 E γ p').β) p := by
    have : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2) := by
      simp only [remVar]
      fun_prop
    exact this.contDiffAt
  have hsq : ∀ x, ContDiffAt ℝ 2 (fun p' => Real.sqrt ((stateData' H0 E γ p').y x)) p :=
    fun x => sbc_sqrt (hY x) (hy x)
  have hsq' : ∀ x, ContDiffAt ℝ 2
      (fun p' => Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y x)) p :=
    fun x => sbc_sqrt (hHt.mul (hY x))
      (mul_pos (div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.mpr hγ)) (hy x))
  have hM : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (stateData' H0 E γ p').m) p :=
    contDiffAt_const
  refine ⟨hG a b, sb_smooth hH hγ hp a, hHt.mul ((hY a).pow 2), ?_, ?_, ?_⟩
  · exact (((sbc_ofReal hB).mul (sbc_ofReal (hsq a))).mul (hG a b)).mul
      (sbc_ofReal (hsq b))
  · exact (sbc_ofReal (hM.mul (hsq' a))).mul
      (ContDiffAt.sum fun x _ => (hG a x).mul contDiffAt_const)
  · refine (sbc_ofReal (hM.mul (hsq' a))).mul
      (ContDiffAt.sum fun x _ => ?_)
    exact (Complex.conjCLE.contDiff.contDiffAt.comp p (hG x a)).mul contDiffAt_const

section Aux2

variable {l : ℕ} [NeZero l]

open Filter Topology

/-! ### The output `z` and its weights -/

/-- `z = Cw` and `ẑ = C*w` with `w_b = ξ_b (h y_b)^{−1/2}`, for `𝔪, β, y > 0`. -/
private theorem sbc_zC (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) (x : Site l) :
    probeZ d ξ x = ∑ b, ξ b * (d.C x b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) ∧
      probeZhat d ξ x =
        ∑ b, ξ b * (star (d.C b x) * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : Real.sqrt d.h * Real.sqrt d.h = d.h := Real.mul_self_sqrt hh.le
  have hmh : d.m * d.h = d.β := by
    simp only [RespData.h]
    field_simp
  have key : ∀ a b, d.m * Real.sqrt (d.h * d.y a) =
      d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) * (Real.sqrt (d.h * d.y b))⁻¹ := fun a b => by
    have hb : 0 < Real.sqrt (d.y b) := Real.sqrt_pos.mpr (hy b)
    have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.mpr hh
    rw [Real.sqrt_mul hh.le, Real.sqrt_mul hh.le, ← hmh]
    set sh := Real.sqrt d.h
    have hh' : d.h = sh * sh := hsh.symm
    rw [hh']
    field_simp
  have hsy : ∀ a, star ((Real.sqrt (d.y a) : ℝ) : ℂ) = ((Real.sqrt (d.y a) : ℝ) : ℂ) :=
    fun a => Complex.conj_ofReal _
  refine ⟨?_, ?_⟩
  · simp only [probeZ, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := congrArg (fun t : ℝ => (t : ℂ)) (key x b)
    simp only [RespData.C, of_apply]
    push_cast at e ⊢
    linear_combination (d.G x b * ξ b) * e
  · simp only [probeZhat, mulVec, dotProduct, Finset.mul_sum, conjTranspose_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := congrArg (fun t : ℝ => (t : ℂ)) (key x b)
    simp only [RespData.C, of_apply, star_mul', hsy, Complex.star_def, Complex.conj_ofReal]
    push_cast at e ⊢
    linear_combination ((starRingEnd ℂ) (d.G b x) * ξ b) * e

/-- `N(j)w = −C[ξ(j)](Cw)`. -/
private theorem sbc_Nxi (d : RespData l) (j : Site l) (w : Site l → ℂ) :
    d.Nxi j *ᵥ w = -(d.C *ᵥ fun y => d.ξ j y * (d.C *ᵥ w) y) := by
  rw [RespData.Nxi, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 2
  funext y
  rw [mulVec_diagonal]

/-- `(C𝒱C)w = C𝒱(Cw)`. -/
private theorem sbc_CVC (d : RespData l) (w : Site l → ℂ) :
    (d.C * d.Vc * d.C) *ᵥ w = d.C *ᵥ (d.Vc *ᵥ (d.C *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]

/-- The collection of terms in the drift of `C_xb r_b`. -/
private theorem sbc_Cralg (C K R vx vb : ℂ) (ux ub N : Site l → ℂ) :
    (-C + K + ((vx + vb) / 2 - (∑ i, (ux i - ub i) ^ 2) / 8) * C +
        (∑ i, (ux i + ub i) * N i) / 2) * R +
      C * (R * (1 / 2 - vb / 2 + 3 * (∑ i, ub i ^ 2) / 8)) +
      ∑ i, (N i + (ux i + ub i) / 2 * C) * -(R * (ub i / 2)) =
    R * ((-1 / 2 + vx / 2 - (∑ i, ux i ^ 2) / 8) * C + K + (∑ i, ux i * N i) / 2) := by
  have E1 : ∑ i, (ux i - ub i) ^ 2 =
      (∑ i, ux i ^ 2) - 2 * (∑ i, ux i * ub i) + ∑ i, ub i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have E2 : ∑ i, (ux i + ub i) * N i = (∑ i, ux i * N i) + ∑ i, ub i * N i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have E3 : ∑ i, (N i + (ux i + ub i) / 2 * C) * -(R * (ub i / 2)) =
      -(R / 2) * (∑ i, ub i * N i) - R * C / 4 * (∑ i, ux i * ub i) -
        R * C / 4 * ∑ i, ub i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [E1, E2, E3]
  ring

/-- The collection of terms in the drift of `r_a C_ab r_b`. -/
private theorem sbc_RQalg (C K Ra Rb va : ℂ) (ua N : Site l → ℂ) :
    Ra * (1 / 2 - va / 2 + 3 * (∑ i, ua i ^ 2) / 8) * (C * Rb) +
      Ra * (Rb * ((-1 / 2 + va / 2 - (∑ i, ua i ^ 2) / 8) * C + K + (∑ i, ua i * N i) / 2)) +
      ∑ i, -(Ra * (ua i / 2)) * (Rb * (N i + ua i / 2 * C)) = Ra * Rb * K := by
  have E : ∑ i, -(Ra * (ua i / 2)) * (Rb * (N i + ua i / 2 * C)) =
      -(Ra * Rb / 2) * (∑ i, ua i * N i) - Ra * Rb * C / 4 * ∑ i, ua i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [E]
  ring

/-- The summand `C_xb r_b` of `z_x/ξ_b`: `n_j(C_xb r_b) = r_b(N(j)_xb + Im u(j)_x C_xb/2)` and
`𝓛(C_xb r_b) = r_b(κ_x C_xb + (C𝒱C)_xb + ∑_i Im u(i)_x N(i)_xb/2)`,
`κ_x = −1/2 + Im v_x/2 − ∑_i(Im u(i)_x)²/8`. -/
private theorem sbc_Cr {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (x b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C x b *
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => (stateData' H0 E γ p').C x b *
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)) p j =
      (((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y b))⁻¹ : ℝ) : ℂ) *
        ((stateData' H0 E γ p).Nxi j x b +
          ((((stateData' H0 E γ p).u j x).im / 2 : ℝ) : ℂ) * (stateData' H0 E γ p).C x b)) ∧
    gen γ (fun p' => (stateData' H0 E γ p').C x b *
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)) p =
      (((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y b))⁻¹ : ℝ) : ℂ) *
        (((-1 / 2 + ((stateData' H0 E γ p).v x).im / 2 -
          (∑ i, ((stateData' H0 E γ p).u i x).im ^ 2) / 8 : ℝ) : ℂ) * (stateData' H0 E γ p).C x b +
          ((stateData' H0 E γ p).C * (stateData' H0 E γ p).Vc * (stateData' H0 E γ p).C) x b +
          (∑ i, (((stateData' H0 E γ p).u i x).im : ℂ) * (stateData' H0 E γ p).Nxi i x b) / 2) := by
  have hr := sbc_r hH hγ hp b
  have hC := (stateData_contDiff' hH hγ hp 0 x b).2.2.2.1
  have hP := gen_prod_rule hγ hC hr.1
  have hCr := fun i => C_response' hH hγ hp i x b
  refine ⟨hC.mul hr.1, fun j => ?_, ?_⟩
  · rw [hP.1 j, (hCr j).1, hr.2.1]
    push_cast
    ring
  · rw [hP.2, (hCr x).2, hr.2.2]
    simp only [fun i => (hCr i).1, hr.2.1]
    have := sbc_Cralg ((stateData' H0 E γ p).C x b)
      (((stateData' H0 E γ p).C * (stateData' H0 E γ p).Vc * (stateData' H0 E γ p).C) x b)
      (((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y b))⁻¹ : ℝ) : ℂ)
      (((stateData' H0 E γ p).v x).im : ℂ) (((stateData' H0 E γ p).v b).im : ℂ)
      (fun i => (((stateData' H0 E γ p).u i x).im : ℂ))
        (fun i => (((stateData' H0 E γ p).u i b).im : ℂ))
      (fun i => (stateData' H0 E γ p).Nxi i x b)
    beta_reduce at this
    push_cast at this ⊢
    linear_combination this

/-- Near a state of the root domain, `z_x = ∑_b ξ_b C_xb r_b` with `r_b = (h y_b)^{−1/2}`. -/
private theorem sbc_zev {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (x : Site l) :
    (fun p' => probeZ (stateData' H0 E γ p') ξ x) =ᶠ[𝓝 p] fun p' => ∑ b, ξ b *
      ((stateData' H0 E γ p').C x b *
        (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)) := by
  have hy := (sbc_data hH hγ hp).2.2.1
  have hev : ∀ᶠ p' in 𝓝 p, ∀ b, 0 < (stateData' H0 E γ p').y b :=
    Filter.eventually_all.2 fun b => (sb_y_smooth hH hγ hp b).continuousAt.eventually
      (lt_mem_nhds (hy b))
  filter_upwards [hev] with p' hp'
  exact (sbc_zC (stateData' H0 E γ p') (one_div_pos.mpr hγ) (mul_pos hγ (Real.exp_pos _)) hp'
    ξ x).1

/-- (N1) and (D1): noise and drift of `z_x`. -/
private theorem sbc_z {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ξ : Site l → ℂ) (d : RespData l) (hd : d = stateData' H0 E γ p) (z : Site l → ℂ)
    (hz : z = probeZ d ξ) (j x : Site l) :
    noiseCoef γ (fun p' => probeZ (stateData' H0 E γ p') ξ x) p j =
        -(d.C *ᵥ fun y => d.ξ j y * z y) x + (((d.u j x).im / 2 : ℝ) : ℂ) * z x ∧
      gen γ (fun p' => probeZ (stateData' H0 E γ p') ξ x) p =
        ((-1 / 2 + (d.v x).im / 2 - (∑ i, (d.u i x).im ^ 2) / 8 : ℝ) : ℂ) * z x +
          (d.C *ᵥ (d.Vc *ᵥ z)) x -
          (∑ i, ((d.u i x).im : ℂ) * (d.C *ᵥ fun y => d.ξ i y * z y) x) / 2 := by
  subst hd hz
  obtain ⟨hm, hβ, hy, -⟩ := sbc_data hH hγ hp
  set d := stateData' H0 E γ p with hd
  set w : Site l → ℂ := fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) with hw
  have hzw : probeZ d ξ = d.C *ᵥ w := funext fun y => by
    rw [(sbc_zC d hm hβ hy ξ y).1]
    simp only [mulVec, dotProduct, hw]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hzw]
  have hT := fun b => sbc_Cr hH hγ hp x b
  have hc := sbc_congr γ (sbc_zev hH hγ hp ξ x)
  have hS := sbc_sum γ _ (fun b => sbc_sliceZ ((contDiffAt_const (c := ξ b)).mul (hT b).1))
    (fun b => sbc_sliceS ((contDiffAt_const (c := ξ b)).mul (hT b).1))
  have hK := fun b => sbc_cmul hγ (ξ b) (hT b).1
  refine ⟨?_, ?_⟩
  · rw [hc.1 j, hS.1 j]
    simp only [(hK _).1, (hT _).2.1, ← hd]
    have e : ∀ b, ξ b * ((((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) * (d.Nxi j x b +
        (((d.u j x).im / 2 : ℝ) : ℂ) * d.C x b)) =
        d.Nxi j x b * w b + (((d.u j x).im / 2 : ℝ) : ℂ) * (d.C x b * w b) := fun b => by
      simp only [hw]
      ring
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hN := congrFun (sbc_Nxi d j w) x
    simp only [mulVec, dotProduct, Pi.neg_apply] at hN ⊢
    rw [hN]
  · rw [hc.2, hS.2]
    simp only [(hK _).2, (hT _).2.2, ← hd]
    have e : ∀ b, ξ b * ((((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) *
        (((-1 / 2 + (d.v x).im / 2 - (∑ i, (d.u i x).im ^ 2) / 8 : ℝ) : ℂ) * d.C x b +
          (d.C * d.Vc * d.C) x b + (∑ i, ((d.u i x).im : ℂ) * d.Nxi i x b) / 2)) =
        ((-1 / 2 + (d.v x).im / 2 - (∑ i, (d.u i x).im ^ 2) / 8 : ℝ) : ℂ) * (d.C x b * w b) +
          (d.C * d.Vc * d.C) x b * w b +
          (∑ i, ((d.u i x).im : ℂ) * (d.Nxi i x b * w b)) / 2 := fun b => by
      simp only [hw]
      rw [show ∑ i, ((d.u i x).im : ℂ) * (d.Nxi i x b * (ξ b *
          (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ))) =
          ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) * ∑ i, ((d.u i x).im : ℂ) * d.Nxi i x b by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring]
      ring
    have h1 : ∑ b, d.C x b * w b = (d.C *ᵥ w) x := rfl
    have h2 : ∑ b, (d.C * d.Vc * d.C) x b * w b = (d.C *ᵥ (d.Vc *ᵥ (d.C *ᵥ w))) x := by
      rw [← sbc_CVC]
      rfl
    have h3 : ∑ i, ∑ b, ((d.u i x).im : ℂ) * (d.Nxi i x b * w b) =
        -∑ i, ((d.u i x).im : ℂ) * (d.C *ᵥ fun y => d.ξ i y * (d.C *ᵥ w) y) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← mul_neg, ← Pi.neg_apply, ← sbc_Nxi]
      rfl
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm, h1, h2, h3]
    ring

/-! ### The coordinate `q_x = |z_x|⁴/c_x` -/

/-- The collection of terms in the drift of `|z_x|²`. -/
private theorem sbc_Walg (Z Zc b bc ϑ : ℂ) (a ac υ : Site l → ℂ) :
    ((-1 / 2 + ϑ / 2 - (∑ i, υ i ^ 2) / 8) * Z + b - (∑ i, υ i * a i) / 2) * Zc +
      Z * ((-1 / 2 + ϑ / 2 - (∑ i, υ i ^ 2) / 8) * Zc + bc - (∑ i, υ i * ac i) / 2) +
      ∑ j, (-a j + υ j / 2 * Z) * (-ac j + υ j / 2 * Zc) =
    (-1 + ϑ) * (Z * Zc) + (Zc * b + Z * bc) - (∑ j, υ j * (Zc * a j + Z * ac j)) +
      ∑ j, a j * ac j := by
  have E1 : ∑ j, (-a j + υ j / 2 * Z) * (-ac j + υ j / 2 * Zc) =
      (∑ j, a j * ac j) - Z / 2 * (∑ j, υ j * ac j) - Zc / 2 * (∑ j, υ j * a j) +
        Z * Zc / 4 * ∑ j, υ j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have E2 : ∑ j, υ j * (Zc * a j + Z * ac j) = Zc * (∑ j, υ j * a j) + Z * ∑ j, υ j * ac j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [E1, E2]
  ring

/-- The drift of `1/c`: `−ι²c(−1 + 2ϑ + ∑υ²) + ι³∑(2cυ)² = ι(1 − 2ϑ + 3∑υ²)` when `ιc = 1`. -/
private theorem sbc_ιalg (ι c ϑ : ℂ) (υ : Site l → ℂ) (h : ι * c = 1) :
    -(ι ^ 2 * (c * (-1 + 2 * ϑ + ∑ i, υ i ^ 2))) + ι ^ 3 * ∑ j, (c * (2 * υ j)) ^ 2 =
      ι * (1 - 2 * ϑ + 3 * ∑ i, υ i ^ 2) := by
  have E : ∑ j, (c * (2 * υ j)) ^ 2 = 4 * c ^ 2 * ∑ i, υ i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [E]
  linear_combination (-ι * (-1 + 2 * ϑ + ∑ i, υ i ^ 2) + 4 * ι * (∑ i, υ i ^ 2) * (ι * c + 1)) * h

/-- The collection of terms in the drift of `q_x = W²ι`, `W = |z_x|²`, `ι = 1/c_x`. -/
private theorem sbc_qalg (W β A ι ϑ : ℂ) (s υ : Site l → ℂ) :
    (((-1 + ϑ) * W + β - (∑ j, υ j * s j) + A) * W +
        W * ((-1 + ϑ) * W + β - (∑ j, υ j * s j) + A) +
        ∑ j, (-s j + υ j * W) * (-s j + υ j * W)) * ι +
      W * W * (ι * (1 - 2 * ϑ + 3 * ∑ i, υ i ^ 2)) +
      ∑ j, ((-s j + υ j * W) * W + W * (-s j + υ j * W)) * (-2 * υ j * ι) =
    ι * (-W ^ 2 + 2 * W * β + 2 * W * A + ∑ j, s j ^ 2) := by
  have E1 : ∑ j, (-s j + υ j * W) * (-s j + υ j * W) =
      (∑ j, s j ^ 2) - 2 * W * (∑ j, υ j * s j) + W ^ 2 * ∑ j, υ j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have E2 : ∑ j, ((-s j + υ j * W) * W + W * (-s j + υ j * W)) * (-2 * υ j * ι) =
      4 * W * ι * (∑ j, υ j * s j) - 4 * W ^ 2 * ι * ∑ j, υ j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [E1, E2]
  ring

/-- (N2) and (D2): noise and drift of `q_x = |z_x|⁴/c_x`. -/
private theorem sbc_q {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ξ : Site l → ℂ) (d : RespData l) (hd : d = stateData' H0 E γ p) (z : Site l → ℂ)
    (hz : z = probeZ d ξ) (j x : Site l) :
    noiseCoef γ (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
        (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p j =
        ((-4 * ‖z x‖ ^ 2 * (star (z x) * (d.C *ᵥ fun y => d.ξ j y * z y) x).re /
          d.mass x : ℝ) : ℂ) ∧
      gen γ (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
        (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p =
        ((-(‖z x‖ ^ 4 / d.mass x) + (4 * ‖z x‖ ^ 2 * (star (z x) * (d.C *ᵥ (d.Vc *ᵥ z)) x).re +
          2 * ‖z x‖ ^ 2 * (∑ i, ‖(d.C *ᵥ fun y => d.ξ i y * z y) x‖ ^ 2) +
          4 * ∑ i, ((star (z x) * (d.C *ᵥ fun y => d.ξ i y * z y) x).re) ^ 2) / d.mass x : ℝ) :
          ℂ) := by
  subst hd hz
  obtain ⟨-, -, -, -, -, -, hcpos, -⟩ := sbc_data hH hγ hp
  have hsd := stateData_contDiff' hH hγ hp ξ x x
  have hZc : ContDiffAt ℝ 2 (fun p' => probeZ (stateData' H0 E γ p') ξ x) p := hsd.2.2.2.2.1
  have hZs : ContDiffAt ℝ 2 (fun p' => (starRingEnd ℂ) (probeZ (stateData' H0 E γ p') ξ x)) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p hZc
  have hW := hZc.mul hZs
  have hcc : ContDiffAt ℝ 2 (fun p' => (((stateData' H0 E γ p').mass x : ℝ) : ℂ)) p :=
    sbc_ofReal hsd.2.2.1
  have hιc : ContDiffAt ℝ 2 (fun p' => ((((stateData' H0 E γ p').mass x)⁻¹ : ℝ) : ℂ)) p :=
    sbc_ofReal (hsd.2.2.1.inv (hcpos x).ne')
  have hev : ∀ᶠ p' in 𝓝 p, 0 < (stateData' H0 E γ p').mass x :=
    hsd.2.2.1.continuousAt.eventually (lt_mem_nhds (hcpos x))
  have hI := sbc_inv hγ hιc hcc (hev.mono fun p' h => by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ h.ne', Complex.ofReal_one])
  have hL := fun j => logY_response' hH hγ hp j x
  have hz := fun j => sbc_z hH hγ hp ξ _ rfl _ rfl j x
  have hC := sbc_clm γ Complex.conjCLE.toContinuousLinearMap hZc
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hC
  have P3 := gen_prod_rule hγ hZc hZs
  have P2 := gen_prod_rule hγ hW hW
  have P1 := gen_prod_rule hγ (hW.mul hW) hιc
  have hfun : (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x : ℝ) : ℂ)) = fun p' =>
      probeZ (stateData' H0 E γ p') ξ x * (starRingEnd ℂ) (probeZ (stateData' H0 E γ p') ξ x) *
        (probeZ (stateData' H0 E γ p') ξ x * (starRingEnd ℂ) (probeZ (stateData' H0 E γ p') ξ x)) *
        ((((stateData' H0 E γ p').mass x)⁻¹ : ℝ) : ℂ) := by
    funext p'
    rw [Complex.mul_conj']
    push_cast
    ring
  set d := stateData' H0 E γ p with hd
  obtain ⟨a, ha⟩ : ∃ a : Site l → ℂ, ∀ j, (d.C *ᵥ fun y => d.ξ j y * probeZ d ξ y) x = a j :=
    ⟨_, fun j => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, (d.C *ᵥ (d.Vc *ᵥ probeZ d ξ)) x = b := ⟨_, rfl⟩
  obtain ⟨υ, hυ⟩ : ∃ υ : Site l → ℝ, ∀ j, (d.u j x).im = υ j := ⟨_, fun j => rfl⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, (d.v x).im = ϑ := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, d.mass x = c := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hcd ▸ (hcpos x).ne'
  simp only [ha, hb, hυ, hϑ, hcd] at hz hL hI ⊢
  rw [hfun]
  set Z := probeZ d ξ x with hZ
  set ι : ℂ := ((c⁻¹ : ℝ) : ℂ) with hι
  have hιc1 : ι * (c : ℂ) = 1 := by
    rw [hι, ← Complex.ofReal_mul, inv_mul_cancel₀ hc0, Complex.ofReal_one]
  -- the noise and drift of `W = |z_x|²`
  have hnW : ∀ j, noiseCoef γ (fun p' => probeZ (stateData' H0 E γ p') ξ x *
      (starRingEnd ℂ) (probeZ (stateData' H0 E γ p') ξ x)) p j =
      -((starRingEnd ℂ) Z * a j + Z * (starRingEnd ℂ) (a j)) +
        (υ j : ℂ) * (Z * (starRingEnd ℂ) Z) := fun j => by
    rw [P3.1 j, hC.1 j, (hz j).1]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hgW : gen γ (fun p' => probeZ (stateData' H0 E γ p') ξ x *
      (starRingEnd ℂ) (probeZ (stateData' H0 E γ p') ξ x)) p =
      (-1 + (ϑ : ℂ)) * (Z * (starRingEnd ℂ) Z) + ((starRingEnd ℂ) Z * b + Z * (starRingEnd ℂ) b) -
        (∑ j, (υ j : ℂ) * ((starRingEnd ℂ) Z * a j + Z * (starRingEnd ℂ) (a j))) +
        ∑ j, a j * (starRingEnd ℂ) (a j) := by
    rw [P3.2, hC.2, (hz x).2]
    simp only [hC.1, fun j => (hz j).1, map_add, map_sub, map_neg, map_mul, map_div₀, map_sum,
      Complex.conj_ofReal, map_ofNat]
    have := sbc_Walg Z ((starRingEnd ℂ) Z) b ((starRingEnd ℂ) b) (ϑ : ℂ) a
      (fun j => (starRingEnd ℂ) (a j)) (fun j => (υ j : ℂ))
    beta_reduce at this
    push_cast
    linear_combination this
  -- the noise and drift of `ι = 1/c_x`
  have hnι : ∀ j, noiseCoef γ (fun p' => ((((stateData' H0 E γ p').mass x)⁻¹ : ℝ) : ℂ)) p j =
      -2 * (υ j : ℂ) * ι := fun j => by
    rw [hI.1 j, (hL j).2.2.1]
    push_cast
    linear_combination (-2 * (υ j : ℂ) * ι) * hιc1
  have hgι : gen γ (fun p' => ((((stateData' H0 E γ p').mass x)⁻¹ : ℝ) : ℂ)) p =
      ι * (1 - 2 * (ϑ : ℂ) + 3 * ∑ i, (υ i : ℂ) ^ 2) := by
    rw [hI.2, (hL x).2.2.2]
    simp only [fun j => (hL j).2.2.1]
    have := sbc_ιalg ι (c : ℂ) (ϑ : ℂ) (fun j => (υ j : ℂ)) hιc1
    beta_reduce at this
    push_cast
    linear_combination this
  have e1 : ((‖Z‖ : ℝ) : ℂ) ^ 2 = Z * (starRingEnd ℂ) Z := (Complex.mul_conj' Z).symm
  have hre : ∀ w : ℂ, (((star Z * w).re : ℝ) : ℂ) =
      ((starRingEnd ℂ) Z * w + Z * (starRingEnd ℂ) w) / 2 := fun w => by
    rw [Complex.re_eq_add_conj, Complex.star_def, map_mul, Complex.conj_conj]
  have hcι : ((c : ℝ) : ℂ)⁻¹ = ι := by rw [hι, Complex.ofReal_inv]
  refine ⟨?_, ?_⟩
  · rw [P1.1 j, P2.1 j, hnW j, hnι j, hcd]
    push_cast
    rw [hre, e1]
    simp only [div_eq_mul_inv, hcι]
    ring
  · rw [P1.2, P2.2, hcd]
    simp only [P2.1, hgW, hnW, hgι, hnι]
    have key := sbc_qalg (Z * (starRingEnd ℂ) Z) ((starRingEnd ℂ) Z * b + Z * (starRingEnd ℂ) b)
      (∑ j, a j * (starRingEnd ℂ) (a j)) ι (ϑ : ℂ)
      (fun j => (starRingEnd ℂ) Z * a j + Z * (starRingEnd ℂ) (a j)) (fun j => (υ j : ℂ))
    beta_reduce at key
    have E : 4 * ∑ i, (((star Z * a i).re : ℝ) : ℂ) ^ 2 =
        ∑ j, ((starRingEnd ℂ) Z * a j + Z * (starRingEnd ℂ) (a j)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hre]; ring
    have E' : ∑ i, ((‖a i‖ : ℝ) : ℂ) ^ 2 = ∑ j, a j * (starRingEnd ℂ) (a j) :=
      Finset.sum_congr rfl fun i _ => (Complex.mul_conj' _).symm
    push_cast
    rw [E, E', hre, show ((‖Z‖ : ℝ) : ℂ) ^ 4 = (((‖Z‖ : ℝ) : ℂ) ^ 2) ^ 2 by ring, e1]
    simp only [div_eq_mul_inv, hcι]
    linear_combination key

/-! ### The norm `R = ‖z‖₂²` -/

/-- `z = Cw` and `ẑ = C*w` as vectors, `w_b = ξ_b (h y_b)^{−1/2}`. -/
private theorem sbc_zw (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) :
    probeZ d ξ = d.C *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) ∧
      probeZhat d ξ = d.Cᴴ *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) := by
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · rw [(sbc_zC d hm hβ hy ξ y).1]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [(sbc_zC d hm hβ hy ξ y).2]
    simp only [mulVec, dotProduct, conjTranspose_apply]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- `‖Cw‖₂² = Im(w*Cw)` from `C − C* = 2iCC*` and `CC* = C*C`. -/
private theorem sbc_ward (C : Matrix (Site l) (Site l) ℂ)
    (hsk : C - Cᴴ = (2 * Complex.I) • (C * Cᴴ)) (hcm : C * Cᴴ = Cᴴ * C) (w : Site l → ℂ) :
    ∑ x, ‖(C *ᵥ w) x‖ ^ 2 = (star w ⬝ᵥ (C *ᵥ w)).im := by
  have h : C - Cᴴ = (2 * Complex.I) • (Cᴴ * C) := by rw [← hcm]; exact hsk
  set S := ∑ x, ‖(C *ᵥ w) x‖ ^ 2 with hS
  set z := star w ⬝ᵥ (C *ᵥ w) with hz
  have hdot : ∀ v : Site l → ℂ, star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := fun v => by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have hSz : (S : ℂ) = star w ⬝ᵥ ((Cᴴ * C) *ᵥ w) := by
    rw [hS, ← hdot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hadj : star w ⬝ᵥ (Cᴴ *ᵥ w) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
    rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h, sub_mulVec, dotProduct_sub,
      hadj]
  have e' := congrArg Complex.im e
  simp [Complex.mul_im] at e'
  linarith

/-- Near a state of the root domain, `R = Im ∑_{a,b} ξ̄_a ξ_b r_a C_ab r_b`. -/
private theorem sbc_Rev {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) =ᶠ[𝓝 p] fun p' =>
      (((∑ a, ∑ b, (star (ξ a) * ξ b) *
        ((((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a))⁻¹ : ℝ) : ℂ) *
          ((stateData' H0 E γ p').C a b *
            (((Real.sqrt ((stateData' H0 E γ p').h *
              (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)))).im :
        ℝ) : ℂ) := by
  filter_upwards [((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp] with p' hp'
  obtain ⟨hm, hβ, hy, hsk, hcm, -⟩ := sbc_data hH hγ hp'
  rw [sqSum, (sbc_zw _ hm hβ hy ξ).1, sbc_ward _ hsk hcm]
  congr 2
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- (N3), (D3) and `R²`: noise and drift of `R = ‖z‖₂²` and of `R²`. -/
private theorem sbc_R {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ξ : Site l → ℂ) (d : RespData l) (hd : d = stateData' H0 E γ p) (z : Site l → ℂ)
    (hz : z = probeZ d ξ) (j : Site l) :
    noiseCoef γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j =
        ((-(∑ a, star (probeZhat d ξ a) * d.ξ j a * z a).im : ℝ) : ℂ) ∧
      gen γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p =
        (((∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ z) a).im : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p j =
        ((2 * sqSum z * -(∑ a, star (probeZhat d ξ a) * d.ξ j a * z a).im : ℝ) : ℂ) ∧
      gen γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p =
        ((2 * sqSum z * (∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ z) a).im +
          ∑ i, ((∑ a, star (probeZhat d ξ a) * d.ξ i a * z a).im) ^ 2 : ℝ) : ℂ) := by
  subst hd hz
  obtain ⟨hm, hβ, hy, -⟩ := sbc_data hH hγ hp
  have hr := fun a => sbc_r hH hγ hp a
  have hT := fun a b => sbc_Cr hH hγ hp a b
  have hU : ∀ a b, ContDiffAt ℝ 2 (fun p' =>
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData' H0 E γ p').C a b *
          (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ))) p :=
    fun a b => (hr a).1.mul (hT a b).1
  have hV : ∀ a b, ContDiffAt ℝ 2 (fun p' => (star (ξ a) * ξ b) *
      ((((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData' H0 E γ p').C a b *
          (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)))) p :=
    fun a b => contDiffAt_const.mul (hU a b)
  have hW : ∀ a, ContDiffAt ℝ 2 (fun p' => ∑ b, (star (ξ a) * ξ b) *
      ((((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData' H0 E γ p').C a b *
          (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ)))) p :=
    fun a => ContDiffAt.sum fun b _ => hV a b
  have hQ := ContDiffAt.sum (s := Finset.univ) fun a _ => hW a
  have hS1 := sbc_sum γ _ (fun a => sbc_sliceZ (hW a)) (fun a => sbc_sliceS (hW a))
  have hS2 := fun a => sbc_sum γ _ (fun b => sbc_sliceZ (hV a b))
    (fun b => sbc_sliceS (hV a b))
  have hK := fun a b => sbc_cmul hγ (star (ξ a) * ξ b) (hU a b)
  have hP := fun a b => gen_prod_rule hγ (hr a).1 (hT a b).1
  have hL := sbc_clm γ (Complex.ofRealCLM.comp Complex.imCLM) hQ
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.imCLM_apply] at hL
  have hc := sbc_congr γ (sbc_Rev hH hγ hp ξ)
  set d := stateData' H0 E γ p with hd
  set w : Site l → ℂ := fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) with hw
  obtain ⟨hzw, hzhw⟩ := sbc_zw d hm hβ hy ξ
  -- the terms `r_a C_ab r_b`
  have hn : ∀ j a b, noiseCoef γ (fun p' =>
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData' H0 E γ p').C a b *
          (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ))) p j =
      (((Real.sqrt (d.h * d.y a))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) *
        d.Nxi j a b := fun j a b => by
    rw [(hP a b).1 j, (hr a).2.1, (hT a b).2.1]
    push_cast
    ring
  have hg : ∀ a b, gen γ (fun p' =>
      (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData' H0 E γ p').C a b *
          (((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b))⁻¹ : ℝ) : ℂ))) p =
      (((Real.sqrt (d.h * d.y a))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) *
        (d.C * d.Vc * d.C) a b := fun a b => by
    rw [(hP a b).2, (hr a).2.2, (hT a b).2.2]
    simp only [(hr a).2.1, (hT a b).2.1]
    have := sbc_RQalg (d.C a b) ((d.C * d.Vc * d.C) a b)
      (((Real.sqrt (d.h * d.y a))⁻¹ : ℝ) : ℂ) (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)
      ((d.v a).im : ℂ) (fun i => ((d.u i a).im : ℂ)) (fun i => d.Nxi i a b)
    beta_reduce at this
    push_cast at this ⊢
    linear_combination this
  -- the double sums as pairings
  have hpair : ∀ M : Matrix (Site l) (Site l) ℂ, ∑ a, ∑ b, (star (ξ a) * ξ b) *
      ((((Real.sqrt (d.h * d.y a))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) *
        M a b) = star w ⬝ᵥ (M *ᵥ w) := fun M => by
    simp only [dotProduct, mulVec, Finset.mul_sum, hw]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hvC : star w ᵥ* d.C = star (d.Cᴴ *ᵥ w) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  have hN : ∀ j, star w ⬝ᵥ (d.Nxi j *ᵥ w) =
      -∑ a, star (probeZhat d ξ a) * d.ξ j a * probeZ d ξ a := fun j => by
    rw [sbc_Nxi, dotProduct_neg, dotProduct_mulVec, hvC, ← hzhw, ← hzw]
    simp only [dotProduct, Pi.star_apply, mul_assoc]
  have hG : star w ⬝ᵥ ((d.C * d.Vc * d.C) *ᵥ w) =
      ∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ probeZ d ξ) a := by
    rw [sbc_CVC, dotProduct_mulVec, hvC, ← hzhw, ← hzw]
    rfl
  have hnR : ∀ j, noiseCoef γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j =
      ((-(∑ a, star (probeZhat d ξ a) * d.ξ j a * probeZ d ξ a).im : ℝ) : ℂ) := fun j => by
    rw [hc.1 j, hL.1 j, hS1.1 j]
    simp only [fun a => (hS2 a).1 j, fun a b => (hK a b).1 j, hn]
    rw [hpair, hN, Complex.neg_im]
  have hgR : gen γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p =
      (((∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ probeZ d ξ) a).im : ℝ) : ℂ) := by
    rw [hc.2, hL.2, hS1.2]
    simp only [fun a => (hS2 a).2, fun a b => (hK a b).2, hg]
    rw [hpair, hG]
  -- the square `R²`
  have hRc : ContDiffAt ℝ 2 (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p :=
    sbc_ofReal (ContDiffAt.sum fun x _ =>
      sbc_normSq (stateData_contDiff' hH hγ hp ξ x x).2.2.2.2.1)
  have hsq := sbc_sq hγ hRc
    (G := fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ))
    (Eventually.of_forall fun p' => by push_cast; ring)
  refine ⟨hnR j, hgR, ?_, ?_⟩
  · rw [hsq.1 j, hnR j]
    push_cast
    ring
  · rw [hsq.2, hgR]
    simp only [hnR]
    push_cast
    simp only [neg_sq]
    ring

/-- The bare noise has coordinate variance `c_x(Pu)_x`, `u = |z|²/c`. -/
private theorem sbc_bare (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (z : Site l → ℂ) (x : Site l) :
    ∑ j, ‖(d.C *ᵥ fun y => d.Zdir j y * z y) x‖ ^ 2 =
      d.mass x * ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmc : 0 < d.m * d.mass j := mul_pos hm (hc j)
  have hs : 0 < Real.sqrt (d.m * d.mass j) := Real.sqrt_pos.mpr hmc
  have hv : (d.C *ᵥ fun y => d.Zdir j y * z y) x =
      d.C x j * (((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * z j) := by
    simp only [mulVec, dotProduct, RespData.Zdir, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hv, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hs), mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hmc.le]
  simp only [RespData.P, RespData.D]
  have := hc x
  have := hc j
  field_simp

/-! ### The weighted moment `F_v` and the ratio `Y = F_v/R²` -/

/-- `R = ‖z‖₂²` is `C²` at a state of the root domain. -/
private theorem sbc_Rsmooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => sqSum (probeZ (stateData' H0 E γ p') ξ)) p :=
  ContDiffAt.sum fun x _ => sbc_normSq (stateData_contDiff' hH hγ hp ξ x x).2.2.2.2.1

/-- `q_x = |z_x|⁴/c_x` is `C²` at a state of the root domain. -/
private theorem sbc_qsmooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p := by
  have hsd := stateData_contDiff' hH hγ hp ξ x x
  have h := ((sbc_normSq hsd.2.2.2.2.1).pow 2).div hsd.2.2.1
    ((sbc_data hH hγ hp).2.2.2.2.2.2.1 x).ne'
  simp only [← pow_mul] at h
  exact sbc_ofReal h

/-- `𝓛∑_x v(s)_x⁴G_x = ∑_x ((v_x⁴)′G_x + v_x⁴𝓛G_x)` for `C²` coordinates `G_x`. -/
private theorem sbc_bridge (γ : ℝ) {p : (Site l → ℝ) × ℝ} (v : ℝ → Site l → ℝ)
    (v4' : Site l → ℝ) (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (G : Site l → (Site l → ℝ) × ℝ → ℂ) (hG : ∀ x, ContDiffAt ℝ 2 (G x) p) :
    gen γ (fun p' => ∑ x, ((v p'.2 x ^ 4 : ℝ) : ℂ) * G x p') p =
      ∑ x, ((v4' x : ℂ) * G x p + ((v p.2 x ^ 4 : ℝ) : ℂ) * gen γ (G x) p) := by
  have hS := sbc_sum γ (fun x p' => ((v p'.2 x ^ 4 : ℝ) : ℂ) * G x p')
    (fun x => (contDiffAt_const (c := ((v p.2 x ^ 4 : ℝ) : ℂ))).mul (sbc_sliceZ (hG x)))
    (fun x => (hv x).ofReal_comp.differentiableAt.mul (sbc_sliceS (hG x)))
  rw [hS.2]
  exact Finset.sum_congr rfl fun x _ => (sbc_sfac γ (hv x) (hG x)).2

/-- `n_jF_v = ∑_x v_x⁴ n_jq_x` for a fixed multiplier `v`. -/
private theorem sbc_Fnoise {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (v : Site l → ℝ) (j : Site l) :
    noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') v
        (probeZ (stateData' H0 E γ p') ξ) : ℝ) :
      ℂ)) p j = ∑ x, ((v x ^ 4 : ℝ) : ℂ) * noiseCoef γ (fun p' =>
        ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
          (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p j := by
  have hfun : (fun p' => ((probeF (stateData' H0 E γ p') v (probeZ (stateData' H0 E γ p') ξ) : ℝ) :
      ℂ)) = fun p' => ∑ x, ((v x ^ 4 : ℝ) : ℂ) *
        ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 / (stateData' H0 E γ p').mass x : ℝ) : ℂ) := by
    funext p'
    simp only [probeF]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  have hc := fun x => (contDiffAt_const (c := ((v x ^ 4 : ℝ) : ℂ))).mul
    (sbc_qsmooth hH hγ hp ξ x)
  rw [hfun, (sbc_sum γ _ (fun x => sbc_sliceZ (hc x)) (fun x => sbc_sliceS (hc x))).1 j]
  exact Finset.sum_congr rfl fun x _ => (sbc_cmul hγ _ (sbc_qsmooth hH hγ hp ξ x)).1 j

/-- The collection of terms in the drift of `Y = ∑_x v_x⁴q_x/R²`. -/
private theorem sbc_Yalg (v4' V Q LQ nR : Site l → ℂ) (nQ : Site l → Site l → ℂ) (R LR : ℂ)
    (hR : R ≠ 0) :
    ∑ x, (v4' x * (Q x * (R ^ 2)⁻¹) + V x * (LQ x * (R ^ 2)⁻¹ +
      Q x * (-((R ^ 2)⁻¹ ^ 2 * (2 * R * LR + ∑ j, nR j ^ 2)) +
        (R ^ 2)⁻¹ ^ 3 * ∑ j, (2 * R * nR j) ^ 2) +
      ∑ j, nQ x j * -((R ^ 2)⁻¹ ^ 2 * (2 * R * nR j)))) =
    (∑ x, (v4' x * Q x + V x * LQ x)) / R ^ 2 - 2 * (∑ x, V x * Q x) * LR / R ^ 3 -
      2 * (∑ j, (∑ x, V x * nQ x j) * nR j) / R ^ 3 +
      3 * (∑ x, V x * Q x) * (∑ j, nR j ^ 2) / R ^ 4 := by
  have E1 : ∀ x, ∑ j, nQ x j * -((R ^ 2)⁻¹ ^ 2 * (2 * R * nR j)) =
      -(2 / R ^ 3) * ∑ j, nQ x j * nR j := fun x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have E2 : ∑ j, (2 * R * nR j) ^ 2 = 4 * R ^ 2 * ∑ j, nR j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have E3 : ∑ j, (∑ x, V x * nQ x j) * nR j = ∑ x, V x * ∑ j, nQ x j * nR j := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [E1, E2]
  rw [E3]
  set Lι := -((R ^ 2)⁻¹ ^ 2 * (2 * R * LR + ∑ j, nR j ^ 2)) + (R ^ 2)⁻¹ ^ 3 *
    (4 * R ^ 2 * ∑ j, nR j ^ 2)
  have L : ∑ x, (v4' x * (Q x * (R ^ 2)⁻¹) + V x * (LQ x * (R ^ 2)⁻¹ + Q x * Lι +
      -(2 / R ^ 3) * ∑ j, nQ x j * nR j)) =
      (R ^ 2)⁻¹ * (∑ x, v4' x * Q x) + (R ^ 2)⁻¹ * (∑ x, V x * LQ x) +
        Lι * (∑ x, V x * Q x) + -(2 / R ^ 3) * ∑ x, V x * ∑ j, nQ x j * nR j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [L, Finset.sum_add_distrib]
  simp only [Lι]
  field_simp
  ring

/-- (D4): drift of `Y = F_v/R²` with a multiplier `v(s)`. -/
private theorem sbc_Y {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ)
    (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (d : RespData l) (hd : d = stateData' H0 E γ p) (z : Site l → ℂ) (hz : z = probeZ d ξ)
    (hR : 0 < sqSum z) :
    gen γ (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2) (probeZ (stateData' H0 E γ p') ξ) /
        sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p =
      (∑ x, ((v4' x : ℂ) * ((‖z x‖ ^ 4 / d.mass x : ℝ) : ℂ) + ((v p.2 x ^ 4 : ℝ) : ℂ) *
          gen γ (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
            (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p)) / ((sqSum z ^ 2 : ℝ) : ℂ) -
        2 * ((probeF d (v p.2) z : ℝ) : ℂ) *
          gen γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p /
          ((sqSum z ^ 3 : ℝ) : ℂ) -
        2 * (∑ j, noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') (v p.2)
            (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j *
          noiseCoef γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j) /
          ((sqSum z ^ 3 : ℝ) : ℂ) +
        3 * ((probeF d (v p.2) z : ℝ) : ℂ) * (∑ j, noiseCoef γ (fun p' =>
            ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j ^ 2) /
          ((sqSum z ^ 4 : ℝ) : ℂ) := by
  subst hd hz
  have hRr := sbc_Rsmooth hH hγ hp ξ
  have hRc := sbc_ofReal hRr
  have hR2 : ContDiffAt ℝ 2 (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p :=
    sbc_ofReal (hRr.pow 2)
  have hιc : ContDiffAt ℝ 2 (fun p' => (((sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2)⁻¹ : ℝ) :
      ℂ)) p := sbc_ofReal ((hRr.pow 2).inv (pow_pos hR 2).ne')
  have hev : ∀ᶠ p' in 𝓝 p, 0 < sqSum (probeZ (stateData' H0 E γ p') ξ) :=
    hRr.continuousAt.eventually (lt_mem_nhds hR)
  have hI := sbc_inv hγ hιc hR2 (hev.mono fun p' h => by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos h 2).ne', Complex.ofReal_one])
  have hsq := sbc_sq hγ hRc
    (G := fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ))
    (Eventually.of_forall fun p' => by push_cast; ring)
  have hQ := fun x => sbc_qsmooth hH hγ hp ξ x
  have hG := fun x => (hQ x).mul hιc
  have hfun : (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
      (probeZ (stateData' H0 E γ p') ξ) /
      sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) = fun p' => ∑ x,
        ((v p'.2 x ^ 4 : ℝ) : ℂ) * (((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
          (stateData' H0 E γ p').mass x : ℝ) : ℂ) *
          (((sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    funext p'
    simp only [probeF]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hPF : ((probeF (stateData' H0 E γ p) (v p.2) (probeZ (stateData' H0 E γ p) ξ) : ℝ) : ℂ) =
      ∑ x, ((v p.2 x ^ 4 : ℝ) : ℂ) * ((‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 4 /
        (stateData' H0 E γ p).mass x : ℝ) : ℂ) := by
    simp only [probeF]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hfun, sbc_bridge γ v v4' hv _ hG]
  simp only [fun x => (gen_prod_rule hγ (hQ x) hιc).2, hI.1, hI.2, hsq.1, hsq.2,
    sbc_Fnoise hH hγ hp ξ (v p.2), hPF]
  have hR0 : ((sqSum (probeZ (stateData' H0 E γ p) ξ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hR.ne'
  have key := sbc_Yalg (fun x => (v4' x : ℂ)) (fun x => ((v p.2 x ^ 4 : ℝ) : ℂ))
    (fun x => ((‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 4 / (stateData' H0 E γ p).mass x : ℝ) : ℂ))
    (fun x => gen γ (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p)
    (fun j => noiseCoef γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j)
    (fun x j => noiseCoef γ (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p j)
    ((sqSum (probeZ (stateData' H0 E γ p) ξ) : ℝ) : ℂ)
    (gen γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p) hR0
  beta_reduce at key
  push_cast at key ⊢
  linear_combination key

/-! ### Hölder estimates for the drift and the bracket of `F_v` -/

/-- Weighted Cauchy–Schwarz: `∑ f g/c ≤ (∑ f²/c)^{1/2}(∑ g²/c)^{1/2}` for `c > 0`. -/
private theorem sbc_wcs (c f g : Site l → ℝ) (hc : ∀ x, 0 < c x) (A B X : ℝ)
    (hA : ∑ x, f x ^ 2 / c x = A) (hB : ∑ x, g x ^ 2 / c x = B)
    (hX : X = ∑ x, f x * g x / c x) : X ≤ √A * √B := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => f x / √(c x))
    (fun x => g x / √(c x))
  have e : ∀ x, √(c x) ^ 2 = c x := fun x => Real.sq_sqrt (hc x).le
  have e' : ∀ x, √(c x) * √(c x) = c x := fun x => Real.mul_self_sqrt (hc x).le
  simp only [div_pow, e, div_mul_div_comm, e'] at h
  rw [hX, ← hA, ← hB]
  exact h

/-- `‖f‖₄ = (∑_x |f_x|⁴/c_x)^{1/4}` for the weighted norm `wNorm 4 c` (§7.1.5). -/
private theorem sbc_w4 (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (g : Site l → ℂ) :
    wNorm 4 c g = √(√(∑ x, ‖g x‖ ^ 4 / c x)) := by
  have hX : 0 ≤ ∑ x, ‖g x‖ ^ 4 / c x :=
    Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hc x).le
  have e1 : ∀ x, c x ^ (1 - (4 : ℝ) / 2) * ‖g x‖ ^ (4 : ℝ) = ‖g x‖ ^ 4 / c x := fun x => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat]
    ring
  unfold wNorm
  simp only [e1]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hX]
  norm_num

/-- `F^{3/4} = F^{1/2}F^{1/4}` for `F ≥ 0`. -/
private theorem sbc_34 {F : ℝ} (hF : 0 ≤ F) : F ^ (3 / 4 : ℝ) = √F * √(√F) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hF, ← Real.rpow_add' hF (by norm_num)]
  norm_num

/-- `‖r w‖⁴ = r⁴‖w‖⁴` for real `r`. -/
private theorem sbc_n4 (r : ℝ) (w : ℂ) : ‖(r : ℂ) * w‖ ^ 4 = r ^ 4 * ‖w‖ ^ 4 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← abs_pow,
    abs_of_nonneg (by positivity)]

/-- `‖r‖⁴ = r⁴` for real `r`. -/
private theorem sbc_n4r (r : ℝ) : ‖(r : ℂ)‖ ^ 4 = r ^ 4 := by
  rw [Complex.norm_real, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

/-- Minkowski in `ℓ²_j`: `∑_j|b_j − e_j|² ≤ T + 2√T s + s²`, `T = ∑_j|b_j|²`, `s² = ∑_j|e_j|²`. -/
private theorem sbc_mink (b0 e : Site l → ℂ) (s : ℝ) (hs : √(∑ i, ‖e i‖ ^ 2) = s) :
    ∑ i, ‖b0 i - e i‖ ^ 2 ≤ (∑ i, ‖b0 i‖ ^ 2) + 2 * (√(∑ i, ‖b0 i‖ ^ 2) * s) + s ^ 2 := by
  have h1 : ∑ i, ‖b0 i - e i‖ ^ 2 ≤ ∑ i, (‖b0 i‖ + ‖e i‖) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖b0 i‖) (fun i => ‖e i‖)
  have h3 : ∑ i, (‖b0 i‖ + ‖e i‖) ^ 2 =
      (∑ i, ‖b0 i‖ ^ 2) + 2 * (∑ i, ‖b0 i‖ * ‖e i‖) + ∑ i, ‖e i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : s ^ 2 = ∑ i, ‖e i‖ ^ 2 := by
    rw [← hs, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  rw [hs] at h2
  linarith

/-- The pointwise bound of the drift of `q_x` (Hessian bound and Minkowski). -/
private theorem sbc_ptw (z b : ℂ) (b0 e : Site l → ℂ) (V c s : ℝ) (hV : 0 ≤ V) (hc : 0 < c)
    (hs : √(∑ i, ‖e i‖ ^ 2) = s) :
    V * ((4 * ‖z‖ ^ 2 * (star z * b).re + 2 * ‖z‖ ^ 2 * (∑ i, ‖b0 i - e i‖ ^ 2) +
      4 * ∑ i, ((star z * (b0 i - e i)).re) ^ 2) / c) ≤
    4 * (V * ‖z‖ ^ 2 * (‖z‖ * ‖b‖) / c) + 6 * (V * ‖z‖ ^ 2 * (∑ i, ‖b0 i‖ ^ 2) / c) +
      12 * (V * ‖z‖ ^ 2 * (√(∑ i, ‖b0 i‖ ^ 2) * s) / c) + 6 * (V * ‖z‖ ^ 2 * s ^ 2 / c) := by
  have h1 : (star z * b).re ≤ ‖z‖ * ‖b‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have h2 : ∑ i, ((star z * (b0 i - e i)).re) ^ 2 ≤ ‖z‖ ^ 2 * ∑ i, ‖b0 i - e i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (star z * (b0 i - e i))) 2
    rw [sq_abs, norm_mul, norm_star, mul_pow] at this
    exact this
  have h3 := sbc_mink b0 e s hs
  have hW : 0 ≤ ‖z‖ ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left h1 hW
  have e3 := mul_le_mul_of_nonneg_left h3 hW
  have key : 4 * ‖z‖ ^ 2 * (star z * b).re + 2 * ‖z‖ ^ 2 * (∑ i, ‖b0 i - e i‖ ^ 2) +
      4 * ∑ i, ((star z * (b0 i - e i)).re) ^ 2 ≤
      4 * (‖z‖ ^ 2 * (‖z‖ * ‖b‖)) + 6 * (‖z‖ ^ 2 * (∑ i, ‖b0 i‖ ^ 2)) +
        12 * (‖z‖ ^ 2 * (√(∑ i, ‖b0 i‖ ^ 2) * s)) + 6 * (‖z‖ ^ 2 * s ^ 2) := by
    nlinarith
  have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right key hc.le) hV
  refine this.trans_eq ?_
  field_simp

/-- Hölder with exponents `3/4 + 1/4`: `∑_x v_x⁴|z_x|³|b_x|/c_x ≤ F_v^{3/4}‖vb‖₄`. -/
private theorem sbc_h34 (d : RespData l) (hc : ∀ x, 0 < d.mass x) (v : Site l → ℝ)
    (z b : Site l → ℂ) :
    ∑ x, v x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖b x‖) / d.mass x ≤
      probeF d v z ^ (3 / 4 : ℝ) * wNorm 4 d.mass (fun x => (v x : ℂ) * b x) := by
  have hF0 : 0 ≤ probeF d v z :=
    Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hc x).le
  rw [sbc_34 hF0, sbc_w4 d.mass hc]
  simp only [sbc_n4]
  have hA : ∑ x, (v x ^ 2 * ‖z x‖ ^ 2) ^ 2 / d.mass x = probeF d v z := by
    simp only [probeF]
    exact Finset.sum_congr rfl fun x _ => by ring
  have w2 := sbc_wcs d.mass (fun x => v x ^ 2 * ‖z x‖ ^ 2) (fun x => v x ^ 2 * ‖b x‖ ^ 2) hc
    (probeF d v z) (∑ x, v x ^ 4 * ‖b x‖ ^ 4 / d.mass x)
    (∑ x, v x ^ 4 * ‖z x‖ ^ 2 * ‖b x‖ ^ 2 / d.mass x) hA
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
  have w1 := sbc_wcs d.mass (fun x => v x ^ 2 * ‖z x‖ ^ 2)
    (fun x => v x ^ 2 * (‖z x‖ * ‖b x‖)) hc (probeF d v z)
    (∑ x, v x ^ 4 * ‖z x‖ ^ 2 * ‖b x‖ ^ 2 / d.mass x)
    (∑ x, v x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖b x‖) / d.mass x) hA
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
  have := w1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt w2).trans_eq
    (Real.sqrt_mul (Real.sqrt_nonneg _) _)) (Real.sqrt_nonneg _))
  rw [mul_assoc]
  exact this

/-- The drift of `F_v` with its explicit remainder (drift insertion, cross term,
squared correction). -/
private theorem sbc_FvDrift {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ)
    (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (d : RespData l) (hd : d = stateData' H0 E γ p) (z : Site l → ℂ) (hz : z = probeZ d ξ) :
    (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
        (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p).re ≤
      (∑ x, v4' x * (‖z x‖ ^ 4 / d.mass x)) - probeF d (v p.2) z +
        6 * (∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
          ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y)) +
        (4 * probeF d (v p.2) z ^ (3 / 4 : ℝ) *
            wNorm 4 d.mass (fun x => (v p.2 x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) x) +
          12 * Real.sqrt (∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
              ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y)) *
            wNorm 4 d.mass (fun x => (v p.2 x : ℂ) * z x) *
            wNorm 4 d.mass (fun x => ((v p.2 x * Real.sqrt (∑ j,
              ‖(d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2) : ℝ) : ℂ)) +
          6 * wNorm 4 d.mass (fun x => (v p.2 x : ℂ) * z x) ^ 2 *
            wNorm 4 d.mass (fun x => ((v p.2 x * Real.sqrt (∑ j,
              ‖(d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2) : ℝ) : ℂ)) ^ 2) := by
  subst hd hz
  obtain ⟨hm, -, -, -, -, -, hc, hdet⟩ := sbc_data hH hγ hp
  have hQ := fun x => sbc_qsmooth hH hγ hp ξ x
  have hfun : (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
      (probeZ (stateData' H0 E γ p') ξ) :
      ℝ) : ℂ)) = fun p' => ∑ x, ((v p'.2 x ^ 4 : ℝ) : ℂ) *
        ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 / (stateData' H0 E γ p').mass x : ℝ) : ℂ) := by
    funext p'
    simp only [probeF]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hfun, sbc_bridge γ v v4' hv _ hQ]
  simp only [fun x => (sbc_q hH hγ hp ξ _ rfl _ rfl x x).2]
  rw [Complex.re_sum]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  set d := stateData' H0 E γ p with hd
  have hS : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hξ : ∀ i, d.ξ i = d.Zdir i - d.u i := fun i => by
    have h : d.S *ᵥ d.Zdir i - (d.S * d.Qd) *ᵥ d.Zdir i = d.Zdir i := by
      rw [← Matrix.sub_mulVec]
      nth_rewrite 1 [← mul_one d.S]
      rw [← mul_sub, hS, Matrix.one_mulVec]
    rw [RespData.ξ, RespData.u, sub_neg_eq_add]
    exact sub_eq_iff_eq_add.mp h
  generalize probeZ d ξ = z
  have hae : ∀ i, (d.C *ᵥ fun y => d.ξ i y * z y) =
      (d.C *ᵥ fun y => d.Zdir i y * z y) - (d.C *ᵥ fun y => d.u i y * z y) := fun i => by
    rw [← Matrix.mulVec_sub]
    congr 1
    funext y
    simp only [hξ i, Pi.sub_apply]
    ring
  have hbare := sbc_bare d hm hc z
  simp only [hae, Pi.sub_apply]
  obtain ⟨b0, hb0⟩ : ∃ b0 : Site l → Site l → ℂ, ∀ i,
      (d.C *ᵥ fun y => d.Zdir i y * z y) = b0 i := ⟨_, fun i => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Site l → Site l → ℂ, ∀ i,
      (d.C *ᵥ fun y => d.u i y * z y) = e i := ⟨_, fun i => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Site l → ℂ, d.C *ᵥ (d.Vc *ᵥ z) = b := ⟨_, rfl⟩
  simp only [hb0, he, hb] at hbare ⊢
  obtain ⟨K, hK⟩ : ∃ K : Site l → ℝ, ∀ x, ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) = K x :=
    ⟨_, fun x => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Site l → ℝ, ∀ x, √(∑ i, ‖e i x‖ ^ 2) = σ x := ⟨_, fun x => rfl⟩
  simp only [hK, hσ] at hbare ⊢
  simp only [probeF, sbc_w4 d.mass hc, sbc_n4, sbc_n4r]
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => hσ x ▸ Real.sqrt_nonneg _
  have hT : ∀ x, 0 ≤ ∑ i, ‖b0 i x‖ ^ 2 := fun x => Finset.sum_nonneg fun i _ => by positivity
  set F := ∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 4 / d.mass x with hF
  set Pm := ∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) * K x with hPm
  set Bs := ∑ x, v p.2 x ^ 4 * ‖b x‖ ^ 4 / d.mass x with hBs
  set Ss := ∑ x, (v p.2 x * σ x) ^ 4 / d.mass x with hSs
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hc x).le
  rw [sbc_34 hF0]
  have hpt := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    sbc_ptw (z x) (b x) (fun i => b0 i x) (fun i => e i x) (v p.2 x ^ 4) (d.mass x) (σ x)
      (by positivity) (hc x) (hσ x)
  beta_reduce at hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
  have hS2 : ∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * (∑ i, ‖b0 i x‖ ^ 2) / d.mass x = Pm :=
    Finset.sum_congr rfl fun x _ => by
      have := (hc x).ne'
      rw [hbare x]
      field_simp
  -- drift insertion
  have w2 := sbc_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ ^ 2) (fun x => v p.2 x ^ 2 * ‖b x‖ ^ 2)
    hc F Bs (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * ‖b x‖ ^ 2 / d.mass x)
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
    (Finset.sum_congr rfl fun x _ => by ring)
  have w1 := sbc_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ ^ 2)
    (fun x => v p.2 x ^ 2 * (‖z x‖ * ‖b x‖)) hc F
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * ‖b x‖ ^ 2 / d.mass x)
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖b x‖) / d.mass x)
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
    (Finset.sum_congr rfl fun x _ => by ring)
  have hS1 := w1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt w2).trans_eq
    (Real.sqrt_mul (Real.sqrt_nonneg _) _)) (Real.sqrt_nonneg F))
  -- squared correction
  have w4 := sbc_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ ^ 2)
    (fun x => v p.2 x ^ 2 * σ x ^ 2) hc F Ss
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * σ x ^ 2 / d.mass x)
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
    (Finset.sum_congr rfl fun x _ => by ring)
  have hS4 : ∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * σ x ^ 2 / d.mass x ≤ √(√F) ^ 2 * √(√Ss) ^ 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact w4
  -- cross term
  have w3 := sbc_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ * √(∑ i, ‖b0 i x‖ ^ 2))
    (fun x => v p.2 x ^ 2 * ‖z x‖ * σ x) hc Pm
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * σ x ^ 2 / d.mass x)
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * (√(∑ i, ‖b0 i x‖ ^ 2) * σ x) / d.mass x)
    (Finset.sum_congr rfl fun x _ => by
      have := (hc x).ne'
      rw [mul_pow, Real.sq_sqrt (hT x), hbare x]
      field_simp)
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
  have hS3 := w3.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt w4).trans_eq
    (Real.sqrt_mul (Real.sqrt_nonneg _) _)) (Real.sqrt_nonneg Pm))
  have hsplit : ∀ x, v4' x * (‖z x‖ ^ 4 / d.mass x) + v p.2 x ^ 4 * (-(‖z x‖ ^ 4 / d.mass x) +
      (4 * ‖z x‖ ^ 2 * (star (z x) * b x).re + 2 * ‖z x‖ ^ 2 * (∑ i, ‖b0 i x - e i x‖ ^ 2) +
        4 * ∑ i, ((star (z x) * (b0 i x - e i x)).re) ^ 2) / d.mass x) =
      v4' x * (‖z x‖ ^ 4 / d.mass x) - v p.2 x ^ 4 * ‖z x‖ ^ 4 / d.mass x +
        v p.2 x ^ 4 * ((4 * ‖z x‖ ^ 2 * (star (z x) * b x).re + 2 * ‖z x‖ ^ 2 *
          (∑ i, ‖b0 i x - e i x‖ ^ 2) + 4 * ∑ i, ((star (z x) * (b0 i x - e i x)).re) ^ 2) /
            d.mass x) := fun x => by ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← hF]
  linarith

/-- The bracket of `F_v` in a unit real direction `θ`. -/
private theorem sbc_FvBracket {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (v : Site l → ℝ)
    (d : RespData l) (hd : d = stateData' H0 E γ p) (z : Site l → ℂ) (hz : z = probeZ d ξ)
    (θ : Site l → ℝ) :
    ‖∑ j, (θ j : ℂ) * noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') v
        (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j‖ ≤
      4 * probeF d v z ^ (3 / 4 : ℝ) * wNorm 4 d.mass (fun x => (v x : ℂ) *
        (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) := by
  subst hd hz
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := sbc_data hH hγ hp
  simp only [sbc_Fnoise hH hγ hp ξ v, fun j x => (sbc_q hH hγ hp ξ _ rfl _ rfl j x).1]
  set d := stateData' H0 E γ p with hd
  generalize probeZ d ξ = z
  obtain ⟨a, ha⟩ : ∃ a : Site l → Site l → ℂ, ∀ j,
      (d.C *ᵥ fun y => d.ξ j y * z y) = a j := ⟨_, fun j => rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : Site l → ℂ,
      (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) = g := ⟨_, rfl⟩
  have hg : ∀ x, g x = -∑ j, (θ j : ℂ) * a j x := fun x => by
    rw [← hgd]
    simp only [← ha, mulVec, dotProduct, neg_mul, Finset.sum_mul, Finset.mul_sum, mul_neg,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hre : ∀ x, (star (z x) * g x).re = -∑ j, θ j * (star (z x) * a j x).re := fun x => by
    rw [hg x, mul_neg, Complex.neg_re, Finset.mul_sum, Complex.re_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by
      rw [mul_left_comm, Complex.re_ofReal_mul])
  simp only [ha, hgd]
  have hpt : ∀ x, v x ^ 4 * (4 * ‖z x‖ ^ 2 * (star (z x) * g x).re / d.mass x) =
      ∑ j, θ j * (v x ^ 4 * (-4 * ‖z x‖ ^ 2 * (star (z x) * a j x).re / d.mass x)) := fun x => by
    rw [hre x, show v x ^ 4 * (4 * ‖z x‖ ^ 2 * (-∑ j, θ j * (star (z x) * a j x).re) /
        d.mass x) = (-4 * v x ^ 4 * ‖z x‖ ^ 2 / d.mass x) *
          ∑ j, θ j * (star (z x) * a j x).re by ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : (∑ j, (θ j : ℂ) * ∑ x, ((v x ^ 4 : ℝ) : ℂ) *
      ((-4 * ‖z x‖ ^ 2 * (star (z x) * a j x).re / d.mass x : ℝ) : ℂ)) =
      ((∑ x, v x ^ 4 * (4 * ‖z x‖ ^ 2 * (star (z x) * g x).re / d.mass x) : ℝ) : ℂ) := by
    simp only [hpt]
    rw [Finset.sum_comm]
    push_cast
    simp only [Finset.mul_sum]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]
  calc |∑ x, v x ^ 4 * (4 * ‖z x‖ ^ 2 * (star (z x) * g x).re / d.mass x)|
      ≤ ∑ x, |v x ^ 4 * (4 * ‖z x‖ ^ 2 * (star (z x) * g x).re / d.mass x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, 4 * (v x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖g x‖) / d.mass x) :=
        Finset.sum_le_sum fun x _ => by
          have hk : 0 ≤ v x ^ 4 * 4 * ‖z x‖ ^ 2 / d.mass x :=
            div_nonneg (by positivity) (hc x).le
          have hR : |(star (z x) * g x).re| ≤ ‖z x‖ * ‖g x‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
          rw [show v x ^ 4 * (4 * ‖z x‖ ^ 2 * (star (z x) * g x).re / d.mass x) =
            (v x ^ 4 * 4 * ‖z x‖ ^ 2 / d.mass x) * (star (z x) * g x).re by ring, abs_mul,
            abs_of_nonneg hk]
          calc v x ^ 4 * 4 * ‖z x‖ ^ 2 / d.mass x * |(star (z x) * g x).re|
              ≤ v x ^ 4 * 4 * ‖z x‖ ^ 2 / d.mass x * (‖z x‖ * ‖g x‖) :=
                mul_le_mul_of_nonneg_left hR hk
            _ = 4 * (v x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖g x‖) / d.mass x) := by ring
    _ = 4 * ∑ x, v x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖g x‖) / d.mass x := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (probeF d v z ^ (3 / 4 : ℝ) * wNorm 4 d.mass (fun x => (v x : ℂ) * g x)) :=
        mul_le_mul_of_nonneg_left (sbc_h34 d hc v z g) (by norm_num)
    _ = _ := by ring

/-! ### Calculus of the noise coefficient and the generator -/

/-- The `Z`-slice of a function that is `C²` at a state is `C²`. -/
private theorem sbs_sliceZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The `s`-slice of a function that is `C²` at a state is differentiable. -/
private theorem sbs_sliceS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The `Z`-slice of a real function that is `C²` at a state is differentiable. -/
private theorem sbs_sliceZr {F : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun Z => F (Z, p.2)) p.1 :=
  (hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)

/-- Composition with a real-linear map commutes with the first two derivatives. -/
private theorem sbs_clmZ (L : ℂ →L[ℝ] ℂ) {f : (Site l → ℝ) → ℂ} {x : Site l → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (v : Site l → ℝ) :
    fderiv ℝ (fun Z => L (f Z)) x v = L (fderiv ℝ f x v) ∧
      iteratedFDeriv ℝ 2 (fun Z => L (f Z)) x (fun _ => v) =
        L (iteratedFDeriv ℝ 2 f x (fun _ => v)) := by
  refine ⟨?_, ?_⟩
  · rw [show (fun Z => L (f Z)) = L ∘ f from rfl,
      fderiv_comp x L.differentiableAt (hf.differentiableAt (by norm_num))]
    simp
  · rw [show (fun Z => L (f Z)) = L ∘ f from rfl, L.iteratedFDeriv_comp_left hf le_rfl]
    rfl

/-- Linearity of the generator over a finite sum, under slice regularity. -/
private theorem sbs_genSum (γ : ℝ) {ι : Type*} [Fintype ι] (F : ι → (Site l → ℝ) × ℝ → ℂ)
    {p : (Site l → ℝ) × ℝ} (hZ : ∀ i, ContDiffAt ℝ 2 (fun Z => F i (Z, p.2)) p.1)
    (hs : ∀ i, DifferentiableAt ℝ (fun s => F i (p.1, s)) p.2) :
    gen γ (fun p' => ∑ i, F i p') p = ∑ i, gen γ (F i) p := by
  simp only [gen]
  rw [deriv_fun_sum fun i _ => hs i,
    iteratedFDeriv_fun_sum_apply (f := fun i Z => F i (Z, p.2)) fun i _ => hZ i]
  simp only [sum_apply]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- A factor depending on `s` alone: `𝓛(aF) = a'F + a·𝓛F`. -/
private theorem sbs_genSfac (γ : ℝ) {a : ℝ → ℝ} {a' : ℝ} {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (ha : HasDerivAt a a' p.2) (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => (a p'.2 : ℂ) * F p') p = (a' : ℂ) * F p + (a p.2 : ℂ) * gen γ F p := by
  have hZ := sbs_sliceZ hF
  have hL := fun v => sbs_clmZ (ContinuousLinearMap.mul ℝ ℂ (a p.2 : ℂ)) hZ v
  simp only [ContinuousLinearMap.mul_apply'] at hL
  have hs : HasDerivAt (fun s => (a s : ℂ) * F (p.1, s))
      ((a' : ℂ) * F (p.1, p.2) + (a p.2 : ℂ) * deriv (fun s => F (p.1, s)) p.2) p.2 :=
    ha.ofReal_comp.mul (sbs_sliceS hF).hasDerivAt
  simp only [gen, hs.deriv, (hL _).2, Prod.mk.eta]
  rw [← Finset.mul_sum]
  ring

/-- `𝓛∑_x v(s)_x⁴G_x = ∑_x ((v_x⁴)′G_x + v_x⁴𝓛G_x)` for `C²` coordinates `G_x`. -/
private theorem sbs_bridge (γ : ℝ) {p : (Site l → ℝ) × ℝ} (v : ℝ → Site l → ℝ)
    (v4' : Site l → ℝ) (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (G : Site l → (Site l → ℝ) × ℝ → ℂ) (hG : ∀ x, ContDiffAt ℝ 2 (G x) p) :
    gen γ (fun p' => ∑ x, ((v p'.2 x ^ 4 : ℝ) : ℂ) * G x p') p =
      ∑ x, ((v4' x : ℂ) * G x p + ((v p.2 x ^ 4 : ℝ) : ℂ) * gen γ (G x) p) := by
  rw [sbs_genSum γ (fun x p' => ((v p'.2 x ^ 4 : ℝ) : ℂ) * G x p')
    (fun x => (contDiffAt_const (c := ((v p.2 x ^ 4 : ℝ) : ℂ))).mul (sbs_sliceZ (hG x)))
    (fun x => (hv x).ofReal_comp.differentiableAt.mul (sbs_sliceS (hG x)))]
  exact Finset.sum_congr rfl fun x _ => sbs_genSfac γ (hv x) (hG x)

omit [NeZero l] in
/-- The noise coefficient only sees the `Z`-slice at the time of the state. -/
private theorem sbs_noise_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : ∀ Z, F (Z, p.2) = G (Z, p.2)) (j : Site l) :
    noiseCoef γ F p j = noiseCoef γ G p j := by
  simp only [noiseCoef]
  congr 3
  funext Z
  exact h Z

/-- The noise coefficient of a real coordinate is real. -/
private theorem sbs_noise_real (γ : ℝ) {g : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hg : DifferentiableAt ℝ (fun Z => g (Z, p.2)) p.1) (j : Site l) :
    noiseCoef γ (fun p' => ((g p' : ℝ) : ℂ)) p j =
      ((Real.sqrt (remVar γ p.2) * fderiv ℝ (fun Z => g (Z, p.2)) p.1 (Pi.single j 1) : ℝ) :
        ℂ) := by
  have h : HasFDerivAt (fun Z => ((g (Z, p.2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun Z => g (Z, p.2)) p.1)) p.1 :=
    Complex.ofRealCLM.hasFDerivAt.comp p.1 hg.hasFDerivAt
  simp only [noiseCoef, h.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  push_cast
  rfl

/-- The derivative of `f/(Hr²)` in a direction `v`, for `r(x) ≠ 0`. -/
private theorem sbs_fderiv_quot {f r : (Site l → ℝ) → ℝ} {x : Site l → ℝ}
    (hf : DifferentiableAt ℝ f x) (hr : DifferentiableAt ℝ r x) (hr0 : r x ≠ 0) (H : ℝ)
    (v : Site l → ℝ) :
    DifferentiableAt ℝ (fun Z => f Z / (H * r Z ^ 2)) x ∧
      fderiv ℝ (fun Z => f Z / (H * r Z ^ 2)) x v =
        (fderiv ℝ f x v / r x ^ 2 - 2 * f x * fderiv ℝ r x v / r x ^ 3) / H := by
  have he : (fun Z => f Z / (H * r Z ^ 2)) = fun Z => f Z / r Z ^ 2 * H⁻¹ := by
    funext Z
    rw [mul_comm H, ← div_div, div_eq_mul_inv]
  have hr2 : DifferentiableAt ℝ (fun Z => r Z ^ 2) x := hr.pow 2
  have hq0 : DifferentiableAt ℝ (fun Z => f Z * (r Z ^ 2)⁻¹) x :=
    hf.mul (hr2.inv (pow_ne_zero 2 hr0))
  have hq : DifferentiableAt ℝ (fun Z => f Z / r Z ^ 2 * H⁻¹) x := by
    simp only [div_eq_mul_inv]
    exact hq0.mul_const _
  rw [he]
  refine ⟨hq, ?_⟩
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx : x = x + (0 : ℝ) • v := by simp
  have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hx
  have h2 := hr.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hx
  have h3 := hq.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hx
  have hr0' : (r ∘ fun t : ℝ => x + t • v) 0 ≠ 0 := by simpa using hr0
  have h4 := ((h1.div (h2.pow 2) (pow_ne_zero 2 hr0')).mul_const H⁻¹)
  have huniq := h3.unique h4
  rw [huniq]
  simp only [Function.comp_apply, Pi.pow_apply, zero_smul, add_zero]
  field_simp
  ring

/-! ### The weighted `L⁴` norm -/

/-- The weighted `L⁴` norm `(∑_a f_a⁴/c_a)^{1/4}` of a real field. -/
private theorem sbs_sum4_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    0 ≤ ∑ a, f a ^ 4 / c a :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le

/-- `feedback_N4 ≥ 0`. -/
private theorem sbs_N4_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    0 ≤ feedback_N4 c f :=
  Real.rpow_nonneg (sbs_sum4_nonneg hc f) _

/-- `feedback_N4⁴ = ∑_a f_a⁴/c_a`. -/
private theorem sbs_N4_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    feedback_N4 c f ^ 4 = ∑ a, f a ^ 4 / c a := by
  rw [feedback_N4, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (sbs_sum4_nonneg hc f) (by norm_num)

/-- `feedback_N4 ≤ t` from the fourth power. -/
private theorem sbs_N4_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (h : ∑ a, f a ^ 4 / c a ≤ t ^ 4) : feedback_N4 c f ≤ t := by
  rw [← sbs_N4_pow hc f] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) ht h

/-- Monotonicity of `feedback_N4` in `|f|`. -/
private theorem sbs_N4_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {f g : Site l → ℝ}
    (h : ∀ a, |f a| ≤ g a) : feedback_N4 c f ≤ feedback_N4 c g := by
  refine sbs_N4_le hc f (sbs_N4_nonneg hc g) ?_
  rw [sbs_N4_pow hc g]
  refine Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_right ?_ (hc a).le
  rw [← Even.pow_abs (by decide : Even 4) (f a)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h a) 4

/-- `feedback_N4 (r f) = r feedback_N4 f` for `r ≥ 0`. -/
private theorem sbs_N4_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) {r : ℝ}
    (hr : 0 ≤ r) : feedback_N4 c (fun a => r * f a) = r * feedback_N4 c f := by
  have h : ∑ a, (r * f a) ^ 4 / c a = r ^ 4 * ∑ a, f a ^ 4 / c a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [feedback_N4, feedback_N4, h, Real.mul_rpow (by positivity) (sbs_sum4_nonneg hc f),
    show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hr (by norm_num)]

/-- `feedback_N4` through the unweighted `ℓ⁴` sum of `f c^{−1/4}`. -/
private theorem sbs_N4_eq_Lp {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℝ) :
    feedback_N4 c f = (∑ a, |f a * (c a)⁻¹ ^ (1 / 4 : ℝ)| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  rw [feedback_N4]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hk : ((c a)⁻¹ ^ (1 / 4 : ℝ)) ^ 4 = (c a)⁻¹ := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (inv_nonneg.2 (hc a).le) (by norm_num)
  rw [Real.rpow_ofNat, abs_mul, abs_of_nonneg (Real.rpow_nonneg (inv_nonneg.2 (hc a).le) _),
    mul_pow, hk, Even.pow_abs (by decide : Even 4), div_eq_mul_inv]

/-- The triangle inequality for `feedback_N4`. -/
private theorem sbs_N4_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f g : Site l → ℝ) :
    feedback_N4 c (fun a => f a + g a) ≤ feedback_N4 c f + feedback_N4 c g := by
  rw [sbs_N4_eq_Lp hc, sbs_N4_eq_Lp hc f, sbs_N4_eq_Lp hc g]
  have := Real.Lp_add_le Finset.univ (fun a => f a * (c a)⁻¹ ^ (1 / 4 : ℝ))
    (fun a => g a * (c a)⁻¹ ^ (1 / 4 : ℝ)) (p := 4) (by norm_num)
  refine le_of_eq_of_le ?_ this
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [add_mul]

/-- The triangle inequality for a finite sum. -/
private theorem sbs_N4_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (f : ι → Site l → ℝ) :
    feedback_N4 c (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, feedback_N4 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine sbs_N4_le hc _ le_rfl ?_
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (sbs_N4_add hc _ _).trans (add_le_add le_rfl ih)

/-- `wNorm 4` is `feedback_N4` of the modulus. -/
private theorem sbs_wNorm4 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 4 c x = feedback_N4 c (fun a => ‖x a‖) := by
  rw [wNorm, feedback_N4]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat,
      div_eq_mul_inv, mul_comm]

/-- `wNorm 4 ≥ 0`. -/
private theorem sbs_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    0 ≤ wNorm 4 c x := by
  rw [sbs_wNorm4]
  exact sbs_N4_nonneg hc _

/-- `wNorm 4 x ≤ K wNorm 4 y` when `|x_a| ≤ K|y_a|`, `K ≥ 0`. -/
private theorem sbs_wNorm_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {x y : Site l → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ a, ‖x a‖ ≤ K * ‖y a‖) : wNorm 4 c x ≤ K * wNorm 4 c y := by
  rw [sbs_wNorm4, sbs_wNorm4, ← sbs_N4_smul hc _ hK]
  exact sbs_N4_mono hc fun a => by rw [abs_of_nonneg (norm_nonneg _)]; exact h a

/-- `wNorm 4 x⁴ = ∑_a |x_a|⁴/c_a`. -/
private theorem sbs_wNorm_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) :
    wNorm 4 c x ^ 4 = ∑ a, ‖x a‖ ^ 4 / c a := by
  rw [sbs_wNorm4, sbs_N4_pow hc]

/-- `wNorm 4 (t x) = t wNorm 4 x` for `t ≥ 0`. -/
private theorem sbs_wNorm_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (x : Site l → ℂ) {t : ℝ}
    (ht : 0 ≤ t) : wNorm 4 c (fun a => (t : ℂ) * x a) = t * wNorm 4 c x := by
  rw [sbs_wNorm4, sbs_wNorm4, ← sbs_N4_smul hc _ ht]
  congr 1
  funext a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

/-! ### Distances and the weight `U` -/

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
private theorem sbs_cyclicDist_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x := by
  unfold cyclicDist
  exact min_comm _ _

/-- `ρ` is symmetric. -/
private theorem sbs_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  unfold RespData.rho torusDist
  rw [sbs_cyclicDist_comm x.1, sbs_cyclicDist_comm x.2]

/-- `ρ ≥ 0`. -/
private theorem sbs_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The triangle inequality for the cyclic distance. -/
private theorem sbs_cyclicDist_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

/-- The triangle inequality for `ρ`. -/
private theorem sbs_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z :=
    max_le
      ((sbs_cyclicDist_triangle x.1 y.1 z.1).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((sbs_cyclicDist_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  unfold RespData.rho
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-- `ρ_{xB} ≥ 0`. -/
private theorem sbs_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (x : Site l) :
    0 ≤ rhoSet d B x := by
  unfold rhoSet
  split_ifs with hB
  · exact Finset.le_inf' _ _ fun b _ => sbs_rho_nonneg d x b
  · exact le_rfl

/-- `ρ_{yB} ≤ ρ_{yx} + ρ_{xB}`. -/
private theorem sbs_rhoSet_lip (d : RespData l) {B : Finset (Site l)} (hB : B.Nonempty)
    (x y : Site l) : rhoSet d B y ≤ d.rho y x + rhoSet d B x := by
  obtain ⟨b, hb, e⟩ := Finset.exists_mem_eq_inf' hB (d.rho x)
  have hx : rhoSet d B x = d.rho x b := by rw [rhoSet, dite_eq_left hB, e]
  have hy : rhoSet d B y ≤ d.rho y b := by
    rw [rhoSet, dite_eq_left hB]
    exact Finset.inf'_le _ hb
  rw [hx]
  exact hy.trans (sbs_rho_triangle d y x b)

/-- `(a + b)ⁿ ≤ 2ⁿ(aⁿ + bⁿ)` for `a, b ≥ 0`. -/
private theorem sbs_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have h1 : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : max a b ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg ha n]
    · rw [max_eq_left h]; linarith [pow_nonneg hb n]
  calc (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (add_nonneg ha hb) h1 n
    _ = 2 ^ n * max a b ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `(∑_{i ∈ s} a_i)⁴ ≤ |s|³ ∑ a_i⁴`. -/
private theorem sbs_sum_pow4 {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4 := by
  have hcs : ∀ g : ι → ℝ, (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := fun g => by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := g) (f := fun _ => (1 : ℝ))
      (g := fun i => g i ^ 2) (fun i _ => zero_le_one) (fun i _ => sq_nonneg _)
      fun i _ => le_of_eq (by ring)
    simpa using this
  have h1 := hcs a
  have h2 := hcs fun i => a i ^ 2
  calc (∑ i ∈ s, a i) ^ 4 = ((∑ i ∈ s, a i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, a i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, (a i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, a i ^ 4 := by
        simp only [← pow_mul]
        ring

/-- `U = 1 + w(αρ_{·B})`. -/
private theorem sbs_Uw_eq (sc : Schedule) (d : RespData l) (s f : ℝ) (B : Finset (Site l))
    (x : Site l) :
    Uw sc d s f B x = 1 + feedback_w sc s (Real.exp ((s - f) / 4) * rhoSet d B x) := by
  simp only [Uw, feedback_w, mul_assoc]
  ring

/-- The facts on a valid schedule used below. -/
private theorem sbs_sched {sc : Schedule} {δ Amin : ℝ} (hv : sc.Valid δ Amin) :
    (∀ m ∈ sc.orders, m = sc.k ∨ m = 4 * sc.k) ∧ sc.orders.card ≤ 2 ∧
      (∀ m ∈ sc.orders, ∀ s, 0 < sc.dw m s) ∧ 600 ≤ sc.k ∧ (∀ s, 1 ≤ sc.A s) ∧
      0 < sc.lamOp ∧ sc.lamOp ≤ 1 := by
  obtain ⟨hk, hord, hδ, hdk, hdm, -, -, -, -, hA1, hAmin, hl0, hl1⟩ := hv
  have hmem : ∀ m ∈ sc.orders, m = sc.k ∨ m = 4 * sc.k := fun m hm => by
    rcases hord with h | h <;> rw [h] at hm <;> simp at hm <;> omega
  refine ⟨hmem, ?_, fun m hm s => ?_, hk, fun s => hA1.trans (hAmin s), hl0, hl1⟩
  · rcases hord with h | h <;> rw [h]
    · simp
    · exact (Finset.card_insert_le _ _).trans (by simp)
  · by_cases hmk : m = sc.k
    · subst hmk
      rw [hdk s]
      exact hδ
    · exact (hdm m hm hmk s).1

section WeightW

variable (sc : Schedule) (s : ℝ) {K : ℕ}

/-- `w(t) ≥ 0` for `t ≥ 0`. -/
private theorem sbs_w_nonneg (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ feedback_w sc s t :=
  add_nonneg (pow_nonneg ht _)
    (Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (hd m hm) ht) _)

/-- `w` is monotone on `[0, ∞)`. -/
private theorem sbs_w_mono (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') : feedback_w sc s t ≤ feedback_w sc s t' :=
  add_le_add (pow_le_pow_left₀ ht htt _) (Finset.sum_le_sum fun m hm =>
    pow_le_pow_left₀ (mul_nonneg (hd m hm) ht) (mul_le_mul_of_nonneg_left htt (hd m hm)) _)

/-- `w(αt) ≤ α³⁰ w(t)` for `0 ≤ α ≤ 1`. -/
private theorem sbs_w_scale (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s)
    (h30 : ∀ m ∈ sc.orders, 30 ≤ m) {α t : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    feedback_w sc s (α * t) ≤ α ^ 30 * feedback_w sc s t := by
  unfold feedback_w
  rw [mul_add, Finset.mul_sum, mul_pow]
  refine add_le_add le_rfl (Finset.sum_le_sum fun m hm => ?_)
  rw [mul_left_comm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα hα1 (h30 m hm))
    (pow_nonneg (mul_nonneg (hd m hm) ht) _)

/-- `w(t + t') ≤ 2^K (w(t) + w(t'))` when every order is at most `K`. -/
private theorem sbs_w_add (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s)
    (hK : ∀ m ∈ sc.orders, m ≤ K) (h30 : 30 ≤ K) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    feedback_w sc s (t + t') ≤ 2 ^ K * (feedback_w sc s t + feedback_w sc s t') := by
  have h2 : ∀ n, n ≤ K → (2 : ℝ) ^ n ≤ 2 ^ K := fun n hn => pow_le_pow_right₀ (by norm_num) hn
  have e : feedback_w sc s t + feedback_w sc s t' = (t ^ 30 + t' ^ 30) +
      ∑ m ∈ sc.orders, ((sc.dw m s * t) ^ m + (sc.dw m s * t') ^ m) := by
    unfold feedback_w
    rw [Finset.sum_add_distrib]
    ring
  rw [e, mul_add, Finset.mul_sum]
  unfold feedback_w
  refine add_le_add ((sbs_add_pow ht ht' 30).trans
    (mul_le_mul_of_nonneg_right (h2 30 h30) (by positivity))) (Finset.sum_le_sum fun m hm => ?_)
  rw [mul_add]
  have hdm := hd m hm
  exact (sbs_add_pow (mul_nonneg hdm ht) (mul_nonneg hdm ht') m).trans
    (mul_le_mul_of_nonneg_right (h2 m (hK m hm))
      (add_nonneg (pow_nonneg (mul_nonneg hdm ht) _) (pow_nonneg (mul_nonneg hdm ht') _)))

/-- `w(t)⁴ ≤ 128(t¹²⁰ + ∑_{m ∈ 𝓜}(d_m t)^{4m})` with at most two orders. -/
private theorem sbs_w_pow4 (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) (hcard : sc.orders.card ≤ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    feedback_w sc s t ^ 4 ≤ 128 * (t ^ 120 + ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m)) := by
  have hS0 : 0 ≤ ∑ m ∈ sc.orders, (sc.dw m s * t) ^ m :=
    Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (hd m hm) ht) _
  have h1 := sbs_add_pow (pow_nonneg ht 30) hS0 4
  have h2 := sbs_sum_pow4 sc.orders fun m => (sc.dw m s * t) ^ m
  have hc : (sc.orders.card : ℝ) ^ 3 ≤ 8 := by
    have : (sc.orders.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) this 3]
  have h3 : ∑ m ∈ sc.orders, ((sc.dw m s * t) ^ m) ^ 4 =
      ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m) :=
    Finset.sum_congr rfl fun m _ => by rw [← pow_mul, mul_comm m 4]
  have hS4 : 0 ≤ ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m) :=
    Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (hd m hm) ht) _
  rw [h3] at h2
  unfold feedback_w
  have e : (t ^ 30) ^ 4 = t ^ 120 := by rw [← pow_mul]
  rw [e] at h1
  have h4 : (∑ m ∈ sc.orders, (sc.dw m s * t) ^ m) ^ 4 ≤
      8 * ∑ m ∈ sc.orders, (sc.dw m s * t) ^ (4 * m) :=
    h2.trans (mul_le_mul_of_nonneg_right hc hS4)
  norm_num at h1
  have h5 : 0 ≤ t ^ 120 := pow_nonneg ht _
  linarith

end WeightW

/-- `U_y ≤ 2^K (U_x + w(αρ_{yx}))`, `α = e^{(s−f)/4}`. -/
private theorem sbs_U_two (sc : Schedule) (d : RespData l) (s f : ℝ) {B : Finset (Site l)}
    (hB : B.Nonempty) {K : ℕ} (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s)
    (hK : ∀ m ∈ sc.orders, m ≤ K) (h30 : 30 ≤ K) (x y : Site l) :
    Uw sc d s f B y ≤
      2 ^ K * (Uw sc d s f B x + feedback_w sc s (Real.exp ((s - f) / 4) * d.rho y x)) := by
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hW : α * rhoSet d B y ≤ α * d.rho y x + α * rhoSet d B x := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sbs_rhoSet_lip d hB x y) hα0.le
  have h0 : 0 ≤ α * rhoSet d B y := mul_nonneg hα0.le (sbs_rhoSet_nonneg d B y)
  have h1 : 0 ≤ α * d.rho y x := mul_nonneg hα0.le (sbs_rho_nonneg d y x)
  have h2 : 0 ≤ α * rhoSet d B x := mul_nonneg hα0.le (sbs_rhoSet_nonneg d B x)
  have hm := sbs_w_mono sc s hd h0 hW
  have ha := sbs_w_add sc s hd hK h30 h1 h2
  have hw1 := sbs_w_nonneg sc s hd h1
  have hw2 := sbs_w_nonneg sc s hd h2
  have hK1 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  rw [sbs_Uw_eq, sbs_Uw_eq]
  nlinarith

/-- `U ≥ 1`. -/
private theorem sbs_U_one (sc : Schedule) (d : RespData l) (s f : ℝ) (B : Finset (Site l))
    (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) (x : Site l) : 1 ≤ Uw sc d s f B x := by
  rw [sbs_Uw_eq]
  linarith [sbs_w_nonneg sc s hd (mul_nonneg (Real.exp_pos ((s - f) / 4)).le
    (sbs_rhoSet_nonneg d B x))]

/-- The moment `∑_a c_a D_ab² w(αρ_ab)⁴ ≤ 128 α^{120}(K₆₀ + 8)` from (7.1) and `J₆₀ ≤ K₆₀`. -/
private theorem sbs_Momega (sc : Schedule) {δ Amin : ℝ} (hv : sc.Valid δ Amin)
    (d : RespData l) (s : ℝ) (hc : ∀ a, 0 < d.mass a)
    (hDs : ∀ a b, d.D a b = d.D b a) {K60 : ℝ} (hJ60 : d.J 60 ≤ K60)
    (hMB1 : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (b : Site l) :
    ∑ a, d.mass a * d.D a b ^ 2 * feedback_w sc s (α * d.rho a b) ^ 4 ≤
      128 * α ^ 120 * (K60 + 8) := by
  obtain ⟨hord, hcard, hdw, hk600, -⟩ := sbs_sched hv
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm => (hdw m hm s).le
  have h30 : ∀ m ∈ sc.orders, 30 ≤ m := fun m hm => by rcases hord m hm with h | h <;> omega
  have hJcol : ∀ n : ℕ, ∑ a, d.mass a * d.rho a b ^ (2 * n) * d.D a b ^ 2 ≤ d.J n := fun n => by
    refine le_ciSup_of_le (Finite.bddAbove_range _) b (le_of_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [sbs_rho_comm d a b, hDs a b]
  have hpt : ∀ a, feedback_w sc s (α * d.rho a b) ^ 4 ≤ α ^ 120 *
      (128 * (d.rho a b ^ 120 + ∑ m ∈ sc.orders, (sc.dw m s * d.rho a b) ^ (4 * m))) := fun a => by
    have hρ := sbs_rho_nonneg d a b
    have h1 := sbs_w_scale sc s hd h30 hα0 hα1 hρ
    have h2 := pow_le_pow_left₀ (sbs_w_nonneg sc s hd (mul_nonneg hα0 hρ)) h1 4
    have h3 := sbs_w_pow4 sc s hd hcard hρ
    calc _ ≤ (α ^ 30 * feedback_w sc s (d.rho a b)) ^ 4 := h2
      _ = α ^ 120 * feedback_w sc s (d.rho a b) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hJm : ∀ m ∈ sc.orders,
      ∑ a, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m) ≤ 4 := fun m hm => by
    have h := hJcol (2 * m)
    have e : ∑ a, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m) =
        sc.dw m s ^ (4 * m) * ∑ a, d.mass a * d.rho a b ^ (2 * (2 * m)) * d.D a b ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show 2 * (2 * m) = 4 * m by ring, mul_pow]
      ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (hd m hm) _)).trans (hMB1 m hm)
  have h60 : ∑ a, d.mass a * d.D a b ^ 2 * d.rho a b ^ 120 ≤ K60 := by
    refine le_trans (le_of_eq ?_) ((hJcol 60).trans hJ60)
    exact Finset.sum_congr rfl fun a _ => by ring
  have hw0 : ∀ a, 0 ≤ d.mass a * d.D a b ^ 2 := fun a => mul_nonneg (hc a).le (sq_nonneg _)
  calc ∑ a, d.mass a * d.D a b ^ 2 * feedback_w sc s (α * d.rho a b) ^ 4
      ≤ ∑ a, d.mass a * d.D a b ^ 2 * (α ^ 120 *
          (128 * (d.rho a b ^ 120 + ∑ m ∈ sc.orders, (sc.dw m s * d.rho a b) ^ (4 * m)))) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hw0 a)
    _ = ∑ a, (128 * α ^ 120 * (d.mass a * d.D a b ^ 2 * d.rho a b ^ 120) + 128 * α ^ 120 *
          ∑ m ∈ sc.orders, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m)) :=
        Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]; ring
    _ = 128 * α ^ 120 * ((∑ a, d.mass a * d.D a b ^ 2 * d.rho a b ^ 120) +
          ∑ m ∈ sc.orders, ∑ a, d.mass a * d.D a b ^ 2 * (sc.dw m s * d.rho a b) ^ (4 * m)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_comm (s := Finset.univ), mul_add]
    _ ≤ 128 * α ^ 120 * (K60 + 2 * 4) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h60 ?_) (by positivity)
        refine (Finset.sum_le_card_nsmul _ _ 4 hJm).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = 128 * α ^ 120 * (K60 + 8) := by norm_num

/-! ### The state and the outputs -/

/-- At a state of the root domain: `𝔪, β > 0`, `y > 0`, `c > 0`, `D` symmetric and nonnegative with
`∑_b c_b D_ab = 1`, and `CC* = C*C`. -/
private theorem sbs_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).m ∧ 0 < (stateData' H0 E γ p).β ∧
      (∀ a, 0 < (stateData' H0 E γ p).y a) ∧
      (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧
      (∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).mass b * (stateData' H0 E γ p).D a b = 1) ∧
      (stateData' H0 E γ p).C * (stateData' H0 E γ p).Cᴴ =
        (stateData' H0 E γ p).Cᴴ * (stateData' H0 E γ p).C := by
  obtain ⟨hroot, q, hq0, hq1, hgap⟩ := sb_root hH hγ hp
  have hm : 0 < (stateData' H0 E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData' H0 E γ p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hsym, -, hcm, -, -, hsum, hms, -⟩ :=
    resp_markov (sb_herm hH p.1) (sb_real hH p.1) (stateData' H0 E γ p)
      hm hβ hroot rfl ⟨hq0, hq1⟩ hgap
  set d := stateData' H0 E γ p
  have hc : ∀ a, 0 < d.mass a := fun a => (hms a).1
  refine ⟨hm, hβ, hroot.2.2, hc, fun a b => ?_, fun a b => ?_, hsum, hcm⟩
  · have e : d.C b a = d.C a b := by
      have := congrFun (congrFun hsym a) b
      simpa [Matrix.transpose_apply] using this
    simp only [RespData.D, e]
    ring
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hc a)) (hc b)).le

/-- `z = Cw` and `ẑ = C*w` with `w_b = ξ_b (h y_b)^{−1/2}`, for `𝔪, β, y > 0`. -/
private theorem sbs_zw (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) :
    probeZ d ξ = d.C *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) ∧
      probeZhat d ξ = d.Cᴴ *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : Real.sqrt d.h * Real.sqrt d.h = d.h := Real.mul_self_sqrt hh.le
  have hmh : d.m * d.h = d.β := by
    simp only [RespData.h]
    field_simp
  have key : ∀ a b, d.m * Real.sqrt (d.h * d.y a) =
      d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) * (Real.sqrt (d.h * d.y b))⁻¹ := fun a b => by
    have hb : 0 < Real.sqrt (d.y b) := Real.sqrt_pos.mpr (hy b)
    have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.mpr hh
    rw [Real.sqrt_mul hh.le, Real.sqrt_mul hh.le, ← hmh]
    set sh := Real.sqrt d.h
    have hh' : d.h = sh * sh := hsh.symm
    rw [hh']
    field_simp
  have hsy : ∀ a, star ((Real.sqrt (d.y a) : ℝ) : ℂ) = ((Real.sqrt (d.y a) : ℝ) : ℂ) :=
    fun a => Complex.conj_ofReal _
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · simp only [probeZ, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := congrArg (fun t : ℝ => (t : ℂ)) (key x b)
    simp only [RespData.C, of_apply]
    push_cast at e ⊢
    linear_combination (d.G x b * ξ b) * e
  · simp only [probeZhat, mulVec, dotProduct, Finset.mul_sum, conjTranspose_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e := congrArg (fun t : ℝ => (t : ℂ)) (key x b)
    simp only [RespData.C, of_apply, star_mul', hsy, Complex.star_def, Complex.conj_ofReal]
    push_cast at e ⊢
    linear_combination ((starRingEnd ℂ) (d.G b x) * ξ b) * e

/-- `‖ẑ‖₂ = ‖z‖₂` when `CC* = C*C`. -/
private theorem sbs_ward (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hcm : d.C * d.Cᴴ = d.Cᴴ * d.C) (ξ : Site l → ℂ) :
    ∑ a, ‖probeZhat d ξ a‖ ^ 2 = ∑ a, ‖probeZ d ξ a‖ ^ 2 := by
  obtain ⟨hz, hzh⟩ := sbs_zw d hm hβ hy ξ
  have hdot : ∀ v : Site l → ℂ, star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := fun v => by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [← hdot, ← hdot, hz, hzh, star_mulVec, star_mulVec, ← dotProduct_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, conjTranspose_conjTranspose, hcm]

/-- `‖w‖²` is `C²` where `w` is. -/
private theorem sbs_normSq {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ‖f p'‖ ^ 2) p := by
  have h : (fun p' => ‖f p'‖ ^ 2) = fun p' => (f p').re ^ 2 + (f p').im ^ 2 :=
    funext fun p' => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p hf).pow 2)

/-- `q_x = |z_x|⁴/c_x` is `C²` at a state of the root domain. -/
private theorem sbs_qsmooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => ‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x) p := by
  have hsd := stateData_contDiff' hH hγ hp ξ x x
  have h := ((sbs_normSq hsd.2.2.2.2.1).pow 2).div hsd.2.2.1
    ((sbs_state hH hγ hp).2.2.2.1 x).ne'
  simp only [← pow_mul] at h
  exact h

/-- `F_v` is `C²` at a state of the root domain for a fixed multiplier `v`. -/
private theorem sbs_Fsmooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (v : Site l → ℝ) :
    ContDiffAt ℝ 2 (fun p' => probeF (stateData' H0 E γ p') v
      (probeZ (stateData' H0 E γ p') ξ)) p := by
  have h : ∀ x, ContDiffAt ℝ 2 (fun p' => v x ^ 4 * (‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x)) p := fun x => contDiffAt_const.mul (sbs_qsmooth hH hγ hp ξ x)
  have e : (fun p' => probeF (stateData' H0 E γ p') v (probeZ (stateData' H0 E γ p') ξ)) =
      fun p' => ∑ x, v x ^ 4 * (‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
        (stateData' H0 E γ p').mass x) := by
    funext p'
    simp only [probeF, mul_div_assoc]
  rw [e]
  exact ContDiffAt.sum fun x _ => h x

/-- `R = ‖z‖₂²` is `C²` at a state of the root domain. -/
private theorem sbs_Rsmooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => sqSum (probeZ (stateData' H0 E γ p') ξ)) p :=
  ContDiffAt.sum fun x _ => sbs_normSq (stateData_contDiff' hH hγ hp ξ x x).2.2.2.2.1

/-- The noise coefficient of `N/(HR²)` for a real `C²` numerator `N`:
`n_j(N/(HR²)) = (n_jN/R² − 2N n_jR/R³)/H`, all real. -/
private theorem sbs_noiseY {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (H : ℝ) {N : (Site l → ℝ) × ℝ → ℝ}
    (hN : ContDiffAt ℝ 2 N p) (hR : 0 < sqSum (probeZ (stateData' H0 E γ p) ξ)) (j : Site l) :
    noiseCoef γ (fun p' => ((N p' / (H * sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2) : ℝ) : ℂ))
        p j =
      ((((noiseCoef γ (fun p' => ((N p' : ℝ) : ℂ)) p j).re /
          sqSum (probeZ (stateData' H0 E γ p) ξ) ^ 2 -
        2 * N p * (noiseCoef γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ))
          p j).re / sqSum (probeZ (stateData' H0 E γ p) ξ) ^ 3) / H : ℝ) : ℂ) := by
  have hNs := sbs_sliceZr hN
  have hRs := sbs_sliceZr (sbs_Rsmooth hH hγ hp ξ)
  obtain ⟨hq, hfq⟩ := sbs_fderiv_quot hNs hRs hR.ne' H (Pi.single j 1)
  rw [sbs_noise_real γ hq, sbs_noise_real γ hNs, sbs_noise_real γ hRs, hfq,
    Complex.ofReal_re, Complex.ofReal_re]
  congr 1
  ring

/-! ### Scaling of the input -/

/-- `z(tξ) = t z(ξ)`. -/
private theorem sbs_probeZ_smul (d : RespData l) (t : ℝ) (ξ : Site l → ℂ) :
    probeZ d (fun x => (t : ℂ) * ξ x) = fun x => (t : ℂ) * probeZ d ξ x := by
  have e : (fun x => (t : ℂ) * ξ x) = (t : ℂ) • ξ := rfl
  funext x
  rw [probeZ, probeZ, e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `ẑ(tξ) = t ẑ(ξ)`. -/
private theorem sbs_probeZhat_smul (d : RespData l) (t : ℝ) (ξ : Site l → ℂ) :
    probeZhat d (fun x => (t : ℂ) * ξ x) = fun x => (t : ℂ) * probeZhat d ξ x := by
  have e : (fun x => (t : ℂ) * ξ x) = (t : ℂ) • ξ := rfl
  funext x
  rw [probeZhat, probeZhat, e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `‖tz‖₂² = t²‖z‖₂²`. -/
private theorem sbs_sqSum_smul (t : ℝ) (z : Site l → ℂ) :
    sqSum (fun x => (t : ℂ) * z x) = t ^ 2 * sqSum z := by
  rw [sqSum, sqSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `F_v(tz) = t⁴F_v(z)`. -/
private theorem sbs_probeF_smul (d : RespData l) (v : Site l → ℝ) (t : ℝ) (z : Site l → ℂ) :
    probeF d v (fun x => (t : ℂ) * z x) = t ^ 4 * probeF d v z := by
  rw [probeF, probeF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4)]
  ring

/-- `F_v/R²` is invariant under `z ↦ tz`, `t ≠ 0`. -/
private theorem sbs_ratio_smul (d : RespData l) (v : Site l → ℝ) {t : ℝ} (ht : t ≠ 0)
    (H : ℝ) (z : Site l → ℂ) :
    probeF d v (fun x => (t : ℂ) * z x) / (H * sqSum (fun x => (t : ℂ) * z x) ^ 2) =
      probeF d v z / (H * sqSum z ^ 2) := by
  rw [sbs_probeF_smul, sbs_sqSum_smul,
    show H * (t ^ 2 * sqSum z) ^ 2 = t ^ 4 * (H * sqSum z ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 ht)]

/-- `(F_{w₁} + F_{w₂})/(HR²)` is invariant under `ξ ↦ tξ`, `t ≠ 0`. -/
private theorem sbs_ratio2_smul (d : RespData l) (w1 w2 : Site l → ℝ) {t : ℝ} (ht : t ≠ 0)
    (H : ℝ) (ξ : Site l → ℂ) :
    (probeF d w1 (probeZ d (fun x => (t : ℂ) * ξ x)) +
        probeF d w2 (probeZ d (fun x => (t : ℂ) * ξ x))) /
      (H * sqSum (probeZ d (fun x => (t : ℂ) * ξ x)) ^ 2) =
    (probeF d w1 (probeZ d ξ) + probeF d w2 (probeZ d ξ)) / (H * sqSum (probeZ d ξ) ^ 2) := by
  rw [sbs_probeZ_smul, sbs_probeF_smul, sbs_probeF_smul, sbs_sqSum_smul, ← mul_add,
    show H * (t ^ 2 * sqSum (probeZ d ξ)) ^ 2 = t ^ 4 * (H * sqSum (probeZ d ξ) ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 ht)]

/-! ### Directions -/

/-- If `∑_j θ_j y_j ≤ X` for every unit real `θ`, then `∑_j y_j² ≤ X²`. -/
private theorem sbs_sup (y : Site l → ℝ) {X : ℝ}
    (h : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ∑ j, θ j * y j ≤ X) : ∑ j, y j ^ 2 ≤ X ^ 2 := by
  set S := ∑ j, y j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
    have hθ : ∑ j, (y j / Real.sqrt S) ^ 2 = 1 := by
      simp only [div_pow, Real.sq_sqrt hS0]
      rw [← Finset.sum_div, ← hS, div_self hpos.ne']
    have h1 := h _ hθ
    have e : ∑ j, y j / Real.sqrt S * y j = Real.sqrt S := by
      have : ∑ j, y j / Real.sqrt S * y j = S / Real.sqrt S := by
        rw [hS, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, div_eq_iff hs.ne', Real.mul_self_sqrt hS0]
    rw [e] at h1
    have := pow_le_pow_left₀ hs.le h1 2
    rwa [Real.sq_sqrt hS0] at this

/-- `|∑_j θ_j b_j| ≤ (∑_j b_j²)^{1/2}` for a unit real `θ`. -/
private theorem sbs_cs (θ b : Site l → ℝ) (hθ : ∑ j, θ j ^ 2 = 1) :
    |∑ j, θ j * b j| ≤ Real.sqrt (∑ j, b j ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ θ b
  rw [hθ, one_mul] at h
  exact Real.abs_le_sqrt h

/-- If `|∑_j θ_j a_j| ≤ X` for every unit real `θ`, then `|∑_j a_jb_j| ≤ X (∑_j b_j²)^{1/2}`. -/
private theorem sbs_pair (a b : Site l → ℝ) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → |∑ j, θ j * a j| ≤ X) :
    |∑ j, a j * b j| ≤ X * Real.sqrt (∑ j, b j ^ 2) := by
  set S := ∑ j, b j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · have hb : ∀ j, b j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (b j)).mp h0.symm j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    simp only [hb, mul_zero, Finset.sum_const_zero, abs_zero]
    exact mul_nonneg hX (Real.sqrt_nonneg _)
  · have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
    have hθ : ∑ j, (b j / Real.sqrt S) ^ 2 = 1 := by
      simp only [div_pow, Real.sq_sqrt hS0]
      rw [← Finset.sum_div, ← hS, div_self hpos.ne']
    have h1 := h _ hθ
    have e : ∑ j, a j * b j = Real.sqrt S * ∑ j, b j / Real.sqrt S * a j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e, abs_mul, abs_of_pos hs, mul_comm X]
    exact mul_le_mul_of_nonneg_left h1 hs.le

/-! ### The bare pairing -/

/-- `2ab ≤ a²t/s + b²s/t` for `s, t > 0`. -/
private theorem sbs_amgm {a b s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    2 * (a * b) ≤ a ^ 2 * t / s + b ^ 2 * s / t := by
  rw [div_add_div _ _ hs.ne' ht.ne', le_div_iff₀ (mul_pos hs ht)]
  nlinarith [sq_nonneg (a * t - b * s)]

/-- The bare pairing `⟨v²u, v²Pu⟩_c ≤ C_v⁴2^{8k+1}(2C_H⁴ + 64(K₆₀ + 8))` at `‖z‖₂ = 1` for
`0 ≤ v ≤ C_vU` and `‖Uz‖₄ ≤ C_H`, splitting the weight at the intermediate site with `J₆₀`
and `d_m^{4m}J_{2m} ≤ 4` (§7.1.5). -/
private theorem sbs_Pm (sc : Schedule) {δ Amin : ℝ} (hv : sc.Valid δ Amin) (d : RespData l)
    {s f : ℝ} (hsf : s ≤ f) (hc : ∀ a, 0 < d.mass a) (hDs : ∀ a b, d.D a b = d.D b a)
    (hD0 : ∀ a b, 0 ≤ d.D a b) (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1) {K60 : ℝ}
    (hK60 : 0 ≤ K60) (hJ60 : d.J 60 ≤ K60)
    (hMB1 : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4) {B : Finset (Site l)}
    (hB : B.Nonempty) {v : Site l → ℝ} {Cv : ℝ} (hv0 : ∀ x, 0 ≤ v x)
    (hvU : ∀ x, v x ≤ Cv * Uw sc d s f B x) (z : Site l → ℂ) (hz1 : ∑ x, ‖z x‖ ^ 2 = 1)
    {CH : ℝ} (hzU : wNorm 4 d.mass (fun x => (Uw sc d s f B x : ℂ) * z x) ≤ CH) :
    ∑ x, d.mass x * v x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
        ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) ≤
      Cv ^ 4 * 2 ^ (8 * sc.k + 1) * (2 * CH ^ 4 + 64 * (K60 + 8)) := by
  obtain ⟨hord, -, hdw, hk600, -⟩ := sbs_sched hv
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm => (hdw m hm s).le
  have hK : ∀ m ∈ sc.orders, m ≤ 4 * sc.k := fun m hm => by rcases hord m hm with h | h <;> omega
  set α := Real.exp ((s - f) / 4) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set U := Uw sc d s f B with hUdef
  have hU1 : ∀ x, 1 ≤ U x := sbs_U_one sc d s f B hd
  have hU0 : ∀ x, 0 ≤ U x := fun x => zero_le_one.trans (hU1 x)
  set w : Site l → Site l → ℝ := fun x y => feedback_w sc s (α * d.rho x y) with hw
  have hw0 : ∀ x y, 0 ≤ w x y := fun x y =>
    sbs_w_nonneg sc s hd (mul_nonneg hα0.le (sbs_rho_nonneg d x y))
  have hCv : 0 ≤ Cv := by
    by_contra hneg
    have hneg := lt_of_not_ge hneg
    have h1 := hvU (0, 0)
    have h2 := hv0 (0, 0)
    nlinarith [hU1 (0, 0)]
  set K := 4 * sc.k with hKdef
  -- `U_x² ≤ 2^{2K+1}(U_y² + w_{xy}²)`
  have hsplit : ∀ x y, U x ^ 2 ≤ 2 ^ (2 * K + 1) * (U y ^ 2 + w x y ^ 2) := fun x y => by
    have h := sbs_U_two sc d s f hB hd hK (by omega) y x
    have h2 : U x ^ 2 ≤ (2 ^ K) ^ 2 * (U y + w x y) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hU0 x) h 2
    have h3 : (U y + w x y) ^ 2 ≤ 2 * (U y ^ 2 + w x y ^ 2) := by
      nlinarith [sq_nonneg (U y - w x y)]
    have e : (2 : ℝ) ^ (2 * K + 1) = (2 ^ K) ^ 2 * 2 := by ring
    rw [e]
    calc U x ^ 2 ≤ (2 ^ K) ^ 2 * (U y + w x y) ^ 2 := h2
      _ ≤ (2 ^ K) ^ 2 * (2 * (U y ^ 2 + w x y ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  -- the fourth moment of `Uz`
  set W4 := ∑ x, (U x ^ 2 * ‖z x‖ ^ 2) ^ 2 / d.mass x with hW4
  have hW4le : W4 ≤ CH ^ 4 := by
    have e : W4 = wNorm 4 d.mass (fun x => (U x : ℂ) * z x) ^ 4 := by
      rw [sbs_wNorm_pow hc, hW4]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hU0 x)]
      ring
    rw [e]
    exact pow_le_pow_left₀ (sbs_wNorm_nonneg hc _) hzU 4
  have hW40 : 0 ≤ W4 := Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hc x).le
  set n : Site l → ℝ := fun y => ‖z y‖ ^ 2 with hn
  have hn0 : ∀ y, 0 ≤ n y := fun y => sq_nonneg _
  set a : Site l → ℝ := fun x => U x ^ 2 * n x with ha
  have ha0 : ∀ x, 0 ≤ a x := fun x => mul_nonneg (sq_nonneg _) (hn0 x)
  -- rewrite the pairing
  have hP : ∀ x, d.mass x * v x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
      ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) = ∑ y, v x ^ 4 * n x * d.D x y * n y := fun x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := (hc x).ne'
    have := (hc y).ne'
    simp only [RespData.P, hn]
    field_simp
  simp only [hP]
  -- pointwise split
  have hpt : ∀ x y, v x ^ 4 * n x * d.D x y * n y ≤ Cv ^ 4 * 2 ^ (2 * K + 1) *
      (a x * a y * d.D x y + a x * (d.D x y * w x y ^ 2) * n y) := fun x y => by
    have hv4 : v x ^ 4 ≤ Cv ^ 4 * U x ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hv0 x) (hvU x) 4
    have h1 : v x ^ 4 ≤ Cv ^ 4 * 2 ^ (2 * K + 1) * (U x ^ 2 * (U y ^ 2 + w x y ^ 2)) := by
      refine hv4.trans ?_
      rw [show Cv ^ 4 * U x ^ 4 = Cv ^ 4 * (U x ^ 2 * U x ^ 2) by ring]
      have := mul_le_mul_of_nonneg_left (hsplit x y) (sq_nonneg (U x))
      have hC4 : 0 ≤ Cv ^ 4 := by positivity
      calc Cv ^ 4 * (U x ^ 2 * U x ^ 2) ≤ Cv ^ 4 * (U x ^ 2 * (2 ^ (2 * K + 1) *
            (U y ^ 2 + w x y ^ 2))) := mul_le_mul_of_nonneg_left this hC4
        _ = _ := by ring
    have hk : 0 ≤ n x * d.D x y * n y := mul_nonneg (mul_nonneg (hn0 x) (hD0 x y)) (hn0 y)
    calc v x ^ 4 * n x * d.D x y * n y = v x ^ 4 * (n x * d.D x y * n y) := by ring
      _ ≤ Cv ^ 4 * 2 ^ (2 * K + 1) * (U x ^ 2 * (U y ^ 2 + w x y ^ 2)) *
          (n x * d.D x y * n y) := mul_le_mul_of_nonneg_right h1 hk
      _ = _ := by simp only [ha]; ring
  -- the first sum
  have hA : ∑ x, ∑ y, a x * a y * d.D x y ≤ W4 := by
    have hpt2 : ∀ x y, a x * a y * d.D x y ≤
        (d.D x y * (a x ^ 2 * d.mass y / d.mass x) + d.D x y * (a y ^ 2 * d.mass x / d.mass y))
          / 2 := fun x y => by
      have h := sbs_amgm (a := a x) (b := a y) (hc x) (hc y)
      have := mul_le_mul_of_nonneg_left h (hD0 x y)
      nlinarith
    have e1 : ∑ x, ∑ y, d.D x y * (a x ^ 2 * d.mass y / d.mass x) = W4 := by
      rw [hW4]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e : ∑ y, d.D x y * (a x ^ 2 * d.mass y / d.mass x) =
          a x ^ 2 / d.mass x * ∑ y, d.mass y * d.D x y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e, hsum x, mul_one]
    have e2 : ∑ x, ∑ y, d.D x y * (a y ^ 2 * d.mass x / d.mass y) = W4 := by
      rw [Finset.sum_comm, hW4]
      refine Finset.sum_congr rfl fun y _ => ?_
      have e : ∑ x, d.D x y * (a y ^ 2 * d.mass x / d.mass y) =
          a y ^ 2 / d.mass y * ∑ x, d.mass x * d.D y x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [hDs x y]; ring
      rw [e, hsum y, mul_one]
    calc ∑ x, ∑ y, a x * a y * d.D x y ≤ ∑ x, ∑ y, (d.D x y * (a x ^ 2 * d.mass y / d.mass x) +
          d.D x y * (a y ^ 2 * d.mass x / d.mass y)) / 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt2 x y
      _ = ((∑ x, ∑ y, d.D x y * (a x ^ 2 * d.mass y / d.mass x)) +
          ∑ x, ∑ y, d.D x y * (a y ^ 2 * d.mass x / d.mass y)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ = W4 := by rw [e1, e2]; ring
  -- the second sum
  have hMω : ∀ y, ∑ x, d.mass x * d.D x y ^ 2 * w x y ^ 4 ≤ 128 * (K60 + 8) := fun y => by
    have h := sbs_Momega sc hv d s hc hDs hJ60 hMB1 hα0.le hα1 y
    have hα120 : α ^ 120 ≤ 1 := pow_le_one₀ hα0.le hα1
    refine h.trans ?_
    have : 0 ≤ K60 + 8 := by linarith
    nlinarith [pow_nonneg hα0.le 120]
  have hBq : ∑ x, ∑ y, a x * (d.D x y * w x y ^ 2) * n y ≤ W4 / 2 + 64 * (K60 + 8) := by
    have hpt2 : ∀ x y, a x * (d.D x y * w x y ^ 2) * n y ≤
        (n y * (a x ^ 2 / d.mass x) + n y * (d.mass x * d.D x y ^ 2 * w x y ^ 4)) / 2 :=
      fun x y => by
        have h := sbs_amgm (a := a x) (b := d.D x y * w x y ^ 2) (hc x) one_pos
        have := mul_le_mul_of_nonneg_right h (hn0 y)
        have key : (n y * (a x ^ 2 / d.mass x) + n y * (d.mass x * d.D x y ^ 2 * w x y ^ 4)) / 2
            = ((a x ^ 2 * 1 / d.mass x + (d.D x y * w x y ^ 2) ^ 2 * d.mass x / 1) * n y) / 2 := by
          ring
        rw [key]
        linarith
    have e1 : ∑ x, ∑ y, n y * (a x ^ 2 / d.mass x) = W4 := by
      rw [hW4]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, hz1, one_mul]
    have e2 : ∑ x, ∑ y, n y * (d.mass x * d.D x y ^ 2 * w x y ^ 4) ≤ 128 * (K60 + 8) := by
      rw [Finset.sum_comm]
      calc ∑ y, ∑ x, n y * (d.mass x * d.D x y ^ 2 * w x y ^ 4)
          = ∑ y, n y * ∑ x, d.mass x * d.D x y ^ 2 * w x y ^ 4 :=
            Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
        _ ≤ ∑ y, n y * (128 * (K60 + 8)) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hMω y) (hn0 y)
        _ = 128 * (K60 + 8) := by rw [← Finset.sum_mul, hz1, one_mul]
    calc ∑ x, ∑ y, a x * (d.D x y * w x y ^ 2) * n y ≤ ∑ x, ∑ y,
          (n y * (a x ^ 2 / d.mass x) + n y * (d.mass x * d.D x y ^ 2 * w x y ^ 4)) / 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt2 x y
      _ = ((∑ x, ∑ y, n y * (a x ^ 2 / d.mass x)) +
          ∑ x, ∑ y, n y * (d.mass x * d.D x y ^ 2 * w x y ^ 4)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ (W4 + 128 * (K60 + 8)) / 2 := by rw [e1]; linarith
      _ = W4 / 2 + 64 * (K60 + 8) := by ring
  have hC : 0 ≤ Cv ^ 4 * 2 ^ (2 * K + 1) := by positivity
  calc ∑ x, ∑ y, v x ^ 4 * n x * d.D x y * n y
      ≤ ∑ x, ∑ y, Cv ^ 4 * 2 ^ (2 * K + 1) *
          (a x * a y * d.D x y + a x * (d.D x y * w x y ^ 2) * n y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = Cv ^ 4 * 2 ^ (2 * K + 1) * ((∑ x, ∑ y, a x * a y * d.D x y) +
          ∑ x, ∑ y, a x * (d.D x y * w x y ^ 2) * n y) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ Cv ^ 4 * 2 ^ (2 * K + 1) * (W4 + (W4 / 2 + 64 * (K60 + 8))) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hBq) hC
    _ ≤ Cv ^ 4 * 2 ^ (2 * K + 1) * (2 * CH ^ 4 + 64 * (K60 + 8)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        linarith
    _ = Cv ^ 4 * 2 ^ (8 * sc.k + 1) * (2 * CH ^ 4 + 64 * (K60 + 8)) := by
        rw [hKdef, show 2 * (4 * sc.k) + 1 = 8 * sc.k + 1 by ring]

/-! ### The generator of `Y = F_v/R²` at `R = 1` -/

/-- (7.14) [eq-A8-8-276] at `R = 1` from the explicit remainders: with `‖vz‖₄ ≤ K₁`,
`‖vCV₁z‖₄ ≤ e₁`, `‖vS‖₄ ≤ e₂`, `⟨v²u, v²Pu⟩_c ≤ C_P`, `|𝓛R| ≤ e₄`, `‖vCg_θ‖₄ ≤ e₅` for unit
`θ` and `∑_j(n_jR)² ≤ e₆²`, `Re 𝓛Y ≤ −(1 + κ)F_v + 6⟨v²u, v²Pu⟩_c + E`. -/
private theorem sbs_inj_core {H0 : Matrix (Site l) (Site l) ℂ} {E γ κ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ)
    (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (hv4 : ∀ x, v4' x ≤ -κ * v p.2 x ^ 4) (d : RespData l) (hd : d = stateData' H0 E γ p)
    (z : Site l → ℂ) (hz : z = probeZ d ξ) (hR1 : sqSum z = 1) {K1 e1 e2 CP e4 e5 e6 : ℝ}
    (hK10 : 0 ≤ K1) (he50 : 0 ≤ e5) (he60 : 0 ≤ e6)
    (hK1 : wNorm 4 d.mass (fun x => (v p.2 x : ℂ) * z x) ≤ K1)
    (he1 : wNorm 4 d.mass (fun x => (v p.2 x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) x) ≤ e1)
    (he2 : wNorm 4 d.mass (fun x => ((v p.2 x * Real.sqrt (∑ j,
      ‖(d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2) : ℝ) : ℂ)) ≤ e2)
    (hCP : ∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
      ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) ≤ CP)
    (he4 : |(∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ z) a).im| ≤ e4)
    (he5 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → wNorm 4 d.mass (fun x => (v p.2 x : ℂ) *
      (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤ e5)
    (he6 : ∑ j, ((∑ a, star (probeZhat d ξ a) * d.ξ j a * z a).im) ^ 2 ≤ e6 ^ 2) :
    (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2) (probeZ (stateData' H0 E γ p') ξ) /
        sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p).re ≤
      -(1 + κ) * probeF d (v p.2) z +
        6 * (∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
          ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y)) +
        (4 * K1 ^ 3 * e1 + 12 * Real.sqrt CP * K1 * e2 + 6 * K1 ^ 2 * e2 ^ 2 +
          2 * K1 ^ 4 * e4 + 2 * (4 * K1 ^ 3 * e5) * e6 + 3 * K1 ^ 4 * e6 ^ 2) := by
  have hc : ∀ a, 0 < d.mass a := fun a => hd ▸ (sbs_state hH hγ hp).2.2.2.1 a
  have hR : 0 < sqSum z := by rw [hR1]; exact one_pos
  have hY := sbc_Y hH hγ hp ξ v v4' hv d hd z hz hR
  have hFd := sbc_FvDrift hH hγ hp ξ v v4' hv d hd z hz
  have hRn := fun j => sbc_R hH hγ hp ξ d hd z hz j
  -- the noise of `F_v` is real
  have hFs := sbs_sliceZr (sbs_Fsmooth hH hγ hp ξ (v p.2))
  set aF : Site l → ℝ := fun j => Real.sqrt (remVar γ p.2) * fderiv ℝ (fun Z =>
    probeF (stateData' H0 E γ (Z, p.2)) (v p.2) (probeZ (stateData' H0 E γ (Z, p.2)) ξ)) p.1
      (Pi.single j 1) with haF
  have hnF : ∀ j, noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') (v p.2)
      (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j = (aF j : ℂ) := fun j =>
    sbs_noise_real γ hFs j
  set bR : Site l → ℝ := fun j => -(∑ a, star (probeZhat d ξ a) * d.ξ j a * z a).im with hbR
  set LR : ℝ := (∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ z) a).im with hLR
  have hnR : ∀ j, noiseCoef γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j =
      (bR j : ℂ) := fun j => (hRn j).1
  have hgR : gen γ (fun p' => ((sqSum (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p = (LR : ℂ) :=
    (hRn (0, 0)).2.1
  -- the first term of (D4) is `𝓛F_v`
  have hQ : ∀ x, ContDiffAt ℝ 2 (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
      (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p := fun x =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (sbs_qsmooth hH hγ hp ξ x)
  have hfun : (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
      (probeZ (stateData' H0 E γ p') ξ) :
      ℝ) : ℂ)) = fun p' => ∑ x, ((v p'.2 x ^ 4 : ℝ) : ℂ) *
        ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 / (stateData' H0 E γ p').mass x : ℝ) : ℂ) := by
    funext p'
    simp only [probeF]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  have hT1 := sbs_bridge γ v v4' hv _ hQ
  rw [← hfun] at hT1
  subst hd hz
  set F := probeF (stateData' H0 E γ p) (v p.2) (probeZ (stateData' H0 E γ p) ξ) with hF
  set T1 := ∑ x, ((v4' x : ℂ) * ((‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 4 /
    (stateData' H0 E γ p).mass x : ℝ) : ℂ) + ((v p.2 x ^ 4 : ℝ) : ℂ) *
      gen γ (fun p' => ((‖probeZ (stateData' H0 E γ p') ξ x‖ ^ 4 /
        (stateData' H0 E γ p').mass x : ℝ) : ℂ)) p) with hT1def
  have hgen : gen γ (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
      (probeZ (stateData' H0 E γ p') ξ) / sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p =
      T1 - ((2 * F * LR + 2 * (∑ j, aF j * bR j) - 3 * F * ∑ j, bR j ^ 2 : ℝ) : ℂ) := by
    rw [hY]
    simp only [hnF, hnR, hgR, hR1]
    push_cast
    ring
  rw [hgen, Complex.sub_re, Complex.ofReal_re, ← hT1]
  -- the bounds
  set N := wNorm 4 (stateData' H0 E γ p).mass
    (fun x => (v p.2 x : ℂ) * probeZ (stateData' H0 E γ p) ξ x)
    with hN
  have hN0 : 0 ≤ N := sbs_wNorm_nonneg hc _
  have hFN : F = N ^ 4 := by
    rw [hN, sbs_wNorm_pow hc, hF, probeF]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ v p.2 x ^ 4)]
  have hF0 : 0 ≤ F := by rw [hFN]; positivity
  have hFK : F ≤ K1 ^ 4 := by rw [hFN]; exact pow_le_pow_left₀ hN0 hK1 4
  have hF34 : F ^ (3 / 4 : ℝ) ≤ K1 ^ 3 := by
    have e : F ^ (3 / 4 : ℝ) = N ^ 3 := by
      rw [hFN, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ hN0 hK1 3
  have hF340 : 0 ≤ F ^ (3 / 4 : ℝ) := Real.rpow_nonneg hF0 _
  -- the `κ`-term
  have hκF : ∑ x, v4' x * (‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 4 / (stateData' H0 E γ p).mass x) ≤
      -κ * F := by
    rw [hF, probeF, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hq : 0 ≤ ‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 4 / (stateData' H0 E γ p).mass x :=
      div_nonneg (by positivity) (hc x).le
    have := mul_le_mul_of_nonneg_right (hv4 x) hq
    calc v4' x * (‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 4 / (stateData' H0 E γ p).mass x)
        ≤ -κ * v p.2 x ^ 4 * (‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 4 /
          (stateData' H0 E γ p).mass x) := this
      _ = _ := by ring
  -- the remainder terms of `F_v`
  set Pm := ∑ x, (stateData' H0 E γ p).mass x * v p.2 x ^ 4 *
    (‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 2 / (stateData' H0 E γ p).mass x) *
      ∑ y, (stateData' H0 E γ p).P x y * (‖probeZ (stateData' H0 E γ p) ξ y‖ ^ 2 /
        (stateData' H0 E γ p).mass y) with hPm
  set SV := wNorm 4 (stateData' H0 E γ p).mass (fun x => (v p.2 x : ℂ) *
    ((stateData' H0 E γ p).C *ᵥ ((stateData' H0 E γ p).Vc *ᵥ
      probeZ (stateData' H0 E γ p) ξ)) x) with hSV
  set SS := wNorm 4 (stateData' H0 E γ p).mass (fun x => ((v p.2 x * Real.sqrt (∑ j,
    ‖((stateData' H0 E γ p).C *ᵥ fun y => (stateData' H0 E γ p).u j y *
      probeZ (stateData' H0 E γ p) ξ y)
      x‖ ^ 2) : ℝ) : ℂ)) with hSS
  have hSV0 : 0 ≤ SV := sbs_wNorm_nonneg hc _
  have hSS0 : 0 ≤ SS := sbs_wNorm_nonneg hc _
  have he20 : 0 ≤ e2 := hSS0.trans he2
  have hE1 : 4 * F ^ (3 / 4 : ℝ) * SV ≤ 4 * K1 ^ 3 * e1 := by
    have := mul_le_mul hF34 he1 hSV0 (by positivity)
    linarith
  have hE2 : 12 * Real.sqrt Pm * N * SS ≤ 12 * Real.sqrt CP * K1 * e2 := by
    have h1 : Real.sqrt Pm ≤ Real.sqrt CP := Real.sqrt_le_sqrt hCP
    have h2 := mul_le_mul h1 hK1 hN0 (Real.sqrt_nonneg _)
    have h3 := mul_le_mul h2 he2 hSS0 (mul_nonneg (Real.sqrt_nonneg _) hK10)
    linarith
  have hE3 : 6 * N ^ 2 * SS ^ 2 ≤ 6 * K1 ^ 2 * e2 ^ 2 := by
    have h1 := pow_le_pow_left₀ hN0 hK1 2
    have h2 := pow_le_pow_left₀ hSS0 he2 2
    have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    linarith
  -- the quotient terms
  have hE4 : |2 * F * LR| ≤ 2 * K1 ^ 4 * e4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hF0]
    have := mul_le_mul hFK he4 (abs_nonneg _) (by positivity)
    linarith
  have hX : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → |∑ j, θ j * aF j| ≤ 4 * K1 ^ 3 * e5 :=
    fun θ hθ => by
      have h := sbc_FvBracket hH hγ hp ξ (v p.2) _ rfl _ rfl θ
      simp only [hnF] at h
      have e : ‖∑ j, (θ j : ℂ) * (aF j : ℂ)‖ = |∑ j, θ j * aF j| := by
        have e' : (∑ j, (θ j : ℂ) * (aF j : ℂ)) = ((∑ j, θ j * aF j : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [e', Complex.norm_real, Real.norm_eq_abs]
      rw [e] at h
      refine h.trans ?_
      have := mul_le_mul hF34 (he5 θ hθ) (sbs_wNorm_nonneg hc _) (by positivity)
      linarith
  have hb2 : ∑ j, bR j ^ 2 ≤ e6 ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) he6
    rw [hbR, neg_sq]
  have hbs : Real.sqrt (∑ j, bR j ^ 2) ≤ e6 := by
    rw [show e6 = Real.sqrt (e6 ^ 2) from (Real.sqrt_sq he60).symm]
    exact Real.sqrt_le_sqrt hb2
  have hE5 : |2 * ∑ j, aF j * bR j| ≤ 2 * (4 * K1 ^ 3 * e5) * e6 := by
    have h := sbs_pair aF bR (by positivity) hX
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have := mul_le_mul_of_nonneg_left hbs (by positivity : 0 ≤ 4 * K1 ^ 3 * e5)
    linarith
  have hE6 : 3 * F * ∑ j, bR j ^ 2 ≤ 3 * K1 ^ 4 * e6 ^ 2 := by
    have := mul_le_mul hFK hb2 (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
    linarith
  have hκF' : -κ * F - F = -(1 + κ) * F := by ring
  have hab := abs_le.mp hE4
  have hab5 := abs_le.mp hE5
  linarith

/-! ### Estimates at `R = 1` -/

/-- `‖ax‖₄ ≤ K‖bx‖₄` for real weights with `|a| ≤ Kb`, `b ≥ 0`. -/
private theorem sbs_wt_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {a b : Site l → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x, 0 ≤ b x) (h : ∀ x, |a x| ≤ K * b x) (y : Site l → ℂ) :
    wNorm 4 c (fun x => (a x : ℂ) * y x) ≤ K * wNorm 4 c (fun x => (b x : ℂ) * y x) :=
  sbs_wNorm_le hc hK fun x => by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hb x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

/-- `F_v = ‖vz‖₄⁴`. -/
private theorem sbs_F_eq (d : RespData l) (hc : ∀ a, 0 < d.mass a) (v : Site l → ℝ)
    (z : Site l → ℂ) : probeF d v z = wNorm 4 d.mass (fun x => (v x : ℂ) * z x) ^ 4 := by
  rw [sbs_wNorm_pow hc, probeF]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ v x ^ 4)]

/-- `F^{3/4} ≤ K³` from `0 ≤ F ≤ K⁴`, `K ≥ 0`. -/
private theorem sbs_F34 {F K : ℝ} (hF : 0 ≤ F) (hK : 0 ≤ K) (h : F ≤ K ^ 4) :
    F ^ (3 / 4 : ℝ) ≤ K ^ 3 := by
  have e : (K ^ 4) ^ (3 / 4 : ℝ) = K ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK]
    norm_num
  rw [← e]
  exact Real.rpow_le_rpow hF h (by norm_num)

/-- `A^{2(a)} = (A^a)²`. -/
private theorem sbs_rpow_two {A : ℝ} (hA : 0 ≤ A) (a : ℝ) : A ^ (2 * a) = (A ^ a) ^ 2 := by
  rw [mul_comm, Real.rpow_mul hA, Real.rpow_two]

/-- `1/√(1/γ) = √γ`. -/
private theorem sbs_sqrt_m {γ : ℝ} (hγ : 0 < γ) : 1 / Real.sqrt (1 / γ) = Real.sqrt γ := by
  rw [Real.sqrt_div' 1 hγ.le, Real.sqrt_one, one_div_one_div]

/-- Normalization of the input: with `t = R^{−1/2}`, `z(tξ)` has `R = 1` and the weighted
bounds `‖Uz‖₄, ‖Uẑ‖₄ ≤ C_H√R` become `≤ C_H`. -/
private theorem sbs_scale (d : RespData l) (hc : ∀ a, 0 < d.mass a) (ξ : Site l → ℂ)
    (hR : 0 < sqSum (probeZ d ξ)) (U : Site l → ℝ) {CH : ℝ}
    (hz : wNorm 4 d.mass (fun x => (U x : ℂ) * probeZ d ξ x) ≤ CH * Real.sqrt (sqSum (probeZ d ξ)))
    (hzh : wNorm 4 d.mass (fun x => (U x : ℂ) * probeZhat d ξ x) ≤
      CH * Real.sqrt (sqSum (probeZ d ξ))) :
    let t := (Real.sqrt (sqSum (probeZ d ξ)))⁻¹
    0 < t ∧ t ^ 4 = 1 / sqSum (probeZ d ξ) ^ 2 ∧
      sqSum (probeZ d (fun x => (t : ℂ) * ξ x)) = 1 ∧
      wNorm 4 d.mass (fun x => (U x : ℂ) * probeZ d (fun x => (t : ℂ) * ξ x) x) ≤ CH ∧
      wNorm 4 d.mass (fun x => (U x : ℂ) * probeZhat d (fun x => (t : ℂ) * ξ x) x) ≤ CH := by
  intro t
  set R := sqSum (probeZ d ξ) with hRdef
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have ht : 0 < t := inv_pos.mpr hs
  have ht2 : t ^ 2 = 1 / R := by
    rw [inv_pow, Real.sq_sqrt hR.le, one_div]
  have hts : t * Real.sqrt R = 1 := inv_mul_cancel₀ hs.ne'
  have hsc : ∀ w : Site l → ℂ, wNorm 4 d.mass (fun x => (U x : ℂ) * ((t : ℂ) * w x)) =
      t * wNorm 4 d.mass (fun x => (U x : ℂ) * w x) := fun w => by
    rw [← sbs_wNorm_smul hc _ ht.le]
    congr 1
    funext x
    ring
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, div_pow, one_pow]
  · rw [sbs_probeZ_smul, sbs_sqSum_smul, ht2, ← hRdef, one_div_mul_cancel hR.ne']
  · rw [sbs_probeZ_smul, hsc]
    calc t * wNorm 4 d.mass (fun x => (U x : ℂ) * probeZ d ξ x) ≤ t * (CH * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left hz ht.le
      _ = CH := by rw [mul_comm CH, ← mul_assoc, hts, one_mul]
  · rw [sbs_probeZhat_smul, hsc]
    calc t * wNorm 4 d.mass (fun x => (U x : ℂ) * probeZhat d ξ x) ≤ t * (CH * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left hzh ht.le
      _ = CH := by rw [mul_comm CH, ← mul_assoc, hts, one_mul]

/-- `|⟨a, b⟩|² ≤ ‖a‖₂²‖b‖₂²`. -/
private theorem sbs_ccs (a b : Site l → ℂ) :
    ‖∑ x, star (a x) * b x‖ ^ 2 ≤ (∑ x, ‖a x‖ ^ 2) * ∑ x, ‖b x‖ ^ 2 := by
  have h1 : ‖∑ x, star (a x) * b x‖ ≤ ∑ x, ‖a x‖ * ‖b x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => by
      rw [norm_mul, norm_star]))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖a x‖) fun x => ‖b x‖
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- `|Im⟨ẑ, V_c z⟩| ≤ t₂` at `‖z‖₂ = ‖ẑ‖₂ = 1`, `‖V_c‖ ≤ t₂`. -/
private theorem sbs_e4 {d : RespData l} {z zh : Site l → ℂ} (hz : ∑ x, ‖z x‖ ^ 2 = 1)
    (hzh : ∑ x, ‖zh x‖ ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) (hV : OpNormLe d.Vc t) :
    |(∑ a, star (zh a) * (d.Vc *ᵥ z) a).im| ≤ t := by
  refine (Complex.abs_im_le_norm _).trans ?_
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) ht ?_
  refine (sbs_ccs zh (d.Vc *ᵥ z)).trans ?_
  rw [hzh, one_mul]
  have := hV z
  rwa [hz, mul_one] at this

/-- `∑_j (Im⟨ẑ, ξ_j z⟩)² ≤ (K²√γ/(1 − q₀))²` from (7.8)'s last bound, `𝔪 = 1/γ` and
`‖z‖₄, ‖ẑ‖₄ ≤ K`. -/
private theorem sbs_e6 {d : RespData l} (hc : ∀ a, 0 < d.mass a) {γ q₀ : ℝ} (hγ : 0 < γ)
    (hq : q₀ < 1) (hmγ : d.m = 1 / γ) {z zh : Site l → ℂ} {K : ℝ}
    (hzK : wNorm 4 d.mass z ≤ K) (hzhK : wNorm 4 d.mass zh ≤ K)
    (hfb : ∑ j, ‖∑ a, star (zh a) * d.ξ j a * z a‖ ^ 2 ≤
      1 / ((1 - q₀) ^ 2 * d.m) * ∑ a, ‖zh a‖ ^ 2 * ‖z a‖ ^ 2 / d.mass a) :
    ∑ j, ((∑ a, star (zh a) * d.ξ j a * z a).im) ^ 2 ≤ (K ^ 2 * Real.sqrt γ / (1 - q₀)) ^ 2 := by
  have h1q : 0 < 1 - q₀ := by linarith
  have hS : ∑ a, ‖zh a‖ ^ 2 * ‖z a‖ ^ 2 / d.mass a ≤ K ^ 4 := by
    have hz4 := pow_le_pow_left₀ (sbs_wNorm_nonneg hc _) hzK 4
    have hzh4 := pow_le_pow_left₀ (sbs_wNorm_nonneg hc _) hzhK 4
    rw [sbs_wNorm_pow hc] at hz4 hzh4
    have hpt : ∀ a, ‖zh a‖ ^ 2 * ‖z a‖ ^ 2 / d.mass a ≤
        (‖zh a‖ ^ 4 / d.mass a + ‖z a‖ ^ 4 / d.mass a) / 2 := fun a => by
      rw [← add_div, div_div, div_le_div_iff₀ (hc a) (by linarith [hc a])]
      nlinarith [sq_nonneg (‖zh a‖ ^ 2 - ‖z a‖ ^ 2), hc a]
    calc ∑ a, ‖zh a‖ ^ 2 * ‖z a‖ ^ 2 / d.mass a
        ≤ ∑ a, (‖zh a‖ ^ 4 / d.mass a + ‖z a‖ ^ 4 / d.mass a) / 2 :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = ((∑ a, ‖zh a‖ ^ 4 / d.mass a) + ∑ a, ‖z a‖ ^ 4 / d.mass a) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ K ^ 4 := by linarith
  have h2 : ∀ j, ((∑ a, star (zh a) * d.ξ j a * z a).im) ^ 2 ≤
      ‖∑ a, star (zh a) * d.ξ j a * z a‖ ^ 2 := fun j => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  refine (Finset.sum_le_sum fun j _ => h2 j).trans (hfb.trans ?_)
  rw [hmγ, div_pow, mul_pow, Real.sq_sqrt hγ.le, ← pow_mul]
  have e : 1 / ((1 - q₀) ^ 2 * (1 / γ)) = γ / (1 - q₀) ^ 2 := by field_simp
  rw [e, div_mul_eq_mul_div, mul_comm γ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS hγ.le) (by positivity)

/-- `U = (1 + W³⁰) + ∑_m (d_mW)^m` splits `‖U g‖₄` (Minkowski). -/
private theorem sbs_Usplit (sc : Schedule) (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (s f : ℝ) (B : Finset (Site l)) (hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s) (g : Site l → ℂ) :
    wNorm 4 d.mass (fun x => (Uw sc d s f B x : ℂ) * g x) ≤
      wNorm 4 d.mass (fun x => ((1 + (Real.exp ((s - f) / 4) * rhoSet d B x) ^ 30 : ℝ) : ℂ) *
        g x) +
      ∑ m ∈ sc.orders, wNorm 4 d.mass (fun x =>
        ((sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B x) ^ m : ℝ) * g x) := by
  have hα : 0 ≤ Real.exp ((s - f) / 4) := (Real.exp_pos _).le
  have hρ := sbs_rhoSet_nonneg d B
  simp only [sbs_wNorm4]
  refine le_trans (sbs_N4_mono hc fun x => ?_) ((sbs_N4_add hc _ _).trans
    (add_le_add le_rfl (sbs_N4_sum hc _ _)))
  rw [abs_of_nonneg (norm_nonneg _), Uw]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hS : 0 ≤ ∑ m ∈ sc.orders, (sc.dw m s * Real.exp ((s - f) / 4) * rhoSet d B x) ^ m :=
    Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (mul_nonneg (hd m hm) hα) (hρ x)) _
  have h30 : 0 ≤ (Real.exp ((s - f) / 4) * rhoSet d B x) ^ 30 := pow_nonneg (mul_nonneg hα (hρ x)) _
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), add_mul, Finset.sum_mul]
  refine add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun m hm => ?_))
  rw [abs_of_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (hd m hm) hα) (hρ x)) _)]

/-- The bare pairing is homogeneous of degree 4 in `z`. -/
private theorem sbs_Pm_smul (d : RespData l) (v : Site l → ℝ) (t : ℝ) (z : Site l → ℂ) :
    ∑ x, d.mass x * v x ^ 4 * (‖(t : ℂ) * z x‖ ^ 2 / d.mass x) *
        ∑ y, d.P x y * (‖(t : ℂ) * z y‖ ^ 2 / d.mass y) =
      t ^ 4 * ∑ x, d.mass x * v x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
        ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∑ y, d.P x y * (t ^ 2 * ‖z y‖ ^ 2 / d.mass y) =
      t ^ 2 * ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  ring

/-- The noise coefficient of a sum of two real `C²` functions. -/
private theorem sbs_noise_add (γ : ℝ) {f g : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hf : DifferentiableAt ℝ (fun Z => f (Z, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun Z => g (Z, p.2)) p.1) (j : Site l) :
    noiseCoef γ (fun p' => ((f p' + g p' : ℝ) : ℂ)) p j =
      noiseCoef γ (fun p' => ((f p' : ℝ) : ℂ)) p j +
        noiseCoef γ (fun p' => ((g p' : ℝ) : ℂ)) p j := by
  rw [sbs_noise_real γ (hf.add hg), sbs_noise_real γ hf, sbs_noise_real γ hg]
  have e : (fun Z => f (Z, p.2) + g (Z, p.2)) = (fun Z => f (Z, p.2)) + fun Z => g (Z, p.2) := rfl
  rw [e, fderiv_add hf hg]
  simp only [FunLike.coe_add, Pi.add_apply]
  push_cast
  ring

/-- The bracket of `(F_{w₁} + F_{w₂})/(HR²)` at `R = 1`: with `‖θ·n F_{wᵢ}‖ ≤ Xᵢ` for unit `θ`,
`F_{w₁} + F_{w₂} ≤ N` and `∑_j (n_jR)² ≤ e²`,
`∑_j |n_j(N/(HR²))|² ≤ ((X₁ + X₂ + 2Ne)/|H|)²` (the noise part of (7.15)). -/
private theorem sbs_br_core {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ)
    (hR1 : sqSum (probeZ (stateData' H0 E γ p) ξ) = 1)
    (H : ℝ) (w1 w2 : Site l → ℝ) {X1 X2 Nb e : ℝ} (he0 : 0 ≤ e)
    (hX1 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * noiseCoef γ
      (fun p' => ((probeF (stateData' H0 E γ p') w1
        (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j‖ ≤ X1)
    (hX2 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * noiseCoef γ
      (fun p' => ((probeF (stateData' H0 E γ p') w2
        (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j‖ ≤ X2)
    (hN : probeF (stateData' H0 E γ p) w1 (probeZ (stateData' H0 E γ p) ξ) +
      probeF (stateData' H0 E γ p) w2 (probeZ (stateData' H0 E γ p) ξ) ≤ Nb)
    (he : ∑ j, ((∑ a, star (probeZhat (stateData' H0 E γ p) ξ a) * (stateData' H0 E γ p).ξ j a *
      probeZ (stateData' H0 E γ p) ξ a).im) ^ 2 ≤ e ^ 2) :
    ∑ j, ‖noiseCoef γ (fun p' => (((probeF (stateData' H0 E γ p') w1
        (probeZ (stateData' H0 E γ p') ξ) +
        probeF (stateData' H0 E γ p') w2 (probeZ (stateData' H0 E γ p') ξ)) /
          (H * sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2) : ℝ) : ℂ)) p j‖ ^ 2 ≤
      ((X1 + X2 + 2 * Nb * e) / |H|) ^ 2 := by
  have hc : ∀ a, 0 < (stateData' H0 E γ p).mass a := (sbs_state hH hγ hp).2.2.2.1
  set z := probeZ (stateData' H0 E γ p) ξ with hz
  have hR : 0 < sqSum z := by rw [hR1]; exact one_pos
  have hs1 := sbs_Fsmooth hH hγ hp ξ w1
  have hs2 := sbs_Fsmooth hH hγ hp ξ w2
  have hY := sbs_noiseY hH hγ hp ξ H (hs1.add hs2) hR
  have hRn := fun j => (sbc_R hH hγ hp ξ _ rfl _ rfl j).1
  set a1 : Site l → ℝ := fun j => (noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') w1
    (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j).re
  set a2 : Site l → ℝ := fun j => (noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') w2
    (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j).re
  set b : Site l → ℝ := fun j => -(∑ a, star (probeZhat (stateData' H0 E γ p) ξ a) *
    (stateData' H0 E γ p).ξ j a * z a).im with hb
  set N := probeF (stateData' H0 E γ p) w1 z + probeF (stateData' H0 E γ p) w2 z with hNdef
  have hN0 : 0 ≤ N := add_nonneg (by rw [sbs_F_eq _ hc]; positivity)
    (by rw [sbs_F_eq _ hc]; positivity)
  have hr1 : ∀ j, noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') w1
      (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j = (a1 j : ℂ) := fun j => by
    rw [sbs_noise_real γ (sbs_sliceZr hs1)]
    simp only [a1, sbs_noise_real γ (sbs_sliceZr hs1), Complex.ofReal_re]
  have hr2 : ∀ j, noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') w2
      (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j = (a2 j : ℂ) := fun j => by
    rw [sbs_noise_real γ (sbs_sliceZr hs2)]
    simp only [a2, sbs_noise_real γ (sbs_sliceZr hs2), Complex.ofReal_re]
  have hy : ∀ j, noiseCoef γ (fun p' => (((probeF (stateData' H0 E γ p') w1
      (probeZ (stateData' H0 E γ p') ξ) +
        probeF (stateData' H0 E γ p') w2 (probeZ (stateData' H0 E γ p') ξ)) /
        (H * sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2) : ℝ) : ℂ)) p j =
      (((a1 j + a2 j - 2 * N * b j) / H : ℝ) : ℂ) := fun j => by
    rw [hY j, sbs_noise_add γ (sbs_sliceZr hs1) (sbs_sliceZr hs2), hr1, hr2, hRn j,
      ← hz, hR1]
    simp only [Complex.add_re, Complex.ofReal_re, one_pow, div_one]
    rfl
  simp only [hy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine sbs_sup _ fun θ hθ => ?_
  have hb2 : ∑ j, b j ^ 2 ≤ e ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) he
    simp only [hb, neg_sq]
  have hbs : |∑ j, θ j * b j| ≤ e := by
    refine (sbs_cs θ b hθ).trans ?_
    rw [show e = Real.sqrt (e ^ 2) from (Real.sqrt_sq he0).symm]
    exact Real.sqrt_le_sqrt hb2
  have hθr : ∀ a : Site l → ℝ, ‖∑ j, (θ j : ℂ) * (a j : ℂ)‖ = |∑ j, θ j * a j| := fun a => by
    have e' : (∑ j, (θ j : ℂ) * (a j : ℂ)) = ((∑ j, θ j * a j : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e', Complex.norm_real, Real.norm_eq_abs]
  have h1 := hX1 θ hθ
  have h2 := hX2 θ hθ
  simp only [hr1, hr2, hθr] at h1 h2
  have e1 : ∑ j, θ j * ((a1 j + a2 j - 2 * N * b j) / H) =
      ((∑ j, θ j * a1 j) + (∑ j, θ j * a2 j) - 2 * N * ∑ j, θ j * b j) / H := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  refine (le_abs_self _).trans ?_
  rw [abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have h3 : |2 * N * ∑ j, θ j * b j| ≤ 2 * Nb * e := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * N)]
    exact mul_le_mul (by linarith) hbs (abs_nonneg _) (by linarith)
  calc |(∑ j, θ j * a1 j) + (∑ j, θ j * a2 j) - 2 * N * ∑ j, θ j * b j|
      ≤ |∑ j, θ j * a1 j| + |∑ j, θ j * a2 j| + |2 * N * ∑ j, θ j * b j| :=
        (abs_sub _ _).trans (by linarith [abs_add_le (∑ j, θ j * a1 j) (∑ j, θ j * a2 j)])
    _ ≤ X1 + X2 + 2 * Nb * e := by linarith

/-- Every matrix has a finite `L²(c)` operator bound. -/
private theorem sbs_L2c_exists {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (M : Matrix (Site l) (Site l) ℂ) : ∃ t : ℝ, Warm.L2cLe c M t := by
  set K : ℝ := ∑ a, c a * ∑ b, ‖M a b‖ ^ 2 / c b with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le
    (Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hc b).le)
  refine ⟨Real.sqrt K, fun f => ?_⟩
  set F := ∑ b, c b * ‖f b‖ ^ 2 with hF
  have hrow : ∀ a, ‖(M *ᵥ f) a‖ ^ 2 ≤ (∑ b, ‖M a b‖ ^ 2 / c b) * F := fun a => by
    have h1 : ‖(M *ᵥ f) a‖ ≤ ∑ b, ‖M a b‖ / Real.sqrt (c b) * (Real.sqrt (c b) * ‖f b‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [norm_mul]
      field_simp [(Real.sqrt_pos.2 (hc b)).ne']
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b => ‖M a b‖ / Real.sqrt (c b)) fun b => Real.sqrt (c b) * ‖f b‖
    have e1 : ∀ b, (‖M a b‖ / Real.sqrt (c b)) ^ 2 = ‖M a b‖ ^ 2 / c b := fun b => by
      rw [div_pow, Real.sq_sqrt (hc b).le]
    have e2 : ∀ b, (Real.sqrt (c b) * ‖f b‖) ^ 2 = c b * ‖f b‖ ^ 2 := fun b => by
      rw [mul_pow, Real.sq_sqrt (hc b).le]
    simp only [e1, e2] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [Real.sq_sqrt hK0, hK, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow a) (hc a).le

/-- `‖z‖₄ ≤ ‖Uz‖₄` for `U ≥ 1`. -/
private theorem sbs_wNorm_U {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {U : Site l → ℝ}
    (hU : ∀ x, 1 ≤ U x) (z : Site l → ℂ) :
    wNorm 4 c z ≤ wNorm 4 c (fun x => (U x : ℂ) * z x) := by
  have h := sbs_wNorm_le hc zero_le_one (x := z) (y := fun x => (U x : ℂ) * z x) fun x => by
    rw [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (hU x))]
    exact le_mul_of_one_le_left (norm_nonneg _) (hU x)
  rwa [one_mul] at h

/-- `A(s)^{2+30d/k} ≤ A(s)^{2+d} ≤ A(s)^{2(2+d)}` and `A(s) ≤ A(s)^{2+d}` for `A ≥ 1`,
`k ≥ 600`. -/
private theorem sbs_Apow {A : ℝ} (hA : 1 ≤ A) {k : ℕ} (hk : 600 ≤ k) :
    A ^ (2 + 30 * dExp / k) ≤ A ^ (2 + dExp) ∧ 1 ≤ A ^ (2 + dExp) ∧ A ≤ A ^ (2 + dExp) := by
  have hk' : (600 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 30 * dExp / k ≤ dExp := by
    rw [div_le_iff₀ (by linarith)]
    simp only [dExp]
    nlinarith
  refine ⟨Real.rpow_le_rpow_of_exponent_le hA (by linarith), Real.one_le_rpow hA (by
    simp only [dExp]; norm_num), ?_⟩
  calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
    _ ≤ A ^ (2 + dExp) := Real.rpow_le_rpow_of_exponent_le hA (by simp only [dExp]; norm_num)


end Aux2

/-- (7.14) for the base `H₀ + diag Z` with the guard amplitude `𝒜` bound after
the schedule: `C_*`, `A_min` after `k, δ, λ_op`, before `𝒜` and `H₀`. -/
theorem probe_injection'' (q₀ KJ K60 KV KI CH Cv κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cst Amin₀ : ℝ, 0 < Cst ∧
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → sc.lamOp = lamOp →
      Amin₀ ≤ Amin → ∀ Ac : ℝ,
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ κ f : ℝ)
        (p : (Site l → ℝ) × ℝ) (G : Spatial.CellGrid l) (B : Finset (Site l))
        (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → 0 ≤ κ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 → (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      (∀ x, 0 ≤ v p.2 x ∧ v p.2 x ≤ Cv * Uw sc (stateData' H0 E γ p) p.2 f B x) →
      (∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2) →
      (∀ x, v4' x ≤ -κ * v p.2 x ^ 4) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZ (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZhat (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      0 < sqSum (probeZ (stateData' H0 E γ p) ξ) →
      (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
          (probeZ (stateData' H0 E γ p') ξ) /
          sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p).re ≤
        -(1 + κ) * (probeF (stateData' H0 E γ p) (v p.2) (probeZ (stateData' H0 E γ p) ξ) /
            sqSum (probeZ (stateData' H0 E γ p) ξ) ^ 2) +
          6 * (∑ x, (stateData' H0 E γ p).mass x * v p.2 x ^ 4 *
            (‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 2 / (stateData' H0 E γ p).mass x) *
            ∑ y, (stateData' H0 E γ p).P x y *
              (‖probeZ (stateData' H0 E γ p) ξ y‖ ^ 2 / (stateData' H0 E γ p).mass y)) /
            sqSum (probeZ (stateData' H0 E γ p) ξ) ^ 2 +
          Cst * (sc.A p.2 ^ (2 + dExp) * Real.sqrt γ + sc.A p.2 ^ (2 * (2 + dExp)) * γ) := by
  obtain ⟨B₀, hB₀1, hW⟩ := probe_weightedOutput q₀ KJ K60 KV (2 * CH) κm κp C₀ hq hκ
  obtain ⟨Cf, hCf0, hFB⟩ := probe_feedback q₀ KJ K60 KV hq hKJ
  intro k δ lamOp hk hδ hl0 hl1
  obtain ⟨CW, AW, hCW0, hW'⟩ := hW k δ lamOp hk hδ hl0 hl1
  have h1q : 0 < 1 - q₀ := by linarith [hq.2]
  obtain ⟨Cv', hCv'⟩ : ∃ x : ℝ, x = max Cv 0 := ⟨_, rfl⟩
  obtain ⟨CH', hCH'⟩ : ∃ x : ℝ, x = max CH 0 := ⟨_, rfl⟩
  have hCv'0 : 0 ≤ Cv' := hCv' ▸ le_max_right _ _
  have hCH'0 : 0 ≤ CH' := hCH' ▸ le_max_right _ _
  obtain ⟨K1, hK1⟩ : ∃ x : ℝ, x = Cv' * CH' := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := hK1 ▸ mul_nonneg hCv'0 hCH'0
  obtain ⟨CP, hCP⟩ : ∃ x : ℝ,
    x = Cv' ^ 4 * 2 ^ (8 * k + 1) * (2 * CH' ^ 4 + 64 * (max K60 0 + 8)) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = 4 * K1 ^ 3 * Cv' * CW +
    12 * Real.sqrt CP * K1 * Cv' * Real.sqrt CW + 2 * K1 ^ 4 * Cf := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x : ℝ, x = 6 * K1 ^ 2 * Cv' ^ 2 * CW +
    8 * K1 ^ 3 * Cv' * (CW + 4 * B₀) * CH' ^ 2 / (1 - q₀) +
      3 * K1 ^ 4 * CH' ^ 4 / (1 - q₀) ^ 2 := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := hc1 ▸ by positivity
  have hc20 : 0 ≤ c2 := hc2 ▸ by positivity
  refine ⟨1 + c1 + c2, AW, by positivity, ?_⟩
  intro sc Amin hvS hsk hsl hAmin Ac l _ H0 E γ κ f p G B ξ v v4' hH hγ hp hκ0
    hpf hRG hJ60 hcomp hMB hBne
    hdiam hvU hv hv4 hzU hzhU hR
  obtain ⟨hm, hβ, hy, hc, hDs, hD0, hsum, hcm⟩ := sbs_state hH hγ hp
  obtain ⟨-, hcard, hdw, -, hA1, -, -⟩ := sbs_sched hvS
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m p.2 := fun m hm => (hdw m hm p.2).le
  set d := stateData' H0 E γ p with hd_def
  have hmγ : d.m = 1 / γ := rfl
  have hsm : 1 / Real.sqrt d.m = Real.sqrt γ := by rw [hmγ]; exact sbs_sqrt_m hγ
  set g := Real.sqrt γ with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = γ := Real.sq_sqrt hγ.le
  set U := Uw sc d p.2 f B with hU
  have hU1 : ∀ x, 1 ≤ U x := sbs_U_one sc d p.2 f B hd
  have hU0 : ∀ x, 0 ≤ U x := fun x => zero_le_one.trans (hU1 x)
  -- the signs of `C_v`, `C_H`
  have hCv0 : 0 ≤ Cv := by
    obtain ⟨h1, h2⟩ := hvU 0
    by_contra hneg
    nlinarith [hU1 0]
  have hCH0 : 0 ≤ CH := by
    have h1 := (sbs_wNorm_nonneg hc _).trans hzU
    have h2 := Real.sqrt_pos.mpr hR
    by_contra hneg
    nlinarith
  obtain rfl : Cv = Cv' := (hCv'.trans (max_eq_left hCv0)).symm
  obtain rfl : CH = CH' := (hCH'.trans (max_eq_left hCH0)).symm
  -- normalization `R = 1`
  obtain ⟨ht, ht4, hR1, hzU', hzhU'⟩ := sbs_scale d hc ξ hR U hzU hzhU
  set t := (Real.sqrt (sqSum (probeZ d ξ)))⁻¹ with ht_def
  set ξ' : Site l → ℂ := fun x => (t : ℂ) * ξ x with hξ'
  set z := probeZ d ξ' with hz
  set zh := probeZhat d ξ' with hzh
  have hz1 : ∑ x, ‖z x‖ ^ 2 = 1 := hR1
  have hzh1 : ∑ x, ‖zh x‖ ^ 2 = 1 := by rw [hzh, sbs_ward d hm hβ hy hcm]; exact hR1
  -- (7.10), (7.11), (7.13)
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, EtaBound sc d p.2 η :=
    ⟨fun m => Classical.choose (sbs_L2c_exists hc
      (of fun a b => (((sc.dw m p.2 * d.rho a b) ^ m * d.P a b : ℝ) : ℂ))),
      fun m _ => Classical.choose_spec (sbs_L2c_exists hc _)⟩
  obtain ⟨hO1, hO2, hO3⟩ := hW' sc Amin hvS hsk hsl hAmin l (respHam' H0 p.1) E p.2 f d G B ξ' η
    (sb_herm hH _) (sb_real hH _) hβ hm hpf (sb_root hH hγ hp).1 rfl hRG.1 hRG.2.1 hJ60
    hRG.2.2.2.2.1 hcomp hMB hη hBne hdiam hR1 (by linarith)
  obtain ⟨-, -, ⟨t₁, t₂, ht₂0, ht12, hvt, hVc⟩, hFB4⟩ := hFB l (respHam' H0 p.1) E d (sb_herm hH _)
    (sb_real hH _) hβ hm (sb_root hH hγ hp).1 rfl hRG.1 hRG.2.1 hJ60 hRG.2.2.2.2.1
  set P1 := sc.A p.2 ^ (2 + dExp) with hP1
  obtain ⟨hA30, hP11, -⟩ := sbs_Apow (hA1 p.2) hk
  have hP10 : 0 ≤ P1 := zero_le_one.trans hP11
  have hvle : ∀ x, |v p.2 x| ≤ Cv * U x := fun x => by
    rw [abs_of_nonneg (hvU x).1]; exact (hvU x).2
  -- the inputs of the generator bound
  have hK1b : wNorm 4 d.mass (fun x => (v p.2 x : ℂ) * z x) ≤ K1 := by
    refine (sbs_wt_le hc hCv0 hU0 hvle z).trans ?_
    rw [hK1]
    exact mul_le_mul_of_nonneg_left hzU' hCv0
  have he1 : wNorm 4 d.mass (fun x => (v p.2 x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) x) ≤
      Cv * CW * P1 * g := by
    refine (sbs_wt_le hc hCv0 hU0 hvle _).trans ?_
    have := mul_le_mul_of_nonneg_left hO1 hCv0
    rw [mul_div_assoc, ← mul_one_div (P1), hsm] at this
    calc Cv * wNorm 4 d.mass (fun x => (U x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) x)
        ≤ Cv * (CW * (P1 * g)) := by simpa only [mul_div_assoc, hsm, div_eq_mul_one_div] using this
      _ = Cv * CW * P1 * g := by ring
  have he2 : wNorm 4 d.mass (fun x => ((v p.2 x * Real.sqrt (∑ j,
      ‖(d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2) : ℝ) : ℂ)) ≤ Cv * (Real.sqrt CW * P1 * g) := by
    refine (sbs_wNorm_le hc hCv0 (y := fun x => ((Real.sqrt (∑ j, ‖(U x : ℂ) *
      (d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2) : ℝ) : ℂ)) fun x => ?_).trans ?_
    · have e : ∑ j, ‖(U x : ℂ) * (d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2 =
          U x ^ 2 * ∑ j, ‖(d.C *ᵥ fun y => d.u j y * z y) x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hU0 x), Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hvU x).1,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg (hU0 x) (Real.sqrt_nonneg _)),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hvU x).2 (Real.sqrt_nonneg _)
    · refine mul_le_mul_of_nonneg_left ?_ hCv0
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (hO2.trans
        (le_of_eq ?_))
      rw [sbs_rpow_two (zero_le_one.trans (hA1 p.2)), ← hP1, mul_pow, mul_pow,
        Real.sq_sqrt hCW0.le, hg2, hmγ]
      field_simp
  have hCPb : ∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
      ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) ≤ CP := by
    have h := sbs_Pm sc hvS d hpf hc hDs hD0 hsum (le_max_right K60 0)
      (hJ60.trans (le_max_left _ _)) hMB.1 hBne (fun x => (hvU x).1) (fun x => (hvU x).2) z hz1
      hzU'
    rwa [hsk, ← hCP] at h
  have ht10 : 0 ≤ t₁ := (norm_nonneg _).trans (hvt 0)
  have he4 : |(∑ a, star (probeZhat d ξ' a) * (d.Vc *ᵥ z) a).im| ≤ Cf * g := by
    refine (sbs_e4 hz1 hzh1 ht₂0 hVc).trans ?_
    rw [← hsm, ← div_eq_mul_one_div]
    linarith
  have he5 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → wNorm 4 d.mass (fun x => (v p.2 x : ℂ) *
      (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤ Cv * (CW + 4 * B₀) * P1 * g :=
    fun θ hθ => by
      obtain ⟨h3m, h30⟩ := hO3 θ hθ
      refine (sbs_wt_le hc hCv0 hU0 hvle _).trans ?_
      have hsplit := sbs_Usplit sc d hc p.2 f B hd
        (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y)
      have hL : sc.Lfun p.2 ≤ P1 := by
        rw [Schedule.Lfun, hsl]
        exact mul_le_of_le_one_left hP10 hl1
      have hsumm : ∑ m ∈ sc.orders, wNorm 4 d.mass (fun x =>
          ((sc.dw m p.2 * Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ m : ℝ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤ 4 * B₀ * P1 * g := by
        refine (Finset.sum_le_sum h3m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc2 : (sc.orders.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        have : 2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m ≤ 2 * B₀ * P1 * g := by
          rw [div_eq_mul_one_div, hsm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) hg0
        have h0 : 0 ≤ 2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m := by
          rw [div_eq_mul_one_div, hsm, Schedule.Lfun]
          have := (sbs_sched hvS).2.2.2.2.2.1
          positivity
        calc (sc.orders.card : ℝ) * (2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m)
            ≤ 2 * (2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m) := mul_le_mul_of_nonneg_right hc2 h0
          _ ≤ 2 * (2 * B₀ * P1 * g) := by linarith
          _ = 4 * B₀ * P1 * g := by ring
      have h30' : wNorm 4 d.mass (fun x =>
          ((1 + (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30 : ℝ) : ℂ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤ CW * P1 * g := by
        refine h30.trans ?_
        rw [div_eq_mul_one_div, hsm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA30 hCW0.le) hg0
      calc Cv * wNorm 4 d.mass (fun x => (U x : ℂ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x)
          ≤ Cv * (CW * P1 * g + 4 * B₀ * P1 * g) :=
            mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add h30' hsumm)) hCv0
        _ = Cv * (CW + 4 * B₀) * P1 * g := by ring
  have he6 := sbs_e6 hc hγ hq.2 hmγ ((sbs_wNorm_U hc hU1 z).trans hzU')
    ((sbs_wNorm_U hc hU1 zh).trans hzhU') (hFB4 ξ')
  have hcore := sbs_inj_core hH hγ hp ξ' v v4' hv hv4 d hd_def z hz hR1 hK10
    (by positivity : 0 ≤ Cv * (CW + 4 * B₀) * P1 * g)
    (by positivity : 0 ≤ CH ^ 2 * Real.sqrt γ / (1 - q₀)) hK1b he1 he2 hCPb he4 he5 he6
  -- back to `ξ`
  have hzt : z = fun x => (t : ℂ) * probeZ d ξ x := sbs_probeZ_smul d t ξ
  have hfun : (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
      (probeZ (stateData' H0 E γ p') ξ') /
      sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2 : ℝ) : ℂ)) =
      fun p' => ((probeF (stateData' H0 E γ p') (v p'.2) (probeZ (stateData' H0 E γ p') ξ) /
        sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ) := by
    funext p'
    have h := sbs_ratio_smul (stateData' H0 E γ p') (v p'.2) ht.ne' 1
      (probeZ (stateData' H0 E γ p') ξ)
    simp only [one_mul] at h
    rw [hξ', sbs_probeZ_smul, h]
  rw [hfun] at hcore
  have hFz : probeF d (v p.2) z = probeF d (v p.2) (probeZ d ξ) / sqSum (probeZ d ξ) ^ 2 := by
    rw [hzt, sbs_probeF_smul, ht4, one_div_mul_eq_div]
  have hPz : ∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) *
      ∑ y, d.P x y * (‖z y‖ ^ 2 / d.mass y) =
      (∑ x, d.mass x * v p.2 x ^ 4 * (‖probeZ d ξ x‖ ^ 2 / d.mass x) *
        ∑ y, d.P x y * (‖probeZ d ξ y‖ ^ 2 / d.mass y)) / sqSum (probeZ d ξ) ^ 2 := by
    rw [hzt, sbs_Pm_smul, ht4, one_div_mul_eq_div]
  rw [hFz, hPz] at hcore
  refine hcore.trans ?_
  rw [sbs_rpow_two (zero_le_one.trans (hA1 p.2)), ← hP1]
  -- the remainder
  have hsCW : Real.sqrt CW ^ 2 = CW := Real.sq_sqrt hCW0.le
  set X := P1 * g with hX
  set Y := P1 ^ 2 * γ with hY
  have hX0 : 0 ≤ X := mul_nonneg hP10 hg0
  have hY0 : 0 ≤ Y := mul_nonneg (sq_nonneg _) hγ.le
  have hgX : g ≤ X := le_mul_of_one_le_left hg0 hP11
  have hg2Y : γ ≤ Y := le_mul_of_one_le_left hγ.le (one_le_pow₀ hP11)
  have hPgY : P1 * γ ≤ Y := by
    rw [hY]
    exact mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left hP10 hP11) hγ.le
  have hT1 : 4 * K1 ^ 3 * (Cv * CW * P1 * g) +
      12 * Real.sqrt CP * K1 * (Cv * (Real.sqrt CW * P1 * g)) =
      (4 * K1 ^ 3 * Cv * CW + 12 * Real.sqrt CP * K1 * Cv * Real.sqrt CW) * X := by
    rw [hX]; ring
  have hT3 : 6 * K1 ^ 2 * (Cv * (Real.sqrt CW * P1 * g)) ^ 2 =
      6 * K1 ^ 2 * Cv ^ 2 * CW * Y := by
    rw [hY, ← hg2]
    linear_combination (6 * K1 ^ 2 * Cv ^ 2 * P1 ^ 2 * g ^ 2) * hsCW
  have hT4 : 2 * K1 ^ 4 * (Cf * g) ≤ 2 * K1 ^ 4 * Cf * X := by
    have := mul_le_mul_of_nonneg_left hgX (by positivity : 0 ≤ 2 * K1 ^ 4 * Cf)
    linarith
  have hT5 : 2 * (4 * K1 ^ 3 * (Cv * (CW + 4 * B₀) * P1 * g)) * (CH ^ 2 * g / (1 - q₀)) ≤
      8 * K1 ^ 3 * Cv * (CW + 4 * B₀) * CH ^ 2 / (1 - q₀) * Y := by
    have e : 2 * (4 * K1 ^ 3 * (Cv * (CW + 4 * B₀) * P1 * g)) * (CH ^ 2 * g / (1 - q₀)) =
        8 * K1 ^ 3 * Cv * (CW + 4 * B₀) * CH ^ 2 / (1 - q₀) * (P1 * γ) := by
      rw [← hg2]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hPgY (by positivity)
  have hT6 : 3 * K1 ^ 4 * (CH ^ 2 * g / (1 - q₀)) ^ 2 ≤ 3 * K1 ^ 4 * CH ^ 4 / (1 - q₀) ^ 2 * Y := by
    have e : 3 * K1 ^ 4 * (CH ^ 2 * g / (1 - q₀)) ^ 2 = 3 * K1 ^ 4 * CH ^ 4 / (1 - q₀) ^ 2 * γ := by
      rw [← hg2, div_pow, mul_pow, ← pow_mul]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hg2Y (by positivity)
  have hE : 4 * K1 ^ 3 * (Cv * CW * P1 * g) +
      12 * Real.sqrt CP * K1 * (Cv * (Real.sqrt CW * P1 * g)) +
      6 * K1 ^ 2 * (Cv * (Real.sqrt CW * P1 * g)) ^ 2 + 2 * K1 ^ 4 * (Cf * g) +
      2 * (4 * K1 ^ 3 * (Cv * (CW + 4 * B₀) * P1 * g)) * (CH ^ 2 * g / (1 - q₀)) +
      3 * K1 ^ 4 * (CH ^ 2 * g / (1 - q₀)) ^ 2 ≤ (1 + c1 + c2) * (X + Y) := by
    have h1 : c1 * X ≤ c1 * (X + Y) := mul_le_mul_of_nonneg_left (by linarith) hc10
    have h2 : c2 * Y ≤ c2 * (X + Y) := mul_le_mul_of_nonneg_left (by linarith) hc20
    have e1 : c1 * X = (4 * K1 ^ 3 * Cv * CW + 12 * Real.sqrt CP * K1 * Cv * Real.sqrt CW) * X +
        2 * K1 ^ 4 * Cf * X := by rw [hc1]; ring
    have e2 : c2 * Y = 6 * K1 ^ 2 * Cv ^ 2 * CW * Y +
        8 * K1 ^ 3 * Cv * (CW + 4 * B₀) * CH ^ 2 / (1 - q₀) * Y +
        3 * K1 ^ 4 * CH ^ 4 / (1 - q₀) ^ 2 * Y := by rw [hc2]; ring
    linarith
  rw [← hg]
  linarith [mul_div_assoc (6 : ℝ) (∑ x, d.mass x * v p.2 x ^ 4 * (‖probeZ d ξ x‖ ^ 2 / d.mass x) *
    ∑ y, d.P x y * (‖probeZ d ξ y‖ ^ 2 / d.mass y)) (sqSum (probeZ d ξ) ^ 2)]

/-- The distance `ρ_{xB}` of a state depends on the time only. -/
private theorem sbs_rhoSet_time {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
    (E γ : ℝ) (p : (Site l → ℝ) × ℝ) (Z : Site l → ℝ) (B : Finset (Site l)) :
    rhoSet (stateData' H0 E γ (Z, p.2)) B = rhoSet (stateData' H0 E γ p) B := by
  have h : ∀ q : (Site l → ℝ) × ℝ, (stateData' H0 E γ q).h = remVar γ q.2 / (1 / γ) := fun _ => rfl
  have hr : (stateData' H0 E γ (Z, p.2)).rho = (stateData' H0 E γ p).rho := by
    funext a b
    simp only [RespData.rho, h]
  funext x
  simp only [rhoSet, hr]

/-- (7.15) for the base `H₀ + diag Z` with `𝒜` bound after the schedule:
`B₀` from the fixed data, `C_*`, `A_min` after `k, δ, λ_op`, before `𝒜` and `H₀`. -/
theorem probe_bracket'' (q₀ KJ K60 KV KI CH H κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cst Amin₀ : ℝ, 0 < Cst ∧ ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ, ∀ (l : ℕ) [NeZero l]
        (H0 : Matrix (Site l) (Site l) ℂ)
        (E γ f : ℝ) (p : (Site l → ℝ) × ℝ) (G : Spatial.CellGrid l) (B : Finset (Site l))
        (ξ : Site l → ℂ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 →
      (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      0 < sqSum (probeZ (stateData' H0 E γ p) ξ) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZ (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZhat (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      ∑ j, ‖noiseCoef γ (fun p' => ((ratioY0 (stateData' H0 E γ p') H
          (Real.exp ((p'.2 - f) / 4)) B (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j‖ ^ 2 ≤
        Cst * sc.A p.2 ^ (4 + 60 * dExp / k) * γ ∧
      ∀ m ∈ sc.orders, ∑ j, ‖noiseCoef γ (fun p' => ((ratioYm (stateData' H0 E γ p')
          (Real.exp ((p'.2 - f) / 4)) (sc.dw m p'.2) m B
            (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j‖ ^ 2 ≤
        100 * B₀ ^ 2 * sc.Lfun p.2 ^ 2 * γ := by
  obtain ⟨BW, hBW1, hW⟩ := probe_weightedOutput q₀ KJ K60 KV (2 * CH) κm κp C₀ hq hκ
  obtain ⟨Cf, -, hFB⟩ := probe_feedback q₀ (max KJ 1) K60 KV hq (le_max_right _ _)
  have h1q : 0 < 1 - q₀ := by linarith [hq.2]
  obtain ⟨CH', hCH'⟩ : ∃ x : ℝ, x = max CH 0 := ⟨_, rfl⟩
  have hCH'0 : 0 ≤ CH' := hCH' ▸ le_max_right _ _
  have hB1 : 1 ≤ (1 + CH' ^ 3) * BW := by
    have := pow_nonneg hCH'0 3
    nlinarith
  refine ⟨(1 + CH' ^ 3) * BW, hB1, ?_⟩
  intro k δ lamOp hk hδ hl0 hl1
  obtain ⟨CW, AW, hCW0, hW'⟩ := hW k δ lamOp hk hδ hl0 hl1
  obtain ⟨K0, hK0⟩ : ∃ x : ℝ, x = (8 * CH' ^ 3 * CW + 4 * CH' ^ 6 / (1 - q₀)) / |H| := ⟨_, rfl⟩
  refine ⟨K0 ^ 2 + 1, max AW (CH' ^ 6 / ((1 - q₀) * lamOp)), by positivity, ?_⟩
  intro sc Amin hvS hsk hsl hAmin Ac l _ H0 E γ f p G B ξ hH hγ hp hpf hRG hJ60 hcomp hMB hBne hdiam
    hR hzU hzhU
  obtain ⟨hm, hβ, hy, hc, -, -, -, hcm⟩ := sbs_state hH hγ hp
  obtain ⟨-, -, hdw, -, hA1, -, -⟩ := sbs_sched hvS
  have hAmA : ∀ s, Amin ≤ sc.A s := hvS.2.2.2.2.2.2.2.2.2.2.1
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m p.2 := fun m hm => (hdw m hm p.2).le
  set d := stateData' H0 E γ p with hd_def
  have hmγ : d.m = 1 / γ := rfl
  have hsm : 1 / Real.sqrt d.m = Real.sqrt γ := by rw [hmγ]; exact sbs_sqrt_m hγ
  set g := Real.sqrt γ with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = γ := Real.sq_sqrt hγ.le
  set U := Uw sc d p.2 f B with hU
  have hU1 : ∀ x, 1 ≤ U x := sbs_U_one sc d p.2 f B hd
  have hU0 : ∀ x, 0 ≤ U x := fun x => zero_le_one.trans (hU1 x)
  have hCH0 : 0 ≤ CH := by
    have h1 := (sbs_wNorm_nonneg hc _).trans hzU
    have h2 := Real.sqrt_pos.mpr hR
    by_contra hneg
    nlinarith
  obtain rfl : CH = CH' := (hCH'.trans (max_eq_left hCH0)).symm
  -- normalization `R = 1`
  obtain ⟨ht, -, hR1, hzU', hzhU'⟩ := sbs_scale d hc ξ hR U hzU hzhU
  set t := (Real.sqrt (sqSum (probeZ d ξ)))⁻¹ with ht_def
  set ξ' : Site l → ℂ := fun x => (t : ℂ) * ξ x with hξ'
  set z := probeZ d ξ' with hz
  set zh := probeZhat d ξ' with hzh
  -- (7.13) and (7.8)
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, EtaBound sc d p.2 η :=
    ⟨fun m => Classical.choose (sbs_L2c_exists hc
      (of fun a b => (((sc.dw m p.2 * d.rho a b) ^ m * d.P a b : ℝ) : ℂ))),
      fun m _ => Classical.choose_spec (sbs_L2c_exists hc _)⟩
  obtain ⟨-, -, hO3⟩ := hW' sc Amin hvS hsk hsl ((le_max_left _ _).trans hAmin) l (respHam' H0 p.1)
    E p.2 f d G B ξ' η (sb_herm hH _) (sb_real hH _) hβ hm hpf (sb_root hH hγ hp).1
    rfl hRG.1 hRG.2.1
    hJ60 hRG.2.2.2.2.1 hcomp hMB hη hBne hdiam hR1 (by linarith)
  obtain ⟨-, -, -, hFB4⟩ := hFB l (respHam' H0 p.1) E d (sb_herm hH _) (sb_real hH _) hβ hm
    (sb_root hH hγ hp).1 rfl hRG.1 (hRG.2.1.trans (le_max_left _ _)) hJ60 hRG.2.2.2.2.1
  have he6 := sbs_e6 hc hγ hq.2 hmγ ((sbs_wNorm_U hc hU1 z).trans hzU')
    ((sbs_wNorm_U hc hU1 zh).trans hzhU') (hFB4 ξ')
  have he0 : 0 ≤ CH ^ 2 * g / (1 - q₀) := div_nonneg (mul_nonneg (sq_nonneg _) hg0) h1q.le
  have hCH3 : 0 ≤ 4 * CH ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hCH0 3)
  -- `F_w ≤ C_H⁴` and the bracket of `F_w` for `|w| ≤ U`
  have hFle : ∀ w : Site l → ℝ, (∀ x, |w x| ≤ U x) → probeF d w z ≤ CH ^ 4 := fun w hw => by
    rw [sbs_F_eq d hc]
    have h1 := sbs_wt_le hc zero_le_one hU0 (fun x => by rw [one_mul]; exact hw x) z
    rw [one_mul] at h1
    exact pow_le_pow_left₀ (sbs_wNorm_nonneg hc _) (h1.trans hzU') 4
  have hXb : ∀ w b : Site l → ℝ, (∀ x, |w x| ≤ U x) → (∀ x, 0 ≤ b x) → (∀ x, |w x| ≤ b x) →
      ∀ θ : Site l → ℝ, ‖∑ j, (θ j : ℂ) * noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') w
        (probeZ (stateData' H0 E γ p') ξ') : ℝ) : ℂ)) p j‖ ≤ 4 * CH ^ 3 * wNorm 4 d.mass (fun x =>
          (b x : ℂ) * (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) :=
    fun w b hwU hb hwb θ => by
      refine (sbc_FvBracket hH hγ hp ξ' w d hd_def z hz θ).trans ?_
      have hF0 : 0 ≤ probeF d w z := by rw [sbs_F_eq d hc]; positivity
      have h34 := sbs_F34 hF0 hCH0 (hFle w hwU)
      have hN := sbs_wt_le hc zero_le_one hb (fun x => by rw [one_mul]; exact hwb x)
        (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y)
      rw [one_mul] at hN
      exact mul_le_mul (mul_le_mul_of_nonneg_left h34 (by norm_num)) hN
        (sbs_wNorm_nonneg hc _) hCH3
  set α := Real.exp ((p.2 - f) / 4) with hα
  have hα0 : 0 ≤ α := (Real.exp_pos _).le
  have hρ := sbs_rhoSet_nonneg d B
  set w30 : Site l → ℝ := fun x => (α * rhoSet d B x) ^ 30 with hw30
  have hw300 : ∀ x, 0 ≤ w30 x := fun x => pow_nonneg (mul_nonneg hα0 (hρ x)) _
  have hS0 : ∀ x, 0 ≤ ∑ m ∈ sc.orders, (sc.dw m p.2 * α * rhoSet d B x) ^ m := fun x =>
    Finset.sum_nonneg fun m hm => pow_nonneg (mul_nonneg (mul_nonneg (hd m hm) hα0) (hρ x)) _
  have hUe : ∀ x, U x = 1 + w30 x + ∑ m ∈ sc.orders, (sc.dw m p.2 * α * rhoSet d B x) ^ m :=
    fun x => rfl
  refine ⟨?_, fun m hmo => ?_⟩
  · -- the row of `Y₀`
    set P := sc.A p.2 ^ (2 + 30 * dExp / k) with hP
    have hP1 : 1 ≤ P := Real.one_le_rpow (hA1 p.2) (by simp only [dExp]; positivity)
    have hb0 : ∀ x, 0 ≤ 1 + w30 x := fun x => by linarith [hw300 x]
    have hO : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → wNorm 4 d.mass (fun x =>
        ((1 + w30 x : ℝ) : ℂ) * (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤
          CW * P * g := fun θ hθ => by
      have h := (hO3 θ hθ).2
      rw [div_eq_mul_one_div, hsm] at h
      exact h
    have hX1 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * noiseCoef γ
        (fun p' => ((probeF (stateData' H0 E γ p') (fun _ => 1) (probeZ (stateData' H0 E γ p') ξ') :
          ℝ) : ℂ)) p j‖ ≤ 4 * CH ^ 3 * (CW * P * g) := fun θ hθ =>
      (hXb (fun _ => 1) (fun x => 1 + w30 x) (fun x => by rw [abs_one]; exact hU1 x) hb0
        (fun x => by rw [abs_one]; linarith [hw300 x]) θ).trans
        (mul_le_mul_of_nonneg_left (hO θ hθ) hCH3)
    have hX2 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * noiseCoef γ
        (fun p' => ((probeF (stateData' H0 E γ p') w30 (probeZ (stateData' H0 E γ p') ξ') :
          ℝ) : ℂ)) p j‖ ≤ 4 * CH ^ 3 * (CW * P * g) := fun θ hθ =>
      (hXb w30 (fun x => 1 + w30 x) (fun x => by
          rw [abs_of_nonneg (hw300 x), hUe x]; linarith [hS0 x]) hb0
        (fun x => by rw [abs_of_nonneg (hw300 x)]; linarith) θ).trans
        (mul_le_mul_of_nonneg_left (hO θ hθ) hCH3)
    have hN : probeF d (fun _ => 1) z + probeF d w30 z ≤ 2 * CH ^ 4 := by
      have h1 := hFle (fun _ => 1) fun x => by rw [abs_one]; exact hU1 x
      have h2 := hFle w30 fun x => by
        rw [abs_of_nonneg (hw300 x), hUe x]; linarith [hS0 x]
      linarith
    have hbr := sbs_br_core hH hγ hp ξ' hR1 H (fun _ => 1) w30 he0 hX1 hX2 hN he6
    have hcong : ∀ j, noiseCoef γ (fun p' => ((ratioY0 (stateData' H0 E γ p') H
        (Real.exp ((p'.2 - f) / 4)) B (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j =
        noiseCoef γ (fun p' => (((probeF (stateData' H0 E γ p') (fun _ => 1)
          (probeZ (stateData' H0 E γ p') ξ') + probeF (stateData' H0 E γ p') w30
            (probeZ (stateData' H0 E γ p') ξ')) /
              (H * sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2) :
              ℝ) : ℂ)) p j := fun j =>
      sbs_noise_congr γ (fun Z => by
        rw [hξ', sbs_ratio2_smul _ _ _ ht.ne']
        simp only [ratioY0, hw30, hα, hd_def, sbs_rhoSet_time]) j
    refine (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [hcong j])).trans (hbr.trans ?_)
    set M := 8 * CH ^ 3 * CW + 4 * CH ^ 6 / (1 - q₀) with hM
    have hc6 : 0 ≤ 4 * CH ^ 6 / (1 - q₀) := div_nonneg (by positivity) h1q.le
    have hnum0 : 0 ≤ 4 * CH ^ 3 * (CW * P * g) + 4 * CH ^ 3 * (CW * P * g) +
        2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀)) := by
      have : 0 ≤ CW * P * g := mul_nonneg (mul_nonneg hCW0.le (zero_le_one.trans hP1)) hg0
      have : 0 ≤ 2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀)) :=
        mul_nonneg (by positivity) he0
      nlinarith
    have hnum : 4 * CH ^ 3 * (CW * P * g) + 4 * CH ^ 3 * (CW * P * g) +
        2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀)) ≤ M * P * g := by
      have e1 : 4 * CH ^ 3 * (CW * P * g) + 4 * CH ^ 3 * (CW * P * g) +
          2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀)) =
          8 * CH ^ 3 * CW * P * g + 4 * CH ^ 6 / (1 - q₀) * g := by ring
      have e2 : M * P * g = 8 * CH ^ 3 * CW * P * g + 4 * CH ^ 6 / (1 - q₀) * P * g := by
        rw [hM]; ring
      have key : 4 * CH ^ 6 / (1 - q₀) * g ≤ 4 * CH ^ 6 / (1 - q₀) * P * g :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc6 hP1) hg0
      rw [e1, e2]
      linarith
    have hsq := pow_le_pow_left₀ (div_nonneg hnum0 (abs_nonneg H))
      (div_le_div_of_nonneg_right hnum (abs_nonneg H)) 2
    have hP2 : P ^ 2 = sc.A p.2 ^ (4 + 60 * dExp / k) := by
      rw [hP, ← sbs_rpow_two (zero_le_one.trans (hA1 p.2))]
      congr 1
      ring
    have hPγ : 0 ≤ P ^ 2 * γ := mul_nonneg (sq_nonneg _) hγ.le
    calc _ ≤ (M * P * g / |H|) ^ 2 := hsq
      _ = K0 ^ 2 * (P ^ 2 * γ) := by rw [hK0, ← hg2]; ring
      _ ≤ (K0 ^ 2 + 1) * (P ^ 2 * γ) := mul_le_mul_of_nonneg_right (by linarith) hPγ
      _ = (K0 ^ 2 + 1) * sc.A p.2 ^ (4 + 60 * dExp / k) * γ := by rw [← hP2]; ring
  · -- the row of `Y_m`
    set wm : Site l → ℝ := fun x => (sc.dw m p.2 * α * rhoSet d B x) ^ m with hwm
    have hwm0 : ∀ x, 0 ≤ wm x := fun x =>
      pow_nonneg (mul_nonneg (mul_nonneg (hd m hmo) hα0) (hρ x)) _
    have hwmU : ∀ x, |wm x| ≤ U x := fun x => by
      rw [abs_of_nonneg (hwm0 x), hUe x]
      have := Finset.single_le_sum (f := fun m => (sc.dw m p.2 * α * rhoSet d B x) ^ m)
        (fun m hm => pow_nonneg (mul_nonneg (mul_nonneg (hd m hm) hα0) (hρ x)) _) hmo
      linarith [hw300 x]
    set L := sc.Lfun p.2 with hL
    have hXm : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * noiseCoef γ
        (fun p' => ((probeF (stateData' H0 E γ p') wm (probeZ (stateData' H0 E γ p') ξ') :
          ℝ) : ℂ)) p j‖ ≤ 4 * CH ^ 3 * (2 * BW * L * g) :=
      fun θ hθ => by
        have h := (hO3 θ hθ).1 m hmo
        rw [div_eq_mul_one_div, hsm] at h
        exact (hXb wm wm hwmU hwm0 (fun x => le_of_eq (abs_of_nonneg (hwm0 x))) θ).trans
          (mul_le_mul_of_nonneg_left h hCH3)
    have hNm : probeF d wm z + probeF d wm z ≤ 2 * CH ^ 4 := by linarith [hFle wm hwmU]
    have hbr := sbs_br_core hH hγ hp ξ' hR1 2 wm wm he0 hXm hXm hNm he6
    have hcong : ∀ j, noiseCoef γ (fun p' => ((ratioYm (stateData' H0 E γ p')
        (Real.exp ((p'.2 - f) / 4)) (sc.dw m p'.2) m B (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ))
          p j =
        noiseCoef γ (fun p' => (((probeF (stateData' H0 E γ p') wm
          (probeZ (stateData' H0 E γ p') ξ') +
          probeF (stateData' H0 E γ p') wm (probeZ (stateData' H0 E γ p') ξ')) /
            (2 * sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2) : ℝ) : ℂ)) p j := fun j =>
      sbs_noise_congr γ (fun Z => by
        rw [hξ', sbs_ratio2_smul _ _ _ ht.ne', ← two_mul, mul_div_mul_left _ _ two_ne_zero]
        simp only [ratioYm, hwm, hα, hd_def, sbs_rhoSet_time]) j
    refine (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [hcong j])).trans (hbr.trans ?_)
    -- `C_H⁶/(1 − q₀) ≤ L` from the floor `A_min₀`
    have hthr : CH ^ 6 / ((1 - q₀) * lamOp) ≤ sc.A p.2 :=
      (le_max_right _ _).trans (hAmin.trans (hAmA p.2))
    have hLA : lamOp * sc.A p.2 ≤ L := by
      rw [hL, Schedule.Lfun, hsl]
      exact mul_le_mul_of_nonneg_left (sbs_Apow (hA1 p.2) hk).2.2 hl0.le
    have hCL : CH ^ 6 / (1 - q₀) ≤ L := by
      have e : lamOp * (CH ^ 6 / ((1 - q₀) * lamOp)) = CH ^ 6 / (1 - q₀) := by
        field_simp
      rw [← e]
      exact (mul_le_mul_of_nonneg_left hthr hl0.le).trans hLA
    have hc6 : 0 ≤ CH ^ 6 / (1 - q₀) := div_nonneg (by positivity) h1q.le
    have hL0 : 0 ≤ L := hc6.trans hCL
    set B₀ := (1 + CH ^ 3) * BW with hB₀
    have hBL : L ≤ B₀ * L := le_mul_of_one_le_left hL0 hB1
    have h3 : CH ^ 3 * BW ≤ B₀ := by
      rw [hB₀]; nlinarith
    have hLg : 0 ≤ L * g := mul_nonneg hL0 hg0
    have hnum0 : 0 ≤ (4 * CH ^ 3 * (2 * BW * L * g) + 4 * CH ^ 3 * (2 * BW * L * g) +
        2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀))) / |(2 : ℝ)| := by
      have : 0 ≤ 4 * CH ^ 3 * (2 * BW * L * g) :=
        mul_nonneg hCH3 (mul_nonneg (mul_nonneg (by linarith) hL0) hg0)
      have : 0 ≤ 2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀)) := mul_nonneg (by positivity) he0
      positivity
    have hnum : (4 * CH ^ 3 * (2 * BW * L * g) + 4 * CH ^ 3 * (2 * BW * L * g) +
        2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀))) / |(2 : ℝ)| ≤ 10 * B₀ * L * g := by
      have e1 : (4 * CH ^ 3 * (2 * BW * L * g) + 4 * CH ^ 3 * (2 * BW * L * g) +
          2 * (2 * CH ^ 4) * (CH ^ 2 * g / (1 - q₀))) / |(2 : ℝ)| =
          8 * (CH ^ 3 * BW) * (L * g) + 2 * (CH ^ 6 / (1 - q₀)) * g := by
        rw [abs_two]; ring
      have k1 : 8 * (CH ^ 3 * BW) * (L * g) ≤ 8 * B₀ * (L * g) :=
        mul_le_mul_of_nonneg_right (by linarith) hLg
      have k2 : 2 * (CH ^ 6 / (1 - q₀)) * g ≤ 2 * (B₀ * L) * g :=
        mul_le_mul_of_nonneg_right (by linarith) hg0
      rw [e1]
      linarith
    calc _ ≤ (10 * B₀ * L * g) ^ 2 := pow_le_pow_left₀ hnum0 hnum 2
      _ = 100 * B₀ ^ 2 * L ^ 2 * γ := by rw [← hg2]; ring

/-- The bracket rate of `Y(v) = F_v/R²` for a multiplier `0 ≤ v ≤ C_vU` (proof of (7.15)
 with (7.13)) with `𝒜` bound after the schedule. -/
theorem probe_bracketV'' (q₀ KJ K60 KV KI CH Cv κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cst Amin₀ : ℝ, 0 < Cst ∧
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → sc.lamOp = lamOp →
      Amin₀ ≤ Amin → ∀ Ac : ℝ,
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ f : ℝ)
        (p : (Site l → ℝ) × ℝ) (G : Spatial.CellGrid l) (B : Finset (Site l))
        (ξ : Site l → ℂ) (v : Site l → ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 → (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      (∀ x, 0 ≤ v x ∧ v x ≤ Cv * Uw sc (stateData' H0 E γ p) p.2 f B x) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZ (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZhat (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      0 < sqSum (probeZ (stateData' H0 E γ p) ξ) →
      ∑ j, ‖noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') v
          (probeZ (stateData' H0 E γ p') ξ) /
          sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p j‖ ^ 2 ≤
        Cst * sc.A p.2 ^ (2 * (2 + dExp)) * γ := by
  obtain ⟨B₀, hB₀1, hW⟩ := probe_weightedOutput q₀ KJ K60 KV (2 * CH) κm κp C₀ hq hκ
  obtain ⟨Cf, -, hFB⟩ := probe_feedback q₀ KJ K60 KV hq hKJ
  intro k δ lamOp hk hδ hl0 hl1
  obtain ⟨CW, AW, hCW0, hW'⟩ := hW k δ lamOp hk hδ hl0 hl1
  have h1q : 0 < 1 - q₀ := by linarith [hq.2]
  obtain ⟨Cv', hCv'⟩ : ∃ x : ℝ, x = max Cv 0 := ⟨_, rfl⟩
  obtain ⟨CH', hCH'⟩ : ∃ x : ℝ, x = max CH 0 := ⟨_, rfl⟩
  have hCv'0 : 0 ≤ Cv' := hCv' ▸ le_max_right _ _
  have hCH'0 : 0 ≤ CH' := hCH' ▸ le_max_right _ _
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 4 * (Cv' * CH') ^ 3 * (Cv' * (CW + 4 * B₀)) +
    2 * (Cv' * CH') ^ 4 * (CH' ^ 2 / (1 - q₀)) := ⟨_, rfl⟩
  refine ⟨K ^ 2 + 1, AW, by positivity, ?_⟩
  intro sc Amin hvS hsk hsl hAmin Ac l _ H0 E γ f p G B ξ v hH hγ hp hpf hRG hJ60 hcomp hMB hBne
    hdiam hvU hzU hzhU hR
  obtain ⟨hm, hβ, hy, hc, -, -, -, hcm⟩ := sbs_state hH hγ hp
  obtain ⟨-, hcard, hdw, -, hA1, -, -⟩ := sbs_sched hvS
  have hd : ∀ m ∈ sc.orders, 0 ≤ sc.dw m p.2 := fun m hm => (hdw m hm p.2).le
  set d := stateData' H0 E γ p with hd_def
  have hmγ : d.m = 1 / γ := rfl
  have hsm : 1 / Real.sqrt d.m = Real.sqrt γ := by rw [hmγ]; exact sbs_sqrt_m hγ
  set g := Real.sqrt γ with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = γ := Real.sq_sqrt hγ.le
  set U := Uw sc d p.2 f B with hU
  have hU1 : ∀ x, 1 ≤ U x := sbs_U_one sc d p.2 f B hd
  have hU0 : ∀ x, 0 ≤ U x := fun x => zero_le_one.trans (hU1 x)
  -- the signs of `C_v`, `C_H`
  have hCv0 : 0 ≤ Cv := by
    obtain ⟨h1, h2⟩ := hvU 0
    by_contra hneg
    nlinarith [hU1 0]
  have hCH0 : 0 ≤ CH := by
    have h1 := (sbs_wNorm_nonneg hc _).trans hzU
    have h2 := Real.sqrt_pos.mpr hR
    by_contra hneg
    nlinarith
  obtain rfl : Cv = Cv' := (hCv'.trans (max_eq_left hCv0)).symm
  obtain rfl : CH = CH' := (hCH'.trans (max_eq_left hCH0)).symm
  -- normalization `R = 1`
  obtain ⟨ht, -, hR1, hzU', hzhU'⟩ := sbs_scale d hc ξ hR U hzU hzhU
  set t := (Real.sqrt (sqSum (probeZ d ξ)))⁻¹ with ht_def
  set ξ' : Site l → ℂ := fun x => (t : ℂ) * ξ x with hξ'
  set z := probeZ d ξ' with hz
  set zh := probeZhat d ξ' with hzh
  -- (7.13) and (7.8)
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, EtaBound sc d p.2 η :=
    ⟨fun m => Classical.choose (sbs_L2c_exists hc
      (of fun a b => (((sc.dw m p.2 * d.rho a b) ^ m * d.P a b : ℝ) : ℂ))),
      fun m _ => Classical.choose_spec (sbs_L2c_exists hc _)⟩
  obtain ⟨-, -, hO3⟩ := hW' sc Amin hvS hsk hsl hAmin l (respHam' H0 p.1) E p.2 f d G B ξ' η
    (sb_herm hH _) (sb_real hH _) hβ hm hpf (sb_root hH hγ hp).1 rfl hRG.1 hRG.2.1 hJ60
    hRG.2.2.2.2.1 hcomp hMB hη hBne hdiam hR1 (by linarith)
  obtain ⟨-, -, -, hFB4⟩ := hFB l (respHam' H0 p.1) E d (sb_herm hH _) (sb_real hH _) hβ hm
    (sb_root hH hγ hp).1 rfl hRG.1 hRG.2.1 hJ60 hRG.2.2.2.2.1
  have he6 := sbs_e6 hc hγ hq.2 hmγ ((sbs_wNorm_U hc hU1 z).trans hzU')
    ((sbs_wNorm_U hc hU1 zh).trans hzhU') (hFB4 ξ')
  have he0 : 0 ≤ CH ^ 2 * g / (1 - q₀) := div_nonneg (mul_nonneg (sq_nonneg _) hg0) h1q.le
  set P1 := sc.A p.2 ^ (2 + dExp) with hP1
  obtain ⟨hA30, hP11, -⟩ := sbs_Apow (hA1 p.2) hk
  have hP10 : 0 ≤ P1 := zero_le_one.trans hP11
  have hvle : ∀ x, |v x| ≤ Cv * U x := fun x => by
    rw [abs_of_nonneg (hvU x).1]; exact (hvU x).2
  -- `F_v ≤ (C_vC_H)⁴`
  set K1 := Cv * CH with hK1
  have hK10 : 0 ≤ K1 := mul_nonneg hCv0 hCH0
  have hK1b : wNorm 4 d.mass (fun x => (v x : ℂ) * z x) ≤ K1 := by
    refine (sbs_wt_le hc hCv0 hU0 hvle z).trans ?_
    exact mul_le_mul_of_nonneg_left hzU' hCv0
  have hF0 : 0 ≤ probeF d v z := by rw [sbs_F_eq d hc]; positivity
  have hFK : probeF d v z ≤ K1 ^ 4 := by
    rw [sbs_F_eq d hc]
    exact pow_le_pow_left₀ (sbs_wNorm_nonneg hc _) hK1b 4
  -- `‖vCg_θ‖₄ ≤ C_v(C_W + 4B₀)A^{2+d}√γ`
  have he5 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → wNorm 4 d.mass (fun x => (v x : ℂ) *
      (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤ Cv * (CW + 4 * B₀) * P1 * g :=
    fun θ hθ => by
      obtain ⟨h3m, h30⟩ := hO3 θ hθ
      refine (sbs_wt_le hc hCv0 hU0 hvle _).trans ?_
      have hsplit := sbs_Usplit sc d hc p.2 f B hd
        (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y)
      have hL : sc.Lfun p.2 ≤ P1 := by
        rw [Schedule.Lfun, hsl]
        exact mul_le_of_le_one_left hP10 hl1
      have hsumm : ∑ m ∈ sc.orders, wNorm 4 d.mass (fun x =>
          ((sc.dw m p.2 * Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ m : ℝ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤ 4 * B₀ * P1 * g := by
        refine (Finset.sum_le_sum h3m).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc2 : (sc.orders.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        have : 2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m ≤ 2 * B₀ * P1 * g := by
          rw [div_eq_mul_one_div, hsm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) hg0
        have h0 : 0 ≤ 2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m := by
          rw [div_eq_mul_one_div, hsm, Schedule.Lfun]
          have := (sbs_sched hvS).2.2.2.2.2.1
          positivity
        calc (sc.orders.card : ℝ) * (2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m)
            ≤ 2 * (2 * B₀ * sc.Lfun p.2 / Real.sqrt d.m) := mul_le_mul_of_nonneg_right hc2 h0
          _ ≤ 2 * (2 * B₀ * P1 * g) := by linarith
          _ = 4 * B₀ * P1 * g := by ring
      have h30' : wNorm 4 d.mass (fun x =>
          ((1 + (Real.exp ((p.2 - f) / 4) * rhoSet d B x) ^ 30 : ℝ) : ℂ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) ≤ CW * P1 * g := by
        refine h30.trans ?_
        rw [div_eq_mul_one_div, hsm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA30 hCW0.le) hg0
      calc Cv * wNorm 4 d.mass (fun x => (U x : ℂ) *
            (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x)
          ≤ Cv * (CW * P1 * g + 4 * B₀ * P1 * g) :=
            mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add h30' hsumm)) hCv0
        _ = Cv * (CW + 4 * B₀) * P1 * g := by ring
  -- the brackets of `F_v` and of `F_0 = 0`
  have hX1 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * noiseCoef γ
      (fun p' => ((probeF (stateData' H0 E γ p') v (probeZ (stateData' H0 E γ p') ξ') :
        ℝ) : ℂ)) p j‖ ≤ 4 * K1 ^ 3 * (Cv * (CW + 4 * B₀) * P1 * g) := fun θ hθ => by
    refine (sbc_FvBracket hH hγ hp ξ' v d hd_def z hz θ).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sbs_F34 hF0 hK10 hFK) (by norm_num))
      (he5 θ hθ) (sbs_wNorm_nonneg hc _) (by positivity)
  have hF00 : ∀ d' : RespData l, ∀ z' : Site l → ℂ, probeF d' (fun _ => 0) z' = 0 :=
    fun d' z' => by simp [probeF]
  have hX2 : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ‖∑ j, (θ j : ℂ) * noiseCoef γ
      (fun p' => ((probeF (stateData' H0 E γ p') (fun _ => 0)
        (probeZ (stateData' H0 E γ p') ξ') : ℝ) : ℂ)) p j‖ ≤ 0 := fun θ hθ => by
    refine (sbc_FvBracket hH hγ hp ξ' (fun _ => 0) d hd_def z hz θ).trans (le_of_eq ?_)
    rw [hF00, Real.zero_rpow (by norm_num)]
    ring
  have hN : probeF d v z + probeF d (fun _ => 0) z ≤ K1 ^ 4 := by
    rw [hF00, add_zero]
    exact hFK
  have hbr := sbs_br_core hH hγ hp ξ' hR1 1 v (fun _ => 0) he0 hX1 hX2 hN he6
  have hcong : ∀ j, noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') v
      (probeZ (stateData' H0 E γ p') ξ) / sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) :
        ℂ)) p j =
      noiseCoef γ (fun p' => (((probeF (stateData' H0 E γ p') v
        (probeZ (stateData' H0 E γ p') ξ') + probeF (stateData' H0 E γ p') (fun _ => 0)
          (probeZ (stateData' H0 E γ p') ξ')) /
            (1 * sqSum (probeZ (stateData' H0 E γ p') ξ') ^ 2) : ℝ) : ℂ)) p j := fun j =>
    sbs_noise_congr γ (fun Z => by
      rw [hξ', sbs_ratio2_smul _ _ _ ht.ne', hF00, add_zero, one_mul]) j
  refine (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [hcong j])).trans (hbr.trans ?_)
  -- the square
  have hnum0 : 0 ≤ 4 * K1 ^ 3 * (Cv * (CW + 4 * B₀) * P1 * g) + 0 +
      2 * K1 ^ 4 * (CH ^ 2 * g / (1 - q₀)) := by positivity
  have hnum : 4 * K1 ^ 3 * (Cv * (CW + 4 * B₀) * P1 * g) + 0 +
      2 * K1 ^ 4 * (CH ^ 2 * g / (1 - q₀)) ≤ K * P1 * g := by
    have e : K * P1 * g = 4 * K1 ^ 3 * (Cv * (CW + 4 * B₀) * P1 * g) +
        2 * K1 ^ 4 * (CH ^ 2 / (1 - q₀)) * P1 * g := by
      rw [hK]; ring
    have e2 : 2 * K1 ^ 4 * (CH ^ 2 * g / (1 - q₀)) = 2 * K1 ^ 4 * (CH ^ 2 / (1 - q₀)) * g := by
      ring
    have h6 : 0 ≤ 2 * K1 ^ 4 * (CH ^ 2 / (1 - q₀)) := by positivity
    have key : 2 * K1 ^ 4 * (CH ^ 2 / (1 - q₀)) * g ≤ 2 * K1 ^ 4 * (CH ^ 2 / (1 - q₀)) * P1 * g :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h6 hP11) hg0
    rw [e, e2]
    linarith
  rw [abs_one, div_one]
  have hP2 : P1 ^ 2 = sc.A p.2 ^ (2 * (2 + dExp)) := by
    rw [hP1, ← sbs_rpow_two (zero_le_one.trans (hA1 p.2))]
  have hPγ : 0 ≤ P1 ^ 2 * γ := mul_nonneg (sq_nonneg _) hγ.le
  calc _ ≤ (K * P1 * g) ^ 2 := pow_le_pow_left₀ hnum0 hnum 2
    _ = K ^ 2 * (P1 ^ 2 * γ) := by rw [← hg2]; ring
    _ ≤ (K ^ 2 + 1) * (P1 ^ 2 * γ) := mul_le_mul_of_nonneg_right (by linarith) hPγ
    _ = (K ^ 2 + 1) * sc.A p.2 ^ (2 * (2 + dExp)) * γ := by rw [← hP2]; ring

/-- (7.14) for the base `H₀ + diag Z` with `H₀` real symmetric, as a generator
inequality at a gapped state of the root field: for a deterministic multiplier `v(s)` with
`∂_s v⁴ ≤ −κv⁴`, the ratio `Y(v) = F_v/R²` has
`Re 𝓛Y(v) ≤ −(1 + κ)Y(v) + 6⟨v²u, v²Pu⟩_c/R² + C_*(A^{2+d}√γ + A^{2(2+d)}γ)`, `u_x = |z_x|²/c_x`,
on a comparable grid with `B` of scaled diameter at most `C₀e^{(f−s)/2}` and both orientations
`‖Uz‖₄, ‖Uẑ‖₄ ≤ C_H√R`. `C_*`, `A_min` are chosen after `k, δ, λ_op`, before `H₀`. -/
theorem probe_injection' (q₀ KJ K60 KV KI Ac CH Cv κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hKJ : 1 ≤ KJ) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cst Amin₀ : ℝ, 0 < Cst ∧
      ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k → sc.lamOp = lamOp →
      Amin₀ ≤ Amin →
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ κ f : ℝ)
        (p : (Site l → ℝ) × ℝ) (G : Spatial.CellGrid l) (B : Finset (Site l))
        (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → 0 ≤ κ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 → (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      (∀ x, 0 ≤ v p.2 x ∧ v p.2 x ≤ Cv * Uw sc (stateData' H0 E γ p) p.2 f B x) →
      (∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2) →
      (∀ x, v4' x ≤ -κ * v p.2 x ^ 4) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZ (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZhat (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      0 < sqSum (probeZ (stateData' H0 E γ p) ξ) →
      (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
          (probeZ (stateData' H0 E γ p') ξ) /
          sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) p).re ≤
        -(1 + κ) * (probeF (stateData' H0 E γ p) (v p.2) (probeZ (stateData' H0 E γ p) ξ) /
            sqSum (probeZ (stateData' H0 E γ p) ξ) ^ 2) +
          6 * (∑ x, (stateData' H0 E γ p).mass x * v p.2 x ^ 4 *
            (‖probeZ (stateData' H0 E γ p) ξ x‖ ^ 2 / (stateData' H0 E γ p).mass x) *
            ∑ y, (stateData' H0 E γ p).P x y *
              (‖probeZ (stateData' H0 E γ p) ξ y‖ ^ 2 / (stateData' H0 E γ p).mass y)) /
            sqSum (probeZ (stateData' H0 E γ p) ξ) ^ 2 +
          Cst * (sc.A p.2 ^ (2 + dExp) * Real.sqrt γ + sc.A p.2 ^ (2 * (2 + dExp)) * γ) := by
  intro k δ lamOp hk hδ hl0 hl1
  obtain ⟨Cst, Amin₀, hC, h⟩ :=
    probe_injection'' q₀ KJ K60 KV KI CH Cv κm κp C₀ hq hKJ hκ k δ lamOp hk hδ hl0 hl1
  exact ⟨Cst, Amin₀, hC, fun sc Amin h1 h2 h3 h4 => h sc Amin h1 h2 h3 h4 Ac⟩


/-- (7.15) for the base `H₀ + diag Z` with `H₀` real symmetric: bracket rates of
`Y₀` and `Y_m`, `∑_j |n_jY₀|² ≤ C_*A^{4+60d/k}/𝔪` and `∑_j |n_jY_m|² ≤ 100B₀²L²/𝔪`, on a
comparable grid with `B` of scaled diameter at most `C₀e^{(f−s)/2}` and both orientations
`‖Uz‖₄, ‖Uẑ‖₄ ≤ C_H√R`; `C_*`, `A_min` after `k, δ, λ_op`, before `H₀`. -/
theorem probe_bracket' (q₀ KJ K60 KV KI Ac CH H κm κp C₀ : ℝ) (hq : 0 ≤ q₀ ∧ q₀ < 1)
    (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ → 0 < lamOp → lamOp ≤ 1 →
    ∃ Cst Amin₀ : ℝ, 0 < Cst ∧ ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
        (E γ f : ℝ) (p : (Site l → ℝ) × ℝ) (G : Spatial.CellGrid l) (B : Finset (Site l))
        (ξ : Site l → ℂ),
      RealSym H0 → 0 < γ → p ∈ rootDomain' H0 E γ → p.2 ≤ f →
      RespGuard (stateData' H0 E γ p) q₀ KJ Ac KV KI 8 →
      (stateData' H0 E γ p).J 60 ≤ K60 →
      G.Comparable κm κp (1 / Real.sqrt (stateData' H0 E γ p).h) →
      MatrixBounds sc (stateData' H0 E γ p) p.2 G → B.Nonempty →
      (∀ a ∈ B, ∀ b ∈ B, (stateData' H0 E γ p).rho a b ≤ C₀ * Real.exp ((f - p.2) / 2)) →
      0 < sqSum (probeZ (stateData' H0 E γ p) ξ) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZ (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      wNorm 4 (stateData' H0 E γ p).mass
          (fun x => (Uw sc (stateData' H0 E γ p) p.2 f B x : ℂ) *
            probeZhat (stateData' H0 E γ p) ξ x) ≤
        CH * Real.sqrt (sqSum (probeZ (stateData' H0 E γ p) ξ)) →
      ∑ j, ‖noiseCoef γ (fun p' => ((ratioY0 (stateData' H0 E γ p') H
          (Real.exp ((p'.2 - f) / 4)) B (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j‖ ^ 2 ≤
        Cst * sc.A p.2 ^ (4 + 60 * dExp / k) * γ ∧
      ∀ m ∈ sc.orders, ∑ j, ‖noiseCoef γ (fun p' => ((ratioYm (stateData' H0 E γ p')
          (Real.exp ((p'.2 - f) / 4)) (sc.dw m p'.2) m B
            (probeZ (stateData' H0 E γ p') ξ) : ℝ) : ℂ)) p j‖ ^ 2 ≤
        100 * B₀ ^ 2 * sc.Lfun p.2 ^ 2 * γ := by
  obtain ⟨B₀, hB₀, h⟩ := probe_bracket'' q₀ KJ K60 KV KI CH H κm κp C₀ hq hκ
  refine ⟨B₀, hB₀, fun k δ lamOp hk hδ hl0 hl1 => ?_⟩
  obtain ⟨Cst, Amin₀, hC, h'⟩ := h k δ lamOp hk hδ hl0 hl1
  exact ⟨Cst, Amin₀, hC, fun sc Amin h1 h2 h3 h4 => h' sc Amin h1 h2 h3 h4 Ac⟩


end Anderson2D.Probe
