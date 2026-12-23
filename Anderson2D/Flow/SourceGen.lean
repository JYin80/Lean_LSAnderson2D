module

public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.SourceObjects
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Flow.Chain

/-!
# The generator of the source norms

The noise and drift matrices of `G'` and the generator and bracket of the source norms
`N_j`, `F_j`, `A_j` of §9.1.9 through `gen` and `noiseCoef`, and the identification of `genAt`,
`bracketAt` with them.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- `R₀ = diag √(hy)`. -/
def rootR (d : RespData l) :
    Matrix (Site l) (Site l) ℂ := diagonal fun a => ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ)

/-- The noise matrix `−G'[hyΞ_i]G'` of `G'` in the direction `i` (§9.1.9). -/
def noiseG (d : RespData l) (i : Site l) : Matrix (Site l) (Site l) ℂ := -(gPr d *
    diagonal (fun a => ((d.h * d.y a : ℝ) : ℂ) * d.ξ i a) * gPr d)

/-- The drift matrix `G'R₀V₁R₀G'` of `G'` (§9.1.9). -/
def driftG (d : RespData l) :
    Matrix (Site l) (Site l) ℂ := gPr d * rootR d * d.Vc * rootR d * gPr d

/-- The entry `(G'_jξ)_x`, either orientation, as a function of the state `p = (Z, s)`. -/
def gEnt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (x : Site l) : (Site l → ℝ) × ℝ → ℂ := fun p =>
  (gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ) x

open Filter Topology

section Calc

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `Z`-slice of a `C²` function of the state is `C²`. -/
private theorem sgen_sliceZ {F : (Site l → ℝ) × ℝ → V} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The `s`-slice of a `C²` function of the state is differentiable. -/
private theorem sgen_sliceS {F : (Site l → ℝ) × ℝ → V} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

end Calc

/-- The noise coefficients and the generator depend only on the germ at the state. -/
private theorem sgen_congr {γ : ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) :
    (∀ j, noiseCoef γ F p j = noiseCoef γ G p j) ∧ gen γ F p = gen γ G p := by
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) :=
    ((continuous_id.prodMk continuous_const).tendsto' p.1 p (by simp)).eventually h
  have hs : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) :=
    ((continuous_const.prodMk continuous_id).tendsto' p.2 p (by simp)).eventually h
  refine ⟨fun j => by simp only [noiseCoef, hZ.fderiv_eq], ?_⟩
  simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The noise coefficients and the generator of a constant vanish. -/
private theorem sgen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise coefficients and the generator commute with a real-linear map. -/
private theorem sgen_clm {γ : ℝ} (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j)) ∧
      gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  have hZ := sgen_sliceZ hF
  have hs := sgen_sliceS hF
  have hr : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = (r : ℂ) * L z := fun r z => by
    rw [← Complex.real_smul, map_smul, Complex.real_smul]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [show (fun Z => L (F (Z, p.2))) = L ∘ fun Z => F (Z, p.2) from rfl,
      fderiv_comp _ L.differentiableAt (hZ.differentiableAt (by norm_num)), L.fderiv]
    simp [hr]
  · simp only [gen]
    have h1 : deriv (fun s => L (F (p.1, s))) p.2 = L (deriv (fun s => F (p.1, s)) p.2) :=
      (L.hasFDerivAt.comp_hasDerivAt p.2 hs.hasDerivAt).deriv
    have h2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => L (F (Z, p.2))) p.1
        (fun _ => Pi.single j 1) =
        L (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1)) := fun j => by
      rw [show (fun Z => L (F (Z, p.2))) = L ∘ fun Z => F (Z, p.2) from rfl,
        L.iteratedFDeriv_comp_left hZ le_rfl]
      rfl
    rw [h1, map_add, hr, map_sum]
    simp only [h2]

/-- The noise coefficients and the generator are additive. -/
private theorem sgen_add {γ : ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j) ∧
      gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  have hFZ := sgen_sliceZ hF
  have hGZ := sgen_sliceZ hG
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [fderiv_fun_add (hFZ.differentiableAt (by norm_num)) (hGZ.differentiableAt (by norm_num))]
    rw [add_apply]
    ring
  · simp only [gen]
    rw [deriv_fun_add (sgen_sliceS hF) (sgen_sliceS hG)]
    have h2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) + G (Z, p.2)) p.1
        (fun _ => Pi.single j 1) =
        iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) +
          iteratedFDeriv ℝ 2 (fun Z => G (Z, p.2)) p.1 (fun _ => Pi.single j 1) := fun j => by
      rw [show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + fun Z => G (Z, p.2)
        from rfl, iteratedFDeriv_add_apply hFZ hGZ]
      rfl
    simp only [h2, Finset.sum_add_distrib]
    ring

/-- The noise coefficients and the generator of a finite sum. -/
private theorem sgen_sum {γ : ℝ} {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    (∀ j, noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j) ∧
      gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sgen_const γ 0 p
  | insert i s hi ih =>
    have hs : ContDiffAt ℝ 2 (fun p' => ∑ i ∈ s, F i p') p := by
      simpa using ContDiffAt.sum (fun i _ => hF i) (s := s)
    have h := sgen_add (γ := γ) (hF i) hs
    simp only [Finset.sum_insert hi]
    exact ⟨fun j => (h.1 j).trans (by rw [ih.1 j]), h.2.trans (by rw [ih.2])⟩

/-- The noise coefficients and the generator of a constant multiple. -/
private theorem sgen_cmul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  have h := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  have h0 := sgen_const γ c p
  refine ⟨fun j => by rw [h.1 j, h0.1 j]; ring, ?_⟩
  rw [h.2, h0.2]
  simp [h0.1]

/-- A function of `s` alone has no noise, and its generator is its derivative. -/
private theorem sgen_sfun (γ : ℝ) (f : ℝ → ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ i, noiseCoef γ (fun p' => f p'.2) p i = 0) ∧ gen γ (fun p' => f p'.2) p = deriv f p.2 := by
  refine ⟨fun i => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

section State

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}

/-- At a state of the domain the root field is a positive root. -/
private theorem sgen_root (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) := by
  obtain ⟨ν, q, hν⟩ := hp
  rw [(rootField_eq' hH hν hγ).2]
  exact hν.1

/-- The root field is `C²` at a state of the domain. -/
private theorem sgen_nu (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' a) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have h : ContDiffAt ℝ 2 (rootField' H0 E γ) p :=
    ((hs p hp).contDiffAt (ho.mem_nhds hp)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  exact contDiffAt_pi.1 h a

omit [NeZero l] in
/-- The pencil of a state is the base part plus a diagonal. -/
private theorem sgen_pencil (Z : Site l → ℝ) (β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

section InverseSmooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entries of the resolvent are `C²` at a state of the domain. -/
private theorem sgen_G (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * rootField' H0 E γ p' x with hw
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (sgen_nu hH hγ hp x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (sgen_root hH hγ hp).1
    rw [sgen_pencil] at this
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
    simp [D, w, A, stateG', sgen_pencil, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

/-- The entries of `G'` are `C²` at a state of the domain. -/
private theorem sgen_gp_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => gPr (stateData' H0 E γ p') a b) p := by
  have e : (fun p' => gPr (stateData' H0 E γ p') a b) =
      fun p' => ((1 / γ : ℝ) : ℂ) * stateG' H0 E γ p' a b := by
    funext p'
    simp [gPr, stateData', Matrix.smul_apply]
  rw [e]
  exact contDiffAt_const.mul (sgen_G hH hγ hp a b)

/-- Noise and drift of `y_a`: `n_i y_a = y_a Im u_i(a)`, `𝓛y_a = y_a Im v_a`. -/
private theorem sgen_y (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((stateData' H0 E γ p').y a : ℝ) : ℂ)) p ∧
    (∀ i, noiseCoef γ (fun p' => (((stateData' H0 E γ p').y a : ℝ) : ℂ)) p i =
      (((stateData' H0 E γ p).y a * ((stateData' H0 E γ p).u i a).im : ℝ) : ℂ)) ∧
    gen γ (fun p' => (((stateData' H0 E γ p').y a : ℝ) : ℂ)) p =
      (((stateData' H0 E γ p).y a * ((stateData' H0 E γ p).v a).im : ℝ) : ℂ) := by
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM with hL
  have hν := sgen_nu hH hγ hp a
  have e : (fun p' => (((stateData' H0 E γ p').y a : ℝ) : ℂ)) =
      fun p' => L (rootField' H0 E γ p' a) := rfl
  have hc := sgen_clm (γ := γ) L hν
  rw [e]
  refine ⟨L.contDiff.contDiffAt.comp p hν, fun i => ?_, ?_⟩
  · rw [hc.1 i, (rootField_response' hH hγ hp i a).1]
    simp [L]
  · rw [hc.2, (rootField_response' hH hγ hp a a).2]
    simp [L]

/-- `h = γ²e^{−s}`: no noise and `𝓛h = −h`. -/
private theorem sgen_h (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' => (((stateData' H0 E γ p').h : ℝ) : ℂ)) p ∧
    (∀ i, noiseCoef γ (fun p' => (((stateData' H0 E γ p').h : ℝ) : ℂ)) p i = 0) ∧
    gen γ (fun p' => (((stateData' H0 E γ p').h : ℝ) : ℂ)) p =
      -(((stateData' H0 E γ p).h : ℝ) : ℂ) := by
  have e : (fun p' => (((stateData' H0 E γ p').h : ℝ) : ℂ)) =
      fun p' => ((γ ^ 2 * Real.exp (-p'.2) : ℝ) : ℂ) := by
    funext p'
    change (((remVar γ p'.2 / (1 / γ) : ℝ)) : ℂ) = _
    rw [remVar]
    field_simp
  have hd : HasDerivAt (fun s => ((γ ^ 2 * Real.exp (-s) : ℝ) : ℂ))
      (((γ ^ 2 * (Real.exp (-p.2) * -1) : ℝ)) : ℂ) p.2 :=
    (((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul (γ ^ 2)).ofReal_comp
  have hs := sgen_sfun γ (fun s => ((γ ^ 2 * Real.exp (-s) : ℝ) : ℂ)) p
  rw [e]
  refine ⟨?_, hs.1, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  · rw [hs.2, hd.deriv, show (((stateData' H0 E γ p).h : ℝ) : ℂ) = _ from congrFun e p]
    push_cast
    ring

/-- Noise and drift of `hy_a`: `n_i(hy_a) = hy_a Im u_i(a)`, `𝓛(hy_a) = hy_a(−1 + Im v_a)`. -/
private theorem sgen_hy (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a : ℝ) : ℂ))
      p ∧
    (∀ i, noiseCoef γ
      (fun p' => (((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a : ℝ) : ℂ)) p i =
      (((stateData' H0 E γ p).h * (stateData' H0 E γ p).y a *
        ((stateData' H0 E γ p).u i a).im : ℝ) : ℂ)) ∧
    gen γ (fun p' => (((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a : ℝ) : ℂ)) p =
      (((stateData' H0 E γ p).h * (stateData' H0 E γ p).y a *
        (-1 + ((stateData' H0 E γ p).v a).im) : ℝ) : ℂ) := by
  have e : (fun p' => (((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a : ℝ) : ℂ)) =
      fun p' => (((stateData' H0 E γ p').h : ℝ) : ℂ) * (((stateData' H0 E γ p').y a : ℝ) : ℂ) := by
    funext p'
    push_cast
    rfl
  obtain ⟨hhc, hhn, hhg⟩ := sgen_h (H0 := H0) (E := E) (γ := γ) p
  obtain ⟨hyc, hyn, hyg⟩ := sgen_y hH hγ hp a
  have P := gen_prod_rule hγ hhc hyc
  rw [e]
  refine ⟨hhc.mul hyc, fun i => ?_, ?_⟩
  · rw [P.1 i, hhn i, hyn i]
    push_cast
    ring
  · rw [P.2, hhg, hyg]
    simp only [hhn, zero_mul, Finset.sum_const_zero, add_zero]
    push_cast
    ring

/-- Noise and drift of `r_a = √(hy_a)`: `n_i r_a = r_a Im u_i(a)/2`,
`𝓛r_a = r_a((−1 + Im v_a)/2 − ∑_i (Im u_i(a))²/8)`. -/
private theorem sgen_r (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => ((Real.sqrt ((stateData' H0 E γ p').h *
      (stateData' H0 E γ p').y a) : ℝ) : ℂ)) p ∧
    (∀ i, noiseCoef γ (fun p' => ((Real.sqrt ((stateData' H0 E γ p').h *
      (stateData' H0 E γ p').y a) : ℝ) : ℂ)) p i =
      ((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y a) *
        (((stateData' H0 E γ p).u i a).im / 2) : ℝ) : ℂ)) ∧
    gen γ (fun p' => ((Real.sqrt ((stateData' H0 E γ p').h *
      (stateData' H0 E γ p').y a) : ℝ) : ℂ)) p =
      ((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y a) *
        ((-1 + ((stateData' H0 E γ p).v a).im) / 2 -
          (∑ i, ((stateData' H0 E γ p).u i a).im ^ 2) / 8) : ℝ) : ℂ) := by
  obtain ⟨hqc, hqn, hqg⟩ := sgen_hy hH hγ hp a
  set q : (Site l → ℝ) × ℝ → ℝ :=
    fun p' => (stateData' H0 E γ p').h * (stateData' H0 E γ p').y a with hqdef
  have hqr : ContDiffAt ℝ 2 q p := by
    have := Complex.reCLM.contDiff.contDiffAt.comp p hqc
    simpa [Function.comp_def] using this
  have hh : 0 < (stateData' H0 E γ p).h := by
    change 0 < remVar γ p.2 / (1 / γ)
    exact div_pos (mul_pos hγ (Real.exp_pos _)) (by positivity)
  have hq0 : 0 < q p := mul_pos hh ((sgen_root hH hγ hp).2.2 a)
  have hrc : ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (q p') : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (by
      have h := hqr.rpow_const_of_ne (p := 1 / 2) hq0.ne'
      simpa only [← Real.sqrt_eq_rpow] using h)
  have hev : (fun p' => ((Real.sqrt (q p') : ℝ) : ℂ) * ((Real.sqrt (q p') : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun p' => ((q p' : ℝ) : ℂ) := by
    filter_upwards [hqr.continuousAt.eventually (lt_mem_nhds hq0)] with p' hp'
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp'.le]
  have Cg := sgen_congr (γ := γ) hev
  have P := gen_prod_rule hγ hrc hrc
  set R := Real.sqrt (q p) with hR
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne'
  have hRR : (R : ℂ) * (R : ℂ) = (q p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0.le]
  have hN : ∀ i, noiseCoef γ (fun p' => ((Real.sqrt (q p') : ℝ) : ℂ)) p i =
      ((R * (((stateData' H0 E γ p).u i a).im / 2) : ℝ) : ℂ) := fun i => by
    have h1 := (P.1 i).symm.trans ((Cg.1 i).trans (hqn i))
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hR0) ?_
    change _ = (((q p) * _ : ℝ) : ℂ) at h1
    push_cast at h1 ⊢
    rw [← hRR] at h1
    linear_combination h1
  refine ⟨hrc, hN, ?_⟩
  have h1 := P.2.symm.trans (Cg.2.trans hqg)
  simp only [hN] at h1
  have hs : ∑ i, ((R * (((stateData' H0 E γ p).u i a).im / 2) : ℝ) : ℂ) *
      ((R * (((stateData' H0 E γ p).u i a).im / 2) : ℝ) : ℂ) =
      (R : ℂ) * (R : ℂ) * ((∑ i, ((stateData' H0 E γ p).u i a).im ^ 2 : ℝ) : ℂ) / 4 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs] at h1
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hR0) ?_
  change _ = (((q p) * _ : ℝ) : ℂ) at h1
  push_cast at h1 ⊢
  rw [← hRR] at h1
  linear_combination h1

/-- `(D P D) M (D P D) = D (P D M D P) D` entrywise, for a diagonal `D = diag r`. -/
private theorem sgen_sandwich (P M : Matrix (Site l) (Site l) ℂ) (r : Site l → ℂ) (a b : Site l) :
    ((of fun x z => r x * r z * P x z) * M * (of fun x z => r x * r z * P x z)) a b =
      r a * r b * (P * diagonal r * M * diagonal r * P) a b := by
  have hD : (of fun x z => r x * r z * P x z) = diagonal r * P * diagonal r := by
    ext x z
    simp [mul_diagonal, diagonal_mul]
    ring
  have e : diagonal r * P * diagonal r * M * (diagonal r * P * diagonal r) =
      diagonal r * (P * diagonal r * M * diagonal r * P) * diagonal r := by
    simp only [Matrix.mul_assoc]
  rw [hD, e, mul_diagonal, diagonal_mul]
  ring

/-- `C_ab = r_a r_b G'_ab` with `r = √(hy)`. -/
private theorem sgen_C (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData' H0 E γ p).C a b =
      ((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y a) : ℝ) : ℂ) *
        ((Real.sqrt ((stateData' H0 E γ p).h * (stateData' H0 E γ p).y b) : ℝ) : ℂ) *
        gPr (stateData' H0 E γ p) a b := by
  set d := stateData' H0 E γ p
  have hh : 0 ≤ d.h := by
    change 0 ≤ remVar γ p.2 / (1 / γ)
    exact div_nonneg (mul_pos hγ (Real.exp_pos _)).le (by positivity)
  have hm : (d.m : ℂ) ≠ 0 := by
    change (((1 / γ : ℝ)) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hhm : (d.h : ℂ) * (d.m : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    change d.β / d.m * d.m = d.β
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mp hm)
  have hs : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt d.h : ℝ) : ℂ) = (d.h : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
  simp only [RespData.C, of_apply, gPr, Matrix.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul hh, Real.sqrt_mul hh]
  push_cast
  rw [← hhm, ← hs]
  ring

/-- Noise and drift of the entries of `G'` (the noise display of §9.1.9): `n_i G' = −G'[hyΞ_i]G'`
and `𝓛G' = G'R₀V₁R₀G'`. -/
private theorem sgen_gp (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    (∀ i, noiseCoef γ (fun p' => gPr (stateData' H0 E γ p') a b) p i =
      noiseG (stateData' H0 E γ p) i a b) ∧
    gen γ (fun p' => gPr (stateData' H0 E γ p') a b) p = driftG (stateData' H0 E γ p) a b := by
  obtain ⟨hac, han, hag⟩ := sgen_r hH hγ hp a
  obtain ⟨hbc, hbn, hbg⟩ := sgen_r hH hγ hp b
  have hgc := sgen_gp_smooth hH hγ hp a b
  have P1 := gen_prod_rule hγ hac hbc
  have P2 := gen_prod_rule hγ (hac.mul hbc) hgc
  have hfun : (fun p' => (stateData' H0 E γ p').C a b) =
      fun p' => ((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a) : ℝ) : ℂ) *
        ((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b) : ℝ) : ℂ) *
        gPr (stateData' H0 E γ p') a b :=
    funext fun p' => sgen_C hγ p' a b
  have CR := fun i => C_response' hH hγ hp i a b
  simp only [hfun] at CR
  set d := stateData' H0 E γ p with hd
  set ra := Real.sqrt (d.h * d.y a) with hra
  set rb := Real.sqrt (d.h * d.y b) with hrb
  set g := gPr d a b with hg
  have hy : ∀ c, 0 < d.y c := (sgen_root hH hγ hp).2.2
  have hh : 0 < d.h := by
    change 0 < remVar γ p.2 / (1 / γ)
    exact div_pos (mul_pos hγ (Real.exp_pos _)) (by positivity)
  have hrr : ∀ c, ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ) * ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ) =
      ((d.h * d.y c : ℝ) : ℂ) := fun c => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hh (hy c)).le]
  have hR0 : (ra : ℂ) * (rb : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul, Complex.ofReal_ne_zero]
    exact mul_ne_zero (Real.sqrt_pos.mpr (mul_pos hh (hy a))).ne'
      (Real.sqrt_pos.mpr (mul_pos hh (hy b))).ne'
  have hCd : d.C = of fun x z => ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      ((Real.sqrt (d.h * d.y z) : ℝ) : ℂ) * gPr d x z := by
    ext x z
    exact sgen_C hγ p x z
  have hCab : d.C a b = (ra : ℂ) * (rb : ℂ) * g := sgen_C hγ p a b
  -- `N(i) = r_a r_b noiseG` and `CVC = r_a r_b driftG`
  have hNxi : ∀ i, d.Nxi i a b = (ra : ℂ) * (rb : ℂ) * noiseG d i a b := fun i => by
    have e : diagonal (fun c => ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ)) * diagonal (d.ξ i) *
        diagonal (fun c => ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ)) =
        diagonal (fun c => ((d.h * d.y c : ℝ) : ℂ) * d.ξ i c) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext c
      rw [← hrr c]
      ring
    have e' : gPr d * diagonal (fun c => ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ)) * diagonal (d.ξ i) *
        diagonal (fun c => ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ)) * gPr d =
        gPr d * (diagonal (fun c => ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ)) * diagonal (d.ξ i) *
          diagonal (fun c => ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ))) * gPr d := by
      simp only [Matrix.mul_assoc]
    rw [RespData.Nxi, hCd, Matrix.neg_apply, sgen_sandwich, noiseG, Matrix.neg_apply, e', e]
    ring
  have hCVC : (d.C * d.Vc * d.C) a b = (ra : ℂ) * (rb : ℂ) * driftG d a b := by
    rw [hCd, sgen_sandwich]
    rfl
  -- the noise of `r_a r_b`
  have hRn : ∀ i, noiseCoef γ (fun p' =>
      ((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a) : ℝ) : ℂ) *
        ((Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y b) : ℝ) : ℂ)) p i =
      (ra : ℂ) * (rb : ℂ) * ((((d.u i a).im + (d.u i b).im) / 2 : ℝ) : ℂ) := fun i => by
    rw [P1.1 i, han i, hbn i]
    push_cast
    ring
  have hN : ∀ i, noiseCoef γ (fun p' => gPr (stateData' H0 E γ p') a b) p i = noiseG d i a b :=
    fun i => by
    have h1 := (CR i).1
    rw [P2.1 i, hRn i, hNxi i, hCab] at h1
    refine mul_left_cancel₀ hR0 ?_
    linear_combination h1
  refine ⟨hN, ?_⟩
  -- the drift
  have h1 := (CR a).2
  rw [P2.2, P1.2, hag, hbg, hCVC, hCab] at h1
  simp only [P1.1, han, hbn, hN, hNxi] at h1
  set T := ∑ x, ((((d.u x a).im + (d.u x b).im) / 2 : ℝ) : ℂ) * noiseG d x a b with hT
  have eS1 : ∑ x, ((ra * ((d.u x a).im / 2) : ℝ) : ℂ) * ((rb * ((d.u x b).im / 2) : ℝ) : ℂ) =
      (ra : ℂ) * (rb : ℂ) * ((∑ x, (d.u x a).im * (d.u x b).im : ℝ) : ℂ) / 4 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have eS2 : ∑ x, (((ra * ((d.u x a).im / 2) : ℝ) : ℂ) * (rb : ℂ) +
      (ra : ℂ) * ((rb * ((d.u x b).im / 2) : ℝ) : ℂ)) * noiseG d x a b =
      (ra : ℂ) * (rb : ℂ) * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  have eS3 : (∑ x, ((((d.u x a).im + (d.u x b).im : ℝ)) : ℂ) * ((ra : ℂ) * (rb : ℂ) *
      noiseG d x a b)) / 2 = (ra : ℂ) * (rb : ℂ) * T := by
    rw [hT, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  have eR : ∑ i, ((d.u i a).im - (d.u i b).im) ^ 2 = (∑ i, (d.u i a).im ^ 2) +
      (∑ i, (d.u i b).im ^ 2) - 2 * ∑ i, (d.u i a).im * (d.u i b).im := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eS1, eS2, eS3, eR] at h1
  generalize ∑ i, (d.u i a).im ^ 2 = Sa at h1
  generalize ∑ i, (d.u i b).im ^ 2 = Sb at h1
  generalize ∑ i, (d.u i a).im * (d.u i b).im = Sab at h1
  refine mul_left_cancel₀ hR0 ?_
  push_cast at h1
  linear_combination h1

/-- `h = γ²e^{−s}` at every state. -/
private theorem sgen_hval (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).h = γ ^ 2 * Real.exp (-p.2) := by
  change remVar γ p.2 / (1 / γ) = _
  rw [remVar]
  field_simp

/-- `h^{j/2} = γ^j e^{−js/2}`: no noise and `𝓛h^{j/2} = −(j/2)h^{j/2}`. -/
private theorem sgen_hj (hγ : 0 < γ) (j : ℕ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j) p ∧
    (∀ i, noiseCoef γ (fun p' => ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j) p i = 0) ∧
    gen γ (fun p' => ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j) p =
      -((j : ℂ) / 2) * ((Real.sqrt (stateData' H0 E γ p).h : ℝ) : ℂ) ^ j := by
  have e : ∀ p' : (Site l → ℝ) × ℝ, ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j =
      ((γ ^ j * Real.exp (j * (-p'.2 / 2)) : ℝ) : ℂ) := fun p' => by
    have h1 : (stateData' H0 E γ p').h = (γ * Real.exp (-p'.2 / 2)) ^ 2 := by
      rw [sgen_hval, mul_pow, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    rw [h1, Real.sqrt_sq (mul_pos hγ (Real.exp_pos _)).le, Real.exp_natCast_mul]
    push_cast
    ring
  have hfun : (fun p' => ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j) =
      fun p' => ((γ ^ j * Real.exp (j * (-p'.2 / 2)) : ℝ) : ℂ) := funext e
  have hd : HasDerivAt (fun s => ((γ ^ j * Real.exp (j * (-s / 2)) : ℝ) : ℂ))
      (((γ ^ j * (Real.exp (j * (-p.2 / 2)) * (j * (-1 / 2))) : ℝ)) : ℂ) p.2 := by
    have h0 : HasDerivAt (fun s : ℝ => (j : ℝ) * (-s / 2)) ((j : ℝ) * (-1 / 2)) p.2 :=
      ((hasDerivAt_neg p.2).div_const 2).const_mul (j : ℝ)
    exact (((Real.hasDerivAt_exp _).comp p.2 h0).const_mul (γ ^ j)).ofReal_comp
  have hs := sgen_sfun γ (fun s => ((γ ^ j * Real.exp (j * (-s / 2)) : ℝ) : ℂ)) p
  rw [hfun]
  refine ⟨?_, hs.1, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_snd.neg.div_const 2))))).contDiffAt
  · rw [hs.2, hd.deriv, e p]
    push_cast
    ring

/-- The entries of `G'` or `G'ᴴ`: noise `noiseG` or its adjoint, drift `driftG` or its adjoint. -/
private theorem sgen_M (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (rev : Bool) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (if rev then (gPr (stateData' H0 E γ p'))ᴴ
      else gPr (stateData' H0 E γ p')) a b) p ∧
    (∀ i, noiseCoef γ (fun p' => (if rev then (gPr (stateData' H0 E γ p'))ᴴ
      else gPr (stateData' H0 E γ p')) a b) p i =
      (if rev then (noiseG (stateData' H0 E γ p) i)ᴴ else noiseG (stateData' H0 E γ p) i) a b) ∧
    gen γ (fun p' => (if rev then (gPr (stateData' H0 E γ p'))ᴴ
      else gPr (stateData' H0 E γ p')) a b) p =
      (if rev then (driftG (stateData' H0 E γ p))ᴴ else driftG (stateData' H0 E γ p)) a b := by
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨sgen_gp_smooth hH hγ hp a b, (sgen_gp hH hγ hp a b).1, (sgen_gp hH hγ hp a b).2⟩
  · simp only [↓reduceIte, conjTranspose_apply]
    have hc := sgen_gp_smooth hH hγ hp b a
    have hL := sgen_clm (γ := γ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) hc
    have e : (fun p' => star (gPr (stateData' H0 E γ p') b a)) =
        fun p' => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (gPr (stateData' H0 E γ p') b a) := rfl
    rw [e]
    refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p hc, fun i => ?_, ?_⟩
    · rw [hL.1 i, (sgen_gp hH hγ hp b a).1 i]
      rfl
    · rw [hL.2, (sgen_gp hH hγ hp b a).2]
      rfl

/-- The iterated commutator multiplies the entries by powers of `w_x − w_y`. -/
private theorem sgen_iter_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (x y : Site l) : ((commW w)^[j] M) x y = ((w x - w y : ℝ) : ℂ) ^ j * M x y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [commW, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- `(∂^jM ξ)_x = ∑_b h^{j/2}(φ_x − φ_b)^jξ_b M_xb`. -/
private theorem sgen_iter_mulVec (d : RespData l) (φ : Site l → ℝ) (j : ℕ)
    (M : Matrix (Site l) (Site l) ℂ) (ξ : Site l → ℂ) (x : Site l) :
    ((commW (lipW d φ))^[j] M *ᵥ ξ) x = ∑ b, ((Real.sqrt d.h : ℝ) : ℂ) ^ j *
      ((((φ x - φ b : ℝ)) : ℂ) ^ j * ξ b * M x b) := by
  simp only [mulVec, dotProduct, sgen_iter_apply, lipW]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  rw [show ((Real.sqrt d.h : ℝ) : ℂ) * (φ x : ℂ) - ((Real.sqrt d.h : ℝ) : ℂ) * (φ b : ℂ) =
    ((Real.sqrt d.h : ℝ) : ℂ) * ((φ x : ℂ) - (φ b : ℂ)) by ring, mul_pow]
  ring

/-- One term `h^{j/2} c M_ab` of `G'_jξ`: no noise from `h^{j/2}`, and the damping `−j/2`. -/
private theorem sgen_term (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (rev : Bool) (j : ℕ) (c : ℂ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j *
      (c * (if rev then (gPr (stateData' H0 E γ p'))ᴴ else gPr (stateData' H0 E γ p')) a b)) p ∧
    (∀ i, noiseCoef γ (fun p' => ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j *
      (c * (if rev then (gPr (stateData' H0 E γ p'))ᴴ else gPr (stateData' H0 E γ p')) a b)) p i =
      ((Real.sqrt (stateData' H0 E γ p).h : ℝ) : ℂ) ^ j * (c *
        (if rev then (noiseG (stateData' H0 E γ p) i)ᴴ else noiseG (stateData' H0 E γ p) i) a b)) ∧
    gen γ (fun p' => ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j *
      (c * (if rev then (gPr (stateData' H0 E γ p'))ᴴ else gPr (stateData' H0 E γ p')) a b)) p =
      -((j : ℂ) / 2) * (((Real.sqrt (stateData' H0 E γ p).h : ℝ) : ℂ) ^ j *
        (c * (if rev then (gPr (stateData' H0 E γ p))ᴴ else gPr (stateData' H0 E γ p)) a b)) +
      ((Real.sqrt (stateData' H0 E γ p).h : ℝ) : ℂ) ^ j * (c *
        (if rev then (driftG (stateData' H0 E γ p))ᴴ else driftG (stateData' H0 E γ p)) a b) := by
  obtain ⟨hjc, hjn, hjg⟩ := sgen_hj (H0 := H0) (E := E) hγ j p
  obtain ⟨hMc, hMn, hMg⟩ := sgen_M hH hγ hp rev a b
  have Q := sgen_cmul hγ c hMc
  have P := gen_prod_rule hγ hjc ((contDiffAt_const (c := c)).mul hMc)
  refine ⟨hjc.mul ((contDiffAt_const (c := c)).mul hMc), fun i => ?_, ?_⟩
  · rw [P.1 i, hjn i, Q.1 i, hMn i]
    ring
  · rw [P.2, hjg, Q.2, hMg]
    simp only [hjn, zero_mul, Finset.sum_const_zero, add_zero]
    ring

/-- `(G'_jξ)_x` as a sum of terms `h^{j/2} c M_xb`. -/
private theorem sgen_gEnt_eq (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ)
    (x : Site l) : gEnt H0 E γ φ j rev ξ x = fun p' => ∑ b,
      ((Real.sqrt (stateData' H0 E γ p').h : ℝ) : ℂ) ^ j * ((((φ x - φ b : ℝ)) : ℂ) ^ j * ξ b *
        (if rev then (gPr (stateData' H0 E γ p'))ᴴ else gPr (stateData' H0 E γ p')) x b) := by
  funext p'
  exact sgen_iter_mulVec _ φ j _ ξ x

/-- `(G'_jξ)_x` is `C²` at a state of the domain. -/
theorem sgen_gEnt_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ)
    (x : Site l) : ContDiffAt ℝ 2 (gEnt H0 E γ φ j rev ξ x) p := by
  rw [sgen_gEnt_eq]
  exact ContDiffAt.sum fun b _ => (sgen_term hH hγ hp rev j _ x b).1

/-- `n_i|F|² = 2Re(F̄ n_iF)` and `𝓛|F|² = 2Re(F̄ 𝓛F) + ∑_i |n_iF|²`. -/
private theorem sgen_normSq (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun p' => ((‖F p'‖ ^ 2 : ℝ) : ℂ)) p ∧
    (∀ i, noiseCoef γ (fun p' => ((‖F p'‖ ^ 2 : ℝ) : ℂ)) p i =
      ((2 * (star (F p) * noiseCoef γ F p i).re : ℝ) : ℂ)) ∧
    gen γ (fun p' => ((‖F p'‖ ^ 2 : ℝ) : ℂ)) p =
      ((2 * (star (F p) * gen γ F p).re + ∑ i, ‖noiseCoef γ F p i‖ ^ 2 : ℝ) : ℂ) := by
  have e : (fun p' => ((‖F p'‖ ^ 2 : ℝ) : ℂ)) =
      fun p' => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (F p') * F p' := by
    funext p'
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  have hc : ContDiffAt ℝ 2 (fun p' => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (F p')) p :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p hF
  have hL := sgen_clm (γ := γ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) hF
  have P := gen_prod_rule hγ hc hF
  have h2 : ∀ z w : ℂ, (starRingEnd ℂ) w * z + (starRingEnd ℂ) z * w =
      ((2 * (star z * w).re : ℝ) : ℂ) := fun z w => by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [e]
  refine ⟨hc.mul hF, fun i => ?_, ?_⟩
  · rw [P.1 i, hL.1 i]
    exact h2 _ _
  · rw [P.2, hL.2]
    simp only [hL.1]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_mul']
    rw [h2]
    push_cast
    ring

/-- The generator of the complex lift of a functional that is `C²` along the states is the lift
of `genAt`. -/
private theorem sgen_genAt {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (Φ : RespData l → ℝ)
    (Z : Site l → ℝ) (s : ℝ)
    (hΦ : ContDiffAt ℝ 2 (fun p => Φ (stateData' H0 E γ p)) (Z, s)) :
    gen γ (fun p => ((Φ (stateData' H0 E γ p) : ℝ) : ℂ)) (Z, s) =
      ((genAt H0 E γ Φ Z s : ℝ) : ℂ) := by
  have hZ : ContDiffAt ℝ 2 (fun Z' => Φ (stateData' H0 E γ (Z', s))) Z :=
    sgen_sliceZ (p := (Z, s)) hΦ
  have hs : DifferentiableAt ℝ (fun t => Φ (stateData' H0 E γ (Z, t))) s :=
    sgen_sliceS (p := (Z, s)) hΦ
  have h2 : ∀ y : Site l, iteratedFDeriv ℝ 2 (fun Z' => ((Φ (stateData' H0 E γ (Z', s)) : ℝ) : ℂ))
      Z (fun _ => Pi.single y 1) = ((iteratedFDeriv ℝ 2 (fun Z' => Φ (stateData' H0 E γ (Z', s)))
        Z (fun _ => Pi.single y 1) : ℝ) : ℂ) := fun y => by
    rw [show (fun Z' => ((Φ (stateData' H0 E γ (Z', s)) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ fun Z' => Φ (stateData' H0 E γ (Z', s)) from rfl,
      Complex.ofRealCLM.iteratedFDeriv_comp_left hZ le_rfl]
    rfl
  have hf : fOf H0 E γ Φ s = fun Z' => Φ (stateData' H0 E γ (Z', s)) := rfl
  simp only [gen, genAt, laplacianAt, hf]
  simp only [fOf]
  rw [hs.hasDerivAt.ofReal_comp.deriv]
  simp only [h2]
  push_cast
  ring_nf
  convert rfl

/-- The bracket rate is the sum of the squared noise coefficients of the complex lift. -/
private theorem sgen_bracketAt {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (Φ : RespData l → ℝ) (Z : Site l → ℝ) (s : ℝ) :
    bracketAt H0 E γ Φ Z s =
      ∑ i, ‖noiseCoef γ (fun p => ((Φ (stateData' H0 E γ p) : ℝ) : ℂ)) (Z, s) i‖ ^ 2 := by
  have hβ : 0 ≤ remVar γ s := (mul_pos hγ (Real.exp_pos _)).le
  simp only [bracketAt, noiseCoef]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hd : DifferentiableAt ℝ (fOf H0 E γ Φ s) Z
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp Z hd.hasFDerivAt).fderiv
    rw [show (fun Z' => ((Φ (stateData' H0 E γ (Z', s)) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ fOf H0 E γ Φ s from rfl, h]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hβ]
  · have hd' : ¬ DifferentiableAt ℝ (fun Z' => ((Φ (stateData' H0 E γ (Z', s)) : ℝ) : ℂ)) Z :=
      fun h => hd (by
        have := Complex.reCLM.differentiableAt.comp Z h
        exact this)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
    simp

/-- `genAt` and `bracketAt` of a functional whose complex lift agrees near the state with a `C²`
function `F`, through `gen` and `noiseCoef` of `F`. -/
private theorem sgen_bridge {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hγ : 0 < γ)
    (Φ : RespData l → ℝ) (Z : Site l → ℝ) (s : ℝ) {F : (Site l → ℝ) × ℝ → ℂ}
    (hF : ContDiffAt ℝ 2 F (Z, s))
    (he : ∀ᶠ p in 𝓝 (Z, s), ((Φ (stateData' H0 E γ p) : ℝ) : ℂ) = F p) :
    genAt H0 E γ Φ Z s = (gen γ F (Z, s)).re ∧
      bracketAt H0 E γ Φ Z s = ∑ i, ‖noiseCoef γ F (Z, s) i‖ ^ 2 := by
  have hre : (fun p => Φ (stateData' H0 E γ p)) =ᶠ[𝓝 (Z, s)] fun p => (F p).re :=
    he.mono fun p hp => by
      change Φ _ = (F p).re
      rw [← hp, Complex.ofReal_re]
  have hΦ : ContDiffAt ℝ 2 (fun p => Φ (stateData' H0 E γ p)) (Z, s) :=
    (Complex.reCLM.contDiff.contDiffAt.comp (Z, s) hF).congr_of_eventuallyEq hre
  have Cg := sgen_congr (γ := γ) he
  refine ⟨?_, ?_⟩
  · rw [← Cg.2, sgen_genAt Φ Z s hΦ, Complex.ofReal_re]
  · rw [sgen_bracketAt hγ]
    exact Finset.sum_congr rfl fun i _ => by rw [Cg.1 i]

end State

/-- The bracket rate of a state functional is the sum of the squared noise coefficients of the
functional along the states. -/
theorem bracketAt_eq_noise (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ)
    (Z : Site l → ℝ) (s : ℝ) (hH : RealSym H0) (hγ : 0 < γ)
    (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    bracketAt H0 E γ Φ Z s =
      ∑ i, ‖noiseCoef γ (fun p => ((Φ (stateData' H0 E γ p) : ℝ) : ℂ)) (Z, s) i‖ ^ 2 :=
  sgen_bracketAt hγ Φ Z s

/-- For a functional that is `C²` along the states, `genAt` is the generator `gen` of the
functional, which is real. -/
theorem genAt_eq_gen (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ)
    (Z : Site l → ℝ) (s : ℝ) (hH : RealSym H0) (hγ : 0 < γ)
    (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (hΦ : ContDiffAt ℝ 2 (fun p => Φ (stateData' H0 E γ p)) (Z, s)) :
    genAt H0 E γ Φ Z s = (gen γ (fun p => ((Φ (stateData' H0 E γ p) : ℝ) : ℂ)) (Z, s)).re ∧
      (gen γ (fun p => ((Φ (stateData' H0 E γ p) : ℝ) : ℂ)) (Z, s)).im = 0 := by
  rw [sgen_genAt Φ Z s hΦ]
  exact ⟨(Complex.ofReal_re _).symm, Complex.ofReal_im _⟩

/-- The noise of `G'_jξ` in the direction `i` (the noise display of §9.1.9
before the frozen left factor): `∂^j(−G'[hyΞ_i]G')ξ`, with `G'`, `Ξ_i` replaced by
`G'ᴴ`, `Ξ̄_i` in the reverse orientation. -/
theorem gEnt_noise (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ)
    (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (x i : Site l) :
    noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i =
      ((commW (lipW (stateData' H0 E γ (Z, s)) φ))^[j]
          (if rev then (noiseG (stateData' H0 E γ (Z, s)) i)ᴴ
            else noiseG (stateData' H0 E γ (Z, s)) i) *ᵥ ξ) x := by
  rw [sgen_gEnt_eq, (sgen_sum Finset.univ fun b => (sgen_term hH hγ hp rev j
    ((((φ x - φ b : ℝ)) : ℂ) ^ j * ξ b) x b).1).1 i, sgen_iter_mulVec]
  exact Finset.sum_congr rfl fun b _ => (sgen_term hH hγ hp rev j _ x b).2.1 i

/-- The drift of `G'_jξ` (§9.1.9): `−(j/2)G'_jξ + ∂^j(G'R₀V₁R₀G')ξ`, with `G'`,
`V₁` replaced by `G'ᴴ`, `V₁ᴴ` in the reverse orientation. -/
theorem gEnt_gen (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ)
    (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (x : Site l) :
    gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s) =
      -((j : ℂ) / 2) * gEnt H0 E γ φ j rev ξ x (Z, s) +
        ((commW (lipW (stateData' H0 E γ (Z, s)) φ))^[j]
          (if rev then (driftG (stateData' H0 E γ (Z, s)))ᴴ
            else driftG (stateData' H0 E γ (Z, s))) *ᵥ ξ) x := by
  simp only [sgen_gEnt_eq]
  rw [(sgen_sum Finset.univ fun b => (sgen_term hH hγ hp rev j
    ((((φ x - φ b : ℝ)) : ℂ) ^ j * ξ b) x b).1).2, sgen_iter_mulVec, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => (sgen_term hH hγ hp rev j _ x b).2.2

/-- The generator and the bracket rate of `N_j = ‖z_j‖₂² = h∑_x y_x|(G'_jξ)_x|²`
(§9.1.9) in terms of the drift and the noise of the entries of `G'_jξ`. -/
theorem srcN_genAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ)
    (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    genAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s =
        (stateData' H0 E γ (Z, s)).h * ∑ x, (stateData' H0 E γ (Z, s)).y x *
          ((-1 + ((stateData' H0 E γ (Z, s)).v x).im) * ‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 2 +
            2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
              gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s)).re +
            (∑ i, ‖noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i‖ ^ 2) +
            2 * ∑ i, ((stateData' H0 E γ (Z, s)).u i x).im *
              (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
                noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) ∧
      bracketAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s =
        ∑ i, ((stateData' H0 E γ (Z, s)).h * ∑ x, (stateData' H0 E γ (Z, s)).y x *
          (((stateData' H0 E γ (Z, s)).u i x).im * ‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 2 +
            2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
              noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re)) ^ 2 := by
  have hX := fun x => sgen_normSq hγ (sgen_gEnt_smooth hH hγ hp φ j rev ξ x)
  have hA := fun x => sgen_hy hH hγ hp x
  have P := fun x => gen_prod_rule hγ (hA x).1 (hX x).1
  have hFc := ContDiffAt.sum (s := Finset.univ) fun x _ => (hA x).1.mul (hX x).1
  have hS := sgen_sum (γ := γ) Finset.univ fun x => (hA x).1.mul (hX x).1
  have he : ∀ᶠ p' in 𝓝 (Z, s),
      ((sqSum (zj (stateData' H0 E γ p') (lipW (stateData' H0 E γ p') φ) j rev ξ) : ℝ) : ℂ) =
        ∑ x, (((stateData' H0 E γ p').h * (stateData' H0 E γ p').y x : ℝ) : ℂ) *
          ((‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp] with p' hp'
    have hy : ∀ c, 0 < (stateData' H0 E γ p').y c := (sgen_root hH hγ hp').2.2
    have hh : 0 < (stateData' H0 E γ p').h := by
      rw [sgen_hval]
      exact mul_pos (pow_pos hγ 2) (Real.exp_pos _)
    simp only [sqSum, zj, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (mul_pos hh (hy x)).le]
    rfl
  obtain ⟨hg, hb⟩ := sgen_bridge (H0 := H0) (E := E) hγ
    (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s hFc he
  set d := stateData' H0 E γ (Z, s) with hd
  have hN : ∀ i, noiseCoef γ (fun p' => ∑ x, (((stateData' H0 E γ p').h *
      (stateData' H0 E γ p').y x : ℝ) : ℂ) * ((‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2 : ℝ) : ℂ))
      (Z, s) i = ((d.h * ∑ x, d.y x * ((d.u i x).im * ‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 2 +
        2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) : ℝ) : ℂ) := fun i => by
    rw [hS.1 i, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(P x).1 i, (hA x).2.1 i, (hX x).2.1 i]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hg, hS.2, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(P x).2, (hA x).2.2, (hX x).2.2]
    simp only [(hA x).2.1, (hX x).2.1]
    have hs : ∑ i, ((d.h * d.y x * (d.u i x).im : ℝ) : ℂ) *
        ((2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re : ℝ) : ℂ) =
        ((d.h * d.y x * (2 * ∑ i, (d.u i x).im * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) : ℝ) : ℂ) := by
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  · rw [hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hN i, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The generator and the bracket rate of `F_j = ‖z_j‖_{4,c}⁴ = h∑_x|(G'_jξ)_x|⁴`
(§9.1.9) in terms of the drift and the noise of the entries of `G'_jξ`. -/
theorem srcF_genAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ)
    (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    genAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s =
        (stateData' H0 E γ (Z, s)).h * ∑ x, (-‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 4 +
          2 * ‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 2 *
            (2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
                gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s)).re +
              (∑ i, ‖noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i‖ ^ 2)) +
          (∑ i, (2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) ^ 2)) ∧
      bracketAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s =
        ∑ i, (4 * (stateData' H0 E γ (Z, s)).h * ∑ x, ‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 2 *
          (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) ^ 2 := by
  have hX := fun x => sgen_normSq hγ (sgen_gEnt_smooth hH hγ hp φ j rev ξ x)
  have hXX := fun x => gen_prod_rule hγ (hX x).1 (hX x).1
  have hSc := ContDiffAt.sum (s := Finset.univ) fun x _ => (hX x).1.mul (hX x).1
  have hS := sgen_sum (γ := γ) Finset.univ fun x => (hX x).1.mul (hX x).1
  obtain ⟨hhc, hhn, hhg⟩ := sgen_h (H0 := H0) (E := E) (γ := γ) (Z, s)
  have P := gen_prod_rule hγ hhc hSc
  have he : ∀ᶠ p' in 𝓝 (Z, s),
      ((wNorm 4 (stateData' H0 E γ p').mass
        (zj (stateData' H0 E γ p') (lipW (stateData' H0 E γ p') φ) j rev ξ) ^ 4 : ℝ) : ℂ) =
        (((stateData' H0 E γ p').h : ℝ) : ℂ) * ∑ x, ((‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2 : ℝ) : ℂ) *
          ((‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp] with p' hp'
    have hy : ∀ c, 0 < (stateData' H0 E γ p').y c := (sgen_root hH hγ hp').2.2
    have hh : 0 < (stateData' H0 E γ p').h := by
      rw [sgen_hval]
      exact mul_pos (pow_pos hγ 2) (Real.exp_pos _)
    have hterm : ∀ a, (stateData' H0 E γ p').mass a ^ (1 - (4 : ℝ) / 2) *
        ‖zj (stateData' H0 E γ p') (lipW (stateData' H0 E γ p') φ) j rev ξ a‖ ^ (4 : ℝ) =
        (stateData' H0 E γ p').h *
          (‖gEnt H0 E γ φ j rev ξ a p'‖ ^ 2 * ‖gEnt H0 E γ φ j rev ξ a p'‖ ^ 2) := fun a => by
      have hs : Real.sqrt ((stateData' H0 E γ p').h * (stateData' H0 E γ p').y a) ^ 2 =
          (stateData' H0 E γ p').h * (stateData' H0 E γ p').y a :=
        Real.sq_sqrt (mul_pos hh (hy a)).le
      have hya := (hy a).ne'
      rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [zj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), RespData.mass]
      rw [show ∀ u v : ℝ, (u * v) ^ 4 = (u ^ 2) ^ 2 * v ^ 4 from fun u v => by ring, hs]
      change _ = _ * (‖gEnt H0 E γ φ j rev ξ a p'‖ ^ 2 * ‖gEnt H0 E γ φ j rev ξ a p'‖ ^ 2)
      unfold gEnt
      field_simp
    have hS0 : 0 ≤ (stateData' H0 E γ p').h * ∑ a,
        ‖gEnt H0 E γ φ j rev ξ a p'‖ ^ 2 * ‖gEnt H0 E γ φ j rev ξ a p'‖ ^ 2 :=
      mul_nonneg hh.le (Finset.sum_nonneg fun a _ => by positivity)
    rw [wNorm, Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, ← Real.rpow_natCast,
      ← Real.rpow_mul hS0]
    norm_num
  obtain ⟨hg, hb⟩ := sgen_bridge (H0 := H0) (E := E) hγ
    (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s (hhc.mul hSc) he
  set d := stateData' H0 E γ (Z, s) with hd
  refine ⟨?_, ?_⟩
  · rw [hg, P.2, hhg, hS.2]
    simp only [hhn, zero_mul, Finset.sum_const_zero, add_zero]
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, ← mul_add, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(hXX x).2, (hX x).2.2]
    simp only [(hX x).2.1]
    have hs : ∑ i, ((2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re : ℝ) : ℂ) *
        ((2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re : ℝ) : ℂ) =
        ((∑ i, (2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.ofReal_re]
    ring
  · rw [hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hN : noiseCoef γ (fun p' => (((stateData' H0 E γ p').h : ℝ) : ℂ) *
        ∑ x, ((‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2 : ℝ) : ℂ) *
          ((‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2 : ℝ) : ℂ)) (Z, s) i =
        ((4 * d.h * ∑ x, ‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 2 *
          (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re : ℝ) : ℂ) := by
      rw [P.1 i, hhn i, zero_mul, zero_add, hS.1 i, Complex.ofReal_mul, Complex.ofReal_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(hXX x).1 i, (hX x).2.1 i]
      push_cast
      ring
    rw [hN, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The generator of both components of `A_j = η*G'_jξ` and the sum of their bracket rates
(§9.1.9) in terms of the drift and the noise of the entries of `G'_jξ`. -/
theorem srcA_genAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ)
    (j : ℕ) (rev : Bool) (η ξ : Site l → ℂ) :
    genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s =
        (∑ x, star (η x) * gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s)).re ∧
      genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s =
        (∑ x, star (η x) * gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s)).im ∧
      bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s +
          bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s =
        ∑ i, ‖∑ x, star (η x) * noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i‖ ^ 2 := by
  have hg := fun x => sgen_gEnt_smooth hH hγ hp φ j rev ξ x
  have hc := fun x => (contDiffAt_const (c := star (η x))).mul (hg x)
  have hAc := ContDiffAt.sum (s := Finset.univ) fun x _ => hc x
  have hAs := sgen_sum (γ := γ) Finset.univ hc
  have hAn : ∀ i, noiseCoef γ (fun p' => ∑ x, star (η x) * gEnt H0 E γ φ j rev ξ x p') (Z, s) i =
      ∑ x, star (η x) * noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i := fun i => by
    rw [hAs.1 i]
    exact Finset.sum_congr rfl fun x _ => (sgen_cmul hγ _ (hg x)).1 i
  have hAg : gen γ (fun p' => ∑ x, star (η x) * gEnt H0 E γ φ j rev ξ x p') (Z, s) =
      ∑ x, star (η x) * gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s) := by
    rw [hAs.2]
    exact Finset.sum_congr rfl fun x _ => (sgen_cmul hγ _ (hg x)).2
  set Lre : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM with hLre
  set Lim : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM with hLim
  obtain ⟨hgr, hbr⟩ := sgen_bridge (H0 := H0) (E := E) hγ
    (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s
    (F := fun p' => Lre (∑ x, star (η x) * gEnt H0 E γ φ j rev ξ x p'))
    (Lre.contDiff.contDiffAt.comp _ hAc) (Eventually.of_forall fun p' => rfl)
  obtain ⟨hgi, hbi⟩ := sgen_bridge (H0 := H0) (E := E) hγ
    (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s
    (F := fun p' => Lim (∑ x, star (η x) * gEnt H0 E γ φ j rev ξ x p'))
    (Lim.contDiff.contDiffAt.comp _ hAc) (Eventually.of_forall fun p' => rfl)
  have Cre := sgen_clm (γ := γ) Lre hAc
  have Cim := sgen_clm (γ := γ) Lim hAc
  refine ⟨?_, ?_, ?_⟩
  · rw [hgr, Cre.2, hAg]
    simp [Lre]
  · rw [hgi, Cim.2, hAg]
    simp [Lim]
  · rw [hbr, hbi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cre.1 i, Cim.1 i, hAn i]
    simp only [Lre, Lim, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply]
    ring

end Anderson2D.Flow
