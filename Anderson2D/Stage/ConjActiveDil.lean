module

public import Anderson2D.Stage.ConjActiveCol
public import Anderson2D.Flow.RootJoint
public import Anderson2D.Flow.RunHypCaps
public import Anderson2D.Warm.Barrier

/-!
# The dilated conjugated resolvent along a stage

The matrix `M = diag(r e^φ)G diag(r e^{−φ})` of §14.6, with a frozen exponent `φ` and a frozen scale
`r`, along the root field of a fixed base matrix. The results are its noise and generator in the
form of (8.12), the bound of the insertion `W𝒱W⁻¹`, the noise covariance, the derivative caps, and
the trace estimate (8.13) for its Hermitian dilation, which gives (14.14) [wa:trace].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Noise and generator of real-linear images -/

section Response

private theorem dil_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem dil_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The noise commutes with a real-linear map. -/
private theorem dil_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (dil_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

/-- The generator commutes with a real-linear map. -/
private theorem dil_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt p.2 (dil_sS hF).hasDerivAt).deriv
  simp only [Function.comp_def] at h1
  have h2 := L.iteratedFDeriv_comp_left (dil_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

/-- The noise of a complex multiple. -/
private theorem dil_nz_smul (γ : ℝ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j :=
  dil_nz_clm γ (ContinuousLinearMap.mul ℝ ℂ c) hF j

/-- The generator of a complex multiple. -/
private theorem dil_gen_smul (γ : ℝ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => c * F p') p = c * gen γ F p :=
  dil_gen_clm γ (ContinuousLinearMap.mul ℝ ℂ c) hF

/-- The real-linear map `z ↦ (Im z : ℂ)`. -/
def conjActiveDil_im : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

private theorem dil_im_apply (z : ℂ) : conjActiveDil_im z = ((z.im : ℝ) : ℂ) := rfl

/-- The real-linear map `z ↦ z̄`. -/
def conjActiveDil_conj : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

private theorem dil_conj_apply (z : ℂ) : conjActiveDil_conj z = star z := rfl

private theorem dil_contDiff_remVar (γ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2) :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)

/-- The noise and the generator of `β = γe^{−s}`. -/
private theorem dil_beta (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p j = 0) ∧
      gen γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p =
        -((remVar γ p.2 : ℝ) : ℂ) := by
  have hd : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have h := ((hasDerivAt_id p.2).neg.exp).const_mul γ
    simpa [remVar] using h
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  simp only [gen]
  rw [hd.ofReal_comp.deriv]
  simp [iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise and the generator of `R` when `R²X = 1`, for a real `X` with `n_jX = Xu_j`,
`𝓛X = X(v − 1)`: `n_jR = −Ru_j/2` and `𝓛R = (R/2)(1 − v + (3/4)∑u_j²)`. -/
private theorem dil_invSqrt {γ : ℝ} (hγ : 0 < γ) {R X : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hR : ContDiffAt ℝ 2 R p) (hX : ContDiffAt ℝ 2 X p)
    (h1 : ∀ᶠ p' in nhds p, R p' * R p' * X p' = 1) {u : Site l → ℂ} {v : ℂ}
    (hXn : ∀ j, noiseCoef γ X p j = X p * u j) (hXg : gen γ X p = X p * (v - 1)) :
    (∀ j, noiseCoef γ R p j = -(R p * u j) / 2) ∧
      gen γ R p = R p / 2 * (1 - v + 3 / 4 * ∑ j, u j ^ 2) := by
  have h1p : R p * R p * X p = 1 := h1.self_of_nhds
  have hX0 : X p ≠ 0 := fun h => by simp [h] at h1p
  have hR0 : R p ≠ 0 := fun h => by simp [h] at h1p
  have P1 := gen_prod_rule hγ hR hR
  have P2 := gen_prod_rule hγ (hR.mul hR) hX
  have hc : (fun p' => R p' * R p' * X p') =ᶠ[nhds p] fun _ => 1 := h1
  have hn : ∀ j, noiseCoef γ R p j = -(R p * u j) / 2 := fun j => by
    have e := P2.1 j
    rw [loc_nz_congr γ hc j, P1.1 j, hXn j] at e
    have e0 : noiseCoef γ (fun _ : (Site l → ℝ) × ℝ => (1 : ℂ)) p j = 0 := by simp [noiseCoef]
    rw [e0] at e
    have e2 : R p * X p * (2 * noiseCoef γ R p j + R p * u j) = 0 := by linear_combination -e
    have e3 := (mul_eq_zero.1 e2).resolve_left (mul_ne_zero hR0 hX0)
    linear_combination e3 / 2
  refine ⟨hn, ?_⟩
  have e := P2.2
  rw [loc_gen_congr γ hc, P1.2, hXg] at e
  have e0 : gen γ (fun _ : (Site l → ℝ) × ℝ => (1 : ℂ)) p = 0 := by
    simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]
  rw [e0] at e
  have s1 : ∑ j, noiseCoef γ (fun p' => R p' * R p') p j * noiseCoef γ X p j =
      -(R p * R p * X p) * ∑ j, u j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [P1.1 j, hn j, hXn j]
    ring
  have s2 : ∑ j, noiseCoef γ R p j * noiseCoef γ R p j = R p * R p / 4 * ∑ j, u j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hn j]
    ring
  rw [s1, s2] at e
  set S := ∑ j, u j ^ 2
  have e2 : R p * X p * (2 * gen γ R p - R p * (1 - v + 3 / 4 * S)) = 0 := by
    linear_combination -e
  have e3 := (mul_eq_zero.1 e2).resolve_left (mul_ne_zero hR0 hX0)
  linear_combination e3 / 2

end Response

/-! ### The conjugated resolvent at a frozen weight -/

/-- `M = diag(r e^φ)G diag(r e^{−φ})` for a frozen exponent `φ` and a frozen scale `r`
(§14.6, §8.4.1). -/
def conjActiveDil_M (d : RespData l) (φ r : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  diagonal (fun x => ((Real.exp (φ x) * r x : ℝ) : ℂ)) * d.G *
    diagonal (fun x => ((Real.exp (-φ x) * r x : ℝ) : ℂ))

/-- `D_x = √(βy_x)/r_x`, the ratio of the current scale and the frozen one. -/
def conjActiveDil_D (d : RespData l) (r : Site l → ℝ) (x : Site l) : ℝ :=
  Real.sqrt (d.β * d.y x) / r x

/-- The insertion `diag(D)W𝒱W⁻¹diag(D)`, `W = e^φ`, of §8.4.1. -/
def conjActiveDil_J (d : RespData l) (φ r : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  diagonal (fun x => ((Real.exp (φ x) * conjActiveDil_D d r x : ℝ) : ℂ)) * d.Vc *
    diagonal (fun x => ((Real.exp (-φ x) * conjActiveDil_D d r x : ℝ) : ℂ))

/-- The noise direction `−D_x²ξ(j)_x` of `M`. -/
def conjActiveDil_b (d : RespData l) (r : Site l → ℝ) (j x : Site l) : ℂ :=
  -(((conjActiveDil_D d r x) ^ 2 : ℝ) : ℂ) * d.ξ j x

section Resp

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}

/-- A state of the domain is a positive solution with a gap. -/
theorem conjActiveDil_root (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    ∃ q, IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q (rootField' H0 E γ p) := by
  obtain ⟨ν, q, hν⟩ := hp
  exact ⟨q, by rw [(rootField_eq' hH hν hγ).2]; exact hν⟩

omit [NeZero l] in
private theorem dil_respHam (hH : RealSym H0) (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
  by_cases h : x = z
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- The state data on the domain are those of a positive solution. -/
theorem conjActiveDil_rootState (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) : RootState (stateData' H0 E γ p) := by
  obtain ⟨q, hq⟩ := conjActiveDil_root hH hγ hp
  exact ⟨mul_pos hγ (Real.exp_pos _), one_div_pos.2 hγ, respHam' H0 p.1, E, dil_respHam hH _,
    hq.1, rfl⟩

private theorem dil_nu_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' a) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  exact (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) a).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)

private theorem dil_dom_nhds (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) : ∀ᶠ p' in nhds p, p' ∈ rootDomain' H0 E γ :=
  ((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp

private theorem dil_y_pos (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a : Site l) : 0 < (rootField' H0 E γ p a).im := by
  obtain ⟨q, hq⟩ := conjActiveDil_root hH hγ hp
  exact hq.1.2.2 a

/-- The noise and the generator of the resolvent entries: `n_jG = diag(R)N(j)diag(R)`,
`𝓛G = diag(R)C𝒱C diag(R)` with `R_x = (βy_x)^{−1/2}` (the form (8.12) in the coordinates of
§8.4.1). -/
theorem conjActiveDil_G_response (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ)
    (hG : ∀ a b, ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p) (a b : Site l) :
    let d := stateData' H0 E γ p
    let R : Site l → ℂ := fun x => (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ)
    (∀ j, noiseCoef γ (fun p' => stateG' H0 E γ p' a b) p j = R a * d.Nxi j a b * R b) ∧
      gen γ (fun p' => stateG' H0 E γ p' a b) p = R a * (d.C * d.Vc * d.C) a b * R b := by
  intro d R
  have hβ : ∀ s, 0 < remVar γ s := fun s => mul_pos hγ (Real.exp_pos _)
  -- the functions `X = βy` and `R = X^{−1/2}`
  set X : Site l → (Site l → ℝ) × ℝ → ℂ := fun x p' =>
    ((remVar γ p'.2 : ℝ) : ℂ) * (((rootField' H0 E γ p' x).im : ℝ) : ℂ) with hXdef
  set Rf : Site l → (Site l → ℝ) × ℝ → ℂ := fun x p' =>
    (((Real.sqrt (remVar γ p'.2 * (rootField' H0 E γ p' x).im))⁻¹ : ℝ) : ℂ) with hRdef
  have hβs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2) p :=
    (dil_contDiff_remVar γ).contDiffAt
  have hβc : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hβs
  have hys : ∀ x, ContDiffAt ℝ 2 (fun p' => (rootField' H0 E γ p' x).im) p := fun x =>
    Complex.imCLM.contDiff.contDiffAt.comp p (dil_nu_smooth hH hγ hp x)
  have hyc : ∀ x, ContDiffAt ℝ 2 (fun p' => (((rootField' H0 E γ p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p (hys x)
  have hXs : ∀ x, ContDiffAt ℝ 2 (X x) p := fun x => hβc.mul (hyc x)
  have hRs : ∀ x, ContDiffAt ℝ 2 (Rf x) p := fun x => by
    have hpos := mul_pos (hβ p.2) (dil_y_pos hH hγ hp x)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (((hβs.mul (hys x)).sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne')
  -- the responses of `X`
  have hyn : ∀ x j, noiseCoef γ (fun p' => (((rootField' H0 E γ p' x).im : ℝ) : ℂ)) p j =
      ((d.y x * (d.u j x).im : ℝ) : ℂ) := fun x j => by
    have h := dil_nz_clm γ conjActiveDil_im (dil_nu_smooth hH hγ hp x) j
    rw [(rootField_response' hH hγ hp j x).1] at h
    simp only [dil_im_apply] at h
    rw [h, Complex.im_ofReal_mul]
  have hyg : ∀ x, gen γ (fun p' => (((rootField' H0 E γ p' x).im : ℝ) : ℂ)) p =
      ((d.y x * (d.v x).im : ℝ) : ℂ) := fun x => by
    have h := dil_gen_clm γ conjActiveDil_im (dil_nu_smooth hH hγ hp x)
    rw [(rootField_response' hH hγ hp x x).2] at h
    simp only [dil_im_apply] at h
    rw [h, Complex.im_ofReal_mul]
  have hXp : ∀ x, X x p = ((remVar γ p.2 : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) := fun x => rfl
  have hXn : ∀ x j, noiseCoef γ (X x) p j = X x p * ((d.u j x).im : ℂ) := fun x j => by
    rw [(gen_prod_rule hγ hβc (hyc x)).1 j, (dil_beta γ p).1 j, hyn, hXp]
    push_cast
    ring
  have hXg : ∀ x, gen γ (X x) p = X x p * (((d.v x).im : ℂ) - 1) := fun x => by
    rw [(gen_prod_rule hγ hβc (hyc x)).2, (dil_beta γ p).2, hyg, hXp]
    simp only [(dil_beta γ p).1, zero_mul, Finset.sum_const_zero]
    push_cast
    rw [show (rootField' H0 E γ p x).im = d.y x from rfl]
    ring
  have hRX : ∀ x, ∀ᶠ p' in nhds p, Rf x p' * Rf x p' * X x p' = 1 := fun x => by
    filter_upwards [dil_dom_nhds hH hγ hp] with p' hp'
    have hpos := mul_pos (hβ p'.2) (dil_y_pos hH hγ hp' x)
    have h1 := Real.mul_self_sqrt hpos.le
    simp only [hRdef, hXdef]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [← mul_inv, h1, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hRr := fun x => dil_invSqrt hγ (hRs x) (hXs x) (hRX x) (hXn x) (hXg x)
  -- `G = diag(R)C diag(R)` near `p`
  have hCG : ∀ p' ∈ rootDomain' H0 E γ, stateG' H0 E γ p' a b =
      (stateData' H0 E γ p').C a b * (Rf a p' * Rf b p') := fun p' hp' => by
    have hya := dil_y_pos hH hγ hp' a
    have hyb := dil_y_pos hH hγ hp' b
    have hb := hβ p'.2
    have e : (stateData' H0 E γ p').C a b = ((remVar γ p'.2 : ℝ) : ℂ) *
        ((Real.sqrt (rootField' H0 E γ p' a).im : ℝ) : ℂ) * stateG' H0 E γ p' a b *
        ((Real.sqrt (rootField' H0 E γ p' b).im : ℝ) : ℂ) := rfl
    rw [e]
    simp only [hRdef]
    rw [Real.sqrt_mul hb.le, Real.sqrt_mul hb.le]
    have h1 := (Real.sqrt_pos.2 hya).ne'
    have h2 := (Real.sqrt_pos.2 hyb).ne'
    have h3 := (Real.sqrt_pos.2 hb).ne'
    have h1' : ((Real.sqrt (rootField' H0 E γ p' a).im : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 h1
    have h2' : ((Real.sqrt (rootField' H0 E γ p' b).im : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 h2
    have h3' : ((Real.sqrt (remVar γ p'.2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3
    have h4 : ((remVar γ p'.2 : ℝ) : ℂ) =
        ((Real.sqrt (remVar γ p'.2) : ℝ) : ℂ) * ((Real.sqrt (remVar γ p'.2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb.le]
    rw [h4]
    push_cast
    field_simp
  have hCs : ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C a b) p := by
    have hs : ∀ x, ContDiffAt ℝ 2
        (fun p' => ((Real.sqrt (rootField' H0 E γ p' x).im : ℝ) : ℂ)) p := fun x =>
      Complex.ofRealCLM.contDiff.contDiffAt.comp p ((hys x).sqrt (dil_y_pos hH hγ hp x).ne')
    exact ((hβc.mul (hs a)).mul (hG a b)).mul (hs b)
  have hev : (fun p' => stateG' H0 E γ p' a b) =ᶠ[nhds p]
      fun p' => (stateData' H0 E γ p').C a b * (Rf a p' * Rf b p') := by
    filter_upwards [dil_dom_nhds hH hγ hp] with p' hp'
    exact hCG p' hp'
  have hRR := gen_prod_rule hγ (hRs a) (hRs b)
  have hP := gen_prod_rule hγ hCs ((hRs a).mul (hRs b))
  have hRp : ∀ x, Rf x p = R x := fun x => rfl
  have hN : ∀ j, noiseCoef γ (fun p' => (stateData' H0 E γ p').C a b) p j = d.Nxi j a b +
      (((d.u j a).im : ℂ) + ((d.u j b).im : ℂ)) / 2 * d.C a b := fun j => by
    rw [(C_response' hH hγ hp j a b).1]
    push_cast
    rfl
  refine ⟨fun j => ?_, ?_⟩
  · rw [loc_nz_congr γ hev j, hP.1 j, hRR.1 j, hN, (hRr a).1 j, (hRr b).1 j, hRp, hRp]
    change _ + d.C a b * _ = _
    ring
  · rw [loc_gen_congr γ hev, hP.2, hRR.2, (C_response' hH hγ hp a a b).2, (hRr a).2, (hRr b).2]
    simp only [hRR.1, hN, (hRr a).1, (hRr b).1, hRp]
    have s1 : ∑ j, -(R a * ((d.u j a).im : ℂ)) / 2 * (-(R b * ((d.u j b).im : ℂ)) / 2) =
        R a * R b / 4 * ∑ j, ((d.u j a).im : ℂ) * ((d.u j b).im : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ j, (d.Nxi j a b + (((d.u j a).im : ℂ) + ((d.u j b).im : ℂ)) / 2 * d.C a b) *
        (-(R a * ((d.u j a).im : ℂ)) / 2 * R b + R a * (-(R b * ((d.u j b).im : ℂ)) / 2)) =
        -(R a * R b / 2) * (∑ j, (((d.u j a).im : ℂ) + ((d.u j b).im : ℂ)) * d.Nxi j a b) -
          R a * R b / 4 * d.C a b * ((∑ j, ((d.u j a).im : ℂ) ^ 2) + (∑ j, ((d.u j b).im : ℂ) ^ 2) +
            2 * ∑ j, ((d.u j a).im : ℂ) * ((d.u j b).im : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s3 : ((∑ i, ((d.u i a).im - (d.u i b).im) ^ 2 : ℝ) : ℂ) =
        (∑ j, ((d.u j a).im : ℂ) ^ 2) + (∑ j, ((d.u j b).im : ℂ) ^ 2) -
            2 * ∑ j, ((d.u j a).im : ℂ) * ((d.u j b).im : ℂ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [s1, s2]
    have s4 : ((((d.v a).im + (d.v b).im) / 2 -
        (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) : ℂ) =
        (((d.v a).im : ℂ) + ((d.v b).im : ℂ)) / 2 -
          ((∑ j, ((d.u j a).im : ℂ) ^ 2) + (∑ j, ((d.u j b).im : ℂ) ^ 2) -
            2 * ∑ j, ((d.u j a).im : ℂ) * ((d.u j b).im : ℂ)) / 8 := by
      rw [← s3]
      push_cast
      ring
    have s5 : ∑ i, ((((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b) =
        ∑ j, (((d.u j a).im : ℂ) + ((d.u j b).im : ℂ)) * d.Nxi j a b :=
      Finset.sum_congr rfl fun j _ => by push_cast; ring
    change (-d.C a b + (d.C * d.Vc * d.C) a b + ((((d.v a).im + (d.v b).im) / 2 -
        (∑ i, ((d.u i a).im - (d.u i b).im) ^ 2) / 8 : ℝ) : ℂ) * d.C a b +
        (∑ i, ((((d.u i a).im + (d.u i b).im : ℝ) : ℂ) * d.Nxi i a b)) / 2) * (R a * R b) +
        d.C a b * _ + _ = _
    rw [s4, s5]
    ring

end Resp

/-! ### The Hermitian dilation -/

section Dilation

/-- `dil M · dil K* · dil M = dil(MKM)`. -/
theorem conjActiveDil_dil_mul (M K : Matrix (Site l) (Site l) ℂ) :
    dil M * dil Kᴴ * dil M = dil (M * K * M) := by
  simp only [dil, fromBlocks_multiply, conjTranspose_conjTranspose, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, conjTranspose_mul, Matrix.mul_assoc]

omit [NeZero l] in
/-- The dilation is Hermitian. -/
theorem conjActiveDil_dil_herm (T : Matrix (Site l) (Site l) ℂ) : (dil T).IsHermitian := by
  unfold dil
  rw [Matrix.isHermitian_fromBlocks_iff]
  exact ⟨isHermitian_zero, rfl, conjTranspose_conjTranspose T, isHermitian_zero⟩

/-- `‖T*‖ ≤ t` from `‖T‖ ≤ t`. -/
theorem conjActiveDil_conjTranspose {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe T t) : OpNormLe Tᴴ t := by
  open scoped Matrix.Norms.L2Operator in
  rw [lateSmoothSteps_opNormLe_iff ht] at h ⊢
  rwa [Matrix.l2_opNorm_conjTranspose]

private theorem dil_mulVec_inl (T : Matrix (Site l) (Site l) ℂ) (x : Site l ⊕ Site l → ℂ)
    (a : Site l) : (dil T *ᵥ x) (Sum.inl a) = (T *ᵥ fun b => x (Sum.inr b)) a := by
  simp [dil, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem dil_mulVec_inr (T : Matrix (Site l) (Site l) ℂ) (x : Site l ⊕ Site l → ℂ)
    (a : Site l) : (dil T *ᵥ x) (Sum.inr a) = (Tᴴ *ᵥ fun b => x (Sum.inl b)) a := by
  simp [dil, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `‖dil T‖ ≤ t` exactly when `‖T‖ ≤ t`. -/
theorem conjActiveDil_opLe2_iff {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpLe2 (dil T) t ↔ OpNormLe T t := by
  constructor
  · intro h x
    have h1 := h (Sum.elim (fun _ => 0) x)
    simp only [Fintype.sum_sum_type, dil_mulVec_inl, dil_mulVec_inr, Sum.elim_inl,
      Sum.elim_inr] at h1
    have h2 : (Tᴴ *ᵥ fun _ : Site l => (0 : ℂ)) = 0 := Matrix.mulVec_zero _
    simpa [h2] using h1
  · intro h x
    simp only [Fintype.sum_sum_type, dil_mulVec_inl, dil_mulVec_inr]
    have h1 := h fun b => x (Sum.inr b)
    have h2 := conjActiveDil_conjTranspose ht h fun b => x (Sum.inl b)
    linarith

/-- The Hermitian dilation of the noise directions, `B_j = dil(diag(b_j)*)`. -/
def conjActiveDil_B (d : RespData l) (r : Site l → ℝ) (j : Site l) :
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
  dil (diagonal (conjActiveDil_b d r j))ᴴ

private theorem dil_nz_dil (γ : ℝ) {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ a b, ContDiffAt ℝ 2 (fun p' => F p' a b) p) (j : Site l)
    {N : Matrix (Site l) (Site l) ℂ}
    (hN : ∀ a b, noiseCoef γ (fun p' => F p' a b) p j = N a b) (v v' : Site l ⊕ Site l) :
    noiseCoef γ (fun p' => dil (F p') v v') p j = dil N v v' := by
  rcases v with a | a <;> rcases v' with b | b
  · simp [dil, noiseCoef]
  · simpa [dil] using hN a b
  · have h := dil_nz_clm γ conjActiveDil_conj (hF b a) j
    rw [hN] at h
    simpa [dil, dil_conj_apply] using h
  · simp [dil, noiseCoef]

private theorem dil_gen_dil (γ : ℝ) {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ a b, ContDiffAt ℝ 2 (fun p' => F p' a b) p)
    {N : Matrix (Site l) (Site l) ℂ}
    (hN : ∀ a b, gen γ (fun p' => F p' a b) p = N a b) (v v' : Site l ⊕ Site l) :
    gen γ (fun p' => dil (F p') v v') p = dil N v v' := by
  rcases v with a | a <;> rcases v' with b | b
  · simp [dil, gen, iteratedFDeriv_const_of_ne two_ne_zero]
  · simpa [dil] using hN a b
  · have h := dil_gen_clm γ conjActiveDil_conj (hF b a)
    rw [hN] at h
    simpa [dil, dil_conj_apply] using h
  · simp [dil, gen, iteratedFDeriv_const_of_ne two_ne_zero]

end Dilation

/-! ### The conjugated resolvent through `C` -/

section Algebra

/-- `M = diag(D⁻¹)WCW⁻¹diag(D⁻¹)`. -/
theorem conjActiveDil_M_apply (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (φ r : Site l → ℝ) (hr : ∀ x, 0 < r x) (a b : Site l) :
    conjActiveDil_M d φ r a b = (((conjActiveDil_D d r a)⁻¹ : ℝ) : ℂ) *
      conjActiveCol_T d φ a b * (((conjActiveDil_D d r b)⁻¹ : ℝ) : ℂ) := by
  have h0 := (Real.sqrt_pos.2 hβ).ne'
  have ha := (Real.sqrt_pos.2 (hy a)).ne'
  have hb := (Real.sqrt_pos.2 (hy b)).ne'
  have hra := (hr a).ne'
  have hrb := (hr b).ne'
  have e : (d.β : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  simp only [conjActiveDil_M, conjActiveCol_T, mul_diagonal, diagonal_mul, conjActiveDil_D,
    RespData.C, Matrix.of_apply, Real.sqrt_mul hβ.le]
  rw [e]
  have h0' : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  have ha' : ((Real.sqrt (d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hb' : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb
  push_cast
  field_simp

private theorem dil_D_pos (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) (r : Site l → ℝ)
    (hr : ∀ x, 0 < r x) (x : Site l) : 0 < conjActiveDil_D d r x :=
  div_pos (Real.sqrt_pos.2 (mul_pos hβ (hy x))) (hr x)

private theorem dil_D_sq (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x) (r : Site l → ℝ)
    (x : Site l) : conjActiveDil_D d r x ^ 2 = d.β * d.y x / r x ^ 2 := by
  rw [conjActiveDil_D, div_pow, Real.sq_sqrt (mul_pos hβ (hy x)).le]

/-- `M` as a product of diagonal matrices and `C`. -/
private theorem dil_M_eq (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (φ r : Site l → ℝ) (hr : ∀ x, 0 < r x) :
    conjActiveDil_M d φ r =
      diagonal (fun x => ((Real.exp (φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) * d.C *
      diagonal (fun x => ((Real.exp (-φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) := by
  ext a b
  rw [conjActiveDil_M_apply d hβ hy φ r hr]
  simp only [conjActiveCol_T, mul_diagonal, diagonal_mul]
  push_cast
  ring

private theorem dil_exp_neg (t : ℝ) : ((Real.exp (-t) : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  simp

/-- `M diag(b_j)M = diag(e^φD⁻¹)N(j)diag(e^{−φ}D⁻¹)`. -/
private theorem dil_MbM (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (φ r : Site l → ℝ) (hr : ∀ x, 0 < r x) (j : Site l) :
    conjActiveDil_M d φ r * diagonal (conjActiveDil_b d r j) * conjActiveDil_M d φ r =
      diagonal (fun x => ((Real.exp (φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) * d.Nxi j *
      diagonal (fun x => ((Real.exp (-φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) := by
  rw [dil_M_eq d hβ hy φ r hr, RespData.Nxi]
  set L := diagonal (fun x => ((Real.exp (φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) with hL
  set R := diagonal (fun x => ((Real.exp (-φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) with hR
  have e : R * diagonal (conjActiveDil_b d r j) * L = -diagonal (d.ξ j) := by
    rw [hR, hL, diagonal_mul_diagonal, diagonal_mul_diagonal,
      show -diagonal (d.ξ j) = diagonal (fun x => -d.ξ j x) from diagonal_neg _]
    congr 1
    funext x
    have hD : ((conjActiveDil_D d r x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (dil_D_pos d hβ hy r hr x).ne'
    have hx := dil_exp_neg (φ x)
    simp only [conjActiveDil_b]
    push_cast at hx ⊢
    field_simp
    linear_combination (-(d.ξ j x)) * hx
  calc L * d.C * R * diagonal (conjActiveDil_b d r j) * (L * d.C * R) =
        L * d.C * (R * diagonal (conjActiveDil_b d r j) * L) * d.C * R := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [e]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- `MJM = diag(e^φD⁻¹)C𝒱C diag(e^{−φ}D⁻¹)`. -/
private theorem dil_MJM (d : RespData l) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (φ r : Site l → ℝ) (hr : ∀ x, 0 < r x) :
    conjActiveDil_M d φ r * conjActiveDil_J d φ r * conjActiveDil_M d φ r =
      diagonal (fun x => ((Real.exp (φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) *
        (d.C * d.Vc * d.C) *
      diagonal (fun x => ((Real.exp (-φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) := by
  rw [dil_M_eq d hβ hy φ r hr, conjActiveDil_J]
  set L := diagonal (fun x => ((Real.exp (φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) with hL
  set R := diagonal (fun x => ((Real.exp (-φ x) * (conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) with hR
  have hD : ∀ x, ((conjActiveDil_D d r x : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (dil_D_pos d hβ hy r hr x).ne'
  have e1 : R * diagonal (fun x => ((Real.exp (φ x) * conjActiveDil_D d r x : ℝ) : ℂ)) = 1 := by
    rw [hR, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    have h1 := hD x
    have hx := dil_exp_neg (φ x)
    push_cast at hx ⊢
    field_simp
    linear_combination hx
  have e2 : diagonal (fun x => ((Real.exp (-φ x) * conjActiveDil_D d r x : ℝ) : ℂ)) * L = 1 := by
    rw [hL, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    have h1 := hD x
    have hx := dil_exp_neg (φ x)
    push_cast at hx ⊢
    field_simp
    linear_combination hx
  set P := diagonal (fun x => ((Real.exp (φ x) * conjActiveDil_D d r x : ℝ) : ℂ))
  set S := diagonal (fun x => ((Real.exp (-φ x) * conjActiveDil_D d r x : ℝ) : ℂ))
  calc L * d.C * R * (P * d.Vc * S) * (L * d.C * R) =
        L * d.C * (R * P) * d.Vc * (S * L) * d.C * R := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [e1, e2]
      simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- (8.12) for the dilation `Z = dil M` along the root field of the base matrix `H₀`: at a state of
the domain where the resolvent is `C²`, `n_jZ = ZB_jZ` and `𝓛Z = ZJ'Z`, with
`B_j = dil(diag(b_j)*)`, `J' = dil(J*)`. -/
theorem conjActiveDil_response {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (hG : ∀ a b, ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p) (φ r : Site l → ℝ)
    (hr : ∀ x, 0 < r x) (v v' : Site l ⊕ Site l) :
    let d := stateData' H0 E γ p
    let Z := fun p' => dil (conjActiveDil_M (stateData' H0 E γ p') φ r)
    (∀ j, noiseCoef γ (fun p' => Z p' v v') p j = (Z p * conjActiveDil_B d r j * Z p) v v') ∧
      gen γ (fun p' => Z p' v v') p = (Z p * dil (conjActiveDil_J d φ r)ᴴ * Z p) v v' := by
  intro d Z
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ x, 0 < d.y x := fun x => dil_y_pos hH hγ hp x
  have hM : ∀ a b, (fun p' => conjActiveDil_M (stateData' H0 E γ p') φ r a b) = fun p' =>
      (((Real.exp (φ a) * r a : ℝ) : ℂ) * ((Real.exp (-φ b) * r b : ℝ) : ℂ)) *
        stateG' H0 E γ p' a b := fun a b => by
    funext p'
    simp only [conjActiveDil_M, mul_diagonal, diagonal_mul, stateData']
    ring
  have hMs : ∀ a b, ContDiffAt ℝ 2
      (fun p' => conjActiveDil_M (stateData' H0 E γ p') φ r a b) p := fun a b => by
    rw [hM]
    exact contDiffAt_const.mul (hG a b)
  have hR : ∀ x, ((r x : ℝ) : ℂ) * (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) =
      (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ) := fun x => by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [conjActiveDil_D, inv_div, div_eq_mul_inv]
  refine ⟨fun j => ?_, ?_⟩
  · change _ = (dil _ * dil _ * dil _ : Matrix _ _ ℂ) v v'
    rw [conjActiveDil_dil_mul, dil_MbM d hβ hy φ r hr j]
    refine dil_nz_dil γ hMs j (fun a b => ?_) v v'
    rw [hM, dil_nz_smul γ _ (hG a b), (conjActiveDil_G_response hH hγ hp hG a b).1 j]
    simp only [mul_diagonal, diagonal_mul]
    push_cast [← hR]
    ring
  · change _ = (dil _ * dil _ * dil _ : Matrix _ _ ℂ) v v'
    rw [conjActiveDil_dil_mul, dil_MJM d hβ hy φ r hr]
    refine dil_gen_dil γ hMs (fun a b => ?_) v v'
    rw [hM, dil_gen_smul γ _ (hG a b), (conjActiveDil_G_response hH hγ hp hG a b).2]
    simp only [mul_diagonal, diagonal_mul]
    push_cast [← hR]
    ring

end Algebra

/-! ### The gate conditions at one state -/

/-- The fourth-norm bounds (14.15) [wa:active] in the masses `W_x = Kc_x`, a form invariant under
the scaling of the state: `‖Te_x‖² ≤ 2W_x`, `∑_a|(Tv)_a|⁴/W_a ≤ σ⁴‖v‖⁴` and
`∑_a|T_ax|⁴/W_a ≤ σ⁴W_x²`. -/
def ConjActiveDil_Four (W : Site l → ℝ) (σ : ℝ) (T : Matrix (Site l) (Site l) ℂ) : Prop :=
  (∀ x, ∑ z, ‖T z x‖ ^ 2 ≤ 2 * W x) ∧
    (∀ v : Site l → ℂ, ∑ a, ‖(T *ᵥ v) a‖ ^ 4 / W a ≤ σ ^ 4 * (∑ x, ‖v x‖ ^ 2) ^ 2) ∧
    ∀ x, ∑ a, ‖T a x‖ ^ 4 / W a ≤ σ ^ 4 * W x ^ 2

/-- The conditions at a state `d` under which the barriers of §8.4 apply to the dilation of `M` for
the frozen exponent `φ`, the frozen scale `r` and the frozen masses `w`: the scales and masses agree
with the frozen ones up to `κ`, the bounds (14.15) [wa:active] hold for both signs of `φ`,
`‖Q‖ ≤ 1/4`, `‖𝒱‖ ≤ V₀` and `J₀/K ≤ ε`. -/
structure ConjActiveDil_Gate (d : RespData l) (φ r w : Site l → ℝ) (κ σ V₀ ε : ℝ) : Prop where
  scale : ∀ x, κ⁻¹ * r x ^ 2 ≤ d.β * d.y x ∧ d.β * d.y x ≤ κ * r x ^ 2
  mass : ∀ x, κ⁻¹ * w x ≤ d.m * d.mass x ∧ d.m * d.mass x ≤ κ * w x
  pos : ConjActiveDil_Four (fun x => d.m * d.mass x) σ (conjActiveCol_T d φ)
  neg : ConjActiveDil_Four (fun x => d.m * d.mass x) σ (conjActiveCol_T d fun x => -φ x)
  gap : OpNormLe (analyticQ d.G d.β) (1 / 4)
  drift : OpNormLe d.Vc V₀
  energy : d.J 0 ≤ ε * d.m

section Gate

private theorem dil_wNorm_four (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

private theorem dil_wNorm_two (c : Site l → ℝ) (u : Site l → ℂ) :
    wNorm 2 c u = Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

private theorem dil_wNorm_nonneg {p : ℝ} {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (u : Site l → ℂ) : 0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The scale-free fourth-norm bounds from the bounds (14.15) [wa:active] with constant
`t ≤ K^{1/4}σ`. -/
theorem conjActiveDil_four {c : Site l → ℝ} {K t σ : ℝ} {T : Matrix (Site l) (Site l) ℂ}
    (hK : 0 < K) (hc : ∀ x, 0 < c x) (ht : t ≤ K ^ (1 / 4 : ℝ) * σ)
    (h : ConjActiveCol_Bound c K 2 t T) : ConjActiveDil_Four (fun x => K * c x) σ T := by
  obtain ⟨h1, h2, h3⟩ := h
  have hK4 : (K ^ (1 / 4 : ℝ)) ^ 4 = K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]
    norm_num
  have key : ∀ (u : Site l → ℂ) (S : ℝ), 0 ≤ S → wNorm 4 c u ≤ t * Real.sqrt S →
      ∑ a, ‖u a‖ ^ 4 / (K * c a) ≤ σ ^ 4 * S ^ 2 := fun u S hS hu => by
    have h4 : wNorm 4 c u ≤ K ^ (1 / 4 : ℝ) * σ * Real.sqrt S :=
      hu.trans (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
    have h5 := pow_le_pow_left₀ (dil_wNorm_nonneg hc u) h4 4
    rw [dil_wNorm_four c hc, mul_pow, mul_pow, hK4,
      show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, Real.sq_sqrt hS] at h5
    have e : ∑ a, ‖u a‖ ^ 4 / (K * c a) = K⁻¹ * ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have := (hc a).ne'
      field_simp
    rw [e]
    calc K⁻¹ * ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 ≤ K⁻¹ * (K * σ ^ 4 * S ^ 2) :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hK.le)
      _ = σ ^ 4 * S ^ 2 := by field_simp
  exact ⟨h1, fun v => key _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (h2 v),
    fun x => key _ _ (mul_pos hK (hc x)).le (h3 x)⟩

private theorem dil_state (d : RespData l) (hd : RootState d) :
    0 < d.β ∧ 0 < d.m ∧ (∀ x, 0 < d.y x) ∧ (∀ x, 0 < d.mass x) ∧ (∀ x z, d.G z x = d.G x z) := by
  obtain ⟨-, -, -, -, hmass, -, -⟩ := field_markov d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  refine ⟨hβ, hm, fun x => hν.2.2 x, hmass, fun x z => ?_⟩
  rw [hG]
  exact root_resolvent_symm hH.1 hH.2 hν.1 x z

/-- `M*` is the entrywise conjugate of the matrix with the opposite exponent. -/
private theorem dil_M_star (d : RespData l) (hG : ∀ x z, d.G z x = d.G x z) (φ r : Site l → ℝ)
    (a b : Site l) :
    (conjActiveDil_M d φ r)ᴴ a b = star (conjActiveDil_M d (fun x => -φ x) r a b) := by
  simp only [conjTranspose_apply, conjActiveDil_M, mul_diagonal, diagonal_mul, neg_neg]
  rw [hG a b]
  congr 1
  ring

private theorem dil_norm_ofReal {t : ℝ} (ht : 0 ≤ t) : ‖((t : ℝ) : ℂ)‖ = t := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

/-- The column and operator bounds of `M` with frozen masses from those of `T` with the current
ones. -/
private theorem dil_M_four (d : RespData l) (hd : RootState d) (φ r w : Site l → ℝ) {κ σ : ℝ}
    (hκ : 1 ≤ κ) (hr : ∀ x, 0 < r x) (hw : ∀ x, 0 < w x)
    (hsc : ∀ x, κ⁻¹ * r x ^ 2 ≤ d.β * d.y x)
    (hms : ∀ x, d.m * d.mass x ≤ κ * w x)
    (h : ConjActiveDil_Four (fun x => d.m * d.mass x) σ (conjActiveCol_T d φ)) :
    (∀ x, ∑ z, ‖conjActiveDil_M d φ r z x‖ ^ 2 ≤ 2 * κ ^ 3 * w x) ∧
      (∀ v : Site l → ℂ, ∑ a, ‖(conjActiveDil_M d φ r *ᵥ v) a‖ ^ 4 / w a ≤
        κ ^ 5 * σ ^ 4 * (∑ x, ‖v x‖ ^ 2) ^ 2) ∧
      ∀ x, ∑ a, ‖conjActiveDil_M d φ r a x‖ ^ 4 / w a ≤ κ ^ 7 * σ ^ 4 * w x ^ 2 := by
  obtain ⟨hβ, hm, hy, hc, -⟩ := dil_state d hd
  obtain ⟨h1, h2, h3⟩ := h
  have hκ0 : 0 < κ := by linarith
  have hD0 := fun x => dil_D_pos d hβ hy r hr x
  set D := conjActiveDil_D d r with hDdef
  -- `D^{−2} ≤ κ`
  have hD2 : ∀ x, (D x)⁻¹ ^ 2 ≤ κ := fun x => by
    rw [inv_pow, hDdef, dil_D_sq d hβ hy, inv_div, div_le_iff₀ (mul_pos hβ (hy x))]
    have := hsc x
    rwa [inv_mul_le_iff₀ hκ0] at this
  have hD4 : ∀ x, (D x)⁻¹ ^ 4 ≤ κ ^ 2 := fun x => by
    calc (D x)⁻¹ ^ 4 = ((D x)⁻¹ ^ 2) ^ 2 := by ring
      _ ≤ κ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hD2 x) 2
  have hDi : ∀ x, 0 ≤ (D x)⁻¹ := fun x => (inv_pos.2 (hD0 x)).le
  have hW : ∀ x, 0 < d.m * d.mass x := fun x => mul_pos hm (hc x)
  -- `1/w ≤ κ/W`
  have hwW : ∀ x, 1 / w x ≤ κ / (d.m * d.mass x) := fun x => by
    rw [div_le_div_iff₀ (hw x) (hW x), one_mul]
    exact hms x
  have hMn : ∀ a b, ‖conjActiveDil_M d φ r a b‖ =
      (D a)⁻¹ * ‖conjActiveCol_T d φ a b‖ * (D b)⁻¹ := fun a b => by
    rw [conjActiveDil_M_apply d hβ hy φ r hr, norm_mul, norm_mul, dil_norm_ofReal (hDi a),
      dil_norm_ofReal (hDi b)]
  refine ⟨fun x => ?_, fun v => ?_, fun x => ?_⟩
  · calc ∑ z, ‖conjActiveDil_M d φ r z x‖ ^ 2 ≤
          ∑ z, κ ^ 2 * ‖conjActiveCol_T d φ z x‖ ^ 2 := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [hMn, mul_pow, mul_pow]
          calc (D z)⁻¹ ^ 2 * ‖conjActiveCol_T d φ z x‖ ^ 2 * (D x)⁻¹ ^ 2 =
                (D z)⁻¹ ^ 2 * (D x)⁻¹ ^ 2 * ‖conjActiveCol_T d φ z x‖ ^ 2 := by ring
            _ ≤ κ * κ * ‖conjActiveCol_T d φ z x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hD2 z) (hD2 x) (sq_nonneg _) hκ0.le)
                  (sq_nonneg _)
            _ = _ := by ring
      _ = κ ^ 2 * ∑ z, ‖conjActiveCol_T d φ z x‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ κ ^ 2 * (2 * (κ * w x)) := mul_le_mul_of_nonneg_left
          ((h1 x).trans (mul_le_mul_of_nonneg_left (hms x) (by norm_num))) (sq_nonneg _)
      _ = 2 * κ ^ 3 * w x := by ring
  · set u : Site l → ℂ := fun x => (((D x)⁻¹ : ℝ) : ℂ) * v x with hu
    have e : ∀ a, (conjActiveDil_M d φ r *ᵥ v) a =
        (((D a)⁻¹ : ℝ) : ℂ) * (conjActiveCol_T d φ *ᵥ u) a := fun a => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [conjActiveDil_M_apply d hβ hy φ r hr, hu]
      ring
    have hus : ∑ x, ‖u x‖ ^ 2 ≤ κ * ∑ x, ‖v x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hu, norm_mul, dil_norm_ofReal (hDi x), mul_pow]
      exact mul_le_mul_of_nonneg_right (hD2 x) (sq_nonneg _)
    have hu0 : 0 ≤ ∑ x, ‖u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ a, ‖(conjActiveDil_M d φ r *ᵥ v) a‖ ^ 4 / w a ≤
          ∑ a, κ ^ 3 * (‖(conjActiveCol_T d φ *ᵥ u) a‖ ^ 4 / (d.m * d.mass a)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [e, norm_mul, dil_norm_ofReal (hDi a), mul_pow]
          calc (D a)⁻¹ ^ 4 * ‖(conjActiveCol_T d φ *ᵥ u) a‖ ^ 4 / w a =
                (D a)⁻¹ ^ 4 * (1 / w a) * ‖(conjActiveCol_T d φ *ᵥ u) a‖ ^ 4 := by ring
            _ ≤ κ ^ 2 * (κ / (d.m * d.mass a)) * ‖(conjActiveCol_T d φ *ᵥ u) a‖ ^ 4 :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hD4 a) (hwW a)
                  (one_div_pos.2 (hw a)).le (sq_nonneg _)) (by positivity)
            _ = _ := by ring
      _ = κ ^ 3 * ∑ a, ‖(conjActiveCol_T d φ *ᵥ u) a‖ ^ 4 / (d.m * d.mass a) := by
          rw [Finset.mul_sum]
      _ ≤ κ ^ 3 * (σ ^ 4 * (κ * ∑ x, ‖v x‖ ^ 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((h2 u).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hus 2) (by positivity)
      _ = _ := by ring
  · calc ∑ a, ‖conjActiveDil_M d φ r a x‖ ^ 4 / w a ≤
          ∑ a, κ ^ 5 * (‖conjActiveCol_T d φ a x‖ ^ 4 / (d.m * d.mass a)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hMn, mul_pow, mul_pow]
          calc (D a)⁻¹ ^ 4 * ‖conjActiveCol_T d φ a x‖ ^ 4 * (D x)⁻¹ ^ 4 / w a =
                (D a)⁻¹ ^ 4 * (D x)⁻¹ ^ 4 * (1 / w a) * ‖conjActiveCol_T d φ a x‖ ^ 4 := by ring
            _ ≤ κ ^ 2 * κ ^ 2 * (κ / (d.m * d.mass a)) * ‖conjActiveCol_T d φ a x‖ ^ 4 := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul (mul_le_mul (hD4 a) (hD4 x) (by positivity) (sq_nonneg _))
                  (hwW a) (one_div_pos.2 (hw a)).le (by positivity)
            _ = _ := by ring
      _ = κ ^ 5 * ∑ a, ‖conjActiveCol_T d φ a x‖ ^ 4 / (d.m * d.mass a) := by
          rw [Finset.mul_sum]
      _ ≤ κ ^ 5 * (σ ^ 4 * (κ * w x) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((h3 x).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hW x).le (hms x) 2) (by positivity)
      _ = _ := by ring

private theorem dil_rpow_quarter {S B : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (h : S ≤ B ^ 4) :
    S ^ (1 / 4 : ℝ) ≤ B := by
  calc S ^ (1 / 4 : ℝ) ≤ (B ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hS h (by norm_num)
    _ = B := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hB (by norm_num)

/-- The column and operator hypotheses of §8.4.2 for the dilation of `M`, with
`K₁ = 2κ³`, `C_* = κ²`. -/
theorem conjActiveDil_pairCols (d : RespData l) (hd : RootState d) {φ r w : Site l → ℝ}
    {κ σ V₀ ε : ℝ} (hκ : 1 ≤ κ) (hσ : 0 ≤ σ) (hr : ∀ x, 0 < r x) (hw : ∀ x, 0 < w x)
    (h : ConjActiveDil_Gate d φ r w κ σ V₀ ε) :
    PairCols (2 * κ ^ 3) (κ ^ 2) σ w (dil (conjActiveDil_M d φ r)) := by
  obtain ⟨-, -, -, -, hG⟩ := dil_state d hd
  have hκ0 : 0 < κ := by linarith
  obtain ⟨p1, p2, p3⟩ := dil_M_four d hd φ r w hκ hr hw (fun x => (h.scale x).1)
    (fun x => (h.mass x).2) h.pos
  obtain ⟨n1, n2, n3⟩ := dil_M_four d hd (fun x => -φ x) r w hκ hr hw (fun x => (h.scale x).1)
    (fun x => (h.mass x).2) h.neg
  have hst : ∀ a b, ‖(conjActiveDil_M d φ r)ᴴ a b‖ = ‖conjActiveDil_M d (fun x => -φ x) r a b‖ :=
    fun a b => by rw [dil_M_star d hG, norm_star]
  have hstv : ∀ (v : Site l → ℂ) a, ‖((conjActiveDil_M d φ r)ᴴ *ᵥ v) a‖ =
      ‖(conjActiveDil_M d (fun x => -φ x) r *ᵥ fun b => star (v b)) a‖ := fun v a => by
    rw [← norm_star]
    congr 1
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    exact Finset.sum_congr rfl fun b _ => by rw [dil_M_star d hG, star_star]
  have hκ4 : ∀ B : ℝ, 0 ≤ B → κ ^ 7 * B ≤ κ ^ 8 * B := fun B hB =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (by norm_num)) hB
  have hκ5 : ∀ B : ℝ, 0 ≤ B → κ ^ 5 * B ≤ κ ^ 8 * B := fun B hB =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (by norm_num)) hB
  refine ⟨fun v => ?_, fun v => ?_, fun u => ?_⟩
  · rcases v with x | x
    · simp only [Fintype.sum_sum_type, dil, fromBlocks_apply₁₁, fromBlocks_apply₂₁, pairOf,
        Sum.elim_inl, Matrix.zero_apply, hst, id]
      simpa using n1 x
    · simp only [Fintype.sum_sum_type, dil, fromBlocks_apply₁₂, fromBlocks_apply₂₂, pairOf,
        Sum.elim_inr, Matrix.zero_apply, id]
      simpa using p1 x
  · have hB : 0 ≤ κ ^ 2 * σ * Real.sqrt (w (pairOf v)) := by positivity
    have e4 : (κ ^ 2 * σ * Real.sqrt (w (pairOf v))) ^ 4 = κ ^ 8 * (σ ^ 4 * w (pairOf v) ^ 2) := by
      rw [mul_pow, mul_pow, show Real.sqrt (w (pairOf v)) ^ 4 =
        (Real.sqrt (w (pairOf v)) ^ 2) ^ 2 by ring, Real.sq_sqrt (hw _).le]
      ring
    refine dil_rpow_quarter (Finset.sum_nonneg fun a _ =>
      div_nonneg (by positivity) (hw _).le) hB ?_
    rw [e4]
    refine le_trans ?_ (hκ4 _ (by positivity))
    rw [← mul_assoc]
    rcases v with x | x
    · simp only [Fintype.sum_sum_type, dil, fromBlocks_apply₁₁, fromBlocks_apply₂₁, pairOf,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, hst, id]
      simpa using n3 x
    · simp only [Fintype.sum_sum_type, dil, fromBlocks_apply₁₂, fromBlocks_apply₂₂, pairOf,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, id]
      simpa using p3 x
  · set S := ∑ v, ‖u v‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB : 0 ≤ κ ^ 2 * σ * Real.sqrt S := by positivity
    have e4 : (κ ^ 2 * σ * Real.sqrt S) ^ 4 = κ ^ 8 * (σ ^ 4 * S ^ 2) := by
      rw [mul_pow, mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, Real.sq_sqrt hS0]
      ring
    refine dil_rpow_quarter (Finset.sum_nonneg fun a _ =>
      div_nonneg (by positivity) (hw _).le) hB ?_
    rw [e4]
    refine le_trans ?_ (hκ5 _ (by positivity))
    simp only [Fintype.sum_sum_type, dil_mulVec_inl, dil_mulVec_inr, hstv, pairOf, Sum.elim_inl,
      Sum.elim_inr, id]
    have h1 := p2 fun b => u (Sum.inr b)
    have h2 := n2 fun b => star (u (Sum.inl b))
    simp only [norm_star] at h2
    set A := ∑ x, ‖u (Sum.inl x)‖ ^ 2 with hA
    set B := ∑ x, ‖u (Sum.inr x)‖ ^ 2 with hB'
    have hSe : S = A + B := by rw [hS, Fintype.sum_sum_type]
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hks : 0 ≤ κ ^ 5 * σ ^ 4 := by positivity
    rw [hSe]
    nlinarith [mul_nonneg hks (mul_nonneg hA0 hB0)]

/-- The noise hypotheses of §8.4.2 for the dilated directions, with `C_q = 2κ³`. -/
theorem conjActiveDil_pairNoise (d : RespData l) (hd : RootState d) {φ r w : Site l → ℝ}
    {κ σ V₀ ε : ℝ} (hκ : 1 ≤ κ) (hr : ∀ x, 0 < r x) (hw : ∀ x, 0 < w x)
    (h : ConjActiveDil_Gate d φ r w κ σ V₀ ε) :
    PairNoise w (2 * κ ^ 3) (conjActiveDil_B d r) := by
  obtain ⟨hβ, hm, hy, hc, -⟩ := dil_state d hd
  have hκ0 : 0 < κ := by linarith
  have hinv : InvBound d (4 / 3) := by
    obtain ⟨h1, h2⟩ := stp_invCap h.gap
    exact (invBound_iff_opNormLe d (4 / 3) (div_pos hβ hm) hy).2 ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := warm_noiseCov (4 / 3) (by norm_num) d d 0 0 le_rfl hβ (by simp) rfl hm hy hy
    hinv
  set D := conjActiveDil_D d r with hD
  have hDs : ∀ x, D x ^ 2 ≤ κ := fun x => by
    rw [hD, dil_D_sq d hβ hy, div_le_iff₀ (by have := hr x; positivity)]
    exact (h.scale x).2
  have hent : ∀ j x, conjActiveDil_B d r j (Sum.inr x) (Sum.inl x) = -((D x ^ 2 : ℝ) : ℂ) *
      d.ξ j x := fun j x => by
    simp [conjActiveDil_B, dil, conjActiveDil_b, hD]
  have h1x : ∀ x, (d.β * d.y x / (d.β * d.y x) : ℝ) = 1 := fun x =>
    div_self (mul_pos hβ (hy x)).ne'
  simp only [h1x, Complex.ofReal_one, one_mul] at c1 c2
  have hsum : ∀ θ : Site l → ℝ, (4 / 3 : ℝ) ^ 2 * ∑ x, (-(θ x * D x ^ 2)) ^ 2 /
      (d.m * d.mass x) ≤ 2 * κ ^ 3 * ∑ x, θ x ^ 2 / w x := fun θ => by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : (D x ^ 2) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hDs x) 2
    have hW : 0 < d.m * d.mass x := mul_pos hm (hc x)
    have h2 : 1 / (d.m * d.mass x) ≤ κ / w x := by
      rw [div_le_div_iff₀ hW (hw x), one_mul]
      have := (h.mass x).1
      rwa [inv_mul_le_iff₀ hκ0] at this
    calc (4 / 3 : ℝ) ^ 2 * ((-(θ x * D x ^ 2)) ^ 2 / (d.m * d.mass x)) =
          (4 / 3 : ℝ) ^ 2 * θ x ^ 2 * ((D x ^ 2) ^ 2 * (1 / (d.m * d.mass x))) := by ring
      _ ≤ 2 * θ x ^ 2 * (κ ^ 2 * (κ / w x)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
            (mul_le_mul h1 h2 (one_div_pos.2 hW).le (sq_nonneg _)) (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨fun j => conjActiveDil_dil_herm _, fun j v v' hne => ?_, fun θ => ?_, fun θ => ?_⟩
  · rcases v with a | a <;> rcases v' with b | b
    · simp [conjActiveDil_B, dil] at hne
    · by_cases hab : a = b
      · subst hab
        exact ⟨rfl, by simp⟩
      · exact absurd (by simp [conjActiveDil_B, dil, hab]) hne
    · by_cases hab : a = b
      · subst hab
        exact ⟨rfl, by simp⟩
      · exact absurd (by simp [conjActiveDil_B, dil, diagonal_apply_ne _ hab]) hne
    · simp [conjActiveDil_B, dil] at hne
  · refine le_trans (le_of_eq ?_) ((c1 fun x => -(θ x * D x ^ 2)).trans (hsum θ))
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hent, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    ring
  · refine le_trans (le_of_eq ?_) ((c2 fun x => -(θ x * D x ^ 2)).trans (hsum θ))
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hent, ← Complex.ofReal_neg, Complex.im_ofReal_mul]
    ring

end Gate

/-! ### The insertion -/

section Insertion

private theorem dil_polySize (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) :
    ∃ M : ℝ, 1 < M ∧ PolySize d M 1 := by
  set S := ∑ x, (d.mass x + (d.mass x)⁻¹) with hS
  have hterm : ∀ x, d.mass x + (d.mass x)⁻¹ ≤ S := fun x =>
    Finset.single_le_sum (f := fun x => d.mass x + (d.mass x)⁻¹)
      (fun x _ => (add_pos (hc x) (inv_pos.2 (hc x))).le) (Finset.mem_univ x)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => (add_pos (hc x) (inv_pos.2 (hc x))).le
  have hmi := inv_pos.2 hm
  have hcard : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  set M := 2 + (Fintype.card (Site l) : ℝ) + (d.m + d.m⁻¹) + S with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M, by linarith, ?_, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.rpow_one]
    linarith
  · rw [Real.rpow_neg_one]
    exact inv_le_of_inv_le₀ (hc x) (by linarith [hterm x, hc x])
  · rw [Real.rpow_one]
    linarith [hterm x, inv_pos.2 (hc x)]
  · rw [Real.rpow_neg_one]
    exact inv_le_of_inv_le₀ hm (by linarith)
  · rw [Real.rpow_one]
    linarith

private theorem dil_T_norm (d : RespData l) (φ : Site l → ℝ) (y x : Site l) :
    ‖((Real.exp (φ y) / Real.exp (φ x) : ℝ) : ℂ) * d.C y x‖ = ‖conjActiveCol_T d φ y x‖ := by
  simp only [conjActiveCol_T, mul_diagonal, diagonal_mul]
  congr 1
  rw [Real.exp_neg, div_eq_mul_inv]
  push_cast
  ring

/-- The insertion bound of §14.6: `‖diag(D)W𝒱W⁻¹diag(D)‖ ≤ κ(V₀ + C√ε)` under the gate conditions.
In `𝒱 = diag(v) + 𝓑` the diagonal part commutes with `W`, and `W𝓑W⁻¹` is bounded by (8.2) with the
columns of `WCW⁻¹`. -/
theorem conjActiveDil_insertion :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l) (φ r w : Site l → ℝ) (κ σ V₀ ε : ℝ),
      RootState d → 1 ≤ κ → 0 ≤ V₀ → (∀ x, 0 < r x) →
      ConjActiveDil_Gate d φ r w κ σ V₀ ε →
      OpNormLe (conjActiveDil_J d φ r) (κ * (V₀ + C * Real.sqrt ε)) := by
  obtain ⟨C, hC, hW⟩ := warm_inverse (4 / 3) 1 (by norm_num) one_pos
  refine ⟨C * Real.sqrt 2 + 4, by positivity, ?_⟩
  intro l _ d φ r w κ σ V₀ ε hd hκ hV₀ hr h
  obtain ⟨hβ, hm, hy, hc, -⟩ := dil_state d hd
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  have hκ0 : 0 < κ := by linarith
  have hinv : InvBound d (4 / 3) := by
    obtain ⟨h1, h2⟩ := stp_invCap h.gap
    exact (invBound_iff_opNormLe d (4 / 3) (div_pos hβ hm) hy).2 ⟨h1, h2⟩
  obtain ⟨M, hM1, hMs⟩ := dil_polySize d hm hc
  obtain ⟨-, -, -, -, -, -, hconj⟩ := hW l H E M d hH.1 hH.2 hβ hm hM1 hν hG hinv hMs
  have hJε : Real.sqrt (d.J 0 / d.m) ≤ Real.sqrt ε :=
    Real.sqrt_le_sqrt ((div_le_iff₀ hm).2 h.energy)
  have hε0 := Real.sqrt_nonneg ε
  have hB : OpNormLe d.B (4 * Real.sqrt ε) := by
    obtain ⟨-, -, h3⟩ := resp_drift hH.1 hH.2 d hm hβ hν hG (q := 1 / 4) (by norm_num) h.gap
      (J := d.J 0) le_rfl
    intro x
    refine (h3 x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have e : (2 + 1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 = 4 := by norm_num
    rw [e]
    have := Real.sqrt_nonneg (d.J 0 / d.m)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hJε (by norm_num)) 2
  -- the conjugated kernel
  set Kw : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((Real.exp (φ x) : ℝ) : ℂ)) * d.B *
    diagonal (fun x => ((Real.exp (-φ x) : ℝ) : ℂ)) with hKw
  have hK : OpNormLe Kw (C * Real.sqrt 2 * Real.sqrt ε) := by
    intro f
    have h2 := hconj (fun x => Real.exp (φ x)) (Real.sqrt 2) 2 (fun x => Real.exp_pos _)
      (Real.one_le_sqrt.2 (by norm_num)) (by norm_num) (fun x => ?_) (fun x => ?_) f
    · rw [dil_wNorm_two, dil_wNorm_two] at h2
      have e : ∀ x, ((Real.exp (φ x) : ℝ) : ℂ) *
          (d.B *ᵥ fun y => f y / ((Real.exp (φ y) : ℝ) : ℂ)) x = (Kw *ᵥ f) x := fun x => by
        simp only [hKw, Matrix.mulVec, dotProduct, mul_diagonal, diagonal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Real.exp_neg, Complex.ofReal_inv, div_eq_mul_inv]
        ring
      simp only [e] at h2
      have hs1 : 0 ≤ ∑ a, ‖(Kw *ᵥ f) a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs2 : 0 ≤ ∑ a, ‖f a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJε (by positivity)) (Real.sqrt_nonneg _))) 2
      rwa [mul_pow, Real.sq_sqrt hs1, Real.sq_sqrt hs2] at h3
    · rw [Real.sq_sqrt (by norm_num)]
      simp only [dil_T_norm]
      exact h.pos.1 x
    · rw [Real.sq_sqrt (by norm_num)]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (h.neg.1 x)
      rw [← dil_T_norm d (fun x => -φ x)]
      congr 3
      rw [Real.exp_neg, Real.exp_neg, inv_div_inv]
  -- the diagonal part
  have hv : ∀ x, ‖d.v x‖ ≤ V₀ + 4 * Real.sqrt ε := fun x => by
    have e : d.v x = d.Vc x x - d.B x x := by
      simp [RespData.Vc]
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (runHypCaps_entry_le hV₀ h.drift x x)
      (runHypCaps_entry_le (by positivity) hB x x))
  set D := conjActiveDil_D d r with hD
  have hD0 : ∀ x, 0 < D x := fun x => dil_D_pos d hβ hy r hr x
  have hDs : ∀ x, D x ≤ Real.sqrt κ := fun x => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hD, dil_D_sq d hβ hy, div_le_iff₀ (by have := hr x; positivity)]
    exact (h.scale x).2
  have eJ : conjActiveDil_J d φ r = diagonal (fun x => ((D x : ℝ) : ℂ)) *
      (diagonal d.v + Kw) * diagonal (fun x => ((D x : ℝ) : ℂ)) := by
    ext a b
    simp only [conjActiveDil_J, hKw, mul_diagonal, diagonal_mul, Matrix.add_apply, RespData.Vc]
    by_cases hab : a = b
    · subst hab
      have hx := dil_exp_neg (φ a)
      simp only [diagonal_apply_eq]
      push_cast at hx ⊢
      linear_combination ((D a : ℂ) * (D a : ℂ) * d.v a) * hx
    · simp only [diagonal_apply_ne _ hab]
      push_cast
      ring
  rw [eJ]
  have h1 : 0 ≤ V₀ + 4 * Real.sqrt ε := by positivity
  have h2 : 0 ≤ C * Real.sqrt 2 * Real.sqrt ε := by positivity
  open scoped Matrix.Norms.L2Operator in
  rw [lateSmoothSteps_opNormLe_iff (by positivity)]
  rw [lateSmoothSteps_opNormLe_iff h2] at hK
  have nD : ‖(diagonal (fun x => ((D x : ℝ) : ℂ)) : Matrix (Site l) (Site l) ℂ)‖ ≤ Real.sqrt κ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => ?_
    rw [dil_norm_ofReal (hD0 x).le]
    exact hDs x
  have nv : ‖(diagonal d.v : Matrix (Site l) (Site l) ℂ)‖ ≤ V₀ + 4 * Real.sqrt ε := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg h1).2 hv
  calc ‖diagonal (fun x => ((D x : ℝ) : ℂ)) * (diagonal d.v + Kw) *
        diagonal (fun x => ((D x : ℝ) : ℂ))‖ ≤
        Real.sqrt κ * ((V₀ + 4 * Real.sqrt ε) + C * Real.sqrt 2 * Real.sqrt ε) * Real.sqrt κ := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) nD
          (norm_nonneg _) (by positivity))
        exact mul_le_mul nD ((norm_add_le _ _).trans (add_le_add nv hK)) (norm_nonneg _)
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt κ * Real.sqrt κ) *
        ((V₀ + 4 * Real.sqrt ε) + C * Real.sqrt 2 * Real.sqrt ε) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt hκ0.le]
      ring

end Insertion

/-! ### Caps of the derivatives of order one to three -/

section CapCalc

variable {X F' G' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- `f` is `C³` on `U` with derivatives of order `1` to `3` at most `K ≥ 0`. -/
def ConjActiveDil_Cap3 (U : Set X) (f : X → F') (K : ℝ) : Prop :=
  0 ≤ K ∧ ContDiffOn ℝ 3 f U ∧ ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ K

private theorem dil3_mono {U : Set X} {f : X → F'} {K K' : ℝ} (h : ConjActiveDil_Cap3 U f K)
    (hK : K ≤ K') :
    ConjActiveDil_Cap3 U f K' :=
  ⟨h.1.trans hK, h.2.1, fun q hq j hj => (h.2.2 q hq j hj).trans hK⟩

private theorem dil3_of_cap {U : Set X} {f : X → F'} {K : ℝ} (h : branchStep_cap U f K) :
    ConjActiveDil_Cap3 U f K :=
  ⟨h.1, h.2.1, fun q hq j hj => h.2.2 q hq j (Finset.mem_Icc.1 hj).2⟩

private theorem dil3_congr {U : Set X} (hU : IsOpen U) {f g : X → F'} {K : ℝ}
    (h : ConjActiveDil_Cap3 U f K)
    (hfg : ∀ q ∈ U, f q = g q) : ConjActiveDil_Cap3 U g K := by
  refine ⟨h.1, h.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h.2.2 q hq j hj

private theorem dil3_clm {U : Set X} (hU : IsOpen U) {f : X → F'} {K c : ℝ}
    (h : ConjActiveDil_Cap3 U f K)
    (L : F' →L[ℝ] G') (hL : ‖L‖ ≤ c) : ConjActiveDil_Cap3 U (fun q => L (f q)) (c * K) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hL
  refine ⟨mul_nonneg hc h.1, L.contDiff.comp_contDiffOn h.2.1, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := h.2.1.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca
    (by exact_mod_cast (Finset.mem_Icc.1 hj).2)).trans ?_
  exact mul_le_mul hL (h.2.2 q hq j hj) (norm_nonneg _) hc

private theorem dil3_sub {U : Set X} (hU : IsOpen U) {f g : X → F'} {K₁ K₂ : ℝ}
    (hf : ConjActiveDil_Cap3 U f K₁) (hg : ConjActiveDil_Cap3 U g K₂) :
    ConjActiveDil_Cap3 U (fun q => f q - g q) (K₁ + K₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.sub hg.2.1, fun q hq j hj => ?_⟩
  have h3 := (Finset.mem_Icc.1 hj).2
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast h3)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast h3)
  rw [show (fun q => f q - g q) = f - g from rfl, iteratedFDeriv_sub_apply h1 h2]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

private theorem dil3_const {U : Set X} (c : F') : ConjActiveDil_Cap3 U (fun _ : X => c) 0 := by
  refine ⟨le_rfl, contDiffOn_const, fun q _ j hj => ?_⟩
  rw [iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.1 hj).1; omega)]
  simp

private theorem dil3_sum {ι : Type*} {U : Set X} (hU : IsOpen U) (s : Finset ι)
    {f : ι → X → F'} {K : ℝ} (hf : ∀ i, ConjActiveDil_Cap3 U (f i) K) :
    ConjActiveDil_Cap3 U (fun q => ∑ i ∈ s, f i q) (s.card * K) := by
  classical
  have hs : ContDiffOn ℝ 3 (fun q => ∑ i ∈ s, f i q) U :=
    ContDiffOn.sum fun i _ => (hf i).2.1
  rcases s.eq_empty_or_nonempty with rfl | ⟨i0, _⟩
  · simpa using dil3_const (U := U) (0 : F')
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (hf i0).1, hs, fun q hq j hj => ?_⟩
  have h3 := (Finset.mem_Icc.1 hj).2
  rw [iteratedFDeriv_fun_sum_apply fun i _ =>
    ((hf i).2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast h3)]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i ∈ s, K := Finset.sum_le_sum fun i _ => (hf i).2.2 q hq j hj
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A continuous linear map has derivatives of order `1` to `3` at most its norm. -/
private theorem dil3_linear (U : Set X) (L : X →L[ℝ] F') {c : ℝ} (hL : ‖L‖ ≤ c) :
    ConjActiveDil_Cap3 U (fun q => L q) c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hL
  refine ⟨hc, L.contDiff.contDiffOn, fun q _ j hj => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ (fun q => L q) = fun _ => L := funext fun q => L.fderiv
  rw [e]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hL
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simpa using hc

/-- The mean value bound on a convex open set. -/
private theorem dil3_mvt {U : Set X} (hU : IsOpen U) (hUc : Convex ℝ U) {f : X → F'} {K : ℝ}
    (h : ConjActiveDil_Cap3 U f K) {p q : X} (hp : p ∈ U) (hq : q ∈ U) :
    ‖f q - f p‖ ≤ K * ‖q - p‖ :=
  hUc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun x hx => (h.2.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
    (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact h.2.2 x hx 1 (by simp)) hp hq

/-- Derivatives of the solution of `f = c − fE` with `‖E‖ ≤ 1/2`: by the Leibniz rule the term
with all derivatives on `f` is absorbed. -/
private theorem dil3_fix {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {U : Set X}
    (hU : IsOpen U) {f E : X → 𝔸} {c : 𝔸} {m K : ℝ} (hf : ContDiffOn ℝ 3 f U)
    (hE : ConjActiveDil_Cap3 U E K)
    (hK : 1 ≤ K) (hc : ‖c‖ ≤ m) (hEs : ∀ q ∈ U, ‖E q‖ ≤ 1 / 2)
    (he : ∀ q ∈ U, f q = c - f q * E q) :
    (∀ q ∈ U, ‖f q‖ ≤ 2 * m) ∧ ConjActiveDil_Cap3 U f (148 * m * K ^ 3) := by
  have hm : 0 ≤ m := (norm_nonneg _).trans hc
  have h0 : ∀ q ∈ U, ‖f q‖ ≤ 2 * m := fun q hq => by
    have h1 : ‖f q‖ ≤ ‖c‖ + ‖f q‖ * ‖E q‖ := by
      calc ‖f q‖ = ‖c - f q * E q‖ := by rw [← he q hq]
        _ ≤ ‖c‖ + ‖f q * E q‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [norm_mul_le (f q) (E q)]
    have h2 := mul_le_mul_of_nonneg_left (hEs q hq) (norm_nonneg (f q))
    linarith
  refine ⟨h0, ?_⟩
  have key : ∀ q ∈ U, ∀ n ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ n f q‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
        ‖iteratedFDeriv ℝ (n - i) E q‖ := fun q hq n hn => by
    have h3 := (Finset.mem_Icc.1 hn).2
    have h1 := (Finset.mem_Icc.1 hn).1
    have heq : f =ᶠ[nhds q] fun q => c - f q * E q :=
      Filter.eventually_of_mem (hU.mem_nhds hq) he
    have hfa : ContDiffAt ℝ n f q := (hf.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast h3)
    have hEa : ContDiffAt ℝ n E q :=
      (hE.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast h3)
    have e1 : iteratedFDeriv ℝ n f q = -iteratedFDeriv ℝ n (fun q => f q * E q) q := by
      rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds,
        show (fun q => c - f q * E q) = (fun _ => c) - (fun q => f q * E q) from rfl,
        iteratedFDeriv_sub_apply contDiffAt_const (hfa.mul hEa),
        iteratedFDeriv_const_of_ne (by omega)]
      simp
    rw [e1, norm_neg, ← iteratedFDerivWithin_of_isOpen n hU hq]
    refine (norm_iteratedFDerivWithin_mul_le hf hE.2.1 hU.uniqueDiffOn hq
      (by exact_mod_cast h3)).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [iteratedFDerivWithin_of_isOpen i hU hq, iteratedFDerivWithin_of_isOpen (n - i) hU hq]
  have hK0 : 0 ≤ K := by linarith
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  refine ⟨by positivity, hf, fun q hq j hj => ?_⟩
  have a0 : ‖iteratedFDeriv ℝ 0 f q‖ ≤ 2 * m := by
    rw [norm_iteratedFDeriv_zero]
    exact h0 q hq
  have b0 : ‖iteratedFDeriv ℝ 0 E q‖ ≤ 1 / 2 := by
    rw [norm_iteratedFDeriv_zero]
    exact hEs q hq
  have b1 := hE.2.2 q hq 1 (by simp)
  have b2 := hE.2.2 q hq 2 (by simp)
  have b3 := hE.2.2 q hq 3 (by simp)
  have k1 := key q hq 1 (by simp)
  have k2 := key q hq 2 (by simp)
  have k3 := key q hq 3 (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_one_right,
    Nat.reduceSub, show Nat.choose 3 2 = 3 from rfl, Nat.cast_ofNat, Nat.reduceAdd] at k1 k2 k3
  set f0 := ‖iteratedFDeriv ℝ 0 f q‖
  set f1 := ‖iteratedFDeriv ℝ 1 f q‖
  set f2 := ‖iteratedFDeriv ℝ 2 f q‖
  set f3 := ‖iteratedFDeriv ℝ 3 f q‖
  set e0 := ‖iteratedFDeriv ℝ 0 E q‖
  set e1 := ‖iteratedFDeriv ℝ 1 E q‖
  set e2 := ‖iteratedFDeriv ℝ 2 E q‖
  set e3 := ‖iteratedFDeriv ℝ 3 E q‖
  have n0 : 0 ≤ f0 := norm_nonneg _
  have n1 : 0 ≤ f1 := norm_nonneg _
  have n2 : 0 ≤ f2 := norm_nonneg _
  have n3 : 0 ≤ f3 := norm_nonneg _
  have t01 : ∀ e, 0 ≤ e → e ≤ K → f0 * e ≤ 2 * m * K := fun e he0 he1 =>
    mul_le_mul a0 he1 he0 (by positivity)
  have r1 : f1 ≤ 4 * m * K := by
    have := t01 e1 (norm_nonneg _) b1
    have := mul_le_mul_of_nonneg_left b0 n1
    linarith
  have r2 : f2 ≤ 20 * m * K ^ 2 := by
    have s1 := t01 e2 (norm_nonneg _) b2
    have s2 : f1 * e1 ≤ 4 * m * K * K := mul_le_mul r1 b1 (norm_nonneg _) (by positivity)
    have s3 := mul_le_mul_of_nonneg_left b0 n2
    have s4 := mul_le_mul_of_nonneg_left hK2 hm
    nlinarith
  have r3 : f3 ≤ 148 * m * K ^ 3 := by
    have s1 := t01 e3 (norm_nonneg _) b3
    have s2 : f1 * e2 ≤ 4 * m * K * K := mul_le_mul r1 b2 (norm_nonneg _) (by positivity)
    have s3 : f2 * e1 ≤ 20 * m * K ^ 2 * K := mul_le_mul r2 b1 (norm_nonneg _) (by positivity)
    have s4 := mul_le_mul_of_nonneg_left b0 n3
    have s5 := mul_le_mul_of_nonneg_left hK2 hm
    have s6 := mul_le_mul_of_nonneg_left hK3 hm
    nlinarith
  have m1 := mul_nonneg hm hK0
  have m2 := mul_le_mul_of_nonneg_left hK2 hm
  have m3 := mul_le_mul_of_nonneg_left hK3 hm
  obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.1 hj
  interval_cases j
  · linarith
  · linarith
  · exact r3

end CapCalc

/-! ### The branch near a state of the guard -/

section Local

/-- The radius around a state on which the branch is controlled. -/
def conjActiveDil_rad (Cd A V : ℝ) : ℝ :=
  (3 / 4000) ^ 2 * V ^ (-36 : ℝ) / (512 * ((Cd + 16) * V ^ (A + 2)) ^ 3)

/-- The step ball of radius `δ` around `p`. -/
def conjActiveDil_ball (p : (Site l → ℝ) × ℝ) (δ : ℝ) : Set ((Site l → ℝ) × ℝ) :=
  {q | ‖q.1 - p.1‖ + |q.2 - p.2| < δ}

private theorem dil_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Site, ZMod.card]
  ring

/-- Entries at most `e` give the operator bound `l²e`. -/
private theorem dil_op_entry {M : Matrix (Site l) (Site l) ℂ} {e : ℝ}
    (h : ∀ a b, ‖M a b‖ ≤ e) : OpNormLe M ((l : ℝ) ^ 2 * e) := by
  intro v
  have h1 : ∀ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ e ^ 2 * ((l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2) := fun a => by
    have h2 : ‖(M *ᵥ v) a‖ ≤ e * ∑ b, ‖v b‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)
    have h3 : (∑ b, ‖v b‖) ^ 2 ≤ (l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Site l)))
        (f := fun b => ‖v b‖)
      rwa [Finset.card_univ, dil_card] at this
    calc ‖(M *ᵥ v) a‖ ^ 2 ≤ (e * ∑ b, ‖v b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = e ^ 2 * (∑ b, ‖v b‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dil_card]
  ring

private theorem dil_cap_mono_set {X F' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U W : Set X} {f : X → F'} {T : ℝ} (hWU : W ⊆ U)
    (h : branchStep_cap U f T) : branchStep_cap W f T :=
  ⟨h.1, h.2.1.mono hWU, fun q hq j hj => h.2.2 q (hWU hq) j hj⟩

private theorem dil_T_ge {Cd A V : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hV : 1 ≤ V) :
    16 ≤ (Cd + 16) * V ^ (A + 2) := by
  have h1 : 1 ≤ V ^ (A + 2) := Real.one_le_rpow hV (by linarith)
  nlinarith

/-- Near a state of the domain with `‖Q‖ ≤ 1/4` and field cap `V`, the root field is a `C³` branch
with polynomial caps for `β`, `ν` and `G`. -/
private theorem dil_branch {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) {H0 : Matrix (Site l) (Site l) ℂ} {E γ V : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar γ p.2)⁻¹ ≤ V) (hp : p ∈ rootDomain' H0 E γ)
    (hQ : OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4))
    (hcap : FieldCap (stateData' H0 E γ p) V) :
    0 < conjActiveDil_rad Cd A V ∧ ∃ ν,
      BaseExpand_Prim H0 E γ ν (conjActiveDil_ball p (conjActiveDil_rad Cd A V)) V
        ((Cd + 16) * V ^ (A + 2)) ∧
      ∀ q ∈ conjActiveDil_ball p (conjActiveDil_rad Cd A V),
        q ∈ rootDomain' H0 E γ ∧ rootField' H0 E γ q = ν q := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  obtain ⟨q0, hq0⟩ := conjActiveDil_root hH hγ hp
  have hroot := hq0.1
  set T := (Cd + 16) * V ^ (A + 2) with hT
  have hT16 : 16 ≤ T := dil_T_ge hCd hA hV1
  have hT0 : 0 < T := by linarith
  set c : ℝ := 1 / (1000 * (4 / 3)) with hc
  have hcv : c = 3 / 4000 := by norm_num [hc]
  have hc0 : 0 < c := by rw [hcv]; norm_num
  set ρ := c * V ^ (-18 : ℝ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hV18 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hρV : ρ ≤ V⁻¹ := by
    have h0 : 0 ≤ V ^ (-18 : ℝ) := by positivity
    calc ρ ≤ 1 * V ^ (-18 : ℝ) := mul_le_mul_of_nonneg_right (by rw [hcv]; norm_num) h0
      _ ≤ V⁻¹ := by linarith
  set δ := conjActiveDil_rad Cd A V with hδ
  have hδ0 : 0 < δ := by rw [hδ, conjActiveDil_rad]; positivity
  -- the ball of the continuation branch
  set R := c * V ^ (-18 : ℝ) * ρ with hR
  have hRe : R = (3 / 4000) ^ 2 * V ^ (-36 : ℝ) := by
    rw [hR, hρ, hcv]
    have : V ^ (-36 : ℝ) = V ^ (-18 : ℝ) * V ^ (-18 : ℝ) := by
      rw [← Real.rpow_add hV0]; norm_num
    rw [this]
    ring
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
  have hδR : δ * (512 * T ^ 3) = R := by
    rw [hRe, hδ, conjActiveDil_rad, ← hT]
    field_simp
  have hR0 : 0 < R := by positivity
  have hδR' : δ ≤ R := by nlinarith
  have hR1 : R ≤ 1 / 2 := by
    have h1 : V ^ (-36 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    rw [hRe]
    nlinarith [Real.rpow_pos_of_pos hV0 (-36 : ℝ)]
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => rootField' H0 E γ p) p) (4 / 3) := by
    obtain ⟨h1, h2⟩ := stp_invCap hQ
    have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    exact (invBound_iff_opNormLe _ (4 / 3) (div_pos hβ (one_div_pos.2 hγ)) hroot.2.2).2 ⟨h1, h2⟩
  obtain ⟨hB, hpU, hνp, hst, -, hder⟩ := hbr l H0 E γ V ρ p (rootField' H0 E γ p) hH hγ hV hβV
    hroot hinv hcap hρ0 le_rfl
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < c * V ^ (-18 : ℝ) * ρ}
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ :=
    fun q => (baseStep H0 E γ ρ q (rootField' H0 E γ p)).getD 0
  obtain ⟨hP, -⟩ := be_prim hH hγ hV hβV hroot hcap hρV hCd hA hB
    (fun q hq => by
      have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < R := hq
      linarith [norm_nonneg (q.1 - p.1)])
    (fun q hq => (hst q hq).2) hder
  refine ⟨hδ0, ν, ?_, ?_⟩
  · have hWU : conjActiveDil_ball p δ ⊆ U := fun q hq => lt_of_lt_of_le hq hδR'
    exact ⟨(be_W p δ).1, hP.one_le, hP.one_le_T, hP.sq_le, fun q hq => hP.root q (hWU hq),
      fun q hq => hP.field q (hWU hq), fun q hq => hP.beta_lo q (hWU hq),
      dil_cap_mono_set hWU hP.cap_beta, fun x => dil_cap_mono_set hWU (hP.cap_nu x),
      fun a b => dil_cap_mono_set hWU (hP.cap_G a b)⟩
  · intro q hq
    have hqU : q ∈ U := lt_of_lt_of_le hq hδR'
    have hobs : ∀ q', (fun q => analyticQ (baseData H0 E γ 1 q (ν q)).G
        (baseData H0 E γ 1 q (ν q)).β) q' = analyticQ (baseBranch_G H0 E γ ν q')
        (remVar γ q'.2) := fun q' => by
      simp [baseData, baseBranch_G]
    have hent : ∀ a b, ‖(analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) -
        analyticQ (baseBranch_G H0 E γ ν p) (remVar γ p.2)) a b‖ ≤ 64 * T ^ 3 * δ := fun a b => by
      have h1 := dil3_mvt hP.isOpen (be_W p _).2.1 (dil3_of_cap (be_obs_Q hP one_pos a b)) hpU hqU
      have e1 := congrFun (congrFun (hobs q) a) b
      have e2 := congrFun (congrFun (hobs p) a) b
      simp only at e1 e2
      rw [e1, e2] at h1
      rw [Matrix.sub_apply]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (((be_W p 0).2.2 q).trans (le_of_lt hq)) (by positivity))
    have hD := dil_op_entry hent
    have hGp : baseBranch_G H0 E γ ν p = stateG' H0 E γ p := by
      rw [baseBranch_G, hνp, stateG']
    rw [hGp] at hD
    have hsm : (l : ℝ) ^ 2 * (64 * T ^ 3 * δ) ≤ 1 / 4 := by
      have h1 : 64 * T ^ 3 * δ = R / 8 := by linarith
      rw [h1]
      have h2 : R ≤ V⁻¹ := by
        calc R = ρ * (c * V ^ (-18 : ℝ)) := by rw [hR]
          _ ≤ V⁻¹ * 1 := mul_le_mul hρV (hρV.trans hVi) hρ0.le (by positivity)
          _ = V⁻¹ := mul_one _
      calc (l : ℝ) ^ 2 * (R / 8) ≤ V * (V⁻¹ / 8) := by gcongr
        _ ≤ 1 / 4 := by rw [← mul_div_assoc, mul_inv_cancel₀ hV0.ne']; norm_num
    have hgap : OpNormLe (analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2)) (1 / 2) := by
      open scoped Matrix.Norms.L2Operator in
      rw [lateSmoothSteps_opNormLe_iff (by norm_num)] at hQ ⊢
      rw [lateSmoothSteps_opNormLe_iff (by positivity)] at hD
      have e : analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) =
          analyticQ (stateG' H0 E γ p) (remVar γ p.2) +
          (analyticQ (baseBranch_G H0 E γ ν q) (remVar γ q.2) -
            analyticQ (stateG' H0 E γ p) (remVar γ p.2)) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    exact rootField_eq' hH (q := 1 / 2) ⟨hP.root q hqU, by norm_num, by norm_num, hgap⟩ hγ

end Local

/-! ### The derivative caps of the conjugated resolvent -/

section MCaps

open scoped Matrix.Norms.L2Operator

attribute [local instance 2000] rootBranch_matModule

/-- `G(q) = G(p) − G(q)diag(δ)G(p)` for two states with the diagonal shift `δ`, in the form for `M`:
the weight enters only through `diag(r^{−2})`. -/
private theorem dil_M_pert {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p q : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (hq : q ∈ rootDomain' H0 E γ) (φ r : Site l → ℝ) (hr : ∀ x, 0 < r x) :
    conjActiveDil_M (stateData' H0 E γ q) φ r = conjActiveDil_M (stateData' H0 E γ p) φ r -
      conjActiveDil_M (stateData' H0 E γ q) φ r *
        (diagonal (fun x => (((r x ^ 2)⁻¹ : ℝ) : ℂ) * ((((q.1 x : ℝ) : ℂ) - ((p.1 x : ℝ) : ℂ)) -
          (((remVar γ q.2 : ℝ) : ℂ) * rootField' H0 E γ q x -
            ((remVar γ p.2 : ℝ) : ℂ) * rootField' H0 E γ p x))) *
          conjActiveDil_M (stateData' H0 E γ p) φ r) := by
  obtain ⟨_, hqr⟩ := conjActiveDil_root hH hγ hq
  obtain ⟨_, hpr⟩ := conjActiveDil_root hH hγ hp
  set Pq := fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (rootField' H0 E γ q) with hPq
  set Pp := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) with hPp
  set δ : Site l → ℂ := fun x => (((q.1 x : ℝ) : ℂ) - ((p.1 x : ℝ) : ℂ)) -
          (((remVar γ q.2 : ℝ) : ℂ) * rootField' H0 E γ q x -
            ((remVar γ p.2 : ℝ) : ℂ) * rootField' H0 E γ p x) with hδ
  have hPd : Pq = Pp + diagonal δ := by
    ext i j
    simp only [hPq, hPp, hδ, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, diagonal_apply]
    split_ifs with hij
    · simp
      ring
    · simp
  have h1 : Pq⁻¹ * Pq = 1 := Matrix.nonsing_inv_mul _ hqr.1.1
  have h2 : Pp * Pp⁻¹ = 1 := Matrix.mul_nonsing_inv _ hpr.1.1
  have hG : Pq⁻¹ = Pp⁻¹ - Pq⁻¹ * diagonal δ * Pp⁻¹ := by
    have e : Pq⁻¹ * (Pp + diagonal δ) * Pp⁻¹ = Pp⁻¹ := by rw [← hPd, h1, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Pq⁻¹ Pp, h2, Matrix.mul_one] at e
    exact eq_sub_of_add_eq e
  change diagonal _ * Pq⁻¹ * diagonal _ = diagonal _ * Pp⁻¹ * diagonal _ -
    diagonal _ * Pq⁻¹ * diagonal _ * (_ * (diagonal _ * Pp⁻¹ * diagonal _))
  set L := diagonal (fun x => ((Real.exp (φ x) * r x : ℝ) : ℂ))
  set S := diagonal (fun x => ((Real.exp (-φ x) * r x : ℝ) : ℂ))
  have hS : S * (diagonal (fun x => (((r x ^ 2)⁻¹ : ℝ) : ℂ) * δ x) * L) = diagonal δ := by
    simp only [S, L, diagonal_mul_diagonal]
    congr 1
    funext x
    have hx := dil_exp_neg (φ x)
    have hr0 : ((r x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr x).ne'
    push_cast at hx ⊢
    field_simp
    linear_combination (δ x) * hx
  calc L * Pq⁻¹ * S = L * (Pp⁻¹ - Pq⁻¹ * diagonal δ * Pp⁻¹) * S := by rw [← hG]
    _ = L * Pp⁻¹ * S - L * Pq⁻¹ * (S * (diagonal (fun x => (((r x ^ 2)⁻¹ : ℝ) : ℂ) * δ x) * L)) *
        Pp⁻¹ * S := by
        rw [hS]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by simp only [hδ, Matrix.mul_assoc]

/-- The caps of the entries of `M` near a state with `‖M‖ ≤ V`: all bounds are polynomial in `V`,
with no reference to the size of `e^φ`. -/
private theorem dil_M_caps {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) {H0 : Matrix (Site l) (Site l) ℂ} {E γ V : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar γ p.2)⁻¹ ≤ V) (hp : p ∈ rootDomain' H0 E γ)
    (hQ : OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4))
    (hcap : FieldCap (stateData' H0 E γ p) V) (φ r : Site l → ℝ) (hr : ∀ x, 0 < r x)
    (hrV : ∀ x, V⁻¹ ≤ r x ^ 2) (hM : OpNormLe (conjActiveDil_M (stateData' H0 E γ p) φ r) V)
    (a b : Site l) :
    ConjActiveDil_Cap3 (conjActiveDil_ball p (conjActiveDil_rad Cd A V))
        (fun q => stateG' H0 E γ q a b) ((Cd + 16) * V ^ (A + 2)) ∧
      ConjActiveDil_Cap3 (conjActiveDil_ball p (conjActiveDil_rad Cd A V))
        (fun q => conjActiveDil_M (stateData' H0 E γ q) φ r a b)
        (148 * V * (9 * V ^ 3 * ((Cd + 16) * V ^ (A + 2)) ^ 2) ^ 3) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  obtain ⟨hδ0, ν, hP, hν⟩ := dil_branch hCd hA hbr hH hγ hV hβV hp hQ hcap
  set T := (Cd + 16) * V ^ (A + 2) with hT
  have hT16 : 16 ≤ T := dil_T_ge hCd hA hV1
  set δ := conjActiveDil_rad Cd A V with hδ
  set W := conjActiveDil_ball p δ with hW
  have hWo : IsOpen W := (be_W p δ).1
  have hWc : Convex ℝ W := (be_W p δ).2.1
  have hpW : p ∈ W := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < δ
    simpa using hδ0
  have hGcap : ∀ a b, ConjActiveDil_Cap3 W (fun q => stateG' H0 E γ q a b) T := fun a b =>
    dil3_congr hWo (dil3_of_cap (hP.cap_G a b)) fun q hq => by
      rw [stateG', (hν q hq).2, baseBranch_G]
  refine ⟨hGcap a b, ?_⟩
  set F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    conjActiveDil_M (stateData' H0 E γ q) φ r with hF
  have hMn : ‖F p‖ ≤ V := (lateSmoothSteps_opNormLe_iff hV0.le).1 hM
  -- `F` is `C³`
  have hFc : ContDiffOn ℝ 3 F W := by
    have e : F = fun q => ∑ a, ∑ b, (((Real.exp (φ a) * r a : ℝ) : ℂ) *
        ((Real.exp (-φ b) * r b : ℝ) : ℂ) * stateG' H0 E γ q a b) •
          (Matrix.single a b 1 : Matrix (Site l) (Site l) ℂ) := by
      funext q
      rw [Matrix.matrix_eq_sum_single (F q)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
      congr 1
      simp only [hF, conjActiveDil_M, mul_diagonal, diagonal_mul, stateData']
      ring
    rw [e]
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    exact (contDiffOn_const.mul (hGcap a b).2.1).smul contDiffOn_const
  -- the diagonal shift
  set Δ : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q => (((r x ^ 2)⁻¹ : ℝ) : ℂ) *
    ((((q.1 x : ℝ) : ℂ) - ((p.1 x : ℝ) : ℂ)) -
      (((remVar γ q.2 : ℝ) : ℂ) * rootField' H0 E γ q x -
        ((remVar γ p.2 : ℝ) : ℂ) * rootField' H0 E γ p x)) with hΔ
  have hΔc : ∀ x, ConjActiveDil_Cap3 W (Δ x) (9 * V * T ^ 2) := fun x => by
    have hβc : branchStep_cap W (fun q => ((remVar γ q.2 : ℝ) : ℂ)) T := by
      refine ⟨hP.cap_beta.1, Complex.ofRealCLM.contDiff.comp_contDiffOn hP.cap_beta.2.1,
        fun q hq j hj => ?_⟩
      have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
        (hP.cap_beta.2.1.contDiffAt (hWo.mem_nhds hq)) (n := j) (by exact_mod_cast hj)
      refine h1.trans ((mul_le_mul_of_nonneg_right runHypCaps_ofReal_norm
        (norm_nonneg _)).trans ?_)
      rw [one_mul]
      exact hP.cap_beta.2.2 q hq j hj
    have h1 : ConjActiveDil_Cap3 W
        (fun q => ((remVar γ q.2 : ℝ) : ℂ) * rootField' H0 E γ q x) (8 * T * T) :=
      dil3_congr hWo (dil3_of_cap (be_cap_mul hWo hβc (hP.cap_nu x))) fun q hq => by
        rw [(hν q hq).2]
    set Lx : (Site l → ℝ) × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) with hLx
    have hLn : ‖Lx‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      change ‖((v.1 x : ℝ) : ℂ)‖ ≤ ‖v‖
      rw [Complex.norm_real]
      exact (norm_le_pi_norm v.1 x).trans (norm_fst_le v)
    have h2 : ConjActiveDil_Cap3 W (fun q => (Lx q - ((p.1 x : ℝ) : ℂ)) -
        (((remVar γ q.2 : ℝ) : ℂ) * rootField' H0 E γ q x -
          ((remVar γ p.2 : ℝ) : ℂ) * rootField' H0 E γ p x)) (1 + 0 + (8 * T * T + 0)) :=
      dil3_sub hWo (dil3_sub hWo (dil3_linear W Lx hLn) (dil3_const _))
        (dil3_sub hWo h1 (dil3_const _))
    have hrc : ‖ContinuousLinearMap.mul ℝ ℂ (((r x ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ V := by
      refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans ?_
      have h0 : 0 < r x ^ 2 := pow_pos (hr x) 2
      rw [dil_norm_ofReal (inv_nonneg.2 h0.le)]
      exact inv_le_of_inv_le₀ hV0 (hrV x)
    refine dil3_mono (dil3_clm hWo h2 _ hrc) ?_
    nlinarith [mul_nonneg hV0.le (show 0 ≤ T ^ 2 - 1 by nlinarith)]
  set Ef : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    diagonal (fun x => Δ x q) * F p with hEf
  set K := 9 * V ^ 3 * T ^ 2 with hK
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
    have h2 : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hEc : ConjActiveDil_Cap3 W Ef K := by
    have hsx : ∀ x, ‖(Matrix.single x x 1 : Matrix (Site l) (Site l) ℂ) * F p‖ ≤ V := fun x => by
      refine (norm_mul_le _ _).trans ?_
      have h1 : ‖(Matrix.single x x 1 : Matrix (Site l) (Site l) ℂ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => ?_
        by_cases h : y = x
        · subst h
          simp
        · simp [h]
      calc _ ≤ 1 * V := mul_le_mul h1 hMn (norm_nonneg _) zero_le_one
        _ = V := one_mul _
    have h1 : ∀ x, ConjActiveDil_Cap3 W (fun q => ((ContinuousLinearMap.id ℝ ℂ).smulRight
        ((Matrix.single x x 1 : Matrix (Site l) (Site l) ℂ) * F p)) (Δ x q))
        (V * (9 * V * T ^ 2)) := fun x => by
      refine dil3_clm hWo (hΔc x) _ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ hV0.le fun z => ?_
      change ‖z • ((Matrix.single x x 1 : Matrix (Site l) (Site l) ℂ) * F p)‖ ≤ _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hsx x) (norm_nonneg _)
    have h2 := dil3_sum hWo Finset.univ h1
    refine dil3_mono (dil3_congr hWo h2 fun q _ => ?_) ?_
    · change ∑ x, Δ x q • ((Matrix.single x x 1 : Matrix (Site l) (Site l) ℂ) * F p) = _
      simp only [hEf, ← Matrix.smul_mul]
      rw [← Finset.sum_mul]
      congr 1
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx
          simp [hx]
        · simp
      · rw [diagonal_apply_ne _ hij]
        refine Finset.sum_eq_zero fun x _ => ?_
        have : ¬(x = i ∧ x = j) := fun h => hij (h.1.symm.trans h.2)
        simp [this]
    · rw [Finset.card_univ, dil_card]
      calc (l : ℝ) ^ 2 * (V * (9 * V * T ^ 2)) ≤ V * (V * (9 * V * T ^ 2)) :=
            mul_le_mul_of_nonneg_right hV (by positivity)
        _ = K := by rw [hK]; ring
  have hEs : ∀ q ∈ W, ‖Ef q‖ ≤ 1 / 2 := fun q hq => by
    have hd : ‖q - p‖ ≤ δ := ((be_W p 0).2.2 q).trans (le_of_lt hq)
    have h1 : ‖(diagonal (fun x => Δ x q) : Matrix (Site l) (Site l) ℂ)‖ ≤ 9 * V * T ^ 2 * δ := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
      have h2 := dil3_mvt hWo hWc (hΔc x) hpW hq
      have h3 : Δ x p = 0 := by simp [hΔ]
      rw [h3, sub_zero] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 hMn (norm_nonneg _) (by positivity)).trans ?_)
    have hV36 : V ^ 2 * V ^ (-36 : ℝ) ≤ 1 := by
      rw [← Real.rpow_natCast V 2, ← Real.rpow_add hV0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    have hTT : T ^ 2 / T ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have e : 9 * V * T ^ 2 * δ * V = 9 * (3 / 4000) ^ 2 / 512 * (V ^ 2 * V ^ (-36 : ℝ)) *
        (T ^ 2 / T ^ 3) := by
      rw [hδ, conjActiveDil_rad, ← hT]
      field_simp
    rw [e]
    have h36 : 0 ≤ V ^ 2 * V ^ (-36 : ℝ) := by positivity
    have hTT0 : 0 ≤ T ^ 2 / T ^ 3 := by positivity
    nlinarith [mul_le_mul hV36 hTT hTT0 zero_le_one]
  obtain ⟨-, hFd⟩ := dil3_fix hWo hFc hEc hK1 hMn hEs fun q hq =>
    dil_M_pert hH hγ hp (hν q hq).1 φ r hr
  have hent : ‖rootBranch_entry (l := l) a b‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact dil3_mono (dil3_clm hWo hFd (rootBranch_entry a b) hent) (le_of_eq (one_mul _))

end MCaps

/-! ### The guard set and its caps on a grid -/

/-- The guard at node `k` for the frozen base matrix `H₀`, exponent `φ` and scale `r`: the
potentials with a gapped root, `‖Q‖ ≤ 1/4`, the field cap `V` and `‖M‖ ≤ V`. -/
def conjActiveDil_guard {n : ℕ} (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (φ r : Site l → ℝ)
    (V : ℝ) (g : GridNodes n) (k : ℕ) : Set (Site l → ℝ) :=
  {Z | (Z, gridTime g k) ∈ rootDomain' H0 E γ ∧
    OpNormLe (analyticQ (stateG' H0 E γ (Z, gridTime g k)) (remVar γ (gridTime g k))) (1 / 4) ∧
    FieldCap (stateData' H0 E γ (Z, gridTime g k)) V ∧
    OpNormLe (conjActiveDil_M (stateData' H0 E γ (Z, gridTime g k)) φ r) V}

section Guard

omit [NeZero l] in
private theorem dil_opNorm_meas {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix (Site l) (Site l) ℂ} (hM : ∀ a b, Measurable fun ω => M ω a b) (t : ℝ)
    [NeZero l] : MeasurableSet {ω | OpNormLe (M ω) t} := by
  have hc : IsClosed {N : Site l → Site l → ℂ | OpNormLe (Matrix.of N) t} := by
    have e : {N : Site l → Site l → ℂ | OpNormLe (Matrix.of N) t} = ⋂ x : Site l → ℂ,
        {N : Site l → Site l → ℂ | ∑ a, ‖∑ b, N a b * x b‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
      ext N
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rfl
    rw [e]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  have h : Measurable fun ω => (fun a b => M ω a b : Site l → Site l → ℂ) :=
    Measurable.of_eval fun a => Measurable.of_eval fun b => hM a b
  exact h hc.measurableSet

/-- The guard sets are Borel. -/
theorem conjActiveDil_guard_meas {n : ℕ} {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {γ : ℝ} (hγ : 0 < γ) (E : ℝ) (φ r : Site l → ℝ) (V : ℝ) (g : GridNodes n) (k : ℕ) :
    MeasurableSet (conjActiveDil_guard H0 E γ φ r V g k) := by
  obtain ⟨h1, h2, h3⟩ := rootField_smooth' (l := l) E γ hγ
  set s := gridTime g k
  have hι : Measurable fun Z : Site l → ℝ =>
      ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((Z, s) : (Site l → ℝ) × ℝ)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hν0 := h2.comp hι
  have hG0 := h3.comp hι
  simp only [Function.comp_def] at hν0 hG0
  have hν : ∀ a, Measurable fun Z : Site l → ℝ => rootField' H0 E γ (Z, s) a := fun a =>
    hν0.eval
  have hG1 : ∀ a, Measurable fun Z : Site l → ℝ => stateG' H0 E γ (Z, s) a := fun a =>
    hG0.eval
  have hG : ∀ a b, Measurable fun Z : Site l → ℝ => stateG' H0 E γ (Z, s) a b := fun a b =>
    (hG1 a).eval
  have hc : Continuous fun Z : Site l → ℝ => ((Z, s) : (Site l → ℝ) × ℝ) := by fun_prop
  have m1 : MeasurableSet {Z : Site l → ℝ | (Z, s) ∈ rootDomain' H0 E γ} :=
    ((h1 H0 hH).1.preimage hc).measurableSet
  have m2 : MeasurableSet {Z : Site l → ℝ |
      OpNormLe (analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s)) (1 / 4)} :=
    dil_opNorm_meas (fun a b => by
      simp only [analyticQ, Matrix.of_apply]
      exact measurable_const.mul ((hG a b).pow_const 2)) _
  have m3 : MeasurableSet {Z : Site l → ℝ | FieldCap (stateData' H0 E γ (Z, s)) V} := by
    have e : {Z : Site l → ℝ | FieldCap (stateData' H0 E γ (Z, s)) V} = ⋂ a,
        {Z : Site l → ℝ | ‖rootField' H0 E γ (Z, s) a‖ + 1 / (rootField' H0 E γ (Z, s) a).im ≤ V}
        := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rfl
    rw [e]
    exact MeasurableSet.iInter fun a => measurableSet_le
      ((hν a).norm.add ((Complex.measurable_im.comp (hν a)).const_div 1)) measurable_const
  have m4 : MeasurableSet {Z : Site l → ℝ |
      OpNormLe (conjActiveDil_M (stateData' H0 E γ (Z, s)) φ r) V} :=
    dil_opNorm_meas (fun a b => by
      simp only [conjActiveDil_M, mul_diagonal, diagonal_mul, stateData']
      exact (measurable_const.mul (hG a b)).mul measurable_const) _
  exact m1.inter (m2.inter (m3.inter m4))

end Guard

section GridCaps

omit [NeZero l] in
private theorem dil_time_nonneg {n : ℕ} (g : GridNodes n) (i : Fin (n + 1)) : 0 ≤ g.time i := by
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le i)

omit [NeZero l] in
/-- One grid step: `0 ≤ s_{k+1} − s_k ≤ δ_g` and `v_k ≤ s_{k+1} − s_k` for `0 < γ ≤ 1`. -/
private theorem dil_step {n : ℕ} (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ g.mesh ∧
      g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k := by
  have hmesh0 : 0 ≤ g.mesh := Real.iSup_nonneg fun j =>
    sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ j))
  by_cases hk : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left hk.le]
      rfl
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, hk⟩) := by
      simp only [gridTime, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      rfl
    have hsv : g.stepVarN γ k = remVar γ (g.time (Fin.castSucc ⟨k, hk⟩)) -
        remVar γ (g.time (Fin.succ ⟨k, hk⟩)) := by
      simp [GridNodes.stepVarN, hk, GridNodes.stepVar]
    rw [e1, e2, hsv]
    set a := g.time (Fin.castSucc ⟨k, hk⟩)
    set b := g.time (Fin.succ ⟨k, hk⟩)
    have hab : a ≤ b := g.strictMono.monotone (Fin.castSucc_le_succ _)
    have ha : 0 ≤ a := dil_time_nonneg g _
    refine ⟨sub_nonneg.2 hab, ?_, ?_⟩
    · unfold GridNodes.mesh
      exact le_ciSup (f := fun j : Fin n => g.time j.succ - g.time j.castSucc)
        (Set.finite_range _).bddAbove ⟨k, hk⟩
    have hu1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hu0 : 0 < Real.exp (-a) := Real.exp_pos _
    have hw : 1 - Real.exp (-(b - a)) ≤ b - a := by
      have := Real.add_one_le_exp (-(b - a))
      linarith
    have hw0 : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hexp : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    unfold remVar
    rw [hexp]
    have h1 : γ * Real.exp (-a) ≤ 1 := by nlinarith
    have h2 : γ * Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 - Real.exp (-(b - a)) := by
      nlinarith
    nlinarith
  · have hk' : n ≤ k := not_lt.1 hk
    have e : gridTime g (k + 1) = gridTime g k := by
      simp only [gridTime, Nat.min_eq_right hk', Nat.min_eq_right (hk'.trans (Nat.le_succ k))]
    rw [e, sub_self]
    refine ⟨le_rfl, hmesh0, ?_⟩
    simp [GridNodes.stepVarN, hk]

/-- The exponent of the mesh and of the caps, `40 + 6(A + 2)`. -/
def conjActiveDil_AF (A : ℝ) : ℝ := 40 + 6 * (A + 2)

/-- The size conditions of the grid at a base `N_g`: the step and the truncated noise step are
below a third of the radius of the branch, and the caps are below `N_g^{A_F}`. -/
private theorem dil_sizes {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ (l : ℕ) [NeZero l] (Ng : ℝ), N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      Ng ^ (-(conjActiveDil_AF A + 4)) ≤ conjActiveDil_rad Cd A Ng / 3 ∧
      0 ≤ 148 * Ng * (9 * Ng ^ 3 * ((Cd + 16) * Ng ^ (A + 2)) ^ 2) ^ 3 ∧
      2 * (148 * Ng * (9 * Ng ^ 3 * ((Cd + 16) * Ng ^ (A + 2)) ^ 2) ^ 3) ≤ Ng ^ conjActiveDil_AF A ∧
      (Fintype.card (Site l) : ℝ) *
        (148 * Ng * (9 * Ng ^ 3 * ((Cd + 16) * Ng ^ (A + 2)) ^ 2) ^ 3) ≤
          Ng ^ conjActiveDil_AF A := by
  set c₂ : ℝ := (3 / 4000) ^ 2 / (512 * (Cd + 16) ^ 3) / 3 with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set C₂ : ℝ := 148 * 729 * (Cd + 16) ^ 6 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨max 1 (max (1 / c₂) (2 * C₂)), le_max_left _ _, ?_⟩
  intro l _ Ng hN hl
  have h1 : 1 ≤ Ng := (le_max_left _ _).trans hN
  have h2 : 1 / c₂ ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h3 : 2 * C₂ ≤ Ng := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have h0 : 0 < Ng := by linarith
  have hpw : ∀ m : ℕ, (Ng ^ (A + 2)) ^ m = Ng ^ ((A + 2) * m) := fun m =>
    (Real.rpow_mul_natCast h0.le _ _).symm
  have eK : 148 * Ng * (9 * Ng ^ 3 * ((Cd + 16) * Ng ^ (A + 2)) ^ 2) ^ 3 =
      C₂ * Ng ^ (10 + 6 * (A + 2)) := by
    have e1 : Ng ^ (10 + 6 * (A + 2)) = Ng ^ 10 * (Ng ^ (A + 2)) ^ 6 := by
      rw [hpw, Real.rpow_add h0]
      congr 1
      · exact_mod_cast Real.rpow_natCast Ng 10
      · congr 1
        push_cast
        ring
    rw [e1, hC₂]
    ring
  have hexp : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → Ng ^ e₁ ≤ Ng ^ e₂ := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le h1 h
  have hKb : 2 * (C₂ * Ng ^ (10 + 6 * (A + 2))) ≤ Ng ^ (11 + 6 * (A + 2)) := by
    calc 2 * (C₂ * Ng ^ (10 + 6 * (A + 2))) = 2 * C₂ * Ng ^ (10 + 6 * (A + 2)) := by ring
      _ ≤ Ng * Ng ^ (10 + 6 * (A + 2)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = Ng ^ (11 + 6 * (A + 2)) := by
          rw [show 11 + 6 * (A + 2) = 1 + (10 + 6 * (A + 2)) by ring, Real.rpow_add h0 1,
            Real.rpow_one]
  rw [eK]
  refine ⟨?_, by positivity, hKb.trans (hexp _ _ (by unfold conjActiveDil_AF; linarith)), ?_⟩
  · have eD : conjActiveDil_rad Cd A Ng / 3 = c₂ * Ng ^ (-(36 + 3 * (A + 2))) := by
      have e2 : Ng ^ (-(36 + 3 * (A + 2))) = Ng ^ (-36 : ℝ) * ((Ng ^ (A + 2)) ^ 3)⁻¹ := by
        rw [hpw, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]
        congr 1
        push_cast
        ring
      rw [e2, hc₂, conjActiveDil_rad]
      have : (Ng ^ (A + 2)) ≠ 0 := (Real.rpow_pos_of_pos h0 _).ne'
      field_simp
    rw [eD]
    have h4 : Ng⁻¹ ≤ c₂ := by
      rw [div_le_iff₀ hc₂0] at h2
      rw [inv_le_iff_one_le_mul₀ h0]
      linarith
    calc Ng ^ (-(conjActiveDil_AF A + 4)) ≤ Ng ^ (-1 + -(36 + 3 * (A + 2))) :=
          hexp _ _ (by unfold conjActiveDil_AF; linarith)
      _ = Ng⁻¹ * Ng ^ (-(36 + 3 * (A + 2))) := by rw [Real.rpow_add h0, Real.rpow_neg_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
  · rw [dil_card]
    have hK0 : 0 ≤ C₂ * Ng ^ (10 + 6 * (A + 2)) := by positivity
    calc (l : ℝ) ^ 2 * (C₂ * Ng ^ (10 + 6 * (A + 2))) ≤ Ng * Ng ^ (11 + 6 * (A + 2)) :=
          mul_le_mul hl (by linarith) hK0 h0.le
      _ = Ng ^ (12 + 6 * (A + 2)) := by
          rw [show 12 + 6 * (A + 2) = 1 + (11 + 6 * (A + 2)) by ring, Real.rpow_add h0 1,
            Real.rpow_one]
      _ ≤ _ := hexp _ _ (by unfold conjActiveDil_AF; linarith)

omit [NeZero l] in
/-- An entry of the dilation is a fixed real-linear image, of norm at most one, of an entry of the
matrix. -/
private theorem dil_entry (v v' : Site l ⊕ Site l) : ∃ (a b : Site l) (L : ℂ →L[ℝ] ℂ),
    ‖L‖ ≤ 1 ∧ ∀ T : Matrix (Site l) (Site l) ℂ, dil T v v' = L (T a b) := by
  have hc : ‖conjActiveDil_conj‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul, dil_conj_apply, norm_star]
  rcases v with a | a <;> rcases v' with b | b
  · exact ⟨a, b, 0, by simp, fun T => by simp [dil]⟩
  · exact ⟨a, b, ContinuousLinearMap.id ℝ ℂ, ContinuousLinearMap.norm_id_le,
      fun T => by simp [dil]⟩
  · exact ⟨b, a, conjActiveDil_conj, hc, fun T => by simp [dil, dil_conj_apply]⟩
  · exact ⟨a, b, 0, by simp, fun T => by simp [dil]⟩

private theorem dil_reCLM : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact Complex.abs_re_le_norm z

private theorem dil_imCLM : ‖Complex.imCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact Complex.abs_im_le_norm z

/-- The regularity hypotheses of the barrier theorem for the entries of the dilation `Z = dil M` on
the guard sets, on a grid with mesh `N_g^{−(2A_F+10)}`, `x² ≤ N_g`: the caps `N_g^{A_F}` of orders
`1` to `3` on the step ball, the second order Taylor bound in time, the increment of the
Laplacian, and the caps at the state itself. -/
theorem conjActiveDil_caps :
    ∃ AF : ℝ, 0 ≤ AF ∧ ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (g : GridNodes n)
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ Ng x : ℝ) (φ r : Site l → ℝ),
      RealSym H0 → 0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) →
      x ^ 2 ≤ Ng → (remVar γ (gridTime g n))⁻¹ ≤ Ng → (∀ y, 0 < r y ∧ Ng⁻¹ ≤ r y ^ 2) →
      let Zf : (Site l → ℝ) × ℝ → Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ := fun p =>
        dil (conjActiveDil_M (stateData' H0 E γ p) φ r)
      ∀ k, ∀ Z ∈ conjActiveDil_guard H0 E γ φ r Ng g k,
        (∀ a b, ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) (Z, gridTime g k)) ∧
        ∀ v v',
        (DerivCap (fun Z' => (Zf (Z', gridTime g k) v v').re) Z 0 (Ng ^ AF) ∧
          DerivCap (fun Z' => (Zf (Z', gridTime g k) v v').im) Z 0 (Ng ^ AF)) ∧
        (DerivCap (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').re) Z
            (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF) ∧
          DerivCap (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').im) Z
            (Real.sqrt (g.stepVarN γ k) * x) (Ng ^ AF)) ∧
        ‖Zf (Z, gridTime g (k + 1)) v v' - Zf (Z, gridTime g k) v v' -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => Zf (Z, s) v v') (gridTime g k)‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').re) Z -
            laplacianAt (fun Z' => (Zf (Z', gridTime g k) v v').re) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z' => (Zf (Z', gridTime g (k + 1)) v v').im) Z -
            laplacianAt (fun Z' => (Zf (Z', gridTime g k) v v').im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  obtain ⟨N0, hN01, hsz⟩ := dil_sizes hCd hA
  refine ⟨conjActiveDil_AF A, by unfold conjActiveDil_AF; linarith, N0, hN01, ?_⟩
  intro l _ n g H0 E γ Ng x φ r hH hγ hγ1 hN0 hlN hmesh hx hβN hr Zf k Z hZ
  obtain ⟨hp, hQ, hcap, hM⟩ := hZ
  have hNg1 : 1 ≤ Ng := hN01.trans hN0
  have hNg0 : 0 < Ng := by linarith
  set s := gridTime g k with hs
  set AF := conjActiveDil_AF A with hAF
  have hAF0 : 0 ≤ AF := by rw [hAF, conjActiveDil_AF]; linarith
  obtain ⟨hz1, hK0, hz2, hz3⟩ := hsz l Ng hN0 hlN
  set K := 148 * Ng * (9 * Ng ^ 3 * ((Cd + 16) * Ng ^ (A + 2)) ^ 2) ^ 3 with hK
  set δ := conjActiveDil_rad Cd A Ng with hδ
  have hβs : (remVar γ s)⁻¹ ≤ Ng := by
    refine (inv_anti₀ (mul_pos hγ (Real.exp_pos _)) ?_).trans hβN
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hγ.le
    have h1 : gridTime g k ≤ gridTime g n := by
      refine g.strictMono.monotone (Fin.mk_le_mk.2 ?_)
      rw [min_self]
      exact min_le_right _ _
    exact h1
  have hMc := fun a b => dil_M_caps (p := (Z, s)) hCd hA hbr hH hγ hlN hβs hp hQ hcap φ r
    (fun y => (hr y).1) (fun y => (hr y).2) hM a b
  have hWo : IsOpen (conjActiveDil_ball (Z, s) δ) := (be_W (Z, s) δ).1
  have hδ3 : 0 < δ / 3 := lt_of_lt_of_le (Real.rpow_pos_of_pos hNg0 _) hz1
  have hsub : ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ δ / 3 → |s' - s| ≤ δ / 3 →
      ((Z', s') : (Site l → ℝ) × ℝ) ∈ conjActiveDil_ball (Z, s) δ := fun Z' s' h1 h2 => by
    change ‖Z' - Z‖ + |s' - s| < δ
    linarith
  -- the step of the grid
  obtain ⟨hΔ0, hΔm, hv⟩ := dil_step g γ hγ hγ1 k
  set Δ := gridTime g (k + 1) - gridTime g k with hΔ
  have es : s + Δ = gridTime g (k + 1) := by rw [hΔ, hs]; ring
  have hexp : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → Ng ^ e₁ ≤ Ng ^ e₂ := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le hNg1 h
  have hΔN : Δ ≤ Ng ^ (-(2 * AF + 10)) := hΔm.trans hmesh
  have hΔr : Δ ≤ δ / 3 := hΔN.trans ((hexp _ _ (by linarith)).trans hz1)
  have hρr : Real.sqrt (g.stepVarN γ k) * x ≤ δ / 3 := by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hx0).trans hδ3.le
    · have hxs : x ≤ Ng ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le hx
      have hvs : Real.sqrt (g.stepVarN γ k) ≤ Ng ^ (-(AF + 5)) := by
        calc Real.sqrt (g.stepVarN γ k) ≤ Real.sqrt (Ng ^ (-(2 * AF + 10))) :=
              Real.sqrt_le_sqrt (hv.trans hΔN)
          _ = Ng ^ (-(AF + 5)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNg0.le]
              ring_nf
      calc Real.sqrt (g.stepVarN γ k) * x ≤ Ng ^ (-(AF + 5)) * Ng ^ (1 / 2 : ℝ) :=
            mul_le_mul hvs hxs hx0.le (by positivity)
        _ = Ng ^ (-(AF + 5) + 1 / 2) := (Real.rpow_add hNg0 _ _).symm
        _ ≤ _ := (hexp _ _ (by linarith)).trans hz1
  have hKF : K ≤ Ng ^ AF := by linarith
  refine ⟨fun a b => ((hMc a b).1.2.1.contDiffAt (hWo.mem_nhds ?_)).of_le (by norm_num),
    fun v v' => ?_⟩
  · refine hsub Z s (by rw [sub_self, norm_zero]; exact hδ3.le)
      (by rw [sub_self, abs_zero]; exact hδ3.le)
  obtain ⟨a, b, L, hL, hLT⟩ := dil_entry v v'
  -- the joint caps of the real and imaginary parts
  have hj : ∀ ℓ : ℂ →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → JointCap (fun p => ℓ (Zf p v v')) Z s (δ / 3) K :=
    fun ℓ hℓ Z' s' h1 h2 => by
      have hn : ‖ℓ.comp L‖ ≤ 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg ℓ, norm_nonneg L])
      have h3 := dil3_clm hWo (hMc a b).2 (ℓ.comp L) hn
      have e : (fun p => ℓ (Zf p v v')) = fun p =>
          (ℓ.comp L) (conjActiveDil_M (stateData' H0 E γ p) φ r a b) := by
        funext p
        rw [ContinuousLinearMap.comp_apply, ← hLT]
      have hmem := hsub Z' s' h1 h2
      rw [e]
      exact ⟨h3.2.1.contDiffAt (hWo.mem_nhds hmem), fun i hi =>
        (h3.2.2 _ hmem i hi).trans (le_of_eq (one_mul K))⟩
  have hRe := hj Complex.reCLM dil_reCLM
  have hIm := hj Complex.imCLM dil_imCLM
  have hup : ∀ {f : (Site l → ℝ) → ℝ} {ρ : ℝ}, DerivCap f Z ρ K → DerivCap f Z ρ (Ng ^ AF) :=
    fun h Z' hZ' => ⟨(h Z' hZ').1, fun i hi => ((h Z' hZ').2 i hi).trans hKF⟩
  obtain ⟨r1, r2, r3, -, r5⟩ := jointCap_step _ Z s (δ / 3) K Δ _ hRe hΔ0 hΔr hρr
  obtain ⟨i1, i2, i3, -, i5⟩ := jointCap_step _ Z s (δ / 3) K Δ _ hIm hΔ0 hΔr hρr
  rw [es] at r1 r2 r3 i1 i2 i3
  have hdiff : ∀ {f : (Site l → ℝ) × ℝ → ℝ}, JointCap f Z s (δ / 3) K →
      DifferentiableAt ℝ (fun s' => f (Z, s')) s := fun h => by
    have h1 := (h Z s (by rw [sub_self, norm_zero]; exact hδ3.le)
      (by rw [sub_self, abs_zero]; exact hδ3.le)).1
    exact (h1.comp s (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  refine ⟨⟨hup r5, hup i5⟩, ⟨hup r1, hup i1⟩, ?_, ?_, ?_⟩
  · have h := runHypCaps_cplx_taylor (f := fun s' => Zf (Z, s') v v') (t₀ := s)
      (t₁ := gridTime g (k + 1)) (Δ := Δ) (B := K * Δ ^ 2) (hdiff hRe) (hdiff hIm) r2 i2
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz2 (sq_nonneg _)
  · exact r3.trans (mul_le_mul_of_nonneg_right hz3 hΔ0)
  · exact i3.trans (mul_le_mul_of_nonneg_right hz3 hΔ0)

end GridCaps

/-! ### The trace estimate for the conjugated resolvent -/

section Barrier

/-- (8.13) for the conjugated resolvent, the estimate used for (14.14) [wa:trace] over one unit of
time. The base matrix `H₀`, the exponent `φ`, the scale `r` and the masses `w` are fixed; the
frozen process starts at `z₀`, measurable for the past at `k₀`, on an event `A` of that past.
If `‖M‖ ≤ L₁` at the start, and before the stop `τ` the process is alive, in the guard set and
satisfies the gate conditions with `σ ≤ M^{−χ}` and
`κ(V₀ + C√ε) ≤ (4L₁e^{2H_*})⁻¹`, then outside probability `M^{−D}P(A)`,
`‖M(t)‖ ≤ 4L₁e^{H_*(t−i)}` at every node up to and including the stop. `H_*` depends only on `κ`. -/
theorem conjActiveDil_barrier (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∃ AF : ℝ, 0 ≤ AF ∧ ∃ C : ℝ, 0 < C ∧
    ∀ χ L1 Cdim D : ℝ, 0 < χ → 0 < L1 → 0 < D →
    ∃ M0 : ℝ, ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng x : ℝ) (k₀ : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (φ r w : Site l → ℝ) (σ V₀ ε : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      M0 ≤ M → M ≤ Ng → M ^ χ ≤ Ng → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim →
      (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → 1 ≤ x →
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x → x ^ 2 ≤ Ng →
      gridTime g n - gridTime g k₀ ≤ 2 → (remVar γ (gridTime g n))⁻¹ ≤ Ng →
      RealSym H0 → (∀ y, 0 < r y ∧ Ng⁻¹ ≤ r y ^ 2) → (∀ y, 0 < w y ∧ Ng⁻¹ ≤ w y) →
      0 ≤ σ → σ ≤ M ^ (-χ) → 0 ≤ V₀ →
      κ * (V₀ + C * Real.sqrt ε) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) →
      Measurable[gridPast k₀] z₀ →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A →
      let Mf : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p =>
        conjActiveDil_M (stateData' H0 E γ p) φ r
      let guard := conjActiveDil_guard H0 E γ φ r Ng g
      (∀ ω ∈ A, z₀ ω ∈ guard k₀ ∧ OpNormLe (Mf (z₀ ω, gridTime g k₀)) L1) →
      (∀ ω ∈ A, ∀ j < τ ω, frozenActive g γ guard x k₀ z₀ j ω ∧
        ConjActiveDil_Gate (stateData' H0 E γ ((frozenSeq g γ guard x k₀ z₀ ω j).2,
          gridTime g (k₀ + j))) φ r w κ σ V₀ ε) →
      gridMeasure P (A ∩ {ω | ∃ t ≤ τ ω, ¬ OpNormLe
          (Mf ((frozenSeq g γ guard x k₀ z₀ ω t).2, gridTime g (k₀ + t)))
          (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t) - gridTime g k₀)))}) ≤
        ENNReal.ofReal (M ^ (-D)) * gridMeasure P A := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Hs, hHs, HB⟩ := warm_barrier (2 * κ ^ 3) (2 * κ ^ 3) (by positivity) (by positivity)
  obtain ⟨AF, hAF, N0, hN01, hcaps⟩ := conjActiveDil_caps
  obtain ⟨C, hC, hins⟩ := conjActiveDil_insertion
  refine ⟨Hs, hHs, AF, hAF, C, hC, ?_⟩
  intro χ L1 Cdim D hχ hL1 hD
  obtain ⟨M0, hM0⟩ := HB χ L1 (κ ^ 2) Cdim D AF hχ hL1 hD hAF
  refine ⟨max M0 N0, ?_⟩
  intro M l _ γ n Ωs _ P _ g Ng x k₀ z₀ H0 E φ r w σ V₀ ε τ A hM hMN hMχ hγ hγ1 hl2 hlN hmesh hx1
    htr hx2 hT hβN hH hr hw hσ hσM hV₀ hgate hz₀ hτ hτn hA Mf guard hstart hg
  have hNg : N0 ≤ Ng := ((le_max_right _ _).trans hM).trans hMN
  have hc := hcaps l n g H0 E γ Ng x φ r hH hγ hγ1 hNg hlN hmesh hx2 hβN hr
  have key := hM0 M l γ n Ωs P g Ng x k₀ z₀ guard w (fun p => dil (Mf p))
    (fun p => conjActiveDil_B (stateData' H0 E γ p) r)
    (fun p => dil (conjActiveDil_J (stateData' H0 E γ p) φ r)ᴴ) τ A
    ((le_max_left _ _).trans hM) hMN hMχ hγ hγ1 hl2 hlN hmesh hx1 htr hx2 hT hw hz₀
    (fun k => conjActiveDil_guard_meas hH hγ E φ r Ng g k) hτ hτn hA
    (fun ω hω => (conjActiveDil_opLe2_iff hL1.le).2 (hstart ω hω).2)
    (fun ω hω v v' => ((hc k₀ (z₀ ω) (hstart ω hω).1).2 v v').1)
    (fun k Z hZ v v' => ((hc k Z hZ).2 v v').2.1)
    (fun k Z hZ v v' => ((hc k Z hZ).2 v v').2.2)
    (fun ω hω j hj _ => ?_)
  · refine le_trans (measure_mono ?_) key
    rintro ω ⟨hω, t, ht, hn⟩
    exact ⟨hω, t, ht, fun h => hn ((conjActiveDil_opLe2_iff (by positivity)).1 h)⟩
  · obtain ⟨⟨hal, hgu⟩, hG⟩ := hg ω hω j hj
    set p : (Site l → ℝ) × ℝ :=
      ((frozenSeq g γ guard x k₀ z₀ ω j).2, gridTime g (k₀ + j)) with hp
    have hdom : p ∈ rootDomain' H0 E γ := hgu.1
    have hd := conjActiveDil_rootState hH hγ hdom
    have hGs := (hc (k₀ + j) _ hgu).1
    have hr0 := fun y => (hr y).1
    have hw0 := fun y => (hw y).1
    refine ⟨hal, hgu, conjActiveDil_dil_herm _,
      fun i v v' => (conjActiveDil_response hH hγ hdom hGs φ r hr0 v v').1 i,
      fun v v' => (conjActiveDil_response hH hγ hdom hGs φ r hr0 v v').2,
      conjActiveDil_pairNoise _ hd hκ hr0 hw0 hG, ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := conjActiveDil_pairCols _ hd hκ hσ hr0 hw0 hG
      have hκσ : κ ^ 2 * σ ≤ κ ^ 2 * M ^ (-χ) := mul_le_mul_of_nonneg_left hσM (sq_nonneg _)
      exact ⟨h1, fun v => (h2 v).trans (mul_le_mul_of_nonneg_right hκσ (Real.sqrt_nonneg _)),
        fun u => (h3 u).trans (mul_le_mul_of_nonneg_right hκσ (Real.sqrt_nonneg _))⟩
    · have hJ := hins l _ φ r w κ σ V₀ ε hd hκ hV₀ hr0 hG
      have hb0 : 0 ≤ κ * (V₀ + C * Real.sqrt ε) := by
        have := Real.sqrt_nonneg ε
        positivity
      have htime : gridTime g (k₀ + j) - gridTime g k₀ ≤ 2 := by
        have h1 : gridTime g (k₀ + j) ≤ gridTime g n := by
          refine g.strictMono.monotone (Fin.mk_le_mk.2 ?_)
          rw [min_self]
          exact min_le_right _ _
        linarith
      have hle : κ * (V₀ + C * Real.sqrt ε) ≤
          1 / (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + j) - gridTime g k₀))) := by
        refine hgate.trans (one_div_le_one_div_of_le (by positivity) ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith
      refine (conjActiveDil_opLe2_iff (by positivity)).2 fun v => ?_
      refine (conjActiveDil_conjTranspose hb0 hJ v).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact pow_le_pow_left₀ hb0 hle 2

end Barrier

/-! ### Scaling of the state and the passage from the process data -/

/-- The state with `(K, β, G, ν)` replaced by `(K/Y, Y²β, Y⁻¹G, ν/Y)`, the scaling of (11.1). -/
def conjActiveDil_scale (d : RespData l) (Y : ℝ) : RespData l :=
  ⟨d.m / Y, Y ^ 2 * d.β, ((Y⁻¹ : ℝ) : ℂ) • d.G, fun x => d.ν x / (Y : ℂ)⟩

section Scale

variable (d : RespData l) {Y : ℝ}

private theorem dil_scale_y (x : Site l) : (conjActiveDil_scale d Y).y x = d.y x / Y := by
  change (d.ν x / (Y : ℂ)).im = (d.ν x).im / Y
  exact Complex.div_ofReal_im _ _

private theorem dil_scale_mass (hY : 0 < Y) (x : Site l) :
    (conjActiveDil_scale d Y).mass x = Y * d.mass x := by
  rw [RespData.mass, dil_scale_y, RespData.mass, RespData.h, RespData.h]
  change Y ^ 2 * d.β / (d.m / Y) * (d.y x / Y) ^ 2 = _
  field_simp

private theorem dil_scale_C (hY : 0 < Y) : (conjActiveDil_scale d Y).C = d.C := by
  ext a b
  simp only [RespData.C, Matrix.of_apply, dil_scale_y]
  change ((Y ^ 2 * d.β : ℝ) : ℂ) * _ * (((Y⁻¹ : ℝ) : ℂ) • d.G) a b * _ = _
  rw [Real.sqrt_div' _ hY.le, Real.sqrt_div' _ hY.le, Matrix.smul_apply, smul_eq_mul]
  have h1 : ((Real.sqrt Y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hY).ne'
  have h2 : (Y : ℂ) = ((Real.sqrt Y : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hY.le]
  push_cast
  rw [h2]
  field_simp

private theorem dil_scale_Kc (hY : 0 < Y) (x : Site l) :
    (conjActiveDil_scale d Y).m * (conjActiveDil_scale d Y).mass x = d.m * d.mass x := by
  rw [dil_scale_mass d hY]
  change d.m / Y * _ = _
  field_simp

private theorem dil_scale_Qd (hY : 0 < Y) : (conjActiveDil_scale d Y).Qd = d.Qd := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  ext a b
  simp only [RespData.Qd, Matrix.of_apply, dil_scale_y]
  change ((Y ^ 2 * d.β : ℝ) : ℂ) * (((Y⁻¹ : ℝ) : ℂ) • d.G) a b ^ 2 * _ = _
  rw [div_div_div_cancel_right₀ hY.ne', Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private theorem dil_scale_Vc (hY : 0 < Y) : (conjActiveDil_scale d Y).Vc = d.Vc := by
  have hS : (conjActiveDil_scale d Y).S = d.S := by rw [RespData.S, RespData.S, dil_scale_Qd d hY]
  have hZ : (conjActiveDil_scale d Y).Zdir = d.Zdir := by
    funext j a
    simp only [RespData.Zdir, dil_scale_Kc d hY]
  have hu : (conjActiveDil_scale d Y).u = d.u := by
    funext j
    rw [RespData.u, RespData.u, hS, dil_scale_Qd d hY, hZ]
  have hB : (conjActiveDil_scale d Y).B = d.B := by
    simp only [RespData.B, dil_scale_C d hY, hu, hZ]
  have hg : (conjActiveDil_scale d Y).gd = d.gd := by
    funext a
    simp only [RespData.gd, dil_scale_C d hY, hB, dil_scale_Kc d hY]
  rw [RespData.Vc, RespData.Vc, RespData.v, RespData.v, hS, hg, hB]

private theorem dil_scale_by (hY : 0 < Y) (x : Site l) :
    (conjActiveDil_scale d Y).β * (conjActiveDil_scale d Y).y x = Y * (d.β * d.y x) := by
  rw [dil_scale_y]
  change Y ^ 2 * d.β * _ = _
  field_simp

private theorem dil_scale_J (hY : 0 < Y) :
    (conjActiveDil_scale d Y).J 0 = Y⁻¹ * d.J 0 := by
  rw [RespData.J, RespData.J, Real.mul_iSup_of_nonneg (inv_nonneg.2 hY.le)]
  refine congrArg _ (funext fun a => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hD : (conjActiveDil_scale d Y).D a b = Y⁻¹ * d.D a b := by
    rw [RespData.D, RespData.D, dil_scale_C d hY, dil_scale_Kc d hY, dil_scale_mass d hY]
    rw [div_eq_mul_inv, div_eq_mul_inv, show d.m * d.mass a * (Y * d.mass b) =
      Y * (d.m * d.mass a * d.mass b) by ring, mul_inv]
    ring
  rw [hD, dil_scale_mass d hY]
  simp only [mul_zero, pow_zero, mul_one]
  field_simp

private theorem dil_scale_Qan (hY : 0 < Y) :
    analyticQ (conjActiveDil_scale d Y).G (conjActiveDil_scale d Y).β = analyticQ d.G d.β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  ext x z
  simp only [analyticQ, conjActiveDil_scale, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The conjugated matrix is unchanged by the scaling when the frozen scale is multiplied by
`√Y`. -/
theorem conjActiveDil_scale_M (hY : 0 < Y) (φ r : Site l → ℝ) :
    conjActiveDil_M (conjActiveDil_scale d Y) φ (fun x => Real.sqrt Y * r x) =
      conjActiveDil_M d φ r := by
  have h2 : (Y : ℂ) = ((Real.sqrt Y : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hY.le]
  have h1 : ((Real.sqrt Y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hY).ne'
  ext a b
  simp only [conjActiveDil_M, conjActiveDil_scale, mul_diagonal, diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  rw [h2]
  field_simp

/-- The conjugated matrix `T` of (14.15) [wa:active] is unchanged by the scaling. -/
theorem conjActiveDil_scale_T (hY : 0 < Y) (φ : Site l → ℝ) :
    conjActiveCol_T (conjActiveDil_scale d Y) φ = conjActiveCol_T d φ := by
  rw [conjActiveCol_T, conjActiveCol_T, dil_scale_C d hY]

/-- The gate conditions are invariant under the scaling. -/
theorem conjActiveDil_gate_scale (hY : 0 < Y) (φ r w : Site l → ℝ) (κ σ V₀ ε : ℝ) :
    ConjActiveDil_Gate (conjActiveDil_scale d Y) φ (fun x => Real.sqrt Y * r x) w κ σ V₀ ε ↔
      ConjActiveDil_Gate d φ r w κ σ V₀ ε := by
  have hs : ∀ x, (Real.sqrt Y * r x) ^ 2 = Y * r x ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt hY.le]
  have h1 : (∀ x, κ⁻¹ * (Real.sqrt Y * r x) ^ 2 ≤
        (conjActiveDil_scale d Y).β * (conjActiveDil_scale d Y).y x ∧
        (conjActiveDil_scale d Y).β * (conjActiveDil_scale d Y).y x ≤
          κ * (Real.sqrt Y * r x) ^ 2) ↔
      ∀ x, κ⁻¹ * r x ^ 2 ≤ d.β * d.y x ∧ d.β * d.y x ≤ κ * r x ^ 2 := by
    refine forall_congr' fun x => ?_
    rw [dil_scale_by d hY, hs, mul_left_comm κ⁻¹, mul_left_comm κ, mul_le_mul_iff_right₀ hY,
      mul_le_mul_iff_right₀ hY]
  have h2 : (conjActiveDil_scale d Y).J 0 ≤ ε * (conjActiveDil_scale d Y).m ↔
      d.J 0 ≤ ε * d.m := by
    rw [dil_scale_J d hY]
    change _ ≤ ε * (d.m / Y) ↔ _
    rw [show ε * (d.m / Y) = Y⁻¹ * (ε * d.m) by ring, mul_le_mul_iff_right₀ (inv_pos.2 hY)]
  have hW : (fun x => (conjActiveDil_scale d Y).m * (conjActiveDil_scale d Y).mass x) =
      fun x => d.m * d.mass x := funext fun x => dil_scale_Kc d hY x
  constructor
  · rintro ⟨a, b, c, e, f, g, h⟩
    rw [hW, conjActiveDil_scale_T d hY] at c e
    rw [dil_scale_Qan d hY] at f
    rw [dil_scale_Vc d hY] at g
    exact ⟨h1.1 a, fun x => by rw [← dil_scale_Kc d hY]; exact b x, c, e, f, g, h2.1 h⟩
  · rintro ⟨a, b, c, e, f, g, h⟩
    refine ⟨h1.2 a, fun x => by rw [dil_scale_Kc d hY]; exact b x, ?_, ?_, ?_, ?_, h2.2 h⟩
    · rw [hW, conjActiveDil_scale_T d hY]; exact c
    · rw [hW, conjActiveDil_scale_T d hY]; exact e
    · rw [dil_scale_Qan d hY]; exact f
    · rw [dil_scale_Vc d hY]; exact g

end Scale

section Process

/-- The process data (11.1) with a gapped positive root are the scaling by `Y` of the state data of
the root field: `ν` is the root field, the state lies in the domain, and `‖Q‖ ≤ 1/4` there. -/
theorem conjActiveDil_baseData {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hd : RootState (baseData H0 E γ Y p ν))
    (hQ : OpNormLe (analyticQ (baseData H0 E γ Y p ν).G (baseData H0 E γ Y p ν).β) (1 / 4)) :
    p ∈ rootDomain' H0 E γ ∧ ν = rootField' H0 E γ p ∧
      baseData H0 E γ Y p ν = conjActiveDil_scale (stateData' H0 E γ p) Y ∧
      OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4) := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
    obtain ⟨-, -, H, E', -, hν, hG⟩ := hd
    have hGd : (baseData H0 E γ Y p ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
    have hunit : IsUnit P.det := by
      by_contra hn
      have hz : (baseData H0 E γ Y p ν).G = 0 := by
        rw [hGd, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
      have hGu : IsUnit (baseData H0 E γ Y p ν).G.det := by
        rw [hG]
        exact Matrix.isUnit_nonsing_inv_det _ hν.1
      rw [hz] at hGu
      simp at hGu
    refine ⟨hunit, fun x => ?_, fun x => ?_⟩
    · have h1 := hν.2.1 x
      rw [← hG, hGd] at h1
      change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x at h1
      rw [Matrix.smul_apply, smul_eq_mul, div_eq_iff hY0] at h1
      rw [h1]
      push_cast
      field_simp
      rfl
    · have h1 := hν.2.2 x
      change 0 < (ν x / (Y : ℂ)).im at h1
      rw [Complex.div_ofReal_im] at h1
      exact (div_pos_iff_of_pos_right hY).mp h1
  have hQ' : OpNormLe (analyticQ P⁻¹ (remVar γ p.2)) (1 / 4) := by
    have e := dil_scale_Qan ⟨1 / γ, remVar γ p.2, P⁻¹, ν⟩ hY
    change analyticQ (baseData H0 E γ Y p ν).G (baseData H0 E γ Y p ν).β =
      analyticQ P⁻¹ (remVar γ p.2) at e
    rwa [e] at hQ
  have hgap : IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) (1 / 4) ν :=
    ⟨hroot, by norm_num, by norm_num, hQ'⟩
  obtain ⟨h1, h2⟩ := rootField_eq' hH hgap hγ
  have hG : stateG' H0 E γ p = P⁻¹ := by rw [stateG', h2]
  refine ⟨h1, h2.symm, ?_, by rw [hG]; exact hQ'⟩
  simp only [baseData, conjActiveDil_scale, stateData', hG, h2]
  congr 1
  rw [one_div, one_div, mul_inv, div_eq_mul_inv]

private theorem dil_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The gate conditions at a state from the ordinary bounds (14.2) [wa:ordinary] and the bounds
(14.15) [wa:active] in both signs, when the scales and masses agree with the frozen ones up to `κ`:
`σ = 𝔟^{−d/1000}`, `V₀ = C(1 + Λ)𝔟^{−d/24}` and `ε = 𝔟^{−d/12}`. -/
theorem conjActiveDil_gate_of (d d₀ : RespData l) (φ r w : Site l → ℝ)
    {κ c₀ s 𝔟 Λ A B CP C Δ : ℝ} {m : ℂ} (hd : RootState d) (h𝔟 : 0 < 𝔟) (hC : 0 ≤ C)
    (hΛ : 0 ≤ Λ) (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4)
    (hO : Ordinary d d₀ c₀ s m 𝔟 Λ A B CP C Δ)
    (hscale : ∀ x, κ⁻¹ * r x ^ 2 ≤ d.β * d.y x ∧ d.β * d.y x ≤ κ * r x ^ 2)
    (hmass : ∀ x, κ⁻¹ * w x ≤ d.m * d.mass x ∧ d.m * d.mass x ≤ κ * w x)
    (hpos : ConjActiveCol_Bound d.mass d.m 2 (1 / 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000))))
      (conjActiveCol_T d φ))
    (hneg : ConjActiveCol_Bound d.mass d.m 2 (1 / 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000))))
      (conjActiveCol_T d fun x => -φ x)) :
    ConjActiveDil_Gate d φ r w κ (𝔟 ^ (-(dExp / 1000))) (C * (1 + Λ) * 𝔟 ^ (-(dExp / 24)))
      (𝔟 ^ (-(dExp / 12))) := by
  obtain ⟨-, -, -, hQd, -, hJB, hB, hV, -⟩ := hO
  have hm : 0 < d.m := hd.2.1
  obtain ⟨-, -, -, -, hc, -, -⟩ := field_markov d hd
  have ht : 1 / 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000))) ≤
      d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)) := by
    have : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)) := by positivity
    linarith
  have hJ : d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) := hJB.trans hB
  refine ⟨hscale, hmass, conjActiveDil_four hm hc ht hpos, conjActiveDil_four hm hc ht hneg,
    dil_opNorm_mono (by positivity) hQ hQd, dil_opNorm_mono ?_ ?_ hV, by linarith⟩
  · have := Real.sqrt_nonneg (d.J 0 / d.m)
    positivity
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hm, ← Real.rpow_natCast,
      ← Real.rpow_mul h𝔟.le]
    refine hJ.trans (le_of_eq ?_)
    rw [mul_comm]
    congr 2
    push_cast
    ring

/-- The numerical rows of the trace estimate (8.13) for (14.14) [wa:trace]: with `𝔪 ≤ 𝔟^{A_b}` and
`𝔪` large, the insertion is below the threshold `(4L₁e^{2H_*})⁻¹`, the fourth-norm factor
`𝔟^{−d/1000}` is at most `𝔪^{−χ}` with `χ = d/(1000A_b)`, and the gap factor is at most `1/4`. -/
theorem conjActiveDil_scalar (Ab κ C C' L1 Hs : ℝ) (hAb : 1 ≤ Ab) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hC' : 0 ≤ C') (hL1 : 0 < L1) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      κ * (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24)) +
        C' * Real.sqrt (𝔟 ^ (-(dExp / 12)))) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) ∧
      𝔟 ^ (-(dExp / 1000)) ≤ 𝔪 ^ (-(dExp / (1000 * Ab))) ∧
      𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := by
  have hAb0 : 0 < Ab := by linarith
  have hd0 : 0 < dExp := by norm_num [dExp]
  set e : ℝ := dExp / 24 / Ab with he
  have he0 : 0 < e := by positivity
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-e)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop he0
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x * x ^ (-e)) Filter.atTop (nhds 0) := by
    refine (isLittleO_log_rpow_atTop he0).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, div_eq_mul_inv]
  have h3 : Filter.Tendsto (fun x : ℝ => κ * (C * (x ^ (-e) + Real.log x * x ^ (-e)) +
      C' * x ^ (-e))) Filter.atTop (nhds 0) := by
    have := (((h1.add h2).const_mul C).add (h1.const_mul C')).const_mul κ
    simpa using this
  have h4 : Filter.Tendsto (fun x : ℝ => x ^ (-(dExp / 10000 / Ab))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have hθ : 0 < 1 / (4 * L1 * Real.exp (2 * Hs)) := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
    ((h3.eventually_lt_const hθ).and (h4.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)))
  refine ⟨max 1 X, le_max_left _ _, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨g1, g2⟩ := hX 𝔪 ((le_max_right _ _).trans h𝔪)
  have hpow : ∀ a : ℝ, 0 ≤ a → 𝔟 ^ (-a) ≤ 𝔪 ^ (-(a / Ab)) := fun a ha => by
    have h5 : 𝔪 ^ (a / Ab) ≤ 𝔟 ^ a := by
      calc 𝔪 ^ (a / Ab) ≤ (𝔟 ^ Ab) ^ (a / Ab) :=
            Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by positivity)
        _ = 𝔟 ^ a := by
            rw [← Real.rpow_mul h𝔟.le]
            congr 1
            field_simp
    rw [Real.rpow_neg h𝔟.le, Real.rpow_neg h𝔪0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _) h5
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have h6 : 𝔟 ^ (-(dExp / 24)) ≤ 𝔪 ^ (-e) := hpow _ (by positivity)
  have h7 : Real.sqrt (𝔟 ^ (-(dExp / 12))) = 𝔟 ^ (-(dExp / 24)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟.le]
    congr 1
    ring
  refine ⟨?_, ?_, (hpow _ (by positivity)).trans g2.le⟩
  · rw [h7]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ) g1.le
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ C * (1 + Real.log 𝔪) by positivity)
    have h9 := mul_le_mul_of_nonneg_left h6 hC'
    refine (add_le_add h8 h9).trans (le_of_eq ?_)
    ring
  · refine (hpow _ (by positivity)).trans (le_of_eq ?_)
    congr 2
    rw [div_div]

end Process

end Anderson2D.Stage
