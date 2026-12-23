module

public import Anderson2D.SiteTest.Weights
public import Anderson2D.Flow.Chain
public import Anderson2D.Flow.LocalDrift
public import Anderson2D.Flow.Spatial

/-!
# Coordinates of the probe along the root field

The `C²` regularity of the state data on the root domain, and the noise and drift of the probe
coordinates `z_x`, `|z_x|⁴/c_x`, `R` and of the weighted fourth moment `F_v` (§7.1).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Probe

variable {l : ℕ} [NeZero l]

open Filter Topology

/-! ### Calculus of the noise coefficient and the generator -/

/-- The `Z`-slice of a function that is `C²` at a state is `C²`. -/
private theorem coords_sliceZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The `s`-slice of a function that is `C²` at a state is differentiable. -/
private theorem coords_sliceS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The complex lift of a real function that is `C²` at a state is `C²`. -/
private theorem coords_ofReal {f : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ((f p' : ℝ) : ℂ)) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p hf

/-- Composition with a real-linear map commutes with the first two derivatives. -/
private theorem coords_clmZ (L : ℂ →L[ℝ] ℂ) {f : (Site l → ℝ) → ℂ} {x : Site l → ℝ}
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
private theorem coords_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j)) ∧
      gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  have hZ := coords_sliceZ hF
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (coords_clmZ L hZ _).1]
    rw [← Complex.real_smul, ← Complex.real_smul, L.map_smul]
  · have hs : HasDerivAt (fun s => L (F (p.1, s))) (L (deriv (fun s => F (p.1, s)) p.2)) p.2 :=
      L.hasFDerivAt.comp_hasDerivAt p.2 (coords_sliceS hF).hasDerivAt
    simp only [gen, hs.deriv, (coords_clmZ L hZ _).2]
    rw [← map_sum, ← Complex.real_smul, ← Complex.real_smul, map_add, L.map_smul]

/-- The noise coefficient and the generator of a constant vanish. -/
private theorem coords_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => ?_, ?_⟩ <;> simp [noiseCoef, gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- Functions that agree near a state have the same noise coefficients and generator. -/
private theorem coords_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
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
private theorem coords_sum (γ : ℝ) {ι : Type*} [Fintype ι] (F : ι → (Site l → ℝ) × ℝ → ℂ)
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
private theorem coords_sfac (γ : ℝ) {a : ℝ → ℝ} {a' : ℝ} {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (ha : HasDerivAt a a' p.2) (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => (a p'.2 : ℂ) * F p') p j = (a p.2 : ℂ) * noiseCoef γ F p j) ∧
      gen γ (fun p' => (a p'.2 : ℂ) * F p') p = (a' : ℂ) * F p + (a p.2 : ℂ) * gen γ F p := by
  have hZ := coords_sliceZ hF
  have hL := fun v => coords_clmZ (ContinuousLinearMap.mul ℝ ℂ (a p.2 : ℂ)) hZ v
  simp only [ContinuousLinearMap.mul_apply'] at hL
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hL _).1]
    ring
  · have hs : HasDerivAt (fun s => (a s : ℂ) * F (p.1, s))
        ((a' : ℂ) * F (p.1, p.2) + (a p.2 : ℂ) * deriv (fun s => F (p.1, s)) p.2) p.2 :=
      ha.ofReal_comp.mul (coords_sliceS hF).hasDerivAt
    simp only [gen, hs.deriv, (hL _).2, Prod.mk.eta]
    rw [← Finset.mul_sum]
    ring

/-- The inverse rule: if `FG = 1` near `p`, then `n_jF = −F²n_jG` and
`𝓛F = −F²𝓛G + F³∑_j(n_jG)²`. -/
private theorem coords_inv {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (h1 : ∀ᶠ p' in 𝓝 p, F p' * G p' = 1) :
    (∀ j, noiseCoef γ F p j = -(F p ^ 2 * noiseCoef γ G p j)) ∧
      gen γ F p = -(F p ^ 2 * gen γ G p) + F p ^ 3 * ∑ j, noiseCoef γ G p j ^ 2 := by
  obtain ⟨hn, hg⟩ := gen_prod_rule hγ hF hG
  have hc := coords_congr γ (h1 : (fun p' => F p' * G p') =ᶠ[𝓝 p] fun _ => (1 : ℂ))
  obtain ⟨cn, cg⟩ := coords_const γ (1 : ℂ) p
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
private theorem coords_sq {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (h1 : ∀ᶠ p' in 𝓝 p, F p' * F p' = G p') :
    (∀ j, noiseCoef γ G p j = 2 * F p * noiseCoef γ F p j) ∧
      gen γ G p = 2 * F p * gen γ F p + ∑ j, noiseCoef γ F p j ^ 2 := by
  obtain ⟨hn, hg⟩ := gen_prod_rule hγ hF hF
  have hc := coords_congr γ (h1 : (fun p' => F p' * F p') =ᶠ[𝓝 p] G)
  refine ⟨fun j => ?_, ?_⟩
  · rw [← hc.1 j, hn j]
    ring
  · rw [← hc.2, hg]
    simp only [sq]
    ring

/-- A constant factor: `n_j(cF) = c·n_jF` and `𝓛(cF) = c·𝓛F`. -/
private theorem coords_cmul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  obtain ⟨hn, hg⟩ := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  obtain ⟨cn, cg⟩ := coords_const γ c p
  refine ⟨fun j => by rw [hn j, cn j]; ring, by rw [hg, cg]; simp [cn]⟩

/-- `‖f‖²` is `C²` where `f` is. -/
private theorem coords_normSq {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ‖f p'‖ ^ 2) p := by
  have h : (fun p' => ‖f p'‖ ^ 2) = fun p' => (f p').re ^ 2 + (f p').im ^ 2 :=
    funext fun p' => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p hf).pow 2)

/-! ### The state data -/

/-- `h = β/𝔪` as a function of `s`: `γe^{−s}/(1/γ)`, with derivative `−h`. -/
private theorem coords_hderiv (γ s : ℝ) :
    HasDerivAt (fun s => remVar γ s / (1 / γ)) (-(remVar γ s / (1 / γ))) s := by
  have := (((hasDerivAt_neg s).exp).const_mul γ).div_const (1 / γ)
  simp only [remVar]
  convert this using 1
  ring

/-- The square root is `C²` at a positive point. -/
private theorem coords_sqrtAt {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- The square root of a positive `C²` function is `C²`. -/
private theorem coords_sqrt {f : (Site l → ℝ) × ℝ → ℝ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : 0 < f p) :
    ContDiffAt ℝ 2 (fun p' => Real.sqrt (f p')) p :=
  (coords_sqrtAt h0).comp p hf

/-- `h = β/𝔪` is smooth in the state. -/
private theorem coords_hsmooth (γ : ℝ) :
    ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) := by
  simp only [remVar]
  fun_prop

/-- At a state of `𝒰`: `𝔪, β > 0`, `y > 0`, the Ward identity `C − C* = 2iCC*`, normality,
`Im C_aa = 𝔪c_a`, `c > 0`, and `I − 𝒬` invertible. -/
private theorem coords_data {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) :
    0 < (stateData E γ p).m ∧ 0 < (stateData E γ p).β ∧ (∀ a, 0 < (stateData E γ p).y a) ∧
      (stateData E γ p).C - (stateData E γ p).Cᴴ =
        (2 * Complex.I) • ((stateData E γ p).C * (stateData E γ p).Cᴴ) ∧
      (stateData E γ p).C * (stateData E γ p).Cᴴ = (stateData E γ p).Cᴴ * (stateData E γ p).C ∧
      (∀ a, ((stateData E γ p).C a a).im = (stateData E γ p).m * (stateData E γ p).mass a) ∧
      (∀ a, 0 < (stateData E γ p).mass a) ∧ IsUnit (1 - (stateData E γ p).Qd).det := by
  obtain ⟨hroot, q, hq0, hq1, hgap⟩ := gen_root hγ hp
  have hm : 0 < (stateData E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData E γ p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨-, hsk, hcm, -, hdg, -, hms, -, hdet, -⟩ :=
    resp_markov (gen_herm p.1) (gen_real p.1) (stateData E γ p) hm hβ hroot rfl ⟨hq0, hq1⟩ hgap
  exact ⟨hm, hβ, hroot.2.2, hsk, hcm, hdg, fun a => (hms a).1, hdet⟩

/-- `n_jy_a = y_a Im u(j)_a` and `𝓛y_a = y_a Im v_a`. -/
private theorem coords_y {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (a : Site l) :
    (∀ j, noiseCoef γ (fun p' => (((stateData E γ p').y a : ℝ) : ℂ)) p j =
      (((stateData E γ p).y a * ((stateData E γ p).u j a).im : ℝ) : ℂ)) ∧
      gen γ (fun p' => (((stateData E γ p').y a : ℝ) : ℂ)) p =
        (((stateData E γ p).y a * ((stateData E γ p).v a).im : ℝ) : ℂ) := by
  have hc := coords_clm γ (Complex.ofRealCLM.comp Complex.imCLM) (gen_smooth hγ hp a)
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply] at hc
  have hr := rootField_response hγ hp
  refine ⟨fun j => ?_, ?_⟩
  · change noiseCoef γ (fun p' => (((rootField E γ p' a).im : ℝ) : ℂ)) p j = _
    rw [hc.1 j, (hr j a).1, Complex.im_ofReal_mul]
  · change gen γ (fun p' => (((rootField E γ p' a).im : ℝ) : ℂ)) p = _
    rw [hc.2, (hr a a).2, Complex.im_ofReal_mul]

/-- The weight `r_b = (h y_b)^{−1/2}` is `C²`, with `n_jr_b = −r_b Im u(j)_b/2` and
`𝓛r_b = r_b(1/2 − Im v_b/2 + 3∑_i(Im u(i)_b)²/8)`. -/
private theorem coords_r {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (b : Site l) :
    ContDiffAt ℝ 2 (fun p' =>
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' =>
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)) p j =
      -((((Real.sqrt ((stateData E γ p).h * (stateData E γ p).y b))⁻¹ : ℝ) : ℂ) *
        ((((stateData E γ p).u j b).im / 2 : ℝ) : ℂ))) ∧
    gen γ (fun p' =>
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)) p =
      (((Real.sqrt ((stateData E γ p).h * (stateData E γ p).y b))⁻¹ : ℝ) : ℂ) *
        ((1 / 2 - ((stateData E γ p).v b).im / 2 +
          3 * (∑ i, ((stateData E γ p).u i b).im ^ 2) / 8 : ℝ) : ℂ) := by
  have hY : ContDiffAt ℝ 2 (fun p' => (stateData E γ p').y b) p := gen_y_smooth hγ hp b
  have hy0 : 0 < (stateData E γ p).y b := (coords_data hγ hp).2.2.1 b
  have hev : ∀ᶠ p' in 𝓝 p, 0 < (stateData E γ p').y b :=
    hY.continuousAt.eventually (lt_mem_nhds hy0)
  have hpos : ∀ s, 0 < remVar γ s / (1 / γ) := fun s =>
    div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.mpr hγ)
  set g : (Site l → ℝ) × ℝ → ℝ := fun p' => (stateData E γ p').h * (stateData E γ p').y b
    with hgdef
  have hgc : ContDiffAt ℝ 2 g p := (coords_hsmooth γ).contDiffAt.mul hY
  have hg0 : 0 < g p := mul_pos (hpos _) hy0
  have hgev : ∀ᶠ p' in 𝓝 p, 0 < g p' := hev.mono fun p' h => mul_pos (hpos _) h
  have hσc : ContDiffAt ℝ 2 (fun p' => Real.sqrt (g p')) p := coords_sqrt hgc hg0
  have hrc : ContDiffAt ℝ 2 (fun p' => (Real.sqrt (g p'))⁻¹) p :=
    hσc.inv (Real.sqrt_pos.mpr hg0).ne'
  refine ⟨coords_ofReal hrc, ?_⟩
  -- noise and drift of `g`
  have hG := coords_sfac γ (coords_hderiv γ p.2) (coords_ofReal hY)
  have hyv := coords_y hγ hp b
  have hgfun : (fun p' => ((g p' : ℝ) : ℂ)) =
      fun p' => ((remVar γ p'.2 / (1 / γ) : ℝ) : ℂ) * (((stateData E γ p').y b : ℝ) : ℂ) := by
    funext p'
    simp only [hgdef, Complex.ofReal_mul]
    rfl
  -- the square root and its inverse
  have hS := coords_sq hγ (coords_ofReal hσc) (G := fun p' => ((g p' : ℝ) : ℂ))
    (hgev.mono fun p' h => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt h.le])
  have hR := coords_inv hγ (coords_ofReal hrc) (coords_ofReal hσc)
    (hgev.mono fun p' h => by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne', Complex.ofReal_one])
  rw [hgfun] at hS
  simp only [hG.1, hG.2, hyv.1, hyv.2] at hS
  have hdh : remVar γ p.2 / (1 / γ) = (stateData E γ p).h := rfl
  rw [hdh] at hS
  set d := stateData E γ p with hd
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

/-- The coordinates of `stateData` are `C²` at a state of `𝒰`. -/
theorem stateData_contDiff {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData E γ p').G a b) p ∧
      ContDiffAt ℝ 2 (fun p' => (stateData E γ p').ν a) p ∧
      ContDiffAt ℝ 2 (fun p' => (stateData E γ p').mass a) p ∧
      ContDiffAt ℝ 2 (fun p' => (stateData E γ p').C a b) p ∧
      ContDiffAt ℝ 2 (fun p' => probeZ (stateData E γ p') ξ a) p ∧
      ContDiffAt ℝ 2 (fun p' => probeZhat (stateData E γ p') ξ a) p := by
  have hY := fun x => gen_y_smooth hγ hp x
  have hy := (coords_data hγ hp).2.2.1
  have hG : ∀ a b, ContDiffAt ℝ 2 (fun p' => (stateData E γ p').G a b) p :=
    fun a b => gen_stateG_smooth hγ hp a b
  have hH : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (stateData E γ p').h) p :=
    (coords_hsmooth γ).contDiffAt
  have hB : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (stateData E γ p').β) p := by
    have : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2) := by
      simp only [remVar]
      fun_prop
    exact this.contDiffAt
  have hsq : ∀ x, ContDiffAt ℝ 2 (fun p' => Real.sqrt ((stateData E γ p').y x)) p :=
    fun x => coords_sqrt (hY x) (hy x)
  have hsq' : ∀ x, ContDiffAt ℝ 2
      (fun p' => Real.sqrt ((stateData E γ p').h * (stateData E γ p').y x)) p :=
    fun x => coords_sqrt (hH.mul (hY x))
      (mul_pos (div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.mpr hγ)) (hy x))
  have hM : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => (stateData E γ p').m) p :=
    contDiffAt_const
  refine ⟨hG a b, gen_smooth hγ hp a, hH.mul ((hY a).pow 2), ?_, ?_, ?_⟩
  · exact (((coords_ofReal hB).mul (coords_ofReal (hsq a))).mul (hG a b)).mul
      (coords_ofReal (hsq b))
  · exact (coords_ofReal (hM.mul (hsq' a))).mul
      (ContDiffAt.sum fun x _ => (hG a x).mul contDiffAt_const)
  · refine (coords_ofReal (hM.mul (hsq' a))).mul
      (ContDiffAt.sum fun x _ => ?_)
    exact (Complex.conjCLE.contDiff.contDiffAt.comp p (hG x a)).mul contDiffAt_const

/-! ### The output `z` and its weights -/

/-- `z = Cw` and `ẑ = C*w` with `w_b = ξ_b (h y_b)^{−1/2}`, for `𝔪, β, y > 0`. -/
private theorem coords_zC (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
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
private theorem coords_Nxi (d : RespData l) (j : Site l) (w : Site l → ℂ) :
    d.Nxi j *ᵥ w = -(d.C *ᵥ fun y => d.ξ j y * (d.C *ᵥ w) y) := by
  rw [RespData.Nxi, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 2
  funext y
  rw [mulVec_diagonal]

/-- `(C𝒱C)w = C𝒱(Cw)`. -/
private theorem coords_CVC (d : RespData l) (w : Site l → ℂ) :
    (d.C * d.Vc * d.C) *ᵥ w = d.C *ᵥ (d.Vc *ᵥ (d.C *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]

/-- The collection of terms in the drift of `C_xb r_b`. -/
private theorem coords_Cralg (C K R vx vb : ℂ) (ux ub N : Site l → ℂ) :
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
private theorem coords_RQalg (C K Ra Rb va : ℂ) (ua N : Site l → ℂ) :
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
private theorem coords_Cr {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (x b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData E γ p').C x b *
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => (stateData E γ p').C x b *
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)) p j =
      (((Real.sqrt ((stateData E γ p).h * (stateData E γ p).y b))⁻¹ : ℝ) : ℂ) *
        ((stateData E γ p).Nxi j x b +
          ((((stateData E γ p).u j x).im / 2 : ℝ) : ℂ) * (stateData E γ p).C x b)) ∧
    gen γ (fun p' => (stateData E γ p').C x b *
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)) p =
      (((Real.sqrt ((stateData E γ p).h * (stateData E γ p).y b))⁻¹ : ℝ) : ℂ) *
        (((-1 / 2 + ((stateData E γ p).v x).im / 2 -
          (∑ i, ((stateData E γ p).u i x).im ^ 2) / 8 : ℝ) : ℂ) * (stateData E γ p).C x b +
          ((stateData E γ p).C * (stateData E γ p).Vc * (stateData E γ p).C) x b +
          (∑ i, (((stateData E γ p).u i x).im : ℂ) * (stateData E γ p).Nxi i x b) / 2) := by
  have hr := coords_r hγ hp b
  have hC := (stateData_contDiff hγ hp 0 x b).2.2.2.1
  have hP := gen_prod_rule hγ hC hr.1
  have hCr := fun i => C_response hγ hp i x b
  refine ⟨hC.mul hr.1, fun j => ?_, ?_⟩
  · rw [hP.1 j, (hCr j).1, hr.2.1]
    push_cast
    ring
  · rw [hP.2, (hCr x).2, hr.2.2]
    simp only [fun i => (hCr i).1, hr.2.1]
    have := coords_Cralg ((stateData E γ p).C x b)
      (((stateData E γ p).C * (stateData E γ p).Vc * (stateData E γ p).C) x b)
      (((Real.sqrt ((stateData E γ p).h * (stateData E γ p).y b))⁻¹ : ℝ) : ℂ)
      (((stateData E γ p).v x).im : ℂ) (((stateData E γ p).v b).im : ℂ)
      (fun i => (((stateData E γ p).u i x).im : ℂ)) (fun i => (((stateData E γ p).u i b).im : ℂ))
      (fun i => (stateData E γ p).Nxi i x b)
    beta_reduce at this
    push_cast at this ⊢
    linear_combination this

/-- Near a state of `𝒰`, `z_x = ∑_b ξ_b C_xb r_b` with `r_b = (h y_b)^{−1/2}`. -/
private theorem coords_zev {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) (x : Site l) :
    (fun p' => probeZ (stateData E γ p') ξ x) =ᶠ[𝓝 p] fun p' => ∑ b, ξ b *
      ((stateData E γ p').C x b *
        (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)) := by
  have hy := (coords_data hγ hp).2.2.1
  have hev : ∀ᶠ p' in 𝓝 p, ∀ b, 0 < (stateData E γ p').y b :=
    Filter.eventually_all.2 fun b => (gen_y_smooth hγ hp b).continuousAt.eventually
      (lt_mem_nhds (hy b))
  filter_upwards [hev] with p' hp'
  exact (coords_zC (stateData E γ p') (one_div_pos.mpr hγ) (mul_pos hγ (Real.exp_pos _)) hp'
    ξ x).1

/-- (N1) and (D1): noise and drift of `z_x`. -/
theorem coords_z {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (ξ : Site l → ℂ) (d : RespData l) (hd : d = stateData E γ p) (z : Site l → ℂ)
    (hz : z = probeZ d ξ) (j x : Site l) :
    noiseCoef γ (fun p' => probeZ (stateData E γ p') ξ x) p j =
        -(d.C *ᵥ fun y => d.ξ j y * z y) x + (((d.u j x).im / 2 : ℝ) : ℂ) * z x ∧
      gen γ (fun p' => probeZ (stateData E γ p') ξ x) p =
        ((-1 / 2 + (d.v x).im / 2 - (∑ i, (d.u i x).im ^ 2) / 8 : ℝ) : ℂ) * z x +
          (d.C *ᵥ (d.Vc *ᵥ z)) x -
          (∑ i, ((d.u i x).im : ℂ) * (d.C *ᵥ fun y => d.ξ i y * z y) x) / 2 := by
  subst hd hz
  obtain ⟨hm, hβ, hy, -⟩ := coords_data hγ hp
  set d := stateData E γ p with hd
  set w : Site l → ℂ := fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) with hw
  have hzw : probeZ d ξ = d.C *ᵥ w := funext fun y => by
    rw [(coords_zC d hm hβ hy ξ y).1]
    simp only [mulVec, dotProduct, hw]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hzw]
  have hT := fun b => coords_Cr hγ hp x b
  have hc := coords_congr γ (coords_zev hγ hp ξ x)
  have hS := coords_sum γ _ (fun b => coords_sliceZ ((contDiffAt_const (c := ξ b)).mul (hT b).1))
    (fun b => coords_sliceS ((contDiffAt_const (c := ξ b)).mul (hT b).1))
  have hK := fun b => coords_cmul hγ (ξ b) (hT b).1
  refine ⟨?_, ?_⟩
  · rw [hc.1 j, hS.1 j]
    simp only [(hK _).1, (hT _).2.1, ← hd]
    have e : ∀ b, ξ b * ((((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) * (d.Nxi j x b +
        (((d.u j x).im / 2 : ℝ) : ℂ) * d.C x b)) =
        d.Nxi j x b * w b + (((d.u j x).im / 2 : ℝ) : ℂ) * (d.C x b * w b) := fun b => by
      simp only [hw]
      ring
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hN := congrFun (coords_Nxi d j w) x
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
      rw [← coords_CVC]
      rfl
    have h3 : ∑ i, ∑ b, ((d.u i x).im : ℂ) * (d.Nxi i x b * w b) =
        -∑ i, ((d.u i x).im : ℂ) * (d.C *ᵥ fun y => d.ξ i y * (d.C *ᵥ w) y) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← mul_neg, ← Pi.neg_apply, ← coords_Nxi]
      rfl
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm, h1, h2, h3]
    ring

/-! ### The coordinate `q_x = |z_x|⁴/c_x` -/

/-- The collection of terms in the drift of `|z_x|²`. -/
private theorem coords_Walg (Z Zc b bc ϑ : ℂ) (a ac υ : Site l → ℂ) :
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
private theorem coords_ιalg (ι c ϑ : ℂ) (υ : Site l → ℂ) (h : ι * c = 1) :
    -(ι ^ 2 * (c * (-1 + 2 * ϑ + ∑ i, υ i ^ 2))) + ι ^ 3 * ∑ j, (c * (2 * υ j)) ^ 2 =
      ι * (1 - 2 * ϑ + 3 * ∑ i, υ i ^ 2) := by
  have E : ∑ j, (c * (2 * υ j)) ^ 2 = 4 * c ^ 2 * ∑ i, υ i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [E]
  linear_combination (-ι * (-1 + 2 * ϑ + ∑ i, υ i ^ 2) + 4 * ι * (∑ i, υ i ^ 2) * (ι * c + 1)) * h

/-- The collection of terms in the drift of `q_x = W²ι`, `W = |z_x|²`, `ι = 1/c_x`. -/
private theorem coords_qalg (W β A ι ϑ : ℂ) (s υ : Site l → ℂ) :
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
theorem coords_q {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (ξ : Site l → ℂ) (d : RespData l) (hd : d = stateData E γ p) (z : Site l → ℂ)
    (hz : z = probeZ d ξ) (j x : Site l) :
    noiseCoef γ (fun p' => ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
        (stateData E γ p').mass x : ℝ) : ℂ)) p j =
        ((-4 * ‖z x‖ ^ 2 * (star (z x) * (d.C *ᵥ fun y => d.ξ j y * z y) x).re /
          d.mass x : ℝ) : ℂ) ∧
      gen γ (fun p' => ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
        (stateData E γ p').mass x : ℝ) : ℂ)) p =
        ((-(‖z x‖ ^ 4 / d.mass x) + (4 * ‖z x‖ ^ 2 * (star (z x) * (d.C *ᵥ (d.Vc *ᵥ z)) x).re +
          2 * ‖z x‖ ^ 2 * (∑ i, ‖(d.C *ᵥ fun y => d.ξ i y * z y) x‖ ^ 2) +
          4 * ∑ i, ((star (z x) * (d.C *ᵥ fun y => d.ξ i y * z y) x).re) ^ 2) / d.mass x : ℝ) :
          ℂ) := by
  subst hd hz
  obtain ⟨-, -, -, -, -, -, hcpos, -⟩ := coords_data hγ hp
  have hsd := stateData_contDiff hγ hp ξ x x
  have hZc : ContDiffAt ℝ 2 (fun p' => probeZ (stateData E γ p') ξ x) p := hsd.2.2.2.2.1
  have hZs : ContDiffAt ℝ 2 (fun p' => (starRingEnd ℂ) (probeZ (stateData E γ p') ξ x)) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p hZc
  have hW := hZc.mul hZs
  have hcc : ContDiffAt ℝ 2 (fun p' => (((stateData E γ p').mass x : ℝ) : ℂ)) p :=
    coords_ofReal hsd.2.2.1
  have hιc : ContDiffAt ℝ 2 (fun p' => ((((stateData E γ p').mass x)⁻¹ : ℝ) : ℂ)) p :=
    coords_ofReal (hsd.2.2.1.inv (hcpos x).ne')
  have hev : ∀ᶠ p' in 𝓝 p, 0 < (stateData E γ p').mass x :=
    hsd.2.2.1.continuousAt.eventually (lt_mem_nhds (hcpos x))
  have hI := coords_inv hγ hιc hcc (hev.mono fun p' h => by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ h.ne', Complex.ofReal_one])
  have hL := fun j => logY_response hγ hp j x
  have hz := fun j => coords_z hγ hp ξ _ rfl _ rfl j x
  have hC := coords_clm γ Complex.conjCLE.toContinuousLinearMap hZc
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hC
  have P3 := gen_prod_rule hγ hZc hZs
  have P2 := gen_prod_rule hγ hW hW
  have P1 := gen_prod_rule hγ (hW.mul hW) hιc
  have hfun : (fun p' => ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
      (stateData E γ p').mass x : ℝ) : ℂ)) = fun p' =>
      probeZ (stateData E γ p') ξ x * (starRingEnd ℂ) (probeZ (stateData E γ p') ξ x) *
        (probeZ (stateData E γ p') ξ x * (starRingEnd ℂ) (probeZ (stateData E γ p') ξ x)) *
        ((((stateData E γ p').mass x)⁻¹ : ℝ) : ℂ) := by
    funext p'
    rw [Complex.mul_conj']
    push_cast
    ring
  set d := stateData E γ p with hd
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
  have hnW : ∀ j, noiseCoef γ (fun p' => probeZ (stateData E γ p') ξ x *
      (starRingEnd ℂ) (probeZ (stateData E γ p') ξ x)) p j =
      -((starRingEnd ℂ) Z * a j + Z * (starRingEnd ℂ) (a j)) +
        (υ j : ℂ) * (Z * (starRingEnd ℂ) Z) := fun j => by
    rw [P3.1 j, hC.1 j, (hz j).1]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hgW : gen γ (fun p' => probeZ (stateData E γ p') ξ x *
      (starRingEnd ℂ) (probeZ (stateData E γ p') ξ x)) p =
      (-1 + (ϑ : ℂ)) * (Z * (starRingEnd ℂ) Z) + ((starRingEnd ℂ) Z * b + Z * (starRingEnd ℂ) b) -
        (∑ j, (υ j : ℂ) * ((starRingEnd ℂ) Z * a j + Z * (starRingEnd ℂ) (a j))) +
        ∑ j, a j * (starRingEnd ℂ) (a j) := by
    rw [P3.2, hC.2, (hz x).2]
    simp only [hC.1, fun j => (hz j).1, map_add, map_sub, map_neg, map_mul, map_div₀, map_sum,
      Complex.conj_ofReal, map_ofNat]
    have := coords_Walg Z ((starRingEnd ℂ) Z) b ((starRingEnd ℂ) b) (ϑ : ℂ) a
      (fun j => (starRingEnd ℂ) (a j)) (fun j => (υ j : ℂ))
    beta_reduce at this
    push_cast
    linear_combination this
  -- the noise and drift of `ι = 1/c_x`
  have hnι : ∀ j, noiseCoef γ (fun p' => ((((stateData E γ p').mass x)⁻¹ : ℝ) : ℂ)) p j =
      -2 * (υ j : ℂ) * ι := fun j => by
    rw [hI.1 j, (hL j).2.2.1]
    push_cast
    linear_combination (-2 * (υ j : ℂ) * ι) * hιc1
  have hgι : gen γ (fun p' => ((((stateData E γ p').mass x)⁻¹ : ℝ) : ℂ)) p =
      ι * (1 - 2 * (ϑ : ℂ) + 3 * ∑ i, (υ i : ℂ) ^ 2) := by
    rw [hI.2, (hL x).2.2.2]
    simp only [fun j => (hL j).2.2.1]
    have := coords_ιalg ι (c : ℂ) (ϑ : ℂ) (fun j => (υ j : ℂ)) hιc1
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
    have key := coords_qalg (Z * (starRingEnd ℂ) Z) ((starRingEnd ℂ) Z * b + Z * (starRingEnd ℂ) b)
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
private theorem coords_zw (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) :
    probeZ d ξ = d.C *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) ∧
      probeZhat d ξ = d.Cᴴ *ᵥ (fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ)) := by
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · rw [(coords_zC d hm hβ hy ξ y).1]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [(coords_zC d hm hβ hy ξ y).2]
    simp only [mulVec, dotProduct, conjTranspose_apply]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- `‖Cw‖₂² = Im(w*Cw)` from `C − C* = 2iCC*` and `CC* = C*C`. -/
private theorem coords_ward (C : Matrix (Site l) (Site l) ℂ)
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

/-- Near a state of `𝒰`, `R = Im ∑_{a,b} ξ̄_a ξ_b r_a C_ab r_b`. -/
private theorem coords_Rev {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) :
    (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) =ᶠ[𝓝 p] fun p' =>
      (((∑ a, ∑ b, (star (ξ a) * ξ b) *
        ((((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y a))⁻¹ : ℝ) : ℂ) *
          ((stateData E γ p').C a b *
            (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)))).im :
        ℝ) : ℂ) := by
  filter_upwards [(rootField_smooth E γ hγ).1.mem_nhds hp] with p' hp'
  obtain ⟨hm, hβ, hy, hsk, hcm, -⟩ := coords_data hγ hp'
  rw [sqSum, (coords_zw _ hm hβ hy ξ).1, coords_ward _ hsk hcm]
  congr 2
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- (N3), (D3) and `R²`: noise and drift of `R = ‖z‖₂²` and of `R²`. -/
theorem coords_R {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (ξ : Site l → ℂ) (d : RespData l) (hd : d = stateData E γ p) (z : Site l → ℂ)
    (hz : z = probeZ d ξ) (j : Site l) :
    noiseCoef γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p j =
        ((-(∑ a, star (probeZhat d ξ a) * d.ξ j a * z a).im : ℝ) : ℂ) ∧
      gen γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p =
        (((∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ z) a).im : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) ^ 2 : ℝ) : ℂ)) p j =
        ((2 * sqSum z * -(∑ a, star (probeZhat d ξ a) * d.ξ j a * z a).im : ℝ) : ℂ) ∧
      gen γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) ^ 2 : ℝ) : ℂ)) p =
        ((2 * sqSum z * (∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ z) a).im +
          ∑ i, ((∑ a, star (probeZhat d ξ a) * d.ξ i a * z a).im) ^ 2 : ℝ) : ℂ) := by
  subst hd hz
  obtain ⟨hm, hβ, hy, -⟩ := coords_data hγ hp
  have hr := fun a => coords_r hγ hp a
  have hT := fun a b => coords_Cr hγ hp a b
  have hU : ∀ a b, ContDiffAt ℝ 2 (fun p' =>
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData E γ p').C a b *
          (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ))) p :=
    fun a b => (hr a).1.mul (hT a b).1
  have hV : ∀ a b, ContDiffAt ℝ 2 (fun p' => (star (ξ a) * ξ b) *
      ((((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData E γ p').C a b *
          (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)))) p :=
    fun a b => contDiffAt_const.mul (hU a b)
  have hW : ∀ a, ContDiffAt ℝ 2 (fun p' => ∑ b, (star (ξ a) * ξ b) *
      ((((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData E γ p').C a b *
          (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ)))) p :=
    fun a => ContDiffAt.sum fun b _ => hV a b
  have hQ := ContDiffAt.sum (s := Finset.univ) fun a _ => hW a
  have hS1 := coords_sum γ _ (fun a => coords_sliceZ (hW a)) (fun a => coords_sliceS (hW a))
  have hS2 := fun a => coords_sum γ _ (fun b => coords_sliceZ (hV a b))
    (fun b => coords_sliceS (hV a b))
  have hK := fun a b => coords_cmul hγ (star (ξ a) * ξ b) (hU a b)
  have hP := fun a b => gen_prod_rule hγ (hr a).1 (hT a b).1
  have hL := coords_clm γ (Complex.ofRealCLM.comp Complex.imCLM) hQ
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.imCLM_apply] at hL
  have hc := coords_congr γ (coords_Rev hγ hp ξ)
  set d := stateData E γ p with hd
  set w : Site l → ℂ := fun b => ξ b * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) with hw
  obtain ⟨hzw, hzhw⟩ := coords_zw d hm hβ hy ξ
  -- the terms `r_a C_ab r_b`
  have hn : ∀ j a b, noiseCoef γ (fun p' =>
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData E γ p').C a b *
          (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ))) p j =
      (((Real.sqrt (d.h * d.y a))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) *
        d.Nxi j a b := fun j a b => by
    rw [(hP a b).1 j, (hr a).2.1, (hT a b).2.1]
    push_cast
    ring
  have hg : ∀ a b, gen γ (fun p' =>
      (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y a))⁻¹ : ℝ) : ℂ) *
        ((stateData E γ p').C a b *
          (((Real.sqrt ((stateData E γ p').h * (stateData E γ p').y b))⁻¹ : ℝ) : ℂ))) p =
      (((Real.sqrt (d.h * d.y a))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d.h * d.y b))⁻¹ : ℝ) : ℂ) *
        (d.C * d.Vc * d.C) a b := fun a b => by
    rw [(hP a b).2, (hr a).2.2, (hT a b).2.2]
    simp only [(hr a).2.1, (hT a b).2.1]
    have := coords_RQalg (d.C a b) ((d.C * d.Vc * d.C) a b)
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
    rw [coords_Nxi, dotProduct_neg, dotProduct_mulVec, hvC, ← hzhw, ← hzw]
    simp only [dotProduct, Pi.star_apply, mul_assoc]
  have hG : star w ⬝ᵥ ((d.C * d.Vc * d.C) *ᵥ w) =
      ∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ probeZ d ξ) a := by
    rw [coords_CVC, dotProduct_mulVec, hvC, ← hzhw, ← hzw]
    rfl
  have hnR : ∀ j, noiseCoef γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p j =
      ((-(∑ a, star (probeZhat d ξ a) * d.ξ j a * probeZ d ξ a).im : ℝ) : ℂ) := fun j => by
    rw [hc.1 j, hL.1 j, hS1.1 j]
    simp only [fun a => (hS2 a).1 j, fun a b => (hK a b).1 j, hn]
    rw [hpair, hN, Complex.neg_im]
  have hgR : gen γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p =
      (((∑ a, star (probeZhat d ξ a) * (d.Vc *ᵥ probeZ d ξ) a).im : ℝ) : ℂ) := by
    rw [hc.2, hL.2, hS1.2]
    simp only [fun a => (hS2 a).2, fun a b => (hK a b).2, hg]
    rw [hpair, hG]
  -- the square `R²`
  have hRc : ContDiffAt ℝ 2 (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p :=
    coords_ofReal (ContDiffAt.sum fun x _ =>
      coords_normSq (stateData_contDiff hγ hp ξ x x).2.2.2.2.1)
  have hsq := coords_sq hγ hRc
    (G := fun p' => ((sqSum (probeZ (stateData E γ p') ξ) ^ 2 : ℝ) : ℂ))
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
theorem coords_bare (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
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

/-- `R = ‖z‖₂²` is `C²` at a state of `𝒰`. -/
private theorem coords_Rsmooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => sqSum (probeZ (stateData E γ p') ξ)) p :=
  ContDiffAt.sum fun x _ => coords_normSq (stateData_contDiff hγ hp ξ x x).2.2.2.2.1

/-- `q_x = |z_x|⁴/c_x` is `C²` at a state of `𝒰`. -/
private theorem coords_qsmooth {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
      (stateData E γ p').mass x : ℝ) : ℂ)) p := by
  have hsd := stateData_contDiff hγ hp ξ x x
  have h := ((coords_normSq hsd.2.2.2.2.1).pow 2).div hsd.2.2.1
    ((coords_data hγ hp).2.2.2.2.2.2.1 x).ne'
  simp only [← pow_mul] at h
  exact coords_ofReal h

/-- `𝓛∑_x v(s)_x⁴G_x = ∑_x ((v_x⁴)′G_x + v_x⁴𝓛G_x)` for `C²` coordinates `G_x`. -/
private theorem coords_bridge (γ : ℝ) {p : (Site l → ℝ) × ℝ} (v : ℝ → Site l → ℝ)
    (v4' : Site l → ℝ) (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (G : Site l → (Site l → ℝ) × ℝ → ℂ) (hG : ∀ x, ContDiffAt ℝ 2 (G x) p) :
    gen γ (fun p' => ∑ x, ((v p'.2 x ^ 4 : ℝ) : ℂ) * G x p') p =
      ∑ x, ((v4' x : ℂ) * G x p + ((v p.2 x ^ 4 : ℝ) : ℂ) * gen γ (G x) p) := by
  have hS := coords_sum γ (fun x p' => ((v p'.2 x ^ 4 : ℝ) : ℂ) * G x p')
    (fun x => (contDiffAt_const (c := ((v p.2 x ^ 4 : ℝ) : ℂ))).mul (coords_sliceZ (hG x)))
    (fun x => (hv x).ofReal_comp.differentiableAt.mul (coords_sliceS (hG x)))
  rw [hS.2]
  exact Finset.sum_congr rfl fun x _ => (coords_sfac γ (hv x) (hG x)).2

/-- `n_jF_v = ∑_x v_x⁴ n_jq_x` for a fixed multiplier `v`. -/
private theorem coords_Fnoise {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) (v : Site l → ℝ) (j : Site l) :
    noiseCoef γ (fun p' => ((probeF (stateData E γ p') v (probeZ (stateData E γ p') ξ) : ℝ) :
      ℂ)) p j = ∑ x, ((v x ^ 4 : ℝ) : ℂ) * noiseCoef γ (fun p' =>
        ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 / (stateData E γ p').mass x : ℝ) : ℂ)) p j := by
  have hfun : (fun p' => ((probeF (stateData E γ p') v (probeZ (stateData E γ p') ξ) : ℝ) :
      ℂ)) = fun p' => ∑ x, ((v x ^ 4 : ℝ) : ℂ) *
        ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 / (stateData E γ p').mass x : ℝ) : ℂ) := by
    funext p'
    simp only [probeF]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  have hc := fun x => (contDiffAt_const (c := ((v x ^ 4 : ℝ) : ℂ))).mul
    (coords_qsmooth hγ hp ξ x)
  rw [hfun, (coords_sum γ _ (fun x => coords_sliceZ (hc x)) (fun x => coords_sliceS (hc x))).1 j]
  exact Finset.sum_congr rfl fun x _ => (coords_cmul hγ _ (coords_qsmooth hγ hp ξ x)).1 j

/-- The collection of terms in the drift of `Y = ∑_x v_x⁴q_x/R²`. -/
private theorem coords_Yalg (v4' V Q LQ nR : Site l → ℂ) (nQ : Site l → Site l → ℂ) (R LR : ℂ)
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
theorem coords_Y {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain E γ)
    (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ)
    (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (d : RespData l) (hd : d = stateData E γ p) (z : Site l → ℂ) (hz : z = probeZ d ξ)
    (hR : 0 < sqSum z) :
    gen γ (fun p' => ((probeF (stateData E γ p') (v p'.2) (probeZ (stateData E γ p') ξ) /
        sqSum (probeZ (stateData E γ p') ξ) ^ 2 : ℝ) : ℂ)) p =
      (∑ x, ((v4' x : ℂ) * ((‖z x‖ ^ 4 / d.mass x : ℝ) : ℂ) + ((v p.2 x ^ 4 : ℝ) : ℂ) *
          gen γ (fun p' => ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
            (stateData E γ p').mass x : ℝ) : ℂ)) p)) / ((sqSum z ^ 2 : ℝ) : ℂ) -
        2 * ((probeF d (v p.2) z : ℝ) : ℂ) *
          gen γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p /
          ((sqSum z ^ 3 : ℝ) : ℂ) -
        2 * (∑ j, noiseCoef γ (fun p' => ((probeF (stateData E γ p') (v p.2)
            (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p j *
          noiseCoef γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p j) /
          ((sqSum z ^ 3 : ℝ) : ℂ) +
        3 * ((probeF d (v p.2) z : ℝ) : ℂ) * (∑ j, noiseCoef γ (fun p' =>
            ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p j ^ 2) /
          ((sqSum z ^ 4 : ℝ) : ℂ) := by
  subst hd hz
  have hRr := coords_Rsmooth hγ hp ξ
  have hRc := coords_ofReal hRr
  have hR2 : ContDiffAt ℝ 2 (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) ^ 2 : ℝ) : ℂ)) p :=
    coords_ofReal (hRr.pow 2)
  have hιc : ContDiffAt ℝ 2 (fun p' => (((sqSum (probeZ (stateData E γ p') ξ) ^ 2)⁻¹ : ℝ) :
      ℂ)) p := coords_ofReal ((hRr.pow 2).inv (pow_pos hR 2).ne')
  have hev : ∀ᶠ p' in 𝓝 p, 0 < sqSum (probeZ (stateData E γ p') ξ) :=
    hRr.continuousAt.eventually (lt_mem_nhds hR)
  have hI := coords_inv hγ hιc hR2 (hev.mono fun p' h => by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos h 2).ne', Complex.ofReal_one])
  have hsq := coords_sq hγ hRc
    (G := fun p' => ((sqSum (probeZ (stateData E γ p') ξ) ^ 2 : ℝ) : ℂ))
    (Eventually.of_forall fun p' => by push_cast; ring)
  have hQ := fun x => coords_qsmooth hγ hp ξ x
  have hG := fun x => (hQ x).mul hιc
  have hfun : (fun p' => ((probeF (stateData E γ p') (v p'.2) (probeZ (stateData E γ p') ξ) /
      sqSum (probeZ (stateData E γ p') ξ) ^ 2 : ℝ) : ℂ)) = fun p' => ∑ x,
        ((v p'.2 x ^ 4 : ℝ) : ℂ) * (((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
          (stateData E γ p').mass x : ℝ) : ℂ) *
          (((sqSum (probeZ (stateData E γ p') ξ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    funext p'
    simp only [probeF]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hPF : ((probeF (stateData E γ p) (v p.2) (probeZ (stateData E γ p) ξ) : ℝ) : ℂ) =
      ∑ x, ((v p.2 x ^ 4 : ℝ) : ℂ) * ((‖probeZ (stateData E γ p) ξ x‖ ^ 4 /
        (stateData E γ p).mass x : ℝ) : ℂ) := by
    simp only [probeF]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hfun, coords_bridge γ v v4' hv _ hG]
  simp only [fun x => (gen_prod_rule hγ (hQ x) hιc).2, hI.1, hI.2, hsq.1, hsq.2,
    coords_Fnoise hγ hp ξ (v p.2), hPF]
  have hR0 : ((sqSum (probeZ (stateData E γ p) ξ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hR.ne'
  have key := coords_Yalg (fun x => (v4' x : ℂ)) (fun x => ((v p.2 x ^ 4 : ℝ) : ℂ))
    (fun x => ((‖probeZ (stateData E γ p) ξ x‖ ^ 4 / (stateData E γ p).mass x : ℝ) : ℂ))
    (fun x => gen γ (fun p' => ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
      (stateData E γ p').mass x : ℝ) : ℂ)) p)
    (fun j => noiseCoef γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p j)
    (fun x j => noiseCoef γ (fun p' => ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 /
      (stateData E γ p').mass x : ℝ) : ℂ)) p j)
    ((sqSum (probeZ (stateData E γ p) ξ) : ℝ) : ℂ)
    (gen γ (fun p' => ((sqSum (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p) hR0
  beta_reduce at key
  push_cast at key ⊢
  linear_combination key

/-! ### Hölder estimates for the drift and the bracket of `F_v` -/

/-- Weighted Cauchy–Schwarz: `∑ f g/c ≤ (∑ f²/c)^{1/2}(∑ g²/c)^{1/2}` for `c > 0`. -/
private theorem coords_wcs (c f g : Site l → ℝ) (hc : ∀ x, 0 < c x) (A B X : ℝ)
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
private theorem coords_w4 (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (g : Site l → ℂ) :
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
private theorem coords_34 {F : ℝ} (hF : 0 ≤ F) : F ^ (3 / 4 : ℝ) = √F * √(√F) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hF, ← Real.rpow_add' hF (by norm_num)]
  norm_num

/-- `‖r w‖⁴ = r⁴‖w‖⁴` for real `r`. -/
private theorem coords_n4 (r : ℝ) (w : ℂ) : ‖(r : ℂ) * w‖ ^ 4 = r ^ 4 * ‖w‖ ^ 4 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← abs_pow,
    abs_of_nonneg (by positivity)]

/-- `‖r‖⁴ = r⁴` for real `r`. -/
private theorem coords_n4r (r : ℝ) : ‖(r : ℂ)‖ ^ 4 = r ^ 4 := by
  rw [Complex.norm_real, Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

/-- Minkowski in `ℓ²_j`: `∑_j|b_j − e_j|² ≤ T + 2√T s + s²`, `T = ∑_j|b_j|²`, `s² = ∑_j|e_j|²`. -/
private theorem coords_mink (b0 e : Site l → ℂ) (s : ℝ) (hs : √(∑ i, ‖e i‖ ^ 2) = s) :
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
private theorem coords_ptw (z b : ℂ) (b0 e : Site l → ℂ) (V c s : ℝ) (hV : 0 ≤ V) (hc : 0 < c)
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
  have h3 := coords_mink b0 e s hs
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
private theorem coords_h34 (d : RespData l) (hc : ∀ x, 0 < d.mass x) (v : Site l → ℝ)
    (z b : Site l → ℂ) :
    ∑ x, v x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖b x‖) / d.mass x ≤
      probeF d v z ^ (3 / 4 : ℝ) * wNorm 4 d.mass (fun x => (v x : ℂ) * b x) := by
  have hF0 : 0 ≤ probeF d v z :=
    Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hc x).le
  rw [coords_34 hF0, coords_w4 d.mass hc]
  simp only [coords_n4]
  have hA : ∑ x, (v x ^ 2 * ‖z x‖ ^ 2) ^ 2 / d.mass x = probeF d v z := by
    simp only [probeF]
    exact Finset.sum_congr rfl fun x _ => by ring
  have w2 := coords_wcs d.mass (fun x => v x ^ 2 * ‖z x‖ ^ 2) (fun x => v x ^ 2 * ‖b x‖ ^ 2) hc
    (probeF d v z) (∑ x, v x ^ 4 * ‖b x‖ ^ 4 / d.mass x)
    (∑ x, v x ^ 4 * ‖z x‖ ^ 2 * ‖b x‖ ^ 2 / d.mass x) hA
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
  have w1 := coords_wcs d.mass (fun x => v x ^ 2 * ‖z x‖ ^ 2)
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
theorem coords_FvDrift {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) (v : ℝ → Site l → ℝ) (v4' : Site l → ℝ)
    (hv : ∀ x, HasDerivAt (fun s => v s x ^ 4) (v4' x) p.2)
    (d : RespData l) (hd : d = stateData E γ p) (z : Site l → ℂ) (hz : z = probeZ d ξ) :
    (gen γ (fun p' => ((probeF (stateData E γ p') (v p'.2)
        (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p).re ≤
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
  obtain ⟨hm, -, -, -, -, -, hc, hdet⟩ := coords_data hγ hp
  have hQ := fun x => coords_qsmooth hγ hp ξ x
  have hfun : (fun p' => ((probeF (stateData E γ p') (v p'.2) (probeZ (stateData E γ p') ξ) :
      ℝ) : ℂ)) = fun p' => ∑ x, ((v p'.2 x ^ 4 : ℝ) : ℂ) *
        ((‖probeZ (stateData E γ p') ξ x‖ ^ 4 / (stateData E γ p').mass x : ℝ) : ℂ) := by
    funext p'
    simp only [probeF]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hfun, coords_bridge γ v v4' hv _ hQ]
  simp only [fun x => (coords_q hγ hp ξ _ rfl _ rfl x x).2]
  rw [Complex.re_sum]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  set d := stateData E γ p with hd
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
  have hbare := coords_bare d hm hc z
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
  simp only [probeF, coords_w4 d.mass hc, coords_n4, coords_n4r]
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => hσ x ▸ Real.sqrt_nonneg _
  have hT : ∀ x, 0 ≤ ∑ i, ‖b0 i x‖ ^ 2 := fun x => Finset.sum_nonneg fun i _ => by positivity
  set F := ∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 4 / d.mass x with hF
  set Pm := ∑ x, d.mass x * v p.2 x ^ 4 * (‖z x‖ ^ 2 / d.mass x) * K x with hPm
  set Bs := ∑ x, v p.2 x ^ 4 * ‖b x‖ ^ 4 / d.mass x with hBs
  set Ss := ∑ x, (v p.2 x * σ x) ^ 4 / d.mass x with hSs
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun x _ => div_nonneg (by positivity) (hc x).le
  rw [coords_34 hF0]
  have hpt := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    coords_ptw (z x) (b x) (fun i => b0 i x) (fun i => e i x) (v p.2 x ^ 4) (d.mass x) (σ x)
      (by positivity) (hc x) (hσ x)
  beta_reduce at hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
  have hS2 : ∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * (∑ i, ‖b0 i x‖ ^ 2) / d.mass x = Pm :=
    Finset.sum_congr rfl fun x _ => by
      have := (hc x).ne'
      rw [hbare x]
      field_simp
  -- drift insertion
  have w2 := coords_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ ^ 2) (fun x => v p.2 x ^ 2 * ‖b x‖ ^ 2)
    hc F Bs (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * ‖b x‖ ^ 2 / d.mass x)
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
    (Finset.sum_congr rfl fun x _ => by ring)
  have w1 := coords_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ ^ 2)
    (fun x => v p.2 x ^ 2 * (‖z x‖ * ‖b x‖)) hc F
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * ‖b x‖ ^ 2 / d.mass x)
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * (‖z x‖ * ‖b x‖) / d.mass x)
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
    (Finset.sum_congr rfl fun x _ => by ring)
  have hS1 := w1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt w2).trans_eq
    (Real.sqrt_mul (Real.sqrt_nonneg _) _)) (Real.sqrt_nonneg F))
  -- squared correction
  have w4 := coords_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ ^ 2)
    (fun x => v p.2 x ^ 2 * σ x ^ 2) hc F Ss
    (∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * σ x ^ 2 / d.mass x)
    (Finset.sum_congr rfl fun x _ => by ring) (Finset.sum_congr rfl fun x _ => by ring)
    (Finset.sum_congr rfl fun x _ => by ring)
  have hS4 : ∑ x, v p.2 x ^ 4 * ‖z x‖ ^ 2 * σ x ^ 2 / d.mass x ≤ √(√F) ^ 2 * √(√Ss) ^ 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact w4
  -- cross term
  have w3 := coords_wcs d.mass (fun x => v p.2 x ^ 2 * ‖z x‖ * √(∑ i, ‖b0 i x‖ ^ 2))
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
theorem coords_FvBracket {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain E γ) (ξ : Site l → ℂ) (v : Site l → ℝ)
    (d : RespData l) (hd : d = stateData E γ p) (z : Site l → ℂ) (hz : z = probeZ d ξ)
    (θ : Site l → ℝ) :
    ‖∑ j, (θ j : ℂ) * noiseCoef γ (fun p' => ((probeF (stateData E γ p') v
        (probeZ (stateData E γ p') ξ) : ℝ) : ℂ)) p j‖ ≤
      4 * probeF d v z ^ (3 / 4 : ℝ) * wNorm 4 d.mass (fun x => (v x : ℂ) *
        (d.C *ᵥ fun y => -(∑ j, (θ j : ℂ) * d.ξ j y) * z y) x) := by
  subst hd hz
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := coords_data hγ hp
  simp only [coords_Fnoise hγ hp ξ v, fun j x => (coords_q hγ hp ξ _ rfl _ rfl j x).1]
  set d := stateData E γ p with hd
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
        mul_le_mul_of_nonneg_left (coords_h34 d hc v z g) (by norm_num)
    _ = _ := by ring

end Anderson2D.Probe
