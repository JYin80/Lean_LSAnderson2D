module

public import Anderson2D.Native.RegResponse
public import Anderson2D.Native.Drift
public import Anderson2D.Native.Initial
public import Anderson2D.Native.TwoCopy
public import Anderson2D.Native.Budget
public import Anderson2D.Native.Contact
public import Anderson2D.Native.Interval1
public import Anderson2D.Native.Interval2Reg
public import Anderson2D.Native.History
public import Anderson2D.Native.Shift
public import Anderson2D.Native.Rows
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.GridStep
public import Anderson2D.Grid.Trunc
public import Anderson2D.Host.Spatial

/-!
# The variation bound of the regularized state

(40.14) [ct:variation] in §40.6: the Itô expansion of the drift of the energy `𝓔_f` of a
function that is `1`-Lipschitz for the torus distance at the regularized state, the negative
square, and the estimate of the first variation `D_v𝓔`. Where the regularized tests hold, the
drift is at most `C_* V (1 + J)` plus the second variations along `z_k = −ξ_k` and `−Z_k`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]


/-! ### Noise coefficients and generators of products -/

/-- `F` is `C²` at `p`, with noise coefficients `n` and generator `g`. -/
def variation_jet (γ : ℝ) (F : (Site L → ℝ) × ℝ → ℂ) (p : (Site L → ℝ) × ℝ) (n : Site L → ℂ)
    (g : ℂ) : Prop :=
  ContDiffAt ℝ 2 F p ∧ (∀ j, noiseCoef γ F p j = n j) ∧ gen γ F p = g

/-- The `Z`-slice of a `C²` function is `C²`. -/
private lemma vjet_sliceZ {F : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The `s`-slice of a `C²` function is differentiable. -/
private lemma vjet_sliceS {F : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- Jets transfer along equal functions and equal data. -/
private lemma vjet_congr {γ : ℝ} {F F' : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    {n n' : Site L → ℂ} {g g' : ℂ} (h : variation_jet γ F p n g) (hF : F = F') (hn : n = n')
    (hg : g = g') : variation_jet γ F' p n' g' := by
  subst hF hn hg
  exact h

/-- Product rule. -/
private lemma vjet_mul {γ : ℝ} (hγ : 0 < γ) {F G : (Site L → ℝ) × ℝ → ℂ}
    {p : (Site L → ℝ) × ℝ} {nF nG : Site L → ℂ} {gF gG : ℂ} (hF : variation_jet γ F p nF gF)
    (hG : variation_jet γ G p nG gG) :
    variation_jet γ (fun p' => F p' * G p') p (fun j => nF j * G p + F p * nG j)
      (gF * G p + F p * gG + ∑ j, nF j * nG j) := by
  obtain ⟨h1, h2⟩ := gen_prod_rule hγ hF.1 hG.1
  refine ⟨hF.1.mul hG.1, fun j => ?_, ?_⟩
  · rw [h1 j, hF.2.1 j, hG.2.1 j]
  · rw [h2, hF.2.2, hG.2.2]
    simp only [hF.2.1, hG.2.1]

/-- Constants. -/
private lemma vjet_const (γ : ℝ) (p : (Site L → ℝ) × ℝ) (c : ℂ) :
    variation_jet γ (fun _ => c) p 0 0 := by
  refine ⟨contDiffAt_const, fun j => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne]

/-- Sums of two. -/
private lemma vjet_add {γ : ℝ} {F G : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    {nF nG : Site L → ℂ} {gF gG : ℂ} (hF : variation_jet γ F p nF gF) (hG : variation_jet γ G p nG gG) :
    variation_jet γ (fun p' => F p' + G p') p (fun j => nF j + nG j) (gF + gG) := by
  have hFZ := vjet_sliceZ hF.1
  have hGZ := vjet_sliceZ hG.1
  refine ⟨hF.1.add hG.1, fun j => ?_, ?_⟩
  · show _ = nF j + nG j
    rw [← hF.2.1 j, ← hG.2.1 j]
    simp only [noiseCoef]
    rw [fderiv_fun_add (hFZ.differentiableAt (by norm_num)) (hGZ.differentiableAt (by norm_num))]
    simp only [ContinuousLinearMap.add_apply]
    ring
  · rw [← hF.2.2, ← hG.2.2]
    simp only [gen]
    rw [deriv_fun_add (vjet_sliceS hF.1) (vjet_sliceS hG.1),
      show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
        from rfl, iteratedFDeriv_add_apply hFZ hGZ]
    simp only [ContinuousMultilinearMap.add_apply, Finset.sum_add_distrib]
    ring

/-- Finite sums. -/
private lemma vjet_sum {γ : ℝ} {ι : Type*} (s : Finset ι) {F : ι → (Site L → ℝ) × ℝ → ℂ}
    {p : (Site L → ℝ) × ℝ} {n : ι → Site L → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, variation_jet γ (F i) p (n i) (g i)) :
    variation_jet γ (fun p' => ∑ i ∈ s, F i p') p (fun j => ∑ i ∈ s, n i j) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine vjet_congr (vjet_const γ p 0) ?_ ?_ ?_ <;> first | rfl | simp
  | insert i s hi ih =>
    have h1 := vjet_add (h i (Finset.mem_insert_self i s))
      (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))
    refine vjet_congr h1 ?_ ?_ ?_
    · funext p'
      rw [Finset.sum_insert hi]
    · funext j
      rw [Finset.sum_insert hi]
    · rw [Finset.sum_insert hi]

/-- Complex conjugation. -/
private lemma vjet_conj {γ : ℝ} {F : (Site L → ℝ) × ℝ → ℂ} {p : (Site L → ℝ) × ℝ}
    {n : Site L → ℂ} {g : ℂ} (hF : variation_jet γ F p n g) :
    variation_jet γ (fun p' => starRingEnd ℂ (F p')) p (fun j => starRingEnd ℂ (n j))
      (starRingEnd ℂ g) := by
  set cl : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hcl
  have hcl' : ∀ z, cl z = starRingEnd ℂ z := fun z => rfl
  have hFZ := vjet_sliceZ hF.1
  have hFs := vjet_sliceS hF.1
  have hfun : (fun p' => starRingEnd ℂ (F p')) = cl ∘ F := by
    funext p'
    rfl
  refine ⟨?_, fun j => ?_, ?_⟩
  · rw [hfun]
    exact cl.contDiff.contDiffAt.comp p hF.1
  · show _ = starRingEnd ℂ (n j)
    rw [← hF.2.1 j]
    simp only [noiseCoef]
    have hd := (cl.hasFDerivAt (x := F (p.1, p.2))).comp p.1
      (hFZ.differentiableAt (by norm_num)).hasFDerivAt
    rw [show (fun Z => starRingEnd ℂ (F (Z, p.2))) = cl ∘ fun Z => F (Z, p.2) from rfl, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv, hcl', map_mul,
      Complex.conj_ofReal]
  · rw [← hF.2.2]
    simp only [gen]
    have hd := (cl.hasFDerivAt (x := F (p.1, p.2))).comp_hasDerivAt p.2 hFs.hasDerivAt
    have hi := cl.iteratedFDeriv_comp_left hFZ (i := 2) le_rfl
    rw [show (fun s => starRingEnd ℂ (F (p.1, s))) = cl ∘ fun s => F (p.1, s) from rfl, hd.deriv,
      show (fun Z => starRingEnd ℂ (F (Z, p.2))) = cl ∘ fun Z => F (Z, p.2) from rfl, hi]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.fderiv, hcl', map_add, map_mul, map_sum, Complex.conj_ofReal]

/-- A function of `s` alone has no noise and generator `∂_s`. -/
private lemma vjet_s (γ : ℝ) (p : (Site L → ℝ) × ℝ) {c : ℝ → ℂ} (hc : ContDiff ℝ 2 c) :
    variation_jet γ (fun p' => c p'.2) p 0 (deriv c p.2) := by
  refine ⟨(hc.comp contDiff_snd).contDiffAt, fun j => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne]


/-! ### The variation functionals of §40.6 -/

/-- A vector on the sites placed on the active copy `𝒜` (zero on `ℬ`). -/
def variation_act (z : Site L → ℂ) : Site L ⊕ Site L → ℂ := Sum.elim z 0

/-- The relative increment `Im z` of `R²` on `𝒜` (zero on `ℬ`). -/
def variation_imAct (z : Site L → ℂ) : Site L ⊕ Site L → ℝ := Sum.elim (fun x => (z x).im) 0

/-- The first variation `½∑_{ab}(f_a − f_b)²((θ_a + θ_b)|𝒯_ab|² + 2 Re(conj 𝒯_ab X_ab))` of `𝓔_f`
along the matrix increment `X` of `𝒯` with relative weight increments `θ`, as in
(40.14) [ct:variation]. -/
def variation_var1 (T X : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (θ : Site L ⊕ Site L → ℝ) (f : Site L → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 *
    ((θ i + θ j) * ‖T i j‖ ^ 2 + 2 * (starRingEnd ℂ (T i j) * X i j).re)

/-- The quadratic part `½∑_{ab}(f_a − f_b)²(|M_ab|² + θ_aθ_b|𝒯_ab|² + 2(θ_a + θ_b) Re(conj 𝒯_ab M_ab))`
of `𝓔_f` for one noise increment `M` of `𝒯` with relative weight increments `θ`. -/
def variation_var2 (T M : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (θ : Site L ⊕ Site L → ℝ) (f : Site L → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 *
    (‖M i j‖ ^ 2 + θ i * θ j * ‖T i j‖ ^ 2 + 2 * (θ i + θ j) * (starRingEnd ℂ (T i j) * M i j).re)

/-- Half the second variation `½D_z²𝓔_f` of (40.14) [ct:variation] in the direction `z` on `𝒜`:
`G⁻¹ ↦ G⁻¹ − R[z]R`, `R ↦ R√(1 + Im z)`, `B` fixed. -/
def variation_halfD2 (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (z : Site L → ℂ)
    (f : Site L → ℝ) : ℝ :=
  variation_var2 T (T * diagonal (variation_act z) * T) (variation_imAct z) f +
    variation_var1 T (T * diagonal (variation_act z) * T * diagonal (variation_act z) * T) 0 f

/-! ### The generator of `𝓔_f` as a polynomial in the entries of `𝔪G` -/

/-- The entry `𝔪G_xy` of the regularized state at `p = (Z, s)`. -/
def variation_Gf (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (x y : Site L) :
    (Site L → ℝ) × ℝ → ℂ :=
  fun p => ((ctSt Y E δ γ v₀ a p.2 p.1).m : ℂ) * (ctSt Y E δ γ v₀ a p.2 p.1).G x y

/-- The squared weights of `𝒯` at `p = (Z, s)`: `h·Im 𝔪G_xx = βy_x` on `𝒜`, `Y(a_x + δ)` on `ℬ`. -/
def variation_Wf (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) :
    Site L ⊕ Site L → (Site L → ℝ) × ℝ → ℂ :=
  Sum.elim (fun x p => ((γ * remVar γ p.2 * (variation_Gf Y E δ γ v₀ a x x p).im : ℝ) : ℂ))
    (fun x _ => ((Y * (a x + δ) : ℝ) : ℂ))

/-- The noise coefficients and generator of `𝔪G_xy`, from (40.9) [ct:response]. -/
private lemma vjet_G (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ) (hγ : 0 < γ)
    (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) (x y : Site L) :
    variation_jet γ (variation_Gf Y E δ γ v₀ a x y) p (fun k => noiseG (ctSt Y E δ γ v₀ a p.2 p.1) k x y)
      (driftG (ctSt Y E δ γ v₀ a p.2 p.1) x y) := by
  obtain ⟨h1, h2⟩ := ct_response Y E δ γ v₀ a hY hδ hγ ha p.1 p.2 x y
  refine ⟨?_, fun k => h1 k, h2⟩
  have hs := regResponse_G_smooth Y E δ γ v₀ a hY hδ hγ ha p x y
  change ContDiffAt ℝ 2 (fun p' => ((1 / γ : ℝ) : ℂ) * (regResponse_st Y E δ γ v₀ a p').G x y) p
  exact contDiffAt_const.mul hs

/-- The `s`-derivative of `h(s) = γ remVar γ s` is `−h(s)`. -/
private lemma var_deriv_h (γ s : ℝ) :
    deriv (fun t => ((γ * remVar γ t : ℝ) : ℂ)) s = -((γ * remVar γ s : ℝ) : ℂ) := by
  have h : HasDerivAt (fun t => γ * (γ * Real.exp (-t))) (γ * (γ * (Real.exp (-s) * -1))) s :=
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul γ |>.const_mul γ
  have h2 := h.ofReal_comp
  simp only [remVar]
  rw [h2.deriv]
  push_cast
  ring

/-- `Im z` as a combination of `z` and `conj z`. -/
private lemma var_im_eq (z : ℂ) :
    ((z.im : ℝ) : ℂ) = -Complex.I / 2 * z + Complex.I / 2 * starRingEnd ℂ z := by
  apply Complex.ext <;> simp <;> ring

/-- The noise coefficients and generator of the weight `βy_x` of an active site. -/
private lemma vjet_W_inl (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) (x : Site L) :
    variation_jet γ (variation_Wf Y E δ γ v₀ a (Sum.inl x)) p
      (fun k => ((γ * remVar γ p.2 * (noiseG (ctSt Y E δ γ v₀ a p.2 p.1) k x x).im : ℝ) : ℂ))
      ((-(γ * remVar γ p.2) * (variation_Gf Y E δ γ v₀ a x x p).im +
        γ * remVar γ p.2 * (driftG (ctSt Y E δ γ v₀ a p.2 p.1) x x).im : ℝ) : ℂ) := by
  have hG := vjet_G Y E δ γ v₀ a hY hδ hγ ha p x x
  have hc : ContDiff ℝ 2 (fun t => ((γ * remVar γ t : ℝ) : ℂ)) := by
    have : ContDiff ℝ 2 (fun t => γ * remVar γ t) := by
      simp only [remVar]
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp this
  have h1 := vjet_mul hγ (vjet_s γ p hc)
    (vjet_add (vjet_mul hγ (vjet_const γ p (-Complex.I / 2)) hG)
      (vjet_mul hγ (vjet_const γ p (Complex.I / 2)) (vjet_conj hG)))
  refine vjet_congr h1 ?_ ?_ ?_
  · funext p'
    simp only [variation_Wf, Sum.elim_inl]
    push_cast
    rw [var_im_eq]
  · funext k
    simp only [Pi.zero_apply, zero_mul, zero_add]
    push_cast
    rw [var_im_eq]
  · rw [var_deriv_h]
    simp only [Pi.zero_apply, zero_mul, zero_add, Finset.sum_const_zero, add_zero]
    push_cast
    rw [var_im_eq, var_im_eq]

/-- The weight of a permanent site is constant. -/
private lemma vjet_W_inr (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (p : (Site L → ℝ) × ℝ)
    (x : Site L) : variation_jet γ (variation_Wf Y E δ γ v₀ a (Sum.inr x)) p 0 0 :=
  vjet_const γ p _


/-! ### `𝒯` in the coordinates of `𝔪G` -/

section State

variable (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L)

/-- The squared weights of `𝒯`: `βy_x` on `𝒜`, `Y(a_x + δ)` on `ℬ`. -/
def variation_Wr : Site L ⊕ Site L → ℝ :=
  Sum.elim (fun x => d.β * d.y x) (fun x => Y * (a x + δ))

/-- The factor `ω_ab = w_aw_b/𝔪` with `𝒯_ab = ω_ab (𝔪G)_ab`. -/
def variation_om (i j : Site L ⊕ Site L) : ℝ := twoW Y δ a d i * twoW Y δ a d j / d.m

variable {Y δ a d}

/-- `w_a² = W_a`. -/
private lemma var_w_sq (hβ : 0 ≤ d.β) (hy : ∀ x, 0 < d.y x) (hB : ∀ x, 0 ≤ Y * (a x + δ))
    (i : Site L ⊕ Site L) : twoW Y δ a d i ^ 2 = variation_Wr Y δ a d i := by
  rcases i with x | x
  · exact Real.sq_sqrt (mul_nonneg hβ (hy x).le)
  · exact Real.sq_sqrt (hB x)

/-- `𝒯_ab = ω_ab (𝔪G)_ab`. -/
private lemma var_T_eq (hm : 0 < d.m) (i j : Site L ⊕ Site L) :
    ctTwo Y δ a d i j = (variation_om Y δ a d i j : ℂ) * gPr d (twoSite i) (twoSite j) := by
  simp only [ctTwo, of_apply, variation_om, gPr, Matrix.smul_apply, smul_eq_mul]
  have : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  push_cast
  field_simp

/-- Entries of `A[w]B`. -/
private lemma var_mdm {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) (w : ι → ℂ)
    (i j : ι) : (A * diagonal w * B) i j = ∑ c, A i c * w c * B c j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]

/-- Entries of `AXB`. -/
private lemma var_mxm {ι : Type*} [Fintype ι] (A X B : Matrix ι ι ℂ) (i j : ι) :
    (A * X * B) i j = ∑ c, ∑ e, A i c * X c e * B e j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The product `𝒯 D 𝒯` with `D` diagonal on `𝒜`. -/
private lemma var_TzT (z : Site L → ℂ) (i j : Site L ⊕ Site L) :
    (ctTwo Y δ a d * diagonal (variation_act z) * ctTwo Y δ a d) i j =
      ∑ x, ctTwo Y δ a d i (Sum.inl x) * z x * ctTwo Y δ a d (Sum.inl x) j := by
  rw [var_mdm, Fintype.sum_sum_type]
  simp [variation_act]

/-- The product `𝒯 X̃ 𝒯` with `X̃` supported on `𝒜 × 𝒜`. -/
private lemma var_TXT (X : Matrix (Site L) (Site L) ℂ) (i j : Site L ⊕ Site L) :
    (ctTwo Y δ a d * (fromBlocks X 0 0 0 : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) *
        ctTwo Y δ a d) i j =
      ∑ x, ∑ y, ctTwo Y δ a d i (Sum.inl x) * X x y * ctTwo Y δ a d (Sum.inl y) j := by
  rw [var_mxm, Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type]

/-- The noise of `𝔪G` in `𝒯` coordinates: `ω_ab n_k(𝔪G)_ab = (𝒯[−ξ_k]𝒯)_ab`. -/
private lemma var_noise_T (hm : 0 < d.m) (hβ : 0 ≤ d.β) (hy : ∀ x, 0 < d.y x) (k : Site L)
    (i j : Site L ⊕ Site L) :
    (variation_om Y δ a d i j : ℂ) * noiseG d k (twoSite i) (twoSite j) =
      (ctTwo Y δ a d * diagonal (variation_act (-d.ξ k)) * ctTwo Y δ a d) i j := by
  rw [var_TzT]
  simp only [noiseG, Matrix.neg_apply, var_mdm, gPr, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) =
      ((d.β * d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ (hy x).le)]
  have hmc : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hh : (d.h : ℂ) * d.m = d.β := by
    simp only [RespData.h]
    push_cast
    field_simp
  simp only [ctTwo, of_apply, variation_om, Pi.neg_apply]
  have e1 : twoW Y δ a d (Sum.inl x) = Real.sqrt (d.β * d.y x) := rfl
  have e2 : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
  have hinv : (d.m : ℂ) * (d.m : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hmc
  rw [e1, e2]
  push_cast at hsq ⊢
  linear_combination (-((twoW Y δ a d i : ℂ) * (twoW Y δ a d j : ℂ)) * (d.m : ℂ) *
      d.G (twoSite i) x * (d.h : ℂ) * (d.y x : ℂ) * d.ξ k x * d.G x (twoSite j)) * hinv +
    ((twoW Y δ a d i : ℂ) * (twoW Y δ a d j : ℂ) * d.G (twoSite i) x * d.G x (twoSite j) *
      d.ξ k x) * hsq +
    (-((twoW Y δ a d i : ℂ) * (twoW Y δ a d j : ℂ)) * d.G (twoSite i) x * d.G x (twoSite j) *
      d.ξ k x * (d.y x : ℂ)) * hh

/-- The drift of `𝔪G` in `𝒯` coordinates: `ω_ab 𝓛(𝔪G)_ab = (𝒯𝒱̃𝒯)_ab`. -/
private lemma var_drift_T (hm : 0 < d.m) (hβ : 0 ≤ d.β) (hy : ∀ x, 0 < d.y x)
    (i j : Site L ⊕ Site L) :
    (variation_om Y δ a d i j : ℂ) * driftG d (twoSite i) (twoSite j) =
      (ctTwo Y δ a d * (fromBlocks d.Vc 0 0 0 : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) *
        ctTwo Y δ a d) i j := by
  rw [var_TXT]
  have hD : driftG d = gPr d * rootR d * d.Vc * rootR d * gPr d := rfl
  have hD' : driftG d = (gPr d * rootR d) * d.Vc * (rootR d * gPr d) := by
    rw [hD]
    simp only [Matrix.mul_assoc]
  rw [hD', var_mxm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hR : ∀ z, ((Real.sqrt (d.h * d.y z) : ℝ) : ℂ) * ((Real.sqrt d.m : ℝ) : ℂ) =
      ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) := by
    intro z
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by
      have := hy z; have := hm; simp only [RespData.h]; positivity)]
    congr 2
    simp only [RespData.h]
    field_simp
  have hmc : (Real.sqrt d.m : ℂ) * (Real.sqrt d.m : ℂ) = d.m := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
  have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have e1 : (gPr d * rootR d) (twoSite i) x =
      (d.m : ℂ) * d.G (twoSite i) x * ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) := by
    simp [gPr, rootR, mul_diagonal]
  have e2 : (rootR d * gPr d) y (twoSite j) =
      ((Real.sqrt (d.h * d.y y) : ℝ) : ℂ) * ((d.m : ℂ) * d.G y (twoSite j)) := by
    simp [gPr, rootR, diagonal_mul]
  rw [e1, e2]
  simp only [ctTwo, of_apply, variation_om]
  have f1 : twoW Y δ a d (Sum.inl x) = Real.sqrt (d.β * d.y x) := rfl
  have f2 : twoW Y δ a d (Sum.inl y) = Real.sqrt (d.β * d.y y) := rfl
  have g1 : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
  have g2 : twoSite (Sum.inl y : Site L ⊕ Site L) = y := rfl
  have hinv : (d.m : ℂ) * (d.m : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hm0
  rw [f1, f2, g1, g2, ← hR x, ← hR y]
  push_cast
  linear_combination ((twoW Y δ a d i : ℂ) * (twoW Y δ a d j : ℂ) * d.G (twoSite i) x *
      ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * d.Vc x y * ((Real.sqrt (d.h * d.y y) : ℝ) : ℂ) *
      d.G y (twoSite j) * (d.m : ℂ)) * hinv +
    (-((twoW Y δ a d i : ℂ) * (twoW Y δ a d j : ℂ) * d.G (twoSite i) x *
      ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * d.Vc x y * ((Real.sqrt (d.h * d.y y) : ℝ) : ℂ) *
      d.G y (twoSite j))) * hmc

end State


/-! ### The generator of one entry `|𝒯_ab|²` -/

/-- The algebra of the generator of `W_aW_b κ |C|²` with `nW_a = θ_aW_a`, `𝓛W_a = g_aW_a`, in terms
of `𝒯 = ωC`, `M_k = ω n_kC`, `X = ω 𝓛C` when `ω² = κW_aW_b`. -/
private lemma var_pair_alg (κ A B ω gA gB : ℝ) (θA θB : Site L → ℝ) (C gC : ℂ)
    (nC : Site L → ℂ) (hω : ω ^ 2 = κ * A * B) :
    (((gA * A : ℝ) : ℂ) * (B : ℂ) + (A : ℂ) * ((gB * B : ℝ) : ℂ) +
        ∑ k, ((θA k * A : ℝ) : ℂ) * ((θB k * B : ℝ) : ℂ)) * ((κ : ℂ) * (C * starRingEnd ℂ C)) +
        ((A : ℂ) * (B : ℂ)) * (0 * (C * starRingEnd ℂ C) +
          (κ : ℂ) * (gC * starRingEnd ℂ C + C * starRingEnd ℂ gC +
            ∑ k, nC k * starRingEnd ℂ (nC k)) +
          ∑ k, 0 * (nC k * starRingEnd ℂ C + C * starRingEnd ℂ (nC k))) +
        ∑ k, (((θA k * A : ℝ) : ℂ) * (B : ℂ) + (A : ℂ) * ((θB k * B : ℝ) : ℂ)) *
          (0 * (C * starRingEnd ℂ C) + (κ : ℂ) * (nC k * starRingEnd ℂ C +
            C * starRingEnd ℂ (nC k))) =
      (((gA + gB) * ‖(ω : ℂ) * C‖ ^ 2 + 2 * (starRingEnd ℂ ((ω : ℂ) * C) * ((ω : ℂ) * gC)).re +
        ∑ k, (‖(ω : ℂ) * nC k‖ ^ 2 + θA k * θB k * ‖(ω : ℂ) * C‖ ^ 2 +
          2 * (θA k + θB k) * (starRingEnd ℂ ((ω : ℂ) * C) * ((ω : ℂ) * nC k)).re) : ℝ) : ℂ) := by
  have hω' : (ω : ℂ) ^ 2 = (κ : ℂ) * A * B := by exact_mod_cast hω
  have hn : ∀ z : ℂ, ((‖(ω : ℂ) * z‖ ^ 2 : ℝ) : ℂ) = (κ : ℂ) * A * B * (z * starRingEnd ℂ z) := by
    intro z
    rw [show ((‖(ω : ℂ) * z‖ ^ 2 : ℝ) : ℂ) = ((ω : ℂ) * z) * starRingEnd ℂ ((ω : ℂ) * z) by
      rw [Complex.mul_conj']; push_cast; ring]
    rw [map_mul, Complex.conj_ofReal]
    linear_combination (z * starRingEnd ℂ z) * hω'
  have hr : ∀ z w : ℂ, (((starRingEnd ℂ ((ω : ℂ) * z) * ((ω : ℂ) * w)).re : ℝ) : ℂ) =
      (κ : ℂ) * A * B * (starRingEnd ℂ z * w + z * starRingEnd ℂ w) / 2 := by
    intro z w
    rw [Complex.re_eq_add_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    linear_combination (starRingEnd ℂ z * w + z * starRingEnd ℂ w) / 2 * hω'
  have hs1 : ∑ k, (((θA k * A : ℝ) : ℂ) * (B : ℂ) + (A : ℂ) * ((θB k * B : ℝ) : ℂ)) *
      (0 * (C * starRingEnd ℂ C) + (κ : ℂ) * (nC k * starRingEnd ℂ C +
        C * starRingEnd ℂ (nC k))) =
      ∑ k, (κ : ℂ) * A * B * (((θA k : ℂ) + (θB k : ℂ)) *
        (starRingEnd ℂ C * nC k + C * starRingEnd ℂ (nC k))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hs2 : ∑ k, (0 : ℂ) * (nC k * starRingEnd ℂ C + C * starRingEnd ℂ (nC k)) = 0 := by
    simp
  have hs3 : ∑ k, ((θA k * A : ℝ) : ℂ) * ((θB k * B : ℝ) : ℂ) =
      ∑ k, (A : ℂ) * B * ((θA k : ℂ) * (θB k : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hs4 : ∑ k, ((‖(ω : ℂ) * nC k‖ ^ 2 + θA k * θB k * ‖(ω : ℂ) * C‖ ^ 2 +
      2 * (θA k + θB k) * (starRingEnd ℂ ((ω : ℂ) * C) * ((ω : ℂ) * nC k)).re : ℝ) : ℂ) =
      ∑ k, ((κ : ℂ) * A * B * (nC k * starRingEnd ℂ (nC k)) +
        (κ : ℂ) * A * B * (C * starRingEnd ℂ C) * ((θA k : ℂ) * (θB k : ℂ)) +
        (κ : ℂ) * A * B * (((θA k : ℂ) + (θB k : ℂ)) *
          (starRingEnd ℂ C * nC k + C * starRingEnd ℂ (nC k)))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 := hn (nC k)
    have e2 := hn C
    have e3 := hr C (nC k)
    push_cast at e1 e2 e3 ⊢
    rw [e1, e2, e3]
    ring
  rw [hs1, hs2, hs3]
  have hR : (((gA + gB) * ‖(ω : ℂ) * C‖ ^ 2 +
      2 * (starRingEnd ℂ ((ω : ℂ) * C) * ((ω : ℂ) * gC)).re +
      ∑ k, (‖(ω : ℂ) * nC k‖ ^ 2 + θA k * θB k * ‖(ω : ℂ) * C‖ ^ 2 +
        2 * (θA k + θB k) * (starRingEnd ℂ ((ω : ℂ) * C) * ((ω : ℂ) * nC k)).re) : ℝ) : ℂ) =
      ((gA + gB : ℝ) : ℂ) * ((‖(ω : ℂ) * C‖ ^ 2 : ℝ) : ℂ) +
        2 * (((starRingEnd ℂ ((ω : ℂ) * C) * ((ω : ℂ) * gC)).re : ℝ) : ℂ) +
        ∑ k, ((‖(ω : ℂ) * nC k‖ ^ 2 + θA k * θB k * ‖(ω : ℂ) * C‖ ^ 2 +
          2 * (θA k + θB k) * (starRingEnd ℂ ((ω : ℂ) * C) * ((ω : ℂ) * nC k)).re : ℝ) : ℂ) := by
    push_cast; ring
  rw [hR]
  rw [hs4, hn C, hr C gC, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring


/-- The relative weight increment `θ_a = Im M_aa/Im 𝒯_aa` of a noise increment `M` on `𝒜`. -/
def variation_th (T M : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) :
    Site L ⊕ Site L → ℝ :=
  Sum.elim (fun x => (M (Sum.inl x) (Sum.inl x)).im / (T (Sum.inl x) (Sum.inl x)).im) 0

/-- The relative drift `−1 + Im X_aa/Im 𝒯_aa` of the weight `βy` on `𝒜`. -/
def variation_g (T X : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) :
    Site L ⊕ Site L → ℝ :=
  Sum.elim (fun x => -1 + (X (Sum.inl x) (Sum.inl x)).im / (T (Sum.inl x) (Sum.inl x)).im) 0

/-- The values of the coordinates at `p`. -/
private lemma var_vals (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) :
    (∀ i, variation_Wf Y E δ γ v₀ a i p =
      (variation_Wr Y δ a (ctSt Y E δ γ v₀ a p.2 p.1) i : ℂ)) ∧
    (∀ x y, variation_Gf Y E δ γ v₀ a x y p = gPr (ctSt Y E δ γ v₀ a p.2 p.1) x y) := by
  obtain ⟨-, -, hy, -, hGν, -⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha p
  refine ⟨fun i => ?_, fun x y => by simp [variation_Gf, gPr]⟩
  rcases i with x | x
  · simp only [variation_Wf, Sum.elim_inl, variation_Wr, variation_Gf]
    congr 1
    have h1 : (ctSt Y E δ γ v₀ a p.2 p.1).G x x = (ctSt Y E δ γ v₀ a p.2 p.1).ν x := hGν x
    have h2 : (ctSt Y E δ γ v₀ a p.2 p.1).m = 1 / γ := rfl
    have h3 : (ctSt Y E δ γ v₀ a p.2 p.1).β = remVar γ p.2 := rfl
    rw [h1, h2, h3, Complex.im_ofReal_mul]
    simp only [RespData.y]
    field_simp
  · rfl

/-- The energy as a polynomial in the coordinates. -/
private lemma var_energy_eq (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (f : Site L → ℝ) (p : (Site L → ℝ) × ℝ) :
    ((ctEnergy (ctTwo Y δ a (ctSt Y E δ γ v₀ a p.2 p.1)) f : ℝ) : ℂ) =
      ∑ i, ∑ j, (((1 / 2) * (f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) *
        (variation_Wf Y E δ γ v₀ a i p * variation_Wf Y E δ γ v₀ a j p * (((γ ^ 2 : ℝ) : ℂ) *
          (variation_Gf Y E δ γ v₀ a (twoSite i) (twoSite j) p *
            starRingEnd ℂ (variation_Gf Y E δ γ v₀ a (twoSite i) (twoSite j) p)))) := by
  obtain ⟨-, -, hy, -, -, -⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha p
  obtain ⟨hW, hG⟩ := var_vals Y E δ γ v₀ a hY hδ hγ ha p
  set d := ctSt Y E δ γ v₀ a p.2 p.1 with hd
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ : 0 ≤ d.β := (mul_pos hγ (Real.exp_pos _)).le
  have hB : ∀ x, 0 ≤ Y * (a x + δ) := fun x => mul_nonneg hY.le (by linarith [ha x])
  simp only [ctEnergy]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hW, hW, hG, var_T_eq hm0 i j]
  have hn : ((‖(variation_om Y δ a d i j : ℂ) * gPr d (twoSite i) (twoSite j)‖ : ℝ) : ℂ) ^ 2 =
      ((variation_om Y δ a d i j ^ 2 : ℝ) : ℂ) *
        (gPr d (twoSite i) (twoSite j) * starRingEnd ℂ (gPr d (twoSite i) (twoSite j))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_mul, mul_pow,
      ← Complex.mul_conj']
    rw [← Complex.ofReal_pow, sq_abs]
  have hω : variation_om Y δ a d i j ^ 2 = γ ^ 2 * variation_Wr Y δ a d i * variation_Wr Y δ a d j := by
    simp only [variation_om]
    rw [div_pow, mul_pow, var_w_sq hβ hy hB, var_w_sq hβ hy hB, hm]
    field_simp
  rw [hn, hω]
  push_cast
  ring


/-- The noise coefficients and generators of the weights in relative form: `n_kW_a = θ_a W_a` and
`𝓛W_a = g_a W_a`, with `θ`, `g` read off from `𝒯[−ξ_k]𝒯` and `𝒯𝒱̃𝒯` on the diagonal. -/
private lemma vjet_W (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (p : (Site L → ℝ) × ℝ) (i : Site L ⊕ Site L) :
    variation_jet γ (variation_Wf Y E δ γ v₀ a i) p
      (fun k => ((variation_th (ctTwo Y δ a (ctSt Y E δ γ v₀ a p.2 p.1))
          (ctTwo Y δ a (ctSt Y E δ γ v₀ a p.2 p.1) *
            diagonal (variation_act (-(ctSt Y E δ γ v₀ a p.2 p.1).ξ k)) *
            ctTwo Y δ a (ctSt Y E δ γ v₀ a p.2 p.1)) i *
        variation_Wr Y δ a (ctSt Y E δ γ v₀ a p.2 p.1) i : ℝ) : ℂ))
      ((variation_g (ctTwo Y δ a (ctSt Y E δ γ v₀ a p.2 p.1))
          (ctTwo Y δ a (ctSt Y E δ γ v₀ a p.2 p.1) *
            (fromBlocks (ctSt Y E δ γ v₀ a p.2 p.1).Vc 0 0 0 :
              Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) *
            ctTwo Y δ a (ctSt Y E δ γ v₀ a p.2 p.1)) i *
        variation_Wr Y δ a (ctSt Y E δ γ v₀ a p.2 p.1) i : ℝ) : ℂ) := by
  obtain ⟨-, -, hy, -, hGν, -⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha p
  obtain ⟨-, hG⟩ := var_vals Y E δ γ v₀ a hY hδ hγ ha p
  set d := ctSt Y E δ γ v₀ a p.2 p.1 with hd
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hβr : remVar γ p.2 = d.β := rfl
  have hGν' : ∀ x, d.G x x = d.ν x := hGν
  rcases i with x | x
  · have hy' : ∀ x, 0 < d.y x := hy
    have hω : variation_om Y δ a d (Sum.inl x) (Sum.inl x) = d.β * d.y x / d.m := by
      simp only [variation_om]
      rw [← sq, var_w_sq hβ0.le hy' (fun x => mul_nonneg hY.le (by linarith [ha x]))]
      rfl
    have hω0 : 0 < variation_om Y δ a d (Sum.inl x) (Sum.inl x) := by
      rw [hω]; have := hy' x; positivity
    have hTxx : (ctTwo Y δ a d (Sum.inl x) (Sum.inl x)).im =
        variation_om Y δ a d (Sum.inl x) (Sum.inl x) * (d.m * d.y x) := by
      rw [var_T_eq hm0, Complex.im_ofReal_mul]
      congr 1
      have e : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
      rw [e]
      simp only [gPr, Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hGν' x, RespData.y]
    have hTpos : 0 < d.m * d.y x := mul_pos hm0 (hy' x)
    refine vjet_congr (vjet_W_inl Y E δ γ v₀ a hY hδ hγ ha p x) rfl ?_ ?_
    · funext k
      congr 1
      simp only [variation_th, Sum.elim_inl, variation_Wr]
      have hM := var_noise_T (Y := Y) (δ := δ) (a := a) hm0 hβ0.le hy' k (Sum.inl x) (Sum.inl x)
      rw [← hM, Complex.im_ofReal_mul, hTxx, hβr]
      have e : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
      rw [e, hm]
      have hyx := (hy' x).ne'
      field_simp
      rfl
    · congr 1
      simp only [variation_g, Sum.elim_inl, variation_Wr]
      have hX := var_drift_T (Y := Y) (δ := δ) (a := a) hm0 hβ0.le hy' (Sum.inl x) (Sum.inl x)
      rw [← hX, Complex.im_ofReal_mul, hTxx, hβr, hG]
      have e : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
      have e2 : (gPr d x x).im = d.m * d.y x := by
        simp only [gPr, Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hGν' x, RespData.y]
      rw [e, e2, hm]
      have hyx := (hy' x).ne'
      field_simp
      rfl
  · refine vjet_congr (vjet_W_inr Y E δ γ v₀ a p x) rfl ?_ ?_
    · funext k
      simp [variation_th]
    · simp [variation_g]



/-- Reordering a triple sum. -/
private lemma var_sum3 {α β ι M : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [AddCommMonoid M] (F : α → β → ι → M) : ∑ i, ∑ j, ∑ k, F i j k = ∑ k, ∑ i, ∑ j, F i j k :=
  calc ∑ i, ∑ j, ∑ k, F i j k = ∑ i, ∑ k, ∑ j, F i j k :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, F i j k := Finset.sum_comm

/-- The generator of `𝓔_f` at the regularized state in `𝒯` coordinates: the first variation along
`𝒯𝒱̃𝒯` with relative weight drift `g`, and for each noise direction `k` the quadratic part of
`𝒯[−ξ_k]𝒯` with relative weight noise `θ_k`. -/
private lemma var_gen_basic (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (f : Site L → ℝ) (Z : Site L → ℝ) (s : ℝ) :
    ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s =
      variation_var1 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
          (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) *
            (fromBlocks (ctSt Y E δ γ v₀ a s Z).Vc 0 0 0 :
              Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) * ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
          (variation_g (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
            (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) *
              (fromBlocks (ctSt Y E δ γ v₀ a s Z).Vc 0 0 0 :
                Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) *
              ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) f +
        ∑ k, variation_var2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
          (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) *
            diagonal (variation_act (-(ctSt Y E δ γ v₀ a s Z).ξ k)) * ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
          (variation_th (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
            (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) *
              diagonal (variation_act (-(ctSt Y E δ γ v₀ a s Z).ξ k)) *
              ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) f := by
  set p : (Site L → ℝ) × ℝ := (Z, s) with hp
  set d := ctSt Y E δ γ v₀ a s Z with hd
  set T := ctTwo Y δ a d with hT
  set X := T * (fromBlocks d.Vc 0 0 0 : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) * T
    with hX
  set M : Site L → Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ :=
    fun k => T * diagonal (variation_act (-d.ξ k)) * T with hM
  obtain ⟨-, -, hy, -, -, -⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha p
  have hy' : ∀ x, 0 < d.y x := hy
  obtain ⟨hWv, hGv⟩ := var_vals Y E δ γ v₀ a hY hδ hγ ha p
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hB : ∀ x, 0 ≤ Y * (a x + δ) := fun x => mul_nonneg hY.le (by linarith [ha x])
  -- the summand of each entry
  set r : Site L ⊕ Site L → Site L ⊕ Site L → ℝ := fun i j =>
    (variation_g T X i + variation_g T X j) * ‖T i j‖ ^ 2 + 2 * (starRingEnd ℂ (T i j) * X i j).re +
      ∑ k, (‖M k i j‖ ^ 2 + variation_th T (M k) i * variation_th T (M k) j * ‖T i j‖ ^ 2 +
        2 * (variation_th T (M k) i + variation_th T (M k) j) * (starRingEnd ℂ (T i j) * M k i j).re)
    with hr
  have hjet : ∀ i j, ∃ n, variation_jet γ (fun p' => (((1 / 2) * (f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) :
      ℂ) * (variation_Wf Y E δ γ v₀ a i p' * variation_Wf Y E δ γ v₀ a j p' * (((γ ^ 2 : ℝ) : ℂ) *
        (variation_Gf Y E δ γ v₀ a (twoSite i) (twoSite j) p' *
          starRingEnd ℂ (variation_Gf Y E δ γ v₀ a (twoSite i) (twoSite j) p'))))) p n
      ((((1 / 2) * (f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) * (r i j : ℂ)) := by
    intro i j
    have jG := vjet_G Y E δ γ v₀ a hY hδ hγ ha p (twoSite i) (twoSite j)
    have jP := vjet_mul hγ
      (vjet_const γ p ((((1 / 2) * (f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ))) (vjet_mul hγ
      (vjet_mul hγ (vjet_W Y E δ γ v₀ a hY hδ hγ ha p i) (vjet_W Y E δ γ v₀ a hY hδ hγ ha p j))
      (vjet_mul hγ (vjet_const γ p ((γ ^ 2 : ℝ) : ℂ)) (vjet_mul hγ jG (vjet_conj jG))))
    refine ⟨_, vjet_congr jP rfl rfl ?_⟩
    have hω : variation_om Y δ a d i j ^ 2 = γ ^ 2 * variation_Wr Y δ a d i * variation_Wr Y δ a d j := by
      simp only [variation_om]
      rw [div_pow, mul_pow, var_w_sq hβ0.le hy' hB, var_w_sq hβ0.le hy' hB, hm]
      field_simp
    have key := var_pair_alg (γ ^ 2) (variation_Wr Y δ a d i) (variation_Wr Y δ a d j) (variation_om Y δ a d i j)
      (variation_g T X i) (variation_g T X j) (fun k => variation_th T (M k) i) (fun k => variation_th T (M k) j)
      (gPr d (twoSite i) (twoSite j)) (driftG d (twoSite i) (twoSite j))
      (fun k => noiseG d k (twoSite i) (twoSite j)) hω
    simp only [← var_T_eq hm0 i j, var_noise_T hm0 hβ0.le hy', var_drift_T hm0 hβ0.le hy'] at key
    simp only [Pi.zero_apply, hWv, hGv] at key ⊢
    rw [key]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rfl
  choose n hn using hjet
  have hsum := vjet_sum Finset.univ (fun i _ => vjet_sum Finset.univ (fun j _ => hn i j))
  have hfun : (fun p' : (Site L → ℝ) × ℝ =>
      ((ctEnergy (ctTwo Y δ a (ctSt Y E δ γ v₀ a p'.2 p'.1)) f : ℝ) : ℂ)) =
      fun p' => ∑ i, ∑ j, (((1 / 2) * (f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) *
        (variation_Wf Y E δ γ v₀ a i p' * variation_Wf Y E δ γ v₀ a j p' * (((γ ^ 2 : ℝ) : ℂ) *
          (variation_Gf Y E δ γ v₀ a (twoSite i) (twoSite j) p' *
            starRingEnd ℂ (variation_Gf Y E δ γ v₀ a (twoSite i) (twoSite j) p')))) :=
    funext fun p' => var_energy_eq Y E δ γ v₀ a hY hδ hγ ha f p'
  have hgen : ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s =
      ∑ i, ∑ j, (1 / 2) * (f (twoSite i) - f (twoSite j)) ^ 2 * r i j := by
    simp only [ctGen]
    rw [show (Z, s) = p from rfl, hfun, hsum.2.2]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hgen]
  have h1 : ∀ i j, (1 / 2) * (f (twoSite i) - f (twoSite j)) ^ 2 * r i j =
      (1 / 2) * ((f (twoSite i) - f (twoSite j)) ^ 2 * ((variation_g T X i + variation_g T X j) *
        ‖T i j‖ ^ 2 + 2 * (starRingEnd ℂ (T i j) * X i j).re)) +
      ∑ k, (1 / 2) * ((f (twoSite i) - f (twoSite j)) ^ 2 * (‖M k i j‖ ^ 2 +
        variation_th T (M k) i * variation_th T (M k) j * ‖T i j‖ ^ 2 +
        2 * (variation_th T (M k) i + variation_th T (M k) j) * (starRingEnd ℂ (T i j) * M k i j).re)) := by
    intro i j
    simp only [hr]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1, Finset.sum_add_distrib, variation_var1, variation_var2, Finset.mul_sum]
  congr 1
  rw [var_sum3]


/-! ### The response objects on the diagonal -/

section Resp

variable {d : RespData L}

/-- `(1 − 𝒬)v = g`. -/
private lemma var_v_eq (hdet : IsUnit (1 - d.Qd).det) : d.v - d.Qd *ᵥ d.v = d.gd := by
  have h : (1 - d.Qd) * d.S = 1 := Matrix.mul_nonsing_inv _ hdet
  calc d.v - d.Qd *ᵥ d.v = (1 - d.Qd) *ᵥ d.v := by rw [sub_mulVec, one_mulVec]
    _ = ((1 - d.Qd) * d.S) *ᵥ d.gd := by rw [RespData.v, mulVec_mulVec]
    _ = d.gd := by rw [h, one_mulVec]

/-- `(1 − 𝒬)ξ_k = Z_k`. -/
private lemma var_xi_eq (hdet : IsUnit (1 - d.Qd).det) (k : Site L) :
    d.ξ k - d.Qd *ᵥ d.ξ k = d.Zdir k := by
  have h : (1 - d.Qd) * d.S = 1 := Matrix.mul_nonsing_inv _ hdet
  calc d.ξ k - d.Qd *ᵥ d.ξ k = (1 - d.Qd) *ᵥ d.ξ k := by rw [sub_mulVec, one_mulVec]
    _ = ((1 - d.Qd) * d.S) *ᵥ d.Zdir k := by rw [RespData.ξ, mulVec_mulVec]
    _ = d.Zdir k := by rw [h, one_mulVec]

/-- `u_k = Z_k − ξ_k`. -/
private lemma var_u_eq (hdet : IsUnit (1 - d.Qd).det) (k a : Site L) :
    d.u k a = d.Zdir k a - d.ξ k a := by
  have h : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet
  have h2 : d.S * d.Qd = d.S - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one] at h
    rw [← h]
    abel
  simp only [RespData.u, RespData.ξ, h2, sub_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply]
  ring

/-- The diagonal of the drift of `𝔪G`: `𝓛(𝔪G)_xx = 𝔪y_x v_x`. -/
private lemma var_drift_diag (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hsym : ∀ i k, d.G k i = d.G i k) (hdet : IsUnit (1 - d.Qd).det) (x : Site L) :
    driftG d x x = ((d.m * d.y x : ℝ) : ℂ) * d.v x := by
  have hv := congrFun (var_v_eq hdet) x
  simp only [Pi.sub_apply] at hv
  have hD : driftG d = (gPr d * rootR d) * d.Vc * (rootR d * gPr d) := by
    simp only [driftG, Matrix.mul_assoc]
  have hmh : d.m * d.h = d.β := by
    simp only [RespData.h]
    field_simp
  have hsq : ∀ z, ((Real.sqrt (d.h * d.y z) : ℝ) : ℂ) * ((Real.sqrt (d.h * d.y z) : ℝ) : ℂ) =
      ((d.h * d.y z : ℝ) : ℂ) := fun z => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by
      have := hy z; simp only [RespData.h]; positivity)]
  have hsy : ∀ z, ((Real.sqrt (d.y z) : ℝ) : ℂ) * ((Real.sqrt (d.y z) : ℝ) : ℂ) =
      ((d.y z : ℝ) : ℂ) := fun z => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy z).le]
  have hsh : ∀ z, ((Real.sqrt (d.h * d.y z) : ℝ) : ℂ) =
      ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt (d.y z) : ℝ) : ℂ) := fun z => by
    rw [← Complex.ofReal_mul, Real.sqrt_mul (by simp only [RespData.h]; positivity)]
  have hhh : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt d.h : ℝ) : ℂ) = (d.h : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by simp only [RespData.h]; positivity)]
  have hβc : (d.β : ℂ) = (d.m : ℂ) * (d.h : ℂ) := by exact_mod_cast hmh.symm
  have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hh0 : (d.h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by simp only [RespData.h]; positivity)
  have hyx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
  have hCBC : (d.C * d.B * d.C) x x = (d.β : ℂ) ^ 2 * (d.y x : ℂ) *
      ∑ c, ∑ e, d.G x c * ((Real.sqrt (d.y c) : ℝ) : ℂ) * d.B c e *
        ((Real.sqrt (d.y e) : ℝ) : ℂ) * d.G e x := by
    rw [var_mxm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [RespData.C, of_apply]
    linear_combination ((d.β : ℂ) ^ 2 * d.G x c * ((Real.sqrt (d.y c) : ℝ) : ℂ) * d.B c e *
      ((Real.sqrt (d.y e) : ℝ) : ℂ) * d.G e x) * hsy x
  have hg : d.gd x * ((d.m * d.y x : ℝ) : ℂ) = (d.m : ℂ) * (d.m : ℂ) * (d.h : ℂ) *
      ∑ c, ∑ e, d.G x c * ((Real.sqrt (d.y c) : ℝ) : ℂ) * d.B c e *
        ((Real.sqrt (d.y e) : ℝ) : ℂ) * d.G e x := by
    rw [RespData.gd, hCBC, hβc]
    simp only [RespData.mass]
    push_cast
    field_simp
  have hQ : (d.Qd *ᵥ d.v) x * ((d.m * d.y x : ℝ) : ℂ) =
      (d.m : ℂ) * (d.m : ℂ) * (d.h : ℂ) * ∑ c, d.G x c * (d.y c : ℂ) * d.v c * d.G c x := by
    simp only [mulVec, dotProduct, RespData.Qd, of_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hβc, hsym c x]
    push_cast
    field_simp
  have hvx : d.v x * ((d.m * d.y x : ℝ) : ℂ) =
      (d.Qd *ᵥ d.v) x * ((d.m * d.y x : ℝ) : ℂ) + d.gd x * ((d.m * d.y x : ℝ) : ℂ) := by
    rw [← add_mul, ← hv]
    ring
  have e1 : ∀ c, (gPr d * rootR d) x c =
      (d.m : ℂ) * d.G x c * ((Real.sqrt (d.h * d.y c) : ℝ) : ℂ) := fun c => by
    simp [gPr, rootR, mul_diagonal]
  have e2 : ∀ e, (rootR d * gPr d) e x =
      ((Real.sqrt (d.h * d.y e) : ℝ) : ℂ) * ((d.m : ℂ) * d.G e x) := fun e => by
    simp [gPr, rootR, diagonal_mul]
  rw [hD, var_mxm, mul_comm, hvx, hQ, hg, ← mul_add]
  simp only [e1, e2, RespData.Vc, Matrix.add_apply, diagonal_apply, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [hsh c]
    linear_combination ((d.m : ℂ) * (d.m : ℂ) * d.G x c * (((Real.sqrt (d.y c) : ℝ) : ℂ) *
      ((Real.sqrt (d.y c) : ℝ) : ℂ)) * d.v c * d.G c x) * hhh +
      ((d.m : ℂ) * (d.m : ℂ) * d.G x c * d.v c * d.G c x * (d.h : ℂ)) * hsy c
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hsh c, hsh e]
    linear_combination ((d.m : ℂ) * (d.m : ℂ) * d.G x c * ((Real.sqrt (d.y c) : ℝ) : ℂ) *
      d.B c e * ((Real.sqrt (d.y e) : ℝ) : ℂ) * d.G e x) * hhh

/-- The diagonal of the noise of `𝔪G`: `n_k(𝔪G)_xx = 𝔪y_x(Z_k − ξ_k)_x`. -/
private lemma var_noise_diag (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hsym : ∀ i k, d.G k i = d.G i k) (hdet : IsUnit (1 - d.Qd).det) (k x : Site L) :
    noiseG d k x x = ((d.m * d.y x : ℝ) : ℂ) * (d.Zdir k x - d.ξ k x) := by
  have hξ := congrFun (var_xi_eq hdet k) x
  simp only [Pi.sub_apply] at hξ
  have hmh : d.m * d.h = d.β := by
    simp only [RespData.h]
    field_simp
  have hβc : (d.β : ℂ) = (d.m : ℂ) * (d.h : ℂ) := by exact_mod_cast hmh.symm
  have hyx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
  have hQ : (d.Qd *ᵥ d.ξ k) x * ((d.m * d.y x : ℝ) : ℂ) =
      (d.m : ℂ) * (d.m : ℂ) * (d.h : ℂ) * ∑ c, d.G x c * (d.y c : ℂ) * d.ξ k c * d.G c x := by
    simp only [mulVec, dotProduct, RespData.Qd, of_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hβc, hsym c x]
    push_cast
    field_simp
  have hN : noiseG d k x x = -((d.m : ℂ) * (d.m : ℂ) * (d.h : ℂ) *
      ∑ c, d.G x c * (d.y c : ℂ) * d.ξ k c * d.G c x) := by
    simp only [noiseG, Matrix.neg_apply, var_mdm, gPr, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast
    ring
  rw [hN, ← hQ, ← hξ]
  ring

/-- `ℬ_ab = C_ab∑_k(ξ_k(a)ξ_k(b) − Z_k(a)Z_k(b))` in (5.12). -/
private lemma var_B_entry (hdet : IsUnit (1 - d.Qd).det) (a b : Site L) :
    d.B a b = d.C a b * ∑ k, (d.ξ k a * d.ξ k b - d.Zdir k a * d.Zdir k b) := by
  simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
    Finset.mul_sum, var_u_eq hdet]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Resp

/-- The active block of `𝒯` is `C`. -/
private lemma var_T_act (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (hβ : 0 ≤ d.β)
    (hy : ∀ x, 0 < d.y x) (x y : Site L) :
    ctTwo Y δ a d (Sum.inl x) (Sum.inl y) = d.C x y := by
  simp only [ctTwo, of_apply, twoW, Sum.elim_inl, twoSite, id, RespData.C]
  rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
  have hb : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  push_cast
  linear_combination (((Real.sqrt (d.y x) : ℝ) : ℂ) * d.G x y * ((Real.sqrt (d.y y) : ℝ) : ℂ)) * hb



/-! ### Linearity of the first variation -/

/-- The first variation is additive in the pair `(X, θ)`. -/
private lemma var1_add (T X₁ X₂ : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (θ₁ θ₂ : Site L ⊕ Site L → ℝ) (f : Site L → ℝ) :
    variation_var1 T (X₁ + X₂) (θ₁ + θ₂) f = variation_var1 T X₁ θ₁ f + variation_var1 T X₂ θ₂ f := by
  simp only [variation_var1, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, Pi.add_apply, mul_add, Complex.add_re]
  ring

/-- The first variation of a sum of matrix increments at zero weight increments. -/
private lemma var1_sum (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (X : Site L → Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (f : Site L → ℝ) :
    variation_var1 T (∑ k, X k) 0 f = ∑ k, variation_var1 T (X k) 0 f := by
  simp only [variation_var1, Matrix.sum_apply, Finset.mul_sum, Complex.re_sum, Pi.zero_apply, add_zero,
    zero_mul, zero_add]
  rw [var_sum3]

/-- The first variation of a negated matrix increment at zero weight increments. -/
private lemma var1_neg (T X : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (f : Site L → ℝ) :
    variation_var1 T (-X) 0 f = -variation_var1 T X 0 f := by
  simp only [variation_var1, Matrix.neg_apply, Pi.zero_apply, add_zero, zero_mul, zero_add, mul_neg,
    Complex.neg_re, Finset.sum_neg_distrib]

/-- Entries of `𝒯 diag(z) 𝒯 diag(z) 𝒯` with `diag(z)` on `𝒜`. -/
private lemma var_TzTzT (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (z : Site L → ℂ)
    (i j : Site L ⊕ Site L) :
    (ctTwo Y δ a d * diagonal (variation_act z) * ctTwo Y δ a d * diagonal (variation_act z) *
        ctTwo Y δ a d) i j =
      ∑ x, ∑ y, ctTwo Y δ a d i (Sum.inl x) * z x * ctTwo Y δ a d (Sum.inl x) (Sum.inl y) *
        z y * ctTwo Y δ a d (Sum.inl y) j := by
  rw [var_mdm, Fintype.sum_sum_type]
  simp only [variation_act, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [var_mdm, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_mul]


/-- The drift `𝒯𝒱̃𝒯` of `𝒯` split by (5.12): `𝒯[v]𝒯 + ∑_k(𝒯[z_k]𝒯[z_k]𝒯 − 𝒯[Z_k]𝒯[Z_k]𝒯)` with
`z_k = −ξ_k`. -/
private lemma var_X_split (Y δ : ℝ) (a : Site L → ℝ) (d : RespData L) (hβ : 0 ≤ d.β)
    (hy : ∀ x, 0 < d.y x) (hdet : IsUnit (1 - d.Qd).det) :
    ctTwo Y δ a d * (fromBlocks d.Vc 0 0 0 : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) *
        ctTwo Y δ a d =
      ctTwo Y δ a d * diagonal (variation_act d.v) * ctTwo Y δ a d +
        ((∑ k, ctTwo Y δ a d * diagonal (variation_act (-d.ξ k)) * ctTwo Y δ a d *
            diagonal (variation_act (-d.ξ k)) * ctTwo Y δ a d) -
          ∑ k, ctTwo Y δ a d * diagonal (variation_act (-d.Zdir k)) * ctTwo Y δ a d *
            diagonal (variation_act (-d.Zdir k)) * ctTwo Y δ a d) := by
  ext i j
  rw [var_TXT, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.sum_apply, var_TzT]
  simp only [var_TzTzT, RespData.Vc, Matrix.add_apply, diagonal_apply, mul_add, add_mul,
    Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  congr 1
  conv_rhs => rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  simp only [var_B_entry hdet, var_T_act Y δ a d hβ hy, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [var_sum3]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.neg_apply]
  ring

/-- The negative square of §40.6: the remaining drift `−½(1_𝒜𝒯 + 𝒯1_𝒜)` together with the Itô
terms of the noises `𝒯[Z_k]𝒯` (directions `Z`). -/
def variation_negSq (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (Z : Site L → Site L → ℂ) (f : Site L → ℝ) : ℝ :=
  variation_var1 T 0 (Sum.elim (fun _ => -1) 0) f +
    ∑ k, variation_var2 T (T * diagonal (variation_act (Z k)) * T) 0 f

/-- (40.14) [ct:variation], the Itô expansion: at the regularized state the drift of `𝓔_f` is
`D_v𝓔 + (negative square) + ∑_k(½D²_{z_k}𝓔 − ½D²_{−Z_k}𝓔)` with `z_k = −ξ_k = −Z_k + u_k`. -/
theorem variation_decomp (Y E δ γ : ℝ) (v₀ a : Site L → ℝ) (hY : 0 < Y) (hδ : 0 < δ)
    (hγ : 0 < γ) (ha : ∀ x, 0 ≤ a x) (f : Site L → ℝ) (Z : Site L → ℝ) (s : ℝ) :
    ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s =
      variation_var1 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
          (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z) * diagonal (variation_act (ctSt Y E δ γ v₀ a s Z).v) *
            ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) (variation_imAct (ctSt Y E δ γ v₀ a s Z).v) f +
        variation_negSq (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
          (fun k => -(ctSt Y E δ γ v₀ a s Z).Zdir k) f +
        ∑ k, (variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) (-(ctSt Y E δ γ v₀ a s Z).ξ k) f -
          variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) (-(ctSt Y E δ γ v₀ a s Z).Zdir k) f) := by
  rw [var_gen_basic Y E δ γ v₀ a hY hδ hγ ha f Z s]
  set d := ctSt Y E δ γ v₀ a s Z with hd
  set T := ctTwo Y δ a d with hT
  obtain ⟨-, -, hy, hsym, hGν, hdet⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)
  have hy' : ∀ x, 0 < d.y x := hy
  have hsym' : ∀ i k, d.G k i = d.G i k := hsym
  have hGν' : ∀ x, d.G x x = d.ν x := hGν
  have hdet' : IsUnit (1 - d.Qd).det := hdet
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hTxx : ∀ x, (T (Sum.inl x) (Sum.inl x)).im =
      variation_om Y δ a d (Sum.inl x) (Sum.inl x) * (d.m * d.y x) := fun x => by
    rw [hT, var_T_eq hm0, Complex.im_ofReal_mul]
    congr 1
    show (gPr d x x).im = _
    simp only [gPr, Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hGν' x, RespData.y]
  have hω0 : ∀ x, 0 < variation_om Y δ a d (Sum.inl x) (Sum.inl x) := fun x => by
    simp only [variation_om]
    have : 0 < twoW Y δ a d (Sum.inl x) := Real.sqrt_pos.2 (mul_pos hβ0 (hy' x))
    positivity
  have hmy : ∀ x, 0 < d.m * d.y x := fun x => mul_pos hm0 (hy' x)
  have hg : variation_g T (T * (fromBlocks d.Vc 0 0 0 : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) *
      T) = variation_imAct d.v + Sum.elim (fun _ => -1) 0 := by
    funext i
    rcases i with x | x
    · simp only [variation_g, Sum.elim_inl, variation_imAct, Pi.add_apply]
      have hX := var_drift_T (Y := Y) (δ := δ) (a := a) hm0 hβ0.le hy' (Sum.inl x) (Sum.inl x)
      rw [← hX, Complex.im_ofReal_mul, hTxx x]
      have e : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
      rw [e, var_drift_diag hm0 hβ0 hy' hsym' hdet' x, Complex.im_ofReal_mul]
      have := (hω0 x).ne'
      have := (hmy x).ne'
      have := (hy' x).ne'
      field_simp
      ring
    · simp [variation_g, variation_imAct]
  have hth : ∀ k, variation_th T (T * diagonal (variation_act (-d.ξ k)) * T) = variation_imAct (-d.ξ k) := by
    intro k
    funext i
    rcases i with x | x
    · simp only [variation_th, Sum.elim_inl, variation_imAct]
      have hM := var_noise_T (Y := Y) (δ := δ) (a := a) hm0 hβ0.le hy' k (Sum.inl x) (Sum.inl x)
      rw [← hM, Complex.im_ofReal_mul, hTxx x]
      have e : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
      rw [e, var_noise_diag hm0 hβ0 hy' hsym' hdet' k x, Complex.im_ofReal_mul]
      have hZ : (d.Zdir k x).im = 0 := by
        simp only [RespData.Zdir]
        split_ifs <;> simp
      rw [Complex.sub_im, hZ, Pi.neg_apply, Complex.neg_im]
      have := (hω0 x).ne'
      have := (hmy x).ne'
      have := (hy' x).ne'
      field_simp
      ring
    · simp [variation_th, variation_imAct]
  have hZ0 : ∀ k, variation_imAct (-d.Zdir k) = 0 := by
    intro k
    funext i
    rcases i with x | x
    · simp only [variation_imAct, Sum.elim_inl, Pi.neg_apply, Complex.neg_im, Pi.zero_apply,
        neg_eq_zero]
      simp only [RespData.Zdir]
      split_ifs <;> simp
    · rfl
  rw [hg]
  simp only [hth]
  rw [var_X_split Y δ a d hβ0.le hy' hdet', var1_add]
  have h1 : variation_var1 T ((∑ k, T * diagonal (variation_act (-d.ξ k)) * T * diagonal (variation_act (-d.ξ k)) * T) -
      ∑ k, T * diagonal (variation_act (-d.Zdir k)) * T * diagonal (variation_act (-d.Zdir k)) * T)
      (Sum.elim (fun _ => -1) 0) f =
      variation_var1 T 0 (Sum.elim (fun _ => -1) 0) f +
        ((∑ k, variation_var1 T (T * diagonal (variation_act (-d.ξ k)) * T * diagonal (variation_act (-d.ξ k)) * T) 0 f) -
          ∑ k, variation_var1 T (T * diagonal (variation_act (-d.Zdir k)) * T * diagonal (variation_act (-d.Zdir k)) *
            T) 0 f) := by
    set A := ∑ k, T * diagonal (variation_act (-d.ξ k)) * T * diagonal (variation_act (-d.ξ k)) * T with hA
    set B := ∑ k, T * diagonal (variation_act (-d.Zdir k)) * T * diagonal (variation_act (-d.Zdir k)) * T with hB
    have e1 : variation_var1 T (A - B) (Sum.elim (fun _ => -1) 0) f =
        variation_var1 T (0 + (A + -B)) (Sum.elim (fun _ => -1) 0 + 0) f := by
      rw [zero_add, add_zero, sub_eq_add_neg]
    have e2 := var1_add T A (-B) 0 0 f
    rw [add_zero] at e2
    rw [e1, var1_add, e2, var1_neg, hA, hB, var1_sum, var1_sum]
    ring
  rw [h1]
  simp only [variation_negSq, variation_halfD2, hZ0, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring


/-! ### The negative square and the first variation along `v` -/

section Bounds

variable (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)

/-- The weight part of the first variation, by the symmetry of `𝒯`. -/
private lemma var1_split (hsym : ∀ i j, T i j = T j i) (X : Matrix (Site L ⊕ Site L)
    (Site L ⊕ Site L) ℂ) (φ : Site L → ℝ) (f : Site L → ℝ) :
    variation_var1 T X (Sum.elim φ 0) f =
      (∑ x, φ x * ∑ i, (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) +
        ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (starRingEnd ℂ (T i j) * X i j).re := by
  have hθ : ∀ θ : Site L ⊕ Site L → ℝ, (1 / 2 : ℝ) * ∑ i, ∑ j,
      (f (twoSite i) - f (twoSite j)) ^ 2 * ((θ i + θ j) * ‖T i j‖ ^ 2) =
      ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (θ i * ‖T i j‖ ^ 2) := by
    intro θ
    have h2 : ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (θ j * ‖T i j‖ ^ 2) =
        ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (θ i * ‖T i j‖ ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
      ring
    simp only [add_mul, mul_add, Finset.sum_add_distrib, h2]
    ring
  have e : variation_var1 T X (Sum.elim φ 0) f = (1 / 2 : ℝ) * (∑ i, ∑ j,
      (f (twoSite i) - f (twoSite j)) ^ 2 * ((Sum.elim φ 0 i + Sum.elim φ 0 j) * ‖T i j‖ ^ 2)) +
      ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (starRingEnd ℂ (T i j) * X i j).re := by
    simp only [variation_var1, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, hθ, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsym (Sum.inl x) i]
  have : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
  rw [this]
  ring

/-- `∑_{i,j}(A_i − A_j)²p_ip_j = 2(∑p)(∑pA²) − 2(∑pA)²`. -/
private lemma var_var_id {ι : Type*} [Fintype ι] (p A : ι → ℝ) :
    ∑ i, ∑ j, (A i - A j) ^ 2 * (p i * p j) =
      2 * ((∑ i, p i) * ∑ i, p i * A i ^ 2) - 2 * (∑ i, p i * A i) ^ 2 := by
  have e : ∀ i j, (A i - A j) ^ 2 * (p i * p j) =
      p j * (p i * A i ^ 2) + p i * (p j * A j ^ 2) - 2 * ((p i * A i) * (p j * A j)) :=
    fun i j => by ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The negative square of §40.6 is nonpositive: for each active `x` it equals
`−s_x^{−2}(∑_j p_j(f_j − f_x))²`, `p_j = |𝒯_jx|²`, by the full sum `∑_j p_j = s_x²`. -/
theorem variation_negSq_nonpos (hsym : ∀ i j, T i j = T j i) (c : Site L → ℝ) (hc : ∀ x, 0 < c x)
    (hcol : ∀ x, ∑ i, ‖T i (Sum.inl x)‖ ^ 2 = c x) (Z : Site L → Site L → ℂ)
    (w : Site L → ℂ) (hZ : ∀ k x, Z k x = if x = k then w k else 0)
    (hw : ∀ k, ‖w k‖ ^ 2 * c k = 1) (f : Site L → ℝ) : variation_negSq T Z f ≤ 0 := by
  set p : Site L → Site L ⊕ Site L → ℝ := fun k i => ‖T i (Sum.inl k)‖ ^ 2 with hp
  set A : Site L → Site L ⊕ Site L → ℝ := fun k i => f (twoSite i) - f k with hA
  have h1 : variation_var1 T 0 (Sum.elim (fun _ => -1) 0) f =
      ∑ k, -∑ i, p k i * A k i ^ 2 := by
    rw [var1_split T hsym]
    simp only [Matrix.zero_apply, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero,
      neg_one_mul, hp, hA]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∀ k, variation_var2 T (T * diagonal (variation_act (Z k)) * T) 0 f =
      (1 / 2) * (∑ i, ∑ j, (A k i - A k j) ^ 2 * (p k i * p k j)) / c k := by
    intro k
    simp only [variation_var2, Pi.zero_apply, zero_mul, mul_zero, add_zero]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [var_mdm]
    simp only [variation_act, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero, hZ, mul_ite, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have hck := (hc k).ne'
    have hwk := hw k
    simp only [hp, hA, norm_mul]
    rw [hsym (Sum.inl k) j]
    have e : f (twoSite i) - f k - (f (twoSite j) - f k) = f (twoSite i) - f (twoSite j) := by
      ring
    rw [e]
    field_simp
    linear_combination (f (twoSite i) - f (twoSite j)) ^ 2 * ‖T i (Sum.inl k)‖ ^ 2 *
      ‖T j (Sum.inl k)‖ ^ 2 * hwk
  simp only [variation_negSq, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [var_var_id]
  have hsum : ∑ i, p k i = c k := hcol k
  rw [hsum]
  have hck := hc k
  have : (1 / 2 : ℝ) * (2 * (c k * ∑ i, p k i * A k i ^ 2) - 2 * (∑ i, p k i * A k i) ^ 2) /
      c k = (∑ i, p k i * A k i ^ 2) - (∑ i, p k i * A k i) ^ 2 / c k := by
    field_simp
  rw [this]
  have : 0 ≤ (∑ i, p k i * A k i) ^ 2 / c k := by positivity
  linarith

/-- Cauchy–Schwarz for the bilinear pairing on a finite index type. -/
private lemma var_csg {ι : Type*} [Fintype ι] (r z : ι → ℂ) :
    ‖∑ a, r a * z a‖ ≤ Real.sqrt (∑ a, ‖r a‖ ^ 2) * Real.sqrt (∑ a, ‖z a‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The inner sum of the first variation along a single active site `x`:
`|∑_{i,j}(A_i − A_j)² conj(𝒯_ij)𝒯_ix𝒯_xj| ≤ 4∑_i A_i²|𝒯_ix|²`, by the optical identity
`𝒯*𝒯 = Im 𝒯`, the symmetry and the contraction of `𝒯` in (40.8) [ct:full]. -/
private lemma var_inner_le (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (A : Site L ⊕ Site L → ℝ) (x : Site L ⊕ Site L) :
    ‖∑ i, ∑ j, (((A i - A j) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (T i j) * (T i x * T x j))‖ ≤
      4 * ∑ i, A i ^ 2 * ‖T i x‖ ^ 2 := by
  set w : Site L ⊕ Site L → ℂ := fun j => (A j : ℂ) * T j x with hw
  have e : ∀ i j, (((A i - A j) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (T i j) * (T i x * T x j)) =
      ((A i ^ 2 : ℝ) : ℂ) * T i x * (starRingEnd ℂ (T j i) * T j x) +
        ((A j ^ 2 : ℝ) : ℂ) * T j x * (starRingEnd ℂ (T i j) * T i x) -
        2 * (w i * (starRingEnd ℂ (T i j) * w j)) := fun i j => by
    rw [hsym j i, hsym x j, hw]
    push_cast
    ring
  have hS1 : ∑ i, ∑ j, ((A i ^ 2 : ℝ) : ℂ) * T i x * (starRingEnd ℂ (T j i) * T j x) =
      ∑ i, ((A i ^ 2 : ℝ) : ℂ) * T i x * ((T i x).im : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hopt i x]
  have hS2 : ∑ i, ∑ j, ((A j ^ 2 : ℝ) : ℂ) * T j x * (starRingEnd ℂ (T i j) * T i x) =
      ∑ j, ((A j ^ 2 : ℝ) : ℂ) * T j x * ((T j x).im : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hopt j x]
  have hS3 : ∑ i, w i * ∑ j, starRingEnd ℂ (T i j) * w j =
      ∑ i, w i * starRingEnd ℂ ((T *ᵥ star w) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [mulVec, dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
      Complex.conj_conj]
  have hT1 : ‖∑ i, ((A i ^ 2 : ℝ) : ℂ) * T i x * ((T i x).im : ℂ)‖ ≤
      ∑ i, A i ^ 2 * ‖T i x‖ ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
      (sq_nonneg _), mul_assoc, sq (‖T i x‖)]
    gcongr
    exact Complex.abs_im_le_norm _
  have hw2 : ∑ i, ‖w i‖ ^ 2 = ∑ i, A i ^ 2 * ‖T i x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hT3 : ‖∑ i, w i * starRingEnd ℂ ((T *ᵥ star w) i)‖ ≤ ∑ i, A i ^ 2 * ‖T i x‖ ^ 2 := by
    refine (var_csg _ _).trans ?_
    have h1 : ∑ i, ‖starRingEnd ℂ ((T *ᵥ star w) i)‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
      simp only [Complex.norm_conj]
      refine (hcon _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply, RCLike.star_def, Complex.norm_conj]
    calc Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖starRingEnd ℂ ((T *ᵥ star w) i)‖ ^ 2) ≤
        Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by gcongr
      _ = ∑ i, A i ^ 2 * ‖T i x‖ ^ 2 := by
        rw [Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), hw2]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hS1, hS2]
  simp only [← Finset.mul_sum]
  rw [hS3]
  calc ‖(∑ i, ((A i ^ 2 : ℝ) : ℂ) * T i x * ((T i x).im : ℂ)) +
        (∑ j, ((A j ^ 2 : ℝ) : ℂ) * T j x * ((T j x).im : ℂ)) -
        2 * ∑ i, w i * starRingEnd ℂ ((T *ᵥ star w) i)‖ ≤
      ‖∑ i, ((A i ^ 2 : ℝ) : ℂ) * T i x * ((T i x).im : ℂ)‖ +
        ‖∑ j, ((A j ^ 2 : ℝ) : ℂ) * T j x * ((T j x).im : ℂ)‖ +
        2 * ‖∑ i, w i * starRingEnd ℂ ((T *ᵥ star w) i)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ 4 * ∑ i, A i ^ 2 * ‖T i x‖ ^ 2 := by linarith

/-- The first variation along `v`: `|D_v𝓔_f| ≤ 5∑_x|v_x|∑_i(f_i − f_x)²|𝒯_ix|²`, from
(40.14) [ct:variation] and (40.8) [ct:full]. -/
theorem variation_var1_drift_le (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (v : Site L → ℂ) (f : Site L → ℝ) :
    |variation_var1 T (T * diagonal (variation_act v) * T) (variation_imAct v) f| ≤
      5 * ∑ x, ‖v x‖ * ∑ i, (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 := by
  set N : Site L → ℝ := fun x => ∑ i, (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2
    with hN
  have hN0 : ∀ x, 0 ≤ N x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hX : ∀ i j, (T * diagonal (variation_act v) * T) i j =
      ∑ y, T i (Sum.inl y) * v y * T (Sum.inl y) j := fun i j => by
    rw [var_mdm, Fintype.sum_sum_type]
    simp [variation_act]
  have h2 : ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 *
      (starRingEnd ℂ (T i j) * (T * diagonal (variation_act v) * T) i j).re =
      ∑ y, (v y * ∑ i, ∑ j, ((((f (twoSite i) - f y) - (f (twoSite j) - f y)) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (T i j) * (T i (Sum.inl y) * T (Sum.inl y) j))).re := by
    have r : ∀ y, (v y * ∑ i, ∑ j, ((((f (twoSite i) - f y) - (f (twoSite j) - f y)) ^ 2 : ℝ) :
        ℂ) * (starRingEnd ℂ (T i j) * (T i (Sum.inl y) * T (Sum.inl y) j))).re =
        ∑ i, ∑ j, ((((f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (T i j) * (T i (Sum.inl y) * v y * T (Sum.inl y) j))).re := by
      intro y
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : f (twoSite i) - f y - (f (twoSite j) - f y) =
          f (twoSite i) - f (twoSite j) := by ring
      rw [e]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun y _ => r y, ← var_sum3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hX, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_ofReal_mul]
  have hθ : variation_imAct v = Sum.elim (fun x => (v x).im) 0 := rfl
  rw [hθ, var1_split T hsym, h2]
  have b1 : |∑ x, (v x).im * N x| ≤ ∑ x, ‖v x‖ * N x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (hN0 x)]
    gcongr
    exact Complex.abs_im_le_norm _
  have b2 : |∑ y, (v y * ∑ i, ∑ j, ((((f (twoSite i) - f y) - (f (twoSite j) - f y)) ^ 2 : ℝ) :
      ℂ) * (starRingEnd ℂ (T i j) * (T i (Sum.inl y) * T (Sum.inl y) j))).re| ≤
      ∑ x, ‖v x‖ * (4 * N x) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    gcongr
    exact var_inner_le T hsym hopt hcon (fun i => f (twoSite i) - f y) (Sum.inl y)
  have : ∑ x, ‖v x‖ * (4 * N x) = 4 * ∑ x, ‖v x‖ * N x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  calc |(∑ x, (v x).im * N x) + ∑ y, (v y * ∑ i, ∑ j, ((((f (twoSite i) - f y) -
        (f (twoSite j) - f y)) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (T i j) * (T i (Sum.inl y) * T (Sum.inl y) j))).re| ≤
      |∑ x, (v x).im * N x| + |∑ y, (v y * ∑ i, ∑ j, ((((f (twoSite i) - f y) -
        (f (twoSite j) - f y)) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (T i j) * (T i (Sum.inl y) * T (Sum.inl y) j))).re| := abs_add_le _ _
    _ ≤ 5 * ∑ x, ‖v x‖ * N x := by linarith

end Bounds


/-! ### The drift bound up to the second variations -/

/-- Weighted Cauchy–Schwarz: `(∑ab)² ≤ (∑wa²)(∑b²/w)` for `w > 0`. -/
private lemma var_wcs {ι : Type*} [Fintype ι] (w a b : ι → ℝ) (hw : ∀ x, 0 < w x) :
    (∑ x, a x * b x) ^ 2 ≤ (∑ x, w x * a x ^ 2) * ∑ x, b x ^ 2 / w x := by
  have e : ∑ x, a x * b x = ∑ x, (Real.sqrt (w x) * a x) * (b x / Real.sqrt (w x)) :=
    Finset.sum_congr rfl fun x _ => by
      have := (Real.sqrt_pos.2 (hw x)).ne'
      field_simp
  have e1 : ∀ x, (Real.sqrt (w x) * a x) ^ 2 = w x * a x ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (hw x).le]
  have e2 : ∀ x, (b x / Real.sqrt (w x)) ^ 2 = b x ^ 2 / w x := fun x => by
    rw [div_pow, Real.sq_sqrt (hw x).le]
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  simp only [e1, e2]

/-- `ρ⁴ ≤ 1 + ρ^k` for `ρ ≥ 0`, `k ≥ 4`. -/
private lemma var_rho4 (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) (hk : 4 ≤ k) : ρ ^ 4 ≤ 1 + ρ ^ k := by
  rcases le_total ρ 1 with h | h
  · have : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ h
    have : 0 ≤ ρ ^ k := pow_nonneg hρ k
    linarith
  · have : ρ ^ 4 ≤ ρ ^ k := pow_le_pow_right₀ h hk
    linarith

/-- (40.14) [ct:variation] with the negative square and the estimate of `D_v𝓔` (§40.6, by
(40.10) [ct:drift] and (40.12) [ct:joint]): the drift of `𝓔_f` is at most `C_*V(1 + J)`,
`V = L²`, plus the second variations `∑_k(½D²_{z_k}𝓔 − ½D²_{−Z_k}𝓔)`, `z_k = −ξ_k`. -/
theorem variation_reduce (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      CtRegTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s ≤
          Cst * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) +
          ∑ j, (variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) (-(ctSt Y E δ γ v₀ a s Z).ξ j) f -
            variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z)) (-(ctSt Y E δ γ v₀ a s Z).Zdir j) f) := by
  obtain ⟨C1, hC1, hD⟩ := ct_drift q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨C2, hC2, hJ⟩ := ct_joint q k n C₀ Cn κm κp hq hk hn hC hκ
  refine ⟨5 * (C1 * Real.sqrt C2), by positivity, ?_⟩
  intro L _ Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  rw [variation_decomp Y E δ γ v₀ a hY hδ hγ ha f Z s]
  obtain ⟨-, -, hv3, -, -, -⟩ := hD L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT
    hG hL
  have hJ' := hJ L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT hG hL
  obtain ⟨hTs, hIm, -, hcon, hcol⟩ := ct_full Y E δ γ s (v₀ + Y⁻¹ • Z) a hY hδ hγ ha
  set d := ctSt Y E δ γ v₀ a s Z with hd
  set T := ctTwo Y δ a d with hTdef
  obtain ⟨-, -, hy, -, -, -⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)
  have hy' : ∀ x, 0 < d.y x := hy
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hh0 : 0 < d.h := by simp only [RespData.h]; positivity
  have hmh : d.m * d.h = d.β := by
    simp only [RespData.h]
    field_simp
  have hsym : ∀ i j, T i j = T j i := fun i j => by
    have h := congrFun (congrFun hTs j) i
    rw [Matrix.transpose_apply] at h
    exact h
  have hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ) := by
    intro i j
    have := congrFun (congrFun hIm i) j
    simp only [of_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def] at this
    exact this.symm
  have hcon' : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := hcon
  have hcol' : ∀ x, ∑ i, ‖T i (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2 := hcol
  have hc : ∀ x, 0 < d.β * d.y x ^ 2 := fun x => by have := hy' x; positivity
  -- the negative square
  have hNS : variation_negSq T (fun j => -d.Zdir j) f ≤ 0 := by
    refine variation_negSq_nonpos T hsym _ hc hcol' _
      (fun j => -(((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ))) ?_ ?_ f
    · intro j x
      change -(d.Zdir j x) = _
      unfold RespData.Zdir
      split_ifs <;> simp
    · intro j
      have hmass : 0 < d.m * d.mass j := by
        simp only [RespData.mass]; have := hy' j; positivity
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
        Real.sq_sqrt hmass.le]
      simp only [RespData.mass]
      rw [← hmh]
      have := (hy' j).ne'
      field_simp
  -- the first variation along `v`
  set N : Site L → ℝ := fun x => ∑ i, (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2
    with hN
  have hDv := variation_var1_drift_le T hsym hopt hcon' d.v f
  set Hs : Site L → ℝ := fun x => ctHsq k d T x with hHs
  have hN2 : ∀ x, N x ^ 2 ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x / d.h ^ 2 := by
    intro x
    set ρ : Site L ⊕ Site L → ℝ := fun i => d.rho (twoSite i) x with hρ
    have hρ0 : ∀ i, 0 ≤ ρ i := fun i => by
      simp only [hρ, RespData.rho]; positivity
    have hle : N x ≤ (∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) / d.h := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : (f (twoSite i) - f x) ^ 2 ≤ ρ i ^ 2 / d.h := by
        have := hf (twoSite i) x
        have h2 : (f (twoSite i) - f x) ^ 2 ≤ (torusDist (twoSite i) x : ℝ) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h3 : ρ i ^ 2 / d.h = (torusDist (twoSite i) x : ℝ) ^ 2 := by
          simp only [hρ, RespData.rho]
          rw [mul_pow, Real.sq_sqrt hh0.le]
          field_simp
        rw [h3]
        exact h2
      calc (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 ≤
          ρ i ^ 2 / d.h * ‖T i (Sum.inl x)‖ ^ 2 := by gcongr
        _ = ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 / d.h := by ring
    have hN0 : 0 ≤ N x := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hM : (∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) ^ 2 ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖T i (Sum.inl x)‖)
        (fun i => ρ i ^ 2 * ‖T i (Sum.inl x)‖)
      have e1 : ∑ i, ‖T i (Sum.inl x)‖ * (ρ i ^ 2 * ‖T i (Sum.inl x)‖) =
          ∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 := Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, (ρ i ^ 2 * ‖T i (Sum.inl x)‖) ^ 2 ≤
          ∑ i, (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [mul_pow, ← pow_mul]
          gcongr
          exact var_rho4 _ (hρ0 i) k (by omega)
      have e3 : ∑ i, (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 =
          (d.β * d.y x ^ 2) * Hs x := by
        simp only [hHs, ctHsq, add_mul, one_mul, Finset.sum_add_distrib, hcol' x]
        have := (hy' x).ne'
        field_simp
      rw [e1, hcol' x] at hcs
      calc _ ≤ _ := hcs
        _ ≤ (d.β * d.y x ^ 2) * ∑ i, (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left e2 (hc x).le
        _ = _ := by rw [e3]; ring
    calc N x ^ 2 ≤ ((∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) / d.h) ^ 2 :=
          pow_le_pow_left₀ hN0 hle 2
      _ = (∑ i, ρ i ^ 2 * ‖T i (Sum.inl x)‖ ^ 2) ^ 2 / d.h ^ 2 := by rw [div_pow]
      _ ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x / d.h ^ 2 := by gcongr
  -- the weighted sums
  set P := ∑ x, d.mass x * ‖d.v x‖ ^ 2 with hP
  set Q := ∑ x, d.β * d.y x ^ 2 * Hs x with hQ
  set J := ctJ k d T with hJdef
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    simp only [RespData.mass]; have := hy' x; positivity
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun x _ => mul_nonneg (hmass x).le (sq_nonneg _)
  have hJ0 : 0 ≤ J := by
    simp only [hJdef, ctJ]
    refine div_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (pow_nonneg ?_ _) (sq_nonneg _)) (by positivity)
    simp only [RespData.rho]; positivity
  have hv3' : Real.sqrt P ≤ C1 * Real.sqrt (d.h * (L : ℝ) ^ 2) / d.m := hv3
  have hPle : P ≤ C1 ^ 2 * (d.h * (L : ℝ) ^ 2) / d.m ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv3' 2
    rw [Real.sq_sqrt hP0, div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hR0 : 0 ≤ ∑ b, ∑ x, (1 + d.rho b x) ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg (by
      simp only [RespData.rho]; positivity) _) (sq_nonneg _)
  have hJ'' : Q + ∑ b, ∑ x, (1 + d.rho b x) ^ k * ‖T (Sum.inr b) (Sum.inl x)‖ ^ 2 ≤
      C2 * d.β * (L : ℝ) ^ 2 * (1 + J) := hJ'
  have hQle : Q ≤ C2 * d.β * (L : ℝ) ^ 2 * (1 + J) := by linarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (by
    simp only [hHs, ctHsq]
    have : 0 ≤ (d.β * d.y x ^ 2)⁻¹ * ∑ i, d.rho (twoSite i) x ^ k * ‖T i (Sum.inl x)‖ ^ 2 :=
      mul_nonneg (inv_nonneg.2 (hc x).le) (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg
        (by simp only [RespData.rho]; positivity) _) (sq_nonneg _))
    linarith)
  have hNm : ∑ x, N x ^ 2 / d.mass x ≤ d.β / d.h ^ 3 * Q := by
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := hmass x
    calc N x ^ 2 / d.mass x ≤ (d.β * d.y x ^ 2) ^ 2 * Hs x / d.h ^ 2 / d.mass x := by
          gcongr
          exact hN2 x
      _ = d.β / d.h ^ 3 * (d.β * d.y x ^ 2 * Hs x) := by
          simp only [RespData.mass]
          have := (hy' x).ne'
          field_simp
  set X := ∑ x, ‖d.v x‖ * N x with hX
  have hN0 : ∀ x, 0 ≤ N x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (hN0 x)
  have hX2 : X ^ 2 ≤ (C1 * Real.sqrt C2 * (L : ℝ) ^ 2 * (1 + J)) ^ 2 := by
    have h1 := var_wcs d.mass (fun x => ‖d.v x‖) N hmass
    have h2 : P * ∑ x, N x ^ 2 / d.mass x ≤
        (C1 ^ 2 * (d.h * (L : ℝ) ^ 2) / d.m ^ 2) * (d.β / d.h ^ 3 * (C2 * d.β * (L : ℝ) ^ 2 *
          (1 + J))) := by
      refine mul_le_mul hPle (hNm.trans ?_) (Finset.sum_nonneg fun x _ =>
        div_nonneg (sq_nonneg _) (hmass x).le) (by positivity)
      exact mul_le_mul_of_nonneg_left hQle (by positivity)
    have h3 : (C1 ^ 2 * (d.h * (L : ℝ) ^ 2) / d.m ^ 2) * (d.β / d.h ^ 3 * (C2 * d.β *
        (L : ℝ) ^ 2 * (1 + J))) = C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) := by
      rw [← hmh]
      field_simp
    have h4 : C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) ≤
        (C1 * Real.sqrt C2 * (L : ℝ) ^ 2 * (1 + J)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC2.le]
      have : (1 + J) ≤ (1 + J) ^ 2 := by nlinarith
      have : 0 ≤ C1 ^ 2 * C2 * (L : ℝ) ^ 4 := by positivity
      calc C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) ≤ C1 ^ 2 * C2 * (L : ℝ) ^ 4 * (1 + J) ^ 2 := by
            gcongr
        _ = _ := by ring
    calc X ^ 2 ≤ P * ∑ x, N x ^ 2 / d.mass x := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := h4
  have hXle : X ≤ C1 * Real.sqrt C2 * (L : ℝ) ^ 2 * (1 + J) :=
    (pow_le_pow_iff_left₀ hX0 (by positivity) two_ne_zero).1 hX2
  have hDv' := le_abs_self (variation_var1 T (T * diagonal (variation_act d.v) * T) (variation_imAct d.v) f)
  nlinarith

end Anderson2D.Native
