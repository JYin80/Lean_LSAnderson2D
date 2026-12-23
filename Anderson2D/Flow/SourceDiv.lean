module

public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.CommOps
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Division by the source functionals

The normalized source variables `N_j/B`, `F_j/B²` and `A_j/B_{η,ξ}` of §9.1.10: the Ward
identity `N₀ = R`, the generator of a ratio, the regularizer, and the normalized drift bounds
obtained from (9.14), (9.15) and (9.16).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- The regularizer share `ρ = κ‖ξ‖₂²/B_s(ξ)` of the source functional. -/
def srcRho (d : RespData l) (κ : ℝ) (ξ : Site l → ℂ) : ℝ := κ * (∑ a, ‖ξ a‖ ^ 2) / srcB d κ ξ

open Filter Topology

/-! ### Calculus of `gen` and `noiseCoef` -/

section Calc

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `Z`-slice of a `C²` function of the state is `C²`. -/
private theorem sdiv_sliceZ {F : (Site l → ℝ) × ℝ → V} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The `s`-slice of a `C²` function of the state is differentiable. -/
private theorem sdiv_sliceS {F : (Site l → ℝ) × ℝ → V} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

end Calc

/-- The noise coefficients and the generator depend only on the germ at the state. -/
private theorem sdiv_congr {γ : ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) :
    (∀ j, noiseCoef γ F p j = noiseCoef γ G p j) ∧ gen γ F p = gen γ G p := by
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) :=
    ((continuous_id.prodMk continuous_const).tendsto' p.1 p (by simp)).eventually h
  have hs : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) :=
    ((continuous_const.prodMk continuous_id).tendsto' p.2 p (by simp)).eventually h
  refine ⟨fun j => by simp only [noiseCoef, hZ.fderiv_eq], ?_⟩
  simp only [gen, hs.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The noise coefficients and the generator are additive. -/
private theorem sdiv_add {γ : ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j) ∧
      gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  have hFZ := sdiv_sliceZ hF
  have hGZ := sdiv_sliceZ hG
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [fderiv_fun_add (hFZ.differentiableAt (by norm_num)) (hGZ.differentiableAt (by norm_num))]
    rw [add_apply]
    ring
  · simp only [gen]
    rw [deriv_fun_add (sdiv_sliceS hF) (sdiv_sliceS hG)]
    have h2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) + G (Z, p.2)) p.1
        (fun _ => Pi.single j 1) =
        iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) +
          iteratedFDeriv ℝ 2 (fun Z => G (Z, p.2)) p.1 (fun _ => Pi.single j 1) := fun j => by
      rw [show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + fun Z => G (Z, p.2)
        from rfl, iteratedFDeriv_add_apply hFZ hGZ]
      rfl
    simp only [h2, Finset.sum_add_distrib]
    ring

/-- A function of `s` alone has no noise, and its generator is its derivative. -/
private theorem sdiv_sfun (γ : ℝ) (f : ℝ → ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ i, noiseCoef γ (fun p' => f p'.2) p i = 0) ∧ gen γ (fun p' => f p'.2) p = deriv f p.2 := by
  refine ⟨fun i => by simp [noiseCoef], ?_⟩
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The chain rule for a real function `f` of a real `C²` functional `B`:
`n_i f(B) = f'(B) n_iB` and `𝓛f(B) = f'(B)𝓛B + (f''(B)/2)∑_i(n_iB)²`. -/
private theorem sdiv_comp1 {γ : ℝ} (hγ : 0 < γ) {B : (Site l → ℝ) × ℝ → ℝ}
    {p : (Site l → ℝ) × ℝ} (hB : ContDiffAt ℝ 2 B p) {f f' : ℝ → ℝ} {f2 : ℝ}
    (hf : ContDiffAt ℝ 2 f (B p)) (hf1 : ∀ᶠ t in 𝓝 (B p), HasDerivAt f (f' t) t)
    (hf2 : HasDerivAt f' f2 (B p)) :
    (∀ i, noiseCoef γ (fun p' => ((f (B p') : ℝ) : ℂ)) p i =
      ((f' (B p) : ℝ) : ℂ) * noiseCoef γ (fun p' => ((B p' : ℝ) : ℂ)) p i) ∧
    gen γ (fun p' => ((f (B p') : ℝ) : ℂ)) p =
      ((f' (B p) : ℝ) : ℂ) * gen γ (fun p' => ((B p' : ℝ) : ℂ)) p +
        ((f2 / 2 : ℝ) : ℂ) * ∑ i, noiseCoef γ (fun p' => ((B p' : ℝ) : ℂ)) p i ^ 2 := by
  set π0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  set L : (Fin 1 → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp π0
  set Φ : (Fin 1 → ℝ) → ℂ := fun x => ((f (x 0) : ℝ) : ℂ) with hΦdef
  have hD : ∀ x : Fin 1 → ℝ, HasDerivAt f (f' (x 0)) (x 0) → HasFDerivAt Φ (f' (x 0) • L) x := by
    intro x h
    have h1 : HasFDerivAt (fun t : ℝ => ((f t : ℝ) : ℂ))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (((f' (x 0) : ℝ) : ℂ))) (x 0) :=
      (hasDerivAt_iff_hasFDerivAt).1 h.ofReal_comp
    have h2 := h1.comp x π0.hasFDerivAt
    have e : f' (x 0) • L = ((1 : ℝ →L[ℝ] ℝ).smulRight (((f' (x 0) : ℝ) : ℂ))).comp π0 := by
      ext v
      simp [L, π0, mul_comm]
    rw [e]
    exact h2
  have hX : (fun i : Fin 1 => (fun _ : Fin 1 => B) i p) 0 = B p := rfl
  have hev : ∀ᶠ y in 𝓝 (fun _ : Fin 1 => B p), HasFDerivAt Φ (f' (y 0) • L) y := by
    have hc : Filter.Tendsto (fun y : Fin 1 → ℝ => y 0) (𝓝 (fun _ : Fin 1 => B p)) (𝓝 (B p)) :=
      (continuous_apply 0).tendsto' _ _ rfl
    exact (hc.eventually hf1).mono fun y hy => hD y hy
  have hfd : fderiv ℝ Φ =ᶠ[𝓝 (fun _ : Fin 1 => B p)] fun y => f' (y 0) • L :=
    hev.mono fun y hy => hy.fderiv
  have hd2 : HasFDerivAt (fun y : Fin 1 → ℝ => f' (y 0) • L) ((f2 • π0).smulRight L)
      (fun _ : Fin 1 => B p) :=
    (hf2.comp_hasFDerivAt (fun _ : Fin 1 => B p) π0.hasFDerivAt).smul_const L
  have hΦ1 : fderiv ℝ Φ (fun _ : Fin 1 => B p) (Pi.single 0 1) = ((f' (B p) : ℝ) : ℂ) := by
    rw [hfd.eq_of_nhds]
    simp [L, π0]
  have hΦ2 : iteratedFDeriv ℝ 2 Φ (fun _ : Fin 1 => B p) ![Pi.single 0 1, Pi.single 0 1] =
      ((f2 : ℝ) : ℂ) := by
    rw [iteratedFDeriv_two_apply, hfd.fderiv_eq, hd2.fderiv]
    simp [L, π0]
  have hΦc : ContDiffAt ℝ 2 Φ (fun i : Fin 1 => (fun _ : Fin 1 => B) i p) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (fun _ : Fin 1 => B p)
      (ContDiffAt.comp (g := f) (f := π0) (fun _ : Fin 1 => B p) hf π0.contDiff.contDiffAt)
  have hN := noiseCoef_comp γ (fun _ : Fin 1 => B) Φ p (fun _ => (sdiv_sliceZ hB).differentiableAt
    (by norm_num)) (hΦc.differentiableAt (by norm_num))
  have hG := gen_comp hγ (fun _ : Fin 1 => B) Φ p (fun _ => sdiv_sliceZ hB)
    (fun _ => sdiv_sliceS hB)
    hΦc
  refine ⟨fun i => ?_, ?_⟩
  · rw [hN i, Fin.sum_univ_one]
    change fderiv ℝ Φ (fun _ : Fin 1 => B p) (Pi.single 0 1) * _ = _
    rw [hΦ1]
  · rw [hG, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    change fderiv ℝ Φ (fun _ : Fin 1 => B p) (Pi.single 0 1) * _ +
      (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 Φ (fun _ : Fin 1 => B p)
        ![Pi.single 0 1, Pi.single 0 1] * _) = _
    rw [hΦ1, hΦ2]
    simp only [sq]
    push_cast
    ring

/-! ### The Ward identity -/

/-- `Im(v*Pv) = −β∑_x Im ν_x|v_x|²` for the pencil `P = H − E − β diag ν` of a Hermitian `H`. -/
private theorem sdiv_pencil_im {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) (E β : ℝ)
    (ν v : Site l → ℂ) :
    (star v ⬝ᵥ (fieldPencil H E β ν *ᵥ v)).im = -(β * ∑ x, (ν x).im * ‖v x‖ ^ 2) := by
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.1 (hH.star_dotProduct_mulVec_comm v v)
  have e1 : fieldPencil H E β ν *ᵥ v = H *ᵥ v - (E : ℂ) • v - (β : ℂ) • fun x => ν x * v x := by
    ext x
    simp [fieldPencil, sub_mulVec, smul_mulVec, mulVec_diagonal]
  have e2 : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  have e3 : (star v ⬝ᵥ fun x => ν x * v x).im = ∑ x, (ν x).im * ‖v x‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show star (v x) * (ν x * v x) = ν x * (star (v x) * v x) by ring, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, mul_comm, Complex.im_ofReal_mul, mul_comm]
  rw [e1, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp only [Complex.sub_im, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h0,
    e2, e3]
  ring

/-- `(x*Ay)‾ = y*Aᴴx`. -/
private theorem sdiv_star_form (A : Matrix (Site l) (Site l) ℂ) (x y : Site l → ℂ) :
    star (star x ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (Aᴴ *ᵥ x) := by
  rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]

/-- The Ward identity of §9.1.9: at a state of the domain, `N₀ = ‖z₀‖₂² = R_s(ξ)`
in both orientations and for every weight, `R_s(ξ) ≥ 0`, and `N₀/B ≤ 1` for `κ ≥ 0`. -/
theorem srcR_ward {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (w φ : Site l → ℝ)
    (rev : Bool) (ξ : Site l → ℂ) (κ : ℝ) (hκ : 0 ≤ κ) :
    sqSum (zj (stateData' H0 E γ (Z, s)) w 0 rev ξ) = srcR (stateData' H0 E γ (Z, s)) ξ ∧
      0 ≤ srcR (stateData' H0 E γ (Z, s)) ξ ∧
      normN (stateData' H0 E γ (Z, s)) κ φ 0 rev ξ ≤ 1 := by
  obtain ⟨hHerm, -, hm, hβ, hroot, hG⟩ := commOps_root hH hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  set P := fieldPencil (respHam' H0 Z) E d.β d.ν with hP
  have hU : IsUnit P.det := hroot.1
  have hPG : P * d.G = 1 := by rw [hG]; exact Matrix.mul_nonsing_inv P hU
  have hGP : d.G * P = 1 := by rw [hG]; exact Matrix.nonsing_inv_mul P hU
  have hy : ∀ x, 0 < d.y x := hroot.2.2
  have hh : 0 < d.h := div_pos hβ hm
  -- the Ward identity in both orientations
  have hW1 : (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = d.β * ∑ x, d.y x * ‖(d.G *ᵥ ξ) x‖ ^ 2 := by
    set v := d.G *ᵥ ξ with hv
    have hξ : P *ᵥ v = ξ := by rw [hv, mulVec_mulVec, hPG, one_mulVec]
    rw [star_dotProduct, ← hξ, Complex.star_def, Complex.conj_im,
      sdiv_pencil_im hHerm E d.β d.ν v, neg_neg]
    rfl
  have hW2 : (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = d.β * ∑ x, d.y x * ‖(d.Gᴴ *ᵥ ξ) x‖ ^ 2 := by
    set u := d.Gᴴ *ᵥ ξ with hu
    have hξ : Pᴴ *ᵥ u = ξ := by
      rw [hu, mulVec_mulVec, ← conjTranspose_mul, hGP, conjTranspose_one, one_mulVec]
    have e : star ξ ⬝ᵥ (d.G *ᵥ ξ) = star u ⬝ᵥ ξ := by
      rw [dotProduct_mulVec, hu, star_mulVec, conjTranspose_conjTranspose]
    rw [e, ← hξ, ← sdiv_star_form, Complex.star_def, Complex.conj_im,
      sdiv_pencil_im hHerm E d.β d.ν u, neg_neg]
    rfl
  have hR : srcR d ξ = d.m * (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im := by
    unfold srcR gPr
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.im_ofReal_mul]
  have hR0 : 0 ≤ srcR d ξ := by
    rw [hR, hW1]
    exact mul_nonneg hm.le (mul_nonneg hβ.le (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hy x).le (sq_nonneg _)))
  have hhm : d.h * d.m ^ 2 = d.β * d.m := by
    change d.β / d.m * d.m ^ 2 = _
    field_simp
  have hterm : ∀ (M : Matrix (Site l) (Site l) ℂ) (x : Site l),
      ‖((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * ((((d.m : ℝ) : ℂ) • M) *ᵥ ξ) x‖ ^ 2 =
        d.h * d.m ^ 2 * (d.y x * ‖(M *ᵥ ξ) x‖ ^ 2) := fun M x => by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hm, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hh (hy x)).le]
    ring
  have hN : ∀ w' : Site l → ℝ, sqSum (zj d w' 0 rev ξ) = srcR d ξ := fun w' => by
    unfold sqSum zj
    have hgj : gj d w' 0 rev = if rev then (gPr d)ᴴ else gPr d := rfl
    rw [hgj, hR]
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, gPr]
      simp only [hterm, ← Finset.mul_sum, hhm, hW1]
      ring
    · simp only [↓reduceIte, gPr, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      simp only [hterm, ← Finset.mul_sum, hhm, hW2]
      ring
  refine ⟨hN w, hR0, ?_⟩
  unfold normN
  rw [hN]
  have hS : 0 ≤ κ * ∑ a, ‖ξ a‖ ^ 2 := mul_nonneg hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact div_le_one_of_le₀ (by unfold srcB; linarith) (by unfold srcB; linarith)

/-! ### The ratio and the regularizer -/

/-- The product rule for `Y = X B^{−a}` of §9.1.10, at a point where `X` and `B`
are `C²` and `B > 0`: the noise `n_iY = n_iX/B^a − aX n_iB/B^{a+1}` and the generator
`𝓛Y = 𝓛X/B^a − aX𝓛B/B^{a+1} + (a(a+1)/2)X∑_i(n_iB)²/B^{a+2} − a∑_i n_iX n_iB/B^{a+1}`. -/
theorem srcDiv_ratio {γ : ℝ} (hγ : 0 < γ) (X B : (Site l → ℝ) × ℝ → ℝ) (a : ℝ)
    (p : (Site l → ℝ) × ℝ) (hX : ContDiffAt ℝ 2 X p) (hB : ContDiffAt ℝ 2 B p)
    (hBp : 0 < B p) :
    (∀ i, noiseCoef γ (fun p' => ((X p' / B p' ^ a : ℝ) : ℂ)) p i =
      noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i / ((B p ^ a : ℝ) : ℂ) -
        ((a * X p / B p ^ (a + 1) : ℝ) : ℂ) * noiseCoef γ (fun p' => ((B p' : ℝ) : ℂ)) p i) ∧
    gen γ (fun p' => ((X p' / B p' ^ a : ℝ) : ℂ)) p =
      gen γ (fun p' => ((X p' : ℝ) : ℂ)) p / ((B p ^ a : ℝ) : ℂ) -
        ((a * X p / B p ^ (a + 1) : ℝ) : ℂ) * gen γ (fun p' => ((B p' : ℝ) : ℂ)) p +
        ((a * (a + 1) / 2 * X p / B p ^ (a + 2) : ℝ) : ℂ) *
          (∑ i, noiseCoef γ (fun p' => ((B p' : ℝ) : ℂ)) p i ^ 2) -
        ((a / B p ^ (a + 1) : ℝ) : ℂ) *
          ∑ i, noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i *
            noiseCoef γ (fun p' => ((B p' : ℝ) : ℂ)) p i := by
  have hf : ContDiffAt ℝ 2 (fun t : ℝ => t ^ (-a)) (B p) :=
    Real.contDiffAt_rpow_const_of_ne hBp.ne'
  have hf1 : ∀ᶠ t in 𝓝 (B p), HasDerivAt (fun t : ℝ => t ^ (-a)) ((-a) * t ^ (-a - 1)) t :=
    (lt_mem_nhds hBp).mono fun t ht => Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hf2 : HasDerivAt (fun t : ℝ => (-a) * t ^ (-a - 1))
      ((-a) * ((-a - 1) * B p ^ (-a - 1 - 1))) (B p) :=
    (Real.hasDerivAt_rpow_const (Or.inl hBp.ne')).const_mul (-a)
  obtain ⟨hWn, hWg⟩ := sdiv_comp1 hγ hB hf hf1 hf2
  have hWc : ContDiffAt ℝ 2 (fun p' => ((B p' ^ (-a) : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (hB.rpow_const_of_ne hBp.ne')
  have hXc : ContDiffAt ℝ 2 (fun p' => ((X p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hX
  have P := gen_prod_rule hγ hXc hWc
  have hev : (fun p' => ((X p' / B p' ^ a : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun p' => ((X p' : ℝ) : ℂ) * ((B p' ^ (-a) : ℝ) : ℂ) := by
    filter_upwards [hB.continuousAt.eventually (lt_mem_nhds hBp)] with p' hp'
    rw [Real.rpow_neg hp'.le, ← Complex.ofReal_mul, div_eq_mul_inv]
  have Cg := sdiv_congr (γ := γ) hev
  have hu : 0 < B p ^ a := Real.rpow_pos_of_pos hBp a
  have e0 : B p ^ (-a) = (B p ^ a)⁻¹ := Real.rpow_neg hBp.le a
  have e1 : B p ^ (-a - 1) = (B p ^ a * B p)⁻¹ := by
    rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg hBp.le, Real.rpow_add_one hBp.ne']
  have e2 : B p ^ (-a - 1 - 1) = (B p ^ a * B p ^ 2)⁻¹ := by
    rw [show -a - 1 - 1 = -(a + 2) by ring, Real.rpow_neg hBp.le, Real.rpow_add hBp,
      Real.rpow_two]
  have e3 : B p ^ (a + 1) = B p ^ a * B p := Real.rpow_add_one hBp.ne' a
  have e4 : B p ^ (a + 2) = B p ^ a * B p ^ 2 := by rw [Real.rpow_add hBp, Real.rpow_two]
  have hu' : ((B p ^ a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  have hb' : ((B p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hBp.ne'
  refine ⟨fun i => ?_, ?_⟩
  · rw [Cg.1 i, P.1 i, hWn i, e0, e1, e3]
    push_cast
    field_simp
    ring
  · rw [Cg.2, P.2, hWg]
    simp only [hWn]
    have hs : ∀ c : ℂ, ∑ i, noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i *
        (c * noiseCoef γ (fun p' => ((B p' : ℝ) : ℂ)) p i) =
        c * ∑ i, noiseCoef γ (fun p' => ((X p' : ℝ) : ℂ)) p i *
          noiseCoef γ (fun p' => ((B p' : ℝ) : ℂ)) p i := fun c => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, e0, e1, e2, e3, e4]
    push_cast
    field_simp
    ring

/-- The regularizer of §9.1.10: `B_s = R_s + κ_s‖ξ‖₂²` with `κ_s` of §9.1.7
[sc-A17-7] has the noise of `R_s` and the generator `𝓛R_s − κ_s‖ξ‖₂²/100`. -/
theorem srcDiv_reg (H0 : Matrix (Site l) (Site l) ℂ) (E γ Cκ sr : ℝ) (ξ : Site l → ℂ)
    (p : (Site l → ℝ) × ℝ)
    (hR : ContDiffAt ℝ 2 (fun p' => srcR (stateData' H0 E γ p') ξ) p) :
    (∀ i, noiseCoef γ
        (fun p' => ((srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) ξ : ℝ) : ℂ)) p i =
      noiseCoef γ (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) p i) ∧
    gen γ (fun p' => ((srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) ξ : ℝ) : ℂ)) p =
      gen γ (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) p -
        ((kappaReg Cκ sr p.2 * (∑ a, ‖ξ a‖ ^ 2) / 100 : ℝ) : ℂ) := by
  set S := ∑ a, ‖ξ a‖ ^ 2 with hS
  have hRc : ContDiffAt ℝ 2 (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hR
  set k : ℝ → ℂ := fun t => ((kappaReg Cκ sr t * S : ℝ) : ℂ) with hk
  have hkc : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => k p'.2) p := by
    have h : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => kappaReg Cκ sr p'.2 * S) := by
      unfold kappaReg
      fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h).contDiffAt
  have hkd : HasDerivAt k (((-(kappaReg Cκ sr p.2 * S / 100)) : ℝ) : ℂ) p.2 := by
    have h1 : HasDerivAt (fun t : ℝ => -(t - sr) / 100) (-1 / 100) p.2 := by
      have := ((hasDerivAt_id p.2).sub_const sr).neg.div_const 100
      simpa using this
    have h2 := (((Real.hasDerivAt_exp _).comp p.2 h1).const_mul
      (Real.exp (Cκ * (1 + sr)))).mul_const S
    have h3 := h2.ofReal_comp
    convert h3 using 1
    · rfl
    · unfold kappaReg
      push_cast
      ring
  have hfun : (fun p' => ((srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) ξ : ℝ) : ℂ)) =
      fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ) + k p'.2 := by
    funext p'
    simp only [srcB, hk, Complex.ofReal_add, hS]
  have A := sdiv_add (γ := γ) hRc hkc
  have Sf := sdiv_sfun γ k p
  rw [hfun]
  refine ⟨fun i => by rw [A.1 i, Sf.1 i, add_zero], ?_⟩
  rw [A.2, Sf.2, hkd.deriv]
  push_cast
  ring

/-! ### Smoothness along the states and the source functional -/

section Smooth

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}

/-- `|F|²` is `C²` where the complex function `F` is. -/
private theorem sdiv_normSq {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun p' => ‖F p'‖ ^ 2) p := by
  have hr := Complex.reCLM.contDiff.contDiffAt.comp p hF
  have hi := Complex.imCLM.contDiff.contDiffAt.comp p hF
  refine ((hr.mul hr).add (hi.mul hi)).congr_of_eventuallyEq (Eventually.of_forall fun p' => ?_)
  simp [Complex.sq_norm, Complex.normSq_apply]

/-- The domain is a neighbourhood of each of its states. -/
private theorem sdiv_nhds (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) : ∀ᶠ p' in 𝓝 p, p' ∈ rootDomain' H0 E γ :=
  ((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1.mem_nhds hp

/-- At a state of the domain, `h > 0` and `y > 0`. -/
private theorem sdiv_pos (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).h ∧ ∀ x, 0 < (stateData' H0 E γ p).y x := by
  obtain ⟨Z, s⟩ := p
  obtain ⟨-, -, hm, hβ, hroot, -⟩ := commOps_root hH hγ hp
  exact ⟨div_pos hβ hm, hroot.2.2⟩

/-- `h = γe^{−s}/(1/γ)` is smooth. -/
private theorem sdiv_h_smooth (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').h) p := by
  change ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) p
  unfold remVar
  fun_prop

/-- `y_x` is `C²` at a state of the domain. -/
private theorem sdiv_y_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (x : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').y x) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have h : ContDiffAt ℝ 2 (rootField' H0 E γ) p :=
    ((hs p hp).contDiffAt (ho.mem_nhds hp)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  exact Complex.imCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.1 h x)

/-- `N_j = h∑_x y_x|(G'_jξ)_x|²` is `C²` along the states at a state of the domain. -/
private theorem sdiv_N_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => sqSum (zj (stateData' H0 E γ p')
      (lipW (stateData' H0 E γ p') φ) j rev ξ)) p := by
  have hc : ContDiffAt ℝ 2 (fun p' => ∑ x, (stateData' H0 E γ p').h *
      (stateData' H0 E γ p').y x * ‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2) p :=
    ContDiffAt.sum fun x _ => ((sdiv_h_smooth p).mul (sdiv_y_smooth hH hγ hp x)).mul
      (sdiv_normSq (sgen_gEnt_smooth hH hγ hp φ j rev ξ x))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [sdiv_nhds hH hγ hp] with p' hp'
  obtain ⟨hh, hy⟩ := sdiv_pos hH hγ hp'
  unfold sqSum zj
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (mul_pos hh (hy x)).le]
  rfl

/-- `F_j = h∑_x|(G'_jξ)_x|⁴` is `C²` along the states at a state of the domain. -/
private theorem sdiv_F_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => wNorm 4 (stateData' H0 E γ p').mass
      (zj (stateData' H0 E γ p') (lipW (stateData' H0 E γ p') φ) j rev ξ) ^ 4) p := by
  have hg := sgen_gEnt_smooth hH hγ hp φ j rev ξ
  have hc : ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').h *
      ∑ x, ‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2 * ‖gEnt H0 E γ φ j rev ξ x p'‖ ^ 2) p :=
    (sdiv_h_smooth p).mul (ContDiffAt.sum fun x _ => (sdiv_normSq (hg x)).mul (sdiv_normSq (hg x)))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [sdiv_nhds hH hγ hp] with p' hp'
  obtain ⟨hh, hy⟩ := sdiv_pos hH hγ hp'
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

/-- `R_s(v)` is `C²` along the states at a state of the domain. -/
private theorem sdiv_R_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (v : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => srcR (stateData' H0 E γ p') v) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (ContDiffAt.sum fun x _ =>
    contDiffAt_const.mul (sgen_gEnt_smooth hH hγ hp 0 0 false v x))

/-- Both components of `A_j = η*G'_jξ` are `C²` along the states at a state of the domain. -/
private theorem sdiv_A_smooth (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (η ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => (star η ⬝ᵥ (gj (stateData' H0 E γ p')
      (lipW (stateData' H0 E γ p') φ) j rev *ᵥ ξ)).re) p ∧
    ContDiffAt ℝ 2 (fun p' => (star η ⬝ᵥ (gj (stateData' H0 E γ p')
      (lipW (stateData' H0 E γ p') φ) j rev *ᵥ ξ)).im) p := by
  have hs : ContDiffAt ℝ 2 (fun p' => ∑ x, star (η x) * gEnt H0 E γ φ j rev ξ x p') p :=
    ContDiffAt.sum fun x _ => contDiffAt_const.mul (sgen_gEnt_smooth hH hγ hp φ j rev ξ x)
  exact ⟨Complex.reCLM.contDiff.contDiffAt.comp p hs, Complex.imCLM.contDiff.contDiffAt.comp p hs⟩

/-- The source functional `B_s(v)` with `κ = κ_s` at a state of the domain, `v ≠ 0`: it is `C²`
along the states, `0 < κ_s‖v‖² ≤ B_s(v)`, its drift is `𝓛R_s(v) − κ_s‖v‖²/100`, its noise is
that of `R_s(v)`, and the bracket of `R_s(v)` is the sum of its squared noise. -/
private theorem sdiv_B (hH : RealSym H0) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ}
    (hp : (Z, s) ∈ rootDomain' H0 E γ) (Cκ sr : ℝ) {v : Site l → ℂ} (hv : v ≠ 0) :
    ContDiffAt ℝ 2 (fun p' => srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) v) (Z, s) ∧
    0 < kappaReg Cκ sr s * ∑ a, ‖v a‖ ^ 2 ∧
    kappaReg Cκ sr s * ∑ a, ‖v a‖ ^ 2 ≤ srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) v ∧
    (gen γ (fun p' => ((srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) v : ℝ) : ℂ))
        (Z, s)).re =
      genAt H0 E γ (fun d => srcR d v) Z s - kappaReg Cκ sr s * (∑ a, ‖v a‖ ^ 2) / 100 ∧
    (∀ i, noiseCoef γ (fun p' => ((srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) v : ℝ) : ℂ))
        (Z, s) i = noiseCoef γ (fun p' => ((srcR (stateData' H0 E γ p') v : ℝ) : ℂ)) (Z, s) i) ∧
    ∑ i, ‖noiseCoef γ (fun p' => ((srcR (stateData' H0 E γ p') v : ℝ) : ℂ)) (Z, s) i‖ ^ 2 =
      bracketAt H0 E γ (fun d => srcR d v) Z s := by
  have hRc := sdiv_R_smooth hH hγ hp v
  have reg := srcDiv_reg H0 E γ Cκ sr v (Z, s) hRc
  have hκ : 0 < kappaReg Cκ sr s := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hS : 0 < ∑ a, ‖v a‖ ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 ha) 2)
      (Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  have hR0 := (srcR_ward hH hγ hp 0 0 false v 0 le_rfl).2.1
  have hkc : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ =>
      kappaReg Cκ sr p'.2 * ∑ a, ‖v a‖ ^ 2) (Z, s) := by
    unfold kappaReg
    fun_prop
  refine ⟨hRc.add hkc, mul_pos hκ hS, by unfold srcB; linarith, ?_, reg.1,
    (bracketAt_eq_noise H0 E γ (fun d => srcR d v) Z s hH hγ hp).symm⟩
  rw [reg.2, Complex.sub_re, Complex.ofReal_re,
    (genAt_eq_gen H0 E γ (fun d => srcR d v) Z s hH hγ hp hRc).1]

end Smooth

/-! ### Elementary bounds on noise vectors -/

/-- `Re∑_i z_i² ≤ ∑_i |z_i|²`. -/
private theorem sdiv_re_sq {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    (∑ i, z i ^ 2).re ≤ ∑ i, ‖z i‖ ^ 2 := by
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (z i).im]

/-- `|Re∑_i z_iw_i| ≤ (∑_i|z_i|²/t + t∑_i|w_i|²)/2` for `t > 0`. -/
private theorem sdiv_cross {ι : Type*} [Fintype ι] (z w : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    |(∑ i, z i * w i).re| ≤ ((∑ i, ‖z i‖ ^ 2) / t + t * ∑ i, ‖w i‖ ^ 2) / 2 := by
  calc |(∑ i, z i * w i).re| ≤ ‖∑ i, z i * w i‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖z i‖ * ‖w i‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
    _ ≤ ∑ i, (‖z i‖ ^ 2 / t + t * ‖w i‖ ^ 2) / 2 := Finset.sum_le_sum fun i _ => by
        rw [show (‖z i‖ ^ 2 / t + t * ‖w i‖ ^ 2) / 2 =
          (‖z i‖ ^ 2 + t ^ 2 * ‖w i‖ ^ 2) / (2 * t) by field_simp,
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖z i‖ - t * ‖w i‖)]
    _ = ((∑ i, ‖z i‖ ^ 2) / t + t * ∑ i, ‖w i‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]

/-- `∑_i|u_i/b − cv_i|² ≤ 2∑_i|u_i|²/b² + 2c²∑_i|v_i|²` for `b > 0`. -/
private theorem sdiv_noise {ι : Type*} [Fintype ι] (u v : ι → ℂ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∑ i, ‖u i / (b : ℂ) - (c : ℂ) * v i‖ ^ 2 ≤
      2 * (∑ i, ‖u i‖ ^ 2) / b ^ 2 + 2 * c ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h : ∀ i, ‖u i / (b : ℂ) - (c : ℂ) * v i‖ ^ 2 ≤
      2 * ‖u i‖ ^ 2 / b ^ 2 + 2 * c ^ 2 * ‖v i‖ ^ 2 := fun i => by
    have h1 := norm_sub_le (u i / (b : ℂ)) ((c : ℂ) * v i)
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hb] at h1
    have h2 : (‖u i‖ / b + |c| * ‖v i‖) ^ 2 ≤ 2 * ‖u i‖ ^ 2 / b ^ 2 + 2 * c ^ 2 * ‖v i‖ ^ 2 := by
      have e1 : (‖u i‖ / b) ^ 2 = ‖u i‖ ^ 2 / b ^ 2 := div_pow _ _ _
      have e2 : (|c| * ‖v i‖) ^ 2 = c ^ 2 * ‖v i‖ ^ 2 := by rw [mul_pow, sq_abs]
      have key : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
        nlinarith [sq_nonneg (x - y)]
      calc _ ≤ 2 * (‖u i‖ / b) ^ 2 + 2 * (|c| * ‖v i‖) ^ 2 := key _ _
        _ = _ := by rw [e1, e2]; ring
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ### The normalized drift bounds -/

/-- For `0 < γ ≤ min(1, (K+1)^{−2})`: `0 < √γ`, `γ ≤ √γ` and `√γ(K + 1) ≤ 1`. -/
private theorem sdiv_gam {γ K : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ)
    (hγ0 : γ ≤ min 1 ((K + 1)⁻¹ ^ 2)) :
    0 < Real.sqrt γ ∧ γ ≤ Real.sqrt γ ∧ Real.sqrt γ * (K + 1) ≤ 1 := by
  have hr0 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hrr : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hr1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (hγ0.trans (min_le_left _ _))
  refine ⟨hr0, by nlinarith, ?_⟩
  have h1 : Real.sqrt γ ≤ (K + 1)⁻¹ := by
    rw [show (K + 1)⁻¹ = Real.sqrt ((K + 1)⁻¹ ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (hγ0.trans (min_le_right _ _))
  calc Real.sqrt γ * (K + 1) ≤ (K + 1)⁻¹ * (K + 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- A nonnegative quantity bounded by `C·u·v` with `u, v > 0` forces `C ≥ 0`. -/
private theorem sdiv_coef {b C u v : ℝ} (hb : 0 ≤ b) (h : b ≤ C * u * v) (hu : 0 < u)
    (hv : 0 < v) : 0 ≤ C := by
  by_contra hC
  push Not at hC
  nlinarith [mul_pos hu hv, mul_neg_of_neg_of_pos hC (mul_pos hu hv)]

/-- The scalar step of the drift bound for `N_j/B`. -/
private theorem sdiv_N_alg {a C1 C CR γ r B X κS gX gR bX bR sq cr Nsum HS HNj K : ℝ}
    (hB : 0 < B) (hX : 0 ≤ X) (hκS : 0 ≤ κS) (hκSB : κS ≤ B) (ha : 1 / 2 ≤ a)
    (hC1 : 0 ≤ C1) (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hr0 : 0 < r) (hγ : 0 < γ) (hγr : γ ≤ r)
    (hrK : r * (K + 1) ≤ 1) (hK : C + 2 * HNj * CR + (C + CR) / 2 ≤ K)
    (hgX : gX ≤ -a * X + C1 * Nsum + C * B * r) (hgR : |gR| ≤ CR * B * r)
    (hsq : sq ≤ bR) (hbR : bR ≤ CR * B ^ 2 * γ) (hcr : |cr| ≤ (bX + bR) / 2)
    (hbX : bX ≤ C * B ^ 2 * γ) (hYj : X / B ≤ HNj) (hNs : Nsum / B ≤ HS)
    (hHN : 800 / 49 * (C1 * HS + 1) ≤ HNj) :
    gX / B - 1 * X / B ^ 2 * (gR - κS / 100) + 1 * (1 + 1) / 2 * X / B ^ 3 * sq -
      1 / B ^ 2 * cr ≤ -(a - κS / B / 100) * (X / B) + (a - κS / B / 100) * HNj / 8 := by
  have hY0 : 0 ≤ X / B := div_nonneg hX hB.le
  have hρ : κS / B ≤ 1 := (div_le_one hB).2 hκSB
  have hρ0 : 0 ≤ κS / B := div_nonneg hκS hB.le
  have hHNj : 0 ≤ HNj := hY0.trans hYj
  have t1 : gX / B ≤ -a * (X / B) + C1 * (Nsum / B) + C * r := by
    rw [div_le_iff₀ hB]
    have e : (-a * (X / B) + C1 * (Nsum / B) + C * r) * B = -a * X + C1 * Nsum + C * B * r := by
      field_simp
    rw [e]
    exact hgX
  have t2 : -(1 * X / B ^ 2 * gR) ≤ X / B * CR * r := by
    have h1 : -gR ≤ CR * B * r := (neg_le_abs gR).trans hgR
    have h2 : 0 ≤ X / B ^ 2 := by positivity
    have e : X / B * CR * r = X / B ^ 2 * (CR * B * r) := by field_simp
    rw [e]
    calc -(1 * X / B ^ 2 * gR) = X / B ^ 2 * -gR := by ring
      _ ≤ X / B ^ 2 * (CR * B * r) := mul_le_mul_of_nonneg_left h1 h2
  have t3 : 1 * X / B ^ 2 * (κS / 100) = X / B * (κS / B) / 100 := by field_simp
  have t4 : 1 * (1 + 1) / 2 * X / B ^ 3 * sq ≤ X / B * CR * γ := by
    have h2 : 0 ≤ X / B ^ 3 := by positivity
    have e : X / B * CR * γ = X / B ^ 3 * (CR * B ^ 2 * γ) := by field_simp
    have e' : 1 * (1 + 1) / 2 * X / B ^ 3 * sq = X / B ^ 3 * sq := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (hsq.trans hbR) h2
  have t5 : -(1 / B ^ 2 * cr) ≤ (C + CR) * γ / 2 := by
    have h1 : -cr ≤ (C + CR) * B ^ 2 * γ / 2 := by linarith [(neg_le_abs cr).trans hcr]
    have e : -(1 / B ^ 2 * cr) = (-cr) / B ^ 2 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have e1 : X / B * CR * r ≤ HNj * CR * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYj hCR) hr0.le
  have e2 : X / B * CR * γ ≤ HNj * CR * r :=
    calc X / B * CR * γ ≤ HNj * CR * γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYj hCR) hγ.le
      _ ≤ HNj * CR * r := mul_le_mul_of_nonneg_left hγr (mul_nonneg hHNj hCR)
  have e3 : (C + CR) * γ / 2 ≤ (C + CR) * r / 2 := by nlinarith
  have e5 : C * r + 2 * HNj * CR * r + (C + CR) * r / 2 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hK hr0.le
    nlinarith
  have e6 : C1 * (Nsum / B) ≤ C1 * HS := mul_le_mul_of_nonneg_left hNs hC1
  have e8 : 49 / 800 * HNj ≤ (a - κS / B / 100) * HNj / 8 := by
    have ha' : 49 / 100 ≤ a - κS / B / 100 := by linarith
    nlinarith
  have hsplit : gX / B - 1 * X / B ^ 2 * (gR - κS / 100) + 1 * (1 + 1) / 2 * X / B ^ 3 * sq -
      1 / B ^ 2 * cr = gX / B + -(1 * X / B ^ 2 * gR) + 1 * X / B ^ 2 * (κS / 100) +
        1 * (1 + 1) / 2 * X / B ^ 3 * sq + -(1 / B ^ 2 * cr) := by ring
  rw [hsplit, t3]
  linarith

/-- The scalar step of the bracket bound for `N_j/B`. -/
private theorem sdiv_N_br {C CR γ B X bX bR HNj : ℝ} (hB : 0 < B) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hCR : 0 ≤ CR) (hγ : 0 < γ) (hbX : bX ≤ C * B ^ 2 * γ) (hbR : bR ≤ CR * B ^ 2 * γ)
    (hYj : X / B ≤ HNj) :
    2 * bX / B ^ 2 + 2 * (1 * X / B ^ 2) ^ 2 * bR ≤ (2 * (|C| + HNj ^ 2 * |CR|) + 1) * γ := by
  rw [abs_of_nonneg hC, abs_of_nonneg hCR]
  have h1 : 2 * bX / B ^ 2 ≤ 2 * C * γ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : (1 * X / B ^ 2) ^ 2 * bR ≤ (X / B) ^ 2 * CR * γ :=
    calc (1 * X / B ^ 2) ^ 2 * bR ≤ (1 * X / B ^ 2) ^ 2 * (CR * B ^ 2 * γ) :=
          mul_le_mul_of_nonneg_left hbR (sq_nonneg _)
      _ = (X / B) ^ 2 * CR * γ := by field_simp
  have h4 : (X / B) ^ 2 ≤ HNj ^ 2 := pow_le_pow_left₀ (div_nonneg hX hB.le) hYj 2
  nlinarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg hCR hγ.le)]

/-! ### The normalized drift bounds -/

/-- The scalar step of the drift bound for `F_j/B²`, with Young's inequality on the square root
`‖z_j‖_{4,c}² = √F_j`. -/
private theorem sdiv_F_alg {J C2 C CR γ r B w κS gF gR bF bR sq cr Nsum HS HFj K : ℝ}
    (hB : 0 < B) (hκS : 0 ≤ κS) (hκSB : κS ≤ B) (hJ : 0 ≤ J)
    (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hr0 : 0 < r) (hγ : 0 < γ) (hγr : γ ≤ r)
    (hrK : r * (K + 1) ≤ 1) (hK : C + 5 * HFj * CR + (C + CR) ≤ K)
    (hgF : gF ≤ -(1 + 2 * J) * w ^ 4 + C2 * w ^ 2 * Nsum + C * B ^ 2 * r)
    (hgR : |gR| ≤ CR * B * r) (hsq : sq ≤ bR) (hbR : bR ≤ CR * B ^ 2 * γ)
    (hcr : |cr| ≤ (bF / B + B * bR) / 2) (hbF : bF ≤ C * B ^ 4 * γ) (hYF : w ^ 4 / B ^ 2 ≤ HFj)
    (hNs0 : 0 ≤ Nsum) (hNs : Nsum / B ≤ HS) (hHF : 50 / 3 * (C2 ^ 2 * HS ^ 2 / 2 + 1) ≤ HFj) :
    gF / B ^ 2 - 2 * w ^ 4 / B ^ 3 * (gR - κS / 100) + 2 * (2 + 1) / 2 * w ^ 4 / B ^ 4 * sq -
      2 / B ^ 3 * cr ≤ -(1 / 2 + 2 * J - κS / B / 50) * (w ^ 4 / B ^ 2) +
        (1 / 2 + 2 * J - κS / B / 50) * HFj / 8 := by
  have hY0 : 0 ≤ w ^ 4 / B ^ 2 := by positivity
  have hρ : κS / B ≤ 1 := (div_le_one hB).2 hκSB
  have hρ0 : 0 ≤ κS / B := div_nonneg hκS hB.le
  have hHFj : 0 ≤ HFj := hY0.trans hYF
  have hu0 : 0 ≤ w ^ 2 / B := by positivity
  have huu : (w ^ 2 / B) ^ 2 = w ^ 4 / B ^ 2 := by ring
  have hT0 : 0 ≤ Nsum / B := div_nonneg hNs0 hB.le
  have t1 : gF / B ^ 2 ≤ -(1 + 2 * J) * (w ^ 4 / B ^ 2) + C2 * (w ^ 2 / B) * (Nsum / B) +
      C * r := by
    rw [div_le_iff₀ (by positivity)]
    have e : (-(1 + 2 * J) * (w ^ 4 / B ^ 2) + C2 * (w ^ 2 / B) * (Nsum / B) + C * r) * B ^ 2 =
        -(1 + 2 * J) * w ^ 4 + C2 * w ^ 2 * Nsum + C * B ^ 2 * r := by field_simp
    rw [e]
    exact hgF
  have young : C2 * (w ^ 2 / B) * (Nsum / B) ≤ w ^ 4 / B ^ 2 / 2 + C2 ^ 2 * HS ^ 2 / 2 := by
    have h1 : C2 * (w ^ 2 / B) * (Nsum / B) ≤ |C2| * (w ^ 2 / B) * HS := by
      calc C2 * (w ^ 2 / B) * (Nsum / B) ≤ |C2| * (w ^ 2 / B) * (Nsum / B) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2) hu0) hT0
        _ ≤ |C2| * (w ^ 2 / B) * HS :=
            mul_le_mul_of_nonneg_left hNs (mul_nonneg (abs_nonneg C2) hu0)
    have h2 : |C2| * (w ^ 2 / B) * HS ≤ (w ^ 2 / B) ^ 2 / 2 + C2 ^ 2 * HS ^ 2 / 2 := by
      nlinarith [sq_nonneg (w ^ 2 / B - |C2| * HS), sq_abs C2]
    rw [← huu]
    linarith
  have t2 : -(2 * w ^ 4 / B ^ 3 * gR) ≤ 2 * (w ^ 4 / B ^ 2) * CR * r := by
    have h1 : -gR ≤ CR * B * r := (neg_le_abs gR).trans hgR
    have h2 : 0 ≤ 2 * w ^ 4 / B ^ 3 := by positivity
    have e : 2 * (w ^ 4 / B ^ 2) * CR * r = 2 * w ^ 4 / B ^ 3 * (CR * B * r) := by field_simp
    rw [e]
    calc -(2 * w ^ 4 / B ^ 3 * gR) = 2 * w ^ 4 / B ^ 3 * -gR := by ring
      _ ≤ 2 * w ^ 4 / B ^ 3 * (CR * B * r) := mul_le_mul_of_nonneg_left h1 h2
  have t3 : 2 * w ^ 4 / B ^ 3 * (κS / 100) = w ^ 4 / B ^ 2 * (κS / B) / 50 := by field_simp; ring
  have t4 : 2 * (2 + 1) / 2 * w ^ 4 / B ^ 4 * sq ≤ 3 * (w ^ 4 / B ^ 2) * CR * γ := by
    have h2 : 0 ≤ 3 * w ^ 4 / B ^ 4 := by positivity
    have e : 3 * (w ^ 4 / B ^ 2) * CR * γ = 3 * w ^ 4 / B ^ 4 * (CR * B ^ 2 * γ) := by field_simp
    have e' : 2 * (2 + 1) / 2 * w ^ 4 / B ^ 4 * sq = 3 * w ^ 4 / B ^ 4 * sq := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (hsq.trans hbR) h2
  have t5 : -(2 / B ^ 3 * cr) ≤ (C + CR) * γ := by
    have hb1 : bF / B ≤ C * B ^ 3 * γ := by
      rw [div_le_iff₀ hB]
      nlinarith
    have hb2 : B * bR ≤ CR * B ^ 3 * γ := by
      have := mul_le_mul_of_nonneg_left hbR hB.le
      nlinarith
    have h1 : -cr ≤ (C + CR) * B ^ 3 * γ / 2 := by linarith [(neg_le_abs cr).trans hcr]
    have e : -(2 / B ^ 3 * cr) = 2 * (-cr) / B ^ 3 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have e1 : 2 * (w ^ 4 / B ^ 2) * CR * r ≤ 2 * HFj * CR * r := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYF hCR) hr0.le
    linarith
  have e2 : 3 * (w ^ 4 / B ^ 2) * CR * γ ≤ 3 * HFj * CR * r := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYF hCR) hγ.le
    have h2 := mul_le_mul_of_nonneg_left hγr (mul_nonneg hHFj hCR)
    linarith
  have e3 : (C + CR) * γ ≤ (C + CR) * r := mul_le_mul_of_nonneg_left hγr (by positivity)
  have e5 : C * r + 5 * HFj * CR * r + (C + CR) * r ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hK hr0.le
    nlinarith
  have e8 : 3 / 50 * HFj ≤ (1 / 2 + 2 * J - κS / B / 50) * HFj / 8 := by
    have ha' : 12 / 25 ≤ 1 / 2 + 2 * J - κS / B / 50 := by linarith
    nlinarith
  have hsplit : gF / B ^ 2 - 2 * w ^ 4 / B ^ 3 * (gR - κS / 100) +
      2 * (2 + 1) / 2 * w ^ 4 / B ^ 4 * sq - 2 / B ^ 3 * cr = gF / B ^ 2 +
        -(2 * w ^ 4 / B ^ 3 * gR) + 2 * w ^ 4 / B ^ 3 * (κS / 100) +
        2 * (2 + 1) / 2 * w ^ 4 / B ^ 4 * sq + -(2 / B ^ 3 * cr) := by ring
  rw [hsplit, t3]
  linarith

/-- The scalar step of the bracket bound for `F_j/B²`. -/
private theorem sdiv_F_br {C CR γ B w bF bR HFj : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hCR : 0 ≤ CR)
    (hγ : 0 < γ) (hbF : bF ≤ C * B ^ 4 * γ) (hbR : bR ≤ CR * B ^ 2 * γ)
    (hYF : w ^ 4 / B ^ 2 ≤ HFj) :
    2 * bF / (B ^ 2) ^ 2 + 2 * (2 * w ^ 4 / B ^ 3) ^ 2 * bR ≤
      (2 * |C| + 8 * HFj ^ 2 * |CR| + 1) * γ := by
  rw [abs_of_nonneg hC, abs_of_nonneg hCR]
  have hY0 : 0 ≤ w ^ 4 / B ^ 2 := by positivity
  have h1 : 2 * bF / (B ^ 2) ^ 2 ≤ 2 * C * γ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : (2 * w ^ 4 / B ^ 3) ^ 2 * bR ≤ 4 * (w ^ 4 / B ^ 2) ^ 2 * CR * γ :=
    calc (2 * w ^ 4 / B ^ 3) ^ 2 * bR ≤ (2 * w ^ 4 / B ^ 3) ^ 2 * (CR * B ^ 2 * γ) :=
          mul_le_mul_of_nonneg_left hbR (sq_nonneg _)
      _ = 4 * (w ^ 4 / B ^ 2) ^ 2 * CR * γ := by field_simp; ring
  have h4 : (w ^ 4 / B ^ 2) ^ 2 ≤ HFj ^ 2 := pow_le_pow_left₀ hY0 hYF 2
  nlinarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg hCR hγ.le)]

/-- For `0 < γ ≤ min(1, (c/(K+1))²)`, `c > 0`: `0 < √γ`, `γ ≤ √γ` and `√γ(K + 1) ≤ c`. -/
private theorem sdiv_gamc {γ K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hγ : 0 < γ)
    (hγ0 : γ ≤ min 1 ((c / (K + 1)) ^ 2)) :
    0 < Real.sqrt γ ∧ γ ≤ Real.sqrt γ ∧ Real.sqrt γ * (K + 1) ≤ c := by
  have hr0 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hrr : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hr1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (hγ0.trans (min_le_left _ _))
  refine ⟨hr0, by nlinarith, ?_⟩
  have h1 : Real.sqrt γ ≤ c / (K + 1) := by
    rw [show c / (K + 1) = Real.sqrt ((c / (K + 1)) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (hγ0.trans (min_le_right _ _))
  exact (le_div_iff₀ (by positivity)).1 h1

/-- The two components of `a + bi` are bounded by its modulus. -/
private theorem sdiv_cpx {a b t : ℝ} (h : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ t) :
    |a| ≤ t ∧ |b| ≤ t := by
  constructor
  · have h1 := Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at h1
    exact h1.trans h
  · have h1 := Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero] at h1
    exact h1.trans h

/-- The scalar step of the signed drift bound for one component of `A_j/B_{η,ξ}`. -/
private theorem sdiv_A_alg {J C CR γ r Bη Bξ q κη κξ X gX gRη gRξ crR sqP crXP bX bP bRη bRξ
      HA K : ℝ}
    (hBη : 0 < Bη) (hBξ : 0 < Bξ) (hq : 0 < q) (hqq : q ^ 2 = Bη * Bξ)
    (hκη : 0 ≤ κη) (hκηB : κη ≤ Bη) (hκξ : 0 ≤ κξ) (hκξB : κξ ≤ Bξ) (hJ : 1 ≤ J)
    (hC : 0 ≤ C) (hCR : 0 ≤ CR) (hr0 : 0 < r) (hγ : 0 < γ) (hγr : γ ≤ r)
    (hrK : r * (K + 1) ≤ 49 / 800 * HA) (hK : C + 3 * HA * CR + (C + 4 * CR) / 4 ≤ K)
    (hu : |gX + J / 2 * X| ≤ C * q * r)
    (hgRη : |gRη| ≤ CR * Bη * r) (hgRξ : |gRξ| ≤ CR * Bξ * r)
    (hbRη : bRη ≤ CR * Bη ^ 2 * γ) (hbRξ : bRξ ≤ CR * Bξ ^ 2 * γ)
    (hcrR : |crR| ≤ (bRη / (Bη / Bξ) + Bη / Bξ * bRξ) / 2)
    (hsqP : |sqP| ≤ bP) (hbP : bP ≤ 2 * Bξ ^ 2 * bRη + 2 * Bη ^ 2 * bRξ)
    (hcrXP : |crXP| ≤ (bX / q⁻¹ + q⁻¹ * bP) / 2) (hbX : bX ≤ C * (Bη * Bξ) * γ)
    (hY : |X / q| ≤ HA) :
    |gX / q - 1 / 2 * X / (q * (Bη * Bξ)) *
          ((gRη - κη / 100) * Bξ + Bη * (gRξ - κξ / 100) + crR) +
        1 / 2 * (1 / 2 + 1) / 2 * X / (q * (Bη * Bξ) ^ 2) * sqP -
        1 / 2 / (q * (Bη * Bξ)) * crXP +
      (J / 2 - κη / Bη / 200 - κξ / Bξ / 200) * (X / q)| ≤
      (J / 2 - κη / Bη / 200 - κξ / Bξ / 200) * HA / 8 := by
  have hP : 0 < Bη * Bξ := mul_pos hBη hBξ
  have hHA : 0 ≤ HA := (abs_nonneg _).trans hY
  have hρη : κη / Bη ≤ 1 := (div_le_one hBη).2 hκηB
  have hρξ : κξ / Bξ ≤ 1 := (div_le_one hBξ).2 hκξB
  have hρη0 : 0 ≤ κη / Bη := div_nonneg hκη hBη.le
  have hρξ0 : 0 ≤ κξ / Bξ := div_nonneg hκξ hBξ.le
  set Y := X / q with hYd
  -- the identity
  have hE : gX / q - 1 / 2 * X / (q * (Bη * Bξ)) *
          ((gRη - κη / 100) * Bξ + Bη * (gRξ - κξ / 100) + crR) +
        1 / 2 * (1 / 2 + 1) / 2 * X / (q * (Bη * Bξ) ^ 2) * sqP -
        1 / 2 / (q * (Bη * Bξ)) * crXP + (J / 2 - κη / Bη / 200 - κξ / Bξ / 200) * Y =
      (gX + J / 2 * X) / q - 1 / 2 * Y * (gRη / Bη) - 1 / 2 * Y * (gRξ / Bξ) -
        1 / 2 * Y * (crR / (Bη * Bξ)) + 3 / 8 * Y * (sqP / (Bη * Bξ) ^ 2) -
        1 / 2 * (crXP / (q * (Bη * Bξ))) := by
    rw [hYd]
    field_simp
    ring
  rw [hE]
  -- the six terms
  have T1 : |(gX + J / 2 * X) / q| ≤ C * r := by
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    linarith
  have hRη : |gRη / Bη| ≤ CR * r := by
    rw [abs_div, abs_of_pos hBη, div_le_iff₀ hBη]
    linarith
  have hRξ : |gRξ / Bξ| ≤ CR * r := by
    rw [abs_div, abs_of_pos hBξ, div_le_iff₀ hBξ]
    linarith
  have hcR : |crR / (Bη * Bξ)| ≤ CR * γ := by
    have a1 : bRη / (Bη / Bξ) ≤ CR * (Bη * Bξ) * γ := by
      rw [div_le_iff₀ (div_pos hBη hBξ)]
      calc bRη ≤ CR * Bη ^ 2 * γ := hbRη
        _ = CR * (Bη * Bξ) * γ * (Bη / Bξ) := by field_simp
    have a2 : Bη / Bξ * bRξ ≤ CR * (Bη * Bξ) * γ :=
      calc Bη / Bξ * bRξ ≤ Bη / Bξ * (CR * Bξ ^ 2 * γ) :=
            mul_le_mul_of_nonneg_left hbRξ (div_nonneg hBη.le hBξ.le)
        _ = CR * (Bη * Bξ) * γ := by field_simp
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    linarith
  have hsP : |sqP / (Bη * Bξ) ^ 2| ≤ 4 * CR * γ := by
    rw [abs_div, abs_of_pos (pow_pos hP 2), div_le_iff₀ (pow_pos hP 2)]
    have : 2 * Bξ ^ 2 * bRη + 2 * Bη ^ 2 * bRξ ≤ 4 * CR * γ * (Bη * Bξ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hbRη (by positivity : (0 : ℝ) ≤ 2 * Bξ ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hbRξ (by positivity : (0 : ℝ) ≤ 2 * Bη ^ 2)
      calc _ ≤ 2 * Bξ ^ 2 * (CR * Bη ^ 2 * γ) + 2 * Bη ^ 2 * (CR * Bξ ^ 2 * γ) := add_le_add h1 h2
        _ = _ := by ring
    linarith
  have hcX : |crXP / (q * (Bη * Bξ))| ≤ (C + 4 * CR) * γ / 2 := by
    have hqP : 0 < q * (Bη * Bξ) := mul_pos hq hP
    rw [abs_div, abs_of_pos hqP, div_le_iff₀ hqP]
    have b1 : bX / q⁻¹ ≤ C * γ * (q * (Bη * Bξ)) := by
      rw [div_inv_eq_mul]
      calc bX * q ≤ C * (Bη * Bξ) * γ * q := mul_le_mul_of_nonneg_right hbX hq.le
        _ = _ := by ring
    have b2 : q⁻¹ * bP ≤ 4 * CR * γ * (q * (Bη * Bξ)) := by
      have h1 : bP ≤ 4 * CR * γ * (Bη * Bξ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hbRη (by positivity : (0 : ℝ) ≤ 2 * Bξ ^ 2)
        have h2 := mul_le_mul_of_nonneg_left hbRξ (by positivity : (0 : ℝ) ≤ 2 * Bη ^ 2)
        refine hbP.trans ?_
        calc _ ≤ 2 * Bξ ^ 2 * (CR * Bη ^ 2 * γ) + 2 * Bη ^ 2 * (CR * Bξ ^ 2 * γ) :=
              add_le_add h1 h2
          _ = _ := by ring
      calc q⁻¹ * bP ≤ q⁻¹ * (4 * CR * γ * (Bη * Bξ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hq.le)
        _ = 4 * CR * γ * (q * (Bη * Bξ)) := by
            rw [← hqq]
            field_simp
    linarith
  -- products with `|Y| ≤ H`
  have p1 : |1 / 2 * Y * (gRη / Bη)| ≤ 1 / 2 * HA * (CR * r) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num)) hRη (abs_nonneg _)
      (by positivity)
  have p2 : |1 / 2 * Y * (gRξ / Bξ)| ≤ 1 / 2 * HA * (CR * r) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num)) hRξ (abs_nonneg _)
      (by positivity)
  have p3 : |1 / 2 * Y * (crR / (Bη * Bξ))| ≤ 1 / 2 * HA * (CR * γ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num)) hcR (abs_nonneg _)
      (by positivity)
  have p4 : |3 / 8 * Y * (sqP / (Bη * Bξ) ^ 2)| ≤ 3 / 8 * HA * (4 * CR * γ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num)) hsP (abs_nonneg _)
      (by positivity)
  have p5 : |1 / 2 * (crXP / (q * (Bη * Bξ)))| ≤ 1 / 2 * ((C + 4 * CR) * γ / 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hcX (by norm_num)
  have q1 : HA * CR * γ ≤ HA * CR * r := mul_le_mul_of_nonneg_left hγr (mul_nonneg hHA hCR)
  have q2 : (C + 4 * CR) * γ ≤ (C + 4 * CR) * r := mul_le_mul_of_nonneg_left hγr (by positivity)
  have q3 : r * (C + 3 * HA * CR + (C + 4 * CR) / 4) ≤ 49 / 800 * HA := by
    have := mul_le_mul_of_nonneg_left hK hr0.le
    linarith
  have ha : 49 / 100 ≤ J / 2 - κη / Bη / 200 - κξ / Bξ / 200 := by linarith
  have q4 : 49 / 800 * HA ≤ (J / 2 - κη / Bη / 200 - κξ / Bξ / 200) * HA / 8 := by
    have := mul_le_mul_of_nonneg_right ha hHA
    linarith
  rw [abs_le] at T1 p1 p2 p3 p4 p5 ⊢
  constructor <;> linarith [T1.1, T1.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1,
    p5.2]

/-- The scalar step of the bracket bound for one component of `A_j/B_{η,ξ}`. -/
private theorem sdiv_A_br {CR γ Bη Bξ q X bX bP bRη bRξ HA : ℝ} (hBη : 0 < Bη) (hBξ : 0 < Bξ)
    (hq : 0 < q) (hqq : q ^ 2 = Bη * Bξ) (hCR : 0 ≤ CR) (hγ : 0 < γ)
    (hbRη : bRη ≤ CR * Bη ^ 2 * γ) (hbRξ : bRξ ≤ CR * Bξ ^ 2 * γ)
    (hbP : bP ≤ 2 * Bξ ^ 2 * bRη + 2 * Bη ^ 2 * bRξ) (hY : |X / q| ≤ HA) :
    2 * bX / q ^ 2 + 2 * (1 / 2 * X / (q * (Bη * Bξ))) ^ 2 * bP ≤
      2 * bX / (Bη * Bξ) + 2 * HA ^ 2 * CR * γ := by
  have hP : 0 < Bη * Bξ := mul_pos hBη hBξ
  rw [hqq]
  have h1 : bP ≤ 4 * CR * γ * (Bη * Bξ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbRη (by positivity : (0 : ℝ) ≤ 2 * Bξ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hbRξ (by positivity : (0 : ℝ) ≤ 2 * Bη ^ 2)
    nlinarith
  have h2 : (1 / 2 * X / (q * (Bη * Bξ))) ^ 2 * (4 * CR * γ * (Bη * Bξ) ^ 2) =
      (X / q) ^ 2 * CR * γ := by
    field_simp
    ring
  have h3 : (X / q) ^ 2 ≤ HA ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hY 2
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 / 2 * X / (q * (Bη * Bξ))))
  nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hCR hγ.le)]

/-- `∑_i|u_ib + cv_i|² ≤ 2b²∑_i|u_i|² + 2c²∑_i|v_i|²`. -/
private theorem sdiv_noise_add {ι : Type*} [Fintype ι] (u v : ι → ℂ) (b c : ℝ) :
    ∑ i, ‖u i * (b : ℂ) + (c : ℂ) * v i‖ ^ 2 ≤
      2 * b ^ 2 * (∑ i, ‖u i‖ ^ 2) + 2 * c ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h : ∀ i, ‖u i * (b : ℂ) + (c : ℂ) * v i‖ ^ 2 ≤
      2 * b ^ 2 * ‖u i‖ ^ 2 + 2 * c ^ 2 * ‖v i‖ ^ 2 := fun i => by
    have h1 := norm_add_le (u i * (b : ℂ)) ((c : ℂ) * v i)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
    have key : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
      nlinarith [sq_nonneg (x - y)]
    calc _ ≤ (‖u i‖ * |b| + |c| * ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * (‖u i‖ * |b|) ^ 2 + 2 * (|c| * ‖v i‖) ^ 2 := key _ _
      _ = _ := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- `|Re∑_i z_i²| ≤ ∑_i |z_i|²`. -/
private theorem sdiv_abs_re_sq {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    |(∑ i, z i ^ 2).re| ≤ ∑ i, ‖z i‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => norm_pow _ _

/-- One component `X` of `A_j` divided by `B_{η,ξ} = √(B_s(η)B_s(ξ))`, `κ = κ_s`, at a state of
the domain: the signed drift bound with the rate `j/2 − ρ(η)/200 − ρ(ξ)/200` and the bracket
bound, from the drift and bracket bounds of `X` and of `R_s(η)`, `R_s(ξ)`. -/
private theorem sdiv_A_comp {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ) (Cκ sr : ℝ)
    {η ξ : Site l → ℂ} (hη : η ≠ 0) (hξ : ξ ≠ 0) (Φ : RespData l → ℝ)
    (hΦ : ContDiffAt ℝ 2 (fun p' => Φ (stateData' H0 E γ p')) (Z, s))
    {J C CR K HA : ℝ} (hJ : 1 ≤ J) (hC : 0 ≤ C) (hCR : 0 ≤ CR)
    (hrK : Real.sqrt γ * (K + 1) ≤ 49 / 800 * HA) (hγr : γ ≤ Real.sqrt γ)
    (hK : C + 3 * HA * CR + (C + 4 * CR) / 4 ≤ K)
    (hu : |genAt H0 E γ Φ Z s + J / 2 * Φ (stateData' H0 E γ (Z, s))| ≤
      C * Real.sqrt (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
        srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ) * Real.sqrt γ)
    (hbX : bracketAt H0 E γ Φ Z s ≤ C * (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
      srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ) * γ)
    (hgRη : |genAt H0 E γ (fun d => srcR d η) Z s| ≤
      CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η * Real.sqrt γ)
    (hbRη : bracketAt H0 E γ (fun d => srcR d η) Z s ≤
      CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η ^ 2 * γ)
    (hgRξ : |genAt H0 E γ (fun d => srcR d ξ) Z s| ≤
      CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ * Real.sqrt γ)
    (hbRξ : bracketAt H0 E γ (fun d => srcR d ξ) Z s ≤
      CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 * γ)
    (hY : |Φ (stateData' H0 E γ (Z, s)) /
      Real.sqrt (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
        srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ)| ≤ HA) :
    |(gen γ (fun p => ((Φ (stateData' H0 E γ p) /
        Real.sqrt (srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η *
          srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ) : ℝ) : ℂ)) (Z, s)).re +
      (J / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η / 200 -
          srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 200) *
        (Φ (stateData' H0 E γ (Z, s)) /
          Real.sqrt (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
            srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ))| ≤
      (J / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η / 200 -
          srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 200) * HA / 8 ∧
    ∑ i, ‖noiseCoef γ (fun p => ((Φ (stateData' H0 E γ p) /
        Real.sqrt (srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η *
          srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ) : ℝ) : ℂ)) (Z, s) i‖ ^ 2 ≤
      2 * bracketAt H0 E γ Φ Z s / (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
        srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ) + 2 * HA ^ 2 * CR * γ := by
  obtain ⟨hBcη, hκSη, hκSBη, hgBη, hnBη, hbReη⟩ := sdiv_B hH hγ hp Cκ sr hη
  obtain ⟨hBcξ, hκSξ, hκSBξ, hgBξ, hnBξ, hbReξ⟩ := sdiv_B hH hγ hp Cκ sr hξ
  have hBη := hκSη.trans_le hκSBη
  have hBξ := hκSξ.trans_le hκSBξ
  have hPc := hBcη.mul hBcξ
  have hP := mul_pos hBη hBξ
  have Rt := srcDiv_ratio hγ _ _ (1 / 2) (Z, s) hΦ hPc hP
  dsimp only at Rt
  have hgX := (genAt_eq_gen H0 E γ Φ Z s hH hγ hp hΦ).1
  have hbX' := bracketAt_eq_noise H0 E γ Φ Z s hH hγ hp
  have hfun : (fun p => ((Φ (stateData' H0 E γ p) /
      Real.sqrt (srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η *
        srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ) : ℝ) : ℂ)) =
      fun p => ((Φ (stateData' H0 E γ p) /
        (srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η *
          srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    funext p
    rw [Real.sqrt_eq_rpow]
  have hPfun : (fun p => ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η *
      srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ : ℝ) : ℂ)) =
      fun p => ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η : ℝ) : ℂ) *
        ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ : ℝ) : ℂ) :=
    funext fun _ => Complex.ofReal_mul _ _
  have hcη : ContDiffAt ℝ 2
      (fun p => ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η : ℝ) : ℂ)) (Z, s) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (Z, s) hBcη
  have hcξ : ContDiffAt ℝ 2
      (fun p => ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ : ℝ) : ℂ)) (Z, s) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (Z, s) hBcξ
  have Pr := gen_prod_rule hγ hcη hcξ
  set Bη := srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η with hBηd
  set Bξ := srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ with hBξd
  have hq0 : 0 < Real.sqrt (Bη * Bξ) := Real.sqrt_pos.2 hP
  have hqq : Real.sqrt (Bη * Bξ) ^ 2 = Bη * Bξ := Real.sq_sqrt hP.le
  have hq1 : (Bη * Bξ) ^ ((1 : ℝ) / 2) = Real.sqrt (Bη * Bξ) := (Real.sqrt_eq_rpow _).symm
  have hq2 : (Bη * Bξ) ^ ((1 : ℝ) / 2 + 1) = Real.sqrt (Bη * Bξ) * (Bη * Bξ) := by
    rw [Real.rpow_add_one hP.ne', hq1]
  have hq3 : (Bη * Bξ) ^ ((1 : ℝ) / 2 + 2) = Real.sqrt (Bη * Bξ) * (Bη * Bξ) ^ 2 := by
    rw [Real.rpow_add hP, hq1, Real.rpow_two]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · rw [Rt.2, hq1, hq2, hq3, hPfun, Pr.2]
    simp only [Complex.sub_re, Complex.add_re, Complex.div_ofReal_re, Complex.re_ofReal_mul,
      Complex.re_mul_ofReal, hnBη, hnBξ]
    rw [hgBη, hgBξ, ← hgX]
    have hbP : ∑ i, ‖noiseCoef γ
        (fun p => ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η : ℝ) : ℂ) *
          ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ : ℝ) : ℂ)) (Z, s) i‖ ^ 2 ≤
        2 * Bξ ^ 2 * bracketAt H0 E γ (fun d => srcR d η) Z s +
          2 * Bη ^ 2 * bracketAt H0 E γ (fun d => srcR d ξ) Z s := by
      simp only [Pr.1, hnBη, hnBξ]
      refine (sdiv_noise_add _ _ _ _).trans_eq ?_
      rw [hbReη, hbReξ]
    have hcrR := sdiv_cross (fun i => noiseCoef γ
      (fun p' => ((srcR (stateData' H0 E γ p') η : ℝ) : ℂ)) (Z, s) i) (fun i => noiseCoef γ
      (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) (Z, s) i) (div_pos hBη hBξ)
    rw [hbReη, hbReξ] at hcrR
    have hcrX := sdiv_cross (fun i => noiseCoef γ
      (fun p' => ((Φ (stateData' H0 E γ p') : ℝ) : ℂ)) (Z, s) i) (fun i => noiseCoef γ
      (fun p => ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η : ℝ) : ℂ) *
        ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ : ℝ) : ℂ)) (Z, s) i)
      (inv_pos.2 hq0)
    rw [← hbX'] at hcrX
    unfold srcRho
    exact sdiv_A_alg hBη hBξ hq0 hqq hκSη.le hκSBη hκSξ.le hκSBξ hJ hC hCR (Real.sqrt_pos.2 hγ)
      hγ hγr hrK hK hu hgRη hgRξ hbRη hbRξ hcrR
      (sdiv_abs_re_sq _) hbP hcrX hbX hY
  · simp only [Rt.1, hq1, hq2, hPfun]
    refine (sdiv_noise _ _ hq0 _).trans ?_
    rw [← hbX']
    have hbP : ∑ i, ‖noiseCoef γ
        (fun p => ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η : ℝ) : ℂ) *
          ((srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ : ℝ) : ℂ)) (Z, s) i‖ ^ 2 ≤
        2 * Bξ ^ 2 * bracketAt H0 E γ (fun d => srcR d η) Z s +
          2 * Bη ^ 2 * bracketAt H0 E γ (fun d => srcR d ξ) Z s := by
      simp only [Pr.1, hnBη, hnBξ]
      refine (sdiv_noise_add _ _ _ _).trans_eq ?_
      rw [hbReη, hbReξ]
    exact sdiv_A_br hBη hBξ hq0 hqq hCR hγ hbRη hbRξ hbP hY

/-- (9.14) divided by `B`, §9.1.10, for `j ≥ 1`: the thresholds
`H_d` are fixed from `C'_j` in increasing order; then, for `γ` small, at a state of the domain
where the drift and bracket bounds of `N_j` and of `R` hold and `N_d/B ≤ H_d` for `d ≤ j`,
the variable `X = N_j/B` with `κ = κ_s` has drift at most `−a_sX + a_sH_j/8` with the exact
rate `a_s = j/2 − ρ/100`, and bracket rate at most `Cγ`. -/
theorem srcDiv_Ndrift (j : ℕ) (hj : 1 ≤ j) (C1 C CR : ℝ) (hC1 : 0 ≤ C1) (HN : ℕ → ℝ)
    (hHN : 800 / 49 * (C1 * (∑ d' ∈ Finset.range j, HN d') + 1) ≤ HN j) :
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ s Cκ sr : ℝ) (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ),
      RealSym H0 → 0 < γ → γ ≤ γ0 → ξ ≠ 0 → (Z, s) ∈ rootDomain' H0 E γ →
      genAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s ≤
          -((j : ℝ) / 2) * sqSum (zj (stateData' H0 E γ (Z, s))
              (lipW (stateData' H0 E γ (Z, s)) φ) j rev ξ) +
            C1 * (∑ d' ∈ Finset.range j,
              sqSum (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) d' rev ξ)) +
            C * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ * Real.sqrt γ →
      bracketAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s ≤
          C * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 * γ →
      |genAt H0 E γ (fun d => srcR d ξ) Z s| ≤
          CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ * Real.sqrt γ →
      bracketAt H0 E γ (fun d => srcR d ξ) Z s ≤
          CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 * γ →
      (∀ d' ≤ j, normN (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ d' rev ξ ≤ HN d') →
      (gen γ (fun p => ((normN (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ : ℝ) : ℂ))
          (Z, s)).re ≤
        -((j : ℝ) / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 100) *
            normN (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ j rev ξ +
          ((j : ℝ) / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 100) *
            HN j / 8 ∧
      ∑ i, ‖noiseCoef γ
          (fun p => ((normN (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ : ℝ) : ℂ))
          (Z, s) i‖ ^ 2 ≤ CH * γ := by
  set K : ℝ := 2 * |C| + |CR| * (2 * |HN j| + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min 1 ((K + 1)⁻¹ ^ 2), 2 * (|C| + HN j ^ 2 * |CR|) + 1, lt_min one_pos (by positivity),
    by positivity, ?_⟩
  intro l _ H0 E γ s Cκ sr Z φ rev ξ hH hγ hγ0 hξ hp hgN hbN hgR hbR hY
  obtain ⟨hBc, hκS, hκSB, hgB, hnB, hbRe⟩ := sdiv_B hH hγ hp Cκ sr hξ
  have hXc := sdiv_N_smooth hH hγ hp φ j rev ξ
  have hB := hκS.trans_le hκSB
  have R := srcDiv_ratio hγ _ _ 1 (Z, s) hXc hBc hB
  dsimp only at R
  have hgX := (genAt_eq_gen H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s hH hγ hp hXc).1
  have hbX := bracketAt_eq_noise H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s hH hγ hp
  have hfun : (fun p => ((normN (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ : ℝ) : ℂ)) =
      fun p' => ((sqSum (zj (stateData' H0 E γ p') (lipW (stateData' H0 E γ p') φ) j rev ξ) /
        srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) ξ ^ (1 : ℝ) : ℝ) : ℂ) := by
    funext p'
    rw [Real.rpow_one]
    rfl
  obtain ⟨hr0, hγr, hrK⟩ := sdiv_gam hK0 hγ hγ0
  have hbX0 : 0 ≤ bracketAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s := by
    rw [hbX]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbR0 : 0 ≤ bracketAt H0 E γ (fun d => srcR d ξ) Z s := by
    rw [← hbRe]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC := sdiv_coef hbX0 hbN (by positivity) hγ
  have hCR := sdiv_coef hbR0 hbR (by positivity) hγ
  have hYd : ∀ d' ≤ j, sqSum (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ)
      d' rev ξ) / srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ≤ HN d' := hY
  have hX0 : ∀ d', 0 ≤ sqSum (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ)
      d' rev ξ) := fun d' => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHNj : 0 ≤ HN j := (div_nonneg (hX0 j) hB.le).trans (hYd j le_rfl)
  have hsumY : (∑ d' ∈ Finset.range j, sqSum (zj (stateData' H0 E γ (Z, s))
      (lipW (stateData' H0 E γ (Z, s)) φ) d' rev ξ)) /
        srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ≤ ∑ d' ∈ Finset.range j, HN d' := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun d' hd' => hYd d' (Finset.mem_range.1 hd').le
  have hK' : C + 2 * HN j * CR + (C + CR) / 2 ≤ K := by
    rw [hK, abs_of_nonneg hC, abs_of_nonneg hCR, abs_of_nonneg hHNj]
    nlinarith
  have hb1 : srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ (1 : ℝ) =
      srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ := Real.rpow_one _
  have hb2 : srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ ((1 : ℝ) + 1) =
      srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb3 : srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ ((1 : ℝ) + 2) =
      srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 3 := by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · rw [R.2, hb1, hb2, hb3]
    simp only [Complex.sub_re, Complex.add_re, Complex.div_ofReal_re, Complex.re_ofReal_mul, hnB]
    rw [hgB, ← hgX]
    have hsq := (sdiv_re_sq (fun i => noiseCoef γ
      (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) (Z, s) i)).trans_eq hbRe
    have hcr := sdiv_cross (fun i => noiseCoef γ (fun p' => ((sqSum (zj (stateData' H0 E γ p')
      (lipW (stateData' H0 E γ p') φ) j rev ξ) : ℝ) : ℂ)) (Z, s) i) (fun i => noiseCoef γ
      (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) (Z, s) i) one_pos
    rw [hbRe, ← hbX, div_one, one_mul] at hcr
    have hja : (1 : ℝ) / 2 ≤ (j : ℝ) / 2 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    exact sdiv_N_alg hB (hX0 j) hκS.le hκSB hja hC1 hC hCR hr0 hγ hγr hrK hK' hgN hgR hsq hbR
      hcr hbN (hYd j le_rfl) hsumY hHN
  · simp only [R.1, hb1, hnB]
    refine (sdiv_noise _ _ hB _).trans ?_
    rw [← hbX, hbRe, hb2]
    exact sdiv_N_br hB (hX0 j) hC hCR hγ hbN hbR (hYd j le_rfl)

/-- (9.15) divided by `B²`, §9.1.10: the threshold `H'_j` is fixed
from `C''_j` and `H_d`, `d ≤ j` (Young's inequality on the square root); then, for `γ` small, at
a state of the domain where the drift and bracket bounds of `F_j` and of `R` hold, `N_d/B ≤ H_d`
for `d ≤ j` and `F_j/B² ≤ H'_j`, the variable `X = F_j/B²` with `κ = κ_s` has drift at most
`−a_sX + a_sH'_j/8` with the exact rate `a_s = 1/2 + 2j − ρ/50`, and bracket rate at most
`Cγ`. -/
theorem srcDiv_Fdrift (j : ℕ) (C2 C CR : ℝ) (HN HF : ℕ → ℝ)
    (hHF : 50 / 3 * (C2 ^ 2 * (∑ d' ∈ Finset.range (j + 1), HN d') ^ 2 / 2 + 1) ≤ HF j) :
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ s Cκ sr : ℝ) (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ),
      RealSym H0 → 0 < γ → γ ≤ γ0 → ξ ≠ 0 → (Z, s) ∈ rootDomain' H0 E γ →
      genAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s ≤
          -(1 + 2 * (j : ℝ)) *
              wNorm 4 (stateData' H0 E γ (Z, s)).mass
                (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev ξ) ^ 4 +
            C2 * wNorm 4 (stateData' H0 E γ (Z, s)).mass
                (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev ξ) ^ 2 *
              (∑ d' ∈ Finset.range (j + 1),
                sqSum (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) d' rev
                  ξ)) +
            C * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 * Real.sqrt γ →
      bracketAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s ≤
          C * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 4 * γ →
      |genAt H0 E γ (fun d => srcR d ξ) Z s| ≤
          CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ * Real.sqrt γ →
      bracketAt H0 E γ (fun d => srcR d ξ) Z s ≤
          CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 * γ →
      (∀ d' ≤ j, normN (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ d' rev ξ ≤ HN d') →
      normF (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ j rev ξ ≤ HF j →
      (gen γ (fun p => ((normF (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ : ℝ) : ℂ))
          (Z, s)).re ≤
        -(1 / 2 + 2 * (j : ℝ) - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 50) *
            normF (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ j rev ξ +
          (1 / 2 + 2 * (j : ℝ) - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 50) *
            HF j / 8 ∧
      ∑ i, ‖noiseCoef γ
          (fun p => ((normF (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ : ℝ) : ℂ))
          (Z, s) i‖ ^ 2 ≤ CH * γ := by
  set K : ℝ := 2 * |C| + |CR| * (5 * |HF j| + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min 1 ((K + 1)⁻¹ ^ 2), 2 * |C| + 8 * HF j ^ 2 * |CR| + 1,
    lt_min one_pos (by positivity), by positivity, ?_⟩
  intro l _ H0 E γ s Cκ sr Z φ rev ξ hH hγ hγ0 hξ hp hgF hbF hgR hbR hY hYF
  obtain ⟨hBc, hκS, hκSB, hgB, hnB, hbRe⟩ := sdiv_B hH hγ hp Cκ sr hξ
  have hXc := sdiv_F_smooth hH hγ hp φ j rev ξ
  have hB := hκS.trans_le hκSB
  have R := srcDiv_ratio hγ _ _ 2 (Z, s) hXc hBc hB
  dsimp only at R
  have hgX := (genAt_eq_gen H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s hH
    hγ hp hXc).1
  have hbX := bracketAt_eq_noise H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z
    s hH hγ hp
  have hfun : (fun p => ((normF (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev ξ : ℝ) : ℂ)) =
      fun p' => ((wNorm 4 (stateData' H0 E γ p').mass
        (zj (stateData' H0 E γ p') (lipW (stateData' H0 E γ p') φ) j rev ξ) ^ 4 /
        srcB (stateData' H0 E γ p') (kappaReg Cκ sr p'.2) ξ ^ (2 : ℝ) : ℝ) : ℂ) := by
    funext p'
    rw [Real.rpow_two]
    rfl
  obtain ⟨hr0, hγr, hrK⟩ := sdiv_gam hK0 hγ hγ0
  have hbX0 : 0 ≤ bracketAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s := by
    rw [hbX]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbR0 : 0 ≤ bracketAt H0 E γ (fun d => srcR d ξ) Z s := by
    rw [← hbRe]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC := sdiv_coef hbX0 hbF (by positivity) hγ
  have hCR := sdiv_coef hbR0 hbR (by positivity) hγ
  have hYd : ∀ d' ≤ j, sqSum (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ)
      d' rev ξ) / srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ≤ HN d' := hY
  have hNs0 : 0 ≤ ∑ d' ∈ Finset.range (j + 1), sqSum (zj (stateData' H0 E γ (Z, s))
      (lipW (stateData' H0 E γ (Z, s)) φ) d' rev ξ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumY : (∑ d' ∈ Finset.range (j + 1), sqSum (zj (stateData' H0 E γ (Z, s))
      (lipW (stateData' H0 E γ (Z, s)) φ) d' rev ξ)) /
        srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ≤
          ∑ d' ∈ Finset.range (j + 1), HN d' := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun d' hd' => hYd d' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd'))
  have hYF' : wNorm 4 (stateData' H0 E γ (Z, s)).mass
      (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev ξ) ^ 4 /
        srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 ≤ HF j := hYF
  have hHFj : 0 ≤ HF j := (div_nonneg (by positivity) (by positivity)).trans hYF'
  have hK' : C + 5 * HF j * CR + (C + CR) ≤ K := by
    rw [hK, abs_of_nonneg hC, abs_of_nonneg hCR, abs_of_nonneg hHFj]
    nlinarith
  have hb1 : srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ (2 : ℝ) =
      srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 2 := Real.rpow_two _
  have hb2 : srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ ((2 : ℝ) + 1) =
      srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 3 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb3 : srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ ((2 : ℝ) + 2) =
      srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ ^ 4 := by
    rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · rw [R.2, hb1, hb2, hb3]
    simp only [Complex.sub_re, Complex.add_re, Complex.div_ofReal_re, Complex.re_ofReal_mul, hnB]
    rw [hgB, ← hgX]
    have hsq := (sdiv_re_sq (fun i => noiseCoef γ
      (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) (Z, s) i)).trans_eq hbRe
    have hcr := sdiv_cross (fun i => noiseCoef γ (fun p' => ((wNorm 4 (stateData' H0 E γ p').mass
      (zj (stateData' H0 E γ p') (lipW (stateData' H0 E γ p') φ) j rev ξ) ^ 4 : ℝ) : ℂ)) (Z, s) i)
      (fun i => noiseCoef γ (fun p' => ((srcR (stateData' H0 E γ p') ξ : ℝ) : ℂ)) (Z, s) i) hB
    rw [hbRe, ← hbX] at hcr
    exact sdiv_F_alg hB hκS.le hκSB (Nat.cast_nonneg j) hC hCR hr0 hγ hγr hrK hK' hgF hgR hsq
      hbR hcr hbF hYF' hNs0 hsumY hHF
  · simp only [R.1, hb1, hnB]
    refine (sdiv_noise _ _ (by positivity) _).trans ?_
    rw [← hbX, hbRe, hb2]
    exact sdiv_F_br hB hC hCR hγ hbF hbR hYF'

/-- (9.16) divided by `B_{η,ξ}`, §9.1.10, for `j ≥ 1` and any
threshold `H > 0`: for `γ` small, at a state of the domain where the drift and bracket bounds
of `A_j` and of `R` at `η` and at `ξ` hold and both components of `A_j/B_{η,ξ}` lie in
`[−H, H]`, each component `X` with `κ = κ_s` satisfies `|drift X + a_sX| ≤ a_sH/8` with the
exact rate `a_s = j/2 − ρ(η)/200 − ρ(ξ)/200`, and the two bracket rates sum to at most
`Cγ`. -/
theorem srcDiv_Adrift (j : ℕ) (hj : 1 ≤ j) (C CR HA : ℝ) (hHA : 0 < HA) :
    ∃ γ0 CH : ℝ, 0 < γ0 ∧ 0 < CH ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ s Cκ sr : ℝ) (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (η ξ : Site l → ℂ),
      RealSym H0 → 0 < γ → γ ≤ γ0 → η ≠ 0 → ξ ≠ 0 → (Z, s) ∈ rootDomain' H0 E γ →
      ‖((genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s +
            (j : ℝ) / 2 * (star η ⬝ᵥ
              (gj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev *ᵥ
                ξ)).re : ℝ) : ℂ) +
          ((genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s +
            (j : ℝ) / 2 * (star η ⬝ᵥ
              (gj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev *ᵥ
                ξ)).im : ℝ) : ℂ) *
            Complex.I‖ ≤
          C * Real.sqrt (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
            srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ) * Real.sqrt γ →
      bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s +
          bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s ≤
        C * (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
          srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ) * γ →
      (∀ v ∈ ({η, ξ} : Set (Site l → ℂ)),
        |genAt H0 E γ (fun d => srcR d v) Z s| ≤
            CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) v * Real.sqrt γ ∧
          bracketAt H0 E γ (fun d => srcR d v) Z s ≤
            CR * srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) v ^ 2 * γ) →
      |(normA (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ j rev η ξ).re| ≤ HA →
      |(normA (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ j rev η ξ).im| ≤ HA →
      |(gen γ (fun p =>
            (((normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).re : ℝ) : ℂ))
            (Z, s)).re +
          ((j : ℝ) / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η / 200 -
              srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 200) *
            (normA (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ j rev η ξ).re| ≤
        ((j : ℝ) / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η / 200 -
            srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 200) * HA / 8 ∧
      |(gen γ (fun p =>
            (((normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).im : ℝ) : ℂ))
            (Z, s)).re +
          ((j : ℝ) / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η / 200 -
              srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 200) *
            (normA (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) φ j rev η ξ).im| ≤
        ((j : ℝ) / 2 - srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η / 200 -
            srcRho (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ / 200) * HA / 8 ∧
      (∑ i, ‖noiseCoef γ (fun p =>
            (((normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).re : ℝ) : ℂ))
            (Z, s) i‖ ^ 2) +
          ∑ i, ‖noiseCoef γ (fun p =>
            (((normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).im : ℝ) : ℂ))
            (Z, s) i‖ ^ 2 ≤ CH * γ := by
  set K : ℝ := 2 * |C| + |CR| * (3 * HA + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min 1 ((49 / 800 * HA / (K + 1)) ^ 2), 2 * |C| + 4 * HA ^ 2 * |CR| + 1,
    lt_min one_pos (by positivity), by positivity, ?_⟩
  intro l _ H0 E γ s Cκ sr Z φ rev η ξ hH hγ hγ0 hη hξ hp hgA hbA hRv hYre hYim
  obtain ⟨hgRη, hbRη⟩ := hRv η (by simp)
  obtain ⟨hgRξ, hbRξ⟩ := hRv ξ (by simp)
  obtain ⟨hcre, hcim⟩ := sdiv_A_smooth hH hγ hp φ j rev η ξ
  obtain ⟨hr0, hγr, hrK⟩ := sdiv_gamc hK0 (by positivity) hγ hγ0
  obtain ⟨-, hκSη, hκSBη, -, -, hbReη⟩ := sdiv_B hH hγ hp Cκ sr hη
  obtain ⟨-, hκSξ, hκSBξ, -, -, -⟩ := sdiv_B hH hγ hp Cκ sr hξ
  have hBη := hκSη.trans_le hκSBη
  have hBξ := hκSξ.trans_le hκSBξ
  have hbre0 : 0 ≤ bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s := by
    rw [bracketAt_eq_noise H0 E γ _ Z s hH hγ hp]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbim0 : 0 ≤ bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s := by
    rw [bracketAt_eq_noise H0 E γ _ Z s hH hγ hp]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbη0 : 0 ≤ bracketAt H0 E γ (fun d => srcR d η) Z s := by
    rw [← hbReη]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC := sdiv_coef (add_nonneg hbre0 hbim0) hbA (mul_pos hBη hBξ) hγ
  have hCR := sdiv_coef hbη0 hbRη (pow_pos hBη 2) hγ
  have hK' : C + 3 * HA * CR + (C + 4 * CR) / 4 ≤ K := by
    rw [hK, abs_of_nonneg hC, abs_of_nonneg hCR]
    nlinarith
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨hure, huim⟩ := sdiv_cpx hgA
  have hnre : ∀ p : (Site l → ℝ) × ℝ,
      (normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).re =
        (star η ⬝ᵥ (gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ)).re /
          Real.sqrt (srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η *
            srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ) := fun p =>
    Complex.div_ofReal_re _ _
  have hnim : ∀ p : (Site l → ℝ) × ℝ,
      (normA (stateData' H0 E γ p) (kappaReg Cκ sr p.2) φ j rev η ξ).im =
        (star η ⬝ᵥ (gj (stateData' H0 E γ p) (lipW (stateData' H0 E γ p) φ) j rev *ᵥ ξ)).im /
          Real.sqrt (srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) η *
            srcB (stateData' H0 E γ p) (kappaReg Cκ sr p.2) ξ) := fun p =>
    Complex.div_ofReal_im _ _
  have hre := sdiv_A_comp hH hγ hp Cκ sr hη hξ
    (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) hcre hJ hC hCR hrK hγr hK' hure
    (by linarith) hgRη hbRη hgRξ hbRξ (by rw [← hnre (Z, s)]; exact hYre)
  have him := sdiv_A_comp hH hγ hp Cκ sr hη hξ
    (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) hcim hJ hC hCR hrK hγr hK' huim
    (by linarith) hgRη hbRη hgRξ hbRξ (by rw [← hnim (Z, s)]; exact hYim)
  simp only [hnre, hnim]
  refine ⟨hre.1, him.1, ?_⟩
  have hP := mul_pos hBη hBξ
  have h2 : 2 * bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s /
        (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
          srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ) +
      2 * bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s /
        (srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) η *
          srcB (stateData' H0 E γ (Z, s)) (kappaReg Cκ sr s) ξ) ≤ 2 * C * γ := by
    rw [← add_div, div_le_iff₀ hP]
    linarith
  have h3 := add_le_add hre.2 him.2
  rw [abs_of_nonneg hC, abs_of_nonneg hCR]
  nlinarith

end Anderson2D.Flow
