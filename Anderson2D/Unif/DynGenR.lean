module

public import Anderson2D.Unif.Legs
public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.RunHyp
public import Anderson2D.Flow.LocalDrift
public import Anderson2D.Flow.White

/-!
# The generator of R' at order zero, (18.6)

For a real input, the Ward identity `R' = γ · srcR` and, on the guard, the generator and the
bracket of `R' = ‖RGξ‖₂²` at order zero.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

section Helpers

variable {l : ℕ} [NeZero l]

/-- The order-zero output `z₀(ξ) = R₀G'ξ` of §9.1.9 is `√𝔪` times `R G ξ` with
`R = diag √(βy)`, for `𝔪 > 0`, `β ≥ 0` and positive `y`; the coordinate `φ` does not enter at
order zero. -/
theorem dynGenR_zj_zero_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 ≤ d.β) (hy : ∀ a, 0 < d.y a)
    (φ : Site l → ℝ) (ξ : Site l → ℂ) :
    zj d (lipW d φ) 0 false ξ = fun x => ((Real.sqrt d.m : ℝ) : ℂ) * ((Rmat d * d.G) *ᵥ ξ) x := by
  funext x
  have hmm : (Real.sqrt d.m) ^ 2 = d.m := Real.sq_sqrt hm.le
  have hs : Real.sqrt (d.h * d.y x) * d.m = Real.sqrt d.m * Real.sqrt (d.β * d.y x) := by
    have h1 : d.h * d.y x = (d.β * d.y x) / d.m := by unfold RespData.h; ring
    rw [h1, Real.sqrt_div (mul_nonneg hβ (hy x).le), div_mul_eq_mul_div,
      div_eq_iff (Real.sqrt_pos.2 hm).ne']
    nlinarith [Real.sqrt_nonneg d.m, Real.sqrt_nonneg (d.β * d.y x)]
  simp only [zj, gj, Function.iterate_zero, id, Bool.false_eq_true, ↓reduceIte, gPr, Rmat,
    ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply,
    smul_eq_mul]
  have := congrArg (fun t : ℝ => (t : ℂ)) hs
  simp only [Complex.ofReal_mul] at this
  linear_combination (((d.G *ᵥ ξ) x)) * this

/-- `N₀ = ‖z₀‖₂² = 𝔪 R'` of (18.6) `[re:dynamics]`: the squared norm of the order-zero output
is `𝔪` times `R' = ‖RGξ‖₂²`. -/
theorem dynGenR_sqSum_zj_zero (d : RespData l) (hm : 0 < d.m) (hβ : 0 ≤ d.β)
    (hy : ∀ a, 0 < d.y a) (φ : Site l → ℝ) (ξ : Site l → ℂ) :
    sqSum (zj d (lipW d φ) 0 false ξ) = d.m * Rq d ξ := by
  rw [sqSum, Rq, l2sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dynGenR_zj_zero_eq d hm hβ hy φ ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hm.le]

/-- `F₀ = ‖z₀‖⁴_{4,c} = 𝔪² F` of (18.6) `[re:dynamics]`: the fourth power of the weighted
`4`-norm of the order-zero output is `𝔪²` times `F = ‖RGξ‖⁴_{4,c}`. -/
theorem dynGenR_wNorm_zj_zero (d : RespData l) (hm : 0 < d.m) (hβ : 0 ≤ d.β)
    (hy : ∀ a, 0 < d.y a) (φ : Site l → ℝ) (ξ : Site l → ℂ) :
    wNorm 4 d.mass (zj d (lipW d φ) 0 false ξ) ^ 4 = d.m ^ 2 * Fq d ξ := by
  have h0 : 0 ≤ ∑ a, d.mass a ^ (1 - (4 : ℝ) / 2) * ‖zj d (lipW d φ) 0 false ξ a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (mul_nonneg (div_nonneg hβ hm.le)
      (sq_nonneg _)) _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [wNorm, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num
  rw [Fq, fourthC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dynGenR_zj_zero_eq d hm hβ hy φ ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt hm.le]
  rw [Real.rpow_neg_one]
  ring

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian with real entries; the
Hamiltonian of the root equation (4.2) at the state `(Z, s)`. -/
theorem dynGenR_ham (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian ∧ ∀ x z, (respHam' H0 Z x z).im = 0 := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- At a state of the domain (§5.1): `𝔪 > 0`, `β > 0`, the root field is a positive root of (4.2),
`G` is the pencil inverse and the analytic gap holds for some `q < 1`. -/
theorem dynGenR_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ (Z, s)).m ∧ 0 < (stateData' H0 E γ (Z, s)).β ∧
      IsPositiveRoot (respHam' H0 Z) E (stateData' H0 E γ (Z, s)).β
        (stateData' H0 E γ (Z, s)).ν ∧
      (stateData' H0 E γ (Z, s)).G = (fieldPencil (respHam' H0 Z) E
        (stateData' H0 E γ (Z, s)).β (stateData' H0 E γ (Z, s)).ν)⁻¹ ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateData' H0 E γ (Z, s)).G
        (stateData' H0 E γ (Z, s)).β) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have hr := (rootField_eq' (p := (Z, s)) hH hν hγ).2
  refine ⟨one_div_pos.2 hγ, mul_pos hγ (Real.exp_pos _), ?_, ?_, q, hν.2.1, hν.2.2.1, ?_⟩
  · change IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s))
    rw [hr]
    exact hν.1
  · change stateG' H0 E γ (Z, s) =
      (fieldPencil (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ (Z, s)))⁻¹
    rw [stateG']
  · change AnalyticGap (analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s)) q
    rw [stateG', hr]
    exact hν.2.2.2

/-- The imaginary part of a complex number from `z − z̄`, used for the Ward identity (§4). -/
private theorem dynamics_scalar_im (z : ℂ) :
    -Complex.I • (2 : ℝ)⁻¹ • (z - star z) = (z.im : ℂ) := by
  rw [Complex.star_def, Complex.sub_conj, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_mul, smul_eq_mul, mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]

open scoped ComplexStarModule in
/-- The Ward identity of §4 at a frozen state: `R' = ‖RGξ‖₂² = Im ξ*Gξ` of (18.6) `[re:dynamics]`,
for a Hermitian `H`, a positive root and `G` the pencil inverse; the input need not be real. -/
theorem dynGenR_ward_data {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ξ : Site l → ℂ) :
    Rq d ξ = (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im := by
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
  have hW := Ward.imaginaryPart_sub_diagonal hHs hGK
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hadj : star ξ ⬝ᵥ (d.Gᴴ *ᵥ ξ) = star (star ξ ⬝ᵥ (d.G *ᵥ ξ)) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have hL : star ξ ⬝ᵥ ((ℑ d.G : Matrix (Site l) (Site l) ℂ) *ᵥ ξ) =
      (((star ξ ⬝ᵥ (d.G *ᵥ ξ)).im : ℝ) : ℂ) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose, smul_mulVec, smul_mulVec, sub_mulVec,
      dotProduct_smul, dotProduct_smul, dotProduct_sub, hadj]
    exact dynamics_scalar_im _
  have hR : star ξ ⬝ᵥ ((d.Gᴴ * diagonal (fun z => (((d.β : ℂ) * d.ν z).im : ℂ)) * d.G) *ᵥ ξ) =
      ((Rq d ξ : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rw [Rq, l2sq]
    push_cast
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Rmat]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hy : 0 ≤ d.y x := (hν.2.2 x).le
    rw [← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), him, ← Complex.ofReal_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hβ.le hy), Complex.star_def, mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  rw [hW] at hL
  exact_mod_cast hR.symm.trans hL

/-- `R_s(ξ) = ξ*Im(G')ξ = 𝔪 · Im ξ*Gξ` of §9.1.9 at a frozen state. -/
theorem dynGenR_srcR_eq (d : RespData l) (ξ : Site l → ℂ) :
    srcR d ξ = d.m * (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im := by
  rw [srcR, gPr, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.im_ofReal_mul]

open Filter Topology in
/-- The generator and the bracket rate of (18.6) `[re:dynamics]` depend only on the germ of the
functional along the states, and are homogeneous of degree `1` and `2` in a constant factor. -/
theorem dynGenR_genAt_congr {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Φ Ψ : RespData l → ℝ}
    (c : ℝ) {Z : Site l → ℝ} {s : ℝ}
    (hΨ : ContDiffAt ℝ 2 (fun p => Ψ (stateData' H0 E γ p)) (Z, s))
    (he : ∀ᶠ p in 𝓝 (Z, s), Φ (stateData' H0 E γ p) = c * Ψ (stateData' H0 E γ p)) :
    genAt H0 E γ Φ Z s = c * genAt H0 E γ Ψ Z s ∧
      bracketAt H0 E γ Φ Z s = c ^ 2 * bracketAt H0 E γ Ψ Z s := by
  have hZ : (fun Z' => Φ (stateData' H0 E γ (Z', s))) =ᶠ[𝓝 Z]
      fun Z' => c * Ψ (stateData' H0 E γ (Z', s)) :=
    ((continuous_id.prodMk continuous_const).tendsto' Z (Z, s) (by simp)).eventually he
  have hs : (fun t => Φ (stateData' H0 E γ (Z, t))) =ᶠ[𝓝 s]
      fun t => c * Ψ (stateData' H0 E γ (Z, t)) :=
    ((continuous_const.prodMk continuous_id).tendsto' s (Z, s) (by simp)).eventually he
  have hΨZ : ContDiffAt ℝ 2 (fun Z' => Ψ (stateData' H0 E γ (Z', s))) Z :=
    ContDiffAt.comp (f := fun Z' : Site l → ℝ => (Z', s)) Z hΨ
      (contDiffAt_id.prodMk contDiffAt_const)
  have hΨs : DifferentiableAt ℝ (fun t => Ψ (stateData' H0 E γ (Z, t))) s :=
    (ContDiffAt.comp (f := fun t : ℝ => (Z, t)) s hΨ
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hΨZd : DifferentiableAt ℝ (fun Z' => Ψ (stateData' H0 E γ (Z', s))) Z :=
    hΨZ.differentiableAt (by norm_num)
  have hf : ∀ Φ : RespData l → ℝ, fOf H0 E γ Φ s = fun Z' => Φ (stateData' H0 E γ (Z', s)) :=
    fun _ => rfl
  refine ⟨?_, ?_⟩
  · simp only [genAt, laplacianAt, hf]
    simp only [fOf]
    rw [hs.deriv_eq, deriv_const_mul c hΨs, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]
    have := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c) hΨZ
    simp only [smul_eq_mul] at this
    rw [this]
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  · simp only [bracketAt, hf]
    rw [hZ.fderiv_eq, fderiv_const_mul hΨZd c]
    simp only [smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring

/-- The Ward identity `R' = γ · srcR` of (18.6) `[re:dynamics]` on the domain, for a real
symmetric base matrix. -/
theorem dynGenR_ward_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    Rq (stateData' H0 E γ (Z, s)) ξ = γ * srcR (stateData' H0 E γ (Z, s)) ξ := by
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  rw [dynGenR_ward_data (dynGenR_ham H0 hH Z).1 _ hβ hν hG ξ, dynGenR_srcR_eq]
  have h1 : (stateData' H0 E γ (Z, s)).m = 1 / γ := rfl
  rw [h1, ← mul_assoc, mul_one_div_cancel hγ.ne', one_mul]

/-- `srcR` is `C²` along the states at a state of the domain. -/
theorem dynGenR_srcR_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {p : (Site l → ℝ) × ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 2 (fun p' => srcR (stateData' H0 E γ p') ξ) p := by
  have hg := fun x => sgen_gEnt_smooth (H0 := H0) (E := E) (γ := γ) hH hγ hp 0 0 false ξ x
  have hA : ContDiffAt ℝ 2 (fun p' => ∑ x, star (ξ x) * gEnt H0 E γ 0 0 false ξ x p') p :=
    ContDiffAt.sum fun x _ => (contDiffAt_const (c := star (ξ x))).mul (hg x)
  have := Complex.imCLM.contDiff.contDiffAt.comp p hA
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p' => ?_)
  simp [srcR, gEnt, gj, dotProduct]

omit [NeZero l] in
/-- A real input is fixed by `star`. -/
theorem dynGenR_star_real {ξ : Site l → ℂ} (h : ∀ x, (ξ x).im = 0) : star ξ = ξ := by
  funext x
  rw [Pi.star_apply, Complex.star_def]
  exact Complex.conj_eq_iff_im.2 (h x)

/-- For a symmetric matrix and a real input, the input moves across the pairing. -/
theorem dynGenR_pair {M : Matrix (Site l) (Site l) ℂ} (hM : Mᵀ = M) {ξ : Site l → ℂ}
    (hξ : star ξ = ξ) (u : Site l → ℂ) : star ξ ⬝ᵥ (M *ᵥ u) = (M *ᵥ ξ) ⬝ᵥ u := by
  have : star ξ ᵥ* M = M *ᵥ ξ := by
    conv_lhs => rw [← hM]
    rw [vecMul_transpose, hξ]
  rw [dotProduct_mulVec, this]

/-- A diagonal matrix moves across the bilinear pairing. -/
theorem dynGenR_diag_pair (r v w : Site l → ℂ) :
    v ⬝ᵥ (diagonal r *ᵥ w) = (diagonal r *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The resolvent of a positive root is symmetric. -/
theorem dynGenR_G_symm {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) : d.Gᵀ = d.G := by
  ext x z
  rw [transpose_apply, hG]
  exact root_resolvent_symm hH hHr hν.1 x z

/-- The order-zero output as a matrix-vector product. -/
theorem dynGenR_zj_eq_mulVec (d : RespData l) (φ : Site l → ℝ) (ξ : Site l → ℂ) :
    zj d (lipW d φ) 0 false ξ = rootR d *ᵥ (gPr d *ᵥ ξ) := by
  funext x
  simp [zj, rootR, mulVec_diagonal, gj]

/-- The drift insertion at order zero of §9.1.9: for symmetric `G`, a real input and
`‖𝒱‖ ≤ t₂`, `|ξ*G'R₀𝒱R₀G'ξ| ≤ t₂ ‖R₀G'ξ‖₂² = t₂ 𝔪 R'`. -/
theorem dynGenR_drift_bound (d : RespData l) (hm : 0 < d.m) (hβ : 0 ≤ d.β)
    (hy : ∀ a, 0 < d.y a) (hGs : d.Gᵀ = d.G) {ξ : Site l → ℂ} (hξ : ∀ x, (ξ x).im = 0)
    {t₂ : ℝ} (ht₂ : 0 ≤ t₂) (hV : OpNormLe d.Vc t₂) :
    ‖star ξ ⬝ᵥ (driftG d *ᵥ ξ)‖ ≤ t₂ * (d.m * Rq d ξ) := by
  have hGp : (gPr d)ᵀ = gPr d := by
    rw [gPr, transpose_smul, hGs]
  set w : Site l → ℂ := zj d (lipW d 0) 0 false ξ with hw
  have hS : sqSum w = d.m * Rq d ξ := dynGenR_sqSum_zj_zero d hm hβ hy 0 ξ
  have hT : star ξ ⬝ᵥ (driftG d *ᵥ ξ) = w ⬝ᵥ (d.Vc *ᵥ w) := by
    rw [driftG, hw, dynGenR_zj_eq_mulVec]
    simp only [← mulVec_mulVec]
    rw [dynGenR_pair hGp (dynGenR_star_real hξ)]
    exact dynGenR_diag_pair _ _ _
  rw [hT, ← hS]
  have hCS : (∑ a, ‖w a‖ * ‖(d.Vc *ᵥ w) a‖) ^ 2 ≤ sqSum w * ∑ a, ‖(d.Vc *ᵥ w) a‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hS0 : 0 ≤ sqSum w := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hVw := hV w
  have hX : ∑ a, ‖w a‖ * ‖(d.Vc *ᵥ w) a‖ ≤ t₂ * sqSum w := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg ht₂ hS0)).1 ?_
    calc (∑ a, ‖w a‖ * ‖(d.Vc *ᵥ w) a‖) ^ 2 ≤ sqSum w * ∑ a, ‖(d.Vc *ᵥ w) a‖ ^ 2 := hCS
      _ ≤ sqSum w * (t₂ ^ 2 * sqSum w) := mul_le_mul_of_nonneg_left hVw hS0
      _ = (t₂ * sqSum w) ^ 2 := by ring
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hX
  rw [norm_mul]

/-- `|(R₀Gξ)_a|² = βy_a |(Gξ)_a|²`. -/
theorem dynGenR_RG_sq (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ a, 0 < d.y a) (ξ : Site l → ℂ)
    (a : Site l) : ‖((Rmat d * d.G) *ᵥ ξ) a‖ ^ 2 = d.β * d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2 := by
  rw [Rmat, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (mul_nonneg hβ (hy a).le)]

/-- The noise insertion at order zero of §9.1.9: for symmetric `G` and a real input,
`ξ*(−G'[hyΞ_i]G')ξ = −∑_a c_a f_a Ξ(i)_a` with `f_a = (G'ξ)_a²/y_a`. -/
theorem dynGenR_noise_eq (d : RespData l) (hy : ∀ a, 0 < d.y a) (hGs : d.Gᵀ = d.G)
    {ξ : Site l → ℂ} (hξ : ∀ x, (ξ x).im = 0) (i : Site l) :
    star ξ ⬝ᵥ (noiseG d i *ᵥ ξ) =
      -∑ a, ((d.mass a : ℝ) : ℂ) * (((d.m : ℂ) * (d.G *ᵥ ξ) a) ^ 2 / (d.y a : ℂ)) * d.ξ i a := by
  have hGp : (gPr d)ᵀ = gPr d := by
    rw [gPr, transpose_smul, hGs]
  have hg : ∀ a, (gPr d *ᵥ ξ) a = (d.m : ℂ) * (d.G *ᵥ ξ) a := fun a => by
    simp [gPr, smul_mulVec]
  rw [noiseG, neg_mulVec, dotProduct_neg]
  congr 1
  rw [← mulVec_mulVec, ← mulVec_mulVec, dynGenR_pair hGp (dynGenR_star_real hξ)]
  simp only [dotProduct, mulVec_diagonal, hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hya : (d.y a : ℂ) ≠ 0 := by exact_mod_cast (hy a).ne'
  simp only [RespData.mass]
  push_cast
  field_simp

/-- `∑_a c_a |f_a|² = 𝔪² F` of (18.6) `[re:dynamics]` for `f_a = (G'ξ)_a²/y_a`. -/
theorem dynGenR_f_sum (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) :
    ∑ a, d.mass a * ‖((d.m : ℂ) * (d.G *ᵥ ξ) a) ^ 2 / (d.y a : ℂ)‖ ^ 2 = d.m ^ 2 * Fq d ξ := by
  rw [Fq, fourthC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h4 : ‖((Rmat d * d.G) *ᵥ ξ) a‖ ^ 4 = (d.β * d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2) ^ 2 := by
    rw [← dynGenR_RG_sq d hβ.le hy ξ a]
    ring
  rw [h4]
  have hya := hy a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : d.mass a = d.h * d.y a ^ 2 := rfl
  have hhm : d.β = d.h * d.m := by
    simp only [RespData.h]
    field_simp
  rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hm, abs_of_pos hya, hmass, hhm]
  field_simp

/-- At order zero the generator of the pairing `ξ*G'ξ` is `ξ*(G'R₀𝒱R₀G')ξ`. -/
theorem dynGenR_gen_sum {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ) :
    ∑ x, star (ξ x) * gen γ (gEnt H0 E γ 0 0 false ξ x) (Z, s) =
      star ξ ⬝ᵥ (driftG (stateData' H0 E γ (Z, s)) *ᵥ ξ) := by
  simp only [gEnt_gen H0 E γ Z s hH hγ hp 0 0 false ξ, Nat.cast_zero, zero_div, neg_zero,
    zero_mul, zero_add, Function.iterate_zero, id, Bool.false_eq_true, ↓reduceIte, dotProduct,
    Pi.star_apply]

/-- At order zero the noise of the pairing `ξ*G'ξ` in the direction `i` is
`ξ*(−G'[hyΞ_i]G')ξ`. -/
theorem dynGenR_noise_sum {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (ξ : Site l → ℂ)
    (i : Site l) :
    ∑ x, star (ξ x) * noiseCoef γ (gEnt H0 E γ 0 0 false ξ x) (Z, s) i =
      star ξ ⬝ᵥ (noiseG (stateData' H0 E γ (Z, s)) i *ᵥ ξ) := by
  simp only [gEnt_noise H0 E γ Z s hH hγ hp 0 0 false ξ, Function.iterate_zero, id,
    Bool.false_eq_true, ↓reduceIte, dotProduct, Pi.star_apply]

/-- `F = ‖RGξ‖⁴_{4,c}` is nonnegative at a state with positive `y` and `h ≥ 0`. -/
theorem dynGenR_Fq_nonneg (d : RespData l) (hm : 0 < d.m) (hβ : 0 ≤ d.β) (ξ : Site l → ℂ) :
    0 ≤ Fq d ξ :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity)
    (mul_nonneg (div_nonneg hβ hm.le) (sq_nonneg _))

/-- `R' = ‖RGξ‖₂²` is nonnegative. -/
theorem dynGenR_Rq_nonneg (d : RespData l) (ξ : Site l → ℂ) : 0 ≤ Rq d ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end Helpers

/-- generator and bracket of `R'` at order zero, on the guard. -/
theorem dynamics_genR (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) :
    ∃ Cs₁ : ℝ, 0 < Cs₁ ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ : ℝ) (g : GridNodes n) (k : ℕ) (Z : Site l → ℝ) (ξ : Site l → ℂ),
      RealSym H0 → 0 < γ → γ ≤ 1 →
      Z ∈ respGuardSet' H0 E γ gp.q gp.J gp.Ac gp.KV gp.K40 ((l : ℝ) ^ 2) 40 g k →
      (∀ x, (ξ x).im = 0) →
      let d := stateData' H0 E γ (Z, gridTime g k)
      |genAt H0 E γ (fun d' => Rq d' ξ) Z (gridTime g k)| ≤
          Cs₁ * Real.sqrt γ * Rq d ξ ∧
        bracketAt H0 E γ (fun d' => Rq d' ξ) Z (gridTime g k) ≤ Cs₁ * γ * Fq d ξ := by
  obtain ⟨hq0, hq1, hJ, -⟩ := hgp
  obtain ⟨Cs, hCs, hsup⟩ := resp_supNorm gp.q gp.KV gp.K40 ⟨hq0.le, hq1⟩
  have h1q : 0 < 1 - gp.q := sub_pos.2 hq1
  have hCsJ : 0 < Cs * gp.J := mul_pos hCs (by linarith)
  refine ⟨max (Cs * gp.J) (((1 - gp.q) ^ 2)⁻¹), lt_max_of_lt_left hCsJ, ?_⟩
  intro l _ n H0 E γ g k Z ξ hH hγ _ hZ hξ d
  have hZ8 := i9_guard_order H0 E γ gp.q gp.J gp.Ac gp.KV gp.K40 ((l : ℝ) ^ 2) hγ g k hZ
  obtain ⟨hdom, hguard, -⟩ := hZ
  obtain ⟨-, hguard8, -⟩ := hZ8
  set s := gridTime g k with hs
  obtain ⟨hm, hβ, hν, hG, -⟩ := dynGenR_state H0 E γ Z s hH hγ hdom
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGs := dynGenR_G_symm hHh hHr d hν hG
  have hγm : γ * d.m = 1 := by
    change γ * (1 / γ) = 1
    exact mul_one_div_cancel hγ.ne'
  -- the germ comparison with `srcR`
  have hopen := ((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1
  have hev : ∀ᶠ p in nhds (Z, s), p ∈ rootDomain' H0 E γ := hopen.mem_nhds hdom
  have he : ∀ᶠ p in nhds (Z, s), Rq (stateData' H0 E γ p) ξ = γ * srcR (stateData' H0 E γ p) ξ :=
    hev.mono fun p hp => dynGenR_ward_state hH hγ hp ξ
  obtain ⟨hgc, hbc⟩ := dynGenR_genAt_congr (Φ := fun d' => Rq d' ξ) (Ψ := fun d' => srcR d' ξ)
    γ (dynGenR_srcR_smooth hH hγ hdom ξ) he
  obtain ⟨hAre, hAim, hAbr⟩ := srcA_genAt H0 E γ Z s hH hγ hdom 0 0 false ξ ξ
  have hΨg : genAt H0 E γ (fun d' => srcR d' ξ) Z s =
      (star ξ ⬝ᵥ (driftG d *ᵥ ξ)).im := by
    refine hAim.trans ?_
    rw [dynGenR_gen_sum hH hγ hdom ξ]
  -- constants
  obtain ⟨-, t₁, t₂, ht₂, hsum, hv, hV⟩ :=
    hsup l (respHam' H0 Z) E gp.J gp.Ac d hHh hHr hβ hm hJ hν hG hguard8
  have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hv 0)
  have hsm : Real.sqrt d.m = 1 / Real.sqrt γ := by
    change Real.sqrt (1 / γ) = _
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have ht₂' : t₂ ≤ Cs * gp.J * Real.sqrt γ := by
    have : t₂ ≤ Cs * gp.J / Real.sqrt d.m := by linarith
    rw [hsm] at this
    calc t₂ ≤ Cs * gp.J / (1 / Real.sqrt γ) := this
      _ = Cs * gp.J * Real.sqrt γ := by field_simp
  have hRq := dynGenR_Rq_nonneg d ξ
  have hFq := dynGenR_Fq_nonneg d hm hβ.le ξ
  refine ⟨?_, ?_⟩
  · rw [hgc, hΨg, abs_mul, abs_of_pos hγ]
    have hdr := dynGenR_drift_bound d hm hβ.le hy hGs hξ ht₂ hV
    have h1 : |(star ξ ⬝ᵥ (driftG d *ᵥ ξ)).im| ≤ t₂ * (d.m * Rq d ξ) :=
      (Complex.abs_im_le_norm _).trans hdr
    calc γ * |(star ξ ⬝ᵥ (driftG d *ᵥ ξ)).im| ≤ γ * (t₂ * (d.m * Rq d ξ)) :=
          mul_le_mul_of_nonneg_left h1 hγ.le
      _ = t₂ * Rq d ξ := by linear_combination (t₂ * Rq d ξ) * hγm
      _ ≤ Cs * gp.J * Real.sqrt γ * Rq d ξ :=
          mul_le_mul_of_nonneg_right ht₂' hRq
      _ ≤ max (Cs * gp.J) (((1 - gp.q) ^ 2)⁻¹) * Real.sqrt γ * Rq d ξ := by
          gcongr
          exact le_max_left _ _
  · rw [hbc]
    have hbnn : 0 ≤ bracketAt H0 E γ
        (fun d' => (star ξ ⬝ᵥ (gj d' (lipW d' 0) 0 false *ᵥ ξ)).re) Z s :=
      mul_nonneg (mul_pos hγ (Real.exp_pos _)).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hΨb : bracketAt H0 E γ (fun d' => srcR d' ξ) Z s ≤
        ∑ i, ‖∑ x, star (ξ x) * noiseCoef γ (gEnt H0 E γ 0 0 false ξ x) (Z, s) i‖ ^ 2 := by
      calc bracketAt H0 E γ (fun d' => srcR d' ξ) Z s ≤
          bracketAt H0 E γ (fun d' => (star ξ ⬝ᵥ (gj d' (lipW d' 0) 0 false *ᵥ ξ)).re) Z s +
            bracketAt H0 E γ (fun d' => (star ξ ⬝ᵥ (gj d' (lipW d' 0) 0 false *ᵥ ξ)).im) Z s :=
          le_add_of_nonneg_left hbnn
        _ = _ := hAbr
    have hwhite := (resp_white hHh hHr d hm hβ hν hG ⟨hq0.le, hq1⟩ hguard.1).1
      (fun a => ((d.m : ℂ) * (d.G *ᵥ ξ) a) ^ 2 / (d.y a : ℂ))
    rw [dynGenR_f_sum d hm hβ hy ξ] at hwhite
    have hnoise : ∑ i, ‖∑ x, star (ξ x) * noiseCoef γ (gEnt H0 E γ 0 0 false ξ x) (Z, s) i‖ ^ 2 =
        ∑ j, ‖∑ a, ((d.mass a : ℝ) : ℂ) * (((d.m : ℂ) * (d.G *ᵥ ξ) a) ^ 2 / (d.y a : ℂ)) *
          d.ξ j a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dynGenR_noise_sum hH hγ hdom ξ i, dynGenR_noise_eq d hy hGs hξ i, norm_neg]
    rw [hnoise] at hΨb
    have hfin : γ ^ 2 * (d.m ^ 2 * Fq d ξ / (d.m * (1 - gp.q) ^ 2)) =
        γ * Fq d ξ * ((1 - gp.q) ^ 2)⁻¹ := by
      have hmne : d.m ≠ 0 := hm.ne'
      field_simp
      rw [hγm, one_mul]
    calc γ ^ 2 * bracketAt H0 E γ (fun d' => srcR d' ξ) Z s
        ≤ γ ^ 2 * (d.m ^ 2 * Fq d ξ / (d.m * (1 - gp.q) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hΨb.trans hwhite) (sq_nonneg γ)
      _ = γ * Fq d ξ * ((1 - gp.q) ^ 2)⁻¹ := hfin
      _ ≤ γ * Fq d ξ * max (Cs * gp.J) (((1 - gp.q) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hγ.le hFq)
      _ = max (Cs * gp.J) (((1 - gp.q) ^ 2)⁻¹) * γ * Fq d ξ := by ring

end Anderson2D.Unif
