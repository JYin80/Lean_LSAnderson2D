module

public import AndersonEdge.Discard.Objects
public import AndersonEdge.Sources.RateF
public import AndersonEdge.Sources.RateN

/-!
# The root of the fourth power for one column

The one-column step of (37.1) [eq:L22]: the generator and the bracket of a finite sum and of a root
`√(Φ + e²)`, and the drift `−(j + 1/2)` of `b_j = √(f_j + e²)`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The functional is three times continuously differentiable at the state `(Z, s)`. -/
def SmoothAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ) (Z : Site l → ℝ)
    (s : ℝ) : Prop := ContDiffAt ℝ 3 (fun p => Φ (stateData' H0 E γ p)) (Z, s)

/-! ### The entries of the data of a state -/

/-- `(∂^jM)_xz = (w_x − w_z)^j M_xz`. -/
private theorem column_iter_apply (w : Site l → ℝ) (j : ℕ) (M : Matrix (Site l) (Site l) ℂ)
    (x z : Site l) : derIter w j M x z = ((w x - w z : ℝ) : ℂ) ^ j * M x z := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    have e : derIter w (j + 1) M = der w (derIter w j M) :=
      Function.iterate_succ_apply' (der w) j M
    rw [e]
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- At a state of the root domain `𝔪`, `β_s` and every `y_x` are positive. -/
private theorem column_positive {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).m ∧ 0 < (stateData' H0 E γ p).β ∧
      ∀ x, 0 < (stateData' H0 E γ p).y x := by
  obtain ⟨-, -, hm, hβ, hroot, -⟩ := commOps_root (Z := p.1) (s := p.2) hH hγ hp
  exact ⟨hm, hβ, hroot.2.2⟩

/-- At a state of the root domain every mass is positive. -/
private theorem column_mass_pos {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (x : Site l) : 0 < (stateData' H0 E γ p).mass x := by
  obtain ⟨hm, hβ, hy⟩ := column_positive hH hγ hp
  exact mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-- Every component of the root field is smooth at a state of the root domain. -/
private theorem column_smooth_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (x : Site l) : ContDiffAt ℝ 3 (fun q => rootField' H0 E γ q x) p := by
  obtain ⟨hopen, hsm⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have h := (hsm.contDiffAt (hopen.mem_nhds hp)).of_le (m := 3)
    (by exact WithTop.coe_le_coe.2 le_top)
  exact contDiffAt_pi.1 h x

/-- `β_s = γe^{−s}` is smooth in the state. -/
private theorem column_smooth_beta (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 3 (fun q : (Site l → ℝ) × ℝ => remVar γ q.2) p := by
  unfold remVar
  fun_prop

/-- A determinant of smooth entries is smooth. -/
private theorem column_smooth_det {n : Type} [Fintype n] [DecidableEq n]
    {M : (Site l → ℝ) × ℝ → Matrix n n ℂ} {p : (Site l → ℝ) × ℝ}
    (h : ∀ i j, ContDiffAt ℝ 3 (fun q => M q i j) p) :
    ContDiffAt ℝ 3 (fun q => (M q).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)

/-- Every entry of the pencil of (4.2) is smooth at a state of the root domain. -/
private theorem column_smooth_pencil {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (i k : Site l) : ContDiffAt ℝ 3 (fun q => fieldPencil (respHam' H0 q.1) E (remVar γ q.2)
      (rootField' H0 E γ q) i k) p := by
  unfold fieldPencil respHam'
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
  by_cases h : i = k
  · simp only [h, ite_true]
    have hZ : ContDiffAt ℝ 3 (fun q : (Site l → ℝ) × ℝ => ((q.1 k : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.1 contDiffAt_fst k)
    have hβ : ContDiffAt ℝ 3 (fun q : (Site l → ℝ) × ℝ => ((remVar γ q.2 : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p (column_smooth_beta γ p)
    exact ((contDiffAt_const.add hZ).sub contDiffAt_const).sub
      (hβ.mul (column_smooth_root hH hγ hp k))
  · simp only [h, ite_false, mul_zero, add_zero, sub_zero]
    exact contDiffAt_const

/-- Every entry of the resolvent is smooth at a state of the root domain. -/
private theorem column_smooth_res {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (x z : Site l) : ContDiffAt ℝ 3 (fun q => (stateData' H0 E γ q).G x z) p := by
  have hdet : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2)
      (rootField' H0 E γ p)).det ≠ 0 := by
    obtain ⟨-, -, -, -, hroot, -⟩ := commOps_root (Z := p.1) (s := p.2) hH hγ hp
    exact hroot.1.ne_zero
  have hP := column_smooth_pencil hH hγ hp
  have hA : ContDiffAt ℝ 3 (fun q => (fieldPencil (respHam' H0 q.1) E (remVar γ q.2)
      (rootField' H0 E γ q)).adjugate x z) p := by
    simp only [Matrix.adjugate_apply]
    refine column_smooth_det fun a b => ?_
    simp only [Matrix.updateRow_apply]
    by_cases h : a = z
    · simp only [h, ite_true]
      exact contDiffAt_const
    · simp only [h, ite_false]
      exact hP a b
  have e : (fun q => (stateData' H0 E γ q).G x z) = fun q =>
      (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (rootField' H0 E γ q)).det⁻¹ *
        (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (rootField' H0 E γ q)).adjugate x z := by
    funext q
    have h : (stateData' H0 E γ q).G =
        (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (rootField' H0 E γ q))⁻¹ := rfl
    rw [h, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  exact ((column_smooth_det hP).inv hdet).mul hA

/-- `y_x = Im ν_x` is smooth at a state of the root domain. -/
private theorem column_smooth_y {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (x : Site l) : ContDiffAt ℝ 3 (fun q => (stateData' H0 E γ q).y x) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (column_smooth_root hH hγ hp x)

/-- `h = β_s/𝔪` is smooth in the state. -/
private theorem column_smooth_h (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : ContDiffAt ℝ 3 (fun q => (stateData' H0 E γ q).h) p :=
  (column_smooth_beta γ p).div_const (1 / γ)

/-- Every entry of `∂^jG`, in both orientations, is smooth at a state of the root domain. -/
private theorem column_smooth_der {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (x z : Site l) :
    ContDiffAt ℝ 3 (fun q => srcDer (stateData' H0 E γ q) φ j rev x z) p := by
  have hh : (stateData' H0 E γ p).h ≠ 0 := by
    obtain ⟨hm, hβ, -⟩ := column_positive hH hγ hp
    exact (div_pos hβ hm).ne'
  have hw : ∀ a, ContDiffAt ℝ 3
      (fun q => ((lipW (stateData' H0 E γ q) φ a : ℝ) : ℂ)) p := fun a =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (((column_smooth_h H0 E γ p).sqrt hh).mul contDiffAt_const)
  have hM : ContDiffAt ℝ 3 (fun q => (if rev then ((stateData' H0 E γ q).G)ᴴ
      else (stateData' H0 E γ q).G) x z) p := by
    cases rev
    · exact column_smooth_res hH hγ hp x z
    · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p
        (column_smooth_res hH hγ hp z x)
  simp only [srcDer, column_iter_apply, Complex.ofReal_sub]
  exact (((hw x).sub (hw z)).pow j).mul hM

/-- Every component of `∂^jGξ` is smooth at a state of the root domain. -/
private theorem column_smooth_vec {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (x : Site l) :
    ContDiffAt ℝ 3 (fun q => (srcDer (stateData' H0 E γ q) φ j rev *ᵥ ξ) x) p := by
  simp only [mulVec, dotProduct]
  exact ContDiffAt.sum fun z _ =>
    (column_smooth_der hH hγ hp φ j rev x z).mul contDiffAt_const

/-- The component of the output is `√(β_s y_x)(∂^jGξ)_x`. -/
private theorem column_out_apply (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (x : Site l) :
    srcOut d φ j rev ξ x = ((√(d.β * d.y x) : ℝ) : ℂ) * (srcDer d φ j rev *ᵥ ξ) x := by
  unfold srcOut Rmat
  rw [← mulVec_mulVec, mulVec_diagonal]

/-- Every component of an output is smooth at a state of the root domain. -/
private theorem column_smooth_out {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (x : Site l) :
    ContDiffAt ℝ 3 (fun q => srcOut (stateData' H0 E γ q) φ j rev ξ x) p := by
  simp only [column_out_apply]
  have h0 : (stateData' H0 E γ p).β * (stateData' H0 E γ p).y x ≠ 0 := by
    obtain ⟨-, hβ, hy⟩ := column_positive hH hγ hp
    exact (mul_pos hβ (hy x)).ne'
  have hr : ContDiffAt ℝ 3 (fun q => √((stateData' H0 E γ q).β * (stateData' H0 E γ q).y x)) p :=
    ((column_smooth_beta γ p).mul (column_smooth_y hH hγ hp x)).sqrt h0
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp p hr
  exact hc.mul (column_smooth_vec hH hγ hp φ j rev ξ x)

/-- `‖v‖⁴_{4,c} = ∑_a c_a⁻¹|v_a|⁴` for positive masses. -/
private theorem column_wNorm_four {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ a, (c a)⁻¹ * (‖v a‖ ^ 2) ^ 2 := by
  have h0 : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0,
    show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, ← pow_mul,
    show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-! ### Smoothness of the functionals -/

/-- `N_j` is smooth at a state of the root domain. -/
private theorem column_smooth_outN {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 3 (fun q => outN (stateData' H0 E γ q) φ j rev ξ) p := by
  unfold outN l2sq
  exact ContDiffAt.sum fun x _ => (column_smooth_out hH hγ hp φ j rev ξ x).norm_sq ℝ

/-- `f_j` is smooth at a state of the root domain, also where the output vanishes. -/
private theorem column_smooth_outF {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    ContDiffAt ℝ 3 (fun q => outF (stateData' H0 E γ q) φ j rev ξ) p := by
  have h1 : ContDiffAt ℝ 3 (fun q => ∑ x, ((stateData' H0 E γ q).mass x)⁻¹ *
      (‖srcOut (stateData' H0 E γ q) φ j rev ξ x‖ ^ 2) ^ 2) p := by
    refine ContDiffAt.sum fun x _ => ?_
    have hm : ContDiffAt ℝ 3 (fun q => (stateData' H0 E γ q).mass x) p :=
      (column_smooth_h H0 E γ p).mul ((column_smooth_y hH hγ hp x).pow 2)
    exact (hm.inv (column_mass_pos hH hγ hp x).ne').mul
      (((column_smooth_out hH hγ hp φ j rev ξ x).norm_sq ℝ).pow 2)
  refine h1.congr_of_eventuallyEq ?_
  obtain ⟨hopen, -⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  filter_upwards [hopen.mem_nhds hp] with q hq
  unfold outF
  exact column_wNorm_four (column_mass_pos hH hγ hq) _

/-- The real and imaginary parts of a pairing are smooth at a state of the root domain. -/
private theorem column_smooth_pair {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (φ : Site l → ℝ) (j : ℕ) (rev im : Bool) (η ξ : Site l → ℂ) :
    ContDiffAt ℝ 3 (fun q => partC im (srcPair (stateData' H0 E γ q) φ j rev η ξ)) p := by
  have h : ContDiffAt ℝ 3 (fun q => srcPair (stateData' H0 E γ q) φ j rev η ξ) p :=
    ContDiffAt.sum fun x _ => contDiffAt_const.mul (column_smooth_vec hH hγ hp φ j rev ξ x)
  cases im
  · exact Complex.reCLM.contDiff.contDiffAt.comp p h
  · exact Complex.imCLM.contDiff.contDiffAt.comp p h

/-- The regularizer is smooth at a state of the root domain. -/
private theorem column_smooth_reg {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hH : RealSym H0) (hγ : 0 < γ) (hp : p ∈ rootDomain' H0 E γ)
    (κ₀ lam : ℝ) : ContDiffAt ℝ 3 (fun q => regOf κ₀ lam (stateData' H0 E γ q)) p := by
  obtain ⟨hm, hβ, -⟩ := column_positive hH hγ hp
  have h : ContDiffAt ℝ 3
      (fun q => (stateData' H0 E γ q).m * (stateData' H0 E γ q).β) p :=
    (contDiffAt_const (c := 1 / γ)).mul (column_smooth_beta γ p)
  exact contDiffAt_const.mul (h.rpow_const_of_ne (mul_pos hm hβ).ne')

/-- The outputs, the pairings and the regularizer are smooth at a state of the root domain. -/
theorem out_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) (φ : Site l → ℝ) (j : ℕ)
    (rev im : Bool) (η ξ : Site l → ℂ) (κ₀ lam : ℝ) :
    SmoothAt H0 E γ (fun d => outN d φ j rev ξ) Z s ∧
      SmoothAt H0 E γ (fun d => outF d φ j rev ξ) Z s ∧
      SmoothAt H0 E γ (fun d => partC im (srcPair d φ j rev η ξ)) Z s ∧
      SmoothAt H0 E γ (fun d => regOf κ₀ lam d) Z s :=
  ⟨column_smooth_outN hH hγ hp φ j rev ξ, column_smooth_outF hH hγ hp φ j rev ξ,
    column_smooth_pair hH hγ hp φ j rev im η ξ, column_smooth_reg hH hγ hp κ₀ lam⟩

/-- The gradient of a functional in the potential, in the coordinates of the noise. -/
def gradAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ) (Z : Site l → ℝ)
    (s : ℝ) (x : Site l) : ℝ := fderiv ℝ (fOf H0 E γ Φ s) Z (Pi.single x 1)

/-! ### Derivatives along curves -/

open Filter Topology

/-- The first and second derivative of a function along a curve. -/
private theorem column_curve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → ℝ}
    {φ : ℝ → X} {a : ℝ} (hg : ContDiffAt ℝ 3 g (φ a)) (hφ : ContDiffAt ℝ 3 φ a) :
    deriv (fun t => g (φ t)) a = fderiv ℝ g (φ a) (deriv φ a) ∧
      deriv (deriv fun t => g (φ t)) a =
        fderiv ℝ (fderiv ℝ g) (φ a) (deriv φ a) (deriv φ a) +
          fderiv ℝ g (φ a) (deriv (deriv φ) a) := by
  have h1 : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ φ t :=
    (hφ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have h2 : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ g (φ t) :=
    hφ.continuousAt.eventually
      ((hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp))
  have h3 : deriv (fun t => g (φ t)) =ᶠ[𝓝 a] fun t => fderiv ℝ g (φ t) (deriv φ t) := by
    filter_upwards [h1, h2] with t ht1 ht2
    exact (ht2.hasFDerivAt.comp_hasDerivAt t ht1.hasDerivAt).deriv
  refine ⟨h3.eq_of_nhds, ?_⟩
  have hc : HasDerivAt (fun t => fderiv ℝ g (φ t))
      (fderiv ℝ (fderiv ℝ g) (φ a) (deriv φ a)) a :=
    ((hg.fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt a h1.self_of_nhds.hasDerivAt
  have hu : DifferentiableAt ℝ (deriv φ) a := by
    have e : deriv φ = fun t => fderiv ℝ φ t 1 :=
      funext fun t => fderiv_apply_one_eq_deriv.symm
    rw [e]
    exact ((hφ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  rw [h3.deriv_eq]
  exact (hc.clm_apply hu.hasDerivAt).deriv

/-- The first and second derivative of a function along a line. -/
private theorem column_affine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → ℝ}
    {z : X} (hg : ContDiffAt ℝ 3 g z) (v : X) :
    deriv (fun t : ℝ => g (z + t • v)) 0 = fderiv ℝ g z v ∧
      deriv (deriv fun t : ℝ => g (z + t • v)) 0 = fderiv ℝ (fderiv ℝ g) z v v := by
  have hd : deriv (fun t : ℝ => z + t • v) = fun _ => v := funext fun t => by
    have h : HasDerivAt (fun t : ℝ => z + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    exact h.deriv
  have h0 : z + (0 : ℝ) • v = z := by simp
  have h := column_curve (φ := fun t : ℝ => z + t • v) (a := 0) (g := g) (by rwa [h0])
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  simp only [hd, deriv_const', h0, map_zero, add_zero] at h
  exact h

/-- The second derivative in one direction is the second derivative along the line. -/
private theorem column_second {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → ℝ}
    {z : X} (hg : ContDiffAt ℝ 3 g z) (v : X) :
    iteratedFDeriv ℝ 2 g z (fun _ => v) = deriv (deriv fun t : ℝ => g (z + t • v)) 0 := by
  rw [iteratedFDeriv_two_apply, (column_affine hg v).2]

/-- The derivatives of a component of a curve are the components of its derivatives. -/
private theorem column_proj {κ : Type} [Fintype κ] {φ : ℝ → κ → ℝ} {a : ℝ}
    (hφ : ContDiffAt ℝ 3 φ a) (k : κ) :
    deriv (fun t => φ t k) a = deriv φ a k ∧
      deriv (deriv fun t => φ t k) a = deriv (deriv φ) a k := by
  have e : fderiv ℝ (fun v : κ → ℝ => v k) =
      fun _ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k :=
    funext fun v => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).fderiv
  have h := column_curve (g := fun v : κ → ℝ => v k)
    (contDiff_apply ℝ (fun _ : κ => ℝ) k).contDiffAt hφ
  simp only [e, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_add,
    ContinuousLinearMap.proj_apply] at h
  exact h

/-! ### The chain rule for the generator -/

/-- The Laplacian in the potential is the sum of the second derivatives at the sites. -/
private theorem column_laplacian (F : (Site l → ℝ) → ℝ) (b : Site l → ℝ) :
    laplacianAt F b = ∑ x, iteratedFDeriv ℝ 2 F b (fun _ => Pi.single x 1) := by
  unfold laplacianAt
  convert rfl

/-- The chain rule for the generator, used for every root, quotient and logarithm of §37
[sec:discard]: for a function `g` of finitely many functionals the gradient is the derivative of `g`
in the direction of the gradients, and the drift is the derivative in the direction of the drifts
plus `β_s/2` times the sum of the second derivatives in the directions of the gradients. -/
theorem gen_chain {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ} {κ : Type}
    [Fintype κ] (F : κ → RespData l → ℝ) (hF : ∀ k, SmoothAt H0 E γ (F k) Z s)
    (g : (κ → ℝ) → ℝ) (y : κ → ℝ) (hy : y = fun k => F k (stateData' H0 E γ (Z, s)))
    (hg : ContDiffAt ℝ 3 g y) :
    SmoothAt H0 E γ (fun d => g fun k => F k d) Z s ∧
      (∀ x, gradAt H0 E γ (fun d => g fun k => F k d) Z s x =
        deriv (fun t : ℝ => g (y + t • fun k => gradAt H0 E γ (F k) Z s x)) 0) ∧
      genAt H0 E γ (fun d => g fun k => F k d) Z s =
        deriv (fun t : ℝ => g (y + t • fun k => genAt H0 E γ (F k) Z s)) 0 +
          remVar γ s / 2 * ∑ x,
            deriv (deriv fun t : ℝ => g (y + t • fun k => gradAt H0 E γ (F k) Z s x)) 0 := by
  obtain ⟨f, hfe⟩ : ∃ f : (Site l → ℝ) × ℝ → κ → ℝ,
      f = fun q k => F k (stateData' H0 E γ q) := ⟨_, rfl⟩
  have hf : ContDiffAt ℝ 3 f (Z, s) := by
    rw [hfe]
    exact contDiffAt_pi.2 hF
  have hy' : y = f (Z, s) := by rw [hfe, hy]
  rw [hy'] at hg ⊢
  have hZ : ContDiffAt ℝ 3 (fun Z' => f (Z', s)) Z :=
    hf.comp Z (contDiffAt_id.prodMk contDiffAt_const)
  have ht : ContDiffAt ℝ 3 (fun t => f (Z, t)) s :=
    hf.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have h0 : ∀ x : Site l, Z + (0 : ℝ) • Pi.single x (1 : ℝ) = Z := fun x => by simp
  have hline : ∀ x : Site l,
      ContDiffAt ℝ 3 (fun t : ℝ => f (Z + t • Pi.single x 1, s)) 0 := fun x => by
    have h : ContDiffAt ℝ 3 f (Z + (0 : ℝ) • Pi.single x 1, s) := by rwa [h0]
    have hl : ContDiffAt ℝ 3 (fun t : ℝ => (Z + t • Pi.single x (1 : ℝ), s)) 0 :=
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).prodMk contDiffAt_const
    exact h.comp (0 : ℝ) hl
  obtain ⟨v, hv⟩ : ∃ v : Site l → κ → ℝ,
      v = fun x => deriv (fun t : ℝ => f (Z + t • Pi.single x 1, s)) 0 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Site l → κ → ℝ,
      a = fun x => deriv (deriv fun t : ℝ => f (Z + t • Pi.single x 1, s)) 0 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : κ → ℝ, τ = deriv (fun t => f (Z, t)) s := ⟨_, rfl⟩
  have hgrad : ∀ x, (fun k => gradAt H0 E γ (F k) Z s x) = v x := by
    intro x
    funext k
    have e : gradAt H0 E γ (F k) Z s x =
        fderiv ℝ (fun Z' => f (Z', s) k) Z (Pi.single x 1) := by
      rw [hfe]
      rfl
    rw [e, ← (column_affine (contDiffAt_pi.1 hZ k) _).1, hv]
    exact (column_proj (hline x) k).1
  have hgen : (fun k => genAt H0 E γ (F k) Z s) = τ + (remVar γ s / 2) • ∑ x, a x := by
    funext k
    have e : genAt H0 E γ (F k) Z s = deriv (fun t => f (Z, t) k) s + remVar γ s / 2 *
        ∑ x, iteratedFDeriv ℝ 2 (fun Z' => f (Z', s) k) Z (fun _ => Pi.single x 1) := by
      rw [← column_laplacian, hfe]
      rfl
    have e2 : ∀ x, iteratedFDeriv ℝ 2 (fun Z' => f (Z', s) k) Z (fun _ => Pi.single x 1) =
        a x k := fun x => by
      rw [column_second (contDiffAt_pi.1 hZ k), ha]
      exact (column_proj (hline x) k).2
    rw [e, (column_proj ht k).1, hτ]
    simp only [e2, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hcomp : ContDiffAt ℝ 3 (fun Z' => g (f (Z', s))) Z := hg.comp Z hZ
  have hg0 : ∀ x : Site l, ContDiffAt ℝ 3 g (f (Z + (0 : ℝ) • Pi.single x 1, s)) := fun x => by
    rwa [h0]
  have hsm : SmoothAt H0 E γ (fun d => g fun k => F k d) Z s := by
    have h : ContDiffAt ℝ 3 (fun q => g (f q)) (Z, s) := hg.comp (Z, s) hf
    rw [hfe] at h
    exact h
  refine ⟨hsm, fun x => ?_, ?_⟩
  · have e : gradAt H0 E γ (fun d => g fun k => F k d) Z s x =
        fderiv ℝ (fun Z' => g (f (Z', s))) Z (Pi.single x 1) := by
      rw [hfe]
      rfl
    rw [e, hgrad x, (column_affine hg (v x)).1, ← (column_affine hcomp (Pi.single x 1)).1,
      (column_curve (φ := fun t : ℝ => f (Z + t • Pi.single x 1, s)) (hg0 x) (hline x)).1,
      h0, hv]
  · have e : genAt H0 E γ (fun d => g fun k => F k d) Z s =
        deriv (fun t => g (f (Z, t))) s + remVar γ s / 2 *
          ∑ x, iteratedFDeriv ℝ 2 (fun Z' => g (f (Z', s))) Z (fun _ => Pi.single x 1) := by
      rw [← column_laplacian, hfe]
      rfl
    have e1 : deriv (fun t => g (f (Z, t))) s = fderiv ℝ g (f (Z, s)) τ := by
      rw [hτ]
      exact (column_curve (φ := fun t => f (Z, t)) hg ht).1
    have e2 : ∀ x, iteratedFDeriv ℝ 2 (fun Z' => g (f (Z', s))) Z (fun _ => Pi.single x 1) =
        fderiv ℝ (fderiv ℝ g) (f (Z, s)) (v x) (v x) + fderiv ℝ g (f (Z, s)) (a x) := by
      intro x
      rw [column_second hcomp,
        (column_curve (φ := fun t : ℝ => f (Z + t • Pi.single x 1, s)) (hg0 x) (hline x)).2,
        h0, hv, ha]
    rw [e, e1, hgen, (column_affine hg _).1]
    simp only [e2, hgrad, fun x => (column_affine hg (v x)).2, map_add, map_smul, map_sum,
      smul_eq_mul, Finset.sum_add_distrib]
    ring

/-! ### Finite sums and roots -/

/-- The bracket rate is `β_s|∇_ZΦ|²` with the gradient `gradAt`. -/
private theorem column_bracket (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ)
    (Z : Site l → ℝ) (s : ℝ) :
    bracketAt H0 E γ Φ Z s = remVar γ s * ∑ x, gradAt H0 E γ Φ Z s x ^ 2 := rfl

/-- `β_s ≥ 0` for `γ > 0`. -/
private theorem column_remVar_nonneg {γ : ℝ} (hγ : 0 < γ) (s : ℝ) : 0 ≤ remVar γ s :=
  (mul_pos hγ (Real.exp_pos _)).le

/-- The triangle inequality for the weighted lengths of gradients. -/
private theorem column_minkowski {β : ℝ} (hβ : 0 ≤ β) {κ : Type} [Fintype κ]
    (v : κ → Site l → ℝ) :
    √(β * ∑ x, (∑ k, v k x) ^ 2) ≤ ∑ k, √(β * ∑ x, v k x ^ 2) := by
  have h : ∀ w : Site l → ℝ,
      √(β * ∑ x, w x ^ 2) = √β * ‖WithLp.toLp 2 w‖ := fun w => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_mul hβ]
    simp only [Real.norm_eq_abs, sq_abs]
  have e : (WithLp.toLp 2 fun x => ∑ k, v k x) = ∑ k, WithLp.toLp 2 (v k) := by
    ext x
    simp
  simp only [h, ← Finset.mul_sum, e]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)

/-- Drifts add, and the diffusion norm of a sum is at most the sum of the diffusion norms: the step
"summation with the triangle inequality in noise coordinates" of (37.1) [eq:L22]. No factor from the
number of terms occurs. -/
theorem gen_sum {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hγ : 0 < γ) {Z : Site l → ℝ}
    {ι : Type} [Fintype ι] (F : ι → RespData l → ℝ) (hF : ∀ i, SmoothAt H0 E γ (F i) Z s) :
    SmoothAt H0 E γ (fun d => ∑ i, F i d) Z s ∧
      genAt H0 E γ (fun d => ∑ i, F i d) Z s = ∑ i, genAt H0 E γ (F i) Z s ∧
      √(bracketAt H0 E γ (fun d => ∑ i, F i d) Z s) ≤ ∑ i, √(bracketAt H0 E γ (F i) Z s) := by
  have hd : ∀ (y v : ι → ℝ) (t : ℝ), HasDerivAt (fun t : ℝ => ∑ i, (y + t • v) i)
      (∑ i, v i) t := by
    intro y v t
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (y i)
  obtain ⟨h1, h2, h3⟩ := gen_chain F hF (fun y => ∑ i, y i) _ rfl
    (ContDiff.contDiffAt (by fun_prop))
  have h4 : ∀ y v : ι → ℝ, deriv (fun t : ℝ => ∑ i, (y + t • v) i) = fun _ => ∑ i, v i :=
    fun y v => funext fun t => (hd y v t).deriv
  refine ⟨h1, ?_, ?_⟩
  · rw [h3]
    simp only [h4, deriv_const', Finset.sum_const_zero, mul_zero, add_zero]
  · have h5 : ∀ x, gradAt H0 E γ (fun d => ∑ i, F i d) Z s x =
        ∑ i, gradAt H0 E γ (F i) Z s x := fun x => by rw [h2 x, h4]
    simp only [column_bracket, h5]
    exact column_minkowski (column_remVar_nonneg hγ s) _

/-- The first two derivatives at `0` of `t ↦ √(u + tv)` for `u > 0`. -/
private theorem column_sqrt_line {u : ℝ} (hu : 0 < u) (v : ℝ) :
    deriv (fun t : ℝ => √(u + t * v)) 0 = v / (2 * √u) ∧
      deriv (deriv fun t : ℝ => √(u + t * v)) 0 = -(v ^ 2 / (4 * u * √u)) := by
  have h1 : ∀ t : ℝ, 0 < u + t * v →
      HasDerivAt (fun t : ℝ => √(u + t * v)) (v / (2 * √(u + t * v))) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => u + t * v) v t := by
      simpa using ((hasDerivAt_id t).mul_const v).const_add u
    exact hl.sqrt ht.ne'
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < u + t * v := by
    have hc : Continuous fun t : ℝ => u + t * v := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hu))
  have hd : deriv (fun t : ℝ => √(u + t * v)) =ᶠ[𝓝 0] fun t => v / (2 * √(u + t * v)) :=
    hev.mono fun t ht => (h1 t ht).deriv
  refine ⟨by simpa using hd.eq_of_nhds, ?_⟩
  rw [hd.deriv_eq]
  have h2 : HasDerivAt (fun t : ℝ => 2 * √(u + t * v)) (2 * (v / (2 * √u))) 0 := by
    simpa using (h1 0 (by simpa using hu)).const_mul 2
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have h3 := (hasDerivAt_const (0 : ℝ) v).fun_div h2 (by simp [hs.ne'])
  refine h3.deriv.trans ?_
  simp only [zero_mul, add_zero, zero_sub]
  have e : √u ^ 2 = u := Real.sq_sqrt hu.le
  field_simp
  rw [e]
  ring

/-- The root `√(Φ + e²)` of a nonnegative functional: the second-order term is nonpositive and is
dropped, and the bracket is divided by `4(Φ + e²)`, as in the proof of (37.1) [eq:L22]. -/
theorem gen_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} (hγ : 0 < γ) {Z : Site l → ℝ}
    {Φ : RespData l → ℝ} (hΦ : SmoothAt H0 E γ Φ Z s) (h0 : ∀ d, 0 ≤ Φ d) {e : ℝ} (he : 0 < e) :
    SmoothAt H0 E γ (fun d => √(Φ d + e ^ 2)) Z s ∧
      genAt H0 E γ (fun d => √(Φ d + e ^ 2)) Z s ≤
        genAt H0 E γ Φ Z s / (2 * √(Φ (stateData' H0 E γ (Z, s)) + e ^ 2)) ∧
      bracketAt H0 E γ (fun d => √(Φ d + e ^ 2)) Z s =
        bracketAt H0 E γ Φ Z s / (4 * (Φ (stateData' H0 E γ (Z, s)) + e ^ 2)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Φ (stateData' H0 E γ (Z, s)) + e ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    have := h0 (stateData' H0 E γ (Z, s))
    positivity
  have hg : ContDiffAt ℝ 3 (fun w : Unit → ℝ => √(w () + e ^ 2))
      (fun _ => Φ (stateData' H0 E γ (Z, s))) :=
    ContDiffAt.sqrt ((contDiff_apply ℝ (fun _ : Unit => ℝ) ()).contDiffAt.add contDiffAt_const)
      (by rw [← hu]; exact hu0.ne')
  obtain ⟨h1, h2, h3⟩ := gen_chain (H0 := H0) (E := E) (γ := γ) (s := s) (Z := Z)
    (fun (_ : Unit) d => Φ d) (fun _ => hΦ) (fun w => √(w () + e ^ 2))
    (fun _ => Φ (stateData' H0 E γ (Z, s))) rfl hg
  have hline : ∀ v : ℝ, (fun t : ℝ => √(((fun _ : Unit => Φ (stateData' H0 E γ (Z, s))) +
      t • fun _ : Unit => v) () + e ^ 2)) = fun t => √(u + t * v) := fun v => by
    funext t
    rw [hu]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
  simp only [hline, fun v => (column_sqrt_line hu0 v).1,
    fun v => (column_sqrt_line hu0 v).2] at h2 h3
  rw [← hu]
  have hβ := column_remVar_nonneg hγ s
  have hs : 0 < √u := Real.sqrt_pos.2 hu0
  refine ⟨h1, ?_, ?_⟩
  · rw [h3]
    refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Finset.sum_nonpos fun x _ => neg_nonpos.2 ?_))
    positivity
  · rw [column_bracket, column_bracket]
    simp only [h2, div_pow, mul_pow, Real.sq_sqrt hu0.le, ← Finset.sum_div]
    ring

/-! ### The one-column rates -/

/-- `N_j ≥ 0` for every record. -/
private theorem column_outN_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : 0 ≤ outN d φ j rev ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `f_j ≥ 0` for every record. -/
private theorem column_outF_nonneg (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : 0 ≤ outF d φ j rev ξ := by
  unfold outF
  exact Even.pow_nonneg (by decide) _

/-- `√f_j = ‖Z_j‖²_{4,c}`. -/
private theorem column_sqrt_outF (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) : √(outF d φ j rev ξ) = wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 2 := by
  unfold outF
  rw [show wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 4 = (wNorm 4 d.mass (srcOut d φ j rev ξ) ^ 2) ^ 2
    by ring, Real.sqrt_sq (sq_nonneg _)]

/-- The third and fourth lines of (37.1) [eq:L22] for one column, with the floor `e`: the drift of
`b_j = √(f_j + e²)` is at most `−(j + 1/2)b_j + (j + 1/2)e + C_jN_{≤j} + C(N_{≤j} + b_j)/√u`, and
its diffusion norm at most `CS_{≤j}/√u`, which the floor does not increase. `C_j` depends on
`K_V`, `K_J`, `j` only. -/
theorem root_rate (KV KJ : ℝ) (j ν : ℕ) (hν : 2 * j + 2 ≤ ν) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ), sc.Valid δ Amin →
    0 ≤ gp.q → gp.q < 1 → j + 3 ≤ sc.k → ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ (ξ : Site l → ℂ) (e : ℝ), 0 < e →
      genAt H0 E γ (fun d' => √(outF d' φ j false ξ + e ^ 2)) Z s ≤
          -((j : ℝ) + 1 / 2) * √(outF d φ j false ξ + e ^ 2) + ((j : ℝ) + 1 / 2) * e +
            C1 * (∑ a ∈ Finset.range (j + 1), outN d φ a false ξ) +
            C * √γ * ((∑ a ∈ Finset.range (j + 1), outN d φ a false ξ) +
              √(outF d φ j false ξ + e ^ 2)) ∧
        √(bracketAt H0 E γ (fun d' => √(outF d' φ j false ξ + e ^ 2)) Z s) ≤
          C * √γ * ∑ a ∈ Finset.range (j + 1), √(outF d φ a false ξ) := by
  obtain ⟨C1, hC1, H⟩ := srcF_rate KV KJ j ν hν
  refine ⟨C1, hC1, fun gp sc δ Amin hsc hq0 hq1 hk => ?_⟩
  obtain ⟨C, hC, H⟩ := H gp sc δ Amin hsc hq0 hq1 hk
  refine ⟨C + 1, by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ ξ e he
  obtain ⟨g1, g2⟩ := H l H0 E γ s Z G hN d hd φ hφ false ξ
  have hγ := hN.width.1
  obtain ⟨-, r2, r3⟩ := gen_root hγ
    (out_smooth hN.sym hγ hN.dom φ j false false 0 ξ 1 1).2.1
    (fun d => column_outF_nonneg d φ j false ξ) he
  simp only [← hd] at r2 r3
  obtain ⟨w, hw⟩ : ∃ w, w = wNorm 4 d.mass (srcOut d φ j false ξ) := ⟨_, rfl⟩
  have hw2 : w ^ 2 = √(outF d φ j false ξ) := by rw [column_sqrt_outF, hw]
  have hw4 : outF d φ j false ξ = w ^ 4 := by
    unfold outF
    rw [hw]
  simp only [← hw] at g1 g2
  obtain ⟨N, hNe⟩ : ∃ N, N = ∑ a ∈ Finset.range (j + 1), outN d φ a false ξ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ a ∈ Finset.range (j + 1), √(outF d φ a false ξ) := ⟨_, rfl⟩
  rw [← hNe] at g1 ⊢
  rw [← hT] at g2 ⊢
  have hN0 : 0 ≤ N := hNe ▸ Finset.sum_nonneg fun a _ => column_outN_nonneg _ _ _ _ _
  have hwT : w ^ 2 ≤ T := by
    rw [hw2, hT]
    exact Finset.single_le_sum (f := fun a => √(outF d φ a false ξ))
      (fun a _ => Real.sqrt_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self j))
  obtain ⟨b, hb⟩ : ∃ b, b = √(outF d φ j false ξ + e ^ 2) := ⟨_, rfl⟩
  have hb2 : b ^ 2 = w ^ 4 + e ^ 2 := by
    rw [hb, Real.sq_sqrt (by have := column_outF_nonneg d φ j false ξ; positivity), hw4]
  have hbe : e ≤ b := by
    rw [hb]
    exact Real.le_sqrt_of_sq_le (by linarith [column_outF_nonneg d φ j false ξ])
  have hbw : w ^ 2 ≤ b := by
    rw [hb]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hw4]
    nlinarith [sq_nonneg e]
  have hb0 : 0 < b := he.trans_le hbe
  rw [← hb] at r2 ⊢
  have hsγ : 0 ≤ √γ := Real.sqrt_nonneg _
  constructor
  · refine r2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine g1.trans ?_
    have k1 : w ^ 3 * √N ≤ b * (b + N) := by
      have k2 : w * √N ≤ (w ^ 2 + N) / 2 := by
        nlinarith [sq_nonneg (w - √N), Real.sq_sqrt hN0]
      calc w ^ 3 * √N = w ^ 2 * (w * √N) := by ring
        _ ≤ w ^ 2 * ((w ^ 2 + N) / 2) := by gcongr
        _ ≤ b * ((b + N) / 2) := by gcongr
        _ ≤ _ := by nlinarith
    have k3 : w ^ 2 * N ≤ b * N := by gcongr
    have k4 : (1 + 2 * (j : ℝ)) * e ^ 2 ≤ (1 + 2 * (j : ℝ)) * (e * b) := by
      gcongr
      rw [sq]
      gcongr
    have k5 : C * √γ * (w ^ 2 * N + w ^ 3 * √N) ≤ C * √γ * (2 * b * (N + b)) := by
      gcongr
      nlinarith
    have k6 : C1 * w ^ 2 * N ≤ C1 * (b * N) := by
      rw [mul_assoc]
      gcongr
    have k7 : 0 ≤ √γ * (2 * b * (N + b)) := by positivity
    have k8 : -(1 + 2 * (j : ℝ)) * w ^ 4 = -(1 + 2 * (j : ℝ)) * b ^ 2 +
        (1 + 2 * (j : ℝ)) * e ^ 2 := by
      rw [hb2]
      ring
    have k9 : 0 ≤ C1 * (b * N) := by positivity
    rw [k8]
    calc _ ≤ -(1 + 2 * (j : ℝ)) * b ^ 2 + (1 + 2 * (j : ℝ)) * (e * b) + 2 * (C1 * (b * N)) +
          (C * √γ * (2 * b * (N + b)) + √γ * (2 * b * (N + b))) := by linarith
      _ = _ := by ring
  · have hT0 : 0 ≤ T := (sq_nonneg w).trans hwT
    rw [r3, Real.sqrt_le_left (by positivity)]
    have k0 : outF d φ j false ξ + e ^ 2 = b ^ 2 := by rw [hw4, hb2]
    rw [k0, div_le_iff₀ (by positivity)]
    refine g2.trans ?_
    have hγC : C ≤ (C + 1) ^ 2 := by nlinarith
    calc C * γ * w ^ 6 * T = C * γ * ((w ^ 2 * w ^ 2) * w ^ 2 * T) := by ring
      _ ≤ (C + 1) ^ 2 * γ * ((b * b) * T * T) := by gcongr
      _ ≤ (C + 1) ^ 2 * γ * (T ^ 2 * (4 * b ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (b * T)]
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le]
          ring

/-- A state of the root domain is a state for the frame estimates. -/
private theorem column_statePt {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) :
    StatePt (respHam' H0 Z) E (stateData' H0 E γ (Z, s)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := commOps_root hH hγ hp
  exact ⟨⟨g1, g2⟩, g3, g4, g5, g6⟩

omit [NeZero l] in
/-- A real vector is the column of a map with one column. -/
private theorem column_colC_of (ξ : Site l → ℝ) :
    colC (Matrix.of fun y (_ : Unit) => ξ y) () = fun y => (ξ y : ℂ) :=
  funext fun y => by simp only [colC, of_apply]

/-- The diffusion norms of `N₀` and `N_j` for one real column, in the form of (37.1) [eq:L22]:
`σ(N₀) ≤ CS₀/√u` and `σ(N_j) ≤ C(N_j + S_{≤j})/√u`. -/
theorem outN_noise (KV KJ : ℝ) (j ν : ℕ) (hν : 2 * j + 2 ≤ ν) (gp : GuardPar) (sc : Schedule)
    (δ Amin : ℝ) (hsc : sc.Valid δ Amin) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hk : j + 3 ≤ sc.k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
    SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
    ∀ φ : Site l → ℝ, IsLip φ → ∀ ξ : Site l → ℝ,
      √(bracketAt H0 E γ (fun d' => outN d' φ 0 false fun y => (ξ y : ℂ)) Z s) ≤
          C * √γ * √(outF d φ 0 false fun y => (ξ y : ℂ)) ∧
        √(bracketAt H0 E γ (fun d' => outN d' φ j false fun y => (ξ y : ℂ)) Z s) ≤
          C * √γ * (outN d φ j false (fun y => (ξ y : ℂ)) +
            ∑ a ∈ Finset.range (j + 1), √(outF d φ a false fun y => (ξ y : ℂ))) := by
  obtain ⟨C, hC, H⟩ := srcN0_rate KV KJ ν gp sc δ Amin hsc hq
  obtain ⟨C', hC', H'⟩ : ∃ C' : ℝ, 0 < C' ∧ ∀ (l : ℕ) [NeZero l]
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ) (Z : Site l → ℝ) (G : Spatial.CellGrid l),
      SrcNode gp sc KV KJ ν H0 E γ s Z G → ∀ d, d = stateData' H0 E γ (Z, s) →
      ∀ φ : Site l → ℝ, IsLip φ → ∀ ξ : Site l → ℂ, 1 ≤ j →
        bracketAt H0 E γ (fun d' => outN d' φ j false ξ) Z s ≤
          C' * γ * (outN d φ j false ξ ^ 2 + outN d φ j false ξ *
            ∑ a ∈ Finset.range (j + 1), √(outF d φ a false ξ)) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (by omega)⟩
    · obtain ⟨_, _, H'⟩ := srcN_rate KV KJ j ν hj hν
      obtain ⟨C', hC', H'⟩ := H' gp sc δ Amin hsc hq.1 hq.2 hk
      exact ⟨C', hC', fun l _ H0 E γ s Z G hN d hd φ hφ ξ _ =>
        (H' l H0 E γ s Z G hN d hd φ hφ false ξ).2⟩
  refine ⟨C + C' + 1, by linarith, ?_⟩
  intro l _ H0 E γ s Z G hN d hd φ hφ ξ
  have hγ := hN.width.1
  have hpt := column_statePt hN.sym hγ hN.dom
  rw [← hd] at hpt
  have first : √(bracketAt H0 E γ (fun d' => outN d' φ 0 false fun y => (ξ y : ℂ)) Z s) ≤
      (C + C' + 1) * √γ * √(outF d φ 0 false fun y => (ξ y : ℂ)) := by
    have g := (H l H0 E γ s Z G hN d hd φ hφ false fun y => (ξ y : ℂ)).2
    have ho := (sum_orient hpt φ 0 (Matrix.of fun y (_ : Unit) => ξ y) ()).2
    rw [column_colC_of] at ho
    rw [Bool.not_false, ho, Real.mul_self_sqrt (column_outF_nonneg _ _ _ _ _)] at g
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hγ.le,
      Real.sq_sqrt (column_outF_nonneg _ _ _ _ _)]
    refine g.trans ?_
    have := column_outF_nonneg d φ 0 false fun y => (ξ y : ℂ)
    gcongr
    nlinarith
  refine ⟨first, ?_⟩
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    refine first.trans ?_
    have := column_outN_nonneg d φ 0 false fun y => (ξ y : ℂ)
    simp only [zero_add, Finset.sum_range_one]
    gcongr
    linarith
  · have g := H' l H0 E γ s Z G hN d hd φ hφ (fun y => (ξ y : ℂ)) hj
    obtain ⟨N, hNe⟩ : ∃ N, N = outN d φ j false fun y => (ξ y : ℂ) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ a ∈ Finset.range (j + 1),
        √(outF d φ a false fun y => (ξ y : ℂ)) := ⟨_, rfl⟩
    rw [← hNe, ← hT] at g ⊢
    have hN0 : 0 ≤ N := hNe ▸ column_outN_nonneg _ _ _ _ _
    have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hγ.le]
    refine g.trans ?_
    have k1 : N ^ 2 + N * T ≤ (N + T) ^ 2 := by nlinarith [mul_nonneg hN0 hT0]
    have k2 : C' ≤ (C + C' + 1) ^ 2 := by nlinarith
    gcongr

end AndersonEdge
