module

public import Anderson2D.SiteTest.ScalarBase
public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.Entrance

/-!
# The row drift along the run

(9.8) as a generator bound for the base `H₀ + diag Z`: the drift and bracket of the row
functionals `F_{j,a}` at a guarded state.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section Aux

variable {l : ℕ} [NeZero l]

open Filter Topology

/-! ### The state of the root domain -/

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem rd_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem rd_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- At a state of the root domain: `𝔪, β > 0`, `y > 0`, `c > 0`, `G` symmetric, `D` symmetric
and nonnegative with `∑_b c_b D_ab = 1`. -/
private theorem rd_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).m ∧ 0 < (stateData' H0 E γ p).β ∧
      (∀ a, 0 < (stateData' H0 E γ p).y a) ∧
      (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧
      (∀ a b, (stateData' H0 E γ p).G b a = (stateData' H0 E γ p).G a b) ∧
      (∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).mass b * (stateData' H0 E γ p).D a b = 1) := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) :=
    he ▸ hν.1
  have hgap : AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
    unfold stateG'
    rw [he]
    exact hν.2.2.2
  have hm : 0 < (stateData' H0 E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData' H0 E γ p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hsym, -, -, -, -, hsum, hms, -⟩ :=
    resp_markov (rd_herm hH p.1) (rd_real hH p.1) (stateData' H0 E γ p)
      hm hβ hroot rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  set d := stateData' H0 E γ p
  have hc : ∀ a, 0 < d.mass a := fun a => (hms a).1
  refine ⟨hm, hβ, hroot.2.2, hc, fun a b => ?_, fun a b => ?_, fun a b => ?_, hsum⟩
  · exact root_resolvent_symm (rd_herm hH p.1) (rd_real hH p.1) hroot.1 a b
  · have e : d.C b a = d.C a b := by
      have := congrFun (congrFun hsym a) b
      simpa [Matrix.transpose_apply] using this
    simp only [RespData.D, e]
    ring
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hc a)) (hc b)).le

/-! ### The output of the singleton input -/

/-- `|z_x|² = 𝔪y_a · c_xD_xa` for the output `z` of the input `e_a`. -/
private theorem rd_zsq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (a x : Site l) :
    ‖probeZ d (Pi.single a 1) x‖ ^ 2 = d.m * d.y a * (d.mass x * d.D x a) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hC : ‖d.C x a‖ ^ 2 = d.β ^ 2 * d.y x * d.y a * ‖d.G x a‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Real.sq_sqrt (hy x).le, Real.sq_sqrt (hy a).le]
    ring
  simp only [probeZ, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
    Real.sq_sqrt (mul_pos hh (hy x)).le, RespData.D, hC]
  have hmx : 0 < d.mass x := mul_pos hh (pow_pos (hy x) 2)
  have hma : 0 < d.mass a := mul_pos hh (pow_pos (hy a) 2)
  simp only [RespData.mass, RespData.h] at hmx hma ⊢
  have hyx := (hy x).ne'
  have hya := (hy a).ne'
  field_simp

/-- `|ẑ_x| = |z_x|` for the input `e_a` when `G` is symmetric. -/
private theorem rd_zhat (d : RespData l) (hG : ∀ a b, d.G b a = d.G a b) (a x : Site l) :
    ‖probeZhat d (Pi.single a 1) x‖ = ‖probeZ d (Pi.single a 1) x‖ := by
  simp only [probeZ, probeZhat, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.conjTranspose_apply, norm_mul, norm_star, hG x a]

/-- `R = ‖z‖₂² = 𝔪y_a` for the input `e_a`. -/
private theorem rd_R (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hDs : ∀ a b, d.D a b = d.D b a) (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1) (a : Site l) :
    sqSum (probeZ d (Pi.single a 1)) = d.m * d.y a := by
  rw [sqSum]
  simp only [rd_zsq d hm hβ hy, ← Finset.mul_sum]
  rw [show ∑ i, d.mass i * d.D i a = 1 from
    (Finset.sum_congr rfl fun i _ => by rw [hDs i a]).trans (hsum a), mul_one]

/-- `F_v/R² = F_{j,a}` for the input `e_a` and a multiplier with `v⁴ = ρ_{·a}^{2j}`. -/
private theorem rd_ratio (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hDs : ∀ a b, d.D a b = d.D b a) (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1) (j : ℕ)
    (a : Site l) (w : Site l → ℝ) (hw : ∀ x, w x ^ 4 = d.rho x a ^ (2 * j)) :
    probeF d w (probeZ d (Pi.single a 1)) / sqSum (probeZ d (Pi.single a 1)) ^ 2 =
      rowF d j a := by
  have hh : 0 < d.h := div_pos hβ hm
  have hR0 : 0 < d.m * d.y a := mul_pos hm (hy a)
  rw [rd_R d hm hβ hy hDs hsum a, probeF, rowF, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmx : 0 < d.mass x := mul_pos hh (pow_pos (hy x) 2)
  have hya := (hy a).ne'
  have hmm := hm.ne'
  rw [show ‖probeZ d (Pi.single a 1) x‖ ^ 4 = (‖probeZ d (Pi.single a 1) x‖ ^ 2) ^ 2 by ring,
    rd_zsq d hm hβ hy, hw x]
  field_simp

/-- The pairing of (7.14) for the input `e_a` is `⟨ρ_{·a}^{2j}f, Pf⟩_c`, `f = D_{·a}`. -/
private theorem rd_pair (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hDs : ∀ a b, d.D a b = d.D b a) (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1) (j : ℕ)
    (a : Site l) (w : Site l → ℝ) (hw : ∀ x, w x ^ 4 = d.rho x a ^ (2 * j)) :
    (∑ x, d.mass x * w x ^ 4 * (‖probeZ d (Pi.single a 1) x‖ ^ 2 / d.mass x) *
        ∑ y, d.P x y * (‖probeZ d (Pi.single a 1) y‖ ^ 2 / d.mass y)) /
      sqSum (probeZ d (Pi.single a 1)) ^ 2 = rowPair d j a := by
  have hh : 0 < d.h := div_pos hβ hm
  have hR0 : 0 < d.m * d.y a := mul_pos hm (hy a)
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos hh (pow_pos (hy x) 2)
  have hq : ∀ x, ‖probeZ d (Pi.single a 1) x‖ ^ 2 / d.mass x = d.m * d.y a * d.D x a := fun x => by
    rw [rd_zsq d hm hβ hy]
    field_simp [(hc x).ne']
  simp only [hq, hw]
  rw [rd_R d hm hβ hy hDs hsum a, rowPair, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show ∑ y, d.P x y * (d.m * d.y a * d.D y a) = d.m * d.y a * ∑ y, d.P x y * d.D y a by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring]
  have hya := (hy a).ne'
  have hmm := hm.ne'
  field_simp

/-! ### The generator and the bracket of a real functional -/

/-- The real part of the generator of a complex functional that agrees near the state with a
real `C²` functional `Ψ` is `∂_sΨ + (β/2)Δ_ZΨ`. -/
private theorem rd_gen (γ : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {Ψ : (Site l → ℝ) × ℝ → ℝ}
    {p : (Site l → ℝ) × ℝ} (hF : F =ᶠ[𝓝 p] fun p' => ((Ψ p' : ℝ) : ℂ))
    (hΨ : ContDiffAt ℝ 2 Ψ p) :
    (gen γ F p).re = deriv (fun t => Ψ (p.1, t)) p.2 +
      remVar γ p.2 / 2 * laplacianAt (fun Z => Ψ (Z, p.2)) p.1 := by
  have hs : Tendsto (fun t : ℝ => (p.1, t)) (𝓝 p.2) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => (p.1, t)) := by fun_prop
    simpa using hc.tendsto p.2
  have hz : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have hc : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using hc.tendsto p.1
  have h1 : (fun t => F (p.1, t)) =ᶠ[𝓝 p.2] fun t => ((Ψ (p.1, t) : ℝ) : ℂ) := hs.eventually hF
  have h2 : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => ((Ψ (Z, p.2) : ℝ) : ℂ) := hz.eventually hF
  have hZs : ContDiffAt ℝ 2 (fun Z => Ψ (Z, p.2)) p.1 :=
    hΨ.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hSs : DifferentiableAt ℝ (fun t => Ψ (p.1, t)) p.2 :=
    (hΨ.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have key : ∀ v : Site l → ℝ,
      iteratedFDeriv ℝ 2 (fun Z => ((Ψ (Z, p.2) : ℝ) : ℂ)) p.1 (fun _ => v) =
        ((iteratedFDeriv ℝ 2 (fun Z => Ψ (Z, p.2)) p.1 (fun _ => v) : ℝ) : ℂ) := fun v => by
    rw [show (fun Z => ((Ψ (Z, p.2) : ℝ) : ℂ)) = Complex.ofRealCLM ∘ fun Z => Ψ (Z, p.2) from rfl,
      Complex.ofRealCLM.iteratedFDeriv_comp_left hZs le_rfl]
    rfl
  rw [gen, h1.deriv_eq, (h2.iteratedFDeriv ℝ 2).eq_of_nhds, hSs.hasDerivAt.ofReal_comp.deriv]
  simp only [key, laplacianAt]
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.ofReal_re]
  congr!

/-- The squared noise coefficients of a complex functional that agrees near `Z` (at time `s`)
with a real functional `Ψ` sum to `β|∇_ZΨ|²`. -/
private theorem rd_noise (γ : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {Ψ : (Site l → ℝ) × ℝ → ℝ}
    {p : (Site l → ℝ) × ℝ}
    (hF : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => ((Ψ (Z, p.2) : ℝ) : ℂ))
    (hΨ : DifferentiableAt ℝ (fun Z => Ψ (Z, p.2)) p.1) (hβ : 0 ≤ remVar γ p.2) :
    ∑ y, ‖noiseCoef γ F p y‖ ^ 2 =
      remVar γ p.2 * ∑ y, (fderiv ℝ (fun Z => Ψ (Z, p.2)) p.1 (Pi.single y 1)) ^ 2 := by
  have h : HasFDerivAt (fun Z => ((Ψ (Z, p.2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun Z => Ψ (Z, p.2)) p.1)) p.1 :=
    Complex.ofRealCLM.hasFDerivAt.comp p.1 hΨ.hasFDerivAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [noiseCoef, hF.fderiv_eq, h.fderiv, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hβ]

/-- `‖w‖²` is `C²` where `w` is. -/
private theorem rd_normSq {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ‖f p'‖ ^ 2) p := by
  have h : (fun p' => ‖f p'‖ ^ 2) = fun p' => (f p').re ^ 2 + (f p').im ^ 2 :=
    funext fun p' => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p hf).pow 2)

/-- `√` is `C²` at a positive point. -/
private theorem rd_sqrtAt {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- The row functional `F_{j,a}` is `C²` along the states at a state of the root domain. -/
private theorem rd_rowF_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (j : ℕ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => rowF (stateData' H0 E γ p') j a) p := by
  obtain ⟨hm, -, -, hc, -⟩ := rd_state hH hγ hp
  have hmass : ∀ x, ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').mass x) p := fun x =>
    (stateData_contDiff' hH hγ hp (Pi.single a 1) x a).2.2.1
  have hC : ∀ x, ContDiffAt ℝ 2 (fun p' => ‖(stateData' H0 E γ p').C x a‖ ^ 2) p := by
    intro x
    exact rd_normSq (stateData_contDiff' hH hγ hp (Pi.single a 1) x a).2.2.2.1
  have hh : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) := by
    simp only [remVar]
    fun_prop
  have hrho : ∀ x, ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').rho x a) p := fun x => by
    have hpos : 0 < remVar γ p.2 / (1 / γ) := div_pos (mul_pos hγ (Real.exp_pos _))
      (one_div_pos.mpr hγ)
    exact contDiffAt_const.mul ((rd_sqrtAt hpos).comp p hh.contDiffAt)
  have hD : ∀ x, ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').D x a) p := fun x =>
    (hC x).div ((contDiffAt_const.mul (hmass x)).mul (hmass a))
      (mul_pos (mul_pos hm (hc x)) (hc a)).ne'
  exact ContDiffAt.sum fun x _ => ((hmass x).mul ((hrho x).pow _)).mul ((hD x).pow 2)

/-! ### Rows of the moments -/

/-- `ρ` is symmetric. -/
private theorem rd_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  simp only [RespData.rho, torusDist, cyclicDist, min_comm]

/-- The row of `a` of the moment `J_n`: `∫_x ρ_{xa}^{2n}D_{xa}² ≤ J_n` for symmetric `D`. -/
private theorem rd_row_le_J (d : RespData l) (hDs : ∀ a b, d.D a b = d.D b a) (n : ℕ)
    (a : Site l) : ∑ x, d.mass x * d.rho x a ^ (2 * n) * d.D x a ^ 2 ≤ d.J n := by
  have e : ∑ x, d.mass x * d.rho x a ^ (2 * n) * d.D x a ^ 2 =
      ∑ x, d.mass x * d.rho a x ^ (2 * n) * d.D a x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [rd_rho_comm d x a, hDs x a]
  rw [e, RespData.J]
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * n) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove a

/-- `I_8 ≤ I_40` for `c, D ≥ 0`. -/
private theorem rd_I_mono (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hD0 : ∀ a b, 0 ≤ d.D a b) :
    d.I 8 ≤ d.I 40 := by
  refine ciSup_mono (Set.finite_range _).bddAbove fun a => Finset.sum_le_sum fun b _ => ?_
  have h1 : 1 ≤ 1 + d.rho a b := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (by norm_num)) (hc b).le) (hD0 a b)

/-! ### The weighted output bound -/

/-- `‖Uw‖_{4,c} ≤ K√R` when `|w_x|² = R c_xD_xa` and `∫_x U_x⁴D_xa² ≤ K⁴`. -/
private theorem rd_wNorm (d : RespData l) (hc : ∀ x, 0 < d.mass x) (a : Site l)
    (U : Site l → ℝ) (w : Site l → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ x, ‖w x‖ ^ 2 = R * (d.mass x * d.D x a)) {K : ℝ} (hK : 0 ≤ K)
    (hS : ∑ x, d.mass x * U x ^ 4 * d.D x a ^ 2 ≤ K ^ 4) :
    wNorm 4 d.mass (fun x => (U x : ℂ) * w x) ≤ K * Real.sqrt R := by
  have e : wNorm 4 d.mass (fun x => (U x : ℂ) * w x) =
      (R ^ 2 * ∑ x, d.mass x * U x ^ 4 * d.D x a ^ 2) ^ (1 / 4 : ℝ) := by
    unfold wNorm
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, show |U x| ^ 4 = U x ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul],
      show ‖w x‖ ^ 4 = (‖w x‖ ^ 2) ^ 2 by ring, hw x]
    field_simp [(hc x).ne']
  have hS0 : 0 ≤ ∑ x, d.mass x * U x ^ 4 * d.D x a ^ 2 :=
    Finset.sum_nonneg fun x _ => by have := (hc x).le; positivity
  rw [e]
  have hle : R ^ 2 * ∑ x, d.mass x * U x ^ 4 * d.D x a ^ 2 ≤ (K * Real.sqrt R) ^ 4 := by
    rw [mul_pow, show Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 by ring, Real.sq_sqrt hR]
    nlinarith [sq_nonneg R]
  refine (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans_eq ?_
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (mul_nonneg hK (Real.sqrt_nonneg _)) (by norm_num)]

/-! ### The multiplier `v = ρ_{·a}^{j/2}` and the weight `U` -/

/-- `(√ρ^j)⁴ = ρ^{2j}`. -/
private theorem rd_v4 (d : RespData l) (j : ℕ) (x a : Site l) :
    (Real.sqrt (d.rho x a) ^ j) ^ 4 = d.rho x a ^ (2 * j) := by
  have h0 : 0 ≤ d.rho x a := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_mul, show j * 4 = 2 * (2 * j) by ring, pow_mul, Real.sq_sqrt h0]

/-- `∂_s v⁴ = −jv⁴` for `v_x(s) = ρ_{xa}(s)^{j/2}`, since `ρ ∝ e^{−s/2}`. -/
private theorem rd_vderiv (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Z : Site l → ℝ) (a : Site l) (j : ℕ) (s : ℝ) (x : Site l) :
    HasDerivAt (fun t => (Real.sqrt ((stateData' H0 E γ (Z, t)).rho x a) ^ j) ^ 4)
      (-(j : ℝ) * (Real.sqrt ((stateData' H0 E γ (Z, s)).rho x a) ^ j) ^ 4) s := by
  set K : ℝ := ((torusDist x a : ℝ) ^ 2 * γ ^ 2) ^ j with hK
  have e : ∀ t, (Real.sqrt ((stateData' H0 E γ (Z, t)).rho x a) ^ j) ^ 4 =
      K * Real.exp ((j : ℝ) * -t) := fun t => by
    rw [rd_v4, Real.exp_natCast_mul]
    change ((torusDist x a : ℝ) * Real.sqrt (γ * Real.exp (-t) / (1 / γ))) ^ (2 * j) = _
    rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity), hK, ← mul_pow]
    congr 1
    field_simp
  have hd : HasDerivAt (fun t => K * Real.exp ((j : ℝ) * -t))
      (K * (Real.exp ((j : ℝ) * -s) * ((j : ℝ) * -1))) s :=
    (((hasDerivAt_neg s).const_mul (j : ℝ)).exp).const_mul K
  rw [show (fun t => (Real.sqrt ((stateData' H0 E γ (Z, t)).rho x a) ^ j) ^ 4) =
    fun t => K * Real.exp ((j : ℝ) * -t) from funext e, e s]
  convert hd using 1
  ring

/-- The weight of the singleton `B = {a}` at the end of the window `f = s`:
`U_x = 1 + ρ_{xa}³⁰ + ∑_{m ∈ 𝓜}(d_mρ_{xa})^m`. -/
private theorem rd_U (sc : Schedule) (d : RespData l) (s : ℝ) (a x : Site l) :
    Uw sc d s s {a} x =
      1 + d.rho x a ^ 30 + ∑ m ∈ sc.orders, (sc.dw m s * d.rho x a) ^ m := by
  simp [Uw, rhoSet]

/-- `ρ^{j/2} ≤ (1 + δ^{−k})U` for `j ≤ 2k`, `U ≥ 1` and `U ≥ (δρ)^k`. -/
private theorem rd_vU {ρ δ U : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) {j k : ℕ} (hj : j ≤ 2 * k)
    (hU1 : 1 ≤ U) (hUk : (δ * ρ) ^ k ≤ U) :
    Real.sqrt ρ ^ j ≤ (1 + (1 / δ) ^ k) * U := by
  have hdk : 0 ≤ (1 / δ) ^ k := by positivity
  have hU0 : 0 ≤ U := zero_le_one.trans hU1
  rcases le_total ρ 1 with h | h
  · have h1 : Real.sqrt ρ ^ j ≤ 1 :=
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h)
    nlinarith
  · have hs1 : 1 ≤ Real.sqrt ρ := Real.one_le_sqrt.mpr h
    have h1 : Real.sqrt ρ ^ j ≤ Real.sqrt ρ ^ (2 * k) := pow_le_pow_right₀ hs1 hj
    have h2 : Real.sqrt ρ ^ (2 * k) = (1 / δ) ^ k * (δ * ρ) ^ k := by
      rw [pow_mul, Real.sq_sqrt hρ, ← mul_pow, ← mul_assoc, one_div_mul_cancel hδ.ne', one_mul]
    have h3 : (1 / δ) ^ k * (δ * ρ) ^ k ≤ (1 / δ) ^ k * U := mul_le_mul_of_nonneg_left hUk hdk
    nlinarith

/-- `(a + b + c)⁴ ≤ 27(a⁴ + b⁴ + c⁴)`. -/
private theorem rd_pow4_three (a b c : ℝ) : (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]
  have h0 : 0 ≤ (a + b + c) ^ 2 := sq_nonneg _
  calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := by linarith
    _ = 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by ring

/-- `(∑_{m ∈ s} t_m)⁴ ≤ 8∑_{m ∈ s} t_m⁴` for at most two nonnegative terms. -/
private theorem rd_pow4_two (s : Finset ℕ) (hs : s.card ≤ 2) (t : ℕ → ℝ) :
    (∑ m ∈ s, t m) ^ 4 ≤ 8 * ∑ m ∈ s, t m ^ 4 := by
  interval_cases h : s.card
  · rw [Finset.card_eq_zero.1 h]
    simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp only [Finset.sum_singleton]
    nlinarith [pow_two_nonneg (t i ^ 2)]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h
    rw [Finset.sum_pair hij, Finset.sum_pair hij]
    have h1 : (t i + t j) ^ 2 ≤ 2 * (t i ^ 2 + t j ^ 2) := by nlinarith [sq_nonneg (t i - t j)]
    have h2 : (t i ^ 2 + t j ^ 2) ^ 2 ≤ 2 * (t i ^ 4 + t j ^ 4) := by
      nlinarith [sq_nonneg (t i ^ 2 - t j ^ 2)]
    calc (t i + t j) ^ 4 = ((t i + t j) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (t i ^ 2 + t j ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (t i ^ 2 + t j ^ 2) ^ 2 := by ring
      _ ≤ 8 * (t i ^ 4 + t j ^ 4) := by linarith

/-- `∫_x U_x⁴D_xa² ≤ 27(J₀ + J₆₀ + 64)` for the weight of `B = {a}`, `f = s`, under the first
bound of (7.1) and at most two orders. -/
private theorem rd_Usum (sc : Schedule) (d : RespData l) (hc : ∀ x, 0 < d.mass x)
    (hDs : ∀ a b, d.D a b = d.D b a) (s : ℝ) (a : Site l) (hcard : sc.orders.card ≤ 2)
    (hdw : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s)
    (hJ : ∀ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.J (2 * m) ≤ 4) :
    ∑ x, d.mass x * Uw sc d s s {a} x ^ 4 * d.D x a ^ 2 ≤ 27 * (d.J 0 + d.J 60 + 64) := by
  set r : ℕ → Site l → ℝ := fun n x => d.mass x * d.rho x a ^ (2 * n) * d.D x a ^ 2 with hr
  have hr0 : ∀ n x, 0 ≤ r n x := fun n x => by
    have h0 : 0 ≤ d.rho x a := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have := (hc x).le
    simp only [hr]
    positivity
  have hpt : ∀ x, d.mass x * Uw sc d s s {a} x ^ 4 * d.D x a ^ 2 ≤
      27 * (r 0 x + r 60 x + 8 * ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) * r (2 * m) x) := fun x => by
    have h0 : 0 ≤ d.rho x a := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hT8 : (∑ m ∈ sc.orders, (sc.dw m s * d.rho x a) ^ m) ^ 4 ≤
        8 * ∑ m ∈ sc.orders, ((sc.dw m s * d.rho x a) ^ m) ^ 4 :=
      rd_pow4_two sc.orders hcard fun m => (sc.dw m s * d.rho x a) ^ m
    have hU4 : Uw sc d s s {a} x ^ 4 ≤ 27 * (1 + d.rho x a ^ (2 * 60) +
        8 * ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.rho x a ^ (2 * (2 * m))) := by
      rw [rd_U]
      refine (rd_pow4_three _ _ _).trans ?_
      have e : ∀ m, ((sc.dw m s * d.rho x a) ^ m) ^ 4 =
          sc.dw m s ^ (4 * m) * d.rho x a ^ (2 * (2 * m)) := fun m => by
        rw [← pow_mul, mul_pow, show m * 4 = 4 * m by ring, show 2 * (2 * m) = 4 * m by ring]
      simp only [e] at hT8
      have e2 : (d.rho x a ^ 30) ^ 4 = d.rho x a ^ (2 * 60) := by rw [← pow_mul]
      rw [e2, one_pow]
      linarith
    have hcD : 0 ≤ d.mass x * d.D x a ^ 2 := mul_nonneg (hc x).le (sq_nonneg _)
    calc d.mass x * Uw sc d s s {a} x ^ 4 * d.D x a ^ 2 =
        (d.mass x * d.D x a ^ 2) * Uw sc d s s {a} x ^ 4 := by ring
      _ ≤ (d.mass x * d.D x a ^ 2) * (27 * (1 + d.rho x a ^ (2 * 60) +
          8 * ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.rho x a ^ (2 * (2 * m)))) :=
          mul_le_mul_of_nonneg_left hU4 hcD
      _ = 27 * (r 0 x + r 60 x + 8 * ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) * r (2 * m) x) := by
          have key : d.mass x * d.D x a ^ 2 *
              ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) * d.rho x a ^ (2 * (2 * m)) =
              ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) *
                (d.mass x * d.rho x a ^ (2 * (2 * m)) * d.D x a ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
          simp only [hr, mul_zero, pow_zero, mul_one]
          linear_combination (27 * 8) * key
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h0 : ∑ x, r 0 x ≤ d.J 0 := rd_row_le_J d hDs 0 a
  have h60 : ∑ x, r 60 x ≤ d.J 60 := rd_row_le_J d hDs 60 a
  have hm : ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ∑ x, r (2 * m) x ≤ 8 := by
    calc ∑ m ∈ sc.orders, sc.dw m s ^ (4 * m) * ∑ x, r (2 * m) x ≤ ∑ m ∈ sc.orders, (4 : ℝ) :=
          Finset.sum_le_sum fun m hm => (mul_le_mul_of_nonneg_left
            (rd_row_le_J d hDs (2 * m) a) (pow_nonneg (hdw m hm) _)).trans (hJ m hm)
      _ = 4 * sc.orders.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 8 := by
          have : (sc.orders.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          linarith
  linarith

end Aux

open Filter Topology

/-- The distance `ρ_{xa}` of a state depends on the time only. -/
private theorem rd_rho_time {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (Z : Site l → ℝ) (x a : Site l) :
    (stateData' H0 E γ (Z, p.2)).rho x a = (stateData' H0 E γ p).rho x a := by
  have h : ∀ q : (Site l → ℝ) × ℝ, (stateData' H0 E γ q).h = remVar γ q.2 / (1 / γ) :=
    fun _ => rfl
  simp only [RespData.rho, h]

/-- (9.8) as a generator bound for the base `H₀ + diag Z` with the guard
parameters `q, J, K_V, K₄₀` leading and `𝒜` bound after the schedule: `A_min` after
`k, δ, λ_op, j`, before `𝒜`; `C` after `𝒜`, before `H₀`. -/
theorem flow_rowDrift' (q J KV K40 : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J)
    (K60 κm κp : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (k : ℕ) (δ lamOp : ℝ) (hk : 600 ≤ k) (hδ : 0 < δ)
    (hl0 : 0 < lamOp) (hl1 : lamOp ≤ 1) (j : ℕ) (hj : j ≤ 2 * k) :
    ∃ Amin₀ : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (G : Spatial.CellGrid l) (a : Site l),
      RealSym H0 → 0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV K40 40 →
      (stateData' H0 E γ (Z, s)).J 60 ≤ K60 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      genAt H0 E γ (fun d => rowF d j a) Z s ≤
          -(1 + j) * rowF (stateData' H0 E γ (Z, s)) j a +
            6 * rowPair (stateData' H0 E γ (Z, s)) j a + C * Real.sqrt γ ∧
        bracketAt H0 E γ (fun d => rowF d j a) Z s ≤ C * γ := by
  obtain ⟨Cv, hCv⟩ : ∃ x : ℝ, x = 1 + (1 / δ) ^ k := ⟨_, rfl⟩
  obtain ⟨CH, hCH⟩ : ∃ x : ℝ, x = (27 * (J + max K60 0 + 64)) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨C1, A1, hC1, H1⟩ := probe_injection'' q J K60 KV K40 CH Cv κm κp 1
    hq hJ hκ k δ lamOp hk hδ hl0 hl1
  obtain ⟨C2, A2, hC2, H2⟩ := probe_bracketV'' q J K60 KV K40 CH Cv κm κp 1
    hq hJ hκ k δ lamOp hk hδ hl0 hl1
  refine ⟨max A1 A2, fun sc Amin hval hsk hsl hA Ac => ?_⟩
  obtain ⟨-, hord, -, hdk, hdpos, -, -, -, ⟨Ab, hAb⟩, hAm1, hAm, -, -⟩ := id hval
  have hA1 : ∀ t, 1 ≤ sc.A t := fun t => hAm1.trans (hAm t)
  have hAAb : ∀ t, sc.A t ≤ Ab := fun t => hAb ⟨t, rfl⟩
  have hAb0 : 0 < Ab := zero_lt_one.trans_le ((hA1 0).trans (hAAb 0))
  have he1 : (0 : ℝ) ≤ 2 + dExp := by simp only [dExp]; norm_num
  have he2 : (0 : ℝ) ≤ 2 * (2 + dExp) := by simp only [dExp]; norm_num
  have hP1 : 0 < Ab ^ (2 + dExp) := Real.rpow_pos_of_pos hAb0 _
  have hP2 : 0 < Ab ^ (2 * (2 + dExp)) := Real.rpow_pos_of_pos hAb0 _
  refine ⟨C1 * (Ab ^ (2 + dExp) + Ab ^ (2 * (2 + dExp))) + C2 * Ab ^ (2 * (2 + dExp)),
    add_pos (mul_pos hC1 (add_pos hP1 hP2)) (mul_pos hC2 hP2), ?_⟩
  intro l _ H0 E γ s Z G a hH hγ hγ1 hp hRG hJ60 hcomp hMB
  obtain ⟨hm, hβ, hy, hc, hGs, hDs, hD0, hsum⟩ := rd_state hH hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  -- the orders and the weights
  have hkO : k ∈ sc.orders := by
    rcases hord with h | h <;> rw [h, hsk] <;> simp
  have hcard : sc.orders.card ≤ 2 := by
    rcases hord with h | h <;> rw [h]
    · simp
    · exact (Finset.card_insert_le _ _).trans (by simp)
  have hdw : ∀ m ∈ sc.orders, 0 ≤ sc.dw m s := fun m hm' => by
    by_cases hmk : m = sc.k
    · rw [hmk, hdk]
      exact hδ.le
    · exact (hdpos m hm' hmk s).1.le
  set ξ : Site l → ℂ := Pi.single a 1 with hξ
  set v : ℝ → Site l → ℝ := fun t x => Real.sqrt ((stateData' H0 E γ (Z, t)).rho x a) ^ j
    with hvdef
  set v4' : Site l → ℝ := fun x => -(j : ℝ) * v s x ^ 4 with hv4def
  have hR : sqSum (probeZ d ξ) = d.m * d.y a := rd_R d hm hβ hy hDs hsum a
  have hR0 : 0 < sqSum (probeZ d ξ) := hR ▸ mul_pos hm (hy a)
  have hρ0 : ∀ x, 0 ≤ d.rho x a := fun x =>
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hvU : ∀ x, 0 ≤ v s x ∧ v s x ≤ Cv * Uw sc d s s {a} x := fun x => by
    refine ⟨pow_nonneg (Real.sqrt_nonneg _) _, ?_⟩
    have hT0 : ∀ m ∈ sc.orders, 0 ≤ (sc.dw m s * d.rho x a) ^ m := fun m hm' =>
      pow_nonneg (mul_nonneg (hdw m hm') (hρ0 x)) m
    have hTk : (δ * d.rho x a) ^ k ≤ ∑ m ∈ sc.orders, (sc.dw m s * d.rho x a) ^ m := by
      have h := Finset.single_le_sum hT0 hkO
      have e : sc.dw k s = δ := hsk ▸ hdk s
      rwa [e] at h
    have hS0 : 0 ≤ ∑ m ∈ sc.orders, (sc.dw m s * d.rho x a) ^ m := Finset.sum_nonneg hT0
    have h30 : 0 ≤ d.rho x a ^ 30 := pow_nonneg (hρ0 x) _
    rw [hCv, rd_U]
    exact rd_vU (hρ0 x) hδ hj (by linarith) (by linarith)
  have hv : ∀ x, HasDerivAt (fun t => v t x ^ 4) (v4' x) s := fun x =>
    rd_vderiv H0 E hγ Z a j s x
  have hv4 : ∀ x, v4' x ≤ -(j : ℝ) * v s x ^ 4 := fun x => le_rfl
  have hdiam : ∀ b ∈ ({a} : Finset (Site l)), ∀ b' ∈ ({a} : Finset (Site l)),
      d.rho b b' ≤ 1 * Real.exp ((s - s) / 2) := fun b hb b' hb' => by
    rw [Finset.mem_singleton.1 hb, Finset.mem_singleton.1 hb']
    simp [RespData.rho, torusDist, cyclicDist]
  have hRG8 : RespGuard d q J Ac KV K40 8 := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRG
    exact ⟨h1, h2, h3, (rd_I_mono d hc hD0).trans h4, h5, h6⟩
  -- the outputs in both orientations
  have hJ0 : d.J 0 ≤ J := hRG.2.1
  have hK : 0 ≤ 27 * (J + max K60 0 + 64) := by
    have := le_max_right K60 0
    linarith
  have hCH0 : 0 ≤ CH := hCH ▸ Real.rpow_nonneg hK _
  have hCH4 : CH ^ 4 = 27 * (J + max K60 0 + 64) := by
    rw [hCH, ← Real.rpow_natCast, ← Real.rpow_mul hK]
    norm_num
  have hS : ∑ x, d.mass x * Uw sc d s s {a} x ^ 4 * d.D x a ^ 2 ≤ CH ^ 4 := by
    refine (rd_Usum sc d hc hDs s a hcard hdw hMB.1).trans ?_
    rw [hCH4]
    have := le_max_left K60 0
    linarith
  have hzsq : ∀ x, ‖probeZ d ξ x‖ ^ 2 = sqSum (probeZ d ξ) * (d.mass x * d.D x a) := fun x => by
    rw [hR]
    exact rd_zsq d hm hβ hy a x
  have hzU := rd_wNorm d hc a (Uw sc d s s {a}) (probeZ d ξ) hR0.le hzsq hCH0 hS
  have hzhU := rd_wNorm d hc a (Uw sc d s s {a}) (probeZhat d ξ) hR0.le
    (fun x => by rw [rd_zhat d hGs a x]; exact hzsq x) hCH0 hS
  -- (7.14) and the bracket rate
  have hdrift := H1 sc Amin hval hsk hsl ((le_max_left _ _).trans hA) Ac l H0 E γ (j : ℝ) s (Z, s) G
    {a} ξ v v4' hH hγ hp (Nat.cast_nonneg j) le_rfl hRG8 hJ60 hcomp hMB
    (Finset.singleton_nonempty a) hdiam hvU hv hv4 hzU hzhU hR0
  have hbr := H2 sc Amin hval hsk hsl ((le_max_right _ _).trans hA) Ac l H0 E γ s (Z, s) G {a} ξ
    (v s) hH hγ hp le_rfl hRG8 hJ60 hcomp hMB (Finset.singleton_nonempty a) hdiam hvU hzU hzhU hR0
  -- the probe ratio is the row functional on the open root domain
  have hopen := ((rootField_smooth' (l := l) E γ hγ).1 H0 hH).1
  have hagree : ∀ p' ∈ rootDomain' H0 E γ,
      probeF (stateData' H0 E γ p') (v p'.2) (probeZ (stateData' H0 E γ p') ξ) /
        sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 = rowF (stateData' H0 E γ p') j a :=
    fun p' hp' => by
      obtain ⟨hm', hβ', hy', -, -, hDs', -, hsum'⟩ := rd_state hH hγ hp'
      exact rd_ratio _ hm' hβ' hy' hDs' hsum' j a _
        (fun x => (rd_v4 (stateData' H0 E γ (Z, p'.2)) j x a).trans
          (by rw [rd_rho_time H0 E γ p' Z x a]))
  have hF1 : (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
      (probeZ (stateData' H0 E γ p') ξ) / sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ))
      =ᶠ[𝓝 (Z, s)] fun p' => ((rowF (stateData' H0 E γ p') j a : ℝ) : ℂ) := by
    filter_upwards [hopen.mem_nhds hp] with p' hp'
    rw [hagree p' hp']
  have hΨ := rd_rowF_smooth hH hγ hp j a
  have hgen := rd_gen γ hF1 hΨ
  have hz : Tendsto (fun Z' : Site l → ℝ => (Z', s)) (𝓝 Z) (𝓝 (Z, s)) :=
    (by fun_prop : Continuous fun Z' : Site l → ℝ => (Z', s)).tendsto Z
  have hF2 : (fun Z' => ((probeF (stateData' H0 E γ (Z', s)) (v s)
      (probeZ (stateData' H0 E γ (Z', s)) ξ) /
        sqSum (probeZ (stateData' H0 E γ (Z', s)) ξ) ^ 2 : ℝ) : ℂ))
      =ᶠ[𝓝 Z] fun Z' => ((rowF (stateData' H0 E γ (Z', s)) j a : ℝ) : ℂ) := by
    filter_upwards [hz.eventually (hopen.mem_nhds hp)] with Z' hZ'
    exact congrArg (fun t : ℝ => (t : ℂ)) (hagree (Z', s) hZ')
  have hΨZ : DifferentiableAt ℝ (fun Z' => rowF (stateData' H0 E γ (Z', s)) j a) Z :=
    (hΨ.comp Z (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hnoise := rd_noise (Ψ := fun p' => rowF (stateData' H0 E γ p') j a) (p := (Z, s))
    (F := fun p' => ((probeF (stateData' H0 E γ p') (v s) (probeZ (stateData' H0 E γ p') ξ) /
      sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) : ℂ)) γ hF2 hΨZ
    (mul_pos hγ (Real.exp_pos _)).le
  -- the error terms
  have hAs : 0 ≤ sc.A s := zero_le_one.trans (hA1 s)
  have hQ1 : sc.A s ^ (2 + dExp) ≤ Ab ^ (2 + dExp) := Real.rpow_le_rpow hAs (hAAb s) he1
  have hQ2 : sc.A s ^ (2 * (2 + dExp)) ≤ Ab ^ (2 * (2 + dExp)) :=
    Real.rpow_le_rpow hAs (hAAb s) he2
  have hQ20 : 0 ≤ sc.A s ^ (2 * (2 + dExp)) := Real.rpow_nonneg hAs _
  have hsg0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hγs : γ ≤ Real.sqrt γ := by
    have h1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
    have h2 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
    nlinarith
  refine ⟨?_, ?_⟩
  · have e : genAt H0 E γ (fun d => rowF d j a) Z s =
        (gen γ (fun p' => ((probeF (stateData' H0 E γ p') (v p'.2)
          (probeZ (stateData' H0 E γ p') ξ) / sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) :
            ℂ)) (Z, s)).re := by
      rw [hgen]
      rfl
    rw [e]
    refine hdrift.trans ?_
    rw [hagree (Z, s) hp, mul_div_assoc,
      rd_pair d hm hβ hy hDs hsum j a (v s) (fun x => rd_v4 d j x a)]
    have h1 : sc.A s ^ (2 + dExp) * Real.sqrt γ ≤ Ab ^ (2 + dExp) * Real.sqrt γ :=
      mul_le_mul_of_nonneg_right hQ1 hsg0
    have h2 : sc.A s ^ (2 * (2 + dExp)) * γ ≤ Ab ^ (2 * (2 + dExp)) * Real.sqrt γ :=
      mul_le_mul hQ2 hγs hγ.le hP2.le
    have h3 : C1 * (sc.A s ^ (2 + dExp) * Real.sqrt γ + sc.A s ^ (2 * (2 + dExp)) * γ) ≤
        C1 * (Ab ^ (2 + dExp) + Ab ^ (2 * (2 + dExp))) * Real.sqrt γ := by
      rw [mul_assoc, add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC1.le
    have h4 : 0 ≤ C2 * Ab ^ (2 * (2 + dExp)) * Real.sqrt γ :=
      mul_nonneg (mul_pos hC2 hP2).le hsg0
    nlinarith
  · have e : bracketAt H0 E γ (fun d => rowF d j a) Z s =
        ∑ y, ‖noiseCoef γ (fun p' => ((probeF (stateData' H0 E γ p') (v s)
          (probeZ (stateData' H0 E γ p') ξ) / sqSum (probeZ (stateData' H0 E γ p') ξ) ^ 2 : ℝ) :
            ℂ)) (Z, s) y‖ ^ 2 := by
      rw [hnoise]
      rfl
    rw [e]
    refine hbr.trans ?_
    have h1 : C2 * sc.A s ^ (2 * (2 + dExp)) * γ ≤ C2 * Ab ^ (2 * (2 + dExp)) * γ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2 hC2.le) hγ.le
    have h2 : 0 ≤ C1 * (Ab ^ (2 + dExp) + Ab ^ (2 * (2 + dExp))) * γ :=
      mul_nonneg (mul_pos hC1 (add_pos hP1 hP2)).le hγ.le
    nlinarith

/-- (9.8) as a generator bound (via (7.14), `κ = j`, singleton
input `e_a`) for the base `H₀ + diag Z` with `H₀` real symmetric: at a state in the guard of order
40 with `0 ≤ q < 1`, `1 ≤ J`, the matrix bounds (9.6) and a comparable grid, for `j ≤ 2k`,
`(∂_s + (β/2)Δ)F_{j,a} ≤ −(1+j)F_{j,a} + 6⟨ρ^{2j}f, Pf⟩_c + C/√𝔪` and bracket rate `≤ C/𝔪`;
`A_min` after `k, δ, λ_op, j`, and `C` after the schedule, before `H₀`. -/
theorem flow_rowDrift (gp : GuardPar) (hq : 0 ≤ gp.q ∧ gp.q < 1) (hJ : 1 ≤ gp.J)
    (K60 κm κp : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (k : ℕ) (δ lamOp : ℝ) (hk : 600 ≤ k) (hδ : 0 < δ)
    (hl0 : 0 < lamOp) (hl1 : lamOp ≤ 1) (j : ℕ) (hj : j ≤ 2 * k) :
    ∃ Amin₀ : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin →
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (G : Spatial.CellGrid l) (a : Site l),
      RealSym H0 → 0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      (stateData' H0 E γ (Z, s)).J 60 ≤ K60 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      genAt H0 E γ (fun d => rowF d j a) Z s ≤
          -(1 + j) * rowF (stateData' H0 E γ (Z, s)) j a +
            6 * rowPair (stateData' H0 E γ (Z, s)) j a + C * Real.sqrt γ ∧
        bracketAt H0 E γ (fun d => rowF d j a) Z s ≤ C * γ := by
  obtain ⟨Amin₀, h⟩ :=
    flow_rowDrift' gp.q gp.J gp.KV gp.K40 hq hJ K60 κm κp hκ k δ lamOp hk hδ hl0 hl1 j hj
  exact ⟨Amin₀, fun sc Amin h1 h2 h3 h4 => h sc Amin h1 h2 h3 h4 gp.Ac⟩

end Anderson2D.Flow
