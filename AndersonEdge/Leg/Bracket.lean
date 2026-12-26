module

public import Anderson2D.Flow.LocalDrift
public import Anderson2D.Flow.BaseSpatial
public import Anderson2D.SiteTest.ScalarBase
public import Anderson2D.Stage.ConjActiveDil

/-!
# The matrix brackets of `W` and `Q` and their traces

§15.4 [sub:continuation-4], "Two matrices": at one state inside the guard, the matrix bracket rates
of the normalized `W_ab = |C_ab|²/u` and of `Q` are at most `C/u`, and their traces are at most
`C∑_ac_a`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace AndersonEdge

/-! ### One positive root -/

/-- The rows at a positive root with a strict gap: `C` and `D` are symmetric,
`|C_ab|² = uc_ac_bD_ab`, `∑_bc_bD_ab = 1` and `∑_bc_bD_ab² ≤ J₀`. -/
private theorem bracket_rows {l : ℕ} [NeZero l] (d : RespData l) {H : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H) {E q : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧
      (∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b) ∧
      (∀ a b, d.D b a = d.D a b) ∧ (∀ a b, 0 ≤ d.D a b) ∧
      (∀ a, ∑ b, d.mass b * d.D a b = 1) ∧
      ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ d.J 0 := by
  obtain ⟨hsym, -, -, -, -, hsum, hmass', -⟩ := resp_markov hH.1 hH.2 d hm hβ hν hG hq hgap
  have hmass : ∀ a, 0 < d.mass a := fun a => (hmass' a).1
  have hCs : ∀ a b, d.C b a = d.C a b := fun a b => congrFun (congrFun hsym a) b
  refine ⟨hmass, hCs, fun a b => ?_, fun a b => ?_, fun a b => ?_, hsum, fun a => ?_⟩
  · have ha := (hmass a).ne'
    have hb := (hmass b).ne'
    have hm0 := hm.ne'
    unfold RespData.D
    field_simp
  · unfold RespData.D
    rw [hCs a b]
    ring
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le)
  · unfold RespData.J
    refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove a)
    exact Finset.sum_congr rfl fun b _ => by rw [Nat.mul_zero, pow_zero, mul_one]

/-- The entry `N_ab = −∑_zC_azξ_zC_zb` of the noise (14.2) [eq:F21]. -/
private theorem bracket_entry {l : ℕ} [NeZero l] (d : RespData l) (j a b : Site l) :
    d.Nxi j a b = -∑ z, d.C a z * d.ξ j z * d.C z b := by
  unfold RespData.Nxi
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- §15.4 [sub:continuation-4]: `𝐄|N_ab|² ≤ Cuc_ac_bJ₀` for the noise `N = −C D_ξ C`,
`D_ξ` the diagonal matrix of `ξ`. -/
theorem bracket_N (q J : ℝ) (hq : 0 ≤ q ∧ q < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l]
    (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l), RealSym H → 0 < d.β → 0 < d.m →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      OpNormLe (analyticQ d.G d.β) q → d.J 0 ≤ J → ∀ a b,
      ∑ j, ‖d.Nxi j a b‖ ^ 2 ≤ C * d.m * d.mass a * d.mass b * d.J 0 := by
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨((1 - q) ^ 2)⁻¹, by positivity, ?_⟩
  intro l _ H E d hH hβ hm hν hG hgap _ a b
  obtain ⟨hmass, -, hC2, hDs, -, -, hJ2⟩ := bracket_rows d hH hm hβ hν hG hq hgap
  have hNxi : ∀ j, d.Nxi j a b =
      -∑ z, (d.mass z : ℂ) * (d.C a z * d.C z b / (d.mass z : ℂ)) * d.ξ j z := fun j => by
    rw [bracket_entry]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have : (d.mass z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hmass z).ne'
    field_simp
  simp only [hNxi, norm_neg]
  refine ((resp_white hH.1 hH.2 d hm hβ hν hG hq hgap).1
    fun z => d.C a z * d.C z b / (d.mass z : ℂ)).trans ?_
  have e : ∀ z, d.mass z * ‖d.C a z * d.C z b / (d.mass z : ℂ)‖ ^ 2 =
      d.m ^ 2 * d.mass a * d.mass b * (d.mass z * d.D a z * d.D b z) := fun z => by
    have := (hmass z).ne'
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hmass z).le, div_pow,
      mul_pow, hC2, hC2, hDs b z]
    field_simp
  have hAM : ∑ z, d.mass z * d.D a z * d.D b z ≤ d.J 0 := by
    have : ∀ z, d.mass z * d.D a z * d.D b z ≤
        (d.mass z * d.D a z ^ 2 + d.mass z * d.D b z ^ 2) / 2 := fun z => by
      nlinarith [mul_nonneg (hmass z).le (sq_nonneg (d.D a z - d.D b z))]
    refine (Finset.sum_le_sum fun z _ => this z).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith [hJ2 a, hJ2 b]
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum, div_le_iff₀ (by positivity)]
  have hma := hmass a
  have hmb := hmass b
  calc d.m ^ 2 * d.mass a * d.mass b * (∑ z, d.mass z * d.D a z * d.D b z)
      ≤ d.m ^ 2 * d.mass a * d.mass b * d.J 0 := mul_le_mul_of_nonneg_left hAM (by positivity)
    _ = ((1 - q) ^ 2)⁻¹ * d.m * d.mass a * d.mass b * d.J 0 * (d.m * (1 - q) ^ 2) := by
        have := h1q.ne'
        field_simp

/-! ### The noise coefficients along the potential -/

/-- The noise of `|F|²/m` for a function `F` of the state that is differentiable in `Z`. -/
private theorem bracket_noise_sq {l : ℕ} [NeZero l] (γ m : ℝ) (F : (Site l → ℝ) × ℝ → ℂ)
    (p : (Site l → ℝ) × ℝ) (j : Site l) (hF : DifferentiableAt ℝ (fun Z => F (Z, p.2)) p.1) :
    noiseCoef γ (fun p' => ((‖F p'‖ ^ 2 / m : ℝ) : ℂ)) p j =
      ((2 * ((starRingEnd ℂ) (F p) * noiseCoef γ F p j).re / m : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p.1 (hF.hasFDerivAt.norm_sq.mul_const m⁻¹)
  have e : (fun Z => ((‖F (Z, p.2)‖ ^ 2 / m : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ fun Z => ‖F (Z, p.2)‖ ^ 2 * m⁻¹ := by
    funext Z
    simp [div_eq_mul_inv]
  unfold noiseCoef
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    Complex.inner, Complex.ofRealCLM_apply, Prod.mk.eta, smul_eq_mul, nsmul_eq_mul]
  rw [mul_left_comm ((starRingEnd ℂ) (F p)), Complex.re_ofReal_mul,
    mul_comm ((starRingEnd ℂ) (F p))]
  push_cast
  ring

/-- The noise of a difference of functions of the state that are differentiable in `Z`. -/
private theorem bracket_noise_sub {l : ℕ} [NeZero l] (γ : ℝ) (F G : (Site l → ℝ) × ℝ → ℂ)
    (p : (Site l → ℝ) × ℝ) (j : Site l) (hF : DifferentiableAt ℝ (fun Z => F (Z, p.2)) p.1)
    (hG : DifferentiableAt ℝ (fun Z => G (Z, p.2)) p.1) :
    noiseCoef γ (fun p' => F p' - G p') p j = noiseCoef γ F p j - noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_sub hF hG, sub_apply, mul_sub]

/-- The noise of `βF²`, where `β` does not depend on `Z`. -/
private theorem bracket_noise_pow {l : ℕ} [NeZero l] (γ : ℝ) (F : (Site l → ℝ) × ℝ → ℂ)
    (p : (Site l → ℝ) × ℝ) (j : Site l) (hF : DifferentiableAt ℝ (fun Z => F (Z, p.2)) p.1) :
    noiseCoef γ (fun p' => (remVar γ p'.2 : ℂ) * F p' ^ 2) p j =
      (remVar γ p.2 : ℂ) * (2 * F p * noiseCoef γ F p j) := by
  have h := (hF.hasFDerivAt.pow 2).const_mul (remVar γ p.2 : ℂ)
  unfold noiseCoef
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Prod.mk.eta]
  push_cast
  ring

/-- The entries of `C` and the masses of the state are differentiable in `Z`. -/
private theorem bracket_diff {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (a b : Site l) :
    DifferentiableAt ℝ (fun Z => (stateData' H0 E γ (Z, p.2)).C a b) p.1 ∧
      DifferentiableAt ℝ (fun Z => (stateData' H0 E γ (Z, p.2)).mass a) p.1 := by
  have h := Anderson2D.Probe.stateData_contDiff' hH hγ hp 0 a b
  have hι : DifferentiableAt ℝ (fun Z : Site l → ℝ => (Z, p.2)) p.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact ⟨DifferentiableAt.comp (g := fun p' => (stateData' H0 E γ p').C a b) p.1
      (h.2.2.2.1.differentiableAt (by norm_num)) hι,
    DifferentiableAt.comp (g := fun p' => (stateData' H0 E γ p').mass a) p.1
      (h.2.2.1.differentiableAt (by norm_num)) hι⟩

/-- The noise of `T⁰_ab = |C_ab|²/u`: by (14.2) [eq:F21] it is
`2Re(C̄_abN_ab)/u + (r_a + r_b)|C_ab|²/u`, `r = Im u(j)`, and it is the noise of the masses on the
diagonal minus the noise of `ℒ`. -/
private theorem bracket_noise_T0 {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (j a b : Site l) :
    let d := stateData' H0 E γ p
    let t : ℝ := 2 * ((starRingEnd ℂ) (d.C a b) * d.Nxi j a b).re / d.m +
      ((d.u j a).im + (d.u j b).im) * (‖d.C a b‖ ^ 2 / d.m)
    noiseCoef γ (fun p' => (((stateData' H0 E γ p').T0 a b : ℝ) : ℂ)) p j = (t : ℂ) ∧
      t = (if a = b then d.mass a * (2 * (d.u j a).im) else 0) - stateDN' H0 E γ p j a b := by
  intro d t
  have hC := (bracket_diff hH hγ hp a b).1
  have hc := (bracket_diff hH hγ hp a b).2
  have hm : ∀ p', (stateData' H0 E γ p').m = 1 / γ := fun _ => rfl
  have eT : (fun p' => (((stateData' H0 E γ p').T0 a b : ℝ) : ℂ)) =
      fun p' => ((‖(stateData' H0 E γ p').C a b‖ ^ 2 / (1 / γ) : ℝ) : ℂ) := by
    funext p'
    simp only [RespData.T0, hm]
  have hT : noiseCoef γ (fun p' => (((stateData' H0 E γ p').T0 a b : ℝ) : ℂ)) p j = (t : ℂ) := by
    rw [eT, bracket_noise_sq γ (1 / γ) (fun p' => (stateData' H0 E γ p').C a b) p j hC,
      (C_response' hH hγ hp j a b).1]
    have e : ((starRingEnd ℂ) (d.C a b) * (d.Nxi j a b +
        ((((d.u j a).im + (d.u j b).im) / 2 : ℝ) : ℂ) * d.C a b)).re =
        ((starRingEnd ℂ) (d.C a b) * d.Nxi j a b).re +
          ((d.u j a).im + (d.u j b).im) / 2 * ‖d.C a b‖ ^ 2 := by
      rw [mul_add, Complex.add_re, mul_left_comm ((starRingEnd ℂ) (d.C a b)), Complex.conj_mul',
        Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdm : d.m = 1 / γ := hm p
    change ((2 * ((starRingEnd ℂ) (d.C a b) * (d.Nxi j a b +
      ((((d.u j a).im + (d.u j b).im) / 2 : ℝ) : ℂ) * d.C a b)).re / (1 / γ) : ℝ) : ℂ) = (t : ℂ)
    rw [e, ← hdm]
    simp only [t]
    congr 1
    ring
  refine ⟨hT, ?_⟩
  set F : (Site l → ℝ) × ℝ → ℂ := fun p' =>
    if a = b then (((stateData' H0 E γ p').mass a : ℝ) : ℂ) else 0 with hF
  have eL : (fun p' => (((stateData' H0 E γ p').Lap a b : ℝ) : ℂ)) =
      fun p' => F p' - (((stateData' H0 E γ p').T0 a b : ℝ) : ℂ) := by
    funext p'
    simp only [hF, RespData.Lap, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hFd : DifferentiableAt ℝ (fun Z => F (Z, p.2)) p.1 := by
    by_cases h : a = b
    · simp only [hF, h, ↓reduceIte]
      exact DifferentiableAt.comp (g := Complex.ofRealCLM) p.1
        Complex.ofRealCLM.differentiableAt (bracket_diff hH hγ hp b b).2
    · simp only [hF, h, ↓reduceIte]
      exact differentiableAt_const _
  have hTd : DifferentiableAt ℝ
      (fun Z => (((stateData' H0 E γ (Z, p.2)).T0 a b : ℝ) : ℂ)) p.1 := by
    have e : (fun Z => (((stateData' H0 E γ (Z, p.2)).T0 a b : ℝ) : ℂ)) =
        fun Z => ((‖(stateData' H0 E γ (Z, p.2)).C a b‖ ^ 2 / (1 / γ) : ℝ) : ℂ) :=
      funext fun Z => congrFun eT (Z, p.2)
    have h1 : DifferentiableAt ℝ
        (fun Z => ‖(stateData' H0 E γ (Z, p.2)).C a b‖ ^ 2 / (1 / γ)) p.1 := by
      simp only [div_eq_mul_inv _ (1 / γ)]
      exact (hC.norm_sq ℝ).mul_const _
    rw [e]
    exact DifferentiableAt.comp (g := Complex.ofRealCLM) p.1
      Complex.ofRealCLM.differentiableAt h1
  have hFn : noiseCoef γ F p j =
      ((if a = b then d.mass a * (2 * (d.u j a).im) else 0 : ℝ) : ℂ) := by
    by_cases h : a = b
    · simp only [hF, h, ↓reduceIte]
      exact (logY_response' hH hγ hp j b).2.2.1
    · simp only [hF, h, ↓reduceIte]
      simp [noiseCoef]
  have hL := bracket_noise_sub γ F (fun p' => (((stateData' H0 E γ p').T0 a b : ℝ) : ℂ))
    p j hFd hTd
  rw [hFn, hT, ← eL, ← Complex.ofReal_sub] at hL
  have hDN : stateDN' H0 E γ p j a b =
      (if a = b then d.mass a * (2 * (d.u j a).im) else 0) - t := by
    unfold stateDN'
    rw [hL, Complex.ofReal_re]
  rw [hDN]
  ring

/-! ### The two matrices -/

/-- `‖x − y‖² ≤ 2(‖x‖² + ‖y‖²)`. -/
private theorem bracket_norm_sub (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ x y
  nlinarith [sq_nonneg ‖x + y‖]

/-- The Dirichlet form of the reversible Markov matrix `P_ab = c_bD_ab` is at most `4‖g‖²_c`. -/
private theorem bracket_dirichlet {l : ℕ} [NeZero l] (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a)
    (hDs : ∀ a b, d.D b a = d.D a b) (hD0 : ∀ a b, 0 ≤ d.D a b)
    (hD1 : ∀ a, ∑ b, d.mass b * d.D a b = 1) (g : Site l → ℂ) :
    ∑ a, d.mass a * d.varAt g a ≤ 4 * ∑ a, d.mass a * ‖g a‖ ^ 2 := by
  have h1 : ∑ a, ∑ b, d.mass a * (d.mass b * d.D a b) * ‖g a‖ ^ 2 =
      ∑ a, d.mass a * ‖g a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hD1, mul_one]
  have h2 : ∑ a, ∑ b, d.mass a * (d.mass b * d.D a b) * ‖g b‖ ^ 2 =
      ∑ a, d.mass a * ‖g a‖ ^ 2 := by
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hDs a b]
    ring
  have h3 : ∀ a, d.mass a * d.varAt g a ≤
      ∑ b, (2 * (d.mass a * (d.mass b * d.D a b) * ‖g b‖ ^ 2) +
        2 * (d.mass a * (d.mass b * d.D a b) * ‖g a‖ ^ 2)) := fun a => by
    unfold RespData.varAt RespData.P
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h0 : 0 ≤ d.mass a * (d.mass b * d.D a b) :=
      mul_nonneg (hc a) (mul_nonneg (hc b) (hD0 a b))
    have := mul_le_mul_of_nonneg_left (bracket_norm_sub (g b) (g a)) h0
    linarith
  refine (Finset.sum_le_sum fun a _ => h3 a).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-- §15.4 [sub:continuation-4]: the noise of `Γ^{−1/2}WΓ^{−1/2}`, with `Γ` frozen at masses `μ`
comparable to `c`, has matrix bracket rate at most `C/u` and trace at most `C∑_ac_a`. -/
theorem bracket_W (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ) (μ : Site l → ℝ), RealSym H0 → 0 < γ → γ ≤ 1 →
      p ∈ rootDomain' H0 E γ → RespGuard (stateData' H0 E γ p) q J A KV KI 40 →
      (∀ a, (stateData' H0 E γ p).mass a / 16 ≤ μ a) →
      let W : Site l → Matrix (Site l) (Site l) ℂ := fun j => of fun a b =>
        noiseCoef γ (fun p' => (((stateData' H0 E γ p').T0 a b : ℝ) : ℂ)) p j /
          ((Real.sqrt (μ a) * Real.sqrt (μ b) : ℝ) : ℂ)
      (∀ f : Site l → ℂ, ∑ j, ∑ a, ‖(W j *ᵥ f) a‖ ^ 2 ≤ C * γ * ∑ a, ‖f a‖ ^ 2) ∧
        ∑ j, ∑ a, ∑ b, ‖W j a b‖ ^ 2 ≤ C * ∑ a, (stateData' H0 E γ p).mass a := by
  obtain ⟨Cq, hCq, hrate⟩ := resp_bracketRates' q hq
  obtain ⟨CN, hCN, hN⟩ := bracket_N q J hq
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hJp : 0 < J := by linarith
  have hK : 0 < Cq * (Real.sqrt J * A ^ 2 + J) :=
    mul_pos hCq (add_pos (mul_pos (Real.sqrt_pos.2 hJp) (pow_pos (one_pos.trans_le hA) 2)) hJp)
  set K := Cq * (Real.sqrt J * A ^ 2 + J) with hKdef
  refine ⟨2048 * (J / (1 - q) ^ 2 + K) + 2048 * (CN * J + J ^ 2 / (1 - q) ^ 2),
    by positivity, ?_⟩
  intro l _ H0 E γ p μ hH hγ hγ1 hp hg hμ W
  obtain ⟨hβ, hm, H, E', hH', hν, hG⟩ := Anderson2D.Stage.conjActiveDil_rootState hH hγ hp
  have hmγ : (stateData' H0 E γ p).m = γ⁻¹ := one_div γ
  obtain ⟨hmass, -, hC2, hDs, hD0, hD1, hD2⟩ := bracket_rows _ hH' hm hβ hν hG hq hg.1
  have hwhite := (resp_white hH'.1 hH'.2 _ hm hβ hν hG hq hg.1).2.2.1
  have hline := fun g => (hrate l H0 E γ J A p hH hγ hp hg.1 hg.2.1 hg.2.2.1 g g).1
  have hT0 := fun j a b => bracket_noise_T0 hH hγ hp j a b
  have hNN := fun a b => hN l H _ _ hH' hβ hm hν hG hg.1 hg.2.1 a b
  set d := stateData' H0 E γ p with hd
  have hJ0 : d.J 0 ≤ J := hg.2.1
  have hμp : ∀ a, 0 < μ a := fun a =>
    lt_of_lt_of_le (div_pos (hmass a) (by norm_num)) (hμ a)
  have hr : ∀ a, ∑ j, (d.u j a).im ^ 2 ≤ J * γ / (1 - q) ^ 2 := fun a => by
    have h1 : ∑ j, (d.u j a).im ^ 2 ≤ ∑ j, ‖d.u j a‖ ^ 2 := Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have e : J * γ / (1 - q) ^ 2 = J / (d.m * (1 - q) ^ 2) := by
      rw [hmγ]
      field_simp
    rw [e]
    exact h1.trans ((hwhite a).trans
      (div_le_div_of_nonneg_right ((hD2 a).trans hJ0) (by positivity)))
  set t : Site l → Site l → Site l → ℝ := fun j a b =>
    2 * ((starRingEnd ℂ) (d.C a b) * d.Nxi j a b).re / d.m +
      ((d.u j a).im + (d.u j b).im) * (‖d.C a b‖ ^ 2 / d.m) with ht
  have hW : ∀ j a b, W j a b = (t j a b : ℂ) / ((Real.sqrt (μ a) * Real.sqrt (μ b) : ℝ) : ℂ) :=
    fun j a b => by
      simp only [W, of_apply]
      rw [(hT0 j a b).1]
  have hDN : ∀ j a b, t j a b =
      (if a = b then d.mass a * (2 * (d.u j a).im) else 0) - stateDN' H0 E γ p j a b :=
    fun j a b => (hT0 j a b).2
  refine ⟨fun f => ?_, ?_⟩
  · set g : Site l → ℂ := fun b => f b / (Real.sqrt (μ b) : ℂ) with hgdef
    have hrow : ∀ j a, (W j *ᵥ f) a = ((d.mass a / Real.sqrt (μ a) : ℝ) : ℂ) *
        (((2 * (d.u j a).im : ℝ) : ℂ) * g a -
          ∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * g b) := fun j a => by
      have hc : (d.mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hmass a).ne'
      have hsum : ∑ b, (t j a b : ℂ) * g b = (d.mass a : ℂ) *
          (((2 * (d.u j a).im : ℝ) : ℂ) * g a -
            ∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * g b) := by
        have e : ∀ b, (t j a b : ℂ) * g b =
            (if a = b then ((d.mass a * (2 * (d.u j a).im) : ℝ) : ℂ) * g b else 0) -
              (d.mass a : ℂ) * (((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * g b) :=
          fun b => by
            rw [hDN, Complex.ofReal_div]
            split_ifs
            · push_cast
              field_simp
            · push_cast
              field_simp
              ring
        rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_univ a), ← Finset.mul_sum]
        push_cast
        ring
      have e : (W j *ᵥ f) a = (Real.sqrt (μ a) : ℂ)⁻¹ * ∑ b, (t j a b : ℂ) * g b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hW, hgdef, Complex.ofReal_mul]
        ring
      rw [e, hsum, Complex.ofReal_div]
      ring
    have ha : ∀ a, ∑ j, ‖(W j *ᵥ f) a‖ ^ 2 ≤ 32 * d.mass a *
        (4 * (J * γ / (1 - q) ^ 2) * ‖g a‖ ^ 2 + K * γ * d.varAt g a) := fun a => by
      have hX : ∑ j, ‖∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * g b‖ ^ 2 ≤
          K * γ * d.varAt g a := (hline g a).trans_eq (by rw [hKdef]; ring)
      have hc := hmass a
      have hcμ : (d.mass a / Real.sqrt (μ a)) ^ 2 ≤ 16 * d.mass a := by
        rw [div_pow, Real.sq_sqrt (hμp a).le, div_le_iff₀ (hμp a)]
        nlinarith [hμ a]
      have hj : ∀ j, ‖(W j *ᵥ f) a‖ ^ 2 ≤ 32 * d.mass a * (4 * (d.u j a).im ^ 2 * ‖g a‖ ^ 2 +
          ‖∑ b, ((stateDN' H0 E γ p j a b / d.mass a : ℝ) : ℂ) * g b‖ ^ 2) := fun j => by
        rw [hrow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        refine (mul_le_mul hcμ (bracket_norm_sub _ _) (sq_nonneg _) (by positivity)).trans_eq ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ hX) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr a) (by norm_num))
        (sq_nonneg _)
    have hdir := bracket_dirichlet d (fun a => (hmass a).le) hDs hD0 hD1 g
    have hg2 : ∑ a, d.mass a * ‖g a‖ ^ 2 ≤ 16 * ∑ a, ‖f a‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have e : ‖g a‖ ^ 2 = ‖f a‖ ^ 2 / μ a := by
        simp only [hgdef, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hμp a).le]
      rw [e, mul_div_assoc', div_le_iff₀ (hμp a)]
      nlinarith [hμ a, sq_nonneg ‖f a‖]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => ha a).trans ?_
    have e : ∑ a, 32 * d.mass a *
        (4 * (J * γ / (1 - q) ^ 2) * ‖g a‖ ^ 2 + K * γ * d.varAt g a) =
        128 * (J * γ / (1 - q) ^ 2) * (∑ a, d.mass a * ‖g a‖ ^ 2) +
          32 * (K * γ) * (∑ a, d.mass a * d.varAt g a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hR : 0 ≤ J * γ / (1 - q) ^ 2 := by positivity
    have hKγ : 0 ≤ K * γ := mul_nonneg hK.le hγ.le
    have hF : 0 ≤ ∑ a, ‖f a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hdir (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hKγ)
    have h2 := mul_le_mul_of_nonneg_left hg2
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hR)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hKγ))
    have h3 : 0 ≤ 2048 * (CN * J + J ^ 2 / (1 - q) ^ 2) * γ * ∑ a, ‖f a‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hγ.le) hF
    have e2 : (2048 * (J / (1 - q) ^ 2 + K) + 2048 * (CN * J + J ^ 2 / (1 - q) ^ 2)) * γ *
        ∑ a, ‖f a‖ ^ 2 =
        (128 * (J * γ / (1 - q) ^ 2) + 128 * (K * γ)) * (16 * ∑ a, ‖f a‖ ^ 2) +
          2048 * (CN * J + J ^ 2 / (1 - q) ^ 2) * γ * ∑ a, ‖f a‖ ^ 2 := by ring
    rw [e, e2]
    linarith
  · have hWt : ∀ j a b, ‖W j a b‖ ^ 2 ≤ 256 * (t j a b ^ 2 / (d.mass a * d.mass b)) :=
      fun j a b => by
      rw [hW, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, div_pow, sq_abs, sq_abs, mul_pow, Real.sq_sqrt (hμp a).le,
        Real.sq_sqrt (hμp b).le, mul_div_assoc',
        div_le_div_iff₀ (mul_pos (hμp a) (hμp b)) (mul_pos (hmass a) (hmass b))]
      have h1 : d.mass a * d.mass b ≤ 256 * (μ a * μ b) := by
        have := mul_le_mul (show d.mass a ≤ 16 * μ a by linarith [hμ a])
          (show d.mass b ≤ 16 * μ b by linarith [hμ b]) (hmass b).le
          (mul_nonneg (by norm_num) (hμp a).le)
        linarith
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by ring)
    have hab : ∀ a b, ∑ j, t j a b ^ 2 / (d.mass a * d.mass b) ≤
        8 * CN * J * d.mass a * (d.mass b * d.D a b) +
          8 * (J * γ / (1 - q) ^ 2) * d.mass a * (d.mass b * d.D a b ^ 2) := fun a b => by
      have hca := hmass a
      have hcb := hmass b
      have hD := hD0 a b
      have h1 : ∀ j, t j a b ^ 2 / (d.mass a * d.mass b) ≤
          8 * d.D a b / d.m * ‖d.Nxi j a b‖ ^ 2 +
            2 * (d.mass a * d.mass b * d.D a b ^ 2) * ((d.u j a).im + (d.u j b).im) ^ 2 :=
        fun j => by
        have hre : (((starRingEnd ℂ) (d.C a b) * d.Nxi j a b).re) ^ 2 ≤
            ‖d.C a b‖ ^ 2 * ‖d.Nxi j a b‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq ?_) 2
          rw [norm_mul, Complex.norm_conj]
        have hsq : t j a b ^ 2 ≤ 8 * (‖d.C a b‖ ^ 2 * ‖d.Nxi j a b‖ ^ 2) / d.m ^ 2 +
            2 * (((d.u j a).im + (d.u j b).im) * (‖d.C a b‖ ^ 2 / d.m)) ^ 2 := by
          have h2 : (2 * ((starRingEnd ℂ) (d.C a b) * d.Nxi j a b).re / d.m) ^ 2 ≤
              4 * (‖d.C a b‖ ^ 2 * ‖d.Nxi j a b‖ ^ 2) / d.m ^ 2 := by
            rw [div_pow, mul_pow]
            exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
          refine (add_sq_le).trans ?_
          have e : 8 * (‖d.C a b‖ ^ 2 * ‖d.Nxi j a b‖ ^ 2) / d.m ^ 2 =
              2 * (4 * (‖d.C a b‖ ^ 2 * ‖d.Nxi j a b‖ ^ 2) / d.m ^ 2) := by ring
          rw [e]
          linarith
        refine (div_le_div_of_nonneg_right hsq (mul_pos hca hcb).le).trans_eq ?_
        have := hca.ne'
        have := hcb.ne'
        have := hm.ne'
        rw [hC2]
        field_simp
      have h2 : ∑ j, ((d.u j a).im + (d.u j b).im) ^ 2 ≤ 4 * (J * γ / (1 - q) ^ 2) := by
        have h3 : ∀ j, ((d.u j a).im + (d.u j b).im) ^ 2 ≤
            2 * (d.u j a).im ^ 2 + 2 * (d.u j b).im ^ 2 := fun j => by
          linarith [add_sq_le (a := (d.u j a).im) (b := (d.u j b).im)]
        refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith [hr a, hr b]
      have h4 : ∑ j, ‖d.Nxi j a b‖ ^ 2 ≤ CN * d.m * d.mass a * d.mass b * J :=
        (hNN a b).trans (mul_le_mul_of_nonneg_left hJ0 (by positivity))
      refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
      have := hm.ne'
      field_simp
      ring
    have ha : ∀ a, ∑ b, ∑ j, t j a b ^ 2 / (d.mass a * d.mass b) ≤
        (8 * CN * J + 8 * (J * γ / (1 - q) ^ 2) * J) * d.mass a := fun a => by
      refine (Finset.sum_le_sum fun b _ => hab a b).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD1, mul_one]
      have hR : 0 ≤ J * γ / (1 - q) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left ((hD2 a).trans hJ0)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hR) (hmass a).le)
      linarith
    have hsum : ∑ j, ∑ a, ∑ b, ‖W j a b‖ ^ 2 ≤
        256 * ∑ a, ∑ b, ∑ j, t j a b ^ 2 / (d.mass a * d.mass b) := by
      refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => hWt j a b).trans_eq ?_
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_comm)
    refine hsum.trans ?_
    have hc : 0 ≤ ∑ a, d.mass a := Finset.sum_nonneg fun a _ => (hmass a).le
    have hR : J * γ / (1 - q) ^ 2 * J ≤ J ^ 2 / (1 - q) ^ 2 := by
      have e : J * γ / (1 - q) ^ 2 * J = J ^ 2 / (1 - q) ^ 2 * γ := by ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) hγ1
    calc 256 * ∑ a, ∑ b, ∑ j, t j a b ^ 2 / (d.mass a * d.mass b)
        ≤ 256 * ((8 * CN * J + 8 * (J * γ / (1 - q) ^ 2) * J) * ∑ a, d.mass a) := by
          rw [Finset.mul_sum (s := Finset.univ) (f := fun a => d.mass a)]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) (by norm_num)
      _ ≤ 2048 * (CN * J + J ^ 2 / (1 - q) ^ 2) * ∑ a, d.mass a := by
          have := mul_le_mul_of_nonneg_right hR hc
          nlinarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hc
          have : 0 ≤ 2048 * (J / (1 - q) ^ 2 + K) := by positivity
          linarith

/-- §15.4 [sub:continuation-4]: the noise of `Q` and of `Q*` has matrix bracket rate at most `C/u`
and trace at most `C∑_ac_a`. -/
theorem bracket_Q (q J A KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ), RealSym H0 → 0 < γ → γ ≤ 1 → p ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ p) q J A KV KI 40 →
      let N : Site l → Matrix (Site l) (Site l) ℂ := fun j => of fun a b =>
        noiseCoef γ (fun p' => analyticQ (stateG' H0 E γ p') (remVar γ p'.2) a b) p j
      (∀ f : Site l → ℂ, ∑ j, ∑ a, ‖(N j *ᵥ f) a‖ ^ 2 ≤ C * γ * ∑ a, ‖f a‖ ^ 2) ∧
        (∀ f : Site l → ℂ, ∑ j, ∑ a, ‖((N j)ᴴ *ᵥ f) a‖ ^ 2 ≤ C * γ * ∑ a, ‖f a‖ ^ 2) ∧
        ∑ j, ∑ a, ∑ b, ‖N j a b‖ ^ 2 ≤ C * ∑ a, (stateData' H0 E γ p).mass a := by
  obtain ⟨CN, hCN, hN⟩ := bracket_N q J hq
  have h1q : 0 < 1 - q := by linarith [hq.2]
  have hJp : 0 < J := by linarith
  have hK : 0 < Real.sqrt J * A ^ 2 :=
    mul_pos (Real.sqrt_pos.2 hJp) (pow_pos (one_pos.trans_le hA) 2)
  refine ⟨4 * (Real.sqrt J * A ^ 2) / (1 - q) ^ 2 + 4 * CN * J, by positivity, ?_⟩
  intro l _ H0 E γ p hH hγ _ hp hg N
  obtain ⟨hβ, hm, H, E', hH', hν, hG⟩ := Anderson2D.Stage.conjActiveDil_rootState hH hγ hp
  have hmγ : (stateData' H0 E γ p).m = γ⁻¹ := one_div γ
  obtain ⟨hmass, hCs, hC2, hDs, hD0, hD1, -⟩ := bracket_rows _ hH' hm hβ hν hG hq hg.1
  have hsm := (resp_smoothing hH'.1 hH'.2 _ hm hβ hν hG hg.2.1 (zero_le_one.trans hA) hg.2.2.1
    _ (Set.mem_insert _ _)).2
  have hwhite := (resp_white hH'.1 hH'.2 _ hm hβ hν hG hq hg.1).1
  have hGs : ∀ a b, ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p := fun a b =>
    (Anderson2D.Probe.stateData_contDiff' hH hγ hp 0 a b).1
  have hGn := fun j a b =>
    (Anderson2D.Stage.conjActiveDil_G_response hH hγ hp hGs a b).1 j
  have hGd : ∀ a b, DifferentiableAt ℝ (fun Z => stateG' H0 E γ (Z, p.2) a b) p.1 :=
    fun a b => DifferentiableAt.comp (g := fun p' => stateG' H0 E γ p' a b) p.1
      ((hGs a b).differentiableAt (by norm_num))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hGp : ∀ a b, stateG' H0 E γ p a b = (stateData' H0 E γ p).G a b := fun _ _ => rfl
  have hβp : remVar γ p.2 = (stateData' H0 E γ p).β := rfl
  have hNN := fun a b => hN l H _ _ hH' hβ hm hν hG hg.1 hg.2.1 a b
  have hQn : ∀ j a b, N j a b =
      (remVar γ p.2 : ℂ) * (2 * stateG' H0 E γ p a b *
        noiseCoef γ (fun p' => stateG' H0 E γ p' a b) p j) := fun j a b => by
    simp only [N, of_apply, analyticQ]
    exact bracket_noise_pow γ (fun p' => stateG' H0 E γ p' a b) p j (hGd a b)
  simp only [hGn, hGp, hβp] at hQn
  set d := stateData' H0 E γ p with hd
  have hJ0 : d.J 0 ≤ J := hg.2.1
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hsc : ∀ a, 0 < Real.sqrt (d.mass a) := fun a => Real.sqrt_pos.2 (hmass a)
  -- `N_j(a, b) = 2C_abN_ab/(u√(c_ac_b))`
  have hform : ∀ j a b, N j a b = 2 * d.C a b * d.Nxi j a b /
      ((d.m * (Real.sqrt (d.mass a) * Real.sqrt (d.mass b)) : ℝ) : ℂ) := fun j a b => by
    have hh : 0 < d.h := div_pos hβ hm
    have hsm' : ∀ x, Real.sqrt (d.mass x) = Real.sqrt d.h * d.y x := fun x => by
      unfold RespData.mass
      rw [Real.sqrt_mul hh.le, Real.sqrt_sq (hy x).le]
    have eden : d.m * (Real.sqrt (d.mass a) * Real.sqrt (d.mass b)) =
        Real.sqrt d.β ^ 2 * Real.sqrt (d.y a) ^ 2 * Real.sqrt (d.y b) ^ 2 := by
      have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
      rw [hsm', hsm', Real.sq_sqrt hβ.le, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
      calc d.m * (Real.sqrt d.h * d.y a * (Real.sqrt d.h * d.y b))
          = d.m * Real.sqrt d.h ^ 2 * d.y a * d.y b := by ring
        _ = _ := by rw [Real.sq_sqrt hh.le, hmh]
    have eC : d.C a b = (Real.sqrt d.β : ℂ) ^ 2 * (Real.sqrt (d.y a) : ℂ) * d.G a b *
        (Real.sqrt (d.y b) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hβ.le]
      simp only [RespData.C, of_apply]
    have eβ : (d.β : ℂ) = (Real.sqrt d.β : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hβ.le]
    have hs : (Real.sqrt d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hβ).ne'
    have hsa : (Real.sqrt (d.y a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy a)).ne'
    have hsb : (Real.sqrt (d.y b) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy b)).ne'
    rw [hQn, eden, eC, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le, eβ]
    push_cast
    field_simp
  have hNs : ∀ j a b, d.Nxi j b a = d.Nxi j a b := fun j a b => by
    rw [bracket_entry, bracket_entry]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hCs z b, hCs a z]
    ring
  have hsym : ∀ j a b, N j b a = N j a b := fun j a b => by
    rw [hform, hform, hCs a b, hNs j a b, mul_comm (Real.sqrt (d.mass b))]
  set C₁ := 4 * (Real.sqrt J * A ^ 2) / (1 - q) ^ 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hrow : ∀ f : Site l → ℂ, ∑ j, ∑ a, ‖(N j *ᵥ f) a‖ ^ 2 ≤ C₁ * γ * ∑ a, ‖f a‖ ^ 2 := by
    intro f
    have ha : ∀ a, ∑ j, ‖(N j *ᵥ f) a‖ ^ 2 ≤
        C₁ * γ * (d.mass a * ∑ b, d.D a b * ‖f b‖ ^ 2) := fun a => by
      set h : Site l → ℂ := fun b => d.C a b * f b / (Real.sqrt (d.mass b) : ℂ) with hh
      set F : Site l → ℂ := fun z => d.C a z * (d.C *ᵥ h) z / (d.mass z : ℂ) with hF
      have hsa : (Real.sqrt (d.mass a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hsc a).ne'
      have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
      have e : ∀ j, (N j *ᵥ f) a = -((2 / (d.m * Real.sqrt (d.mass a)) : ℝ) : ℂ) *
          ∑ z, (d.mass z : ℂ) * F z * d.ξ j z := fun j => by
        have e1 : (N j *ᵥ f) a = ((2 / (d.m * Real.sqrt (d.mass a)) : ℝ) : ℂ) *
            ∑ b, d.Nxi j a b * h b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hsb : (Real.sqrt (d.mass b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hsc b).ne'
          beta_reduce
          rw [hform, hh]
          push_cast
          field_simp
        have e2 : ∑ b, d.Nxi j a b * h b = -∑ z, (d.mass z : ℂ) * F z * d.ξ j z := by
          simp only [bracket_entry, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          have hz : (d.mass z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hmass z).ne'
          have e3 : (d.mass z : ℂ) * F z * d.ξ j z = d.C a z * d.ξ j z * (d.C *ᵥ h) z := by
            simp only [hF]
            field_simp
          rw [e3]
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [e1, e2]
        ring
      have hFw : ∑ z, d.mass z * ‖F z‖ ^ 2 =
          d.m * d.mass a * ∑ z, d.D a z * ‖(d.C *ᵥ h) z‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hz := (hmass z).ne'
        simp only [hF]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hmass z).le, div_pow,
          mul_pow, hC2]
        field_simp
      have hh2 : ∑ b, ‖h b‖ ^ 2 = d.m * d.mass a * ∑ b, d.D a b * ‖f b‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb := (hmass b).ne'
        simp only [hh]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsc b).le, div_pow,
          mul_pow, Real.sq_sqrt (hmass b).le, hC2]
        field_simp
      have hsum : ∑ j, ‖(N j *ᵥ f) a‖ ^ 2 = 4 / (d.m ^ 2 * d.mass a) *
          ∑ j, ‖∑ z, (d.mass z : ℂ) * F z * d.ξ j z‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          div_pow, mul_pow d.m, Real.sq_sqrt (hmass a).le]
        ring
      have hca := hmass a
      have hb : ∑ z, d.mass z * ‖F z‖ ^ 2 ≤ d.m * d.mass a *
          (Real.sqrt J * A ^ 2 * (d.m * d.mass a * ∑ b, d.D a b * ‖f b‖ ^ 2)) := by
        rw [hFw, ← hh2]
        exact mul_le_mul_of_nonneg_left (hsm a h) (mul_nonneg hm.le hca.le)
      rw [hsum]
      refine (mul_le_mul_of_nonneg_left ((hwhite F).trans
        (div_le_div_of_nonneg_right hb (by positivity))) (by positivity)).trans_eq ?_
      have := hm.ne'
      have := hca.ne'
      have := h1q.ne'
      have := hγ.ne'
      rw [hC₁, hmγ]
      field_simp
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => ha a).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ∀ a, d.mass a * (d.D a b * ‖f b‖ ^ 2) = d.mass a * d.D b a * ‖f b‖ ^ 2 :=
      fun a => by rw [hDs a b, mul_assoc]
    rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_mul, hD1, one_mul]
  have hc : 0 ≤ ∑ a, d.mass a := Finset.sum_nonneg fun a _ => (hmass a).le
  have hC₂0 : 0 ≤ 4 * CN * J := by positivity
  have hrow' : ∀ f : Site l → ℂ, ∑ j, ∑ a, ‖(N j *ᵥ f) a‖ ^ 2 ≤
      (C₁ + 4 * CN * J) * γ * ∑ a, ‖f a‖ ^ 2 := fun f =>
    (hrow f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂0) hγ.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨hrow', fun f => ?_, ?_⟩
  · have e : ∀ j a, ‖((N j)ᴴ *ᵥ f) a‖ = ‖(N j *ᵥ fun b => (starRingEnd ℂ) (f b)) a‖ :=
      fun j a => by
      have h1 : ((N j)ᴴ *ᵥ f) a =
          (starRingEnd ℂ) ((N j *ᵥ fun b => (starRingEnd ℂ) (f b)) a) := by
        simp only [mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul, Complex.conj_conj]
        exact Finset.sum_congr rfl fun b _ => by rw [hsym j a b, ← Complex.star_def]
      rw [h1, Complex.norm_conj]
    simp only [e]
    refine (hrow' _).trans_eq ?_
    simp only [Complex.norm_conj]
  · have hab : ∀ a b, ∑ j, ‖N j a b‖ ^ 2 ≤
        4 * CN * J * d.mass a * (d.mass b * d.D a b) := fun a b => by
      have hca := hmass a
      have hcb := hmass b
      have hD := hD0 a b
      have e : ∀ j, ‖N j a b‖ ^ 2 = 4 * d.D a b / d.m * ‖d.Nxi j a b‖ ^ 2 := fun j => by
        have := hca.ne'
        have := hcb.ne'
        have := hm.ne'
        rw [hform, norm_div, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hm.le (mul_nonneg (hsc a).le (hsc b).le)), div_pow,
          mul_pow, mul_pow, mul_pow d.m, mul_pow (Real.sqrt (d.mass a)),
          Real.sq_sqrt hca.le, Real.sq_sqrt hcb.le, Complex.norm_two, hC2]
        field_simp
        ring
      have h4 : ∑ j, ‖d.Nxi j a b‖ ^ 2 ≤ CN * d.m * d.mass a * d.mass b * J :=
        (hNN a b).trans (mul_le_mul_of_nonneg_left hJ0 (by positivity))
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
      have := hm.ne'
      field_simp
    have ha : ∀ a, ∑ b, ∑ j, ‖N j a b‖ ^ 2 ≤ 4 * CN * J * d.mass a := fun a => by
      refine (Finset.sum_le_sum fun b _ => hab a b).trans_eq ?_
      rw [← Finset.mul_sum, hD1, mul_one]
    have hsum : ∑ j, ∑ a, ∑ b, ‖N j a b‖ ^ 2 = ∑ a, ∑ b, ∑ j, ‖N j a b‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hsum]
    refine (Finset.sum_le_sum fun a _ => ha a).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁0) hc

end AndersonEdge
