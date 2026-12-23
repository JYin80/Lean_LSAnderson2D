module

public import Anderson2D.Evol.LowBarrierGrid

/-!
# The two scalar column processes, §13.8

The scalar processes `‖w_x‖⁴_{4,μ}` and `‖p_ow_x‖²_{2,μ}` of the tests of (13.18) as functions of
`G̃`, their drifts and injections, their values, their derivative caps, and their noise and
generator at a node through the exact noise of `G̃`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]


/-- `Φ_L(M) = η∑_j|M_jx − F_jx|⁴`, so that `Φ_L(G̃) = ‖w_x‖⁴_{4,μ}` for the test `L'` of
(13.18), `η = Im z`, `F = (H₀ − z)⁻¹`. -/
def lowBarrierProc_L (z : ℂ) (x : Site l) (M : Site l → Site l → ℂ) : ℂ :=
  ((z.im * ∑ j, ‖M j x - freeKernel l z j x‖ ^ 4 : ℝ) : ℂ)

/-- `Φ_H(M) = η∑_j p_o(j)²|M_jx − F_jx|²`, so that `Φ_H(G̃) = ‖p_ow_x‖²_{2,μ}` for the test
`H'` of (13.18). -/
def lowBarrierProc_H (z : ℂ) (o x : Site l) (M : Site l → Site l → ℂ) : ℂ :=
  ((z.im * ∑ j, colProfile l z o j ^ 2 * ‖M j x - freeKernel l z j x‖ ^ 2 : ℝ) : ℂ)

/-- The drift of `‖w_x‖⁴_{4,μ}` for a drift `D` of the entries:
`4η∑_j|w_j|²Re(w̄_jD_jx)`, `w = Ge_x − Fe_x`. -/
def lowBarrierProc_driftL (z : ℂ) (x : Site l) (G D : Matrix (Site l) (Site l) ℂ) : ℝ :=
  4 * z.im * ∑ j, ‖G j x - freeKernel l z j x‖ ^ 2 *
    (starRingEnd ℂ (G j x - freeKernel l z j x) * D j x).re

/-- The drift of `‖p_ow_x‖²_{2,μ}` for a drift `D` of the entries:
`2η∑_j p_o(j)²Re(w̄_jD_jx)`. -/
def lowBarrierProc_driftH (z : ℂ) (o x : Site l) (G D : Matrix (Site l) (Site l) ℂ) : ℝ :=
  2 * z.im * ∑ j, colProfile l z o j ^ 2 *
    (starRingEnd ℂ (G j x - freeKernel l z j x) * D j x).re

/-- The bound `6η∑_j|w_j|²∑_y|N_y(j, x)|²` of the injection of `‖w_x‖⁴_{4,μ}` for noise
coefficients `N_y` of the entries. -/
def lowBarrierProc_injL (z : ℂ) (x : Site l) (G : Matrix (Site l) (Site l) ℂ)
    (N : Site l → Matrix (Site l) (Site l) ℂ) : ℝ :=
  6 * z.im * ∑ j, ‖G j x - freeKernel l z j x‖ ^ 2 * ∑ y, ‖N y j x‖ ^ 2

/-- The bound `η∑_j p_o(j)²∑_y|N_y(j, x)|²` of the injection of `‖p_ow_x‖²_{2,μ}`. -/
def lowBarrierProc_injH (z : ℂ) (o x : Site l) (N : Site l → Matrix (Site l) (Site l) ℂ) : ℝ :=
  z.im * ∑ j, colProfile l z o j ^ 2 * ∑ y, ‖N y j x‖ ^ 2

/-- `‖f‖_{n,μ}^n = η∑_j|f_j|^n` for `η ≥ 0` and a natural exponent `n ≠ 0`. -/
private theorem lbp_muNorm_pow {η : ℝ} (hη : 0 ≤ η) {p : ℝ} {n : ℕ} (hn : n ≠ 0)
    (hp : p = n) (f : Site l → ℂ) : muNorm l η p f ^ n = η * ∑ j, ‖f j‖ ^ n := by
  subst hp
  unfold muNorm
  have h0 : 0 ≤ η * ∑ j, ‖f j‖ ^ (n : ℝ) :=
    mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [one_div, Real.rpow_inv_natCast_pow h0 hn]
  simp only [Real.rpow_natCast]

/-- For `η ≥ 0`, `Φ_L(G) = ‖w_x‖⁴_{4,μ}` and `Φ_H(G) = ‖p_ow_x‖²_{2,μ}`, the quantities of the
tests `L'` and `H'` of (13.18). -/
theorem lowBarrierProc_value (z : ℂ) (hz : 0 ≤ z.im) (G : Matrix (Site l) (Site l) ℂ)
    (o x : Site l) :
    lowBarrierProc_L z x G = ((muNorm l z.im 4 (wCol l z G x) ^ 4 : ℝ) : ℂ) ∧
      lowBarrierProc_H z o x G = ((muNorm l z.im 2
        (fun j => (colProfile l z o j : ℂ) * wCol l z G x j) ^ 2 : ℝ) : ℂ) :=
  by
  constructor
  · unfold lowBarrierProc_L
    rw [lbp_muNorm_pow hz (by norm_num : (4 : ℕ) ≠ 0) (by norm_num)]
    rfl
  · unfold lowBarrierProc_H
    rw [lbp_muNorm_pow hz (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)]
    have e : ∀ j, ‖((colProfile l z o j : ℝ) : ℂ) * wCol l z G x j‖ ^ 2 =
        colProfile l z o j ^ 2 * ‖G j x - freeKernel l z j x‖ ^ 2 := fun j => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl
    simp only [e]

/-! ### Derivative caps -/

/-- A continuous linear form on `ℂ` has iterated derivatives of norm `|L x|`, `≤ ‖L‖`, `0`. -/
private theorem lbp_clm_iter (L : ℂ →L[ℝ] ℝ) (x : ℂ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ if i = 0 then |L x| else if i = 1 then ‖L‖ else 0 := by
  rcases i with _ | _ | k
  · simp [norm_iteratedFDeriv_zero]
  · simp [norm_iteratedFDeriv_one, L.fderiv]
  · have h : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    have h2 : ‖iteratedFDeriv ℝ (k + 1 + 1) L x‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv, h, iteratedFDeriv_succ_const]
      simp
    rw [h2]
    simp

private theorem lbp_reCLM_norm : ‖Complex.reCLM‖ ≤ 1 :=
  Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
    simpa using Complex.abs_re_le_norm z

private theorem lbp_imCLM_norm : ‖Complex.imCLM‖ ≤ 1 :=
  Complex.imCLM.opNorm_le_bound zero_le_one fun z => by
    simpa using Complex.abs_im_le_norm z

/-- Derivatives of `(L v)²` for a continuous linear form `L` of norm at most `1`. -/
private theorem lbp_sq_clm (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (x : ℂ) :
    ‖iteratedFDeriv ℝ 0 (fun v => L v * L v) x‖ = |L x| ^ 2 ∧
    ‖iteratedFDeriv ℝ 1 (fun v => L v * L v) x‖ ≤ 2 * |L x| ∧
    ‖iteratedFDeriv ℝ 2 (fun v => L v * L v) x‖ ≤ 2 ∧
    ‖iteratedFDeriv ℝ 3 (fun v => L v * L v) x‖ ≤ 0 := by
  have h0 := lbp_clm_iter L x 0
  have h1 := lbp_clm_iter L x 1
  have h2 := lbp_clm_iter L x 2
  have h3 := lbp_clm_iter L x 3
  have hm : ∀ n : ℕ, n ≤ 3 → ‖iteratedFDeriv ℝ n (fun v => L v * L v) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (⇑L) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (⇑L) x‖ := fun n hn =>
    norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := (L : ℂ → ℝ)) (g := (L : ℂ → ℝ)) (N := 3)
      L.contDiff L.contDiff x (by exact_mod_cast hn)
  simp only [ite_true, ite_false, one_ne_zero, OfNat.ofNat_ne_zero] at h0 h1 h2 h3
  have n0 : 0 ≤ ‖iteratedFDeriv ℝ 0 (⇑L) x‖ := norm_nonneg _
  have n1 : 0 ≤ ‖iteratedFDeriv ℝ 1 (⇑L) x‖ := norm_nonneg _
  have n2 : 0 ≤ ‖iteratedFDeriv ℝ 2 (⇑L) x‖ := norm_nonneg _
  have n3 : 0 ≤ ‖iteratedFDeriv ℝ 3 (⇑L) x‖ := norm_nonneg _
  have e2 : ‖iteratedFDeriv ℝ 2 (⇑L) x‖ = 0 := le_antisymm h2 n2
  have e3 : ‖iteratedFDeriv ℝ 3 (⇑L) x‖ = 0 := le_antisymm h3 n3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, ← sq]
  · have := hm 1 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero] at this
    nlinarith
  · have := hm 2 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self] at this
    norm_num [Nat.choose] at this
    rw [e2] at this
    nlinarith
  · have := hm 3 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at this
    norm_num [Nat.choose] at this
    rw [e2, e3] at this
    nlinarith

/-- The derivatives of `‖v‖²` on `ℂ` at `x`: `‖x‖²`, at most `4‖x‖`, at most `4`, and `0`. -/
private theorem lbp_normSq_iter (x : ℂ) :
    ‖iteratedFDeriv ℝ 0 (fun v : ℂ => ‖v‖ ^ 2) x‖ = ‖x‖ ^ 2 ∧
    ‖iteratedFDeriv ℝ 1 (fun v : ℂ => ‖v‖ ^ 2) x‖ ≤ 4 * ‖x‖ ∧
    ‖iteratedFDeriv ℝ 2 (fun v : ℂ => ‖v‖ ^ 2) x‖ ≤ 4 ∧
    ‖iteratedFDeriv ℝ 3 (fun v : ℂ => ‖v‖ ^ 2) x‖ ≤ 0 := by
  have e : (fun v : ℂ => ‖v‖ ^ 2) = (fun v => Complex.reCLM v * Complex.reCLM v) +
      fun v => Complex.imCLM v * Complex.imCLM v := funext fun v => by
    simp only [Pi.add_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre := lbp_sq_clm Complex.reCLM lbp_reCLM_norm x
  have him := lbp_sq_clm Complex.imCLM lbp_imCLM_norm x
  have hA : ∀ n : ℕ, ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun v : ℂ => Complex.reCLM v * Complex.reCLM v) x :=
    fun n => (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).contDiffAt
  have hB : ∀ n : ℕ, ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun v : ℂ => Complex.imCLM v * Complex.imCLM v) x :=
    fun n => (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff).contDiffAt
  have hs : ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun v : ℂ => ‖v‖ ^ 2) x‖ ≤
      ‖iteratedFDeriv ℝ n (fun v => Complex.reCLM v * Complex.reCLM v) x‖ +
        ‖iteratedFDeriv ℝ n (fun v => Complex.imCLM v * Complex.imCLM v) x‖ := fun n => by
    rw [e, iteratedFDeriv_add_apply (hA n) (hB n)]
    exact norm_add_le _ _
  have hre0 : |Complex.reCLM x| ≤ ‖x‖ := by simpa using Complex.abs_re_le_norm x
  have him0 : |Complex.imCLM x| ≤ ‖x‖ := by simpa using Complex.abs_im_le_norm x
  have hn : ‖x‖ ^ 2 = |Complex.reCLM x| ^ 2 + |Complex.imCLM x| ^ 2 := by
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, sq_abs]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · have := hs 1
    nlinarith [hre.2.1, him.2.1]
  · have := hs 2
    nlinarith [hre.2.2.1, him.2.2.1]
  · have := hs 3
    nlinarith [hre.2.2.2, him.2.2.2, norm_nonneg (iteratedFDeriv ℝ 3 (fun v : ℂ => ‖v‖ ^ 2) x)]

/-- The derivatives of `‖v‖⁴` on `ℂ` at `x`, `‖x‖ ≤ 2R`, `R ≥ 1`, are at most `192R⁴`. -/
private theorem lbp_pow4_iter {x : ℂ} {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ 2 * R) {i : ℕ}
    (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i (fun v : ℂ => ‖v‖ ^ 4) x‖ ≤ 192 * R ^ 4 := by
  have hf : ContDiff ℝ 3 (fun v : ℂ => ‖v‖ ^ 2) := contDiff_norm_sq ℝ
  have e : (fun v : ℂ => ‖v‖ ^ 4) = fun v => ‖v‖ ^ 2 * ‖v‖ ^ 2 := funext fun v => by ring
  have hm := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := fun v : ℂ => ‖v‖ ^ 2)
    (g := fun v : ℂ => ‖v‖ ^ 2) (N := 3) hf hf x (n := i) (by exact_mod_cast hi)
  rw [← e] at hm
  obtain ⟨s0, s1, s2, s3⟩ := lbp_normSq_iter x
  have n0 : 0 ≤ ‖iteratedFDeriv ℝ 0 (fun v : ℂ => ‖v‖ ^ 2) x‖ := norm_nonneg _
  have n1 : 0 ≤ ‖iteratedFDeriv ℝ 1 (fun v : ℂ => ‖v‖ ^ 2) x‖ := norm_nonneg _
  have n2 : 0 ≤ ‖iteratedFDeriv ℝ 2 (fun v : ℂ => ‖v‖ ^ 2) x‖ := norm_nonneg _
  have n3 : 0 ≤ ‖iteratedFDeriv ℝ 3 (fun v : ℂ => ‖v‖ ^ 2) x‖ := norm_nonneg _
  have e3 : ‖iteratedFDeriv ℝ 3 (fun v : ℂ => ‖v‖ ^ 2) x‖ = 0 := le_antisymm s3 n3
  have hr0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hR0 : 0 ≤ R := by linarith
  have h1R : R ≤ R ^ 2 := by nlinarith
  have h2R : R ^ 2 ≤ R ^ 3 := by nlinarith
  have h3R : R ^ 3 ≤ R ^ 4 := by nlinarith
  have c : (Nat.choose 1 1 : ℝ) = 1 ∧ (Nat.choose 2 1 : ℝ) = 2 ∧ (Nat.choose 3 1 : ℝ) = 3 ∧
      (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose]
  obtain ⟨c11, c21, c31, c32⟩ := c
  interval_cases i
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul] at hm
    rw [s0] at hm
    have : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ 16 * R ^ 4 := by
      have : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hr0 hx 2
      nlinarith [sq_nonneg ‖x‖]
    nlinarith
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.reduceSub,
      Nat.sub_zero] at hm
    rw [s0] at hm
    have : ‖x‖ ^ 2 * (4 * ‖x‖) ≤ 64 * R ^ 4 := by
      have : ‖x‖ ^ 3 ≤ (2 * R) ^ 3 := pow_le_pow_left₀ hr0 hx 3
      nlinarith [sq_nonneg ‖x‖]
    nlinarith [mul_le_mul_of_nonneg_left s1 (sq_nonneg ‖x‖)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.reduceSub,
      Nat.sub_zero, c21] at hm
    rw [s0] at hm
    have h2 : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hr0 hx 2
    have h4 : 2 * (4 * ‖x‖) * (4 * ‖x‖) ≤ 32 * (2 * R) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left s2 (sq_nonneg ‖x‖),
      mul_le_mul s1 s1 n1 (by positivity), mul_le_mul_of_nonneg_right s2 (sq_nonneg ‖x‖)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.reduceSub,
      Nat.sub_zero, c31, c32] at hm
    rw [s0, e3] at hm
    have := mul_le_mul s1 s2 n2 (by positivity)
    nlinarith [mul_le_mul s2 s1 n1 (by norm_num)]

/-- The derivatives of `q²‖v‖²` on `ℂ` at `x`, `‖x‖ ≤ 2R`, `|q| ≤ R`, `R ≥ 1`, are at most
`16R⁴`. -/
private theorem lbp_sq_iter {x : ℂ} {R q : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ 2 * R) (hq : |q| ≤ R)
    {i : ℕ} (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i (fun v : ℂ => q ^ 2 * ‖v‖ ^ 2) x‖ ≤ 16 * R ^ 4 := by
  have hf : ContDiffAt ℝ (i : WithTop ℕ∞) (fun v : ℂ => ‖v‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have e : (fun v : ℂ => q ^ 2 * ‖v‖ ^ 2) = (q ^ 2) • fun v : ℂ => ‖v‖ ^ 2 :=
    funext fun v => rfl
  rw [e, iteratedFDeriv_const_smul_apply hf, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg q)]
  obtain ⟨s0, s1, s2, s3⟩ := lbp_normSq_iter x
  have hq2 : q ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hr0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hR0 : 0 ≤ R := by linarith
  have h1R : R ≤ R ^ 2 := by nlinarith
  have h2R : R ^ 2 ≤ R ^ 3 := by nlinarith
  have h3R : R ^ 3 ≤ R ^ 4 := by nlinarith
  have n3 : 0 ≤ ‖iteratedFDeriv ℝ 3 (fun v : ℂ => ‖v‖ ^ 2) x‖ := norm_nonneg _
  have hq0 : 0 ≤ q ^ 2 := sq_nonneg q
  interval_cases i
  · rw [s0]
    have : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ hr0 hx 2
    nlinarith [mul_le_mul hq2 this (sq_nonneg _) (sq_nonneg R)]
  · have := mul_le_mul hq2 (s1.trans (by linarith : 4 * ‖x‖ ≤ 8 * R)) (norm_nonneg _) (sq_nonneg R)
    nlinarith
  · have := mul_le_mul hq2 s2 (norm_nonneg _) (sq_nonneg R)
    nlinarith
  · have : ‖iteratedFDeriv ℝ 3 (fun v : ℂ => ‖v‖ ^ 2) x‖ = 0 := le_antisymm s3 n3
    rw [this, mul_zero]
    positivity

/-- The derivatives of a function of one entry `M ↦ φ(M_jx)` are bounded by those of `φ`. -/
private theorem lbp_term_iter {φ : ℂ → ℝ} (hφ : ContDiff ℝ 3 φ) (j x : Site l)
    (M : Site l → Site l → ℂ) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun M : Site l → Site l → ℂ => φ (M j x)) M‖ ≤
      ‖iteratedFDeriv ℝ i φ (M j x)‖ := by
  set ev : (Site l → Site l → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℂ) x).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => Site l → ℂ) j) with hev
  have h1 : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun N => by
    simp only [hev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
    exact (norm_le_pi_norm (N j) x).trans (norm_le_pi_norm N j)
  have := ev.iteratedFDeriv_comp_right hφ M (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 3)
  change ‖iteratedFDeriv ℝ i (φ ∘ ev) M‖ ≤ _
  rw [this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _i : Fin i, ‖ev‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => h1)
  calc _ ≤ ‖iteratedFDeriv ℝ i φ (ev M)‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := mul_one _

/-- `‖ofRealCLM‖ ≤ 1`. -/
private theorem lbp_ofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
  Complex.ofRealCLM.opNorm_le_bound zero_le_one fun r => by
    simp [Complex.norm_real]

/-- The derivatives of `M ↦ η∑_jφ_j(M_jx)`, cast to `ℂ`. -/
private theorem lbp_sum_iter {φ : Site l → ℂ → ℝ} (hφ : ∀ j, ContDiff ℝ 3 (φ j)) {η : ℝ}
    (hη : 0 ≤ η) (x : Site l) (M : Site l → Site l → ℂ) {i : ℕ} (hi : i ≤ 3) {K : ℝ}
    (hK : ∀ j, ‖iteratedFDeriv ℝ i (φ j) (M j x)‖ ≤ K) :
    ‖iteratedFDeriv ℝ i (fun M : Site l → Site l → ℂ => ((η * ∑ j, φ j (M j x) : ℝ) : ℂ)) M‖ ≤
      η * (l : ℝ) ^ 2 * K := by
  have hc : ∀ j, ContDiff ℝ 3 (fun M : Site l → Site l → ℂ => φ j (M j x)) := fun j =>
    (hφ j).comp ((contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) j x))
  have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  have hS : ContDiff ℝ 3 (fun M : Site l → Site l → ℂ => ∑ j, φ j (M j x)) :=
    ContDiff.sum fun j _ => hc j
  have e1 : (fun M : Site l → Site l → ℂ => ((η * ∑ j, φ j (M j x) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (η • fun M : Site l → Site l → ℂ => ∑ j, φ j (M j x)) :=
    funext fun M => by simp
  have hf : ContDiffAt ℝ 3 (η • fun M : Site l → Site l → ℂ => ∑ j, φ j (M j x)) M :=
    (hS.const_smul η).contDiffAt
  rw [e1]
  refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hf hi').trans ?_
  rw [iteratedFDeriv_const_smul_apply (hS.contDiffAt.of_le hi'), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hη]
  have h3 : iteratedFDeriv ℝ i (fun M : Site l → Site l → ℂ => ∑ j, φ j (M j x)) M =
      ∑ j, iteratedFDeriv ℝ i (fun M : Site l → Site l → ℂ => φ j (M j x)) M := by
    rw [iteratedFDeriv_sum fun j _ => (hc j).of_le hi', Finset.sum_apply]
  rw [h3]
  have h4 : ‖∑ j, iteratedFDeriv ℝ i (fun M : Site l → Site l → ℂ => φ j (M j x)) M‖ ≤
      ∑ j, K :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (lbp_term_iter (hφ j) j x M hi).trans (hK j))
  calc _ ≤ 1 * (η * ∑ j, K) :=
        mul_le_mul lbp_ofReal_norm (mul_le_mul_of_nonneg_left h4 hη) (by positivity) zero_le_one
    _ = η * (l : ℝ) ^ 2 * K := by
        rw [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp [Fintype.card_prod, ZMod.card, sq]
        ring

/-- `Φ_L` and `Φ_H` are of class `C³`, and on the ball `‖M‖ ≤ R` with `R ≥ 1` bounding the
entries of `F` and the profile `p_o`, their derivatives of order `≤ 3` are at most
`C_Φ η l²R⁴`. -/
theorem lowBarrierProc_caps : ∃ CΦ : ℝ, 0 < CΦ ∧ ∀ (l : ℕ) [NeZero l] (z : ℂ) (o x : Site l),
    ContDiff ℝ 3 (lowBarrierProc_L z x) ∧ ContDiff ℝ 3 (lowBarrierProc_H z o x) ∧
    ∀ R : ℝ, 0 ≤ z.im → 1 ≤ R → (∀ a b, ‖freeKernel l z a b‖ ≤ R) →
      (∀ j, |colProfile l z o j| ≤ R) → ∀ M : Site l → Site l → ℂ, ‖M‖ ≤ R → ∀ i ≤ (3 : ℕ),
      ‖iteratedFDeriv ℝ i (lowBarrierProc_L z x) M‖ ≤ CΦ * z.im * (l : ℝ) ^ 2 * R ^ 4 ∧
        ‖iteratedFDeriv ℝ i (lowBarrierProc_H z o x) M‖ ≤ CΦ * z.im * (l : ℝ) ^ 2 * R ^ 4 :=
  by
  refine ⟨192, by norm_num, fun l _ z o x => ?_⟩
  have hL : ∀ j, ContDiff ℝ 3 (fun v : ℂ => ‖v - freeKernel l z j x‖ ^ 4) := fun j => by
    have e : (fun v : ℂ => ‖v - freeKernel l z j x‖ ^ 4) =
        fun v => (‖v - freeKernel l z j x‖ ^ 2) ^ 2 := funext fun v => by ring
    rw [e]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).pow 2
  have hH : ∀ j, ContDiff ℝ 3
      (fun v : ℂ => colProfile l z o j ^ 2 * ‖v - freeKernel l z j x‖ ^ 2) :=
    fun j => contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  refine ⟨?_, ?_, fun R hη hR hF hp M hM i hi => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (ContDiff.sum fun j _ =>
      (hL j).comp (contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) j x)))
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (ContDiff.sum fun j _ =>
      (hH j).comp (contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) j x)))
  have hMj : ∀ j, ‖M j x - freeKernel l z j x‖ ≤ 2 * R := fun j =>
    (norm_sub_le _ _).trans (by
      have := (norm_le_pi_norm (M j) x).trans (norm_le_pi_norm M j)
      linarith [hF j x, hM])
  have hR4 : 0 < R ^ 4 := pow_pos (by linarith) 4
  refine ⟨?_, ?_⟩
  · have h := lbp_sum_iter (φ := fun j v => ‖v - freeKernel l z j x‖ ^ 4) hL hη x M hi
      (K := 192 * R ^ 4) fun j => by
        have e := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun v : ℂ => ‖v‖ ^ 4) i
          (freeKernel l z j x) (M j x)
        rw [show (fun v : ℂ => ‖v - freeKernel l z j x‖ ^ 4) =
          fun v => (fun w : ℂ => ‖w‖ ^ 4) (v - freeKernel l z j x) from rfl, e]
        exact lbp_pow4_iter hR (hMj j) hi
    calc _ ≤ _ := h
      _ = _ := by ring
  · have h := lbp_sum_iter
      (φ := fun j v => colProfile l z o j ^ 2 * ‖v - freeKernel l z j x‖ ^ 2) hH hη x M hi
      (K := 16 * R ^ 4) fun j => by
        have e := iteratedFDeriv_comp_sub (𝕜 := ℝ)
          (f := fun v : ℂ => colProfile l z o j ^ 2 * ‖v‖ ^ 2) i (freeKernel l z j x) (M j x)
        rw [show (fun v : ℂ => colProfile l z o j ^ 2 * ‖v - freeKernel l z j x‖ ^ 2) =
          fun v => (fun w : ℂ => colProfile l z o j ^ 2 * ‖w‖ ^ 2) (v - freeKernel l z j x)
            from rfl, e]
        exact (lbp_sq_iter hR (hMj j) (hp j) hi).trans (by nlinarith)
    calc _ ≤ _ := h
      _ ≤ _ := by
        have hη' : 0 ≤ z.im * (l : ℝ) ^ 2 * R ^ 4 := by positivity
        nlinarith

/-! ### Noise and generator along the continuation step -/

open Filter Topology

/-- `g` has derivative `d₁` at `0`, and its derivative near `0` has derivative `d₂` at `0`. -/
local macro "Jet2 " g:term:max ppSpace d₁:term:max ppSpace d₂:term:max : term =>
  `(∃ g' : ℝ → _, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt $g (g' t) t) ∧ g' 0 = $d₁ ∧
    HasDerivAt g' $d₂ 0)

section Jet

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- The two derivatives of a jet are the first and second derivatives at `0`. -/
private theorem lbp_jet_deriv {g : ℝ → 𝕂} {d₁ d₂ : 𝕂} (h : Jet2 g d₁ d₂) :
    deriv g 0 = d₁ ∧ deriv (deriv g) 0 = d₂ := by
  obtain ⟨g', hev, h0, h2⟩ := h
  have he : deriv g =ᶠ[𝓝 0] g' := hev.mono fun t ht => ht.deriv
  refine ⟨by rw [he.eq_of_nhds, h0], ?_⟩
  rw [he.deriv_eq]
  exact h2.deriv

/-- A jet determines its two derivatives. -/
private theorem lbp_jet_unique {g : ℝ → 𝕂} {d₁ d₂ e₁ e₂ : 𝕂} (h : Jet2 g d₁ d₂)
    (h' : Jet2 g e₁ e₂) : d₁ = e₁ ∧ d₂ = e₂ := by
  obtain ⟨a1, a2⟩ := lbp_jet_deriv h
  obtain ⟨b1, b2⟩ := lbp_jet_deriv h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- The jet of a constant. -/
private theorem lbp_jet_const (c : 𝕂) : Jet2 (fun _ : ℝ => c) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, rfl, hasDerivAt_const _ _⟩

/-- The jet of a sum. -/
private theorem lbp_jet_add {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) : Jet2 (fun t => f t + g t) (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  refine ⟨fun t => f' t + g' t, ?_, by beta_reduce; rw [hf0, hg0], hf2.add hg2⟩
  filter_upwards [hfe, hge] with t h1 h2
  exact h1.add h2

/-- The jet of a finite sum. -/
private theorem lbp_jet_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂} {f₁ f₂ : ι → 𝕂}
    (hf : ∀ i, Jet2 (f i) (f₁ i) (f₂ i)) :
    Jet2 (fun t => ∑ i ∈ s, f i t) (s.sum f₁) (s.sum f₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lbp_jet_const (0 : 𝕂)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact lbp_jet_add (hf i) ih

/-- The jet of a product. -/
private theorem lbp_jet_mul {f g : ℝ → 𝕂} {f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) :
    Jet2 (fun t => f t * g t) (f₁ * g 0 + f 0 * g₁) (f₂ * g 0 + 2 * (f₁ * g₁) + f 0 * g₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  obtain ⟨g', hge, hg0, hg2⟩ := hg
  have hfd : HasDerivAt f (f' 0) 0 := hfe.self_of_nhds
  have hgd : HasDerivAt g (g' 0) 0 := hge.self_of_nhds
  refine ⟨fun t => f' t * g t + f t * g' t, ?_, by beta_reduce; rw [hf0, hg0], ?_⟩
  · filter_upwards [hfe, hge] with t h1 h2
    exact h1.mul h2
  · have := (hf2.mul hgd).add (hfd.mul hg2)
    convert this using 1
    rw [hf0, hg0]
    ring

/-- The jet of a product, with the values at `0` named. -/
private theorem lbp_jet_mul' {f g : ℝ → 𝕂} {f₀ g₀ f₁ f₂ g₁ g₂ : 𝕂} (hf : Jet2 f f₁ f₂)
    (hg : Jet2 g g₁ g₂) (hf0 : f 0 = f₀) (hg0 : g 0 = g₀) :
    Jet2 (fun t => f t * g t) (f₁ * g₀ + f₀ * g₁) (f₂ * g₀ + 2 * (f₁ * g₁) + f₀ * g₂) := by
  subst hf0 hg0
  exact lbp_jet_mul hf hg

/-- The jet of `c • f` for a real constant `c`. -/
private theorem lbp_jet_const_mul (c : 𝕂) {f : ℝ → 𝕂} {f₁ f₂ : 𝕂} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => c * f t) (c * f₁) (c * f₂) := by
  have := lbp_jet_mul (lbp_jet_const c) hf
  simpa using this

/-- The jet of the real cast. -/
private theorem lbp_jet_ofReal {f : ℝ → ℝ} {f₁ f₂ : ℝ} (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => ((f t : ℝ) : ℂ)) (f₁ : ℂ) (f₂ : ℂ) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => ((f' t : ℝ) : ℂ), ?_, by beta_reduce; rw [hf0], hf2.ofReal_comp⟩
  filter_upwards [hfe] with t h1
  exact h1.ofReal_comp

/-- Along a line, a `C²` function has the jet given by its first two directional derivatives. -/
private theorem lbp_jet_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → 𝕂}
    {x : E} (hF : ContDiffAt ℝ 2 F x) (v : E) :
    Jet2 (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) (iteratedFDeriv ℝ 2 F x (fun _ => v)) := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (x + t • v) := by
    have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      have := (hline 0).continuousAt.tendsto
      simpa using this
    exact ht.eventually hev
  refine ⟨fun t => fderiv ℝ F (x + t • v) v, ?_, by simp, ?_⟩
  · filter_upwards [hev'] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hline t)
  · have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have h2 := h1.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
    rw [iteratedFDeriv_two_apply]
    convert h2 using 1
    all_goals first | rfl | simp

end Jet

/-- A smooth function of the state is smooth in `Z` at fixed `s`. -/
private theorem lbp_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

omit [NeZero l] in
/-- Along `Z_j` from `p`, the state at `t = 0` is `p`. -/
private theorem lbp_line0 (p : (Site l → ℝ) × ℝ) (v : Site l → ℝ) :
    (p.1 + (0 : ℝ) • v, p.2) = p := by
  simp

/-! ### Noise coefficients and generators of products and real casts -/

/-- The directional derivatives of a smooth function of the state, read off a jet along `Z_j`. -/
private theorem lbp_jet_vals {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) {d₁ d₂ : ℂ}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  lbp_jet_unique (lbp_jet_line (lbp_slice hF) _) h


/-- The product rule for the noise coefficient and the generator:
`n_j(FG) = n_j F·G + F·n_j G` and `𝓛(FG) = 𝓛F·G + F·𝓛G + ∑_j n_j F·n_j G`. -/
private theorem lbp_prod_rule {γ : ℝ} (hγ : 0 < γ) {F G : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' * G p') p j =
      noiseCoef γ F p j * G p + F p * noiseCoef γ G p j) ∧
    gen γ (fun p' => F p' * G p') p =
      gen γ F p * G p + F p * gen γ G p + ∑ j, noiseCoef γ F p j * noiseCoef γ G p j := by
  have hFG : ContDiffAt ℝ 2 (fun p' => F p' * G p') p := hF.mul hG
  have hv := fun j => lbp_jet_vals hFG j (lbp_jet_mul' (lbp_jet_line (lbp_slice hF) (Pi.single j 1))
    (lbp_jet_line (lbp_slice hG) (Pi.single j 1)) (by rw [lbp_line0]) (by rw [lbp_line0]))
  have hsl : ∀ {H : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 H p →
      HasDerivAt (fun s => H (p.1, s)) (deriv (fun s => H (p.1, s)) p.2) p.2 := fun {H} hH =>
    ((hH.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
  have hs := (hsl hF).fun_mul (hsl hG)
  have hβ : 0 ≤ remVar γ p.2 := (mul_pos hγ (Real.exp_pos _)).le
  have hsq : (Real.sqrt (remVar γ p.2) : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) =
      (remVar γ p.2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [(hv j).1]
    ring
  · simp only [gen, noiseCoef]
    rw [hs.deriv]
    simp only [fun j => (hv j).2, Prod.mk.eta]
    have e : ∑ j, (Real.sqrt (remVar γ p.2) : ℂ) *
        fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) *
        ((Real.sqrt (remVar γ p.2) : ℂ) * fderiv ℝ (fun Z => G (Z, p.2)) p.1 (Pi.single j 1)) =
        (remVar γ p.2 : ℂ) * ∑ j, fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) *
          fderiv ℝ (fun Z => G (Z, p.2)) p.1 (Pi.single j 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hsq]; ring
    rw [e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum]
    push_cast
    ring

/-- `f` is `C²` at `p`, and the real cast of `f` has noise coefficients `n` and generator `L`. -/
local macro "RGen " γ:term:max ppSpace p:term:max ppSpace f:term:max ppSpace n:term:max ppSpace
    L:term:max : term =>
  `(ContDiffAt ℝ 2 $f $p ∧
    (∀ j, noiseCoef $γ (fun p' => (($f p' : ℝ) : ℂ)) $p j = (($n j : ℝ) : ℂ)) ∧
    gen $γ (fun p' => (($f p' : ℝ) : ℂ)) $p = (($L : ℝ) : ℂ))

section Calculus

variable {γ : ℝ} {p : (Site l → ℝ) × ℝ}

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem lbp_slice' {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {F : (Site l → ℝ) × ℝ → F'} (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The directional derivatives of a function whose `Z`-slice is `C²`, read off a jet. -/
private theorem lbp_jet_vals' {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    {F : (Site l → ℝ) × ℝ → 𝕂}
    (hF : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1) (j : Site l) {d₁ d₂ : 𝕂}
    (h : Jet2 (fun t : ℝ => F (p.1 + t • Pi.single j (1 : ℝ), p.2)) d₁ d₂) :
    fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single j 1) = d₁ ∧
      iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) = d₂ :=
  lbp_jet_unique (lbp_jet_line hF _) h

/-- A `C²` function of the state is differentiable in `s`. -/
private theorem lbp_hasDeriv_slice {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    {F : (Site l → ℝ) × ℝ → 𝕂} (hF : ContDiffAt ℝ 2 F p) :
    HasDerivAt (fun s => F (p.1, s)) (deriv (fun s => F (p.1, s)) p.2) p.2 :=
  ((hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by norm_num)).hasDerivAt

/-- The noise coefficients and generator of the real cast of a `C²` real function. -/
private theorem lbp_rgen_of {f : (Site l → ℝ) × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    RGen γ p f (fun j => Real.sqrt (remVar γ p.2) *
        fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1))
      (deriv (fun s => f (p.1, s)) p.2 + remVar γ p.2 / 2 *
        ∑ j, iteratedFDeriv ℝ 2 (fun Z => f (Z, p.2)) p.1 (fun _ => Pi.single j 1)) := by
  have hF : ContDiffAt ℝ 2 (fun p' => ((f p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hf
  have hv := fun j => lbp_jet_vals hF j
    (lbp_jet_ofReal (lbp_jet_line (lbp_slice' hf) (Pi.single j (1 : ℝ))))
  have hs := (lbp_hasDeriv_slice hf).ofReal_comp
  refine ⟨hf, fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hv j).1]
    push_cast
    ring
  · simp only [gen, hs.deriv, fun j => (hv j).2]
    push_cast
    ring

/-- The values of a real generator. -/
private theorem lbp_rgen_vals {f : (Site l → ℝ) × ℝ → ℝ} {n : Site l → ℝ} {L : ℝ}
    (h : RGen γ p f n L) :
    (∀ j, n j = Real.sqrt (remVar γ p.2) * fderiv ℝ (fun Z => f (Z, p.2)) p.1 (Pi.single j 1)) ∧
      L = deriv (fun s => f (p.1, s)) p.2 + remVar γ p.2 / 2 *
        ∑ j, iteratedFDeriv ℝ 2 (fun Z => f (Z, p.2)) p.1 (fun _ => Pi.single j 1) := by
  have h' := lbp_rgen_of (γ := γ) h.1
  refine ⟨fun j => Complex.ofReal_injective ?_, Complex.ofReal_injective ?_⟩
  · rw [← h.2.1 j, h'.2.1 j]
  · rw [← h.2.2, h'.2.2]

/-- The product rule for real generators. -/
private theorem lbp_rgen_mul (hγ : 0 < γ) {f g : (Site l → ℝ) × ℝ → ℝ} {nf ng : Site l → ℝ}
    {Lf Lg : ℝ} (hf : RGen γ p f nf Lf) (hg : RGen γ p g ng Lg) :
    RGen γ p (fun p' => f p' * g p') (fun j => nf j * g p + f p * ng j)
      (Lf * g p + f p * Lg + ∑ j, nf j * ng j) := by
  have hF : ContDiffAt ℝ 2 (fun p' => ((f p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hf.1
  have hG : ContDiffAt ℝ 2 (fun p' => ((g p' : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hg.1
  have P := lbp_prod_rule hγ hF hG
  have he : (fun p' => (((f p' * g p' : ℝ)) : ℂ)) =
      fun p' => ((f p' : ℝ) : ℂ) * ((g p' : ℝ) : ℂ) := funext fun p' => by push_cast; ring
  refine ⟨hf.1.mul hg.1, fun j => ?_, ?_⟩
  · rw [he, P.1 j, hf.2.1 j, hg.2.1 j]
    push_cast
    ring
  · rw [he, P.2, hf.2.2, hg.2.2]
    simp only [hf.2.1, hg.2.1]
    push_cast
    ring

/-- Jets are carried by a continuous `ℝ`-linear map. -/
private theorem lbp_jet_clm {f : ℝ → ℂ} {f₁ f₂ : ℂ} (P : ℂ →L[ℝ] ℂ) (hf : Jet2 f f₁ f₂) :
    Jet2 (fun t => P (f t)) (P f₁) (P f₂) := by
  obtain ⟨f', hfe, hf0, hf2⟩ := hf
  refine ⟨fun t => P (f' t), ?_, by simp only [hf0], P.hasFDerivAt.comp_hasDerivAt _ hf2⟩
  filter_upwards [hfe] with t h
  exact P.hasFDerivAt.comp_hasDerivAt t h

/-- Noise coefficients and generator commute with a continuous `ℝ`-linear map. -/
private theorem lbp_cgen_clm (P : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    (hF : ContDiffAt ℝ 2 F p) :
    ContDiffAt ℝ 2 (fun p' => P (F p')) p ∧
      (∀ j, noiseCoef γ (fun p' => P (F p')) p j = P (noiseCoef γ F p j)) ∧
      gen γ (fun p' => P (F p')) p = P (gen γ F p) := by
  have hc : ContDiffAt ℝ 2 (fun p' => P (F p')) p := P.contDiff.contDiffAt.comp p hF
  have hv := fun j => lbp_jet_vals hc j (lbp_jet_clm P (lbp_jet_line (lbp_slice hF)
    (Pi.single j (1 : ℝ))))
  have hs : HasDerivAt (fun s => P (F (p.1, s))) (P (deriv (fun s => F (p.1, s)) p.2)) p.2 :=
    P.hasFDerivAt.comp_hasDerivAt _ (lbp_hasDeriv_slice hF)
  refine ⟨hc, fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hv j).1]
    rw [← Complex.real_smul, ← Complex.real_smul, P.map_smul]
  · simp only [gen, hs.deriv, fun j => (hv j).2]
    rw [← Complex.real_smul, ← Complex.real_smul, P.map_add, P.map_smul, map_sum]

/-- The squared modulus of a complex function: `n_j|F|² = 2Re(F̄ n_jF)` and
`𝓛|F|² = 2Re(F̄ 𝓛F) + ∑_j |n_jF|²`. -/
private theorem lbp_rgen_normSq (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → ℂ}
    (hF : ContDiffAt ℝ 2 F p) {nF : Site l → ℂ} {LF : ℂ}
    (hn : ∀ j, noiseCoef γ F p j = nF j) (hL : gen γ F p = LF) :
    RGen γ p (fun p' => ‖F p'‖ ^ 2) (fun j => 2 * ((starRingEnd ℂ) (F p) * nF j).re)
      (2 * ((starRingEnd ℂ) (F p) * LF).re + ∑ j, ‖nF j‖ ^ 2) := by
  have hC := lbp_cgen_clm (γ := γ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) hF
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hC
  have P := lbp_prod_rule hγ hF hC.1
  have he : (fun p' => ((‖F p'‖ ^ 2 : ℝ) : ℂ)) = fun p' => F p' * (starRingEnd ℂ) (F p') :=
    funext fun p' => by rw [Complex.mul_conj']; push_cast; ring
  have hK : ContDiffAt ℝ 2 (fun p' => ‖F p'‖ ^ 2) p := by
    have h1 : ContDiffAt ℝ 2 (fun p' => (F p').re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p hF
    have h2 : ContDiffAt ℝ 2 (fun p' => (F p').im) p :=
      Complex.imCLM.contDiff.contDiffAt.comp p hF
    have e : (fun p' => ‖F p'‖ ^ 2) = fun p' => (F p').re * (F p').re + (F p').im * (F p').im :=
      funext fun p' => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [e]
    exact (h1.mul h1).add (h2.mul h2)
  refine ⟨hK, fun j => ?_, ?_⟩
  · rw [he, P.1 j, hC.2.1 j, hn j]
    rw [← Complex.add_conj]
    simp only [map_mul, Complex.conj_conj]
    ring
  · rw [he, P.2, hC.2.2, hL]
    simp only [hC.2.1, hn]
    have e2 : ∀ j, nF j * (starRingEnd ℂ) (nF j) = ((‖nF j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [Complex.mul_conj']; push_cast; ring
    simp only [e2]
    have e3 : LF * (starRingEnd ℂ) (F p) + F p * (starRingEnd ℂ) LF =
        ((2 * ((starRingEnd ℂ) (F p) * LF).re : ℝ) : ℂ) := by
      rw [← Complex.add_conj]
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [e3]
    push_cast
    ring

/-- Weighted sums with weights depending on `s` only and differentiable in `s`. -/
private theorem lbp_wsum {ι : Type*} [Fintype ι] {h : ι → (Site l → ℝ) × ℝ → ℝ}
    {nh : ι → Site l → ℝ} {Lh : ι → ℝ} (hh : ∀ i, RGen γ p (h i) (nh i) (Lh i))
    {w : ι → ℝ → ℝ} {w' : ι → ℝ} (hw : ∀ i, HasDerivAt (w i) (w' i) p.2) :
    (∀ j, noiseCoef γ (fun p' => ((∑ i, w i p'.2 * h i p' : ℝ) : ℂ)) p j =
      ((∑ i, w i p.2 * nh i j : ℝ) : ℂ)) ∧
    gen γ (fun p' => ((∑ i, w i p'.2 * h i p' : ℝ) : ℂ)) p =
      ((∑ i, (w' i * h i p + w i p.2 * Lh i) : ℝ) : ℂ) := by
  have hv := fun i => lbp_rgen_vals (hh i)
  have hsl : ∀ i, ContDiffAt ℝ 2 (fun Z => h i (Z, p.2)) p.1 := fun i => lbp_slice' (hh i).1
  have hS : ContDiffAt ℝ 2 (fun Z => (((∑ i, w i p.2 * h i (Z, p.2)) : ℝ) : ℂ)) p.1 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p.1
      (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hsl i))
  have hjet : ∀ j, Jet2 (fun t : ℝ => (((∑ i, w i p.2 * h i (p.1 + t • Pi.single j (1 : ℝ), p.2))
      : ℝ) : ℂ)) ((∑ i, w i p.2 * fderiv ℝ (fun Z => h i (Z, p.2)) p.1 (Pi.single j 1) : ℝ) : ℂ)
      ((∑ i, w i p.2 * iteratedFDeriv ℝ 2 (fun Z => h i (Z, p.2)) p.1 (fun _ => Pi.single j 1) :
        ℝ) : ℂ) := fun j =>
    lbp_jet_ofReal (lbp_jet_sum Finset.univ fun i =>
      lbp_jet_const_mul (w i p.2) (lbp_jet_line (hsl i) (Pi.single j (1 : ℝ))))
  have hvals := fun j => lbp_jet_vals' (F := fun p' => (((∑ i, w i p'.2 * h i p') : ℝ) : ℂ))
    hS j (hjet j)
  have hs : HasDerivAt (fun s => ∑ i, w i s * h i (p.1, s))
      (∑ i, (w' i * h i p + w i p.2 * deriv (fun s => h i (p.1, s)) p.2)) p.2 :=
    HasDerivAt.fun_sum fun i _ => (hw i).mul (lbp_hasDeriv_slice (hh i).1)
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef, (hvals j).1]
    simp only [(hv _).1 j]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [gen, hs.ofReal_comp.deriv, fun j => (hvals j).2]
    simp only [(hv _).2]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring

end Calculus

/-! ### Drift, injection and noise of the two processes -/

section Node

variable {γ : ℝ} {p : (Site l → ℝ) × ℝ}

/-- The noise coefficients and the generator do not see an additive constant. -/
private theorem lbp_sub_const (F : (Site l → ℝ) × ℝ → ℂ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun q => F q - c) p j = noiseCoef γ F p j) ∧
      gen γ (fun q => F q - c) p = gen γ F p := by
  have h1 : fderiv ℝ (fun Z => F (Z, p.2) - c) = fderiv ℝ (fun Z => F (Z, p.2)) :=
    funext fun Z => fderiv_sub_const c
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [fderiv_sub_const]
  · simp only [gen, iteratedFDeriv_two_apply, h1, deriv_sub_const]

/-- The squared modulus of the shifted entry `(G̃_jx − F_jx)` has noise `2Re(w̄ N_y)` and
generator `2Re(w̄ D) + ∑_y|N_y|²`. -/
private theorem lbp_entry_rgen (hγ : 0 < γ) {Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ}
    (hG : ∀ a b, ContDiffAt ℝ 2 (fun q => Gf q a b) p) (c : ℂ) (j x : Site l) :
    RGen γ p (fun q => ‖Gf q j x - c‖ ^ 2)
      (fun y => 2 * ((starRingEnd ℂ) (Gf p j x - c) * noiseM γ Gf p y j x).re)
      (2 * ((starRingEnd ℂ) (Gf p j x - c) * genM γ Gf p j x).re +
        ∑ y, ‖noiseM γ Gf p y j x‖ ^ 2) := by
  have hF : ContDiffAt ℝ 2 (fun q => Gf q j x - c) p := (hG j x).sub contDiffAt_const
  have hs := lbp_sub_const (γ := γ) (fun q => Gf q j x) c p
  exact lbp_rgen_normSq hγ hF (nF := fun y => noiseM γ Gf p y j x) (LF := genM γ Gf p j x)
    (fun y => (hs.1 y).trans rfl) (hs.2.trans rfl)

/-- Noise and generator of `Φ_L(G̃)`. -/
private theorem lbp_node_L (hγ : 0 < γ) {Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ}
    (hG : ∀ a b, ContDiffAt ℝ 2 (fun q => Gf q a b) p) (z : ℂ) (x : Site l) :
    (∀ y, noiseCoef γ (fun q => lowBarrierProc_L z x (Gf q)) p y =
      ((4 * z.im * ∑ j, ‖Gf p j x - freeKernel l z j x‖ ^ 2 *
        ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) * noiseM γ Gf p y j x).re : ℝ) : ℂ)) ∧
    gen γ (fun q => lowBarrierProc_L z x (Gf q)) p =
      ((lowBarrierProc_driftL z x (Gf p) (genM γ Gf p) +
        z.im * ∑ j, (2 * ‖Gf p j x - freeKernel l z j x‖ ^ 2 * (∑ y, ‖noiseM γ Gf p y j x‖ ^ 2) +
          ∑ y, (2 * ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) *
            noiseM γ Gf p y j x).re) ^ 2) : ℝ) : ℂ) := by
  have hσ := fun j => lbp_entry_rgen hγ hG (freeKernel l z j x) j x
  have hτ := fun j => lbp_rgen_mul hγ (hσ j) (hσ j)
  have hw := lbp_wsum (γ := γ) (p := p)
    (h := fun j q => ‖Gf q j x - freeKernel l z j x‖ ^ 2 * ‖Gf q j x - freeKernel l z j x‖ ^ 2)
    hτ (w := fun _ _ => z.im) (w' := fun _ => 0) (fun _ => hasDerivAt_const _ _)
  have hf : (fun q => lowBarrierProc_L z x (Gf q)) = fun q =>
      ((∑ j, (fun (_ : Site l) (_ : ℝ) => z.im) j q.2 *
        (‖Gf q j x - freeKernel l z j x‖ ^ 2 * ‖Gf q j x - freeKernel l z j x‖ ^ 2) : ℝ) : ℂ) :=
    funext fun q => by
      unfold lowBarrierProc_L
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [hf]
  refine ⟨fun y => ?_, ?_⟩
  · rw [hw.1 y]
    congr 1
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [hw.2]
    congr 1
    unfold lowBarrierProc_driftL
    simp only [sq, zero_mul, zero_add]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Noise and generator of `Φ_H(G̃)`. -/
private theorem lbp_node_H (hγ : 0 < γ) {Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ}
    (hG : ∀ a b, ContDiffAt ℝ 2 (fun q => Gf q a b) p) (z : ℂ) (o x : Site l) :
    (∀ y, noiseCoef γ (fun q => lowBarrierProc_H z o x (Gf q)) p y =
      ((2 * z.im * ∑ j, colProfile l z o j ^ 2 *
        ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) * noiseM γ Gf p y j x).re : ℝ) : ℂ)) ∧
    gen γ (fun q => lowBarrierProc_H z o x (Gf q)) p =
      ((lowBarrierProc_driftH z o x (Gf p) (genM γ Gf p) +
        lowBarrierProc_injH z o x (noiseM γ Gf p) : ℝ) : ℂ) := by
  have hσ := fun j => lbp_entry_rgen hγ hG (freeKernel l z j x) j x
  have hw := lbp_wsum (γ := γ) (p := p)
    (h := fun j q => ‖Gf q j x - freeKernel l z j x‖ ^ 2) hσ
    (w := fun j _ => z.im * colProfile l z o j ^ 2) (w' := fun _ => 0)
    (fun _ => hasDerivAt_const _ _)
  have hf : (fun q => lowBarrierProc_H z o x (Gf q)) = fun q =>
      ((∑ j, (fun (j : Site l) (_ : ℝ) => z.im * colProfile l z o j ^ 2) j q.2 *
        ‖Gf q j x - freeKernel l z j x‖ ^ 2 : ℝ) : ℂ) :=
    funext fun q => by
      unfold lowBarrierProc_H
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [hf]
  refine ⟨fun y => ?_, ?_⟩
  · rw [hw.1 y]
    congr 1
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [hw.2]
    congr 1
    unfold lowBarrierProc_driftH lowBarrierProc_injH
    simp only [zero_mul, zero_add]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

omit [NeZero l] in
/-- A noise coefficient is `√β̃` times the first-order coefficient. -/
private theorem lbp_noiseCoef_eq (F : (Site l → ℝ) × ℝ → ℂ) (p : (Site l → ℝ) × ℝ) (y : Site l) :
    noiseCoef γ F p y = ((Real.sqrt (remVar γ p.2) : ℝ) : ℂ) * lowBarrierGrid_d1 F p y := rfl

/-- Cancelling a positive real factor in `ℂ`. -/
private theorem lbp_cancel {s : ℝ} (hs : 0 < s) {a : ℂ} {X : ℝ}
    (h : (s : ℂ) * a = ((s * X : ℝ) : ℂ)) : a = (X : ℂ) := by
  have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast at h
  exact mul_left_cancel₀ this h

/-- The noise coefficients and the generator of `Φ_L(G̃)` and `Φ_H(G̃)` at a state, from the
smoothness of the entries. -/
private theorem lbp_node_abs (hγ : 0 < γ) {Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ}
    (hG : ∀ a b, ContDiffAt ℝ 2 (fun q => Gf q a b) p) (z : ℂ) (hz : 0 ≤ z.im) (o x : Site l) :
    (∀ y, lowBarrierGrid_d1 (fun q => lowBarrierProc_L z x (Gf q)) p y =
      ((4 * z.im * ∑ j, ‖Gf p j x - freeKernel l z j x‖ ^ 2 *
        ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) *
          lowBarrierGrid_d1 (fun q => Gf q j x) p y).re : ℝ) : ℂ)) ∧
    (∀ y, lowBarrierGrid_d1 (fun q => lowBarrierProc_H z o x (Gf q)) p y =
      ((2 * z.im * ∑ j, colProfile l z o j ^ 2 *
        ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) *
          lowBarrierGrid_d1 (fun q => Gf q j x) p y).re : ℝ) : ℂ)) ∧
    (∃ J : ℝ, gen γ (fun q => lowBarrierProc_L z x (Gf q)) p =
        ((lowBarrierProc_driftL z x (Gf p) (genM γ Gf p) + J : ℝ) : ℂ) ∧
      0 ≤ J ∧ J ≤ lowBarrierProc_injL z x (Gf p) (noiseM γ Gf p)) ∧
    ∃ J : ℝ, gen γ (fun q => lowBarrierProc_H z o x (Gf q)) p =
        ((lowBarrierProc_driftH z o x (Gf p) (genM γ Gf p) + J : ℝ) : ℂ) ∧
      0 ≤ J ∧ J ≤ lowBarrierProc_injH z o x (noiseM γ Gf p) := by
  have hβ : 0 < Real.sqrt (remVar γ p.2) := Real.sqrt_pos.mpr (mul_pos hγ (Real.exp_pos _))
  set s := Real.sqrt (remVar γ p.2) with hs
  have hN : ∀ j y, noiseM γ Gf p y j x = (s : ℂ) * lowBarrierGrid_d1 (fun q => Gf q j x) p y :=
    fun j y => rfl
  have hRe : ∀ (u d : ℂ), ((starRingEnd ℂ) u * ((s : ℂ) * d)).re = s * ((starRingEnd ℂ) u * d).re :=
    fun u d => by rw [mul_left_comm, Complex.re_ofReal_mul]
  obtain ⟨hLn, hLg⟩ := lbp_node_L hγ hG z x
  obtain ⟨hHn, hHg⟩ := lbp_node_H hγ hG z o x
  refine ⟨fun y => lbp_cancel hβ ?_, fun y => lbp_cancel hβ ?_, ?_, ?_⟩
  · rw [← lbp_noiseCoef_eq, hLn y]
    congr 1
    simp only [hN, hRe, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← lbp_noiseCoef_eq, hHn y]
    congr 1
    simp only [hN, hRe, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine ⟨z.im * ∑ j, (2 * ‖Gf p j x - freeKernel l z j x‖ ^ 2 *
        (∑ y, ‖noiseM γ Gf p y j x‖ ^ 2) +
      ∑ y, (2 * ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) *
        noiseM γ Gf p y j x).re) ^ 2), hLg, ?_, ?_⟩
    · exact mul_nonneg hz (Finset.sum_nonneg fun j _ => add_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity))
        (Finset.sum_nonneg fun y _ => sq_nonneg _))
    · unfold lowBarrierProc_injL
      have hpt : ∀ (u n : ℂ), (2 * ((starRingEnd ℂ) u * n).re) ^ 2 ≤ 4 * (‖u‖ ^ 2 * ‖n‖ ^ 2) :=
        fun u n => by
        have h1 := Complex.abs_re_le_norm ((starRingEnd ℂ) u * n)
        have h2 : |((starRingEnd ℂ) u * n).re| ^ 2 ≤ ‖(starRingEnd ℂ) u * n‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, norm_mul, mul_pow, Complex.norm_conj] at h2
        nlinarith
      have hj : ∀ j, 2 * ‖Gf p j x - freeKernel l z j x‖ ^ 2 * (∑ y, ‖noiseM γ Gf p y j x‖ ^ 2) +
          ∑ y, (2 * ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) *
            noiseM γ Gf p y j x).re) ^ 2 ≤
          6 * (‖Gf p j x - freeKernel l z j x‖ ^ 2 * ∑ y, ‖noiseM γ Gf p y j x‖ ^ 2) := fun j => by
        have h3 : ∑ y, (2 * ((starRingEnd ℂ) (Gf p j x - freeKernel l z j x) *
            noiseM γ Gf p y j x).re) ^ 2 ≤
            ∑ y, 4 * (‖Gf p j x - freeKernel l z j x‖ ^ 2 * ‖noiseM γ Gf p y j x‖ ^ 2) :=
          Finset.sum_le_sum fun y _ => hpt _ _
        rw [← Finset.mul_sum, ← Finset.mul_sum] at h3
        nlinarith
      calc _ ≤ z.im * ∑ j, 6 * (‖Gf p j x - freeKernel l z j x‖ ^ 2 *
            ∑ y, ‖noiseM γ Gf p y j x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) hz
        _ = _ := by
          rw [← Finset.mul_sum]
          ring
  · refine ⟨lowBarrierProc_injH z o x (noiseM γ Gf p), hHg, ?_, le_rfl⟩
    unfold lowBarrierProc_injH
    exact mul_nonneg hz (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun y _ => by positivity))

end Node

/-- Noise and generator of `‖w_x‖⁴_{4,μ}` and `‖p_ow_x‖²_{2,μ}` along the continuation step,
at a state `p` with `0 ≤ s ≤ C_T log 𝔪` where the node conditions hold: the first-order
coefficients are `4η∑_j|w_j|²Re(w̄_j∂_yG̃_jx)` and `2η∑_j p_o(j)²Re(w̄_j∂_yG̃_jx)`, and the
generator is the drift of the entries plus an injection between `0` and its bound (the Itô
formula behind (13.37)–(13.39)). -/
theorem lowBarrierProc_node (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Gf := lowBarrierGrid_fn E 𝔪 ρ ν₀
    let G := (branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p).G
    ∀ o x : Site l,
      (∀ y, lowBarrierGrid_d1 (fun q => lowBarrierProc_L z x (Gf q)) p y =
        ((4 * z.im * ∑ j, ‖G j x - freeKernel l z j x‖ ^ 2 *
          (starRingEnd ℂ (G j x - freeKernel l z j x) *
            lowBarrierGrid_d1 (fun q => Gf q j x) p y).re : ℝ) : ℂ)) ∧
      (∀ y, lowBarrierGrid_d1 (fun q => lowBarrierProc_H z o x (Gf q)) p y =
        ((2 * z.im * ∑ j, colProfile l z o j ^ 2 *
          (starRingEnd ℂ (G j x - freeKernel l z j x) *
            lowBarrierGrid_d1 (fun q => Gf q j x) p y).re : ℝ) : ℂ)) ∧
      (∃ J : ℝ, gen (1 / 𝔪) (fun q => lowBarrierProc_L z x (Gf q)) p =
          ((lowBarrierProc_driftL z x G (genM (1 / 𝔪) Gf p) + J : ℝ) : ℂ) ∧
        0 ≤ J ∧ J ≤ lowBarrierProc_injL z x G (noiseM (1 / 𝔪) Gf p)) ∧
      ∃ J : ℝ, gen (1 / 𝔪) (fun q => lowBarrierProc_H z o x (Gf q)) p =
          ((lowBarrierProc_driftH z o x G (genM (1 / 𝔪) Gf p) + J : ℝ) : ℂ) ∧
        0 ≤ J ∧ J ≤ lowBarrierProc_injH z o x (noiseM (1 / 𝔪) Gf p) :=
  by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨𝔪₁, fun 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg => ?_⟩
  intro z ρ Gf G o x
  obtain ⟨hY, -, -, -, -, hdiff, -, hGp, -, -, -, -⟩ :=
    hnode 𝔪 h𝔪 l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hV : 0 < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l))
    positivity
  have hW : {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁)} ∈ nhds p := by
    refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) ?_
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    have := Real.rpow_pos_of_pos hV (-A₁)
    have : 0 < C₁ := by linarith
    positivity
  have hG : ∀ a b, ContDiffAt ℝ 2 (fun q => Gf q a b) p := fun a b =>
    ((hdiff a b).contDiffAt hW).of_le (by norm_num)
  have hz : 0 ≤ z.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
    have : (0 : ℝ) ≤ m.im := by linarith
    positivity
  have hG' : G = Gf p := hGp.symm
  rw [hG']
  exact lbp_node_abs hγ hG z hz o x

end Anderson2D.Evol
