module

public import Anderson2D.Variation.FrozenFirst
public import Anderson2D.Variation.SignedTerms
public import Anderson2D.Variation.StrongLinks

/-!
# The frozen-score generator bounds, (41.25)

At every admissible physical state, the generator with frozen scores of `V₀` is at least
`c V₁^∨ − C(V_* + 𝓗)`, and that of `V₁^∧` is at least `c V₊(θ) − η V₊(θ⁺) − C_η(…)`, for scores
`0 ≤ θ ≤ θ⁺ ≤ 1` on the sites.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

section GenAux

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private theorem fg_N_nonneg (p : F × F) : 0 ≤ signed_N p := by
  unfold signed_N; positivity

/-- Cauchy–Schwarz on `F × F`. -/
private theorem fg_ip_abs_le (p q : F × F) :
    |signed_ip p q| ≤ Real.sqrt (signed_N p) * Real.sqrt (signed_N q) := by
  rw [← Real.sqrt_mul (fg_N_nonneg p)]
  apply Real.abs_le_sqrt
  have h1 := abs_real_inner_le_norm p.1 q.1
  have h2 := abs_real_inner_le_norm p.2 q.2
  have e : signed_ip p q ^ 2 ≤ (‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖) ^ 2 := by
    rw [sq_le_sq]
    unfold signed_ip
    calc |inner ℝ p.1 q.1 + inner ℝ p.2 q.2| ≤ |inner ℝ p.1 q.1| + |inner ℝ p.2 q.2| :=
          abs_add_le _ _
      _ ≤ ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖ := add_le_add h1 h2
      _ = |‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖| := (abs_of_nonneg (by positivity)).symm
  refine e.trans ?_
  unfold signed_N
  nlinarith [sq_nonneg (‖p.1‖ * ‖q.2‖ - ‖p.2‖ * ‖q.1‖)]

private theorem fg_N_add (p q : F × F) :
    signed_N (p + q) = signed_N p + 2 * signed_ip p q + signed_N q := by
  simp only [signed_N, signed_ip, Prod.fst_add, Prod.snd_add, norm_add_sq_real]; ring

/-- `|p + q|² ≥ |p|² − 2|p||q|`. -/
private theorem fg_N_add_ge (p q : F × F) :
    signed_N p - 2 * (Real.sqrt (signed_N p) * Real.sqrt (signed_N q)) ≤ signed_N (p + q) := by
  rw [fg_N_add]
  have h := fg_ip_abs_le p q
  have := neg_abs_le (signed_ip p q)
  nlinarith [fg_N_nonneg q]

/-- `|p + q|² ≥ |p|²/2 − |q|²`. -/
private theorem fg_N_add_half (p q : F × F) :
    signed_N p / 2 - signed_N q ≤ signed_N (p + q) := by
  have h := fg_N_add_ge p q
  have hp := Real.sq_sqrt (fg_N_nonneg p)
  have hq := Real.sq_sqrt (fg_N_nonneg q)
  have h1 : signed_N (p + q) = signed_N p + 2 * signed_ip p q + signed_N q := fg_N_add p q
  have h2 := fg_ip_abs_le p q
  have h3 := neg_abs_le (signed_ip p q)
  nlinarith [sq_nonneg (Real.sqrt (signed_N p) - 2 * Real.sqrt (signed_N q))]

/-- `|X₁ + X₂ + X₃|² ≥ |X₁|²/2 − |X₁||X₂| − |X₃|²`. -/
private theorem fg_N3 (X₁ X₂ X₃ : F × F) :
    signed_N X₁ / 2 - Real.sqrt (signed_N X₁) * Real.sqrt (signed_N X₂) - signed_N X₃ ≤
      signed_N (X₁ + X₂ + X₃) := by
  have h1 := fg_N_add_half (X₁ + X₂) X₃
  have h2 := fg_N_add_ge X₁ X₂
  linarith

private theorem fg_N_cmul (w : ℂ) (p : F × F) : signed_N (cmul w p) = ‖w‖ ^ 2 * signed_N p := by
  simp only [signed_N, cmul]
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_apply, real_inner_comm p.2 p.1]
  ring

private theorem fg_sqrt_N_cmul (w : ℂ) (p : F × F) :
    Real.sqrt (signed_N (cmul w p)) = ‖w‖ * Real.sqrt (signed_N p) := by
  rw [fg_N_cmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [InnerProductSpace ℝ F] in
private theorem fg_N_sub_le (p q : F × F) : signed_N (p - q) ≤ 2 * signed_N p + 2 * signed_N q := by
  unfold signed_N
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 := norm_sub_le p.1 q.1
  have h2 := norm_sub_le p.2 q.2
  have := norm_nonneg (p.1 - q.1)
  have := norm_nonneg (p.2 - q.2)
  nlinarith [sq_nonneg (‖p.1‖ - ‖q.1‖), sq_nonneg (‖p.2‖ - ‖q.2‖), norm_nonneg p.1,
    norm_nonneg p.2, norm_nonneg q.1, norm_nonneg q.2]

private theorem fg_cmul_add (w : ℂ) (p q : F × F) : cmul w (p + q) = cmul w p + cmul w q := by
  simp only [cmul, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
  congr 1 <;> abel

private theorem fg_cmul_add_left (w w' : ℂ) (p : F × F) :
    cmul (w + w') p = cmul w p + cmul w' p := by
  simp only [cmul, Complex.add_re, Complex.add_im, add_smul, Prod.mk_add_mk]
  congr 1 <;> abel

private theorem fg_cmul_cmul (w w' : ℂ) (p : F × F) : cmul w (cmul w' p) = cmul (w * w') p := by
  simp only [cmul, smul_sub, smul_add, smul_smul, Complex.mul_re, Complex.mul_im, sub_smul,
    add_smul]
  congr 1 <;> abel

private theorem fg_cmul_zero_left (p : F × F) : cmul 0 p = 0 := by
  simp [cmul]

private theorem fg_alg1 {φ Y Ca P sh sd d α x : ℝ} (hCa : 0 < Ca) (hP0 : 0 < P) :
    (φ ^ 2 * Y / (2 * Ca * P) - 2 / Ca * (sh * φ * sd + φ ^ 2 * d) -
      2 * Ca * (α ^ 2 / P * Y) * x ^ 2) * (Ca * P) =
      φ ^ 2 * Y / 2 - 2 * P * (sh * φ * sd) - 2 * P * (φ ^ 2 * d) -
        2 * Ca ^ 2 * α ^ 2 * Y * x ^ 2 := by
  field_simp
  ring

/-- The kept square of (41.29) [eq:SB23] at a phase with `P' ≤ C_a P` and
`|P' − P| ≤ C_a √P x` (the case `w ≤ 1/32`): with `X₁ = ΦT`, `X₂ = AΔT`,
`X₃ = ΦΔT − (P' − P)C₂`, the square over `P'` is at least
`|Φ|²|T|²/(2C_aP) − (2/C_a)(√(h|T|²)|Φ||ΔT| + |Φ|²|ΔT|²) − 2C_a h|T|²x²`. -/
private theorem fg_caseA_pt (Ac Φ : ℂ) {P μ' Ca x : ℝ} (hP : 1 ≤ P) (hμ : 0 ≤ μ')
    (hCa : 0 < Ca) (T ΔT : F × F) (hP'le : μ' + ‖Ac + Φ‖ ^ 2 ≤ Ca * P)
    (hdP : |μ' + ‖Ac + Φ‖ ^ 2 - P| ≤ Ca * Real.sqrt P * x) :
    ‖Φ‖ ^ 2 * signed_N T / (2 * Ca * P) -
        2 / Ca * (Real.sqrt (‖Ac‖ ^ 2 / P * signed_N T) * ‖Φ‖ * Real.sqrt (signed_N ΔT) +
          ‖Φ‖ ^ 2 * signed_N ΔT) -
        2 * Ca * (‖Ac‖ ^ 2 / P * signed_N T) * x ^ 2 ≤
      signed_N (cmul (Ac + Φ) (T + ΔT) -
          cmul ((μ' + ‖Ac + Φ‖ ^ 2 : ℝ) : ℂ) (cmul (Ac / (P : ℂ)) T)) /
        (μ' + ‖Ac + Φ‖ ^ 2) := by
  set P' := μ' + ‖Ac + Φ‖ ^ 2 with hP'
  set C₂ := cmul (Ac / (P : ℂ)) T with hC₂
  have hP0 : 0 < P := by linarith
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  set Q := cmul (Ac + Φ) (T + ΔT) - cmul (P' : ℂ) C₂ with hQ
  have hQe : Q = cmul Φ T + cmul Ac ΔT + (cmul Φ ΔT - cmul ((P' - P : ℝ) : ℂ) C₂) := by
    have e1 : cmul Ac T = cmul (P : ℂ) C₂ := by
      rw [hC₂, fg_cmul_cmul, mul_div_cancel₀ _ hPc]
    have e2 : cmul (P' : ℂ) C₂ = cmul (P : ℂ) C₂ + cmul ((P' - P : ℝ) : ℂ) C₂ := by
      rw [← fg_cmul_add_left]
      congr 1
      push_cast; ring
    rw [hQ, fg_cmul_add_left, fg_cmul_add, fg_cmul_add, e1, e2]
    abel
  have hN3 := fg_N3 (cmul Φ T) (cmul Ac ΔT) (cmul Φ ΔT - cmul ((P' - P : ℝ) : ℂ) C₂)
  rw [← hQe, fg_sqrt_N_cmul, fg_sqrt_N_cmul, fg_N_cmul] at hN3
  have hX3 := fg_N_sub_le (cmul Φ ΔT) (cmul ((P' - P : ℝ) : ℂ) C₂)
  rw [fg_N_cmul, fg_N_cmul, hC₂, fg_N_cmul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hP0.le, div_pow] at hX3
  set φ := ‖Φ‖ with hφ
  set α := ‖Ac‖ with hα
  set Y := signed_N T with hY
  set d := signed_N ΔT with hd
  set NQ := signed_N Q with hNQ
  have hφ0 : 0 ≤ φ := norm_nonneg _
  have hα0 : 0 ≤ α := norm_nonneg _
  have hY0 : 0 ≤ Y := fg_N_nonneg _
  have hd0 : 0 ≤ d := fg_N_nonneg _
  have hNQ0 : 0 ≤ NQ := fg_N_nonneg _
  -- the square over `P'` against the square over `C_a P`
  have hdiv : NQ / (Ca * P) ≤ NQ / P' := by
    rcases (show 0 ≤ P' by positivity).eq_or_lt with h0 | hpos
    · have hA : Ac + Φ = 0 := by
        have : ‖Ac + Φ‖ ^ 2 = 0 := by
          have := sq_nonneg ‖Ac + Φ‖
          linarith
        rw [sq_eq_zero_iff, norm_eq_zero] at this
        exact this
      have hQ0 : Q = 0 := by
        rw [hQ, ← h0, hA, fg_cmul_zero_left]
        simp [cmul]
      rw [hNQ, hQ0]
      simp [signed_N]
    · exact div_le_div_of_nonneg_left hNQ0 hpos hP'le
  refine le_trans ?_ hdiv
  have hK : 0 < Ca * P := mul_pos hCa hP0
  rw [le_div_iff₀ hK]
  -- the three comparisons
  set sP := Real.sqrt P with hsP
  set sY := Real.sqrt Y with hsY
  set sd := Real.sqrt d with hsd
  set sh := Real.sqrt (α ^ 2 / P * Y) with hsh
  have hsP1 : 1 ≤ sP := by rw [hsP]; exact Real.one_le_sqrt.mpr hP
  have hsPsq : sP ^ 2 = P := Real.sq_sqrt hP0.le
  have hsh_e : sh * sP = α * sY := by
    rw [hsh, hsP, hsY, ← Real.sqrt_mul (by positivity),
      show α ^ 2 / P * Y * P = α ^ 2 * Y by field_simp, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hα0]
  have hsh0 : 0 ≤ sh := Real.sqrt_nonneg _
  have hsd0 : 0 ≤ sd := Real.sqrt_nonneg _
  have hsY0 : 0 ≤ sY := Real.sqrt_nonneg _
  have c1 : φ * sY * (α * sd) ≤ 2 * P * (sh * φ * sd) := by
    have : α * sY ≤ 2 * P * sh := by
      rw [← hsh_e, ← hsPsq]
      have h2 : sP ≤ 2 * sP ^ 2 := by
        have : sP ≤ sP ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hsP1
        linarith [sq_nonneg sP]
      calc sh * sP ≤ sh * (2 * sP ^ 2) := mul_le_mul_of_nonneg_left h2 hsh0
        _ = 2 * sP ^ 2 * sh := by ring
    have hφd : 0 ≤ φ * sd := mul_nonneg hφ0 hsd0
    calc φ * sY * (α * sd) = (α * sY) * (φ * sd) := by ring
      _ ≤ (2 * P * sh) * (φ * sd) := mul_le_mul_of_nonneg_right this hφd
      _ = 2 * P * (sh * φ * sd) := by ring
  have hδ : (P' - P) ^ 2 ≤ Ca ^ 2 * P ^ 2 * x ^ 2 := by
    have h1 : (P' - P) ^ 2 ≤ (Ca * sP * x) ^ 2 := by
      rw [← sq_abs (P' - P)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdP 2
    have h2 : (Ca * sP * x) ^ 2 = Ca ^ 2 * P * x ^ 2 := by rw [mul_pow, mul_pow, hsPsq]
    have h3 : Ca ^ 2 * P * x ^ 2 ≤ Ca ^ 2 * P ^ 2 * x ^ 2 := by
      have : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hP0.le hP
      have := sq_nonneg Ca; have := sq_nonneg x
      gcongr
    linarith
  have c3 : 2 * ((P' - P) ^ 2 * (α ^ 2 / P ^ 2 * Y)) ≤ 2 * Ca ^ 2 * α ^ 2 * Y * x ^ 2 := by
    have hP2 : 0 < P ^ 2 := by positivity
    have e : (P' - P) ^ 2 * (α ^ 2 / P ^ 2 * Y) = (P' - P) ^ 2 / P ^ 2 * (α ^ 2 * Y) := by
      field_simp
    rw [e]
    have : (P' - P) ^ 2 / P ^ 2 ≤ Ca ^ 2 * x ^ 2 := by
      rw [div_le_iff₀ hP2]; linarith
    have hαY : 0 ≤ α ^ 2 * Y := by positivity
    have := mul_le_mul_of_nonneg_right this hαY
    linarith
  have c2 : 2 * (φ ^ 2 * d) ≤ 2 * P * (φ ^ 2 * d) := by
    have : 0 ≤ φ ^ 2 * d := by positivity
    have := mul_le_mul_of_nonneg_right hP this
    linarith
  have e1 : (φ ^ 2 * Y / (2 * Ca * P) - 2 / Ca * (sh * φ * sd + φ ^ 2 * d) -
      2 * Ca * (α ^ 2 / P * Y) * x ^ 2) * (Ca * P) =
      φ ^ 2 * Y / 2 - 2 * P * (sh * φ * sd) - 2 * P * (φ ^ 2 * d) -
        2 * Ca ^ 2 * α ^ 2 * Y * x ^ 2 := fg_alg1 hCa hP0
  rw [e1]
  linarith

/-- The new link weight on the arc of (41.21) [eq:SB16] (the case `w > 1/32`), with
`P' ≤ C_a P`: `ĥ'|T + ΔT|² ≥ |Φ|²|T|²/(16C_aP) − h|T|²/(4C_a) − |Φ|²|ΔT|²/(4C_a)`, by the
case split `|A| ≥ |Φ|/2` or `|A'| ≥ |Φ|/2`. -/
private theorem fg_caseB_pt (Ac Φ : ℂ) {P μ' Ca : ℝ} (hP : 1 ≤ P) (hμ : 0 ≤ μ') (hCa : 0 < Ca)
    (T ΔT : F × F) (hP'le : μ' + ‖Ac + Φ‖ ^ 2 ≤ Ca * P) :
    ‖Φ‖ ^ 2 * signed_N T / (16 * Ca * P) - ‖Ac‖ ^ 2 / P * signed_N T / (4 * Ca) -
        ‖Φ‖ ^ 2 * signed_N ΔT / (4 * Ca) ≤
      ‖Ac + Φ‖ ^ 2 / (μ' + ‖Ac + Φ‖ ^ 2) * signed_N (T + ΔT) := by
  set φ := ‖Φ‖ with hφ
  set α := ‖Ac‖ with hα
  set α' := ‖Ac + Φ‖ with hα'
  set Y := signed_N T with hY
  set d := signed_N ΔT with hd
  set N' := signed_N (T + ΔT) with hN'
  have hφ0 : 0 ≤ φ := norm_nonneg _
  have hα0 : 0 ≤ α := norm_nonneg _
  have hα'0 : 0 ≤ α' := norm_nonneg _
  have hY0 : 0 ≤ Y := fg_N_nonneg _
  have hd0 : 0 ≤ d := fg_N_nonneg _
  have hN'0 : 0 ≤ N' := fg_N_nonneg _
  have hP0 : 0 < P := by linarith
  have htri : φ ≤ α' + α := by
    have := norm_sub_le (Ac + Φ) Ac
    rw [add_sub_cancel_left] at this
    exact this
  have hlow : Y / 2 - d ≤ N' := fg_N_add_half T ΔT
  have key : φ ^ 2 * Y / 16 - α ^ 2 * Y / 4 - φ ^ 2 * d / 4 ≤ α' ^ 2 * N' := by
    rcases le_or_gt (φ / 2) α with h | h
    · have : φ ^ 2 / 4 ≤ α ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg α') hN'0, mul_nonneg (sq_nonneg φ) hd0]
    · have h2 : φ / 2 ≤ α' := by linarith
      have h3 : φ ^ 2 / 4 ≤ α' ^ 2 := by nlinarith
      have h4 : φ ^ 2 / 4 * N' ≤ α' ^ 2 * N' := mul_le_mul_of_nonneg_right h3 hN'0
      have h5 : φ ^ 2 / 4 * (Y / 2 - d) ≤ φ ^ 2 / 4 * N' :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      nlinarith [mul_nonneg (sq_nonneg α) hY0, mul_nonneg (sq_nonneg φ) hY0]
  have hK : 0 < Ca * P := mul_pos hCa hP0
  have hstep : α' ^ 2 * N' / (Ca * P) ≤ α' ^ 2 / (μ' + α' ^ 2) * N' := by
    rcases hα'0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hP' : 0 < μ' + α' ^ 2 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hP' hP'le
  refine le_trans ?_ hstep
  have e : φ ^ 2 * Y / (16 * Ca * P) - α ^ 2 / P * Y / (4 * Ca) - φ ^ 2 * d / (4 * Ca * P) =
      (φ ^ 2 * Y / 16 - α ^ 2 * Y / 4 - φ ^ 2 * d / 4) / (Ca * P) := by
    field_simp
  have h1 : φ ^ 2 * d / (4 * Ca * P) ≤ φ ^ 2 * d / (4 * Ca) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h2 : (φ ^ 2 * Y / 16 - α ^ 2 * Y / 4 - φ ^ 2 * d / 4) / (Ca * P) ≤
      α' ^ 2 * N' / (Ca * P) := div_le_div_of_nonneg_right key hK.le
  linarith

end GenAux

section GenCopy

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem fg_row_sq {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i : κ) :
    ∑ j, ‖M i j‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff.mp hM) i) i)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum, Complex.star_def] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem fg_col_sq {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i : κ) :
    ∑ j, ‖M j i‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff'.mp hM) i) i)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum, Complex.star_def] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem fg_cAp_nonneg {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i : κ) :
    0 ≤ cAp M i := by
  have h := Finset.single_le_sum (f := fun j => ‖M i j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [fg_row_sq hM i] at h
  rw [cAp]; linarith

/-- `Σ_{b ∈ B} |S_ab|² ≤ ϖ_a` for `a ∉ B`. -/
private theorem fg_row_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) (B : Finset κ)
    (hB : a ∉ B) : ∑ b ∈ B, ‖S a b‖ ^ 2 ≤ cAp S a := by
  have h := Finset.add_sum_erase Finset.univ (fun b => ‖S a b‖ ^ 2) (Finset.mem_univ a)
  rw [fg_row_sq hS a] at h
  have h2 : ∑ b ∈ B, ‖S a b‖ ^ 2 ≤ ∑ b ∈ Finset.univ.erase a, ‖S a b‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_erase.mpr ⟨fun h => hB (h ▸ hb), Finset.mem_univ b⟩)
      (fun b _ _ => sq_nonneg _)
  rw [cAp]; linarith

/-- `Σ_{b ∈ B} |S_bc|² ≤ ϖ_c` for `c ∉ B`. -/
private theorem fg_col_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) (B : Finset κ)
    (hB : c ∉ B) : ∑ b ∈ B, ‖S b c‖ ^ 2 ≤ cAp S c := by
  have h := Finset.add_sum_erase Finset.univ (fun b => ‖S b c‖ ^ 2) (Finset.mem_univ c)
  rw [fg_col_sq hS c] at h
  have h2 : ∑ b ∈ B, ‖S b c‖ ^ 2 ≤ ∑ b ∈ Finset.univ.erase c, ‖S b c‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_erase.mpr ⟨fun h => hB (h ▸ hb), Finset.mem_univ b⟩)
      (fun b _ _ => sq_nonneg _)
  rw [cAp]; linarith

private theorem fg_entry_le_one {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i l : κ) :
    ‖M i l‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => ‖M i j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ l)
  rw [fg_row_sq hM i] at h
  nlinarith [norm_nonneg (M i l)]

private theorem fg_cU_nonneg {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i j : κ) :
    0 ≤ cU M i j :=
  div_nonneg (sq_nonneg _) (mul_nonneg (fg_cAp_nonneg hM i) (fg_cAp_nonneg hM j))

private theorem fg_cH_mem {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i j : κ) :
    0 ≤ cH M i j ∧ cH M i j ≤ 1 := by
  have hu := fg_cU_nonneg hM i j
  exact ⟨div_nonneg hu (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

private theorem fg_vecYsq_nonneg (M : Matrix κ κ ℂ) (X : κ → F) (a c : κ) :
    0 ≤ vecYsq M X a c := by
  unfold vecYsq; positivity

omit [DecidableEq κ] in
/-- `‖Σ_l r_l X_l‖ ≤ Σ_l ‖X_l‖` for `|r_l| ≤ 1`. -/
private theorem fg_sum_smul_le (r : κ → ℝ) (hr : ∀ l, |r l| ≤ 1) (X : κ → F) :
    ‖∑ l, r l • X l‖ ≤ ∑ l, ‖X l‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hr l)

/-- `|Ŷ_ac|² ≤ 5(Σ_l ‖X_l‖)²` for a unitary matrix. -/
private theorem fg_vecYsq_le {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a c : κ) : vecYsq M X a c ≤ 5 * (∑ l, ‖X l‖) ^ 2 := by
  set K := ∑ l, ‖X l‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun l _ => norm_nonneg _
  have hent : ∀ l, ‖M a l * conj (M c l)‖ ≤ 1 := fun l => by
    rw [norm_mul, Complex.norm_conj]
    calc ‖M a l‖ * ‖M c l‖ ≤ 1 * 1 :=
          mul_le_mul (fg_entry_le_one hM a l) (fg_entry_le_one hM c l) (norm_nonneg _)
            zero_le_one
      _ = 1 := one_mul 1
  have h1 : ‖∑ l, (M a l * conj (M c l)).re • X l‖ ≤ K :=
    fg_sum_smul_le _ (fun l => (Complex.abs_re_le_norm _).trans (hent l)) X
  have h2 : ‖∑ l, (M a l * conj (M c l)).im • X l‖ ≤ K :=
    fg_sum_smul_le _ (fun l => (Complex.abs_im_le_norm _).trans (hent l)) X
  have h3 : ‖(if a = c then X a else 0)‖ ≤ K := by
    split_ifs
    · exact Finset.single_le_sum (f := fun l => ‖X l‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ a)
    · rw [norm_zero]; exact hK0
  have h4 : ‖(vecY M X a c).1‖ ≤ 2 * K := by
    simp only [vecY]
    exact (norm_sub_le _ _).trans (by linarith)
  have h5 : ‖(vecY M X a c).2‖ ≤ K := by
    simp only [vecY]; exact h2
  unfold vecYsq
  have := norm_nonneg (vecY M X a c).1
  have := norm_nonneg (vecY M X a c).2
  nlinarith

omit [Fintype κ] in
/-- At `‖z‖ = 1`, a row `i ≠ b` of the closed matrix in terms of `γ`: its entry at `b` vanishes,
and `S'_il = S_il + γ S_ib S_bl` elsewhere. -/
private theorem fg_row_gamma (S : Matrix κ κ ℂ) {b i : κ} (hi : i ≠ b) {z : ℂ} (hz : ‖z‖ = 1)
    (l : κ) : redheffer S b z i l =
      if l = b then 0 else S i l + closeGamma (S b b) z * S i b * S b l := by
  by_cases hl : l = b
  · subst hl
    simp [redheffer, hi, portTrans, Complex.normSq_eq_norm_sq, hz]
  · rw [redheffer_offLabel S b z hi hl]
    simp only [hl, ↓reduceIte]

/-- `ĥ_ac|Ŷ_ac|²` of the rows `a, c` of `S + γ S_{·b} S_{b·}` (column `b` removed) is a
measurable function of `γ`. -/
private theorem fg_D_meas (S : Matrix κ κ ℂ) (X : κ → F) (b a c : κ) :
    Measurable fun g : ℂ =>
      cH (fun i l => if l = b then (0 : ℂ) else S i l + g * S i b * S b l) a c *
        vecYsq (fun i l => if l = b then (0 : ℂ) else S i l + g * S i b * S b l) X a c := by
  have hent : ∀ i l, Continuous fun g : ℂ =>
      (if l = b then (0 : ℂ) else S i l + g * S i b * S b l) := by
    intro i l
    split_ifs <;> fun_prop
  have hY : Continuous fun g : ℂ =>
      vecYsq (fun i l => if l = b then (0 : ℂ) else S i l + g * S i b * S b l) X a c := by
    unfold vecYsq vecY
    fun_prop
  refine Measurable.mul ?_ hY.measurable
  unfold cH cU cAp
  fun_prop

end GenCopy

section GenMeasure

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
/-- The law `ν` of (37.3) [ph:shift] has finite total mass, at most `1`. -/
private theorem fg_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) ∧ (shiftLaw χ A b).real Set.univ ≤ 1 := by
  unfold shiftLaw
  simp only
  set μ := (ProbabilityTheory.cauchyMeasure 0 b).withDensity
    fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    exact ⟨inferInstance, by simp⟩
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      exact ⟨inferInstance, by simp⟩
    · have hfin : ((μ Set.univ)⁻¹ • μ) Set.univ = 1 := by
        simp only [smul_apply, smul_eq_mul]
        exact ENNReal.inv_mul_cancel h0 ht
      refine ⟨⟨by rw [hfin]; exact ENNReal.one_lt_top⟩, ?_⟩
      rw [Measure.real, hfin, ENNReal.toReal_one]

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
private theorem fg_gamma_meas (s : ℂ) (β : ℝ) :
    Measurable fun y : ℝ => closeGamma s (closePhase β y) := by
  unfold closeGamma closePhase
  fun_prop

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
/-- `‖γ(z)‖ ≤ 1/(1 − |s|)` on the unit circle. -/
private theorem fg_gamma_le {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma s z‖ ≤ 1 / (1 - ‖s‖) := by
  have h1 : 1 - ‖s‖ ≤ ‖1 - s * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (s * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le (by linarith) h1

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
/-- `‖U‖ ≤ 2` on the unit circle. -/
private theorem fg_U_le_two {s z : ℂ} (hs : ‖s‖ ≤ 1) (hz : ‖z‖ = 1) : ‖closeU s z‖ ≤ 2 := by
  rcases hs.lt_or_eq with hs | hs
  · rw [closeU, norm_mul, Complex.norm_real, closeAperture]
    have hg := fg_gamma_le hs hz
    have h0 : 0 ≤ 1 - ‖s‖ ^ 2 := by nlinarith [norm_nonneg s]
    rw [Real.norm_of_nonneg h0]
    calc (1 - ‖s‖ ^ 2) * ‖closeGamma s z‖ ≤ (1 - ‖s‖ ^ 2) * (1 / (1 - ‖s‖)) :=
          mul_le_mul_of_nonneg_left hg h0
      _ = 1 + ‖s‖ := by
          have : 1 - ‖s‖ ≠ 0 := by linarith
          field_simp; ring
      _ ≤ 2 := by linarith
  · rw [closeU, closeAperture, hs]; simp

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
/-- A continuous function of `γ(z(y))` is integrable under a finite law, `‖s‖ < 1`. -/
private theorem fg_gamma_int {s : ℂ} (hs : ‖s‖ < 1) {β : ℝ} (hβ : 0 < β)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : Continuous g) : Integrable (fun y => g (closeGamma s (closePhase β y))) ν := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 / (1 - ‖s‖))).exists_bound_of_continuousOn
      hg.continuousOn
  refine Integrable.of_bound (hg.comp_aestronglyMeasurable
      (fg_gamma_meas s β).aestronglyMeasurable) C (ae_of_all _ fun y => hC _ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact fg_gamma_le hs (norm_closePhase hβ y)

@[fun_prop]
private theorem fg_cont_cmul {k : ℂ → ℂ} {p : ℂ → F × F} (hk : Continuous k)
    (hp : Continuous p) : Continuous fun g => cmul (k g) (p g) := by
  unfold cmul
  fun_prop

@[fun_prop]
private theorem fg_cont_ip {p q : ℂ → F × F} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun g => signed_ip (p g) (q g) := by
  unfold signed_ip
  fun_prop

omit [InnerProductSpace ℝ F] in
@[fun_prop]
private theorem fg_cont_N {p : ℂ → F × F} (hp : Continuous p) :
    Continuous fun g => signed_N (p g) := by
  unfold signed_N
  fun_prop

/-- (41.26) [eq:SB20] in terms of `γ`. -/
private theorem fg_dT {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) {a b c : κ}
    (hab : a ≠ b) (hcb : c ≠ b) (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    vecY (redheffer S b z) X a c - vecY S X a c = signed_dT S X a b c (closeGamma (S b b) z) := by
  have hϖ : closeAperture (S b b) ≠ 0 := by
    rw [closeAperture]; nlinarith [norm_nonneg (S b b)]
  have hϖc : (closeAperture (S b b) : ℂ) ≠ 0 := by exact_mod_cast hϖ
  have h1 : closeU (S b b) z / (closeAperture (S b b) : ℂ) = closeGamma (S b b) z := by
    rw [closeU, mul_div_cancel_left₀ _ hϖc]
  have h2 : conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) =
      conj (closeGamma (S b b) z) := by
    rw [closeU, map_mul, Complex.conj_ofReal, mul_div_cancel_left₀ _ hϖc]
  have h3 : ‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 =
      ‖closeGamma (S b b) z‖ ^ 2 := by
    rw [closeU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hϖ)]
  rw [first_variation' hS X b hb hz hab hcb, h1, h2, h3]
  simp only [signed_dT]
  abel

omit [Fintype κ] in
private theorem fg_Pf (S : Matrix κ κ ℂ) {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (z : ℂ) :
    (cAp (redheffer S b z) a * cAp (redheffer S b z) c + ‖redheffer S b z a c‖ ^ 2) /
        (cAp S a * cAp S c) = signed_Pf S a b c (closeGamma (S b b) z) := by
  rw [cAp, cAp, redheffer_offLabel S b z hab hab, redheffer_offLabel S b z hcb hcb,
    redheffer_offLabel S b z hab hcb]
  rfl

/-- The integrand of (41.30) [eq:SB24] is a continuous function of `γ`. -/
private theorem fg_F_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (β : ℝ)
    {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hb : ‖S b b‖ < 1) (hβ : 0 < β) (t : ℝ) :
    signed_integrand S X β a b c t =
        signed_phi S X a b c (closeGamma (S b b) (closePhase β t)) := by
  have hz : ‖closePhase β t‖ ≤ 1 := (norm_closePhase hβ t).le
  simp only [signed_integrand, signed_phi]
  rw [fg_dT hS X hab hcb hb hz, fg_Pf S hab hcb]
  rfl

/-- The integrand of (41.28) [eq:SB22] is a continuous function of `γ`. -/
private theorem fg_Mix_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (β : ℝ)
    {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hb : ‖S b b‖ < 1) (hβ : 0 < β) (t : ℝ) :
    signed_mix S X β a b c t = signed_phiMix S X a b c (closeGamma (S b b) (closePhase β t)) := by
  have hz : ‖closePhase β t‖ ≤ 1 := (norm_closePhase hβ t).le
  simp only [signed_mix, signed_phiMix]
  rw [fg_dT hS X hab hcb hb hz]
  rfl

private theorem fg_Phi_cont (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) :
    Continuous (signed_phi S X a b c) := by
  have hc : Continuous fun g : ℂ => conj g := Complex.continuous_conj
  unfold signed_phi signed_dT signed_Pf
  simp only []
  fun_prop

private theorem fg_PhiM_cont (S : Matrix κ κ ℂ) (X : κ → F) (a b c : κ) :
    Continuous (signed_phiMix S X a b c) := by
  have hc : Continuous fun g : ℂ => conj g := Complex.continuous_conj
  unfold signed_phiMix signed_dT
  simp only []
  fun_prop

omit [Fintype κ] [DecidableEq κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
/-- The window `ℰ` of §41.2.3 is measurable. -/
private theorem fg_win_meas (S : Matrix κ κ ℂ) (β : ℝ) (a b c : κ) :
    MeasurableSet (signed_window S β a b c) := by
  unfold signed_window
  split_ifs
  · exact MeasurableSet.univ
  · refine measurableSet_le ?_ measurable_const
    simp only [closeU]
    exact (measurable_const.mul (fg_gamma_meas _ β)).norm

/-- Closing a decoupled label `b` (`|S_bb| = 1`, `S` unitary) leaves every other row
unchanged. -/
private theorem fg_close_decoupled {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hb : ‖S b b‖ = 1) (z : ℂ) {a : κ} (hab : a ≠ b) (l : κ) :
    redheffer S b z a l = S a l := by
  have hcol : S a b = 0 := by
    have h := fg_col_sq hS b
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
      (fun k _ _ => sq_nonneg ‖S k b‖)
    rw [Finset.sum_pair hab, h, hb] at h2
    have : ‖S a b‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  by_cases hl : l = b
  · subst hl
    simp [redheffer, hab, hcol]
  · rw [redheffer_offLabel S b z hab hl, hcol]
    ring

/-- The change `ĥ'_ac|Ŷ'_ac|² − ĥ_ac|Ŷ_ac|²` at the closure of `b` is integrable. -/
private theorem fg_D_int {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) {β : ℝ}
    (hβ : 0 < β) (ν : Measure ℝ) [IsFiniteMeasure ν] {a b c : κ}
    (hab : a ≠ b) (hcb : c ≠ b) :
    Integrable (fun t => cH (redheffer S b (closePhase β t)) a c *
        vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ν := by
  refine Integrable.sub ?_ (integrable_const _)
  have hz : ∀ t, ‖closePhase β t‖ = 1 := norm_closePhase hβ
  by_cases hb : ‖S b b‖ < 1
  · have hS' : ∀ t, redheffer S b (closePhase β t) ∈ unitaryGroup κ ℂ := fun t =>
      redheffer_mem_unitaryGroup' hS b (hz t).le (by
        intro h
        have h1 : ‖closePhase β t * S b b‖ < 1 := by rw [norm_mul, hz, one_mul]; exact hb
        rw [show closePhase β t * S b b = 1 by linear_combination -h, norm_one] at h1
        exact lt_irrefl _ h1)
    have hfun : (fun t => cH (redheffer S b (closePhase β t)) a c *
        vecYsq (redheffer S b (closePhase β t)) X a c) =
        (fun g : ℂ =>
          cH (fun i l => if l = b then (0 : ℂ) else S i l + g * S i b * S b l) a c *
            vecYsq (fun i l => if l = b then (0 : ℂ) else S i l + g * S i b * S b l) X a c) ∘
          fun t => closeGamma (S b b) (closePhase β t) := by
      funext t
      simp only [Function.comp, cH, cU, cAp, vecYsq, vecY, fg_row_gamma S hab (hz t),
        fg_row_gamma S hcb (hz t)]
    have hmeas : Measurable (fun t => cH (redheffer S b (closePhase β t)) a c *
        vecYsq (redheffer S b (closePhase β t)) X a c) := by
      rw [hfun]
      exact (fg_D_meas S X b a c).comp (fg_gamma_meas _ β)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (5 * (∑ l, ‖X l‖) ^ 2)
      (ae_of_all _ fun t => ?_)
    obtain ⟨h0, h1⟩ := fg_cH_mem (hS' t) a c
    have hY0 := fg_vecYsq_nonneg (redheffer S b (closePhase β t)) X a c
    have hY1 := fg_vecYsq_le (hS' t) X a c
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hY0)]
    nlinarith
  · have hb1 : ‖S b b‖ = 1 := by
      have h := fg_cAp_nonneg hS b
      rw [cAp] at h
      exact le_antisymm (by nlinarith [norm_nonneg (S b b)]) (not_lt.1 hb)
    have hfun : (fun t => cH (redheffer S b (closePhase β t)) a c *
        vecYsq (redheffer S b (closePhase β t)) X a c) = fun _ => cH S a c * vecYsq S X a c := by
      funext t
      simp only [cH, cU, cAp, vecYsq, vecY, fg_close_decoupled hS hb1 _ hab,
        fg_close_decoupled hS hb1 _ hcb]
    rw [hfun]
    exact integrable_const _

end GenMeasure

section GenPoint

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The quantities of (41.27) [eq:SB21] and (41.29) [eq:SB23] at one phase `‖z‖ = 1` of a
triple with `ϖ_a, ϖ_c > 0` and `‖Ŝ_bb‖ < 1`: with `A = Ŝ_ac/√(ϖ_aϖ_c)`, `Φ = UF` and
`μ' = ϖ'_aϖ'_c/(ϖ_aϖ_c)`: `μ' ≥ 0`, `|A|² = û_ac`, `|Φ|² = |U|²uv`, `P' = μ' + |A + Φ|²` and
`ĥ'_ac = |A + Φ|²/P'`. -/
private theorem fg_pt {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a b c : κ} (hab : a ≠ b)
    (hcb : c ≠ b) (hac : a ≠ c) (hpa : 0 < cAp S a) (hpc : 0 < cAp S c) (hb : ‖S b b‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    let S' := redheffer S b z
    let den : ℂ := (Real.sqrt (cAp S a * cAp S c) : ℂ)
    let Ac := S a c / den
    let Φ := closeU (S b b) z * (S a b * S b c / ((cAp S b : ℂ) * den))
    let μ' := cAp S' a * cAp S' c / (cAp S a * cAp S c)
    0 ≤ μ' ∧ ‖Ac‖ ^ 2 = cU S a c ∧
      ‖Φ‖ ^ 2 = ‖closeU (S b b) z‖ ^ 2 * (cU S a b * cU S b c) ∧
      (cAp S' a * cAp S' c + ‖S' a c‖ ^ 2) / (cAp S a * cAp S c) = μ' + ‖Ac + Φ‖ ^ 2 ∧
      cH S' a c = ‖Ac + Φ‖ ^ 2 / (μ' + ‖Ac + Φ‖ ^ 2) := by
  intro S' den Ac Φ μ'
  have hm : 0 < cAp S a * cAp S c := mul_pos hpa hpc
  have hpb : 0 < cAp S b := by rw [cAp]; nlinarith [norm_nonneg (S b b)]
  have hd : 1 - z * S b b ≠ 0 := by
    intro h
    have h1 : ‖z * S b b‖ < 1 := by rw [norm_mul, hz, one_mul]; exact hb
    rw [show z * S b b = 1 by linear_combination -h, norm_one] at h1
    exact lt_irrefl _ h1
  have hSu : S' ∈ unitaryGroup κ ℂ := redheffer_mem_unitaryGroup' hS b hz.le hd
  have hden : den ≠ 0 := by
    simp only [den, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hm).ne'
  have hdenn : ‖den‖ ^ 2 = cAp S a * cAp S c := by
    simp only [den]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hm.le]
  have hpbc : (cAp S b : ℂ) ≠ 0 := by exact_mod_cast hpb.ne'
  have hAc : ‖Ac‖ ^ 2 = cU S a c := by
    simp only [Ac]
    rw [norm_div, div_pow, hdenn, cU]
  have hΦ : ‖Φ‖ ^ 2 = ‖closeU (S b b) z‖ ^ 2 * (cU S a b * cU S b c) := by
    simp only [Φ]
    rw [norm_mul, mul_pow, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpb.le, div_pow, mul_pow, mul_pow, hdenn, cU, cU]
    congr 1
    field_simp
  have hA' : Ac + Φ = S' a c / den := by
    simp only [Ac, Φ, S']
    rw [redheffer_offLabel S b z hab hcb, closeU]
    have : (closeAperture (S b b) : ℂ) = (cAp S b : ℂ) := rfl
    rw [this]
    field_simp
  have hAn : ‖Ac + Φ‖ ^ 2 = ‖S' a c‖ ^ 2 / (cAp S a * cAp S c) := by
    rw [hA', norm_div, div_pow, hdenn]
  refine ⟨div_nonneg (mul_nonneg (fg_cAp_nonneg hSu a) (fg_cAp_nonneg hSu c)) hm.le, hAc, hΦ,
    ?_, ?_⟩
  · rw [hAn, add_div]
  · exact signed_h_eq hS hab hcb hac hpa hpc hb hz

/-- The pointwise bounds of §41.2.4 at one phase of a triple with `ϖ_a, ϖ_c > 0` and
`‖Ŝ_bb‖ < 1`, from (41.29) [eq:SB23]: the change of `ĥ_ac|Ŷ_ac|²` is at least the first line of
(41.29); on `|U|w ≤ 5`, given (41.27) [eq:SB21] there, it is at least that line plus
`|U|²uv|Y|²/(2C_aP) − (2/C_a)(41.28)-integrand − 2C_a h|Y|²|U|²w²`, and the new term
`ĥ'|Ŷ'|²` is at least `|U|²uv|Y|²/(16C_aP) − h|Y|²/(4C_a) − (41.28)-integrand/(4C_a)`. -/
private theorem fg_pt_bounds {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {β : ℝ} (hβ : 0 < β) {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (hpa : 0 < cAp S a) (hpc : 0 < cAp S c) (hb : ‖S b b‖ < 1) {Ca : ℝ} (hCa : 0 < Ca) (t : ℝ)
    (hAp : ‖closeU (S b b) (closePhase β t)‖ * (cU S a b + cU S b c) ≤ 5 →
      |(cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
          ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) - (1 + cU S a c)| ≤
        Ca * Real.sqrt (1 + cU S a c) * ‖closeU (S b b) (closePhase β t)‖ *
          (cU S a b + cU S b c) ∧
      (cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
          ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) ≤
        Ca * (1 + cU S a c)) :
    signed_integrand S X β a b c t ≤
        cH (redheffer S b (closePhase β t)) a c * vecYsq (redheffer S b (closePhase β t)) X a c -
          cH S a c * vecYsq S X a c ∧
      (‖closeU (S b b) (closePhase β t)‖ * (cU S a b + cU S b c) ≤ 5 →
        signed_integrand S X β a b c t +
            (‖closeU (S b b) (closePhase β t)‖ ^ 2 * (cU S a b * cU S b c) * vecYsq S X a c /
                (2 * Ca * (1 + cU S a c)) -
              2 / Ca * signed_mix S X β a b c t -
              2 * Ca * (cH S a c * vecYsq S X a c) *
                (‖closeU (S b b) (closePhase β t)‖ * (cU S a b + cU S b c)) ^ 2) ≤
          cH (redheffer S b (closePhase β t)) a c *
              vecYsq (redheffer S b (closePhase β t)) X a c -
            cH S a c * vecYsq S X a c) ∧
      (‖closeU (S b b) (closePhase β t)‖ * (cU S a b + cU S b c) ≤ 5 →
        ‖closeU (S b b) (closePhase β t)‖ ^ 2 * (cU S a b * cU S b c) * vecYsq S X a c /
              (16 * Ca * (1 + cU S a c)) -
            cH S a c * vecYsq S X a c / (4 * Ca) - signed_mix S X β a b c t / (4 * Ca) ≤
          cH (redheffer S b (closePhase β t)) a c *
            vecYsq (redheffer S b (closePhase β t)) X a c) := by
  have hz : ‖closePhase β t‖ = 1 := norm_closePhase hβ t
  have hpt := fg_pt hS hab hcb hac hpa hpc hb hz
  simp only [] at hpt
  obtain ⟨hμ, hAc, hΦ, hP', hcH'⟩ := hpt
  simp only [signed_integrand, signed_mix]
  set z := closePhase β t with hzdef
  set S' := redheffer S b z with hS'
  set den : ℂ := (Real.sqrt (cAp S a * cAp S c) : ℂ) with hden
  set Ac := S a c / den with hAcdef
  set U := closeU (S b b) z with hU
  set Φ := U * (S a b * S b c / ((cAp S b : ℂ) * den)) with hΦdef
  set μ' := cAp S' a * cAp S' c / (cAp S a * cAp S c) with hμdef
  set T₀ := vecY S X a c with hT₀
  set ΔT := vecY S' X a c - T₀ with hΔT
  set P := 1 + cU S a c with hPdef
  set w := cU S a b + cU S b c with hw
  set uv := cU S a b * cU S b c with huv
  have huv0 : 0 ≤ uv := mul_nonneg (fg_cU_nonneg hS a b) (fg_cU_nonneg hS b c)
  have hP1 : 1 ≤ P := by have := fg_cU_nonneg hS a c; rw [hPdef]; linarith
  have hP0 : 0 < P := by linarith
  have hid := signed_identity Ac Φ hP0 hμ T₀ ΔT
  simp only [] at hid
  rw [hP'] at hAp ⊢
  have hTT : vecY S' X a c = T₀ + ΔT := by rw [hΔT]; abel
  have hcH : cH S a c = ‖Ac‖ ^ 2 / P := by rw [hAc]; rfl
  have hY : vecYsq S X a c = signed_N T₀ := rfl
  have hY' : vecYsq S' X a c = signed_N (T₀ + ΔT) := by rw [← hTT]; rfl
  set Q := cmul (Ac + Φ) (T₀ + ΔT) - cmul ((μ' + ‖Ac + Φ‖ ^ 2 : ℝ) : ℂ) (cmul (Ac / (P : ℂ)) T₀)
    with hQ
  have hQ0 : 0 ≤ signed_N Q / (μ' + ‖Ac + Φ‖ ^ 2) :=
    div_nonneg (fg_N_nonneg _) (by positivity)
  -- the change of `ĥ|Ŷ|²` as the first line plus the square
  have hD : cH S' a c * vecYsq S' X a c - cH S a c * vecYsq S X a c =
      2 * (inner ℝ (cmul (Ac / (P : ℂ)) T₀).1 (cmul Ac ΔT + cmul Φ T₀ + cmul Φ ΔT).1 +
        inner ℝ (cmul (Ac / (P : ℂ)) T₀).2 (cmul Ac ΔT + cmul Φ T₀ + cmul Φ ΔT).2) -
        (‖(cmul (Ac / (P : ℂ)) T₀).1‖ ^ 2 + ‖(cmul (Ac / (P : ℂ)) T₀).2‖ ^ 2) *
          (μ' + ‖Ac + Φ‖ ^ 2 - P) + signed_N Q / (μ' + ‖Ac + Φ‖ ^ 2) := by
    rw [hcH', hcH, hY', hY]
    exact hid
  -- the integrand of (41.28)
  have hmix : Real.sqrt (cH S a c * vecYsq S X a c) * ‖U‖ * Real.sqrt uv *
        Real.sqrt (‖ΔT.1‖ ^ 2 + ‖ΔT.2‖ ^ 2) + ‖U‖ ^ 2 * uv * (‖ΔT.1‖ ^ 2 + ‖ΔT.2‖ ^ 2) =
      Real.sqrt (‖Ac‖ ^ 2 / P * signed_N T₀) * ‖Φ‖ * Real.sqrt (signed_N ΔT) +
        ‖Φ‖ ^ 2 * signed_N ΔT := by
    have hΦn : ‖Φ‖ = ‖U‖ * Real.sqrt uv := by
      rw [← Real.sqrt_sq (norm_nonneg Φ), hΦ, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
    rw [hΦn, ← hcH, ← hY, mul_pow, Real.sq_sqrt huv0]
    simp only [signed_N]
    ring
  refine ⟨by rw [hD]; linarith, fun h5 => ?_, fun h5 => ?_⟩
  · obtain ⟨hdP, hP'le⟩ := hAp h5
    have hA := fg_caseA_pt Ac Φ hP1 hμ hCa T₀ ΔT hP'le
      (x := ‖U‖ * w) (by rw [← mul_assoc]; exact hdP)
    rw [hD, hmix, hcH, hY, ← hΦ]
    rw [← hQ] at hA
    linarith
  · obtain ⟨-, hP'le⟩ := hAp h5
    have hB := fg_caseB_pt Ac Φ hP1 hμ hCa T₀ ΔT hP'le
    rw [hcH', hY', hmix, hY, hcH, ← hΦ]
    have hm1 : 0 ≤ Real.sqrt (‖Ac‖ ^ 2 / P * signed_N T₀) * ‖Φ‖ * Real.sqrt (signed_N ΔT) := by
      positivity
    have hdiv : ‖Φ‖ ^ 2 * signed_N ΔT / (4 * Ca) ≤
        (Real.sqrt (‖Ac‖ ^ 2 / P * signed_N T₀) * ‖Φ‖ * Real.sqrt (signed_N ΔT) +
          ‖Φ‖ ^ 2 * signed_N ΔT) / (4 * Ca) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

end GenPoint

section GenTriple

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- At `ϖ_a ϖ_c = 0` the integrand of (41.30) [eq:SB24] vanishes. -/
private theorem fg_F_zero_ac (S : Matrix κ κ ℂ) (X : κ → F) (β : ℝ) {a b c : κ}
    (h : cAp S a * cAp S c = 0) (t : ℝ) : signed_integrand S X β a b c t = 0 := by
  simp only [signed_integrand, h, Real.sqrt_zero, Complex.ofReal_zero, div_zero, zero_div]
  simp [cmul]

/-- At `|Ŝ_bb| = 1` and `ϖ_a ϖ_c ≠ 0` the integrand of (41.30) [eq:SB24] vanishes. -/
private theorem fg_F_zero_b {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (β : ℝ)
    {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) (hm : cAp S a * cAp S c ≠ 0) (hb1 : ‖S b b‖ = 1)
    (t : ℝ) : signed_integrand S X β a b c t = 0 := by
  set z := closePhase β t
  have hrow := fun k (hk : k ≠ b) l => fg_close_decoupled hS hb1 z hk l
  have hU : closeU (S b b) z = 0 := by
    rw [closeU, closeAperture, hb1]; simp
  have hY : vecY (redheffer S b z) X a c = vecY S X a c := by
    simp only [vecY, hrow a hab, hrow c hcb]
  have hPa : cAp (redheffer S b z) a = cAp S a := by simp only [cAp, hrow a hab]
  have hPc : cAp (redheffer S b z) c = cAp S c := by simp only [cAp, hrow c hcb]
  have hac' : redheffer S b z a c = S a c := hrow a hab c
  have hPP : (cAp (redheffer S b z) a * cAp (redheffer S b z) c + ‖redheffer S b z a c‖ ^ 2) /
      (cAp S a * cAp S c) - (1 + cU S a c) = 0 := by
    rw [hPa, hPc, hac', cU, add_div, div_self hm]
    ring
  simp only [signed_integrand]
  rw [hY, hU, hPP, sub_self]
  simp [cmul]

private theorem fg_alg2 {Ca : ℝ} (hCa : Ca ≠ 0) (Ct x y : ℝ) :
    x * (1 + 1 / (4 * Ca)) * (264 * Ct * y) = (264 * Ct + 66 * Ct / Ca) * (x * y) := by
  field_simp
  ring

private theorem fg_alg3 {Ca : ℝ} (hCa : Ca ≠ 0) (m : ℝ) : 2 / Ca * m = 8 * (m / (4 * Ca)) := by
  field_simp
  ring

set_option maxHeartbeats 1000000 in
-- the three cases of one closing triple, each with several integral bounds
open Classical in
/-- One closing triple `(a, b, c)` of §41.2.4: the expected change of `ĥ_ac|Ŷ_ac|²` is at least
the first line of (41.29) [eq:SB23] on `ℰ`, plus the gain `c_g ϖ_b uv/(1 + w)|Ŷ_ac|²/P` when the
triple is retained, minus the (41.28) [eq:SB22] integrand on a window `I ⊆ {|U| ≤ 5/(1 + w)}`
and `K h|Ŷ_ac|² ϖ_b w`; given (41.27) [eq:SB21], `𝖤|U|² ≤ 2C_wϖ` from (41.19) [eq:SB14], the
tail (41.18) [eq:SB13] at `R/8`, and at retained triples `𝖤|U|² ≥ ϖ/2` (`w ≤ 1/32`) or the arc
of (41.21) [eq:SB16] (`w > 1/32`). -/
private theorem fg_triple {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) {β : ℝ}
    (hβ : 0 < β) (ν : Measure ℝ) [IsFiniteMeasure ν] {Ca Cw Ct : ℝ} (hCa : 0 < Ca)
    (hCw : 0 ≤ Cw) (hCt : 0 ≤ Ct) {a b c : κ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hAp : 0 < cAp S a → 0 < cAp S c → ‖S b b‖ < 1 → ∀ t : ℝ,
      ‖closeU (S b b) (closePhase β t)‖ * (cU S a b + cU S b c) ≤ 5 →
      |(cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
          ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) - (1 + cU S a c)| ≤
        Ca * Real.sqrt (1 + cU S a c) * ‖closeU (S b b) (closePhase β t)‖ *
          (cU S a b + cU S b c) ∧
      (cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
          ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) ≤
        Ca * (1 + cU S a c))
    (hW : ‖S b b‖ < 1 → ∫ t, ‖closeU (S b b) (closePhase β t)‖ ^ 2 ∂ν ≤ 2 * Cw * cAp S b)
    (hT : ‖S b b‖ < 1 →
      ν.real {t | 1 / (8 * (1 + cU S a b + cU S b c)) < ‖closeU (S b b) (closePhase β t)‖} ≤
        Ct * cAp S b / (1 / (8 * (1 + cU S a b + cU S b c))))
    (keep : Prop)
    (hlow : keep → ‖S b b‖ < 1 → cU S a b + cU S b c ≤ 1 / 32 →
      cAp S b / 2 ≤ ∫ t, ‖closeU (S b b) (closePhase β t)‖ ^ 2 ∂ν)
    (hlink : keep → ‖S b b‖ < 1 → 1 / 32 < cU S a b + cU S b c → ∃ I : Set ℝ, MeasurableSet I ∧
      (∀ t ∈ I, 1 / (1 + cU S a b + cU S b c) / 4 ≤ ‖closeU (S b b) (closePhase β t)‖ ∧
        ‖closeU (S b b) (closePhase β t)‖ ≤ 5 * (1 / (1 + cU S a b + cU S b c))) ∧
      cAp S b / (100 * Real.pi * (1 / (1 + cU S a b + cU S b c))) ≤ ν.real I) :
    ∃ I : Set ℝ, MeasurableSet I ∧
      I ⊆ {t | ‖closeU (S b b) (closePhase β t)‖ ≤ 5 / (1 + cU S a b + cU S b c)} ∧
      ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν +
          (if keep then 1 / (25600 * Real.pi * Ca) * (cAp S b *
            (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c /
              (1 + cU S a c)) else 0) -
          2 / Ca * ∫ t in I, signed_mix S X β a b c t ∂ν -
          (Ca * Cw + 264 * Ct + 66 * Ct / Ca) *
            (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))) ≤
        ∫ t, (cH (redheffer S b (closePhase β t)) a c *
          vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν := by
  have hcb : c ≠ b := Ne.symm hbc
  have hπ := Real.pi_pos
  have hz : ∀ t, ‖closePhase β t‖ = 1 := norm_closePhase hβ
  have hDint := fg_D_int hS X hβ ν hab hcb
  have hw0 : 0 ≤ cU S a b + cU S b c := add_nonneg (fg_cU_nonneg hS a b) (fg_cU_nonneg hS b c)
  have hh0 : 0 ≤ cH S a c := (fg_cH_mem hS a c).1
  have hY0 : 0 ≤ vecYsq S X a c := fg_vecYsq_nonneg S X a c
  have hϖb0 : 0 ≤ cAp S b := fg_cAp_nonneg hS b
  have hK₂ : 0 ≤ Ca * Cw + 264 * Ct + 66 * Ct / Ca := by positivity
  have hcost0 : 0 ≤ (Ca * Cw + 264 * Ct + 66 * Ct / Ca) *
      (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))) := by positivity
  have hcg : 0 < 1 / (25600 * Real.pi * Ca) := by positivity
  -- the decoupled closing label
  by_cases hb : ‖S b b‖ < 1
  swap
  · have hb1 : ‖S b b‖ = 1 := by
      have h := fg_cAp_nonneg hS b
      rw [cAp] at h
      exact le_antisymm (by nlinarith [norm_nonneg (S b b)]) (not_lt.1 hb)
    have hϖb : cAp S b = 0 := by rw [cAp, hb1]; norm_num
    refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, ?_⟩
    have hF : ∀ t, signed_integrand S X β a b c t = 0 := fun t => by
      by_cases hm : cAp S a * cAp S c = 0
      · exact fg_F_zero_ac S X β hm t
      · exact fg_F_zero_b hS X β hab hcb hm hb1 t
    have hD0 : (fun t => cH (redheffer S b (closePhase β t)) a c *
        vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) =
        fun _ => (0 : ℝ) := by
      funext t
      simp only [cH, cU, cAp, vecYsq, vecY, fg_close_decoupled hS hb1 _ hab,
        fg_close_decoupled hS hb1 _ hcb, sub_self]
    rw [hD0]
    simp only [hF, integral_zero, hϖb, zero_mul, mul_zero, Measure.restrict_empty, sub_zero,
      zero_add, zero_div]
    split_ifs <;> simp
  -- degenerate end labels
  by_cases hm : cAp S a * cAp S c = 0
  · refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, ?_⟩
    have hF : ∀ t, signed_integrand S X β a b c t = 0 := fun t => fg_F_zero_ac S X β hm t
    have hU0 : cU S a c = 0 := by simp only [cU, hm, div_zero]
    have hH0 : cH S a c = 0 := by simp only [cH, hU0, zero_div]
    have huv : cU S a b * cU S b c = 0 := by
      rcases mul_eq_zero.1 hm with h | h
      · simp only [cU, h, zero_mul, div_zero, zero_mul]
      · simp only [cU, h, mul_zero, div_zero]
    have hint : 0 ≤ ∫ t, (cH (redheffer S b (closePhase β t)) a c *
        vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν := by
      refine integral_nonneg fun t => ?_
      have hd : 1 - closePhase β t * S b b ≠ 0 := by
        intro h
        have h1 : ‖closePhase β t * S b b‖ < 1 := by rw [norm_mul, hz, one_mul]; exact hb
        rw [show closePhase β t * S b b = 1 by linear_combination -h, norm_one] at h1
        exact lt_irrefl _ h1
      have hSu := redheffer_mem_unitaryGroup' hS b (hz t).le hd
      simp only [hH0, zero_mul, sub_zero]
      exact mul_nonneg (fg_cH_mem hSu a c).1 (fg_vecYsq_nonneg _ X a c)
    refine le_trans ?_ hint
    simp only [hF, integral_zero, hH0, huv, zero_mul, mul_zero, zero_div, Measure.restrict_empty,
      sub_zero, zero_add]
    split_ifs <;> simp
  -- the nondegenerate triple
  have hpa : 0 < cAp S a := lt_of_le_of_ne (fg_cAp_nonneg hS a)
    (fun h => hm (by rw [← h, zero_mul]))
  have hpc : 0 < cAp S c := lt_of_le_of_ne (fg_cAp_nonneg hS c)
    (fun h => hm (by rw [← h, mul_zero]))
  have hbd := fun t => fg_pt_bounds hS X hβ hab hcb hac hpa hpc hb hCa t (hAp hpa hpc hb t)
  set U : ℝ → ℂ := fun t => closeU (S b b) (closePhase β t) with hUdef
  set Wd := 1 + cU S a b + cU S b c with hWd
  set w := cU S a b + cU S b c with hw
  have hWw : Wd = 1 + w := by rw [hWd, hw]; ring
  set uv := cU S a b * cU S b c with huv
  set h := cH S a c with hh
  set Y := vecYsq S X a c with hY
  set P := 1 + cU S a c with hP
  set ϖ := cAp S b with hϖ
  set D : ℝ → ℝ := fun t => cH (redheffer S b (closePhase β t)) a c *
    vecYsq (redheffer S b (closePhase β t)) X a c - h * Y with hDdef
  set mix : ℝ → ℝ := fun t => signed_mix S X β a b c t with hmixdef
  set G := (if keep then 1 / (25600 * Real.pi * Ca) * (ϖ * (uv / Wd) * Y / P) else 0)
    with hG
  set K₂ := Ca * Cw + 264 * Ct + 66 * Ct / Ca with hK₂def
  have huv0 : 0 ≤ uv := mul_nonneg (fg_cU_nonneg hS a b) (fg_cU_nonneg hS b c)
  have hP1 : 1 ≤ P := by have := fg_cU_nonneg hS a c; rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  have hw1 : 0 < Wd := by rw [hWw]; linarith
  have hU2 : ∀ t, ‖U t‖ ≤ 2 := fun t => fg_U_le_two hb.le (hz t)
  have hUi : Integrable (fun t => ‖U t‖ ^ 2) ν :=
    fg_gamma_int hb hβ ν (g := fun g : ℂ => ‖(closeAperture (S b b) : ℂ) * g‖ ^ 2) (by fun_prop)
  have hmixi : Integrable mix ν := by
    have e : mix = fun t => signed_phiMix S X a b c (closeGamma (S b b) (closePhase β t)) :=
      funext fun t => fg_Mix_eq hS X β hab hcb hb hβ t
    rw [e]
    exact fg_gamma_int hb hβ ν (fg_PhiM_cont S X a b c)
  have hFi : Integrable (fun t => signed_integrand S X β a b c t) ν := by
    have e : (fun t => signed_integrand S X β a b c t) =
        fun t => signed_phi S X a b c (closeGamma (S b b) (closePhase β t)) :=
      funext fun t => fg_F_eq hS X β hab hcb hb hβ t
    rw [e]
    exact fg_gamma_int hb hβ ν (fg_Phi_cont S X a b c)
  have hCa' : Ca ≠ 0 := hCa.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have hW' : Wd ≠ 0 := hw1.ne'
  have hhY : 0 ≤ h * Y := mul_nonneg hh0 hY0
  have hhYw : 0 ≤ h * Y * (ϖ * w) := mul_nonneg hhY (mul_nonneg hϖb0 hw0)
  have huvY : 0 ≤ uv * Y := mul_nonneg huv0 hY0
  have hmix0 : ∀ t, 0 ≤ mix t := fun t => by
    simp only [hmixdef, signed_mix]
    have := fg_cU_nonneg hS a b; have := fg_cU_nonneg hS b c
    positivity
  have hD1 : ∀ t, signed_integrand S X β a b c t ≤ D t := fun t => (hbd t).1
  have hSu : ∀ t, redheffer S b (closePhase β t) ∈ unitaryGroup κ ℂ := fun t =>
    redheffer_mem_unitaryGroup' hS b (hz t).le (by
      intro h'
      have h1 : ‖closePhase β t * S b b‖ < 1 := by rw [norm_mul, hz, one_mul]; exact hb
      rw [show closePhase β t * S b b = 1 by linear_combination -h', norm_one] at h1
      exact lt_irrefl _ h1)
  have hnew0 : ∀ t, 0 ≤ cH (redheffer S b (closePhase β t)) a c *
      vecYsq (redheffer S b (closePhase β t)) X a c := fun t =>
    mul_nonneg (fg_cH_mem (hSu t) a c).1 (fg_vecYsq_nonneg _ X a c)
  by_cases hsmall : w ≤ 1 / 32
  · -- `ℰ` is the whole line
    have hE : signed_window S β a b c = Set.univ := by
      simp only [signed_window, ← hw, hsmall, ↓reduceIte]
    refine ⟨Set.univ, MeasurableSet.univ, fun t _ => ?_, ?_⟩
    · change ‖U t‖ ≤ 5 / Wd
      rw [le_div_iff₀ hw1, hWw]
      nlinarith [hU2 t, norm_nonneg (U t)]
    rw [hE, Measure.restrict_univ]
    have hUw : ∀ t, ‖U t‖ * w ≤ 5 := fun t => by
      nlinarith [hU2 t, norm_nonneg (U t)]
    set k1 := uv * Y / (2 * Ca * P) with hk1
    set k2 := 2 * Ca * (h * Y) * w ^ 2 with hk2
    have hpt : ∀ t, signed_integrand S X β a b c t + (‖U t‖ ^ 2 * (k1 - k2) - 2 / Ca * mix t) ≤
        D t := fun t => by
      have := (hbd t).2.1 (hUw t)
      have e : ‖U t‖ ^ 2 * (k1 - k2) - 2 / Ca * mix t =
          ‖U t‖ ^ 2 * (cU S a b * cU S b c) * vecYsq S X a c / (2 * Ca * (1 + cU S a c)) -
            2 / Ca * signed_mix S X β a b c t -
            2 * Ca * (cH S a c * vecYsq S X a c) * (‖U t‖ * (cU S a b + cU S b c)) ^ 2 := by
        simp only [hk1, hk2, hmixdef]
        ring
      rw [e]
      exact this
    have hLi : Integrable (fun t => ‖U t‖ ^ 2 * (k1 - k2) - 2 / Ca * mix t) ν :=
      (hUi.mul_const _).sub (hmixi.const_mul _)
    have hmono : ∫ t, (signed_integrand S X β a b c t +
        (‖U t‖ ^ 2 * (k1 - k2) - 2 / Ca * mix t)) ∂ν ≤ ∫ t, D t ∂ν :=
      integral_mono (hFi.add hLi) hDint hpt
    have hval : ∫ t, (signed_integrand S X β a b c t +
        (‖U t‖ ^ 2 * (k1 - k2) - 2 / Ca * mix t)) ∂ν =
        (∫ t, signed_integrand S X β a b c t ∂ν) +
          ((∫ t, ‖U t‖ ^ 2 ∂ν) * (k1 - k2) - 2 / Ca * ∫ t, mix t ∂ν) := by
      rw [integral_add hFi hLi, integral_sub (hUi.mul_const _) (hmixi.const_mul _),
        integral_mul_const, integral_const_mul]
    rw [hval] at hmono
    set E := ∫ t, ‖U t‖ ^ 2 ∂ν with hEdef
    have hE0 : 0 ≤ E := integral_nonneg fun t => sq_nonneg _
    have hE2 : E ≤ 2 * Cw * ϖ := hW hb
    have hk1' : 0 ≤ k1 := div_nonneg huvY (mul_pos (mul_pos two_pos hCa) hP0).le
    -- the gain
    have hgain : G ≤ E * k1 := by
      rw [hG]
      split_ifs with hk
      · have hlo := hlow hk hb hsmall
        have h2 : 1 / (25600 * Real.pi * Ca) * (ϖ * (uv / Wd) * Y / P) ≤
            1 / (4 * Ca) * (ϖ * uv * Y / P) := by
          have h3 : 1 / (25600 * Real.pi * Ca) ≤ 1 / (4 * Ca) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_gt_three])
          have h1 : uv / Wd ≤ uv := div_le_self huv0 (by rw [hWw]; linarith)
          have h4 : ϖ * (uv / Wd) * Y / P ≤ ϖ * uv * Y / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 hϖb0) hY0) hP0.le
          calc 1 / (25600 * Real.pi * Ca) * (ϖ * (uv / Wd) * Y / P) ≤
              1 / (4 * Ca) * (ϖ * (uv / Wd) * Y / P) :=
                mul_le_mul_of_nonneg_right h3 (div_nonneg (mul_nonneg (mul_nonneg hϖb0
                  (div_nonneg huv0 hw1.le)) hY0) hP0.le)
            _ ≤ 1 / (4 * Ca) * (ϖ * uv * Y / P) := mul_le_mul_of_nonneg_left h4 (by positivity)
        have e : 1 / (4 * Ca) * (ϖ * uv * Y / P) = ϖ / 2 * k1 := by
          rw [hk1]; field_simp; ring
        rw [e] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hlo hk1')
      · positivity
    -- the cost of `ΔP`
    have hcost : E * k2 ≤ K₂ * (h * Y * (ϖ * w)) := by
      have hk2' : 0 ≤ k2 := mul_nonneg (mul_nonneg (by linarith) hhY) (sq_nonneg w)
      have h1 : E * k2 ≤ 2 * Cw * ϖ * k2 := mul_le_mul_of_nonneg_right hE2 hk2'
      have h2 : 2 * Cw * ϖ * k2 ≤ Ca * Cw * (h * Y * (ϖ * w)) := by
        rw [hk2]
        have hw2 : w ^ 2 ≤ w / 32 := by nlinarith
        have h5 : 0 ≤ Ca * Cw * h * Y * ϖ :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCa.le hCw) hh0) hY0) hϖb0
        have := mul_le_mul_of_nonneg_left hw2 h5
        have e1 : 2 * Cw * ϖ * (2 * Ca * (h * Y) * w ^ 2) = 4 * (Ca * Cw * h * Y * ϖ * w ^ 2) := by
          ring
        have e2 : Ca * Cw * (h * Y * (ϖ * w)) = 32 * (Ca * Cw * h * Y * ϖ * (w / 32)) := by ring
        rw [e1, e2]
        have h6 : 0 ≤ Ca * Cw * h * Y * ϖ * w ^ 2 := mul_nonneg h5 (sq_nonneg w)
        linarith
      have h3 : Ca * Cw * (h * Y * (ϖ * w)) ≤ K₂ * (h * Y * (ϖ * w)) := by
        apply mul_le_mul_of_nonneg_right _ hhYw
        rw [hK₂def]
        have : 0 ≤ 264 * Ct + 66 * Ct / Ca := by positivity
        linarith
      linarith
    have hfin : (∫ t, signed_integrand S X β a b c t ∂ν) + G - 2 / Ca * ∫ t, mix t ∂ν -
        K₂ * (h * Y * (ϖ * w)) ≤
        (∫ t, signed_integrand S X β a b c t ∂ν) + (E * (k1 - k2) - 2 / Ca * ∫ t, mix t ∂ν) := by
      have e : E * (k1 - k2) = E * k1 - E * k2 := by ring
      rw [e]
      linarith
    exact hfin.trans hmono
  · -- `w > 1/32`: the arc of (41.21)
    have hbig : 1 / 32 < w := lt_of_not_ge hsmall
    set R := 1 / Wd with hR
    have hR0 : 0 < R := one_div_pos.2 hw1
    have h8 : 1 / (8 * Wd) = R / 8 := by rw [hR, div_div, mul_comm]
    have hE : signed_window S β a b c = {t | ‖U t‖ ≤ R / 8} := by
      simp only [signed_window, ← hw, hsmall, ↓reduceIte, ← hWd, h8]
      rfl
    have hEm : MeasurableSet {t | ‖U t‖ ≤ R / 8} := by
      rw [← hE]; exact fg_win_meas S β a b c
    have hEc : {t | ‖U t‖ ≤ R / 8}ᶜ = {t | 1 / (8 * Wd) < ‖U t‖} := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, h8]
    -- the tail
    have hTail : ν.real {t | ‖U t‖ ≤ R / 8}ᶜ ≤ 264 * Ct * (ϖ * w) := by
      rw [hEc]
      refine (hT hb).trans ?_
      rw [div_div_eq_mul_div, div_one]
      have h9 : 8 * Wd ≤ 264 * w := by rw [hWw]; linarith
      have := mul_le_mul_of_nonneg_left h9 (mul_nonneg hCt hϖb0)
      have e : 264 * Ct * (ϖ * w) = Ct * ϖ * (264 * w) := by ring
      rw [e]
      exact this
    -- the arc
    obtain ⟨I, hIm, hIU, hνI⟩ : ∃ I : Set ℝ, MeasurableSet I ∧
        (∀ t ∈ I, R / 4 ≤ ‖U t‖ ∧ ‖U t‖ ≤ 5 * R) ∧
        G ≤ R ^ 2 * uv * Y / (256 * Ca * P) * ν.real I := by
      by_cases hk : keep
      · obtain ⟨I, hIm, hIU, hνI⟩ := hlink hk hb hbig
        refine ⟨I, hIm, hIU, ?_⟩
        simp only [hG, hk, ↓reduceIte]
        have hA0 : 0 ≤ R ^ 2 * uv * Y / (256 * Ca * P) :=
          div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg R) huv0) hY0)
            (mul_pos (mul_pos (by norm_num) hCa) hP0).le
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hνI hA0)
        rw [hR]
        field_simp
        ring
      · refine ⟨∅, MeasurableSet.empty, fun t ht => absurd ht (Set.notMem_empty t), ?_⟩
        simp only [hG, hk, ↓reduceIte, measureReal_empty, mul_zero, le_refl]
    have hIsub : I ⊆ {t | ‖U t‖ ≤ R / 8}ᶜ := fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have := (hIU t ht).1
      linarith
    refine ⟨I, hIm, fun t ht => ?_, ?_⟩
    · change ‖U t‖ ≤ 5 / Wd
      have := (hIU t ht).2
      rw [hR] at this
      calc ‖U t‖ ≤ 5 * (1 / Wd) := this
        _ = 5 / Wd := by ring
    rw [hE]
    set Ec := {t | ‖U t‖ ≤ R / 8}ᶜ with hEcdef
    set A₀ := R ^ 2 * uv * Y / (256 * Ca * P) - h * Y / (4 * Ca) with hA₀
    set L : ℝ → ℝ := fun t => -(h * Y) + I.indicator (fun t => A₀ - mix t / (4 * Ca)) t with hL
    have hLi : Integrable L ν :=
      (integrable_const _).add ((((integrable_const A₀).sub (hmixi.div_const _))).indicator hIm)
    have hpt : ∀ t, L t ≤ D t := fun t => by
      simp only [hL, hDdef]
      by_cases ht : t ∈ I
      · rw [Set.indicator_of_mem ht]
        have hUw : ‖U t‖ * w ≤ 5 := by
          have h1 := (hIU t ht).2
          have h2 : 5 * R * w ≤ 5 := by
            rw [hR, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hw1, hWw]; linarith
          exact (mul_le_mul_of_nonneg_right h1 hw0).trans h2
        have hB := (hbd t).2.2 hUw
        have hU4 : R ^ 2 / 16 ≤ ‖U t‖ ^ 2 := by
          have := pow_le_pow_left₀ (div_nonneg hR0.le (by norm_num)) (hIU t ht).1 2
          calc R ^ 2 / 16 = (R / 4) ^ 2 := by ring
            _ ≤ _ := this
        have hm : R ^ 2 * uv * Y / (256 * Ca * P) ≤
            ‖U t‖ ^ 2 * (cU S a b * cU S b c) * vecYsq S X a c / (16 * Ca * (1 + cU S a c)) := by
          rw [← huv, ← hY, ← hP]
          have e : R ^ 2 * uv * Y / (256 * Ca * P) = R ^ 2 / 16 * (uv * Y / (16 * Ca * P)) := by
            field_simp; ring
          have e2 : ‖U t‖ ^ 2 * uv * Y / (16 * Ca * P) =
              ‖U t‖ ^ 2 * (uv * Y / (16 * Ca * P)) := by ring
          rw [e, e2]
          exact mul_le_mul_of_nonneg_right hU4
            (div_nonneg huvY (mul_pos (mul_pos (by norm_num) hCa) hP0).le)
        simp only [hA₀, hmixdef]
        linarith
      · rw [Set.indicator_of_notMem ht]
        have := hnew0 t
        linarith
    have hsplit : ∫ t in {t | ‖U t‖ ≤ R / 8}, D t ∂ν + ∫ t in Ec, D t ∂ν = ∫ t, D t ∂ν :=
      integral_add_compl hEm hDint
    have hEpart : ∫ t in {t | ‖U t‖ ≤ R / 8}, signed_integrand S X β a b c t ∂ν ≤
        ∫ t in {t | ‖U t‖ ≤ R / 8}, D t ∂ν :=
      integral_mono hFi.restrict hDint.restrict hD1
    have hTpart : ∫ t in Ec, L t ∂ν ≤ ∫ t in Ec, D t ∂ν :=
      integral_mono hLi.restrict hDint.restrict hpt
    have hgi : Integrable (fun t => A₀ - mix t / (4 * Ca)) ν :=
      (integrable_const A₀).sub (hmixi.div_const _)
    have hLval : ∫ t in Ec, L t ∂ν =
        -(h * Y) * ν.real Ec + (A₀ * ν.real I - (∫ t in I, mix t ∂ν) / (4 * Ca)) := by
      have e1 : ∫ t in Ec, L t ∂ν = ∫ t in Ec, (-(h * Y) +
          I.indicator (fun t => A₀ - mix t / (4 * Ca)) t) ∂ν := rfl
      rw [e1, integral_add (integrable_const _).integrableOn (hgi.indicator hIm).integrableOn,
        setIntegral_const, setIntegral_indicator hIm, Set.inter_eq_right.2 hIsub,
        integral_sub (integrable_const _).integrableOn (hmixi.div_const _).integrableOn,
        setIntegral_const, integral_div, smul_eq_mul, smul_eq_mul]
      ring
    have hνI_le : ν.real I ≤ ν.real Ec := measureReal_mono hIsub
    have hνEc0 : 0 ≤ ν.real Ec := measureReal_nonneg
    have hmixI0 : 0 ≤ ∫ t in I, mix t ∂ν := integral_nonneg fun t => hmix0 t
    have hA1 : A₀ * ν.real I ≥ R ^ 2 * uv * Y / (256 * Ca * P) * ν.real I -
        h * Y / (4 * Ca) * ν.real Ec := by
      rw [hA₀, sub_mul]
      have : h * Y / (4 * Ca) * ν.real I ≤ h * Y / (4 * Ca) * ν.real Ec :=
        mul_le_mul_of_nonneg_left hνI_le (div_nonneg hhY (by linarith))
      linarith
    have hcost : h * Y * ν.real Ec + h * Y / (4 * Ca) * ν.real Ec ≤ K₂ * (h * Y * (ϖ * w)) := by
      have e : h * Y * ν.real Ec + h * Y / (4 * Ca) * ν.real Ec =
          h * Y * (1 + 1 / (4 * Ca)) * ν.real Ec := by ring
      rw [e]
      have hhy : 0 ≤ h * Y * (1 + 1 / (4 * Ca)) :=
        mul_nonneg hhY (by have : 0 < 1 / (4 * Ca) := by positivity
                           linarith)
      calc h * Y * (1 + 1 / (4 * Ca)) * ν.real Ec ≤
          h * Y * (1 + 1 / (4 * Ca)) * (264 * Ct * (ϖ * w)) :=
            mul_le_mul_of_nonneg_left hTail hhy
        _ = (264 * Ct + 66 * Ct / Ca) * (h * Y * (ϖ * w)) := fg_alg2 hCa' _ _ _
        _ ≤ K₂ * (h * Y * (ϖ * w)) := by
            apply mul_le_mul_of_nonneg_right _ hhYw
            rw [hK₂def]
            have : 0 ≤ Ca * Cw := mul_nonneg hCa.le hCw
            linarith
    have hmixc : (∫ t in I, mix t ∂ν) / (4 * Ca) ≤ 2 / Ca * ∫ t in I, mix t ∂ν := by
      have e : 2 / Ca * ∫ t in I, mix t ∂ν = 8 * ((∫ t in I, mix t ∂ν) / (4 * Ca)) :=
        fg_alg3 hCa' _
      rw [e]
      have : 0 ≤ (∫ t in I, mix t ∂ν) / (4 * Ca) := div_nonneg hmixI0 (by linarith)
      linarith
    linarith only [hsplit, hEpart, hTpart, hLval, hA1, hcost, hmixc, hνI]

end GenTriple

section GenSum

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype κ] in
/-- Exchange of the two labels of a sum over ordered pairs of distinct labels. -/
private theorem fg_comm (B : Finset κ) (g : κ → κ → ℝ) :
    ∑ x ∈ B, ∑ y ∈ B.erase x, g x y = ∑ y ∈ B, ∑ x ∈ B.erase y, g x y := by
  refine Finset.sum_comm' fun x y => ?_
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨Ne.symm h2, h1⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, Ne.symm h1, h3⟩

omit [Fintype κ] in
/-- Sums over ordered triples of distinct labels, the closing label first or second. -/
private theorem fg_swap (𝒜 : Finset κ) (f : κ → κ → κ → ℝ) :
    ∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, ∑ c ∈ (𝒜.erase b).erase a, f a b c =
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, f a b c := by
  rw [fg_comm 𝒜 (fun b a => ∑ c ∈ (𝒜.erase b).erase a, f a b c)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.erase_right_comm]

omit [Fintype κ] in
/-- `V₁^∧(θ)` split at a label `b ∈ 𝒜`: the pairs avoiding `b` and the pairs through `b`. -/
private theorem fg_split (𝒜 : Finset κ) (t : κ → κ → ℝ) {b : κ} (hb : b ∈ 𝒜) :
    ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, t a c =
      (∑ a ∈ 𝒜.erase b, ∑ c ∈ (𝒜.erase b).erase a, t a c) +
        ((∑ c ∈ 𝒜.erase b, t b c) + ∑ a ∈ 𝒜.erase b, t a b) := by
  rw [← Finset.add_sum_erase 𝒜 _ hb]
  have h : ∀ a ∈ 𝒜.erase b, ∑ c ∈ 𝒜.erase a, t a c =
      t a b + ∑ c ∈ (𝒜.erase b).erase a, t a c := fun a ha => by
    have hba : b ∈ 𝒜.erase a := Finset.mem_erase.2 ⟨Ne.symm (Finset.ne_of_mem_erase ha), hb⟩
    rw [← Finset.add_sum_erase _ _ hba, Finset.erase_right_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring

/-- The frozen-score generator of `V₁^∧(θ)` (§41.2.4) is at least the sum over closing triples of
`θ_a θ_c 𝖤[ĥ'_ac|Ŷ'_ac|² − ĥ_ac|Ŷ_ac|²]` minus `2V₁^∧(θ)`, for a law of total mass at most `1`. -/
private theorem fg_expand {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) {β : ℝ} (hβ : 0 < β) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1) (𝒜 : Finset κ) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
        ∫ t, (cH (redheffer S b (closePhase β t)) a c *
          vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν -
        2 * scoreV1and 𝒜 S X θ ≤
      frGen 𝒜 ν β (fun 𝒜' S' => scoreV1and 𝒜' S' X θ) S := by
  set t : κ → κ → ℝ := fun a c => θ a * θ c * cH S a c * vecYsq S X a c with ht
  have ht0 : ∀ a c, 0 ≤ t a c := fun a c =>
    mul_nonneg (mul_nonneg (mul_nonneg (hθ a).1 (hθ c).1) (fg_cH_mem hS a c).1)
      (fg_vecYsq_nonneg S X a c)
  set K : κ → ℝ := fun b => (∑ c ∈ 𝒜.erase b, t b c) + ∑ a ∈ 𝒜.erase b, t a b with hK
  have hK0 : ∀ b, 0 ≤ K b := fun b =>
    add_nonneg (Finset.sum_nonneg fun c _ => ht0 b c) (Finset.sum_nonneg fun a _ => ht0 a b)
  have hV : scoreV1and 𝒜 S X θ = ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, t a c := rfl
  have hKsum : ∑ b ∈ 𝒜, K b = 2 * scoreV1and 𝒜 S X θ := by
    simp only [hK, Finset.sum_add_distrib]
    rw [fg_comm 𝒜 (fun a b => t a b) |>.symm, hV]
    ring
  have hb : ∀ b ∈ 𝒜, ∫ y, (scoreV1and (𝒜.erase b) (redheffer S b (closePhase β y)) X θ -
      scoreV1and 𝒜 S X θ) ∂ν =
      ∑ a ∈ 𝒜.erase b, ∑ c ∈ (𝒜.erase b).erase a, θ a * θ c *
        ∫ t, (cH (redheffer S b (closePhase β t)) a c *
          vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν -
        K b * ν.real Set.univ := by
    intro b hb
    have hpt : ∀ y, scoreV1and (𝒜.erase b) (redheffer S b (closePhase β y)) X θ -
        scoreV1and 𝒜 S X θ =
        (∑ a ∈ 𝒜.erase b, ∑ c ∈ (𝒜.erase b).erase a, θ a * θ c *
          (cH (redheffer S b (closePhase β y)) a c *
            vecYsq (redheffer S b (closePhase β y)) X a c - cH S a c * vecYsq S X a c)) -
          K b := fun y => by
      rw [hV, fg_split 𝒜 t hb]
      simp only [scoreV1and, hK, ht, mul_sub, Finset.sum_sub_distrib]
      ring_nf
    have hint : ∀ a ∈ 𝒜.erase b, ∀ c ∈ (𝒜.erase b).erase a, Integrable (fun y => θ a * θ c *
        (cH (redheffer S b (closePhase β y)) a c *
          vecYsq (redheffer S b (closePhase β y)) X a c - cH S a c * vecYsq S X a c)) ν :=
      fun a ha c hc => (fg_D_int hS X hβ ν (Finset.ne_of_mem_erase ha)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))).const_mul _
    simp_rw [hpt]
    rw [integral_sub (integrable_finsetSum _ fun a ha => integrable_finsetSum _ fun c hc =>
        hint a ha c hc) (integrable_const _), integral_const, smul_eq_mul, mul_comm (ν.real _),
      integral_finsetSum _ fun a ha => integrable_finsetSum _ fun c hc => hint a ha c hc]
    refine congrArg (· - _) (Finset.sum_congr rfl fun a ha => ?_)
    rw [integral_finsetSum _ fun c hc => hint a ha c hc]
    exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
  have hfr : frGen 𝒜 ν β (fun 𝒜' S' => scoreV1and 𝒜' S' X θ) S =
      ∑ b ∈ 𝒜, (∑ a ∈ 𝒜.erase b, ∑ c ∈ (𝒜.erase b).erase a, θ a * θ c *
        ∫ t, (cH (redheffer S b (closePhase β t)) a c *
          vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν -
        K b * ν.real Set.univ) := Finset.sum_congr rfl hb
  rw [hfr, Finset.sum_sub_distrib, fg_swap 𝒜 (fun a b c => θ a * θ c *
      ∫ t, (cH (redheffer S b (closePhase β t)) a c *
        vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν)]
  have : ∑ b ∈ 𝒜, K b * ν.real Set.univ ≤ ∑ b ∈ 𝒜, K b :=
    Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (hK0 b) hν
  linarith

/-- `Σ_{b ∉ {a, c}} ϖ_b (û_ab + û_bc) ≤ 2` for a unitary matrix. -/
private theorem fg_pw {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) (B : Finset κ)
    (ha : a ∉ B) (hc : c ∉ B) : ∑ b ∈ B, cAp S b * (cU S a b + cU S b c) ≤ 2 := by
  have h1 : ∀ b, cAp S b * cU S a b ≤ ‖S a b‖ ^ 2 / cAp S a := fun b => by
    unfold cU
    rcases (fg_cAp_nonneg hS b).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact div_nonneg (sq_nonneg _) (fg_cAp_nonneg hS a)
    · exact le_of_eq (by rw [mul_comm (cAp S a), ← div_div, ← mul_div_assoc, ← mul_div_assoc,
        mul_div_cancel_left₀ _ h.ne'])
  have h2 : ∀ b, cAp S b * cU S b c ≤ ‖S b c‖ ^ 2 / cAp S c := fun b => by
    unfold cU
    rcases (fg_cAp_nonneg hS b).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact div_nonneg (sq_nonneg _) (fg_cAp_nonneg hS c)
    · exact le_of_eq (by rw [← div_div, ← mul_div_assoc, ← mul_div_assoc,
        mul_div_cancel_left₀ _ h.ne'])
  have h3 : ∑ b ∈ B, ‖S a b‖ ^ 2 / cAp S a ≤ 1 := by
    rw [← Finset.sum_div]
    rcases (fg_cAp_nonneg hS a).eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).2 (fg_row_le hS a B ha)
  have h4 : ∑ b ∈ B, ‖S b c‖ ^ 2 / cAp S c ≤ 1 := by
    rw [← Finset.sum_div]
    rcases (fg_cAp_nonneg hS c).eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).2 (fg_col_le hS c B hc)
  have h5 : ∑ b ∈ B, cAp S b * (cU S a b + cU S b c) ≤
      ∑ b ∈ B, (‖S a b‖ ^ 2 / cAp S a + ‖S b c‖ ^ 2 / cAp S c) :=
    Finset.sum_le_sum fun b _ => by rw [mul_add]; exact add_le_add (h1 b) (h2 b)
  rw [Finset.sum_add_distrib] at h5
  linarith

/-- `Σ_{a,b,c} θ_a θ_c ϖ_b w ĥ_ac|Ŷ_ac|² ≤ 2V₁^∧(θ)`, `w = û_ab + û_bc`. -/
private theorem fg_cost_sum {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
        (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))) ≤
      2 * scoreV1and 𝒜 S X θ := by
  rw [scoreV1and, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [fg_comm (𝒜.erase a) (fun b c => θ a * θ c *
    (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c)))), Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hq : 0 ≤ θ a * θ c * (cH S a c * vecYsq S X a c) :=
    mul_nonneg (mul_nonneg (hθ a).1 (hθ c).1)
      (mul_nonneg (fg_cH_mem hS a c).1 (fg_vecYsq_nonneg S X a c))
  have hpw := fg_pw hS a c ((𝒜.erase a).erase c)
    (fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl)
    (fun h => (Finset.mem_erase.1 h).1 rfl)
  calc ∑ b ∈ (𝒜.erase a).erase c, θ a * θ c *
        (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))) =
      θ a * θ c * (cH S a c * vecYsq S X a c) *
        ∑ b ∈ (𝒜.erase a).erase c, cAp S b * (cU S a b + cU S b c) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ θ a * θ c * (cH S a c * vecYsq S X a c) * 2 := mul_le_mul_of_nonneg_left hpw hq
    _ = 2 * (θ a * θ c * cH S a c * vecYsq S X a c) := by ring

end GenSum

section GenAssemble

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open Classical in
/-- The retained gain of one triple against its share of `V₊(θ)`: since `1 − 1/P = ĥ_ac` and
`uv/(1 + w) ≤ w`, `θ_aθ_c c_g q/P ≥ c_g(θ_aθ_c q − θ_aθ_c ϖ_b w ĥ_ac|Ŷ_ac|²)` at retained triples,
`q = ϖ_b uv/(1 + w)|Ŷ_ac|²`, and `0 ≥ c_g(θ_aθ_c q − … − q)` at omitted ones. -/
private theorem fg_gain_pt {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) {cg : ℝ} (hcg : 0 ≤ cg) (keep : Prop)
    (a b c : κ) :
    cg * (θ a * θ c * cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) *
          vecYsq S X a c -
        θ a * θ c * (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))) -
        (if keep then 0 else cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) *
          vecYsq S X a c)) ≤
      θ a * θ c * (if keep then cg * (cAp S b *
        (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c /
          (1 + cU S a c)) else 0) := by
  have hu := fg_cU_nonneg hS a b
  have hv := fg_cU_nonneg hS b c
  have hu' := fg_cU_nonneg hS a c
  have hϖ := fg_cAp_nonneg hS b
  have hY := fg_vecYsq_nonneg S X a c
  have hθθ : 0 ≤ θ a * θ c := mul_nonneg (hθ a).1 (hθ c).1
  have hθθ1 : θ a * θ c ≤ 1 :=
    (mul_le_of_le_one_right (hθ a).1 (hθ c).2).trans (hθ a).2
  set u := cU S a b
  set v := cU S b c
  set w := u + v with hw
  have hw1 : 0 < 1 + u + v := by linarith
  set r := u * v / (1 + u + v) with hr
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hu hv) hw1.le
  have hrw : r ≤ w := by
    rw [hr, div_le_iff₀ hw1, hw]
    nlinarith
  set q := cAp S b * r * vecYsq S X a c with hq
  have hq0 : 0 ≤ q := mul_nonneg (mul_nonneg hϖ hr0) hY
  set h := cH S a c with hh
  have hP : 0 < 1 + cU S a c := by linarith
  have hqP : q - q / (1 + cU S a c) = q * h := by
    rw [hh, cH]; field_simp; ring
  have hqh : q * h ≤ h * vecYsq S X a c * (cAp S b * w) := by
    have h0 : 0 ≤ h := (fg_cH_mem hS a c).1
    have : q * h = h * vecYsq S X a c * (cAp S b * r) := by rw [hq]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrw hϖ) (mul_nonneg h0 hY)
  have e1 : θ a * θ c * cAp S b * r * vecYsq S X a c = θ a * θ c * q := by rw [hq]; ring
  rw [e1]
  have hcost0 : 0 ≤ h * vecYsq S X a c * (cAp S b * w) :=
    mul_nonneg (mul_nonneg (fg_cH_mem hS a c).1 hY) (mul_nonneg hϖ (by linarith))
  split_ifs with hk
  · have h1 : θ a * θ c * (q - q / (1 + cU S a c)) ≤
        θ a * θ c * (h * vecYsq S X a c * (cAp S b * w)) := by
      rw [hqP]; exact mul_le_mul_of_nonneg_left hqh hθθ
    have h2 : cg * (θ a * θ c * q - θ a * θ c * (h * vecYsq S X a c * (cAp S b * w)) - 0) ≤
        cg * (θ a * θ c * (q / (1 + cU S a c))) := by
      apply mul_le_mul_of_nonneg_left _ hcg
      have : θ a * θ c * (q - q / (1 + cU S a c)) =
          θ a * θ c * q - θ a * θ c * (q / (1 + cU S a c)) := by ring
      linarith
    calc _ ≤ cg * (θ a * θ c * (q / (1 + cU S a c))) := h2
      _ = θ a * θ c * (cg * (q / (1 + cU S a c))) := by ring
  · have h1 : θ a * θ c * q ≤ q := mul_le_of_le_one_left hq0 hθθ1
    have h2 : 0 ≤ θ a * θ c * (h * vecYsq S X a c * (cAp S b * w)) := mul_nonneg hθθ hcost0
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hcg (by linarith)

open Classical in
/-- The assembly of §41.2.4 for `V₁^∧(θ)` at a unitary matrix: the generator is at least the
signed terms of (41.29) [eq:SB23] on `ℰ`, plus `c_g(V₊(θ) − 2V₁^∧(θ) − 𝓡')`, minus the mixed
terms (41.28) [eq:SB22] and `(2K + 2)V₁^∧(θ)`, where `𝓡'` bounds the omitted triples. -/
private theorem fg_assemble {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) {β : ℝ} (hβ : 0 < β) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1) {Ca Cw Ct Cm Rr : ℝ} (hCa : 0 < Ca)
    (hCw : 0 ≤ Cw) (hCt : 0 ≤ Ct) (𝒜 : Finset κ) (keep : κ → κ → κ → Prop)
    (hAp : ∀ a b c : κ, a ≠ b → b ≠ c → a ≠ c → 0 < cAp S a → 0 < cAp S c → ‖S b b‖ < 1 →
      ∀ t : ℝ, ‖closeU (S b b) (closePhase β t)‖ * (cU S a b + cU S b c) ≤ 5 →
      |(cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
          ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) - (1 + cU S a c)| ≤
        Ca * Real.sqrt (1 + cU S a c) * ‖closeU (S b b) (closePhase β t)‖ *
          (cU S a b + cU S b c) ∧
      (cAp (redheffer S b (closePhase β t)) a * cAp (redheffer S b (closePhase β t)) c +
          ‖redheffer S b (closePhase β t) a c‖ ^ 2) / (cAp S a * cAp S c) ≤
        Ca * (1 + cU S a c))
    (hW : ∀ b : κ, ‖S b b‖ < 1 →
      ∫ t, ‖closeU (S b b) (closePhase β t)‖ ^ 2 ∂ν ≤ 2 * Cw * cAp S b)
    (hT : ∀ a b c : κ, ‖S b b‖ < 1 →
      ν.real {t | 1 / (8 * (1 + cU S a b + cU S b c)) < ‖closeU (S b b) (closePhase β t)‖} ≤
        Ct * cAp S b / (1 / (8 * (1 + cU S a b + cU S b c))))
    (hlow : ∀ a b c : κ, a ≠ b → b ≠ c → a ≠ c → keep a b c → ‖S b b‖ < 1 →
      cU S a b + cU S b c ≤ 1 / 32 →
      cAp S b / 2 ≤ ∫ t, ‖closeU (S b b) (closePhase β t)‖ ^ 2 ∂ν)
    (hlink : ∀ a b c : κ, a ≠ b → b ≠ c → a ≠ c → keep a b c → ‖S b b‖ < 1 →
      1 / 32 < cU S a b + cU S b c → ∃ I : Set ℝ, MeasurableSet I ∧
      (∀ t ∈ I, 1 / (1 + cU S a b + cU S b c) / 4 ≤ ‖closeU (S b b) (closePhase β t)‖ ∧
        ‖closeU (S b b) (closePhase β t)‖ ≤ 5 * (1 / (1 + cU S a b + cU S b c))) ∧
      cAp S b / (100 * Real.pi * (1 / (1 + cU S a b + cU S b c))) ≤ ν.real I)
    (hMix : ∀ I : κ → κ → κ → Set ℝ, (∀ a b c, MeasurableSet (I a b c)) →
      (∀ a b c, I a b c ⊆
        {y | ‖closeU (S b b) (closePhase β y)‖ ≤ 5 / (1 + cU S a b + cU S b c)}) →
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
          ∫ y in I a b c, signed_mix S X β a b c y ∂ν ≤
        Cm * (scoreV1or 𝒜 S X θ + scoreVstar 𝒜 S X θ))
    (hOm : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        (if keep a b c then 0 else
          cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c) ≤ Rr) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
        ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν +
      1 / (25600 * Real.pi * Ca) * (scoreVplus 𝒜 S X θ - 2 * scoreV1and 𝒜 S X θ - Rr) -
      2 / Ca * (Cm * (scoreV1or 𝒜 S X θ + scoreVstar 𝒜 S X θ)) -
      (Ca * Cw + 264 * Ct + 66 * Ct / Ca) * (2 * scoreV1and 𝒜 S X θ) -
      2 * scoreV1and 𝒜 S X θ ≤
      frGen 𝒜 ν β (fun 𝒜' S' => scoreV1and 𝒜' S' X θ) S := by
  set cg := 1 / (25600 * Real.pi * Ca) with hcg
  have hcg0 : 0 ≤ cg := by positivity
  set K₂ := Ca * Cw + 264 * Ct + 66 * Ct / Ca with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hex : ∀ a b c : κ, ∃ I : Set ℝ, MeasurableSet I ∧
      I ⊆ {t | ‖closeU (S b b) (closePhase β t)‖ ≤ 5 / (1 + cU S a b + cU S b c)} ∧
      (a ≠ b → b ≠ c → a ≠ c →
        ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν +
          (if keep a b c then cg * (cAp S b *
            (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c /
              (1 + cU S a c)) else 0) -
          2 / Ca * ∫ t in I, signed_mix S X β a b c t ∂ν -
          K₂ * (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))) ≤
        ∫ t, (cH (redheffer S b (closePhase β t)) a c *
          vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν) := by
    intro a b c
    by_cases hd : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · obtain ⟨I, hIm, hIs, hIb⟩ := fg_triple hS X hβ ν hCa hCw hCt hd.1 hd.2.1 hd.2.2
        (hAp a b c hd.1 hd.2.1 hd.2.2) (hW b) (hT a b c) (keep a b c)
        (hlow a b c hd.1 hd.2.1 hd.2.2) (hlink a b c hd.1 hd.2.1 hd.2.2)
      exact ⟨I, hIm, hIs, fun _ _ _ => hIb⟩
    · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _,
        fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd⟩
  choose I hIm hIs hIb using hex
  have hexp := fg_expand hS X hθ hβ ν hν 𝒜
  have hcost := fg_cost_sum hS X hθ 𝒜
  have hmix := hMix I hIm hIs
  -- the triple bounds, summed
  have hsum : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      (θ a * θ c * ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν +
        θ a * θ c * (if keep a b c then cg * (cAp S b *
            (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c /
              (1 + cU S a c)) else 0) -
        2 / Ca * (θ a * θ c * ∫ t in I a b c, signed_mix S X β a b c t ∂ν) -
        K₂ * (θ a * θ c *
          (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))))) ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
        ∫ t, (cH (redheffer S b (closePhase β t)) a c *
          vecYsq (redheffer S b (closePhase β t)) X a c - cH S a c * vecYsq S X a c) ∂ν := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb =>
      Finset.sum_le_sum fun c hc => ?_
    have hab : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    have h := mul_le_mul_of_nonneg_left (hIb a b c hab (Ne.symm hcb) (Ne.symm hca))
      (mul_nonneg (hθ a).1 (hθ c).1)
    have e : θ a * θ c * (∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν +
          (if keep a b c then cg * (cAp S b *
            (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c /
              (1 + cU S a c)) else 0) -
          2 / Ca * ∫ t in I a b c, signed_mix S X β a b c t ∂ν -
          K₂ * (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c)))) =
        θ a * θ c * ∫ t in signed_window S β a b c, signed_integrand S X β a b c t ∂ν +
        θ a * θ c * (if keep a b c then cg * (cAp S b *
            (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c /
              (1 + cU S a c)) else 0) -
        2 / Ca * (θ a * θ c * ∫ t in I a b c, signed_mix S X β a b c t ∂ν) -
        K₂ * (θ a * θ c *
          (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c)))) := by ring
    rw [e] at h
    exact h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  -- the gain, summed
  have hgain : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      cg * (θ a * θ c * cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) *
          vecYsq S X a c -
        θ a * θ c * (cH S a c * vecYsq S X a c * (cAp S b * (cU S a b + cU S b c))) -
        (if keep a b c then 0 else cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) *
          vecYsq S X a c)) ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * (if keep a b c then cg * (cAp S b *
          (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) * vecYsq S X a c /
            (1 + cU S a c)) else 0) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
      fg_gain_pt hS X hθ hcg0 (keep a b c) a b c
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hgain
  have hVp : scoreVplus 𝒜 S X θ = ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      θ a * θ c * cAp S b * (cU S a b * cU S b c / (1 + cU S a b + cU S b c)) *
        vecYsq S X a c := rfl
  rw [← hVp] at hgain
  have h1 := mul_le_mul_of_nonneg_left hcost hcg0
  have h2 := mul_le_mul_of_nonneg_left hOm hcg0
  have h3 := mul_le_mul_of_nonneg_left hcost hK₂0
  have h4 := mul_le_mul_of_nonneg_left hmix (show 0 ≤ 2 / Ca by positivity)
  nlinarith

/-- Signs of the scores of §41.2.4 at a unitary matrix, for `0 ≤ θ ≤ θ⁺ ≤ 1`. -/
private theorem fg_scores {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {θ θp : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ θp a ∧ θp a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV1and 𝒜 S X θ ∧ scoreV1and 𝒜 S X θ ≤ scoreV1or 𝒜 S X θ ∧
      0 ≤ scoreV1or 𝒜 S X θ ∧ 0 ≤ scoreVstar 𝒜 S X θ ∧ 0 ≤ scoreVplus 𝒜 S X θ ∧
      0 ≤ scoreVplus 𝒜 S X θp ∧ 0 ≤ scoreLstar 𝒜 S X θ θp := by
  have h1 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x => ⟨(hθ x).1, (hθ x).2.1.trans (hθ x).2.2⟩
  have hp0 : ∀ x, 0 ≤ θp x := fun x => (hθ x).1.trans (hθ x).2.1
  have hU0 := fg_cU_nonneg hS
  have hH0 : ∀ i j, 0 ≤ cH S i j := fun i j => (fg_cH_mem hS i j).1
  have hY0 := fg_vecYsq_nonneg S X
  have hϖ0 := fg_cAp_nonneg hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (h1 a).1 (h1 c).1) (hH0 a c)) (hY0 a c)
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
    have h2 : θ a * θ c ≤ θ a := mul_le_of_le_one_right (h1 a).1 (h1 c).2
    have h3 : 0 ≤ cH S a c * vecYsq S X a c := mul_nonneg (hH0 a c) (hY0 a c)
    have := mul_le_mul_of_nonneg_right h2 h3
    calc θ a * θ c * cH S a c * vecYsq S X a c = θ a * θ c * (cH S a c * vecYsq S X a c) := by
          ring
      _ ≤ θ a * (cH S a c * vecYsq S X a c) := this
      _ = θ a * cH S a c * vecYsq S X a c := by ring
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (h1 a).1 (hH0 a c)) (hY0 a c)
  · unfold scoreVstar scoreV0
    refine add_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => ?_)
    · exact div_nonneg (mul_nonneg (h1 a).1 (sq_nonneg _)) (hϖ0 a)
    · unfold cP
      exact div_nonneg (mul_nonneg (mul_nonneg (h1 a).1 (div_nonneg (sq_nonneg _) (hϖ0 b)))
        (sq_nonneg _)) (hϖ0 b)
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (h1 a).1 (h1 c).1) (hϖ0 b))
        (div_nonneg (mul_nonneg (hU0 a b) (hU0 b c)) (by linarith [hU0 a b, hU0 b c])))
        (hY0 a c)
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp0 a) (hp0 c)) (hϖ0 b))
        (div_nonneg (mul_nonneg (hU0 a b) (hU0 b c)) (by linarith [hU0 a b, hU0 b c])))
        (hY0 a c)
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (h1 a).1 (div_nonneg (sq_nonneg _) (hϖ0 b)))
        (Finset.sum_nonneg fun c _ => hY0 b c)

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype κ] [DecidableEq κ] in
/-- Young's inequality `C√(xy) ≤ ηy + C²x/(4η)`. -/
private theorem fg_young {x y C η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 < η) :
    C * Real.sqrt (x * y) ≤ η * y + C ^ 2 / (4 * η) * x := by
  rw [Real.sqrt_mul hx]
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have key : 4 * η * (C * (Real.sqrt x * Real.sqrt y)) ≤ 4 * η * (η * y + C ^ 2 / (4 * η) * x) := by
    have e : 4 * η * (η * y + C ^ 2 / (4 * η) * x) = 4 * η ^ 2 * y + C ^ 2 * x := by
      field_simp
    rw [e]
    nlinarith [sq_nonneg (2 * η * Real.sqrt y - C * Real.sqrt x)]
  exact le_of_mul_le_mul_left key (by positivity)

end GenAssemble

section GenPhys

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem fg_copyT_pos {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) : 0 < copyT τ A i := by
  unfold copyT copyBeta
  have h1 : 0 ≤ (1 - τ) / (ncp : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have := mul_nonneg h1 (Nat.cast_nonneg (α := ℝ) (openCount A i))
  linarith

/-- The physical state of an admissible point is unitary and symmetric. -/
private theorem fg_phys_unitary {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) :
    physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState (torusHam N v) σ' τ A y E)ᵀ = physCopyState (torusHam N v) σ' τ A y E := by
  have hnn : ∀ x, 0 ≤ physAbsorb σ' τ A x := by
    intro x
    unfold physAbsorb
    rcases hA.marks x with h | h <;> rw [h]
    · simp
    · exact mul_nonneg hA.sigma_pos.le (fg_copyT_pos hA.tau_pos hA.tau_lt A x).le
  exact ⟨scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) hnn E (hA.inv A y),
    scatMatrix_transpose (physHam_symm v σ' A y) _ E 0⟩

/-- `PhysAdm` is monotone in `c₀`. -/
private theorem fg_adm_mono {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ c₁ : ℝ} {v σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ v σ' σ τ E Astar A)
    (h : c₀ ≤ c₁) : PhysAdm c₁ v σ' σ τ E Astar A :=
  { hA with ratio := hA.ratio.trans h }

/-- At a retained triple `(p, q, r)` of an admissible physical state (`B₀ = 20π`, `H = 140π`):
`𝖤|U|² ≥ ϖ_q/2` at a regular mark when `w ≤ 1/32` (§41.2.3), and the arc of (41.21)
[eq:SB16] at `R = 1/(1 + w)` under (41.20) [eq:SB15] when `w > 1/32`. -/
private theorem fg_strong {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {N : ℕ} [NeZero N] {ncp : ℕ}
    {c₀ : ℝ} {v σ' : Site N → ℝ} {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)}
    (hA : PhysAdm c₀ v σ' σ τ E Astar A) (y : Site N × Fin ncp → ℝ)
    {p q r : CopyIdx (Site N) ncp}
    (hq : q ∈ activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A) (hpq : p ≠ q) (hrq : r ≠ q)
    (hk : linkKept (physCopyState (torusHam N v) σ' τ A y E) (physAbsorb σ' τ A)
      (copyMatrix τ A (physCopyState (torusHam N v) σ' τ A y E)) Astar (20 * Real.pi)
      (140 * Real.pi) p q r)
    (hb : ‖copyMatrix τ A (physCopyState (torusHam N v) σ' τ A y E) q q‖ < 1) :
    let Sh := copyMatrix τ A (physCopyState (torusHam N v) σ' τ A y E)
    let β := copyBeta τ ncp
    let ν := shiftLaw χ (Astar / σ) β.toNNReal
    (cU Sh p q + cU Sh q r ≤ 1 / 32 →
      cAp Sh q / 2 ≤ ∫ t, ‖closeU (Sh q q) (closePhase β t)‖ ^ 2 ∂ν) ∧
    (1 / 32 < cU Sh p q + cU Sh q r → ∃ I : Set ℝ, MeasurableSet I ∧
      (∀ t ∈ I, 1 / (1 + cU Sh p q + cU Sh q r) / 4 ≤ ‖closeU (Sh q q) (closePhase β t)‖ ∧
        ‖closeU (Sh q q) (closePhase β t)‖ ≤ 5 * (1 / (1 + cU Sh p q + cU Sh q r))) ∧
      cAp Sh q / (100 * Real.pi * (1 / (1 + cU Sh p q + cU Sh q r))) ≤ ν.real I) := by
  intro Sh β ν
  obtain ⟨j, kk⟩ := q
  simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨hj, k, hkk, hkA⟩ := hq
  subst hkk
  obtain ⟨hSbb, hG, h3⟩ := strong_link_bridge hA y hj hkA
  set S := physCopyState (torusHam N v) σ' τ A y E with hSdef
  set a := physAbsorb σ' τ A with hadef
  set g : ℂ := (σ : ℂ) * markG S a j with hg
  have hσ := hA.sigma_pos
  have hβ : 0 < β := div_pos (by linarith [hA.tau_lt]) (by exact_mod_cast hA.ncp_pos)
  have hΛ : 0 < Astar / σ := div_pos hA.astar_pos hσ
  have hShu : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hA.tau_pos hA.tau_lt.le hA.ncp_pos A (fg_phys_unitary hA y).1
  have hgn : (Astar / σ) * ‖g‖ = Astar * ‖markG S a j‖ := by
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    field_simp
  have hgi : (Astar / σ) * g.im = Astar * (markG S a j).im := by
    rw [hg, Complex.im_ofReal_mul]
    field_simp
  have hϖ : 0 < cAp Sh (j, some k) := by
    rw [cAp]; nlinarith [norm_nonneg (Sh (j, some k) (j, some k))]
  have hap : closeAperture (Sh (j, some k) (j, some k)) = cAp Sh (j, some k) := rfl
  set w := cU Sh p (j, some k) + cU Sh (j, some k) r with hw
  have hw0 : 0 ≤ w := add_nonneg (fg_cU_nonneg hShu _ _) (fg_cU_nonneg hShu _ _)
  have hW : 1 + cU Sh p (j, some k) + cU Sh (j, some k) r = 1 + w := by rw [hw]; ring
  constructor
  · intro hsmall
    have hreg : 20 * Real.pi ≤ Astar * ‖markG S a j‖ := by
      rcases hk with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (not_lt.2 hsmall)
    have hreg' : 20 * Real.pi ≤ (Astar / σ) * ‖g‖ := by rw [hgn]; exact hreg
    have hgpos : 0 < ‖g‖ := by
      by_contra h0
      have : ‖g‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      rw [this, mul_zero] at hreg'
      linarith [Real.pi_pos]
    have hG' : β * ‖g‖ ^ 2 < g.im := by
      have : 0 < β * ‖g‖ ^ 2 := by positivity
      have h32 : 32 * copyBeta τ ncp * ‖g‖ ^ 2 ≤ g.im := hG
      change 32 * β * ‖g‖ ^ 2 ≤ g.im at h32
      linarith
    have hm := (strong_lower_moments (F := ℝ) hχ le_rfl hβ hΛ hreg' hG').1
    rw [← hSbb] at hm
    have e : ∫ t, ‖closeU (Sh (j, some k) (j, some k)) (closePhase β t)‖ ^ 2 ∂ν =
        cAp Sh (j, some k) ^ 2 *
          ∫ t, ‖closeGamma (Sh (j, some k) (j, some k)) (closePhase β t)‖ ^ 2 ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [closeU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hap]
    rw [e]
    rw [hap] at hm
    have h1 : cAp Sh (j, some k) / 2 =
        cAp Sh (j, some k) ^ 2 * (1 / (2 * cAp Sh (j, some k))) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  · intro hbig
    have hR0 : 0 < 1 / (1 + w) := by positivity
    have hR1 : 1 / (1 + w) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hϖ3 : closeAperture (1 + 2 * Complex.I * (β : ℂ) * g) ≤ 3 * (1 / (1 + w)) := by
      rw [← hSbb, hap]
      have := h3 p r hpq hrq
      rw [hW] at this
      rw [mul_one_div, le_div_iff₀ (by linarith)]
      exact this
    have hlink : 20 * Real.pi ≤ (Astar / σ) * ‖g‖ ∨
        140 * Real.pi ≤ (1 / (1 / (1 + w)) - 1) * (Astar / σ) * g.im := by
      rcases hk with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd hbig (not_lt.2 h)
      · rcases h with h | h
        · left; rw [hgn]; exact h
        · right
          have e : (1 / (1 / (1 + w)) - 1) * (Astar / σ) * g.im =
              w * Astar * (markG S a j).im := by
            rw [one_div_one_div, mul_assoc, hgi]; ring
          rw [e]; exact h
    have hG32 : 32 * β * ‖g‖ ^ 2 ≤ g.im := hG
    obtain ⟨I, hIm, hIU, hνI⟩ := strong_link hχ le_rfl (by linarith [Real.pi_pos])
      hβ hΛ hG32 hR0 hR1 hϖ3 hlink
    rw [← hSbb, hap] at hνI
    refine ⟨I, hIm, fun t ht => ?_, ?_⟩
    · have := hIU t ht
      rw [← hSbb] at this
      rw [hW]
      exact this
    · rw [hW]; exact hνI

end GenPhys

section GenLine2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open Classical in
/-- (41.25) [eq:SG2], second line: the frozen-score generator of `V₁^∧(θ)` at every admissible
physical state, for every `c ≤ c_g` and `η ∈ (0, 1)`. -/
private theorem fg_line2 {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ cg : ℝ, 0 < c₀ ∧ 0 < cg ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 / (4480 * Real.pi) →
    ∀ c : ℝ, c ≤ cg → ∀ η : ℝ, 0 < η → η < 1 → ∃ Cη : ℝ,
    0 < Cη ∧ ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ) (σ τ E Astar : ℝ)
      (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (X : Site N → F)
      (θ θp : Site N → ℝ), PhysAdm c₀ v σ' σ τ E Astar A →
      (∀ x, 0 ≤ θ x ∧ θ x ≤ θp x ∧ θp x ≤ 1) →
      let S := physCopyState (torusHam N v) σ' τ A y E
      let a := physAbsorb σ' τ A
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx (Site N) ncp → F := fun c => X c.1
      let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
      let ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
      let th : CopyIdx (Site N) ncp → ℝ := fun c => θ c.1
      let thp : CopyIdx (Site N) ncp → ℝ := fun c => θp c.1
      let HH := markHH S a (ξ * Astar) X
      let RR := markRR S a (ξ * Astar) (copyOmega τ A) X
      frGen 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => scoreV1and 𝒜' S' Xh th) Sh ≥
        c * scoreVplus 𝒜 Sh Xh th - η * scoreVplus 𝒜 Sh Xh thp -
          Cη * (scoreVstar 𝒜 Sh Xh th + scoreV1or 𝒜 Sh Xh th + HH + RR +
            scoreLstar 𝒜 Sh Xh th thp) := by
  obtain ⟨c₀s, hc₀s, hST⟩ := signed_terms (F := F) hχ
  obtain ⟨c₁, Cw, hc₁, hCw, hWM⟩ := window_moments hχ
  obtain ⟨c₂, Ct, hc₂, hCt, hWT⟩ := window_tail hχ
  obtain ⟨c₄, Cm, hc₄, hCm, hMT⟩ := mixed_terms (F := F) hχ
  obtain ⟨Ca, hCa, hAp⟩ := mixed_aperture.{0}
  refine ⟨min c₀s (min c₁ (min c₂ c₄)), 1 / (25600 * Real.pi * Ca), by positivity,
    by positivity, ?_⟩
  intro ξ hξ hξ0 c hc η hη hη1
  have hπ := Real.pi_pos
  have hξπ : ξ * (4480 * Real.pi) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hξ0
  have hξ1 : ξ ≤ 1 := by nlinarith [Real.pi_gt_three]
  obtain ⟨Cs, hCs, hSTξ⟩ := hST ξ hξ hξ1
  set cg := 1 / (25600 * Real.pi * Ca) with hcg
  set K₂ := Ca * Cw + 264 * Ct + 66 * Ct / Ca with hK₂
  set K := 2 / Ca * Cm + 2 * K₂ + 2 + 2 * cg + 32 / 7 * cg with hK
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Cs + Cs ^ 2 / (4 * η) + K + 1, by positivity, ?_⟩
  intro N _ ncp v σ' σ τ E Astar A y X θ θp hA hθ S a Sh Xh 𝒜 ν th thp HH RR
  have hm0 : min c₀s (min c₁ (min c₂ c₄)) ≤ c₀s := min_le_left _ _
  have hm1 : min c₀s (min c₁ (min c₂ c₄)) ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : min c₀s (min c₁ (min c₂ c₄)) ≤ c₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm4 : min c₀s (min c₁ (min c₂ c₄)) ≤ c₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hSu, hSs⟩ := fg_phys_unitary hA y
  have hShu : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hA.tau_pos hA.tau_lt.le hA.ncp_pos A hSu
  have hShs : Shᵀ = Sh := copyMatrix_transpose τ A hSs
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith [hA.tau_lt]) (by exact_mod_cast hA.ncp_pos)
  have hΛ : 0 < Astar / σ := div_pos hA.astar_pos hA.sigma_pos
  have hr := hA.ratio
  obtain ⟨hνf, hν⟩ := fg_shiftLaw_finite χ (Astar / σ) (copyBeta τ ncp).toNNReal
  have hθ1 : ∀ x, 0 ≤ th x ∧ th x ≤ 1 := fun x =>
    ⟨(hθ x.1).1, (hθ x.1).2.1.trans (hθ x.1).2.2⟩
  have hθ' : ∀ x, 0 ≤ th x ∧ th x ≤ thp x ∧ thp x ≤ 1 := fun x => hθ x.1
  -- the omitted triples
  have hξB : ξ * (20 * Real.pi) ≤ 1 := by nlinarith
  have hξH : 32 * ξ * (140 * Real.pi) ≤ 1 := by nlinarith
  have hOm0 : ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q,
      (if linkKept S a Sh Astar (20 * Real.pi) (140 * Real.pi) p q r then 0 else
        cAp Sh q * (cU Sh p q * cU Sh q r / (1 + cU Sh p q + cU Sh q r)) * vecYsq Sh Xh p r) ≤
      32 / 7 * RR := omitted_triples hA y hξ hξB hξH X
  have hOm : ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q,
      (if (q ∈ 𝒜 ∧ linkKept S a Sh Astar (20 * Real.pi) (140 * Real.pi) p q r) then 0 else
        cAp Sh q * (cU Sh p q * cU Sh q r / (1 + cU Sh p q + cU Sh q r)) * vecYsq Sh Xh p r) ≤
      32 / 7 * RR := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq =>
      Finset.sum_congr rfl fun r _ => ?_) hOm0
    have hq' := Finset.mem_of_mem_erase hq
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.2 h2
    · exact absurd ⟨hq', h2⟩ h1
    · rfl
  have hRR : 0 ≤ RR := by
    have : 0 ≤ ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q,
        (if linkKept S a Sh Astar (20 * Real.pi) (140 * Real.pi) p q r then 0 else
          cAp Sh q * (cU Sh p q * cU Sh q r / (1 + cU Sh p q + cU Sh q r)) *
            vecYsq Sh Xh p r) :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ => by
        split_ifs
        · exact le_rfl
        · have hu := fg_cU_nonneg hShu p q
          have hv := fg_cU_nonneg hShu q r
          exact mul_nonneg (mul_nonneg (fg_cAp_nonneg hShu q)
            (div_nonneg (mul_nonneg hu hv) (by linarith))) (fg_vecYsq_nonneg Sh Xh p r)
    have := this.trans hOm0
    linarith
  have hHH : 0 ≤ HH := by
    change 0 ≤ markHH S a (ξ * Astar) X
    unfold markHH rowEn
    exact Finset.sum_nonneg fun j _ => mul_nonneg (by unfold markM; positivity)
      (Finset.sum_nonneg fun k _ => mul_nonneg (by unfold scatW; positivity) (sq_nonneg _))
  -- the assembly
  have hasm := fg_assemble hShu Xh hθ1 hβ ν hν (Cm := Cm) (Rr := 32 / 7 * RR) hCa hCw.le hCt.le
    𝒜 (fun p q r => q ∈ 𝒜 ∧ linkKept S a Sh Astar (20 * Real.pi) (140 * Real.pi) p q r)
    (fun p q r hpq hqr hpr hp hr' hq t h5 => by
      obtain ⟨c₁', _, h2⟩ := hAp (CopyIdx (Site N) ncp) Sh hShu hShs p q r hpq hqr hpr hp hr' hq
      have h := h2 (closePhase (copyBeta τ ncp) t) (norm_closePhase hβ t) h5
      exact ⟨h.2.1, h.2.2⟩)
    (fun q hq => by
      have h := hWM (copyBeta τ ncp) (Astar / σ) hβ hΛ (hr.trans hm1)
        (Sh q q) hq 2 two_pos Set.univ MeasurableSet.univ
        (fun t _ => fg_U_le_two hq.le (norm_closePhase hβ t)) 2 le_rfl
      norm_num at h
      have e : closeAperture (Sh q q) = cAp Sh q := rfl
      rw [e] at h
      linarith)
    (fun p q r hq => by
      have hv : 0 < 1 / (8 * (1 + cU Sh p q + cU Sh q r)) := by
        have := fg_cU_nonneg hShu p q; have := fg_cU_nonneg hShu q r
        positivity
      exact (hWT (copyBeta τ ncp) (Astar / σ) hβ hΛ (hr.trans hm2) (Sh q q) hq _ hv).1)
    (fun p q r hpq hqr _ hk hq => (fg_strong hχ hA y hk.1 hpq (Ne.symm hqr) hk.2 hq).1)
    (fun p q r hpq hqr _ hk hq => (fg_strong hχ hA y hk.1 hpq (Ne.symm hqr) hk.2 hq).2)
    (fun I hI hIs => hMT (CopyIdx (Site N) ncp) Sh hShu hShs 𝒜 Xh th hθ1 (copyBeta τ ncp)
      (Astar / σ) hβ hΛ (hr.trans hm4) I hI hIs)
    (by convert hOm)
  -- the signed terms
  have hS : ∑ p ∈ 𝒜, ∑ q ∈ 𝒜.erase p, ∑ r ∈ (𝒜.erase p).erase q, th p * th r *
        ∫ t in signed_window Sh (copyBeta τ ncp) p q r,
          signed_integrand Sh Xh (copyBeta τ ncp) p q r t ∂ν ≥
      -Cs * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th + HH + RR +
        Real.sqrt (scoreV1and 𝒜 Sh Xh th *
          (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp))) :=
    hSTξ N ncp v σ' σ τ E Astar A y X θ θp (fg_adm_mono hA hm0) hθ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fg_scores hShu Xh hθ' 𝒜
  have hy := fg_young (C := Cs) h1 (add_nonneg h6 h7) hη
  -- the final constants
  have hcV : c * scoreVplus 𝒜 Sh Xh th ≤ cg * scoreVplus 𝒜 Sh Xh th :=
    mul_le_mul_of_nonneg_right hc h5
  set T := scoreVstar 𝒜 Sh Xh th + scoreV1or 𝒜 Sh Xh th + HH + RR + scoreLstar 𝒜 Sh Xh th thp
    with hT
  have hV1T : scoreV1and 𝒜 Sh Xh th ≤ T := by linarith
  have hk1 : Cs * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th + HH + RR) ≤ Cs * T :=
    mul_le_mul_of_nonneg_left (by linarith) hCs.le
  have hk2 : Cs ^ 2 / (4 * η) * scoreV1and 𝒜 Sh Xh th ≤ Cs ^ 2 / (4 * η) * T :=
    mul_le_mul_of_nonneg_left hV1T (by positivity)
  have hk3 : η * scoreLstar 𝒜 Sh Xh th thp ≤ 1 * T := by
    have : η * scoreLstar 𝒜 Sh Xh th thp ≤ 1 * scoreLstar 𝒜 Sh Xh th thp :=
      mul_le_mul_of_nonneg_right hη1.le h7
    linarith
  have hk4 : (2 * cg + 2 * K₂ + 2) * scoreV1and 𝒜 Sh Xh th ≤ (2 * cg + 2 * K₂ + 2) * T :=
    mul_le_mul_of_nonneg_left hV1T (by positivity)
  have hk5 : 32 / 7 * cg * RR ≤ 32 / 7 * cg * T :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hk6 : 2 / Ca * Cm * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th) ≤ 2 / Ca * Cm * T :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hT0 : 0 ≤ T := by linarith
  have eC : (Cs + Cs ^ 2 / (4 * η) + K + 1) * T =
      Cs * T + Cs ^ 2 / (4 * η) * T + 1 * T + (2 * cg + 2 * K₂ + 2) * T + 32 / 7 * cg * T +
        2 / Ca * Cm * T := by
    rw [hK]; ring
  rw [ge_iff_le, eC]
  have e1 : 1 / (25600 * Real.pi * Ca) * (scoreVplus 𝒜 Sh Xh th -
      2 * scoreV1and 𝒜 Sh Xh th - 32 / 7 * RR) =
      cg * scoreVplus 𝒜 Sh Xh th - 2 * cg * scoreV1and 𝒜 Sh Xh th - 32 / 7 * cg * RR := by
    rw [hcg]; ring
  have e2 : 2 / Ca * (Cm * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th)) =
      2 / Ca * Cm * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th) := by ring
  rw [e1, e2] at hasm
  have e3 : -Cs * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th + HH + RR +
        Real.sqrt (scoreV1and 𝒜 Sh Xh th *
          (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp))) =
      -(Cs * (scoreV1or 𝒜 Sh Xh th + scoreVstar 𝒜 Sh Xh th + HH + RR)) -
        Cs * Real.sqrt (scoreV1and 𝒜 Sh Xh th *
          (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp)) := by ring
  rw [e3] at hS
  have e4 : (2 * cg + 2 * K₂ + 2) * scoreV1and 𝒜 Sh Xh th =
      2 * cg * scoreV1and 𝒜 Sh Xh th + K₂ * (2 * scoreV1and 𝒜 Sh Xh th) +
        2 * scoreV1and 𝒜 Sh Xh th := by ring
  have e5 : η * (scoreVplus 𝒜 Sh Xh thp + scoreLstar 𝒜 Sh Xh th thp) =
      η * scoreVplus 𝒜 Sh Xh thp + η * scoreLstar 𝒜 Sh Xh th thp := by ring
  rw [e5] at hy
  linarith

end GenLine2

section Frozen

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- (41.25): for every `ξ ≤ ξ₀`, the two frozen-score generator bounds at every
admissible physical state, for scores `0 ≤ θ ≤ θ⁺ ≤ 1` constant on marks; `c` and the first `C`
independent of `η`. -/
theorem frozen_generator {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ ξ₀ : ℝ, 0 < c₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ η : ℝ, 0 < η → η < 1 → ∃ Cη : ℝ,
    0 < Cη ∧ ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ) (σ τ E Astar : ℝ)
      (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (X : Site N → F)
      (θ θp : Site N → ℝ), PhysAdm c₀ v σ' σ τ E Astar A →
      (∀ x, 0 ≤ θ x ∧ θ x ≤ θp x ∧ θp x ≤ 1) →
      let S := physCopyState (torusHam N v) σ' τ A y E
      let a := physAbsorb σ' τ A
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx (Site N) ncp → F := fun c => X c.1
      let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
      let ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
      let th : CopyIdx (Site N) ncp → ℝ := fun c => θ c.1
      let thp : CopyIdx (Site N) ncp → ℝ := fun c => θp c.1
      let HH := markHH S a (ξ * Astar) X
      let RR := markRR S a (ξ * Astar) (copyOmega τ A) X
      frGen 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => scoreV0 𝒜' S' Xh th) Sh ≥
          c * scoreV1or 𝒜 Sh Xh th - C * (scoreVstar 𝒜 Sh Xh th + HH) ∧
        frGen 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => scoreV1and 𝒜' S' Xh th) Sh ≥
          c * scoreVplus 𝒜 Sh Xh th - η * scoreVplus 𝒜 Sh Xh thp -
            Cη * (scoreVstar 𝒜 Sh Xh th + scoreV1or 𝒜 Sh Xh th + HH + RR +
              scoreLstar 𝒜 Sh Xh th thp) := by
  obtain ⟨c₀f, ξ₀f, hc₀f, hξ₀f, hFF⟩ := frozen_first (F := F) hχ
  obtain ⟨c₀g, cg, hc₀g, hcg, hL2⟩ := fg_line2 (F := F) hχ
  refine ⟨min c₀f c₀g, min ξ₀f (1 / (4480 * Real.pi)), lt_min hc₀f hc₀g,
    lt_min hξ₀f (by positivity), ?_⟩
  intro ξ hξ hξ0
  obtain ⟨cf, Cf, hcf, hCf, hFFξ⟩ := hFF ξ hξ (hξ0.trans (min_le_left _ _))
  refine ⟨min cf cg, Cf, lt_min hcf hcg, hCf, ?_⟩
  intro η hη hη1
  obtain ⟨Cη, hCη, hL2η⟩ := hL2 ξ hξ (hξ0.trans (min_le_right _ _)) (min cf cg)
    (min_le_right _ _) η hη hη1
  refine ⟨Cη, hCη, ?_⟩
  intro N _ ncp v σ' σ τ E Astar A y X θ θp hA hθ S a Sh Xh 𝒜 ν th thp HH RR
  have h1 : frGen 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => scoreV0 𝒜' S' Xh th) Sh ≥
      cf * scoreV1or 𝒜 Sh Xh th - Cf * (scoreVstar 𝒜 Sh Xh th + HH) :=
    hFFξ N ncp v σ' σ τ E Astar A y X θ (fg_adm_mono hA (min_le_left _ _))
      (fun x => ⟨(hθ x).1, (hθ x).2.1.trans (hθ x).2.2⟩)
  have h2 : frGen 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => scoreV1and 𝒜' S' Xh th) Sh ≥
      min cf cg * scoreVplus 𝒜 Sh Xh th - η * scoreVplus 𝒜 Sh Xh thp -
        Cη * (scoreVstar 𝒜 Sh Xh th + scoreV1or 𝒜 Sh Xh th + HH + RR +
          scoreLstar 𝒜 Sh Xh th thp) :=
    hL2η N ncp v σ' σ τ E Astar A y X θ θp (fg_adm_mono hA (min_le_right _ _)) hθ
  have hShu : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hA.tau_pos hA.tau_lt.le hA.ncp_pos A (fg_phys_unitary hA y).1
  have hθ' : ∀ x, 0 ≤ th x ∧ th x ≤ thp x ∧ thp x ≤ 1 := fun x => hθ x.1
  have hV : 0 ≤ scoreV1or 𝒜 Sh Xh th := (fg_scores hShu Xh hθ' 𝒜).2.2.1
  refine ⟨?_, h2⟩
  have := mul_le_mul_of_nonneg_right (min_le_left cf cg) hV
  linarith

end Frozen

end Anderson2D.Variation
