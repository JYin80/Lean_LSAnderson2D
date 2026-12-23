module

public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.SourceObjects
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Flow.BaseSpatial
public import Anderson2D.SiteTest.Feedback
public import Anderson2D.Spatial.CellGrid
public import Anderson2D.Flow.CommOps
public import Anderson2D.Flow.SourceGen

/-!
# Drift and bracket of the source norms along the run

Generator bounds for the source norms `N_j`, `F_j` and the bilinear forms `A_j = η*G'_jξ` of the
sources at a guarded state for the base matrix `H₀ + diag Z`: (9.14), (9.15) and (9.16).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section Aux

variable {l : ℕ} [NeZero l]

/-! ### The commutator `∂ = [[w], ·]` -/

/-- The iterated commutator multiplies the entries by powers of `w_x − w_y`. -/
private theorem sd_iter_apply (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (x y : Site l) : ((commW w)^[j] M) x y = ((w x - w y : ℝ) : ℂ) ^ j * M x y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [commW, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- The Leibniz rule `∂^j(AB) = ∑_r binom(j,r) ∂^rA ∂^{j−r}B`. -/
private theorem sd_leib (w : Site l → ℝ) (A B : Matrix (Site l) (Site l) ℂ) (j : ℕ) :
    (commW w)^[j] (A * B) = ∑ r ∈ Finset.range (j + 1),
      ((j.choose r : ℕ) : ℂ) • ((commW w)^[r] A * (commW w)^[j - r] B) := by
  ext x y
  rw [sd_iter_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.mul_apply, sd_iter_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ((w x - w y : ℝ) : ℂ) = ((w x - w a : ℝ) : ℂ) + ((w a - w y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- `∂` commutes with right multiplication by a diagonal. -/
private theorem sd_iter_mul_diag (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ)
    (e : Site l → ℂ) (j : ℕ) :
    (commW w)^[j] (M * diagonal e) = (commW w)^[j] M * diagonal e := by
  ext x y
  simp only [sd_iter_apply, Matrix.mul_diagonal]
  ring

/-- `∂` commutes with left multiplication by a diagonal. -/
private theorem sd_iter_diag_mul (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ)
    (e : Site l → ℂ) (j : ℕ) :
    (commW w)^[j] (diagonal e * M) = diagonal e * (commW w)^[j] M := by
  ext x y
  simp only [sd_iter_apply, Matrix.diagonal_mul]
  ring

/-- `∂` commutes with negation. -/
private theorem sd_iter_neg (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (j : ℕ) :
    (commW w)^[j] (-M) = -(commW w)^[j] M := by
  ext x y
  simp only [sd_iter_apply, Matrix.neg_apply]
  ring

/-! ### Finite sums -/

/-- `|∑ f|² ≤ #s ∑ |f|²`. -/
private theorem sd_norm_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) fun i => ‖f i‖
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact this

/-- `‖∑ v_k‖₂² ≤ #s ∑ ‖v_k‖₂²`. -/
private theorem sd_sqSum_sum {ι : Type*} (s : Finset ι) (v : ι → Site l → ℂ) :
    sqSum (∑ k ∈ s, v k) ≤ s.card * ∑ k ∈ s, sqSum (v k) := by
  unfold sqSum
  simp only [Finset.sum_apply]
  calc ∑ x, ‖∑ k ∈ s, v k x‖ ^ 2 ≤ ∑ x, (s.card : ℝ) * ∑ k ∈ s, ‖v k x‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => sd_norm_sum_sq s _
    _ = s.card * ∑ k ∈ s, ∑ x, ‖v k x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- `‖c v‖₂² = |c|²‖v‖₂²`. -/
private theorem sd_sqSum_smul (c : ℂ) (v : Site l → ℂ) : sqSum (c • v) = ‖c‖ ^ 2 * sqSum v := by
  unfold sqSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- `‖v‖₂² ≥ 0`. -/
private theorem sd_sqSum_nonneg (v : Site l → ℂ) : 0 ≤ sqSum v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The binomial coefficients are at most `2^j`. -/
private theorem sd_choose_le (j r : ℕ) : ‖((j.choose r : ℕ) : ℂ)‖ ≤ 2 ^ j := by
  rw [Complex.norm_natCast]
  exact_mod_cast Nat.choose_le_two_pow j r

/-! ### The objects at a frozen state -/

/-- `C'_ab = r_a G''_ab r_b`, `r = √(hy)`, where `C'`, `G''` are `C`, `G'` (direct) or `Cᴴ`,
`G'ᴴ` (reverse). -/
private theorem sd_C_eq (d : RespData l) (hh : 0 ≤ d.h) (hm : d.m ≠ 0) (rev : Bool)
    (a b : Site l) :
    (if rev then d.Cᴴ else d.C) a b = ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) *
      (if rev then (gPr d)ᴴ else gPr d) a b * ((Real.sqrt (d.h * d.y b) : ℝ) : ℂ) := by
  have hhm : (d.h : ℂ) * (d.m : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    exact div_mul_cancel₀ _ hm
  have hs : ((Real.sqrt d.h : ℝ) : ℂ) * ((Real.sqrt d.h : ℝ) : ℂ) = (d.h : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
  cases rev
  · simp only [Bool.false_eq_true, ite_false, RespData.C, of_apply, gPr, Matrix.smul_apply,
      smul_eq_mul]
    rw [Real.sqrt_mul hh, Real.sqrt_mul hh]
    push_cast
    rw [← hhm, ← hs]
    ring
  · simp only [ite_true, conjTranspose_apply, RespData.C, of_apply, gPr, Matrix.smul_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [Real.sqrt_mul hh, Real.sqrt_mul hh]
    push_cast
    rw [← hhm, ← hs]
    ring

/-- `C_r^{op}v = R₀ G''_r R₀ v`: the entries of `∂^rC'` applied to a vector. -/
private theorem sd_cOp_apply (d : RespData l) (hh : 0 ≤ d.h) (hm : d.m ≠ 0) (φ : Site l → ℝ)
    (r : ℕ) (rev : Bool) (v : Site l → ℂ) (x : Site l) :
    (cOp d φ r rev *ᵥ v) x = ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      (gj d (lipW d φ) r rev *ᵥ fun a => ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * v a) x := by
  simp only [cOp, gj, mulVec, dotProduct, sd_iter_apply, sd_C_eq d hh hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `⟨a, ∂^rM v⟩ = (−1)^r ⟨∂^r(Mᴴ) a, v⟩`. -/
private theorem sd_pair_iter (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (r : ℕ)
    (a v : Site l → ℂ) :
    ∑ x, star (a x) * ((commW w)^[r] M *ᵥ v) x =
      (-1) ^ r * ∑ y, star (((commW w)^[r] Mᴴ *ᵥ a) y) * v y := by
  simp only [mulVec, dotProduct, sd_iter_apply, star_sum, star_mul', conjTranspose_apply,
    star_star]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have e1 : star (((w y - w x : ℝ) : ℂ) ^ r) = (-1) ^ r * ((w x - w y : ℝ) : ℂ) ^ r := by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← mul_pow]
    push_cast
    ring
  rw [e1]
  have e2 : ((-1 : ℂ)) ^ r * (-1) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (-(star (a x) * ((w x - w y : ℝ) : ℂ) ^ r * M x y * v y)) * e2

/-- `η*G''_r(R₀y) = (−1)^r ⟨z_r(η), y⟩`, `z_r(η)` taken in the opposite orientation. -/
private theorem sd_pair_gj (d : RespData l) (φ : Site l → ℝ) (r : ℕ) (rev : Bool)
    (η y : Site l → ℂ) :
    ∑ x, star (η x) * (gj d (lipW d φ) r rev *ᵥ
        fun a => ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * y a) x =
      (-1) ^ r * ∑ a, star (zj d (lipW d φ) r (!rev) η a) * y a := by
  have hK : (if rev then (gPr d)ᴴ else gPr d)ᴴ = if !rev then (gPr d)ᴴ else gPr d := by
    cases rev <;> simp
  unfold gj
  rw [sd_pair_iter, hK]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [zj, gj, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- `⟨a, C_r^{op}v⟩ = (−1)^r ⟨C_r^{op′}a, v⟩`, `C_r^{op′}` in the opposite orientation. -/
private theorem sd_pair_cOp (d : RespData l) (φ : Site l → ℝ) (r : ℕ) (rev : Bool)
    (a v : Site l → ℂ) :
    ∑ x, star (a x) * (cOp d φ r rev *ᵥ v) x =
      (-1) ^ r * ∑ y, star ((cOp d φ r (!rev) *ᵥ a) y) * v y := by
  have hK : (if rev then d.Cᴴ else d.C)ᴴ = if !rev then d.Cᴴ else d.C := by
    cases rev <;> simp
  unfold cOp
  rw [sd_pair_iter, hK]

/-! ### Noise and drift of `G'_jξ` along the states -/

section Gen

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}

/-- The noise of `(G'_jξ)_x` in the direction `i`: `−∑_r binom(j,r) (G''_r R₀(Ξ'_i ⊙ z_{j−r}))_x`,
`Ξ' = Ξ` (direct) or `Ξ̄` (reverse), by the Leibniz rule for `∂^j(G'[hyΞ_i]G')`. -/
private theorem sd_noise (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    {d : RespData l} (hd : stateData' H0 E γ (Z, s) = d) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (x i : Site l) :
    noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i =
      -∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) *
        (gj d (lipW d φ) r rev *ᵥ fun a => ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) *
          ((if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a)) x := by
  rw [gEnt_noise H0 E γ Z s hH hγ hp, hd]
  have hh : 0 ≤ d.h := by
    rw [← hd]
    exact (div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.2 hγ)).le
  have hy : ∀ a, 0 ≤ d.y a := fun a => by
    rw [← hd]
    exact (commOps_root hH hγ hp).2.2.2.2.1.2.2 a |>.le
  set K : Matrix (Site l) (Site l) ℂ := if rev then (gPr d)ᴴ else gPr d with hK
  set e : Site l → ℂ := fun a => ((d.h * d.y a : ℝ) : ℂ) * (if rev then star (d.ξ i a) else d.ξ i a)
    with he
  have hN : (if rev then (noiseG d i)ᴴ else noiseG d i) = -(K * diagonal e * K) := by
    cases rev
    · rfl
    · simp only [ite_true, hK, he, noiseG, conjTranspose_neg, conjTranspose_mul,
        diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2
      refine congrArg (· * (gPr d)ᴴ) (congrArg diagonal (funext fun a => ?_))
      simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [hN, sd_iter_neg, sd_leib, Matrix.neg_mulVec, Matrix.sum_mulVec, Pi.neg_apply,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, sd_iter_mul_diag, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 2
  funext a
  rw [mulVec_diagonal]
  simp only [he, zj, gj]
  have hs : ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) * ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) =
      ((d.h * d.y a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hh (hy a))]
  rw [← hs]
  ring

/-- The drift of `(G'_jξ)_x` beyond `−(j/2)(G'_jξ)_x`:
`∑_r binom(j,r) (G''_r R₀ ∑_t binom(j−r,t) ∂^tV₁′ z_{j−r−t})_x`, by the Leibniz rule for
`∂^j(G'R₀V₁R₀G')`. -/
private theorem sd_drift (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ)
    (x : Site l) :
    ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x =
      ∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) *
        (gj d (lipW d φ) r rev *ᵥ fun a => ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) *
          (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
            (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) a) x := by
  set K : Matrix (Site l) (Site l) ℂ := if rev then (gPr d)ᴴ else gPr d with hK
  set V : Matrix (Site l) (Site l) ℂ := if rev then d.Vcᴴ else d.Vc with hV
  have hR : (rootR d)ᴴ = rootR d := by
    simp only [rootR, diagonal_conjTranspose]
    congr 1
    funext a
    simp [Complex.conj_ofReal]
  have hD : (if rev then (driftG d)ᴴ else driftG d) = (K * rootR d) * (V * (rootR d * K)) := by
    cases rev
    · simp only [Bool.false_eq_true, ite_false, hK, hV, driftG, Matrix.mul_assoc]
    · simp only [ite_true, hK, hV, driftG, conjTranspose_mul, hR, Matrix.mul_assoc]
  rw [hD, sd_leib, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, rootR, sd_iter_mul_diag, ← mulVec_mulVec,
    ← mulVec_mulVec, sd_leib, Matrix.sum_mulVec]
  congr 2
  funext a
  rw [mulVec_diagonal, Finset.sum_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, sd_iter_diag_mul, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 2
  funext b
  rw [mulVec_diagonal]
  rfl

end Gen

/-! ### Facts at a gapped state -/

/-- `ρ` is symmetric. -/
private theorem sd_rho_symm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  unfold RespData.rho torusDist cyclicDist
  rw [min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]

/-- `ρ ≥ 0`. -/
private theorem sd_rho_nonneg (d : RespData l) (a b : Site l) : 0 ≤ d.rho a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- For a 1-Lipschitz `φ`, `|w_x − w_y| ≤ ρ_xy` with `w = √h φ`. -/
private theorem sd_lip {d : RespData l} {φ : Site l → ℝ} (hφ : IsLip φ) (x y : Site l) :
    |lipW d φ x - lipW d φ y| ≤ d.rho x y := by
  have e : lipW d φ x - lipW d φ y = Real.sqrt d.h * (φ x - φ y) := by unfold lipW; ring
  rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), RespData.rho, mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ x y) (Real.sqrt_nonneg _)

/-- The facts of a gapped state used below: positivity, `m = 1/γ`, the rows
`∑_b |C_ab|² = 𝔪c_a`, the symmetry of `C`, `Ξ = Z − υ`, `|C_ab|² = 𝔪c_ac_bD_ab`, and the
white-noise bounds (5.14) for `Ξ` (either orientation) and for `υ`. -/
private theorem sd_facts {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ) {d : RespData l}
    (hd : stateData' H0 E γ (Z, s) = d) {q : ℝ} (hq : 0 ≤ q ∧ q < 1)
    (hgap : OpNormLe (analyticQ d.G d.β) q) :
    0 < d.h ∧ (∀ a, 0 < d.y a) ∧ (∀ a, 0 < d.mass a) ∧ d.m = 1 / γ ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) ∧ (∀ a b, d.C a b = d.C b a) ∧
      (∀ i, d.ξ i = d.Zdir i - d.u i) ∧
      (∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b) ∧
      (∀ (rev : Bool) (A : Site l → ℂ),
        ∑ i, ‖∑ a, A a * (if rev then star (d.ξ i a) else d.ξ i a)‖ ^ 2 ≤
          γ / (1 - q) ^ 2 * ∑ a, ‖A a‖ ^ 2 / d.mass a) ∧
      (∀ f : Site l → ℝ, ∑ i, (∑ a, f a * (d.u i a).im) ^ 2 ≤
          γ * q ^ 2 / (1 - q) ^ 2 * ∑ a, f a ^ 2 / d.mass a) := by
  subst hd
  obtain ⟨hherm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  obtain ⟨hCT, -, -, -, -, hrow, hmass, -, hdet, -⟩ := resp_markov hherm hreal d hm hβ hν hG hq hgap
  obtain ⟨hw1, hw2, -, -⟩ := resp_white hherm hreal d hm hβ hν hG hq hgap
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hmγ : d.m = 1 / γ := rfl
  have hCab : ∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := fun a b => by
    unfold RespData.D
    have : 0 < d.m * d.mass a * d.mass b := mul_pos (mul_pos hm (hc a)) (hc b)
    rw [mul_div_cancel₀ _ this.ne']
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨hh, hy, hc, hmγ, fun a => ?_, fun a b => ?_, fun i => ?_, hCab, fun rev A => ?_,
    fun f => ?_⟩
  · have := hrow a
    rw [Finset.sum_congr rfl fun b _ => hCab a b]
    calc ∑ b, d.m * d.mass a * d.mass b * d.D a b = d.m * d.mass a * ∑ b, d.mass b * d.D a b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = d.m * d.mass a := by rw [this, mul_one]
  · rw [← transpose_apply d.C a b, hCT]
  · have hS : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet
    have h3 : d.S *ᵥ ((1 - d.Qd) *ᵥ d.Zdir i) = d.Zdir i := by
      rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub] at h3
    have e : d.S *ᵥ d.Zdir i = d.Zdir i + (d.S * d.Qd) *ᵥ d.Zdir i := by
      rw [← Matrix.mulVec_mulVec]
      nth_rewrite 2 [← h3]
      abel
    simp only [RespData.ξ, RespData.u, sub_neg_eq_add]
    exact e
  · have key : ∀ B : Site l → ℂ, ∑ i, ‖∑ a, B a * d.ξ i a‖ ^ 2 ≤
        γ / (1 - q) ^ 2 * ∑ a, ‖B a‖ ^ 2 / d.mass a := fun B => by
      have := hw1 fun a => B a / (d.mass a : ℂ)
      have e1 : ∀ i, ∑ a, (d.mass a : ℂ) * (B a / (d.mass a : ℂ)) * d.ξ i a =
          ∑ a, B a * d.ξ i a := fun i => Finset.sum_congr rfl fun a _ => by
        have : (d.mass a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc a).ne'
        field_simp
      have e2 : ∑ a, d.mass a * ‖B a / (d.mass a : ℂ)‖ ^ 2 = ∑ a, ‖B a‖ ^ 2 / d.mass a :=
        Finset.sum_congr rfl fun a _ => by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hc a).le]
          have := (hc a).ne'
          field_simp
      simp only [e1, e2] at this
      refine this.trans_eq ?_
      rw [hmγ]
      field_simp
    cases rev
    · simpa using key A
    · change ∑ i, ‖∑ a, A a * star (d.ξ i a)‖ ^ 2 ≤ _
      have e : ∀ i, ‖∑ a, A a * star (d.ξ i a)‖ = ‖∑ a, star (A a) * d.ξ i a‖ := fun i => by
        rw [← norm_star, star_sum]
        simp only [star_mul', star_star]
      rw [Finset.sum_congr rfl fun i _ => by rw [e i]]
      refine (key _).trans_eq ?_
      simp only [norm_star]
  · have := hw2 fun a => ((f a / d.mass a : ℝ) : ℂ)
    have e1 : ∀ i, (∑ a, f a * (d.u i a).im) ^ 2 ≤
        ‖∑ a, (d.mass a : ℂ) * ((f a / d.mass a : ℝ) : ℂ) * d.u i a‖ ^ 2 := fun i => by
      have e : (∑ a, (d.mass a : ℂ) * ((f a / d.mass a : ℝ) : ℂ) * d.u i a).im =
          ∑ a, f a * (d.u i a).im := by
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (hc a).ne', Complex.im_ofReal_mul]
      rw [← e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have e2 : ∑ a, d.mass a * ‖((f a / d.mass a : ℝ) : ℂ)‖ ^ 2 = ∑ a, f a ^ 2 / d.mass a :=
      Finset.sum_congr rfl fun a _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have := (hc a).ne'
        field_simp
    rw [e2] at this
    refine (Finset.sum_le_sum fun i _ => e1 i).trans (this.trans_eq ?_)
    rw [hmγ]
    field_simp

/-! ### The weighted norms `‖·‖_{4,c}` and `‖·‖_{4/3,c}` -/

/-- `‖v‖_{4,c}⁴ = ∑ |v_a|⁴/c_a`. -/
private theorem sd_w4_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 4 = ∑ a, ‖v a‖ ^ 4 / c a := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖v a‖ ^ (4 : ℝ) = ‖v a‖ ^ 4 / c a := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hS : 0 ≤ ∑ a, ‖v a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rw [wNorm, Finset.sum_congr rfl fun a _ => e a, ← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖v‖_{4,c} ≥ 0`. -/
private theorem sd_w4_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    0 ≤ wNorm 4 c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖v‖_{4,c}² = (∑ |v_a|⁴/c_a)^{1/2}`. -/
private theorem sd_w4_sq {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (v : Site l → ℂ) :
    wNorm 4 c v ^ 2 = Real.sqrt (∑ a, ‖v a‖ ^ 4 / c a) := by
  rw [← sd_w4_pow hc, show 4 = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]

/-- Cauchy–Schwarz: `∑ |p_a|²|q_a|²/c_a ≤ ‖p‖_{4,c}²‖q‖_{4,c}²`. -/
private theorem sd_cs4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (p q : Site l → ℂ) :
    ∑ a, ‖p a‖ ^ 2 * ‖q a‖ ^ 2 / c a ≤ wNorm 4 c p ^ 2 * wNorm 4 c q ^ 2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖p a‖ ^ 2 / Real.sqrt (c a))
    fun a => ‖q a‖ ^ 2 / Real.sqrt (c a)
  have hs : ∀ a, Real.sqrt (c a) ^ 2 = c a := fun a => Real.sq_sqrt (hc a).le
  have hs' : ∀ a, Real.sqrt (c a) * Real.sqrt (c a) = c a := fun a => Real.mul_self_sqrt (hc a).le
  simp only [div_pow, hs, div_mul_div_comm, hs', ← pow_mul] at h
  rw [sd_w4_sq hc, sd_w4_sq hc]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  ring

/-- `‖|z|²z/c‖_{4/3,c}⁴ = (∑ |z_a|⁴/c_a)³`. -/
private theorem sd_w43_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (z : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => ((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a) ^ 4 =
      (∑ a, ‖z a‖ ^ 4 / c a) ^ 3 := by
  have e : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) *
      ‖((‖z a‖ ^ 2 / c a : ℝ) : ℂ) * z a‖ ^ (4 / 3 : ℝ) = ‖z a‖ ^ 4 / c a := fun a => by
    have hca := hc a
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) hca.le),
      div_mul_eq_mul_div, ← pow_succ, Real.div_rpow (by positivity) hca.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    have h1 : ((2 + 1 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h1, Real.rpow_natCast, mul_div_assoc', mul_comm, mul_div_assoc, ← Real.rpow_sub hca,
      show (1 - (4 / 3 : ℝ) / 2 - 4 / 3) = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have hS : 0 ≤ ∑ a, ‖z a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  rw [wNorm, Finset.sum_congr rfl fun a _ => e a, ← Real.rpow_natCast, ← Real.rpow_mul hS,
    ← Real.rpow_natCast]
  norm_num

/-- `‖∑ v_k‖_{4,c}² ≤ #s ∑ ‖v_k‖_{4,c}²`. -/
private theorem sd_w4_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {ι : Type*} (s : Finset ι)
    (v : ι → Site l → ℂ) :
    wNorm 4 c (∑ k ∈ s, v k) ^ 2 ≤ s.card * ∑ k ∈ s, wNorm 4 c (v k) ^ 2 := by
  have h0 : 0 ≤ (s.card : ℝ) * ∑ k ∈ s, wNorm 4 c (v k) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  refine (pow_le_pow_iff_left₀ (sq_nonneg _) h0 two_ne_zero).1 ?_
  rw [← pow_mul, sd_w4_pow hc]
  simp only [Finset.sum_apply]
  have hpt : ∀ a, ‖∑ k ∈ s, v k a‖ ^ 4 / c a ≤
      (s.card : ℝ) ^ 2 * ∑ k ∈ s, ∑ k' ∈ s, ‖v k a‖ ^ 2 * ‖v k' a‖ ^ 2 / c a := fun a => by
    have h1 := sd_norm_sum_sq s fun k => v k a
    have h2 : ‖∑ k ∈ s, v k a‖ ^ 4 ≤ ((s.card : ℝ) * ∑ k ∈ s, ‖v k a‖ ^ 2) ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) h1 2
    have e : ((s.card : ℝ) * ∑ k ∈ s, ‖v k a‖ ^ 2) ^ 2 / c a =
        (s.card : ℝ) ^ 2 * ∑ k ∈ s, ∑ k' ∈ s, ‖v k a‖ ^ 2 * ‖v k' a‖ ^ 2 / c a := by
      rw [mul_pow, sq (∑ k ∈ s, ‖v k a‖ ^ 2), Finset.sum_mul_sum, mul_div_assoc, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_div]
    rw [← e]
    exact div_le_div_of_nonneg_right h2 (hc a).le
  refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hk : ∀ k ∈ s, ∑ a, ∑ k' ∈ s, ‖v k a‖ ^ 2 * ‖v k' a‖ ^ 2 / c a ≤
      ∑ k' ∈ s, wNorm 4 c (v k) ^ 2 * wNorm 4 c (v k') ^ 2 := fun k _ => by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k' _ => sd_cs4 hc _ _
  calc (s.card : ℝ) ^ 2 * ∑ k ∈ s, ∑ a, ∑ k' ∈ s, ‖v k a‖ ^ 2 * ‖v k' a‖ ^ 2 / c a
      ≤ (s.card : ℝ) ^ 2 * ∑ k ∈ s, ∑ k' ∈ s, wNorm 4 c (v k) ^ 2 * wNorm 4 c (v k') ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk) (sq_nonneg _)
    _ = ((s.card : ℝ) * ∑ k ∈ s, wNorm 4 c (v k) ^ 2) ^ 2 := by
        rw [mul_pow, sq (∑ k ∈ s, _), Finset.sum_mul_sum]

/-- `‖tv‖_{4,c}² = |t|²‖v‖_{4,c}²`. -/
private theorem sd_w4_smul {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (t : ℂ) (v : Site l → ℂ) :
    wNorm 4 c (t • v) ^ 2 = ‖t‖ ^ 2 * wNorm 4 c v ^ 2 := by
  refine (pow_left_inj₀ (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    two_ne_zero).1 ?_
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, sd_w4_pow hc, sd_w4_pow hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring

omit [NeZero l] in
/-- For `Q = ‖·‖₂²` or `‖·‖_{4,c}²`: `Q(∑_r binom(j,r) v_r) ≤ (j+1)4^j ∑_r Q(v_r)`. -/
private theorem sd_Q_binom (Q : (Site l → ℂ) → ℝ)
    (hsum : ∀ (s : Finset ℕ) (v : ℕ → Site l → ℂ), Q (∑ k ∈ s, v k) ≤ s.card * ∑ k ∈ s, Q (v k))
    (hsmul : ∀ (t : ℂ) (v : Site l → ℂ), Q (t • v) = ‖t‖ ^ 2 * Q v)
    (hQ0 : ∀ v, 0 ≤ Q v) (j : ℕ) (v : ℕ → Site l → ℂ) :
    Q (∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • v r) ≤
      ((j : ℝ) + 1) * 4 ^ j * ∑ r ∈ Finset.range (j + 1), Q (v r) := by
  refine (hsum _ _).trans ?_
  rw [Finset.card_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [hsmul]
  have h3 : ‖((j.choose r : ℕ) : ℂ)‖ ^ 2 ≤ 4 ^ j := by
    calc _ ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (sd_choose_le j r) 2
      _ = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 := mul_le_mul_of_nonneg_right h3 (hQ0 (v r))
  have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h5 hj
  push_cast
  linarith

omit [NeZero l] in
/-- `Q(∑_r binom(j,r) v_r) ≤ (j+1)²4^j T` when each `Q(v_r) ≤ T`. -/
private theorem sd_Q_binom_le (Q : (Site l → ℂ) → ℝ)
    (hsum : ∀ (s : Finset ℕ) (v : ℕ → Site l → ℂ), Q (∑ k ∈ s, v k) ≤ s.card * ∑ k ∈ s, Q (v k))
    (hsmul : ∀ (t : ℂ) (v : Site l → ℂ), Q (t • v) = ‖t‖ ^ 2 * Q v)
    (hQ0 : ∀ v, 0 ≤ Q v) (j : ℕ) (v : ℕ → Site l → ℂ) {T : ℝ} (h : ∀ r ≤ j, Q (v r) ≤ T) :
    Q (∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • v r) ≤
      ((j : ℝ) + 1) ^ 2 * 4 ^ j * T := by
  refine (sd_Q_binom Q hsum hsmul hQ0 j v).trans ?_
  have := Finset.sum_le_sum fun r hr => h r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have h4 : (0 : ℝ) ≤ ((j : ℝ) + 1) * 4 ^ j := by positivity
  calc ((j : ℝ) + 1) * 4 ^ j * ∑ r ∈ Finset.range (j + 1), Q (v r)
      ≤ ((j : ℝ) + 1) * 4 ^ j * (((j + 1 : ℕ) : ℝ) * T) := mul_le_mul_of_nonneg_left this h4
    _ = ((j : ℝ) + 1) ^ 2 * 4 ^ j * T := by push_cast; ring


/-! ### Positivity of `B_s` and the feedback bounds -/

/-- `R_s(ξ) = Im ξ*G'ξ ≥ 0` and `B_s(ξ) > 0` for `κ > 0`, `ξ ≠ 0`, at a gapped state. -/
private theorem sd_srcB_pos {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) {κ : ℝ} (hκ : 0 < κ)
    {ξ : Site l → ℂ} (hξ : ξ ≠ 0) : 0 < srcB d κ ξ := by
  obtain ⟨-, hskew, -, -, -, -, -, -, -, -⟩ := resp_markov hH hHr d hm hβ hν hG hq hgap
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hr : ∀ a, 0 < Real.sqrt (d.h * d.y a) := fun a => Real.sqrt_pos.2 (mul_pos hh (hy a))
  set v : Site l → ℂ := fun a => ξ a / ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) with hv
  have hR : srcR d ξ = (star v ⬝ᵥ (d.C *ᵥ v)).im := by
    unfold srcR
    congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum, hv, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have := sd_C_eq d hh.le hm.ne' false a b
    simp only [Bool.false_eq_true, ite_false] at this
    rw [this]
    have ha : ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr a).ne'
    have hb : ((Real.sqrt (d.h * d.y b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr b).ne'
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
  have hR0 : 0 ≤ srcR d ξ := by
    rw [hR]
    set z := star v ⬝ᵥ (d.C *ᵥ v)
    have hadj : star z = star v ⬝ᵥ (d.Cᴴ *ᵥ v) := by
      simp only [z]
      rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
    have e : z - star z = (2 * Complex.I) * (star v ⬝ᵥ ((d.C * d.Cᴴ) *ᵥ v)) := by
      rw [hadj, ← dotProduct_sub, ← Matrix.sub_mulVec, hskew, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have e2 : star v ⬝ᵥ ((d.C * d.Cᴴ) *ᵥ v) = ((∑ a, ‖(d.Cᴴ *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
      have e4 : star v ᵥ* d.C = star (d.Cᴴ *ᵥ v) := by
        rw [star_mulVec, conjTranspose_conjTranspose]
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, e4]
      push_cast
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun a _ => by rw [mul_comm, Complex.mul_conj']
    have e3 := congrArg Complex.im e
    rw [e2, Complex.sub_im, Complex.star_def, Complex.conj_im] at e3
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
      zero_add] at e3
    have : 0 ≤ ∑ a, ‖(d.Cᴴ *ᵥ v) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    linarith
  have hpos : 0 < ∑ a, ‖ξ a‖ ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ
    exact Finset.sum_pos' (fun b _ => sq_nonneg _)
      ⟨a, Finset.mem_univ _, pow_pos (norm_pos_iff.2 ha) 2⟩
  unfold srcB
  have := mul_pos hκ hpos
  linarith

/-- The moment `J_n` is bounded by `J₀ + J_N` for `n ≤ N`. -/
private theorem sd_J_split {d : RespData l} (hh : 0 ≤ d.h) {n N : ℕ}
    (hnN : n ≤ N) : d.J n ≤ d.J 0 + d.J N := by
  refine ciSup_le fun a => ?_
  have hb0 := le_ciSup (Finite.bddAbove_range
    (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)) a
  have hbN := le_ciSup (Finite.bddAbove_range
    (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * N) * d.D a b ^ 2)) a
  refine le_trans ?_ (add_le_add hb0 hbN)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hρ := sd_rho_nonneg d a b
  have hpow : d.rho a b ^ (2 * n) ≤ d.rho a b ^ (2 * 0) + d.rho a b ^ (2 * N) := by
    rcases le_total (d.rho a b) 1 with h | h
    · have := pow_le_one₀ (n := 2 * n) hρ h
      have := pow_nonneg hρ (2 * N)
      simp only [mul_zero, pow_zero]
      linarith
    · have := pow_le_pow_right₀ h (by omega : 2 * n ≤ 2 * N)
      simp only [mul_zero, pow_zero]
      linarith
  have hw : 0 ≤ d.mass b * d.D a b ^ 2 := mul_nonneg (mul_nonneg hh (sq_nonneg _)) (sq_nonneg _)
  nlinarith

/-- (7.5) and (7.7) at a guarded state: `∑_i |υ_i(a)|² ≤ Cγ` and `|v_a| ≤ C√γ`, with `C`
fixed after the guard and the schedule. -/
private theorem sd_feedback (gp : GuardPar) (sc : Schedule) (δ Amin : ℝ) (hv : sc.Valid δ Amin)
    (hq0 : 0 ≤ gp.q) (hq1 : gp.q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (G : Spatial.CellGrid l), RealSym H0 → 0 < γ →
      (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      (∀ a, ∑ i, ‖(stateData' H0 E γ (Z, s)).u i a‖ ^ 2 ≤ C * γ) ∧
        ∀ a, ‖(stateData' H0 E γ (Z, s)).v a‖ ≤ C * Real.sqrt γ := by
  obtain ⟨hk600, horders, hδ, hdk, -⟩ := hv
  obtain ⟨Cf, hCf, hf⟩ := probe_feedback gp.q (max 1 gp.J) (max 1 gp.J + 4 / δ ^ (4 * sc.k))
    gp.KV ⟨hq0, hq1⟩ (le_max_left _ _)
  have h1q : 0 < 1 - gp.q := by linarith
  refine ⟨Cf + max 1 gp.J / (1 - gp.q) ^ 2, by positivity, ?_⟩
  intro l _ H0 E γ s Z G hH hγ hp hg hM
  obtain ⟨hherm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  have hh : 0 ≤ d.h := (div_pos hβ hm).le
  have hk : sc.k ∈ sc.orders := by
    rcases horders with h | h <;> rw [h] <;> simp
  have hJ2 : d.J (2 * sc.k) ≤ 4 / δ ^ (4 * sc.k) := by
    have h1 := hM.1 sc.k hk
    rw [hdk] at h1
    rw [le_div_iff₀ (pow_pos hδ _)]
    linarith
  have hJ0 : d.J 0 ≤ max 1 gp.J := hg.2.1.trans (le_max_right _ _)
  have hJ60 : d.J 60 ≤ max 1 gp.J + 4 / δ ^ (4 * sc.k) :=
    (sd_J_split hh (by omega : 60 ≤ 2 * sc.k)).trans (add_le_add hJ0 hJ2)
  obtain ⟨hu, -, ⟨t₁, t₂, ht₂, ht, hv1, -⟩, -⟩ := hf l (respHam' H0 Z) E d hherm hreal hβ hm hν hG
    hg.1 hJ0 hJ60 hg.2.2.2.2.1
  have hmγ : d.m = 1 / γ := rfl
  have hsγ : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  refine ⟨fun a => (hu a).trans ?_, fun a => (hv1 a).trans ?_⟩
  · rw [hmγ]
    have h2 : max 1 gp.J / ((1 - gp.q) ^ 2 * (1 / γ)) = max 1 gp.J / (1 - gp.q) ^ 2 * γ := by
      field_simp
    rw [h2]
    have : 0 ≤ Cf * γ := by positivity
    nlinarith
  · have hm' : Real.sqrt d.m = (Real.sqrt γ)⁻¹ := by
      rw [hmγ, one_div, Real.sqrt_inv]
    rw [hm', div_inv_eq_mul] at ht
    have : 0 ≤ max 1 gp.J / (1 - gp.q) ^ 2 * Real.sqrt γ := by positivity
    nlinarith

/-! ### The norms of the sources in the coordinates `z = R₀G'ξ` -/

/-- `|tg|² = t²|g|²` for real `t`. -/
private theorem sd_nsq (t : ℝ) (g : ℂ) : ‖(t : ℂ) * g‖ ^ 2 = t ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `Re(conj(tg)(tn)) = t² Re(conj(g)n)` for real `t`. -/
private theorem sd_re (t : ℝ) (g n : ℂ) :
    (star ((t : ℂ) * g) * ((t : ℂ) * n)).re = t ^ 2 * (star g * n).re := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal,
    show (t : ℂ) * (starRingEnd ℂ) g * ((t : ℂ) * n) = ((t ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) g * n)
      by push_cast; ring,
    Complex.re_ofReal_mul]

/-- `Re(conj(g)(−(j/2)g + δ)) = −(j/2)|g|² + Re(conj(g)δ)`. -/
private theorem sd_re_drift (j : ℕ) (g δ : ℂ) :
    (star g * (-((j : ℂ) / 2) * g + δ)).re = -((j : ℝ) / 2) * ‖g‖ ^ 2 + (star g * δ).re := by
  rw [mul_add, Complex.add_re,
    show star g * (-((j : ℂ) / 2) * g) = ((-((j : ℝ) / 2) : ℝ) : ℂ) * (star g * g) by
      push_cast; ring,
    Complex.star_def, Complex.conj_mul', Complex.re_ofReal_mul]
  norm_cast

section Ident

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ s : ℝ} {Z : Site l → ℝ}

/-- The generator and the bracket rate of `N_j = ‖z_j‖₂²` in the coordinates
`z = z_j`, `R₀n_i` (noise) and `R₀δ` (the drift beyond `−(j/2)G'_jξ`). -/
private theorem sd_N_eq (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    {d : RespData l} (hd : stateData' H0 E γ (Z, s) = d) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) :
    genAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s =
        ∑ x, ((-1 - (j : ℝ) + (d.v x).im) * ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 +
          2 * (star (zj d (lipW d φ) j rev ξ x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
            ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x)).re +
          (∑ i, ‖((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i‖ ^ 2) +
          2 * ∑ i, (d.u i x).im * (star (zj d (lipW d φ) j rev ξ x) *
            (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
              noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i)).re) ∧
      bracketAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s =
        ∑ i, (∑ x, ((d.u i x).im * ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 +
          2 * (star (zj d (lipW d φ) j rev ξ x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i)).re)) ^ 2 := by
  obtain ⟨hg, hb⟩ := srcN_genAt H0 E γ Z s hH hγ hp φ j rev ξ
  have hgen := gEnt_gen H0 E γ Z s hH hγ hp φ j rev ξ
  rw [hd] at hg hb hgen
  have hh : 0 ≤ d.h := by
    rw [← hd]
    exact (div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.2 hγ)).le
  have hy : ∀ a, 0 ≤ d.y a := fun a => by
    rw [← hd]
    exact (commOps_root hH hγ hp).2.2.2.2.1.2.2 a |>.le
  have hty : ∀ x, Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := fun x =>
    Real.sq_sqrt (mul_nonneg hh (hy x))
  have hz : ∀ x, zj d (lipW d φ) j rev ξ x =
      ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * gEnt H0 E γ φ j rev ξ x (Z, s) := fun x => by
    rw [zj, ← hd]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hgen x, hz x, sd_nsq, sd_re, sd_re_drift]
    simp only [sd_nsq, sd_re]
    rw [← Finset.mul_sum, hty x]
    have : ∑ i, (d.u i x).im * (d.h * d.y x * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) = d.h * d.y x * ∑ i, (d.u i x).im *
        (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  · rw [hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hz x, sd_nsq, sd_re, hty x]
    ring

/-- The generator and the bracket rate of `F_j = ‖z_j‖_{4,c}⁴` in the coordinates
`z = z_j`, `R₀n_i` (noise) and `R₀δ` (the drift beyond `−(j/2)G'_jξ`). -/
private theorem sd_F_eq (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    {d : RespData l} (hd : stateData' H0 E γ (Z, s) = d) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) :
    genAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s =
        ∑ x, (-(1 + 2 * (j : ℝ)) * ‖zj d (lipW d φ) j rev ξ x‖ ^ 4 +
          4 * ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 *
            (star (zj d (lipW d φ) j rev ξ x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
              ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x)).re +
          2 * ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 * (∑ i, ‖((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i‖ ^ 2) +
          ∑ i, (2 * (star (zj d (lipW d φ) j rev ξ x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
              noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i)).re) ^ 2) / d.mass x ∧
      bracketAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s =
        ∑ i, (4 * ∑ x, ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 *
          (star (zj d (lipW d φ) j rev ξ x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i)).re / d.mass x) ^ 2 := by
  obtain ⟨hg, hb⟩ := srcF_genAt H0 E γ Z s hH hγ hp φ j rev ξ
  have hgen := gEnt_gen H0 E γ Z s hH hγ hp φ j rev ξ
  rw [hd] at hg hb hgen
  have hh : 0 < d.h := by
    rw [← hd]
    exact div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.2 hγ)
  have hy : ∀ a, 0 < d.y a := fun a => by
    rw [← hd]
    exact (commOps_root hH hγ hp).2.2.2.2.1.2.2 a
  have hty : ∀ x, Real.sqrt (d.h * d.y x) ^ 2 = d.h * d.y x := fun x =>
    Real.sq_sqrt (mul_nonneg hh.le (hy x).le)
  have hz : ∀ x, zj d (lipW d φ) j rev ξ x =
      ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) * gEnt H0 E γ φ j rev ξ x (Z, s) := fun x => by
    rw [zj, ← hd]
    rfl
  have h4 : ∀ x, ‖zj d (lipW d φ) j rev ξ x‖ ^ 4 =
      (d.h * d.y x) ^ 2 * (‖gEnt H0 E γ φ j rev ξ x (Z, s)‖ ^ 2) ^ 2 := fun x => by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hz x, sd_nsq, hty x]
    ring
  refine ⟨?_, ?_⟩
  · rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hgen x, h4 x, hz x, sd_nsq, sd_re, sd_re_drift]
    simp only [sd_nsq, sd_re]
    rw [← Finset.mul_sum, hty x]
    have e : ∑ i, (2 * (d.h * d.y x * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re)) ^ 2 = (d.h * d.y x) ^ 2 *
        ∑ i, (2 * (star (gEnt H0 E γ φ j rev ξ x (Z, s)) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i).re) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, RespData.mass]
    have := (hy x).ne'
    field_simp
    ring
  · rw [hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hz x, sd_nsq, sd_re, hty x, RespData.mass]
    have := (hy x).ne'
    field_simp

/-- `R₀n_i = −∑_r binom(j,r) C_r^{op}(Ξ'_i ⊙ z_{j−r})`. -/
private theorem sd_M_vec (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    {d : RespData l} (hd : stateData' H0 E γ (Z, s) = d) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (i : Site l) :
    (fun x => ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i) =
      -∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => (if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a) := by
  have hh : 0 ≤ d.h := by
    rw [← hd]
    exact (div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.2 hγ)).le
  have hm : d.m ≠ 0 := by
    rw [← hd]
    exact (one_div_pos.2 hγ).ne'
  funext x
  rw [sd_noise hH hγ hp hd, Pi.neg_apply, Finset.sum_apply, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, sd_cOp_apply d hh hm]
  ring

/-- `R₀δ = ∑_r binom(j,r) C_r^{op}∑_t binom(j−r,t) ∂^tV₁′ z_{j−r−t}`. -/
private theorem sd_D_vec (d : RespData l) (hh : 0 ≤ d.h) (hm : d.m ≠ 0) (φ : Site l → ℝ)
    (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) :
    (fun x => ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
        ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x) =
      ∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        ∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
          (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) := by
  funext x
  rw [sd_drift, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, sd_cOp_apply d hh hm]
  ring

/-- `η*n_iξ = −∑_r binom(j,r)(−1)^r ⟨z_r(η), Ξ'_i ⊙ z_{j−r}(ξ)⟩`. -/
private theorem sd_A_noise (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    {d : RespData l} (hd : stateData' H0 E γ (Z, s) = d) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (η ξ : Site l → ℂ) (i : Site l) :
    ∑ x, star (η x) * noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i =
      -∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) * ((-1) ^ r *
        ∑ a, star (zj d (lipW d φ) r (!rev) η a) *
          ((if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a)) := by
  rw [Finset.sum_congr rfl fun x _ => by rw [sd_noise hH hγ hp hd]]
  have e : ∀ r, ((j.choose r : ℕ) : ℂ) * ((-1) ^ r * ∑ a, star (zj d (lipW d φ) r (!rev) η a) *
      ((if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a)) =
      ∑ x, ((j.choose r : ℕ) : ℂ) * (star (η x) * (gj d (lipW d φ) r rev *ᵥ
        fun a => ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) *
          ((if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a)) x) :=
    fun r => by rw [← sd_pair_gj, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun r _ => e r]
  simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring)

/-- `η*δ = ∑_r binom(j,r)(−1)^r ⟨z_r(η), ∑_t binom(j−r,t) ∂^tV₁′ z_{j−r−t}(ξ)⟩`. -/
private theorem sd_A_drift (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (η ξ : Site l → ℂ) :
    ∑ x, star (η x) * ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x =
      ∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) * ((-1) ^ r *
        ∑ a, star (zj d (lipW d φ) r (!rev) η a) *
          (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
            (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) a) := by
  rw [Finset.sum_congr rfl fun x _ => by rw [sd_drift]]
  have e : ∀ r, ((j.choose r : ℕ) : ℂ) * ((-1) ^ r * ∑ a, star (zj d (lipW d φ) r (!rev) η a) *
      (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
        (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) a) =
      ∑ x, ((j.choose r : ℕ) : ℂ) * (star (η x) * (gj d (lipW d φ) r rev *ᵥ
        fun a => ((Real.sqrt (d.h * d.y a) : ℝ) : ℂ) *
          (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
            (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) a) x) :=
    fun r => by rw [← sd_pair_gj, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun r _ => e r]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring

end Ident

/-! ### The columns of `C_r^{op}` -/

/-- `|(C_r^{op})_{xi}| = |w_x − w_i|^r |C_ix|` for symmetric `C`. -/
private theorem sd_cOp_entry (d : RespData l) (hsym : ∀ a b, d.C a b = d.C b a)
    (φ : Site l → ℝ) (r : ℕ) (rev : Bool) (x i : Site l) :
    ‖cOp d φ r rev x i‖ = |lipW d φ x - lipW d φ i| ^ r * ‖d.C i x‖ := by
  unfold cOp
  rw [sd_iter_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  cases rev
  · simp only [Bool.false_eq_true, ite_false, hsym x i]
  · simp only [ite_true, conjTranspose_apply, norm_star]

/-- The column sums `∑_x |(C_r^{op})_{xi}|² ≤ 𝔪c_i I_{2r}` (`r ≥ 0`), and `= 𝔪c_i` at
`r = 0`. -/
private theorem sd_cOp_col (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, d.C a b = d.C b a)
    (hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a)
    (hCab : ∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b) {φ : Site l → ℝ}
    (hφ : IsLip φ) (rev : Bool) (i : Site l) :
    (∀ r, ∑ x, ‖cOp d φ r rev x i‖ ^ 2 ≤ d.m * d.mass i * d.I (2 * r)) ∧
      ∑ x, ‖cOp d φ 0 rev x i‖ ^ 2 = d.m * d.mass i := by
  refine ⟨fun r => ?_, ?_⟩
  · have hD : ∀ x, 0 ≤ d.D i x := fun x => by
      have := hCab i x
      have h2 : 0 < d.m * d.mass i * d.mass x := mul_pos (mul_pos hm (hc i)) (hc x)
      nlinarith [sq_nonneg ‖d.C i x‖]
    have hpt : ∀ x, ‖cOp d φ r rev x i‖ ^ 2 ≤
        d.m * d.mass i * (d.mass x * (1 + d.rho i x) ^ (2 * r) * d.D i x) := fun x => by
      rw [sd_cOp_entry d hsym, mul_pow, hCab, ← pow_mul, mul_comm r 2]
      have hw : |lipW d φ x - lipW d φ i| ^ (2 * r) ≤ (1 + d.rho i x) ^ (2 * r) := by
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
        rw [sd_rho_symm]
        linarith [sd_lip (d := d) hφ x i]
      have h0 : 0 ≤ d.m * d.mass i * d.mass x * d.D i x :=
        mul_nonneg (mul_pos (mul_pos hm (hc i)) (hc x)).le (hD x)
      calc |lipW d φ x - lipW d φ i| ^ (2 * r) * (d.m * d.mass i * d.mass x * d.D i x)
          ≤ (1 + d.rho i x) ^ (2 * r) * (d.m * d.mass i * d.mass x * d.D i x) :=
            mul_le_mul_of_nonneg_right hw h0
        _ = _ := by ring
    refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range
      (fun a => ∑ b, d.mass b * (1 + d.rho a b) ^ (2 * r) * d.D a b)) i)
      (mul_pos hm (hc i)).le
  · rw [← hrow i]
    exact Finset.sum_congr rfl fun x _ => by rw [sd_cOp_entry d hsym, pow_zero, one_mul]

/-- `∑_x |z_x|²|(C_r^{op})_{xi}|²/(c_x 𝔪c_i) ≤ ‖z‖_{4,c}² J_{2r}^{1/2}`. -/
private theorem sd_cOp_colJ (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (hsym : ∀ a b, d.C a b = d.C b a)
    (hCab : ∀ a b, ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b) {φ : Site l → ℝ}
    (hφ : IsLip φ) (r : ℕ) (rev : Bool) (i : Site l) (z : Site l → ℂ) :
    ∑ x, ‖z x‖ ^ 2 * ‖cOp d φ r rev x i‖ ^ 2 / (d.mass x * (d.m * d.mass i)) ≤
      wNorm 4 d.mass z ^ 2 * Real.sqrt (d.J (2 * r)) := by
  have hD : ∀ x, 0 ≤ d.D i x := fun x => by
    have := hCab i x
    have h2 : 0 < d.m * d.mass i * d.mass x := mul_pos (mul_pos hm (hc i)) (hc x)
    nlinarith [sq_nonneg ‖d.C i x‖]
  have hpt : ∀ x, ‖z x‖ ^ 2 * ‖cOp d φ r rev x i‖ ^ 2 / (d.mass x * (d.m * d.mass i)) ≤
      (‖z x‖ ^ 2 / Real.sqrt (d.mass x)) *
        (Real.sqrt (d.mass x) * (d.rho i x ^ (2 * r) * d.D i x)) := fun x => by
    have hsx : Real.sqrt (d.mass x) ≠ 0 := (Real.sqrt_pos.2 (hc x)).ne'
    have e0 : ‖z x‖ ^ 2 / Real.sqrt (d.mass x) *
        (Real.sqrt (d.mass x) * (d.rho i x ^ (2 * r) * d.D i x)) =
        ‖z x‖ ^ 2 * (d.rho i x ^ (2 * r) * d.D i x) := by
      field_simp
    rw [e0, sd_cOp_entry d hsym, mul_pow, hCab, ← pow_mul, mul_comm r 2]
    have hw : |lipW d φ x - lipW d φ i| ^ (2 * r) ≤ d.rho i x ^ (2 * r) := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      rw [sd_rho_symm]
      exact sd_lip hφ x i
    have hpos : 0 < d.m * d.mass i * d.mass x := mul_pos (mul_pos hm (hc i)) (hc x)
    have e : ‖z x‖ ^ 2 * (|lipW d φ x - lipW d φ i| ^ (2 * r) *
        (d.m * d.mass i * d.mass x * d.D i x)) / (d.mass x * (d.m * d.mass i)) =
        ‖z x‖ ^ 2 * (|lipW d φ x - lipW d φ i| ^ (2 * r) * d.D i x) := by
      have := (hc i).ne'
      have := (hc x).ne'
      have := hm.ne'
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (hD x)) (sq_nonneg _)
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have e1 : ∑ x, (‖z x‖ ^ 2 / Real.sqrt (d.mass x)) ^ 2 = ∑ x, ‖z x‖ ^ 4 / d.mass x :=
    Finset.sum_congr rfl fun x _ => by
      rw [div_pow, Real.sq_sqrt (hc x).le, ← pow_mul]
  have e2 : ∑ x, (Real.sqrt (d.mass x) * (d.rho i x ^ (2 * r) * d.D i x)) ^ 2 =
      ∑ x, d.mass x * d.rho i x ^ (2 * (2 * r)) * d.D i x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by
      rw [mul_pow, Real.sq_sqrt (hc x).le, mul_pow, ← pow_mul]
      ring_nf
  rw [e1, e2, ← sd_w4_sq hc]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_ciSup (Finite.bddAbove_range
    (fun a => ∑ b, d.mass b * d.rho a b ^ (2 * (2 * r)) * d.D a b ^ 2)) i)) (sq_nonneg _)

/-! ### The pairings with the noise -/

/-- From the white-noise bound `∑_i |∑_a A_aX_ia|² ≤ K ∑_a |A_a|²/c_a`: the pairings
`∑_r binom(j,r)(−1)^r ⟨p_r, X_i ⊙ q_r⟩` have
`∑_i |·|² ≤ (j+1)4^j K ∑_r ‖p_r‖_{4,c}²‖q_r‖_{4,c}²`. -/
private theorem sd_white_sum {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (X : Site l → Site l → ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hW : ∀ A : Site l → ℂ, ∑ i, ‖∑ a, A a * X i a‖ ^ 2 ≤
      K * ∑ a, ‖A a‖ ^ 2 / c a) (j : ℕ) (p q : ℕ → Site l → ℂ) :
    ∑ i, ‖∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) * ((-1) ^ r *
        ∑ a, star (p r a) * (X i a * q r a))‖ ^ 2 ≤
      ((j : ℝ) + 1) * 4 ^ j * K * ∑ r ∈ Finset.range (j + 1),
        wNorm 4 c (p r) ^ 2 * wNorm 4 c (q r) ^ 2 := by
  have hpt : ∀ i, ‖∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) * ((-1) ^ r *
      ∑ a, star (p r a) * (X i a * q r a))‖ ^ 2 ≤ ((j : ℝ) + 1) * 4 ^ j *
        ∑ r ∈ Finset.range (j + 1), ‖∑ a, (star (p r a) * q r a) * X i a‖ ^ 2 := fun i => by
    refine (sd_norm_sum_sq _ _).trans ?_
    rw [Finset.card_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h3 : ‖((j.choose r : ℕ) : ℂ)‖ ^ 2 ≤ 4 ^ j := by
      calc _ ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (sd_choose_le j r) 2
        _ = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e : ∑ a, star (p r a) * (X i a * q r a) = ∑ a, (star (p r a) * q r a) * X i a :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow, e]
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖∑ a, star (p r a) * q r a * X i a‖)
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 hj
    push_cast
    linarith
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have h1 := hW fun a => star (p r a) * q r a
  have h2 : ∑ a, ‖star (p r a) * q r a‖ ^ 2 / c a ≤ wNorm 4 c (p r) ^ 2 * wNorm 4 c (q r) ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) (sd_cs4 hc (p r) (q r))
    rw [norm_mul, norm_star, mul_pow]
  have h4 : (0 : ℝ) ≤ ((j : ℝ) + 1) * 4 ^ j := by positivity
  calc ((j : ℝ) + 1) * 4 ^ j * ∑ i, ‖∑ a, star (p r a) * q r a * X i a‖ ^ 2
      ≤ ((j : ℝ) + 1) * 4 ^ j * (K * (wNorm 4 c (p r) ^ 2 * wNorm 4 c (q r) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK)) h4
    _ = _ := by ring

/-- `|⟨p, q⟩| ≤ ‖p‖₂‖q‖₂`. -/
private theorem sd_cs2 (p q : Site l → ℂ) :
    ‖∑ a, star (p a) * q a‖ ≤ Real.sqrt (sqSum p) * Real.sqrt (sqSum q) := by
  refine (norm_sum_le _ _).trans ?_
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖p a‖) fun a => ‖q a‖
  simp only [norm_mul, norm_star]
  exact this

/-! ### The drift remainder and the `υ` part of the noise -/

/-- `(j' + 1)²4^{j'} ≤ (j + 1)²4^j` for `j' ≤ j`. -/
private theorem sd_poly_mono {j' j : ℕ} (h : j' ≤ j) :
    ((j' : ℝ) + 1) ^ 2 * 4 ^ j' ≤ ((j : ℝ) + 1) ^ 2 * 4 ^ j := by
  have h1 : (j' : ℝ) ≤ j := by exact_mod_cast h
  have h2 : (4 : ℝ) ^ j' ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) h
  have h3 : ((j' : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact mul_le_mul h3 h2 (by positivity) (by positivity)

/-- The drift remainder `R₀δ = ∑_r binom C_r^{op}∑_t binom ∂^tV₁′z_{j−r−t}` has `‖·‖₂²` and
`‖·‖_{4,c}²` at most `Tγ HB`, `T = ((j+1)²4^j)²c₁²c₂²`, when `‖C_r^{op}‖_{2→2}`,
`‖C_r^{op}‖_{2→4,c} ≤ c₁`, `‖∂^tV₁′‖ ≤ c₂√γ` and `N_e ≤ HB` for `r, t, e ≤ j`. -/
private theorem sd_drift_bd (d : RespData l) (hc : ∀ a, 0 < d.mass a) (φ : Site l → ℝ) (j : ℕ)
    (rev : Bool) (ξ : Site l → ℂ) {c₁ c₂ γ HB : ℝ} (hγ : 0 ≤ γ)
    (hA : ∀ r ≤ j, OpNormLe (cOp d φ r rev) c₁)
    (hC : ∀ r ≤ j, ∀ x, wNorm 4 d.mass (cOp d φ r rev *ᵥ x) ≤ c₁ * Real.sqrt (sqSum x))
    (hV : ∀ t ≤ j, OpNormLe (vOp d φ t rev) (c₂ * Real.sqrt γ))
    (hN : ∀ e ≤ j, sqSum (zj d (lipW d φ) e rev ξ) ≤ HB) :
    sqSum (∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        ∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
          (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ))) ≤
      (((j : ℝ) + 1) ^ 2 * 4 ^ j) ^ 2 * c₁ ^ 2 * c₂ ^ 2 * γ * HB ∧
    wNorm 4 d.mass (∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        ∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
          (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ))) ^ 2 ≤
      (((j : ℝ) + 1) ^ 2 * 4 ^ j) ^ 2 * c₁ ^ 2 * c₂ ^ 2 * γ * HB := by
  have hHB : 0 ≤ HB := (sd_sqSum_nonneg _).trans (hN 0 (Nat.zero_le _))
  have hP : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 * 4 ^ j := by positivity
  have hY : ∀ r ≤ j, sqSum (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
      (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) ≤
      ((j : ℝ) + 1) ^ 2 * 4 ^ j * (c₂ ^ 2 * γ * HB) := fun r hr => by
    refine (sd_Q_binom_le sqSum (fun s v => sd_sqSum_sum s v) sd_sqSum_smul sd_sqSum_nonneg
      (j - r) _ (T := c₂ ^ 2 * γ * HB) fun t ht => ?_).trans ?_
    · refine (hV t (by omega) _).trans ?_
      rw [mul_pow, Real.sq_sqrt hγ]
      exact mul_le_mul_of_nonneg_left (hN (j - r - t) (by omega)) (by positivity)
    · exact mul_le_mul_of_nonneg_right (sd_poly_mono (Nat.sub_le j r)) (by positivity)
  have hT : ((j : ℝ) + 1) ^ 2 * 4 ^ j * (c₁ ^ 2 * (((j : ℝ) + 1) ^ 2 * 4 ^ j *
      (c₂ ^ 2 * γ * HB))) = (((j : ℝ) + 1) ^ 2 * 4 ^ j) ^ 2 * c₁ ^ 2 * c₂ ^ 2 * γ * HB := by ring
  refine ⟨?_, ?_⟩
  · refine (sd_Q_binom_le sqSum (fun s v => sd_sqSum_sum s v) sd_sqSum_smul sd_sqSum_nonneg j _
      fun r hr => ((hA r hr _).trans (mul_le_mul_of_nonneg_left (hY r hr) (sq_nonneg _)))).trans
      (le_of_eq hT)
  · refine (sd_Q_binom_le (fun v => wNorm 4 d.mass v ^ 2) (fun s v => sd_w4_sum hc s v)
      (sd_w4_smul hc) (fun v => sq_nonneg _) j _ fun r hr => ?_).trans (le_of_eq hT)
    have h1 := hC r hr (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
      (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ))
    have h2 := pow_le_pow_left₀ (sd_w4_nonneg hc _) h1 2
    rw [mul_pow, Real.sq_sqrt (sd_sqSum_nonneg _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hY r hr) (sq_nonneg _))

/-- The `υ` part of the noise, `Q_i = ∑_r binom C_r^{op}(υ'_i ⊙ z_{j−r})`: for `Q = ‖·‖₂²` or
`‖·‖_{4,c}²` with `Q(C_r^{op}x) ≤ c₁²‖x‖₂²`, `∑_i Q(Q_i) ≤ (j+1)²4^j c₁² U HB` when
`∑_i |υ_i(a)|² ≤ U` and `N_e ≤ HB`. -/
private theorem sd_unoise_bd (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (ξ : Site l → ℂ) (Q : (Site l → ℂ) → ℝ)
    (hsum : ∀ (s : Finset ℕ) (v : ℕ → Site l → ℂ), Q (∑ k ∈ s, v k) ≤ s.card * ∑ k ∈ s, Q (v k))
    (hsmul : ∀ (t : ℂ) (v : Site l → ℂ), Q (t • v) = ‖t‖ ^ 2 * Q v)
    (hQ0 : ∀ v, 0 ≤ Q v) {c₁ U HB : ℝ} (hU0 : 0 ≤ U)
    (hQ : ∀ r ≤ j, ∀ x, Q (cOp d φ r rev *ᵥ x) ≤ c₁ ^ 2 * sqSum x)
    (hU : ∀ a, ∑ i, ‖d.u i a‖ ^ 2 ≤ U)
    (hN : ∀ e ≤ j, sqSum (zj d (lipW d φ) e rev ξ) ≤ HB) :
    ∑ i, Q (∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => (if rev then star (d.u i a) else d.u i a) * zj d (lipW d φ) (j - r) rev ξ a)) ≤
      ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * U * HB := by
  have hP : (0 : ℝ) ≤ ((j : ℝ) + 1) * 4 ^ j := by positivity
  have hc1 : 0 ≤ c₁ ^ 2 := sq_nonneg _
  have hHB : 0 ≤ HB := (sd_sqSum_nonneg _).trans (hN 0 (Nat.zero_le _))
  have hnu : ∀ i a, ‖(if rev then star (d.u i a) else d.u i a)‖ = ‖d.u i a‖ := fun i a => by
    cases rev <;> simp
  calc ∑ i, Q (∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
          fun a => (if rev then star (d.u i a) else d.u i a) * zj d (lipW d φ) (j - r) rev ξ a))
      ≤ ∑ i, ((j : ℝ) + 1) * 4 ^ j * ∑ r ∈ Finset.range (j + 1), c₁ ^ 2 *
          sqSum (fun a => (if rev then star (d.u i a) else d.u i a) *
            zj d (lipW d φ) (j - r) rev ξ a) :=
        Finset.sum_le_sum fun i _ => (sd_Q_binom Q hsum hsmul hQ0 j _).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr =>
            hQ r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) _) hP)
    _ = ((j : ℝ) + 1) * 4 ^ j * c₁ ^ 2 * ∑ r ∈ Finset.range (j + 1),
          ∑ a, (∑ i, ‖d.u i a‖ ^ 2) * ‖zj d (lipW d φ) (j - r) rev ξ a‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum]
        rw [← mul_assoc]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold sqSum
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow, hnu]
    _ ≤ ((j : ℝ) + 1) * 4 ^ j * c₁ ^ 2 * ∑ r ∈ Finset.range (j + 1), U * HB := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
        calc ∑ a, (∑ i, ‖d.u i a‖ ^ 2) * ‖zj d (lipW d φ) (j - r) rev ξ a‖ ^ 2
            ≤ ∑ a, U * ‖zj d (lipW d φ) (j - r) rev ξ a‖ ^ 2 :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hU a) (sq_nonneg _)
          _ = U * sqSum (zj d (lipW d φ) (j - r) rev ξ) := by rw [← Finset.mul_sum]; rfl
          _ ≤ U * HB := mul_le_mul_of_nonneg_left (hN _ (Nat.sub_le j r)) hU0
    _ = ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * U * HB := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### The bare part of the noise -/

/-- Young: `|a + b|² ≤ (1+ε)|a|² + (1+1/ε)|b|²`, `ε > 0`. -/
private theorem sd_young {ε : ℝ} (hε : 0 < ε) (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + 1 / ε) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : 2 * ‖a‖ * ‖b‖ ≤ ε * ‖a‖ ^ 2 + 1 / ε * ‖b‖ ^ 2 := by
    have : 0 ≤ (ε * ‖a‖ - ‖b‖) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have e : (ε * ‖a‖ - ‖b‖) ^ 2 / ε = ε * ‖a‖ ^ 2 + 1 / ε * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ := by
      field_simp
      ring
    linarith
  nlinarith

/-- The bare noise column: `(C_r^{op}(Z(i) ⊙ v))_x = (C_r^{op})_{xi} v_i/√(𝔪c_i)`. -/
private theorem sd_bare_apply (d : RespData l) (φ : Site l → ℝ) (r : ℕ) (rev : Bool)
    (i x : Site l) (v : Site l → ℂ) :
    (cOp d φ r rev *ᵥ fun a => d.Zdir i a * v a) x =
      cOp d φ r rev x i * v i * ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ) := by
  simp only [mulVec, dotProduct, RespData.Zdir]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    ring
  · intro b _ hb
    simp [hb]
  · simp

/-- The bare part `P_i = ∑_r binom C_r^{op}(Z(i) ⊙ z_{j−r})`, `j ≥ 1`, with the columns
`∑_x |(C_0^{op})_{xi}|² = 𝔪c_i` and `∑_x |(C_r^{op})_{xi}|² ≤ 𝔪c_i K` (`1 ≤ r ≤ j`):
`∑_i ‖P_i‖₂² ≤ (1 + j/2)N_j + (j+2)4^jK ∑_{e<j} N_e` (the Itô term of (9.14)). -/
private theorem sd_bareN (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (φ : Site l → ℝ) (j : ℕ) (hj : 1 ≤ j) (rev : Bool) (zz : ℕ → Site l → ℂ) {K : ℝ}
    (hcol0 : ∀ i, ∑ x, ‖cOp d φ 0 rev x i‖ ^ 2 = d.m * d.mass i)
    (hcol : ∀ r, 1 ≤ r → r ≤ j → ∀ i, ∑ x, ‖cOp d φ r rev x i‖ ^ 2 ≤ d.m * d.mass i * K) :
    ∑ i, sqSum (∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => d.Zdir i a * zz (j - r) a)) ≤
      (1 + (j : ℝ) / 2) * sqSum (zz j) +
        ((j : ℝ) + 2) * 4 ^ j * K * ∑ e ∈ Finset.range j, sqSum (zz e) := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  set X : ℕ → Site l → Site l → ℂ := fun r x i =>
    cOp d φ r rev x i * zz (j - r) i * ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ) with hX
  have hXn : ∀ r x i, ‖X r x i‖ ^ 2 = ‖cOp d φ r rev x i‖ ^ 2 * ‖zz (j - r) i‖ ^ 2 /
      (d.m * d.mass i) := fun r x i => by
    simp only [hX, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      one_pow, Real.sq_sqrt (mul_pos hm (hc i)).le]
    ring
  have hcolX : ∀ r i, ∑ x, ‖X r x i‖ ^ 2 =
      (∑ x, ‖cOp d φ r rev x i‖ ^ 2) * ‖zz (j - r) i‖ ^ 2 / (d.m * d.mass i) := fun r i => by
    simp only [hXn, Finset.sum_div, Finset.sum_mul]
  have hpt : ∀ i x, ‖(∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
      fun a => d.Zdir i a * zz (j - r) a)) x‖ ^ 2 ≤ (1 + (j : ℝ) / 2) * ‖X 0 x i‖ ^ 2 +
        ((j : ℝ) + 2) * 4 ^ j * ∑ r ∈ Finset.range j, ‖X (r + 1) x i‖ ^ 2 := fun i x => by
    rw [Finset.sum_apply, Finset.sum_range_succ', add_comm]
    simp only [Pi.smul_apply, smul_eq_mul, sd_bare_apply, Nat.choose_zero_right, Nat.cast_one,
      one_mul]
    change ‖X 0 x i + ∑ r ∈ Finset.range j, ((j.choose (r + 1) : ℕ) : ℂ) * X (r + 1) x i‖ ^ 2 ≤ _
    refine (sd_young (ε := (j : ℝ) / 2) (by positivity) _ _).trans ?_
    have h1 : ‖∑ r ∈ Finset.range j, ((j.choose (r + 1) : ℕ) : ℂ) * X (r + 1) x i‖ ^ 2 ≤
        (j : ℝ) * 4 ^ j * ∑ r ∈ Finset.range j, ‖X (r + 1) x i‖ ^ 2 := by
      refine (sd_norm_sum_sq _ _).trans ?_
      rw [Finset.card_range, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [norm_mul, mul_pow]
      have h3 : ‖((j.choose (r + 1) : ℕ) : ℂ)‖ ^ 2 ≤ 4 ^ j := by
        calc _ ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (sd_choose_le j _) 2
          _ = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have e1 : (1 + 1 / ((j : ℝ) / 2)) * ((j : ℝ) * 4 ^ j) = ((j : ℝ) + 2) * 4 ^ j := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 1 / ((j : ℝ) / 2))
    rw [← mul_assoc, e1] at h2
    linarith
  unfold sqSum
  calc ∑ i, ∑ x, ‖(∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
          fun a => d.Zdir i a * zz (j - r) a)) x‖ ^ 2
      ≤ ∑ i, ∑ x, ((1 + (j : ℝ) / 2) * ‖X 0 x i‖ ^ 2 +
          ((j : ℝ) + 2) * 4 ^ j * ∑ r ∈ Finset.range j, ‖X (r + 1) x i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hpt i x
    _ = (1 + (j : ℝ) / 2) * (∑ i, ∑ x, ‖X 0 x i‖ ^ 2) + ((j : ℝ) + 2) * 4 ^ j *
          ∑ r ∈ Finset.range j, ∑ i, ∑ x, ‖X (r + 1) x i‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ (1 + (j : ℝ) / 2) * (∑ i, ‖zz j i‖ ^ 2) + ((j : ℝ) + 2) * 4 ^ j *
          ∑ r ∈ Finset.range j, K * ∑ i, ‖zz (j - (r + 1)) i‖ ^ 2 := by
        refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
          fun r hr => ?_) (by positivity))
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcolX, hcol0, Nat.sub_zero]
          exact mul_div_cancel_left₀ _ (mul_pos hm (hc i)).ne'
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hcolX]
          have h1 := hcol (r + 1) (by omega) (by have := Finset.mem_range.1 hr; omega) i
          have hpos : 0 < d.m * d.mass i := mul_pos hm (hc i)
          rw [div_le_iff₀ hpos]
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖zz (j - (r + 1)) i‖)
          nlinarith
    _ = (1 + (j : ℝ) / 2) * (∑ i, ‖zz j i‖ ^ 2) + ((j : ℝ) + 2) * 4 ^ j * K *
          ∑ e ∈ Finset.range j, ∑ i, ‖zz e i‖ ^ 2 := by
        have e : ∀ r ∈ Finset.range j, j - (r + 1) = j - 1 - r := fun r _ => by omega
        have e' : ∑ r ∈ Finset.range j, K * ∑ i, ‖zz (j - (r + 1)) i‖ ^ 2 =
            K * ∑ r ∈ Finset.range j, (fun e => ∑ i, ‖zz e i‖ ^ 2) (j - 1 - r) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r hr => by rw [e r hr]
        rw [e', Finset.sum_range_reflect (fun e => ∑ i, ‖zz e i‖ ^ 2) j]
        ring

/-- The bare part against `|z|²/c` (the Itô term of (9.15)): with
`∑_x |z_x|²|(C_r^{op})_{xi}|²/(c_x𝔪c_i) ≤ ‖z‖_{4,c}²K` (`r ≤ j`),
`∑_x |z_x|²/c_x ∑_i |(P_i)_x|² ≤ (j+1)4^jK‖z‖_{4,c}² ∑_{e≤j} N_e`. -/
private theorem sd_bareF (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (zz : ℕ → Site l → ℂ) (zo : Site l → ℂ) {K : ℝ}
    (hcol : ∀ r ≤ j, ∀ i, ∑ x, ‖zo x‖ ^ 2 * ‖cOp d φ r rev x i‖ ^ 2 /
      (d.mass x * (d.m * d.mass i)) ≤ wNorm 4 d.mass zo ^ 2 * K) :
    ∑ x, ‖zo x‖ ^ 2 / d.mass x * ∑ i, ‖(∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ fun a => d.Zdir i a * zz (j - r) a)) x‖ ^ 2 ≤
      ((j : ℝ) + 1) * 4 ^ j * (wNorm 4 d.mass zo ^ 2 * K) *
        ∑ e ∈ Finset.range (j + 1), sqSum (zz e) := by
  have hP : (0 : ℝ) ≤ ((j : ℝ) + 1) * 4 ^ j := by positivity
  have hpt : ∀ x i, ‖(∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
      fun a => d.Zdir i a * zz (j - r) a)) x‖ ^ 2 ≤ ((j : ℝ) + 1) * 4 ^ j *
        ∑ r ∈ Finset.range (j + 1), ‖cOp d φ r rev x i‖ ^ 2 * ‖zz (j - r) i‖ ^ 2 /
          (d.m * d.mass i) := fun x i => by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, sd_bare_apply]
    refine (sd_norm_sum_sq _ _).trans ?_
    rw [Finset.card_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h3 : ‖((j.choose r : ℕ) : ℂ)‖ ^ 2 ≤ 4 ^ j := by
      calc _ ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (sd_choose_le j _) 2
        _ = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e : ‖((j.choose r : ℕ) : ℂ) * (cOp d φ r rev x i * zz (j - r) i *
        ((1 / Real.sqrt (d.m * d.mass i) : ℝ) : ℂ))‖ ^ 2 = ‖((j.choose r : ℕ) : ℂ)‖ ^ 2 *
        (‖cOp d φ r rev x i‖ ^ 2 * ‖zz (j - r) i‖ ^ 2 / (d.m * d.mass i)) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
        one_pow, Real.sq_sqrt (mul_pos hm (hc i)).le]
      ring
    rw [e]
    have h0 : 0 ≤ ‖cOp d φ r rev x i‖ ^ 2 * ‖zz (j - r) i‖ ^ 2 / (d.m * d.mass i) :=
      div_nonneg (by positivity) (mul_pos hm (hc i)).le
    have h5 := mul_le_mul_of_nonneg_right h3 h0
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 hj
    push_cast
    linarith
  calc ∑ x, ‖zo x‖ ^ 2 / d.mass x * ∑ i, ‖(∑ r ∈ Finset.range (j + 1),
        ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ fun a => d.Zdir i a * zz (j - r) a)) x‖ ^ 2
      ≤ ∑ x, ‖zo x‖ ^ 2 / d.mass x * ∑ i, (((j : ℝ) + 1) * 4 ^ j *
          ∑ r ∈ Finset.range (j + 1), ‖cOp d φ r rev x i‖ ^ 2 * ‖zz (j - r) i‖ ^ 2 /
            (d.m * d.mass i)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          hpt x i) (div_nonneg (sq_nonneg _) (hc x).le)
    _ = ((j : ℝ) + 1) * 4 ^ j * ∑ r ∈ Finset.range (j + 1), ∑ i, ‖zz (j - r) i‖ ^ 2 *
          ∑ x, ‖zo x‖ ^ 2 * ‖cOp d φ r rev x i‖ ^ 2 / (d.mass x * (d.m * d.mass i)) := by
        simp only [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun x _ => ?_
        have := (hc x).ne'
        have := (mul_pos hm (hc i)).ne'
        field_simp
    _ ≤ ((j : ℝ) + 1) * 4 ^ j * ∑ r ∈ Finset.range (j + 1), ∑ i, ‖zz (j - r) i‖ ^ 2 *
          (wNorm 4 d.mass zo ^ 2 * K) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hcol r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) i)
            (sq_nonneg _)) hP
    _ = ((j : ℝ) + 1) * 4 ^ j * (wNorm 4 d.mass zo ^ 2 * K) *
          ∑ e ∈ Finset.range (j + 1), sqSum (zz e) := by
        rw [mul_assoc (((j : ℝ) + 1) * 4 ^ j)]
        congr 1
        rw [← Finset.sum_range_reflect (fun e => sqSum (zz e)) (j + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_mul, mul_comm, Nat.add_sub_cancel]
        rfl

/-! ### The normalized source norms -/

/-- From `N/B ≤ H`, `F/B² ≤ H`, `H ≥ 1`, `B > 0`: `‖z‖₂² ≤ HB` and `‖z‖_{4,c}² ≤ HB`. -/
private theorem sd_src_le (d : RespData l) {κ : ℝ} (φ : Site l → ℝ)
    (e : ℕ) (rev : Bool) (v : Site l → ℂ) (hB : 0 < srcB d κ v) {H : ℝ} (hH : 1 ≤ H)
    (hN : normN d κ φ e rev v ≤ H) (hF : normF d κ φ e rev v ≤ H) :
    sqSum (zj d (lipW d φ) e rev v) ≤ H * srcB d κ v ∧
      wNorm 4 d.mass (zj d (lipW d φ) e rev v) ^ 2 ≤ H * srcB d κ v := by
  refine ⟨(div_le_iff₀ hB).1 hN, ?_⟩
  have h1 : wNorm 4 d.mass (zj d (lipW d φ) e rev v) ^ 4 ≤ H * srcB d κ v ^ 2 :=
    (div_le_iff₀ (pow_pos hB 2)).1 hF
  have h2 : (wNorm 4 d.mass (zj d (lipW d φ) e rev v) ^ 2) ^ 2 ≤ (H * srcB d κ v) ^ 2 := by
    rw [← pow_mul, show 2 * 2 = 4 by rfl, mul_pow]
    have : H * srcB d κ v ^ 2 ≤ H ^ 2 * srcB d κ v ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) two_ne_zero).1 h2

/-! ### Splitting the noise and pairing it -/

/-- `Ξ'_i = Z(i) − υ'_i` splits `R₀n_i = −P_i + Q_i` into the bare part and the `υ` part. -/
private theorem sd_M_split (d : RespData l) (hXi : ∀ i, d.ξ i = d.Zdir i - d.u i)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) (i : Site l) :
    -∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => (if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a) =
      -(∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => d.Zdir i a * zj d (lipW d φ) (j - r) rev ξ a)) +
      ∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => (if rev then star (d.u i a) else d.u i a) * zj d (lipW d φ) (j - r) rev ξ a) := by
  have hZ : ∀ a, star (d.Zdir i a) = d.Zdir i a := fun a => by
    unfold RespData.Zdir
    split_ifs <;> simp
  have hf : ∀ r, (fun a => (if rev then star (d.ξ i a) else d.ξ i a) *
      zj d (lipW d φ) (j - r) rev ξ a) = (fun a => d.Zdir i a * zj d (lipW d φ) (j - r) rev ξ a) -
      fun a => (if rev then star (d.u i a) else d.u i a) * zj d (lipW d φ) (j - r) rev ξ a :=
    fun r => funext fun a => by
      rw [hXi]
      cases rev <;> simp [hZ, sub_mul]
  simp only [hf, Matrix.mulVec_sub, smul_sub, Finset.sum_sub_distrib]
  abel

/-- `⟨g, −∑_r binom C_r^{op}f_r⟩ = −∑_r binom (−1)^r ⟨C_r^{op*}g, f_r⟩`. -/
private theorem sd_pair_M (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (rev : Bool)
    (g : Site l → ℂ) (f : ℕ → Site l → ℂ) :
    ∑ x, star (g x) * (-∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) •
        (cOp d φ r rev *ᵥ f r)) x =
      -∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) * ((-1) ^ r *
        ∑ a, star ((cOp d φ r (!rev) *ᵥ g) a) * f r a) := by
  have e : ∀ x, star (g x) * (-∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) •
      (cOp d φ r rev *ᵥ f r)) x = -∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) *
        (star (g x) * (cOp d φ r rev *ᵥ f r) x) := fun x => by
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, sd_pair_cOp]

/-- `2ab ≤ ta² + b²/t` for `t > 0`. -/
private theorem sd_amgm {t : ℝ} (ht : 0 < t) (a b : ℝ) : 2 * a * b ≤ t * a ^ 2 + b ^ 2 / t := by
  have h : 0 ≤ (t * a - b) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (t * a - b) ^ 2 / t = t * a ^ 2 + b ^ 2 / t - 2 * a * b := by
    field_simp
    ring
  linarith

/-- `Re(z̄w) ≤ |z||w|`. -/
private theorem sd_re_le (z w : ℂ) : (star z * w).re ≤ ‖z‖ * ‖w‖ := by
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_star]

/-! ### The real inequalities behind (9.14) and (9.15) -/

/-- The drift part of (9.14): the generator of `N_j` in the coordinates `z`, `R₀δ`,
`R₀n_i = −P_i + Q_i`, with the bounds on `υ`, `v`, `P`, `Q`, `R₀δ` that the state gives. -/
private theorem sd_N_core {j : ℕ} {γ Cf T KQ KP K1 S HB : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hCf : 0 ≤ Cf) (hKQ : 0 ≤ KQ) (hHB : 0 ≤ HB) (hK1S : 0 ≤ K1 * S)
    (z Δ v : Site l → ℂ) (u M P Q : Site l → Site l → ℂ)
    (hM : ∀ i x, M i x = -P i x + Q i x) (hv : ∀ x, ‖v x‖ ≤ Cf * Real.sqrt γ)
    (hu : ∀ x, ∑ i, ‖u i x‖ ^ 2 ≤ Cf * γ) (hz : sqSum z ≤ HB)
    (hΔ : sqSum Δ ≤ T * γ * HB)
    (hP : ∑ i, sqSum (P i) ≤ (1 + (j : ℝ) / 2) * sqSum z + K1 * S)
    (hPc : ∑ i, sqSum (P i) ≤ KP * HB) (hQ : ∑ i, sqSum (Q i) ≤ KQ * γ * HB) :
    ∑ x, ((-1 - (j : ℝ) + (v x).im) * ‖z x‖ ^ 2 + 2 * (star (z x) * Δ x).re +
        (∑ i, ‖M i x‖ ^ 2) + 2 * ∑ i, (u i x).im * (star (z x) * M i x).re) ≤
      -((j : ℝ) / 2) * sqSum z + 2 * (K1 * S) +
        (3 * Cf + 2 + (j : ℝ) / 2 + T + 4 * KQ + 2 * KP) * HB * Real.sqrt γ := by
  set t := Real.sqrt γ with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hγ
  have ht2 : t ^ 2 = γ := Real.sq_sqrt hγ.le
  have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hpt : ∀ x, (-1 - (j : ℝ) + (v x).im) * ‖z x‖ ^ 2 + 2 * (star (z x) * Δ x).re +
      (∑ i, ‖M i x‖ ^ 2) + 2 * ∑ i, (u i x).im * (star (z x) * M i x).re ≤
      (-1 - (j : ℝ)) * ‖z x‖ ^ 2 + Cf * t * ‖z x‖ ^ 2 + (t * ‖z x‖ ^ 2 + ‖Δ x‖ ^ 2 / t) +
        ((1 + t) * (∑ i, ‖P i x‖ ^ 2) + (1 + 1 / t) * ∑ i, ‖Q i x‖ ^ 2) +
        ((∑ i, ‖u i x‖ ^ 2) * ‖z x‖ ^ 2 / t + t * (2 * (∑ i, ‖P i x‖ ^ 2) +
          2 * ∑ i, ‖Q i x‖ ^ 2)) := fun x => by
    have h1 : (v x).im * ‖z x‖ ^ 2 ≤ Cf * t * ‖z x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((Complex.im_le_norm _).trans (hv x)) (sq_nonneg _)
    have h2 : 2 * (star (z x) * Δ x).re ≤ t * ‖z x‖ ^ 2 + ‖Δ x‖ ^ 2 / t := by
      have := sd_amgm ht0 ‖z x‖ ‖Δ x‖
      have := sd_re_le (z x) (Δ x)
      linarith
    have hM1 : ∀ i, ‖M i x‖ ^ 2 ≤ (1 + t) * ‖P i x‖ ^ 2 + (1 + 1 / t) * ‖Q i x‖ ^ 2 :=
      fun i => by
        rw [hM]
        have := sd_young ht0 (-P i x) (Q i x)
        rwa [norm_neg] at this
    have hM2 : ∀ i, ‖M i x‖ ^ 2 ≤ 2 * ‖P i x‖ ^ 2 + 2 * ‖Q i x‖ ^ 2 := fun i => by
      rw [hM]
      have := sd_young one_pos (-P i x) (Q i x)
      rw [norm_neg] at this
      linarith
    have h3 : ∑ i, ‖M i x‖ ^ 2 ≤ (1 + t) * (∑ i, ‖P i x‖ ^ 2) + (1 + 1 / t) * ∑ i, ‖Q i x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hM1 i
    have h4 : 2 * ∑ i, (u i x).im * (star (z x) * M i x).re ≤
        (∑ i, ‖u i x‖ ^ 2) * ‖z x‖ ^ 2 / t + t * (2 * (∑ i, ‖P i x‖ ^ 2) +
          2 * ∑ i, ‖Q i x‖ ^ 2) := by
      have eR : (∑ i, ‖u i x‖ ^ 2) * ‖z x‖ ^ 2 / t + t * (2 * (∑ i, ‖P i x‖ ^ 2) +
          2 * ∑ i, ‖Q i x‖ ^ 2) = ∑ i, (‖u i x‖ ^ 2 * ‖z x‖ ^ 2 / t +
            t * (2 * ‖P i x‖ ^ 2 + 2 * ‖Q i x‖ ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div, ← Finset.mul_sum,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [eR, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hab : (u i x).im * (star (z x) * M i x).re ≤ ‖u i x‖ * ‖z x‖ * ‖M i x‖ := by
        have e1 : |(u i x).im| ≤ ‖u i x‖ := Complex.abs_im_le_norm _
        have e2 : |(star (z x) * M i x).re| ≤ ‖z x‖ * ‖M i x‖ := by
          refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
          rw [norm_mul, norm_star]
        calc (u i x).im * (star (z x) * M i x).re
            ≤ |(u i x).im| * |(star (z x) * M i x).re| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ ‖u i x‖ * (‖z x‖ * ‖M i x‖) := mul_le_mul e1 e2 (abs_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      have := sd_amgm ht0 ‖M i x‖ (‖u i x‖ * ‖z x‖)
      have h5 := mul_le_mul_of_nonneg_left (hM2 i) ht0.le
      have e3 : (‖u i x‖ * ‖z x‖) ^ 2 / t = ‖u i x‖ ^ 2 * ‖z x‖ ^ 2 / t := by ring
      nlinarith
    linarith
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  have hsN : ∑ x, ‖z x‖ ^ 2 = sqSum z := rfl
  have hsΔ : ∑ x, ‖Δ x‖ ^ 2 = sqSum Δ := rfl
  have hsP : ∑ x, ∑ i, ‖P i x‖ ^ 2 = ∑ i, sqSum (P i) := Finset.sum_comm
  have hsQ : ∑ x, ∑ i, ‖Q i x‖ ^ 2 = ∑ i, sqSum (Q i) := Finset.sum_comm
  have hsU : (∑ x, (∑ i, ‖u i x‖ ^ 2) * ‖z x‖ ^ 2) / t ≤ Cf * γ * sqSum z / t := by
    refine div_le_div_of_nonneg_right ?_ ht0.le
    calc ∑ x, (∑ i, ‖u i x‖ ^ 2) * ‖z x‖ ^ 2 ≤ ∑ x, Cf * γ * ‖z x‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)
      _ = Cf * γ * sqSum z := by rw [← Finset.mul_sum]; rfl
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hsN, hsΔ, hsP, hsQ]
  have hN0 : 0 ≤ sqSum z := sd_sqSum_nonneg z
  have hP0 : 0 ≤ ∑ i, sqSum (P i) := Finset.sum_nonneg fun i _ => sd_sqSum_nonneg _
  have hQ0 : 0 ≤ ∑ i, sqSum (Q i) := Finset.sum_nonneg fun i _ => sd_sqSum_nonneg _
  have b1 : Cf * t * sqSum z ≤ Cf * t * HB := mul_le_mul_of_nonneg_left hz (by positivity)
  have b2 : t * sqSum z ≤ t * HB := mul_le_mul_of_nonneg_left hz ht0.le
  have b3 : sqSum Δ / t ≤ T * t * HB := by
    rw [div_le_iff₀ ht0]
    calc sqSum Δ ≤ T * γ * HB := hΔ
      _ = T * t * HB * t := by rw [← ht2]; ring
  have b4 : (1 + t) * ∑ i, sqSum (P i) ≤ (1 + (j : ℝ) / 2) * sqSum z +
      (1 + (j : ℝ) / 2) * t * HB + 2 * (K1 * S) := by
    have e1 := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 1 + t)
    have e2 : t * ((1 + (j : ℝ) / 2) * sqSum z) ≤ t * ((1 + (j : ℝ) / 2) * HB) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity)) ht0.le
    have e3 : t * (K1 * S) ≤ K1 * S := by nlinarith
    nlinarith
  have b5 : (1 + 1 / t) * ∑ i, sqSum (Q i) ≤ 2 * KQ * t * HB := by
    have e1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 1 + 1 / t)
    have e2 : (1 + 1 / t) * (KQ * γ * HB) = KQ * HB * (t ^ 2 + t) := by
      rw [← ht2]; field_simp
    have e3 : KQ * HB * (t ^ 2 + t) ≤ KQ * HB * (2 * t) := by
      have : t ^ 2 ≤ t := by nlinarith
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have b6 : Cf * γ * sqSum z / t ≤ Cf * t * HB := by
    rw [div_le_iff₀ ht0, ← ht2]
    have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ Cf * t ^ 2)
    nlinarith
  have b7 : t * (2 * (∑ i, sqSum (P i)) + 2 * ∑ i, sqSum (Q i)) ≤ (2 * KP + 2 * KQ) * HB * t := by
    have e1 : ∑ i, sqSum (Q i) ≤ KQ * HB := hQ.trans (by nlinarith)
    have : 2 * (∑ i, sqSum (P i)) + 2 * ∑ i, sqSum (Q i) ≤ (2 * KP + 2 * KQ) * HB := by linarith
    nlinarith
  have h0 : 0 ≤ Cf * HB * t := by positivity
  linarith

/-- The drift part of (9.15): the generator of `F_j = ‖z_j‖_{4,c}⁴` in the coordinates `z`,
`R₀δ`, `R₀n_i = −P_i + Q_i`, with the bounds on `P`, `Q`, `R₀δ` that the state gives. -/
private theorem sd_F_core {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {j : ℕ}
    {γ T KQ K2S HB : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hKQ : 0 ≤ KQ) (hHB : 0 ≤ HB)
    (hK2S : 0 ≤ K2S) (z Δ : Site l → ℂ) (M P Q : Site l → Site l → ℂ)
    (hM : ∀ i x, M i x = -P i x + Q i x) (hz : wNorm 4 c z ^ 2 ≤ HB)
    (hΔ : wNorm 4 c Δ ^ 2 ≤ T * γ * HB)
    (hP : ∑ x, ‖z x‖ ^ 2 / c x * ∑ i, ‖P i x‖ ^ 2 ≤ K2S)
    (hQ : ∑ i, wNorm 4 c (Q i) ^ 2 ≤ KQ * γ * HB) :
    ∑ x, (-(1 + 2 * (j : ℝ)) * ‖z x‖ ^ 4 + 4 * ‖z x‖ ^ 2 * (star (z x) * Δ x).re +
        2 * ‖z x‖ ^ 2 * (∑ i, ‖M i x‖ ^ 2) + ∑ i, (2 * (star (z x) * M i x).re) ^ 2) / c x ≤
      -(1 + 2 * (j : ℝ)) * wNorm 4 c z ^ 4 + 12 * K2S +
        (2 + 2 * T + 12 * KQ) * HB ^ 2 * Real.sqrt γ := by
  set t := Real.sqrt γ with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hγ
  have ht2 : t ^ 2 = γ := Real.sq_sqrt hγ.le
  have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hpt : ∀ x, (-(1 + 2 * (j : ℝ)) * ‖z x‖ ^ 4 + 4 * ‖z x‖ ^ 2 * (star (z x) * Δ x).re +
      2 * ‖z x‖ ^ 2 * (∑ i, ‖M i x‖ ^ 2) + ∑ i, (2 * (star (z x) * M i x).re) ^ 2) / c x ≤
      -(1 + 2 * (j : ℝ)) * (‖z x‖ ^ 4 / c x) + 2 * t * (‖z x‖ ^ 4 / c x) +
        2 / t * (‖z x‖ ^ 2 * ‖Δ x‖ ^ 2 / c x) +
        6 * (1 + t) * (‖z x‖ ^ 2 / c x * ∑ i, ‖P i x‖ ^ 2) +
        6 * (1 + 1 / t) * ∑ i, ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2 / c x := fun x => by
    have hcx := hc x
    have hz0 : 0 ≤ ‖z x‖ ^ 2 := sq_nonneg _
    have h2 : 4 * ‖z x‖ ^ 2 * (star (z x) * Δ x).re ≤
        2 * t * ‖z x‖ ^ 4 + 2 / t * (‖z x‖ ^ 2 * ‖Δ x‖ ^ 2) := by
      have e1 := sd_amgm ht0 ‖z x‖ ‖Δ x‖
      have e2 := sd_re_le (z x) (Δ x)
      have e3 : 4 * ‖z x‖ ^ 2 * (star (z x) * Δ x).re ≤ 2 * ‖z x‖ ^ 2 * (2 * ‖z x‖ * ‖Δ x‖) := by
        nlinarith
      have e4 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * ‖z x‖ ^ 2)
      have e5 : 2 * ‖z x‖ ^ 2 * (t * ‖z x‖ ^ 2 + ‖Δ x‖ ^ 2 / t) =
          2 * t * ‖z x‖ ^ 4 + 2 / t * (‖z x‖ ^ 2 * ‖Δ x‖ ^ 2) := by
        field_simp
      linarith
    have hMi : ∀ i, 2 * ‖z x‖ ^ 2 * ‖M i x‖ ^ 2 + (2 * (star (z x) * M i x).re) ^ 2 ≤
        6 * ((1 + t) * (‖z x‖ ^ 2 * ‖P i x‖ ^ 2) + (1 + 1 / t) * (‖z x‖ ^ 2 * ‖Q i x‖ ^ 2)) :=
      fun i => by
        have e1 : (2 * (star (z x) * M i x).re) ^ 2 ≤ 4 * ‖z x‖ ^ 2 * ‖M i x‖ ^ 2 := by
          have := Complex.abs_re_le_norm (star (z x) * M i x)
          rw [norm_mul, norm_star] at this
          have h0 : 0 ≤ ‖z x‖ * ‖M i x‖ := by positivity
          have := sq_le_sq' (neg_le_of_abs_le this) (le_of_abs_le this)
          nlinarith
        have e2 := sd_young ht0 (-P i x) (Q i x)
        rw [norm_neg, ← hM] at e2
        have e3 := mul_le_mul_of_nonneg_left e2 hz0
        nlinarith
    have hsum : 2 * ‖z x‖ ^ 2 * (∑ i, ‖M i x‖ ^ 2) + ∑ i, (2 * (star (z x) * M i x).re) ^ 2 ≤
        6 * (1 + t) * (‖z x‖ ^ 2 * ∑ i, ‖P i x‖ ^ 2) +
          6 * (1 + 1 / t) * ∑ i, ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2 := by
      have e : 6 * (1 + t) * (‖z x‖ ^ 2 * ∑ i, ‖P i x‖ ^ 2) +
          6 * (1 + 1 / t) * ∑ i, ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2 = ∑ i, 6 * ((1 + t) *
            (‖z x‖ ^ 2 * ‖P i x‖ ^ 2) + (1 + 1 / t) * (‖z x‖ ^ 2 * ‖Q i x‖ ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hMi i
    rw [div_le_iff₀ hcx]
    have e : (-(1 + 2 * (j : ℝ)) * (‖z x‖ ^ 4 / c x) + 2 * t * (‖z x‖ ^ 4 / c x) +
        2 / t * (‖z x‖ ^ 2 * ‖Δ x‖ ^ 2 / c x) +
        6 * (1 + t) * (‖z x‖ ^ 2 / c x * ∑ i, ‖P i x‖ ^ 2) +
        6 * (1 + 1 / t) * ∑ i, ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2 / c x) * c x =
        -(1 + 2 * (j : ℝ)) * ‖z x‖ ^ 4 + (2 * t * ‖z x‖ ^ 4 +
          2 / t * (‖z x‖ ^ 2 * ‖Δ x‖ ^ 2)) +
        (6 * (1 + t) * (‖z x‖ ^ 2 * ∑ i, ‖P i x‖ ^ 2) +
          6 * (1 + 1 / t) * ∑ i, ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2) := by
      rw [← Finset.sum_div]
      field_simp
      ring
    rw [e]
    linarith
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i => ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2 / c x), ← sd_w4_pow hc]
  have hW0 : 0 ≤ wNorm 4 c z ^ 2 := sq_nonneg _
  have b1 : 2 * t * wNorm 4 c z ^ 4 ≤ 2 * t * HB ^ 2 := by
    have : wNorm 4 c z ^ 4 ≤ HB ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ hW0 hz 2
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have b2 : 2 / t * ∑ x, ‖z x‖ ^ 2 * ‖Δ x‖ ^ 2 / c x ≤ 2 * T * HB ^ 2 * t := by
    have e1 := sd_cs4 hc z Δ
    have e2 : wNorm 4 c z ^ 2 * wNorm 4 c Δ ^ 2 ≤ HB * (T * γ * HB) :=
      mul_le_mul hz hΔ (sq_nonneg _) hHB
    have e3 := mul_le_mul_of_nonneg_left (e1.trans e2) (by positivity : (0 : ℝ) ≤ 2 / t)
    have e4 : 2 / t * (HB * (T * γ * HB)) = 2 * T * HB ^ 2 * t := by
      rw [← ht2]; field_simp
    linarith
  have hP0 : 0 ≤ ∑ x, ‖z x‖ ^ 2 / c x * ∑ i, ‖P i x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (div_nonneg (sq_nonneg _) (hc x).le)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have b3 : 6 * (1 + t) * ∑ x, ‖z x‖ ^ 2 / c x * ∑ i, ‖P i x‖ ^ 2 ≤ 12 * K2S := by
    have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 6 * (1 + t))
    nlinarith
  have b4 : 6 * (1 + 1 / t) * ∑ i, ∑ x, ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2 / c x ≤
      12 * KQ * HB ^ 2 * t := by
    have e1 : ∑ i, ∑ x, ‖z x‖ ^ 2 * ‖Q i x‖ ^ 2 / c x ≤ wNorm 4 c z ^ 2 * (KQ * γ * HB) := by
      refine (Finset.sum_le_sum fun i _ => sd_cs4 hc z (Q i)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hQ hW0
    have e2 : wNorm 4 c z ^ 2 * (KQ * γ * HB) ≤ HB * (KQ * γ * HB) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    have e3 := mul_le_mul_of_nonneg_left (e1.trans e2) (by positivity : (0 : ℝ) ≤ 6 * (1 + 1 / t))
    have e4 : 6 * (1 + 1 / t) * (HB * (KQ * γ * HB)) = 6 * KQ * HB ^ 2 * (t ^ 2 + t) := by
      rw [← ht2]; field_simp
    have e5 : 6 * KQ * HB ^ 2 * (t ^ 2 + t) ≤ 6 * KQ * HB ^ 2 * (2 * t) := by
      have : t ^ 2 ≤ t := by nlinarith
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  linarith

/-- The white bound on the pairing `⟨g, R₀n_i⟩`, `R₀n_i = −∑_r binom C_r^{op}(X_i ⊙ z_{j−r})`:
`∑_i |⟨g, R₀n_i⟩|² ≤ (j+1)4^jK ∑_r ‖C_r^{op*}g‖_{4,c}²‖z_{j−r}‖_{4,c}²`. -/
private theorem sd_white_M (d : RespData l) (hc : ∀ a, 0 < d.mass a)
    (X : Site l → Site l → ℂ) {K : ℝ} (hK : 0 ≤ K) (hW : ∀ A : Site l → ℂ,
      ∑ i, ‖∑ a, A a * X i a‖ ^ 2 ≤ K * ∑ a, ‖A a‖ ^ 2 / d.mass a)
    (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (g : Site l → ℂ) (zz : ℕ → Site l → ℂ) :
    ∑ i, ‖∑ x, star (g x) * (-∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) •
        (cOp d φ r rev *ᵥ fun a => X i a * zz (j - r) a)) x‖ ^ 2 ≤
      ((j : ℝ) + 1) * 4 ^ j * K * ∑ r ∈ Finset.range (j + 1),
        wNorm 4 d.mass (cOp d φ r (!rev) *ᵥ g) ^ 2 * wNorm 4 d.mass (zz (j - r)) ^ 2 := by
  simp only [sd_pair_M, norm_neg]
  exact sd_white_sum hc X hK hW j (fun r => cOp d φ r (!rev) *ᵥ g) fun r => zz (j - r)

/-- `(a + 2Re w)² ≤ 2a² + 8|w|²`. -/
private theorem sd_sq_re (a : ℝ) (w : ℂ) : (a + 2 * w.re) ^ 2 ≤ 2 * a ^ 2 + 8 * ‖w‖ ^ 2 := by
  have h := Complex.abs_re_le_norm w
  have h2 : w.re ^ 2 ≤ ‖w‖ ^ 2 := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  nlinarith [sq_nonneg (a - 2 * w.re)]


end Aux

/-- (9.14) as a generator bound: `C'_j` depends only on `j` and the bound on
`I_{2l}`, `l ≤ j`, and comes before the guard; the remaining constant on all fixed choices
(guard, thresholds, schedule). -/
theorem flow_Ndrift (j : ℕ) (hj : 1 ≤ j) (KI : ℝ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (gp : GuardPar) (HN HF : ℕ → ℝ) (sc : Schedule)
      (δ Amin κm κp : ℝ), sc.Valid δ Amin → 0 ≤ gp.q → gp.q < 1 → 0 < κm → κm ≤ κp →
      j + 3 ≤ sc.k →
      ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ : ℝ)
      (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ) (G : Spatial.CellGrid l),
      RealSym H0 → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 0 ≤ s → 0 < κ → ξ ≠ 0 → IsLip φ →
      (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      (∀ l' ≤ j, (stateData' H0 E γ (Z, s)).I (2 * l') ≤ KI) →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      (∀ d' ≤ j, ∀ rev' : Bool, normN (stateData' H0 E γ (Z, s)) κ φ d' rev' ξ ≤ HN d' ∧
        normF (stateData' H0 E γ (Z, s)) κ φ d' rev' ξ ≤ HF d') →
      genAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s ≤
          -((j : ℝ) / 2) * sqSum (zj (stateData' H0 E γ (Z, s))
              (lipW (stateData' H0 E γ (Z, s)) φ) j rev ξ) +
            C1 * (∑ d' ∈ Finset.range j,
              sqSum (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) d' rev ξ)) +
            C * srcB (stateData' H0 E γ (Z, s)) κ ξ * Real.sqrt γ ∧
        bracketAt H0 E γ (fun d => sqSum (zj d (lipW d φ) j rev ξ)) Z s ≤
          C * srcB (stateData' H0 E γ (Z, s)) κ ξ ^ 2 * γ :=
  by
  refine ⟨2 * (((j : ℝ) + 2) * 4 ^ j * max KI 1), by positivity, ?_⟩
  intro gp HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκmp hjk
  obtain ⟨c₁, hc₁, hE1⟩ := comm_opBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκmp
  obtain ⟨c₂, hc₂, hE2⟩ := comm_driftBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκmp
  obtain ⟨Cf, hCf, hfb⟩ := sd_feedback gp sc δ Amin hv hq0 hq1
  set H : ℝ := 1 + ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) with hHdef
  have hH1 : 1 ≤ H := by
    have : 0 ≤ ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) :=
      Finset.sum_nonneg fun e _ => by positivity
    linarith
  have hHe : ∀ e ≤ j, HN e ≤ H ∧ HF e ≤ H := fun e he => by
    have hmem : e ∈ Finset.range (j + 1) := Finset.mem_range.2 (by omega)
    have h1 : |HN e| + |HF e| ≤ ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) :=
      Finset.single_le_sum (f := fun e => |HN e| + |HF e|) (fun e _ => by positivity) hmem
    have h2 := le_abs_self (HN e)
    have h3 := le_abs_self (HF e)
    have h4 := abs_nonneg (HN e)
    have h5 := abs_nonneg (HF e)
    constructor <;> linarith
  have h1q : 0 < 1 - gp.q := by linarith
  set K1 : ℝ := ((j : ℝ) + 2) * 4 ^ j * max KI 1 with hK1
  set T : ℝ := (((j : ℝ) + 1) ^ 2 * 4 ^ j) ^ 2 * c₁ ^ 2 * c₂ ^ 2 with hT
  set KQ : ℝ := ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * Cf with hKQ
  set KP : ℝ := 1 + (j : ℝ) / 2 + K1 * j with hKP
  set C : ℝ := (3 * Cf + 2 + (j : ℝ) / 2 + T + 4 * KQ + 2 * KP) * H +
    2 * gp.q ^ 2 * H ^ 2 / (1 - gp.q) ^ 2 +
    8 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 2 / (1 - gp.q) ^ 2 with hC
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro l _ H0 E γ s κ Z φ rev ξ G hH0 hE hγ hγ1 hs hκ hξ hφ hp hg hI hcomp hM hnorm
  obtain ⟨hherm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH0 hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  obtain ⟨hh, hy, hc, hmγ, hrow, hsym, hXi, hCab, hW, hWu⟩ :=
    sd_facts hH0 hγ hp hd.symm ⟨hq0, hq1⟩ hg.1
  obtain ⟨hfu, hfv⟩ := hfb l H0 E γ s Z G hH0 hγ hp hg hM
  set B := srcB d κ ξ with hBdef
  have hB := sd_srcB_pos hherm hreal d hm hβ hν hG ⟨hq0, hq1⟩ hg.1 hκ hξ
  have hHB : 0 ≤ H * B := by positivity
  have hz : ∀ e ≤ j, sqSum (zj d (lipW d φ) e rev ξ) ≤ H * B ∧
      wNorm 4 d.mass (zj d (lipW d φ) e rev ξ) ^ 2 ≤ H * B := fun e he => by
    obtain ⟨h1, h2⟩ := hnorm e he rev
    exact sd_src_le d φ e rev ξ hB hH1 (h1.trans (hHe e he).1) (h2.trans (hHe e he).2)
  have hA : ∀ r ≤ j, ∀ rev' : Bool, OpNormLe (cOp d φ r rev') c₁ ∧ ∀ x : Site l → ℂ,
      wNorm 4 d.mass (cOp d φ r rev' *ᵥ x) ≤ c₁ * wNorm (4 / 3) d.mass x ∧
        wNorm 4 d.mass (cOp d φ r rev' *ᵥ x) ≤ c₁ * Real.sqrt (sqSum x) := fun r hr rev' =>
    hE1 l H0 E γ s Z φ rev' r G hH0 hE hγ hγ1 hs hφ hp hg hcomp hM (by omega)
  -- the noise vectors
  set P : Site l → Site l → ℂ := fun i => ∑ r ∈ Finset.range (j + 1),
    ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
      fun a => d.Zdir i a * zj d (lipW d φ) (j - r) rev ξ a)
    with hPdef
  set Q : Site l → Site l → ℂ := fun i => ∑ r ∈ Finset.range (j + 1),
    ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
      fun a => (if rev then star (d.u i a) else d.u i a) * zj d (lipW d φ) (j - r) rev ξ a)
    with hQdef
  have hMx : ∀ i x, ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i =
      (-∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => (if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a))
        x := fun i x => congrFun (sd_M_vec hH0 hγ hp hd.symm φ j rev ξ i) x
  have hMPQ : ∀ i x, ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i = -P i x + Q i x := fun i x => by
    rw [hMx, sd_M_split d hXi φ j rev ξ i]
    rfl
  have hS : ∑ e ∈ Finset.range j, sqSum (zj d (lipW d φ) e rev ξ) ≤ j * (H * B) := by
    have := Finset.sum_le_sum fun e (he : e ∈ Finset.range j) =>
      (hz e (by have := Finset.mem_range.1 he; omega)).1
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have hS0 : 0 ≤ ∑ e ∈ Finset.range j, sqSum (zj d (lipW d φ) e rev ξ) :=
    Finset.sum_nonneg fun e _ => sd_sqSum_nonneg _
  have hP : ∑ i, sqSum (P i) ≤ (1 + (j : ℝ) / 2) * sqSum (zj d (lipW d φ) j rev ξ) +
      K1 * ∑ e ∈ Finset.range j, sqSum (zj d (lipW d φ) e rev ξ) := by
    have h := sd_bareN d hm hc φ j hj rev (fun e => zj d (lipW d φ) e rev ξ) (K := max KI 1)
      (fun i => (sd_cOp_col d hm hc hsym hrow hCab hφ rev i).2)
      (fun r _ hr i => ((sd_cOp_col d hm hc hsym hrow hCab hφ rev i).1 r).trans
        (mul_le_mul_of_nonneg_left ((hI r hr).trans (le_max_left _ _))
          (mul_pos hm (hc i)).le))
    refine h.trans (le_of_eq ?_)
    rw [hK1]
  have hPc : ∑ i, sqSum (P i) ≤ KP * (H * B) := by
    have e1 := mul_le_mul_of_nonneg_left (hz j le_rfl).1 (by positivity : (0 : ℝ) ≤ 1 + j / 2)
    have e2 := mul_le_mul_of_nonneg_left hS hK10
    rw [hKP]
    nlinarith
  have hQ : ∑ i, sqSum (Q i) ≤ KQ * γ * (H * B) := by
    have h := sd_unoise_bd d φ j rev ξ sqSum (fun s v => sd_sqSum_sum s v) sd_sqSum_smul
      sd_sqSum_nonneg (c₁ := c₁) (U := Cf * γ) (HB := H * B) (by positivity)
      (fun r hr x => (hA r hr rev).1 x) hfu (fun e he => (hz e he).1)
    refine h.trans (le_of_eq ?_)
    rw [hKQ]
    ring
  have hΔ : sqSum (fun x => ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x) ≤
      T * γ * (H * B) := by
    rw [sd_D_vec d hh.le hm.ne' φ j rev ξ]
    refine ((sd_drift_bd d hc φ j rev ξ (c₁ := c₁) (c₂ := c₂) (HB := H * B) hγ.le
      (fun r hr => (hA r hr rev).1) (fun r hr x => ((hA r hr rev).2 x).2)
      (fun t ht => hE2 l H0 E γ s Z φ rev t G hH0 hE hγ hγ1 hs hφ hp hg hcomp hM (by omega))
      (fun e he => (hz e he).1)).1).trans (le_of_eq ?_)
    rw [hT]
  obtain ⟨hgen, hbr⟩ := sd_N_eq hH0 hγ hp hd.symm φ j rev ξ
  refine ⟨?_, ?_⟩
  · rw [hgen]
    refine (sd_N_core (j := j) hγ hγ1 hCf.le (by positivity) hHB (mul_nonneg hK10 hS0)
      (zj d (lipW d φ) j rev ξ) _ d.v d.u _ P Q hMPQ hfv hfu (hz j le_rfl).1 hΔ hP hPc
      hQ).trans ?_
    have e1 : (3 * Cf + 2 + (j : ℝ) / 2 + T + 4 * KQ + 2 * KP) * (H * B) * Real.sqrt γ ≤
        C * B * Real.sqrt γ := by
      have e2 : 0 ≤ 2 * gp.q ^ 2 * H ^ 2 / (1 - gp.q) ^ 2 +
          8 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 2 / (1 - gp.q) ^ 2 := by positivity
      have e3 : (3 * Cf + 2 + (j : ℝ) / 2 + T + 4 * KQ + 2 * KP) * H ≤ C := by linarith
      have e4 := mul_le_mul_of_nonneg_right e3 (by positivity : (0 : ℝ) ≤ B * Real.sqrt γ)
      linarith
    have e5 : 2 * (K1 * ∑ e ∈ Finset.range j, sqSum (zj d (lipW d φ) e rev ξ)) =
        2 * K1 * ∑ e ∈ Finset.range j, sqSum (zj d (lipW d φ) e rev ξ) := by ring
    linarith
  · rw [hbr]
    have hK : 0 ≤ γ / (1 - gp.q) ^ 2 := by positivity
    have hpt : ∀ i, (∑ x, ((d.u i x).im * ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 +
        2 * (star (zj d (lipW d φ) j rev ξ x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
          noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i)).re)) ^ 2 ≤
        2 * (∑ x, ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 * (d.u i x).im) ^ 2 +
        8 * ‖∑ x, star (zj d (lipW d φ) j rev ξ x) * (-∑ r ∈ Finset.range (j + 1),
          ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ fun a =>
            (if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a)) x‖ ^ 2 :=
      fun i => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
        simp only [hMx]
        have e : ∑ x, (d.u i x).im * ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 =
            ∑ x, ‖zj d (lipW d φ) j rev ξ x‖ ^ 2 * (d.u i x).im :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [e]
        exact sd_sq_re _ _
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have b1 := hWu fun a => ‖zj d (lipW d φ) j rev ξ a‖ ^ 2
    have e1 : ∑ a, (‖zj d (lipW d φ) j rev ξ a‖ ^ 2) ^ 2 / d.mass a =
        wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4 := by
      rw [sd_w4_pow hc]
      exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul]
    rw [e1] at b1
    have e2 : wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4 ≤ (H * B) ^ 2 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (hz j le_rfl).2 2
    have b2 := sd_white_M d hc _ hK (hW rev) φ j rev (zj d (lipW d φ) j rev ξ)
      (fun e => zj d (lipW d φ) e rev ξ)
    have b3 : ∑ r ∈ Finset.range (j + 1), wNorm 4 d.mass (cOp d φ r (!rev) *ᵥ
        zj d (lipW d φ) j rev ξ) ^ 2 * wNorm 4 d.mass (zj d (lipW d φ) (j - r) rev ξ) ^ 2 ≤
        ((j : ℝ) + 1) * (c₁ ^ 2 * (H * B) * (H * B)) := by
      have := Finset.sum_le_sum fun r (hr : r ∈ Finset.range (j + 1)) => by
        have hr' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have h1 := ((hA r hr' (!rev)).2 (zj d (lipW d φ) j rev ξ)).2
        have h2 := pow_le_pow_left₀ (sd_w4_nonneg hc _) h1 2
        rw [mul_pow, Real.sq_sqrt (sd_sqSum_nonneg _)] at h2
        have h3 := h2.trans (mul_le_mul_of_nonneg_left (hz j le_rfl).1 (sq_nonneg c₁))
        exact mul_le_mul h3 (hz (j - r) (Nat.sub_le j r)).2 (sq_nonneg _) (by positivity)
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    have b4 := mul_le_mul_of_nonneg_left b3
      (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 1) * 4 ^ j * (γ / (1 - gp.q) ^ 2))
    have b5 := mul_le_mul_of_nonneg_left e2
      (by positivity : (0 : ℝ) ≤ γ * gp.q ^ 2 / (1 - gp.q) ^ 2)
    have e3 : 2 * (γ * gp.q ^ 2 / (1 - gp.q) ^ 2 * (H * B) ^ 2) +
        8 * (((j : ℝ) + 1) * 4 ^ j * (γ / (1 - gp.q) ^ 2) * (((j : ℝ) + 1) *
          (c₁ ^ 2 * (H * B) * (H * B)))) =
        (2 * gp.q ^ 2 * H ^ 2 / (1 - gp.q) ^ 2 +
          8 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 2 / (1 - gp.q) ^ 2) * B ^ 2 * γ := by
      field_simp
    have e4 : (2 * gp.q ^ 2 * H ^ 2 / (1 - gp.q) ^ 2 +
        8 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 2 / (1 - gp.q) ^ 2) * B ^ 2 * γ ≤
        C * B ^ 2 * γ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hγ.le
      have : 0 ≤ (3 * Cf + 2 + (j : ℝ) / 2 + T + 4 * KQ + 2 * KP) * H := by positivity
      linarith
    linarith

/-- (9.15) as a generator bound: `C''_j` depends only on `j` and the bound on
`J_{2l}`, `l ≤ j`, and comes before the guard. -/
theorem flow_Fdrift (j : ℕ) (KJ : ℝ) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ (gp : GuardPar) (HN HF : ℕ → ℝ) (sc : Schedule)
      (δ Amin κm κp : ℝ), sc.Valid δ Amin → 0 ≤ gp.q → gp.q < 1 → 0 < κm → κm ≤ κp →
      j + 3 ≤ sc.k →
      ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ : ℝ)
      (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (ξ : Site l → ℂ) (G : Spatial.CellGrid l),
      RealSym H0 → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 0 ≤ s → 0 < κ → ξ ≠ 0 → IsLip φ →
      (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      (∀ l' ≤ j, (stateData' H0 E γ (Z, s)).J (2 * l') ≤ KJ) →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      (∀ d' ≤ j, ∀ rev' : Bool, normN (stateData' H0 E γ (Z, s)) κ φ d' rev' ξ ≤ HN d' ∧
        normF (stateData' H0 E γ (Z, s)) κ φ d' rev' ξ ≤ HF d') →
      genAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s ≤
          -(1 + 2 * (j : ℝ)) *
              wNorm 4 (stateData' H0 E γ (Z, s)).mass
                (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev ξ) ^ 4 +
            C2 * wNorm 4 (stateData' H0 E γ (Z, s)).mass
                (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev ξ) ^ 2 *
              (∑ d' ∈ Finset.range (j + 1),
                sqSum (zj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) d' rev
                  ξ)) +
            C * srcB (stateData' H0 E γ (Z, s)) κ ξ ^ 2 * Real.sqrt γ ∧
        bracketAt H0 E γ (fun d => wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4) Z s ≤
          C * srcB (stateData' H0 E γ (Z, s)) κ ξ ^ 4 * γ :=
  by
  refine ⟨12 * (((j : ℝ) + 1) * 4 ^ j * max KJ 1), by positivity, ?_⟩
  intro gp HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκmp hjk
  obtain ⟨c₁, hc₁, hE1⟩ := comm_opBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκmp
  obtain ⟨c₂, hc₂, hE2⟩ := comm_driftBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκmp
  obtain ⟨Cf, hCf, hfb⟩ := sd_feedback gp sc δ Amin hv hq0 hq1
  set H : ℝ := 1 + ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) with hHdef
  have hH1 : 1 ≤ H := by
    have : 0 ≤ ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) :=
      Finset.sum_nonneg fun e _ => by positivity
    linarith
  have hHe : ∀ e ≤ j, HN e ≤ H ∧ HF e ≤ H := fun e he => by
    have hmem : e ∈ Finset.range (j + 1) := Finset.mem_range.2 (by omega)
    have h1 : |HN e| + |HF e| ≤ ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) :=
      Finset.single_le_sum (f := fun e => |HN e| + |HF e|) (fun e _ => by positivity) hmem
    have h2 := le_abs_self (HN e)
    have h3 := le_abs_self (HF e)
    have h4 := abs_nonneg (HN e)
    have h5 := abs_nonneg (HF e)
    constructor <;> linarith
  have h1q : 0 < 1 - gp.q := by linarith
  set T : ℝ := (((j : ℝ) + 1) ^ 2 * 4 ^ j) ^ 2 * c₁ ^ 2 * c₂ ^ 2 with hT
  set KQ : ℝ := ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * Cf with hKQ
  set C : ℝ := (2 + 2 * T + 12 * KQ) * H ^ 2 +
    16 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 4 / (1 - gp.q) ^ 2 with hC
  refine ⟨C, by positivity, ?_⟩
  intro l _ H0 E γ s κ Z φ rev ξ G hH0 hE hγ hγ1 hs hκ hξ hφ hp hg hJ hcomp hM hnorm
  obtain ⟨hherm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH0 hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  obtain ⟨hh, hy, hc, hmγ, hrow, hsym, hXi, hCab, hW, hWu⟩ :=
    sd_facts hH0 hγ hp hd.symm ⟨hq0, hq1⟩ hg.1
  obtain ⟨hfu, hfv⟩ := hfb l H0 E γ s Z G hH0 hγ hp hg hM
  set B := srcB d κ ξ with hBdef
  have hB := sd_srcB_pos hherm hreal d hm hβ hν hG ⟨hq0, hq1⟩ hg.1 hκ hξ
  have hHB : 0 ≤ H * B := by positivity
  have hz : ∀ e ≤ j, sqSum (zj d (lipW d φ) e rev ξ) ≤ H * B ∧
      wNorm 4 d.mass (zj d (lipW d φ) e rev ξ) ^ 2 ≤ H * B := fun e he => by
    obtain ⟨h1, h2⟩ := hnorm e he rev
    exact sd_src_le d φ e rev ξ hB hH1 (h1.trans (hHe e he).1) (h2.trans (hHe e he).2)
  have hA : ∀ r ≤ j, ∀ rev' : Bool, OpNormLe (cOp d φ r rev') c₁ ∧ ∀ x : Site l → ℂ,
      wNorm 4 d.mass (cOp d φ r rev' *ᵥ x) ≤ c₁ * wNorm (4 / 3) d.mass x ∧
        wNorm 4 d.mass (cOp d φ r rev' *ᵥ x) ≤ c₁ * Real.sqrt (sqSum x) := fun r hr rev' =>
    hE1 l H0 E γ s Z φ rev' r G hH0 hE hγ hγ1 hs hφ hp hg hcomp hM (by omega)
  have hA2 : ∀ r ≤ j, ∀ rev' : Bool, ∀ x : Site l → ℂ,
      wNorm 4 d.mass (cOp d φ r rev' *ᵥ x) ^ 2 ≤ c₁ ^ 2 * sqSum x := fun r hr rev' x => by
    have h2 := pow_le_pow_left₀ (sd_w4_nonneg hc _) ((hA r hr rev').2 x).2 2
    rwa [mul_pow, Real.sq_sqrt (sd_sqSum_nonneg _)] at h2
  set z := zj d (lipW d φ) j rev ξ with hzdef
  set P : Site l → Site l → ℂ := fun i => ∑ r ∈ Finset.range (j + 1),
    ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
      fun a => d.Zdir i a * zj d (lipW d φ) (j - r) rev ξ a)
    with hPdef
  set Q : Site l → Site l → ℂ := fun i => ∑ r ∈ Finset.range (j + 1),
    ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
      fun a => (if rev then star (d.u i a) else d.u i a) * zj d (lipW d φ) (j - r) rev ξ a)
    with hQdef
  have hMx : ∀ i x, ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i =
      (-∑ r ∈ Finset.range (j + 1), ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ
        fun a => (if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a))
        x := fun i x => congrFun (sd_M_vec hH0 hγ hp hd.symm φ j rev ξ i) x
  have hMPQ : ∀ i x, ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i = -P i x + Q i x := fun i x => by
    rw [hMx, sd_M_split d hXi φ j rev ξ i]
    rfl
  have hKJ : ∀ r ≤ j, Real.sqrt (d.J (2 * r)) ≤ max KJ 1 := fun r hr => by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 := (hJ r hr).trans (le_max_left KJ 1)
    have h2 : (1 : ℝ) ≤ max KJ 1 := le_max_right _ _
    nlinarith
  have hP := sd_bareF d hm hc φ j rev (fun e => zj d (lipW d φ) e rev ξ) z (K := max KJ 1)
    fun r hr i => (sd_cOp_colJ d hm hc hsym hCab hφ r rev i z).trans
      (mul_le_mul_of_nonneg_left (hKJ r hr) (sq_nonneg _))
  have hQ : ∑ i, wNorm 4 d.mass (Q i) ^ 2 ≤ KQ * γ * (H * B) := by
    have h := sd_unoise_bd d φ j rev ξ (fun v => wNorm 4 d.mass v ^ 2)
      (fun s v => sd_w4_sum hc s v) (sd_w4_smul hc) (fun v => sq_nonneg _)
      (c₁ := c₁) (U := Cf * γ) (HB := H * B) (by positivity)
      (fun r hr x => hA2 r hr rev x) hfu (fun e he => (hz e he).1)
    refine h.trans (le_of_eq ?_)
    rw [hKQ]
    ring
  have hΔ : wNorm 4 d.mass (fun x => ((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
      ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x) ^ 2 ≤
      T * γ * (H * B) := by
    rw [sd_D_vec d hh.le hm.ne' φ j rev ξ]
    exact (sd_drift_bd d hc φ j rev ξ (c₁ := c₁) (c₂ := c₂) (HB := H * B) hγ.le
      (fun r hr => (hA r hr rev).1) (fun r hr x => ((hA r hr rev).2 x).2)
      (fun t ht => hE2 l H0 E γ s Z φ rev t G hH0 hE hγ hγ1 hs hφ hp hg hcomp hM (by omega))
      (fun e he => (hz e he).1)).2
  have hW4 : wNorm 4 d.mass z ^ 4 ≤ (H * B) ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hz j le_rfl).2 2
  obtain ⟨hgen, hbr⟩ := sd_F_eq hH0 hγ hp hd.symm φ j rev ξ
  refine ⟨?_, ?_⟩
  · rw [hgen]
    have hK2S : 0 ≤ ((j : ℝ) + 1) * 4 ^ j * (wNorm 4 d.mass z ^ 2 * max KJ 1) *
        ∑ e ∈ Finset.range (j + 1), sqSum (zj d (lipW d φ) e rev ξ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => sd_sqSum_nonneg _)
    refine (sd_F_core hc (j := j) hγ hγ1 (by positivity) hHB hK2S z _ _ P Q hMPQ
      (hz j le_rfl).2 hΔ hP hQ).trans ?_
    have e1 : (2 + 2 * T + 12 * KQ) * (H * B) ^ 2 * Real.sqrt γ ≤ C * B ^ 2 * Real.sqrt γ := by
      have e2 : 0 ≤ 16 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 4 / (1 - gp.q) ^ 2 := by
        positivity
      have e3 : (2 + 2 * T + 12 * KQ) * H ^ 2 ≤ C := by linarith
      have e4 := mul_le_mul_of_nonneg_right e3 (by positivity : (0 : ℝ) ≤ B ^ 2 * Real.sqrt γ)
      have e5 : (2 + 2 * T + 12 * KQ) * (H * B) ^ 2 * Real.sqrt γ =
          (2 + 2 * T + 12 * KQ) * H ^ 2 * (B ^ 2 * Real.sqrt γ) := by ring
      linarith
    have e6 : 12 * (((j : ℝ) + 1) * 4 ^ j * (wNorm 4 d.mass z ^ 2 * max KJ 1) *
        ∑ e ∈ Finset.range (j + 1), sqSum (zj d (lipW d φ) e rev ξ)) =
        12 * (((j : ℝ) + 1) * 4 ^ j * max KJ 1) * wNorm 4 d.mass z ^ 2 *
          ∑ e ∈ Finset.range (j + 1), sqSum (zj d (lipW d φ) e rev ξ) := by ring
    linarith
  · rw [hbr]
    have hK : 0 ≤ γ / (1 - gp.q) ^ 2 := by positivity
    set v : Site l → ℂ := fun a => ((‖z a‖ ^ 2 / d.mass a : ℝ) : ℂ) * z a with hvdef
    have hpt : ∀ i, (4 * ∑ x, ‖z x‖ ^ 2 * (star (z x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
        noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i)).re / d.mass x) ^ 2 ≤
        16 * ‖∑ x, star (v x) * (-∑ r ∈ Finset.range (j + 1),
          ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ fun a =>
            (if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a)) x‖ ^ 2 :=
      fun i => by
        have e : ∑ x, ‖z x‖ ^ 2 * (star (z x) * (((Real.sqrt (d.h * d.y x) : ℝ) : ℂ) *
            noiseCoef γ (gEnt H0 E γ φ j rev ξ x) (Z, s) i)).re / d.mass x =
            (∑ x, star (v x) * (-∑ r ∈ Finset.range (j + 1),
              ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ fun a =>
                (if rev then star (d.ξ i a) else d.ξ i a) *
                  zj d (lipW d φ) (j - r) rev ξ a)) x).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hMx, hvdef]
          simp only
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
          ring
        rw [e, mul_pow]
        have h := Complex.abs_re_le_norm (∑ x, star (v x) * (-∑ r ∈ Finset.range (j + 1),
          ((j.choose r : ℕ) : ℂ) • (cOp d φ r rev *ᵥ fun a =>
            (if rev then star (d.ξ i a) else d.ξ i a) * zj d (lipW d φ) (j - r) rev ξ a)) x)
        have h2 := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
        rw [show (4 : ℝ) ^ 2 = 16 by norm_num]
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
    rw [← Finset.mul_sum]
    have b2 := sd_white_M d hc _ hK (hW rev) φ j rev v (fun e => zj d (lipW d φ) e rev ξ)
    have hv43 : wNorm (4 / 3) d.mass v ^ 2 ≤ (H * B) ^ 3 := by
      have h0 : 0 ≤ wNorm (4 / 3) d.mass v :=
        Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
          mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
      have h1 : wNorm (4 / 3) d.mass v ^ 4 ≤ ((H * B) ^ 2) ^ 3 := by
        rw [hvdef, sd_w43_pow hc, ← sd_w4_pow hc]
        exact pow_le_pow_left₀ (by positivity) hW4 3
      have h2 : (wNorm (4 / 3) d.mass v ^ 2) ^ 2 ≤ ((H * B) ^ 3) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        rw [← pow_mul] at h1
        exact h1
      exact (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) two_ne_zero).1 h2
    have b3 : ∑ r ∈ Finset.range (j + 1), wNorm 4 d.mass (cOp d φ r (!rev) *ᵥ v) ^ 2 *
        wNorm 4 d.mass (zj d (lipW d φ) (j - r) rev ξ) ^ 2 ≤
        ((j : ℝ) + 1) * (c₁ ^ 2 * (H * B) ^ 3 * (H * B)) := by
      have := Finset.sum_le_sum fun r (hr : r ∈ Finset.range (j + 1)) => by
        have hr' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have h1 := ((hA r hr' (!rev)).2 v).1
        have h2 := pow_le_pow_left₀ (sd_w4_nonneg hc _) h1 2
        rw [mul_pow] at h2
        have h3 := h2.trans (mul_le_mul_of_nonneg_left hv43 (sq_nonneg c₁))
        exact mul_le_mul h3 (hz (j - r) (Nat.sub_le j r)).2 (sq_nonneg _) (by positivity)
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
    have b4 := mul_le_mul_of_nonneg_left b3
      (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 1) * 4 ^ j * (γ / (1 - gp.q) ^ 2))
    have e3 : 16 * (((j : ℝ) + 1) * 4 ^ j * (γ / (1 - gp.q) ^ 2) * (((j : ℝ) + 1) *
        (c₁ ^ 2 * (H * B) ^ 3 * (H * B)))) =
        16 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 4 / (1 - gp.q) ^ 2 * B ^ 4 * γ := by
      field_simp
    have e4 : 16 * ((j : ℝ) + 1) ^ 2 * 4 ^ j * c₁ ^ 2 * H ^ 4 / (1 - gp.q) ^ 2 * B ^ 4 * γ ≤
        C * B ^ 4 * γ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hγ.le
      have : 0 ≤ (2 + 2 * T + 12 * KQ) * H ^ 2 := by positivity
      linarith
    have b5 := mul_le_mul_of_nonneg_left (b2.trans b4) (by norm_num : (0 : ℝ) ≤ 16)
    linarith

/-- (9.16) as a generator bound for `A_j = η*G'_jξ`, including `j = 0`:
`|drift A_j + jA_j/2| ≤ C B_{η,ξ}/√𝔪` and `d⟨A_j, Ā_j⟩/ds ≤ C B_{η,ξ}²/𝔪`. -/
theorem flow_Adrift (gp : GuardPar) (j : ℕ) :
    ∀ (HN HF : ℕ → ℝ) (sc : Schedule) (δ Amin κm κp : ℝ), sc.Valid δ Amin →
      0 ≤ gp.q → gp.q < 1 → 0 < κm → κm ≤ κp → j + 3 ≤ sc.k →
      ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s κ : ℝ)
      (Z : Site l → ℝ) (φ : Site l → ℝ) (rev : Bool) (η ξ : Site l → ℂ) (G : Spatial.CellGrid l),
      RealSym H0 → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 0 ≤ s → 0 < κ → η ≠ 0 → ξ ≠ 0 → IsLip φ →
      (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) gp.q gp.J gp.Ac gp.KV gp.K40 40 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      (∀ d' ≤ j, ∀ rev' : Bool, ∀ v ∈ ({η, ξ} : Set (Site l → ℂ)),
        normN (stateData' H0 E γ (Z, s)) κ φ d' rev' v ≤ HN d' ∧
        normF (stateData' H0 E γ (Z, s)) κ φ d' rev' v ≤ HF d') →
      ‖((genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s +
            (j : ℝ) / 2 * (star η ⬝ᵥ
              (gj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev *ᵥ
                ξ)).re : ℝ) : ℂ) +
          ((genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s +
            (j : ℝ) / 2 * (star η ⬝ᵥ
              (gj (stateData' H0 E γ (Z, s)) (lipW (stateData' H0 E γ (Z, s)) φ) j rev *ᵥ
                ξ)).im : ℝ) : ℂ) *
            Complex.I‖ ≤
          C * Real.sqrt (srcB (stateData' H0 E γ (Z, s)) κ η *
            srcB (stateData' H0 E γ (Z, s)) κ ξ) *
            Real.sqrt γ ∧
        bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s +
            bracketAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s ≤
          C * (srcB (stateData' H0 E γ (Z, s)) κ η * srcB (stateData' H0 E γ (Z, s)) κ ξ) * γ :=
  by
  intro HN HF sc δ Amin κm κp hv hq0 hq1 hκm hκmp hjk
  obtain ⟨c₂, hc₂, hE2⟩ := comm_driftBound κm κp gp sc δ Amin hv hq0 hq1 hκm hκmp
  set H : ℝ := 1 + ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) with hHdef
  have hH1 : 1 ≤ H := by
    have : 0 ≤ ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) :=
      Finset.sum_nonneg fun e _ => by positivity
    linarith
  have hHe : ∀ e ≤ j, HN e ≤ H ∧ HF e ≤ H := fun e he => by
    have hmem : e ∈ Finset.range (j + 1) := Finset.mem_range.2 (by omega)
    have h1 : |HN e| + |HF e| ≤ ∑ e ∈ Finset.range (j + 1), (|HN e| + |HF e|) :=
      Finset.single_le_sum (f := fun e => |HN e| + |HF e|) (fun e _ => by positivity) hmem
    have h2 := le_abs_self (HN e)
    have h3 := le_abs_self (HF e)
    have h4 := abs_nonneg (HN e)
    have h5 := abs_nonneg (HF e)
    constructor <;> linarith
  have h1q : 0 < 1 - gp.q := by linarith
  set L : ℝ := ((j : ℝ) + 1) * 2 ^ j * c₂ * H with hL
  have hL0 : 0 < L := by positivity
  set C : ℝ := ((j : ℝ) + 1) * 2 ^ j * L + ((j : ℝ) + 1) ^ 2 * 4 ^ j * H ^ 2 / (1 - gp.q) ^ 2
    with hC
  refine ⟨C, by positivity, ?_⟩
  intro l _ H0 E γ s κ Z φ rev η ξ G hH0 hE hγ hγ1 hs hκ hη hξ hφ hp hg hcomp hM hnorm
  obtain ⟨hherm, hreal, hm, hβ, hν, hG⟩ := commOps_root hH0 hγ hp
  set d := stateData' H0 E γ (Z, s) with hd
  obtain ⟨hh, hy, hc, hmγ, hrow, hsym, hXi, hCab, hW, hWu⟩ :=
    sd_facts hH0 hγ hp hd.symm ⟨hq0, hq1⟩ hg.1
  have hBη := sd_srcB_pos hherm hreal d hm hβ hν hG ⟨hq0, hq1⟩ hg.1 hκ hη
  have hBξ := sd_srcB_pos hherm hreal d hm hβ hν hG ⟨hq0, hq1⟩ hg.1 hκ hξ
  have hzη : ∀ e ≤ j, ∀ rev' : Bool, sqSum (zj d (lipW d φ) e rev' η) ≤ H * srcB d κ η ∧
      wNorm 4 d.mass (zj d (lipW d φ) e rev' η) ^ 2 ≤ H * srcB d κ η := fun e he rev' => by
    obtain ⟨h1, h2⟩ := hnorm e he rev' η (by simp)
    exact sd_src_le d φ e rev' η hBη hH1 (h1.trans (hHe e he).1) (h2.trans (hHe e he).2)
  have hzξ : ∀ e ≤ j, ∀ rev' : Bool, sqSum (zj d (lipW d φ) e rev' ξ) ≤ H * srcB d κ ξ ∧
      wNorm 4 d.mass (zj d (lipW d φ) e rev' ξ) ^ 2 ≤ H * srcB d κ ξ := fun e he rev' => by
    obtain ⟨h1, h2⟩ := hnorm e he rev' ξ (by simp)
    exact sd_src_le d φ e rev' ξ hBξ hH1 (h1.trans (hHe e he).1) (h2.trans (hHe e he).2)
  obtain ⟨hgRe, hgIm, hbr⟩ := srcA_genAt H0 E γ Z s hH0 hγ hp φ j rev η ξ
  have hsγ : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  refine ⟨?_, ?_⟩
  · -- the drift
    have hgen := gEnt_gen H0 E γ Z s hH0 hγ hp φ j rev ξ
    rw [hd.symm] at hgen
    set X : ℂ := ∑ x, star (η x) *
      ((commW (lipW d φ))^[j] (if rev then (driftG d)ᴴ else driftG d) *ᵥ ξ) x with hX
    have hA : star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ) =
        ∑ x, star (η x) * gEnt H0 E γ φ j rev ξ x (Z, s) := by
      rw [hd]
      rfl
    have hsum : ∑ x, star (η x) * gen γ (gEnt H0 E γ φ j rev ξ x) (Z, s) =
        -((j : ℂ) / 2) * (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)) + X := by
      rw [hA, hX, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hgen x]; ring
    have hcx : (((genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re) Z s +
        (j : ℝ) / 2 * (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).re : ℝ) : ℂ) +
        ((genAt H0 E γ (fun d => (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im) Z s +
        (j : ℝ) / 2 * (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)).im : ℝ) : ℂ) * Complex.I) = X := by
      rw [hgRe, hgIm, hsum]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hcx, hX, sd_A_drift]
    have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hBB : 0 ≤ Real.sqrt (srcB d κ η * srcB d κ ξ) * Real.sqrt γ := by positivity
    have hS : ∀ r ≤ j, ‖∑ a, star (zj d (lipW d φ) r (!rev) η a) *
        (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
          (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) a‖ ≤
        L * (Real.sqrt (srcB d κ η * srcB d κ ξ) * Real.sqrt γ) := fun r hr => by
      have hY : sqSum (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
          (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) ≤
          ((j : ℝ) + 1) ^ 2 * 4 ^ j * (c₂ ^ 2 * γ * (H * srcB d κ ξ)) := by
        refine (sd_Q_binom_le sqSum (fun s v => sd_sqSum_sum s v) sd_sqSum_smul sd_sqSum_nonneg
          (j - r) _ (T := c₂ ^ 2 * γ * (H * srcB d κ ξ)) fun t ht => ?_).trans ?_
        · refine (hE2 l H0 E γ s Z φ rev t G hH0 hE hγ hγ1 hs hφ hp hg hcomp hM (by omega)
            _).trans ?_
          rw [mul_pow, Real.sq_sqrt hγ.le]
          exact mul_le_mul_of_nonneg_left ((hzξ (j - r - t) (by omega) rev).1) (by positivity)
        · exact mul_le_mul_of_nonneg_right (sd_poly_mono (Nat.sub_le j r)) (by positivity)
      refine (sd_cs2 _ _).trans ?_
      rw [← Real.sqrt_mul (sd_sqSum_nonneg _)]
      have hprod : sqSum (zj d (lipW d φ) r (!rev) η) *
          sqSum (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
            (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) ≤
          (L * (Real.sqrt (srcB d κ η * srcB d κ ξ) * Real.sqrt γ)) ^ 2 := by
        refine (mul_le_mul (hzη r hr (!rev)).1 hY (sd_sqSum_nonneg _) (by positivity)).trans
          (le_of_eq ?_)
        have e1 : (Real.sqrt (srcB d κ η * srcB d κ ξ) * Real.sqrt γ) ^ 2 =
            srcB d κ η * srcB d κ ξ * γ := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hγ.le]
        rw [mul_pow L, e1, hL, h4]
        ring
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.range (j + 1), ‖((j.choose r : ℕ) : ℂ) * ((-1) ^ r *
          ∑ a, star (zj d (lipW d φ) r (!rev) η a) *
            (∑ t ∈ Finset.range (j - r + 1), (((j - r).choose t : ℕ) : ℂ) •
              (vOp d φ t rev *ᵥ zj d (lipW d φ) (j - r - t) rev ξ)) a)‖
        ≤ ∑ r ∈ Finset.range (j + 1), 2 ^ j * (L * (Real.sqrt (srcB d κ η * srcB d κ ξ) *
            Real.sqrt γ)) := Finset.sum_le_sum fun r hr => by
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact mul_le_mul (sd_choose_le j r) (hS r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)))
            (norm_nonneg _) (by positivity)
      _ = ((j : ℝ) + 1) * 2 ^ j * L * (Real.sqrt (srcB d κ η * srcB d κ ξ) * Real.sqrt γ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ C * Real.sqrt (srcB d κ η * srcB d κ ξ) * Real.sqrt γ := by
          rw [mul_assoc C]
          refine mul_le_mul_of_nonneg_right ?_ hBB
          have : 0 ≤ ((j : ℝ) + 1) ^ 2 * 4 ^ j * H ^ 2 / (1 - gp.q) ^ 2 := by positivity
          linarith
  · rw [hbr]
    simp only [sd_A_noise hH0 hγ hp hd.symm, norm_neg]
    have hK : 0 ≤ γ / (1 - gp.q) ^ 2 := by positivity
    refine (sd_white_sum hc (fun i a => if rev then star (d.ξ i a) else d.ξ i a) hK (hW rev) j
      (fun r => zj d (lipW d φ) r (!rev) η) (fun r => zj d (lipW d φ) (j - r) rev ξ)).trans ?_
    calc ((j : ℝ) + 1) * 4 ^ j * (γ / (1 - gp.q) ^ 2) * ∑ r ∈ Finset.range (j + 1),
          wNorm 4 d.mass (zj d (lipW d φ) r (!rev) η) ^ 2 *
            wNorm 4 d.mass (zj d (lipW d φ) (j - r) rev ξ) ^ 2
        ≤ ((j : ℝ) + 1) * 4 ^ j * (γ / (1 - gp.q) ^ 2) * ∑ r ∈ Finset.range (j + 1),
          (H * srcB d κ η) * (H * srcB d κ ξ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
          have hr' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
          exact mul_le_mul (hzη r hr' (!rev)).2 (hzξ (j - r) (Nat.sub_le j r) rev).2
            (sq_nonneg _) (by positivity)
      _ = ((j : ℝ) + 1) ^ 2 * 4 ^ j * H ^ 2 / (1 - gp.q) ^ 2 *
          (srcB d κ η * srcB d κ ξ) * γ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ C * (srcB d κ η * srcB d κ ξ) * γ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            hγ.le
          have : 0 ≤ ((j : ℝ) + 1) * 2 ^ j * L := by positivity
          linarith


end Anderson2D.Flow
