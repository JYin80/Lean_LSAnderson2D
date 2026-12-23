module

public import Anderson2D.Profiles.ApertureRows
public import Anderson2D.Profiles.SphereDrift
public import Anderson2D.Profiles.SphereEnds
public import Anderson2D.Profiles.GridBridge
public import Anderson2D.Profiles.SplitStage

/-!
# The reverse bound for the experiment family, (45.9) [eq:FA5]

At the top scale and the terminal time, twice the retained quantity dominates the terminal
energy up to `𝓑^{-10}`, for the experiment family under the inputs of §45.1.1 [step:FA1],
(45.9). The file proves the one-sided form of (45.10) [ph:reverse] at one experiment
(`reverseBound_drift`), the identity between the retained mean `⟨A_n⟩` on a stage grid and the
Riemann sum of the mean of `F_n^*` of (45.3) [ph:sphere], and the scale rows of §45.1.2
[step:FA2] that close (45.9) at `T = C_T K` and `n = n_top`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Scattering matrices and copy fractions -/

section Basic

open Anderson2D.Boundary Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable {N : ℕ} [NeZero N]

/-- The entries of `S − 1 = 2i √a G √a`. -/
private theorem rb_scat_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) :
    (scatMatrix H a E 0 - 1) x y = 2 * Complex.I * ((Real.sqrt (a x) : ℝ) : ℂ) *
      scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem rb_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- The chord distances are nonnegative. -/
private theorem rb_chordSq_nonneg (x y : Site N) : 0 ≤ chordSq N x y :=
  le_trans (by positivity) (chordSq_ge_torusDist x y)

/-- The site energies are nonnegative. -/
private theorem rb_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (rb_chordSq_nonneg i j)

/-- Each row of a unitary matrix has unit norm. -/
private theorem rb_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `Σ_j |S_ij − δ_ij|² = 2(1 − Re S_ii)` for unitary `S`. -/
private theorem rb_alpha_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
  have hrow := rb_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
  ring

/-- `d_i ≤ (16N²/π²)(1 − Re S_ii)` for unitary `S`. -/
private theorem rb_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hsum := rb_alpha_eq hS i
  have hdiam : ∀ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤
      ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
        Finset.sum_le_sum fun j _ => hdiam j
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring

/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem rb_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ‖S i i‖ ≤ 1 := by
  have hrow := rb_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

/-- `d_i ≤ 32N²/π²` for unitary `S`. -/
private theorem rb_site_le' {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) : siteEnergy S i ≤ 32 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by
  have h1 := rb_site_le hS i
  have h2 : -1 ≤ (S i i).re := by
    have := Complex.abs_re_le_norm (S i i)
    have := rb_diag_le hS i
    have := neg_abs_le (S i i).re
    linarith
  have h3 : 0 ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show 1 - (S i i).re ≤ 2 by linarith) h3
  have h5 : 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * 2 = 32 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by ring
  linarith

/-- `|μ| ≤ 1/(1 − |b|)` for a probability law of the shift and `|b| < 1`. -/
private theorem rb_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
    (hβ : 0 < β) {b : ℂ} (hb : ‖b‖ < 1) : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
  have hb' : ¬ ‖b‖ = 1 := hb.ne
  simp only [closeMean, hb', ↓reduceIte]
  have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
    intro y
    have hz := norm_closePhase hβ y
    have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
      rw [norm_one, norm_mul, hz, mul_one] at this
      linarith
    have hpos : 0 < 1 - ‖b‖ := by linarith
    rw [closeGamma, norm_div, hz]
    exact one_div_le_one_div_of_le hpos hden
  have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
  rwa [probReal_univ, mul_one] at this

/-- `|μ_i| d_i ≤ 16N²/(π² p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary
`S`, `0 < p < 1`. -/
private theorem rb_mean_site_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * siteEnergy S i ≤
      16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
  have hd := rb_site_le hS i
  have hd0 := rb_site_nonneg S i
  have hs := rb_diag_le hS i
  set s := S i i with hsdef
  have hR : 0 < 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    positivity
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have : siteEnergy S i = 0 :=
      le_antisymm (by rw [heq, sub_self, mul_zero] at hd; exact hd) hd0
    rw [this, mul_zero]
    exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by
    have : 0 < 1 - s.re := by linarith
    have : 0 < 1 - p := by linarith
    positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ := rb_closeMean_le (ν := ν) hβ hb1
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by
      have : 0 < 1 - s.re := by linarith
      have : 0 < 1 - p := by linarith
      positivity) hbsq
  calc ‖closeMean ν β b‖ * siteEnergy S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) *
          (16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - s.re)) :=
        mul_le_mul (hμ.trans (h2.trans h3)) hd hd0 (by
          have : 0 < 1 - s.re := by linarith
          have : 0 < 1 - p := by linarith
          positivity)
    _ = 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
        have : 1 - s.re ≠ 0 := by linarith
        have : 1 - p ≠ 0 := by linarith
        field_simp


end Basic

section CopyFrac

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- At most `n_cp` copies are open. -/
private theorem rb_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem rb_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem rb_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (rb_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- `p ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem rb_copyP_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (rb_beta_nonneg hτ1) (rb_copyT_nonneg hτ0 hτ1 A i)

/-- `0 ≤ ω ≤ 1` for `0 < τ ≤ 1`. -/
private theorem rb_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := rb_beta_nonneg hτ1
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn
    unfold copyT; linarith
  refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  unfold copyOmega copyP
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  linarith

/-- With an open copy, `0 < p < 1`. -/
private theorem rb_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have htβ : τ + copyBeta τ ncp ≤ copyT τ A i := by
    unfold copyT
    nlinarith
  have ht0 : 0 < copyT τ A i := by linarith
  refine ⟨div_pos hβ ht0, ?_⟩
  rw [copyP, div_lt_one ht0]; linarith

end CopyFrac

/-! ### One closure of an open copy, (37.4) -/

section CloseStep

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The Hamiltonian after closures depends on the shifts of the closed copies only. -/
private theorem rb_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {Y Y' : Site N × Fin ncp → ℝ} (h : ∀ c ∈ A, Y c = Y' c) :
    physHam H σ A Y = physHam H σ A Y' := by
  unfold physHam
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h _ hk]
  · rfl

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem rb_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  have hc : openCount (insert (i, k₀) A) x = openCount A x := by
    unfold openCount
    congr 1
    ext k
    simp [h]
  unfold copyT
  rw [hc]

/-- A closure at a site of strength `0` leaves the state unchanged. -/
private theorem rb_state_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} (τ : ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσ : σ i = 0)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) Y E = physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) Y = physHam H σ A Y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Finset.mem_insert, hx]
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · rw [rb_copyT_of_ne k₀ hx]
  unfold physCopyState
  rw [h1, h2]

/-- The rows of `S − 1` at a site of strength `0` vanish. -/
private theorem rb_scat_row_zero (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) {i : Site N} (hi : a i = 0) (j : Site N) : (scatMatrix H a E 0 - 1) i j = 0 := by
  rw [rb_scat_sub_one, hi]
  simp

/-- `2p(1 − p)(1 − Re s) ≤ 1 − |1 + p(s − 1)|²` for `|s| ≤ 1`. -/
private theorem rb_b_sq {s : ℂ} (hs : ‖s‖ ≤ 1) (p : ℝ) :
    2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖1 + (p : ℂ) * (s - 1)‖ ^ 2 := by
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.sub_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero,
    Complex.add_im, Complex.mul_im, add_zero, zero_add]
  nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hsn)]

/-- The closure denominator `1 − z b` does not vanish at a unit phase `z = (y + iβ)/(y − iβ)`,
`β > 0`, for `b = 1 + p(s − 1)`, `|s| ≤ 1`, `0 < p < 1`. -/
private theorem rb_hd {s : ℂ} (hs : ‖s‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    1 - closePhase β y * (1 + (p : ℂ) * (s - 1)) ≠ 0 := by
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have him : s.im = 0 := by nlinarith
    have hs1 : s = 1 := Complex.ext (by simp [heq]) (by simp [him])
    rw [hs1, sub_self, mul_zero, add_zero, mul_one]
    intro h
    have hden : (y : ℂ) - β * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      linarith
    have h1 : closePhase β y = 1 := by linear_combination -h
    unfold closePhase at h1
    rw [div_eq_one_iff_eq hden] at h1
    have := congrArg Complex.im h1
    simp at this
    linarith
  · have hb := rb_b_sq hs p
    have hpos : 0 < 2 * p * (1 - p) * (1 - s.re) := by
      have : 0 < 1 - p := by linarith
      have : 0 < 1 - s.re := by linarith
      positivity
    have hb1 : ‖1 + (p : ℂ) * (s - 1)‖ < 1 := by
      have := norm_nonneg (1 + (p : ℂ) * (s - 1))
      nlinarith
    intro h
    have h1 : closePhase β y * (1 + (p : ℂ) * (s - 1)) = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_closePhase hβ, one_mul, norm_one] at h2
    linarith

end CloseStep

section CopyLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- The entry of `J` outside the column of the site of the row vanishes. -/
private theorem rb_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp}
    {i : ι} (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`. -/
private theorem rb_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp))
    (S : Matrix ι ι ℂ) (c c' : CopyIdx ι ncp) :
    copyMatrix τ A S c c' = (1 : Matrix (CopyIdx ι ncp) (CopyIdx ι ncp) ℂ) c c' +
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 c'.1 * (copyIso τ A c' c'.1 : ℂ) := by
  unfold copyMatrix
  rw [Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  have h1 : ∀ j, ∑ i, (copyIso τ A c i : ℂ) * (S - 1) i j =
      (copyIso τ A c c.1 : ℂ) * (S - 1) c.1 j := by
    intro j
    rw [Finset.sum_eq_single c.1]
    · intro i _ hi
      rw [rb_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [rb_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The data energy depends only on the off-diagonal moduli. -/
private theorem rb_dataEnergy_congr {κ : Type*} [Fintype κ] {X Y : Matrix κ κ ℂ}
    (h : ∀ c c', c ≠ c' → ‖X c c'‖ = ‖Y c c'‖) (x : κ → ℝ) :
    dataEnergy X x = dataEnergy Y x := by
  unfold dataEnergy
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc : c = c'
  · subst hc; simp
  · rw [h c c' hc]

/-- The energy of real data after the aggregate update is the copy energy of the Redheffer step
at a unit phase (Section 37.2.1, (37.4)). -/
private theorem rb_close_data {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (S : Matrix ι ι ℂ) {z : ℂ} (hz : ‖z‖ = 1) (x : ι → ℝ) :
    dataEnergy (1 + closeAggregate S (copyP τ A i) i
        (closeGamma (copyMatrix τ A S (i, some k₀) (i, some k₀)) z)) x =
      dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (fun c => x c.1) := by
  rw [← dataEnergy_copyMatrix hτ0 hτ1.le hncp (insert (i, k₀) A)]
  refine rb_dataEnergy_congr (fun c c' hcc => ?_) _
  have hpt : portTrans z = 0 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    simp [portTrans, this]
  have hiso : copyIso τ (insert (i, k₀) A) (i, some k₀) i = 0 := by simp [copyIso]
  by_cases hc : c = (i, some k₀)
  · subst hc
    have hc' : c' ≠ (i, some k₀) := fun h => hcc h.symm
    rw [rb_copyMatrix_apply, Matrix.one_apply_ne hcc]
    simp only [hiso]
    simp [redheffer, hc', hpt]
  · by_cases hc' : c' = (i, some k₀)
    · subst hc'
      rw [rb_copyMatrix_apply, Matrix.one_apply_ne hcc]
      simp only [hiso]
      simp [redheffer, hc, hpt]
    · rw [copyMatrix_close hτ0 hτ1 hncp ha S z hc hc']

omit [Fintype ι] in
/-- The squares of the entries of `J` in one column sum to `1`: `τ/t_i + n_i p_i = 1`. -/
private theorem rb_copyIso_sq_sum {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : ∑ o : Option (Fin ncp), (copyIso τ A (i, o) i) ^ 2 = 1 := by
  have ht : 0 < copyT τ A i := lt_of_lt_of_le hτ0 (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hp : 0 ≤ copyP τ A i :=
    div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) ht.le
  rw [Fintype.sum_option]
  simp only [copyIso, ite_true, Option.elim_none, Option.elim_some]
  have h1 : ∀ k : Fin ncp, ((if (i, k) ∈ A then (0 : ℝ) else Real.sqrt (copyP τ A i)) ^ 2) =
      if (i, k) ∉ A then copyP τ A i else 0 := by
    intro k
    by_cases hk : (i, k) ∈ A <;> simp [hk, Real.sq_sqrt hp]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Real.sq_sqrt (div_nonneg hτ0.le ht.le)]
  have hn : (((Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).card : ℕ) : ℝ) =
      openCount A i := rfl
  rw [hn]
  unfold copyP
  have hT : copyT τ A i = τ + copyBeta τ ncp * openCount A i := rfl
  field_simp
  rw [hT]
  ring

/-- The row of an open copy against data vanishing at its site:
`Σ_c |Ŝ_{ac}|² g(c.1) = p_i Σ_j |B_ij|² g(j)` for `g(i) = 0`. -/
private theorem rb_copy_row {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (ι × Fin ncp)} {i : ι} {k : Fin ncp} (ha : (i, k) ∉ A) (S : Matrix ι ι ℂ)
    (g : ι → ℝ) (hg : g i = 0) :
    ∑ c, ‖copyMatrix τ A S (i, some k) c‖ ^ 2 * g c.1 =
      copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * g j := by
  have ht : 0 < copyT τ A i := lt_of_lt_of_le hτ0 (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hp : 0 ≤ copyP τ A i :=
    div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) ht.le
  have hwa : (copyIso τ A (i, some k) i) ^ 2 = copyP τ A i := by
    simp [copyIso, ha, Real.sq_sqrt hp]
  have hpt : ∀ c : CopyIdx ι ncp, ‖copyMatrix τ A S (i, some k) c‖ ^ 2 * g c.1 =
      copyP τ A i * ((copyIso τ A c c.1) ^ 2 * (‖(S - 1) i c.1‖ ^ 2 * g c.1)) := by
    intro c
    by_cases h : c.1 = i
    · rw [h, hg]; ring
    · have hne : (i, some k) ≠ c := fun e => h (by rw [← e])
      rw [rb_copyMatrix_apply, Matrix.one_apply_ne hne, zero_add, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs]
      dsimp only
      rw [hwa]
      ring
  simp only [hpt, ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, rb_copyIso_sq_sum hτ0 hτ1 A j, one_mul]

/-- The exact change of the data energy at one closure with `x_a = 0`, `|z| = 1`. -/
private theorem rb_trace_eq {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ)
    (hsym : sᵀ = s) (x : ι → ℝ) (a : ι) (hx : x a = 0) {z : ℂ} (hz : ‖z‖ = 1)
    (hd : 1 - z * s a a ≠ 0) :
    dataEnergy (redheffer s a z) x = dataEnergy s x -
      4 * (closeGamma (s a a) z * traceQ s x a).re -
      2 * ‖closeGamma (s a a) z‖ ^ 2 * (∑ i, x i * ‖s i a‖ ^ 2) ^ 2 := by
  have hR := redheffer_mem_unitaryGroup' hs a hz.le hd
  rw [dataEnergy_eq_form hR, dataEnergy_eq_form hs, dataForm_redheffer hsym x a hx z]
  ring

end CopyLevel

/-! ### The closure identity for vector data -/

section VecClose

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ} {d : ℕ}

/-- The total row energy of vector data in `ℝᵈ` is the sum of the data energies of its
coordinates. -/
private theorem rb_den_eq (S : Matrix ι ι ℂ) (f : ι → EuclideanSpace ℝ (Fin d)) :
    ∑ k, rowEn (scatW S) f k = ∑ m, dataEnergy S (fun l => f l m) := by
  have hpt : ∀ k l, scatW S k l * ‖f k - f l‖ ^ 2 =
      ∑ m : Fin d, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 := by
    intro k l
    rw [← Finset.mul_sum]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [EuclideanSpace.real_norm_sq_eq]
      simp only [scatW, Matrix.sub_apply, Matrix.one_apply_ne hkl, sub_zero, PiLp.sub_apply]
  calc ∑ k, rowEn (scatW S) f k = ∑ k, ∑ l, ∑ m : Fin d, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l
    _ = ∑ k, ∑ m : Fin d, ∑ l, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ m : Fin d, ∑ k, ∑ l, ‖S k l‖ ^ 2 * (f k m - f l m) ^ 2 := Finset.sum_comm
    _ = ∑ m, dataEnergy S (fun l => f l m) := rfl

omit [DecidableEq ι] in
/-- The coordinates of the row centroid of vector data in `ℝᵈ`. -/
private theorem rb_rowCent_apply (W : ι → ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin d)) (i : ι)
    (m : Fin d) : rowCent W f i m = ∑ j, W i j * (f j m - f i m) := by
  unfold rowCent
  change (WithLp.ofLp (∑ k, W i k • (f k - f i))) m = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- The closure identity at the aggregate level for vector data in `ℝᵈ`: the trace term `Q`
satisfies `|Q| ≤ p_i d_i` and at every unit phase `z`,
`Σ_k d_k(S') = Σ_k d_k(S) − 4 Re(γ Q) − 2|γ|² p_i² |D_i|²` (§37.2.3, §42.1.2 [step:Y3]). -/
private theorem rb_close_vec {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    (f : ι → EuclideanSpace ℝ (Fin d)) (X : Fin d → CopyIdx ι ncp → ℝ)
    (hX : ∀ m c, X m c = f c.1 m - f i m) :
    ‖∑ m, traceQ (copyMatrix τ A S) (X m) (i, some k₀)‖ ≤ copyP τ A i * rowEn (scatW S) f i ∧
      ∀ z : ℂ, ‖z‖ = 1 → 1 - z * (1 + (copyP τ A i : ℂ) * (S - 1) i i) ≠ 0 →
        ∑ k, rowEn (scatW (1 + closeAggregate S (copyP τ A i) i
            (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z))) f k =
          (∑ k, rowEn (scatW S) f k) -
            4 * (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z *
              ∑ m, traceQ (copyMatrix τ A S) (X m) (i, some k₀)).re -
            2 * ‖closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z‖ ^ 2 * copyP τ A i ^ 2 *
              ‖rowCent (scatW S) f i‖ ^ 2 := by
  have hb : copyMatrix τ A S (i, some k₀) (i, some k₀) = 1 + (copyP τ A i : ℂ) * (S - 1) i i :=
    copyMatrix_self hτ0 hτ1.le hncp ha S
  have hT : copyMatrix τ A S ∈ unitaryGroup (CopyIdx ι ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hTs : (copyMatrix τ A S)ᵀ = copyMatrix τ A S := copyMatrix_transpose τ A hsym
  have hsymT : ∀ c, copyMatrix τ A S c (i, some k₀) = copyMatrix τ A S (i, some k₀) c :=
    fun c => by rw [← Matrix.transpose_apply (copyMatrix τ A S) (i, some k₀) c, hTs]
  have hXa : ∀ m, X m (i, some k₀) = 0 := fun m => by rw [hX]; ring
  have hrow2 : ∀ m, ∑ c, X m c ^ 2 * ‖copyMatrix τ A S c (i, some k₀)‖ ^ 2 =
      copyP τ A i * ∑ j, ‖(S - 1) i j‖ ^ 2 * (f j m - f i m) ^ 2 := by
    intro m
    rw [← rb_copy_row hτ0 hτ1.le ha S (fun j => (f j m - f i m) ^ 2) (by simp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hsymT, hX]
    ring
  have hrow1 : ∀ m, ∑ c, X m c * ‖copyMatrix τ A S c (i, some k₀)‖ ^ 2 =
      copyP τ A i * rowCent (scatW S) f i m := by
    intro m
    rw [rb_rowCent_apply]
    simp only [scatW]
    rw [← rb_copy_row hτ0 hτ1.le ha S (fun j => f j m - f i m) (by simp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hsymT, hX]
    ring
  refine ⟨?_, ?_⟩
  · calc ‖∑ m, traceQ (copyMatrix τ A S) (X m) (i, some k₀)‖
        ≤ ∑ m, ‖traceQ (copyMatrix τ A S) (X m) (i, some k₀)‖ := norm_sum_le _ _
      _ ≤ ∑ m, ∑ c, X m c ^ 2 * ‖copyMatrix τ A S c (i, some k₀)‖ ^ 2 :=
          Finset.sum_le_sum fun m _ => norm_traceQ_le hT hTs (X m) (i, some k₀)
      _ = copyP τ A i * rowEn (scatW S) f i := by
          simp only [hrow2, ← Finset.mul_sum]
          congr 1
          unfold rowEn
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, norm_sub_rev, EuclideanSpace.real_norm_sq_eq]
          simp only [scatW, PiLp.sub_apply]
  · intro z hz hd
    have hd' : 1 - z * copyMatrix τ A S (i, some k₀) (i, some k₀) ≠ 0 := by rw [hb]; exact hd
    have hm : ∀ m, dataEnergy (1 + closeAggregate S (copyP τ A i) i
        (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z)) (fun l => f l m) =
        dataEnergy S (fun l => f l m) -
          4 * (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z *
            traceQ (copyMatrix τ A S) (X m) (i, some k₀)).re -
          2 * ‖closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) z‖ ^ 2 * copyP τ A i ^ 2 *
            rowCent (scatW S) f i m ^ 2 := by
      intro m
      have hXm : X m = fun c => f c.1 m - f i m := funext (hX m)
      have e0 := rb_close_data hτ0 hτ1 hncp ha S hz (fun l => f l m)
      rw [hb] at e0
      have e1 : dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (fun c => f c.1 m) =
          dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (X m) := by
        rw [hXm, dataEnergy_sub_const]
      have e2 : dataEnergy S (fun l => f l m) = dataEnergy (copyMatrix τ A S) (X m) := by
        rw [hXm, dataEnergy_sub_const (copyMatrix τ A S) (fun c => f c.1 m),
          dataEnergy_copyMatrix hτ0 hτ1.le hncp A S (fun l => f l m)]
      have e3 := rb_trace_eq hT hTs (X m) (i, some k₀) (hXa m) hz hd'
      rw [hb, hrow1] at e3
      rw [e0, e1, e3, ← e2]
      ring
    rw [rb_den_eq, rb_den_eq]
    simp only [hm, Finset.sum_sub_distrib]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.mul_sum, Complex.re_sum]

end VecClose

/-! ### Integrals against a probability law -/

section Prob

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]

/-- A bounded measurable function is integrable against a finite measure. -/
private theorem rb_int {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ a, |g a| ≤ C) :
    Integrable g ρ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]; exact hC a)

end Prob

/-! ### The closure coefficient `γ` (§37.2.2) -/

section Gamma

/-- `ϖ|γ|² = 1 + 2 Re(bγ)` at a unit phase. -/
private theorem rb_gamma_id {b z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - b * z ≠ 0) :
    (1 - ‖b‖ ^ 2) * ‖closeGamma b z‖ ^ 2 = 1 + 2 * (b * closeGamma b z).re := by
  set γ := closeGamma b z with hγdef
  have hγw : γ * (1 - b * z) = z := by rw [hγdef, closeGamma]; exact div_mul_cancel₀ z hd
  have hγ : γ = z * (1 + b * γ) := by linear_combination hγw
  have h1 : ‖γ‖ ^ 2 = ‖1 + b * γ‖ ^ 2 := by
    conv_lhs => rw [hγ]
    rw [norm_mul, hz, one_mul]
  have h2 : ‖1 + b * γ‖ ^ 2 = 1 + 2 * (b * γ).re + (‖b‖ * ‖γ‖) ^ 2 := by
    rw [← norm_mul, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  linear_combination h1 + h2

/-- `|γ| ≤ 2/ϖ` at a unit phase for `|b| < 1`. -/
private theorem rb_gamma_le {b z : ℂ} (hz : ‖z‖ = 1) (hb : ‖b‖ < 1) :
    ‖closeGamma b z‖ ≤ 2 / (1 - ‖b‖ ^ 2) := by
  have hden : 1 - ‖b‖ ≤ ‖1 - b * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  have hpos : 0 < 1 - ‖b‖ := by linarith
  have hb0 := norm_nonneg b
  rw [closeGamma, norm_div, hz]
  calc 1 / ‖1 - b * z‖ ≤ 1 / (1 - ‖b‖) := one_div_le_one_div_of_le hpos hden
    _ ≤ 2 / (1 - ‖b‖ ^ 2) := by
      rw [div_le_div_iff₀ hpos (by nlinarith)]
      nlinarith

/-- `y ↦ γ(b, (y + iβ)/(y − iβ))` is continuous for `β > 0`, `|b| < 1`. -/
private theorem rb_gamma_cont {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Continuous fun y : ℝ => closeGamma b (closePhase β y) := by
  have hph : Continuous fun y : ℝ => closePhase β y := by
    unfold closePhase
    refine Continuous.div (by fun_prop) (by fun_prop) fun y h => ?_
    have := congrArg Complex.im h
    simp at this
    linarith
  unfold closeGamma
  refine Continuous.div hph (continuous_const.sub (continuous_const.mul hph)) fun y h => ?_
  have h1 : b * closePhase β y = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_closePhase hβ, mul_one, norm_one] at h2
  linarith

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- `γ` is integrable against a probability law of the shift for `|b| < 1`. -/
private theorem rb_gamma_int {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y => closeGamma b (closePhase β y)) ν :=
  Integrable.of_bound (rb_gamma_cont hb hβ).aestronglyMeasurable (2 / (1 - ‖b‖ ^ 2))
    (ae_of_all _ fun y => rb_gamma_le (norm_closePhase hβ y) hb)

/-- `|γ|²` is integrable against a probability law of the shift for `|b| < 1`. -/
private theorem rb_gamma_int2 {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y => ‖closeGamma b (closePhase β y)‖ ^ 2) ν :=
  Integrable.of_bound ((rb_gamma_cont hb hβ).norm.pow 2).aestronglyMeasurable
    ((2 / (1 - ‖b‖ ^ 2)) ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (rb_gamma_le (norm_closePhase hβ y) hb) 2)

/-- `ϖ 𝖤|γ|² = 1 + 2 Re(bμ)` for `|b| < 1`. -/
private theorem rb_mean_id {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    (1 - ‖b‖ ^ 2) * ∫ y, ‖closeGamma b (closePhase β y)‖ ^ 2 ∂ν =
      1 + 2 * (b * closeMean ν β b).re := by
  have hb1 : ¬ ‖b‖ = 1 := hb.ne
  have hd : ∀ y, 1 - b * closePhase β y ≠ 0 := fun y h => by
    have h1 : b * closePhase β y = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_closePhase hβ, mul_one, norm_one] at h2
    exact hb1 h2
  simp only [closeMean, hb1, ↓reduceIte]
  rw [← integral_const_mul]
  simp only [fun y => rb_gamma_id (norm_closePhase hβ y) (hd y)]
  have hi : Integrable (fun y => b * closeGamma b (closePhase β y)) ν :=
    (rb_gamma_int hb hβ).const_mul b
  have hre : Integrable (fun y => (b * closeGamma b (closePhase β y)).re) ν := hi.re
  rw [integral_add (integrable_const _) (hre.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have h3 := integral_re hi
  simp only [RCLike.re_to_complex] at h3
  rw [h3, integral_const_mul]

end Gamma

/-! ### Row energies of vector data -/

section RowData

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `|D_i|² ≤ α_i d_i` for nonnegative weights. -/
private theorem rb_cent_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    ‖rowCent W X i‖ ^ 2 ≤ wAlpha W i * rowEn W X i := by
  unfold rowCent wAlpha rowEn
  have h1 : ‖∑ k, W i k • (X k - X i)‖ ≤ ∑ k, W i k * ‖X i - X k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW i k), norm_sub_rev]
  have h2 : (∑ k, W i k * ‖X i - X k‖) ^ 2 ≤
      (∑ k, Real.sqrt (W i k) ^ 2) * ∑ k, (Real.sqrt (W i k) * ‖X i - X k‖) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (W i k))
      (fun k => Real.sqrt (W i k) * ‖X i - X k‖)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hW i k)]
  have h3 : ∀ k, Real.sqrt (W i k) ^ 2 = W i k := fun k => Real.sq_sqrt (hW i k)
  simp only [h3, mul_pow] at h2
  calc ‖∑ k, W i k • (X k - X i)‖ ^ 2 ≤ (∑ k, W i k * ‖X i - X k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

omit [InnerProductSpace ℝ F] in
/-- `0 ≤ d_i` for nonnegative weights. -/
private theorem rb_rowEn_nonneg {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

omit [InnerProductSpace ℝ F] in
/-- `d_i ≤ B α_i` when all squared differences are at most `B`. -/
private theorem rb_rowEn_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {X : ι → F} {B : ℝ}
    (hX : ∀ j k, ‖X j - X k‖ ^ 2 ≤ B) (i : ι) : rowEn W X i ≤ B * wAlpha W i := by
  unfold rowEn wAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hX i k) (hW i k)

/-- A row of zero weight has zero energy and zero centroid. -/
private theorem rb_row_zero {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {i : ι}
    (h : wAlpha W i = 0) (X : ι → F) : rowEn W X i = 0 ∧ rowCent W X i = 0 := by
  have hk : ∀ k, W i k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hW i k).1 h k (Finset.mem_univ k)
  unfold rowEn rowCent
  simp [hk]

end RowData

/-! ### Real inequalities of one site -/

section Real

/-- The cancellation of the diagonal part of the drift against `2Z_i` (§42.1.2 [step:Y3]):
`|−2Y D + 2D/α| ≤ 8(m + 1 − ω + p) d` for `Y(α − pW) = ω(1 + 2r)`, `|r| ≤ m`. -/
private theorem rb_real_drift {α W p ω D d Y r m : ℝ} (hα : 0 < α) (hW0 : 0 ≤ W)
    (hWα : W ≤ α) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hD0 : 0 ≤ D)
    (hDd : D ≤ α * d) (hr : |r| ≤ m) (hY : Y * (α - p * W) = ω * (1 + 2 * r)) :
    |-2 * Y * D + 2 * D / α| ≤ 8 * (m + 1 - ω + p) * d := by
  have hδ : α / 2 ≤ α - p * W := by nlinarith
  have hδ0 : 0 < α - p * W := by linarith
  have hd0 : 0 ≤ d := by
    by_contra h
    have h' : α * d < 0 := mul_neg_of_pos_of_neg hα (lt_of_not_ge h)
    linarith
  have hm0 : 0 ≤ m := (abs_nonneg r).trans hr
  have key : (-2 * Y * D + 2 * D / α) * (α * (α - p * W)) =
      2 * D * ((α - p * W) - α * (ω * (1 + 2 * r))) := by
    field_simp
    linear_combination (-(D * α)) * hY
  have hnum : |(α - p * W) - α * (ω * (1 + 2 * r))| ≤ α * (1 - ω + p + 2 * m) := by
    have e : (α - p * W) - α * (ω * (1 + 2 * r)) = α * (1 - ω) - p * W - 2 * α * ω * r := by
      ring
    rw [e]
    have h1 : |2 * α * ω * r| ≤ 2 * α * m := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α * ω)]
      have h4 : ω * |r| ≤ 1 * m := mul_le_mul hω1 hr (abs_nonneg r) zero_le_one
      have h5 : 0 ≤ 2 * α := by positivity
      nlinarith
    have h2 : p * W ≤ p * α := mul_le_mul_of_nonneg_left hWα hp0
    have h3 : 0 ≤ p * W := mul_nonneg hp0 hW0
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith
  have hE : |-2 * Y * D + 2 * D / α| * (α * (α - p * W)) ≤
      2 * (α * d) * (α * (1 - ω + p + 2 * m)) := by
    rw [← abs_of_pos (mul_pos hα hδ0), ← abs_mul, key, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 2 * D)]
    exact mul_le_mul (by linarith) hnum (abs_nonneg _) (by positivity)
  have hαδ : α * (α / 2) ≤ α * (α - p * W) := mul_le_mul_of_nonneg_left hδ hα.le
  have hE2 : |-2 * Y * D + 2 * D / α| * (α * (α / 2)) ≤
      2 * (α * d) * (α * (1 - ω + p + 2 * m)) :=
    (mul_le_mul_of_nonneg_left hαδ (abs_nonneg _)).trans hE
  have hα2 : 0 < α * (α / 2) := by positivity
  have : |-2 * Y * D + 2 * D / α| ≤ 4 * d * (1 - ω + p + 2 * m) := by
    rw [← mul_le_mul_iff_of_pos_right hα2]
    nlinarith
  nlinarith

end Real

/-! ### One closure averaged over a finite measure of data -/

section Step

variable {N : ℕ} [NeZero N] {ncp : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {d : ℕ}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The row energies of continuous data are continuous. -/
private theorem rb_rowEn_cont (W : Site N → Site N → ℝ)
    {f : X → Site N → EuclideanSpace ℝ (Fin d)} (hf : ∀ j, Continuous fun x => f x j)
    (i : Site N) : Continuous fun x => rowEn W (f x) i := by
  unfold rowEn
  fun_prop

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The squared row centroids of continuous data are continuous. -/
private theorem rb_rowCent_cont (W : Site N → Site N → ℝ)
    {f : X → Site N → EuclideanSpace ℝ (Fin d)} (hf : ∀ j, Continuous fun x => f x j)
    (i : Site N) : Continuous fun x => ‖rowCent W (f x) i‖ ^ 2 := by
  unfold rowCent
  fun_prop

/-- One closure of the open copy `(i, k₀)` with the fresh shift `y`, averaged over data `f`
against a finite measure `ρ` (§42.1.2 [step:Y3]): the change of `Σ_k d_k` is
`−4 Re(γ Q̄) − 2|γ|² p_i² ∫|D_i|²` with `|Q̄| ≤ p_i ∫ d_i`. -/
private theorem rb_step {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S)
    (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → Site N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j, Continuous fun x => f x j) {B : ℝ} (hB : ∀ x j k, ‖f x j - f x k‖ ^ 2 ≤ B)
    {β : ℝ} (hβ : 0 < β) :
    ∃ Qb : ℂ, ‖Qb‖ ≤ copyP τ A i * ∫ x, rowEn (scatW S) (f x) i ∂ρ ∧
      ∀ y : ℝ,
        (∫ x, ∑ k, rowEn (scatW (1 + closeAggregate S (copyP τ A i) i
            (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) (closePhase β y)))) (f x) k ∂ρ) -
          ∫ x, ∑ k, rowEn (scatW S) (f x) k ∂ρ =
          -4 * (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) (closePhase β y) * Qb).re -
          2 * ‖closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i) (closePhase β y)‖ ^ 2 *
            copyP τ A i ^ 2 * ∫ x, ‖rowCent (scatW S) (f x) i‖ ^ 2 ∂ρ := by
  have hn : 0 < openCount A i := Finset.card_pos.2 ⟨k₀, by simp [ha]⟩
  obtain ⟨hp0, hp1⟩ := rb_copyP_bounds hncp hτ0 hτ1 A i hn
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  set p := copyP τ A i with hpdef
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hcoord : ∀ j (m : Fin d), Continuous fun x => f x j m := fun j m =>
    (continuous_apply m).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp (hf j))
  have hQc : Continuous fun x => ∑ m : Fin d, traceQ (copyMatrix τ A S)
      (fun c => f x c.1 m - f x i m) (i, some k₀) := by
    refine continuous_finsetSum _ fun m _ => ?_
    unfold traceQ
    refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun c' _ => ?_
    exact (Complex.continuous_ofReal.comp ((((hcoord c.1 m).sub (hcoord i m))).mul
      ((hcoord c'.1 m).sub (hcoord i m)))).mul continuous_const
  have hQ := fun x => rb_close_vec hτ0 hτ1 hncp ha hS hsym (f x)
    (fun m c => f x c.1 m - f x i m) (fun _ _ => rfl)
  have hQb : ∀ x, ‖∑ m : Fin d, traceQ (copyMatrix τ A S)
      (fun c => f x c.1 m - f x i m) (i, some k₀)‖ ≤ p * (B * wAlpha (scatW S) i) := fun x =>
    (hQ x).1.trans (mul_le_mul_of_nonneg_left (rb_rowEn_le hW (hB x) i) hp0.le)
  have hQi : Integrable (fun x => ∑ m : Fin d, traceQ (copyMatrix τ A S)
      (fun c => f x c.1 m - f x i m) (i, some k₀)) ρ :=
    Integrable.of_bound hQc.aestronglyMeasurable _ (ae_of_all _ hQb)
  have hdi : Integrable (fun x => rowEn (scatW S) (f x) i) ρ :=
    rb_int (rb_rowEn_cont _ hf i).measurable (C := B * wAlpha (scatW S) i) fun x => by
      rw [abs_of_nonneg (rb_rowEn_nonneg hW _ i)]
      exact rb_rowEn_le hW (hB x) i
  have hDi : Integrable (fun x => ‖rowCent (scatW S) (f x) i‖ ^ 2) ρ :=
    rb_int (rb_rowCent_cont _ hf i).measurable
      (C := wAlpha (scatW S) i * (B * wAlpha (scatW S) i)) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (rb_cent_le hW _ i).trans (mul_le_mul_of_nonneg_left
        (rb_rowEn_le hW (hB x) i) (Finset.sum_nonneg fun k _ => hW i k))
  have hUi : Integrable (fun x => ∑ k, rowEn (scatW S) (f x) k) ρ :=
    rb_int (continuous_finsetSum _ fun k _ => rb_rowEn_cont _ hf k).measurable
      (C := ∑ k, B * wAlpha (scatW S) k) fun x => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => rb_rowEn_nonneg hW _ k)]
      exact Finset.sum_le_sum fun k _ => rb_rowEn_le hW (hB x) k
  refine ⟨∫ x, ∑ m : Fin d, traceQ (copyMatrix τ A S)
      (fun c => f x c.1 m - f x i m) (i, some k₀) ∂ρ, ?_, fun y => ?_⟩
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hdi.const_mul p) (ae_of_all _ fun x => (hQ x).1)
  · set γ := closeGamma b (closePhase β y) with hγdef
    have hz := norm_closePhase hβ y
    have hs : ‖S i i‖ ≤ 1 := rb_diag_le hS i
    have hd : 1 - closePhase β y * b ≠ 0 := by
      have := rb_hd hs hp0 hp1 hβ y
      rwa [hbdef, Matrix.sub_apply, Matrix.one_apply_eq]
    have hpt : ∀ x, ∑ k, rowEn (scatW (1 + closeAggregate S p i γ)) (f x) k =
        (∑ k, rowEn (scatW S) (f x) k) -
          (4 * (γ * ∑ m : Fin d, traceQ (copyMatrix τ A S)
            (fun c => f x c.1 m - f x i m) (i, some k₀)).re +
          2 * ‖γ‖ ^ 2 * p ^ 2 * ‖rowCent (scatW S) (f x) i‖ ^ 2) := by
      intro x
      rw [(hQ x).2 _ hz hd]
      ring
    have hre : Integrable (fun x => (γ * ∑ m : Fin d, traceQ (copyMatrix τ A S)
        (fun c => f x c.1 m - f x i m) (i, some k₀)).re) ρ :=
      (hQi.const_mul γ).re
    have hsum : Integrable (fun x => 4 * (γ * ∑ m : Fin d, traceQ (copyMatrix τ A S)
        (fun c => f x c.1 m - f x i m) (i, some k₀)).re +
        2 * ‖γ‖ ^ 2 * p ^ 2 * ‖rowCent (scatW S) (f x) i‖ ^ 2) ρ :=
      (hre.const_mul 4).add (hDi.const_mul _)
    simp only [hpt]
    rw [integral_sub hUi hsum,
      integral_add (hre.const_mul 4) (hDi.const_mul _), integral_const_mul, integral_const_mul]
    have h3 := integral_re (hQi.const_mul γ)
    simp only [RCLike.re_to_complex] at h3
    rw [h3, integral_const_mul]
    ring

end Step

/-! ### The closures of one site -/

section Site

variable {N : ℕ} [NeZero N] {ncp : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {d : ℕ}

/-- The drift bound of one site `i` (§42.1.2 [step:Y3], §37.2.3 [step:SC3]): with `Δ_k(y)` the
change of `Σ_l ∫ d_l` at the closure of the open copy `(i, k)` with shift `y`,
`|Σ_k 𝖤Δ_k + 2Z̄_i| ≤ 12 η_i d̄_i`, the negative square of the closure kept. -/
private theorem rb_site {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} (i : Site N) (hpi : copyP τ A i ≤ 1 / 2)
    {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S)
    (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → Site N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j, Continuous fun x => f x j) {B : ℝ} (hB : ∀ x j k, ‖f x j - f x k‖ ^ 2 ≤ B)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (Δ : Fin ncp → ℝ → ℝ)
    (hΔ : ∀ k, (i, k) ∉ A → ∀ z, Δ k z =
      (∫ x, ∑ l, rowEn (scatW (1 + closeAggregate S (copyP τ A i) i
          (closeGamma (1 + (copyP τ A i : ℂ) * (S - 1) i i)
            (closePhase (copyBeta τ ncp) z)))) (f x) l ∂ρ) -
        ∫ x, ∑ l, rowEn (scatW S) (f x) l ∂ρ) :
    |(∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A), ∫ z, Δ k z ∂ν) +
        2 * ((∫ x, ‖rowCent (scatW S) (f x) i‖ ^ 2 ∂ρ) / scatAlpha S i)| ≤
      12 * etaPhys ν τ A S i * ∫ x, rowEn (scatW S) (f x) i ∂ρ := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hαe : scatAlpha S i = wAlpha (scatW S) i := rfl
  have hα0 : 0 ≤ scatAlpha S i := Finset.sum_nonneg fun k _ => hW i k
  set α := scatAlpha S i with hαdef
  set p := copyP τ A i with hpdef
  set O := Finset.univ.filter (fun k : Fin ncp => (i, k) ∉ A) with hOdef
  have hOc : O.card = openCount A i := rfl
  set dbar := ∫ x, rowEn (scatW S) (f x) i ∂ρ with hdbar
  set Dbar := ∫ x, ‖rowCent (scatW S) (f x) i‖ ^ 2 ∂ρ with hDbar
  have hdi : Integrable (fun x => rowEn (scatW S) (f x) i) ρ :=
    rb_int (rb_rowEn_cont _ hf i).measurable (C := B * α) fun x => by
      rw [abs_of_nonneg (rb_rowEn_nonneg hW _ i)]
      exact rb_rowEn_le hW (hB x) i
  have hDi : Integrable (fun x => ‖rowCent (scatW S) (f x) i‖ ^ 2) ρ :=
    rb_int (rb_rowCent_cont _ hf i).measurable (C := α * (B * α)) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (rb_cent_le hW _ i).trans (mul_le_mul_of_nonneg_left
        (rb_rowEn_le hW (hB x) i) hα0)
  have hd0 : 0 ≤ dbar := integral_nonneg fun x => rb_rowEn_nonneg hW _ i
  have hD0 : 0 ≤ Dbar := integral_nonneg fun x => sq_nonneg _
  have hDd : Dbar ≤ α * dbar := by
    rw [hDbar, hdbar, ← integral_const_mul]
    exact integral_mono hDi (hdi.const_mul α) fun x => rb_cent_le hW _ i
  have hDα : Dbar / α ≤ dbar := by
    rcases eq_or_lt_of_le hα0 with h | h
    · rw [← h, div_zero]; exact hd0
    · rw [div_le_iff₀ h]; linarith
  have hDα0 : 0 ≤ Dbar / α := div_nonneg hD0 hα0
  have hp0 : 0 ≤ p := rb_copyP_nonneg hτ0.le hτ1.le A i
  have hω := rb_copyOmega_mem hτ0 hτ1.le A i
  by_cases hn : openCount A i = 0
  · have hOe : O = ∅ := Finset.card_eq_zero.1 (hOc.trans hn)
    have hη1 : 1 ≤ etaPhys ν τ A S i := by
      unfold etaPhys
      simp only [hn, lt_self_iff_false, ↓reduceIte, copyOmega, Nat.cast_zero, zero_mul]
      linarith
    rw [hOe, Finset.sum_empty, zero_add, abs_of_nonneg (by positivity)]
    nlinarith
  have hnpos : 0 < openCount A i := Nat.pos_of_ne_zero hn
  obtain ⟨hp0', hp1⟩ := rb_copyP_bounds hncp hτ0 hτ1 A i hnpos
  have hstep := fun k (hk : (i, k) ∉ A) => rb_step hτ0 hτ1 hncp hk hS hsym ρ hf hB hβ
  choose! Qb hQb1 hQb2 using hstep
  by_cases hα : α = 0
  · have hz := fun x => rb_row_zero hW (hαe ▸ hα) (f x)
    have hd' : dbar = 0 := by rw [hdbar]; simp [hz]
    have hD' : Dbar = 0 := by rw [hDbar]; simp [hz]
    have hΔ0 : ∀ k, (i, k) ∉ A → ∀ z, Δ k z = 0 := by
      intro k hk z
      have hq : Qb k = 0 := by
        have := hQb1 k hk
        rw [← hdbar, hd', mul_zero] at this
        exact norm_le_zero_iff.1 this
      rw [hΔ k hk z, hQb2 k hk z, ← hDbar, hD', hq]
      simp
    have hs1 : ∑ k ∈ O, ∫ z, Δ k z ∂ν = 0 := Finset.sum_eq_zero fun k hk => by
      rw [integral_congr_ae (ae_of_all _ fun z => hΔ0 k (Finset.mem_filter.1 hk).2 z)]
      simp
    rw [hs1, hα, div_zero, mul_zero, add_zero, abs_zero, hd', mul_zero]
  have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hs : ‖S i i‖ ≤ 1 := rb_diag_le hS i
  have hbs : b = 1 + (p : ℂ) * (S i i - 1) := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq]
  have hαs : α = 2 * (1 - (S i i).re) := by
    rw [hαdef, ← rb_alpha_eq hS i]; rfl
  have hϖ : p * (1 - p) * α ≤ 1 - ‖b‖ ^ 2 := by
    have := rb_b_sq hs p
    rw [← hbs] at this
    rw [hαs]; linarith
  have hϖ2 : p * α / 2 ≤ 1 - ‖b‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - p by linarith) (mul_nonneg hp0 hα0)
    have : p * α / 2 ≤ p * (1 - p) * α := by linarith
    linarith
  have hϖpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by positivity) hϖ2
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  set W := scatW S i i with hWdef
  have hWα : W ≤ α := Finset.single_le_sum (f := fun j => scatW S i j) (fun j _ => hW i j)
    (Finset.mem_univ i)
  have hϖe : 1 - ‖b‖ ^ 2 = p * (α - p * W) := by
    have hαB : α = -2 * ((S - 1) i i).re := scatAlpha_eq hS i
    rw [hbdef, hαB, hWdef, scatW, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero,
      zero_add]
    ring
  set μ := closeMean ν (copyBeta τ ncp) b with hμdef
  set M2 := ∫ z, ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 ∂ν with hM2def
  have hmean := rb_mean_id (ν := ν) hb1 hβ
  rw [← hμdef, ← hM2def] at hmean
  have hμe : μ = ∫ z, closeGamma b (closePhase (copyBeta τ ncp) z) ∂ν := by
    simp only [hμdef, closeMean, hb1.ne, ↓reduceIte]
  have hgi := rb_gamma_int (ν := ν) hb1 hβ
  have hgi2 := rb_gamma_int2 (ν := ν) hb1 hβ
  have hΔmean : ∀ k, (i, k) ∉ A → ∫ z, Δ k z ∂ν = -4 * (μ * Qb k).re - 2 * M2 * p ^ 2 * Dbar := by
    intro k hk
    have hre : Integrable (fun z => (closeGamma b (closePhase (copyBeta τ ncp) z) * Qb k).re) ν :=
      (hgi.mul_const (Qb k)).re
    rw [integral_congr_ae (ae_of_all _ fun z => by rw [hΔ k hk z, hQb2 k hk z])]
    have hl : Integrable (fun z => 2 * ‖closeGamma b (closePhase (copyBeta τ ncp) z)‖ ^ 2 *
        p ^ 2 * Dbar) ν :=
      ((hgi2.const_mul 2).mul_const _).mul_const _
    rw [integral_sub (hre.const_mul _) hl, integral_const_mul, integral_mul_const,
      integral_mul_const, integral_const_mul]
    have h3 := integral_re (hgi.mul_const (Qb k))
    simp only [RCLike.re_to_complex] at h3
    rw [h3, integral_mul_const, ← hμe, ← hM2def]
  have hηe : etaPhys ν τ A S i = ‖μ‖ + 1 - copyOmega τ A i + p := by
    simp only [etaPhys, hnpos, ↓reduceIte, hμdef, hbdef, hpdef]
  have hωe : copyOmega τ A i = O.card * p := by rw [hOc]; rfl
  rw [Finset.sum_congr rfl fun k hk => hΔmean k (Finset.mem_filter.1 hk).2,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hA1 : |∑ k ∈ O, -4 * (μ * Qb k).re| ≤ 4 * ‖μ‖ * dbar := by
    calc |∑ k ∈ O, -4 * (μ * Qb k).re| ≤ ∑ k ∈ O, |-4 * (μ * Qb k).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ O, 4 * ‖μ‖ * (p * dbar) := Finset.sum_le_sum fun k hk => by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hQb1 k (Finset.mem_filter.1 hk).2) (norm_nonneg _)
      _ = 4 * ‖μ‖ * dbar * copyOmega τ A i := by
          rw [Finset.sum_const, nsmul_eq_mul, hωe]; ring
      _ ≤ 4 * ‖μ‖ * dbar * 1 := mul_le_mul_of_nonneg_left hω.2 (by positivity)
      _ = 4 * ‖μ‖ * dbar := mul_one _
  have hr : |(b * μ).re| ≤ ‖μ‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hb1.le
  have hY : copyOmega τ A i * p * M2 * (α - p * W) =
      copyOmega τ A i * (1 + 2 * (b * μ).re) := by
    rw [← hmean, hϖe]; ring
  have hA2 := rb_real_drift hαpos (hW i i) hWα hp0 (by linarith) hω.1 hω.2 hD0 hDd hr hY
  have heq : (∑ k ∈ O, -4 * (μ * Qb k).re) - (O.card : ℝ) * (2 * M2 * p ^ 2 * Dbar) +
      2 * (Dbar / α) = (∑ k ∈ O, -4 * (μ * Qb k).re) +
        (-2 * (copyOmega τ A i * p * M2) * Dbar + 2 * Dbar / α) := by
    rw [hωe]; ring
  rw [heq, hηe]
  calc |(∑ k ∈ O, -4 * (μ * Qb k).re) +
        (-2 * (copyOmega τ A i * p * M2) * Dbar + 2 * Dbar / α)|
      ≤ |∑ k ∈ O, -4 * (μ * Qb k).re| +
        |-2 * (copyOmega τ A i * p * M2) * Dbar + 2 * Dbar / α| := abs_add_le _ _
    _ ≤ 4 * ‖μ‖ * dbar + 8 * (‖μ‖ + 1 - copyOmega τ A i + p) * dbar := add_le_add hA1 hA2
    _ ≤ 12 * (‖μ‖ + 1 - copyOmega τ A i + p) * dbar := by
        have : 0 ≤ (1 - copyOmega τ A i + p) * dbar := mul_nonneg (by linarith [hω.2]) hd0
        nlinarith [norm_nonneg μ]

end Site

/-! ### The closures at a physical state -/

section Phys

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The aggregate update leaves `S` unchanged when the row of `i` in `S − 1` vanishes. -/
private theorem rb_agg_zero {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) {i : Site N}
    (h : ∀ j, (S - 1) i j = 0) (p : ℝ) (γ : ℂ) : 1 + closeAggregate S p i γ = S := by
  have hcol : ∀ j, (S - 1) j i = 0 := fun j => by
    have e : (S - 1) j i = (S - 1) i j := by
      rw [← Matrix.transpose_apply (S - 1) i j, Matrix.transpose_sub, Matrix.transpose_one,
        hsym]
    rw [e, h j]
  ext k l
  rw [Matrix.add_apply, show S k l = (1 : Matrix (Site N) (Site N) ℂ) k l + (S - 1) k l by
    simp]
  congr 1
  simp only [closeAggregate]
  by_cases hk : k = i
  · subst hk; simp [h]
  · by_cases hl : l = i
    · subst hl; simp [hcol]
    · have := h l
      simp only [hk, hl, ↓reduceIte, Complex.ofReal_one, one_mul, this, mul_zero, add_zero]

/-- The sum over open copies as a double sum over sites and their open copies. -/
private theorem rb_sum_open (A : Finset (Site N × Fin ncp)) (g : Site N × Fin ncp → ℝ) :
    ∑ c ∈ Finset.univ \ A, g c =
      ∑ i, ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A), g (i, k) := by
  have e : Finset.univ \ A = Finset.univ.filter (fun c => c ∉ A) := by
    ext c; simp
  rw [e, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

/-- The physical state after the closure of the open copy `(i, k)` with shift `z` is the
aggregate update (37.4) of the state before (Section 37.2.1). -/
private theorem rb_phys_insert {c₀ : ℝ} {v σ' : Site N → ℝ} {σ τ E Astar : ℝ}
    {A : Finset (Site N × Fin ncp)} (hadm : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) {i : Site N} {k : Fin ncp} (ha : (i, k) ∉ A) (z : ℝ) :
    physCopyState (torusHam N v) σ' τ (insert (i, k) A) (Function.update y (i, k) z) E =
      1 + closeAggregate (physCopyState (torusHam N v) σ' τ A y E) (copyP τ A i) i
        (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState (torusHam N v) σ' τ A y E - 1) i i)
          (closePhase (copyBeta τ ncp) z)) := by
  have hτ0 := hadm.tau_pos
  have hτ1 := hadm.tau_lt
  have hncp := hadm.ncp_pos
  have hσ0 : ∀ x, 0 ≤ σ' x := fun x => by
    rcases hadm.marks x with h | h <;> rw [h]
    exact hadm.sigma_pos.le
  have habs : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x =>
    mul_nonneg (hσ0 x) (rb_copyT_nonneg hτ0.le hτ1.le A x)
  have hS : physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) habs E (hadm.inv A y)
  have hsym : (physCopyState (torusHam N v) σ' τ A y E)ᵀ =
      physCopyState (torusHam N v) σ' τ A y E :=
    scatMatrix_transpose (physHam_symm v σ' A y) _ _ _
  have hyA : physCopyState (torusHam N v) σ' τ A (Function.update y (i, k) z) E =
      physCopyState (torusHam N v) σ' τ A y E := by
    unfold physCopyState
    rw [rb_physHam_congr _ _ (fun c hc => Function.update_of_ne
      (fun h => ha (by rw [← h]; exact hc)) _ _)]
  rcases hadm.marks i with h0 | hσ
  · rw [rb_state_zero τ k h0, hyA, rb_agg_zero hsym]
    intro j
    exact rb_scat_row_zero _ _ E (by simp [physAbsorb, h0]) j
  · have hσi : 0 < σ' i := hσ ▸ hadm.sigma_pos
    have hn : 0 < openCount A i := Finset.card_pos.2 ⟨k, by simp [ha]⟩
    obtain ⟨hp0, hp1⟩ := rb_copyP_bounds hncp hτ0 hτ1 A i hn
    have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
    have hd : 1 - closePhase (copyBeta τ ncp) (Function.update y (i, k) z (i, k)) *
        (1 + (copyP τ A i : ℂ) *
          (physCopyState (torusHam N v) σ' τ A (Function.update y (i, k) z) E - 1) i i) ≠ 0 := by
      rw [hyA, Function.update_self, Matrix.sub_apply, Matrix.one_apply_eq]
      exact rb_hd (rb_diag_le hS i) hp0 hp1 hβ z
    have := (physCopyState_insert hτ0 hτ1 hncp hσi ha (Function.update y (i, k) z) E
      (hadm.inv A _) hd).2
    rwa [hyA, Function.update_self] at this

end Phys
/-! ### The drift at a physical state and on the experiment -/

section PhysDrift

variable {N : ℕ} [NeZero N] {ncp : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {d : ℕ}

/-- The drift of `Σ_k ∫ d_k(f)` at an admissible physical state (§42.1.2 [step:Y3]):
`|𝓛 Σ_k d̄_k + 2 Σ_i Z̄_i| ≤ 12 Σ_i η_i d̄_i` for data `f` averaged over a finite measure. -/
private theorem rb_phys {c₀ : ℝ} {v σ' : Site N → ℝ} {σ τ E Astar : ℝ}
    {A : Finset (Site N × Fin ncp)} (hadm : PhysAdm c₀ v σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → Site N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j, Continuous fun x => f x j) {B : ℝ} (hB : ∀ x j k, ‖f x j - f x k‖ ^ 2 ≤ B) :
    |physGen ν (fun A' y' => ∫ x, ∑ k, rowEn (scatW (physCopyState (torusHam N v) σ' τ A' y' E))
        (f x) k ∂ρ) A y +
        2 * ∑ i, (∫ x, ‖rowCent (scatW (physCopyState (torusHam N v) σ' τ A y E)) (f x) i‖ ^ 2
          ∂ρ) / scatAlpha (physCopyState (torusHam N v) σ' τ A y E) i| ≤
      12 * ∑ i, etaPhys ν τ A (physCopyState (torusHam N v) σ' τ A y E) i *
        ∫ x, rowEn (scatW (physCopyState (torusHam N v) σ' τ A y E)) (f x) i ∂ρ := by
  have hτ0 := hadm.tau_pos
  have hτ1 := hadm.tau_lt
  have hncp := hadm.ncp_pos
  have hσ0 : ∀ x, 0 ≤ σ' x := fun x => by
    rcases hadm.marks x with h | h <;> rw [h]
    exact hadm.sigma_pos.le
  have habs : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x =>
    mul_nonneg (hσ0 x) (rb_copyT_nonneg hτ0.le hτ1.le A x)
  have hS : physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup (physHam_symm v σ' A y) habs E (hadm.inv A y)
  have hsym : (physCopyState (torusHam N v) σ' τ A y E)ᵀ =
      physCopyState (torusHam N v) σ' τ A y E :=
    scatMatrix_transpose (physHam_symm v σ' A y) _ _ _
  set G := fun A' y' => ∫ x, ∑ k, rowEn (scatW (physCopyState (torusHam N v) σ' τ A' y' E))
    (f x) k ∂ρ with hGdef
  have hsite := fun i => rb_site hτ0 hτ1 hncp (A := A) i (by linarith [hadm.small_p i]) hS hsym
    ρ hf hB ν (fun k z => G (insert (i, k) A) (Function.update y (i, k) z) - G A y)
    (fun k hk z => by simp only [hGdef]; rw [rb_phys_insert hadm y hk z])
  have hG : physGen ν G A y = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A),
      ∫ z, (G (insert (i, k) A) (Function.update y (i, k) z) - G A y) ∂ν :=
    rb_sum_open A _
  rw [hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (hsite i).trans_eq (by ring)

end PhysDrift

section ExpDich

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem rb_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

private theorem rb_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
    (v : ι → ℂ) : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j; simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h3 : ∑ i, ∑ j, R i j * (star (v i) * v j).im =
      -∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hR i) j; rw [Matrix.transpose_apply] at this; rw [h2, ← this]; ring
  rw [h1]; linarith

private theorem rb_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- A singular argument has a kernel vector vanishing where the absorption is positive. -/
private theorem rb_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [rb_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    rb_realForm_im _ hR, rb_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- If one argument after closures is singular, every argument is singular. -/
private theorem rb_dich {ncp : ℕ} {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ' : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ' x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (E : ℝ)
    {A' : Finset (Site N × Fin ncp)} {y' : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ' A' y') (physAbsorb σ' τ A') E 0).det)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    ¬ IsUnit (scatArg (physHam H σ' A y) (physAbsorb σ' τ A) E 0).det := by
  have hpt : (physHam H σ' A' y')ᵀ = physHam H σ' A' y' := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ' τ A' x := fun x =>
    mul_nonneg (hσ x) (rb_copyT_nonneg hτ0.le hτ1 A' x)
  obtain ⟨v, hv, hMv, hva⟩ := rb_kernel hpt ha E h
  have hv0 : ∀ x, σ' x ≠ 0 → v x = 0 := by
    intro x hx
    have ht : 0 < copyT τ A' x := by
      have := mul_nonneg (rb_beta_nonneg (ncp := ncp) hτ1)
        (Nat.cast_nonneg (α := ℝ) (openCount A' x))
      unfold copyT; linarith
    exact hva x (mul_pos (lt_of_le_of_ne (hσ x) (Ne.symm hx)) ht)
  have hent : ∀ x x', scatArg (physHam H σ' A y) (physAbsorb σ' τ A) E 0 x x' * v x' =
      scatArg (physHam H σ' A' y') (physAbsorb σ' τ A') E 0 x x' * v x' := by
    intro x x'
    by_cases hxx : x = x'
    · subst hxx
      by_cases hx : σ' x = 0
      · simp [scatArg, physHam, physAbsorb, hx]
      · rw [hv0 x hx, mul_zero, mul_zero]
    · simp [scatArg, physHam, hxx]
  rw [isUnit_iff_ne_zero, not_not]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  funext x
  have := congrFun hMv x
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]
  exact Finset.sum_congr rfl fun x' _ => hent x x'

end ExpDich

section ExpDrift

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {d : ℕ}

/-- The generator of the experiment at `(A, y)` is the physical generator at the closed copies. -/
private lemma rb_relabel (e : Experiment) (ν : Measure ℝ)
    (G : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    ∑ a ∈ Aᶜ, ∫ z, (G (e.closed (insert a A)) ((Function.update y a z) ∘ e.lab) -
        G (e.closed A) (y ∘ e.lab)) ∂ν =
      physGen ν G (e.closed A) (y ∘ e.lab) := by
  unfold physGen
  refine Finset.sum_equiv e.lab.symm (fun a => ?_) (fun a _ => ?_)
  · simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and, Experiment.closed,
      Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  · simp only [Experiment.closed, Finset.map_insert, Equiv.coe_toEmbedding,
      Function.update_comp_equiv]

/-- The drift of `Σ_k ∫ d_k(f)` on the experiment, at every state of a marked sample, once
`n_cp ≥ 32/τ` (§42.1.2 [step:Y3]): `|𝓛 Σ_k d̄_k + 2 Σ_i Z̄_i| ≤ 12 Σ_i η_i d̄_i`. -/
private theorem rb_exp_drift (e : Experiment) [IsProbabilityMeasure e.shift] (hM : 0 < e.M)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hn₀ : ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp) {w : e.Sample}
    (hw : ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) (ρ : Measure X) [IsFiniteMeasure ρ]
    {f : X → Site e.N → EuclideanSpace ℝ (Fin d)} (hf : ∀ j, Continuous fun x => f x j)
    {B : ℝ} (hB : ∀ x j k, ‖f x j - f x k‖ ^ 2 ≤ B) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |clockGen (fun _ => e.shift) (fun A' y' _ =>
        ∫ x, ∑ k, rowEn (scatW (e.state w A' y')) (f x) k ∂ρ) A y 0 +
        2 * ∑ i, (∫ x, ‖rowCent (scatW (e.state w A y)) (f x) i‖ ^ 2 ∂ρ) /
          scatAlpha (e.state w A y) i| ≤
      12 * ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * ∫ x, rowEn (scatW (e.state w A y)) (f x) i ∂ρ := by
  have hncp : 0 < e.ncp := by omega
  have hσ : 0 < markProb e.M := Real.exp_pos _
  have hA : 0 < shiftCut e.M := Real.rpow_pos_of_pos hM _
  have hσ' : ∀ x, 0 ≤ w.2 x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact hσ.le
  by_cases hinv : ∀ (A' : Finset e.Lab) (y' : e.Lab → ℝ),
      IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 A' y') (physAbsorb w.2 e.τ A') e.cc.E 0).det
  · have hp : ∀ (A' : Finset e.Lab) (i : Site e.N), copyP e.τ A' i ≤ 1 / 32 := by
      intro A' i
      refine (copyP_le hτ0 hτ1.le hncp A' i).trans ?_
      have h1 : 32 / e.τ ≤ e.ncp := by
        have := Nat.le_ceil (32 / e.τ)
        have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ e.ncp := by exact_mod_cast (by omega : _ ≤ e.ncp)
        linarith
      rw [div_le_iff₀ hτ0] at h1
      exact one_div_le_one_div_of_le (by norm_num) h1
    have hP : PhysAdm (copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M)) w.1 w.2
        (markProb e.M) e.τ e.cc.E (shiftCut e.M) (e.closed A) :=
      ⟨hncp, hτ0, hτ1, hσ, hA, hw, le_rfl, fun i => hp _ i, hinv⟩
    have h1 := rb_phys hP (y ∘ e.lab) e.shift ρ hf hB
    have hη : ∀ i, etaPhys e.shift e.τ (e.closed A) (e.state w A y) i =
        ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i := by
      intro i
      unfold etaPhys Experiment.copyMean
      split_ifs <;> simp [Experiment.state]
    have h3 : clockGen (fun _ => e.shift) (fun A' y' _ =>
        ∫ x, ∑ k, rowEn (scatW (e.state w A' y')) (f x) k ∂ρ) A y 0 =
        physGen e.shift (fun A'' y'' => ∫ x, ∑ k, rowEn (scatW (physCopyState
          (torusHam e.N w.1) w.2 e.τ A'' y'' e.cc.E)) (f x) k ∂ρ) (e.closed A) (y ∘ e.lab) :=
      rb_relabel e e.shift (fun A'' y'' => ∫ x, ∑ k, rowEn (scatW (physCopyState
        (torusHam e.N w.1) w.2 e.τ A'' y'' e.cc.E)) (f x) k ∂ρ) A y
    rw [h3]
    simp only [← hη]
    exact h1
  · push Not at hinv
    obtain ⟨A', y', h'⟩ := hinv
    have hT : (torusHam e.N w.1)ᵀ = torusHam e.N w.1 := by
      simpa [physHam] using physHam_symm (ncp := 1) w.1 w.2 ∅ 0
    have hsing : ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ), e.state w A y = 1 := fun A y =>
      rb_scat_singular _ _ _ (rb_dich hT hσ' hτ0 hτ1.le e.cc.E h' (e.closed A) (y ∘ e.lab))
    have hW1 : scatW (1 : Matrix (Site e.N) (Site e.N) ℂ) = fun _ _ => (0 : ℝ) := by
      funext i j; simp [scatW]
    simp only [hsing, hW1]
    simp [clockGen, rowEn, rowCent]

end ExpDrift

/-! ### The kernels `P_n` as probability densities (§42.1.2) -/

section Kernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The chord coordinates are continuous. -/
private theorem rb_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

omit [NeZero N] in
/-- `λ_R(x − y)` is jointly continuous for `R > 0`. -/
private theorem rb_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := rb_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem rb_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem rb_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem rb_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [rb_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem rb_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem rb_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem rb_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := rb_box_finite N
  induction n with
  | zero =>
    refine ⟨(rb_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := rb_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using rb_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((rb_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (rb_box_meas N) fun y _ =>
          mul_nonneg (rb_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((rb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (rb_lam_bound hR x y).1]
              exact (rb_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (rb_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (rb_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((rb_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rb_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (rb_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (rb_lam_bound hR x y).1 (rb_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, rb_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((rb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rb_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (rb_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (rb_lam_bound hR x r.2).1 (rb_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact rb_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem rb_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := rb_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := rb_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((rb_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rb_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (rb_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (rb_lam_bound hR r.1 r.2).1 (rb_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

/-- `∫_{[0,N)²} (P_{n−1} * u) = ∫_{[0,N)²} u` for bounded measurable `u`. -/
private theorem rb_conv_int (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) : ∫ x in torusBox N, convPrev N n u x = ∫ x in torusBox N, u x := by
  cases n with
  | zero => rfl
  | succ m =>
    have := rb_box_finite N
    obtain ⟨hm, hb, -⟩ := rb_kerP (N := N) m
    have hint : Integrable (Function.uncurry fun x y => kerP N m x y * u y)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N 1 ^ 2 * 4 * B) (ae_of_all _ fun r => ?_)
      · exact (hm.mul (hu.comp measurable_snd)).aestronglyMeasurable
      · change ‖kerP N m r.1 r.2 * u r.2‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb r.1 r.2).1]
        exact mul_le_mul (hb r.1 r.2).2 (hB r.2) (abs_nonneg _)
          ((hb r.1 r.2).1.trans (hb r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N, kerP N m x y * u y = _
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, rb_kerP_left, one_mul]

/-- `P_{n−1} * u ≥ 0` for `u ≥ 0`. -/
private theorem rb_conv_nonneg (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ m =>
    exact setIntegral_nonneg (rb_box_meas N) fun y _ =>
      mul_nonneg ((rb_kerP (N := N) m).2.1 x y).1 (hu y)

end Kernel

section SphereData

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The sphere test is continuous in its centre. -/
private theorem rb_test_cont (R : ℝ) (i : Site N) :
    Continuous fun x' => sphereTest N R x' i := by
  unfold sphereTest stereo
  have hc := rb_chordVec_cont N
  refine Continuous.smul (?_ : Continuous fun x' : ℝ × ℝ =>
    sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x')‖ ^ 2))
    ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp (continuous_pi fun k => ?_))
  · exact continuous_const.div (by fun_prop) fun _ => by positivity
  · split_ifs with hk
    · exact continuous_const.mul ((continuous_apply (⟨k, hk⟩ : Fin 4)).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).comp (by fun_prop)))
    · fun_prop

/-- `|f(i) − f(j)|² ≤ 64` for the sphere test at `0 < R ≤ N`. -/
private theorem rb_test_diff {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x' : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x' i - sphereTest N R x' j‖ ^ 2 ≤ 64 := by
  have hc := sphere_c_sq_le N hR hRN
  have h1 : ‖sphereTest N R x' i - sphereTest N R x' j‖ ≤ 2 * |sphereC N R| := by
    refine (norm_sub_le _ _).trans ?_
    unfold sphereTest
    rw [sphere_norm_stereo, sphere_norm_stereo]
    ring_nf
    exact le_rfl
  have h2 : (2 * |sphereC N R|) ^ 2 ≤ 64 := by
    rw [mul_pow, sq_abs]; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

omit [NeZero N] in
/-- A continuous function is integrable over `[0, N)²`. -/
private theorem rb_intOn {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

end SphereData

/-! ### Measurability on the experiment -/

section Meas

variable {α : Type*} [MeasurableSpace α]

/-- The determinant of a matrix with measurable entries is measurable. -/
private theorem rb_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The inverse of a matrix with measurable entries has measurable entries. -/
private theorem rb_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (rb_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine rb_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

variable {N : ℕ} [NeZero N]

/-- Entrywise measurability of the argument and of the resolvent at `ξ = 0`. -/
private theorem rb_meas_res (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
    (E : ℝ) (hH : ∀ i j, Measurable fun t => H t i j) (ha : ∀ x, Measurable fun t => a t x)
    (i j : Site N) : Measurable fun t => scatResolvent (H t) (a t) E 0 i j := by
  have hA : ∀ i j, Measurable fun t => scatArg (H t) (a t) E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  simp only [scatResolvent_eq]
  exact rb_meas_inv _ hA i j

end Meas

section ExpMeas

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment)

/-- The physical Hamiltonian of the experiment is entrywise measurable. -/
private theorem rb_ham_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab) i j := by
  simp only [physHam, torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    refine (measurable_const.add ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_fst))).add (Finset.measurable_sum _ fun k _ => ?_)
    simp only [Function.comp_apply]
    by_cases hc : (i, k) ∈ e.closed A
    · simp only [hc, ite_true]
      exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_pi_apply (e.lab (i, k))).comp measurable_snd)
    · simp only [hc, ite_false]
      exact measurable_const
  · simp only [h, ite_false]
    exact measurable_const

/-- The remaining strengths of the experiment are measurable. -/
private theorem rb_abs_meas (A : Finset (Fin e.m)) (x : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => physAbsorb p.1.2 e.τ (e.closed A) x := by
  simp only [physAbsorb]
  exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul measurable_const

/-- The state is entrywise measurable in the sample and the shifts. -/
private theorem rb_state_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 i j :=
  e.state_measurable A i j

/-- The current inverse is entrywise measurable in the sample and the shifts. -/
private theorem rb_resolvent_meas (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 i j :=
  rb_meas_res _ _ e.cc.E (rb_ham_meas e A) (rb_abs_meas e A) i j

/-- The site energies of the state are measurable. -/
private theorem rb_site_meas (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  unfold siteEnergy scatW
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((rb_state_meas e A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The transmission energy of the state is measurable. -/
private theorem rb_trans_meas (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp only [transEnergy_eq_sum_siteEnergy]
  exact Finset.measurable_sum _ fun i _ => rb_site_meas e A i

/-- The integrand of (41.9) is measurable. -/
private theorem rb_F_meas [SFinite e.shift] (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (rb_site_meas e A i)
  have hμ : Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
    unfold Experiment.copyMean
    split_ifs
    · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
      exact measurable_const.add (measurable_const.mul
        ((rb_state_meas e A i i).sub measurable_const))
    · exact measurable_const
  refine hμ.norm.add (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le (measurable_const.mul (rb_resolvent_meas e A i i).norm)
    measurable_const

end ExpMeas

/-! ### Means on the experiment -/

section Means

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment) [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]

/-- The clock weights are nonnegative at nonnegative times. -/
private theorem rb_cw_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

omit [IsFiniteMeasure e.law] in
/-- Each state law is a probability law. -/
private theorem rb_stateLaw_prob (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

omit [IsFiniteMeasure e.law] in
/-- A measurable bounded function of the shifts is integrable against a state law. -/
private theorem rb_int_y (A : Finset (Fin e.m)) {g : (Fin e.m → ℝ) → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) : Integrable g (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := rb_stateLaw_prob e A
  exact rb_int hg hb

omit [IsFiniteMeasure e.law] in
/-- The shift average of a jointly measurable state function is measurable in the sample. -/
private theorem rb_meas_w {G : e.Sample → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 p.2) (A : Finset (Fin e.m)) :
    Measurable fun w => ∫ y, G w y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := rb_stateLaw_prob e A
  exact (StronglyMeasurable.integral_prod_right (f := fun w y => G w y)
    hm.stronglyMeasurable).measurable

/-- The mixture at a sample of a measurable, almost surely bounded state function is
integrable in the sample. -/
private theorem rb_mix_int (s : ℝ) {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    {B : ℝ} (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    Integrable (fun w => clockMix (fun _ => e.shift) (G w) s) e.law := by
  have hmeas : Measurable fun w => clockMix (fun _ => e.shift) (G w) s := by
    unfold clockMix
    exact Finset.measurable_sum _ fun A _ => measurable_const.mul (rb_meas_w e (hm A) A)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ A, |clockWeight e.m s A| * B) ?_
  filter_upwards [hb] with w hw
  unfold clockMix
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  have := rb_stateLaw_prob e A
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
    (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
  rwa [probReal_univ, mul_one] at h

/-- The mean of `a (G₁ + b G₂) + k(A)` for measurable, almost surely bounded `G₁`, `G₂`. -/
private theorem rb_mean_lin (s a b : ℝ) {G₁ G₂ : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (k : Finset (Fin e.m) → ℝ)
    (hm₁ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₁ p.1 A p.2)
    (hm₂ : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G₂ p.1 A p.2) {B : ℝ}
    (hb₁ : ∀ᵐ w ∂e.law, ∀ A y, |G₁ w A y| ≤ B) (hb₂ : ∀ᵐ w ∂e.law, ∀ A y, |G₂ w A y| ≤ B) :
    e.mean (fun w A y => a * (G₁ w A y + b * G₂ w A y) + k A) s =
      a * (e.mean G₁ s + b * e.mean G₂ s) +
        (∑ A, clockWeight e.m s A * k A) * e.law.real Set.univ := by
  unfold Experiment.mean
  have hpt : ∀ᵐ w ∂e.law, clockMix (fun _ => e.shift)
      (fun A y => a * (G₁ w A y + b * G₂ w A y) + k A) s =
      a * (clockMix (fun _ => e.shift) (G₁ w) s + b * clockMix (fun _ => e.shift) (G₂ w) s) +
        ∑ A, clockWeight e.m s A * k A := by
    filter_upwards [hb₁, hb₂] with w hw₁ hw₂
    unfold clockMix
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have := rb_stateLaw_prob e A
    have i₁ : Integrable (fun y => G₁ w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) :=
      rb_int_y e A ((hm₁ A).comp (measurable_const.prodMk measurable_id)) (hw₁ A)
    have i₂ : Integrable (fun y => G₂ w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) :=
      rb_int_y e A ((hm₂ A).comp (measurable_const.prodMk measurable_id)) (hw₂ A)
    have hl : Integrable (fun y => a * (G₁ w A y + b * G₂ w A y))
        (stateLaw (fun _ : Fin e.m => e.shift) A) := (i₁.add (i₂.const_mul b)).const_mul a
    rw [integral_add hl (integrable_const _), integral_const_mul,
      integral_add i₁ (i₂.const_mul b), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    ring
  have hl : Integrable (fun w => a * (clockMix (fun _ => e.shift) (G₁ w) s +
      b * clockMix (fun _ => e.shift) (G₂ w) s)) e.law :=
    ((rb_mix_int e s hm₁ hb₁).add ((rb_mix_int e s hm₂ hb₂).const_mul b)).const_mul a
  rw [integral_congr_ae hpt, integral_add hl (integrable_const _),
    integral_const_mul, integral_add (rb_mix_int e s hm₁ hb₁)
      ((rb_mix_int e s hm₂ hb₂).const_mul b), integral_const_mul, integral_const, smul_eq_mul]
  ring

/-- The mean of a measurable, almost surely bounded state function is a finite combination of
the clock weights. -/
private theorem rb_mean_sum (s : ℝ) {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := by
  unfold Experiment.mean clockMix
  have hi : ∀ A, Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A))
      e.law := fun A => by
    refine Integrable.of_bound (rb_meas_w e (hm A) A).aestronglyMeasurable B ?_
    filter_upwards [hb] with w hw
    have := rb_stateLaw_prob e A
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  rw [integral_finsetSum _ fun A _ => (hi A).const_mul _]
  exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _

/-- The mean of a measurable, almost surely bounded state function is continuous in time. -/
private theorem rb_mean_cont {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) : Continuous fun s => e.mean G s := by
  simp only [rb_mean_sum e _ hm hb]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

end Means

/-! ### Bounds at one sample of the experiment -/

section ExpPt

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment)

/-- The state of the experiment is unitary at a sample with nonnegative strengths. -/
private theorem rb_exp_unitary (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y ∈ unitaryGroup (Site e.N) ℂ := by
  have habs : ∀ x, 0 ≤ physAbsorb w.2 e.τ (e.closed A) x := fun x =>
    mul_nonneg (hw x) (rb_copyT_nonneg hτ0 hτ1 _ x)
  unfold Experiment.state physCopyState
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) (y ∘ e.lab))
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det
  · exact scatMatrix_mem_unitaryGroup (physHam_symm _ _ _ _) habs _ hinv
  · rw [rb_scat_singular _ _ _ hinv]
    exact one_mem _

/-- `p_i(1 − p_i) ≥ βτ` at a site with an open copy. -/
private theorem rb_pp_ge {ι : Type*} [DecidableEq ι] {ncp : ℕ} (hncp : 0 < ncp) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast rb_openCount_le A i
  set t := copyT τ A i with htdef
  have hte : t = τ + copyBeta τ ncp * openCount A i := rfl
  have ht1 : t ≤ 1 := by
    rw [hte]; nlinarith
  have htβ : τ ≤ t - copyBeta τ ncp := by rw [hte]; nlinarith
  have ht0 : 0 < t := by linarith
  have hpe : copyP τ A i * (1 - copyP τ A i) = copyBeta τ ncp * (t - copyBeta τ ncp) / t ^ 2 := by
    unfold copyP
    rw [← htdef]
    field_simp
  rw [hpe, le_div_iff₀ (by positivity)]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h2 : copyBeta τ ncp * τ ≤ copyBeta τ ncp * (t - copyBeta τ ncp) :=
    mul_le_mul_of_nonneg_left htβ hβ.le
  nlinarith [mul_pos hβ hτ0]

/-- The integrand of (41.9) is bounded at a sample with nonnegative strengths. -/
private theorem rb_F_le [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (κc q : ℝ) :
    0 ≤ ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ∧
    ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hB1 : 0 ≤ 16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    have := mul_pos hβ hτ0
    positivity
  have hS := rb_exp_unitary e hτ0.le hτ1.le hw A y
  have hind : ∀ i, 0 ≤ (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) := fun i => by
    split_ifs <;> norm_num
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (norm_nonneg _) (hind i))
    (rb_site_nonneg _ i), ?_⟩
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i
    unfold Experiment.copyMean
    split_ifs with hn
    · obtain ⟨hp0, hp1⟩ := rb_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      have hpp := rb_pp_ge hncp hτ0 hτ1 (e.closed A) i hn
      refine (rb_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := rb_site_nonneg (e.state w A y) i
    have h1 : (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) *
        siteEnergy (e.state w A y) i ≤ siteEnergy (e.state w A y) i := by
      split_ifs <;> simp [h0]
    rw [add_mul]
    exact add_le_add (hmu i) h1
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, ← transEnergy_eq_sum_siteEnergy, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  have := transEnergy_le hS
  nlinarith


/-- The clock weight of the closed sets with few open copies at `i`:
`Σ_A w_A(s) 1{n_i(A) < n_cp e^{−T}/2} ≤ exp(−n_cp e^{−T}/8)` for `0 ≤ s ≤ T`. -/
private theorem rb_bad_site {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (i : Site e.N) :
    ∑ A, clockWeight e.m s A *
      (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ≤
      Real.exp (-(e.ncp * Real.exp (-T) / 8)) := by
  let emb : Fin e.ncp ↪ Fin e.m := ⟨fun k => e.lab (i, k), fun k k' h => by
    have := e.lab.injective h
    simpa using this⟩
  set Si : Finset (Fin e.m) := Finset.univ.map emb with hSi
  have hcard : Si.card = e.ncp := by rw [hSi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hopen : ∀ A : Finset (Fin e.m), (openCount (e.closed A) i : ℝ) = ((Si \ A).card : ℝ) := by
    intro A
    have hmem : ∀ k : Fin e.ncp, (i, k) ∈ e.closed A ↔ emb k ∈ A := fun k => by
      simp only [Experiment.closed, Finset.mem_map_equiv, Equiv.symm_symm]
      rfl
    have h : Si \ A = (Finset.univ.filter fun k : Fin e.ncp => (i, k) ∉ e.closed A).map emb := by
      ext a
      simp only [hSi, Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and,
        Finset.mem_filter, hmem]
      constructor
      · rintro ⟨⟨k, rfl⟩, ha⟩
        exact ⟨k, ha, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, rfl⟩, hk⟩
    rw [h, Finset.card_map]
    rfl
  have h := mix_count_tail Si hs hsT
  rw [hcard] at h
  refine le_trans ?_ h
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
    (fun A _ _ => rb_cw_nonneg e.m hs A)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  rw [← hopen]
  exact hA.le

end ExpPt

/-! ### Measurability and bounds of the integrands of (45.10) -/

section Integrands

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

omit [NeZero N] in
/-- The weights of a family of matrices with measurable entries are measurable. -/
private theorem rb_W_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i k : Site N) :
    Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

/-- `d_i` and `Z_i` of the sphere test are jointly measurable in the parameter and the
centre. -/
private theorem rb_row_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable (fun p : X × (ℝ × ℝ) => rowEn (scatW (S p.1)) (sphereTest N R p.2) i) ∧
      Measurable (fun p : X × (ℝ × ℝ) => rowZ (scatW (S p.1)) (sphereTest N R p.2) i) := by
  refine ⟨Finset.measurable_sum _ fun k _ => ((rb_W_meas hS i k).comp measurable_fst).mul
    ((((rb_test_cont R i).sub (rb_test_cont R k)).norm.pow 2).measurable.comp
      measurable_snd), ?_⟩
  unfold rowZ
  refine Measurable.div ?_ ?_
  · unfold rowCent
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    exact ((rb_W_meas hS i k).comp measurable_fst).smul
      (((rb_test_cont R k).sub (rb_test_cont R i)).measurable.comp measurable_snd)
  · unfold wAlpha
    exact Finset.measurable_sum _ fun k _ => (rb_W_meas hS i k).comp measurable_fst

omit [NeZero N] in
/-- `∫_{[0,N)²} u(a, x) dx` is measurable in `a` for jointly measurable `u`. -/
private theorem rb_boxint_meas {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun a => ∫ x in torusBox N, u a x :=
  (hu.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

/-- `d_i(X)/α_i` is measurable in the matrix parameter. -/
private theorem rb_phys_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i : Site N) :
    Measurable fun a => rowEn (scatW (S a)) (siteVec N) i / wAlpha (scatW (S a)) i :=
  (Finset.measurable_sum _ fun k _ => (rb_W_meas hS i k).mul_const _).div
    (Finset.measurable_sum _ fun k _ => rb_W_meas hS i k)

omit [NeZero N] in
/-- The fundamental domain has area `N²`. -/
private theorem rb_volume_box (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  rw [torusBox, Measure.volume_eq_prod, Measure.real, Measure.prod_prod, Real.volume_Ico]
  simp only [sub_zero]
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.toReal_ofReal (by positivity)]
  ring

omit [NeZero N] in
/-- `0 ≤ ∫_{[0,N)²} u ≤ B N²` for `0 ≤ u ≤ B`. -/
private theorem rb_boxint_le {u : ℝ × ℝ → ℝ} {B : ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (huB : ∀ x, u x ≤ B) :
    0 ≤ ∫ x in torusBox N, u x ∧ ∫ x in torusBox N, u x ≤ B * (N : ℝ) ^ 2 := by
  refine ⟨setIntegral_nonneg (rb_box_meas N) fun x _ => hu0 x, ?_⟩
  have := rb_box_finite N
  have h := integral_mono_of_nonneg (μ := volume.restrict (torusBox N)) (ae_of_all _ hu0)
    (integrable_const B) (ae_of_all _ huB)
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, rb_volume_box] at h
  linarith

/-- `α_i ≤ 4` for unitary `S`. -/
private theorem rb_alpha_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) : scatAlpha S i ≤ 4 := by
  have h := rb_alpha_eq hS i
  have h2 : -(S i i).re ≤ 1 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (rb_diag_le hS i))
  change ∑ j, ‖(S - 1) i j‖ ^ 2 ≤ 4
  linarith

/-- `0 ≤ Z_i ≤ d_i` for the sphere test. -/
private theorem rb_rowZ_le (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (y : ℝ × ℝ) (i : Site N) :
    0 ≤ rowZ (scatW S) (sphereTest N R y) i ∧
      rowZ (scatW S) (sphereTest N R y) i ≤ rowEn (scatW S) (sphereTest N R y) i := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hE := rb_rowEn_nonneg hW (sphereTest N R y) i
  unfold rowZ
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hE
  · rw [div_le_iff₀ h]
    have := rb_cent_le hW (sphereTest N R y) i
    linarith

/-- `0 ≤ Σ_{i ∈ sel} Z_i ≤ 256 N²` and `0 ≤ Σ_i d_i ≤ 256 N²` for the sphere test of a unitary
matrix at `R_n = 2^n ≤ N`. -/
private theorem rb_sum_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (sel : Finset (Site N))
    (y : ℝ × ℝ) :
    0 ≤ ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ∧
      ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 ∧
      0 ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ∧
      ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hE : ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 :=
    calc ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ ∑ _i : Site N, (64 * 4 : ℝ) :=
          Finset.sum_le_sum fun i _ => (rb_rowEn_le (fun _ _ => sq_nonneg _)
            (fun j k => rb_test_diff hR hn y j k) i).trans
            (mul_le_mul_of_nonneg_left (rb_alpha_le hS i) (by norm_num))
      _ = 256 * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  have hZ : ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤
      ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (rb_rowZ_le S _ y i).1).trans
      (Finset.sum_le_sum fun i _ => (rb_rowZ_le S _ y i).2)
  exact ⟨Finset.sum_nonneg fun i _ => (rb_rowZ_le S _ y i).1, hZ.trans hE,
    Finset.sum_nonneg fun i _ => rb_rowEn_nonneg (fun _ _ => sq_nonneg _) _ i, hE⟩

end Integrands

/-! ### Integration in time -/

section Time

variable {m : ℕ}

/-- The mixture is continuous in time. -/
private theorem rb_mix_cont (ν : Fin m → Measure ℝ) (G : Finset (Fin m) → (Fin m → ℝ) → ℝ) :
    Continuous (clockMix ν G) := by
  unfold clockMix clockWeight
  fun_prop

/-- `∫_0^T Σ_A w_A(s) c_A ds = Σ_A (∫_0^T w_A) c_A`. -/
private theorem rb_int_weights (c : Finset (Fin m) → ℝ) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, ∑ A, clockWeight m s A * c A =
      ∑ A, (∫ s in (0 : ℝ)..T, clockWeight m s A) * c A := by
  have hc : ∀ A, Continuous fun s => clockWeight m s A := fun A => by
    unfold clockWeight; fun_prop
  rw [intervalIntegral.integral_finsetSum (f := fun A s => clockWeight m s A * c A) fun A _ =>
    ((hc A).mul continuous_const).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun A _ => intervalIntegral.integral_mul_const _ _

/-- The integrated generator inequality at one sample: from `R ≤ 𝓛D` state by state,
`∫_0^T R ≤ D(T) − D(0)` for the mixtures. -/
private theorem rb_ftc (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {D R : Finset (Fin m) → (Fin m → ℝ) → ℝ} {B : ℝ} (hDm : ∀ A, Measurable (D A))
    (hDb : ∀ A y, |D A y| ≤ B) (hRm : ∀ A, Measurable (R A)) (hRb : ∀ A y, |R A y| ≤ B)
    (hgen : ∀ A y, R A y ≤ clockGen ν (fun A y _ => D A y) A y 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, clockMix ν R s ≤ clockMix ν D T - clockMix ν D 0 := by
  classical
  set L : Finset (Fin m) → (Fin m → ℝ) → ℝ :=
    fun A y => clockGen ν (fun A y _ => D A y) A y 0 with hL
  have hLi : ∀ A, Integrable (L A) (stateLaw ν A) := by
    intro A; have hint : ∀ a ∈ Aᶜ, Integrable
        (fun y : Fin m → ℝ => ∫ z, (D (insert a A) (Function.update y a z) - D A y) ∂ν a)
        (stateLaw ν A) := by
      intro a _
      have hm : Measurable fun p : (Fin m → ℝ) × ℝ =>
          D (insert a A) (Function.update p.1 a p.2) - D A p.1 :=
        ((hDm _).comp measurable_update').sub ((hDm A).comp measurable_fst)
      refine Integrable.of_bound
        (hm.stronglyMeasurable.integral_prod_right' (ν := ν a)).measurable.aestronglyMeasurable
        (2 * B) (ae_of_all _ fun y => ?_)
      have hb : ∀ z, ‖D (insert a A) (Function.update y a z) - D A y‖ ≤ 2 * B := by
        intro z; rw [Real.norm_eq_abs]; have k1 := hDb (insert a A) (Function.update y a z)
        have k2 := hDb A y
        calc |D (insert a A) (Function.update y a z) - D A y|
            ≤ |D (insert a A) (Function.update y a z)| + |D A y| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      have := norm_integral_le_of_norm_le_const (μ := ν a)
        (f := fun z => D (insert a A) (Function.update y a z) - D A y) (C := 2 * B)
        (ae_of_all _ hb)
      rwa [probReal_univ, mul_one] at this
    simpa only [hL, clockGen] using integrable_finsetSum _ hint
  have hRi : ∀ A, Integrable (R A) (stateLaw ν A) := fun A =>
    Integrable.of_bound (hRm A).aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hRb A y)
  have hftc : ∫ s in (0 : ℝ)..T, clockMix ν L s = clockMix ν D T - clockMix ν D 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_clockMix ν hDm hDb s) ((rb_mix_cont ν L).intervalIntegrable _ _)
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hT ((rb_mix_cont ν R).intervalIntegrable _ _)
    ((rb_mix_cont ν L).intervalIntegrable _ _) fun s hs => ?_
  unfold clockMix
  exact Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
    (integral_mono (hRi A) (hLi A) fun y => hgen A y) (rb_cw_nonneg m hs.1 A)

end Time

section TimeMean

variable (e : Experiment) [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]

/-- The integrated generator inequality over the sample: from `R ≤ 𝓛D` almost surely,
`∫_0^T E R ≤ E D(T) − E D(0)`. -/
private theorem rb_ftc_mean {D R : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hDm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => D p.1 A p.2)
    (hRm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => R p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |D w A y| ≤ B ∧ |R w A y| ≤ B ∧
      R w A y ≤ clockGen (fun _ => e.shift) (fun A y _ => D w A y) A y 0) {T : ℝ}
    (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, e.mean R s ≤ e.mean D T - e.mean D 0 := by
  have hDb : ∀ᵐ w ∂e.law, ∀ A y, |D w A y| ≤ B := hb.mono fun w h A y => (h A y).1
  have hRb : ∀ᵐ w ∂e.law, ∀ A y, |R w A y| ≤ B := hb.mono fun w h A y => (h A y).2.1
  have hy : ∀ (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ),
      (∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) → ∀ w A,
      Measurable (G w A) := fun G hG w A => (hG A).comp (measurable_const.prodMk measurable_id)
  set W : Finset (Fin e.m) → ℝ := fun A => ∫ s in (0 : ℝ)..T, clockWeight e.m s A with hW
  set g : Finset (Fin e.m) → e.Sample → ℝ := fun A w =>
    ∫ y, R w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) with hg
  have hgi : ∀ A, Integrable (g A) e.law := by
    intro A
    have := rb_stateLaw_prob e A
    refine Integrable.of_bound
      (rb_meas_w e (G := fun w y => R w A y) (hRm A) A).aestronglyMeasurable B ?_
    filter_upwards [hRb] with w hw
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (f := fun y => R w A y) (C := B) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  have hmean : ∫ s in (0 : ℝ)..T, e.mean R s = ∑ A, W A * ∫ w, g A w ∂e.law := by
    have : (fun s => e.mean R s) = fun s => ∑ A, clockWeight e.m s A * ∫ w, g A w ∂e.law :=
      funext fun s => rb_mean_sum e s hRm hRb
    rw [this]
    exact rb_int_weights _ T
  have hpt : ∀ᵐ w ∂e.law, ∑ A, W A * g A w ≤
      clockMix (fun _ => e.shift) (D w) T - clockMix (fun _ => e.shift) (D w) 0 := by
    filter_upwards [hb] with w h
    have := rb_ftc (fun _ : Fin e.m => e.shift) (hy D hDm w) (fun A y => (h A y).1)
      (hy R hRm w) (fun A y => (h A y).2.1) (fun A y => (h A y).2.2) hT
    rwa [show ∫ s in (0 : ℝ)..T, clockMix (fun _ => e.shift) (R w) s = ∑ A, W A * g A w from
      rb_int_weights _ T] at this
  have hsum : ∑ A, W A * ∫ w, g A w ∂e.law = ∫ w, ∑ A, W A * g A w ∂e.law := by
    rw [integral_finsetSum _ fun A _ => (hgi A).const_mul _]
    exact Finset.sum_congr rfl fun A _ => (integral_const_mul _ _).symm
  rw [hmean, hsum]
  have hT' := rb_mix_int e T hDm hDb
  have h0' := rb_mix_int e 0 hDm hDb
  unfold Experiment.mean
  rw [← integral_sub hT' h0']
  exact integral_mono_ae (integrable_finsetSum _ fun A _ => (hgi A).const_mul _)
    (hT'.sub h0') hpt

end TimeMean

/-! ### The drift inequality (45.10) at one state -/

section GenSub

variable {m : ℕ}

/-- The sections of a jointly measurable function are measurable. -/
private theorem rb_sec {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β → γ} (hf : Measurable fun p : α × β => f p.1 p.2) (a : α) :
    Measurable (f a) :=
  hf.comp measurable_prodMk_left

/-- `𝓛(G₁ − G₂) = 𝓛G₁ − 𝓛G₂` for bounded measurable state functions. -/
private theorem rb_gen_sub (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {G₁ G₂ : Finset (Fin m) → (Fin m → ℝ) → ℝ} {B : ℝ} (h₁ : ∀ A, Measurable (G₁ A))
    (h₂ : ∀ A, Measurable (G₂ A)) (hb₁ : ∀ A y, |G₁ A y| ≤ B) (hb₂ : ∀ A y, |G₂ A y| ≤ B)
    (A : Finset (Fin m)) (y : Fin m → ℝ) :
    clockGen ν (fun A y _ => G₁ A y - G₂ A y) A y 0 =
      clockGen ν (fun A y _ => G₁ A y) A y 0 - clockGen ν (fun A y _ => G₂ A y) A y 0 := by
  classical
  unfold clockGen
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hi : ∀ G : Finset (Fin m) → (Fin m → ℝ) → ℝ, (∀ A, Measurable (G A)) →
      (∀ A y, |G A y| ≤ B) →
      Integrable (fun z => G (insert a A) (Function.update y a z) - G A y) (ν a) :=
    fun G hm hb => Integrable.of_bound
      (((hm _).comp (measurable_update y)).sub measurable_const).aestronglyMeasurable (2 * B)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        have k1 := hb (insert a A) (Function.update y a z)
        have k2 := hb A y
        exact (abs_sub _ _).trans (by linarith))
  rw [← integral_sub (hi G₁ h₁ hb₁) (hi G₂ h₂ hb₂)]
  congr 1
  funext z
  ring

end GenSub

section DriftPt

variable {N : ℕ} [NeZero N]

/-- `∫_{[0,N)²} d_i(f_{R_n,·}) ≤ d_i` for `R_n = 2^n ≤ N`, from the pair integrals of
(42.3). -/
private theorem rb_pair_le (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (i : Site N) :
    ∫ x in torusBox N, rowEn (scatW S) (sphereTest N (2 ^ n) x) i ≤ siteEnergy S i := by
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hpc : ∀ k, Continuous fun x' =>
      ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2 := fun k =>
    ((rb_test_cont _ i).sub (rb_test_cont _ k)).norm.pow 2
  unfold rowEn siteEnergy
  rw [integral_finsetSum _ fun k _ => rb_intOn (f := fun x' => scatW S i k *
    ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2) (continuous_const.mul (hpc k))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hW i k)
  have h := hpair N (2 ^ n) hR1 hn i k
  dsimp only at h
  rw [← siteVec_dist_sq]
  exact h.1.trans (min_le_left _ _)

/-- `Σ_i d_i(X) = d`. -/
private theorem rb_trans_rowEn (S : Matrix (Site N) (Site N) ℂ) :
    ∑ k, rowEn (scatW S) (siteVec N) k = transEnergy S := by
  rw [transEnergy_eq_sum_siteEnergy]
  exact Finset.sum_congr rfl fun k _ => (siteEnergy_eq_rowEn S k).symm

end DriftPt

/-- (45.10) at one state of a marked sample (§45.1.2, from the drift calculation of §42.1.2
applied to `Q_n` and to `X`): with `Q = ∫_{[0,N)²} Σ_k d_k(f_{R_n,·})`, `d = d(S)`, `F^*` the
sphere variation over the rows with `e_i ≥ θ R_n²` and the loss of the remaining rows bounded
as in §45.1.2, `−2F^* − 2C√θ d − 24 Σ_i η_i d_i ≤ 𝓛(Q − d)`. -/
private theorem rb_gen_pt (e : Experiment) [IsProbabilityMeasure e.shift] (hM : 0 < e.M)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hn₀ : ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) {θ C₁ : ℝ}
    (hlow : ∀ W : Site e.N → Site e.N → ℝ, (∀ i k, 0 ≤ W i k) →
      ∫ x in torusBox e.N, testZ W (Finset.univ.filter fun j =>
          rowEn W (siteVec e.N) j / wAlpha W j < θ * ((2 : ℝ) ^ n) ^ 2) n x ≤
        (∑ j, rowZ W (siteVec e.N) j) + C₁ * Real.sqrt θ * ∑ j, rowEn W (siteVec e.N) j)
    {w : e.Sample} (hw : ∀ x, w.2 x = 0 ∨ w.2 x = markProb e.M) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) :
    -2 * (∫ x in torusBox e.N, ∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
        rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
        rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0) -
      (2 * C₁ * Real.sqrt θ * transEnergy (e.state w A y) +
        24 * ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
          copyP e.τ (e.closed A) i) * siteEnergy (e.state w A y) i) ≤
      clockGen (fun _ => e.shift) (fun A' y' _ => (∫ x in torusBox e.N,
        ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k) -
          transEnergy (e.state w A' y')) A y 0 := by
  have hw0 : ∀ x, 0 ≤ w.2 x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  have hU : ∀ A' y', e.state w A' y' ∈ unitaryGroup (Site e.N) ℂ := fun A' y' =>
    rb_exp_unitary e hτ0.le hτ1.le hw0 A' y'
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hbox := rb_box_finite e.N
  -- the two drift estimates of §42.1.2
  have hQ := rb_exp_drift e hM hτ0 hτ1 hn₀ hw (volume.restrict (torusBox e.N))
    (f := fun x => sphereTest e.N (2 ^ n) x) (fun j => rb_test_cont _ j)
    (fun x j k => rb_test_diff hR hn x j k) A y
  have hX := rb_exp_drift e hM hτ0 hτ1 hn₀ hw (Measure.dirac ())
    (f := fun _ : Unit => siteVec e.N) (fun j => continuous_const)
    (fun _ j k => (siteVec_dist_sq e.N j k).le.trans (chordSq_le_diam j k)) A y
  simp only [integral_dirac, rb_trans_rowEn] at hX
  -- linearity of the generator
  set BQ : ℝ := 256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2 +
    (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) with hBQ
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hQb : ∀ A' y', 0 ≤ ∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k ∧
      ∫ x in torusBox e.N,
        ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k ≤
        256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2 := fun A' y' =>
    rb_boxint_le (fun x => (rb_sum_bounds (hU A' y') hn ∅ x).2.2.1)
      (fun x => (rb_sum_bounds (hU A' y') hn ∅ x).2.2.2)
  have hdb : ∀ A' y', 0 ≤ transEnergy (e.state w A' y') ∧
      transEnergy (e.state w A' y') ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun A' y' => ⟨Finset.sum_nonneg fun i _ => rb_site_nonneg _ i, transEnergy_le (hU A' y')⟩
  have hm1 : ∀ A', Measurable fun y' : Fin e.m → ℝ => ∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k := fun A' => by
    have hS : ∀ i j, Measurable fun y' : Fin e.m → ℝ => e.state w A' y' i j := fun i j =>
      rb_sec (f := fun w' y' => e.state w' A' y' i j) (e.state_measurable A' i j) w
    refine rb_boxint_meas (X := Fin e.m → ℝ)
      (u := fun y' x => ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k) ?_
    exact Finset.measurable_sum _ fun k _ =>
      (rb_row_meas (S := fun y' => e.state w A' y') hS _ k).1
  have hm2 : ∀ A', Measurable fun y' : Fin e.m → ℝ => transEnergy (e.state w A' y') :=
    fun A' => rb_sec (f := fun w' y' => transEnergy (e.state w' A' y')) (rb_trans_meas e A') w
  have hN8 : (0 : ℝ) ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  have hN256 : (0 : ℝ) ≤ 256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2 := by positivity
  have hb1 : ∀ A' y', |∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k| ≤ BQ := by
    intro A' y'
    obtain ⟨h0, h1⟩ := hQb A' y'
    rw [abs_of_nonneg h0, hBQ]; linarith
  have hb2 : ∀ A' y', |transEnergy (e.state w A' y')| ≤ BQ := by
    intro A' y'
    obtain ⟨h0, h1⟩ := hdb A' y'
    rw [abs_of_nonneg h0, hBQ]; linarith
  have hsplit := rb_gen_sub (fun _ : Fin e.m => e.shift) hm1 hm2 hb1 hb2 A y
  rw [hsplit]
  set S := e.state w A y with hSdef
  have hWS : ∀ i k, 0 ≤ scatW S i k := fun i k => sq_nonneg _
  -- the rows split into the retained and the omitted ones
  set p : Site e.N → Prop := fun i => θ * ((2 : ℝ) ^ n) ^ 2 ≤
    rowEn (scatW S) (siteVec e.N) i / wAlpha (scatW S) i with hp
  have hZc : ∀ i, Continuous fun x => rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i := fun i =>
    (rb_rowCent_cont (scatW S) (f := fun x => sphereTest e.N (2 ^ n) x)
      (fun j => rb_test_cont _ j) i).div_const _
  have hhi : Continuous fun x => ∑ i, if p i then
      rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i else 0 :=
    continuous_finsetSum _ fun i _ => by
      by_cases h : p i
      · simp only [h, ↓reduceIte]; exact hZc i
      · simp only [h, ↓reduceIte]; exact continuous_const
  have hloc : Continuous fun x => ∑ i ∈ Finset.univ.filter fun j =>
      rowEn (scatW S) (siteVec e.N) j / wAlpha (scatW S) j < θ * ((2 : ℝ) ^ n) ^ 2,
      rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i :=
    continuous_finsetSum _ fun i _ => hZc i
  have hZQ : ∑ i, (∫ x in torusBox e.N, ‖rowCent (scatW S) (sphereTest e.N (2 ^ n) x) i‖ ^ 2) /
      scatAlpha S i = (∫ x in torusBox e.N, ∑ i, if p i then
        rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i else 0) +
      ∫ x in torusBox e.N, ∑ i ∈ Finset.univ.filter fun j =>
        rowEn (scatW S) (siteVec e.N) j / wAlpha (scatW S) j < θ * ((2 : ℝ) ^ n) ^ 2,
        rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i := by
    rw [← integral_add (rb_intOn hhi) (rb_intOn hloc)]
    have h1 : ∀ i, (∫ x in torusBox e.N, ‖rowCent (scatW S) (sphereTest e.N (2 ^ n) x) i‖ ^ 2) /
        scatAlpha S i = ∫ x in torusBox e.N, rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i :=
      fun i => (integral_div _ _).symm
    simp only [h1]
    rw [← integral_finsetSum _ fun i _ => rb_intOn (hZc i)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i
    · have h' : ¬ (rowEn (scatW S) (siteVec e.N) i / wAlpha (scatW S) i <
          θ * ((2 : ℝ) ^ n) ^ 2) := not_lt.2 h
      simp only [h, h', ↓reduceIte, add_zero]
    · have h' : rowEn (scatW S) (siteVec e.N) i / wAlpha (scatW S) i <
          θ * ((2 : ℝ) ^ n) ^ 2 := lt_of_not_ge h
      simp only [h, h', ↓reduceIte, zero_add]
  have hlo := hlow (scatW S) hWS
  unfold testZ at hlo
  rw [rb_conv_int n hloc.measurable (B := 256 * (e.N : ℝ) ^ 2) (fun x => by
    obtain ⟨h0, h1, -⟩ := rb_sum_bounds (hU A y) hn (Finset.univ.filter fun j =>
      rowEn (scatW S) (siteVec e.N) j / wAlpha (scatW S) j < θ * ((2 : ℝ) ^ n) ^ 2) x
    rw [abs_of_nonneg h0]; exact h1)] at hlo
  rw [rb_trans_rowEn] at hlo
  -- the error weights
  have hη0 : ∀ i, 0 ≤ ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i := fun i => by
    have := rb_copyP_nonneg (ncp := e.ncp) hτ0.le hτ1.le (e.closed A) i
    linarith [norm_nonneg (e.copyMean w A y i),
      (rb_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i).2]
  have hEQ : ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i) * ∫ x in torusBox e.N,
        rowEn (scatW S) (sphereTest e.N (2 ^ n) x) i ≤
      ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * siteEnergy S i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rb_pair_le S hn i) (hη0 i)
  have hEX : ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i) * rowEn (scatW S) (siteVec e.N) i =
      ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * siteEnergy S i :=
    Finset.sum_congr rfl fun i _ => by rw [siteEnergy_eq_rowEn]
  have hZX : ∑ i, ‖rowCent (scatW S) (siteVec e.N) i‖ ^ 2 / scatAlpha S i =
      ∑ j, rowZ (scatW S) (siteVec e.N) j := rfl
  rw [hZQ] at hQ
  rw [hEX, hZX] at hX
  have hQ' := (abs_le.1 hQ).1
  have hX' := (abs_le.1 hX).2
  linarith

/-! ### The drift inequality (45.10) for one experiment -/

section ExpDrift45

variable {N : ℕ} [NeZero N]

/-- `‖Q_n‖₁ = V⁻¹ ∫_{[0,N)²} Σ_k d_k(f_{R_n,·})`: the kernel `P_{n−1}` has unit mass. -/
private theorem rb_Q_eq (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) :
    cNorm1 N (testQ (scatW S) n) = ((N : ℝ) ^ 2)⁻¹ *
      ∫ x in torusBox N, ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hu0 : ∀ x, 0 ≤ ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k := fun x =>
    Finset.sum_nonneg fun k _ => rb_rowEn_nonneg hW _ k
  have huc : Continuous fun x => ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k :=
    continuous_finsetSum _ fun k _ =>
      rb_rowEn_cont (scatW S) (f := fun x => sphereTest N (2 ^ n) x) (fun j => rb_test_cont _ j) k
  unfold cNorm1 testQ
  congr 1
  have habs : ∀ x, |convPrev N n (fun y => ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i) x| =
      convPrev N n (fun y => ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i) x :=
    fun x => abs_of_nonneg (rb_conv_nonneg n hu0 x)
  simp only [habs]
  exact rb_conv_int n huc.measurable (B := ∑ k, 64 * wAlpha (scatW S) k) fun x => by
    rw [abs_of_nonneg (hu0 x)]
    exact Finset.sum_le_sum fun k _ => rb_rowEn_le hW (fun i j => rb_test_diff hR hn x i j) k

/-- `∫_{[0,N)²} Z_n[sel] = ∫_{[0,N)²} Σ_{i ∈ sel} Z_i(f_{R_n,·})`. -/
private theorem rb_Z_eq (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) :
    ∫ x in torusBox N, testZ (scatW S) sel n x =
      ∫ x in torusBox N, ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have huc : Continuous fun x => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
    continuous_finsetSum _ fun i _ => (rb_rowCent_cont (scatW S)
      (f := fun x => sphereTest N (2 ^ n) x) (fun j => rb_test_cont _ j) i).div_const _
  unfold testZ
  refine rb_conv_int n huc.measurable (B := ∑ k, 64 * wAlpha (scatW S) k) fun x => ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (rb_rowZ_le S _ x i).1)]
  calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i
      ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => (rb_rowZ_le S _ x i).1
    _ ≤ ∑ k, 64 * wAlpha (scatW S) k := Finset.sum_le_sum fun k _ =>
        (rb_rowZ_le S _ x k).2.trans (rb_rowEn_le hW (fun i j => rb_test_diff hR hn x i j) k)

end ExpDrift45

section ExpMean45

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Experiment)

/-- `E[cG](s) = c E[G](s)`. -/
private theorem rb_mean_smul (c : ℝ) (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ)
    (s : ℝ) : e.mean (fun w A y => c * G w A y) s = c * e.mean G s := by
  have h : ∀ w, clockMix (fun _ => e.shift) (fun A y => c * G w A y) s =
      c * clockMix (fun _ => e.shift) (G w) s := fun w => by
    unfold clockMix
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by rw [integral_const_mul]; ring
  unfold Experiment.mean
  simp only [h]
  exact integral_const_mul _ _

/-- The sphere and retained integrands are jointly measurable in the sample and the shifts. -/
private theorem rb_QF_meas (A : Finset (Fin e.m)) (n : ℕ) (θ : ℝ) :
    Measurable (fun p : e.Sample × (Fin e.m → ℝ) => ∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state p.1 A p.2)) (sphereTest e.N (2 ^ n) x) k) ∧
    Measurable (fun p : e.Sample × (Fin e.m → ℝ) => ∫ x in torusBox e.N,
      ∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤ rowEn (scatW (e.state p.1 A p.2)) (siteVec e.N) i /
        wAlpha (scatW (e.state p.1 A p.2)) i then
        rowZ (scatW (e.state p.1 A p.2)) (sphereTest e.N (2 ^ n) x) i else 0) := by
  have hS : ∀ i k, Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2 i k :=
    fun i k => e.state_measurable A i k
  refine ⟨rb_boxint_meas (Finset.measurable_sum _ fun k _ =>
    (rb_row_meas (S := fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2) hS _ k).1), ?_⟩
  refine rb_boxint_meas (Finset.measurable_sum _ fun i _ => Measurable.ite ?_
    (rb_row_meas (S := fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2) hS _ i).2
    measurable_const)
  exact measurableSet_le measurable_const
    ((rb_phys_meas (S := fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2) hS i).comp
      measurable_fst)

/-- (42.6) at one state: `Σ_i η_i d_i ≤ F + 5e^{−T} d + (64N²/π²) #{i : n_i < n_cp e^{−T}/2}`
for `τ ≤ e^{−2T}`, `T ≥ 1` and `1/(n_cp τ) ≤ e^{−T}`. -/
private theorem rb_eta_pt (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) {T : ℝ}
    (hτT : e.τ ≤ Real.exp (-(2 * T))) (hT : 1 ≤ T) (hp : 1 / (e.ncp * e.τ) ≤ Real.exp (-T))
    {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (κc q : ℝ) :
    ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * siteEnergy (e.state w A y) i ≤
      (∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
          siteEnergy (e.state w A y) i) + 5 * Real.exp (-T) * transEnergy (e.state w A y) +
        64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * ∑ i, (if (openCount (e.closed A) i : ℝ) <
          e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) := by
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hS := rb_exp_unitary e hτ0.le hτ1.le hw A y
  set S := e.state w A y with hSdef
  have hpT : ∀ i, copyP e.τ (e.closed A) i ≤ Real.exp (-T) := fun i =>
    (copyP_le hτ0 hτ1.le hncp (e.closed A) i).trans hp
  have hω := fun i => rb_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i
  have hsite : ∀ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i) * siteEnergy S i ≤
      (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy S i + 5 * Real.exp (-T) * siteEnergy S i +
      64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
        (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2 then 1 else 0) := by
    intro i
    have hd0 := rb_site_nonneg S i
    have hdm := rb_site_le' hS i
    have hind : 0 ≤ (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h1 : ‖e.copyMean w A y i‖ * siteEnergy S i ≤
        (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
          siteEnergy S i :=
      mul_le_mul_of_nonneg_right (by linarith) hd0
    have h2 : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) * siteEnergy S i ≤
        5 * Real.exp (-T) * siteEnergy S i + 64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
          (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2 then 1 else 0) := by
      split_ifs with hbad
      · have hc : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤ 2 := by
          linarith [(hω i).1, hpT i, Real.exp_le_one_iff.2 (by linarith : -T ≤ 0)]
        have : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
            siteEnergy S i ≤ 2 * (32 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) :=
          mul_le_mul hc hdm hd0 (by norm_num)
        have h5 : 0 ≤ 5 * Real.exp (-T) * siteEnergy S i := by positivity
        have e2 : 2 * (32 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)
            = 64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * 1 := by
          ring
        linarith
      · have hcount : (e.ncp : ℝ) * Real.exp (-T) / 2 ≤ openCount (e.closed A) i :=
          le_of_not_gt hbad
        have hom := copyOmega_ge hτ0 hτT hT hncp (e.closed A) i hcount
        have hc : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤
            5 * Real.exp (-T) := by linarith [hpT i]
        rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right hc hd0
    calc (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
          siteEnergy S i
        = ‖e.copyMean w A y i‖ * siteEnergy S i +
          (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) * siteEnergy S i := by
          ring
      _ ≤ _ := by linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsite i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← transEnergy_eq_sum_siteEnergy] at hsum
  exact hsum

/-- `0 ≤ Σ_A w_A(s) #{i : n_i(A) < n_cp e^{−T}/2} ≤ N² exp(−n_cp e^{−T}/8)` for `0 ≤ s ≤ T`. -/
private theorem rb_bad_sum {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    0 ≤ ∑ A, clockWeight e.m s A * ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
        e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ∧
      ∑ A, clockWeight e.m s A * ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
        e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ≤
        (e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8)) := by
  refine ⟨Finset.sum_nonneg fun A _ => mul_nonneg (rb_cw_nonneg e.m hs A)
    (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num), ?_⟩
  rw [show (∑ A, clockWeight e.m s A * ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
      e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0)) = ∑ i : Site e.N, ∑ A,
      clockWeight e.m s A * (if (openCount (e.closed A) i : ℝ) <
        e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) from by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]]
  calc _ ≤ ∑ _i : Site e.N, Real.exp (-(e.ncp * Real.exp (-T) / 8)) :=
        Finset.sum_le_sum fun i _ => rb_bad_site e hs hsT i
    _ = (e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; ring

end ExpMean45

section Assemble

variable (e : Experiment) [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]

/-- The integrated form of the drift inequality: from
`−2F − (c₀ d + 24 F_inc + c₁ b(A)) ≤ 𝓛(Q − d)` almost surely, `E F_inc ≤ ε E d` and
`Σ_A w_A b(A) ≤ K₀` on `[0, T]`,
`E d(T) ≤ 2∫_0^T E F + E Q(T) + (E d(0) − E Q(0)) + (c₀ + 24ε) ∫_0^T E d + T c₁ K₀ |law|`. -/
private theorem rb_assemble {Q F d Fi : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    {bad : Finset (Fin e.m) → ℝ} {B c₀ c₁ K₀ ε T : ℝ} (hB : 0 ≤ B) (hc₁ : 0 ≤ c₁) (hT : 0 ≤ T)
    (hQm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Q p.1 A p.2)
    (hFm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => F p.1 A p.2)
    (hdm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => d p.1 A p.2)
    (hFim : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Fi p.1 A p.2)
    (hbd : ∀ᵐ w ∂e.law, ∀ A y, |Q w A y| ≤ B ∧ |F w A y| ≤ B ∧ |d w A y| ≤ B ∧
      |Fi w A y| ≤ B ∧ |bad A| ≤ B ∧
      -2 * F w A y - (c₀ * d w A y + 24 * Fi w A y + c₁ * bad A) ≤
        clockGen (fun _ => e.shift) (fun A y _ => Q w A y - d w A y) A y 0)
    (hinc : ∀ s ∈ Set.Icc (0 : ℝ) T, e.mean Fi s ≤ ε * e.mean d s)
    (hbad : ∀ s ∈ Set.Icc (0 : ℝ) T, ∑ A, clockWeight e.m s A * bad A ≤ K₀) :
    e.mean d T ≤ 2 * (∫ s in (0 : ℝ)..T, e.mean F s) + e.mean Q T + (e.mean d 0 - e.mean Q 0) +
      (c₀ + 24 * ε) * (∫ s in (0 : ℝ)..T, e.mean d s) +
      T * (c₁ * K₀ * e.law.real Set.univ) := by
  have hL0 : 0 ≤ e.law.real Set.univ := measureReal_nonneg
  have hb : ∀ (G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ),
      (∀ w A y, |Q w A y| ≤ B ∧ |F w A y| ≤ B ∧ |d w A y| ≤ B ∧ |Fi w A y| ≤ B ∧
        |bad A| ≤ B → |G w A y| ≤ (2 + |c₀| + 24 + |c₁|) * B) →
      ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ (2 + |c₀| + 24 + |c₁|) * B := fun G hG => by
    filter_upwards [hbd] with w hw A y
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hw A y
    exact hG w A y ⟨h1, h2, h3, h4, h5⟩
  set B' : ℝ := (2 + |c₀| + 24 + |c₁|) * B with hB'
  have hBB : B ≤ B' := by
    rw [hB']; nlinarith [abs_nonneg c₀, abs_nonneg c₁]
  have hQb := hb Q fun w A y h => h.1.trans hBB
  have hFb := hb F fun w A y h => h.2.1.trans hBB
  have hdb := hb d fun w A y h => h.2.2.1.trans hBB
  have hFib := hb Fi fun w A y h => h.2.2.2.1.trans hBB
  have hcdb := hb (fun w A y => c₀ * d w A y) fun w A y h => by
    rw [abs_mul, hB']
    nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg (d w A y), h.2.2.1]
  have hcdm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => c₀ * d p.1 A p.2 :=
    fun A => (hdm A).const_mul c₀
  -- the error part
  have hHm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      1 * (c₀ * d p.1 A p.2 + 24 * Fi p.1 A p.2) + 0 :=
    fun A => (((hcdm A).add ((hFim A).const_mul 24)).const_mul 1).add measurable_const
  have hHb := hb (fun w A y => 1 * (c₀ * d w A y + 24 * Fi w A y) +
      0) fun w A y h => by
    rw [hB']
    have := abs_add_le (c₀ * d w A y) (24 * Fi w A y)
    rw [abs_mul, abs_mul] at this
    simp only [one_mul, add_zero]
    have h24 : |(24 : ℝ)| = 24 := by norm_num
    rw [h24] at this
    nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg (d w A y), h.2.2.1, h.2.2.2.1,
      abs_nonneg (Fi w A y)]
  have hH : ∀ s, e.mean (fun w A y => 1 * (c₀ * d w A y + 24 * Fi w A y) +
      0) s = c₀ * e.mean d s + 24 * e.mean Fi s := by
    intro s
    have h : e.mean (fun w A y => 1 * (c₀ * d w A y + 24 * Fi w A y) + 0) s =
        1 * (e.mean (fun w A y => c₀ * d w A y) s + 24 * e.mean Fi s) +
          (∑ A, clockWeight e.m s A * 0) * e.law.real Set.univ :=
      rb_mean_lin e s 1 24 (fun _ => 0) hcdm hFim hcdb hFib
    rw [h, rb_mean_smul]
    simp
  -- the lower bound `R`
  have hRm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      -2 * (F p.1 A p.2 + (1 / 2) * (1 * (c₀ * d p.1 A p.2 + 24 * Fi p.1 A p.2) +
        0)) + -(c₁ * bad A) :=
    fun A => (((hFm A).add ((hHm A).const_mul _)).const_mul _).add measurable_const
  have hR : ∀ s, e.mean (fun w A y => -2 * (F w A y + (1 / 2) * (1 * (c₀ * d w A y +
      24 * Fi w A y) + 0)) + -(c₁ * bad A)) s =
      -2 * (e.mean F s + (1 / 2) * (c₀ * e.mean d s + 24 * e.mean Fi s)) +
        (∑ A, clockWeight e.m s A * -(c₁ * bad A)) * e.law.real Set.univ := by
    intro s
    have h : e.mean (fun w A y => -2 * (F w A y + (1 / 2) * (1 * (c₀ * d w A y +
        24 * Fi w A y) + 0)) + -(c₁ * bad A)) s =
        -2 * (e.mean F s + (1 / 2) * e.mean (fun w A y => 1 * (c₀ * d w A y +
          24 * Fi w A y) + 0) s) +
        (∑ A, clockWeight e.m s A * -(c₁ * bad A)) * e.law.real Set.univ :=
      rb_mean_lin e s (-2) (1 / 2) (fun A => -(c₁ * bad A)) hFm hHm hFb hHb
    rw [h, hH]
  have hRabs : ∀ w A y, |F w A y| ≤ B → |d w A y| ≤ B → |Fi w A y| ≤ B → |bad A| ≤ B →
      |-2 * F w A y - c₀ * d w A y - 24 * Fi w A y - c₁ * bad A| ≤ B' := by
    intro w A y h2 h3 h4 h5
    have k1 : |c₀ * d w A y| ≤ |c₀| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have k2 : |c₁ * bad A| ≤ |c₁| * B := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    rw [abs_le] at h2 h4 k1 k2 ⊢
    rw [hB']
    constructor <;> nlinarith [abs_nonneg c₀, abs_nonneg c₁]
  have hDm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => Q p.1 A p.2 - d p.1 A p.2 :=
    fun A => (hQm A).sub (hdm A)
  have hD : ∀ s, e.mean (fun w A y => Q w A y - d w A y) s = e.mean Q s - e.mean d s := by
    intro s
    have h : e.mean (fun w A y => 1 * (Q w A y + -1 * d w A y) + 0) s =
        1 * (e.mean Q s + -1 * e.mean d s) +
          (∑ A, clockWeight e.m s A * 0) * e.law.real Set.univ :=
      rb_mean_lin e s 1 (-1) (fun _ => 0) hQm hdm hQb hdb
    have heq : (fun w A y => Q w A y - d w A y) = fun w A y =>
        1 * (Q w A y + -1 * d w A y) + 0 := by
      funext w A y; ring
    rw [heq, h]
    simp; ring
  have hftc := rb_ftc_mean e (D := fun w A y => Q w A y - d w A y)
    (R := fun w A y => -2 * (F w A y + (1 / 2) * (1 * (c₀ * d w A y + 24 * Fi w A y) +
      0)) + -(c₁ * bad A)) (B := B') hDm hRm (by
      filter_upwards [hbd] with w hw A y
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw A y
      refine ⟨?_, ?_, ?_⟩
      · calc |Q w A y - d w A y| ≤ |Q w A y| + |d w A y| := abs_sub _ _
          _ ≤ B' := by rw [hB']; nlinarith [abs_nonneg c₀, abs_nonneg c₁]
      · have e1 : -2 * (F w A y + (1 / 2) * (1 * (c₀ * d w A y + 24 * Fi w A y) + 0)) +
            -(c₁ * bad A) = -2 * F w A y - c₀ * d w A y - 24 * Fi w A y - c₁ * bad A := by ring
        simp only [e1]
        exact hRabs w A y h2 h3 h4 h5
      · have e1 : -2 * (F w A y + (1 / 2) * (1 * (c₀ * d w A y + 24 * Fi w A y) + 0)) +
            -(c₁ * bad A) = -2 * F w A y - (c₀ * d w A y + 24 * Fi w A y + c₁ * bad A) := by
          ring
        simp only [e1]
        exact h6) hT
  rw [hD, hD] at hftc
  simp only [hR] at hftc
  -- integrate the lower bound
  have hFc := rb_mean_cont e hFm hFb
  have hdc := rb_mean_cont e hdm hdb
  have hRc := rb_mean_cont e hRm (hb (fun w A y => -2 * (F w A y + (1 / 2) *
      (1 * (c₀ * d w A y + 24 * Fi w A y) + 0)) + -(c₁ * bad A)) fun w A y h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have e1 : -2 * (F w A y + (1 / 2) * (1 * (c₀ * d w A y + 24 * Fi w A y) +
        0)) + -(c₁ * bad A) =
        -2 * F w A y - c₀ * d w A y - 24 * Fi w A y - c₁ * bad A := by ring
    rw [e1]
    exact hRabs w A y h2 h3 h4 h5)
  simp only [hR] at hRc
  have hlow : ∀ s ∈ Set.Icc (0 : ℝ) T,
      -2 * e.mean F s - (c₀ + 24 * ε) * e.mean d s - c₁ * K₀ * e.law.real Set.univ ≤
      -2 * (e.mean F s + (1 / 2) * (c₀ * e.mean d s + 24 * e.mean Fi s)) +
        (∑ A, clockWeight e.m s A * -(c₁ * bad A)) * e.law.real Set.univ := by
    intro s hs
    have h1 := hinc s hs
    have h2 := hbad s hs
    have h3 : ∑ A, clockWeight e.m s A * -(c₁ * bad A) =
        -(c₁ * ∑ A, clockWeight e.m s A * bad A) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 hc₁
    have h5 := mul_le_mul_of_nonneg_right h4 hL0
    nlinarith
  have iL : IntervalIntegrable (fun s => -2 * e.mean F s - (c₀ + 24 * ε) * e.mean d s -
      c₁ * K₀ * e.law.real Set.univ) volume 0 T :=
    (((hFc.const_mul (-2)).sub (hdc.const_mul _)).sub continuous_const).intervalIntegrable 0 T
  have hint := intervalIntegral.integral_mono_on hT iL (hRc.intervalIntegrable 0 T) hlow
  have hcalc : ∫ s in (0 : ℝ)..T, (-2 * e.mean F s - (c₀ + 24 * ε) * e.mean d s -
      c₁ * K₀ * e.law.real Set.univ) = -2 * (∫ s in (0 : ℝ)..T, e.mean F s) -
      (c₀ + 24 * ε) * (∫ s in (0 : ℝ)..T, e.mean d s) - T * (c₁ * K₀ * e.law.real Set.univ) := by
    have h1 : IntervalIntegrable (fun s => -2 * e.mean F s - (c₀ + 24 * ε) * e.mean d s)
        volume 0 T := ((hFc.const_mul (-2)).sub (hdc.const_mul _)).intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun s => -2 * e.mean F s) volume 0 T :=
      (hFc.const_mul (-2)).intervalIntegrable 0 T
    have h3 : IntervalIntegrable (fun s => (c₀ + 24 * ε) * e.mean d s) volume 0 T :=
      (hdc.const_mul _).intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub (f := fun s => -2 * e.mean F s - (c₀ + 24 * ε) *
      e.mean d s) (g := fun _ => c₁ * K₀ * e.law.real Set.univ) h1 intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun s => -2 * e.mean F s)
        (g := fun s => (c₀ + 24 * ε) * e.mean d s) h2 h3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hcalc] at hint
  linarith

end Assemble

/-- (45.10) for one experiment (§45.1.2): on `[0, T]` with `T ≥ 1`, `τ ≤ e^{−2T}`,
`1/(n_cp τ) ≤ e^{−T}` and (41.9) at accuracy `ε`, the mean energy `f̄(T)` is at most twice the
time integral of `V⁻¹ ∫ F^*`, the sphere variation `Z_n` over the rows with `e_i ≥ θR_n²`
(the retained rows of (45.3) at `θ = 𝓑^{−100}`), plus `‖Q_n‖₁` at `T`, the initial defect
`f̄(0) − ‖Q_n‖₁(0)`, the drift error `(24ε + 2C√θ + 120e^{−T}) ∫_0^T f̄`, in which `C√θ` is the
loss of the omitted rows, and the cost of the rows with few open copies. -/
theorem reverseBound_drift : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (e : Experiment) [IsProbabilityMeasure e.shift],
    e.law Set.univ ≤ 1 → 0 < e.M → 0 < e.τ → ∀ T : ℝ, 1 ≤ T → e.τ ≤ Real.exp (-(2 * T)) →
    1 / (e.ncp * e.τ) ≤ Real.exp (-T) → ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp →
    ∀ κc q ε : ℝ, IncidentHyp e κc q ε T → ∀ n : ℕ, (2 : ℝ) ^ n ≤ e.N →
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    e.energy T ≤ 2 * (∫ s in (0 : ℝ)..T, e.mean (fun w A y => ((e.N : ℝ) ^ 2)⁻¹ *
        ∫ x in torusBox e.N, testZ (scatW (e.state w A y)) (Finset.univ.filter fun i =>
          θ * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) n x) s) +
      e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) T +
      (e.energy 0 - e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) 0) +
      (24 * ε + 2 * C₁ * Real.sqrt θ + 120 * Real.exp (-T)) * (∫ s in (0 : ℝ)..T, e.energy s) +
      T * (24 * 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8)) *
        e.law.real Set.univ) := by
  obtain ⟨C₁, hC₁, hlow⟩ := low_rows_omitted
  refine ⟨C₁, hC₁, fun e _ hmass hM hτ0 T hT hτT hp hn₀ κc q ε hinc n hn θ hθ hθ1 => ?_⟩
  have hfin : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hncp : 0 < e.ncp := by omega
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hV : (0 : ℝ) < (e.N : ℝ) ^ 2 := by positivity
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hβτ := mul_pos hβ hτ0
  set BD : ℝ := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) with hBD
  set BF : ℝ := (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
    (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) with hBF
  have hBD0 : 0 ≤ BD := by positivity
  have hBF0 : 0 ≤ BF := by positivity
  set BB : ℝ := 256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2 + BD + BF + (e.N : ℝ) ^ 2 with hBB
  have hQ0 : (0 : ℝ) ≤ 256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2 := by positivity
  have hBB0 : 0 ≤ BB := by positivity
  have hc₁ : (0 : ℝ) ≤ 24 * (64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by positivity
  have hlow' : ∀ W : Site e.N → Site e.N → ℝ, (∀ i k, 0 ≤ W i k) →
      ∫ x in torusBox e.N, testZ W (Finset.univ.filter fun j =>
          rowEn W (siteVec e.N) j / wAlpha W j < θ * ((2 : ℝ) ^ n) ^ 2) n x ≤
        (∑ j, rowZ W (siteVec e.N) j) + C₁ * Real.sqrt θ * ∑ j, rowEn W (siteVec e.N) j :=
    fun W hW => hlow e.N W hW n hn θ hθ hθ1
  have hmain := rb_assemble e
    (Q := fun w A y => ∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) k)
    (F := fun w A y => ∫ x in torusBox e.N, ∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
      rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
      rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0)
    (d := fun w A y => transEnergy (e.state w A y))
    (Fi := fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
      if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i)
    (bad := fun A => ∑ i : Site e.N, if (openCount (e.closed A) i : ℝ) <
      e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0)
    (c₀ := 2 * C₁ * Real.sqrt θ + 120 * Real.exp (-T))
    (K₀ := (e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8)))
    hBB0 hc₁ hT0 (fun A => (rb_QF_meas e A n θ).1) (fun A => (rb_QF_meas e A n θ).2)
    (fun A => rb_trans_meas e A) (fun A => rb_F_meas e A κc q) (by
      filter_upwards [e.law_marks] with w hw
      have hw0 : ∀ x, 0 ≤ w.2 x := fun x => by
        rcases hw x with h | h <;> rw [h]
        exact (Real.exp_pos _).le
      intro A y
      have hU := rb_exp_unitary e hτ0.le hτ1.le hw0 A y
      obtain ⟨hq0, hq1⟩ := rb_boxint_le (N := e.N) (fun x => (rb_sum_bounds hU hn ∅ x).2.2.1)
        (fun x => (rb_sum_bounds hU hn ∅ x).2.2.2)
      have hsel : ∀ x, 0 ≤ (∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
          rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
          rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0) ∧
          (∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
          rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
          rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0) ≤
            256 * (e.N : ℝ) ^ 2 := fun x => by
        rw [← Finset.sum_filter]
        have h := rb_sum_bounds hU hn (Finset.univ.filter fun i => θ * ((2 : ℝ) ^ n) ^ 2 ≤
          rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i) x
        exact ⟨h.1, h.2.1⟩
      obtain ⟨hf0, hf1⟩ := rb_boxint_le (N := e.N) (fun x => (hsel x).1) (fun x => (hsel x).2)
      have hd0 : 0 ≤ transEnergy (e.state w A y) :=
        Finset.sum_nonneg fun i _ => rb_site_nonneg _ i
      have hd1 : transEnergy (e.state w A y) ≤ BD := transEnergy_le hU
      obtain ⟨hF0, hF1⟩ := rb_F_le e hncp hτ0 hτ1 hw0 A y κc q
      have hb0 : 0 ≤ ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
          e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      have hb1 : ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
          e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ≤ (e.N : ℝ) ^ 2 := by
        calc _ ≤ ∑ _i : Site e.N, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
          _ = (e.N : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
                nsmul_eq_mul]
              push_cast; ring
      have hg := rb_gen_pt e hM hτ0 hτ1 hn₀ hn hlow' hw A y
      have hη := rb_eta_pt e hncp hτ0 hτT hT hp hw0 A y κc q
      refine ⟨by rw [abs_of_nonneg hq0]; linarith, by rw [abs_of_nonneg hf0]; linarith,
        by rw [abs_of_nonneg hd0]; linarith, by rw [abs_of_nonneg hF0]; linarith,
        by rw [abs_of_nonneg hb0]; linarith, ?_⟩
      refine le_trans ?_ hg
      have h24 := mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 24)
      nlinarith) hinc.2 (fun s hs => (rb_bad_sum e hs.1 hs.2).2)
  -- normalization by `V = N²`
  have hF : ∀ s, e.mean (fun w A y => ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ x in torusBox e.N, testZ (scatW (e.state w A y)) (Finset.univ.filter fun i =>
        θ * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) n x) s =
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∫ x in torusBox e.N, ∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
        rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
        rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0) s := by
    intro s
    rw [← rb_mean_smul]
    congr 1
    funext w A y
    rw [rb_Z_eq _ hn]
    simp only [Finset.sum_filter]
    rfl
  have hQ : ∀ s, e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) s =
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∫ x in torusBox e.N,
        ∑ k, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) k) s := by
    intro s
    rw [← rb_mean_smul]
    congr 1
    funext w A y
    exact rb_Q_eq _ hn
  simp only [hF, hQ, intervalIntegral.integral_const_mul, Experiment.energy]
  have hVV : ((e.N : ℝ) ^ 2)⁻¹ * (e.N : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hV.ne'
  have h := mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hV.le)
  have key : ((e.N : ℝ) ^ 2)⁻¹ * (T * (24 * (64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) *
      ((e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8))) * e.law.real Set.univ)) =
      T * (24 * 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8)) *
        e.law.real Set.univ) := by
    field_simp
  linarith

/-! ### The sphere tests as functions on the torus -/

section TestFun

variable {N : ℕ} [NeZero N]

/-- `P_{n−1} * u` is measurable for measurable `u`. -/
private theorem rb_conv_meas1 (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) :
    Measurable (convPrev N n u) := by
  cases n with
  | zero => exact hu
  | succ m =>
    have hF : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => kerP N m r.1 r.2 * u r.2 :=
      (rb_kerP (N := N) m).1.mul (hu.comp measurable_snd)
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `P_{n−1} * u` is jointly measurable in a parameter and the point. -/
private theorem rb_conv_meas2 {X : Type*} [MeasurableSpace X] (n : ℕ) {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun p : X × (ℝ × ℝ) => convPrev N n (u p.1) p.2 := by
  cases n with
  | zero => exact hu
  | succ m =>
    have hF : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N m r.1.2 r.2 * u r.1.1 r.2 :=
      ((rb_kerP (N := N) m).1.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `|P_{n−1} * u| ≤ B` for `|u| ≤ B`. -/
private theorem rb_conv_abs (n : ℕ) {u : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ y, |u y| ≤ B)
    (x : ℝ × ℝ) : |convPrev N n u x| ≤ B := by
  cases n with
  | zero => exact hB x
  | succ m =>
    have := rb_box_finite N
    obtain ⟨-, hb, hi⟩ := rb_kerP (N := N) m
    have hki : Integrable (fun y => kerP N m x y) (volume.restrict (torusBox N)) :=
      Integrable.of_integral_ne_zero (by rw [hi x]; exact one_ne_zero)
    change |∫ y in torusBox N, kerP N m x y * u y| ≤ B
    rw [← Real.norm_eq_abs]
    calc ‖∫ y in torusBox N, kerP N m x y * u y‖ ≤ ∫ y in torusBox N, kerP N m x y * B :=
          norm_integral_le_of_norm_le (hki.mul_const B) (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb x y).1]
            exact mul_le_mul_of_nonneg_left (hB y) (hb x y).1)
      _ = B := by rw [integral_mul_const, hi x, one_mul]

/-- `Q_n` and `Z_n` of one matrix are measurable in the point and bounded by
`Σ_k 64 α_k`, and `Z_n ≥ 0`, for `R_n = 2^n ≤ N`. -/
private theorem rb_test_int (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) :
    Measurable (testQ (scatW S) n) ∧
      (∀ x, |testQ (scatW S) n x| ≤ ∑ k, 64 * wAlpha (scatW S) k) ∧
      Measurable (testZ (scatW S) sel n) ∧ (∀ x, 0 ≤ testZ (scatW S) sel n x) ∧
      ∀ x, testZ (scatW S) sel n x ≤ ∑ k, 64 * wAlpha (scatW S) k := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hQc : Continuous fun x => ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k :=
    continuous_finsetSum _ fun k _ =>
      rb_rowEn_cont (scatW S) (f := fun x => sphereTest N (2 ^ n) x) (fun j => rb_test_cont _ j) k
  have hZc : Continuous fun x => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
    continuous_finsetSum _ fun i _ => (rb_rowCent_cont (scatW S)
      (f := fun x => sphereTest N (2 ^ n) x) (fun j => rb_test_cont _ j) i).div_const _
  have hQb : ∀ x, |∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k| ≤
      ∑ k, 64 * wAlpha (scatW S) k := fun x => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => rb_rowEn_nonneg hW _ k)]
    exact Finset.sum_le_sum fun k _ => rb_rowEn_le hW (fun i j => rb_test_diff hR hn x i j) k
  have hZb : ∀ x, |∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i| ≤
      ∑ k, 64 * wAlpha (scatW S) k := fun x => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (rb_rowZ_le S _ x i).1)]
    calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i
        ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => (rb_rowZ_le S _ x i).1
      _ ≤ ∑ k, 64 * wAlpha (scatW S) k := Finset.sum_le_sum fun k _ =>
          (rb_rowZ_le S _ x k).2.trans (rb_rowEn_le hW (fun i j => rb_test_diff hR hn x i j) k)
  refine ⟨rb_conv_meas1 n hQc.measurable, rb_conv_abs n hQb, rb_conv_meas1 n hZc.measurable,
    fun x => rb_conv_nonneg n (fun y => Finset.sum_nonneg fun i _ => (rb_rowZ_le S _ y i).1) x,
    fun x => (le_abs_self _).trans (rb_conv_abs n hZb x)⟩

end TestFun

/-! ### The initial defect of (42.8) -/

section Initial

/-- The product of point masses at `0` is the point mass at `0`. -/
private theorem rb_pi_dirac (m : ℕ) :
    Measure.pi (fun _ : Fin m => Measure.dirac (0 : ℝ)) =
      Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · have : (fun _ : Fin m => (0 : ℝ)) ∈ Set.pi Set.univ s := fun i _ => h i
    rw [Set.indicator_of_mem this]
    simp [Set.indicator_of_mem (h _)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have : (fun _ : Fin m => (0 : ℝ)) ∉ Set.pi Set.univ s := fun hh => hi (hh i (Set.mem_univ i))
    rw [Set.indicator_of_notMem this]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])).symm

/-- At time zero the mixture is the state with no closed copy and no shift. -/
private theorem rb_mix_zero (m : ℕ) (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) : clockMix ν F 0 = F ∅ 0 := by
  unfold clockMix
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · have hw : clockWeight m 0 ∅ = 1 := by simp [clockWeight]
    have hl : stateLaw ν ∅ = Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      exact rb_pi_dirac m
    rw [hw, hl, one_mul, integral_dirac]
    rfl
  · intro A _ hA
    have hc : A.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hA)
    have : clockWeight m 0 A = 0 := by simp [clockWeight, zero_pow hc]
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- With no closed copy and no shift the state is `S(0)`. -/
private theorem rb_state_empty (e : Experiment) (hncp : 0 < e.ncp) (w : e.Sample) :
    e.state w ∅ 0 = e.initial w := by
  have hc : e.closed ∅ = ∅ := by simp [Experiment.closed]
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  unfold Experiment.state Experiment.initial physCopyState
  rw [hc]
  have h1 : physHam (torusHam e.N w.1) w.2 (∅ : Finset (Site e.N × Fin e.ncp))
      ((0 : Fin e.m → ℝ) ∘ e.lab) = torusHam e.N w.1 := by
    simp [physHam]
  have h2 : physAbsorb w.2 e.τ (∅ : Finset (Site e.N × Fin e.ncp)) = w.2 := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  rw [h1, h2]

/-- The mean at time zero is the expectation at `S(0)`. -/
private theorem rb_mean_zero (e : Experiment) (hncp : 0 < e.ncp)
    (G : Matrix (Site e.N) (Site e.N) ℂ → ℝ) :
    e.mean (fun w A y => G (e.state w A y)) 0 = ∫ w, G (e.initial w) ∂e.law := by
  unfold Experiment.mean
  simp only [rb_mix_zero, rb_state_empty e hncp]

/-- A state function measurable in the sample and the shifts is measurable in the sample at no
closed copy and no shift. -/
private theorem rb_meas0 (e : Experiment) {β : Type*} [MeasurableSpace β]
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 ∅ p.2) :
    Measurable fun w => G w ∅ 0 := by
  have h := hG.comp (measurable_prodMk_right (y := (0 : Fin e.m → ℝ)) (α := e.Sample))
  simp only [Function.comp_def] at h
  exact h

/-- The initial defect `f̄(0) − E‖Q_n(0)‖₁` is at most `E‖Q_n(0) − P_n * d_•(0)‖₁`, the
left side of (42.8) [eq:Y12]: `P_n` has unit mass in its first variable. -/
private theorem rb_init (e : Experiment) [IsFiniteMeasure e.law] (hncp : 0 < e.ncp)
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) :
    e.energy 0 - e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) 0 ≤
      ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
          ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law := by
  have hbox := rb_box_finite e.N
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hV : (0 : ℝ) < (e.N : ℝ) ^ 2 := by positivity
  have hVi : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := inv_nonneg.2 hV.le
  have hSE := rb_state_empty e hncp
  have hkm := (kerK_mass e.N).2
  -- the kernel part `P_n * d_•`
  have hPi : ∀ w, Integrable (fun x => ∑ j, kerP e.N n x (siteEmb j) *
      siteEnergy (e.initial w) j) (volume.restrict (torusBox e.N)) ∧
      ∫ x in torusBox e.N, ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j =
        transEnergy (e.initial w) ∧
      ∀ x, 0 ≤ ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j := by
    intro w
    have hk : ∀ j : Site e.N, Integrable (fun x => kerP e.N n x (siteEmb j) *
        siteEnergy (e.initial w) j) (volume.restrict (torusBox e.N)) := fun j =>
      (Integrable.of_integral_ne_zero
        (by rw [(hkm n 0 (siteEmb j)).2.1]; exact one_ne_zero)).mul_const _
    refine ⟨integrable_finsetSum _ fun j _ => hk j, ?_, fun x => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hkm n x (siteEmb j)).1 (rb_site_nonneg _ j)⟩
    rw [integral_finsetSum _ fun j _ => hk j, transEnergy_eq_sum_siteEnergy]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, (hkm n 0 (siteEmb j)).2.1, one_mul]
  -- pointwise: `V⁻¹ d ≤ ‖Q‖₁ + ‖Q − P d‖₁` and `‖Q − P d‖₁ ≤ ‖Q‖₁ + V⁻¹ d`
  have hpt : ∀ w, ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w) ≤
      cNorm1 e.N (testQ (scatW (e.initial w)) n) + cNorm1 e.N (fun x =>
        testQ (scatW (e.initial w)) n x - ∑ j, kerP e.N n x (siteEmb j) *
          siteEnergy (e.initial w) j) ∧
      cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x - ∑ j, kerP e.N n x (siteEmb j) *
          siteEnergy (e.initial w) j) ≤
        cNorm1 e.N (testQ (scatW (e.initial w)) n) +
          ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w) := by
    intro w
    obtain ⟨hPint, hPeq, hP0⟩ := hPi w
    obtain ⟨hQm, hQb, -⟩ := rb_test_int (e.initial w) hn ∅
    have hQi : Integrable (testQ (scatW (e.initial w)) n) (volume.restrict (torusBox e.N)) :=
      Integrable.of_bound hQm.aestronglyMeasurable _ (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hQb x)
    have hD : Integrable (fun x => testQ (scatW (e.initial w)) n x -
        ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j)
        (volume.restrict (torusBox e.N)) := hQi.sub hPint
    unfold cNorm1
    beta_reduce
    rw [← hPeq]
    constructor
    · rw [← mul_add, ← integral_add hQi.abs hD.abs]
      refine mul_le_mul_of_nonneg_left (integral_mono hPint (hQi.abs.add hD.abs) fun x => ?_) hVi
      have h1 := le_abs_self (testQ (scatW (e.initial w)) n x)
      have h2 := neg_le_abs (testQ (scatW (e.initial w)) n x -
        ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j)
      linarith
    · rw [← mul_add, ← integral_add hQi.abs hPint]
      refine mul_le_mul_of_nonneg_left (integral_mono hD.abs (hQi.abs.add hPint) fun x => ?_) hVi
      have h1 := le_abs_self (testQ (scatW (e.initial w)) n x)
      have h2 := neg_le_abs (testQ (scatW (e.initial w)) n x)
      have h3 := hP0 x
      exact abs_le.2 ⟨by linarith, by linarith⟩
  -- measurability in the sample
  have hS : ∀ i k, Measurable fun w => e.initial w i k := fun i k => by
    simpa only [hSE] using rb_meas0 e (G := fun w A y => e.state w A y i k)
      (e.state_measurable ∅ i k)
  have hdm : Measurable fun w => transEnergy (e.initial w) := by
    simpa only [hSE] using rb_meas0 e (G := fun w A y => transEnergy (e.state w A y))
      (rb_trans_meas e ∅)
  have hsite : ∀ j, Measurable fun w => siteEnergy (e.initial w) j := fun j => by
    simpa only [hSE] using rb_meas0 e (G := fun w A y => siteEnergy (e.state w A y) j)
      (rb_site_meas e ∅ j)
  have hQm : Measurable fun p : e.Sample × (ℝ × ℝ) => testQ (scatW (e.initial p.1)) n p.2 :=
    rb_conv_meas2 n (u := fun w y => ∑ i, rowEn (scatW (e.initial w)) (sphereTest e.N (2 ^ n) y) i)
      (Finset.measurable_sum _ fun i _ => (rb_row_meas (S := e.initial) hS _ i).1)
  have hPm : Measurable fun p : e.Sample × (ℝ × ℝ) =>
      ∑ j, kerP e.N n p.2 (siteEmb j) * siteEnergy (e.initial p.1) j :=
    Finset.measurable_sum _ fun j _ =>
      ((rb_kerP (N := e.N) n).1.comp (measurable_snd.prodMk measurable_const)).mul
        ((hsite j).comp measurable_fst)
  have ham : Measurable fun w => ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w) :=
    measurable_const.mul hdm
  have hbm : Measurable fun w => cNorm1 e.N (testQ (scatW (e.initial w)) n) :=
    measurable_const.mul (rb_boxint_meas (continuous_abs.measurable.comp hQm))
  have hcm : Measurable fun w => cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
      ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) :=
    measurable_const.mul (rb_boxint_meas (continuous_abs.measurable.comp (hQm.sub hPm)))
  -- bounds at the samples with nonnegative strengths
  have hgood : ∀ᵐ w ∂e.law, e.initial w ∈ unitaryGroup (Site e.N) ℂ := by
    filter_upwards [e.law_marks] with w hw
    have hw0 : ∀ x, 0 ≤ w.2 x := fun x => by
      rcases hw x with h | h <;> rw [h]
      exact (Real.exp_pos _).le
    rw [← hSE]
    exact rb_exp_unitary e hτ0 hτ1 hw0 ∅ 0
  have hai : Integrable (fun w => ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w)) e.law := by
    refine Integrable.of_bound ham.aestronglyMeasurable
      (((e.N : ℝ) ^ 2)⁻¹ * ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2))) ?_
    filter_upwards [hgood] with w hU
    have hd0 : 0 ≤ transEnergy (e.initial w) := by
      rw [transEnergy_eq_sum_siteEnergy]
      exact Finset.sum_nonneg fun i _ => rb_site_nonneg _ i
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hVi hd0)]
    exact mul_le_mul_of_nonneg_left (transEnergy_le hU) hVi
  have hbi : Integrable (fun w => cNorm1 e.N (testQ (scatW (e.initial w)) n)) e.law := by
    refine Integrable.of_bound hbm.aestronglyMeasurable (256 * (e.N : ℝ) ^ 2) ?_
    filter_upwards [hgood] with w hU
    rw [rb_Q_eq _ hn]
    obtain ⟨h0, h1⟩ := rb_boxint_le (N := e.N) (fun x => (rb_sum_bounds hU hn ∅ x).2.2.1)
      (fun x => (rb_sum_bounds hU hn ∅ x).2.2.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hVi h0)]
    calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ x in torusBox e.N,
          ∑ k, rowEn (scatW (e.initial w)) (sphereTest e.N (2 ^ n) x) k
        ≤ ((e.N : ℝ) ^ 2)⁻¹ * (256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hVi
      _ = 256 * (e.N : ℝ) ^ 2 := by field_simp
  have hci : Integrable (fun w => cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
      ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j)) e.law := by
    refine Integrable.mono' (hbi.add hai) hcm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have h0 : 0 ≤ cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
        ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) :=
      mul_nonneg hVi (setIntegral_nonneg (rb_box_meas e.N) fun x _ => abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (hpt w).2
  have hE : e.energy 0 = ∫ w, ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w) ∂e.law := by
    unfold Experiment.energy
    rw [rb_mean_zero e hncp transEnergy, integral_const_mul]
  rw [hE, rb_mean_zero e hncp (fun S => cNorm1 e.N (testQ (scatW S) n))]
  have h := integral_mono hai (hbi.add hci) fun w => (hpt w).1
  have h2 := integral_add hbi hci
  simp only [Pi.add_apply] at h
  linarith

end Initial

/-! ### The node form of `⟨A_n⟩` -/

section Node

variable (e : Experiment) {ng : ℕ}

/-- The integrand `V⁻¹ ∫ F_n^*` of (45.3) is measurable in the sample and the shifts, and at
most `256 V` at nonnegative strengths. -/
private theorem rb_Gf (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (Bs : ℝ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) :
    (∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ x in torusBox e.N, testZ (scatW (e.state p.1 A p.2)) (Finset.univ.filter fun i =>
        Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state p.1 A p.2) i) n x) ∧
    ∀ᵐ w ∂e.law, ∀ A y, |((e.N : ℝ) ^ 2)⁻¹ * ∫ x in torusBox e.N,
      testZ (scatW (e.state w A y)) (Finset.univ.filter fun i =>
        Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) n x| ≤
      256 * (e.N : ℝ) ^ 2 := by
  have hV : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  have heq : ∀ S : Matrix (Site e.N) (Site e.N) ℂ, ∫ x in torusBox e.N, testZ (scatW S)
      (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE S i) n x =
      ∫ x in torusBox e.N, ∑ i, if Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤
        rowEn (scatW S) (siteVec e.N) i / wAlpha (scatW S) i then
        rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i else 0 := fun S => by
    rw [rb_Z_eq _ hn]
    simp only [Finset.sum_filter]
    rfl
  refine ⟨fun A => ?_, ?_⟩
  · simp only [heq]
    exact measurable_const.mul (rb_QF_meas e A n _).2
  · filter_upwards [e.law_marks] with w hw
    have hw0 : ∀ x, 0 ≤ w.2 x := fun x => by
      rcases hw x with h | h <;> rw [h]
      exact (Real.exp_pos _).le
    intro A y
    have hU := rb_exp_unitary e hτ0 hτ1 hw0 A y
    rw [rb_Z_eq _ hn]
    obtain ⟨h0, h1⟩ := rb_boxint_le (N := e.N)
      (fun x => (rb_sum_bounds hU hn (Finset.univ.filter fun i =>
        Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) x).1)
      (fun x => (rb_sum_bounds hU hn (Finset.univ.filter fun i =>
        Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) x).2.1)
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hV.le) h0)]
    calc _ ≤ ((e.N : ℝ) ^ 2)⁻¹ * (256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hV.le)
      _ = 256 * (e.N : ℝ) ^ 2 := by field_simp

/-- `J_n^*(s_j)` at a fixed grid sample is measurable and bounded in the point. -/
private theorem rb_J_bd (gr : GridNodes ng) (Bs : ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N)
    (ω : e.GridΩ ng) (j : ℕ) :
    Measurable (fun x => e.retainJ gr Bs n ω j x) ∧
      ∃ B, ∀ x, |e.retainJ gr Bs n ω j x| ≤ B := by
  unfold Experiment.retainJ Experiment.retainF
  refine ⟨Finset.measurable_sum _ fun k _ => measurable_const.mul (rb_test_int _ hn _).2.2.1,
    ∑ k ∈ Finset.range j, |clockStep gr k| * ∑ i, 64 * wAlpha (scatW (e.nodeS ω k)) i,
    fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)⟩
  obtain ⟨-, -, -, h0, h1⟩ := rb_test_int (e.nodeS ω k) hn (Finset.univ.filter fun i =>
    Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.nodeS ω k) i)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (h0 x)]; exact h1 x) (abs_nonneg _)

/-- `∫_y A_n(s_j, y) = ∫_x J_n^*(s_j, x)`: `g_n` has unit mass ((45.4) [eq:FA2]). -/
private theorem rb_A_int (gr : GridNodes ng) {Bs : ℝ} (hBs : 0 < Bs) (G₀ : ℝ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) (ω : e.GridΩ ng) (j : ℕ) :
    ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω j y =
      ∫ x in torusBox e.N, e.retainJ gr Bs n ω j x := by
  have hbox := rb_box_finite e.N
  have hR : 0 < Bs ^ G₀ * 2 ^ n := mul_pos (Real.rpow_pos_of_pos hBs G₀) (by positivity)
  obtain ⟨hJm, B, hB⟩ := rb_J_bd e gr Bs hn ω j
  have hgc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      stageG e.N (Bs ^ G₀ * 2 ^ n) (p.1 - p.2) := by
    have h := (rb_lam_cont (N := e.N) hR).comp
      ((continuous_fst.sub continuous_snd).prodMk continuous_const :
        Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1 - p.2, (0 : ℝ × ℝ)))
    simp only [Function.comp_def] at h
    exact h
  have hm : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      stageG e.N (Bs ^ G₀ * 2 ^ n) (p.1 - p.2) * e.retainJ gr Bs n ω j p.2 :=
    hgc.measurable.mul (hJm.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun y x =>
      stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) * e.retainJ gr Bs n ω j x)
      ((volume.restrict (torusBox e.N)).prod (volume.restrict (torusBox e.N))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      (sphereC e.N (Bs ^ G₀ * 2 ^ n) ^ 2 * (4 / (Bs ^ G₀ * 2 ^ n) ^ 2) * B)
      (ae_of_all _ fun p => ?_)
    change ‖stageG e.N (Bs ^ G₀ * 2 ^ n) (p.1 - p.2) * e.retainJ gr Bs n ω j p.2‖ ≤ _
    obtain ⟨h0, h1⟩ : 0 ≤ stageG e.N (Bs ^ G₀ * 2 ^ n) (p.1 - p.2) ∧
        stageG e.N (Bs ^ G₀ * 2 ^ n) (p.1 - p.2) ≤
          sphereC e.N (Bs ^ G₀ * 2 ^ n) ^ 2 * (4 / (Bs ^ G₀ * 2 ^ n) ^ 2) :=
      rb_lam_bound (N := e.N) hR (p.1 - p.2) 0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h1 (hB p.2) (abs_nonneg _) (h0.trans h1)
  unfold Experiment.retainA
  rw [integral_integral_swap hint]
  congr 1
  funext x
  rw [integral_mul_const]
  have hg : ∫ y in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) = 1 := by
    simp only [← sphereLam_eq_stageG]
    exact sphereLam_integral e.N hR x
  rw [hg, one_mul]

/-- `∫ J_n^*(s_{k+1}) = ∫ J_n^*(s_k) + h_k ∫ F_n^*(s_k)`. -/
private theorem rb_J_succ (gr : GridNodes ng) (Bs : ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N)
    (ω : e.GridΩ ng) (k : ℕ) :
    ∫ x in torusBox e.N, e.retainJ gr Bs n ω (k + 1) x =
      (∫ x in torusBox e.N, e.retainJ gr Bs n ω k x) + clockStep gr k *
        ∫ x in torusBox e.N, testZ (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
          (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤
            e.physE (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) i) n x := by
  have hbox := rb_box_finite e.N
  obtain ⟨hJm, B, hB⟩ := rb_J_bd e gr Bs hn ω k
  obtain ⟨-, -, hFm, hF0, hF1⟩ := rb_test_int (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) hn
    (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤
      e.physE (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) i)
  have hJi : Integrable (fun x => e.retainJ gr Bs n ω k x) (volume.restrict (torusBox e.N)) :=
    Integrable.of_bound hJm.aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hB x)
  have hFi := Integrable.of_bound (μ := volume.restrict (torusBox e.N))
    hFm.aestronglyMeasurable _ (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hF1 x)
  have heq : (fun x => e.retainJ gr Bs n ω (k + 1) x) = fun x => e.retainJ gr Bs n ω k x +
      clockStep gr k * testZ (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
        (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤
          e.physE (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) i) n x := by
    funext x
    simp only [Experiment.retainJ, Finset.sum_range_succ]
    rfl
  rw [heq, integral_add hJi (hFi.const_mul _), integral_const_mul]

/-- The node form of (45.4): `⟨A_n(s_j)⟩ = Σ_{k<j} h_k E[V⁻¹ ∫ F_n^*](s_k)`. -/
private theorem rb_node (hν : IsProbabilityMeasure e.shift) (hmass : e.law Set.univ ≤ 1)
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (gr : GridNodes ng) {Bs : ℝ} (hBs : 0 < Bs) (G₀ : ℝ)
    {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) (j : ℕ) :
    e.retainMean hν gr Bs G₀ n j = ∑ k ∈ Finset.range j, clockStep gr k *
      e.mean (fun w A y => ((e.N : ℝ) ^ 2)⁻¹ * ∫ x in torusBox e.N,
        testZ (scatW (e.state w A y)) (Finset.univ.filter fun i =>
          Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) n x)
        (clockTime gr k) := by
  have hfin : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  have hgfin : IsFiniteMeasure (e.gridLaw hν gr) := by rw [hgl]; infer_instance
  have hsf : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have hbox := rb_box_finite e.N
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ ω.1.2 x := by
    rw [hgl]
    have hnn : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := (e.law_marks).mono fun w hw x => by
      rcases hw x with h | h <;> rw [h]
      exact (Real.exp_pos _).le
    exact Measure.quasiMeasurePreserving_fst.ae hnn
  have hIm : ∀ i, Measurable fun ω : e.GridΩ ng =>
      ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω i y := fun i =>
    ((Experiment.retainA_measurable e gr Bs G₀ n i).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (torusBox e.N))).measurable
  have hIi : ∀ i, Integrable (fun ω : e.GridΩ ng =>
      ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω i y) (e.gridLaw hν gr) := fun i => by
    refine Integrable.of_bound (hIm i).aestronglyMeasurable
      (256 * (e.N : ℝ) ^ 2 * clockTime gr i * (e.N : ℝ) ^ 2) ?_
    filter_upwards [hgood] with ω hω
    obtain ⟨h0, h1⟩ := rb_boxint_le (N := e.N)
      (fun y => (e.retainA_bounds hτ0 hτ1 gr hBs G₀ hn hω i y).1)
      (fun y => (e.retainA_bounds hτ0 hτ1 gr hBs G₀ hn hω i y).2.1)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hAint : Integrable (Function.uncurry fun (y : ℝ × ℝ) (ω : e.GridΩ ng) =>
      e.retainA gr Bs G₀ n ω j y) ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    refine Integrable.of_bound
      (Experiment.retainA_measurable e gr Bs G₀ n j).aestronglyMeasurable
      (256 * (e.N : ℝ) ^ 2 * clockTime gr j) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hgood] with p hp
    obtain ⟨h0, h1, -⟩ := e.retainA_bounds hτ0 hτ1 gr hBs G₀ hn hp j p.1
    change ‖e.retainA gr Bs G₀ n p.2 j p.1‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hI0 : ∀ ω, ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω 0 y = 0 := fun ω => by
    rw [rb_A_int e gr hBs G₀ hn ω 0]
    simp [Experiment.retainJ]
  have hdiff : ∀ k ω, (∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω (k + 1) y) -
      ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω k y = clockStep gr k *
        ∫ x in torusBox e.N, testZ (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
          (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤
            e.physE (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) i) n x := fun k ω => by
    rw [rb_A_int e gr hBs G₀ hn ω (k + 1), rb_A_int e gr hBs G₀ hn ω k,
      rb_J_succ e gr Bs hn ω k]
    ring
  have htel : ∀ ω, ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω j y =
      ∑ k ∈ Finset.range j, ((∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω (k + 1) y) -
        ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω k y) := fun ω => by
    rw [Finset.sum_range_sub (fun i => ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω i y),
      hI0, sub_zero]
  obtain ⟨hGm, hGb⟩ := rb_Gf e hτ0 hτ1 Bs hn
  unfold Experiment.retainMean Experiment.cAvg
  simp only [Set.indicator_univ]
  rw [integral_integral_swap hAint]
  simp_rw [htel]
  have hDi : ∀ k, Integrable (fun ω : e.GridΩ ng =>
      (∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω (k + 1) y) -
        ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω k y) (e.gridLaw hν gr) := fun k =>
    (hIi (k + 1)).sub (hIi k)
  rw [integral_finsetSum _ fun k _ => hDi k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hdiff, integral_const_mul]
  rw [← Experiment.node_mean e hmass hν gr hGm hGb k, integral_const_mul]
  ring

end Node

/-! ### The scale rows of §45.1.2 -/

section Rows

/-- `B^{−k}` as a real power is `(B⁻¹)^k`. -/
private theorem rb_rpow_neg {B : ℝ} (hB : 0 < B) (k : ℕ) : B ^ (-(k : ℝ)) = B⁻¹ ^ k := by
  rw [Real.rpow_neg hB.le, Real.rpow_natCast, inv_pow]

/-- `e^{T/3}/2 ≤ 2^{n_top} ≤ e^{T/3}` for `T ≥ 0`, `n_top = ⌊T/(3 log 2)⌋`. -/
private theorem rb_top_pow {T : ℝ} (hT : 0 ≤ T) :
    (2 : ℝ) ^ topIndex T ≤ Real.exp (T / 3) ∧ Real.exp (T / 3) / 2 ≤ (2 : ℝ) ^ topIndex T := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (2 : ℝ) ^ topIndex T = Real.exp (topIndex T * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  have h0 : 0 ≤ T / (3 * Real.log 2) := by positivity
  have h1 : (topIndex T : ℝ) ≤ T / (3 * Real.log 2) := Nat.floor_le h0
  have h2 : T / (3 * Real.log 2) < topIndex T + 1 := Nat.lt_floor_add_one _
  have e1 : T / (3 * Real.log 2) * Real.log 2 = T / 3 := by field_simp
  rw [hpow]
  constructor
  · refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h1 hl.le
    linarith
  · have h3 : T / 3 - Real.log 2 ≤ topIndex T * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right h2.le hl.le
      nlinarith
    calc Real.exp (T / 3) / 2 = Real.exp (T / 3 - Real.log 2) := by
          rw [Real.exp_sub, Real.exp_log two_pos]
      _ ≤ _ := Real.exp_le_exp.2 h3

/-- The scale facts for large `K` at fixed `C_T ≥ 3`: `𝓑 ≥ K` and the rows
`2A K'K e^{−K'} ≤ 𝓑^{−10}` at `K' = K/2, C_T K/3, C_T K`. -/
private theorem rb_scales (CT G₀ A₁ A₂ A₃ A₄ : ℝ) (hCT : 3 ≤ CT) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → 1 ≤ K ∧ A₁ ≤ K ∧ K ≤ boxScale K ∧
      2 * A₂ * (1 / 2 * K) * K * Real.exp (-(1 / 2 * K)) ≤ (boxScale K)⁻¹ ^ 10 ∧
      2 * A₃ * (CT / 3 * K) * K * Real.exp (-(CT / 3 * K)) ≤ (boxScale K)⁻¹ ^ 10 ∧
      2 * A₄ * (CT * K) * K * Real.exp (-(CT * K)) ≤ (boxScale K)⁻¹ ^ 10 := by
  obtain ⟨K₂, h₂⟩ := stage_scales_eventually (1 / 2) G₀ A₂ (by norm_num)
  obtain ⟨K₃, h₃⟩ := stage_scales_eventually (CT / 3) G₀ A₃ (by linarith)
  obtain ⟨K₄, h₄⟩ := stage_scales_eventually CT G₀ A₄ (by linarith)
  refine ⟨max (max K₂ K₃) (max K₄ (max A₁ (Real.exp 1))), fun K hK => ?_⟩
  have hK2 : K₂ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK3 : K₃ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK4 : K₄ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKA : A₁ ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  have he : Real.exp 1 ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos 1) he
  have hK1 : 1 ≤ K := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) he
  have hl : 1 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 he
  have hB0 : 0 < boxScale K := Real.exp_pos _
  have hB : K ≤ boxScale K := by
    unfold boxScale
    calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
      _ ≤ Real.exp (Real.log K ^ 4) := Real.exp_le_exp.2 (le_self_pow₀ hl (by norm_num))
  have hconv : boxScale K ^ (-(10 : ℝ)) = (boxScale K)⁻¹ ^ 10 := by
    have := rb_rpow_neg hB0 10
    simpa only [Nat.cast_ofNat] using this
  refine ⟨hK1, hKA, hB, ?_, ?_, ?_⟩
  · rw [← hconv]; exact (h₂ K hK2).2.2.2
  · rw [← hconv]; exact (h₃ K hK3).2.2.2
  · rw [← hconv]; exact (h₄ K hK4).2.2.2

/-- `K₁ ≤ c M/log M` for large `M`. -/
private theorem rb_ratio_large (c K₁ : ℝ) (hc : 0 < c) :
    ∃ M₁ : ℝ, ∀ M : ℝ, M₁ ≤ M → K₁ ≤ c * M / Real.log M := by
  have hev : ∀ᶠ M : ℝ in atTop, ‖Real.log M‖ ≤ c / (|K₁| + 1) * ‖M‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop (1 : ℝ)))
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨h1, h2⟩ := hM₁ M hM
  have hl : 0 < Real.log M := Real.log_pos h2
  rw [le_div_iff₀ hl]
  have hMpos : 0 < M := by linarith
  rw [Real.norm_eq_abs, abs_of_pos hl, Real.norm_eq_abs, abs_of_pos hMpos] at h1
  have h3 : (|K₁| + 1) * Real.log M ≤ c * M := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |K₁| + 1)
    calc (|K₁| + 1) * Real.log M ≤ (|K₁| + 1) * (c / (|K₁| + 1) * M) := this
      _ = c * M := by field_simp
  nlinarith [le_abs_self K₁, mul_nonneg (abs_nonneg K₁) hl.le]

/-- The copy-count tail: `T a e^{−n_cp e^{−T}/8} L ≤ η/4` for `L ≤ 1` and
`n_cp ≥ 32 T a e^T/η`. -/
private theorem rb_tail {T a L k η : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hL1 : L ≤ 1)
    (hη : 0 < η) (hk : 32 * (T * a) * Real.exp T / η ≤ k) :
    T * (a * Real.exp (-(k * Real.exp (-T) / 8)) * L) ≤ η / 4 := by
  set x := k * Real.exp (-T) / 8 with hx
  have hTa : 0 ≤ T * a := mul_nonneg hT ha
  have hxl : 4 * (T * a) / η ≤ x := by
    have h1 : 32 * (T * a) * Real.exp T / η * Real.exp (-T) / 8 ≤ x := by
      rw [hx]
      gcongr
    have h2 : 32 * (T * a) * Real.exp T / η * Real.exp (-T) / 8 = 4 * (T * a) / η := by
      rw [Real.exp_neg]
      field_simp
      ring
    linarith
  have hex : Real.exp (-x) * (1 + x) ≤ 1 := by
    have := Real.add_one_le_exp x
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos x)]
    linarith
  have hy0 : 0 ≤ T * a * Real.exp (-x) := by positivity
  have h1 : T * a * Real.exp (-x) * (η + 4 * (T * a)) ≤ T * a * η := by
    have h2 : T * a * Real.exp (-x) * (1 + 4 * (T * a) / η) ≤ T * a := by
      calc T * a * Real.exp (-x) * (1 + 4 * (T * a) / η)
          ≤ T * a * Real.exp (-x) * (1 + x) := by gcongr
        _ = T * a * (Real.exp (-x) * (1 + x)) := by ring
        _ ≤ T * a * 1 := mul_le_mul_of_nonneg_left hex hTa
        _ = T * a := mul_one _
    have h3 : T * a * Real.exp (-x) * (1 + 4 * (T * a) / η) * η =
        T * a * Real.exp (-x) * (η + 4 * (T * a)) := by
      field_simp
    nlinarith
  have key : T * a * Real.exp (-x) ≤ η / 4 := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    nlinarith
  calc T * (a * Real.exp (-x) * L) = T * a * Real.exp (-x) * L := by ring
    _ ≤ T * a * Real.exp (-x) * 1 := mul_le_mul_of_nonneg_left hL1 hy0
    _ ≤ η / 4 := by linarith

/-- The initial row: `C 2^{−n} V⁻¹ √(E F⁽⁴⁾ E d) ≤ 𝓑^{−10}/6` when `V⁻¹ E F⁽⁴⁾ ≤ e^K`,
`V⁻¹ E d ≤ C_in K`, `2^n ≥ e^K/2` and `12 C (C_in + 1) K² e^{−K/2} ≤ 𝓑^{−10}`. -/
private theorem rb_row_init {Ci Cin K V X Y P b : ℝ} (hCi : 0 < Ci) (hCin : 0 < Cin)
    (hK1 : 1 ≤ K) (hV : 0 < V) (hX : X ≤ V * Real.exp K) (hY0 : 0 ≤ Y) (hY : Y ≤ V * (Cin * K))
    (hP : Real.exp K / 2 ≤ P)
    (hR : 2 * (12 * Ci * (Cin + 1)) * (1 / 2 * K) * K * Real.exp (-(1 / 2 * K)) ≤ b) :
    Ci / (P * V) * Real.sqrt (X * Y) ≤ b / 6 := by
  set u := Real.exp (K / 2) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu2 : u ^ 2 = Real.exp K := by
    rw [hu, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  set Z := V * u * ((Cin + 1) * K) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hCK : Cin * K ≤ ((Cin + 1) * K) ^ 2 := by nlinarith
  have hXY : X * Y ≤ Z ^ 2 := by
    calc X * Y ≤ V * Real.exp K * Y := mul_le_mul_of_nonneg_right hX hY0
      _ ≤ V * Real.exp K * (V * (Cin * K)) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ V * Real.exp K * (V * ((Cin + 1) * K) ^ 2) := by gcongr
      _ = Z ^ 2 := by rw [hZ, ← hu2]; ring
  have hsq : Real.sqrt (X * Y) ≤ Z := by
    calc Real.sqrt (X * Y) ≤ Real.sqrt (Z ^ 2) := Real.sqrt_le_sqrt hXY
      _ = Z := Real.sqrt_sq hZ0
  have hexp : Real.exp (-(1 / 2 * K)) = u⁻¹ := by
    rw [hu, ← Real.exp_neg]
    congr 1
    ring
  rw [hexp] at hR
  calc Ci / (P * V) * Real.sqrt (X * Y) ≤ Ci / (P * V) * Z :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Ci * u * ((Cin + 1) * K) / P := by rw [hZ]; field_simp
    _ ≤ Ci * u * ((Cin + 1) * K) / (u ^ 2 / 2) := by
        gcongr
        rw [hu2]
        exact hP
    _ = 2 * Ci * (Cin + 1) * K * u⁻¹ := by field_simp
    _ ≤ 2 * Ci * (Cin + 1) * (K * K) * u⁻¹ := by
        gcongr
        nlinarith
    _ = 2 * (12 * Ci * (Cin + 1)) * (1 / 2 * K) * K * u⁻¹ / 6 := by ring
    _ ≤ b / 6 := by gcongr

/-- The terminal row: `C C_HG 4^n (1 + log N) e^{−T} ≤ 𝓑^{−10}/6` when `2^n ≤ e^{T/3}`,
`1 ≤ N ≤ 2e^{C_N K}`, `T = C_T K` and `6 C |C_HG| (2 + C_N) (C_T/3) K² e^{−C_T K/3} ≤ 𝓑^{−10}`. -/
private theorem rb_row_term {Ct CHG CT CN K T N P b : ℝ} (hCt : 0 < Ct) (hCT : 3 ≤ CT)
    (hCN : 0 ≤ CN) (hK1 : 1 ≤ K) (hT : T = CT * K) (hN1 : 1 ≤ N)
    (hN2 : N ≤ 2 * Real.exp (CN * K)) (hP0 : 0 ≤ P) (hP : P ≤ Real.exp (T / 3))
    (hR : 2 * (3 * Ct * |CHG| * (2 + CN)) * (CT / 3 * K) * K * Real.exp (-(CT / 3 * K)) ≤ b) :
    Ct * CHG * P ^ 2 * (1 + Real.log N) * Real.exp (-T) ≤ b / 6 := by
  have hN0 : 0 < N := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlog : 1 + Real.log N ≤ (2 + CN) * K := by
    have h1 : Real.log N ≤ Real.log 2 + CN * K := by
      calc Real.log N ≤ Real.log (2 * Real.exp (CN * K)) := Real.log_le_log hN0 hN2
        _ = Real.log 2 + CN * K := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne',
          Real.log_exp]
    have h2 := Real.log_two_lt_d9
    nlinarith
  have hP2 : P ^ 2 ≤ Real.exp (2 * T / 3) := by
    calc P ^ 2 ≤ Real.exp (T / 3) ^ 2 := pow_le_pow_left₀ hP0 hP 2
      _ = Real.exp (2 * T / 3) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hexp : Real.exp (2 * T / 3) * Real.exp (-T) = Real.exp (-(CT / 3 * K)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hT]
    ring
  have hw0 : 0 ≤ P ^ 2 * (1 + Real.log N) * Real.exp (-T) := by positivity
  have hKK : K ≤ CT / 3 * K * K := by
    have h1 : 1 ≤ CT / 3 * K := by nlinarith
    nlinarith
  calc Ct * CHG * P ^ 2 * (1 + Real.log N) * Real.exp (-T)
      = Ct * CHG * (P ^ 2 * (1 + Real.log N) * Real.exp (-T)) := by ring
    _ ≤ Ct * |CHG| * (P ^ 2 * (1 + Real.log N) * Real.exp (-T)) := by
        gcongr
        exact le_abs_self CHG
    _ ≤ Ct * |CHG| * (Real.exp (2 * T / 3) * ((2 + CN) * K) * Real.exp (-T)) := by gcongr
    _ = Ct * |CHG| * (2 + CN) * K * Real.exp (-(CT / 3 * K)) := by rw [← hexp]; ring
    _ ≤ Ct * |CHG| * (2 + CN) * (CT / 3 * K * K) * Real.exp (-(CT / 3 * K)) := by gcongr
    _ = 2 * (3 * Ct * |CHG| * (2 + CN)) * (CT / 3 * K) * K * Real.exp (-(CT / 3 * K)) / 6 := by
        ring
    _ ≤ b / 6 := by gcongr

/-- The drift rows: `(24ε + 2C b^{50} + 120e^{−T}) 2C_in K T ≤ b^{10}/2` for `b = 𝓑⁻¹`,
`ε ≤ b^{13}`, `Kb ≤ 1`, `288 C_in C_T b ≤ 1`, `24 C C_in C_T b ≤ 1`, `T = C_T K` and
`1440 C_in T K e^{−T} ≤ b^{10}`. -/
private theorem rb_row_drift {C₁ Cin CT K T ε b : ℝ} (hC₁ : 0 < C₁) (hCin : 0 < Cin)
    (hCT : 0 < CT) (hK : 0 < K) (hT : T = CT * K) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hε : ε ≤ b ^ 13) (hKb : K * b ≤ 1) (hA1 : 288 * Cin * CT * b ≤ 1)
    (hA2 : 24 * C₁ * Cin * CT * b ≤ 1)
    (hR : 2 * (720 * Cin) * T * K * Real.exp (-T) ≤ b ^ 10) :
    (24 * ε + 2 * C₁ * b ^ 50 + 120 * Real.exp (-T)) * (2 * (Cin * K) * T) ≤ b ^ 10 / 2 := by
  have hKb2 : (K * b) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hKb
  have h1 : 24 * ε * (2 * (Cin * K) * T) ≤ b ^ 10 / 6 := by
    calc 24 * ε * (2 * (Cin * K) * T) = 48 * Cin * CT * (K ^ 2 * ε) := by rw [hT]; ring
      _ ≤ 48 * Cin * CT * (K ^ 2 * b ^ 13) := by gcongr
      _ = 48 * Cin * CT * ((K * b) ^ 2 * b ^ 11) := by ring
      _ ≤ 48 * Cin * CT * (1 * b ^ 11) := by gcongr
      _ = (288 * Cin * CT * b) * b ^ 10 / 6 := by ring
      _ ≤ 1 * b ^ 10 / 6 := by gcongr
      _ = b ^ 10 / 6 := by ring
  have h2 : 2 * C₁ * b ^ 50 * (2 * (Cin * K) * T) ≤ b ^ 10 / 6 := by
    have hb : b ^ 48 ≤ b ^ 11 := pow_le_pow_of_le_one hb0.le hb1 (by norm_num)
    calc 2 * C₁ * b ^ 50 * (2 * (Cin * K) * T) = 4 * C₁ * Cin * CT * ((K * b) ^ 2 * b ^ 48) := by
          rw [hT]; ring
      _ ≤ 4 * C₁ * Cin * CT * (1 * b ^ 11) := by gcongr
      _ = (24 * C₁ * Cin * CT * b) * b ^ 10 / 6 := by ring
      _ ≤ 1 * b ^ 10 / 6 := by gcongr
      _ = b ^ 10 / 6 := by ring
  have h3 : 120 * Real.exp (-T) * (2 * (Cin * K) * T) ≤ b ^ 10 / 6 := by
    calc 120 * Real.exp (-T) * (2 * (Cin * K) * T) =
        2 * (720 * Cin) * T * K * Real.exp (-T) / 6 := by ring
      _ ≤ b ^ 10 / 6 := by gcongr
  calc (24 * ε + 2 * C₁ * b ^ 50 + 120 * Real.exp (-T)) * (2 * (Cin * K) * T)
      = 24 * ε * (2 * (Cin * K) * T) + 2 * C₁ * b ^ 50 * (2 * (Cin * K) * T) +
        120 * Real.exp (-T) * (2 * (Cin * K) * T) := by ring
    _ ≤ b ^ 10 / 6 + b ^ 10 / 6 + b ^ 10 / 6 := by linarith
    _ = b ^ 10 / 2 := by ring

end Rows

/-! ### (45.9) at one experiment and for the family -/

/-- The mesh `h₀ = η/(8D + 8)` makes the Riemann error `2 D h₀` at most `η/4`. -/
private theorem rb_mesh {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η) :
    2 * (D * (η / (8 * D + 8))) ≤ η / 4 := by
  have h8 : 0 < 8 * D + 8 := by linarith
  rw [mul_div_assoc', ← mul_div_assoc, div_le_div_iff₀ h8 (by norm_num)]
  nlinarith

/-- (45.9) [eq:FA5] at one experiment (§45.1.2): under the inputs of §45.1.1 at `T = C_T K`
and the scale rows, for every `η > 0` and every copy count past the copy-count tail there is a
mesh `h₀` with `f̄(T) − 𝓑^{−10} − η ≤ 2⟨A_{n_top}(T)⟩` on every stage grid of mesh `h₀`. -/
private theorem rb_single : ∃ C₁ Ci Ct : ℝ, 0 < C₁ ∧ 0 < Ci ∧ 0 < Ct ∧
    ∀ (e : Experiment) (Cin CHG CT CN K ε G₀ κc q : ℝ), IsShiftCutoff e.χ →
      e.law Set.univ ≤ 1 → 0 < e.M → 0 < e.τ → 3 ≤ CT → 0 ≤ CN → 0 < Cin → 1 ≤ K →
      K ≤ boxScale K → 288 * Cin * CT ≤ K → 24 * C₁ * Cin * CT ≤ K → 8 * CT ≤ K →
      2 * (12 * Ci * (Cin + 1)) * (1 / 2 * K) * K * Real.exp (-(1 / 2 * K)) ≤
        (boxScale K)⁻¹ ^ 10 →
      2 * (3 * Ct * |CHG| * (2 + CN)) * (CT / 3 * K) * K * Real.exp (-(CT / 3 * K)) ≤
        (boxScale K)⁻¹ ^ 10 →
      2 * (720 * Cin) * (CT * K) * K * Real.exp (-(CT * K)) ≤ (boxScale K)⁻¹ ^ 10 →
      e.τ ≤ Real.exp (-(2 * (CT * K))) → Real.exp (CN * K) ≤ e.N →
      (e.N : ℝ) ≤ 2 * Real.exp (CN * K) → CT / 3 ≤ CN →
      1 / (e.ncp * e.τ) ≤ Real.exp (-(CT * K)) → ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp →
      IncidentHyp e κc q ε (CT * K) → 0 ≤ ε → ε ≤ boxScale K ^ (-13 : ℝ) →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp K →
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law ≤ Cin * K →
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∑ i, scatAlpha (e.state w A y) i) (CT * K) ≤
        CHG * (Real.exp (-(CT * K)) + e.τ) →
      ∀ η : ℝ, 0 < η →
      32 * (CT * K * (24 * 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2)) * Real.exp (CT * K) / η ≤ e.ncp →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * K) →
        (toStageObs e gr K G₀).fbar (CT * K) - (boxScale K)⁻¹ ^ 10 - η ≤
          2 * (toStageObs e gr K G₀).meanA (topIndex (CT * K)) (CT * K) := by
  obtain ⟨C₁, hC₁, hdrift⟩ := reverseBound_drift
  obtain ⟨Ci, hCi, hini⟩ := sphere_initial
  obtain ⟨Ct, hCt, hter⟩ := sphere_terminal
  refine ⟨C₁, Ci, Ct, hC₁, hCi, hCt, ?_⟩
  intro e Cin CHG CT CN K ε G₀ κc q hχ hmass hM hτ0 hCT hCN hCin hK1 hKB hA1 hA2 hA3 hR2 hR3
    hR4 hτT hN1 hN2 hCTN hp hn₀ hinc hε0 hε h4 hbud hterm η hη hk
  have hν : IsProbabilityMeasure e.shift := e.shift_isProb hχ
  have hfin : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hncp : 0 < e.ncp := by omega
  have hK0 : 0 < K := by linarith
  set T := CT * K with hT
  have hT1 : 1 ≤ T := by nlinarith
  have hT0 : 0 ≤ T := by linarith
  have hBs0 : 0 < boxScale K := lt_of_lt_of_le hK0 hKB
  set b := (boxScale K)⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 hBs0
  have hKb : K * b ≤ 1 := by
    rw [hb, ← div_eq_mul_inv, div_le_one hBs0]
    exact hKB
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (hK1.trans hKB)
  have hτ1 : e.τ < 1 := lt_of_le_of_lt hτT (Real.exp_lt_one_iff.2 (by linarith))
  have hN0 : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hV : (0 : ℝ) < (e.N : ℝ) ^ 2 := by positivity
  obtain ⟨hpow1, hpow2⟩ := rb_top_pow hT0
  set n := topIndex T with hn
  have hT3 : T / 3 ≤ CN * K := by
    have h1 : CT / 3 * K ≤ CN * K := mul_le_mul_of_nonneg_right hCTN hK0.le
    have h2 : T = CT * K := hT
    linarith
  have hnN : (2 : ℝ) ^ n ≤ e.N := hpow1.trans ((Real.exp_le_exp.2 hT3).trans hN1)
  -- the retained threshold `θ = 𝓑^{−100}` and the accuracy `ε ≤ 𝓑^{−13}`
  have hθ0 : 0 < boxScale K ^ (-100 : ℝ) := Real.rpow_pos_of_pos hBs0 _
  have hθ1 : boxScale K ^ (-100 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hK1.trans hKB) (by norm_num)
  have hsθ : Real.sqrt (boxScale K ^ (-100 : ℝ)) = b ^ 50 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hBs0.le,
      show (-100 : ℝ) * (1 / 2) = -((50 : ℕ) : ℝ) by norm_num]
    exact rb_rpow_neg hBs0 50
  have hε' : ε ≤ b ^ 13 := by
    rw [← rb_rpow_neg hBs0 13, show (-((13 : ℕ) : ℝ)) = (-13 : ℝ) by norm_num]
    exact hε
  -- (45.10) for one experiment
  have hd := hdrift e hmass hM hτ0 T hT1 hτT hp hn₀ κc q ε hinc n hnN _ hθ0 hθ1
  rw [hsθ] at hd
  -- the energy on `[0, T]`
  have hE0 : e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
    unfold Experiment.energy
    rw [rb_mean_zero e hncp transEnergy]
  have hE00 : 0 ≤ e.energy 0 := by
    rw [hE0]
    exact mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun w => by
      rw [transEnergy_eq_sum_siteEnergy]
      exact Finset.sum_nonneg fun i _ => rb_site_nonneg _ i)
  have h4ε : 4 * ε * T ≤ Real.log 2 := by
    have h1 : ε * K ≤ b ^ 12 := by
      calc ε * K ≤ b ^ 13 * K := mul_le_mul_of_nonneg_right hε' hK0.le
        _ = (K * b) * b ^ 12 := by ring
        _ ≤ 1 * b ^ 12 := by gcongr
        _ = b ^ 12 := one_mul _
    have h2 : b ^ 12 ≤ b := by
      calc b ^ 12 ≤ b ^ 1 := pow_le_pow_of_le_one hb0.le hb1 (by norm_num)
        _ = b := pow_one b
    have h3 : 8 * CT * b ≤ 1 := by
      calc 8 * CT * b ≤ K * b := mul_le_mul_of_nonneg_right hA3 hb0.le
        _ ≤ 1 := hKb
    have h5 : CT * (ε * K) ≤ CT * b := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
    have h6 := Real.log_two_gt_d9
    have h7 : 4 * ε * T = 4 * (CT * (ε * K)) := by rw [hT]; ring
    linarith
  have hEs : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ 2 * (Cin * K) := fun s hs => by
    have h1 := energy_growth e hχ hncp hτ0 hτ1 hε0 hinc s hs
    have hs' : 4 * ε * s ≤ 4 * ε * T :=
      mul_le_mul_of_nonneg_left hs.2 (by linarith)
    have h2 : Real.exp (4 * ε * s) ≤ 2 := by
      calc Real.exp (4 * ε * s) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (hs'.trans h4ε)
        _ = 2 := Real.exp_log two_pos
    have h3 : e.energy 0 ≤ Cin * K := by rw [hE0]; exact hbud
    calc e.energy s ≤ Real.exp (4 * ε * s) * e.energy 0 := h1
      _ ≤ 2 * e.energy 0 := mul_le_mul_of_nonneg_right h2 hE00
      _ ≤ 2 * (Cin * K) := by linarith
  have hbd : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
    filter_upwards [e.law_marks] with w hw
    have hw0 : ∀ x, 0 ≤ w.2 x := fun x => by
      rcases hw x with h | h <;> rw [h]
      exact (Real.exp_pos _).le
    intro A y
    have hU := rb_exp_unitary e hτ0.le hτ1.le hw0 A y
    have hd0 : 0 ≤ transEnergy (e.state w A y) := by
      rw [transEnergy_eq_sum_siteEnergy]
      exact Finset.sum_nonneg fun i _ => rb_site_nonneg _ i
    rw [abs_of_nonneg hd0]
    exact transEnergy_le hU
  have hEc : Continuous fun s => e.energy s := by
    unfold Experiment.energy
    exact continuous_const.mul (rb_mean_cont e (rb_trans_meas e) hbd)
  have hIE : ∫ s in (0 : ℝ)..T, e.energy s ≤ 2 * (Cin * K) * T := by
    have h := intervalIntegral.integral_mono_on hT0 (hEc.intervalIntegrable (μ := volume) 0 T)
      (continuous_const.intervalIntegrable (μ := volume) 0 T) hEs
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith
  -- the drift rows
  have hcoef0 : 0 ≤ 24 * ε + 2 * C₁ * b ^ 50 + 120 * Real.exp (-T) := by positivity
  have hdrow := rb_row_drift hC₁ hCin (by linarith) hK0 hT hb0 hb1 hε' hKb
    ((mul_le_mul_of_nonneg_right hA1 hb0.le).trans hKb)
    ((mul_le_mul_of_nonneg_right hA2 hb0.le).trans hKb) hR4
  have hcoef : (24 * ε + 2 * C₁ * b ^ 50 + 120 * Real.exp (-T)) *
      (∫ s in (0 : ℝ)..T, e.energy s) ≤ b ^ 10 / 2 :=
    (mul_le_mul_of_nonneg_left hIE hcoef0).trans hdrow
  -- the terminal row
  have hqT := hter e CHG T hT0 hτ0 hτT hterm n hnN
  have hpw : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hpw] at hqT
  have hrowT := rb_row_term hCt hCT hCN hK1 hT (by exact_mod_cast NeZero.pos e.N) hN2
    (by positivity) hpow1 hR3
  -- the initial row
  have hinit := (rb_init e hncp hτ0.le hτ1.le hnN).trans (hini e n hnN)
  have hKT : K ≤ T / 3 := by
    have h1 : 0 ≤ (CT - 3) * K := mul_nonneg (by linarith) hK0.le
    have h2 : T = CT * K := hT
    linarith
  have h2n : Real.exp K / 2 ≤ (2 : ℝ) ^ n := by
    have h1 : Real.exp K ≤ Real.exp (T / 3) := Real.exp_le_exp.2 hKT
    linarith
  have hrowI := rb_row_init hCi hCin hK1 hV ((inv_mul_le_iff₀ hV).1 h4)
    (integral_nonneg fun w => by
      rw [transEnergy_eq_sum_siteEnergy]
      exact Finset.sum_nonneg fun i _ => rb_site_nonneg _ i)
    ((inv_mul_le_iff₀ hV).1 hbud) h2n hR2
  -- the copy-count tail
  have hL1 : e.law.real Set.univ ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hmass).trans_eq ENNReal.toReal_one
  have htail := rb_tail hT0 (by positivity : (0 : ℝ) ≤ 24 * 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2)
    hL1 hη hk
  -- the mesh
  have hD0 : 0 ≤ 2 * (e.m : ℝ) * (256 * (e.N : ℝ) ^ 2) * T := by positivity
  refine ⟨η / (8 * (2 * e.m * (256 * (e.N : ℝ) ^ 2) * T) + 8), by positivity,
    fun ng gr hgr => ?_⟩
  obtain ⟨⟨hmesh, hgT⟩, -⟩ := hgr
  have hidx : gridIdx gr T = ng := by
    rw [← hgT]
    exact gridIdx_clockTime gr le_rfl
  have hnode := rb_node e hν hmass hτ0.le hτ1.le gr hBs0 G₀ hnN ng
  obtain ⟨hGm, hGbd⟩ := rb_Gf e hτ0.le hτ1.le (boxScale K) hnN
  have hriem := Experiment.riemann_mean e hmass gr hGm hGbd (by positivity) ng le_rfl hmesh
  rw [hgT] at hriem
  have hh := rb_mesh hD0 hη
  simp only [toStageObs, hν, dite_true]
  rw [hidx, hnode]
  have habs := abs_le.1 hriem
  have hb10 : 0 < b ^ 10 := pow_pos hb0 10
  linarith [habs.1]

end Anderson2D.Variation

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The reverse bound with an input-dependent threshold -/

/-- (45.9) [eq:FA5] for a family with the inputs `ExpInputs′`. -/
theorem reverse_bound' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cin Cbox CHG G₀ : ℝ)
    (hCin : 0 < Cin) (hCbox : 0 < Cbox) (hG₀ : 500 ≤ G₀) {In : ℝ → ℝ → Type*}
    (Xof : (M CT CN : ℝ) → In M CN → Experiment) (Kof : (M CN : ℝ) → In M CN → ℝ)
    (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
    (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ) (hin : ExpInputs' χ Xof Kof eps Adm CHG κc)
    (hband : ScaleBand Kof Adm cK CK) (hcK : 0 < cK) :
    ReverseBound (realStage Xof Kof G₀) Kof Adm (realBudget Xof Kof Cin Cbox) := by
  obtain ⟨C₁, Ci, Ct, hC₁, hCi, hCt, hsingle⟩ := rb_single
  intro CT CN hCT hCN
  have hCT1 : (1 : ℝ) ≤ CT := by linarith
  obtain ⟨K₀, hK₀⟩ := rb_scales CT G₀ (max (max (288 * Cin * CT) (24 * C₁ * Cin * CT)) (8 * CT))
    (12 * Ci * (Cin + 1)) (3 * Ct * |CHG| * (2 + CN)) (720 * Cin) hCT
  obtain ⟨M₁, hM₁⟩ := hin.chi CT CN hCT1 hCN
  obtain ⟨M₂, hM₂⟩ := hin.mass CT CN hCT1 hCN
  obtain ⟨M₃, hM₃⟩ := hin.clock CT CN hCT1 hCN
  obtain ⟨M₄, hM₄⟩ := hin.side CT CN hCT1 hCN
  obtain ⟨M₅, hM₅⟩ := hin.incident CT CN hCT1 hCN
  obtain ⟨M₆, hM₆⟩ := hin.accuracy 13 CT CN hCT1 hCN
  obtain ⟨M₇, hM₇⟩ := hin.fourth CT CN hCT1 hCN
  obtain ⟨M₈, hM₈⟩ := hin.terminal CT CN hCT1 hCN
  obtain ⟨M₉, hM₉⟩ := hband
  obtain ⟨M₁₀, hM₁₀⟩ := rb_ratio_large cK K₀ hcK
  have hev : ∀ᶠ M : ℝ in atTop, M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M ∧ M₄ ≤ M ∧ M₅ ≤ M ∧ M₆ ≤ M ∧
      M₇ ≤ M ∧ M₈ ≤ M ∧ M₉ ≤ M ∧ M₁₀ ≤ M := by
    filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂, eventually_ge_atTop M₃,
      eventually_ge_atTop M₄, eventually_ge_atTop M₅, eventually_ge_atTop M₆,
      eventually_ge_atTop M₇, eventually_ge_atTop M₈, eventually_ge_atTop M₉,
      eventually_ge_atTop M₁₀] with M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM x hadm hbud η hη => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hM₀ M hM
  obtain ⟨hχe, hMpos⟩ := hM₁ M h1 x hadm
  have hmass := hM₂ M h2 x hadm
  obtain ⟨hτ0, hτT⟩ := hM₃ M h3 x hadm
  obtain ⟨hN1, hN2⟩ := hM₄ M h4 x hadm
  have hinc := hM₅ M h5 x hadm
  obtain ⟨hε0, hε⟩ := hM₆ M h6 x hadm
  have h4th := hM₇ M h7 x hadm
  have hterm := hM₈ M h8 x hadm
  obtain ⟨hKlo, -⟩ := hM₉ M h9 CN x hadm
  obtain ⟨hK1, hKA, hKB, hR2, hR3, hR4⟩ := hK₀ _ ((hM₁₀ M h10).trans hKlo)
  obtain ⟨hb1, -⟩ := hbud
  have hA1 : 288 * Cin * CT ≤ Kof M CN x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKA
  have hA2 : 24 * C₁ * Cin * CT ≤ Kof M CN x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKA
  have hA3 : 8 * CT ≤ Kof M CN x := le_trans (le_max_right _ _) hKA
  refine ⟨max (⌈Real.exp (CT * Kof M CN x) / (Xof M CT CN x).τ⌉₊ + 1)
    (max (⌈32 / (Xof M CT CN x).τ⌉₊ + 1) ⌈32 * (CT * Kof M CN x *
      (24 * 64 / Real.pi ^ 2 * ((Xof M CT CN x).N : ℝ) ^ 2)) *
        Real.exp (CT * Kof M CN x) / η⌉₊), fun ncp hncp => ?_⟩
  have hn1 : ⌈Real.exp (CT * Kof M CN x) / (Xof M CT CN x).τ⌉₊ + 1 ≤ ncp :=
    le_trans (le_max_left _ _) hncp
  have hn2 : ⌈32 / (Xof M CT CN x).τ⌉₊ + 1 ≤ ncp :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hncp
  have hn3 : ⌈32 * (CT * Kof M CN x * (24 * 64 / Real.pi ^ 2 * ((Xof M CT CN x).N : ℝ) ^ 2)) *
      Real.exp (CT * Kof M CN x) / η⌉₊ ≤ ncp :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hncp
  have hncp0 : 0 < ncp := by omega
  have hp : 1 / ((ncp : ℝ) * (Xof M CT CN x).τ) ≤ Real.exp (-(CT * Kof M CN x)) := by
    have h1 : Real.exp (CT * Kof M CN x) / (Xof M CT CN x).τ ≤ ncp :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        ⌈Real.exp (CT * Kof M CN x) / (Xof M CT CN x).τ⌉₊ ≤ ncp))
    have h2 : Real.exp (CT * Kof M CN x) ≤ ncp * (Xof M CT CN x).τ := (div_le_iff₀ hτ0).1 h1
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) h2
  have hk : 32 * (CT * Kof M CN x * (24 * 64 / Real.pi ^ 2 * ((Xof M CT CN x).N : ℝ) ^ 2)) *
      Real.exp (CT * Kof M CN x) / η ≤ (ncp : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn3)
  have hχ' : IsShiftCutoff ((Xof M CT CN x).withNcp ncp).χ := by
    change IsShiftCutoff (Xof M CT CN x).χ
    rw [hχe]
    exact hχ
  exact hsingle ((Xof M CT CN x).withNcp ncp) Cin CHG CT CN (Kof M CN x) (eps M CT CN x) G₀
    (κc M CN x) 1 hχ' hmass hMpos hτ0 hCT (by linarith) hCin hK1 hKB hA1 hA2 hA3 hR2 hR3 hR4 hτT
    hN1 hN2 (by linarith) hp hn2 (hinc ncp hncp0) hε0 hε h4th hb1 (hterm ncp hncp0) η hη hk

/-- (45.9) for the matched pair: `n₀` before the law index. -/
theorem reverse_bound'' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cin Cbox CHG G₀ : ℝ)
    (hCin : 0 < Cin) (hCbox : 0 < Cbox) (hG₀ : 500 ≤ G₀) {In : ℝ → ℝ → Type}
    (Xb : (M CT CN : ℝ) → In M CN → Experiment)
    (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M))
    (Kof : (M CN : ℝ) → In M CN → ℝ)
    (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
    (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ) (hin : SplitInputs χ Xb Cof Kof eps Adm CHG κc)
    (hband : ScaleBand Kof Adm cK CK) (hcK : 0 < cK) :
    ReverseBound (maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox))
      Kof Adm (fun _ _ _ _ => True) := by
  obtain ⟨C₁, Ci, Ct, hC₁, hCi, hCt, hsingle⟩ := rb_single
  intro CT CN hCT hCN
  have hCT1 : (1 : ℝ) ≤ CT := by linarith
  obtain ⟨K₀, hK₀⟩ := rb_scales CT G₀ (max (max (288 * Cin * CT) (24 * C₁ * Cin * CT)) (8 * CT))
    (12 * Ci * (Cin + 1)) (3 * Ct * |CHG| * (2 + CN)) (720 * Cin) hCT
  obtain ⟨M₁, hM₁⟩ := hin.chi CT CN hCT1 hCN
  obtain ⟨M₂, hM₂⟩ := hin.mass CT CN hCT1 hCN
  obtain ⟨M₃, hM₃⟩ := hin.clock CT CN hCT1 hCN
  obtain ⟨M₄, hM₄⟩ := hin.side CT CN hCT1 hCN
  obtain ⟨M₅, hM₅⟩ := hin.incident CT CN hCT1 hCN
  obtain ⟨M₆, hM₆⟩ := hin.accuracy 13 CT CN hCT1 hCN
  obtain ⟨M₇, hM₇⟩ := hin.fourth CT CN hCT1 hCN
  obtain ⟨M₈, hM₈⟩ := hin.terminal CT CN hCT1 hCN
  obtain ⟨M₉, hM₉⟩ := hband
  obtain ⟨M₁₀, hM₁₀⟩ := rb_ratio_large cK K₀ hcK
  have hev : ∀ᶠ M : ℝ in atTop, M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M ∧ M₄ ≤ M ∧ M₅ ≤ M ∧ M₆ ≤ M ∧
      M₇ ≤ M ∧ M₈ ≤ M ∧ M₉ ≤ M ∧ M₁₀ ≤ M := by
    filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂, eventually_ge_atTop M₃,
      eventually_ge_atTop M₄, eventually_ge_atTop M₅, eventually_ge_atTop M₆,
      eventually_ge_atTop M₇, eventually_ge_atTop M₈, eventually_ge_atTop M₉,
      eventually_ge_atTop M₁₀] with M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM x hadm _ η hη => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hM₀ M hM
  -- the facts that read no law, at the pair `(x, 1)`
  have hadm1 : Adm M CN x ∧ 1 ≤ 1 := ⟨hadm, le_rfl⟩
  obtain ⟨hτ0, hτT⟩ := hM₃ M h3 (x, 1) hadm1
  obtain ⟨hKlo, -⟩ := hM₉ M h9 CN x hadm
  obtain ⟨hK1, hKA, hKB, hR2, hR3, hR4⟩ := hK₀ _ ((hM₁₀ M h10).trans hKlo)
  have hA1 : 288 * Cin * CT ≤ Kof M CN x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKA
  have hA2 : 24 * C₁ * Cin * CT ≤ Kof M CN x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKA
  have hA3 : 8 * CT ≤ Kof M CN x := le_trans (le_max_right _ _) hKA
  have hτ0' : 0 < (Xb M CT CN x).τ := hτ0
  refine ⟨max (⌈Real.exp (CT * Kof M CN x) / (Xb M CT CN x).τ⌉₊ + 1)
    (max (⌈32 / (Xb M CT CN x).τ⌉₊ + 1) ⌈32 * (CT * Kof M CN x *
      (24 * 64 / Real.pi ^ 2 * ((Xb M CT CN x).N : ℝ) ^ 2)) *
        Real.exp (CT * Kof M CN x) / η⌉₊), fun ncp hncp => ?_⟩
  have hn1 : ⌈Real.exp (CT * Kof M CN x) / (Xb M CT CN x).τ⌉₊ + 1 ≤ ncp :=
    le_trans (le_max_left _ _) hncp
  have hn2 : ⌈32 / (Xb M CT CN x).τ⌉₊ + 1 ≤ ncp :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hncp
  have hn3 : ⌈32 * (CT * Kof M CN x * (24 * 64 / Real.pi ^ 2 * ((Xb M CT CN x).N : ℝ) ^ 2)) *
      Real.exp (CT * Kof M CN x) / η⌉₊ ≤ ncp :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hncp
  have hncp0 : 0 < ncp := by omega
  by_cases hB : splitBudget Xb Cof Kof Cin Cbox M CT CN x ncp
  · have hadmn : Adm M CN x ∧ 1 ≤ ncp := ⟨hadm, hncp0⟩
    obtain ⟨hχe, hMpos⟩ := hM₁ M h1 (x, ncp) hadmn
    have hmass := hM₂ M h2 (x, ncp) hadmn
    obtain ⟨hN1, hN2⟩ := hM₄ M h4 (x, ncp) hadmn
    have hinc := hM₅ M h5 (x, ncp) hadmn
    obtain ⟨hε0, hε⟩ := hM₆ M h6 (x, ncp) hadmn
    have h4th := hM₇ M h7 (x, ncp) hadmn
    have hterm := hM₈ M h8 (x, ncp) hadmn
    have hp : 1 / ((ncp : ℝ) * (Xb M CT CN x).τ) ≤ Real.exp (-(CT * Kof M CN x)) := by
      have h1 : Real.exp (CT * Kof M CN x) / (Xb M CT CN x).τ ≤ ncp :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          ⌈Real.exp (CT * Kof M CN x) / (Xb M CT CN x).τ⌉₊ ≤ ncp))
      have h2 : Real.exp (CT * Kof M CN x) ≤ ncp * (Xb M CT CN x).τ := (div_le_iff₀ hτ0').1 h1
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) h2
    have hk : 32 * (CT * Kof M CN x * (24 * 64 / Real.pi ^ 2 * ((Xb M CT CN x).N : ℝ) ^ 2)) *
        Real.exp (CT * Kof M CN x) / η ≤ (ncp : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn3)
    have hχ' : IsShiftCutoff (((splitX Xb Cof M CT CN (x, ncp)).withNcp ncp).χ) := by
      change IsShiftCutoff (splitX Xb Cof M CT CN (x, ncp)).χ
      rw [hχe]
      exact hχ
    obtain ⟨hb1, -⟩ := id hB
    obtain ⟨h₀, hh₀, hmain⟩ := hsingle ((splitX Xb Cof M CT CN (x, ncp)).withNcp ncp) Cin CHG CT CN
      (Kof M CN x) (eps M CT CN x) G₀ (κc M CN x) 1 hχ' hmass hMpos hτ0 hCT (by linarith) hCin
      hK1 hKB hA1 hA2 hA3 hR2 hR3 hR4 hτT hN1 hN2 (by linarith) hp hn2 (hinc ncp hncp0) hε0 hε
      h4th hb1 (hterm ncp hncp0) η hη hk
    refine ⟨h₀, hh₀, fun ng gr hgr => ?_⟩
    have hon : maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox) M CT CN x
        ncp ng gr = toStageObs ((splitX Xb Cof M CT CN (x, ncp)).withNcp ncp) gr (Kof M CN x) G₀ :=
      ite_eq_left ⟨hncp0, hB⟩
    rw [hon]
    exact hmain ng gr hgr
  · refine ⟨1, one_pos, fun ng gr _ => ?_⟩
    have hoff : maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox) M CT CN x
        ncp ng gr = ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩ :=
      ite_eq_right fun h => hB h.2
    rw [hoff]
    have : 0 ≤ (boxScale (Kof M CN x))⁻¹ ^ 10 :=
      pow_nonneg (inv_nonneg.2 (Real.exp_pos _).le) _
    change (0 : ℝ) - (boxScale (Kof M CN x))⁻¹ ^ 10 - η ≤ 2 * 0
    linarith

end Anderson2D.Variation
