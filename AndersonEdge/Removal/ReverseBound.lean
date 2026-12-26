module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.SphereDrift
public import AndersonEdge.Removal.SphereEnds
public import AndersonEdge.Removal.ApertureTail
public import Anderson2D.Profiles.ReverseBound

/-!
# The end of the iteration

The energy at the final time against the retained mean, from a terminal bound with the loss
`e^{gK}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant


/-- The mark strength of a regular experiment is positive. -/
private theorem rvb_sig_pos (e : Removal) [e.IsRegular] : 0 < e.sig :=
  Removal.IsRegular.sig_pos (e := e)

/-- Almost surely every strength is `0` or `σ`. -/
private theorem rvb_marks (e : Removal) [e.IsRegular] :
    ∀ᵐ w ∂e.law, ∀ x, e.str w x = 0 ∨ e.str w x = e.sig :=
  Removal.IsRegular.marks (e := e)

/-! ### Scattering matrices and copy fractions -/

section Basic

open Anderson2D.Boundary Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable {N : ℕ} [NeZero N]

/-- The entries of `S − 1 = 2i √a G √a`. -/
private theorem rvb_scat_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (x y : Site N) :
    (scatMatrix H a E 0 - 1) x y = 2 * Complex.I * ((Real.sqrt (a x) : ℝ) : ℂ) *
      scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem rvb_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- The chord distances are nonnegative. -/
private theorem rvb_chordSq_nonneg (x y : Site N) : 0 ≤ chordSq N x y :=
  le_trans (by positivity) (chordSq_ge_torusDist x y)

/-- The site energies are nonnegative. -/
private theorem rvb_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (rvb_chordSq_nonneg i j)

/-- Each row of a unitary matrix has unit norm. -/
private theorem rvb_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `Σ_j |S_ij − δ_ij|² = 2(1 − Re S_ii)` for unitary `S`. -/
private theorem rvb_alpha_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
  have hrow := rvb_row_sum hS i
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
private theorem rvb_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hsum := rvb_alpha_eq hS i
  have hdiam : ∀ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j ≤
      ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
        Finset.sum_le_sum fun j _ => hdiam j
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring

/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem rvb_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ‖S i i‖ ≤ 1 := by
  have hrow := rvb_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

/-- `d_i ≤ 32N²/π²` for unitary `S`. -/
private theorem rvb_site_le' {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) : siteEnergy S i ≤ 32 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by
  have h1 := rvb_site_le hS i
  have h2 : -1 ≤ (S i i).re := by
    have := Complex.abs_re_le_norm (S i i)
    have := rvb_diag_le hS i
    have := neg_abs_le (S i i).re
    linarith
  have h3 : 0 ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show 1 - (S i i).re ≤ 2 by linarith) h3
  have h5 : 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * 2 = 32 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by ring
  linarith

/-- `|μ| ≤ 1/(1 − |b|)` for a probability law of the shift and `|b| < 1`. -/
private theorem rvb_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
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
private theorem rvb_mean_site_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * siteEnergy S i ≤
      16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
  have hd := rvb_site_le hS i
  have hd0 := rvb_site_nonneg S i
  have hs := rvb_diag_le hS i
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
  have hμ := rvb_closeMean_le (ν := ν) hβ hb1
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
private theorem rvb_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) :
    openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem rvb_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem rvb_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyT τ A i :=
  add_nonneg hτ0 (mul_nonneg (rvb_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- `p ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem rvb_copyP_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (rvb_beta_nonneg hτ1) (rvb_copyT_nonneg hτ0 hτ1 A i)

/-- `0 ≤ ω ≤ 1` for `0 < τ ≤ 1`. -/
private theorem rvb_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := rvb_beta_nonneg hτ1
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
private theorem rvb_copyP_bounds (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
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

/-! ### One closure of an open copy -/

section CloseStep

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- The Hamiltonian after closures depends on the shifts of the closed copies only. -/
private theorem rvb_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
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
private theorem rvb_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  have hc : openCount (insert (i, k₀) A) x = openCount A x := by
    unfold openCount
    congr 1
    ext k
    simp [h]
  unfold copyT
  rw [hc]

/-- A closure at a site of strength `0` leaves the state unchanged. -/
private theorem rvb_state_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} (τ : ℝ)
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
    · rw [rvb_copyT_of_ne k₀ hx]
  unfold physCopyState
  rw [h1, h2]

/-- The rows of `S − 1` at a site of strength `0` vanish. -/
private theorem rvb_scat_row_zero (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) {i : Site N} (hi : a i = 0) (j : Site N) : (scatMatrix H a E 0 - 1) i j = 0 := by
  rw [rvb_scat_sub_one, hi]
  simp

/-- `2p(1 − p)(1 − Re s) ≤ 1 − |1 + p(s − 1)|²` for `|s| ≤ 1`. -/
private theorem rvb_b_sq {s : ℂ} (hs : ‖s‖ ≤ 1) (p : ℝ) :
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
private theorem rvb_hd {s : ℂ} (hs : ‖s‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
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
  · have hb := rvb_b_sq hs p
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
private theorem rvb_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp}
    {i : ι} (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

/-- The entry of the copy matrix: `Ŝ_{cc'} = δ_{cc'} + J_c B_{c.1 c'.1} J_{c'}`. -/
private theorem rvb_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp))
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
      rw [rvb_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [rvb_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The data energy depends only on the off-diagonal moduli. -/
private theorem rvb_dataEnergy_congr {κ : Type*} [Fintype κ] {X Y : Matrix κ κ ℂ}
    (h : ∀ c c', c ≠ c' → ‖X c c'‖ = ‖Y c c'‖) (x : κ → ℝ) :
    dataEnergy X x = dataEnergy Y x := by
  unfold dataEnergy
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc : c = c'
  · subst hc; simp
  · rw [h c c' hc]

/-- The energy of real data after the aggregate update is the copy energy of the Redheffer step
at a unit phase. -/
private theorem rvb_close_data {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (ι × Fin ncp)} {i : ι} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (S : Matrix ι ι ℂ) {z : ℂ} (hz : ‖z‖ = 1) (x : ι → ℝ) :
    dataEnergy (1 + closeAggregate S (copyP τ A i) i
        (closeGamma (copyMatrix τ A S (i, some k₀) (i, some k₀)) z)) x =
      dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (fun c => x c.1) := by
  rw [← dataEnergy_copyMatrix hτ0 hτ1.le hncp (insert (i, k₀) A)]
  refine rvb_dataEnergy_congr (fun c c' hcc => ?_) _
  have hpt : portTrans z = 0 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    simp [portTrans, this]
  have hiso : copyIso τ (insert (i, k₀) A) (i, some k₀) i = 0 := by simp [copyIso]
  by_cases hc : c = (i, some k₀)
  · subst hc
    have hc' : c' ≠ (i, some k₀) := fun h => hcc h.symm
    rw [rvb_copyMatrix_apply, Matrix.one_apply_ne hcc]
    simp only [hiso]
    simp [redheffer, hc', hpt]
  · by_cases hc' : c' = (i, some k₀)
    · subst hc'
      rw [rvb_copyMatrix_apply, Matrix.one_apply_ne hcc]
      simp only [hiso]
      simp [redheffer, hc, hpt]
    · rw [copyMatrix_close hτ0 hτ1 hncp ha S z hc hc']

omit [Fintype ι] in
/-- The squares of the entries of `J` in one column sum to `1`: `τ/t_i + n_i p_i = 1`. -/
private theorem rvb_copyIso_sq_sum {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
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
private theorem rvb_copy_row {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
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
      rw [rvb_copyMatrix_apply, Matrix.one_apply_ne hne, zero_add, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs]
      dsimp only
      rw [hwa]
      ring
  simp only [hpt, ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, rvb_copyIso_sq_sum hτ0 hτ1 A j, one_mul]

/-- The exact change of the data energy at one closure with `x_a = 0`, `|z| = 1`. -/
private theorem rvb_trace_eq {s : Matrix ι ι ℂ} (hs : s ∈ unitaryGroup ι ℂ)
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
private theorem rvb_den_eq (S : Matrix ι ι ℂ) (f : ι → EuclideanSpace ℝ (Fin d)) :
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
private theorem rvb_rowCent_apply (W : ι → ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin d)) (i : ι)
    (m : Fin d) : rowCent W f i m = ∑ j, W i j * (f j m - f i m) := by
  unfold rowCent
  change (WithLp.ofLp (∑ k, W i k • (f k - f i))) m = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- The closure identity at the aggregate level for vector data in `ℝᵈ`: the trace term `Q`
satisfies `|Q| ≤ p_i d_i` and at every unit phase `z`,
`Σ_k d_k(S') = Σ_k d_k(S) − 4 Re(γ Q) − 2|γ|² p_i² |D_i|²`. -/
private theorem rvb_close_vec {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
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
    rw [← rvb_copy_row hτ0 hτ1.le ha S (fun j => (f j m - f i m) ^ 2) (by simp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hsymT, hX]
    ring
  have hrow1 : ∀ m, ∑ c, X m c * ‖copyMatrix τ A S c (i, some k₀)‖ ^ 2 =
      copyP τ A i * rowCent (scatW S) f i m := by
    intro m
    rw [rvb_rowCent_apply]
    simp only [scatW]
    rw [← rvb_copy_row hτ0 hτ1.le ha S (fun j => f j m - f i m) (by simp)]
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
      have e0 := rvb_close_data hτ0 hτ1 hncp ha S hz (fun l => f l m)
      rw [hb] at e0
      have e1 : dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (fun c => f c.1 m) =
          dataEnergy (redheffer (copyMatrix τ A S) (i, some k₀) z) (X m) := by
        rw [hXm, dataEnergy_sub_const]
      have e2 : dataEnergy S (fun l => f l m) = dataEnergy (copyMatrix τ A S) (X m) := by
        rw [hXm, dataEnergy_sub_const (copyMatrix τ A S) (fun c => f c.1 m),
          dataEnergy_copyMatrix hτ0 hτ1.le hncp A S (fun l => f l m)]
      have e3 := rvb_trace_eq hT hTs (X m) (i, some k₀) (hXa m) hz hd'
      rw [hb, hrow1] at e3
      rw [e0, e1, e3, ← e2]
      ring
    rw [rvb_den_eq, rvb_den_eq]
    simp only [hm, Finset.sum_sub_distrib]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.mul_sum, Complex.re_sum]

end VecClose

/-! ### Integrals against a probability law -/

section Prob

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]

/-- A bounded measurable function is integrable against a finite measure. -/
private theorem rvb_int {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ a, |g a| ≤ C) :
    Integrable g ρ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]; exact hC a)

end Prob

/-! ### The closure coefficient `γ` -/

section Gamma

/-- `ϖ|γ|² = 1 + 2 Re(bγ)` at a unit phase. -/
private theorem rvb_gamma_id {b z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - b * z ≠ 0) :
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
private theorem rvb_gamma_le {b z : ℂ} (hz : ‖z‖ = 1) (hb : ‖b‖ < 1) :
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
private theorem rvb_gamma_cont {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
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
private theorem rvb_gamma_int {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y => closeGamma b (closePhase β y)) ν :=
  Integrable.of_bound (rvb_gamma_cont hb hβ).aestronglyMeasurable (2 / (1 - ‖b‖ ^ 2))
    (ae_of_all _ fun y => rvb_gamma_le (norm_closePhase hβ y) hb)

/-- `|γ|²` is integrable against a probability law of the shift for `|b| < 1`. -/
private theorem rvb_gamma_int2 {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun y => ‖closeGamma b (closePhase β y)‖ ^ 2) ν :=
  Integrable.of_bound ((rvb_gamma_cont hb hβ).norm.pow 2).aestronglyMeasurable
    ((2 / (1 - ‖b‖ ^ 2)) ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (rvb_gamma_le (norm_closePhase hβ y) hb) 2)

/-- `ϖ 𝖤|γ|² = 1 + 2 Re(bμ)` for `|b| < 1`. -/
private theorem rvb_mean_id {b : ℂ} (hb : ‖b‖ < 1) {β : ℝ} (hβ : 0 < β) :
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
  simp only [fun y => rvb_gamma_id (norm_closePhase hβ y) (hd y)]
  have hi : Integrable (fun y => b * closeGamma b (closePhase β y)) ν :=
    (rvb_gamma_int hb hβ).const_mul b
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
private theorem rvb_cent_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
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
private theorem rvb_rowEn_nonneg {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

omit [InnerProductSpace ℝ F] in
/-- `d_i ≤ B α_i` when all squared differences are at most `B`. -/
private theorem rvb_rowEn_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {X : ι → F} {B : ℝ}
    (hX : ∀ j k, ‖X j - X k‖ ^ 2 ≤ B) (i : ι) : rowEn W X i ≤ B * wAlpha W i := by
  unfold rowEn wAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hX i k) (hW i k)

/-- A row of zero weight has zero energy and zero centroid. -/
private theorem rvb_row_zero {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {i : ι}
    (h : wAlpha W i = 0) (X : ι → F) : rowEn W X i = 0 ∧ rowCent W X i = 0 := by
  have hk : ∀ k, W i k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hW i k).1 h k (Finset.mem_univ k)
  unfold rowEn rowCent
  simp [hk]

end RowData

/-! ### Real inequalities of one site -/

section Real

/-- The cancellation of the diagonal part of the drift against `2Z_i`:
`|−2Y D + 2D/α| ≤ 8(m + 1 − ω + p) d` for `Y(α − pW) = ω(1 + 2r)`, `|r| ≤ m`. -/
private theorem rvb_real_drift {α W p ω D d Y r m : ℝ} (hα : 0 < α) (hW0 : 0 ≤ W)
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
private theorem rvb_rowEn_cont (W : Site N → Site N → ℝ)
    {f : X → Site N → EuclideanSpace ℝ (Fin d)} (hf : ∀ j, Continuous fun x => f x j)
    (i : Site N) : Continuous fun x => rowEn W (f x) i := by
  unfold rowEn
  fun_prop

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The squared row centroids of continuous data are continuous. -/
private theorem rvb_rowCent_cont (W : Site N → Site N → ℝ)
    {f : X → Site N → EuclideanSpace ℝ (Fin d)} (hf : ∀ j, Continuous fun x => f x j)
    (i : Site N) : Continuous fun x => ‖rowCent W (f x) i‖ ^ 2 := by
  unfold rowCent
  fun_prop

/-- One closure of the open copy `(i, k₀)` with the fresh shift `y`, averaged over data `f`
against a finite measure `ρ`: the change of `Σ_k d_k` is
`−4 Re(γ Q̄) − 2|γ|² p_i² ∫|D_i|²` with `|Q̄| ≤ p_i ∫ d_i`. -/
private theorem rvb_step {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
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
  obtain ⟨hp0, hp1⟩ := rvb_copyP_bounds hncp hτ0 hτ1 A i hn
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
  have hQ := fun x => rvb_close_vec hτ0 hτ1 hncp ha hS hsym (f x)
    (fun m c => f x c.1 m - f x i m) (fun _ _ => rfl)
  have hQb : ∀ x, ‖∑ m : Fin d, traceQ (copyMatrix τ A S)
      (fun c => f x c.1 m - f x i m) (i, some k₀)‖ ≤ p * (B * wAlpha (scatW S) i) := fun x =>
    (hQ x).1.trans (mul_le_mul_of_nonneg_left (rvb_rowEn_le hW (hB x) i) hp0.le)
  have hQi : Integrable (fun x => ∑ m : Fin d, traceQ (copyMatrix τ A S)
      (fun c => f x c.1 m - f x i m) (i, some k₀)) ρ :=
    Integrable.of_bound hQc.aestronglyMeasurable _ (ae_of_all _ hQb)
  have hdi : Integrable (fun x => rowEn (scatW S) (f x) i) ρ :=
    rvb_int (rvb_rowEn_cont _ hf i).measurable (C := B * wAlpha (scatW S) i) fun x => by
      rw [abs_of_nonneg (rvb_rowEn_nonneg hW _ i)]
      exact rvb_rowEn_le hW (hB x) i
  have hDi : Integrable (fun x => ‖rowCent (scatW S) (f x) i‖ ^ 2) ρ :=
    rvb_int (rvb_rowCent_cont _ hf i).measurable
      (C := wAlpha (scatW S) i * (B * wAlpha (scatW S) i)) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (rvb_cent_le hW _ i).trans (mul_le_mul_of_nonneg_left
        (rvb_rowEn_le hW (hB x) i) (Finset.sum_nonneg fun k _ => hW i k))
  have hUi : Integrable (fun x => ∑ k, rowEn (scatW S) (f x) k) ρ :=
    rvb_int (continuous_finsetSum _ fun k _ => rvb_rowEn_cont _ hf k).measurable
      (C := ∑ k, B * wAlpha (scatW S) k) fun x => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => rvb_rowEn_nonneg hW _ k)]
      exact Finset.sum_le_sum fun k _ => rvb_rowEn_le hW (hB x) k
  refine ⟨∫ x, ∑ m : Fin d, traceQ (copyMatrix τ A S)
      (fun c => f x c.1 m - f x i m) (i, some k₀) ∂ρ, ?_, fun y => ?_⟩
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hdi.const_mul p) (ae_of_all _ fun x => (hQ x).1)
  · set γ := closeGamma b (closePhase β y) with hγdef
    have hz := norm_closePhase hβ y
    have hs : ‖S i i‖ ≤ 1 := rvb_diag_le hS i
    have hd : 1 - closePhase β y * b ≠ 0 := by
      have := rvb_hd hs hp0 hp1 hβ y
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

/-- The drift bound of one site `i`: with `Δ_k(y)` the
change of `Σ_l ∫ d_l` at the closure of the open copy `(i, k)` with shift `y`,
`|Σ_k 𝖤Δ_k + 2Z̄_i| ≤ 12 η_i d̄_i`, the negative square of the closure kept. -/
private theorem rvb_site {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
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
    rvb_int (rvb_rowEn_cont _ hf i).measurable (C := B * α) fun x => by
      rw [abs_of_nonneg (rvb_rowEn_nonneg hW _ i)]
      exact rvb_rowEn_le hW (hB x) i
  have hDi : Integrable (fun x => ‖rowCent (scatW S) (f x) i‖ ^ 2) ρ :=
    rvb_int (rvb_rowCent_cont _ hf i).measurable (C := α * (B * α)) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (rvb_cent_le hW _ i).trans (mul_le_mul_of_nonneg_left
        (rvb_rowEn_le hW (hB x) i) hα0)
  have hd0 : 0 ≤ dbar := integral_nonneg fun x => rvb_rowEn_nonneg hW _ i
  have hD0 : 0 ≤ Dbar := integral_nonneg fun x => sq_nonneg _
  have hDd : Dbar ≤ α * dbar := by
    rw [hDbar, hdbar, ← integral_const_mul]
    exact integral_mono hDi (hdi.const_mul α) fun x => rvb_cent_le hW _ i
  have hDα : Dbar / α ≤ dbar := by
    rcases eq_or_lt_of_le hα0 with h | h
    · rw [← h, div_zero]; exact hd0
    · rw [div_le_iff₀ h]; linarith
  have hDα0 : 0 ≤ Dbar / α := div_nonneg hD0 hα0
  have hp0 : 0 ≤ p := rvb_copyP_nonneg hτ0.le hτ1.le A i
  have hω := rvb_copyOmega_mem hτ0 hτ1.le A i
  by_cases hn : openCount A i = 0
  · have hOe : O = ∅ := Finset.card_eq_zero.1 (hOc.trans hn)
    have hη1 : 1 ≤ etaPhys ν τ A S i := by
      unfold etaPhys
      simp only [hn, lt_self_iff_false, ↓reduceIte, copyOmega, Nat.cast_zero, zero_mul]
      linarith
    rw [hOe, Finset.sum_empty, zero_add, abs_of_nonneg (by positivity)]
    nlinarith
  have hnpos : 0 < openCount A i := Nat.pos_of_ne_zero hn
  obtain ⟨hp0', hp1⟩ := rvb_copyP_bounds hncp hτ0 hτ1 A i hnpos
  have hstep := fun k (hk : (i, k) ∉ A) => rvb_step hτ0 hτ1 hncp hk hS hsym ρ hf hB hβ
  choose! Qb hQb1 hQb2 using hstep
  by_cases hα : α = 0
  · have hz := fun x => rvb_row_zero hW (hαe ▸ hα) (f x)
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
  have hs : ‖S i i‖ ≤ 1 := rvb_diag_le hS i
  have hbs : b = 1 + (p : ℂ) * (S i i - 1) := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq]
  have hαs : α = 2 * (1 - (S i i).re) := by
    rw [hαdef, ← rvb_alpha_eq hS i]; rfl
  have hϖ : p * (1 - p) * α ≤ 1 - ‖b‖ ^ 2 := by
    have := rvb_b_sq hs p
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
  have hmean := rvb_mean_id (ν := ν) hb1 hβ
  rw [← hμdef, ← hM2def] at hmean
  have hμe : μ = ∫ z, closeGamma b (closePhase (copyBeta τ ncp) z) ∂ν := by
    simp only [hμdef, closeMean, hb1.ne, ↓reduceIte]
  have hgi := rvb_gamma_int (ν := ν) hb1 hβ
  have hgi2 := rvb_gamma_int2 (ν := ν) hb1 hβ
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
  have hA2 := rvb_real_drift hαpos (hW i i) hWα hp0 (by linarith) hω.1 hω.2 hD0 hDd hr hY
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
private theorem rvb_agg_zero {S : Matrix (Site N) (Site N) ℂ} (hsym : Sᵀ = S) {i : Site N}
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
private theorem rvb_sum_open (A : Finset (Site N × Fin ncp)) (g : Site N × Fin ncp → ℝ) :
    ∑ c ∈ Finset.univ \ A, g c =
      ∑ i, ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A), g (i, k) := by
  have e : Finset.univ \ A = Finset.univ.filter (fun c => c ∉ A) := by
    ext c; simp
  rw [e, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

omit [NeZero N] in
/-- A symmetric matrix stays symmetric after closures. -/
private theorem rvb_physHam_symm {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    (σ' : Site N → ℝ) (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (physHam H σ' A y)ᵀ = physHam H σ' A y := by
  simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]

/-- The physical state after the closure of the open copy `(i, k)` with shift `z` is the
aggregate update of the state before. -/
private theorem rvb_phys_insert {c₀ : ℝ} {H : Matrix (Site N) (Site N) ℝ} {σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hadm : PhysAdm c₀ H σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) {i : Site N} {k : Fin ncp} (ha : (i, k) ∉ A) (z : ℝ) :
    physCopyState H σ' τ (insert (i, k) A) (Function.update y (i, k) z) E =
      1 + closeAggregate (physCopyState H σ' τ A y E) (copyP τ A i) i
        (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState H σ' τ A y E - 1) i i)
          (closePhase (copyBeta τ ncp) z)) := by
  have hτ0 := hadm.tau_pos
  have hτ1 := hadm.tau_lt
  have hncp := hadm.ncp_pos
  have hσ0 : ∀ x, 0 ≤ σ' x := fun x => by
    rcases hadm.marks x with h | h <;> rw [h]
    exact hadm.sigma_pos.le
  have habs : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x =>
    mul_nonneg (hσ0 x) (rvb_copyT_nonneg hτ0.le hτ1.le A x)
  have hS : physCopyState H σ' τ A y E ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup (rvb_physHam_symm hadm.symm σ' A y) habs E (hadm.inv A y)
  have hsym : (physCopyState H σ' τ A y E)ᵀ = physCopyState H σ' τ A y E :=
    scatMatrix_transpose (rvb_physHam_symm hadm.symm σ' A y) _ _ _
  have hyA : physCopyState H σ' τ A (Function.update y (i, k) z) E =
      physCopyState H σ' τ A y E := by
    unfold physCopyState
    rw [rvb_physHam_congr _ _ (fun c hc => Function.update_of_ne
      (fun h => ha (by rw [← h]; exact hc)) _ _)]
  rcases hadm.marks i with h0 | hσ
  · rw [rvb_state_zero τ k h0, hyA, rvb_agg_zero hsym]
    intro j
    exact rvb_scat_row_zero _ _ E (by simp [physAbsorb, h0]) j
  · have hσi : 0 < σ' i := hσ ▸ hadm.sigma_pos
    have hn : 0 < openCount A i := Finset.card_pos.2 ⟨k, by simp [ha]⟩
    obtain ⟨hp0, hp1⟩ := rvb_copyP_bounds hncp hτ0 hτ1 A i hn
    have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
    have hd : 1 - closePhase (copyBeta τ ncp) (Function.update y (i, k) z (i, k)) *
        (1 + (copyP τ A i : ℂ) *
          (physCopyState H σ' τ A (Function.update y (i, k) z) E - 1) i i) ≠ 0 := by
      rw [hyA, Function.update_self, Matrix.sub_apply, Matrix.one_apply_eq]
      exact rvb_hd (rvb_diag_le hS i) hp0 hp1 hβ z
    have := (physCopyState_insert hτ0 hτ1 hncp hσi ha (Function.update y (i, k) z) E
      (hadm.inv A _) hd).2
    rwa [hyA, Function.update_self] at this

end Phys

/-! ### The drift at a physical state and on the experiment -/

section PhysDrift

variable {N : ℕ} [NeZero N] {ncp : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {d : ℕ}

/-- The drift of `Σ_k ∫ d_k(f)` at an admissible physical state:
`|𝓛 Σ_k d̄_k + 2 Σ_i Z̄_i| ≤ 12 Σ_i η_i d̄_i` for data `f` averaged over a finite measure. -/
private theorem rvb_phys {c₀ : ℝ} {H : Matrix (Site N) (Site N) ℝ} {σ' : Site N → ℝ}
    {σ τ E Astar : ℝ} {A : Finset (Site N × Fin ncp)} (hadm : PhysAdm c₀ H σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → Site N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ j, Continuous fun x => f x j) {B : ℝ} (hB : ∀ x j k, ‖f x j - f x k‖ ^ 2 ≤ B) :
    |physGen ν (fun A' y' => ∫ x, ∑ k, rowEn (scatW (physCopyState H σ' τ A' y' E))
        (f x) k ∂ρ) A y +
        2 * ∑ i, (∫ x, ‖rowCent (scatW (physCopyState H σ' τ A y E)) (f x) i‖ ^ 2
          ∂ρ) / scatAlpha (physCopyState H σ' τ A y E) i| ≤
      12 * ∑ i, etaPhys ν τ A (physCopyState H σ' τ A y E) i *
        ∫ x, rowEn (scatW (physCopyState H σ' τ A y E)) (f x) i ∂ρ := by
  have hτ0 := hadm.tau_pos
  have hτ1 := hadm.tau_lt
  have hncp := hadm.ncp_pos
  have hσ0 : ∀ x, 0 ≤ σ' x := fun x => by
    rcases hadm.marks x with h | h <;> rw [h]
    exact hadm.sigma_pos.le
  have habs : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x =>
    mul_nonneg (hσ0 x) (rvb_copyT_nonneg hτ0.le hτ1.le A x)
  have hS : physCopyState H σ' τ A y E ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup (rvb_physHam_symm hadm.symm σ' A y) habs E (hadm.inv A y)
  have hsym : (physCopyState H σ' τ A y E)ᵀ = physCopyState H σ' τ A y E :=
    scatMatrix_transpose (rvb_physHam_symm hadm.symm σ' A y) _ _ _
  set G := fun A' y' => ∫ x, ∑ k, rowEn (scatW (physCopyState H σ' τ A' y' E))
    (f x) k ∂ρ with hGdef
  have hsite := fun i => rvb_site hτ0 hτ1 hncp (A := A) i (by linarith [hadm.small_p i]) hS hsym
    ρ hf hB ν (fun k z => G (insert (i, k) A) (Function.update y (i, k) z) - G A y)
    (fun k hk z => by simp only [hGdef]; rw [rvb_phys_insert hadm y hk z])
  have hG : physGen ν G A y = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => (i, k) ∉ A),
      ∫ z, (G (insert (i, k) A) (Function.update y (i, k) z) - G A y) ∂ν :=
    rvb_sum_open A _
  rw [hG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (hsite i).trans_eq (by ring)

end PhysDrift

section ExpDich

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem rvb_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

private theorem rvb_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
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

private theorem rvb_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- A singular argument has a kernel vector vanishing where the absorption is positive. -/
private theorem rvb_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [rvb_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    rvb_realForm_im _ hR, rvb_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- If one argument after closures is singular, every argument is singular. -/
private theorem rvb_dich {ncp : ℕ} {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ' : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ' x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (E : ℝ)
    {A' : Finset (Site N × Fin ncp)} {y' : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ' A' y') (physAbsorb σ' τ A') E 0).det)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    ¬ IsUnit (scatArg (physHam H σ' A y) (physAbsorb σ' τ A) E 0).det := by
  have hpt : (physHam H σ' A' y')ᵀ = physHam H σ' A' y' := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ' τ A' x := fun x =>
    mul_nonneg (hσ x) (rvb_copyT_nonneg hτ0.le hτ1 A' x)
  obtain ⟨v, hv, hMv, hva⟩ := rvb_kernel hpt ha E h
  have hv0 : ∀ x, σ' x ≠ 0 → v x = 0 := by
    intro x hx
    have ht : 0 < copyT τ A' x := by
      have := mul_nonneg (rvb_beta_nonneg (ncp := ncp) hτ1)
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
private lemma rvb_relabel (e : Removal) (ν : Measure ℝ)
    (G : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    ∑ a ∈ Aᶜ, ∫ z, (G (e.closed (insert a A)) ((Function.update y a z) ∘ e.lab) -
        G (e.closed A) (y ∘ e.lab)) ∂ν =
      physGen ν G (e.closed A) (y ∘ e.lab) := by
  unfold physGen
  refine Finset.sum_equiv e.lab.symm (fun a => ?_) (fun a _ => ?_)
  · simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and, Removal.closed,
      Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  · simp only [Removal.closed, Finset.map_insert, Equiv.coe_toEmbedding,
      Function.update_comp_equiv]

/-- The drift of `Σ_k ∫ d_k(f)` on the experiment, at every state of a marked sample, once
`n_cp ≥ 32/τ`: `|𝓛 Σ_k d̄_k + 2 Σ_i Z̄_i| ≤ 12 Σ_i η_i d̄_i`. -/
private theorem rvb_exp_drift (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hn₀ : ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp) {w : e.Ω}
    (hw : ∀ x, e.str w x = 0 ∨ e.str w x = e.sig) (ρ : Measure X) [IsFiniteMeasure ρ]
    {f : X → Site e.N → EuclideanSpace ℝ (Fin d)} (hf : ∀ j, Continuous fun x => f x j)
    {B : ℝ} (hB : ∀ x j k, ‖f x j - f x k‖ ^ 2 ≤ B) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    |clockGen (fun _ => e.shift) (fun A' y' _ =>
        ∫ x, ∑ k, rowEn (scatW (e.state w A' y')) (f x) k ∂ρ) A y 0 +
        2 * ∑ i, (∫ x, ‖rowCent (scatW (e.state w A y)) (f x) i‖ ^ 2 ∂ρ) /
          scatAlpha (e.state w A y) i| ≤
      12 * ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * ∫ x, rowEn (scatW (e.state w A y)) (f x) i ∂ρ := by
  have hncp : 0 < e.ncp := by omega
  have hσ : 0 < e.sig := rvb_sig_pos e
  have hA : 0 < e.Astar := Removal.IsRegular.astar_pos (e := e)
  have hσ' : ∀ x, 0 ≤ e.str w x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact hσ.le
  have hsymm : (e.ham w)ᵀ = e.ham w := Removal.IsRegular.symm (e := e) w
  by_cases hinv : ∀ (A' : Finset e.Lab) (y' : e.Lab → ℝ),
      IsUnit (scatArg (physHam (e.ham w) (e.str w) A' y') (physAbsorb (e.str w) e.τ A') e.E 0).det
  · have hp : ∀ (A' : Finset e.Lab) (i : Site e.N), copyP e.τ A' i ≤ 1 / 32 := by
      intro A' i
      refine (copyP_le hτ0 hτ1.le hncp A' i).trans ?_
      have h1 : 32 / e.τ ≤ e.ncp := by
        have := Nat.le_ceil (32 / e.τ)
        have h2 : (⌈32 / e.τ⌉₊ : ℝ) ≤ e.ncp := by exact_mod_cast (by omega : _ ≤ e.ncp)
        linarith
      rw [div_le_iff₀ hτ0] at h1
      exact one_div_le_one_div_of_le (by norm_num) h1
    have hP : PhysAdm (copyBeta e.τ e.ncp / (e.Astar / e.sig)) (e.ham w) (e.str w)
        e.sig e.τ e.E e.Astar (e.closed A) :=
      ⟨hsymm, hncp, hτ0, hτ1, hσ, hA, hw, le_rfl, fun i => hp _ i, hinv⟩
    have h1 := rvb_phys hP (y ∘ e.lab) e.shift ρ hf hB
    have hη : ∀ i, etaPhys e.shift e.τ (e.closed A) (e.state w A y) i =
        ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i := by
      intro i
      unfold etaPhys Removal.copyMean
      split_ifs <;> simp [Removal.state]
    have h3 : clockGen (fun _ => e.shift) (fun A' y' _ =>
        ∫ x, ∑ k, rowEn (scatW (e.state w A' y')) (f x) k ∂ρ) A y 0 =
        physGen e.shift (fun A'' y'' => ∫ x, ∑ k, rowEn (scatW (physCopyState
          (e.ham w) (e.str w) e.τ A'' y'' e.E)) (f x) k ∂ρ) (e.closed A) (y ∘ e.lab) :=
      rvb_relabel e e.shift (fun A'' y'' => ∫ x, ∑ k, rowEn (scatW (physCopyState
        (e.ham w) (e.str w) e.τ A'' y'' e.E)) (f x) k ∂ρ) A y
    rw [h3]
    simp only [← hη]
    exact h1
  · push Not at hinv
    obtain ⟨A', y', h'⟩ := hinv
    have hsing : ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ), e.state w A y = 1 := fun A y =>
      rvb_scat_singular _ _ _ (rvb_dich hsymm hσ' hτ0 hτ1.le e.E h' (e.closed A) (y ∘ e.lab))
    have hW1 : scatW (1 : Matrix (Site e.N) (Site e.N) ℂ) = fun _ _ => (0 : ℝ) := by
      funext i j; simp [scatW]
    simp only [hsing, hW1]
    simp [clockGen, rowEn, rowCent]

end ExpDrift

/-! ### The kernels `P_n` as probability densities -/

section Kernel

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The chord coordinates are continuous. -/
private theorem rvb_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

omit [NeZero N] in
/-- `λ_R(x − y)` is jointly continuous for `R > 0`. -/
private theorem rvb_lam_cont {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := rvb_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

omit [NeZero N] in
/-- `λ_R(x − y) = λ_R(y − x)`. -/
private theorem rvb_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ 4c_R²/R²`. -/
private theorem rvb_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x − y) = 1`. -/
private theorem rvb_lam_int2 {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [rvb_lam_symm R x]
  exact sphereLam_integral N hR x

omit [NeZero N] in
private theorem rvb_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

omit [NeZero N] in
private theorem rvb_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem rvb_kerP (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := rvb_box_finite N
  induction n with
  | zero =>
    refine ⟨(rvb_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := rvb_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using rvb_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((rvb_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (rvb_box_meas N) fun y _ =>
          mul_nonneg (rvb_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((rvb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (rvb_lam_bound hR x y).1]
              exact (rvb_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (rvb_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (rvb_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((rvb_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rvb_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (rvb_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (rvb_lam_bound hR x y).1 (rvb_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, rvb_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((rvb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rvb_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (rvb_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (rvb_lam_bound hR x r.2).1 (rvb_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact rvb_lam_int2 hR x

/-- `P_n` has unit mass in its first variable. -/
private theorem rvb_kerP_left (n : ℕ) (z : ℝ × ℝ) : ∫ x in torusBox N, kerP N n x z = 1 := by
  have := rvb_box_finite N
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    obtain ⟨hm, hb, -⟩ := rvb_kerP (N := N) n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hint : Integrable (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
        (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((rvb_lam_cont hR).measurable.mul
          (hm.comp (measurable_snd.prodMk measurable_const))).aestronglyMeasurable
      · change ‖sphereLam N (2 ^ (n + 1)) r.1 r.2 * kerP N n r.2 z‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rvb_lam_bound hR r.1 r.2).1
          (hb r.2 z).1)]
        exact mul_le_mul (rvb_lam_bound hR r.1 r.2).2 (hb r.2 z).2 (hb r.2 z).1
          (le_trans (rvb_lam_bound hR r.1 r.2).1 (rvb_lam_bound hR r.1 r.2).2)
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

/-- `∫_{[0,N)²} (P_{n−1} * u) = ∫_{[0,N)²} u` for bounded measurable `u`. -/
private theorem rvb_conv_int (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) : ∫ x in torusBox N, convPrev N n u x = ∫ x in torusBox N, u x := by
  cases n with
  | zero => rfl
  | succ m =>
    have := rvb_box_finite N
    obtain ⟨hm, hb, -⟩ := rvb_kerP (N := N) m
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
    simp only [integral_mul_const, rvb_kerP_left, one_mul]

/-- `P_{n−1} * u ≥ 0` for `u ≥ 0`. -/
private theorem rvb_conv_nonneg (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ m =>
    exact setIntegral_nonneg (rvb_box_meas N) fun y _ =>
      mul_nonneg ((rvb_kerP (N := N) m).2.1 x y).1 (hu y)

end Kernel

section SphereData

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The sphere test is continuous in its centre. -/
private theorem rvb_test_cont (R : ℝ) (i : Site N) :
    Continuous fun x' => sphereTest N R x' i := by
  unfold sphereTest stereo
  have hc := rvb_chordVec_cont N
  refine Continuous.smul (?_ : Continuous fun x' : ℝ × ℝ =>
    sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x')‖ ^ 2))
    ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp (continuous_pi fun k => ?_))
  · exact continuous_const.div (by fun_prop) fun _ => by positivity
  · split_ifs with hk
    · exact continuous_const.mul ((continuous_apply (⟨k, hk⟩ : Fin 4)).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).comp (by fun_prop)))
    · fun_prop

/-- `|f(i) − f(j)|² ≤ 64` for the sphere test at `0 < R ≤ N`. -/
private theorem rvb_test_diff {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x' : ℝ × ℝ) (i j : Site N) :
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
private theorem rvb_intOn {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

end SphereData

/-! ### Measurability on the experiment -/

section Meas

variable {α : Type*} [MeasurableSpace α]

/-- The determinant of a matrix with measurable entries is measurable. -/
private theorem rvb_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The inverse of a matrix with measurable entries has measurable entries. -/
private theorem rvb_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (rvb_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine rvb_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

variable {N : ℕ} [NeZero N]

/-- Entrywise measurability of the argument and of the resolvent at `ξ = 0`. -/
private theorem rvb_meas_res (H : α → Matrix (Site N) (Site N) ℝ) (a : α → Site N → ℝ)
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
  exact rvb_meas_inv _ hA i j

end Meas

section ExpMeas

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Removal)

/-- The current inverse is entrywise measurable in the sample and the shifts. -/
private theorem rvb_resolvent_meas [e.IsRegular] (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 i j :=
  rvb_meas_res _ _ e.E (e.ham_measurable A) (e.absorb_measurable A) i j

/-- The site energies of the state are measurable. -/
private theorem rvb_site_meas [e.IsRegular] (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  unfold siteEnergy scatW
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((e.state_measurable A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The transmission energy of the state is measurable. -/
private theorem rvb_trans_meas [e.IsRegular] (A : Finset (Fin e.m)) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp only [transEnergy_eq_sum_siteEnergy]
  exact Finset.measurable_sum _ fun i _ => rvb_site_meas e A i

/-- The integrand of the incident bound is measurable. -/
private theorem rvb_F_meas [e.IsRegular] [SFinite e.shift] (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (rvb_site_meas e A i)
  have hμ : Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
    unfold Removal.copyMean
    split_ifs
    · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
      exact measurable_const.add (measurable_const.mul
        ((e.state_measurable A i i).sub measurable_const))
    · exact measurable_const
  refine hμ.norm.add (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le (measurable_const.mul (rvb_resolvent_meas e A i i).norm)
    measurable_const

end ExpMeas

/-! ### Means on the experiment -/

section Means

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Removal) [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]

/-- The clock weights are nonnegative at nonnegative times. -/
private theorem rvb_cw_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

omit [IsFiniteMeasure e.law] in
/-- Each state law is a probability law. -/
private theorem rvb_stateLaw_prob (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

omit [IsFiniteMeasure e.law] in
/-- A measurable bounded function of the shifts is integrable against a state law. -/
private theorem rvb_int_y (A : Finset (Fin e.m)) {g : (Fin e.m → ℝ) → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ y, |g y| ≤ B) : Integrable g (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := rvb_stateLaw_prob e A
  exact rvb_int hg hb

omit [IsFiniteMeasure e.law] in
/-- The shift average of a jointly measurable state function is measurable in the sample. -/
private theorem rvb_meas_w {G : e.Ω → (Fin e.m → ℝ) → ℝ}
    (hm : Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 p.2) (A : Finset (Fin e.m)) :
    Measurable fun w => ∫ y, G w y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have := rvb_stateLaw_prob e A
  exact (StronglyMeasurable.integral_prod_right (f := fun w y => G w y)
    hm.stronglyMeasurable).measurable

/-- The mixture at a sample of a measurable, almost surely bounded state function is
integrable in the sample. -/
private theorem rvb_mix_int (s : ℝ) {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    {B : ℝ} (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    Integrable (fun w => clockMix (fun _ => e.shift) (G w) s) e.law := by
  have hmeas : Measurable fun w => clockMix (fun _ => e.shift) (G w) s := by
    unfold clockMix
    exact Finset.measurable_sum _ fun A _ => measurable_const.mul (rvb_meas_w e (hm A) A)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ A, |clockWeight e.m s A| * B) ?_
  filter_upwards [hb] with w hw
  unfold clockMix
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  have := rvb_stateLaw_prob e A
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
    (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
  rwa [probReal_univ, mul_one] at h

/-- The mean of `a (G₁ + b G₂) + k(A)` for measurable, almost surely bounded `G₁`, `G₂`. -/
private theorem rvb_mean_lin (s a b : ℝ) {G₁ G₂ : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (k : Finset (Fin e.m) → ℝ)
    (hm₁ : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G₁ p.1 A p.2)
    (hm₂ : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G₂ p.1 A p.2) {B : ℝ}
    (hb₁ : ∀ᵐ w ∂e.law, ∀ A y, |G₁ w A y| ≤ B) (hb₂ : ∀ᵐ w ∂e.law, ∀ A y, |G₂ w A y| ≤ B) :
    e.mean (fun w A y => a * (G₁ w A y + b * G₂ w A y) + k A) s =
      a * (e.mean G₁ s + b * e.mean G₂ s) +
        (∑ A, clockWeight e.m s A * k A) * e.law.real Set.univ := by
  unfold Removal.mean
  have hpt : ∀ᵐ w ∂e.law, clockMix (fun _ => e.shift)
      (fun A y => a * (G₁ w A y + b * G₂ w A y) + k A) s =
      a * (clockMix (fun _ => e.shift) (G₁ w) s + b * clockMix (fun _ => e.shift) (G₂ w) s) +
        ∑ A, clockWeight e.m s A * k A := by
    filter_upwards [hb₁, hb₂] with w hw₁ hw₂
    unfold clockMix
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have := rvb_stateLaw_prob e A
    have i₁ : Integrable (fun y => G₁ w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) :=
      rvb_int_y e A ((hm₁ A).comp (measurable_const.prodMk measurable_id)) (hw₁ A)
    have i₂ : Integrable (fun y => G₂ w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) :=
      rvb_int_y e A ((hm₂ A).comp (measurable_const.prodMk measurable_id)) (hw₂ A)
    have hl : Integrable (fun y => a * (G₁ w A y + b * G₂ w A y))
        (stateLaw (fun _ : Fin e.m => e.shift) A) := (i₁.add (i₂.const_mul b)).const_mul a
    rw [integral_add hl (integrable_const _), integral_const_mul,
      integral_add i₁ (i₂.const_mul b), integral_const_mul, integral_const, probReal_univ,
      one_smul]
    ring
  have hl : Integrable (fun w => a * (clockMix (fun _ => e.shift) (G₁ w) s +
      b * clockMix (fun _ => e.shift) (G₂ w) s)) e.law :=
    ((rvb_mix_int e s hm₁ hb₁).add ((rvb_mix_int e s hm₂ hb₂).const_mul b)).const_mul a
  rw [integral_congr_ae hpt, integral_add hl (integrable_const _),
    integral_const_mul, integral_add (rvb_mix_int e s hm₁ hb₁)
      ((rvb_mix_int e s hm₂ hb₂).const_mul b), integral_const_mul, integral_const, smul_eq_mul]
  ring

/-- The mean of a measurable, almost surely bounded state function is a finite combination of
the clock weights. -/
private theorem rvb_mean_sum (s : ℝ) {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := by
  unfold Removal.mean clockMix
  have hi : ∀ A, Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A))
      e.law := fun A => by
    refine Integrable.of_bound (rvb_meas_w e (hm A) A).aestronglyMeasurable B ?_
    filter_upwards [hb] with w hw
    have := rvb_stateLaw_prob e A
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  rw [integral_finsetSum _ fun A _ => (hi A).const_mul _]
  exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _

/-- The mean of a measurable, almost surely bounded state function is continuous in time. -/
private theorem rvb_mean_cont {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) : Continuous fun s => e.mean G s := by
  simp only [rvb_mean_sum e _ hm hb]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

end Means

/-! ### Bounds at one sample of the experiment -/

section ExpPt

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Removal)

/-- The state of the experiment is unitary at a sample with nonnegative strengths. -/
private theorem rvb_exp_unitary [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.state w A y ∈ unitaryGroup (Site e.N) ℂ :=
  (e.state_unitary hτ0 hτ1 hw A y).1

/-- `p_i(1 − p_i) ≥ βτ` at a site with an open copy. -/
private theorem rvb_pp_ge {ι : Type*} [DecidableEq ι] {ncp : ℕ} (hncp : 0 < ncp) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast rvb_openCount_le A i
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

/-- The integrand of the incident bound is bounded at a sample with nonnegative strengths. -/
private theorem rvb_F_le [e.IsRegular] [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) (A : Finset (Fin e.m))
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
  have hS := rvb_exp_unitary e hτ0.le hτ1.le hw A y
  have hind : ∀ i, 0 ≤ (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) := fun i => by
    split_ifs <;> norm_num
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (norm_nonneg _) (hind i))
    (rvb_site_nonneg _ i), ?_⟩
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i
    unfold Removal.copyMean
    split_ifs with hn
    · obtain ⟨hp0, hp1⟩ := rvb_copyP_bounds hncp hτ0 hτ1 (e.closed A) i hn
      have hpp := rvb_pp_ge hncp hτ0 hτ1 (e.closed A) i hn
      refine (rvb_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := rvb_site_nonneg (e.state w A y) i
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
private theorem rvb_bad_site {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (i : Site e.N) :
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
      simp only [Removal.closed, Finset.mem_map_equiv, Equiv.symm_symm]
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
    (fun A _ _ => rvb_cw_nonneg e.m hs A)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  rw [← hopen]
  exact hA.le

end ExpPt

/-! ### Measurability and bounds of the integrands -/

section Integrands

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

omit [NeZero N] in
/-- The weights of a family of matrices with measurable entries are measurable. -/
private theorem rvb_W_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i k : Site N) :
    Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

/-- `d_i` and `Z_i` of the sphere test are jointly measurable in the parameter and the
centre. -/
private theorem rvb_row_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable (fun p : X × (ℝ × ℝ) => rowEn (scatW (S p.1)) (sphereTest N R p.2) i) ∧
      Measurable (fun p : X × (ℝ × ℝ) => rowZ (scatW (S p.1)) (sphereTest N R p.2) i) := by
  refine ⟨Finset.measurable_sum _ fun k _ => ((rvb_W_meas hS i k).comp measurable_fst).mul
    ((((rvb_test_cont R i).sub (rvb_test_cont R k)).norm.pow 2).measurable.comp
      measurable_snd), ?_⟩
  unfold rowZ
  refine Measurable.div ?_ ?_
  · unfold rowCent
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    exact ((rvb_W_meas hS i k).comp measurable_fst).smul
      (((rvb_test_cont R k).sub (rvb_test_cont R i)).measurable.comp measurable_snd)
  · unfold wAlpha
    exact Finset.measurable_sum _ fun k _ => (rvb_W_meas hS i k).comp measurable_fst

omit [NeZero N] in
/-- `∫_{[0,N)²} u(a, x) dx` is measurable in `a` for jointly measurable `u`. -/
private theorem rvb_boxint_meas {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun a => ∫ x in torusBox N, u a x :=
  (hu.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

/-- `d_i(X)/α_i` is measurable in the matrix parameter. -/
private theorem rvb_phys_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i : Site N) :
    Measurable fun a => rowEn (scatW (S a)) (siteVec N) i / wAlpha (scatW (S a)) i :=
  (Finset.measurable_sum _ fun k _ => (rvb_W_meas hS i k).mul_const _).div
    (Finset.measurable_sum _ fun k _ => rvb_W_meas hS i k)

omit [NeZero N] in
/-- The fundamental domain has area `N²`. -/
private theorem rvb_volume_box (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  rw [torusBox, Measure.volume_eq_prod, Measure.real, Measure.prod_prod, Real.volume_Ico]
  simp only [sub_zero]
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.toReal_ofReal (by positivity)]
  ring

omit [NeZero N] in
/-- `0 ≤ ∫_{[0,N)²} u ≤ B N²` for `0 ≤ u ≤ B`. -/
private theorem rvb_boxint_le {u : ℝ × ℝ → ℝ} {B : ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (huB : ∀ x, u x ≤ B) :
    0 ≤ ∫ x in torusBox N, u x ∧ ∫ x in torusBox N, u x ≤ B * (N : ℝ) ^ 2 := by
  refine ⟨setIntegral_nonneg (rvb_box_meas N) fun x _ => hu0 x, ?_⟩
  have := rvb_box_finite N
  have h := integral_mono_of_nonneg (μ := volume.restrict (torusBox N)) (ae_of_all _ hu0)
    (integrable_const B) (ae_of_all _ huB)
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, rvb_volume_box] at h
  linarith

/-- `α_i ≤ 4` for unitary `S`. -/
private theorem rvb_alpha_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) : scatAlpha S i ≤ 4 := by
  have h := rvb_alpha_eq hS i
  have h2 : -(S i i).re ≤ 1 :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (rvb_diag_le hS i))
  change ∑ j, ‖(S - 1) i j‖ ^ 2 ≤ 4
  linarith

/-- `0 ≤ Z_i ≤ d_i` for the sphere test. -/
private theorem rvb_rowZ_le (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (y : ℝ × ℝ) (i : Site N) :
    0 ≤ rowZ (scatW S) (sphereTest N R y) i ∧
      rowZ (scatW S) (sphereTest N R y) i ≤ rowEn (scatW S) (sphereTest N R y) i := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hE := rvb_rowEn_nonneg hW (sphereTest N R y) i
  unfold rowZ
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hE
  · rw [div_le_iff₀ h]
    have := rvb_cent_le hW (sphereTest N R y) i
    linarith

/-- `0 ≤ Σ_{i ∈ sel} Z_i ≤ 256 N²` and `0 ≤ Σ_i d_i ≤ 256 N²` for the sphere test of a unitary
matrix at `R_n = 2^n ≤ N`. -/
private theorem rvb_sum_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) (sel : Finset (Site N))
    (y : ℝ × ℝ) :
    0 ≤ ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ∧
      ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 ∧
      0 ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ∧
      ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hE : ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 :=
    calc ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i ≤ ∑ _i : Site N, (64 * 4 : ℝ) :=
          Finset.sum_le_sum fun i _ => (rvb_rowEn_le (fun _ _ => sq_nonneg _)
            (fun j k => rvb_test_diff hR hn y j k) i).trans
            (mul_le_mul_of_nonneg_left (rvb_alpha_le hS i) (by norm_num))
      _ = 256 * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  have hZ : ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤
      ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (rvb_rowZ_le S _ y i).1).trans
      (Finset.sum_le_sum fun i _ => (rvb_rowZ_le S _ y i).2)
  exact ⟨Finset.sum_nonneg fun i _ => (rvb_rowZ_le S _ y i).1, hZ.trans hE,
    Finset.sum_nonneg fun i _ => rvb_rowEn_nonneg (fun _ _ => sq_nonneg _) _ i, hE⟩

end Integrands

/-! ### Integration in time -/

section Time

variable {m : ℕ}

/-- The mixture is continuous in time. -/
private theorem rvb_mix_cont (ν : Fin m → Measure ℝ) (G : Finset (Fin m) → (Fin m → ℝ) → ℝ) :
    Continuous (clockMix ν G) := by
  unfold clockMix clockWeight
  fun_prop

/-- `∫_0^T Σ_A w_A(s) c_A ds = Σ_A (∫_0^T w_A) c_A`. -/
private theorem rvb_int_weights (c : Finset (Fin m) → ℝ) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, ∑ A, clockWeight m s A * c A =
      ∑ A, (∫ s in (0 : ℝ)..T, clockWeight m s A) * c A := by
  have hc : ∀ A, Continuous fun s => clockWeight m s A := fun A => by
    unfold clockWeight; fun_prop
  rw [intervalIntegral.integral_finsetSum (f := fun A s => clockWeight m s A * c A) fun A _ =>
    ((hc A).mul continuous_const).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun A _ => intervalIntegral.integral_mul_const _ _

/-- The integrated generator inequality at one sample: from `R ≤ 𝓛D` state by state,
`∫_0^T R ≤ D(T) − D(0)` for the mixtures. -/
private theorem rvb_ftc (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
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
      (fun s _ => hasDerivAt_clockMix ν hDm hDb s) ((rvb_mix_cont ν L).intervalIntegrable _ _)
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hT ((rvb_mix_cont ν R).intervalIntegrable _ _)
    ((rvb_mix_cont ν L).intervalIntegrable _ _) fun s hs => ?_
  unfold clockMix
  exact Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
    (integral_mono (hRi A) (hLi A) fun y => hgen A y) (rvb_cw_nonneg m hs.1 A)

end Time

section TimeMean

variable (e : Removal) [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]

/-- The integrated generator inequality over the sample: from `R ≤ 𝓛D` almost surely,
`∫_0^T E R ≤ E D(T) − E D(0)`. -/
private theorem rvb_ftc_mean {D R : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {B : ℝ}
    (hDm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => D p.1 A p.2)
    (hRm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => R p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |D w A y| ≤ B ∧ |R w A y| ≤ B ∧
      R w A y ≤ clockGen (fun _ => e.shift) (fun A y _ => D w A y) A y 0) {T : ℝ}
    (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, e.mean R s ≤ e.mean D T - e.mean D 0 := by
  have hDb : ∀ᵐ w ∂e.law, ∀ A y, |D w A y| ≤ B := hb.mono fun w h A y => (h A y).1
  have hRb : ∀ᵐ w ∂e.law, ∀ A y, |R w A y| ≤ B := hb.mono fun w h A y => (h A y).2.1
  have hy : ∀ (G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ),
      (∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 A p.2) → ∀ w A,
      Measurable (G w A) := fun G hG w A => (hG A).comp (measurable_const.prodMk measurable_id)
  set W : Finset (Fin e.m) → ℝ := fun A => ∫ s in (0 : ℝ)..T, clockWeight e.m s A with hW
  set g : Finset (Fin e.m) → e.Ω → ℝ := fun A w =>
    ∫ y, R w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) with hg
  have hgi : ∀ A, Integrable (g A) e.law := by
    intro A
    have := rvb_stateLaw_prob e A
    refine Integrable.of_bound
      (rvb_meas_w e (G := fun w y => R w A y) (hRm A) A).aestronglyMeasurable B ?_
    filter_upwards [hRb] with w hw
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (f := fun y => R w A y) (C := B) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  have hmean : ∫ s in (0 : ℝ)..T, e.mean R s = ∑ A, W A * ∫ w, g A w ∂e.law := by
    have : (fun s => e.mean R s) = fun s => ∑ A, clockWeight e.m s A * ∫ w, g A w ∂e.law :=
      funext fun s => rvb_mean_sum e s hRm hRb
    rw [this]
    exact rvb_int_weights _ T
  have hpt : ∀ᵐ w ∂e.law, ∑ A, W A * g A w ≤
      clockMix (fun _ => e.shift) (D w) T - clockMix (fun _ => e.shift) (D w) 0 := by
    filter_upwards [hb] with w h
    have := rvb_ftc (fun _ : Fin e.m => e.shift) (hy D hDm w) (fun A y => (h A y).1)
      (hy R hRm w) (fun A y => (h A y).2.1) (fun A y => (h A y).2.2) hT
    rwa [show ∫ s in (0 : ℝ)..T, clockMix (fun _ => e.shift) (R w) s = ∑ A, W A * g A w from
      rvb_int_weights _ T] at this
  have hsum : ∑ A, W A * ∫ w, g A w ∂e.law = ∫ w, ∑ A, W A * g A w ∂e.law := by
    rw [integral_finsetSum _ fun A _ => (hgi A).const_mul _]
    exact Finset.sum_congr rfl fun A _ => (integral_const_mul _ _).symm
  rw [hmean, hsum]
  have hT' := rvb_mix_int e T hDm hDb
  have h0' := rvb_mix_int e 0 hDm hDb
  unfold Removal.mean
  rw [← integral_sub hT' h0']
  exact integral_mono_ae (integrable_finsetSum _ fun A _ => (hgi A).const_mul _)
    (hT'.sub h0') hpt

end TimeMean

/-! ### The drift inequality at one state -/

section GenSub

variable {m : ℕ}

/-- The sections of a jointly measurable function are measurable. -/
private theorem rvb_sec {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β → γ} (hf : Measurable fun p : α × β => f p.1 p.2) (a : α) :
    Measurable (f a) :=
  hf.comp measurable_prodMk_left

/-- `𝓛(G₁ − G₂) = 𝓛G₁ − 𝓛G₂` for bounded measurable state functions. -/
private theorem rvb_gen_sub (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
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
the sphere test. -/
private theorem rvb_pair_le (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (i : Site N) :
    ∫ x in torusBox N, rowEn (scatW S) (sphereTest N (2 ^ n) x) i ≤ siteEnergy S i := by
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hpc : ∀ k, Continuous fun x' =>
      ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2 := fun k =>
    ((rvb_test_cont _ i).sub (rvb_test_cont _ k)).norm.pow 2
  unfold rowEn siteEnergy
  rw [integral_finsetSum _ fun k _ => rvb_intOn (f := fun x' => scatW S i k *
    ‖sphereTest N (2 ^ n) x' i - sphereTest N (2 ^ n) x' k‖ ^ 2) (continuous_const.mul (hpc k))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hW i k)
  have h := hpair N (2 ^ n) hR1 hn i k
  dsimp only at h
  rw [← siteVec_dist_sq]
  exact h.1.trans (min_le_left _ _)

/-- `Σ_i d_i(X) = d`. -/
private theorem rvb_trans_rowEn (S : Matrix (Site N) (Site N) ℂ) :
    ∑ k, rowEn (scatW S) (siteVec N) k = transEnergy S := by
  rw [transEnergy_eq_sum_siteEnergy]
  exact Finset.sum_congr rfl fun k _ => (siteEnergy_eq_rowEn S k).symm

end DriftPt

/-- The drift inequality at one state of a marked sample: with
`Q = ∫_{[0,N)²} Σ_k d_k(f_{R_n,·})`, `d = d(S)`, `F^*` the sphere variation over the rows with
`e_i ≥ θ R_n²` and the loss of the remaining rows bounded,
`−2F^* − 2C√θ d − 24 Σ_i η_i d_i ≤ 𝓛(Q − d)`. -/
private theorem rvb_gen_pt (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hn₀ : ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) {θ C₁ : ℝ}
    (hlow : ∀ W : Site e.N → Site e.N → ℝ, (∀ i k, 0 ≤ W i k) →
      ∫ x in torusBox e.N, testZ W (Finset.univ.filter fun j =>
          rowEn W (siteVec e.N) j / wAlpha W j < θ * ((2 : ℝ) ^ n) ^ 2) n x ≤
        (∑ j, rowZ W (siteVec e.N) j) + C₁ * Real.sqrt θ * ∑ j, rowEn W (siteVec e.N) j)
    {w : e.Ω} (hw : ∀ x, e.str w x = 0 ∨ e.str w x = e.sig) (A : Finset (Fin e.m))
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
  have hw0 : ∀ x, 0 ≤ e.str w x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact (rvb_sig_pos e).le
  have hU : ∀ A' y', e.state w A' y' ∈ unitaryGroup (Site e.N) ℂ := fun A' y' =>
    rvb_exp_unitary e hτ0.le hτ1.le hw0 A' y'
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hbox := rvb_box_finite e.N
  -- the two drift estimates
  have hQ := rvb_exp_drift e hτ0 hτ1 hn₀ hw (volume.restrict (torusBox e.N))
    (f := fun x => sphereTest e.N (2 ^ n) x) (fun j => rvb_test_cont _ j)
    (fun x j k => rvb_test_diff hR hn x j k) A y
  have hX := rvb_exp_drift e hτ0 hτ1 hn₀ hw (Measure.dirac ())
    (f := fun _ : Unit => siteVec e.N) (fun j => continuous_const)
    (fun _ j k => (siteVec_dist_sq e.N j k).le.trans (chordSq_le_diam j k)) A y
  simp only [integral_dirac, rvb_trans_rowEn] at hX
  -- linearity of the generator
  set BQ : ℝ := 256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2 +
    (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) with hBQ
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hQb : ∀ A' y', 0 ≤ ∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k ∧
      ∫ x in torusBox e.N,
        ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k ≤
        256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2 := fun A' y' =>
    rvb_boxint_le (fun x => (rvb_sum_bounds (hU A' y') hn ∅ x).2.2.1)
      (fun x => (rvb_sum_bounds (hU A' y') hn ∅ x).2.2.2)
  have hdb : ∀ A' y', 0 ≤ transEnergy (e.state w A' y') ∧
      transEnergy (e.state w A' y') ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun A' y' => ⟨Finset.sum_nonneg fun i _ => rvb_site_nonneg _ i, transEnergy_le (hU A' y')⟩
  have hm1 : ∀ A', Measurable fun y' : Fin e.m → ℝ => ∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k := fun A' => by
    have hS : ∀ i j, Measurable fun y' : Fin e.m → ℝ => e.state w A' y' i j := fun i j =>
      rvb_sec (f := fun w' y' => e.state w' A' y' i j) (e.state_measurable A' i j) w
    refine rvb_boxint_meas (X := Fin e.m → ℝ)
      (u := fun y' x => ∑ k, rowEn (scatW (e.state w A' y')) (sphereTest e.N (2 ^ n) x) k) ?_
    exact Finset.measurable_sum _ fun k _ =>
      (rvb_row_meas (S := fun y' => e.state w A' y') hS _ k).1
  have hm2 : ∀ A', Measurable fun y' : Fin e.m → ℝ => transEnergy (e.state w A' y') :=
    fun A' => rvb_sec (f := fun w' y' => transEnergy (e.state w' A' y')) (rvb_trans_meas e A') w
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
  have hsplit := rvb_gen_sub (fun _ : Fin e.m => e.shift) hm1 hm2 hb1 hb2 A y
  rw [hsplit]
  set S := e.state w A y with hSdef
  have hWS : ∀ i k, 0 ≤ scatW S i k := fun i k => sq_nonneg _
  -- the rows split into the retained and the omitted ones
  set p : Site e.N → Prop := fun i => θ * ((2 : ℝ) ^ n) ^ 2 ≤
    rowEn (scatW S) (siteVec e.N) i / wAlpha (scatW S) i with hp
  have hZc : ∀ i, Continuous fun x => rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i := fun i =>
    (rvb_rowCent_cont (scatW S) (f := fun x => sphereTest e.N (2 ^ n) x)
      (fun j => rvb_test_cont _ j) i).div_const _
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
    rw [← integral_add (rvb_intOn hhi) (rvb_intOn hloc)]
    have h1 : ∀ i, (∫ x in torusBox e.N, ‖rowCent (scatW S) (sphereTest e.N (2 ^ n) x) i‖ ^ 2) /
        scatAlpha S i = ∫ x in torusBox e.N, rowZ (scatW S) (sphereTest e.N (2 ^ n) x) i :=
      fun i => (integral_div _ _).symm
    simp only [h1]
    rw [← integral_finsetSum _ fun i _ => rvb_intOn (hZc i)]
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
  rw [rvb_conv_int n hloc.measurable (B := 256 * (e.N : ℝ) ^ 2) (fun x => by
    obtain ⟨h0, h1, -⟩ := rvb_sum_bounds (hU A y) hn (Finset.univ.filter fun j =>
      rowEn (scatW S) (siteVec e.N) j / wAlpha (scatW S) j < θ * ((2 : ℝ) ^ n) ^ 2) x
    rw [abs_of_nonneg h0]; exact h1)] at hlo
  rw [rvb_trans_rowEn] at hlo
  -- the error weights
  have hη0 : ∀ i, 0 ≤ ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i := fun i => by
    have := rvb_copyP_nonneg (ncp := e.ncp) hτ0.le hτ1.le (e.closed A) i
    linarith [norm_nonneg (e.copyMean w A y i),
      (rvb_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i).2]
  have hEQ : ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i) * ∫ x in torusBox e.N,
        rowEn (scatW S) (sphereTest e.N (2 ^ n) x) i ≤
      ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * siteEnergy S i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rvb_pair_le S hn i) (hη0 i)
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

/-! ### The drift inequality for one experiment -/

section ExpDrift45

variable {N : ℕ} [NeZero N]

/-- `‖Q_n‖₁ = V⁻¹ ∫_{[0,N)²} Σ_k d_k(f_{R_n,·})`: the kernel `P_{n−1}` has unit mass. -/
private theorem rvb_Q_eq (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) :
    cNorm1 N (testQ (scatW S) n) = ((N : ℝ) ^ 2)⁻¹ *
      ∫ x in torusBox N, ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hu0 : ∀ x, 0 ≤ ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k := fun x =>
    Finset.sum_nonneg fun k _ => rvb_rowEn_nonneg hW _ k
  have huc : Continuous fun x => ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k :=
    continuous_finsetSum _ fun k _ =>
      rvb_rowEn_cont (scatW S) (f := fun x => sphereTest N (2 ^ n) x) (fun j => rvb_test_cont _ j) k
  unfold cNorm1 testQ
  congr 1
  have habs : ∀ x, |convPrev N n (fun y => ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i) x| =
      convPrev N n (fun y => ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i) x :=
    fun x => abs_of_nonneg (rvb_conv_nonneg n hu0 x)
  simp only [habs]
  exact rvb_conv_int n huc.measurable (B := ∑ k, 64 * wAlpha (scatW S) k) fun x => by
    rw [abs_of_nonneg (hu0 x)]
    exact Finset.sum_le_sum fun k _ => rvb_rowEn_le hW (fun i j => rvb_test_diff hR hn x i j) k

/-- `∫_{[0,N)²} Z_n[sel] = ∫_{[0,N)²} Σ_{i ∈ sel} Z_i(f_{R_n,·})`. -/
private theorem rvb_Z_eq (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) :
    ∫ x in torusBox N, testZ (scatW S) sel n x =
      ∫ x in torusBox N, ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have huc : Continuous fun x => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
    continuous_finsetSum _ fun i _ => (rvb_rowCent_cont (scatW S)
      (f := fun x => sphereTest N (2 ^ n) x) (fun j => rvb_test_cont _ j) i).div_const _
  unfold testZ
  refine rvb_conv_int n huc.measurable (B := ∑ k, 64 * wAlpha (scatW S) k) fun x => ?_
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (rvb_rowZ_le S _ x i).1)]
  calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i
      ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => (rvb_rowZ_le S _ x i).1
    _ ≤ ∑ k, 64 * wAlpha (scatW S) k := Finset.sum_le_sum fun k _ =>
        (rvb_rowZ_le S _ x k).2.trans (rvb_rowEn_le hW (fun i j => rvb_test_diff hR hn x i j) k)

end ExpDrift45

section ExpMean45

open Anderson2D.Clock Anderson2D.Grid Anderson2D.Transmission.Resonant

variable (e : Removal)

/-- `E[cG](s) = c E[G](s)`. -/
private theorem rvb_mean_smul (c : ℝ) (G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ)
    (s : ℝ) : e.mean (fun w A y => c * G w A y) s = c * e.mean G s := by
  have h : ∀ w, clockMix (fun _ => e.shift) (fun A y => c * G w A y) s =
      c * clockMix (fun _ => e.shift) (G w) s := fun w => by
    unfold clockMix
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by rw [integral_const_mul]; ring
  unfold Removal.mean
  simp only [h]
  exact integral_const_mul _ _

/-- The sphere and retained integrands are jointly measurable in the sample and the shifts. -/
private theorem rvb_QF_meas [e.IsRegular] (A : Finset (Fin e.m)) (n : ℕ) (θ : ℝ) :
    Measurable (fun p : e.Ω × (Fin e.m → ℝ) => ∫ x in torusBox e.N,
      ∑ k, rowEn (scatW (e.state p.1 A p.2)) (sphereTest e.N (2 ^ n) x) k) ∧
    Measurable (fun p : e.Ω × (Fin e.m → ℝ) => ∫ x in torusBox e.N,
      ∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤ rowEn (scatW (e.state p.1 A p.2)) (siteVec e.N) i /
        wAlpha (scatW (e.state p.1 A p.2)) i then
        rowZ (scatW (e.state p.1 A p.2)) (sphereTest e.N (2 ^ n) x) i else 0) := by
  have hS : ∀ i k, Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2 i k :=
    fun i k => e.state_measurable A i k
  refine ⟨rvb_boxint_meas (Finset.measurable_sum _ fun k _ =>
    (rvb_row_meas (S := fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2) hS _ k).1), ?_⟩
  refine rvb_boxint_meas (Finset.measurable_sum _ fun i _ => Measurable.ite ?_
    (rvb_row_meas (S := fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2) hS _ i).2
    measurable_const)
  exact measurableSet_le measurable_const
    ((rvb_phys_meas (S := fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2) hS i).comp
      measurable_fst)

/-- The weights at one state: `Σ_i η_i d_i ≤ F + 5e^{−T} d + (64N²/π²) #{i : n_i < n_cp e^{−T}/2}`
for `τ ≤ e^{−2T}`, `T ≥ 1` and `1/(n_cp τ) ≤ e^{−T}`. -/
private theorem rvb_eta_pt [e.IsRegular] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) {T : ℝ}
    (hτT : e.τ ≤ Real.exp (-(2 * T))) (hT : 1 ≤ T) (hp : 1 / (e.ncp * e.τ) ≤ Real.exp (-T))
    {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (κc q : ℝ) :
    ∑ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
        copyP e.τ (e.closed A) i) * siteEnergy (e.state w A y) i ≤
      (∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
          siteEnergy (e.state w A y) i) + 5 * Real.exp (-T) * transEnergy (e.state w A y) +
        64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 * ∑ i, (if (openCount (e.closed A) i : ℝ) <
          e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) := by
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hS := rvb_exp_unitary e hτ0.le hτ1.le hw A y
  set S := e.state w A y with hSdef
  have hpT : ∀ i, copyP e.τ (e.closed A) i ≤ Real.exp (-T) := fun i =>
    (copyP_le hτ0 hτ1.le hncp (e.closed A) i).trans hp
  have hω := fun i => rvb_copyOmega_mem (ncp := e.ncp) hτ0 hτ1.le (e.closed A) i
  have hsite : ∀ i, (‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i) * siteEnergy S i ≤
      (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy S i + 5 * Real.exp (-T) * siteEnergy S i +
      64 * (e.N : ℝ) ^ 2 / Real.pi ^ 2 *
        (if (openCount (e.closed A) i : ℝ) < e.ncp * Real.exp (-T) / 2 then 1 else 0) := by
    intro i
    have hd0 := rvb_site_nonneg S i
    have hdm := rvb_site_le' hS i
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
private theorem rvb_bad_sum {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    0 ≤ ∑ A, clockWeight e.m s A * ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
        e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ∧
      ∑ A, clockWeight e.m s A * ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
        e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) ≤
        (e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8)) := by
  refine ⟨Finset.sum_nonneg fun A _ => mul_nonneg (rvb_cw_nonneg e.m hs A)
    (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num), ?_⟩
  rw [show (∑ A, clockWeight e.m s A * ∑ i : Site e.N, (if (openCount (e.closed A) i : ℝ) <
      e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0)) = ∑ i : Site e.N, ∑ A,
      clockWeight e.m s A * (if (openCount (e.closed A) i : ℝ) <
        e.ncp * Real.exp (-T) / 2 then (1 : ℝ) else 0) from by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]]
  calc _ ≤ ∑ _i : Site e.N, Real.exp (-(e.ncp * Real.exp (-T) / 8)) :=
        Finset.sum_le_sum fun i _ => rvb_bad_site e hs hsT i
    _ = (e.N : ℝ) ^ 2 * Real.exp (-(e.ncp * Real.exp (-T) / 8)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; ring

end ExpMean45

section Assemble

variable (e : Removal) [IsProbabilityMeasure e.shift] [IsFiniteMeasure e.law]

/-- The integrated form of the drift inequality: from
`−2F − (c₀ d + 24 F_inc + c₁ b(A)) ≤ 𝓛(Q − d)` almost surely, `E F_inc ≤ ε E d` and
`Σ_A w_A b(A) ≤ K₀` on `[0, T]`,
`E d(T) ≤ 2∫_0^T E F + E Q(T) + (E d(0) − E Q(0)) + (c₀ + 24ε) ∫_0^T E d + T c₁ K₀ |law|`. -/
private theorem rvb_assemble {Q F d Fi : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    {bad : Finset (Fin e.m) → ℝ} {B c₀ c₁ K₀ ε T : ℝ} (hB : 0 ≤ B) (hc₁ : 0 ≤ c₁) (hT : 0 ≤ T)
    (hQm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => Q p.1 A p.2)
    (hFm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => F p.1 A p.2)
    (hdm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => d p.1 A p.2)
    (hFim : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => Fi p.1 A p.2)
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
  have hb : ∀ (G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ),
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
  have hcdm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => c₀ * d p.1 A p.2 :=
    fun A => (hdm A).const_mul c₀
  -- the error part
  have hHm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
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
      rvb_mean_lin e s 1 24 (fun _ => 0) hcdm hFim hcdb hFib
    rw [h, rvb_mean_smul]
    simp
  -- the lower bound `R`
  have hRm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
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
      rvb_mean_lin e s (-2) (1 / 2) (fun A => -(c₁ * bad A)) hFm hHm hFb hHb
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
  have hDm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => Q p.1 A p.2 - d p.1 A p.2 :=
    fun A => (hQm A).sub (hdm A)
  have hD : ∀ s, e.mean (fun w A y => Q w A y - d w A y) s = e.mean Q s - e.mean d s := by
    intro s
    have h : e.mean (fun w A y => 1 * (Q w A y + -1 * d w A y) + 0) s =
        1 * (e.mean Q s + -1 * e.mean d s) +
          (∑ A, clockWeight e.m s A * 0) * e.law.real Set.univ :=
      rvb_mean_lin e s 1 (-1) (fun _ => 0) hQm hdm hQb hdb
    have heq : (fun w A y => Q w A y - d w A y) = fun w A y =>
        1 * (Q w A y + -1 * d w A y) + 0 := by
      funext w A y; ring
    rw [heq, h]
    simp; ring
  have hftc := rvb_ftc_mean e (D := fun w A y => Q w A y - d w A y)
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
  have hFc := rvb_mean_cont e hFm hFb
  have hdc := rvb_mean_cont e hdm hdb
  have hRc := rvb_mean_cont e hRm (hb (fun w A y => -2 * (F w A y + (1 / 2) *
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

/-- The drift inequality for one experiment: on `[0, T]` with `T ≥ 1`,
`τ ≤ e^{−2T}`, `1/(n_cp τ) ≤ e^{−T}` and the incident bound at accuracy `ε`, the mean energy
`f̄(T)` is at most twice the time integral of `V⁻¹ ∫ F^*`, the sphere variation `Z_n` over the
rows with `e_i ≥ θR_n²`, plus `‖Q_n‖₁` at `T`, the initial defect `f̄(0) − ‖Q_n‖₁(0)`, the
drift error `(24ε + 2C√θ + 120e^{−T}) ∫_0^T f̄`, in which `C√θ` is the loss of the omitted rows,
and the cost of the rows with few open copies. -/
private theorem rvb_drift : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (e : Removal) [e.IsRegular]
    [IsProbabilityMeasure e.shift],
    0 < e.τ → ∀ T : ℝ, 1 ≤ T → e.τ ≤ Real.exp (-(2 * T)) →
    1 / (e.ncp * e.τ) ≤ Real.exp (-T) → ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp →
    ∀ κc q ε : ℝ, e.Incident κc q ε T → ∀ n : ℕ, (2 : ℝ) ^ n ≤ e.N →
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
  refine ⟨C₁, hC₁, fun e _ _ hτ0 T hT hτT hp hn₀ κc q ε hinc n hn θ hθ hθ1 => ?_⟩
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
  have hmain := rvb_assemble e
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
    hBB0 hc₁ hT0 (fun A => (rvb_QF_meas e A n θ).1) (fun A => (rvb_QF_meas e A n θ).2)
    (fun A => rvb_trans_meas e A) (fun A => rvb_F_meas e A κc q) (by
      filter_upwards [rvb_marks e] with w hw
      have hw0 : ∀ x, 0 ≤ e.str w x := fun x => by
        rcases hw x with h | h <;> rw [h]
        exact (rvb_sig_pos e).le
      intro A y
      have hU := rvb_exp_unitary e hτ0.le hτ1.le hw0 A y
      obtain ⟨hq0, hq1⟩ := rvb_boxint_le (N := e.N) (fun x => (rvb_sum_bounds hU hn ∅ x).2.2.1)
        (fun x => (rvb_sum_bounds hU hn ∅ x).2.2.2)
      have hsel : ∀ x, 0 ≤ (∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
          rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
          rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0) ∧
          (∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
          rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
          rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0) ≤
            256 * (e.N : ℝ) ^ 2 := fun x => by
        rw [← Finset.sum_filter]
        have h := rvb_sum_bounds hU hn (Finset.univ.filter fun i => θ * ((2 : ℝ) ^ n) ^ 2 ≤
          rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i) x
        exact ⟨h.1, h.2.1⟩
      obtain ⟨hf0, hf1⟩ := rvb_boxint_le (N := e.N) (fun x => (hsel x).1) (fun x => (hsel x).2)
      have hd0 : 0 ≤ transEnergy (e.state w A y) :=
        Finset.sum_nonneg fun i _ => rvb_site_nonneg _ i
      have hd1 : transEnergy (e.state w A y) ≤ BD := transEnergy_le hU
      obtain ⟨hF0, hF1⟩ := rvb_F_le e hncp hτ0 hτ1 hw0 A y κc q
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
      have hg := rvb_gen_pt e hτ0 hτ1 hn₀ hn hlow' hw A y
      have hη := rvb_eta_pt e hncp hτ0 hτT hT hp hw0 A y κc q
      refine ⟨by rw [abs_of_nonneg hq0]; linarith, by rw [abs_of_nonneg hf0]; linarith,
        by rw [abs_of_nonneg hd0]; linarith, by rw [abs_of_nonneg hF0]; linarith,
        by rw [abs_of_nonneg hb0]; linarith, ?_⟩
      refine le_trans ?_ hg
      have h24 := mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 24)
      nlinarith) hinc.2 (fun s hs => (rvb_bad_sum e hs.1 hs.2).2)
  -- normalization by `V = N²`
  have hF : ∀ s, e.mean (fun w A y => ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ x in torusBox e.N, testZ (scatW (e.state w A y)) (Finset.univ.filter fun i =>
        θ * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) n x) s =
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∫ x in torusBox e.N, ∑ i, if θ * ((2 : ℝ) ^ n) ^ 2 ≤
        rowEn (scatW (e.state w A y)) (siteVec e.N) i / wAlpha (scatW (e.state w A y)) i then
        rowZ (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) i else 0) s := by
    intro s
    rw [← rvb_mean_smul]
    congr 1
    funext w A y
    rw [rvb_Z_eq _ hn]
    simp only [Finset.sum_filter]
    rfl
  have hQ : ∀ s, e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) s =
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∫ x in torusBox e.N,
        ∑ k, rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ n) x) k) s := by
    intro s
    rw [← rvb_mean_smul]
    congr 1
    funext w A y
    exact rvb_Q_eq _ hn
  simp only [hF, hQ, intervalIntegral.integral_const_mul, Removal.energy]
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
private theorem rvb_conv_meas1 (n : ℕ) {u : ℝ × ℝ → ℝ} (hu : Measurable u) :
    Measurable (convPrev N n u) := by
  cases n with
  | zero => exact hu
  | succ m =>
    have hF : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => kerP N m r.1 r.2 * u r.2 :=
      (rvb_kerP (N := N) m).1.mul (hu.comp measurable_snd)
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `P_{n−1} * u` is jointly measurable in a parameter and the point. -/
private theorem rvb_conv_meas2 {X : Type*} [MeasurableSpace X] (n : ℕ) {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun p : X × (ℝ × ℝ) => convPrev N n (u p.1) p.2 := by
  cases n with
  | zero => exact hu
  | succ m =>
    have hF : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N m r.1.2 r.2 * u r.1.1 r.2 :=
      ((rvb_kerP (N := N) m).1.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `|P_{n−1} * u| ≤ B` for `|u| ≤ B`. -/
private theorem rvb_conv_abs (n : ℕ) {u : ℝ × ℝ → ℝ} {B : ℝ} (hB : ∀ y, |u y| ≤ B)
    (x : ℝ × ℝ) : |convPrev N n u x| ≤ B := by
  cases n with
  | zero => exact hB x
  | succ m =>
    have := rvb_box_finite N
    obtain ⟨-, hb, hi⟩ := rvb_kerP (N := N) m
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
private theorem rvb_test_int (S : Matrix (Site N) (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) :
    Measurable (testQ (scatW S) n) ∧
      (∀ x, |testQ (scatW S) n x| ≤ ∑ k, 64 * wAlpha (scatW S) k) ∧
      Measurable (testZ (scatW S) sel n) ∧ (∀ x, 0 ≤ testZ (scatW S) sel n x) ∧
      ∀ x, testZ (scatW S) sel n x ≤ ∑ k, 64 * wAlpha (scatW S) k := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hQc : Continuous fun x => ∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k :=
    continuous_finsetSum _ fun k _ =>
      rvb_rowEn_cont (scatW S) (f := fun x => sphereTest N (2 ^ n) x) (fun j => rvb_test_cont _ j) k
  have hZc : Continuous fun x => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
    continuous_finsetSum _ fun i _ => (rvb_rowCent_cont (scatW S)
      (f := fun x => sphereTest N (2 ^ n) x) (fun j => rvb_test_cont _ j) i).div_const _
  have hQb : ∀ x, |∑ k, rowEn (scatW S) (sphereTest N (2 ^ n) x) k| ≤
      ∑ k, 64 * wAlpha (scatW S) k := fun x => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => rvb_rowEn_nonneg hW _ k)]
    exact Finset.sum_le_sum fun k _ => rvb_rowEn_le hW (fun i j => rvb_test_diff hR hn x i j) k
  have hZb : ∀ x, |∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i| ≤
      ∑ k, 64 * wAlpha (scatW S) k := fun x => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (rvb_rowZ_le S _ x i).1)]
    calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) x) i
        ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) x) i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => (rvb_rowZ_le S _ x i).1
      _ ≤ ∑ k, 64 * wAlpha (scatW S) k := Finset.sum_le_sum fun k _ =>
          (rvb_rowZ_le S _ x k).2.trans (rvb_rowEn_le hW (fun i j => rvb_test_diff hR hn x i j) k)
  refine ⟨rvb_conv_meas1 n hQc.measurable, rvb_conv_abs n hQb, rvb_conv_meas1 n hZc.measurable,
    fun x => rvb_conv_nonneg n (fun y => Finset.sum_nonneg fun i _ => (rvb_rowZ_le S _ y i).1) x,
    fun x => (le_abs_self _).trans (rvb_conv_abs n hZb x)⟩

end TestFun

/-! ### The initial defect -/

section Initial

/-- The product of point masses at `0` is the point mass at `0`. -/
private theorem rvb_pi_dirac (m : ℕ) :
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
private theorem rvb_mix_zero (m : ℕ) (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) : clockMix ν F 0 = F ∅ 0 := by
  unfold clockMix
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · have hw : clockWeight m 0 ∅ = 1 := by simp [clockWeight]
    have hl : stateLaw ν ∅ = Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      exact rvb_pi_dirac m
    rw [hw, hl, one_mul, integral_dirac]
    rfl
  · intro A _ hA
    have hc : A.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hA)
    have : clockWeight m 0 A = 0 := by simp [clockWeight, zero_pow hc]
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- With no closed copy and no shift the state is `S(0)`. -/
private theorem rvb_state_empty (e : Removal) (hncp : 0 < e.ncp) (w : e.Ω) :
    e.state w ∅ 0 = e.initial w := by
  have hc : e.closed ∅ = ∅ := by simp [Removal.closed]
  have hn : (e.ncp : ℝ) ≠ 0 := by exact_mod_cast hncp.ne'
  unfold Removal.state Removal.initial physCopyState
  rw [hc]
  have h1 : physHam (e.ham w) (e.str w) (∅ : Finset e.Lab) ((0 : Fin e.m → ℝ) ∘ e.lab) =
      e.ham w := by
    simp [physHam]
  have h2 : physAbsorb (e.str w) e.τ (∅ : Finset e.Lab) = e.str w := by
    funext x
    simp only [physAbsorb, copyT, copyBeta, openCount]
    simp
    field_simp
    ring
  rw [h1, h2]

/-- The mean at time zero is the expectation at `S(0)`. -/
private theorem rvb_mean_zero (e : Removal) (hncp : 0 < e.ncp)
    (G : Matrix (Site e.N) (Site e.N) ℂ → ℝ) :
    e.mean (fun w A y => G (e.state w A y)) 0 = ∫ w, G (e.initial w) ∂e.law := by
  unfold Removal.mean
  simp only [rvb_mix_zero, rvb_state_empty e hncp]

/-- A state function measurable in the sample and the shifts is measurable in the sample at no
closed copy and no shift. -/
private theorem rvb_meas0 (e : Removal) {β : Type*} [MeasurableSpace β]
    {G : e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : Measurable fun p : e.Ω × (Fin e.m → ℝ) => G p.1 ∅ p.2) :
    Measurable fun w => G w ∅ 0 := by
  have h := hG.comp (measurable_prodMk_right (y := (0 : Fin e.m → ℝ)) (α := e.Ω))
  simp only [Function.comp_def] at h
  exact h

/-- The initial defect `f̄(0) − E‖Q_n(0)‖₁` is at most `E‖Q_n(0) − P_n * d_•(0)‖₁`: `P_n`
has unit mass in its first variable. -/
private theorem rvb_init (e : Removal) [e.IsRegular] (hncp : 0 < e.ncp)
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) :
    e.energy 0 - e.mean (fun w A y => cNorm1 e.N (testQ (scatW (e.state w A y)) n)) 0 ≤
      ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
          ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) ∂e.law := by
  have hbox := rvb_box_finite e.N
  have hN : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
  have hV : (0 : ℝ) < (e.N : ℝ) ^ 2 := by positivity
  have hVi : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := inv_nonneg.2 hV.le
  have hSE := rvb_state_empty e hncp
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
      mul_nonneg (hkm n x (siteEmb j)).1 (rvb_site_nonneg _ j)⟩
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
    obtain ⟨hQm, hQb, -⟩ := rvb_test_int (e.initial w) hn ∅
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
    simpa only [hSE] using rvb_meas0 e (G := fun w A y => e.state w A y i k)
      (e.state_measurable ∅ i k)
  have hdm : Measurable fun w => transEnergy (e.initial w) := by
    simpa only [hSE] using rvb_meas0 e (G := fun w A y => transEnergy (e.state w A y))
      (rvb_trans_meas e ∅)
  have hsite : ∀ j, Measurable fun w => siteEnergy (e.initial w) j := fun j => by
    simpa only [hSE] using rvb_meas0 e (G := fun w A y => siteEnergy (e.state w A y) j)
      (rvb_site_meas e ∅ j)
  have hQm : Measurable fun p : e.Ω × (ℝ × ℝ) => testQ (scatW (e.initial p.1)) n p.2 :=
    rvb_conv_meas2 n (u := fun w y => ∑ i, rowEn (scatW (e.initial w)) (sphereTest e.N (2 ^ n) y) i)
      (Finset.measurable_sum _ fun i _ => (rvb_row_meas (S := e.initial) hS _ i).1)
  have hPm : Measurable fun p : e.Ω × (ℝ × ℝ) =>
      ∑ j, kerP e.N n p.2 (siteEmb j) * siteEnergy (e.initial p.1) j :=
    Finset.measurable_sum _ fun j _ =>
      ((rvb_kerP (N := e.N) n).1.comp (measurable_snd.prodMk measurable_const)).mul
        ((hsite j).comp measurable_fst)
  have ham : Measurable fun w => ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w) :=
    measurable_const.mul hdm
  have hbm : Measurable fun w => cNorm1 e.N (testQ (scatW (e.initial w)) n) :=
    measurable_const.mul (rvb_boxint_meas (continuous_abs.measurable.comp hQm))
  have hcm : Measurable fun w => cNorm1 e.N (fun x => testQ (scatW (e.initial w)) n x -
      ∑ j, kerP e.N n x (siteEmb j) * siteEnergy (e.initial w) j) :=
    measurable_const.mul (rvb_boxint_meas (continuous_abs.measurable.comp (hQm.sub hPm)))
  -- bounds at the samples with nonnegative strengths
  have hgood : ∀ᵐ w ∂e.law, e.initial w ∈ unitaryGroup (Site e.N) ℂ := by
    filter_upwards [e.str_nonneg] with w hw0
    rw [← hSE]
    exact rvb_exp_unitary e hτ0 hτ1 hw0 ∅ 0
  have hai : Integrable (fun w => ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w)) e.law := by
    refine Integrable.of_bound ham.aestronglyMeasurable
      (((e.N : ℝ) ^ 2)⁻¹ * ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2))) ?_
    filter_upwards [hgood] with w hU
    have hd0 : 0 ≤ transEnergy (e.initial w) := by
      rw [transEnergy_eq_sum_siteEnergy]
      exact Finset.sum_nonneg fun i _ => rvb_site_nonneg _ i
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hVi hd0)]
    exact mul_le_mul_of_nonneg_left (transEnergy_le hU) hVi
  have hbi : Integrable (fun w => cNorm1 e.N (testQ (scatW (e.initial w)) n)) e.law := by
    refine Integrable.of_bound hbm.aestronglyMeasurable (256 * (e.N : ℝ) ^ 2) ?_
    filter_upwards [hgood] with w hU
    rw [rvb_Q_eq _ hn]
    obtain ⟨h0, h1⟩ := rvb_boxint_le (N := e.N) (fun x => (rvb_sum_bounds hU hn ∅ x).2.2.1)
      (fun x => (rvb_sum_bounds hU hn ∅ x).2.2.2)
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
      mul_nonneg hVi (setIntegral_nonneg (rvb_box_meas e.N) fun x _ => abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (hpt w).2
  have hE : e.energy 0 = ∫ w, ((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.initial w) ∂e.law := by
    unfold Removal.energy
    rw [rvb_mean_zero e hncp transEnergy, integral_const_mul]
  rw [hE, rvb_mean_zero e hncp (fun S => cNorm1 e.N (testQ (scatW S) n))]
  have h := integral_mono hai (hbi.add hci) fun w => (hpt w).1
  have h2 := integral_add hbi hci
  simp only [Pi.add_apply] at h
  linarith

end Initial

/-! ### The node form of `⟨A_n⟩` -/

section Node

variable (e : Removal) {ng : ℕ}

/-- The integrand `V⁻¹ ∫ F_n^*` is measurable in the sample and the shifts, and at
most `256 V` at nonnegative strengths. -/
private theorem rvb_Gf [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (Bs : ℝ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) :
    (∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) => ((e.N : ℝ) ^ 2)⁻¹ *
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
    rw [rvb_Z_eq _ hn]
    simp only [Finset.sum_filter]
    rfl
  refine ⟨fun A => ?_, ?_⟩
  · simp only [heq]
    exact measurable_const.mul (rvb_QF_meas e A n _).2
  · filter_upwards [e.str_nonneg] with w hw0
    intro A y
    have hU := rvb_exp_unitary e hτ0 hτ1 hw0 A y
    rw [rvb_Z_eq _ hn]
    obtain ⟨h0, h1⟩ := rvb_boxint_le (N := e.N)
      (fun x => (rvb_sum_bounds hU hn (Finset.univ.filter fun i =>
        Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) x).1)
      (fun x => (rvb_sum_bounds hU hn (Finset.univ.filter fun i =>
        Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.state w A y) i) x).2.1)
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hV.le) h0)]
    calc _ ≤ ((e.N : ℝ) ^ 2)⁻¹ * (256 * (e.N : ℝ) ^ 2 * (e.N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hV.le)
      _ = 256 * (e.N : ℝ) ^ 2 := by field_simp

/-- `J_n^*(s_j)` at a fixed grid sample is measurable and bounded in the point. -/
private theorem rvb_J_bd (gr : GridNodes ng) (Bs : ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N)
    (ω : e.GridΩ ng) (j : ℕ) :
    Measurable (fun x => e.retainJ gr Bs n ω j x) ∧
      ∃ B, ∀ x, |e.retainJ gr Bs n ω j x| ≤ B := by
  unfold Removal.retainJ Removal.retainF
  refine ⟨Finset.measurable_sum _ fun k _ => measurable_const.mul (rvb_test_int _ hn _).2.2.1,
    ∑ k ∈ Finset.range j, |clockStep gr k| * ∑ i, 64 * wAlpha (scatW (e.nodeS ω k)) i,
    fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)⟩
  obtain ⟨-, -, -, h0, h1⟩ := rvb_test_int (e.nodeS ω k) hn (Finset.univ.filter fun i =>
    Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ e.physE (e.nodeS ω k) i)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (h0 x)]; exact h1 x) (abs_nonneg _)

/-- `∫_y A_n(s_j, y) = ∫_x J_n^*(s_j, x)`: `g_n` has unit mass. -/
private theorem rvb_A_int (gr : GridNodes ng) {Bs : ℝ} (hBs : 0 < Bs) (G₀ : ℝ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) (ω : e.GridΩ ng) (j : ℕ) :
    ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω j y =
      ∫ x in torusBox e.N, e.retainJ gr Bs n ω j x := by
  have hbox := rvb_box_finite e.N
  have hR : 0 < Bs ^ G₀ * 2 ^ n := mul_pos (Real.rpow_pos_of_pos hBs G₀) (by positivity)
  obtain ⟨hJm, B, hB⟩ := rvb_J_bd e gr Bs hn ω j
  have hgc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      stageG e.N (Bs ^ G₀ * 2 ^ n) (p.1 - p.2) := by
    have h := (rvb_lam_cont (N := e.N) hR).comp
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
      rvb_lam_bound (N := e.N) hR (p.1 - p.2) 0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h1 (hB p.2) (abs_nonneg _) (h0.trans h1)
  unfold Removal.retainA
  rw [integral_integral_swap hint]
  congr 1
  funext x
  rw [integral_mul_const]
  have hg : ∫ y in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) = 1 := by
    simp only [← sphereLam_eq_stageG]
    exact sphereLam_integral e.N hR x
  rw [hg, one_mul]

/-- `∫ J_n^*(s_{k+1}) = ∫ J_n^*(s_k) + h_k ∫ F_n^*(s_k)`. -/
private theorem rvb_J_succ (gr : GridNodes ng) (Bs : ℝ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N)
    (ω : e.GridΩ ng) (k : ℕ) :
    ∫ x in torusBox e.N, e.retainJ gr Bs n ω (k + 1) x =
      (∫ x in torusBox e.N, e.retainJ gr Bs n ω k x) + clockStep gr k *
        ∫ x in torusBox e.N, testZ (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
          (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤
            e.physE (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) i) n x := by
  have hbox := rvb_box_finite e.N
  obtain ⟨hJm, B, hB⟩ := rvb_J_bd e gr Bs hn ω k
  obtain ⟨-, -, hFm, hF0, hF1⟩ := rvb_test_int (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) hn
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
    simp only [Removal.retainJ, Finset.sum_range_succ]
    rfl
  rw [heq, integral_add hJi (hFi.const_mul _), integral_const_mul]

/-- The node form of the retained mean: `⟨A_n(s_j)⟩ = Σ_{k<j} h_k E[V⁻¹ ∫ F_n^*](s_k)`. -/
private theorem rvb_node [e.IsRegular] (hν : IsProbabilityMeasure e.shift)
    (hmass : e.law Set.univ ≤ 1)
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
  have hbox := rvb_box_finite e.N
  have hgood : ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ e.str ω.1 x := e.grid_str_nonneg hν gr
  have hIm : ∀ i, Measurable fun ω : e.GridΩ ng =>
      ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω i y := fun i =>
    ((apertureTail_retainA_measurable e gr Bs G₀ n i).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (torusBox e.N))).measurable
  have hIi : ∀ i, Integrable (fun ω : e.GridΩ ng =>
      ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω i y) (e.gridLaw hν gr) := fun i => by
    refine Integrable.of_bound (hIm i).aestronglyMeasurable
      (256 * (e.N : ℝ) ^ 2 * clockTime gr i * (e.N : ℝ) ^ 2) ?_
    filter_upwards [hgood] with ω hω
    obtain ⟨h0, h1⟩ := rvb_boxint_le (N := e.N)
      (fun y => (apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hn hω i y).1)
      (fun y => (apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hn hω i y).2.1)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hAint : Integrable (Function.uncurry fun (y : ℝ × ℝ) (ω : e.GridΩ ng) =>
      e.retainA gr Bs G₀ n ω j y) ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    refine Integrable.of_bound
      (apertureTail_retainA_measurable e gr Bs G₀ n j).aestronglyMeasurable
      (256 * (e.N : ℝ) ^ 2 * clockTime gr j) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hgood] with p hp
    obtain ⟨h0, h1, -⟩ := apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hn hp j p.1
    change ‖e.retainA gr Bs G₀ n p.2 j p.1‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hI0 : ∀ ω, ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω 0 y = 0 := fun ω => by
    rw [rvb_A_int e gr hBs G₀ hn ω 0]
    simp [Removal.retainJ]
  have hdiff : ∀ k ω, (∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω (k + 1) y) -
      ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω k y = clockStep gr k *
        ∫ x in torusBox e.N, testZ (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
          (Finset.univ.filter fun i => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤
            e.physE (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) i) n x := fun k ω => by
    rw [rvb_A_int e gr hBs G₀ hn ω (k + 1), rvb_A_int e gr hBs G₀ hn ω k,
      rvb_J_succ e gr Bs hn ω k]
    ring
  have htel : ∀ ω, ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω j y =
      ∑ k ∈ Finset.range j, ((∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω (k + 1) y) -
        ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω k y) := fun ω => by
    rw [Finset.sum_range_sub (fun i => ∫ y in torusBox e.N, e.retainA gr Bs G₀ n ω i y),
      hI0, sub_zero]
  obtain ⟨hGm, hGb⟩ := rvb_Gf e hτ0 hτ1 Bs hn
  unfold Removal.retainMean Removal.cAvg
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
  rw [← e.node_mean hmass hν gr hGm hGb k, integral_const_mul]
  ring

end Node

/-! ### The scale rows -/

section Rows

/-- `B^{−k}` as a real power is `(B⁻¹)^k`. -/
private theorem rvb_rpow_neg {B : ℝ} (hB : 0 < B) (k : ℕ) : B ^ (-(k : ℝ)) = B⁻¹ ^ k := by
  rw [Real.rpow_neg hB.le, Real.rpow_natCast, inv_pow]


/-- `e^{T/3}/2 ≤ 2^{n_top} ≤ e^{T/3}` for `T ≥ 0`, `n_top = ⌊T/(3 log 2)⌋`. -/
private theorem rvb_top_pow {T : ℝ} (hT : 0 ≤ T) :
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

/-- The copy-count tail: `T a e^{−n_cp e^{−T}/8} L ≤ η/4` for `L ≤ 1` and
`n_cp ≥ 32 T a e^T/η`. -/
private theorem rvb_tail {T a L k η : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hL1 : L ≤ 1)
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


/-- For large `K`, `A K^p e^{−cK}` is below the tenth power of `e^{−(log K)^4}`. -/
private theorem rvb_eventually {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (p : ℕ) :
    ∀ᶠ K : ℝ in atTop,
      A * K ^ p * Real.exp (-(c * K)) ≤ (Real.exp (Real.log K ^ 4))⁻¹ ^ 10 := by
  have hM : (0 : ℝ) < |Real.log A| + p + 11 := by positivity
  have hev : ∀ᶠ K : ℝ in atTop,
      ‖Real.log K ^ 4‖ ≤ c / (|Real.log A| + p + 11) * ‖id K‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := 4)).bound (div_pos hc hM)
  filter_upwards [hev, eventually_ge_atTop (Real.exp 1)] with K h hK
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos 1) hK
  have hL : 1 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hK
  have hL4 : 1 ≤ Real.log K ^ 4 := one_le_pow₀ hL
  have hLp : Real.log K ≤ Real.log K ^ 4 := le_self_pow₀ hL (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), id_eq, Real.norm_of_nonneg hK0.le] at h
  have h' : (|Real.log A| + p + 11) * Real.log K ^ 4 ≤ c * K := by
    have := mul_le_mul_of_nonneg_left h hM.le
    calc (|Real.log A| + p + 11) * Real.log K ^ 4
        ≤ (|Real.log A| + p + 11) * (c / (|Real.log A| + p + 11) * K) := this
      _ = c * K := by field_simp
  have h1 : Real.log A ≤ |Real.log A| * Real.log K ^ 4 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL4)
  have h2 : (p : ℝ) * Real.log K ≤ p * Real.log K ^ 4 :=
    mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)
  have key : Real.log A + p * Real.log K + -(c * K) ≤ -(10 * Real.log K ^ 4) := by
    nlinarith
  have e1 : A * K ^ p * Real.exp (-(c * K)) =
      Real.exp (Real.log A + p * Real.log K + -(c * K)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hA, Real.exp_natCast_mul, Real.exp_log hK0]
  have e2 : (Real.exp (Real.log K ^ 4))⁻¹ ^ 10 = Real.exp (-(10 * Real.log K ^ 4)) := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2]
  exact Real.exp_le_exp.2 key

/-- The initial row: `C 2^{−n} V⁻¹ √(E F⁽⁴⁾ E d) ≤ b/6` when `V⁻¹ E F⁽⁴⁾ ≤ e^{a K}`,
`V⁻¹ E d ≤ K²`, `e^{(a/2)K + K/3}/2 ≤ 2^n` and `12 C K e^{−K/3} ≤ b`. -/
private theorem rvb_row_init {Ci K a V X Y P b : ℝ} (hCi : 0 < Ci) (hK : 0 ≤ K) (hV : 0 < V)
    (hX : X ≤ V * Real.exp (a * K)) (hY0 : 0 ≤ Y) (hY : Y ≤ V * K ^ 2)
    (hP : Real.exp (a / 2 * K + K / 3) / 2 ≤ P)
    (hR : 12 * Ci * K ^ 1 * Real.exp (-(1 / 3 * K)) ≤ b) :
    Ci / (P * V) * Real.sqrt (X * Y) ≤ b / 6 := by
  set u := Real.exp (a / 2 * K) with hu
  set v := Real.exp (K / 3) with hv
  have hu0 : 0 < u := Real.exp_pos _
  have hv0 : 0 < v := Real.exp_pos _
  have hu2 : u ^ 2 = Real.exp (a * K) := by
    rw [hu, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hP' : u * v / 2 ≤ P := by rwa [hu, hv, ← Real.exp_add]
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP'
  set Z := V * u * K with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hXY : X * Y ≤ Z ^ 2 := by
    calc X * Y ≤ V * Real.exp (a * K) * Y := mul_le_mul_of_nonneg_right hX hY0
      _ ≤ V * Real.exp (a * K) * (V * K ^ 2) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = Z ^ 2 := by rw [hZ, ← hu2]; ring
  have hsq : Real.sqrt (X * Y) ≤ Z := by
    calc Real.sqrt (X * Y) ≤ Real.sqrt (Z ^ 2) := Real.sqrt_le_sqrt hXY
      _ = Z := Real.sqrt_sq hZ0
  have hexp : Real.exp (-(1 / 3 * K)) = v⁻¹ := by
    rw [hv, ← Real.exp_neg]
    congr 1
    ring
  rw [hexp, pow_one] at hR
  calc Ci / (P * V) * Real.sqrt (X * Y) ≤ Ci / (P * V) * Z :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Ci * u * K / P := by rw [hZ]; field_simp
    _ ≤ Ci * u * K / (u * v / 2) := by
        gcongr
    _ = 2 * Ci * K * v⁻¹ := by field_simp
    _ ≤ b / 6 := by linarith

/-- The terminal row: `C Cst e^{gK} 4^n (1 + log N) e^{−T} ≤ b/6` when `2^n ≤ e^{T/3}`,
`1 + log N ≤ K²`, `T/3 ≥ gK + K/3` and `6 C Cst K² e^{−K/3} ≤ b`. -/
private theorem rvb_row_term {Ct Cst g K T P L b : ℝ} (hCt : 0 < Ct) (hCst : 0 < Cst)
    (hP0 : 0 ≤ P) (hP : P ≤ Real.exp (T / 3)) (hL0 : 0 ≤ L) (hL : L ≤ K ^ 2)
    (hT : g * K + K / 3 ≤ T / 3)
    (hR : 6 * Ct * Cst * K ^ 2 * Real.exp (-(1 / 3 * K)) ≤ b) :
    Ct * (Cst * Real.exp (g * K)) * P ^ 2 * L * Real.exp (-T) ≤ b / 6 := by
  have hP2 : P ^ 2 ≤ Real.exp (2 * T / 3) := by
    calc P ^ 2 ≤ Real.exp (T / 3) ^ 2 := pow_le_pow_left₀ hP0 hP 2
      _ = Real.exp (2 * T / 3) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hexp : Real.exp (g * K) * Real.exp (2 * T / 3) * Real.exp (-T) ≤
      Real.exp (-(1 / 3 * K)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc Ct * (Cst * Real.exp (g * K)) * P ^ 2 * L * Real.exp (-T)
      ≤ Ct * (Cst * Real.exp (g * K)) * Real.exp (2 * T / 3) * K ^ 2 * Real.exp (-T) := by
        gcongr
    _ = Ct * Cst * K ^ 2 *
          (Real.exp (g * K) * Real.exp (2 * T / 3) * Real.exp (-T)) := by ring
    _ ≤ Ct * Cst * K ^ 2 * Real.exp (-(1 / 3 * K)) := by gcongr
    _ ≤ b / 6 := by linarith

/-- The drift rows: `(24ε + 2C b^{50} + 120e^{−T}) I ≤ b^{10}/2` for `b = 𝓑⁻¹`, `ε ≤ b^{100}`,
`I ≤ 𝓑`, `I ≤ K^4`, `T ≥ K`, `144 b^{89} ≤ 1`, `12 C b^{39} ≤ 1` and
`720 K^4 e^{−K} ≤ b^{10}`. -/
private theorem rvb_row_drift {C₁ K T ε b B I : ℝ} (hb0 : 0 < b)
    (hbB : b * B = 1) (hI0 : 0 ≤ I) (hIB : I ≤ B) (hIK : I ≤ K ^ 4)
    (hε : ε ≤ b ^ 100) (hKT : K ≤ T) (h1 : 144 * b ^ 89 ≤ 1) (h2 : 12 * C₁ * b ^ 39 ≤ 1)
    (hR : 720 * K ^ 4 * Real.exp (-(1 * K)) ≤ b ^ 10) :
    (24 * ε + 2 * C₁ * b ^ 50 + 120 * Real.exp (-T)) * I ≤ b ^ 10 / 2 := by
  have hbI : b * I ≤ 1 := hbB ▸ mul_le_mul_of_nonneg_left hIB hb0.le
  have e1 : 24 * ε * I ≤ b ^ 10 / 6 := by
    calc 24 * ε * I ≤ 24 * b ^ 100 * I := by gcongr
      _ = (144 * b ^ 89) * (b * I) * b ^ 10 / 6 := by ring
      _ ≤ 1 * 1 * b ^ 10 / 6 := by gcongr
      _ = b ^ 10 / 6 := by ring
  have e2 : 2 * C₁ * b ^ 50 * I ≤ b ^ 10 / 6 := by
    calc 2 * C₁ * b ^ 50 * I = (12 * C₁ * b ^ 39) * (b * I) * b ^ 10 / 6 := by ring
      _ ≤ 1 * 1 * b ^ 10 / 6 := by gcongr
      _ = b ^ 10 / 6 := by ring
  have e3 : 120 * Real.exp (-T) * I ≤ b ^ 10 / 6 := by
    have h : Real.exp (-T) ≤ Real.exp (-(1 * K)) := Real.exp_le_exp.2 (by linarith)
    calc 120 * Real.exp (-T) * I ≤ 120 * Real.exp (-(1 * K)) * K ^ 4 := by gcongr
      _ = 720 * K ^ 4 * Real.exp (-(1 * K)) / 6 := by ring
      _ ≤ b ^ 10 / 6 := by gcongr
  calc (24 * ε + 2 * C₁ * b ^ 50 + 120 * Real.exp (-T)) * I
      = 24 * ε * I + 2 * C₁ * b ^ 50 * I + 120 * Real.exp (-T) * I := by ring
    _ ≤ b ^ 10 / 6 + b ^ 10 / 6 + b ^ 10 / 6 := by linarith
    _ = b ^ 10 / 2 := by ring

end Rows

/-! ### The end of the iteration (§56.1 [sub:decay-1]) -/

/-- The mesh `h₀ = η/(8D + 8)` makes the Riemann error `2 D h₀` at most `η/4`. -/
private theorem rvb_mesh {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η) :
    2 * (D * (η / (8 * D + 8))) ≤ η / 4 := by
  have h8 : 0 < 8 * D + 8 := by linarith
  rw [mul_div_assoc', ← mul_div_assoc, div_le_div_iff₀ h8 (by norm_num)]
  nlinarith

/-- The end of the iteration: the energy at `T` against the mean of `A` at the top index, from a
terminal bound with the loss `e^{gK}`. -/
theorem reverse_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cst G₀ af Cs g : ℝ) (hCst : 0 < Cst)
    (hG₀ : 500 ≤ G₀) (hg : 0 ≤ g) : ∃ K₀ : ℝ,
    ∀ K ℬ : ℝ, K₀ ≤ K → ∀ (T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N → (3 * max g (af / 2) + 1) * K ≤ T → ℬ ^ G₀ * 2 ^ topIndex T ≤ N →
    ∀ η : ℝ, 0 < η → ∀ κc q ε : ℝ, ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular →
      e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar → e.τ = τ → n₀ ≤ e.ncp →
      StageHyp e K ℬ af T κc q ε →
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∑ i, scatAlpha (e.state w A y) i) T ≤
        Cst * Real.exp (-T + g * K) →
      ∃ hν : IsProbabilityMeasure e.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      StageGrid gr h₀ T →
        e.energy T - ℬ ^ (-10 : ℝ) - η ≤ 2 * e.retainMean hν gr ℬ G₀ (topIndex T) ng := by
  obtain ⟨C₁, hC₁, hdrift⟩ := rvb_drift
  obtain ⟨Ci, hCi, hini⟩ := sphere_initial
  obtain ⟨Ct, hCt, hter⟩ := sphere_terminal
  obtain ⟨K₁, h₁⟩ := eventually_atTop.1
    ((rvb_eventually (A := 720) (c := 1) (by norm_num) one_pos 4).and
      ((rvb_eventually (A := 12 * Ci) (c := 1 / 3) (by positivity) (by norm_num) 1).and
        (rvb_eventually (A := 6 * Ct * Cst) (c := 1 / 3) (by positivity) (by norm_num) 2)))
  refine ⟨max K₁ (max 144 (max (12 * C₁) 1)), fun K ℬ hK T τ N _ sig Astar _ _ hsc htime hbox
    η hη κc q ε => ?_⟩
  refine ⟨max (⌈Real.exp T / τ⌉₊ + 1) (max (⌈32 / τ⌉₊ + 1)
    ⌈32 * (T * (24 * 64 / Real.pi ^ 2 * (N : ℝ) ^ 2)) * Real.exp T / η⌉₊),
    fun e hreg hχe hN _ _ hτe hn hstage hterm => ?_⟩
  have := hreg
  -- the constants
  have hK1 : 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hK
  have hK144 : 144 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKC : 12 * C₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hK
  obtain ⟨hE1, hE2, hE3⟩ := h₁ K ((le_max_left _ _).trans hK)
  have hK0 : 0 < K := by linarith
  have hBK4 : K ^ 4 ≤ ℬ := hsc.box_ge
  have hKB : K ≤ ℬ := le_trans (le_self_pow₀ hK1 (by norm_num)) hBK4
  have hB1 : 1 ≤ ℬ := hK1.trans hKB
  have hB0 : 0 < ℬ := by linarith
  set b := ℬ⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 hB0
  have hbB : b * ℬ = 1 := inv_mul_cancel₀ hB0.ne'
  have hbrpow : ∀ k : ℕ, ℬ ^ (-(k : ℝ)) = b ^ k := fun k => rvb_rpow_neg hB0 k
  have hE : (Real.exp (Real.log K ^ 4))⁻¹ ^ 10 ≤ b ^ 10 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 10
    refine inv_anti₀ hB0 ?_
    calc ℬ = Real.exp (Real.log ℬ) := (Real.exp_log hB0).symm
      _ ≤ Real.exp (Real.log K ^ 4) := Real.exp_le_exp.2 hsc.box_le
  -- the range of `T` and `τ`
  have hTK : K ≤ T := hsc.time_ge
  have hT1 : 1 ≤ T := hK1.trans hTK
  have hT0 : 0 ≤ T := by linarith
  have hτ0 : 0 < e.τ := hτe ▸ hsc.tau_pos
  have hτT : e.τ ≤ Real.exp (-(2 * T)) := hτe ▸ hsc.tau_le
  have hτ1 : e.τ < 1 := lt_of_le_of_lt hτT (Real.exp_lt_one_iff.2 (by linarith))
  have hTg : g * K + K / 3 ≤ T / 3 := by
    have : (3 * g + 1) * K ≤ T := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left g (af / 2)]) hK0.le) htime
    linarith
  have hTa : af / 2 * K + K / 3 ≤ T / 3 := by
    have : (3 * (af / 2) + 1) * K ≤ T := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_right g (af / 2)]) hK0.le) htime
    linarith
  -- the copy count
  have hn1 : ⌈Real.exp T / e.τ⌉₊ + 1 ≤ e.ncp := by
    rw [hτe]
    exact le_trans (le_max_left _ _) hn
  have hn2 : ⌈32 / e.τ⌉₊ + 1 ≤ e.ncp := by
    rw [hτe]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : ⌈32 * (T * (24 * 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2)) * Real.exp T / η⌉₊ ≤
      e.ncp := by
    rw [hN]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hncp : 0 < e.ncp := by omega
  have hp : 1 / ((e.ncp : ℝ) * e.τ) ≤ Real.exp (-T) := by
    have h1 : Real.exp T / e.τ ≤ e.ncp :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp T / e.τ⌉₊ ≤ e.ncp))
    have h2 : Real.exp T ≤ e.ncp * e.τ := (div_le_iff₀ hτ0).1 h1
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) h2
  have hk : 32 * (T * (24 * 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2)) * Real.exp T / η ≤
      (e.ncp : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn3)
  -- the law, the side and the retained threshold
  have hν : IsProbabilityMeasure e.shift := e.shift_isProb (by rw [hχe]; exact hχ)
  have hV : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast NeZero.pos e.N
    positivity
  obtain ⟨hpow1, hpow2⟩ := rvb_top_pow hT0
  set n := topIndex T with hndef
  have hnN : (2 : ℝ) ^ n ≤ e.N := by
    rw [hN]
    refine le_trans ?_ hbox
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hB1 (by linarith))
  have hθ0 : 0 < ℬ ^ (-100 : ℝ) := Real.rpow_pos_of_pos hB0 _
  have hθ1 : ℬ ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB1 (by norm_num)
  have hθ : ℬ ^ (-100 : ℝ) = b ^ 100 := by
    rw [← hbrpow 100]
    norm_num
  have hsθ : Real.sqrt (ℬ ^ (-100 : ℝ)) = b ^ 50 := by
    rw [hθ, show b ^ 100 = (b ^ 50) ^ 2 by rw [← pow_mul]]
    exact Real.sqrt_sq (by positivity)
  have hε : ε ≤ b ^ 100 := hθ ▸ hstage.eps_le
  -- the drift
  have hd := hdrift e hτ0 T hT1 hτT hp hn2 κc q ε hstage.incident n hnN _ hθ0 hθ1
  rw [hsθ] at hd
  -- the energy on `[0, T]`
  have hbd : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
    filter_upwards [e.str_nonneg] with w hw A y
    have hU := rvb_exp_unitary e hτ0.le hτ1.le hw A y
    have hd0 : 0 ≤ transEnergy (e.state w A y) := by
      rw [transEnergy_eq_sum_siteEnergy]
      exact Finset.sum_nonneg fun i _ => rvb_site_nonneg _ i
    rw [abs_of_nonneg hd0]
    exact transEnergy_le hU
  have hEc : Continuous fun s => e.energy s := by
    unfold Removal.energy
    exact continuous_const.mul
      (e.mean_continuous hreg.mass hν (rvb_trans_meas e) hbd)
  have hEs : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ K ^ 2 := fun s hs => by
    have hbdd : BddAbove (e.energy '' Set.Icc 0 T) := (isCompact_Icc.image hEc).bddAbove
    exact (le_csSup hbdd (Set.mem_image_of_mem _ hs)).trans hstage.fsup_le
  have hIE : ∫ s in (0 : ℝ)..T, e.energy s ≤ K ^ 2 * T := by
    have h := intervalIntegral.integral_mono_on hT0 (hEc.intervalIntegrable (μ := volume) 0 T)
      (continuous_const.intervalIntegrable (μ := volume) 0 T) hEs
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith
  have hIE4 : ∫ s in (0 : ℝ)..T, e.energy s ≤ K ^ 4 := by
    refine hIE.trans ?_
    calc K ^ 2 * T ≤ K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hsc.time_le (by positivity)
      _ = K ^ 4 := by ring
  have hIE0 : 0 ≤ ∫ s in (0 : ℝ)..T, e.energy s := by
    refine intervalIntegral.integral_nonneg hT0 fun s hs => ?_
    unfold Removal.energy Removal.mean
    refine mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg_of_ae ?_)
    filter_upwards [e.str_nonneg] with w _
    unfold clockMix
    refine Finset.sum_nonneg fun A _ => mul_nonneg (rvb_cw_nonneg e.m hs.1 A)
      (integral_nonneg fun y => ?_)
    change (0 : ℝ) ≤ transEnergy (e.state w A y)
    rw [transEnergy_eq_sum_siteEnergy]
    exact Finset.sum_nonneg fun i _ => rvb_site_nonneg _ i
  have h144 : 144 * b ^ 89 ≤ 1 := by
    have h1 : 144 * b ≤ 1 := by
      calc 144 * b ≤ ℬ * b := mul_le_mul_of_nonneg_right (hK144.trans hKB) hb0.le
        _ = 1 := by rw [mul_comm]; exact hbB
    have h2 : b ^ 89 ≤ b :=
      (pow_le_pow_of_le_one hb0.le (inv_le_one_of_one_le₀ hB1) (by norm_num : 1 ≤ 89)).trans_eq
        (pow_one b)
    linarith
  have h12 : 12 * C₁ * b ^ 39 ≤ 1 := by
    have h1 : 12 * C₁ * b ≤ 1 := by
      calc 12 * C₁ * b ≤ ℬ * b := mul_le_mul_of_nonneg_right (hKC.trans hKB) hb0.le
        _ = 1 := by rw [mul_comm]; exact hbB
    have h2 : b ^ 39 ≤ b :=
      (pow_le_pow_of_le_one hb0.le (inv_le_one_of_one_le₀ hB1) (by norm_num : 1 ≤ 39)).trans_eq
        (pow_one b)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have hdrow := rvb_row_drift (C₁ := C₁) (ε := ε) (K := K) (T := T) (b := b) (B := ℬ) hb0 hbB hIE0
    (hIE4.trans hBK4) hIE4 hε hTK h144 h12 (hE1.trans hE)
  -- the initial row
  have hE0 : e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
    unfold Removal.energy
    rw [rvb_mean_zero e hncp transEnergy]
  have hY : ∫ w, transEnergy (e.initial w) ∂e.law ≤ (e.N : ℝ) ^ 2 * K ^ 2 := by
    have h := hEs 0 ⟨le_rfl, hT0⟩
    rw [hE0] at h
    exact (inv_mul_le_iff₀ hV).1 h
  have h2n : Real.exp (af / 2 * K + K / 3) / 2 ≤ (2 : ℝ) ^ n := by
    refine le_trans ?_ hpow2
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 hTa) zero_le_two
  have hrowI := rvb_row_init (b := b ^ 10) hCi hK0.le hV ((inv_mul_le_iff₀ hV).1 hstage.fourth)
    (integral_nonneg fun w => by
      rw [transEnergy_eq_sum_siteEnergy]
      exact Finset.sum_nonneg fun i _ => rvb_site_nonneg _ i)
    hY h2n (hE2.trans hE)
  have hinit := (rvb_init e hncp hτ0.le hτ1.le hnN).trans (hini e n hnN)
  -- the terminal row
  have hterm' : ((e.N : ℝ) ^ 2)⁻¹ *
      e.mean (fun w A y => ∑ x, scatAlpha (e.state w A y) x) T ≤
      Cst * Real.exp (g * K) * (Real.exp (-T) + e.τ) := by
    refine hterm.trans ?_
    rw [Real.exp_add, show Cst * (Real.exp (-T) * Real.exp (g * K)) =
      Cst * Real.exp (g * K) * Real.exp (-T) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hqT := hter e (Cst * Real.exp (g * K)) T hT0 hτ0 hτT hterm' n hnN
  have hpw : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hpw] at hqT
  have hNpos : (1 : ℝ) ≤ e.N := by exact_mod_cast NeZero.pos e.N
  have hL0 : 0 ≤ 1 + Real.log e.N := by
    have := Real.log_nonneg hNpos
    linarith
  have hL : 1 + Real.log e.N ≤ K ^ 2 := by
    rw [hN]
    exact hsc.side
  have hrowT := rvb_row_term (g := g) (K := K) (T := T) (b := b ^ 10) hCt hCst
    (by positivity) hpow1 hL0 hL hTg (hE3.trans hE)
  -- the copy-count tail
  have hmass : e.law.real Set.univ ≤ 1 := e.law_real_le_one
  have htail := rvb_tail (L := e.law.real Set.univ) hT0
    (by positivity : (0 : ℝ) ≤ 24 * 64 / Real.pi ^ 2 * (e.N : ℝ) ^ 2) hmass hη hk
  -- the mesh
  have hD0 : 0 ≤ 2 * (e.m : ℝ) * (256 * (e.N : ℝ) ^ 2) * T := by positivity
  refine ⟨hν, η / (8 * (2 * e.m * (256 * (e.N : ℝ) ^ 2) * T) + 8), by positivity,
    fun ng gr hgr => ?_⟩
  obtain ⟨⟨hmesh, hgT⟩, -⟩ := hgr
  have hnode := rvb_node e hν hreg.mass hτ0.le hτ1.le gr hB0 G₀ hnN ng
  obtain ⟨hGm, hGbd⟩ := rvb_Gf e hτ0.le hτ1.le ℬ hnN
  have := hν
  have hriem := e.riemann_mean hreg.mass gr hGm hGbd (by positivity) ng le_rfl hmesh
  rw [hgT] at hriem
  have hh := rvb_mesh hD0 hη
  rw [hnode]
  have habs := abs_le.1 hriem
  have hrpow10 : ℬ ^ (-10 : ℝ) = b ^ 10 := by
    rw [← hbrpow 10]
    norm_num
  rw [hrpow10]
  have hb10 : 0 < b ^ 10 := pow_pos hb0 10
  linarith [habs.1]

end AndersonEdge
