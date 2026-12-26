module

public import Anderson2D.Variation.FrozenFirst
public import AndersonEdge.Removal.FrozenBase
public import AndersonEdge.Removal.SphereDrift

/-!
# The first line of the frozen scores

The generator of the first frozen score variation of §54.5 [sub:clock-5], for an arbitrary real
symmetric matrix.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Rows of a unitary symmetric matrix and the closure of one label (§54.5 [sub:clock-5]) -/

section FrozenRows

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem ff_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (i k : κ) :
    ∑ l, S i l * conj (S k l) = if i = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_l |S_il|² = 1` for unitary `S`. -/
private theorem ff_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (i : κ) :
    ∑ l, ‖S i l‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (ff_row hS i i)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `Σ_{l ≠ i} |S_il|² = ϖ_i` for unitary `S`. -/
private theorem ff_row_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (i : κ) :
    ∑ l ∈ Finset.univ.erase i, ‖S i l‖ ^ 2 = cAp S i := by
  rw [cAp, ← ff_row_norm hS i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- `ϖ_i ≥ 0` for unitary `S`. -/
private theorem ff_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (i : κ) :
    0 ≤ cAp S i := by
  rw [← ff_row_erase hS i]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
/-- `ϖ_i ≤ 1`. -/
private theorem ff_cAp_le_one (S : Matrix κ κ ℂ) (i : κ) : cAp S i ≤ 1 := by
  unfold cAp
  nlinarith [sq_nonneg ‖S i i‖]

/-- `|S_ii| ≤ 1` for unitary `S`. -/
private theorem ff_diag_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (i : κ) :
    ‖S i i‖ ≤ 1 := by
  have h := ff_cAp_nonneg hS i
  unfold cAp at h
  nlinarith [norm_nonneg (S i i)]

/-- `|S_il|² ≤ ϖ_i` for `l ≠ i` and unitary `S`. -/
private theorem ff_entry_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {i l : κ}
    (h : l ≠ i) : ‖S i l‖ ^ 2 ≤ cAp S i := by
  rw [← ff_row_erase hS i]
  exact Finset.single_le_sum (f := fun l => ‖S i l‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)

omit [Fintype κ] [DecidableEq κ] in
/-- `S_ba = S_ab` for symmetric `S`. -/
private theorem ff_sym {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) (a b : κ) : S b a = S a b := by
  have h := congrFun (congrFun hsym a) b
  simpa [Matrix.transpose_apply] using h

/-- For unitary `S`, `|D_a| ≤ K ϖ_a` when `|X_l − X_a| ≤ K` for all `l`. -/
private theorem ff_vecD_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ)
    {K : ℝ} (hK : ∀ l, ‖X l - X a‖ ≤ K) : ‖vecD S X a‖ ≤ K * cAp S a := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hD : vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
    simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ff_row_norm hS a, one_smul]
  rw [hD]
  calc ‖∑ l, ‖S a l‖ ^ 2 • (X l - X a)‖ ≤ ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    _ = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, norm_zero, mul_zero,
          zero_add]
    _ ≤ ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * K :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hK l) (sq_nonneg _)
    _ = K * cAp S a := by rw [← Finset.sum_mul, ff_row_erase hS a, mul_comm]

/-- `0 ≤ |D_a|²/ϖ_a ≤ K²` for unitary `S` when `|X_l − X_a| ≤ K` for all `l`. -/
private theorem ff_ratio_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) {K : ℝ} (hK : ∀ l, ‖X l - X a‖ ≤ K) :
    0 ≤ ‖vecD S X a‖ ^ 2 / cAp S a ∧ ‖vecD S X a‖ ^ 2 / cAp S a ≤ K ^ 2 := by
  have hw := ff_cAp_nonneg hS a
  have hw1 := ff_cAp_le_one S a
  have hD := ff_vecD_le hS X a hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a)
  refine ⟨div_nonneg (sq_nonneg _) hw, ?_⟩
  rcases hw.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; positivity
  rw [div_le_iff₀ hpos]
  have h1 : ‖vecD S X a‖ ^ 2 ≤ (K * cAp S a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  nlinarith [mul_nonneg (sq_nonneg K) hw]

/-- `Y_ab` and `Y_ba` share the real part and have opposite imaginary parts, `a ≠ b`. -/
private theorem ff_vecY_swap (S : Matrix κ κ ℂ) (X : κ → F) {a b : κ} (hab : a ≠ b) :
    (vecY S X a b).1 = (vecY S X b a).1 ∧ (vecY S X a b).2 = -(vecY S X b a).2 := by
  simp only [vecY, hab, Ne.symm hab, ite_false, sub_zero]
  constructor
  · refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← neg_smul]
    congr 1
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

/-- `|Y_ab|² = |Y_ba|²`. -/
private theorem ff_vecYsq_comm (S : Matrix κ κ ℂ) (X : κ → F) (a b : κ) :
    vecYsq S X a b = vecYsq S X b a := by
  by_cases hab : a = b
  · rw [hab]
  obtain ⟨h1, h2⟩ := ff_vecY_swap S X hab
  rw [vecYsq, vecYsq, h1, h2, norm_neg]

private theorem ff_vecYsq_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a b : κ) :
    0 ≤ vecYsq S X a b := by
  unfold vecYsq; positivity

/-- The centroid identity of §54.5 [sub:clock-5]: with `c = D/ϖ`,
`|D'|²/ϖ' − |D|²/ϖ = 2⟨c, ΔD⟩ − |c|²Δϖ + |ΔD − cΔϖ|²/ϖ'`, a zero aperture forcing a zero
datum. -/
private theorem ff_centroid (D D' : F) (w w' : ℝ) (hD : w = 0 → D = 0) (hD' : w' = 0 → D' = 0) :
    ‖D'‖ ^ 2 / w' - ‖D‖ ^ 2 / w =
      2 * inner ℝ (w⁻¹ • D) (D' - D) - ‖w⁻¹ • D‖ ^ 2 * (w' - w) +
        ‖(D' - D) - (w' - w) • (w⁻¹ • D)‖ ^ 2 / w' := by
  by_cases hw : w = 0
  · rw [hD hw, hw]
    simp
  obtain ⟨c, rfl⟩ : ∃ c, D = w • c := ⟨w⁻¹ • D, by rw [smul_smul, mul_inv_cancel₀ hw, one_smul]⟩
  rw [smul_smul, inv_mul_cancel₀ hw, one_smul]
  by_cases hw' : w' = 0
  · rw [hD' hw', hw']
    simp only [norm_zero, div_zero, zero_sub, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  have e : D' - w • c - (w' - w) • c = D' - w' • c := by module
  rw [e, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm c D']
  field_simp
  ring

/-- `|Re(w p)|² + |Im(w p)|² = |w|²(|p₁|² + |p₂|²)`. -/
private theorem ff_cmul_normsq (w : ℂ) (p : F × F) :
    ‖(cmul w p).1‖ ^ 2 + ‖(cmul w p).2‖ ^ 2 = ‖w‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  simp only [cmul]
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_apply, real_inner_comm p.2 p.1]
  ring

/-- `⟨c, Re(w p)⟩ = Re w ⟨c, p₁⟩ − Im w ⟨c, p₂⟩`. -/
private theorem ff_inner_cmul (c : F) (w : ℂ) (p : F × F) :
    inner ℝ c (cmul w p).1 = w.re * inner ℝ c p.1 - w.im * inner ℝ c p.2 := by
  simp only [cmul, inner_sub_right, real_inner_smul_right]

/-- `2 Re(γ t p) = Re(γ (2t p))`. -/
private theorem ff_cmul_two (γ t : ℂ) (p : F × F) :
    (2 : ℝ) • (cmul (γ * t) p).1 = (cmul γ (cmul (2 * t) p)).1 := by
  simp only [cmul, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  module

/-- `‖γ‖ ≤ 2/ϖ` on the unit circle, `‖s‖ < 1`. -/
private theorem ff_gamma_le {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma s z‖ ≤ 2 / closeAperture s := by
  have h1 : 1 - ‖s‖ ≤ ‖1 - s * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (s * z)
    rw [norm_one, norm_mul, hz, mul_one] at this
    linarith
  have hs0 := norm_nonneg s
  have hp : 0 < 1 - ‖s‖ := by linarith
  rw [closeGamma, norm_div, hz, closeAperture, div_le_div_iff₀ (hp.trans_le h1) (by nlinarith)]
  nlinarith

/-- `ϖ > 0` for `‖s‖ < 1`. -/
private theorem ff_aperture_pos {s : ℂ} (hs : ‖s‖ < 1) : 0 < closeAperture s := by
  rw [closeAperture]; nlinarith [norm_nonneg s]

/-- `1 − z s ≠ 0` for `‖z‖ ≤ 1` and `‖s‖ < 1`. -/
private theorem ff_denom_ne {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - z * s ≠ 0 := by
  intro h
  have h1 : ‖z * s‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hs
  rw [show z * s = 1 by linear_combination -h, norm_one] at h1
  exact lt_irrefl _ h1

/-- `y ↦ γ(z(y))` is measurable. -/
private theorem ff_gamma_measurable (s : ℂ) (β : ℝ) :
    Measurable fun y : ℝ => closeGamma s (closePhase β y) := by
  unfold closeGamma closePhase
  fun_prop

/-- A continuous function of `γ(z(y))` is integrable under a finite law, `‖s‖ < 1`. -/
private theorem ff_gamma_integrable {s : ℂ} (hs : ‖s‖ < 1) {β : ℝ} (hβ : 0 < β)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : Continuous g) : Integrable (fun y => g (closeGamma s (closePhase β y))) ν := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) (2 / closeAperture s)).exists_bound_of_continuousOn
      hg.continuousOn
  refine Integrable.of_bound (hg.comp_aestronglyMeasurable
      (ff_gamma_measurable s β).aestronglyMeasurable) C (ae_of_all _ fun y => hC _ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ff_gamma_le hs (norm_closePhase hβ y)

omit [InnerProductSpace ℝ F] in
/-- The square kept at a regular closing mark: with `ϖ' ≤ 4Λ`,
`|X₁ + X₂|²/ϖ' ≥ r(|X₁|²/2 − |X₂|²)/(4Λ)` for `r ∈ [0, 1]`, a zero aperture forcing
`X₁ + X₂ = 0`. -/
private theorem ff_sq_low {X₁ X₂ : F} {w' Λ r : ℝ} (hw' : 0 ≤ w') (hwΛ : w' ≤ 4 * Λ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h0 : w' = 0 → X₁ + X₂ = 0) :
    r / (8 * Λ) * ‖X₁‖ ^ 2 - r / (4 * Λ) * ‖X₂‖ ^ 2 ≤ ‖X₁ + X₂‖ ^ 2 / w' := by
  have hΛ : 0 ≤ Λ := by linarith
  have hR : 0 ≤ ‖X₁ + X₂‖ ^ 2 / w' := div_nonneg (sq_nonneg _) hw'
  rcases hΛ.eq_or_lt with hΛ0 | hΛ0
  · rw [← hΛ0]; simpa using hR
  have hpar : ‖X₁‖ ^ 2 ≤ 2 * ‖X₁ + X₂‖ ^ 2 + 2 * ‖X₂‖ ^ 2 := by
    have h := norm_sub_le (X₁ + X₂) X₂
    rw [add_sub_cancel_right] at h
    nlinarith [norm_nonneg (X₁ + X₂), norm_nonneg X₂, norm_nonneg X₁,
      sq_nonneg (‖X₁ + X₂‖ - ‖X₂‖)]
  rcases hw'.eq_or_lt with hw0 | hwpos
  · have hX : X₂ = -X₁ := by
      have := h0 hw0.symm
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact this
    rw [hX, norm_neg]
    have : r / (8 * Λ) * ‖X₁‖ ^ 2 - r / (4 * Λ) * ‖X₁‖ ^ 2 = -(r / (8 * Λ) * ‖X₁‖ ^ 2) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ r / (8 * Λ) * ‖X₁‖ ^ 2 := by positivity
    have := div_nonneg (sq_nonneg ‖X₁ + -X₁‖) hw'
    linarith
  have h1 : ‖X₁ + X₂‖ ^ 2 / (4 * Λ) ≤ ‖X₁ + X₂‖ ^ 2 / w' :=
    div_le_div_of_nonneg_left (sq_nonneg _) hwpos hwΛ
  have h2 : r / (8 * Λ) * ‖X₁‖ ^ 2 - r / (4 * Λ) * ‖X₂‖ ^ 2 ≤ r * (‖X₁ + X₂‖ ^ 2 / (4 * Λ)) := by
    have e1 : r / (8 * Λ) * ‖X₁‖ ^ 2 - r / (4 * Λ) * ‖X₂‖ ^ 2 =
        r / (8 * Λ) * (‖X₁‖ ^ 2 - 2 * ‖X₂‖ ^ 2) := by field_simp; ring
    have e2 : r * (‖X₁ + X₂‖ ^ 2 / (4 * Λ)) = r / (8 * Λ) * (2 * ‖X₁ + X₂‖ ^ 2) := by
      field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : r * (‖X₁ + X₂‖ ^ 2 / (4 * Λ)) ≤ ‖X₁ + X₂‖ ^ 2 / (4 * Λ) := by
    have : 0 ≤ ‖X₁ + X₂‖ ^ 2 / (4 * Λ) := by positivity
    nlinarith
  linarith

/-- §54.5 [sub:clock-5], at `a = c`: the new centroid numerator after closing `b`,
`D'_a = D_a + 2 Re(γ Ŝ_ab Ŷ_ba) + |γ|² |Ŝ_ab|² D_b`. -/
private theorem ff_vecD_close {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {a b : κ} (hab : a ≠ b) (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    vecD (redheffer S b z) X a = vecD S X a +
      (2 : ℝ) • (cmul (closeGamma (S b b) z * S a b) (vecY S X b a)).1 +
      (‖closeGamma (S b b) z‖ ^ 2 * ‖S a b‖ ^ 2) • vecD S X b := by
  have h := first_variation' hS X b hb hz hab hab
  have hϖ0 : closeAperture (S b b) ≠ 0 := (ff_aperture_pos hb).ne'
  have hϖ : (closeAperture (S b b) : ℂ) ≠ 0 := by exact_mod_cast hϖ0
  have e1 : closeU (S b b) z / (closeAperture (S b b) : ℂ) = closeGamma (S b b) z := by
    rw [closeU, mul_div_cancel_left₀ _ hϖ]
  have e2 : conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) =
      conj (closeGamma (S b b) z) := by
    rw [closeU, map_mul, Complex.conj_ofReal, mul_div_cancel_left₀ _ hϖ]
  have e3 : ‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 = ‖closeGamma (S b b) z‖ ^ 2 := by
    rw [closeU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hϖ0)]
  have e4 : ((‖closeGamma (S b b) z‖ ^ 2 : ℝ) : ℂ) * S a b * conj (S a b) =
      ((‖closeGamma (S b b) z‖ ^ 2 * ‖S a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  obtain ⟨h1, h2⟩ := ff_vecY_swap S X hab
  unfold vecD
  rw [h, e1, e2, e3, e4]
  simp only [Prod.fst_add, cmul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, h1,
    h2, ← map_mul, Complex.conj_re, Complex.conj_im]
  module

omit [Fintype κ] in
/-- The new aperture of a surviving label after closing `b`, `S` symmetric:
`ϖ'_a = ϖ_a − 2 Re(γ Ŝ_ab² conj Ŝ_aa) − |γ|² |Ŝ_ab|⁴`. -/
private theorem ff_cAp_close {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) {a b : κ} (hab : a ≠ b)
    (z : ℂ) :
    cAp (redheffer S b z) a = cAp S a - 2 * (closeGamma (S b b) z * S a b ^ 2 * conj (S a a)).re -
      ‖closeGamma (S b b) z‖ ^ 2 * (‖S a b‖ ^ 2) ^ 2 := by
  rw [cAp, cAp, redheffer_offLabel S b z hab hab, ff_sym hsym a b]
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, pow_two]
  ring

/-- Closing a decoupled label `b` (`|S_bb| = 1`, `S` unitary and symmetric) leaves every other
row unchanged. -/
private theorem ff_close_decoupled {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ)
    (hsym : Sᵀ = S) {b : κ} (hb : ‖S b b‖ = 1) (z : ℂ) {a : κ} (hab : a ≠ b) (l : κ) :
    redheffer S b z a l = S a l := by
  have hrow : ∀ l, l ≠ b → S b l = 0 := by
    intro l hl
    have h := ff_entry_le hS hl
    rw [cAp, hb] at h
    have : ‖S b l‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hab0 : S a b = 0 := by rw [← ff_sym hsym a b]; exact hrow a hab
  by_cases hl : l = b
  · subst hl
    simp [redheffer, hab, hab0]
  · rw [redheffer_offLabel S b z hab hl, hab0]
    ring

/-- The scalar bookkeeping of §54.5 [sub:clock-5] for one surviving label: with `g = t²`,
`Λ = ϖ_a + g/ϖ`,
the moment bounds `𝖤|γ|² ≤ 2/ϖ`, `𝖤|γ|⁴ ≤ 8/ϖ³` and the lower moment of the real part, the
expectation of the lower bound is at least `r ĥ |Y|²/8 − (16 + 2C_μ) g |c_a|² − 8 g |c_b|²
− 2|μ|²|Y|²`. -/
private theorem ff_scalar {m Cμ tt N ca Ysq Db ϖ wa r E₂ E₄ Ev Re : ℝ}
    (hm0 : 0 ≤ m) (hm : m ≤ Cμ) (htt : 0 < tt) (hN0 : 0 ≤ N) (hN : N ^ 2 ≤ ca ^ 2 * Ysq)
    (hca : 0 ≤ ca) (hY : 0 ≤ Ysq) (hDb : 0 ≤ Db) (hϖ : 0 < ϖ) (hgϖ : tt ^ 2 ≤ ϖ)
    (hwa : 0 ≤ wa) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hE2 : E₂ ≤ 2 / ϖ) (hE4 : E₄ ≤ 8 / ϖ ^ 3)
    (hEv : 0 < r → 4 * tt ^ 2 * Ysq / (4 * ϖ) ≤ Ev)
    (hRe : -(4 * m * tt * N) - 2 * ca ^ 2 * m * tt ^ 2 ≤ Re) :
    r * (tt ^ 2 / ((wa + tt ^ 2 / ϖ) * ϖ)) * Ysq / 8 - (16 + 2 * Cμ) * (tt ^ 2 * ca ^ 2) -
        8 * (tt ^ 2 * (Db / ϖ) ^ 2) - 2 * m ^ 2 * Ysq ≤
      Re + (-2 * tt ^ 2 * ca * Db - 3 * r * (tt ^ 2) ^ 2 * ca ^ 2 / (wa + tt ^ 2 / ϖ)) * E₂ +
        (-(3 * r / (4 * (wa + tt ^ 2 / ϖ))) *
          ((tt ^ 2) ^ 2 * Db ^ 2 + (tt ^ 2) ^ 4 * ca ^ 2)) * E₄ +
        r / (8 * (wa + tt ^ 2 / ϖ)) * Ev := by
  set g := tt ^ 2 with hgdef
  have hg : 0 < g := by positivity
  set Λ := wa + g / ϖ with hΛdef
  have hΛ : 0 < Λ := by positivity
  set h := g / (Λ * ϖ) with hhdef
  have hΛϖ : Λ * ϖ = wa * ϖ + g := by rw [hΛdef]; field_simp
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hhdef, hΛϖ, div_le_one (by positivity)]
    nlinarith [mul_nonneg hwa hϖ.le]
  have hgϖ1 : g / ϖ ≤ 1 := (div_le_one hϖ).2 hgϖ
  -- the linear term
  have p1 : 4 * m * tt * N ≤ 2 * (g * ca ^ 2) + 2 * (m ^ 2 * Ysq) := by
    have hX : 0 ≤ 4 * m * tt * N := by positivity
    have hYp : 0 ≤ 2 * (g * ca ^ 2) + 2 * (m ^ 2 * Ysq) := by positivity
    refine (pow_le_pow_iff_left₀ hX hYp (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    have h1 : (4 * m * tt * N) ^ 2 ≤ 16 * m ^ 2 * tt ^ 2 * (ca ^ 2 * Ysq) := by
      have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 16 * m ^ 2 * tt ^ 2)
      nlinarith
    nlinarith [sq_nonneg (g * ca ^ 2 - m ^ 2 * Ysq)]
  have p2 : 2 * ca ^ 2 * m * g ≤ 2 * Cμ * (g * ca ^ 2) := by
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 * (g * ca ^ 2))
    nlinarith
  -- the `𝖤|γ|²` terms
  have hP2 : -2 * g * ca * Db - 3 * r * g ^ 2 * ca ^ 2 / Λ ≤ 0 := by
    have : 0 ≤ 3 * r * g ^ 2 * ca ^ 2 / Λ := by positivity
    nlinarith [mul_nonneg (mul_nonneg hg.le hca) hDb]
  have p3 : (-2 * g * ca * Db - 3 * r * g ^ 2 * ca ^ 2 / Λ) * (2 / ϖ) ≤
      (-2 * g * ca * Db - 3 * r * g ^ 2 * ca ^ 2 / Λ) * E₂ :=
    mul_le_mul_of_nonpos_left hE2 hP2
  have e3 : (-2 * g * ca * Db - 3 * r * g ^ 2 * ca ^ 2 / Λ) * (2 / ϖ) =
      -4 * g * ca * (Db / ϖ) - 6 * r * h * (g * ca ^ 2) := by
    rw [hhdef]; field_simp; ring
  have p3a : -2 * (g * ca ^ 2) - 2 * (g * (Db / ϖ) ^ 2) ≤ -4 * g * ca * (Db / ϖ) := by
    nlinarith [mul_nonneg hg.le (sq_nonneg (ca - Db / ϖ))]
  have hrh : r * h ≤ 1 := by
    calc r * h ≤ 1 * 1 := mul_le_mul hr1 hh1 hh0 zero_le_one
      _ = 1 := one_mul 1
  have hrh0 : 0 ≤ r * h := mul_nonneg hr0 hh0
  have p3b : 6 * r * h * (g * ca ^ 2) ≤ 6 * (g * ca ^ 2) := by
    have : 0 ≤ g * ca ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hrh this
    linarith
  -- the `𝖤|γ|⁴` terms
  have hP4 : -(3 * r / (4 * Λ)) * (g ^ 2 * Db ^ 2 + g ^ 4 * ca ^ 2) ≤ 0 := by
    have : 0 ≤ 3 * r / (4 * Λ) * (g ^ 2 * Db ^ 2 + g ^ 4 * ca ^ 2) := by positivity
    linarith
  have p4 : (-(3 * r / (4 * Λ)) * (g ^ 2 * Db ^ 2 + g ^ 4 * ca ^ 2)) * (8 / ϖ ^ 3) ≤
      (-(3 * r / (4 * Λ)) * (g ^ 2 * Db ^ 2 + g ^ 4 * ca ^ 2)) * E₄ :=
    mul_le_mul_of_nonpos_left hE4 hP4
  have e4 : (-(3 * r / (4 * Λ)) * (g ^ 2 * Db ^ 2 + g ^ 4 * ca ^ 2)) * (8 / ϖ ^ 3) =
      -6 * (r * h) * (g * (Db / ϖ) ^ 2) - 6 * (r * h * (g / ϖ) ^ 2) * (g * ca ^ 2) := by
    rw [hhdef]; field_simp; ring
  have p4a : 6 * (r * h) * (g * (Db / ϖ) ^ 2) ≤ 6 * (g * (Db / ϖ) ^ 2) := by
    have : 0 ≤ g * (Db / ϖ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hrh this
    linarith
  have p4b : 6 * (r * h * (g / ϖ) ^ 2) * (g * ca ^ 2) ≤ 6 * (g * ca ^ 2) := by
    have hq0 : 0 ≤ g / ϖ := by positivity
    have hq : (g / ϖ) ^ 2 ≤ 1 := by
      calc (g / ϖ) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hq0 hgϖ1 2
        _ = 1 := one_pow 2
    have hrhq : r * h * (g / ϖ) ^ 2 ≤ 1 := by
      calc r * h * (g / ϖ) ^ 2 ≤ 1 * 1 := mul_le_mul hrh hq (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have : 0 ≤ g * ca ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hrhq this
    linarith
  -- the gain
  have p5 : r * h * Ysq / 8 ≤ r / (8 * Λ) * Ev := by
    rcases hr0.eq_or_lt with hr | hr
    · rw [← hr]; simp
    have h1 := mul_le_mul_of_nonneg_left (hEv hr) (by positivity : (0 : ℝ) ≤ r / (8 * Λ))
    have e5 : r / (8 * Λ) * (4 * g * Ysq / (4 * ϖ)) = r * h * Ysq / 8 := by
      rw [hhdef]; field_simp
    linarith
  rw [e3] at p3
  rw [e4] at p4
  linarith

/-- `(x + y + z)² ≤ 3(x² + y² + z²)`. -/
private theorem ff_three (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- One surviving label `a ≠ b` at the closure of `b` with `‖Ŝ_bb‖ < 1`
(§54.5 [sub:clock-5]): the new ratio `|D'_a|²/ϖ'_a` is integrable, and its change is bounded
below by an integrable function whose expectation is at least
`r ĥ_ab |Y_ab|²/8 − (16 + 2C_μ) Ŵ_ab |c_a|² − 8 Ŵ_ab |c_b|² − 2|μ|²|Y_ab|²`,
given `|μ| ≤ C_μ`, `𝖤|γ|² ≤ 2/ϖ`, `𝖤|γ|⁴ ≤ 8/ϖ³`, and the lower moment of the real part when
`r > 0`. -/
private theorem ff_pair {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    (X : κ → F) {a b : κ} (hab : a ≠ b) (hb : ‖S b b‖ < 1) {β : ℝ} (hβ : 0 < β)
    (ν : Measure ℝ) [IsFiniteMeasure ν] {Cμ r : ℝ}
    (hμ : ‖∫ y, closeGamma (S b b) (closePhase β y) ∂ν‖ ≤ Cμ)
    (h2 : ∫ y, ‖closeGamma (S b b) (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture (S b b))
    (h4 : ∫ y, ‖closeGamma (S b b) (closePhase β y)‖ ^ 4 ∂ν ≤ 8 / closeAperture (S b b) ^ 3)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlow : 0 < r → ∀ v : F × F, (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / (4 * closeAperture (S b b)) ≤
        ∫ y, ‖(cmul (closeGamma (S b b) (closePhase β y)) v).1‖ ^ 2 ∂ν) :
    Integrable (fun y => ‖vecD (redheffer S b (closePhase β y)) X a‖ ^ 2 /
        cAp (redheffer S b (closePhase β y)) a) ν ∧
    ∃ f : ℝ → ℝ, Integrable f ν ∧
      (∀ y, f y ≤ ‖vecD (redheffer S b (closePhase β y)) X a‖ ^ 2 /
          cAp (redheffer S b (closePhase β y)) a - ‖vecD S X a‖ ^ 2 / cAp S a) ∧
      r * cH S a b * vecYsq S X a b / 8 -
          (16 + 2 * Cμ) * (‖S a b‖ ^ 2 * (‖vecD S X a‖ ^ 2 / cAp S a ^ 2)) -
          8 * (‖S a b‖ ^ 2 * (‖vecD S X b‖ ^ 2 / cAp S b ^ 2)) -
          2 * ‖∫ y, closeGamma (S b b) (closePhase β y) ∂ν‖ ^ 2 * vecYsq S X a b ≤
        ∫ y, f y ∂ν := by
  set s := S b b with hs
  set γ : ℝ → ℂ := fun y => closeGamma s (closePhase β y) with hγ
  set ϖ := closeAperture s with hϖ
  have hϖpos : 0 < ϖ := ff_aperture_pos hb
  have hϖb : cAp S b = ϖ := rfl
  set t := S a b with ht
  set g := ‖t‖ ^ 2 with hg
  set D := vecD S X a with hD
  set Db := vecD S X b with hDb
  set wa := cAp S a with hwa
  set c : F := wa⁻¹ • D with hc
  set Y := vecY S X b a with hY
  set A := inner ℝ c Y.1 with hA
  set B := inner ℝ c Y.2 with hB
  set ca := ‖c‖ with hca
  set Λ := wa + g / ϖ with hΛ
  set K : ℂ := 4 * t * ((A : ℂ) + (B : ℂ) * Complex.I) +
    2 * ((ca ^ 2 : ℝ) : ℂ) * t ^ 2 * conj (S a a) with hK
  set v : F × F := cmul (2 * t) Y with hv
  set P₂ := -2 * g * ca * ‖Db‖ - 3 * r * g ^ 2 * ca ^ 2 / Λ with hP₂
  set P₄ := -(3 * r / (4 * Λ)) * (g ^ 2 * ‖Db‖ ^ 2 + g ^ 4 * ca ^ 2) with hP₄
  set Pv := r / (8 * Λ) with hPv
  have hwa0 : 0 ≤ wa := ff_cAp_nonneg hS a
  have hga : g ≤ wa := ff_entry_le hS (Ne.symm hab)
  have hgb : g ≤ ϖ := by
    rw [hg, ht, ← ff_sym hsym a b]
    exact ff_entry_le hS hab
  have hΛ0 : 0 ≤ Λ := by positivity
  -- the data bound
  set KX := 2 * ∑ l, ‖X l‖ with hKX
  have hKX : ∀ l m, ‖X l - X m‖ ≤ KX := by
    intro l m
    have h1 : ‖X l‖ ≤ ∑ l, ‖X l‖ :=
      Finset.single_le_sum (f := fun l => ‖X l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    have h2 : ‖X m‖ ≤ ∑ l, ‖X l‖ :=
      Finset.single_le_sum (f := fun l => ‖X l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ m)
    have := norm_sub_le (X l) (X m)
    linarith
  have hDa0 : wa = 0 → D = 0 := by
    intro h0
    have := ff_vecD_le hS X a (hKX · a)
    rw [← hwa, h0, mul_zero] at this
    exact norm_le_zero_iff.1 this
  -- the closed matrix
  have hz : ∀ y, ‖closePhase β y‖ = 1 := norm_closePhase hβ
  have hS' : ∀ y, redheffer S b (closePhase β y) ∈ unitaryGroup κ ℂ := fun y =>
    redheffer_mem_unitaryGroup' hS b (hz y).le (ff_denom_ne hb (hz y).le)
  have hE1 : ∀ y, vecD (redheffer S b (closePhase β y)) X a =
      D + (2 : ℝ) • (cmul (γ y * t) Y).1 + (‖γ y‖ ^ 2 * g) • Db := fun y =>
    ff_vecD_close hS X hab hb (hz y).le
  have hE2 : ∀ y, cAp (redheffer S b (closePhase β y)) a =
      wa - 2 * (γ y * t ^ 2 * conj (S a a)).re - ‖γ y‖ ^ 2 * g ^ 2 := fun y =>
    ff_cAp_close hsym hab (closePhase β y)
  have hγle : ∀ y, ‖γ y‖ ≤ 2 / ϖ := fun y => ff_gamma_le hb (hz y)
  have hγm : Measurable γ := ff_gamma_measurable s β
  -- integrability of the new ratio
  have hQ'int : Integrable (fun y => ‖vecD (redheffer S b (closePhase β y)) X a‖ ^ 2 /
      cAp (redheffer S b (closePhase β y)) a) ν := by
    have hfun : (fun y => ‖vecD (redheffer S b (closePhase β y)) X a‖ ^ 2 /
        cAp (redheffer S b (closePhase β y)) a) =
        (fun w : ℂ => ‖D + (2 : ℝ) • (cmul (w * t) Y).1 + (‖w‖ ^ 2 * g) • Db‖ ^ 2) ∘ γ /
          (fun w : ℂ => wa - 2 * (w * t ^ 2 * conj (S a a)).re - ‖w‖ ^ 2 * g ^ 2) ∘ γ := by
      funext y
      simp only [Function.comp, Pi.div_apply, hE1, hE2]
    have hmeas : Measurable (fun y => ‖vecD (redheffer S b (closePhase β y)) X a‖ ^ 2 /
        cAp (redheffer S b (closePhase β y)) a) := by
      rw [hfun]
      refine Measurable.div ?_ ?_
      · refine Measurable.comp (Continuous.measurable ?_) hγm
        simp only [cmul]
        fun_prop
      · refine Measurable.comp (Continuous.measurable ?_) hγm
        fun_prop
    refine Integrable.of_bound hmeas.aestronglyMeasurable (KX ^ 2) (ae_of_all _ fun y => ?_)
    obtain ⟨h0, h1⟩ := ff_ratio_mem (hS' y) X a (hKX · a)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  refine ⟨hQ'int, ?_⟩
  -- the lower bound
  set f : ℝ → ℝ := fun y => (γ y * K).re + P₂ * ‖γ y‖ ^ 2 + P₄ * ‖γ y‖ ^ 4 +
    Pv * ‖(cmul (γ y) v).1‖ ^ 2 with hf
  have iK : Integrable (fun y => γ y * K) ν :=
    ff_gamma_integrable hb hβ ν (g := fun w => w * K) (by fun_prop)
  have iRe : Integrable (fun y => (γ y * K).re) ν := iK.re
  have i2 : Integrable (fun y => ‖γ y‖ ^ 2) ν :=
    ff_gamma_integrable hb hβ ν (g := fun w => ‖w‖ ^ 2) (by fun_prop)
  have i4 : Integrable (fun y => ‖γ y‖ ^ 4) ν :=
    ff_gamma_integrable hb hβ ν (g := fun w => ‖w‖ ^ 4) (by fun_prop)
  have iv : Integrable (fun y => ‖(cmul (γ y) v).1‖ ^ 2) ν :=
    ff_gamma_integrable hb hβ ν (g := fun w => ‖(cmul w v).1‖ ^ 2) (by simp only [cmul]; fun_prop)
  have j1 : Integrable (fun y => (γ y * K).re + P₂ * ‖γ y‖ ^ 2) ν := iRe.add (i2.const_mul P₂)
  have j2 : Integrable (fun y => (γ y * K).re + P₂ * ‖γ y‖ ^ 2 + P₄ * ‖γ y‖ ^ 4) ν :=
    j1.add (i4.const_mul P₄)
  have hfint : Integrable f ν := j2.add (iv.const_mul Pv)
  have hint : ∫ y, f y ∂ν = ((∫ y, γ y ∂ν) * K).re + P₂ * ∫ y, ‖γ y‖ ^ 2 ∂ν +
      P₄ * ∫ y, ‖γ y‖ ^ 4 ∂ν + Pv * ∫ y, ‖(cmul (γ y) v).1‖ ^ 2 ∂ν := by
    simp only [hf]
    rw [integral_add j2 (iv.const_mul Pv), integral_add j1 (i4.const_mul P₄),
      integral_add iRe (i2.const_mul P₂), integral_const_mul, integral_const_mul,
      integral_const_mul]
    have h := integral_re iK
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_mul_const]
  -- the pointwise bound
  have hre_le : ∀ w : ℂ, |(w * t ^ 2 * conj (S a a)).re| ≤ ‖w‖ * g := by
    intro w
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
    have := ff_diag_le hS a
    have h0 : 0 ≤ ‖w‖ * ‖t‖ ^ 2 := by positivity
    calc ‖w‖ * ‖t‖ ^ 2 * ‖S a a‖ ≤ ‖w‖ * ‖t‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left this h0
      _ = ‖w‖ * g := by rw [mul_one]
  have hpt : ∀ y, f y ≤ ‖vecD (redheffer S b (closePhase β y)) X a‖ ^ 2 /
      cAp (redheffer S b (closePhase β y)) a - ‖vecD S X a‖ ^ 2 / cAp S a := by
    intro y
    set w := γ y with hw
    set D' := vecD (redheffer S b (closePhase β y)) X a with hD'
    set w' := cAp (redheffer S b (closePhase β y)) a with hw'
    have hD'0 : w' = 0 → D' = 0 := by
      intro h0
      have := ff_vecD_le (hS' y) X a (hKX · a)
      rw [← hw', h0, mul_zero] at this
      exact norm_le_zero_iff.1 this
    have hcent := ff_centroid D D' wa w' hDa0 hD'0
    set Δw := -2 * (w * t ^ 2 * conj (S a a)).re - ‖w‖ ^ 2 * g ^ 2 with hΔw
    have hdD : D' - D = (2 : ℝ) • (cmul (w * t) Y).1 + (‖w‖ ^ 2 * g) • Db := by
      rw [hD', hE1 y]; abel
    have hdw : w' - wa = Δw := by rw [hw', hE2 y]; ring
    rw [hdD, hdw] at hcent
    -- the linear part
    have hwK : (w * K).re = 4 * ((w * t).re * A - (w * t).im * B) +
        2 * ca ^ 2 * (w * t ^ 2 * conj (S a a)).re := by
      rw [hK]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, pow_two, Complex.conj_re, Complex.conj_im]
      ring
    have hinD : -(ca * ‖Db‖) ≤ inner ℝ c Db := neg_le_of_abs_le (abs_real_inner_le_norm c Db)
    have hlin : (w * K).re - 2 * g * ca * ‖Db‖ * ‖w‖ ^ 2 ≤
        2 * inner ℝ c ((2 : ℝ) • (cmul (w * t) Y).1 + (‖w‖ ^ 2 * g) • Db) - ca ^ 2 * Δw := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ff_inner_cmul, hwK, hΔw]
      have h1 : (‖w‖ ^ 2 * g) * -(ca * ‖Db‖) ≤ (‖w‖ ^ 2 * g) * inner ℝ c Db :=
        mul_le_mul_of_nonneg_left hinD (by positivity)
      have h2 : 0 ≤ ca ^ 2 * (‖w‖ ^ 2 * g ^ 2) := by positivity
      linarith
    -- the square
    set X₁ : F := (2 : ℝ) • (cmul (w * t) Y).1 with hX₁
    set X₂ : F := (‖w‖ ^ 2 * g) • Db - Δw • c with hX₂
    have hsplit : (2 : ℝ) • (cmul (w * t) Y).1 + (‖w‖ ^ 2 * g) • Db - Δw • c = X₁ + X₂ := by
      rw [hX₁, hX₂]; abel
    rw [hsplit] at hcent
    have hw'0 : 0 ≤ w' := ff_cAp_nonneg (hS' y) a
    have hwle : ‖w‖ ≤ 2 / ϖ := hγle y
    have hΔwle : Δw ≤ 4 * g / ϖ := by
      have h1 := neg_le_of_abs_le (hre_le w)
      have h2 : ‖w‖ * g ≤ 2 / ϖ * g := mul_le_mul_of_nonneg_right hwle (by positivity)
      have h3 : 0 ≤ ‖w‖ ^ 2 * g ^ 2 := by positivity
      have h4 : 2 / ϖ * g * 2 = 4 * g / ϖ := by ring
      rw [hΔw]; linarith
    have hw'Λ : w' ≤ 4 * Λ := by
      have : w' = wa + Δw := by linarith [hdw]
      rw [this, hΛ]
      have : 4 * g / ϖ = 4 * (g / ϖ) := by ring
      linarith
    have hX0 : w' = 0 → X₁ + X₂ = 0 := by
      intro h0
      rw [← hsplit, ← hdD, ← hdw, hD'0 h0, h0, hc]
      by_cases hwa' : wa = 0
      · rw [hDa0 hwa', hwa']; simp
      · rw [smul_smul, show (0 - wa) * wa⁻¹ = -1 by rw [zero_sub, neg_mul, mul_inv_cancel₀ hwa']]
        simp
    have hsq := ff_sq_low hw'0 hw'Λ hr0 hr1 hX0
    have hX1 : X₁ = (cmul w v).1 := ff_cmul_two w t Y
    have hX2 : ‖X₂‖ ^ 2 ≤ 3 * (‖w‖ ^ 4 * g ^ 2 * ‖Db‖ ^ 2 + 4 * (‖w‖ ^ 2 * g ^ 2 * ca ^ 2) +
        ‖w‖ ^ 4 * g ^ 4 * ca ^ 2) := by
      have hΔabs : |Δw| ≤ 2 * (‖w‖ * g) + ‖w‖ ^ 2 * g ^ 2 := by
        rw [hΔw]
        have := hre_le w
        have h3 : 0 ≤ ‖w‖ ^ 2 * g ^ 2 := by positivity
        rw [abs_le] at this ⊢
        constructor <;> linarith [this.1, this.2]
      have hn : ‖X₂‖ ≤ ‖w‖ ^ 2 * g * ‖Db‖ + (2 * (‖w‖ * g) + ‖w‖ ^ 2 * g ^ 2) * ca := by
        rw [hX₂]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 * g)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hΔabs (norm_nonneg _))
      have hn0 : 0 ≤ ‖X₂‖ := norm_nonneg _
      have hsq2 : ‖X₂‖ ^ 2 ≤ (‖w‖ ^ 2 * g * ‖Db‖ + (2 * (‖w‖ * g) + ‖w‖ ^ 2 * g ^ 2) * ca) ^ 2 :=
        pow_le_pow_left₀ hn0 hn 2
      have h3 := ff_three (‖w‖ ^ 2 * g * ‖Db‖) (2 * (‖w‖ * g) * ca) (‖w‖ ^ 2 * g ^ 2 * ca)
      have e : (‖w‖ ^ 2 * g * ‖Db‖ + (2 * (‖w‖ * g) + ‖w‖ ^ 2 * g ^ 2) * ca) =
          ‖w‖ ^ 2 * g * ‖Db‖ + 2 * (‖w‖ * g) * ca + ‖w‖ ^ 2 * g ^ 2 * ca := by ring
      rw [e] at hsq2
      have e2 : 3 * ((‖w‖ ^ 2 * g * ‖Db‖) ^ 2 + (2 * (‖w‖ * g) * ca) ^ 2 +
          (‖w‖ ^ 2 * g ^ 2 * ca) ^ 2) = 3 * (‖w‖ ^ 4 * g ^ 2 * ‖Db‖ ^ 2 +
          4 * (‖w‖ ^ 2 * g ^ 2 * ca ^ 2) + ‖w‖ ^ 4 * g ^ 4 * ca ^ 2) := by ring
      linarith
    have hX2' : r / (4 * Λ) * ‖X₂‖ ^ 2 ≤ r / (4 * Λ) * (3 * (‖w‖ ^ 4 * g ^ 2 * ‖Db‖ ^ 2 +
        4 * (‖w‖ ^ 2 * g ^ 2 * ca ^ 2) + ‖w‖ ^ 4 * g ^ 4 * ca ^ 2)) :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have hfy : f y = (w * K).re - 2 * g * ca * ‖Db‖ * ‖w‖ ^ 2 + r / (8 * Λ) * ‖X₁‖ ^ 2 -
        r / (4 * Λ) * (3 * (‖w‖ ^ 4 * g ^ 2 * ‖Db‖ ^ 2 + 4 * (‖w‖ ^ 2 * g ^ 2 * ca ^ 2) +
          ‖w‖ ^ 4 * g ^ 4 * ca ^ 2)) := by
      rw [hX1]
      simp only [hf, hP₂, hP₄, hPv, ← hw]
      ring_nf
    rw [hfy]
    linarith
  refine ⟨f, hfint, hpt, ?_⟩
  rw [hint]
  set μ := ∫ y, γ y ∂ν with hμdef
  set E₂ := ∫ y, ‖γ y‖ ^ 2 ∂ν with hE₂
  set E₄ := ∫ y, ‖γ y‖ ^ 4 ∂ν with hE₄
  set Ev := ∫ y, ‖(cmul (γ y) v).1‖ ^ 2 ∂ν with hEvdef
  have hYs : vecYsq S X a b = ‖Y.1‖ ^ 2 + ‖Y.2‖ ^ 2 := by rw [ff_vecYsq_comm]; rfl
  have hY0 : 0 ≤ vecYsq S X a b := ff_vecYsq_nonneg S X a b
  have hEv0 : 0 ≤ Ev := integral_nonneg fun y => sq_nonneg _
  have hPv0 : 0 ≤ Pv := by positivity
  by_cases hg0 : g = 0
  · have ht0 : t = 0 := by
      have h : ‖t‖ ^ 2 = 0 := hg0
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    have hK0 : K = 0 := by rw [hK, ht0]; ring
    have hcH : cH S a b = 0 := by
      simp only [cH, cU, ← ht, ht0, norm_zero]
      simp
    have hP20 : P₂ = 0 := by rw [hP₂, hg0]; ring
    have hP40 : P₄ = 0 := by rw [hP₄, hg0]; ring
    rw [hK0, hcH, hP20, hP40, hg0]
    have h1 : 0 ≤ 2 * ‖μ‖ ^ 2 * vecYsq S X a b := by positivity
    have h2 := mul_nonneg hPv0 hEv0
    simp only [mul_zero, zero_mul, Complex.zero_re, zero_div, sub_zero, zero_add]
    linarith
  have hg0' : 0 < g := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hg0)
  have htt : 0 < ‖t‖ := norm_pos_iff.2 fun h => hg0 (by rw [hg, h, norm_zero]; ring)
  have hwapos : 0 < wa := lt_of_lt_of_le hg0' hga
  have hcH : cH S a b = g / (Λ * ϖ) := by
    rw [cH, cU, ← ht, ← hg, ← hwa, hϖb, hΛ]
    field_simp
  have hca2 : ca ^ 2 = ‖D‖ ^ 2 / wa ^ 2 := by
    rw [hca, hc, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
    ring
  set N := ‖(A : ℂ) + (B : ℂ) * Complex.I‖ with hN
  have hN2 : N ^ 2 ≤ ca ^ 2 * vecYsq S X a b := by
    have e : N ^ 2 = A ^ 2 + B ^ 2 := by rw [hN, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hA2 : A ^ 2 ≤ (ca * ‖Y.1‖) ^ 2 := by
      rw [← sq_abs A]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm c Y.1) 2
    have hB2 : B ^ 2 ≤ (ca * ‖Y.2‖) ^ 2 := by
      rw [← sq_abs B]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm c Y.2) 2
    have e2 : (ca * ‖Y.1‖) ^ 2 + (ca * ‖Y.2‖) ^ 2 = ca ^ 2 * (‖Y.1‖ ^ 2 + ‖Y.2‖ ^ 2) := by ring
    rw [e, hYs]
    linarith
  have hRe : -(4 * ‖μ‖ * ‖t‖ * N) - 2 * ca ^ 2 * ‖μ‖ * ‖t‖ ^ 2 ≤ (μ * K).re := by
    have e : μ * K = ((4 : ℝ) : ℂ) * (μ * t * ((A : ℂ) + (B : ℂ) * Complex.I)) +
        ((2 * ca ^ 2 : ℝ) : ℂ) * (μ * t ^ 2 * conj (S a a)) := by
      rw [hK]; push_cast; ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have h1 : -‖μ * t * ((A : ℂ) + (B : ℂ) * Complex.I)‖ ≤
        (μ * t * ((A : ℂ) + (B : ℂ) * Complex.I)).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    rw [norm_mul, norm_mul, ← hN] at h1
    have h2 : -‖μ * t ^ 2 * conj (S a a)‖ ≤ (μ * t ^ 2 * conj (S a a)).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have h2' : ‖μ * t ^ 2 * conj (S a a)‖ ≤ ‖μ‖ * ‖t‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj]
      have := ff_diag_le hS a
      have h0 : 0 ≤ ‖μ‖ * ‖t‖ ^ 2 := by positivity
      calc ‖μ‖ * ‖t‖ ^ 2 * ‖S a a‖ ≤ ‖μ‖ * ‖t‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left this h0
        _ = ‖μ‖ * ‖t‖ ^ 2 := mul_one _
    have h3 : (2 * ca ^ 2) * (-(‖μ‖ * ‖t‖ ^ 2)) ≤ (2 * ca ^ 2) * (μ * t ^ 2 * conj (S a a)).re :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hEv' : 0 < r → 4 * ‖t‖ ^ 2 * vecYsq S X a b / (4 * ϖ) ≤ Ev := by
    intro hr
    have h := hlow hr v
    have e : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 4 * ‖t‖ ^ 2 * vecYsq S X a b := by
      rw [hv, ff_cmul_normsq, hYs, norm_mul, Complex.norm_ofNat]
      ring
    rw [e] at h
    exact h
  have hsc := ff_scalar (m := ‖μ‖) (Cμ := Cμ) (N := N) (ca := ca) (Ysq := vecYsq S X a b)
    (Db := ‖Db‖) (wa := wa) (r := r) (E₂ := E₂) (E₄ := E₄) (Ev := Ev) (Re := (μ * K).re)
    (norm_nonneg _) hμ htt (norm_nonneg _) hN2 (norm_nonneg _) hY0 (norm_nonneg _) hϖpos hgb
    hwa0 hr0 hr1 h2 h4 hEv' hRe
  rw [← hg, ← hΛ, ← hP₂, ← hP₄, ← hPv, ← hcH, hca2, div_pow] at hsc
  exact hsc

/-- The closure of one active label `b` in the frozen-score generator of `V₀`
(§54.5 [sub:clock-5]): the expectation of the change of `V₀` is at least
`Σ_{a ≠ b} θ_a [r ĥ_ab |Y_ab|²/8 − (16 + 2C_μ) Ŵ_ab |c_a|² − 8 Ŵ_ab |c_b|² − 2|μ_b|²|Y_ab|²]`
`− θ_b |D_b|²/ϖ_b`, for a law of total mass at most `1`, given the moment bounds at `b` when
`‖Ŝ_bb‖ < 1`. -/
private theorem ff_close_b {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    (X : κ → F) (θ : κ → ℝ) (hθ : ∀ a, 0 ≤ θ a) (𝒜 : Finset κ) {b : κ} (hb𝒜 : b ∈ 𝒜)
    {β : ℝ} (hβ : 0 < β) (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1)
    {Cμ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hmom : ‖S b b‖ < 1 →
      ‖∫ y, closeGamma (S b b) (closePhase β y) ∂ν‖ ≤ Cμ ∧
      ∫ y, ‖closeGamma (S b b) (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture (S b b) ∧
      ∫ y, ‖closeGamma (S b b) (closePhase β y)‖ ^ 4 ∂ν ≤ 8 / closeAperture (S b b) ^ 3 ∧
      (0 < r → ∀ v : F × F, (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / (4 * closeAperture (S b b)) ≤
        ∫ y, ‖(cmul (closeGamma (S b b) (closePhase β y)) v).1‖ ^ 2 ∂ν)) :
    (∑ a ∈ 𝒜.erase b, θ a * (r * cH S a b * vecYsq S X a b / 8 -
        (16 + 2 * Cμ) * (‖S a b‖ ^ 2 * (‖vecD S X a‖ ^ 2 / cAp S a ^ 2)) -
        8 * (‖S a b‖ ^ 2 * (‖vecD S X b‖ ^ 2 / cAp S b ^ 2)) -
        2 * ‖closeMean ν β (S b b)‖ ^ 2 * vecYsq S X a b)) -
      θ b * (‖vecD S X b‖ ^ 2 / cAp S b) ≤
    ∫ y, (scoreV0 (𝒜.erase b) (redheffer S b (closePhase β y)) X θ - scoreV0 𝒜 S X θ) ∂ν := by
  have hsplit : scoreV0 𝒜 S X θ = (∑ a ∈ 𝒜.erase b, θ a * (‖vecD S X a‖ ^ 2 / cAp S a)) +
      θ b * (‖vecD S X b‖ ^ 2 / cAp S b) := by
    rw [scoreV0, ← Finset.sum_erase_add _ _ hb𝒜]
    simp only [mul_div_assoc]
  have hQ0 : 0 ≤ θ b * (‖vecD S X b‖ ^ 2 / cAp S b) :=
    mul_nonneg (hθ b) (div_nonneg (sq_nonneg _) (ff_cAp_nonneg hS b))
  by_cases hb : ‖S b b‖ < 1
  · obtain ⟨hμ, h2, h4, hlow⟩ := hmom hb
    have hmean : closeMean ν β (S b b) = ∫ y, closeGamma (S b b) (closePhase β y) ∂ν := by
      simp [closeMean, hb.ne]
    rw [hmean]
    have hp := fun a (ha : a ∈ 𝒜.erase b) =>
      ff_pair hS hsym X (Finset.ne_of_mem_erase ha) hb hβ ν hμ h2 h4 hr0 hr1 hlow
    have hQ := fun a (ha : a ∈ 𝒜.erase b) => (hp a ha).1
    have hF := fun a (ha : a ∈ 𝒜.erase b) => (hp a ha).2
    choose! f hfint hfle hfge using hF
    have hint1 : Integrable (fun y => scoreV0 (𝒜.erase b) (redheffer S b (closePhase β y)) X θ -
        scoreV0 𝒜 S X θ) ν := by
      refine Integrable.sub ?_ (integrable_const _)
      simp only [scoreV0, mul_div_assoc]
      exact integrable_finsetSum _ fun a ha => (hQ a ha).const_mul (θ a)
    have hint2 : Integrable (fun y => (∑ a ∈ 𝒜.erase b, θ a * f a y) -
        θ b * (‖vecD S X b‖ ^ 2 / cAp S b)) ν :=
      (integrable_finsetSum _ fun a ha => (hfint a ha).const_mul (θ a)).sub (integrable_const _)
    have hle : (fun y => (∑ a ∈ 𝒜.erase b, θ a * f a y) - θ b * (‖vecD S X b‖ ^ 2 / cAp S b)) ≤
        fun y => scoreV0 (𝒜.erase b) (redheffer S b (closePhase β y)) X θ - scoreV0 𝒜 S X θ := by
      intro y
      simp only
      rw [hsplit, scoreV0]
      simp only [mul_div_assoc]
      have : ∑ a ∈ 𝒜.erase b, θ a * f a y ≤
          ∑ a ∈ 𝒜.erase b, (θ a * (‖vecD (redheffer S b (closePhase β y)) X a‖ ^ 2 /
            cAp (redheffer S b (closePhase β y)) a) - θ a * (‖vecD S X a‖ ^ 2 / cAp S a)) :=
        Finset.sum_le_sum fun a ha => by
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hfle a ha y) (hθ a)
      rw [Finset.sum_sub_distrib] at this
      linarith
    refine le_trans ?_ (integral_mono hint2 hint1 hle)
    rw [integral_sub (integrable_finsetSum _ fun a ha => (hfint a ha).const_mul (θ a))
      (integrable_const _), integral_finsetSum _ fun a ha => (hfint a ha).const_mul (θ a),
      integral_const, smul_eq_mul]
    have h1 : ∑ a ∈ 𝒜.erase b, θ a * (r * cH S a b * vecYsq S X a b / 8 -
        (16 + 2 * Cμ) * (‖S a b‖ ^ 2 * (‖vecD S X a‖ ^ 2 / cAp S a ^ 2)) -
        8 * (‖S a b‖ ^ 2 * (‖vecD S X b‖ ^ 2 / cAp S b ^ 2)) -
        2 * ‖∫ y, closeGamma (S b b) (closePhase β y) ∂ν‖ ^ 2 * vecYsq S X a b) ≤
        ∑ a ∈ 𝒜.erase b, ∫ y, θ a * f a y ∂ν :=
      Finset.sum_le_sum fun a ha => by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hfge a ha) (hθ a)
    have h2 : ν.real Set.univ * (θ b * (‖vecD S X b‖ ^ 2 / cAp S b)) ≤
        θ b * (‖vecD S X b‖ ^ 2 / cAp S b) := by
      have := mul_le_mul_of_nonneg_right hν hQ0
      linarith
    linarith
  · have hb1 : ‖S b b‖ = 1 := le_antisymm (ff_diag_le hS b) (not_lt.1 hb)
    have hcAp : cAp S b = 0 := by rw [cAp, hb1]; norm_num
    have hrow : ∀ a ∈ 𝒜.erase b, ∀ y l,
        redheffer S b (closePhase β y) a l = S a l := fun a ha y l =>
      ff_close_decoupled hS hsym hb1 _ (Finset.ne_of_mem_erase ha) l
    have hzero : (fun y => scoreV0 (𝒜.erase b) (redheffer S b (closePhase β y)) X θ -
        scoreV0 𝒜 S X θ) = fun _ => 0 := by
      funext y
      rw [hsplit, hcAp, div_zero, mul_zero, add_zero, scoreV0, sub_eq_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [vecD, vecY, cAp, hrow a ha y, mul_div_assoc]
    rw [hzero, integral_zero, hcAp, div_zero, mul_zero, sub_zero]
    refine Finset.sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (hθ a) ?_
    have hab0 : S a b = 0 := by
      rw [← ff_sym hsym a b]
      have h := ff_entry_le hS (Finset.ne_of_mem_erase ha)
      rw [hcAp] at h
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
    have hcH : cH S a b = 0 := by simp [cH, cU, hab0]
    rw [hcH, hab0, norm_zero]
    have : 0 ≤ 2 * ‖closeMean ν β (S b b)‖ ^ 2 * vecYsq S X a b := by
      have := ff_vecYsq_nonneg S X a b
      positivity
    simp only [mul_zero, zero_mul, zero_div, zero_sub]
    linarith

omit [Fintype κ] in
/-- Interchanging the two indices of a sum over ordered pairs of distinct labels. -/
private theorem ff_sum_swap (s : Finset κ) (G : κ → κ → ℝ) :
    ∑ b ∈ s, ∑ a ∈ s.erase b, G a b = ∑ a ∈ s, ∑ b ∈ s.erase a, G a b := by
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_erase_eq_sub (f := fun a => G a b) hb,
    Finset.sum_congr rfl fun a ha => Finset.sum_erase_eq_sub (f := fun b => G a b) ha,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]

/-- Summing the closures over the active labels (§54.5 [sub:clock-5]): the frozen-score generator
of `V₀` is at least `V₁^∨/8 − (17 + 2C_μ) V_* − (1/8) Σ_b (1 − r_b) Σ_{a ≠ b} θ_a ĥ_ab |Y_ab|²
− 2 Σ_b |μ_b|² d̂_b`, for scores `0 ≤ θ ≤ 1` and a law of total mass at most `1`. -/
private theorem ff_gen_sum {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    (X : κ → F) (θ : κ → ℝ) (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) {β : ℝ} (hβ : 0 < β)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1) {Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (r : κ → ℝ) (hr : ∀ b, 0 ≤ r b ∧ r b ≤ 1)
    (hmom : ∀ b ∈ 𝒜, ‖S b b‖ < 1 →
      ‖∫ y, closeGamma (S b b) (closePhase β y) ∂ν‖ ≤ Cμ ∧
      ∫ y, ‖closeGamma (S b b) (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture (S b b) ∧
      ∫ y, ‖closeGamma (S b b) (closePhase β y)‖ ^ 4 ∂ν ≤ 8 / closeAperture (S b b) ^ 3 ∧
      (0 < r b → ∀ v : F × F, (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / (4 * closeAperture (S b b)) ≤
        ∫ y, ‖(cmul (closeGamma (S b b) (closePhase β y)) v).1‖ ^ 2 ∂ν)) :
    scoreV1or 𝒜 S X θ / 8 - (17 + 2 * Cμ) * scoreVstar 𝒜 S X θ -
        (∑ b ∈ 𝒜, (1 - r b) * ∑ a ∈ 𝒜.erase b, θ a * cH S a b * vecYsq S X a b) / 8 -
        2 * ∑ b ∈ 𝒜, ‖closeMean ν β (S b b)‖ ^ 2 * cRowE S X b ≤
      frGen 𝒜 ν β (fun 𝒜' S' => scoreV0 𝒜' S' X θ) S := by
  set Q : κ → ℝ := fun a => ‖vecD S X a‖ ^ 2 / cAp S a with hQ
  set ca : κ → ℝ := fun a => ‖vecD S X a‖ ^ 2 / cAp S a ^ 2 with hca
  set μ : κ → ℝ := fun b => ‖closeMean ν β (S b b)‖ ^ 2 with hμ
  have hθ0 : ∀ a, 0 ≤ θ a := fun a => (hθ a).1
  -- closure by closure
  have hstep : ∑ b ∈ 𝒜, ((∑ a ∈ 𝒜.erase b, θ a * (r b * cH S a b * vecYsq S X a b / 8 -
        (16 + 2 * Cμ) * (‖S a b‖ ^ 2 * ca a) - 8 * (‖S a b‖ ^ 2 * ca b) -
        2 * μ b * vecYsq S X a b)) - θ b * Q b) ≤
      frGen 𝒜 ν β (fun 𝒜' S' => scoreV0 𝒜' S' X θ) S :=
    Finset.sum_le_sum fun b hb =>
      ff_close_b hS hsym X θ hθ0 𝒜 hb hβ ν hν (hr b).1 (hr b).2 (hmom b hb)
  -- the four double sums
  have hsplit : ∑ b ∈ 𝒜, ((∑ a ∈ 𝒜.erase b, θ a * (r b * cH S a b * vecYsq S X a b / 8 -
        (16 + 2 * Cμ) * (‖S a b‖ ^ 2 * ca a) - 8 * (‖S a b‖ ^ 2 * ca b) -
        2 * μ b * vecYsq S X a b)) - θ b * Q b) =
      (∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a * cH S a b * vecYsq S X a b) / 8 -
        (∑ b ∈ 𝒜, (1 - r b) * ∑ a ∈ 𝒜.erase b, θ a * cH S a b * vecYsq S X a b) / 8 -
        (16 + 2 * Cμ) * (∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a * (‖S a b‖ ^ 2 * ca a)) -
        8 * (∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a * (‖S a b‖ ^ 2 * ca b)) -
        2 * (∑ b ∈ 𝒜, μ b * ∑ a ∈ 𝒜.erase b, θ a * vecYsq S X a b) -
        ∑ b ∈ 𝒜, θ b * Q b := by
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit] at hstep
  -- the gain
  have hS1 : ∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a * cH S a b * vecYsq S X a b = scoreV1or 𝒜 S X θ := by
    rw [ff_sum_swap 𝒜 fun a b => θ a * cH S a b * vecYsq S X a b]
    rfl
  -- the centroid costs at `a`
  have hQ0 : ∀ a, 0 ≤ Q a := fun a => div_nonneg (sq_nonneg _) (ff_cAp_nonneg hS a)
  have hV0 : scoreV0 𝒜 S X θ = ∑ a ∈ 𝒜, θ a * Q a := by
    simp only [scoreV0, hQ, mul_div_assoc]
  have hS2 : ∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a * (‖S a b‖ ^ 2 * ca a) ≤ scoreV0 𝒜 S X θ := by
    rw [ff_sum_swap 𝒜 fun a b => θ a * (‖S a b‖ ^ 2 * ca a), hV0]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : ∑ b ∈ 𝒜.erase a, θ a * (‖S a b‖ ^ 2 * ca a) =
        θ a * ca a * ∑ b ∈ 𝒜.erase a, ‖S a b‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hsub : ∑ b ∈ 𝒜.erase a, ‖S a b‖ ^ 2 ≤ cAp S a := by
      rw [← ff_row_erase hS a]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
      intro b hb
      exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hb, Finset.mem_univ _⟩
    have hca0 : 0 ≤ θ a * ca a := mul_nonneg (hθ0 a) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have e2 : θ a * ca a * cAp S a = θ a * Q a := by
      simp only [hca, hQ]
      rcases eq_or_ne (cAp S a) 0 with h0 | h0
      · rw [h0]; simp
      · field_simp
    rw [e, ← e2]
    exact mul_le_mul_of_nonneg_left hsub hca0
  -- the centroid costs at `b`
  have hS3 : ∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a * (‖S a b‖ ^ 2 * ca b) =
      scoreVstar 𝒜 S X θ - scoreV0 𝒜 S X θ := by
    rw [ff_sum_swap 𝒜 fun a b => θ a * (‖S a b‖ ^ 2 * ca b), scoreVstar, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hca, cP, ff_sym hsym a b]
    ring
  have hS3' : 0 ≤ scoreVstar 𝒜 S X θ - scoreV0 𝒜 S X θ := by
    rw [← hS3]
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => mul_nonneg (hθ0 a)
      (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  -- the mean term
  have hS4 : ∑ b ∈ 𝒜, μ b * ∑ a ∈ 𝒜.erase b, θ a * vecYsq S X a b ≤
      ∑ b ∈ 𝒜, ‖closeMean ν β (S b b)‖ ^ 2 * cRowE S X b := by
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∑ a ∈ 𝒜.erase b, θ a * vecYsq S X a b ≤ ∑ a ∈ 𝒜.erase b, vecYsq S X a b :=
          Finset.sum_le_sum fun a _ => by
            have := ff_vecYsq_nonneg S X a b
            have := hθ a
            nlinarith
      _ ≤ ∑ a, vecYsq S X a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun a _ _ => ff_vecYsq_nonneg S X a b
      _ = cRowE S X b := by
          rw [cRowE]
          exact Finset.sum_congr rfl fun a _ => ff_vecYsq_comm S X a b
  have hS5 : ∑ b ∈ 𝒜, θ b * Q b = scoreV0 𝒜 S X θ := hV0.symm
  have hV00 : 0 ≤ scoreV0 𝒜 S X θ := by
    rw [hV0]; exact Finset.sum_nonneg fun a _ => mul_nonneg (hθ0 a) (hQ0 a)
  have hK₁ : (16 + 2 * Cμ) * ∑ b ∈ 𝒜, ∑ a ∈ 𝒜.erase b, θ a * (‖S a b‖ ^ 2 * ca a) ≤
      (16 + 2 * Cμ) * scoreV0 𝒜 S X θ := mul_le_mul_of_nonneg_left hS2 (by linarith)
  have hlast : 0 ≤ (9 + 2 * Cμ) * (scoreVstar 𝒜 S X θ - scoreV0 𝒜 S X θ) :=
    mul_nonneg (by linarith) hS3'
  rw [hS1, hS3, hS5] at hstep
  linarith

/-- `V_* ≥ 0` for unitary `S` and nonnegative scores. -/
private theorem ff_Vstar_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (θ : κ → ℝ) (hθ : ∀ a, 0 ≤ θ a) (𝒜 : Finset κ) : 0 ≤ scoreVstar 𝒜 S X θ := by
  have hw := ff_cAp_nonneg hS
  refine add_nonneg (Finset.sum_nonneg fun a _ => ?_) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => ?_)
  · exact div_nonneg (mul_nonneg (hθ a) (sq_nonneg _)) (hw a)
  · exact div_nonneg (mul_nonneg (mul_nonneg (hθ a) (div_nonneg (sq_nonneg _) (hw b)))
      (sq_nonneg _)) (hw b)

/-- `0 ≤ ĥ_ab ≤ 1` for unitary `S`. -/
private theorem ff_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a b : κ) :
    0 ≤ cH S a b ∧ cH S a b ≤ 1 := by
  have hu : 0 ≤ cU S a b :=
    div_nonneg (sq_nonneg _) (mul_nonneg (ff_cAp_nonneg hS a) (ff_cAp_nonneg hS b))
  exact ⟨div_nonneg hu (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- `Σ_{a ≠ b} θ_a ĥ_ab |Y_ab|² ≤ d̂_b` for unitary `S` and scores in `[0, 1]`. -/
private theorem ff_row_gain_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (θ : κ → ℝ) (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) (b : κ) :
    ∑ a ∈ 𝒜.erase b, θ a * cH S a b * vecYsq S X a b ≤ cRowE S X b := by
  calc ∑ a ∈ 𝒜.erase b, θ a * cH S a b * vecYsq S X a b ≤ ∑ a ∈ 𝒜.erase b, vecYsq S X a b :=
        Finset.sum_le_sum fun a _ => by
          have hY := ff_vecYsq_nonneg S X a b
          obtain ⟨h0, h1⟩ := ff_cH_mem hS a b
          have hth : θ a * cH S a b ≤ 1 := by
            calc θ a * cH S a b ≤ 1 * 1 := mul_le_mul (hθ a).2 h1 h0 zero_le_one
              _ = 1 := one_mul 1
          have := mul_le_mul_of_nonneg_right hth hY
          linarith
    _ ≤ ∑ a, vecYsq S X a b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun a _ _ => ff_vecYsq_nonneg S X a b
    _ = cRowE S X b := by
        rw [cRowE]
        exact Finset.sum_congr rfl fun a _ => ff_vecYsq_comm S X a b

end FrozenRows

/-! ### Copy fractions and active copies -/

section FrozenPhys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
/-- `t_i > 0` for `0 < τ < 1`. -/
private theorem ff_copyT_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 < copyT τ A i := by
  unfold copyT copyBeta
  have h1 : 0 ≤ (1 - τ) / (ncp : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have := mul_nonneg h1 (Nat.cast_nonneg (α := ℝ) (openCount A i))
  linarith

omit [Fintype ι] in
/-- `p_i ≥ 0` for `0 < τ < 1`. -/
private theorem ff_copyP_nonneg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (ff_copyT_pos hτ0 hτ1 A i).le

omit [Fintype ι] in
/-- `ω_i ≤ 1` for `0 < τ < 1`. -/
private theorem ff_copyOmega_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (A : Finset (ι × Fin ncp))
    (i : ι) : copyOmega τ A i ≤ 1 := by
  have ht := ff_copyT_pos hτ0 hτ1 A i
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  unfold copyOmega copyP
  rw [← mul_div_assoc, div_le_one ht]
  unfold copyT
  nlinarith

/-- `Σ_{c active} p_{c.1} g_{c.1} = Σ_i ω_i g_i`. -/
private theorem ff_sum_open (τ : ℝ) (A : Finset (ι × Fin ncp)) (g : ι → ℝ) :
    ∑ c ∈ activeCopies Finset.univ A, copyP τ A c.1 * g c.1 = ∑ i, copyOmega τ A i * g i := by
  rw [activeCopies, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  simp only [Finset.mem_univ, true_and, reduceCtorEq, false_and, exists_false, ite_false,
    zero_add, Option.some.injEq, exists_eq_left']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold copyOmega openCount
  ring

/-- Membership in the active copies. -/
private theorem ff_mem_active {Mk : Finset ι} {A : Finset (ι × Fin ncp)} {i : ι}
    {o : Option (Fin ncp)} (h : ((i, o) : CopyIdx ι ncp) ∈ activeCopies Mk A) :
    i ∈ Mk ∧ ∃ k, o = some k ∧ (i, k) ∉ A := by
  simpa [activeCopies] using h

end FrozenPhys

/-! ### Admissible physical states (§54.5 [sub:clock-5]) -/

section FrozenState

/-- The matrix after closures is symmetric. -/
private theorem ff_physHam_symm {N : ℕ} [NeZero N] {ncp : ℕ} {H : Matrix (Site N) (Site N) ℝ}
    (hH : Hᵀ = H) (σ' : Site N → ℝ) (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (physHam H σ' A y)ᵀ = physHam H σ' A y := by
  simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]

/-- The aggregate matrix at an admissible physical state is unitary and symmetric. -/
private theorem ff_phys_unitary {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ : ℝ}
    {Hm : Matrix (Site N) (Site N) ℝ} {σ' : Site N → ℝ} {σ τ E Astar : ℝ}
    {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ Hm σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) :
    physCopyState Hm σ' τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState Hm σ' τ A y E)ᵀ = physCopyState Hm σ' τ A y E := by
  have hnn : ∀ x, 0 ≤ physAbsorb σ' τ A x := by
    intro x
    unfold physAbsorb
    rcases hA.marks x with h | h <;> rw [h]
    · simp
    · exact mul_nonneg hA.sigma_pos.le (ff_copyT_pos hA.tau_pos hA.tau_lt A x).le
  exact ⟨scatMatrix_mem_unitaryGroup (ff_physHam_symm hA.symm σ' A y) hnn E (hA.inv A y),
    scatMatrix_transpose (ff_physHam_symm hA.symm σ' A y) _ E 0⟩

/-- The shift law of §54 [sec:clock] has finite total mass, at most `1`. -/
private theorem ff_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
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

/-- The missing gains at irregular closing marks (§54.5 [sub:clock-5]): with `ξ ≤ 1/(20π)`, an
active copy `b` over a mark `j` with `A_*|G_jj| < 20π` carries
`Σ_{a ≠ b} θ_a ĥ_ab |Y_ab|² ≤ d̂_b ≤ 4 p_j m_j d_j`, and these sum to at most `4𝓗`. -/
private theorem ff_irregular {N : ℕ} [NeZero N] {ncp : ℕ} {c₀ : ℝ}
    {Hm : Matrix (Site N) (Site N) ℝ} {σ' : Site N → ℝ} {σ τ E Astar : ℝ}
    {A : Finset (Site N × Fin ncp)} (hA : PhysAdm c₀ Hm σ' σ τ E Astar A)
    (y : Site N × Fin ncp → ℝ) (X : Site N → F) (θ : Site N → ℝ)
    (hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) {ξ : ℝ} (hξ : 0 < ξ) (hξ₀ : ξ ≤ 1 / (20 * Real.pi)) :
    ∑ b ∈ activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A,
        (1 - (if 20 * Real.pi ≤
          Astar * ‖markG (physCopyState Hm σ' τ A y E) (physAbsorb σ' τ A) b.1‖
          then 1 else 0)) *
        ∑ a ∈ (activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A).erase b,
          θ a.1 * cH (copyMatrix τ A (physCopyState Hm σ' τ A y E)) a b *
            vecYsq (copyMatrix τ A (physCopyState Hm σ' τ A y E))
              (fun c => X c.1) a b ≤
      4 * markHH (physCopyState Hm σ' τ A y E) (physAbsorb σ' τ A) (ξ * Astar) X := by
  obtain ⟨hSu, hSs⟩ := ff_phys_unitary hA y
  set S := physCopyState Hm σ' τ A y E with hSdef
  set aa := physAbsorb σ' τ A with haa
  set Sh := copyMatrix τ A S with hSh
  set 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A with h𝒜
  set ℓ := ξ * Astar with hℓ
  have hτ0 := hA.tau_pos
  have hτ1 := hA.tau_lt
  have hncp := hA.ncp_pos
  have hShu : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hSu
  have hm0 : ∀ j, 0 ≤ markM S aa ℓ j := fun j => sq_nonneg _
  have hd0 : ∀ j, 0 ≤ rowEn (scatW S) X j := fun j =>
    Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp0 : ∀ j, 0 ≤ copyP τ A j := ff_copyP_nonneg hτ0 hτ1 A
  have hg0 : ∀ j, 0 ≤ copyP τ A j * (markM S aa ℓ j * rowEn (scatW S) X j) := fun j =>
    mul_nonneg (hp0 j) (mul_nonneg (hm0 j) (hd0 j))
  have hpt : ∀ b ∈ 𝒜, (1 - (if 20 * Real.pi ≤ Astar * ‖markG S aa b.1‖ then 1 else 0)) *
      ∑ a ∈ 𝒜.erase b, θ a.1 * cH Sh a b * vecYsq Sh (fun c => X c.1) a b ≤
      4 * (copyP τ A b.1 * (markM S aa ℓ b.1 * rowEn (scatW S) X b.1)) := by
    intro b hb
    obtain ⟨j, o⟩ := b
    obtain ⟨hjM, k, rfl, hk⟩ := ff_mem_active hb
    have hj : σ' j ≠ 0 := (Finset.mem_filter.1 hjM).2
    by_cases hreg : 20 * Real.pi ≤ Astar * ‖markG S aa j‖
    · simp only [hreg, ite_true, sub_self, zero_mul]
      exact mul_nonneg (by norm_num) (hg0 j)
    simp only [hreg, ite_false, sub_zero, one_mul]
    have h1 := ff_row_gain_le hShu (fun c => X c.1) (fun c => θ c.1) (fun c => hθ c.1) 𝒜
      (j, some k)
    -- `m_j ≥ 1/4` at the irregular mark
    obtain ⟨-, hbr, -⟩ := strong_link_bridge hA y hj hk
    have hσ := hA.sigma_pos
    have hAs := hA.astar_pos
    have hβ0 : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have him : 0 ≤ (markG S aa j).im := by
      have h : 0 ≤ ((σ : ℂ) * markG S aa j).im := le_trans (by positivity) hbr
      rw [Complex.im_ofReal_mul] at h
      exact nonneg_of_mul_nonneg_right (by linarith) hσ
    have hirr : ℓ * ‖markG S aa j‖ ≤ 1 := by
      have h1 : Astar * ‖markG S aa j‖ ≤ 20 * Real.pi := (not_le.1 hreg).le
      have h2 : ξ * (20 * Real.pi) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hξ₀
        linarith
      calc ℓ * ‖markG S aa j‖ = ξ * (Astar * ‖markG S aa j‖) := by rw [hℓ]; ring
        _ ≤ ξ * (20 * Real.pi) := mul_le_mul_of_nonneg_left h1 hξ.le
        _ ≤ 1 := h2
    have hm : 1 / 4 ≤ markM S aa ℓ j :=
      irregular_markM S aa (by positivity) j him hirr
    -- `d̂_b = p_j d_j` when there is a second active copy
    rcases (𝒜.erase (j, some k)).eq_empty_or_nonempty with he | ⟨⟨i, o'⟩, ha⟩
    · rw [he, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (hg0 j)
    obtain ⟨hab, ha𝒜⟩ := Finset.mem_erase.1 ha
    obtain ⟨-, k', rfl, hk'⟩ := ff_mem_active ha𝒜
    have hci := copy_identities hSu hSs hτ0 hτ1 hncp A X (i := j) (k := i) (k₁ := k)
      (k₂ := k') hk hk' (Ne.symm hab) (hA.small_p j)
    have hrow : cRowE Sh (fun c => X c.1) (j, some k) = copyP τ A j * rowEn (scatW S) X j :=
      hci.2.2.1
    rw [hrow] at h1
    have h2 : copyP τ A j * rowEn (scatW S) X j ≤
        4 * (copyP τ A j * (markM S aa ℓ j * rowEn (scatW S) X j)) := by
      have := mul_le_mul_of_nonneg_right hm (mul_nonneg (hp0 j) (hd0 j))
      nlinarith
    exact h1.trans h2
  have hsub : 𝒜 ⊆ activeCopies Finset.univ A := by
    intro u hu
    simp only [h𝒜, activeCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  calc _ ≤ ∑ b ∈ 𝒜, 4 * (copyP τ A b.1 * (markM S aa ℓ b.1 * rowEn (scatW S) X b.1)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ b ∈ activeCopies Finset.univ A,
          4 * (copyP τ A b.1 * (markM S aa ℓ b.1 * rowEn (scatW S) X b.1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => mul_nonneg (by norm_num) (hg0 _)
    _ = 4 * ∑ i, copyOmega τ A i * (markM S aa ℓ i * rowEn (scatW S) X i) := by
        rw [← Finset.mul_sum, ff_sum_open τ A fun i => markM S aa ℓ i * rowEn (scatW S) X i]
    _ ≤ 4 * ∑ i, markM S aa ℓ i * rowEn (scatW S) X i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        have h1 := ff_copyOmega_le hτ0 hτ1 A i
        have h2 := mul_nonneg (hm0 i) (hd0 i)
        nlinarith
    _ = 4 * markHH S aa ℓ X := rfl

end FrozenState

/-! ### The first line -/

section Frozen

/-- §54.5 [sub:clock-5], first line: for every `ξ ≤ ξ₀`, `𝓛_fr V₀ ≥ c V₁^∨ − C(V_* + 𝓗)` at every
admissible physical state, for scores `0 ≤ θ ≤ 1` on the sites. -/
theorem frozen_first {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ ξ₀ : ℝ, 0 < c₀ ∧ 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (Hm : Matrix (Site N) (Site N) ℝ)
      (σ' : Site N → ℝ) (σ τ E Astar : ℝ)
      (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (X : Site N → F)
      (θ : Site N → ℝ), PhysAdm c₀ Hm σ' σ τ E Astar A → (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) →
      let S := physCopyState Hm σ' τ A y E
      let a := physAbsorb σ' τ A
      let Sh := copyMatrix τ A S
      let Xh : CopyIdx (Site N) ncp → F := fun c => X c.1
      let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
      let ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
      let th : CopyIdx (Site N) ncp → ℝ := fun c => θ c.1
      let HH := markHH S a (ξ * Astar) X
      frGen 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => scoreV0 𝒜' S' Xh th) Sh ≥
        c * scoreV1or 𝒜 Sh Xh th - C * (scoreVstar 𝒜 Sh Xh th + HH) := by
  obtain ⟨c₁, Cμ, hc₁, hCμ, hang⟩ := angular_moments hχ
  obtain ⟨c₂, Cr, hc₂, hCr, hrowE⟩ := small_link_rowE (F := F) hχ
  have hπ := Real.pi_pos
  refine ⟨min c₁ c₂, 1 / (20 * Real.pi), lt_min hc₁ hc₂, by positivity, fun ξ hξ hξ₀ =>
    ⟨1 / 8, 18 + 2 * Cμ + 2 * Cr, by norm_num, by positivity, ?_⟩⟩
  intro N _ ncp Hm σ' σ τ E Astar A y X θ hA hθ
  dsimp only
  have hξ1 : ξ ≤ 1 := hξ₀.trans (by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three])
  have hA₂ : PhysAdm c₂ Hm σ' σ τ E Astar A :=
    { hA with ratio := hA.ratio.trans (min_le_right _ _) }
  have hRE := hrowE ξ hξ hξ1 N ncp Hm σ' σ τ E Astar A y X hA₂
  dsimp only at hRE
  have hirr := ff_irregular hA y X θ hθ hξ hξ₀
  obtain ⟨hSu, hSs⟩ := ff_phys_unitary hA y
  have hτ0 := hA.tau_pos
  have hτ1 := hA.tau_lt
  have hncp := hA.ncp_pos
  have hShu := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hSu
  have hShs := copyMatrix_transpose τ A hSs
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hΛ : 0 < Astar / σ := div_pos hA.astar_pos hA.sigma_pos
  have hratio : copyBeta τ ncp / (Astar / σ) ≤ c₁ := hA.ratio.trans (min_le_left _ _)
  obtain ⟨hνfin, hν⟩ := ff_shiftLaw_finite χ (Astar / σ) (copyBeta τ ncp).toNNReal
  have hθ' : ∀ c : CopyIdx (Site N) ncp, 0 ≤ θ c.1 ∧ θ c.1 ≤ 1 := fun c => hθ c.1
  have hr : ∀ b : CopyIdx (Site N) ncp,
      0 ≤ (if 20 * Real.pi ≤ Astar * ‖markG (physCopyState Hm σ' τ A y E)
        (physAbsorb σ' τ A) b.1‖ then (1 : ℝ) else 0) ∧
      (if 20 * Real.pi ≤ Astar * ‖markG (physCopyState Hm σ' τ A y E)
        (physAbsorb σ' τ A) b.1‖ then (1 : ℝ) else 0) ≤ 1 := by
    intro b
    split_ifs <;> norm_num
  have hgen := ff_gen_sum hShu hShs (fun c => X c.1) (fun c => θ c.1) hθ'
    (activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A) hβ
    (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) hν hCμ.le _ hr ?_
  · have hVs := ff_Vstar_nonneg hShu (fun c => X c.1) (fun c => θ c.1) (fun c => (hθ c.1).1)
      (activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A)
    have hH0 : 0 ≤ markHH (physCopyState Hm σ' τ A y E) (physAbsorb σ' τ A)
        (ξ * Astar) X :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * Cr) hVs
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 35 / 2 + 2 * Cμ) hH0
    linarith
  · intro b hb hb1
    obtain ⟨-, hmean, h2, h4⟩ := hang (copyBeta τ ncp) (Astar / σ) hβ hΛ hratio _ hb1
    have hmean' : closeMean (shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) (copyBeta τ ncp)
        (copyMatrix τ A (physCopyState Hm σ' τ A y E) b b) =
        ∫ y', closeGamma (copyMatrix τ A (physCopyState Hm σ' τ A y E) b b)
          (closePhase (copyBeta τ ncp) y') ∂(shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal) := by
      simp [closeMean, hb1.ne]
    refine ⟨hmean' ▸ hmean, h2, h4, fun hrpos w => ?_⟩
    have hreg : 20 * Real.pi ≤ Astar * ‖markG (physCopyState Hm σ' τ A y E)
        (physAbsorb σ' τ A) b.1‖ := by
      by_contra h
      simp only [h, ite_false, lt_irrefl] at hrpos
    obtain ⟨j, o⟩ := b
    obtain ⟨hjM, k, rfl, hk⟩ := ff_mem_active hb
    have hj : σ' j ≠ 0 := (Finset.mem_filter.1 hjM).2
    obtain ⟨hs, hbr, -⟩ := strong_link_bridge hA y hj hk
    have hσ := hA.sigma_pos
    set g := markG (physCopyState Hm σ' τ A y E) (physAbsorb σ' τ A) j with hg
    have hGn : ‖(σ : ℂ) * g‖ = σ * ‖g‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    have hGreg : 20 * Real.pi ≤ Astar / σ * ‖(σ : ℂ) * g‖ := by
      have e : Astar / σ * (σ * ‖g‖) = Astar * ‖g‖ := by field_simp
      rw [hGn, e]
      exact hreg
    have hGpos : 0 < ‖(σ : ℂ) * g‖ :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hGreg) hΛ.le
    have hG : copyBeta τ ncp * ‖(σ : ℂ) * g‖ ^ 2 < ((σ : ℂ) * g).im := by
      have : 0 < copyBeta τ ncp * ‖(σ : ℂ) * g‖ ^ 2 := by positivity
      linarith
    have hlow := (strong_lower_moments hχ le_rfl hβ hΛ hGreg hG).2 w
    rw [hs]
    exact hlow

end Frozen

end AndersonEdge
