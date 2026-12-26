module

public import AndersonEdge.Removal.Basic
public import Anderson2D.Profiles.TestMartingale
public import Anderson2D.Profiles.InitialSelected

/-!
# The smoothed martingale cost

The compensated processes of the test functionals after smoothing with a torus density: the
martingale cost of §54.5 [inw:48.5] for the removal process of §44.3 [inw:38.3] with an arbitrary
initial law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The jump variance for one symmetric unitary state -/

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private theorem jv_toLp_sq (p : F × F) : ‖WithLp.toLp 2 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

private theorem jv_vecYsq_eq (S : Matrix κ κ ℂ) (X : κ → F) (a c : κ) :
    vecYsq S X a c = ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 := by
  rw [jv_toLp_sq]; rfl

omit [InnerProductSpace ℝ F] in
private theorem jv_fst_le (p : F × F) : ‖p.1‖ ≤ ‖WithLp.toLp 2 p‖ := by
  have h := jv_toLp_sq p
  have : ‖p.1‖ ^ 2 ≤ ‖WithLp.toLp 2 p‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖p.2‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

private theorem jv_cmul_norm (w : ℂ) (p : F × F) :
    ‖WithLp.toLp 2 (cmul w p)‖ = ‖w‖ * ‖WithLp.toLp 2 p‖ := by
  have h : ‖WithLp.toLp 2 (cmul w p)‖ ^ 2 = (‖w‖ * ‖WithLp.toLp 2 p‖) ^ 2 := by
    rw [jv_toLp_sq, mul_pow, jv_toLp_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [cmul]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_comm p.1 p.2]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

private theorem jv_vecY_swap (S : Matrix κ κ ℂ) (X : κ → F) (a c : κ) :
    ‖WithLp.toLp 2 (vecY S X c a)‖ = ‖WithLp.toLp 2 (vecY S X a c)‖ := by
  have h1 : (vecY S X c a).1 = (vecY S X a c).1 := by
    simp only [vecY]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · by_cases h : c = a
      · subst h; rfl
      · simp [h, Ne.symm h]
  have h2 : (vecY S X c a).2 = -(vecY S X a c).2 := by
    simp only [vecY]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← neg_smul]
    congr 1
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h : ‖WithLp.toLp 2 (vecY S X c a)‖ ^ 2 = ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 := by
    rw [jv_toLp_sq, jv_toLp_sq, h1, h2, norm_neg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

open ComplexConjugate

private theorem jv_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private theorem jv_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (l m : κ) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private theorem jv_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (jv_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem jv_col_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    ∑ a, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (jv_col hS c c)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem jv_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := jv_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

private theorem jv_cAp_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    cAp S c = ∑ a ∈ Finset.univ.erase c, ‖S a c‖ ^ 2 := by
  have h := jv_col_norm hS c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  rw [cAp]
  linarith

private theorem jv_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [jv_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_cAp_le_one (S : Matrix κ κ ℂ) (a : κ) : cAp S a ≤ 1 := by
  rw [cAp]
  nlinarith [sq_nonneg ‖S a a‖]

private theorem jv_sq_le_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S a c‖ ^ 2 ≤ cAp S a := by
  rw [jv_cAp_row hS]
  exact Finset.single_le_sum (f := fun c => ‖S a c‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

private theorem jv_sq_le_cAp' {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S c a‖ ^ 2 ≤ cAp S a := by
  rw [jv_cAp_col hS]
  exact Finset.single_le_sum (f := fun c => ‖S c a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

private theorem jv_cAp_zero {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a : κ}
    (h0 : cAp S a = 0) {c : κ} (h : c ≠ a) : S a c = 0 ∧ S c a = 0 := by
  have h1 := jv_sq_le_cAp hS h
  have h2 := jv_sq_le_cAp' hS h
  rw [h0] at h1 h2
  constructor
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _)))
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

private theorem jv_cRowE_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [is_tm_cRowE_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

private theorem jv_cRowE_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) : 0 ≤ cRowE S X a :=
  Finset.sum_nonneg fun _ _ => by unfold vecYsq; positivity

private theorem jv_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    jv_row_norm hS a, one_smul]

private theorem jv_vecD_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : vecD S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a) := by
  rw [jv_vecD_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

private theorem jv_vecY_shift {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (v : F) (a c : κ) : vecY S (fun l => X l - v) a c = vecY S X a c := by
  have h := jv_row hS a c
  have hre : ∑ l, (S a l * conj (S c l)).re = if a = c then 1 else 0 := by
    rw [← Complex.re_sum, h]; split_ifs <;> simp
  have him : ∑ l, (S a l * conj (S c l)).im = 0 := by
    rw [← Complex.im_sum, h]; split_ifs <;> simp
  simp only [vecY, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hre, him, zero_smul,
    sub_zero]
  split_ifs <;> simp

private theorem jv_vecY_diag_snd (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) :
    (vecY S X b b).2 = 0 := by
  simp only [vecY]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_im, zero_smul]

private theorem jv_norm_diag (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) :
    ‖WithLp.toLp 2 (vecY S X b b)‖ = ‖vecD S X b‖ := by
  have h : ‖WithLp.toLp 2 (vecY S X b b)‖ ^ 2 = ‖vecD S X b‖ ^ 2 := by
    rw [jv_toLp_sq, jv_vecY_diag_snd, norm_zero]; simp [vecD]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private theorem jv_vecD_sq_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : ‖vecD S X a‖ ^ 2 ≤ cAp S a * cRowE S X a := by
  rw [jv_vecD_erase hS, jv_cAp_row hS, jv_cRowE_erase hS]
  set s := Finset.univ.erase a
  have hn : ‖∑ l ∈ s, ‖S a l‖ ^ 2 • (X l - X a)‖ ≤ ∑ l ∈ s, ‖S a l‖ ^ 2 * ‖X l - X a‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : (∑ l ∈ s, ‖S a l‖ ^ 2 * ‖X l - X a‖) ^ 2 ≤
      (∑ l ∈ s, ‖S a l‖ ^ 2) * ∑ l ∈ s, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun l _ => sq_nonneg _)
      (fun l _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun l _ => le_of_eq ?_
    ring
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

omit [Fintype κ] [DecidableEq κ] [InnerProductSpace ℝ F] in
private theorem jv_norm_le_sqrt {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B)
    (l a : κ) : ‖X l - X a‖ ≤ Real.sqrt B := by
  have := Real.abs_le_sqrt (hB l a)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

private theorem jv_vecD_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ ≤ Real.sqrt B * cAp S a := by
  rw [jv_vecD_erase hS, jv_cAp_row hS, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (jv_norm_le_sqrt hB l a) (sq_nonneg _)

private theorem jv_cRowE_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : cRowE S X a ≤ B * cAp S a := by
  rw [jv_cRowE_erase hS, jv_cAp_row hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB l a) (sq_nonneg _)

private theorem jv_sum_row (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) :
    ∑ c, ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 = cRowE S X a := by
  simp only [cRowE, jv_vecYsq_eq]

private theorem jv_sum_col (S : Matrix κ κ ℂ) (X : κ → F) (c : κ) :
    ∑ a, ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 = cRowE S X c := by
  simp only [cRowE, jv_vecYsq_eq, jv_vecY_swap S X _ c]

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_den_pos (s : ℂ) {z : ℂ} (hz : ‖z‖ = 1) : 1 - ‖s‖ ≤ ‖1 - s * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (s * z)
  rw [norm_one, norm_mul, hz, mul_one] at h
  exact h

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_gamma_le {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma s z‖ ≤ 1 / (1 - ‖s‖) := by
  have hd := jv_den_pos s hz
  have h0 : 0 < 1 - ‖s‖ := by linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le h0 hd

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_gamma_ap {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma s z‖ * closeAperture s ≤ 2 := by
  have hd := jv_den_pos s hz
  have h0 : 0 < 1 - ‖s‖ := by linarith
  have hg := jv_gamma_le hs hz
  have hn := norm_nonneg s
  have e : closeAperture s = (1 - ‖s‖) * (1 + ‖s‖) := by rw [closeAperture]; ring
  have hγ0 := norm_nonneg (closeGamma s z)
  calc ‖closeGamma s z‖ * closeAperture s = (‖closeGamma s z‖ * (1 - ‖s‖)) * (1 + ‖s‖) := by
        rw [e]; ring
    _ ≤ 1 * (1 + ‖s‖) := by
        gcongr
        rw [le_div_iff₀ h0] at hg
        linarith
    _ ≤ 2 := by linarith

omit [Fintype κ] in
private theorem jv_off {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) (b : κ) (z : ℂ) {a c : κ}
    (ha : a ≠ b) (hc : c ≠ b) :
    redheffer S b z a c = S a c + closeGamma (S b b) z * S a b * S c b := by
  rw [redheffer_offLabel S b z ha hc]
  have h : S b c = S c b := by
    have := congrFun (congrFun hsym c) b
    rwa [Matrix.transpose_apply] at this
  rw [h]

private theorem jv_closed_unitary {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) : redheffer S b z ∈ unitaryGroup κ ℂ := by
  refine redheffer_mem_unitaryGroup' hS b hz.le ?_
  intro h
  have := jv_den_pos (S b b) hz
  rw [mul_comm] at h
  rw [h, norm_zero] at this
  linarith

private theorem jv_dY (S : Matrix κ κ ℂ) (X : κ → F) {b : κ} (hX : X b = 0)
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) {a c : κ} (ha : a ≠ b) (hc : c ≠ b) :
    ‖WithLp.toLp 2 (vecY (redheffer S b z) X a c) - WithLp.toLp 2 (vecY S X a c)‖ ≤
      ‖closeGamma (S b b) z‖ * ‖S a b‖ * ‖WithLp.toLp 2 (vecY S X b c)‖ +
      ‖closeGamma (S b b) z‖ * ‖S c b‖ * ‖WithLp.toLp 2 (vecY S X a b)‖ +
      ‖closeGamma (S b b) z‖ ^ 2 * ‖S a b‖ * ‖S c b‖ * ‖WithLp.toLp 2 (vecY S X b b)‖ := by
  set γ := closeGamma (S b b) z with hγ
  have hϖ : 0 < closeAperture (S b b) := by
    have h0 : 0 ≤ ‖S b b‖ := norm_nonneg _
    rw [closeAperture]; nlinarith
  have hU : ‖closeU (S b b) z‖ = closeAperture (S b b) * ‖γ‖ := by
    rw [closeU, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
  rw [first_variation S X b hX hb hz ha hc]
  have e : ∀ p q r t : WithLp 2 (F × F), p + q + r + t - p = q + r + t := fun p q r t => by abel
  rw [WithLp.toLp_add, WithLp.toLp_add, WithLp.toLp_add, e]
  refine (norm_add₃_le).trans (le_of_eq ?_)
  rw [jv_cmul_norm, jv_cmul_norm, jv_cmul_norm]
  simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, hU,
    abs_of_pos hϖ, abs_pow, abs_mul, abs_norm]
  field_simp

private theorem jv_dD (S : Matrix κ κ ℂ) (X : κ → F) {b : κ} (hX : X b = 0)
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) {a : κ} (ha : a ≠ b) :
    ‖vecD (redheffer S b z) X a - vecD S X a‖ ≤
      2 * (‖closeGamma (S b b) z‖ * ‖S a b‖ * ‖WithLp.toLp 2 (vecY S X b a)‖) +
      ‖closeGamma (S b b) z‖ ^ 2 * ‖S a b‖ ^ 2 * ‖vecD S X b‖ := by
  have h := jv_dY S X hX hb hz ha ha
  rw [jv_vecY_swap S X b a, jv_norm_diag] at h
  have e : vecD (redheffer S b z) X a - vecD S X a =
      (vecY (redheffer S b z) X a a - vecY S X a a).1 := rfl
  rw [e]
  refine (jv_fst_le _).trans ?_
  rw [WithLp.toLp_sub]
  refine h.trans (le_of_eq ?_)
  ring

omit [DecidableEq κ] in
private theorem jv_gram (c : κ → ℝ) (X : κ → F) :
    ∑ a, ∑ l, c a * c l * inner ℝ (X a) (X l) = ‖∑ a, c a • X a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

private theorem jv_dg_gram {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) :
    ∑ a, cRowE S X a =
      2 * (∑ a, ‖X a‖ ^ 2) - 2 * ∑ a, ∑ l, ‖S a l‖ ^ 2 * inner ℝ (X a) (X l) := by
  simp only [is_tm_cRowE_eq hS]
  have e : ∀ a l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 = ‖S a l‖ ^ 2 * ‖X l‖ ^ 2 +
      ‖S a l‖ ^ 2 * ‖X a‖ ^ 2 - 2 * (‖S a l‖ ^ 2 * inner ℝ (X a) (X l)) := by
    intro a l
    rw [norm_sub_sq_real, real_inner_comm]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a l => ‖S a l‖ ^ 2 * ‖X l‖ ^ 2)]
  simp only [← Finset.sum_mul, jv_col_norm hS, jv_row_norm hS, one_mul]
  ring

private theorem jv_Z_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    (X : κ → F) {b : κ} (hX : X b = 0) :
    ‖∑ a, ∑ l, conj (S a l) * S a b * S l b * (inner ℝ (X a) (X l) : ℂ)‖ ≤ cRowE S X b := by
  have hs : ∀ l, S b l = S l b := fun l => by
    have := congrFun (congrFun hsym l) b
    rwa [Matrix.transpose_apply] at this
  -- the inner sums are `⟨X_a, Y_ba⟩` in real and imaginary parts
  have hrow : ∀ a, ∑ l, conj (S a l) * S a b * S l b * (inner ℝ (X a) (X l) : ℂ) =
      S a b * ((inner ℝ (X a) (vecY S X b a).1 : ℝ) +
        (inner ℝ (X a) (vecY S X b a).2 : ℝ) * Complex.I) := by
    intro a
    have h1 : (vecY S X b a).1 = ∑ l, (S b l * conj (S a l)).re • X l := by
      simp only [vecY, hX, ite_self, sub_zero]
    have h2 : (vecY S X b a).2 = ∑ l, (S b l * conj (S a l)).im • X l := rfl
    rw [h1, h2, inner_sum, inner_sum, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right, hs l]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_mul] <;> ring
  have hpt : ∀ a, ‖S a b * ((inner ℝ (X a) (vecY S X b a).1 : ℝ) +
      (inner ℝ (X a) (vecY S X b a).2 : ℝ) * Complex.I)‖ ≤
      ‖S a b‖ * ‖X a‖ * ‖WithLp.toLp 2 (vecY S X b a)‖ := by
    intro a
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set u := inner ℝ (X a) (vecY S X b a).1
    set w := inner ℝ (X a) (vecY S X b a).2
    have hu := abs_real_inner_le_norm (X a) (vecY S X b a).1
    have hw := abs_real_inner_le_norm (X a) (vecY S X b a).2
    have hsq : ‖(u : ℂ) + (w : ℂ) * Complex.I‖ ^ 2 ≤
        (‖X a‖ * ‖WithLp.toLp 2 (vecY S X b a)‖) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, jv_toLp_sq]
      have h1 : u ^ 2 ≤ (‖X a‖ * ‖(vecY S X b a).1‖) ^ 2 := by
        rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have h2 : w ^ 2 ≤ (‖X a‖ * ‖(vecY S X b a).2‖) ^ 2 := by
        rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hd1 : ∑ a, (‖S a b‖ * ‖X a‖) ^ 2 = cRowE S X b := by
    rw [is_tm_cRowE_eq hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hX, sub_zero, hs a, mul_pow]
  have hd2 : ∑ a, ‖WithLp.toLp 2 (vecY S X b a)‖ ^ 2 = cRowE S X b := jv_sum_row S X b
  calc _ = ‖∑ a, S a b * ((inner ℝ (X a) (vecY S X b a).1 : ℝ) +
        (inner ℝ (X a) (vecY S X b a).2 : ℝ) * Complex.I)‖ := by
        rw [Finset.sum_congr rfl fun a _ => hrow a]
    _ ≤ ∑ a, ‖S a b‖ * ‖X a‖ * ‖WithLp.toLp 2 (vecY S X b a)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hpt a)
    _ ≤ Real.sqrt (∑ a, (‖S a b‖ * ‖X a‖) ^ 2) *
          Real.sqrt (∑ a, ‖WithLp.toLp 2 (vecY S X b a)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = cRowE S X b := by
        rw [hd1, hd2, Real.mul_self_sqrt (jv_cRowE_nonneg S X b)]

private theorem jv_dg_jump {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    (X : κ → F) {b : κ} (hX : X b = 0) (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    |(∑ a, cRowE (redheffer S b z) X a) - ∑ a, cRowE S X a| ≤
      8 * ‖closeGamma (S b b) z‖ * cRowE S X b := by
  set γ := closeGamma (S b b) z with hγ
  have hS' := jv_closed_unitary hS hb hz
  set Z := ∑ a, ∑ l, conj (S a l) * S a b * S l b * (inner ℝ (X a) (X l) : ℂ) with hZ
  have hW : ∀ a l, ‖redheffer S b z a l‖ ^ 2 * inner ℝ (X a) (X l) =
      (‖S a l‖ ^ 2 + 2 * (γ * (conj (S a l) * S a b * S l b)).re +
        ‖γ‖ ^ 2 * ‖S a b‖ ^ 2 * ‖S l b‖ ^ 2) * inner ℝ (X a) (X l) := by
    intro a l
    by_cases ha : a = b
    · subst ha; simp [hX]
    by_cases hl : l = b
    · subst hl; simp [hX]
    rw [jv_off hsym b z ha hl]
    congr 1
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, ← hγ, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have : ‖γ * S a b * S l b‖ ^ 2 = ‖γ‖ ^ 2 * ‖S a b‖ ^ 2 * ‖S l b‖ ^ 2 := by
      rw [norm_mul, norm_mul]; ring
    rw [this]
    have hre : (S a l * conj (γ * S a b * S l b)).re = (γ * (conj (S a l) * S a b * S l b)).re := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, map_mul]
      ring
    rw [hre]
    ring
  have hsum : ∑ a, ∑ l, ‖redheffer S b z a l‖ ^ 2 * inner ℝ (X a) (X l) =
      (∑ a, ∑ l, ‖S a l‖ ^ 2 * inner ℝ (X a) (X l)) + 2 * (γ * Z).re +
        ‖γ‖ ^ 2 * ‖∑ a, ‖S a b‖ ^ 2 • X a‖ ^ 2 := by
    simp only [hW, add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [hZ, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show γ * (conj (S a l) * S a b * S l b * (inner ℝ (X a) (X l) : ℂ)) =
        (γ * (conj (S a l) * S a b * S l b)) * ((inner ℝ (X a) (X l) : ℝ) : ℂ) by ring,
        Complex.re_mul_ofReal]
      ring
    · rw [← jv_gram (fun a => ‖S a b‖ ^ 2) X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
  have hD : ∑ a, ‖S a b‖ ^ 2 • X a = vecD S X b := by
    rw [jv_vecD_eq hS, hX]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_zero]
    have := congrFun (congrFun hsym a) b
    rw [Matrix.transpose_apply] at this
    rw [this]
  rw [jv_dg_gram hS', jv_dg_gram hS, hsum, hD]
  have hZb := jv_Z_le hS hsym X hX
  have hre : |(γ * Z).re| ≤ ‖γ‖ * cRowE S X b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hZb (norm_nonneg _)
  have hDb := jv_vecD_sq_le hS X b
  have hga := jv_gamma_ap hb hz
  have hd0 := jv_cRowE_nonneg S X b
  have hγ0 := norm_nonneg γ
  have hq : ‖γ‖ ^ 2 * ‖vecD S X b‖ ^ 2 ≤ 2 * ‖γ‖ * cRowE S X b := by
    have h1 : ‖γ‖ ^ 2 * ‖vecD S X b‖ ^ 2 ≤ ‖γ‖ ^ 2 * (cAp S b * cRowE S X b) :=
      mul_le_mul_of_nonneg_left hDb (sq_nonneg _)
    have h2 : ‖γ‖ * cAp S b ≤ 2 := hga
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hγ0 hd0)]
  have hq0 : 0 ≤ ‖γ‖ ^ 2 * ‖vecD S X b‖ ^ 2 := by positivity
  rw [abs_le] at hre ⊢
  constructor <;> nlinarith

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_quot_jump (D D' : F) (p p' : ℝ) (hp : p = 0 → D = 0)
    (hp' : p' = 0 → D' = 0) :
    ‖D'‖ ^ 2 / p' - ‖D‖ ^ 2 / p = inner ℝ (p'⁻¹ • D' + p⁻¹ • D) (D' - D) -
      inner ℝ (p'⁻¹ • D') (p⁻¹ • D) * (p' - p) := by
  by_cases h0 : p = 0 <;> by_cases h1 : p' = 0
  · rw [hp h0, h0, hp' h1, h1]; simp
  · rw [hp h0, h0]
    simp [real_inner_smul_left, div_eq_inv_mul]
  · rw [hp' h1, h1]
    simp [real_inner_smul_left, div_eq_inv_mul, inner_neg_right]
  · simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm D D']
    field_simp
    ring

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_quot_le (D D' : F) {p p' : ℝ} (hp0 : 0 ≤ p) (hp0' : 0 ≤ p')
    (hp : p = 0 → D = 0) (hp' : p' = 0 → D' = 0) :
    |‖D'‖ ^ 2 / p' - ‖D‖ ^ 2 / p| ≤
      (‖D'‖ / p' + ‖D‖ / p) * ‖D' - D‖ + ‖D'‖ / p' * (‖D‖ / p) * |p' - p| := by
  rw [jv_quot_jump D D' p p' hp hp']
  have hz : ∀ (q : ℝ) (E : F), 0 ≤ q → ‖q⁻¹ • E‖ = ‖E‖ / q := fun q E hq => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq), div_eq_inv_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [hz p' D' hp0', hz p D hp0]
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_))
      (abs_nonneg _)
    rw [hz p' D' hp0', hz p D hp0]

private theorem jv_vecD_zero {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {a : κ} (h : cAp S a = 0) : vecD S X a = 0 := by
  have := jv_vecD_sq_le hS X a
  rw [h, zero_mul] at this
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))

private theorem jv_z_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ / cAp S a ≤ Real.sqrt B := by
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h | h
  · rw [← h, div_zero]; exact Real.sqrt_nonneg _
  · rw [div_le_iff₀ h]; exact jv_vecD_le hS hB a

private theorem jv_z_sq_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    (‖vecD S X a‖ / cAp S a) ^ 2 ≤ cRowE S X a / cAp S a := by
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [div_pow, div_le_div_iff₀ (by positivity) h]
    have := jv_vecD_sq_le hS X a
    nlinarith [jv_cRowE_nonneg S X a]

private theorem jv_dAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S) {b : κ}
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) {a : κ} (ha : a ≠ b) :
    |cAp (redheffer S b z) a - cAp S a| ≤ 4 * ‖closeGamma (S b b) z‖ * ‖S a b‖ ^ 2 := by
  set w := closeGamma (S b b) z * S a b * S a b with hw
  have hnw : ‖w‖ = ‖closeGamma (S b b) z‖ * ‖S a b‖ ^ 2 := by
    rw [hw, norm_mul, norm_mul]; ring
  have hw2 : ‖w‖ ≤ 2 := by
    rw [hnw]
    have h1 := jv_sq_le_cAp' hS ha
    have h2 := jv_gamma_ap hb hz
    have : cAp S b = closeAperture (S b b) := rfl
    nlinarith [norm_nonneg (closeGamma (S b b) z)]
  have hx : ‖S a a‖ ≤ 1 := by
    have := jv_cAp_nonneg hS a
    rw [cAp] at this
    nlinarith [norm_nonneg (S a a)]
  rw [cAp, cAp, jv_off hsym b z ha ha, ← hw, mul_assoc 4, ← hnw]
  have h1 := norm_add_le (S a a) w
  have h2 := norm_sub_norm_le (S a a) (-w)
  rw [sub_neg_eq_add, norm_neg] at h2
  have hw0 := norm_nonneg w
  have hn0 := norm_nonneg (S a a + w)
  have hx0 := norm_nonneg (S a a)
  set u := ‖S a a + w‖
  set v := ‖S a a‖
  set t := ‖w‖
  have k1 : 0 ≤ (t - (u - v)) * (u + v) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (t - (v - u)) * (u + v) := mul_nonneg (by linarith) (by linarith)
  have k3 : 0 ≤ t * (4 - (u + v)) := mul_nonneg hw0 (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

private theorem jv_V0_term {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {b : κ} (hX : X b = 0)
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) {a : κ} (ha : a ≠ b) :
    |‖vecD (redheffer S b z) X a‖ ^ 2 / cAp (redheffer S b z) a -
        ‖vecD S X a‖ ^ 2 / cAp S a| ≤
      2 * Real.sqrt B * (2 * (‖closeGamma (S b b) z‖ * ‖S a b‖ *
          ‖WithLp.toLp 2 (vecY S X b a)‖) +
        ‖closeGamma (S b b) z‖ ^ 2 * ‖S a b‖ ^ 2 * ‖vecD S X b‖) +
      Real.sqrt B * (‖vecD S X a‖ / cAp S a) * (4 * ‖closeGamma (S b b) z‖ * ‖S a b‖ ^ 2) := by
  have hS' := jv_closed_unitary hS hb hz
  set S' := redheffer S b z
  have h := jv_quot_le (vecD S X a) (vecD S' X a) (jv_cAp_nonneg hS a) (jv_cAp_nonneg hS' a)
    (jv_vecD_zero hS X) (jv_vecD_zero hS' X)
  refine h.trans ?_
  have hz' := jv_z_le hS' hB a
  have hz0 := jv_z_le hS hB a
  have hzn : 0 ≤ ‖vecD S X a‖ / cAp S a := div_nonneg (norm_nonneg _) (jv_cAp_nonneg hS a)
  have hzn' : 0 ≤ ‖vecD S' X a‖ / cAp S' a := div_nonneg (norm_nonneg _) (jv_cAp_nonneg hS' a)
  have hdD := jv_dD S X hX hb hz ha
  have hdA := jv_dAp hS hsym hb hz ha
  have hsB := Real.sqrt_nonneg B
  have hdD0 := norm_nonneg (vecD S' X a - vecD S X a)
  refine add_le_add ?_ ?_
  · calc (‖vecD S' X a‖ / cAp S' a + ‖vecD S X a‖ / cAp S a) * ‖vecD S' X a - vecD S X a‖
        ≤ (Real.sqrt B + Real.sqrt B) * ‖vecD S' X a - vecD S X a‖ := by gcongr
      _ ≤ (Real.sqrt B + Real.sqrt B) * (2 * (‖closeGamma (S b b) z‖ * ‖S a b‖ *
          ‖WithLp.toLp 2 (vecY S X b a)‖) +
          ‖closeGamma (S b b) z‖ ^ 2 * ‖S a b‖ ^ 2 * ‖vecD S X b‖) :=
          mul_le_mul_of_nonneg_left hdD (by positivity)
      _ = _ := by ring
  · calc ‖vecD S' X a‖ / cAp S' a * (‖vecD S X a‖ / cAp S a) * |cAp S' a - cAp S a|
        ≤ Real.sqrt B * (‖vecD S X a‖ / cAp S a) * |cAp S' a - cAp S a| := by gcongr
      _ ≤ _ := by gcongr

private theorem jv_H_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (b : κ) :
    ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) ≤ B * cAp S b := by
  rw [jv_cAp_col hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_comm B]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h | h
  · rw [← h, div_zero]
    have := hB a a
    rw [sub_self, norm_zero] at this
    linarith
  · rw [div_le_iff₀ h]; exact jv_cRowE_le hS hB a

private theorem jv_H_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (b : κ) :
    0 ≤ ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (sq_nonneg _) (div_nonneg (jv_cRowE_nonneg S X a) (jv_cAp_nonneg hS a))

private theorem jv_V0_jump {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) {𝒜 : Finset κ} {b : κ} (hb𝒜 : b ∈ 𝒜) (hX : X b = 0)
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    |scoreV0 (𝒜.erase b) (redheffer S b z) X θ - scoreV0 𝒜 S X θ| ≤
      cRowE S X b + ‖closeGamma (S b b) z‖ *
        (8 * Real.sqrt B * (Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b)) +
          4 * Real.sqrt B * (Real.sqrt (cAp S b) * Real.sqrt
            (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a)))) := by
  set γ := closeGamma (S b b) z with hγ
  set S' := redheffer S b z
  set Hb := ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) with hHb
  have hϖ : 0 < cAp S b := by
    have h0 : 0 ≤ ‖S b b‖ := norm_nonneg _
    rw [cAp]; nlinarith
  have hsB := Real.sqrt_nonneg B
  have hγ0 := norm_nonneg γ
  -- decomposition: survivors and the removed label
  have hdec : scoreV0 (𝒜.erase b) S' X θ - scoreV0 𝒜 S X θ =
      (∑ a ∈ 𝒜.erase b, θ a * (‖vecD S' X a‖ ^ 2 / cAp S' a - ‖vecD S X a‖ ^ 2 / cAp S a)) -
        θ b * (‖vecD S X b‖ ^ 2 / cAp S b) := by
    rw [scoreV0, scoreV0, ← Finset.add_sum_erase _ _ hb𝒜]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
    ring
  rw [hdec]
  have hrem : |θ b * (‖vecD S X b‖ ^ 2 / cAp S b)| ≤ cRowE S X b := by
    have h1 : ‖vecD S X b‖ ^ 2 / cAp S b ≤ cRowE S X b := by
      rw [div_le_iff₀ hϖ]
      have := jv_vecD_sq_le hS X b
      linarith
    have h0 : 0 ≤ ‖vecD S X b‖ ^ 2 / cAp S b := by positivity
    rw [abs_of_nonneg (mul_nonneg (hθ b).1 h0)]
    nlinarith [(hθ b).1, (hθ b).2]
  -- the survivors
  set T : κ → ℝ := fun a => 2 * Real.sqrt B * (2 * (‖γ‖ * ‖S a b‖ *
      ‖WithLp.toLp 2 (vecY S X b a)‖) + ‖γ‖ ^ 2 * ‖S a b‖ ^ 2 * ‖vecD S X b‖) +
      Real.sqrt B * (‖vecD S X a‖ / cAp S a) * (4 * ‖γ‖ * ‖S a b‖ ^ 2) with hT
  have hT0 : ∀ a, 0 ≤ T a := fun a => by
    have := div_nonneg (norm_nonneg (vecD S X a)) (jv_cAp_nonneg hS a)
    positivity
  have hsurv : |∑ a ∈ 𝒜.erase b, θ a * (‖vecD S' X a‖ ^ 2 / cAp S' a -
      ‖vecD S X a‖ ^ 2 / cAp S a)| ≤ ∑ a ∈ Finset.univ.erase b, T a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a ha => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase b (Finset.subset_univ 𝒜))
        fun a _ _ => hT0 a)
    have hab : a ≠ b := Finset.ne_of_mem_erase ha
    rw [abs_mul, abs_of_nonneg (hθ a).1]
    have := jv_V0_term hS hsym hB hX hb hz hab
    have h0 := abs_nonneg (‖vecD S' X a‖ ^ 2 / cAp S' a - ‖vecD S X a‖ ^ 2 / cAp S a)
    nlinarith [(hθ a).1, (hθ a).2]
  -- sums over the survivors
  have hsum1 : ∑ a ∈ Finset.univ.erase b, ‖S a b‖ * ‖WithLp.toLp 2 (vecY S X b a)‖ ≤
      Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [← jv_cAp_col hS]
    gcongr
    rw [← jv_sum_row S X b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hsum2 : ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 = cAp S b := (jv_cAp_col hS b).symm
  have hsum3 : ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (‖vecD S X a‖ / cAp S a) ≤
      Real.sqrt (cAp S b) * Real.sqrt Hb := by
    have e : ∀ a, ‖S a b‖ ^ 2 * (‖vecD S X a‖ / cAp S a) =
        ‖S a b‖ * (‖S a b‖ * (‖vecD S X a‖ / cAp S a)) := fun a => by ring
    simp only [e]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [← jv_cAp_col hS]
    gcongr
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (jv_z_sq_le hS X a) (sq_nonneg _)
  have hDb : ‖vecD S X b‖ ≤ Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b) := by
    rw [← Real.sqrt_mul hϖ.le]
    exact Real.le_sqrt_of_sq_le (jv_vecD_sq_le hS X b)
  have hga : ‖γ‖ * cAp S b ≤ 2 := jv_gamma_ap hb hz
  have hP0 : 0 ≤ Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b) := by positivity
  have hTsum : ∑ a ∈ Finset.univ.erase b, T a ≤ ‖γ‖ *
      (8 * Real.sqrt B * (Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b)) +
        4 * Real.sqrt B * (Real.sqrt (cAp S b) * Real.sqrt Hb)) := by
    have e : ∑ a ∈ Finset.univ.erase b, T a =
        4 * Real.sqrt B * ‖γ‖ * (∑ a ∈ Finset.univ.erase b,
          ‖S a b‖ * ‖WithLp.toLp 2 (vecY S X b a)‖) +
        2 * Real.sqrt B * ‖γ‖ ^ 2 * ‖vecD S X b‖ * (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2) +
        4 * Real.sqrt B * ‖γ‖ * ∑ a ∈ Finset.univ.erase b,
          ‖S a b‖ ^ 2 * (‖vecD S X a‖ / cAp S a) := by
      simp only [hT, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e, hsum2]
    have h2 : ‖γ‖ ^ 2 * ‖vecD S X b‖ * cAp S b ≤
        2 * ‖γ‖ * (Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b)) := by
      have : ‖γ‖ ^ 2 * ‖vecD S X b‖ * cAp S b = ‖γ‖ * ‖vecD S X b‖ * (‖γ‖ * cAp S b) := by ring
      rw [this]
      have h3 : ‖γ‖ * ‖vecD S X b‖ ≤ ‖γ‖ * (Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b)) :=
        mul_le_mul_of_nonneg_left hDb hγ0
      nlinarith [mul_nonneg hγ0 (norm_nonneg (vecD S X b))]
    have k1 := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt B * ‖γ‖)
    have k3 := mul_le_mul_of_nonneg_left hsum3 (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt B * ‖γ‖)
    have k2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt B)
    nlinarith
  calc |(∑ a ∈ 𝒜.erase b, θ a * (‖vecD S' X a‖ ^ 2 / cAp S' a - ‖vecD S X a‖ ^ 2 / cAp S a)) -
        θ b * (‖vecD S X b‖ ^ 2 / cAp S b)|
      ≤ |∑ a ∈ 𝒜.erase b, θ a * (‖vecD S' X a‖ ^ 2 / cAp S' a - ‖vecD S X a‖ ^ 2 / cAp S a)| +
        |θ b * (‖vecD S X b‖ ^ 2 / cAp S b)| := abs_sub _ _
    _ ≤ _ := by linarith

private theorem jv_h_real {W W' pa pc pa' pc' ea ec d s : ℝ} (hpa : 0 < pa) (hpc : 0 < pc)
    (hW' : 0 ≤ W') (hs : 0 ≤ s) (hd : 0 ≤ d) (hea : 0 ≤ ea) (hec : 0 ≤ ec)
    (hε : ea + ec ≤ 1 / 16) (ha : |pa' - pa| ≤ 4 * ea * pa) (hc : |pc' - pc| ≤ 4 * ec * pc)
    (hWs : W = s ^ 2) (hdd : d ^ 2 = ea * ec * (pa * pc)) (hdW : |W' - W| ≤ 2 * s * d + d ^ 2) :
    |W' / (pa' * pc') / (1 + W' / (pa' * pc')) - W / (pa * pc) / (1 + W / (pa * pc))| ≤
      16 * (ea + ec) := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have hea4 : 4 * ea ≤ 1 / 4 := by linarith
  have hec4 : 4 * ec ≤ 1 / 4 := by linarith
  have hpa' : 3 / 4 * pa ≤ pa' := by
    have : 4 * ea * pa ≤ 1 / 4 * pa := mul_le_mul_of_nonneg_right hea4 hpa.le
    linarith
  have hpc' : 3 / 4 * pc ≤ pc' := by
    have : 4 * ec * pc ≤ 1 / 4 * pc := mul_le_mul_of_nonneg_right hec4 hpc.le
    linarith
  have hpc'' : pc' ≤ 5 / 4 * pc := by
    have : 4 * ec * pc ≤ 1 / 4 * pc := mul_le_mul_of_nonneg_right hec4 hpc.le
    linarith
  have hP0 : 0 < pa * pc := mul_pos hpa hpc
  have hPP : 9 / 16 * (pa * pc) ≤ pa' * pc' := by
    have := mul_le_mul hpa' hpc' (by positivity) (by linarith)
    linarith
  have hP0' : 0 < pa' * pc' := by linarith
  have hpa0' : 0 < pa' := by linarith
  have hpc0' : 0 < pc' := by linarith
  have hW0 : 0 ≤ W := by rw [hWs]; positivity
  have hε0 : 0 ≤ ea + ec := by linarith
  have e1 : W / (pa * pc) / (1 + W / (pa * pc)) = W / (W + pa * pc) := by field_simp; ring
  have e2 : W' / (pa' * pc') / (1 + W' / (pa' * pc')) = W' / (W' + pa' * pc') := by
    field_simp; ring
  rw [e1, e2]
  have hden : 0 < (W' + pa' * pc') * (W + pa * pc) := by positivity
  have key : W' / (W' + pa' * pc') - W / (W + pa * pc) =
      ((W' - W) * (pa * pc) - W * (pa' * pc' - pa * pc)) /
        ((W' + pa' * pc') * (W + pa * pc)) := by
    field_simp; ring
  rw [key, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  -- `|ΔP| ≤ 5εP`
  have hdP : |pa' * pc' - pa * pc| ≤ 5 * (ea + ec) * (pa * pc) := by
    have e : pa' * pc' - pa * pc = (pa' - pa) * pc' + pa * (pc' - pc) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hpa, abs_of_pos (by linarith : (0 : ℝ) < pc')]
    have k1 : |pa' - pa| * pc' ≤ 4 * ea * pa * (5 / 4 * pc) :=
      mul_le_mul ha hpc'' (by linarith) (by positivity)
    have k2 : pa * |pc' - pc| ≤ pa * (4 * ec * pc) := mul_le_mul_of_nonneg_left hc hpa.le
    have k3 : 4 * ea * pa * (5 / 4 * pc) + pa * (4 * ec * pc) =
        (5 * ea + 4 * ec) * (pa * pc) := by ring
    have k4 : (5 * ea + 4 * ec) * (pa * pc) ≤ 5 * (ea + ec) * (pa * pc) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0.le
    linarith
  have h4 : 4 * (ea * ec) ≤ (ea + ec) ^ 2 := by nlinarith [sq_nonneg (ea - ec)]
  -- `2sd ≤ ε(W + P)`
  have h2sd : 2 * s * d ≤ (ea + ec) * (W + pa * pc) := by
    have hsq : (2 * s * d) ^ 2 ≤ ((ea + ec) * (W + pa * pc)) ^ 2 := by
      have e : (2 * s * d) ^ 2 = 4 * (ea * ec) * (W * (pa * pc)) := by
        rw [mul_pow, mul_pow, hdd, ← hWs]; ring
      rw [e]
      have hWP : W * (pa * pc) ≤ (W + pa * pc) ^ 2 := by nlinarith
      calc 4 * (ea * ec) * (W * (pa * pc)) ≤ (ea + ec) ^ 2 * (W + pa * pc) ^ 2 :=
            mul_le_mul h4 hWP (by positivity) (by positivity)
        _ = ((ea + ec) * (W + pa * pc)) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hd2 : d ^ 2 ≤ (ea + ec) / 64 * (pa * pc) := by
    rw [hdd]
    have h5 : ea * ec ≤ (ea + ec) / 64 := by
      have : (ea + ec) ^ 2 ≤ (ea + ec) * (1 / 16) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hε hε0
      linarith
    exact mul_le_mul_of_nonneg_right h5 hP0.le
  have hA : |W' - W| * (pa * pc) ≤ 65 / 64 * (ea + ec) * (pa * pc) * (W + pa * pc) := by
    have k1 : (ea + ec) / 64 * (pa * pc) ≤ (ea + ec) / 64 * (W + pa * pc) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have k2 : |W' - W| ≤ 65 / 64 * (ea + ec) * (W + pa * pc) := by linarith
    calc |W' - W| * (pa * pc) ≤ 65 / 64 * (ea + ec) * (W + pa * pc) * (pa * pc) :=
          mul_le_mul_of_nonneg_right k2 hP0.le
      _ = _ := by ring
  have hB : W * |pa' * pc' - pa * pc| ≤ 5 * (ea + ec) * (pa * pc) * (W + pa * pc) := by
    have k1 := mul_le_mul_of_nonneg_left hdP hW0
    have k2 : W * (5 * (ea + ec) * (pa * pc)) ≤ (W + pa * pc) * (5 * (ea + ec) * (pa * pc)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hnum : |(W' - W) * (pa * pc) - W * (pa' * pc' - pa * pc)| ≤
      385 / 64 * (ea + ec) * (pa * pc) * (W + pa * pc) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hP0, abs_mul, abs_of_nonneg hW0]
    linarith
  have hC : pa * pc ≤ 16 / 9 * (W' + pa' * pc') := by linarith
  have hX0 : 0 ≤ (ea + ec) * (W + pa * pc) := by positivity
  calc |(W' - W) * (pa * pc) - W * (pa' * pc' - pa * pc)|
      ≤ 385 / 64 * (ea + ec) * (pa * pc) * (W + pa * pc) := hnum
    _ = 385 / 64 * (pa * pc) * ((ea + ec) * (W + pa * pc)) := by ring
    _ ≤ 385 / 64 * (16 / 9 * (W' + pa' * pc')) * ((ea + ec) * (W + pa * pc)) := by gcongr
    _ = 385 / 36 * ((ea + ec) * ((W' + pa' * pc') * (W + pa * pc))) := by ring
    _ ≤ 16 * ((ea + ec) * ((W' + pa' * pc') * (W + pa * pc))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 16 * (ea + ec) * ((W' + pa' * pc') * (W + pa * pc)) := by ring

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_sq_diff (x δ : ℂ) : |‖x + δ‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * ‖x‖ * ‖δ‖ + ‖δ‖ ^ 2 := by
  have h1 := norm_add_le x δ
  have h2 := norm_sub_norm_le x (-δ)
  rw [sub_neg_eq_add, norm_neg] at h2
  have := norm_nonneg δ
  have := norm_nonneg x
  have := norm_nonneg (x + δ)
  rw [abs_le]
  constructor <;> nlinarith

private theorem jv_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    0 ≤ cH S a c ∧ cH S a c ≤ 1 := by
  have hu : 0 ≤ cU S a c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (jv_cAp_nonneg hS a) (jv_cAp_nonneg hS c))
  refine ⟨div_nonneg hu (by linarith), ?_⟩
  rw [cH, div_le_one (by linarith)]
  linarith

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_cH_zero_left (S : Matrix κ κ ℂ) {a : κ} (h : cAp S a = 0) (c : κ) :
    cH S a c = 0 := by
  simp [cH, cU, h]

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_cH_zero_right (S : Matrix κ κ ℂ) (a : κ) {c : κ} (h : cAp S c = 0) :
    cH S a c = 0 := by
  simp [cH, cU, h]

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_cH_symm {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) (a c : κ) :
    cH S c a = cH S a c := by
  have h : S c a = S a c := by
    have := congrFun (congrFun hsym a) c
    rwa [Matrix.transpose_apply] at this
  simp only [cH, cU, h, mul_comm (cAp S c)]

private theorem jv_dH {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S) {b : κ}
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) {a c : κ} (ha : a ≠ b) (hc : c ≠ b)
    (hac : a ≠ c) :
    |cH (redheffer S b z) a c - cH S a c| ≤
      16 * (‖closeGamma (S b b) z‖ * ‖S a b‖ ^ 2 / cAp S a +
        ‖closeGamma (S b b) z‖ * ‖S c b‖ ^ 2 / cAp S c) := by
  set γ := closeGamma (S b b) z with hγ
  have hS' := jv_closed_unitary hS hb hz
  have hR0 : 0 ≤ 16 * (‖γ‖ * ‖S a b‖ ^ 2 / cAp S a + ‖γ‖ * ‖S c b‖ ^ 2 / cAp S c) := by
    have := jv_cAp_nonneg hS a
    have := jv_cAp_nonneg hS c
    positivity
  have hoff := jv_off hsym b z ha hc
  -- a decoupled survivor
  by_cases hpa : cAp S a = 0
  · obtain ⟨hab, -⟩ := jv_cAp_zero hS hpa (Ne.symm ha)
    obtain ⟨hac', -⟩ := jv_cAp_zero hS hpa (Ne.symm hac)
    have h1 : cH S a c = 0 := jv_cH_zero_left S hpa c
    have h2 : cH (redheffer S b z) a c = 0 := by
      simp [cH, cU, hoff, hab, hac']
    rw [h1, h2, sub_zero, abs_zero]
    exact hR0
  by_cases hpc : cAp S c = 0
  · obtain ⟨hcb, -⟩ := jv_cAp_zero hS hpc (Ne.symm hc)
    obtain ⟨-, hac'⟩ := jv_cAp_zero hS hpc hac
    have h1 : cH S a c = 0 := jv_cH_zero_right S a hpc
    have h2 : cH (redheffer S b z) a c = 0 := by
      simp [cH, cU, hoff, hcb, hac']
    rw [h1, h2, sub_zero, abs_zero]
    exact hR0
  have hpa0 : 0 < cAp S a := lt_of_le_of_ne (jv_cAp_nonneg hS a) (Ne.symm hpa)
  have hpc0 : 0 < cAp S c := lt_of_le_of_ne (jv_cAp_nonneg hS c) (Ne.symm hpc)
  set ea := ‖γ‖ * ‖S a b‖ ^ 2 / cAp S a with hea
  set ec := ‖γ‖ * ‖S c b‖ ^ 2 / cAp S c with hec
  have hea0 : 0 ≤ ea := by positivity
  have hec0 : 0 ≤ ec := by positivity
  by_cases hε : ea + ec ≤ 1 / 16
  · have hdA := jv_dAp hS hsym hb hz ha
    have hdC := jv_dAp hS hsym hb hz hc
    have hA' : 4 * ‖γ‖ * ‖S a b‖ ^ 2 = 4 * ea * cAp S a := by rw [hea]; field_simp
    have hC' : 4 * ‖γ‖ * ‖S c b‖ ^ 2 = 4 * ec * cAp S c := by rw [hec]; field_simp
    rw [hA'] at hdA
    rw [hC'] at hdC
    have hW := jv_sq_diff (S a c) (γ * S a b * S c b)
    have hnd : ‖γ * S a b * S c b‖ = ‖γ‖ * ‖S a b‖ * ‖S c b‖ := by rw [norm_mul, norm_mul]
    rw [hnd, ← hoff] at hW
    refine jv_h_real hpa0 hpc0 (sq_nonneg _) (norm_nonneg _) (by positivity) hea0 hec0 hε
      hdA hdC rfl ?_ hW
    rw [hea, hec]
    field_simp
  · push Not at hε
    have h1 := jv_cH_mem hS a c
    have h2 := jv_cH_mem hS' a c
    rw [abs_le]
    constructor <;> linarith

omit [Fintype κ] in
private theorem jv_off_comm (I : Finset κ) (f : κ → κ → ℝ) :
    ∑ a ∈ I, ∑ c ∈ I.erase a, f a c = ∑ c ∈ I, ∑ a ∈ I.erase c, f a c := by
  refine Finset.sum_comm' fun a c => ?_
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨ha, hca, hc⟩; exact ⟨⟨Ne.symm hca, ha⟩, hc⟩
  · rintro ⟨⟨hac, ha⟩, hc⟩; exact ⟨ha, Ne.symm hac, hc⟩

omit [Fintype κ] in
private theorem jv_off_erase {𝒜 : Finset κ} {b : κ} (hb : b ∈ 𝒜) (f : κ → κ → ℝ) :
    ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, f a c = (∑ a ∈ 𝒜.erase b, ∑ c ∈ (𝒜.erase b).erase a, f a c) +
      (∑ c ∈ 𝒜.erase b, f b c) + ∑ a ∈ 𝒜.erase b, f a b := by
  rw [← Finset.add_sum_erase _ _ hb]
  have h : ∀ a ∈ 𝒜.erase b, ∑ c ∈ 𝒜.erase a, f a c =
      f a b + ∑ c ∈ (𝒜.erase b).erase a, f a c := by
    intro a ha
    have hab : a ≠ b := Finset.ne_of_mem_erase ha
    have hb' : b ∈ 𝒜.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
    rw [← Finset.add_sum_erase _ _ hb', Finset.erase_right_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring

private theorem jv_schur_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (I : Finset κ) (a : κ) :
    ∑ c ∈ I.erase a, cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ * Real.sqrt (cAp S c) ≤
      Real.sqrt B * Real.sqrt (cAp S a) := by
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h0 | h0
  · simp only [jv_cH_zero_left S h0.symm, zero_mul, Finset.sum_const_zero]
    positivity
  have e : ∀ c, cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ * Real.sqrt (cAp S c) =
      ‖WithLp.toLp 2 (vecY S X a c)‖ * (cH S a c * Real.sqrt (cAp S c)) := fun c => by ring
  simp only [e]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have h1 : ∑ c ∈ I.erase a, ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 ≤ B * cAp S a := by
    refine le_trans ?_ (jv_cRowE_le hS hB a)
    rw [← jv_sum_row S X a]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      sq_nonneg _
  have h2 : ∑ c ∈ I.erase a, (cH S a c * Real.sqrt (cAp S c)) ^ 2 ≤ 1 := by
    have hpt : ∀ c ∈ I.erase a, (cH S a c * Real.sqrt (cAp S c)) ^ 2 ≤ ‖S a c‖ ^ 2 / cAp S a := by
      intro c _
      obtain ⟨hh0, hh1⟩ := jv_cH_mem hS a c
      have hc0 := jv_cAp_nonneg hS c
      rw [mul_pow, Real.sq_sqrt hc0]
      have hhu : cH S a c ≤ cU S a c := by
        have hu : 0 ≤ cU S a c := div_nonneg (sq_nonneg _) (mul_nonneg h0.le hc0)
        rw [cH, div_le_iff₀ (by linarith)]
        nlinarith
      rcases hc0.eq_or_lt with hc | hc
      · rw [← hc, mul_zero]; positivity
      have : cU S a c * cAp S c = ‖S a c‖ ^ 2 / cAp S a := by
        rw [cU]; field_simp
      calc cH S a c ^ 2 * cAp S c ≤ cH S a c * cAp S c := by
            have : cH S a c ^ 2 ≤ cH S a c := by nlinarith
            exact mul_le_mul_of_nonneg_right this hc.le
        _ ≤ cU S a c * cAp S c := mul_le_mul_of_nonneg_right hhu hc.le
        _ = _ := this
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_div, div_le_one h0, jv_cAp_row hS]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase a (Finset.subset_univ I)) fun _ _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := by
    have := hB a a; rw [sub_self, norm_zero] at this; linarith
  calc Real.sqrt (∑ c ∈ I.erase a, ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2) *
        Real.sqrt (∑ c ∈ I.erase a, (cH S a c * Real.sqrt (cAp S c)) ^ 2)
      ≤ Real.sqrt (B * cAp S a) * Real.sqrt 1 := by gcongr
    _ = Real.sqrt B * Real.sqrt (cAp S a) := by rw [Real.sqrt_one, mul_one, Real.sqrt_mul hB0]

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_cs2 (I : Finset κ) (J : κ → Finset κ) (f g : κ → κ → ℝ) :
    ∑ a ∈ I, ∑ c ∈ J a, f a c * g a c ≤
      Real.sqrt (∑ a ∈ I, ∑ c ∈ J a, f a c ^ 2) * Real.sqrt (∑ a ∈ I, ∑ c ∈ J a, g a c ^ 2) := by
  calc ∑ a ∈ I, ∑ c ∈ J a, f a c * g a c
      ≤ ∑ a ∈ I, Real.sqrt (∑ c ∈ J a, f a c ^ 2) * Real.sqrt (∑ c ∈ J a, g a c ^ 2) :=
        Finset.sum_le_sum fun a _ => Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ a ∈ I, Real.sqrt (∑ c ∈ J a, f a c ^ 2) ^ 2) *
          Real.sqrt (∑ a ∈ I, Real.sqrt (∑ c ∈ J a, g a c ^ 2) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem jv_schur {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (I : Finset κ) (x y : κ → ℝ) :
    ∑ a ∈ I, ∑ c ∈ I.erase a, cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ * x a * y c ≤
      Real.sqrt B * (Real.sqrt (∑ a ∈ I, x a ^ 2) * Real.sqrt (∑ c ∈ I, y c ^ 2)) := by
  set T : κ → κ → ℝ := fun a c => cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ with hT
  set p : κ → ℝ := fun a => Real.sqrt (cAp S a) with hp
  have hT0 : ∀ a c, 0 ≤ T a c := fun a c =>
    mul_nonneg (jv_cH_mem hS a c).1 (norm_nonneg _)
  have hTs : ∀ a c, T c a = T a c := fun a c => by
    simp only [hT, jv_cH_symm hsym, jv_vecY_swap]
  have hp0 : ∀ a, 0 ≤ p a := fun a => Real.sqrt_nonneg _
  have hpz : ∀ a c, p a = 0 → T a c = 0 := fun a c h => by
    have : cAp S a = 0 := by
      have := Real.sqrt_eq_zero'.mp h
      linarith [jv_cAp_nonneg hS a]
    simp only [hT, jv_cH_zero_left S this, zero_mul]
  have hpz' : ∀ a c, p c = 0 → T a c = 0 := fun a c h => by
    rw [← hTs]; exact hpz c a h
  have hsB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have hrow : ∀ a, ∑ c ∈ I.erase a, T a c * p c ≤ Real.sqrt B * p a := fun a =>
    jv_schur_row hS hB I a
  have hrow' : ∀ a, (∑ c ∈ I.erase a, T a c * p c) / p a ≤ Real.sqrt B := fun a => by
    rcases (hp0 a).eq_or_lt with h | h
    · rw [← h, div_zero]; exact hsB
    · rw [div_le_iff₀ h]; exact hrow a
  set f : κ → κ → ℝ := fun a c => Real.sqrt (T a c * p c / p a) * x a with hf
  set g : κ → κ → ℝ := fun a c => Real.sqrt (T a c * p a / p c) * y c with hg
  have hfg : ∀ a c, T a c * x a * y c = f a c * g a c := fun a c => by
    rcases (hp0 a).eq_or_lt with ha | ha
    · simp [hf, hg, hpz a c ha.symm]
    rcases (hp0 c).eq_or_lt with hc | hc
    · simp [hf, hg, hpz' a c hc.symm]
    have e : Real.sqrt (T a c * p c / p a) * Real.sqrt (T a c * p a / p c) = T a c := by
      rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (hT0 a c) hc.le) ha.le)]
      have : T a c * p c / p a * (T a c * p a / p c) = T a c ^ 2 := by
        field_simp
      rw [this, Real.sqrt_sq (hT0 a c)]
    simp only [hf, hg]
    nth_rewrite 1 [← e]
    ring
  have hf2 : ∑ a ∈ I, ∑ c ∈ I.erase a, f a c ^ 2 ≤ Real.sqrt B * ∑ a ∈ I, x a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : ∀ c, f a c ^ 2 = T a c * p c / p a * x a ^ 2 := fun c => by
      simp only [hf]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (hT0 a c) (hp0 c)) (hp0 a))]
    simp only [e]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_right (hrow' a) (sq_nonneg _)
  have hg2 : ∑ a ∈ I, ∑ c ∈ I.erase a, g a c ^ 2 ≤ Real.sqrt B * ∑ c ∈ I, y c ^ 2 := by
    rw [jv_off_comm I (fun a c => g a c ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have e : ∀ a, g a c ^ 2 = T c a * p a / p c * y c ^ 2 := fun a => by
      simp only [hg]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (hT0 a c) (hp0 a)) (hp0 c)), hTs]
    simp only [e]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    exact mul_le_mul_of_nonneg_right (hrow' c) (sq_nonneg _)
  have hx2 := Finset.sum_nonneg fun a (_ : a ∈ I) => sq_nonneg (x a)
  have hy2 := Finset.sum_nonneg fun a (_ : a ∈ I) => sq_nonneg (y a)
  calc ∑ a ∈ I, ∑ c ∈ I.erase a, cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ * x a * y c
      = ∑ a ∈ I, ∑ c ∈ I.erase a, f a c * g a c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => hfg a c
    _ ≤ _ := jv_cs2 I (fun a => I.erase a) f g
    _ ≤ Real.sqrt (Real.sqrt B * ∑ a ∈ I, x a ^ 2) * Real.sqrt (Real.sqrt B * ∑ c ∈ I, y c ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hf2) (Real.sqrt_le_sqrt hg2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul hsB, Real.sqrt_mul hsB]
        have := Real.mul_self_sqrt hsB
        calc Real.sqrt (Real.sqrt B) * Real.sqrt (∑ a ∈ I, x a ^ 2) *
              (Real.sqrt (Real.sqrt B) * Real.sqrt (∑ c ∈ I, y c ^ 2))
            = (Real.sqrt (Real.sqrt B) * Real.sqrt (Real.sqrt B)) *
                (Real.sqrt (∑ a ∈ I, x a ^ 2) * Real.sqrt (∑ c ∈ I, y c ^ 2)) := by ring
          _ = _ := by rw [this]

private theorem jv_V1_pair {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    (X : κ → F) {b : κ} (hX : X b = 0) (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) {a c : κ}
    (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c) :
    |cH (redheffer S b z) a c * vecYsq (redheffer S b z) X a c - cH S a c * vecYsq S X a c| ≤
      32 * (‖closeGamma (S b b) z‖ * ‖S a b‖ ^ 2 / cAp S a +
        ‖closeGamma (S b b) z‖ * ‖S c b‖ ^ 2 / cAp S c) * ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 +
      2 * ‖closeGamma (S b b) z‖ * (cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ * ‖S a b‖ *
        ‖WithLp.toLp 2 (vecY S X b c)‖) +
      2 * ‖closeGamma (S b b) z‖ * (cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ *
        ‖WithLp.toLp 2 (vecY S X a b)‖ * ‖S c b‖) +
      2 * ‖closeGamma (S b b) z‖ ^ 2 * ‖WithLp.toLp 2 (vecY S X b b)‖ *
        (cH S a c * ‖WithLp.toLp 2 (vecY S X a c)‖ * ‖S a b‖ * ‖S c b‖) +
      9 * ‖closeGamma (S b b) z‖ ^ 2 * (‖S a b‖ ^ 2 * ‖WithLp.toLp 2 (vecY S X b c)‖ ^ 2) +
      9 * ‖closeGamma (S b b) z‖ ^ 2 * (‖WithLp.toLp 2 (vecY S X a b)‖ ^ 2 * ‖S c b‖ ^ 2) +
      9 * ‖closeGamma (S b b) z‖ ^ 4 * ‖WithLp.toLp 2 (vecY S X b b)‖ ^ 2 *
        (‖S a b‖ ^ 2 * ‖S c b‖ ^ 2) := by
  have hS' := jv_closed_unitary hS hb hz
  have hdY := jv_dY S X hX hb hz ha hc
  have hdH := jv_dH hS hsym hb hz ha hc hac
  obtain ⟨h0, h1⟩ := jv_cH_mem hS a c
  obtain ⟨h0', h1'⟩ := jv_cH_mem hS' a c
  rw [jv_vecYsq_eq, jv_vecYsq_eq]
  set γ := ‖closeGamma (S b b) z‖
  set h := cH S a c
  set h' := cH (redheffer S b z) a c
  set ε := γ * ‖S a b‖ ^ 2 / cAp S a + γ * ‖S c b‖ ^ 2 / cAp S c
  set y := ‖WithLp.toLp 2 (vecY S X a c)‖
  set y' := ‖WithLp.toLp 2 (vecY (redheffer S b z) X a c)‖
  set Δ := ‖WithLp.toLp 2 (vecY (redheffer S b z) X a c) - WithLp.toLp 2 (vecY S X a c)‖
  set P := γ * ‖S a b‖ * ‖WithLp.toLp 2 (vecY S X b c)‖
  set Q := γ * ‖S c b‖ * ‖WithLp.toLp 2 (vecY S X a b)‖
  set R := γ ^ 2 * ‖S a b‖ * ‖S c b‖ * ‖WithLp.toLp 2 (vecY S X b b)‖
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hR : 0 ≤ R := by positivity
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : 0 ≤ y' := norm_nonneg _
  have hΔ : 0 ≤ Δ := norm_nonneg _
  have hyy : |y' - y| ≤ Δ := abs_norm_sub_norm_le _ _
  obtain ⟨hyy1, hyy2⟩ := abs_le.mp hyy
  have hk1 : |h' - h| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set k := |h' - h|
  have hk0 : 0 ≤ k := abs_nonneg _
  have e : h' * y' ^ 2 - h * y ^ 2 = (h' - h) * y' ^ 2 + h * ((y' - y) * (y' + y)) := by ring
  have t1 : |(h' - h) * y' ^ 2| ≤ 32 * ε * y ^ 2 + 2 * Δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y')]
    have hy2 : y' ^ 2 ≤ 2 * y ^ 2 + 2 * Δ ^ 2 := by
      have : y' ≤ y + Δ := by linarith
      have : y' ^ 2 ≤ (y + Δ) ^ 2 := pow_le_pow_left₀ hy' this 2
      nlinarith [sq_nonneg (y - Δ)]
    calc k * y' ^ 2 ≤ k * (2 * y ^ 2 + 2 * Δ ^ 2) := mul_le_mul_of_nonneg_left hy2 hk0
      _ = 2 * k * y ^ 2 + 2 * k * Δ ^ 2 := by ring
      _ ≤ 2 * (16 * ε) * y ^ 2 + 2 * 1 * Δ ^ 2 := by gcongr
      _ = _ := by ring
  have t2 : |h * ((y' - y) * (y' + y))| ≤ 2 * h * y * Δ + Δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg h0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ y' + y)]
    have : |y' - y| * (y' + y) ≤ Δ * (2 * y + Δ) :=
      mul_le_mul hyy (by linarith) (by linarith) hΔ
    calc h * (|y' - y| * (y' + y)) ≤ h * (Δ * (2 * y + Δ)) := mul_le_mul_of_nonneg_left this h0
      _ = 2 * h * y * Δ + h * Δ ^ 2 := by ring
      _ ≤ 2 * h * y * Δ + 1 * Δ ^ 2 := by gcongr
      _ = _ := by ring
  have hΔ2 : Δ ^ 2 ≤ 3 * (P ^ 2 + Q ^ 2 + R ^ 2) := by
    have : Δ ^ 2 ≤ (P + Q + R) ^ 2 := pow_le_pow_left₀ hΔ hdY 2
    nlinarith [sq_nonneg (P - Q), sq_nonneg (Q - R), sq_nonneg (P - R)]
  have t3 : 2 * h * y * Δ ≤ 2 * h * y * (P + Q + R) :=
    mul_le_mul_of_nonneg_left hdY (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have eP : P ^ 2 = γ ^ 2 * (‖S a b‖ ^ 2 * ‖WithLp.toLp 2 (vecY S X b c)‖ ^ 2) := by ring
  have eQ : Q ^ 2 = γ ^ 2 * (‖WithLp.toLp 2 (vecY S X a b)‖ ^ 2 * ‖S c b‖ ^ 2) := by ring
  have eR : R ^ 2 = γ ^ 4 * ‖WithLp.toLp 2 (vecY S X b b)‖ ^ 2 * (‖S a b‖ ^ 2 * ‖S c b‖ ^ 2) := by
    ring
  have e3 : 2 * h * y * (P + Q + R) =
      2 * γ * (h * y * ‖S a b‖ * ‖WithLp.toLp 2 (vecY S X b c)‖) +
      2 * γ * (h * y * ‖WithLp.toLp 2 (vecY S X a b)‖ * ‖S c b‖) +
      2 * γ ^ 2 * ‖WithLp.toLp 2 (vecY S X b b)‖ * (h * y * ‖S a b‖ * ‖S c b‖) := by ring
  linarith

omit [Fintype κ] in
private theorem jv_off_prod (I : Finset κ) {u v : κ → ℝ} (hv : ∀ c, 0 ≤ v c)
    (hu : ∀ a, 0 ≤ u a) :
    ∑ a ∈ I, ∑ c ∈ I.erase a, u a * v c ≤ (∑ a ∈ I, u a) * ∑ c ∈ I, v c := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset a I) fun c _ _ => hv c) (hu a)

private theorem jv_V1_jump {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) {𝒜 : Finset κ} {b : κ} (hb𝒜 : b ∈ 𝒜) (hX : X b = 0)
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    |scoreV1and (𝒜.erase b) (redheffer S b z) X θ - scoreV1and 𝒜 S X θ| ≤
      2 * cRowE S X b + ‖closeGamma (S b b) z‖ *
        (64 * (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a)) +
          8 * Real.sqrt B * (Real.sqrt (cAp S b) * Real.sqrt (cRowE S X b))) +
      54 * ‖closeGamma (S b b) z‖ ^ 2 * (cAp S b * cRowE S X b) := by
  set γ := ‖closeGamma (S b b) z‖ with hγ
  set S' := redheffer S b z
  set U := 𝒜.erase b with hU
  set Hb := ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) with hHb
  set db := cRowE S X b with hdb
  set pb := cAp S b with hpb
  set ybb := ‖WithLp.toLp 2 (vecY S X b b)‖ with hybb
  have hϖ : 0 < pb := by
    have h0 : 0 ≤ ‖S b b‖ := norm_nonneg _
    rw [hpb, cAp]; nlinarith
  have hγ0 : 0 ≤ γ := norm_nonneg _
  have hγϖ : γ * pb ≤ 2 := jv_gamma_ap hb hz
  have hsB := Real.sqrt_nonneg B
  have hdb0 : 0 ≤ db := jv_cRowE_nonneg S X b
  have hHb0 : 0 ≤ Hb := jv_H_nonneg hS X b
  have hUb : ∀ a ∈ U, a ≠ b := fun a ha => Finset.ne_of_mem_erase ha
  have hUsub : U ⊆ Finset.univ.erase b := fun a ha =>
    Finset.mem_erase.mpr ⟨hUb a ha, Finset.mem_univ a⟩
  -- column and row sums
  have hcolS : ∑ a ∈ U, ‖S a b‖ ^ 2 ≤ pb := by
    rw [hpb, jv_cAp_col hS]
    exact Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ => sq_nonneg _
  have hrowY : ∑ c ∈ U, ‖WithLp.toLp 2 (vecY S X b c)‖ ^ 2 ≤ db := by
    rw [hdb, ← jv_sum_row S X b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hcolY : ∑ a ∈ U, ‖WithLp.toLp 2 (vecY S X a b)‖ ^ 2 ≤ db := by
    rw [hdb, ← jv_sum_col S X b]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hcolY' : ∑ a, ‖WithLp.toLp 2 (vecY S X a b)‖ ^ 2 = db := jv_sum_col S X b
  have hrowY' : ∑ c, ‖WithLp.toLp 2 (vecY S X b c)‖ ^ 2 = db := jv_sum_row S X b
  have hybb2 : ybb ^ 2 ≤ pb * db := by rw [hybb, jv_norm_diag]; exact jv_vecD_sq_le hS X b
  have hybb' : ybb ≤ Real.sqrt pb * Real.sqrt db := by
    rw [← Real.sqrt_mul hϖ.le]
    exact Real.le_sqrt_of_sq_le hybb2
  -- decomposition
  have hdec : scoreV1and 𝒜 S X θ =
      (∑ a ∈ U, ∑ c ∈ U.erase a, θ a * θ c * cH S a c * vecYsq S X a c) +
        (∑ c ∈ U, θ b * θ c * cH S b c * vecYsq S X b c) +
        ∑ a ∈ U, θ a * θ b * cH S a b * vecYsq S X a b :=
    jv_off_erase hb𝒜 (fun a c => θ a * θ c * cH S a c * vecYsq S X a c)
  have hrem1 : 0 ≤ ∑ c ∈ U, θ b * θ c * cH S b c * vecYsq S X b c ∧
      ∑ c ∈ U, θ b * θ c * cH S b c * vecYsq S X b c ≤ db := by
    constructor
    · exact Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (mul_nonneg (hθ b).1 (hθ c).1)
        (jv_cH_mem hS b c).1) (by rw [jv_vecYsq_eq]; positivity)
    · refine le_trans (Finset.sum_le_sum fun c _ => ?_) hrowY
      rw [jv_vecYsq_eq]
      have h1 : θ b * θ c * cH S b c ≤ 1 := by
        have := mul_le_mul (hθ b).2 (hθ c).2 (hθ c).1 zero_le_one
        have := mul_le_mul this (jv_cH_mem hS b c).2 (jv_cH_mem hS b c).1 (by norm_num)
        linarith
      exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hrem2 : 0 ≤ ∑ a ∈ U, θ a * θ b * cH S a b * vecYsq S X a b ∧
      ∑ a ∈ U, θ a * θ b * cH S a b * vecYsq S X a b ≤ db := by
    constructor
    · exact Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg (mul_nonneg (hθ c).1 (hθ b).1)
        (jv_cH_mem hS c b).1) (by rw [jv_vecYsq_eq]; positivity)
    · refine le_trans (Finset.sum_le_sum fun a _ => ?_) hcolY
      rw [jv_vecYsq_eq]
      have h1 : θ a * θ b * cH S a b ≤ 1 := by
        have := mul_le_mul (hθ a).2 (hθ b).2 (hθ b).1 zero_le_one
        have := mul_le_mul this (jv_cH_mem hS a b).2 (jv_cH_mem hS a b).1 (by norm_num)
        linarith
      exact mul_le_of_le_one_left (sq_nonneg _) h1
  -- the survivors
  set y : κ → κ → ℝ := fun a c => ‖WithLp.toLp 2 (vecY S X a c)‖ with hy
  set T : κ → κ → ℝ := fun a c => cH S a c * y a c with hT
  set e : κ → ℝ := fun a => γ * ‖S a b‖ ^ 2 / cAp S a with he
  have he0 : ∀ a, 0 ≤ e a := fun a => by
    have := jv_cAp_nonneg hS a; simp only [he]; positivity
  have hpair : ∀ a ∈ U, ∀ c ∈ U.erase a,
      |θ a * θ c * cH S' a c * vecYsq S' X a c - θ a * θ c * cH S a c * vecYsq S X a c| ≤
        32 * (e a * y a c ^ 2) + 32 * (e c * y a c ^ 2) +
        2 * γ * (T a c * ‖S a b‖ * y b c) + 2 * γ * (T a c * y a b * ‖S c b‖) +
        2 * γ ^ 2 * ybb * (T a c * ‖S a b‖ * ‖S c b‖) +
        9 * γ ^ 2 * (‖S a b‖ ^ 2 * y b c ^ 2) + 9 * γ ^ 2 * (y a b ^ 2 * ‖S c b‖ ^ 2) +
        9 * γ ^ 4 * ybb ^ 2 * (‖S a b‖ ^ 2 * ‖S c b‖ ^ 2) := by
    intro a ha c hc
    have hca : c ≠ a := Finset.ne_of_mem_erase hc
    have hcU : c ∈ U := Finset.mem_of_mem_erase hc
    have h := jv_V1_pair hS hsym X hX hb hz (hUb a ha) (hUb c hcU) (Ne.symm hca)
    have hθθ : |θ a * θ c| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hθ a).1 (hθ c).1)]
      have := mul_le_mul (hθ a).2 (hθ c).2 (hθ c).1 zero_le_one
      linarith
    have e1 : θ a * θ c * cH S' a c * vecYsq S' X a c - θ a * θ c * cH S a c * vecYsq S X a c =
        θ a * θ c * (cH S' a c * vecYsq S' X a c - cH S a c * vecYsq S X a c) := by ring
    rw [e1, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hθθ).trans (h.trans (le_of_eq ?_))
    simp only [hy, hT, he, hybb]
    ring
  have hsurv : |(∑ a ∈ U, ∑ c ∈ U.erase a, θ a * θ c * cH S' a c * vecYsq S' X a c) -
      ∑ a ∈ U, ∑ c ∈ U.erase a, θ a * θ c * cH S a c * vecYsq S X a c| ≤
      ∑ a ∈ U, ∑ c ∈ U.erase a, (32 * (e a * y a c ^ 2) + 32 * (e c * y a c ^ 2) +
        2 * γ * (T a c * ‖S a b‖ * y b c) + 2 * γ * (T a c * y a b * ‖S c b‖) +
        2 * γ ^ 2 * ybb * (T a c * ‖S a b‖ * ‖S c b‖) +
        9 * γ ^ 2 * (‖S a b‖ ^ 2 * y b c ^ 2) + 9 * γ ^ 2 * (y a b ^ 2 * ‖S c b‖ ^ 2) +
        9 * γ ^ 4 * ybb ^ 2 * (‖S a b‖ ^ 2 * ‖S c b‖ ^ 2)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => hpair a ha c hc)
  have hsplit : ∑ a ∈ U, ∑ c ∈ U.erase a, (32 * (e a * y a c ^ 2) + 32 * (e c * y a c ^ 2) +
        2 * γ * (T a c * ‖S a b‖ * y b c) + 2 * γ * (T a c * y a b * ‖S c b‖) +
        2 * γ ^ 2 * ybb * (T a c * ‖S a b‖ * ‖S c b‖) +
        9 * γ ^ 2 * (‖S a b‖ ^ 2 * y b c ^ 2) + 9 * γ ^ 2 * (y a b ^ 2 * ‖S c b‖ ^ 2) +
        9 * γ ^ 4 * ybb ^ 2 * (‖S a b‖ ^ 2 * ‖S c b‖ ^ 2)) =
      32 * (∑ a ∈ U, ∑ c ∈ U.erase a, e a * y a c ^ 2) +
      32 * (∑ a ∈ U, ∑ c ∈ U.erase a, e c * y a c ^ 2) +
      2 * γ * (∑ a ∈ U, ∑ c ∈ U.erase a, T a c * ‖S a b‖ * y b c) +
      2 * γ * (∑ a ∈ U, ∑ c ∈ U.erase a, T a c * y a b * ‖S c b‖) +
      2 * γ ^ 2 * ybb * (∑ a ∈ U, ∑ c ∈ U.erase a, T a c * ‖S a b‖ * ‖S c b‖) +
      9 * γ ^ 2 * (∑ a ∈ U, ∑ c ∈ U.erase a, ‖S a b‖ ^ 2 * y b c ^ 2) +
      9 * γ ^ 2 * (∑ a ∈ U, ∑ c ∈ U.erase a, y a b ^ 2 * ‖S c b‖ ^ 2) +
      9 * γ ^ 4 * ybb ^ 2 * ∑ a ∈ U, ∑ c ∈ U.erase a, ‖S a b‖ ^ 2 * ‖S c b‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  -- the eight double sums
  have hεd : ∀ a, e a * cRowE S X a = γ * (‖S a b‖ ^ 2 * (cRowE S X a / cAp S a)) := fun a => by
    simp only [he]; ring
  have k1 : ∑ a ∈ U, ∑ c ∈ U.erase a, e a * y a c ^ 2 ≤ γ * Hb := by
    calc ∑ a ∈ U, ∑ c ∈ U.erase a, e a * y a c ^ 2 ≤ ∑ a ∈ U, e a * cRowE S X a := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← Finset.mul_sum, ← jv_sum_row S X a]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (he0 a)
      _ ≤ ∑ a ∈ Finset.univ.erase b, e a * cRowE S X a :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub fun a _ _ =>
            mul_nonneg (he0 a) (jv_cRowE_nonneg S X a)
      _ = γ * Hb := by rw [hHb, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => hεd a
  have k2 : ∑ a ∈ U, ∑ c ∈ U.erase a, e c * y a c ^ 2 ≤ γ * Hb := by
    rw [jv_off_comm U (fun a c => e c * y a c ^ 2)]
    calc ∑ c ∈ U, ∑ a ∈ U.erase c, e c * y a c ^ 2 ≤ ∑ c ∈ U, e c * cRowE S X c := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← Finset.mul_sum, ← jv_sum_col S X c]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun _ _ _ => sq_nonneg _) (he0 c)
      _ ≤ ∑ a ∈ Finset.univ.erase b, e a * cRowE S X a :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub fun a _ _ =>
            mul_nonneg (he0 a) (jv_cRowE_nonneg S X a)
      _ = γ * Hb := by rw [hHb, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => hεd a
  have k3 : ∑ a ∈ U, ∑ c ∈ U.erase a, T a c * ‖S a b‖ * y b c ≤
      Real.sqrt B * (Real.sqrt pb * Real.sqrt db) := by
    refine (jv_schur hS hsym hB U (fun a => ‖S a b‖) (fun c => y b c)).trans ?_
    gcongr
  have k4 : ∑ a ∈ U, ∑ c ∈ U.erase a, T a c * y a b * ‖S c b‖ ≤
      Real.sqrt B * (Real.sqrt pb * Real.sqrt db) := by
    refine (jv_schur hS hsym hB U (fun a => y a b) (fun c => ‖S c b‖)).trans ?_
    rw [mul_comm (Real.sqrt pb)]
    gcongr
  have k5 : ∑ a ∈ U, ∑ c ∈ U.erase a, T a c * ‖S a b‖ * ‖S c b‖ ≤ Real.sqrt B * pb := by
    refine (jv_schur hS hsym hB U (fun a => ‖S a b‖) (fun c => ‖S c b‖)).trans ?_
    have : Real.sqrt (∑ a ∈ U, ‖S a b‖ ^ 2) ≤ Real.sqrt pb := Real.sqrt_le_sqrt hcolS
    have h2 : Real.sqrt pb * Real.sqrt pb = pb := Real.mul_self_sqrt hϖ.le
    calc Real.sqrt B * (Real.sqrt (∑ a ∈ U, ‖S a b‖ ^ 2) * Real.sqrt (∑ c ∈ U, ‖S c b‖ ^ 2))
        ≤ Real.sqrt B * (Real.sqrt pb * Real.sqrt pb) := by gcongr
      _ = _ := by rw [h2]
  have k6 : ∑ a ∈ U, ∑ c ∈ U.erase a, ‖S a b‖ ^ 2 * y b c ^ 2 ≤ pb * db := by
    refine (jv_off_prod U (fun c => sq_nonneg (y b c)) (fun a => sq_nonneg ‖S a b‖)).trans ?_
    exact mul_le_mul hcolS hrowY (Finset.sum_nonneg fun _ _ => sq_nonneg _) hϖ.le
  have k7 : ∑ a ∈ U, ∑ c ∈ U.erase a, y a b ^ 2 * ‖S c b‖ ^ 2 ≤ pb * db := by
    refine (jv_off_prod U (fun c => sq_nonneg ‖S c b‖) (fun a => sq_nonneg (y a b))).trans ?_
    rw [mul_comm pb]
    exact mul_le_mul hcolY hcolS (Finset.sum_nonneg fun _ _ => sq_nonneg _) hdb0
  have k8 : ∑ a ∈ U, ∑ c ∈ U.erase a, ‖S a b‖ ^ 2 * ‖S c b‖ ^ 2 ≤ pb * pb := by
    refine (jv_off_prod U (fun c => sq_nonneg ‖S c b‖) (fun a => sq_nonneg ‖S a b‖)).trans ?_
    exact mul_le_mul hcolS hcolS (Finset.sum_nonneg fun _ _ => sq_nonneg _) hϖ.le
  have f1 : γ ^ 2 * ybb * (Real.sqrt B * pb) ≤
      2 * (γ * (Real.sqrt B * (Real.sqrt pb * Real.sqrt db))) := by
    have hybb0 : 0 ≤ ybb := norm_nonneg _
    calc γ ^ 2 * ybb * (Real.sqrt B * pb) = (γ * pb) * (γ * (Real.sqrt B * ybb)) := by ring
      _ ≤ 2 * (γ * (Real.sqrt B * (Real.sqrt pb * Real.sqrt db))) := by
          apply mul_le_mul hγϖ _ (by positivity) (by norm_num)
          gcongr
  have f2 : γ ^ 4 * ybb ^ 2 * (pb * pb) ≤ 4 * (γ ^ 2 * (pb * db)) := by
    have hg2 : (γ * pb) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (mul_nonneg hγ0 hϖ.le) hγϖ 2
      linarith
    calc γ ^ 4 * ybb ^ 2 * (pb * pb) = (γ * pb) ^ 2 * (γ ^ 2 * ybb ^ 2) := by ring
      _ ≤ 4 * (γ ^ 2 * (pb * db)) :=
          mul_le_mul hg2 (mul_le_mul_of_nonneg_left hybb2 (by positivity)) (by positivity)
            (by norm_num)
  have m3 := mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ 2 * γ)
  have m4 := mul_le_mul_of_nonneg_left k4 (by positivity : (0 : ℝ) ≤ 2 * γ)
  have m5 := mul_le_mul_of_nonneg_left k5
    (by positivity : (0 : ℝ) ≤ 2 * γ ^ 2 * ybb)
  have m6 := mul_le_mul_of_nonneg_left k6 (by positivity : (0 : ℝ) ≤ 9 * γ ^ 2)
  have m7 := mul_le_mul_of_nonneg_left k7 (by positivity : (0 : ℝ) ≤ 9 * γ ^ 2)
  have m8 := mul_le_mul_of_nonneg_left k8 (by positivity : (0 : ℝ) ≤ 9 * γ ^ 4 * ybb ^ 2)
  have m1 := mul_le_mul_of_nonneg_left k1 (by norm_num : (0 : ℝ) ≤ 32)
  have m2 := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 32)
  rw [hsplit] at hsurv
  have hA' : scoreV1and U S' X θ =
      ∑ a ∈ U, ∑ c ∈ U.erase a, θ a * θ c * cH S' a c * vecYsq S' X a c := rfl
  rw [hA', hdec]
  obtain ⟨r1, r1'⟩ := hrem1
  obtain ⟨r2, r2'⟩ := hrem2
  set A' := ∑ a ∈ U, ∑ c ∈ U.erase a, θ a * θ c * cH S' a c * vecYsq S' X a c
  set A := ∑ a ∈ U, ∑ c ∈ U.erase a, θ a * θ c * cH S a c * vecYsq S X a c
  have e5 : 2 * γ ^ 2 * ybb * (Real.sqrt B * pb) = 2 * (γ ^ 2 * ybb * (Real.sqrt B * pb)) := by
    ring
  have e8 : 9 * γ ^ 4 * ybb ^ 2 * (pb * pb) = 9 * (γ ^ 4 * ybb ^ 2 * (pb * pb)) := by ring
  rw [abs_le] at hsurv ⊢
  obtain ⟨s1, s2⟩ := hsurv
  constructor <;> linarith

private theorem jv_shift_univ_le (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    shiftLaw χ Λ β Set.univ ≤ 1 := by
  rw [shiftLaw, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

private theorem jv_shift_finite (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ Λ β) :=
  ⟨(jv_shift_univ_le χ Λ β).trans_lt ENNReal.one_lt_top⟩

private theorem jv_shift_real_le (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    (shiftLaw χ Λ β).real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using jv_shift_univ_le χ Λ β)

private theorem jv_shift_ac (χ : ℝ → ℝ) (Λ : ℝ) {β : ℝ≥0} (hβ : β ≠ 0) :
    shiftLaw χ Λ β ≪ volume := by
  rw [shiftLaw]
  refine Measure.AbsolutelyContinuous.smul_left ?_ _
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hβ]
  exact withDensity_absolutelyContinuous _ _

private theorem jv_gamma_meas (s : ℂ) (β : ℝ) :
    Measurable fun y : ℝ => ‖closeGamma s (closePhase β y)‖ ^ 2 := by
  unfold closeGamma closePhase
  fun_prop

private theorem jv_gamma_int {ν : Measure ℝ} [IsFiniteMeasure ν] {s : ℂ} (hs : ‖s‖ < 1)
    {β : ℝ} (hβ : 0 < β) : Integrable (fun y : ℝ => ‖closeGamma s (closePhase β y)‖ ^ 2) ν := by
  refine Integrable.of_bound (jv_gamma_meas s β).aestronglyMeasurable ((1 / (1 - ‖s‖)) ^ 2)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (jv_gamma_le hs (norm_closePhase hβ y)) 2

private theorem jv_le_sqrt {x B p : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (h : x ≤ B * p) :
    x ≤ Real.sqrt B * Real.sqrt p * Real.sqrt x := by
  rw [← Real.sqrt_mul hB]
  calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
    _ ≤ Real.sqrt (B * p) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)

private theorem jv_int {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1)
    {Δ G : ℝ → ℝ} (hG : Integrable (fun y => G y ^ 2) ν) {d H B p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (hd : 0 ≤ d) (hH : 0 ≤ H) (hB : 0 ≤ B) (hdB : d ≤ B * p)
    (hGm : ∫ y, G y ^ 2 ∂ν ≤ 2 / p)
    (hΔ : ∀ y, |Δ y| ≤ 2 * d + G y * (124 * Real.sqrt B * Real.sqrt p *
      (Real.sqrt d + Real.sqrt H))) :
    ∫ y, Δ y ^ 2 ∂ν ≤ 125000 * B * (d + H) := by
  set M := 124 * Real.sqrt B * Real.sqrt p * (Real.sqrt d + Real.sqrt H) with hM
  set c := 2 * 124 ^ 2 * 2 * B * p * (d + H) with hc
  have hM2 : M ^ 2 ≤ 124 ^ 2 * B * p * (2 * (d + H)) := by
    have e : M ^ 2 = 124 ^ 2 * (Real.sqrt B ^ 2 * Real.sqrt p ^ 2) *
        (Real.sqrt d + Real.sqrt H) ^ 2 := by rw [hM]; ring
    rw [e, Real.sq_sqrt hB, Real.sq_sqrt hp.le]
    have h1 : (Real.sqrt d + Real.sqrt H) ^ 2 ≤ 2 * (d + H) := by
      have := sq_nonneg (Real.sqrt d - Real.sqrt H)
      have hd' := Real.sq_sqrt hd
      have hH' := Real.sq_sqrt hH
      nlinarith
    have : 0 ≤ 124 ^ 2 * (B * p) := by positivity
    nlinarith
  have hpt : ∀ y, Δ y ^ 2 ≤ 8 * d ^ 2 + c * G y ^ 2 := fun y => by
    have h1 : Δ y ^ 2 ≤ (2 * d + G y * M) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔ y) 2
    have h2 : (2 * d + G y * M) ^ 2 ≤ 8 * d ^ 2 + 2 * G y ^ 2 * M ^ 2 := by
      nlinarith [sq_nonneg (2 * d - G y * M)]
    have h3 : 2 * G y ^ 2 * M ^ 2 ≤ c * G y ^ 2 := by
      rw [hc]
      have := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ 2 * G y ^ 2)
      nlinarith
    linarith
  have hint : Integrable (fun y => 8 * d ^ 2 + c * G y ^ 2) ν :=
    (integrable_const _).add (hG.const_mul c)
  have hc0 : 0 ≤ c := by positivity
  calc ∫ y, Δ y ^ 2 ∂ν ≤ ∫ y, (8 * d ^ 2 + c * G y ^ 2) ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = ν.real Set.univ * (8 * d ^ 2) + c * ∫ y, G y ^ 2 ∂ν := by
        rw [integral_add (integrable_const _) (hG.const_mul c), integral_const, integral_const_mul,
          smul_eq_mul]
    _ ≤ 1 * (8 * d ^ 2) + c * (2 / p) := by
        gcongr
    _ ≤ 125000 * B * (d + H) := by
        have e : c * (2 / p) = 8 * 124 ^ 2 * B * (d + H) := by rw [hc]; field_simp; ring
        rw [e]
        have hd2 : d ^ 2 ≤ B * d := by
          have : d ≤ B := hdB.trans (by nlinarith)
          nlinarith
        nlinarith

private theorem jv_dec_entries {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) :
    (∀ a c, ¬(a = b ∧ c = b) → redheffer S b z a c = S a c) ∧ ‖redheffer S b z b b‖ = 1 := by
  have h0 : cAp S b = 0 := by rw [cAp, hbb]; norm_num
  have hz' : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  refine ⟨fun a c hac => ?_, ?_⟩
  · by_cases ha : a = b
    · subst ha
      have hc : c ≠ a := fun h => hac ⟨rfl, h⟩
      have := (jv_cAp_zero hS h0 hc).1
      simp [redheffer, hc, this]
    · have hab := (jv_cAp_zero hS h0 ha).2
      by_cases hc : c = b
      · subst hc
        simp [redheffer, ha, hab]
      · simp [redheffer, ha, hc, hab]
  · have e : redheffer S b z b b = -conj z := by
      simp only [redheffer, ite_true]
      rw [div_eq_iff hd]
      linear_combination (-S b b) * hz'
    rw [e, norm_neg, Complex.norm_conj, hz]

private theorem jv_dec_prod {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (a c l : κ) :
    redheffer S b z a l * conj (redheffer S b z c l) = S a l * conj (S c l) := by
  obtain ⟨he, hn⟩ := jv_dec_entries hS hbb hz hd
  have h0 : cAp S b = 0 := by rw [cAp, hbb]; norm_num
  by_cases hl : l = b
  · subst hl
    by_cases ha : a = l
    · subst ha
      by_cases hc : c = a
      · subst hc
        rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, hn, hbb]
      · have h1 := (jv_cAp_zero hS h0 hc).2
        rw [he c a fun h => hc h.1, h1]
        simp
    · have h1 := (jv_cAp_zero hS h0 ha).2
      rw [he a l fun h => ha h.1, h1]
      simp
  · rw [he a l fun h => hl h.2, he c l fun h => hl h.2]

private theorem jv_dec_Y {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F) (a c : κ) :
    vecY (redheffer S b z) X a c = vecY S X a c := by
  simp only [vecY, jv_dec_prod hS hbb hz hd]

private theorem jv_dec_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (a : κ) :
    cAp (redheffer S b z) a = cAp S a := by
  obtain ⟨he, hn⟩ := jv_dec_entries hS hbb hz hd
  by_cases ha : a = b
  · subst ha; rw [cAp, cAp, hn, hbb]
  · rw [cAp, cAp, he a a fun h => ha h.1]

private theorem jv_dec_cH {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (a c : κ) :
    cH (redheffer S b z) a c = cH S a c := by
  obtain ⟨he, hn⟩ := jv_dec_entries hS hbb hz hd
  have hW : ‖redheffer S b z a c‖ = ‖S a c‖ := by
    by_cases h : a = b ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h; rw [hn, hbb]
    · rw [he a c h]
  simp only [cH, cU, hW, jv_dec_cAp hS hbb hz hd]

private theorem jv_dec_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F) :
    ∑ a, cRowE (redheffer S b z) X a = ∑ a, cRowE S X a := by
  simp only [cRowE, vecYsq, jv_dec_Y hS hbb hz hd]

private theorem jv_dec_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F)
    (θ : κ → ℝ) {𝒜 : Finset κ} (hb𝒜 : b ∈ 𝒜) :
    scoreV0 (𝒜.erase b) (redheffer S b z) X θ = scoreV0 𝒜 S X θ := by
  have h0 : cAp S b = 0 := by rw [cAp, hbb]; norm_num
  rw [scoreV0, scoreV0, ← Finset.add_sum_erase _ _ hb𝒜, h0, div_zero, zero_add]
  simp only [vecD, jv_dec_Y hS hbb hz hd, jv_dec_cAp hS hbb hz hd]

private theorem jv_dec_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F)
    (θ : κ → ℝ) {𝒜 : Finset κ} (hb𝒜 : b ∈ 𝒜) :
    scoreV1and (𝒜.erase b) (redheffer S b z) X θ = scoreV1and 𝒜 S X θ := by
  have h0 : cAp S b = 0 := by rw [cAp, hbb]; norm_num
  rw [scoreV1and, scoreV1and, jv_off_erase hb𝒜]
  simp only [jv_cH_zero_left S h0, jv_cH_zero_right S _ h0, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, vecYsq, jv_dec_Y hS hbb hz hd, jv_dec_cH hS hbb hz hd]

private theorem jv_shift_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (v : F) :
    ∑ a, cRowE S (fun l => X l - v) a = ∑ a, cRowE S X a := by
  simp only [cRowE, vecYsq, jv_vecY_shift hS X v]

private theorem jv_shift_cRowE {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (v : F) (a : κ) : cRowE S (fun l => X l - v) a = cRowE S X a := by
  simp only [cRowE, vecYsq, jv_vecY_shift hS X v]

private theorem jv_shift_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ)
    (X : κ → F) (θ : κ → ℝ) (v : F) :
    scoreV0 𝒜 S (fun l => X l - v) θ = scoreV0 𝒜 S X θ := by
  simp only [scoreV0, vecD, jv_vecY_shift hS X v]

private theorem jv_shift_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ)
    (X : κ → F) (θ : κ → ℝ) (v : F) :
    scoreV1and 𝒜 S (fun l => X l - v) θ = scoreV1and 𝒜 S X θ := by
  simp only [scoreV1and, vecYsq, jv_vecY_shift hS X v]

private theorem jv_closePhase_inj {β : ℝ} (hβ : β ≠ 0) : Function.Injective (closePhase β) := by
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := fun y h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, Complex.zero_im] at this
    apply hβ
    linarith
  intro y y' h
  simp only [closePhase] at h
  rw [div_eq_div_iff (hne y) (hne y')] at h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im] at him
  have : β * (y' - y) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hβ
  · linarith

private theorem jv_bad_null {ν : Measure ℝ} (hac : ν ≪ volume) {β : ℝ} (hβ : β ≠ 0) (s : ℂ) :
    ∀ᵐ y ∂ν, 1 - closePhase β y * s ≠ 0 := by
  rw [ae_iff]
  refine hac ?_
  have hsub : {y : ℝ | ¬(1 - closePhase β y * s ≠ 0)}.Subsingleton := by
    intro y hy y' hy'
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hy hy'
    have hs : s ≠ 0 := by rintro rfl; simp at hy
    apply jv_closePhase_inj hβ
    have : closePhase β y * s = closePhase β y' * s := by linear_combination hy' - hy
    exact mul_right_cancel₀ hs this
  exact hsub.countable.measure_zero volume

private theorem jv_sumH {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) :
    ∑ b, ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) ≤
      ∑ a, cRowE S X a := by
  rw [← jv_off_comm Finset.univ (fun a b => ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a))]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul, ← jv_cAp_row hS]
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact jv_cRowE_nonneg S X a
  · rw [mul_div_cancel₀ _ h.ne']

private theorem jv_abstract {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (𝒜 : Finset κ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν.real Set.univ ≤ 1) (hac : ν ≪ volume) {β : ℝ} (hβ : 0 < β)
    (hmom : ∀ s : ℂ, ‖s‖ < 1 →
      ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s)
    (V : Finset κ → Matrix κ κ ℂ → (κ → F) → ℝ)
    (hinv : ∀ 𝒜' S', S' ∈ unitaryGroup κ ℂ → ∀ v : F, V 𝒜' S' (fun l => X l - v) = V 𝒜' S' X)
    (hjump : ∀ b ∈ 𝒜, ‖S b b‖ < 1 → ∀ z : ℂ, ‖z‖ = 1 →
      |V (𝒜.erase b) (redheffer S b z) (fun l => X l - X b) - V 𝒜 S (fun l => X l - X b)| ≤
        2 * cRowE S X b + ‖closeGamma (S b b) z‖ * (124 * Real.sqrt B * Real.sqrt (cAp S b) *
          (Real.sqrt (cRowE S X b) + Real.sqrt
            (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a)))))
    (hdec : ∀ b ∈ 𝒜, ‖S b b‖ = 1 → ∀ z : ℂ, ‖z‖ = 1 → 1 - z * S b b ≠ 0 →
      V (𝒜.erase b) (redheffer S b z) X = V 𝒜 S X) :
    frSqRate 𝒜 ν β (fun 𝒜' S' => V 𝒜' S' X) S ≤ 250000 * B * ∑ a, cRowE S X a := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a₀⟩⟩
  · simp [frSqRate, Finset.eq_empty_of_isEmpty 𝒜]
  have hB0 : 0 ≤ B := by have := hB a₀ a₀; rw [sub_self, norm_zero] at this; linarith
  set Hs : κ → ℝ := fun b => ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a)
    with hHs
  have hstep : ∀ b ∈ 𝒜, ∫ y, (V (𝒜.erase b) (redheffer S b (closePhase β y)) X - V 𝒜 S X) ^ 2 ∂ν
      ≤ 125000 * B * (cRowE S X b + Hs b) := by
    intro b hb𝒜
    have hle : ‖S b b‖ ≤ 1 := by
      have := jv_cAp_nonneg hS b
      rw [cAp] at this
      nlinarith [norm_nonneg (S b b)]
    rcases hle.lt_or_eq with hb | hb
    · have hp : 0 < cAp S b := by
        have h0 : 0 ≤ ‖S b b‖ := norm_nonneg _
        rw [cAp]; nlinarith
      refine jv_int hν (jv_gamma_int hb hβ) hp (jv_cAp_le_one S b) (jv_cRowE_nonneg S X b)
        (jv_H_nonneg hS X b) hB0 (jv_cRowE_le hS hB b) (hmom (S b b) hb) fun y => ?_
      have hz := norm_closePhase hβ y
      have hS' := jv_closed_unitary hS hb hz
      rw [← hinv _ _ hS' (X b), ← hinv _ _ hS (X b)]
      exact hjump b hb𝒜 hb _ hz
    · have h0 : ∫ y, (V (𝒜.erase b) (redheffer S b (closePhase β y)) X - V 𝒜 S X) ^ 2 ∂ν = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [jv_bad_null hac hβ.ne' (S b b)] with y hy
        rw [hdec b hb𝒜 hb _ (norm_closePhase hβ y) hy]
        simp
      rw [h0]
      have := jv_H_nonneg hS X b
      have := jv_cRowE_nonneg S X b
      positivity
  have hsum : ∑ b ∈ 𝒜, (cRowE S X b + Hs b) ≤ 2 * ∑ a, cRowE S X a := by
    calc ∑ b ∈ 𝒜, (cRowE S X b + Hs b) ≤ ∑ b, (cRowE S X b + Hs b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
            add_nonneg (jv_cRowE_nonneg S X b) (jv_H_nonneg hS X b)
      _ = (∑ b, cRowE S X b) + ∑ b, Hs b := Finset.sum_add_distrib
      _ ≤ (∑ b, cRowE S X b) + ∑ a, cRowE S X a := by
          have := jv_sumH hS X
          linarith
      _ = _ := by ring
  calc frSqRate 𝒜 ν β (fun 𝒜' S' => V 𝒜' S' X) S
      ≤ ∑ b ∈ 𝒜, 125000 * B * (cRowE S X b + Hs b) := Finset.sum_le_sum hstep
    _ = 125000 * B * ∑ b ∈ 𝒜, (cRowE S X b + Hs b) := by rw [Finset.mul_sum]
    _ ≤ 125000 * B * (2 * ∑ a, cRowE S X a) := by gcongr
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] [InnerProductSpace ℝ F] in
private theorem jv_shift_B {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (v : F) :
    ∀ l a, ‖(fun l => X l - v) l - (fun l => X l - v) a‖ ^ 2 ≤ B := fun l a => by
  simp only [sub_sub_sub_cancel_right]; exact hB l a

private theorem jv_shift_H {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (v : F)
    (b : κ) :
    ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S (fun l => X l - v) a / cAp S a) =
      ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) := by
  simp only [jv_shift_cRowE hS X v]

private theorem jv_rate_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (𝒜 : Finset κ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1) (hac : ν ≪ volume) {β : ℝ} (hβ : 0 < β)
    (hmom : ∀ s : ℂ, ‖s‖ < 1 →
      ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s) :
    frSqRate 𝒜 ν β (fun _ S' => ∑ a, cRowE S' X a) S ≤ 250000 * B * ∑ a, cRowE S X a := by
  refine jv_abstract hS hB 𝒜 hν hac hβ hmom (fun _ S' X => ∑ a, cRowE S' X a)
    (fun _ S' hS' v => jv_shift_dg hS' X v) ?_
    (fun b _ hbb z hz hd => jv_dec_dg hS hbb hz hd X)
  intro b _ hb z hz
  have hB0 : 0 ≤ B := by have := hB b b; rw [sub_self, norm_zero] at this; linarith
  have h := jv_dg_jump hS hsym (fun l => X l - X b) (sub_self (X b)) hb hz
  rw [jv_shift_cRowE hS X (X b) b] at h
  refine h.trans ?_
  have hd1 := jv_le_sqrt (jv_cRowE_nonneg S X b) hB0 (jv_cRowE_le hS hB b)
  have hγ := norm_nonneg (closeGamma (S b b) z)
  have hH := Real.sqrt_nonneg (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a))
  have hsB := Real.sqrt_nonneg B
  have hsp := Real.sqrt_nonneg (cAp S b)
  have m1 := mul_le_mul_of_nonneg_left hd1 hγ
  have m2 : 0 ≤ ‖closeGamma (S b b) z‖ * (Real.sqrt B * Real.sqrt (cAp S b) *
      Real.sqrt (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a))) := by
    positivity
  have m3 : 0 ≤ ‖closeGamma (S b b) z‖ * (Real.sqrt B * Real.sqrt (cAp S b) *
      Real.sqrt (cRowE S X b)) := by positivity
  have hd0 := jv_cRowE_nonneg S X b
  nlinarith

private theorem jv_rate_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1) (hac : ν ≪ volume) {β : ℝ} (hβ : 0 < β)
    (hmom : ∀ s : ℂ, ‖s‖ < 1 →
      ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s) :
    frSqRate 𝒜 ν β (fun 𝒜' S' => scoreV0 𝒜' S' X θ) S ≤ 250000 * B * ∑ a, cRowE S X a := by
  refine jv_abstract hS hB 𝒜 hν hac hβ hmom (fun 𝒜' S' X => scoreV0 𝒜' S' X θ)
    (fun 𝒜' S' hS' v => jv_shift_V0 hS' 𝒜' X θ v) ?_
    (fun b hb𝒜 hbb z hz hd => jv_dec_V0 hS hbb hz hd X θ hb𝒜)
  intro b hb𝒜 hb z hz
  have hB0 : 0 ≤ B := by have := hB b b; rw [sub_self, norm_zero] at this; linarith
  have h := jv_V0_jump hS hsym (jv_shift_B hB (X b)) hθ hb𝒜 (sub_self (X b)) hb hz
  rw [jv_shift_cRowE hS X (X b) b, jv_shift_H hS X (X b) b] at h
  refine h.trans ?_
  have hγ := norm_nonneg (closeGamma (S b b) z)
  have hH := Real.sqrt_nonneg (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a))
  have hsB := Real.sqrt_nonneg B
  have hsp := Real.sqrt_nonneg (cAp S b)
  have hsd := Real.sqrt_nonneg (cRowE S X b)
  have m2 : 0 ≤ ‖closeGamma (S b b) z‖ * (Real.sqrt B * (Real.sqrt (cAp S b) *
      Real.sqrt (∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a)))) := by
    positivity
  have m3 : 0 ≤ ‖closeGamma (S b b) z‖ * (Real.sqrt B * (Real.sqrt (cAp S b) *
      Real.sqrt (cRowE S X b))) := by positivity
  have hd0 := jv_cRowE_nonneg S X b
  nlinarith

private theorem jv_rate_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ 1) (hac : ν ≪ volume) {β : ℝ} (hβ : 0 < β)
    (hmom : ∀ s : ℂ, ‖s‖ < 1 →
      ∫ y, ‖closeGamma s (closePhase β y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s) :
    frSqRate 𝒜 ν β (fun 𝒜' S' => scoreV1and 𝒜' S' X θ) S ≤ 250000 * B * ∑ a, cRowE S X a := by
  refine jv_abstract hS hB 𝒜 hν hac hβ hmom (fun 𝒜' S' X => scoreV1and 𝒜' S' X θ)
    (fun 𝒜' S' hS' v => jv_shift_V1 hS' 𝒜' X θ v) ?_
    (fun b hb𝒜 hbb z hz hd => jv_dec_V1 hS hbb hz hd X θ hb𝒜)
  intro b hb𝒜 hb z hz
  have hB0 : 0 ≤ B := by have := hB b b; rw [sub_self, norm_zero] at this; linarith
  have h := jv_V1_jump hS hsym (jv_shift_B hB (X b)) hθ hb𝒜 (sub_self (X b)) hb hz
  rw [jv_shift_cRowE hS X (X b) b, jv_shift_H hS X (X b) b] at h
  refine h.trans ?_
  set γ := ‖closeGamma (S b b) z‖
  set H := ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a)
  set d := cRowE S X b
  set p := cAp S b
  have hγ : 0 ≤ γ := norm_nonneg _
  have hp : 0 < p := by
    have h0 : 0 ≤ ‖S b b‖ := norm_nonneg _
    simp only [p, cAp]; nlinarith
  have hγp : γ * p ≤ 2 := jv_gamma_ap hb hz
  have hd0 : 0 ≤ d := jv_cRowE_nonneg S X b
  have hH0 : 0 ≤ H := jv_H_nonneg hS X b
  have hd1 := jv_le_sqrt hd0 hB0 (jv_cRowE_le hS hB b)
  have hH1 := jv_le_sqrt hH0 hB0 (jv_H_le hS hB b)
  set a := Real.sqrt B * Real.sqrt p * Real.sqrt d
  set h := Real.sqrt B * Real.sqrt p * Real.sqrt H
  have ha0 : 0 ≤ a := by positivity
  have hh0 : 0 ≤ h := by positivity
  have k1 : γ * H ≤ γ * h := mul_le_mul_of_nonneg_left hH1 hγ
  have k2 : γ ^ 2 * (p * d) ≤ 2 * (γ * a) := by
    calc γ ^ 2 * (p * d) = (γ * p) * (γ * d) := by ring
      _ ≤ 2 * (γ * d) := mul_le_mul_of_nonneg_right hγp (by positivity)
      _ ≤ 2 * (γ * a) := by gcongr
  have e1 : γ * (64 * H + 8 * Real.sqrt B * (Real.sqrt p * Real.sqrt d)) =
      64 * (γ * H) + 8 * (γ * a) := by simp only [a]; ring
  have e2 : γ * (124 * Real.sqrt B * Real.sqrt p * (Real.sqrt d + Real.sqrt H)) =
      124 * (γ * a) + 124 * (γ * h) := by simp only [a, h]; ring
  rw [e1, e2]
  have : 0 ≤ γ * a := mul_nonneg hγ ha0
  have : 0 ≤ γ * h := mul_nonneg hγ hh0
  nlinarith

open Filter

private theorem jv_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

private theorem jv_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := jv_continuous_chordVec N
  refine Continuous.smul (M := ℝ) (X := EuclideanSpace ℝ (Fin 5)) ?_ ?_
  · exact continuous_const.div (by fun_prop) (fun x => by positivity)
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    by_cases h : (k : ℕ) < 4
    · simp only [h, ↓reduceDIte]
      have : Continuous fun x : ℝ × ℝ => WithLp.ofLp (R⁻¹ • (siteVec N i - chordVec N x)) :=
        (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
      exact continuous_const.mul ((continuous_apply _).comp this)
    · simp only [h, ↓reduceDIte]
      fun_prop

open Filter ComplexConjugate
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_ae_sum (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (w : κ → ℝ) (s : Finset κ) :
    ((∑ l ∈ s, w l • u l : Lp E 2 μ) : α → E) =ᵐ[μ] fun x => ∑ l ∈ s, w l • φ x l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (w a • u a) (∑ l ∈ s, w l • u l), Lp.coeFn_smul (w a) (u a),
      hu a, ih] with x h1 h2 h3 h4
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]

private theorem jv_ae_vecY (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) (a c : κ) :
    ((vecY S u a c).1 : α → E) =ᵐ[μ] (fun x => (vecY S (φ x) a c).1) ∧
      ((vecY S u a c).2 : α → E) =ᵐ[μ] (fun x => (vecY S (φ x) a c).2) := by
  refine ⟨?_, jv_ae_sum u φ hu _ _⟩
  simp only [vecY]
  split_ifs with h
  · filter_upwards [Lp.coeFn_sub (∑ l, (S a l * conj (S c l)).re • u l) (u a),
      jv_ae_sum u φ hu (fun l => (S a l * conj (S c l)).re) Finset.univ, hu a] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  · filter_upwards [Lp.coeFn_sub (∑ l, (S a l * conj (S c l)).re • u l) 0,
      jv_ae_sum u φ hu (fun l => (S a l * conj (S c l)).re) Finset.univ,
      Lp.coeFn_zero E 2 μ] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rfl

private theorem jv_L2_sq (v : Lp E 2 μ) (ψ : α → E) (h : (v : α → E) =ᵐ[μ] ψ) :
    ‖v‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 ∂μ ∧ Integrable (fun x => ‖ψ x‖ ^ 2) μ := by
  have hI := L2.integrable_inner (𝕜 := ℝ) v v
  have he : (fun x => inner ℝ (v x) (v x)) =ᵐ[μ] fun x => ‖ψ x‖ ^ 2 := by
    filter_upwards [h] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  refine ⟨?_, hI.congr he⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae he]

private theorem jv_avg_vecYsq (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) (a c : κ) :
    vecYsq S u a c = ∫ x, vecYsq S (φ x) a c ∂μ ∧
      Integrable (fun x => vecYsq S (φ x) a c) μ := by
  obtain ⟨h1, h2⟩ := jv_ae_vecY u φ hu S a c
  obtain ⟨e1, i1⟩ := jv_L2_sq _ _ h1
  obtain ⟨e2, i2⟩ := jv_L2_sq _ _ h2
  refine ⟨?_, i1.add i2⟩
  rw [vecYsq, e1, e2, ← integral_add i1 i2]
  rfl

private theorem jv_avg_vecD (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) (a : κ) :
    ‖vecD S u a‖ ^ 2 = ∫ x, ‖vecD S (φ x) a‖ ^ 2 ∂μ ∧
      Integrable (fun x => ‖vecD S (φ x) a‖ ^ 2) μ :=
  jv_L2_sq _ _ (jv_ae_vecY u φ hu S a a).1

private theorem jv_avg_cRowE (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) (a : κ) :
    cRowE S u a = ∫ x, cRowE S (φ x) a ∂μ ∧ Integrable (fun x => cRowE S (φ x) a) μ := by
  refine ⟨?_, integrable_finsetSum _ fun c _ => (jv_avg_vecYsq u φ hu S a c).2⟩
  simp only [cRowE]
  rw [integral_finsetSum _ fun c _ => (jv_avg_vecYsq u φ hu S a c).2]
  exact Finset.sum_congr rfl fun c _ => (jv_avg_vecYsq u φ hu S a c).1

private theorem jv_avg_dg (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) :
    ∑ a, cRowE S u a = ∫ x, ∑ a, cRowE S (φ x) a ∂μ := by
  rw [integral_finsetSum _ fun a _ => (jv_avg_cRowE u φ hu S a).2]
  exact Finset.sum_congr rfl fun a _ => (jv_avg_cRowE u φ hu S a).1

private theorem jv_avg_V0 (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (𝒜 : Finset κ) (S : Matrix κ κ ℂ)
    (θ : κ → ℝ) : scoreV0 𝒜 S u θ = ∫ x, scoreV0 𝒜 S (φ x) θ ∂μ := by
  simp only [scoreV0]
  rw [integral_finsetSum _ fun a _ =>
    ((jv_avg_vecD u φ hu S a).2.const_mul (θ a)).div_const (cAp S a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_div, integral_const_mul, (jv_avg_vecD u φ hu S a).1]

private theorem jv_avg_V1 (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (𝒜 : Finset κ) (S : Matrix κ κ ℂ)
    (θ : κ → ℝ) : scoreV1and 𝒜 S u θ = ∫ x, scoreV1and 𝒜 S (φ x) θ ∂μ := by
  simp only [scoreV1and]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ =>
    (jv_avg_vecYsq u φ hu S a c).2.const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun c _ => (jv_avg_vecYsq u φ hu S a c).2.const_mul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, (jv_avg_vecYsq u φ hu S a c).1]

omit [Fintype κ] [DecidableEq κ] in
private theorem jv_avg_dist (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (l a : κ) :
    ‖u l - u a‖ ^ 2 = ∫ x, ‖φ x l - φ x a‖ ^ 2 ∂μ := by
  refine (jv_L2_sq _ _ ?_).1
  filter_upwards [Lp.coeFn_sub (u l) (u a), hu l, hu a] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]
end

/-! ### Kernels, martingales and averaged functionals -/

section
variable {N : ℕ} [NeZero N]

private theorem tm_chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem tm_chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem tm_kerP_per (n : ℕ) (z : ℝ × ℝ) (a b : ℝ) :
    kerP N n z (a + N, b) = kerP N n z (a, b) ∧ kerP N n z (a, b + N) = kerP N n z (a, b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [kerP, sphereLam, lamRaw, tm_chordVec_add_fst]
    · simp only [kerP, sphereLam, lamRaw, tm_chordVec_add_snd]
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a + N, b) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).1]
    · change ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b + N) =
        ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) z y * kerP N n y (a, b)
      congr 1; funext y; rw [(ih y).2]

private theorem tm_conv_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      g (r.1.1 - r.2) * kerP N n r.2 r.1.2 :=
  (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
    ((is_tm_kerP (N := N) n).1.comp (measurable_snd.prodMk measurable_fst.snd))

private theorem tm_gKer_density {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y : ℝ × ℝ) : TorusDensity N C₀ L (gKer N n g y) := by
  have hfin := is_tm_box_finite N
  cases n with
  | zero =>
    refine ⟨hg.meas.comp (measurable_const.sub measurable_id), fun x => hg.nonneg _,
      fun x => hg.le _, fun x => ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · show g (y - (x + ((N : ℝ), 0))) = g (y - x)
        have := (hg.periodic (y - (x + ((N : ℝ), 0)))).1
        rw [show y - (x + ((N : ℝ), 0)) + ((N : ℝ), 0) = y - x by
          ext <;> simp <;> ring] at this
        exact this.symm
      · show g (y - (x + (0, (N : ℝ)))) = g (y - x)
        have := (hg.periodic (y - (x + (0, (N : ℝ))))).2
        rw [show y - (x + (0, (N : ℝ))) + (0, (N : ℝ)) = y - x by
          ext <;> simp <;> ring] at this
        exact this.symm
    · exact is_tm_dens_flip hg y
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := is_tm_kerP (N := N) n
    have hC : ∀ z, 0 ≤ g (y - z) := fun z => hg.nonneg _
    have hB : ∀ z x, 0 ≤ g (y - z) * kerP N n z x ∧
        g (y - z) * kerP N n z x ≤ C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4) := fun z x =>
      ⟨mul_nonneg (hC z) (hkb z x).1,
        mul_le_mul (hg.le (y - z)) (hkb z x).2 (hkb z x).1
          (le_trans (hg.nonneg (y - z)) (hg.le (y - z)))⟩
    have hmeas : Measurable fun x => ∫ z in torusBox N, g (y - z) * kerP N n z x := by
      have hF : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (y - q.2) * kerP N n q.2 q.1 :=
        (hg.meas.comp (measurable_const.sub measurable_snd)).mul
          (hkm.comp (measurable_snd.prodMk measurable_fst))
      exact
        (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable
    have hintz : ∀ x, IntegrableOn (fun z => g (y - z) * kerP N n z x) (torusBox N) := fun x =>
      is_tm_integrableOn_box ((hg.meas.comp (measurable_const.sub measurable_id)).mul
        (hkm.comp (measurable_id.prodMk measurable_const)))
          (B := C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4))
        fun z => by rw [abs_of_nonneg (hB z x).1]; exact (hB z x).2
    refine ⟨hmeas,
      fun x => setIntegral_nonneg (is_tm_box_meas N) fun z _ => (hB z x).1, fun x => ?_,
      fun x => ?_, ?_⟩
    · show ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
      calc ∫ z in torusBox N, g (y - z) * kerP N n z x
          ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
            refine setIntegral_mono_on (hintz x) ?_ (is_tm_box_meas N) fun z _ =>
              mul_le_mul_of_nonneg_right (hg.le _) (hkb z x).1
            refine Integrable.const_mul ?_ _
            exact is_tm_integrableOn_box (hkm.comp (measurable_id.prodMk measurable_const))
              (B := sphereC N 1 ^ 2 * 4) fun z => by
                rw [abs_of_nonneg (hkb z x).1]; exact (hkb z x).2
        _ = C₀ / L ^ 2 := by rw [integral_const_mul, is_tm_kerP_left, mul_one]
    · refine ⟨?_, ?_⟩
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + ((N : ℝ), 0)) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tm_kerP_per (N := N) n z x.1 x.2).1
        have e : x + ((N : ℝ), 0) = (x.1 + N, x.2) := by ext <;> simp
        rw [e, this]
      · show ∫ z in torusBox N, g (y - z) * kerP N n z (x + (0, (N : ℝ))) =
          ∫ z in torusBox N, g (y - z) * kerP N n z x
        congr 1; funext z
        have := (tm_kerP_per (N := N) n z x.1 x.2).2
        have e : x + (0, (N : ℝ)) = (x.1, x.2 + N) := by ext <;> simp
        rw [e, this]
    · show ∫ x in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
      have hint : Integrable (Function.uncurry fun x z => g (y - z) * kerP N n z x)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact ((hg.meas.comp (measurable_const.sub measurable_snd)).mul
            (hkm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖g (y - r.2) * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (hB r.2 r.1).1]
          exact (hB r.2 r.1).2
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hk1, mul_one]
      exact is_tm_dens_flip hg y

private theorem tm_gKer_meas {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    exact ((tm_conv_meas hg n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

private theorem tm_gKer_bound {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (y x : ℝ × ℝ) : 0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 :=
  ⟨(tm_gKer_density hg n y).nonneg x, (tm_gKer_density hg n y).le x⟩

private theorem tm_gKer_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (n : ℕ)
    (x : ℝ × ℝ) : ∫ y in torusBox N, gKer N n g y x = 1 := by
  have hfin := is_tm_box_finite N
  cases n with
  | zero => exact is_tm_dens_shift hg x
  | succ n =>
    obtain ⟨hkm, hkb, hk1⟩ := is_tm_kerP (N := N) n
    change ∫ y in torusBox N, ∫ z in torusBox N, g (y - z) * kerP N n z x = 1
    have hint : Integrable (Function.uncurry fun y z => g (y - z) * kerP N n z x)
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
      refine Integrable.of_bound ?_ (C₀ / L ^ 2 * (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
      · exact ((tm_conv_meas hg n).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
      · change ‖g (r.1 - r.2) * kerP N n r.2 x‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg _) (hkb r.2 x).1)]
        exact mul_le_mul (hg.le (r.1 - r.2)) (hkb r.2 x).2 (hkb r.2 x).1
          (le_trans (hg.nonneg (r.1 - r.2)) (hg.le (r.1 - r.2)))
    rw [integral_integral_swap hint]
    simp only [integral_mul_const, is_tm_dens_shift hg, one_mul]
    exact is_tm_kerP_left n x

open Anderson2D.Clock ProbabilityTheory
variable {m n : ℕ}

private theorem tm_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

private theorem tm_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (tm_seed_meas (Nat.succ_le_of_lt h)))

private theorem tm_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    tm_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

private theorem tm_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ Finset.range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung ω j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY
      rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY ω j a = 0 := ite_eq_right h
      rw [hzero, zero_add]
      unfold clockY
      by_cases hc : clockCoin ω j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

private theorem tm_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => tm_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (tm_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (tm_coin_meas hij a (measurableSet_singleton true)).inter
    (tm_mem_rung_meas hij.le a).compl

private theorem tm_rung_meas {k j : ℕ} (hkj : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockRung ω k := by
  refine @measurable_to_countable' _ _ _ _ (clockPast (Fin 1) n m j) _ fun A => ?_
  have hinter : (fun ω : ClockSpace (Fin 1) n m => clockRung ω k) ⁻¹' {A} =
      ⋂ a, {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using tm_mem_rung_meas hkj a
  · simpa only [ha, iff_false, Set.compl_ofPred] using (tm_mem_rung_meas hkj a).compl

private theorem tm_obs_meas {P : Type*} [Countable P] [MeasurableSpace P]
    [MeasurableSingletonClass P] {F : P → Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hFm : ∀ p A, Measurable (F p A)) {ℓ : ClockSpace (Fin 1) n m → P} {k j : ℕ} (hkj : k ≤ j)
    (hℓ : Measurable[clockPast (Fin 1) n m j] ℓ) :
    Measurable[clockPast (Fin 1) n m j]
      fun ω : ClockSpace (Fin 1) n m => F (ℓ ω) (clockRung ω k) (clockY ω k) := by
  have hf : Measurable fun q : (P × Finset (Fin m)) × (Fin m → ℝ) => F q.1.1 q.1.2 q.2 :=
    measurable_from_prod_countable_right fun q => hFm q.1 q.2
  exact hf.comp ((hℓ.prodMk (tm_rung_meas hkj)).prodMk
    ((tm_y_meas k).mono (gridPast_mono hkj) le_rfl))

private theorem tm_ce_pattern {Ω : Type*} {𝓖 m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {P : Type*} [Fintype P] (ℓ : Ω → P)
    (hℓ : ∀ p, MeasurableSet[𝓖] {ω | ℓ ω = p}) (f : P → Ω → ℝ) (hf : ∀ p, Integrable (f p) μ)
    (hsel : Integrable (fun ω => f (ℓ ω) ω) μ) :
    ∀ᵐ ω ∂μ, ∀ p, ℓ ω = p → μ[fun ω => f (ℓ ω) ω | 𝓖] ω = μ[f p | 𝓖] ω := by
  rw [ae_all_iff]
  intro p
  set S : Set Ω := {ω | ℓ ω = p} with hS
  have e : S.indicator (fun ω => f (ℓ ω) ω) = S.indicator (f p) := by
    funext ω
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      have : ℓ ω = p := h
      rw [this]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have h1 := condExp_indicator (m := 𝓖) hsel (hℓ p)
  have h2 := condExp_indicator (m := 𝓖) (hf p) (hℓ p)
  rw [e] at h1
  filter_upwards [h1, h2] with ω h1 h2 hω
  have hω' : ω ∈ S := hω
  rw [Set.indicator_of_mem hω'] at h1 h2
  rw [← h1, h2]

private theorem tm_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have hi : Integrable f μ := hf.integrable one_le_two
  have hi2 : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have hia : Integrable (fun ω => |f ω|) μ := hi.abs
  set c := ∫ ω, |f ω| ∂μ with hc
  have h0 : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h1 : ∫ ω, (|f ω| - c) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - c ^ 2 := by
    have : ∀ ω, (|f ω| - c) ^ 2 = f ω ^ 2 - 2 * c * |f ω| + c ^ 2 := fun ω => by
      rw [sub_sq, sq_abs]; ring
    simp_rw [this]
    have i12 : Integrable (fun ω => f ω ^ 2 - 2 * c * |f ω|) μ := hi2.sub (hia.const_mul _)
    rw [integral_add i12 (integrable_const _), integral_sub hi2 (hia.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    rw [← hc]; ring
  have hc0 : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  apply Real.le_sqrt_of_sq_le
  linarith

private theorem tm_sq_sub_condExp_le {Ω : Type*} {mF m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : mF ≤ m0) {D : Ω → ℝ} (hD : MemLp D 2 μ) :
    ∫ ω, (D ω - μ[D | mF] ω) ^ 2 ∂μ ≤ ∫ ω, D ω ^ 2 ∂μ := by
  have hE : MemLp (μ[D | mF]) 2 μ := hD.condExp one_le_two
  have hint : Integrable (μ[D | mF] * D) μ := hE.integrable_mul hD
  have hcross : ∫ ω, (μ[D | mF] * D) ω ∂μ = ∫ ω, μ[D | mF] ω ^ 2 ∂μ := by
    rw [← integral_condExp hm]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hint
      (hD.integrable one_le_two)] with ω h
    rw [h, Pi.mul_apply, sq]
  have hexp : ∀ ω, (D ω - μ[D | mF] ω) ^ 2 =
      D ω ^ 2 - 2 * (μ[D | mF] * D) ω + μ[D | mF] ω ^ 2 := fun ω => by
    simp only [Pi.mul_apply]
    ring
  have i1 : Integrable (fun ω => D ω ^ 2) μ := hD.integrable_sq
  have i2 : Integrable (fun ω => 2 * (μ[D | mF] * D) ω) μ := hint.const_mul 2
  have i3 : Integrable (fun ω => μ[D | mF] ω ^ 2) μ := hE.integrable_sq
  have i12 : Integrable (fun ω => D ω ^ 2 - 2 * (μ[D | mF] * D) ω) μ := i1.sub i2
  have h0 : 0 ≤ ∫ ω, μ[D | mF] ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_add i12 i3,
    integral_sub i1 i2, integral_const_mul, hcross]
  linarith

private theorem tm_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    simp only [clockTime, Nat.zero_le, dite_eq_left]; exact g.time_zero
  rw [← h0]; exact is_tm_time_mono g (Nat.zero_le k)

private theorem tm_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, clockStep g k = clockTime g b - clockTime g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, clockStep]; ring

private theorem tm_gen_meas (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hF : ∀ A, Measurable (F A))
    (A : Finset (Fin m)) :
    Measurable fun y => clockGen (fun _ : Fin m => ν) (fun A y _ => F A y) A y 0 := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have h : Measurable fun q : (Fin m → ℝ) × ℝ =>
      F (insert a A) (Function.update q.1 a q.2) - F A q.1 :=
    ((hF _).comp measurable_update').sub ((hF A).comp measurable_fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem tm_mart_L1 (g : GridNodes n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (F : ℕ → P → Finset (Fin m) → (Fin m → ℝ) → ℝ) {Fb : ℝ} (hFb0 : 0 ≤ Fb)
    (hFm : ∀ k p A, Measurable (F k p A)) (hFb : ∀ k p A y, |F k p A y| ≤ Fb)
    (ℓ : ℕ → ClockSpace (Fin 1) n m → P)
    (hℓ : ∀ k p, MeasurableSet[clockPast (Fin 1) n m k] {ω | ℓ k ω = p})
    (Γ : ℕ → ClockSpace (Fin 1) n m → ℝ) (hΓm : ∀ k, Measurable (Γ k)) {B : ℝ}
    (hΓb : ∀ k ω, |Γ k ω| ≤ B)
    (hΓ : ∀ k ω, clockSqRate (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k)
      (clockY ω k) 0 ≤ Γ k ω) (j : ℕ) :
    ∫ ω, |∑ k ∈ Finset.range j, (F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1)) -
        F k (ℓ k ω) (clockRung ω k) (clockY ω k) - clockStep g k *
          clockGen (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0)|
        ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) ≤
      Real.sqrt (∑ k ∈ Finset.range j, (clockStep g k *
        ∫ ω, Γ k ω ∂(clockMeasure (ι := Fin 1) g fun _ : Fin m => ν) +
          6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2)) +
        ∑ k ∈ Finset.range j, 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := by
  set μ := clockMeasure (ι := Fin 1) g fun _ : Fin m => ν with hμ
  -- the pieces
  set Jp : ℕ → P → ClockSpace (Fin 1) n m → ℝ :=
    fun k p => clockJump g (fun A y _ => F k p A y) k with hJp
  set J : ℕ → ClockSpace (Fin 1) n m → ℝ := fun k ω => Jp k (ℓ k ω) ω with hJ
  have hJω : ∀ k ω, J k ω = F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1)) -
      F k (ℓ k ω) (clockRung ω k) (clockY ω k) := fun k ω => rfl
  have hℓm : ∀ k j', k ≤ j' → Measurable[clockPast (Fin 1) n m j'] (ℓ k) := fun k j' hk =>
    @measurable_to_countable' _ _ _ _ (clockPast (Fin 1) n m j') _ fun p =>
      gridPast_mono hk _ (hℓ k p)
  have hJpm : ∀ k p, Measurable[clockPast (Fin 1) n m (k + 1)] (Jp k p) := fun k p =>
    (tm_obs_meas (F := F k) (hFm k) (ℓ := fun _ => p) le_rfl measurable_const).sub
      (tm_obs_meas (F := F k) (hFm k) (ℓ := fun _ => p) k.le_succ measurable_const)
  have hJm : ∀ k, Measurable[clockPast (Fin 1) n m (k + 1)] (J k) := fun k =>
    (tm_obs_meas (F := F k) (hFm k) (ℓ := ℓ k) le_rfl (hℓm k _ k.le_succ)).sub
      (tm_obs_meas (F := F k) (hFm k) (ℓ := ℓ k) k.le_succ (hℓm k _ k.le_succ))
  have hJb : ∀ k ω, |J k ω| ≤ 2 * Fb := fun k ω => by
    rw [hJω]
    calc _ ≤ |F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1))| +
          |F k (ℓ k ω) (clockRung ω k) (clockY ω k)| := abs_sub _ _
      _ ≤ Fb + Fb := add_le_add (hFb _ _ _ _) (hFb _ _ _ _)
      _ = 2 * Fb := by ring
  have hJpb : ∀ k p ω, |Jp k p ω| ≤ 2 * Fb := fun k p ω => by
    calc _ ≤ |F k p (clockRung ω (k + 1)) (clockY ω (k + 1))| +
          |F k p (clockRung ω k) (clockY ω k)| := abs_sub _ _
      _ ≤ Fb + Fb := add_le_add (hFb _ _ _ _) (hFb _ _ _ _)
      _ = 2 * Fb := by ring
  have hJm' : ∀ k, Measurable (J k) := fun k => (hJm k).mono (gridPast_le _) le_rfl
  have hJpm' : ∀ k p, Measurable (Jp k p) := fun k p => (hJpm k p).mono (gridPast_le _) le_rfl
  have hbd : ∀ {f : ClockSpace (Fin 1) n m → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ ω, |f ω| ≤ C) →
      Integrable f μ := fun {f} hf {C} hC => ⟨hf.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun ω =>
      (Real.norm_eq_abs _).le.trans (hC ω))⟩
  have hJi : ∀ k, Integrable (J k) μ := fun k => hbd (hJm' k) (hJb k)
  have hJpi : ∀ k p, Integrable (Jp k p) μ := fun k p => hbd (hJpm' k p) (hJpb k p)
  have hJ2i : ∀ k, Integrable (fun ω => J k ω ^ 2) μ := fun k =>
    hbd ((hJm' k).pow_const 2) (C := (2 * Fb) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hJb k ω) 2
  have hJp2i : ∀ k p, Integrable (fun ω => Jp k p ω ^ 2) μ := fun k p =>
    hbd ((hJpm' k p).pow_const 2) (C := (2 * Fb) ^ 2) fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hJpb k p ω) 2
  have hεk : ∀ k, 0 ≤ 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := fun k => by positivity
  have hh : ∀ k, 0 ≤ clockStep g k := fun k => is_tm_step_nonneg g k
  -- the conditional mean and second moment of one step
  have hmean : ∀ k, ∀ᵐ ω ∂μ, |μ[J k | clockPast (Fin 1) n m k] ω - clockStep g k *
      clockGen (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0| ≤
      3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := by
    intro k
    have hp : ∀ p, ∀ᵐ ω ∂μ, |μ[Jp k p | clockPast (Fin 1) n m k] ω - clockStep g k *
        clockGen (fun _ => ν) (fun A y _ => F k p A y) (clockRung ω k) (clockY ω k)
          (clockTime g (k + 1))| ≤ 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := fun p =>
      clock_step_mean (ι := Fin 1) g (fun _ : Fin m => ν) (F := fun A y _ => F k p A y)
        (Fb := Fb) (fun A _ => hFm k p A) (fun A y _ => hFb k p A y) k
    have hsel := tm_ce_pattern (μ := μ) (𝓖 := clockPast (Fin 1) n m k) (ℓ k) (hℓ k)
      (Jp k) (hJpi k) (hJi k)
    filter_upwards [ae_all_iff.2 hp, hsel] with ω h1 h2
    have h3 := h1 (ℓ k ω)
    rw [h2 (ℓ k ω) rfl]
    exact h3
  have hsq : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω => J k ω ^ 2 | clockPast (Fin 1) n m k] ω ≤
      clockStep g k * Γ k ω + 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2 := by
    intro k
    have hp : ∀ p, ∀ᵐ ω ∂μ, |μ[fun ω => Jp k p ω ^ 2 | clockPast (Fin 1) n m k] ω -
        clockStep g k * clockSqRate (fun _ => ν) (fun A y _ => F k p A y) (clockRung ω k)
          (clockY ω k) (clockTime g (k + 1))| ≤ 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2 :=
      fun p => clock_step_sq (ι := Fin 1) g (fun _ : Fin m => ν) (F := fun A y _ => F k p A y)
        (Fb := Fb) (fun A _ => hFm k p A) (fun A y _ => hFb k p A y) k
    have hsel := tm_ce_pattern (μ := μ) (𝓖 := clockPast (Fin 1) n m k) (ℓ k) (hℓ k)
      (fun p ω => Jp k p ω ^ 2) (hJp2i k) (hJ2i k)
    filter_upwards [ae_all_iff.2 hp, hsel] with ω h1 h2
    have h3 := (abs_le.1 (h1 (ℓ k ω))).2
    have h5 := mul_le_mul_of_nonneg_left (hΓ k ω) (hh k)
    have h2' := h2 (ℓ k ω) rfl
    have e1 : clockSqRate (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k)
        (clockY ω k) (clockTime g (k + 1)) = clockSqRate (fun _ => ν)
        (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0 := rfl
    rw [e1] at h3
    calc μ[fun ω => J k ω ^ 2 | clockPast (Fin 1) n m k] ω
        = μ[fun ω' => Jp k (ℓ k ω) ω' ^ 2 | clockPast (Fin 1) n m k] ω := h2'
      _ ≤ _ := by linarith
  -- the martingale part
  set Z : ℕ → ClockSpace (Fin 1) n m → ℝ :=
    fun k ω => J k ω - μ[J k | clockPast (Fin 1) n m k] ω with hZ
  set S : ℕ → ClockSpace (Fin 1) n m → ℝ := fun i => ∑ k ∈ Finset.range i, Z k with hS
  have hJL2 : ∀ k, MemLp (J k) 2 μ := fun k =>
    MemLp.of_bound (hJm' k).aestronglyMeasurable (2 * Fb)
      (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hJb k ω))
  have hZL2 : ∀ k, MemLp (Z k) 2 μ := fun k => (hJL2 k).sub ((hJL2 k).condExp one_le_two)
  have hZi : ∀ k, Integrable (Z k) μ := fun k => (hZL2 k).integrable one_le_two
  have hZm : ∀ k, Measurable[clockPast (Fin 1) n m (k + 1)] (Z k) := fun k =>
    (hJm k).sub ((stronglyMeasurable_condExp (m := clockPast (Fin 1) n m k)
      (μ := μ) (f := J k)).measurable.mono (gridPast_mono k.le_succ) le_rfl)
  have hZce : ∀ k, μ[Z k | clockPast (Fin 1) n m k] =ᵐ[μ] 0 := fun k => by
    have h1 : μ[J k - μ[J k | clockPast (Fin 1) n m k] | clockPast (Fin 1) n m k] =ᵐ[μ]
        μ[J k | clockPast (Fin 1) n m k] - μ[μ[J k | clockPast (Fin 1) n m k] |
          clockPast (Fin 1) n m k] :=
      condExp_sub (m := clockPast (Fin 1) n m k) (μ := μ) (hJi k)
        (integrable_condExp (m := clockPast (Fin 1) n m k) (f := J k))
    have h2 : μ[μ[J k | clockPast (Fin 1) n m k] | clockPast (Fin 1) n m k] =
        μ[J k | clockPast (Fin 1) n m k] :=
      condExp_of_stronglyMeasurable (gridPast_le k) stronglyMeasurable_condExp integrable_condExp
    refine h1.trans ?_
    rw [h2, sub_self]
  have hSL2 : ∀ i, MemLp (S i) 2 μ := fun i => memLp_finsetSum' _ fun k _ => hZL2 k
  have hSm : ∀ i, Measurable[clockPast (Fin 1) n m i] (S i) := fun i => by
    let := clockPast (Fin 1) n m i
    have : S i = fun ω => ∑ k ∈ Finset.range i, Z k ω := by
      funext ω; simp [hS, Finset.sum_apply]
    rw [this]
    refine Finset.measurable_sum _ fun k hk => ?_
    exact (hZm k).mono (gridPast_mono (Finset.mem_range.1 hk)) le_rfl
  have hM : Martingale S (clockFilt (Fin 1) n m) μ := by
    refine martingale_nat (fun i => (hSm i).stronglyMeasurable)
      (fun i => (hSL2 i).integrable one_le_two)
      fun i => ?_
    have hsucc : S (i + 1) = S i + Z i := by
      simp only [hS, Finset.sum_range_succ]
    have hadd := condExp_add ((hSL2 i).integrable one_le_two) (hZi i)
      (clockPast (Fin 1) n m i) (μ := μ)
    have hSi : μ[S i | clockPast (Fin 1) n m i] = S i :=
      condExp_of_stronglyMeasurable (gridPast_le i) (hSm i).stronglyMeasurable
        ((hSL2 i).integrable one_le_two)
    rw [hsucc]
    show S i =ᵐ[μ] μ[S i + Z i | clockPast (Fin 1) n m i]
    filter_upwards [hadd, hZce i] with ω h1 h2
    rw [h1]
    simp only [Pi.add_apply, Pi.zero_apply] at h2 ⊢
    rw [h2, add_zero]
    exact (congrFun hSi ω).symm
  -- the remainder
  set G : ℕ → ClockSpace (Fin 1) n m → ℝ := fun k ω =>
    clockGen (fun _ : Fin m => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0
    with hG
  have hGm : ∀ k, Measurable (G k) := fun k => by
    have := tm_obs_meas (n := n) (m := m) (F := fun p A y =>
      clockGen (fun _ : Fin m => ν) (fun A y _ => F k p A y) A y 0)
      (fun p A => tm_gen_meas ν (fun A' => hFm k p A') A) (ℓ := ℓ k) (k := k) (j := k) le_rfl
      (hℓm k k le_rfl)
    exact this.mono (gridPast_le k) le_rfl
  set R : ℕ → ClockSpace (Fin 1) n m → ℝ :=
    fun k ω => μ[J k | clockPast (Fin 1) n m k] ω - clockStep g k * G k ω with hR
  have hRm : ∀ k, Measurable (R k) := fun k =>
    ((stronglyMeasurable_condExp (m := clockPast (Fin 1) n m k) (μ := μ) (f := J k)).measurable.mono
      (gridPast_le k) le_rfl).sub (measurable_const.mul (hGm k))
  have hRb : ∀ k, ∀ᵐ ω ∂μ, |R k ω| ≤ 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := fun k => by
    filter_upwards [hmean k] with ω h
    exact h
  have hRi : ∀ k, Integrable (R k) μ := fun k =>
    Integrable.of_bound (hRm k).aestronglyMeasurable _ (by
      filter_upwards [hRb k] with ω h
      exact (Real.norm_eq_abs _).le.trans h)
  have hsum : ∀ ω, ∑ k ∈ Finset.range j, (F k (ℓ k ω) (clockRung ω (k + 1)) (clockY ω (k + 1)) -
        F k (ℓ k ω) (clockRung ω k) (clockY ω k) - clockStep g k *
          clockGen (fun _ => ν) (fun A y _ => F k (ℓ k ω) A y) (clockRung ω k) (clockY ω k) 0) =
      S j ω + ∑ k ∈ Finset.range j, R k ω := fun ω => by
    simp only [hS, Finset.sum_apply, hZ, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hJω]
    ring
  have hSj : MemLp (S j) 2 μ := hSL2 j
  have hRsum : Integrable (fun ω => ∑ k ∈ Finset.range j, R k ω) μ :=
    integrable_finsetSum _ fun k _ => hRi k
  have step1 : ∫ ω, |S j ω + ∑ k ∈ Finset.range j, R k ω| ∂μ ≤
      ∫ ω, |S j ω| ∂μ + ∑ k ∈ Finset.range j, ∫ ω, |R k ω| ∂μ := by
    have hi1 : Integrable (fun ω => |S j ω|) μ := (hSj.integrable one_le_two).abs
    have hi2 : Integrable (fun ω => ∑ k ∈ Finset.range j, |R k ω|) μ :=
      integrable_finsetSum _ fun k _ => (hRi k).abs
    rw [← integral_finsetSum _ fun k _ => (hRi k).abs, ← integral_add hi1 hi2]
    refine integral_mono ((((hSj.integrable one_le_two)).add hRsum).abs) (hi1.add hi2) fun ω => ?_
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have step2 : ∑ k ∈ Finset.range j, ∫ ω, |R k ω| ∂μ ≤
      ∑ k ∈ Finset.range j, 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc ∫ ω, |R k ω| ∂μ ≤ ∫ _ω, 3 * (m : ℝ) ^ 2 * Fb * clockStep g k ^ 2 ∂μ :=
          integral_mono_ae (hRi k).abs (integrable_const _) (hRb k)
      _ = _ := by simp
  have step3 : ∫ ω, |S j ω| ∂μ ≤ Real.sqrt (∑ k ∈ Finset.range j, (clockStep g k *
        ∫ ω, Γ k ω ∂μ + 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2)) := by
    refine (tm_abs_le_sqrt hSj).trans (Real.sqrt_le_sqrt ?_)
    have hiso := clock_isometry hM (fun i => hSL2 i) j
    have hS0 : S 0 = 0 := by simp [hS]
    rw [hS0] at hiso
    simp only [Pi.zero_apply, sub_zero] at hiso
    rw [hiso]
    refine Finset.sum_le_sum fun k _ => ?_
    have hdiff : ∀ ω, S (k + 1) ω - S k ω = Z k ω := fun ω => by
      simp only [hS, Finset.sum_range_succ, Finset.sum_apply]; ring
    simp_rw [hdiff]
    have hΓi : Integrable (Γ k) μ := Integrable.of_bound (hΓm k).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hΓb k ω))
    calc ∫ ω, Z k ω ^ 2 ∂μ ≤ ∫ ω, J k ω ^ 2 ∂μ :=
          tm_sq_sub_condExp_le (gridPast_le k) (hJL2 k)
      _ = ∫ ω, μ[fun ω => J k ω ^ 2 | clockPast (Fin 1) n m k] ω ∂μ :=
          (integral_condExp (gridPast_le k)).symm
      _ ≤ ∫ ω, (clockStep g k * Γ k ω + 6 * (m : ℝ) ^ 2 * Fb ^ 2 * clockStep g k ^ 2) ∂μ :=
          integral_mono_ae integrable_condExp ((hΓi.const_mul _).add (integrable_const _)) (hsq k)
      _ = _ := by
          rw [integral_add (hΓi.const_mul _) (integrable_const _), integral_const_mul]
          simp
  calc _ = ∫ ω, |S j ω + ∑ k ∈ Finset.range j, R k ω| ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [hsum ω]
    _ ≤ _ := by linarith

open ComplexConjugate
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem tm_dec_prod {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (a c l : κ) :
    P₁ a l * conj (P₁ c l) = P₂ a l * conj (P₂ c l) := by
  have n1 : ‖P₁ b b‖ ^ 2 = 1 := by rw [cAp] at hb₁; linarith
  have n2 : ‖P₂ b b‖ ^ 2 = 1 := by rw [cAp] at hb₂; linarith
  by_cases hl : l = b
  · by_cases ha : a = b
    · by_cases hc : c = b
      · rw [hl, ha, hc, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, n1, n2]
      · rw [hl, ha, (jv_cAp_zero h₁ hb₁ hc).2, (jv_cAp_zero h₂ hb₂ hc).2]
        simp
    · rw [hl, (jv_cAp_zero h₁ hb₁ ha).2, (jv_cAp_zero h₂ hb₂ ha).2]
      simp
  · rw [he a l fun h => hl h.2, he c l fun h => hl h.2]

private theorem tm_dec_Y {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (X : κ → F) (a c : κ) :
    vecY P₁ X a c = vecY P₂ X a c := by
  simp only [vecY, tm_dec_prod h₁ h₂ hb₁ hb₂ he]

omit [Fintype κ] in
private theorem tm_dec_cAp {P₁ P₂ : Matrix κ κ ℂ} {b : κ} (hb₁ : cAp P₁ b = 0)
    (hb₂ : cAp P₂ b = 0) (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (a : κ) :
    cAp P₁ a = cAp P₂ a := by
  by_cases ha : a = b
  · subst ha; rw [hb₁, hb₂]
  · rw [cAp, cAp, he a a fun h => ha h.1]

private theorem tm_dec_cH {P₁ P₂ : Matrix κ κ ℂ} {b : κ} (hb₁ : cAp P₁ b = 0)
    (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (a c : κ) :
    cH P₁ a c = cH P₂ a c := by
  have n1 : ‖P₁ b b‖ ^ 2 = 1 := by rw [cAp] at hb₁; linarith
  have n2 : ‖P₂ b b‖ ^ 2 = 1 := by rw [cAp] at hb₂; linarith
  have hW : ‖P₁ a c‖ = ‖P₂ a c‖ := by
    by_cases h : a = b ∧ c = b
    · rw [h.1, h.2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (n1.trans n2.symm)
    · rw [he a c h]
  simp only [cH, cU, hW, tm_dec_cAp hb₁ hb₂ he]

private theorem tm_dec_dg {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (X : κ → F) :
    ∑ a, cRowE P₁ X a = ∑ a, cRowE P₂ X a := by
  simp only [cRowE, vecYsq, tm_dec_Y h₁ h₂ hb₁ hb₂ he]

private theorem tm_dec_V0 {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (𝒜 : Finset κ) (X : κ → F)
    (θ : κ → ℝ) : scoreV0 𝒜 P₁ X θ = scoreV0 𝒜 P₂ X θ := by
  simp only [scoreV0, vecD, tm_dec_Y h₁ h₂ hb₁ hb₂ he, tm_dec_cAp hb₁ hb₂ he]

private theorem tm_dec_V1 {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (𝒜 : Finset κ) (X : κ → F)
    (θ : κ → ℝ) : scoreV1and 𝒜 P₁ X θ = scoreV1and 𝒜 P₂ X θ := by
  simp only [scoreV1and, vecYsq, tm_dec_Y h₁ h₂ hb₁ hb₂ he, tm_dec_cH hb₁ hb₂ he]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ncp : ℕ}

omit [Fintype ι] in
private theorem tm_copyIso_of_ne {τ : ℝ} {A : Finset (ι × Fin ncp)} {c : CopyIdx ι ncp} {i : ι}
    (h : c.1 ≠ i) : copyIso τ A c i = 0 := by
  simp [copyIso, h]

omit [Fintype ι] in
private theorem tm_copyIso_some (τ : ℝ) (A : Finset (ι × Fin ncp)) (i : ι) (k : Fin ncp) :
    copyIso τ A (i, some k) i = if (i, k) ∈ A then 0 else Real.sqrt (copyP τ A i) := by
  simp [copyIso]

omit [Fintype ι] in
private theorem tm_copyBeta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) (ncp : ℕ) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

omit [Fintype ι] in
private theorem tm_le_copyT {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    τ ≤ copyT τ A i :=
  le_add_of_nonneg_right (mul_nonneg (tm_copyBeta_nonneg hτ1 ncp) (Nat.cast_nonneg _))

omit [Fintype ι] in
private theorem tm_copyT_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 < copyT τ A i :=
  lt_of_lt_of_le hτ0 (tm_le_copyT hτ1 A i)

omit [Fintype ι] in
private theorem tm_copyP_nonneg {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp))
    (i : ι) : 0 ≤ copyP τ A i :=
  div_nonneg (tm_copyBeta_nonneg hτ1 ncp) (tm_copyT_pos hτ0 hτ1 A i).le

private theorem tm_copyMatrix_apply (τ : ℝ) (A : Finset (ι × Fin ncp)) (S : Matrix ι ι ℂ)
    (c c' : CopyIdx ι ncp) :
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
      rw [tm_copyIso_of_ne (Ne.symm hi)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single c'.1]
  · intro j _ hj
    rw [tm_copyIso_of_ne (Ne.symm hj)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [NeZero N] in
private theorem tm_physHam_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp} (hc : c ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physHam H σ A (Function.update y c z) = physHam H σ A y := by
  unfold physHam
  congr 2
  funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [Function.update_of_ne (fun h' => hc (by rw [← h']; exact h))]
  · rfl

private theorem tm_state_update (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    (τ E : ℝ) {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp} (hc : c ∉ A)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physCopyState H σ τ A (Function.update y c z) E = physCopyState H σ τ A y E := by
  unfold physCopyState
  rw [tm_physHam_update H σ hc]

omit [NeZero N] in
private theorem tm_openCount_ne {A : Finset (Site N × Fin ncp)} {c : Site N × Fin ncp}
    {x : Site N} (hx : x ≠ c.1) : openCount (insert c A) x = openCount A x := by
  unfold openCount
  congr 1
  ext k
  have hne : (x, k) ≠ c := fun h => hx (by rw [← h])
  simp [hne]

omit [NeZero N] in
private theorem tm_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (Site N × Fin ncp))
    (x : Site N) : τ ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

private theorem tm_state_unitary {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {y : Site N × Fin ncp → ℝ} {E : ℝ}
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ ∧
      (physCopyState H σ τ A y E)ᵀ = physCopyState H σ τ A y E := by
  have hH' : (physHam H σ A y)ᵀ = physHam H σ A y := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (hτ0.le.trans (tm_copyT_ge hτ1 A x))
  exact ⟨scatMatrix_mem_unitaryGroup hH' ha E hinv, scatMatrix_transpose hH' _ E 0⟩

private theorem tm_B_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ} (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) {j : Site N}
    (hj : σ j = 0) (i : Site N) : (physCopyState H σ τ A y E - 1) i j = 0 := by
  unfold physCopyState scatMatrix
  rw [add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal]
  simp [physAbsorb, hj]

private theorem tm_close_unmarked (H : Matrix (Site N) (Site N) ℝ) {σ : Site N → ℝ}
    (τ E : ℝ) (A : Finset (Site N × Fin ncp)) {c : Site N × Fin ncp} (hσ : σ c.1 = 0)
    (y : Site N × Fin ncp → ℝ) (z : ℝ) :
    physCopyState H σ τ (insert c A) (Function.update y c z) E = physCopyState H σ τ A y E := by
  have hH : physHam H σ (insert c A) (Function.update y c z) = physHam H σ A y := by
    unfold physHam
    congr 2
    funext x
    by_cases hx : x = c.1
    · subst hx; simp [hσ]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hne : (x, k) ≠ c := fun h => hx (by rw [← h])
      simp only [Finset.mem_insert, hne, false_or]
      split_ifs <;> simp [Function.update_of_ne hne]
  have ha : physAbsorb σ τ (insert c A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = c.1
    · subst hx; simp [hσ]
    · unfold copyT; rw [tm_openCount_ne hx]
  unfold physCopyState
  rw [hH, ha]

private theorem tm_closed_row {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) (c : CopyIdx (Site N) ncp) :
    copyMatrix τ A S (i, some k₀) c = (1 : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ)
      (i, some k₀) c := by
  rw [tm_copyMatrix_apply, tm_copyIso_some]
  simp [hA]

private theorem tm_closed_col {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) (c : CopyIdx (Site N) ncp) :
    copyMatrix τ A S c (i, some k₀) = (1 : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ)
      c (i, some k₀) := by
  rw [tm_copyMatrix_apply, tm_copyIso_some]
  simp [hA]

private theorem tm_closed_cAp {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (hA : (i, k₀) ∈ A) (S : Matrix (Site N) (Site N) ℂ) :
    cAp (copyMatrix τ A S) (i, some k₀) = 0 := by
  rw [cAp, tm_closed_row hA]
  simp

private theorem tm_redheffer_cAp {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (hS : S ∈ unitaryGroup κ ℂ) (b : κ) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) :
    cAp (redheffer S b z) b = 0 := by
  have hR := redheffer_mem_unitaryGroup' hS b hz.le hd
  rw [jv_cAp_row hR]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc' : c ≠ b := (Finset.mem_erase.1 hc).1
  have hp : portTrans z = 0 := by
    unfold portTrans
    rw [Complex.normSq_eq_norm_sq, hz]
    simp
  simp [redheffer, hc', hp]

private theorem tm_copyIso_insert_ne (τ : ℝ) (A : Finset (Site N × Fin ncp)) {i j : Site N}
    (k₀ : Fin ncp) (hj : j ≠ i) (c : CopyIdx (Site N) ncp) :
    copyIso τ (insert (i, k₀) A) c j = copyIso τ A c j := by
  have hc : copyT τ (insert (i, k₀) A) j = copyT τ A j := by
    unfold copyT; rw [tm_openCount_ne (A := A) (c := (i, k₀)) hj]
  have hp : copyP τ (insert (i, k₀) A) j = copyP τ A j := by
    unfold copyP; rw [hc]
  simp only [copyIso, hc, hp, Finset.mem_insert, Prod.mk.injEq, hj, false_and, false_or]

private theorem tm_copyMatrix_insert_unmarked (τ : ℝ) (A : Finset (Site N × Fin ncp)) {i : Site N}
    (k₀ : Fin ncp) (S : Matrix (Site N) (Site N) ℂ) (hrow : ∀ k, (S - 1) i k = 0)
    (hcol : ∀ k, (S - 1) k i = 0) :
    copyMatrix τ (insert (i, k₀) A) S = copyMatrix τ A S := by
  ext c c'
  rw [tm_copyMatrix_apply, tm_copyMatrix_apply]
  congr 1
  by_cases h1 : c.1 = i
  · rw [h1, hrow]; simp
  by_cases h2 : c'.1 = i
  · rw [h2, hcol]; simp
  rw [tm_copyIso_insert_ne τ A k₀ h1, tm_copyIso_insert_ne τ A k₀ h2]

private theorem tm_copy_diag {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {A : Finset (Site N × Fin ncp)}
    {i : Site N} {k₀ : Fin ncp} (hc : (i, k₀) ∉ A) (S : Matrix (Site N) (Site N) ℂ) :
    copyMatrix τ A S (i, some k₀) (i, some k₀) = 1 + (copyP τ A i : ℂ) * (S - 1) i i := by
  rw [tm_copyMatrix_apply, tm_copyIso_some]
  simp only [hc, ite_false]
  have hp0 : 0 ≤ copyP τ A i := tm_copyP_nonneg hτ0 hτ1 A i
  have : ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) * ((Real.sqrt (copyP τ A i) : ℝ) : ℂ) =
      (copyP τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  simp only [Matrix.one_apply_eq]
  linear_combination (S - 1) i i * this

private theorem tm_redheffer_label_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    {b : κ} {z : ℂ} (hz : ‖z‖ = 1) {c : κ} (hc : c ≠ b) :
    redheffer S b z b c = 0 ∧ redheffer S b z c b = 0 := by
  have hp : portTrans z = 0 := by
    unfold portTrans
    rw [Complex.normSq_eq_norm_sq, hz]
    simp
  simp [redheffer, hc, hp]

private theorem tm_marked_step {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {A : Finset (Site N × Fin ncp)} (y : Site N × Fin ncp → ℝ) {i : Site N} {k₀ : Fin ncp}
    (hc : (i, k₀) ∉ A) (hσi : 0 < σ i) (z : ℝ)
    (hd : 1 - closePhase (copyBeta τ ncp) z *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i) ≠ 0)
    {V : Finset (CopyIdx (Site N) ncp) →
      Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ → ℝ}
    (hV : ∀ (𝒜 : Finset (CopyIdx (Site N) ncp))
      (P₁ P₂ : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) (b : CopyIdx (Site N) ncp),
      P₁ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ → P₂ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ →
      cAp P₁ b = 0 → cAp P₂ b = 0 → (∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) →
      V 𝒜 P₁ = V 𝒜 P₂) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    V 𝒜 (copyMatrix τ (insert (i, k₀) A)
        (physCopyState H σ τ (insert (i, k₀) A) (Function.update y (i, k₀) z) E)) =
      V 𝒜 (redheffer (copyMatrix τ A (physCopyState H σ τ A y E)) (i, some k₀)
        (closePhase (copyBeta τ ncp) z)) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hy := tm_state_update H σ τ E hc y z
  obtain ⟨hS, -⟩ := tm_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hSh := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hinvu : IsUnit (scatArg (physHam H σ A (Function.update y (i, k₀) z))
      (physAbsorb σ τ A) E 0).det := by
    rw [tm_physHam_update H σ hc]; exact hinv A y
  have hdu : 1 - closePhase (copyBeta τ ncp) (Function.update y (i, k₀) z (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A (Function.update y (i, k₀) z) E - 1) i i)
        ≠ 0 := by
    rw [hy, Function.update_self]; exact hd
  have hins := (physCopyState_insert (H := H) (σ := σ) hτ0 hτ1 hncp hσi hc
    (Function.update y (i, k₀) z) E hinvu hdu).2
  rw [hy, Function.update_self] at hins
  obtain ⟨hS', -⟩ := tm_state_unitary hH hσ hτ0 hτ1.le (hinv (insert (i, k₀) A)
    (Function.update y (i, k₀) z))
  have hP' := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (insert (i, k₀) A) hS'
  have hdiag := tm_copy_diag hτ0 hτ1.le hc (physCopyState H σ τ A y E)
  have hz' : ‖closePhase (copyBeta τ ncp) z‖ = 1 := norm_closePhase hβ z
  have hdR : 1 - closePhase (copyBeta τ ncp) z *
      copyMatrix τ A (physCopyState H σ τ A y E) (i, some k₀) (i, some k₀) ≠ 0 := by
    rw [hdiag]; exact hd
  have hR := redheffer_mem_unitaryGroup' hSh (i, some k₀) hz'.le hdR
  refine hV 𝒜 _ _ (i, some k₀) hP' hR (tm_closed_cAp (Finset.mem_insert_self _ _) _)
    (tm_redheffer_cAp hSh _ hz' hdR) ?_
  intro a c hac
  rw [hins]
  by_cases ha : a = (i, some k₀)
  · have hc' : c ≠ (i, some k₀) := fun h => hac ⟨ha, h⟩
    rw [ha, tm_closed_row (Finset.mem_insert_self _ _), (tm_redheffer_label_zero hz' hc').1]
    simp [Matrix.one_apply_ne hc'.symm]
  by_cases hcc : c = (i, some k₀)
  · rw [hcc, tm_closed_col (Finset.mem_insert_self _ _), (tm_redheffer_label_zero hz' ha).2]
    simp [Matrix.one_apply_ne ha]
  have := copyMatrix_close (A := A) hτ0 hτ1 hncp hc (physCopyState H σ τ A y E)
    (closePhase (copyBeta τ ncp) z) ha hcc
  rw [hdiag] at this
  exact this

omit [Fintype ι] in
private theorem tm_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) k i = (S - 1) i k := by
  have := congrFun (congrFun hsym i) k
  simp only [Matrix.transpose_apply] at this
  simp only [Matrix.sub_apply, Matrix.one_apply, this, eq_comm]

private theorem tm_unmarked_step {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {A : Finset (Site N × Fin ncp)} (y : Site N × Fin ncp → ℝ) {i : Site N} {k₀ : Fin ncp}
    (hσi : σ i = 0) (z : ℝ) :
    copyMatrix τ (insert (i, k₀) A)
        (physCopyState H σ τ (insert (i, k₀) A) (Function.update y (i, k₀) z) E) =
      copyMatrix τ A (physCopyState H σ τ A y E) := by
  have h1 := tm_close_unmarked H τ E A (c := (i, k₀)) hσi y z
  rw [h1]
  obtain ⟨-, hsym⟩ := tm_state_unitary hH hσ hτ0 hτ1.le (hinv A y)
  have hcol : ∀ k, (physCopyState H σ τ A y E - 1) k i = 0 := fun k =>
    tm_B_unmarked H τ A y E hσi k
  exact tm_copyMatrix_insert_unmarked τ A k₀ _ (fun k => by rw [← tm_B_symm hsym, hcol])
    hcol

private theorem tm_active_insert (Mk : Finset (Site N)) (A : Finset (Site N × Fin ncp))
    (i : Site N) (k₀ : Fin ncp) :
    activeCopies Mk (insert (i, k₀) A) = (activeCopies Mk A).erase (i, some k₀) := by
  ext d
  obtain ⟨d1, d2⟩ := d
  cases d2 with
  | none => simp [activeCopies]
  | some k =>
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, Option.some.injEq, ne_eq, Prod.mk.injEq, not_or]
    constructor
    · rintro ⟨h1, k', hk', h2, h3⟩
      cases hk'
      refine ⟨fun h => h2 ⟨h.1, h.2⟩, h1, k, rfl, h3⟩
    · rintro ⟨h1, h2, k', hk', h3⟩
      cases hk'
      exact ⟨h2, k, rfl, fun h => h1 ⟨h.1, h.2⟩, h3⟩

private theorem tm_phys_sqRate {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det)
    {ν : Measure ℝ} (hac : ν ≪ volume)
    {V : Finset (CopyIdx (Site N) ncp) →
      Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ → ℝ}
    (hV : ∀ (𝒜 : Finset (CopyIdx (Site N) ncp))
      (P₁ P₂ : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) (b : CopyIdx (Site N) ncp),
      P₁ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ → P₂ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ →
      cAp P₁ b = 0 → cAp P₂ b = 0 → (∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) →
      V 𝒜 P₁ = V 𝒜 P₂)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    physSqRate ν (fun A' y' => V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A')
        (copyMatrix τ A' (physCopyState H σ τ A' y' E))) A y =
      frSqRate (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A) ν (copyBeta τ ncp) V
        (copyMatrix τ A (physCopyState H σ τ A y E)) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  unfold physSqRate frSqRate
  -- each summand
  have hT : ∀ c ∈ Finset.univ \ A,
      (∫ z, (V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) (insert c A))
          (copyMatrix τ (insert c A) (physCopyState H σ τ (insert c A) (Function.update y c z) E)) -
        V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
          (copyMatrix τ A (physCopyState H σ τ A y E))) ^ 2 ∂ν) =
      if σ c.1 ≠ 0 then ∫ z, (V ((activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A).erase
          (c.1, some c.2)) (redheffer (copyMatrix τ A (physCopyState H σ τ A y E))
            (c.1, some c.2) (closePhase (copyBeta τ ncp) z)) -
        V (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
          (copyMatrix τ A (physCopyState H σ τ A y E))) ^ 2 ∂ν else 0 := by
    intro c hc
    obtain ⟨i, k₀⟩ := c
    have hc' : (i, k₀) ∉ A := by simpa using hc
    rw [tm_active_insert]
    by_cases hm : σ i = 0
    · have hnot : (i, some k₀) ∉ activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A := by
        simp [activeCopies, hm]
      simp only [hm, ne_eq, not_true_eq_false, ite_false]
      rw [Finset.erase_eq_of_notMem hnot]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [tm_unmarked_step hH hσ hτ0 hτ1 hinv y hm z, sub_self]
      simp
    · have hpos : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm hm)
      simp only [hm, ne_eq, not_false_eq_true, ite_true]
      refine integral_congr_ae ?_
      filter_upwards [jv_bad_null hac hβ.ne'
        (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i)] with z hz
      rw [tm_marked_step hH hσ hτ0 hτ1 hncp hinv y hc' hpos z hz hV]
  rw [Finset.sum_congr rfl hT]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun c : Site N × Fin ncp => ((c.1, some c.2) : CopyIdx (Site N) ncp))
    ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hc
    simp only [activeCopies, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc.2, c.2, rfl, hc.1⟩
  · intro c _ c' _ h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2
  · intro b hb
    simp only [activeCopies, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
    obtain ⟨hb1, k, hk, hk2⟩ := hb
    refine ⟨(b.1, k), ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact ⟨hk2, by simpa using hb1⟩
    · ext <;> simp [hk]
  · intro c _
    rfl

private theorem tm_bound_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) : 0 ≤ ∑ a, cRowE S X a ∧
      ∑ a, cRowE S X a ≤ Fintype.card κ * B := by
  refine ⟨Finset.sum_nonneg fun a _ => jv_cRowE_nonneg S X a, ?_⟩
  calc ∑ a, cRowE S X a ≤ ∑ _a : κ, B := Finset.sum_le_sum fun a _ => by
        have h0 : 0 ≤ B := by have := hB a a; simpa using this
        have := jv_cRowE_le hS hB a
        have h1 := jv_cAp_le_one S a
        nlinarith [jv_cAp_nonneg hS a]
    _ = _ := by simp

private theorem tm_bound_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV0 𝒜 S X θ ∧ scoreV0 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hterm : ∀ a, 0 ≤ θ a * ‖vecD S X a‖ ^ 2 / cAp S a ∧
    θ a * ‖vecD S X a‖ ^ 2 / cAp S a ≤ B := by
    intro a
    have hB0 : 0 ≤ B := by have := hB a a; simpa using this
    have hap := jv_cAp_nonneg hS a
    refine ⟨div_nonneg (mul_nonneg (hθ a).1 (sq_nonneg _)) hap, ?_⟩
    rcases hap.eq_or_lt with h | h
    · rw [← h, div_zero]; exact hB0
    · rw [div_le_iff₀ h]
      have hD := jv_vecD_le hS hB a
      have h2 : ‖vecD S X a‖ ^ 2 ≤ B * cAp S a ^ 2 := by
        calc ‖vecD S X a‖ ^ 2 ≤ (Real.sqrt B * cAp S a) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hD 2
          _ = B * cAp S a ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
      have h1 := jv_cAp_le_one S a
      calc θ a * ‖vecD S X a‖ ^ 2 ≤ 1 * ‖vecD S X a‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hθ a).2 (sq_nonneg _)
        _ ≤ B * cAp S a ^ 2 := by linarith
        _ ≤ B * cAp S a := by nlinarith [mul_nonneg hB0 h.le]
  refine ⟨Finset.sum_nonneg fun a _ => (hterm a).1, ?_⟩
  calc scoreV0 𝒜 S X θ ≤ ∑ _a ∈ 𝒜, B := Finset.sum_le_sum fun a _ => (hterm a).2
    _ ≤ ∑ _a : κ, B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ => by have := hB a a; simpa using this
    _ = _ := by simp

private theorem tm_bound_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ scoreV1and 𝒜 S X θ ∧ scoreV1and 𝒜 S X θ ≤ Fintype.card κ * B := by
  have hY : ∀ a c, 0 ≤ vecYsq S X a c := fun a c => by unfold vecYsq; positivity
  have hterm : ∀ a c, 0 ≤ θ a * θ c * cH S a c * vecYsq S X a c ∧
      θ a * θ c * cH S a c * vecYsq S X a c ≤ vecYsq S X a c := fun a c => by
    have h1 := jv_cH_mem hS a c
    have ha := hθ a
    have hc := hθ c
    have hp : 0 ≤ θ a * θ c * cH S a c := mul_nonneg (mul_nonneg ha.1 hc.1) h1.1
    refine ⟨mul_nonneg hp (hY a c), ?_⟩
    have : θ a * θ c * cH S a c ≤ 1 := by
      have e1 : θ a * θ c ≤ 1 := by nlinarith [ha.1, hc.1, ha.2, hc.2]
      nlinarith [mul_nonneg ha.1 hc.1, h1.1, h1.2]
    nlinarith [hY a c]
  refine ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => (hterm a c).1, ?_⟩
  calc scoreV1and 𝒜 S X θ ≤ ∑ a ∈ 𝒜, ∑ c ∈ 𝒜.erase a, vecYsq S X a c :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => (hterm a c).2
    _ ≤ ∑ a ∈ 𝒜, ∑ c, vecYsq S X a c := Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hY a c
    _ ≤ ∑ a, ∑ c, vecYsq S X a c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun a _ _ => Finset.sum_nonneg fun c _ => hY a c
    _ = ∑ a, cRowE S X a := rfl
    _ ≤ _ := (tm_bound_dg hS hB).2

variable {Q : Type*} [MeasurableSpace Q]

private theorem tm_vecY1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).1 := by
  have h1 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).re :=
    fun l => Complex.measurable_re.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  refine Measurable.sub (Finset.measurable_sum _ fun l _ => (h1 l).smul (hX l)) ?_
  split_ifs
  · exact hX i
  · exact measurable_const

private theorem tm_vecY2_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => (vecY (S p) (X p) i k).2 := by
  have h2 : ∀ l, Measurable fun p => (S p i l * (starRingEnd ℂ) (S p k l)).im :=
    fun l => Complex.measurable_im.comp
      ((hS i l).mul (Complex.continuous_conj.measurable.comp (hS k l)))
  unfold vecY
  simp only
  exact Finset.measurable_sum _ fun l _ => (h2 l).smul (hX l)

private theorem tm_vecYsq_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) (i k : κ) :
    Measurable fun p => vecYsq (S p) (X p) i k :=
  ((tm_vecY1_meas hS hX i k).norm.pow_const 2).add ((tm_vecY2_meas hS hX i k).norm.pow_const 2)

private theorem tm_cAp_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a : κ) : Measurable fun p => cAp (S p) a :=
  measurable_const.sub ((hS a a).norm.pow_const 2)

private theorem tm_cH_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    (a c : κ) : Measurable fun p => cH (S p) a c := by
  have hU : Measurable fun p => cU (S p) a c :=
    ((hS a c).norm.pow_const 2).div ((tm_cAp_meas hS a).mul (tm_cAp_meas hS c))
  unfold cH
  exact hU.div (measurable_const.add hU)

private theorem tm_dg_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l) :
    Measurable fun p => ∑ a, cRowE (S p) (X p) a :=
  Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ => tm_vecYsq_meas hS hX a c

private theorem tm_V0_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV0 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV0
  refine Finset.measurable_sum _ fun a _ => ?_
  have hD : Measurable fun p => ‖vecD (S p) (X p) a‖ := (tm_vecY1_meas hS hX a a).norm
  exact ((hθ a).mul (hD.pow_const 2)).div (tm_cAp_meas hS a)

private theorem tm_V1_meas {S : Q → Matrix κ κ ℂ} (hS : ∀ i k, Measurable fun p => S p i k)
    {X : Q → κ → EuclideanSpace ℝ (Fin 5)} (hX : ∀ l, Measurable fun p => X p l)
    {θ : Q → κ → ℝ} (hθ : ∀ a, Measurable fun p => θ p a)
    (𝒜 : Finset κ) : Measurable fun p => scoreV1and 𝒜 (S p) (X p) (θ p) := by
  unfold scoreV1and
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
    (((hθ a).mul (hθ c)).mul (tm_cH_meas hS a c)).mul (tm_vecYsq_meas hS hX a c)

private theorem tm_arg_mulVec (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (E : ℝ) (v : Site N → ℂ)
    (x : Site N) :
    (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 *ᵥ v) x =
      (H.map (fun t => (t : ℂ)) *ᵥ v) x +
        (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
          Complex.I * (physAbsorb σ τ A x : ℂ)) * v x := by
  have e1 : (physHam H σ A y).map (fun t => (t : ℂ)) = H.map (fun t => (t : ℂ)) +
      Matrix.diagonal fun x => (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ)) : ℂ) := by
    ext i k
    simp only [physHam, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Complex.ofReal_add]
    split_ifs <;> simp
  simp only [scatArg]
  rw [e1]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  ring

private theorem tm_dichotomy {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    {A₁ A₂ : Finset (Site N × Fin ncp)} {y₁ y₂ : Site N × Fin ncp → ℝ}
    (h : ¬ IsUnit (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ A₂ y₂) (physAbsorb σ τ A₂) E 0).det := by
  rw [isUnit_iff_ne_zero, not_not] at h ⊢
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have ht : ∀ (A : Finset (Site N × Fin ncp)) x, 0 < copyT τ A x := fun A x => by
    unfold copyT copyBeta
    have : 0 ≤ (1 - τ) / ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have := Nat.cast_nonneg (α := ℝ) (openCount A x)
    positivity
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A₁ x := fun x =>
    mul_nonneg (hσ x) (ht A₁ x).le
  have hH₁ : (physHam H σ A₁ y₁)ᵀ = physHam H σ A₁ y₁ := by
    simp only [physHam, Matrix.transpose_add, Matrix.diagonal_transpose, hH]
  -- `Σ a_x |v_x|² = 0`
  have hHerm : ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i k
    have := congrFun (congrFun hH₁ i) k
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.conjTranspose_apply, this]
  have him' : (star v ⬝ᵥ ((physHam H σ A₁ y₁).map (fun t => (t : ℂ))) *ᵥ v).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm v v)
  have h0 : star v ⬝ᵥ (scatArg (physHam H σ A₁ y₁) (physAbsorb σ τ A₁) E 0 *ᵥ v) = 0 := by
    rw [hMv]; simp
  have hs : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have hT : star v ⬝ᵥ (Matrix.diagonal (fun x => ((physAbsorb σ τ A₁ x : ℝ) : ℂ)) *ᵥ v) =
      ((∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, hT] at h0
  generalize hTdef : (∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 : ℝ) = T at h0
  generalize (∑ x, ‖v x‖ ^ 2 : ℝ) = S at h0
  have h1 := congrArg Complex.im h0
  simp [him'] at h1
  have hsum : ∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 = 0 := by rw [hTdef]; linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)] at hsum
  have hz : ∀ x, σ x = 0 ∨ v x = 0 := by
    intro x
    have := hsum x (Finset.mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_right (ht A₁ x).ne')
    · exact Or.inr (by simpa using h)
  -- the same vector is in the kernel at `(A₂, y₂)`
  have hloc : ∀ (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) x,
      (((∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0 : ℝ) : ℂ) - E -
        Complex.I * (physAbsorb σ τ A x : ℂ)) * v x = -(E : ℂ) * v x := by
    intro A y x
    rcases hz x with h | h
    · simp [h, physAbsorb]
    · simp [h]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  funext x
  have h1x := congrFun hMv x
  rw [tm_arg_mulVec, hloc] at h1x
  rw [tm_arg_mulVec, hloc]
  exact h1x

private theorem tm_state_cases {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {E : ℝ}
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det ∧
      physCopyState H σ τ A y E ∈ unitaryGroup (Site N) ℂ) ∨
      physCopyState H σ τ A y E = 1 := by
  by_cases hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det
  · exact Or.inl ⟨hinv, (tm_state_unitary hH hσ hτ0 hτ1 hinv).1⟩
  · refine Or.inr ?_
    rw [physCopyState, scatMatrix, scatResolvent_eq, Matrix.nonsing_inv_apply_not_isUnit _ hinv]
    simp

private theorem tm_fun_dec (i : Fin 3) {P₁ P₂ : Matrix κ κ ℂ} (h₁ : P₁ ∈ unitaryGroup κ ℂ)
    (h₂ : P₂ ∈ unitaryGroup κ ℂ) {b : κ} (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    testMartingale_fun i θ 𝒜 P₁ X = testMartingale_fun i θ 𝒜 P₂ X := by
  fin_cases i
  · exact tm_dec_dg h₁ h₂ hb₁ hb₂ he X
  · exact tm_dec_V0 h₁ h₂ hb₁ hb₂ he 𝒜 X θ
  · exact tm_dec_V1 h₁ h₂ hb₁ hb₂ he 𝒜 X θ

private theorem tm_vecY_one (X : κ → F) (a c : κ) : vecY (1 : Matrix κ κ ℂ) X a c = 0 := by
  have h1 : ∀ l, (((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)) =
      if a = l ∧ c = l then 1 else 0 := by
    intro l
    by_cases hc : c = l <;> by_cases ha : a = l <;> simp [Matrix.one_apply, hc, ha]
  have hre : ∀ l, ((((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)).re) =
      if a = l ∧ c = l then 1 else 0 := fun l => by rw [h1]; split_ifs <;> simp
  have him : ∀ l, ((((1 : Matrix κ κ ℂ) a l) * (starRingEnd ℂ) ((1 : Matrix κ κ ℂ) c l)).im) =
      0 := fun l => by rw [h1]; split_ifs <;> simp
  unfold vecY
  refine Prod.ext ?_ ?_
  · simp only [hre, ite_smul, one_smul, zero_smul]
    by_cases h : a = c
    · subst h
      simp
    · simp only [h, ite_false, sub_zero]
      exact Finset.sum_eq_zero fun l _ => by
        rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)
  · simp [him]

private theorem tm_fun_one (i : Fin 3) (θ : κ → ℝ) (𝒜 : Finset κ) (X : κ → F) :
    testMartingale_fun i θ 𝒜 (1 : Matrix κ κ ℂ) X = 0 := by
  have hY : ∀ a c, vecYsq (1 : Matrix κ κ ℂ) X a c = 0 := fun a c => by
    simp [vecYsq, tm_vecY_one]
  have hD : ∀ a, vecD (1 : Matrix κ κ ℂ) X a = 0 := fun a => by
    simp [vecD, tm_vecY_one]
  fin_cases i
  · simp [testMartingale_fun, cRowE, hY]
  · simp [testMartingale_fun, scoreV0, hD]
  · simp [testMartingale_fun, scoreV1and, hY]

private theorem tm_fun_bd (i : Fin 3) {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ)
    {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) {θ : κ → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset κ) :
    0 ≤ testMartingale_fun i θ 𝒜 S X ∧ testMartingale_fun i θ 𝒜 S X ≤ Fintype.card κ * B := by
  fin_cases i
  · exact tm_bound_dg hS hB
  · exact tm_bound_V0 hS hB hθ 𝒜
  · exact tm_bound_V1 hS hB hθ 𝒜

private theorem tm_avg_dec (n : ℕ) (g : ℝ × ℝ → ℝ) (i : Fin 3)
    {P₁ P₂ : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (h₁ : P₁ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ)
    (h₂ : P₂ ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {b : CopyIdx (Site N) ncp}
    (hb₁ : cAp P₁ b = 0) (hb₂ : cAp P₂ b = 0)
    (he : ∀ a c, ¬(a = b ∧ c = b) → P₁ a c = P₂ a c) (θ : CopyIdx (Site N) ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    testMartingale_avg N n g i θ 𝒜 P₁ = testMartingale_avg N n g i θ 𝒜 P₂ := by
  simp only [testMartingale_avg, tm_fun_dec i h₁ h₂ hb₁ hb₂ he]

private theorem tm_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ 64 := by
  have hc := sphere_c_sq_le N hR hRN
  have h4 : |sphereC N R| ≤ 4 := by
    have := sq_abs (sphereC N R)
    nlinarith [abs_nonneg (sphereC N R)]
  have hi : ‖sphereTest N R x i‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have hj : ‖sphereTest N R x j‖ = |sphereC N R| := sphere_norm_stereo _ _ _ _
  have h8 : ‖sphereTest N R x i - sphereTest N R x j‖ ≤ 8 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hi, hj]; linarith
  nlinarith [norm_nonneg (sphereTest N R x i - sphereTest N R x j)]

private theorem tm_avg_bd (i : Fin 3) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) {S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : S ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) {θ : CopyIdx (Site N) ncp → ℝ}
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    0 ≤ testMartingale_avg N n g i θ 𝒜 S ∧
      testMartingale_avg N n g i θ 𝒜 S ≤ Fintype.card (CopyIdx (Site N) ncp) * 64 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hb : ∀ x, 0 ≤ testMartingale_fun i θ 𝒜 S
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) ∧
      testMartingale_fun i θ 𝒜 S
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) ≤
        Fintype.card (CopyIdx (Site N) ncp) * 64 := fun x =>
    tm_fun_bd i hS (fun l a => tm_sphere_dist hR hn x l.1 a.1) hθ 𝒜
  have hint : Integrable g (volume.restrict (torusBox N)) := by
    by_contra hni
    have := integral_undef hni
    rw [hg.mass] at this
    norm_num at this
  refine ⟨setIntegral_nonneg (is_tm_box_meas N) fun x _ => mul_nonneg (hg.nonneg x) (hb x).1, ?_⟩
  unfold testMartingale_avg
  calc ∫ x in torusBox N, g x * testMartingale_fun i θ 𝒜 S
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1)
      ≤ ∫ x in torusBox N, g x * (Fintype.card (CopyIdx (Site N) ncp) * 64) := by
        refine integral_mono_of_nonneg ?_ (hint.mul_const _) ?_
        · exact Filter.Eventually.of_forall fun x => mul_nonneg (hg.nonneg x) (hb x).1
        · exact Filter.Eventually.of_forall fun x =>
            mul_le_mul_of_nonneg_left (hb x).2 (hg.nonneg x)
    _ = _ := by rw [integral_mul_const, hg.mass, one_mul]

private theorem tm_avg_one (n : ℕ) (g : ℝ × ℝ → ℝ) (i : Fin 3)
    (θ : CopyIdx (Site N) ncp → ℝ) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    testMartingale_avg N n g i θ 𝒜 1 = 0 := by
  simp [testMartingale_avg, tm_fun_one]

private theorem tm_avg_meas {Q : Type*} [MeasurableSpace Q] (n : ℕ) (i : Fin 3)
    {g : Q → ℝ × ℝ → ℝ} (hg : Measurable fun p : Q × (ℝ × ℝ) => g p.1 p.2)
    {S : Q → Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hS : ∀ a c, Measurable fun p => S p a c) {θ : Q → CopyIdx (Site N) ncp → ℝ}
    (hθ : ∀ a, Measurable fun p => θ p a) (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    Measurable fun p => testMartingale_avg N n (g p) i (θ p) 𝒜 (S p) := by
  have hS' : ∀ a c, Measurable fun p : Q × (ℝ × ℝ) => S p.1 a c := fun a c =>
    (hS a c).comp measurable_fst
  have hθ' : ∀ a, Measurable fun p : Q × (ℝ × ℝ) => θ p.1 a := fun a => (hθ a).comp measurable_fst
  have hX : ∀ l : CopyIdx (Site N) ncp, Measurable fun p : Q × (ℝ × ℝ) =>
      sphereTest N (2 ^ n) p.2 l.1 := fun l =>
    (jv_sphereTest_cont N (2 ^ n) l.1).measurable.comp measurable_snd
  have hf : Measurable fun p : Q × (ℝ × ℝ) => g p.1 p.2 * testMartingale_fun i (θ p.1) 𝒜 (S p.1)
      (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) p.2 c.1) := by
    refine hg.mul ?_
    fin_cases i
    · exact tm_dg_meas hS' hX
    · exact tm_V0_meas hS' hX hθ' 𝒜
    · exact tm_V1_meas hS' hX hθ' 𝒜
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

private theorem tm_phys_rate {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ E : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {ν : Measure ℝ} (hac : ν ≪ volume) (n : ℕ) (g : ℝ × ℝ → ℝ) (K : ℝ)
    (θ : CopyIdx (Site N) ncp → ℝ)
    (hjv : (∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det) →
      ∀ (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (i : Fin 3),
      frSqRate (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A) ν (copyBeta τ ncp)
        (fun 𝒜' S' => testMartingale_avg N n g i θ 𝒜' S')
        (copyMatrix τ A (physCopyState H σ τ A y E)) ≤
      K * testMartingale_avg N n g 0 θ (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
        (copyMatrix τ A (physCopyState H σ τ A y E)))
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) (i : Fin 3) :
    physSqRate ν (fun A' y' => testMartingale_avg N n g i θ
        (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A')
        (copyMatrix τ A' (physCopyState H σ τ A' y' E))) A y ≤
      K * testMartingale_avg N n g 0 θ (activeCopies (Finset.univ.filter fun x => σ x ≠ 0) A)
        (copyMatrix τ A (physCopyState H σ τ A y E)) := by
  by_cases hinv : ∀ (A' : Finset (Site N × Fin ncp)) (y' : Site N × Fin ncp → ℝ),
      IsUnit (scatArg (physHam H σ A' y') (physAbsorb σ τ A') E 0).det
  · rw [tm_phys_sqRate hH hσ hτ0 hτ1 hncp hinv hac
    (V := fun 𝒜' S' => testMartingale_avg N n g i θ 𝒜' S')
      (fun 𝒜 P₁ P₂ b h1 h2 hb1 hb2 he => tm_avg_dec n g i h1 h2 hb1 hb2 he θ 𝒜) A y]
    exact hjv hinv A y i
  · push Not at hinv
    obtain ⟨A₁, y₁, h₁⟩ := hinv
    have hone : ∀ A' y', physCopyState H σ τ A' y' E = 1 := fun A' y' =>
      ((tm_state_cases hH hσ hτ0 hτ1.le A' y').resolve_left fun h =>
        tm_dichotomy hH hσ hτ0 hτ1.le (A₂ := A') (y₂ := y') h₁ h.1)
    have hc : ∀ A' : Finset (Site N × Fin ncp), copyMatrix τ A' (1 : Matrix (Site N) (Site N) ℂ) =
        1 := fun A' => by simp [copyMatrix]
    simp only [physSqRate, hone, hc, tm_avg_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero, le_refl]

open Anderson2D.Clock ProbabilityTheory Anderson2D.Boundary

private theorem tm_entry_meas {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    {S : X → Matrix (Site N) (Site N) ℂ} (hS : ∀ i k, Measurable fun p => S p i k) :
    (∀ i, Measurable fun p => scatAlpha (S p) i) ∧
    (∀ i, Measurable fun p => rowEn (scatW (S p)) (siteVec N) i) ∧
    Measurable fun p => transEnergy (S p) := by
  have hW : ∀ i k, Measurable fun p => scatW (S p) i k := fun i k => by
    simp only [scatW, Matrix.sub_apply]
    exact ((hS i k).sub measurable_const).norm.pow_const 2
  refine ⟨fun i => Finset.measurable_sum _ fun k _ => hW i k,
    fun i => Finset.measurable_sum _ fun k _ => (hW i k).mul_const _, ?_⟩
  unfold transEnergy
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => by
    simp only [Matrix.sub_apply]
    exact (((hS i k).sub measurable_const).norm.pow_const 2).mul_const _
end

/-! ### The variance bound for a symmetric unitary state -/

section
variable {N : ℕ} [NeZero N] {ncp : ℕ}

private theorem tm_step_chord (N : ℕ) [NeZero N] (x : Site N) {a b : ℕ} (ha : a ≤ 1)
    (hb : b ≤ 1) : ‖siteVec N x - siteVec N (x + ((a : ZMod N), (b : ZMod N)))‖ ≤ 3 := by
  have hc : ∀ (u : ZMod N) (c : ℕ), c ≤ 1 → cyclicDist u (u + c) ≤ 1 := fun u c h => by
    refine (min_le_right _ _).trans ?_
    rw [add_sub_cancel_left, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans h
  have ht : (torusDist x (x + ((a : ZMod N), (b : ZMod N))) : ℝ) ≤ 1 := by
    exact_mod_cast max_le (hc x.1 a ha) (hc x.2 b hb)
  have h1 := chordSq_le_torusDist x (x + ((a : ZMod N), (b : ZMod N)))
  rw [← is_tm_siteVec_sq] at h1
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2
  nlinarith [norm_nonneg (siteVec N x - siteVec N (x + ((a : ZMod N), (b : ZMod N))))]

/- Along a lattice path from `i` to a site at chord distance more than `L` some site is at chord
distance between `L / 4` and `4 L`. -/
private theorem tm_far_site (N : ℕ) [NeZero N] {L : ℝ} (hL : 1 ≤ L) (i j : Site N)
    (h : L < ‖siteVec N i - siteVec N j‖) : ∃ k : Site N,
      L / 4 ≤ ‖siteVec N i - siteVec N k‖ ∧ ‖siteVec N i - siteVec N k‖ ≤ 4 * L := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ZMod N) = j.1 - i.1 := ⟨_, ZMod.natCast_zmod_val _⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ZMod N) = j.2 - i.2 := ⟨_, ZMod.natCast_zmod_val _⟩
  let p : ℕ → Site N := fun t => i + (((min t a : ℕ) : ZMod N), ((min (t - a) b : ℕ) : ZMod N))
  have hp0 : p 0 = i := by simp [p, Prod.mk_zero_zero]
  have hpe : p (a + b) = j := by
    have h1 : min (a + b) a = a := by omega
    have h2 : min (a + b - a) b = b := by omega
    simp only [p, h1, h2, ha, hb]
    ext <;> simp
  have hex : ∃ t, L / 4 ≤ ‖siteVec N i - siteVec N (p t)‖ :=
    ⟨a + b, by rw [hpe]; linarith⟩
  have h0 : Nat.find hex ≠ 0 := fun h0 => by
    have := Nat.find_spec hex
    rw [h0, hp0, sub_self, norm_zero] at this
    linarith
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlt : ‖siteVec N i - siteVec N (p t)‖ < L / 4 := not_le.1 (Nat.find_min hex (by omega))
  refine ⟨p (Nat.find hex), Nat.find_spec hex, ?_⟩
  obtain ⟨c, hc, e1⟩ : ∃ c : ℕ, c ≤ 1 ∧ min (t + 1) a = min t a + c :=
    ⟨min (t + 1) a - min t a, by omega, by omega⟩
  obtain ⟨d, hd, e2⟩ : ∃ d : ℕ, d ≤ 1 ∧ min (t + 1 - a) b = min (t - a) b + d :=
    ⟨min (t + 1 - a) b - min (t - a) b, by omega, by omega⟩
  have hp : p (t + 1) = p t + ((c : ZMod N), (d : ZMod N)) := by
    simp only [p, e1, e2, Nat.cast_add, add_assoc, Prod.mk_add_mk]
  have hstep : ‖siteVec N (p t) - siteVec N (p (t + 1))‖ ≤ 3 := by
    rw [hp]; exact tm_step_chord N _ hc hd
  have := norm_sub_le_norm_sub_add_norm_sub (siteVec N i) (siteVec N (p t)) (siteVec N (p (t + 1)))
  rw [ht]
  linarith

/- The distance of a test value from the pole of the sphere. -/
private theorem tm_pole (N : ℕ) (R : ℝ) (x : ℝ × ℝ) (i : Site N) :
    ‖sphereTest N R x i - EuclideanSpace.single (4 : Fin 5) (-sphereC N R)‖ ^ 2 =
      4 * sphereC N R ^ 2 / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) := by
  have h4 : sphereTest N R x i (4 : Fin 5) =
      sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) *
        (1 - ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) := by
    simp only [sphereTest, stereo, PiLp.smul_apply, smul_eq_mul]
    rfl
  have hn : ‖sphereTest N R x i‖ ^ 2 = sphereC N R ^ 2 := by
    rw [sphereTest, sphere_norm_stereo, sq_abs]
  have hp : 0 < 1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, hn, EuclideanSpace.inner_single_right, PiLp.norm_single, h4,
    Real.norm_eq_abs, sq_abs]
  simp only [conj_trivial]
  field_simp
  ring

/- `∫ g |f_{R,x}(i) − f_{R,x}(j)|² ≤ K b_{R,L}` for `1 ≤ R ≤ L ≤ N`, from the unweighted bound
for pairs at chord distance at most `4 L` and the comparison with the pole of the sphere. -/
private theorem tm_sup (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N] (R L : ℝ), 1 ≤ R → R ≤ L → L ≤ N →
      ∀ g : ℝ × ℝ → ℝ, TorusDensity N C₀ L g → ∀ i j : Site N,
      ∫ x in torusBox N, g x * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ K * bRL R L := by
  obtain ⟨Cp, hCp, hpair⟩ := sphere_pair
  refine ⟨24 * C₀ * Cp + 32768, by positivity, fun N _ R L hR1 hRL hLN g hg i j => ?_⟩
  have hR : 0 < R := by linarith
  have hL : 0 < L := by linarith
  have hRN : R ≤ N := hRL.trans hLN
  have hlog : 0 ≤ Real.log (L / R) := Real.log_nonneg ((one_le_div hR).2 hRL)
  have hb0 : 0 ≤ bRL R L := by unfold bRL; positivity
  have hb1 : (R / L) ^ 2 ≤ bRL R L := le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have hgI : Integrable g (volume.restrict (torusBox N)) :=
    Integrable.of_integral_ne_zero (by rw [hg.mass]; exact one_ne_zero)
  have hcont : ∀ k l : Site N,
      Continuous fun x => ‖sphereTest N R x k - sphereTest N R x l‖ ^ 2 := fun k l =>
    ((jv_sphereTest_cont N R k).sub (jv_sphereTest_cont N R l)).norm.pow 2
  have hint : ∀ k l : Site N, Integrable
      (fun x => g x * ‖sphereTest N R x k - sphereTest N R x l‖ ^ 2)
      (volume.restrict (torusBox N)) := fun k l => by
    refine hgI.mul_bdd (hcont k l).aestronglyMeasurable (c := 64) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact tm_sphere_dist hR hRN x k l
  have hnear : ∀ k l : Site N, ‖siteVec N k - siteVec N l‖ ≤ 4 * L →
      ∫ x in torusBox N, g x * ‖sphereTest N R x k - sphereTest N R x l‖ ^ 2 ≤
        3 * C₀ * Cp * bRL R L := fun k l hkl => by
    haveI := is_tm_box_finite N
    have h1 : ∫ x in torusBox N, g x * ‖sphereTest N R x k - sphereTest N R x l‖ ^ 2 ≤
        C₀ / L ^ 2 * ∫ x in torusBox N, ‖sphereTest N R x k - sphereTest N R x l‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono (hint k l) (Integrable.const_mul ?_ _) fun x =>
        mul_le_mul_of_nonneg_right (hg.le x) (sq_nonneg _)
      refine Integrable.of_bound (hcont k l).aestronglyMeasurable 64 (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact tm_sphere_dist hR hRN x k l
    have h2 := ((hpair N R hR1 hRN k l).1).trans (min_le_right _ _)
    have h3 : Real.posLog (‖siteVec N k - siteVec N l‖ / R) ≤ 2 + Real.log (L / R) := by
      have h4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9
        push_cast
        linarith
      rw [Real.posLog_apply]
      refine max_le (by linarith) ?_
      rcases (div_nonneg (norm_nonneg (siteVec N k - siteVec N l)) hR.le).eq_or_lt with h | h
      · rw [← h, Real.log_zero]; linarith
      · refine (Real.log_le_log h (div_le_div_of_nonneg_right hkl hR.le)).trans ?_
        rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hL hR).ne']
        linarith
    have h5 : ∫ x in torusBox N, ‖sphereTest N R x k - sphereTest N R x l‖ ^ 2 ≤
        Cp * R ^ 2 * (3 * (1 + Real.log (L / R))) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine h1.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_))
    unfold bRL
    field_simp
  by_cases hij : ‖siteVec N i - siteVec N j‖ ≤ 4 * L
  · refine (hnear i j hij).trans (mul_le_mul_of_nonneg_right ?_ hb0)
    nlinarith [mul_pos hC₀ hCp]
  have hLij : L < ‖siteVec N i - siteVec N j‖ := by linarith [not_le.1 hij]
  set c := sphereC N R with hc
  set s := EuclideanSpace.single (4 : Fin 5) (-c) with hs
  have hc2 : c ^ 2 ≤ 16 := sphere_c_sq_le N hR hRN
  have htri : ∀ u v w : EuclideanSpace ℝ (Fin 5),
      ‖u - w‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v - w‖ ^ 2 := fun u v w => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub u v w
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖)]
  have hpole : ∀ (x : ℝ × ℝ) (m : Site N), L / 8 ≤ ‖siteVec N m - chordVec N x‖ →
      ‖sphereTest N R x m - s‖ ^ 2 ≤ 256 * c ^ 2 * (R / L) ^ 2 := fun x m hm => by
    rw [hs, hc, tm_pole, ← hc, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    set d := ‖siteVec N m - chordVec N x‖
    have h1 : L / (8 * R) ≤ R⁻¹ * d := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) hR]
      nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 0 < (L / (8 * R)) ^ 2 := by positivity
    calc 4 * c ^ 2 / (1 + (R⁻¹ * d) ^ 2) ≤ 4 * c ^ 2 / (L / (8 * R)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) h3 (by linarith)
      _ = 256 * c ^ 2 * (R / L) ^ 2 := by field_simp; ring
  have hfar : ∀ m l : Site N, L < ‖siteVec N m - siteVec N l‖ → ∃ k : Site N,
      ‖siteVec N m - siteVec N k‖ ≤ 4 * L ∧ ∀ x, ‖sphereTest N R x m - s‖ ^ 2 ≤
        2 * ‖sphereTest N R x m - sphereTest N R x k‖ ^ 2 + 512 * c ^ 2 * (R / L) ^ 2 := by
    intro m l hml
    obtain ⟨k, hk1, hk2⟩ := tm_far_site N (hR1.trans hRL) m l hml
    refine ⟨k, hk2, fun x => ?_⟩
    have hq : 0 ≤ c ^ 2 * (R / L) ^ 2 := by positivity
    by_cases hm : L / 8 ≤ ‖siteVec N m - chordVec N x‖
    · have := hpole x m hm
      nlinarith [sq_nonneg ‖sphereTest N R x m - sphereTest N R x k‖]
    · have hk : L / 8 ≤ ‖siteVec N k - chordVec N x‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (siteVec N m) (chordVec N x) (siteVec N k)
        rw [norm_sub_rev (chordVec N x)] at this
        linarith [not_le.1 hm]
      have h1 := hpole x k hk
      have h2 := htri (sphereTest N R x m) (sphereTest N R x k) s
      linarith
  obtain ⟨k, hk, hik⟩ := hfar i j hLij
  obtain ⟨l, hl, hjl⟩ := hfar j i (by rwa [norm_sub_rev])
  have hpt : ∀ x, g x * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
      4 * (g x * ‖sphereTest N R x i - sphereTest N R x k‖ ^ 2) +
        4 * (g x * ‖sphereTest N R x j - sphereTest N R x l‖ ^ 2) +
        2048 * c ^ 2 * (R / L) ^ 2 * g x := fun x => by
    have h := htri (sphereTest N R x i) s (sphereTest N R x j)
    rw [norm_sub_rev s] at h
    have h' := mul_le_mul_of_nonneg_left (show ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
      4 * ‖sphereTest N R x i - sphereTest N R x k‖ ^ 2 +
        4 * ‖sphereTest N R x j - sphereTest N R x l‖ ^ 2 + 2048 * c ^ 2 * (R / L) ^ 2 by
      linarith [hik x, hjl x]) (hg.nonneg x)
    linarith
  have h1 := (hint i k).const_mul 4
  have h2 := (hint j l).const_mul 4
  have h3 := hgI.const_mul (2048 * c ^ 2 * (R / L) ^ 2)
  have h4 : Integrable (fun x => 4 * (g x * ‖sphereTest N R x i - sphereTest N R x k‖ ^ 2) +
      4 * (g x * ‖sphereTest N R x j - sphereTest N R x l‖ ^ 2)) (volume.restrict (torusBox N)) :=
    h1.add h2
  have h5 := integral_mono (μ := volume.restrict (torusBox N)) (hint i j) (h4.add h3) hpt
  simp only [Pi.add_apply] at h5
  rw [integral_add h4 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, hg.mass, mul_one] at h5
  have h6 := hnear i k hk
  have h7 := hnear j l hl
  have h8 : 2048 * c ^ 2 * (R / L) ^ 2 ≤ 32768 * bRL R L :=
    mul_le_mul (by linarith) hb1 (sq_nonneg _) (by norm_num)
  linarith

/- The squared frozen jump rates of the three averaged functionals of the Hilbert test at a
symmetric unitary state are at most `C b_{R,L}` times the averaged row energy sum, once
`β / Λ ≤ c₀`. -/
private theorem tm_jump_variance {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N] (ncp : ℕ), 0 < ncp → ∀ τ Λ : ℝ,
      0 < τ → τ < 1 → 0 < Λ → copyBeta τ ncp / Λ ≤ c₀ → ∀ (A : Finset (Site N × Fin ncp))
      (Mk : Finset (Site N)) (S : Matrix (Site N) (Site N) ℂ),
      S ∈ unitaryGroup (Site N) ℂ → Sᵀ = S → ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ N →
      ∀ g : ℝ × ℝ → ℝ, TorusDensity N C₀ L g → ∀ θ : Site N → ℝ, (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) →
      ∀ i : Fin 3, frSqRate (activeCopies Mk A) (shiftLaw χ Λ (copyBeta τ ncp).toNNReal)
          (copyBeta τ ncp) (fun 𝒜' S' => testMartingale_avg N n g i (fun c => θ c.1) 𝒜' S')
          (copyMatrix τ A S) ≤
        C * bRL (2 ^ n) L * testMartingale_avg N n g 0 (fun c => θ c.1) (activeCopies Mk A)
          (copyMatrix τ A S) := by
  obtain ⟨K, hK, hsup⟩ := tm_sup C₀ hC₀
  obtain ⟨c₀, Ca, hc₀, -, hang⟩ := angular_moments hχ
  refine ⟨c₀, 250000 * K, hc₀, by positivity, ?_⟩
  intro N _ ncp hncp τ Λ hτ0 hτ1 hΛ hratio A Mk S hS0 hST n L hnL hLN g hg θ hθ i
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (Nat.cast_pos.mpr hncp)
  set ν := shiftLaw χ Λ (copyBeta τ ncp).toNNReal with hνdef
  set Sh := copyMatrix τ A S with hShdef
  set 𝒜 := activeCopies Mk A with h𝒜
  set th : CopyIdx (Site N) ncp → ℝ := fun c => θ c.1 with hthdef
  have hmom : ∀ s : ℂ, ‖s‖ < 1 →
      ∫ y, ‖closeGamma s (closePhase (copyBeta τ ncp) y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s :=
    fun s hs => (hang _ Λ hβ hΛ hratio s hs).2.2.1
  have : IsFiniteMeasure ν := jv_shift_finite χ Λ (copyBeta τ ncp).toNNReal
  have hν : ν.real Set.univ ≤ 1 := jv_shift_real_le χ Λ (copyBeta τ ncp).toNNReal
  have hac : ν ≪ volume := jv_shift_ac χ Λ (Real.toNNReal_pos.mpr hβ).ne'
  have hSh : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS0
  have hsym : Shᵀ = Sh := copyMatrix_transpose τ A hST
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  set μ : Measure (ℝ × ℝ) :=
    (volume.restrict (torusBox N)).withDensity fun x => ENNReal.ofReal (g x) with hμ
  have hgI : IntegrableOn g (torusBox N) :=
    Integrable.of_integral_ne_zero (by rw [hg.mass]; exact one_ne_zero)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hgI.2
  have hwd : ∀ Ψ : ℝ × ℝ → ℝ, ∫ x, Ψ x ∂μ = ∫ x in torusBox N, g x * Ψ x := fun Ψ => by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (g x))
      hg.meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg.nonneg x)]
  set φ : ℝ × ℝ → CopyIdx (Site N) ncp → EuclideanSpace ℝ (Fin 5) :=
    fun x c => sphereTest N (2 ^ n) x c.1 with hφ
  have hmem : ∀ c : CopyIdx (Site N) ncp, MemLp (fun x => φ x c) 2 μ := fun c =>
    MemLp.of_bound (jv_sphereTest_cont N _ c.1).aestronglyMeasurable |sphereC N (2 ^ n)|
      (ae_of_all _ fun x => (sphere_norm_stereo _ _ _ _).le)
  set u : CopyIdx (Site N) ncp → Lp (EuclideanSpace ℝ (Fin 5)) 2 μ :=
    fun c => (hmem c).toLp _ with hudef
  have hu : ∀ c, (u c : ℝ × ℝ → EuclideanSpace ℝ (Fin 5)) =ᵐ[μ] fun x => φ x c :=
    fun c => (hmem c).coeFn_toLp
  have hB : ∀ l a, ‖u l - u a‖ ^ 2 ≤ K * bRL (2 ^ n) L := fun l a => by
    rw [jv_avg_dist u φ hu l a, hwd]
    exact hsup N _ L hR1 hnL hLN g hg l.1 a.1
  have h0 : ∀ (i' : Fin 3) (𝒜' : Finset (CopyIdx (Site N) ncp)) S', i' = 0 →
      testMartingale_avg N n g i' th 𝒜' S' = ∑ a, cRowE S' u a := by
    rintro i' 𝒜' S' rfl
    rw [jv_avg_dg u φ hu S', hwd]
    rfl
  have h1 : ∀ 𝒜' S', testMartingale_avg N n g 1 th 𝒜' S' = scoreV0 𝒜' S' u th := by
    intro 𝒜' S'
    rw [jv_avg_V0 u φ hu 𝒜' S' th, hwd]
    rfl
  have h2 : ∀ 𝒜' S', testMartingale_avg N n g 2 th 𝒜' S' = scoreV1and 𝒜' S' u th := by
    intro 𝒜' S'
    rw [jv_avg_V1 u φ hu 𝒜' S' th, hwd]
    rfl
  have hth : ∀ a, 0 ≤ th a ∧ th a ≤ 1 := fun a => hθ a.1
  have e : ∀ X : ℝ, 250000 * (K * bRL (2 ^ n) L) * X = 250000 * K * bRL (2 ^ n) L * X :=
    fun X => by ring
  rw [h0 0 _ _ rfl, ← e]
  fin_cases i
  · change frSqRate 𝒜 ν _ (fun 𝒜' S' => testMartingale_avg N n g 0 th 𝒜' S') Sh ≤ _
    simp only [h0 0 _ _ rfl]
    exact jv_rate_dg hSh hsym hB 𝒜 hν hac hβ hmom
  · change frSqRate 𝒜 ν _ (fun 𝒜' S' => testMartingale_avg N n g 1 th 𝒜' S') Sh ≤ _
    simp only [h1]
    exact jv_rate_V0 hSh hsym hB hth 𝒜 hν hac hβ hmom
  · change frSqRate 𝒜 ν _ (fun 𝒜' S' => testMartingale_avg N n g 2 th 𝒜' S') Sh ≤ _
    simp only [h2]
    exact jv_rate_V1 hSh hsym hB hth 𝒜 hν hac hβ hmom
end

/-! ### The removal experiment on the clock grid -/

section
open Anderson2D.Clock

private theorem tm_state_meas (e : Removal) [e.IsRegular] (A : Finset (Fin e.m))
    (i k : Site e.N) {X : Type*} [MeasurableSpace X] {f : X → e.Ω} {g : X → Fin e.m → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun p => e.state (f p) A (g p) i k := by
  have h := (e.state_measurable A i k).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem tm_copyMatrix_meas {Q : Type*} [MeasurableSpace Q] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ncp : ℕ} (τ : ℝ) (A : Finset (ι × Fin ncp)) {S : Q → Matrix ι ι ℂ}
    (hS : ∀ i k, Measurable fun p => S p i k) (a b : CopyIdx ι ncp) :
    Measurable fun p => copyMatrix τ A (S p) a b := by
  simp only [copyMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.map_apply]
  have h : Measurable fun p => ∑ j, (∑ j₁, ((copyIso τ A a j₁ : ℝ) : ℂ) *
      (S p j₁ j - (1 : Matrix ι ι ℂ) j₁ j)) * ((copyIso τ A b j : ℝ) : ℂ) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.mul ?_ measurable_const
    exact Finset.measurable_sum _ fun j₁ _ => measurable_const.mul ((hS j₁ j).sub measurable_const)
  exact h.const_add _

open scoped Classical in
/-- The pattern of the visits of a site up to node `k`: zero without a visit, otherwise one more
than the index of the last node `k' ≤ k` with `r(s_{k'})² ≤ e_i(s_{k'})`, cut at `n + 1`
(§54.5 [inw:48.5]). -/
def testMartingale_pat (e : Removal) {ng : ℕ} (gr : GridNodes ng) (r : ℝ → ℝ) (w : e.Ω)
    (cl : ClockSpace (Fin 1) ng e.m) (k : ℕ) (x : Site e.N) : Fin (ng + 2) :=
  ⟨min (if ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x then
      Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1 else 0) (ng + 1),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem tm_th_mem {ng : ℕ} {ι : Type*} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (k : ℕ)
    (p : ι → Fin (ng + 2)) (x : ι) : 0 ≤ testMartingale_th gr C₅ k p x ∧
      testMartingale_th gr C₅ k p x ≤ 1 := by
  unfold testMartingale_th
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
    have := mul_nonneg hC₅ (le_max_left (0 : ℝ) (clockTime gr k - clockTime gr ((p x : ℕ) - 1)))
    linarith

private theorem tm_score_pat (e : Removal) [e.IsRegular] {ng : ℕ} (gr : GridNodes ng) (C₅ : ℝ)
    (r : ℝ → ℝ)
    (w : e.Ω) (cl : ClockSpace (Fin 1) ng e.m) {k : ℕ} (hk : k ≤ ng) (x : Site e.N) :
    e.gridScore gr C₅ r (w, cl) k x =
      testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) x := by
  classical
  unfold Removal.gridScore testMartingale_th testMartingale_pat
  by_cases hex : ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
      e.physE (e.state w (clockRung cl k') (clockY cl k')) x
  · have hex' : ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS (w, cl) k') x := hex
    have hle : Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k ≤ k := Nat.findGreatest_le k
    have hmin : min (Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1) (ng + 1) =
        Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1 := min_eq_left (by omega)
    simp only [hex, hex', ite_true, hmin, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    rw [max_eq_right (sub_nonneg.2 (is_tm_time_mono gr hle))]
    rfl
  · have hex' : ¬ ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤ e.physE (e.nodeS (w, cl) k') x := hex
    simp [hex, hex']

private theorem tm_pat_fibre (e : Removal) [e.IsRegular] {ng : ℕ} (gr : GridNodes ng) (r : ℝ → ℝ)
    (w : e.Ω) (k : ℕ) (p : Site e.N → Fin (ng + 2)) :
    MeasurableSet[clockPast (Fin 1) ng e.m k] {cl | testMartingale_pat e gr r w cl k = p} := by
  classical
  have hS : ∀ A i k', Measurable fun y' : Fin e.m → ℝ => e.state w A y' i k' := fun A i k' =>
    tm_state_meas e A i k' (f := fun _ => w) (g := id) measurable_const measurable_id
  have hF : ∀ (x : Site e.N) (_ : Unit) (A : Finset (Fin e.m)),
      Measurable fun y' : Fin e.m → ℝ => e.physE (e.state w A y') x := fun x _ A => by
    have := tm_entry_meas (hS A)
    unfold Removal.physE
    exact (this.2.1 x).div (this.1 x)
  have hphys : ∀ (x : Site e.N) (k' : ℕ), k' ≤ k → Measurable[clockPast (Fin 1) ng e.m k]
      fun cl : ClockSpace (Fin 1) ng e.m =>
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x :=
    fun x k' hk' => tm_obs_meas (P := Unit) (F := fun _ A y' => e.physE (e.state w A y') x)
      (hF x) (ℓ := fun _ => ()) hk' (by let := clockPast (Fin 1) ng e.m k; exact measurable_const)
  have hx : ∀ x : Site e.N, Measurable[clockPast (Fin 1) ng e.m k]
      fun cl : ClockSpace (Fin 1) ng e.m => testMartingale_pat e gr r w cl k x := by
    intro x
    let := clockPast (Fin 1) ng e.m k
    have hB : ∀ k' ≤ k, MeasurableSet {cl : ClockSpace (Fin 1) ng e.m | r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x} := fun k' hk' =>
      measurableSet_le measurable_const (hphys x k' hk')
    have hex : MeasurableSet {cl : ClockSpace (Fin 1) ng e.m | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
        e.physE (e.state w (clockRung cl k') (clockY cl k')) x} := by
      have : {cl : ClockSpace (Fin 1) ng e.m | ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x} =
          ⋃ k', ⋃ (_ : k' ≤ k), {cl | r (clockTime gr k') ^ 2 ≤
            e.physE (e.state w (clockRung cl k') (clockY cl k')) x} := by ext; simp
      rw [this]
      exact MeasurableSet.iUnion fun k' => MeasurableSet.iUnion fun hk' => hB k' hk'
    have hfg : Measurable fun cl : ClockSpace (Fin 1) ng e.m => Nat.findGreatest
        (fun k' => r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k :=
      measurable_findGreatest hB
    have hval : Measurable fun cl : ClockSpace (Fin 1) ng e.m =>
        (if ∃ k' ≤ k, r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x then
        Nat.findGreatest (fun k' => r (clockTime gr k') ^ 2 ≤
          e.physE (e.state w (clockRung cl k') (clockY cl k')) x) k + 1 else 0) :=
      Measurable.ite hex (hfg.add_const 1) measurable_const
    exact (measurable_from_nat (f := fun v : ℕ => (⟨min v (ng + 1),
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (ng + 2)))).comp hval
  have : {cl : ClockSpace (Fin 1) ng e.m | testMartingale_pat e gr r w cl k = p} =
      ⋂ x, (fun cl : ClockSpace (Fin 1) ng e.m =>
        testMartingale_pat e gr r w cl k x) ⁻¹' {p x} := by
    ext cl; simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun x => hx x (measurableSet_singleton _)

private theorem tm_sqRate_relabel (e : Removal) [e.IsRegular] (ν : Measure ℝ)
    (Φ : Finset e.Lab → (e.Lab → ℝ) → ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (s : ℝ) :
    clockSqRate (fun _ => ν) (fun A y _ => Φ (e.closed A) (y ∘ e.lab)) A y s =
      physSqRate ν Φ (e.closed A) (y ∘ e.lab) := by
  unfold clockSqRate physSqRate
  have hmap : Finset.univ \ e.closed A = Aᶜ.map e.lab.symm.toEmbedding := by
    ext c
    simp only [Removal.closed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_compl]
    constructor
    · intro h
      exact ⟨e.lab c, fun hc => h ⟨e.lab c, hc, by simp⟩, by simp⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      rw [e.lab.symm.injective hba] at hb
      exact ha hb
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : e.closed (insert a A) = insert (e.lab.symm a) (e.closed A) := by
    simp [Removal.closed, Finset.map_insert]
  have h2 : ∀ z, Function.update y a z ∘ e.lab =
      Function.update (y ∘ e.lab) (e.lab.symm a) z := fun z =>
    Function.update_comp_equiv y e.lab a z
  simp only [h1, h2, Equiv.coe_toEmbedding]

private theorem tm_avg_zero {N : ℕ} [NeZero N] {ncp : ℕ} (n : ℕ) (G : ℝ × ℝ → ℝ)
    (θ θ' : CopyIdx (Site N) ncp → ℝ) (𝒜 𝒜' : Finset (CopyIdx (Site N) ncp))
    (S : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ) :
    testMartingale_avg N n G 0 θ 𝒜 S = testMartingale_avg N n G 0 θ' 𝒜' S := rfl

/- The state of every closure pattern is unitary when the strengths are nonnegative. -/
private theorem tm_state_unit (e : Removal) [e.IsRegular] {w : e.Ω} (hσ : ∀ x, 0 ≤ e.str w x)
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    e.state w A y' ∈ unitaryGroup (Site e.N) ℂ :=
  (e.state_unitary hτ0 hτ1 hσ A y').1

private theorem tm_F_meas (e : Removal) [e.IsRegular] (w : e.Ω) (A : Finset (Fin e.m)) (n : ℕ)
    {G : ℝ × ℝ → ℝ} (hG : Measurable G) (i : Fin 3) (θ : CopyIdx (Site e.N) e.ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site e.N) e.ncp)) :
    Measurable fun y' : Fin e.m → ℝ =>
      testMartingale_avg e.N n G i θ 𝒜 (copyMatrix e.τ (e.closed A) (e.state w A y')) := by
  have hS : ∀ a c, Measurable fun y' : Fin e.m → ℝ =>
      copyMatrix e.τ (e.closed A) (e.state w A y') a c := fun a c =>
    tm_copyMatrix_meas e.τ (e.closed A) (fun i k => tm_state_meas e A i k (f := fun _ => w)
      (g := id) measurable_const measurable_id) a c
  exact tm_avg_meas (Q := Fin e.m → ℝ) n i (g := fun _ => G) (hG.comp measurable_snd) hS
    (θ := fun _ => θ) (fun _ => measurable_const) 𝒜

private theorem tm_F_bd (e : Removal) [e.IsRegular] {w : e.Ω} (hσ : ∀ x, 0 ≤ e.str w x) 
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {C₀ L : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : TorusDensity e.N C₀ L G) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ e.N) (i : Fin 3)
    {θ : CopyIdx (Site e.N) e.ncp → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (𝒜 : Finset (CopyIdx (Site e.N) e.ncp)) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) :
    0 ≤ testMartingale_avg e.N n G i θ 𝒜 (copyMatrix e.τ (e.closed A) (e.state w A y')) ∧
      testMartingale_avg e.N n G i θ 𝒜 (copyMatrix e.τ (e.closed A) (e.state w A y')) ≤
        Fintype.card (CopyIdx (Site e.N) e.ncp) * 64 :=
  tm_avg_bd i hG hn (copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.closed A)
    (tm_state_unit e hσ hτ0.le hτ1.le A y')) hθ 𝒜

/-- The bound `|κ| · 64` of the averaged functionals of the test on the copy labels `κ`
(§54.5 [inw:48.5]). -/
def testMartingale_Fb (e : Removal) : ℝ := (Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64

/-- The mean over the clocks of the row energy sum of the copy matrix at node `k`, averaged against
the kernel `G`, at the sample `w` (§54.5 [inw:48.5]). -/
def testMartingale_D (e : Removal) [IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)
    (n : ℕ) (G : ℝ × ℝ → ℝ) (k : ℕ) (w : e.Ω) : ℝ :=
  ∫ cl, testMartingale_avg e.N n G 0 (fun _ => 0) ∅
    (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k)))
    ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)

/-- The sum `Σ_{k<j} (h_k K D_k + 6 m² F² h_k²)` under the square root of the `L¹` bound of the
martingale term (§54.5 [inw:48.5]). -/
def testMartingale_A (e : Removal) [IsProbabilityMeasure e.shift] {ng : ℕ} (gr : GridNodes ng)
    (n : ℕ) (G : ℝ × ℝ → ℝ) (K : ℝ) (j : ℕ) (w : e.Ω) : ℝ :=
  ∑ k ∈ Finset.range j, (clockStep gr k * (K * testMartingale_D e gr n G k w) +
    6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2)

/-- The sum `Σ_{k<j} 3 m² F h_k²` added to the square root in the `L¹` bound of the martingale
term (§54.5 [inw:48.5]). -/
def testMartingale_C3 (e : Removal) {ng : ℕ} (gr : GridNodes ng) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, 3 * (e.m : ℝ) ^ 2 * testMartingale_Fb e * clockStep gr k ^ 2

/-- The variance bound at the sample `w` for the three averaged functionals against the kernel `G`
with constant `K`: whenever every argument is invertible, the squared jump rate of the copy matrix
is at most `K` times its row energy sum (§54.5 [inw:48.5]). -/
def testMartingale_jv (e : Removal) (n : ℕ) (G : ℝ × ℝ → ℝ) (K : ℝ) (w : e.Ω) : Prop :=
  ∀ θ0 : Site e.N → ℝ, (∀ x, 0 ≤ θ0 x ∧ θ0 x ≤ 1) →
    (∀ (A' : Finset (Site e.N × Fin e.ncp)) (y' : Site e.N × Fin e.ncp → ℝ),
      IsUnit (scatArg (physHam (e.ham w) (e.str w) A' y') (physAbsorb (e.str w) e.τ A')
        e.E 0).det) →
    ∀ (A : Finset (Site e.N × Fin e.ncp)) (y : Site e.N × Fin e.ncp → ℝ) (i : Fin 3),
    frSqRate (activeCopies (Finset.univ.filter fun x => e.str w x ≠ 0) A) e.shift
      (copyBeta e.τ e.ncp) (fun 𝒜' S' => testMartingale_avg e.N n G i (fun c => θ0 c.1) 𝒜' S')
      (copyMatrix e.τ A (physCopyState (e.ham w) (e.str w) e.τ A y e.E)) ≤
    K * testMartingale_avg e.N n G 0 (fun c => θ0 c.1)
      (activeCopies (Finset.univ.filter fun x => e.str w x ≠ 0) A)
      (copyMatrix e.τ A (physCopyState (e.ham w) (e.str w) e.τ A y e.E))

private theorem tm_dg_joint (e : Removal) [e.IsRegular] (n : ℕ) {G : ℝ × ℝ → ℝ} (hG : Measurable G)
    (A : Finset (Fin e.m)) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed A) (e.state p.1 A p.2)) := by
  have hS : ∀ a c, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      copyMatrix e.τ (e.closed A) (e.state p.1 A p.2) a c := fun a c =>
    tm_copyMatrix_meas e.τ (e.closed A) (fun i k => tm_state_meas e A i k
      (f := Prod.fst) (g := Prod.snd) measurable_fst measurable_snd) a c
  exact tm_avg_meas (Q := e.Ω × (Fin e.m → ℝ)) n 0 (g := fun _ => G)
    (hG.comp measurable_snd) hS (θ := fun _ => fun _ => 0) (fun _ => measurable_const) ∅

private theorem tm_dg_node (e : Removal) [e.IsRegular] {ng : ℕ} (n : ℕ) {G : ℝ × ℝ → ℝ}
    (hG : Measurable G)
    (w : e.Ω) (k : ℕ) :
    Measurable fun cl : ClockSpace (Fin 1) ng e.m => testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))) := by
  have h := e.grid_measurable (n := ng) (G := fun w A y' => testMartingale_avg e.N n G 0
    (fun _ => 0) ∅ (copyMatrix e.τ (e.closed A) (e.state w A y'))) (fun A => tm_dg_joint e n hG A) k
  have h2 := h.comp (measurable_prodMk_left (x := w) (α := e.Ω)
    (β := ClockSpace (Fin 1) ng e.m))
  exact h2

private theorem tm_wy_bound (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (w : e.Ω)
    (hσ : ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hac : e.shift ≪ volume) (n : ℕ) {C₀ L : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : TorusDensity e.N C₀ L G) (hn : (2 : ℝ) ^ n ≤ e.N) {K : ℝ} (hK : 0 ≤ K)
    (hjv : testMartingale_jv e n G K w)
    (i : Fin 3) {j : ℕ} (hj : j ≤ ng) :
    ∫ cl, |e.gridMart gr (fun k ω A y' => testMartingale_avg e.N n G i
          (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j (w, cl)|
        ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) ≤
      Real.sqrt (testMartingale_A e gr n G K j w) + testMartingale_C3 e gr j := by
  have hFb0 : (0 : ℝ) ≤ (Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64 := by positivity
  let F : ℕ → (Site e.N → Fin (ng + 2)) → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ :=
    fun k p A y' => testMartingale_avg e.N n G i (fun c => testMartingale_th gr C₅ k p c.1)
      (activeCopies (Finset.univ.filter fun x : Site e.N => e.str w x ≠ 0) (e.closed A))
      (copyMatrix e.τ (e.closed A) (e.state w A y'))
  have hFm : ∀ k p A, Measurable (F k p A) := fun k p A => tm_F_meas e w A n hG.meas i _ _
  have hFb : ∀ k p A y', |F k p A y'| ≤ (Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64 :=
    fun k p A y' => by
      have := tm_F_bd e hσ hτ0 hτ1 hncp hG hn i (θ := fun c => testMartingale_th gr C₅ k p c.1)
        (fun a => tm_th_mem gr hC₅ k p a.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => e.str w x ≠ 0) (e.closed A)) A y'
      rw [abs_of_nonneg this.1]; exact this.2
  have hℓ : ∀ (k : ℕ) (p : Site e.N → Fin (ng + 2)),
      MeasurableSet[clockPast (Fin 1) ng e.m k] {cl | testMartingale_pat e gr r w cl k = p} :=
    fun k p => tm_pat_fibre e gr r w k p
  let Γ : ℕ → ClockSpace (Fin 1) ng e.m → ℝ := fun k cl =>
    K * testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k)))
  have hΓm : ∀ k, Measurable (Γ k) := fun k => measurable_const.mul (tm_dg_node e n hG.meas w k)
  have hΓb : ∀ k cl, |Γ k cl| ≤ K * ((Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64) :=
    fun k cl => by
      have := tm_F_bd e hσ hτ0 hτ1 hncp hG hn 0 (θ := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
        ∅ (clockRung cl k) (clockY cl k)
      show |K * _| ≤ _
      rw [abs_of_nonneg (mul_nonneg hK this.1)]
      exact mul_le_mul_of_nonneg_left this.2 hK
  have hΓ : ∀ k cl, clockSqRate (fun _ => e.shift)
      (fun A y _ => F k (testMartingale_pat e gr r w cl k) A y) (clockRung cl k) (clockY cl k) 0 ≤
      Γ k cl := by
    intro k cl
    have hrate := tm_phys_rate (Removal.IsRegular.symm w) hσ hτ0 hτ1 hncp hac n G K
      (fun c => testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) c.1)
      (hjv (testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k))
        (fun x => tm_th_mem gr hC₅ k _ x))
      (e.closed (clockRung cl k)) (clockY cl k ∘ e.lab) i
    have hrel := tm_sqRate_relabel e e.shift
      (fun A' y'' => testMartingale_avg e.N n G i
        (fun c => testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => e.str w x ≠ 0) A')
        (copyMatrix e.τ A' (physCopyState (e.ham w) (e.str w) e.τ A' y'' e.E)))
      (clockRung cl k) (clockY cl k) 0
    exact hrel.le.trans (hrate.trans (le_of_eq
      (congrArg (fun t => K * t) (tm_avg_zero n G _ _ _ _ _))))
  have hmain := tm_mart_L1 (m := e.m) (n := ng) gr e.shift F hFb0 hFm hFb
    (fun k cl => testMartingale_pat e gr r w cl k) hℓ Γ hΓm hΓb hΓ j
  have hconv : Real.sqrt (∑ k ∈ Finset.range j, (clockStep gr k *
        ∫ cl, Γ k cl ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) +
          6 * (e.m : ℝ) ^ 2 * ((Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64) ^ 2 *
            clockStep gr k ^ 2)) +
        ∑ k ∈ Finset.range j, 3 * (e.m : ℝ) ^ 2 *
          ((Fintype.card (CopyIdx (Site e.N) e.ncp) : ℝ) * 64) *
          clockStep gr k ^ 2 = Real.sqrt (testMartingale_A e gr n G K j w) +
            testMartingale_C3 e gr j := by
    unfold testMartingale_A testMartingale_C3 testMartingale_D testMartingale_Fb
    simp only [Γ, integral_const_mul]
  rw [← hconv]
  refine le_trans (le_of_eq ?_) hmain
  refine integral_congr_ae (Filter.Eventually.of_forall fun cl => ?_)
  show |e.gridMart gr _ j (w, cl)| = _
  congr 1
  unfold Removal.gridMart
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k ≤ ng := (Finset.mem_range.1 hk).le.trans hj
  have hθ : (fun c : CopyIdx (Site e.N) e.ncp => e.gridScore gr C₅ r (w, cl) k c.1) =
      fun c => testMartingale_th gr C₅ k (testMartingale_pat e gr r w cl k) c.1 :=
    funext fun c => tm_score_pat e gr C₅ r w cl hkj c.1
  simp only [hθ]
  rfl

private theorem tm_grid_meas2 (e : Removal) {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {G : Z → e.Ω → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hG : ∀ A, Measurable fun p : Z × (e.Ω × (Fin e.m → ℝ)) => G p.1 p.2.1 A p.2.2) (k : ℕ) :
    Measurable fun p : Z × e.GridΩ n => G p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) := by
  have hr : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockRung ω k := by
    refine measurable_to_countable' fun A => ?_
    have h : (fun ω : ClockSpace (Fin 1) n e.m => clockRung ω k) ⁻¹' {A} =
        ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
      ext ω
      simp [Finset.ext_iff]
    rw [h]
    refine MeasurableSet.iInter fun a => ?_
    have hm := gridPast_le k _ (tm_mem_rung_meas (n := n) (m := e.m) le_rfl a)
    by_cases ha : a ∈ A
    · simpa only [ha, iff_true] using hm
    · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl
  have hG' : Measurable fun q : (Z × (e.Ω × (Fin e.m → ℝ))) × Finset (Fin e.m) =>
      G q.1.1 q.1.2.1 q.2 q.1.2.2 := measurable_from_prod_countable_left fun A => hG A
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (tm_y_meas k).mono (gridPast_le k) le_rfl
  have hc : Measurable fun p : Z × e.GridΩ n => p.2.2 := measurable_snd.comp measurable_snd
  exact hG'.comp ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (hY.comp hc))).prodMk (hr.comp hc))

private theorem tm_dgy_joint (e : Removal) [e.IsRegular] (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (A : Finset (Fin e.m)) :
    Measurable fun p : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      testMartingale_avg e.N n (gKer e.N n g p.1) 0 (fun _ => 0) ∅
        (copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2)) := by
  have hS : ∀ a c, Measurable fun p : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) =>
      copyMatrix e.τ (e.closed A) (e.state p.2.1 A p.2.2) a c := fun a c =>
    tm_copyMatrix_meas e.τ (e.closed A) (fun i k => tm_state_meas e A i k
      (f := fun p : (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ)) => p.2.1) (g := fun p => p.2.2)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)) a c
  exact tm_avg_meas (Q := (ℝ × ℝ) × (e.Ω × (Fin e.m → ℝ))) n 0
    (g := fun p => gKer e.N n g p.1) (tm_gKer_meas hg n |>.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) hS
    (θ := fun _ => fun _ => 0) (fun _ => measurable_const) ∅

variable {N : ℕ} [NeZero N] {ncp : ℕ}

private theorem tm_sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem tm_copy_energy {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (Site N × Fin ncp)) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (X : Site N → EuclideanSpace ℝ (Fin 5)) :
    ∑ a, cRowE (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1) a =
      ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 := by
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp A hS
  have hk : ∀ u v : EuclideanSpace ℝ (Fin 5), ‖u - v‖ ^ 2 = ∑ k, (u k - v k) ^ 2 := fun u v => by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have h1 : ∀ a : CopyIdx (Site N) ncp,
      cRowE (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1) a =
        ∑ l, ∑ k : Fin 5, ‖copyMatrix τ A S a l‖ ^ 2 * (X a.1 k - X l.1 k) ^ 2 := fun a => by
    rw [is_tm_cRowE_eq hU]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_sub_rev, hk, Finset.mul_sum]
  have h2 : ∑ a : CopyIdx (Site N) ncp, cRowE (copyMatrix τ A S)
      (fun c : CopyIdx (Site N) ncp => X c.1) a =
      ∑ k : Fin 5, dataEnergy (copyMatrix τ A S) (fun c : CopyIdx (Site N) ncp => X c.1 k) := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, tm_sum_comm3]
    rfl
  have h3 : ∑ i, ∑ j, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
      ∑ k : Fin 5, dataEnergy S (fun i : Site N => X i k) := by
    unfold dataEnergy
    have : ∀ i j : Site N, ‖S i j‖ ^ 2 * ‖X i - X j‖ ^ 2 =
        ∑ k : Fin 5, ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2 := fun i j => by
      rw [hk, Finset.mul_sum]
    simp only [this]
    exact tm_sum_comm3 (fun i j k => ‖S i j‖ ^ 2 * (X i k - X j k) ^ 2)
  rw [h2, h3]
  exact Finset.sum_congr rfl fun k _ => dataEnergy_copyMatrix hτ0 hτ1.le hncp A S
    (fun i : Site N => X i k)

private theorem tm_sphere_int {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (i j : Site N) :
    Integrable (fun x => ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2)
      (volume.restrict (torusBox N)) := by
  haveI := is_tm_box_finite N
  refine Integrable.of_bound (C := 64) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact
    (((jv_sphereTest_cont N R i).sub (jv_sphereTest_cont N R j)).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact tm_sphere_dist hR hRN x i j

private theorem tm_energy_x {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (A : Finset (Site N × Fin ncp)) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N) :
    ∫ x in torusBox N, ∑ a, cRowE (copyMatrix τ A S)
      (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) a ≤ transEnergy S := by
  haveI := is_tm_box_finite N
  obtain ⟨Cp, -, hpair⟩ := sphere_pair
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hR1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hint : ∀ i j : Site N, Integrable (fun x => ‖S i j‖ ^ 2 *
      ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x j‖ ^ 2) (volume.restrict (torusBox N)) :=
    fun i j => (tm_sphere_int hR hn i j).const_mul _
  simp only [tm_copy_energy hτ0 hτ1 hncp A hS]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  unfold transEnergy
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  have h1 := (hpair N (2 ^ n) hR1 hn i j).1
  have h2 : ∫ x in torusBox N, ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x j‖ ^ 2 ≤
      chordSq N i j := by
    refine h1.trans ?_
    refine (min_le_left _ _).trans (le_of_eq ?_)
    exact is_tm_siteVec_sq N i j
  by_cases hij : i = j
  · subst hij
    have : chordSq N i i = 0 := by rw [← is_tm_siteVec_sq]; simp
    rw [this] at h2
    have h0 : 0 ≤ ∫ x in torusBox N, ‖sphereTest N (2 ^ n) x i - sphereTest N (2 ^ n) x i‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h3 := le_antisymm h2 h0
    rw [h3, this]; simp
  · have : ‖(S - 1) i j‖ = ‖S i j‖ := by simp [Matrix.sub_apply, Matrix.one_apply_ne hij]
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

private theorem tm_dg_marg {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ N) {Sh : Matrix (CopyIdx (Site N) ncp) (CopyIdx (Site N) ncp) ℂ}
    (hU : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ) (θ : CopyIdx (Site N) ncp → ℝ)
    (𝒜 : Finset (CopyIdx (Site N) ncp)) :
    ∫ y in torusBox N, testMartingale_avg N n (gKer N n g y) 0 θ 𝒜 Sh =
      ∫ x in torusBox N, ∑ a, cRowE Sh
        (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) a := by
  haveI := is_tm_box_finite N
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  set φ : ℝ × ℝ → ℝ := fun x => ∑ a, cRowE Sh
    (fun c : CopyIdx (Site N) ncp => sphereTest N (2 ^ n) x c.1) a with hφ
  have hφm : Measurable φ := by
    have := tm_dg_meas (Q := ℝ × ℝ) (S := fun _ => Sh) (fun a c => measurable_const)
      (X := fun x l => sphereTest N (2 ^ n) x l.1)
      (fun l => (jv_sphereTest_cont N (2 ^ n) l.1).measurable)
    exact this
  have hφb : ∀ x, 0 ≤ φ x ∧ φ x ≤ Fintype.card (CopyIdx (Site N) ncp) * 64 := fun x =>
    tm_bound_dg hU (fun l a => tm_sphere_dist hR hn x l.1 a.1)
  have hfm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g q.1 q.2 * φ q.2 :=
    (tm_gKer_meas hg n).mul (hφm.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun y x : ℝ × ℝ => gKer N n g y x * φ x)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
    refine Integrable.of_bound (C := C₀ / L ^ 2 * (Fintype.card (CopyIdx (Site N) ncp) * 64))
      hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    have h1 := tm_gKer_bound hg n q.1 q.2
    have h2 := hφb q.2
    show ‖gKer N n g q.1 q.2 * φ q.2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact mul_le_mul h1.2 h2.2 h2.1 (le_trans h1.1 h1.2)
  show ∫ y in torusBox N, ∫ x in torusBox N, gKer N n g y x * φ x = ∫ x in torusBox N, φ x
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ y in torusBox N, gKer N n g y x * φ x = φ x
  rw [integral_mul_const, tm_gKer_marg hg n x, one_mul]

private theorem tm_trans_bd (e : Removal) [e.IsRegular] {w : e.Ω} (hσ : ∀ x, 0 ≤ e.str w x)
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    0 ≤ transEnergy (e.state w A y) ∧
      transEnergy (e.state w A y) ≤ (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) ?_, transEnergy_le (tm_state_unit e hσ hτ0 hτ1 A y)⟩
  rw [← is_tm_siteVec_sq]
  exact sq_nonneg _

private theorem tm_trans_meas (e : Removal) [e.IsRegular] (A : Finset (Fin e.m)) :
    Measurable fun p : e.Ω × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) :=
  (tm_entry_meas (fun i k => tm_state_meas e A i k measurable_fst measurable_snd)).2.2

private theorem tm_mix_nonneg {m : ℕ} (ν : Fin m → Measure ℝ)
    {G : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hG : ∀ A y, 0 ≤ G A y) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ clockMix ν G s := by
  unfold clockMix clockWeight
  have : 0 ≤ 1 - Real.exp (-s) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs); linarith
  exact Finset.sum_nonneg fun A _ => mul_nonneg (by positivity)
    (integral_nonneg fun y => hG A y)

/- The expected energy at node `k` of the grid: `∫ E_clock d(s_k) d law = V f̄(s_k)`. -/
private theorem tm_energy_node (e : Removal) [hreg : e.IsRegular]
    [hν : IsProbabilityMeasure e.shift]
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ} (g : GridNodes n) (k : ℕ) :
    Integrable (fun w => ∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
      ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) e.law ∧
    ∫ w, (∫ ω, transEnergy (e.state w (clockRung ω k) (clockY ω k))
      ∂(clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) ∂e.law =
      (e.N : ℝ) ^ 2 * e.energy (clockTime g k) := by
  have hb : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
    filter_upwards [e.str_nonneg] with w hw A y
    have h := tm_trans_bd e hw hτ0 hτ1 A y
    rw [abs_of_nonneg h.1]
    exact h.2
  have hm : Measurable fun ω : e.GridΩ n =>
      transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)) :=
    e.grid_measurable (G := fun w A y => transEnergy (e.state w A y)) (tm_trans_meas e) k
  have hint : Integrable (fun ω : e.GridΩ n =>
      transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k)))
      (e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := e.law)
      (ν := clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)).ae hb] with ω hω
    exact (Real.norm_eq_abs _).le.trans (hω _ _)
  refine ⟨hint.integral_prod_left, ?_⟩
  have h : ∫ ω, transEnergy (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k))
      ∂(e.law.prod (clockMeasure (ι := Fin 1) g fun _ : Fin e.m => e.shift)) =
      e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime g k) :=
    Removal.node_mean e hreg.mass hν g (tm_trans_meas e) hb k
  rw [← integral_prod _ hint, h]
  unfold Removal.energy
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne e.N))
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/- `𝔣 ≥ 0` and `f̄(s) ≤ 𝔣` on `[0, T]`. -/
private theorem tm_fsup (e : Removal) [hreg : e.IsRegular] [hν : IsProbabilityMeasure e.shift]
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ e.fsup T ∧ ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := by
  have hb : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
    filter_upwards [e.str_nonneg] with w hw A y
    have h := tm_trans_bd e hw hτ0 hτ1 A y
    rw [abs_of_nonneg h.1]
    exact h.2
  have hc : Continuous e.energy :=
    continuous_const.mul (Removal.mean_continuous e hreg.mass hν (tm_trans_meas e) hb)
  have hbdd : BddAbove (e.energy '' Set.Icc 0 T) := (isCompact_Icc.image hc).bddAbove
  have hle : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ e.fsup T := fun s hs =>
    le_csSup hbdd ⟨s, hs, rfl⟩
  have h0 : 0 ≤ e.energy 0 := by
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [e.str_nonneg] with w hw
    exact tm_mix_nonneg _ (fun A y => (tm_trans_bd e hw hτ0 hτ1 A y).1) le_rfl
  exact ⟨h0.trans (hle 0 ⟨le_rfl, hT⟩), hle⟩

private theorem tm_D_meas (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.Ω => testMartingale_D e gr n (gKer e.N n g p.1) k p.2 := by
  have h := tm_grid_meas2 e (n := ng) (G := fun y w A y' => testMartingale_avg e.N n
    (gKer e.N n g y) 0 (fun _ => 0) ∅ (copyMatrix e.τ (e.closed A) (e.state w A y')))
    (fun A => tm_dgy_joint e n hg A) k
  have hrearr : Measurable fun q : ((ℝ × ℝ) × e.Ω) × ClockSpace (Fin 1) ng e.m =>
      (q.1.1, (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 := h.comp hrearr
  exact (h2.stronglyMeasurable.integral_prod_right'
    (ν := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)).measurable

private theorem tm_D_bd (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {w : e.Ω} (hσ : ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {n : ℕ} {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity e.N C₀ L G)
    (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ) :
    0 ≤ testMartingale_D e gr n G k w ∧ testMartingale_D e gr n G k w ≤ testMartingale_Fb e := by
  have hb : ∀ cl : ClockSpace (Fin 1) ng e.m, 0 ≤ testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))) ∧
      testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))) ≤
        testMartingale_Fb e := fun cl =>
    tm_F_bd e hσ hτ0 hτ1 hncp hG hn 0 (θ := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) ∅
      (clockRung cl k) (clockY cl k)
  refine ⟨integral_nonneg fun cl => (hb cl).1, ?_⟩
  have := norm_integral_le_of_norm_le_const
    (μ := clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)
    (f := fun cl : ClockSpace (Fin 1) ng e.m => testMartingale_avg e.N n G 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k))))
    (C := testMartingale_Fb e)
    (Filter.Eventually.of_forall fun cl => by
      rw [Real.norm_of_nonneg (hb cl).1]; exact (hb cl).2)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

private theorem tm_amgm {a : ℝ} (ha : 0 ≤ a) {l : ℝ} (hl : 0 < l) :
    Real.sqrt a ≤ (a / l + l) / 2 := by
  have h1 := Real.sq_sqrt ha
  have h2 : 0 ≤ (Real.sqrt a - l) ^ 2 := sq_nonneg _
  rw [div_add' _ _ _ hl.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith [h1, h2]

private theorem tm_C3_nonneg (e : Removal) [e.IsRegular] {ng : ℕ} (gr : GridNodes ng) (j : ℕ) :
    0 ≤ testMartingale_C3 e gr j := by
  unfold testMartingale_C3 testMartingale_Fb
  exact Finset.sum_nonneg fun k _ => by
    have := is_tm_step_nonneg gr k
    positivity

private theorem tm_A_nonneg (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {w : e.Ω} (hσ : ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {n : ℕ} {C₀ L : ℝ} {G : ℝ × ℝ → ℝ} (hG : TorusDensity e.N C₀ L G)
    (hn : (2 : ℝ) ^ n ≤ e.N) {K : ℝ} (hK : 0 ≤ K) (j : ℕ) :
    0 ≤ testMartingale_A e gr n G K j w ∧
      testMartingale_A e gr n G K j w ≤ ∑ k ∈ Finset.range j,
        (clockStep gr k * (K * testMartingale_Fb e) +
          6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2) := by
  unfold testMartingale_A
  refine ⟨Finset.sum_nonneg fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_⟩
  · have h1 := is_tm_step_nonneg gr k
    have h2 := (tm_D_bd e gr hσ hτ0 hτ1 hncp hG hn k).1
    positivity
  · have h1 := is_tm_step_nonneg gr k
    have h2 := (tm_D_bd e gr hσ hτ0 hτ1 hncp hG hn k).2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK) h1
    linarith

private theorem tm_step1 (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng)
    {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ) (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) {K : ℝ} (hK : 0 ≤ K)
    (hjv : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ, testMartingale_jv e n (gKer e.N n g y) K w)
    (i : Fin 3) {j : ℕ} (hj : j ≤ ng) {l : ℝ} (hl : 0 < l) (y : ℝ × ℝ) :
    ∫ ω, |e.gridMart gr (fun k ω A y' => testMartingale_avg e.N n (gKer e.N n g y) i
          (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω| ∂(e.gridLaw hν gr) ≤
      ∫ w, ((testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
        testMartingale_C3 e gr j) ∂e.law := by
  have hgy := tm_gKer_density hg n y
  set Ψ : e.Ω → ℝ := fun w => (testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
    testMartingale_C3 e gr j with hΨ
  have hC3 := tm_C3_nonneg e gr j
  have hΨm : Measurable Ψ := by
    have hD : ∀ k, Measurable fun w : e.Ω => testMartingale_D e gr n (gKer e.N n g y) k w :=
      fun k => (tm_D_meas e gr n hg k).comp (measurable_prodMk_left (x := y))
    have hA : Measurable fun w : e.Ω => testMartingale_A e gr n (gKer e.N n g y) K j w := by
      unfold testMartingale_A
      exact Finset.measurable_sum _ fun k _ =>
        (measurable_const.mul (measurable_const.mul (hD k))).add measurable_const
    exact ((hA.div_const l).add_const l |>.div_const 2).add_const _
  set Amax := ∑ k ∈ Finset.range j, (clockStep gr k * (K * testMartingale_Fb e) +
    6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2) with hAmax
  have hΨ0 : ∀ᵐ w ∂e.law, 0 ≤ Ψ w ∧ Ψ w ≤ (Amax / l + l) / 2 + testMartingale_C3 e gr j := by
    filter_upwards [hlaw] with w hw
    have hA := tm_A_nonneg e gr hw hτ0 hτ1 hncp hgy hn hK j
    refine ⟨by simp only [hΨ]; have := hA.1; positivity, ?_⟩
    simp only [hΨ]
    have : testMartingale_A e gr n (gKer e.N n g y) K j w / l ≤ Amax / l :=
      div_le_div_of_nonneg_right hA.2 hl.le
    linarith
  have hΨi : Integrable Ψ e.law := by
    refine Integrable.of_bound (C := (Amax / l + l) / 2 + testMartingale_C3 e gr j)
      hΨm.aestronglyMeasurable ?_
    filter_upwards [hΨ0] with w hw
    rw [Real.norm_of_nonneg hw.1]; exact hw.2
  by_cases hI : Integrable (fun ω : e.GridΩ ng => |e.gridMart gr (fun k ω A y' =>
      testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
        (activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.closed A))
        (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω|) (e.gridLaw hν gr)
  · have hgl : e.gridLaw hν gr =
        e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
    rw [hgl] at hI ⊢
    rw [integral_prod _ hI]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => integral_nonneg
      fun cl => abs_nonneg _) hΨi ?_
    filter_upwards [hlaw, hjv] with w hw hjw
    have hmain := tm_wy_bound e gr hC₅ r w hw hτ0 hτ1 hncp hac n hgy hn hK (hjw y) i hj
    refine hmain.trans ?_
    have hA := (tm_A_nonneg e gr hw hτ0 hτ1 hncp hgy hn hK j).1
    have := tm_amgm hA hl
    show _ ≤ (testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
      testMartingale_C3 e gr j
    linarith
  · rw [integral_undef hI]
    exact integral_nonneg_of_ae (hΨ0.mono fun w hw => hw.1)

private theorem tm_trans_clock_meas (e : Removal) [e.IsRegular] {ng : ℕ} (w : e.Ω) (k : ℕ) :
    Measurable fun cl : ClockSpace (Fin 1) ng e.m =>
      transEnergy (e.state w (clockRung cl k) (clockY cl k)) := by
  have h := e.grid_measurable (n := ng) (G := fun w A y => transEnergy (e.state w A y))
    (tm_trans_meas e) k
  have h2 := h.comp (measurable_prodMk_left (x := w) (α := e.Ω)
    (β := ClockSpace (Fin 1) ng e.m))
  exact h2

private theorem tm_Dy (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift] {ng : ℕ}
    (gr : GridNodes ng) {w : e.Ω} (hσ : ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) {n : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g)
    (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ) :
    ∫ y in torusBox e.N, testMartingale_D e gr n (gKer e.N n g y) k w ≤
      ∫ cl, transEnergy (e.state w (clockRung cl k) (clockY cl k))
        ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := by
  haveI := is_tm_box_finite e.N
  set H : (ℝ × ℝ) → ClockSpace (Fin 1) ng e.m → ℝ := fun y cl =>
    testMartingale_avg e.N n (gKer e.N n g y) 0 (fun _ => 0) ∅
      (copyMatrix e.τ (e.closed (clockRung cl k)) (e.state w (clockRung cl k) (clockY cl k)))
    with hH
  have hHm : Measurable fun q : (ℝ × ℝ) × ClockSpace (Fin 1) ng e.m => H q.1 q.2 := by
    have h := tm_grid_meas2 e (n := ng) (G := fun y w A y' => testMartingale_avg e.N n
      (gKer e.N n g y) 0 (fun _ => 0) ∅ (copyMatrix e.τ (e.closed A) (e.state w A y')))
      (fun A => tm_dgy_joint e n hg A) k
    have h2 := h.comp (f := fun q : (ℝ × ℝ) × ClockSpace (Fin 1) ng e.m => (q.1, (w, q.2)))
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact h2
  have hHb : ∀ y cl, 0 ≤ H y cl ∧ H y cl ≤ testMartingale_Fb e := fun y cl =>
    tm_F_bd e hσ hτ0 hτ1 hncp (tm_gKer_density hg n y) hn 0 (θ := fun _ => 0)
      (fun _ => ⟨le_rfl, zero_le_one⟩) ∅ (clockRung cl k) (clockY cl k)
  have hint : Integrable (Function.uncurry H) ((volume.restrict (torusBox e.N)).prod
      (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) := by
    refine Integrable.of_bound (C := testMartingale_Fb e) hHm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    show ‖H q.1 q.2‖ ≤ _
    rw [Real.norm_of_nonneg (hHb q.1 q.2).1]; exact (hHb q.1 q.2).2
  have hswap := integral_integral_swap hint
  show ∫ y in torusBox e.N, ∫ cl, H y cl ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)
    ≤ _
  rw [hswap]
  have hTm := tm_trans_clock_meas e (ng := ng) w k
  have hTi : Integrable (fun cl : ClockSpace (Fin 1) ng e.m =>
      transEnergy (e.state w (clockRung cl k) (clockY cl k)))
      (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := by
    refine Integrable.of_bound (C := (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2))
      hTm.aestronglyMeasurable (Filter.Eventually.of_forall fun cl => ?_)
    have := tm_trans_bd e hσ hτ0.le hτ1.le (clockRung cl k) (clockY cl k)
    rw [Real.norm_of_nonneg this.1]; exact this.2
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun cl =>
    integral_nonneg fun y => (hHb y cl).1) hTi (Filter.Eventually.of_forall fun cl => ?_)
  have hU := copyMatrix_mem_unitaryGroup hτ0 hτ1.le hncp (e.closed (clockRung cl k))
    (tm_state_unit e hσ hτ0.le hτ1.le (clockRung cl k) (clockY cl k))
  have h1 := tm_dg_marg hg hn hU (fun _ => 0) ∅
  have h2 := tm_energy_x hτ0 hτ1 hncp (e.closed (clockRung cl k))
    (tm_state_unit e hσ hτ0.le hτ1.le (clockRung cl k) (clockY cl k)) hn
  exact h1.le.trans h2

private theorem tm_Dint (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {ng : ℕ} (gr : GridNodes ng) {n : ℕ} {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) {T : ℝ}
    (hT : 0 ≤ T) (hfit : clockTime gr ng = T) {k : ℕ} (hk : k ≤ ng) :
    ∫ y in torusBox e.N, ∫ w, testMartingale_D e gr n (gKer e.N n g y) k w ∂e.law ≤
      (e.N : ℝ) ^ 2 * e.fsup T := by
  haveI := is_tm_box_finite e.N
  have hDm := tm_D_meas e gr n hg k
  have hint : Integrable (Function.uncurry fun (y : ℝ × ℝ) (w : e.Ω) =>
      testMartingale_D e gr n (gKer e.N n g y) k w)
      ((volume.restrict (torusBox e.N)).prod e.law) := by
    refine Integrable.of_bound (C := testMartingale_Fb e) hDm.aestronglyMeasurable ?_
    have hae : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ,
        ‖testMartingale_D e gr n (gKer e.N n g y) k w‖ ≤ testMartingale_Fb e := by
      filter_upwards [hlaw] with w hw y
      have := tm_D_bd e gr hw hτ0 hτ1 hncp (tm_gKer_density hg n y) hn k
      rw [Real.norm_of_nonneg this.1]; exact this.2
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
      (ν := e.law)).ae hae] with q hq
    exact hq q.1
  rw [integral_integral_swap hint]
  have hnode := tm_energy_node e hτ0.le hτ1.le gr k
  have hfs := tm_fsup e hτ0.le hτ1.le hT
  have hk0 := tm_time_nonneg gr k
  have hkT : clockTime gr k ≤ T := hfit ▸ is_tm_time_mono gr hk
  calc _ ≤ ∫ w, (∫ cl, transEnergy (e.state w (clockRung cl k) (clockY cl k))
        ∂(clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift)) ∂e.law := by
        refine integral_mono_of_nonneg ?_ hnode.1 ?_
        · filter_upwards [hlaw] with w hw
          exact integral_nonneg fun y =>
            (tm_D_bd e gr hw hτ0 hτ1 hncp (tm_gKer_density hg n y) hn k).1
        · filter_upwards [hlaw] with w hw
          exact tm_Dy e gr hw hτ0 hτ1 hncp hg hn k
    _ = (e.N : ℝ) ^ 2 * e.energy (clockTime gr k) := hnode.2
    _ ≤ (e.N : ℝ) ^ 2 * e.fsup T :=
        mul_le_mul_of_nonneg_left (hfs.2 _ ⟨hk0, hkT⟩) (by positivity)

private theorem tm_box_vol (N : ℕ) :
    (volume.restrict (torusBox N)).real Set.univ = (N : ℝ) ^ 2 := by
  rw [measureReal_def, Measure.restrict_apply_univ, torusBox, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico]
  simp [← ENNReal.ofReal_mul, sq]

private theorem tm_D_int (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {ng : ℕ} (gr : GridNodes ng) {n : ℕ} {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N) (k : ℕ) :
    Integrable (fun p : (ℝ × ℝ) × e.Ω => testMartingale_D e gr n (gKer e.N n g p.1) k p.2)
      ((volume.restrict (torusBox e.N)).prod e.law) := by
  haveI := is_tm_box_finite e.N
  refine Integrable.of_bound (C := testMartingale_Fb e)
    (tm_D_meas e gr n hg k).aestronglyMeasurable ?_
  have hae : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ,
      ‖testMartingale_D e gr n (gKer e.N n g y) k w‖ ≤ testMartingale_Fb e := by
    filter_upwards [hlaw] with w hw y
    have := tm_D_bd e gr hw hτ0 hτ1 hncp (tm_gKer_density hg n y) hn k
    rw [Real.norm_of_nonneg this.1]; exact this.2
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume.restrict (torusBox e.N))
    (ν := e.law)).ae hae] with q hq
  exact hq q.1

private theorem tm_global (e : Removal) [e.IsRegular] [hν : IsProbabilityMeasure e.shift]
    [hfin : IsFiniteMeasure e.law] (hmass : e.law.real Set.univ ≤ 1)
    (hlaw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ e.str w x) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    (hac : e.shift ≪ volume) {ng : ℕ} (gr : GridNodes ng) {C₅ : ℝ} (hC₅ : 0 ≤ C₅) (r : ℝ → ℝ)
    (n : ℕ) {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity e.N C₀ L g) (hn : (2 : ℝ) ^ n ≤ e.N)
    {K : ℝ} (hK : 0 ≤ K)
    (hjv : ∀ᵐ w ∂e.law, ∀ y : ℝ × ℝ, testMartingale_jv e n (gKer e.N n g y) K w)
    (i : Fin 3) {j : ℕ} (hj : j ≤ ng) {T : ℝ} (hT : 0 ≤ T) (hfit : clockTime gr ng = T)
    {l : ℝ} (hl : 0 < l) :
    e.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e.gridMart gr (fun k ω A y' =>
        testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω|) ≤
      ((K * T * e.fsup T + ∑ k ∈ Finset.range j,
        6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2) / l + l) / 2 +
        testMartingale_C3 e gr j := by
  haveI := is_tm_box_finite e.N
  have hC3 := tm_C3_nonneg e gr j
  have hFb : 0 ≤ testMartingale_Fb e := by unfold testMartingale_Fb; positivity
  set c₂ : ℝ := ∑ k ∈ Finset.range j,
    6 * (e.m : ℝ) ^ 2 * testMartingale_Fb e ^ 2 * clockStep gr k ^ 2 with hc₂
  have hc₂0 : 0 ≤ c₂ := Finset.sum_nonneg fun k _ => by
    have := is_tm_step_nonneg gr k
    positivity
  set Cst : ℝ := (c₂ / l + l) / 2 + testMartingale_C3 e gr j with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set a : ℕ → ℝ := fun k => clockStep gr k * K / (2 * l) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := is_tm_step_nonneg gr k
    simp only [ha]; positivity
  set D : ℕ → (ℝ × ℝ) × e.Ω → ℝ := fun k p =>
    testMartingale_D e gr n (gKer e.N n g p.1) k p.2 with hD
  set Ψ : (ℝ × ℝ) → e.Ω → ℝ := fun y w =>
    (testMartingale_A e gr n (gKer e.N n g y) K j w / l + l) / 2 +
      testMartingale_C3 e gr j with hΨ
  have hΨeq : ∀ p : (ℝ × ℝ) × e.Ω, Ψ p.1 p.2 =
      (∑ k ∈ Finset.range j, a k * D k p) + Cst := by
    intro p
    have hA : testMartingale_A e gr n (gKer e.N n g p.1) K j p.2 =
        (∑ k ∈ Finset.range j, clockStep gr k * (K * D k p)) + c₂ := by
      unfold testMartingale_A
      rw [Finset.sum_add_distrib]
    have hB : ∑ k ∈ Finset.range j, a k * D k p =
        (∑ k ∈ Finset.range j, clockStep gr k * (K * D k p)) / (2 * l) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ha]
      field_simp
    show (testMartingale_A e gr n (gKer e.N n g p.1) K j p.2 / l + l) / 2 +
      testMartingale_C3 e gr j = _
    rw [hA, hB]
    generalize (∑ k ∈ Finset.range j, clockStep gr k * (K * D k p)) = S
    simp only [hCst]
    field_simp
    ring
  set P := (volume.restrict (torusBox e.N)).prod e.law with hP
  have hΨi : Integrable (fun p : (ℝ × ℝ) × e.Ω => Ψ p.1 p.2) P := by
    have : (fun p : (ℝ × ℝ) × e.Ω => Ψ p.1 p.2) =
        fun p => (∑ k ∈ Finset.range j, a k * D k p) + Cst := funext hΨeq
    rw [this]
    exact (integrable_finsetSum _ fun k _ =>
      (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k).const_mul (a k)).add (integrable_const _)
  have hJint : Integrable (fun y : ℝ × ℝ => ∫ w, Ψ y w ∂e.law)
      (volume.restrict (torusBox e.N)) := hΨi.integral_prod_left
  have hIJ : ∀ y : ℝ × ℝ, ∫ ω, |e.gridMart gr (fun k ω A y' =>
        testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω| ∂(e.gridLaw hν gr) ≤
      ∫ w, Ψ y w ∂e.law := fun y =>
    tm_step1 e hlaw hτ0 hτ1 hncp hac gr hC₅ r n hg hn hK hjv i hj hl y
  have hmono := integral_mono_of_nonneg (μ := volume.restrict (torusBox e.N))
    (f := fun y : ℝ × ℝ => ∫ ω, |e.gridMart gr (fun k ω A y' =>
        testMartingale_avg e.N n (gKer e.N n g y) i (fun c => e.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e.N => e.str ω.1 x ≠ 0) (e.closed A))
          (copyMatrix e.τ (e.closed A) (e.state ω.1 A y'))) j ω| ∂(e.gridLaw hν gr))
    (Filter.Eventually.of_forall fun y => integral_nonneg fun ω => abs_nonneg _) hJint
    (Filter.Eventually.of_forall hIJ)
  have hPint : ∫ y in torusBox e.N, ∫ w, Ψ y w ∂e.law = ∫ p, Ψ p.1 p.2 ∂P :=
    (integral_prod (fun p : (ℝ × ℝ) × e.Ω => Ψ p.1 p.2) hΨi).symm
  have hPuniv : P.real Set.univ = (e.N : ℝ) ^ 2 * e.law.real Set.univ := by
    have h := Measure.prod_prod (μ := volume.restrict (torusBox e.N)) (ν := e.law)
      Set.univ Set.univ
    rw [Set.univ_prod_univ] at h
    rw [measureReal_def, hP, h, ENNReal.toReal_mul, ← tm_box_vol e.N]
    rfl
  have hsum : ∫ p, Ψ p.1 p.2 ∂P =
      (∑ k ∈ Finset.range j, a k * ∫ p, D k p ∂P) + Cst * P.real Set.univ := by
    have : (fun p : (ℝ × ℝ) × e.Ω => Ψ p.1 p.2) =
        fun p => (∑ k ∈ Finset.range j, a k * D k p) + Cst := funext hΨeq
    rw [this, integral_add (integrable_finsetSum _ fun k _ =>
      (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k).const_mul (a k)) (integrable_const _),
      integral_finsetSum _ fun k _ => (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k).const_mul (a k),
      integral_const, smul_eq_mul]
    simp only [integral_const_mul]
    ring
  have hDk : ∀ k ∈ Finset.range j, ∫ p, D k p ∂P ≤ (e.N : ℝ) ^ 2 * e.fsup T := fun k hk => by
    have h := tm_Dint e hlaw hτ0 hτ1 hncp gr hg hn hT hfit
      (Nat.le_of_lt ((Finset.mem_range.1 hk).trans_le hj))
    rw [hP, integral_prod _ (tm_D_int e hlaw hτ0 hτ1 hncp gr hg hn k)]
    exact h
  have hfs := tm_fsup e hτ0.le hτ1.le hT
  have hN2 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have := Nat.cast_pos (α := ℝ).2 (NeZero.pos e.N); positivity
  have hlaw0 : 0 ≤ e.law.real Set.univ := measureReal_nonneg
  have hsteps : ∑ k ∈ Finset.range j, clockStep gr k ≤ T := by
    have h0 : clockTime gr 0 = 0 := by
      simp only [clockTime, Nat.zero_le, dite_eq_left]; exact gr.time_zero
    have := tm_sum_step gr (Nat.zero_le j)
    rw [← Finset.range_eq_Ico, h0, sub_zero] at this
    rw [this]
    exact hfit ▸ is_tm_time_mono gr hj
  have hsuma : ∑ k ∈ Finset.range j, a k ≤ K * T / (2 * l) := by
    simp only [ha]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    calc _ ≤ T * K := mul_le_mul_of_nonneg_right hsteps hK
      _ = K * T := mul_comm _ _
  have hfin1 : ∫ p, Ψ p.1 p.2 ∂P ≤ (e.N : ℝ) ^ 2 * (K * T * e.fsup T / (2 * l) + Cst) := by
    rw [hsum, hPuniv]
    have h1 : ∑ k ∈ Finset.range j, a k * ∫ p, D k p ∂P ≤
        ∑ k ∈ Finset.range j, a k * ((e.N : ℝ) ^ 2 * e.fsup T) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hDk k hk) (ha0 k)
    rw [← Finset.sum_mul] at h1
    have h2 : (∑ k ∈ Finset.range j, a k) * ((e.N : ℝ) ^ 2 * e.fsup T) ≤
        K * T / (2 * l) * ((e.N : ℝ) ^ 2 * e.fsup T) :=
      mul_le_mul_of_nonneg_right hsuma (mul_nonneg hN2.le hfs.1)
    have h3 : Cst * ((e.N : ℝ) ^ 2 * e.law.real Set.univ) ≤ Cst * (e.N : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left hmass hN2.le]) hCst0
    have h4 : K * T / (2 * l) * ((e.N : ℝ) ^ 2 * e.fsup T) =
        (e.N : ℝ) ^ 2 * (K * T * e.fsup T / (2 * l)) := by ring
    nlinarith
  unfold Removal.cAvg
  simp only [Set.indicator_univ]
  rw [inv_mul_le_iff₀ hN2]
  refine hmono.trans ?_
  rw [hPint]
  refine hfin1.trans (le_of_eq ?_)
  simp only [hCst]
  field_simp
  ring

private theorem tm_sumsq_le {ng : ℕ} (gr : GridNodes ng) {T h₀ : ℝ} (hfit : GridFits gr h₀ T)
    {j : ℕ} (hj : j ≤ ng) (hh₀ : 0 ≤ h₀) {A : ℝ} (hA : 0 ≤ A) :
    ∑ k ∈ Finset.range j, A * clockStep gr k ^ 2 ≤ A * h₀ * T := by
  have h1 : ∀ k ∈ Finset.range j, A * clockStep gr k ^ 2 ≤ A * h₀ * clockStep gr k := fun k hk => by
    have hk0 := is_tm_step_nonneg gr k
    have hk1 := hfit.1 k ((Finset.mem_range.1 hk).trans_le hj)
    calc A * clockStep gr k ^ 2 = A * (clockStep gr k * clockStep gr k) := by ring
      _ ≤ A * (h₀ * clockStep gr k) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1 hk0) hA
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 : 0 ≤ A * h₀ := mul_nonneg hA hh₀
  exact mul_le_mul_of_nonneg_left (is_tm_steps_le gr hfit.2 hj) h2

private theorem tm_young {P c c' η : ℝ} (hP : 0 ≤ P) (hc : c ≤ (η / 2) ^ 2)
    (hc' : c' ≤ η / 2) (hη : 0 < η) :
    ∃ l : ℝ, 0 < l ∧ ((P + c) / l + l) / 2 + c' ≤ Real.sqrt P + η := by
  have hpos : 0 < P + (η / 2) ^ 2 := by positivity
  refine ⟨Real.sqrt (P + (η / 2) ^ 2), Real.sqrt_pos.2 hpos, ?_⟩
  set l := Real.sqrt (P + (η / 2) ^ 2) with hl
  have hl2 : l ^ 2 = P + (η / 2) ^ 2 := Real.sq_sqrt hpos.le
  have hl0 : 0 < l := Real.sqrt_pos.2 hpos
  have h1 : (P + c) / l ≤ l := by
    rw [div_le_iff₀ hl0]
    nlinarith
  have h2 : l ≤ Real.sqrt P + η / 2 := by
    rw [hl]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hP, Real.sqrt_nonneg P]
  linarith
end

/-! ### The smoothed martingale cost -/

/-- The smoothed martingale cost. -/
theorem test_martingale {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig → 0 < Astar →
    ∀ T : ℝ, 0 < T → 0 < τ → τ < 1 →
    ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ N → ∀ g : ℝ × ℝ → ℝ, TorusDensity N C₀ L g →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ e' : Removal, e'.IsRegular → e'.χ = χ → e'.N = N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp →
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (C₅ : ℝ), 0 ≤ C₅ → ∀ (r : ℝ → ℝ) (j : ℕ), j ≤ ng →
      let 𝒜c := fun (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) =>
        activeCopies (Finset.univ.filter fun x : Site e'.N => e'.str ω.1 x ≠ 0) (e'.closed A)
      let Shc := fun (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) (y' : Fin e'.m → ℝ) =>
        copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y')
      let th := fun (ω : e'.GridΩ ng) (k : ℕ) (c : CopyIdx (Site e'.N) e'.ncp) =>
        e'.gridScore gr C₅ r ω k c.1
      let bound := C * (2 ^ n / L) * Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T)
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun _ ω A y' =>
          testAt e'.N n g y fun X => ∑ a, cRowE (Shc ω A y') (fun c => X c.1) a) j ω|) ≤
          bound + η ∧
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun k ω A y' =>
          testAt e'.N n g y fun X =>
            scoreV0 (𝒜c ω A) (Shc ω A y') (fun c => X c.1) (th ω k)) j ω|) ≤ bound + η ∧
      e'.cAvg hν gr (fun _ => Set.univ) (fun y => fun ω => |e'.gridMart gr (fun k ω A y' =>
          testAt e'.N n g y fun X =>
            scoreV1and (𝒜c ω A) (Shc ω A y') (fun c => X c.1) (th ω k)) j ω|) ≤ bound + η := by
  obtain ⟨c₀, Cjv, hc₀, hCjv, hjvm⟩ := tm_jump_variance hχ C₀ hC₀
  refine ⟨Real.sqrt Cjv, Real.sqrt_pos.2 hCjv, ?_⟩
  intro N _ sig Astar τ hsig hAstar T hT hτ0 hτ1 n L hnL hLN g hg η hη
  refine ⟨⌈1 / (c₀ * (Astar / sig))⌉₊ + 1, fun e' hreg hχe hN hsig' hAs hτe hncp => ?_⟩
  subst hχe hN hsig' hAs hτe
  have hncp0 : 0 < e'.ncp := by omega
  have hncpR : (0 : ℝ) < e'.ncp := Nat.cast_pos.2 hncp0
  have hν := e'.shift_isProb hχ
  have hβ : 0 < copyBeta e'.τ e'.ncp := div_pos (by linarith) hncpR
  have hΛ : 0 < e'.Astar / e'.sig := div_pos hAstar hsig
  have hratio : copyBeta e'.τ e'.ncp / (e'.Astar / e'.sig) ≤ c₀ := by
    have h1 : 1 / (c₀ * (e'.Astar / e'.sig)) ≤ (e'.ncp : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    rw [div_le_iff₀ (mul_pos hc₀ hΛ)] at h1
    unfold copyBeta
    rw [div_le_iff₀ hΛ, div_le_iff₀ hncpR]
    nlinarith
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hL0 : 0 < L := lt_of_lt_of_le hR hnL
  have hn : (2 : ℝ) ^ n ≤ e'.N := hnL.trans hLN
  set K : ℝ := Cjv * bRL (2 ^ n) L with hKdef
  have hK : 0 ≤ K := by
    have h1 : 0 ≤ Real.log (L / 2 ^ n) := Real.log_nonneg ((one_le_div hR).2 hnL)
    unfold bRL at hKdef
    rw [hKdef]
    positivity
  have hFb : 0 ≤ testMartingale_Fb e' := by unfold testMartingale_Fb; positivity
  set P1 : ℝ := 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2 * T + 1 with hP1
  set P2 : ℝ := 3 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' * T + 1 with hP2
  have hP1p : 0 < P1 := by rw [hP1]; positivity
  have hP2p : 0 < P2 := by rw [hP2]; positivity
  refine ⟨hν, min ((η / 2) ^ 2 / P1) ((η / 2) / P2), lt_min (by positivity) (by positivity), ?_⟩
  intro ng gr hfit C₅ hC₅ r j hj
  intro 𝒜c Shc th bound
  have hac : e'.shift ≪ volume :=
    jv_shift_ac e'.χ (e'.Astar / e'.sig) (Real.toNNReal_pos.mpr hβ).ne'
  have hjv : ∀ᵐ w ∂e'.law, ∀ y : ℝ × ℝ, testMartingale_jv e' n (gKer e'.N n g y) K w := by
    filter_upwards [e'.str_nonneg] with w hw y θ0 hθ0 hinv A y' i
    have hU := tm_state_unitary (Removal.IsRegular.symm w) hw hτ0 hτ1.le (hinv A y')
    exact hjvm e'.N e'.ncp hncp0 e'.τ (e'.Astar / e'.sig) hτ0 hτ1 hΛ hratio A _ _ hU.1 hU.2 n L
      hnL hLN _ (tm_gKer_density hg n y) θ0 hθ0 i
  have hfs := tm_fsup e' hτ0.le hτ1.le hT.le
  have hh₀ : 0 ≤ min ((η / 2) ^ 2 / P1) ((η / 2) / P2) := le_min (by positivity) (by positivity)
  have hc₂ : ∑ k ∈ Finset.range j, 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2 *
      clockStep gr k ^ 2 ≤ (η / 2) ^ 2 := by
    have h1 := tm_sumsq_le gr hfit hj hh₀ (A := 6 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e' ^ 2)
      (by positivity)
    refine h1.trans ?_
    have h2 : min ((η / 2) ^ 2 / P1) ((η / 2) / P2) ≤ (η / 2) ^ 2 / P1 := min_le_left _ _
    rw [le_div_iff₀ hP1p] at h2
    nlinarith
  have hc₃ : testMartingale_C3 e' gr j ≤ η / 2 := by
    unfold testMartingale_C3
    have h1 := tm_sumsq_le gr hfit hj hh₀ (A := 3 * (e'.m : ℝ) ^ 2 * testMartingale_Fb e')
      (by positivity)
    refine h1.trans ?_
    have h2 : min ((η / 2) ^ 2 / P1) ((η / 2) / P2) ≤ (η / 2) / P2 := min_le_right _ _
    rw [le_div_iff₀ hP2p] at h2
    nlinarith
  have hP : 0 ≤ K * T * e'.fsup T := mul_nonneg (mul_nonneg hK hT.le) hfs.1
  obtain ⟨l, hl, hlb⟩ := tm_young hP hc₂ hc₃ hη
  have hbd : Real.sqrt (K * T * e'.fsup T) = Real.sqrt Cjv * (2 ^ n / L) *
      Real.sqrt ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T) := by
    have : K * T * e'.fsup T = Cjv * (2 ^ n / L) ^ 2 *
        ((1 + Real.log (L / 2 ^ n)) * T * e'.fsup T) := by
      rw [hKdef]; unfold bRL; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul hCjv.le, Real.sqrt_sq (by positivity)]
  have fin : ∀ i : Fin 3, e'.cAvg hν gr (fun _ => Set.univ)
      (fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => |e'.gridMart gr
        (fun (k : ℕ) (ω : e'.GridΩ ng) (A : Finset (Fin e'.m)) (y' : Fin e'.m → ℝ) =>
          testMartingale_avg e'.N n (gKer e'.N n g y) i (fun c => e'.gridScore gr C₅ r ω k c.1)
          (activeCopies (Finset.univ.filter fun x : Site e'.N => e'.str ω.1 x ≠ 0) (e'.closed A))
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))) j ω|) ≤ bound + η := by
    intro i
    have h := tm_global e' e'.law_real_le_one e'.str_nonneg hτ0 hτ1 hncp0 hac gr hC₅ r n hg hn hK
      hjv i hj hT.le hfit.2 hl
    refine h.trans (hlb.trans (le_of_eq ?_))
    rw [hbd]
  exact ⟨fin 0, fin 1, fin 2⟩

end AndersonEdge
