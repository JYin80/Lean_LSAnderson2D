module

public import Anderson2D.Variation.FirstVariation
public import Anderson2D.Profiles.GridExp
public import Anderson2D.Profiles.Sphere

/-!
# Variance after spatial averaging, (42.12)

The squared frozen jump rate of a copy functional, the Hilbert test acting on a functional of
the sphere data, and the bound `Γ_fr(A) ≤ C b_{R,L} d_g` for the averaged energy and the two
scored variations with the Hilbert test data.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling

/-- The squared frozen jump rate `Γ_fr` of a copy functional. -/
def frSqRate {κ : Type*} [Fintype κ] [DecidableEq κ] (𝒜 : Finset κ) (ν : Measure ℝ) (β : ℝ)
    (V : Finset κ → Matrix κ κ ℂ → ℝ) (S : Matrix κ κ ℂ) : ℝ :=
  ∑ b ∈ 𝒜, ∫ y, (V (𝒜.erase b) (redheffer S b (closePhase β y)) - V 𝒜 S) ^ 2 ∂ν

/-- The Hilbert test `X'_{n,y}` acting on a functional of the sphere data: its average against
`G_{n,y}`. -/
def testAt (N : ℕ) [NeZero N] (n : ℕ) (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) : ℝ :=
  ∫ x in torusBox N, gKer N n g y x * Φ (sphereTest N (2 ^ n) x)

/-! ### Entries of `Y = SXS* − X` as vectors of `F × F` with the Euclidean norm -/

section Pairs

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- `‖(p, q)‖² = ‖p‖² + ‖q‖²` in `F × F` with the Euclidean norm. -/
private theorem jv_toLp_sq (p : F × F) : ‖WithLp.toLp 2 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- `|Y_ac|²` is the squared Euclidean norm of the entry. -/
private theorem jv_vecYsq_eq (S : Matrix κ κ ℂ) (X : κ → F) (a c : κ) :
    vecYsq S X a c = ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 := by
  rw [jv_toLp_sq]; rfl

omit [InnerProductSpace ℝ F] in
/-- The first component is bounded by the Euclidean norm. -/
private theorem jv_fst_le (p : F × F) : ‖p.1‖ ≤ ‖WithLp.toLp 2 p‖ := by
  have h := jv_toLp_sq p
  have : ‖p.1‖ ^ 2 ≤ ‖WithLp.toLp 2 p‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖p.2‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- Multiplication by a complex number scales the Euclidean norm by its modulus. -/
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

/-- `|Y_ca| = |Y_ac|`. -/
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

end Pairs

/-! ### Unitary matrices: row sums, apertures and row energies -/

section Unitary

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal. -/
private theorem jv_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    ∑ l, S a l * conj (S c l) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) a) c
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The columns of a unitary matrix are orthonormal. -/
private theorem jv_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (l m : κ) :
    ∑ k, conj (S k l) * S k m = if l = m then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) l) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `Σ_c |S_ac|² = 1`. -/
private theorem jv_row_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    ∑ c, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (jv_row hS a a)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `Σ_a |S_ac|² = 1`. -/
private theorem jv_col_norm {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    ∑ a, ‖S a c‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (jv_col hS c c)
  rw [Complex.re_sum] at h
  simp only [ite_true, Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- `ϖ_a = Σ_{c ≠ a} |S_ac|²`. -/
private theorem jv_cAp_row {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    cAp S a = ∑ c ∈ Finset.univ.erase a, ‖S a c‖ ^ 2 := by
  have h := jv_row_norm hS a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [cAp]
  linarith

/-- `ϖ_c = Σ_{a ≠ c} |S_ac|²`. -/
private theorem jv_cAp_col {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (c : κ) :
    cAp S c = ∑ a ∈ Finset.univ.erase c, ‖S a c‖ ^ 2 := by
  have h := jv_col_norm hS c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  rw [cAp]
  linarith

/-- `0 ≤ ϖ_a`. -/
private theorem jv_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  rw [jv_cAp_row hS]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype κ] [DecidableEq κ] in
/-- `ϖ_a ≤ 1`. -/
private theorem jv_cAp_le_one (S : Matrix κ κ ℂ) (a : κ) : cAp S a ≤ 1 := by
  rw [cAp]
  nlinarith [sq_nonneg ‖S a a‖]

/-- `|S_ac|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem jv_sq_le_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S a c‖ ^ 2 ≤ cAp S a := by
  rw [jv_cAp_row hS]
  exact Finset.single_le_sum (f := fun c => ‖S a c‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- `|S_ca|² ≤ ϖ_a` for `c ≠ a`. -/
private theorem jv_sq_le_cAp' {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a c : κ}
    (h : c ≠ a) : ‖S c a‖ ^ 2 ≤ cAp S a := by
  rw [jv_cAp_col hS]
  exact Finset.single_le_sum (f := fun c => ‖S c a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)

/-- A label of zero aperture is decoupled: `S_ac = S_ca = 0` for `c ≠ a`. -/
private theorem jv_cAp_zero {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {a : κ}
    (h0 : cAp S a = 0) {c : κ} (h : c ≠ a) : S a c = 0 ∧ S c a = 0 := by
  have h1 := jv_sq_le_cAp hS h
  have h2 := jv_sq_le_cAp' hS h
  rw [h0] at h1 h2
  constructor
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _)))
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _)))

/-- `d_a = Σ_l |S_al|² ‖X_l − X_a‖²` for unitary `S`. -/
private theorem jv_cRowE_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [cRowE, ← (variations_le hS X).1 a, rowEn]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : a = l
  · subst h; simp
  · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, norm_sub_rev (X a) (X l)]

/-- `d_a = Σ_{l ≠ a} |S_al|² ‖X_l − X_a‖²`. -/
private theorem jv_cRowE_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : cRowE S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 := by
  rw [jv_cRowE_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- `0 ≤ d_a`. -/
private theorem jv_cRowE_nonneg (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) : 0 ≤ cRowE S X a :=
  Finset.sum_nonneg fun _ _ => by unfold vecYsq; positivity

/-- `D_a = Σ_l |S_al|² (X_l − X_a)` for unitary `S`. -/
private theorem jv_vecD_eq {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    vecD S X a = ∑ l, ‖S a l‖ ^ 2 • (X l - X a) := by
  have hre : ∀ l, (S a l * conj (S a l)).re = ‖S a l‖ ^ 2 := fun l => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [vecD, vecY, ite_true, hre, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    jv_row_norm hS a, one_smul]

/-- `D_a = Σ_{l ≠ a} |S_al|² (X_l − X_a)`. -/
private theorem jv_vecD_erase {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (a : κ) : vecD S X a = ∑ l ∈ Finset.univ.erase a, ‖S a l‖ ^ 2 • (X l - X a) := by
  rw [jv_vecD_eq hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp

/-- `Y` is unchanged when the data are translated, for unitary `S`. -/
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

/-- The imaginary part of `Y_bb` vanishes. -/
private theorem jv_vecY_diag_snd (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) :
    (vecY S X b b).2 = 0 := by
  simp only [vecY]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_im, zero_smul]

/-- `|Y_bb| = |D_b|`. -/
private theorem jv_norm_diag (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) :
    ‖WithLp.toLp 2 (vecY S X b b)‖ = ‖vecD S X b‖ := by
  have h : ‖WithLp.toLp 2 (vecY S X b b)‖ ^ 2 = ‖vecD S X b‖ ^ 2 := by
    rw [jv_toLp_sq, jv_vecY_diag_snd, norm_zero]; simp [vecD]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `|D_a|² ≤ ϖ_a d_a` for unitary `S`. -/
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
/-- `‖X_l − X_a‖ ≤ √B` from `‖X_l − X_a‖² ≤ B`. -/
private theorem jv_norm_le_sqrt {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B)
    (l a : κ) : ‖X l - X a‖ ≤ Real.sqrt B := by
  have := Real.abs_le_sqrt (hB l a)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- `|D_a| ≤ √B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem jv_vecD_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ ≤ Real.sqrt B * cAp S a := by
  rw [jv_vecD_erase hS, jv_cAp_row hS, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (jv_norm_le_sqrt hB l a) (sq_nonneg _)

/-- `d_a ≤ B ϖ_a` when all pairwise squared distances are at most `B`. -/
private theorem jv_cRowE_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : cRowE S X a ≤ B * cAp S a := by
  rw [jv_cRowE_erase hS, jv_cAp_row hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB l a) (sq_nonneg _)

/-- `Σ_c |Y_ac|² = d_a`. -/
private theorem jv_sum_row (S : Matrix κ κ ℂ) (X : κ → F) (a : κ) :
    ∑ c, ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 = cRowE S X a := by
  simp only [cRowE, jv_vecYsq_eq]

/-- `Σ_a |Y_ac|² = d_c`. -/
private theorem jv_sum_col (S : Matrix κ κ ℂ) (X : κ → F) (c : κ) :
    ∑ a, ‖WithLp.toLp 2 (vecY S X a c)‖ ^ 2 = cRowE S X c := by
  simp only [cRowE, jv_vecYsq_eq, jv_vecY_swap S X _ c]

end Unitary

/-! ### One closure: the factor `γ` and the first variation (41.26) [eq:SB20] -/

section Closure

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype κ] [DecidableEq κ] in
/-- `1 − s z ≠ 0` for `|s| < 1 = |z|`. -/
private theorem jv_den_pos (s : ℂ) {z : ℂ} (hz : ‖z‖ = 1) : 1 - ‖s‖ ≤ ‖1 - s * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (s * z)
  rw [norm_one, norm_mul, hz, mul_one] at h
  exact h

omit [Fintype κ] [DecidableEq κ] in
/-- `|γ| ≤ 1/(1 − |s|)`. -/
private theorem jv_gamma_le {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ = 1) :
    ‖closeGamma s z‖ ≤ 1 / (1 - ‖s‖) := by
  have hd := jv_den_pos s hz
  have h0 : 0 < 1 - ‖s‖ := by linarith
  rw [closeGamma, norm_div, hz]
  exact one_div_le_one_div_of_le h0 hd

omit [Fintype κ] [DecidableEq κ] in
/-- `|γ| ϖ ≤ 2`. -/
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
/-- The survivor block of the closure for symmetric `S`: `S'_ac = S_ac + γ S_ab S_cb`. -/
private theorem jv_off {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) (b : κ) (z : ℂ) {a c : κ}
    (ha : a ≠ b) (hc : c ≠ b) :
    redheffer S b z a c = S a c + closeGamma (S b b) z * S a b * S c b := by
  rw [redheffer_offLabel S b z ha hc]
  have h : S b c = S c b := by
    have := congrFun (congrFun hsym c) b
    rwa [Matrix.transpose_apply] at this
  rw [h]

/-- The closure of a label with `|S_bb| < 1` at `|z| = 1` is unitary. -/
private theorem jv_closed_unitary {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) : redheffer S b z ∈ unitaryGroup κ ℂ := by
  refine redheffer_mem_unitaryGroup' hS b hz.le ?_
  intro h
  have := jv_den_pos (S b b) hz
  rw [mul_comm] at h
  rw [h, norm_zero] at this
  linarith

/-- (41.26) [eq:SB20] in norm, the datum at `b` zero:
`|Y'_ac − Y_ac| ≤ |γ||S_ab||Y_bc| + |γ||S_cb||Y_ab| + |γ|²|S_ab||S_cb||Y_bb|`. -/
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

/-- The same bound for `D'_a − D_a`, `a ≠ b`. -/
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

end Closure

/-! ### The jump of `d_g` -/

section JumpEnergy

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [DecidableEq κ] in
/-- `Σ_{a,l} c_a c_l ⟨X_a, X_l⟩ = ‖Σ_a c_a X_a‖²`. -/
private theorem jv_gram (c : κ → ℝ) (X : κ → F) :
    ∑ a, ∑ l, c a * c l * inner ℝ (X a) (X l) = ‖∑ a, c a • X a‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- `d_g = 2Σ_a ‖X_a‖² − 2Σ_{a,l} |S_al|² ⟨X_a, X_l⟩` for unitary `S`. -/
private theorem jv_dg_gram {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) :
    ∑ a, cRowE S X a =
      2 * (∑ a, ‖X a‖ ^ 2) - 2 * ∑ a, ∑ l, ‖S a l‖ ^ 2 * inner ℝ (X a) (X l) := by
  simp only [jv_cRowE_eq hS]
  have e : ∀ a l, ‖S a l‖ ^ 2 * ‖X l - X a‖ ^ 2 = ‖S a l‖ ^ 2 * ‖X l‖ ^ 2 +
      ‖S a l‖ ^ 2 * ‖X a‖ ^ 2 - 2 * (‖S a l‖ ^ 2 * inner ℝ (X a) (X l)) := by
    intro a l
    rw [norm_sub_sq_real, real_inner_comm]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a l => ‖S a l‖ ^ 2 * ‖X l‖ ^ 2)]
  simp only [← Finset.sum_mul, jv_col_norm hS, jv_row_norm hS, one_mul]
  ring

/-- `|Σ_{a,l} conj(S_al) S_ab S_lb ⟨X_a, X_l⟩| ≤ d_b` for unitary symmetric `S`, `X_b = 0`. -/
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
    rw [jv_cRowE_eq hS]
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

/-- The jump of `d_g` at the closure of `b`: `|Δ d_g| ≤ 8|γ| d_b`, with `X_b = 0`. -/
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

end JumpEnergy

/-! ### The jump of `V₀(θ)` -/

section JumpV0

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype κ] [DecidableEq κ] in
/-- The change of `|D|²/ϖ`: `(z' + z)·ΔD − (z'·z) Δϖ` with `z = D/ϖ`, also at zero aperture. -/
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
/-- `|Δ(|D|²/ϖ)| ≤ (|z'| + |z|)|ΔD| + |z'||z||Δϖ|`, `z = D/ϖ`, `ϖ, ϖ' ≥ 0`. -/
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

/-- `D_a = 0` at zero aperture. -/
private theorem jv_vecD_zero {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    {a : κ} (h : cAp S a = 0) : vecD S X a = 0 := by
  have := jv_vecD_sq_le hS X a
  rw [h, zero_mul] at this
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))

/-- `|z_a| = |D_a|/ϖ_a ≤ √B`. -/
private theorem jv_z_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {X : κ → F} {B : ℝ}
    (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (a : κ) : ‖vecD S X a‖ / cAp S a ≤ Real.sqrt B := by
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h | h
  · rw [← h, div_zero]; exact Real.sqrt_nonneg _
  · rw [div_le_iff₀ h]; exact jv_vecD_le hS hB a

/-- `|z_a|² ≤ d_a/ϖ_a`. -/
private theorem jv_z_sq_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (a : κ) :
    (‖vecD S X a‖ / cAp S a) ^ 2 ≤ cRowE S X a / cAp S a := by
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [div_pow, div_le_div_iff₀ (by positivity) h]
    have := jv_vecD_sq_le hS X a
    nlinarith [jv_cRowE_nonneg S X a]

/-- `|Δϖ_a| ≤ 4|γ||S_ab|²` for a survivor `a`. -/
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

/-- The jump of a survivor term of `V₀`. -/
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

/-- `H_b = Σ_{a ≠ b} |S_ab|² d_a/ϖ_a`, and `H_b ≤ B ϖ_b`. -/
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

/-- `0 ≤ H_b`. -/
private theorem jv_H_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (b : κ) :
    0 ≤ ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (sq_nonneg _) (div_nonneg (jv_cRowE_nonneg S X a) (jv_cAp_nonneg hS a))

/-- The jump of `V₀(θ)` at the closure of `b ∈ 𝒜`, `X_b = 0`:
`|ΔV₀| ≤ d_b + |γ|(8√B √(ϖ_b d_b) + 4√B √(ϖ_b H_b))`. -/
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

end JumpV0

/-! ### The jump of `V₁^∧(θ)` -/

section JumpV1

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The change of `h = u/(1 + u)`, `u = W/(ϖ_a ϖ_c)`, under small relative changes of the
apertures and of the entry: `|Δh| ≤ 16(ε_a + ε_c)`. -/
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
/-- `|‖x + δ‖² − ‖x‖²| ≤ 2‖x‖‖δ‖ + ‖δ‖²`. -/
private theorem jv_sq_diff (x δ : ℂ) : |‖x + δ‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * ‖x‖ * ‖δ‖ + ‖δ‖ ^ 2 := by
  have h1 := norm_add_le x δ
  have h2 := norm_sub_norm_le x (-δ)
  rw [sub_neg_eq_add, norm_neg] at h2
  have := norm_nonneg δ
  have := norm_nonneg x
  have := norm_nonneg (x + δ)
  rw [abs_le]
  constructor <;> nlinarith

/-- `0 ≤ ĥ_ac ≤ 1` for unitary `S`. -/
private theorem jv_cH_mem {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a c : κ) :
    0 ≤ cH S a c ∧ cH S a c ≤ 1 := by
  have hu : 0 ≤ cU S a c :=
    div_nonneg (sq_nonneg _) (mul_nonneg (jv_cAp_nonneg hS a) (jv_cAp_nonneg hS c))
  refine ⟨div_nonneg hu (by linarith), ?_⟩
  rw [cH, div_le_one (by linarith)]
  linarith

omit [Fintype κ] [DecidableEq κ] in
/-- `ĥ_ac = 0` when `ϖ_a = 0`. -/
private theorem jv_cH_zero_left (S : Matrix κ κ ℂ) {a : κ} (h : cAp S a = 0) (c : κ) :
    cH S a c = 0 := by
  simp [cH, cU, h]

omit [Fintype κ] [DecidableEq κ] in
/-- `ĥ_ac = 0` when `ϖ_c = 0`. -/
private theorem jv_cH_zero_right (S : Matrix κ κ ℂ) (a : κ) {c : κ} (h : cAp S c = 0) :
    cH S a c = 0 := by
  simp [cH, cU, h]

omit [Fintype κ] [DecidableEq κ] in
/-- `ĥ_ca = ĥ_ac` for symmetric `S`. -/
private theorem jv_cH_symm {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) (a c : κ) :
    cH S c a = cH S a c := by
  have h : S c a = S a c := by
    have := congrFun (congrFun hsym a) c
    rwa [Matrix.transpose_apply] at this
  simp only [cH, cU, h, mul_comm (cAp S c)]

/-- The change of `ĥ_ac` for distinct survivors:
`|Δĥ_ac| ≤ 16|γ|(|S_ab|²/ϖ_a + |S_cb|²/ϖ_c)`. -/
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
/-- Exchanging the two indices of a sum over distinct pairs of `I`. -/
private theorem jv_off_comm (I : Finset κ) (f : κ → κ → ℝ) :
    ∑ a ∈ I, ∑ c ∈ I.erase a, f a c = ∑ c ∈ I, ∑ a ∈ I.erase c, f a c := by
  refine Finset.sum_comm' fun a c => ?_
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨ha, hca, hc⟩; exact ⟨⟨Ne.symm hca, ha⟩, hc⟩
  · rintro ⟨⟨hac, ha⟩, hc⟩; exact ⟨ha, Ne.symm hac, hc⟩

omit [Fintype κ] in
/-- Removing `b ∈ 𝒜` from a sum over distinct pairs: the survivors, the row and the column
of `b`. -/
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

/-- The row bound of Schur's test: `Σ_{c ≠ a} ĥ_ac |Y_ac| √ϖ_c ≤ √B √ϖ_a`. -/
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
/-- Cauchy–Schwarz for a double sum. -/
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

/-- Schur's test with weights `√ϖ`: the symmetric matrix `ĥ_ac |Y_ac|` (diagonal removed) has norm
at most `√B` on `I`. -/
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

/-- The change of one surviving term `ĥ_ac |Ŷ_ac|²` of `V₁^∧` under the closure of `b`. -/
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
/-- A sum over distinct pairs of a product of nonnegative factors. -/
private theorem jv_off_prod (I : Finset κ) {u v : κ → ℝ} (hv : ∀ c, 0 ≤ v c)
    (hu : ∀ a, 0 ≤ u a) :
    ∑ a ∈ I, ∑ c ∈ I.erase a, u a * v c ≤ (∑ a ∈ I, u a) * ∑ c ∈ I, v c := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset a I) fun c _ _ => hv c) (hu a)

/-- The jump of `V₁^∧(θ)` when the copy `b ∈ 𝒜` closes (`X_b = 0`, `|Ŝ_bb| < 1`):
`|ΔV₁^∧| ≤ 2d̂_b + |γ|(64 H_b + 8√B √ϖ_b √d̂_b) + 54|γ|² ϖ_b d̂_b`. -/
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

end JumpV1

/-! ### Integration of the squared jumps against the shift law -/

section Integration

/-- The total mass of the normalized shift law is at most `1`. -/
private theorem jv_shift_univ_le (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    shiftLaw χ Λ β Set.univ ≤ 1 := by
  rw [shiftLaw, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- The shift law is a finite measure. -/
private theorem jv_shift_finite (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ Λ β) :=
  ⟨(jv_shift_univ_le χ Λ β).trans_lt ENNReal.one_lt_top⟩

/-- The real total mass of the shift law is at most `1`. -/
private theorem jv_shift_real_le (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    (shiftLaw χ Λ β).real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using jv_shift_univ_le χ Λ β)

/-- For a positive scale the shift law is absolutely continuous. -/
private theorem jv_shift_ac (χ : ℝ → ℝ) (Λ : ℝ) {β : ℝ≥0} (hβ : β ≠ 0) :
    shiftLaw χ Λ β ≪ volume := by
  rw [shiftLaw]
  refine Measure.AbsolutelyContinuous.smul_left ?_ _
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hβ]
  exact withDensity_absolutelyContinuous _ _

/-- `y ↦ |γ(z(y))|²` is measurable. -/
private theorem jv_gamma_meas (s : ℂ) (β : ℝ) :
    Measurable fun y : ℝ => ‖closeGamma s (closePhase β y)‖ ^ 2 := by
  unfold closeGamma closePhase
  fun_prop

/-- `y ↦ |γ(z(y))|²` is integrable against a finite measure when `|s| < 1`. -/
private theorem jv_gamma_int {ν : Measure ℝ} [IsFiniteMeasure ν] {s : ℂ} (hs : ‖s‖ < 1)
    {β : ℝ} (hβ : 0 < β) : Integrable (fun y : ℝ => ‖closeGamma s (closePhase β y)‖ ^ 2) ν := by
  refine Integrable.of_bound (jv_gamma_meas s β).aestronglyMeasurable ((1 / (1 - ‖s‖)) ^ 2)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (jv_gamma_le hs (norm_closePhase hβ y)) 2

/-- `x ≤ √B √ϖ √x` when `0 ≤ x ≤ Bϖ`. -/
private theorem jv_le_sqrt {x B p : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (h : x ≤ B * p) :
    x ≤ Real.sqrt B * Real.sqrt p * Real.sqrt x := by
  rw [← Real.sqrt_mul hB]
  calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
    _ ≤ Real.sqrt (B * p) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)

/-- The integrated squared jump: if `|Δ| ≤ 2d + G·124√B√ϖ(√d + √H)` with `∫G² ≤ 2/ϖ`, then
`∫Δ² ≤ 125000·B(d + H)`. -/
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

end Integration

/-! ### A decoupled closing copy -/

section Decoupled

open ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If `|Ŝ_bb| = 1`, closing `b` changes only the entry `(b, b)`, which keeps modulus `1`. -/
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

/-- If `|Ŝ_bb| = 1`, closing `b` leaves every product `Ŝ_al conj Ŝ_cl` unchanged. -/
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

/-- If `|Ŝ_bb| = 1`, closing `b` leaves `Ŷ` unchanged. -/
private theorem jv_dec_Y {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F) (a c : κ) :
    vecY (redheffer S b z) X a c = vecY S X a c := by
  simp only [vecY, jv_dec_prod hS hbb hz hd]

/-- If `|Ŝ_bb| = 1`, closing `b` leaves every aperture unchanged. -/
private theorem jv_dec_cAp {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (a : κ) :
    cAp (redheffer S b z) a = cAp S a := by
  obtain ⟨he, hn⟩ := jv_dec_entries hS hbb hz hd
  by_cases ha : a = b
  · subst ha; rw [cAp, cAp, hn, hbb]
  · rw [cAp, cAp, he a a fun h => ha h.1]

/-- If `|Ŝ_bb| = 1`, closing `b` leaves every `ĥ` unchanged. -/
private theorem jv_dec_cH {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (a c : κ) :
    cH (redheffer S b z) a c = cH S a c := by
  obtain ⟨he, hn⟩ := jv_dec_entries hS hbb hz hd
  have hW : ‖redheffer S b z a c‖ = ‖S a c‖ := by
    by_cases h : a = b ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h; rw [hn, hbb]
    · rw [he a c h]
  simp only [cH, cU, hW, jv_dec_cAp hS hbb hz hd]

/-- If `|Ŝ_bb| = 1`, the energy `Σ_a d̂_a` does not jump. -/
private theorem jv_dec_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F) :
    ∑ a, cRowE (redheffer S b z) X a = ∑ a, cRowE S X a := by
  simp only [cRowE, vecYsq, jv_dec_Y hS hbb hz hd]

/-- If `|Ŝ_bb| = 1` and `b ∈ 𝒜`, the score `V₀(θ)` does not jump. -/
private theorem jv_dec_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F)
    (θ : κ → ℝ) {𝒜 : Finset κ} (hb𝒜 : b ∈ 𝒜) :
    scoreV0 (𝒜.erase b) (redheffer S b z) X θ = scoreV0 𝒜 S X θ := by
  have h0 : cAp S b = 0 := by rw [cAp, hbb]; norm_num
  rw [scoreV0, scoreV0, ← Finset.add_sum_erase _ _ hb𝒜, h0, div_zero, zero_add]
  simp only [vecD, jv_dec_Y hS hbb hz hd, jv_dec_cAp hS hbb hz hd]

/-- If `|Ŝ_bb| = 1` and `b ∈ 𝒜`, the score `V₁^∧(θ)` does not jump. -/
private theorem jv_dec_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) {b : κ}
    (hbb : ‖S b b‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) (hd : 1 - z * S b b ≠ 0) (X : κ → F)
    (θ : κ → ℝ) {𝒜 : Finset κ} (hb𝒜 : b ∈ 𝒜) :
    scoreV1and (𝒜.erase b) (redheffer S b z) X θ = scoreV1and 𝒜 S X θ := by
  have h0 : cAp S b = 0 := by rw [cAp, hbb]; norm_num
  rw [scoreV1and, scoreV1and, jv_off_erase hb𝒜]
  simp only [jv_cH_zero_left S h0, jv_cH_zero_right S _ h0, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, vecYsq, jv_dec_Y hS hbb hz hd, jv_dec_cH hS hbb hz hd]

end Decoupled

/-! ### Translation invariance of the three functionals -/

section Shift

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `Σ_a d̂_a` is translation invariant for unitary `S`. -/
private theorem jv_shift_dg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (v : F) :
    ∑ a, cRowE S (fun l => X l - v) a = ∑ a, cRowE S X a := by
  simp only [cRowE, vecYsq, jv_vecY_shift hS X v]

/-- `d̂_a` is translation invariant for unitary `S`. -/
private theorem jv_shift_cRowE {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F)
    (v : F) (a : κ) : cRowE S (fun l => X l - v) a = cRowE S X a := by
  simp only [cRowE, vecYsq, jv_vecY_shift hS X v]

/-- `V₀(θ)` is translation invariant for unitary `S`. -/
private theorem jv_shift_V0 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ)
    (X : κ → F) (θ : κ → ℝ) (v : F) :
    scoreV0 𝒜 S (fun l => X l - v) θ = scoreV0 𝒜 S X θ := by
  simp only [scoreV0, vecD, jv_vecY_shift hS X v]

/-- `V₁^∧(θ)` is translation invariant for unitary `S`. -/
private theorem jv_shift_V1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ)
    (X : κ → F) (θ : κ → ℝ) (v : F) :
    scoreV1and 𝒜 S (fun l => X l - v) θ = scoreV1and 𝒜 S X θ := by
  simp only [scoreV1and, vecYsq, jv_vecY_shift hS X v]

end Shift

/-! ### The squared jump rate for vector data with a pairwise bound -/

section Abstract

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `y ↦ z(y) = (y + iβ)/(y − iβ)` is injective for `β ≠ 0`. -/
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

/-- The phases with `1 − z(y) s = 0` form a null set of an absolutely continuous law. -/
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

/-- `Σ_b H_b ≤ Σ_a d̂_a`, `H_b = Σ_{a ≠ b} |Ŝ_ab|² d̂_a/ϖ_a`. -/
private theorem jv_sumH {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) :
    ∑ b, ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) ≤
      ∑ a, cRowE S X a := by
  rw [← jv_off_comm Finset.univ (fun a b => ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a))]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul, ← jv_cAp_row hS]
  rcases (jv_cAp_nonneg hS a).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact jv_cRowE_nonneg S X a
  · rw [mul_div_cancel₀ _ h.ne']

/-- `Γ_fr(V) ≤ 250000·B·Σ_a d̂_a` for a functional `V` whose jump at a closing copy `b` (data
translated so that `X_b = 0`) is at most `2d̂_b + |γ|·124√B√ϖ_b(√d̂_b + √H_b)`, and which does not
jump at a decoupled copy. -/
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
/-- The data translated so that `X_b = 0` keep the pairwise bound. -/
private theorem jv_shift_B {X : κ → F} {B : ℝ} (hB : ∀ l a, ‖X l - X a‖ ^ 2 ≤ B) (v : F) :
    ∀ l a, ‖(fun l => X l - v) l - (fun l => X l - v) a‖ ^ 2 ≤ B := fun l a => by
  simp only [sub_sub_sub_cancel_right]; exact hB l a

/-- `H_b` is translation invariant for unitary `S`. -/
private theorem jv_shift_H {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (v : F)
    (b : κ) :
    ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S (fun l => X l - v) a / cAp S a) =
      ∑ a ∈ Finset.univ.erase b, ‖S a b‖ ^ 2 * (cRowE S X a / cAp S a) := by
  simp only [jv_shift_cRowE hS X v]

/-- `Γ_fr(Σ_a d̂_a) ≤ 250000·B·Σ_a d̂_a`. -/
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

/-- `Γ_fr(V₀(θ)) ≤ 250000·B·Σ_a d̂_a` for scores in `[0, 1]`. -/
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

/-- `Γ_fr(V₁^∧(θ)) ≤ 250000·B·Σ_a d̂_a` for scores in `[0, 1]`. -/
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

end Abstract

/-! ### The pair bound for the sphere tests averaged against `g` -/

section SphereBound

open Filter

/-- `c_R > 0`. -/
private theorem jv_sphereC_pos (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) : 0 < sphereC N R := by
  have h := sphereLam_pos N hR 0 0
  have h0 : 0 ≤ sphereC N R := by
    unfold sphereC
    positivity
  rcases h0.lt_or_eq with h0 | h0
  · exact h0
  · rw [sphereLam, ← h0] at h
    simp at h

private theorem jv_kap_nonneg (s P : ℝ) : 0 ≤ sphere_kap s P := by
  unfold sphere_kap
  positivity

/-- `R²/(R² + P) ≤ 4R² Σ_{m ≤ K} sphere_kap (2^m R) P` for `P ≤ (2^K R)²`. -/
private theorem jv_dyadic_cover {R : ℝ} (hR : 0 < R) :
    ∀ (K : ℕ) {P : ℝ}, 0 ≤ P → P ≤ (2 ^ K * R) ^ 2 →
      R ^ 2 / (R ^ 2 + P) ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P := by
  intro K
  induction K with
  | zero =>
    intro P hP hPK
    simp only [pow_zero, one_mul] at hPK
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, sphere_kap]
    have hA : 0 < R ^ 2 + P := by positivity
    have h1 : R ^ 2 / (R ^ 2 + P) ≤ 1 := (div_le_one hA).mpr (by linarith)
    have h2 : 1 ≤ 4 * R ^ 2 * (4 * R ^ 2 / (R ^ 2 + P) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have : (R ^ 2 + P) ^ 2 ≤ (2 * R ^ 2) ^ 2 := by
        gcongr
        linarith
      nlinarith
    linarith
  | succ K ih =>
    intro P hP hPK
    rw [Finset.sum_range_succ, mul_add]
    have hk := jv_kap_nonneg (2 ^ (K + 1) * R) P
    by_cases hc : P ≤ (2 ^ K * R) ^ 2
    · have := ih hP hc
      nlinarith [sq_nonneg R]
    · push Not at hc
      set s := 2 ^ (K + 1) * R with hs
      have hs2 : s ^ 2 = 4 * (2 ^ K * R) ^ 2 := by rw [hs, pow_succ]; ring
      have hs0 : 0 < s ^ 2 := by positivity
      have hS : 0 ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => jv_kap_nonneg _ P)
      have hP0 : 0 < P := lt_of_le_of_lt (by positivity) hc
      have h1 : R ^ 2 / (R ^ 2 + P) ≤ 4 * R ^ 2 / s ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hs0]
        nlinarith [sq_nonneg R]
      have h2 : 4 * R ^ 2 / s ^ 2 ≤ 4 * R ^ 2 * sphere_kap s P := by
        unfold sphere_kap
        rw [div_le_iff₀ hs0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : (s ^ 2 + P) ^ 2 ≤ (2 * s ^ 2) ^ 2 := by
          gcongr
          linarith
        nlinarith [sq_nonneg R,
          mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * R ^ 2)]
      linarith

private theorem jv_measurableSet_torusBox (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem jv_integrableOn_box (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem jv_lamRaw_eq_kap (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x y : ℝ × ℝ) :
    lamRaw N s x y = sphere_kap s (‖chordVec N x - chordVec N y‖ ^ 2) := by
  have hP : 0 ≤ ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  have h2 : 0 < s ^ 2 := by positivity
  have h3 : 0 < s ^ 2 + ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  unfold lamRaw sphere_kap
  field_simp

private theorem jv_lamRaw_nonneg (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) : 0 ≤ lamRaw N s x y := by
  unfold lamRaw
  positivity

/-- `λ_s(· − y)` is integrable over `[0, N)²`. -/
private theorem jv_integrableOn_lamRaw (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) :
    IntegrableOn (fun x => lamRaw N s x y) (torusBox N) := by
  have h1 := sphereLam_integral N hs y
  have hI : Integrable (fun x => sphereLam N s x y) (volume.restrict (torusBox N)) :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hc : sphereC N s ≠ 0 := (jv_sphereC_pos N hs).ne'
  have := hI.const_mul (sphereC N s ^ 2)⁻¹
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [sphereLam]
  field_simp

/-- `∫_{[0,N)²} λ_s^{raw}(x − y) dx = c_s^{−2}`. -/
private theorem jv_integral_lamRaw (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) :
    ∫ x in torusBox N, lamRaw N s x y = (sphereC N s ^ 2)⁻¹ := by
  have h1 := sphereLam_integral N hs y
  simp only [sphereLam] at h1
  rw [integral_const_mul] at h1
  exact eq_inv_of_mul_eq_one_right h1

private theorem jv_chord_sq_zero (N : ℕ) (x : ℝ × ℝ) :
    ‖chordVec N x - chordVec N 0‖ ^ 2 = sphere_chordE N x.1 + sphere_chordE N x.2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons, sphere_chordE]
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem jv_chordE_nonneg (N : ℕ) (t : ℝ) : 0 ≤ sphere_chordE N t := by
  unfold sphere_chordE
  have := Real.cos_le_one (2 * Real.pi * t / N)
  have : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi * t / N) := by linarith
  positivity

private theorem jv_chordE_eq_sin (N : ℕ) (t : ℝ) :
    sphere_chordE N t = 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * t / N) ^ 2 := by
  unfold sphere_chordE
  rw [show 2 * Real.pi * t / N = 2 * (Real.pi * t / N) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * t / N)
  linear_combination (-4 * ((N : ℝ) / Real.pi) ^ 2) * this

/-- Jordan's inequality for the chord: `e(u) ≥ 16u²/π²` for `0 ≤ u ≤ N/2`. -/
private theorem jv_chordE_ge_aux (N : ℕ) [NeZero N] {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ N / 2) :
    16 / Real.pi ^ 2 * u ^ 2 ≤
      4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ Real.pi * u / N := by positivity
  have hz1 : Real.pi * u / N ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hj := Real.mul_le_sin hz0 hz1
  have h2 : 2 / Real.pi * (Real.pi * u / N) = 2 * u / N := by field_simp
  rw [h2] at hj
  have h0 : 0 ≤ 2 * u / N := by positivity
  have hsq : (2 * u / N) ^ 2 ≤ Real.sin (Real.pi * u / N) ^ 2 := pow_le_pow_left₀ h0 hj 2
  calc 16 / Real.pi ^ 2 * u ^ 2 = 4 * ((N : ℝ) / Real.pi) ^ 2 * (2 * u / N) ^ 2 := by
        field_simp
        ring
    _ ≤ 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by gcongr

/-- `e(t) ≥ 16 min(t, N − t)²/π²` on `[0, N]`. -/
private theorem jv_chordE_ge (N : ℕ) [NeZero N] {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ N) :
    16 / Real.pi ^ 2 * t ^ 2 ≤ sphere_chordE N t ∨
      16 / Real.pi ^ 2 * (N - t) ^ 2 ≤ sphere_chordE N t := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [jv_chordE_eq_sin]
  by_cases h : t ≤ N / 2
  · exact Or.inl (jv_chordE_ge_aux N ht0 h)
  · right
    have e : Real.sin (Real.pi * t / N) = Real.sin (Real.pi * (N - t) / N) := by
      rw [show Real.pi * (N - t) / N = Real.pi - Real.pi * t / N by field_simp, Real.sin_pi_sub]
    rw [e]
    exact jv_chordE_ge_aux N (by linarith) (by linarith)

private theorem jv_continuous_hmaj (N : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (sphere_hmaj N s) := by
  unfold sphere_hmaj
  refine Continuous.add ?_ ?_
  · exact continuous_const.div (by fun_prop) fun t => by positivity
  · exact continuous_const.div (by fun_prop) fun t => by positivity

private theorem jv_hmaj_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  positivity

/-- `∫_0^N (s/(s² + κt²) + s/(s² + κ(N − t)²)) dt ≤ π²/4`. -/
private theorem jv_integral_hmaj_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t ≤ Real.pi ^ 2 / 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  set F : ℝ → ℝ := fun t => Real.pi / 4 * (Real.arctan (4 * t / (Real.pi * s)) -
    Real.arctan (4 * ((N : ℝ) - t) / (Real.pi * s))) with hF
  have hd : ∀ t, HasDerivAt F (sphere_hmaj N s t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 4 * t / (Real.pi * s)) (4 * 1 / (Real.pi * s)) t :=
      ((hasDerivAt_id t).const_mul 4).div_const _
    have h2 : HasDerivAt (fun t : ℝ => 4 * ((N : ℝ) - t) / (Real.pi * s))
        (4 * (-1) / (Real.pi * s)) t :=
      (((hasDerivAt_id t).const_sub (N : ℝ)).const_mul 4).div_const _
    have := (h1.arctan.sub h2.arctan).const_mul (Real.pi / 4)
    convert this using 1
    unfold sphere_hmaj
    field_simp
    ring
  have hint : IntervalIntegrable (sphere_hmaj N s) volume 0 (N : ℝ) :=
    (jv_continuous_hmaj N hs).intervalIntegrable _ _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  simp only [hF, sub_self, mul_zero, zero_div, Real.arctan_zero, sub_zero, zero_sub]
  have ha := Real.arctan_lt_pi_div_two (4 * N / (Real.pi * s))
  nlinarith

/-- `s/(s² + e(t)) ≤` the one-dimensional majorant on `[0, N]`. -/
private theorem jv_chord_frac_le (N : ℕ) [NeZero N] {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (ht : t ≤ N) : s / (s ^ 2 + sphere_chordE N t) ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  have h1 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) := by positivity
  have h2 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) := by positivity
  rcases jv_chordE_ge N ht0 ht with h | h
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith

/-- `c_s^{−2} = ∫_{[0,N)²} λ_s^{raw} ≤ 64` for every `s > 0`: the torus is two-dimensional. -/
private theorem jv_integral_lamRaw_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ x in torusBox N, lamRaw N s x 0 ≤ 64 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hmeas := jv_measurableSet_torusBox N
  have hgi : Integrable (fun x : ℝ × ℝ => 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2))
      (volume.restrict (torusBox N)) :=
    jv_integrableOn_box N (by
      have := jv_continuous_hmaj N hs
      fun_prop)
  have hpt : ∀ x ∈ torusBox N,
      lamRaw N s x 0 ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
    intro x hx
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hx
    rw [jv_lamRaw_eq_kap N hs.ne', jv_chord_sq_zero]
    have e1 := jv_chordE_nonneg N x.1
    have e2 := jv_chordE_nonneg N x.2
    have f1 := jv_chord_frac_le N hs h10 h11.le
    have f2 := jv_chord_frac_le N hs h20 h21.le
    have hk : sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2) ≤
        4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := by
      unfold sphere_kap
      rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : (s ^ 2 + sphere_chordE N x.1) * (s ^ 2 + sphere_chordE N x.2) ≤
          (s ^ 2 + (sphere_chordE N x.1 + sphere_chordE N x.2)) ^ 2 := by
        nlinarith [mul_nonneg e1 e2, sq_nonneg s]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)]
    calc sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2)
        ≤ 4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := hk
      _ ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
        gcongr
        · exact jv_hmaj_nonneg N hs _
  have hle := integral_mono_of_nonneg (ae_of_all _ fun x => jv_lamRaw_nonneg N s x 0) hgi
    (ae_restrict_of_forall_mem hmeas hpt)
  have hprod : ∫ x in torusBox N, 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) =
      4 * ((∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) *
        ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) := by
    rw [integral_const_mul, torusBox, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul]
  have hI := jv_integral_hmaj_le N hs
  have hI0 : 0 ≤ ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t :=
    setIntegral_nonneg measurableSet_Ico fun t _ => jv_hmaj_nonneg N hs t
  have hπ2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith
  rw [hprod] at hle
  nlinarith [mul_le_mul hI hI hI0 (by positivity)]

/-- `λ_s^{raw}(x − k) = sphere_kap s ρ_k²`. -/
private theorem jv_lamRaw_site (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x : ℝ × ℝ) (k : Site N) :
    lamRaw N s x (siteEmb k) = sphere_kap s (‖siteVec N k - chordVec N x‖ ^ 2) := by
  rw [jv_lamRaw_eq_kap N hs, norm_sub_rev]
  rfl

private theorem jv_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop


/-- `λ_s^{raw}(· − k)` is integrable on `[0, N)²` with integral at most `64`. -/
private theorem jv_lam_site_int (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (k : Site N) :
    IntegrableOn (fun x => lamRaw N s x (siteEmb k)) (torusBox N) ∧
      ∫ x in torusBox N, lamRaw N s x (siteEmb k) ≤ 64 := by
  refine ⟨jv_integrableOn_lamRaw N hs _, ?_⟩
  rw [jv_integral_lamRaw N hs, ← jv_integral_lamRaw N hs 0]
  exact jv_integral_lamRaw_le N hs

/-- `|f_{R,x}(i) − f_{R,x}(j)|² ≤ 8c_R²(R²/(R² + ρ_i²) + R²/(R² + ρ_j²))`,
`ρ_k = |X_k − X_x|`, from the chordal identity (42.2). -/
private theorem jv_test_le (N : ℕ) [NeZero N] {R : ℝ} (hR1 : 1 ≤ R) (hRN : R ≤ N)
    (x : ℝ × ℝ) (i j : Site N) :
    ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤ 8 * sphereC N R ^ 2 *
      (R ^ 2 / (R ^ 2 + ‖siteVec N i - chordVec N x‖ ^ 2) +
        R ^ 2 / (R ^ 2 + ‖siteVec N j - chordVec N x‖ ^ 2)) := by
  obtain ⟨C, -, h⟩ := sphere_identities
  have hR : 0 < R := by linarith
  rw [(h N R hR1 hRN x i j).1]
  set c := sphereC N R
  set Pi := ‖siteVec N i - chordVec N x‖ ^ 2
  set Pj := ‖siteVec N j - chordVec N x‖ ^ 2
  have hPi : 0 ≤ Pi := sq_nonneg _
  have hPj : 0 ≤ Pj := sq_nonneg _
  have hA : 0 < R ^ 2 + Pi := by positivity
  have hB : 0 < R ^ 2 + Pj := by positivity
  have hl : ∀ k : Site N, sphereLam N R x (siteEmb k) =
      c ^ 2 * (4 * R ^ 2 / (R ^ 2 + ‖siteVec N k - chordVec N x‖ ^ 2) ^ 2) := fun k => by
    rw [sphereLam, jv_lamRaw_site N hR.ne', sphere_kap]
  rw [hl i, hl j]
  have hsq : c ^ 2 * (4 * R ^ 2 / (R ^ 2 + Pi) ^ 2) * (c ^ 2 * (4 * R ^ 2 / (R ^ 2 + Pj) ^ 2)) =
      (c ^ 2 * (4 * R ^ 2 / ((R ^ 2 + Pi) * (R ^ 2 + Pj)))) ^ 2 := by
    field_simp
  rw [hsq, Real.sqrt_sq (by positivity)]
  set r := ‖siteVec N i - siteVec N j‖
  have hr : r ≤ Real.sqrt Pi + Real.sqrt Pj := by
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have e : siteVec N i - siteVec N j =
        (siteVec N i - chordVec N x) - (siteVec N j - chordVec N x) := by abel
    simp only [r]
    rw [e]
    exact norm_sub_le _ _
  have hr2 : r ^ 2 ≤ 2 * Pi + 2 * Pj := by
    have h0 : 0 ≤ r := norm_nonneg _
    have := pow_le_pow_left₀ h0 hr 2
    have hi := Real.sq_sqrt hPi
    have hj := Real.sq_sqrt hPj
    nlinarith [sq_nonneg (Real.sqrt Pi - Real.sqrt Pj)]
  have e : 8 * c ^ 2 * (R ^ 2 / (R ^ 2 + Pi) + R ^ 2 / (R ^ 2 + Pj)) -
      r ^ 2 * (c ^ 2 * (4 * R ^ 2 / ((R ^ 2 + Pi) * (R ^ 2 + Pj)))) =
      c ^ 2 * (4 * R ^ 2 * (2 * ((R ^ 2 + Pi) + (R ^ 2 + Pj)) - r ^ 2)) /
        ((R ^ 2 + Pi) * (R ^ 2 + Pj)) := by
    field_simp
    ring
  have : 0 ≤ c ^ 2 * (4 * R ^ 2 * (2 * ((R ^ 2 + Pi) + (R ^ 2 + Pj)) - r ^ 2)) /
      ((R ^ 2 + Pi) * (R ^ 2 + Pj)) := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (sq_nonneg c)
    apply mul_nonneg (by positivity)
    nlinarith [sq_nonneg R]
  linarith

/-- `R²/(R² + P) ≤ 4R² Σ_{m ≤ K} κ(2^m R, P) + R²/L²` when `L ≤ 2^K R`. -/
private theorem jv_pt_cover {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {K : ℕ} (hK : L ≤ 2 ^ K * R)
    {P : ℝ} (hP : 0 ≤ P) :
    R ^ 2 / (R ^ 2 + P) ≤
      4 * R ^ 2 * (∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P) + R ^ 2 / L ^ 2 := by
  have hS : 0 ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R) P :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => jv_kap_nonneg _ P)
  by_cases hc : P ≤ (2 ^ K * R) ^ 2
  · have := jv_dyadic_cover hR K hP hc
    have : 0 ≤ R ^ 2 / L ^ 2 := by positivity
    linarith
  · push Not at hc
    have hL2 : L ^ 2 ≤ P := by
      have := pow_le_pow_left₀ hL.le hK 2
      linarith
    have : R ^ 2 / (R ^ 2 + P) ≤ R ^ 2 / L ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [sq_nonneg R])
    linarith

/-- `∫_{[0,N)²} g |f_{R,x}(i) − f_{R,x}(j)|² ≤ 256(512 C₀ + 1) b_{R,L}` for `1 ≤ R ≤ L ≤ N`. -/
private theorem jv_sup (N : ℕ) [NeZero N] {C₀ L R : ℝ} (hC₀ : 0 < C₀) (hR1 : 1 ≤ R)
    (hRL : R ≤ L) (hLN : L ≤ N) {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (i j : Site N) :
    ∫ x in torusBox N, g x * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
      256 * (512 * C₀ + 1) * bRL R L := by
  have hR : 0 < R := by linarith
  have hL : 0 < L := by linarith
  have hRN : R ≤ N := hRL.trans hLN
  -- the dyadic index
  set y := L / R with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hR]; linarith
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) hy1
  set K := ⌈Real.logb 2 y⌉₊ with hKdef
  have hK : L ≤ 2 ^ K * R := by
    have h1 : y ≤ (2 : ℝ) ^ K := by
      calc y = (2 : ℝ) ^ Real.logb 2 y := (Real.rpow_logb two_pos (by norm_num) hy0).symm
        _ ≤ (2 : ℝ) ^ (K : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ K := Real.rpow_natCast _ _
    rwa [hy, div_le_iff₀ hR] at h1
  have hK1 : (K : ℝ) + 1 ≤ 2 * (1 + Real.log y) := by
    have h2 : (K : ℝ) < Real.logb 2 y + 1 := Nat.ceil_lt_add_one hlog0
    have hly : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h2l : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this
      linarith
    have hlb : Real.logb 2 y ≤ 2 * Real.log y := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hlog1 : 1 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy1]
  -- the majorants
  have hgI : IntegrableOn g (torusBox N) :=
    Integrable.of_integral_ne_zero (by rw [hg.mass]; exact one_ne_zero)
  have hsm : ∀ m : ℕ, 0 < 2 ^ m * R := fun m => by positivity
  set M : Site N → ℝ × ℝ → ℝ := fun k x => C₀ / L ^ 2 * (4 * R ^ 2 *
      ∑ m ∈ Finset.range (K + 1), lamRaw N (2 ^ m * R) x (siteEmb k)) + R ^ 2 / L ^ 2 * g x
    with hM
  have hMI : ∀ k, IntegrableOn (M k) (torusBox N) := fun k =>
    (((integrable_finsetSum _ fun m _ => (jv_lam_site_int N (hsm m) k).1).const_mul
      (4 * R ^ 2)).const_mul (C₀ / L ^ 2)).add (hgI.const_mul (R ^ 2 / L ^ 2))
  have hMint : ∀ k, ∫ x in torusBox N, M k x ≤
      C₀ / L ^ 2 * (4 * R ^ 2 * (((K : ℝ) + 1) * 64)) + R ^ 2 / L ^ 2 := fun k => by
    rw [hM, integral_add (((integrable_finsetSum _ fun m _ =>
      (jv_lam_site_int N (hsm m) k).1).const_mul (4 * R ^ 2)).const_mul (C₀ / L ^ 2))
      (hgI.const_mul (R ^ 2 / L ^ 2)), integral_const_mul, integral_const_mul,
      integral_const_mul, hg.mass, mul_one,
      integral_finsetSum _ fun m _ => (jv_lam_site_int N (hsm m) k).1]
    have hs : ∑ m ∈ Finset.range (K + 1), ∫ x in torusBox N, lamRaw N (2 ^ m * R) x (siteEmb k) ≤
        ((K : ℝ) + 1) * 64 := by
      calc _ ≤ ∑ m ∈ Finset.range (K + 1), (64 : ℝ) :=
            Finset.sum_le_sum fun m _ => (jv_lam_site_int N (hsm m) k).2
        _ = _ := by simp
    have : 0 ≤ C₀ / L ^ 2 * (4 * R ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hs this
    nlinarith
  have hMpt : ∀ k x, g x * (R ^ 2 / (R ^ 2 + ‖siteVec N k - chordVec N x‖ ^ 2)) ≤ M k x := by
    intro k x
    have hc := jv_pt_cover hR hL hK (sq_nonneg ‖siteVec N k - chordVec N x‖)
    have hsum : ∑ m ∈ Finset.range (K + 1), sphere_kap (2 ^ m * R)
        (‖siteVec N k - chordVec N x‖ ^ 2) =
        ∑ m ∈ Finset.range (K + 1), lamRaw N (2 ^ m * R) x (siteEmb k) :=
      Finset.sum_congr rfl fun m _ => (jv_lamRaw_site N (hsm m).ne' x k).symm
    rw [hsum] at hc
    have hg0 := hg.nonneg x
    have hgle := hg.le x
    have hS0 : 0 ≤ 4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), lamRaw N (2 ^ m * R) x (siteEmb k) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => jv_lamRaw_nonneg N _ x _)
    calc g x * (R ^ 2 / (R ^ 2 + ‖siteVec N k - chordVec N x‖ ^ 2))
        ≤ g x * (4 * R ^ 2 * (∑ m ∈ Finset.range (K + 1), lamRaw N (2 ^ m * R) x (siteEmb k)) +
            R ^ 2 / L ^ 2) := mul_le_mul_of_nonneg_left hc hg0
      _ = g x * (4 * R ^ 2 * ∑ m ∈ Finset.range (K + 1), lamRaw N (2 ^ m * R) x (siteEmb k)) +
            R ^ 2 / L ^ 2 * g x := by ring
      _ ≤ M k x := by
          simp only [hM]
          gcongr
  -- the bound
  set c := sphereC N R
  have hc2 : c ^ 2 ≤ 16 := sphere_c_sq_le N hR hRN
  have hpt : ∀ x, g x * ‖sphereTest N R x i - sphereTest N R x j‖ ^ 2 ≤
      8 * c ^ 2 * (M i x + M j x) := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (jv_test_le N hR1 hRN x i j) (hg.nonneg x)
    have h2 := hMpt i x
    have h3 := hMpt j x
    have : 0 ≤ 8 * c ^ 2 := by positivity
    calc _ ≤ _ := h1
      _ = 8 * c ^ 2 * (g x * (R ^ 2 / (R ^ 2 + ‖siteVec N i - chordVec N x‖ ^ 2)) +
            g x * (R ^ 2 / (R ^ 2 + ‖siteVec N j - chordVec N x‖ ^ 2))) := by ring
      _ ≤ _ := by gcongr
  have hle := integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (hg.nonneg x) (sq_nonneg _))
    (((hMI i).add (hMI j)).const_mul (8 * c ^ 2)) (ae_of_all _ hpt)
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul, integral_add (hMI i) (hMI j)] at hle
  refine hle.trans ?_
  have hi := hMint i
  have hj := hMint j
  have hsum : (∫ x in torusBox N, M i x) + ∫ x in torusBox N, M j x ≤
      2 * (C₀ / L ^ 2 * (4 * R ^ 2 * (((K : ℝ) + 1) * 64)) + R ^ 2 / L ^ 2) := by linarith
  have hb : 2 * (C₀ / L ^ 2 * (4 * R ^ 2 * (((K : ℝ) + 1) * 64)) + R ^ 2 / L ^ 2) =
      2 * (R / L) ^ 2 * (256 * C₀ * ((K : ℝ) + 1) + 1) := by
    field_simp; ring
  rw [hb] at hsum
  have hRL2 : 0 ≤ (R / L) ^ 2 := sq_nonneg _
  have h3 : 256 * C₀ * ((K : ℝ) + 1) + 1 ≤ (512 * C₀ + 1) * (1 + Real.log y) := by
    nlinarith
  have hM0 : ∀ k x, 0 ≤ M k x := fun k x => by
    have := hg.nonneg x
    have : 0 ≤ ∑ m ∈ Finset.range (K + 1), lamRaw N (2 ^ m * R) x (siteEmb k) :=
      Finset.sum_nonneg fun m _ => jv_lamRaw_nonneg N _ x _
    simp only [hM]
    positivity
  have hsum0 : 0 ≤ (∫ x in torusBox N, M i x) + ∫ x in torusBox N, M j x :=
    add_nonneg (integral_nonneg (hM0 i)) (integral_nonneg (hM0 j))
  calc 8 * c ^ 2 * ((∫ x in torusBox N, M i x) + ∫ x in torusBox N, M j x)
      ≤ 8 * 16 * (2 * (R / L) ^ 2 * ((512 * C₀ + 1) * (1 + Real.log y))) := by
        apply mul_le_mul (by linarith) (hsum.trans ?_) hsum0 (by norm_num)
        gcongr
    _ = 256 * (512 * C₀ + 1) * bRL R L := by rw [bRL, hy]; ring

/-- `x ↦ f_{R,x}(i)` is continuous. -/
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

end SphereBound

/-! ### Pointwise data and their classes in `L²` -/

section Bridge

open Filter ComplexConjugate

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype κ] [DecidableEq κ] in
/-- A finite real combination of classes is the class of the pointwise combination. -/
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

/-- The entries of `Y` of the classes are the classes of the pointwise entries. -/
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

/-- The squared norm of a class is the integral of the squared norm of a representative. -/
private theorem jv_L2_sq (v : Lp E 2 μ) (ψ : α → E) (h : (v : α → E) =ᵐ[μ] ψ) :
    ‖v‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 ∂μ ∧ Integrable (fun x => ‖ψ x‖ ^ 2) μ := by
  have hI := L2.integrable_inner (𝕜 := ℝ) v v
  have he : (fun x => inner ℝ (v x) (v x)) =ᵐ[μ] fun x => ‖ψ x‖ ^ 2 := by
    filter_upwards [h] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  refine ⟨?_, hI.congr he⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae he]

/-- `|Y_ac|²` of the classes is the average of the pointwise `|Y_ac|²`. -/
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

/-- `|D_a|²` of the classes is the average of the pointwise `|D_a|²`. -/
private theorem jv_avg_vecD (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) (a : κ) :
    ‖vecD S u a‖ ^ 2 = ∫ x, ‖vecD S (φ x) a‖ ^ 2 ∂μ ∧
      Integrable (fun x => ‖vecD S (φ x) a‖ ^ 2) μ :=
  jv_L2_sq _ _ (jv_ae_vecY u φ hu S a a).1

/-- `d̂_a` of the classes is the average of the pointwise `d̂_a`. -/
private theorem jv_avg_cRowE (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) (a : κ) :
    cRowE S u a = ∫ x, cRowE S (φ x) a ∂μ ∧ Integrable (fun x => cRowE S (φ x) a) μ := by
  refine ⟨?_, integrable_finsetSum _ fun c _ => (jv_avg_vecYsq u φ hu S a c).2⟩
  simp only [cRowE]
  rw [integral_finsetSum _ fun c _ => (jv_avg_vecYsq u φ hu S a c).2]
  exact Finset.sum_congr rfl fun c _ => (jv_avg_vecYsq u φ hu S a c).1

/-- `Σ_a d̂_a` of the classes is the average of the pointwise value. -/
private theorem jv_avg_dg (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (S : Matrix κ κ ℂ) :
    ∑ a, cRowE S u a = ∫ x, ∑ a, cRowE S (φ x) a ∂μ := by
  rw [integral_finsetSum _ fun a _ => (jv_avg_cRowE u φ hu S a).2]
  exact Finset.sum_congr rfl fun a _ => (jv_avg_cRowE u φ hu S a).1

/-- `V₀(θ)` of the classes is the average of the pointwise value. -/
private theorem jv_avg_V0 (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (𝒜 : Finset κ) (S : Matrix κ κ ℂ)
    (θ : κ → ℝ) : scoreV0 𝒜 S u θ = ∫ x, scoreV0 𝒜 S (φ x) θ ∂μ := by
  simp only [scoreV0]
  rw [integral_finsetSum _ fun a _ =>
    ((jv_avg_vecD u φ hu S a).2.const_mul (θ a)).div_const (cAp S a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_div, integral_const_mul, (jv_avg_vecD u φ hu S a).1]

/-- `V₁^∧(θ)` of the classes is the average of the pointwise value. -/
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
/-- The squared distance of two classes is the average of the pointwise squared distance. -/
private theorem jv_avg_dist (u : κ → Lp E 2 μ) (φ : α → κ → E)
    (hu : ∀ l, (u l : α → E) =ᵐ[μ] fun x => φ x l) (l a : κ) :
    ‖u l - u a‖ ^ 2 = ∫ x, ‖φ x l - φ x a‖ ^ 2 ∂μ := by
  refine (jv_L2_sq _ _ ?_).1
  filter_upwards [Lp.coeFn_sub (u l) (u a), hu l, hu a] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

end Bridge

/-- (42.12): `Γ_fr(A) ≤ C b_{R,L} d_g` for `A ∈ {d_g, V₀(θ), V₁^∧(θ)}` with the Hilbert
test data `X^g` (centre averages against `g`), uniformly over scores in `[0, 1]`. -/
theorem jump_variance {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N] (ncp : ℕ) (v σ' : Site N → ℝ)
      (σ τ E Astar : ℝ) (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ),
      PhysAdm c₀ v σ' σ τ E Astar A → ∀ (n : ℕ) (L : ℝ), (2 : ℝ) ^ n ≤ L → L ≤ N →
      ∀ g : ℝ × ℝ → ℝ, TorusDensity N C₀ L g → ∀ θ : Site N → ℝ, (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) →
      let ν := shiftLaw χ (Astar / σ) (copyBeta τ ncp).toNNReal
      let Sh := copyMatrix τ A (physCopyState (torusHam N v) σ' τ A y E)
      let 𝒜 := activeCopies (Finset.univ.filter fun x => σ' x ≠ 0) A
      let th : CopyIdx (Site N) ncp → ℝ := fun c => θ c.1
      let avg := fun (Φ : (CopyIdx (Site N) ncp → EuclideanSpace ℝ (Fin 5)) → ℝ) =>
        ∫ x in torusBox N, g x * Φ (fun c => sphereTest N (2 ^ n) x c.1)
      let dg := fun (_ : Finset (CopyIdx (Site N) ncp)) (S' : Matrix _ _ ℂ) =>
        avg fun X => ∑ a, cRowE S' X a
      frSqRate 𝒜 ν (copyBeta τ ncp) dg Sh ≤ C * bRL (2 ^ n) L * dg 𝒜 Sh ∧
      frSqRate 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => avg fun X => scoreV0 𝒜' S' X th) Sh ≤
        C * bRL (2 ^ n) L * dg 𝒜 Sh ∧
      frSqRate 𝒜 ν (copyBeta τ ncp) (fun 𝒜' S' => avg fun X => scoreV1and 𝒜' S' X th) Sh ≤
        C * bRL (2 ^ n) L * dg 𝒜 Sh := by
  obtain ⟨c₀, Ca, hc₀, -, hang⟩ := angular_moments hχ
  refine ⟨c₀, 250000 * (256 * (512 * C₀ + 1)), hc₀, by positivity, ?_⟩
  intro N _ ncp v σ' σ τ E Astar A y hadm n L hnL hLN g hg θ hθ ν Sh 𝒜 th avg dg
  -- the shift law
  have hβ : 0 < copyBeta τ ncp :=
    div_pos (by linarith [hadm.tau_lt]) (Nat.cast_pos.mpr hadm.ncp_pos)
  have hΛ : 0 < Astar / σ := div_pos hadm.astar_pos hadm.sigma_pos
  have hmom : ∀ s : ℂ, ‖s‖ < 1 →
      ∫ y, ‖closeGamma s (closePhase (copyBeta τ ncp) y)‖ ^ 2 ∂ν ≤ 2 / closeAperture s :=
    fun s hs => (hang _ (Astar / σ) hβ hΛ hadm.ratio s hs).2.2.1
  have : IsFiniteMeasure ν := jv_shift_finite χ (Astar / σ) (copyBeta τ ncp).toNNReal
  have hν : ν.real Set.univ ≤ 1 := jv_shift_real_le χ (Astar / σ) (copyBeta τ ncp).toNNReal
  have hac : ν ≪ volume := jv_shift_ac χ (Astar / σ) (Real.toNNReal_pos.mpr hβ).ne'
  -- the copy matrix
  have hH := physHam_symm v σ' A y
  have habs : ∀ x, 0 ≤ physAbsorb σ' τ A x := fun x => by
    unfold physAbsorb copyT
    have h1 : 0 ≤ σ' x := by
      rcases hadm.marks x with h | h <;> rw [h]
      exact hadm.sigma_pos.le
    have := hadm.tau_pos
    have := hβ.le
    positivity
  have hS0 : physCopyState (torusHam N v) σ' τ A y E ∈ unitaryGroup (Site N) ℂ :=
    scatMatrix_mem_unitaryGroup hH habs E (hadm.inv A y)
  have hSh : Sh ∈ unitaryGroup (CopyIdx (Site N) ncp) ℂ :=
    copyMatrix_mem_unitaryGroup hadm.tau_pos hadm.tau_lt.le hadm.ncp_pos A hS0
  have hsym : Shᵀ = Sh := copyMatrix_transpose τ A (scatMatrix_transpose hH _ E 0)
  -- the sphere data in `L²(g)`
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
  have hB : ∀ l a, ‖u l - u a‖ ^ 2 ≤ 256 * (512 * C₀ + 1) * bRL (2 ^ n) L := fun l a => by
    rw [jv_avg_dist u φ hu l a, hwd]
    exact jv_sup N hC₀ hR1 hnL hLN hg l.1 a.1
  -- the three functionals of the averaged data
  have hdg : dg = fun _ S' => ∑ a, cRowE S' u a := by
    funext 𝒜' S'
    rw [jv_avg_dg u φ hu S', hwd]
  have hV0 : (fun 𝒜' S' => avg fun X => scoreV0 𝒜' S' X th) =
      fun 𝒜' S' => scoreV0 𝒜' S' u th := by
    funext 𝒜' S'
    rw [jv_avg_V0 u φ hu 𝒜' S' th, hwd]
  have hV1 : (fun 𝒜' S' => avg fun X => scoreV1and 𝒜' S' X th) =
      fun 𝒜' S' => scoreV1and 𝒜' S' u th := by
    funext 𝒜' S'
    rw [jv_avg_V1 u φ hu 𝒜' S' th, hwd]
  have hth : ∀ a, 0 ≤ th a ∧ th a ≤ 1 := fun a => hθ a.1
  have e : ∀ X : ℝ, 250000 * (256 * (512 * C₀ + 1) * bRL (2 ^ n) L) * X =
      250000 * (256 * (512 * C₀ + 1)) * bRL (2 ^ n) L * X := fun X => by ring
  rw [hV0, hV1, hdg]
  refine ⟨?_, ?_, ?_⟩
  · rw [← e]; exact jv_rate_dg hSh hsym hB 𝒜 hν hac hβ hmom
  · rw [← e]; exact jv_rate_V0 hSh hsym hB hth 𝒜 hν hac hβ hmom
  · rw [← e]; exact jv_rate_V1 hSh hsym hB hth 𝒜 hν hac hβ hmom

end Anderson2D.Variation
