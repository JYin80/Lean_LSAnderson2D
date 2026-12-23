module

public import Anderson2D.Profiles.ApertureTail

/-!
# The prefix comparison of the local aperture, (43.7)–(43.8)

On the grid prefix, the large-row loss `B_{n,k}` and the retained loss `J_n^*` at the larger
scale are bounded by the height, a variable with a uniform exponential moment, and a variable
whose mean is the excess (43.1) plus the initial gap and small errors, (43.8).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Kernels on the fundamental domain -/

section AcKernel

/-- `x ↦ X_x` is continuous. -/
private theorem apc_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

/-- The fundamental domain is measurable. -/
private theorem apc_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The restriction of the volume to the fundamental domain is finite. -/
instance aperture_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `λ_R` is jointly continuous for `R > 0`. -/
private theorem apc_lam_cont {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := apc_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

/-- A two-point kernel on the fundamental domain: jointly measurable, nonnegative, with unit
mass in each variable. -/
def aperture_Ker (N : ℕ) (κ : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop :=
  Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => κ q.1 q.2) ∧ (∀ x z, 0 ≤ κ x z) ∧
    (∀ z, ∫ y in torusBox N, κ y z = 1) ∧ ∀ x, ∫ y in torusBox N, κ x y = 1

/-- `K_{k+d,k}` is jointly measurable. -/
private theorem apc_kerK_meas (N m : ℕ) :
    ∀ d, Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerK N m d q.1 q.2)
  | 0 => measurable_const
  | 1 => (apc_lam_cont (by positivity)).measurable
  | d + 2 => by
    have ih := apc_kerK_meas N m (d + 1)
    have hF : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (m + d + 2)) r.1.1 r.2 * kerK N m (d + 1) r.2 r.1.2 :=
      ((apc_lam_cont (by positivity)).measurable.comp
        (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `P_l` is jointly measurable. -/
private theorem apc_kerP_meas (N : ℕ) :
    ∀ l, Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N l q.1 q.2)
  | 0 => (apc_lam_cont one_pos).measurable
  | l + 1 => by
    have ih := apc_kerP_meas N l
    have hF : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (l + 1)) r.1.1 r.2 * kerP N l r.2 r.1.2 :=
      ((apc_lam_cont (by positivity)).measurable.comp
        (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

/-- `𝒦 = K_{n,k}`, `k < n`, is a kernel of unit mass. -/
private theorem apc_kerK_ker (N : ℕ) [NeZero N] {k n : ℕ} (hkn : k < n) :
    aperture_Ker N (kerK N k (n - k)) :=
  ⟨apc_kerK_meas N k _, fun x z => ((kerK_mass N).1 k (n - k) (by omega) x z).1,
    fun z => ((kerK_mass N).1 k (n - k) (by omega) z z).2.1,
    fun x => ((kerK_mass N).1 k (n - k) (by omega) x x).2.2⟩

/-- `P_l` is a kernel of unit mass. -/
private theorem apc_kerP_ker (N : ℕ) [NeZero N] (l : ℕ) : aperture_Ker N (kerP N l) :=
  ⟨apc_kerP_meas N l, fun x z => ((kerK_mass N).2 l x z).1,
    fun z => ((kerK_mass N).2 l z z).2.1, fun x => ((kerK_mass N).2 l x x).2.2⟩

variable {N : ℕ} {κ : ℝ × ℝ → ℝ × ℝ → ℝ}

/-- A row of a kernel is integrable. -/
private theorem apc_ker_row (hκ : aperture_Ker N κ) (x : ℝ × ℝ) :
    Integrable (fun y => κ x y) (volume.restrict (torusBox N)) :=
  Integrable.of_integral_ne_zero (by rw [hκ.2.2.2 x]; exact one_ne_zero)

/-- A column of a kernel is integrable. -/
private theorem apc_ker_col (hκ : aperture_Ker N κ) (z : ℝ × ℝ) :
    Integrable (fun y => κ y z) (volume.restrict (torusBox N)) :=
  Integrable.of_integral_ne_zero (by rw [hκ.2.2.1 z]; exact one_ne_zero)

/-- A row of a kernel times a bounded measurable function is integrable. -/
private theorem apc_ker_int (hκ : aperture_Ker N κ) (x : ℝ × ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) : Integrable (fun y => κ x y * f y) (volume.restrict (torusBox N)) :=
  (apc_ker_row hκ x).mul_bdd hf.aestronglyMeasurable (ae_of_all _ fun y => hb y)

/-- `|∫ κ(x, ·) f| ≤ B` for `|f| ≤ B`. -/
private theorem apc_ker_abs (hκ : aperture_Ker N κ) (x : ℝ × ℝ) {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) : |∫ y in torusBox N, κ x y * f y| ≤ B := by
  have h1 : ∀ y, |κ x y * f y| ≤ κ x y * B := fun y => by
    rw [abs_mul, abs_of_nonneg (hκ.2.1 x y)]
    exact mul_le_mul_of_nonneg_left (hb y) (hκ.2.1 x y)
  calc |∫ y in torusBox N, κ x y * f y| ≤ ∫ y in torusBox N, |κ x y * f y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in torusBox N, κ x y * B :=
        integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
          ((apc_ker_row hκ x).mul_const B) (ae_of_all _ h1)
    _ = B := by rw [integral_mul_const, hκ.2.2.2 x, one_mul]

/-- The kernel average of a bounded measurable function has the same integral:
`∫_x ∫_y κ(x, y) f(y) = ∫_y f(y)`. -/
private theorem apc_ker_fubini (hκ : aperture_Ker N κ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) :
    ∫ x in torusBox N, ∫ y in torusBox N, κ x y * f y = ∫ y in torusBox N, f y := by
  have hm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => κ q.1 q.2 * f q.2 :=
    hκ.1.mul (hf.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun x y => κ x y * f y)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun y => ?_, ?_⟩
    · exact (apc_ker_col hκ y).mul_const (f y)
    · have he : (fun y => ∫ x in torusBox N, ‖κ x y * f y‖) = fun y => |f y| := by
        funext y
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hκ.2.1 _ y)]
        rw [integral_mul_const, hκ.2.2.1 y, one_mul]
      rw [he]
      exact Integrable.of_bound (continuous_abs.measurable.comp hf).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_abs]; exact hb y)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [integral_mul_const, hκ.2.2.1 y, one_mul]

/-- Jensen's inequality for the exponential under a kernel row:
`exp(∫ κ(x, ·) f) ≤ ∫ κ(x, ·) e^f` for bounded measurable `f`. -/
private theorem apc_ker_jensen (hκ : aperture_Ker N κ) (x : ℝ × ℝ) {f : ℝ × ℝ → ℝ} (hf
    : Measurable f)
    {B : ℝ} (hb : ∀ y, |f y| ≤ B) :
    Real.exp (∫ y in torusBox N, κ x y * f y) ≤
      ∫ y in torusBox N, κ x y * Real.exp (f y) := by
  set m := ∫ y in torusBox N, κ x y * f y with hm
  have hexp : ∀ y, |Real.exp (f y)| ≤ Real.exp B := fun y => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hb y))
  have hlin : ∀ y, Real.exp m * (1 + (f y - m)) ≤ Real.exp (f y) := fun y => by
    have := Real.add_one_le_exp (f y - m)
    calc Real.exp m * (1 + (f y - m)) ≤ Real.exp m * Real.exp (f y - m) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le
      _ = Real.exp (f y) := by rw [← Real.exp_add]; ring_nf
  have hi1 := apc_ker_int hκ x hf hb
  have hi2 := apc_ker_int hκ x (Real.measurable_exp.comp hf) hexp
  have hrow := apc_ker_row hκ x
  have hlow : ∫ y in torusBox N, κ x y * (Real.exp m * (1 + (f y - m))) = Real.exp m := by
    have he : (fun y => κ x y * (Real.exp m * (1 + (f y - m)))) =
        fun y => Real.exp m * (1 - m) * κ x y + Real.exp m * (κ x y * f y) := by
      funext y; ring
    rw [he, integral_add (hrow.const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul, hκ.2.2.2 x, ← hm]
    ring
  rw [← hlow]
  refine integral_mono ?_ hi2 fun y => mul_le_mul_of_nonneg_left (hlin y) (hκ.2.1 x y)
  have he : (fun y => κ x y * (Real.exp m * (1 + (f y - m)))) =
      fun y => Real.exp m * (1 - m) * κ x y + Real.exp m * (κ x y * f y) := by
    funext y; ring
  rw [he]
  exact (hrow.const_mul _).add (hi1.const_mul _)

/-- The kernel average of a jointly measurable function of the point and a parameter is jointly
measurable in the centre and the parameter. -/
private theorem apc_ker_meas {Ω : Type*} [MeasurableSpace Ω] (hκ : aperture_Ker N κ)
    {F : ℝ × ℝ → Ω → ℝ} (hF : Measurable fun p : (ℝ × ℝ) × Ω => F p.1 p.2) :
    Measurable fun p : (ℝ × ℝ) × Ω => ∫ y in torusBox N, κ p.1 y * F y p.2 := by
  have h : Measurable fun r : ((ℝ × ℝ) × Ω) × (ℝ × ℝ) => κ r.1.1 r.2 * F r.2 r.1.2 :=
    (hκ.1.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hF.comp (measurable_snd.prodMk measurable_fst.snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

end AcKernel

/-! ### Bounds at unitary states -/

section AcBounds

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `λ_R` is symmetric. -/
private theorem apc_lam_symm (R : ℝ) (x y : ℝ × ℝ) : sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

omit [NeZero N] in
/-- `0 ≤ λ_R ≤ c_R² · 4/R²`. -/
private theorem apc_lam_bound {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `0 ≤ P_l ≤ 64`. -/
private theorem apc_kerP_le (l : ℕ) (x z : ℝ × ℝ) : kerP N l x z ≤ 64 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  induction l generalizing x z with
  | zero =>
    have h1 := (apc_lam_bound (N := N) one_pos x z).2
    have h2 := sphere_c_sq_le N one_pos hN
    simp only [kerP]
    nlinarith
  | succ l ih =>
    have hR : (0 : ℝ) < 2 ^ (l + 1) := by positivity
    have hK := apc_kerP_ker N l
    have hrow : Integrable (fun y => sphereLam N (2 ^ (l + 1)) x y)
        (volume.restrict (torusBox N)) := by
      refine Integrable.of_integral_ne_zero ?_
      simp_rw [apc_lam_symm (N := N) _ x]
      rw [sphereLam_integral N hR x]; exact one_ne_zero
    have hm : Measurable fun y => kerP N l y z :=
      hK.1.comp (measurable_id.prodMk measurable_const)
    calc kerP N (l + 1) x z = ∫ y in torusBox N, sphereLam N (2 ^ (l + 1)) x y * kerP N l y z :=
          rfl
      _ ≤ ∫ y in torusBox N, sphereLam N (2 ^ (l + 1)) x y * 64 := by
          refine integral_mono (hrow.mul_bdd hm.aestronglyMeasurable (c := 64)
            (ae_of_all _ fun y => ?_)) (hrow.mul_const _) fun y =>
            mul_le_mul_of_nonneg_left (ih y z) (apc_lam_bound hR x y).1
          rw [Real.norm_eq_abs, abs_of_nonneg (hK.2.1 y z)]; exact ih y z
      _ = 64 := by
          rw [integral_mul_const]
          simp_rw [apc_lam_symm (N := N) _ x]
          rw [sphereLam_integral N hR x, one_mul]

/-- Convolution with `P_{n−1}` preserves nonnegativity. -/
private theorem apc_convPrev_nonneg {u : ℝ × ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (n : ℕ) (x : ℝ × ℝ) :
    0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ k =>
    exact setIntegral_nonneg (apc_box_meas N) fun y _ =>
      mul_nonneg ((apc_kerP_ker N k).2.1 x y) (hu y)

/-- `|P_{n−1} ∗ u| ≤ B` for measurable `|u| ≤ B`. -/
private theorem apc_convPrev_abs {u : ℝ × ℝ → ℝ} {B : ℝ} (hb : ∀ y, |u y| ≤ B) (n : ℕ)
    (x : ℝ × ℝ) : |convPrev N n u x| ≤ B := by
  cases n with
  | zero => exact hb x
  | succ k => exact apc_ker_abs (apc_kerP_ker N k) x hb

/-- `‖Σ_k W_{ik}(X_k − X_i)‖² ≤ α_i d_i`. -/
private theorem apc_cent_le {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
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

/-- `d_i ≥ 0` for nonnegative weights. -/
private theorem apc_rowEn_nonneg {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) : 0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

/-- Two sphere tests at one centre are at squared distance at most `64` for `R ≤ N`. -/
private theorem apc_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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

/-- `d_i(f) ≤ 64 α_i` for the sphere test at `0 < R ≤ N`. -/
private theorem apc_rowEn_le {S : Matrix (Site N) (Site N) ℂ} {R : ℝ} (hR : 0 < R)
    (hRN : R ≤ N) (y : ℝ × ℝ) (i : Site N) :
    rowEn (scatW S) (sphereTest N R y) i ≤ 64 * scatAlpha S i := by
  unfold rowEn scatAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm 64]
    exact mul_le_mul_of_nonneg_left (apc_sphere_dist hR hRN y i k) (sq_nonneg _)

/-- `0 ≤ Z_i ≤ d_i` for the sphere test. -/
private theorem apc_rowZ_le {S : Matrix (Site N) (Site N) ℂ} (R : ℝ) (y : ℝ × ℝ) (i : Site N) :
    0 ≤ rowZ (scatW S) (sphereTest N R y) i ∧
      rowZ (scatW S) (sphereTest N R y) i ≤ rowEn (scatW S) (sphereTest N R y) i := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hE := apc_rowEn_nonneg hW (sphereTest N R y) i
  unfold rowZ
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hE
  · rw [div_le_iff₀ h]
    have := apc_cent_le hW (sphereTest N R y) i
    linarith

/-- Each row of a unitary matrix has `Σ_j |S_{ij}|² = 1`. -/
private theorem apc_unitary_row {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) (i : Site N) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `α_i = 2(1 − Re S_ii)` for unitary `S`. -/
private theorem apc_alpha_eq {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ Matrix.unitaryGroup
    (Site N) ℂ)
    (i : Site N) : scatAlpha S i = 2 * (1 - (S i i).re) := by
  have hrow := apc_unitary_row hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  unfold scatAlpha scatW
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
  ring

/-- The diagonal entries of a unitary matrix have norm at most one. -/
private theorem apc_diag_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ Matrix.unitaryGroup
    (Site N) ℂ)
    (i : Site N) : ‖S i i‖ ≤ 1 := by
  have hrow := apc_unitary_row hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

/-- `α_i ≤ 4` for a unitary matrix. -/
private theorem apc_alpha_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ Matrix.unitaryGroup
    (Site N) ℂ)
    (i : Site N) : scatAlpha S i ≤ 4 := by
  rw [apc_alpha_eq hS i]
  have h1 := apc_diag_le hS i
  have h2 := neg_abs_le (S i i).re
  have h3 := Complex.abs_re_le_norm (S i i)
  linarith

/-- `0 ≤ Q_l ≤ 256 N²` for a unitary matrix and `R_l ≤ N`. -/
private theorem apc_testQ_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ N) (x : ℝ × ℝ) :
    0 ≤ testQ (scatW S) l x ∧ testQ (scatW S) l x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ l := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hu0 : ∀ y, 0 ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ l) y) i := fun y =>
    Finset.sum_nonneg fun i _ => apc_rowEn_nonneg hW _ i
  have hub : ∀ y, ∑ i, rowEn (scatW S) (sphereTest N (2 ^ l) y) i ≤ 256 * (N : ℝ) ^ 2 :=
    fun y => calc ∑ i, rowEn (scatW S) (sphereTest N (2 ^ l) y) i ≤ ∑ i, 64 * scatAlpha S i :=
          Finset.sum_le_sum fun i _ => apc_rowEn_le hR hl y i
      _ ≤ ∑ _i : Site N, 64 * 4 :=
          Finset.sum_le_sum fun i _ => by linarith [apc_alpha_le hS i]
      _ = 256 * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast
          ring
  refine ⟨apc_convPrev_nonneg hu0 l x, ?_⟩
  have := apc_convPrev_abs (N := N) (u := fun y => ∑ i, rowEn (scatW S) (sphereTest N (2 ^ l) y) i)
    (B := 256 * (N : ℝ) ^ 2) (fun y => by rw [abs_of_nonneg (hu0 y)]; exact hub y) l x
  exact (le_abs_self _).trans this

/-- `0 ≤ Z_l ≤ 256 N²` over every set of rows, for a unitary matrix and `R_l ≤ N`. -/
private theorem apc_testZ_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) (sel : Finset (Site N)) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ N) (x : ℝ × ℝ) :
    0 ≤ testZ (scatW S) sel l x ∧ testZ (scatW S) sel l x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ l := by positivity
  have hu0 : ∀ y, 0 ≤ ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ l) y) i := fun y =>
    Finset.sum_nonneg fun i _ => (apc_rowZ_le _ y i).1
  have hub : ∀ y, ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ l) y) i ≤ 256 * (N : ℝ) ^ 2 :=
    fun y => by
      calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ l) y) i
          ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ l) y) i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => (apc_rowZ_le _ y i).1)
        _ ≤ ∑ i, 64 * scatAlpha S i :=
            Finset.sum_le_sum fun i _ => (apc_rowZ_le _ y i).2.trans (apc_rowEn_le hR hl y i)
        _ ≤ ∑ _i : Site N, 64 * 4 :=
            Finset.sum_le_sum fun i _ => by linarith [apc_alpha_le hS i]
        _ = 256 * (N : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
            push_cast
            ring
  refine ⟨apc_convPrev_nonneg hu0 l x, ?_⟩
  have := apc_convPrev_abs (N := N)
    (u := fun y => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ l) y) i)
    (B := 256 * (N : ℝ) ^ 2) (fun y => by rw [abs_of_nonneg (hu0 y)]; exact hub y) l x
  exact (le_abs_self _).trans this

/-- `|E_l| ≤ 64 N² K` when `|η_i| α_i ≤ K` at every site and `R_l ≤ N`. -/
private theorem apc_testE_abs {S : Matrix (Site N) (Site N) ℂ} {η : Site N → ℝ} {K : ℝ}
    (hη : ∀ i, |η i| * scatAlpha S i ≤ K) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ N) (x : ℝ × ℝ) :
    |testE (scatW S) η l x| ≤ 64 * (N : ℝ) ^ 2 * K := by
  have hR : (0 : ℝ) < 2 ^ l := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  refine apc_convPrev_abs (fun y => ?_) l x
  calc |∑ i, η i * rowEn (scatW S) (sphereTest N (2 ^ l) y) i|
      ≤ ∑ i, |η i * rowEn (scatW S) (sphereTest N (2 ^ l) y) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Site N, 64 * K := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (apc_rowEn_nonneg hW _ i)]
        calc |η i| * rowEn (scatW S) (sphereTest N (2 ^ l) y) i ≤ |η i| * (64 * scatAlpha S i) :=
              mul_le_mul_of_nonneg_left (apc_rowEn_le hR hl y i) (abs_nonneg _)
          _ = 64 * (|η i| * scatAlpha S i) := by ring
          _ ≤ 64 * K := by linarith [hη i]
    _ = 64 * (N : ℝ) ^ 2 * K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- `0 ≤ P_l ∗ d_• ≤ 64 d` for nonnegative weights. -/
private theorem apc_Pd_bounds (W : Site N → Site N → ℝ) (hW : ∀ j k, 0 ≤ W j k) (l : ℕ) (x
    : ℝ × ℝ) :
    0 ≤ ∑ r, kerP N l x (siteEmb r) * rowEn W (siteVec N) r ∧
      ∑ r, kerP N l x (siteEmb r) * rowEn W (siteVec N) r ≤
        64 * ∑ r, rowEn W (siteVec N) r := by
  refine ⟨Finset.sum_nonneg fun r _ => mul_nonneg ((apc_kerP_ker N l).2.1 _ _)
    (apc_rowEn_nonneg hW _ r), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_right (apc_kerP_le l x _) (apc_rowEn_nonneg hW _ r)

/-- `d ≤ N² · 8N²/π²` for a unitary matrix, as a sum of row energies of the chord data. -/
private theorem apc_sum_rowEn_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) :
    ∑ r, rowEn (scatW S) (siteVec N) r ≤ (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have h := transEnergy_le hS
  rw [transEnergy_eq_sum_siteEnergy] at h
  simpa only [siteEnergy_eq_rowEn] using h

end AcBounds

/-! ### The copy weights and the generator -/

section AcCopy

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- At most `n_cp` copies are open. -/
private theorem apc_openCount_le (A : Finset (ι × Fin ncp)) (i : ι) : openCount A i ≤ ncp := by
  unfold openCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `β ≥ 0` for `τ ≤ 1`. -/
private theorem apc_beta_nonneg {τ : ℝ} (hτ1 : τ ≤ 1) : 0 ≤ copyBeta τ ncp :=
  div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- `t ≥ τ` for `τ ≤ 1`. -/
private theorem apc_copyT_ge {τ : ℝ} (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (i : ι) :
    τ ≤ copyT τ A i :=
  le_add_of_nonneg_right (mul_nonneg (apc_beta_nonneg hτ1) (Nat.cast_nonneg _))

/-- `0 ≤ p ≤ β/τ` for `0 < τ ≤ 1`. -/
private theorem apc_copyP_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (A : Finset (ι × Fin ncp)) (i
    : ι) :
    0 ≤ copyP τ A i ∧ copyP τ A i ≤ copyBeta τ ncp / τ := by
  have ht := apc_copyT_ge hτ1 A i
  exact ⟨div_nonneg (apc_beta_nonneg hτ1) (hτ0.le.trans ht),
    div_le_div_of_nonneg_left (apc_beta_nonneg hτ1) hτ0 ht⟩

/-- `0 ≤ ω ≤ 1` for `0 < τ ≤ 1`. -/
private theorem apc_copyOmega_mem {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (i : ι) : 0 ≤ copyOmega τ A i ∧ copyOmega τ A i ≤ 1 := by
  have hβ : 0 ≤ copyBeta τ ncp := apc_beta_nonneg hτ1
  have hn := Nat.cast_nonneg (α := ℝ) (openCount A i)
  have ht : 0 < copyT τ A i := by
    have := mul_nonneg hβ hn
    unfold copyT; linarith
  refine ⟨mul_nonneg hn (div_nonneg hβ ht.le), ?_⟩
  unfold copyOmega copyP
  rw [mul_div_assoc', div_le_one ht]
  unfold copyT
  linarith

/-- With an open copy, `0 < p < 1` and `p(1 − p) ≥ βτ`. -/
private theorem apc_copyP_open (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 ∧
      copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by exact_mod_cast apc_openCount_le A i
  set t := copyT τ A i with htdef
  have hte : t = τ + copyBeta τ ncp * openCount A i := rfl
  have ht1 : t ≤ 1 := by rw [hte]; nlinarith
  have htβ : τ ≤ t - copyBeta τ ncp := by rw [hte]; nlinarith
  have ht0 : 0 < t := by linarith
  refine ⟨div_pos hβ ht0, ?_, ?_⟩
  · rw [copyP, div_lt_one ht0]; linarith
  · have hpe : copyP τ A i * (1 - copyP τ A i) =
        copyBeta τ ncp * (t - copyBeta τ ncp) / t ^ 2 := by
      unfold copyP
      rw [← htdef]
      field_simp
    rw [hpe, le_div_iff₀ (by positivity)]
    have h1 : t ^ 2 ≤ 1 := by nlinarith
    have h2 : copyBeta τ ncp * τ ≤ copyBeta τ ncp * (t - copyBeta τ ncp) :=
      mul_le_mul_of_nonneg_left htβ hβ.le
    nlinarith [mul_pos hβ hτ0]

/-- `|μ| ≤ 1/(1 − |b|)` for a probability law of the shift and `|b| < 1`. -/
private theorem apc_closeMean_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ}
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

/-- `|μ| α ≤ 2/(p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary `S`,
`0 < p < 1`. -/
private theorem apc_mean_alpha_le {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * scatAlpha S i ≤ 2 / (p * (1 - p)) := by
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hR : 0 ≤ 2 / (p * (1 - p)) := by positivity
  rw [apc_alpha_eq hS i]
  have hs := apc_diag_le hS i
  set s := S i i with hsdef
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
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
  rcases eq_or_lt_of_le hre with heq | hlt
  · rw [heq, sub_self, mul_zero, mul_zero]; exact hR
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by
    have : 0 < 1 - s.re := by linarith
    have : 0 < 1 - p := by linarith
    positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ := apc_closeMean_le (ν := ν) hβ hb1
  have h1b : 0 < 1 - ‖b‖ := by linarith
  have hden : p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ := by
    have : ‖b‖ ^ 2 ≤ ‖b‖ := by nlinarith [norm_nonneg b]
    nlinarith
  have h1s : 0 < 1 - s.re := by linarith
  calc ‖closeMean ν β b‖ * (2 * (1 - s.re)) ≤ 1 / (1 - ‖b‖) * (2 * (1 - s.re)) :=
        mul_le_mul_of_nonneg_right hμ (by linarith)
    _ ≤ 1 / (p * (1 - p) * (1 - s.re)) * (2 * (1 - s.re)) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hden)
          (by linarith)
    _ = 2 / (p * (1 - p)) := by
        field_simp

/-- The weights `η_i = |μ_i| + 1 − ω_i + p_i` of the angular cost obey
`|η_i| α_i ≤ 2/(βτ) + 4 + 4β/τ` at every state of a sample with nonnegative strengths. -/
private theorem apc_weight_le (e : Experiment) [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (i : Site e.N) :
    |‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i| *
        scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) + 4 + 4 * (copyBeta e.τ e.ncp / e.τ) := by
  have hS := (e.state_unitary hτ0.le hτ1.le hw A y).1
  have hn0 : (0 : ℝ) < e.ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) hn0
  obtain ⟨hω0, hω1⟩ := apc_copyOmega_mem hτ0 hτ1.le (e.closed A) i
  obtain ⟨hp0, hp1⟩ := apc_copyP_mem hτ0 hτ1.le (e.closed A) i
  have hα0 : 0 ≤ scatAlpha (e.state w A y) i := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hα4 := apc_alpha_le hS i
  have hμ : ‖e.copyMean w A y i‖ * scatAlpha (e.state w A y) i ≤
      2 / (copyBeta e.τ e.ncp * e.τ) := by
    unfold Experiment.copyMean
    split_ifs with hn
    · obtain ⟨hq0, hq1, hqq⟩ := apc_copyP_open hncp hτ0 hτ1 (e.closed A) i hn
      refine (apc_mean_alpha_le hS i hq0 hq1 e.shift hβ).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hβ hτ0) hqq
    · rw [norm_zero, zero_mul]; positivity
  have hη0 : 0 ≤ ‖e.copyMean w A y i‖ + 1 - copyOmega e.τ (e.closed A) i +
      copyP e.τ (e.closed A) i := by linarith [norm_nonneg (e.copyMean w A y i)]
  rw [abs_of_nonneg hη0]
  have h2 : (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
      scatAlpha (e.state w A y) i ≤ 4 + 4 * (copyBeta e.τ e.ncp / e.τ) := by
    have h3 : 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i ≤
        1 + copyBeta e.τ e.ncp / e.τ := by linarith
    have h4 : 0 ≤ 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i := by linarith
    calc (1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) *
          scatAlpha (e.state w A y) i ≤ (1 + copyBeta e.τ e.ncp / e.τ) * 4 :=
          mul_le_mul h3 hα4 hα0 (by positivity)
      _ = 4 + 4 * (copyBeta e.τ e.ncp / e.τ) := by ring
  nlinarith

end AcCopy

/-- `|𝓛Φ| ≤ 2mB` for a state function with `|Φ| ≤ B`. -/
private theorem apc_gen_abs {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {Φ : Finset (Fin m) → (Fin m → ℝ) → ℝ} {B : ℝ} (hΦ : ∀ A y, |Φ A y| ≤ B)
    (A : Finset (Fin m)) (y : Fin m → ℝ) :
    |clockGen (fun _ => ν) (fun A y _ => Φ A y) A y 0| ≤ m * (2 * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hΦ A y)
  unfold clockGen
  have hterm : ∀ a, ‖∫ z, (Φ (insert a A) (Function.update y a z) - Φ A y) ∂ν‖ ≤ 2 * B := by
    intro a
    have h := norm_integral_le_of_norm_le_const (μ := ν) (C := 2 * B)
      (f := fun z => Φ (insert a A) (Function.update y a z) - Φ A y) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        have h1 := hΦ (insert a A) (Function.update y a z)
        have h2 := hΦ A y
        calc |Φ (insert a A) (Function.update y a z) - Φ A y|
            ≤ |Φ (insert a A) (Function.update y a z)| + |Φ A y| := abs_sub _ _
          _ ≤ 2 * B := by linarith)
    rwa [probReal_univ, mul_one] at h
  calc |∑ a ∈ Aᶜ, ∫ z, (Φ (insert a A) (Function.update y a z) - Φ A y) ∂ν|
      ≤ ∑ a ∈ Aᶜ, |∫ z, (Φ (insert a A) (Function.update y a z) - Φ A y) ∂ν| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Aᶜ, 2 * B := Finset.sum_le_sum fun a _ => by
        rw [← Real.norm_eq_abs]; exact hterm a
    _ ≤ ∑ _a : Fin m, 2 * B :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by linarith)
    _ = m * (2 * B) := by simp

/-! ### Bounded measurable functions of the point -/

section AcBdd

variable {N : ℕ}

/-- A bounded measurable function of the point. -/
def aperture_Bdd (f : ℝ × ℝ → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ y, |f y| ≤ B

private theorem apc_B_const (c : ℝ) : aperture_Bdd fun _ => c
    := ⟨measurable_const, |c|, fun _ => le_rfl⟩

private theorem apc_B_add {f g : ℝ × ℝ → ℝ} (hf : aperture_Bdd f) (hg : aperture_Bdd g)
    : aperture_Bdd fun y => f y + g y := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, B', hB'⟩ := hg
  exact ⟨hfm.add hgm, B + B', fun y => (abs_add_le _ _).trans (add_le_add (hB y) (hB' y))⟩

private theorem apc_B_sub {f g : ℝ × ℝ → ℝ} (hf : aperture_Bdd f) (hg : aperture_Bdd g)
    : aperture_Bdd fun y => f y - g y := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, B', hB'⟩ := hg
  exact ⟨hfm.sub hgm, B + B', fun y => (abs_sub _ _).trans (add_le_add (hB y) (hB' y))⟩

private theorem apc_B_mul {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : aperture_Bdd f)
    : aperture_Bdd fun y => c * f y := by
  obtain ⟨hfm, B, hB⟩ := hf
  exact ⟨measurable_const.mul hfm, |c| * B, fun y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg c)⟩

private theorem apc_B_abs {f : ℝ × ℝ → ℝ} (hf : aperture_Bdd f) : aperture_Bdd fun y => |f y| := by
  obtain ⟨hfm, B, hB⟩ := hf
  exact ⟨continuous_abs.measurable.comp hfm, B, fun y => by rw [abs_abs]; exact hB y⟩

private theorem apc_B_max {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : aperture_Bdd f) :
    aperture_Bdd fun y => max c (f y) := by
  obtain ⟨hfm, B, hB⟩ := hf
  refine ⟨measurable_const.max hfm, |c| + B, fun y => ?_⟩
  simp only
  rcases le_total c (f y) with h | h
  · rw [max_eq_right h]; linarith [hB y, abs_nonneg c]
  · rw [max_eq_left h]; linarith [hB y, abs_nonneg (f y)]

private theorem apc_B_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, aperture_Bdd
    (f i)) :
    aperture_Bdd fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using apc_B_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact apc_B_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem apc_B_ker {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) {f : ℝ × ℝ → ℝ} (hf
    : aperture_Bdd f) :
    aperture_Bdd fun x => ∫ y in torusBox N, κ x y * f y := by
  obtain ⟨hfm, B, hB⟩ := hf
  refine ⟨?_, B, fun x => apc_ker_abs hκ x hB⟩
  have h := apc_ker_meas (Ω := Unit) hκ (F := fun y _ => f y) (hfm.comp measurable_fst)
  exact h.comp (measurable_id.prodMk (measurable_const (a := ())))

/-- The kernel average is additive on bounded measurable functions. -/
private theorem apc_ker_add {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) (x : ℝ × ℝ)
    {f g : ℝ × ℝ → ℝ} (hf : aperture_Bdd f) (hg : aperture_Bdd g) :
    ∫ y in torusBox N, κ x y * (f y + g y) =
      (∫ y in torusBox N, κ x y * f y) + ∫ y in torusBox N, κ x y * g y := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, B', hB'⟩ := hg
  simp_rw [mul_add]
  exact integral_add (apc_ker_int hκ x hfm hB) (apc_ker_int hκ x hgm hB')

/-- The kernel average is subtractive on bounded measurable functions. -/
private theorem apc_ker_sub {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) (x : ℝ × ℝ)
    {f g : ℝ × ℝ → ℝ} (hf : aperture_Bdd f) (hg : aperture_Bdd g) :
    ∫ y in torusBox N, κ x y * (f y - g y) =
      (∫ y in torusBox N, κ x y * f y) - ∫ y in torusBox N, κ x y * g y := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, B', hB'⟩ := hg
  simp_rw [mul_sub]
  exact integral_sub (apc_ker_int hκ x hfm hB) (apc_ker_int hκ x hgm hB')

/-- The kernel average commutes with a constant factor. -/
private theorem apc_ker_cmul {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (x : ℝ × ℝ) (c : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ y in torusBox N, κ x y * (c * f y) = c * ∫ y in torusBox N, κ x y * f y := by
  simp_rw [mul_left_comm (κ x _) c]
  exact integral_const_mul _ _

/-- The kernel average commutes with finite sums of bounded measurable functions. -/
private theorem apc_ker_sum {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) (x : ℝ × ℝ) {ι : Type*}
    (s : Finset ι) {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, aperture_Bdd (f i)) :
    ∫ y in torusBox N, κ x y * ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y in torusBox N, κ x y * f i y := by
  simp_rw [Finset.mul_sum]
  refine integral_finsetSum s fun i hi => ?_
  obtain ⟨hfm, B, hB⟩ := hf i hi
  exact apc_ker_int hκ x hfm hB

/-- Monotonicity of the kernel average on bounded measurable functions. -/
private theorem apc_ker_le {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) (x : ℝ × ℝ)
    {f g : ℝ × ℝ → ℝ} (hf : aperture_Bdd f) (hg : aperture_Bdd g) (hfg : ∀ y, f y ≤ g y) :
    ∫ y in torusBox N, κ x y * f y ≤ ∫ y in torusBox N, κ x y * g y := by
  obtain ⟨hfm, B, hB⟩ := hf
  obtain ⟨hgm, B', hB'⟩ := hg
  exact integral_mono (apc_ker_int hκ x hfm hB) (apc_ker_int hκ x hgm hB')
    fun y => mul_le_mul_of_nonneg_left (hfg y) (hκ.2.1 x y)

/-- The kernel average of a nonnegative function is nonnegative. -/
private theorem apc_ker_nonneg {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) (x : ℝ × ℝ)
    {f : ℝ × ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ ∫ y in torusBox N, κ x y * f y :=
  integral_nonneg fun y => mul_nonneg (hκ.2.1 x y) (hf y)

/-- The kernel average of a constant is the constant. -/
private theorem apc_ker_const {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) (x : ℝ × ℝ) (c : ℝ) :
    ∫ y in torusBox N, κ x y * c = c := by
  rw [integral_mul_const, hκ.2.2.2 x, one_mul]

end AcBdd

/-! ### The pathwise comparison at one centre, §43.1.4 -/

section AcPath

variable {N : ℕ} {κ : ℝ × ℝ → ℝ × ℝ → ℝ}

/-- The kernel average of a finite weighted sum. -/
private theorem apc_ker_wsum (hκ : aperture_Ker N κ) (x : ℝ × ℝ) (s : Finset ℕ) (h : ℕ → ℝ)
    {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ m, aperture_Bdd (f m)) :
    ∫ y in torusBox N, κ x y * ∑ m ∈ s, h m * f m y =
      ∑ m ∈ s, h m * ∫ y in torusBox N, κ x y * f m y := by
  rw [apc_ker_sum hκ x s (f := fun m y => h m * f m y) fun m _ => apc_B_mul _ (hf m)]
  exact Finset.sum_congr rfl fun m _ => apc_ker_cmul x (h m) (f m)

/-- Bounded measurable weighted sums. -/
private theorem apc_B_wsum (s : Finset ℕ) (h : ℕ → ℝ) {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ m, aperture_Bdd
    (f m)) :
    aperture_Bdd fun y => ∑ m ∈ s, h m * f m y :=
  apc_B_sum s fun m _ => apc_B_mul _ (hf m)

/-- A sum of nonnegative terms over `range i` is at most the sum over `range j`, `i ≤ j`. -/
private theorem apc_range_mono {i j : ℕ} (hij : i ≤ j) {u : ℕ → ℝ} (hu : ∀ m, 0 ≤ u m) :
    ∑ m ∈ Finset.range i, u m ≤ ∑ m ∈ Finset.range j, u m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hij)
    fun m _ _ => hu m

/-- The pathwise comparison of §43.1.4 at one centre `x`, for abstract node families: with the
decompositions (43.5) of `Q_n` and `Q_k`, the generator bounds of (42.5), the signed
comparison (43.4), the martingale bounds by `U_n`, `U_k` and the initial bound,
`Q_n(i) − 𝒦 ∗ Q_k(i) + (3/2) J_n(i)` is at most the right side of (43.8) before smoothing. -/
private theorem apc_path (hκ : aperture_Ker N κ) (x : ℝ × ℝ) (h : ℕ → ℝ) (hh : ∀ m, 0 ≤ h m)
    (qn qk gn gk mn mk zn zk fn fk en ek pn pk : ℕ → ℝ × ℝ → ℝ) (Un Uk : ℝ × ℝ → ℝ)
    {Cd Cs s θ : ℝ} (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hs : 0 ≤ s) (hθ : 0 ≤ θ) {i j : ℕ}
    (hij : i ≤ j)
    (hqk : ∀ m, aperture_Bdd (qk m)) (hgk : ∀ m, aperture_Bdd (gk m))
    (hmk : ∀ m, aperture_Bdd (mk m)) (hzk : ∀ m, aperture_Bdd (zk m))
    (hfk : ∀ m, aperture_Bdd (fk m)) (hek : ∀ m, aperture_Bdd (ek m))
    (hpk : ∀ m, aperture_Bdd (pk m)) (hUk : aperture_Bdd Uk)
    (hfk0 : ∀ m y, 0 ≤ fk m y) (hpn0 : ∀ m, 0 ≤ pn m x)
    (hsn : qn i x = qn 0 x + (∑ m ∈ Finset.range i, h m * gn m x) + mn i x)
    (hsk : ∀ y, qk i y = qk 0 y + (∑ m ∈ Finset.range i, h m * gk m y) + mk i y)
    (hgn : ∀ m, |gn m x + 2 * zn m x| ≤ Cd * en m x)
    (hgk' : ∀ m y, |gk m y + 2 * zk m y| ≤ Cd * ek m y)
    (hsg : ∀ m, (∫ y in torusBox N, κ x y * zk m y) - zn m x ≤
      (∫ y in torusBox N, κ x y * fk m y) - fn m x + Cs * s * pn m x)
    (hmn : |mn i x| ≤ Un x + (∑ m ∈ Finset.range i, h m * fn m x) / 2 +
      θ * (∑ m ∈ Finset.range i, h m * pn m x) / 2)
    (hmk' : ∀ y, |mk i y| ≤ Uk y + (∑ m ∈ Finset.range i, h m * fk m y) / 2 +
      θ * (∑ m ∈ Finset.range i, h m * pk m y) / 2)
    (hin : qn 0 x ≤ pn 0 x) (hP : ∀ m, ∫ y in torusBox N, κ x y * pk m y = pn m x) :
    qn i x - (∫ y in torusBox N, κ x y * qk i y) +
        3 / 2 * ∑ m ∈ Finset.range i, h m * fn m x ≤
      (∫ y in torusBox N, κ x y * |qk 0 y - pk 0 y|) +
      5 / 2 * (∫ y in torusBox N, κ x y * ∑ m ∈ Finset.range j, h m * fk m y) +
      (2 * Cs * s + θ) * (∑ m ∈ Finset.range j, h m * pn m x) +
      Cd * (∑ m ∈ Finset.range j, h m * (|en m x| + ∫ y in torusBox N, κ x y * |ek m y|)) +
      Un x + ∫ y in torusBox N, κ x y * Uk y := by
  -- the decomposition of `𝒦 ∗ Q_k(i)`
  have hKq : (∫ y in torusBox N, κ x y * qk i y) = (∫ y in torusBox N, κ x y * qk 0 y) +
      (∑ m ∈ Finset.range i, h m * ∫ y in torusBox N, κ x y * gk m y) +
      ∫ y in torusBox N, κ x y * mk i y := by
    have e1 : (fun y => κ x y * qk i y) = fun y => κ x y *
        ((qk 0 y + ∑ m ∈ Finset.range i, h m * gk m y) + mk i y) :=
      funext fun y => by rw [hsk y]
    rw [e1, apc_ker_add hκ x (apc_B_add (hqk 0) (apc_B_wsum _ h hgk)) (hmk i),
      apc_ker_add hκ x (hqk 0) (apc_B_wsum _ h hgk), apc_ker_wsum hκ x _ h hgk]
  -- the generator step
  have hg : ∀ m, gn m x - (∫ y in torusBox N, κ x y * gk m y) ≤
      2 * ((∫ y in torusBox N, κ x y * fk m y) - fn m x + Cs * s * pn m x) +
        Cd * (|en m x| + ∫ y in torusBox N, κ x y * |ek m y|) := by
    intro m
    have h1 : gn m x ≤ -2 * zn m x + Cd * |en m x| := by
      have := (abs_le.1 (hgn m)).2
      have := mul_le_mul_of_nonneg_left (le_abs_self (en m x)) hCd
      linarith
    have hlow : ∀ y, (-2) * zk m y - Cd * |ek m y| ≤ gk m y := fun y => by
      have := (abs_le.1 (hgk' m y)).1
      have := mul_le_mul_of_nonneg_left (le_abs_self (ek m y)) hCd
      linarith
    have h2 := apc_ker_le hκ x (apc_B_sub (apc_B_mul (-2) (hzk m))
      (apc_B_mul Cd (apc_B_abs (hek m)))) (hgk m) hlow
    rw [apc_ker_sub hκ x (apc_B_mul (-2) (hzk m)) (apc_B_mul Cd (apc_B_abs (hek m))),
      apc_ker_cmul, apc_ker_cmul] at h2
    have h3 := hsg m
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hgs : (∑ m ∈ Finset.range i, h m * gn m x) -
      ∑ m ∈ Finset.range i, h m * (∫ y in torusBox N, κ x y * gk m y) ≤
      2 * (∑ m ∈ Finset.range i, h m * ∫ y in torusBox N, κ x y * fk m y) -
        2 * (∑ m ∈ Finset.range i, h m * fn m x) +
        2 * Cs * s * (∑ m ∈ Finset.range i, h m * pn m x) +
        Cd * (∑ m ∈ Finset.range i,
          h m * (|en m x| + ∫ y in torusBox N, κ x y * |ek m y|)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have := mul_le_mul_of_nonneg_left (hg m) (hh m)
    nlinarith
  -- the martingale of `Q_k`
  have hKD : (∫ y in torusBox N, κ x y * ∑ m ∈ Finset.range i, h m * pk m y) =
      ∑ m ∈ Finset.range i, h m * pn m x := by
    rw [apc_ker_wsum hκ x _ h hpk]
    exact Finset.sum_congr rfl fun m _ => by rw [hP m]
  have hKJ : (∫ y in torusBox N, κ x y * ∑ m ∈ Finset.range i, h m * fk m y) =
      ∑ m ∈ Finset.range i, h m * ∫ y in torusBox N, κ x y * fk m y :=
    apc_ker_wsum hκ x _ h hfk
  have hJB := apc_B_wsum (Finset.range i) h hfk
  have hDB := apc_B_wsum (Finset.range i) h hpk
  have hmk2 : -(∫ y in torusBox N, κ x y * mk i y) ≤ (∫ y in torusBox N, κ x y * Uk y) +
      (1 / 2) * (∫ y in torusBox N, κ x y * ∑ m ∈ Finset.range i, h m * fk m y) +
      (θ / 2) * ∫ y in torusBox N, κ x y * ∑ m ∈ Finset.range i, h m * pk m y := by
    have hle := apc_ker_le hκ x (apc_B_mul (-1) (hmk i))
      (apc_B_add (apc_B_add hUk (apc_B_mul (1 / 2) hJB)) (apc_B_mul (θ / 2) hDB))
      (fun y => by have := neg_abs_le (mk i y); have := hmk' y; linarith)
    rw [apc_ker_cmul, apc_ker_add hκ x (apc_B_add hUk (apc_B_mul (1 / 2) hJB))
      (apc_B_mul (θ / 2) hDB), apc_ker_add hκ x hUk (apc_B_mul (1 / 2) hJB),
      apc_ker_cmul, apc_ker_cmul] at hle
    linarith
  -- the initial term
  have hinit : qn 0 x - (∫ y in torusBox N, κ x y * qk 0 y) ≤
      ∫ y in torusBox N, κ x y * |qk 0 y - pk 0 y| := by
    have hle := apc_ker_le hκ x (apc_B_sub (hpk 0) (hqk 0))
      (apc_B_abs (apc_B_sub (hqk 0) (hpk 0)))
      (fun y => by rw [abs_sub_comm]; exact le_abs_self _)
    rw [apc_ker_sub hκ x (hpk 0) (hqk 0), hP 0] at hle
    linarith
  -- monotonicity in the node
  have hTj : (∫ y in torusBox N, κ x y * ∑ m ∈ Finset.range i, h m * fk m y) ≤
      ∫ y in torusBox N, κ x y * ∑ m ∈ Finset.range j, h m * fk m y :=
    apc_ker_le hκ x hJB (apc_B_wsum _ h hfk) fun y =>
      apc_range_mono hij fun m => mul_nonneg (hh m) (hfk0 m y)
  have hDj : ∑ m ∈ Finset.range i, h m * pn m x ≤ ∑ m ∈ Finset.range j, h m * pn m x :=
    apc_range_mono hij fun m => mul_nonneg (hh m) (hpn0 m)
  have hEj : ∑ m ∈ Finset.range i, h m * (|en m x| + ∫ y in torusBox N, κ x y * |ek m y|) ≤
      ∑ m ∈ Finset.range j, h m * (|en m x| + ∫ y in torusBox N, κ x y * |ek m y|) :=
    apc_range_mono hij fun m => mul_nonneg (hh m)
      (add_nonneg (abs_nonneg _) (apc_ker_nonneg hκ x fun y => abs_nonneg _))
  have hcoef : 0 ≤ 2 * Cs * s + θ := by positivity
  have h5 := mul_le_mul_of_nonneg_left hTj (by norm_num : (0 : ℝ) ≤ 5 / 2)
  have h6 := mul_le_mul_of_nonneg_left hDj hcoef
  have h7 := mul_le_mul_of_nonneg_left hEj hCd
  have h8 := (le_abs_self (mn i x)).trans hmn
  rw [hKq, hsn]
  rw [hKD] at hmk2
  rw [hKJ] at hmk2 hTj h5
  nlinarith

/-- The smoothing step of §43.1.4: if `𝒦(x, z) ≤ C_s ∫ 𝒦(x, y) g(y − z) dy`, then
`𝒦 ∗ f(x) ≤ C_s (H + 𝒦 ∗ (g ∗ f − H)_+(x))` for bounded measurable `f, g ≥ 0`. -/
private theorem apc_smooth (hκ : aperture_Ker N κ) (x : ℝ × ℝ) {g f : ℝ × ℝ → ℝ}
    (hgm : Measurable g) {Bg : ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgB : ∀ z, g z ≤ Bg)
    (hfm : Measurable f) {Bf : ℝ} (hf0 : ∀ z, 0 ≤ f z) (hfB : ∀ z, f z ≤ Bf) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hsm : ∀ z, κ x z ≤ Cs * ∫ y in torusBox N, κ x y * g (y - z))
    (hA : aperture_Bdd fun y => ∫ z in torusBox N, g (y - z) * f z) (H : ℝ) :
    ∫ z in torusBox N, κ x z * f z ≤
      Cs * (H + ∫ y in torusBox N, κ x y * max 0 ((∫ z in torusBox N, g (y - z) * f z) - H)) := by
  have hgB' : ∀ z, |g z| ≤ Bg := fun z => by rw [abs_of_nonneg (hg0 z)]; exact hgB z
  have hfB' : ∀ z, |f z| ≤ Bf := fun z => by rw [abs_of_nonneg (hf0 z)]; exact hfB z
  have hBg : 0 ≤ Bg := (hg0 0).trans (hgB 0)
  have hBf : 0 ≤ Bf := (hf0 0).trans (hfB 0)
  set μ := volume.restrict (torusBox N) with hμ
  have hFm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => κ x q.2 * g (q.2 - q.1) :=
    (hκ.1.comp (measurable_const.prodMk measurable_snd)).mul
      (hgm.comp (measurable_snd.sub measurable_fst))
  have hGm : Measurable fun z => ∫ y in torusBox N, κ x y * g (y - z) :=
    (hFm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hGB : ∀ z, |∫ y in torusBox N, κ x y * g (y - z)| ≤ Bg := fun z =>
    apc_ker_abs hκ x fun y => hgB' (y - z)
  -- step 1: the smoothing bound under the integral
  have h1 : ∫ z in torusBox N, κ x z * f z ≤
      ∫ z in torusBox N, (Cs * ∫ y in torusBox N, κ x y * g (y - z)) * f z := by
    refine integral_mono (apc_ker_int hκ x hfm hfB') ?_ fun z =>
      mul_le_mul_of_nonneg_right (hsm z) (hf0 z)
    refine Integrable.of_bound ((measurable_const.mul hGm).mul hfm).aestronglyMeasurable
      (Cs * Bg * Bf) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hCs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hGB z) hCs) (hfB' z) (abs_nonneg _)
      (by positivity)
  -- step 2: Fubini
  have hint : Integrable (Function.uncurry fun z y => κ x y * (g (y - z) * f z)) (μ.prod μ) := by
    have hk : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (1 : ℝ) * κ x q.2) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod (apc_ker_row hκ x)
    have hbm : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (q.2 - q.1) * f q.1 :=
      (hgm.comp (measurable_snd.sub measurable_fst)).mul (hfm.comp measurable_fst)
    have hb := hk.bdd_mul (c := Bg * Bf) hbm.aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hgB' _) (hfB' _) (abs_nonneg _) hBg)
    refine hb.congr (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry_def]
    ring
  have h2 : ∫ z in torusBox N, (Cs * ∫ y in torusBox N, κ x y * g (y - z)) * f z =
      Cs * ∫ y in torusBox N, κ x y * ∫ z in torusBox N, g (y - z) * f z := by
    have e1 : (fun z => (Cs * ∫ y in torusBox N, κ x y * g (y - z)) * f z) =
        fun z => Cs * ∫ y in torusBox N, κ x y * (g (y - z) * f z) := by
      funext z
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      ring
    rw [e1, integral_const_mul]
    congr 1
    rw [integral_integral_swap hint]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [integral_const_mul]
  -- step 3: the excess over `H`
  have h3 : ∫ y in torusBox N, κ x y * ∫ z in torusBox N, g (y - z) * f z ≤
      H + ∫ y in torusBox N, κ x y * max 0 ((∫ z in torusBox N, g (y - z) * f z) - H) := by
    have hE := apc_B_max 0 (apc_B_sub hA (apc_B_const H))
    have hle := apc_ker_le hκ x hA (apc_B_add (apc_B_const H) hE) fun y => by
      have := le_max_right 0 ((∫ z in torusBox N, g (y - z) * f z) - H)
      linarith
    rw [apc_ker_add hκ x (apc_B_const H) hE, apc_ker_const hκ x] at hle
    exact hle
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h3 hCs
  linarith

end AcPath

/-! ### Centre averages of a.e. bounded jointly measurable fields -/

section AcField

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A bounded measurable function of the point is integrable on the box. -/
private theorem apc_B_int {f : ℝ × ℝ → ℝ} (hf : aperture_Bdd f) : Integrable f (volume.restrict
    (torusBox N)) :=
  let ⟨hm, B, hB⟩ := hf
  Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun y => by
    rw [Real.norm_eq_abs]; exact hB y)

/-- A jointly measurable field of the point and the sample, bounded uniformly in the point for
a.e. sample. -/
def aperture_Fld (F : ℝ × ℝ → Ω → ℝ) : Prop :=
  Measurable (fun p : (ℝ × ℝ) × Ω => F p.1 p.2) ∧ ∃ B, ∀ᵐ ω ∂μ, ∀ x, |F x ω| ≤ B

variable {μ}

private theorem apc_G_int_prod {F : ℝ × ℝ → Ω → ℝ} (hF : aperture_Fld μ F) :
    Integrable (fun p : (ℝ × ℝ) × Ω => F p.1 p.2) ((volume.restrict (torusBox N)).prod μ) := by
  obtain ⟨hm, B, hB⟩ := hF
  refine Integrable.of_bound hm.aestronglyMeasurable B
    ((Measure.quasiMeasurePreserving_snd.ae hB).mono fun p h => ?_)
  rw [Real.norm_eq_abs]
  exact h p.1

private theorem apc_G_int {F : ℝ × ℝ → Ω → ℝ} (hF : aperture_Fld μ F) (x : ℝ × ℝ) : Integrable
    (F x) μ := by
  obtain ⟨hm, B, hB⟩ := hF
  refine Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    B (hB.mono fun ω h => ?_)
  rw [Real.norm_eq_abs]
  exact h x

private theorem apc_G_mean {F : ℝ × ℝ → Ω → ℝ} (hF : aperture_Fld μ F)
    : aperture_Bdd fun x => ∫ ω, F x ω ∂μ := by
  obtain ⟨hm, B, hB⟩ := hF
  refine ⟨(hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable, B * μ.real Set.univ,
    fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (hB.mono fun ω h => by rw [Real.norm_eq_abs]; exact h x)

omit [IsFiniteMeasure μ] in
private theorem apc_G_add {F G : ℝ × ℝ → Ω → ℝ} (hF : aperture_Fld μ F) (hG : aperture_Fld μ G) :
    aperture_Fld μ fun x ω => F x ω + G x ω := by
  obtain ⟨hFm, B, hB⟩ := hF
  obtain ⟨hGm, B', hB'⟩ := hG
  refine ⟨hFm.add hGm, B + B', (hB.and hB').mono fun ω h x => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (h.1 x) (h.2 x))

omit [IsFiniteMeasure μ] in
private theorem apc_G_cmul {F : ℝ × ℝ → Ω → ℝ} (c : ℝ) (hF : aperture_Fld μ F) :
    aperture_Fld μ fun x ω => c * F x ω := by
  obtain ⟨hFm, B, hB⟩ := hF
  refine ⟨measurable_const.mul hFm, |c| * B, hB.mono fun ω h x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)

omit [IsFiniteMeasure μ] in
private theorem apc_G_abs {F : ℝ × ℝ → Ω → ℝ} (hF : aperture_Fld μ F)
    : aperture_Fld μ fun x ω => |F x ω| := by
  obtain ⟨hFm, B, hB⟩ := hF
  exact ⟨continuous_abs.measurable.comp hFm, B, hB.mono fun ω h x => by rw [abs_abs]; exact h x⟩

omit [IsFiniteMeasure μ] in
private theorem apc_G_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → Ω → ℝ}
    (hF : ∀ i ∈ s, aperture_Fld μ (F i)) : aperture_Fld μ fun x ω => ∑ i ∈ s, F i x ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, 0, ae_of_all _ fun ω x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact apc_G_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

omit [IsFiniteMeasure μ] in
private theorem apc_G_ker {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) {F : ℝ × ℝ → Ω → ℝ}
    (hF : aperture_Fld μ F) : aperture_Fld μ fun x ω => ∫ y in torusBox N, κ x y * F y ω := by
  obtain ⟨hFm, B, hB⟩ := hF
  exact ⟨apc_ker_meas hκ hFm, B, hB.mono fun ω h x => apc_ker_abs hκ x h⟩

/-- Additivity of the centre average `∫_x ∫_ω`. -/
private theorem apc_avg_add {F G : ℝ × ℝ → Ω → ℝ} (hF : aperture_Fld μ F) (hG : aperture_Fld μ G) :
    ∫ x in torusBox N, ∫ ω, (F x ω + G x ω) ∂μ =
      (∫ x in torusBox N, ∫ ω, F x ω ∂μ) + ∫ x in torusBox N, ∫ ω, G x ω ∂μ := by
  have e1 : (fun x => ∫ ω, (F x ω + G x ω) ∂μ) =
      fun x => (∫ ω, F x ω ∂μ) + ∫ ω, G x ω ∂μ :=
    funext fun x => integral_add (apc_G_int hF x) (apc_G_int hG x)
  rw [e1, integral_add (apc_B_int (apc_G_mean hF)) (apc_B_int (apc_G_mean hG))]

omit [IsFiniteMeasure μ] in
/-- The centre average commutes with a constant factor. -/
private theorem apc_avg_cmul (c : ℝ) (F : ℝ × ℝ → Ω → ℝ) :
    ∫ x in torusBox N, ∫ ω, c * F x ω ∂μ = c * ∫ x in torusBox N, ∫ ω, F x ω ∂μ := by
  simp_rw [integral_const_mul]

/-- The centre average commutes with finite sums. -/
private theorem apc_avg_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × ℝ → Ω → ℝ}
    (hF : ∀ i ∈ s, aperture_Fld μ (F i)) :
    ∫ x in torusBox N, ∫ ω, (∑ i ∈ s, F i x ω) ∂μ =
      ∑ i ∈ s, ∫ x in torusBox N, ∫ ω, F i x ω ∂μ := by
  have e1 : (fun x => ∫ ω, (∑ i ∈ s, F i x ω) ∂μ) = fun x => ∑ i ∈ s, ∫ ω, F i x ω ∂μ :=
    funext fun x => integral_finsetSum s fun i hi => apc_G_int (hF i hi) x
  rw [e1, integral_finsetSum s fun i hi => apc_B_int (apc_G_mean (hF i hi))]

/-- The order of the centre and sample integrals may be exchanged. -/
private theorem apc_avg_swap {F : ℝ × ℝ → Ω → ℝ} (hF : aperture_Fld μ F) :
    ∫ x in torusBox N, ∫ ω, F x ω ∂μ = ∫ ω, (∫ x in torusBox N, F x ω) ∂μ :=
  integral_integral_swap (apc_G_int_prod hF)

/-- The centre average of a kernel average is the centre average:
`∫_x ∫_ω ∫_y κ(x, y) F(y, ω) = ∫_y ∫_ω F(y, ω)`. -/
private theorem apc_avg_ker {κ : ℝ × ℝ → ℝ × ℝ → ℝ} (hκ : aperture_Ker N κ) {F : ℝ × ℝ → Ω → ℝ}
    (hF : aperture_Fld μ F) :
    ∫ x in torusBox N, ∫ ω, (∫ y in torusBox N, κ x y * F y ω) ∂μ =
      ∫ y in torusBox N, ∫ ω, F y ω ∂μ := by
  obtain ⟨hFm, B, hB⟩ := hF
  have hx : ∀ x, ∫ ω, (∫ y in torusBox N, κ x y * F y ω) ∂μ =
      ∫ y in torusBox N, κ x y * ∫ ω, F y ω ∂μ := fun x => by
    have hprod : Integrable (Function.uncurry fun ω y => κ x y * F y ω)
        (μ.prod (volume.restrict (torusBox N))) := by
      have hk : Integrable (fun q : Ω × (ℝ × ℝ) => (1 : ℝ) * κ x q.2)
          (μ.prod (volume.restrict (torusBox N))) :=
        (integrable_const (1 : ℝ)).mul_prod (apc_ker_row hκ x)
      have hbm : Measurable fun q : Ω × (ℝ × ℝ) => F q.2 q.1 :=
        hFm.comp (measurable_snd.prodMk measurable_fst)
      have hb := hk.bdd_mul (c := B) hbm.aestronglyMeasurable
        ((Measure.quasiMeasurePreserving_fst.ae hB).mono fun q h => by
          rw [Real.norm_eq_abs]; exact h q.2)
      refine hb.congr (ae_of_all _ fun q => ?_)
      simp only [Function.uncurry_def]
      ring
    rw [integral_integral_swap hprod]
    exact integral_congr_ae (ae_of_all _ fun y => integral_const_mul _ _)
  simp_rw [hx]
  have hM := apc_G_mean (μ := μ) ⟨hFm, B, hB⟩
  exact apc_ker_fubini hκ hM.1 hM.2.choose_spec

end AcField

/-! ### The exponential moment from the tail -/

section AcExp

/-- The exponential moment from the tail bound of `sphere_tail`: if
`μ(U > u) ≤ 2e^{1 − au}` for `u ≥ 0`, `U ≥ 0` is a.e. bounded and `μ` has mass at most one,
then `∫ e^{aU/2} dμ ≤ 1 + 2e`. -/
private theorem apc_exp_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : μ Set.univ ≤ 1) {U : Ω → ℝ} (hU : Measurable U) (hU0 : ∀ ω, 0 ≤ U ω) {a B : ℝ}
    (ha : 0 < a)
    (htail : ∀ u, 0 ≤ u → μ {ω | u < U ω} ≤ ENNReal.ofReal (2 * Real.exp (1 - a * u)))
    (hbd : ∀ᵐ ω ∂μ, U ω ≤ B) :
    Integrable (fun ω => Real.exp (a / 2 * U ω)) μ ∧
      ∫ ω, Real.exp (a / 2 * U ω) ∂μ ≤ 1 + 2 * Real.exp 1 := by
  set b := a / 2 with hb
  have hb0 : 0 < b := by positivity
  have hEm : Measurable fun ω => Real.exp (b * U ω) :=
    Real.measurable_exp.comp (measurable_const.mul hU)
  have hint : Integrable (fun ω => Real.exp (b * U ω)) μ := by
    refine Integrable.of_bound hEm.aestronglyMeasurable (Real.exp (b * B))
      (hbd.mono fun ω h => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hb0.le)
  refine ⟨hint, ?_⟩
  -- the layer-cake formula with `g(t) = b e^{bt}`
  set g : ℝ → ℝ := fun t => b * Real.exp (b * t) with hg
  have hgc : Continuous g := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (b * t)) (g t) t := fun t => by
    have := ((hasDerivAt_id t).const_mul b).exp
    simp only [id, mul_one] at this
    rw [hg]
    simp only
    rw [mul_comm]
    exact this
  have hFTC : ∀ u, ∫ t in (0 : ℝ)..u, g t = Real.exp (b * u) - 1 := fun u => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hgc.intervalIntegrable _ _)]
    simp
  have hLC := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ hU0) hU.aemeasurable
    (g := g) (fun t _ => hgc.intervalIntegrable _ _)
    (ae_of_all _ fun t => by positivity)
  simp_rw [hFTC] at hLC
  -- the tail integral
  have hc : -b < 0 := by linarith
  have hexpI : IntegrableOn (fun t : ℝ => 2 * b * Real.exp 1 * Real.exp (-b * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi hc 0).const_mul _
  have hval : ∫ t in Set.Ioi (0 : ℝ), 2 * b * Real.exp 1 * Real.exp (-b * t) =
      2 * Real.exp 1 := by
    rw [integral_const_mul, integral_exp_mul_Ioi hc 0]
    field_simp
    simp
  have hbound : ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < U ω} * ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (2 * Real.exp 1) := by
    calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < U ω} * ENNReal.ofReal (g t)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * b * Real.exp 1 * Real.exp (-b * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 ≤ t := le_of_lt ht
          calc μ {ω | t < U ω} * ENNReal.ofReal (g t)
              ≤ ENNReal.ofReal (2 * Real.exp (1 - a * t)) * ENNReal.ofReal (g t) :=
                mul_le_mul_left (htail t ht0) _
            _ = ENNReal.ofReal (2 * b * Real.exp 1 * Real.exp (-b * t)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [hg]
                simp only
                have e1 : Real.exp (1 - a * t) * Real.exp (b * t) =
                    Real.exp 1 * Real.exp (-b * t) := by
                  rw [← Real.exp_add, ← Real.exp_add]
                  congr 1
                  rw [hb]
                  ring
                calc 2 * Real.exp (1 - a * t) * (b * Real.exp (b * t))
                    = 2 * b * (Real.exp (1 - a * t) * Real.exp (b * t)) := by ring
                  _ = 2 * b * Real.exp 1 * Real.exp (-b * t) := by rw [e1]; ring
      _ = ENNReal.ofReal (2 * Real.exp 1) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hexpI
            (ae_of_all _ fun t => by positivity), hval]
  have hnn : ∀ ω, 0 ≤ Real.exp (b * U ω) - 1 := fun ω => by
    have := Real.one_le_exp (mul_nonneg hb0.le (hU0 ω))
    linarith
  have hsub : ∫ ω, (Real.exp (b * U ω) - 1) ∂μ ≤ 2 * Real.exp 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn)
      (hEm.sub measurable_const).aestronglyMeasurable, hLC]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  rw [integral_sub hint (integrable_const 1), integral_const, smul_eq_mul, mul_one] at hsub
  have hm : μ.real Set.univ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
  linarith

/-- `e^{(p + q)/2} ≤ (e^p + e^q)/2`. -/
private theorem apc_exp_mid (p q : ℝ) : Real.exp ((p + q) / 2) ≤ (Real.exp p + Real.exp q) / 2 := by
  have h1 : Real.exp p = Real.exp (p / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp q = Real.exp (q / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp ((p + q) / 2) = Real.exp (p / 2) * Real.exp (q / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (p / 2) - Real.exp (q / 2))]

variable {N : ℕ} {κ : ℝ × ℝ → ℝ × ℝ → ℝ}

/-- The exponential moment of `X = U_n + 𝒦 ∗ U_k` at one centre, from those of `U_n` and of
`U_k` at every point, by convexity and Jensen's inequality under `𝒦`. -/
private theorem apc_exp_X {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hκ : aperture_Ker N κ) (x : ℝ × ℝ) {Un : Ω → ℝ} {Uk : ℝ × ℝ → Ω → ℝ} (hUn : Measurable Un)
    (hUk : Measurable fun p : (ℝ × ℝ) × Ω => Uk p.1 p.2) {a B Cm : ℝ}
    (hbd : ∀ᵐ ω ∂μ, |Un ω| ≤ B ∧ ∀ y, |Uk y ω| ≤ B)
    (hmn : ∫ ω, Real.exp (a / 2 * Un ω) ∂μ ≤ Cm)
    (hmk : ∀ y, ∫ ω, Real.exp (a / 2 * Uk y ω) ∂μ ≤ Cm) :
    Integrable (fun ω => Real.exp (a / 4 * (Un ω + ∫ y in torusBox N, κ x y * Uk y ω))) μ ∧
      ∫ ω, Real.exp (a / 4 * (Un ω + ∫ y in torusBox N, κ x y * Uk y ω)) ∂μ ≤ Cm := by
  set ν := volume.restrict (torusBox N) with hν
  have hKm : Measurable fun ω => ∫ y in torusBox N, κ x y * Uk y ω :=
    (apc_ker_meas hκ (F := Uk) hUk).comp (measurable_const.prodMk measurable_id)
  have hEk : Measurable fun p : (ℝ × ℝ) × Ω => Real.exp (a / 2 * Uk p.1 p.2) :=
    Real.measurable_exp.comp (measurable_const.mul hUk)
  have hKEm : Measurable fun ω => ∫ y in torusBox N, κ x y * Real.exp (a / 2 * Uk y ω) :=
    (apc_ker_meas hκ (F := fun y ω => Real.exp (a / 2 * Uk y ω)) hEk).comp
      (measurable_const.prodMk measurable_id)
  have hEB : ∀ᵐ ω ∂μ, ∀ y, |Real.exp (a / 2 * Uk y ω)| ≤ Real.exp (|a| / 2 * B) :=
    hbd.mono fun ω h y => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left (h.2 y) (by positivity)
  -- the integrand is bounded by the average of two exponentials
  have hpt : ∀ᵐ ω ∂μ, Real.exp (a / 4 * (Un ω + ∫ y in torusBox N, κ x y * Uk y ω)) ≤
      (Real.exp (a / 2 * Un ω) + ∫ y in torusBox N, κ x y * Real.exp (a / 2 * Uk y ω)) / 2 :=
    hbd.mono fun ω h => by
      have hj := apc_ker_jensen hκ x (f := fun y => a / 2 * Uk y ω)
        (measurable_const.mul (hUk.comp (measurable_id.prodMk measurable_const)))
        (B := |a| / 2 * B) fun y => by
          rw [abs_mul, abs_div, abs_two]
          exact mul_le_mul_of_nonneg_left (h.2 y) (by positivity)
      rw [apc_ker_cmul] at hj
      have hm := apc_exp_mid (a / 2 * Un ω) (a / 2 * ∫ y in torusBox N, κ x y * Uk y ω)
      have e1 : (a / 2 * Un ω + a / 2 * ∫ y in torusBox N, κ x y * Uk y ω) / 2 =
          a / 4 * (Un ω + ∫ y in torusBox N, κ x y * Uk y ω) := by ring
      rw [e1] at hm
      linarith
  have hBn : ∀ᵐ ω ∂μ, |Real.exp (a / 2 * Un ω)| ≤ Real.exp (|a| / 2 * B) :=
    hbd.mono fun ω h => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hIn : Integrable (fun ω => Real.exp (a / 2 * Un ω)) μ :=
    Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hUn)).aestronglyMeasurable
      _ (hBn.mono fun ω h => by rw [Real.norm_eq_abs]; exact h)
  have hIk : Integrable (fun ω => ∫ y in torusBox N, κ x y * Real.exp (a / 2 * Uk y ω)) μ :=
    Integrable.of_bound hKEm.aestronglyMeasurable (Real.exp (|a| / 2 * B))
      (hEB.mono fun ω h => by rw [Real.norm_eq_abs]; exact apc_ker_abs hκ x h)
  have hI : Integrable
      (fun ω => Real.exp (a / 4 * (Un ω + ∫ y in torusBox N, κ x y * Uk y ω))) μ := by
    refine Integrable.mono' ((hIn.add hIk).div_const 2)
      (Real.measurable_exp.comp (measurable_const.mul (hUn.add hKm))).aestronglyMeasurable
      (hpt.mono fun ω h => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h
  refine ⟨hI, ?_⟩
  -- Fubini for the kernel term
  have hprod : Integrable (Function.uncurry fun ω y => κ x y * Real.exp (a / 2 * Uk y ω))
      (μ.prod ν) := by
    have hk : Integrable (fun q : Ω × (ℝ × ℝ) => (1 : ℝ) * κ x q.2) (μ.prod ν) :=
      (integrable_const (1 : ℝ)).mul_prod (apc_ker_row hκ x)
    have hbm : Measurable fun q : Ω × (ℝ × ℝ) => Real.exp (a / 2 * Uk q.2 q.1) :=
      hEk.comp (measurable_snd.prodMk measurable_fst)
    have hb := hk.bdd_mul (c := Real.exp (|a| / 2 * B)) hbm.aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae hEB).mono fun q h => by
        rw [Real.norm_eq_abs]; exact h q.2)
    refine hb.congr (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry_def]
    ring
  have hswap := integral_integral_swap hprod
  have hcol : Measurable fun y => ∫ ω, Real.exp (a / 2 * Uk y ω) ∂μ :=
    (hEk.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hcolB : ∀ y, |∫ ω, Real.exp (a / 2 * Uk y ω) ∂μ| ≤ |Cm| := fun y => by
    rw [abs_of_nonneg (integral_nonneg fun ω => (Real.exp_pos _).le)]
    exact (hmk y).trans (le_abs_self _)
  have hK : ∫ ω, (∫ y in torusBox N, κ x y * Real.exp (a / 2 * Uk y ω)) ∂μ ≤ Cm := by
    rw [hswap]
    have e1 : (fun y => ∫ ω, κ x y * Real.exp (a / 2 * Uk y ω) ∂μ) =
        fun y => κ x y * ∫ ω, Real.exp (a / 2 * Uk y ω) ∂μ :=
      funext fun y => integral_const_mul _ _
    rw [e1]
    have := apc_ker_le hκ x ⟨hcol, |Cm|, hcolB⟩ (apc_B_const Cm) hmk
    rwa [apc_ker_const hκ x] at this
  calc ∫ ω, Real.exp (a / 4 * (Un ω + ∫ y in torusBox N, κ x y * Uk y ω)) ∂μ
      ≤ ∫ ω, (Real.exp (a / 2 * Un ω) +
          ∫ y in torusBox N, κ x y * Real.exp (a / 2 * Uk y ω)) / 2 ∂μ :=
        integral_mono_ae hI ((hIn.add hIk).div_const 2) hpt
    _ = ((∫ ω, Real.exp (a / 2 * Un ω) ∂μ) +
          ∫ ω, (∫ y in torusBox N, κ x y * Real.exp (a / 2 * Uk y ω)) ∂μ) / 2 := by
        rw [integral_div, integral_add hIn hIk]
    _ ≤ Cm := by linarith

end AcExp

/-! ### Measurability on the clock grid -/

section AcClock

variable {m n : ℕ}

/-- The seed of node `k` is measurable for the past of every node `j ≥ k`. -/
private theorem apc_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of copy `a` on step `i` is measurable for the past of every node `j > i`. -/
private theorem apc_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (apc_seed_meas (Nat.succ_le_of_lt h)))

/-- Membership of copy `a` in the rung set at node `i` is an event of the past of every node
`j ≥ i`. -/
private theorem apc_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    apc_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift of copy `a` at node `j` is the sum over the earlier steps of the shift drawn at its
closure. -/
private theorem apc_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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

/-- The shifts of the rung copies at node `j` are measurable for the past of node `j`. -/
private theorem apc_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => apc_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (apc_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (apc_coin_meas hij a (measurableSet_singleton true)).inter
    (apc_mem_rung_meas hij.le a).compl

/-- A state function of the sample, the shifts and the centre, jointly measurable for every
closed set, is jointly measurable in the centre and the grid sample at every node. -/
private theorem apc_grid_meas (e : Experiment)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ × ℝ → ℝ}
    (hG : ∀ A, Measurable fun p : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) =>
      G p.2.1 A p.2.2 p.1) (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ n =>
      G p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) p.1 := by
  have hsum : (fun p : (ℝ × ℝ) × e.GridΩ n => G p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) p.1) =
      fun p => ∑ A : Finset (Fin e.m),
        if clockRung p.2.2 k = A then G p.2.1 A (clockY p.2.2 k) p.1 else 0 := by
    funext p
    rw [Finset.sum_ite_eq Finset.univ (clockRung p.2.2 k) fun A => G p.2.1 A (clockY p.2.2 k) p.1,
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (apc_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk (hY.comp measurable_snd.snd)))) measurable_const
  have hinter : {p : (ℝ × ℝ) × e.GridΩ n | clockRung p.2.2 k = A} =
      (fun p : (ℝ × ℝ) × e.GridΩ n => p.2.2) ⁻¹'
        ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext p
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd.snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (apc_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end AcClock

/-! ### Measurability in the state and the centre -/

section AcMeas

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

omit [NeZero N] in
/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem apc_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := apc_chordVec_cont N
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

/-- Convolution with `P_{n−1}` is jointly measurable in the point and a parameter. -/
private theorem apc_conv_meas (n : ℕ) {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : (ℝ × ℝ) × X => u p.2 p.1) :
    Measurable fun p : (ℝ × ℝ) × X => convPrev N n (u p.2) p.1 := by
  cases n with
  | zero => exact hu
  | succ n =>
    have h := apc_ker_meas (apc_kerP_ker N n) (F := fun y a => u a y) hu
    exact h

omit [NeZero N] in
/-- The weights `W_{ik}` of a family of matrices with measurable entries are measurable. -/
private theorem apc_W_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i k : Site N) :
    Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

/-- The row quantity `Z_i` of the sphere test is jointly measurable in the point and the
matrix parameter. -/
private theorem apc_rowZ_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable fun p : (ℝ × ℝ) × X => rowZ (scatW (S p.2)) (sphereTest N R p.1) i := by
  unfold rowZ
  refine Measurable.div ?_ ?_
  · unfold rowCent
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    exact ((apc_W_meas hS i k).comp measurable_snd).smul
      (((apc_sphereTest_cont N R k).sub (apc_sphereTest_cont N R i)).measurable.comp
        measurable_fst)
  · unfold wAlpha
    exact Finset.measurable_sum _ fun k _ => (apc_W_meas hS i k).comp measurable_snd

/-- The row energy `d_i` of the sphere test is jointly measurable in the point and the matrix
parameter. -/
private theorem apc_rowEn_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable fun p : (ℝ × ℝ) × X => rowEn (scatW (S p.2)) (sphereTest N R p.1) i := by
  unfold rowEn
  refine Finset.measurable_sum _ fun k _ => ?_
  have hc : Continuous fun y : ℝ × ℝ => ‖sphereTest N R y i - sphereTest N R y k‖ ^ 2 :=
    ((apc_sphereTest_cont N R i).sub (apc_sphereTest_cont N R k)).norm.pow 2
  exact ((apc_W_meas hS i k).comp measurable_snd).mul (hc.measurable.comp measurable_fst)

/-- `Q_l` is jointly measurable in the point and the matrix parameter. -/
private theorem apc_testQ_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (l : ℕ) :
    Measurable fun p : (ℝ × ℝ) × X => testQ (scatW (S p.2)) l p.1 :=
  apc_conv_meas l (u := fun a y => ∑ i, rowEn (scatW (S a)) (sphereTest N (2 ^ l) y) i)
    (Finset.measurable_sum _ fun i _ => apc_rowEn_meas hS _ i)

/-- `Z_l` over all rows is jointly measurable in the point and the matrix parameter. -/
private theorem apc_testZ_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (l : ℕ) :
    Measurable fun p : (ℝ × ℝ) × X => testZ (scatW (S p.2)) Finset.univ l p.1 :=
  apc_conv_meas l (u := fun a y => ∑ i, rowZ (scatW (S a)) (sphereTest N (2 ^ l) y) i)
    (Finset.measurable_sum _ fun i _ => apc_rowZ_meas hS _ i)

/-- `E_l` with measurable weights is jointly measurable in the point and the matrix
parameter. -/
private theorem apc_testE_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) {η : X → Site N → ℝ}
    (hη : ∀ i, Measurable fun a => η a i) (l : ℕ) :
    Measurable fun p : (ℝ × ℝ) × X => testE (scatW (S p.2)) (η p.2) l p.1 :=
  apc_conv_meas l (u := fun a y => ∑ i, η a i * rowEn (scatW (S a)) (sphereTest N (2 ^ l) y) i)
    (Finset.measurable_sum _ fun i _ =>
      ((hη i).comp measurable_snd).mul (apc_rowEn_meas hS _ i))

/-- `P_l ∗ d_•` is jointly measurable in the point and the matrix parameter. -/
private theorem apc_Pd_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (l : ℕ) :
    Measurable fun p : (ℝ × ℝ) × X =>
      ∑ r, kerP N l p.1 (siteEmb r) * rowEn (scatW (S p.2)) (siteVec N) r := by
  refine Finset.measurable_sum _ fun r _ => ?_
  refine ((apc_kerP_meas N l).comp (measurable_fst.prodMk measurable_const)).mul ?_
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ =>
    ((apc_W_meas hS r k).comp measurable_snd).mul measurable_const

/-- `F_l^*` is jointly measurable in the point and the matrix parameter. -/
private theorem apc_retainF_meas (e : Experiment)
    {S : X → Matrix (Site e.N) (Site e.N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ)
    (l : ℕ) :
    Measurable fun p : (ℝ × ℝ) × X => e.retainF Bs l (S p.2) p.1 := by
  have hE : ∀ i, Measurable fun a => e.physE (S a) i := fun i => by
    unfold Experiment.physE rowEn scatAlpha
    exact (Finset.measurable_sum _ fun k _ => (apc_W_meas hS i k).mul measurable_const).div
      (Finset.measurable_sum _ fun k _ => apc_W_meas hS i k)
  have hu : Measurable fun p : (ℝ × ℝ) × X => ∑ i, if Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤
      e.physE (S p.2) i then rowZ (scatW (S p.2)) (sphereTest e.N (2 ^ l) p.1) i else 0 := by
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (apc_rowZ_meas hS _ i)
      measurable_const
    exact measurable_snd (measurableSet_le measurable_const (hE i))
  have h := apc_conv_meas (N := e.N) l (u := fun a y => ∑ i,
      if Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤ e.physE (S a) i then
        rowZ (scatW (S a)) (sphereTest e.N (2 ^ l) y) i else 0) hu
  convert h using 1
  funext p
  simp only [Experiment.retainF, testZ, Finset.sum_filter]

end AcMeas

/-! ### Bounds at a sample with nonnegative strengths -/

section AcGood

variable {ng : ℕ} (gr : GridNodes ng)

/-- The node times are nondecreasing. -/
private theorem apc_time_mono : Monotone (clockTime gr) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ ng
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact gr.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ ng
    · rw [dite_eq_left hj]; exact gr.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps of a grid are nonnegative. -/
private theorem apc_step_nonneg (k : ℕ) : 0 ≤ clockStep gr k :=
  sub_nonneg.2 (apc_time_mono gr (Nat.le_succ k))

/-- The weights `W_ik = |(S − 1)_ik|²` are nonnegative. -/
private theorem apc_W_nonneg {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℂ) (i k : ι)
    : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- A.e. grid sample has nonnegative strengths. -/
private theorem apc_good_ae (e : Experiment) (hν : IsProbabilityMeasure e.shift) :
    ∀ᵐ ω ∂e.gridLaw hν gr, ∀ z, 0 ≤ ω.1.2 z := by
  have hw : ∀ᵐ w ∂e.law, ∀ z, 0 ≤ w.2 z := e.law_marks.mono fun w hw z => by
    rcases hw z with h0 | h1
    · rw [h0]
    · rw [h1]; exact (Real.exp_pos _).le
  exact Measure.quasiMeasurePreserving_fst.ae hw

variable {e : Experiment}

/-- `|Q_l| ≤ 256 N²` at every state of a sample with nonnegative strengths. -/
private theorem apc_Q_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample} (hw : ∀ z, 0 ≤ w.2 z) {l
    : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ) :
    |testQ (scatW (e.state w A y)) l x| ≤ 256 * (e.N : ℝ) ^ 2 := by
  have h := apc_testQ_bounds (e.state_unitary hτ0 hτ1 hw A y).1 hl x
  rw [abs_of_nonneg h.1]
  exact h.2

/-- The generator of `Q_l` is at most `m · 512 N²`. -/
private theorem apc_genQ_le [IsProbabilityMeasure e.shift] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {w : e.Sample} (hw : ∀ z, 0 ≤ w.2 z) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (x : ℝ × ℝ) :
    |clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0| ≤
      e.m * (2 * (256 * (e.N : ℝ) ^ 2)) :=
  apc_gen_abs e.shift (Φ := fun A' y' => testQ (scatW (e.state w A' y')) l x)
    (fun A' y' => apc_Q_le hτ0 hτ1 hw hl A' y' x) A y

/-- The bound on `|M_l(i)|` at a sample with nonnegative strengths. -/
def aperture_BM (e : Experiment) (gr : GridNodes ng) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range i,
    (2 * (256 * (e.N : ℝ) ^ 2) + clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2))))

private theorem apc_BM_nonneg (i : ℕ) : 0 ≤ aperture_BM e gr i :=
  Finset.sum_nonneg fun k _ => add_nonneg (by positivity)
    (mul_nonneg (apc_step_nonneg gr k) (by positivity))

/-- `|M_l(i)| ≤ Σ_{k<i} (512 N² + h_k m 512 N²)`. -/
private theorem apc_M_le [IsProbabilityMeasure e.shift] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {ω : e.GridΩ ng} (hw : ∀ z, 0 ≤ ω.1.2 z) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (x : ℝ × ℝ)
    (i : ℕ) :
    |e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l x) i ω| ≤
      aperture_BM e gr i := by
  unfold Experiment.gridMart aperture_BM
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h1 := apc_Q_le hτ0 hτ1 hw hl (clockRung ω.2 (k + 1)) (clockY ω.2 (k + 1)) x
  have h2 := apc_Q_le hτ0 hτ1 hw hl (clockRung ω.2 k) (clockY ω.2 k) x
  have h3 := apc_genQ_le hτ0 hτ1 hw hl (clockRung ω.2 k) (clockY ω.2 k) x
  have h4 : |clockStep gr k * clockGen (fun _ => e.shift)
      (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x) (clockRung ω.2 k) (clockY ω.2 k) 0| ≤
      clockStep gr k * (e.m * (2 * (256 * (e.N : ℝ) ^ 2))) := by
    rw [abs_mul, abs_of_nonneg (apc_step_nonneg gr k)]
    exact mul_le_mul_of_nonneg_left h3 (apc_step_nonneg gr k)
  calc _ ≤ |testQ (scatW (e.state ω.1 (clockRung ω.2 (k + 1)) (clockY ω.2 (k + 1)))) l x| +
        |testQ (scatW (e.state ω.1 (clockRung ω.2 k) (clockY ω.2 k))) l x| +
        |clockStep gr k * clockGen (fun _ => e.shift)
          (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x) (clockRung ω.2 k)
            (clockY ω.2 k) 0| := by
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith

/-- `0 ≤ J_l^*(i) ≤ Σ_{k<i} h_k 256 N²`. -/
private theorem apc_J_bounds (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {ω : e.GridΩ ng} (hw
    : ∀ z, 0 ≤ ω.1.2 z)
    (Bs : ℝ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (i : ℕ) (x : ℝ × ℝ) :
    0 ≤ e.retainJ gr Bs l ω i x ∧
      e.retainJ gr Bs l ω i x ≤ ∑ k ∈ Finset.range i, clockStep gr k * (256 * (e.N : ℝ) ^ 2) := by
  unfold Experiment.retainJ
  have hF := fun k => apc_testZ_bounds (e.state_unitary hτ0 hτ1 hw (clockRung ω.2 k)
    (clockY ω.2 k)).1 (Finset.univ.filter fun r => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤
      e.physE (e.nodeS ω k) r) hl x
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (apc_step_nonneg gr k) (hF k).1,
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hF k).2 (apc_step_nonneg gr k)⟩

/-- The bound on `P_l ∗ d_•` at a unitary state. -/
private theorem apc_Pd_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {w : e.Sample} (hw : ∀ z, 0 ≤ w.2 z)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (l : ℕ) (x : ℝ × ℝ) :
    0 ≤ ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.state w A y)) (siteVec e.N) r ∧
      ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.state w A y)) (siteVec e.N) r ≤
        64 * ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)) := by
  have h := apc_Pd_bounds (scatW (e.state w A y)) (apc_W_nonneg _) l x
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left
    (apc_sum_rowEn_le (e.state_unitary hτ0 hτ1 hw A y).1) (by norm_num))⟩

/-- `D_l^{int} ≥ 0` at every sample. -/
private theorem apc_D_nonneg (l i : ℕ) (ω : e.GridΩ ng) (x : ℝ × ℝ) : 0 ≤ e.retainD gr l ω i x := by
  unfold Experiment.retainD
  exact Finset.sum_nonneg fun k _ => mul_nonneg (apc_step_nonneg gr k)
    (apc_Pd_bounds (scatW (e.nodeS ω k)) (apc_W_nonneg _) l x).1

/-- `U_l ≥ 0`, and `|M_l(i)| ≤ U_l(j) + J_l^*(i)/2 + 𝓑^{−100} D_l^{int}(i)/2` for `i ≤ j`. -/
private theorem apc_U_basic (Bs : ℝ) (l j : ℕ) (ω : e.GridΩ ng) (x : ℝ × ℝ) :
    0 ≤ e.sphereU gr Bs l ω j x ∧ ∀ i ≤ j,
      |e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l x) i ω| ≤
        e.sphereU gr Bs l ω j x + e.retainJ gr Bs l ω i x / 2 +
          Bs ^ (-100 : ℝ) * e.retainD gr l ω i x / 2 := by
  have hle : ∀ i ≤ j, max 0
      (|e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l x) i ω| -
        e.retainJ gr Bs l ω i x / 2 - Bs ^ (-100 : ℝ) * e.retainD gr l ω i x / 2) ≤
      e.sphereU gr Bs l ω j x := fun i hi => by
    unfold Experiment.sphereU
    exact Finset.le_sup' (fun i => max 0
      (|e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l x) i ω| -
        e.retainJ gr Bs l ω i x / 2 - Bs ^ (-100 : ℝ) * e.retainD gr l ω i x / 2))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  refine ⟨(le_max_left _ _).trans (hle 0 (Nat.zero_le j)), fun i hi => ?_⟩
  have := (le_max_right _ _).trans (hle i hi)
  linarith

/-- `U_l(j) ≤ Σ_{i ≤ j} B_M(i)` at a sample with nonnegative strengths. -/
private theorem apc_U_le [IsProbabilityMeasure e.shift] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {ω : e.GridΩ ng} (hw : ∀ z, 0 ≤ ω.1.2 z) {Bs : ℝ} (hBs : 0 < Bs) {l : ℕ}
    (hl : (2 : ℝ) ^ l ≤ e.N) (j : ℕ) (x : ℝ × ℝ) :
    e.sphereU gr Bs l ω j x ≤ ∑ i ∈ Finset.range (j + 1), aperture_BM e gr i := by
  unfold Experiment.sphereU
  refine Finset.sup'_le _ _ fun i hi => max_le
    (Finset.sum_nonneg fun i _ => apc_BM_nonneg gr i) ?_
  have hJ := (apc_J_bounds gr hτ0 hτ1 hw Bs hl i x).1
  have hD := apc_D_nonneg gr l i ω x
  have hθ : 0 ≤ Bs ^ (-100 : ℝ) := (Real.rpow_pos_of_pos hBs _).le
  have hM := apc_M_le gr hτ0 hτ1 hw hl x i
  have h1 : aperture_BM e gr i ≤ ∑ i ∈ Finset.range (j + 1), aperture_BM e gr i :=
    Finset.single_le_sum (fun i _ => apc_BM_nonneg gr i) hi
  have h2 := mul_nonneg hθ hD
  linarith

/-- The copy-error test `E_l` at node `m`, with the weights of (42.5). -/
def aperture_E (e : Experiment) (l : ℕ) (ω : e.GridΩ ng) (m : ℕ) (x : ℝ × ℝ) : ℝ :=
  testE (scatW (e.nodeS ω m)) (fun r =>
    ‖e.copyMean ω.1 (clockRung ω.2 m) (clockY ω.2 m) r‖ + 1 -
      copyOmega e.τ (e.closed (clockRung ω.2 m)) r +
      copyP e.τ (e.closed (clockRung ω.2 m)) r) l x

/-- `|E_l| ≤ 64 N² K_w` at a sample with nonnegative strengths. -/
private theorem apc_E_le [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {ω : e.GridΩ ng} (hw : ∀ z, 0 ≤ ω.1.2 z) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N)
    (m : ℕ) (x : ℝ × ℝ) :
    |aperture_E e l ω m x| ≤ 64 * (e.N : ℝ) ^ 2 * (2 / (copyBeta e.τ e.ncp * e.τ) + 4 +
      4 * (copyBeta e.τ e.ncp / e.τ)) :=
  apc_testE_abs (fun r => apc_weight_le e hncp hτ0 hτ1 hw (clockRung ω.2 m) (clockY ω.2 m) r)
    hl x

end AcGood

/-! ### Nonnegativity of the large-row loss, (42.10) -/

section AcPair

variable {N : ℕ} [NeZero N]

/-- `k_R(x; i, k) = |f_{R,x}(i) − f_{R,x}(k)|²` for `1 ≤ R ≤ N`. -/
private theorem apc_kSph_eq {R : ℝ} (h1 : 1 ≤ R) (hRN : R ≤ N) (y : ℝ × ℝ) (i k : Site N) :
    kSph N R y i k = ‖sphereTest N R y i - sphereTest N R y k‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := sphere_identities
  exact ((hC N R h1 hRN y i k).1).symm

/-- `k_R(·; i, k)` is bounded and measurable for `1 ≤ R ≤ N`. -/
private theorem apc_kSph_B {R : ℝ} (h1 : 1 ≤ R) (hRN : R ≤ N) (i k : Site N) :
    aperture_Bdd fun y => kSph N R y i k := by
  simp_rw [apc_kSph_eq h1 hRN]
  refine ⟨((apc_sphereTest_cont N R i).sub (apc_sphereTest_cont N R k)).norm.pow 2 |>.measurable,
    64, fun y => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact apc_sphere_dist (by linarith) hRN y i k

/-- Convolution with `P_{n−1}` preserves bounded measurable functions. -/
private theorem apc_convPrev_B {u : ℝ × ℝ → ℝ} (hu : aperture_Bdd u) (n : ℕ) : aperture_Bdd
    (convPrev N n u) := by
  cases n with
  | zero => exact hu
  | succ n => exact apc_B_ker (apc_kerP_ker N n) hu

/-- Convolution with `P_{n−1}` is linear on bounded measurable functions. -/
private theorem apc_convPrev_sum {ι : Type*} (s : Finset ι) {u : ι → ℝ × ℝ → ℝ}
    (hu : ∀ i ∈ s, aperture_Bdd (u i)) (c : ι → ℝ) (n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun y => ∑ i ∈ s, c i * u i y) x = ∑ i ∈ s, c i * convPrev N n (u i) x := by
  cases n with
  | zero => rfl
  | succ n =>
    change ∫ y in torusBox N, kerP N n x y * ∑ i ∈ s, c i * u i y =
      ∑ i ∈ s, c i * ∫ y in torusBox N, kerP N n x y * u i y
    rw [apc_ker_sum (apc_kerP_ker N n) x s fun i hi => apc_B_mul (c i) (hu i hi)]
    exact Finset.sum_congr rfl fun i _ => apc_ker_cmul x (c i) (u i)

/-- `Q_n(x) = Σ_{i,k} W_ik (P_{n−1} ∗ k_R(·; i, k))(x)` for `R = 2^n ≤ N`. -/
private theorem apc_testQ_eq (W : Site N → Site N → ℝ) {n : ℕ} (hnN : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) :
    testQ W n x = ∑ p : Site N × Site N,
      W p.1 p.2 * convPrev N n (fun y => kSph N (2 ^ n) y p.1 p.2) x := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hf : (fun y => ∑ i, rowEn W (sphereTest N (2 ^ n) y) i) =
      fun y => ∑ p : Site N × Site N, W p.1 p.2 * kSph N (2 ^ n) y p.1 p.2 := by
    funext y
    rw [Fintype.sum_prod_type (f := fun p : Site N × Site N =>
      W p.1 p.2 * kSph N (2 ^ n) y p.1 p.2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rowEn
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [apc_kSph_eq h1 hnN]
  have h := apc_convPrev_sum (N := N) Finset.univ
    (u := fun (p : Site N × Site N) y => kSph N (2 ^ n) y p.1 p.2)
    (fun p _ => apc_kSph_B h1 hnN p.1 p.2) (fun p => W p.1 p.2) n x
  rw [← h, ← hf]
  rfl

/-- (42.10): `B_{n,m} ≥ 0` for `W ≥ 0`, `m < n` and `2^n ≤ N`. -/
private theorem apc_testB_nonneg (W : Site N → Site N → ℝ) (hW : ∀ i k, 0 ≤ W i k) {m n : ℕ}
    (hmn : m < n) (hnN : (2 : ℝ) ^ n ≤ N) (x : ℝ × ℝ) : 0 ≤ testB W n m x := by
  have hmN : (2 : ℝ) ^ m ≤ N := le_trans (pow_le_pow_right₀ one_le_two hmn.le) hnN
  have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hκ := apc_kerK_ker N hmn
  have hB : ∀ p : Site N × Site N,
      aperture_Bdd (convPrev N m (fun y => kSph N (2 ^ m) y p.1 p.2)) := fun p =>
    apc_convPrev_B (apc_kSph_B h1 hmN p.1 p.2) m
  unfold testB
  simp only [show ¬n ≤ m by omega, ↓reduceIte]
  rw [apc_testQ_eq W hnN x]
  simp_rw [apc_testQ_eq W hmN]
  rw [apc_ker_sum hκ x Finset.univ (f := fun p y =>
    W p.1 p.2 * convPrev N m (fun y => kSph N (2 ^ m) y p.1 p.2) y)
    fun p _ => apc_B_mul _ (hB p)]
  simp_rw [apc_ker_cmul x]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [← mul_sub]
  refine mul_nonneg (hW p.1 p.2) (sub_nonneg.2 ?_)
  exact (pairwise_order p.1 p.2).2 m n hmn x

end AcPair

/-! ### Measurability of the node quantities -/

section AcNode

variable (e : Experiment)

/-- The weights `η_i` of the angular cost are measurable in the sample and the shifts. -/
private theorem apc_weight_meas [IsProbabilityMeasure e.shift] (A : Finset (Fin e.m)) (i
    : Site e.N) :
    Measurable fun a : e.Sample × (Fin e.m → ℝ) =>
      ‖e.copyMean a.1 A a.2 i‖ + 1 - copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i := by
  refine ((Measurable.norm ?_).add measurable_const).sub measurable_const |>.add measurable_const
  unfold Experiment.copyMean
  split_ifs
  · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
    refine measurable_const.add (measurable_const.mul ?_)
    simp only [Matrix.sub_apply]
    exact (e.state_measurable A i i).sub measurable_const
  · exact measurable_const

/-- The generator of `Q_l` is jointly measurable in the centre, the sample and the shifts. -/
private theorem apc_gen_meas [IsProbabilityMeasure e.shift] (l : ℕ) (A : Finset (Fin e.m)) :
    Measurable fun p : (ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ)) =>
      clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state p.2.1 A' y')) l p.1)
        A p.2.2 0 := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have h1 : Measurable fun q : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ =>
      testQ (scatW (e.state q.1.2.1 (insert a A) (Function.update q.1.2.2 a q.2))) l q.1.1 := by
    let f : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ → e.Sample × (Fin e.m → ℝ) :=
      fun b => (b.1.2.1, Function.update b.1.2.2 a b.2)
    have hu : Measurable f := by
      refine Measurable.prodMk ?_ ?_
      · exact measurable_fst.snd.fst
      · exact (measurable_update' (a := a)).comp (measurable_fst.snd.snd.prodMk measurable_snd)
    have hS : ∀ i k, Measurable fun b : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ =>
        e.state (f b).1 (insert a A) (f b).2 i k := fun i k =>
      (e.state_measurable (insert a A) i k).comp hu
    have h := (apc_testQ_meas (S := fun b => e.state (f b).1 (insert a A) (f b).2) hS l).comp
      (measurable_fst.fst.prodMk measurable_id)
    exact h
  have h2 : Measurable fun q : ((ℝ × ℝ) × (e.Sample × (Fin e.m → ℝ))) × ℝ =>
      testQ (scatW (e.state q.1.2.1 A q.1.2.2)) l q.1.1 := by
    have hS : ∀ i k, Measurable fun b : (e.Sample × (Fin e.m → ℝ)) => e.state b.1 A b.2 i k :=
      fun i k => e.state_measurable A i k
    exact (apc_testQ_meas (S := fun b : e.Sample × (Fin e.m → ℝ) => e.state b.1 A b.2)
      hS l).comp measurable_fst
  exact ((h1.sub h2).stronglyMeasurable.integral_prod_right' (ν := e.shift)).measurable

variable {ng : ℕ} (gr : GridNodes ng)

/-- `Q_l` at node `k` is jointly measurable in the centre and the grid sample. -/
private theorem apc_nodeQ_meas (l k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => testQ (scatW (e.nodeS p.2 k)) l p.1 :=
  apc_grid_meas e (G := fun w A y x => testQ (scatW (e.state w A y)) l x)
    (fun A => apc_testQ_meas (S := fun b : e.Sample × (Fin e.m → ℝ) => e.state b.1 A b.2)
      (fun i k => (e.state_measurable A i k).comp (measurable_fst.prodMk measurable_snd)) l |>.comp
        (measurable_fst.prodMk measurable_snd)) k

/-- `Z_l` at node `k` is jointly measurable in the centre and the grid sample. -/
private theorem apc_nodeZ_meas (l k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      testZ (scatW (e.nodeS p.2 k)) Finset.univ l p.1 :=
  apc_grid_meas e (G := fun w A y x => testZ (scatW (e.state w A y)) Finset.univ l x)
    (fun A => apc_testZ_meas (S := fun b : e.Sample × (Fin e.m → ℝ) => e.state b.1 A b.2)
      (fun i k => e.state_measurable A i k) l) k

/-- `F_l^*` at node `k` is jointly measurable in the centre and the grid sample. -/
private theorem apc_nodeF_meas (Bs : ℝ) (l k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.retainF Bs l (e.nodeS p.2 k) p.1 :=
  apc_grid_meas e (G := fun w A y x => e.retainF Bs l (e.state w A y) x)
    (fun A => apc_retainF_meas e (S := fun b : e.Sample × (Fin e.m → ℝ) => e.state b.1 A b.2)
      (fun i k => e.state_measurable A i k) Bs l) k

/-- `P_l ∗ d_•` at node `k` is jointly measurable in the centre and the grid sample. -/
private theorem apc_nodePd_meas (l k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      ∑ r, kerP e.N l p.1 (siteEmb r) * rowEn (scatW (e.nodeS p.2 k)) (siteVec e.N) r :=
  apc_grid_meas e (G := fun w A y x =>
      ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.state w A y)) (siteVec e.N) r)
    (fun A => apc_Pd_meas (S := fun b : e.Sample × (Fin e.m → ℝ) => e.state b.1 A b.2)
      (fun i k => e.state_measurable A i k) l) k

/-- `E_l` at node `k` is jointly measurable in the centre and the grid sample. -/
private theorem apc_nodeE_meas [IsProbabilityMeasure e.shift] (l k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      testE (scatW (e.nodeS p.2 k)) (fun r =>
        ‖e.copyMean p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) r‖ + 1 -
          copyOmega e.τ (e.closed (clockRung p.2.2 k)) r +
          copyP e.τ (e.closed (clockRung p.2.2 k)) r) l p.1 :=
  apc_grid_meas e (G := fun w A y x => testE (scatW (e.state w A y)) (fun r =>
        ‖e.copyMean w A y r‖ + 1 - copyOmega e.τ (e.closed A) r + copyP e.τ (e.closed A) r) l x)
    (fun A => apc_testE_meas (S := fun b : e.Sample × (Fin e.m → ℝ) => e.state b.1 A b.2)
      (fun i k => e.state_measurable A i k)
      (η := fun b r => ‖e.copyMean b.1 A b.2 r‖ + 1 - copyOmega e.τ (e.closed A) r +
        copyP e.τ (e.closed A) r) (fun r => apc_weight_meas e A r) l) k

/-- The generator of `Q_l` at node `k` is jointly measurable in the centre and the grid
sample. -/
private theorem apc_nodeGen_meas [IsProbabilityMeasure e.shift] (l k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state p.2.1 A y)) l p.1)
        (clockRung p.2.2 k) (clockY p.2.2 k) 0 :=
  apc_grid_meas e (G := fun w A y x =>
      clockGen (fun _ => e.shift) (fun A' y' _ => testQ (scatW (e.state w A' y')) l x) A y 0)
    (fun A => apc_gen_meas e l A) k

/-- `M_l(i)` is jointly measurable in the centre and the grid sample. -/
private theorem apc_mart_meas [IsProbabilityMeasure e.shift] (l i : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l p.1) i p.2 := by
  unfold Experiment.gridMart
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((apc_nodeQ_meas e l (k + 1)).sub (apc_nodeQ_meas e l k)).sub
    (measurable_const.mul (apc_nodeGen_meas e l k))

/-- `J_l^*` at node `i` is jointly measurable in the centre and the grid sample. -/
private theorem apc_retainJ_meas (Bs : ℝ) (l i : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.retainJ gr Bs l p.2 i p.1 := by
  unfold Experiment.retainJ
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (apc_nodeF_meas e Bs l k)

/-- `D_l^{int}` at node `i` is jointly measurable in the centre and the grid sample. -/
private theorem apc_retainD_meas (l i : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.retainD gr l p.2 i p.1 := by
  unfold Experiment.retainD
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (apc_nodePd_meas e l k)

/-- `U_l` at node `j` is jointly measurable in the centre and the grid sample. -/
private theorem apc_sphereU_meas [IsProbabilityMeasure e.shift] (Bs : ℝ) (l j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.sphereU gr Bs l p.2 j p.1 := by
  unfold Experiment.sphereU
  refine Finset.measurable_range_sup'' fun i _ => ?_
  exact measurable_const.max (((continuous_abs.measurable.comp (apc_mart_meas e gr l i)).sub
    ((apc_retainJ_meas e gr Bs l i).div_const 2)).sub
    ((measurable_const.mul (apc_retainD_meas e gr l i)).div_const 2))

end AcNode

/-! ### The fields `X` and `Y` of (43.8) -/

section AcXY

variable {ng : ℕ}

/-- The initial gap `|Q_k(0) − P_k ∗ d_•(0)|` of §43.1.4. -/
def aperture_A0 (e : Experiment) (k : ℕ) (ω : e.GridΩ ng) (y : ℝ × ℝ) : ℝ :=
  |testQ (scatW (e.nodeS ω 0)) k y -
    ∑ r, kerP e.N k y (siteEmb r) * rowEn (scatW (e.nodeS ω 0)) (siteVec e.N) r|

/-- `X = U_n + 𝒦 ∗ U_k` of (43.8) at node `j`. -/
def aperture_X (e : Experiment) (gr : GridNodes ng) (Bs : ℝ) (n k j : ℕ) (x : ℝ × ℝ)
    (ω : e.GridΩ ng) : ℝ :=
  e.sphereU gr Bs n ω j x +
    ∫ y in torusBox e.N, kerK e.N k (n - k) x y * e.sphereU gr Bs k ω j y

/-- `Y` of (43.8) at node `j`: the smoothed initial gap, the smoothed excess
`𝒦 ∗ (A_k − H)_+`, `𝓑^{−50} D_n^{int}` and the copy errors `∫ (|E_n| + 𝒦 ∗ |E_k|)`. -/
def aperture_Y (e : Experiment) (gr : GridNodes ng) (Bs G H : ℝ) (n k j : ℕ) (x : ℝ × ℝ)
    (ω : e.GridΩ ng) : ℝ :=
  (∫ y in torusBox e.N, kerK e.N k (n - k) x y * aperture_A0 e k ω y) +
    (∫ y in torusBox e.N, kerK e.N k (n - k) x y * max 0 (e.retainA gr Bs G k ω j y - H)) +
    Bs ^ (-50 : ℝ) * e.retainD gr n ω j x +
    ∑ m ∈ Finset.range j, clockStep gr m * (|aperture_E e n ω m x| +
      ∫ y in torusBox e.N, kerK e.N k (n - k) x y * |aperture_E e k ω m y|)

variable (e : Experiment) (gr : GridNodes ng)

private theorem apc_A0_meas (k : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => aperture_A0 e k p.2 p.1 :=
  continuous_abs.measurable.comp ((apc_nodeQ_meas e k 0).sub (apc_nodePd_meas e k 0))

private theorem apc_E_meas [IsProbabilityMeasure e.shift] (l m : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => aperture_E e l p.2 m p.1 :=
  apc_nodeE_meas e l m

private theorem apc_X_meas [IsProbabilityMeasure e.shift] (Bs : ℝ) {n k : ℕ} (hkn : k < n) (j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => aperture_X e gr Bs n k j p.1 p.2 :=
  (apc_sphereU_meas e gr Bs n j).add
    (apc_ker_meas (apc_kerK_ker e.N hkn) (F := fun y ω => e.sphereU gr Bs k ω j y)
      (apc_sphereU_meas e gr Bs k j))

private theorem apc_Y_meas [IsProbabilityMeasure e.shift] (Bs G H : ℝ) {n k : ℕ} (hkn : k < n)
    (j : ℕ) : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => aperture_Y e gr Bs G H n k j p.1 p.2 := by
  have hκ := apc_kerK_ker e.N hkn
  refine (((apc_ker_meas hκ (F := fun y ω => aperture_A0 e k ω y) (apc_A0_meas e k)).add
    (apc_ker_meas hκ (F := fun y ω => max 0 (e.retainA gr Bs G k ω j y - H))
      (measurable_const.max ((e.retainA_measurable gr Bs G k j).sub measurable_const)))).add
    (measurable_const.mul (apc_retainD_meas e gr n j))).add
    (Finset.measurable_sum _ fun m _ => measurable_const.mul ?_)
  exact (continuous_abs.measurable.comp (apc_E_meas e n m)).add
    (apc_ker_meas hκ (F := fun y ω => |aperture_E e k ω m y|)
      (continuous_abs.measurable.comp (apc_E_meas e k m)))

private theorem apc_X_nonneg (Bs : ℝ) {n k : ℕ} (hkn : k < n) (j : ℕ) (x : ℝ × ℝ) (ω : e.GridΩ ng) :
    0 ≤ aperture_X e gr Bs n k j x ω :=
  add_nonneg (apc_U_basic gr Bs n j ω x).1
    (apc_ker_nonneg (apc_kerK_ker e.N hkn) x fun y => (apc_U_basic gr Bs k j ω y).1)

private theorem apc_Y_nonneg {Bs : ℝ} (hBs : 0 < Bs) (G H : ℝ) {n k : ℕ} (hkn : k < n) (j : ℕ)
    (x : ℝ × ℝ) (ω : e.GridΩ ng) : 0 ≤ aperture_Y e gr Bs G H n k j x ω := by
  have hκ := apc_kerK_ker e.N hkn
  unfold aperture_Y
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact apc_ker_nonneg hκ x fun y => abs_nonneg _
  · exact apc_ker_nonneg hκ x fun y => le_max_left _ _
  · exact mul_nonneg (Real.rpow_pos_of_pos hBs _).le (apc_D_nonneg gr n j ω x)
  · exact Finset.sum_nonneg fun m _ => mul_nonneg (apc_step_nonneg gr m)
      (add_nonneg (abs_nonneg _) (apc_ker_nonneg hκ x fun y => abs_nonneg _))

end AcXY

/-! ### The pathwise bound of (43.8) -/

section AcBound

variable {ng : ℕ}

/-- A symmetric matrix has symmetric weights `W_ik = W_ki`. -/
private theorem apc_W_symm {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    rw [Matrix.transpose_apply] at this
    exact this
  unfold scatW
  rw [Matrix.sub_apply, Matrix.sub_apply, h, Matrix.one_apply, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [ite_eq_right hik, ite_eq_right (Ne.symm hik)]

/-- `√(𝓑^{−100}) = 𝓑^{−50}`. -/
private theorem apc_sqrt_theta {Bs : ℝ} (hBs : 0 < Bs) : Real.sqrt (Bs ^ (-100 : ℝ)) = Bs ^ (-50
    : ℝ) := by
  have h : Bs ^ (-100 : ℝ) = (Bs ^ (-50 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBs.le]
    norm_num
  rw [h, Real.sqrt_sq (Real.rpow_pos_of_pos hBs _).le]

/-- The pathwise part of (43.8) at a sample with nonnegative strengths and the decomposition
(43.5) at the scales `n` and `k`: `B_{n,k}(i, x) + J_n^*(j, x) ≤ C₁(H + X + Y)` for `i ≤ j`. -/
private theorem apc_bound (e : Experiment) [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) (gr : GridNodes ng) {Cd Csc Cs : ℝ} (hCd : 0 ≤ Cd)
    (hCsc : 0 ≤ Csc) (hCs : 0 ≤ Cs)
    (hsc : ∀ (N : ℕ) [NeZero N] (W : Site N → Site N → ℝ), (∀ i k, 0 ≤ W i k) →
      ∀ k n : ℕ, k < n → (2 : ℝ) ^ n ≤ N → ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ x : ℝ × ℝ,
      let hi := fun l : ℕ => Finset.univ.filter fun j =>
        θ * ((2 : ℝ) ^ l) ^ 2 ≤ rowEn W (siteVec N) j / wAlpha W j
      (∫ y in torusBox N, kerK N k (n - k) x y * testZ W Finset.univ k y) -
          testZ W Finset.univ n x ≤
        (∫ y in torusBox N, kerK N k (n - k) x y * testZ W (hi k) k y) - testZ W (hi n) n x +
          Csc * Real.sqrt θ * ∑ j, kerP N n x (siteEmb j) * rowEn W (siteVec N) j)
    (hsm : ∀ (N : ℕ) [NeZero N] (k d : ℕ), 0 < d → (2 : ℝ) ^ (k + d) ≤ N →
      ∀ Rg : ℝ, 0 < Rg → Rg ≤ 2 ^ (k + d) → ∀ x z : ℝ × ℝ,
        kerK N k d x z ≤ Cs * ∫ y in torusBox N, kerK N k d x y * stageG N Rg (y - z))
    {Bs G : ℝ} (hBs : 1 ≤ Bs) {n k : ℕ} (hkn : k < n) (hnN : (2 : ℝ) ^ n ≤ e.N)
    (hscale : Bs ^ G * 2 ^ k ≤ (2 : ℝ) ^ n) {H : ℝ} (hH : 0 ≤ H) (j : ℕ) (ω : e.GridΩ ng)
    (hw : ∀ z, 0 ≤ ω.1.2 z)
    (hsp : ∀ l : ℕ, (2 : ℝ) ^ l ≤ e.N → ∀ x : ℝ × ℝ,
      (∀ j : ℕ, testQ (scatW (e.nodeS ω j)) l x =
        testQ (scatW (e.nodeS ω 0)) l x + (∑ i ∈ Finset.range j, clockStep gr i *
          clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
            (clockRung ω.2 i) (clockY ω.2 i) 0) +
          e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l x) j ω) ∧
      (∀ i : ℕ, |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state ω.1 A y)) l x)
          (clockRung ω.2 i) (clockY ω.2 i) 0 + 2 * testZ (scatW (e.nodeS ω i)) Finset.univ l x| ≤
        Cd * aperture_E e l ω i x))
    (x : ℝ × ℝ) (i : ℕ) (hij : i ≤ j) :
    testB (scatW (e.nodeS ω i)) n k x + e.retainJ gr Bs n ω j x ≤
      5 / 3 * (1 + 5 / 2 * Cs + (2 * Csc + 1) + Cd) *
        (H + aperture_X e gr Bs n k j x ω + aperture_Y e gr Bs G H n k j x ω) := by
  have hτ0' : 0 ≤ e.τ := hτ0.le
  have hτ1' : e.τ ≤ 1 := hτ1.le
  have hBs0 : 0 < Bs := by linarith
  have hkN : (2 : ℝ) ^ k ≤ e.N := (pow_le_pow_right₀ one_le_two hkn.le).trans hnN
  have hκ := apc_kerK_ker e.N hkn
  set θ : ℝ := Bs ^ (-100 : ℝ) with hθdef
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hBs0 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hBs (by norm_num)
  have hUS : ∀ m, e.nodeS ω m ∈ Matrix.unitaryGroup (Site e.N) ℂ ∧
      (e.nodeS ω m)ᵀ = e.nodeS ω m := fun m =>
    e.state_unitary hτ0' hτ1' hw (clockRung ω.2 m) (clockY ω.2 m)
  have sec : ∀ {F : ℝ × ℝ → e.GridΩ ng → ℝ},
      Measurable (fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2) → Measurable fun y => F y ω :=
    fun hF => hF.comp (measurable_id.prodMk measurable_const)
  -- bounded measurable sections at `ω`
  have hqk : ∀ m, aperture_Bdd fun y => testQ (scatW (e.nodeS ω m)) k y := fun m =>
    ⟨sec (F := fun y ω => testQ (scatW (e.nodeS ω m)) k y) (apc_nodeQ_meas e k m), _,
      fun y => apc_Q_le hτ0' hτ1' hw hkN _ _ y⟩
  have hgk : ∀ m, aperture_Bdd fun y => clockGen (fun _ => e.shift)
      (fun A y' _ => testQ (scatW (e.state ω.1 A y')) k y) (clockRung ω.2 m) (clockY ω.2 m) 0 :=
    fun m => ⟨sec (F := fun y ω => clockGen (fun _ => e.shift)
        (fun A y' _ => testQ (scatW (e.state ω.1 A y')) k y) (clockRung ω.2 m) (clockY ω.2 m) 0)
      (apc_nodeGen_meas e k m), _, fun y => apc_genQ_le hτ0' hτ1' hw hkN _ _ y⟩
  have hmk : ∀ m, aperture_Bdd fun y =>
      e.gridMart gr (fun _ ω' A y' => testQ (scatW (e.state ω'.1 A y')) k y) m ω := fun m =>
    ⟨sec (F := fun y ω => e.gridMart gr (fun _ ω' A y' => testQ (scatW (e.state ω'.1 A y')) k y)
        m ω) (apc_mart_meas e gr k m), _, fun y => apc_M_le gr hτ0' hτ1' hw hkN y m⟩
  have hzk : ∀ m, aperture_Bdd fun y => testZ (scatW (e.nodeS ω m)) Finset.univ k y := fun m =>
    ⟨sec (F := fun y ω => testZ (scatW (e.nodeS ω m)) Finset.univ k y) (apc_nodeZ_meas e k m),
      256 * (e.N : ℝ) ^ 2, fun y => by
        have h := apc_testZ_bounds (hUS m).1 Finset.univ hkN y
        rw [abs_of_nonneg h.1]; exact h.2⟩
  have hFb : ∀ l, (2 : ℝ) ^ l ≤ e.N → ∀ m y, 0 ≤ e.retainF Bs l (e.nodeS ω m) y ∧
      e.retainF Bs l (e.nodeS ω m) y ≤ 256 * (e.N : ℝ) ^ 2 := fun l hl m y =>
    apc_testZ_bounds (hUS m).1 _ hl y
  have hfk : ∀ m, aperture_Bdd fun y => e.retainF Bs k (e.nodeS ω m) y := fun m =>
    ⟨sec (F := fun y ω => e.retainF Bs k (e.nodeS ω m) y) (apc_nodeF_meas e Bs k m),
      256 * (e.N : ℝ) ^ 2, fun y => by
        rw [abs_of_nonneg (hFb k hkN m y).1]; exact (hFb k hkN m y).2⟩
  have hek : ∀ m, aperture_Bdd fun y => aperture_E e k ω m y := fun m =>
    ⟨sec (F := fun y ω => aperture_E e k ω m y) (apc_E_meas e k m), _,
      fun y => apc_E_le hncp hτ0 hτ1 hw hkN m y⟩
  have hpk : ∀ m, aperture_Bdd fun y =>
      ∑ r, kerP e.N k y (siteEmb r) * rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r := fun m =>
    ⟨sec (F := fun y ω => ∑ r, kerP e.N k y (siteEmb r) *
        rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r) (apc_nodePd_meas e k m), _, fun y => by
      have h := apc_Pd_le hτ0' hτ1' hw (clockRung ω.2 m) (clockY ω.2 m) k y
      exact (abs_of_nonneg h.1).le.trans h.2⟩
  have hUk : aperture_Bdd fun y => e.sphereU gr Bs k ω j y :=
    ⟨sec (F := fun y ω => e.sphereU gr Bs k ω j y) (apc_sphereU_meas e gr Bs k j), _, fun y => by
      rw [abs_of_nonneg (apc_U_basic gr Bs k j ω y).1]
      exact apc_U_le gr hτ0' hτ1' hw hBs0 hkN j y⟩
  -- the comparison inputs
  have hsg : ∀ m, (∫ y in torusBox e.N, kerK e.N k (n - k) x y *
      testZ (scatW (e.nodeS ω m)) Finset.univ k y) - testZ (scatW (e.nodeS ω m)) Finset.univ n x ≤
      (∫ y in torusBox e.N, kerK e.N k (n - k) x y * e.retainF Bs k (e.nodeS ω m) y) -
        e.retainF Bs n (e.nodeS ω m) x + Csc * Real.sqrt θ *
          ∑ r, kerP e.N n x (siteEmb r) * rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r :=
    fun m => hsc e.N (scatW (e.nodeS ω m)) (apc_W_nonneg _) k n hkn hnN θ hθ0 hθ1 x
  have hP : ∀ m, ∫ y in torusBox e.N, kerK e.N k (n - k) x y *
      (∑ r, kerP e.N k y (siteEmb r) * rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r) =
      ∑ r, kerP e.N n x (siteEmb r) * rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r := by
    intro m
    have hB : ∀ r : Site e.N, aperture_Bdd fun y => kerP e.N k y (siteEmb r) *
        rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r := fun r =>
      ⟨((apc_kerP_meas e.N k).comp (measurable_id.prodMk measurable_const)).mul measurable_const,
        64 * |rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r|, fun y => by
          rw [abs_mul, abs_of_nonneg ((kerK_mass e.N).2 k y (siteEmb r)).1]
          exact mul_le_mul_of_nonneg_right (apc_kerP_le k y _) (abs_nonneg _)⟩
    rw [apc_ker_sum hκ x Finset.univ fun r _ => hB r]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [← mul_assoc]
    rw [integral_mul_const, kerK_kerP e.N hkn x (siteEmb r)]
  have hin : testQ (scatW (e.nodeS ω 0)) n x ≤
      ∑ r, kerP e.N n x (siteEmb r) * rowEn (scatW (e.nodeS ω 0)) (siteVec e.N) r :=
    (sphere_upper _ (apc_W_nonneg _) (apc_W_symm (hUS 0).2) n x).2
  -- the pathwise comparison at the nodes `i` and `j`
  have hpath := fun (i' : ℕ) (hi' : i' ≤ j) => apc_path hκ x (clockStep gr)
    (apc_step_nonneg gr)
    (fun m y => testQ (scatW (e.nodeS ω m)) n y) (fun m y => testQ (scatW (e.nodeS ω m)) k y)
    (fun m y => clockGen (fun _ => e.shift) (fun A y' _ => testQ (scatW (e.state ω.1 A y')) n y)
      (clockRung ω.2 m) (clockY ω.2 m) 0)
    (fun m y => clockGen (fun _ => e.shift) (fun A y' _ => testQ (scatW (e.state ω.1 A y')) k y)
      (clockRung ω.2 m) (clockY ω.2 m) 0)
    (fun m y => e.gridMart gr (fun _ ω' A y' => testQ (scatW (e.state ω'.1 A y')) n y) m ω)
    (fun m y => e.gridMart gr (fun _ ω' A y' => testQ (scatW (e.state ω'.1 A y')) k y) m ω)
    (fun m y => testZ (scatW (e.nodeS ω m)) Finset.univ n y)
    (fun m y => testZ (scatW (e.nodeS ω m)) Finset.univ k y)
    (fun m y => e.retainF Bs n (e.nodeS ω m) y) (fun m y => e.retainF Bs k (e.nodeS ω m) y)
    (fun m y => aperture_E e n ω m y) (fun m y => aperture_E e k ω m y)
    (fun m y => ∑ r, kerP e.N n y (siteEmb r) * rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r)
    (fun m y => ∑ r, kerP e.N k y (siteEmb r) * rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r)
    (fun y => e.sphereU gr Bs n ω j y) (fun y => e.sphereU gr Bs k ω j y)
    hCd hCsc (Real.sqrt_nonneg θ) hθ0.le hi' hqk hgk hmk hzk hfk hek hpk hUk
    (fun m y => (hFb k hkN m y).1)
    (fun m => (apc_Pd_le hτ0' hτ1' hw (clockRung ω.2 m) (clockY ω.2 m) n x).1)
    ((hsp n hnN x).1 i') (fun y => (hsp k hkN y).1 i') (fun m => (hsp n hnN x).2 m)
    (fun m y => (hsp k hkN y).2 m) hsg ((apc_U_basic gr Bs n j ω x).2 i' hi')
    (fun y => (apc_U_basic gr Bs k j ω y).2 i' hi') hin hP
  have hform : ∀ i' ≤ j, testQ (scatW (e.nodeS ω i')) n x -
      (∫ y in torusBox e.N, kerK e.N k (n - k) x y * testQ (scatW (e.nodeS ω i')) k y) +
        3 / 2 * e.retainJ gr Bs n ω i' x ≤
      (∫ y in torusBox e.N, kerK e.N k (n - k) x y * aperture_A0 e k ω y) +
      5 / 2 * (∫ y in torusBox e.N, kerK e.N k (n - k) x y * e.retainJ gr Bs k ω j y) +
      (2 * Csc * Real.sqrt θ + θ) * e.retainD gr n ω j x +
      Cd * (∑ m ∈ Finset.range j, clockStep gr m * (|aperture_E e n ω m x| +
        ∫ y in torusBox e.N, kerK e.N k (n - k) x y * |aperture_E e k ω m y|)) +
      e.sphereU gr Bs n ω j x +
      ∫ y in torusBox e.N, kerK e.N k (n - k) x y * e.sphereU gr Bs k ω j y :=
    fun i' hi' => hpath i' hi'
  have hpi := hform i hij
  have hpj := hform j le_rfl
  have hB : ∀ m, testB (scatW (e.nodeS ω m)) n k x = testQ (scatW (e.nodeS ω m)) n x -
      ∫ y in torusBox e.N, kerK e.N k (n - k) x y * testQ (scatW (e.nodeS ω m)) k y :=
    fun m => by unfold testB; rw [ite_eq_right (by omega)]
  have hBj := apc_testB_nonneg (scatW (e.nodeS ω j)) (apc_W_nonneg _) hkn hnN x
  rw [hB j] at hBj
  have hJi := (apc_J_bounds gr hτ0' hτ1' hw Bs hnN i x).1
  -- the smoothing step
  have hRg : 0 < Bs ^ G * 2 ^ k := mul_pos (Real.rpow_pos_of_pos hBs0 G) (by positivity)
  have hgd := stageG_density e.N hRg (hscale.trans hnN)
  have hnk : k + (n - k) = n := by omega
  have hsmx : ∀ z, kerK e.N k (n - k) x z ≤ Cs * ∫ y in torusBox e.N,
      kerK e.N k (n - k) x y * stageG e.N (Bs ^ G * 2 ^ k) (y - z) := fun z =>
    hsm e.N k (n - k) (by omega) (by rw [hnk]; exact hnN) _ hRg (by rw [hnk]; exact hscale) x z
  have hJk := apc_J_bounds gr hτ0' hτ1' hw Bs hkN j
  have hAB : aperture_Bdd fun y => ∫ z in torusBox e.N,
      stageG e.N (Bs ^ G * 2 ^ k) (y - z) * e.retainJ gr Bs k ω j z :=
    ⟨sec (F := fun y ω => e.retainA gr Bs G k ω j y) (e.retainA_measurable gr Bs G k j), _,
      fun y => by
        have h := e.retainA_bounds hτ0' hτ1' gr hBs0 G hkN hw j y
        exact (abs_of_nonneg h.1).le.trans h.2.1⟩
  have hsmooth : (∫ y in torusBox e.N, kerK e.N k (n - k) x y * e.retainJ gr Bs k ω j y) ≤
      Cs * (H + ∫ y in torusBox e.N, kerK e.N k (n - k) x y *
        max 0 (e.retainA gr Bs G k ω j y - H)) :=
    apc_smooth hκ x (g := stageG e.N (Bs ^ G * 2 ^ k)) (f := fun y => e.retainJ gr Bs k ω j y)
      hgd.meas hgd.nonneg hgd.le
      (sec (F := fun y ω => e.retainJ gr Bs k ω j y) (apc_retainJ_meas e gr Bs k j))
      (fun z => (hJk z).1) (fun z => (hJk z).2) hCs hsmx hAB H
  -- the coefficient of `D_n^{int}`
  have hD0 := apc_D_nonneg gr n j ω x
  have hs50 := apc_sqrt_theta hBs0
  have hθ50 : θ ≤ Bs ^ (-50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBs (by norm_num)
  have hcoef : (2 * Csc * Real.sqrt θ + θ) * e.retainD gr n ω j x ≤
      (2 * Csc + 1) * (Bs ^ (-50 : ℝ) * e.retainD gr n ω j x) := by
    rw [hs50]
    have := mul_le_mul_of_nonneg_right hθ50 hD0
    nlinarith
  -- nonnegativity of the pieces
  have hA0 : 0 ≤ ∫ y in torusBox e.N, kerK e.N k (n - k) x y * aperture_A0 e k ω y :=
    apc_ker_nonneg hκ x fun y => abs_nonneg _
  have hE0 : 0 ≤ ∫ y in torusBox e.N, kerK e.N k (n - k) x y *
      max 0 (e.retainA gr Bs G k ω j y - H) := apc_ker_nonneg hκ x fun y => le_max_left _ _
  have hD' : 0 ≤ Bs ^ (-50 : ℝ) * e.retainD gr n ω j x :=
    mul_nonneg (Real.rpow_pos_of_pos hBs0 _).le hD0
  have hS0 : 0 ≤ ∑ m ∈ Finset.range j, clockStep gr m * (|aperture_E e n ω m x| +
      ∫ y in torusBox e.N, kerK e.N k (n - k) x y * |aperture_E e k ω m y|) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (apc_step_nonneg gr m)
      (add_nonneg (abs_nonneg _) (apc_ker_nonneg hκ x fun y => abs_nonneg _))
  have hUn := (apc_U_basic gr Bs n j ω x).1
  have hUk0 : 0 ≤ ∫ y in torusBox e.N, kerK e.N k (n - k) x y * e.sphereU gr Bs k ω j y :=
    apc_ker_nonneg hκ x fun y => (apc_U_basic gr Bs k j ω y).1
  unfold aperture_X aperture_Y
  rw [hB i]
  set K' := 1 + 5 / 2 * Cs + (2 * Csc + 1) + Cd with hK'
  have h1 : 5 / 2 * Cs ≤ K' := by linarith
  have h2 : 2 * Csc + 1 ≤ K' := by linarith
  have h3 : Cd ≤ K' := by linarith
  have h4 : 1 ≤ K' := by linarith
  have hH1 := mul_le_mul_of_nonneg_right h1 hH
  have hE1 := mul_le_mul_of_nonneg_right h1 hE0
  have hD1 := mul_le_mul_of_nonneg_right h2 hD'
  have hS1 := mul_le_mul_of_nonneg_right h3 hS0
  have hA1 := mul_le_mul_of_nonneg_right h4 hA0
  have hU1 := mul_le_mul_of_nonneg_right h4 hUn
  have hU2 := mul_le_mul_of_nonneg_right h4 hUk0
  have hCsm := mul_le_mul_of_nonneg_left hsmooth (by norm_num : (0 : ℝ) ≤ 5 / 2)
  linarith

end AcBound

/-! ### The centre average of `Y` -/

section AcMean

variable {ng : ℕ}

/-- The clock weights are nonnegative at nonnegative times. -/
private theorem apc_clockWeight_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

/-- The real-time mean of a nonnegative state function is nonnegative at times `s ≥ 0`. -/
private theorem apc_mean_nonneg (e : Experiment) {G : e.Sample → Finset (Fin e.m) →
    (Fin e.m → ℝ) → ℝ}
    (hG : ∀ w A y, 0 ≤ G w A y) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ e.mean G s := by
  unfold Experiment.mean clockMix
  exact integral_nonneg fun w => Finset.sum_nonneg fun A _ =>
    mul_nonneg (apc_clockWeight_nonneg e.m hs A) (integral_nonneg fun y => hG w A y)

/-- The node times are nonnegative. -/
private theorem apc_time_nonneg (gr : GridNodes ng) (k : ℕ) : 0 ≤ clockTime gr k := by
  have h0 : clockTime gr 0 = 0 := by simpa [clockTime] using gr.time_zero
  exact h0 ▸ apc_time_mono gr (Nat.zero_le k)

/-- The grid law is finite when the sample law has mass at most one. -/
private theorem apc_gridLaw_finite (e : Experiment) (hlaw : e.law Set.univ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) (gr : GridNodes ng) :
    IsFiniteMeasure (e.gridLaw hν gr) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hlaw ENNReal.one_lt_top⟩
  unfold Experiment.gridLaw
  infer_instance

/-- The grid law has mass at most one. -/
private theorem apc_gridLaw_mass (e : Experiment) (hlaw : e.law Set.univ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) (gr : GridNodes ng) :
    e.gridLaw hν gr Set.univ ≤ 1 := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have h1 : (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) Set.univ = 1 :=
    measure_univ
  unfold Experiment.gridLaw
  rw [← Set.univ_prod_univ, Measure.prod_prod, h1, mul_one]
  exact hlaw

/-- The integral over the grid law of a function of the sample is its integral over the
sample law. -/
private theorem apc_gridLaw_fst (e : Experiment) (hlaw : e.law Set.univ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) (gr : GridNodes ng)
    (f : e.Sample → ℝ) : ∫ ω, f ω.1 ∂e.gridLaw hν gr = ∫ w, f w ∂e.law := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hlaw ENNReal.one_lt_top⟩
  unfold Experiment.gridLaw
  rw [integral_fun_fst, probReal_univ, one_smul]

/-- The total energy `d = Σ_r d_r` of a state as a sum of row energies. -/
private theorem apc_trans_eq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ r, rowEn (scatW S) (siteVec N) r := by
  rw [show transEnergy S = ∑ r, siteEnergy S r from rfl]
  exact Finset.sum_congr rfl fun r _ => siteEnergy_eq_rowEn S r

/-- The total energy is a measurable function of the sample and the shifts. -/
private theorem apc_trans_meas (e : Experiment) (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) := by
  simp_rw [apc_trans_eq]
  refine Finset.measurable_sum _ fun r _ => ?_
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ =>
    (apc_W_meas (S := fun p : e.Sample × (Fin e.m → ℝ) => e.state p.1 A p.2)
      (fun i k => e.state_measurable A i k) r k).mul measurable_const

/-- The total energy at a sample with nonnegative strengths is in `[0, N²·8N²/π²]`. -/
private theorem apc_trans_bound (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) :
    ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hw : ∀ᵐ w ∂e.law, ∀ z, 0 ≤ w.2 z := e.law_marks.mono fun w hw z => by
    rcases hw z with h0 | h1
    · rw [h0]
    · rw [h1]; exact (Real.exp_pos _).le
  refine hw.mono fun w hw A y => ?_
  have h0 : 0 ≤ transEnergy (e.state w A y) := by
    rw [apc_trans_eq]
    exact Finset.sum_nonneg fun r _ => apc_rowEn_nonneg (apc_W_nonneg _) _ r
  rw [abs_of_nonneg h0]
  exact transEnergy_le (e.state_unitary hτ0 hτ1 hw A y).1

/-- The copy-error state function `‖E_l‖₁` of (42.6). -/
def aperture_GE (e : Experiment) (l : ℕ) (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) : ℝ
    :=
  cNorm1 e.N (testE (scatW (e.state w A y)) (fun i => ‖e.copyMean w A y i‖ + 1 -
    copyOmega e.τ (e.closed A) i + copyP e.τ (e.closed A) i) l)

/-- The bound `K_w` on the weights of (42.5). -/
def aperture_Kw (e : Experiment) : ℝ :=
  2 / (copyBeta e.τ e.ncp * e.τ) + 4 + 4 * (copyBeta e.τ e.ncp / e.τ)

private theorem apc_GE_meas (e : Experiment) [IsProbabilityMeasure e.shift] (l : ℕ)
    (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => aperture_GE e l p.1 A p.2 := by
  have h := apc_testE_meas (S := fun b : e.Sample × (Fin e.m → ℝ) => e.state b.1 A b.2)
    (fun i k => e.state_measurable A i k)
    (η := fun b r => ‖e.copyMean b.1 A b.2 r‖ + 1 - copyOmega e.τ (e.closed A) r +
      copyP e.τ (e.closed A) r) (fun r => apc_weight_meas e A r) l
  have h2 := (continuous_abs.measurable.comp h).comp
    (measurable_snd.prodMk measurable_fst :
      Measurable fun q : (e.Sample × (Fin e.m → ℝ)) × (ℝ × ℝ) => (q.2, q.1))
  have h3 := (h2.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox e.N))).measurable
  exact measurable_const.mul h3

private theorem apc_GE_bound (e : Experiment) [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) :
    ∀ᵐ w ∂e.law, ∀ A y, |aperture_GE e l w A y| ≤
      ((e.N : ℝ) ^ 2)⁻¹ * (64 * (e.N : ℝ) ^ 2 * aperture_Kw e *
        (volume.restrict (torusBox e.N)).real Set.univ) := by
  have hw : ∀ᵐ w ∂e.law, ∀ z, 0 ≤ w.2 z := e.law_marks.mono fun w hw z => by
    rcases hw z with h0 | h1
    · rw [h0]
    · rw [h1]; exact (Real.exp_pos _).le
  refine hw.mono fun w hw A y => ?_
  unfold aperture_GE cNorm1
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((e.N : ℝ) ^ 2)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact apc_testE_abs (fun r => apc_weight_le e hncp hτ0 hτ1 hw A y r) hl x

end AcMean

/-! ### The four parts of the centre average of `Y` -/

section AcParts

variable {ng : ℕ} (e : Experiment) (hν : IsProbabilityMeasure e.shift) (gr : GridNodes ng)

/-- A jointly measurable field bounded at every sample with nonnegative strengths. -/
private theorem apc_G_of {F : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2) (B : ℝ)
    (h : ∀ ω : e.GridΩ ng, (∀ z, 0 ≤ ω.1.2 z) → ∀ x, |F x ω| ≤ B) :
    aperture_Fld (e.gridLaw hν gr) F :=
  ⟨hm, B, (apc_good_ae gr e hν).mono h⟩

private theorem apc_G_A0 (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N) :
    aperture_Fld (e.gridLaw hν gr) fun y ω => aperture_A0 e k ω y := by
  refine apc_G_of e hν gr (apc_A0_meas e k)
    (256 * (e.N : ℝ) ^ 2 + 64 * ((e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2)))
    fun ω hw y => ?_
  unfold aperture_A0
  rw [abs_abs]
  have h1 := apc_Q_le hτ0 hτ1 hw hk (clockRung ω.2 0) (clockY ω.2 0) y
  have h2 := apc_Pd_le hτ0 hτ1 hw (clockRung ω.2 0) (clockY ω.2 0) k y
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  exact (abs_of_nonneg h2.1).le.trans h2.2

private theorem apc_G_Ex (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {Bs : ℝ} (hBs : 0 < Bs) (G H : ℝ) {k : ℕ}
    (hk : (2 : ℝ) ^ k ≤ e.N) (j : ℕ) :
    aperture_Fld (e.gridLaw hν gr) fun y ω => max 0 (e.retainA gr Bs G k ω j y - H) := by
  refine apc_G_of e hν gr (measurable_const.max
    ((e.retainA_measurable gr Bs G k j).sub measurable_const))
    (256 * (e.N : ℝ) ^ 2 * clockTime gr j + |H|) fun ω hw y => ?_
  have h := e.retainA_bounds hτ0 hτ1 gr hBs G hk hw j y
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (add_nonneg (mul_nonneg (by positivity) (apc_time_nonneg gr j))
    (abs_nonneg H)) ?_
  have := neg_abs_le H
  linarith [h.2.1]

private theorem apc_G_Pd (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (l m : ℕ) :
    aperture_Fld (e.gridLaw hν gr) fun x ω =>
      ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r :=
  apc_G_of e hν gr (apc_nodePd_meas e l m) _ fun ω hw x => by
    have h := apc_Pd_le hτ0 hτ1 hw (clockRung ω.2 m) (clockY ω.2 m) l x
    exact (abs_of_nonneg h.1).le.trans h.2

private theorem apc_G_E [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ)
    (hτ1 : e.τ < 1) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (m : ℕ) :
    aperture_Fld (e.gridLaw hν gr) fun x ω => aperture_E e l ω m x :=
  apc_G_of e hν gr (apc_E_meas e l m) _ fun _ hw x => apc_E_le hncp hτ0 hτ1 hw hl m x

/-- The centre average of the smoothed initial gap: `∫_x ∫_ω 𝒦 ∗ |Q_k(0) − P_k ∗ d_•(0)|`
equals `V E‖Q_k(0) − P_k ∗ d_•(0)‖₁`. -/
private theorem apc_avg_A0 (hlaw : e.law Set.univ ≤ 1) (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) {k n : ℕ} (hkn : k < n) (hk : (2 : ℝ) ^ k ≤ e.N) :
    ∫ x in torusBox e.N, ∫ ω, (∫ y in torusBox e.N, kerK e.N k (n - k) x y * aperture_A0 e k ω y)
        ∂e.gridLaw hν gr =
      (e.N : ℝ) ^ 2 * ∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
        ∑ r, kerP e.N k x (siteEmb r) * siteEnergy (e.initial w) r) ∂e.law := by
  have := apc_gridLaw_finite e hlaw hν gr
  have hG := apc_G_A0 e hν gr hτ0 hτ1 hk
  rw [apc_avg_ker (apc_kerK_ker e.N hkn) hG, apc_avg_swap hG]
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := by
    have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e.N)
    positivity
  have e1 : ∀ ω : e.GridΩ ng, ∫ y in torusBox e.N, aperture_A0 e k ω y = (e.N : ℝ) ^ 2 *
      cNorm1 e.N (fun x => testQ (scatW (e.initial ω.1)) k x -
        ∑ r, kerP e.N k x (siteEmb r) * siteEnergy (e.initial ω.1) r) := fun ω => by
    unfold aperture_A0 cNorm1
    rw [e.nodeS_zero hncp ω, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    simp_rw [siteEnergy_eq_rowEn]
  rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul]
  congr 1
  exact apc_gridLaw_fst e hlaw hν gr (fun w => cNorm1 e.N (fun x =>
    testQ (scatW (e.initial w)) k x - ∑ r, kerP e.N k x (siteEmb r) * siteEnergy (e.initial w) r))

/-- The centre average of the smoothed excess is `V ⟨(A_k(s_j) − H)_+⟩`. -/
private theorem apc_avg_Ex (hlaw : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {Bs : ℝ}
    (hBs : 0 < Bs) (G H : ℝ) {k n : ℕ} (hkn : k < n) (hk : (2 : ℝ) ^ k ≤ e.N) (j : ℕ) :
    ∫ x in torusBox e.N, ∫ ω, (∫ y in torusBox e.N, kerK e.N k (n - k) x y *
        max 0 (e.retainA gr Bs G k ω j y - H)) ∂e.gridLaw hν gr =
      (e.N : ℝ) ^ 2 * e.retainExcess hν gr Bs G k j H := by
  have := apc_gridLaw_finite e hlaw hν gr
  have hG := apc_G_Ex e hν gr hτ0 hτ1 hBs G H hk j
  rw [apc_avg_ker (apc_kerK_ker e.N hkn) hG]
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := by
    have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e.N)
    positivity
  unfold Experiment.retainExcess Experiment.cAvg
  simp only [Set.indicator_univ]
  rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- The centre average of `P_l ∗ d_•` at node `m` is `V⁰ E d(s_m)`. -/
private theorem apc_avg_Pd (hlaw : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (l m : ℕ) :
    ∫ x in torusBox e.N, ∫ ω, (∑ r, kerP e.N l x (siteEmb r) *
        rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r) ∂e.gridLaw hν gr =
      e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr m) := by
  have := apc_gridLaw_finite e hlaw hν gr
  have hG := apc_G_Pd e hν gr hτ0 hτ1 l m
  rw [apc_avg_swap hG]
  have hκ := apc_kerP_ker e.N l
  have e1 : ∀ ω : e.GridΩ ng, ∫ x in torusBox e.N, (∑ r, kerP e.N l x (siteEmb r) *
      rowEn (scatW (e.nodeS ω m)) (siteVec e.N) r) = transEnergy (e.nodeS ω m) := fun ω => by
    rw [integral_finsetSum _ fun r _ => (apc_ker_col hκ (siteEmb r)).mul_const _, apc_trans_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_mul_const, hκ.2.2.1, one_mul]
  rw [integral_congr_ae (ae_of_all _ e1)]
  exact e.node_mean hlaw hν gr (G := fun w A y => transEnergy (e.state w A y))
    (apc_trans_meas e) (apc_trans_bound e hτ0 hτ1) m

/-- The centre average of `|E_l|` at node `m` is `V E‖E_l(s_m)‖₁`. -/
private theorem apc_avg_E1 [IsProbabilityMeasure e.shift] (hlaw : e.law Set.univ ≤ 1)
    (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N)
    (m : ℕ) :
    ∫ x in torusBox e.N, ∫ ω, |aperture_E e l ω m x| ∂e.gridLaw hν gr =
      (e.N : ℝ) ^ 2 * e.mean (aperture_GE e l) (clockTime gr m) := by
  have := apc_gridLaw_finite e hlaw hν gr
  have hG := apc_G_abs (apc_G_E e hν gr hncp hτ0 hτ1 hl m)
  rw [apc_avg_swap hG]
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := by
    have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e.N)
    positivity
  have e1 : ∀ ω : e.GridΩ ng, ∫ x in torusBox e.N, |aperture_E e l ω m x| =
      (e.N : ℝ) ^ 2 * aperture_GE e l ω.1 (clockRung ω.2 m) (clockY ω.2 m) := fun ω => by
    unfold aperture_GE cNorm1 aperture_E
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rfl
  rw [integral_congr_ae (ae_of_all _ e1), integral_const_mul]
  congr 1
  exact e.node_mean hlaw hν gr (G := aperture_GE e l) (apc_GE_meas e l)
    (apc_GE_bound e hncp hτ0 hτ1 hl) m

/-- The centre average of `Y`: the initial gap, the excess, `𝓑^{−50} V⁻¹ Σ h_m E d(s_m)` and the
copy errors `Σ h_m (E‖E_n‖₁ + E‖E_k‖₁)(s_m)`; `Y` is a.e. bounded. -/
private theorem apc_avg_Y [IsProbabilityMeasure e.shift] (hlaw : e.law Set.univ ≤ 1) (hncp
    : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {Bs : ℝ} (hBs : 0 < Bs) (G H : ℝ) {n k : ℕ}
    (hkn : k < n) (hnN : (2 : ℝ) ^ n ≤ e.N) (j : ℕ) :
    aperture_Fld (e.gridLaw hν gr) (aperture_Y e gr Bs G H n k j) ∧
    e.cAvg hν gr (fun _ => Set.univ) (aperture_Y e gr Bs G H n k j) =
      (∫ w, cNorm1 e.N (fun x => testQ (scatW (e.initial w)) k x -
        ∑ r, kerP e.N k x (siteEmb r) * siteEnergy (e.initial w) r) ∂e.law) +
      e.retainExcess hν gr Bs G k j H +
      Bs ^ (-50 : ℝ) * (((e.N : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range j, clockStep gr m *
        e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr m)) +
      ∑ m ∈ Finset.range j, clockStep gr m *
        (e.mean (aperture_GE e n) (clockTime gr m) +
          e.mean (aperture_GE e k) (clockTime gr m)) := by
  have := apc_gridLaw_finite e hlaw hν gr
  have hτ0' : 0 ≤ e.τ := hτ0.le
  have hτ1' : e.τ ≤ 1 := hτ1.le
  have hkN : (2 : ℝ) ^ k ≤ e.N := (pow_le_pow_right₀ one_le_two hkn.le).trans hnN
  have hκ := apc_kerK_ker e.N hkn
  have hN : ((e.N : ℝ) ^ 2) ≠ 0 := by
    have : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e.N)
    positivity
  have g1 := apc_G_ker hκ (apc_G_A0 e hν gr hτ0' hτ1' hkN)
  have g2 := apc_G_ker hκ (apc_G_Ex e hν gr hτ0' hτ1' hBs G H hkN j)
  have gD : aperture_Fld (e.gridLaw hν gr) fun x ω => e.retainD gr n ω j x :=
    apc_G_sum _ fun m _ => apc_G_cmul _ (apc_G_Pd e hν gr hτ0' hτ1' n m)
  have g3 := apc_G_cmul (Bs ^ (-50 : ℝ)) gD
  have gE : ∀ m, aperture_Fld (e.gridLaw hν gr) fun x ω => |aperture_E e n ω m x| +
      ∫ y in torusBox e.N, kerK e.N k (n - k) x y * |aperture_E e k ω m y| := fun m =>
    apc_G_add (apc_G_abs (apc_G_E e hν gr hncp hτ0 hτ1 hnN m))
      (apc_G_ker hκ (apc_G_abs (apc_G_E e hν gr hncp hτ0 hτ1 hkN m)))
  have g4 := apc_G_sum (Finset.range j) fun m _ => apc_G_cmul (clockStep gr m) (gE m)
  have gY : aperture_Fld (e.gridLaw hν gr) (aperture_Y e gr Bs G H n k j) :=
    apc_G_add (apc_G_add (apc_G_add g1 g2) g3) g4
  refine ⟨gY, ?_⟩
  have s1 := apc_avg_add (N := e.N) (apc_G_add (apc_G_add g1 g2) g3) g4
  have s2 := apc_avg_add (N := e.N) (apc_G_add g1 g2) g3
  have s3 := apc_avg_add (N := e.N) g1 g2
  beta_reduce at s1 s2 s3
  have hD : ∫ x in torusBox e.N, ∫ ω, e.retainD gr n ω j x ∂e.gridLaw hν gr =
      ∑ m ∈ Finset.range j, clockStep gr m *
        e.mean (fun w A y => transEnergy (e.state w A y)) (clockTime gr m) := by
    unfold Experiment.retainD
    rw [apc_avg_sum (Finset.range j) fun m _ => apc_G_cmul _ (apc_G_Pd e hν gr hτ0' hτ1' n m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [apc_avg_cmul, apc_avg_Pd e hν gr hlaw hτ0' hτ1' n m]
  have hE : ∫ x in torusBox e.N, ∫ ω, (∑ m ∈ Finset.range j, clockStep gr m *
      (|aperture_E e n ω m x| +
        ∫ y in torusBox e.N, kerK e.N k (n - k) x y * |aperture_E e k ω m y|))
        ∂e.gridLaw hν gr =
      (e.N : ℝ) ^ 2 * ∑ m ∈ Finset.range j, clockStep gr m *
        (e.mean (aperture_GE e n) (clockTime gr m) +
          e.mean (aperture_GE e k) (clockTime gr m)) := by
    rw [apc_avg_sum (Finset.range j) fun m _ => apc_G_cmul (clockStep gr m) (gE m),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have t1 := apc_avg_add (N := e.N) (apc_G_abs (apc_G_E e hν gr hncp hτ0 hτ1 hnN m))
      (apc_G_ker hκ (apc_G_abs (apc_G_E e hν gr hncp hτ0 hτ1 hkN m)))
    beta_reduce at t1
    rw [apc_avg_cmul, t1, apc_avg_ker hκ (apc_G_abs (apc_G_E e hν gr hncp hτ0 hτ1 hkN m)),
      apc_avg_E1 e hν gr hlaw hncp hτ0 hτ1 hnN m, apc_avg_E1 e hν gr hlaw hncp hτ0 hτ1 hkN m]
    ring
  unfold Experiment.cAvg
  simp only [Set.indicator_univ]
  unfold aperture_Y
  rw [s1, s2, s3, apc_avg_A0 e hν gr hlaw hncp hτ0' hτ1' hkn hkN,
    apc_avg_Ex e hν gr hlaw hτ0' hτ1' hBs G H hkn hkN j, apc_avg_cmul, hD, hE]
  have hN1 : (e.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e.N)
  field_simp

/-- The left Riemann sums on a grid prefix of a nonnegative state function are at most its
integral over `[0, T]` plus the mesh error. -/
private theorem apc_riemann (hlaw : e.law Set.univ ≤ 1) [IsProbabilityMeasure e.shift]
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} {Gb : ℝ}
    (hGm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2)
    (hGb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ Gb) (hGb0 : 0 ≤ Gb) (hG0 : ∀ w A y, 0 ≤ G w A y)
    {h₀ T : ℝ} (hfit : GridFits gr h₀ T) {j : ℕ} (hj : j ≤ ng) :
    ∑ m ∈ Finset.range j, clockStep gr m * e.mean G (clockTime gr m) ≤
      (∫ s in (0 : ℝ)..T, e.mean G s) + 2 * e.m * Gb * T * h₀ := by
  have h1 := apc_range_mono hj fun m => mul_nonneg (apc_step_nonneg gr m)
    (apc_mean_nonneg e hG0 (apc_time_nonneg gr m))
  have h2 := e.riemann_mean hlaw gr hGm hGb hGb0 ng le_rfl fun k hk => hfit.1 k hk
  rw [hfit.2] at h2
  linarith [(abs_le.1 h2).2]

/-- Under (41.9) with `ε < 0` the mean energy vanishes on `[0, T]`. -/
private theorem apc_energy_zero {κc q ε T : ℝ} (hT : 0 ≤ T) (hinc : IncidentHyp e κc q ε T)
    (hε : ε < 0) :
    ∫ s in (0 : ℝ)..T, e.mean (fun w A y => transEnergy (e.state w A y)) s = 0 := by
  have hz : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      e.mean (fun w A y => transEnergy (e.state w A y)) s = 0 := fun s hs => by
    rw [Set.uIcc_of_le hT] at hs
    have h1 := hinc.2 s hs
    have hd := apc_mean_nonneg e (G := fun w A y => transEnergy (e.state w A y))
      (fun w A y => by
        rw [apc_trans_eq]
        exact Finset.sum_nonneg fun r _ => apc_rowEn_nonneg (apc_W_nonneg _) _ r) hs.1
    have hF := apc_mean_nonneg e (G := fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
        if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) * siteEnergy (e.state w A y) i)
      (fun w A y => Finset.sum_nonneg fun i _ => mul_nonneg
        (add_nonneg (norm_nonneg _) (by split_ifs <;> norm_num))
        (by rw [siteEnergy_eq_rowEn]; exact apc_rowEn_nonneg (apc_W_nonneg _) _ i)) hs.1
    nlinarith
  rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]

end AcParts


/-- (43.8) on the grid prefix `0, …, j`: there are jointly measurable `X, Y ≥ 0` with
`B_{n,k}(i, x) + J_n^*(j, x) ≤ C(H + X + Y)` at every node `i ≤ j`, a uniform exponential
moment of `X`, and `⟨Y⟩` bounded by the excess `⟨(g_k ∗ J_k^*(s_j) − H)_+⟩` of (43.1),
the initial gap `E‖Q_k(0) − P_k ∗ d_•(0)‖₁`, `C(𝓑^{−50} + ε + e^{−T})𝒟` and the copy
error `η`. -/
theorem prefix_compare {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C cX : ℝ, 0 < C ∧ 0 < cX ∧
    ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T κc q ε : ℝ, 2 < T → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
      (∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε T) →
    ∀ (Bs G : ℝ), 1 ≤ Bs → ∀ n k : ℕ, k < n → (2 : ℝ) ^ n ≤ e.N →
      Bs ^ G * 2 ^ k ≤ (2 : ℝ) ^ n →
    ∀ H : ℝ, 0 ≤ H → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ j ≤ ng,
      ∃ X Y : ℝ × ℝ → e'.GridΩ ng → ℝ,
        Measurable (fun p : (ℝ × ℝ) × e'.GridΩ ng => X p.1 p.2) ∧
        Measurable (fun p : (ℝ × ℝ) × e'.GridΩ ng => Y p.1 p.2) ∧
        (∀ x ω, 0 ≤ X x ω ∧ 0 ≤ Y x ω) ∧
        (∀ᵐ ω ∂e'.gridLaw hν gr, ∀ x : ℝ × ℝ, ∀ i ≤ j,
          testB (scatW (e'.nodeS ω i)) n k x + e'.retainJ gr Bs n ω j x ≤
            C * (H + X x ω + Y x ω)) ∧
        (∀ x : ℝ × ℝ, Integrable (fun ω => Real.exp (cX * X x ω)) (e'.gridLaw hν gr) ∧
          ∫ ω, Real.exp (cX * X x ω) ∂e'.gridLaw hν gr ≤ C) ∧
        Integrable (fun p : (ℝ × ℝ) × e'.GridΩ ng => Y p.1 p.2)
          ((volume.restrict (torusBox e'.N)).prod (e'.gridLaw hν gr)) ∧
        e'.cAvg hν gr (fun _ => Set.univ) Y ≤
          e'.retainExcess hν gr Bs G k j H +
            (∫ w, cNorm1 e'.N (fun x => testQ (scatW (e'.initial w)) k x -
                ∑ r, kerP e'.N k x (siteEmb r) * siteEnergy (e'.initial w) r) ∂e'.law) +
            C * (Bs ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
              (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) +
            η := by
  obtain ⟨Cd, hCd, hsplit⟩ := sphere_grid_split hχ
  obtain ⟨a, ha, htail⟩ := sphere_tail hχ
  obtain ⟨Cang, hCang, hang⟩ := sphere_angular_cost hχ
  obtain ⟨Csc, hCsc, hsc⟩ := signed_compare
  obtain ⟨Cs, hCs, hsm⟩ := kerK_smooth
  set C₁ := 5 / 3 * (1 + 5 / 2 * Cs + (2 * Csc + 1) + Cd) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨max C₁ (max (1 + 2 * Real.exp 1) (max 1 (2 * Cang))), a / 4,
    lt_of_lt_of_le hC₁0 (le_max_left _ _), by positivity, ?_⟩
  intro e he hM hlaw T κc q ε hT hτ0 hτT hinc Bs G hBs n k hkn hnN hscale H hH η hη
  have hT0 : 0 < T := by linarith
  have hτ1 : e.τ < 1 := lt_of_le_of_lt hτT (Real.exp_lt_one_iff.2 (by linarith))
  have hBs0 : 0 < Bs := by linarith
  have hkN : (2 : ℝ) ^ k ≤ e.N := (pow_le_pow_right₀ one_le_two hkn.le).trans hnN
  obtain ⟨n₁, hn₁⟩ := hsplit e he hM hτ0 hτ1
  obtain ⟨n₂, hn₂⟩ := htail e he hM hlaw hτ0 hτ1 T hT0 Bs hBs0 n hnN
  obtain ⟨n₃, hn₃⟩ := htail e he hM hlaw hτ0 hτ1 T hT0 Bs hBs0 k hkN
  obtain ⟨n₄, hn₄⟩ := hang e he T κc q ε hT hτ0 hτT hinc n hnN (η / 4) (by positivity)
  obtain ⟨n₅, hn₅⟩ := hang e he T κc q ε hT hτ0 hτT hinc k hkN (η / 4) (by positivity)
  refine ⟨max (max (max n₁ n₂) (max n₃ n₄)) (max n₅ 1), fun ncp hncp => ?_⟩
  intro e'
  obtain ⟨hν, h₂, hh₂, htn⟩ := hn₂ ncp (by omega)
  obtain ⟨_, h₃, hh₃, htk⟩ := hn₃ ncp (by omega)
  have hspl := hn₁ ncp (by omega) hν
  have han := hn₄ ncp (by omega)
  have hak := hn₅ ncp (by omega)
  have hincp := hinc ncp (by omega)
  have : IsProbabilityMeasure e'.shift := hν
  have hncp0 : 0 < e'.ncp := show 0 < ncp by omega
  have hlaw' : e'.law Set.univ ≤ 1 := hlaw
  have hτ0' : 0 < e'.τ := hτ0
  have hτ1' : e'.τ < 1 := hτ1
  have hnN' : (2 : ℝ) ^ n ≤ e'.N := hnN
  have hkN' : (2 : ℝ) ^ k ≤ e'.N := hkN
  set v : ℝ := ((e'.N : ℝ) ^ 2)⁻¹ with hv
  have hv0 : 0 < v := by
    have : (e'.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e'.N)
    positivity
  set Gd : ℝ := (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2) with hGd
  set Ge : ℝ := v * (64 * (e'.N : ℝ) ^ 2 * aperture_Kw e' *
    (volume.restrict (torusBox e'.N)).real Set.univ) with hGe
  have hKw : 0 ≤ aperture_Kw e' := by
    have hb : 0 ≤ copyBeta e'.τ e'.ncp := apc_beta_nonneg hτ1'.le
    unfold aperture_Kw
    exact add_nonneg (add_nonneg (div_nonneg zero_le_two (mul_nonneg hb hτ0'.le)) (by norm_num))
      (mul_nonneg (by norm_num) (div_nonneg hb hτ0'.le))
  have hGe0 : 0 ≤ Ge := mul_nonneg hv0.le (mul_nonneg (by positivity) measureReal_nonneg)
  set Km : ℝ := 2 * e'.m * T * (Bs ^ (-50 : ℝ) * v * Gd + 2 * Ge) + 1 with hKmd
  have hKm : 0 < Km := by positivity
  refine ⟨hν, min (min h₂ h₃) (η / (2 * Km)), by positivity, fun ng gr hfit j hj => ?_⟩
  have hfit₂ := gridFits_mono hfit ((min_le_left _ _).trans (min_le_left _ _))
  have hfit₃ := gridFits_mono hfit ((min_le_left _ _).trans (min_le_right _ _))
  have hgood := apc_good_ae gr e' hν
  have := apc_gridLaw_finite e' hlaw' hν gr
  have hκ := apc_kerK_ker e'.N hkn
  refine ⟨fun x ω => aperture_X e' gr Bs n k j x ω, fun x ω => aperture_Y e' gr Bs G H n k j x ω,
    apc_X_meas e' gr Bs hkn j, apc_Y_meas e' gr Bs G H hkn j,
    fun x ω => ⟨apc_X_nonneg e' gr Bs hkn j x ω, apc_Y_nonneg e' gr hBs0 G H hkn j x ω⟩,
    ?_, ?_, (apc_G_int_prod (apc_avg_Y e' hν gr hlaw' hncp0 hτ0' hτ1' hBs0 G H hkn hnN' j).1), ?_⟩
  · -- the pathwise bound
    filter_upwards [hspl ng gr, hgood] with ω hsp hw
    intro x i hi
    have hb := apc_bound e' hncp0 hτ0' hτ1' gr hCd.le hCsc.le hCs.le hsc hsm hBs hkn hnN' hscale hH
      j ω hw (fun l hl x => ⟨(hsp l hl x).1, (hsp l hl x).2.1⟩) x i hi
    refine hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact add_nonneg (add_nonneg hH (apc_X_nonneg e' gr Bs hkn j x ω))
      (apc_Y_nonneg e' gr hBs0 G H hkn j x ω)
  · -- the exponential moment
    intro x
    set B : ℝ := ∑ i ∈ Finset.range (j + 1), aperture_BM e' gr i with hB
    have hbd : ∀ᵐ ω ∂e'.gridLaw hν gr, ∀ l, (2 : ℝ) ^ l ≤ e'.N → ∀ y,
        |e'.sphereU gr Bs l ω j y| ≤ B := hgood.mono fun ω hw l hl y => by
      rw [abs_of_nonneg (apc_U_basic gr Bs l j ω y).1]
      exact apc_U_le gr hτ0'.le hτ1'.le hw hBs0 hl j y
    have hmom : ∀ l, (2 : ℝ) ^ l ≤ e'.N → GridFits gr (min (min h₂ h₃) (η / (2 * Km))) T →
        (∀ y u, 0 ≤ u → e'.gridLaw hν gr {ω | u < e'.sphereU gr Bs l ω j y} ≤
          ENNReal.ofReal (2 * Real.exp (1 - a * u))) →
        ∀ y, ∫ ω, Real.exp (a / 2 * e'.sphereU gr Bs l ω j y) ∂e'.gridLaw hν gr ≤
          1 + 2 * Real.exp 1 := fun l hl _ ht y =>
      (apc_exp_tail (e'.gridLaw hν gr) (apc_gridLaw_mass e' hlaw' hν gr)
        ((apc_sphereU_meas e' gr Bs l j).comp (measurable_const.prodMk measurable_id))
        (fun ω => (apc_U_basic gr Bs l j ω y).1) ha (ht y)
        (hbd.mono fun ω h => (le_abs_self _).trans (h l hl y))).2
    have hX := apc_exp_X (e'.gridLaw hν gr) hκ x
      ((apc_sphereU_meas e' gr Bs n j).comp (measurable_const.prodMk measurable_id))
      (apc_sphereU_meas e' gr Bs k j) (B := B)
      (hbd.mono fun ω h => ⟨h n hnN' x, h k hkN'⟩)
      (hmom n hnN' hfit (fun y u hu => htn ng gr hfit₂ j hj y u hu) x)
      (hmom k hkN' hfit (fun y u hu => htk ng gr hfit₃ j hj y u hu))
    refine ⟨?_, hX.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    have e1 : (fun ω => Real.exp (a / 4 * aperture_X e' gr Bs n k j x ω)) =
        fun ω => Real.exp (a / 4 * (e'.sphereU gr Bs n ω j x + ∫ y in torusBox e'.N,
          kerK e'.N k (n - k) x y * e'.sphereU gr Bs k ω j y)) := rfl
    rw [e1]
    exact hX.1
  · -- the centre average of `Y`
    rw [(apc_avg_Y e' hν gr hlaw' hncp0 hτ0' hτ1' hBs0 G H hkn hnN' j).2]
    set h₀ := min (min h₂ h₃) (η / (2 * Km)) with hh₀
    have hh₀0 : 0 ≤ h₀ := by positivity
    have hh₀K : h₀ * Km ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (min h₂ h₃) (η / (2 * Km))) hKm.le
      have e2 : η / (2 * Km) * Km = η / 2 := by field_simp
      rw [e2] at this
      exact this
    set D := ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s with hD
    have hRd := apc_riemann e' gr hlaw' (G := fun w A y => transEnergy (e'.state w A y))
      (apc_trans_meas e') (apc_trans_bound e' hτ0'.le hτ1'.le) (by positivity)
      (fun w A y => by
        rw [apc_trans_eq]
        exact Finset.sum_nonneg fun r _ => apc_rowEn_nonneg (apc_W_nonneg _) _ r) hfit hj
    have hGE0 : ∀ l w A y, 0 ≤ aperture_GE e' l w A y := fun l w A y => by
      unfold aperture_GE cNorm1
      exact mul_nonneg hv0.le (integral_nonneg fun x => abs_nonneg _)
    have hRn := apc_riemann e' gr hlaw' (G := aperture_GE e' n) (apc_GE_meas e' n)
      (apc_GE_bound e' hncp0 hτ0' hτ1' hnN') hGe0 (hGE0 n) hfit hj
    have hRk := apc_riemann e' gr hlaw' (G := aperture_GE e' k) (apc_GE_meas e' k)
      (apc_GE_bound e' hncp0 hτ0' hτ1' hkN') hGe0 (hGE0 k) hfit hj
    have han' : (∫ s in (0 : ℝ)..T, e'.mean (aperture_GE e' n) s) ≤
        Cang * (ε + Real.exp (-T)) * v * D + η / 4 := han
    have hak' : (∫ s in (0 : ℝ)..T, e'.mean (aperture_GE e' k) s) ≤
        Cang * (ε + Real.exp (-T)) * v * D + η / 4 := hak
    have hsum : ∑ m ∈ Finset.range j, clockStep gr m *
        (e'.mean (aperture_GE e' n) (clockTime gr m) +
          e'.mean (aperture_GE e' k) (clockTime gr m)) =
        (∑ m ∈ Finset.range j, clockStep gr m * e'.mean (aperture_GE e' n) (clockTime gr m)) +
        ∑ m ∈ Finset.range j, clockStep gr m * e'.mean (aperture_GE e' k) (clockTime gr m) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => mul_add _ _ _
    rw [hsum]
    have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hT0.le fun s hs =>
      apc_mean_nonneg e' (fun w A y => by
        rw [apc_trans_eq]
        exact Finset.sum_nonneg fun r _ => apc_rowEn_nonneg (apc_W_nonneg _) _ r) hs.1
    set C := max C₁ (max (1 + 2 * Real.exp 1) (max 1 (2 * Cang))) with hC
    have hC1 : 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC2 : 2 * Cang ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hB50 : 0 < Bs ^ (-50 : ℝ) := Real.rpow_pos_of_pos hBs0 _
    -- the energy terms
    have hkey : Bs ^ (-50 : ℝ) * (v * D) + 2 * (Cang * (ε + Real.exp (-T)) * v * D) ≤
        C * (Bs ^ (-50 : ℝ) + ε + Real.exp (-T)) * v * D := by
      by_cases hδ : 0 ≤ ε + Real.exp (-T)
      · have h1 := mul_le_mul_of_nonneg_right (hC1) (mul_nonneg hB50.le (mul_nonneg hv0.le hD0))
        have h2 := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hδ (mul_nonneg hv0.le hD0))
        nlinarith
      · have hε : ε < 0 := by linarith [Real.exp_pos (-T)]
        have hD' : D = 0 := apc_energy_zero e' hT0.le hincp hε
        rw [hD']
        simp
    have hm1 := mul_le_mul_of_nonneg_left hRd (mul_nonneg hB50.le hv0.le)
    have hmesh : Bs ^ (-50 : ℝ) * v * (2 * e'.m * Gd * T * h₀) + 2 * e'.m * Ge * T * h₀ +
        2 * e'.m * Ge * T * h₀ ≤ η / 2 := by
      have : Bs ^ (-50 : ℝ) * v * (2 * e'.m * Gd * T * h₀) + 2 * e'.m * Ge * T * h₀ +
          2 * e'.m * Ge * T * h₀ = h₀ * (Km - 1) := by rw [hKmd]; ring
      rw [this]
      linarith
    linarith

/-! ### The threshold before the cell choice -/

/-- `prefix_compare` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem prefix_compare' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C cX : ℝ, 0 < C ∧ 0 < cX ∧
    ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, 2 < T → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
    ∀ (Bs G : ℝ), 1 ≤ Bs → ∀ n k : ℕ, k < n → (2 : ℝ) ^ n ≤ e.N →
      Bs ^ G * 2 ^ k ≤ (2 : ℝ) ^ n →
    ∀ H : ℝ, 0 ≤ H → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T) →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ j ≤ ng,
      ∃ X Y : ℝ × ℝ → e'.GridΩ ng → ℝ,
        Measurable (fun p : (ℝ × ℝ) × e'.GridΩ ng => X p.1 p.2) ∧
        Measurable (fun p : (ℝ × ℝ) × e'.GridΩ ng => Y p.1 p.2) ∧
        (∀ x ω, 0 ≤ X x ω ∧ 0 ≤ Y x ω) ∧
        (∀ᵐ ω ∂e'.gridLaw hν gr, ∀ x : ℝ × ℝ, ∀ i ≤ j,
          testB (scatW (e'.nodeS ω i)) n k x + e'.retainJ gr Bs n ω j x ≤
            C * (H + X x ω + Y x ω)) ∧
        (∀ x : ℝ × ℝ, Integrable (fun ω => Real.exp (cX * X x ω)) (e'.gridLaw hν gr) ∧
          ∫ ω, Real.exp (cX * X x ω) ∂e'.gridLaw hν gr ≤ C) ∧
        Integrable (fun p : (ℝ × ℝ) × e'.GridΩ ng => Y p.1 p.2)
          ((volume.restrict (torusBox e'.N)).prod (e'.gridLaw hν gr)) ∧
        e'.cAvg hν gr (fun _ => Set.univ) Y ≤
          e'.retainExcess hν gr Bs G k j H +
            (∫ w, cNorm1 e'.N (fun x => testQ (scatW (e'.initial w)) k x -
                ∑ r, kerP e'.N k x (siteEmb r) * siteEnergy (e'.initial w) r) ∂e'.law) +
            C * (Bs ^ (-50 : ℝ) + ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ *
              (∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s) +
            η := by
  obtain ⟨Cd, hCd, hsplit⟩ := sphere_grid_split' hχ
  obtain ⟨a, ha, htail⟩ := sphere_tail' hχ
  obtain ⟨Cang, hCang, hang⟩ := sphere_angular_cost' hχ
  obtain ⟨Csc, hCsc, hsc⟩ := signed_compare
  obtain ⟨Cs, hCs, hsm⟩ := kerK_smooth
  set C₁ := 5 / 3 * (1 + 5 / 2 * Cs + (2 * Csc + 1) + Cd) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨max C₁ (max (1 + 2 * Real.exp 1) (max 1 (2 * Cang))), a / 4,
    lt_of_lt_of_le hC₁0 (le_max_left _ _), by positivity, ?_⟩
  intro e he hM T κc q ε hT hτ0 hτT Bs G hBs n k hkn hnN hscale H hH η hη
  have hT0 : 0 < T := by linarith
  have hτ1 : e.τ < 1 := lt_of_le_of_lt hτT (Real.exp_lt_one_iff.2 (by linarith))
  have hBs0 : 0 < Bs := by linarith
  have hkN : (2 : ℝ) ^ k ≤ e.N := (pow_le_pow_right₀ one_le_two hkn.le).trans hnN
  obtain ⟨n₁, hn₁⟩ := hsplit e he hM hτ0 hτ1
  obtain ⟨n₂, hn₂⟩ := htail e he hM hτ0 hτ1 T hT0 Bs hBs0 n hnN
  obtain ⟨n₃, hn₃⟩ := htail e he hM hτ0 hτ1 T hT0 Bs hBs0 k hkN
  obtain ⟨n₄, hn₄⟩ := hang e he T κc q ε hT hτ0 hτT n hnN (η / 4) (by positivity)
  obtain ⟨n₅, hn₅⟩ := hang e he T κc q ε hT hτ0 hτT k hkN (η / 4) (by positivity)
  refine ⟨max (max (max n₁ n₂) (max n₃ n₄)) (max n₅ 1), fun cc' hlaw hinc ncp hncp => ?_⟩
  intro e'
  obtain ⟨hν, h₂, hh₂, htn⟩ := hn₂ cc' hlaw ncp (by omega)
  obtain ⟨_, h₃, hh₃, htk⟩ := hn₃ cc' hlaw ncp (by omega)
  have hspl := hn₁ cc' ncp (by omega) hν
  have han := hn₄ cc' hlaw hinc ncp (by omega)
  have hak := hn₅ cc' hlaw hinc ncp (by omega)
  have hincp := hinc ncp (by omega)
  have : IsProbabilityMeasure e'.shift := hν
  have hncp0 : 0 < e'.ncp := show 0 < ncp by omega
  have hlaw' : e'.law Set.univ ≤ 1 := hlaw
  have hτ0' : 0 < e'.τ := hτ0
  have hτ1' : e'.τ < 1 := hτ1
  have hnN' : (2 : ℝ) ^ n ≤ e'.N := hnN
  have hkN' : (2 : ℝ) ^ k ≤ e'.N := hkN
  set v : ℝ := ((e'.N : ℝ) ^ 2)⁻¹ with hv
  have hv0 : 0 < v := by
    have : (e'.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne e'.N)
    positivity
  set Gd : ℝ := (e'.N : ℝ) ^ 2 * (8 * (e'.N : ℝ) ^ 2 / Real.pi ^ 2) with hGd
  set Ge : ℝ := v * (64 * (e'.N : ℝ) ^ 2 * aperture_Kw e' *
    (volume.restrict (torusBox e'.N)).real Set.univ) with hGe
  have hKw : 0 ≤ aperture_Kw e' := by
    have hb : 0 ≤ copyBeta e'.τ e'.ncp := apc_beta_nonneg hτ1'.le
    unfold aperture_Kw
    exact add_nonneg (add_nonneg (div_nonneg zero_le_two (mul_nonneg hb hτ0'.le)) (by norm_num))
      (mul_nonneg (by norm_num) (div_nonneg hb hτ0'.le))
  have hGe0 : 0 ≤ Ge := mul_nonneg hv0.le (mul_nonneg (by positivity) measureReal_nonneg)
  set Km : ℝ := 2 * e'.m * T * (Bs ^ (-50 : ℝ) * v * Gd + 2 * Ge) + 1 with hKmd
  have hKm : 0 < Km := by positivity
  refine ⟨hν, min (min h₂ h₃) (η / (2 * Km)), by positivity, fun ng gr hfit j hj => ?_⟩
  have hfit₂ := gridFits_mono hfit ((min_le_left _ _).trans (min_le_left _ _))
  have hfit₃ := gridFits_mono hfit ((min_le_left _ _).trans (min_le_right _ _))
  have hgood := apc_good_ae gr e' hν
  have := apc_gridLaw_finite e' hlaw' hν gr
  have hκ := apc_kerK_ker e'.N hkn
  refine ⟨fun x ω => aperture_X e' gr Bs n k j x ω, fun x ω => aperture_Y e' gr Bs G H n k j x ω,
    apc_X_meas e' gr Bs hkn j, apc_Y_meas e' gr Bs G H hkn j,
    fun x ω => ⟨apc_X_nonneg e' gr Bs hkn j x ω, apc_Y_nonneg e' gr hBs0 G H hkn j x ω⟩,
    ?_, ?_, (apc_G_int_prod (apc_avg_Y e' hν gr hlaw' hncp0 hτ0' hτ1' hBs0 G H hkn hnN' j).1), ?_⟩
  · -- the pathwise bound
    filter_upwards [hspl ng gr, hgood] with ω hsp hw
    intro x i hi
    have hb := apc_bound e' hncp0 hτ0' hτ1' gr hCd.le hCsc.le hCs.le hsc hsm hBs hkn hnN' hscale hH
      j ω hw (fun l hl x => ⟨(hsp l hl x).1, (hsp l hl x).2.1⟩) x i hi
    refine hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact add_nonneg (add_nonneg hH (apc_X_nonneg e' gr Bs hkn j x ω))
      (apc_Y_nonneg e' gr hBs0 G H hkn j x ω)
  · -- the exponential moment
    intro x
    set B : ℝ := ∑ i ∈ Finset.range (j + 1), aperture_BM e' gr i with hB
    have hbd : ∀ᵐ ω ∂e'.gridLaw hν gr, ∀ l, (2 : ℝ) ^ l ≤ e'.N → ∀ y,
        |e'.sphereU gr Bs l ω j y| ≤ B := hgood.mono fun ω hw l hl y => by
      rw [abs_of_nonneg (apc_U_basic gr Bs l j ω y).1]
      exact apc_U_le gr hτ0'.le hτ1'.le hw hBs0 hl j y
    have hmom : ∀ l, (2 : ℝ) ^ l ≤ e'.N → GridFits gr (min (min h₂ h₃) (η / (2 * Km))) T →
        (∀ y u, 0 ≤ u → e'.gridLaw hν gr {ω | u < e'.sphereU gr Bs l ω j y} ≤
          ENNReal.ofReal (2 * Real.exp (1 - a * u))) →
        ∀ y, ∫ ω, Real.exp (a / 2 * e'.sphereU gr Bs l ω j y) ∂e'.gridLaw hν gr ≤
          1 + 2 * Real.exp 1 := fun l hl _ ht y =>
      (apc_exp_tail (e'.gridLaw hν gr) (apc_gridLaw_mass e' hlaw' hν gr)
        ((apc_sphereU_meas e' gr Bs l j).comp (measurable_const.prodMk measurable_id))
        (fun ω => (apc_U_basic gr Bs l j ω y).1) ha (ht y)
        (hbd.mono fun ω h => (le_abs_self _).trans (h l hl y))).2
    have hX := apc_exp_X (e'.gridLaw hν gr) hκ x
      ((apc_sphereU_meas e' gr Bs n j).comp (measurable_const.prodMk measurable_id))
      (apc_sphereU_meas e' gr Bs k j) (B := B)
      (hbd.mono fun ω h => ⟨h n hnN' x, h k hkN'⟩)
      (hmom n hnN' hfit (fun y u hu => htn ng gr hfit₂ j hj y u hu) x)
      (hmom k hkN' hfit (fun y u hu => htk ng gr hfit₃ j hj y u hu))
    refine ⟨?_, hX.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    have e1 : (fun ω => Real.exp (a / 4 * aperture_X e' gr Bs n k j x ω)) =
        fun ω => Real.exp (a / 4 * (e'.sphereU gr Bs n ω j x + ∫ y in torusBox e'.N,
          kerK e'.N k (n - k) x y * e'.sphereU gr Bs k ω j y)) := rfl
    rw [e1]
    exact hX.1
  · -- the centre average of `Y`
    rw [(apc_avg_Y e' hν gr hlaw' hncp0 hτ0' hτ1' hBs0 G H hkn hnN' j).2]
    set h₀ := min (min h₂ h₃) (η / (2 * Km)) with hh₀
    have hh₀0 : 0 ≤ h₀ := by positivity
    have hh₀K : h₀ * Km ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (min h₂ h₃) (η / (2 * Km))) hKm.le
      have e2 : η / (2 * Km) * Km = η / 2 := by field_simp
      rw [e2] at this
      exact this
    set D := ∫ s in (0 : ℝ)..T, e'.mean (fun w A y => transEnergy (e'.state w A y)) s with hD
    have hRd := apc_riemann e' gr hlaw' (G := fun w A y => transEnergy (e'.state w A y))
      (apc_trans_meas e') (apc_trans_bound e' hτ0'.le hτ1'.le) (by positivity)
      (fun w A y => by
        rw [apc_trans_eq]
        exact Finset.sum_nonneg fun r _ => apc_rowEn_nonneg (apc_W_nonneg _) _ r) hfit hj
    have hGE0 : ∀ l w A y, 0 ≤ aperture_GE e' l w A y := fun l w A y => by
      unfold aperture_GE cNorm1
      exact mul_nonneg hv0.le (integral_nonneg fun x => abs_nonneg _)
    have hRn := apc_riemann e' gr hlaw' (G := aperture_GE e' n) (apc_GE_meas e' n)
      (apc_GE_bound e' hncp0 hτ0' hτ1' hnN') hGe0 (hGE0 n) hfit hj
    have hRk := apc_riemann e' gr hlaw' (G := aperture_GE e' k) (apc_GE_meas e' k)
      (apc_GE_bound e' hncp0 hτ0' hτ1' hkN') hGe0 (hGE0 k) hfit hj
    have han' : (∫ s in (0 : ℝ)..T, e'.mean (aperture_GE e' n) s) ≤
        Cang * (ε + Real.exp (-T)) * v * D + η / 4 := han
    have hak' : (∫ s in (0 : ℝ)..T, e'.mean (aperture_GE e' k) s) ≤
        Cang * (ε + Real.exp (-T)) * v * D + η / 4 := hak
    have hsum : ∑ m ∈ Finset.range j, clockStep gr m *
        (e'.mean (aperture_GE e' n) (clockTime gr m) +
          e'.mean (aperture_GE e' k) (clockTime gr m)) =
        (∑ m ∈ Finset.range j, clockStep gr m * e'.mean (aperture_GE e' n) (clockTime gr m)) +
        ∑ m ∈ Finset.range j, clockStep gr m * e'.mean (aperture_GE e' k) (clockTime gr m) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => mul_add _ _ _
    rw [hsum]
    have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hT0.le fun s hs =>
      apc_mean_nonneg e' (fun w A y => by
        rw [apc_trans_eq]
        exact Finset.sum_nonneg fun r _ => apc_rowEn_nonneg (apc_W_nonneg _) _ r) hs.1
    set C := max C₁ (max (1 + 2 * Real.exp 1) (max 1 (2 * Cang))) with hC
    have hC1 : 1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC2 : 2 * Cang ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hB50 : 0 < Bs ^ (-50 : ℝ) := Real.rpow_pos_of_pos hBs0 _
    -- the energy terms
    have hkey : Bs ^ (-50 : ℝ) * (v * D) + 2 * (Cang * (ε + Real.exp (-T)) * v * D) ≤
        C * (Bs ^ (-50 : ℝ) + ε + Real.exp (-T)) * v * D := by
      by_cases hδ : 0 ≤ ε + Real.exp (-T)
      · have h1 := mul_le_mul_of_nonneg_right (hC1) (mul_nonneg hB50.le (mul_nonneg hv0.le hD0))
        have h2 := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hδ (mul_nonneg hv0.le hD0))
        nlinarith
      · have hε : ε < 0 := by linarith [Real.exp_pos (-T)]
        have hD' : D = 0 := apc_energy_zero e' hT0.le hincp hε
        rw [hD']
        simp
    have hm1 := mul_le_mul_of_nonneg_left hRd (mul_nonneg hB50.le hv0.le)
    have hmesh : Bs ^ (-50 : ℝ) * v * (2 * e'.m * Gd * T * h₀) + 2 * e'.m * Ge * T * h₀ +
        2 * e'.m * Ge * T * h₀ ≤ η / 2 := by
      have : Bs ^ (-50 : ℝ) * v * (2 * e'.m * Gd * T * h₀) + 2 * e'.m * Ge * T * h₀ +
          2 * e'.m * Ge * T * h₀ = h₀ * (Km - 1) := by rw [hKmd]; ring
      rw [this]
      linarith
    linarith

end Anderson2D.Variation
