module

public import Anderson2D.Profiles.Retained
public import Anderson2D.Profiles.SplitStage

/-!
# The pad bound for the experiment family, (45.8) [eq:FA4]

The excess of the retained quantity above the pad height `2C_pad K` is small at every node of
every stage grid, for every scale between the entrance and the top index, for the experiment
family under the inputs of §45.1.1 [step:FA1], (45.8).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Auxiliary facts on the kernels and the sphere tests -/

section Aux

/-- `x ↦ X_x` is continuous. -/
private theorem pb_continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

/-- The fundamental domain is measurable. -/
private theorem pb_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The restriction of the volume to the fundamental domain is finite. -/
private theorem pb_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `λ_R` is jointly continuous for `R > 0`. -/
private theorem pb_lam_cont {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := pb_continuous_chordVec N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

/-- `λ_R` is symmetric. -/
private theorem pb_lam_symm {N : ℕ} (R : ℝ) (x y : ℝ × ℝ) :
    sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

/-- `0 ≤ λ_R ≤ c_R² · 4/R²`. -/
private theorem pb_lam_bound {N : ℕ} {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x, y) = 1` on the fundamental domain. -/
private theorem pb_lam_int2 {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [pb_lam_symm R x]
  exact sphereLam_integral N hR x

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem pb_kerP (N : ℕ) [NeZero N] (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := pb_box_finite N
  induction n with
  | zero =>
    refine ⟨(pb_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := pb_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using pb_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((pb_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (pb_box_meas N) fun y _ =>
          mul_nonneg (pb_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((pb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (pb_lam_bound hR x y).1]
              exact (pb_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (pb_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (pb_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
                (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((pb_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pb_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (pb_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (pb_lam_bound hR x y).1 (pb_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, pb_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((pb_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pb_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (pb_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (pb_lam_bound hR x r.2).1 (pb_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact pb_lam_int2 hR x

end Aux

section Rows

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `‖Σ_k W_{ik}(X_k − X_i)‖² ≤ α_i d_i`. -/
private theorem pb_cent_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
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
/-- `d_i ≥ 0` for nonnegative weights. -/
private theorem pb_rowEn_nonneg {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

omit [InnerProductSpace ℝ F] in
/-- `d_i ≤ B α_i` when all squared distances are at most `B`. -/
private theorem pb_rowEn_le_alpha {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {X : ι → F} {B : ℝ}
    (hX : ∀ j k, ‖X j - X k‖ ^ 2 ≤ B) (i : ι) : rowEn W X i ≤ B * wAlpha W i := by
  unfold rowEn wAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hX i k) (hW i k)

end Rows

section Sphere

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem pb_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := pb_continuous_chordVec N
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

/-- Two sphere tests at one centre are at squared distance at most `64` for `R ≤ N`. -/
private theorem pb_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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

/-- `0 ≤ Z_i ≤ d_i` for the sphere test at nonnegative weights. -/
private theorem pb_rowZ_le {S : Matrix (Site N) (Site N) ℂ} (R : ℝ) (y : ℝ × ℝ) (i : Site N) :
    0 ≤ rowZ (scatW S) (sphereTest N R y) i ∧
      rowZ (scatW S) (sphereTest N R y) i ≤ rowEn (scatW S) (sphereTest N R y) i := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hE := pb_rowEn_nonneg hW (sphereTest N R y) i
  unfold rowZ
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hE
  · rw [div_le_iff₀ h]
    have := pb_cent_le hW (sphereTest N R y) i
    linarith

/-- `d_i ≤ 64 α_i` for the sphere test at `0 < R ≤ N`. -/
private theorem pb_rowEn_le {S : Matrix (Site N) (Site N) ℂ} {R : ℝ} (hR : 0 < R) (hRN : R ≤ N)
    (y : ℝ × ℝ) (i : Site N) : rowEn (scatW S) (sphereTest N R y) i ≤ 64 * scatAlpha S i :=
  pb_rowEn_le_alpha (fun _ _ => sq_nonneg _) (fun j k => pb_sphere_dist hR hRN y j k) i

end Sphere

section Scatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each row of a unitary matrix has `Σ_j |S_{ij}|² = 1`. -/
private theorem pb_unitary_row {S : Matrix ι ι ℂ} (hS : S ∈ Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `α_i ≤ 4` for a unitary matrix. -/
private theorem pb_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ Matrix.unitaryGroup ι ℂ) (x : ι) :
    scatAlpha S x ≤ 4 := by
  unfold scatAlpha scatW
  have h1 : ∀ j, ‖(S - 1) x j‖ ^ 2 ≤ 2 * ‖S x j‖ ^ 2 + 2 * ‖(1 : Matrix ι ι ℂ) x j‖ ^ 2 :=
    fun j => by
      rw [Matrix.sub_apply]
      have := norm_sub_le (S x j) ((1 : Matrix ι ι ℂ) x j)
      nlinarith [norm_nonneg (S x j), norm_nonneg ((1 : Matrix ι ι ℂ) x j),
        norm_nonneg (S x j - (1 : Matrix ι ι ℂ) x j),
        sq_nonneg (‖S x j‖ - ‖(1 : Matrix ι ι ℂ) x j‖)]
  have h2 : ∑ j, ‖(1 : Matrix ι ι ℂ) x j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  calc ∑ j, ‖(S - 1) x j‖ ^ 2
      ≤ ∑ j, (2 * ‖S x j‖ ^ 2 + 2 * ‖(1 : Matrix ι ι ℂ) x j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 2 * 1 + 2 * 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pb_unitary_row hS x, h2]
    _ = 4 := by norm_num

end Scatter

section Conv

variable {N : ℕ} [NeZero N]

/-- `Σ_x α_x ≤ 4N²` for a unitary matrix on the torus of side `N`. -/
private theorem pb_alphaSum_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) : ∑ x, scatAlpha S x ≤ 4 * (N : ℝ) ^ 2 := by
  calc ∑ x, scatAlpha S x ≤ ∑ _x : Site N, (4 : ℝ) :=
        Finset.sum_le_sum fun x _ => pb_alpha_le hS x
    _ = 4 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- Convolution with `P_{n−1}` preserves nonnegativity. -/
private theorem pb_convPrev_nonneg {u : ℝ × ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (n : ℕ) (x : ℝ × ℝ) :
    0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ k =>
    exact setIntegral_nonneg (pb_box_meas N) fun y _ =>
      mul_nonneg ((pb_kerP N k).2.1 x y).1 (hu y)

/-- Convolution with `P_{n−1}` preserves a pointwise upper bound. -/
private theorem pb_convPrev_le {u : ℝ × ℝ → ℝ} {B : ℝ} (hu : ∀ y, 0 ≤ u y) (hB : ∀ y, u y ≤ B)
    (n : ℕ) (x : ℝ × ℝ) : convPrev N n u x ≤ B := by
  cases n with
  | zero => exact hB x
  | succ k =>
    obtain ⟨-, hb, hint⟩ := pb_kerP N k
    have := pb_box_finite N
    have hi1 : Integrable (fun y => kerP N k x y) (volume.restrict (torusBox N)) :=
      Integrable.of_integral_ne_zero (by rw [hint x]; exact one_ne_zero)
    calc convPrev N (k + 1) u x = ∫ y in torusBox N, kerP N k x y * u y := rfl
      _ ≤ ∫ y in torusBox N, kerP N k x y * B :=
          integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hb x y).1 (hu y))
            (hi1.mul_const B) (ae_of_all _ fun y => mul_le_mul_of_nonneg_left (hB y) (hb x y).1)
      _ = B := by rw [integral_mul_const, hint x, one_mul]

/-- `0 ≤ Z_n ≤ 256 N²` for the sphere variation of a unitary matrix over any row set. -/
private theorem pb_testZ_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) (x : ℝ × ℝ) :
    0 ≤ testZ (scatW S) sel n x ∧ testZ (scatW S) sel n x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hu0 : ∀ y, 0 ≤ ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i := fun y =>
    Finset.sum_nonneg fun i _ => (pb_rowZ_le (S := S) _ y i).1
  refine ⟨pb_convPrev_nonneg hu0 n x, ?_⟩
  have hb : ∀ y, ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 :=
    fun y => by
      calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i
          ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) y) i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => (pb_rowZ_le (S := S) _ y i).1
        _ ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
            Finset.sum_le_sum fun i _ => (pb_rowZ_le (S := S) _ y i).2
        _ ≤ ∑ i, 64 * scatAlpha S i := Finset.sum_le_sum fun i _ => pb_rowEn_le hR hn y i
        _ = 64 * ∑ i, scatAlpha S i := by rw [Finset.mul_sum]
        _ ≤ 64 * (4 * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (pb_alphaSum_le hS) (by norm_num)
        _ = 256 * (N : ℝ) ^ 2 := by ring
  exact pb_convPrev_le hu0 hb n x

end Conv

/-! ### Auxiliary facts on the grid sample and the retained quantities -/

section ClockAux

variable {m n : ℕ}

/-- The seed of node `k` is measurable for the past of every node `j ≥ k`. -/
private theorem pb_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of copy `a` on step `i` is measurable for the past of every node `j > i`. -/
private theorem pb_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (pb_seed_meas (Nat.succ_le_of_lt h)))

/-- Membership of copy `a` in the rung set at node `i` is an event of the past of every node
`j ≥ i`. -/
private theorem pb_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    pb_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift of copy `a` at node `j` is the sum over the earlier steps of the shift drawn at its
closure. -/
private theorem pb_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem pb_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => pb_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (pb_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (pb_coin_meas hij a (measurableSet_singleton true)).inter
    (pb_mem_rung_meas hij.le a).compl

/-- The node times are nondecreasing in the node index. -/
private theorem pb_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The steps of a grid are nonnegative. -/
private theorem pb_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (pb_time_mono g (Nat.le_succ k))

/-- A state function that is jointly measurable in the sample and the shifts for every closed
set is measurable on the grid sample at every node. -/
private theorem pb_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
    [MeasurableSpace β] [MeasurableAdd₂ β]
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have hsum : (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k)) =
      fun ω => ∑ A : Finset (Fin e.m),
        if clockRung ω.2 k = A then G ω.1 A (clockY ω.2 k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω.2 k) fun A => G ω.1 A (clockY ω.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (pb_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (pb_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

end ClockAux

section RetainedAux

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

/-- Convolution with `P_{n−1}` is jointly measurable in a parameter and the point. -/
private theorem pb_conv_meas (n : ℕ) {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun p : X × (ℝ × ℝ) => convPrev N n (u p.1) p.2 := by
  cases n with
  | zero => exact hu
  | succ n =>
    have hF : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n r.1.2 r.2 * u r.1.1 r.2 :=
      ((pb_kerP N n).1.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

omit [NeZero N] in
/-- The weights `W_{ik}` of a family of matrices with measurable entries are measurable. -/
private theorem pb_W_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i k : Site N) :
    Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

/-- The row quantity `Z_i` of the sphere test is jointly measurable in the matrix parameter and
the point. -/
private theorem pb_rowZ_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable fun p : X × (ℝ × ℝ) => rowZ (scatW (S p.1)) (sphereTest N R p.2) i := by
  unfold rowZ
  refine Measurable.div ?_ ?_
  · unfold rowCent
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    exact ((pb_W_meas hS i k).comp measurable_fst).smul
      (((pb_sphereTest_cont N R k).sub (pb_sphereTest_cont N R i)).measurable.comp
        measurable_snd)
  · unfold wAlpha
    exact Finset.measurable_sum _ fun k _ => (pb_W_meas hS i k).comp measurable_fst

omit [NeZero N] in
/-- `∫_{x ∈ box} g(y₀ − x) F(a, x)` is measurable in `(y₀, a)`. -/
private theorem pb_gint_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) {F : X → ℝ × ℝ → ℝ}
    (hF : Measurable fun p : X × (ℝ × ℝ) => F p.1 p.2) :
    Measurable fun q : (ℝ × ℝ) × X => ∫ x in torusBox N, g (q.1 - x) * F q.2 x := by
  have hG : Measurable fun r : ((ℝ × ℝ) × X) × (ℝ × ℝ) => g (r.1.1 - r.2) * F r.1.2 r.2 :=
    (hg.comp (measurable_fst.fst.sub measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox N))).measurable

end RetainedAux



section ExpAux

variable (e : Experiment) {ng : ℕ}

/-- The entries of the aggregate matrix at node `k` are measurable on the grid sample. -/
private theorem pb_nodeS_meas (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ ng => e.nodeS ω k i j :=
  pb_grid_meas e (G := fun w A y => e.state w A y i j) (fun A => e.state_measurable A i j) k

end ExpAux

/-- `g_n` is measurable for every `R`. -/
private theorem pb_stageG_meas (N : ℕ) (R : ℝ) : Measurable (stageG N R) := by
  unfold stageG sphereLam lamRaw
  have := pb_continuous_chordVec N
  refine measurable_const.mul (measurable_const.div ?_)
  have h : Measurable fun x : ℝ × ℝ => ‖chordVec N x - chordVec N 0‖ :=
    (Continuous.measurable (by fun_prop))
  fun_prop

/-- `g_n` is nonnegative for every `R`. -/
private theorem pb_stageG_nonneg (N : ℕ) (R : ℝ) (z : ℝ × ℝ) : 0 ≤ stageG N R z := by
  unfold stageG sphereLam lamRaw
  positivity

/-- `∫_{x ∈ box} g(y − x) = 1` for `R > 0`. -/
private theorem pb_g_mass (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    ∫ x in torusBox N, stageG N R (y - x) = 1 := by
  have h : ∀ x, stageG N R (y - x) = sphereLam N R x y := fun x => by
    rw [← sphereLam_eq_stageG, pb_lam_symm]
  simp only [h]
  exact sphereLam_integral N hR y

/-! ### The sphere variation over a row set -/

section TestZ

variable {N : ℕ} [NeZero N]

/-- `Σ_{i ∈ sel} Z_i` of the sphere test at nonnegative weights from a unitary matrix lies in
`[0, 256 N²]`, for `R_n ≤ N`. -/
private theorem pb_rowZ_sum_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) (y : ℝ × ℝ) :
    0 ≤ ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ∧
      ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨Finset.sum_nonneg fun i _ => (pb_rowZ_le (S := S) _ y i).1, ?_⟩
  calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i
      ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) y) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => (pb_rowZ_le (S := S) _ y i).1
    _ ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
        Finset.sum_le_sum fun i _ => (pb_rowZ_le (S := S) _ y i).2
    _ ≤ ∑ i, 64 * scatAlpha S i := Finset.sum_le_sum fun i _ => pb_rowEn_le hR hn y i
    _ = 64 * ∑ i, scatAlpha S i := by rw [Finset.mul_sum]
    _ ≤ 64 * (4 * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (pb_alphaSum_le hS) (by norm_num)
    _ = 256 * (N : ℝ) ^ 2 := by ring

/-- `y ↦ Σ_{i ∈ sel} Z_i` of the sphere test is measurable at a fixed matrix. -/
private theorem pb_rowZ_sum_meas (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (sel : Finset (Site N)) :
    Measurable fun y : ℝ × ℝ => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N R y) i := by
  have hS : ∀ i k : Site N, Measurable fun _ : Unit => S i k := fun _ _ => measurable_const
  have hc : Measurable fun y : ℝ × ℝ => ((), y) := measurable_const.prodMk measurable_id
  have h : ∀ i ∈ sel, Measurable fun y : ℝ × ℝ => rowZ (scatW S) (sphereTest N R y) i := by
    intro i _
    have h1 := pb_rowZ_meas (N := N) (S := fun _ : Unit => S) hS R i
    have h2 := h1.comp hc
    exact h2
  exact Finset.measurable_sum sel h

/-- `Z_n` over a row set is measurable in the point at a fixed matrix. -/
private theorem pb_testZ_meas_x (S : Matrix (Site N) (Site N) ℂ) (sel : Finset (Site N))
    (n : ℕ) : Measurable fun x : ℝ × ℝ => testZ (scatW S) sel n x := by
  have hc : Measurable fun x : ℝ × ℝ => ((), x) := measurable_const.prodMk measurable_id
  have hu : Measurable fun p : Unit × (ℝ × ℝ) =>
      ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) p.2) i :=
    (pb_rowZ_sum_meas S _ sel).comp measurable_snd
  have h := pb_conv_meas (N := N) (X := Unit) n
    (u := fun _ y => ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i) hu
  have h2 := h.comp hc
  exact h2

/-- `Z_n` over a subset of the rows is at most `Z_n` over all rows, for a unitary matrix and
`R_n ≤ N`. -/
private theorem pb_testZ_mono {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) (x : ℝ × ℝ) :
    testZ (scatW S) sel n x ≤ testZ (scatW S) Finset.univ n x := by
  unfold testZ
  cases n with
  | zero =>
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (pb_rowZ_le (S := S) _ x i).1
  | succ k =>
    obtain ⟨hmk, hb, -⟩ := pb_kerP N k
    have := pb_box_finite N
    have hsub : ∀ y, ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ (k + 1)) y) i ≤
        ∑ i, rowZ (scatW S) (sphereTest N (2 ^ (k + 1)) y) i := fun y =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => (pb_rowZ_le (S := S) _ y i).1
    change ∫ y in torusBox N, kerP N k x y *
        (∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ (k + 1)) y) i) ≤
      ∫ y in torusBox N, kerP N k x y *
        (∑ i, rowZ (scatW S) (sphereTest N (2 ^ (k + 1)) y) i)
    refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hb x y).1
      (pb_rowZ_sum_bounds hS hn sel y).1) ?_
      (ae_of_all _ fun y => mul_le_mul_of_nonneg_left (hsub y) (hb x y).1)
    refine Integrable.of_bound ?_ (sphereC N 1 ^ 2 * 4 * (256 * (N : ℝ) ^ 2))
      (ae_of_all _ fun y => ?_)
    · exact ((hmk.comp (measurable_const.prodMk measurable_id)).mul
        (pb_rowZ_sum_meas S _ Finset.univ)).aestronglyMeasurable
    · have hU := pb_rowZ_sum_bounds hS hn Finset.univ y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb x y).1 hU.1)]
      exact mul_le_mul (hb x y).2 hU.2 hU.1 (le_trans (hb x y).1 (hb x y).2)

end TestZ

/-- `Z_n` over a row set is jointly measurable in the grid sample and the point. -/
private theorem pb_testZ_meas (e : Experiment) {ng : ℕ} (i k : ℕ) (sel : Finset (Site e.N)) :
    Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => testZ (scatW (e.nodeS p.1 i)) sel k p.2 := by
  have hS : ∀ a b, Measurable fun ω : e.GridΩ ng => e.nodeS ω i a b := fun a b =>
    pb_nodeS_meas e i a b
  exact pb_conv_meas k (u := fun ω y => ∑ a ∈ sel, rowZ (scatW (e.nodeS ω i))
    (sphereTest e.N (2 ^ k) y) a)
    (Finset.measurable_sum _ fun a _ => pb_rowZ_meas
      (S := fun ω : e.GridΩ ng => e.nodeS ω i) hS _ a)


/-! ### The retained quantity against the sphere variation over all rows -/

section Pointwise

variable (e : Experiment) {ng : ℕ}

/-- `g(y − ·)` is integrable on the box for `R > 0`. -/
private theorem pb_g_int {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    Integrable (fun x => stageG e.N R (y - x)) (volume.restrict (torusBox e.N)) :=
  Integrable.of_integral_ne_zero (by rw [pb_g_mass e.N hR y]; exact one_ne_zero)

/-- `0 ≤ Z_k ≤ 256 V` over a row set at the node `i`, at nonnegative strengths. -/
private theorem pb_Z_bounds (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N)
    {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (i : ℕ) (sel : Finset (Site e.N)) (x : ℝ × ℝ) :
    0 ≤ testZ (scatW (e.nodeS ω i)) sel k x ∧
      testZ (scatW (e.nodeS ω i)) sel k x ≤ 256 * (e.N : ℝ) ^ 2 :=
  pb_testZ_bounds (e.state_unitary hτ0 hτ1 hω (clockRung ω.2 i) (clockY ω.2 i)).1 hk sel x

/-- `x ↦ g(y − x) Z_k(x)` is integrable on the box. -/
private theorem pb_gZ_integrable (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {R : ℝ} (hR : 0 < R) {k : ℕ}
    (hk : (2 : ℝ) ^ k ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (i : ℕ) (y : ℝ × ℝ) :
    Integrable (fun x => stageG e.N R (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x)
      (volume.restrict (torusBox e.N)) := by
  have hgi := pb_g_int e hR y
  have hgm : Measurable fun x : ℝ × ℝ => stageG e.N R (y - x) :=
    (pb_stageG_meas _ _).comp (measurable_const.sub measurable_id)
  have hZm := pb_testZ_meas_x (e.nodeS ω i) Finset.univ k
  refine Integrable.mono' (hgi.mul_const (256 * (e.N : ℝ) ^ 2)) (hgm.mul hZm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hZ := pb_Z_bounds e hτ0 hτ1 hk hω i Finset.univ x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pb_stageG_nonneg _ _ _) hZ.1)]
  exact mul_le_mul_of_nonneg_left hZ.2 (pb_stageG_nonneg _ _ _)

/-- `0 ≤ (g ∗ Z_k)(y) ≤ 256 V` at nonnegative strengths. -/
private theorem pb_gZ_bounds (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {R : ℝ} (hR : 0 < R) {k : ℕ}
    (hk : (2 : ℝ) ^ k ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ ω.1.2 x) (i : ℕ) (y : ℝ × ℝ) :
    0 ≤ ∫ x in torusBox e.N, stageG e.N R (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x ∧
      ∫ x in torusBox e.N, stageG e.N R (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x ≤ 256 * (e.N : ℝ) ^ 2 := by
  have hbox := pb_box_finite e.N
  have hgi := pb_g_int e hR y
  refine ⟨setIntegral_nonneg (pb_box_meas e.N) fun x _ => mul_nonneg (pb_stageG_nonneg _ _ _)
    (pb_Z_bounds e hτ0 hτ1 hk hω i _ x).1, ?_⟩
  calc ∫ x in torusBox e.N, stageG e.N R (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x
      ≤ ∫ x in torusBox e.N, stageG e.N R (y - x) * (256 * (e.N : ℝ) ^ 2) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun x => mul_nonneg (pb_stageG_nonneg _ _ _)
            (pb_Z_bounds e hτ0 hτ1 hk hω i _ x).1)
          (hgi.mul_const _)
          (ae_of_all _ fun x => mul_le_mul_of_nonneg_left
            (pb_Z_bounds e hτ0 hτ1 hk hω i _ x).2 (pb_stageG_nonneg _ _ _))
    _ = 256 * (e.N : ℝ) ^ 2 := by rw [integral_mul_const, pb_g_mass e.N hR y, one_mul]

/-- `A_k(s_{j}, y) ≤ Σ_{i<j} h_i (g ∗ Z_k(s_i))(y)` at nonnegative strengths: the retained rows
are among all rows. -/
private theorem pb_A_le (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (gr : GridNodes ng) {Bs G₀ : ℝ}
    (hBs : 0 < Bs) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N) {ω : e.GridΩ ng}
    (hω : ∀ x, 0 ≤ ω.1.2 x) (jt : ℕ) (y : ℝ × ℝ) :
    e.retainA gr Bs G₀ k ω jt y ≤ ∑ i ∈ Finset.range jt, clockStep gr i *
      ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x := by
  have hR : 0 < Bs ^ G₀ * 2 ^ k := mul_pos (Real.rpow_pos_of_pos hBs G₀) (by positivity)
  have hint := fun i => pb_gZ_integrable e hτ0 hτ1 hR hk hω i y
  have hsum : Integrable (fun x => stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
      ∑ i ∈ Finset.range jt, clockStep gr i *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) (volume.restrict (torusBox e.N)) := by
    have : (fun x => stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        ∑ i ∈ Finset.range jt, clockStep gr i *
          testZ (scatW (e.nodeS ω i)) Finset.univ k x) = fun x =>
        ∑ i ∈ Finset.range jt, clockStep gr i * (stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
          testZ (scatW (e.nodeS ω i)) Finset.univ k x) := by
      funext x
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact integrable_finsetSum _ fun i _ => (hint i).const_mul _
  unfold Experiment.retainA Experiment.retainJ
  calc ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        ∑ i ∈ Finset.range jt, clockStep gr i * e.retainF Bs k (e.nodeS ω i) x
      ≤ ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        ∑ i ∈ Finset.range jt, clockStep gr i *
          testZ (scatW (e.nodeS ω i)) Finset.univ k x := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun x => mul_nonneg (pb_stageG_nonneg _ _ _)
            (Finset.sum_nonneg fun i _ => mul_nonneg (pb_step_nonneg gr i)
              (pb_Z_bounds e hτ0 hτ1 hk hω i _ x).1)) hsum
          (ae_of_all _ fun x => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (pb_testZ_mono (e.state_unitary hτ0 hτ1 hω (clockRung ω.2 i)
                (clockY ω.2 i)).1 hk _ x) (pb_step_nonneg gr i)) (pb_stageG_nonneg _ _ _))
    _ = ∑ i ∈ Finset.range jt, clockStep gr i * ∫ x in torusBox e.N,
        stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) * testZ (scatW (e.nodeS ω i)) Finset.univ k x := by
        have : (fun x => stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
            ∑ i ∈ Finset.range jt, clockStep gr i *
              testZ (scatW (e.nodeS ω i)) Finset.univ k x) = fun x =>
            ∑ i ∈ Finset.range jt, clockStep gr i * (stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
              testZ (scatW (e.nodeS ω i)) Finset.univ k x) := by
          funext x
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, integral_finsetSum _ fun i _ => (hint i).const_mul _]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

end Pointwise


/-! ### Centre averages over the grid sample -/

section CAvg

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The grid law of a law of mass at most one is finite. -/
private theorem pb_gridLaw_fin (hmass : e.law Set.univ ≤ 1) :
    IsFiniteMeasure (e.gridLaw hν gr) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl]
  infer_instance

/-- The strengths of an exposed sample are nonnegative almost surely on the grid sample. -/
private theorem pb_good_ae (hmass : e.law Set.univ ≤ 1) :
    ∀ᵐ ω ∂(e.gridLaw hν gr), ∀ x, 0 ≤ ω.1.2 x := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have hgl : e.gridLaw hν gr =
      e.law.prod (clockMeasure (ι := Fin 1) gr fun _ : Fin e.m => e.shift) := rfl
  rw [hgl]
  have hnn : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := (e.law_marks).mono fun w hw x => by
    rcases hw x with h | h <;> rw [h]
    exact (Real.exp_pos _).le
  exact Measure.quasiMeasurePreserving_fst.ae hnn

/-- Almost surely on the product of the box and the grid sample, the strengths are
nonnegative. -/
private theorem pb_good_ae_prod (hmass : e.law Set.univ ≤ 1) :
    ∀ᵐ z ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)), ∀ x, 0 ≤ z.2.1.2 x := by
  have := pb_gridLaw_fin e hν gr hmass
  exact Measure.quasiMeasurePreserving_snd.ae (pb_good_ae e hν gr hmass)

/-- The centre average is the integral over the product of the box and the grid sample, for an
integrable selected integrand. -/
private theorem pb_cAvg_prod (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (H : ℝ × ℝ → e.GridΩ ng → ℝ)
    (hint : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator (H z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ * ∫ z, (𝒜 z.1).indicator (H z.1) z.2
      ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have := pb_gridLaw_fin e hν gr hmass
  have hsf : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  unfold Experiment.cAvg
  rw [integral_prod _ hint]

/-- A bounded jointly measurable function on a jointly measurable selected set is integrable on
the product of the box and the grid sample. -/
private theorem pb_ind_integrable (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {H : ℝ × ℝ → e.GridΩ ng → ℝ} (hH : Measurable fun z : (ℝ × ℝ) × e.GridΩ ng => H z.1 z.2)
    {B : ℝ} (hB : ∀ᵐ z ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)),
      |H z.1 z.2| ≤ B) :
    Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator (H z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
  have := pb_gridLaw_fin e hν gr hmass
  have := pb_box_finite e.N
  have hind : (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator (H z.1) z.2) =
      {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator fun z => H z.1 z.2 := by
    funext z
    by_cases h : z.2 ∈ 𝒜 z.1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem
        (show z ∈ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
        (show z ∉ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from h)]
  rw [hind]
  refine Integrable.of_bound (hH.indicator h𝒜).aestronglyMeasurable B ?_
  filter_upwards [hB] with z hz
  rw [Real.norm_eq_abs]
  by_cases hzS : z ∈ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}
  · rw [Set.indicator_of_mem hzS]
    exact hz
  · rw [Set.indicator_of_notMem hzS, abs_zero]
    exact (abs_nonneg _).trans hz

/-- The selected centre average of `A_k(s_{jt})` is at most the selected time integral of the
sphere variation over all rows smoothed by `g`. -/
private theorem pb_cAvg_le_cInt (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {Bs G₀ : ℝ} (hBs : 0 < Bs) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N)
    {g : ℝ × ℝ → ℝ} (hg : g = stageG e.N (Bs ^ G₀ * 2 ^ k)) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt : ℕ) :
    e.cAvg hν gr 𝒜 (fun y ω => e.retainA gr Bs G₀ k ω jt y) ≤
      e.cInt hν gr 𝒜 (fun i y ω => ∫ x in torusBox e.N, g (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) jt := by
  subst hg
  have hfin := pb_gridLaw_fin e hν gr hmass
  have hbox := pb_box_finite e.N
  have hR : 0 < Bs ^ G₀ * 2 ^ k := mul_pos (Real.rpow_pos_of_pos hBs G₀) (by positivity)
  have hgood := pb_good_ae_prod e hν gr hmass
  have hA : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator
      (fun ω => e.retainA gr Bs G₀ k ω jt z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    refine pb_ind_integrable e hν gr hmass 𝒜 h𝒜
      (H := fun y ω => e.retainA gr Bs G₀ k ω jt y)
      (Experiment.retainA_measurable e gr Bs G₀ k jt)
      (B := 256 * (e.N : ℝ) ^ 2 * clockTime gr jt) ?_
    filter_upwards [hgood] with z hz
    obtain ⟨h1, h2, -⟩ := Experiment.retainA_bounds e hτ0 hτ1 gr hBs G₀ hk hz jt z.1
    rw [abs_of_nonneg h1]
    exact h2
  have hZ : ∀ i : ℕ, Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng => (𝒜 z.1).indicator
      (fun ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (z.1 - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    intro i
    refine pb_ind_integrable e hν gr hmass 𝒜 h𝒜
      (H := fun y ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) ?_ (B := 256 * (e.N : ℝ) ^ 2) ?_
    · exact pb_gint_meas (pb_stageG_meas e.N _)
        (F := fun ω x => testZ (scatW (e.nodeS ω i)) Finset.univ k x)
        (pb_testZ_meas e i k Finset.univ)
    · filter_upwards [hgood] with z hz
      have := pb_gZ_bounds e hτ0 hτ1 hR hk hz i z.1
      rw [abs_of_nonneg this.1]
      exact this.2
  rw [pb_cAvg_prod e hν gr hmass 𝒜 _ hA]
  unfold Experiment.cInt
  have hcongr : ∀ i ∈ Finset.range jt, clockStep gr i * e.cAvg hν gr 𝒜
      (fun y ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (y - x) *
        testZ (scatW (e.nodeS ω i)) Finset.univ k x) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ z, clockStep gr i * (𝒜 z.1).indicator
        (fun ω => ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ k) (z.1 - x) *
          testZ (scatW (e.nodeS ω i)) Finset.univ k x) z.2
        ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    intro i _
    rw [pb_cAvg_prod e hν gr hmass 𝒜 _ (hZ i), integral_const_mul]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => (hZ i).const_mul (clockStep gr i)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ fun i _ => (hZ i).const_mul _) ?_
  · filter_upwards [hgood] with z hz
    by_cases hm : z.2 ∈ 𝒜 z.1
    · rw [Pi.zero_apply, Set.indicator_of_mem hm]
      exact (Experiment.retainA_bounds e hτ0 hτ1 gr hBs G₀ hk hz jt z.1).1
    · rw [Pi.zero_apply, Set.indicator_of_notMem hm]
  · filter_upwards [hgood] with z hz
    by_cases hm : z.2 ∈ 𝒜 z.1
    · simp only [Set.indicator_of_mem hm]
      exact pb_A_le e hτ0 hτ1 gr hBs hk hz jt z.1
    · simp only [Set.indicator_of_notMem hm, mul_zero, Finset.sum_const_zero, le_refl]

/-- The selected set `{A_k(s_{jt}, y) > H}` is jointly measurable in the centre and the sample. -/
private theorem pb_sel_meas (gr : GridNodes ng) (Bs G₀ : ℝ) (k jt : ℕ) (H : ℝ) :
    MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ {ω | H < e.retainA gr Bs G₀ k ω jt p.1}} :=
  measurableSet_lt measurable_const (Experiment.retainA_measurable e gr Bs G₀ k jt)

/-- A centre average of a nonnegative integrand is nonnegative. -/
private theorem pb_cAvg_nonneg (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {H : ℝ × ℝ → e.GridΩ ng → ℝ}
    (hH : ∀ y ω, 0 ≤ H y ω) : 0 ≤ e.cAvg hν gr 𝒜 H :=
  mul_nonneg (by positivity) (setIntegral_nonneg (pb_box_meas e.N) fun y _ =>
    integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ => hH y ω) ω)

/-- `⟨1_𝒜 g ∗ Q_n(s_{jt})⟩ ≥ 0` for a nonnegative `g`. -/
private theorem pb_cAvg_Q_nonneg (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) {g : ℝ × ℝ → ℝ}
    (hg : ∀ z, 0 ≤ g z) (n jt : ℕ) :
    0 ≤ e.cAvg hν gr 𝒜 fun y ω => ∫ x in torusBox e.N, g (y - x) *
      testQ (scatW (e.nodeS ω jt)) n x := by
  refine pb_cAvg_nonneg e hν gr 𝒜 fun y ω => setIntegral_nonneg (pb_box_meas e.N)
    fun x _ => mul_nonneg (hg _) ?_
  exact pb_convPrev_nonneg (fun y => Finset.sum_nonneg fun i _ =>
    pb_rowEn_nonneg (fun j k => sq_nonneg _) _ i) n x

/-- `⟨(A_k(s_{jt}) − H)_+⟩ = ⟨1_𝒜 A_k(s_{jt})⟩ − H p_𝒜` for the events `𝒜_y = {A_k > H}`. -/
private theorem pb_excess_eq (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {Bs G₀ : ℝ} (hBs : 0 < Bs) {k : ℕ} (hk : (2 : ℝ) ^ k ≤ e.N) (jt : ℕ) (H : ℝ) :
    e.retainExcess hν gr Bs G₀ k jt H =
      e.cAvg hν gr (fun y => {ω | H < e.retainA gr Bs G₀ k ω jt y})
          (fun y ω => e.retainA gr Bs G₀ k ω jt y) -
        H * e.cAvg hν gr (fun y => {ω | H < e.retainA gr Bs G₀ k ω jt y}) (fun _ _ => 1) := by
  have hfin := pb_gridLaw_fin e hν gr hmass
  have hbox := pb_box_finite e.N
  have hgood := pb_good_ae_prod e hν gr hmass
  have h𝒜 := pb_sel_meas e gr Bs G₀ k jt H
  have hA : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng =>
      ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
        (fun ω => e.retainA gr Bs G₀ k ω jt z.1) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    refine pb_ind_integrable e hν gr hmass (fun y => {ω | H < e.retainA gr Bs G₀ k ω jt y}) h𝒜
      (H := fun y ω => e.retainA gr Bs G₀ k ω jt y)
      (Experiment.retainA_measurable e gr Bs G₀ k jt)
      (B := 256 * (e.N : ℝ) ^ 2 * clockTime gr jt) ?_
    filter_upwards [hgood] with z hz
    obtain ⟨h1, h2, -⟩ := Experiment.retainA_bounds e hτ0 hτ1 gr hBs G₀ hk hz jt z.1
    rw [abs_of_nonneg h1]
    exact h2
  have h1 : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng =>
      ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
        (fun _ => (1 : ℝ)) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) :=
    pb_ind_integrable e hν gr hmass (fun y => {ω | H < e.retainA gr Bs G₀ k ω jt y}) h𝒜
      (H := fun _ _ => (1 : ℝ)) measurable_const (B := 1) (ae_of_all _ fun z => by simp)
  have key : ∀ y ω, (Set.univ : Set (e.GridΩ ng)).indicator
      (fun ω => max 0 (e.retainA gr Bs G₀ k ω jt y - H)) ω =
      ({ω | H < e.retainA gr Bs G₀ k ω jt y} : Set (e.GridΩ ng)).indicator
        (fun ω => e.retainA gr Bs G₀ k ω jt y - H) ω := by
    intro y ω
    by_cases h : H < e.retainA gr Bs G₀ k ω jt y
    · rw [Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem
        (show ω ∈ {ω | H < e.retainA gr Bs G₀ k ω jt y} from h), max_eq_right (by linarith)]
    · rw [Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_notMem
        (show ω ∉ {ω | H < e.retainA gr Bs G₀ k ω jt y} from h),
        max_eq_left (by linarith [not_lt.1 h])]
  have e1 : e.retainExcess hν gr Bs G₀ k jt H =
      e.cAvg hν gr (fun y => {ω | H < e.retainA gr Bs G₀ k ω jt y})
        (fun y ω => e.retainA gr Bs G₀ k ω jt y - H) := by
    unfold Experiment.retainExcess Experiment.cAvg
    simp only [key]
  have hpt : ∀ z : (ℝ × ℝ) × e.GridΩ ng,
      ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
          (fun ω => e.retainA gr Bs G₀ k ω jt z.1 - H) z.2 =
        ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
          (fun ω => e.retainA gr Bs G₀ k ω jt z.1) z.2 -
        H * ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
          (fun _ => (1 : ℝ)) z.2 := by
    intro z
    by_cases hm : z.2 ∈ ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      ring
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
      ring
  have hAH : Integrable (fun z : (ℝ × ℝ) × e.GridΩ ng =>
      ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
        (fun ω => e.retainA gr Bs G₀ k ω jt z.1 - H) z.2)
      ((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    have := hA.sub (h1.const_mul H)
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    exact (hpt z).symm
  rw [e1, pb_cAvg_prod e hν gr hmass _ _ hAH, pb_cAvg_prod e hν gr hmass _ _ hA,
    pb_cAvg_prod e hν gr hmass _ _ h1]
  have : ∫ z, ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
        (fun ω => e.retainA gr Bs G₀ k ω jt z.1 - H) z.2
          ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) =
      (∫ z, ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
        (fun ω => e.retainA gr Bs G₀ k ω jt z.1) z.2
          ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr))) -
      H * ∫ z, ({ω | H < e.retainA gr Bs G₀ k ω jt z.1} : Set (e.GridΩ ng)).indicator
        (fun _ => (1 : ℝ)) z.2 ∂((volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)) := by
    rw [← integral_const_mul, ← integral_sub hA (h1.const_mul H)]
    exact integral_congr_ae (ae_of_all _ hpt)
  rw [this]
  ring

end CAvg


/-! ### The energy at time zero and its supremum -/

section Energy

/-- The product of `m` Dirac masses at `0` is the Dirac mass at the zero vector. -/
private theorem pb_pi_dirac (m : ℕ) :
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

/-- At time zero the mixture over the clock is the state with no closed copy and no shift. -/
private theorem pb_clockMix_zero (m : ℕ) (ν : Fin m → Measure ℝ)
    (F : Finset (Fin m) → (Fin m → ℝ) → ℝ) : clockMix ν F 0 = F ∅ 0 := by
  unfold clockMix
  rw [Finset.sum_eq_single (∅ : Finset (Fin m))]
  · have hw : clockWeight m 0 ∅ = 1 := by simp [clockWeight]
    have hl : stateLaw ν ∅ = Measure.dirac (fun _ : Fin m => (0 : ℝ)) := by
      unfold stateLaw
      simp only [Finset.notMem_empty, ite_false]
      exact pb_pi_dirac m
    rw [hw, hl, one_mul, integral_dirac]
    rfl
  · intro A _ hA
    have hc : A.card ≠ 0 := Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hA)
    have : clockWeight m 0 A = 0 := by simp [clockWeight, zero_pow hc]
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- With no closed copy and no shift the aggregate state is `S(0)`. -/
private theorem pb_state_empty (e : Experiment) (hncp : 0 < e.ncp) (w : e.Sample) :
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

/-- `f̄(0) = V⁻¹ E d(S(0))`. -/
private theorem pb_energy_zero (e : Experiment) (hncp : 0 < e.ncp) :
    e.energy 0 = ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, transEnergy (e.initial w) ∂e.law := by
  unfold Experiment.energy Experiment.mean
  simp only [pb_clockMix_zero, pb_state_empty e hncp]

/-- `𝔣 ≤ 2F` when `f̄(0) ≤ F`, `F ≥ 0`, and `4 ε T ≤ log 2`: the drift of (41.9). -/
private theorem pb_fsup_le {e : Experiment} (he : IsShiftCutoff e.χ) (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {κc q ε T : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (hinc : IncidentHyp e κc q ε T) {F : ℝ} (hF : 0 ≤ F) (h0 : e.energy 0 ≤ F)
    (hexp : 4 * ε * T ≤ Real.log 2) : e.fsup T ≤ 2 * F := by
  unfold Experiment.fsup
  refine csSup_le ⟨e.energy 0, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
  rintro b ⟨s, hs, rfl⟩
  have hg := energy_growth e he hncp hτ0 hτ1 hε hinc s hs
  have h2 : Real.exp (4 * ε * s) ≤ 2 := by
    calc Real.exp (4 * ε * s) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans hexp)
      _ = 2 := Real.exp_log (by norm_num)
  refine hg.trans ?_
  rcases le_total 0 (e.energy 0) with h | h
  · nlinarith [Real.exp_pos (4 * ε * s)]
  · nlinarith [Real.exp_pos (4 * ε * s)]

end Energy


/-! ### The scale rows for large `K` -/

section Scales

/-- `ℬ^s = exp ((log K)^4 s)`. -/
private theorem pb_boxScale_rpow (K s : ℝ) : boxScale K ^ s = Real.exp (Real.log K ^ 4 * s) := by
  unfold boxScale
  rw [← Real.exp_mul]

/-- `c K² ≤ 𝓑` for large `K`. -/
private theorem pb_poly_le (c : ℝ) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → c * K ^ 2 ≤ boxScale K := by
  refine ⟨Real.exp (max 2 (|c| + 2)), ?_, fun K hK => ?_⟩
  · exact Real.one_le_exp ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hK0 : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have ht : max 2 (|c| + 2) ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 hK
  have ht2 : 2 ≤ Real.log K := (le_max_left _ _).trans ht
  have htc : |c| + 2 ≤ Real.log K := (le_max_right _ _).trans ht
  have hK2 : K ^ 2 = Real.exp (2 * Real.log K) := by
    rw [show (2 : ℝ) * Real.log K = ((2 : ℕ) : ℝ) * Real.log K by norm_num,
      Real.exp_natCast_mul, Real.exp_log hK0]
  have hc : |c| ≤ Real.exp |c| := by linarith [Real.add_one_le_exp |c|]
  have h4 : |c| + 2 * Real.log K ≤ Real.log K ^ 4 := by
    nlinarith [sq_nonneg (Real.log K), sq_nonneg (Real.log K - 2),
      mul_nonneg (sub_nonneg.2 ht2) (sq_nonneg (Real.log K))]
  calc c * K ^ 2 ≤ |c| * K ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg K)
    _ ≤ Real.exp |c| * Real.exp (2 * Real.log K) := by
        rw [← hK2]
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg K)
    _ = Real.exp (|c| + 2 * Real.log K) := (Real.exp_add _ _).symm
    _ ≤ boxScale K := Real.exp_le_exp.2 h4

/-- The error terms of (42.20) at `L = 𝓑^{G₀} 2^k`, `T = C_T K` and `𝔣 ≤ 2C_in K`, are at most
`2 𝓑^{−10}` for large `K`, when `ε ≤ 𝓑^{−11}` and the box term is at most `𝓑^{−10}`. -/
private theorem pb_error_small {C Cin CT G₀ : ℝ} (hC : 0 < C) (hCin : 0 < Cin) (hCT : 1 ≤ CT)
    (hG₀ : 500 ≤ G₀) :
    ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ K : ℝ, K₁ ≤ K → ∀ ε δ : ℝ, 0 ≤ ε → ε ≤ boxScale K ^ (-(11 : ℝ)) →
      C * δ ≤ boxScale K ^ (-(10 : ℝ)) →
      C * δ + C * (ε + Real.exp (-(CT * K))) * (CT * K) * (2 * Cin * K) +
        C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) *
          (2 * Cin * K)) ≤ 2 * boxScale K ^ (-(10 : ℝ)) := by
  have hCT0 : 0 < CT := by linarith
  have ha0 : 0 < 2 * Cin * CT := by positivity
  obtain ⟨Ka, hKa1, hKa⟩ := pb_poly_le (4 * C * (2 * Cin * CT))
  obtain ⟨Kc, hKc1, hKc⟩ := pb_poly_le (4 * C * (1 + G₀) * (1 + 2 * Cin * CT))
  obtain ⟨Kb, hKb⟩ := stage_scales_eventually CT G₀ (4 * C * Cin) hCT0
  refine ⟨max (max Ka Kb) Kc, hKa1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun K hK ε δ hε0 hε hδ => ?_⟩
  have hKa' := hKa K ((le_max_left _ _).trans ((le_max_left _ _).trans hK))
  have hKb' := (hKb K ((le_max_right _ _).trans ((le_max_left _ _).trans hK))).2.2.2
  have hKc' := hKc K ((le_max_right _ _).trans hK)
  have hK1 : 1 ≤ K := hKa1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hK))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
  have hK0 : 0 < K := by linarith
  have hh0 : 0 ≤ Real.log K ^ 4 := by positivity
  set h := Real.log K ^ 4 with hh
  have hB : boxScale K = Real.exp h := rfl
  rw [hB] at hKa' hKc'
  have hG0 : 0 ≤ G₀ := by linarith
  -- the three terms
  have hP2a : C * ε * (2 * Cin * CT * K ^ 2) ≤ boxScale K ^ (-(10 : ℝ)) / 4 := by
    have h1 : C * ε * (2 * Cin * CT * K ^ 2) ≤
        C * Real.exp (h * (-11)) * (2 * Cin * CT * K ^ 2) := by
      have := hε
      rw [pb_boxScale_rpow] at this
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC.le) (by positivity)
    have h2 : C * (2 * Cin * CT * K ^ 2) ≤ Real.exp h / 4 := by nlinarith [hKa']
    have h3 : Real.exp (h * (-10)) = Real.exp (h * (-11)) * Real.exp h := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc C * ε * (2 * Cin * CT * K ^ 2)
        ≤ C * Real.exp (h * (-11)) * (2 * Cin * CT * K ^ 2) := h1
      _ = Real.exp (h * (-11)) * (C * (2 * Cin * CT * K ^ 2)) := by ring
      _ ≤ Real.exp (h * (-11)) * (Real.exp h / 4) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (h * (-10)) / 4 := by rw [h3]; ring
      _ = boxScale K ^ (-(10 : ℝ)) / 4 := by rw [pb_boxScale_rpow]
  have hP2b : C * Real.exp (-(CT * K)) * (2 * Cin * CT * K ^ 2) ≤
      boxScale K ^ (-(10 : ℝ)) / 4 := by
    have : C * Real.exp (-(CT * K)) * (2 * Cin * CT * K ^ 2) =
        (2 * (4 * C * Cin) * (CT * K) * K * Real.exp (-(CT * K))) / 4 := by ring
    rw [this]
    linarith
  have hP3 : C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) *
      (2 * Cin * K)) ≤ boxScale K ^ (-(10 : ℝ)) / 2 := by
    have hlog : Real.log (boxScale K ^ G₀) = h * G₀ := by
      rw [pb_boxScale_rpow, Real.log_exp]
    have hinv : (boxScale K ^ G₀)⁻¹ = Real.exp (-(h * G₀)) := by
      rw [pb_boxScale_rpow, Real.exp_neg]
    have hhG : 0 ≤ h * G₀ := mul_nonneg hh0 hG0
    have hy0 : 0 ≤ (1 + h * G₀) * (2 * Cin * CT * K ^ 2) := by positivity
    have hsq : Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) * (2 * Cin * K)) ≤
        1 + (1 + h * G₀) * (2 * Cin * CT * K ^ 2) := by
      rw [hlog, show (1 + h * G₀) * (CT * K) * (2 * Cin * K) =
        (1 + h * G₀) * (2 * Cin * CT * K ^ 2) by ring]
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have hexp1 : 1 + h * G₀ ≤ (1 + G₀) * Real.exp h := by
      have := Real.add_one_le_exp h
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + G₀)]
    have hE1 : 1 ≤ Real.exp h := Real.one_le_exp hh0
    have hbig : C * (1 + (1 + h * G₀) * (2 * Cin * CT * K ^ 2)) ≤ Real.exp (h * (G₀ - 10)) / 2 := by
      have hA : 2 * C ≤ Real.exp h / 2 := by
        have : 4 * C ≤ 4 * C * (1 + G₀) * (1 + 2 * Cin * CT) * K ^ 2 := by
          have h1 : 1 ≤ (1 + G₀) * (1 + 2 * Cin * CT) * K ^ 2 := by
            have h3 : 1 ≤ 1 + G₀ := by linarith
            have h4 : 1 ≤ 1 + 2 * Cin * CT := by linarith
            exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) hK2
          nlinarith
        linarith
      have hB2 : 2 * C * ((1 + G₀) * (2 * Cin * CT * K ^ 2)) ≤ Real.exp h / 2 := by
        nlinarith [mul_nonneg hC.le (mul_nonneg hG0 ha0.le), mul_nonneg hC.le ha0.le,
          mul_nonneg (mul_nonneg hC.le ha0.le) (sq_nonneg K),
          mul_nonneg (mul_nonneg hC.le (mul_nonneg hG0 ha0.le)) (sq_nonneg K)]
      have hy : (1 + h * G₀) * (2 * Cin * CT * K ^ 2) ≤
          (1 + G₀) * Real.exp h * (2 * Cin * CT * K ^ 2) :=
        mul_le_mul_of_nonneg_right hexp1 (by positivity)
      have hE2 : Real.exp h ≤ Real.exp h ^ 2 := by nlinarith
      have hexp2 : Real.exp h ^ 2 ≤ Real.exp (h * (G₀ - 10)) := by
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.2 (by push_cast; nlinarith)
      have hcore : 2 * C * (1 + (1 + h * G₀) * (2 * Cin * CT * K ^ 2)) ≤ Real.exp h ^ 2 := by
        have : 2 * C * (1 + (1 + h * G₀) * (2 * Cin * CT * K ^ 2)) ≤
            2 * C + Real.exp h * (2 * C * ((1 + G₀) * (2 * Cin * CT * K ^ 2))) := by
          nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 * C)]
        nlinarith [mul_le_mul_of_nonneg_left hB2 (Real.exp_pos h).le]
      linarith
    calc C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) *
          (2 * Cin * K))
        ≤ C * Real.exp (-(h * G₀)) * (1 + (1 + h * G₀) * (2 * Cin * CT * K ^ 2)) := by
          rw [hinv]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Real.exp (-(h * G₀)) * (C * (1 + (1 + h * G₀) * (2 * Cin * CT * K ^ 2))) := by ring
      _ ≤ Real.exp (-(h * G₀)) * (Real.exp (h * (G₀ - 10)) / 2) :=
          mul_le_mul_of_nonneg_left hbig (Real.exp_pos _).le
      _ = Real.exp (h * (-10)) / 2 := by
          rw [mul_div_assoc', ← Real.exp_add]
          congr 2
          ring
      _ = boxScale K ^ (-(10 : ℝ)) / 2 := by rw [pb_boxScale_rpow]
  have hsplit : C * (ε + Real.exp (-(CT * K))) * (CT * K) * (2 * Cin * K) =
      C * ε * (2 * Cin * CT * K ^ 2) + C * Real.exp (-(CT * K)) * (2 * Cin * CT * K ^ 2) := by
    ring
  rw [hsplit]
  linarith

/-- `G₀ (log K)^4 ≤ 400 K` for large `K`. -/
private theorem pb_log_pow_le (G₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → G₀ * Real.log K ^ 4 ≤ 400 * K := by
  have hev : ∀ᶠ K : ℝ in atTop, Real.log K ^ 4 ≤ 400 / (|G₀| + 1) * K := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound (c := 400 / (|G₀| + 1))
      (by positivity)
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with K hK hK0
    have := (Real.le_norm_self (Real.log K ^ 4)).trans hK
    simpa [abs_of_pos hK0] using this
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hev
  refine ⟨max K₁ 1, fun K hK => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hK)
  have h1 := hK₁ K ((le_max_left _ _).trans hK)
  have hG : |G₀| / (|G₀| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc G₀ * Real.log K ^ 4 ≤ |G₀| * Real.log K ^ 4 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |G₀| * (400 / (|G₀| + 1) * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (|G₀| / (|G₀| + 1)) * (400 * K) := by ring
    _ ≤ 1 * (400 * K) := mul_le_mul_of_nonneg_right hG (by positivity)
    _ = 400 * K := one_mul _

/-- `2^k ≤ e^{T/3}` for every `k ≤ n_top`. -/
private theorem pb_two_pow_le {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : k ≤ topIndex T) :
    (2 : ℝ) ^ k ≤ Real.exp (T / 3) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (k : ℝ) ≤ T / (3 * Real.log 2) :=
    (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
  have h2 : (k : ℝ) * Real.log 2 ≤ T / 3 := by
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (T / 3) := Real.exp_le_exp.2 h2

/-- The numerical rows used at every scale, for large `K`: `2 < C_T K`, `l₀ ≤ 2^{n_in}`,
`4 ε T ≤ log 2` for `ε ≤ 𝓑^{−11}`, and `𝓑^{G₀} 2^k ≤ e^{(400 + 100C_T) K}` for `k ≤ n_top`. -/
private theorem pb_scale_facts {CT : ℝ} (G₀ : ℝ) (hCT : 1 ≤ CT) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → 2 < CT * K ∧
      Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤ (2 : ℝ) ^ startIndex K ∧
      (∀ ε : ℝ, ε ≤ boxScale K ^ (-(11 : ℝ)) → 4 * ε * (CT * K) ≤ Real.log 2) ∧
      ∀ k : ℕ, k ≤ topIndex (CT * K) →
        boxScale K ^ G₀ * 2 ^ k ≤ Real.exp ((400 + 100 * CT) * K) := by
  have hCT0 : 0 < CT := by linarith
  obtain ⟨Ks, hKs⟩ := stage_scales_eventually CT G₀ 0 hCT0
  obtain ⟨Kp, hKp1, hKp⟩ := pb_poly_le (8 * CT)
  obtain ⟨Kl, hKl⟩ := pb_log_pow_le G₀
  refine ⟨max (max Ks Kp) Kl, hKp1.trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun K hK => ?_⟩
  have hKs' := hKs K ((le_max_left _ _).trans ((le_max_left _ _).trans hK))
  have hKp' := hKp K ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
  have hKl' := hKl K ((le_max_right _ _).trans hK)
  have hK1 : 1 ≤ K := hKp1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
  have hK0 : 0 < K := by linarith
  have hl2 := Real.log_two_gt_d9
  refine ⟨?_, hKs'.1, ?_, ?_⟩
  · have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := hKs'.2.2.1
    linarith
  · intro ε hε
    have hh0 : 0 ≤ Real.log K ^ 4 := by positivity
    have hε' : ε ≤ Real.exp (-(Real.log K ^ 4)) := by
      refine hε.trans ?_
      rw [pb_boxScale_rpow]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h1 : 8 * CT * K ≤ Real.exp (Real.log K ^ 4) := by
      refine le_trans ?_ hKp'
      nlinarith [mul_pos hCT0 hK0, sq_nonneg K]
    have h2 : Real.exp (-(Real.log K ^ 4)) * Real.exp (Real.log K ^ 4) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 4 * ε * (CT * K) ≤ 4 * Real.exp (-(Real.log K ^ 4)) * (CT * K) := by
      have : 0 ≤ CT * K := by positivity
      nlinarith
    have h4 : 4 * Real.exp (-(Real.log K ^ 4)) * (CT * K) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(Real.log K ^ 4))).le
      nlinarith
    linarith
  · intro k hk
    have hT : 0 ≤ CT * K := by positivity
    have h2 := pb_two_pow_le hT hk
    have h3 : boxScale K ^ G₀ = Real.exp (Real.log K ^ 4 * G₀) := pb_boxScale_rpow K G₀
    calc boxScale K ^ G₀ * 2 ^ k ≤ Real.exp (Real.log K ^ 4 * G₀) * Real.exp (CT * K / 3) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (Real.log K ^ 4 * G₀ + CT * K / 3) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((400 + 100 * CT) * K) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_pos hCT0 hK0]

end Scales


/-! ### The pad bound for one experiment -/

/-- (45.8) for one experiment at one input: for a constant `C` that depends on the cutoff only,
and every `C_pad ≥ C C_box / 2`, the excess `⟨(A_k(s_j) − 2C_pad K)_+⟩` is at most `𝓑^{−10} + η`
at every node of every fine stage grid, for every `n_in ≤ k ≤ n_top` and every large copy
count, once the budget (36.2) holds and the error terms of (42.20) are at most `2 𝓑^{−10}`. -/
private theorem pb_single {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Cin Cbox G₀ CT Cpad K ε κc q Λ : ℝ) (e : Experiment),
      0 < Cin → 0 < Cbox → 0 ≤ G₀ → e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 → 0 < q →
      0 < e.τ → e.τ ≤ Real.exp (-(2 * (CT * K))) →
      (∀ ncp : ℕ, 0 < ncp → IncidentHyp (e.withNcp ncp) κc q ε (CT * K)) → 0 < K →
      2 < CT * K → 0 ≤ ε → 4 * ε * (CT * K) ≤ Real.log 2 →
      Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤ (2 : ℝ) ^ startIndex K →
      (∀ k : ℕ, k ≤ topIndex (CT * K) → boxScale K ^ G₀ * 2 ^ k ≤ (e.N : ℝ)) →
      BudgetHyp e.law e.initial Cin Cbox K 201 Λ ⌈Real.exp K⌉₊ →
      C * Real.exp (-(201 * Λ ^ 4)) + C * (ε + Real.exp (-(CT * K))) * (CT * K) *
          (2 * Cin * K) + C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) *
          (CT * K) * (2 * Cin * K)) ≤ 2 * boxScale K ^ (-(10 : ℝ)) →
      C * Cbox / 2 ≤ Cpad →
      ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp : ℕ, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
        ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * K) →
        ∀ k : ℕ, startIndex K ≤ k → k ≤ topIndex (CT * K) → ∀ j ≤ ng,
          (toStageObs (e.withNcp ncp) gr K G₀).excess k (clockTime gr j) (2 * Cpad * K) ≤
            (boxScale K)⁻¹ ^ 10 + η := by
  obtain ⟨C, hC, hIS⟩ := initial_selected hχ 64 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Cin Cbox G₀ CT Cpad K ε κc q Λ e hCin hCbox hG₀ he hM hmass hq hτ0 hτT hinc hK hT2 hε0
    hexp hl0 hLN hbud hS hCpad η hη
  have hB0 : 0 < boxScale K := Real.exp_pos _
  have hB1 : 1 ≤ boxScale K := Real.one_le_exp (by positivity)
  have hBG1 : 1 ≤ boxScale K ^ G₀ := Real.one_le_rpow hB1 hG₀
  have hBG0 : 0 < boxScale K ^ G₀ := lt_of_lt_of_le one_pos hBG1
  have hT0 : 0 < CT * K := by linarith
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * (CT * K))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hU : (boxScale K)⁻¹ ^ 10 = boxScale K ^ (-(10 : ℝ)) := by
    rw [Real.rpow_neg hB0.le, inv_pow]
    congr 1
    exact_mod_cast (Real.rpow_natCast (boxScale K) 10).symm
  have hH₀ : C * Cbox * K ≤ 2 * Cpad * K := by
    have : C * Cbox ≤ 2 * Cpad := by linarith
    exact mul_le_mul_of_nonneg_right this hK.le
  -- one scale
  have hscale : ∀ k : ℕ, ∃ n₀ : ℕ, startIndex K ≤ k → k ≤ topIndex (CT * K) →
      ∀ ncp : ℕ, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
        GridFits gr h₀ (CT * K) → ∀ j ≤ ng,
          (toStageObs (e.withNcp ncp) gr K G₀).excess k (clockTime gr j) (2 * Cpad * K) ≤
            (boxScale K)⁻¹ ^ 10 + η := by
    intro k
    by_cases hk : startIndex K ≤ k ∧ k ≤ topIndex (CT * K)
    · obtain ⟨hk1, hk2⟩ := hk
      have h2k : (2 : ℝ) ^ k ≤ boxScale K ^ G₀ * 2 ^ k :=
        le_mul_of_one_le_left (by positivity) hBG1
      have hRk : 0 < boxScale K ^ G₀ * 2 ^ k := by positivity
      have hLNk := hLN k hk2
      have hdens := stageG_density e.N hRk hLNk
      have hl₀pos : 0 < ⌈Real.exp K⌉₊ := Nat.ceil_pos.2 (Real.exp_pos K)
      have hl₀k : (⌈Real.exp K⌉₊ : ℝ) ≤ 2 ^ k := by
        have h1 : 1 ≤ Real.exp K := Real.one_le_exp hK.le
        have h2 : (⌈Real.exp K⌉₊ : ℝ) ≤ max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) := le_max_left _ _
        have h3 : max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤
            Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) :=
          le_mul_of_one_le_left (le_trans (Nat.cast_nonneg _) h2) h1
        exact (h2.trans h3).trans (hl0.trans (pow_le_pow_right₀ (by norm_num) hk1))
      obtain ⟨n₀, hn₀⟩ := hIS e he hM hmass (CT * K) κc q ε hT2 hq hτ0 hτT hinc k
        (boxScale K ^ G₀ * 2 ^ k) h2k hLNk (stageG e.N (boxScale K ^ G₀ * 2 ^ k)) hdens
        ⌈Real.exp K⌉₊ hl₀pos hl₀k Cbox K hCbox hK (2 * η) (by positivity)
      refine ⟨max n₀ 1, fun _ _ ncp hncp => ?_⟩
      have hncp1 : n₀ ≤ ncp := (le_max_left _ _).trans hncp
      have hncp0 : 0 < ncp := (le_max_right _ _).trans hncp
      obtain ⟨hν, h₀, hh₀, hmain⟩ := hn₀ ncp hncp1
      refine ⟨h₀, hh₀, fun ng gr hfit j hj => ?_⟩
      have hmass' : (e.withNcp ncp).law Set.univ ≤ 1 := hmass
      have hncp' : 0 < (e.withNcp ncp).ncp := hncp0
      have hk' : (2 : ℝ) ^ k ≤ (e.withNcp ncp).N := h2k.trans hLNk
      have hfin := hmain ng gr hfit
        (fun y => {ω | 2 * Cpad * K < (e.withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (pb_sel_meas (e.withNcp ncp) gr (boxScale K) G₀ k j (2 * Cpad * K)) j hj
      dsimp only at hfin
      -- the observable
      have hex : (toStageObs (e.withNcp ncp) gr K G₀).excess k (clockTime gr j) (2 * Cpad * K) =
          (e.withNcp ncp).retainExcess hν gr (boxScale K) G₀ k j (2 * Cpad * K) := by
        simp only [toStageObs, hν, dite_true, gridIdx_clockTime gr hj]
      rw [hex, pb_excess_eq (e.withNcp ncp) hν gr hmass' hτ0.le hτ1.le hB0 hk' j (2 * Cpad * K)]
      have hI := pb_cAvg_le_cInt (e.withNcp ncp) hν gr hmass' hτ0.le hτ1.le hB0 hk'
        (g := stageG e.N (boxScale K ^ G₀ * 2 ^ k)) rfl
        (fun y => {ω | 2 * Cpad * K < (e.withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (pb_sel_meas (e.withNcp ncp) gr (boxScale K) G₀ k j (2 * Cpad * K)) j
      have hQ := pb_cAvg_Q_nonneg (e.withNcp ncp) hν gr
        (fun y => {ω | 2 * Cpad * K < (e.withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (g := stageG e.N (boxScale K ^ G₀ * 2 ^ k)) (pb_stageG_nonneg _ _) k j
      have hpA := pb_cAvg_nonneg (e.withNcp ncp) hν gr
        (fun y => {ω | 2 * Cpad * K < (e.withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (H := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      -- the supremum of the energy
      have hbud' : BudgetHyp (e.withNcp ncp).law (e.withNcp ncp).initial Cin Cbox K 201 Λ
          ⌈Real.exp K⌉₊ := hbud
      have hshift : IsShiftCutoff (e.withNcp ncp).χ := by
        have : (e.withNcp ncp).χ = χ := he
        rw [this]
        exact hχ
      have hf0 : (e.withNcp ncp).energy 0 ≤ Cin * K := by
        rw [pb_energy_zero (e.withNcp ncp) hncp']
        exact hbud'.1
      have hf := pb_fsup_le hshift hncp' hτ0 hτ1 hT0 hε0 (hinc ncp hncp0)
        (mul_nonneg hCin.le hK.le) hf0 hexp
      have hf' : (e.withNcp ncp).fsup (CT * K) ≤ 2 * Cin * K := by linarith
      have hδ := hbud'.2
      -- rewrite the ratio terms
      have hr : (2 : ℝ) ^ k / (boxScale K ^ G₀ * 2 ^ k) = (boxScale K ^ G₀)⁻¹ := by
        field_simp
      have hl : (boxScale K ^ G₀ * 2 ^ k) / 2 ^ k = boxScale K ^ G₀ := by
        field_simp
      rw [hr, hl] at hfin
      have hlog : 0 ≤ Real.log (boxScale K ^ G₀) := Real.log_nonneg hBG1
      have hsq : Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) *
            (e.withNcp ncp).fsup (CT * K)) ≤
          Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) * (2 * Cin * K)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf' (by positivity))
      have hT2' : C * (ε + Real.exp (-(CT * K))) * (CT * K) *
            (e.withNcp ncp).fsup (CT * K) ≤
          C * (ε + Real.exp (-(CT * K))) * (CT * K) * (2 * Cin * K) :=
        mul_le_mul_of_nonneg_left hf' (by positivity)
      have hT3 : C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) *
            (CT * K) * (e.withNcp ncp).fsup (CT * K)) ≤
          C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) *
            (2 * Cin * K)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have hCδ : C * ((((e.withNcp ncp).N : ℝ) ^ 2)⁻¹ * ∑ z : Site (e.withNcp ncp).N, ∫ w,
          max (boxAvg (e.withNcp ncp).N ⌈Real.exp K⌉₊
            (siteEnergy ((e.withNcp ncp).initial w)) z - Cbox * K) 0 ∂(e.withNcp ncp).law) ≤
          C * Real.exp (-(201 * Λ ^ 4)) := mul_le_mul_of_nonneg_left hδ hC.le
      rw [hU]
      have hp1 := mul_nonneg (sub_nonneg.2 hH₀) hpA
      have hp2 := mul_nonneg (mul_nonneg (mul_nonneg hC.le hCbox.le) hK.le) hpA
      nlinarith [hfin, hQ, hI, hCδ, hT2', hT3, hS, hp1, hp2]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose n₀ hn₀ using hscale
  refine ⟨max 1 ((Finset.range (topIndex (CT * K) + 1)).sup n₀), fun ncp hncp => ?_⟩
  have hncp' : ∀ k, k ≤ topIndex (CT * K) → n₀ k ≤ ncp := fun k hk =>
    (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans
      ((le_max_right _ _).trans hncp)
  have hmesh : ∀ k : ℕ, ∃ h₀ : ℝ, 0 < h₀ ∧ (startIndex K ≤ k → k ≤ topIndex (CT * K) →
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ (CT * K) → ∀ j ≤ ng,
        (toStageObs (e.withNcp ncp) gr K G₀).excess k (clockTime gr j) (2 * Cpad * K) ≤
          (boxScale K)⁻¹ ^ 10 + η) := by
    intro k
    by_cases hk : startIndex K ≤ k ∧ k ≤ topIndex (CT * K)
    · obtain ⟨h₀, hh₀, h⟩ := hn₀ k hk.1 hk.2 ncp (hncp' k hk.2)
      exact ⟨h₀, hh₀, fun _ _ => h⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose h₀k hpos hh using hmesh
  obtain ⟨k₀, -, hmin⟩ := Finset.exists_min_image (Finset.range (topIndex (CT * K) + 1)) h₀k
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨h₀k k₀, hpos k₀, fun ng gr hfit k hk1 hk2 j hj => ?_⟩
  exact hh k hk1 hk2 ng gr (gridFits_mono hfit.1
    (hmin k (Finset.mem_range.2 (Nat.lt_succ_of_le hk2)))) j hj


/-! ### The thresholds in `M` -/

/-- `K₁ ≤ c M / log M` for large `M`, for `c > 0`. -/
private theorem pb_ratio_large (c K₁ : ℝ) (hc : 0 < c) :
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

/-- The box term of (36.2) is at most `𝓑^{−10}`: `C e^{−201 Λ⁴} ≤ 𝓑^{−10}` for `Λ = log M` and
`1 ≤ K ≤ C_K M`, when `M` is at least `C`, `C_K` and `e`. -/
private theorem pb_box_term {C CK M K : ℝ} (hCM : C ≤ M) (hCKM : CK ≤ M)
    (heM : Real.exp 1 ≤ M) (hK1 : 1 ≤ K) (hKle : K ≤ CK * M) :
    C * Real.exp (-(201 * Real.log M ^ 4)) ≤ boxScale K ^ (-(10 : ℝ)) := by
  have hM0 : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) heM
  have hΛ : 1 ≤ Real.log M := (Real.le_log_iff_exp_le hM0).2 heM
  have hCK0 : 0 < CK := by
    by_contra h
    have : CK * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hM0.le
    linarith
  have hlogK : Real.log K ≤ 2 * Real.log M := by
    calc Real.log K ≤ Real.log (CK * M) := Real.log_le_log (by linarith) hKle
      _ = Real.log CK + Real.log M := Real.log_mul hCK0.ne' hM0.ne'
      _ ≤ 2 * Real.log M := by linarith [Real.log_le_log hCK0 hCKM]
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have h4 : Real.log K ^ 4 ≤ 16 * Real.log M ^ 4 := by
    calc Real.log K ^ 4 ≤ (2 * Real.log M) ^ 4 := pow_le_pow_left₀ hlogK0 hlogK 4
      _ = 16 * Real.log M ^ 4 := by ring
  have h5 : Real.log M ≤ Real.log M ^ 4 := by
    have := one_le_pow₀ (n := 3) hΛ
    nlinarith
  have hCexp : C ≤ Real.exp (41 * Real.log M ^ 4) := by
    calc C ≤ M := hCM
      _ = Real.exp (Real.log M) := (Real.exp_log hM0).symm
      _ ≤ Real.exp (41 * Real.log M ^ 4) := Real.exp_le_exp.2 (by nlinarith)
  rw [pb_boxScale_rpow]
  calc C * Real.exp (-(201 * Real.log M ^ 4))
      ≤ Real.exp (41 * Real.log M ^ 4) * Real.exp (-(201 * Real.log M ^ 4)) :=
        mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le
    _ = Real.exp (-(160 * Real.log M ^ 4)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (Real.log K ^ 4 * (-10)) := Real.exp_le_exp.2 (by nlinarith)

/-- (45.8) for the experiment family, for every `C_pad` above a constant fixed before
`C_T, C_N`. -/
theorem pad_bound {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cin Cbox CHG G₀ : ℝ) (hCin : 0 < Cin)
    (hCbox : 0 < Cbox) (hG₀ : 500 ≤ G₀) :
    ∃ Cpad₀ : ℝ, 0 < Cpad₀ ∧ ∀ {In : ℝ → ℝ → Type*}
      (Xof : (M CT CN : ℝ) → In M CN → Experiment) (Kof : (M CN : ℝ) → In M CN → ℝ)
      (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
      (κc q cK CK : ℝ),
      ExpInputs χ Xof Kof eps Adm CHG κc q → ScaleBand Kof Adm cK CK → 0 < cK →
      ∀ Cpad : ℝ, Cpad₀ ≤ Cpad →
        PadBound (realStage Xof Kof G₀) Kof Adm (realBudget Xof Kof Cin Cbox) Cpad := by
  obtain ⟨C, hC, hsingle⟩ := pb_single hχ
  refine ⟨C * Cbox / 2, by positivity, ?_⟩
  intro In Xof Kof eps Adm κc q cK CK hin hband hcK Cpad hCpad
  unfold PadBound
  intro CT CN hCT hCN
  obtain ⟨K₁, hK₁1, hK₁⟩ := pb_error_small (C := C) (Cin := Cin) (CT := CT) (G₀ := G₀) hC hCin
    hCT hG₀
  obtain ⟨K₂, hK₂1, hK₂⟩ := pb_scale_facts G₀ hCT
  obtain ⟨M₁, hM₁⟩ := hin.chi CT CN hCT hCN
  obtain ⟨M₂, hM₂⟩ := hin.mass CT CN hCT hCN
  obtain ⟨M₃, hM₃⟩ := hin.clock CT CN hCT hCN
  obtain ⟨M₄, hM₄⟩ := hin.side CT CN hCT hCN
  obtain ⟨M₅, hM₅⟩ := hin.incident.2 CT CN hCT hCN
  obtain ⟨M₆, hM₆⟩ := hin.accuracy 11 CT CN hCT hCN
  obtain ⟨M₇, hM₇⟩ := hband
  obtain ⟨M₈, hM₈⟩ := pb_ratio_large cK (max K₁ K₂) hcK
  have hev : ∀ᶠ M : ℝ in atTop, M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M ∧ M₄ ≤ M ∧ M₅ ≤ M ∧ M₆ ≤ M ∧
      M₇ ≤ M ∧ M₈ ≤ M ∧ C ≤ M ∧ CK ≤ M ∧ Real.exp 1 ≤ M := by
    filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂, eventually_ge_atTop M₃,
      eventually_ge_atTop M₄, eventually_ge_atTop M₅, eventually_ge_atTop M₆,
      eventually_ge_atTop M₇, eventually_ge_atTop M₈, eventually_ge_atTop C,
      eventually_ge_atTop CK, eventually_ge_atTop (Real.exp 1)] with M h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM x hadm hbud η hη => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hM₀ M hM
  obtain ⟨hχe, hMpos⟩ := hM₁ M h1 x hadm
  have hmass := hM₂ M h2 x hadm
  obtain ⟨hτ0, hτT⟩ := hM₃ M h3 x hadm
  obtain ⟨hN1, -⟩ := hM₄ M h4 x hadm
  have hinc := hM₅ M h5 x hadm
  obtain ⟨hε0, hε⟩ := hM₆ M h6 x hadm
  obtain ⟨hKlo, hKhi⟩ := hM₇ M h7 CN x hadm
  have hKbig : max K₁ K₂ ≤ Kof M CN x := (hM₈ M h8).trans hKlo
  have hK1 : K₁ ≤ Kof M CN x := (le_max_left _ _).trans hKbig
  have hK2 : K₂ ≤ Kof M CN x := (le_max_right _ _).trans hKbig
  have hKge1 : 1 ≤ Kof M CN x := hK₁1.trans hK1
  have hK0 : 0 < Kof M CN x := by linarith
  obtain ⟨hT2, hl0, hexp, hLN⟩ := hK₂ _ hK2
  refine hsingle Cin Cbox G₀ CT Cpad (Kof M CN x) (eps M CT CN x) κc q (Real.log M)
    (Xof M CT CN x) hCin hCbox (by linarith) hχe hMpos hmass hin.incident.1 hτ0 hτT hinc hK0
    hT2 hε0 (hexp _ hε) hl0 ?_ hbud ?_ hCpad η hη
  · intro k hk
    refine (hLN k hk).trans (hN1.trans' (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_right (by linarith) hK0.le
  · exact hK₁ _ hK1 (eps M CT CN x) (Real.exp (-(201 * Real.log M ^ 4))) hε0 hε
      (pb_box_term h9 h10 h11 hKge1 hKhi)

end Anderson2D.Variation

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The pad bound with an input-dependent threshold -/

/-- (45.8) for a family with the inputs `ExpInputs′`. -/
theorem pad_bound' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cin Cbox CHG G₀ : ℝ) (hCin : 0 < Cin)
    (hCbox : 0 < Cbox) (hG₀ : 500 ≤ G₀) :
    ∃ Cpad₀ : ℝ, 0 < Cpad₀ ∧ ∀ {In : ℝ → ℝ → Type*}
      (Xof : (M CT CN : ℝ) → In M CN → Experiment) (Kof : (M CN : ℝ) → In M CN → ℝ)
      (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
      (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ),
      ExpInputs' χ Xof Kof eps Adm CHG κc → ScaleBand Kof Adm cK CK → 0 < cK →
      ∀ Cpad : ℝ, Cpad₀ ≤ Cpad →
        PadBound (realStage Xof Kof G₀) Kof Adm (realBudget Xof Kof Cin Cbox) Cpad := by
  obtain ⟨C, hC, hsingle⟩ := pb_single hχ
  refine ⟨C * Cbox / 2, by positivity, ?_⟩
  intro In Xof Kof eps Adm κc cK CK hin hband hcK Cpad hCpad
  unfold PadBound
  intro CT CN hCT hCN
  obtain ⟨K₁, hK₁1, hK₁⟩ := pb_error_small (C := C) (Cin := Cin) (CT := CT) (G₀ := G₀) hC hCin
    hCT hG₀
  obtain ⟨K₂, hK₂1, hK₂⟩ := pb_scale_facts G₀ hCT
  obtain ⟨M₁, hM₁⟩ := hin.chi CT CN hCT hCN
  obtain ⟨M₂, hM₂⟩ := hin.mass CT CN hCT hCN
  obtain ⟨M₃, hM₃⟩ := hin.clock CT CN hCT hCN
  obtain ⟨M₄, hM₄⟩ := hin.side CT CN hCT hCN
  obtain ⟨M₅, hM₅⟩ := hin.incident CT CN hCT hCN
  obtain ⟨M₆, hM₆⟩ := hin.accuracy 11 CT CN hCT hCN
  obtain ⟨M₇, hM₇⟩ := hband
  obtain ⟨M₈, hM₈⟩ := pb_ratio_large cK (max K₁ K₂) hcK
  have hev : ∀ᶠ M : ℝ in atTop, M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M ∧ M₄ ≤ M ∧ M₅ ≤ M ∧ M₆ ≤ M ∧
      M₇ ≤ M ∧ M₈ ≤ M ∧ C ≤ M ∧ CK ≤ M ∧ Real.exp 1 ≤ M := by
    filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂, eventually_ge_atTop M₃,
      eventually_ge_atTop M₄, eventually_ge_atTop M₅, eventually_ge_atTop M₆,
      eventually_ge_atTop M₇, eventually_ge_atTop M₈, eventually_ge_atTop C,
      eventually_ge_atTop CK, eventually_ge_atTop (Real.exp 1)] with M h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM x hadm hbud η hη => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hM₀ M hM
  obtain ⟨hχe, hMpos⟩ := hM₁ M h1 x hadm
  have hmass := hM₂ M h2 x hadm
  obtain ⟨hτ0, hτT⟩ := hM₃ M h3 x hadm
  obtain ⟨hN1, -⟩ := hM₄ M h4 x hadm
  have hinc := hM₅ M h5 x hadm
  obtain ⟨hε0, hε⟩ := hM₆ M h6 x hadm
  obtain ⟨hKlo, hKhi⟩ := hM₇ M h7 CN x hadm
  have hKbig : max K₁ K₂ ≤ Kof M CN x := (hM₈ M h8).trans hKlo
  have hK1 : K₁ ≤ Kof M CN x := (le_max_left _ _).trans hKbig
  have hK2 : K₂ ≤ Kof M CN x := (le_max_right _ _).trans hKbig
  have hKge1 : 1 ≤ Kof M CN x := hK₁1.trans hK1
  have hK0 : 0 < Kof M CN x := by linarith
  obtain ⟨hT2, hl0, hexp, hLN⟩ := hK₂ _ hK2
  refine hsingle Cin Cbox G₀ CT Cpad (Kof M CN x) (eps M CT CN x) (κc M CN x) 1 (Real.log M)
    (Xof M CT CN x) hCin hCbox (by linarith) hχe hMpos hmass one_pos hτ0 hτT hinc hK0
    hT2 hε0 (hexp _ hε) hl0 ?_ hbud ?_ hCpad η hη
  · intro k hk
    refine (hLN k hk).trans (hN1.trans' (Real.exp_le_exp.2 ?_))
    exact mul_le_mul_of_nonneg_right (by linarith) hK0.le
  · exact hK₁ _ hK1 (eps M CT CN x) (Real.exp (-(201 * Real.log M ^ 4))) hε0 hε
      (pb_box_term h9 h10 h11 hKge1 hKhi)

end Anderson2D.Variation

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The inputs (45.1)–(45.2) [ph:inputs] at one input -/

/-- The first bound of (45.2) [ph:inputs] at every positive copy count: `𝔣 ≤ 2C_in K` on
`[0, T]`, from the energy clause of the budget (36.2) [intro:budget], (41.9) at accuracy `ε`
and `4εT ≤ log 2`. -/
theorem padBound_fsup {e : Experiment} (he : IsShiftCutoff e.χ) {ncp : ℕ} (hncp : 0 < ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {κc q ε T : ℝ} (hT : 0 < T) (hε : 0 ≤ ε)
    (hinc : IncidentHyp (e.withNcp ncp) κc q ε T) {Cin Cbox K A₀ Λ : ℝ} {l₀ : ℕ}
    (hbud : BudgetHyp e.law e.initial Cin Cbox K A₀ Λ l₀) (hF : 0 ≤ Cin * K)
    (hexp : 4 * ε * T ≤ Real.log 2) : (e.withNcp ncp).fsup T ≤ 2 * (Cin * K) := by
  have h0 : (e.withNcp ncp).energy 0 ≤ Cin * K := by
    rw [pb_energy_zero (e.withNcp ncp) hncp]
    exact hbud.1
  exact pb_fsup_le (e := e.withNcp ncp) he hncp hτ0 hτ1 hT hε hinc hF h0 hexp

/-- The scale facts of §45.1.1 [step:FA1] for large `K`: `2 < C_T K`, `l₀ ≤ 2^{n_in}`,
`4εT ≤ log 2` for `ε ≤ 𝓑^{−11}`, and `𝓑^{G₀} 2^k ≤ e^{(400 + 100C_T)K}` for `k ≤ n_top`. -/
theorem padBound_scale {CT : ℝ} (G₀ : ℝ) (hCT : 1 ≤ CT) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → 2 < CT * K ∧
      Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤ (2 : ℝ) ^ startIndex K ∧
      (∀ ε : ℝ, ε ≤ boxScale K ^ (-(11 : ℝ)) → 4 * ε * (CT * K) ≤ Real.log 2) ∧
      ∀ k : ℕ, k ≤ topIndex (CT * K) →
        boxScale K ^ G₀ * 2 ^ k ≤ Real.exp ((400 + 100 * CT) * K) :=
  pb_scale_facts G₀ hCT

/-- The box clause of (45.1) [eq:FA1]: `C e^{−201 Λ⁴} ≤ 𝓑^{−10}` for `Λ = log M` and
`1 ≤ K ≤ C_K M`, when `M` is at least `C`, `C_K` and `e`. -/
theorem padBound_box {C CK M K : ℝ} (hCM : C ≤ M) (hCKM : CK ≤ M) (heM : Real.exp 1 ≤ M)
    (hK1 : 1 ≤ K) (hKle : K ≤ CK * M) :
    C * Real.exp (-(201 * Real.log M ^ 4)) ≤ boxScale K ^ (-(10 : ℝ)) :=
  pb_box_term hCM hCKM heM hK1 hKle

/-- `K₁ ≤ c M / log M` for large `M`, for `c > 0`. -/
theorem padBound_ratio (c K₁ : ℝ) (hc : 0 < c) :
    ∃ M₁ : ℝ, ∀ M : ℝ, M₁ ≤ M → K₁ ≤ c * M / Real.log M :=
  pb_ratio_large c K₁ hc

/-! ### The pad bound for the matched pair -/

section PadBoundPrime

open ComplexConjugate

/-- (42.20) with the copy-count threshold before the cell choice `cc'`: the initial bound for
selected centres; the premises that read the law are taken at `e.withCell cc'`. -/
private theorem pb_initial' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T κc q ε : ℝ, 2 < T → 0 < q → 0 < e.τ →
      e.τ ≤ Real.exp (-(2 * T)) →
    ∀ (m : ℕ) (L : ℝ), (2 : ℝ) ^ m ≤ L → L ≤ e.N → ∀ g : ℝ × ℝ → ℝ, TorusDensity e.N C₀ L g →
    ∀ (l₀ : ℕ), 0 < l₀ → (l₀ : ℝ) ≤ 2 ^ m → ∀ Cbox K : ℝ, 0 < Cbox → 0 < K →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε T) →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
      MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} → ∀ (jt : ℕ), jt ≤ ng →
      let gQ := fun (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testQ (scatW (e'.nodeS ω jt)) m x
      let gZ := fun (k : ℕ) (y : ℝ × ℝ) (ω : e'.GridΩ ng) => ∫ x in torusBox e'.N, g (y - x) *
        testZ (scatW (e'.nodeS ω k)) Finset.univ m x
      let pA := e'.cAvg hν gr 𝒜 fun _ _ => 1
      let δbox := ((e'.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e'.N, ∫ w,
        max (boxAvg e'.N l₀ (siteEnergy (e'.initial w)) z - Cbox * K) 0 ∂e'.law
      let 𝔣 := e'.fsup T
      e'.cAvg hν gr 𝒜 gQ + 2 * e'.cInt hν gr 𝒜 gZ jt ≤
        C * Cbox * K * pA + C * δbox + C * (ε + Real.exp (-T)) * T * 𝔣 +
          C * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) + η := by
  obtain ⟨c₀, Cd, hc₀, hCd, hdr⟩ := is_drift hχ
  obtain ⟨Ca, hCa, hang⟩ := sphere_angular_cost' hχ
  obtain ⟨Cm, hCm, htm⟩ := test_martingale' hχ C₀ hC₀
  refine ⟨289 * 289 + Cd * Ca + Cm, by positivity, ?_⟩
  intro e heχ hM T κc q ε hT hq hτ0 hτT m L hmL hLN g hg l₀ hl₀ hl₀m Cbox K hCbox hK
    η hη
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hm : (2 : ℝ) ^ m ≤ e.N := hmL.trans hLN
  have hT0 : 0 < T := by linarith
  have hηd : 0 < η / (6 * Cd) := by positivity
  obtain ⟨nA, hnA⟩ := hang e heχ T κc q ε hT hτ0 hτT m hm (η / (6 * Cd)) hηd
  obtain ⟨nM, hnM⟩ := htm e heχ T hT0 hτ0 hτ1 m L hmL hLN g hg (η / 3) (by positivity)
  refine ⟨max (max nA nM) (⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1),
    fun cc' hmass hinc ncp hncp => ?_⟩
  intro e'
  have hnA' : nA ≤ ncp := ((le_max_left _ _).trans (le_max_left _ _)).trans hncp
  have hnM' : nM ≤ ncp := ((le_max_right _ _).trans (le_max_left _ _)).trans hncp
  have hnP : ⌈32 / e.τ⌉₊ + ⌈1 / (c₀ * (shiftCut e.M / markProb e.M))⌉₊ + 1 ≤ ncp :=
    (le_max_right _ _).trans hncp
  have hncp0 : 0 < ncp := by omega
  have hp : 1 ≤ (ncp : ℝ) * e.τ := by
    have h1 : 32 / e.τ ≤ ncp :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈32 / e.τ⌉₊ ≤ ncp))
    rw [div_le_iff₀ hτ0] at h1
    linarith
  have hang' := hnA cc' hmass hinc ncp hnA'
  obtain ⟨hν, h₀M, hh₀M, hMart⟩ := hnM cc' hmass ncp hnM'
  have hνI : IsProbabilityMeasure e'.shift := hν
  have : IsFiniteMeasure e'.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have hfc := is_f_cont e' hτ0 hτ1 hncp0 hp hm
  obtain ⟨h₀R, hh₀R, hRiem⟩ := is_riemann hfc hT0
    (fun s hs => is_f_nonneg e' hτ0 hτ1 hncp0 hp hm hs.1) hηd
  refine ⟨hν, min h₀M h₀R, lt_min hh₀M hh₀R, ?_⟩
  intro ng gr hfit 𝒜 hS jt hjt gQ gZ pA δbox 𝔣
  have hfitM : GridFits gr h₀M T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_left _ _), hfit.2⟩
  have hfitR : GridFits gr h₀R T := ⟨fun k hk => (hfit.1 k hk).trans (min_le_right _ _), hfit.2⟩
  have hl1 : 1 ≤ l₀ := hl₀
  have hlN : l₀ ≤ e'.N := by
    have : (l₀ : ℝ) ≤ e.N := hl₀m.trans hm
    exact_mod_cast this
  have hc : 0 ≤ Cbox * K := by positivity
  have hcore : e'.cAvg hν gr 𝒜 gQ + 2 * e'.cInt hν gr 𝒜 gZ jt ≤
      289 * 289 * (Cbox * K) * pA + 289 * δbox + Cd * (∑ k ∈ Finset.range jt, clockStep gr k *
        e'.mean (fun w A y => cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m))
          (clockTime gr k)) +
      e'.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e'.gridMart gr (fun _ ω A y' =>
        testAt e'.N m g y fun X => ∑ a, cRowE
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))
          (fun c' : CopyIdx (Site e'.N) e'.ncp => X c'.1) a) jt ω|) :=
    is_core e' gr hg hτ0 hτ1 hncp0 hp hm hl1 hlN hl₀m hc hCd.le
      (fun hmk A y x => hdr e' heχ hM hτ0 hτ1 hnP hmk m hm A y x) hS jt
  have hriem := hRiem gr hfitR jt hjt
  have hfs := is_angular_fsup e' hT0 hτ0 hτ1 (hinc ncp hncp0) hCa.le
  obtain ⟨hm1, -, -⟩ := hMart ng gr hfitM 0 le_rfl (fun _ => 0) jt hjt
  have hη6 : Cd * (η / (6 * Cd)) = η / 6 := by field_simp
  have hpA : 0 ≤ pA :=
    mul_nonneg (by positivity) (setIntegral_nonneg (is_tm_box_meas _) fun y _ =>
      integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hδ : 0 ≤ δbox :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
      integral_nonneg fun w => le_max_right _ _)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hmL
  have hX4 : 0 ≤ (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) := by positivity
  have hang2 : (∫ s in (0 : ℝ)..T, e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) s) ≤
      Ca * (ε + Real.exp (-T)) * ((e'.N : ℝ) ^ 2)⁻¹ * (∫ s in (0 : ℝ)..T,
        e'.mean (fun w A y => transEnergy (e'.state w A y)) s) + η / (6 * Cd) := hang'
  have hriem' : ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
      (∫ s in (0 : ℝ)..T, e'.mean (fun w A y =>
        cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) s) + η / (6 * Cd) :=
    hriem
  have hCd0 := hCd.le
  have hF : Cd * ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
      cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
      Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣) + η / 6 + η / 6 := by
    have h1 : ∑ k ∈ Finset.range jt, clockStep gr k * e'.mean (fun w A y =>
        cNorm1 e'.N (testE (scatW (e'.state w A y)) (initial_eta e' w A y) m)) (clockTime gr k) ≤
        Ca * (ε + Real.exp (-T)) * T * 𝔣 + η / (6 * Cd) + η / (6 * Cd) := by
      linarith [hfs.2]
    calc _ ≤ Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣 + η / (6 * Cd) + η / (6 * Cd)) :=
          mul_le_mul_of_nonneg_left h1 hCd0
      _ = Cd * (Ca * (ε + Real.exp (-T)) * T * 𝔣) + η / 6 + η / 6 := by
          rw [mul_add, mul_add, hη6]
  have hat : 0 ≤ (ε + Real.exp (-T)) * T * 𝔣 := hfs.1
  have h1 : 0 ≤ (Cd * Ca + Cm) * (Cbox * K * pA) := by positivity
  have h2 : 0 ≤ (289 * 289 - 289 + Cd * Ca + Cm) * δbox :=
    mul_nonneg (by nlinarith [mul_pos hCd hCa]) hδ
  have h3 : 0 ≤ (289 * 289 + Cm) * ((ε + Real.exp (-T)) * T * 𝔣) := by positivity
  have h4 : 0 ≤ (289 * 289 + Cd * Ca) *
      ((2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣)) := by positivity
  have hmm : e'.cAvg hν gr (fun _ => Set.univ) (fun y ω => |e'.gridMart gr (fun _ ω A y' =>
        testAt e'.N m g y fun X => ∑ a, cRowE
          (copyMatrix e'.τ (e'.closed A) (e'.state ω.1 A y'))
          (fun c' : CopyIdx (Site e'.N) e'.ncp => X c'.1) a) jt ω|) ≤
      Cm * (2 ^ m / L) * Real.sqrt ((1 + Real.log (L / 2 ^ m)) * T * 𝔣) + η / 3 := hm1
  nlinarith [hcore, hF, hmm, h1, h2, h3, h4, hη]

/-- (45.8) for one experiment with the copy-count threshold before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
private theorem pb_single' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Cin Cbox G₀ CT Cpad K ε κc q Λ : ℝ) (e : Experiment),
      0 < Cin → 0 < Cbox → 0 ≤ G₀ → e.χ = χ → 0 < e.M → 0 < q →
      0 < e.τ → e.τ ≤ Real.exp (-(2 * (CT * K))) →
       0 < K →
      2 < CT * K → 0 ≤ ε → 4 * ε * (CT * K) ≤ Real.log 2 →
      Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤ (2 : ℝ) ^ startIndex K →
      (∀ k : ℕ, k ≤ topIndex (CT * K) → boxScale K ^ G₀ * 2 ^ k ≤ (e.N : ℝ)) →
      C * Real.exp (-(201 * Λ ^ 4)) + C * (ε + Real.exp (-(CT * K))) * (CT * K) *
          (2 * Cin * K) + C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) *
          (CT * K) * (2 * Cin * K)) ≤ 2 * boxScale K ^ (-(10 : ℝ)) →
      C * Cbox / 2 ≤ Cpad →
      ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp : ℕ, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε (CT * K)) →
      BudgetHyp (e.withCell cc').law (e.withCell cc').initial Cin Cbox K 201 Λ ⌈Real.exp K⌉₊ →
      ∀ ncp : ℕ, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧
        ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ (CT * K) →
        ∀ k : ℕ, startIndex K ≤ k → k ≤ topIndex (CT * K) → ∀ j ≤ ng,
          (toStageObs ((e.withCell cc').withNcp ncp) gr K G₀).excess k (clockTime gr j) (2 * Cpad *
            K) ≤
            (boxScale K)⁻¹ ^ 10 + η := by
  obtain ⟨C, hC, hIS⟩ := pb_initial' hχ 64 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Cin Cbox G₀ CT Cpad K ε κc q Λ e hCin hCbox hG₀ he hM hq hτ0 hτT hK hT2 hε0 hexp hl0 hLN
    hS hCpad η hη
  have hB0 : 0 < boxScale K := Real.exp_pos _
  have hB1 : 1 ≤ boxScale K := Real.one_le_exp (by positivity)
  have hBG1 : 1 ≤ boxScale K ^ G₀ := Real.one_le_rpow hB1 hG₀
  have hBG0 : 0 < boxScale K ^ G₀ := lt_of_lt_of_le one_pos hBG1
  have hT0 : 0 < CT * K := by linarith
  have hτ1 : e.τ < 1 := by
    have : Real.exp (-(2 * (CT * K))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hU : (boxScale K)⁻¹ ^ 10 = boxScale K ^ (-(10 : ℝ)) := by
    rw [Real.rpow_neg hB0.le, inv_pow]
    congr 1
    exact_mod_cast (Real.rpow_natCast (boxScale K) 10).symm
  have hH₀ : C * Cbox * K ≤ 2 * Cpad * K := by
    have : C * Cbox ≤ 2 * Cpad := by linarith
    exact mul_le_mul_of_nonneg_right this hK.le
  -- one scale
  have hscale : ∀ k : ℕ, ∃ n₀ : ℕ, startIndex K ≤ k → k ≤ topIndex (CT * K) →
      ∀ cc' : CellChoice (cellSide e.M), (e.withCell cc').law Set.univ ≤ 1 →
      (∀ ncp : ℕ, 0 < ncp → IncidentHyp ((e.withCell cc').withNcp ncp) κc q ε (CT * K)) →
      BudgetHyp (e.withCell cc').law (e.withCell cc').initial Cin Cbox K 201 Λ ⌈Real.exp K⌉₊ →
      ∀ ncp : ℕ, n₀ ≤ ncp → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
        GridFits gr h₀ (CT * K) → ∀ j ≤ ng,
          (toStageObs ((e.withCell cc').withNcp ncp) gr K G₀).excess k (clockTime gr j)
            (2 * Cpad * K) ≤ (boxScale K)⁻¹ ^ 10 + η := by
    intro k
    by_cases hk : startIndex K ≤ k ∧ k ≤ topIndex (CT * K)
    · obtain ⟨hk1, hk2⟩ := hk
      have h2k : (2 : ℝ) ^ k ≤ boxScale K ^ G₀ * 2 ^ k :=
        le_mul_of_one_le_left (by positivity) hBG1
      have hRk : 0 < boxScale K ^ G₀ * 2 ^ k := by positivity
      have hLNk := hLN k hk2
      have hdens := stageG_density e.N hRk hLNk
      have hl₀pos : 0 < ⌈Real.exp K⌉₊ := Nat.ceil_pos.2 (Real.exp_pos K)
      have hl₀k : (⌈Real.exp K⌉₊ : ℝ) ≤ 2 ^ k := by
        have h1 : 1 ≤ Real.exp K := Real.one_le_exp hK.le
        have h2 : (⌈Real.exp K⌉₊ : ℝ) ≤ max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) := le_max_left _ _
        have h3 : max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) ≤
            Real.exp K * max (⌈Real.exp K⌉₊ : ℝ) (Real.exp K) :=
          le_mul_of_one_le_left (le_trans (Nat.cast_nonneg _) h2) h1
        exact (h2.trans h3).trans (hl0.trans (pow_le_pow_right₀ (by norm_num) hk1))
      obtain ⟨n₀, hn₀⟩ := hIS e he hM (CT * K) κc q ε hT2 hq hτ0 hτT k
        (boxScale K ^ G₀ * 2 ^ k) h2k hLNk (stageG e.N (boxScale K ^ G₀ * 2 ^ k)) hdens
        ⌈Real.exp K⌉₊ hl₀pos hl₀k Cbox K hCbox hK (2 * η) (by positivity)
      refine ⟨max n₀ 1, fun _ _ cc' hmass hinc hbud ncp hncp => ?_⟩
      have hncp1 : n₀ ≤ ncp := (le_max_left _ _).trans hncp
      have hncp0 : 0 < ncp := (le_max_right _ _).trans hncp
      obtain ⟨hν, h₀, hh₀, hmain⟩ := hn₀ cc' hmass hinc ncp hncp1
      refine ⟨h₀, hh₀, fun ng gr hfit j hj => ?_⟩
      have hmass' : ((e.withCell cc').withNcp ncp).law Set.univ ≤ 1 := hmass
      have hncp' : 0 < ((e.withCell cc').withNcp ncp).ncp := hncp0
      have hk' : (2 : ℝ) ^ k ≤ ((e.withCell cc').withNcp ncp).N := h2k.trans hLNk
      have hfin := hmain ng gr hfit
        (fun y => {ω | 2 * Cpad * K <
          ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (pb_sel_meas ((e.withCell cc').withNcp ncp) gr (boxScale K) G₀ k j (2 * Cpad * K)) j hj
      dsimp only at hfin
      -- the observable
      have hex : (toStageObs ((e.withCell cc').withNcp ncp) gr K G₀).excess k (clockTime gr j)
            (2 * Cpad * K) =
          ((e.withCell cc').withNcp ncp).retainExcess hν gr (boxScale K) G₀ k j (2 * Cpad * K) := by
        simp only [toStageObs, hν, dite_true, gridIdx_clockTime gr hj]
      rw [hex, pb_excess_eq ((e.withCell cc').withNcp ncp) hν gr hmass' hτ0.le hτ1.le hB0 hk' j
        (2 * Cpad * K)]
      have hI := pb_cAvg_le_cInt ((e.withCell cc').withNcp ncp) hν gr hmass' hτ0.le hτ1.le hB0 hk'
        (g := stageG e.N (boxScale K ^ G₀ * 2 ^ k)) rfl
        (fun y => {ω | 2 * Cpad * K <
          ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (pb_sel_meas ((e.withCell cc').withNcp ncp) gr (boxScale K) G₀ k j (2 * Cpad * K)) j
      have hQ := pb_cAvg_Q_nonneg ((e.withCell cc').withNcp ncp) hν gr
        (fun y => {ω | 2 * Cpad * K <
          ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (g := stageG e.N (boxScale K ^ G₀ * 2 ^ k)) (pb_stageG_nonneg _ _) k j
      have hpA := pb_cAvg_nonneg ((e.withCell cc').withNcp ncp) hν gr
        (fun y => {ω | 2 * Cpad * K <
          ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ k ω j y})
        (H := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      -- the supremum of the energy
      have hbud' : BudgetHyp ((e.withCell cc').withNcp ncp).law
          ((e.withCell cc').withNcp ncp).initial Cin Cbox K 201 Λ
          ⌈Real.exp K⌉₊ := hbud
      have hshift : IsShiftCutoff ((e.withCell cc').withNcp ncp).χ := by
        have : ((e.withCell cc').withNcp ncp).χ = χ := he
        rw [this]
        exact hχ
      have hf0 : ((e.withCell cc').withNcp ncp).energy 0 ≤ Cin * K := by
        rw [pb_energy_zero ((e.withCell cc').withNcp ncp) hncp']
        exact hbud'.1
      have hf := pb_fsup_le hshift hncp' hτ0 hτ1 hT0 hε0 (hinc ncp hncp0)
        (mul_nonneg hCin.le hK.le) hf0 hexp
      have hf' : ((e.withCell cc').withNcp ncp).fsup (CT * K) ≤ 2 * Cin * K := by linarith
      have hδ := hbud'.2
      -- rewrite the ratio terms
      have hr : (2 : ℝ) ^ k / (boxScale K ^ G₀ * 2 ^ k) = (boxScale K ^ G₀)⁻¹ := by
        field_simp
      have hl : (boxScale K ^ G₀ * 2 ^ k) / 2 ^ k = boxScale K ^ G₀ := by
        field_simp
      rw [hr, hl] at hfin
      have hlog : 0 ≤ Real.log (boxScale K ^ G₀) := Real.log_nonneg hBG1
      have hsq : Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) *
            ((e.withCell cc').withNcp ncp).fsup (CT * K)) ≤
          Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) * (2 * Cin * K)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf' (by positivity))
      have hT2' : C * (ε + Real.exp (-(CT * K))) * (CT * K) *
            ((e.withCell cc').withNcp ncp).fsup (CT * K) ≤
          C * (ε + Real.exp (-(CT * K))) * (CT * K) * (2 * Cin * K) :=
        mul_le_mul_of_nonneg_left hf' (by positivity)
      have hT3 : C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) *
            (CT * K) * ((e.withCell cc').withNcp ncp).fsup (CT * K)) ≤
          C * (boxScale K ^ G₀)⁻¹ * Real.sqrt ((1 + Real.log (boxScale K ^ G₀)) * (CT * K) *
            (2 * Cin * K)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have hCδ : C * (((((e.withCell cc').withNcp ncp).N : ℝ) ^ 2)⁻¹ *
          ∑ z : Site ((e.withCell cc').withNcp ncp).N, ∫ w,
          max (boxAvg ((e.withCell cc').withNcp ncp).N ⌈Real.exp K⌉₊
            (siteEnergy (((e.withCell cc').withNcp ncp).initial w)) z - Cbox * K) 0
            ∂((e.withCell cc').withNcp ncp).law) ≤
          C * Real.exp (-(201 * Λ ^ 4)) := mul_le_mul_of_nonneg_left hδ hC.le
      rw [hU]
      have hp1 := mul_nonneg (sub_nonneg.2 hH₀) hpA
      have hp2 := mul_nonneg (mul_nonneg (mul_nonneg hC.le hCbox.le) hK.le) hpA
      nlinarith [hfin, hQ, hI, hCδ, hT2', hT3, hS, hp1, hp2]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose n₀ hn₀ using hscale
  refine ⟨max 1 ((Finset.range (topIndex (CT * K) + 1)).sup n₀),
    fun cc' hmass hinc hbud ncp hncp => ?_⟩
  have hncp' : ∀ k, k ≤ topIndex (CT * K) → n₀ k ≤ ncp := fun k hk =>
    (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans
      ((le_max_right _ _).trans hncp)
  have hmesh : ∀ k : ℕ, ∃ h₀ : ℝ, 0 < h₀ ∧ (startIndex K ≤ k → k ≤ topIndex (CT * K) →
      ∀ (ng : ℕ) (gr : GridNodes ng), GridFits gr h₀ (CT * K) → ∀ j ≤ ng,
        (toStageObs ((e.withCell cc').withNcp ncp) gr K G₀).excess k (clockTime gr j)
          (2 * Cpad * K) ≤ (boxScale K)⁻¹ ^ 10 + η) := by
    intro k
    by_cases hk : startIndex K ≤ k ∧ k ≤ topIndex (CT * K)
    · obtain ⟨h₀, hh₀, h⟩ := hn₀ k hk.1 hk.2 cc' hmass hinc hbud ncp (hncp' k hk.2)
      exact ⟨h₀, hh₀, fun _ _ => h⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose h₀k hpos hh using hmesh
  obtain ⟨k₀, -, hmin⟩ := Finset.exists_min_image (Finset.range (topIndex (CT * K) + 1)) h₀k
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨h₀k k₀, hpos k₀, fun ng gr hfit k hk1 hk2 j hj => ?_⟩
  exact hh k hk1 hk2 ng gr (gridFits_mono hfit.1
    (hmin k (Finset.mem_range.2 (Nat.lt_succ_of_le hk2)))) j hj

/-- (45.8) for the matched pair: `n₀` before the law index. -/
theorem pad_bound'' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Cin Cbox CHG G₀ : ℝ) (hCin : 0 < Cin)
    (hCbox : 0 < Cbox) (hG₀ : 500 ≤ G₀) :
    ∃ Cpad₀ : ℝ, 0 < Cpad₀ ∧ ∀ {In : ℝ → ℝ → Type}
      (Xb : (M CT CN : ℝ) → In M CN → Experiment)
      (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M))
      (Kof : (M CN : ℝ) → In M CN → ℝ)
      (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
      (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ),
      SplitInputs χ Xb Cof Kof eps Adm CHG κc → ScaleBand Kof Adm cK CK → 0 < cK →
      ∀ Cpad : ℝ, Cpad₀ ≤ Cpad →
        PadBound (maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox))
          Kof Adm (fun _ _ _ _ => True) Cpad := by
  obtain ⟨C, hC, hsingle⟩ := pb_single' hχ
  refine ⟨C * Cbox / 2, by positivity, ?_⟩
  intro In Xb Cof Kof eps Adm κc cK CK hin hband hcK Cpad hCpad
  unfold PadBound
  intro CT CN hCT hCN
  obtain ⟨K₁, hK₁1, hK₁⟩ := pb_error_small (C := C) (Cin := Cin) (CT := CT) (G₀ := G₀) hC hCin
    hCT hG₀
  obtain ⟨K₂, hK₂1, hK₂⟩ := pb_scale_facts G₀ hCT
  obtain ⟨M₁, hM₁⟩ := hin.chi CT CN hCT hCN
  obtain ⟨M₂, hM₂⟩ := hin.mass CT CN hCT hCN
  obtain ⟨M₃, hM₃⟩ := hin.clock CT CN hCT hCN
  obtain ⟨M₄, hM₄⟩ := hin.side CT CN hCT hCN
  obtain ⟨M₅, hM₅⟩ := hin.incident CT CN hCT hCN
  obtain ⟨M₆, hM₆⟩ := hin.accuracy 11 CT CN hCT hCN
  obtain ⟨M₇, hM₇⟩ := hband
  obtain ⟨M₈, hM₈⟩ := pb_ratio_large cK (max K₁ K₂) hcK
  have hev : ∀ᶠ M : ℝ in atTop, M₁ ≤ M ∧ M₂ ≤ M ∧ M₃ ≤ M ∧ M₄ ≤ M ∧ M₅ ≤ M ∧ M₆ ≤ M ∧
      M₇ ≤ M ∧ M₈ ≤ M ∧ C ≤ M ∧ CK ≤ M ∧ Real.exp 1 ≤ M := by
    filter_upwards [eventually_ge_atTop M₁, eventually_ge_atTop M₂, eventually_ge_atTop M₃,
      eventually_ge_atTop M₄, eventually_ge_atTop M₅, eventually_ge_atTop M₆,
      eventually_ge_atTop M₇, eventually_ge_atTop M₈, eventually_ge_atTop C,
      eventually_ge_atTop CK, eventually_ge_atTop (Real.exp 1)] with M h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM x hadm _ η hη => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hM₀ M hM
  -- the facts that read no law, at the pair `(x, 1)`
  have hadm1 : Adm M CN x ∧ 1 ≤ 1 := ⟨hadm, le_rfl⟩
  obtain ⟨hχe, hMpos⟩ := hM₁ M h1 (x, 1) hadm1
  obtain ⟨hτ0, hτT⟩ := hM₃ M h3 (x, 1) hadm1
  obtain ⟨hN1, -⟩ := hM₄ M h4 (x, 1) hadm1
  obtain ⟨hε0, hε⟩ := hM₆ M h6 (x, 1) hadm1
  obtain ⟨hKlo, hKhi⟩ := hM₇ M h7 CN x hadm
  have hKbig : max K₁ K₂ ≤ Kof M CN x := (hM₈ M h8).trans hKlo
  have hK1 : K₁ ≤ Kof M CN x := (le_max_left _ _).trans hKbig
  have hK2 : K₂ ≤ Kof M CN x := (le_max_right _ _).trans hKbig
  have hKge1 : 1 ≤ Kof M CN x := hK₁1.trans hK1
  have hK0 : 0 < Kof M CN x := by linarith
  obtain ⟨hT2, hl0, hexp, hLN⟩ := hK₂ _ hK2
  have hLN' : ∀ k : ℕ, k ≤ topIndex (CT * Kof M CN x) →
      boxScale (Kof M CN x) ^ G₀ * 2 ^ k ≤ ((Xb M CT CN x).N : ℝ) := fun k hk => by
    refine (hLN k hk).trans (le_trans (Real.exp_le_exp.2 ?_) hN1)
    exact mul_le_mul_of_nonneg_right (by linarith) hK0.le
  obtain ⟨n₀, hn₀⟩ := hsingle Cin Cbox G₀ CT Cpad (Kof M CN x) (eps M CT CN x) (κc M CN x) 1
    (Real.log M) (Xb M CT CN x) hCin hCbox (by linarith) hχe hMpos one_pos hτ0 hτT hK0 hT2 hε0
    (hexp _ hε) hl0 hLN'
    (hK₁ _ hK1 (eps M CT CN x) (Real.exp (-(201 * Real.log M ^ 4))) hε0 hε
      (pb_box_term h9 h10 h11 hKge1 hKhi)) hCpad η hη
  refine ⟨max n₀ 1, fun ncp hncp => ?_⟩
  have hncp0 : n₀ ≤ ncp := (le_max_left _ _).trans hncp
  have hncp1 : 1 ≤ ncp := (le_max_right _ _).trans hncp
  by_cases hB : splitBudget Xb Cof Kof Cin Cbox M CT CN x ncp
  · have hadmn : Adm M CN x ∧ 1 ≤ ncp := ⟨hadm, hncp1⟩
    obtain ⟨h₀, hh₀, hmain⟩ := hn₀ (Cof M CT CN x ncp) (hM₂ M h2 (x, ncp) hadmn)
      (hM₅ M h5 (x, ncp) hadmn) hB ncp hncp0
    refine ⟨h₀, hh₀, fun ng gr hgr k hk1 hk2 j hj => ?_⟩
    have hon : maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox) M CT CN x
        ncp ng gr = toStageObs (((Xb M CT CN x).withCell (Cof M CT CN x ncp)).withNcp ncp) gr
          (Kof M CN x) G₀ := ite_eq_left ⟨hncp1, hB⟩
    rw [hon]
    exact hmain ng gr hgr k hk1 hk2 j hj
  · refine ⟨1, one_pos, fun ng gr _ k _ _ j _ => ?_⟩
    have hoff : maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox) M CT CN x
        ncp ng gr = ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩ :=
      ite_eq_right fun h => hB h.2
    rw [hoff]
    have : 0 ≤ (boxScale (Kof M CN x))⁻¹ ^ 10 :=
      pow_nonneg (inv_nonneg.2 (Real.exp_pos _).le) _
    exact add_nonneg this hη.le

end PadBoundPrime

end Anderson2D.Variation
