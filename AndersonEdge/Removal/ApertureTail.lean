module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.SphereDrift
public import Anderson2D.Profiles.Retained
public import Anderson2D.Profiles.ApertureTail

/-!
# The Doob decomposition of the sphere test and its tail

The retained observables of §55.1 [sub:entropy-1] on the clock grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Kernels, rows and sphere tests -/

section AtKernel

/-- `x ↦ X_x` is continuous. -/
private theorem apt_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

/-- The fundamental domain is measurable. -/
private theorem apt_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The restriction of the volume to the fundamental domain is finite. -/
private theorem apt_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- `λ_R` is jointly continuous for `R > 0`. -/
private theorem apt_lam_cont {N : ℕ} {R : ℝ} (hR : 0 < R) :
    Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R q.1 q.2 := by
  unfold sphereLam lamRaw
  have := apt_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

/-- `λ_R` is symmetric. -/
private theorem apt_lam_symm {N : ℕ} (R : ℝ) (x y : ℝ × ℝ) :
    sphereLam N R x y = sphereLam N R y x := by
  unfold sphereLam lamRaw
  rw [norm_sub_rev]

/-- `0 ≤ λ_R ≤ c_R² · 4/R²`. -/
private theorem apt_lam_bound {N : ℕ} {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ sphereLam N R x y ∧ sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2

/-- `∫_y λ_R(x, y) = 1` on the fundamental domain. -/
private theorem apt_lam_int2 {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    ∫ y in torusBox N, sphereLam N R x y = 1 := by
  simp only [apt_lam_symm R x]
  exact sphereLam_integral N hR x

/-- `P_n` is jointly measurable, takes values in `[0, 4c_1²]` and has unit mass in its second
variable. -/
private theorem apt_kerP (N : ℕ) [NeZero N] (n : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n q.1 q.2) ∧
      (∀ x z, 0 ≤ kerP N n x z ∧ kerP N n x z ≤ sphereC N 1 ^ 2 * 4) ∧
      ∀ x, ∫ z in torusBox N, kerP N n x z = 1 := by
  have := apt_box_finite N
  induction n with
  | zero =>
    refine ⟨(apt_lam_cont one_pos).measurable, fun x z => ?_, fun x => ?_⟩
    · have := apt_lam_bound (N := N) one_pos x z
      simpa [kerP] using this
    · simpa [kerP] using apt_lam_int2 (N := N) one_pos x
  | succ n ih =>
    obtain ⟨hm, hb, hi⟩ := ih
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hFm : Measurable fun r : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) r.1.1 r.2 * kerP N n r.2 r.1.2 :=
      ((apt_lam_cont hR).measurable.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hm.comp (measurable_snd.prodMk measurable_fst.snd))
    have hkb : ∀ x z, 0 ≤ kerP N (n + 1) x z ∧ kerP N (n + 1) x z ≤ sphereC N 1 ^ 2 * 4 := by
      intro x z
      have hK : kerP N (n + 1) x z =
          ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z := rfl
      refine ⟨?_, ?_⟩
      · rw [hK]
        exact setIntegral_nonneg (apt_box_meas N) fun y _ =>
          mul_nonneg (apt_lam_bound hR x y).1 (hb y z).1
      · rw [hK]
        have hint : IntegrableOn (fun y => sphereLam N (2 ^ (n + 1)) x y) (torusBox N) :=
          Integrable.of_bound ((apt_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2)) (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (apt_lam_bound hR x y).1]
              exact (apt_lam_bound hR x y).2)
        calc ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
            ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * (sphereC N 1 ^ 2 * 4) := by
              refine setIntegral_mono_on ?_ (hint.mul_const _) (apt_box_meas N) fun y _ =>
                mul_le_mul_of_nonneg_left (hb y z).2 (apt_lam_bound hR x y).1
              refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 *
                (4 / (2 ^ (n + 1)) ^ 2) * (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun y => ?_)
              · exact (((apt_lam_cont hR).measurable.comp
                  (measurable_const.prodMk measurable_id)).mul
                  (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (apt_lam_bound hR x y).1
                  (hb y z).1)]
                exact mul_le_mul (apt_lam_bound hR x y).2 (hb y z).2 (hb y z).1
                  (le_trans (apt_lam_bound hR x y).1 (apt_lam_bound hR x y).2)
          _ = sphereC N 1 ^ 2 * 4 := by rw [integral_mul_const, apt_lam_int2 hR, one_mul]
    refine ⟨?_, hkb, fun x => ?_⟩
    · have := hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))
      exact this.measurable
    · have hint : Integrable (Function.uncurry fun z y =>
          sphereLam N (2 ^ (n + 1)) x y * kerP N n y z)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) := by
        refine Integrable.of_bound ?_ (sphereC N (2 ^ (n + 1)) ^ 2 * (4 / (2 ^ (n + 1)) ^ 2) *
          (sphereC N 1 ^ 2 * 4)) (ae_of_all _ fun r => ?_)
        · exact (((apt_lam_cont hR).measurable.comp
            (measurable_const.prodMk measurable_snd)).mul
            (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖sphereLam N (2 ^ (n + 1)) x r.2 * kerP N n r.2 r.1‖ ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (apt_lam_bound hR x r.2).1
            (hb r.2 r.1).1)]
          exact mul_le_mul (apt_lam_bound hR x r.2).2 (hb r.2 r.1).2 (hb r.2 r.1).1
            (le_trans (apt_lam_bound hR x r.2).1 (apt_lam_bound hR x r.2).2)
      change ∫ z in torusBox N, ∫ y in torusBox N,
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
      rw [integral_integral_swap hint]
      simp only [integral_const_mul, hi, mul_one]
      exact apt_lam_int2 hR x

/-- Convolution with `P_{n−1}` preserves nonnegativity. -/
private theorem apt_convPrev_nonneg {N : ℕ} [NeZero N] {u : ℝ × ℝ → ℝ} (hu : ∀ y, 0 ≤ u y)
    (n : ℕ) (x : ℝ × ℝ) : 0 ≤ convPrev N n u x := by
  cases n with
  | zero => exact hu x
  | succ k =>
    exact setIntegral_nonneg (apt_box_meas N) fun y _ =>
      mul_nonneg ((apt_kerP N k).2.1 x y).1 (hu y)

/-- Convolution with `P_{n−1}` preserves a pointwise upper bound. -/
private theorem apt_convPrev_le {N : ℕ} [NeZero N] {u : ℝ × ℝ → ℝ} {B : ℝ} (hu : ∀ y, 0 ≤ u y)
    (hB : ∀ y, u y ≤ B) (n : ℕ) (x : ℝ × ℝ) : convPrev N n u x ≤ B := by
  cases n with
  | zero => exact hB x
  | succ k =>
    obtain ⟨-, hb, hint⟩ := apt_kerP N k
    have := apt_box_finite N
    have hi1 : Integrable (fun y => kerP N k x y) (volume.restrict (torusBox N)) :=
      Integrable.of_integral_ne_zero (by rw [hint x]; exact one_ne_zero)
    calc convPrev N (k + 1) u x = ∫ y in torusBox N, kerP N k x y * u y := rfl
      _ ≤ ∫ y in torusBox N, kerP N k x y * B :=
          integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (hb x y).1 (hu y))
            (hi1.mul_const B) (ae_of_all _ fun y => mul_le_mul_of_nonneg_left (hB y) (hb x y).1)
      _ = B := by rw [integral_mul_const, hint x, one_mul]

/-- Convolution with `P_{n−1}` of the zero function vanishes. -/
private theorem apt_convPrev_zero (N n : ℕ) (x : ℝ × ℝ) :
    convPrev N n (fun _ => 0) x = 0 := by
  cases n <;> simp [convPrev]

end AtKernel

section AtRows

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `‖Σ_k W_{ik}(X_k − X_i)‖² ≤ α_i d_i`. -/
private theorem apt_cent_le {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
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
private theorem apt_rowEn_nonneg {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) (X : ι → F) (i : ι) :
    0 ≤ rowEn W X i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hW i k) (sq_nonneg _)

omit [InnerProductSpace ℝ F] in
/-- `d_i ≤ B α_i` when all squared distances are at most `B`. -/
private theorem apt_rowEn_le_alpha {W : ι → ι → ℝ} (hW : ∀ j k, 0 ≤ W j k) {X : ι → F} {B : ℝ}
    (hX : ∀ j k, ‖X j - X k‖ ^ 2 ≤ B) (i : ι) : rowEn W X i ≤ B * wAlpha W i := by
  unfold rowEn wAlpha
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hX i k) (hW i k)

end AtRows

section AtSphere

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `x ↦ f_{R,x}(i)` is continuous. -/
private theorem apt_sphereTest_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := apt_chordVec_cont N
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
private theorem apt_sphere_dist {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) (x : ℝ × ℝ) (i j : Site N) :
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
private theorem apt_rowZ_le {S : Matrix (Site N) (Site N) ℂ} (R : ℝ) (y : ℝ × ℝ) (i : Site N) :
    0 ≤ rowZ (scatW S) (sphereTest N R y) i ∧
      rowZ (scatW S) (sphereTest N R y) i ≤ rowEn (scatW S) (sphereTest N R y) i := by
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hα : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => hW i k
  have hE := apt_rowEn_nonneg hW (sphereTest N R y) i
  unfold rowZ
  refine ⟨div_nonneg (sq_nonneg _) hα, ?_⟩
  rcases hα.eq_or_lt with h | h
  · rw [← h, div_zero]; exact hE
  · rw [div_le_iff₀ h]
    have := apt_cent_le hW (sphereTest N R y) i
    linarith

/-- `d_i ≤ 64 α_i` for the sphere test at `0 < R ≤ N`. -/
private theorem apt_rowEn_le {S : Matrix (Site N) (Site N) ℂ} {R : ℝ} (hR : 0 < R)
    (hRN : R ≤ N) (y : ℝ × ℝ) (i : Site N) :
    rowEn (scatW S) (sphereTest N R y) i ≤ 64 * scatAlpha S i :=
  apt_rowEn_le_alpha (fun _ _ => sq_nonneg _) (fun j k => apt_sphere_dist hR hRN y j k) i

end AtSphere

section AtScatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each row of a unitary matrix has `Σ_j |S_{ij}|² = 1`. -/
private theorem apt_unitary_row {S : Matrix ι ι ℂ} (hS : S ∈ Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `α_i ≤ 4` for a unitary matrix. -/
private theorem apt_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ Matrix.unitaryGroup ι ℂ) (x : ι) :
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
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, apt_unitary_row hS x, h2]
    _ = 4 := by norm_num

end AtScatter

section AtTest

variable {N : ℕ} [NeZero N]

/-- `0 ≤ Q_l ≤ 256 N²` for a unitary matrix and `R_l ≤ N`. -/
private theorem apt_testQ_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ N) (x : ℝ × ℝ) :
    0 ≤ testQ (scatW S) l x ∧ testQ (scatW S) l x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ l := by positivity
  have hW : ∀ j k, 0 ≤ scatW S j k := fun j k => sq_nonneg _
  have hu0 : ∀ y, 0 ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ l) y) i := fun y =>
    Finset.sum_nonneg fun i _ => apt_rowEn_nonneg hW _ i
  refine ⟨apt_convPrev_nonneg hu0 l x, apt_convPrev_le hu0 (fun y => ?_) l x⟩
  calc ∑ i, rowEn (scatW S) (sphereTest N (2 ^ l) y) i ≤ ∑ i, 64 * scatAlpha S i :=
        Finset.sum_le_sum fun i _ => apt_rowEn_le hR hl y i
    _ ≤ ∑ _i : Site N, 64 * 4 :=
        Finset.sum_le_sum fun i _ => by linarith [apt_alpha_le hS i]
    _ = 256 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- `Z_l ≥ 0` over every set of rows. -/
private theorem apt_testZ_nonneg (S : Matrix (Site N) (Site N) ℂ) (sel : Finset (Site N))
    (l : ℕ) (x : ℝ × ℝ) : 0 ≤ testZ (scatW S) sel l x :=
  apt_convPrev_nonneg (fun y => Finset.sum_nonneg fun i _ => (apt_rowZ_le _ y i).1) l x

/-- `P_l ∗ d_• ≥ 0`. -/
private theorem apt_Pd_nonneg (S : Matrix (Site N) (Site N) ℂ) (l : ℕ) (x : ℝ × ℝ) :
    0 ≤ ∑ r, kerP N l x (siteEmb r) * rowEn (scatW S) (siteVec N) r :=
  Finset.sum_nonneg fun r _ => mul_nonneg ((apt_kerP N l).2.1 x _).1
    (apt_rowEn_nonneg (fun _ _ => sq_nonneg _) _ r)

omit [NeZero N] in
/-- `W(1) = 0`. -/
private theorem apt_scatW_one : scatW (1 : Matrix (Site N) (Site N) ℂ) = 0 := by
  funext i j
  simp [scatW]

/-- `Σ_x α_x ≤ 4N²` for a unitary matrix on the torus of side `N`. -/
private theorem apt_alphaSum_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) : ∑ x, scatAlpha S x ≤ 4 * (N : ℝ) ^ 2 := by
  calc ∑ x, scatAlpha S x ≤ ∑ _x : Site N, (4 : ℝ) :=
        Finset.sum_le_sum fun x _ => apt_alpha_le hS x
    _ = 4 * (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

/-- `0 ≤ Z_n ≤ 256 N²` for the sphere variation of a unitary matrix over any row set. -/
private theorem apt_testZ_bounds {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Site N) ℂ) {n : ℕ} (hn : (2 : ℝ) ^ n ≤ N)
    (sel : Finset (Site N)) (x : ℝ × ℝ) :
    0 ≤ testZ (scatW S) sel n x ∧ testZ (scatW S) sel n x ≤ 256 * (N : ℝ) ^ 2 := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hu0 : ∀ y, 0 ≤ ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i := fun y =>
    Finset.sum_nonneg fun i _ => (apt_rowZ_le (S := S) _ y i).1
  refine ⟨apt_convPrev_nonneg hu0 n x, ?_⟩
  have hb : ∀ y, ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i ≤ 256 * (N : ℝ) ^ 2 :=
    fun y => by
      calc ∑ i ∈ sel, rowZ (scatW S) (sphereTest N (2 ^ n) y) i
          ≤ ∑ i, rowZ (scatW S) (sphereTest N (2 ^ n) y) i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => (apt_rowZ_le (S := S) _ y i).1
        _ ≤ ∑ i, rowEn (scatW S) (sphereTest N (2 ^ n) y) i :=
            Finset.sum_le_sum fun i _ => (apt_rowZ_le (S := S) _ y i).2
        _ ≤ ∑ i, 64 * scatAlpha S i := Finset.sum_le_sum fun i _ => apt_rowEn_le hR hn y i
        _ = 64 * ∑ i, scatAlpha S i := by rw [Finset.mul_sum]
        _ ≤ 64 * (4 * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (apt_alphaSum_le hS) (by norm_num)
        _ = 256 * (N : ℝ) ^ 2 := by ring
  exact apt_convPrev_le hu0 hb n x

end AtTest

/-! ### Measurability in the state and on the clock grid -/

section AtMeas

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

/-- Convolution with `P_{n−1}` is jointly measurable in a parameter and the point. -/
private theorem apt_conv_meas (n : ℕ) {u : X → ℝ × ℝ → ℝ}
    (hu : Measurable fun p : X × (ℝ × ℝ) => u p.1 p.2) :
    Measurable fun p : X × (ℝ × ℝ) => convPrev N n (u p.1) p.2 := by
  cases n with
  | zero => exact hu
  | succ n =>
    have hF : Measurable fun r : (X × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n r.1.2 r.2 * u r.1.1 r.2 :=
      ((apt_kerP N n).1.comp (measurable_fst.snd.prodMk measurable_snd)).mul
        (hu.comp (measurable_fst.fst.prodMk measurable_snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

omit [NeZero N] in
/-- The weights `W_{ik}` of a family of matrices with measurable entries are measurable. -/
private theorem apt_W_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (i k : Site N) :
    Measurable fun a => scatW (S a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hS i k).sub measurable_const).norm.pow_const 2

/-- The row quantity `Z_i` of the sphere test is jointly measurable in the matrix parameter and
the point. -/
private theorem apt_rowZ_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable fun p : X × (ℝ × ℝ) => rowZ (scatW (S p.1)) (sphereTest N R p.2) i := by
  unfold rowZ
  refine Measurable.div ?_ ?_
  · unfold rowCent
    refine (Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2
    exact ((apt_W_meas hS i k).comp measurable_fst).smul
      (((apt_sphereTest_cont N R k).sub (apt_sphereTest_cont N R i)).measurable.comp
        measurable_snd)
  · unfold wAlpha
    exact Finset.measurable_sum _ fun k _ => (apt_W_meas hS i k).comp measurable_fst

/-- The row energy `d_i` of the sphere test is jointly measurable in the matrix parameter and
the point. -/
private theorem apt_rowEn_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (R : ℝ) (i : Site N) :
    Measurable fun p : X × (ℝ × ℝ) => rowEn (scatW (S p.1)) (sphereTest N R p.2) i := by
  unfold rowEn
  refine Finset.measurable_sum _ fun k _ => ?_
  have hc : Continuous fun y : ℝ × ℝ => ‖sphereTest N R y i - sphereTest N R y k‖ ^ 2 :=
    ((apt_sphereTest_cont N R i).sub (apt_sphereTest_cont N R k)).norm.pow 2
  exact ((apt_W_meas hS i k).comp measurable_fst).mul (hc.measurable.comp measurable_snd)

/-- `Q_l(x)` is measurable in the matrix parameter. -/
private theorem apt_testQ_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (l : ℕ) (x : ℝ × ℝ) :
    Measurable fun a => testQ (scatW (S a)) l x := by
  have hu : Measurable fun p : X × (ℝ × ℝ) =>
      ∑ i, rowEn (scatW (S p.1)) (sphereTest N (2 ^ l) p.2) i :=
    Finset.measurable_sum _ fun i _ => apt_rowEn_meas hS _ i
  have h := (apt_conv_meas (N := N) l
    (u := fun a y => ∑ i, rowEn (scatW (S a)) (sphereTest N (2 ^ l) y) i) hu).comp
    (measurable_id.prodMk (measurable_const (a := x)))
  exact h

/-- `P_l ∗ d_•(x)` is measurable in the matrix parameter. -/
private theorem apt_Pd_meas {S : X → Matrix (Site N) (Site N) ℂ}
    (hS : ∀ i k, Measurable fun a => S a i k) (l : ℕ) (x : ℝ × ℝ) :
    Measurable fun a => ∑ r, kerP N l x (siteEmb r) * rowEn (scatW (S a)) (siteVec N) r := by
  refine Finset.measurable_sum _ fun r _ => measurable_const.mul ?_
  unfold rowEn
  exact Finset.measurable_sum _ fun k _ => (apt_W_meas hS r k).mul measurable_const

/-- `F_l^*` of §55.1 [sub:entropy-1] is jointly measurable in the matrix parameter and the
point. -/
private theorem apt_retainF_meas (e : Removal)
    {S : X → Matrix (Site e.N) (Site e.N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ)
    (l : ℕ) : Measurable fun p : X × (ℝ × ℝ) => e.retainF Bs l (S p.1) p.2 := by
  have hE : ∀ i, Measurable fun a => e.physE (S a) i := fun i => by
    unfold Removal.physE rowEn scatAlpha
    exact (Finset.measurable_sum _ fun k _ => (apt_W_meas hS i k).mul measurable_const).div
      (Finset.measurable_sum _ fun k _ => apt_W_meas hS i k)
  have hu : Measurable fun p : X × (ℝ × ℝ) => ∑ i, if Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤
      e.physE (S p.1) i then rowZ (scatW (S p.1)) (sphereTest e.N (2 ^ l) p.2) i else 0 := by
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (apt_rowZ_meas hS _ i)
      measurable_const
    exact measurable_fst (measurableSet_le measurable_const (hE i))
  have h := apt_conv_meas (N := e.N) l (u := fun a y => ∑ i,
      if Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤ e.physE (S a) i then
        rowZ (scatW (S a)) (sphereTest e.N (2 ^ l) y) i else 0) hu
  convert h using 1
  funext p
  simp only [Removal.retainF, testZ, Finset.sum_filter]

/-- `F_l^*(x)` of §55.1 [sub:entropy-1] is measurable in the matrix parameter. -/
private theorem apt_retainF_meas_at (e : Removal)
    {S : X → Matrix (Site e.N) (Site e.N) ℂ} (hS : ∀ i k, Measurable fun a => S a i k) (Bs : ℝ)
    (l : ℕ) (x : ℝ × ℝ) : Measurable fun a => e.retainF Bs l (S a) x := by
  have h := (apt_retainF_meas e hS Bs l).comp (measurable_id.prodMk (measurable_const (a := x)))
  exact h

end AtMeas

section AtGen

variable {m : ℕ} {X : Type*} [MeasurableSpace X]

/-- The generator of a state function measurable in a parameter and the shifts is measurable in
the parameter and the shifts. -/
private theorem apt_gen_meas (ν : Measure ℝ) [SFinite ν]
    {Φ : X → Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hΦ : ∀ A, Measurable fun p : X × (Fin m → ℝ) => Φ p.1 A p.2) (A : Finset (Fin m)) :
    Measurable fun p : X × (Fin m → ℝ) =>
      clockGen (fun _ : Fin m => ν) (fun A y _ => Φ p.1 A y) A p.2 0 := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have h : Measurable fun q : (X × (Fin m → ℝ)) × ℝ =>
      Φ q.1.1 (insert a A) (Function.update q.1.2 a q.2) - Φ q.1.1 A q.1.2 :=
    ((hΦ _).comp (measurable_fst.fst.prodMk
      (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))).sub
      ((hΦ A).comp measurable_fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end AtGen

section AtClock

variable {m n : ℕ}

/-- The seed of node `k` is measurable for the past of every node `j ≥ k`. -/
private theorem apt_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of copy `a` on step `i` is measurable for the past of every node `j > i`. -/
private theorem apt_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (apt_seed_meas (Nat.succ_le_of_lt h)))

/-- Membership of copy `a` in the rung set at node `i` is an event of the past of every node
`j ≥ i`. -/
private theorem apt_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    apt_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift of copy `a` at node `j` is the sum over the earlier steps of the shift drawn at its
closure. -/
private theorem apt_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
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
private theorem apt_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => apt_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (apt_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (apt_coin_meas hij a (measurableSet_singleton true)).inter
    (apt_mem_rung_meas hij.le a).compl

/-- A function of the state `(A_k, y_k)` at node `k ≤ j`, measurable in the shifts, is
measurable for the past of node `j`. -/
private theorem apt_past_meas {G : Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hG : ∀ A, Measurable (G A)) {k j : ℕ} (hkj : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m =>
      G (clockRung ω k) (clockY ω k) := by
  let := clockPast (Fin 1) n m j
  have hsum : (fun ω : ClockSpace (Fin 1) n m => G (clockRung ω k) (clockY ω k)) =
      fun ω => ∑ A : Finset (Fin m), if clockRung ω k = A then G A (clockY ω k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω k) fun A => G A (clockY ω k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n m => clockY ω k :=
    (apt_y_meas k).mono (gridPast_mono hkj) le_rfl
  refine Finset.measurable_sum _ fun A _ => Measurable.ite ?_ ((hG A).comp hY) measurable_const
  have hinter : {ω : ClockSpace (Fin 1) n m | clockRung ω k = A} =
      ⋂ a, {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using apt_mem_rung_meas hkj a
  · simpa only [ha, iff_false, Set.compl_ofPred] using (apt_mem_rung_meas hkj a).compl

/-- The node times are nondecreasing in the node index. -/
private theorem apt_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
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
private theorem apt_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (apt_time_mono g (Nat.le_succ k))

/-- The steps telescope: `Σ_{k < j} h_k = s_j`. -/
private theorem apt_sum_step (g : GridNodes n) (j : ℕ) :
    ∑ k ∈ Finset.range j, clockStep g k = clockTime g j := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, clockTime, Nat.zero_le, dite_eq_left]
    exact g.time_zero.symm
  | succ j ih => rw [Finset.sum_range_succ, ih, clockStep]; ring

/-- The node times do not exceed the last node time. -/
private theorem apt_time_le_last (g : GridNodes n) (j : ℕ) : clockTime g j ≤ clockTime g n := by
  by_cases hj : j ≤ n
  · exact apt_time_mono g hj
  · have h1 : clockTime g j = g.time (Fin.last n) := dite_eq_right hj
    have h2 : clockTime g n = g.time (Fin.last n) := by
      unfold clockTime
      rw [dite_eq_left le_rfl]
      rfl
    rw [h1, h2]

/-- Every step of a grid with mesh at most `h₀` is at most `h₀`, also after the last node. -/
private theorem apt_step_le {g : GridNodes n} {h₀ T : ℝ} (hfit : GridFits g h₀ T)
    (hh₀ : 0 ≤ h₀) (k : ℕ) : clockStep g k ≤ h₀ := by
  by_cases hk : k < n
  · exact hfit.1 k hk
  · have h1 : clockTime g (k + 1) = g.time (Fin.last n) := dite_eq_right (by omega)
    have h2 : clockTime g k = g.time (Fin.last n) := by
      unfold clockTime
      split_ifs with h
      · exact congrArg g.time (Fin.ext (show k = n by omega))
      · rfl
    rw [clockStep, h1, h2, sub_self]
    exact hh₀

end AtClock

/-! ### The retained quantities along the grid -/

section Retained

variable {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]

omit [NeZero N] in
/-- `∫_{x ∈ box} g(y₀ − x) F(a, x)` is measurable in `(y₀, a)`. -/
private theorem apt_gint_meas {g : ℝ × ℝ → ℝ} (hg : Measurable g) {F : X → ℝ × ℝ → ℝ}
    (hF : Measurable fun p : X × (ℝ × ℝ) => F p.1 p.2) :
    Measurable fun q : (ℝ × ℝ) × X => ∫ x in torusBox N, g (q.1 - x) * F q.2 x := by
  have hG : Measurable fun r : ((ℝ × ℝ) × X) × (ℝ × ℝ) => g (r.1.1 - r.2) * F r.1.2 r.2 :=
    (hg.comp (measurable_fst.fst.sub measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (torusBox N))).measurable

end Retained

section RetainedGrid

variable (e : Removal) {ng : ℕ}

/-- `J_l^*(s_j)` of §55.1 [sub:entropy-1] is jointly measurable in the grid sample and the
point. -/
private theorem apt_retainJ_meas [e.IsRegular] (gr : GridNodes ng) (Bs : ℝ) (l j : ℕ) :
    Measurable fun p : e.GridΩ ng × (ℝ × ℝ) => e.retainJ gr Bs l p.1 j p.2 := by
  unfold Removal.retainJ
  exact Finset.measurable_sum _ fun k _ =>
    (apt_retainF_meas e (S := fun ω : e.GridΩ ng => e.nodeS ω k)
      (fun i j => e.nodeS_measurable k i j) Bs l).const_mul _

/-- `g_n` is measurable for every `R`. -/
private theorem apt_stageG_meas (N : ℕ) (R : ℝ) : Measurable (stageG N R) := by
  unfold stageG sphereLam lamRaw
  have := apt_chordVec_cont N
  refine measurable_const.mul (measurable_const.div ?_)
  have h : Measurable fun x : ℝ × ℝ => ‖chordVec N x - chordVec N 0‖ :=
    (Continuous.measurable (by fun_prop))
  fun_prop

/-- `g_n` is nonnegative for every `R`. -/
private theorem apt_stageG_nonneg (N : ℕ) (R : ℝ) (z : ℝ × ℝ) : 0 ≤ stageG N R z := by
  unfold stageG sphereLam lamRaw
  positivity

/-- `∫_{x ∈ box} g(y − x) = 1` for `R > 0`. -/
private theorem apt_g_mass (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    ∫ x in torusBox N, stageG N R (y - x) = 1 := by
  have h : ∀ x, stageG N R (y - x) = sphereLam N R x y := fun x => by
    rw [← sphereLam_eq_stageG, apt_lam_symm]
  simp only [h]
  exact sphereLam_integral N hR y

/-- `0 ≤ J_l^*(s_j)`, with no condition on the sample. -/
private theorem apt_retainJ_nonneg (gr : GridNodes ng) (Bs : ℝ) (l : ℕ) (ω : e.GridΩ ng)
    (j : ℕ) (x : ℝ × ℝ) : 0 ≤ e.retainJ gr Bs l ω j x := by
  unfold Removal.retainJ
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (apt_step_nonneg gr k) (apt_testZ_nonneg _ _ l x)

/-- `J_l^*(s_j)` is nondecreasing in the node. -/
private theorem apt_retainJ_mono (gr : GridNodes ng) (Bs : ℝ) (l : ℕ) (ω : e.GridΩ ng)
    (j : ℕ) (x : ℝ × ℝ) : e.retainJ gr Bs l ω j x ≤ e.retainJ gr Bs l ω (j + 1) x := by
  unfold Removal.retainJ
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (apt_step_nonneg gr j) (apt_testZ_nonneg _ _ l x))

/-- `J_l^*(s_j) ≤ 256 V s_j` at nonnegative strengths and `R_l ≤ N`. -/
private theorem apt_retainJ_le [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (gr : GridNodes ng) (Bs : ℝ) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) {ω : e.GridΩ ng}
    (hω : ∀ x, 0 ≤ e.str ω.1 x) (j : ℕ) (x : ℝ × ℝ) :
    e.retainJ gr Bs l ω j x ≤ 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by
  have hF : ∀ k, e.retainF Bs l (e.nodeS ω k) x ≤ 256 * (e.N : ℝ) ^ 2 := fun k =>
    (apt_testZ_bounds (e.state_unitary hτ0 hτ1 hω (clockRung ω.2 k) (clockY ω.2 k)).1
      hl _ x).2
  unfold Removal.retainJ
  calc ∑ k ∈ Finset.range j, clockStep gr k * e.retainF Bs l (e.nodeS ω k) x
      ≤ ∑ k ∈ Finset.range j, clockStep gr k * (256 * (e.N : ℝ) ^ 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hF k) (apt_step_nonneg gr k)
    _ = 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by
        rw [← Finset.sum_mul, apt_sum_step]; ring

/-- `0 ≤ A_n(s_j, y)`, with no condition on the sample. -/
private theorem apt_retainA_nonneg (gr : GridNodes ng) (Bs G₀ : ℝ) (n : ℕ) (ω : e.GridΩ ng)
    (j : ℕ) (y : ℝ × ℝ) : 0 ≤ e.retainA gr Bs G₀ n ω j y :=
  setIntegral_nonneg (apt_box_meas e.N) fun x _ =>
    mul_nonneg (apt_stageG_nonneg _ _ _) (apt_retainJ_nonneg e gr Bs n ω j x)

/-- `J_l^*(s_j)` is measurable in the point at a fixed sample. -/
private theorem apt_retainJ_meas_x [e.IsRegular] (gr : GridNodes ng) (Bs : ℝ) (l j : ℕ)
    (ω : e.GridΩ ng) : Measurable fun x : ℝ × ℝ => e.retainJ gr Bs l ω j x := by
  have h2 : Measurable fun x : ℝ × ℝ => (ω, x) := measurable_const.prodMk measurable_id
  have h1 := apt_retainJ_meas e gr Bs l j
  have h3 := h1.comp h2
  exact h3

/-- `A_n(s_j, y) ≤ 256 V s_j`. -/
private theorem apt_retainA_le [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (gr : GridNodes ng) {Bs G₀ : ℝ} {n : ℕ} (hR : 0 < Bs ^ G₀ * 2 ^ n)
    (hn : (2 : ℝ) ^ n ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ e.str ω.1 x) (j : ℕ)
    (y : ℝ × ℝ) : e.retainA gr Bs G₀ n ω j y ≤ 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by
  have hmass := apt_g_mass e.N hR y
  have hbox := apt_box_finite e.N
  have hgi : Integrable (fun x => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x))
      (volume.restrict (torusBox e.N)) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  have hg0 : ∀ x, 0 ≤ stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) := fun x => apt_stageG_nonneg _ _ _
  unfold Removal.retainA
  calc ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) * e.retainJ gr Bs n ω j x
      ≤ ∫ x in torusBox e.N, stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) *
          (256 * (e.N : ℝ) ^ 2 * clockTime gr j) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun x => mul_nonneg (hg0 x) (apt_retainJ_nonneg e gr Bs n ω j x))
          (hgi.mul_const _)
          (ae_of_all _ fun x => mul_le_mul_of_nonneg_left
            (apt_retainJ_le e hτ0 hτ1 gr Bs hn hω j x) (hg0 x))
    _ = 256 * (e.N : ℝ) ^ 2 * clockTime gr j := by rw [integral_mul_const, hmass, one_mul]

/-- `A_n(s_j, y) ≤ A_n(s_{j+1}, y)`. -/
private theorem apt_retainA_mono [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (gr : GridNodes ng) {Bs G₀ : ℝ} {n : ℕ} (hR : 0 < Bs ^ G₀ * 2 ^ n)
    (hn : (2 : ℝ) ^ n ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ e.str ω.1 x) (j : ℕ)
    (y : ℝ × ℝ) : e.retainA gr Bs G₀ n ω j y ≤ e.retainA gr Bs G₀ n ω (j + 1) y := by
  have hmass := apt_g_mass e.N hR y
  have hbox := apt_box_finite e.N
  have hgi : Integrable (fun x => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x))
      (volume.restrict (torusBox e.N)) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  have hg0 : ∀ x, 0 ≤ stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) := fun x => apt_stageG_nonneg _ _ _
  have hJm := apt_retainJ_meas_x e gr Bs n (j + 1) ω
  have hgm : Measurable fun x : ℝ × ℝ => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) := by
    have h2 : Measurable fun x : ℝ × ℝ => y - x := measurable_const.sub measurable_id
    exact (apt_stageG_meas _ _).comp h2
  have hint : Integrable (fun x => stageG e.N (Bs ^ G₀ * 2 ^ n) (y - x) *
      e.retainJ gr Bs n ω (j + 1) x) (volume.restrict (torusBox e.N)) := by
    refine Integrable.mono' (hgi.mul_const (256 * (e.N : ℝ) ^ 2 * clockTime gr (j + 1)))
      (hgm.mul hJm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 x) (apt_retainJ_nonneg e gr Bs n ω _ x))]
    exact mul_le_mul_of_nonneg_left (apt_retainJ_le e hτ0 hτ1 gr Bs hn hω _ x) (hg0 x)
  unfold Removal.retainA
  exact integral_mono_of_nonneg
    (ae_of_all _ fun x => mul_nonneg (hg0 x) (apt_retainJ_nonneg e gr Bs n ω j x)) hint
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (apt_retainJ_mono e gr Bs n ω j x) (hg0 x))

end RetainedGrid

/-- `A_n(s_j, y)` of §56 [sec:decay] is jointly measurable in the centre and the grid sample. -/
theorem apertureTail_retainA_measurable (e : Removal) [e.IsRegular] {ng : ℕ} (gr : GridNodes ng)
    (Bs G₀ : ℝ) (n j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => e.retainA gr Bs G₀ n p.2 j p.1 := by
  unfold Removal.retainA
  exact apt_gint_meas (apt_stageG_meas e.N _) (F := fun ω x => e.retainJ gr Bs n ω j x)
    (apt_retainJ_meas e gr Bs n j)

/-- `0 ≤ A_n(s_j) ≤ 256 V s_j`, and `A_n` of §56 [sec:decay] is nondecreasing along the nodes, at
nonnegative strengths. -/
theorem apertureTail_retainA_bounds (e : Removal) [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    {ng : ℕ} (gr : GridNodes ng) {Bs : ℝ} (hBs : 0 < Bs) (G₀ : ℝ) {n : ℕ}
    (hn : (2 : ℝ) ^ n ≤ e.N) {ω : e.GridΩ ng} (hω : ∀ x, 0 ≤ e.str ω.1 x) (j : ℕ) (y : ℝ × ℝ) :
    0 ≤ e.retainA gr Bs G₀ n ω j y ∧
      e.retainA gr Bs G₀ n ω j y ≤ 256 * (e.N : ℝ) ^ 2 * clockTime gr j ∧
      e.retainA gr Bs G₀ n ω j y ≤ e.retainA gr Bs G₀ n ω (j + 1) y := by
  have hR : 0 < Bs ^ G₀ * 2 ^ n := mul_pos (Real.rpow_pos_of_pos hBs G₀) (by positivity)
  exact ⟨apt_retainA_nonneg e gr Bs G₀ n ω j y, apt_retainA_le e hτ0 hτ1 gr hR hn hω j y,
    apt_retainA_mono e hτ0 hτ1 gr hR hn hω j y⟩

/-! ### Singular samples and closure probabilities -/

section AtDich

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The argument of the resolvent applied to a vector. -/
private theorem apt_arg_mulVec (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ) (τ : ℝ)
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

/-- Singularity of the argument does not depend on the closed copies and their shifts: a
kernel vector vanishes on the sites of positive strength. -/
private theorem apt_dichotomy {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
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
  simp only [smul_eq_mul, ofReal_zero, mul_zero, zero_mul, sub_zero, sub_im, him', mul_im,
    ofReal_re, ofReal_im, add_zero, sub_self, I_re, I_im, one_mul, zero_add, zero_sub, zero_im,
    neg_eq_zero] at h1
  have hsum : ∑ x, physAbsorb σ τ A₁ x * ‖v x‖ ^ 2 = 0 := by rw [hTdef]; linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)] at hsum
  have hz : ∀ x, σ x = 0 ∨ v x = 0 := by
    intro x
    have := hsum x (Finset.mem_univ x)
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl ((mul_eq_zero.1 h).resolve_right (ht A₁ x).ne')
    · exact Or.inr (by simpa using h)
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
  rw [apt_arg_mulVec, hloc] at h1x
  rw [apt_arg_mulVec, hloc]
  exact h1x

/-- A singular argument gives `G = 0` and `S = 1`. -/
private theorem apt_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]
    exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

omit [NeZero N] in
/-- `p_i ≤ 1/32` once `32 ≤ n_cp τ`. -/
private theorem apt_copyP_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    (hp : 32 ≤ (ncp : ℝ) * τ) (A : Finset (Site N × Fin ncp)) (i : Site N) :
    copyP τ A i ≤ 1 / 32 := by
  have hn : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 ≤ copyBeta τ ncp := div_nonneg (by linarith) hn.le
  have hT : τ ≤ copyT τ A i :=
    le_add_of_nonneg_right (mul_nonneg hβ (Nat.cast_nonneg _))
  have h1 : copyP τ A i ≤ copyBeta τ ncp / τ := div_le_div_of_nonneg_left hβ hτ0 hT
  have h2 : copyBeta τ ncp / τ ≤ 1 / ((ncp : ℝ) * τ) := by
    unfold copyBeta
    rw [div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : 1 / ((ncp : ℝ) * τ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) hp
  linarith

end AtDich

section AtRelabel

variable (e : Removal)

/-- The copy labels of `A ∪ {c}` are those of `A` with the label of `c`. -/
private theorem apt_closed_insert (A : Finset (Fin e.m)) (c : Fin e.m) :
    e.closed (insert c A) = insert (e.lab.symm c) (e.closed A) := by
  simp [Removal.closed, Finset.map_insert]

/-- An open clock index has an open copy label. -/
private theorem apt_not_mem_closed {A : Finset (Fin e.m)} {c : Fin e.m} (hc : c ∉ A) :
    e.lab.symm c ∉ e.closed A := by
  simp only [Removal.closed, Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
  intro a ha hac
  exact hc (e.lab.symm.injective hac ▸ ha)

/-- The open labels of a clock set are the open copy labels after relabelling. -/
private theorem apt_open_map (A : Finset (Fin e.m)) :
    Finset.univ \ e.closed A = Aᶜ.map e.lab.symm.toEmbedding := by
  ext c
  simp only [Removal.closed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.coe_toEmbedding, Finset.mem_compl]
  constructor
  · intro h
    exact ⟨e.lab c, fun hc => h ⟨e.lab c, hc, by simp⟩, by simp⟩
  · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    rw [e.lab.symm.injective hba] at hb
    exact ha hb

/-- The clock generator of a function of the closed labels and their shifts is the copy
generator after relabelling. -/
private theorem apt_gen_relabel (ν : Measure ℝ) (Φ : Finset e.Lab → (e.Lab → ℝ) → ℝ)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (s : ℝ) :
    clockGen (fun _ => ν) (fun A y _ => Φ (e.closed A) (y ∘ e.lab)) A y s =
      physGen ν Φ (e.closed A) (y ∘ e.lab) := by
  unfold clockGen physGen
  rw [apt_open_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ z, Function.update y a z ∘ e.lab =
      Function.update (y ∘ e.lab) (e.lab.symm a) z := fun z =>
    Function.update_comp_equiv y e.lab a z
  simp only [apt_closed_insert, h2, Equiv.coe_toEmbedding]

/-- The clock squared rate of a function of the closed labels and their shifts is the copy
squared rate after relabelling. -/
private theorem apt_sqRate_relabel (ν : Measure ℝ) (Φ : Finset e.Lab → (e.Lab → ℝ) → ℝ)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (s : ℝ) :
    clockSqRate (fun _ => ν) (fun A y _ => Φ (e.closed A) (y ∘ e.lab)) A y s =
      physSqRate ν Φ (e.closed A) (y ∘ e.lab) := by
  unfold clockSqRate physSqRate
  rw [apt_open_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ z, Function.update y a z ∘ e.lab =
      Function.update (y ∘ e.lab) (e.lab.symm a) z := fun z =>
    Function.update_comp_equiv y e.lab a z
  simp only [apt_closed_insert, h2, Equiv.coe_toEmbedding]

end AtRelabel

/-! ### Admissibility of the sample states and the drift bounds -/

/-- The three bounds of §54.5 [sub:clock-5] at every state of a sample with marks of strength `σ`,
once `32 ≤ n_cp τ` and `β/(A_*/σ) ≤ c₀`: the drift error, the squared-jump rate and the jumps,
in clock labels. -/
private theorem apt_core {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ Cd : ℝ, 0 < c₀ ∧ 0 < Cd ∧ ∀ e : Removal, e.IsRegular → e.χ = χ → 0 < e.ncp →
      0 < e.τ → e.τ < 1 → 32 ≤ (e.ncp : ℝ) * e.τ →
      copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₀ →
      ∀ w : e.Ω, (∀ x, e.str w x = 0 ∨ e.str w x = e.sig) →
      ∀ l : ℕ, (2 : ℝ) ^ l ≤ e.N → ∀ (x : ℝ × ℝ) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ),
        |clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state w A y)) l x) A y 0 +
            2 * testZ (scatW (e.state w A y)) Finset.univ l x| ≤
          Cd * testE (scatW (e.state w A y)) (fun r => ‖e.copyMean w A y r‖ + 1 -
            copyOmega e.τ (e.closed A) r + copyP e.τ (e.closed A) r) l x ∧
        clockSqRate (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state w A y)) l x) A y 0 ≤
          Cd * convPrev e.N l (fun x' => ∑ r,
            rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ l) x') r ^ 2 /
              scatAlpha (e.state w A y) r) x ∧
        ∀ (c : Fin e.m) (z : ℝ), c ∉ A →
          |testQ (scatW (e.state w (insert c A) (Function.update y c z))) l x -
            testQ (scatW (e.state w A y)) l x| ≤ Cd := by
  obtain ⟨c₀, C, hc₀, hC, hdrift⟩ := sphere_drift hχ
  refine ⟨c₀, C, hc₀, hC, fun e hreg he hncp hτ0 hτ1 hp hratio w hw l hl x A y => ?_⟩
  have hσ : ∀ x, 0 ≤ e.str w x := fun x => by
    rcases hw x with h | h <;> rw [h]
    exact hreg.sig_pos.le
  set ν := shiftLaw χ (e.Astar / e.sig) (copyBeta e.τ e.ncp).toNNReal with hνdef
  have hshift : e.shift = ν := by rw [Removal.shift, he]
  set Φ : Finset e.Lab → (e.Lab → ℝ) → ℝ := fun A' y' =>
    testQ (scatW (physCopyState (e.ham w) (e.str w) e.τ A' y' e.E)) l x with hΦ
  by_cases hinv : ∀ (A' : Finset (Site e.N × Fin e.ncp)) (y' : Site e.N × Fin e.ncp → ℝ),
      IsUnit (scatArg (physHam (e.ham w) (e.str w) A' y')
        (physAbsorb (e.str w) e.τ A') e.E 0).det
  · have hadm : PhysAdm c₀ (e.ham w) (e.str w) e.sig e.τ e.E e.Astar (e.closed A) :=
      { symm := hreg.symm w, ncp_pos := hncp, tau_pos := hτ0, tau_lt := hτ1,
        sigma_pos := hreg.sig_pos, astar_pos := hreg.astar_pos, marks := hw, ratio := hratio,
        small_p := fun i => apt_copyP_le hτ0 hτ1 hncp hp _ i, inv := hinv }
    obtain ⟨h1, h2, h3⟩ := hdrift e.N e.ncp (e.ham w) (e.str w) e.sig e.τ e.E e.Astar
      (e.closed A) (y ∘ e.lab) hadm l hl x
    have hgen : clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state w A y)) l x)
        A y 0 = physGen ν Φ (e.closed A) (y ∘ e.lab) := by
      rw [← hshift]
      exact apt_gen_relabel e e.shift Φ A y 0
    have hsq : clockSqRate (fun _ => e.shift)
        (fun A y _ => testQ (scatW (e.state w A y)) l x) A y 0 =
        physSqRate ν Φ (e.closed A) (y ∘ e.lab) := by
      rw [← hshift]
      exact apt_sqRate_relabel e e.shift Φ A y 0
    have heta : (fun r => ‖e.copyMean w A y r‖ + 1 - copyOmega e.τ (e.closed A) r +
        copyP e.τ (e.closed A) r) = etaPhys ν e.τ (e.closed A) (e.state w A y) := by
      funext r
      simp only [etaPhys, Removal.copyMean, hshift]
      split_ifs <;> simp
    refine ⟨?_, ?_, fun c z hc => ?_⟩
    · rw [hgen, heta]
      exact h1
    · rw [hsq]
      exact h2
    · have h := h3 (e.lab.symm c) (apt_not_mem_closed e hc) z
      have hS : e.state w (insert c A) (Function.update y c z) =
          physCopyState (e.ham w) (e.str w) e.τ (insert (e.lab.symm c) (e.closed A))
            (Function.update (y ∘ e.lab) (e.lab.symm c) z) e.E := by
        rw [Removal.state, apt_closed_insert, Function.update_comp_equiv]
      rw [hS]
      exact h
  · simp only [not_forall] at hinv
    obtain ⟨A₁, y₁, h₁⟩ := hinv
    have hone : ∀ A y, e.state w A y = 1 := fun A y =>
      apt_scat_singular _ _ _ (apt_dichotomy (hreg.symm w) hσ hτ0 hτ1.le h₁)
    simp only [hone, apt_scatW_one, testQ, testZ, testE, rowEn, rowZ, rowCent, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_smul, norm_zero, mul_zero, apt_convPrev_zero,
      clockGen, clockSqRate, sub_self, integral_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero, le_refl, true_and]
    intro _ _ _
    exact hC.le

/-- The copy counts above `n₀` meet the admissibility conditions `32 ≤ n_cp τ` and
`β/(A_*/σ) ≤ c₀`. -/
private theorem apt_ncp {c₀ sig Astar τ : ℝ} (hc₀ : 0 < c₀) (hsig : 0 < sig) (hA : 0 < Astar)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ n₀ : ℕ, ∀ ncp : ℕ, n₀ ≤ ncp → 0 < ncp ∧ 32 ≤ (ncp : ℝ) * τ ∧
      copyBeta τ ncp / (Astar / sig) ≤ c₀ := by
  have hΛ : 0 < Astar / sig := div_pos hA hsig
  refine ⟨⌈32 / τ + 1 / (c₀ * (Astar / sig))⌉₊ + 1, fun ncp hn => ?_⟩
  have hn' : 32 / τ + 1 / (c₀ * (Astar / sig)) + 1 ≤ ncp := by
    have h1 := Nat.le_ceil (32 / τ + 1 / (c₀ * (Astar / sig)))
    have h2 : ((⌈32 / τ + 1 / (c₀ * (Astar / sig))⌉₊ + 1 : ℕ) : ℝ) ≤ ncp := by
      exact_mod_cast hn
    push_cast at h2
    linarith
  have h32 : 0 ≤ 32 / τ := by positivity
  have hc : 0 ≤ 1 / (c₀ * (Astar / sig)) := by positivity
  have hpos : (0 : ℝ) < ncp := by linarith
  refine ⟨by exact_mod_cast hpos, ?_, ?_⟩
  · have : 32 / τ ≤ ncp := by linarith
    rw [div_le_iff₀ hτ0] at this
    linarith
  · have h1 : 1 / (c₀ * (Astar / sig)) ≤ ncp := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    unfold copyBeta
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith

/-! ### The maximal inequality and the exponential tail on the clock grid -/

section AtTail

variable {m n : ℕ}

/-- Ville's maximal inequality for a nonnegative supermartingale on the nodes `0, …, j`:
`c P(max_{i ≤ j} Z_i ≥ c) ≤ 𝖤 Z_0`. -/
private theorem apt_ville {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝓕 : ℕ → MeasurableSpace Ω} (h𝓕 : ∀ k, 𝓕 k ≤ m0) (hmono : Monotone 𝓕)
    {Z : ℕ → Ω → ℝ} (hZm : ∀ k, Measurable[𝓕 k] (Z k)) (hZi : ∀ k, Integrable (Z k) μ)
    (hZ0 : ∀ k ω, 0 ≤ Z k ω)
    (hsup : ∀ k t, MeasurableSet[𝓕 k] t → ∫ ω in t, Z (k + 1) ω ∂μ ≤ ∫ ω in t, Z k ω ∂μ)
    {c : ℝ} (j : ℕ) :
    c * μ.real {ω | ∃ i ≤ j, c ≤ Z i ω} ≤ ∫ ω, Z 0 ω ∂μ := by
  set B : ℕ → Set Ω := fun k => {ω | ∀ i ≤ k, Z i ω < c} with hB
  have hBm : ∀ k, MeasurableSet[𝓕 k] (B k) := by
    intro k
    have : B k = ⋂ i ∈ Finset.range (k + 1), {ω | Z i ω < c} := by
      ext ω
      simp [hB]
    rw [this]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact measurableSet_lt ((hZm i).mono (hmono hik) le_rfl) measurable_const
  have hBm' : ∀ k, MeasurableSet (B k) := fun k => h𝓕 k _ (hBm k)
  have hZm' : ∀ k, Measurable (Z k) := fun k => (hZm k).mono (h𝓕 k) le_rfl
  have key : ∀ k, c * μ.real (B k)ᶜ + ∫ ω in B k, Z k ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
    intro k
    induction k with
    | zero =>
      have h1 : c * μ.real (B 0)ᶜ ≤ ∫ ω in (B 0)ᶜ, Z 0 ω ∂μ :=
        setIntegral_ge_of_const_le_real (hBm' 0).compl (measure_ne_top _ _)
          (fun ω hω => by
            simp only [hB, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
            obtain ⟨i, hi, h⟩ := hω
            rwa [Nat.le_zero.1 hi] at h) (hZi 0).integrableOn
      have h2 := integral_add_compl (hBm' 0) (hZi 0)
      linarith
    | succ k ih =>
      set D := B k ∩ {ω | c ≤ Z (k + 1) ω} with hD
      have hDm : MeasurableSet D := (hBm' k).inter (measurableSet_le measurable_const (hZm' _))
      have hsplit : B (k + 1) = B k ∩ {ω | Z (k + 1) ω < c} := by
        ext ω
        simp only [hB, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun i hi => h i (hi.trans (Nat.le_succ k)), h (k + 1) le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_ge i (k + 1) with h | h
          · exact h1 i (Nat.lt_succ_iff.1 h)
          · rw [le_antisymm hi h]
            exact h2
      have hcompl : (B (k + 1))ᶜ = (B k)ᶜ ∪ D := by
        rw [hsplit, hD]
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, not_and,
          not_lt]
        tauto
      have hdisj : Disjoint (B k)ᶜ D := Set.disjoint_left.2 fun ω h1 h2 => h1 h2.1
      have hμ : μ.real (B (k + 1))ᶜ = μ.real (B k)ᶜ + μ.real D := by
        rw [hcompl, measureReal_union hdisj hDm]
      have hBk : B k = D ∪ B (k + 1) := by
        rw [hsplit, hD]
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro h
          rcases le_or_gt c (Z (k + 1) ω) with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr ⟨h, h'⟩
        · rintro (h | h)
          · exact h.1
          · exact h.1
      have hdisj2 : Disjoint D (B (k + 1)) := by
        rw [hsplit]
        exact Set.disjoint_left.2 fun ω h1 h2 =>
          (not_le.2 (show Z (k + 1) ω < c from h2.2)) (show c ≤ Z (k + 1) ω from h1.2)
      have hint : ∫ ω in B k, Z (k + 1) ω ∂μ =
          ∫ ω in D, Z (k + 1) ω ∂μ + ∫ ω in B (k + 1), Z (k + 1) ω ∂μ := by
        conv_lhs => rw [hBk]
        exact setIntegral_union hdisj2 (hBm' (k + 1)) (hZi _).integrableOn (hZi _).integrableOn
      have hD1 : c * μ.real D ≤ ∫ ω in D, Z (k + 1) ω ∂μ :=
        setIntegral_ge_of_const_le_real hDm (measure_ne_top _ _) (fun ω hω => hω.2)
          (hZi _).integrableOn
      have hs := hsup k (B k) (hBm k)
      rw [hμ]
      linarith
  have hfin : {ω | ∃ i ≤ j, c ≤ Z i ω} = (B j)ᶜ := by
    ext ω
    simp [hB]
  have hnn : 0 ≤ ∫ ω in B j, Z j ω ∂μ := setIntegral_nonneg (hBm' j) fun ω _ => hZ0 j ω
  rw [hfin]
  linarith [key j]

/-- `|𝓛F| ≤ 2m‖F‖` for a probability shift law. -/
private theorem apt_gen_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Fb : ℝ} (hFb : ∀ A y, |F A y| ≤ Fb)
    (A : Finset (Fin m)) (y : Fin m → ℝ) :
    |clockGen (fun _ => ν) (fun A y _ => F A y) A y 0| ≤ 2 * m * Fb := by
  unfold clockGen
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ fun _ => 0)
  have h1 : ∀ c ∈ Aᶜ, |∫ z, (F (insert c A) (Function.update y c z) - F A y) ∂ν| ≤ 2 * Fb := by
    intro c _
    have := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun z => F (insert c A) (Function.update y c z) - F A y) (C := 2 * Fb)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        linarith [hFb (insert c A) (Function.update y c z), hFb A y])
    simpa [Real.norm_eq_abs] using this
  calc |∑ c ∈ Aᶜ, ∫ z, (F (insert c A) (Function.update y c z) - F A y) ∂ν|
      ≤ ∑ c ∈ Aᶜ, |∫ z, (F (insert c A) (Function.update y c z) - F A y) ∂ν| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Aᶜ, 2 * Fb := Finset.sum_le_sum h1
    _ ≤ ∑ _c : Fin m, 2 * Fb :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = 2 * m * Fb := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The tail of `max_{i ≤ j} (|M_i| − κ W_i)` on the clock grid, with `M` the compensated
process of a bounded state function `F` with jumps at most `J`, `W_i = Σ_{k<i} h_k R_k` for a
bound `R` of its squared-jump rate, and `0 < a ≤ κ`: the bound `2e^{1 − au}` holds under the
step conditions of the exponential step. -/
private theorem apt_tail_clock (g : GridNodes n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {F R : Finset (Fin m) → (Fin m → ℝ) → ℝ} {Fb J a κ h₀ T : ℝ}
    (hFm : ∀ A, Measurable (F A)) (hFb : ∀ A y, |F A y| ≤ Fb)
    (hJ : ∀ A y c z, c ∉ A → |F (insert c A) (Function.update y c z) - F A y| ≤ J)
    (hRm : ∀ A, Measurable (R A)) (hR0 : ∀ A y, 0 ≤ R A y)
    (hRq : ∀ A y, clockSqRate (fun _ => ν) (fun A y _ => F A y) A y 0 ≤ R A y)
    (ha : 0 < a) (haκ : a ≤ κ) (haJ : a * J ≤ 1 / 2)
    (hh : ∀ k, clockStep g k ≤ h₀) (hmh : m * h₀ ≤ 1 / 2)
    (haF : a * Fb * m ^ 2 * h₀ ^ 2 ≤ 1 / 4) (hT : ∀ j, clockTime g j ≤ T)
    (hK : (3 * a * m ^ 2 * Fb + 6 * a ^ 2 * m ^ 2 * Fb ^ 2 + Real.exp (4 * a * Fb) * m ^ 2) *
      h₀ * T ≤ 1) (j : ℕ) (u : ℝ) :
    (clockMeasure (ι := Fin 1) g fun _ => ν)
      {ω | ∃ i ≤ j, u < |∑ k ∈ Finset.range i, (F (clockRung ω (k + 1)) (clockY ω (k + 1)) -
          F (clockRung ω k) (clockY ω k) - clockStep g k *
            clockGen (fun _ => ν) (fun A y _ => F A y) (clockRung ω k) (clockY ω k) 0)| -
        κ * ∑ k ∈ Finset.range i, clockStep g k * R (clockRung ω k) (clockY ω k)} ≤
      ENNReal.ofReal (2 * Real.exp (1 - a * u)) := by
  classical
  set μ : Measure (ClockSpace (Fin 1) n m) := clockMeasure (ι := Fin 1) g fun _ => ν with hμ
  set F' : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ := fun A y _ => F A y with hF'
  have hF'm : ∀ A (s : ℝ), Measurable fun y => F' A y s := fun A _ => hFm A
  have hF'b : ∀ A y (s : ℝ), |F' A y s| ≤ Fb := fun A y _ => hFb A y
  have hF'J : ∀ A y (s : ℝ) c z, c ∉ A →
      |F' (insert c A) (Function.update y c z) s - F' A y s| ≤ J :=
    fun A y _ c z hc => hJ A y c z hc
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ fun _ => 0)
  have hstep0 : ∀ k, 0 ≤ clockStep g k := apt_step_nonneg g
  have hh₀ : 0 ≤ h₀ := (hstep0 0).trans (hh 0)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set Kc := 3 * a * m ^ 2 * Fb + 6 * a ^ 2 * m ^ 2 * Fb ^ 2 + Real.exp (4 * a * Fb) * m ^ 2
    with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set gen : ℕ → ClockSpace (Fin 1) n m → ℝ := fun k ω =>
    clockGen (fun _ => ν) F' (clockRung ω k) (clockY ω k) 0 with hgen
  set Rk : ℕ → ClockSpace (Fin 1) n m → ℝ := fun k ω => R (clockRung ω k) (clockY ω k) with hRk
  set Δ : ℕ → ClockSpace (Fin 1) n m → ℝ := fun k ω =>
    clockJump g F' k ω - clockStep g k * gen k ω with hΔ
  set Mt : ℕ → ClockSpace (Fin 1) n m → ℝ := fun i ω => ∑ k ∈ Finset.range i, Δ k ω with hMt
  set W : ℕ → ClockSpace (Fin 1) n m → ℝ := fun i ω =>
    ∑ k ∈ Finset.range i, clockStep g k * Rk k ω with hW
  set H : ℕ → ℝ := fun i => ∑ k ∈ Finset.range i, clockStep g k ^ 2 with hH
  have hgenA : ∀ A, Measurable fun y => clockGen (fun _ => ν) F' A y 0 := fun A =>
    (apt_gen_meas ν (Φ := fun (_ : Unit) A y => F A y) (fun A => (hFm A).comp measurable_snd)
      A).comp (measurable_const (a := ()).prodMk measurable_id)
  have hgen_m : ∀ k i, k ≤ i → Measurable[clockPast (Fin 1) n m i] (gen k) := fun k i hki =>
    apt_past_meas (G := fun A y => clockGen (fun _ => ν) F' A y 0) hgenA hki
  have hR_m : ∀ k i, k ≤ i → Measurable[clockPast (Fin 1) n m i] (Rk k) := fun k i hki =>
    apt_past_meas hRm hki
  have hF_m : ∀ k i, k ≤ i → Measurable[clockPast (Fin 1) n m i]
      fun ω : ClockSpace (Fin 1) n m => F (clockRung ω k) (clockY ω k) := fun k i hki =>
    apt_past_meas hFm hki
  have hjump_m : ∀ k i, k < i → Measurable[clockPast (Fin 1) n m i] (clockJump g F' k) :=
    fun k i hki => (hF_m (k + 1) i hki).sub (hF_m k i hki.le)
  have hΔ_m : ∀ k i, k < i → Measurable[clockPast (Fin 1) n m i] (Δ k) := fun k i hki =>
    (hjump_m k i hki).sub (measurable_const.mul (hgen_m k i hki.le))
  have hMt_m : ∀ i, Measurable[clockPast (Fin 1) n m i] (Mt i) := fun i =>
    Finset.measurable_sum _ fun k hk => hΔ_m k i (Finset.mem_range.1 hk)
  have hW_m : ∀ i, Measurable[clockPast (Fin 1) n m i] (W i) := fun i =>
    Finset.measurable_sum _ fun k hk =>
      measurable_const.mul (hR_m k i (Finset.mem_range.1 hk).le)
  have hgen_b : ∀ k ω, |gen k ω| ≤ 2 * m * Fb := fun k ω => apt_gen_bound ν hFb _ _
  have hjump_b : ∀ k (ω : ClockSpace (Fin 1) n m), |clockJump g F' k ω| ≤ 2 * Fb :=
      fun k ω => by
    change |F (clockRung ω (k + 1)) (clockY ω (k + 1)) - F (clockRung ω k) (clockY ω k)| ≤ 2 * Fb
    refine (abs_sub _ _).trans ?_
    linarith [hFb (clockRung ω (k + 1)) (clockY ω (k + 1)), hFb (clockRung ω k) (clockY ω k)]
  have hmh' : ∀ k, (m : ℝ) * clockStep g k ≤ 1 / 2 := fun k =>
    (mul_le_mul_of_nonneg_left (hh k) hm0).trans hmh
  have hΔ_b : ∀ k ω, |Δ k ω| ≤ 3 * Fb := fun k ω => by
    have h1 : |clockStep g k * gen k ω| ≤ Fb := by
      rw [abs_mul, abs_of_nonneg (hstep0 k)]
      have h2 : clockStep g k * |gen k ω| ≤ clockStep g k * (2 * m * Fb) :=
        mul_le_mul_of_nonneg_left (hgen_b k ω) (hstep0 k)
      have h3 : clockStep g k * (2 * m * Fb) ≤ Fb := by
        have := mul_le_mul_of_nonneg_right (hmh' k) hFb0
        nlinarith
      linarith
    exact (abs_sub _ _).trans (by linarith [hjump_b k ω])
  have hMt_b : ∀ i ω, |Mt i ω| ≤ 3 * Fb * i := fun i ω => by
    calc |Mt i ω| ≤ ∑ k ∈ Finset.range i, |Δ k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range i, 3 * Fb := Finset.sum_le_sum fun k _ => hΔ_b k ω
      _ = 3 * Fb * i := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hW0 : ∀ i ω, 0 ≤ W i ω := fun i ω =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hstep0 k) (hR0 _ _)
  have hH0 : ∀ i, 0 ≤ H i := fun i => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hHle : ∀ i, Kc * H i ≤ 1 := fun i => by
    have h1 : H i ≤ h₀ * T := by
      calc H i ≤ ∑ k ∈ Finset.range i, h₀ * clockStep g k :=
            Finset.sum_le_sum fun k _ => by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hh k) (hstep0 k)
        _ = h₀ * clockTime g i := by rw [← Finset.mul_sum, apt_sum_step]
        _ ≤ h₀ * T := mul_le_mul_of_nonneg_left (hT i) hh₀
    calc Kc * H i ≤ Kc * (h₀ * T) := mul_le_mul_of_nonneg_left h1 hKc0
      _ = Kc * h₀ * T := by ring
      _ ≤ 1 := hK
  have hville : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      Real.exp (a * u - 1) * μ.real {ω | ∃ i ≤ j, Real.exp (a * u - 1) ≤
        Real.exp (s * a * Mt i ω - a ^ 2 * W i ω - Kc * H i)} ≤ 1 := by
    intro s hs
    have hsa : |s * a| = a := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos ha]
    have hsa2 : (s * a) ^ 2 = a ^ 2 := by
      rcases hs with rfl | rfl <;> ring
    set Z : ℕ → ClockSpace (Fin 1) n m → ℝ := fun i ω =>
      Real.exp (s * a * Mt i ω - a ^ 2 * W i ω - Kc * H i) with hZ
    have hZ_m : ∀ i, Measurable[clockPast (Fin 1) n m i] (Z i) := fun i =>
      ((((hMt_m i).const_mul (s * a)).sub ((hW_m i).const_mul (a ^ 2))).sub
        measurable_const).exp
    have hZ_m' : ∀ i, Measurable (Z i) := fun i => (hZ_m i).mono (gridPast_le i) le_rfl
    have hZ_b : ∀ i ω, |Z i ω| ≤ Real.exp (a * (3 * Fb * i)) := fun i ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have h1 : s * a * Mt i ω ≤ a * (3 * Fb * i) := by
        calc s * a * Mt i ω ≤ |s * a * Mt i ω| := le_abs_self _
          _ = a * |Mt i ω| := by rw [abs_mul, hsa]
          _ ≤ a * (3 * Fb * i) := mul_le_mul_of_nonneg_left (hMt_b i ω) ha.le
      nlinarith [mul_nonneg hKc0 (hH0 i), mul_nonneg (sq_nonneg a) (hW0 i ω)]
    have hZ_i : ∀ i, Integrable (Z i) μ := fun i =>
      Integrable.of_bound (hZ_m' i).aestronglyMeasurable _ (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact hZ_b i ω)
    have hZ_0 : ∀ i ω, 0 ≤ Z i ω := fun i ω => (Real.exp_pos _).le
    have hsup : ∀ k t, MeasurableSet[clockPast (Fin 1) n m k] t →
        ∫ ω in t, Z (k + 1) ω ∂μ ≤ ∫ ω in t, Z k ω ∂μ := by
      intro k t ht
      set ce : ClockSpace (Fin 1) n m → ℝ :=
        μ[clockJump g F' k | clockPast (Fin 1) n m k] with hce
      set X : ClockSpace (Fin 1) n m → ℝ := fun ω =>
        Real.exp (s * a * (clockJump g F' k ω -
          μ[clockJump g F' k | clockPast (Fin 1) n m k] ω)) with hX
      set Y : ClockSpace (Fin 1) n m → ℝ := fun ω =>
        Real.exp (s * a * (ce ω - clockStep g k * gen k ω) -
          a ^ 2 * (clockStep g k * Rk k ω) - Kc * clockStep g k ^ 2) with hY
      have hfac : Z (k + 1) = (fun ω => Z k ω * Y ω) * X := by
        funext ω
        simp only [hZ, hY, hX, Pi.mul_apply, ← Real.exp_add, hMt, hW, hH,
          Finset.sum_range_succ, hΔ, hce]
        congr 1
        ring
      have hce_m : StronglyMeasurable[clockPast (Fin 1) n m k] ce := stronglyMeasurable_condExp
      have hY_m : Measurable[clockPast (Fin 1) n m k] Y :=
        ((((hce_m.measurable.sub (measurable_const.mul (hgen_m k k le_rfl))).const_mul
          (s * a)).sub ((measurable_const.mul (hR_m k k le_rfl)).const_mul (a ^ 2))).sub
          measurable_const).exp
      have hZY_m : StronglyMeasurable[clockPast (Fin 1) n m k] fun ω => Z k ω * Y ω :=
        ((hZ_m k).mul hY_m).stronglyMeasurable
      have hce_b : ∀ᵐ ω ∂μ, |ce ω| ≤ 2 * Fb :=
        ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun ω => hjump_b k ω)
      have hjump_m' : Measurable (clockJump g F' k) :=
        (hjump_m k (k + 1) (Nat.lt_succ_self k)).mono (gridPast_le _) le_rfl
      have hX_m : Measurable X :=
        ((hjump_m'.sub (hce_m.mono (gridPast_le k)).measurable).const_mul (s * a)).exp
      have hX_i : Integrable X μ := by
        refine Integrable.of_bound hX_m.aestronglyMeasurable (Real.exp (a * (4 * Fb))) ?_
        filter_upwards [hce_b] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul, hsa]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) ha.le
        linarith [hjump_b k ω]
      have hZYX : Integrable ((fun ω => Z k ω * Y ω) * X) μ := hfac ▸ hZ_i (k + 1)
      have hmul := condExp_mul_of_stronglyMeasurable_left hZY_m hZYX hX_i
      have hθF : |s * a| * Fb * m ^ 2 * clockStep g k ^ 2 ≤ 1 / 4 := by
        rw [hsa]
        have h1 : clockStep g k ^ 2 ≤ h₀ ^ 2 := pow_le_pow_left₀ (hstep0 k) (hh k) 2
        have h2 : 0 ≤ a * Fb * m ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
      have hexp := clock_exp_step (ι := Fin 1) g (fun _ => ν) hF'm hF'b hF'J k (θ := s * a)
        (by rw [hsa]; exact haJ) (hmh' k) hθF
      have hsq := clock_step_sq (ι := Fin 1) g (fun _ => ν) hF'm hF'b k
      have hmean := clock_step_mean (ι := Fin 1) g (fun _ => ν) hF'm hF'b k
      have hle : ∀ᵐ ω ∂μ, μ[Z (k + 1) | clockPast (Fin 1) n m k] ω ≤ Z k ω := by
        rw [hfac]
        filter_upwards [hmul, hexp, hsq, hmean] with ω h1 h2 h3 h4
        rw [h1]
        simp only [Pi.mul_apply]
        have hRq' : clockSqRate (fun _ => ν) F' (clockRung ω k) (clockY ω k)
            (clockTime g (k + 1)) ≤ Rk k ω := hRq _ _
        have hE2 : μ[fun ω => clockJump g F' k ω ^ 2 | clockPast (Fin 1) n m k] ω ≤
            clockStep g k * Rk k ω + 6 * m ^ 2 * Fb ^ 2 * clockStep g k ^ 2 := by
          have h5 := (le_abs_self _).trans h3
          have h6 := mul_le_mul_of_nonneg_left hRq' (hstep0 k)
          linarith
        have hce' : s * a * (ce ω - clockStep g k * gen k ω) ≤
            a * (3 * m ^ 2 * Fb * clockStep g k ^ 2) := by
          calc s * a * (ce ω - clockStep g k * gen k ω)
              ≤ |s * a * (ce ω - clockStep g k * gen k ω)| := le_abs_self _
            _ = a * |ce ω - clockStep g k * gen k ω| := by rw [abs_mul, hsa]
            _ ≤ a * (3 * m ^ 2 * Fb * clockStep g k ^ 2) :=
                mul_le_mul_of_nonneg_left h4 ha.le
        have hYX : Y ω * μ[X | clockPast (Fin 1) n m k] ω ≤ 1 := by
          calc Y ω * μ[X | clockPast (Fin 1) n m k] ω
              ≤ Y ω * Real.exp ((s * a) ^ 2 *
                  μ[fun ω => clockJump g F' k ω ^ 2 | clockPast (Fin 1) n m k] ω +
                Real.exp (4 * |s * a| * Fb) * m ^ 2 * clockStep g k ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ ≤ Real.exp 0 := by
                rw [hY, ← Real.exp_add]
                refine Real.exp_le_exp.2 ?_
                rw [hsa2, hsa]
                have h7 := mul_le_mul_of_nonneg_left hE2 (sq_nonneg a)
                rw [hKc]
                nlinarith
            _ = 1 := Real.exp_zero
        calc Z k ω * Y ω * μ[X | clockPast (Fin 1) n m k] ω
            = Z k ω * (Y ω * μ[X | clockPast (Fin 1) n m k] ω) := mul_assoc _ _ _
          _ ≤ Z k ω * 1 := mul_le_mul_of_nonneg_left hYX (hZ_0 k ω)
          _ = Z k ω := mul_one _
      calc ∫ ω in t, Z (k + 1) ω ∂μ = ∫ ω in t, μ[Z (k + 1) | clockPast (Fin 1) n m k] ω ∂μ :=
            (setIntegral_condExp (gridPast_le k) (hZ_i (k + 1)) ht).symm
        _ ≤ ∫ ω in t, Z k ω ∂μ :=
            setIntegral_mono_ae_restrict integrable_condExp.integrableOn (hZ_i k).integrableOn
              (ae_restrict_of_ae hle)
    have hv := apt_ville (μ := μ) (𝓕 := fun k => clockPast (Fin 1) n m k)
      (fun k => gridPast_le k) gridPast_mono hZ_m hZ_i hZ_0 hsup (c := Real.exp (a * u - 1)) j
    have hZ00 : ∫ ω, Z 0 ω ∂μ = 1 := by
      simp [hZ, hMt, hW, hH]
    rw [hZ00] at hv
    exact hv
  set E : ℝ → Set (ClockSpace (Fin 1) n m) := fun s => {ω | ∃ i ≤ j, Real.exp (a * u - 1) ≤
    Real.exp (s * a * Mt i ω - a ^ 2 * W i ω - Kc * H i)} with hE
  have hsub : {ω : ClockSpace (Fin 1) n m | ∃ i ≤ j,
      u < |∑ k ∈ Finset.range i, (F (clockRung ω (k + 1)) (clockY ω (k + 1)) -
          F (clockRung ω k) (clockY ω k) - clockStep g k *
            clockGen (fun _ => ν) (fun A y _ => F A y) (clockRung ω k) (clockY ω k) 0)| -
        κ * ∑ k ∈ Finset.range i, clockStep g k * R (clockRung ω k) (clockY ω k)} ⊆
      E 1 ∪ E (-1) := by
    rintro ω ⟨i, hij, hi⟩
    have hi' : u < |Mt i ω| - κ * W i ω := hi
    have hlow : Real.exp (a * u - 1) ≤ Real.exp (a * |Mt i ω| - a ^ 2 * W i ω - Kc * H i) := by
      refine Real.exp_le_exp.2 ?_
      have h1 : a ^ 2 * W i ω ≤ a * κ * W i ω := by
        have := mul_le_mul_of_nonneg_right haκ (hW0 i ω)
        nlinarith
      nlinarith [hHle i, mul_lt_mul_of_pos_left hi' ha]
    rcases le_or_gt 0 (Mt i ω) with h | h
    · refine Or.inl ⟨i, hij, ?_⟩
      have : 1 * a * Mt i ω = a * |Mt i ω| := by rw [abs_of_nonneg h]; ring
      rw [this]
      exact hlow
    · refine Or.inr ⟨i, hij, ?_⟩
      have : -1 * a * Mt i ω = a * |Mt i ω| := by rw [abs_of_neg h]; ring
      rw [this]
      exact hlow
  have hEs : ∀ s : ℝ, (s = 1 ∨ s = -1) → μ (E s) ≤ ENNReal.ofReal (Real.exp (1 - a * u)) := by
    intro s hs
    have hv := hville s hs
    have hc : 0 < Real.exp (a * u - 1) := Real.exp_pos _
    have hreal : μ.real (E s) ≤ Real.exp (1 - a * u) := by
      have h1 : Real.exp (1 - a * u) = 1 / Real.exp (a * u - 1) := by
        rw [one_div, ← Real.exp_neg]
        ring_nf
      rw [h1, le_div_iff₀ hc]
      linarith [mul_comm (Real.exp (a * u - 1)) (μ.real (E s))]
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  calc μ _ ≤ μ (E 1 ∪ E (-1)) := measure_mono hsub
    _ ≤ μ (E 1) + μ (E (-1)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (1 - a * u)) + ENNReal.ofReal (Real.exp (1 - a * u)) :=
        add_le_add (hEs 1 (Or.inl rfl)) (hEs (-1) (Or.inr rfl))
    _ = ENNReal.ofReal (2 * Real.exp (1 - a * u)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        ring_nf

end AtTail

/-! ### The split and the tail -/

/-- The Doob decomposition of the sphere test on the grid. -/
theorem sphere_grid_split {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig → 0 < Astar → 0 < τ → τ < 1 →
      ∃ n₀ : ℕ, ∀ e' : Removal, e'.IsRegular → e'.χ = χ → e'.N = N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp →
      ∀ (hν : IsProbabilityMeasure e'.shift) (ng : ℕ) (gr : GridNodes ng),
      ∀ᵐ ω ∂e'.gridLaw hν gr, ∀ l : ℕ, (2 : ℝ) ^ l ≤ e'.N → ∀ x : ℝ × ℝ,
        let Q := fun (A : Finset (Fin e'.m)) (y : Fin e'.m → ℝ) =>
          testQ (scatW (e'.state ω.1 A y)) l x
        let gen := fun i : ℕ =>
          clockGen (fun _ => e'.shift) (fun A y _ => Q A y) (clockRung ω.2 i) (clockY ω.2 i) 0
        (∀ j : ℕ, testQ (scatW (e'.nodeS ω j)) l x =
          testQ (scatW (e'.nodeS ω 0)) l x + (∑ i ∈ Finset.range j, clockStep gr i * gen i) +
            e'.gridMart gr (fun _ ω' A y => testQ (scatW (e'.state ω'.1 A y)) l x) j ω) ∧
        (∀ i : ℕ, |gen i + 2 * testZ (scatW (e'.nodeS ω i)) Finset.univ l x| ≤
          Cd * testE (scatW (e'.nodeS ω i)) (fun r =>
            ‖e'.copyMean ω.1 (clockRung ω.2 i) (clockY ω.2 i) r‖ + 1 -
              copyOmega e'.τ (e'.closed (clockRung ω.2 i)) r +
              copyP e'.τ (e'.closed (clockRung ω.2 i)) r) l x) ∧
        (∀ i : ℕ, clockSqRate (fun _ => e'.shift) (fun A y _ => Q A y) (clockRung ω.2 i)
            (clockY ω.2 i) 0 ≤
          Cd * convPrev e'.N l (fun x' => ∑ r,
            rowEn (scatW (e'.nodeS ω i)) (sphereTest e'.N (2 ^ l) x') r ^ 2 /
              scatAlpha (e'.nodeS ω i) r) x) ∧
        ∀ (A : Finset (Fin e'.m)) (y : Fin e'.m → ℝ) (c : Fin e'.m) (z : ℝ), c ∉ A →
          |Q (insert c A) (Function.update y c z) - Q A y| ≤ Cd := by
  obtain ⟨c₀, Cd, hc₀, hCd, hcore⟩ := apt_core hχ
  refine ⟨Cd, hCd, fun N _ sig Astar τ hsig hA hτ0 hτ1 => ?_⟩
  obtain ⟨n₀, hn₀⟩ := apt_ncp hc₀ hsig hA hτ0 hτ1
  refine ⟨n₀, fun e' hreg he _ hsig' hA' hτ' hncp => ?_⟩
  subst hsig' hA' hτ'
  intro hν ng gr
  obtain ⟨hpos, hp, hratio⟩ := hn₀ e'.ncp hncp
  have hmarks : ∀ᵐ ω ∂e'.gridLaw hν gr, ∀ x, e'.str ω.1 x = 0 ∨ e'.str ω.1 x = e'.sig := by
    unfold Removal.gridLaw
    exact Measure.quasiMeasurePreserving_fst.ae hreg.marks
  filter_upwards [hmarks] with ω hω
  intro l hl x Q gen
  have hc := hcore e' hreg he hpos hτ0 hτ1 hp hratio ω.1 hω l hl x
  refine ⟨fun j => ?_, fun i => (hc (clockRung ω.2 i) (clockY ω.2 i)).1,
    fun i => (hc (clockRung ω.2 i) (clockY ω.2 i)).2.1,
    fun A y c z hcA => (hc A y).2.2 c z hcA⟩
  induction j with
  | zero => simp [Removal.gridMart]
  | succ j ih =>
    have h1 : e'.gridMart gr (fun _ ω' A y => testQ (scatW (e'.state ω'.1 A y)) l x) (j + 1) ω =
        e'.gridMart gr (fun _ ω' A y => testQ (scatW (e'.state ω'.1 A y)) l x) j ω +
          (testQ (scatW (e'.nodeS ω (j + 1))) l x - testQ (scatW (e'.nodeS ω j)) l x -
            clockStep gr j * gen j) := by
      unfold Removal.gridMart
      rw [Finset.sum_range_succ]
      simp only [Removal.nodeS, gen, Q]
    rw [h1, Finset.sum_range_succ]
    linarith

/-! ### The tail on one sample -/

/-- The event `{U_l(x, j) > u}` of the grid sample is measurable. -/
private theorem apt_sphereU_meas (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    {ng : ℕ} (gr : GridNodes ng) (Bs : ℝ) (l j : ℕ) (x : ℝ × ℝ) (u : ℝ) :
    MeasurableSet {ω : e.GridΩ ng | u < e.sphereU gr Bs l ω j x} := by
  have hSm : ∀ A i k, Measurable fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2 i k :=
    e.state_measurable
  have hQm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      testQ (scatW (e.state p.1 A p.2)) l x := fun A => apt_testQ_meas (hSm A) l x
  have hGm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state p.1 A y)) l x) A p.2 0 :=
    apt_gen_meas e.shift (Φ := fun w A y => testQ (scatW (e.state w A y)) l x) hQm
  have hFm' : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      e.retainF Bs l (e.state p.1 A p.2) x := fun A =>
    apt_retainF_meas_at e (S := fun p : e.Ω × (Fin e.m → ℝ) => e.state p.1 A p.2) (hSm A) Bs l x
  have hPm : ∀ A, Measurable fun p : e.Ω × (Fin e.m → ℝ) =>
      ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.state p.1 A p.2)) (siteVec e.N) r :=
    fun A => apt_Pd_meas (hSm A) l x
  refine measurableSet_lt measurable_const ?_
  simp only [Removal.sphereU, Removal.gridMart, Removal.retainJ, Removal.retainD, Removal.nodeS]
  refine Finset.measurable_range_sup'' fun i _ => ?_
  refine measurable_const.max ?_
  refine Measurable.sub (Measurable.sub (continuous_abs.measurable.comp ?_) ?_) ?_
  · refine Finset.measurable_sum _ fun k _ => ?_
    exact ((e.grid_measurable (G := fun w A y => testQ (scatW (e.state w A y)) l x) hQm
      (k + 1)).sub (e.grid_measurable (G := fun w A y => testQ (scatW (e.state w A y)) l x)
      hQm k)).sub (measurable_const.mul (e.grid_measurable (G := fun w A y =>
        clockGen (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state w A y)) l x) A y 0)
        hGm k))
  · exact (Finset.measurable_sum _ fun k _ => measurable_const.mul (e.grid_measurable
      (G := fun w A y => e.retainF Bs l (e.state w A y) x) hFm' k)).div_const 2
  · exact (measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_const.mul
      (e.grid_measurable (G := fun w A y => ∑ r, kerP e.N l x (siteEmb r) *
        rowEn (scatW (e.state w A y)) (siteVec e.N) r) hPm k))).div_const 2

/-- The squared-jump rate of `Q_l(x)` at a state is at most `64 C (F_l^* + θ P_l ∗ d_•)` when
it is at most `C P_{l−1} ∗ Σ_i d_i(f)²/α_i`, for `θ = 𝓑^{−100}`. -/
private theorem apt_rate_retained (e : Removal) [e.IsRegular] (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    {w : e.Ω} (hw0 : ∀ x, 0 ≤ e.str w x) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) (x : ℝ × ℝ)
    {Cd Bs : ℝ} (hCd : 0 < Cd) (hBs : 0 < Bs) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    Cd * convPrev e.N l (fun x' => ∑ r,
        rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ l) x') r ^ 2 /
          scatAlpha (e.state w A y) r) x ≤
      64 * Cd * (e.retainF Bs l (e.state w A y) x + Bs ^ (-100 : ℝ) *
        ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.state w A y)) (siteVec e.N) r) := by
  have hθ0 : 0 < Bs ^ (-100 : ℝ) := Real.rpow_pos_of_pos hBs _
  have hsym := (e.state_unitary hτ0.le hτ1.le hw0 A y).2
  have hW : ∀ i k, 0 ≤ scatW (e.state w A y) i k := fun i k => sq_nonneg _
  have hWs : ∀ i k, scatW (e.state w A y) i k = scatW (e.state w A y) k i := by
    intro i k
    unfold scatW
    rw [Matrix.sub_apply, Matrix.sub_apply, ← Matrix.transpose_apply (e.state w A y) i k,
      hsym, Matrix.one_apply, Matrix.one_apply]
    simp only [@eq_comm _ k i]
  have h2 := sqrate_split (scatW (e.state w A y)) hW hWs hl hθ0 x
  have e1 : e.retainF Bs l (e.state w A y) x = testZ (scatW (e.state w A y))
      (Finset.univ.filter fun j => Bs ^ (-100 : ℝ) * ((2 : ℝ) ^ l) ^ 2 ≤
        rowEn (scatW (e.state w A y)) (siteVec e.N) j /
          wAlpha (scatW (e.state w A y)) j) l x := by
    unfold Removal.retainF Removal.physE scatAlpha wAlpha
    rfl
  have h3 := mul_le_mul_of_nonneg_left h2 hCd.le
  rw [e1]
  refine h3.trans (le_of_eq ?_)
  ring

/-- The tail of `U_l(x, j)` over the clocks of one sample whose states satisfy the
squared-jump and jump bounds of §54.5 [sub:clock-5] with constant `C`, for `a = 1/(128C)`. -/
private theorem apt_tail_sample (e : Removal) [e.IsRegular] [IsProbabilityMeasure e.shift]
    {Cd : ℝ} (hCd : 0 < Cd) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Ω}
    (hw0 : ∀ x, 0 ≤ e.str w x) {l : ℕ} (hl : (2 : ℝ) ^ l ≤ e.N) {x : ℝ × ℝ}
    (hc : ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ),
      clockSqRate (fun _ => e.shift) (fun A y _ => testQ (scatW (e.state w A y)) l x) A y 0 ≤
          Cd * convPrev e.N l (fun x' => ∑ r,
            rowEn (scatW (e.state w A y)) (sphereTest e.N (2 ^ l) x') r ^ 2 /
              scatAlpha (e.state w A y) r) x ∧
        ∀ (c : Fin e.m) (z : ℝ), c ∉ A →
          |testQ (scatW (e.state w (insert c A) (Function.update y c z))) l x -
            testQ (scatW (e.state w A y)) l x| ≤ Cd)
    {Bs : ℝ} (hBs : 0 < Bs) {ng : ℕ} {gr : GridNodes ng} {a Fb h₀ T : ℝ}
    (ha : a = 1 / (128 * Cd)) (hFb : Fb = 256 * (e.N : ℝ) ^ 2)
    (hstep : ∀ k, clockStep gr k ≤ h₀) (htime : ∀ j, clockTime gr j ≤ T)
    (hmh : (e.m : ℝ) * h₀ ≤ 1 / 2) (haF : a * Fb * (e.m : ℝ) ^ 2 * h₀ ^ 2 ≤ 1 / 4)
    (hK : (3 * a * (e.m : ℝ) ^ 2 * Fb + 6 * a ^ 2 * (e.m : ℝ) ^ 2 * Fb ^ 2 +
      Real.exp (4 * a * Fb) * (e.m : ℝ) ^ 2) * h₀ * T ≤ 1) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (clockMeasure (ι := Fin 1) gr fun _ => e.shift)
        (Prod.mk w ⁻¹' {ω | u < e.sphereU gr Bs l ω j x}) ≤
      ENNReal.ofReal (2 * Real.exp (1 - a * u)) := by
  have hpos : 0 < a := by rw [ha]; positivity
  have haJ : a * Cd ≤ 1 / 2 := by
    rw [ha]
    field_simp
    norm_num
  set θ : ℝ := Bs ^ (-100 : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hBs _
  have hSw : ∀ A i k, Measurable fun y => e.state w A y i k := fun A i k => by
    have h2 := (e.state_measurable A i k).comp (measurable_prodMk_left (x := w))
    exact h2
  set F : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y =>
    testQ (scatW (e.state w A y)) l x with hF
  set R : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ := fun A y =>
    64 * Cd * (e.retainF Bs l (e.state w A y) x +
      θ * ∑ r, kerP e.N l x (siteEmb r) * rowEn (scatW (e.state w A y)) (siteVec e.N) r)
    with hR
  have hFm : ∀ A, Measurable (F A) := fun A => apt_testQ_meas (hSw A) l x
  have hFb' : ∀ A y, |F A y| ≤ Fb := fun A y => by
    have hb := apt_testQ_bounds (e.state_unitary hτ0.le hτ1.le hw0 A y).1 hl x
    rw [abs_of_nonneg hb.1, hFb]
    exact hb.2
  have hJ : ∀ A y c z, c ∉ A → |F (insert c A) (Function.update y c z) - F A y| ≤ Cd :=
    fun A y c z hcA => (hc A y).2 c z hcA
  have hFx : ∀ A, Measurable fun y => e.retainF Bs l (e.state w A y) x := fun A =>
    apt_retainF_meas_at e (S := fun y => e.state w A y) (hSw A) Bs l x
  have hRm : ∀ A, Measurable (R A) := fun A =>
    ((hFx A).add (measurable_const.mul (apt_Pd_meas (hSw A) l x))).const_mul _
  have hR0 : ∀ A y, 0 ≤ R A y := fun A y => by
    have h1 : 0 ≤ e.retainF Bs l (e.state w A y) x := apt_testZ_nonneg _ _ l x
    have h2 := apt_Pd_nonneg (e.state w A y) l x
    have h3 : 0 ≤ 64 * Cd := by positivity
    exact mul_nonneg h3 (add_nonneg h1 (mul_nonneg hθ0.le h2))
  have hRq : ∀ A y, clockSqRate (fun _ => e.shift) (fun A y _ => F A y) A y 0 ≤ R A y :=
    fun A y => (hc A y).1.trans (apt_rate_retained e hτ0 hτ1 hw0 hl x hCd hBs A y)
  have hincl : Prod.mk w ⁻¹' {ω | u < e.sphereU gr Bs l ω j x} ⊆ {ω | ∃ i ≤ j,
      u < |∑ k ∈ Finset.range i, (F (clockRung ω (k + 1)) (clockY ω (k + 1)) -
        F (clockRung ω k) (clockY ω k) - clockStep gr k *
          clockGen (fun _ => e.shift) (fun A y _ => F A y) (clockRung ω k) (clockY ω k) 0)| -
      a * ∑ k ∈ Finset.range i, clockStep gr k * R (clockRung ω k) (clockY ω k)} := by
    intro ω₂ hω₂
    have hω₂' : u < e.sphereU gr Bs l (w, ω₂) j x := hω₂
    obtain ⟨i, hi, hlt⟩ := (Finset.lt_sup'_iff _).1 hω₂'
    rcases lt_max_iff.1 hlt with h0 | h1
    · exact absurd h0 (not_lt.2 hu)
    refine ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), ?_⟩
    have hX : e.gridMart gr (fun _ ω' A y => testQ (scatW (e.state ω'.1 A y)) l x) i
        (w, ω₂) = ∑ k ∈ Finset.range i, (F (clockRung ω₂ (k + 1)) (clockY ω₂ (k + 1)) -
          F (clockRung ω₂ k) (clockY ω₂ k) - clockStep gr k *
            clockGen (fun _ => e.shift) (fun A y _ => F A y) (clockRung ω₂ k)
              (clockY ω₂ k) 0) := by
      simp only [Removal.gridMart, hF]
    have hJD : e.retainJ gr Bs l (w, ω₂) i x / 2 + θ * e.retainD gr l (w, ω₂) i x / 2 =
        a * ∑ k ∈ Finset.range i, clockStep gr k * R (clockRung ω₂ k) (clockY ω₂ k) := by
      unfold Removal.retainJ Removal.retainD
      rw [Finset.mul_sum (Finset.range i), Finset.mul_sum (Finset.range i),
        Finset.sum_div (Finset.range i), Finset.sum_div (Finset.range i),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Removal.nodeS, hR]
      rw [ha]
      field_simp
      ring
    rw [hX] at h1
    change u < _ - a * _
    linarith
  exact (measure_mono hincl).trans (apt_tail_clock gr e.shift hFm hFb' hJ hRm hR0 hRq hpos
    (le_refl a) haJ hstep hmh haF htime hK j u)

/-- The exponential tail of the compensated sphere test. -/
theorem sphere_tail {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (N : ℕ) [NeZero N] (sig Astar τ : ℝ), 0 < sig → 0 < Astar →
      0 < τ → τ < 1 → ∀ T : ℝ, 0 < T → ∀ Bs : ℝ, 0 < Bs →
      ∀ l : ℕ, (2 : ℝ) ^ l ≤ N → ∃ n₀ : ℕ, ∀ e' : Removal, e'.IsRegular → e'.χ = χ → e'.N = N →
      e'.sig = sig → e'.Astar = Astar → e'.τ = τ → n₀ ≤ e'.ncp →
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ j ≤ ng, ∀ x : ℝ × ℝ, ∀ u : ℝ, 0 ≤ u →
        e'.gridLaw hν gr {ω | u < e'.sphereU gr Bs l ω j x} ≤
          ENNReal.ofReal (2 * Real.exp (1 - a * u)) := by
  obtain ⟨c₀, Cd, hc₀, hCd, hcore⟩ := apt_core hχ
  refine ⟨1 / (128 * Cd), by positivity,
    fun N _ sig Astar τ hsig hA hτ0 hτ1 T hT Bs hBs l hl => ?_⟩
  obtain ⟨n₀, hn₀⟩ := apt_ncp hc₀ hsig hA hτ0 hτ1
  refine ⟨n₀, fun e' hreg he hN hsig' hA' hτ' hncp => ?_⟩
  subst hsig' hA' hτ'
  have hl' : (2 : ℝ) ^ l ≤ e'.N := hN.symm ▸ hl
  obtain ⟨hpos, hp, hratio⟩ := hn₀ e'.ncp hncp
  have hν : IsProbabilityMeasure e'.shift := e'.shift_isProb (he ▸ hχ)
  refine ⟨hν, ?_⟩
  set a : ℝ := 1 / (128 * Cd) with ha_def
  have ha : 0 < a := by positivity
  set Fb : ℝ := 256 * (e'.N : ℝ) ^ 2 with hFb_def
  set mm : ℝ := (e'.m : ℝ) with hmm
  have hmm0 : 0 ≤ mm := Nat.cast_nonneg _
  set Kc : ℝ := 3 * a * mm ^ 2 * Fb + 6 * a ^ 2 * mm ^ 2 * Fb ^ 2 +
    Real.exp (4 * a * Fb) * mm ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set S : ℝ := 2 * mm + 4 * a * Fb * mm ^ 2 + Kc * T + 1 with hS
  have hm2 : 0 ≤ 4 * a * Fb * mm ^ 2 := by positivity
  have hKT : 0 ≤ Kc * T := mul_nonneg hKc0 hT.le
  have hS1 : 1 ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  refine ⟨1 / S, by positivity, fun ng gr hfit j _ x u hu => ?_⟩
  set h₀ : ℝ := 1 / S with hh₀
  have hh₀S : h₀ * S = 1 := by
    rw [hh₀]
    field_simp
  have hh₀0 : 0 < h₀ := by positivity
  have hmh : mm * h₀ ≤ 1 / 2 := by
    have h1 : 2 * mm * h₀ ≤ S * h₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hh₀0.le
    linarith
  have hh₀1 : h₀ ≤ 1 := by
    have h1 : 1 * h₀ ≤ S * h₀ := mul_le_mul_of_nonneg_right hS1 hh₀0.le
    linarith
  have haF : a * Fb * mm ^ 2 * h₀ ^ 2 ≤ 1 / 4 := by
    have h1 : 4 * a * Fb * mm ^ 2 * h₀ ≤ S * h₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hh₀0.le
    have h3 : 0 ≤ a * Fb * mm ^ 2 * h₀ := by positivity
    have h4 : a * Fb * mm ^ 2 * h₀ * h₀ ≤ a * Fb * mm ^ 2 * h₀ * 1 :=
      mul_le_mul_of_nonneg_left hh₀1 h3
    nlinarith
  have hK : Kc * h₀ * T ≤ 1 := by
    have h1 : Kc * T * h₀ ≤ S * h₀ := mul_le_mul_of_nonneg_right (by linarith) hh₀0.le
    nlinarith
  have hstep : ∀ k, clockStep gr k ≤ h₀ := apt_step_le hfit hh₀0.le
  have htime : ∀ j, clockTime gr j ≤ T := fun j => (apt_time_le_last gr j).trans hfit.2.le
  have hUm := apt_sphereU_meas e' gr Bs l j x u
  have hsec : ∀ w : e'.Ω, (∀ x, e'.str w x = 0 ∨ e'.str w x = e'.sig) →
      (clockMeasure (ι := Fin 1) gr fun _ => e'.shift)
          (Prod.mk w ⁻¹' {ω | u < e'.sphereU gr Bs l ω j x}) ≤
        ENNReal.ofReal (2 * Real.exp (1 - a * u)) := by
    intro w hw
    have hw0 : ∀ x, 0 ≤ e'.str w x := fun x => by
      rcases hw x with h | h <;> rw [h]
      exact hreg.sig_pos.le
    exact apt_tail_sample e' hCd hτ0 hτ1 hw0 hl'
      (fun A y => (hcore e' hreg he hpos hτ0 hτ1 hp hratio w hw l hl' x A y).2) hBs ha_def
      hFb_def hstep htime hmh haF hK j hu
  have hlawU : e'.gridLaw hν gr {ω | u < e'.sphereU gr Bs l ω j x} =
      ∫⁻ w, (clockMeasure (ι := Fin 1) gr fun _ => e'.shift)
        (Prod.mk w ⁻¹' {ω | u < e'.sphereU gr Bs l ω j x}) ∂e'.law := by
    unfold Removal.gridLaw
    exact Measure.prod_apply hUm
  rw [hlawU]
  calc ∫⁻ w, (clockMeasure (ι := Fin 1) gr fun _ => e'.shift)
        (Prod.mk w ⁻¹' {ω | u < e'.sphereU gr Bs l ω j x}) ∂e'.law
      ≤ ∫⁻ _w, ENNReal.ofReal (2 * Real.exp (1 - a * u)) ∂e'.law := by
        refine lintegral_mono_ae ?_
        filter_upwards [hreg.marks] with w hw
        exact hsec w hw
    _ = ENNReal.ofReal (2 * Real.exp (1 - a * u)) * e'.law Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (2 * Real.exp (1 - a * u)) * 1 :=
        mul_le_mul_right (show e'.law Set.univ ≤ 1 from hreg.mass) _
    _ = ENNReal.ofReal (2 * Real.exp (1 - a * u)) := mul_one _

end AndersonEdge
