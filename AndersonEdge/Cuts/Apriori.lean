module

public import AndersonEdge.Cuts.Inputs
public import AndersonEdge.Cuts.Means
public import AndersonEdge.Cuts.Schur

/-!
# Bounds before decay

The a priori moments of the resolvent and the two conditional comparisons of §4.3 [ext:3.3] on a
torus, with the weight of §4.4 [ext:3.4].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

/-! ### Blocks of matrices -/

/-- The Hilbert–Schmidt norm of a block is monotone in the two sets. -/
private theorem apriori_hsOn_mono {n k : Type*} (G : Matrix n k ℂ) {X X' : Finset n}
    {Y Y' : Finset k} (hX : X ⊆ X') (hY : Y ⊆ Y') : hsOn G X Y ≤ hsOn G X' Y' := by
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hY
    fun _ _ _ => sq_nonneg _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hX
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Hilbert–Schmidt norm of a block of a submatrix. -/
private theorem apriori_hsOn_submatrix {n k n' k' : Type*} (G : Matrix n k ℂ) (f : n' ↪ n)
    (g : k' ↪ k) (X : Finset n') (Y : Finset k') :
    hsOn (G.submatrix f g) X Y = hsOn G (X.map f) (Y.map g) := by
  simp only [hsOn, Finset.sum_map, Matrix.submatrix_apply]

/-- The Hilbert–Schmidt norm is nonnegative. -/
private theorem apriori_hsOn_nonneg {n k : Type*} (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : 0 ≤ hsOn G X Y := Real.sqrt_nonneg _

/-- Powers of a block of the inverse of a measurable matrix are measurable. -/
private theorem apriori_measurable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {A : Ω → Matrix n n ℂ} (hA : ∀ x y, Measurable fun ω => A ω x y) (X Y : Finset n) (q : ℝ) :
    Measurable fun ω => ENNReal.ofReal (hsOn (A ω)⁻¹ X Y ^ q) := by
  have h : ∀ x y, Measurable fun ω => (A ω)⁻¹ x y := matrix_inv_measurable hA
  have h2 : Measurable fun ω => hsOn (A ω)⁻¹ X Y :=
    (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
      (h x y).norm.pow_const 2).sqrt
  exact (h2.pow_const q).ennreal_ofReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvent on `D` is `(S + t)⁻¹` for every `t`, §4.2 [ext:3.2]: both sides are zero at the
poles. -/
private theorem apriori_inv {K : Matrix n n ℂ} {D : Finset n} (hF : IsUnit (compress K Dᶜ).det)
    (t : ℝ) :
    compress (addOn K D t)⁻¹ D = (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ))⁻¹ := by
  by_cases h : IsUnit (addOn K D t).det
  · exact (schurOn_inv hF t).2 h
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (schurOn_inv hF t).1.2 h)]
    rfl

/-- The columns of the resolvent outside `D`, for every `t`, §4.4 [ext:3.4]. -/
private theorem apriori_inv_col {K : Matrix n n ℂ} {D : Finset n}
    (hF : IsUnit (compress K Dᶜ).det) (t : ℝ) :
    (addOn K D t)⁻¹.submatrix (fun x : D => (x : n)) (fun y : (Dᶜ : Finset n) => (y : n)) =
      (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ))⁻¹ * schurCol K D := by
  by_cases h : IsUnit (addOn K D t).det
  · exact schurOn_inv_col hF h
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (schurOn_inv hF t).1.2 h), Matrix.zero_mul]
    rfl

/-- The trace bound is monotone in the constant. -/
private theorem apriori_trace_mono {S : Matrix n n ℂ} {hS : S.IsHermitian} {X : Finset n}
    {U U' : ℝ} (h : TraceGrowth hS X U) (hU : U ≤ U') : TraceGrowth hS X U' := fun T hT =>
  (h T hT).trans (mul_le_mul_of_nonneg_right hU (by linarith))

/-- A common shift on `D` in a block inside `D`, from (4.6) [fmm:two]. -/
private theorem apriori_shift {q σ₀ : ℝ} (hq : 0 < q) (hq' : q < 1) (hσ₀ : 0 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
      (hK : K.IsHermitian) (D : Finset n), IsUnit (compress K Dᶜ).det →
      ∀ (Z : Finset D) (U : ℝ), 1 ≤ U → TraceGrowth (schurOn_isHermitian hK D) Z U →
      ∀ X Y : Finset n, X ⊆ Z.map (Function.Embedding.subtype _) →
        Y ⊆ Z.map (Function.Embedding.subtype _) → ∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ σ₀ →
          ∫⁻ t, ENNReal.ofReal (hsOn (addOn K D t)⁻¹ X Y ^ q) ∂gaussianReal 0 (σ ^ 2) ≤
            ENNReal.ofReal (C * (σ : ℝ)⁻¹ * U ^ q) := by
  obtain ⟨C, hC, h⟩ := shift_moment_two hq hq' le_rfl hσ₀
  refine ⟨C, hC, fun {n} _ _ {K} hK D hF Z U hU hZ X Y hX hY σ hσ hσ' => ?_⟩
  refine (lintegral_mono fun t => ?_).trans (h (schurOn_isHermitian hK D) Z U hU hZ σ hσ hσ')
  rw [Real.rpow_zero, one_mul, ← apriori_inv hF t]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (apriori_hsOn_nonneg _ _ _) ?_ hq.le)
  refine (apriori_hsOn_mono _ hX hY).trans (le_of_eq ?_)
  exact (apriori_hsOn_submatrix _ _ _ _ _).symm

/-! ### Averages -/

/-- The noise law is a probability measure. -/
private theorem apriori_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- Jensen's inequality for a power below one, with a constant in front. -/
private theorem apriori_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Ω → ℝ≥0∞} {W : Ω → ℝ} {q c A : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hW : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω)
    (hWA : ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ ≤ ENNReal.ofReal A)
    (hG : ∀ᵐ ω ∂μ, G ω ≤ ENNReal.ofReal (c * W ω ^ q)) :
    ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal (c * A ^ q) := by
  refine (lintegral_mono_ae hG).trans ?_
  have h1 : ∀ ω, ENNReal.ofReal (c * W ω ^ q) = ENNReal.ofReal c * ENNReal.ofReal (W ω) ^ q :=
    fun ω => by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_rpow_of_nonneg (hW0 ω) hq.le]
  simp only [h1]
  rw [lintegral_const_mul _ (hW.ennreal_ofReal.pow_const q), ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_rpow_of_nonneg hA hq.le]
  gcongr
  have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun ω => ENNReal.ofReal (W ω))
    (g := fun _ => 1) hW.ennreal_ofReal.aemeasurable aemeasurable_const hq.le
    (sub_nonneg.2 hq'.le) (add_sub_cancel q 1)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at h2
  exact h2.trans (ENNReal.rpow_le_rpow hWA hq.le)

/-- A centred Gaussian variable is a multiple of a standard one. -/
private theorem apriori_gaussian (c : ℝ) {σ : ℝ≥0} (hc : c ^ 2 = (σ : ℝ) ^ 2) :
    MeasurePreserving (fun g : ℝ => c * g) (gaussianReal 0 1) (gaussianReal 0 (σ ^ 2)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq hc

/-- The rotation of two independent centred Gaussian variables of standard deviation `σ` to their
midpoint and half difference, of standard deviation `σ / √2`, before (4.8) [fmm:middle]. -/
private theorem apriori_rotate {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) (σ : ℝ≥0) :
    ∫⁻ t, ∫⁻ t', F (t, t') ∂gaussianReal 0 (σ ^ 2) ∂gaussianReal 0 (σ ^ 2) =
      ∫⁻ v, ∫⁻ u, F (u + v, u - v) ∂gaussianReal 0 ((σ / NNReal.sqrt 2) ^ 2)
        ∂gaussianReal 0 ((σ / NNReal.sqrt 2) ^ 2) := by
  have hs := apriori_gaussian (σ : ℝ) (σ := σ) rfl
  have ht := apriori_gaussian ((σ : ℝ) / Real.sqrt 2) (σ := σ / NNReal.sqrt 2) (by simp)
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) (-(Real.pi / 4)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨(ContinuousLinearMap.rotation (E := ℝ) (-(Real.pi / 4))).continuous.measurable,
      IsGaussian.map_rotation_eq_self (by simp) _⟩
  have h1 := (hs.prod hs).comp (Measure.measurePreserving_swap.comp hrot)
  have h2 : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.1 - p.2))
      ((gaussianReal 0 ((σ / NNReal.sqrt 2) ^ 2)).prod (gaussianReal 0 ((σ / NNReal.sqrt 2) ^ 2)))
      ((gaussianReal 0 (σ ^ 2)).prod (gaussianReal 0 (σ ^ 2))) := by
    have hm : Measurable fun p : ℝ × ℝ => (p.1 + p.2, p.1 - p.2) := by fun_prop
    refine ⟨hm, ?_⟩
    rw [← (ht.prod ht).map_eq, Measure.map_map hm (ht.prod ht).measurable, ← h1.map_eq]
    congr 1
    have hr : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := Real.sqrt_div_self
    funext p
    simp only [Function.comp_apply, ContinuousLinearMap.rotation_apply, Prod.swap_prod_mk,
      Prod.map_apply, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
      smul_eq_mul, hr, Prod.map_fst, Prod.map_snd]
    exact Prod.ext (by ring) (by ring)
  rw [← lintegral_prod _ hF.aemeasurable, ← h2.lintegral_comp hF]
  exact lintegral_prod_symm' _ (hF.comp h2.measurable)

/-- The first absolute moment of a centred Gaussian variable is bounded for `σ ≤ σ₀`. -/
private theorem apriori_abs_moment (σ₀ : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ≥0, (σ : ℝ) ≤ σ₀ →
    ∫⁻ v, ENNReal.ofReal (1 + |v|) ∂gaussianReal 0 (σ ^ 2) ≤ ENNReal.ofReal M := by
  have hi : Integrable (fun g : ℝ => 1 + σ₀ * |g|) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
    exact (integrable_const _).add (h.abs.const_mul σ₀)
  refine ⟨(∫⁻ g, ENNReal.ofReal (1 + σ₀ * |g|) ∂gaussianReal 0 1).toReal + 1, by positivity,
    fun σ hσ => ?_⟩
  rw [← (apriori_gaussian (σ : ℝ) (σ := σ) rfl).lintegral_comp
    (f := fun v : ℝ => ENNReal.ofReal (1 + |v|)) (by fun_prop)]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_toReal hi.lintegral_lt_top.ne]
  refine lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul, NNReal.abs_eq]
  gcongr

/-! ### The torus -/

variable {l : ℕ} [NeZero l]

/-- A compression of `K` depends only on the potential on the set. -/
private theorem apriori_compress_congr (sg lam κ E : ℝ) {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : ∀ x ∈ D, V x = V' x) :
    compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E V') D := by
  ext x y
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply]
  by_cases hxy : (x : Site l) = y
  · rw [hxy, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h _ y.property]
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy]

/-- The weight of a compression depends only on the compression. -/
private theorem apriori_weight_congr {sg lam κ E : ℝ} {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E V') D) :
    boxWeight sg lam κ E D V = boxWeight sg lam κ E D V' := by
  simp only [boxWeight, h]

/-- The weight is at least one. -/
private theorem apriori_one_le (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    1 ≤ boxWeight sg lam κ E D V := (opWeight_spec _).1

/-- The entries of `K` are measurable in the potential. -/
private theorem apriori_entry (sg lam κ E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => torusK sg lam κ E V x y := by
  by_cases h : x = y
  · subst h
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The weight with a mean removed is measurable in the potential. -/
private theorem apriori_weight_measurable (sg lam κ E : ℝ) (D B : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => boxWeight sg lam κ E D (centreOn B V) := by
  refine (opWeight_continuous (fun V : Site l → ℝ => compress_isHermitian
    (torusK_isHermitian sg lam κ E (centreOn B V)) D) ?_).measurable
  refine continuous_matrix fun x y => ?_
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases h : (x : Site l) = y
  · rw [h]
    simp only [Matrix.diagonal_apply_eq, centreOn]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The mean over `D` in an average over the noise acts as a common shift on `D` with standard
deviation `σ = κλ / √|D|`, §4.2 [ext:3.2]. -/
private theorem apriori_split (sg lam κ E : ℝ) (D : Finset (Site l)) {σ : ℝ≥0}
    (hσ : (σ : ℝ) = κ * lam / Real.sqrt D.card) {Φ : Matrix (Site l) (Site l) ℂ → ℝ≥0∞}
    (hΦ : ∀ {Ω : Type} [MeasurableSpace Ω] (A : Ω → Matrix (Site l) (Site l) ℂ),
      (∀ x y, Measurable fun ω => A ω x y) → Measurable fun ω => Φ (A ω)) :
    ∫⁻ V, Φ (torusK sg lam κ E V) ∂noiseLaw l =
      ∫⁻ V, ∫⁻ t, Φ (addOn (torusK sg lam κ E (withMean D 0 V)) D t) ∂gaussianReal 0 (σ ^ 2)
        ∂noiseLaw l := by
  rw [noise_split_mean D (hΦ _ (apriori_entry sg lam κ E))]
  refine lintegral_congr fun V => ?_
  have hm : Measurable fun t : ℝ =>
      Φ (addOn (torusK sg lam κ E (withMean D 0 V)) D t) := by
    refine hΦ _ fun x y => ?_
    simp only [addOn, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  rw [← (apriori_gaussian (-(σ : ℝ)) (σ := σ) (neg_sq _)).lintegral_comp hm]
  refine lintegral_congr fun g => ?_
  rw [torusK_withMean, addOn, hσ, neg_mul]

/-- The compression to the shifted set. -/
private theorem apriori_compress_addOn {n : Type*} [DecidableEq n] (K : Matrix n n ℂ)
    (D : Finset n) (t : ℝ) : compress (addOn K D t) D = compress K D + (t : ℂ) • 1 := by
  ext x y
  simp only [compress, addOn, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : x = y
  · subst h
    simp
  · have h' : (x : n) ≠ y := fun hxy => h (Subtype.ext hxy)
    simp [Matrix.diagonal_apply_ne _ h', Matrix.one_apply_ne h]

/-- The size of the shift by the mean over a set of `N` sites with `L² ≤ N ≤ (m L)²`: at most two,
and at least a multiple of `1 / √s`, §4.2 [ext:3.2]. -/
private theorem apriori_sigma {lam s κ : ℝ} (hS : IsScale lam s κ) {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hN : scaleLen lam s ^ 2 ≤ N) (hN' : (N : ℝ) ≤ (m * scaleLen lam s) ^ 2) :
    ∃ σ : ℝ≥0, (σ : ℝ) = κ * lam / Real.sqrt N ∧ 0 < σ ∧ (σ : ℝ) ≤ 2 ∧
      (σ : ℝ)⁻¹ ≤ 2 * m * Real.sqrt s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hS.one_le
  have hl := hS.lam_pos
  have hh : 0 < lam * Real.sqrt s := by positivity
  have hh1 := hS.h_le
  have hκ := hS.le_kappa
  have hκL := hS.kappa_le
  have hL : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hL1 : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  have hL1' : (1 : ℝ) ≤ scaleLen lam s := by exact_mod_cast hL1
  have hN0 : (scaleLen lam s : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
  change κ ≤ (scaleLen lam s : ℝ) ^ 2 at hκL
  set L : ℝ := (scaleLen lam s : ℝ)
  have hLh : L * (lam * Real.sqrt s) ≤ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hL.le hh.le
    rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
    linarith
  have hκ0 : 0 < κ := by
    by_contra hc
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (sq_nonneg (lam * Real.sqrt s))]
  have hNL : L ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hN0
  have hNm : Real.sqrt N ≤ m * L := Real.sqrt_le_left (by positivity) |>.2 hN'
  have hNpos : 0 < Real.sqrt N := by linarith
  have hσ : 0 < κ * lam / Real.sqrt N := by positivity
  refine ⟨⟨_, hσ.le⟩, rfl, hσ, ?_, ?_⟩
  · change κ * lam / Real.sqrt N ≤ 2
    rw [div_le_iff₀ hNpos]
    have h1 : lam * L ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ lam * L)]
    calc κ * lam ≤ L ^ 2 * lam := by gcongr
      _ = lam * L * L := by ring
      _ ≤ 2 * Real.sqrt N := by gcongr
  · change (κ * lam / Real.sqrt N)⁻¹ ≤ _
    rw [inv_div, div_le_iff₀ (by positivity)]
    calc Real.sqrt N ≤ m * L := hNm
      _ ≤ m * L * (κ * (lam * Real.sqrt s) ^ 2) := le_mul_of_one_le_right (by positivity) hκ
      _ = m * (L * (lam * Real.sqrt s)) * (Real.sqrt s * (κ * lam)) := by ring
      _ ≤ m * 2 * (Real.sqrt s * (κ * lam)) := by gcongr
      _ = _ := by ring

/-- The signs of the parameters of §4 [ext:3]. -/
private theorem apriori_scale {lam s κ : ℝ} (hS : IsScale lam s κ) :
    0 < κ ∧ 1 ≤ scaleLen lam s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hS.lam_pos (Real.sqrt_pos.2 hs0)
  refine ⟨?_, Nat.one_le_ceil_iff.2 (by positivity)⟩
  by_contra hc
  linarith [hS.le_kappa, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
    (sq_nonneg (lam * Real.sqrt s))]

/-- Removing the mean over `D` does not change the compression to the complement. -/
private theorem apriori_unit_mean {sg lam κ E : ℝ} {D : Finset (Site l)} {V : Site l → ℝ}
    (h : IsUnit (compress (torusK sg lam κ E V) Dᶜ).det) :
    IsUnit (compress (torusK sg lam κ E (withMean D 0 V)) Dᶜ).det := by
  rwa [apriori_compress_congr sg lam κ E (V := withMean D 0 V) (V' := V) fun x hx => by
    simp [withMean, Finset.mem_compl.1 hx]]

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem apriori_card_ge (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod l) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
    intro a k hk
    rcases le_total r k with h | h
    · refine min_le_of_left_le ?_
      rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · refine min_le_of_right_le ?_
      rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod l) + (p.1 : ZMod l),
      x.2 - (r : ZMod l) + (p.2 : ZMod l)) : Site l)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2))⟩
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- A ball of radius `r` on a torus of any side has at most `(2 r + 1)²` sites. -/
private theorem apriori_card_le (x : Site l) (r : ℕ) : (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist b a ≤ r →
      b ∈ (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod l) + (k : ZMod l) := by
    intro a b h
    refine Finset.mem_image.2 ?_
    rcases min_le_iff.1 h with h | h
    · refine ⟨r + (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨r - (a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
  have h2 : tball x r ⊆
      ((Finset.range (2 * r + 1)).image fun k : ℕ => x.1 - (r : ZMod l) + (k : ZMod l)) ×ˢ
        ((Finset.range (2 * r + 1)).image fun k : ℕ => x.2 - (r : ZMod l) + (k : ZMod l)) := by
    intro z hz
    have h := (Finset.mem_filter.1 hz).2
    exact Finset.mem_product.2 ⟨h1 _ _ ((le_max_left _ _).trans h),
      h1 _ _ ((le_max_right _ _).trans h)⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  gcongr <;> exact Finset.card_image_le.trans (Finset.card_range _).le

/-- (4.4) [fmm:trace] with a constant at least one. -/
private theorem apriori_trace : ∃ C : ℝ, 1 ≤ C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
    IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (V : Site l → ℝ) (D : Finset (Site l)) (z : Site l)
    (ρ : ℕ), 4 * scaleLen lam s ≤ ρ → 2 * ρ + 2 ≤ l → tball z ρ ⊆ D →
      TraceGrowth (schurOn_isHermitian (torusK_isHermitian sg lam κ E V) D)
        (Finset.univ.filter fun x : D => torusDist (x : Site l) z ≤ ρ - 4 * scaleLen lam s)
        (C * boxWeight sg lam κ E (tball z ρ) V) := by
  obtain ⟨C, hC, h⟩ := schur_traceGrowth
  refine ⟨max 1 C, le_max_left _ _, fun sg lam s κ E hsg hS l _ V D z ρ h1 h2 h3 => ?_⟩
  exact apriori_trace_mono (h sg lam s κ E hsg hS l V D z ρ h1 h2 h3)
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (apriori_one_le sg lam κ E _ V)))

/-- The sites of `D` near `z`, read as sites of the torus. -/
private theorem apriori_ball_map {D : Finset (Site l)} {z : Site l} {r : ℕ} (h : tball z r ⊆ D) :
    tball z r ⊆ (Finset.univ.filter fun x : D => torusDist (x : Site l) z ≤ r).map
      (Function.Embedding.subtype _) := fun x hx =>
  Finset.mem_map.2 ⟨⟨x, h hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (Finset.mem_filter.1 hx).2⟩, rfl⟩

/-- A ball of smaller radius is contained in the larger one. -/
private theorem apriori_ball_mono (x : Site l) {r r' : ℕ} (h : r ≤ r') :
    tball x r ⊆ tball x r' := fun _ hy =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2.trans h⟩

/-- With the mean over `D` removed, the potential on `D` is the centred one. -/
private theorem apriori_weight_mean (sg lam κ E : ℝ) {D D' : Finset (Site l)} (h : D' ⊆ D)
    (V : Site l → ℝ) :
    boxWeight sg lam κ E D' (withMean D 0 V) = boxWeight sg lam κ E D' (centreOn D V) :=
  apriori_weight_congr (apriori_compress_congr _ _ _ _ fun x hx => by
    simp [withMean, h hx])

/-- The first two moments of the weight with a mean removed, from (D2) of §4.1 [ext:3.1]. -/
private theorem apriori_weight_moment : ∃ A : ℝ, 1 ≤ A ∧ ∀ sg lam s κ E T : ℝ, IsEdgeSign sg →
    IsScale lam s κ → 1 ≤ T → shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 →
    ∀ (l : ℕ) [NeZero l], 2 * scaleLen lam s ≤ l → ∀ (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ →
    ∀ D ⊆ tball x ρ, ∀ B : Finset (Site l), scaleLen lam s ^ 2 ≤ B.card →
      ∫⁻ V, ENNReal.ofReal (boxWeight sg lam κ E D (centreOn B V)) ∂noiseLaw l ≤
          ENNReal.ofReal (A * (((ρ : ℝ) / scaleLen lam s) ^ 2 * T)) ∧
        ∫⁻ V, ENNReal.ofReal (boxWeight sg lam κ E D (centreOn B V) ^ 2) ∂noiseLaw l ≤
          ENNReal.ofReal (A * (((ρ : ℝ) / scaleLen lam s) ^ 2 * T) ^ 2) := by
  obtain ⟨C, hC⟩ := dirWeight_centred_moment
  refine ⟨max 1 (max (C 1) (C 2)), le_max_left _ _, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x ρ hρ D hD B hB
  have hT0 : 0 ≤ T := by linarith
  have h := hC sg lam s κ E T hsg hS hT hE l hl x ρ hρ D hD B hB
  constructor
  · have h1 := h 1
    simp only [pow_one] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (h 2).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

/-! ### Bounds without decay -/

/-- The weighted moment `B(x, y) = E [W̄(Q_x) ‖P_{Q_x} R P_{Q_y}‖₂^p]` of §4.4 [ext:3.4], with
`Q_z` the ball of radius `10L`. -/
def cutB {l : ℕ} [NeZero l] (sg lam κ E : ℝ) (L : ℕ) (p : ℝ) (x y : Site l) : ℝ≥0∞ :=
  ∫⁻ V, ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * L)) V *
    hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ p) ∂noiseLaw l

/-- The a priori bound after (4.7) [fmm:one] and (10.6) [disp:two-cuts:6]: moments below one of a
block of the resolvent, at every displacement. The power of `s` is `1/2`. -/
theorem block_apriori {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E T : ℝ, IsEdgeSign sg → IsScale lam s κ → 1 ≤ T →
      shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 → ∀ (l : ℕ) [NeZero l],
      500 * scaleLen lam s ≤ l → ∀ x y : Site l,
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s)) ^ q) ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.sqrt s * T ^ q) := by
  obtain ⟨C₁, hC₁, hsh⟩ := apriori_shift hq hq' (σ₀ := 2) two_pos
  obtain ⟨C₂, hC₂, htr⟩ := apriori_trace
  obtain ⟨A, hA, hmom⟩ := apriori_weight_moment
  refine ⟨C₁ * 84 * (C₂ * (A * 196) + C₂ * (A * 196)) ^ q, by positivity, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x y
  have := apriori_prob l
  obtain ⟨hκ0, hL1⟩ := apriori_scale hS
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast hL1
  have hT0 : 0 ≤ T := by linarith
  set L := scaleLen lam s with hLdef
  set D := tball x (14 * L) ∪ tball y (14 * L) with hD
  have hDx : tball x (14 * L) ⊆ D := Finset.subset_union_left
  have hDy : tball y (14 * L) ⊆ D := Finset.subset_union_right
  have hN : L ^ 2 ≤ D.card :=
    (Nat.pow_le_pow_left (by omega) 2).trans
      ((apriori_card_ge x (by omega : 2 * (14 * L) + 1 ≤ l)).trans (Finset.card_le_card hDx))
  have hN' : (D.card : ℝ) ≤ (42 * L) ^ 2 := by
    have h1 : D.card ≤ (42 * L) ^ 2 := by
      refine (Finset.card_union_le _ _).trans ((add_le_add (apriori_card_le _ _)
        (apriori_card_le _ _)).trans ?_)
      nlinarith
    exact_mod_cast h1
  obtain ⟨σ, hσ, hσ0, hσ2, hσi⟩ := apriori_sigma hS (by norm_num) hN hN'
  rw [apriori_split sg lam κ E D hσ
    (Φ := fun M => ENNReal.ofReal (hsOn M⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ q))
    fun _ hM => apriori_measurable hM _ _ q]
  have hmx := (hmom sg lam s κ E T hsg hS hT hE l (by omega) x (14 * L) (by omega) _ subset_rfl
    D hN).1
  have hmy := (hmom sg lam s κ E T hsg hS hT hE l (by omega) y (14 * L) (by omega) _ subset_rfl
    D hN).1
  have hρ : ((14 * L : ℕ) : ℝ) / L = 14 := by
    push_cast
    field_simp
  rw [← hLdef, hρ] at hmx hmy
  have hWx := apriori_weight_measurable sg lam κ E (tball x (14 * L)) D
  have hWy := apriori_weight_measurable sg lam κ E (tball y (14 * L)) D
  have h1x := fun V : Site l → ℝ => apriori_one_le sg lam κ E (tball x (14 * L)) (centreOn D V)
  have h1y := fun V : Site l → ℝ => apriori_one_le sg lam κ E (tball y (14 * L)) (centreOn D V)
  refine (apriori_average (c := C₁ * (σ : ℝ)⁻¹)
    (A := C₂ * (A * (14 ^ 2 * T)) + C₂ * (A * (14 ^ 2 * T)))
    (W := fun V => C₂ * boxWeight sg lam κ E (tball x (14 * L)) (centreOn D V) +
      C₂ * boxWeight sg lam κ E (tball y (14 * L)) (centreOn D V)) hq hq' (by positivity)
    (by positivity) (by fun_prop) (fun V => ?_) ?_ ?_).trans ?_
  · nlinarith [h1x V, h1y V]
  · have h2 : ∀ V : Site l → ℝ,
        ENNReal.ofReal (C₂ * boxWeight sg lam κ E (tball x (14 * L)) (centreOn D V) +
          C₂ * boxWeight sg lam κ E (tball y (14 * L)) (centreOn D V)) =
        ENNReal.ofReal C₂ * ENNReal.ofReal
            (boxWeight sg lam κ E (tball x (14 * L)) (centreOn D V)) +
          ENNReal.ofReal C₂ * ENNReal.ofReal
            (boxWeight sg lam κ E (tball y (14 * L)) (centreOn D V)) := by
      intro V
      rw [ENNReal.ofReal_add (by nlinarith [h1x V]) (by nlinarith [h1y V]),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp only [h2]
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hWx.ennreal_ofReal,
      lintegral_const_mul _ hWy.ennreal_ofReal, ENNReal.ofReal_add (by positivity)
        (by positivity), ENNReal.ofReal_mul (by positivity)]
    gcongr
  · filter_upwards [torusK_ae_isUnit (l := l) sg E hS.lam_pos.ne' hκ0.ne'] with V hV
    have hU := apriori_unit_mean (D := D) (hV.2 Dᶜ)
    have hx := htr sg lam s κ E hsg hS l (withMean D 0 V) D x (14 * L) (by omega) (by omega) hDx
    have hy := htr sg lam s κ E hsg hS l (withMean D 0 V) D y (14 * L) (by omega) (by omega) hDy
    rw [apriori_weight_mean sg lam κ E hDx] at hx
    rw [apriori_weight_mean sg lam κ E hDy] at hy
    refine hsh (torusK_isHermitian sg lam κ E (withMean D 0 V)) D hU _ _ ?_ (hx.union hy) _ _
      ?_ ?_ σ hσ0 hσ2
    · nlinarith [h1x V, h1y V]
    · rw [Finset.map_union, ← hLdef, show 14 * L - 4 * L = 10 * L by omega]
      exact (apriori_ball_map ((apriori_ball_mono x (by omega)).trans hDx)).trans
        Finset.subset_union_left
    · rw [Finset.map_union, ← hLdef, show 14 * L - 4 * L = 10 * L by omega]
      exact (apriori_ball_map ((apriori_ball_mono y (by omega)).trans hDy)).trans
        Finset.subset_union_right
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [show C₂ * (A * (14 ^ 2 * T)) + C₂ * (A * (14 ^ 2 * T)) =
      (C₂ * (A * 196) + C₂ * (A * 196)) * T by ring, Real.mul_rpow (by positivity) hT0]
    calc C₁ * (σ : ℝ)⁻¹ * ((C₂ * (A * 196) + C₂ * (A * 196)) ^ q * T ^ q) ≤
        C₁ * (2 * 42 * Real.sqrt s) * ((C₂ * (A * 196) + C₂ * (A * 196)) ^ q * T ^ q) := by
          gcongr
      _ = _ := by ring

/-- The bound for `B(x, y)` without decay, end of §4.4 [ext:3.4], and the initial bound of
§10.3 [ss:two-cuts:3]. -/
theorem cutB_apriori {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E T : ℝ, IsEdgeSign sg → IsScale lam s κ → 1 ≤ T →
      shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 → ∀ (l : ℕ) [NeZero l],
      500 * scaleLen lam s ≤ l → ∀ x y : Site l,
        cutB sg lam κ E (scaleLen lam s) p x y ≤
          ENNReal.ofReal (C * s ^ (1 / 4 : ℝ) * T ^ (1 + p)) := by
  obtain ⟨C₁, hC₁, hblock⟩ := block_apriori (q := 2 * p) (by linarith) (by linarith)
  obtain ⟨A, hA, hmom⟩ := apriori_weight_moment
  refine ⟨(A * 100 ^ 2) ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x y
  obtain ⟨-, hL1⟩ := apriori_scale hS
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast hL1
  have hT0 : 0 < T := by linarith
  have hs0 : 0 < s := by linarith [hS.one_le]
  have h1 := hblock sg lam s κ E T hsg hS hT hE l hl x y
  set L := scaleLen lam s with hLdef
  have h2 := (hmom sg lam s κ E T hsg hS hT hE l (by omega) x (10 * L) (by omega) _ subset_rfl
    (tball x (10 * L)) ((Nat.pow_le_pow_left (by omega) 2).trans
      (apriori_card_ge x (by omega : 2 * (10 * L) + 1 ≤ l)))).2
  have hρ : ((10 * L : ℕ) : ℝ) / L = 10 := by
    push_cast
    field_simp
  rw [← hLdef, hρ] at h2
  have hm := apriori_weight_measurable sg lam κ E (tball x (10 * L)) (tball x (10 * L))
  have h3 := ENNReal.lintegral_mul_norm_pow_le (μ := noiseLaw l)
    (f := fun V => ENNReal.ofReal
      (boxWeight sg lam κ E (tball x (10 * L)) (centreOn (tball x (10 * L)) V) ^ 2))
    (g := fun V => ENNReal.ofReal
      (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ (2 * p)))
    (hm.pow_const 2).ennreal_ofReal.aemeasurable
    (apriori_measurable (apriori_entry sg lam κ E) _ _ _).aemeasurable
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ∀ V : Site l → ℝ, ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * L)) V *
      hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ p) =
      ENNReal.ofReal
        (boxWeight sg lam κ E (tball x (10 * L)) (centreOn (tball x (10 * L)) V) ^ 2) ^
          (1 / 2 : ℝ) * ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L))
            (tball y (10 * L)) ^ (2 * p)) ^ (1 / 2 : ℝ) := by
    intro V
    have hW : 0 ≤ boxWeight sg lam κ E (tball x (10 * L)) (centreOn (tball x (10 * L)) V) :=
      zero_le_one.trans (apriori_one_le _ _ _ _ _ _)
    have hH := apriori_hsOn_nonneg (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hW,
      ← Real.rpow_mul hH, show 2 * p * (1 / 2) = p by ring]
    rfl
  simp only [cutB, h4]
  refine h3.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h2 (by norm_num))
    (ENNReal.rpow_le_rpow h1 (by norm_num))).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : (A * (10 ^ 2 * T) ^ 2) ^ (1 / 2 : ℝ) = (A * 100 ^ 2) ^ (1 / 2 : ℝ) * T := by
    rw [show A * (10 ^ 2 * T) ^ 2 = A * 100 ^ 2 * T ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow (T ^ 2),
      Real.sqrt_sq hT0.le]
  have e2 : (C₁ * Real.sqrt s * T ^ (2 * p)) ^ (1 / 2 : ℝ) =
      C₁ ^ (1 / 2 : ℝ) * s ^ (1 / 4 : ℝ) * T ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₁.le (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le, ← Real.rpow_mul hT0.le]
    norm_num
    left
    ring_nf
  rw [e1, e2, Real.rpow_add hT0, Real.rpow_one]
  ring

/-- (4.8) [fmm:middle] before the square root, at the exponent `q = 2p`, for two disjoint balls of
the same radius and independent shifts of standard deviation `σ`; all other variables are
fixed. -/
theorem middle_moment {q σ₀ : ℝ} (hq : 0 < q) (hq' : q < 1) (hσ₀ : 0 < σ₀) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (V : Site l → ℝ)
      (i j : Site l) (ρ : ℕ), 4 * scaleLen lam s ≤ ρ → 2 * ρ + 2 ≤ l →
      Disjoint (tball i ρ) (tball j ρ) →
      IsUnit (compress (torusK sg lam κ E V) (tball i ρ ∪ tball j ρ)ᶜ).det →
      ∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ σ₀ →
        ∫⁻ t, ∫⁻ t', ENNReal.ofReal (hsOn
            (addOn (addOn (torusK sg lam κ E V) (tball i ρ) t) (tball j ρ) t')⁻¹
            (tball i (ρ - 4 * scaleLen lam s)) (tball j (ρ - 4 * scaleLen lam s)) ^ q)
            ∂gaussianReal 0 (σ ^ 2) ∂gaussianReal 0 (σ ^ 2) ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹ * (boxWeight sg lam κ E (tball i ρ) V *
            boxWeight sg lam κ E (tball j ρ) V) ^ q) := by
  obtain ⟨C₁, hC₁, hsh⟩ := apriori_shift hq hq' hσ₀
  obtain ⟨C₂, hC₂, htr⟩ := apriori_trace
  obtain ⟨M, hM, habs⟩ := apriori_abs_moment σ₀
  refine ⟨C₁ * Real.sqrt 2 * (2 * C₂) ^ q * M, by positivity, ?_⟩
  intro sg lam s κ E hsg hS l _ V i j ρ hρ hl hij hF σ hσ hσ'
  obtain ⟨hκ0, -⟩ := apriori_scale hS
  have hκl : κ * lam ≠ 0 := (mul_pos hκ0 hS.lam_pos).ne'
  set r := ρ - 4 * scaleLen lam s with hr
  set Wi := boxWeight sg lam κ E (tball i ρ) V with hWi
  set Wj := boxWeight sg lam κ E (tball j ρ) V with hWj
  have h1i : 1 ≤ Wi := apriori_one_le _ _ _ _ _ _
  have h1j : 1 ≤ Wj := apriori_one_le _ _ _ _ _ _
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (hsOn
      (addOn (addOn (torusK sg lam κ E V) (tball i ρ) p.1) (tball j ρ) p.2)⁻¹
      (tball i r) (tball j r) ^ q) := by
    refine apriori_measurable (fun x y => ?_) _ _ q
    simp only [addOn, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  rw [apriori_rotate hmeas σ]
  set τ : ℝ≥0 := σ / NNReal.sqrt 2 with hτ
  have hsq : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  have hτc : (τ : ℝ) = σ / Real.sqrt 2 := by simp [hτ]
  have hτ0 : 0 < τ := div_pos hσ (NNReal.sqrt_pos.2 two_pos)
  have hτ' : (τ : ℝ) ≤ σ₀ := by
    rw [hτc]
    exact (div_le_self σ.coe_nonneg hsq).trans hσ'
  have hτi : (τ : ℝ)⁻¹ = Real.sqrt 2 * (σ : ℝ)⁻¹ := by rw [hτc, inv_div, div_eq_mul_inv]
  have key : ∀ v : ℝ, ∫⁻ u, ENNReal.ofReal (hsOn
      (addOn (addOn (torusK sg lam κ E V) (tball i ρ) (u + v)) (tball j ρ) (u - v))⁻¹
      (tball i r) (tball j r) ^ q) ∂gaussianReal 0 (τ ^ 2) ≤
        ENNReal.ofReal (C₁ * (τ : ℝ)⁻¹ * ((2 * C₂) ^ q * (Wi * Wj) ^ q)) *
          ENNReal.ofReal (1 + |v|) := by
    intro v
    set V' : Site l → ℝ := fun x => if x ∈ tball i ρ then V x - v / (κ * lam) else
      if x ∈ tball j ρ then V x + v / (κ * lam) else V x with hV'
    set D := tball i ρ ∪ tball j ρ with hD
    have hDi : tball i ρ ⊆ D := Finset.subset_union_left
    have hDj : tball j ρ ⊆ D := Finset.subset_union_right
    have hvi : κ * lam * (v / (κ * lam)) = v := mul_div_cancel₀ _ hκl
    have hvi' : (κ : ℂ) * lam * (v / (κ * lam)) = v := by
      exact_mod_cast congrArg (fun z : ℝ => (z : ℂ)) hvi
    have hj : ∀ x ∈ tball j ρ, x ∉ tball i ρ := fun x hx h =>
      Finset.disjoint_left.1 hij h hx
    have hadd : ∀ u : ℝ, addOn (addOn (torusK sg lam κ E V) (tball i ρ) (u + v)) (tball j ρ)
        (u - v) = addOn (torusK sg lam κ E V') D u := by
      intro u
      ext x y
      simp only [addOn, torusK, torusH, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.diagonal_apply_eq, hV', hD, Finset.mem_union]
        by_cases hx : x ∈ tball i ρ
        · have hx' : x ∉ tball j ρ := fun h => hj x h hx
          simp only [hx, hx', true_or, ite_true, ite_false]
          push_cast
          linear_combination -hvi'
        · by_cases hx' : x ∈ tball j ρ
          · simp only [hx, hx', or_true, ite_true, ite_false]
            push_cast
            linear_combination hvi'
          · simp only [hx, hx', or_false, ite_false, add_zero]
      · simp only [Matrix.diagonal_apply_ne _ hxy, add_zero]
    have hw : ∀ (B : Finset (Site l)) (a : ℝ), |a| = |v| →
        (∀ x ∈ B, κ * lam * V' x = κ * lam * V x - a) →
          boxWeight sg lam κ E B V' ≤ (1 + |v|) * boxWeight sg lam κ E B V := by
      intro B a ha hB
      rw [← ha]
      refine opWeight_shift_le (compress_isHermitian (torusK_isHermitian sg lam κ E V) B)
        (compress_isHermitian (torusK_isHermitian sg lam κ E V') B) ?_
      ext x y
      simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      by_cases h : x = y
      · subst h
        have hx : (κ : ℂ) * lam * V' x = κ * lam * V x - a := by
          exact_mod_cast congrArg (fun z : ℝ => (z : ℂ)) (hB x x.property)
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        push_cast
        linear_combination -hx
      · have h' : (x : Site l) ≠ y := fun hxy => h (Subtype.ext hxy)
        simp only [Matrix.diagonal_apply_ne _ h', Matrix.one_apply_ne h, mul_zero, add_zero]
    have hwi : boxWeight sg lam κ E (tball i ρ) V' ≤ (1 + |v|) * Wi := by
      refine hw _ v rfl fun x hx => ?_
      simp only [hV', hx, ite_true]
      linear_combination -hvi
    have hwj : boxWeight sg lam κ E (tball j ρ) V' ≤ (1 + |v|) * Wj := by
      refine hw _ (-v) (abs_neg v) fun x hx => ?_
      simp only [hV', hx, hj x hx, ite_true, ite_false]
      linear_combination hvi
    have hF' : IsUnit (compress (torusK sg lam κ E V') Dᶜ).det := by
      rwa [apriori_compress_congr sg lam κ E (V := V') (V' := V) fun x hx => ?_]
      have hx' := Finset.mem_compl.1 hx
      simp only [hD, Finset.mem_union, not_or] at hx'
      simp only [hV', hx'.1, hx'.2, ite_false]
    have hti := htr sg lam s κ E hsg hS l V' D i ρ hρ hl hDi
    have htj := htr sg lam s κ E hsg hS l V' D j ρ hρ hl hDj
    have hv1 : 1 ≤ 1 + |v| := le_add_of_nonneg_right (abs_nonneg v)
    have hWW : Wi + Wj ≤ 2 * (Wi * Wj) := by nlinarith
    have hU : C₂ * boxWeight sg lam κ E (tball i ρ) V' +
        C₂ * boxWeight sg lam κ E (tball j ρ) V' ≤ 2 * C₂ * (Wi * Wj) * (1 + |v|) := by
      calc _ ≤ C₂ * ((1 + |v|) * Wi) + C₂ * ((1 + |v|) * Wj) := by gcongr
        _ = C₂ * (1 + |v|) * (Wi + Wj) := by ring
        _ ≤ C₂ * (1 + |v|) * (2 * (Wi * Wj)) := by gcongr
        _ = _ := by ring
    have hWW1 : 1 ≤ Wi * Wj := one_le_mul_of_one_le_of_one_le h1i h1j
    have hU1 : 1 ≤ 2 * C₂ * (Wi * Wj) * (1 + |v|) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hWW1) hv1
    simp only [hadd]
    refine (hsh (torusK_isHermitian sg lam κ E V') D hF' _ _ hU1
      (apriori_trace_mono (hti.union htj) hU) _ _ ?_ ?_ τ hτ0 hτ').trans ?_
    · rw [Finset.map_union]
      exact (apriori_ball_map ((apriori_ball_mono i (Nat.sub_le _ _)).trans hDi)).trans
        Finset.subset_union_left
    · rw [Finset.map_union]
      exact (apriori_ball_map ((apriori_ball_mono j (Nat.sub_le _ _)).trans hDj)).trans
        Finset.subset_union_right
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), mul_assoc (C₁ * (τ : ℝ)⁻¹)]
      have h5 : (1 + |v|) ^ q ≤ 1 + |v| := by
        simpa using Real.rpow_le_rpow_of_exponent_le hv1 hq'.le
      gcongr
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul_right (habs τ hτ') _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), hτi]
  congr 1
  ring

/-- (10.5) [disp:two-cuts:5], squared: the comparison of the two bounds (4.7) [fmm:one] for a block
of the resolvent with data `Y` outside the shifted ball. The output on the right is the whole
ball. -/
theorem outer_comparison {p k σ₀ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) (hk : 0 ≤ k)
    (hσ₀ : 0 < σ₀) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ →
    ∀ (l : ℕ) [NeZero l] (V : Site l → ℝ) (z : Site l) (ρ : ℕ), 4 * scaleLen lam s ≤ ρ →
      2 * ρ + 2 ≤ l → ∀ Y : Finset (Site l), Disjoint Y (tball z ρ) →
      IsUnit (compress (torusK sg lam κ E V) (tball z ρ)ᶜ).det → ∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ σ₀ →
        ∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ k * hsOn (addOn (torusK sg lam κ E V) (tball z ρ) t)⁻¹
            (tball z (ρ - 4 * scaleLen lam s)) Y ^ (2 * p)) ∂gaussianReal 0 (σ ^ 2) ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹ * boxWeight sg lam κ E (tball z ρ) V ^ p) *
            (∫⁻ t, ENNReal.ofReal (hsOn (addOn (torusK sg lam κ E V) (tball z ρ) t)⁻¹
              (tball z ρ) Y ^ p) ∂gaussianReal 0 (σ ^ 2)) ^ 2 := by
  obtain ⟨C₁, hC₁, hup⟩ := shift_moment_one (q := 2 * p) (by linarith) (by linarith) hk hσ₀
  obtain ⟨c, hc, hlow⟩ := shift_moment_lower hp hσ₀
  obtain ⟨C₂, hC₂, htr⟩ := apriori_trace
  refine ⟨C₁ * C₂ ^ p * (c ^ 2)⁻¹, by positivity, ?_⟩
  intro sg lam s κ E hsg hS l _ V z ρ hρ hl Y hY hF σ hσ hσ'
  set D := tball z ρ with hD
  set K := torusK sg lam κ E V with hK
  have hYc : ∀ y : Y, (y : Site l) ∈ (Dᶜ : Finset (Site l)) := fun y =>
    Finset.mem_compl.2 (Finset.disjoint_left.1 hY y.property)
  set B : Matrix D Y ℂ := (schurCol K D).submatrix id fun y => ⟨y, hYc y⟩ with hB
  have hcol : ∀ t : ℝ, (addOn K D t)⁻¹.submatrix (Function.Embedding.subtype (· ∈ D))
      (Function.Embedding.subtype (· ∈ Y)) =
        (schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ))⁻¹ * B := by
    intro t
    ext x y
    exact congrFun (congrFun (apriori_inv_col hF t) x) ⟨y, hYc y⟩
  have hmapY : (Finset.univ : Finset Y).map (Function.Embedding.subtype (· ∈ Y)) = Y := by
    rw [Finset.univ_eq_attach, Finset.attach_map_val]
  have hmapD : (Finset.univ : Finset D).map (Function.Embedding.subtype (· ∈ D)) = D := by
    rw [Finset.univ_eq_attach, Finset.attach_map_val]
  have hSh := schurOn_isHermitian (torusK_isHermitian sg lam κ E V) D
  have hZ := htr sg lam s κ E hsg hS l V D z ρ hρ hl subset_rfl
  have h1 : 1 ≤ boxWeight sg lam κ E D V := apriori_one_le _ _ _ _ _ _
  have hu := hup hSh _ _ (one_le_mul_of_one_le_of_one_le hC₂ h1) hZ B σ hσ hσ'
  have hlo := hlow hSh B σ hσ hσ'
  have hreg : 0 ≤ regNorm hSh B := Real.sqrt_nonneg _
  have hR : ∫⁻ t, ENNReal.ofReal (hsOn (addOn K D t)⁻¹ D Y ^ p) ∂gaussianReal 0 (σ ^ 2) =
      ∫⁻ t, ENNReal.ofReal (hsOn ((schurOn K D + (t : ℂ) • (1 : Matrix D D ℂ))⁻¹ * B)
        Finset.univ Finset.univ ^ p) ∂gaussianReal 0 (σ ^ 2) := by
    refine lintegral_congr fun t => ?_
    rw [← hcol t, apriori_hsOn_submatrix, hmapY, hmapD]
  rw [hR]
  refine (lintegral_mono fun t => ?_).trans (hu.trans ?_)
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [← hcol t, apriori_hsOn_submatrix, hmapY]
    have h2 := apriori_hsOn_mono (addOn K D t)⁻¹
      (apriori_ball_map (D := D) (apriori_ball_mono z (Nat.sub_le ρ (4 * scaleLen lam s))))
      (subset_refl Y)
    have h3 := apriori_hsOn_nonneg (addOn K D t)⁻¹ (tball z (ρ - 4 * scaleLen lam s)) Y
    gcongr
  · refine le_trans (le_of_eq ?_) (mul_le_mul_right (pow_le_pow_left₀ zero_le hlo 2) _)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 2 * p / 2 = p by ring, Real.mul_rpow (by positivity) (by positivity),
      show 2 * p = p * 2 by ring, Real.rpow_mul hreg, Real.rpow_two]
    field_simp

/-- Moments below one of the whole inverse of a compression, for the exceptional events of
§4.4 [ext:3.4] and §4.6 [ext:3.6]; `D` may be the whole torus. -/
theorem dirInv_moment {q : ℝ} (hq : 0 < q) (hq' : q < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ E T : ℝ, IsEdgeSign sg → IsScale lam s κ → 1 ≤ T →
      shiftedEdge lam ≤ E + (T - 1) * (lam * Real.sqrt s) ^ 2 → ∀ (l : ℕ) [NeZero l],
      2 * scaleLen lam s ≤ l → ∀ (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ → ∀ D ⊆ tball x ρ,
      scaleLen lam s ^ 2 ≤ D.card →
        ∫⁻ V, ENNReal.ofReal (hsOn (compress (torusK sg lam κ E V) D)⁻¹ Finset.univ
            Finset.univ ^ q) ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.sqrt s * ((ρ : ℝ) / scaleLen lam s) ^ 3 * T ^ q) := by
  obtain ⟨C₁, hC₁, hsh⟩ := shift_moment_two hq hq' le_rfl (σ₀ := 2) two_pos
  obtain ⟨A, hA, hmom⟩ := apriori_weight_moment
  refine ⟨C₁ * 6 * A ^ q, by positivity, ?_⟩
  intro sg lam s κ E T hsg hS hT hE l _ hl x ρ hρ D hD hN
  have := apriori_prob l
  obtain ⟨hκ0, hL1⟩ := apriori_scale hS
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast hL1
  have hT0 : 0 ≤ T := by linarith
  have hm1 := (hmom sg lam s κ E T hsg hS hT hE l hl x ρ hρ D hD D hN).1
  set L := scaleLen lam s with hLdef
  have hr1 : 1 ≤ (ρ : ℝ) / L := by
    rw [le_div_iff₀ hL0, one_mul]
    exact_mod_cast hρ
  have hN' : (D.card : ℝ) ≤ (3 * ((ρ : ℝ) / L) * L) ^ 2 := by
    rw [mul_assoc, div_mul_cancel₀ _ hL0.ne']
    have h1 : D.card ≤ (3 * ρ) ^ 2 :=
      (Finset.card_le_card hD).trans ((apriori_card_le x ρ).trans
        (Nat.pow_le_pow_left (by omega) 2))
    exact_mod_cast h1
  set a := (ρ : ℝ) / L with ha
  obtain ⟨σ, hσ, hσ0, hσ2, hσi⟩ := apriori_sigma hS (by positivity) hN hN'
  have hφ : ∀ {Ω : Type} [MeasurableSpace Ω] (M : Ω → Matrix (Site l) (Site l) ℂ),
      (∀ x y, Measurable fun ω => M ω x y) →
        Measurable fun ω => ENNReal.ofReal (hsOn (compress (M ω) D)⁻¹ Finset.univ
          Finset.univ ^ q) :=
    fun M hM => apriori_measurable (A := fun ω => compress (M ω) D) (fun x y => hM x y) _ _ q
  rw [apriori_split sg lam κ E D hσ
    (Φ := fun M => ENNReal.ofReal (hsOn (compress M D)⁻¹ Finset.univ Finset.univ ^ q)) hφ]
  refine (apriori_average (c := C₁ * (σ : ℝ)⁻¹) (A := A * (a ^ 2 * T))
    (W := fun V => boxWeight sg lam κ E D (centreOn D V)) hq hq' (by positivity) (by positivity)
    (apriori_weight_measurable _ _ _ _ _ _)
    (fun V => zero_le_one.trans (apriori_one_le _ _ _ _ _ _)) hm1
    (Filter.Eventually.of_forall fun V => ?_)).trans ?_
  · have hH := compress_isHermitian (torusK_isHermitian sg lam κ E (withMean D 0 V)) D
    have h1 : boxWeight sg lam κ E D (centreOn D V) = opWeight hH :=
      (apriori_weight_mean sg lam κ E subset_rfl V).symm
    have h2 := hsh hH Finset.univ _ (opWeight_spec hH).1
      (traceGrowth_univ hH (opWeight_spec hH).2.1) σ hσ0 hσ2
    simp only [Real.rpow_zero, one_mul] at h2
    simp only [apriori_compress_addOn, h1]
    exact h2
  · refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (a ^ 2) ^ q ≤ a ^ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hr1 : 1 ≤ a ^ 2) hq'.le
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hT0]
    calc C₁ * (σ : ℝ)⁻¹ * (A ^ q * ((a ^ 2) ^ q * T ^ q)) ≤
        C₁ * (2 * (3 * a) * Real.sqrt s) * (A ^ q * (a ^ 2 * T ^ q)) := by gcongr
      _ = _ := by ring

end AndersonEdge
