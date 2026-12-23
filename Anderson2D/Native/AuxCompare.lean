module

public import Anderson2D.Native.Defs
public import Anderson2D.Native.TerminalHG
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Sampling.Fourth
public import Anderson2D.Comparison.PassGrowth

/-!
# Comparison on the auxiliary torus

The truncated energy, integrals of bounded functions under laws close in total variation, and
the bound on the truncated energy of the scattering matrix at height `√η_f` under the exposed law
on the auxiliary torus from the native output.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native Anderson2D.Comparison

noncomputable section

namespace Anderson2D.Native

/-- The truncated energy `T_r(S) = Σ_x Σ_{torusDist(x,y) ≤ r} r²_{xy}|S_{yx}|²`. -/
def ctTrunc {L : ℕ} [NeZero L] (r : ℝ) (S : Matrix (Site L) (Site L) ℂ) : ℝ :=
  ∑ x, ∑ y, if (torusDist x y : ℝ) ≤ r then chordSq L x y * ‖S y x‖ ^ 2 else 0

/-! ### Total variation on bounded functions -/

/-- One side of (TV): if `μ(S) ≤ ν(S) + ε` on measurable sets and `0 ≤ f ≤ B`, then
`∫ f dμ ≤ ∫ f dν + Bε` (layer-cake formula). -/
private theorem auxCmp_tv_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε B : ℝ) (hε : 0 ≤ ε) (hB0 : 0 ≤ B)
    (h : ∀ S, MeasurableSet S → μ.real S ≤ ν.real S + ε) (f : α → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν + B * ε := by
  have hlc : ∀ m : Measure α, ∫⁻ x, ENNReal.ofReal (f x) ∂m =
      ∫⁻ t in Set.Ioi 0, m {a | t < f a} := fun m =>
    lintegral_eq_lintegral_meas_lt m (ae_of_all _ h0) hf.aemeasurable
  have hset : ∀ t, MeasurableSet {a | t < f a} := fun t => measurableSet_lt measurable_const hf
  have hpt : ∀ t, μ {a | t < f a} ≤
      ν {a | t < f a} + (Set.Iio B).indicator (fun _ => ENNReal.ofReal ε) t := by
    intro t
    by_cases ht : t < B
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 ht)]
      have h1 := h _ (hset t)
      rw [measureReal_def, measureReal_def] at h1
      calc μ {a | t < f a} = ENNReal.ofReal (μ {a | t < f a}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal ((ν {a | t < f a}).toReal + ε) := ENNReal.ofReal_le_ofReal h1
        _ ≤ ENNReal.ofReal (ν {a | t < f a}).toReal + ENNReal.ofReal ε := ENNReal.ofReal_add_le
        _ = _ := by rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have he : {a | t < f a} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hB a).trans (not_lt.1 ht)
      rw [he, measure_empty]
      exact bot_le
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂ν + ENNReal.ofReal (B * ε) := by
    rw [hlc μ, hlc ν]
    calc ∫⁻ t in Set.Ioi 0, μ {a | t < f a}
        ≤ ∫⁻ t in Set.Ioi 0, (ν {a | t < f a} +
            (Set.Iio B).indicator (fun _ => ENNReal.ofReal ε) t) := lintegral_mono hpt
      _ = (∫⁻ t in Set.Ioi 0, ν {a | t < f a}) +
            ∫⁻ t in Set.Ioi 0, (Set.Iio B).indicator (fun _ => ENNReal.ofReal ε) t :=
          lintegral_add_right _ (measurable_const.indicator measurableSet_Iio)
      _ = _ := by
          rw [lintegral_indicator_const measurableSet_Iio,
            Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo,
            sub_zero, ← ENNReal.ofReal_mul hε, mul_comm ε B]
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ∫⁻ _, ENNReal.ofReal B ∂ν :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hB x)
      _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hf.aestronglyMeasurable]
  calc (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal
      ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂ν + ENNReal.ofReal (B * ε)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hlin
    _ = _ := by
        rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (mul_nonneg hB0 hε)]

/-- (TV) Bounded functions under laws at total-variation distance `ε`. -/
theorem ct_tv_integral {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε B : ℝ)
    (h : ∀ S, MeasurableSet S → |μ.real S - ν.real S| ≤ ε) (f : α → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ B * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h ∅ MeasurableSet.empty)
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := (h0 x₀).trans (hB x₀)
  have h1 := auxCmp_tv_one μ ν ε B hε hB0 (fun S hS => by
    have := h S hS; linarith [le_abs_self (μ.real S - ν.real S)]) f hf h0 hB
  have h2 := auxCmp_tv_one ν μ ε B hε hB0 (fun S hS => by
    have := h S hS; linarith [neg_abs_le (μ.real S - ν.real S)]) f hf h0 hB
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ### Deterministic bounds on the auxiliary torus -/

section Deterministic

variable {L : ℕ} [NeZero L]

/-- The squared doubled chord distance is nonnegative. -/
private theorem auxCmp_chordSq_nonneg (x y : Site L) : 0 ≤ chordSq L x y := by
  unfold chordSq
  positivity

/-- The truncated energy is nonnegative. -/
private theorem auxCmp_trunc_nonneg (r : ℝ) (S : Matrix (Site L) (Site L) ℂ) :
    0 ≤ ctTrunc r S := by
  unfold ctTrunc
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (auxCmp_chordSq_nonneg x y) (sq_nonneg _)
  · exact le_rfl

/-- On the truncation `r²_{xy} ≤ 8 r²`, hence `T_r(S) ≤ 8 r² Σ_{x,y} |S_{yx}|²`. -/
private theorem auxCmp_trunc_le_hs {r : ℝ} (S : Matrix (Site L) (Site L) ℂ) :
    ctTrunc r S ≤ 8 * r ^ 2 * ∑ x, ∑ y, ‖S y x‖ ^ 2 := by
  unfold ctTrunc
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  · have h1 := chordSq_le_torusDist x y
    have h2 : (torusDist x y : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · positivity

/-- `T_r(S) ≤ 2 Σ_{x,y} r²_{xy}|S'_{yx}|² + 16 r² Σ_{x,y} |(S' − S)_{yx}|²`. -/
private theorem auxCmp_trunc_le_two {r : ℝ} (S S' : Matrix (Site L) (Site L) ℂ) :
    ctTrunc r S ≤ 2 * (∑ x, ∑ y, chordSq L x y * ‖S' y x‖ ^ 2) +
      16 * r ^ 2 * ∑ x, ∑ y, ‖(S' - S) y x‖ ^ 2 := by
  unfold ctTrunc
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hc := auxCmp_chordSq_nonneg x y
  have hsq : ‖S y x‖ ^ 2 ≤ 2 * ‖S' y x‖ ^ 2 + 2 * ‖(S' - S) y x‖ ^ 2 := by
    have he : S y x = S' y x - (S' - S) y x := by simp [Matrix.sub_apply]
    have ht := norm_sub_le (S' y x) ((S' - S) y x)
    rw [← he] at ht
    nlinarith [norm_nonneg (S y x), norm_nonneg (S' y x), norm_nonneg ((S' - S) y x),
      sq_nonneg (‖S' y x‖ - ‖(S' - S) y x‖)]
  split_ifs with h
  · have h1 := chordSq_le_torusDist x y
    have h2 : (torusDist x y : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    have h3 : chordSq L x y ≤ 8 * r ^ 2 := by linarith
    nlinarith [mul_nonneg hc (sub_nonneg.2 hsq),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg ‖(S' - S) y x‖)]
  · positivity

/-- The real hopping matrix of the torus is symmetric. -/
private theorem auxCmp_hop_transpose :
    ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
  ext x y
  have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
  ring_nf

/-- The torus Hamiltonian is symmetric. -/
private theorem auxCmp_ham_symm (v : Site L → ℝ) : (torusHam L v)ᵀ = torusHam L v := by
  simp only [torusHam, Matrix.transpose_add, auxCmp_hop_transpose, Matrix.diagonal_transpose]

/-- For `a ≥ 0`, `δ > 0`, `η ≥ 0` the chosen root of (40.6) [ct:ward] at `z = −i` is a root. -/
private theorem auxCmp_root (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) :
    IsCtRoot H a E δ η (-Complex.I) (ctRoot H a E δ η (-Complex.I)) := by
  have hex := (ctRoot_exists_unique H hH a ha E δ η hδ hη (-Complex.I) (by simp)).exists
  unfold ctRoot
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- For `ξ > 0` and `a ≥ 0`, every vector `u` satisfies
`Σ_y a_y |(G_ξ u)_y|² ≤ ‖u‖²/(4ξ)` (Section 37.2.1). -/
private theorem auxCmp_vec {H : Matrix (Site L) (Site L) ℝ} (hH : Hᵀ = H) {a : Site L → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (u : Site L → ℂ) :
    ∑ y, a y * ‖(scatResolvent H a E ξ *ᵥ u) y‖ ^ 2 ≤ (∑ k, ‖u k‖ ^ 2) / (4 * ξ) := by
  set v := scatResolvent H a E ξ *ᵥ u with hv
  have hAv : scatArg H a E ξ *ᵥ v = u := by
    rw [hv, Matrix.mulVec_mulVec, scatResolvent_eq,
      Matrix.mul_nonsing_inv _ (scatArg_isUnit hH ha E hξ), Matrix.one_mulVec]
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    have h := congrFun (congrFun hH i) j
    simp only [Matrix.transpose_apply] at h
    simp [Matrix.conjTranspose_apply, h]
  have him' : (star v ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ v).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm v v)
  have hs : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star v ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ v) =
      ((∑ x, a x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  have h0 : star v ⬝ᵥ (scatArg H a E ξ *ᵥ v) = star v ⬝ᵥ u := by rw [hAv]
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, ht] at h0
  have h1 := congrArg Complex.im h0
  simp only [Complex.sub_im, smul_eq_mul, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, him', mul_zero, zero_mul, add_zero, zero_add, one_mul,
    zero_sub, sub_zero] at h1
  have hcs : |(star v ⬝ᵥ u).im| ≤ ∑ x, ‖v x‖ * ‖u x‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    simp only [dotProduct, Pi.star_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, norm_star]
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖v x‖) (fun x => ‖u x‖)
  have hT : 0 ≤ ∑ x, a x * ‖v x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)
  have hSv : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hSu : 0 ≤ ∑ x, ‖u x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hX : 0 ≤ ∑ x, ‖v x‖ * ‖u x‖ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hTX : (∑ x, a x * ‖v x‖ ^ 2) + ξ * ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ‖v x‖ * ‖u x‖ := by
    have := neg_abs_le (star v ⬝ᵥ u).im
    linarith
  generalize ∑ x, a x * ‖v x‖ ^ 2 = T at hT hTX ⊢
  generalize ∑ x, ‖v x‖ ^ 2 = Sv at hSv hTX hcs2
  generalize ∑ x, ‖u x‖ ^ 2 = Su at hSu hcs2 ⊢
  generalize ∑ x, ‖v x‖ * ‖u x‖ = X at hX hTX hcs2
  rw [le_div_iff₀ (by positivity)]
  rcases hSv.eq_or_lt with h | h
  · subst h
    have : X = 0 := by nlinarith
    subst this
    nlinarith
  · have key : 0 ≤ Sv * (Su - 4 * ξ * X + 4 * ξ ^ 2 * Sv) := by
      nlinarith [sq_nonneg (X - 2 * ξ * Sv)]
    have key2 : 0 ≤ Su - 4 * ξ * X + 4 * ξ ^ 2 * Sv := (mul_nonneg_iff_of_pos_left h).1 key
    nlinarith [mul_le_mul_of_nonneg_left hTX (by linarith : (0 : ℝ) ≤ 4 * ξ)]

/-- For `ξ > 0` and `a ≥ 0` every column of `S_ξ` has squared norm at most `1`
(Section 37.2.1). -/
private theorem auxCmp_col_le {H : Matrix (Site L) (Site L) ℝ} (hH : Hᵀ = H) {a : Site L → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (x : Site L) :
    ∑ y, ‖scatMatrix H a E ξ y x‖ ^ 2 ≤ 1 := by
  set S := scatMatrix H a E ξ with hSdef
  set B := scatResolvent H a E ξ * scatChan a with hBdef
  have hS : (star S * S) x x = ((∑ y, ‖S y x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
  have hB : (star B * B) x x = ((∑ y, ‖B y x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']
  have h : (star S * S) x x = (1 - ((4 * ξ : ℝ) : ℂ) • (star B * B)) x x := by
    rw [hSdef, hBdef, scatMatrix_star_mul hH ha E ξ (scatArg_isUnit hH ha E hξ)]
  rw [Matrix.sub_apply, Matrix.smul_apply, hS, hB, Matrix.one_apply_eq, smul_eq_mul] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2
  rw [h2]
  have : 0 ≤ ∑ y, ‖B y x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- The resolvent identity between the pencil of (40.6) [ct:ward] at its root and `G_ξ`, with
(40.6) and the bound of `auxCmp_vec`:
`Σ_{x,y} |(S_g − S_ξ)_{yx}|² ≤ ξ⁻¹ Σ_k |i(δ − ξ) + η ν_k|² Im ν_k`. -/
private theorem auxCmp_hs (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (ha : ∀ x, 0 ≤ a x) (E δ η ξ : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (hξ : 0 < ξ) :
    ∑ x, ∑ y, ‖(ctScat H a E δ η - scatMatrix H a E ξ) y x‖ ^ 2 ≤
      (∑ k, ‖Complex.I * ((δ - ξ : ℝ) : ℂ) + (η : ℂ) * ctRoot H a E δ η (-Complex.I) k‖ ^ 2 *
        (ctRoot H a E δ η (-Complex.I) k).im) / ξ := by
  have hν := auxCmp_root H hH a ha E δ η hδ hη
  have hHt : Hᵀ = H := hH
  set ν := ctRoot H a E δ η (-Complex.I) with hνdef
  set P := ctPencil H a E δ η (-Complex.I) ν with hP
  have hu : IsUnit P.det := hν.1
  have hAu : IsUnit (scatArg H a E ξ).det := scatArg_isUnit hHt ha E hξ
  set X : Site L → ℂ := fun k => Complex.I * ((δ - ξ : ℝ) : ℂ) + (η : ℂ) * ν k with hX
  have hdiff : scatArg H a E ξ - P = diagonal X := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [hP, hX, scatArg, ctPencil, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, diagonal_apply_eq, Matrix.map_apply,
        smul_eq_mul]
      push_cast
      ring
    · simp [hP, scatArg, ctPencil, h]
  have hres : P⁻¹ - (scatArg H a E ξ)⁻¹ = (scatArg H a E ξ)⁻¹ * diagonal X * P⁻¹ := by
    rw [← hdiff, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hAu, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
  have hentry : ∀ y x, (ctScat H a E δ η - scatMatrix H a E ξ) y x =
      2 * Complex.I * ((Real.sqrt (a y) : ℂ) *
        (scatResolvent H a E ξ *ᵥ fun k => X k * P⁻¹ k x * (Real.sqrt (a x) : ℂ)) y) := by
    intro y x
    have h1 : (ctScat H a E δ η - scatMatrix H a E ξ) y x = 2 * Complex.I *
        ((Real.sqrt (a y) : ℂ) * (P⁻¹ - (scatArg H a E ξ)⁻¹) y x * (Real.sqrt (a x) : ℂ)) := by
      simp only [ctScat, scatMatrix, scatResolvent_eq, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
      ring
    rw [h1, hres, scatResolvent_eq, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hrow : ∀ x, ∑ y, ‖(ctScat H a E δ η - scatMatrix H a E ξ) y x‖ ^ 2 ≤
      (∑ k, ‖X k‖ ^ 2 * (a x * ‖P⁻¹ k x‖ ^ 2)) / ξ := by
    intro x
    have hv := auxCmp_vec hHt ha E hξ fun k => X k * P⁻¹ k x * (Real.sqrt (a x) : ℂ)
    have hn : ∀ y, ‖(ctScat H a E δ η - scatMatrix H a E ξ) y x‖ ^ 2 =
        4 * (a y * ‖(scatResolvent H a E ξ *ᵥ
          fun k => X k * P⁻¹ k x * (Real.sqrt (a x) : ℂ)) y‖ ^ 2) := by
      intro y
      rw [hentry, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_I, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (ha y)]
      norm_num
    have hu2 : ∀ k, ‖X k * P⁻¹ k x * (Real.sqrt (a x) : ℂ)‖ ^ 2 =
        ‖X k‖ ^ 2 * (a x * ‖P⁻¹ k x‖ ^ 2) := by
      intro k
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (ha x)]
      ring
    simp_rw [hn, hu2] at hv ⊢
    rw [← Finset.mul_sum]
    calc 4 * ∑ y, a y * ‖(scatResolvent H a E ξ *ᵥ
          fun k => X k * P⁻¹ k x * (Real.sqrt (a x) : ℂ)) y‖ ^ 2
        ≤ 4 * ((∑ k, ‖X k‖ ^ 2 * (a x * ‖P⁻¹ k x‖ ^ 2)) / (4 * ξ)) :=
          mul_le_mul_of_nonneg_left hv (by norm_num)
      _ = _ := by
          field_simp
          exact Finset.sum_congr rfl fun k _ => by ring
  have hward : ∀ k, ∑ x, a x * ‖P⁻¹ k x‖ ^ 2 ≤ (ν k).im := by
    intro k
    have hw := root_ward H hH a E δ η (-Complex.I) ν hu k
    rw [hν.2.2 k, hw]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [root_inv_symm H hH a E δ η (-Complex.I) ν k i]
    simp only [Complex.neg_im, Complex.I_im]
    have := hν.2.1 i
    nlinarith [sq_nonneg ‖P⁻¹ i k‖, mul_nonneg hη this,
      mul_nonneg (mul_nonneg hη this) (sq_nonneg ‖P⁻¹ i k‖)]
  calc ∑ x, ∑ y, ‖(ctScat H a E δ η - scatMatrix H a E ξ) y x‖ ^ 2
      ≤ ∑ x, (∑ k, ‖X k‖ ^ 2 * (a x * ‖P⁻¹ k x‖ ^ 2)) / ξ := Finset.sum_le_sum fun x _ => hrow x
    _ = (∑ k, ‖X k‖ ^ 2 * ∑ x, a x * ‖P⁻¹ k x‖ ^ 2) / ξ := by
        rw [← Finset.sum_div, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ (∑ k, ‖X k‖ ^ 2 * (ν k).im) / ξ := by
        gcongr with k
        exact hward k

end Deterministic

/-! ### Measurability, the two laws, and the scales -/

section Laws

variable {L : ℕ} [NeZero L]

/-- The determinant of a measurably varying matrix is measurable. -/
private theorem auxCmp_meas_det {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) :
    Measurable fun a => (A a).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    (Finset.measurable_prod _ fun i _ => hA _ _).const_mul _

/-- The entries of the inverse of a measurably varying matrix are measurable. -/
private theorem auxCmp_meas_inv {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n]
    {A : α → Matrix n n ℂ} (hA : ∀ i j, Measurable fun a => A a i j) (i j : n) :
    Measurable fun a => (A a)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine (auxCmp_meas_det hA).inv.mul (auxCmp_meas_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact hA _ _

/-- The entries of `Ĥ − E − iD − iξ` are measurable in (potential, strength). -/
private theorem auxCmp_meas_arg (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatArg (torusHam L w.1) w.2 E ξ i j := by
  simp only [scatArg, torusHam, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> fun_prop

/-- The entries of `S_ξ` are measurable in (potential, strength). -/
private theorem auxCmp_meas_S (E ξ : ℝ) (i j : Site L) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      scatMatrix (torusHam L w.1) w.2 E ξ i j := by
  have e : ∀ w : (Site L → ℝ) × (Site L → ℝ), scatMatrix (torusHam L w.1) w.2 E ξ i j =
      (1 : Matrix (Site L) (Site L) ℂ) i j + 2 * Complex.I *
        ((Real.sqrt (w.2 i) : ℂ) * scatResolvent (torusHam L w.1) w.2 E ξ i j *
          (Real.sqrt (w.2 j) : ℂ)) := fun w => by
    simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [e]
  refine measurable_const.add (measurable_const.mul (Measurable.mul (Measurable.mul ?_
    (auxCmp_meas_inv (auxCmp_meas_arg E ξ) i j)) ?_)) <;>
  · fun_prop

/-- `w ↦ T_r(S_ξ(w))` is measurable. -/
private theorem auxCmp_meas_trunc (r E ξ : ℝ) :
    Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      ctTrunc r (scatMatrix (torusHam L w.1) w.2 E ξ) := by
  unfold ctTrunc
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
  by_cases h : (torusDist x y : ℝ) ≤ r
  · simp only [h, ite_true]
    exact measurable_const.mul ((auxCmp_meas_S E ξ y x).norm.pow_const 2)
  · simp only [h, ite_false]
    exact measurable_const

/-- The cells with their statuses at the status law `δ_(1,0)` are σ-finite. -/
private theorem auxCmp_cellState_sigmaFinite (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) :
    SigmaFinite (cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc)
      (Measure.dirac ((1 : ℝ), (0 : ℝ)))) := by
  have : SigmaFinite (stdCellLaw χ M D₁ D₂ Db cc) := by
    unfold stdCellLaw cellLaw; infer_instance
  unfold cellStateLaw; infer_instance

/-- Under the exposed law (40.1) [ct:exposed] at the status law `δ_(1,0)` every strength is
nonnegative (Lemma 24 [ph:law]). -/
private theorem auxCmp_exposed_nonneg (χ : ℝ → ℝ) (M D₁ D₂ Db : ℝ)
    (cc : CellChoice (cellSide M)) (c₀ : Site L) :
    ∀ᵐ w ∂(stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))),
      ∀ z, 0 ≤ w.2 z := by
  have hσ : 0 ≤ markProb M := (Real.exp_pos _).le
  have := auxCmp_cellState_sigmaFinite χ M D₁ D₂ Db cc
  have hS : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∀ z, 0 ≤ w.2 z} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z =>
      measurableSet_le measurable_const ((measurable_pi_apply z).comp measurable_snd)
  have hmeas := exposedMap_measurable L (cellSide M) (candPeriod M) c₀ (markProb M)
  unfold stdExposed exposedLaw
  rw [ae_map_iff hmeas.aemeasurable hS]
  refine (Measure.ae_prod_iff_ae_ae (hmeas hS)).2 ?_
  have hq1 : MeasurableSet {q : (Bool × CellCoord (cellSide M)) × (ℝ × ℝ) | 0 ≤ q.2.1} :=
    measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
  have hq : ∀ᵐ q ∂cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))),
      0 ≤ q.2.1 := by
    unfold cellStateLaw
    rw [ae_add_measure_iff, Measure.ae_prod_iff_ae_ae hq1, Measure.ae_prod_iff_ae_ae hq1]
    refine ⟨Filter.Eventually.of_forall fun _ => ?_, Filter.Eventually.of_forall fun _ => ?_⟩
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 zero_le_one
    · rw [ae_dirac_eq]; exact Filter.eventually_pure.2 le_rfl
  have hξ : ∀ᵐ ξ ∂(Measure.pi fun _ : candSet L (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ)))),
      ∀ c, 0 ≤ (ξ c).2.1 :=
    ae_all_iff.2 fun c => (Measure.tendsto_eval_ae_ae (μ := fun _ : candSet L (candPeriod M) c₀ =>
      cellStateLaw (stdCellLaw χ M D₁ D₂ Db cc) (Measure.dirac ((1 : ℝ), (0 : ℝ))))
        (i := c)).eventually hq
  filter_upwards [hξ] with ξ hξ
  refine Filter.Eventually.of_forall fun W z => ?_
  simp only [exposedMap]
  split_ifs with h1 h2
  · exact mul_nonneg hσ (hξ ⟨z, h1⟩)
  · exact le_rfl
  · exact le_rfl

/-- The terminal law is a probability measure. -/
private theorem auxCmp_term_prob (M : ℝ)
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) :
    IsProbabilityMeasure (ctTermLaw M L Φ) := by
  have hu : IsProbabilityMeasure (unifLaw (1 / 2)) := by
    refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [Real.volume_Icc] <;> norm_num
  unfold ctTermLaw
  infer_instance

/-- `P = M^{1 − 5·10⁻⁹}` exceeds any constant for large `M` (Section 36 [bulk:upper]). -/
private theorem auxCmp_P_large (K : ℝ) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → 1 ≤ M ∧ K ≤ transP M := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 5 / 10 ^ 9)).eventually_ge_atTop K
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨M₀, fun M hM => ⟨(hM₀ M hM).2, ?_⟩⟩
  rw [transP_eq_rpow (by linarith [(hM₀ M hM).2])]
  exact (hM₀ M hM).1

/-- `e^{64P} ≤ M⁴ e^{64P} ≤ L_*` for `M ≥ 1` (37.1) [ph:scales]. -/
private theorem auxCmp_side_ge {M : ℝ} (hM : 1 ≤ M) :
    Real.exp (64 * transP M) ≤ (auxSide M : ℝ) := by
  have hM0 : 0 < M := by linarith
  have hcs : (1 : ℝ) ≤ cellSide M := by
    have : 0 < cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
    exact_mod_cast this
  have hc : (0 : ℝ) < candPeriod M := by unfold candPeriod; push_cast; linarith
  have hM4 : 1 ≤ M ^ (4 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have h := Nat.le_ceil (M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M)
  unfold auxSide
  rw [Nat.cast_mul]
  calc Real.exp (64 * transP M) ≤ M ^ (4 : ℝ) * Real.exp (64 * transP M) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hM4
    _ = candPeriod M * (M ^ (4 : ℝ) * Real.exp (64 * transP M) / candPeriod M) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le

end Laws

/-- (AUX) The Φ-block of `CtNativeOut` with energy bound `K_b` gives the truncated energy of
`S_a`, `a = √η_f`, under the exposed law on the auxiliary torus. -/
theorem ct_aux_compare {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (Cs : ℝ) (hCs : 0 < Cs) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∀ (Kb : ℝ) (n : ℕ) (L : ℕ) [NeZero L], L = auxSide M → ∀ c₀ : Site L,
    (∀ Φ, CtShiftProps M L c₀ Φ →
      Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) => ∑ x, ∑ y, chordSq L x y *
          ‖ctScat (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M) y x‖ ^ 2)
          (ctTermLaw M L Φ) ∧
      ((L : ℝ) ^ 2)⁻¹ * ∫ w, (∑ x, ∑ y, chordSq L x y *
          ‖ctScat (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M) y x‖ ^ 2)
          ∂(ctTermLaw M L Φ) ≤ Kb ∧
      ctTermLaw M L Φ {w | ∃ x,
          etaF M ^ (-(1 / 30 : ℝ)) <
            ‖ctRoot (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M)
                (-Complex.I) x‖ +
              1 / (ctRoot (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M)
                (-Complex.I) x).im} ≤
        ENNReal.ofReal (3 * ((L : ℝ) ^ 2) ^ (-60 : ℝ) + Cs * etaF M ^ 20) ∧
      ∀ w : (Site L → ℝ) × (Site L → ℝ), (∀ x, 0 ≤ w.2 x) →
        OpNormLe (ctScat (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M)) 1) →
    Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) => ctTrunc (etaF M ^ (-(1 / 12 : ℝ)))
        (scatMatrix (torusHam L w.1) w.2 cc.E (Real.sqrt (etaF M))))
        (stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac (1, 0)) ∧
    ((L : ℝ) ^ 2)⁻¹ * ∫ w, ctTrunc (etaF M ^ (-(1 / 12 : ℝ)))
        (scatMatrix (torusHam L w.1) w.2 cc.E (Real.sqrt (etaF M)))
        ∂(stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac (1, 0)) ≤ 2 * Kb + 1 := by
  obtain ⟨M₁, hM₁⟩ := aux_sampling hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb (1 / 2)
    (by norm_num)
  obtain ⟨M₂, hM₂⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨M₃, hM₃⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  obtain ⟨M₄, hM₄⟩ := auxCmp_P_large (96 + 8 * Cs)
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun M hM cc hcc Kb n L _ hL c₀ hblock => ?_⟩
  have hMM₁ : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMM₂ : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMM₃ : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hMM₄ : M₄ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  obtain ⟨hM1, hPK⟩ := hM₄ M hMM₄
  have hsc := (hM₃ M hMM₃).2.2.2.2.2.2.2.1
  obtain ⟨Φ, hΦm, hΦ1, hΦ2, hΦ3, hTV⟩ := hM₁ M hMM₁ cc hcc L hL c₀
  have hΦ : CtShiftProps M L c₀ Φ := ⟨hΦm, hΦ1, fun w z => by
    have h := hΦ2 w z
    rwa [show -transP M + 1 / 2 * transP M = -transP M + transP M / 2 by ring] at h, hΦ3⟩
  obtain ⟨hint, hen, hbad, -⟩ := hblock Φ hΦ
  have : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := hM₂ M hMM₂ cc hcc
  have hμLp : IsProbabilityMeasure
      (stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))) :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => inferInstance
  have hμTp : IsProbabilityMeasure (ctTermLaw M L Φ) := auxCmp_term_prob M Φ
  -- the scales
  have hP0 : 0 < transP M := by linarith
  set η := etaF M with hηdef
  have hη : η = Real.exp (-128 * transP M) := rfl
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := by rw [hη]; exact Real.exp_le_one_iff.2 (by linarith)
  set δ := η ^ (100 * (n + 100)) with hδdef
  have hδ0 : 0 < δ := pow_pos hη0 _
  have hδη : δ ≤ η := pow_le_of_le_one hη0.le hη1 (by positivity)
  set ah := Real.sqrt η with hahdef
  have hah : ah = Real.exp (-64 * transP M) := by
    rw [hahdef, hη, show -128 * transP M = -64 * transP M + -64 * transP M by ring,
      Real.exp_add]
    exact Real.sqrt_mul_self (Real.exp_pos _).le
  have hah0 : 0 < ah := by rw [hah]; exact Real.exp_pos _
  have hηah : η ≤ ah := by rw [hη, hah]; exact Real.exp_le_exp.2 (by linarith)
  set r := η ^ (-(1 / 12 : ℝ)) with hrdef
  have hr : r = Real.exp (32 / 3 * transP M) := by
    rw [hrdef, hη, ← Real.exp_mul]; congr 1; ring
  have hr0 : 0 ≤ r := by rw [hr]; exact (Real.exp_pos _).le
  have hr2 : r ^ 2 = Real.exp (64 / 3 * transP M) := by
    rw [hr, sq, ← Real.exp_add]; congr 1; ring
  set thr := η ^ (-(1 / 30 : ℝ)) with hthrdef
  have hthr : thr = Real.exp (64 / 15 * transP M) := by
    rw [hthrdef, hη, ← Real.exp_mul]; congr 1; ring
  have hthr0 : 0 ≤ thr := by rw [hthr]; exact (Real.exp_pos _).le
  have hηthr : η * thr ≤ ah := by
    rw [hη, hthr, hah, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  set V := (L : ℝ) ^ 2 with hVdef
  have hLc : (L : ℝ) = auxSide M := by rw [hL]
  have hV1 : Real.exp (128 * transP M) ≤ V := by
    have h1 := auxCmp_side_ge hM1
    rw [← hLc] at h1
    calc Real.exp (128 * transP M) = Real.exp (64 * transP M) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
      _ ≤ V := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  have hV0 : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV1
  have hcard : ∀ t : ℝ, ∑ _k : Site L, t = V * t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, hVdef]
    ring
  set ε := (auxSide M : ℝ) ^ 2 * Real.exp (-(10000 * transP M)) with hεdef
  set e := Real.exp (-transP M) with hedef
  -- the two laws
  set μL := stdExposed χ M D₁ D₂ Db cc L c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ))
    with hμL
  set μT := ctTermLaw M L Φ with hμT
  set Bc := 8 * r ^ 2 * V with hBcdef
  set cA := 64 * r ^ 2 * ah * thr * V with hcAdef
  have hBc0 : 0 ≤ Bc := by positivity
  have hcA0 : 0 ≤ cA := by positivity
  -- the deterministic bounds on nonnegative strengths
  have hTB : ∀ w : (Site L → ℝ) × (Site L → ℝ), (∀ z, 0 ≤ w.2 z) →
      ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah) ≤ Bc := by
    intro w hw
    have h1 := auxCmp_trunc_le_hs (r := r) (scatMatrix (torusHam L w.1) w.2 cc.E ah)
    have h2 : ∑ x, ∑ y, ‖scatMatrix (torusHam L w.1) w.2 cc.E ah y x‖ ^ 2 ≤ V := by
      calc _ ≤ ∑ _x : Site L, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
            auxCmp_col_le (auxCmp_ham_symm w.1) hw cc.E hah0 x
        _ = V := by rw [hcard, mul_one]
    calc _ ≤ _ := h1
      _ ≤ 8 * r ^ 2 * V := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hgood : ∀ w : (Site L → ℝ) × (Site L → ℝ), (∀ z, 0 ≤ w.2 z) →
      (∀ x, ‖ctRoot (torusHam L w.1) w.2 cc.E δ η (-Complex.I) x‖ +
        1 / (ctRoot (torusHam L w.1) w.2 cc.E δ η (-Complex.I) x).im ≤ thr) →
      ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah) ≤
        2 * (∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2) + cA := by
    intro w hw hb
    have hH : (torusHam L w.1).IsSymm := auxCmp_ham_symm w.1
    have hν := auxCmp_root _ hH w.2 hw cc.E δ η hδ0 hη0.le
    set ν := ctRoot (torusHam L w.1) w.2 cc.E δ η (-Complex.I) with hνdef
    have hνb : ∀ k, ‖ν k‖ ≤ thr := fun k => by
      have h1 := hb k
      have h2 : 0 ≤ 1 / (ν k).im := one_div_nonneg.2 (hν.2.1 k)
      linarith
    have hX : ∀ k, ‖Complex.I * ((δ - ah : ℝ) : ℂ) + (η : ℂ) * ν k‖ ≤ 2 * ah := fun k => by
      calc _ ≤ ‖Complex.I * ((δ - ah : ℝ) : ℂ)‖ + ‖(η : ℂ) * ν k‖ := norm_add_le _ _
        _ = |δ - ah| + η * ‖ν k‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη0]
        _ ≤ ah + η * thr := by
            rw [abs_of_nonpos (by linarith)]
            nlinarith [hνb k]
        _ ≤ 2 * ah := by linarith
    have hsum : ∑ k, ‖Complex.I * ((δ - ah : ℝ) : ℂ) + (η : ℂ) * ν k‖ ^ 2 * (ν k).im ≤
        V * (4 * ah ^ 2 * thr) := by
      calc _ ≤ ∑ _k : Site L, 4 * ah ^ 2 * thr := Finset.sum_le_sum fun k _ => by
              have h1 : ‖Complex.I * ((δ - ah : ℝ) : ℂ) + (η : ℂ) * ν k‖ ^ 2 ≤ (2 * ah) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hX k) 2
              have h2 : (ν k).im ≤ thr := (Complex.im_le_norm _).trans (hνb k)
              have h3 := hν.2.1 k
              nlinarith [mul_le_mul h1 h2 h3 (by positivity)]
        _ = V * (4 * ah ^ 2 * thr) := hcard _
    have hhs := auxCmp_hs _ hH w.2 hw cc.E δ η ah hδ0 hη0.le hah0
    have hHS : ∑ x, ∑ y, ‖(ctScat (torusHam L w.1) w.2 cc.E δ η -
        scatMatrix (torusHam L w.1) w.2 cc.E ah) y x‖ ^ 2 ≤ 4 * ah * thr * V := by
      calc _ ≤ _ := hhs
        _ ≤ V * (4 * ah ^ 2 * thr) / ah := div_le_div_of_nonneg_right hsum hah0.le
        _ = 4 * ah * thr * V := by field_simp
    have htwo := auxCmp_trunc_le_two (r := r) (scatMatrix (torusHam L w.1) w.2 cc.E ah)
      (ctScat (torusHam L w.1) w.2 cc.E δ η)
    have h16 := mul_le_mul_of_nonneg_left hHS (by positivity : (0 : ℝ) ≤ 16 * r ^ 2)
    rw [hcAdef]
    linarith
  -- strengths are nonnegative almost surely under both laws
  have hμT_ae : ∀ᵐ w ∂μT, ∀ z, 0 ≤ w.2 z := by
    rw [ae_iff]
    have h := ctTermLaw_strength_nonneg M c₀ Φ hΦ
    convert h using 2
    ext w
    simp only [Set.mem_ofPred_eq, not_forall, not_le]
  have hμL_ae : ∀ᵐ w ∂μL, ∀ z, 0 ≤ w.2 z := auxCmp_exposed_nonneg χ M D₁ D₂ Db cc c₀
  have hTm : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah) := auxCmp_meas_trunc r cc.E ah
  have hTint : Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) μL :=
    Integrable.mono' (integrable_const Bc) hTm.aestronglyMeasurable (hμL_ae.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_nonneg (auxCmp_trunc_nonneg _ _)]
      exact hTB w hw)
  refine ⟨hTint, ?_⟩
  -- (TV) on the clamped truncated energy
  have hfm : Measurable fun w : (Site L → ℝ) × (Site L → ℝ) =>
      min (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc := hTm.min measurable_const
  have hf0 : ∀ w : (Site L → ℝ) × (Site L → ℝ),
      0 ≤ min (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc := fun w =>
    le_min (auxCmp_trunc_nonneg _ _) hBc0
  have hfB : ∀ w : (Site L → ℝ) × (Site L → ℝ),
      min (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc ≤ Bc := fun w =>
    min_le_right _ _
  have hTV' : ∀ S, MeasurableSet S → |μL.real S - μT.real S| ≤ ε := fun S hS => by
    rw [abs_sub_comm]
    exact hTV S hS
  have htv := ct_tv_integral μL μT ε Bc hTV' _ hfm hf0 hfB
  have hTf : ∫ w, ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah) ∂μL =
      ∫ w, min (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc ∂μL :=
    integral_congr_ae (hμL_ae.mono fun w hw => (min_eq_left (hTB w hw)).symm)
  -- the terminal side
  set bad := {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x,
    thr < ‖ctRoot (torusHam L w.1) w.2 cc.E δ η (-Complex.I) x‖ +
      1 / (ctRoot (torusHam L w.1) w.2 cc.E δ η (-Complex.I) x).im} with hbaddef
  set S' := toMeasurable μT bad with hS'def
  have hS'm : MeasurableSet S' := measurableSet_toMeasurable _ _
  have hfint : Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      min (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc) μT :=
    Integrable.mono' (integrable_const Bc) hfm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 w)]
      exact hfB w)
  have hgint : Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      2 * (∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2) + cA +
        S'.indicator (fun _ => Bc) w) μT :=
    ((hint.const_mul 2).add (integrable_const cA)).add ((integrable_const Bc).indicator hS'm)
  have hfg : ∀ᵐ w ∂μT, min (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc ≤
      2 * (∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2) + cA +
        S'.indicator (fun _ => Bc) w := hμT_ae.mono fun w hw => by
    have hEg0 : 0 ≤ ∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (auxCmp_chordSq_nonneg x y) (sq_nonneg _)
    by_cases hb : w ∈ bad
    · have hw' : w ∈ S' := subset_toMeasurable _ _ hb
      rw [Set.indicator_of_mem hw']
      linarith [min_le_right (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc]
    · have hb' : ∀ x, ‖ctRoot (torusHam L w.1) w.2 cc.E δ η (-Complex.I) x‖ +
          1 / (ctRoot (torusHam L w.1) w.2 cc.E δ η (-Complex.I) x).im ≤ thr := by
        simpa [hbaddef, not_exists, not_lt] using hb
      have h1 := hgood w hw hb'
      have h2 : 0 ≤ S'.indicator (fun _ => Bc) w := Set.indicator_nonneg (fun _ _ => hBc0) _
      linarith [min_le_left (ctTrunc r (scatMatrix (torusHam L w.1) w.2 cc.E ah)) Bc]
  have hfT := integral_mono_ae hfint hgint hfg
  have hgI : ∫ w, (2 * (∑ x, ∑ y, chordSq L x y *
      ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2) + cA + S'.indicator (fun _ => Bc) w) ∂μT =
      2 * ∫ w, (∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2) ∂μT +
        cA + μT.real S' * Bc := by
    have hI0 : Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) => 2 * (∑ x, ∑ y, chordSq L x y *
        ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2)) μT := hint.const_mul 2
    have hI1 : Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) => 2 * (∑ x, ∑ y, chordSq L x y *
        ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2) + cA) μT :=
      hI0.add (integrable_const cA)
    have hI2 : Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) => S'.indicator (fun _ => Bc) w)
        μT := (integrable_const Bc).indicator hS'm
    rw [integral_add hI1 hI2, integral_add hI0 (integrable_const cA), integral_const_mul,
      integral_const, integral_indicator_const _ hS'm]
    simp [smul_eq_mul]
  have hpb : μT.real S' ≤ 3 * V ^ (-60 : ℝ) + Cs * η ^ 20 := by
    rw [measureReal_def, hS'def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbad
  have hEgI : ∫ w, (∑ x, ∑ y, chordSq L x y * ‖ctScat (torusHam L w.1) w.2 cc.E δ η y x‖ ^ 2)
      ∂μT ≤ V * Kb := (inv_mul_le_iff₀ hV0).1 hen
  -- the small terms
  have t1 : r ^ 2 * ah * thr ≤ e := by
    rw [hr2, hah, hthr, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hV60 : V ^ (-60 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (le_trans (Real.one_le_exp (by linarith)) hV1)
      (by norm_num)
  have hVinv : V⁻¹ ≤ Real.exp (-(128 * transP M)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hV1
  have t2 : r ^ 2 * V ^ (-60 : ℝ) ≤ e :=
    calc r ^ 2 * V ^ (-60 : ℝ) ≤ r ^ 2 * Real.exp (-(128 * transP M)) :=
          mul_le_mul_of_nonneg_left (hV60.trans hVinv) (sq_nonneg _)
      _ ≤ e := by
          rw [hr2, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
  have hrη : r ^ 2 * η ≤ e := by
    rw [hr2, hη, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hrη1 : r ^ 2 * η ≤ 1 := by
    rw [hr2, hη, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have t3 : r ^ 2 * η ^ 20 ≤ e :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hη0.le hη1 (by norm_num)) (sq_nonneg _)).trans
      hrη
  have t4 : r ^ 2 * ε ≤ e := by
    have h15 : η ^ 15 ≤ η := pow_le_of_le_one hη0.le hη1 (by norm_num)
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    calc r ^ 2 * ε ≤ r ^ 2 * (η ^ 15 * e) := mul_le_mul_of_nonneg_left hsc (sq_nonneg _)
      _ ≤ r ^ 2 * (η * e) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h15 he0) (sq_nonneg _)
      _ = (r ^ 2 * η) * e := by ring
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right hrη1 he0
      _ = e := one_mul _
  have hfin : (96 + 8 * Cs) * e ≤ 1 := by
    rw [hedef, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (transP M)]
  have t3' := mul_le_mul_of_nonneg_left t3 hCs.le
  have hsmall : 64 * r ^ 2 * ah * thr + 8 * r ^ 2 * (3 * V ^ (-60 : ℝ) + Cs * η ^ 20) +
      8 * r ^ 2 * ε ≤ 1 := by
    linarith only [t1, t2, t3', t4, hfin]
  have hpb' := mul_le_mul_of_nonneg_right hpb hBc0
  have habs := (abs_le.1 htv).2
  have hVs := mul_le_mul_of_nonneg_left hsmall hV0.le
  rw [inv_mul_le_iff₀ hV0]
  rw [hBcdef] at hpb' habs
  rw [hcAdef] at hgI
  linarith only [hpb', habs, hVs, hgI, hfT, hTf, hEgI]

end Anderson2D.Native
