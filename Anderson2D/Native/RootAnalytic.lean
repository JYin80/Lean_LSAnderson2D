module

public import Anderson2D.Native.Root
public import Anderson2D.Flow.ContinuationLow
public import Anderson2D.Sampling.SpecAvg
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Implicit

/-!
# Analyticity, continuity and measurability of the root of (40.6)

Holomorphy of the root and of the inverse pencil in `z` on the open lower half-plane, joint
continuity up to the real axis, measurability in the sample, the support of the terminal law, and
the passage between scaled and physical units.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native

noncomputable section

namespace Anderson2D.Native

open Anderson2D.Spatial

variable {L : ℕ} [NeZero L]

/-! ### The iterates of the diagonal map of (40.6) -/

/-- The iterates `u_n = Tⁿ⁺¹(0)` of the diagonal map `T(ν) = diag (Ĥ − E + zD − iδ − η[ν])⁻¹`
of (40.6). -/
def rootAnalytic_iter (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η : ℝ) (z : ℂ) :
    ℕ → Site L → ℂ
  | 0 => fun x => (ctPencil H a E δ η z 0)⁻¹ x x
  | n + 1 => fun x => (ctPencil H a E δ η z (rootAnalytic_iter H a E δ η z n))⁻¹ x x

omit [NeZero L] in
/-- The pencil of (40.6) at `ν` is the pencil at `0` minus `η[ν]`. -/
private theorem rootAnalytic_pencil_zero (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η : ℝ) (z : ℂ) (ν : Site L → ℂ) :
    ctPencil H a E δ η z ν = ctPencil H a E δ η z 0 - (η : ℂ) • diagonal ν := by
  simp [ctPencil]

omit [NeZero L] in
/-- The entries of the pencil of (40.6). -/
private theorem rootAnalytic_pencil_apply (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η : ℝ) (z : ℂ) (ν : Site L → ℂ) (i j : Site L) :
    ctPencil H a E δ η z ν i j = (H i j : ℂ) +
      if i = j then -(E : ℂ) + z * (a i : ℂ) - Complex.I * δ - (η : ℂ) * ν i else 0 := by
  by_cases h : i = j
  · subst h
    simp only [ctPencil, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      one_apply_eq, diagonal_apply_eq, Matrix.map_apply, smul_eq_mul, ite_true]
    ring
  · simp [ctPencil, h]

/-- The Ward lower bound behind (40.6) [ct:ward]: `δ ∑ᵢ |G_ix|² ≤ Im G_xx` for `Im ν ≥ 0`. -/
private theorem rootAnalytic_ward_ge (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (ν : Site L → ℂ) (hν : ∀ x, 0 ≤ (ν x).im) (x : Site L) :
    δ * ∑ i, ‖(ctPencil H a E δ η z ν)⁻¹ i x‖ ^ 2 ≤ ((ctPencil H a E δ η z ν)⁻¹ x x).im := by
  have hu := root_isUnit_det H hH a ha E δ η hδ hη z hz ν hν
  rw [root_ward H hH a E δ η z ν hu x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [mul_nonneg hη (hν i), mul_nonpos_of_nonpos_of_nonneg hz (ha i)]

/-- For `Im ν ≥ 0` the diagonal entries of the inverse pencil satisfy `δ |G_xx| ≤ 1`. -/
private theorem rootAnalytic_norm_le (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (ν : Site L → ℂ) (hν : ∀ x, 0 ≤ (ν x).im) (x : Site L) :
    δ * ‖(ctPencil H a E δ η z ν)⁻¹ x x‖ ≤ 1 := by
  have hw := rootAnalytic_ward_ge H hH a ha E δ η hδ hη z hz ν hν x
  set G := (ctPencil H a E δ η z ν)⁻¹
  have hN : ‖G x x‖ ^ 2 ≤ ∑ i, ‖G i x‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖G i x‖) (Finset.mem_univ x)
  have him : (G x x).im ≤ ‖G x x‖ := Complex.im_le_norm _
  have h1 : δ * ‖G x x‖ ^ 2 ≤ ‖G x x‖ := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg (G x x)]

/-- The lower bound `δ ≤ Im G_xx · ∑ⱼ |A_xj|²` for the pencil `A` of (40.6) at `Im ν ≥ 0`
and its inverse `G`. -/
private theorem rootAnalytic_im_ge (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (ν : Site L → ℂ) (hν : ∀ x, 0 ≤ (ν x).im) (x : Site L) :
    δ ≤ ((ctPencil H a E δ η z ν)⁻¹ x x).im * ∑ j, ‖ctPencil H a E δ η z ν x j‖ ^ 2 := by
  have hu := root_isUnit_det H hH a ha E δ η hδ hη z hz ν hν
  have hw := rootAnalytic_ward_ge H hH a ha E δ η hδ hη z hz ν hν x
  set A := ctPencil H a E δ η z ν
  set G := A⁻¹
  have h1 : (A * G) x x = 1 := by rw [mul_nonsing_inv _ hu, one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h2 : (1 : ℝ) ≤ ∑ j, ‖A x j‖ * ‖G j x‖ := by
    calc (1 : ℝ) = ‖∑ j, A x j * G j x‖ := by rw [h1, norm_one]
      _ ≤ ∑ j, ‖A x j * G j x‖ := norm_sum_le _ _
      _ = ∑ j, ‖A x j‖ * ‖G j x‖ := by simp only [norm_mul]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A x j‖) (fun j => ‖G j x‖)
  have h0 : (0 : ℝ) ≤ ∑ j, ‖A x j‖ * ‖G j x‖ := Finset.sum_nonneg fun j _ => by positivity
  have h4 : (1 : ℝ) ≤ (∑ j, ‖A x j‖ ^ 2) * ∑ j, ‖G j x‖ ^ 2 := by nlinarith
  have hA0 : (0 : ℝ) ≤ ∑ j, ‖A x j‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  nlinarith [mul_le_mul_of_nonneg_left hw hA0]

/-- The row bound `∑ⱼ |A(ν)_xj|² ≤ ∑ⱼ (|A(0)_xj| + η/δ)²` when `δ |νⱼ| ≤ 1`. -/
private theorem rootAnalytic_row_le (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ) (ν : Site L → ℂ)
    (hν : ∀ j, δ * ‖ν j‖ ≤ 1) (x : Site L) :
    ∑ j, ‖ctPencil H a E δ η z ν x j‖ ^ 2 ≤
      ∑ j, (‖ctPencil H a E δ η z 0 x j‖ + η / δ) ^ 2 := by
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [rootAnalytic_pencil_zero H a E δ η z ν, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul, Complex.norm_of_nonneg hη, diagonal_apply]
  have hd : ‖ν x‖ ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith [hν x]
  split_ifs
  · calc η * ‖ν x‖ ≤ η * (1 / δ) := mul_le_mul_of_nonneg_left hd hη
      _ = η / δ := by ring
  · simp only [norm_zero, mul_zero]
    positivity

/-- Under the hypotheses of `ctRoot_exists_unique`, `ctRoot` is a root of (40.6). -/
theorem rootAnalytic_isCtRoot (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) : IsCtRoot H a E δ η z (ctRoot H a E δ η z) := by
  have hu := ctRoot_exists_unique H hH a ha E δ η hδ hη z hz
  unfold ctRoot
  rw [dite_eq_left_of_eq_true (eq_true hu.exists)]
  exact hu.exists.choose_spec

/-- The bounds on `diag A(ν)⁻¹` at `Im ν ≥ 0`, `δ |ν| ≤ 1`: `0 < Im`, `δ Im ≤ 1`, `δ |·| ≤ 1` and
`δ ≤ Im · C` with `C = ∑ₓ ∑ⱼ (|A(0)_xj| + η/δ)²`. -/
private theorem rootAnalytic_diag_bounds (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (ν : Site L → ℂ) (hν : ∀ x, 0 ≤ (ν x).im) (hνb : ∀ x, δ * ‖ν x‖ ≤ 1)
    (x : Site L) :
    0 < ((ctPencil H a E δ η z ν)⁻¹ x x).im ∧ δ * ((ctPencil H a E δ η z ν)⁻¹ x x).im ≤ 1 ∧
      δ * ‖(ctPencil H a E δ η z ν)⁻¹ x x‖ ≤ 1 ∧
      δ ≤ ((ctPencil H a E δ η z ν)⁻¹ x x).im *
        ∑ x', ∑ j, (‖ctPencil H a E δ η z 0 x' j‖ + η / δ) ^ 2 := by
  obtain ⟨h1, h2⟩ := root_im_pos_le H hH a ha E δ η hδ hη z hz ν hν x
  refine ⟨h1, h2, rootAnalytic_norm_le H hH a ha E δ η hδ hη z hz ν hν x, ?_⟩
  have h3 := rootAnalytic_im_ge H hH a ha E δ η hδ hη z hz ν hν x
  have h4 := rootAnalytic_row_le H a E δ η hδ hη z ν hνb x
  have h5 : ∑ j, (‖ctPencil H a E δ η z 0 x j‖ + η / δ) ^ 2 ≤
      ∑ x', ∑ j, (‖ctPencil H a E δ η z 0 x' j‖ + η / δ) ^ 2 :=
    Finset.single_le_sum (f := fun x' => ∑ j, (‖ctPencil H a E δ η z 0 x' j‖ + η / δ) ^ 2)
      (fun x' _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ x)
  calc δ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h5) h1.le

/-- The iterates satisfy the bounds of `rootAnalytic_diag_bounds`. -/
private theorem rootAnalytic_iter_bounds (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (n : ℕ) (x : Site L) :
    0 < (rootAnalytic_iter H a E δ η z n x).im ∧
      δ * (rootAnalytic_iter H a E δ η z n x).im ≤ 1 ∧
      δ * ‖rootAnalytic_iter H a E δ η z n x‖ ≤ 1 ∧
      δ ≤ (rootAnalytic_iter H a E δ η z n x).im *
        ∑ x', ∑ j, (‖ctPencil H a E δ η z 0 x' j‖ + η / δ) ^ 2 := by
  induction n generalizing x with
  | zero =>
    exact rootAnalytic_diag_bounds H hH a ha E δ η hδ hη z hz 0 (fun _ => by simp)
      (fun _ => by simp) x
  | succ n ih =>
    exact rootAnalytic_diag_bounds H hH a ha E δ η hδ hη z hz _ (fun y => (ih y).1.le)
      (fun y => (ih y).2.2.1) x

/-- The iterates converge to the root of (40.6) at the rate
`|u_n,x − ν_x| ≤ κⁿ · 2C/δ³`, `κ = η/(δ² + η)`, `C = ∑ₓ ∑ⱼ (|A(0)_xj| + η/δ)²`. -/
private theorem rootAnalytic_iter_dist (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (z : ℂ)
    (hz : z.im ≤ 0) (n : ℕ) (x : Site L) :
    ‖rootAnalytic_iter H a E δ η z n x - ctRoot H a E δ η z x‖ ≤
      (η / (δ ^ 2 + η)) ^ n *
        (2 * (∑ x', ∑ j, (‖ctPencil H a E δ η z 0 x' j‖ + η / δ) ^ 2) / δ ^ 3) := by
  set C := ∑ x', ∑ j, (‖ctPencil H a E δ η z 0 x' j‖ + η / δ) ^ 2 with hC
  set κ := η / (δ ^ 2 + η) with hκ
  set ν := ctRoot H a E δ η z with hνdef
  set u := rootAnalytic_iter H a E δ η z with hu
  have hroot := rootAnalytic_isCtRoot H hH a ha E δ η hδ hη z hz
  rw [← hνdef] at hroot
  -- the root is bounded as the image of itself
  have hνb : ∀ y, 0 < (ν y).im ∧ δ * (ν y).im ≤ 1 := fun y => by
    have := root_im_pos_le H hH a ha E δ η hδ hη z hz ν hroot.2.1 y
    rwa [← hroot.2.2 y] at this
  have hνn : ∀ y, δ * ‖ν y‖ ≤ 1 := fun y => by
    have := rootAnalytic_norm_le H hH a ha E δ η hδ hη z hz ν hroot.2.1 y
    rwa [← hroot.2.2 y] at this
  have hνC : ∀ y, δ ≤ (ν y).im * C := fun y => by
    have := (rootAnalytic_diag_bounds H hH a ha E δ η hδ hη z hz ν hroot.2.1 hνn y).2.2.2
    rwa [← hroot.2.2 y] at this
  have hub := rootAnalytic_iter_bounds H hH a ha E δ η hδ hη z hz
  have hCpos : 0 < C := by
    have h := hνC x
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (hνb x).1.le hc]
  have hδη : 0 < δ ^ 2 + η := by positivity
  have hκ0 : 0 ≤ κ := div_nonneg hη hδη.le
  have hsq : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → δ * s ≤ 1 → δ * t ≤ 1 → √(s * t) ≤ 1 / δ := by
    intro s t hs ht hs1 ht1
    have hs' : s ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have ht' : t ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    rw [show (1 / δ) = √((1 / δ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    calc s * t ≤ (1 / δ) * (1 / δ) := mul_le_mul hs' ht' ht (by positivity)
      _ = (1 / δ) ^ 2 := by ring
  -- the ratio bound `|u_n,i − ν_i| ≤ κⁿ (2C/δ²) √(Im u_n,i Im ν_i)`
  have hratio : ∀ m i, ‖u m i - ν i‖ ≤
      κ ^ m * (2 * C / δ ^ 2) * √((u m i).im * (ν i).im) := by
    intro m
    induction m with
    | zero =>
      intro i
      rw [pow_zero, one_mul]
      set s := √((u 0 i).im * (ν i).im) with hs
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hss : s ^ 2 = (u 0 i).im * (ν i).im :=
        Real.sq_sqrt (mul_nonneg (hub 0 i).1.le (hνb i).1.le)
      have hsC : δ ≤ s * C := by
        have h1 := (hub 0 i).2.2.2
        have h2 := hνC i
        have h3 : δ ^ 2 ≤ (s * C) ^ 2 := by
          rw [mul_pow, hss]
          nlinarith [mul_le_mul h1 h2 hδ.le (mul_nonneg (hub 0 i).1.le hCpos.le)]
        nlinarith [mul_nonneg hs0 hCpos.le]
      have hn : ‖u 0 i - ν i‖ ≤ 2 / δ := by
        have h1 : ‖u 0 i‖ ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith [(hub 0 i).2.2.1]
        have h2 : ‖ν i‖ ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith [hνn i]
        calc ‖u 0 i - ν i‖ ≤ ‖u 0 i‖ + ‖ν i‖ := norm_sub_le _ _
          _ ≤ 1 / δ + 1 / δ := add_le_add h1 h2
          _ = 2 / δ := by ring
      refine hn.trans ?_
      have he : 2 * C / δ ^ 2 * s = (2 / δ) * (s * C / δ) := by field_simp
      have h1 : 1 ≤ s * C / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [he]
      exact le_mul_of_one_le_right (by positivity) h1
    | succ m ih =>
      intro i
      have hc := root_contract H hH a ha E δ η hδ hη z hz (u m) ν (fun y => (hub m y).1.le)
        hroot.2.1 (fun y => (hub m y).2.1) (fun y => (hνb y).2) (κ ^ m * (2 * C / δ ^ 2))
        (by positivity) ih i
      rw [← hroot.2.2 i] at hc
      calc ‖u (m + 1) i - ν i‖ ≤ κ * (κ ^ m * (2 * C / δ ^ 2)) *
            √((u (m + 1) i).im * (ν i).im) := hc
        _ = κ ^ (m + 1) * (2 * C / δ ^ 2) * √((u (m + 1) i).im * (ν i).im) := by ring
  calc ‖u n x - ν x‖ ≤ κ ^ n * (2 * C / δ ^ 2) * √((u n x).im * (ν x).im) := hratio n x
    _ ≤ κ ^ n * (2 * C / δ ^ 2) * (1 / δ) := by
      gcongr
      exact hsq _ _ (hub n x).1.le (hνb x).1.le (hub n x).2.1 (hνb x).2
    _ = κ ^ n * (2 * C / δ ^ 3) := by field_simp

/-! ### Continuity in parameters and holomorphy in `z` -/

/-- The inverse of a continuous family of matrices with invertible determinants is continuous. -/
private theorem rootAnalytic_inv_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {M : X → Matrix (Site L) (Site L) ℂ} (hM : ContinuousOn M S)
    (hdet : ∀ p ∈ S, IsUnit (M p).det) : ContinuousOn (fun p => (M p)⁻¹) S := by
  have he : (fun p => (M p)⁻¹) = fun p => ((M p).det)⁻¹ • (M p).adjugate := by
    funext p
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [he]
  exact ((continuous_id.matrix_det.comp_continuousOn hM).inv₀
    fun p hp => (hdet p hp).ne_zero).smul (continuous_id.matrix_adjugate.comp_continuousOn hM)

/-- The diagonal of the inverse of a continuous family of invertible matrices is continuous. -/
private theorem rootAnalytic_diag_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {M : X → Matrix (Site L) (Site L) ℂ} (hM : ContinuousOn M S)
    (hdet : ∀ p ∈ S, IsUnit (M p).det) : ContinuousOn (fun p x => (M p)⁻¹ x x) S :=
  continuousOn_pi.mpr fun x =>
    continuousOn_pi.mp (continuousOn_pi.mp (rootAnalytic_inv_continuousOn hM hdet) x) x

omit [NeZero L] in
/-- The pencil of (40.6) is continuous in the parameters when its value at `ν = 0` and `ν` are. -/
private theorem rootAnalytic_pencil_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {Hf : X → Matrix (Site L) (Site L) ℝ} {af : X → Site L → ℝ} {zf : X → ℂ} {E δ η : ℝ}
    (hc : ContinuousOn (fun p => ctPencil (Hf p) (af p) E δ η (zf p) 0) S)
    {ν : X → Site L → ℂ} (hν : ContinuousOn ν S) :
    ContinuousOn (fun p => ctPencil (Hf p) (af p) E δ η (zf p) (ν p)) S := by
  have he : (fun p => ctPencil (Hf p) (af p) E δ η (zf p) (ν p)) =
      fun p => ctPencil (Hf p) (af p) E δ η (zf p) 0 - (η : ℂ) • diagonal (ν p) :=
    funext fun p => rootAnalytic_pencil_zero _ _ E δ η _ _
  rw [he]
  have hd : ContinuousOn (fun p => diagonal (ν p)) S :=
    continuous_id.matrix_diagonal.comp_continuousOn hν
  have hs : ContinuousOn (fun p => (η : ℂ) • diagonal (ν p)) S := fun p hp =>
    (hd p hp).const_smul (η : ℂ)
  exact hc.sub hs

/-- Each iterate is continuous in the parameters on a set where the hypotheses of (40.6) hold. -/
private theorem rootAnalytic_iter_continuousOn {X : Type*} [TopologicalSpace X] (S : Set X)
    (Hf : X → Matrix (Site L) (Site L) ℝ) (af : X → Site L → ℝ) (zf : X → ℂ) (E δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 ≤ η) (hH : ∀ p ∈ S, (Hf p).IsSymm) (ha : ∀ p ∈ S, ∀ x, 0 ≤ af p x)
    (hz : ∀ p ∈ S, (zf p).im ≤ 0)
    (hc : ContinuousOn (fun p => ctPencil (Hf p) (af p) E δ η (zf p) 0) S) (n : ℕ) :
    ContinuousOn (fun p => rootAnalytic_iter (Hf p) (af p) E δ η (zf p) n) S := by
  induction n with
  | zero =>
    exact rootAnalytic_diag_continuousOn hc fun p hp =>
      root_isUnit_det (Hf p) (hH p hp) (af p) (ha p hp) E δ η hδ hη (zf p) (hz p hp) 0
        (fun _ => by simp)
  | succ n ih =>
    exact rootAnalytic_diag_continuousOn (rootAnalytic_pencil_continuousOn hc ih) fun p hp =>
      root_isUnit_det (Hf p) (hH p hp) (af p) (ha p hp) E δ η hδ hη (zf p) (hz p hp) _
        (fun y => (rootAnalytic_iter_bounds (Hf p) (hH p hp) (af p) (ha p hp) E δ η hδ hη (zf p)
          (hz p hp) n y).1.le)

/-- The iterates converge to the root of (40.6) locally uniformly on a set where the hypotheses
of (40.6) hold and the pencil at `ν = 0` is continuous. -/
private theorem rootAnalytic_tendsto {X : Type*} [TopologicalSpace X] (S : Set X)
    (Hf : X → Matrix (Site L) (Site L) ℝ) (af : X → Site L → ℝ) (zf : X → ℂ) (E δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 ≤ η) (hH : ∀ p ∈ S, (Hf p).IsSymm) (ha : ∀ p ∈ S, ∀ x, 0 ≤ af p x)
    (hz : ∀ p ∈ S, (zf p).im ≤ 0)
    (hc : ContinuousOn (fun p => ctPencil (Hf p) (af p) E δ η (zf p) 0) S) :
    TendstoLocallyUniformlyOn (fun n p => rootAnalytic_iter (Hf p) (af p) E δ η (zf p) n)
      (fun p => ctRoot (Hf p) (af p) E δ η (zf p)) Filter.atTop S := by
  set C : X → ℝ := fun p =>
    ∑ x', ∑ j, (‖ctPencil (Hf p) (af p) E δ η (zf p) 0 x' j‖ + η / δ) ^ 2 with hCdef
  have hCc : ContinuousOn C S := by
    have hent : ∀ x j, ContinuousOn (fun p => ctPencil (Hf p) (af p) E δ η (zf p) 0 x j) S :=
      fun x j => continuousOn_pi.mp (continuousOn_pi.mp hc x) j
    exact continuousOn_finsetSum _ fun x _ => continuousOn_finsetSum _ fun j _ =>
      (((hent x j).norm).add continuousOn_const).pow 2
  set κ := η / (δ ^ 2 + η) with hκ
  have hδη : 0 < δ ^ 2 + η := by positivity
  have hκ0 : 0 ≤ κ := div_nonneg hη hδη.le
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one hδη]
    nlinarith [sq_pos_of_pos hδ]
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε p0 hp0
  have hev : ∀ᶠ p in nhdsWithin p0 S, C p < C p0 + 1 :=
    (hCc p0 hp0).eventually (Iio_mem_nhds (lt_add_one _))
  refine ⟨{p | p ∈ S ∧ C p < C p0 + 1}, Filter.inter_mem self_mem_nhdsWithin hev, ?_⟩
  have hK : Filter.Tendsto (fun n : ℕ => κ ^ n * (2 * (C p0 + 1) / δ ^ 3)) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const
      (2 * (C p0 + 1) / δ ^ 3)
  filter_upwards [hK.eventually (gt_mem_nhds hε)] with n hn p hp
  rw [dist_comm, dist_pi_lt_iff hε]
  intro x
  rw [dist_eq_norm]
  calc ‖rootAnalytic_iter (Hf p) (af p) E δ η (zf p) n x - ctRoot (Hf p) (af p) E δ η (zf p) x‖
      ≤ κ ^ n * (2 * C p / δ ^ 3) :=
        rootAnalytic_iter_dist (Hf p) (hH p hp.1) (af p) (ha p hp.1) E δ η hδ hη (zf p)
          (hz p hp.1) n x
    _ ≤ κ ^ n * (2 * (C p0 + 1) / δ ^ 3) := by
        gcongr
        exact hp.2.le
    _ < ε := hn

/-- A finite product of holomorphic functions is holomorphic. -/
private theorem rootAnalytic_prod_diffOn {s : Set ℂ} {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun z => ∏ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b).mul ih

/-- The determinant of a matrix with holomorphic entries is holomorphic. -/
private theorem rootAnalytic_det_diffOn {s : Set ℂ} {M : ℂ → Matrix (Site L) (Site L) ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) s) :
    DifferentiableOn ℂ (fun z => (M z).det) s := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun (σ : Equiv.Perm (Site L)) _ =>
    (rootAnalytic_prod_diffOn Finset.univ (fun i z => M z (σ i) i) fun i => hM (σ i) i).const_mul
      _

/-- The entries of the inverse of a holomorphic family of invertible matrices are holomorphic. -/
private theorem rootAnalytic_inv_diffOn {s : Set ℂ} {M : ℂ → Matrix (Site L) (Site L) ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) s) (hdet : ∀ z ∈ s, IsUnit (M z).det)
    (i j : Site L) : DifferentiableOn ℂ (fun z => (M z)⁻¹ i j) s := by
  have he : (fun z => (M z)⁻¹ i j) =
      fun z => ((M z).det)⁻¹ * ((M z).updateRow j (Pi.single i 1)).det := by
    funext z
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  rw [he]
  refine ((rootAnalytic_det_diffOn hM).inv fun z hz => (hdet z hz).ne_zero).mul
    (rootAnalytic_det_diffOn fun k l => ?_)
  by_cases hk : k = j
  · subst hk
    simp only [updateRow_self]
    exact differentiableOn_const _
  · simp only [updateRow_ne hk]
    exact hM k l

omit [NeZero L] in
/-- The entries of the pencil of (40.6) are holomorphic in `z` when `ν` is. -/
private theorem rootAnalytic_pencil_diffOn (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η : ℝ) {s : Set ℂ} {ν : ℂ → Site L → ℂ} (hν : DifferentiableOn ℂ ν s) (i j : Site L) :
    DifferentiableOn ℂ (fun z => ctPencil H a E δ η z (ν z) i j) s := by
  simp only [rootAnalytic_pencil_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    have hνi := (differentiableOn_pi.mp hν) i
    exact (differentiableOn_const _).add ((((differentiableOn_const _).add
      (differentiableOn_id.mul (differentiableOn_const _))).sub (differentiableOn_const _)).sub
      ((differentiableOn_const _).mul hνi))
  · simp only [h, ite_false]
    exact differentiableOn_const _

/-- Each iterate is holomorphic in `z` on `Im z < 0`. -/
private theorem rootAnalytic_iter_diffOn (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm)
    (a : Site L → ℝ) (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (n : ℕ) :
    DifferentiableOn ℂ (fun z => rootAnalytic_iter H a E δ η z n) {z | z.im < 0} := by
  induction n with
  | zero =>
    refine differentiableOn_pi.mpr fun x => ?_
    exact rootAnalytic_inv_diffOn (M := fun z => ctPencil H a E δ η z 0)
      (fun i j => rootAnalytic_pencil_diffOn H a E δ η (ν := fun _ => 0)
        (differentiableOn_const _) i j)
      (fun z hz => root_isUnit_det H hH a ha E δ η hδ hη z (le_of_lt hz) 0 (fun _ => by simp))
      x x
  | succ n ih =>
    refine differentiableOn_pi.mpr fun x => ?_
    exact rootAnalytic_inv_diffOn
      (M := fun z => ctPencil H a E δ η z (rootAnalytic_iter H a E δ η z n))
      (fun i j => rootAnalytic_pencil_diffOn H a E δ η ih i j)
      (fun z hz => root_isUnit_det H hH a ha E δ η hδ hη z (le_of_lt hz) _
        (fun y => (rootAnalytic_iter_bounds H hH a ha E δ η hδ hη z (le_of_lt hz) n y).1.le))
      x x

omit [NeZero L] in
/-- The pencil of (40.6) at `ν = 0` is continuous in `z`. -/
private theorem rootAnalytic_pencil_cont_z (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ)
    (E δ η : ℝ) : Continuous fun z => ctPencil H a E δ η z 0 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [rootAnalytic_pencil_apply]
  by_cases h : i = j
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

/-- The torus Hamiltonian `Ĥ = Adj + diag v` is symmetric. -/
private theorem rootAnalytic_torusHam_symm (v : Site L → ℝ) : (torusHam L v).IsSymm := by
  have hhop : ((hopping L).map Complex.re)ᵀ = (hopping L).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site L, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site L, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  unfold Matrix.IsSymm
  simp only [torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

/-- The pencil of (40.6) at `ν = 0` on the torus is continuous in (potential, strengths, `z`). -/
private theorem rootAnalytic_pencil_cont_torus (E δ η : ℝ) :
    Continuous fun p : (Site L → ℝ) × (Site L → ℝ) × ℂ =>
      ctPencil (torusHam L p.1) p.2.1 E δ η p.2.2 0 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [rootAnalytic_pencil_apply, torusHam, Matrix.add_apply, Matrix.map_apply,
    diagonal_apply]
  by_cases h : i = j
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

/-! ### The root of (40.6) in `z`, in the parameters and in the sample -/

/-- (A1): the root and the inverse pencil at the root are holomorphic on
`Im z < 0` and continuous on `Im z ≤ 0`. -/
theorem ctRoot_holo (H : Matrix (Site L) (Site L) ℝ) (hH : H.IsSymm) (a : Site L → ℝ)
    (ha : ∀ x, 0 ≤ a x) (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) (x y : Site L) :
    DifferentiableOn ℂ (fun z => ctRoot H a E δ η z x) {z | z.im < 0} ∧
      ContinuousOn (fun z => ctRoot H a E δ η z x) {z | z.im ≤ 0} ∧
      DifferentiableOn ℂ (fun z => (ctPencil H a E δ η z (ctRoot H a E δ η z))⁻¹ x y)
        {z | z.im < 0} ∧
      ContinuousOn (fun z => (ctPencil H a E δ η z (ctRoot H a E δ η z))⁻¹ x y)
        {z | z.im ≤ 0} := by
  have hUS : {z : ℂ | z.im < 0} ⊆ {z : ℂ | z.im ≤ 0} := fun z (hz : z.im < 0) =>
    show z.im ≤ 0 from hz.le
  have hUo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hc : ContinuousOn (fun z => ctPencil H a E δ η z 0) {z : ℂ | z.im ≤ 0} :=
    (rootAnalytic_pencil_cont_z H a E δ η).continuousOn
  have hT := rootAnalytic_tendsto {z : ℂ | z.im ≤ 0} (fun _ => H) (fun _ => a) (fun z => z)
    E δ η hδ hη (fun _ _ => hH) (fun _ _ => ha) (fun _ hz => hz) hc
  have hdiff : DifferentiableOn ℂ (fun z => ctRoot H a E δ η z) {z | z.im < 0} :=
    (hT.mono hUS).differentiableOn
      (Filter.Eventually.of_forall fun n => rootAnalytic_iter_diffOn H hH a ha E δ η hδ hη n) hUo
  have hcont : ContinuousOn (fun z => ctRoot H a E δ η z) {z | z.im ≤ 0} :=
    hT.continuousOn (Filter.Eventually.of_forall fun n =>
      rootAnalytic_iter_continuousOn {z : ℂ | z.im ≤ 0} (fun _ => H) (fun _ => a) (fun z => z)
        E δ η hδ hη (fun _ _ => hH) (fun _ _ => ha) (fun _ hz => hz) hc n).frequently
  have hunit : ∀ z ∈ {z : ℂ | z.im ≤ 0},
      IsUnit (ctPencil H a E δ η z (ctRoot H a E δ η z)).det :=
    fun z hz => (rootAnalytic_isCtRoot H hH a ha E δ η hδ hη z hz).1
  refine ⟨(differentiableOn_pi.mp hdiff) x, continuousOn_pi.mp hcont x, ?_, ?_⟩
  · exact rootAnalytic_inv_diffOn (fun i j => rootAnalytic_pencil_diffOn H a E δ η hdiff i j)
      (fun z hz => hunit z (hUS hz)) x y
  · exact continuousOn_pi.mp (continuousOn_pi.mp (rootAnalytic_inv_continuousOn
      (rootAnalytic_pencil_continuousOn hc hcont) hunit) x) y

/-- (A2): joint continuity in (potential, strengths, `z`) on `a ≥ 0`, `Im z ≤ 0`. -/
theorem ctRoot_continuousOn (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η) :
    ContinuousOn (fun p : (Site L → ℝ) × (Site L → ℝ) × ℂ =>
        ctRoot (torusHam L p.1) p.2.1 E δ η p.2.2)
      {p | (∀ x, 0 ≤ p.2.1 x) ∧ p.2.2.im ≤ 0} ∧
    ContinuousOn (fun p : (Site L → ℝ) × (Site L → ℝ) × ℂ =>
        (ctPencil (torusHam L p.1) p.2.1 E δ η p.2.2
          (ctRoot (torusHam L p.1) p.2.1 E δ η p.2.2))⁻¹)
      {p | (∀ x, 0 ≤ p.2.1 x) ∧ p.2.2.im ≤ 0} := by
  have hc := (rootAnalytic_pencil_cont_torus (L := L) E δ η).continuousOn
    (s := {p | (∀ x, 0 ≤ p.2.1 x) ∧ p.2.2.im ≤ 0})
  have hT := rootAnalytic_tendsto {p : (Site L → ℝ) × (Site L → ℝ) × ℂ |
    (∀ x, 0 ≤ p.2.1 x) ∧ p.2.2.im ≤ 0} (fun p => torusHam L p.1) (fun p => p.2.1)
    (fun p => p.2.2) E δ η hδ hη (fun p _ => rootAnalytic_torusHam_symm p.1) (fun _ hp => hp.1)
    (fun _ hp => hp.2) hc
  have hcont := hT.continuousOn (Filter.Eventually.of_forall fun n =>
    rootAnalytic_iter_continuousOn {p : (Site L → ℝ) × (Site L → ℝ) × ℂ |
      (∀ x, 0 ≤ p.2.1 x) ∧ p.2.2.im ≤ 0} (fun p => torusHam L p.1) (fun p => p.2.1)
      (fun p => p.2.2) E δ η hδ hη (fun p _ => rootAnalytic_torusHam_symm p.1)
      (fun _ hp => hp.1) (fun _ hp => hp.2) hc n).frequently
  refine ⟨hcont, ?_⟩
  exact rootAnalytic_inv_continuousOn (rootAnalytic_pencil_continuousOn hc hcont) fun p hp =>
    (rootAnalytic_isCtRoot _ (rootAnalytic_torusHam_symm p.1) _ hp.1 E δ η hδ hη _ hp.2).1

/-- (A3): a.e. strong measurability of the root at `−i` and of `S_g` for every law
that puts no mass on negative strengths. -/
theorem ctRoot_aemeas (E δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (μ : Measure ((Site L → ℝ) × (Site L → ℝ))) (hμ : μ {w | ∃ x, w.2 x < 0} = 0) :
    AEStronglyMeasurable (fun w => ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)) μ ∧
      AEStronglyMeasurable (fun w => ctScat (torusHam L w.1) w.2 E δ η) μ := by
  set S' : Set ((Site L → ℝ) × (Site L → ℝ)) := {w | ∀ x, 0 ≤ w.2 x} with hS'
  have hS'c : IsClosed S' := by
    rw [hS', Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le continuous_const ((continuous_apply x).comp continuous_snd)
  have hS'm : MeasurableSet S' := hS'c.measurableSet
  have hae : μ.restrict S' = μ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    have he : {w | ¬ w ∈ S'} = {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} := by
      ext w
      simp only [hS', Set.mem_ofPred_eq, not_forall, not_le]
    rw [he, hμ]
  have hA2 := ctRoot_continuousOn (L := L) E δ η hδ hη
  have hg : Continuous fun w : (Site L → ℝ) × (Site L → ℝ) => (w.1, w.2, -Complex.I) := by
    fun_prop
  have hmaps : Set.MapsTo (fun w : (Site L → ℝ) × (Site L → ℝ) => (w.1, w.2, -Complex.I)) S'
      {p | (∀ x, 0 ≤ p.2.1 x) ∧ p.2.2.im ≤ 0} := fun w hw => ⟨hw, by simp⟩
  have h1 : ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)) S' :=
    by
      have h := hA2.1.comp hg.continuousOn hmaps
      exact h
  have h2inv : ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      (ctPencil (torusHam L w.1) w.2 E δ η (-Complex.I)
        (ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)))⁻¹) S' :=
    by
      have h := hA2.2.comp hg.continuousOn hmaps
      exact h
  have hsq : Continuous fun w : (Site L → ℝ) × (Site L → ℝ) =>
      diagonal (fun x => ((Real.sqrt (w.2 x) : ℝ) : ℂ)) := by
    refine Continuous.matrix_diagonal ?_
    exact continuous_pi fun x => Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_apply x).comp continuous_snd))
  have hmul : Continuous fun q : Matrix (Site L) (Site L) ℂ × Matrix (Site L) (Site L) ℂ =>
      q.1 * q.2 := continuous_fst.matrix_mul continuous_snd
  have h3 : ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      diagonal (fun x => ((Real.sqrt (w.2 x) : ℝ) : ℂ)) *
        (ctPencil (torusHam L w.1) w.2 E δ η (-Complex.I)
          (ctRoot (torusHam L w.1) w.2 E δ η (-Complex.I)))⁻¹ *
        diagonal (fun x => ((Real.sqrt (w.2 x) : ℝ) : ℂ))) S' :=
    by
      have h := hmul.comp_continuousOn ((hmul.comp_continuousOn
        (hsq.continuousOn.prodMk h2inv)).prodMk hsq.continuousOn)
      exact h
  have h2 : ContinuousOn (fun w : (Site L → ℝ) × (Site L → ℝ) =>
      ctScat (torusHam L w.1) w.2 E δ η) S' := fun w hw =>
    continuousWithinAt_const.add ((h3 w hw).const_smul (2 * Complex.I))
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Site L) (Site L) ℂ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Site L → Site L → ℂ))
  refine ⟨?_, ?_⟩
  · rw [← hae]
    exact h1.aestronglyMeasurable hS'm
  · rw [← hae]
    exact h2.aestronglyMeasurable hS'm

/-- The terminal law puts no mass on negative strengths (strengths in `{0, σ}`). -/
theorem ctTermLaw_strength_nonneg (M : ℝ) (c₀ : Site L)
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ))
    (hΦ : CtShiftProps M L c₀ Φ) :
    ctTermLaw M L Φ {w | ∃ x, w.2 x < 0} = 0 := by
  have hset : MeasurableSet {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} := by
    have he : {w : (Site L → ℝ) × (Site L → ℝ) | ∃ x, w.2 x < 0} = ⋃ x, {w | w.2 x < 0} := by
      ext w
      simp
    rw [he]
    exact MeasurableSet.iUnion fun x =>
      measurableSet_lt ((measurable_pi_apply x).comp measurable_snd) measurable_const
  have hpre : (fun p : ((Site L → ℝ) × (Site L → ℝ)) × (Site L → ℝ) =>
      (p.1.1 + (Φ p.1).1 + p.2, (Φ p.1).2)) ⁻¹' {w | ∃ x, w.2 x < 0} = ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_exists, not_lt]
    intro x
    rcases hΦ.2.2.2 p.1 x with h | ⟨_, h⟩
    · rw [h]
    · rw [h, markProb]
      exact (Real.exp_pos _).le
  have hm : Measurable (fun p : ((Site L → ℝ) × (Site L → ℝ)) × (Site L → ℝ) =>
      (p.1.1 + (Φ p.1).1 + p.2, (Φ p.1).2)) := by
    have h1 : Measurable fun p : ((Site L → ℝ) × (Site L → ℝ)) × (Site L → ℝ) => Φ p.1 :=
      hΦ.1.comp measurable_fst
    exact (((measurable_fst.comp measurable_fst).add (measurable_fst.comp h1)).add
      measurable_snd).prodMk (measurable_snd.comp h1)
  unfold ctTermLaw
  rw [Measure.map_apply hm hset, hpre, measure_empty]

/-- (A4): a root `ν_s` of the scaled pencil `Y(Ĥ − E + zD − iδ) − β[ν_s]`, `β = Y²η`, gives the
root `Yν_s` of (40.6), and the physical inverse is `Y` times the scaled inverse. -/
theorem ctRoot_scaled (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η Y : ℝ)
    (hY : 0 < Y) (z : ℂ) (νs : Site L → ℂ)
    (hu : IsUnit (fieldPencil ((Y : ℂ) • (H.map (fun t => (t : ℂ)) + z • diagonal
      (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * δ) • 1)) (Y * E) (Y ^ 2 * η) νs).det)
    (hfix : ∀ x, νs x = (fieldPencil ((Y : ℂ) • (H.map (fun t => (t : ℂ)) + z • diagonal
      (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * δ) • 1)) (Y * E) (Y ^ 2 * η) νs)⁻¹ x x)
    (him : ∀ x, 0 ≤ (νs x).im) :
    IsCtRoot H a E δ η z (fun x => (Y : ℂ) * νs x) ∧
      (ctPencil H a E δ η z (fun x => (Y : ℂ) * νs x))⁻¹ =
        (Y : ℂ) • (fieldPencil ((Y : ℂ) • (H.map (fun t => (t : ℂ)) + z • diagonal
          (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * δ) • 1)) (Y * E) (Y ^ 2 * η) νs)⁻¹ := by
  set P := fieldPencil ((Y : ℂ) • (H.map (fun t => (t : ℂ)) + z • diagonal
      (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * δ) • 1)) (Y * E) (Y ^ 2 * η) νs with hPdef
  have hP : P = (Y : ℂ) • ctPencil H a E δ η z (fun x => (Y : ℂ) * νs x) := by
    ext i j
    simp only [hPdef, fieldPencil, ctPencil, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv _ hu
  have hAB : ctPencil H a E δ η z (fun x => (Y : ℂ) * νs x) * ((Y : ℂ) • P⁻¹) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← hP, hPP]
  have hinv := Matrix.inv_eq_right_inv hAB
  refine ⟨⟨Matrix.isUnit_det_of_right_inverse hAB, fun x => ?_, fun x => ?_⟩, hinv⟩
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg hY.le (him x)
  · rw [hinv, Matrix.smul_apply, smul_eq_mul, ← hfix x]

end Anderson2D.Native
