module

public import AndersonEdge.Assembly.Endpoints
public import AndersonEdge.Period.Common
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The first use of (P) [eq:upper] in §67

From (P) [eq:upper] at one energy inside the free band the periodic test holds on one period, and
on a window the two estimates (67.1) [eq:commonblock] and (67.2) [eq:commonupper] follow.
-/

@[expose] public section

open MeasureTheory Matrix Filter

noncomputable section

namespace AndersonEdge

section Block

variable {l : ℕ} [NeZero l]

/-- The matrix of §10 is `−M` times the pencil at the energy `B_λ − λ²v`. -/
private theorem useUpper_matrix {lam : ℝ} (hlam : 0 < lam) (v : ℝ) (V : Site l → ℝ) :
    scaledK 1 lam v V = ((-(invDisorder lam) : ℝ) : ℂ) •
      pencil (invDisorder lam) (branchEnergy 1 lam v) V := by
  have h : √(invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le]
  ext x y
  simp only [scaledK, torusK, torusH, pencil, hamiltonian, h, branchEnergy, one_mul,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, div_inv_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [diagonal_apply_eq, one_apply_eq]
    push_cast
    ring
  · simp only [diagonal_apply_ne _ hxy, one_apply_ne hxy]
    push_cast
    ring

/-- The entries of the inverse, with the factor `h² = λ²`. -/
private theorem useUpper_entry {lam : ℝ} (hlam : 0 < lam) (v : ℝ) (V : Site l → ℝ) (x y : Site l) :
    √‖(scaledK 1 lam v V)⁻¹ x y‖ =
      lam * greenHalf (invDisorder lam) (branchEnergy 1 lam v) y x V := by
  have hM : (-(invDisorder lam) : ℝ) ≠ 0 := by
    rw [invDisorder]; exact neg_ne_zero.2 (by positivity)
  have hc : ((-(invDisorder lam) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM
  set A := pencil (invDisorder lam) (branchEnergy 1 lam v) V with hA
  have e : (scaledK 1 lam v V)⁻¹ = ((-(invDisorder lam) : ℝ) : ℂ)⁻¹ • A⁻¹ := by
    rw [useUpper_matrix hlam]
    by_cases h : IsUnit A.det
    · have : Invertible ((-(invDisorder lam) : ℝ) : ℂ) := invertibleOfNonzero hc
      rw [inv_smul A _ h, invOf_eq_inv]
    · have h' : ¬ IsUnit (((-(invDisorder lam) : ℝ) : ℂ) • A).det := by
        rw [det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
        rw [isUnit_iff_ne_zero] at h; tauto
      rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]
  have hn : ‖((-(invDisorder lam) : ℝ) : ℂ)⁻¹‖ = lam ^ 2 := by
    rw [norm_inv, Complex.norm_real, norm_neg, invDisorder, Real.norm_of_nonneg (by positivity),
      inv_inv]
  rw [e, Matrix.smul_apply, norm_smul, hn, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hlam.le, greenHalf]

omit [NeZero l] in
/-- The root of the Hilbert–Schmidt norm is at most the sum of the roots of the entries. -/
private theorem useUpper_hs (G : Matrix (Site l) (Site l) ℂ) (X Y : Finset (Site l)) :
    hsOn G X Y ^ (1 / 2 : ℝ) ≤ ∑ x ∈ X, ∑ y ∈ Y, √‖G x y‖ := by
  have h1 : hsOn G X Y ≤ ∑ x ∈ X, ∑ y ∈ Y, ‖G x y‖ := by
    have h0 : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, ‖G x y‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine Real.sqrt_le_iff.2 ⟨h0, ?_⟩
    rw [← Finset.sum_product', ← Finset.sum_product']
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => norm_nonneg _
  have h2 : ∀ (s : Finset (Site l × Site l)) (f : Site l × Site l → ℝ), (∀ p, 0 ≤ f p) →
      (∑ p ∈ s, f p) ^ (1 / 2 : ℝ) ≤ ∑ p ∈ s, f p ^ (1 / 2 : ℝ) := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Real.rpow_add_le_add_rpow (hf a) (Finset.sum_nonneg fun p _ => hf p)
        (by norm_num) (by norm_num)).trans (by gcongr)
  refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 (by norm_num)).trans ?_
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine (h2 _ _ fun p => norm_nonneg _).trans_eq ?_
  exact Finset.sum_congr rfl fun p _ => (Real.sqrt_eq_rpow _).symm

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem useUpper_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality of the torus distance. -/
private theorem useUpper_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z :=
  Anderson2D.Return.transferSquares_torusDist_triangle x y z

/-- The number of sites of a ball. -/
private theorem useUpper_card (a : Site l) (r : ℕ) : (tball a r).card ≤ (2 * r + 1) ^ 2 := by
  classical
  have h : tball a r ⊆ Finset.univ.image (Anderson2D.Native.winSite a r) := by
    intro z hz
    have hz : torusDist z a ≤ r := (Finset.mem_filter.1 hz).2
    rw [useUpper_comm] at hz
    obtain ⟨v, hv⟩ := Anderson2D.Native.budgetMean_exists_winSite a z r hz
    exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ]
  simp [Anderson2D.Native.Win, Fintype.card_prod, Fintype.card_fin, sq]

/-- **One block moment from (P) [eq:upper]**, the first display of §67: between two unit patches at
scaled distance at least `N/5` the half moment is at most `16C₀h^{−7/2}exp(−c₀Ne^{−C₀v}/(6h))`. -/
theorem useUpper_block {lam v c₀ C₀ : ℝ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 4) (hC : 0 < C₀)
    (hc : 0 < c₀) (hU : ∀ x y : Site l,
      UpperBound (invDisorder lam) (branchEnergy 1 lam v) c₀ C₀ x y)
    (hv : edgeU (invDisorder lam) (branchEnergy 1 lam v) = v) (hN : 2048 ≤ l * lam) (a b : Site l)
    (hab : l * lam / 5 ≤ lam * torusDist a b) :
    ∫⁻ V, ENNReal.ofReal (hsOn (scaledK 1 lam v V)⁻¹ (tball a (unitRad lam))
        (tball b (unitRad lam)) ^ (1 / 2 : ℝ)) ∂noiseLaw l ≤
      ENNReal.ofReal (16 * C₀ * lam ^ (-(7 / 2) : ℝ) *
        Real.exp (-(c₀ * (l * lam) * Real.exp (-(C₀ * v)) / (6 * lam)))) := by
  set r := unitRad lam with hr
  set X := tball a r
  set Y := tball b r
  set E := Real.exp (-(c₀ * (l * lam) * Real.exp (-(C₀ * v)) / (6 * lam))) with hE
  have hr1 : (r : ℝ) ≤ 1 / (2 * lam) := Nat.floor_le (by positivity)
  have hr2 : 2 * (r : ℝ) * lam ≤ 1 := by
    calc 2 * (r : ℝ) * lam ≤ 2 * (1 / (2 * lam)) * lam := by gcongr
      _ = 1 := by field_simp
  have hcard : ∀ z : Site l, ((tball z r).card : ℝ) ≤ 4 * lam ^ (-2 : ℝ) := by
    intro z
    have h1 : ((tball z r).card : ℝ) ≤ (2 * r + 1) ^ 2 := by exact_mod_cast useUpper_card z r
    have h2 : (2 * (r : ℝ) + 1) ≤ 2 / lam := by
      rw [le_div_iff₀ hlam]; nlinarith
    calc ((tball z r).card : ℝ) ≤ (2 * r + 1) ^ 2 := h1
      _ ≤ (2 / lam) ^ 2 := by gcongr
      _ = 4 * lam ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hlam.le, Real.rpow_ofNat]; field_simp; norm_num
  have hdist : ∀ x ∈ X, ∀ y ∈ Y, (l * lam) / (6 * lam) ≤ (torusDist y x : ℝ) := by
    intro x hx y hy
    have h1 : torusDist x a ≤ r := (Finset.mem_filter.1 hx).2
    have h2 : torusDist y b ≤ r := (Finset.mem_filter.1 hy).2
    have h3 : (torusDist a b : ℝ) ≤ r + torusDist y x + r := by
      have := useUpper_tri a x b
      have h4 := useUpper_tri x y b
      rw [useUpper_comm a x] at this
      rw [useUpper_comm x y] at h4
      exact_mod_cast (by omega : torusDist a b ≤ r + torusDist y x + r)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hbd : ∀ x ∈ X, ∀ y ∈ Y,
      ∫⁻ V, ENNReal.ofReal (√‖(scaledK 1 lam v V)⁻¹ x y‖) ∂noiseLaw l ≤
        ENNReal.ofReal (C₀ * lam ^ (1 / 2 : ℝ) * E) := by
    intro x hx y hy
    have hb := hU y x
    simp_rw [useUpper_entry hlam]
    rw [← ofReal_integral_eq_lintegral_ofReal (hb.integrable.const_mul lam)
      (Eventually.of_forall fun V => mul_nonneg hlam.le (Real.sqrt_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul]
    have h1 := hb.bound
    rw [hv] at h1
    have h2 : Real.exp (-(c₀ * torusDist y x * Real.exp (-(C₀ * v)))) ≤ E := by
      rw [hE]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc c₀ * (l * lam) * Real.exp (-(C₀ * v)) / (6 * lam)
          = c₀ * ((l * lam) / (6 * lam)) * Real.exp (-(C₀ * v)) := by ring
        _ ≤ _ := by gcongr; exact hdist x hx y hy
    have h3 : lam * (invDisorder lam) ^ (1 / 4 : ℝ) = lam ^ (1 / 2 : ℝ) := by
      rw [invDisorder, ← Real.rpow_natCast, ← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le]
      nth_rewrite 1 [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam]; norm_num
    calc lam * ∫ V, greenHalf (invDisorder lam) (branchEnergy 1 lam v) y x V ∂noiseLaw l
        ≤ lam * (C₀ * (invDisorder lam) ^ (1 / 4 : ℝ) * E) := by
          gcongr; exact h1.trans (by unfold invDisorder; gcongr)
      _ = C₀ * (lam * (invDisorder lam) ^ (1 / 4 : ℝ)) * E := by ring
      _ = _ := by rw [h3]
  have hm : ∀ x y : Site l, AEMeasurable
      (fun V => ENNReal.ofReal (√‖(scaledK 1 lam v V)⁻¹ x y‖)) (noiseLaw l) := by
    intro x y
    simp_rw [useUpper_entry hlam]
    exact ((hU y x).integrable.aestronglyMeasurable.aemeasurable.const_mul lam).ennreal_ofReal
  calc ∫⁻ V, ENNReal.ofReal (hsOn (scaledK 1 lam v V)⁻¹ X Y ^ (1 / 2 : ℝ)) ∂noiseLaw l
      ≤ ∫⁻ V, ∑ x ∈ X, ∑ y ∈ Y, ENNReal.ofReal (√‖(scaledK 1 lam v V)⁻¹ x y‖) ∂noiseLaw l := by
        refine lintegral_mono fun V => ?_
        refine (ENNReal.ofReal_le_ofReal (useUpper_hs _ _ _)).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          Real.sqrt_nonneg _]
        exact Finset.sum_congr rfl fun x _ => ENNReal.ofReal_sum_of_nonneg fun y _ =>
          Real.sqrt_nonneg _
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∫⁻ V, ENNReal.ofReal (√‖(scaledK 1 lam v V)⁻¹ x y‖) ∂noiseLaw l := by
        rw [lintegral_finsetSum' _ fun x _ => Finset.aemeasurable_fun_sum _ fun y _ => hm x y]
        exact Finset.sum_congr rfl fun x _ => lintegral_finsetSum' _ fun y _ => hm x y
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y, ENNReal.ofReal (C₀ * lam ^ (1 / 2 : ℝ) * E) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hbd x hx y hy
    _ = ENNReal.ofReal (X.card * (Y.card * (C₀ * lam ^ (1 / 2 : ℝ) * E))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg X.card),
          ENNReal.ofReal_mul (Nat.cast_nonneg Y.card),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp : (lam ^ (-(7 / 2) : ℝ) : ℝ) =
            lam ^ (-2 : ℝ) * lam ^ (-2 : ℝ) * lam ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; norm_num
        have h1 := hcard a
        have h2 := hcard b
        calc (X.card : ℝ) * (Y.card * (C₀ * lam ^ (1 / 2 : ℝ) * E))
            ≤ (4 * lam ^ (-2 : ℝ)) * ((4 * lam ^ (-2 : ℝ)) * (C₀ * lam ^ (1 / 2 : ℝ) * E)) := by
              gcongr
          _ = _ := by rw [hp]; ring

end Block

/-- A linear function is at most a multiple of the exponential for large arguments. -/
private theorem useUpper_exp (a k : ℝ) (hk : 0 < k) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → a * (1 + u) ^ 2 ≤ k * Real.exp u := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (4 * |a|)
  rw [mul_zero] at h
  obtain ⟨u₀, hu⟩ := eventually_atTop.1 (h.eventually_le_const hk)
  refine ⟨max u₀ 1, fun u hu' => ?_⟩
  have h1 := hu u ((le_max_left _ _).trans hu')
  have h2 : 1 ≤ u := (le_max_right _ _).trans hu'
  have h3 : (1 + u) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  have h4 : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg] at h1
  calc a * (1 + u) ^ 2 ≤ |a| * (4 * u ^ 2) :=
        mul_le_mul (le_abs_self a) h3 (by positivity) (abs_nonneg a)
    _ = 4 * |a| * (u ^ 2 * (Real.exp u)⁻¹) * Real.exp u := by field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
-- One proof carries all fields of the window and the numerical inequalities.
/-- **The window of §67 from (P) [eq:upper].** Inside the free band the premise of the block
argument holds on the strip of width two about `u`, with `T = 2 + u`, `p = 1/16`, the power `B =
200` and the common length `2e^{C₂u}`. `C₂` reads `C₀` only; the constant `C` of the block argument
is free. -/
theorem upper_window (h : UpperStmt) : ∃ C₂ d₁ : ℝ, 0 < C₂ ∧ 0 < d₁ ∧ ∀ C : ℝ, 1 ≤ C →
    ∃ u₀ : ℝ, ∀ (u lam : ℝ) (J : Set ℝ), u₀ ≤ u → 0 < lam → lam ^ 2 * (u + 1) ≤ d₁ →
      MeasurableSet J → (∀ v ∈ J, edgeShift lam ≤ v ∧ |v - u| ≤ 1) →
        CommonWindow C lam (1 / 16) (2 + u) (2 * Real.exp (C₂ * u)) J := by
  obtain ⟨d₀, c₀, C₀, M₀, hd, hc, hC₀, hM₀, hU⟩ := h
  have hd1 : 0 < min d₀ 4 := lt_min hd (by norm_num)
  refine ⟨C₀ + 2, min d₀ 4, by linarith, hd1, fun C hC => ?_⟩
  obtain ⟨u₁, h₁⟩ := useUpper_exp (|Real.log (16 * C₀)| + 25 + 1600 * (C₀ + 3))
    (c₀ * Real.exp (-C₀) / 6) (by positivity)
  obtain ⟨u₂, h₂⟩ := useUpper_exp (8 * C) 1 one_pos
  refine ⟨max (max u₁ u₂) (max (4 * (M₀ + 16)) 2048), fun u lam J hu hlam hs hJ hv => ?_⟩
  have hu1 : u₁ ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu2 : u₂ ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hu3 : 4 * (M₀ + 16) ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hu4 : 2048 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hl2 : lam ^ 2 * (M₀ + 16) ≤ 1 := by
    have : lam ^ 2 * (4 * (M₀ + 16)) ≤ 4 :=
      ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg lam)).trans hs).trans (min_le_right _ _)
    linarith
  have hl4 : lam ≤ 1 / 4 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [sq_nonneg lam]
  have hM : M₀ ≤ invDisorder lam := by
    rw [invDisorder, ← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg lam]
  have hM1 : 1 ≤ invDisorder lam := hM₀.trans hM
  have hMl : invDisorder lam * lam ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hexp1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  refine ⟨hlam, hl4, hJ, by linarith, fun v hv' => ?_, ?_, ?_⟩
  · have h1 := (hv v hv')
    have h2 := abs_le.1 h1.2
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : Real.exp u ≤ Real.exp ((C₀ + 2) * u) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  refine (ae_restrict_mem hJ).mono fun v hv' => ?_
  obtain ⟨hv1, hv2⟩ := hv v hv'
  have hv3 := abs_le.1 hv2
  set X := Real.exp ((C₀ + 2) * u) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hXu : Real.exp u ≤ X := Real.exp_le_exp.2 (by nlinarith)
  set m := ⌈X / lam⌉₊ with hm
  have hm1 : X ≤ m * lam := (div_le_iff₀ hlam).1 (Nat.le_ceil _)
  have hm2 : (m : ℝ) * lam ≤ 2 * X := by
    have h1 : (m : ℝ) < X / lam + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (m : ℝ) * lam ≤ (X / lam + 1) * lam := by gcongr
    rw [add_mul, div_mul_cancel₀ _ hlam.ne'] at h2
    linarith
  have hm0 : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hNZ : NeZero m := ⟨hm0.ne'⟩
  set N := (m : ℝ) * lam with hN
  have hN1 : 2048 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  -- the energy
  have hc0 : 0 ≤ edgeShift lam := by
    unfold edgeShift; exact mul_nonneg (by positivity) (Real.log_nonneg hM1)
  have hE : branchEnergy 1 lam v = 4 - lam ^ 2 * (v - edgeShift lam) := by
    unfold branchEnergy shiftedEdge; ring
  have hE1 : 0 ≤ lam ^ 2 * (v - edgeShift lam) := mul_nonneg (sq_nonneg _) (by linarith)
  have hE2 : lam ^ 2 * (v - edgeShift lam) ≤ min d₀ 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans hs
  have hE3 : |branchEnergy 1 lam v| = 4 - lam ^ 2 * (v - edgeShift lam) := by
    rw [hE, abs_of_nonneg (by linarith [hE2.trans (min_le_right d₀ 4)])]
  have hEv : edgeU (invDisorder lam) (branchEnergy 1 lam v) = v := by
    unfold edgeU
    rw [hE3]
    have : Real.log (invDisorder lam) / (4 * Real.pi) = edgeShift lam := by
      unfold edgeShift; ring
    rw [this]
    linear_combination (v - edgeShift lam) * hMl
  refine ⟨m, hNZ, 200, hN1, hm2, ?_, ?_⟩
  · refine periodTest_of_hs (q := 1 / 2) hlam (by norm_num) (by norm_num) hN1 fun a b hab _ => ?_
    refine (useUpper_block hlam hl4 hC₀ hc (fun x y => hU _ _ hM ?_ ?_ m x y) hEv hN1 a b
      hab).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [hE3]; linarith
    · rw [hE3]; linarith [hE2.trans (min_le_left d₀ 4)]
    -- the numbers
    have hL : Real.log (1 / lam) ≤ 7 * (1 + u) := by
      have h1 : edgeShift lam * (2 * Real.pi) = Real.log (1 / lam) := by
        unfold edgeShift invDisorder
        rw [Real.log_inv, Real.log_pow, one_div lam, Real.log_inv]
        field_simp; push_cast; ring
      rw [← h1]
      calc edgeShift lam * (2 * Real.pi) ≤ (1 + u) * 7 := by
            gcongr
            · linarith
            · linarith [Real.pi_lt_d2]
        _ = _ := by ring
    have hlogN : Real.log N ≤ 1 + (C₀ + 2) * u := by
      calc Real.log N ≤ Real.log (2 * X) := Real.log_le_log hN0 hm2
        _ = Real.log 2 + (C₀ + 2) * u := by
          rw [Real.log_mul two_ne_zero hX0.ne', hX, Real.log_exp]
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    have hdec : c₀ * Real.exp (-C₀) / 6 * Real.exp u ≤
        c₀ * N * Real.exp (-(C₀ * v)) / (6 * lam) := by
      have h1 : Real.exp (-C₀) * Real.exp u ≤ N * Real.exp (-(C₀ * v)) := by
        calc Real.exp (-C₀) * Real.exp u ≤ X * Real.exp (-(C₀ * v)) := by
              rw [hX, ← Real.exp_add, ← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              nlinarith
          _ ≤ _ := by gcongr
      have h2 : N * Real.exp (-(C₀ * v)) ≤ N * Real.exp (-(C₀ * v)) / lam := by
        rw [le_div_iff₀ hlam]
        have : 0 ≤ N * Real.exp (-(C₀ * v)) := by positivity
        nlinarith
      calc c₀ * Real.exp (-C₀) / 6 * Real.exp u = c₀ / 6 * (Real.exp (-C₀) * Real.exp u) := by ring
        _ ≤ c₀ / 6 * (N * Real.exp (-(C₀ * v)) / lam) := by gcongr; exact h1.trans h2
        _ = _ := by ring
    have hbig := (h₁ u hu1).trans hdec
    have e1 : (16 * C₀ * lam ^ (-(7 / 2) : ℝ)) =
        Real.exp (Real.log (16 * C₀) + 7 / 2 * Real.log (1 / lam)) := by
      rw [Real.exp_add, Real.exp_log (by positivity), one_div, Real.log_inv,
        Real.rpow_def_of_pos hlam]
      congr 2; ring
    rw [e1, ← Real.exp_add, Real.rpow_def_of_pos hN0]
    refine Real.exp_le_exp.2 ?_
    have h5 : Real.log N * (-(200 * (1 / 2) / (1 / 16))) = -(1600 * Real.log N) := by ring
    rw [h5]
    have h6 := le_abs_self (Real.log (16 * C₀))
    have h7 := abs_nonneg (Real.log (16 * C₀))
    have h8 : (|Real.log (16 * C₀)| + 25 + 1600 * (C₀ + 3)) * (1 + u) ≤
        c₀ * N * Real.exp (-(C₀ * v)) / (6 * lam) := by
      refine le_trans ?_ hbig
      gcongr
      nlinarith
    have h9 : 0 ≤ |Real.log (16 * C₀)| * u := mul_nonneg h7 (by linarith)
    rw [← hN]
    nlinarith
  · have h1 : N ^ (2 - (200 : ℝ) / 4) ≤ Real.exp (-u) := by
      have h2 : N ^ (2 - (200 : ℝ) / 4) ≤ N ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      refine h2.trans ?_
      rw [Real.rpow_neg_one, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos u) (hXu.trans hm1)
    have h3 := h₂ u hu2
    unfold periodRatio
    calc C * (2 + u) ^ 2 * N ^ (2 - (200 : ℝ) / 4) ≤ C * (4 * (1 + u) ^ 2) * Real.exp (-u) := by
          gcongr
          nlinarith
      _ = (8 * C * (1 + u) ^ 2) * Real.exp (-u) / 2 := by ring
      _ ≤ (1 * Real.exp u) * Real.exp (-u) / 2 := by gcongr
      _ = 1 / 2 := by rw [one_mul, ← Real.exp_add]; simp

end AndersonEdge
