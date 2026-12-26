module

public import AndersonEdge.Tube.Event
public import AndersonEdge.Tube.Packet

/-!
# The correction of the wave packet

The second moments of `V_N z` for a fixed vector `z`, which control the correction
`q = -b (A_n - μ)⁻¹ (1 - P_*) V_N z` of §73.3 [tube:level], and the event of probability at least
one half on which all estimates of §73.3 hold.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {n : ℕ} [NeZero n]

/-- `V_N z` in the Fourier basis, §73.3 [tube:level]. -/
def tubeImage (N : ℕ) (V : Site n → ℝ) (z : Site n → ℂ) (p : Site n) : ℂ :=
  if lattice_shell p < N then ∑ q, tubeXi V (p - q) * tubeCut N z q else 0

/-- The normalized sum of the four squared norms of §73.3 [tube:level]: those of `P_* V_N z`, `q`,
`W^{1/2} q` and of `q` in `H¹`, without the factor `b²`. -/
def tubeFluct (N : ℕ) (k μ : ℝ) (V : Site n → ℝ) (z : Site n → ℂ) : ℝ :=
  ∑ p, ‖tubeImage N V z p‖ ^ 2 * if |gridSymbol p - μ| ≤ k then k⁻¹ else
    (k + tubeWt k μ p / Real.log k + (1 + gridSymbol p) / k) / (gridSymbol p - μ) ^ 2

omit [NeZero n] in
/-- The symbol `a(p)` is nonnegative, §73.1 [tube:fourier]. -/
private theorem correct_symbol_nonneg (p : Site n) : 0 ≤ gridSymbol p := by
  unfold gridSymbol; positivity

/-- The second moment of a linear form of the Gaussian array, §73.3 [tube:level]. -/
private theorem correct_second (a : Site n → ℝ) :
    ∫⁻ V, ENNReal.ofReal ((∑ y, a y * V y) ^ 2) ∂noiseLaw n ≤
      ENNReal.ofReal (8 * ∑ y, a y ^ 2) := by
  have hlaw : noiseLaw n = Anderson2D.Grid.stdGauss (Site n) := by
    unfold noiseLaw Anderson2D.Grid.stdGauss
    rfl
  rw [hlaw]
  have h := gaussLinear_eLpNorm_le a (p := 2) (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    ENNReal.ofReal_ne_top (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).const_mul _).aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num)] at h
  have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at h2
  have e1 : ∀ x : ℝ, ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num),
      Real.rpow_two, sq_abs]
  have e2 : (2 * Real.sqrt 2 * Real.sqrt (∑ y, a y ^ 2)) ^ (2 : ℝ) = 8 * ∑ y, a y ^ 2 := by
    rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    ring
  simp only [e1] at h2
  rw [e2] at h2
  exact h2

/-- The Fourier coefficient `ξ(p)` is continuous in the array, §73.1 [tube:fourier]. -/
private theorem correct_xi_continuous (p : Site n) :
    Continuous fun V : Site n → ℝ => tubeXi V p := by
  unfold tubeXi gridHat
  fun_prop

/-- The entries of `V_N z` are continuous in the array, §73.3 [tube:level]. -/
private theorem correct_image_continuous (N : ℕ) (z : Site n → ℂ) (p : Site n) :
    Continuous fun V : Site n → ℝ => tubeImage N V z p := by
  unfold tubeImage
  split_ifs
  · exact continuous_finsetSum _ fun q _ => (correct_xi_continuous _).mul continuous_const
  · exact continuous_const

/-- Each Fourier entry of `V_N z` has second moment at most a constant times `‖z‖²`,
§73.3 [tube:level]. -/
private theorem correct_image_sq (N : ℕ) (z : Site n → ℂ) (p : Site n) :
    ∫⁻ V, ENNReal.ofReal (‖tubeImage N V z p‖ ^ 2) ∂noiseLaw n ≤
      ENNReal.ofReal (8 * ∑ q, ‖z q‖ ^ 2) := by
  by_cases hp : lattice_shell p < N
  swap
  · have h0 : ∀ V : Site n → ℝ, tubeImage N V z p = 0 := fun V => by
      rw [tubeImage, ite_eq_right hp]
    simp [h0]
  obtain ⟨f, hf⟩ : ∃ f : Site n → ℂ, f = tubeInv (tubeCut N z) := ⟨_, rfl⟩
  have hhat : tubeHat f = tubeCut N z := by rw [hf]; exact (tubeHat_inv _).2.1
  obtain ⟨c, hc⟩ : ∃ c : Site n → ℂ,
      c = fun x => -(star (Anderson2D.Fourier.phase n p x) * f x) := ⟨_, rfl⟩
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have himg : ∀ V : Site n → ℝ, tubeImage N V z p = ∑ x, c x * (V x : ℂ) := by
    intro V
    rw [tubeImage, ite_eq_left hp, ← hhat, ← tubeHat_mul, tubeHat, gridHat, ← mul_assoc,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hc]
    push_cast
    field_simp
  have hsq : ∀ V : Site n → ℝ, ‖tubeImage N V z p‖ ^ 2 =
      (∑ x, (c x).re * V x) ^ 2 + (∑ x, (c x).im * V x) ^ 2 := by
    intro V
    rw [himg, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    ring
  have hmass : (∑ x, (c x).re ^ 2) + (∑ x, (c x).im ^ 2) ≤ ∑ q, ‖z q‖ ^ 2 := by
    have h1 : ∀ x, (c x).re ^ 2 + (c x).im ^ 2 = ‖f x‖ ^ 2 := by
      intro x
      have h2 : ‖c x‖ = ‖f x‖ := by
        have h3 : ‖Anderson2D.Fourier.phase n p x‖ = 1 := by
          rw [Anderson2D.Fourier.phase, norm_mul, AddChar.norm_apply, AddChar.norm_apply, mul_one]
        rw [hc]
        simp only [norm_neg, norm_mul, norm_star, h3, one_mul]
      rw [← h2, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => h1 x, ← (tubeHat_inv f).2.2, hhat]
    refine Finset.sum_le_sum fun q _ => ?_
    unfold tubeCut
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  simp only [hsq]
  have hsplit : ∀ V : Site n → ℝ,
      ENNReal.ofReal ((∑ x, (c x).re * V x) ^ 2 + (∑ x, (c x).im * V x) ^ 2) =
        ENNReal.ofReal ((∑ x, (c x).re * V x) ^ 2) +
          ENNReal.ofReal ((∑ x, (c x).im * V x) ^ 2) :=
    fun V => ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
  simp only [hsplit]
  rw [lintegral_add_left (by fun_prop)]
  refine (add_le_add (correct_second _) (correct_second _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- The weight of `tubeFluct` off the band `|a - μ| ≤ k`, §73.3 [tube:level]. -/
private theorem correct_weight_off {k μ a C₁ : ℝ} (hk : 2 ≤ k) (hC₁ : 0 ≤ C₁)
    (hμ : |μ| ≤ C₁ * k ^ 2) (hd : k < |a - μ|) :
    (k + (k + |a - μ|) / Real.log k + (1 + a) / k) / (a - μ) ^ 2 ≤
      (C₁ + 5 / 4) * (k / |a - μ| ^ 2) + (4 / Real.log k + 2 / k) * (k + |a - μ|)⁻¹ := by
  have hk0 : 0 < k := by linarith
  have hL : 0 < Real.log k := Real.log_pos (by linarith)
  have hsq : (a - μ) ^ 2 = |a - μ| ^ 2 := (sq_abs _).symm
  have hau : a ≤ μ + |a - μ| := by linarith [le_abs_self (a - μ)]
  rw [hsq]
  obtain ⟨d, hde⟩ : ∃ d, d = |a - μ| := ⟨_, rfl⟩
  rw [← hde] at hd hau ⊢
  have hd0 : 0 < d := hk0.trans hd
  have h1 : (k + d) / Real.log k / d ^ 2 ≤ 4 / Real.log k * (k + d)⁻¹ := by
    have h : (k + d) / d ^ 2 ≤ 4 / (k + d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (k + d) / Real.log k / d ^ 2 = (k + d) / d ^ 2 / Real.log k := by ring
      _ ≤ 4 / (k + d) / Real.log k := by gcongr
      _ = _ := by ring
  have h2 : (1 + a) / k / d ^ 2 ≤ (C₁ + 1 / 4) * (k / d ^ 2) + 2 / k * (k + d)⁻¹ := by
    have hμk : 1 + μ ≤ (C₁ + 1 / 4) * k ^ 2 := by
      nlinarith [(le_abs_self μ).trans hμ]
    have h3 : (1 + a) / k / d ^ 2 ≤ ((C₁ + 1 / 4) * k ^ 2 + d) / k / d ^ 2 := by
      gcongr ?_ / _ / _
      linarith
    have h4 : d⁻¹ ≤ 2 * (k + d)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hd0 (by positivity)]
      linarith
    have h5 : ((C₁ + 1 / 4) * k ^ 2 + d) / k / d ^ 2 =
        (C₁ + 1 / 4) * (k / d ^ 2) + k⁻¹ * d⁻¹ := by
      field_simp
    have h6 : k⁻¹ * d⁻¹ ≤ 2 / k * (k + d)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hk0.le)).trans (le_of_eq ?_)
      ring
    linarith
  rw [add_div, add_div]
  have e : (C₁ + 5 / 4) * (k / d ^ 2) + (4 / Real.log k + 2 / k) * (k + d)⁻¹ =
      k / d ^ 2 + 4 / Real.log k * (k + d)⁻¹ +
        ((C₁ + 1 / 4) * (k / d ^ 2) + 2 / k * (k + d)⁻¹) := by ring
  rw [e]
  exact add_le_add (add_le_add le_rfl h1) h2

/-- The sum of `k / (a - μ)²` over the low modes off the band, by dyadic shells,
§73.3 [tube:level]. -/
private theorem correct_dyadic (C₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (N : ℕ) (k μ : ℝ),
    N ^ 4 ≤ n ^ 2 → 1 ≤ k → |μ| ≤ C₁ * k ^ 2 →
      (∑ p : Site n, if lattice_shell p < N ∧ k < |gridSymbol p - μ| then
        k / |gridSymbol p - μ| ^ 2 else 0) ≤ 4 * C := by
  obtain ⟨C, hC, hb⟩ := tube_band_count C₁
  refine ⟨C, hC, fun n _ N k μ hN hk hμ => ?_⟩
  have hk0 : 0 < k := by linarith
  have hex : ∀ p : Site n, ∃ m : ℕ, k < |gridSymbol p - μ| →
      k * 2 ^ m ≤ |gridSymbol p - μ| ∧ |gridSymbol p - μ| ≤ k * 2 ^ (m + 1) := by
    intro p
    by_cases h : k < |gridSymbol p - μ|
    · obtain ⟨m, h1, h2⟩ := exists_nat_pow_near (x := |gridSymbol p - μ| / k) (y := (2 : ℝ))
        ((one_le_div hk0).2 h.le) one_lt_two
      rw [le_div_iff₀ hk0, mul_comm] at h1
      rw [div_lt_iff₀ hk0, mul_comm] at h2
      exact ⟨m, fun _ => ⟨h1, h2.le⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hex
  obtain ⟨J, hJ⟩ : ∃ J, J = Finset.univ.sup m + 1 := ⟨_, rfl⟩
  have hpt : ∀ p : Site n, (if lattice_shell p < N ∧ k < |gridSymbol p - μ| then
      k / |gridSymbol p - μ| ^ 2 else 0) ≤
      ∑ j ∈ Finset.range J, if lattice_shell p < N ∧ |gridSymbol p - μ| ≤ k * 2 ^ (j + 1) then
        (k * 4 ^ j)⁻¹ else 0 := by
    intro p
    have hnn : ∀ j ∈ Finset.range J, (0 : ℝ) ≤
        if lattice_shell p < N ∧ |gridSymbol p - μ| ≤ k * 2 ^ (j + 1) then (k * 4 ^ j)⁻¹
          else 0 := by
      intro j _
      split_ifs
      · positivity
      · exact le_rfl
    split_ifs with h
    swap
    · exact Finset.sum_nonneg hnn
    obtain ⟨h1, h2⟩ := hm p h.2
    have hmem : m p ∈ Finset.range J := by
      rw [Finset.mem_range, hJ]
      exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p))
    refine le_trans ?_ (Finset.single_le_sum hnn hmem)
    rw [ite_eq_left (And.intro h.1 h2)]
    have h4 : (4 : ℝ) ^ m p = (2 ^ m p) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc k / |gridSymbol p - μ| ^ 2 ≤ k / (k * 2 ^ m p) ^ 2 := by gcongr
      _ = _ := by rw [h4]; field_simp
  refine (Finset.sum_le_sum fun p _ => hpt p).trans ?_
  rw [Finset.sum_comm]
  have hj : ∀ j ∈ Finset.range J,
      (∑ p : Site n, if lattice_shell p < N ∧ |gridSymbol p - μ| ≤ k * 2 ^ (j + 1) then
        (k * 4 ^ j)⁻¹ else 0) ≤ 2 * C * (1 / 2) ^ j := by
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 := hb n N k μ (k * 2 ^ (j + 1)) hN hk hμ
      (le_mul_of_one_le_right hk0.le (one_le_pow₀ one_le_two))
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
    have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by
      rw [← mul_pow]; norm_num
    rw [h4, div_pow, one_pow, pow_succ]
    field_simp
  refine (Finset.sum_le_sum hj).trans ?_
  rw [← Finset.mul_sum]
  have := sum_geometric_two_le J
  nlinarith

/-- The sum of the weights of `tubeFluct` over the low modes is bounded, §73.3 [tube:level]. -/
private theorem correct_weight_sum (A : ℕ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) : ∃ S : ℝ, 0 < S ∧
    ∀ (n : ℕ) [NeZero n] (k μ : ℝ), 2 ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 → |μ| ≤ C₁ * k ^ 2 →
      (∑ p : Site n, if lattice_shell p < tubeSize A k then
        (if |gridSymbol p - μ| ≤ k then k⁻¹ else
          (k + tubeWt k μ p / Real.log k + (1 + gridSymbol p) / k) / (gridSymbol p - μ) ^ 2)
        else 0) ≤ S := by
  obtain ⟨Cb, hCb, hb⟩ := tube_band_count C₁
  obtain ⟨Cd, hCd, hd⟩ := correct_dyadic C₁
  obtain ⟨Ct, hCt, ht⟩ := tube_weight_trace A C₁
  refine ⟨Cb + (C₁ + 5 / 4) * (4 * Cd) + 6 * Ct, by positivity, fun n _ k μ hk hN hμ => ?_⟩
  have hk0 : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hL : 0 < Real.log k := Real.log_pos (by linarith)
  have hN4 : tubeSize A k ^ 4 ≤ n ^ 2 := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    rw [← pow_mul, ← pow_mul]
    exact hN.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne n)) (by norm_num))
  have hpt : ∀ p : Site n, (if lattice_shell p < tubeSize A k then
      (if |gridSymbol p - μ| ≤ k then k⁻¹ else
        (k + tubeWt k μ p / Real.log k + (1 + gridSymbol p) / k) / (gridSymbol p - μ) ^ 2)
        else 0) ≤
      (if lattice_shell p < tubeSize A k ∧ |gridSymbol p - μ| ≤ k then k⁻¹ else 0) +
        (C₁ + 5 / 4) * (if lattice_shell p < tubeSize A k ∧ k < |gridSymbol p - μ| then
          k / |gridSymbol p - μ| ^ 2 else 0) +
        (4 / Real.log k + 2 / k) *
          (if lattice_shell p < tubeSize A k then (tubeWt k μ p)⁻¹ else 0) := by
    intro p
    by_cases hP : lattice_shell p < tubeSize A k
    swap
    · simp [hP]
    have hW : 0 ≤ (4 / Real.log k + 2 / k) * (tubeWt k μ p)⁻¹ := by
      unfold tubeWt; positivity
    by_cases hbd : |gridSymbol p - μ| ≤ k
    · simp only [hP, hbd, not_lt.2 hbd, and_true, and_false, ite_true, ite_false, mul_zero,
        add_zero]
      linarith
    · have hlt : k < |gridSymbol p - μ| := not_le.1 hbd
      simp only [hP, hbd, hlt, and_true, and_false, ite_true, ite_false, zero_add]
      exact correct_weight_off hk hC₁ hμ hlt
  refine (Finset.sum_le_sum fun p _ => hpt p).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (∑ p : Site n, if lattice_shell p < tubeSize A k ∧ |gridSymbol p - μ| ≤ k then
      k⁻¹ else 0) ≤ Cb := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h := hb n (tubeSize A k) k μ k hN4 hk1 hμ le_rfl
    refine (mul_le_mul_of_nonneg_right h (inv_nonneg.2 hk0.le)).trans (le_of_eq ?_)
    field_simp
  have h2 := hd n (tubeSize A k) k μ hN4 hk1 hμ
  have h3 := ht n k μ hN4 hk hμ
  have h4 : (4 / Real.log k + 2 / k) * (Ct * Real.log k) ≤ 6 * Ct := by
    have e : (4 / Real.log k + 2 / k) * (Ct * Real.log k) = 4 * Ct + 2 * Ct * (Real.log k / k) := by
      field_simp
    have h5 : Real.log k / k ≤ 1 := (div_le_one hk0).2 (Real.log_le_self hk0.le)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * Ct)
    rw [e]
    linarith
  refine add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) ?_
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4

omit [NeZero n] in
/-- The weight of `tubeFluct` is nonnegative for `k ≥ 2`, §73.3 [tube:level]. -/
private theorem correct_weight_nonneg {k μ : ℝ} (hk : 2 ≤ k) (p : Site n) :
    0 ≤ if |gridSymbol p - μ| ≤ k then k⁻¹ else
      (k + tubeWt k μ p / Real.log k + (1 + gridSymbol p) / k) / (gridSymbol p - μ) ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hL : 0 < Real.log k := Real.log_pos (by linarith)
  have ha := correct_symbol_nonneg p
  split_ifs
  · positivity
  · unfold tubeWt; positivity

/-- The mean of the four squared norms is bounded, for every fixed vector, §73.3 [tube:level]. -/
theorem tubeFluct_mean (A : ℕ) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) : ∃ C k₀ : ℝ, 0 < C ∧ 2 ≤ k₀ ∧
    ∀ (n : ℕ) [NeZero n] (k μ : ℝ), k₀ ≤ k → tubeSize A k ^ 8 ≤ n ^ 3 → c₁ * k ^ 2 ≤ μ →
      μ ≤ C₁ * k ^ 2 → ∀ z : Site n → ℂ,
        ∫⁻ V, ENNReal.ofReal (tubeFluct (tubeSize A k) k μ V z) ∂noiseLaw n ≤
          ENNReal.ofReal (C * ∑ p, ‖z p‖ ^ 2) := by
  obtain ⟨S, hS, hsum⟩ := correct_weight_sum A (C₁ := |C₁|) (abs_nonneg _)
  refine ⟨8 * S, 2, by positivity, le_rfl, fun n _ k μ hk hN hμ1 hμ2 z => ?_⟩
  have hμ0 : 0 ≤ μ := (by positivity : 0 ≤ c₁ * k ^ 2).trans hμ1
  have hμ : |μ| ≤ |C₁| * k ^ 2 := by
    rw [abs_of_nonneg hμ0]
    exact hμ2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hw := correct_weight_nonneg (n := n) (μ := μ) hk
  have hsw := hsum n k μ hk hN hμ
  obtain ⟨w, hwdef⟩ : ∃ w : Site n → ℝ, w = fun p => if |gridSymbol p - μ| ≤ k then k⁻¹ else
      (k + tubeWt k μ p / Real.log k + (1 + gridSymbol p) / k) / (gridSymbol p - μ) ^ 2 :=
    ⟨_, rfl⟩
  have hw0 : ∀ p, 0 ≤ w p := fun p => by rw [hwdef]; exact hw p
  have hwsum : (∑ p : Site n, if lattice_shell p < tubeSize A k then w p else 0) ≤ S := by
    simp only [hwdef]; exact hsw
  have hfl : ∀ V : Site n → ℝ, ENNReal.ofReal (tubeFluct (tubeSize A k) k μ V z) =
      ∑ p, ENNReal.ofReal (‖tubeImage (tubeSize A k) V z p‖ ^ 2) * ENNReal.ofReal (w p) := by
    intro V
    have e : tubeFluct (tubeSize A k) k μ V z =
        ∑ p, ‖tubeImage (tubeSize A k) V z p‖ ^ 2 * w p := by
      simp only [tubeFluct, hwdef]
    rw [e, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (sq_nonneg _) (hw0 p)]
    exact Finset.sum_congr rfl fun p _ => ENNReal.ofReal_mul (sq_nonneg _)
  have hmeas : ∀ p : Site n, Measurable fun V : Site n → ℝ =>
      ENNReal.ofReal (‖tubeImage (tubeSize A k) V z p‖ ^ 2) := fun p =>
    ENNReal.measurable_ofReal.comp ((correct_image_continuous _ z p).norm.pow 2).measurable
  simp only [hfl]
  rw [lintegral_finsetSum _ fun p _ => (hmeas p).mul_const _]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ p, ‖z p‖ ^ 2 := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [← hZ]
  have hterm : ∀ p : Site n,
      ∫⁻ V, ENNReal.ofReal (‖tubeImage (tubeSize A k) V z p‖ ^ 2) * ENNReal.ofReal (w p)
          ∂noiseLaw n ≤
        ENNReal.ofReal (8 * Z * if lattice_shell p < tubeSize A k then w p else 0) := by
    intro p
    rw [lintegral_mul_const _ (hmeas p)]
    split_ifs with hP
    · rw [ENNReal.ofReal_mul (by positivity), hZ]
      exact mul_le_mul_left (correct_image_sq _ z p) _
    · have h0 : ∀ V : Site n → ℝ, tubeImage (tubeSize A k) V z p = 0 := fun V => by
        rw [tubeImage, ite_eq_right hP]
      simp [h0]
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  have hnn : ∀ p ∈ (Finset.univ : Finset (Site n)),
      0 ≤ 8 * Z * if lattice_shell p < tubeSize A k then w p else 0 := by
    intro p _
    refine mul_nonneg (by positivity) ?_
    split_ifs
    exacts [hw0 p, le_rfl]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left hwsum (by positivity)).trans (le_of_eq ?_)
  ring

/-- The good event of §73.3 [tube:level] with constant `C₀`, for a fixed vector `p`. -/
structure TubeGood (A : ℕ) (C₀ lam u : ℝ) (p : Site n → ℂ) (V : Site n → ℝ) : Prop where
  /-- `B ≤ C₀`. -/
  size : tubeB V ≤ C₀
  /-- `|z₀| ≤ C₀` for the component `z₀` along the weights. -/
  shift : (∑ y, tubeWeight lam n y * V y) ^ 2 ≤ C₀ ^ 2 * ∑ y : Site n, tubeWeight lam n y ^ 2
  /-- (73.9) [tube:matrix]. -/
  norm : tubeNorm (tubeX (tubeSize A (tubeFreq lam n u)) (tubeFreq lam n u) (tubeMu n lam u) V) ≤
    C₀ * (Real.log (tubeFreq lam n u) / Real.sqrt (tubeFreq lam n u))
  /-- The four second moments. -/
  fluct : tubeFluct (tubeSize A (tubeFreq lam n u)) (tubeFreq lam n u) (tubeMu n lam u) V
    (tubeHat p) ≤ C₀

/-- A linear form of the array exceeds `K` times its standard deviation with probability at most
`1/8` for `K ≥ 8`, §73.3 [tube:level]. -/
private theorem correct_linear_tail (a : Site n → ℝ) (ha : 0 < ∑ y, a y ^ 2) {K : ℝ}
    (hK : 8 ≤ K) : noiseLaw n {V | K ^ 2 * ∑ y, a y ^ 2 < (∑ y, a y * V y) ^ 2} ≤
      ENNReal.ofReal (1 / 8) := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ y, a y ^ 2 := ⟨_, rfl⟩
  rw [← hs] at ha ⊢
  have hK0 : 0 < K := by linarith
  have ht : 0 < K ^ 2 * s := by positivity
  have hmk := mul_meas_ge_le_lintegral₀ (μ := noiseLaw n)
    (f := fun V : Site n → ℝ => ENNReal.ofReal ((∑ y, a y * V y) ^ 2))
    (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).const_mul _).pow_const 2)).aemeasurable (ENNReal.ofReal (K ^ 2 * s))
  have hsub : {V : Site n → ℝ | K ^ 2 * s < (∑ y, a y * V y) ^ 2} ⊆
      {V | ENNReal.ofReal (K ^ 2 * s) ≤ ENNReal.ofReal ((∑ y, a y * V y) ^ 2)} :=
    fun V hV => ENNReal.ofReal_le_ofReal (le_of_lt hV)
  have h5 := (mul_le_mul_right (measure_mono hsub) _).trans (hmk.trans (correct_second a))
  rw [← hs, mul_comm, ← ENNReal.le_div_iff_mul_le (by left; exact (ENNReal.ofReal_pos.2 ht).ne')
    (by left; exact ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos ht] at h5
  refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ ht]
  have h6 : (8 : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK 2
  nlinarith [mul_le_mul_of_nonneg_right h6 ha.le]

omit [NeZero n] in
/-- The range of Theorem 31 [tube:thm] at a smaller threshold. -/
private theorem correct_range {ds u₀ v lam u : ℝ} (h : TubeRange ds u₀ lam u n) (hv : v ≤ u₀) :
    TubeRange ds v lam u n :=
  ⟨h.lam_pos, hv.trans h.u_ge, h.u_le, h.b_ge, h.b_le⟩

/-- The good event has probability at least one half, uniformly in the unit vector, §73.3
[tube:level]. -/
theorem tubeGood_prob (A : ℕ) : ∃ C₀ u₀ : ℝ, 1 ≤ C₀ ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → n = tubeSide lam u →
      ∀ p : Site n → ℂ, ∑ y, ‖p y‖ ^ 2 = 1 → 1 / 2 ≤ noiseLaw n {V | TubeGood A C₀ lam u p V} := by
  obtain ⟨cB, CB, hcB, hCB, hB⟩ := tubeB_tail
  obtain ⟨C₂, k₂, hC₂, hk₂, hM⟩ := tube_matrix A (c₁ := 1 / 2) (C₁ := 2) (by norm_num)
  obtain ⟨C₃, k₃, hC₃, hk₃, hF⟩ := tubeFluct_mean A (c₁ := 1 / 2) (C₁ := 2) (by norm_num)
  obtain ⟨c, C, u₁, hc, hC, hu₁, hw⟩ := tubeWeight_facts
  obtain ⟨u₀, hu₀, hs⟩ := tube_scales A (max 8 (max k₂ k₃)) (c₀ := 1) one_pos
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ t ≥ T, CB * Real.exp (-cB * t) ≤ 1 / 8 := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hcB)).const_mul CB
    rw [mul_zero] at h
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
      (h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8))
    exact ⟨T, fun t ht => by simpa using hT t ht⟩
  obtain ⟨C₀, h1, h2, h3, h4⟩ : ∃ C₀ : ℝ, 8 ≤ C₀ ∧ T ≤ C₀ ∧ C₂ ≤ C₀ ∧ 8 * C₃ ≤ C₀ :=
    ⟨max 8 (max T (max C₂ (8 * C₃))), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨C₀, max u₀ u₁, by linarith, lt_max_of_lt_left hu₀, ?_⟩
  intro lam u n _ hr hn p hp
  have : IsProbabilityMeasure (noiseLaw n) := by unfold noiseLaw; infer_instance
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := hs lam u n (correct_range hr (le_max_left _ _))
  obtain ⟨w1, -, -⟩ := hw lam u n (correct_range hr (le_max_right _ _)) hn
  obtain ⟨k, hk⟩ : ∃ k, k = tubeFreq lam n u := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = tubeMu n lam u := ⟨_, rfl⟩
  rw [← hk] at s1 s3 s4 s5
  rw [← hμ] at s4 s5
  have hk8 : 8 ≤ k := (le_max_left _ _).trans s1
  have hk0 : 0 < k := by linarith
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  let E₁ : Set (Site n → ℝ) := {V | C₀ < tubeB V}
  let E₂ : Set (Site n → ℝ) := {V | C₀ ^ 2 * ∑ y, tubeWeight lam n y ^ 2 <
    (∑ y, tubeWeight lam n y * V y) ^ 2}
  let E₃ : Set (Site n → ℝ) := {V | C₂ * (Real.log k / Real.sqrt k) <
    tubeNorm (tubeX (tubeSize A k) k μ V)}
  let E₄ : Set (Site n → ℝ) := {V | ENNReal.ofReal C₀ ≤
    ENNReal.ofReal (tubeFluct (tubeSize A k) k μ V (tubeHat p))}
  have p1 : noiseLaw n E₁ ≤ ENNReal.ofReal (1 / 8) :=
    (hB n C₀).trans (ENNReal.ofReal_le_ofReal (hT C₀ h2))
  have p2 : noiseLaw n E₂ ≤ ENNReal.ofReal (1 / 8) :=
    correct_linear_tail _ (Finset.sum_pos (fun y _ => by have := (w1 y).1; positivity)
      Finset.univ_nonempty) h1
  have p3 : noiseLaw n E₃ ≤ ENNReal.ofReal (1 / 8) :=
    (hM n k μ (((le_max_left _ _).trans (le_max_right _ _)).trans s1) s3 (by linarith) s5).trans
      (ENNReal.ofReal_le_ofReal (by rw [one_div]; gcongr))
  have p4 : noiseLaw n E₄ ≤ ENNReal.ofReal (1 / 8) := by
    have h := hF n k μ (((le_max_right _ _).trans (le_max_right _ _)).trans s1) s3 (by linarith) s5
      (tubeHat p)
    rw [(tubeHat_inv p).2.2, hp, mul_one] at h
    have hC₀ : 0 < C₀ := by linarith
    have hmk := mul_meas_ge_le_lintegral₀ (μ := noiseLaw n) (f := fun V : Site n → ℝ =>
      ENNReal.ofReal (tubeFluct (tubeSize A k) k μ V (tubeHat p))) (by
        refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
        unfold tubeFluct
        exact Finset.measurable_sum _ fun q _ =>
          (((correct_image_continuous _ _ q).norm.pow 2).measurable).mul_const _)
      (ENNReal.ofReal C₀)
    have h5 := hmk.trans h
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (by left; exact (ENNReal.ofReal_pos.2 hC₀).ne')
      (by left; exact ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos hC₀] at h5
    refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hC₀]; linarith
  have hcov : (Set.univ : Set (Site n → ℝ)) ⊆
      {V | TubeGood A C₀ lam u p V} ∪ (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) := by
    intro V _
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨g, g1, g2, g3, g4⟩ := hcon
    have g3' : tubeNorm (tubeX (tubeSize A k) k μ V) ≤ C₂ * (Real.log k / Real.sqrt k) :=
      not_lt.1 g3
    have h7 : 0 ≤ Real.log k / Real.sqrt k := by positivity
    have gn := g3'.trans (mul_le_mul_of_nonneg_right h3 h7)
    have gf : tubeFluct (tubeSize A k) k μ V (tubeHat p) ≤ C₀ := by
      by_contra hc'
      exact g4 (ENNReal.ofReal_le_ofReal (not_le.1 hc').le)
    rw [hk, hμ] at gn gf
    exact g ⟨not_lt.1 g1, not_lt.1 g2, gn, gf⟩
  have h6 : (1 : ℝ≥0∞) ≤ noiseLaw n {V | TubeGood A C₀ lam u p V} + 1 / 2 := by
    rw [← measure_univ (μ := noiseLaw n)]
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    gcongr
    refine (measure_union_le _ _).trans ((add_le_add p1 ((measure_union_le _ _).trans
      (add_le_add p2 ((measure_union_le _ _).trans (add_le_add p3 p4))))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 8 + (1 / 8 + (1 / 8 + 1 / 8)) : ℝ) = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos two_pos]
    simp
  have h5 : (1 : ℝ≥0∞) - 1 / 2 ≤ noiseLaw n {V | TubeGood A C₀ lam u p V} := tsub_le_iff_right.2 h6
  rwa [one_div, ENNReal.one_sub_inv_two, ← one_div] at h5

/-- The bounds of the correction `q` of §73.3 [tube:level] and of the part `P_* V_N z` in the band
on the good event. -/
theorem tube_correction (A : ℕ) (C₀ : ℝ) : ∃ C u₀ : ℝ, 0 < C ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n → ∀ (p : Site n → ℂ) (V : Site n → ℝ),
      TubeGood A C₀ lam u p V →
        let k := tubeFreq lam n u
        let μ := tubeMu n lam u
        let v := tubeImage (tubeSize A k) V (tubeHat p)
        let q : Site n → ℂ := fun r => if |gridSymbol r - μ| ≤ k then 0 else
          -((lam * n / (gridSymbol r - μ) : ℝ) : ℂ) * v r
        tubeSob 0 (fun r => if |gridSymbol r - μ| ≤ k then v r else 0) ≤ C * Real.sqrt k ∧
          tubeSob 0 q ≤ C * (lam * n / Real.sqrt k) ∧
          ∑ r, tubeWt k μ r * ‖q r‖ ^ 2 ≤ (C * (lam * n)) ^ 2 * Real.log k ∧
          tubeSob 1 q ≤ C * (lam * n * Real.sqrt k) := by
  refine ⟨max C₀ 1, 4, lt_of_lt_of_le one_pos (le_max_right _ _), by norm_num,
    fun lam u n _ hR p V hG => ?_⟩
  intro k μ v q
  obtain ⟨C, hCdef⟩ : ∃ C, C = max C₀ 1 := ⟨_, rfl⟩
  rw [← hCdef]
  have hC1 : 1 ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  have hCC : C₀ ≤ C ^ 2 :=
    ((le_max_left C₀ 1).trans_eq hCdef.symm).trans (le_self_pow₀ hC1 two_ne_zero)
  have hb1 : 1 ≤ lam * n := hR.b_ge
  have hb0 : 0 ≤ lam * n := by linarith
  have hk2 : 2 ≤ k := by
    have h1 : Real.sqrt 4 ≤ Real.sqrt u := Real.sqrt_le_sqrt hR.u_ge
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 := mul_le_mul hb1 (h2 ▸ h1) (by norm_num) hb0
    rw [one_mul] at h3
    exact h3
  have hk0 : 0 < k := by linarith
  have hL : 0 < Real.log k := Real.log_pos (by linarith)
  obtain ⟨w, hwdef⟩ : ∃ w : Site n → ℝ, w = fun r => if |gridSymbol r - μ| ≤ k then k⁻¹ else
      (k + tubeWt k μ r / Real.log k + (1 + gridSymbol r) / k) / (gridSymbol r - μ) ^ 2 :=
    ⟨_, rfl⟩
  have hw0 : ∀ r, 0 ≤ w r := fun r => by rw [hwdef]; exact correct_weight_nonneg hk2 r
  have hfl : ∑ r, ‖v r‖ ^ 2 * w r ≤ C₀ := by
    have e : tubeFluct (tubeSize A k) k μ V (tubeHat p) = ∑ r, ‖v r‖ ^ 2 * w r := by
      simp only [tubeFluct, hwdef, v]
    exact e ▸ hG.fluct
  have hsum : ∀ (F : Site n → ℝ) (M : ℝ), 0 ≤ M → (∀ r, F r ≤ M * (‖v r‖ ^ 2 * w r)) →
      ∑ r, F r ≤ M * C ^ 2 := by
    intro F M hM h
    refine (Finset.sum_le_sum fun r _ => h r).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hfl.trans hCC) hM
  have hsob : ∀ (t : ℝ) (f : Site n → ℂ) (R : ℝ), 0 ≤ R →
      ∑ r, (1 + freqSq r) ^ t * ‖f r‖ ^ 2 ≤ R ^ 2 → tubeSob t f ≤ R := by
    intro t f R hR0 h
    rw [tubeSob]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hR0)
  have hoff : ∀ r, ¬ |gridSymbol r - μ| ≤ k →
      0 < (gridSymbol r - μ) ^ 2 ∧
        w r = (k + tubeWt k μ r / Real.log k + (1 + gridSymbol r) / k) / (gridSymbol r - μ) ^ 2 ∧
        ‖q r‖ ^ 2 = (lam * n) ^ 2 * ‖v r‖ ^ 2 / (gridSymbol r - μ) ^ 2 := by
    intro r hr
    have hne : gridSymbol r - μ ≠ 0 := fun h => hr (by rw [h, abs_zero]; exact hk0.le)
    refine ⟨by positivity, by rw [hwdef]; exact ite_eq_right hr, ?_⟩
    have e : q r = -((lam * n / (gridSymbol r - μ) : ℝ) : ℂ) * v r := ite_eq_right hr
    rw [e, norm_mul, norm_neg, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
    ring
  have hqon : ∀ r, |gridSymbol r - μ| ≤ k → ‖q r‖ ^ 2 = 0 := by
    intro r hr
    have e : q r = 0 := ite_eq_left hr
    rw [e, norm_zero, zero_pow two_ne_zero]
  have hWt : ∀ r : Site n, 0 ≤ tubeWt k μ r := fun r => by unfold tubeWt; positivity
  have hrhs : ∀ (M : ℝ), 0 ≤ M → ∀ r, 0 ≤ M * (‖v r‖ ^ 2 * w r) := fun M hM r =>
    mul_nonneg hM (mul_nonneg (sq_nonneg _) (hw0 r))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hsob 0 _ _ (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hk0.le, mul_comm]
    refine hsum _ k hk0.le fun r => ?_
    rw [Real.rpow_zero, one_mul]
    split_ifs with hr
    · have e : w r = k⁻¹ := by rw [hwdef]; exact ite_eq_left hr
      rw [e]
      exact le_of_eq (by field_simp)
    · rw [norm_zero, zero_pow two_ne_zero]
      exact hrhs k hk0.le r
  · refine hsob 0 _ _ (by positivity) ?_
    have e : (C * (lam * n / Real.sqrt k)) ^ 2 = (lam * n) ^ 2 / k * C ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hk0.le, mul_comm]
    rw [e]
    refine hsum _ _ (by positivity) fun r => ?_
    rw [Real.rpow_zero, one_mul]
    by_cases hr : |gridSymbol r - μ| ≤ k
    · rw [hqon r hr]
      exact hrhs _ (by positivity) r
    obtain ⟨hd, hwr, hqr⟩ := hoff r hr
    have h1 : k / (gridSymbol r - μ) ^ 2 ≤ w r := by
      rw [hwr]
      refine div_le_div_of_nonneg_right ?_ hd.le
      have h2 : 0 ≤ tubeWt k μ r / Real.log k := div_nonneg (hWt r) hL.le
      have h3 : 0 ≤ (1 + gridSymbol r) / k :=
        div_nonneg (by linarith [correct_symbol_nonneg r]) hk0.le
      linarith
    calc ‖q r‖ ^ 2 = (lam * n) ^ 2 / k * (‖v r‖ ^ 2 * (k / (gridSymbol r - μ) ^ 2)) := by
          rw [hqr]; field_simp
      _ ≤ _ := by gcongr
  · have e : (C * (lam * n)) ^ 2 * Real.log k = (lam * n) ^ 2 * Real.log k * C ^ 2 := by ring
    rw [e]
    refine hsum _ _ (by positivity) fun r => ?_
    by_cases hr : |gridSymbol r - μ| ≤ k
    · rw [hqon r hr, mul_zero]
      exact hrhs _ (by positivity) r
    obtain ⟨hd, hwr, hqr⟩ := hoff r hr
    have h1 : tubeWt k μ r / Real.log k / (gridSymbol r - μ) ^ 2 ≤ w r := by
      rw [hwr]
      refine div_le_div_of_nonneg_right ?_ hd.le
      have h3 : 0 ≤ (1 + gridSymbol r) / k :=
        div_nonneg (by linarith [correct_symbol_nonneg r]) hk0.le
      linarith
    calc tubeWt k μ r * ‖q r‖ ^ 2
        = (lam * n) ^ 2 * Real.log k *
            (‖v r‖ ^ 2 * (tubeWt k μ r / Real.log k / (gridSymbol r - μ) ^ 2)) := by
          rw [hqr]; field_simp
      _ ≤ _ := by gcongr
  · refine hsob 1 _ _ (by positivity) ?_
    have e : (C * (lam * n * Real.sqrt k)) ^ 2 = (lam * n) ^ 2 * k * C ^ 2 := by
      rw [mul_pow, mul_pow (lam * n), Real.sq_sqrt hk0.le, mul_comm]
    rw [e]
    refine hsum _ _ (by positivity) fun r => ?_
    rw [Real.rpow_one]
    by_cases hr : |gridSymbol r - μ| ≤ k
    · rw [hqon r hr, mul_zero]
      exact hrhs _ (by positivity) r
    obtain ⟨hd, hwr, hqr⟩ := hoff r hr
    have hfa : 1 + freqSq r ≤ 1 + gridSymbol r := by
      have h0 : 0 ≤ freqSq r := by unfold freqSq; positivity
      linarith [(gridSymbol_bounds r).1]
    have h1 : (1 + gridSymbol r) / k / (gridSymbol r - μ) ^ 2 ≤ w r := by
      rw [hwr]
      refine div_le_div_of_nonneg_right ?_ hd.le
      have h2 : 0 ≤ tubeWt k μ r / Real.log k := div_nonneg (hWt r) hL.le
      linarith
    calc (1 + freqSq r) * ‖q r‖ ^ 2 ≤ (1 + gridSymbol r) * ‖q r‖ ^ 2 := by gcongr
      _ = (lam * n) ^ 2 * k *
            (‖v r‖ ^ 2 * ((1 + gridSymbol r) / k / (gridSymbol r - μ) ^ 2)) := by
          rw [hqr]; field_simp
      _ ≤ _ := by gcongr

end AndersonEdge
