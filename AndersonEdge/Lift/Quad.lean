module

public import AndersonEdge.Restart.FormSum

/-!
# The quadratic term of the shifted potential

§23.2 [sub:warm-lift-2], the repeated-site term: the maximum of the sums `w_Q`, the quadratic
Gaussian form, sampling at exact squares, and (23.9) [eq:G48].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Spatial
open AndersonEdge.Annular AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

/-! ### The Laplace transform of a quadratic form -/

/-- `−log(1 − t) ≤ t + t²` for `|t| ≤ 1/2`, for the Laplace transform before (23.9) [eq:G48]. -/
private lemma quad_log_le {t : ℝ} (ht : |t| ≤ 1 / 2) : -Real.log (1 - t) ≤ t + t ^ 2 := by
  have h1 : |t| < 1 := lt_of_le_of_lt ht (by norm_num)
  have H := Real.abs_log_sub_add_sum_range_le h1 4
  have h2 : |t| ^ (4 + 1) / (1 - |t|) ≤ t ^ 2 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h3 : |t| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ht 3
    have h4 : |t| ^ (4 + 1) = t ^ 2 * |t| ^ 3 := by
      rw [← sq_abs t]
      ring
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    have h6 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - |t| by linarith)
      (show 0 ≤ t ^ 2 / 4 by positivity)
    rw [h4]
    linarith
  have h7 := (neg_le_abs _).trans (H.trans h2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h7
  norm_num at h7
  obtain ⟨ha, hb⟩ := abs_le.1 ht
  have h8 := mul_nonneg (sq_nonneg t) (show 0 ≤ 1 / 2 - t by linarith)
  have h9 := mul_nonneg (mul_nonneg (sq_nonneg t) (show 0 ≤ 1 / 2 - t by linarith))
    (show 0 ≤ 1 / 2 + t by linarith)
  nlinarith

/-- `E e^{s(g² − 1)} = e^{−s}(1 − 2s)^{−1/2} ≤ e^{2s²}` for `|s| ≤ 1/4` and a standard Gaussian
`g`, before (23.9) [eq:G48]. -/
private lemma quad_gauss_exp {s : ℝ} (hs : |s| ≤ 1 / 4) :
    Integrable (fun t : ℝ => Real.exp (s * (t ^ 2 - 1))) (gaussianReal 0 1) ∧
      ∫ t : ℝ, Real.exp (s * (t ^ 2 - 1)) ∂gaussianReal 0 1 ≤ Real.exp (2 * s ^ 2) := by
  have hs1 := (abs_le.1 hs).2
  have hb : 0 < 1 / 2 - s := by linarith
  have h2s : 0 < 1 - 2 * s := by linarith
  have e : ∀ t : ℝ, gaussianPDFReal 0 1 t * Real.exp (s * (t ^ 2 - 1)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s) * Real.exp (-(1 / 2 - s) * t ^ 2) := fun t => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring_nf
  have hint : Integrable (fun t : ℝ => Real.exp (s * (t ^ 2 - 1))) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine ((integrable_exp_neg_mul_sq hb).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s))).congr (ae_of_all _ fun t => ?_)
    simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t), smul_eq_mul]
    exact (e t).symm
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, e]
  rw [integral_const_mul, integral_gaussian]
  have e2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 2 - s)) =
      Real.sqrt ((1 - 2 * s)⁻¹) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    have hpi := Real.pi_ne_zero
    have h3 : (1 : ℝ) / 2 - s ≠ 0 := hb.ne'
    have h4 : (1 : ℝ) - 2 * s ≠ 0 := h2s.ne'
    field_simp
  have h5 : Real.sqrt ((1 - 2 * s)⁻¹) ≤ Real.exp (s + 2 * s ^ 2) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    have h6 := quad_log_le (t := 2 * s) (by
      rw [abs_mul, abs_two]
      linarith)
    have h7 : (1 - 2 * s)⁻¹ = Real.exp (-Real.log (1 - 2 * s)) := by
      rw [Real.exp_neg, Real.exp_log h2s]
    rw [h7, sq, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s) * Real.sqrt (Real.pi / (1 / 2 - s))
      = Real.exp (-s) * Real.sqrt ((1 - 2 * s)⁻¹) := by
        rw [← e2]
        ring
    _ ≤ Real.exp (-s) * Real.exp (s + 2 * s ^ 2) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = Real.exp (2 * s ^ 2) := by
        rw [← Real.exp_add]
        ring_nf

/-- The Laplace transform before (23.9) [eq:G48]: for `|z|·|α_j| ≤ 1/4` the real combination
`∑α_j(g_j² − 1)` of independent standard Gaussians has exponential moment at most
`exp(2z²∑α_j²)`; the integrand is integrable in this range. -/
theorem quad_laplace {ι : Type*} [Fintype ι] {α : ι → ℝ} {z : ℝ} (hz : ∀ j, |z| * |α j| ≤ 1 / 4) :
    Integrable (fun g : ι → ℝ => Real.exp (z * ∑ j, α j * (g j ^ 2 - 1)))
        (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ g : ι → ℝ, Real.exp (z * ∑ j, α j * (g j ^ 2 - 1))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ Real.exp (2 * z ^ 2 * ∑ j, α j ^ 2) := by
  have hα : ∀ j, |z * α j| ≤ 1 / 4 := fun j => by
    rw [abs_mul]
    exact hz j
  have e : (fun g : ι → ℝ => Real.exp (z * ∑ j, α j * (g j ^ 2 - 1))) =
      fun g : ι → ℝ => ∏ j, Real.exp (z * α j * (g j ^ 2 - 1)) := by
    funext g
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_assoc]
  rw [e]
  refine ⟨Integrable.fintype_prod (f := fun j t => Real.exp (z * α j * (t ^ 2 - 1)))
    fun j => (quad_gauss_exp (hα j)).1, ?_⟩
  rw [integral_fintype_prod_eq_prod (fun j t => Real.exp (z * α j * (t ^ 2 - 1)))]
  refine (Finset.prod_le_prod₀ (fun j _ => integral_nonneg fun t => (Real.exp_pos _).le)
    fun j _ => (quad_gauss_exp (hα j)).2).trans_eq ?_
  rw [← Real.exp_sum, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

/-! ### The maximum -/

/-- The two-sided tail of a centered Gaussian of variance `σ`: `P(|t| > a) ≤ 2e^{−B}` if
`2σB ≤ a²`, for the maximum bound of §23.2 [sub:warm-lift-2]. -/
private lemma quad_gauss_tail {σ : NNReal} {a B : ℝ} (ha : 0 < a)
    (hB : (σ : ℝ) * (2 * B) ≤ a ^ 2) :
    gaussianReal 0 σ {t : ℝ | a < |t|} ≤ ENNReal.ofReal (2 * Real.exp (-B)) := by
  rcases eq_or_ne σ 0 with h0 | h0
  · have : gaussianReal 0 σ {t : ℝ | a < |t|} = 0 := by
      rw [h0, gaussianReal_zero_var, Measure.dirac_apply' _
        (measurableSet_lt measurable_const continuous_abs.measurable),
        Set.indicator_of_notMem]
      simp [ha.le]
    rw [this]
    exact zero_le
  have hσ : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
  have hBa : B ≤ a ^ 2 / (2 * σ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  set s : ℝ := a / σ with hs
  have hs0 : 0 ≤ s := by positivity
  have hexp : ∀ r : ℝ, r = -(a ^ 2 / (2 * σ)) → Real.exp r ≤ Real.exp (-B) := fun r hr =>
    Real.exp_le_exp.2 (by rw [hr]; linarith)
  have h1 : (gaussianReal 0 σ).real {t : ℝ | a ≤ id t} ≤ Real.exp (-B) := by
    refine (measure_ge_le_exp_mul_mgf (X := id) a hs0
      (integrable_exp_mul_gaussianReal s)).trans ?_
    rw [mgf_id_gaussianReal]
    simp only
    rw [← Real.exp_add]
    refine hexp _ ?_
    rw [hs]
    field_simp
    ring
  have h2 : (gaussianReal 0 σ).real {t : ℝ | id t ≤ -a} ≤ Real.exp (-B) := by
    refine (measure_le_le_exp_mul_mgf (X := id) (-a) (neg_nonpos.2 hs0)
      (integrable_exp_mul_gaussianReal (-s))).trans ?_
    rw [mgf_id_gaussianReal]
    simp only
    rw [← Real.exp_add]
    refine hexp _ ?_
    rw [hs]
    field_simp
    ring
  have hsub : {t : ℝ | a < |t|} ⊆ {t | a ≤ id t} ∪ {t | id t ≤ -a} := fun t ht => by
    rcases lt_abs.1 (show a < |t| from ht) with h | h
    · exact Or.inl h.le
    · exact Or.inr (show t ≤ -a by linarith)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h1
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h2

/-- The maximum bound of §23.2 [sub:warm-lift-2]: `max_Q|w_Q| ≤ u²δ` outside probability
`e^{−C₁u²}`, for the grouped field of variance `n²v` at the representatives, `v ≤ 2h²/u`. -/
theorem quad_max (Cl C₁ : ℝ) (hCl : 0 < Cl) (hC₁ : 0 < C₁) : ∃ u₀ : ℝ, ∀ (l : ℕ) [NeZero l]
    (u h n v : ℝ) (o : Site l → Site l), u₀ ≤ u → Real.log l ≤ Cl * u → 0 < h → 0 < n → 0 ≤ v →
    v ≤ 2 * h ^ 2 / u →
      fieldLaw (groupVar o n v) {w | ∃ x, u ^ 2 * (h * n) < |w x|} ≤
        ENNReal.ofReal (Real.exp (-(C₁ * u ^ 2))) := by
  refine ⟨max 1 (4 * (C₁ + 2 * Cl + 1)), fun l _ u h n v o hu hlog hh hn hv hvu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 4 * (C₁ + 2 * Cl + 1) ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have ha : 0 < u ^ 2 * (h * n) := by positivity
  have hsite : ∀ x : Site l, fieldLaw (groupVar o n v) {w | u ^ 2 * (h * n) < |w x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 5 / 4))) := fun x => by
    have hmp := measurePreserving_eval
      (fun y : Site l => gaussianReal 0 (groupVar o n v y).toNNReal) x
    have hset : MeasurableSet {t : ℝ | u ^ 2 * (h * n) < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    refine (le_of_eq (hmp.measure_preimage hset.nullMeasurableSet)).trans
      (quad_gauss_tail ha ?_)
    have hσ0 : 0 ≤ groupVar o n v x := by
      unfold groupVar
      split_ifs
      exacts [mul_nonneg (sq_nonneg _) hv, le_rfl]
    have hσ : groupVar o n v x ≤ n ^ 2 * (2 * h ^ 2 / u) := by
      unfold groupVar
      split_ifs
      exacts [mul_le_mul_of_nonneg_left hvu (sq_nonneg _), by positivity]
    rw [Real.coe_toNNReal _ hσ0]
    refine (mul_le_mul_of_nonneg_right hσ (by positivity)).trans_eq ?_
    field_simp
    ring
  have e : {w : Site l → ℝ | ∃ x, u ^ 2 * (h * n) < |w x|} =
      ⋃ x, {w : Site l → ℝ | u ^ 2 * (h * n) < |w x|} := by
    ext w
    simp
  rw [e]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun x _ => hsite x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : (l : ℝ) ≤ Real.exp (Cl * u) := (Real.log_le_iff_le_exp hl).1 hlog
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h35 : u ^ 3 ≤ u ^ 5 := pow_le_pow_right₀ hu1 (by norm_num)
  have h3 : 4 * (C₁ + 2 * Cl + 1) * u ^ 2 ≤ u ^ 3 :=
    (mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)).trans_eq (by ring)
  have h4 : u ≤ u ^ 2 := le_self_pow₀ hu1 two_ne_zero
  have h5 := mul_le_mul_of_nonneg_left h4 hCl.le
  have h6 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  calc ((l * l : ℕ) : ℝ) * (2 * Real.exp (-(u ^ 5 / 4)))
      ≤ Real.exp (Cl * u) * Real.exp (Cl * u) * (Real.exp 1 * Real.exp (-(u ^ 5 / 4))) := by
        rw [Nat.cast_mul]
        exact mul_le_mul (mul_le_mul hle hle hl.le (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity) (by positivity)
    _ = Real.exp (Cl * u + Cl * u + (1 + -(u ^ 5 / 4))) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (-(C₁ * u ^ 2)) := Real.exp_le_exp.2 (by nlinarith)

/-! ### The tail of a quadratic chaos -/

/-- The moment of order `q ≥ 2` of the square of `∑a_i(g_i² − 1)`, from the Laplace transform before
(23.9) [eq:G48]. -/
private lemma quad_sq_moment {ι : Type*} [Fintype ι] (a : ι → ℝ) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun g : ι → ℝ => (∑ i, a i * (g i ^ 2 - 1)) ^ 2) (ENNReal.ofReal (q / 2))
      (Anderson2D.Grid.stdGauss ι) ≤ ENNReal.ofReal (64 * q ^ 2 * ∑ i, a i ^ 2) := by
  set Y : (ι → ℝ) → ℝ := fun g => ∑ i, a i * (g i ^ 2 - 1) with hY
  set s : ℝ := Real.sqrt (∑ i, a i ^ 2) with hs
  have hq0 : 0 < q := by linarith
  have hs2 : s ^ 2 = ∑ i, a i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hm : Measurable Y := by
    rw [hY]
    fun_prop
  have hint : ∫⁻ g, ‖Y g‖ₑ ^ q ∂Anderson2D.Grid.stdGauss ι ≤
      ENNReal.ofReal (8 * q * s) ^ q := by
    rcases hs0.eq_or_lt with h0 | h0
    · have ha : ∀ i, a i = 0 := fun i => by
        have h1 : ∑ i, a i ^ 2 = 0 := by rw [← hs2, ← h0, zero_pow two_ne_zero]
        exact (pow_eq_zero_iff two_ne_zero).1
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 h1 i (Finset.mem_univ i))
      have hY0 : ∀ g, Y g = 0 := fun g => by simp [hY, ha]
      simp [hY0, ENNReal.zero_rpow_of_pos hq0]
    have hz : ∀ z : ℝ, |z| = (4 * s)⁻¹ →
        Integrable (fun g => Real.exp (z * Y g)) (Anderson2D.Grid.stdGauss ι) ∧
          ∫ g, Real.exp (z * Y g) ∂Anderson2D.Grid.stdGauss ι ≤ 2 := fun z hz => by
      have hai : ∀ i, |a i| ≤ s := fun i => by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => a i ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i))
      have H := quad_laplace (α := a) (z := z) fun i => by
        rw [hz]
        refine (mul_le_mul_of_nonneg_left (hai i) (by positivity)).trans_eq ?_
        field_simp
      refine ⟨H.1, H.2.trans ?_⟩
      have e : 2 * z ^ 2 * ∑ i, a i ^ 2 = 1 / 8 := by
        rw [← sq_abs z, hz, ← hs2]
        field_simp
        ring
      rw [e]
      refine (Real.exp_le_exp.2 (show (1 : ℝ) / 8 ≤ Real.log 2 by
        linarith [Real.log_two_gt_d9])).trans_eq (Real.exp_log two_pos)
    have h4s : (0 : ℝ) ≤ (4 * s)⁻¹ := by positivity
    obtain ⟨hi1, hb1⟩ := hz (4 * s)⁻¹ (abs_of_nonneg h4s)
    obtain ⟨hi2, hb2⟩ := hz (-(4 * s)⁻¹) (by rw [abs_neg, abs_of_nonneg h4s])
    have hpt : ∀ g, ‖Y g‖ₑ ^ q ≤ ENNReal.ofReal ((4 * s * q) ^ q) *
        (ENNReal.ofReal (Real.exp ((4 * s)⁻¹ * Y g)) +
          ENNReal.ofReal (Real.exp (-(4 * s)⁻¹ * Y g))) := fun g => by
      set t : ℝ := |Y g| / (4 * s) with ht
      have ht0 : 0 ≤ t := by positivity
      have h1 : t ≤ q * Real.exp (t / q) := by
        have h2 := Real.add_one_le_exp (t / q)
        have h3 := mul_le_mul_of_nonneg_left (show t / q ≤ Real.exp (t / q) by linarith) hq0.le
        rwa [mul_div_cancel₀ _ hq0.ne'] at h3
      have h4 : t ^ q ≤ q ^ q * Real.exp t := by
        refine (Real.rpow_le_rpow ht0 h1 hq0.le).trans_eq ?_
        rw [Real.mul_rpow hq0.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hq0.ne']
      have h5 : |Y g| = 4 * s * t := by
        rw [ht]
        field_simp
      have h6 : Real.exp t ≤ Real.exp ((4 * s)⁻¹ * Y g) + Real.exp (-(4 * s)⁻¹ * Y g) := by
        rcases abs_cases (Y g) with ⟨h7, _⟩ | ⟨h7, _⟩
        · have e : t = (4 * s)⁻¹ * Y g := by rw [ht, h7, div_eq_inv_mul]
          rw [e]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · have e : t = -(4 * s)⁻¹ * Y g := by
            rw [ht, h7, div_eq_inv_mul, mul_neg, neg_mul]
          rw [e]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      have h8 : |Y g| ^ q ≤ (4 * s * q) ^ q *
          (Real.exp ((4 * s)⁻¹ * Y g) + Real.exp (-(4 * s)⁻¹ * Y g)) := by
        rw [h5, Real.mul_rpow (by positivity) ht0, Real.mul_rpow (by positivity) hq0.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h6
          (by positivity))) (by positivity)
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h8
    have hl : ∀ z : ℝ, Integrable (fun g => Real.exp (z * Y g)) (Anderson2D.Grid.stdGauss ι) →
        ∫ g, Real.exp (z * Y g) ∂Anderson2D.Grid.stdGauss ι ≤ 2 →
        ∫⁻ g, ENNReal.ofReal (Real.exp (z * Y g)) ∂Anderson2D.Grid.stdGauss ι ≤ 2 := by
      intro z hi hb
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal hb
    have hm1 : Measurable fun g => ENNReal.ofReal (Real.exp ((4 * s)⁻¹ * Y g)) := by fun_prop
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
    refine (mul_le_mul_right (add_le_add (hl _ hi1 hb1) (hl _ hi2 hb2)) _).trans ?_
    have h4 : (2 : ℝ) + 2 ≤ (2 : ℝ) ^ q := by
      have h := Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ)) hq
      rw [Real.rpow_two] at h
      linarith
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_add zero_le_two zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [← Real.mul_rpow (by positivity) zero_le_two]
    ring_nf
  have hY2 : eLpNorm Y (ENNReal.ofReal q) (Anderson2D.Grid.stdGauss ι) ≤
      ENNReal.ofReal (8 * q * s) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have e : (fun g : ι → ℝ => (∑ i, a i * (g i ^ 2 - 1)) ^ 2) = fun g => ‖Y g‖ ^ (2 : ℝ) := by
    funext g
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have ep : ENNReal.ofReal (q / 2) * ENNReal.ofReal 2 = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by linarith), div_mul_cancel₀ q two_ne_zero]
  rw [e, eLpNorm_norm_rpow _ hm.aestronglyMeasurable two_pos, ep]
  refine (ENNReal.rpow_le_rpow hY2 (by norm_num)).trans_eq ?_
  have e2 : (8 * q * s) ^ 2 = 64 * q ^ 2 * ∑ i, a i ^ 2 := by
    rw [← hs2]
    ring
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, e2]

/-- The tail of `Σ_p |Σ_i z_{pi}(g_i² − 1)|²` beyond `t ≥ 64e²q² Σ|z_{pi}|²`, by Minkowski in
`L^{q/2}` and Markov; the Hilbert–Schmidt step before (23.9) [eq:G48]. -/
private lemma quad_tail {ι P : Type*} [Fintype ι] [Fintype P] (z : P → ι → ℂ) {q t : ℝ}
    (hq : 2 ≤ q) (ht : 0 < t)
    (hσ : 64 * Real.exp 1 ^ 2 * q ^ 2 * (∑ p, ∑ i, ‖z p i‖ ^ 2) ≤ t) :
    Anderson2D.Grid.stdGauss ι {g | t < ∑ p, ‖∑ i, z p i * ((g i ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  set μ := Anderson2D.Grid.stdGauss ι with hμ
  set X : (ι → ℝ) → ℝ := fun g => ∑ p, ‖∑ i, z p i * ((g i ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2 with hX
  have hX0 : ∀ g, 0 ≤ X g := fun g => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal (q / 2) := ENNReal.one_le_ofReal.2 (by linarith)
  have hp0 : ENNReal.ofReal (q / 2) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hsplit : ∀ (p : P) (g : ι → ℝ), ‖∑ i, z p i * ((g i ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2 =
      (∑ i, (z p i).re * (g i ^ 2 - 1)) ^ 2 + (∑ i, (z p i).im * (g i ^ 2 - 1)) ^ 2 :=
    fun p g => by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
      simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal, sq]
  have hnorm : ∀ (p : P), (∑ i, ‖z p i‖ ^ 2) =
      (∑ i, (z p i).re ^ 2) + ∑ i, (z p i).im ^ 2 := fun p => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hq0 : 0 ≤ 64 * q ^ 2 := by positivity
  have hterm : ∀ p : P, eLpNorm (fun g : ι → ℝ => ‖∑ i, z p i * ((g i ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2)
      (ENNReal.ofReal (q / 2)) μ ≤ ENNReal.ofReal (64 * q ^ 2 * ∑ i, ‖z p i‖ ^ 2) := fun p => by
    have e : (fun g : ι → ℝ => ‖∑ i, z p i * ((g i ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2) =
        (fun g : ι → ℝ => (∑ i, (z p i).re * (g i ^ 2 - 1)) ^ 2) +
          fun g : ι → ℝ => (∑ i, (z p i).im * (g i ^ 2 - 1)) ^ 2 := funext fun g => hsplit p g
    rw [e]
    refine (eLpNorm_add_le hp1).trans ?_
    refine (add_le_add (quad_sq_moment _ hq) (quad_sq_moment _ hq)).trans_eq ?_
    have h1 : 0 ≤ ∑ i, (z p i).re ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, (z p i).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [← ENNReal.ofReal_add (mul_nonneg hq0 h1) (mul_nonneg hq0 h2), ← mul_add, hnorm p]
  have hsum : eLpNorm X (ENNReal.ofReal (q / 2)) μ ≤
      ENNReal.ofReal (64 * q ^ 2 * ∑ p, ∑ i, ‖z p i‖ ^ 2) := by
    have e : X = ∑ p, fun g : ι → ℝ => ‖∑ i, z p i * ((g i ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2 := by
      funext g
      rw [Finset.sum_apply]
    rw [e, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg hq0 (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun p _ => hterm p)
  have hM := mul_meas_ge_le_pow_eLpNorm' μ (p := ENNReal.ofReal (q / 2)) hp0
    ENNReal.ofReal_ne_top (f := X) (ENNReal.ofReal t)
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q / 2)] at hM
  have hsub : {g | t < X g} ⊆ {g | ENNReal.ofReal t ≤ ‖X g‖ₑ} := fun g hg => by
    rw [Set.mem_ofPred_eq, Real.eNorm_of_nonneg (hX0 g)]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hg)
  have hlevel : 64 * q ^ 2 * (∑ p, ∑ i, ‖z p i‖ ^ 2) ≤ t * Real.exp (-2) := by
    have h2 : Real.exp 1 ^ 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    have h3 := mul_le_mul_of_nonneg_right hσ (Real.exp_pos (-2)).le
    refine le_of_eq_of_le ?_ h3
    linear_combination (-(64 * q ^ 2 * ∑ p, ∑ i, ‖z p i‖ ^ 2)) * h2
  have hpow : ENNReal.ofReal (t * Real.exp (-2)) ^ (q / 2) =
      ENNReal.ofReal t ^ (q / 2) * ENNReal.ofReal (Real.exp (-q)) := by
    rw [ENNReal.ofReal_mul ht.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos (-2)), ← Real.exp_mul]
    ring_nf
  have hchain : ENNReal.ofReal t ^ (q / 2) * μ {g | t < X g} ≤
      ENNReal.ofReal t ^ (q / 2) * ENNReal.ofReal (Real.exp (-q)) := by
    refine (mul_le_mul_right (measure_mono hsub) _).trans (hM.trans ?_)
    rw [← hpow]
    exact ENNReal.rpow_le_rpow (hsum.trans (ENNReal.ofReal_le_ofReal hlevel)) (by linarith)
  have h0 : ENNReal.ofReal t ^ (q / 2) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne'
  have htop : ENNReal.ofReal t ^ (q / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_right h0 htop).1 hchain

/-! ### The matrix of a potential on a box -/

/-- The periodic weight is positive, §22.1 [sub:restart-1]. -/
private lemma quad_weight_pos {l : ℕ} [NeZero l] (R : ℝ) (k : Site l) : 0 < perW R k := by
  have : 0 ≤ gridSymbol k / R ^ 2 := by
    unfold gridSymbol
    positivity
  unfold perW
  linarith

/-- `Σ_k w(k)⁻¹ ≤ Cu(hL)²` for the periodic weight `w`: each point form has norm `O(u)`, the dual
norm of one site in (22.1) [eq:G25]. -/
private lemma quad_sum_inv : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ),
    RestartScale l u h E → ∑ k : Site l, (perW (h * l) k)⁻¹ ≤ C * u * (h * l) ^ 2 := by
  obtain ⟨A, hA, hcw⟩ := countWeight_periodic
  obtain ⟨Cs, hCs, hsum⟩ := sum_inv_le hA
  have h9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  refine ⟨8 * Cs * (1 + 2 * Real.log 9), by positivity, fun l _ u h E hs => ?_⟩
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hR : 1 ≤ h * l := by linarith [hs.side]
  have h2 : (0 : ℝ) < h ^ 2 := by positivity
  have h21 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
  have ht : (1 : ℝ) ≤ 9 / h ^ 2 := by
    rw [le_div_iff₀ h2]
    linarith
  have hw : ∀ k : Site l, perW (h * l) k ≤ 9 / h ^ 2 := fun k => by
    have hg : gridSymbol k ≤ 8 * (l : ℝ) ^ 2 := by
      unfold gridSymbol
      have h1 := Real.sin_sq_le_one (Real.pi * k.1.val / l)
      have h2 := Real.sin_sq_le_one (Real.pi * k.2.val / l)
      nlinarith [sq_nonneg (l : ℝ)]
    have h3 : gridSymbol k / (h * l) ^ 2 ≤ 8 / h ^ 2 := by
      have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
      rw [div_le_div_iff₀ (by positivity) h2]
      calc gridSymbol k * h ^ 2 ≤ 8 * (l : ℝ) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hg h2.le
        _ = 8 * (h * l) ^ 2 := by ring
    have h4 : (1 : ℝ) ≤ 1 / h ^ 2 := by
      rw [le_div_iff₀ h2]
      linarith
    have e : (9 : ℝ) / h ^ 2 = 1 / h ^ 2 + 8 / h ^ 2 := by ring
    unfold perW
    rw [e]
    exact add_le_add h4 h3
  have hS := hsum l (h * l) (perW (h * l)) hR (hcw l (h * l) hR) (9 / h ^ 2) ht
  rw [Finset.filter_true_of_mem fun k _ => hw k] at hS
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have hlt : 1 + Real.log (9 / h ^ 2) ≤ (1 + 2 * Real.log 9) * (8 * u) := by
    have e : Real.log (9 / h ^ 2) = Real.log 9 + 2 * Real.log (1 / h) := by
      rw [Real.log_div (by norm_num) h2.ne', Real.log_pow, one_div, Real.log_inv]
      push_cast
      ring
    have h5 : (1 + 2 * Real.log 9) * (1 + Real.log (1 / h)) ≤ (1 + 2 * Real.log 9) * (8 * u) :=
      mul_le_mul_of_nonneg_left hs.log_le (by linarith)
    have h7 : 1 ≤ Real.log 9 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have h6 : 2 * Real.log (1 / h) ≤ 2 * Real.log 9 * Real.log (1 / h) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog
    rw [e]
    nlinarith
  refine hS.trans ?_
  calc Cs * (h * l) ^ 2 * (1 + Real.log (9 / h ^ 2))
      ≤ Cs * (h * l) ^ 2 * ((1 + 2 * Real.log 9) * (8 * u)) :=
        mul_le_mul_of_nonneg_left hlt (by positivity)
    _ = 8 * Cs * (1 + 2 * Real.log 9) * u * (h * l) ^ 2 := by ring

/-- The squared Hilbert–Schmidt norm of the matrix of a potential `B` is a sum of squares of linear
forms in `B`, for the quadratic term before (23.9) [eq:G48]. -/
private lemma quad_hsSq {l : ℕ} [NeZero l] (w B : Site l → ℝ) :
    hsSq (annMat w B) = ∑ p : Site l × Site l,
      ‖∑ x, ((l : ℂ) ^ 2)⁻¹ * star (Anderson2D.Fourier.phase l (p.1 - p.2) x) /
        ((Real.sqrt (w p.1 * w p.2) : ℝ) : ℂ) * (B x : ℂ)‖ ^ 2 := by
  rw [hsSq]
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have e : annMat w B k j = ∑ x, ((l : ℂ) ^ 2)⁻¹ * star (Anderson2D.Fourier.phase l (k - j) x) /
      ((Real.sqrt (w k * w j) : ℝ) : ℂ) * (B x : ℂ) := by
    simp only [annMat, Matrix.of_apply, gridHat, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]

/-- The squared modulus of one coefficient of the matrix of a potential, before (23.9) [eq:G48]. -/
private lemma quad_coeff_sq {l : ℕ} [NeZero l] {w : Site l → ℝ} (hw : ∀ k, 0 < w k)
    (k j n x : Site l) :
    ‖((l : ℂ) ^ 2)⁻¹ * star (Anderson2D.Fourier.phase l n x) /
        ((Real.sqrt (w k * w j) : ℝ) : ℂ)‖ ^ 2 =
      ((l : ℝ) ^ 4)⁻¹ * ((w k)⁻¹ * (w j)⁻¹) := by
  have hp : ‖Anderson2D.Fourier.phase l n x‖ = 1 := by
    simp [Anderson2D.Fourier.phase, ZMod.stdAddChar_apply]
  have hww : 0 ≤ w k * w j := mul_nonneg (hw _).le (hw _).le
  rw [norm_div, norm_mul, norm_star, hp, mul_one, norm_inv, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hww,
    div_eq_mul_inv, mul_inv, inv_pow, ← pow_mul]

/-- A Hilbert–Schmidt bound of the matrix of `h⁻²1_S Y` bounds the form of `Y` on `S`, before (23.9)
[eq:G48]. -/
private lemma quad_of_hsSq {l : ℕ} [NeZero l] {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (S : Finset (Site l)) (Y : Site l → ℝ)
    (hY : hsSq (annMat (perW (h * l)) fun x => (if x ∈ S then (h ^ 2)⁻¹ else 0) * Y x) ≤ a ^ 2) :
    FormOn h S Y a := by
  intro f g
  have hF := formLe_of_hsSq hh (fun k => quad_weight_pos (h * l) k) ha hY f g
  have e : (h : ℂ) ^ 2 * ∑ x, star (f x) *
      (((if x ∈ S then (h ^ 2)⁻¹ else 0) * Y x : ℝ) : ℂ) * g x =
      ∑ x ∈ S, star (f x) * ((Y x : ℝ) : ℂ) * g x := by
    have hh2 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
    have hS : ∑ x ∈ S, star (f x) * ((Y x : ℝ) : ℂ) * g x =
        ∑ x, if x ∈ S then star (f x) * ((Y x : ℝ) : ℂ) * g x else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.mul_sum, hS]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · push_cast
      field_simp
    · simp
  rw [e, wForm_periodic hh f, wForm_periodic hh g] at hF
  exact hF

/-- `fieldLaw v` is the image of the standard product Gaussian under `g ↦ (√v_x g_x)`, the
coordinates of §22.1 [sub:restart-1]. -/
private lemma quad_map {l : ℕ} [NeZero l] {v : Site l → ℝ} (hv : ∀ x, 0 ≤ v x) :
    (Anderson2D.Grid.stdGauss (Site l)).map (fun g x => Real.sqrt (v x) * g x) = fieldLaw v := by
  have hm : ∀ x, (gaussianReal 0 1).map (fun t => Real.sqrt (v x) * t) =
      gaussianReal 0 (v x).toNNReal := fun x => by
    have e : NNReal.mk (Real.sqrt (v x) ^ 2) (sq_nonneg _) * 1 = (v x).toNNReal := by
      rw [mul_one]
      refine NNReal.eq ?_
      rw [NNReal.coe_mk, Real.coe_toNNReal _ (hv x), Real.sq_sqrt (hv x)]
    rw [gaussianReal_map_const_mul, mul_zero, e]
  have : ∀ x, SigmaFinite ((gaussianReal 0 1).map (fun t => Real.sqrt (v x) * t)) := fun x => by
    rw [hm]
    infer_instance
  unfold Anderson2D.Grid.stdGauss fieldLaw
  rw [Measure.pi_map_pi (fun x => (measurable_const_mul (Real.sqrt (v x))).aemeasurable)]
  simp only [hm]

/-! ### Arcs and representatives -/

/-- The sites of an arc of length `len`, §22.1 [sub:restart-1]: the image of an initial interval,
with `len` elements. -/
private lemma quad_fiber {l : ℕ} [NeZero l] {k len : ℕ} {cz : ZMod l → Fin k} {a : ZMod l}
    {i : Fin k} (hle : len ≤ l) (hmem : ∀ t, cz t = i ↔ (t - a).val < len) :
    (Finset.univ.filter fun t => cz t = i) =
        (Finset.range len).image (fun s : ℕ => a + (s : ZMod l)) ∧
      (Finset.univ.filter fun t => cz t = i).card = len := by
  have e : (Finset.univ.filter fun t => cz t = i) =
      (Finset.range len).image (fun s : ℕ => a + (s : ZMod l)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
      hmem]
    constructor
    · intro ht
      exact ⟨(t - a).val, ht, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    · rintro ⟨s, hs, rfl⟩
      rwa [add_sub_cancel_left, ZMod.val_natCast_of_lt (hs.trans_le hle)]
  refine ⟨e, ?_⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro s hs s' hs' he
  have h1 := congrArg ZMod.val (add_left_cancel he)
  rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.1 hs).trans_le hle),
    ZMod.val_natCast_of_lt ((Finset.mem_range.1 hs').trans_le hle)] at h1

/-- An interval of `m` sites meets at most `2m/n + 8` arcs of a partition with sides within one step
of `n`, for the `O(δ⁻²)` representatives before (23.9) [eq:G48]. -/
private lemma quad_arc_count {l : ℕ} [NeZero l] {k m : ℕ} {cz : ZMod l → Fin k} {n : ℝ}
    (hn : 1 ≤ n) (hnl : n ≤ l) (h : ArcComparable cz (1 - 1 / n) (1 + 1 / n) n) (x : ZMod l) :
    (((Finset.range m).image fun j : ℕ => cz (x + j)).card : ℝ) ≤ 2 * m / n + 8 := by
  set I := (Finset.range m).image fun j : ℕ => cz (x + j) with hI
  set D := ⌊n + 1⌋₊ with hD
  have hn0 : 0 < n := by linarith
  have key : ∀ i ∈ I, n / 2 ≤ ((Finset.univ.filter fun t => cz t = i).card : ℝ) ∧
      (Finset.univ.filter fun t => cz t = i) ⊆
        (Finset.range (m + 2 * D)).image fun j : ℕ => x - (D : ZMod l) + j := by
    intro i hi
    obtain ⟨a, len, hpos, hle, hmem, hlow, hup⟩ := h i
    obtain ⟨hfib, hcard⟩ := quad_fiber hle hmem
    have hup' : (len : ℝ) ≤ n + 1 := by
      have e : (1 + 1 / n) * n = n + 1 := by
        rw [add_mul, one_mul, one_div_mul_cancel hn0.ne']
      rwa [e] at hup
    have hlenD : len ≤ D := Nat.le_floor hup'
    refine ⟨?_, ?_⟩
    · rw [hcard]
      have h1 : (1 : ℝ) ≤ len := by exact_mod_cast hpos
      rcases hlow with h2 | h2
      · have e : (1 - 1 / n) * n = n - 1 := by
          rw [sub_mul, one_mul, one_div_mul_cancel hn0.ne']
        linarith
      · rw [h2]
        linarith
    · rw [hfib]
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      rw [Finset.mem_range] at hs
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hi
      rw [Finset.mem_range] at hj
      have h1 : (x + (j : ZMod l) - a).val < len := (hmem _).1 hji
      set r := (x + (j : ZMod l) - a).val with hr
      have hr' : (r : ZMod l) = x + j - a := by rw [hr, ZMod.natCast_zmod_val]
      refine Finset.mem_image.2 ⟨D + j + s - r, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, hr']
        ring
  have hdisj : (I : Set (Fin k)).PairwiseDisjoint
      fun i => Finset.univ.filter fun t => cz t = i := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun t hi hj => hij ?_
    exact (Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2
  have h1 : ∑ i ∈ I, (Finset.univ.filter fun t => cz t = i).card ≤ m + 2 * D := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card (Finset.biUnion_subset.2 fun i hi => (key i hi).2)).trans
      (Finset.card_image_le.trans (Finset.card_range _).le)
  have h2 : (I.card : ℝ) * (n / 2) ≤ m + 2 * D := by
    have h3 : (∑ i ∈ I, ((Finset.univ.filter fun t => cz t = i).card : ℝ)) ≤ m + 2 * D := by
      exact_mod_cast h1
    refine le_trans ?_ h3
    have h4 := Finset.sum_le_sum fun i hi => (key i hi).1
    rwa [Finset.sum_const, nsmul_eq_mul] at h4
  have hDn : (D : ℝ) ≤ n + 1 := Nat.floor_le (by linarith)
  have e : 2 * (m : ℝ) / n + 8 = (2 * m + 8 * n) / n := by
    field_simp
  rw [e, le_div_iff₀ hn0]
  nlinarith

/-- A square of `m × m` sites holds at most `(2m/n + 8)²` representatives, before (23.9)
[eq:G48]. -/
private lemma quad_rep_count {l : ℕ} [NeZero l] {cg : CellGrid l} {o : Site l → Site l} {n : ℝ}
    (hs : CellSampling cg o n) (x : Site l) (m : ℕ) :
    (((latBox x m m).filter fun y => o y = y).card : ℝ) ≤ (2 * m / n + 8) ^ 2 := by
  have hn : 0 < n := by linarith [hs.side.1]
  have hinj : ((latBox x m m).filter fun y => o y = y).card ≤
      (((Finset.range m).image fun j : ℕ => cg.cx (x.1 + j)) ×ˢ
        ((Finset.range m).image fun j : ℕ => cg.cy (x.2 + j))).card := by
    have hmaps : ∀ y ∈ (latBox x m m).filter fun y => o y = y, cg.cell y ∈
        ((Finset.range m).image fun j : ℕ => cg.cx (x.1 + j)) ×ˢ
          ((Finset.range m).image fun j : ℕ => cg.cy (x.2 + j)) := by
      intro y hy
      have hyb := (Finset.mem_filter.1 hy).1
      unfold latBox at hyb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hyb
      rw [Finset.mem_product] at hj
      exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨j.1, hj.1, rfl⟩,
        Finset.mem_image.2 ⟨j.2, hj.2, rfl⟩⟩
    refine Finset.card_le_card_of_injOn cg.cell hmaps fun y hy y' hy' he => ?_
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).2
    exact h1.symm.trans ((hs.rep_const y y' he).trans h2)
  rw [Finset.card_product] at hinj
  have h1 := quad_arc_count (m := m) hs.side.1 hs.side.2 hs.cells.1 x.1
  have h2 := quad_arc_count (m := m) hs.side.1 hs.side.2 hs.cells.2 x.2
  refine (Nat.cast_le.2 hinj).trans ?_
  rw [Nat.cast_mul, sq]
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

/-! ### The quadratic term on one box -/

/-- The centered quadratic term before (23.9) [eq:G48] on one box of scaled side at most one: as a
form on `H¹` it exceeds `Cqδ` with probability at most `e^{−q}`; each point form has norm `O(u)`,
there are `O(δ^{−2})` representatives, and the variance is at most `2δ²/u`. -/
theorem quad_box : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E n v q : ℝ) (cg : CellGrid l)
    (o : Site l → Site l), RestartScale l u h E → CellSampling cg o n → h * n ≤ 1 → 0 ≤ v →
    v ≤ 2 * h ^ 2 / u → 2 ≤ q → ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      fieldLaw (groupVar o n v) {w | ¬ FormOn h (latBox x m m)
        (fun y => w y ^ 2 - groupVar o n v y) (C * q * (h * n))} ≤
          ENNReal.ofReal (Real.exp (-q)) := by
  obtain ⟨C₀, hC₀, hsum⟩ := quad_sum_inv
  refine ⟨160 * Real.exp 1 * C₀, by positivity,
    fun l _ u h E n v q cg o hR hs hhn hv hvu hq x m _ _ hhm => ?_⟩
  obtain ⟨hh, _⟩ := hR.mesh
  have hu : 0 < u := by linarith [hR.size]
  have hn : 0 < n := by linarith [hs.side.1]
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hq0 : 0 < q := by linarith
  set δ : ℝ := h * n with hδ
  have hδ0 : 0 < δ := mul_pos hh hn
  set σ : Site l → ℝ := groupVar o n v with hσ
  have hσ0 : ∀ y, 0 ≤ σ y := fun y => by
    simp only [hσ, groupVar]
    split_ifs
    exacts [mul_nonneg (sq_nonneg _) hv, le_rfl]
  set S := latBox x m m with hS
  set wt : Site l → ℝ := perW (h * l) with hwt
  have hw : ∀ k, 0 < wt k := fun k => quad_weight_pos (h * l) k
  set a : ℝ := 160 * Real.exp 1 * C₀ * q * δ with ha
  have ha0 : 0 < a := by positivity
  set c : Site l → ℝ := fun y => if y ∈ S then (h ^ 2)⁻¹ else 0 with hc
  have hbad : {Z : Site l → ℝ | ¬ FormOn h S (fun y => Z y ^ 2 - σ y) a} ⊆
      {Z | a ^ 2 < hsSq (annMat wt fun y => c y * (Z y ^ 2 - σ y))} := by
    intro Z hZ
    by_contra hnot
    exact hZ (quad_of_hsSq hh ha0.le S _ (le_of_not_gt hnot))
  have hmeas : Measurable fun Z : Site l → ℝ =>
      hsSq (annMat wt fun y => c y * (Z y ^ 2 - σ y)) := by
    unfold hsSq annMat gridHat
    simp only [Matrix.of_apply]
    fun_prop
  have hset : MeasurableSet {Z : Site l → ℝ |
      a ^ 2 < hsSq (annMat wt fun y => c y * (Z y ^ 2 - σ y))} :=
    measurableSet_lt measurable_const hmeas
  have hT : Measurable fun (g : Site l → ℝ) y => Real.sqrt (σ y) * g y := by fun_prop
  refine (measure_mono hbad).trans ?_
  rw [← quad_map hσ0, Measure.map_apply hT hset]
  set z : Site l × Site l → Site l → ℂ := fun p y =>
    ((l : ℂ) ^ 2)⁻¹ * star (Anderson2D.Fourier.phase l (p.1 - p.2) y) /
      ((Real.sqrt (wt p.1 * wt p.2) : ℝ) : ℂ) * ((c y * σ y : ℝ) : ℂ) with hz
  have hpre : (fun (g : Site l → ℝ) y => Real.sqrt (σ y) * g y) ⁻¹'
      {Z | a ^ 2 < hsSq (annMat wt fun y => c y * (Z y ^ 2 - σ y))} =
      {g | a ^ 2 < ∑ p, ‖∑ y, z p y * ((g y ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2} := by
    ext g
    have e : hsSq (annMat wt fun y => c y * ((Real.sqrt (σ y) * g y) ^ 2 - σ y)) =
        ∑ p, ‖∑ y, z p y * ((g y ^ 2 - 1 : ℝ) : ℂ)‖ ^ 2 := by
      rw [quad_hsSq]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun y _ => ?_
      have e1 : c y * ((Real.sqrt (σ y) * g y) ^ 2 - σ y) = c y * σ y * (g y ^ 2 - 1) := by
        rw [mul_pow, Real.sq_sqrt (hσ0 y)]
        ring
      rw [e1, hz]
      push_cast
      ring
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, e]
  rw [hpre]
  refine quad_tail z hq (pow_pos ha0 2) ?_
  -- the sum of the squared coefficients
  have hzn : ∀ p y, ‖z p y‖ ^ 2 = ((wt p.1)⁻¹ * (wt p.2)⁻¹) *
      (((h * l) ^ 4)⁻¹ * (if y ∈ S then σ y ^ 2 else 0)) := fun p y => by
    simp only [hz]
    rw [norm_mul, mul_pow, quad_coeff_sq hw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [hc]
    split_ifs
    · field_simp
    · simp
  have hsq : ∑ p, ∑ y, ‖z p y‖ ^ 2 =
      (∑ k, (wt k)⁻¹) ^ 2 * (((h * l) ^ 4)⁻¹ * ∑ y ∈ S, σ y ^ 2) := by
    have e : ∀ p : Site l × Site l, ∑ y, ‖z p y‖ ^ 2 =
        ((wt p.1)⁻¹ * (wt p.2)⁻¹) * (((h * l) ^ 4)⁻¹ * ∑ y ∈ S, σ y ^ 2) := fun p => by
      rw [Finset.sum_congr rfl fun y _ => hzn p y, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_mul, sq, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
  have hcount : ∑ y ∈ S, σ y ^ 2 ≤ 400 * δ ^ 2 / u ^ 2 := by
    have e : ∑ y ∈ S, σ y ^ 2 = ((S.filter fun y => o y = y).card : ℝ) * (n ^ 2 * v) ^ 2 := by
      simp only [hσ, groupVar, ite_pow, zero_pow two_ne_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc1 : ((S.filter fun y => o y = y).card : ℝ) ≤ (10 / δ) ^ 2 := by
      refine (quad_rep_count hs x m).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have h1 : (m : ℝ) / n ≤ 1 / δ := by
        have e1 : (m : ℝ) / n = h * m / δ := by
          rw [hδ]
          field_simp
        rw [e1]
        exact div_le_div_of_nonneg_right hhm hδ0.le
      have h2 : (8 : ℝ) ≤ 8 / δ := by
        rw [le_div_iff₀ hδ0]
        linarith
      have e2 : 2 * (m : ℝ) / n + 8 = 2 * (m / n) + 8 := by ring
      have e3 : (10 : ℝ) / δ = 2 * (1 / δ) + 8 / δ := by ring
      rw [e2, e3]
      linarith
    have h2 : n ^ 2 * v ≤ 2 * δ ^ 2 / u := by
      refine (mul_le_mul_of_nonneg_left hvu (sq_nonneg n)).trans_eq ?_
      rw [hδ]
      ring
    have h3 : 0 ≤ n ^ 2 * v := mul_nonneg (sq_nonneg _) hv
    rw [e]
    refine (mul_le_mul hc1 (pow_le_pow_left₀ h3 h2 2) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  have hG : ∑ k, (wt k)⁻¹ ≤ C₀ * u * (h * l) ^ 2 := hsum l u h E hR
  have hG0 : 0 ≤ ∑ k, (wt k)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.2 (hw k)).le
  have hzz : ∑ p, ∑ y, ‖z p y‖ ^ 2 ≤ 400 * C₀ ^ 2 * δ ^ 2 := by
    have hR0 : (0 : ℝ) < h * l := mul_pos hh hl
    rw [hsq]
    refine (mul_le_mul (pow_le_pow_left₀ hG0 hG 2)
      (mul_le_mul_of_nonneg_left hcount (by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => sq_nonneg _))
      (sq_nonneg _)).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left hzz (by positivity)).trans_eq ?_
  rw [ha]
  ring

/-! ### Sampling at exact squares -/

/-- `√Σ‖a + b‖² ≤ √Σ‖a‖² + √Σ‖b‖²`, for the sampling before (23.9) [eq:G48]. -/
private lemma quad_l2_add {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    Real.sqrt (∑ i, ‖a i + b i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖a i‖ ^ 2) + Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b)
  simpa only [EuclideanSpace.norm_eq, ← WithLp.toLp_add, WithLp.ofLp_toLp, Pi.add_apply] using h

/-- The Cauchy–Schwarz inequality for a pairing, for the sampling before (23.9) [eq:G48]. -/
private lemma quad_l2_inner {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ i, star (a i) * b i‖ ≤
      Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- (22.5) [eq:G32] in norms, with `Lf(x) = f(o(x))` and `hn√u ≤ 1`: bounds of `‖Lf − f‖₂`, `‖f‖₂`
and `‖Lf‖₂` by the `H¹` norm. -/
private lemma quad_rep_diff : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E n : ℝ)
    (cg : CellGrid l) (o : Site l → Site l), RestartScale l u h E → CellSampling cg o n →
    h * n * Real.sqrt u ≤ 1 → ∀ f : Site l → ℂ,
      Real.sqrt (∑ x, ‖f (o x) - f x‖ ^ 2) ≤ C * n * Real.sqrt u * Real.sqrt (h1Sq h f) ∧
      Real.sqrt (∑ x, ‖f x‖ ^ 2) ≤ Real.sqrt (h1Sq h f) / h ∧
      Real.sqrt (∑ x, ‖f (o x)‖ ^ 2) ≤ (1 + C) * Real.sqrt (h1Sq h f) / h := by
  obtain ⟨C, hC, H⟩ := sampling_error
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun l _ u h E n cg o hR hs hsm f => ?_⟩
  obtain ⟨hh, _⟩ := hR.mesh
  have hu : 1 ≤ u := hR.size
  have hn : 0 < n := by linarith [hs.side.1]
  have hsu : 1 ≤ Real.sqrt u := Real.one_le_sqrt.2 hu
  have hhn : h * n ≤ 1 := le_trans (le_mul_of_one_le_right (by positivity) hsu) hsm
  have hE : 0 ≤ gridEnergy f := by
    unfold gridEnergy
    positivity
  have hm : 0 ≤ h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by positivity
  have hF : gridEnergy f ≤ h1Sq h f := by
    unfold h1Sq
    linarith
  have hF0 : 0 ≤ h1Sq h f := hE.trans hF
  have h1 : Real.sqrt (∑ x, ‖f (o x) - f x‖ ^ 2) ≤
      Real.sqrt C * n * Real.sqrt u * Real.sqrt (h1Sq h f) := by
    have h2 := H l u h E n cg o hR hs hhn f
    have h3 : ∑ x, ‖f (o x) - f x‖ ^ 2 ≤ C * n ^ 2 * u * h1Sq h f := by
      have e : ∑ x, ‖f (o x) - f x‖ ^ 2 = ∑ x, ‖f x - f (o x)‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [norm_sub_rev]
      rw [e]
      refine le_of_mul_le_mul_left (h2.trans ?_) (pow_pos hh 2)
      have h4 := mul_le_mul_of_nonneg_left hF (show 0 ≤ C * (h * n) ^ 2 * u by
        have : 0 ≤ u := by linarith
        positivity)
      refine h4.trans_eq ?_
      ring
    refine (Real.sqrt_le_sqrt h3).trans_eq ?_
    have hu0 : 0 ≤ u := by linarith
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hC.le,
      Real.sqrt_sq hn.le]
  have h5 : Real.sqrt (∑ x, ‖f x‖ ^ 2) ≤ Real.sqrt (h1Sq h f) / h := by
    have h6 : ∑ x, ‖f x‖ ^ 2 ≤ h1Sq h f / h ^ 2 := by
      rw [le_div_iff₀ (pow_pos hh 2), mul_comm]
      unfold h1Sq
      linarith
    refine (Real.sqrt_le_sqrt h6).trans_eq ?_
    rw [Real.sqrt_div hF0, Real.sqrt_sq hh.le]
  refine ⟨h1, h5, ?_⟩
  have h7 := quad_l2_add f (fun x => f (o x) - f x)
  simp only [add_sub_cancel] at h7
  refine h7.trans ((add_le_add h5 h1).trans ?_)
  rw [le_div_iff₀ hh, add_mul, div_mul_cancel₀ _ hh.ne', add_mul, one_mul]
  have h8 : Real.sqrt C * n * Real.sqrt u * Real.sqrt (h1Sq h f) * h =
      Real.sqrt C * (h * n * Real.sqrt u) * Real.sqrt (h1Sq h f) := by ring
  have h9 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsm (Real.sqrt_nonneg C)) (Real.sqrt_nonneg (h1Sq h f))
  rw [mul_one] at h9
  linarith

/-- On exact squares every arc of the partition has `p` sites, for the cells with exactly `p²`
sites before (23.9) [eq:G48]. -/
private lemma quad_arc_card {l : ℕ} [NeZero l] {k p : ℕ} {cz : ZMod l → Fin k} (hp : p ≤ l)
    (h : ArcComparable cz 1 1 p) (i : Fin k) :
    (Finset.univ.filter fun t => cz t = i).card = p := by
  obtain ⟨a, len, _, hle, hmem, hlow, hup⟩ := h i
  rw [one_mul] at hlow hup
  have h1 : len ≤ p := by exact_mod_cast hup
  have h2 : len = p := by
    rcases hlow with h3 | h3
    · have : p ≤ len := by exact_mod_cast h3
      omega
    · omega
  rw [(quad_fiber hle hmem).2, h2]

/-- Every exact square has `p²` sites, before (23.9) [eq:G48]. -/
private lemma quad_cell_card {l : ℕ} [NeZero l] {p : ℕ} {cg : CellGrid l} (hp : p ≤ l)
    (h : cg.Comparable 1 1 p) (r : Site l) :
    (Finset.univ.filter fun x => cg.cell x = cg.cell r).card = p * p := by
  have e : (Finset.univ.filter fun x => cg.cell x = cg.cell r) =
      (Finset.univ.filter fun t => cg.cx t = cg.cx r.1) ×ˢ
        (Finset.univ.filter fun t => cg.cy t = cg.cy r.2) := by
    ext x
    simp [CellGrid.cell, Prod.ext_iff]
  rw [e, Finset.card_product, quad_arc_card hp h.1, quad_arc_card hp h.2]

/-- `Σ_x F(o(x)) = p² Σ_Q F(o_Q)` on exact squares, the sampling weight before (23.9)
[eq:G48]. -/
private lemma quad_sum_rep {l : ℕ} [NeZero l] {p : ℕ} {cg : CellGrid l} {o : Site l → Site l}
    (hp : p ≤ l) (h : cg.Comparable 1 1 p) (hs : CellSampling cg o p) {M : Type*} [AddCommMonoid M]
    (F : Site l → M) :
    ∑ x, F (o x) = (p * p) • ∑ r ∈ Finset.univ.filter (fun r => o r = r), F r := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Site l)),
      o x ∈ Finset.univ.filter (fun r => o r = r) := fun x _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.rep_const _ _ (hs.rep_mem x)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : o r = r := (Finset.mem_filter.1 hr).2
  have e : (Finset.univ.filter fun x => o x = r) =
      Finset.univ.filter fun x => cg.cell x = cg.cell r := by
    refine Finset.filter_congr fun x _ => ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [← hx]
      exact (hs.rep_mem x).symm
    · exact (hs.rep_const x r hx).trans hr'
  have e2 : ∑ x with o x = r, F (o x) = ∑ _x with o _x = r, F r :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  rw [e2, Finset.sum_const, e, quad_cell_card hp h]

/-- The mean before (23.9) [eq:G48]: on exact squares of `p × p` sites the form `h²∑f̄g` and its
sample `δ²∑_Qf̄g(o_Q)` differ by at most `Cδ√u`, `δ = hp`. -/
theorem quad_sample : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ) (p : ℕ) (cg : CellGrid l)
    (o : Site l → Site l), RestartScale l u h E → CellSampling cg o p → cg.Comparable 1 1 p →
    h * p * Real.sqrt u ≤ 1 → ∀ v : ℝ, 0 ≤ v →
      FormOn h Finset.univ (fun x => groupVar o p v x - v)
        (C * (h * p) * Real.sqrt u * (v / h ^ 2)) := by
  obtain ⟨C, hC, H⟩ := quad_rep_diff
  refine ⟨C * (2 + C), by positivity, fun l _ u h E p cg o hR hs hex hsm v hv f g => ?_⟩
  obtain ⟨hh, _⟩ := hR.mesh
  have hp : p ≤ l := by exact_mod_cast hs.side.2
  obtain ⟨hf1, hf2, _⟩ := H l u h E p cg o hR hs hsm f
  obtain ⟨hg1, _, hg3⟩ := H l u h E p cg o hR hs hsm g
  have e : ∑ x, star (f x) * ((groupVar o p v x - v : ℝ) : ℂ) * g x =
      (v : ℂ) * ((∑ x, star (f (o x) - f x) * g (o x)) + ∑ x, star (f x) * (g (o x) - g x)) := by
    have h1 := quad_sum_rep hp hex hs (fun r => star (f r) * g r)
    have h2 : (∑ x, star (f (o x) - f x) * g (o x)) + ∑ x, star (f x) * (g (o x) - g x) =
        (∑ x, star (f (o x)) * g (o x)) - ∑ x, star (f x) * g x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [star_sub]
        ring
    rw [h2, h1, nsmul_eq_mul, mul_sub, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold groupVar
    split_ifs <;> push_cast <;> ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv]
  have hA := (quad_l2_inner (fun x => f (o x) - f x) (fun x => g (o x))).trans
    (mul_le_mul hf1 hg3 (Real.sqrt_nonneg _) (by positivity))
  have hB := (quad_l2_inner f (fun x => g (o x) - g x)).trans
    (mul_le_mul hf2 hg1 (Real.sqrt_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hB)) hv).trans_eq ?_
  field_simp
  ring

/-! ### The form of the shifted potential -/

/-- (22.3) [eq:G29] from squares, as a bilinear form: forms of norm at most `M` on all squares of
scaled side at most `1/2` give a form of norm at most `KM` on the torus. -/
private lemma quad_glue : ∃ K : ℝ, 0 < K ∧ ∀ (l : ℕ) [NeZero l] (h M : ℝ) (Y : Site l → ℝ),
    0 < h → 2 ≤ h * l → h ≤ 1 / 64 → 0 < M →
    (∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 / 2 → FormOn h (latBox x m m) Y M) →
    FormOn h Finset.univ Y (K * M) := by
  obtain ⟨c, C, hc, hC, H⟩ := formSum_potForm_square
  obtain ⟨C', hC', H'⟩ := restart_form_full
  refine ⟨C' * max 1 (64 * C) / c, div_pos (mul_pos hC' (lt_max_of_lt_left one_pos)) hc,
    fun l _ h M Y hh hl hh64 hM hY => ?_⟩
  set Z : Site l → ℝ := fun x => c / M * Y x with hZ
  have hcM : 0 ≤ c / M := (div_pos hc hM).le
  have hsc : ∀ (S : Finset (Site l)) (f g : Site l → ℂ),
      ‖∑ x ∈ S, star (f x) * ((Z x : ℝ) : ℂ) * g x‖ =
        c / M * ‖∑ x ∈ S, star (f x) * ((Y x : ℝ) : ℂ) * g x‖ := fun S f g => by
    have e : ∑ x ∈ S, star (f x) * ((Z x : ℝ) : ℂ) * g x =
        ((c / M : ℝ) : ℂ) * ∑ x ∈ S, star (f x) * ((Y x : ℝ) : ℂ) * g x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hZ, Complex.ofReal_mul]
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcM]
  have hbox : ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 4 * (1 / 8) →
      FormOn h (latBox x m m) Z c := fun x m hm hml hhm f g => by
    rw [hsc]
    refine (mul_le_mul_of_nonneg_left (hY x m hm hml (by linarith) f g) hcM).trans_eq ?_
    field_simp
  have hpot := H l h (1 / 8) Z hh hl (by linarith) le_rfl hbox
  have hfull : PotForm (max 1 (64 * C) * h ^ 2) Z := fun f => by
    have hκ : C * (1 / 8 : ℝ)⁻¹ ^ 2 * h ^ 2 ≤ max 1 (64 * C) * h ^ 2 := by
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_right _ _)) (sq_nonneg h)
      ring
    exact (hpot f).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hκ (by positivity)))
  intro f g
  have h1 := H' l h _ Z hh (le_max_left _ _) hfull f g
  rw [hsc] at h1
  have e : C' * max 1 (64 * C) / c * M * (Real.sqrt (h1Sq h f) * Real.sqrt (h1Sq h g)) =
      C' * max 1 (64 * C) * (Real.sqrt (h1Sq h f) * Real.sqrt (h1Sq h g)) / (c / M) := by
    field_simp
  rw [e, le_div_iff₀ (div_pos hc hM), mul_comm]
  exact h1

/-- (23.9) [eq:G48]: on the primed grid the potential `W₁ = W(I + cW)⁻¹` differs from `diag(w_Q) −
h²cvI` by a form of norm at most `u^{C₀}δ` on `H¹`, outside probability `e^{−C₁u²}`; here `h²v` is
the variance of the potential, `|c| ≤ u`, and `C₀` does not depend on `b`. -/
theorem quad_form (Cl C₁ : ℝ) (hCl : 0 < Cl) (hC₁ : 0 < C₁) : ∃ C₀ b₀ : ℝ, 0 < C₀ ∧
    ∀ b : ℝ, b₀ ≤ b → ∃ u₀ : ℝ, ∀ (l : ℕ) [NeZero l] (u h E c v : ℝ) (p : ℕ) (cg : CellGrid l)
    (o : Site l → Site l), u₀ ≤ u → RestartScale l u h E → Real.log l ≤ Cl * u →
    CellSampling cg o p → cg.Comparable 1 1 p → h * p ≤ 2 * u ^ (-b) → |c| ≤ u → 0 ≤ v → v ≤ 2 / u →
      fieldLaw (groupVar o p (h ^ 2 * v)) {w | ¬ FormOn h Finset.univ
        (fun x => w x / (1 + c * w x) - w x + h ^ 2 * (c * v)) (u ^ C₀ * (h * p))} ≤
          ENNReal.ofReal (Real.exp (-(C₁ * u ^ 2))) := by
  obtain ⟨Kg, hKg, Hg⟩ := quad_glue
  obtain ⟨Cb, hCb, Hb⟩ := quad_box
  obtain ⟨Cs, hCs, Hs⟩ := quad_sample
  obtain ⟨Cd, hCd, Hd⟩ := quad_rep_diff
  obtain ⟨um, Hm⟩ := quad_max Cl (C₁ + 1) hCl (by linarith)
  set Q := C₁ + 3 * Cl + 1 with hQ
  set K := Kg * Cb * Q + 2 * Cs + 2 * (1 + Cd) ^ 2 with hK
  refine ⟨10, 4, by norm_num, fun b hb => ⟨max um (max 128 K),
    fun l _ u h E c v p cg o hu hR hlog hs hex hhp hc hv hvu => ?_⟩⟩
  have hum : um ≤ u := (le_max_left _ _).trans hu
  have hu128 : 128 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huK : K ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hh, _⟩ := hR.mesh
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hp1 : (1 : ℝ) ≤ p := hs.side.1
  have hp0 : (0 : ℝ) < p := by linarith
  have hp : p ≤ l := by exact_mod_cast hs.side.2
  have hQ1 : 1 ≤ Q := by linarith
  set δ : ℝ := h * p with hδ
  have hδ0 : 0 < δ := mul_pos hh hp0
  -- the ranges of the mesh
  have hδ4 : δ * u ^ 4 ≤ 2 := by
    have h1 : u ^ (-b) ≤ (u ^ 4)⁻¹ := by
      refine (Real.rpow_le_rpow_of_exponent_le hu1 (show -b ≤ -(4 : ℝ) by linarith)).trans_eq ?_
      rw [Real.rpow_neg hu0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 := mul_le_mul_of_nonneg_right
      (hhp.trans (mul_le_mul_of_nonneg_left h1 zero_le_two)) (pow_nonneg hu0.le 4)
    rwa [mul_assoc (2 : ℝ), inv_mul_cancel₀ (pow_ne_zero 4 hu0.ne'), mul_one] at h2
  have hu4 : u ≤ u ^ 4 := le_self_pow₀ hu1 (by norm_num)
  have hδu : δ * u ≤ 2 := (mul_le_mul_of_nonneg_left hu4 hδ0.le).trans hδ4
  have hδ64 : δ ≤ 1 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hu128 hδ0.le
    linarith
  have hh64 : h ≤ 1 / 64 := (le_mul_of_one_le_right hh.le hp1).trans hδ64
  have hsu0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  have hsu : Real.sqrt u ≤ u := Real.sqrt_le_iff.2 ⟨hu0.le, le_self_pow₀ hu1 two_ne_zero⟩
  have hsm : δ * Real.sqrt u ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hsu hδ0.le
    have h2 : δ * u ^ 2 ≤ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) hδ0.le).trans hδ4
    have h3 : δ * u * 128 ≤ δ * u * u :=
      mul_le_mul_of_nonneg_left hu128 (mul_nonneg hδ0.le hu0.le)
    have e : δ * u ^ 2 = δ * u * u := by ring
    linarith
  set σ : Site l → ℝ := groupVar o p (h ^ 2 * v) with hσ
  set q : ℝ := Q * u ^ 2 with hq
  have hu2 : 2 ≤ u ^ 2 := by
    have h1 : u ≤ u ^ 2 := le_self_pow₀ hu1 two_ne_zero
    linarith
  have hq2 : 2 ≤ q := hu2.trans (le_mul_of_one_le_left (sq_nonneg _) hQ1)
  have hq0 : 0 < q := by linarith
  have hv2 : h ^ 2 * v ≤ 2 * h ^ 2 / u := by
    refine (mul_le_mul_of_nonneg_left hvu (sq_nonneg h)).trans_eq ?_
    ring
  have hv0 : 0 ≤ h ^ 2 * v := mul_nonneg (sq_nonneg _) hv
  have h10 : u ^ (10 : ℝ) = u ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set A : Set (Site l → ℝ) := {w | ∃ x, u ^ 2 * δ < |w x|} with hA
  set B : Set (Site l → ℝ) := ⋃ t ∈ (Finset.univ : Finset (Site l)) ×ˢ Finset.Icc 1 l,
    {w | h * (t.2 : ℝ) ≤ 1 / 2 ∧
      ¬ FormOn h (latBox t.1 t.2 t.2) (fun y => w y ^ 2 - σ y) (Cb * q * δ)} with hB
  set D : Set (Site l → ℝ) := {w | ∃ x, o x ≠ x ∧ w x ≠ 0} with hD
  have hsub : {w : Site l → ℝ | ¬ FormOn h Finset.univ
      (fun x => w x / (1 + c * w x) - w x + h ^ 2 * (c * v)) (u ^ (10 : ℝ) * δ)} ⊆
      A ∪ B ∪ D := by
    intro w hw
    by_contra hnot
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
    obtain ⟨⟨hnA, hnB⟩, hnD⟩ := hnot
    refine hw fun f g => ?_
    have hw1 : ∀ x, |w x| ≤ u ^ 2 * δ := fun x => le_of_not_gt fun hx => hnA ⟨x, hx⟩
    have hw2 : ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 / 2 →
        FormOn h (latBox x m m) (fun y => w y ^ 2 - σ y) (Cb * q * δ) := fun x m hm hml hhm => by
      by_contra hn
      exact hnB (Set.mem_biUnion (x := (x, m)) (Finset.mem_product.2
        ⟨Finset.mem_univ _, Finset.mem_Icc.2 ⟨hm, hml⟩⟩) ⟨hhm, hn⟩)
    have hw3 : ∀ x, o x ≠ x → w x = 0 := fun x hx => by_contra fun h0 => hnD ⟨x, hx, h0⟩
    have hY1 := Hg l h (Cb * q * δ) (fun y => w y ^ 2 - σ y) hh hR.side hh64
      (by positivity) hw2 f g
    have hY2 := Hs l u h E p cg o hR hs hex hsm v hv f g
    obtain ⟨_, _, hf⟩ := Hd l u h E p cg o hR hs hsm f
    obtain ⟨_, _, hg⟩ := Hd l u h E p cg o hR hs hsm g
    set N := Real.sqrt (h1Sq h f) with hN
    set M := Real.sqrt (h1Sq h g) with hM
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    -- the denominator
    have hcw : ∀ x, |c * w x| ≤ 1 / 2 := fun x => by
      rw [abs_mul]
      refine (mul_le_mul hc (hw1 x) (abs_nonneg _) hu0.le).trans ?_
      have h1 : δ * u ^ 3 * 128 ≤ δ * u ^ 3 * u :=
        mul_le_mul_of_nonneg_left hu128 (mul_nonneg hδ0.le (pow_nonneg hu0.le 3))
      have e1 : u * (u ^ 2 * δ) = δ * u ^ 3 := by ring
      have e2 : δ * u ^ 3 * u = δ * u ^ 4 := by ring
      linarith
    have hden : ∀ x, 1 / 2 ≤ 1 + c * w x := fun x => by
      have := (abs_le.1 (hcw x)).1
      linarith
    set Y3 : Site l → ℝ := fun x => c ^ 2 * w x ^ 3 / (1 + c * w x) with hY3
    have hb3 : ∀ x, |Y3 x| ≤ if o x = x then 2 * u ^ 8 * δ ^ 3 else 0 := fun x => by
      split_ifs with hx
      · have h1 : 0 < 1 + c * w x := by linarith [hden x]
        have h2 : |c| ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
        have h3 : |w x| ^ 3 ≤ (u ^ 2 * δ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hw1 x) 3
        have h4 := mul_le_mul h2 h3 (pow_nonneg (abs_nonneg _) 3) (sq_nonneg u)
        simp only [hY3]
        rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos h1, div_le_iff₀ h1]
        refine h4.trans ?_
        have h5 := mul_le_mul_of_nonneg_left (hden x)
          (show 0 ≤ 2 * u ^ 8 * δ ^ 3 by positivity)
        refine le_trans (le_of_eq ?_) h5
        ring
      · simp [hY3, hw3 x hx]
    have hS3 : ‖∑ x, star (f x) * ((Y3 x : ℝ) : ℂ) * g x‖ ≤
        2 * (1 + Cd) ^ 2 * u ^ 8 * δ * (N * M) := by
      set R := Finset.univ.filter (fun r : Site l => o r = r) with hRdef
      have h1 : ‖∑ x, star (f x) * ((Y3 x : ℝ) : ℂ) * g x‖ ≤
          2 * u ^ 8 * δ ^ 3 * ∑ r ∈ R, ‖f r‖ * ‖g r‖ := by
        rw [hRdef, Finset.sum_filter, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
        have h2 := mul_le_mul_of_nonneg_left (hb3 x) (mul_nonneg (norm_nonneg (f x))
          (norm_nonneg (g x)))
        have e : ‖f x‖ * |Y3 x| * ‖g x‖ = ‖f x‖ * ‖g x‖ * |Y3 x| := by ring
        rw [e]
        refine h2.trans_eq ?_
        split_ifs
        · ring
        · ring
      have hrep : ∀ (F : Site l → ℂ) (T : ℝ), 0 ≤ T →
          Real.sqrt (∑ x, ‖F (o x)‖ ^ 2) ≤ (1 + Cd) * T / h →
          Real.sqrt (∑ r ∈ R, ‖F r‖ ^ 2) ≤ (1 + Cd) * T / δ := fun F T _ hF => by
        have h2 := quad_sum_rep hp hex hs (fun r => ‖F r‖ ^ 2)
        rw [← hRdef, nsmul_eq_mul, Nat.cast_mul] at h2
        rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hp0.le] at hF
        have e : (1 + Cd) * T / δ = (1 + Cd) * T / h / p := by
          rw [hδ, div_div]
        rw [e, le_div_iff₀ hp0, mul_comm]
        exact hF
      have h3 := Real.sum_mul_le_sqrt_mul_sqrt R (fun r => ‖f r‖) (fun r => ‖g r‖)
      have h4 := h3.trans (mul_le_mul (hrep f N hN0 hf) (hrep g M hM0 hg) (Real.sqrt_nonneg _)
        (by positivity))
      refine h1.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_)
      field_simp
    -- the three terms
    have hdec : ∑ x, star (f x) *
          (((w x / (1 + c * w x) - w x + h ^ 2 * (c * v) : ℝ)) : ℂ) * g x =
        -(c : ℂ) * (∑ x, star (f x) * ((w x ^ 2 - σ x : ℝ) : ℂ) * g x) -
          (c : ℂ) * ((h : ℂ) ^ 2 *
            ∑ x, star (f x) * ((groupVar o p v x - v : ℝ) : ℂ) * g x) +
          ∑ x, star (f x) * ((Y3 x : ℝ) : ℂ) * g x := by
      have e : ∀ x, w x / (1 + c * w x) - w x + h ^ 2 * (c * v) =
          -c * (w x ^ 2 - σ x) - c * (h ^ 2 * (groupVar o p v x - v)) + Y3 x := fun x => by
        have h1 : 1 + c * w x ≠ 0 := by
          have := hden x
          intro h0
          linarith
        have h2 : σ x = h ^ 2 * groupVar o p v x := by
          simp only [hσ, groupVar]
          split_ifs <;> ring
        have h3 : w x / (1 + c * w x) =
            w x - c * w x ^ 2 + c ^ 2 * w x ^ 3 / (1 + c * w x) := by
          have h4 : (1 + c * w x)⁻¹ * (1 + c * w x) = 1 := inv_mul_cancel₀ h1
          rw [div_eq_mul_inv, div_eq_mul_inv]
          linear_combination (w x - c * w x ^ 2) * h4
        simp only [hY3, h2]
        rw [h3]
        ring
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [e x]
      push_cast
      ring
    rw [hdec]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hh.le]
    have hu8 : u ^ 3 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
    have hsu8 : Real.sqrt u ≤ u ^ 8 := hsu.trans (le_self_pow₀ hu1 (by norm_num))
    have hNM : 0 ≤ N * M := mul_nonneg hN0 hM0
    have hT1 : |c| * ‖∑ x, star (f x) * ((w x ^ 2 - σ x : ℝ) : ℂ) * g x‖ ≤
        Kg * Cb * Q * u ^ 8 * δ * (N * M) := by
      refine (mul_le_mul hc hY1 (norm_nonneg _) hu0.le).trans ?_
      have h1 : 0 ≤ Kg * Cb * Q * δ * (N * M) := by
        have : 0 ≤ Q := by linarith
        positivity
      have h2 := mul_le_mul_of_nonneg_left hu8 h1
      rw [hq]
      refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))
    have hT2 : |c| * (h ^ 2 * ‖∑ x, star (f x) * ((groupVar o p v x - v : ℝ) : ℂ) * g x‖) ≤
        2 * Cs * u ^ 8 * δ * (N * M) := by
      have h1 : |c| * v ≤ 2 := by
        refine (mul_le_mul hc hvu hv hu0.le).trans_eq ?_
        field_simp
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY2 (sq_nonneg h))
        (abs_nonneg c)
      refine h2.trans ?_
      have e : |c| * (h ^ 2 * (Cs * (h * p) * Real.sqrt u * (v / h ^ 2) * (N * M))) =
          |c| * v * (Cs * δ * Real.sqrt u * (N * M)) := by
        rw [hδ]
        field_simp
      rw [e]
      have h3 : 0 ≤ Cs * δ * Real.sqrt u * (N * M) := by positivity
      refine (mul_le_mul_of_nonneg_right h1 h3).trans ?_
      have h4 := mul_le_mul_of_nonneg_left hsu8 (show 0 ≤ 2 * Cs * δ * (N * M) by positivity)
      refine le_trans (le_of_eq (by ring)) (h4.trans_eq (by ring))
    refine (add_le_add (add_le_add hT1 hT2) hS3).trans ?_
    have e : Kg * Cb * Q * u ^ 8 * δ * (N * M) + 2 * Cs * u ^ 8 * δ * (N * M) +
        2 * (1 + Cd) ^ 2 * u ^ 8 * δ * (N * M) = K * (u ^ 8 * δ * (N * M)) := by
      rw [hK]
      ring
    rw [e, h10]
    have h1 : K ≤ u ^ 2 := huK.trans (le_self_pow₀ hu1 two_ne_zero)
    have h2 : 0 ≤ u ^ 8 * δ * (N * M) := by positivity
    refine (mul_le_mul_of_nonneg_right h1 h2).trans_eq ?_
    ring
  -- the probabilities
  have hPA : fieldLaw σ A ≤ ENNReal.ofReal (Real.exp (-((C₁ + 1) * u ^ 2))) :=
    Hm l u h p (h ^ 2 * v) o hum hlog hh hp0 hv0 hv2
  have hPB : fieldLaw σ B ≤ ((l * l * l : ℕ) : ENNReal) * ENNReal.ofReal (Real.exp (-q)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (Real.exp (-q)))
      fun t ht => ?_).trans_eq ?_
    · obtain ⟨_, ht2⟩ := Finset.mem_product.1 ht
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht2
      by_cases h3 : h * (t.2 : ℝ) ≤ 1 / 2
      · refine (measure_mono fun w hw => ?_).trans (Hb l u h E p (h ^ 2 * v) q cg o hR hs
          (by linarith) hv0 hv2 hq2 t.1 t.2 h1 h2 (by linarith))
        exact hw.2
      · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun w hw => absurd hw.1 h3)
          measure_empty) zero_le
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
  have hPD : fieldLaw σ D = 0 := by
    have e : D = ⋃ x, {w : Site l → ℝ | o x ≠ x ∧ w x ≠ 0} := by
      ext w
      simp [hD]
    rw [e]
    refine measure_iUnion_null fun x => ?_
    by_cases hx : o x = x
    · exact measure_mono_null (t := ∅) (fun w hw => absurd hx hw.1) measure_empty
    · have hσx : σ x = 0 := by simp [hσ, groupVar, hx]
      refine measure_mono_null (t := (fun w : Site l → ℝ => w x) ⁻¹' {(0 : ℝ)}ᶜ)
        (fun w hw => hw.2) ?_
      have hmp := measurePreserving_eval (fun y : Site l => gaussianReal 0 (σ y).toNNReal) x
      refine (hmp.measure_preimage (measurableSet_singleton _).compl.nullMeasurableSet).trans ?_
      rw [hσx, Real.toNNReal_zero, gaussianReal_zero_var]
      simp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ?_))
  rw [hPD, add_zero]
  refine (add_le_add hPA hPB).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : (l : ℝ) ≤ Real.exp (Cl * u) := (Real.log_le_iff_le_exp hl).1 hlog
  have hcard : ((l * l * l : ℕ) : ℝ) * Real.exp (-q) ≤ Real.exp (-((C₁ + 1) * u ^ 2)) := by
    have h1 : ((l * l * l : ℕ) : ℝ) ≤
        Real.exp (Cl * u) * Real.exp (Cl * u) * Real.exp (Cl * u) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul (mul_le_mul hle hle hl.le (Real.exp_pos _).le) hle hl.le (by positivity)
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hq, hQ]
    have h2 : u ≤ u ^ 2 := le_self_pow₀ hu1 two_ne_zero
    have h3 := mul_le_mul_of_nonneg_left h2 hCl.le
    nlinarith
  refine (add_le_add le_rfl hcard).trans ?_
  have h2 : (2 : ℝ) ≤ Real.exp (u ^ 2) := by
    have h1 := Real.add_one_le_exp (u ^ 2)
    linarith
  have e : Real.exp (-(C₁ * u ^ 2)) =
      Real.exp (u ^ 2) * Real.exp (-((C₁ + 1) * u ^ 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e, ← two_mul]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

end AndersonEdge
