module

public import Anderson2D.MainDefs
public import Anderson2D.Model.Finite
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The pair block and its fractional moment

The compression of the resolvent to an ordered pair of sites, the resampling of the potential at
two sites, the fractional moment (46.17) [eq:KC18] of the pair block on every torus, and the
one-variable comparison (46.19) [eq:KC20].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Matrix

noncomputable section

namespace Anderson2D.Transmission

variable {l : ℕ} [NeZero l]

/-- The compression `F` of `(H_l - E)^{-1}` to the ordered pair `x, y` (Section 46.2). -/
def pairBlock (M E : ℝ) (x y : Site l) (ω : Site l → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => (pencil M E ω)⁻¹ (![x, y] a) (![x, y] b)

/-- The entrywise `ℓ¹` norm of a `2 × 2` block; it lies between `‖F‖` and `4‖F‖`. -/
def pairNorm (F : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ∑ a, ∑ b, ‖F a b‖

/-- The configuration `ω` with the two coordinates at `x, y` replaced by `t 0, t 1`. -/
def resampleTwo (ω : Site l → ℝ) (x y : Site l) (t : Fin 2 → ℝ) : Site l → ℝ :=
  fun z => if z = x then t 0 else if z = y then t 1 else ω z

/-! ### Resampling two coordinates -/

omit [NeZero l] in
/-- The resampling map is jointly measurable in the potential and the two new values. -/
private lemma pair_measurable_resample (x y : Site l) :
    Measurable fun p : (Site l → ℝ) × (Fin 2 → ℝ) => resampleTwo p.1 x y p.2 := by
  refine Measurable.of_eval fun z => ?_
  unfold resampleTwo
  split_ifs <;> fun_prop

/-- The image of the product law under the resampling map is the law of the potential. -/
private lemma pair_map_resample (x y : Site l) :
    ((noiseLaw l).prod (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)).map
      (fun p => resampleTwo p.1 x y p.2) = noiseLaw l := by
  unfold noiseLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun p : (Site l → ℝ) × (Fin 2 → ℝ) => resampleTwo p.1 x y p.2) ⁻¹'
        Set.univ.pi s =
      (Set.univ.pi fun z => if z = x ∨ z = y then Set.univ else s z) ×ˢ
        (Set.univ.pi ![s x, if x = y then Set.univ else s y]) := by
    ext ⟨ω, t⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h
      refine ⟨fun z => ?_, ?_, ?_⟩
      · split_ifs with hz
        · trivial
        · rw [not_or] at hz
          simpa [resampleTwo, hz.1, hz.2] using h z
      · simpa [resampleTwo] using h x
      · split_ifs with hxy
        · trivial
        · simpa [resampleTwo, Ne.symm hxy] using h y
    · rintro ⟨h1, h2, h3⟩ z
      unfold resampleTwo
      split_ifs with hx hy
      · subst hx
        exact h2
      · subst hy
        rwa [ite_eq_right (Ne.symm hx)] at h3
      · have := h1 z
        rwa [ite_eq_right (not_or.2 ⟨hx, hy⟩)] at this
  rw [Measure.map_apply (pair_measurable_resample x y) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_two]
  have h1 : (∏ z, gaussianReal 0 1 (if z = x ∨ z = y then Set.univ else s z)) =
      ∏ z ∈ Finset.univ \ {x, y}, gaussianReal 0 1 (s z) := by
    have hpair : (∏ z ∈ {x, y}, gaussianReal 0 1 (if z = x ∨ z = y then Set.univ else s z))
        = 1 :=
      Finset.prod_eq_one fun z hz => by rw [ite_eq_left (by simpa using hz), measure_univ]
    rw [← Finset.prod_sdiff (Finset.subset_univ ({x, y} : Finset (Site l))), hpair, mul_one]
    refine Finset.prod_congr rfl fun z hz => ?_
    rw [ite_eq_right]
    simpa using (Finset.mem_sdiff.1 hz).2
  have h2 : (∏ z ∈ {x, y}, gaussianReal 0 1 (s z)) =
      gaussianReal 0 1 (s x) * gaussianReal 0 1 (if x = y then Set.univ else s y) := by
    split_ifs with h
    · subst h
      simp
    · rw [Finset.prod_pair h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h1, ← h2, Finset.prod_sdiff (Finset.subset_univ _)]

/-- Resampling the two coordinates at `x, y` preserves the law of the potential: for measurable
`g ≥ 0`, `E g = E_ω E_t g(resampleTwo ω x y t)` with `t` standard Gaussian in `ℝ²`. -/
theorem lintegral_resampleTwo (x y : Site l) {g : (Site l → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ t, g (resampleTwo ω x y t) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
        ∂noiseLaw l = ∫⁻ ω, g ω ∂noiseLaw l := by
  have hm := pair_measurable_resample (l := l) x y
  conv_rhs => rw [← pair_map_resample x y]
  rw [lintegral_map hg hm]
  exact (lintegral_prod _ (hg.comp hm).aemeasurable).symm

/-! ### One Gaussian variable -/

/-- The integral of `|u|^{-w}` over `(-1, 1]`. -/
private lemma pair_lintegral_window {w : ℝ} (hw1 : w < 1) :
    ∫⁻ u in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (|u| ^ (-w)) =
      ENNReal.ofReal (2 / (1 - w)) := by
  have hpos : IntervalIntegrable (fun u : ℝ => |u| ^ (-w)) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -w)).congr
      fun u hu => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    simp only [abs_of_pos hu.1]
  have hneg : IntervalIntegrable (fun u : ℝ => |u| ^ (-w)) volume (-1) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (by simp)).1 hpos
    simpa only [abs_neg, neg_zero] using h.symm
  have h01 : ∫ u in (0 : ℝ)..1, |u| ^ (-w) = 1 / (1 - w) := by
    have hcongr : ∫ u in (0 : ℝ)..1, |u| ^ (-w) = ∫ u in (0 : ℝ)..1, u ^ (-w) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [abs_of_nonneg hu.1]
    rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith : -w + 1 ≠ 0)]
    ring
  have h10 : ∫ u in (-1 : ℝ)..0, |u| ^ (-w) = 1 / (1 - w) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ => |u| ^ (-w))
    simp only [abs_neg, neg_zero] at h
    rw [← h, h01]
  have hI := hneg.trans hpos
  have htot : ∫ u in Set.Ioc (-1 : ℝ) 1, |u| ^ (-w) = 2 / (1 - w) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hneg hpos, h10, h01]
    ring
  rw [← htot]
  exact (ofReal_integral_eq_lintegral_ofReal hI.1
    (Eventually.of_forall fun u => Real.rpow_nonneg (abs_nonneg u) _)).symm

/-- The second moment of `1 + |t|` in the standard Gaussian law is at most four. -/
private lemma pair_lintegral_weight :
    ∫⁻ t, ENNReal.ofReal (2 * (1 + t ^ 2)) ∂gaussianReal 0 1 = ENNReal.ofReal 4 := by
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at h
    simpa using h
  have hint : Integrable (fun t : ℝ => 2 * (1 + t ^ 2)) (gaussianReal 0 1) :=
    ((integrable_const 1).add hsq).const_mul 2
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => by positivity)]
  congr 1
  rw [integral_const_mul, integral_add (integrable_const 1) hsq, h2]
  norm_num

/-- A pole of order `w < 1` in a standard Gaussian variable, with the weight `(1 + |t|)^2`,
has a mean bounded uniformly in the position of the pole. -/
private lemma pair_gaussian_weight {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (μ : ℝ) :
    ∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ 2 * |t + μ| ^ (-w)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (4 + 4 / (1 - w)) := by
  have h1w : 0 < 1 - w := by linarith
  set g : ℝ → ENNReal :=
    (Set.Ioc (-1 : ℝ) 1).indicator fun u => ENNReal.ofReal (|u| ^ (-w)) with hg
  have hgm : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have hsq : ∀ t : ℝ, (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := fun t => by
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hpt : ∀ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 2 * |t + μ| ^ (-w)) ≤
      ENNReal.ofReal (2 * (1 + t ^ 2)) + ENNReal.ofReal ((1 + |t|) ^ 2) * g (t + μ) := by
    intro t
    by_cases h : t + μ ∈ Set.Ioc (-1 : ℝ) 1
    · rw [hg, Set.indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity)]
      exact le_add_self
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      have habs : 1 ≤ |t + μ| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
        rcases h with h | h
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl h.le)
      have hle : |t + μ| ^ (-w) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos habs (by linarith)
      calc (1 + |t|) ^ 2 * |t + μ| ^ (-w) ≤ (1 + |t|) ^ 2 * 1 := by gcongr
        _ ≤ 2 * (1 + t ^ 2) := by rw [mul_one]; exact hsq t
  have hdens : ∀ t : ℝ, gaussianPDF 0 1 t * ENNReal.ofReal ((1 + |t|) ^ 2) ≤ 2 := by
    intro t
    have hreal : gaussianPDFReal 0 1 t * (1 + |t|) ^ 2 ≤ 2 := by
      have hsqrt : 2 ≤ Real.sqrt (2 * Real.pi) := by
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [Real.two_le_pi]
      have hexp : (1 + |t|) ^ 2 ≤ 4 * Real.exp (t ^ 2 / 2) := by
        have := Real.add_one_le_exp (t ^ 2 / 2)
        nlinarith [hsq t]
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hsqrt
      have hone : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
      have hpdf : gaussianPDFReal 0 1 t =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
        simp [gaussianPDFReal]
      rw [hpdf]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) * (1 + |t|) ^ 2
          ≤ 2⁻¹ * Real.exp (-t ^ 2 / 2) * (4 * Real.exp (t ^ 2 / 2)) := by gcongr
        _ = 2 * (Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2)) := by ring
        _ = 2 := by rw [hone, mul_one]
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmeas : Measurable fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ 2) * g (t + μ) :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal ((1 + |t|) ^ 2)).mul
      (hgm.comp (measurable_add_const μ))
  have hsecond : ∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ 2) * g (t + μ) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (4 / (1 - w)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas]
    have hle : ∀ t : ℝ, (gaussianPDF 0 1 * fun t =>
        ENNReal.ofReal ((1 + |t|) ^ 2) * g (t + μ)) t ≤ 2 * g (t + μ) := by
      intro t
      rw [Pi.mul_apply, ← mul_assoc]
      exact mul_le_mul' (hdens t) le_rfl
    refine (lintegral_mono hle).trans_eq ?_
    rw [lintegral_const_mul 2 (f := fun t => g (t + μ)) (hgm.comp (measurable_add_const μ)),
      lintegral_add_right_eq_self g μ, hg, lintegral_indicator measurableSet_Ioc,
      pair_lintegral_window hw1, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (by fun_prop), pair_lintegral_weight,
    ENNReal.ofReal_add (by norm_num) (div_nonneg (by norm_num) h1w.le)]
  exact add_le_add le_rfl hsecond

/-- The negative moment of order `w < 1` of a Gaussian of variance `1/M` shifted by any real
number is at most a constant times `M^{w/2}`. -/
private lemma pair_gaussian_pole {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) {M : ℝ} (hM : 0 < M)
    (c : ℝ) :
    ∫⁻ t, ENNReal.ofReal (|t / Real.sqrt M + c| ^ (-w)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (M ^ (w / 2) * (4 + 4 / (1 - w))) := by
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hpow : Real.sqrt M ^ w = M ^ (w / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le]
    ring_nf
  have heq : ∀ t : ℝ, |t / Real.sqrt M + c| ^ (-w) =
      M ^ (w / 2) * |t + c * Real.sqrt M| ^ (-w) := by
    intro t
    have : t / Real.sqrt M + c = (t + c * Real.sqrt M) / Real.sqrt M := by
      field_simp
    rw [this, abs_div, abs_of_pos hsM, Real.div_rpow (abs_nonneg _) hsM.le,
      Real.rpow_neg hsM.le, div_inv_eq_mul, hpow, mul_comm]
  simp_rw [heq, ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ?_
  refine (lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_).trans
    (pair_gaussian_weight hw0 hw1 (c * Real.sqrt M))
  refine le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (one_le_pow₀ ?_)
  linarith [abs_nonneg t]

/-! ### The inverse of a `2 × 2` block with Gaussian diagonal -/

/-- The fractional power of the entrywise norm of the inverse of a real symmetric `2 × 2`
matrix is controlled by the two ratios of diagonal entry to determinant and the determinant. -/
private lemma pair_block_rpow {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (a b q : ℝ) :
    pairNorm ((!![a, q; q, b]⁻¹).map Complex.ofRealHom) ^ v ≤
      2 * |b / (a * b - q ^ 2)| ^ v + 2 * |a / (a * b - q ^ 2)| ^ v +
        2 * |a * b - q ^ 2| ^ (-(v / 2)) := by
  set D := a * b - q ^ 2 with hD
  have hinv : !![a, q; q, b]⁻¹ = D⁻¹ • !![b, -q; -q, a] := by
    rw [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv', hD, sq]
  have hn : pairNorm ((!![a, q; q, b]⁻¹).map Complex.ofRealHom) =
      |b / D| + |q / D| + (|q / D| + |a / D|) := by
    rw [hinv]
    simp [pairNorm, Fin.sum_univ_two, div_eq_inv_mul, abs_mul]
  have hsub : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ v ≤ s ^ v + t ^ v := fun s t hs ht =>
    Real.rpow_add_le_add_rpow hs ht hv0.le hv1
  have hfour : pairNorm ((!![a, q; q, b]⁻¹).map Complex.ofRealHom) ^ v ≤
      |b / D| ^ v + |q / D| ^ v + (|q / D| ^ v + |a / D| ^ v) := by
    rw [hn]
    refine (hsub _ _ (by positivity) (by positivity)).trans (add_le_add ?_ ?_)
    · exact hsub _ _ (abs_nonneg _) (abs_nonneg _)
    · exact hsub _ _ (abs_nonneg _) (abs_nonneg _)
  have hoff : |q / D| ^ v ≤ (|b / D| ^ v + |a / D| ^ v) / 2 + |D| ^ (-(v / 2)) := by
    rcases eq_or_ne D 0 with h0 | h0
    · rw [h0]
      simp only [div_zero, abs_zero, Real.zero_rpow hv0.ne']
      positivity
    have hsq : |q / D| ^ 2 ≤ |b / D| * |a / D| + |D|⁻¹ := by
      have hid : (q / D) ^ 2 = (b / D) * (a / D) - D⁻¹ := by
        field_simp
        rw [hD]
        ring
      rw [sq_abs, hid, ← abs_mul, ← abs_inv]
      exact (sub_le_sub (le_abs_self _) (neg_abs_le _)).trans_eq (sub_neg_eq_add _ _)
    have hhalf : ∀ s : ℝ, 0 ≤ s → s ^ v = (s ^ 2) ^ (v / 2) := fun s hs => by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs]
      congr 1
      push_cast
      ring
    have hsqrt : ∀ s : ℝ, 0 ≤ s → (s ^ (v / 2)) ^ 2 = s ^ v := fun s hs => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
      congr 1
      push_cast
      ring
    calc |q / D| ^ v = (|q / D| ^ 2) ^ (v / 2) := hhalf _ (abs_nonneg _)
      _ ≤ (|b / D| * |a / D| + |D|⁻¹) ^ (v / 2) :=
          Real.rpow_le_rpow (by positivity) hsq (by positivity)
      _ ≤ (|b / D| * |a / D|) ^ (v / 2) + (|D|⁻¹) ^ (v / 2) :=
          Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
            (by linarith)
      _ ≤ (|b / D| ^ v + |a / D| ^ v) / 2 + |D| ^ (-(v / 2)) := by
          refine add_le_add ?_ (le_of_eq ?_)
          · rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← hsqrt _ (abs_nonneg (b / D)),
              ← hsqrt _ (abs_nonneg (a / D))]
            nlinarith [sq_nonneg (|b / D| ^ (v / 2) - |a / D| ^ (v / 2))]
          · rw [Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
  linarith

/-- A diagonal entry over the determinant is at most the reciprocal of one shifted entry. -/
private lemma pair_ratio_le_pole {v : ℝ} (hv0 : 0 < v) (a b q : ℝ) :
    |b / (a * b - q ^ 2)| ^ v ≤ |a - q ^ 2 / b| ^ (-v) := by
  rcases eq_or_ne b 0 with hb | hb
  · rw [hb, zero_div, abs_zero, Real.zero_rpow hv0.ne']
    exact Real.rpow_nonneg (abs_nonneg _) _
  have h : b / (a * b - q ^ 2) = (a - q ^ 2 / b)⁻¹ := by
    have : a * b - q ^ 2 = b * (a - q ^ 2 / b) := by
      field_simp
    rw [this, div_mul_cancel_left₀ hb]
  rw [h, abs_inv, Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]

/-- The determinant of a shifted `2 × 2` matrix factors through one diagonal entry. -/
private lemma pair_det_rpow {w : ℝ} {b : ℝ} (hb : b ≠ 0) (a q : ℝ) :
    |a * b - q ^ 2| ^ w = |b| ^ w * |a - q ^ 2 / b| ^ w := by
  have : a * b - q ^ 2 = b * (a - q ^ 2 / b) := by
    field_simp
  rw [this, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- A function of the two resampled values is integrated as an iterated integral. -/
private lemma pair_lintegral_two {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ t : Fin 2 → ℝ, f (t 0, t 1) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) =
      ∫⁻ z, f z ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
  (measurePreserving_finTwoArrow (gaussianReal 0 1)).lintegral_comp hf

/-- The fractional moment of the inverse of a real symmetric `2 × 2` matrix whose two diagonal
entries carry independent Gaussians of variance `1/M`. -/
private lemma pair_two_integral {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) {M : ℝ} (hM : 0 < M)
    (p q r : ℝ) :
    ∫⁻ t : Fin 2 → ℝ, ENNReal.ofReal
        (pairNorm ((!![t 0 / Real.sqrt M + p, q; q, t 1 / Real.sqrt M + r]⁻¹).map
          Complex.ofRealHom) ^ v) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ≤
      ENNReal.ofReal
        ((4 * (4 + 4 / (1 - v)) + 2 * (4 + 4 / (1 - v / 2)) ^ 2) * M ^ (v / 2)) := by
  have h1v : 0 < 1 - v := by linarith
  have h1v2 : 0 < 1 - v / 2 := by linarith
  set A := 4 + 4 / (1 - v) with hA
  set B := 4 + 4 / (1 - v / 2) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set a : ℝ → ℝ := fun s => s / Real.sqrt M + p with ha
  set b : ℝ → ℝ := fun s => s / Real.sqrt M + r with hb
  have ham : Measurable a := by fun_prop
  have hbm : Measurable b := by fun_prop
  set f₁ : ℝ × ℝ → ENNReal := fun z =>
    ENNReal.ofReal (|a z.1 - q ^ 2 / b z.2| ^ (-v)) with hf₁
  set f₂ : ℝ × ℝ → ENNReal := fun z =>
    ENNReal.ofReal (|b z.2 - q ^ 2 / a z.1| ^ (-v)) with hf₂
  set f₃ : ℝ × ℝ → ENNReal := fun z =>
    ENNReal.ofReal (|a z.1 * b z.2 - q ^ 2| ^ (-(v / 2))) with hf₃
  have hm₁ : Measurable f₁ := by fun_prop
  have hm₂ : Measurable f₂ := by fun_prop
  have hm₃ : Measurable f₃ := by fun_prop
  -- the three iterated integrals
  have hpole : ∀ (w : ℝ), 0 ≤ w → w < 1 → ∀ c k : ℝ,
      ∫⁻ s, ENNReal.ofReal (|s / Real.sqrt M + c - k| ^ (-w)) ∂gaussianReal 0 1 ≤
        ENNReal.ofReal (M ^ (w / 2) * (4 + 4 / (1 - w))) := by
    intro w hw0 hw1 c k
    simp_rw [add_sub_assoc]
    exact pair_gaussian_pole hw0 hw1 hM (c - k)
  have hI₁ : ∫⁻ z, f₁ z ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
      ENNReal.ofReal (M ^ (v / 2) * A) := by
    rw [lintegral_prod_symm _ hm₁.aemeasurable]
    refine (lintegral_mono fun s => hpole v hv0.le hv1 p (q ^ 2 / b s)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hI₂ : ∫⁻ z, f₂ z ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
      ENNReal.ofReal (M ^ (v / 2) * A) := by
    rw [lintegral_prod _ hm₂.aemeasurable]
    refine (lintegral_mono fun s => hpole v hv0.le hv1 r (q ^ 2 / a s)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hI₃ : ∫⁻ z, f₃ z ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
      ENNReal.ofReal (M ^ (v / 2) * B ^ 2) := by
    rw [lintegral_prod_symm _ hm₃.aemeasurable]
    have hMv : 0 ≤ M ^ (v / 2 / 2) * B := by positivity
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hae : ∀ᵐ s ∂gaussianReal 0 1, ∫⁻ u, f₃ (u, s) ∂gaussianReal 0 1 ≤
        ENNReal.ofReal (|b s| ^ (-(v / 2))) * ENNReal.ofReal (M ^ (v / 2 / 2) * B) := by
      filter_upwards [Measure.ae_ne (gaussianReal 0 1) (-r * Real.sqrt M)] with s hs
      have hbs : b s ≠ 0 := by
        intro h
        apply hs
        have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
        have : s / Real.sqrt M = -r := eq_neg_of_add_eq_zero_left h
        rwa [div_eq_iff hsM] at this
      have hsplit : ∀ u, f₃ (u, s) = ENNReal.ofReal (|b s| ^ (-(v / 2))) *
          ENNReal.ofReal (|a u - q ^ 2 / b s| ^ (-(v / 2))) := fun u => by
        rw [hf₃, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
        exact congrArg ENNReal.ofReal (pair_det_rpow hbs (a u) q)
      simp_rw [hsplit]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl
        (hpole (v / 2) (by linarith) (by linarith) p (q ^ 2 / b s))
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' (pair_gaussian_pole (w := v / 2) (by linarith) (by linarith) hM r)
      le_rfl).trans_eq ?_
    rw [← hB, ← ENNReal.ofReal_mul hMv]
    congr 1
    have hMM : M ^ (v / 2 / 2) * M ^ (v / 2 / 2) = M ^ (v / 2) := by
      rw [← Real.rpow_add hM, add_halves]
    rw [← hMM]
    ring
  have hpt : ∀ t : Fin 2 → ℝ, ENNReal.ofReal
      (pairNorm ((!![a (t 0), q; q, b (t 1)]⁻¹).map Complex.ofRealHom) ^ v) ≤
        2 * f₁ (t 0, t 1) + 2 * f₂ (t 0, t 1) + 2 * f₃ (t 0, t 1) := by
    intro t
    have h₁ := pair_ratio_le_pole hv0 (a (t 0)) (b (t 1)) q
    have h₂ := pair_ratio_le_pole hv0 (b (t 1)) (a (t 0)) q
    rw [mul_comm (b (t 1))] at h₂
    refine (ENNReal.ofReal_le_ofReal
      ((pair_block_rpow hv0 hv1.le (a (t 0)) (b (t 1)) q).trans
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ zero_le_two)
          (mul_le_mul_of_nonneg_left h₂ zero_le_two)) le_rfl))).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine (lintegral_mono hpt).trans ?_
  have hsum : Measurable fun z => 2 * f₁ z + 2 * f₂ z + 2 * f₃ z := by fun_prop
  rw [pair_lintegral_two hsum,
    lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul 2 hm₁, lintegral_const_mul 2 hm₂, lintegral_const_mul 2 hm₃]
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl hI₁) (mul_le_mul' le_rfl hI₂))
    (mul_le_mul' le_rfl hI₃)).trans_eq ?_
  have hMv : 0 ≤ M ^ (v / 2) := Real.rpow_nonneg hM.le _
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ### The Schur complement of the resampled sites -/

/-- Schur complement formula for the block of the inverse on the first summand, for a
perturbation supported on the diagonal of that summand. -/
private lemma pair_schur {ι n m : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ⊕ m ≃ ι) (P : Matrix ι ι ℝ) (d : ι → ℝ) (d₁ : n → ℝ)
    (hd₁ : ∀ a, d (e (Sum.inl a)) = d₁ a) (hd₂ : ∀ r, d (e (Sum.inr r)) = 0)
    (hD : (P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det ≠ 0)
    (K : Matrix n n ℝ)
    (hK : K = P.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) -
      P.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) * (P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *
        P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl))
    (hdet : (K + diagonal d₁).det ≠ 0) :
    (P + diagonal d).det ≠ 0 ∧
      ∀ a b, (P + diagonal d)⁻¹ (e (Sum.inl a)) (e (Sum.inl b)) =
        (K + diagonal d₁)⁻¹ a b := by
  set P11 := P.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) with h11
  set P12 := P.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) with h12
  set P21 := P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) with h21
  set P22 := P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) with h22
  set A := P11 + diagonal d₁ with hA
  have hblock : (P + diagonal d).submatrix e e = fromBlocks A P12 P21 P22 := by
    ext (a | a) (b | b)
    · simp [hA, h11, diagonal_apply, hd₁]
    · simp [h12]
    · simp [h21]
    · simp [h22, diagonal_apply, hd₂]
  have hS : A - P12 * P22⁻¹ * P21 = K + diagonal d₁ := by
    rw [hA, hK]
    abel
  let _ := invertibleOfIsUnitDet P22 (isUnit_iff_ne_zero.2 hD)
  have hS' : IsUnit (A - P12 * ⅟P22 * P21).det := by
    rw [invOf_eq_nonsing_inv, hS]
    exact isUnit_iff_ne_zero.2 hdet
  let _ := invertibleOfIsUnitDet _ hS'
  let _ := fromBlocks₂₂Invertible A P12 P21 P22
  constructor
  · rw [← det_submatrix_equiv_self e, hblock, det_fromBlocks₂₂, invOf_eq_nonsing_inv, hS]
    exact mul_ne_zero hD hdet
  · intro a b
    have h1 : (fromBlocks A P12 P21 P22)⁻¹ = (P + diagonal d)⁻¹.submatrix e e := by
      rw [← hblock, inv_submatrix_equiv]
    have h2 : (fromBlocks A P12 P21 P22)⁻¹.toBlocks₁₁ = (K + diagonal d₁)⁻¹ := by
      rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₂₂_eq, toBlocks_fromBlocks₁₁,
        invOf_eq_nonsing_inv, invOf_eq_nonsing_inv, hS]
    rw [← h2, h1]
    rfl

/-- The pencil is the complexification of a real matrix. -/
private lemma pair_pencil_real (M E : ℝ) (ω : Site l → ℝ) :
    pencil M E ω = ((hopping l).map Complex.re - E • 1 +
      diagonal fun z => ω z / Real.sqrt M).map Complex.ofRealHom := by
  ext i j
  have him : (hopping l i j).im = 0 := by
    simp only [hopping, Matrix.of_apply, Complex.add_im, apply_ite Complex.im, Complex.one_im,
      Complex.zero_im, ite_self, add_zero]
  have hre : (((hopping l i j).re : ℝ) : ℂ) = hopping l i j :=
    Complex.ext (by simp) (by simp [him])
  by_cases h : i = j
  · subst h
    simp [pencil, hamiltonian, hre]
    ring
  · simp [pencil, hamiltonian, hre, h]

/-- The real matrix of the pencil is symmetric. -/
private lemma pair_pencil_transpose (E : ℝ) (d : Site l → ℝ) :
    ((hopping l).map Complex.re - E • 1 + diagonal d)ᵀ =
      (hopping l).map Complex.re - E • 1 + diagonal d := by
  have h : ((hopping l).map Complex.re)ᵀ = (hopping l).map Complex.re := by
    ext i j
    rw [transpose_apply, map_apply, map_apply, ← hopping_isHermitian.apply i j,
      Complex.star_def, Complex.conj_re]
  rw [transpose_add, transpose_sub, transpose_smul, transpose_one, diagonal_transpose, h]

/-- For almost every potential, the pencil restricted to a set of sites is invertible. -/
private lemma pair_ae_exterior {M : ℝ} (hM : 0 < M) (E : ℝ) (p : Site l → Prop)
    [DecidablePred p] :
    ∀ᵐ ω ∂noiseLaw l,
      (((hopping l).map Complex.re - E • 1 + diagonal fun z => ω z / Real.sqrt M).submatrix
        (Subtype.val : {z // p z} → Site l) Subtype.val).det ≠ 0 := by
  have hc : (Real.sqrt M)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hM).ne'
  have hpi : MeasurePreserving (fun (ω : Site l → ℝ) (z : {z // p z}) => ω z.val) (noiseLaw l)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_fst.comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Site l => gaussianReal 0 1) p)
  have h := finite_ae_isUnit_det ((hopping l - (E : ℂ) • 1).submatrix
    (Subtype.val : {z // p z} → Site l) Subtype.val) hc
  filter_upwards [hpi.quasiMeasurePreserving.ae h] with ω hω h0
  refine hω.ne_zero ?_
  have heq : (hopping l - (E : ℂ) • 1).submatrix
        (Subtype.val : {z // p z} → Site l) Subtype.val +
        diagonal (fun x : {z // p z} => ((((Real.sqrt M)⁻¹ * ω x.val : ℝ)) : ℂ)) =
      (pencil M E ω).submatrix Subtype.val Subtype.val := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [pencil, hamiltonian, div_eq_inv_mul]
      ring
    · have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [pencil, hamiltonian, hij, hij']
  rw [heq, pair_pencil_real, submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0,
    map_zero]

/-- On a good exterior, the block of the resolvent on the resampled sites is the inverse of a
real symmetric Schur complement shifted by the two resampled values. -/
private lemma pair_reduction {n : Type*} [Fintype n] [DecidableEq n] (M E : ℝ) (x y : Site l)
    (e : n ⊕ {z // z ≠ x ∧ z ≠ y} ≃ Site l) (he : ∀ r, e (Sum.inr r) = r.val)
    (τ : n → Fin 2) (ω : Site l → ℝ)
    (hτ : ∀ (ω' : Site l → ℝ) t a, resampleTwo ω' x y t (e (Sum.inl a)) = t (τ a))
    (hD : (((hopping l).map Complex.re - E • 1 + diagonal fun z => ω z / Real.sqrt M).submatrix
      (Subtype.val : {z // z ≠ x ∧ z ≠ y} → Site l) Subtype.val).det ≠ 0) :
    ∃ K : Matrix n n ℝ, Kᵀ = K ∧ ∀ t : Fin 2 → ℝ,
      (K + diagonal fun a => t (τ a) / Real.sqrt M).det ≠ 0 →
        IsUnit (pencil M E (resampleTwo ω x y t)).det ∧
        ∀ a b, (pencil M E (resampleTwo ω x y t))⁻¹ (e (Sum.inl a)) (e (Sum.inl b)) =
          (((K + diagonal fun a => t (τ a) / Real.sqrt M)⁻¹ a b : ℝ) : ℂ) := by
  set ω₀ := resampleTwo ω x y 0 with hω₀
  set P := (hopping l).map Complex.re - E • 1 + diagonal fun z => ω₀ z / Real.sqrt M with hP
  have hsymm : Pᵀ = P := pair_pencil_transpose E _
  have hext : ∀ (t : Fin 2 → ℝ) (r : {z // z ≠ x ∧ z ≠ y}),
      resampleTwo ω x y t r.val = ω r.val := fun t r => by
    simp [resampleTwo, r.property.1, r.property.2]
  have h22 : P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) =
      (((hopping l).map Complex.re - E • 1 + diagonal fun z => ω z / Real.sqrt M).submatrix
        Subtype.val Subtype.val).submatrix id id := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hP, hω₀, he, hext]
    · have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hP, he, hij']
  have hD' : (P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det ≠ 0 := by
    rw [h22, submatrix_id_id]
    exact hD
  refine ⟨P.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) -
    P.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) * (P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *
      P.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl), ?_, fun t ht => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_nonsing_inv,
      transpose_submatrix, transpose_submatrix, transpose_submatrix, transpose_submatrix,
      hsymm, Matrix.mul_assoc]
  set d : Site l → ℝ := fun z => (resampleTwo ω x y t z - ω₀ z) / Real.sqrt M with hd
  have hreal : (hopping l).map Complex.re - E • 1 +
      diagonal (fun z => resampleTwo ω x y t z / Real.sqrt M) = P + diagonal d := by
    rw [hP, add_assoc, diagonal_add]
    congr 2
    funext z
    rw [hd]
    ring
  have hd₁ : ∀ a, d (e (Sum.inl a)) = t (τ a) / Real.sqrt M := fun a => by
    simp [hd, hω₀, hτ]
  have hd₂ : ∀ r, d (e (Sum.inr r)) = 0 := fun r => by
    simp [hd, hω₀, he, hext]
  obtain ⟨hdet, hinv⟩ := pair_schur e P d _ hd₁ hd₂ hD' _ rfl ht
  have hpen : pencil M E (resampleTwo ω x y t) = (P + diagonal d).map Complex.ofRealHom := by
    rw [pair_pencil_real, hreal]
  refine ⟨?_, fun a b => ?_⟩
  · rw [hpen, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnit_iff_ne_zero.2 hdet).map _
  · have hmap : ((P + diagonal d).map Complex.ofRealHom)⁻¹ =
        (P + diagonal d)⁻¹.map Complex.ofRealHom := by
      refine inv_eq_right_inv ?_
      rw [← Matrix.map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hpen, hmap, map_apply, hinv a b]
    rfl

/-! ### The fractional moment of the pair block -/

/-- (46.17) [eq:KC18] on a good exterior, for two distinct sites. -/
private lemma pair_fracMoment_ne {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) {M : ℝ} (hM : 0 < M)
    (E : ℝ) {x y : Site l} (hxy : x ≠ y) (ω : Site l → ℝ)
    (hD : (((hopping l).map Complex.re - E • 1 + diagonal fun z => ω z / Real.sqrt M).submatrix
      (Subtype.val : {z // z ≠ x ∧ z ≠ y} → Site l) Subtype.val).det ≠ 0) :
    (∀ᵐ t ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1),
        IsUnit (pencil M E (resampleTwo ω x y t)).det) ∧
      ∫⁻ t, ENNReal.ofReal (pairNorm (pairBlock M E x y (resampleTwo ω x y t)) ^ v)
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ≤
        ENNReal.ofReal
          ((4 * (4 + 4 / (1 - v)) + 2 * (4 + 4 / (1 - v / 2)) ^ 2) * M ^ (v / 2)) := by
  have hbij : Function.Bijective (Sum.elim ![x, y]
      (Subtype.val : {z // z ≠ x ∧ z ≠ y} → Site l)) := by
    constructor
    · rintro (a | a) (b | b) h
      · fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
      · fin_cases a
        · exact absurd (Eq.symm h) b.property.1
        · exact absurd (Eq.symm h) b.property.2
      · fin_cases b
        · exact absurd h a.property.1
        · exact absurd h a.property.2
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro z
      by_cases hx : z = x
      · exact ⟨Sum.inl 0, by simp [hx]⟩
      by_cases hy : z = y
      · exact ⟨Sum.inl 1, by simp [hy]⟩
      exact ⟨Sum.inr ⟨z, hx, hy⟩, rfl⟩
  have hτ : ∀ (ω' : Site l → ℝ) (t : Fin 2 → ℝ) (a : Fin 2),
      resampleTwo ω' x y t (Equiv.ofBijective _ hbij (Sum.inl a)) = t a := fun ω' t a => by
    fin_cases a <;> simp [resampleTwo, Ne.symm hxy]
  obtain ⟨K, hKsymm, hK⟩ := pair_reduction M E x y (Equiv.ofBijective _ hbij)
    (fun r => rfl) (fun a => a) ω hτ hD
  have h10 : K 1 0 = K 0 1 := congrFun (congrFun hKsymm 0) 1
  have hmat : ∀ t : Fin 2 → ℝ, (K + diagonal fun a => t a / Real.sqrt M) =
      !![t 0 / Real.sqrt M + K 0 0, K 0 1; K 0 1, t 1 / Real.sqrt M + K 1 1] := by
    intro t
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h10, add_comm]
  have hae : ∀ᵐ t ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1),
      (K + diagonal fun a => t a / Real.sqrt M).det ≠ 0 := by
    have hc : (Real.sqrt M)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hM).ne'
    filter_upwards [finite_ae_isUnit_det (K.map Complex.ofRealHom) hc] with t ht h0
    refine ht.ne_zero ?_
    have heq : K.map Complex.ofRealHom +
          diagonal (fun a => ((((Real.sqrt M)⁻¹ * t a : ℝ)) : ℂ)) =
        (K + diagonal fun a => t a / Real.sqrt M).map Complex.ofRealHom := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [div_eq_inv_mul]
      · simp [hab]
    rw [heq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with t ht using (hK t ht).1
  refine le_trans (lintegral_mono_ae ?_) (pair_two_integral hv0 hv1 hM (K 0 0) (K 0 1) (K 1 1))
  filter_upwards [hae] with t ht
  have hblock : pairBlock M E x y (resampleTwo ω x y t) =
      (!![t 0 / Real.sqrt M + K 0 0, K 0 1;
        K 0 1, t 1 / Real.sqrt M + K 1 1]⁻¹).map Complex.ofRealHom := by
    ext a b
    rw [← hmat t]
    exact (hK t ht).2 a b
  rw [hblock]

/-- (46.17) [eq:KC18] on a good exterior, for a repeated site. -/
private lemma pair_fracMoment_eq {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) {M : ℝ} (hM : 0 < M)
    (E : ℝ) (x : Site l) (ω : Site l → ℝ)
    (hD : (((hopping l).map Complex.re - E • 1 + diagonal fun z => ω z / Real.sqrt M).submatrix
      (Subtype.val : {z // z ≠ x ∧ z ≠ x} → Site l) Subtype.val).det ≠ 0) :
    (∀ᵐ t ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1),
        IsUnit (pencil M E (resampleTwo ω x x t)).det) ∧
      ∫⁻ t, ENNReal.ofReal (pairNorm (pairBlock M E x x (resampleTwo ω x x t)) ^ v)
          ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ≤
        ENNReal.ofReal (4 * (4 + 4 / (1 - v)) * M ^ (v / 2)) := by
  have hbij : Function.Bijective (Sum.elim (fun _ : Fin 1 => x)
      (Subtype.val : {z // z ≠ x ∧ z ≠ x} → Site l)) := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      · exact absurd (Eq.symm h) b.property.1
      · exact absurd h a.property.1
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro z
      by_cases hx : z = x
      · exact ⟨Sum.inl 0, by simp [hx]⟩
      exact ⟨Sum.inr ⟨z, hx, hx⟩, rfl⟩
  have hτ : ∀ (ω' : Site l → ℝ) (t : Fin 2 → ℝ) (a : Fin 1),
      resampleTwo ω' x x t (Equiv.ofBijective _ hbij (Sum.inl a)) = t 0 := fun ω' t a => by
    simp [resampleTwo]
  obtain ⟨K, _, hK⟩ := pair_reduction M E x x (Equiv.ofBijective _ hbij)
    (fun r => rfl) (fun _ => 0) ω hτ hD
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have hdet : ∀ t : Fin 2 → ℝ, (K + diagonal fun _ : Fin 1 => t 0 / Real.sqrt M).det =
      t 0 / Real.sqrt M + K 0 0 := by
    intro t
    simp [add_comm]
  have hae : ∀ᵐ t ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1),
      (K + diagonal fun _ : Fin 1 => t 0 / Real.sqrt M).det ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin 2 => gaussianReal 0 1) 0
      (-K 0 0 * Real.sqrt M)] with t ht h0
    rw [hdet] at h0
    have : t 0 / Real.sqrt M = -K 0 0 := eq_neg_of_add_eq_zero_left h0
    exact ht ((div_eq_iff hsM).1 this)
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with t ht using (hK t ht).1
  have hC : 0 ≤ 4 + 4 / (1 - v) := by
    have : 0 < 1 - v := by linarith
    positivity
  have hpt : ∀ᵐ t ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1),
      ENNReal.ofReal (pairNorm (pairBlock M E x x (resampleTwo ω x x t)) ^ v) ≤
        4 * ENNReal.ofReal (|t 0 / Real.sqrt M + K 0 0| ^ (-v)) := by
    filter_upwards [hae] with t ht
    set g : ℝ := (t 0 / Real.sqrt M + K 0 0)⁻¹ with hg
    have hentry : ∀ a b, pairBlock M E x x (resampleTwo ω x x t) a b = (g : ℂ) := by
      intro a b
      have hx : ∀ c : Fin 2, ![x, x] c = Equiv.ofBijective _ hbij (Sum.inl 0) := fun c => by
        fin_cases c <;> rfl
      have hinv : (K + diagonal fun _ : Fin 1 => t 0 / Real.sqrt M)⁻¹ 0 0 = g := by
        rw [Matrix.inv_def, hdet, adjugate_fin_one, Ring.inverse_eq_inv']
        simp [hg]
      rw [← hinv]
      simp only [pairBlock, of_apply, hx]
      exact (hK t ht).2 0 0
    have hn : pairNorm (pairBlock M E x x (resampleTwo ω x x t)) = 4 * |g| := by
      simp only [pairNorm, hentry, Complex.norm_real, Real.norm_eq_abs, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    have h4 : (4 : ℝ) ^ v ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hv1.le
    have hgv : |g| ^ v = |t 0 / Real.sqrt M + K 0 0| ^ (-v) := by
      rw [hg, abs_inv, Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
    rw [hn, Real.mul_rpow (by norm_num) (abs_nonneg _), hgv, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (|s / Real.sqrt M + K 0 0| ^ (-v)) := by
    fun_prop
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top),
    (measurePreserving_eval (μ := fun _ : Fin 2 => gaussianReal 0 1) 0).lintegral_comp hm]
  refine (mul_le_mul' le_rfl (pair_gaussian_pole hv0.le hv1 hM (K 0 0))).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- (46.17) [eq:KC18] on every torus: for `0 < v < 1` there is `C_v` such that, for every
`M > 0`, real `E`, side `l`, sites `x, y` and almost every exterior configuration, the pencil
is invertible for almost every pair of values at `x, y`, and the conditional mean of
`pairNorm(F)^v` over these values is at most `C_v M^{v/2}`. -/
theorem pair_fracMoment {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ (E : ℝ) (l : ℕ) [NeZero l] (x y : Site l),
      ∀ᵐ ω ∂noiseLaw l,
        (∀ᵐ t ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1),
          IsUnit (pencil M E (resampleTwo ω x y t)).det) ∧
        ∫⁻ t, ENNReal.ofReal (pairNorm (pairBlock M E x y (resampleTwo ω x y t)) ^ v)
            ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) ≤
          ENNReal.ofReal (C * M ^ (v / 2)) := by
  have h1v : 0 < 1 - v := by linarith
  have h1v2 : 0 < 1 - v / 2 := by linarith
  refine ⟨4 * (4 + 4 / (1 - v)) + 2 * (4 + 4 / (1 - v / 2)) ^ 2, by positivity, ?_⟩
  intro M hM E l _ x y
  filter_upwards [pair_ae_exterior (l := l) hM E (fun z => z ≠ x ∧ z ≠ y)] with ω hω
  rcases eq_or_ne x y with hxy | hxy
  · subst hxy
    obtain ⟨hunit, hbound⟩ := pair_fracMoment_eq hv0 hv1 hM E x ω hω
    refine ⟨hunit, hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg hM.le _)
  · exact pair_fracMoment_ne hv0 hv1 hM E hxy ω hω

/-! ### The one-variable comparison -/

/-- The negative moment of order `r < 1` of the modulus of a nonzero complex affine function
of a standard Gaussian, with the weight `1 + |t|`. -/
private lemma pair_affine_moment {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c d : ℂ)
    (hcd : c ≠ 0 ∨ d ≠ 0) :
    ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) * ‖c * t + d‖ ^ (-r)) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (2 ^ r * (8 + (4 + 4 / (1 - r))) * max ‖c‖ ‖d‖ ^ (-r)) := by
  have h1r : 0 < 1 - r := by linarith
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set B := 4 + 4 / (1 - r) with hB
  have hB0 : 0 ≤ B := by positivity
  have h2r : (1 : ℝ) ≤ 2 ^ r := Real.one_le_rpow one_le_two hr0
  have hβ : 0 < max ‖c‖ ‖d‖ := by
    rcases hcd with h | h
    · exact lt_max_of_lt_left (norm_pos_iff.2 h)
    · exact lt_max_of_lt_right (norm_pos_iff.2 h)
  have hlow : ∀ (z : ℂ), z ≠ 0 → ∀ (w : ℂ) (t : ℝ), t + (w / z).re ≠ 0 →
      ‖z * t + w‖ ^ (-r) ≤ ‖z‖ ^ (-r) * |t + (w / z).re| ^ (-r) := by
    intro z hz w t ht
    have hfac : z * t + w = z * (t + w / z) := by
      field_simp
    have hre : |t + (w / z).re| ≤ ‖(t : ℂ) + w / z‖ := by
      simpa using Complex.abs_re_le_norm ((t : ℂ) + w / z)
    rw [← Real.mul_rpow (norm_nonneg _) (abs_nonneg _), hfac, norm_mul]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (norm_pos_iff.2 hz) (abs_pos.2 ht))
      (mul_le_mul_of_nonneg_left hre (norm_nonneg _)) (by linarith)
  have hweight : ∀ μ : ℝ, ∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ 2 * |t + μ| ^ (-r))
      ∂gaussianReal 0 1 ≤ ENNReal.ofReal B := pair_gaussian_weight hr0 hr1
  have hae : ∀ μ : ℝ, ∀ᵐ t ∂gaussianReal 0 1, t + μ ≠ 0 := fun μ => by
    filter_upwards [Measure.ae_ne (gaussianReal 0 1) (-μ)] with t ht h
    exact ht (eq_neg_of_add_eq_zero_left h)
  rcases le_or_gt ‖d‖ ‖c‖ with hdc | hcd'
  · have hmax : max ‖c‖ ‖d‖ = ‖c‖ := max_eq_left hdc
    have hc : c ≠ 0 := norm_pos_iff.1 (hmax ▸ hβ)
    have hpt : ∀ᵐ t : ℝ ∂gaussianReal 0 1,
        ENNReal.ofReal ((1 + |t|) * ‖c * t + d‖ ^ (-r)) ≤
          ENNReal.ofReal (‖c‖ ^ (-r)) *
            ENNReal.ofReal ((1 + |t|) ^ 2 * |t + (d / c).re| ^ (-r)) := by
      filter_upwards [hae (d / c).re] with t ht
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 + |t| ≤ (1 + |t|) ^ 2 :=
        le_self_pow₀ (by linarith [abs_nonneg t]) two_ne_zero
      calc (1 + |t|) * ‖c * t + d‖ ^ (-r)
          ≤ (1 + |t|) ^ 2 * (‖c‖ ^ (-r) * |t + (d / c).re| ^ (-r)) :=
            mul_le_mul h1 (hlow c hc d t ht) (Real.rpow_nonneg (norm_nonneg _) _)
              (by positivity)
        _ = ‖c‖ ^ (-r) * ((1 + |t|) ^ 2 * |t + (d / c).re| ^ (-r)) := by ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hweight _)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), hmax]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    calc B ≤ 1 * (8 + B) := by linarith
      _ ≤ 2 ^ r * (8 + B) := mul_le_mul_of_nonneg_right h2r (by linarith)
  · have hmax : max ‖c‖ ‖d‖ = ‖d‖ := max_eq_right hcd'.le
    have hd : d ≠ 0 := norm_pos_iff.1 (hmax ▸ hβ)
    set z : ℂ := c / d with hz
    set μ : ℝ := (1 / z).re with hμ
    have hpt : ∀ᵐ t : ℝ ∂gaussianReal 0 1,
        ENNReal.ofReal ((1 + |t|) * ‖c * t + d‖ ^ (-r)) ≤
          ENNReal.ofReal (‖d‖ ^ (-r) * 2 ^ r) *
            (ENNReal.ofReal ((1 + |t|) ^ 2 * |t + 0| ^ (-(0 : ℝ))) +
              ENNReal.ofReal ((1 + |t|) ^ 2 * |t + μ| ^ (-r))) := by
      filter_upwards [hae μ] with t ht
      rw [neg_zero, Real.rpow_zero, mul_one,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      have hfac : c * t + d = d * (z * t + 1) := by
        rw [hz]
        field_simp
      have hkey : ‖z * t + 1‖ ^ (-r) ≤ 2 ^ r * (1 + (1 + |t|) * |t + μ| ^ (-r)) := by
        have hnn : 0 ≤ (1 + |t|) * |t + μ| ^ (-r) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
        rcases le_or_gt (‖z‖ * |t|) (1 / 2) with hsmall | hbig
        · have hn : 1 / 2 ≤ ‖z * t + 1‖ := by
            have h := norm_sub_norm_le (1 : ℂ) (-(z * t))
            rw [norm_neg, norm_one, sub_neg_eq_add, add_comm (1 : ℂ), norm_mul,
              Complex.norm_real, Real.norm_eq_abs] at h
            linarith
          have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hn
            (by linarith : -r ≤ 0)
          rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv] at h
          exact h.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hnn))
        · have hz0 : z ≠ 0 := by
            intro h
            rw [h, norm_zero, zero_mul] at hbig
            linarith
          have htpos : 0 < |t| := pos_of_mul_pos_right (by linarith) (norm_nonneg z)
          have hzr : ‖z‖ ^ (-r) ≤ 2 ^ r * (1 + |t|) := by
            have hzlow : (2 * |t|)⁻¹ ≤ ‖z‖ := by
              rw [inv_le_iff_one_le_mul₀ (by positivity)]
              linarith
            have h := Real.rpow_le_rpow_of_nonpos (by positivity) hzlow
              (by linarith : -r ≤ 0)
            rw [Real.inv_rpow (by positivity),
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * |t|), inv_inv,
              Real.mul_rpow zero_le_two (abs_nonneg _)] at h
            refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact (Real.rpow_le_rpow (abs_nonneg _) (by linarith : |t| ≤ 1 + |t|) hr0).trans
              (Real.rpow_le_self_of_one_le ht1 hr1.le)
          calc ‖z * t + 1‖ ^ (-r) ≤ ‖z‖ ^ (-r) * |t + μ| ^ (-r) := hlow z hz0 1 t ht
            _ ≤ 2 ^ r * (1 + |t|) * |t + μ| ^ (-r) :=
                mul_le_mul_of_nonneg_right hzr (Real.rpow_nonneg (abs_nonneg _) _)
            _ ≤ 2 ^ r * (1 + (1 + |t|) * |t + μ| ^ (-r)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
                  (by positivity)
      have h1 : 1 + |t| ≤ (1 + |t|) ^ 2 := le_self_pow₀ ht1 two_ne_zero
      rw [hfac, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      have hdr : 0 ≤ ‖d‖ ^ (-r) := Real.rpow_nonneg (norm_nonneg _) _
      calc (1 + |t|) * (‖d‖ ^ (-r) * ‖z * t + 1‖ ^ (-r))
          ≤ (1 + |t|) * (‖d‖ ^ (-r) * (2 ^ r * (1 + (1 + |t|) * |t + μ| ^ (-r)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey hdr) (by linarith)
        _ = ‖d‖ ^ (-r) * 2 ^ r * ((1 + |t|) + (1 + |t|) ^ 2 * |t + μ| ^ (-r)) := by ring
        _ ≤ ‖d‖ ^ (-r) * 2 ^ r * ((1 + |t|) ^ 2 + (1 + |t|) ^ 2 * |t + μ| ^ (-r)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl)
              (mul_nonneg hdr (by positivity))
    refine (lintegral_mono_ae hpt).trans ?_
    have h8 := pair_gaussian_weight le_rfl (by norm_num : (0 : ℝ) < 1) 0
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
    refine (mul_le_mul' le_rfl (add_le_add h8 (hweight μ))).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) hB0, ← ENNReal.ofReal_mul (by positivity), hmax]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring

/-- (46.19) [eq:KC20] for a standard Gaussian variable. -/
private lemma pair_ratio_standard {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b c d : ℂ, (c ≠ 0 ∨ d ≠ 0) →
      (∫⁻ t : ℝ, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ (2 * s))
          ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ t : ℝ, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ s)
          ∂gaussianReal 0 1 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hpos : ∀ u v : ℝ, u < v → 0 < (gaussianReal 0 1 (Set.Icc u v)).toReal := by
    intro u v huv
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have h0 := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal)) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
    linarith
  set p₀ : ℝ := min (gaussianReal 0 1 (Set.Icc (-(1 / 2)) (1 / 2))).toReal
    (gaussianReal 0 1 (Set.Icc (3 / 2) 2)).toReal with hp₀
  have hp0 : 0 < p₀ := lt_min (hpos _ _ (by norm_num)) (hpos _ _ (by norm_num))
  set K : ℝ := 2 ^ (2 * s) * (8 + (4 + 4 / (1 - 2 * s))) with hK
  have h12 : 0 < 1 - 2 * s := by linarith
  have hK0 : 0 < K := by positivity
  refine ⟨Real.sqrt K * 6 ^ s / p₀,
    div_pos (mul_pos (Real.sqrt_pos.2 hK0) (by positivity)) hp0, ?_⟩
  intro a b c d hcd
  set α : ℝ := max ‖a‖ ‖b‖ with hα
  set β : ℝ := max ‖c‖ ‖d‖ with hβ
  have hα0 : 0 ≤ α := le_max_of_le_left (norm_nonneg _)
  have hβ0 : 0 < β := by
    rcases hcd with h | h
    · exact lt_max_of_lt_left (norm_pos_iff.2 h)
    · exact lt_max_of_lt_right (norm_pos_iff.2 h)
  have hupper : ∫⁻ t : ℝ, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ (2 * s))
      ∂gaussianReal 0 1 ≤ ENNReal.ofReal (α ^ (2 * s) * (K * β ^ (-(2 * s)))) := by
    have hpt : ∀ t : ℝ, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ (2 * s)) ≤
        ENNReal.ofReal (α ^ (2 * s)) *
          ENNReal.ofReal ((1 + |t|) * ‖c * t + d‖ ^ (-(2 * s))) := by
      intro t
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hα0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      have hnum : ‖a * t + b‖ ≤ α * (1 + |t|) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_add, mul_one, add_comm]
        exact add_le_add (le_max_right _ _)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      rw [norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _), div_eq_mul_inv,
        ← Real.rpow_neg (norm_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      calc ‖a * t + b‖ ^ (2 * s) ≤ (α * (1 + |t|)) ^ (2 * s) :=
            Real.rpow_le_rpow (norm_nonneg _) hnum (by linarith)
        _ = α ^ (2 * s) * (1 + |t|) ^ (2 * s) := Real.mul_rpow hα0 (by linarith)
        _ ≤ α ^ (2 * s) * (1 + |t|) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le ht1 (by linarith))
              (Real.rpow_nonneg hα0 _)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (Real.rpow_nonneg hα0 _)]
    exact mul_le_mul' le_rfl
      (pair_affine_moment (by linarith) (by linarith) c d hcd)
  have hlower : ENNReal.ofReal ((α / (6 * β)) ^ s * p₀) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ s) ∂gaussianReal 0 1 := by
    have hden : ∀ᵐ t : ℝ ∂gaussianReal 0 1, c * t + d ≠ 0 := by
      filter_upwards [Measure.ae_ne (gaussianReal 0 1) (-(d / c)).re] with t ht h
      rcases eq_or_ne c 0 with hc | hc
      · rcases hcd with h' | h'
        · exact h' hc
        · exact h' (by simpa [hc] using h)
      · apply ht
        have : (t : ℂ) = -(d / c) := by
          rw [← neg_div, eq_div_iff hc, mul_comm]
          exact eq_neg_of_add_eq_zero_left h
        rw [← this, Complex.ofReal_re]
    obtain ⟨G, hGm, hGp, hGt, hGn⟩ : ∃ G : Set ℝ, MeasurableSet G ∧
        p₀ ≤ (gaussianReal 0 1 G).toReal ∧ (∀ t ∈ G, |t| ≤ 2) ∧
        ∀ t ∈ G, α / 2 ≤ ‖a * t + b‖ := by
      rcases le_or_gt ‖a‖ ‖b‖ with hab | hab
      · refine ⟨Set.Icc (-(1 / 2)) (1 / 2), measurableSet_Icc, min_le_left _ _,
          fun t ht => ?_, fun t ht => ?_⟩
        · exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hα' : α = ‖b‖ := max_eq_right hab
        have htabs : |t| ≤ 1 / 2 := abs_le.2 ⟨ht.1, ht.2⟩
        have h := norm_sub_norm_le b (-(a * t))
        rw [norm_neg, sub_neg_eq_add, add_comm b, norm_mul, Complex.norm_real,
          Real.norm_eq_abs] at h
        have h2 : ‖a‖ * |t| ≤ ‖b‖ * (1 / 2) :=
          mul_le_mul hab htabs (abs_nonneg _) (norm_nonneg _)
        rw [hα']
        linarith
      · refine ⟨Set.Icc (3 / 2) 2, measurableSet_Icc, min_le_right _ _,
          fun t ht => ?_, fun t ht => ?_⟩
        · exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩
        have hα' : α = ‖a‖ := max_eq_left hab.le
        have htabs : 3 / 2 ≤ |t| := ht.1.trans (le_abs_self _)
        have h := norm_sub_norm_le (a * t) (-b)
        rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
        have h2 : ‖a‖ * (3 / 2) ≤ ‖a‖ * |t| :=
          mul_le_mul_of_nonneg_left htabs (norm_nonneg _)
        rw [hα']
        linarith
    have hq : 0 ≤ (α / (6 * β)) ^ s :=
      Real.rpow_nonneg (div_nonneg hα0 (by positivity)) _
    have hpt : ∀ᵐ t ∂gaussianReal 0 1,
        G.indicator (fun _ => ENNReal.ofReal ((α / (6 * β)) ^ s)) t ≤
          ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ s) := by
      filter_upwards [hden] with t ht
      by_cases hu : t ∈ G
      swap
      · rw [Set.indicator_of_notMem hu]
        positivity
      rw [Set.indicator_of_mem hu]
      refine ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (div_nonneg hα0 (by positivity)) ?_ hs0.le)
      have hD : ‖c * t + d‖ ≤ 3 * β := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖c‖ * |t| ≤ β * 2 :=
          mul_le_mul (le_max_left _ _) (hGt t hu) (abs_nonneg _) hβ0.le
        have h2 : ‖d‖ ≤ β := le_max_right _ _
        linarith
      rw [norm_div]
      calc α / (6 * β) = (α / 2) / (3 * β) := by ring
        _ ≤ ‖a * t + b‖ / ‖c * t + d‖ :=
            div_le_div₀ (norm_nonneg _) (hGn t hu) (norm_pos_iff.2 ht) hD
    refine le_trans ?_ (lintegral_mono_ae hpt)
    rw [lintegral_indicator_const hGm, ENNReal.ofReal_mul hq]
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) G)]
    exact ENNReal.ofReal_le_ofReal hGp
  have hC : 0 ≤ Real.sqrt K * 6 ^ s / p₀ := by positivity
  refine (ENNReal.rpow_le_rpow hupper (by norm_num)).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl hlower)
  rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hα0 _)
        (mul_nonneg hK0.le (Real.rpow_nonneg hβ0.le _))) (by norm_num),
    ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hαs : (α ^ (2 * s)) ^ (1 / 2 : ℝ) = α ^ s := by
    rw [← Real.rpow_mul hα0]
    ring_nf
  have hβs : (β ^ (-(2 * s))) ^ (1 / 2 : ℝ) = (β ^ s)⁻¹ := by
    rw [← Real.rpow_mul hβ0.le, ← Real.rpow_neg hβ0.le]
    ring_nf
  have h6 : (6 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hβ' : β ^ s ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
  have hp' : p₀ ≠ 0 := hp0.ne'
  rw [Real.mul_rpow (Real.rpow_nonneg hα0 _)
      (mul_nonneg hK0.le (Real.rpow_nonneg hβ0.le _)),
    Real.mul_rpow hK0.le (Real.rpow_nonneg hβ0.le _), hαs, hβs, ← Real.sqrt_eq_rpow,
    Real.div_rpow hα0 (by positivity), Real.mul_rpow (by norm_num) hβ0.le]
  field_simp

/-- (46.19) [eq:KC20]: for `0 < s < 1/2` and `x ~ N(0, 1/M)`, a ratio `f` of complex affine
functions with nonzero denominator satisfies `(E|f|^{2s})^{1/2} ≤ C_s E|f|^s`. -/
theorem oneVar_comparison {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ a b c d : ℂ, (c ≠ 0 ∨ d ≠ 0) →
      (∫⁻ t, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ (2 * s))
          ∂gaussianReal 0 (Real.toNNReal M⁻¹)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ t, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ s)
          ∂gaussianReal 0 (Real.toNNReal M⁻¹) := by
  obtain ⟨C, hC, h⟩ := pair_ratio_standard hs0 hs1
  refine ⟨C, hC, fun M hM a b c d hcd => ?_⟩
  have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have hsM' : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsM
  have hmap : (gaussianReal 0 1).map (· / Real.sqrt M) =
      gaussianReal 0 (Real.toNNReal M⁻¹) := by
    rw [gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hM.le, hM.le, inv_nonneg]
  have hscale : ∀ e : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (‖(a * t + b) / (c * t + d)‖ ^ e)
        ∂gaussianReal 0 (Real.toNNReal M⁻¹) =
      ∫⁻ t : ℝ, ENNReal.ofReal (‖(a / Real.sqrt M * t + b) /
        (c / Real.sqrt M * t + d)‖ ^ e) ∂gaussianReal 0 1 := by
    intro e
    rw [← hmap, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun t => ?_
    have hmul : ∀ z : ℂ, z * ((t / Real.sqrt M : ℝ) : ℂ) = z / Real.sqrt M * t := fun z => by
      rw [Complex.ofReal_div]
      ring
    rw [hmul, hmul]
  rw [hscale, hscale]
  exact h _ _ _ _ (hcd.imp (fun hc => div_ne_zero hc hsM') id)

end Anderson2D.Transmission
