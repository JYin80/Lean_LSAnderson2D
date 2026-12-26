module

public import AndersonEdge.Action.Trial
public import AndersonEdge.Cuts.Means
public import AndersonEdge.Window.Test
public import Mathlib.Probability.Independence.Integration

/-!
# The root produced by the trial vector

The three inputs of (5.4) [pt:lower]: the cost of a translation of the Gaussian vector, the
probability of the base event, and (5.5) [pt:res] with an arbitrary exterior.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Gaussian vectors -/

/-- The noise law of §5 [ext:4] is a probability measure. -/
private lemma root_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The density of the Gaussian law of mean `a` and variance one. -/
private lemma root_density_one (a : ℝ) : ProbabilityTheory.gaussianReal a 1 =
    (ProbabilityTheory.gaussianReal 0 1).withDensity
      fun u => ENNReal.ofReal (Real.exp (a * u - a ^ 2 / 2)) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero a one_ne_zero,
    ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF _ _) (by fun_prop)]
  refine congrArg _ (funext fun u => ?_)
  rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDF,
    ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc (Real.sqrt _)⁻¹, ← Real.exp_add]
  have h : -(u - a) ^ 2 / (2 * ((1 : NNReal) : ℝ)) =
      -(u - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) + (a * u - a ^ 2 / 2) := by
    rw [NNReal.coe_one]
    ring
  rw [h]

/-- The density of the law of the noise translated by `a`, §5.3 [ext:4.3]. -/
private lemma root_density (a : Site l → ℝ) :
    (noiseLaw l).map (fun V y => V y + a y) = (noiseLaw l).withDensity
      fun V => ENNReal.ofReal (Real.exp (∑ y, (a y * V y - a y ^ 2 / 2))) := by
  have h1 : (noiseLaw l).map (fun V y => V y + a y) =
      Measure.pi fun y : Site l => ProbabilityTheory.gaussianReal (a y) 1 := by
    have h := Measure.pi_map_pi (μ := fun _ : Site l => ProbabilityTheory.gaussianReal 0 1)
      (f := fun y (u : ℝ) => u + a y) fun y => by fun_prop
    simp only [ProbabilityTheory.gaussianReal_map_add_const, zero_add] at h
    exact h
  rw [h1]
  refine Measure.pi_eq fun B hB => ?_
  let g : Site l → ℝ → ENNReal := fun y =>
    (B y).indicator fun u => ENNReal.ofReal (Real.exp (a y * u - a y ^ 2 / 2))
  have hg : ∀ y, Measurable (g y) := fun y => Measurable.indicator (by fun_prop) (hB y)
  have h2 : (Set.univ.pi B).indicator
      (fun V => ENNReal.ofReal (Real.exp (∑ y, (a y * V y - a y ^ 2 / 2)))) =
        fun V => ∏ y, g y (V y) := by
    funext V
    by_cases hV : V ∈ Set.univ.pi B
    · rw [Set.indicator_of_mem hV, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun y _ => Real.exp_nonneg _]
      refine Finset.prod_congr rfl fun y _ => ?_
      simp only [g]
      rw [Set.indicator_of_mem (hV y (Set.mem_univ y))]
    · obtain ⟨y, hy⟩ : ∃ y, V y ∉ B y := by simpa [Set.mem_pi] using hV
      rw [Set.indicator_of_notMem hV]
      exact (Finset.prod_eq_zero (Finset.mem_univ y) (Set.indicator_of_notMem hy _)).symm
  have h3 := ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
    (μ := noiseLaw l) Finset.univ (fun y (V : Site l → ℝ) => g y (V y))
    (ProbabilityTheory.iIndepFun_pi (X := g) fun y => (hg y).aemeasurable)
    fun y => (hg y).comp (measurable_pi_apply y)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hB),
    ← lintegral_indicator (MeasurableSet.univ_pi hB), h2, h3]
  refine Finset.prod_congr rfl fun y _ => ?_
  have h4 := (measurePreserving_eval (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1)
    y).lintegral_comp (hg y)
  refine h4.trans ?_
  rw [root_density_one (a y), withDensity_apply _ (hB y), ← lintegral_indicator (hB y)]

/-- The change of Gaussian density in §5.3 [ext:4.3], for a translation by `b`. -/
theorem noise_translate_ge (b : Site l → ℝ) {G : Set (Site l → ℝ)} (hG : MeasurableSet G) (t : ℝ) :
    ENNReal.ofReal (Real.exp (-(∑ y, b y ^ 2) / 2 - t)) *
        noiseLaw l (G ∩ {V | |∑ y, b y * V y| ≤ t}) ≤
      noiseLaw l {V | (fun y => V y - b y) ∈ G} := by
  have hT : MeasurableSet {V : Site l → ℝ | |∑ y, b y * V y| ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  have h1 : noiseLaw l {V | (fun y => V y - b y) ∈ G} =
      ((noiseLaw l).map fun V y => V y + -b y) G := by
    rw [Measure.map_apply (by fun_prop) hG]
    simp only [← sub_eq_add_neg]
    rfl
  rw [h1, root_density, withDensity_apply _ hG, ← setLIntegral_const]
  refine le_trans (setLIntegral_mono' (hG.inter hT) fun V hV => ?_)
    (lintegral_mono_set Set.inter_subset_left)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h2 : ∑ y, (-b y * V y - (-b y) ^ 2 / 2) = -(∑ y, b y * V y) - (∑ y, b y ^ 2) / 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
    simp only [neg_mul, neg_sq]
  have h3 : |∑ y, b y * V y| ≤ t := hV.2
  rw [h2]
  linarith [(abs_le.1 h3).2]

/-- Chebyshev's inequality for a linear form in the noise. -/
private lemma root_chebyshev (c : Site l → ℝ) {a : ℝ} (ha : 0 < a) :
    noiseLaw l {V | a ≤ |∑ y, c y * V y|} ≤ ENNReal.ofReal ((∑ y, c y ^ 2) / a ^ 2) := by
  have := root_prob l
  have hm : ∀ y : Site l, MemLp (fun V : Site l → ℝ => c y * V y) 2 (noiseLaw l) := fun y =>
    MemLp.const_mul ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) y)) (c y)
  have hL : MemLp (fun V : Site l → ℝ => ∑ y, c y * V y) 2 (noiseLaw l) :=
    memLp_finsetSum _ fun y _ => hm y
  have h0 : ∫ V, (∑ y, c y * V y) ∂noiseLaw l = 0 := by
    rw [integral_finsetSum _ fun y _ => (hm y).integrable one_le_two]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h1 : ∫ V, V y ∂noiseLaw l = 0 :=
      (integral_comp_eval (μ := fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) (i := y)
        aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
    rw [integral_const_mul, h1, mul_zero]
  have hv : ProbabilityTheory.variance (fun V : Site l → ℝ => ∑ y, c y * V y) (noiseLaw l) =
      ∑ y, c y ^ 2 := by
    have h1 := ProbabilityTheory.variance_sum_pi
      (μ := fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) (X := fun y t => c y * t)
      fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (c y)
    have h2 : (fun V : Site l → ℝ => ∑ y, c y * V y) = ∑ y, fun V : Site l → ℝ => c y * V y := by
      funext V
      rw [Finset.sum_apply]
    rw [h2]
    refine h1.trans (Finset.sum_congr rfl fun y _ => ?_)
    rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
      NNReal.coe_one, mul_one]
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq hL ha
  simpa only [h0, sub_zero, hv] using h

/-! ### Forms on vectors of finite support -/

/-- Membership in the square of radius `R`. -/
private lemma root_mem_cbox {R : ℕ} {y : Plane} : y ∈ cbox R ↔ planeDist y 0 ≤ R := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero, max_le_iff]
  push_cast
  omega

private lemma root_mass_nonneg (v : Plane → ℂ) : 0 ≤ mass v := tsum_nonneg fun _ => sq_nonneg _

private lemma root_kinetic_nonneg (h : ℝ) (v : Plane → ℂ) : 0 ≤ kinetic h v :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

private lemma root_mass_eq {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ y ∉ D, v y = 0) :
    mass v = ∑ y ∈ D, ‖v y‖ ^ 2 :=
  tsum_eq_sum fun y hy => by rw [hv y hy, norm_zero, zero_pow two_ne_zero]

private lemma root_gauge_supp {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ y ∉ D, v y = 0)
    (Y : Plane → ℝ) : ∀ y ∉ D, gaugeMul Y v y = 0 := fun y hy => by
  rw [gaugeMul, hv y hy, mul_zero]

/-- A multiplier `e^Y` with `|Y| ≤ ε` changes the mass by at most the factor `e^{2ε}`. -/
private lemma root_mass_gauge {D : Finset Plane} {v : Plane → ℂ} (hv : ∀ y ∉ D, v y = 0)
    {Y : Plane → ℝ} {ε : ℝ} (hY : ∀ y ∈ D, |Y y| ≤ ε) :
    mass (gaugeMul Y v) ≤ Real.exp (2 * ε) * mass v := by
  rw [root_mass_eq (root_gauge_supp hv Y), root_mass_eq hv, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [gaugeMul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  push_cast
  linarith [(abs_le.1 (hY y hy)).2]

/-- A change of the potential on `D` enters the sesquilinear form as a multiplication. -/
private lemma root_pair_split {lam h : ℝ} (hlam : 0 < lam) (hh : h ≠ 0) (τ : ℝ)
    {ω ω' g : Plane → ℝ} {D : Finset Plane}
    (hω : ∀ y ∈ D, lam * (ω' y - ω y) = -(h ^ 2 * g y)) {u : Plane → ℂ}
    (hu : ∀ y ∉ D, u y = 0) (v : Plane → ℂ) :
    localPair lam h τ ω' u v = localPair lam h 0 ω u v +
      ∑ y ∈ D, star (u y) * (((τ + g y : ℝ) : ℂ) * v y) := by
  have hq : ∀ a : ℝ, a / Real.sqrt (invDisorder lam) = lam * a := fun a => by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le, div_inv_eq_mul, mul_comm]
  rw [localPair, localPair, tsum_eq_sum (s := D) fun y hy => by rw [hu y hy, star_zero, zero_mul],
    tsum_eq_sum (s := D) fun y hy => by rw [hu y hy, star_zero, zero_mul], Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h1 : (lam : ℂ) * (ω' y - ω y) = -((h : ℂ) ^ 2 * g y) := by exact_mod_cast hω y hy
  have h2 : ((h : ℂ) ^ 2)⁻¹ * (h : ℂ) ^ 2 = 1 :=
    inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hh))
  simp only [planeApply, hq]
  push_cast
  linear_combination (-((h : ℂ) ^ 2)⁻¹ * star (u y) * v y) * h1 +
    (star (u y) * v y * (τ + g y)) * h2

/-- The same change in the quadratic form. -/
private lemma root_form_split {lam h : ℝ} (hlam : 0 < lam) (hh : h ≠ 0) (τ : ℝ)
    {ω ω' g : Plane → ℝ} {D : Finset Plane}
    (hω : ∀ y ∈ D, lam * (ω' y - ω y) = -(h ^ 2 * g y)) {v : Plane → ℂ}
    (hv : ∀ y ∉ D, v y = 0) :
    localForm lam h ω' v + τ * mass v =
      localForm lam h ω v + ∑ y ∈ D, (τ + g y) * ‖v y‖ ^ 2 := by
  have h1 := root_pair_split hlam hh τ hω hv v
  rw [localPair_self hh τ ω' hv, localPair_self hh 0 ω hv, zero_mul, add_zero] at h1
  have h2 : ∑ y ∈ D, star (v y) * (((τ + g y : ℝ) : ℂ) * v y) =
      ((∑ y ∈ D, (τ + g y) * ‖v y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
    ring
  rw [h2] at h1
  exact_mod_cast h1

/-- Summation by parts in the sesquilinear kinetic form. -/
private lemma root_parts (h : ℝ) (u : Plane → ℂ) {D : Finset Plane} {v : Plane → ℂ}
    (hv : ∀ y ∉ D, v y = 0) :
    kinPair h u v = (((h ^ 2)⁻¹ : ℝ) : ℂ) * ∑ y ∈ D, star (4 * u y -
      (u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1)))) * v y := by
  have s0 : ∀ g : Plane → ℂ, Summable fun y => g y * v y := fun g =>
    summable_of_ne_finset_zero (s := D) fun y hy => by rw [hv y hy, mul_zero]
  have s1 : ∀ (e : Plane) (g : Plane → ℂ), Summable fun y => g y * v (y + e) := fun e g =>
    ((Equiv.addRight e).summable_iff.2 (s0 fun y => g (y - e))).congr fun y => by simp
  have e1 : ∀ (e : Plane) (g : Plane → ℂ), ∑' y, g y * v (y + e) = ∑' y, g (y - e) * v y := by
    intro e g
    rw [← (Equiv.addRight e).tsum_eq fun y => g (y - e) * v y]
    exact tsum_congr fun y => by simp
  have e2 : ∀ e : Plane, Summable (fun y => star (u (y + e) - u y) * (v (y + e) - v y)) ∧
      ∑' y, star (u (y + e) - u y) * (v (y + e) - v y) =
        ∑' y, star (2 * u y - u (y + e) - u (y - e)) * v y := by
    intro e
    have s2 := (s1 e fun y => star (u (y + e) - u y)).sub (s0 fun y => star (u (y + e) - u y))
    refine ⟨s2.congr fun y => by ring, ?_⟩
    rw [tsum_congr fun y => mul_sub (star (u (y + e) - u y)) (v (y + e)) (v y),
      (s1 e _).tsum_sub (s0 _), e1 e fun y => star (u (y + e) - u y), ← (s0 _).tsum_sub (s0 _)]
    refine tsum_congr fun y => ?_
    simp only [sub_add_cancel, star_sub, star_mul', star_ofNat]
    ring
  rw [kinPair, (e2 (1, 0)).1.tsum_add (e2 (0, 1)).1, (e2 (1, 0)).2, (e2 (0, 1)).2,
    ← (s0 _).tsum_add (s0 _), tsum_eq_sum (s := D) fun y hy => by simp [hv y hy]]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  simp only [star_sub, star_add, star_mul', star_ofNat]
  ring

/-- The Cauchy–Schwarz inequality for finite sums. -/
private lemma root_cauchy (D : Finset Plane) (u v : Plane → ℂ) :
    ‖∑ y ∈ D, star (u y) * v y‖ ≤
      Real.sqrt (∑ y ∈ D, ‖u y‖ ^ 2) * Real.sqrt (∑ y ∈ D, ‖v y‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt D _ _

/-! ### The base event -/

/-- The gauge of (3.2) [gauge:close] survives the removal of a small constant from the potential. -/
private lemma root_close_shift {lam h ε ζ μ : ℝ} (hlam : 0 < lam) (hh : h ≠ 0) (hε : ε ≤ 1 / 2)
    (hεζ : 2 * ε ≤ ζ) {D : Finset Plane} {ω ω' : Plane → ℝ} (hω : ∀ y ∈ D, ω' y = ω y - μ)
    (hμ : Real.exp 1 * |lam * μ / h ^ 2| ≤ ε) (hc : FormClose lam h ε D ω) :
    FormClose lam h ζ D ω' := by
  obtain ⟨Y, hY, hf⟩ := hc
  have hε0 : 0 ≤ ε := (by positivity : 0 ≤ Real.exp 1 * |lam * μ / h ^ 2|).trans hμ
  refine ⟨Y, fun y hy => (hY y hy).trans (by linarith), fun v hv => ?_⟩
  have hg := root_gauge_supp hv Y
  have h1 := root_form_split hlam hh 0 (ω := ω) (ω' := ω') (g := fun _ => lam * μ / h ^ 2)
    (fun y hy => by rw [hω y hy]; field_simp; ring) hg
  rw [zero_mul, add_zero, ← Finset.mul_sum, ← root_mass_eq hg, zero_add] at h1
  have hm := root_mass_nonneg v
  have hk := root_kinetic_nonneg h v
  have h2 : mass (gaugeMul Y v) ≤ Real.exp 1 * mass v :=
    (root_mass_gauge hv hY).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hm)
  have h3 : |lam * μ / h ^ 2 * mass (gaugeMul Y v)| ≤ ε * mass v := by
    rw [abs_mul, abs_of_nonneg (root_mass_nonneg _)]
    calc |lam * μ / h ^ 2| * mass (gaugeMul Y v)
        ≤ |lam * μ / h ^ 2| * (Real.exp 1 * mass v) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = Real.exp 1 * |lam * μ / h ^ 2| * mass v := by ring
      _ ≤ ε * mass v := mul_le_mul_of_nonneg_right hμ hm
  rw [h1, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (hf v hv) h3).trans ?_)
  nlinarith [mul_nonneg hε0 hk]

/-- The square of radius `R` of the plane is mapped into the ball of radius `R` of the torus. -/
private lemma root_site_mem (x : Site l) {R : ℕ} {y : Plane} (hy : y ∈ cbox R) :
    ((x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)) : Site l) ∈ tball x R := by
  have key : ∀ (a : ZMod l) (k : ℤ), cyclicDist (a + (k : ZMod l)) a ≤ k.natAbs := by
    intro a k
    have h1 : cyclicDist (a + (k : ZMod l)) a = ((k : ZMod l)).valMinAbs.natAbs := by
      rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, add_sub_cancel_left, sub_add_cancel_left,
        ZMod.neg_val]
      split_ifs with h
      · simp [h]
      · rfl
    rw [h1]
    exact ZMod.natAbs_min_of_le_div_two l _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  have h2 := root_mem_cbox.1 hy
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at h2
  simp only [tball, Finset.mem_filter, Finset.mem_univ, true_and, torusDist, max_le_iff]
  exact ⟨(key _ _).trans h2.1, (key _ _).trans h2.2⟩

/-- An embedded ball has at least `(2R+1)²` sites. -/
private lemma root_ball_card (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    (2 * R + 1) ^ 2 ≤ (tball x R).card := by
  have h1 : (cbox R).card = (2 * R + 1) ^ 2 := by
    have h : (-(R : ℤ) + ((2 * R + 1 : ℕ) : ℤ) - -(R : ℤ)).toNat = 2 * R + 1 := by omega
    rw [cbox, square, Finset.card_product, Int.card_Ico, sq]
    simp only [h]
  have key : ∀ a b : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → (a : ZMod l) = b → a = b := by
    intro a b ha hb h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  rw [← h1]
  refine Finset.card_le_card_of_injOn (fun y => (x.1 + (y.1 : ZMod l), x.2 + (y.2 : ZMod l)))
    (fun y hy => root_site_mem x hy) ?_
  intro p hp q hq h
  have hp' := root_mem_cbox.1 (Finset.mem_coe.1 hp)
  have hq' := root_mem_cbox.1 (Finset.mem_coe.1 hq)
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at hp' hq'
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (key _ _ hp'.1 hq'.1 h.1) (key _ _ hp'.2 hq'.2 h.2)

/-- The gauge of (3.2) [gauge:close] on an embedded square of a torus. -/
private lemma root_gauge_prob {ε B : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hB : 1 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam s : ℝ, 0 < lam → lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 →
      ∀ (l : ℕ) [NeZero l] (x : Site l) (R : ℕ), 1 ≤ scaleLen lam s →
        (R : ℝ) ≤ B * scaleLen lam s → 2 * R + 1 ≤ l →
        noiseLaw l {V | ¬FormClose lam (lam * Real.sqrt s) ε (cbox R) (torusPull x V)} ≤
          ENNReal.ofReal (C * Real.exp (-c * s)) := by
  obtain ⟨c, C, hc, hC, H⟩ := localForm_close (a₀ := 3 * B) (by linarith) hε hε1
  refine ⟨c, C, hc, hC, fun lam s hlam hlam1 hs hh l _ x R hL hR hl => ?_⟩
  set S : Set (Plane → ℝ) := {ω | ¬FormClose lam (lam * Real.sqrt s) ε (cbox R) ω} with hS
  have hSm : MeasurableSet S := (formClose_isClosed (cbox R)).measurableSet.compl
  have hpull : Measurable (torusPull x : (Site l → ℝ) → Plane → ℝ) :=
    Measurable.of_eval fun y => measurable_pi_apply _
  have h1 := lintegral_torusPull x (a := (-(R : ℤ), -(R : ℤ))) hl
    (F := S.indicator fun _ => 1) (measurable_const.indicator hSm) fun ω ω' hω => by
      have h2 : ω ∈ S ↔ ω' ∈ S := not_congr (form_congr (D := cbox R) hω).1
      by_cases h3 : ω ∈ S
      · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (h2.1 h3)]
      · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h => h3 (h2.2 h)]
  have h2 : ∀ V : Site l → ℝ, S.indicator (fun _ => (1 : ENNReal)) (torusPull x V) =
      (torusPull x ⁻¹' S).indicator (fun _ => 1) V := fun V => rfl
  simp only [h2] at h1
  rw [lintegral_indicator_const (hpull hSm), lintegral_indicator_const hSm, one_mul, one_mul] at h1
  refine h1.trans_le (H lam s hlam hlam1 hs hh _ (2 * R + 1) ?_)
  have hL' : (1 : ℝ) ≤ scaleLen lam s := by exact_mod_cast hL
  push_cast
  nlinarith

/-- The base event of §5.3 [ext:4.3]: the field on a ball with its mean removed admits the gauge of
(3.2) [gauge:close] at the precision `ζ`, and a fixed linear functional is at most `s^{1/4}`. -/
theorem base_event_prob {ζ B : ℝ} (hζ : 0 < ζ) (hB : 1 ≤ B) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧
    ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ 1 → ∀ (l : ℕ) [NeZero l] (x : Site l)
      (R : ℕ), scaleLen lam s ≤ R → (R : ℝ) ≤ B * scaleLen lam s → 2 * R + 1 ≤ l →
      ∀ b : Site l → ℝ, ∑ y, b y ^ 2 ≤ B →
        1 / 2 ≤ noiseLaw l {V | FormClose lam (lam * Real.sqrt s) ζ (cbox R)
          (torusPull x (withMean (tball x R) 0 V)) ∧ |∑ y, b y * V y| ≤ s ^ (1 / 4 : ℝ)} := by
  have hm0 : 0 < min ζ 1 := lt_min hζ one_pos
  obtain ⟨ε, hε, hε2, hεζ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 2 * ε ≤ ζ :=
    ⟨min ζ 1 / 2, by linarith, by linarith [min_le_right ζ 1], by linarith [min_le_left ζ 1]⟩
  obtain ⟨c, C, hc, hC, H⟩ := root_gauge_prob hε (by linarith) hB
  set d : ℝ := ε / Real.exp 1 with hd
  have hd0 : 0 < d := by positivity
  refine ⟨max 1 (max (Real.log (8 * C) / c) (max (8 / d ^ 2) (64 * B ^ 2))), le_max_left _ _, ?_⟩
  intro lam s hlam hs hh1 l _ x R hLR hRB hl b hb
  simp only [max_le_iff] at hs
  obtain ⟨hs1, hsC, hsd, hsB⟩ := hs
  have hs0 : 0 < s := by linarith
  have hq1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hs1
  have hh : 0 < lam * Real.sqrt s := by positivity
  have hhsq : (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs0.le]
  have hL1 : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  have hL2 : 1 / (lam * Real.sqrt s) ≤ (scaleLen lam s : ℝ) := Nat.le_ceil _
  -- the gauge at the smaller precision
  have p1 := H lam s hlam (by nlinarith) hs1 hh1 l x R hL1 hRB hl
  have q1 : C * Real.exp (-c * s) ≤ 1 / 8 := by
    have h1 : Real.log (8 * C) ≤ c * s := by
      rw [div_le_iff₀ hc] at hsC
      linarith
    have h2 : Real.exp (-c * s) ≤ (8 * C)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 8 * C), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left h2 hC.le).trans_eq ?_
    field_simp
  -- the mean over the ball
  set D := tball x R with hD
  have hn : 1 ≤ (lam * Real.sqrt s) ^ 2 * D.card := by
    have h1 : (scaleLen lam s : ℝ) ^ 2 ≤ D.card := by
      have h2 : scaleLen lam s ^ 2 ≤ (2 * R + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact_mod_cast h2.trans (root_ball_card x hl)
    have h2 := (pow_le_pow_left₀ (by positivity) hL2 2).trans h1
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at h2
    linarith
  have hn0 : (0 : ℝ) < D.card := by
    by_contra h
    have h1 : (D.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h1, mul_zero] at hn
    linarith
  have p2 := root_chebyshev (l := l)
    (fun y => if y ∈ D then lam / ((lam * Real.sqrt s) ^ 2 * D.card) else 0) hd0
  have q2 : (∑ y : Site l, (if y ∈ D then lam / ((lam * Real.sqrt s) ^ 2 * D.card) else 0) ^ 2) /
      d ^ 2 ≤ 1 / 8 := by
    have h1 : ∑ y : Site l, (if y ∈ D then lam / ((lam * Real.sqrt s) ^ 2 * D.card) else 0) ^ 2 =
        1 / (s * ((lam * Real.sqrt s) ^ 2 * D.card)) := by
      simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hhsq]
      field_simp
    have h2 : 1 / (s * ((lam * Real.sqrt s) ^ 2 * D.card)) ≤ 1 / s :=
      one_div_le_one_div_of_le hs0 (le_mul_of_one_le_right hs0.le hn)
    rw [h1, div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    rw [div_le_iff₀ (by positivity)] at hsd
    rw [div_le_iff₀ hs0]
    linarith
  -- the linear functional
  have p3 := root_chebyshev b (Real.rpow_pos_of_pos hs0 (1 / 4 : ℝ))
  have q3 : (∑ y, b y ^ 2) / (s ^ (1 / 4 : ℝ)) ^ 2 ≤ 1 / 8 := by
    have h1 : (s ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, Real.sqrt_eq_rpow]
      norm_num
    have h2 : 8 * B ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [h1, div_le_iff₀ (by positivity)]
    linarith
  -- the union bound
  have hsub : {V | FormClose lam (lam * Real.sqrt s) ζ (cbox R) (torusPull x (withMean D 0 V)) ∧
      |∑ y, b y * V y| ≤ s ^ (1 / 4 : ℝ)}ᶜ ⊆
      ({V | ¬FormClose lam (lam * Real.sqrt s) ε (cbox R) (torusPull x V)} ∪
        {V | d ≤ |∑ y, (if y ∈ D then lam / ((lam * Real.sqrt s) ^ 2 * D.card) else 0) * V y|}) ∪
        {V | s ^ (1 / 4 : ℝ) ≤ |∑ y, b y * V y|} := by
    intro V hV
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hcon
    refine hV ⟨root_close_shift (μ := (∑ y ∈ D, V y) / D.card) hlam hh.ne' hε2 hεζ
      (fun y hy => ?_) ?_ hcon.1.1, hcon.2.le⟩
    · rw [torusPull, withMean, ite_eq_left (root_site_mem x hy), centreOn, zero_div, add_zero,
        torusPull]
    · have h1 : ∑ y, (if y ∈ D then lam / ((lam * Real.sqrt s) ^ 2 * D.card) else 0) * V y =
          lam * ((∑ y ∈ D, V y) / D.card) / (lam * Real.sqrt s) ^ 2 := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        rw [← Finset.mul_sum]
        field_simp
      have h2 := hcon.1.2
      rw [h1, hd, lt_div_iff₀ (Real.exp_pos 1)] at h2
      linarith
  have := root_prob l
  have h3 := (measure_mono (μ := noiseLaw l) hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  have h4 := h3.trans (add_le_add (add_le_add (p1.trans (ENNReal.ofReal_le_ofReal q1))
    (p2.trans (ENNReal.ofReal_le_ofReal q2))) (p3.trans (ENNReal.ofReal_le_ofReal q3)))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h4
  have h5 : ENNReal.ofReal (1 / 8 + 1 / 8 + 1 / 8) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h6 := measure_univ_le_add_compl (μ := noiseLaw l)
    {V | FormClose lam (lam * Real.sqrt s) ζ (cbox R) (torusPull x (withMean D 0 V)) ∧
      |∑ y, b y * V y| ≤ s ^ (1 / 4 : ℝ)}
  rw [measure_univ] at h6
  rw [one_div, ← ENNReal.one_sub_inv_two]
  exact tsub_le_iff_right.2 (h6.trans (add_le_add le_rfl (h4.trans h5)))

/-! ### The root -/

/-- The bound on the pairing with the trial vector in the proof of (5.5) [pt:res]. -/
private lemma root_upper {lam h τ B res I ζ : ℝ} (hB : 1 ≤ B) (hlam : 0 < lam) (hh : 0 < h)
    (hτ : |τ| ≤ B) {r R : ℕ} (hR : r + 1 ≤ R) {f : Plane → ℂ} {U : Plane → ℝ}
    (hf : TrialData h τ r B res I f U) (hres : 0 ≤ res) (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4)
    {ω ω' Y : Plane → ℝ} (hω : ∀ y ∈ cbox R, lam * (ω' y - ω y) = -(h ^ 2 * -U y))
    (hY : ∀ y ∈ cbox R, |Y y| ≤ ζ)
    (hform : ∀ v : Plane → ℂ, (∀ y ∉ cbox R, v y = 0) →
      |localForm lam h ω (gaugeMul Y v) - kinetic h v| ≤ ζ * (kinetic h v + mass v))
    {v : Plane → ℂ} (hv : ∀ y ∉ cbox R, v y = 0) :
    ‖localPair lam h τ ω' (gaugeMul Y f) (gaugeMul Y v)‖ ≤
      10 * B * (res + ζ) * Real.sqrt (kinetic h v + mass v) := by
  have hfr : ∀ y, r < planeDist y 0 → f y = 0 := fun y hy => by
    by_contra h0
    exact absurd (hf.supp y h0) (by omega)
  have hfD : ∀ y ∉ cbox R, f y = 0 := fun y hy =>
    hfr y (by have := mt root_mem_cbox.2 hy; omega)
  have hmf : mass f = 1 := hf.unit.2
  have hmv := root_mass_nonneg v
  have hkv := root_kinetic_nonneg h v
  set ρ : Plane → ℂ := fun y => (((h ^ 2)⁻¹ : ℝ) : ℂ) * (4 * f y -
      (f (y + (1, 0)) + f (y - (1, 0)) + f (y + (0, 1)) + f (y - (0, 1)))) +
        ((τ - U y : ℝ) : ℂ) * f y with hρ
  -- the residual lives on the square
  have hρD : ∀ y ∉ cbox R, ρ y = 0 := by
    intro y hy
    have h1 : R < planeDist y 0 := not_le.1 (mt root_mem_cbox.2 hy)
    simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, lt_max_iff] at h1
    have h2 : ∀ z : Plane, r < max z.1.natAbs z.2.natAbs → f z = 0 := fun z hz =>
      hfr z (by simpa only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] using hz)
    simp only [hρ]
    rw [h2 y (by omega), h2 (y + (1, 0)) (by simp; omega), h2 (y - (1, 0)) (by simp; omega),
      h2 (y + (0, 1)) (by simp; omega), h2 (y - (0, 1)) (by simp; omega)]
    ring
  have hρn : Real.sqrt (∑ y ∈ cbox R, ‖ρ y‖ ^ 2) ≤ res := by
    have h1 : ∑' y, ‖ρ y‖ ^ 2 ≤ res ^ 2 := hf.residual
    rw [tsum_eq_sum (s := cbox R) fun y hy => by
      rw [hρD y hy, norm_zero, zero_pow two_ne_zero]] at h1
    exact Real.sqrt_le_iff.2 ⟨hres, h1⟩
  -- the decomposition of the pairing
  have e1 : localPair lam h τ ω' (gaugeMul Y f) (gaugeMul Y v) =
      (localPair lam h 0 ω (gaugeMul Y f) (gaugeMul Y v) - ((1 : ℝ) : ℂ) * kinPair h f v) +
        (∑ y ∈ cbox R, star (ρ y) * v y) +
          ∑ y ∈ cbox R, star ((((τ - U y) * (Real.exp (2 * Y y) - 1) : ℝ) : ℂ) * f y) * v y := by
    rw [root_pair_split hlam hh.ne' τ (g := fun y => -U y) hω (root_gauge_supp hfD Y),
      root_parts h f hv, Complex.ofReal_one, one_mul, sub_add_eq_add_sub, sub_add_eq_add_sub,
      eq_sub_iff_add_eq, add_assoc, add_assoc, add_right_inj, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : Real.exp (2 * Y y) = Real.exp (Y y) * Real.exp (Y y) := by
      rw [← Real.exp_add, two_mul]
    simp only [hρ, gaugeMul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [h1]
    push_cast
    ring
  -- the three terms
  set N := Real.sqrt (kinetic h v + mass v) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hmN : Real.sqrt (mass v) ≤ N := Real.sqrt_le_sqrt (by linarith)
  have t1 := localPair_polar (lam := lam) (c := 1) (ε := ζ) hh.ne' (ω := ω) (Y := Y)
    (D := cbox R) (fun v hv => by rw [one_mul]; exact hform v hv) hfD hv
  have t1' : Real.sqrt (kinetic h f + mass f) ≤ 2 * B := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have := hf.kin_le
    rw [hmf]
    nlinarith
  have t2 := root_cauchy (cbox R) ρ v
  rw [← root_mass_eq hv] at t2
  have t3 := root_cauchy (cbox R)
    (fun y => (((τ - U y) * (Real.exp (2 * Y y) - 1) : ℝ) : ℂ) * f y) v
  rw [← root_mass_eq hv] at t3
  have t3' : Real.sqrt (∑ y ∈ cbox R,
      ‖(((τ - U y) * (Real.exp (2 * Y y) - 1) : ℝ) : ℂ) * f y‖ ^ 2) ≤ 8 * B * ζ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : (8 * B * ζ) ^ 2 = ∑ y ∈ cbox R, (8 * B * ζ) ^ 2 * ‖f y‖ ^ 2 := by
      rw [← Finset.mul_sum, ← root_mass_eq hfD, hmf, mul_one]
    rw [h1]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
    have hYy := hY y hy
    have h2 : |2 * Y y| ≤ 2 * ζ := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    have h3 := Real.abs_exp_sub_one_le (h2.trans (by linarith))
    have h4 : |τ - U y| ≤ 2 * B := by
      have h5 := abs_le.1 hτ
      have h6 := hf.pot y
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul]
    calc |τ - U y| * |Real.exp (2 * Y y) - 1| ≤ 2 * B * (2 * (2 * ζ)) :=
          mul_le_mul h4 (h3.trans (by linarith)) (abs_nonneg _) (by linarith)
      _ = 8 * B * ζ := by ring
  have n1 := t1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right t1' (Real.sqrt_nonneg _)) hζ.le)
  have n2 := t2.trans (mul_le_mul hρn hmN (Real.sqrt_nonneg _) hres)
  have n3 := t3.trans (mul_le_mul t3' hmN (Real.sqrt_nonneg _) (by positivity))
  rw [e1]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add n1 n2) n3).trans ?_)
  have h7 : res * N ≤ 10 * B * (res * N) :=
    le_mul_of_one_le_left (mul_nonneg hres hN0) (by linarith)
  calc ζ * (2 * B * N) + res * N + 8 * B * ζ * N ≤
        ζ * (2 * B * N) + 10 * B * (res * N) + 8 * B * ζ * N := by linarith
    _ = 10 * B * (res + ζ) * N := by ring

/-- The lower bound of the form with the potential of the trial vector, in the proof of
(5.5) [pt:res]. -/
private lemma root_lower {lam h τ B res I ζ : ℝ} (hB : 1 ≤ B) (hlam : 0 < lam) (hh : 0 < h)
    (hτ : |τ| ≤ B) {r R : ℕ} {f : Plane → ℂ} {U : Plane → ℝ}
    (hf : TrialData h τ r B res I f U) (hζ4 : ζ ≤ 1 / 4)
    {ω ω' Y : Plane → ℝ} (hω : ∀ y ∈ cbox R, lam * (ω' y - ω y) = -(h ^ 2 * -U y))
    (hY : ∀ y ∈ cbox R, |Y y| ≤ ζ)
    (hform : ∀ v : Plane → ℂ, (∀ y ∉ cbox R, v y = 0) →
      |localForm lam h ω (gaugeMul Y v) - kinetic h v| ≤ ζ * (kinetic h v + mass v))
    {v : Plane → ℂ} (hv : ∀ y ∉ cbox R, v y = 0) :
    (5 * B)⁻¹ * kinetic h v - 5 * B * 1 * mass v ≤
      localForm lam h ω' (gaugeMul Y v) + τ * mass (gaugeMul Y v) := by
  have hg := root_gauge_supp hv Y
  have hmv := root_mass_nonneg v
  have hkv := root_kinetic_nonneg h v
  rw [root_form_split hlam hh.ne' τ (g := fun y => -U y) hω hg]
  have h1 := (abs_le.1 (hform v hv)).1
  have h2 : -(2 * B * mass (gaugeMul Y v)) ≤
      ∑ y ∈ cbox R, (τ + -U y) * ‖gaugeMul Y v y‖ ^ 2 := by
    rw [root_mass_eq hg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have h5 := (abs_le.1 hτ).1
    have h6 := (hf.pot y).2
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h3 : mass (gaugeMul Y v) ≤ 2 * mass v := by
    refine (root_mass_gauge hv hY).trans (mul_le_mul_of_nonneg_right ?_ hmv)
    have h4 : Real.exp (1 / 2) ≤ 2 := by
      have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have h6 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2)]
    exact (Real.exp_le_exp.2 (by linarith)).trans h4
  have h4 : (5 * B)⁻¹ ≤ 1 / 5 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h5 := mul_le_mul_of_nonneg_right h4 hkv
  have h6 := mul_le_mul_of_nonneg_right hζ4 (add_nonneg hkv hmv)
  have h7 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * B)
  have h8 := mul_le_mul_of_nonneg_right hB hmv
  linarith

/-- (5.5) [pt:res]: if the potential `W` on the square is the sum of a field `V` with the gauge of
(3.2) [gauge:close] at the precision `ζ` and of `λ s U` with a trial potential `U`, then the Schur
complement has an eigenvalue of size at most `C (res + ζ)`, for every exterior and both signs. The
constant depends on the bound `B` of the data and not on their radius. -/
theorem root_near {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s : ℝ, IsEdgeSign sg →
    0 < lam → lam ≤ 1 → 1 ≤ s → lam * Real.sqrt s ≤ 1 → ∀ (l : ℕ) [NeZero l] (x : Site l) (R : ℕ),
    2 * R + 2 ≤ l → ∀ (τ res I ζ : ℝ) (r : ℕ) (f : Plane → ℂ) (U : Plane → ℝ), |τ| ≤ B →
    TrialData (lam * Real.sqrt s) τ r B res I f U → 0 ≤ res → res ≤ 1 → 0 < ζ → ζ ≤ 1 / 4 →
    r + scaleLen lam s + 2 ≤ R → ∀ V W : Site l → ℝ,
    FormClose lam (lam * Real.sqrt s) ζ (cbox R) (torusPull x V) →
    (∀ y ∈ cbox R, torusPull x W y = torusPull x V y + lam * s * U y) →
      ∃ i, |(schurOn_isHermitian (torusK_isHermitian sg lam ((lam * Real.sqrt s) ^ 2)⁻¹
        (shiftedEdge lam + (lam * Real.sqrt s) ^ 2 * τ) W) (tball x R)).eigenvalues i| ≤
          C * (res + ζ) := by
  obtain ⟨C, hC, key⟩ := torus_root_near (C₀ := 5 * B) (by linarith)
  refine ⟨C * (125 * B ^ 2), by positivity, ?_⟩
  intro sg lam s hsg hlam hlam1 hs hh1 l _ x R hl τ res I ζ r f U hτ hf hres hres1 hζ hζ4 hR V W
    hV hW
  obtain ⟨Y, hY, hform⟩ := hV
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hhsq : (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hω : ∀ y ∈ cbox R, lam * (torusPull x W y - torusPull x V y) =
      -((lam * Real.sqrt s) ^ 2 * -U y) := fun y hy => by
    rw [hW y hy, hhsq]
    ring
  have hrζ : 0 ≤ res + ζ := by linarith
  have hη : 0 ≤ 10 * B * (res + ζ) := mul_nonneg (by linarith) hrζ
  obtain ⟨i, hi⟩ := key sg lam s hsg hlam hlam1 hs hh1 l x R hl W Y f τ 1 (10 * B * (res + ζ)) 0
    le_rfl hη le_rfl (fun y hy => (hY y hy).trans (by linarith)) hf.unit
    (fun y hy => by have := hf.supp y hy; omega)
    (fun v hv => root_lower hB hlam hh hτ hf hζ4 hω hY hform hv)
    (fun v hv => by
      rw [zero_mul, add_zero]
      exact root_upper hB hlam hh hτ (by omega) hf hres hζ hζ4 hω hY hform hv)
  refine ⟨i, hi.trans ?_⟩
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [Real.sqrt_one, mul_one]
  have hB2 : B ≤ B ^ 2 := by nlinarith
  refine max_le ?_ (max_le ?_ (by positivity))
  · have h1 : (res + ζ) ^ 2 ≤ 5 / 4 * (res + ζ) := by nlinarith
    calc (10 * B * (res + ζ)) ^ 2 = 100 * B ^ 2 * (res + ζ) ^ 2 := by ring
      _ ≤ 100 * B ^ 2 * (5 / 4 * (res + ζ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 125 * B ^ 2 * (res + ζ) := by ring
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hrζ

end AndersonEdge
