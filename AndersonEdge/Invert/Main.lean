module

public import AndersonEdge.Count.Tail
public import AndersonEdge.Invert.Radius

/-!
# The limit theorem in physical units

(69.2) [disp:limit:2] for tori and the plane at both edges, and the estimate (2.9) [eq:C] of
Theorem 2 [th:law] for the intensity.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-! ### Auxiliary statements -/

/-- The range of energies for the finite radius `R = L^θ` of §69.6 [ss:limit:6]: for `|v| ≤ b log L`
the radius is at most `L`, the mesh `L⁻¹` is at most `R^{-A}`, and `e^{C(1 + |v|)} ≤ R`. -/
private theorem units_range {C A : ℝ} (hC : 0 < C) (hA : 0 < A) :
    ∃ b₁ θ L₁ : ℝ, 0 < b₁ ∧ 0 < θ ∧ 1 < L₁ ∧ ∀ b : ℝ, b ≤ b₁ → ∀ L : ℝ, L₁ ≤ L →
      L ^ θ ≤ L ∧ L⁻¹ ≤ (L ^ θ) ^ (-A) ∧
        ∀ v : ℝ, |v| ≤ b * Real.log L → Real.exp (C * (1 + |v|)) ≤ L ^ θ := by
  obtain ⟨θ, hθ0, hθ1, hθA⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * A ≤ 1 := by
    have hm : 0 < max A 1 := lt_max_of_lt_left hA
    refine ⟨1 / max A 1, by positivity, (div_le_one hm).2 (le_max_right _ _), ?_⟩
    rw [one_div_mul_eq_div]
    exact (div_le_one hm).2 (le_max_left _ _)
  refine ⟨θ / (2 * C), θ, Real.exp (2 * C / θ), by positivity, hθ0,
    Real.one_lt_exp_iff.2 (by positivity), fun b hb L hL => ?_⟩
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hL
  have hlog : 2 * C / θ ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  have hlog0 : 0 < Real.log L := lt_of_lt_of_le (by positivity) hlog
  have hL1 : 1 ≤ L := ((Real.log_pos_iff hL0.le).1 hlog0).le
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hL1 hθ1).trans_eq (Real.rpow_one L), ?_,
    fun v hv => ?_⟩
  · rw [← Real.rpow_mul hL0.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · rw [Real.rpow_def_of_pos hL0]
    refine Real.exp_le_exp.2 ?_
    have h1 : 2 * C ≤ Real.log L * θ := (div_le_iff₀ hθ0).1 hlog
    have h2 : C * |v| ≤ C * (θ / (2 * C) * Real.log L) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hb hlog0.le)) hC.le
    have h3 : C * (θ / (2 * C) * Real.log L) = θ * Real.log L / 2 := by field_simp
    linarith

/-- The size of the error: the finite-radius error `C R⁻¹` and the lattice error `2h` of the radius,
for both signs of a test, are at most `L^{-θ/2}` at `R = L^θ`. -/
private theorem units_error {C θ h L : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hL1 : 1 ≤ L)
    (hhL : h ≤ L⁻¹) (hR : L ^ θ ≤ L) (hL : (6 * C + 4) ^ (2 / θ) ≤ L) :
    2 * (C * (L ^ θ) ^ (-(1 : ℝ)) + 2 * h * (1 + C * (L ^ θ) ^ (-(1 : ℝ)))) ≤ L ^ (-(θ / 2)) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = L ^ (-(θ / 2)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (L ^ θ) ^ (-(1 : ℝ)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have e1 : u = w * w := by
    rw [hu, hw, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    ring_nf
  have e2 : h ≤ u := by
    rw [hu, Real.rpow_neg_one]
    exact hhL.trans (inv_anti₀ (by positivity) hR)
  have e3 : u ≤ 1 := by
    rw [hu]
    exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_rpow hL1 hθ.le) (by norm_num)
  have e4 : 6 * C + 4 ≤ L ^ (θ / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hL (show 0 ≤ θ / 2 by positivity)
    rwa [← Real.rpow_mul (by positivity), show 2 / θ * (θ / 2) = 1 by field_simp,
      Real.rpow_one] at h1
  have e5 : (6 * C + 4) * w ≤ 1 := by
    rw [hw, Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact e4
  have e6 : C * u ≤ C := mul_le_of_le_one_right hC.le e3
  rw [← hu, ← hw]
  calc 2 * (C * u + 2 * h * (1 + C * u)) ≤ 2 * (C * u + 2 * u * (1 + C)) := by gcongr
    _ = (6 * C + 4) * w * w := by rw [e1]; ring
    _ ≤ 1 * w := by gcongr
    _ = w := one_mul w

/-- The upper integral of the positive part is at least the integral. -/
private theorem units_ofReal_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
    lintegral_congr fun x => by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hf.pos_part
    (ae_of_all _ fun x => le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun x => le_max_left _ _)

/-- A continuous function is integrable on a bounded window. -/
private theorem units_integrable {f : ℝ → ℝ} (hf : Continuous f) {I : Set ℝ} {a b : ℝ}
    (hI : I ⊆ Set.Icc a b) : IntegrableOn f I :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set hI

/-- A number between the integrals of `(f - g)⁺` and of `f + g` over a bounded window is within
`∫ g` of `∫ f`. -/
private theorem units_between {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v) {I : Set ℝ} {x y : ℝ} (hI : I ⊆ Set.Icc x y)
    {a : ENNReal} (h1 : ∫⁻ v in I, ENNReal.ofReal (f v - g v) ≤ a)
    (h2 : a ≤ ∫⁻ v in I, ENNReal.ofReal (f v + g v)) :
    |a.toReal - ∫ v in I, f v| ≤ ∫ v in I, g v := by
  have i1 := units_integrable hf hI
  have i2 := units_integrable hg hI
  have h0 : ∀ v, 0 ≤ f v + g v := fun v => add_nonneg (hf0 v) (hg0 v)
  have h3 : a ≤ ENNReal.ofReal (∫ v in I, (f v + g v)) :=
    h2.trans (ofReal_integral_eq_lintegral_ofReal (i1.add i2) (ae_of_all _ h0)).symm.le
  have h4 : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
  have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_ofReal (integral_nonneg h0), integral_add i1 i2] at h5
  have h6 : ∫ v in I, (f v - g v) ≤ a.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h4).1 ((units_ofReal_le (i1.sub i2)).trans h1)
  rw [integral_sub i1 i2] at h6
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The positive part of a test is a test. -/
private theorem units_pos_part {φ : ℝ → ℝ} (h : ∀ x, |φ x| ≤ 1) (h' : LipschitzWith 1 φ) :
    (∀ x, |max (φ x) 0| ≤ 1) ∧ LipschitzWith 1 fun x => max (φ x) 0 :=
  ⟨fun x => abs_le.2 ⟨by linarith [le_max_right (φ x) 0], max_le (abs_le.1 (h x)).2 zero_le_one⟩,
    h'.max_const 0⟩

/-- A test of the first level is integrable for a finite measure on curves. -/
private theorem units_test_integrable (μ : Measure Curve) [IsFiniteMeasure μ] {φ : ℝ → ℝ}
    (h : ∀ x, |φ x| ≤ 1) (h' : LipschitzWith 1 φ) : Integrable (fun F : Curve => φ F.hit) μ :=
  Integrable.of_bound (h'.continuous.measurable.comp measurable_curve_hit).aestronglyMeasurable 1
    (ae_of_all _ fun _ => h _)

/-- One energy: if the tests of the first level under `κ` and `μ` differ by at most `ε μ(1)`, then
the positive part of a test under `μ` is between the integrals of `(φ ∓ 2h)⁺` under `κ`, with the
error `ε + 2h(1 + ε)` relative to the mass. -/
private theorem units_fibre {κ μ : Measure Curve} [IsFiniteMeasure κ] {ε h : ℝ} (hh : 0 ≤ h)
    {φ : ℝ → ℝ} (h1 : ∀ x, |φ x| ≤ 1) (h2 : LipschitzWith 1 φ)
    (H : ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
      |∫ F, φ F.hit ∂κ - ∫ F, φ F.hit ∂μ| ≤ ε * μ.real Set.univ) :
    ENNReal.ofReal (∫ F, max (φ F.hit) 0 ∂μ - (ε + 2 * h * (1 + ε)) * μ.real Set.univ) ≤
        ∫⁻ F, ENNReal.ofReal (φ F.hit - 2 * h) ∂κ ∧
      ∫⁻ F, ENNReal.ofReal (φ F.hit + 2 * h) ∂κ ≤
        ENNReal.ofReal (∫ F, max (φ F.hit) 0 ∂μ + (ε + 2 * h * (1 + ε)) * μ.real Set.univ) := by
  obtain ⟨p1, p2⟩ := units_pos_part h1 h2
  have a1 := abs_le.1 (H _ p1 p2)
  have a2 := H (fun _ => 1) (fun _ => by norm_num) (LipschitzWith.const' 1)
  simp only [integral_const, smul_eq_mul, mul_one] at a2
  have a3 : 2 * h * κ.real Set.univ ≤ 2 * h * ((1 + ε) * μ.real Set.univ) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 a2).2]) (by positivity)
  have i1 : Integrable (fun F : Curve => max (φ F.hit) 0) κ := units_test_integrable κ p1 p2
  have i2 : Integrable (fun _ : Curve => 2 * h) κ := integrable_const _
  have e0 : ∫ _ : Curve, 2 * h ∂κ = 2 * h * κ.real Set.univ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  have e1 : ∫ F : Curve, (max (φ F.hit) 0 - 2 * h) ∂κ =
      ∫ F : Curve, max (φ F.hit) 0 ∂κ - 2 * h * κ.real Set.univ := by
    rw [integral_sub i1 i2, e0]
  have e2 : ∫ F : Curve, (max (φ F.hit) 0 + 2 * h) ∂κ =
      ∫ F : Curve, max (φ F.hit) 0 ∂κ + 2 * h * κ.real Set.univ := by
    rw [integral_add i1 i2, e0]
  constructor
  · calc _ ≤ ENNReal.ofReal (∫ F : Curve, (max (φ F.hit) 0 - 2 * h) ∂κ) :=
          ENNReal.ofReal_le_ofReal (by rw [e1]; linarith)
      _ ≤ ∫⁻ F : Curve, ENNReal.ofReal (max (φ F.hit) 0 - 2 * h) ∂κ := units_ofReal_le (i1.sub i2)
      _ ≤ _ := lintegral_mono fun F => by
          rcases le_total (φ F.hit) 0 with h0 | h0
          · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos (by linarith)]
            exact zero_le
          · rw [max_eq_left h0]
  · calc _ ≤ ∫⁻ F : Curve, ENNReal.ofReal (max (φ F.hit) 0 + 2 * h) ∂κ :=
          lintegral_mono fun F => ENNReal.ofReal_le_ofReal
            (by linarith [le_max_left (φ F.hit) 0])
      _ = ENNReal.ofReal (∫ F : Curve, (max (φ F.hit) 0 + 2 * h) ∂κ) :=
          (ofReal_integral_eq_lintegral_ofReal (i1.add i2)
            (ae_of_all _ fun F => add_nonneg (le_max_right _ _) (by positivity))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [e2]; linarith)

/-- The length `L` is at most the inverse mesh. -/
private theorem units_size_le (X : Space) (h : ℝ) : X.sizeL h ≤ h⁻¹ := by
  cases X with
  | plane => simp only [Space.sizeL, le_refl]
  | torus l hl => simp only [Space.sizeL, min_le_left]

/-- The scaled side of the space is at least every `R ≤ L`. -/
private theorem units_side (X : Space) {h R : ℝ} (hh : 0 < h) (hR : R ≤ X.sizeL h) :
    X.SideGE (R / h) := by
  cases X with
  | plane => simp only [Space.SideGE]
  | torus l hl =>
    simp only [Space.sizeL] at hR
    simp only [Space.SideGE]
    exact (div_le_iff₀ hh).2 (hR.trans (min_le_right _ _))

/-- The window `|v| ≤ b log L` lies in the strip of the plane for `b ≤ 1/(2C)` and `L ≥ e^{8C}`. -/
private theorem units_strip {C b h L v : ℝ} (hC : 0 < C) (hb : b ≤ 1 / (2 * C))
    (hL : Real.exp (8 * C) ≤ L) (hLh : L ≤ h⁻¹) (hv : |v| ≤ b * Real.log L) :
    |v| + 3 < C⁻¹ * Real.log (1 / h) := by
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hL
  have h1 : 8 * C ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  have h2 : Real.log L ≤ Real.log (1 / h) := by
    rw [one_div]
    exact Real.log_le_log hL0 hLh
  have h3 : b * Real.log L ≤ 1 / (2 * C) * Real.log L :=
    mul_le_mul_of_nonneg_right hb (by linarith)
  have h4 : 8 ≤ C⁻¹ * Real.log L := by
    rw [inv_mul_eq_div, le_div_iff₀ hC]
    exact h1
  have h5 : 1 / (2 * C) * Real.log L = C⁻¹ * Real.log L / 2 := by field_simp
  have h6 : C⁻¹ * Real.log L ≤ C⁻¹ * Real.log (1 / h) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- The mean of a test of the first level under `μ(v)` is continuous in the energy. -/
private theorem units_test_continuous (hL : LastTest) (hG : GrowTest) {φ : ℝ → ℝ}
    (h1 : ∀ x, |φ x| ≤ 1) (h2 : LipschitzWith 1 φ) :
    Continuous fun v => ∫ F, φ F.hit ∂limitLaw v :=
  hitMean_continuous hL hG (BoundedContinuousFunction.ofNormedAddCommGroup φ h2.continuous 1 h1)

/-- The integral of a test over the window is the difference for its positive and negative part. -/
private theorem units_split (hL : LastTest) (hG : GrowTest) {φ : ℝ → ℝ} (h1 : ∀ x, |φ x| ≤ 1)
    (h2 : LipschitzWith 1 φ) {I : Set ℝ} {x y : ℝ} (hI : I ⊆ Set.Icc x y) :
    ∫ v in I, ∫ F, φ F.hit ∂limitLaw v = (∫ v in I, ∫ F, max (φ F.hit) 0 ∂limitLaw v) -
      ∫ v in I, ∫ F, max (-φ F.hit) 0 ∂limitLaw v := by
  have hn : ∀ x, |-φ x| ≤ 1 := fun x => by rw [abs_neg]; exact h1 x
  obtain ⟨p1, p2⟩ := units_pos_part h1 h2
  obtain ⟨p3, p4⟩ := units_pos_part hn h2.neg
  rw [← integral_sub (units_integrable (units_test_continuous hL hG p1 p2) hI)
    (units_integrable (units_test_continuous hL hG p3 p4) hI)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have := (limitLaw_spec hL hG).1 v
  dsimp only
  rw [← integral_sub (units_test_integrable _ p1 p2) (units_test_integrable _ p3 p4)]
  refine integral_congr_ae (ae_of_all _ fun F => ?_)
  dsimp only
  rcases le_total (φ F.hit) 0 with h0 | h0
  · rw [max_eq_right h0, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h0, max_eq_right (by linarith)]
    ring

/-- The quotient of two quantities with relative error `u²` against `m`, for `4u ≤ 1`. -/
private theorem units_quotient {n d x m u : ℝ} (hm : 0 < m) (hu : 0 < u) (hu4 : 4 * u ≤ 1)
    (hx : |x| ≤ m) (h1 : |n - x| ≤ u * u * m) (h2 : |d - m| ≤ u * u * m) :
    |n / d - x / m| ≤ u := by
  have h3 : u * u * m ≤ m / 2 := by nlinarith [mul_pos hu hm]
  have hd : m / 2 ≤ d := by linarith [(abs_le.1 h2).1]
  have hd0 : 0 < d := by linarith
  have key : n / d - x / m = ((n - x) * m + x * (m - d)) / (d * m) := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (mul_pos hd0 hm), div_le_iff₀ (mul_pos hd0 hm)]
  calc |(n - x) * m + x * (m - d)| ≤ |n - x| * m + |x| * |d - m| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hm, abs_sub_comm m d]
    _ ≤ u * u * m * m + m * (u * u * m) := by gcongr
    _ = 4 * u * (u * (m / 2 * m)) := by ring
    _ ≤ 1 * (u * (d * m)) := by gcongr
    _ = u * (d * m) := one_mul _

/-! ### The limit theorem -/

/-- **(69.2) [disp:limit:2].** For `L = min(h⁻¹, lh)` on a torus and `L = h⁻¹` on the plane, for all
large `L`, both edges and every Borel window `I` in `|v| ≤ b log L`, the intensity of a test of `hr`
per scaled area is within `L^{-γ} ∫_I ρ` of `∫_I m_v(φ) dv`; the same for the full intensity. -/
theorem radius_intensity (hL : LastTest) (hG : GrowTest) : ∃ b γ L₀ : ℝ, 0 < b ∧ 0 < γ ∧ 1 < L₀ ∧
    ∀ h : ℝ, 0 < h → ∀ sg, IsEdgeSign sg → ∀ X : Space, L₀ ≤ X.sizeL h → ∀ I : Set ℝ,
    MeasurableSet I → I ⊆ Set.Icc (-(b * Real.log (X.sizeL h))) (b * Real.log (X.sizeL h)) →
      (∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
        |(h ^ 2)⁻¹ * X.markedMean (invDisorder h) (branchSet sg h I) (fun r => φ (h * r)) -
          ∫ v in I, ∫ F, φ F.hit ∂limitLaw v| ≤
            X.sizeL h ^ (-γ) * ∫ v in I, (limitLaw v).real Set.univ) ∧
      |(h ^ 2)⁻¹ * (X.total (invDisorder h) (branchSet sg h I) fun _ => 1).toReal -
        ∫ v in I, (limitLaw v).real Set.univ| ≤
          X.sizeL h ^ (-γ) * ∫ v in I, (limitLaw v).real Set.univ := by
  obtain ⟨C₃, hC₃, H1⟩ := radius_law hL hG
  obtain ⟨A, C, hA, hC, H1⟩ := H1 1 le_rfl
  obtain ⟨C₀, h₀, hC₀, hh₀, -, H2⟩ := curveMeasure_value hL hG
  have hmc : Continuous fun v => (limitLaw v).real Set.univ :=
    (limitLaw_mass_bounds hL hG).1.continuous
  obtain ⟨b₁, θ, L₁, hb₁, hθ, hL₁, hr⟩ := units_range (C := C₃) (A := A) (by linarith) hA
  refine ⟨min b₁ (1 / (2 * C₀)), θ / 2, max (max L₁ (Real.exp (8 * C₀)))
    (max h₀⁻¹ ((6 * C + 4) ^ (2 / θ))), by positivity, by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left hL₁), ?_⟩
  intro h hh sg hsg X hX I hI hIs
  have hLh := units_size_le X h
  have hside := fun R => units_side X (R := R) hh
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = X.sizeL h := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min b₁ (1 / (2 * C₀)) := ⟨_, rfl⟩
  rw [← hLd] at hX hLh hside ⊢
  rw [← hLd, ← hb] at hIs
  have hL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hL2 : Real.exp (8 * C₀) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hL3 : h₀⁻¹ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hL4 : (6 * C + 4) ^ (2 / θ) ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hL0 : 0 < L := by linarith
  have hhL : h ≤ L⁻¹ := (le_inv_comm₀ hL0 hh).1 hLh
  have hhh : h ≤ h₀ := hhL.trans (inv_le_of_inv_le₀ hh₀ hL3)
  obtain ⟨r1, r2, r3⟩ := hr b (hb.trans_le (min_le_left _ _)) L hL1
  have hS : ∀ v ∈ I, |v| ≤ b * Real.log L := fun v hv => abs_le.2 (hIs hv)
  obtain ⟨V1, V2⟩ := H2 h hh hhh sg hsg X I hI fun v hv =>
    units_strip hC₀ (hb.trans_le (min_le_right _ _)) hL2 hLh (hS v hv)
  have hF := fun v (hv : v ∈ I) => H1 h (L ^ θ) v hh (hhL.trans r2) (r3 v (hS v hv)) X
    (hside _ r1) sg hsg
  have hsm := units_error hC hθ (by linarith) hhL r1 hL4
  -- the error `ε` of the finite radius and `ε'` with the lattice radius
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = C * (L ^ θ) ^ (-(1 : ℝ)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  simp only [← hε] at hF hsm
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε + 2 * h * (1 + ε) := ⟨_, rfl⟩
  have hεε : ε ≤ ε' := by
    have h1 : 0 < 2 * h * (1 + ε) := by positivity
    linarith
  rw [← hε'] at hsm
  have hρ0 : ∀ v, 0 ≤ (limitLaw v).real Set.univ := fun v => measureReal_nonneg
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ v in I, (limitLaw v).real Set.univ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm.symm ▸ integral_nonneg hρ0
  have hh2 : (ENNReal.ofReal (h ^ 2)⁻¹).toReal = (h ^ 2)⁻¹ :=
    ENNReal.toReal_ofReal (by positivity)
  rw [← hm]
  constructor
  · intro φ hφ hφ'
    -- the intensity of the positive part of a test
    have one : ∀ ψ : ℝ → ℝ, (∀ x, |ψ x| ≤ 1) → LipschitzWith 1 ψ →
        |(h ^ 2)⁻¹ * (X.intensity (invDisorder h) (branchSet sg h I)
          fun _ r => ENNReal.ofReal (ψ (h * r))).toReal -
            ∫ v in I, ∫ F, max (ψ F.hit) 0 ∂limitLaw v| ≤ ε' * m := by
      intro ψ h1 h2
      obtain ⟨p1, p2⟩ := units_pos_part h1 h2
      obtain ⟨q1, q2⟩ := curveIntensity_hit X hh (branchSet sg h I) h2
      have hψ : Measurable fun F : Curve => ψ F.hit :=
        h2.continuous.measurable.comp measurable_curve_hit
      have u1 := V1 _ (hψ.sub_const (2 * h)).ennreal_ofReal
      have u2 := V1 _ (hψ.add_const (2 * h)).ennreal_ofReal
      have h3 := units_between (I := I) (units_test_continuous hL hG p1 p2) (hmc.const_mul ε')
        (fun v => integral_nonneg fun F => le_max_right _ _)
        (fun v => mul_nonneg (hε0.le.trans hεε) (hρ0 v)) hIs
        (a := ENNReal.ofReal (h ^ 2)⁻¹ * X.intensity (invDisorder h) (branchSet sg h I)
          fun _ r => ENNReal.ofReal (ψ (h * r))) ?_ ?_
      · rwa [ENNReal.toReal_mul, hh2, integral_const_mul, ← hm] at h3
      · refine le_trans ?_ (mul_le_mul_right q1 _)
        rw [← u1]
        refine setLIntegral_mono' hI fun v hv => ?_
        have := (hF v hv).1
        rw [hε']
        exact (units_fibre hh.le h1 h2 (hF v hv).2).1
      · refine (mul_le_mul_right q2 _).trans ?_
        rw [← u2]
        refine setLIntegral_mono' hI fun v hv => ?_
        have := (hF v hv).1
        rw [hε']
        exact (units_fibre hh.le h1 h2 (hF v hv).2).2
    have o1 := abs_le.1 (one φ hφ hφ')
    have o2 := abs_le.1 (one (fun x => -φ x) (fun x => by rw [abs_neg]; exact hφ x) hφ'.neg)
    have w : 2 * ε' * m ≤ L ^ (-(θ / 2)) * m := mul_le_mul_of_nonneg_right hsm hm0
    rw [units_split hL hG hφ hφ' hIs, Space.markedMean, mul_sub]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hm1 : ∀ v ∈ I, |(X.curveMeasure sg h v).real Set.univ - (limitLaw v).real Set.univ| ≤
        ε * (limitLaw v).real Set.univ := fun v hv => by
      have h1 := (hF v hv).2 (fun _ => 1) (fun _ => by norm_num) (LipschitzWith.const' 1)
      simpa only [integral_const, smul_eq_mul, mul_one] using h1
    have hof : ∀ v ∈ I, ENNReal.ofReal ((X.curveMeasure sg h v).real Set.univ) =
        X.curveMeasure sg h v Set.univ := fun v hv => by
      have := (hF v hv).1
      exact ofReal_measureReal
    have h3 := units_between (I := I) hmc (hmc.const_mul ε) hρ0
      (fun v => mul_nonneg hε0.le (hρ0 v)) hIs
      (a := ENNReal.ofReal (h ^ 2)⁻¹ * X.total (invDisorder h) (branchSet sg h I) fun _ => 1) ?_ ?_
    · rw [ENNReal.toReal_mul, hh2, integral_const_mul, ← hm] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hm0)
    · rw [← V2]
      refine setLIntegral_mono' hI fun v hv => ?_
      rw [← hof v hv]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hm1 v hv)).1])
    · rw [← V2]
      refine setLIntegral_mono' hI fun v hv => ?_
      rw [← hof v hv]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hm1 v hv)).2])

/-- The estimate (2.9) [eq:C] of Theorem 2 [th:law] for the intensity, in the form of the clause of
`LawTarget`. -/
theorem law_intensity (hL : LastTest) (hG : GrowTest) {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    ∃ b₀ η L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ X : Space, L₀ ≤ X.sizeL lam → ∀ I, MeasurableSet I → 0 < volume I →
      I ⊆ Set.Icc (-(b₀ * Real.log (X.sizeL lam))) (b₀ * Real.log (X.sizeL lam)) →
      ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
        X.Meas (invDisorder lam) (branchSet sg lam I) (fun _ r => ENNReal.ofReal (φ (lam * r))) ∧
        0 < X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ∧
        |X.markedMean (invDisorder lam) (branchSet sg lam I) (fun r => φ (lam * r)) /
            (X.total (invDisorder lam) (branchSet sg lam I) fun _ => 1).toReal -
          (∫ v in I, ρ v * ∫ x, φ x ∂(radiusLaw v : Measure (Set.Ioi (0 : ℝ)))) /
            ∫ v in I, ρ v| ≤ X.sizeL lam ^ (-η) := by
  obtain ⟨b, γ, L₀, hb, hγ, hL₀, H1⟩ := radius_intensity hL hG
  have hρ0 := fun v => ((edgeDensity_bounds hρ).2.2 v).1
  have hm : ∀ v, (limitLaw v).real Set.univ = ρ v := fun v => by
    rw [measureReal_def, limitLaw_mass hL hG hρ v, ENNReal.toReal_ofReal (hρ0 v).le]
  have hρc : Continuous ρ := by
    have h1 : Continuous fun v => (limitLaw v).real Set.univ :=
      (limitLaw_mass_bounds hL hG).1.continuous
    simpa only [hm] using h1
  refine ⟨b, γ / 2, max L₀ (4 ^ (2 / γ)), hb, by positivity, lt_max_of_lt_left hL₀, ?_⟩
  intro h hh sg hsg X hX I hI hIv hIs φ hφ hφ'
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hL1 : L₀ ≤ X.sizeL h := (le_max_left _ _).trans hX
  have hL4 : (4 : ℝ) ^ (2 / γ) ≤ X.sizeL h := (le_max_right _ _).trans hX
  have hJ := (measurableSet_branchSet_iff hsg hh I).2 hI
  have hJv : 0 < volume (branchSet sg h I) := by
    rw [volume_branchSet hsg hh]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hIv.ne'
  refine ⟨X.meas hM hJ fun _ => measurable_const, X.total_pos hM hJ hJv, ?_⟩
  obtain ⟨R1, R2⟩ := H1 h hh sg hsg X hL1 I hI hIs
  have R1 := R1 φ hφ hφ'
  have e : ∫ v in I, ρ v * ∫ x, φ x ∂(radiusLaw v : Measure (Set.Ioi (0 : ℝ))) =
      ∫ v in I, ∫ F, φ F.hit ∂limitLaw v := integral_congr_ae (ae_of_all _ fun v => by
    dsimp only
    rw [← hm, radiusLaw_integral hL hG v hφ'.continuous.measurable])
  simp only [hm] at R1 R2
  have ir := units_integrable hρc hIs
  have hm0 : 0 < ∫ v in I, ρ v := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => (hρ0 v).le) ir).2 ?_
    rwa [Set.eq_univ_of_forall (s := Function.support ρ) fun v => (hρ0 v).ne', Set.univ_inter]
  have hxm : |∫ v in I, ∫ F, φ F.hit ∂limitLaw v| ≤ ∫ v in I, ρ v := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ir (ae_of_all _ fun v => ?_)
    have := (limitLaw_spec hL hG).1 v
    have h1 := norm_integral_le_of_norm_le_const (μ := limitLaw v) (C := 1)
      (f := fun F : Curve => φ F.hit) (ae_of_all _ fun F => hφ _)
    rwa [one_mul, hm] at h1
  have hh2 : (h ^ 2)⁻¹ ≠ 0 := by positivity
  rw [e, ← mul_div_mul_left _ _ hh2]
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = X.sizeL h := ⟨_, rfl⟩
  rw [← hLd] at R1 R2 hL1 hL4 ⊢
  have hL0 : 0 < L := by linarith
  have e2 : L ^ (-γ) = L ^ (-(γ / 2)) * L ^ (-(γ / 2)) := by
    rw [← Real.rpow_add hL0]
    ring_nf
  have e3 : 4 * L ^ (-(γ / 2)) ≤ 1 := by
    have h1 := Real.rpow_le_rpow (by positivity) hL4 (show 0 ≤ γ / 2 by positivity)
    rw [← Real.rpow_mul (by positivity), show 2 / γ * (γ / 2) = 1 by field_simp,
      Real.rpow_one] at h1
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h1
  rw [e2] at R1 R2
  exact units_quotient hm0 (by positivity) e3 hxm R1 R2

end AndersonEdge
