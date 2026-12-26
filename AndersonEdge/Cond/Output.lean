module

public import AndersonEdge.Cond.Sample

/-!
# The conditional sample mean of a torus

The outputs of §70.3 [ss:conditional:3] and §70.5 [ss:conditional:5]: (70.1) [disp:conditional:1]
for tests of the mass curve, (70.2) [disp:conditional:2] for any marked count, and the power
`C δ^{d / 6}`, `d = β / 100`, of the intensity fraction `δ`; then one record with one pair of
constants.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### The window, the marks and the signed tests -/

/-- The disorder `h⁻²` of a positive mesh is positive, §70 [conditional]. -/
private theorem output_disorder {h : ℝ} (hh : 0 < h) : 0 < invDisorder h := by
  unfold invDisorder; positivity

/-- A window of length `w` has measure `w` and a positive mean count `μ ≤ s^{2+d} w`, (70.4)
[disp:conditional:4]. -/
private theorem output_window_mean {β D sg h u w : ℝ} {I : Set ℝ} {l : ℕ} [NeZero l]
    (W : SampleWindow β D sg h u w I l) : ∃ μ : ℝ, 0 < μ ∧ stateMean l sg h I = ENNReal.ofReal μ ∧
      volume I = ENNReal.ofReal w ∧ μ ≤ (l * h) ^ (2 + β / 100) * w := by
  have hv : volume I = ENNReal.ofReal w := by
    refine le_antisymm ((measure_mono W.outer).trans_eq ?_) (le_trans ?_ (measure_mono W.inner))
    · rw [Real.volume_Icc]; exact congrArg ENNReal.ofReal (by ring)
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hh := W.inputs.big.range.h_pos
  obtain ⟨-, htop, hne⟩ := stateMean_total (l := l) W.sign hh W.meas
  have h0 := hne (by rw [hv]; exact ENNReal.ofReal_pos.2 W.pos)
  have hI : I ⊆ Set.Icc (u - 2) (u + 2) :=
    W.outer.trans (Set.Icc_subset_Icc (by linarith [W.le]) (by linarith [W.le]))
  have b := (stateMean_bounds W.sign W.inputs hI W.meas).2
  have hw := W.pos
  have hs : (0 : ℝ) < l * h := by linarith [W.inputs.big.range.R_ge]
  rw [hv, ← ENNReal.ofReal_mul (by positivity)] at b
  exact ⟨_, ENNReal.toReal_pos h0 htop, (ENNReal.ofReal_toReal htop).symm, hv,
    ENNReal.toReal_le_of_le_ofReal (by positivity) b⟩

/-- The sum of a curve test over the states is measurable in the noise, §70 [conditional]. -/
private theorem output_curve_meas {l : ℕ} [NeZero l] {M h : ℝ} (hM : 0 < M) (hh : 0 < h)
    {J : Set ℝ} (hJ : MeasurableSet J) {G : Curve → ℝ} (hG : IsBLTest G) :
    AEMeasurable (torusSum (l := l) M J fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ)))
      (noiseLaw l) :=
  aemeasurable_torusSum hM hJ (g := fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ)))
    (ENNReal.measurable_ofReal.comp (hG.lip.continuous.measurable.comp
      ((measurable_torusCurve hh).comp measurable_snd)))
    fun _ ψ c hc => by rw [torusCurve_congr h (φ := ψ) fun x => by simp [hc]]

/-- A curve test is at most one, so its sum is at most the count, §70 [conditional]. -/
private theorem output_mark_le {l : ℕ} [NeZero l] {M h : ℝ} {J : Set ℝ} {G : Curve → ℝ}
    (hG : IsBLTest G) (ω : Site l → ℝ) :
    torusSum M J (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) ω ≤
      torusSum M J (fun _ _ => 1) ω :=
  tsum_le_tsum fun _ => iSup₂_mono fun _ _ =>
    ENNReal.ofReal_le_one.2 ((le_abs_self _).trans (hG.bound _))

/-- The positive part of a test is a test, (70.1) [disp:conditional:1]. -/
private theorem output_pos_test {G : Curve → ℝ} (hG : IsBLTest G) :
    IsBLTest fun F => max (G F) 0 := by
  refine ⟨fun F => ?_, hG.lip.max_const 0⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hG.bound F)) zero_le_one

/-- The negative of a test is a test, (70.1) [disp:conditional:1]. -/
private theorem output_neg_test {G : Curve → ℝ} (hG : IsBLTest G) : IsBLTest fun F => -G F :=
  ⟨fun F => by rw [abs_neg]; exact hG.bound F, hG.lip.neg⟩

/-- The positive part of a real number has the same image in `[0, ∞]`, §70.5
[ss:conditional:5]. -/
private theorem output_ofReal_max (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- The two bounds of (70.1) [disp:conditional:1] as one bound of real numbers: the conditional
mean `a / p` is within `e` of the intensity mean `R`. -/
private theorem output_real_ratio {a R p : ℝ≥0∞} {e : ℝ} (he : 0 ≤ e) (hp : p ≠ 0) (hpt : p ≠ ∞)
    (hR : R ≠ ∞) (h1 : a ≤ R * p + ENNReal.ofReal e * p)
    (h2 : R * p ≤ a + ENNReal.ofReal e * p) : |a.toReal / p.toReal - R.toReal| ≤ e := by
  have hat : a ≠ ∞ := ne_top_of_le_ne_top (by finiteness) h1
  have p0 : 0 < p.toReal := ENNReal.toReal_pos hp hpt
  have k1 := ENNReal.toReal_mono (by finiteness) h1
  have k2 := ENNReal.toReal_mono (by finiteness) h2
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at k1 k2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal he] at k1 k2
  have e1 : a.toReal / p.toReal * p.toReal = a.toReal := div_mul_cancel₀ _ p0.ne'
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ p0
    rw [sub_mul, e1]; linarith
  · refine le_of_mul_le_mul_right ?_ p0
    rw [sub_mul, e1]; linarith

/-! ### The three regimes of the window -/

/-- **The smallest windows, §70.1 [ss:conditional:1]**: if the pair mean of the count is at most
`ε μ` with `ε ≤ 1`, the mean of `S / N` is `E S / μ` times `P(N > 0)` up to `ε P(N > 0)`. -/
private theorem output_small_row {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N S : Ω → ℝ≥0∞}
    (hN : IsCount P N) (hS : AEMeasurable S P) (hle : ∀ᵐ ω ∂P, S ω ≤ N ω)
    (hμ0 : ∫⁻ ω, N ω ∂P ≠ 0) (hμ : ∫⁻ ω, N ω ∂P ≠ ∞) {ε : ℝ} (hε : ε ≤ 1)
    (hp : pairMean P N ≤ ENNReal.ofReal ε * ∫⁻ ω, N ω ∂P) :
    ∫⁻ ω, S ω / N ω ∂P ≤ (∫⁻ ω, S ω ∂P) / (∫⁻ ω, N ω ∂P) * P {ω | N ω ≠ 0} +
        ENNReal.ofReal ε * P {ω | N ω ≠ 0} ∧
      (∫⁻ ω, S ω ∂P) / (∫⁻ ω, N ω ∂P) * P {ω | N ω ≠ 0} ≤ ∫⁻ ω, S ω / N ω ∂P +
        ENNReal.ofReal ε * P {ω | N ω ≠ 0} := by
  set μ := ∫⁻ ω, N ω ∂P with hμd
  set p := P {ω | N ω ≠ 0} with hpd
  set R := (∫⁻ ω, S ω ∂P) / μ with hR
  have R1 : R ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact lintegral_mono_ae hle)
  have hRμ : R * μ = ∫⁻ ω, S ω ∂P := ENNReal.div_mul_cancel hμ0 hμ
  obtain ⟨a1, a2⟩ := count_prob hN
  obtain ⟨b1, b2⟩ := count_fraction hN hS hle
  rw [← hμd, ← hpd] at a1 a2
  have hμp : μ ≤ 2 * p := by
    have h6 : 2 * μ ≤ 2 * p + μ := a2.trans (by
      gcongr
      exact hp.trans (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hε)))
    rw [two_mul μ] at h6
    exact (ENNReal.add_le_add_iff_right hμ).1 h6
  have hp' : pairMean P N ≤ 2 * (ENNReal.ofReal ε * p) := by
    calc _ ≤ ENNReal.ofReal ε * (2 * p) := hp.trans (by gcongr)
      _ = _ := by ring
  have a3 : μ ≤ p + ENNReal.ofReal ε * p := by
    have h6 : 2 * μ ≤ 2 * (p + ENNReal.ofReal ε * p) := by
      rw [mul_add]; exact a2.trans (by gcongr)
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h6
  have b3 : ∫⁻ ω, S ω ∂P ≤ ∫⁻ ω, S ω / N ω ∂P + ENNReal.ofReal ε * p := by
    have h6 : 2 * ∫⁻ ω, S ω ∂P ≤ 2 * (∫⁻ ω, S ω / N ω ∂P + ENNReal.ofReal ε * p) := by
      rw [mul_add]; exact b2.trans (by gcongr)
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h6
  constructor
  · calc _ ≤ R * μ := b1.trans hRμ.ge
      _ ≤ R * (p + ENNReal.ofReal ε * p) := by gcongr
      _ = R * p + R * (ENNReal.ofReal ε * p) := by ring
      _ ≤ R * p + 1 * (ENNReal.ofReal ε * p) := by gcongr
      _ = _ := by rw [one_mul]
  · calc R * p ≤ R * μ := by gcongr
      _ = _ := hRμ
      _ ≤ _ := b3

/-- An absolute error `8 η μ` is at most `32 η max(1, μ)` times `P(N > 0)` if
`P(N > 0) ≥ min(1, μ) / 4`, §70.3 [ss:conditional:3]. -/
private theorem output_relative {p : ℝ≥0∞} {η μ : ℝ} (hη : 0 ≤ η)
    (hp : ENNReal.ofReal (min 1 μ / 4) ≤ p) :
    8 * (ENNReal.ofReal η * ENNReal.ofReal μ) ≤ ENNReal.ofReal (32 * (η * max 1 μ)) * p := by
  calc 8 * (ENNReal.ofReal η * ENNReal.ofReal μ)
      = ENNReal.ofReal (32 * (η * max 1 μ)) * ENNReal.ofReal (min 1 μ / 4) := by
        rw [← ENNReal.ofReal_mul hη, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        have e : max 1 μ * min 1 μ = μ := by rw [max_mul_min, one_mul]
        exact congrArg ENNReal.ofReal (by linear_combination (-8 * η) * e)
    _ ≤ _ := by gcongr

/-- For `μ ≤ s^d` the error of the comparison and of the pairs, times `max 1 μ`, is at most a
constant times `s^{-19 d}`, §70.3 [ss:conditional:3]. -/
private theorem output_mid_row {s β μ C₁ C₂ : ℝ} (hs : 1 ≤ s) (hβ : 0 < β) (hβ' : β < 1 / 152)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hμ : μ ≤ s ^ (β / 100)) :
    (C₁ * s ^ (-(20 * (β / 100))) + C₂ * (s ^ (-1 : ℝ) * μ + s ^ (-(20 * (β / 100))))) * max 1 μ ≤
      (C₁ + 2 * C₂) * s ^ (-(19 * (β / 100))) := by
  have hs0 : 0 < s := by linarith
  have h1 : max 1 μ ≤ s ^ (β / 100) := max_le (Real.one_le_rpow hs (by positivity)) hμ
  have h2 : s ^ (-1 : ℝ) * μ ≤ s ^ (-(20 * (β / 100))) := by
    calc s ^ (-1 : ℝ) * μ ≤ s ^ (-1 : ℝ) * s ^ (β / 100) := by gcongr
      _ = s ^ (-1 + β / 100) := (Real.rpow_add hs0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have q0 : 0 < s ^ (-(20 * (β / 100))) := Real.rpow_pos_of_pos hs0 _
  calc _ ≤ (C₁ * s ^ (-(20 * (β / 100))) + C₂ * (s ^ (-(20 * (β / 100))) +
        s ^ (-(20 * (β / 100))))) * s ^ (β / 100) :=
        mul_le_mul (by gcongr) h1 (le_max_of_le_left zero_le_one) (by positivity)
    _ = (C₁ + 2 * C₂) * (s ^ (-(20 * (β / 100))) * s ^ (β / 100)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hs0]
        exact congrArg (fun a => (C₁ + 2 * C₂) * s ^ a) (by ring)

/-- For `μ ≥ s^d` the deviation `C (μ^{-1/2} + s^{-20 d})` is at most `2 C s^{-d/2}`,
§70.3 [ss:conditional:3]. -/
private theorem output_big_row {s β μ C : ℝ} (hs : 1 ≤ s) (hβ : 0 < β) (hC : 0 ≤ C)
    (hμ : s ^ (β / 100) ≤ μ) :
    C * (μ ^ (-(1 / 2) : ℝ) + s ^ (-(20 * (β / 100)))) ≤ 2 * C * s ^ (-(β / 100 / 2)) := by
  have hs0 : 0 < s := by linarith
  have h1 : μ ^ (-(1 / 2) : ℝ) ≤ s ^ (-(β / 100 / 2)) := by
    calc μ ^ (-(1 / 2) : ℝ) ≤ (s ^ (β / 100)) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hμ (by norm_num)
      _ = _ := by
          rw [← Real.rpow_mul hs0.le]
          exact congrArg (s ^ ·) (by ring)
  have h2 : s ^ (-(20 * (β / 100))) ≤ s ^ (-(β / 100 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  calc _ ≤ C * (s ^ (-(β / 100 / 2)) + s ^ (-(β / 100 / 2))) := by gcongr
    _ = _ := by ring

/-! ### The outputs -/

/-- **(70.1) [disp:conditional:1] for a curve test between zero and one**: the conditional mean and
the intensity mean of the test differ by at most `C s^{-d / 2}`, both multiplied by
`P(N > 0)`. -/
theorem sample_mean : ∃ D₀ : ℝ, ∀ β D : ℝ, 0 < β → β < 1 / 152 → D₀ ≤ D → ∃ s₀ C : ℝ,
    20 ≤ s₀ ∧ 0 < C ∧ ∀ (sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l],
    SampleWindow β D sg h u w I l → s₀ ≤ l * h → ∀ G : Curve → ℝ, IsBLTest G → (∀ F, 0 ≤ G F) →
      let n := torusSum (l := l) (invDisorder h) (branchSet sg h I) fun _ _ => 1
      let S := torusSum (l := l) (invDisorder h) (branchSet sg h I)
        fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))
      let p := noiseLaw l {ω | n ω ≠ 0}
      ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ (∫⁻ ω, S ω ∂noiseLaw l) / stateMean l sg h I * p +
          ENNReal.ofReal (C * (l * h) ^ (-(β / 100 / 2))) * p ∧
        (∫⁻ ω, S ω ∂noiseLaw l) / stateMean l sg h I * p ≤ ∫⁻ ω, S ω / n ω ∂noiseLaw l +
          ENNReal.ofReal (C * (l * h) ^ (-(β / 100 / 2))) * p := by
  obtain ⟨D₁, H1⟩ := sample_boxes
  obtain ⟨C₂, hC₂, H2⟩ := sample_pairs
  obtain ⟨D₃, H3⟩ := sample_deviation
  obtain ⟨D₄, H4⟩ := sample_nonempty
  obtain ⟨s₈, -, H8⟩ := small_pairs
  refine ⟨max D₁ (max D₃ D₄), fun β D hβ hβ' hD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨s₁, C₁, hs₁, hC₁, H1⟩ := H1 β D hβ hβ' hD.1
  obtain ⟨s₃, C₃, -, hC₃, H3⟩ := H3 β D hβ hβ' hD.2.1
  obtain ⟨s₄, -, H4⟩ := H4 β D hβ hβ' hD.2.2
  refine ⟨max (max s₁ s₃) (max s₈ s₄), 32 * (C₁ + 2 * C₂) + 16 * C₃ + 1,
    hs₁.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, ?_⟩
  intro sg h u w I l _ W hs G hG hG0 n S p
  simp only [max_le_iff] at hs
  obtain ⟨⟨h1, h3⟩, h8, h4⟩ := hs
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  have : NeZero (boxPeriod β h l) := ⟨W.inputs.box_pos.ne'⟩
  obtain ⟨μ, hμ0, e, hv, -⟩ := output_window_mean W
  have hh := W.inputs.big.range.h_pos
  have hM := output_disorder hh
  have hJ := (measurableSet_branchSet_iff W.sign hh I).2 W.meas
  have hs1 : (1 : ℝ) ≤ l * h := by linarith
  have hs0 : (0 : ℝ) < l * h := by linarith
  have cn : IsCount (noiseLaw l) n := torusCount_isCount hM hJ
  have mS : AEMeasurable S (noiseLaw l) := output_curve_meas hM hh hJ hG
  have hle : ∀ᵐ ω ∂noiseLaw l, S ω ≤ n ω := ae_of_all _ fun ω => output_mark_le hG ω
  have hμ : ∫⁻ ω, n ω ∂noiseLaw l = ENNReal.ofReal μ := e
  have μ0 : ∫⁻ ω, n ω ∂noiseLaw l ≠ 0 := by rw [hμ]; exact (ENNReal.ofReal_pos.2 hμ0).ne'
  have μt : ∫⁻ ω, n ω ∂noiseLaw l ≠ ∞ := by rw [hμ]; exact ENNReal.ofReal_ne_top
  have hp4 : ENNReal.ofReal (min 1 μ / 4) ≤ p := by
    have := H4 sg h u w I l W h4
    rwa [e, ENNReal.toReal_ofReal hμ0.le] at this
  set R := (∫⁻ ω, S ω ∂noiseLaw l) / stateMean l sg h I with hR
  set x := (l * h) ^ (-(β / 100 / 2)) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos hs0 _
  set C := 32 * (C₁ + 2 * C₂) + 16 * C₃ + 1 with hC
  -- the error is `y p` with `y ≤ C x`
  suffices ∃ y : ℝ, y ≤ C * x ∧ ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ R * p + ENNReal.ofReal y * p ∧
      R * p ≤ ∫⁻ ω, S ω / n ω ∂noiseLaw l + ENNReal.ofReal y * p by
    obtain ⟨y, hy, k1, k2⟩ := this
    exact ⟨k1.trans (by gcongr), k2.trans (by gcongr)⟩
  rcases le_or_gt w ((l * h) ^ (-44 : ℝ)) with hw | hw
  · have hpm := H8 β D (β / 100) sg h u l W.sign (by linarith) h8 W.inputs w I W.pos hw W.outer
      W.meas hv
    have ε1 : (l * h : ℝ) ^ (-8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
    obtain ⟨k1, k2⟩ := output_small_row cn mS hle μ0 μt ε1 hpm
    refine ⟨(l * h) ^ (-8 : ℝ), ?_, k1, k2⟩
    calc (l * h : ℝ) ^ (-8 : ℝ) ≤ 1 * x := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      _ ≤ C * x := by
          gcongr
          rw [hC]
          have : 0 ≤ 32 * (C₁ + 2 * C₂) + 16 * C₃ := by positivity
          linarith
  rcases le_or_gt μ ((l * h) ^ (β / 100)) with hm | hm
  · obtain ⟨θ, hθ1, hi, hc, mT, hT, hθ, hd, hd'⟩ := H1 sg h u w I l W h1 hw G hG hG0
    have hpm := H2 β D sg h u w I l hβ hβ' W
    have q0 : (0 : ℝ) < (l * h) ^ (-(20 * (β / 100))) := Real.rpow_pos_of_pos hs0 _
    set η := C₁ * (l * h) ^ (-(20 * (β / 100))) +
      C₂ * ((l * h) ^ (-1 : ℝ) * μ + (l * h) ^ (-(20 * (β / 100)))) with hη
    have hη0 : 0 ≤ η := by positivity
    have g1 : ENNReal.ofReal (C₁ * (l * h) ^ (-(20 * (β / 100)))) * stateMean l sg h I ≤
        ENNReal.ofReal η * ∫⁻ ω, n ω ∂noiseLaw l := by
      rw [hμ, e]; gcongr; exact le_add_of_nonneg_right (by positivity)
    have g2 : ENNReal.ofReal (C₂ * ((l * h) ^ (-1 : ℝ) * (stateMean l sg h I).toReal +
          (l * h) ^ (-(20 * (β / 100))))) * stateMean l sg h I ≤
        ENNReal.ofReal η * ∫⁻ ω, n ω ∂noiseLaw l := by
      rw [hμ, e, ENNReal.toReal_ofReal hμ0.le]; gcongr
      exact le_add_of_nonneg_left (by positivity)
    have key := frac_compare cn mS hle μ0 μt hi hc mT (fun c => ae_of_all _ fun ω => hT c ω) hθ1 hθ
      (η := ENNReal.ofReal η) (hd.trans g1) (hd'.trans g1) (hpm.trans g2)
    have herr : 8 * (ENNReal.ofReal η * ∫⁻ ω, n ω ∂noiseLaw l) ≤
        ENNReal.ofReal (32 * (η * max 1 μ)) * p := by
      rw [hμ]; exact output_relative hη0 hp4
    have hrow := output_mid_row (μ := μ) hs1 hβ hβ' hC₁.le hC₂.le hm
    refine ⟨32 * (η * max 1 μ), ?_, key.1.trans (add_le_add le_rfl herr),
      key.2.trans (add_le_add le_rfl herr)⟩
    have h19 : (l * h : ℝ) ^ (-(19 * (β / 100))) ≤ x :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    calc 32 * (η * max 1 μ) ≤ 32 * ((C₁ + 2 * C₂) * (l * h) ^ (-(19 * (β / 100)))) := by gcongr
      _ ≤ 32 * ((C₁ + 2 * C₂) * x) := by gcongr
      _ ≤ C * x := by rw [hC]; nlinarith
  · have hd := H3 sg h u w I l W h3
    rw [e, ENNReal.toReal_ofReal hμ0.le] at hd
    set η := C₃ * (μ ^ (-(1 / 2) : ℝ) + (l * h) ^ (-(20 * (β / 100)))) with hηd
    have key := (frac_deviation cn mS hle μ0 μt (η := ENNReal.ofReal η) (by rw [hμ]; exact hd)).2
    have hm1 : 1 ≤ μ := (Real.one_le_rpow hs1 (by positivity)).trans hm.le
    rw [min_eq_left hm1] at hp4
    have hrow : η ≤ 2 * C₃ * x := output_big_row hs1 hβ hC₃.le hm.le
    have hη0 : 0 ≤ η := by positivity
    have herr : 2 * ENNReal.ofReal η ≤ ENNReal.ofReal (8 * η) * p := by
      calc 2 * ENNReal.ofReal η = ENNReal.ofReal (8 * η) * ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul (by norm_num)]
            exact congrArg ENNReal.ofReal (by ring)
        _ ≤ _ := by gcongr
    refine ⟨8 * η, by rw [hC]; nlinarith, key.1.trans (add_le_add le_rfl herr),
      key.2.trans (add_le_add le_rfl herr)⟩

/-- **(70.2) [disp:conditional:2] and the first bound of §70.5 [ss:conditional:5]** for every
measurable count `S ≤ N` with intensity fraction at most `δ`: the conditional fraction is at most
`4 δ max(1, μ)` and at most `C (δ^{1/3} + s^{-20 d})`. -/
theorem sample_fraction : ∃ D₀ : ℝ, ∀ β D : ℝ, 0 < β → β < 1 / 152 → D₀ ≤ D → ∃ s₀ C : ℝ,
    20 ≤ s₀ ∧ 0 < C ∧ ∀ (sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l],
    SampleWindow β D sg h u w I l → s₀ ≤ l * h → ∀ (S : (Site l → ℝ) → ℝ≥0∞) (δ : ℝ), 0 ≤ δ →
    AEMeasurable S (noiseLaw l) →
    let n := torusSum (l := l) (invDisorder h) (branchSet sg h I) fun _ _ => 1
    (∀ᵐ ω ∂noiseLaw l, S ω ≤ n ω) →
    ∫⁻ ω, S ω ∂noiseLaw l ≤ ENNReal.ofReal δ * stateMean l sg h I →
      ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤
          ENNReal.ofReal (4 * δ * max 1 (stateMean l sg h I).toReal) * noiseLaw l {ω | n ω ≠ 0} ∧
        ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤
          ENNReal.ofReal (C * (δ ^ (1 / 3 : ℝ) + (l * h) ^ (-(20 * (β / 100))))) *
            noiseLaw l {ω | n ω ≠ 0} := by
  obtain ⟨D₃, H3⟩ := sample_deviation
  obtain ⟨D₄, H4⟩ := sample_nonempty
  refine ⟨max D₃ D₄, fun β D hβ hβ' hD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨s₃, C₃, hs₃, hC₃, H3⟩ := H3 β D hβ hβ' hD.1
  obtain ⟨s₄, -, H4⟩ := H4 β D hβ hβ' hD.2
  refine ⟨max s₃ s₄, 5 + 8 * C₃, hs₃.trans (le_max_left _ _), by positivity, ?_⟩
  intro sg h u w I l _ W hs S δ hδ mS n hle hd
  simp only [max_le_iff] at hs
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  obtain ⟨μ, hμ0, e, -, -⟩ := output_window_mean W
  have hh := W.inputs.big.range.h_pos
  have hM := output_disorder hh
  have hJ := (measurableSet_branchSet_iff W.sign hh I).2 W.meas
  have hs0 : (0 : ℝ) < l * h := by linarith
  have cn : IsCount (noiseLaw l) n := torusCount_isCount hM hJ
  have hμ : ∫⁻ ω, n ω ∂noiseLaw l = ENNReal.ofReal μ := e
  have μ0 : ∫⁻ ω, n ω ∂noiseLaw l ≠ 0 := by rw [hμ]; exact (ENNReal.ofReal_pos.2 hμ0).ne'
  have μt : ∫⁻ ω, n ω ∂noiseLaw l ≠ ∞ := by rw [hμ]; exact ENNReal.ofReal_ne_top
  have hp4 := H4 sg h u w I l W hs.2
  have hdv := H3 sg h u w I l W hs.1
  rw [e, ENNReal.toReal_ofReal hμ0.le] at hp4 hdv ⊢
  rw [e] at hd
  refine frac_two cn hle hμ0 hδ hC₃.le (by positivity) (by rwa [ENNReal.ofReal_mul hδ]) hp4
    fun _ => ?_
  refine (frac_deviation cn mS hle μ0 μt (by rw [hμ]; exact hdv)).2.1.trans ?_
  gcongr
  rw [hμ]; exact ENNReal.div_le_of_le_mul hd

/-- The conclusions of §70.3 [ss:conditional:3] and §70.5 [ss:conditional:5] on one torus with one
constant `C`: `s = l h`, `N` is the count of the states in `I` and `μ` its mean. -/
structure CondBounds (C d sg h : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l] : Prop where
  /-- The count has a positive finite mean. -/
  mean : stateMean l sg h I ≠ 0 ∧ stateMean l sg h I ≠ ∞
  /-- The deviation of `N / μ` from one, §70.3 [ss:conditional:3]. -/
  deviation : meanDist (noiseLaw l) (torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1)
      (fun _ => stateMean l sg h I) ≤
    ENNReal.ofReal (C * ((stateMean l sg h I).toReal ^ (-(1 / 2) : ℝ) + (l * h) ^ (-(20 * d)))) *
      stateMean l sg h I
  /-- The probability of at least one state, §70.3 [ss:conditional:3]. -/
  nonempty : ENNReal.ofReal (min 1 (stateMean l sg h I).toReal / 4) ≤ noiseLaw l
    {ω | torusSum (invDisorder h) (branchSet sg h I) (fun _ _ => 1) ω ≠ 0}
  /-- (70.1) [disp:conditional:1] for a real test of the mass curve with bound and Lipschitz
  constant one, with the positive and the negative part of the test as in Theorem 2 [th:law]. -/
  curve : ∀ G : Curve → ℝ, IsBLTest G →
    let n := torusSum (l := l) (invDisorder h) (branchSet sg h I) fun _ _ => 1
    let S₁ := torusSum (l := l) (invDisorder h) (branchSet sg h I)
      fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))
    let S₂ := torusSum (l := l) (invDisorder h) (branchSet sg h I)
      fun _ ψ => ENNReal.ofReal (-G (torusCurve h ψ))
    |((∫⁻ ω, S₁ ω / n ω ∂noiseLaw l).toReal - (∫⁻ ω, S₂ ω / n ω ∂noiseLaw l).toReal) /
          (noiseLaw l {ω | n ω ≠ 0}).toReal -
        ((∫⁻ ω, S₁ ω ∂noiseLaw l).toReal - (∫⁻ ω, S₂ ω ∂noiseLaw l).toReal) /
          (stateMean l sg h I).toReal| ≤ C * (l * h) ^ (-(d / 2))
  /-- (70.2) [disp:conditional:2]. -/
  fraction : ∀ (S : (Site l → ℝ) → ℝ≥0∞) (δ : ℝ), 0 ≤ δ → AEMeasurable S (noiseLaw l) →
    let n := torusSum (l := l) (invDisorder h) (branchSet sg h I) fun _ _ => 1
    (∀ᵐ ω ∂noiseLaw l, S ω ≤ n ω) →
    ∫⁻ ω, S ω ∂noiseLaw l ≤ ENNReal.ofReal δ * stateMean l sg h I →
      ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ ENNReal.ofReal (C * (δ ^ (1 / 3 : ℝ) + (l * h) ^ (-d))) *
        noiseLaw l {ω | n ω ≠ 0}
  /-- "There is a fixed `α > 0` such that for every marked count" the conditional fraction is at
  most `C δ^α`, §70.5 [ss:conditional:5], with `α = d / 6`. -/
  power : ∀ (S : (Site l → ℝ) → ℝ≥0∞) (δ : ℝ), 0 ≤ δ → AEMeasurable S (noiseLaw l) →
    let n := torusSum (l := l) (invDisorder h) (branchSet sg h I) fun _ _ => 1
    (∀ᵐ ω ∂noiseLaw l, S ω ≤ n ω) →
    ∫⁻ ω, S ω ∂noiseLaw l ≤ ENNReal.ofReal δ * stateMean l sg h I →
      ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ ENNReal.ofReal (C * δ ^ (d / 6)) * noiseLaw l {ω | n ω ≠ 0}

/-- **The conditional sample mean, §§70.3, 70.5 [ss:conditional:3], [ss:conditional:5]**: one pair
of constants `s₀`, `C`, chosen after `β` and `D` and before the edge, the mesh, the window and the
side, for all conclusions. -/
theorem sample_bounds : ∃ D₀ : ℝ, ∀ β D : ℝ, 0 < β → β < 1 / 152 → D₀ ≤ D → ∃ s₀ C : ℝ, 20 ≤ s₀ ∧
    1 ≤ C ∧ ∀ (sg h u w : ℝ) (I : Set ℝ) (l : ℕ) [NeZero l], SampleWindow β D sg h u w I l →
      s₀ ≤ l * h → CondBounds C (β / 100) sg h I l := by
  obtain ⟨D₁, H1⟩ := sample_deviation
  obtain ⟨D₂, H2⟩ := sample_nonempty
  obtain ⟨D₃, H3⟩ := sample_mean
  obtain ⟨D₄, H4⟩ := sample_fraction
  refine ⟨max (max D₁ D₂) (max D₃ D₄), fun β D hβ hβ' hD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hD
  obtain ⟨s₁, C₁, hs₁, hC₁, H1⟩ := H1 β D hβ hβ' d1
  obtain ⟨s₂, -, H2⟩ := H2 β D hβ hβ' d2
  obtain ⟨s₃, C₃, -, hC₃, H3⟩ := H3 β D hβ hβ' d3
  obtain ⟨s₄, C₄, -, hC₄, H4⟩ := H4 β D hβ hβ' d4
  refine ⟨max (max s₁ s₂) (max s₃ s₄), C₁ + 2 * C₃ + (4 + 2 * C₄),
    hs₁.trans ((le_max_left _ _).trans (le_max_left _ _)), by linarith, ?_⟩
  intro sg h u w I l _ W hs
  simp only [max_le_iff] at hs
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
  have : IsProbabilityMeasure (noiseLaw l) := Anderson2D.noiseLaw_isProbabilityMeasure
  obtain ⟨μ, hμ0, e, -, hup⟩ := output_window_mean W
  have hh := W.inputs.big.range.h_pos
  have hM := output_disorder hh
  have hJ := (measurableSet_branchSet_iff W.sign hh I).2 W.meas
  set C := C₁ + 2 * C₃ + (4 + 2 * C₄) with hC
  have hs20 : (20 : ℝ) ≤ l * h := W.inputs.big.range.R_ge
  have hs1 : (1 : ℝ) ≤ l * h := by linarith
  have hs0 : (0 : ℝ) < l * h := by linarith
  set n : (Site l → ℝ) → ℝ≥0∞ := torusSum (invDisorder h) (branchSet sg h I) fun _ _ => 1 with hn
  set p := noiseLaw l {ω | n ω ≠ 0} with hp
  have hne : ENNReal.ofReal (min 1 (stateMean l sg h I).toReal / 4) ≤ p := H2 sg h u w I l W h2
  have p0 : p ≠ 0 := fun h => by
    rw [h, e, ENNReal.toReal_ofReal hμ0.le] at hne
    have : 0 < min 1 μ / 4 := by have := lt_min (zero_lt_one' ℝ) hμ0; positivity
    exact absurd (le_antisymm hne zero_le) (ENNReal.ofReal_pos.2 this).ne'
  have pt : p ≠ ∞ := measure_ne_top _ _
  have μ0 : stateMean l sg h I ≠ 0 := by rw [e]; exact (ENNReal.ofReal_pos.2 hμ0).ne'
  have μt : stateMean l sg h I ≠ ∞ := by rw [e]; exact ENNReal.ofReal_ne_top
  have cn : IsCount (noiseLaw l) n := torusCount_isCount hM hJ
  have hd1 : β / 100 ≤ 1 := by linarith
  have qd : (l * h : ℝ) ^ (-(20 * (β / 100))) ≤ (l * h) ^ (-(β / 100)) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have frac : ∀ (S : (Site l → ℝ) → ℝ≥0∞) (δ : ℝ), 0 ≤ δ → AEMeasurable S (noiseLaw l) →
      (∀ᵐ ω ∂noiseLaw l, S ω ≤ n ω) →
      ∫⁻ ω, S ω ∂noiseLaw l ≤ ENNReal.ofReal δ * stateMean l sg h I →
      ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ ENNReal.ofReal (4 * δ * max 1 μ) * p ∧
        ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤
          ENNReal.ofReal (C₄ * (δ ^ (1 / 3 : ℝ) + (l * h) ^ (-(β / 100)))) * p := by
    intro S δ hδ mS hle hd
    obtain ⟨k1, k2⟩ := H4 sg h u w I l W h4 S δ hδ mS hle hd
    rw [e, ENNReal.toReal_ofReal hμ0.le] at k1
    exact ⟨k1, k2.trans (by gcongr)⟩
  refine ⟨⟨μ0, μt⟩, ?_, hne, ?_, ?_, ?_⟩
  · refine (H1 sg h u w I l W h1).trans ?_
    gcongr
    rw [hC]; linarith
  · intro G hG
    have a1 := H3 sg h u w I l W h3 _ (output_pos_test hG) fun F => le_max_right _ _
    have a2 := H3 sg h u w I l W h3 _ (output_pos_test (output_neg_test hG)) fun F =>
      le_max_right _ _
    simp only [output_ofReal_max] at a1 a2
    dsimp only
    set S₁ : (Site l → ℝ) → ℝ≥0∞ := torusSum (invDisorder h) (branchSet sg h I)
      fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ)) with hS₁
    set S₂ : (Site l → ℝ) → ℝ≥0∞ := torusSum (invDisorder h) (branchSet sg h I)
      fun _ ψ => ENNReal.ofReal (-G (torusCurve h ψ)) with hS₂
    set x := (l * h) ^ (-(β / 100 / 2)) with hx
    have x0 : 0 < x := Real.rpow_pos_of_pos hs0 _
    have fin : ∀ {S : (Site l → ℝ) → ℝ≥0∞}, (∀ ω, S ω ≤ n ω) →
        (∫⁻ ω, S ω ∂noiseLaw l) / stateMean l sg h I ≠ ∞ := fun hSn =>
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact lintegral_mono hSn))
    have b1 := output_real_ratio (e := C₃ * x) (by positivity) p0 pt
      (fin fun ω => output_mark_le hG ω) a1.1 a1.2
    have b2 := output_real_ratio (e := C₃ * x) (by positivity) p0 pt
      (fin fun ω => output_mark_le (output_neg_test hG) ω) a2.1 a2.2
    rw [ENNReal.toReal_div] at b1 b2
    have c1 := abs_le.1 b1
    have c2 := abs_le.1 b2
    have hCx : 2 * (C₃ * x) ≤ C * x := by rw [hC]; nlinarith
    rw [sub_div, sub_div, abs_le]
    constructor <;> linarith
  · intro S δ hδ mS _ hle hd
    refine (frac S δ hδ mS hle hd).2.trans ?_
    gcongr
    rw [hC]; linarith
  · intro S δ hδ mS _ hle hd
    obtain ⟨k1, k2⟩ := frac S δ hδ mS hle hd
    rcases le_or_gt δ 1 with hδ1 | hδ1
    · have hm3 : μ ≤ (l * h) ^ 3 := by
        calc μ ≤ (l * h) ^ (2 + β / 100) * 2 := hup.trans (by gcongr; exact W.le)
          _ ≤ (l * h) ^ (2 + 1 / 2 : ℝ) * (l * h) ^ (1 / 2 : ℝ) := by
              have g1 : (l * h : ℝ) ^ (2 + β / 100) ≤ (l * h) ^ (2 + 1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
              have g2 : (2 : ℝ) ≤ (l * h) ^ (1 / 2 : ℝ) := by
                rw [← Real.sqrt_eq_rpow]
                exact Real.le_sqrt_of_sq_le (by linarith)
              gcongr
          _ = (l * h) ^ 3 := by rw [← Real.rpow_add hs0]; norm_num
      have hmin : ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ ENNReal.ofReal (min (4 * δ * max 1 μ)
          (C₄ * (δ ^ (1 / 3 : ℝ) + (l * h) ^ (-(β / 100))))) * p := by
        rcases min_choice (4 * δ * max 1 μ)
          (C₄ * (δ ^ (1 / 3 : ℝ) + (l * h) ^ (-(β / 100)))) with h | h <;> rw [h] <;> assumption
      refine hmin.trans ?_
      gcongr
      refine (power_row hs1 (by positivity) hd1 hδ hδ1 hm3 hC₄.le).trans ?_
      gcongr
      rw [hC]; linarith
    · have b : ∫⁻ ω, S ω / n ω ∂noiseLaw l ≤ p := by
        have hms : NullMeasurableSet {ω | n ω ≠ 0} (noiseLaw l) :=
          cn.meas.nullMeasurable (measurableSet_singleton 0).compl
        rw [hp, ← lintegral_indicator_one₀ hms]
        refine lintegral_mono_ae ?_
        filter_upwards [hle] with ω h2
        by_cases h : n ω = 0
        · have h3 : S ω ≤ n ω := h2
          rw [h] at h3
          simp [le_antisymm h3 zero_le]
        · rw [Set.indicator_of_mem (by exact h)]
          exact ENNReal.div_le_of_le_mul (by rw [Pi.one_apply, one_mul]; exact h2)
      refine b.trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 ?_))
      have g1 : 1 ≤ δ ^ (β / 100 / 6) := Real.one_le_rpow hδ1.le (by positivity)
      have g2 : 1 ≤ C := by rw [hC]; linarith
      nlinarith

end AndersonEdge
