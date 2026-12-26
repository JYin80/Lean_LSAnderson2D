module

public import AndersonEdge.Invert.Level
public import AndersonEdge.Invert.Limit
public import AndersonEdge.Invert.Plateau
public import AndersonEdge.Scaling.Density

/-!
# The radius laws near the limit

The comparison of the laws of the first level under the kernels and under the limit measure, §69.6
[ss:limit:6], through one reference torus at a very fine mesh. The errors are relative to the mass
of the limit measure.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-! ### Auxiliary statements -/

/-- In the range of §69.6 [ss:limit:6] the comparison size is at least `20` and controls `|v|`. -/
private theorem radii_size {C₂ R v : ℝ} (hC : 3 ≤ C₂) (hR : Real.exp (C₂ * (1 + |v|)) ≤ R) :
    20 ≤ R ∧ |v| + 1 ≤ R / 2 := by
  have hv := abs_nonneg v
  have h1 : Real.exp (3 * (1 + |v|)) ≤ R :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC (by positivity))).trans hR
  have h2 : (20 : ℝ) ≤ Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr; exact Real.exp_one_gt_d9.le
  have h4 : Real.exp 3 ≤ Real.exp (3 * (1 + |v|)) := Real.exp_le_exp.2 (by linarith)
  have h5 := Real.add_one_le_exp (3 * (1 + |v|))
  exact ⟨by linarith, by linarith⟩

/-- A tolerance `R^{-H}` with `H ≥ 1` is positive and at most `1/20`. -/
private theorem radii_tolerance {R H : ℝ} (hR : 20 ≤ R) (hH : 1 ≤ H) :
    0 < R ^ (-H) ∧ R ^ (-H) ≤ 1 / 20 := by
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hH)).trans ?_
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) hR

/-- The value of a curve at one radius is a Borel function of the curve. -/
private theorem radii_fn_measurable (T : ℝ) : Measurable fun F : Curve => F.fn T := by
  rcases le_total 0 T with hT | hT
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun F G => ?_).continuous.measurable
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (curve_dist_le_iff F G dist_nonneg).1 le_rfl T hT
  · have h0 : (fun F : Curve => F.fn T) = fun _ => 0 := funext fun F => by
      rw [Curve.fn, ENNReal.ofReal_of_nonpos hT, F.property.2.1]
    rw [h0]
    exact measurable_const

/-- The masses of two measures differ by at most their bounded-Lipschitz distance. -/
private theorem radii_mass_le (μ ν : Measure Curve) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {d : ℝ}
    (h : blDist μ ν ≤ d) : μ.real Set.univ ≤ ν.real Set.univ + d := by
  have h1 := (blDist_le_iff μ ν).1 h (fun _ => 1)
    ⟨fun _ => by norm_num, (LipschitzWith.const (1 : ℝ)).weaken zero_le_one⟩
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  linarith [(abs_le.1 h1).2]

/-! ### The reference torus and the limit measure -/

/-- All curves of a torus of scaled side at most `2T` are equal to one at the radius `T`. -/
theorem curveKernel_full {l : ℕ} [NeZero l] (sg : ℝ) {h T : ℝ} (hh : 0 < h) (hT : l * h / 2 ≤ T)
    (v : ℝ) : ∀ᵐ F ∂curveKernel sg h l v, F.fn T = 1 := by
  have hm : MeasurableSet {F : Curve | ¬F.fn T = 1} :=
    (radii_fn_measurable T (measurableSet_singleton 1)).compl
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  rw [ae_iff, ← lintegral_indicator_one hm,
    (curveKernel_spec (l := l) sg hh v).2 _ (measurable_one.indicator hm), kernelNu, mul_eq_zero]
  right
  refine (lintegral_congr fun ω => ?_).trans lintegral_zero
  unfold torusSum
  refine tsum_eq_zero_iff.2 fun e => iSup₂_eq_bot.2 fun ψ hψ => ?_
  have h1 : (torusCurve h ψ).fn T = 1 := by
    rw [torusCurve_fn hh hψ.2.2 hT0]
    exact (torusMass_spec hh hψ.2.2).2.2.2 T hT
  have h2 : torusCurve h ψ ∉ {F : Curve | ¬F.fn T = 1} := fun hc => hc h1
  beta_reduce
  rw [Set.indicator_of_notMem h2, mul_zero, bot_eq_zero]

/-- The reference torus of §69.6 [ss:limit:6]: a mesh `h₀ ≤ R^{-A}` and a side between `R` and
`R + 2h₀`, which meet both (69.6) and (69.7). It is near the limit to every order `D`, and
the plateau estimate holds on it. The order of the choices is `B`, `B₁`, `H`, `D`. -/
theorem reference_torus (hL : LastTest) (hG : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧ ∀ B B₁ : ℝ, 1 ≤ B →
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ D : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ R v : ℝ,
    Real.exp (C₂ * (1 + |v|)) ≤ R → ∃ κ : Measure Curve, IsFiniteMeasure κ ∧
      (∀ᵐ F ∂κ, F.fn R = 1) ∧ κ.real (flatSet (R ^ (-B)) (2 * R ^ (-H))) ≤ C * R ^ (-B₁) ∧
        blDist κ (limitLaw v) ≤ C' * R ^ (-D) := by
  obtain ⟨C₂, hC₂, H1⟩ := limitLaw_near hL hG
  refine ⟨C₂, hC₂, fun B B₁ hB => ?_⟩
  obtain ⟨H, C, hH, hC, H2⟩ := flat_mass B B₁ hB
  refine ⟨H, C, hH, hC, fun D => ?_⟩
  obtain ⟨A, C', hA, hC', H1⟩ := H1 D
  refine ⟨C', hC', fun R v hR => ?_⟩
  obtain ⟨hR20, hv⟩ := radii_size hC₂ hR
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨h, hh0, hhA, hhB⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ R ^ (-A) ∧ h ≤ R ^ (-(B + 3)) :=
    ⟨min (R ^ (-A)) (R ^ (-(B + 3))), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hh1 : h ≤ 1 := hhA.trans (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith))
  -- the side `l = ⌈R/h⌉`
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, R / h ≤ l ∧ (l : ℝ) ≤ R / h + 1 :=
    ⟨⌈R / h⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hl3 : R ≤ l * h := (div_le_iff₀ hh0).1 hl1
  have hl4 : l * h ≤ R + h := by
    calc (l : ℝ) * h ≤ (R / h + 1) * h := by gcongr
      _ = R + h := by field_simp
  have hl0 : 0 < l := by
    have h1 : (0 : ℝ) < l := (div_pos hR0 hh0).trans_le hl1
    exact_mod_cast h1
  have : NeZero l := ⟨hl0.ne'⟩
  have hr : GapRange h R R l := ⟨hh0, hh1, hR20, le_rfl, by linarith, by linarith⟩
  obtain ⟨f1, f2⟩ := H1 h R v hh0 hhA hR (Space.torus l hl0) hl1 1 (Or.inl rfl)
  exact ⟨curveKernel 1 h l v, f1, curveKernel_full 1 hh0 (by linarith) v,
    H2 h R v l hr hhB hv 1 (Or.inl rfl), f2⟩

/-- The reference torus of §69.6 [ss:limit:6] with a tolerance `R^{-H}`, `H ≥ 1`. -/
private theorem radii_reference (hL : LastTest) (hG : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧
    ∀ B B₁ : ℝ, 1 ≤ B → ∃ H C : ℝ, 1 ≤ H ∧ 0 < C ∧ ∀ D : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ R v : ℝ,
    Real.exp (C₂ * (1 + |v|)) ≤ R → ∃ κ : Measure Curve, IsFiniteMeasure κ ∧
      (∀ᵐ F ∂κ, F.fn R = 1) ∧ κ.real (flatSet (R ^ (-B)) (2 * R ^ (-H))) ≤ C * R ^ (-B₁) ∧
        blDist κ (limitLaw v) ≤ C' * R ^ (-D) := by
  obtain ⟨C₂, hC₂, H1⟩ := reference_torus hL hG
  refine ⟨C₂, hC₂, fun B B₁ hB => ?_⟩
  obtain ⟨H, C, -, hC, H1⟩ := H1 B B₁ hB
  refine ⟨max H 1, C, le_max_right _ _, hC, fun D => ?_⟩
  obtain ⟨C', hC', H1⟩ := H1 D
  refine ⟨C', hC', fun R v hR => ?_⟩
  obtain ⟨κ, h1, h2, h3, h4⟩ := H1 R v hR
  have hR1 : 1 ≤ R := by linarith [(radii_size hC₂ hR).1]
  have h5 : R ^ (-max H 1) ≤ R ^ (-H) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (le_max_left _ _))
  exact ⟨κ, h1, h2, (measureReal_mono (flatSet_mono le_rfl (by linarith))).trans h3, h4⟩

/-! ### The radius laws -/

/-- The powers of `R` in the comparison of the radius laws, §69.6 [ss:limit:6], at
`D = H + B + 2`. -/
private theorem radii_powers {R H B : ℝ} (hR : 20 ≤ R) (hH : 1 ≤ H) :
    R ^ (-(H + B + 2)) ≤ R ^ (-B) * R⁻¹ ∧
      (R + 4) / R ^ (-H) * R ^ (-(H + B + 2)) ≤ 2 * (R ^ (-B) * R⁻¹) := by
  have hR0 : 0 < R := by linarith
  have e1 : R ^ (-B) * R⁻¹ = R ^ (-B - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hR0, sub_eq_add_neg]
  have e2 : R * R ^ H * R ^ (-(H + B + 2)) = R ^ (-B - 1) := by
    nth_rewrite 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
    congr 1
    ring
  rw [e1]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · rw [Real.rpow_neg hR0.le H, div_inv_eq_mul, ← e2]
    have h1 : (R + 4) * R ^ H * R ^ (-(H + B + 2)) ≤ 2 * R * R ^ H * R ^ (-(H + B + 2)) := by
      gcongr
      linarith
    linarith

/-- One comparison with the reference measure, §69.6 [ss:limit:6], at `ε = R^{-H}`,
`D = H + B + 2` and `B₁ = B + 1`: the error is stated with a bound `m` of the two masses. -/
private theorem radii_compare (ν κ : Measure Curve) [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    {R H B C d m : ℝ} (hR : 20 ≤ R) (hH : 1 ≤ H) (hd : 0 ≤ d) (hκ : ∀ᵐ F ∂κ, F.fn R = 1)
    (hflat : κ.real (flatSet (R ^ (-B)) (2 * R ^ (-H))) ≤ C * R ^ (-(B + 1)))
    (hdist : blDist ν κ ≤ d * R ^ (-(H + B + 2))) (hν : ν.real Set.univ ≤ m)
    (hκm : κ.real Set.univ ≤ m) {φ : ℝ → ℝ} (hφ : ∀ x, |φ x| ≤ 1) (hφ' : LipschitzWith 1 φ) :
    |∫ F, φ F.hit ∂ν - ∫ F, φ F.hit ∂κ| ≤
      R ^ (-B) * (2 * m) + (4 * C + 2 * d) * (R ^ (-B) * R⁻¹) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨e0, e1⟩ := radii_tolerance hR hH
  have hB : 0 < R ^ (-B) := by positivity
  have a1 := hit_compare ν κ (η := R ^ (-B)) (ε := R ^ (-H)) (T := R) hB.le e0 (by linarith)
    (by linarith) hκ hφ hφ'
  have a2 : R ^ (-(B + 1)) = R ^ (-B) * R⁻¹ := by
    rw [neg_add, Real.rpow_add hR0, Real.rpow_neg_one]
  rw [a2] at hflat
  have a3 : (R + 4) / R ^ (-H) * blDist ν κ ≤ d * (2 * (R ^ (-B) * R⁻¹)) := by
    calc _ ≤ (R + 4) / R ^ (-H) * (d * R ^ (-(H + B + 2))) := by gcongr
      _ = d * ((R + 4) / R ^ (-H) * R ^ (-(H + B + 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (radii_powers hR hH).2 hd
  have a4 : R ^ (-B) * (ν.real Set.univ + κ.real Set.univ) ≤ R ^ (-B) * (2 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  linarith

/-- **The radius laws, §69.6 [ss:limit:6].** "Thus the normalized radius laws differ in
bounded-Lipschitz distance by `O(R^{-B})`": for `h ≤ R^{-A}`, `R ≥ e^{C₃(1+|v|)}`, on all tori of
scaled side at least `R` at both edges and on the plane, the mean of a test of the first level
differs from that of the limit by at most `C R^{-B}` times the mass of the limit. The constant `C₃`
of the range comes before `B`, then `A` and `C`. -/
theorem radius_law (hL : LastTest) (hG : GrowTest) : ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∀ B : ℝ, 1 ≤ B →
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ h R v : ℝ, 0 < h → h ≤ R ^ (-A) →
    Real.exp (C₃ * (1 + |v|)) ≤ R → ∀ X : Space, X.SideGE (R / h) → ∀ sg, IsEdgeSign sg →
      IsFiniteMeasure (X.curveMeasure sg h v) ∧ ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) →
        LipschitzWith 1 φ →
          |∫ F, φ F.hit ∂X.curveMeasure sg h v - ∫ F, φ F.hit ∂limitLaw v| ≤
            C * R ^ (-B) * (limitLaw v).real Set.univ := by
  obtain ⟨C₂, hC₂, H1⟩ := limitLaw_near hL hG
  obtain ⟨C₂', hC₂', H2⟩ := radii_reference hL hG
  obtain ⟨-, c, Cm, hc, hCm, H3⟩ := limitLaw_mass_bounds hL hG
  have hf := (limitLaw_spec hL hG).1
  refine ⟨max (max C₂ C₂') Cm, (hC₂.trans (le_max_left _ _)).trans (le_max_left _ _),
    fun B hB => ?_⟩
  obtain ⟨H, C, hH, hC, H2⟩ := H2 B (B + 1) hB
  obtain ⟨C', hC', H2⟩ := H2 (H + B + 2)
  obtain ⟨A, C'', hA, hC'', H1⟩ := H1 (H + B + 2)
  -- the two masses are at most `m (1 + (C' + C'') / c)`
  refine ⟨A, 4 * (1 + (C' + C'') / c) + (8 * C + 4 * C' + 2 * C'') / c, hA, by positivity, ?_⟩
  intro h R v hh hhR hR X hX sg hsg
  have hv := abs_nonneg v
  have mono : ∀ x, x ≤ max (max C₂ C₂') Cm → Real.exp (x * (1 + |v|)) ≤ R := fun x hx =>
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx (by positivity))).trans hR
  obtain ⟨n1, n2⟩ := H1 h R v hh hhR (mono _ ((le_max_left _ _).trans (le_max_left _ _))) X hX sg
    hsg
  have r2 := mono C₂' ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨κ, _, k2, k3, k4⟩ := H2 R v r2
  have := hf v
  refine ⟨n1, fun φ hφ hφ' => ?_⟩
  have hR20 := (radii_size hC₂' r2).1
  have hR0 : 0 < R := by linarith
  -- the lower bound `m ≥ c / R` of the mass
  have hRm : R⁻¹ ≤ (limitLaw v).real Set.univ / c := by
    rw [le_div_iff₀ hc, mul_comm, measureReal_def]
    refine le_trans ?_ (H3 v).1
    rw [Real.exp_neg]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) ?_) hc.le
    refine (Real.exp_le_exp.2 ?_).trans (mono Cm (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left (by linarith) hCm.le
  set m := (limitLaw v).real Set.univ with hm
  set q := R ^ (-(H + B + 2)) with hq
  have hq0 : 0 < q := by positivity
  have hB0 : 0 < R ^ (-B) := by positivity
  have hqm : q ≤ m / c := by
    refine ((radii_powers hR20 hH).1.trans ?_).trans hRm
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hle : ∀ d, d ≤ C' + C'' → m + d * q ≤ m * (1 + (C' + C'') / c) := fun d hd => by
    have h1 : d * q ≤ (C' + C'') * (m / c) := by gcongr
    have h2 : m * (1 + (C' + C'') / c) = m + (C' + C'') * (m / c) := by ring
    linarith
  have m0 : m ≤ m * (1 + (C' + C'') / c) := by
    have := hle 0 (by positivity)
    linarith
  have m1 := (radii_mass_le κ (limitLaw v) k4).trans (hle C' (by linarith))
  have m2 := (radii_mass_le _ (limitLaw v) n2).trans (hle C'' (by linarith))
  have hsym : blDist (limitLaw v) κ ≤ C' * q := by
    rwa [(blDist_metric (limitLaw v) κ κ).2.1]
  have hdist : blDist (X.curveMeasure sg h v) κ ≤ (C' + C'') * q := by
    have := (blDist_metric (X.curveMeasure sg h v) (limitLaw v) κ).2.2.1
    linarith
  have b1 := radii_compare (limitLaw v) κ hR20 hH hC'.le k2 k3 hsym m0 m1 hφ hφ'
  have b2 := radii_compare (X.curveMeasure sg h v) κ hR20 hH (by positivity) k2 k3 hdist m2 m1 hφ
    hφ'
  rw [abs_sub_comm] at b1
  refine (abs_sub_le _ (∫ F, φ F.hit ∂κ) _).trans ((add_le_add b2 b1).trans ?_)
  have h3 : (8 * C + 4 * C' + 2 * C'') * (R ^ (-B) * R⁻¹) ≤
      (8 * C + 4 * C' + 2 * C'') * (R ^ (-B) * (m / c)) := by gcongr
  have h4 : (4 * (1 + (C' + C'') / c) + (8 * C + 4 * C' + 2 * C'') / c) * R ^ (-B) * m =
      4 * (R ^ (-B) * (m * (1 + (C' + C'') / c))) +
        (8 * C + 4 * C' + 2 * C'') * (R ^ (-B) * (m / c)) := by ring
  rw [h4]
  linarith

end AndersonEdge
