module

public import AndersonEdge.Cond.Mix
public import AndersonEdge.Invert.Radius

/-!
# One reference torus for all energies of a window

The law of the first level under the normalized integral of the limit measures over a window,
§70.4 [ss:conditional:4]. One pair of a mesh and a period, which depends on the size `R` only,
serves all energies of the range, so (69.7) [disp:limit:7] can be integrated over the window.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- "The lower bound `ρ(v) ≥ c R⁻¹`", §70.4 [ss:conditional:4], for the mass `ρ(v)` of the limit
measure, from (69.1) [disp:limit:1], on the energies with `e^{C₃ (1 + |v|)} ≤ R`. -/
theorem limitLaw_low (hL : LastTest) (hG : GrowTest) : ∃ C₃ c : ℝ, 3 ≤ C₃ ∧ 0 < c ∧
    ∀ R v : ℝ, Real.exp (C₃ * (1 + |v|)) ≤ R →
      c * R⁻¹ ≤ (limitLaw v).real Set.univ ∧ (limitLaw v).real Set.univ ≤ 1 := by
  obtain ⟨-, c, C, hc, hC, H⟩ := limitLaw_mass_bounds hL hG
  refine ⟨max 3 C, c, le_max_left _ _, hc, fun R v hR => ⟨le_trans ?_ (H v).1, (H v).2.trans ?_⟩⟩
  · gcongr
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.2 ?_) hR)
    have h1 := le_max_right 3 C
    have h2 := abs_nonneg v
    nlinarith
  · rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]

/-- **One reference torus for all energies**, §§69.6, 70.4 [ss:limit:6], [ss:conditional:4]: the
mesh `h ≤ R^{-B-3}` and the period with `R ≤ l h ≤ R + h` depend on `R` only. For all `v` with
`e^{C₂ (1 + |v|)} ≤ R` the curves are equal to one at `R`, the plateau estimate
(69.7) [disp:limit:7] holds, and the kernel is near the limit to the order `D`. -/
theorem reference_pair (hL : LastTest) (hG : GrowTest) : ∃ C₂ : ℝ, 3 ≤ C₂ ∧ ∀ B B₁ : ℝ, 1 ≤ B →
    ∃ H C : ℝ, 1 ≤ H ∧ 0 < C ∧ ∀ D : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ R : ℝ, 20 ≤ R →
    ∃ (h : ℝ) (l : ℕ) (_ : NeZero l), 0 < h ∧ h ≤ R ^ (-(B + 3)) ∧ R ≤ l * h ∧ l * h ≤ R + h ∧
      ∀ v : ℝ, Real.exp (C₂ * (1 + |v|)) ≤ R →
      (∀ᵐ F ∂curveKernel 1 h l v, F.fn R = 1) ∧
        (curveKernel 1 h l v).real (flatSet (R ^ (-B)) (2 * R ^ (-H))) ≤ C * R ^ (-B₁) ∧
        blDist (curveKernel 1 h l v) (limitLaw v) ≤ C' * R ^ (-D) := by
  obtain ⟨C₂, hC₂, H1⟩ := limitLaw_near hL hG
  refine ⟨C₂, hC₂, fun B B₁ hB => ?_⟩
  obtain ⟨H, C, hH, hC, H2⟩ := flat_mass B B₁ hB
  refine ⟨max H 1, C, le_max_right _ _, hC, fun D => ?_⟩
  obtain ⟨A, C', hA, hC', H1⟩ := H1 D
  refine ⟨C', hC', fun R hR20 => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  set h := min (R ^ (-A)) (R ^ (-(B + 3))) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := (min_le_left _ _).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith))
  set l := ⌈R / h⌉₊ with hl
  have hl1 : R ≤ l * h := by rw [← div_le_iff₀ hh0]; exact Nat.le_ceil _
  have hl2 : l * h ≤ R + h := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ R / h by positivity)).le
    calc (l : ℝ) * h ≤ (R / h + 1) * h := by gcongr
      _ = R + h := by field_simp
  have hl0 : 0 < l := Nat.ceil_pos.2 (by positivity)
  have nz : NeZero l := ⟨hl0.ne'⟩
  have hr : GapRange h R R l := ⟨hh0, hh1, hR20, le_rfl, by linarith, by linarith⟩
  refine ⟨h, l, nz, hh0, min_le_right _ _, hl1, hl2, fun v hR =>
    ⟨curveKernel_full 1 hh0 (by linarith) v, ?_, ?_⟩⟩
  · have hv : |v| + 1 ≤ R / 2 := by
      have h1 := abs_nonneg v
      have h2 : 1 + |v| ≤ Real.exp (1 + |v|) / 2 := by
        have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 + |v| by linarith)
        nlinarith
      have h3 : Real.exp (1 + |v|) ≤ R := (Real.exp_le_exp.2 (by nlinarith)).trans hR
      linarith
    refine (measureReal_mono (flatSet_mono le_rfl ?_) ?_).trans
      (H2 h R v l hr (min_le_right _ _) hv 1 (Or.inl rfl))
    · gcongr 2 * ?_
      exact Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (le_max_left _ _))
    · have := (curveKernel_spec (l := l) 1 hh0 v).1
      exact measure_ne_top _ _
  · exact (H1 h R v hh0 (min_le_left _ _) hR (Space.torus l hl0) ((div_le_iff₀ hh0).2 hl1) 1
      (Or.inl rfl)).2

/-- The limit measures over a window in the range of `R`, with their masses between `c R⁻¹` and one,
§70.4 [ss:conditional:4]. -/
private theorem reference_limit (hL : LastTest) (hG : GrowTest) {c R : ℝ} (hc : 0 < c)
    (hR : 0 < R) {I : Set ℝ} (hI : MeasurableSet I) (h0 : 0 < volume I) (h1 : volume I ≠ ∞)
    (H : ∀ v ∈ I, c * R⁻¹ ≤ (limitLaw v).real Set.univ ∧ (limitLaw v).real Set.univ ≤ 1) :
    MixRange limitLaw I (c * R⁻¹) 1 := by
  have hf := (limitLaw_spec hL hG).1
  refine ⟨measurable_limitLaw hL hG, hI, h0, h1, by positivity, fun v hv => ?_, fun v hv => ?_⟩
  · have := hf v
    exact ENNReal.ofReal_le_of_le_toReal (H v hv).1
  · have := hf v
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) zero_le_one).2 (H v hv).2

/-- A family of kernels within `e ≤ z / 2` of a family with masses in `[z, m]` has masses in
`[z / 2, m + z / 2]`, §70.4 [ss:conditional:4]. -/
private theorem reference_near {κ κ' : ℝ → Measure Curve} {I : Set ℝ} {z m e : ℝ}
    (K : MixRange κ' I z m) (hκ : Measurable κ) (hf : ∀ v, IsFiniteMeasure (κ v))
    (h : ∀ v ∈ I, blDist (κ v) (κ' v) ≤ e) (he : e ≤ z / 2) :
    MixRange κ I (z / 2) (m + z / 2) := by
  have hz := K.low_pos
  have one : IsBLTest fun _ : Curve => (1 : ℝ) :=
    ⟨fun _ => by rw [abs_one], (LipschitzWith.const 1).weaken zero_le_one⟩
  have near : ∀ v ∈ I, |(κ v).real Set.univ - (κ' v).real Set.univ| ≤ z / 2 := fun v hv => by
    have := hf v
    have : IsFiniteMeasure (κ' v) := ⟨(K.high v hv).trans_lt ENNReal.ofReal_lt_top⟩
    have := (blDist_le_iff _ _).1 ((h v hv).trans he) _ one
    simpa only [integral_const, smul_eq_mul, mul_one] using this
  refine ⟨hκ, K.set, K.pos, K.fin, by linarith, fun v hv => ?_, fun v hv => ?_⟩
  · have := hf v
    have f' : κ' v Set.univ ≠ ∞ := ((K.high v hv).trans_lt ENNReal.ofReal_lt_top).ne
    have h1 : z ≤ (κ' v).real Set.univ := (ENNReal.ofReal_le_iff_le_toReal f').1 (K.low v hv)
    exact ENNReal.ofReal_le_of_le_toReal (by
      have := (abs_le.1 (near v hv)).1
      rw [measureReal_def] at this h1
      rw [measureReal_def] at this
      linarith)
  · have := hf v
    have f' : κ' v Set.univ ≠ ∞ := ((K.high v hv).trans_lt ENNReal.ofReal_lt_top).ne
    have hm : 0 < m := by
      by_contra hm
      have h1 := (K.low v hv).trans (K.high v hv)
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hm)] at h1
      exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 hz))
    have h1 : (κ' v).real Set.univ ≤ m :=
      ENNReal.toReal_le_of_le_ofReal hm.le (K.high v hv)
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith)).2 ?_
    have := (abs_le.1 (near v hv)).2
    rw [measureReal_def] at this
    linarith

/-- A normalized mixture over a window has mass at most one, also when the masses vanish,
§70.4 [ss:conditional:4]. -/
private theorem reference_mass_le {κ : ℝ → Measure Curve} (hκ : Measurable κ) (I : Set ℝ) :
    mixLaw κ I Set.univ ≤ 1 := by
  rw [← lintegral_one, mixLaw_lintegral hκ I measurable_const]
  simp only [lintegral_one]
  exact ENNReal.div_self_le_one

/-- Two measures on `𝒞` of mass at most one differ by at most two on tests bounded by one, the
trivial bound in the comparison of §70.4 [ss:conditional:4]. -/
private theorem reference_dist_le (μ ν : Measure Curve) (h : μ Set.univ ≤ 1) (h' : ν Set.univ ≤ 1) :
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ ∀ G : Curve → ℝ, (∀ F, |G F| ≤ 1) →
      |∫ F, G F ∂μ - ∫ F, G F ∂ν| ≤ 2 := by
  have f1 : IsFiniteMeasure μ := ⟨h.trans_lt ENNReal.one_lt_top⟩
  have f2 : IsFiniteMeasure ν := ⟨h'.trans_lt ENNReal.one_lt_top⟩
  have one : ∀ (ρ : Measure Curve) [IsFiniteMeasure ρ], ρ Set.univ ≤ 1 → ∀ G : Curve → ℝ,
      (∀ F, |G F| ≤ 1) → |∫ F, G F ∂ρ| ≤ 1 := fun ρ _ hρ G hG => by
    have h1 := norm_integral_le_of_norm_le_const (μ := ρ) (f := G) (C := 1)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hG x)
    rw [one_mul, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  refine ⟨f1, f2, fun G hG => (abs_sub _ _).trans ?_⟩
  linarith [one μ h G hG, one ν h' G hG]

/-- **The kernels of a torus against the limit, integrated over the window**,
§70.4 [ss:conditional:4]: at a mesh `h ≤ R^{-A}` and scaled side at least `R` the normalized
integrals over `I` are within `C R^{1 - D}`; the length of the window cancels. -/
theorem torus_mix (hL : LastTest) (hG : GrowTest) : ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∀ D : ℝ, 2 ≤ D →
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (h R : ℝ) (I : Set ℝ), 0 < h → h ≤ R ^ (-A) →
    MeasurableSet I → 0 < volume I → volume I ≠ ∞ →
    (∀ v ∈ I, Real.exp (C₃ * (1 + |v|)) ≤ R) → ∀ (l : ℕ) [NeZero l], R ≤ l * h → ∀ sg,
      IsEdgeSign sg → blDist (mixLaw (curveKernel sg h l) I) (mixLaw limitLaw I) ≤
        C * R ^ (1 - D) := by
  obtain ⟨C₂, hC₂, H1⟩ := limitLaw_near hL hG
  obtain ⟨C₃, c, hC₃, hc, H2⟩ := limitLaw_low hL hG
  refine ⟨max C₂ C₃, hC₂.trans (le_max_left _ _), fun D hD => ?_⟩
  obtain ⟨A, C, hA, hC, H1⟩ := H1 D
  refine ⟨A, 4 * C / c, hA, by positivity, ?_⟩
  intro h R I hh hhR hI h0 h1 hR l _ hl sg hsg
  have mono : ∀ x, x ≤ max C₂ C₃ → ∀ v ∈ I, Real.exp (x * (1 + |v|)) ≤ R := fun x hx v hv =>
    (Real.exp_le_exp.2 (by gcongr)).trans (hR v hv)
  have hR0 : 0 < R := by
    obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero h0.ne'
    exact (Real.exp_pos _).trans_le (hR v hv)
  have K := reference_limit hL hG hc hR0 hI h0 h1 fun v hv =>
    H2 R v (mono _ (le_max_right _ _) v hv)
  have hm := measurable_curveKernel (l := l) hsg hh
  have hf : ∀ v, IsFiniteMeasure (curveKernel sg h l v) := fun v => (curveKernel_spec sg hh v).1
  have near : ∀ v ∈ I, blDist (curveKernel sg h l v) (limitLaw v) ≤ C * R ^ (-D) := fun v hv =>
    (H1 h R v hh hhR (mono _ (le_max_left _ _) v hv) (Space.torus l (NeZero.pos l))
      ((div_le_iff₀ hh).2 hl) sg hsg).2
  have pw : R ^ (-D) = R ^ (1 - D) * R⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hR0]; ring_nf
  have p0 : 0 < R ^ (1 - D) := by positivity
  by_cases hs : C * R ^ (-D) ≤ c * R⁻¹ / 2
  · refine (mixLaw_dist (reference_near K hm hf near hs) K near).trans ?_
    rw [pw]
    calc 2 * (C * (R ^ (1 - D) * R⁻¹)) / (c * R⁻¹) = 2 * C / c * R ^ (1 - D) := by field_simp
      _ ≤ _ := by gcongr; norm_num
  · obtain ⟨f1, f2, H3⟩ := reference_dist_le (mixLaw (curveKernel sg h l) I) (mixLaw limitLaw I)
      (reference_mass_le hm I) (reference_mass_le K.meas I)
    refine (blDist_le_iff _ _).2 fun G hG => (H3 G hG.bound).trans ?_
    rw [pw, not_le] at hs
    have hs' : c / 2 * R⁻¹ < C * R ^ (1 - D) * R⁻¹ := by linarith
    have := lt_of_mul_lt_mul_right hs' (by positivity)
    rw [show 4 * C / c * R ^ (1 - D) = 4 * (C * R ^ (1 - D)) / c by ring, le_div_iff₀ hc]
    linarith

/-- **The inversion of the curve under a mixture**, §70.4 [ss:conditional:4]: for a window in the
range of `R` and any probability measure `ν` on `𝒞`, the means of a test of the first level under
`ν` and under the normalized integral of the limit measures differ by at most
`C (R⁻¹ + R^{1 + H} d(ν, ·))`. The plateau test (69.7) [disp:limit:7] is read on one reference
torus. -/
theorem mix_invert (hL : LastTest) (hG : GrowTest) : ∃ C₃ H C : ℝ, 3 ≤ C₃ ∧ 1 ≤ H ∧ 0 < C ∧
    ∀ (R : ℝ) (I : Set ℝ), MeasurableSet I → 0 < volume I → volume I ≠ ∞ →
    (∀ v ∈ I, Real.exp (C₃ * (1 + |v|)) ≤ R) → ∀ ν : Measure Curve, IsProbabilityMeasure ν →
    ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
      |∫ F, φ F.hit ∂ν - ∫ F, φ F.hit ∂mixLaw limitLaw I| ≤
        C * (R⁻¹ + R ^ (1 + H) * blDist ν (mixLaw limitLaw I)) := by
  obtain ⟨C₂, hC₂, H1⟩ := reference_pair hL hG
  obtain ⟨C₃, c, hC₃, hc, H2⟩ := limitLaw_low hL hG
  obtain ⟨H, Cf, hH, hCf, H1⟩ := H1 1 6 le_rfl
  obtain ⟨C', hC', H1⟩ := H1 (2 * H + 23)
  refine ⟨max C₂ C₃, H, 12 + 16 * Cf / c + 100 * C' / c + 10, hC₂.trans (le_max_left _ _), hH,
    by positivity, ?_⟩
  intro R I hI h0 h1 hR ν hν φ hφ hφ'
  have mono : ∀ x, x ≤ max C₂ C₃ → ∀ v ∈ I, Real.exp (x * (1 + |v|)) ≤ R := fun x hx v hv =>
    (Real.exp_le_exp.2 (by gcongr)).trans (hR v hv)
  have hR20 : 20 ≤ R := by
    obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero h0.ne'
    refine le_trans ?_ (mono _ (le_max_right _ _) v hv)
    have a1 : Real.exp 3 ≤ Real.exp (C₃ * (1 + |v|)) := Real.exp_le_exp.2 (by
      nlinarith [abs_nonneg v])
    have a2 : (20 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [mul_pos (Real.exp_pos 1) (Real.exp_pos 1),
        mul_self_nonneg (Real.exp 1 - 2.7182818283)]
    linarith
  have hR0 : 0 < R := by linarith
  have K := reference_limit hL hG hc hR0 hI h0 h1 fun v hv =>
    H2 R v (mono _ (le_max_right _ _) v hv)
  obtain ⟨h, l, nz, hh, -, -, -, H1⟩ := H1 R hR20
  have H1 := fun v hv => H1 v (mono _ (le_max_left _ _) v hv)
  have hm := measurable_curveKernel (l := l) (sg := 1) (Or.inl rfl) hh
  have hf : ∀ v, IsFiniteMeasure (curveKernel 1 h l v) := fun v => (curveKernel_spec 1 hh v).1
  set lim := mixLaw limitLaw I with hlim
  set ref := mixLaw (curveKernel 1 h l) I with href
  set q := R ^ (-(2 * H + 23)) with hq
  have q0 : 0 < q := by positivity
  have r0 : 0 < R⁻¹ := by positivity
  have rH : 1 ≤ R ^ H := Real.one_le_rpow (by linarith) (by linarith)
  have pH : R ^ (1 + H) = R * R ^ H := by rw [Real.rpow_add hR0, Real.rpow_one]
  -- the powers of `R`
  have q1 : q * R * (R * R ^ H) ≤ R⁻¹ := by
    rw [← pH, hq, ← Real.rpow_neg_one, mul_assoc]
    nth_rw 2 [← Real.rpow_one R]
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have p1 := mixLaw_prob K
  have dn : 0 ≤ blDist ν lim := (blDist_metric ν lim ν).1
  have big : 0 ≤ R ^ (1 + H) * blDist ν lim := by positivity
  by_cases hs : C' * q ≤ c * R⁻¹ / 2
  swap
  · refine ((reference_dist_le ν lim prob_le_one prob_le_one).2.2 _ fun F => hφ _).trans ?_
    rw [not_le] at hs
    have q2 : q ≤ R⁻¹ * R⁻¹ := by
      have : q * R ≤ R⁻¹ := by
        refine le_trans ?_ q1
        exact le_mul_of_one_le_right (by positivity) (by nlinarith)
      calc q = q * R * R⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    have h2 : c / 2 * R⁻¹ < C' * R⁻¹ * R⁻¹ := by
      have : C' * q ≤ C' * (R⁻¹ * R⁻¹) := by gcongr
      linarith
    have h3 := lt_of_mul_lt_mul_right h2 r0.le
    have h4 : 2 ≤ 4 * C' / c * R⁻¹ := by
      rw [show 4 * C' / c * R⁻¹ = 4 * (C' * R⁻¹) / c by ring, le_div_iff₀ hc]
      linarith
    have e : (12 + 16 * Cf / c + 100 * C' / c + 10) * (R⁻¹ + R ^ (1 + H) * blDist ν lim) =
        4 * C' / c * R⁻¹ + (22 + 16 * Cf / c + 96 * C' / c) * R⁻¹ +
          (12 + 16 * Cf / c + 100 * C' / c + 10) * (R ^ (1 + H) * blDist ν lim) := by ring
    rw [e]
    have h5 : 0 ≤ (22 + 16 * Cf / c + 96 * C' / c) * R⁻¹ := by positivity
    have h6 : 0 ≤ (12 + 16 * Cf / c + 100 * C' / c + 10) * (R ^ (1 + H) * blDist ν lim) := by
      positivity
    linarith
  have K₁ := reference_near K hm hf (fun v hv => (H1 v hv).2.2) hs
  have p2 := mixLaw_prob K₁
  have e0 : 0 < R ^ (-H) := by positivity
  have e1 : R ^ (-H) ≤ 1 / 20 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hH)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) hR20
  have full : ∀ᵐ F ∂ref, F.fn R = 1 := by
    refine mixLaw_ae hm hI (IsClosed.measurableSet ?_) fun v hv => (H1 v hv).1
    exact isClosed_eq ((continuous_eval_const (ENNReal.ofReal R)).comp
      continuous_subtypeVal) continuous_const
  have flat : ref.real (flatSet (R ^ (-1 : ℝ)) (2 * R ^ (-H))) ≤ 2 * Cf / c * R⁻¹ := by
    refine (mixLaw_real_le K₁ (flatSet_isClosed (by positivity) (by linarith)).measurableSet
      fun v hv => (H1 v hv).2.1).trans ?_
    have : R ^ (-6 : ℝ) ≤ R⁻¹ * R⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc Cf * R ^ (-6 : ℝ) / (c * R⁻¹ / 2) ≤ Cf * (R⁻¹ * R⁻¹) / (c * R⁻¹ / 2) := by gcongr
      _ = _ := by field_simp
  have dist : blDist ref lim ≤ 2 * C' / c * (q * R) := by
    refine (mixLaw_dist K₁ K fun v hv => (H1 v hv).2.2).trans (le_of_eq ?_)
    field_simp
  have cost : (R + 4) / R ^ (-H) ≤ 2 * (R * R ^ H) := by
    rw [Real.rpow_neg hR0.le, div_inv_eq_mul]
    nlinarith
  have cost0 : 0 ≤ (R + 4) / R ^ (-H) := by positivity
  have last : 2 * (R * R ^ H) * blDist ref lim ≤ 4 * C' / c * R⁻¹ := by
    calc _ ≤ 2 * (R * R ^ H) * (2 * C' / c * (q * R)) := by gcongr
      _ = 4 * C' / c * (q * R * (R * R ^ H)) := by ring
      _ ≤ _ := by gcongr
  -- one comparison with the reference torus
  have one : ∀ (ρ : Measure Curve), IsProbabilityMeasure ρ →
      |∫ F, φ F.hit ∂ρ - ∫ F, φ F.hit ∂ref| ≤ 2 * R⁻¹ + 4 * (2 * Cf / c * R⁻¹) +
        2 * (R * R ^ H) * blDist ρ ref := by
    intro ρ hρ
    have a1 := hit_compare ρ ref (η := R ^ (-1 : ℝ)) (ε := R ^ (-H)) (T := R) (by positivity) e0
      (by linarith) (by linarith) full hφ hφ'
    rw [probReal_univ, probReal_univ] at a1
    have a2 : 0 ≤ blDist ρ ref := (blDist_metric ρ ref ρ).1
    have a3 := mul_le_mul_of_nonneg_right cost a2
    have a4 : R ^ (-1 : ℝ) = R⁻¹ := Real.rpow_neg_one R
    rw [a4] at a1 flat
    linarith
  have b1 := one ν hν
  have b2 := one lim p1
  have tri := (blDist_metric ν lim ref).2.2.1
  rw [(blDist_metric lim ref lim).2.1] at tri b2
  have b3 : 2 * (R * R ^ H) * blDist ν ref ≤
      2 * (R * R ^ H) * blDist ν lim + 2 * (R * R ^ H) * blDist ref lim := by
    rw [← mul_add]
    gcongr
  rw [abs_sub_comm] at b2
  have t := abs_sub_le (∫ F, φ F.hit ∂ν) (∫ F, φ F.hit ∂ref) (∫ F, φ F.hit ∂lim)
  rw [pH] at big ⊢
  have e : (12 + 16 * Cf / c + 100 * C' / c + 10) * (R⁻¹ + R * R ^ H * blDist ν lim) =
      4 * R⁻¹ + 8 * (2 * Cf / c * R⁻¹) + 2 * (4 * C' / c * R⁻¹) + 2 * (R * R ^ H) * blDist ν lim +
        ((18 + 92 * C' / c) * R⁻¹ +
          (20 + 16 * Cf / c + 100 * C' / c) * (R * R ^ H * blDist ν lim)) := by ring
  rw [e]
  have f1 : 0 ≤ (18 + 92 * C' / c) * R⁻¹ := by positivity
  have f2 : 0 ≤ (20 + 16 * Cf / c + 100 * C' / c) * (R * R ^ H * blDist ν lim) := by positivity
  linarith

/-- "Let the limiting distribution be the mixture" `∫_I m_v dv / ∫_I ρ(v) dv`,
§70.4 [ss:conditional:4]: the mean of a test of the first level under the normalized integral of the
limit measures, with `m_v = ρ(v) P_v`. -/
theorem mix_radiusLaw (hL : LastTest) (hG : GrowTest) {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ)
    {I : Set ℝ} (hI : MeasurableSet I) (h0 : 0 < volume I) (h1 : volume I ≠ ∞) {R : ℝ}
    (hR : ∀ v ∈ I, |v| ≤ R) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) :
    ∫ F, φ F.hit ∂mixLaw limitLaw I =
      (∫ v in I, ρ v * ∫ x, φ x ∂(radiusLaw v : Measure (Set.Ioi (0 : ℝ)))) / ∫ v in I, ρ v := by
  obtain ⟨C₃, c, hC₃, hc, H2⟩ := limitLaw_low hL hG
  have low : ∀ v ∈ I, c * (Real.exp (C₃ * (1 + R)))⁻¹ ≤ (limitLaw v).real Set.univ ∧
      (limitLaw v).real Set.univ ≤ 1 := fun v hv => H2 _ v (Real.exp_le_exp.2 (by
    have := hR v hv
    gcongr))
  have K := reference_limit hL hG hc (Real.exp_pos _) hI h0 h1 low
  have mass : ∀ v ∈ I, (limitLaw v).real Set.univ = ρ v := fun v hv => by
    have h2 := limitLaw_mass hL hG hρ v
    have h3 : 0 < (limitLaw v).real Set.univ := lt_of_lt_of_le (by positivity) (low v hv).1
    rw [measureReal_def, h2] at h3 ⊢
    exact ENNReal.toReal_ofReal (ENNReal.ofReal_pos.1 (ENNReal.toReal_pos_iff.1 h3).1).le
  rw [(mixLaw_integral K (G := fun F => φ F.hit) (hφ.comp measurable_curve_hit)
    fun F => hφ1 F.hit).2]
  refine congrArg₂ (· / ·) ?_ ?_
  · refine setIntegral_congr_fun hI fun v hv => ?_
    rw [← mass v hv]
    exact (radiusLaw_integral hL hG v hφ).symm
  · exact setIntegral_congr_fun hI mass

end AndersonEdge
