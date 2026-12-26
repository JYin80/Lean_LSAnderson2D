module

public import AndersonEdge.Dense.Moments
public import AndersonEdge.Dense.Mean

/-!
# Moment estimates at the scattering width

Lemma 36 [up:basic]. The constant of the first three bounds is absolute; only the threshold of
`A₀ ≤ η / λ²` depends on the exponent `p₀`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

section Helpers

variable {l : ℕ} [NeZero l]

/-- The law of the sample of §75 [dense] is a probability measure. -/
private theorem denseBasic_prob : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw; infer_instance

/-- The entries of the resolvent of §75 [dense] are measurable. -/
private theorem denseBasic_meas (M E : ℝ) {η : ℝ} (hη : 0 < η) (x y : Site l) :
    Measurable fun ω => denseG M E η ω x y := (denseG_deriv hη x y).1.continuous.measurable

/-- The trivial bound `|m| ≤ 1/η` and the sign `Im m ≥ 0` of the mean, used in the proof of
Lemma 36 [up:basic]. -/
private theorem denseBasic_mean (M E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖denseMean l M E η‖ ≤ 1 / η ∧ 0 ≤ (denseMean l M E η).im := by
  have := denseBasic_prob (l := l)
  have hi : Integrable (fun ω => denseG M E η ω (0 : Site l) 0) (noiseLaw l) :=
    Integrable.of_bound (denseBasic_meas M E hη 0 0).aestronglyMeasurable (1 / η)
      (ae_of_all _ fun ω => (denseG_row hη ω).2.2.2.1 0 0)
  have h1 : (denseMean l M E η).im = ∫ ω, (denseG M E η ω 0 0).im ∂noiseLaw l :=
    (integral_im hi).symm
  refine ⟨?_, ?_⟩
  · have h := norm_integral_le_of_norm_le_const (μ := noiseLaw l)
      (ae_of_all _ fun ω => (denseG_row (M := M) (E := E) hη ω).2.2.2.1 0 0)
    simpa [denseMean] using h
  · rw [h1]
    exact integral_nonneg fun ω => ((denseG_row hη ω).2.2.1 0).le

/-- The second moment is bounded by an `L^p` norm with `p ≥ 2`, used in the proof of
Lemma 36 [up:basic]. -/
private theorem denseBasic_second {f : (Site l → ℝ) → ℂ} (hf : Measurable f) {K p a : ℝ}
    (hK : ∀ ω, ‖f ω‖ ≤ K) (hp : 2 ≤ p) (ha : 0 ≤ a)
    (h : eLpNorm f (ENNReal.ofReal p) (noiseLaw l) ≤ ENNReal.ofReal a) :
    Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂noiseLaw l) ≤ a := by
  have := denseBasic_prob (l := l)
  have hm : MemLp f 2 (noiseLaw l) :=
    MemLp.of_bound hf.aestronglyMeasurable K (ae_of_all _ hK)
  have h1 : eLpNorm f 2 (noiseLaw l) ≤ ENNReal.ofReal a := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans h
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff ha] at h1
  rw [Real.sqrt_eq_rpow]
  simpa using h1

/-- With `M = λ⁻²` the condition `A λ² ≤ η` of Lemma 36 [up:basic] reads `A ≤ η M`. -/
private theorem denseBasic_scale {lam A η : ℝ} (h0 : 0 < lam) (h : A * lam ^ 2 ≤ η) :
    0 < invDisorder lam ∧ A ≤ η * invDisorder lam ∧ 1 / invDisorder lam = lam ^ 2 := by
  refine ⟨by unfold invDisorder; positivity, ?_, by simp [invDisorder]⟩
  rw [invDisorder, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

omit [NeZero l] in
/-- The side condition `l η ≥ 1` in the range of Lemma 36 [up:basic]. -/
private theorem denseBasic_side {lam η : ℝ} (h0 : 0 < lam) (h : 8 * lam ^ 2 ≤ η) (h1 : η ≤ 1)
    (hl : lam ^ (-3 : ℤ) ≤ (l : ℝ)) : 1 ≤ (l : ℝ) * η := by
  have hlam : lam ≤ 1 := by nlinarith
  have h2 : lam ^ (-3 : ℤ) * lam ^ 3 = 1 := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  calc (1 : ℝ) = lam ^ (-3 : ℤ) * lam ^ 3 := h2.symm
    _ ≤ (l : ℝ) * η := by
      gcongr
      nlinarith [sq_nonneg lam]

end Helpers

/-- The decreasing induction in the proof of Lemma 36 [up:basic], at all heights `η_j = 4^j η` up to
`j_*`, with `B = 4 (C₀ + 1)`. -/
theorem dense_induction : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ p₀ : ℝ, 4 ≤ p₀ → ∃ A : ℝ, 8 ≤ A ∧
    ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (lam δ η : ℝ) (js : ℕ), 0 < lam → -(1 / 4) ≤ δ →
      A * lam ^ 2 ≤ η → η ≤ 1 → lam ^ (-3 : ℤ) ≤ (l : ℝ) → 1 ≤ 4 ^ js * η → 4 ^ js * η ≤ 4 →
      ∀ j ≤ js, ∀ x : Site l,
        eLpNorm (fun ω => (denseG (invDisorder lam) (sg * (4 + δ)) (4 ^ j * η) ω x x).im)
            (ENNReal.ofReal (4 ^ j * p₀)) (noiseLaw l) ≤ ENNReal.ofReal (4 * (C₀ + 1)) ∧
        eLpNorm (fun ω => denseG (invDisorder lam) (sg * (4 + δ)) (4 ^ j * η) ω x x -
              denseMean l (invDisorder lam) (sg * (4 + δ)) (4 ^ j * η))
            (ENNReal.ofReal (4 ^ j * p₀)) (noiseLaw l) ≤ 1 ∧
        (denseMean l (invDisorder lam) (sg * (4 + δ)) (4 ^ j * η)).im ≤ 2 * C₀ + 1 := by
  obtain ⟨C₁, hC₁, hcen⟩ := dense_centered
  obtain ⟨C₀, hC₀, hsub⟩ := dense_mean_sub
  refine ⟨C₀, hC₀, fun p₀ hp₀ => ?_⟩
  set B : ℝ := 4 * (C₀ + 1) with hB
  have hB1 : 1 ≤ B := by linarith
  have hB3 : (B ^ (3 / 2 : ℝ)) ^ 2 = B ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num
  refine ⟨8 + C₀ + C₁ ^ 2 * B ^ 3 * p₀, by nlinarith [show 0 ≤ C₁ ^ 2 * B ^ 3 * p₀ by positivity],
    fun sg hs l _ lam δ η js h0 hδ hA hη1 hl hj1 _ => ?_⟩
  have := denseBasic_prob (l := l)
  obtain ⟨hM, hAM, -⟩ := denseBasic_scale h0 hA
  set M := invDisorder lam
  set E := sg * (4 + δ)
  have hP : 0 < C₁ ^ 2 * B ^ 3 * p₀ := by positivity
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hA
  have hside : 1 ≤ (l : ℝ) * η :=
    denseBasic_side h0 (le_trans (by gcongr; linarith) hA) hη1 hl
  suffices H : ∀ n j, js - j = n → j ≤ js → ∀ x : Site l,
      eLpNorm (fun ω => (denseG M E (4 ^ j * η) ω x x).im)
            (ENNReal.ofReal (4 ^ j * p₀)) (noiseLaw l) ≤ ENNReal.ofReal B ∧
        eLpNorm (fun ω => denseG M E (4 ^ j * η) ω x x - denseMean l M E (4 ^ j * η))
            (ENNReal.ofReal (4 ^ j * p₀)) (noiseLaw l) ≤ 1 ∧
        (denseMean l M E (4 ^ j * η)).im ≤ 2 * C₀ + 1 from fun j hj x => H _ j rfl hj x
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hjn hj
  have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have hηj : 0 < 4 ^ j * η := by positivity
  have hηj' : η ≤ 4 ^ j * η := le_mul_of_one_le_left hη.le h4
  have hpj : 4 ≤ 4 ^ j * p₀ := by nlinarith
  have hZ : ∀ x : Site l, eLpNorm (fun ω => denseG M E (4 ^ j * η) ω x x -
      denseMean l M E (4 ^ j * η)) (ENNReal.ofReal (4 ^ j * p₀)) (noiseLaw l) ≤
        ENNReal.ofReal 1 := by
    intro x
    have h := hcen l M E η p₀ B js hM hη hp₀ hB1 hj1 j hj
      (fun k hk hk' y => (ih (js - k) (by omega) k rfl hk' y).1) x
    rw [(denseMean_site M E _ x).1] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine abs_le_one_iff_mul_self_le_one.2 ?_ |> (le_abs_self _).trans
    rw [← sq, mul_pow, mul_pow, hB3, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_one
      (by positivity)]
    calc C₁ ^ 2 * B ^ 3 * (4 ^ j * p₀) = 4 ^ j * (C₁ ^ 2 * B ^ 3 * p₀) := by ring
      _ ≤ 4 ^ j * (η * M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hu0 := (denseBasic_mean (l := l) M E hηj).2
  have hu : (denseMean l M E (4 ^ j * η)).im ≤ 2 * C₀ + 1 := by
    by_cases hc : 4 ^ j * η ≤ 1
    · have h8 : 8 ≤ 4 ^ j * η * M := by
        calc (8 : ℝ) ≤ η * M := by linarith
          _ ≤ _ := by gcongr
      have h := hsub sg hs l M δ (4 ^ j * η) hM hδ hηj hc h8
        (hside.trans (by gcongr))
      obtain ⟨hR, -, hd⟩ := h (0 : Site l)
      have hs2 := denseBasic_second (((denseBasic_meas M E hηj (0 : Site l) 0)).sub_const
        (denseMean l M E (4 ^ j * η))) (K := 1 / (4 ^ j * η) + 1 / (4 ^ j * η))
        (fun ω => (norm_sub_le _ _).trans (add_le_add ((denseG_row hηj ω).2.2.2.1 0 0)
          (denseBasic_mean (l := l) M E hηj).1)) (p := 4 ^ j * p₀) (by linarith) zero_le_one
          (hZ 0)
      set u := (denseMean l M E (4 ^ j * η)).im
      have hq : C₀ * (4 ^ j * η * M)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        calc C₀ ≤ η * M := by linarith
          _ ≤ _ := by gcongr
      have h5 : u ≤ C₀ + Real.sqrt u := by
        have h6 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hd)
        rw [Complex.sub_im] at h6
        have h7 : C₀ * (4 ^ j * η * M)⁻¹ * Real.sqrt (∫ ω, ‖denseG M E (4 ^ j * η) ω 0 0 -
            denseMean l M E (4 ^ j * η)‖ ^ 2 ∂noiseLaw l) * Real.sqrt u ≤
              1 * 1 * Real.sqrt u := by
          gcongr
        linarith
      nlinarith [Real.sq_sqrt hu0, sq_nonneg (Real.sqrt u - 1)]
    · have h := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
        (denseBasic_mean (l := l) M E hηj).1)
      have : 1 / (4 ^ j * η) ≤ 1 := by rw [div_le_one hηj]; exact (not_le.1 hc).le
      linarith
  intro x
  refine ⟨?_, by simpa using hZ x, hu⟩
  have h1 : (fun ω => (denseG M E (4 ^ j * η) ω x x).im) =
      (fun ω => (denseG M E (4 ^ j * η) ω x x - denseMean l M E (4 ^ j * η)).im) +
        fun _ => (denseMean l M E (4 ^ j * η)).im := by
    funext ω; simp
  have hm := (denseBasic_meas M E hηj x x).sub_const (denseMean l M E (4 ^ j * η))
  rw [h1]
  refine (eLpNorm_add_le (by rw [ENNReal.one_le_ofReal]; linarith)).trans ?_
  calc _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * C₀ + 1) := by
        gcongr
        · refine (eLpNorm_mono (Complex.measurable_im.comp hm).aestronglyMeasurable
            fun ω => ?_).trans (hZ x)
          exact Complex.abs_im_le_norm _
        · refine (eLpNorm_le_of_ae_bound (C := 2 * C₀ + 1)
            aestronglyMeasurable_const (ae_of_all _ fun ω => ?_)).trans ?_
          · rw [Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu
          · simp
    _ ≤ ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_add (by norm_num) (by linarith)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Lemma 36 [up:basic], the three bounds, for both signs of the energy: `‖Y_x‖_{p₀} ≤ C`,
`|m| ≤ C (1 + log(1/η))`, `‖G_xx - m‖_{p₀} ≤ C (p₀ λ²/η)^{1/2}`. -/
theorem dense_basic : ∃ C : ℝ, 1 ≤ C ∧ ∀ p₀ : ℝ, 4 ≤ p₀ → ∃ A : ℝ, 8 ≤ A ∧
    ∀ A₀ : ℝ, A ≤ A₀ → ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (lam δ η : ℝ), 0 < lam →
      -(1 / 4) ≤ δ → A₀ * lam ^ 2 ≤ η → η ≤ 1 → lam ^ (-3 : ℤ) ≤ (l : ℝ) →
      ‖denseMean l (invDisorder lam) (sg * (4 + δ)) η‖ ≤ C * (1 + Real.log (1 / η)) ∧
      ∀ x : Site l,
        eLpNorm (fun ω => (denseG (invDisorder lam) (sg * (4 + δ)) η ω x x).im)
            (ENNReal.ofReal p₀) (noiseLaw l) ≤ ENNReal.ofReal C ∧
        eLpNorm (fun ω => denseG (invDisorder lam) (sg * (4 + δ)) η ω x x -
              denseMean l (invDisorder lam) (sg * (4 + δ)) η)
            (ENNReal.ofReal p₀) (noiseLaw l) ≤
          ENNReal.ofReal (C * Real.sqrt (p₀ * lam ^ 2 / η)) := by
  obtain ⟨C₁, hC₁, hcen⟩ := dense_centered
  obtain ⟨C₂, hC₂, hsub⟩ := dense_mean_sub
  obtain ⟨C₀, hC₀, hind⟩ := dense_induction
  set B : ℝ := 4 * (C₀ + 1) with hB
  have hB1 : 1 ≤ B := by linarith
  set u₀ := Real.sqrt (2 * C₀ + 1) with hu₀
  have hBp : 0 < C₁ * B ^ (3 / 2 : ℝ) := by positivity
  have hBq : 0 ≤ C₂ * u₀ := by positivity
  refine ⟨B + C₁ * B ^ (3 / 2 : ℝ) + (C₂ + C₂ * u₀), by linarith, fun p₀ hp₀ => ?_⟩
  obtain ⟨A, hA8, hA⟩ := hind p₀ hp₀
  refine ⟨A, hA8, fun A₀ hA₀ sg hs l _ lam δ η h0 hδ hη0 hη1 hl => ?_⟩
  have := denseBasic_prob (l := l)
  have hAη : A * lam ^ 2 ≤ η := le_trans (by gcongr) hη0
  obtain ⟨hM, hAM, hlam⟩ := denseBasic_scale h0 hAη
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hAη
  have hside : 1 ≤ (l : ℝ) * η := denseBasic_side h0 (le_trans (by gcongr) hAη) hη1 hl
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / η) (y := 4)
    (by rw [le_div_iff₀ hη]; linarith) (by norm_num)
  have hj1 : 1 ≤ 4 ^ (n + 1) * η := by rw [div_lt_iff₀ hη] at hn2; exact hn2.le
  have hj4 : 4 ^ (n + 1) * η ≤ 4 := by rw [le_div_iff₀ hη] at hn1; rw [pow_succ]; linarith
  have H := hA sg hs l lam δ η (n + 1) h0 hδ hAη hη1 hl hj1 hj4
  set M := invDisorder lam
  set E := sg * (4 + δ)
  have H0 := H 0 (Nat.zero_le _)
  simp only [pow_zero, one_mul] at H0
  refine ⟨?_, fun x => ⟨(H0 x).1.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩⟩
  · obtain ⟨-, hR, hd⟩ := hsub sg hs l M δ η hM hδ hη hη1 (hA8.trans hAM) hside (0 : Site l)
    have hs2 := denseBasic_second (((denseBasic_meas M E hη (0 : Site l) 0)).sub_const
        (denseMean l M E η)) (K := 1 / η + 1 / η)
        (fun ω => (norm_sub_le _ _).trans (add_le_add ((denseG_row hη ω).2.2.2.1 0 0)
          (denseBasic_mean (l := l) M E hη).1)) (p := p₀) (by linarith) zero_le_one
          (by simpa using (H0 0).2.1)
    have hq : (η * M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
    have hsq : Real.sqrt (denseMean l M E η).im ≤ u₀ := Real.sqrt_le_sqrt (H0 0).2.2
    have h7 : C₂ * (η * M)⁻¹ * Real.sqrt (∫ ω, ‖denseG M E η ω 0 0 -
        denseMean l M E η‖ ^ 2 ∂noiseLaw l) * Real.sqrt (denseMean l M E η).im ≤
          C₂ * 1 * 1 * u₀ := by gcongr
    have h8 := norm_sub_norm_le (denseMean l M E η)
      (freeR l (((sg * (4 + δ) : ℝ) : ℂ) - Complex.I * η - ((M⁻¹ : ℝ) : ℂ) *
        denseMean l M E η) 0 0)
    have h9 : ‖denseMean l M E η‖ ≤ C₂ * (1 + Real.log (1 / η)) + C₂ * u₀ := by linarith
    refine h9.trans ?_
    nlinarith [mul_nonneg hBq hlog, mul_nonneg hBp.le hlog,
      mul_nonneg (by linarith : 0 ≤ B) hlog]
  · have h := hcen l M E η p₀ B (n + 1) hM hη hp₀ hB1 hj1 0 (Nat.zero_le _)
      (fun k _ hk' y => (H k hk' y).1) x
    simp only [pow_zero, one_mul] at h
    rw [(denseMean_site M E _ x).1] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have : p₀ / (η * M) = p₀ * lam ^ 2 / η := by rw [← hlam]; field_simp
    rw [this]
    gcongr
    linarith

/-- Lemma 36 [up:basic], the last sentence: at the height `c λ²` all moments of `Y_x` are bounded
by constants that depend on `c` and on the exponent. -/
theorem dense_basic_multiple (c p : ℝ) (hc : 0 < c) (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧
    ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l] (lam δ : ℝ), 0 < lam → -(1 / 4) ≤ δ →
      lam ^ (-3 : ℤ) ≤ (l : ℝ) → ∀ x : Site l,
      eLpNorm (fun ω => (denseG (invDisorder lam) (sg * (4 + δ)) (c * lam ^ 2) ω x x).im)
        (ENNReal.ofReal p) (noiseLaw l) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hb⟩ := dense_basic
  obtain ⟨A, hA8, hA⟩ := hb (max p 4) (le_max_right _ _)
  set c' := max A c
  have hc' : 0 < c' := lt_max_of_lt_right hc
  refine ⟨c' / c * C, by positivity, fun sg hs l _ lam δ h0 hδ hl x => ?_⟩
  have := denseBasic_prob (l := l)
  have hη : 0 < c * lam ^ 2 := by positivity
  have hle : c * lam ^ 2 ≤ c' * lam ^ 2 := by gcongr; exact le_max_right _ _
  have hm := fun η (h : 0 < η) => (Complex.measurable_im.comp
    (denseBasic_meas (l := l) (invDisorder lam) (sg * (4 + δ)) h x x)).aestronglyMeasurable
      (μ := noiseLaw l)
  by_cases h1 : c' * lam ^ 2 ≤ 1
  · have h2 := ((hA c' (le_max_left _ _) sg hs l lam δ _ h0 hδ le_rfl h1 hl).2 x).1
    calc _ ≤ eLpNorm ((c' / c) • fun ω => (denseG (invDisorder lam) (sg * (4 + δ))
            (c' * lam ^ 2) ω x x).im) (ENNReal.ofReal p) (noiseLaw l) := by
          refine eLpNorm_mono (hm _ hη) fun ω => ?_
          have h3 := denseG_height (M := invDisorder lam) (E := sg * (4 + δ)) hη hle ω x
          have h4 := ((denseG_row (M := invDisorder lam) (E := sg * (4 + δ)) hη ω).2.2.1 x).le
          rw [mul_div_mul_right _ _ (by positivity)] at h3
          rw [Real.norm_eq_abs, abs_of_nonneg h4]
          exact h3.trans (le_abs_self _)
      _ = ENNReal.ofReal (c' / c) * eLpNorm (fun ω => (denseG (invDisorder lam) (sg * (4 + δ))
            (c' * lam ^ 2) ω x x).im) (ENNReal.ofReal p) (noiseLaw l) := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      _ ≤ ENNReal.ofReal (c' / c) * ENNReal.ofReal C := by
          gcongr
          exact (eLpNorm_le_eLpNorm_of_exponent_le
            (ENNReal.ofReal_le_ofReal (le_max_left _ _))).trans h2
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
  · refine (eLpNorm_le_of_ae_bound (C := c' / c * C) (hm _ hη)
      (ae_of_all _ fun ω => ?_)).trans (by simp)
    refine (Complex.abs_im_le_norm _).trans (((denseG_row hη ω).2.2.2.1 x x).trans ?_)
    calc 1 / (c * lam ^ 2) ≤ c' * lam ^ 2 / (c * lam ^ 2) := by gcongr; exact (not_le.1 h1).le
      _ = c' / c := by field_simp
      _ ≤ c' / c * C := le_mul_of_one_le_right (by positivity) hC

end AndersonEdge
