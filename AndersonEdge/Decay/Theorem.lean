module

public import AndersonEdge.Decay.Energy
public import AndersonEdge.Decay.PlaneSpec

/-!
# Theorem 8

(2.18) [main:variation] on the plane, and Theorem 8 [main:decay].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- On a torus of side above twice the distance, two sites read periodically keep their distance,
§4.5 [ext:3.5]. -/
private theorem theorem8_torusDist {l : ℕ} [NeZero l] {x y : Plane} (h : 2 * planeDist x y < l) :
    torusDist (((x.1 : ZMod l), (x.2 : ZMod l)) : Site l) ((y.1 : ZMod l), (y.2 : ZMod l)) =
      planeDist x y :=
  Anderson2D.variationOpen_torusDist (x := x) (y := y) h.le

/-- The right side of (2.18) [main:variation] grows when the constant grows and the rate drops. -/
private theorem theorem8_rate_mono {lam C C' c c' d : ℝ} (hlam : 0 < lam) (hC : C' ≤ C)
    (hc : c ≤ c') (hd : 0 ≤ d) (J : Set ℝ) :
    ENNReal.ofReal (C' / lam) * ∫⁻ E in J, ENNReal.ofReal (Real.exp
        (-c' * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * d)) ≤
      ENNReal.ofReal (C / lam) * ∫⁻ E in J, ENNReal.ofReal (Real.exp
        (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * d)) := by
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC hlam.le))
    (lintegral_mono fun E => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hm : 0 ≤ min 1 (Real.sqrt (|E| - shiftedEdge lam)) :=
    le_min zero_le_one (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc) hm) hd

/-- The right side of (4.2) [fmm:corr] grows when the constant grows and the rate drops. -/
private theorem theorem8_block_mono {s L d c c' C C' : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hC' : 0 ≤ C') (hC : C' ≤ C) (hc : c ≤ c') :
    ENNReal.ofReal (C' * (1 + s) ^ C' * L ^ 2 * Real.exp (-c' * d / L)) ≤
      ENNReal.ofReal (C * (1 + s) ^ C * L ^ 2 * Real.exp (-c * d / L)) := by
  have h1 : (1 : ℝ) ≤ 1 + s := by linarith
  have h2 : (1 + s) ^ C' ≤ (1 + s) ^ C := Real.rpow_le_rpow_of_exponent_le h1 hC
  have h3 : Real.exp (-c' * d / L) ≤ Real.exp (-c * d / L) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) hd) hL)
  have h4 : 0 ≤ (1 + s) ^ C' := Real.rpow_nonneg (by linarith) _
  have h5 : 0 ≤ C := hC'.trans hC
  exact ENNReal.ofReal_le_ofReal (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul hC h2 h4 h5) (sq_nonneg L)) h3 (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg h5 (h4.trans h2)) (sq_nonneg L)))

/-- The time evolution on the plane is bounded by the variation, sample by sample,
(2.18) [main:variation]. -/
theorem planeOrbit_le (M : ℝ) (ω : Plane → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) (x y : Plane) :
    ⨆ t : ℝ, evolutionEntry (planeKernel M ω) J x y t ≤ (planeKernel M ω y x).variation J := by
  refine iSup_le fun t => ?_
  have he : ∀ v : ℝ, ‖Complex.exp (-Complex.I * t * v)‖ₑ = 1 := fun v => by
    have : -Complex.I * (t : ℂ) * (v : ℂ) = ((-(t * v) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [← ofReal_norm, this, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
  refine VectorMeasure.eNorm_integral_le_lintegral_eNorm.trans_eq ?_
  rw [VectorMeasure.variation_restrict hJ, ContinuousLinearMap.opENorm_mul, one_mul]
  simp only [he, lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- (2.18) [main:variation] on the plane. -/
theorem planeVar_le : ∃ S₀ c C : ℝ, 1 ≤ S₀ ∧ 0 < c ∧ 0 < C ∧ ∀ lam : ℝ, 0 < lam →
    lam ^ 2 * S₀ ≤ 1 → ∀ J : Set ℝ, MeasurableSet J →
      (∀ E ∈ J, S₀ * lam ^ 2 ≤ |E| - shiftedEdge lam) → ∀ x y : Plane,
        ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation J ∂planeLaw ≤
          ENNReal.ofReal (C / lam) * ∫⁻ E in J, ENNReal.ofReal (Real.exp
            (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * planeDist x y)) := by
  obtain ⟨S, c, C, hS, hc, hC, h⟩ := torusVar_le
  refine ⟨2 * S, c, C, by linarith, hc, hC, fun lam hlam hsmall J hJ hfar x y => ?_⟩
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hlam2 : 0 < lam ^ 2 := pow_pos hlam 2
  have hsmall' : lam ^ 2 * S ≤ 1 := by linarith [mul_nonneg hlam2.le hS0.le]
  -- the open window on which the torus bound holds
  set G : Set ℝ := {E | S * lam ^ 2 < |E| - shiftedEdge lam} with hG
  have hGo : IsOpen G := isOpen_lt continuous_const (continuous_abs.sub continuous_const)
  have hJG : J ⊆ G := fun E hE => by
    change S * lam ^ 2 < |E| - shiftedEdge lam
    linarith [hfar E hE, mul_pos hS0 hlam2]
  set f : ℝ → ℝ≥0∞ := fun E => ENNReal.ofReal (Real.exp
    (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * planeDist x y)) with hf
  have hfm : Measurable f := by
    rw [hf]
    fun_prop
  have hf1 : ∀ E, f E ≤ 1 := fun E => by
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
    rw [neg_mul, neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg hc.le (le_min zero_le_one (Real.sqrt_nonneg _)))
      (Nat.cast_nonneg _)
  have key := blockMeasure_lintegral_le (M := invDisorder lam) (inv_pos.2 hlam2) {y} {x} hGo
    (w := fun E => ENNReal.ofReal (C / lam) * f E) (hfm.const_mul _)
    (fun K hK _ => ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_ne_top)
      ((lintegral_mono fun E => (mul_le_mul' le_rfl (hf1 E)).trans_eq (mul_one _)).trans_eq
        (setLIntegral_const _ _)))
    (2 * planeDist x y + 1) (fun l _ hl J' hJ' hJG' => ?_) hJ hJG
  · rw [lintegral_const_mul _ hfm] at key
    simp only [blockMeasure_singleton] at key
    exact key.2
  · rw [lintegral_const_mul _ hfm]
    have htor := h lam hlam hsmall' J' hJ' (fun E hE => (hJG' hE).le) l
      ((x.1 : ZMod l), (x.2 : ZMod l)) ((y.1 : ZMod l), (y.2 : ZMod l))
    rw [theorem8_torusDist (by omega)] at htor
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) htor
    rw [torusVar]
    congr 1
    funext _ ψ
    simp only [Finset.sum_singleton, pullOn, Real.sqrt_sq (norm_nonneg _)]
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm]

/-- Theorem 8 [main:decay]. -/
theorem decay_holds : DecayTarget := by
  -- the threshold of each clause as a function of `τ₀`, and the two thresholds of (2.18)
  choose! s₁ c₁ C₁ hs₁ hc₁ hC₁ h₁ using fun τ₀ : ℝ => @site_half τ₀
  choose! s₂ c₂ C₂ hs₂ hc₂ hC₂ h₂ using fun τ₀ : ℝ => @corr_torus τ₀
  choose! s₃ c₃ C₃ hs₃ hc₃ hC₃ h₃ using fun τ₀ : ℝ => @corr_plane τ₀
  obtain ⟨St, ct, Ct, hSt, hct, hCt, htor⟩ := torusVar_le
  obtain ⟨Sp, cp, Cp, hSp, hcp, hCp, hpla⟩ := planeVar_le
  refine ⟨fun τ => max (max (s₁ τ) (max (s₂ τ) (s₃ τ))) (max St Sp), fun τ₀ hτ => ?_,
    min ct cp, max Ct Cp, lt_min hct hcp, lt_max_of_lt_left hCt,
    fun lam hlam hsmall J hJ hfar => ?_⟩
  · refine ⟨min (c₁ τ₀) (min (c₂ τ₀) (c₃ τ₀)), max (C₁ τ₀) (max (C₂ τ₀) (C₃ τ₀)),
      lt_min (hc₁ τ₀ hτ) (lt_min (hc₂ τ₀ hτ) (hc₃ τ₀ hτ)), lt_max_of_lt_left (hC₁ τ₀ hτ),
      zero_lt_one.trans_le (hSt.trans ((le_max_left _ _).trans (le_max_right _ _))),
      fun lam s hlam hs hh => ?_⟩
    have e : max (s₁ τ₀) (max (s₂ τ₀) (s₃ τ₀)) ≤ s := (le_max_left _ _).trans hs
    have e1 : s₁ τ₀ ≤ s := (le_max_left _ _).trans e
    have e2 : s₂ τ₀ ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans e)
    have e3 : s₃ τ₀ ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans e)
    have hs0 : 0 ≤ s := zero_le_one.trans ((hs₁ τ₀ hτ).trans e1)
    refine ⟨fun E hE l _ x y => ?_, fun sg hsg J hJ hE => ⟨fun l _ hl x y => ?_, fun x y => ?_⟩,
      (h₃ τ₀ hτ lam s hlam e3 hh).2⟩
    · obtain ⟨hu, hi, hb⟩ := h₁ τ₀ hτ lam s hlam e1 hh E hE l x y
      have hC0 : 0 ≤ max (C₁ τ₀) (max (C₂ τ₀) (C₃ τ₀)) * (Real.sqrt lam)⁻¹ :=
        mul_nonneg ((hC₁ τ₀ hτ).le.trans (le_max_left _ _)) (inv_nonneg.2 (Real.sqrt_nonneg _))
      refine ⟨hu, hi, hb.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (Real.sqrt_nonneg _)))
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC0)⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (mul_nonneg hlam.le (Real.sqrt_nonneg _))) (Nat.cast_nonneg _)
    · exact (h₂ τ₀ hτ lam s hlam e2 hh sg hsg J hJ hE l hl x y).trans
        (mul_le_mul' (theorem8_block_mono hs0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (hC₂ τ₀ hτ).le ((le_max_left _ _).trans (le_max_right _ _))
          ((min_le_right _ _).trans (min_le_left _ _))) le_rfl)
    · exact ((h₃ τ₀ hτ lam s hlam e3 hh).1 sg hsg J hJ hE x y).trans
        (mul_le_mul' (theorem8_block_mono hs0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (hC₃ τ₀ hτ).le ((le_max_right _ _).trans (le_max_right _ _))
          ((min_le_right _ _).trans (min_le_right _ _))) le_rfl)
  · have hS : max St Sp ≤ max (max (s₁ 1) (max (s₂ 1) (s₃ 1))) (max St Sp) := le_max_right _ _
    have hSt' := (le_max_left St Sp).trans hS
    have hSp' := (le_max_right St Sp).trans hS
    have ht : lam ^ 2 * St ≤ 1 :=
      (mul_le_mul_of_nonneg_left hSt' (sq_nonneg _)).trans hsmall
    have hp : lam ^ 2 * Sp ≤ 1 :=
      (mul_le_mul_of_nonneg_left hSp' (sq_nonneg _)).trans hsmall
    have hft : ∀ E ∈ J, St * lam ^ 2 ≤ |E| - shiftedEdge lam := fun E hE =>
      (mul_le_mul_of_nonneg_right hSt' (sq_nonneg _)).trans (hfar E hE)
    have hfp : ∀ E ∈ J, Sp * lam ^ 2 ≤ |E| - shiftedEdge lam := fun E hE =>
      (mul_le_mul_of_nonneg_right hSp' (sq_nonneg _)).trans (hfar E hE)
    refine ⟨fun l _ x y => ⟨lintegral_mono fun ω => torusOrbit_le _ _ _ _ ω,
      (htor lam hlam ht J hJ hft l x y).trans (theorem8_rate_mono hlam (le_max_left _ _)
        (min_le_left _ _) (Nat.cast_nonneg _) J)⟩,
      fun x y => ⟨lintegral_mono fun ω => planeOrbit_le _ ω hJ x y,
        (hpla lam hlam hp J hJ hfp x y).trans (theorem8_rate_mono hlam (le_max_right _ _)
          (min_le_right _ _) (Nat.cast_nonneg _) J)⟩⟩

/-! ### Instances of the hypotheses -/

/-- The disorder strength `S^{-1/2}` is positive, and `λ² S = 1`. -/
private theorem theorem8_lam {S : ℝ} (hS : 1 ≤ S) :
    0 < (Real.sqrt S)⁻¹ ∧ ((Real.sqrt S)⁻¹) ^ 2 * S = 1 := by
  have h : 0 < S := zero_lt_one.trans_le hS
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 h), ?_⟩
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- All hypotheses of (2.18) [main:variation] on the plane hold at `λ = S^{-1/2}` on every window
above `B_λ + 1`. -/
private theorem theorem8_window {S : ℝ} (hS : 1 ≤ S) : ((Real.sqrt S)⁻¹) ^ 2 * S ≤ 1 ∧
    ∀ b : ℝ, ∀ E ∈ Set.Icc (shiftedEdge (Real.sqrt S)⁻¹ + 1) b,
      S * (Real.sqrt S)⁻¹ ^ 2 ≤ |E| - shiftedEdge (Real.sqrt S)⁻¹ := by
  refine ⟨(theorem8_lam hS).2.le, fun b E hE => ?_⟩
  rw [mul_comm, (theorem8_lam hS).2]
  linarith [hE.1, le_abs_self E]

-- The orbit bound at the potential `x₁`, on `[1, 2]`, for the sites `(0, 0)` and `(3, 1)`.
example := planeOrbit_le 4 (fun x => (x.1 : ℝ)) (J := Set.Icc 1 2) measurableSet_Icc (0, 0) (3, 1)

-- (2.18) [main:variation] on the plane at `λ = S₀^{-1/2}`, on `[B_λ + 1, B_λ + 2]`, for the sites
-- `(0, 0)` and `(4, 1)`.
example := planeVar_le.imp fun S₀ h => h.imp fun _ h => h.imp fun _ h =>
  h.2.2.2 (Real.sqrt S₀)⁻¹ (theorem8_lam h.1).1 (theorem8_window h.1).1 _ measurableSet_Icc
    ((theorem8_window h.1).2 (shiftedEdge (Real.sqrt S₀)⁻¹ + 2)) (0, 0) (4, 1)

/-- The weighted sums of the variations are finite on the windows `[B_λ + 1, B_λ + 2 + n]`, from
(2.18) [main:variation] on the plane. -/
private theorem theorem8_sum_hyp : ∃ S : ℝ, 1 ≤ S ∧ ∀ n : ℕ, ∃ β : ℝ, 0 < β ∧ ∀ x : Plane,
    ∑' y : Plane, ENNReal.ofReal (Real.exp (β * planeDist x y)) *
      ∫⁻ ω, (planeKernel (invDisorder (Real.sqrt S)⁻¹) ω y x).variation
        (Set.Icc (shiftedEdge (Real.sqrt S)⁻¹ + 1) (shiftedEdge (Real.sqrt S)⁻¹ + 2 + n))
        ∂planeLaw ≠ ∞ := by
  obtain ⟨S, c, C, hS, hc, hC, h⟩ := planeVar_le
  refine ⟨S, hS, fun n => ⟨c / 2, half_pos hc, fun x => ?_⟩⟩
  have hl : 0 < (Real.sqrt S)⁻¹ := (theorem8_lam hS).1
  have hs : Summable fun y : Plane =>
      C / (Real.sqrt S)⁻¹ * (n + 1) * Real.exp (-(c / 2) * planeDist x y) :=
    (Anderson2D.purePoint_summable_exp_planeDist (half_pos hc) x).mul_left _
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun y => ?_)
  have h1 := h _ hl (theorem8_window hS).1 _ measurableSet_Icc
    ((theorem8_window hS).2 (shiftedEdge (Real.sqrt S)⁻¹ + 2 + n)) x y
  have h2 : ∫⁻ E in Set.Icc (shiftedEdge (Real.sqrt S)⁻¹ + 1)
      (shiftedEdge (Real.sqrt S)⁻¹ + 2 + n), ENNReal.ofReal (Real.exp
        (-c * min 1 (Real.sqrt (|E| - shiftedEdge (Real.sqrt S)⁻¹)) * planeDist x y)) =
      ENNReal.ofReal (Real.exp (-c * planeDist x y)) * ENNReal.ofReal (n + 1) := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ =>
      ENNReal.ofReal (Real.exp (-c * planeDist x y))) fun E hE => ?_, setLIntegral_const,
      Real.volume_Icc]
    · congr 2
      ring
    · have hm : min 1 (Real.sqrt (|E| - shiftedEdge (Real.sqrt S)⁻¹)) = 1 := by
        refine min_eq_left (Real.one_le_sqrt.2 ?_)
        linarith [hE.1, le_abs_self E]
      simp only [hm, mul_one]
  rw [h2] at h1
  refine (mul_le_mul' le_rfl h1).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have e : Real.exp (-(c / 2) * planeDist x y) =
      Real.exp (c / 2 * planeDist x y) * Real.exp (-c * planeDist x y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  congr 1
  ring

-- `planeLocalized_of_variation` on the windows `[B_λ + 1, B_λ + 2 + n]`, with its hypothesis taken
-- from (2.18) [main:variation] on the plane.
example : ∃ S : ℝ, 1 ≤ S ∧ PlaneLocalized (invDisorder (Real.sqrt S)⁻¹)
    (⋃ n : ℕ, Set.Icc (shiftedEdge (Real.sqrt S)⁻¹ + 1)
      (shiftedEdge (Real.sqrt S)⁻¹ + 2 + n)) := by
  obtain ⟨S, hS, h⟩ := theorem8_sum_hyp
  exact ⟨S, hS, planeLocalized_of_variation (inv_pos.2 (pow_pos (theorem8_lam hS).1 2))
    (fun _ => measurableSet_Icc) h⟩

-- Theorem 8 [main:decay] at `s = s₀(1)` and `λ = s^{-1/2}`, where `h = L = 1`: the site bound at
-- `E = B_λ + 1` and the block bound on `[B_λ + 1, B_λ + 2]` on the torus of side 500 for sites at
-- distance 200, and (2.18) [main:variation] on the same window on the torus and on the plane.
example : True := by
  obtain ⟨s₀, h₁, c, C, -, -, h₂⟩ := decay_holds
  obtain ⟨c', C', -, -, hs, h⟩ := h₁ 1 one_pos
  have hr : 0 < Real.sqrt (s₀ 1) := Real.sqrt_pos.2 hs
  have hlam : 0 < (Real.sqrt (s₀ 1))⁻¹ := inv_pos.2 hr
  have e1 : (Real.sqrt (s₀ 1))⁻¹ * Real.sqrt (s₀ 1) = 1 := inv_mul_cancel₀ hr.ne'
  have e2 : (Real.sqrt (s₀ 1))⁻¹ ^ 2 * s₀ 1 = 1 := by
    rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  have hw : ∀ E ∈ Set.Icc (shiftedEdge (Real.sqrt (s₀ 1))⁻¹ + 1)
      (shiftedEdge (Real.sqrt (s₀ 1))⁻¹ + 2),
      1 * ((Real.sqrt (s₀ 1))⁻¹ ^ 2 * s₀ 1) ≤ 1 * E - shiftedEdge (Real.sqrt (s₀ 1))⁻¹ := by
    intro E hE
    rw [e2]
    linarith [hE.1]
  have h3 := h _ (s₀ 1) hlam le_rfl e1.le
  have hsite := h3.1 (shiftedEdge (Real.sqrt (s₀ 1))⁻¹ + 1)
    (by rw [e2]; linarith [le_abs_self (shiftedEdge (Real.sqrt (s₀ 1))⁻¹ + 1)])
    500 (0, 0) (200, 0)
  have hblock := (h3.2.1 1 (Or.inl rfl) _ measurableSet_Icc hw).1 500
    (by rw [e1, div_one, Nat.ceil_one]) (0, 0) (200, 0)
  have hvar := h₂ _ hlam (by rw [e2]) _ measurableSet_Icc (fun E (hE : E ∈ Set.Icc
      (shiftedEdge (Real.sqrt (s₀ 1))⁻¹ + 1) (shiftedEdge (Real.sqrt (s₀ 1))⁻¹ + 2)) => by
    rw [mul_comm, e2]
    linarith [hE.1, le_abs_self E])
  have htorus := hvar.1 500 (0, 0) (200, 0)
  have hplane := hvar.2 (0, 0) (200, 7)
  trivial

end AndersonEdge
