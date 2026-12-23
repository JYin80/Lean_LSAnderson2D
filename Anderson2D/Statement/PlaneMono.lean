module

public import Anderson2D.MainDefs

/-!
# Monotonicity of the plane bounds

The plane variation bound and the plane count bound of Theorem 1 [thm:bulk] weaken as the rate
decreases and the constants increase; the count bound passes to a smaller lower threshold and a
larger upper threshold when the two new counts are measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D

/-- The scale `M / height` of (2.3) [bulk:scale] is nonnegative for `M ≥ 0`. -/
private theorem planeMono_scale_nonneg {M : ℝ} (hM : 0 ≤ M) (v : ℝ) : 0 ≤ scale M v :=
  div_nonneg hM (add_nonneg zero_le_one (le_max_right _ _))

/-- The decay factor of (2.7) [bulk:variation] increases when the rate decreases and the inner
constant increases. -/
private theorem planeMono_decay_le {K d c c' C₀ C₀' : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hc' : 0 ≤ c') (hc : c' ≤ c) (hC₀ : C₀ ≤ C₀') :
    Real.exp (-c * d / Real.exp (C₀ * K)) ≤ Real.exp (-c' * d / Real.exp (C₀' * K)) := by
  rw [Real.exp_le_exp, neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div₀ (mul_nonneg (hc'.trans hc) hd) (mul_le_mul_of_nonneg_right hc hd)
    (Real.exp_pos _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC₀ hK))

/-- A bound `C t` with `t ≥ 0`, read in `[0, ∞]`, increases with `C` and with `t`, whatever the
sign of `C`. -/
private theorem planeMono_ofReal_mul_le {C C' t t' : ℝ} (hC : C ≤ C') (ht0 : 0 ≤ t)
    (ht : t ≤ t') : ENNReal.ofReal (C * t) ≤ ENNReal.ofReal (C' * t') := by
  rcases le_total 0 C with h | h
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul hC ht ht0 (h.trans hC))
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h ht0)]
    exact zero_le

/-- `planeVariationBound` weakens as `c` decreases and `C`, `C₀` increase. -/
theorem planeVariationBound_mono {M c C C₀ c' C' C₀' : ℝ}
    {μ : (Plane → ℝ) → Plane → Plane → ComplexMeasure ℝ} {J : Set ℝ} {x y : Plane}
    (h : planeVariationBound M c C C₀ μ J x y) (hM : 0 ≤ M) (hc' : 0 ≤ c') (hc : c' ≤ c)
    (hC : C ≤ C') (hC₀ : C₀ ≤ C₀') : planeVariationBound M c' C' C₀' μ J x y := by
  obtain ⟨hD, hV, hDV, hle⟩ := h
  refine ⟨hD, hV, hDV, hle.trans ?_⟩
  have hd : (0 : ℝ) ≤ planeDist x y := Nat.cast_nonneg _
  set f : ℝ → ℝ := fun v =>
    Real.exp (-c * (planeDist x y : ℝ) / Real.exp (C₀ * scale M v)) with hf
  set f' : ℝ → ℝ := fun v =>
    Real.exp (-c' * (planeDist x y : ℝ) / Real.exp (C₀' * scale M v)) with hf'
  have hff' : ∀ v, f v ≤ f' v := fun v =>
    planeMono_decay_le (planeMono_scale_nonneg hM v) hd hc' hc hC₀
  -- `f` is bounded below, so `f'` is at most a constant multiple of `f`
  set m : ℝ := Real.exp (-c * (planeDist x y : ℝ) / Real.exp (min C₀ 0 * M)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hmf : ∀ v, m ≤ f v := by
    intro v
    have hK0 := planeMono_scale_nonneg hM v
    have hKM : scale M v ≤ M := div_le_self hM (le_add_of_nonneg_right (le_max_right _ _))
    have h1 : min C₀ 0 * M ≤ C₀ * scale M v :=
      (mul_le_mul_of_nonpos_left hKM (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hK0)
    have hcd : 0 ≤ c * (planeDist x y : ℝ) := mul_nonneg (hc'.trans hc) hd
    rw [hm, hf]
    dsimp only
    rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hcd (Real.exp_pos _) (Real.exp_le_exp.2 h1)
  have hf'f : ∀ v, f' v ≤ m⁻¹ * f v := by
    intro v
    have h1 : f' v ≤ 1 := by
      refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le)
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg hc' hd)
    refine h1.trans ?_
    rw [← inv_mul_cancel₀ hm0.ne']
    exact mul_le_mul_of_nonneg_left (hmf v) (inv_nonneg.2 hm0.le)
  have hsc : Measurable fun v : ℝ => scale M v := by
    unfold scale height
    fun_prop
  have hf'm : Measurable f' := by rw [hf']; fun_prop
  have hf0 : ∀ v, 0 ≤ f v := fun v => (Real.exp_pos _).le
  have hf'0 : ∀ v, 0 ≤ f' v := fun v => (Real.exp_pos _).le
  -- the integral over `J` increases, whether or not `f` is integrable there
  have hI : (∫ v in J, f v) ≤ ∫ v in J, f' v := by
    by_cases hi : IntegrableOn f J
    · have hi' : IntegrableOn f' J := by
        refine Integrable.mono' (hi.const_mul m⁻¹) hf'm.aestronglyMeasurable
          (ae_of_all _ fun v => ?_)
        rw [Real.norm_of_nonneg (hf'0 v)]
        exact hf'f v
      exact integral_mono hi hi' hff'
    · rw [integral_undef (show ¬Integrable f (volume.restrict J) from hi)]
      exact integral_nonneg hf'0
  rw [mul_assoc, mul_assoc]
  exact planeMono_ofReal_mul_le hC (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg hf0))
    (mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _))

/-- A unit vector passing the half-mass test of (2.2) [eq:radius] at a radius passes it at every
larger radius. -/
private theorem planeMono_halfMassWithin {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {r r' : ℝ}
    (hr : r ≤ r') (h : planeHalfMassWithin ψ r) : planeHalfMassWithin ψ r' := by
  have hsum : Summable fun y => ‖ψ y‖ ^ 2 := by
    by_contra hns
    have h1 := hψ.2
    rw [tsum_eq_zero_of_not_summable hns] at h1
    exact zero_ne_one h1
  have hball : ∀ (s : ℝ) (z : Plane),
      Summable fun y => if (planeDist y z : ℝ) ≤ s then ‖ψ y‖ ^ 2 else 0 := by
    intro s z
    refine Summable.of_nonneg_of_le (fun y => ?_) (fun y => ?_) hsum
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  obtain ⟨z, hz⟩ := h
  refine ⟨z, hz.trans (Summable.tsum_le_tsum (fun y => ?_) (hball r z) (hball r' z))⟩
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hr) h2
  · positivity
  · exact le_rfl

/-- The anchored count over `W` increases with the test, the test being compared on unit
vectors. -/
private theorem planeMono_anchoredCount_le {M : ℝ} {W : Set ℝ}
    {test test' : ℝ → (Plane → ℂ) → Prop}
    (h : ∀ e ψ, IsUnitVec ψ → test e ψ → test' e ψ) (ω : Plane → ℝ) :
    anchoredCount M W test ω ≤ anchoredCount M W test' ω := by
  refine ENat.toENNReal_le.2 (Set.encard_le_encard fun e he => ?_)
  obtain ⟨heW, ψ, hev, hunit, hanch, ht⟩ := he
  exact ⟨heW, ψ, hev, hunit, hanch, h e ψ hunit ht⟩

/-- `planeCountBound` at a smaller `cLow` and a larger `cHigh`, given measurability of the
two new counts. -/
theorem planeCountBound_mono_thresholds {M a E cLow cHigh c C cLow' cHigh' : ℝ}
    (h : planeCountBound M a E cLow cHigh c C) (hM : 0 ≤ M) (hl : cLow' ≤ cLow)
    (hh : cHigh ≤ cHigh')
    (hs : AEMeasurable (anchoredCount M (energyWindow M a E)
      fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow' * scale M e))) planeLaw)
    (hb : AEMeasurable (anchoredCount M (energyWindow M a E)
      fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh' * scale M e))) planeLaw) :
    planeCountBound M a E cLow' cHigh' c C := by
  obtain ⟨hn, -, -, hlo, hup, hsmall, hlarge⟩ := h
  have hrad : ∀ {s t : ℝ}, s ≤ t → ∀ e, Real.exp (s * scale M e) ≤ Real.exp (t * scale M e) :=
    fun hst e => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hst (planeMono_scale_nonneg hM e))
  refine ⟨hn, hs, hb, hlo, hup,
    (lintegral_mono fun ω => planeMono_anchoredCount_le (fun e ψ hψ ht => ?_) ω).trans hsmall,
    (lintegral_mono fun ω => planeMono_anchoredCount_le (fun e ψ hψ ht => ?_) ω).trans hlarge⟩
  · exact planeMono_halfMassWithin hψ (hrad hl e) ht
  · exact fun hw => ht (planeMono_halfMassWithin hψ (hrad hh e) hw)

/-- `planeCountBound` weakens as `c` decreases and `C` increases. -/
theorem planeCountBound_mono_constants {M a E cLow cHigh c C c' C' : ℝ}
    (h : planeCountBound M a E cLow cHigh c C) (hM : 0 ≤ M) (hc : c' ≤ c) (hC : C ≤ C') :
    planeCountBound M a E cLow cHigh c' C' := by
  obtain ⟨hn, hs, hb, hlo, hup, hsmall, hlarge⟩ := h
  have hK := planeMono_scale_nonneg hM E
  have hcK : c' * scale M E ≤ c * scale M E := mul_le_mul_of_nonneg_right hc hK
  refine ⟨hn, hs, hb, ?_, ?_, ?_, ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlo
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hM
  · refine hup.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact planeMono_ofReal_mul_le hC (div_nonneg (sq_nonneg _) hM) le_rfl
  · refine hsmall.trans (mul_le_mul' ?_ le_rfl)
    refine planeMono_ofReal_mul_le hC (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    rw [neg_mul, neg_mul]
    exact neg_le_neg hcK
  · refine hlarge.trans (mul_le_mul' ?_ le_rfl)
    exact planeMono_ofReal_mul_le hC (Real.exp_pos _).le
      (Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 hcK)))

/-! ### Instances -/

/- Every hypothesis of `planeVariationBound_mono` at one point: a unit mass at energy `0` for
every pair of sites, `M = 4`, `J = [-1, 1]`, neighbouring sites, `(c, C, C₀) = (1/2, 1, 1)`
weakened to `(1/4, 2, 2)`. -/
example : planeVariationBound 4 (1 / 4) 2 2
    (fun _ _ _ => VectorMeasure.dirac (0 : ℝ) (1 : ℂ)) (Set.Icc (-1) 1) (0, 0) (1, 0) := by
  have h : planeVariationBound 4 (1 / 2) 1 1
      (fun _ _ _ => VectorMeasure.dirac (0 : ℝ) (1 : ℂ)) (Set.Icc (-1) 1) (0, 0) (1, 0) := by
    have : IsProbabilityMeasure planeLaw := by
      unfold planeLaw
      infer_instance
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hr : (VectorMeasure.dirac (0 : ℝ) (1 : ℂ)).restrict (Set.Icc (-1) 1) =
        VectorMeasure.dirac (0 : ℝ) (1 : ℂ) := by
      refine VectorMeasure.ext fun s hs => ?_
      rw [VectorMeasure.restrict_apply _ measurableSet_Icc hs]
      by_cases hs0 : (0 : ℝ) ∈ s
      · rw [VectorMeasure.dirac_apply_of_mem (hs.inter measurableSet_Icc) ⟨hs0, h0⟩,
          VectorMeasure.dirac_apply_of_mem hs hs0]
      · rw [VectorMeasure.dirac_apply_of_notMem
            (show (0 : ℝ) ∉ s ∩ Set.Icc (-1) 1 from fun hm => hs0 hm.1),
          VectorMeasure.dirac_apply_of_notMem hs0]
    have hD : ∀ t : ℝ, evolutionEntry (fun _ _ => VectorMeasure.dirac (0 : ℝ) (1 : ℂ))
        (Set.Icc (-1) 1) (0, 0) (1, 0) t = 1 := by
      intro t
      simp only [evolutionEntry, hr, VectorMeasure.integral_dirac]
      simp
    have hV : (VectorMeasure.dirac (0 : ℝ) (1 : ℂ)).variation (Set.Icc (-1) 1) = 1 := by
      simp [h0]
    simp only [planeVariationBound, hD, hV, iSup_const, lintegral_const, measure_univ, mul_one]
    refine ⟨aemeasurable_const, aemeasurable_const, le_rfl, ?_⟩
    rw [ENNReal.one_le_ofReal]
    have hd : planeDist (0, 0) (1, 0) = 1 := by decide
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hlow : ∀ v : ℝ, (1 / 2 : ℝ) ≤
        Real.exp (-(1 / 2) * ((planeDist (0, 0) (1, 0) : ℕ) : ℝ) / Real.exp (1 * scale 4 v)) := by
      intro v
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) :=
        le_trans (by norm_num) (Real.add_one_le_exp _)
      refine h1.trans (Real.exp_le_exp.2 ?_)
      rw [hd, Nat.cast_one, mul_one, neg_div, neg_le_neg_iff, one_mul]
      exact div_le_self (by norm_num)
        (Real.one_le_exp (planeMono_scale_nonneg (by norm_num) _))
    have hsc : Measurable fun v : ℝ => scale 4 v := by
      unfold scale height
      fun_prop
    have hint : IntegrableOn (fun v => Real.exp
        (-(1 / 2) * ((planeDist (0, 0) (1, 0) : ℕ) : ℝ) / Real.exp (1 * scale 4 v)))
        (Set.Icc (-1) 1) := by
      have hm : Measurable fun v : ℝ => Real.exp
          (-(1 / 2) * ((planeDist (0, 0) (1, 0) : ℕ) : ℝ) / Real.exp (1 * scale 4 v)) := by
        fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le
    have hI := integral_mono (integrable_const (1 / 2 : ℝ)) hint hlow
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hI
    rw [one_mul, h4]
    linarith
  exact planeVariationBound_mono h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/- `planeVariationBound_mono` with equal old and new constants. -/
example {M c C C₀ : ℝ} {μ : (Plane → ℝ) → Plane → Plane → ComplexMeasure ℝ} {J : Set ℝ}
    {x y : Plane} (h : planeVariationBound M c C C₀ μ J x y) (hM : 0 ≤ M) (hc : 0 ≤ c) :
    planeVariationBound M c C C₀ μ J x y :=
  planeVariationBound_mono h hM hc le_rfl le_rfl le_rfl

/- `planeCountBound_mono_thresholds` with equal old and new thresholds. -/
example {M a E cLow cHigh c C : ℝ} (h : planeCountBound M a E cLow cHigh c C) (hM : 0 ≤ M) :
    planeCountBound M a E cLow cHigh c C := by
  obtain ⟨-, hs, hb, -⟩ := id h
  exact planeCountBound_mono_thresholds h hM le_rfl le_rfl hs hb

/- `planeCountBound_mono_thresholds` at `M = 4`, window `a = 1` at `E = 0`, with thresholds
`(1, 2)` moved to `(1/2, 3)`. -/
example (h : planeCountBound 4 1 0 1 2 0 3)
    (hs : AEMeasurable (anchoredCount 4 (energyWindow 4 1 0)
      fun e ψ => planeHalfMassWithin ψ (Real.exp (1 / 2 * scale 4 e))) planeLaw)
    (hb : AEMeasurable (anchoredCount 4 (energyWindow 4 1 0)
      fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (3 * scale 4 e))) planeLaw) :
    planeCountBound 4 1 0 (1 / 2) 3 0 3 :=
  planeCountBound_mono_thresholds h (by norm_num) (by norm_num) (by norm_num) hs hb

/- `planeCountBound_mono_constants` with equal old and new constants. -/
example {M a E cLow cHigh c C : ℝ} (h : planeCountBound M a E cLow cHigh c C) (hM : 0 ≤ M) :
    planeCountBound M a E cLow cHigh c C :=
  planeCountBound_mono_constants h hM le_rfl le_rfl

/- `planeCountBound_mono_constants` at `c' = c / 2`, `C' = 2 * C`, for `c, C ≥ 0`. -/
example {M a E cLow cHigh c C : ℝ} (h : planeCountBound M a E cLow cHigh c C) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hC : 0 ≤ C) : planeCountBound M a E cLow cHigh (c / 2) (2 * C) :=
  planeCountBound_mono_constants h hM (by linarith) (by linarith)

/- `planeCountBound_mono_constants` at `M = 4`, window `a = 1` at `E = 0`, with `(c, C) = (0, 3)`
weakened to `(-1, 6)`. -/
example (h : planeCountBound 4 1 0 1 2 0 3) : planeCountBound 4 1 0 1 2 (-1) 6 :=
  planeCountBound_mono_constants h (by norm_num) (by norm_num) (by norm_num)

end Anderson2D

#print axioms Anderson2D.planeVariationBound_mono
#print axioms Anderson2D.planeCountBound_mono_thresholds
#print axioms Anderson2D.planeCountBound_mono_constants
