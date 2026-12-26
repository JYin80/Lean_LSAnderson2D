module

public import AndersonEdge.Pins.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averages of multiaffine functions

The scalar inequalities (48.1) [eq:P59], (48.2) [eq:P60] for complex multiaffine functions of real
pins, §48.1 [sub:fractional-1].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Pins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Multiaffine functions -/

omit [Fintype ι] in
/-- A multiaffine function is affine along each coordinate line, §48.1 [sub:fractional-1]. -/
private lemma multiAffine_line {Q : (ι → ℂ) → ℂ} (hQ : MultiAffine Q) (v : ι → ℂ) (i : ι) (s : ℂ) :
    Q (Function.update v i s) =
      Q (Function.update v i 0) + (Q (Function.update v i 1) - Q (Function.update v i 0)) * s := by
  rw [hQ v i s]; ring

omit [Fintype ι] in
/-- An update outside `S` commutes with taking the coordinates in `S` from another vector. -/
private lemma pins_update_outside {S : Finset ι} {i : ι} (hi : i ∉ S) (f g : ι → ℂ) (c : ℂ) :
    S.piecewise f (Function.update g i c) = Function.update (S.piecewise f g) i c :=
  (Finset.update_piecewise_of_notMem S f g hi c).symm

omit [Fintype ι] in
/-- Continuity of a multiaffine function in the coordinates of `S`. -/
private lemma multiAffine_continuousOn_coords {Q : (ι → ℂ) → ℂ} (hQ : MultiAffine Q)
    (S : Finset ι) : ∀ u : ι → ℂ, Continuous fun v => Q (S.piecewise v u) := by
  induction S using Finset.induction with
  | empty =>
    intro u
    simp only [Finset.piecewise_empty]
    exact continuous_const
  | insert i S hi ih =>
    intro u
    have h : (fun v => Q ((insert i S).piecewise v u)) = fun v =>
        (1 - v i) * Q (S.piecewise v (Function.update u i 0)) +
          v i * Q (S.piecewise v (Function.update u i 1)) := by
      funext v
      rw [Finset.piecewise_insert, hQ (S.piecewise v u) i (v i), pins_update_outside hi,
        pins_update_outside hi]
    rw [h]
    exact ((continuous_const.sub (continuous_apply i)).mul (ih _)).add
      ((continuous_apply i).mul (ih _))

omit [Fintype ι] in
/-- A multiaffine function is continuous. -/
private lemma multiAffine_continuous [Finite ι] {Q : (ι → ℂ) → ℂ} (hQ : MultiAffine Q) :
    Continuous Q := by
  have := Fintype.ofFinite ι
  have h := multiAffine_continuousOn_coords hQ Finset.univ fun _ => 0
  simpa only [Finset.piecewise_univ] using h

omit [Fintype ι] in
/-- Freezing the coordinates in `S` keeps multiaffinity. -/
private lemma multiAffine_freeze {Q : (ι → ℂ) → ℂ} (hQ : MultiAffine Q) (S : Finset ι)
    (z : ι → ℂ) : MultiAffine fun v => Q (S.piecewise z v) := by
  intro v i s
  by_cases hi : i ∈ S
  · have h : ∀ c : ℂ, S.piecewise z (Function.update v i c) = S.piecewise z v := by
      intro c
      funext j
      by_cases hj : j ∈ S
      · simp [hj]
      · have hji : j ≠ i := fun e => hj (e ▸ hi)
        simp [hj, hji]
    simp only [h]; ring
  · simp only [pins_update_outside hi]
    exact hQ _ i s

omit [Fintype ι] [DecidableEq ι] in
/-- The real pins depend continuously on the pins. -/
private lemma pins_continuous_pinC : Continuous (pinC : (ι → ℝ) → ι → ℂ) :=
  continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

omit [Fintype ι] in
/-- The damped pins depend continuously on the pins. -/
private lemma pins_continuous_damp (c : ℝ) (S : Finset ι) :
    Continuous fun t : ι → ℝ => dampAt t c S :=
  continuous_pi fun j =>
    (Complex.continuous_ofReal.comp (continuous_apply j)).sub continuous_const

omit [Fintype ι] in
/-- Change of one real pin. -/
private lemma pins_pinC_update (t : ι → ℝ) (i : ι) (τ : ℝ) :
    pinC (Function.update t i τ) = Function.update (pinC t) i (τ : ℂ) := by
  funext j
  by_cases h : j = i
  · subst h; simp [pinC]
  · simp [pinC, h]

omit [Fintype ι] in
/-- No damping. -/
private lemma pins_damp_empty (t : ι → ℝ) (c : ℝ) : dampAt t c ∅ = pinC t := by
  funext j; simp [dampAt, pinC]

/-- Damping of every pin. -/
private lemma pins_damp_univ (t : ι → ℝ) (c : ℝ) :
    dampAt t c Finset.univ = fun j => (t j : ℂ) - (c : ℂ) * Complex.I := by
  funext j; simp [dampAt]

omit [Fintype ι] in
/-- Change of one undamped pin. -/
private lemma pins_damp_update (t : ι → ℝ) (c : ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) (τ : ℝ) :
    dampAt (Function.update t i τ) c S = Function.update (dampAt t c S) i (τ : ℂ) := by
  funext j
  by_cases h : j = i
  · subst h; simp [dampAt, hi]
  · simp [dampAt, h]

omit [Fintype ι] in
/-- Change of one pin which is then damped. -/
private lemma pins_damp_insert (t : ι → ℝ) (c : ℝ) {S : Finset ι} {i : ι} (τ : ℝ) :
    dampAt (Function.update t i τ) c (insert i S) =
      Function.update (dampAt t c S) i ((τ : ℂ) - (c : ℂ) * Complex.I) := by
  funext j
  by_cases h : j = i
  · subst h; simp [dampAt]
  · simp [dampAt, h]

/-! ### The laws of the pins -/

/-- The uniform law on a nondegenerate interval is a probability measure. -/
private lemma pins_prob {a b : ℝ} (h : a < b) : IsProbabilityMeasure (pinLaw a b) := by
  constructor
  rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top]

omit [Fintype ι] [DecidableEq ι] in
/-- The intervals of a box of pins are nondegenerate. -/
private lemma pins_box_lt {w : ℝ} {a b : ι → ℝ} (h : PinBox w a b) (j : ι) : a j < b j := by
  have h1 := (h.left j).2
  have h2 := (h.right j).1
  have h3 := h.pos
  linarith

/-- The lower integral for the uniform law. -/
private lemma pins_lintegral_pinLaw (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂pinLaw a b = (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ t in Set.Icc a b, f t := by
  rw [pinLaw, lintegral_smul_measure, smul_eq_mul]

/-- Resampling one coordinate keeps a product of probability measures. -/
private lemma pins_mp_update (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2 := measurable_update'
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi S =
      (Set.univ.pi (Function.update S i Set.univ)) ×ˢ S i := by
    ext ⟨t, τ⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS), hpre, Measure.prod_prod, Measure.pi_pi]
  have h1 : ∀ j, μ j (Function.update S i Set.univ j) =
      Function.update (fun j => μ j (S j)) i 1 j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [h1, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul]
  rw [mul_comm, Finset.sdiff_singleton_eq_erase,
    Finset.mul_prod_erase _ (fun j => μ j (S j)) (Finset.mem_univ i)]

/-- Fubini in one coordinate, for the lower integral. -/
private lemma pins_lintegral_update (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : ι)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂Measure.pi μ = ∫⁻ t, ∫⁻ τ : ℝ, F (Function.update t i τ) ∂μ i ∂Measure.pi μ := by
  have h := pins_mp_update μ i
  conv_lhs => rw [← h.map_eq]
  rw [lintegral_map hF h.measurable]
  exact lintegral_prod (fun p => F (Function.update p.1 i p.2))
    (hF.comp h.measurable).aemeasurable

/-! ### Integrals of the singular factors on an interval -/

/-- The singular power is integrable on every interval. -/
private lemma pins_intble_abs_rpow {s : ℝ} (hs : s < 1) (c d : ℝ) :
    IntervalIntegrable (fun u : ℝ => |u| ^ (-s)) volume c d := by
  have h0 : ∀ K : ℝ, 0 ≤ K → IntervalIntegrable (fun u : ℝ => |u| ^ (-s)) volume 0 K := by
    intro K hK
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := K)
      (by linarith : (-1 : ℝ) < -s)).congr fun u hu => ?_
    rw [Set.uIoc_of_le hK] at hu
    simp only [abs_of_pos hu.1]
  have h1 : ∀ K : ℝ, IntervalIntegrable (fun u : ℝ => |u| ^ (-s)) volume 0 K := by
    intro K
    rcases le_total 0 K with hK | hK
    · exact h0 K hK
    · have h := (IntervalIntegrable.iff_comp_neg (f := fun u : ℝ => |u| ^ (-s))
        (a := 0) (b := -K)).1 (h0 (-K) (neg_nonneg.2 hK))
      simpa only [abs_neg, neg_neg, neg_zero] using h
  exact (h1 c).symm.trans (h1 d)

/-- The singular power, shifted. -/
private lemma pins_intble_rpow {s : ℝ} (hs : s < 1) (x c d : ℝ) :
    IntervalIntegrable (fun τ : ℝ => |τ - x| ^ (-s)) volume c d := by
  have h := (pins_intble_abs_rpow hs (c - x) (d - x)).comp_sub_right x
  simpa only [sub_add_cancel] using h

/-- The integral of the singular power over an interval centred at the singularity. -/
private lemma pins_int_rpow {s ρ : ℝ} (hs : s < 1) (hρ : 0 ≤ ρ) (x : ℝ) :
    ∫ τ in (x - ρ)..(x + ρ), |τ - x| ^ (-s) = 2 * (ρ ^ (1 - s) / (1 - s)) := by
  have h0 : ∫ u in (0 : ℝ)..ρ, |u| ^ (-s) = ρ ^ (1 - s) / (1 - s) := by
    have h1 : ∫ u in (0 : ℝ)..ρ, |u| ^ (-s) = ∫ u in (0 : ℝ)..ρ, u ^ (-s) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hρ] at hu
      simp only [abs_of_nonneg hu.1]
    have h2 : -s + 1 = 1 - s := by ring
    rw [h1, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -s)), h2,
      Real.zero_rpow (by linarith : 1 - s ≠ 0), sub_zero]
  have h3 : ∫ u in (-ρ)..0, |u| ^ (-s) = ∫ u in (0 : ℝ)..ρ, |u| ^ (-s) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := ρ) fun u : ℝ => |u| ^ (-s)
    simp only [abs_neg, neg_zero] at h
    exact h.symm
  have h4 : x - ρ - x = -ρ := by ring
  have h5 : x + ρ - x = ρ := by ring
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => |u| ^ (-s)) x, h4, h5,
    ← intervalIntegral.integral_add_adjacent_intervals (pins_intble_abs_rpow hs (-ρ) 0)
      (pins_intble_abs_rpow hs 0 ρ), h3, h0]
  ring

/-- Comparison of an interval with the interval of the same length centred at the singularity of
a function which decreases with the distance. -/
private lemma pins_centred {φ : ℝ → ℝ} {a b x ρ c : ℝ} (hab : a ≤ b) (hρ : 0 ≤ ρ)
    (h1 : IntervalIntegrable (fun τ => φ |τ - x|) volume a b)
    (h2 : IntervalIntegrable (fun τ => φ |τ - x|) volume (x - ρ) (x + ρ))
    (hin : ∀ u, 0 < u → u < ρ → c ≤ φ u) (hout : ∀ u, ρ ≤ u → φ u ≤ c) :
    ∫ τ in a..b, φ |τ - x| ≤
      c * (b - a) + ∫ τ in (x - ρ)..(x + ρ), (φ |τ - x| - c) := by
  have hle : x - ρ ≤ x + ρ := by linarith
  set k : ℝ → ℝ := (Set.Ioo (x - ρ) (x + ρ)).indicator fun τ => φ |τ - x| - c with hk
  have h2' : IntervalIntegrable (fun τ => φ |τ - x| - c) volume (x - ρ) (x + ρ) :=
    h2.sub intervalIntegrable_const
  have h1' : IntervalIntegrable (fun τ => φ |τ - x| - c) volume a b :=
    h1.sub intervalIntegrable_const
  have hkint : Integrable k volume := by
    rw [hk, integrable_indicator_iff measurableSet_Ioo, ← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact h2'.1
  have hkeq : ∫ τ, k τ = ∫ τ in (x - ρ)..(x + ρ), (φ |τ - x| - c) := by
    rw [hk, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo]
  have hmem : ∀ τ, τ ∈ Set.Ioo (x - ρ) (x + ρ) ↔ |τ - x| < ρ := by
    intro τ
    rw [abs_sub_lt_iff, Set.mem_Ioo]
    constructor <;> rintro ⟨e1, e2⟩ <;> constructor <;> linarith
  have hne : ∀ᵐ τ : ℝ, τ ≠ x := Measure.ae_ne volume x
  have hk0 : 0 ≤ᵐ[volume] k := by
    filter_upwards [hne] with τ hτ
    refine Set.indicator_apply_nonneg fun h => ?_
    exact sub_nonneg.2 (hin _ (abs_pos.2 (sub_ne_zero.2 hτ)) ((hmem τ).1 h))
  have hφk : ∀ᵐ τ : ℝ, φ |τ - x| - c ≤ k τ := by
    refine Filter.Eventually.of_forall fun τ => ?_
    by_cases h : τ ∈ Set.Ioo (x - ρ) (x + ρ)
    · rw [hk, Set.indicator_of_mem h]
    · rw [hk, Set.indicator_of_notMem h]
      exact sub_nonpos.2 (hout _ (not_lt.1 fun h' => h ((hmem τ).2 h')))
  have hmain : ∫ τ in a..b, (φ |τ - x| - c) ≤ ∫ τ, k τ := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_mono_ae h1'.1 hkint.integrableOn hφk).trans
      (setIntegral_le_integral hkint hk0)
  rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, hkeq] at hmain
  linarith

/-- The singular power on an interval is at most its integral over the centred interval. -/
private lemma pins_int_rpow_le {s a b x : ℝ} (hs : 0 < s) (hs1 : s < 1) (hab : a < b) :
    ∫ τ in a..b, |τ - x| ^ (-s) ≤ 2 * (((b - a) / 2) ^ (1 - s) / (1 - s)) := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = (b - a) / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have h := pins_centred (φ := fun u : ℝ => u ^ (-s)) (x := x) (ρ := ρ) (c := ρ ^ (-s))
    hab.le hρ.le (pins_intble_rpow hs1 x a b) (pins_intble_rpow hs1 x _ _)
    (fun u hu huρ => Real.rpow_le_rpow_of_nonpos hu huρ.le (neg_nonpos.2 hs.le))
    (fun u hu => Real.rpow_le_rpow_of_nonpos hρ hu (neg_nonpos.2 hs.le))
  rw [intervalIntegral.integral_sub (pins_intble_rpow hs1 x _ _) intervalIntegrable_const,
    pins_int_rpow hs1 hρ.le, intervalIntegral.integral_const, smul_eq_mul] at h
  have h2 : x + ρ - (x - ρ) = b - a := by rw [hρdef]; ring
  rw [← hρdef]
  rw [h2] at h
  linarith

/-! ### One variable -/

/-- The size of an affine function of one real pin, §48.1 [sub:fractional-1]: either it is bounded
below by a multiple of the distance to one real point, or it has no small values on the interval. -/
private lemma pins_affine_lower {w a b : ℝ} (hw : 0 < w) (ha : -(2 * w) ≤ a) (hb : b ≤ 2 * w)
    (α β : ℂ) :
    (∃ x : ℝ, β ≠ 0 ∧ ∀ τ : ℝ, max ‖α‖ (‖β‖ * w) / (4 * w) * |τ - x| ≤ ‖α + β * τ‖) ∨
      ∀ τ ∈ Set.Icc a b, max ‖α‖ (‖β‖ * w) / 2 ≤ ‖α + β * τ‖ := by
  rcases le_or_gt (max ‖α‖ (‖β‖ * w)) (4 * (‖β‖ * w)) with h | h
  · rcases eq_or_ne β 0 with hβ | hβ
    · right
      intro τ _
      have h0 : max ‖α‖ (‖β‖ * w) ≤ 0 := by simpa [hβ] using h
      exact (div_nonpos_of_nonpos_of_nonneg h0 zero_le_two).trans (norm_nonneg _)
    · left
      refine ⟨(-α / β).re, hβ, fun τ => ?_⟩
      have h1 : α + β * τ = β * ((τ : ℂ) - -α / β) := by
        field_simp
        ring
      have h2 : |τ - (-α / β).re| ≤ ‖(τ : ℂ) - -α / β‖ := by
        have := Complex.abs_re_le_norm ((τ : ℂ) - -α / β)
        rwa [Complex.sub_re, Complex.ofReal_re] at this
      have h3 : max ‖α‖ (‖β‖ * w) / (4 * w) ≤ ‖β‖ := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [h1, norm_mul]
      exact mul_le_mul h3 h2 (abs_nonneg _) (norm_nonneg _)
  · right
    intro τ hτ
    have hτ' : |τ| ≤ 2 * w :=
      abs_le.2 ⟨ha.trans hτ.1, hτ.2.trans hb⟩
    have hβ0 : 0 ≤ ‖β‖ * w := mul_nonneg (norm_nonneg β) hw.le
    have hM : max ‖α‖ (‖β‖ * w) = ‖α‖ := by
      refine max_eq_left (le_of_not_gt fun h' => ?_)
      rw [max_eq_right h'.le] at h
      linarith
    have h1 : ‖α‖ - ‖β‖ * |τ| ≤ ‖α + β * τ‖ := by
      have := norm_sub_norm_le α (-(β * τ))
      rwa [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    have h2 : ‖β‖ * |τ| ≤ ‖β‖ * (2 * w) := mul_le_mul_of_nonneg_left hτ' (norm_nonneg β)
    rw [hM] at h ⊢
    linarith

/-- The value of an affine function at a complex point of modulus at most `R`. -/
private lemma pins_affine_upper {w R : ℝ} (hw : 0 < w) (α β ζ : ℂ) (hζ : ‖ζ‖ ≤ R) :
    ‖α + β * ζ‖ ≤ max ‖α‖ (‖β‖ * w) * (1 + R / w) := by
  have hR : 0 ≤ R := (norm_nonneg ζ).trans hζ
  have h1 : ‖β‖ ≤ max ‖α‖ (‖β‖ * w) / w := by
    rw [le_div_iff₀ hw]; exact le_max_right _ _
  have h2 : max ‖α‖ (‖β‖ * w) * (1 + R / w) =
      max ‖α‖ (‖β‖ * w) + max ‖α‖ (‖β‖ * w) / w * R := by ring
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add (le_max_left _ _) ?_)
  rw [norm_mul]
  exact mul_le_mul h1 hζ (norm_nonneg _) (div_nonneg (le_max_of_le_left (norm_nonneg _)) hw.le)

/-- A nonzero value forces a positive size. -/
private lemma pins_affine_pos {w : ℝ} (hw : 0 < w) (α β ζ : ℂ) (h : α + β * ζ ≠ 0) :
    0 < max ‖α‖ (‖β‖ * w) := by
  refine lt_of_not_ge fun hM => h ?_
  have h1 : α = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans hM)
  have h2 : ‖β‖ * w ≤ 0 := (le_max_right _ _).trans hM
  have h3 : β = 0 :=
    norm_le_zero_iff.1 (le_of_not_gt fun h4 => (mul_pos h4 hw).not_ge h2)
  simp [h1, h3]

/-- The inverse moment in one variable, against `M^{-s}`, where `M` is the size of the affine
function. -/
private lemma pins_inv_core {w s a b : ℝ} (hw : 0 < w) (ha : -(2 * w) ≤ a ∧ a ≤ -(w / 2))
    (hb : w / 2 ≤ b ∧ b ≤ 2 * w) (hs : 0 < s) (hs1 : s < 1) (α β : ℂ)
    (hM : 0 < max ‖α‖ (‖β‖ * w)) :
    ∫⁻ τ : ℝ in Set.Icc a b, ENNReal.ofReal ‖α + β * τ‖ ^ (-s) ≤
      ENNReal.ofReal ((b - a) * (8 / (1 - s) * max ‖α‖ (‖β‖ * w) ^ (-s))) := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = max ‖α‖ (‖β‖ * w) := ⟨_, rfl⟩
  rw [← hMdef] at hM ⊢
  have hab : a < b := by linarith [ha.2, hb.1]
  have hL : 0 < b - a := sub_pos.2 hab
  have hwL : w ≤ b - a := by linarith [ha.2, hb.1]
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hMs : 0 ≤ M ^ (-s) := Real.rpow_nonneg hM.le _
  rcases pins_affine_lower hw ha.1 hb.2 α β with ⟨x, -, h⟩ | h
  · rw [← hMdef] at h
    obtain ⟨C, hCdef⟩ : ∃ C, C = (M / (4 * w)) ^ (-s) := ⟨_, rfl⟩
    have hM4 : 0 < M / (4 * w) := by positivity
    have hC : 0 ≤ C := by rw [hCdef]; positivity
    have hne : ∀ᵐ τ : ℝ ∂volume.restrict (Set.Icc a b), τ ≠ x :=
      ae_restrict_of_ae (Measure.ae_ne volume x)
    have hpt : ∀ᵐ τ : ℝ ∂volume.restrict (Set.Icc a b),
        ENNReal.ofReal ‖α + β * τ‖ ^ (-s) ≤ ENNReal.ofReal (C * |τ - x| ^ (-s)) := by
      filter_upwards [hne] with τ hτ
      have hd : 0 < |τ - x| := abs_pos.2 (sub_ne_zero.2 hτ)
      have hprod : 0 < M / (4 * w) * |τ - x| := mul_pos hM4 hd
      have hf : 0 < ‖α + β * τ‖ := hprod.trans_le (h τ)
      rw [ENNReal.ofReal_rpow_of_pos hf]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Real.rpow_le_rpow_of_nonpos hprod (h τ) (neg_nonpos.2 hs.le)).trans_eq ?_
      rw [Real.mul_rpow hM4.le hd.le, hCdef]
    have hint : IntegrableOn (fun τ => C * |τ - x| ^ (-s)) (Set.Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1
        ((pins_intble_rpow hs1 x a b).const_mul C)
    refine (lintegral_mono_ae hpt).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun τ => mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (pins_int_rpow_le hs hs1 hab) hC).trans ?_
    obtain ⟨L, hLdef⟩ : ∃ L, L = b - a := ⟨_, rfl⟩
    rw [← hLdef] at hL hwL ⊢
    have hC' : C = M ^ (-s) * (4 * w) ^ s := by
      rw [hCdef, Real.div_rpow hM.le (by positivity),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * w), div_inv_eq_mul]
    have hpow : 2 * (L / 2) ^ (1 - s) = L * (2 / L) ^ s := by
      rw [Real.rpow_sub (by positivity : (0 : ℝ) < L / 2), Real.rpow_one]
      have : (2 / L : ℝ) ^ s = ((L / 2) ^ s)⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      rw [this]
      ring
    have h8 : (4 * w) ^ s * (2 / L) ^ s ≤ 8 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have h9 : 4 * w * (2 / L) ≤ 8 := by
        rw [show 4 * w * (2 / L) = 8 * w / L by ring, div_le_iff₀ hL]
        linarith
      refine (Real.rpow_le_rpow (by positivity) h9 hs.le).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le).trans_eq (Real.rpow_one 8)
    calc C * (2 * ((L / 2) ^ (1 - s) / (1 - s)))
        = C * (2 * (L / 2) ^ (1 - s)) / (1 - s) := by ring
      _ = L * (M ^ (-s) * ((4 * w) ^ s * (2 / L) ^ s)) / (1 - s) := by rw [hpow, hC']; ring
      _ ≤ L * (M ^ (-s) * 8) / (1 - s) := by gcongr
      _ = L * (8 / (1 - s) * M ^ (-s)) := by ring
  · rw [← hMdef] at h
    have hM2 : 0 < M / 2 := half_pos hM
    have hpt : ∀ᵐ τ : ℝ ∂volume.restrict (Set.Icc a b),
        ENNReal.ofReal ‖α + β * τ‖ ^ (-s) ≤ ENNReal.ofReal ((M / 2) ^ (-s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hf : 0 < ‖α + β * τ‖ := hM2.trans_le (h τ hτ)
      rw [ENNReal.ofReal_rpow_of_pos hf]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hM2 (h τ hτ) (neg_nonpos.2 hs.le))
    refine (lintegral_mono_ae hpt).trans ?_
    rw [setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM2.le _), mul_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hL.le)
    have h2s : (M / 2) ^ (-s) = M ^ (-s) * 2 ^ s := by
      rw [Real.div_rpow hM.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]
    have h2 : (2 : ℝ) ^ s ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hs1.le).trans_eq (Real.rpow_one 2)
    have h8 : (2 : ℝ) ≤ 8 / (1 - s) := by
      rw [le_div_iff₀ h1s]; linarith
    rw [h2s, mul_comm (8 / (1 - s))]
    exact mul_le_mul_of_nonneg_left (h2.trans h8) hMs

/-- The first half of (48.2) [eq:P60] in one variable. -/
private lemma pins_inv_one {w R s a b : ℝ} (hw : 0 < w) (ha : -(2 * w) ≤ a ∧ a ≤ -(w / 2))
    (hb : w / 2 ≤ b ∧ b ≤ 2 * w) (hs : 0 < s) (hs1 : s < 1) (α β ζ : ℂ) (hζ : ‖ζ‖ ≤ R) :
    ∫⁻ τ : ℝ, ENNReal.ofReal ‖α + β * τ‖ ^ (-s) ∂pinLaw a b ≤
      ENNReal.ofReal (8 * (1 + R / w) / (1 - s)) * ENNReal.ofReal ‖α + β * ζ‖ ^ (-s) := by
  have hR : 0 ≤ R := (norm_nonneg ζ).trans hζ
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hRw : 1 ≤ 1 + R / w := le_add_of_nonneg_right (div_nonneg hR hw.le)
  have hK : 0 < 8 * (1 + R / w) / (1 - s) := div_pos (by linarith) h1s
  by_cases h0 : α + β * ζ = 0
  · rw [h0, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  have hM := pins_affine_pos hw α β ζ h0
  have hcore := pins_inv_core hw ha hb hs hs1 α β hM
  obtain ⟨M, hMdef⟩ : ∃ M, M = max ‖α‖ (‖β‖ * w) := ⟨_, rfl⟩
  rw [← hMdef] at hM hcore
  have hL : 0 < b - a := by linarith [ha.2, hb.1]
  have hf : 0 < ‖α + β * ζ‖ := norm_pos_iff.2 h0
  rw [pins_lintegral_pinLaw]
  refine (mul_le_mul_right hcore _).trans ?_
  rw [ENNReal.ofReal_mul hL.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top, one_mul,
    ENNReal.ofReal_rpow_of_pos hf, ← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hup : ‖α + β * ζ‖ ≤ M * (1 + R / w) := by
    rw [hMdef]; exact pins_affine_upper hw α β ζ hζ
  have h1 : M ^ (-s) * (1 + R / w) ^ (-s) ≤ ‖α + β * ζ‖ ^ (-s) := by
    rw [← Real.mul_rpow hM.le (zero_le_one.trans hRw)]
    exact Real.rpow_le_rpow_of_nonpos hf hup (neg_nonpos.2 hs.le)
  have h2 : 1 ≤ (1 + R / w) * (1 + R / w) ^ (-s) := by
    have h3 : (1 + R / w) * (1 + R / w) ^ (-s) = (1 + R / w) ^ (1 - s) := by
      rw [sub_eq_add_neg, Real.rpow_add (zero_lt_one.trans_le hRw), Real.rpow_one]
    rw [h3]
    exact Real.one_le_rpow hRw h1s.le
  have h4 : M ^ (-s) ≤ (1 + R / w) * ‖α + β * ζ‖ ^ (-s) := by
    calc M ^ (-s) = M ^ (-s) * 1 := (mul_one _).symm
      _ ≤ M ^ (-s) * ((1 + R / w) * (1 + R / w) ^ (-s)) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM.le _)
      _ = (1 + R / w) * (M ^ (-s) * (1 + R / w) ^ (-s)) := by ring
      _ ≤ (1 + R / w) * ‖α + β * ζ‖ ^ (-s) :=
        mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hRw)
  calc 8 / (1 - s) * M ^ (-s)
      ≤ 8 / (1 - s) * ((1 + R / w) * ‖α + β * ζ‖ ^ (-s)) :=
        mul_le_mul_of_nonneg_left h4 (div_nonneg (by norm_num) h1s.le)
    _ = 8 * (1 + R / w) / (1 - s) * ‖α + β * ζ‖ ^ (-s) := by ring

/-- The mass of an affine function on an interval, against its largest modulus at the ends. -/
private lemma pins_affine_mass {a b s : ℝ} (hab : a < b) (hs : 0 ≤ s) (hs1 : s ≤ 1) (α β : ℂ) :
    max ‖α + β * a‖ ‖α + β * b‖ ^ s * ((b - a) / 4) ≤ ∫ τ in a..b, ‖α + β * τ‖ ^ s := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hcont : Continuous fun τ : ℝ => ‖α + β * τ‖ ^ s :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).norm.rpow_const
      fun _ => Or.inr hs
  have hnn : ∀ τ : ℝ, 0 ≤ ‖α + β * τ‖ ^ s := fun τ => Real.rpow_nonneg (norm_nonneg _) _
  have hcomb : ∀ lam τ : ℝ, (τ : ℂ) = (1 - lam) * a + lam * b →
      α + β * τ = ((1 - lam : ℝ) : ℂ) * (α + β * a) + (lam : ℂ) * (α + β * b) := by
    intro lam τ h
    rw [h]
    push_cast
    ring
  have key : ∀ (M c d : ℝ) (ℓ : ℝ → ℝ), 0 ≤ M → a ≤ c → c ≤ d → d ≤ b → Continuous ℓ →
      (∀ τ ∈ Set.Icc c d, 0 ≤ ℓ τ ∧ ℓ τ ≤ 1 ∧ ℓ τ * M ≤ ‖α + β * τ‖) →
      (∫ τ in c..d, ℓ τ) = (b - a) / 4 →
      M ^ s * ((b - a) / 4) ≤ ∫ τ in a..b, ‖α + β * τ‖ ^ s := by
    intro M c d ℓ hM hac hcd hdb hℓ h hint
    have h1 : ∫ τ in c..d, M ^ s * ℓ τ ≤ ∫ τ in c..d, ‖α + β * τ‖ ^ s := by
      refine intervalIntegral.integral_mono_on hcd
        ((continuous_const.mul hℓ).intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        fun τ hτ => ?_
      obtain ⟨h0, h1, h2⟩ := h τ hτ
      have h3 : ℓ τ ≤ ℓ τ ^ s := by
        rcases h0.eq_or_lt with h4 | h4
        · rw [← h4]; exact Real.rpow_nonneg le_rfl s
        · exact (Real.rpow_one (ℓ τ)).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_ge h4 h1 hs1)
      calc M ^ s * ℓ τ ≤ M ^ s * ℓ τ ^ s :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hM _)
        _ = (ℓ τ * M) ^ s := by rw [Real.mul_rpow h0 hM, mul_comm]
        _ ≤ ‖α + β * τ‖ ^ s := Real.rpow_le_rpow (mul_nonneg h0 hM) h2 hs
    rw [intervalIntegral.integral_const_mul, hint] at h1
    exact h1.trans (intervalIntegral.integral_mono_interval hac hcd hdb
      (ae_of_all _ hnn) (hcont.intervalIntegrable _ _))
  have hline : ∀ e c d : ℝ, ∫ τ in c..d, (2 * τ - e) / (b - a) =
      (d ^ 2 - c ^ 2 - e * (d - c)) / (b - a) := by
    intro e c d
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((continuous_const.fun_mul continuous_id').intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rcases le_total ‖α + β * a‖ ‖α + β * b‖ with h | h
  · rw [max_eq_right h]
    refine key _ ((a + b) / 2) b (fun τ => (2 * τ - (a + b)) / (b - a)) (norm_nonneg _)
      (by linarith) (by linarith) le_rfl (by fun_prop) (fun τ hτ => ?_) ?_
    · have h0 : 0 ≤ (2 * τ - (a + b)) / (b - a) := div_nonneg (by linarith [hτ.1]) hL.le
      have h1 : (2 * τ - (a + b)) / (b - a) ≤ 1 := by
        rw [div_le_one hL]; linarith [hτ.2]
      refine ⟨h0, h1, ?_⟩
      obtain ⟨lam, hlam⟩ : ∃ lam, lam = (τ - a) / (b - a) := ⟨_, rfl⟩
      have hℓ : (2 * τ - (a + b)) / (b - a) = lam - (1 - lam) := by
        rw [hlam]; field_simp; ring
      have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith [hτ.1]) hL.le
      have hlam1 : 0 ≤ 1 - lam := by
        rw [hlam, sub_nonneg, div_le_one hL]; linarith [hτ.2]
      have hτ' : τ = (1 - lam) * a + lam * b := by
        rw [hlam]; field_simp; ring
      rw [hcomb lam τ (by exact_mod_cast hτ'), hℓ, sub_mul]
      have h3 := norm_sub_norm_le ((lam : ℂ) * (α + β * b))
        (-(((1 - lam : ℝ) : ℂ) * (α + β * a)))
      rw [norm_neg, sub_neg_eq_add, add_comm ((lam : ℂ) * (α + β * b)), norm_mul, norm_mul,
        Complex.norm_of_nonneg hlam0, Complex.norm_of_nonneg hlam1] at h3
      have h4 := mul_le_mul_of_nonneg_left h hlam1
      linarith
    · rw [hline]; field_simp; ring
  · rw [max_eq_left h]
    refine key _ a ((a + b) / 2) (fun τ => -((2 * τ - (a + b)) / (b - a))) (norm_nonneg _)
      le_rfl (by linarith) (by linarith) (by fun_prop) (fun τ hτ => ?_) ?_
    · obtain ⟨lam, hlam⟩ : ∃ lam, lam = (τ - a) / (b - a) := ⟨_, rfl⟩
      have hℓ : -((2 * τ - (a + b)) / (b - a)) = (1 - lam) - lam := by
        rw [hlam]; field_simp; ring
      have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith [hτ.1]) hL.le
      have hlamh : lam ≤ 1 / 2 := by
        rw [hlam, div_le_iff₀ hL]; linarith [hτ.2]
      have hlam1 : 0 ≤ 1 - lam := by linarith
      have hτ' : τ = (1 - lam) * a + lam * b := by
        rw [hlam]; field_simp; ring
      refine ⟨by rw [hℓ]; linarith, by rw [hℓ]; linarith, ?_⟩
      rw [hcomb lam τ (by exact_mod_cast hτ'), hℓ, sub_mul]
      have h3 := norm_sub_norm_le (((1 - lam : ℝ) : ℂ) * (α + β * a))
        (-((lam : ℂ) * (α + β * b)))
      rw [norm_neg, sub_neg_eq_add, norm_mul, norm_mul, Complex.norm_of_nonneg hlam0,
        Complex.norm_of_nonneg hlam1] at h3
      have h4 := mul_le_mul_of_nonneg_left h hlam0
      linarith
    · rw [intervalIntegral.integral_neg, hline]; field_simp; ring

/-- (48.1) [eq:P59] in one variable. -/
private lemma pins_ratio_one {w r s a b : ℝ} (hw : 0 < w) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 0 < s) (hs1 : s < 1) (ha : -(2 * w) ≤ a ∧ a ≤ -(w / 2))
    (hb : w / 2 ≤ b ∧ b ≤ 2 * w) (α β γ δ : ℂ) :
    ∫⁻ τ : ℝ, ENNReal.ofReal ((‖α + β * τ‖ / ‖γ + δ * τ‖) ^ s) ∂pinLaw a b ≤
      ENNReal.ofReal (1 + r + 48 * r ^ (1 - s) / (1 - s)) *
        ∫⁻ τ : ℝ, ENNReal.ofReal
          ((‖α + β * τ‖ / ‖γ + δ * (τ - ((w * r ^ 2 : ℝ) : ℂ) * Complex.I)‖) ^ s)
            ∂pinLaw a b := by
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have hrs : 0 ≤ r ^ (1 - s) := Real.rpow_nonneg hr.le _
  have hC : 0 ≤ 48 * r ^ (1 - s) / (1 - s) := div_nonneg (by linarith) h1s.le
  have hab : a < b := by linarith [ha.2, hb.1]
  have hwL : w ≤ b - a := by linarith [ha.2, hb.1]
  have hL4 : b - a ≤ 4 * w := by linarith [ha.1, hb.2]
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨c, hc⟩ : ∃ c, c = w * r ^ 2 := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcrw : c ≤ r * (r * w) := le_of_eq (by rw [hc]; ring)
  have hrw : 0 < r * w := mul_pos hr hw
  have hrww : r * w ≤ w := mul_le_of_le_one_left hw.le hr1
  have hcw : c ≤ w := hcrw.trans ((mul_le_of_le_one_left hrw.le hr1).trans hrww)
  rw [pins_lintegral_pinLaw, pins_lintegral_pinLaw, mul_left_comm]
  refine mul_le_mul_right ?_ _
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ≥0∞,
      F = fun τ : ℝ => ENNReal.ofReal ((‖α + β * τ‖ / ‖γ + δ * τ‖) ^ s) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun τ : ℝ => ENNReal.ofReal
      ((‖α + β * τ‖ / ‖γ + δ * (τ - (c : ℂ) * Complex.I)‖) ^ s) := ⟨_, rfl⟩
  have hFG : (∫⁻ τ : ℝ in Set.Icc a b, F τ) ≤
      ENNReal.ofReal (1 + r + 48 * r ^ (1 - s) / (1 - s)) * ∫⁻ τ : ℝ in Set.Icc a b, G τ := by
    by_cases hδ : δ = 0
    · have h : F = G := by rw [hF, hG]; funext τ; simp [hδ]
      rw [h]
      refine le_mul_of_one_le_left' ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = -γ / δ := ⟨_, rfl⟩
    have hg1 : ∀ τ : ℝ, γ + δ * τ = δ * ((τ : ℂ) - z) := by
      intro τ; rw [hz]; field_simp; ring
    have hg2 : ∀ τ : ℝ, γ + δ * (τ - (c : ℂ) * Complex.I) =
        δ * ((τ : ℂ) - z - (c : ℂ) * Complex.I) := by
      intro τ; rw [hz]; field_simp; ring
    have hcI : ‖(c : ℂ) * Complex.I‖ = c := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hc0]
    have hne : ∀ᵐ τ : ℝ, (τ : ℂ) - z - (c : ℂ) * Complex.I ≠ 0 := by
      have h : {τ : ℝ | (τ : ℂ) - z - (c : ℂ) * Complex.I = 0}.Subsingleton := by
        intro x hx y hy
        simp only [Set.mem_ofPred_eq] at hx hy
        have : (x : ℂ) = (y : ℂ) := by linear_combination hx - hy
        exact_mod_cast this
      refine (ae_iff.2 ?_)
      simp only [ne_eq, not_not]
      exact h.measure_zero volume
    obtain ⟨E, hE⟩ : ∃ E : Set ℝ, E = {τ : ℝ | ‖(τ : ℂ) - z‖ < r * w} := ⟨_, rfl⟩
    have hEm : MeasurableSet E := by
      rw [hE]
      exact (isOpen_lt (Complex.continuous_ofReal.sub continuous_const).norm
        continuous_const).measurableSet
    have hoff : (∫⁻ τ : ℝ in Set.Icc a b \ E, F τ) ≤
        ENNReal.ofReal (1 + r) * ∫⁻ τ : ℝ in Set.Icc a b, G τ := by
      refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set
        (Set.sdiff_subset (s := Set.Icc a b) (t := E))) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hne,
        ae_restrict_mem (measurableSet_Icc.diff hEm)] with τ hτ hmem
      have hfar : r * w ≤ ‖(τ : ℂ) - z‖ := by
        rw [hE] at hmem; exact not_lt.1 hmem.2
      have h1 : 0 < ‖(τ : ℂ) - z‖ := hrw.trans_le hfar
      have h2 : 0 < ‖(τ : ℂ) - z - (c : ℂ) * Complex.I‖ := norm_pos_iff.2 hτ
      have h3 : ‖(τ : ℂ) - z - (c : ℂ) * Complex.I‖ ≤ (1 + r) * ‖(τ : ℂ) - z‖ := by
        have h4 := norm_sub_le ((τ : ℂ) - z) ((c : ℂ) * Complex.I)
        rw [hcI] at h4
        have h5 : r * (r * w) ≤ r * ‖(τ : ℂ) - z‖ := mul_le_mul_of_nonneg_left hfar hr.le
        linarith
      have hδ' : 0 < ‖δ‖ := norm_pos_iff.2 hδ
      simp only [hF, hG]
      rw [hg1, hg2, norm_mul δ, norm_mul δ, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + r)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : ‖α + β * τ‖ / (‖δ‖ * ‖(τ : ℂ) - z‖) ≤
          (1 + r) * (‖α + β * τ‖ / (‖δ‖ * ‖(τ : ℂ) - z - (c : ℂ) * Complex.I‖)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hδ' h1) (mul_pos hδ' h2)]
        calc ‖α + β * τ‖ * (‖δ‖ * ‖(τ : ℂ) - z - (c : ℂ) * Complex.I‖)
            ≤ ‖α + β * τ‖ * (‖δ‖ * ((1 + r) * ‖(τ : ℂ) - z‖)) := by gcongr
          _ = (1 + r) * ‖α + β * τ‖ * (‖δ‖ * ‖(τ : ℂ) - z‖) := by ring
      refine (Real.rpow_le_rpow (by positivity) h6 hs.le).trans ?_
      rw [Real.mul_rpow (by linarith) (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + r) hs1.le).trans_eq
        (Real.rpow_one _)
    have hon : (∫⁻ τ : ℝ in Set.Icc a b ∩ E, F τ) ≤
        ENNReal.ofReal (48 * r ^ (1 - s) / (1 - s)) * ∫⁻ τ : ℝ in Set.Icc a b, G τ := by
      rcases (Set.Icc a b ∩ E).eq_empty_or_nonempty with hemp | ⟨τ₁, hτ₁, hτ₁E⟩
      · rw [hemp]; simp
      have hτ₁z : ‖(τ₁ : ℂ) - z‖ < r * w := by rw [hE] at hτ₁E; exact hτ₁E
      obtain ⟨M, hM⟩ : ∃ M, M = max ‖α + β * a‖ ‖α + β * b‖ := ⟨_, rfl⟩
      have hM0 : 0 ≤ M := by rw [hM]; exact le_max_of_le_left (norm_nonneg _)
      have hδ' : 0 < ‖δ‖ := norm_pos_iff.2 hδ
      have hupper : ∀ τ ∈ Set.Icc a b, ‖α + β * τ‖ ≤ M := by
        intro τ hτ
        obtain ⟨lam, hlam⟩ : ∃ lam, lam = (τ - a) / (b - a) := ⟨_, rfl⟩
        have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith [hτ.1]) hL.le
        have hlam1 : 0 ≤ 1 - lam := by
          rw [hlam, sub_nonneg, div_le_one hL]; linarith [hτ.2]
        have hτ' : (τ : ℂ) = (1 - lam) * a + lam * b := by
          have : τ = (1 - lam) * a + lam * b := by rw [hlam]; field_simp; ring
          exact_mod_cast this
        have h : α + β * τ =
            ((1 - lam : ℝ) : ℂ) * (α + β * a) + (lam : ℂ) * (α + β * b) := by
          rw [hτ']; push_cast; ring
        rw [h]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hlam0, Complex.norm_of_nonneg hlam1]
        have h1 : ‖α + β * a‖ ≤ M := by rw [hM]; exact le_max_left _ _
        have h2 : ‖α + β * b‖ ≤ M := by rw [hM]; exact le_max_right _ _
        have h3 := mul_le_mul_of_nonneg_left h1 hlam1
        have h4 := mul_le_mul_of_nonneg_left h2 hlam0
        linarith
      -- the left side, on the disk
      have hleft : (∫⁻ τ : ℝ in Set.Icc a b ∩ E, F τ) ≤
          ENNReal.ofReal (M ^ s * ‖δ‖ ^ (-s) * (2 * ((r * w) ^ (1 - s) / (1 - s)))) := by
        obtain ⟨x, hx⟩ : ∃ x, x = z.re := ⟨_, rfl⟩
        have hK : 0 ≤ M ^ s * ‖δ‖ ^ (-s) :=
          mul_nonneg (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hδ'.le _)
        have hsub : Set.Icc a b ∩ E ⊆ Set.Icc (x - r * w) (x + r * w) := by
          rintro τ ⟨-, hτ⟩
          rw [hE] at hτ
          have h := Complex.abs_re_le_norm ((τ : ℂ) - z)
          rw [Complex.sub_re, Complex.ofReal_re, ← hx] at h
          have h' := abs_le.1 (h.trans (le_of_lt hτ))
          exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
        have hle : x - r * w ≤ x + r * w := by linarith
        have hint : IntegrableOn (fun τ => M ^ s * ‖δ‖ ^ (-s) * |τ - x| ^ (-s))
            (Set.Icc (x - r * w) (x + r * w)) volume :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1
            ((pins_intble_rpow hs1 x _ _).const_mul _)
        have hpt : ∀ᵐ τ : ℝ ∂volume.restrict (Set.Icc a b ∩ E),
            F τ ≤ ENNReal.ofReal (M ^ s * ‖δ‖ ^ (-s) * |τ - x| ^ (-s)) := by
          filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x),
            ae_restrict_mem (measurableSet_Icc.inter hEm)] with τ hτ hmem
          have hd : 0 < |τ - x| := abs_pos.2 (sub_ne_zero.2 hτ)
          have h1 : |τ - x| ≤ ‖(τ : ℂ) - z‖ := by
            have h := Complex.abs_re_le_norm ((τ : ℂ) - z)
            rwa [Complex.sub_re, Complex.ofReal_re, ← hx] at h
          have h2 : ‖α + β * τ‖ / (‖δ‖ * ‖(τ : ℂ) - z‖) ≤ M / (‖δ‖ * |τ - x|) :=
            div_le_div₀ hM0 (hupper τ hmem.1) (mul_pos hδ' hd)
              (mul_le_mul_of_nonneg_left h1 hδ'.le)
          have h3 : (M / (‖δ‖ * |τ - x|)) ^ s = M ^ s * ‖δ‖ ^ (-s) * |τ - x| ^ (-s) := by
            rw [Real.div_rpow hM0 (by positivity), Real.mul_rpow hδ'.le hd.le,
              Real.rpow_neg hδ'.le, Real.rpow_neg hd.le, div_eq_mul_inv, mul_inv, mul_assoc]
          simp only [hF]
          rw [hg1, norm_mul δ]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← h3]
          exact Real.rpow_le_rpow (by positivity) h2 hs.le
        refine (lintegral_mono_ae hpt).trans ((lintegral_mono_set hsub).trans ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun τ => mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _))]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_const_mul, pins_int_rpow hs1 hrw.le]
      -- the right side, on the whole interval
      have hright : ENNReal.ofReal ((‖δ‖ * (6 * w)) ^ (-s) * (M ^ s * ((b - a) / 4))) ≤
          ∫⁻ τ : ℝ in Set.Icc a b, G τ := by
        have hK : 0 ≤ (‖δ‖ * (6 * w)) ^ (-s) := Real.rpow_nonneg (by positivity) _
        have hcont : Continuous fun τ : ℝ => ‖α + β * τ‖ ^ s :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).norm.rpow_const
            fun _ => Or.inr hs.le
        have hint : IntegrableOn (fun τ : ℝ => (‖δ‖ * (6 * w)) ^ (-s) * ‖α + β * τ‖ ^ s)
            (Set.Icc a b) volume :=
          (continuous_const.mul hcont).continuousOn.integrableOn_Icc
        have hpt : ∀ᵐ τ : ℝ ∂volume.restrict (Set.Icc a b),
            ENNReal.ofReal ((‖δ‖ * (6 * w)) ^ (-s) * ‖α + β * τ‖ ^ s) ≤ G τ := by
          filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with τ hτ hmem
          have h2 : 0 < ‖(τ : ℂ) - z - (c : ℂ) * Complex.I‖ := norm_pos_iff.2 hτ
          have h3 : ‖(τ : ℂ) - z - (c : ℂ) * Complex.I‖ ≤ 6 * w := by
            have h4 : |τ - τ₁| ≤ b - a :=
              abs_le.2 ⟨by linarith [hmem.1, hτ₁.2], by linarith [hmem.2, hτ₁.1]⟩
            have h5 : (τ : ℂ) - z - (c : ℂ) * Complex.I =
                ((τ - τ₁ : ℝ) : ℂ) + ((τ₁ : ℂ) - z) - (c : ℂ) * Complex.I := by
              push_cast; ring
            rw [h5]
            refine (norm_sub_le _ _).trans ?_
            rw [hcI]
            have h6 := norm_add_le ((τ - τ₁ : ℝ) : ℂ) ((τ₁ : ℂ) - z)
            rw [Complex.norm_real, Real.norm_eq_abs] at h6
            linarith
          simp only [hG]
          rw [hg2, norm_mul δ]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.div_rpow (norm_nonneg _) (by positivity), Real.rpow_neg (by positivity),
            inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_pos_of_pos (mul_pos hδ' h2) _)
            (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h3 hδ'.le) hs.le)
        refine le_trans ?_ (lintegral_mono_ae hpt)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun τ => mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
          intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [hM]
        exact pins_affine_mass hab hs.le hs1.le α β
      refine hleft.trans (le_trans ?_ (mul_le_mul_right hright _))
      rw [← ENNReal.ofReal_mul hC]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow1 : (r * w) ^ (1 - s) = r ^ (1 - s) * (w * w ^ (-s)) := by
        rw [Real.mul_rpow hr.le hw.le, sub_eq_add_neg 1 s, Real.rpow_add hw 1,
          Real.rpow_one]
      have hpow2 : (‖δ‖ * (6 * w)) ^ (-s) = ‖δ‖ ^ (-s) * (6 ^ (-s) * w ^ (-s)) := by
        rw [Real.mul_rpow hδ'.le (by positivity), Real.mul_rpow (by norm_num) hw.le]
      have h6 : (1 : ℝ) / 6 ≤ 6 ^ (-s) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h7 : 2 * w ≤ 12 * 6 ^ (-s) * (b - a) := by
        have h8 : (2 : ℝ) ≤ 12 * 6 ^ (-s) := by linarith
        exact mul_le_mul h8 hwL hw.le (by linarith)
      have hX : 0 ≤ r ^ (1 - s) / (1 - s) * (M ^ s * ‖δ‖ ^ (-s) * w ^ (-s)) :=
        mul_nonneg (div_nonneg hrs h1s.le) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hM0 _)
          (Real.rpow_nonneg hδ'.le _)) (Real.rpow_nonneg hw.le _))
      rw [hpow1, hpow2]
      calc M ^ s * ‖δ‖ ^ (-s) * (2 * (r ^ (1 - s) * (w * w ^ (-s)) / (1 - s)))
          = r ^ (1 - s) / (1 - s) * (M ^ s * ‖δ‖ ^ (-s) * w ^ (-s)) * (2 * w) := by ring
        _ ≤ r ^ (1 - s) / (1 - s) * (M ^ s * ‖δ‖ ^ (-s) * w ^ (-s)) *
              (12 * 6 ^ (-s) * (b - a)) := mul_le_mul_of_nonneg_left h7 hX
        _ = 48 * r ^ (1 - s) / (1 - s) *
              (‖δ‖ ^ (-s) * (6 ^ (-s) * w ^ (-s)) * (M ^ s * ((b - a) / 4))) := by ring
    rw [← lintegral_inter_add_sdiff F (Set.Icc a b) hEm,
      ENNReal.ofReal_add (by linarith : 0 ≤ 1 + r) hC, add_mul, add_comm
      (ENNReal.ofReal (1 + r) * _)]
    exact add_le_add hon hoff
  rw [hF, hG] at hFG
  exact hFG

/-! ### The inequalities -/

/-- For an affine function on one pin interval the mean square is at least a quarter of the square
at each point, and at least `w²/12` times the square of the slope. -/
theorem affine_mean_sq {w a b : ℝ} (hw : 0 < w) (ha : a ≤ -(w / 2)) (hb : w / 2 ≤ b) (p q : ℂ)
    {t₀ : ℝ} (ht : t₀ ∈ Set.Icc a b) :
    ENNReal.ofReal (max (‖p + q * t₀‖ ^ 2 / 4) (w ^ 2 * ‖q‖ ^ 2 / 12)) ≤
      ∫⁻ t, ENNReal.ofReal (‖p + q * t‖ ^ 2) ∂pinLaw a b := by
  have hab : a < b := by linarith
  have hL : 0 < b - a := sub_pos.2 hab
  have hwL : w ≤ b - a := by linarith
  have hsq : ∀ t : ℝ, ‖p + q * t‖ ^ 2 =
      (p.re ^ 2 + p.im ^ 2) + (2 * (p.re * q.re + p.im * q.im)) * t +
        (q.re ^ 2 + q.im ^ 2) * t ^ 2 := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    ring
  have hcont : Continuous fun t : ℝ => ‖p + q * t‖ ^ 2 :=
    ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).norm).pow 2
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  have hint : ∫ t in a..b, ‖p + q * t‖ ^ 2 =
      (b - a) * (‖p + q * m‖ ^ 2 + ‖q‖ ^ 2 * (b - a) ^ 2 / 12) := by
    have h1 : IntervalIntegrable (fun t : ℝ => (p.re ^ 2 + p.im ^ 2) +
        (2 * (p.re * q.re + p.im * q.im)) * t) volume a b :=
      (by fun_prop : Continuous fun t : ℝ => (p.re ^ 2 + p.im ^ 2) +
        (2 * (p.re * q.re + p.im * q.im)) * t).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t : ℝ => (q.re ^ 2 + q.im ^ 2) * t ^ 2) volume a b :=
      (by fun_prop : Continuous fun t : ℝ => (q.re ^ 2 + q.im ^ 2) * t ^ 2).intervalIntegrable
        _ _
    have h3 : IntervalIntegrable (fun t : ℝ => (2 * (p.re * q.re + p.im * q.im)) * t)
        volume a b :=
      (by fun_prop : Continuous fun t : ℝ =>
        (2 * (p.re * q.re + p.im * q.im)) * t).intervalIntegrable _ _
    have hq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [hsq]
    rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_add intervalIntegrable_const h3,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow, smul_eq_mul, hq, hm]
    push_cast
    ring
  have hmain : max (‖p + q * t₀‖ ^ 2 / 4) (w ^ 2 * ‖q‖ ^ 2 / 12) ≤
      ‖p + q * m‖ ^ 2 + ‖q‖ ^ 2 * (b - a) ^ 2 / 12 := by
    refine max_le ?_ ?_
    · have h1 : ‖p + q * t₀‖ ≤ ‖p + q * m‖ + ‖q‖ * ((b - a) / 2) := by
        have h2 : p + q * t₀ = (p + q * m) + q * ((t₀ - m : ℝ) : ℂ) := by push_cast; ring
        rw [h2]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (norm_nonneg _)
        rw [hm]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (3 * ‖p + q * m‖ - ‖q‖ * ((b - a) / 2))]
    · have h1 : w ^ 2 * ‖q‖ ^ 2 ≤ ‖q‖ ^ 2 * (b - a) ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hwL 2) (sq_nonneg _)
      nlinarith [sq_nonneg ‖p + q * m‖]
  rw [pins_lintegral_pinLaw]
  have hi : IntegrableOn (fun t : ℝ => ‖p + q * t‖ ^ 2) (Set.Icc a b) volume :=
    hcont.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => sq_nonneg _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le, hint,
    ENNReal.ofReal_mul hL.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top, one_mul]
  exact ENNReal.ofReal_le_ofReal hmain

/-- (48.1) [eq:P59] with explicit constants: the numerator stays at the real point, the denominator
is moved by `-i w r²` in every variable. In the text `r = e^{-u^{0.16}/2}`, `1 - s = u^{-0.13}`. -/
theorem ratio_shift {w r s : ℝ} {a b : ι → ℝ} (h : PinBox w a b) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 1 / 2 ≤ s) (hs1 : s < 1) {D Q : (ι → ℂ) → ℂ} (hD : MultiAffine D) (hQ : MultiAffine Q)
    (hQ0 : ∃ z, Q z ≠ 0) :
    ∫⁻ t, ENNReal.ofReal ((‖D (pinC t)‖ / ‖Q (pinC t)‖) ^ s) ∂boxLaw a b ≤
      ENNReal.ofReal ((1 + r + 48 * r ^ (1 - s) / (1 - s)) ^ Fintype.card ι) *
        ∫⁻ t, ENNReal.ofReal ((‖D (pinC t)‖ /
          ‖Q fun j => (t j : ℂ) - ((w * r ^ 2 : ℝ) : ℂ) * Complex.I‖) ^ s) ∂boxLaw a b := by
  have hs0 : 0 < s := lt_of_lt_of_le one_half_pos hs
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j => pins_prob (pins_box_lt h j)
  unfold boxLaw
  obtain ⟨K, hKdef⟩ : ∃ K, K = 1 + r + 48 * r ^ (1 - s) / (1 - s) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by
    have h1 : 0 ≤ 48 * r ^ (1 - s) / (1 - s) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)) (sub_pos.2 hs1).le
    rw [hKdef]; linarith
  rw [← hKdef]
  obtain ⟨F, hF⟩ : ∃ F : Finset ι → (ι → ℝ) → ℝ≥0∞, F = fun S t =>
      ENNReal.ofReal ((‖D (pinC t)‖ / ‖Q (dampAt t (w * r ^ 2) S)‖) ^ s) := ⟨_, rfl⟩
  have hFm : ∀ S, Measurable (F S) := by
    intro S
    have h1 : Measurable fun t : ι → ℝ => ‖D (pinC t)‖ :=
      ((multiAffine_continuous hD).comp pins_continuous_pinC).norm.measurable
    have h2 : Measurable fun t : ι → ℝ => ‖Q (dampAt t (w * r ^ 2) S)‖ :=
      ((multiAffine_continuous hQ).comp (pins_continuous_damp _ S)).norm.measurable
    rw [hF]
    exact ((h1.div h2).pow_const s).ennreal_ofReal
  have step : ∀ (S : Finset ι) (i : ι), i ∉ S →
      ∫⁻ t, F S t ∂Measure.pi (fun j => pinLaw (a j) (b j)) ≤
        ENNReal.ofReal K * ∫⁻ t, F (insert i S) t ∂Measure.pi (fun j => pinLaw (a j) (b j)) := by
    intro S i hi
    rw [pins_lintegral_update _ i (hFm S), pins_lintegral_update _ i (hFm (insert i S)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    have h1 := pins_ratio_one h.pos hr hr1 hs0 hs1 (h.left i) (h.right i)
      (D (Function.update (pinC t) i 0))
      (D (Function.update (pinC t) i 1) - D (Function.update (pinC t) i 0))
      (Q (Function.update (dampAt t (w * r ^ 2) S) i 0))
      (Q (Function.update (dampAt t (w * r ^ 2) S) i 1) -
        Q (Function.update (dampAt t (w * r ^ 2) S) i 0))
    have e1 : ∀ τ : ℝ, D (pinC (Function.update t i τ)) =
        D (Function.update (pinC t) i 0) +
          (D (Function.update (pinC t) i 1) - D (Function.update (pinC t) i 0)) * τ := by
      intro τ
      rw [pins_pinC_update, multiAffine_line hD]
    have e2 : ∀ τ : ℝ, Q (dampAt (Function.update t i τ) (w * r ^ 2) S) =
        Q (Function.update (dampAt t (w * r ^ 2) S) i 0) +
          (Q (Function.update (dampAt t (w * r ^ 2) S) i 1) -
            Q (Function.update (dampAt t (w * r ^ 2) S) i 0)) * τ := by
      intro τ
      rw [pins_damp_update t _ hi, multiAffine_line hQ]
    have e3 : ∀ τ : ℝ, Q (dampAt (Function.update t i τ) (w * r ^ 2) (insert i S)) =
        Q (Function.update (dampAt t (w * r ^ 2) S) i 0) +
          (Q (Function.update (dampAt t (w * r ^ 2) S) i 1) -
            Q (Function.update (dampAt t (w * r ^ 2) S) i 0)) *
              (τ - ((w * r ^ 2 : ℝ) : ℂ) * Complex.I) := by
      intro τ
      rw [pins_damp_insert, multiAffine_line hQ]
    simp only [hF, e1, e2, e3, hKdef]
    exact h1
  have all : ∀ S : Finset ι, ∫⁻ t, F ∅ t ∂Measure.pi (fun j => pinLaw (a j) (b j)) ≤
      ENNReal.ofReal K ^ S.card * ∫⁻ t, F S t ∂Measure.pi (fun j => pinLaw (a j) (b j)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_right (step S i hi) _)
  have hfinal := all Finset.univ
  rw [Finset.card_univ, ← ENNReal.ofReal_pow hK] at hfinal
  simpa only [hF, pins_damp_empty, pins_damp_univ] using hfinal

/-- The first half of (48.2) [eq:P60]: the inverse moment of a multiaffine function against its
value at one complex point with coordinates of modulus at most `R`. The inverse of zero is `∞`. -/
theorem inverse_moment {w R s : ℝ} {a b : ι → ℝ} (h : PinBox w a b) (hs : 0 < s) (hs1 : s < 1)
    {Q : (ι → ℂ) → ℂ} (hQ : MultiAffine Q) {z : ι → ℂ} (hz : ∀ j, ‖z j‖ ≤ R) (hQz : Q z ≠ 0) :
    ∫⁻ t, ENNReal.ofReal ‖Q (pinC t)‖ ^ (-s) ∂boxLaw a b ≤
      ENNReal.ofReal ((8 * (1 + R / w) / (1 - s)) ^ Fintype.card ι) *
        ENNReal.ofReal ‖Q z‖ ^ (-s) := by
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j => pins_prob (pins_box_lt h j)
  unfold boxLaw
  obtain ⟨K, hKdef⟩ : ∃ K, K = 8 * (1 + R / w) / (1 - s) := ⟨_, rfl⟩
  rw [← hKdef]
  obtain ⟨G, hG⟩ : ∃ G : Finset ι → (ι → ℝ) → ℝ≥0∞, G = fun S t =>
      ENNReal.ofReal ‖Q (S.piecewise z (pinC t))‖ ^ (-s) := ⟨_, rfl⟩
  have hGm : ∀ S, Measurable (G S) := by
    intro S
    have h1 : Measurable fun t : ι → ℝ => ‖Q (S.piecewise z (pinC t))‖ :=
      ((multiAffine_continuous (multiAffine_freeze hQ S z)).comp
        pins_continuous_pinC).norm.measurable
    rw [hG]
    exact h1.ennreal_ofReal.pow_const (-s)
  have step : ∀ (S : Finset ι) (i : ι), i ∉ S →
      ∫⁻ t, G S t ∂Measure.pi (fun j => pinLaw (a j) (b j)) ≤
        ENNReal.ofReal K * ∫⁻ t, G (insert i S) t ∂Measure.pi (fun j => pinLaw (a j) (b j)) := by
    intro S i hi
    rw [pins_lintegral_update _ i (hGm S), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    have hQS := multiAffine_freeze hQ S z
    have h1 := pins_inv_one h.pos (h.left i) (h.right i) hs hs1
      (Q (S.piecewise z (Function.update (pinC t) i 0)))
      (Q (S.piecewise z (Function.update (pinC t) i 1)) -
        Q (S.piecewise z (Function.update (pinC t) i 0))) (z i) (hz i)
    have e1 : ∀ c : ℂ, Q (S.piecewise z (Function.update (pinC t) i c)) =
        Q (S.piecewise z (Function.update (pinC t) i 0)) +
          (Q (S.piecewise z (Function.update (pinC t) i 1)) -
            Q (S.piecewise z (Function.update (pinC t) i 0))) * c :=
      fun c => multiAffine_line hQS (pinC t) i c
    have e2 : Q (S.piecewise z (Function.update (pinC t) i (z i))) =
        Q ((insert i S).piecewise z (pinC t)) := by
      rw [Finset.piecewise_insert, pins_update_outside hi]
    have e3 : ∀ τ : ℝ, Q (S.piecewise z (pinC (Function.update t i τ))) =
        Q (S.piecewise z (Function.update (pinC t) i (τ : ℂ))) := by
      intro τ; rw [pins_pinC_update]
    rw [← e1 (z i), e2, ← hKdef] at h1
    simp only [hG, e3]
    refine le_trans (le_of_eq ?_) h1
    refine lintegral_congr fun τ => ?_
    rw [← e1 (τ : ℂ)]
  have all : ∀ S : Finset ι, ∫⁻ t, G ∅ t ∂Measure.pi (fun j => pinLaw (a j) (b j)) ≤
      ENNReal.ofReal K ^ S.card * ∫⁻ t, G S t ∂Measure.pi (fun j => pinLaw (a j) (b j)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_right (step S i hi) _)
  -- with no variable the sign of `R` is free, and both powers are `1`
  have hKpow : ENNReal.ofReal (K ^ Fintype.card ι) = ENNReal.ofReal K ^ Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · rw [Fintype.card_eq_zero, pow_zero, pow_zero, ENNReal.ofReal_one]
    · have hR : 0 ≤ R := (norm_nonneg (z j)).trans (hz j)
      have hRw : 0 ≤ R / w := div_nonneg hR h.pos.le
      refine ENNReal.ofReal_pow ?_ _
      rw [hKdef]
      exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sub_pos.2 hs1).le
  have hfinal := all Finset.univ
  have h0 : G ∅ = fun t => ENNReal.ofReal ‖Q (pinC t)‖ ^ (-s) := by
    funext t; simp only [hG, Finset.piecewise_empty]
  have h1 : G Finset.univ = fun _ => ENNReal.ofReal ‖Q z‖ ^ (-s) := by
    funext t; simp only [hG, Finset.piecewise_univ]
  rw [h0, h1, Finset.card_univ, ← hKpow, lintegral_const, measure_univ, mul_one] at hfinal
  exact hfinal

/-- The logarithm of the modulus of a multiaffine function which does not vanish identically is
integrable, and the function vanishes on a null set of pins only. -/
private lemma pins_log_integrable {w R : ℝ} {a b : ι → ℝ} (h : PinBox w a b) {Q : (ι → ℂ) → ℂ}
    (hQ : MultiAffine Q) {z : ι → ℂ} (hz : ∀ j, ‖z j‖ ≤ R) (hQz : Q z ≠ 0) :
    Integrable (fun t => Real.log ‖Q (pinC t)‖) (boxLaw a b) ∧
      ∀ᵐ t ∂boxLaw a b, Q (pinC t) ≠ 0 := by
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j => pins_prob (pins_box_lt h j)
  have hprob : IsProbabilityMeasure (boxLaw a b) := by unfold boxLaw; infer_instance
  have hcont : Continuous fun t : ι → ℝ => ‖Q (pinC t)‖ :=
    ((multiAffine_continuous hQ).comp pins_continuous_pinC).norm
  have hinv := inverse_moment h (s := 1 / 2) (by norm_num) (by norm_num) hQ hz hQz
  have hfin : ∫⁻ t, ENNReal.ofReal ‖Q (pinC t)‖ ^ (-(1 / 2) : ℝ) ∂boxLaw a b ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hinv
    rw [ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hQz)]
    exact ENNReal.ofReal_ne_top
  have hne : ∀ᵐ t ∂boxLaw a b, Q (pinC t) ≠ 0 := by
    have h1 := ae_lt_top' (μ := boxLaw a b)
      (hcont.measurable.ennreal_ofReal.pow_const (-(1 / 2) : ℝ)).aemeasurable hfin
    filter_upwards [h1] with t ht h0
    rw [h0, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)] at ht
    exact lt_irrefl _ ht
  refine ⟨?_, hne⟩
  have hbox : ∀ᵐ t ∂boxLaw a b, t ∈ Set.univ.pi fun j => Set.Icc (a j) (b j) := by
    have h1 : ∀ j, ∀ᵐ t ∂boxLaw a b, t j ∈ Set.Icc (a j) (b j) := by
      intro j
      have h2 : ∀ᵐ τ ∂pinLaw (a j) (b j), τ ∈ Set.Icc (a j) (b j) :=
        Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
      exact (measurePreserving_eval (fun j => pinLaw (a j) (b j)) j).quasiMeasurePreserving.ae h2
    filter_upwards [ae_all_iff.2 h1] with t ht
    exact Set.mem_univ_pi.2 ht
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun j => isCompact_Icc (a := a j)
    (b := b j)).exists_bound_of_continuousOn hcont.continuousOn
  have hsqrt : Integrable (fun t => ‖Q (pinC t)‖ ^ (-(1 / 2) : ℝ)) (boxLaw a b) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hcont.measurable.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun t => Real.rpow_nonneg (norm_nonneg _) _)).1 ?_
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun t => ?_)
    rcases (norm_nonneg (Q (pinC t))).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
      exact bot_le
    · exact (ENNReal.ofReal_rpow_of_pos h0).ge
  refine Integrable.mono' ((hsqrt.const_mul 2).add (integrable_const B))
    (Real.measurable_log.comp hcont.measurable).aestronglyMeasurable ?_
  filter_upwards [hbox, hne] with t ht h0
  have hy : 0 < ‖Q (pinC t)‖ := norm_pos_iff.2 h0
  have h1 : Real.log ‖Q (pinC t)‖ ≤ B := by
    have h2 := hB t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h2
    exact (Real.log_le_self (norm_nonneg _)).trans h2
  have h3 : -Real.log ‖Q (pinC t)‖ ≤ 2 * ‖Q (pinC t)‖ ^ (-(1 / 2) : ℝ) := by
    have h4 := Real.log_le_self (Real.rpow_nonneg hy.le (-(1 / 2)))
    rw [Real.log_rpow hy] at h4
    linarith
  have h5 : 0 ≤ ‖Q (pinC t)‖ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hy.le _
  have h6 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The use of (48.2) [eq:P60] in (50.3) [eq:P72]: the mean square of a product of two multiaffine
functions against their values at two complex points. -/
theorem product_lower {w R : ℝ} {a b : ι → ℝ} (h : PinBox w a b) {Q₁ Q₂ : (ι → ℂ) → ℂ}
    (h₁ : MultiAffine Q₁) (h₂ : MultiAffine Q₂) {z₁ z₂ : ι → ℂ} (hz₁ : ∀ j, ‖z₁ j‖ ≤ R)
    (hz₂ : ∀ j, ‖z₂ j‖ ≤ R) :
    ENNReal.ofReal (((16 * (1 + R / w)) ^ (8 * Fintype.card ι))⁻¹ *
        (‖Q₁ z₁‖ ^ 2 * ‖Q₂ z₂‖ ^ 2)) ≤
      ∫⁻ t, ENNReal.ofReal (‖Q₁ (pinC t)‖ ^ 2 * ‖Q₂ (pinC t)‖ ^ 2) ∂boxLaw a b := by
  by_cases hQ₁ : Q₁ z₁ = 0
  · simp [hQ₁]
  by_cases hQ₂ : Q₂ z₂ = 0
  · simp [hQ₂]
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j => pins_prob (pins_box_lt h j)
  have hprob : IsProbabilityMeasure (boxLaw a b) := by unfold boxLaw; infer_instance
  -- the constant of one coordinate is positive
  have hK : 0 < (16 * (1 + R / w)) ^ Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · rw [Fintype.card_eq_zero, pow_zero]; exact one_pos
    · have hR : 0 ≤ R := (norm_nonneg (z₁ j)).trans (hz₁ j)
      have hRw : 0 ≤ R / w := div_nonneg hR h.pos.le
      exact pow_pos (by linarith) _
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = ENNReal.ofReal ((16 * (1 + R / w)) ^ Fintype.card ι) :=
    ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact (ENNReal.ofReal_pos.2 hK).ne'
  have hct : c ≠ ∞ := by rw [hc]; exact ENNReal.ofReal_ne_top
  obtain ⟨x, hx⟩ : ∃ x : (ι → ℝ) → ℝ≥0∞, x = fun t => ENNReal.ofReal ‖Q₁ (pinC t)‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : (ι → ℝ) → ℝ≥0∞, y = fun t => ENNReal.ofReal ‖Q₂ (pinC t)‖ := ⟨_, rfl⟩
  have hxm : Measurable x := by
    rw [hx]
    exact ((multiAffine_continuous h₁).comp pins_continuous_pinC).norm.measurable.ennreal_ofReal
  have hym : Measurable y := by
    rw [hy]
    exact ((multiAffine_continuous h₂).comp pins_continuous_pinC).norm.measurable.ennreal_ofReal
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal ‖Q₁ z₁‖ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal ‖Q₂ z₂‖ := ⟨_, rfl⟩
  have hA₁0 : A₁ ≠ 0 := by rw [hA₁]; exact (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hQ₁)).ne'
  have hA₂0 : A₂ ≠ 0 := by rw [hA₂]; exact (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hQ₂)).ne'
  have hA₁t : A₁ ≠ ∞ := by rw [hA₁]; exact ENNReal.ofReal_ne_top
  have hA₂t : A₂ ≠ ∞ := by rw [hA₂]; exact ENNReal.ofReal_ne_top
  -- the two inverse moments
  have hinv : ∀ (Q : (ι → ℂ) → ℂ) (z : ι → ℂ), MultiAffine Q → (∀ j, ‖z j‖ ≤ R) → Q z ≠ 0 →
      ∫⁻ t, ENNReal.ofReal ‖Q (pinC t)‖ ^ (-(1 / 2) : ℝ) ∂boxLaw a b ≤
        c * ENNReal.ofReal ‖Q z‖ ^ (-(1 / 2) : ℝ) := by
    intro Q z hQ hz hQz
    have h1 := inverse_moment h (s := 1 / 2) (by norm_num) (by norm_num) hQ hz hQz
    have h2 : 8 * (1 + R / w) / (1 - 1 / 2) = 16 * (1 + R / w) := by ring
    rw [h2, ← hc] at h1
    exact h1
  have hI₁ : ∫⁻ t, x t ^ (-(1 / 2) : ℝ) ∂boxLaw a b ≤ c * A₁ ^ (-(1 / 2) : ℝ) := by
    rw [hx, hA₁]; exact hinv Q₁ z₁ h₁ hz₁ hQ₁
  have hI₂ : ∫⁻ t, y t ^ (-(1 / 2) : ℝ) ∂boxLaw a b ≤ c * A₂ ^ (-(1 / 2) : ℝ) := by
    rw [hy, hA₂]; exact hinv Q₂ z₂ h₂ hz₂ hQ₂
  -- Cauchy–Schwarz
  have hpow : ∀ (u : ℝ≥0∞) (p q : ℝ), (u ^ p) ^ q = u ^ (p * q) :=
    fun u p q => (ENNReal.rpow_mul u p q).symm
  have hCS : ∫⁻ t, x t ^ (-(1 / 4) : ℝ) * y t ^ (-(1 / 4) : ℝ) ∂boxLaw a b ≤
      c * (A₁ ^ (-(1 / 4) : ℝ) * A₂ ^ (-(1 / 4) : ℝ)) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (boxLaw a b) (p := 2) (q := 2)
      (f := fun t => x t ^ (-(1 / 4) : ℝ)) (g := fun t => y t ^ (-(1 / 4) : ℝ))
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
      (hxm.pow_const _).aemeasurable (hym.pow_const _).aemeasurable
    simp only [Pi.mul_apply, hpow] at h1
    have e1 : (-(1 / 4) : ℝ) * 2 = -(1 / 2) := by norm_num
    rw [e1] at h1
    refine h1.trans ?_
    have h2 : ∀ (I A : ℝ≥0∞), I ≤ c * A ^ (-(1 / 2) : ℝ) →
        I ^ (1 / 2 : ℝ) ≤ c ^ (1 / 2 : ℝ) * A ^ (-(1 / 4) : ℝ) := by
      intro I A hIA
      refine (ENNReal.rpow_le_rpow hIA (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hpow]
      norm_num
    refine (mul_le_mul' (h2 _ _ hI₁) (h2 _ _ hI₂)).trans_eq ?_
    have h3 : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
      rw [← ENNReal.rpow_add _ _ hc0 hct]; norm_num
    rw [mul_mul_mul_comm, h3]
  -- Hölder with the exponents 9 and 9/8
  have hH : 1 ≤ (∫⁻ t, (x t * y t) ^ (2 : ℝ) ∂boxLaw a b) ^ (1 / 9 : ℝ) *
      (∫⁻ t, x t ^ (-(1 / 4) : ℝ) * y t ^ (-(1 / 4) : ℝ) ∂boxLaw a b) ^ (8 / 9 : ℝ) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (boxLaw a b) (p := 9) (q := 9 / 8)
      (f := fun t => (x t * y t) ^ (2 / 9 : ℝ)) (g := fun t => (x t * y t) ^ (-(2 / 9) : ℝ))
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
      ((hxm.mul hym).pow_const _).aemeasurable ((hxm.mul hym).pow_const _).aemeasurable
    simp only [Pi.mul_apply, hpow] at h1
    have e1 : (2 / 9 : ℝ) * 9 = 2 := by norm_num
    have e2 : (-(2 / 9) : ℝ) * (9 / 8) = -(1 / 4) := by norm_num
    have e3 : (1 : ℝ) / (9 / 8) = 8 / 9 := by norm_num
    rw [e1, e2, e3] at h1
    have hne₁ := (pins_log_integrable h h₁ hz₁ hQ₁).2
    have hne₂ := (pins_log_integrable h h₂ hz₂ hQ₂).2
    have hone : ∫⁻ t, (x t * y t) ^ (2 / 9 : ℝ) * (x t * y t) ^ (-(2 / 9) : ℝ) ∂boxLaw a b
        = 1 := by
      have h2 : ∀ᵐ t ∂boxLaw a b,
          (x t * y t) ^ (2 / 9 : ℝ) * (x t * y t) ^ (-(2 / 9) : ℝ) = 1 := by
        filter_upwards [hne₁, hne₂] with t ht₁ ht₂
        have h3 : x t * y t ≠ 0 := by
          rw [hx, hy]
          exact mul_ne_zero (ENNReal.ofReal_pos.2 (norm_pos_iff.2 ht₁)).ne'
            (ENNReal.ofReal_pos.2 (norm_pos_iff.2 ht₂)).ne'
        have h4 : x t * y t ≠ ∞ := by
          rw [hx, hy]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        rw [← ENNReal.rpow_add _ _ h3 h4, add_neg_cancel, ENNReal.rpow_zero]
      rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]
    rw [hone] at h1
    have h5 : ∀ t, (x t * y t) ^ (-(1 / 4) : ℝ) =
        x t ^ (-(1 / 4) : ℝ) * y t ^ (-(1 / 4) : ℝ) := by
      intro t
      refine ENNReal.mul_rpow_of_ne_top ?_ ?_ _
      · rw [hx]; exact ENNReal.ofReal_ne_top
      · rw [hy]; exact ENNReal.ofReal_ne_top
    simpa only [h5] using h1
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ t, (x t * y t) ^ (2 : ℝ) ∂boxLaw a b := ⟨_, rfl⟩
  have hRHS : ∫⁻ t, ENNReal.ofReal (‖Q₁ (pinC t)‖ ^ 2 * ‖Q₂ (pinC t)‖ ^ 2) ∂boxLaw a b = I := by
    rw [hI]
    refine lintegral_congr fun t => ?_
    rw [hx, hy, ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hLHS : ENNReal.ofReal (((16 * (1 + R / w)) ^ (8 * Fintype.card ι))⁻¹ *
      (‖Q₁ z₁‖ ^ 2 * ‖Q₂ z₂‖ ^ 2)) = (c ^ 8)⁻¹ * (A₁ * A₂) ^ 2 := by
    have h1 : (16 * (1 + R / w)) ^ (8 * Fintype.card ι) =
        ((16 * (1 + R / w)) ^ Fintype.card ι) ^ 8 := by
      rw [mul_comm 8, pow_mul]
    rw [h1, ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hK.le _)),
      ENNReal.ofReal_inv_of_pos (pow_pos hK _), ENNReal.ofReal_pow hK.le, ← hc,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ← hA₁, ← hA₂, mul_pow]
  rw [hLHS, hRHS]
  rw [← hI] at hH
  obtain ⟨B, hB⟩ : ∃ B, B = (A₁ * A₂) ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have hA0 : A₁ * A₂ ≠ 0 := mul_ne_zero hA₁0 hA₂0
  have hAt : A₁ * A₂ ≠ ∞ := ENNReal.mul_ne_top hA₁t hA₂t
  have hH' : 1 ≤ I ^ (1 / 9 : ℝ) * (c * B) ^ (8 / 9 : ℝ) := by
    refine hH.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
    rw [hB, ENNReal.mul_rpow_of_ne_top hA₁t hA₂t]
    exact hCS
  have h9 : 1 ≤ I * (c * B) ^ 8 := by
    have h1 := ENNReal.rpow_le_rpow hH' (by norm_num : (0 : ℝ) ≤ 9)
    rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9), hpow,
      hpow] at h1
    have e1 : (1 / 9 : ℝ) * 9 = 1 := by norm_num
    have e2 : (8 / 9 : ℝ) * 9 = ((8 : ℕ) : ℝ) := by norm_num
    rwa [e1, e2, ENNReal.rpow_one, ENNReal.rpow_natCast] at h1
  have hB8 : B ^ 8 * (A₁ * A₂) ^ 2 = 1 := by
    have h1 : B ^ 8 = ((A₁ * A₂) ^ 2)⁻¹ := by
      rw [hB, ← ENNReal.rpow_natCast, hpow]
      have e1 : (-(1 / 4) : ℝ) * ((8 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [e1, ENNReal.rpow_neg, ENNReal.rpow_natCast]
    rw [h1, ENNReal.inv_mul_cancel (pow_ne_zero _ hA0) (ENNReal.pow_ne_top hAt)]
  have h10 : (A₁ * A₂) ^ 2 ≤ I * c ^ 8 := by
    calc (A₁ * A₂) ^ 2 = 1 * (A₁ * A₂) ^ 2 := (one_mul _).symm
      _ ≤ I * (c * B) ^ 8 * (A₁ * A₂) ^ 2 := mul_le_mul_left h9 _
      _ = I * c ^ 8 * (B ^ 8 * (A₁ * A₂) ^ 2) := by rw [mul_pow]; ring
      _ = I * c ^ 8 := by rw [hB8, mul_one]
  calc (c ^ 8)⁻¹ * (A₁ * A₂) ^ 2 ≤ (c ^ 8)⁻¹ * (I * c ^ 8) := mul_le_mul_right h10 _
    _ = I * ((c ^ 8)⁻¹ * c ^ 8) := by ring
    _ = I := by
      rw [ENNReal.inv_mul_cancel (pow_ne_zero _ hc0) (ENNReal.pow_ne_top hct), mul_one]

end AndersonEdge.Pins
