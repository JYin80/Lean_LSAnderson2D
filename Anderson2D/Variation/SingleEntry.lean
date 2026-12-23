module

public import Anderson2D.Profiles.GridBridge
public import Anderson2D.Profiles.LinkWeights
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Profiles.SphereEnds
public import Anderson2D.Profiles.SphereDrift
public import Anderson2D.Profiles.InitialSelected
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Variation.LogWeights
public import Anderson2D.Variation.Incident
public import Anderson2D.Sampling.Fourth
public import Anderson2D.Clock.Martingale
public import Anderson2D.Profiles.JumpVariance

/-!
# One closing entry, (41.5) and (41.6)

The entry function `F_H(x) = x L(x/H)`, its Taylor bound (41.5) and the mean of one closing
entry (41.6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `F_H(x) = x L(x/H)` of §41.1.3. -/
def entryF (A H x : ℝ) : ℝ := x * logL A (x / H)

/-! The function `L(q) = log(1 + Aq/(1 + q))` of §41.1.3, written as the difference
`log(1 + (1 + A)q) − log(1 + q)` of two logarithms of affine functions, and the Taylor bound
(41.5) for `F_H`. -/

section Entry

/-- `L(q) = log(1 + (1 + A)q) − log(1 + q)` where both affine functions are positive. -/
private theorem se_logL_eq' {A q : ℝ} (h1 : 0 < 1 + q) (h2 : 0 < 1 + (1 + A) * q) :
    logL A q = Real.log (1 + (1 + A) * q) - Real.log (1 + q) := by
  have h3 : 1 + A * q / (1 + q) = (1 + (1 + A) * q) / (1 + q) := by
    field_simp; ring
  rw [logL, h3, Real.log_div h2.ne' h1.ne']

/-- `L(q) = log(1 + (1 + A)q) − log(1 + q)` for `q ≥ 0`. -/
private theorem se_logL_eq {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    logL A q = Real.log (1 + (1 + A) * q) - Real.log (1 + q) :=
  se_logL_eq' (by linarith) (by nlinarith)

/-- `L ≥ 0` on `[0, ∞)`. -/
private theorem se_logL_nonneg {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) : 0 ≤ logL A q := by
  unfold logL
  exact Real.log_nonneg (by have : 0 ≤ A * q / (1 + q) := by positivity
                            linarith)

/-- `L` is increasing on `[0, ∞)`. -/
private theorem se_logL_mono {A s t : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (hst : s ≤ t) :
    logL A s ≤ logL A t := by
  unfold logL
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + t := by linarith
  apply Real.log_le_log (by positivity)
  have : A * s / (1 + s) ≤ A * t / (1 + t) := by
    rw [div_le_div_iff₀ h1 h2]; nlinarith
  linarith

/-- The increment of `L` is at most that of `log(1 + (1 + A)q)`, which is at most
`(1 + A)(t − s)/(1 + (1 + A)s)` and, for `s > 0`, at most `log t − log s`. -/
private theorem se_logL_incr {A s t : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) (hst : s ≤ t) :
    logL A t - logL A s ≤ Real.log (1 + (1 + A) * t) - Real.log (1 + (1 + A) * s) ∧
    Real.log (1 + (1 + A) * t) - Real.log (1 + (1 + A) * s) ≤
      (1 + A) * (t - s) / (1 + (1 + A) * s) ∧
    (0 < s → Real.log (1 + (1 + A) * t) - Real.log (1 + (1 + A) * s) ≤
      Real.log t - Real.log s) := by
  have ht : 0 ≤ t := hs.trans hst
  have hc : 0 < 1 + (1 + A) * s := by nlinarith
  have hc' : 0 < 1 + (1 + A) * t := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [se_logL_eq hA ht, se_logL_eq hA hs]
    have : Real.log (1 + s) ≤ Real.log (1 + t) := Real.log_le_log (by linarith) (by linarith)
    linarith
  · rw [← Real.log_div hc'.ne' hc.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  · intro hs0
    rw [← Real.log_div hc'.ne' hc.ne', ← Real.log_div (by linarith) hs0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hc hs0]; nlinarith

/-- `0 ≤ 1/(1 + a) − 1/(1 + (1 + A)a) ≤ 1` for `a ≥ 0`: this is `a L'(a)`. -/
private theorem se_lam_mem {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) :
    0 ≤ 1 / (1 + a) - 1 / (1 + (1 + A) * a) ∧ 1 / (1 + a) - 1 / (1 + (1 + A) * a) ≤ 1 := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + (1 + A) * a := by nlinarith
  constructor
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by nlinarith)
  · have : 1 / (1 + a) ≤ 1 := by rw [div_le_one h1]; linarith
    have : 0 ≤ 1 / (1 + (1 + A) * a) := by positivity
    linarith

/-- The Bregman remainder of `F(t) = tL(t)` at `a > 0`:
`F(b) ≤ F(a) + (b − a)F'(a) + (b − a)²/a` for `b ≥ 0`. -/
private theorem se_bregman {A a b : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hb : 0 ≤ b) :
    b * logL A b ≤ a * logL A a +
      (b - a) * (logL A a + (1 / (1 + a) - 1 / (1 + (1 + A) * a))) + (b - a) ^ 2 / a := by
  set c := 1 + A with hc
  have hc1 : 1 ≤ c := by linarith
  have hP : 0 < 1 + c * a := by nlinarith
  have hQ : 0 < 1 + a := by linarith
  have hR : 0 < 1 + b := by linarith
  have hPb : 0 < 1 + c * b := by nlinarith
  rw [se_logL_eq hA hb, se_logL_eq hA ha.le]
  set D1 := Real.log (1 + c * b) - Real.log (1 + c * a) with hD1
  set D2 := Real.log (1 + b) - Real.log (1 + a) with hD2
  have h1 : D1 ≤ c * (b - a) / (1 + c * a) := by
    rw [hD1, ← Real.log_div hPb.ne' hP.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have h2 : (b - a) / (1 + b) ≤ D2 := by
    rw [hD2, ← Real.log_div hR.ne' hQ.ne']
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp; ring
  have h1' : b * D1 ≤ b * (c * (b - a) / (1 + c * a)) := mul_le_mul_of_nonneg_left h1 hb
  have h2' : b * ((b - a) / (1 + b)) ≤ b * D2 := mul_le_mul_of_nonneg_left h2 hb
  have e : b * (c * (b - a) / (1 + c * a)) - b * ((b - a) / (1 + b)) -
      (b - a) * (1 / (1 + a) - 1 / (1 + c * a)) =
      c * (b - a) ^ 2 / (1 + c * a) - (b - a) ^ 2 / ((1 + a) * (1 + b)) := by
    field_simp; ring
  have h3 : c * (b - a) ^ 2 / (1 + c * a) ≤ (b - a) ^ 2 / a := by
    rw [div_le_div_iff₀ hP ha]; nlinarith [sq_nonneg (b - a)]
  have h4 : 0 ≤ (b - a) ^ 2 / ((1 + a) * (1 + b)) := by positivity
  have e2 : b * (Real.log (1 + c * b) - Real.log (1 + b)) -
      a * (Real.log (1 + c * a) - Real.log (1 + a)) -
      (b - a) * (Real.log (1 + c * a) - Real.log (1 + a) + (1 / (1 + a) - 1 / (1 + c * a))) =
      b * D1 - b * D2 - (b - a) * (1 / (1 + a) - 1 / (1 + c * a)) := by
    rw [hD1, hD2]; ring
  linarith

/-- `log²(1 + u) ≤ 4u` for `u ≥ 0`. -/
private theorem se_log_sq_le {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ^ 2 ≤ 4 * u := by
  have hs := Real.sqrt_nonneg u
  have hss := Real.sq_sqrt hu
  have h1 : Real.log (1 + u) ≤ 2 * Real.sqrt u := by
    have h3 : Real.log (1 + u) ≤ Real.log ((1 + Real.sqrt u) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h3
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt u by positivity)
    push_cast at h3
    linarith
  have h0 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  calc Real.log (1 + u) ^ 2 ≤ (2 * Real.sqrt u) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * u := by rw [mul_pow, hss]; norm_num

/-- (41.5) at `H = 1` in the variables `x = a > 0`, `y ≥ 0`, `l² ≤ 4xy`, with the
constant `100`. -/
private theorem se_core {A a l y : ℝ} (hA : 0 < A) (ha : 0 < a) (hy : 0 ≤ y)
    (hl : l ^ 2 ≤ 4 * a * y) :
    (a + l + y) * logL A (a + l + y) ≤ a * logL A a +
      l * (logL A a + (1 / (1 + a) - 1 / (1 + (1 + A) * a))) + y * logL A (a + y) +
      100 * y := by
  set c := 1 + A with hc
  have hA0 := hA.le
  have hlab : -(a + y) ≤ l ∧ l ≤ a + y :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (a - y)]) (by linarith)
  have hb : 0 ≤ a + l + y := by linarith [hlab.1]
  set lam := 1 / (1 + a) - 1 / (1 + c * a) with hlam
  obtain ⟨hlam0, hlam1⟩ := se_lam_mem (A := A) hA0 ha.le
  rcases le_or_gt (16 * y) a with hsmall | hlarge
  · have hB := se_bregman (A := A) hA0 ha hb
    rw [show a + l + y - a = l + y by ring] at hB
    have hsq : (l + y) ^ 2 / a ≤ 9 * y := by
      rw [div_le_iff₀ ha]; nlinarith [sq_nonneg (l - y)]
    have hm : y * logL A a ≤ y * logL A (a + y) :=
      mul_le_mul_of_nonneg_left (se_logL_mono hA0 ha.le (by linarith)) hy
    have hy1 : y * lam ≤ y := by nlinarith
    have e : (l + y) * (logL A a + lam) = l * (logL A a + lam) + y * logL A a + y * lam := by ring
    rw [e] at hB
    linarith
  · have hy0 : 0 < y := by linarith
    set m := a + y with hm
    have hl8 : l ≤ 8 * y ∧ -(8 * y) ≤ l := by
      have h64 : l ^ 2 ≤ (8 * y) ^ 2 := by nlinarith
      have := abs_le_of_sq_le_sq' h64 (by linarith)
      exact ⟨this.2, this.1⟩
    have hbm : a + l + y = m + l := by rw [hm]; ring
    set Lb := logL A (a + l + y) with hLb
    set Lm := logL A m with hLm
    set La := logL A a with hLa
    have e : (a + l + y) * Lb - a * La - l * (La + lam) - y * Lm =
        (a + l + y) * (Lb - Lm) + (a + l) * (Lm - La) - l * lam := by ring
    -- the first term
    have hT1 : (a + l + y) * (Lb - Lm) ≤ 72 * y := by
      rcases le_or_gt l 0 with hl0 | hl0
      · have : Lb ≤ Lm := se_logL_mono hA0 hb (by rw [hbm]; linarith)
        nlinarith
      · have hmpos : 0 < m := by rw [hm]; linarith
        obtain ⟨i1, i2, -⟩ := se_logL_incr (A := A) hA0 hmpos.le (show m ≤ a + l + y by
          rw [hbm]; linarith)
        have i3 : (1 + A) * (a + l + y - m) / (1 + (1 + A) * m) ≤ l / m := by
          rw [show a + l + y - m = l by rw [hm]; ring, div_le_div_iff₀ (by positivity) hmpos]
          nlinarith
        have hd : Lb - Lm ≤ l / m := by linarith
        calc (a + l + y) * (Lb - Lm) ≤ (a + l + y) * (l / m) := mul_le_mul_of_nonneg_left hd hb
          _ = (m + l) * l / m := by rw [hbm]; ring
          _ ≤ 72 * y := by
            rw [div_le_iff₀ hmpos]
            have hym : y ≤ m := by rw [hm]; linarith
            nlinarith
    -- the second term
    have hT2 : (a + l) * (Lm - La) ≤ 5 * y := by
      obtain ⟨i1, -, i3⟩ := se_logL_incr (A := A) hA0 ha.le (show a ≤ m by rw [hm]; linarith)
      have i4 := i3 ha
      have hD0 : 0 ≤ Lm - La := sub_nonneg.2 (se_logL_mono hA0 ha.le (by rw [hm]; linarith))
      have hlog : Real.log m - Real.log a = Real.log (1 + y / a) := by
        rw [← Real.log_div (by rw [hm]; positivity) ha.ne']
        congr 1; rw [hm]; field_simp
      have hD : Lm - La ≤ Real.log (1 + y / a) := by linarith
      have hya : 0 ≤ y / a := by positivity
      have hD1 : Lm - La ≤ y / a :=
        hD.trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
      have hD2 : (Lm - La) ^ 2 ≤ 4 * (y / a) :=
        (pow_le_pow_left₀ hD0 hD 2).trans (se_log_sq_le hya)
      have haD : a * (Lm - La) ≤ y := by
        have := mul_le_mul_of_nonneg_left hD1 ha.le
        rwa [mul_div_cancel₀ _ ha.ne'] at this
      have haD2 : a * (Lm - La) ^ 2 ≤ 4 * y := by
        have := mul_le_mul_of_nonneg_left hD2 ha.le
        rwa [show a * (4 * (y / a)) = 4 * y by field_simp] at this
      have hlD : (l * (Lm - La)) ^ 2 ≤ (4 * y) ^ 2 := by
        rw [mul_pow]
        calc l ^ 2 * (Lm - La) ^ 2 ≤ 4 * a * y * (Lm - La) ^ 2 :=
              mul_le_mul_of_nonneg_right hl (sq_nonneg _)
          _ = 4 * y * (a * (Lm - La) ^ 2) := by ring
          _ ≤ 4 * y * (4 * y) := mul_le_mul_of_nonneg_left haD2 (by linarith)
          _ = (4 * y) ^ 2 := by ring
      have := (abs_le_of_sq_le_sq' hlD (by linarith)).2
      nlinarith
    -- the third term
    have hT3 : -(l * lam) ≤ 8 * y := by
      rcases le_or_gt 0 l with hl0 | hl0
      · nlinarith
      · nlinarith
    have : (a + l + y) * Lb - a * La - l * (La + lam) - y * Lm ≤ 100 * y := by
      rw [e]; linarith
    linarith

/-- The derivative of `F_H` at `x ≥ 0`: `F_H'(x) = L(x/H) + λ(x/H)` with
`λ(q) = 1/(1 + q) − 1/(1 + (1 + A)q)`. -/
private theorem se_hasDerivAt {A H x : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hx : 0 ≤ x) :
    HasDerivAt (entryF A H)
      (logL A (x / H) + (1 / (1 + x / H) - 1 / (1 + (1 + A) * (x / H)))) x := by
  set c := 1 + A with hc
  have hc1 : 1 ≤ c := by linarith
  have hp1 : 0 < 1 + x / H := by positivity
  have hp2 : 0 < 1 + c * (x / H) := by positivity
  have hev : (fun t => t * (Real.log (1 + c * (t / H)) - Real.log (1 + t / H))) =ᶠ[𝓝 x]
      entryF A H := by
    have h1 : {t : ℝ | 0 < 1 + t / H} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp1
    have h2 : {t : ℝ | 0 < 1 + c * (t / H)} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp2
    filter_upwards [h1, h2] with t ht1 ht2
    rw [entryF, se_logL_eq' ht1 ht2]
  have hd : HasDerivAt (fun t => t * (Real.log (1 + c * (t / H)) - Real.log (1 + t / H)))
      (1 * (Real.log (1 + c * (x / H)) - Real.log (1 + x / H)) +
        x * (c * (1 / H) / (1 + c * (x / H)) - (1 / H) / (1 + x / H))) x := by
    apply (hasDerivAt_id' x).mul
    apply HasDerivAt.sub
    · exact ((((hasDerivAt_id' x).div_const H).const_mul c).const_add 1).log hp2.ne'
    · exact (((hasDerivAt_id' x).div_const H).const_add 1).log hp1.ne'
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [se_logL_eq' hp1 hp2, ← hc]
  generalize Real.log (1 + c * (x / H)) = L1
  generalize Real.log (1 + x / H) = L2
  field_simp
  ring

/-- `‖w + Δ‖² = ‖w‖² + 2 Re(w̄Δ) + ‖Δ‖²` and `(2 Re(w̄Δ))² ≤ 4‖w‖²‖Δ‖²`. -/
private theorem se_norm_add (w Δ : ℂ) :
    ‖w + Δ‖ ^ 2 = ‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * Δ).re + ‖Δ‖ ^ 2 ∧
      (2 * (starRingEnd ℂ w * Δ).re) ^ 2 ≤ 4 * ‖w‖ ^ 2 * ‖Δ‖ ^ 2 := by
  constructor
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp [Complex.mul_re]
    ring
  · have h := Complex.abs_re_le_norm (starRingEnd ℂ w * Δ)
    rw [norm_mul, Complex.norm_conj] at h
    have h2 : (starRingEnd ℂ w * Δ).re ^ 2 ≤ (‖w‖ * ‖Δ‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith

end Entry

/-- (41.5): `F_H(x + l + y) ≤ F_H(x) + l F_H'(x) + y L((x + y)/H) + Cy` with
`x = |w|²`, `y = |Δ|²`, `l = 2 Re(w̄Δ)`. -/
theorem entry_taylor : ∃ C : ℝ, 0 < C ∧ ∀ A H : ℝ, 0 < A → 0 < H → ∀ w Δ : ℂ,
    entryF A H (‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * Δ).re + ‖Δ‖ ^ 2) ≤
      entryF A H (‖w‖ ^ 2) + 2 * (starRingEnd ℂ w * Δ).re * deriv (entryF A H) (‖w‖ ^ 2) +
        ‖Δ‖ ^ 2 * logL A ((‖w‖ ^ 2 + ‖Δ‖ ^ 2) / H) + C * ‖Δ‖ ^ 2 := by
  refine ⟨100, by norm_num, fun A H hA hH w Δ => ?_⟩
  obtain ⟨-, hl⟩ := se_norm_add w Δ
  set a := ‖w‖ ^ 2 with ha
  set y := ‖Δ‖ ^ 2 with hy
  set l := 2 * (starRingEnd ℂ w * Δ).re with hl'
  have hy0 : 0 ≤ y := by positivity
  rcases eq_or_ne w 0 with rfl | hw
  · have ha0 : a = 0 := by rw [ha]; simp
    have hl0 : l = 0 := by rw [hl']; simp
    rw [ha0, hl0]
    simp only [entryF, zero_add, add_zero, zero_mul, zero_div]
    nlinarith
  have hapos : 0 < a := by rw [ha]; have := norm_pos_iff.2 hw; positivity
  rw [(se_hasDerivAt hA.le hH hapos.le).deriv]
  have hl2 : (l / H) ^ 2 ≤ 4 * (a / H) * (y / H) := by
    rw [div_pow, show 4 * (a / H) * (y / H) = 4 * a * y / H ^ 2 by ring]
    exact div_le_div_of_nonneg_right hl (by positivity)
  have key := se_core hA (div_pos hapos hH) (div_nonneg hy0 hH.le) hl2
  rw [show a / H + l / H + y / H = (a + l + y) / H by ring,
    show a / H + y / H = (a + y) / H by ring] at key
  have key2 := mul_le_mul_of_nonneg_left key hH.le
  unfold entryF
  set Lb := logL A ((a + l + y) / H)
  set La := logL A (a / H)
  set Lm := logL A ((a + y) / H)
  set lam := 1 / (1 + a / H) - 1 / (1 + (1 + A) * (a / H))
  have e1 : H * ((a + l + y) / H * Lb) = (a + l + y) * Lb := by field_simp
  have e2 : H * (a / H * La + l / H * (La + lam) + y / H * Lm + 100 * (y / H)) =
      a * La + l * (La + lam) + y * Lm + 100 * y := by field_simp
  rw [e1, e2] at key2
  linarith

/-! The law of the closing phase and the logarithm of the factor `H = 1 − 2 Re(Uv)` of (41.2):
`H > 0` almost surely and `log² H` is integrable under the cutoff law, as needed for
(41.4) [eq:SH6]. -/

section Phase

open ComplexConjugate

section Haar

/-- Under the Cauchy law of scale `β`, the average of `F(z)`, `z = (y + iβ)/(y − iβ)`, is the
circle average of `F` (§37.2.2). -/
private theorem se_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : ℝ}
    (hβ : 0 < β) (F : ℂ → E) :
    ∫ y, F (closePhase β y) ∂(cauchyMeasure 0 β.toNNReal) = Real.circleAverage F 0 1 := by
  rw [haar_closePhase_integral hβ, Real.circleAverage_def]
  congr 2
  ext θ
  simp [circleMap]

/-- The phase `z = (y + iβ)/(y − iβ)` is injective in `y`. -/
private theorem se_closePhase_inj {β : ℝ} (hβ : 0 < β) : Function.Injective (closePhase β) := by
  intro y₁ y₂ h
  have hne : ∀ y : ℝ, ((y : ℂ) - β * Complex.I) ≠ 0 := by
    intro y h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  rw [closePhase, closePhase, div_eq_div_iff (hne y₁) (hne y₂)] at h
  have h2 := congrArg Complex.im h
  simp only [mul_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, zero_add, sub_re, zero_sub, sub_im] at h2
  have : β * (y₂ - y₁) = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · linarith
  · linarith

/-- A single phase value is a null event under the Cauchy law. -/
private theorem se_null {β : ℝ} (hβ : 0 < β) (z₀ : ℂ) :
    ∀ᵐ y ∂(cauchyMeasure 0 β.toNNReal), closePhase β y ≠ z₀ := by
  have hβ0 : β.toNNReal ≠ 0 := by simpa using hβ
  have hsub : (closePhase β ⁻¹' {z₀}).Subsingleton := by
    intro y₁ h₁ y₂ h₂
    exact se_closePhase_inj hβ (h₁.trans h₂.symm)
  have h0 : volume (closePhase β ⁻¹' {z₀}) = 0 := hsub.countable.measure_zero _
  rw [cauchyMeasure_of_scale_ne_zero 0 hβ0]
  have := withDensity_absolutelyContinuous (μ := volume) (cauchyPDF 0 β.toNNReal) h0
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact this

/-- The Cauchy law of scale `β` gives mass at least `1/2` to `[-t, t]` when `t ≥ β`. -/
private theorem se_cauchy_Icc {β t : ℝ} (hβ : 0 < β) (ht : β ≤ t) :
    ENNReal.ofReal (1 / 2) ≤ cauchyMeasure 0 β.toNNReal (Set.Icc (-t) t) := by
  have hβ0 : β.toNNReal ≠ 0 := by simpa using hβ
  have hcoe : ((β.toNNReal : ℝ≥0) : ℝ) = β := Real.coe_toNNReal _ hβ.le
  rw [cauchyMeasure_of_scale_ne_zero 0 hβ0, withDensity_apply _ measurableSet_Icc]
  simp only [cauchyPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal 0).integrableOn
    (ae_of_all _ fun y => (cauchyPDF_pos 0 hβ0 y).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y => Real.pi⁻¹ * Real.arctan (y / β))
      (cauchyPDFReal 0 β.toNNReal x) x := by
    intro x
    have h := ((Real.hasDerivAt_arctan (x / β)).comp x
      ((hasDerivAt_id x).div_const β)).const_mul Real.pi⁻¹
    refine h.congr_deriv ?_
    rw [cauchyPDFReal_def, hcoe]
    simp only [sub_zero]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (integrable_cauchyPDFReal 0).intervalIntegrable]
  have h1 : 1 ≤ t / β := by rw [le_div_iff₀ hβ]; linarith
  have h2 : Real.pi / 4 ≤ Real.arctan (t / β) := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1
  simp only [neg_div, Real.arctan_neg]
  have hπ := Real.pi_pos
  rw [show Real.pi⁻¹ * Real.arctan (t / β) - Real.pi⁻¹ * -Real.arctan (t / β) =
    2 * Real.arctan (t / β) / Real.pi by field_simp; ring, le_div_iff₀ hπ]
  linarith

end Haar

section Law

variable {χ : ℝ → ℝ}

/-- A shift cutoff of (37.3) [ph:shift] takes values in `[0, 1]`. -/
private theorem se_chi_mem (hχ : IsShiftCutoff χ) (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 := by
  have hz : ∀ y, 1 < |y| → χ y = 0 := hχ.2.2.2.2
  have habs : χ |y| = χ y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hχ.1]
  rw [← habs]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have ha : |y| ∈ Set.Ici (0 : ℝ) := abs_nonneg y
  have h2 : |y| + 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; positivity
  constructor
  · have := hχ.2.2.1 ha h2 (by linarith)
    rw [hz _ (by rw [abs_of_nonneg (by simp only [Set.mem_Ici] at h2; exact h2)]; linarith
      [abs_nonneg y])] at this
    exact this
  · have := hχ.2.2.1 h0 ha (abs_nonneg y)
    rwa [hχ.2.2.2.1 0 (by norm_num)] at this

/-- Under `β/Λ ≤ 1/2` the law `ν` of (37.3) is a probability measure dominated by twice the
Cauchy law of scale `β`. -/
private theorem se_dom (hχ : IsShiftCutoff χ) {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (hw : β / Λ ≤ 1 / 2) :
    IsProbabilityMeasure (shiftLaw χ Λ β.toNNReal) ∧
      shiftLaw χ Λ β.toNNReal ≤ (2 : ℝ≥0∞) • cauchyMeasure 0 β.toNNReal := by
  set κ := cauchyMeasure 0 β.toNNReal with hκ
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (χ (y / Λ)) with hf
  set W := κ.withDensity f with hW
  have hWle : ∀ s, W s ≤ κ s := by
    intro s
    rw [hW, withDensity_apply' f s]
    calc ∫⁻ y in s, f y ∂κ ≤ ∫⁻ _ in s, 1 ∂κ := by
          refine lintegral_mono fun y => ?_
          rw [hf, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (se_chi_mem hχ _).2
      _ = κ s := by simp
  have hhalf : β ≤ Λ / 2 := by
    rw [div_le_iff₀ hΛ] at hw; linarith
  have hWge : ENNReal.ofReal (1 / 2) ≤ W Set.univ := by
    calc ENNReal.ofReal (1 / 2) ≤ κ (Set.Icc (-(Λ / 2)) (Λ / 2)) := se_cauchy_Icc hβ hhalf
      _ = W (Set.Icc (-(Λ / 2)) (Λ / 2)) := by
          rw [hW, withDensity_apply _ measurableSet_Icc,
            setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) (fun y hy => by
              simp only [hf]
              rw [hχ.2.2.2.1 (y / Λ) (by
                rw [abs_div, abs_of_pos hΛ, div_le_iff₀ hΛ]
                have := abs_le.2 ⟨hy.1, hy.2⟩
                linarith), ENNReal.ofReal_one])]
          simp
      _ ≤ W Set.univ := measure_mono (Set.subset_univ _)
  have hne : W Set.univ ≠ 0 := by
    intro h; rw [h] at hWge; simp at hWge
  have hnt : W Set.univ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hWle Set.univ)
  have hshift : shiftLaw χ Λ β.toNNReal = (W Set.univ)⁻¹ • W := rfl
  refine ⟨⟨?_⟩, ?_⟩
  · rw [hshift, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne hnt
  · rw [hshift, Measure.le_iff]
    intro s _
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    have hinv : (W Set.univ)⁻¹ ≤ 2 := by
      rw [ENNReal.inv_le_iff_inv_le]
      calc (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
        _ ≤ W Set.univ := hWge
    exact mul_le_mul' hinv (hWle s)

end Law

section Domination

variable {ν κ : Measure ℝ}

/-- Integrability passes from `κ` to `ν ≤ 2κ`. -/
private theorem se_int_dom (h : ν ≤ (2 : ℝ≥0∞) • κ) {f : ℝ → ℝ} (hf : Integrable f κ) :
    Integrable f ν :=
  (hf.smul_measure (by simp)).mono_measure h

/-- Almost sure statements pass from `κ` to `ν ≤ 2κ`. -/
private theorem se_ae_dom (h : ν ≤ (2 : ℝ≥0∞) • κ) {p : ℝ → Prop} (hp : ∀ᵐ y ∂κ, p y) :
    ∀ᵐ y ∂ν, p y :=
  (Measure.absolutelyContinuous_of_le_smul h).ae_le hp

end Domination

section Circle

/-- A function continuous on the unit circle, composed with the phase, is integrable under the
Cauchy law. -/
private theorem se_int_cont {E : Type*} [NormedAddCommGroup E] {β : ℝ} (hβ : 0 < β) {F : ℂ → E}
    (hF : ContinuousOn F (Metric.sphere 0 1))
    (hm : AEStronglyMeasurable (fun y => F (closePhase β y)) (cauchyMeasure 0 β.toNNReal)) :
    Integrable (fun y => F (closePhase β y)) (cauchyMeasure 0 β.toNNReal) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hF
  exact Integrable.of_bound hm M (ae_of_all _ fun y => hM _ (by simp [norm_closePhase hβ y]))

/-- On the unit circle, `|1 − cz| = |z − c̄|`. -/
private theorem se_norm_one_sub {c z : ℂ} (hz : ‖z‖ = 1) : ‖1 - c * z‖ = ‖z - conj c‖ := by
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have h : 1 - c * z = z * (conj z - c) := by
    rw [mul_sub, hzz]; ring
  rw [h, norm_mul, hz, one_mul, ← Complex.norm_conj]
  simp

/-- `Re(1 − az) > 0` for `|a| < 1`, `|z| ≤ 1`. -/
private theorem se_re_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < (1 - a * z).re := by
  have h1 : (a * z).re ≤ ‖a * z‖ := Complex.re_le_norm _
  have h2 : ‖a * z‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg z]
  simp only [sub_re, one_re]
  linarith

/-- The variance step of (41.4) for `|c| < 1`: with `g = log(1 − cz) − log(1 − bz)`, the
holomorphic `g²` has circle average `g(0)² = 0`, so `𝖤(Re g)² = 𝖤(Im g)²`, and
`|Im g| ≤ min(π, 3|c − b||γ_b|/2)` gives `𝖤(log|1 − cz| − log|1 − bz|)² ≤ 8π²|c − b|`. -/
private theorem se_var_strict {β : ℝ} (hβ : 0 < β) {b c : ℂ} (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hcb : 2 * ‖c - b‖ ≤ 1) :
    Integrable (fun y => (Real.log ‖1 - c * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) (cauchyMeasure 0 β.toNNReal) ∧
    ∫ y, (Real.log ‖1 - c * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖) ^ 2
      ∂(cauchyMeasure 0 β.toNNReal) ≤ 8 * Real.pi ^ 2 * ‖c - b‖ := by
  set κ := cauchyMeasure 0 β.toNNReal with hκ
  set g : ℂ → ℂ := fun z => Complex.log (1 - c * z) - Complex.log (1 - b * z) with hg
  have hdg : DifferentiableOn ℂ g (Metric.closedBall 0 1) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.sub
    · exact DifferentiableAt.clog (by fun_prop) (mem_slitPlane_iff.2 (Or.inl (se_re_pos hc hz')))
    · exact DifferentiableAt.clog (by fun_prop) (mem_slitPlane_iff.2 (Or.inl (se_re_pos hb hz')))
  have hdg2 : DifferentiableOn ℂ (fun z => g z ^ 2) (Metric.closedBall 0 1) := hdg.pow 2
  have hmean : Real.circleAverage (fun z => g z ^ 2) 0 1 = 0 := by
    have h := (hdg2.diffContOnCl_ball (c := (0 : ℂ)) (R := |1|) (by simp)).circleAverage
    rw [h]
    simp [hg]
  have hcont : ContinuousOn g (Metric.sphere 0 1) :=
    hdg.continuousOn.mono Metric.sphere_subset_closedBall
  have hmg : Measurable g := by rw [hg]; fun_prop
  have hmz : Measurable (closePhase β) := by unfold closePhase; fun_prop
  have hint2 : Integrable (fun y => g (closePhase β y) ^ 2) κ :=
    se_int_cont hβ (hdg2.continuousOn.mono Metric.sphere_subset_closedBall)
      ((hmg.pow_const 2).comp hmz).aestronglyMeasurable
  have hintre : Integrable (fun y => (g (closePhase β y)).re ^ 2) κ :=
    se_int_cont hβ (F := fun z => (g z).re ^ 2)
      ((Complex.continuous_re.comp_continuousOn hcont).pow 2)
      (((Complex.measurable_re.comp hmg).pow_const 2).comp hmz).aestronglyMeasurable
  have hintim : Integrable (fun y => (g (closePhase β y)).im ^ 2) κ :=
    se_int_cont hβ (F := fun z => (g z).im ^ 2)
      ((Complex.continuous_im.comp_continuousOn hcont).pow 2)
      (((Complex.measurable_im.comp hmg).pow_const 2).comp hmz).aestronglyMeasurable
  have hEre : ∫ y, (g (closePhase β y)).re ^ 2 ∂κ = ∫ y, (g (closePhase β y)).im ^ 2 ∂κ := by
    have h0 : ∫ y, (g (closePhase β y) ^ 2).re ∂κ = 0 := by
      have h := integral_re hint2
      rw [show (∫ y, (g (closePhase β y) ^ 2).re ∂κ) = (∫ y, g (closePhase β y) ^ 2 ∂κ).re
        from h, se_haar hβ (fun z => g z ^ 2), hmean, zero_re]
    have h1 : ∀ y, (g (closePhase β y) ^ 2).re =
        (g (closePhase β y)).re ^ 2 - (g (closePhase β y)).im ^ 2 := by
      intro y; simp only [sq, mul_re]
    simp only [h1] at h0
    rw [integral_sub hintre hintim] at h0
    linarith
  have hre_eq : ∀ y, (g (closePhase β y)).re =
      Real.log ‖1 - c * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖ := by
    intro y; simp [hg, Complex.log_re]
  set e := ‖c - b‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  set r : ℝ := 1 - 2 * e with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hrb : ‖(r : ℂ) * b‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg b]
  have hpt : ∀ z : ℂ, ‖z‖ = 1 →
      (g z).im ^ 2 ≤ 16 * Real.pi ^ 2 * e ^ 2 * ‖closeGamma ((r : ℂ) * b) z‖ ^ 2 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := hz.le
    have hne : ∀ a : ℂ, ‖a‖ < 1 → 1 - a * z ≠ 0 := by
      intro a ha h
      have := se_re_pos ha hz1
      rw [h] at this
      simp at this
    have hN := hne c hc
    have hD := hne b hb
    have hn := hne _ hrb
    set u := (c - b) * z / (1 - b * z) with hu
    have hexp : Complex.exp (g z) = 1 + -u := by
      simp only [hg]
      rw [Complex.exp_sub, Complex.exp_log hN, Complex.exp_log hD, hu]
      have hD' : 1 - z * b ≠ 0 := by rwa [mul_comm]
      field_simp
      ring
    have him : |(g z).im| < Real.pi := by
      have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (se_re_pos hc hz1))
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (se_re_pos hb hz1))
      simp only [hg, sub_im, Complex.log_im]
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
    have hgz : g z = Complex.log (1 + -u) := by
      rw [← hexp, Complex.log_exp (by linarith [(abs_lt.1 him).1])
        (by linarith [(abs_lt.1 him).2])]
    have hdpos : 0 < ‖1 - b * z‖ := norm_pos_iff.2 hD
    have hnpos : 0 < ‖1 - (r : ℂ) * b * z‖ := norm_pos_iff.2 hn
    have hnu : ‖u‖ * ‖1 - b * z‖ = e := by
      rw [hu, norm_div, norm_mul, hz, mul_one, div_mul_cancel₀ _ hdpos.ne']
    have hgam : ‖closeGamma ((r : ℂ) * b) z‖ = 1 / ‖1 - (r : ℂ) * b * z‖ := by
      rw [closeGamma, norm_div, hz]
    have hnle : ‖1 - (r : ℂ) * b * z‖ ≤ ‖1 - b * z‖ + 2 * e := by
      have h1 : 1 - (r : ℂ) * b * z = (1 - b * z) + ((1 - r : ℝ) : ℂ) * (b * z) := by
        push_cast; ring
      have h2 : 1 - r = 2 * e := by rw [hr]; ring
      rw [h1]
      calc _ ≤ ‖1 - b * z‖ + ‖((1 - r : ℝ) : ℂ) * (b * z)‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, hz,
            mul_one, h2]
          nlinarith [norm_nonneg b]
    have key : (g z).im ^ 2 * ‖1 - (r : ℂ) * b * z‖ ^ 2 ≤ 16 * Real.pi ^ 2 * e ^ 2 := by
      have hπ3 : 3 < Real.pi := Real.pi_gt_three
      by_cases hcase : ‖u‖ ≤ 1 / 2
      · have hlog : ‖Complex.log (1 + -u)‖ ≤ 3 / 2 * ‖-u‖ :=
          Complex.norm_log_one_add_half_le_self (by rwa [norm_neg])
        rw [norm_neg] at hlog
        have hi : |(g z).im| ≤ 3 / 2 * ‖u‖ := (Complex.abs_im_le_norm _).trans (hgz ▸ hlog)
        have h1 : |(g z).im| * ‖1 - b * z‖ ≤ 3 / 2 * e := by
          rw [← hnu]; nlinarith [abs_nonneg (g z).im]
        have h2 : e ≤ ‖1 - b * z‖ / 2 := by rw [← hnu]; nlinarith [norm_nonneg u]
        have h3 : ‖1 - (r : ℂ) * b * z‖ ≤ 2 * ‖1 - b * z‖ := by linarith
        calc (g z).im ^ 2 * ‖1 - (r : ℂ) * b * z‖ ^ 2
            ≤ (g z).im ^ 2 * (2 * ‖1 - b * z‖) ^ 2 := by gcongr
          _ = 4 * (|(g z).im| * ‖1 - b * z‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
          _ ≤ 4 * (3 / 2 * e) ^ 2 := by gcongr
          _ ≤ 16 * Real.pi ^ 2 * e ^ 2 := by
              have hπ2 : 9 < Real.pi ^ 2 := by nlinarith
              nlinarith [sq_nonneg e]
      · push Not at hcase
        have h2 : ‖1 - b * z‖ < 2 * e := by rw [← hnu]; nlinarith
        have h3 : ‖1 - (r : ℂ) * b * z‖ ≤ 4 * e := by linarith
        have hi : (g z).im ^ 2 ≤ Real.pi ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him.le 2
        calc _ ≤ Real.pi ^ 2 * (4 * e) ^ 2 :=
              mul_le_mul hi (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity)
                (by positivity)
          _ = 16 * Real.pi ^ 2 * e ^ 2 := by ring
    rw [hgam, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    exact key
  have hap : closeAperture ((r : ℂ) * b) = 1 - r ^ 2 * ‖b‖ ^ 2 := by
    rw [closeAperture, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow]
  have hap_pos : 0 < closeAperture ((r : ℂ) * b) := by
    rw [closeAperture]; nlinarith [norm_nonneg ((r : ℂ) * b)]
  have hap_ge : 2 * e ≤ closeAperture ((r : ℂ) * b) := by
    rw [hap]
    have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
    nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg r)]
  have hgsq := cauchy_gamma_sq hβ hrb
  have hgint : Integrable (fun y => ‖closeGamma ((r : ℂ) * b) (closePhase β y)‖ ^ 2) κ := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hgsq]
    exact (one_div_pos.2 hap_pos).ne'
  have hfun : (fun y => (Real.log ‖1 - c * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) = fun y => (g (closePhase β y)).re ^ 2 := by
    funext y; rw [hre_eq]
  rw [hfun]
  refine ⟨hintre, ?_⟩
  rw [hEre]
  calc ∫ y, (g (closePhase β y)).im ^ 2 ∂κ
      ≤ ∫ y, 16 * Real.pi ^ 2 * e ^ 2 * ‖closeGamma ((r : ℂ) * b) (closePhase β y)‖ ^ 2 ∂κ :=
        integral_mono hintim (hgint.const_mul _) fun y => hpt _ (norm_closePhase hβ y)
    _ = 16 * Real.pi ^ 2 * e ^ 2 * (1 / closeAperture ((r : ℂ) * b)) := by
        rw [integral_const_mul, hgsq]
    _ ≤ 8 * Real.pi ^ 2 * e := by
        rw [mul_one_div, div_le_iff₀ hap_pos]
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Real.pi) he0) (sub_nonneg.2 hap_ge)]

/-- Fatou's lemma: an a.e. limit of nonnegative integrable functions whose integrals are at most
`B` is integrable, with integral at most `B`. -/
private theorem se_fatou {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hF0 : ∀ n y, 0 ≤ F n y) (hFB : ∀ n, ∫ y, F n y ∂μ ≤ B)
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ y, 0 ≤ f y)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (f y))) :
    Integrable f μ ∧ ∫ y, f y ∂μ ≤ B := by
  have hB : 0 ≤ B := (integral_nonneg (hF0 0)).trans (hFB 0)
  have hlin : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ ENNReal.ofReal B := by
    calc ∫⁻ y, ENNReal.ofReal (f y) ∂μ
        = ∫⁻ y, liminf (fun n => ENNReal.ofReal (F n y)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with y hy
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hy).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y) ∂μ) atTop :=
          lintegral_liminf_le' fun n => (hF n).aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (ae_of_all _ (hF0 n))]
          exact ENNReal.ofReal_le_ofReal (hFB n)
  have hfi : Integrable f μ :=
    ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf]
  exact ENNReal.toReal_le_of_le_ofReal hB hlin

/-- The variance step of (41.4) for `|ξ| ≤ 1`, by Fatou from `rξ`, `r ↑ 1`:
`𝖤(log|1 − ξz| − log|1 − bz|)² ≤ 16π²|ξ − b|`. -/
private theorem se_var {β : ℝ} (hβ : 0 < β) {b ξ : ℂ} (hb : ‖b‖ < 1) (hξ : ‖ξ‖ ≤ 1)
    (hξb : 4 * ‖ξ - b‖ ≤ 1) :
    Integrable (fun y => (Real.log ‖1 - ξ * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) (cauchyMeasure 0 β.toNNReal) ∧
    ∫ y, (Real.log ‖1 - ξ * closePhase β y‖ - Real.log ‖1 - b * closePhase β y‖) ^ 2
      ∂(cauchyMeasure 0 β.toNNReal) ≤ 16 * Real.pi ^ 2 * ‖ξ - b‖ := by
  rcases eq_or_ne ξ b with h | h
  · subst h
    simp
  set δ := ‖ξ - b‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 h)
  set r : ℕ → ℝ := fun n => 1 - δ / (n + 2) with hr
  have hr0 : ∀ n, 0 ≤ r n := by
    intro n
    have : δ / (n + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [hr]; linarith
  have hr1 : ∀ n, r n < 1 := by intro n; simp only [hr]; have : 0 < δ / (n + 2) := by positivity
                                linarith
  have hrδ : ∀ n, 1 - r n ≤ δ := by
    intro n
    simp only [hr, sub_sub_cancel]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]
  have hξn : ∀ n, ‖(r n : ℂ) * ξ‖ < 1 := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 n)]
    nlinarith [hr1 n, norm_nonneg ξ, hr0 n]
  have hξnb : ∀ n, ‖(r n : ℂ) * ξ - b‖ ≤ 2 * δ := by
    intro n
    have h1 : (r n : ℂ) * ξ - b = (ξ - b) - ((1 - r n : ℝ) : ℂ) * ξ := by push_cast; ring
    rw [h1]
    calc _ ≤ ‖ξ - b‖ + ‖((1 - r n : ℝ) : ℂ) * ξ‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1 n])]
        nlinarith [hrδ n, norm_nonneg ξ, hr1 n]
  have hstrict := fun n => se_var_strict hβ hb (hξn n) (by linarith [hξnb n])
  have hrt : Tendsto r atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := δ)).div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [hr] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine se_fatou (F := fun n y => (Real.log ‖1 - (r n : ℂ) * ξ * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) (fun n => (hstrict n).1) (fun n y => sq_nonneg _)
    (fun n => (hstrict n).2.trans (by nlinarith [hξnb n, Real.pi_pos]))
    (by unfold closePhase; fun_prop) (fun y => sq_nonneg _) ?_
  filter_upwards [se_null hβ ξ⁻¹] with y hy
  have hne : 1 - ξ * closePhase β y ≠ 0 := by
    intro h0
    apply hy
    have h1 : ξ * closePhase β y = 1 := by linear_combination -h0
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at h1
    field_simp
    linear_combination h1
  have hc : ContinuousAt (fun t : ℝ => (Real.log ‖1 - (t : ℂ) * ξ * closePhase β y‖ -
      Real.log ‖1 - b * closePhase β y‖) ^ 2) 1 := by
    refine ContinuousAt.pow (ContinuousAt.sub (ContinuousAt.log ?_ ?_) continuousAt_const) 2
    · fun_prop
    · simpa using hne
  have := hc.tendsto.comp hrt
  simp only [Complex.ofReal_one, one_mul] at this
  exact this

end Circle

section Poisson

/-- `ϖ > 0` for `|b| < 1`. -/
private theorem se_aperture_pos {b : ℂ} (hb : ‖b‖ < 1) : 0 < closeAperture b := by
  rw [closeAperture]; nlinarith [norm_nonneg b]

/-- `ϖ = 1 − b b̄` in `ℂ`. -/
private theorem se_aperture_c (b : ℂ) : (closeAperture b : ℂ) = 1 - b * conj b := by
  rw [Complex.mul_conj, closeAperture, Complex.normSq_eq_norm_sq]; push_cast; ring

/-- `1 − bz ≠ 0` for `|b| < 1`, `|z| ≤ 1`. -/
private theorem se_one_sub_ne {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - b * z ≠ 0 := by
  intro h; have := se_re_pos hb hz; rw [h] at this; simp at this

/-- `U (1 − bz) = ϖ z`. -/
private theorem se_U_mul {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) :
    closeU b z * (1 - b * z) = (closeAperture b : ℂ) * z := by
  rw [closeU, closeGamma, mul_assoc, div_mul_cancel₀ _ (se_one_sub_ne hb hz)]

end Poisson

section Algebra

/-- `|z| = 1` in coordinates. -/
private theorem se_sq_one {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith


/-- The numerator of `H` on the circle: `H |1 − bz|² = A − 2 Re(wz)` with `w = b + ϖv` and
`A = 1 + |w|² − ϖ²|v|²`. -/
private theorem se_H_mul {b z v : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 =
      (1 + ‖b + (closeAperture b : ℂ) * v‖ ^ 2 - closeAperture b ^ 2 * ‖v‖ ^ 2) -
        2 * ((b + (closeAperture b : ℂ) * v) * z).re := by
  set ϖ := closeAperture b with hϖ
  have hUD := se_U_mul (z := z) hb hz.le
  have hre : (closeU b z * v).re * ‖1 - b * z‖ ^ 2 =
      ((ϖ : ℂ) * z * v * conj (1 - b * z)).re := by
    have : (ϖ : ℂ) * z * v * conj (1 - b * z) =
        closeU b z * v * ((1 - b * z) * conj (1 - b * z)) := by
      rw [← hUD]; ring
    rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
  have hz2 := se_sq_one hz
  rw [sub_mul, one_mul, mul_assoc, hre]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (b.re * b.re + b.im * b.im + 2 * ϖ * (v.re * b.re + v.im * b.im)) * hz2

/-- The Möbius variable `ζ = U − b̄ = (z − b̄)/(1 − bz)`: `ζ(1 − bz) = z − b̄`, `|ζ| = 1`. -/
private theorem se_zeta {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) :
    (closeU b z - conj b) * (1 - b * z) = z - conj b ∧ ‖closeU b z - conj b‖ = 1 := by
  have hUD := se_U_mul (z := z) hb hz.le
  have h1 : (closeU b z - conj b) * (1 - b * z) = z - conj b := by
    rw [sub_mul, hUD, se_aperture_c]; ring
  refine ⟨h1, ?_⟩
  have hn : ‖1 - b * z‖ ≠ 0 := norm_ne_zero_iff.2 (se_one_sub_ne hb hz.le)
  have h2 := congrArg norm h1
  rw [norm_mul, ← se_norm_one_sub hz] at h2
  exact mul_right_cancel₀ hn (h2.trans (one_mul _).symm)

/-- The factorization behind the first line of (41.4) when `|v| > 1/8`: there are `a ∈ [27/32, 1]`
with `1 − a ≤ 5ϖ|v|` and `|ξ| ≤ 1` with `|ξ − b| ≤ 8ϖ|v|` such that
`H(z)|1 − bz|² = a|1 − ξz|²` on the circle. -/
private theorem se_factor {b v : ℂ} (hb : ‖b‖ < 1) (hv : 1 / 8 < ‖v‖)
    (hϖv : closeAperture b * ‖v‖ ≤ 1 / 32)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) :
    ∃ a : ℝ, ∃ ξ : ℂ, 27 / 32 ≤ a ∧ a ≤ 1 ∧ 1 - a ≤ 5 * closeAperture b * ‖v‖ ∧ ‖ξ‖ ≤ 1 ∧
      ‖ξ - b‖ ≤ 8 * closeAperture b * ‖v‖ ∧ ∀ z : ℂ, ‖z‖ = 1 →
        (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 = a * ‖1 - ξ * z‖ ^ 2 := by
  have hϖ := se_aperture_pos hb
  set ϖ := closeAperture b with hϖdef
  have hv0 : 0 < ‖v‖ := by linarith
  have hϖ8 : ϖ < 8 * (ϖ * ‖v‖) := by nlinarith
  have hb2 : ‖b‖ ^ 2 = 1 - ϖ := by rw [hϖdef, closeAperture]; ring
  set w : ℂ := b + (ϖ : ℂ) * v with hw
  set W := ‖w‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg _
  set A := 1 + W ^ 2 - ϖ ^ 2 * ‖v‖ ^ 2 with hA
  have hHmul : ∀ z : ℂ, ‖z‖ = 1 →
      (1 - 2 * (closeU b z * v).re) * ‖1 - b * z‖ ^ 2 = A - 2 * (w * z).re :=
    fun z hz => se_H_mul hb hz
  have hs : ϖ * ‖v‖ ≤ 1 / 32 := hϖv
  have hs0 : 0 ≤ ϖ * ‖v‖ := by positivity
  have hAW : 2 * W ≤ A := by
    rcases eq_or_ne w 0 with h0 | h0
    · have : W = 0 := by rw [hW, h0, norm_zero]
      rw [hA, this]; nlinarith
    · have hWpos : 0 < W := norm_pos_iff.2 h0
      have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hWpos.ne'
      set z₀ : ℂ := conj w / (W : ℂ) with hz₀
      have hz₀n : ‖z₀‖ = 1 := by
        rw [hz₀, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hW0,
          div_self hWpos.ne']
      have hwz : (w * z₀).re = W := by
        have : w * z₀ = ((W ^ 2 / W : ℝ) : ℂ) := by
          rw [hz₀, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [this, Complex.ofReal_re]; field_simp
      have h1 := hHmul z₀ hz₀n
      have h2 := mul_nonneg (hH z₀ hz₀n) (sq_nonneg ‖1 - b * z₀‖)
      rw [h1, hwz] at h2
      linarith
  have hdisc : 0 ≤ A ^ 2 - 4 * W ^ 2 := by nlinarith
  set sq := Real.sqrt (A ^ 2 - 4 * W ^ 2) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsq2 : sq ^ 2 = A ^ 2 - 4 * W ^ 2 := Real.sq_sqrt hdisc
  set a := (A + sq) / 2 with ha
  have hroot : a ^ 2 + W ^ 2 = A * a := by rw [ha]; nlinarith [hsq2]
  have haW : W ≤ a := by rw [ha]; linarith
  have hWlow : (‖b‖ - ϖ * ‖v‖) ^ 2 ≤ W ^ 2 := by
    have h := abs_norm_sub_norm_le b (-((ϖ : ℂ) * v))
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le, sub_neg_eq_add] at h
    rw [← sq_abs (‖b‖ - ϖ * ‖v‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hAlow : 2 - ϖ - 2 * (ϖ * ‖v‖) ≤ A := by
    rw [hA]; nlinarith [norm_nonneg b]
  have halow : 1 - 5 * (ϖ * ‖v‖) ≤ a := by rw [ha]; linarith
  have hWup : W ≤ ‖b‖ + ϖ * ‖v‖ := by
    rw [hW, hw]
    calc ‖b + (ϖ : ℂ) * v‖ ≤ ‖b‖ + ‖(ϖ : ℂ) * v‖ := norm_add_le _ _
      _ = ‖b‖ + ϖ * ‖v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
  have hW1 : W ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : (W - 1) ^ 2 ≥ (ϖ * ‖v‖) ^ 2 := by nlinarith
    have h2 : ϖ * ‖v‖ ≤ W - 1 := by nlinarith
    linarith
  have ha1 : a ≤ 1 := by
    have h2A : A ≤ 2 := by rw [hA]; nlinarith
    have : sq ≤ 2 - A := by nlinarith
    rw [ha]; linarith
  have ha27 : 27 / 32 ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  clear_value sq a A W
  refine ⟨a, w / a, ha27, ha1, by linarith, ?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hapos.le, div_le_one hapos, ← hW]
    exact haW
  · have h1 : w / a - b = (((1 - a : ℝ) : ℂ) * b + (ϖ : ℂ) * v) / a := by
      rw [hw]; field_simp; push_cast; ring
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hapos.le, div_le_iff₀ hapos]
    calc ‖((1 - a : ℝ) : ℂ) * b + (ϖ : ℂ) * v‖ ≤ ‖((1 - a : ℝ) : ℂ) * b‖ + ‖(ϖ : ℂ) * v‖ :=
          norm_add_le _ _
      _ = (1 - a) * ‖b‖ + ϖ * ‖v‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hϖ.le]
      _ ≤ 8 * ϖ * ‖v‖ * a := by nlinarith [norm_nonneg b]
  · intro z hz
    rw [hHmul z hz]
    have h1 : 1 - w / a * z = ((a : ℂ) - w * z) / a := by field_simp
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hapos.le, div_pow,
      Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (w * z),
      norm_mul, hz, mul_one, map_mul]
    have h2 : ((a : ℂ) * (conj w * conj z)).re = a * (w * z).re := by
      rw [← map_mul, Complex.re_ofReal_mul, Complex.conj_re]
    rw [h2, ← hW]
    have h3 : a * ((a * a + W ^ 2 - 2 * (a * (w * z).re)) / a ^ 2) =
        (a ^ 2 + W ^ 2) / a - 2 * (w * z).re := by
      field_simp
    rw [h3, hroot, mul_div_assoc, div_self hapos.ne', mul_one]

end Algebra

section Lines

/-- `|U| ≤ 2` on the unit circle. -/
private theorem se_U_le {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ = 1) : ‖closeU b z‖ ≤ 2 := by
  have h := (se_zeta hb hz).2
  calc ‖closeU b z‖ = ‖(closeU b z - conj b) + conj b‖ := by rw [sub_add_cancel]
    _ ≤ ‖closeU b z - conj b‖ + ‖conj b‖ := norm_add_le _ _
    _ ≤ 2 := by rw [h, Complex.norm_conj]; linarith

/-- `y ↦ U(z(y))` is measurable. -/
private theorem se_meas_U (b : ℂ) (β : ℝ) : Measurable (fun y => closeU b (closePhase β y)) := by
  unfold closeU closeGamma closePhase; fun_prop

end Lines

/-- Under a probability law `ν ≤ 2κ`, for `|b| < 1`, `ϖ|v| ≤ 1/32` and `H = 1 − 2 Re(Uv) ≥ 0` on
the circle: `H > 0` almost surely and `log² H` is integrable. -/
private theorem se_logH_int {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdom : ν ≤ (2 : ℝ≥0∞) • cauchyMeasure 0 β.toNNReal) {b v : ℂ} (hb : ‖b‖ < 1)
    (hϖv : closeAperture b * ‖v‖ ≤ 1 / 32)
    (hH : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ 1 - 2 * (closeU b z * v).re) :
    (∀ᵐ y ∂ν, 0 < 1 - 2 * (closeU b (closePhase β y) * v).re) ∧
    Integrable (fun y => Real.log (1 - 2 * (closeU b (closePhase β y) * v).re) ^ 2) ν := by
  have hZ := norm_closePhase hβ
  have hUm := se_meas_U b β
  set Hf : ℝ → ℝ := fun y => 1 - 2 * (closeU b (closePhase β y) * v).re with hHf
  have hHfm : Measurable Hf :=
    measurable_const.sub (measurable_const.mul (Complex.measurable_re.comp (hUm.mul_const v)))
  have hDm : Measurable fun y => Real.log (Hf y) ^ 2 := hHfm.log.pow_const 2
  rcases le_or_gt ‖v‖ (1 / 8) with hv | hv
  · have hbd : ∀ y, 1 / 2 ≤ Hf y ∧ Hf y ≤ 3 / 2 := by
      intro y
      have h1 := (Complex.abs_re_le_norm (closeU b (closePhase β y) * v)).trans
        (norm_mul _ _).le
      have h2 := se_U_le hb (hZ y)
      have h3 : ‖closeU b (closePhase β y)‖ * ‖v‖ ≤ 1 / 4 := by
        nlinarith [norm_nonneg v, norm_nonneg (closeU b (closePhase β y))]
      have := abs_le.1 (h1.trans h3)
      simp only [hHf]; constructor <;> linarith
    refine ⟨ae_of_all _ fun y => by linarith [(hbd y).1], ?_⟩
    refine Integrable.of_bound hDm.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    obtain ⟨h1, h2⟩ := hbd y
    have hp : 0 < Hf y := by linarith
    have hu := Real.log_le_sub_one_of_pos hp
    have hl := Real.one_sub_inv_le_log_of_pos hp
    have hinv : (Hf y)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp (by norm_num)]; linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  · obtain ⟨a, ξ, ha27, ha1, -, hξ1, hξb, hfac⟩ := se_factor hb hv hϖv hH
    set κ := cauchyMeasure 0 β.toNNReal with hκ
    have hapos : 0 < a := by linarith
    set Lξ : ℝ → ℝ := fun y => Real.log ‖1 - ξ * closePhase β y‖ with hLξ
    set Lb : ℝ → ℝ := fun y => Real.log ‖1 - b * closePhase β y‖ with hLb
    have hpos : ∀ y, closePhase β y ≠ ξ⁻¹ →
        0 < Hf y ∧ Real.log (Hf y) = Real.log a + 2 * Lξ y - 2 * Lb y := by
      intro y hy
      have hD := se_one_sub_ne hb (hZ y).le
      have hN : 1 - ξ * closePhase β y ≠ 0 := by
        intro h0; apply hy
        have h1 : ξ * closePhase β y = 1 := by linear_combination -h0
        have hξ0 : ξ ≠ 0 := by rintro rfl; simp at h1
        field_simp; linear_combination h1
      have hnD : 0 < ‖1 - b * closePhase β y‖ := norm_pos_iff.2 hD
      have hnN : 0 < ‖1 - ξ * closePhase β y‖ := norm_pos_iff.2 hN
      have heq : Hf y = a * ‖1 - ξ * closePhase β y‖ ^ 2 / ‖1 - b * closePhase β y‖ ^ 2 := by
        rw [eq_div_iff (by positivity)]; exact hfac _ (hZ y)
      refine ⟨by rw [heq]; positivity, ?_⟩
      rw [heq, Real.log_div (by positivity) (by positivity),
        Real.log_mul hapos.ne' (by positivity), Real.log_pow, Real.log_pow]
      simp only [hLξ, hLb]
      push_cast; ring
    have hsq : ∀ y, Real.log (Hf y) ^ 2 ≤ 2 * Real.log a ^ 2 + 8 * (Lξ y - Lb y) ^ 2 := by
      intro y
      by_cases hy : closePhase β y = ξ⁻¹
      · have hξ0 : ξ ≠ 0 := by
          intro h; rw [h, _root_.inv_zero] at hy; have := hZ y; rw [hy, norm_zero] at this
          norm_num at this
        have hN : 1 - ξ * closePhase β y = 0 := by rw [hy, mul_inv_cancel₀ hξ0, sub_self]
        have hnD : ‖1 - b * closePhase β y‖ ^ 2 ≠ 0 := by
          have := norm_pos_iff.2 (se_one_sub_ne hb (hZ y).le); positivity
        have h0 : Hf y = 0 := by
          have h1 := hfac _ (hZ y)
          rw [hN, norm_zero] at h1
          have h2 : Hf y * ‖1 - b * closePhase β y‖ ^ 2 = 0 := by
            rw [show Hf y * ‖1 - b * closePhase β y‖ ^ 2 = a * 0 ^ 2 from h1]; ring
          exact (mul_eq_zero.1 h2).resolve_right hnD
        rw [h0, Real.log_zero]; nlinarith [sq_nonneg (Real.log a), sq_nonneg (Lξ y - Lb y)]
      · rw [(hpos y hy).2]; nlinarith [sq_nonneg (Real.log a - 2 * (Lξ y - Lb y))]
    have hnull : ∀ᵐ y ∂κ, closePhase β y ≠ ξ⁻¹ := se_null hβ ξ⁻¹
    have hξb4 : 4 * ‖ξ - b‖ ≤ 1 := by nlinarith
    obtain ⟨hDi, -⟩ := se_var hβ hb hξ1 hξb4
    have hbound : Integrable (fun y => 2 * Real.log a ^ 2 + 8 * (Lξ y - Lb y) ^ 2) κ :=
      (integrable_const _).add (hDi.const_mul 8)
    have hl2κi : Integrable (fun y => Real.log (Hf y) ^ 2) κ :=
      Integrable.mono' hbound hDm.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq y)
    refine ⟨se_ae_dom hdom ?_, se_int_dom hdom hl2κi⟩
    filter_upwards [hnull] with y hy
    exact (hpos y hy).1

end Phase


/-! Restoring `H₀ = α_i α_k` in `F_H` with `H = H₀ H_i H_k` (§41.1.3): the second order
expansion of `L` in `log H`, the change of `F_H'`, and the bound of the logarithm multiplying
`y`. -/

section Factors

/-- With `θ = a/(1 + a)`: `log(1 + a) − θ log s ≤ log(1 + a/s) ≤ log(1 + a) − θ log s + log² s`
for `a ≥ 0` and `s > 0`. -/
private theorem se_log_ratio {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    Real.log (1 + a) - a / (1 + a) * Real.log s ≤ Real.log (1 + a / s) ∧
    Real.log (1 + a / s) ≤ Real.log (1 + a) - a / (1 + a) * Real.log s + Real.log s ^ 2 := by
  set θ := a / (1 + a) with hθ
  have h1a : 0 < 1 + a := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one h1a]; linarith
  have hsplit : 1 + a / s = (1 + a) * ((1 - θ) + θ * s⁻¹) := by
    rw [hθ]; field_simp; ring
  have hpos : 0 < (1 - θ) + θ * s⁻¹ := by
    have : 0 < 1 - θ := by linarith
    positivity
  have hlog : Real.log (1 + a / s) = Real.log (1 + a) + Real.log ((1 - θ) + θ * s⁻¹) := by
    rw [hsplit, Real.log_mul h1a.ne' hpos.ne']
  rw [hlog]
  set t := Real.log s with ht
  have hsinv : s⁻¹ = Real.exp (-t) := by rw [Real.exp_neg, ht, Real.exp_log hs]
  constructor
  · have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos)
      (Set.mem_Ioi.2 (inv_pos.2 hs)) (sub_nonneg.2 hθ1.le) hθ0 (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_one, mul_zero, zero_add, Real.log_inv] at hc
    linarith
  · rw [hsinv] at hpos ⊢
    have hle : Real.log ((1 - θ) + θ * Real.exp (-t)) ≤ (1 - θ) + θ * Real.exp (-t) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    rcases le_or_gt |t| 1 with htt | htt
    · have he := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg])
      have he' : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
        have := (abs_le.1 he).2; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left he' hθ0, sq_nonneg t]
    · rcases lt_abs.1 htt with h | h
      · have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left he hθ0]
      · have he : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
        have hle2 : Real.log ((1 - θ) + θ * Real.exp (-t)) ≤ Real.log (Real.exp (-t)) :=
          Real.log_le_log hpos (by nlinarith)
        rw [Real.log_exp] at hle2
        nlinarith

/-- The first term: `x L(x/(H₀s)) ≤ x L(x/H₀) − x λ(x/H₀) log s + x log² s` for `x ≥ 0`, `H₀ > 0`,
`s > 0`, with `λ(q) = 1/(1 + q) − 1/(1 + (1 + A)q)`. -/
private theorem se_first {A x H₀ s : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : 0 < H₀) (hs : 0 < s) :
    x * logL A (x / (H₀ * s)) ≤ x * logL A (x / H₀) -
      x * (1 / (1 + x / H₀) - 1 / (1 + (1 + A) * (x / H₀))) * Real.log s +
        x * Real.log s ^ 2 := by
  set q := x / H₀ with hq
  have hq0 : 0 ≤ q := by positivity
  have hxs : x / (H₀ * s) = q / s := by rw [hq]; field_simp
  rw [hxs, se_logL_eq hA (by positivity), se_logL_eq hA hq0]
  have hcq : 0 ≤ (1 + A) * q := by positivity
  obtain ⟨-, hup⟩ := se_log_ratio hcq hs
  obtain ⟨hlow, -⟩ := se_log_ratio hq0 hs
  rw [show (1 + A) * (q / s) = (1 + A) * q / s by ring]
  have h1 : (1 + q) ≠ 0 := by positivity
  have h2 : (1 + (1 + A) * q) ≠ 0 := by positivity
  have hlam : (1 + A) * q / (1 + (1 + A) * q) - q / (1 + q) =
      1 / (1 + q) - 1 / (1 + (1 + A) * q) := by
    field_simp; ring
  have key : Real.log (1 + (1 + A) * q / s) - Real.log (1 + q / s) ≤
      Real.log (1 + (1 + A) * q) - Real.log (1 + q) -
        (1 / (1 + q) - 1 / (1 + (1 + A) * q)) * Real.log s + Real.log s ^ 2 := by
    rw [← hlam]; linarith
  have := mul_le_mul_of_nonneg_left key hx
  linarith

/-- For `u ≥ 0` and `s ≥ 1`, `log(1 + u)` and `1/(1 + u)` change by at most `log s` between
`u/s` and `u`. -/
private theorem se_lip_one {u s : ℝ} (hu : 0 ≤ u) (hs : 1 ≤ s) :
    |Real.log (1 + u / s) - Real.log (1 + u)| ≤ |Real.log s| ∧
    |1 / (1 + u / s) - 1 / (1 + u)| ≤ |Real.log s| := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 ≤ u / s := by positivity
  have hru : u / s ≤ u := div_le_self hu hs
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hs
  rw [abs_of_nonneg hlogs]
  have h1r : 0 < 1 + u / s := by linarith
  have h1u : 0 < 1 + u := by linarith
  have hsu : s * (1 + u / s) = s + u := by field_simp
  constructor
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log h1r (by linarith))),
      ← Real.log_div h1u.ne' h1r.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ h1r]
    linarith
  · have hd : 0 ≤ 1 / (1 + u / s) - 1 / (1 + u) :=
      sub_nonneg.2 (one_div_le_one_div_of_le h1r (by linarith))
    rw [abs_of_nonneg hd]
    have h2 := Real.one_sub_inv_le_log_of_pos hs0
    have hs1 : 0 ≤ 1 - s⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hs
    have h3 : 1 / (1 + u / s) - 1 / (1 + u) ≤ 1 - s⁻¹ := by
      rw [show 1 / (1 + u / s) - 1 / (1 + u) = u * (1 - s⁻¹) / ((1 + u / s) * (1 + u)) by
        field_simp; ring, div_le_iff₀ (by positivity)]
      have hu1 : u ≤ (1 + u / s) * (1 + u) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hu1 hs1]
    linarith

/-- For `u ≥ 0` and `s > 0`, `log(1 + u)` and `1/(1 + u)` change by at most `|log s|` between
`u/s` and `u`. -/
private theorem se_lip {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) :
    |Real.log (1 + u / s) - Real.log (1 + u)| ≤ |Real.log s| ∧
    |1 / (1 + u / s) - 1 / (1 + u)| ≤ |Real.log s| := by
  rcases le_total 1 s with h | h
  · exact se_lip_one hu h
  · have h' : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 h
    obtain ⟨h1, h2⟩ := se_lip_one (u := u / s) (s := s⁻¹) (by positivity) h'
    have e : u / s / s⁻¹ = u := by field_simp
    rw [e, Real.log_inv, abs_neg] at h1 h2
    exact ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩

/-- The change of `F_H'(x) = L(x/H) + λ(x/H)` when `H₀` is replaced by `H₀ s`:
`|F'_{H₀s}(x) − F'_{H₀}(x)| ≤ 4|log s|`. -/
private theorem se_deriv_diff {A x H₀ s : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : 0 < H₀)
    (hs : 0 < s) :
    |(logL A (x / (H₀ * s)) + (1 / (1 + x / (H₀ * s)) - 1 / (1 + (1 + A) * (x / (H₀ * s))))) -
      (logL A (x / H₀) + (1 / (1 + x / H₀) - 1 / (1 + (1 + A) * (x / H₀))))| ≤
      4 * |Real.log s| := by
  set q := x / H₀ with hq
  have hq0 : 0 ≤ q := by positivity
  have hcq : 0 ≤ (1 + A) * q := by positivity
  have hxs : x / (H₀ * s) = q / s := by rw [hq]; field_simp
  rw [hxs, se_logL_eq hA (by positivity), se_logL_eq hA hq0,
    show (1 + A) * (q / s) = (1 + A) * q / s by ring]
  obtain ⟨a1, a2⟩ := se_lip hcq hs
  obtain ⟨b1, b2⟩ := se_lip hq0 hs
  have := abs_le.1 a1
  have := abs_le.1 a2
  have := abs_le.1 b1
  have := abs_le.1 b2
  rw [abs_le]; constructor <;> linarith

/-- `L(Qm) ≤ L(Q) + log₊ m` for `Q ≥ 0`, `m > 0`. -/
private theorem se_logL_mul {A Q m : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hm : 0 < m) :
    logL A (Q * m) ≤ logL A Q + Real.posLog m := by
  rcases le_or_gt m 1 with h1 | h1
  · have := se_logL_mono hA (by positivity) (show Q * m ≤ Q by nlinarith)
    linarith [Real.posLog_nonneg (x := m)]
  · obtain ⟨i1, -, -⟩ := se_logL_incr hA hQ (show Q ≤ Q * m by nlinarith)
    have i2 : Real.log (1 + (1 + A) * (Q * m)) - Real.log (1 + (1 + A) * Q) ≤ Real.log m := by
      have hc : 0 < 1 + (1 + A) * Q := by positivity
      rw [← Real.log_div (by positivity) hc.ne']
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hc]; nlinarith
    have : Real.log m ≤ Real.posLog m := le_max_right 0 (Real.log m)
    linarith

/-- If `0 ≤ Q ≤ q + 5g` with `q, g ≥ 0`, then `L(Q) ≤ log(1 + A(h(q) + g)) + log 5`,
`h(q) = q/(1 + q)`. -/
private theorem se_logL_quad {A Q q g : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hg : 0 ≤ g)
    (hQq : Q ≤ q + 5 * g) :
    logL A Q ≤ Real.log (1 + A * (q / (1 + q) + g)) + Real.log 5 := by
  unfold logL
  have h1Q : 0 < 1 + Q := by linarith
  have h1q : 0 < 1 + q := by linarith
  have hh : Q / (1 + Q) ≤ q / (1 + q) + 5 * g := by
    rw [div_add' _ _ _ h1q.ne', div_le_div_iff₀ h1Q h1q]
    nlinarith [mul_nonneg hg (mul_nonneg hQ hq), mul_nonneg hg hQ, mul_nonneg hg hq]
  have hp : 0 < 1 + A * (q / (1 + q) + g) := by positivity
  rw [← Real.log_mul hp.ne' (by norm_num)]
  apply Real.log_le_log (by positivity)
  rw [mul_div_assoc]
  have := mul_le_mul_of_nonneg_left hh hA
  nlinarith [mul_nonneg hA (div_nonneg hq h1q.le), mul_nonneg hA hg]

end Factors


/-! The row sums of the new weights after one closure (41.2): the new aggregate
`B'` of a symmetric unitary `S` has `Σ_e |B'_{de}|² = ν_d α_d H_d`, so that the factors `ν` cancel
in `q'_{ik}`. -/

section Row

open ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_e ν_e f_e = Σ_e f_e − p f_j`. -/
private theorem se_nu_sum (p : ℝ) (j : ι) (f : ι → ℂ) :
    ∑ e, (closeNu p j e : ℂ) * f e = (∑ e, f e) - p * f j := by
  have h : ∀ e, (closeNu p j e : ℂ) * f e = f e - (if e = j then (p : ℂ) * f e else 0) := by
    intro e; by_cases h : e = j <;> simp [closeNu, h, sub_mul]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `B B* = −B − B*` for `B = S − 1` with `S` unitary. -/
private theorem se_BB {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (a d : ι) :
    ∑ e, (S - 1) a e * conj ((S - 1) d e) = -(S - 1) a d - conj ((S - 1) d a) := by
  have hSS : S * star S = 1 := Matrix.mem_unitaryGroup_iff.1 hS
  have hM : (S - 1) * star (S - 1) = -(S - 1) - star (S - 1) := by
    rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, hSS, mul_one, one_mul, one_mul]
    abel
  have h := congrFun (congrFun hM a) d
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply, Matrix.neg_apply,
    RCLike.star_def] at h
  simpa [Matrix.sub_apply] using h

/-- `Σ_e B_{ae} conj(B_{ae}) = α_a`. -/
private theorem se_alpha_c (S : Matrix ι ι ℂ) (a : ι) :
    ∑ e, (S - 1) a e * conj ((S - 1) a e) = (scatAlpha S a : ℂ) := by
  simp only [Complex.mul_conj', scatAlpha, scatW]
  push_cast; rfl

/-- The row sums of the new weights after the closure at `j` with phase `z`, `|z| = 1`:
`Σ_e |B'_{de}|² = ν_d α_d H_d`. -/
private theorem se_row_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (d : ι) :
    wAlpha (fun a e => ‖closeNew S p j z a e‖ ^ 2) d =
      closeNu p j d * scatAlpha S d * closeHfac S p j d (closeU (closeB0 S p j) z) := by
  obtain ⟨hent, -, hap, -, -, -⟩ := close_rank_one hS hsym hp0 hp j hσ hz
  have hnu : ∀ e, 0 ≤ closeNu p j e := by
    intro e; unfold closeNu; split_ifs <;> linarith
  have hσC : (closeRowSigma S p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ
  have hsymm : ∀ i, (S - 1) j i = (S - 1) i j := by
    intro i
    have := congrFun (congrFun hsym i) j
    simp only [Matrix.transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.one_apply, this]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hb : ‖closeB0 S p j‖ < 1 := by
    have h1 : 0 < closeAperture (closeB0 S p j) := by
      rw [hap]
      have h0 : 0 ≤ closeRowSigma S p j := by
        have hW0 : 0 ≤ scatW S j j := by unfold scatW; positivity
        have hWa : scatW S j j ≤ scatAlpha S j :=
          Finset.single_le_sum (f := fun k => scatW S j k) (fun k _ => by unfold scatW; positivity)
            (Finset.mem_univ j)
        unfold closeRowSigma; nlinarith
      exact mul_pos hp0 (lt_of_le_of_ne h0 (Ne.symm hσ))
    unfold closeAperture at h1
    nlinarith [norm_nonneg (closeB0 S p j)]
  set B := S - 1 with hB
  set U := closeU (closeB0 S p j) z with hU
  set σ := closeRowSigma S p j with hσdef
  set b₀ := closeB0 S p j with hb₀
  set K : ℂ := U * B d j / σ with hK
  have hsq : ∀ e, ‖closeNew S p j z d e‖ ^ 2 =
      closeNu p j d * (closeNu p j e * ‖B d e + K * B j e‖ ^ 2) := by
    intro e
    rw [hent, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg (hnu d) (hnu e))]
    have : B d e + U * closeC S p j d e = B d e + K * B j e := by
      simp only [closeC, hK, ← hB, ← hσdef]; ring
    rw [this]; ring
  unfold wAlpha
  simp only [hsq, ← Finset.mul_sum]
  rw [mul_assoc]
  congr 1
  by_cases hα : scatAlpha S d = 0
  · have hrow : ∀ e, B d e = 0 := by
      intro e
      have h1 : scatW S d e ≤ scatAlpha S d :=
        Finset.single_le_sum (f := fun k => scatW S d k) (fun k _ => by unfold scatW; positivity)
          (Finset.mem_univ e)
      have h0 : 0 ≤ scatW S d e := by unfold scatW; positivity
      have h2 : scatW S d e = 0 := by linarith
      unfold scatW at h2
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    have hK0 : K = 0 := by rw [hK, hrow j]; simp
    simp [hrow, hK0, hα]
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  have hexp : ∀ e, (closeNu p j e : ℂ) * ((B d e + K * B j e) * conj (B d e + K * B j e)) =
      (closeNu p j e : ℂ) * (B d e * conj (B d e)) +
        K * ((closeNu p j e : ℂ) * (B j e * conj (B d e))) +
        conj K * ((closeNu p j e : ℂ) * (B d e * conj (B j e))) +
        K * conj K * ((closeNu p j e : ℂ) * (B j e * conj (B j e))) := by
    intro e; simp only [map_add, map_mul]; ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, se_nu_sum]
  rw [se_alpha_c, se_alpha_c, se_BB hS, se_BB hS, ← hB, hsymm d]
  have hσc : (σ : ℂ) = (scatAlpha S j : ℂ) - p * (B j j * conj (B j j)) := by
    rw [hσdef, closeRowSigma, Complex.mul_conj', scatW]; push_cast; rfl
  have hz1 := (se_zeta hb hz).2
  rw [← hU] at hz1
  have hUU : U * conj U = (closeAperture b₀ : ℂ) + U * b₀ + conj U * conj b₀ := by
    have h1 : (U - conj b₀) * conj (U - conj b₀) = 1 := by
      rw [Complex.mul_conj', hz1]; simp
    rw [se_aperture_c]
    simp only [map_sub, Complex.conj_conj] at h1
    linear_combination h1
  rw [hap] at hUU
  have hb0 : b₀ = 1 + p * B j j := by rw [hb₀, closeB0]
  have hKc : conj K = conj U * conj (B d j) / σ := by
    rw [hK, map_div₀, map_mul, Complex.conj_ofReal]
  have hαC : (scatAlpha S d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  unfold closeHfac closeV
  push_cast
  rw [Complex.re_eq_add_conj, hKc, hK]
  simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]
  rw [hb0, map_add, map_one, map_mul, Complex.conj_ofReal] at hUU
  push_cast at hUU
  rw [← hB, ← hσdef]
  field_simp
  linear_combination (σ * (B d j * conj (B d j))) * hUU -
    (B d j * conj (B d j) * U * conj U) * hσc

end Row


/-! The pointwise bound behind (41.6) [eq:SH7]: (41.5) with `w = B_ik`, `Δ = U c_ik` and
`H = H₀ H_i H_k`, the restoration of `H₀ = α_i α_k`, and the bound of the argument of the
logarithm multiplying `y = |U c_ik|²`. -/

section Mean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a unitary `S`, `0 < p ≤ 1/32` and `σ_row ≠ 0`: `σ_row > 0`, `(1 − p)α_j ≤ σ_row ≤ α_j`
and `α_j ≤ 4`. -/
private theorem se_sigma {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) :
    0 < closeRowSigma S p j ∧ (1 - p) * scatAlpha S j ≤ closeRowSigma S p j ∧
      closeRowSigma S p j ≤ scatAlpha S j ∧ scatAlpha S j ≤ 4 := by
  have hW0 : 0 ≤ scatW S j j := by unfold scatW; positivity
  have hWa : scatW S j j ≤ scatAlpha S j :=
    Finset.single_le_sum (f := fun k => scatW S j k) (fun k _ => by unfold scatW; positivity)
      (Finset.mem_univ j)
  have hge : 0 ≤ closeRowSigma S p j := by
    unfold closeRowSigma; nlinarith
  refine ⟨lt_of_le_of_ne hge (Ne.symm hσ), ?_, ?_, ?_⟩
  · unfold closeRowSigma; nlinarith
  · unfold closeRowSigma; nlinarith
  · rw [scatAlpha_eq hS j]
    have h1 := Complex.abs_re_le_norm ((S - 1) j j)
    have h2 : ‖(S - 1) j j‖ ≤ 2 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
      calc ‖S j j - 1‖ ≤ ‖S j j‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith [entry_norm_bound_of_unitary hS j j]
    linarith [abs_le.1 (h1.trans h2)]

/-- `W_{de} ≤ α_d` and `W_{de} ≥ 0`. -/
private theorem se_W_le (S : Matrix ι ι ℂ) (d e : ι) :
    0 ≤ scatW S d e ∧ scatW S d e ≤ scatAlpha S d :=
  ⟨by unfold scatW; positivity, Finset.single_le_sum (f := fun k => scatW S d k)
    (fun k _ => by unfold scatW; positivity) (Finset.mem_univ e)⟩

/-- A vanishing row sum `α_d = 0` kills the row of `B`. -/
private theorem se_row_zero {S : Matrix ι ι ℂ} {d : ι} (h : scatAlpha S d = 0) (e : ι) :
    (S - 1) d e = 0 := by
  obtain ⟨h0, h1⟩ := se_W_le S d e
  have h2 : scatW S d e = 0 := by linarith
  unfold scatW at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- `0 ≤ h_{ad} ≤ 1` for the weights `h = q/(1 + q)` of `W = |B|²`. -/
private theorem se_wH (S : Matrix ι ι ℂ) (a d : ι) :
    0 ≤ wH (scatW S) a d ∧ wH (scatW S) a d ≤ 1 := by
  have hq : 0 ≤ wQ (scatW S) a d := by
    unfold wQ
    have := (se_W_le S a d).1
    have : 0 ≤ wAlpha (scatW S) a := (se_W_le S a a).1.trans (se_W_le S a a).2
    have : 0 ≤ wAlpha (scatW S) d := (se_W_le S d d).1.trans (se_W_le S d d).2
    positivity
  unfold wH
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩

end Mean

/-- The argument of the logarithm multiplying `y`: with `q_ij = W_ij/(α_i α_j)`,
`q_jk = W_jk/(α_j α_k)`, `σ ≥ (31/32)α_j` and `y ≤ 4W_ij W_jk/σ²`,
`(x + y)/(α_i α_k (1 + q_ij)(1 + q_jk)) ≤ x/(α_i α_k) + 5 h_ij h_jk`. -/
private theorem se_quad_arg {x yy αi αj αk σ Wij Wjk : ℝ} (hx : 0 ≤ x)
    (hαi : 0 < αi) (hαj : 0 < αj) (hαk : 0 < αk) (hσ : 31 / 32 * αj ≤ σ) (hWij : 0 ≤ Wij)
    (hWjk : 0 ≤ Wjk) (hy : yy ≤ 4 * (Wij * Wjk / σ ^ 2)) :
    (x + yy) / (αi * αk * ((1 + Wij / (αi * αj)) * (1 + Wjk / (αj * αk)))) ≤
      x / (αi * αk) + 5 * (Wij / (αi * αj) / (1 + Wij / (αi * αj)) *
        (Wjk / (αj * αk) / (1 + Wjk / (αj * αk)))) := by
  set qij := Wij / (αi * αj) with hqij
  set qjk := Wjk / (αj * αk) with hqjk
  have hq1 : 0 ≤ qij := by positivity
  have hq2 : 0 ≤ qjk := by positivity
  have hσ0 : 0 < σ := by linarith
  have hP : 1 ≤ (1 + qij) * (1 + qjk) := by nlinarith
  have hH : 0 < αi * αk := by positivity
  rw [add_div]
  have h1 : x / (αi * αk * ((1 + qij) * (1 + qjk))) ≤ x / (αi * αk) :=
    div_le_div_of_nonneg_left hx hH (by nlinarith)
  have h2 : yy / (αi * αk) ≤ 5 * (qij * qjk) := by
    rw [hqij, hqjk, div_le_iff₀ hH]
    have hσ2 : 4 * αj ^ 2 ≤ 5 * σ ^ 2 := by nlinarith
    have e : 5 * (Wij / (αi * αj) * (Wjk / (αj * αk))) * (αi * αk) =
        5 * (Wij * Wjk) / αj ^ 2 := by field_simp
    rw [e]
    calc yy ≤ 4 * (Wij * Wjk / σ ^ 2) := hy
      _ ≤ 5 * (Wij * Wjk) / αj ^ 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hWij hWjk]
  have h3 : yy / (αi * αk * ((1 + qij) * (1 + qjk))) ≤
      5 * (qij / (1 + qij) * (qjk / (1 + qjk))) := by
    rw [show yy / (αi * αk * ((1 + qij) * (1 + qjk))) = yy / (αi * αk) / ((1 + qij) * (1 + qjk))
      by rw [div_div], show 5 * (qij / (1 + qij) * (qjk / (1 + qjk))) =
        5 * (qij * qjk) / ((1 + qij) * (1 + qjk)) by field_simp]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  linarith

/-- The pointwise bound of the closing entry: (41.5) at `H = H₀ H_i H_k`, the restoration
of `H₀` in the first and the linear term, and the bound of the logarithm multiplying `|Uc|²`. -/
private theorem se_point {A C₁ H₀ Hi Hk Lp Pi Pk : ℝ} (hA : 0 < A)
    (hT : ∀ H : ℝ, 0 < H → ∀ w Δ : ℂ,
      entryF A H (‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * Δ).re + ‖Δ‖ ^ 2) ≤
        entryF A H (‖w‖ ^ 2) + 2 * (starRingEnd ℂ w * Δ).re * deriv (entryF A H) (‖w‖ ^ 2) +
          ‖Δ‖ ^ 2 * logL A ((‖w‖ ^ 2 + ‖Δ‖ ^ 2) / H) + C₁ * ‖Δ‖ ^ 2)
    (hH₀ : 0 < H₀) (hi : 0 < Hi) (hk : 0 < Hk) (w U c : ℂ)
    (hquad : logL A ((‖w‖ ^ 2 + ‖U * c‖ ^ 2) / (H₀ * (Hi * Hk))) ≤
      Lp + Real.log 5 + Pi + Pk) :
    entryF A (H₀ * (Hi * Hk)) (‖w + U * c‖ ^ 2) ≤
      ‖w‖ ^ 2 * logL A (‖w‖ ^ 2 / H₀) -
        ‖w‖ ^ 2 * (1 / (1 + ‖w‖ ^ 2 / H₀) - 1 / (1 + (1 + A) * (‖w‖ ^ 2 / H₀))) *
          (Real.log Hi + Real.log Hk) +
        6 * ‖w‖ ^ 2 * (Real.log Hi ^ 2 + Real.log Hk ^ 2) +
        2 * deriv (entryF A H₀) (‖w‖ ^ 2) * (starRingEnd ℂ w * (U * c)).re +
        (Lp + (Real.log 5 + 8 + C₁)) * ‖c‖ ^ 2 * ‖U‖ ^ 2 + ‖c‖ ^ 2 * ‖U‖ ^ 2 * (Pi + Pk) := by
  have hs : 0 < Hi * Hk := mul_pos hi hk
  have hH : 0 < H₀ * (Hi * Hk) := mul_pos hH₀ hs
  have hlogs : Real.log (Hi * Hk) = Real.log Hi + Real.log Hk := Real.log_mul hi.ne' hk.ne'
  have T := hT _ hH w (U * c)
  rw [← (se_norm_add w (U * c)).1] at T
  set x := ‖w‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  set g := (starRingEnd ℂ w * (U * c)).re with hg
  have hyy : ‖U * c‖ ^ 2 = ‖c‖ ^ 2 * ‖U‖ ^ 2 := by rw [norm_mul, mul_pow]; ring
  -- the first term
  have hold := se_first hA.le hx0 hH₀ hs
  rw [hlogs] at hold
  have hlog2 : (Real.log Hi + Real.log Hk) ^ 2 ≤ 2 * (Real.log Hi ^ 2 + Real.log Hk ^ 2) := by
    nlinarith [sq_nonneg (Real.log Hi - Real.log Hk)]
  have hold2 : x * (Real.log Hi + Real.log Hk) ^ 2 ≤
      2 * x * (Real.log Hi ^ 2 + Real.log Hk ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hx0]
  -- the linear term
  have hdH := (se_hasDerivAt hA.le hH hx0).deriv
  have hd0 := (se_hasDerivAt hA.le hH₀ hx0).deriv
  have hdiff := se_deriv_diff hA.le hx0 hH₀ hs
  rw [← hdH, ← hd0, hlogs] at hdiff
  set DH := deriv (entryF A (H₀ * (Hi * Hk))) x
  set D0 := deriv (entryF A H₀) x
  have hgabs : |g| ≤ ‖w‖ * (‖U‖ * ‖c‖) := by
    have := Complex.abs_re_le_norm (starRingEnd ℂ w * (U * c))
    rwa [norm_mul, norm_mul, Complex.norm_conj] at this
  have hlab : |Real.log Hi + Real.log Hk| ≤ |Real.log Hi| + |Real.log Hk| := abs_add_le _ _
  have hlin : 2 * g * DH ≤ 2 * g * D0 + 8 * (‖w‖ * (‖U‖ * ‖c‖)) *
      (|Real.log Hi| + |Real.log Hk|) := by
    have h1 : 2 * g * (DH - D0) ≤ 2 * |g| * |DH - D0| := by
      rw [show 2 * |g| * |DH - D0| = |2 * g * (DH - D0)| by
        rw [abs_mul, abs_mul, abs_two]]
      exact le_abs_self _
    have h2 : |DH - D0| ≤ 4 * (|Real.log Hi| + |Real.log Hk|) := by linarith
    have h3 : 2 * |g| * |DH - D0| ≤
        2 * (‖w‖ * (‖U‖ * ‖c‖)) * (4 * (|Real.log Hi| + |Real.log Hk|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgabs (by norm_num)) h2 (abs_nonneg _) (by positivity)
    nlinarith
  have ham : ∀ t : ℝ, 2 * (‖U‖ * ‖c‖) * (‖w‖ * |t|) ≤ ‖c‖ ^ 2 * ‖U‖ ^ 2 + x * t ^ 2 := by
    intro t
    have := two_mul_le_add_sq (‖U‖ * ‖c‖) (‖w‖ * |t|)
    rw [mul_pow, mul_pow, sq_abs] at this
    rw [hx]; nlinarith
  have hlin2 : 8 * (‖w‖ * (‖U‖ * ‖c‖)) * (|Real.log Hi| + |Real.log Hk|) ≤
      8 * (‖c‖ ^ 2 * ‖U‖ ^ 2) + 4 * x * (Real.log Hi ^ 2 + Real.log Hk ^ 2) := by
    have := ham (Real.log Hi)
    have := ham (Real.log Hk)
    nlinarith
  -- the quadratic term
  have hq := mul_le_mul_of_nonneg_left hquad (sq_nonneg ‖U * c‖)
  rw [hyy] at hq T
  have hFx : entryF A (H₀ * (Hi * Hk)) x = x * logL A (x / (H₀ * (Hi * Hk))) := rfl
  rw [hFx] at T
  linarith [hold, hold2, hlin, hlin2, hq, T]



/-- The logarithm of the closed ratio after one closure, bounded by the deterministic
`log(1 + A(h_{ik} + h_{ij}h_{jk}))` plus the two weight-ratio logarithms. -/
private theorem se_quad_log {A x yy αi αj αk σ Wij Wjk Hi Hk vi vk : ℝ} (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hyy : 0 ≤ yy) (hαi : 0 < αi) (hαj : 0 < αj) (hαk : 0 < αk)
    (hσ : 31 / 32 * αj ≤ σ) (hWij : 0 ≤ Wij) (hWjk : 0 ≤ Wjk)
    (hy : yy ≤ 4 * (Wij * Wjk / σ ^ 2)) (hi : 0 < Hi) (hk : 0 < Hk)
    (hvi : Wij / (αi * αj) ≤ vi) (hvk : Wjk / (αj * αk) ≤ vk) :
    logL A ((x + yy) / (αi * αk * (Hi * Hk))) ≤
      Real.log (1 + A * (x / (αi * αk) / (1 + x / (αi * αk)) +
        Wij / (αi * αj) / (1 + Wij / (αi * αj)) * (Wjk / (αj * αk) / (1 + Wjk / (αj * αk))))) +
        Real.log 5 + Real.posLog ((1 + vi) / Hi) + Real.posLog ((1 + vk) / Hk) := by
  have harg := se_quad_arg hx hαi hαj hαk hσ hWij hWjk hy
  set qij := Wij / (αi * αj) with hqij
  set qjk := Wjk / (αj * αk) with hqjk
  have hqij0 : 0 ≤ qij := by positivity
  have hqjk0 : 0 ≤ qjk := by positivity
  have hQ0 : 0 ≤ (x + yy) / (αi * αk * ((1 + qij) * (1 + qjk))) := by positivity
  have hQ := se_logL_quad hA hQ0 (by positivity) (by positivity) harg
  have hfac : (x + yy) / (αi * αk * (Hi * Hk)) =
      (x + yy) / (αi * αk * ((1 + qij) * (1 + qjk))) * ((1 + qij) / Hi) * ((1 + qjk) / Hk) := by
    field_simp
  rw [hfac]
  have h1 := se_logL_mul hA (mul_nonneg hQ0 (by positivity : 0 ≤ (1 + qij) / Hi))
    (by positivity : 0 < (1 + qjk) / Hk)
  have h2 := se_logL_mul hA hQ0 (by positivity : 0 < (1 + qij) / Hi)
  have h3b : 0 ≤ (1 + qij) / Hi := by positivity
  have h4b : 0 ≤ (1 + qjk) / Hk := by positivity
  have h3 : Real.posLog ((1 + qij) / Hi) ≤ Real.posLog ((1 + vi) / Hi) :=
    Real.posLog_le_posLog (by linarith) (div_le_div_of_nonneg_right (by linarith) hi.le)
  have h4 : Real.posLog ((1 + qjk) / Hk) ≤ Real.posLog ((1 + vk) / Hk) :=
    Real.posLog_le_posLog (by linarith) (div_le_div_of_nonneg_right (by linarith) hk.le)
  linarith

/-- The bounds `0 ≤ log(1 + A(h + h'h'')) ≤ 2 log(2 + A)` and `log(2 + A) ≥ 1` for weights in
`[0, 1]` and `A ≥ 1`. -/
private theorem se_Lp {A a b c : ℝ} (hA : 1 ≤ A) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ Real.log (1 + A * (a + b * c)) ∧ Real.log (1 + A * (a + b * c)) ≤ 2 * Real.log (2 + A) ∧
      1 ≤ Real.log (2 + A) := by
  have h0 : 0 ≤ a + b * c := add_nonneg ha.1 (mul_nonneg hb.1 hc.1)
  have h2 : a + b * c ≤ 2 := by
    have := mul_le_mul hb.2 hc.2 hc.1 zero_le_one
    linarith [ha.2]
  refine ⟨Real.log_nonneg (by nlinarith), ?_, ?_⟩
  · have h := Real.log_pow (2 + A) 2
    push_cast at h
    rw [← h]
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  · rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith

/-- A measurable `f` with `f²` integrable under a probability law is integrable. -/
private theorem se_int_of_sq {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hm : Measurable f) (h : Integrable (fun y => f y ^ 2) ν) : Integrable f ν :=
  Integrable.mono' (h.add (integrable_const 1)) hm.aestronglyMeasurable (ae_of_all _ fun y => by
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_abs (f y), abs_nonneg (f y), sq_nonneg (|f y| - 1 / 2)])

/-- `|U|² log₊(X/H)` is integrable when `|U| ≤ 2`, `X ≥ 1` and `log H` is integrable. -/
private theorem se_int_pl {ν : Measure ℝ} [IsFiniteMeasure ν] {U : ℝ → ℂ} {H : ℝ → ℝ} {X : ℝ}
    (hX : 1 ≤ X)
    (hUm : Measurable U) (hU : ∀ y, ‖U y‖ ≤ 2) (hHm : Measurable H)
    (hl : Integrable (fun y => Real.log (H y)) ν) :
    Integrable (fun y => ‖U y‖ ^ 2 * Real.posLog (X / H y)) ν := by
  refine Integrable.mono' ((hl.abs.add (integrable_const (Real.log X))).const_mul 4)
    ((hUm.norm.pow_const 2).mul
      (Real.continuous_posLog.measurable.comp (measurable_const.div hHm))).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have h0 : 0 ≤ Real.posLog (X / H y) := Real.posLog_nonneg
  have hX' : Real.posLog X = Real.log X :=
    Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hX)
  have hi : Real.posLog (H y)⁻¹ ≤ |Real.log (H y)| := by
    change max 0 (Real.log (H y)⁻¹) ≤ _
    rw [Real.log_inv]; exact max_le (abs_nonneg _) (neg_le_abs _)
  have h1 : Real.posLog (X / H y) ≤ |Real.log (H y)| + Real.log X := by
    rw [div_eq_mul_inv]
    refine Real.posLog_mul.trans ?_
    linarith
  have hU4 : ‖U y‖ ^ 2 ≤ 4 := by nlinarith [hU y, norm_nonneg (U y)]
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith

/-- The constant bookkeeping closing (41.6) from the moment bounds of §41.1.2 [step:SH2]. -/
private theorem se_book {x L lam Ei Ek E2i E2k D g ϖ c2 Lp K₀ C₂ m rb Qi Qk vi vk qi qk ℓ p : ℝ}
    (hx : 0 ≤ x) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hEi : |Ei| + E2i ≤ C₂ * ϖ * vi) (hEk : |Ek| + E2k ≤ C₂ * ϖ * vk)
    (hE2i : 0 ≤ E2i) (hE2k : 0 ≤ E2k) (hvi0 : 0 ≤ vi) (hvk0 : 0 ≤ vk)
    (hvi : (1 - p) * vi ≤ qi) (hvk : (1 - p) * vk ≤ qk) (hp : p ≤ 1 / 32)
    (hC₂ : 0 < C₂) (hϖ : 0 ≤ ϖ) (hc2 : 0 ≤ c2) (hLp0 : 0 ≤ Lp) (hLp : Lp ≤ 2 * ℓ)
    (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K₀) (hm : 0 ≤ m) (hrb : rb ≤ m) (hQi : Qi ≤ C₂ * ϖ)
    (hQk : Qk ≤ C₂ * ϖ) :
    x * L - x * lam * (Ei + Ek) + 6 * x * (E2i + E2k) + 2 * D * (ϖ * g) +
        (Lp + K₀) * c2 * (ϖ * (1 + 2 * rb)) + c2 * (Qi + Qk) ≤
      x * L + 2 * ϖ * D * g +
        ϖ * c2 * (Lp + (8 * C₂ + 2 * K₀ + 4) + (8 * C₂ + 2 * K₀ + 4) * ℓ * m) +
        (8 * C₂ + 2 * K₀ + 4) * ϖ * x * (qi + qk) := by
  have hqi : 31 / 32 * vi ≤ qi := by nlinarith
  have hqk : 31 / 32 * vk ≤ qk := by nlinarith
  have hqi0 : 0 ≤ qi := by linarith
  have hqk0 : 0 ≤ qk := by linarith
  have hai : -(lam * Ei) ≤ |Ei| := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs Ei) hlam0
    have h2 := mul_le_of_le_one_left (abs_nonneg Ei) hlam1
    linarith
  have hak : -(lam * Ek) ≤ |Ek| := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs Ek) hlam0
    have h2 := mul_le_of_le_one_left (abs_nonneg Ek) hlam1
    linarith
  have hCϖ : 0 ≤ C₂ * ϖ * x := by positivity
  have hside : ∀ E E2 v q : ℝ, -(lam * E) ≤ |E| → |E| + E2 ≤ C₂ * ϖ * v → 0 ≤ E2 →
      31 / 32 * v ≤ q → 0 ≤ v → x * -(lam * E) + 6 * x * E2 ≤ 8 * C₂ * ϖ * x * q := by
    intro E E2 v q h0 h1 h2 h3 hv
    have k1 : x * -(lam * E) ≤ x * |E| := mul_le_mul_of_nonneg_left h0 hx
    have k2 : x * (|E| + E2) ≤ x * (C₂ * ϖ * v) := mul_le_mul_of_nonneg_left h1 hx
    have k3 : C₂ * ϖ * x * (31 / 32 * v) ≤ C₂ * ϖ * x * q := mul_le_mul_of_nonneg_left h3 hCϖ
    have k4 : 0 ≤ x * |E| := mul_nonneg hx (abs_nonneg _)
    have k5 : 0 ≤ C₂ * ϖ * x * v := mul_nonneg hCϖ hv
    nlinarith
  have hi := hside Ei E2i vi qi hai hEi hE2i hqi hvi0
  have hk := hside Ek E2k vk qk hak hEk hE2k hqk hvk0
  have h1 : (Lp + K₀) * (1 + 2 * rb) ≤ Lp + K₀ + (4 + 2 * K₀) * ℓ * m := by
    nlinarith [mul_le_mul_of_nonneg_left hrb (by linarith : 0 ≤ Lp + K₀),
      mul_le_mul_of_nonneg_right hLp hm, mul_le_mul_of_nonneg_left hℓ (mul_nonneg hK hm)]
  have hc := mul_le_mul_of_nonneg_left h1 (mul_nonneg hϖ hc2)
  have hQ : c2 * (Qi + Qk) ≤ c2 * (2 * C₂ * ϖ) := mul_le_mul_of_nonneg_left (by linarith) hc2
  have n1 : 0 ≤ ϖ * c2 * (6 * C₂ + 4) := by positivity
  have n2 : 0 ≤ ϖ * c2 * ((8 * C₂ + 2 * K₀ + 4 - (4 + 2 * K₀)) * ℓ * m) := by
    have : 0 ≤ 8 * C₂ := by linarith
    have : 0 ≤ ℓ := by linarith
    have : 0 ≤ 8 * C₂ + 2 * K₀ + 4 - (4 + 2 * K₀) := by linarith
    positivity
  have n3 : 0 ≤ (2 * K₀ + 4) * ϖ * x * (qi + qk) := by positivity
  nlinarith

/-- Integrating the pointwise bound of one closing entry against the cutoff law: the
assembly of (41.6) [eq:SH7] from (41.5) and the moments (41.3) [eq:SH5], (41.4)
[eq:SH6]. -/
private theorem se_integrate {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {A C₁ C₂ H₀ ϖ p ℓ Lp vi vk qi qk : ℝ} {U : ℝ → ℂ} {Hi Hk : ℝ → ℝ} (w c μ b : ℂ)
    (hA : 0 < A) (hC₁ : 0 < C₁)
    (hT : ∀ H : ℝ, 0 < H → ∀ w Δ : ℂ,
      entryF A H (‖w‖ ^ 2 + 2 * (starRingEnd ℂ w * Δ).re + ‖Δ‖ ^ 2) ≤
        entryF A H (‖w‖ ^ 2) + 2 * (starRingEnd ℂ w * Δ).re * deriv (entryF A H) (‖w‖ ^ 2) +
          ‖Δ‖ ^ 2 * logL A ((‖w‖ ^ 2 + ‖Δ‖ ^ 2) / H) + C₁ * ‖Δ‖ ^ 2)
    (hH₀ : 0 < H₀) (hUm : Measurable U) (hU2 : ∀ y, ‖U y‖ ≤ 2) (hHim : Measurable Hi)
    (hHkm : Measurable Hk) (hi : ∀ᵐ y ∂ν, 0 < Hi y) (hk : ∀ᵐ y ∂ν, 0 < Hk y)
    (hli2 : Integrable (fun y => Real.log (Hi y) ^ 2) ν)
    (hlk2 : Integrable (fun y => Real.log (Hk y) ^ 2) ν)
    (hEU : ∫ y, U y ∂ν = (ϖ : ℂ) * μ) (hEU2 : ∫ y, ‖U y‖ ^ 2 ∂ν = ϖ * (1 + 2 * (b * μ).re))
    (hb : ‖b‖ < 1)
    (hLWi : |∫ y, Real.log (Hi y) ∂ν| + ∫ y, Real.log (Hi y) ^ 2 ∂ν ≤ C₂ * ϖ * vi)
    (hLWk : |∫ y, Real.log (Hk y) ∂ν| + ∫ y, Real.log (Hk y) ^ 2 ∂ν ≤ C₂ * ϖ * vk)
    (hPi : ∫ y, ‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) ∂ν ≤ C₂ * ϖ)
    (hPk : ∫ y, ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y) ∂ν ≤ C₂ * ϖ)
    (hquad : ∀ y, 0 < Hi y → 0 < Hk y →
      logL A ((‖w‖ ^ 2 + ‖U y * c‖ ^ 2) / (H₀ * (Hi y * Hk y))) ≤
        Lp + Real.log 5 + Real.posLog ((1 + vi) / Hi y) + Real.posLog ((1 + vk) / Hk y))
    (hvi0 : 0 ≤ vi) (hvk0 : 0 ≤ vk) (hvi : (1 - p) * vi ≤ qi) (hvk : (1 - p) * vk ≤ qk)
    (hp : p ≤ 1 / 32) (hC₂ : 0 < C₂) (hϖ : 0 ≤ ϖ) (hLp0 : 0 ≤ Lp) (hLp : Lp ≤ 2 * ℓ)
    (hℓ : 1 ≤ ℓ) :
    ∫ y, entryF A (H₀ * (Hi y * Hk y)) (‖w + U y * c‖ ^ 2) ∂ν ≤
      ‖w‖ ^ 2 * logL A (‖w‖ ^ 2 / H₀) +
        2 * ϖ * deriv (entryF A H₀) (‖w‖ ^ 2) * (starRingEnd ℂ w * μ * c).re +
        ϖ * ‖c‖ ^ 2 * (Lp + (8 * C₂ + 2 * (Real.log 5 + 8 + C₁) + 4) +
          (8 * C₂ + 2 * (Real.log 5 + 8 + C₁) + 4) * ℓ * ‖μ‖) +
        (8 * C₂ + 2 * (Real.log 5 + 8 + C₁) + 4) * ϖ * ‖w‖ ^ 2 * (qi + qk) := by
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  set x := ‖w‖ ^ 2 with hx
  set lam := 1 / (1 + x / H₀) - 1 / (1 + (1 + A) * (x / H₀)) with hlam
  set D := deriv (entryF A H₀) x with hD
  set K₀ := Real.log 5 + 8 + C₁ with hK₀
  have hx0 : 0 ≤ x := by positivity
  have hq0 : 0 ≤ x / H₀ := by positivity
  have hlam0 : 0 ≤ lam := by
    rw [hlam, sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hlam1 : lam ≤ 1 := by
    rw [hlam]
    have : 1 / (1 + x / H₀) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : 0 ≤ 1 / (1 + (1 + A) * (x / H₀)) := by positivity
    linarith
  have hli : Integrable (fun y => Real.log (Hi y)) ν := se_int_of_sq hHim.log hli2
  have hlk : Integrable (fun y => Real.log (Hk y)) ν := se_int_of_sq hHkm.log hlk2
  have hpi := se_int_pl (X := 1 + vi) (by linarith) hUm hU2 hHim hli
  have hpk := se_int_pl (X := 1 + vk) (by linarith) hUm hU2 hHkm hlk
  have hUi : Integrable U ν := Integrable.of_bound hUm.aestronglyMeasurable 2 (ae_of_all _ hU2)
  have hU2i : Integrable (fun y => ‖U y‖ ^ 2) ν :=
    Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [hU2 y, norm_nonneg (U y)])
  have hgc : Integrable (fun y => starRingEnd ℂ w * (U y * c)) ν :=
    (hUi.mul_const c).const_mul _
  have hg : Integrable (fun y => (starRingEnd ℂ w * (U y * c)).re) ν := hgc.re
  have hEg : ∫ y, (starRingEnd ℂ w * (U y * c)).re ∂ν = ϖ * (starRingEnd ℂ w * μ * c).re := by
    have h := integral_re hgc
    rw [show (∫ y, (starRingEnd ℂ w * (U y * c)).re ∂ν) =
      (∫ y, starRingEnd ℂ w * (U y * c) ∂ν).re from h, integral_const_mul, integral_mul_const,
      hEU]
    rw [show starRingEnd ℂ w * ((ϖ : ℂ) * μ * c) = (ϖ : ℂ) * (starRingEnd ℂ w * μ * c) by ring,
      Complex.re_ofReal_mul]
  -- the pointwise majorant
  have hpt : ∀ᵐ y ∂ν, entryF A (H₀ * (Hi y * Hk y)) (‖w + U y * c‖ ^ 2) ≤
      x * logL A (x / H₀) + (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
        6 * x * (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2) +
        2 * D * (starRingEnd ℂ w * (U y * c)).re + ((Lp + K₀) * ‖c‖ ^ 2) * ‖U y‖ ^ 2 +
        ‖c‖ ^ 2 * (‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) +
          ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y)) := by
    filter_upwards [hi, hk] with y hy1 hy2
    have h := se_point hA hT hH₀ hy1 hy2 w (U y) c (hquad y hy1 hy2)
    linarith
  have hnn : 0 ≤ᵐ[ν] fun y => entryF A (H₀ * (Hi y * Hk y)) (‖w + U y * c‖ ^ 2) := by
    filter_upwards [hi, hk] with y hy1 hy2
    have : 0 < H₀ * (Hi y * Hk y) := by positivity
    exact mul_nonneg (by positivity) (se_logL_nonneg hA.le (by positivity))
  have J1 : Integrable (fun y => (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y))) ν :=
    (hli.add hlk).const_mul _
  have J2 : Integrable (fun y => 6 * x * (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2)) ν :=
    (hli2.add hlk2).const_mul _
  have J3 : Integrable (fun y => 2 * D * (starRingEnd ℂ w * (U y * c)).re) ν := hg.const_mul _
  have J4 : Integrable (fun y => ((Lp + K₀) * ‖c‖ ^ 2) * ‖U y‖ ^ 2) ν := hU2i.const_mul _
  have J5 : Integrable (fun y => ‖c‖ ^ 2 * (‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) +
      ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y))) ν := (hpi.add hpk).const_mul _
  have I1 : Integrable (fun y => x * logL A (x / H₀) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y))) ν := (integrable_const _).add J1
  have I2 : Integrable (fun y => x * logL A (x / H₀) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      6 * x * (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2)) ν := I1.add J2
  have I3 : Integrable (fun y => x * logL A (x / H₀) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      6 * x * (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2) +
      2 * D * (starRingEnd ℂ w * (U y * c)).re) ν := I2.add J3
  have I4 : Integrable (fun y => x * logL A (x / H₀) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      6 * x * (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2) +
      2 * D * (starRingEnd ℂ w * (U y * c)).re + ((Lp + K₀) * ‖c‖ ^ 2) * ‖U y‖ ^ 2) ν :=
    I3.add J4
  have I5 : Integrable (fun y => x * logL A (x / H₀) +
      (-(x * lam)) * (Real.log (Hi y) + Real.log (Hk y)) +
      6 * x * (Real.log (Hi y) ^ 2 + Real.log (Hk y) ^ 2) +
      2 * D * (starRingEnd ℂ w * (U y * c)).re + ((Lp + K₀) * ‖c‖ ^ 2) * ‖U y‖ ^ 2 +
      ‖c‖ ^ 2 * (‖U y‖ ^ 2 * Real.posLog ((1 + vi) / Hi y) +
        ‖U y‖ ^ 2 * Real.posLog ((1 + vk) / Hk y))) ν := I4.add J5
  have hmono := integral_mono_of_nonneg hnn I5 hpt
  rw [integral_add I4 J5, integral_add I3 J4, integral_add I2 J3, integral_add I1 J2,
    integral_add (integrable_const _) J1, integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hli hlk, integral_add hli2 hlk2, integral_add hpi hpk, hEg, hEU2] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  have hrb : (b * μ).re ≤ ‖μ‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.le
  have hbook := se_book (L := logL A (x / H₀)) (D := D) (g := (starRingEnd ℂ w * μ * c).re)
    (c2 := ‖c‖ ^ 2) (K₀ := K₀) hx0 hlam0 hlam1 hLWi hLWk (integral_nonneg fun y => sq_nonneg _)
    (integral_nonneg fun y => sq_nonneg _) hvi0 hvk0 hvi hvk hp hC₂ hϖ (by positivity) hLp0 hLp
    hℓ (by positivity) (norm_nonneg μ) hrb hPi hPk
  linarith

/-- (41.6): the mean of `W'_{ik} L(q'_{ik})` over one closure at `j` under the cutoff
law. -/
theorem entry_mean {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ A : ℝ, 1 ≤ A →
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ), S ∈ unitaryGroup ι ℂ →
      Sᵀ = S → ∀ p : ℝ, 0 < p → p ≤ 1 / 32 → ∀ j : ι, closeRowSigma S p j ≠ 0 → ∀ i k : ι,
      let ν := shiftLaw χ Λ β.toNNReal
      let b₀ := closeB0 S p j
      let ϖ := closeAperture b₀
      let μ := closeMean ν β b₀
      let c := closeC S p j i k
      let W := scatW S
      let W' : ℝ → ι → ι → ℝ := fun y a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2
      let Lp := Real.log (1 + A * (wH W i k + wH W i j * wH W j k))
      ∫ y, W' y i k * logL A (wQ (W' y) i k) ∂ν ≤ closeNu p j i * closeNu p j k *
        (W i k * logL A (wQ W i k) +
          2 * ϖ * deriv (entryF A (scatAlpha S i * scatAlpha S k)) (W i k) *
            (starRingEnd ℂ ((S - 1) i k) * μ * c).re +
          ϖ * ‖c‖ ^ 2 * (Lp + C + C * Real.log (2 + A) * ‖μ‖) +
          C * ϖ * W i k * (wQ W i j + wQ W k j)) := by
  obtain ⟨C₁, hC₁, hT⟩ := entry_taylor
  obtain ⟨c₁, hc₁, hUm⟩ := close_U_moments hχ
  obtain ⟨c₂, C₂, hc₂, hC₂, hlw⟩ := log_weight_moments hχ
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨min (min c₁ c₂) (1 / 2), 8 * C₂ + 2 * (Real.log 5 + 8 + C₁) + 4, by positivity,
    by positivity, ?_⟩
  intro β Λ hβ hΛ hw A hA ι _ _ S hS hsym p hp0 hp j hσ i k
  dsimp only
  have hw1 : β / Λ ≤ c₁ := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw2 : β / Λ ≤ c₂ := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw3 : β / Λ ≤ 1 / 2 := hw.trans (min_le_right _ _)
  obtain ⟨hprob, hdom⟩ := se_dom hχ hβ hΛ hw3
  obtain ⟨hσpos, hσα, hσle, hα4⟩ := se_sigma hS hp0 hp hσ
  have hA0 : 0 < A := by linarith
  have hZ := norm_closePhase hβ
  have hrank := fun (z : ℂ) (hz : ‖z‖ = 1) => close_rank_one hS hsym hp0 hp j hσ hz
  obtain ⟨-, -, hap, hϖv, hqv, -⟩ := hrank 1 (by simp)
  have hϖpos : 0 < closeAperture (closeB0 S p j) := by rw [hap]; positivity
  have hb : ‖closeB0 S p j‖ < 1 := by
    have := hϖpos; unfold closeAperture at this; nlinarith [norm_nonneg (closeB0 S p j)]
  have hϖ8 : closeAperture (closeB0 S p j) ≤ 1 / 8 := by
    rw [hap]; nlinarith [mul_le_mul_of_nonneg_left (hσle.trans hα4) hp0.le]
  have hϖv' : ∀ d, closeAperture (closeB0 S p j) * ‖closeV S p j d‖ ≤ 1 / 32 := by
    intro d
    rw [hϖv d]
    have h1 : scatP S d j ≤ 1 := by
      unfold scatP
      rcases eq_or_ne (scatAlpha S d) 0 with h | h
      · rw [h, div_zero]; norm_num
      · exact div_le_one_of_le₀ (se_W_le S d j).2 ((se_W_le S d j).1.trans (se_W_le S d j).2)
    have h0 : 0 ≤ scatP S d j := by
      unfold scatP
      exact div_nonneg (se_W_le S d j).1 ((se_W_le S d j).1.trans (se_W_le S d j).2)
    nlinarith
  have hHnn : ∀ d, ∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1 - 2 * (closeU (closeB0 S p j) z * closeV S p j d).re :=
    fun d z hz => (hrank z hz).2.2.2.2.2 d
  obtain ⟨hUb, hEU, hEU2, -⟩ := hUm β Λ hβ hΛ hw1 (closeB0 S p j) hb
  have hLWi := hlw β Λ hβ hΛ hw2 _ (closeV S p j i) hb hϖ8 (hϖv' i) (hHnn i)
  have hLWk := hlw β Λ hβ hΛ hw2 _ (closeV S p j k) hb hϖ8 (hϖv' k) (hHnn k)
  have hLIi := se_logH_int hβ hdom hb (hϖv' i) (hHnn i)
  have hLIk := se_logH_int hβ hdom hb (hϖv' k) (hHnn k)
  have hsymm : ∀ a d, (S - 1) a d = (S - 1) d a := by
    intro a d
    have := congrFun (congrFun hsym a) d
    simp only [Matrix.transpose_apply] at this
    simp only [Matrix.sub_apply, Matrix.one_apply, this]
    by_cases h : a = d
    · simp [h]
    · simp [h, Ne.symm h]
  have hνpos : ∀ d, 0 < closeNu p j d := by
    intro d; unfold closeNu; split_ifs <;> linarith
  have hN : 0 < closeNu p j i * closeNu p j k := mul_pos (hνpos i) (hνpos k)
  have hαi0 : 0 ≤ scatAlpha S i := (se_W_le S i i).1.trans (se_W_le S i i).2
  have hαk0 : 0 ≤ scatAlpha S k := (se_W_le S k k).1.trans (se_W_le S k k).2
  -- the integrand at every phase
  have hid : ∀ y, ‖closeNew S p j (closePhase β y) i k‖ ^ 2 *
      logL A (wQ (fun a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2) i k) =
      closeNu p j i * closeNu p j k * entryF A (scatAlpha S i * scatAlpha S k *
        ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
          (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re)))
        (‖(S - 1) i k + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2) := by
    intro y
    have hz := hZ y
    have hent := (hrank _ hz).1 i k
    have hrow := fun d => se_row_sum hS hsym hp0 hp hσ hz d
    have hW' : ‖closeNew S p j (closePhase β y) i k‖ ^ 2 = closeNu p j i * closeNu p j k *
        ‖(S - 1) i k + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2 := by
      rw [hent, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hN.le]
    have hq' : wQ (fun a d => ‖closeNew S p j (closePhase β y) a d‖ ^ 2) i k =
        ‖(S - 1) i k + closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2 /
          (scatAlpha S i * scatAlpha S k *
            ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
              (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re))) := by
      unfold wQ
      rw [hrow i, hrow k]
      dsimp only
      rw [hW']
      unfold closeHfac
      rw [show closeNu p j i * scatAlpha S i *
          (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
          (closeNu p j k * scatAlpha S k *
            (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re)) =
          closeNu p j i * closeNu p j k * (scatAlpha S i * scatAlpha S k *
            ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
              (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re))) by ring]
      rw [mul_div_mul_left _ _ hN.ne']
    rw [hq', hW', entryF]
    ring
  simp only [hid]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hN.le
  rcases eq_or_lt_of_le (mul_nonneg hαi0 hαk0) with hH0 | hH0
  · -- a zero row: both sides vanish
    have hwk : (S - 1) i k = 0 ∧ closeC S p j i k = 0 := by
      rcases mul_eq_zero.1 hH0.symm with h | h
      · exact ⟨se_row_zero h k, by simp [closeC, se_row_zero h j]⟩
      · refine ⟨by rw [hsymm]; exact se_row_zero h i, ?_⟩
        simp [closeC, hsymm j k, se_row_zero h j]
    have hW0 : scatW S i k = 0 := by simp [scatW, hwk.1]
    simp [hwk.1, hwk.2, hW0, entryF]
  -- the main case `α_i α_k > 0`
  have hαi : 0 < scatAlpha S i := lt_of_le_of_ne hαi0 (fun h => by
    rw [← h, zero_mul] at hH0; exact lt_irrefl _ hH0)
  have hαk : 0 < scatAlpha S k := lt_of_le_of_ne hαk0 (fun h => by
    rw [← h, mul_zero] at hH0; exact lt_irrefl _ hH0)
  have hαj : 0 < scatAlpha S j := lt_of_lt_of_le hσpos hσle
  have := hprob
  have hUm' := se_meas_U (closeB0 S p j) β
  have hU2 : ∀ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ≤ 2 := fun y => se_U_le hb (hZ y)
  have hHm : ∀ d, Measurable fun y =>
      1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j d).re := fun d =>
    measurable_const.sub (measurable_const.mul (Complex.measurable_re.comp (hUm'.mul_const _)))
  have hWsym : scatW S j k = scatW S k j := by simp only [scatW, hsymm j k]
  have hwA : ∀ a, wAlpha (scatW S) a = scatAlpha S a := fun a => rfl
  have hwQ : ∀ a d, wQ (scatW S) a d = scatW S a d / (scatAlpha S a * scatAlpha S d) := by
    intro a d; unfold wQ; rw [hwA, hwA]
  have hwH : ∀ a d, wH (scatW S) a d = wQ (scatW S) a d / (1 + wQ (scatW S) a d) :=
    fun a d => rfl
  have hqvi : scatW S i j / (scatAlpha S i * scatAlpha S j) ≤ ‖closeV S p j i‖ := by
    rw [← hwQ]; exact (hqv i).1
  have hqvk : scatW S j k / (scatAlpha S j * scatAlpha S k) ≤ ‖closeV S p j k‖ := by
    rw [hWsym, mul_comm (scatAlpha S j), ← hwQ]; exact (hqv k).1
  have hσ31 : 31 / 32 * scatAlpha S j ≤ closeRowSigma S p j := by nlinarith
  have hcn : ‖closeC S p j i k‖ ^ 2 = scatW S i j * scatW S j k / closeRowSigma S p j ^ 2 := by
    unfold closeC scatW
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσpos.le]
    ring
  have hquad : ∀ y, 0 < 1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re →
      0 < 1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re →
      logL A ((‖(S - 1) i k‖ ^ 2 + ‖closeU (closeB0 S p j) (closePhase β y) *
        closeC S p j i k‖ ^ 2) / (scatAlpha S i * scatAlpha S k *
          ((1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re) *
            (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re)))) ≤
      Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) +
        Real.log 5 +
        Real.posLog ((1 + ‖closeV S p j i‖) /
          (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j i).re)) +
        Real.posLog ((1 + ‖closeV S p j k‖) /
          (1 - 2 * (closeU (closeB0 S p j) (closePhase β y) * closeV S p j k).re)) := by
    intro y hi hk
    rw [hwH, hwH, hwH, hwQ, hwQ, hwQ]
    have hyy4 : ‖closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k‖ ^ 2 ≤
        4 * (scatW S i j * scatW S j k / closeRowSigma S p j ^ 2) := by
      rw [norm_mul, mul_pow, hcn]
      have h4 : ‖closeU (closeB0 S p j) (closePhase β y)‖ ^ 2 ≤ 4 := by
        nlinarith [hU2 y, norm_nonneg (closeU (closeB0 S p j) (closePhase β y))]
      have h0 : 0 ≤ scatW S i j * scatW S j k / closeRowSigma S p j ^ 2 := by
        have := (se_W_le S i j).1; have := (se_W_le S j k).1; positivity
      exact mul_le_mul_of_nonneg_right h4 h0
    exact se_quad_log hA0.le (by positivity) (by positivity) hαi hαj hαk hσ31
      (se_W_le S i j).1 (se_W_le S j k).1 hyy4 hi hk hqvi hqvk
  obtain ⟨hLp0, hLp, hℓ⟩ := se_Lp hA (se_wH S i k) (se_wH S i j) (se_wH S j k)
  exact se_integrate ((S - 1) i k) (closeC S p j i k) _ (closeB0 S p j) hA0 hC₁
    (fun H hH => hT A H hA0 hH) hH0 hUm' hU2 (hHm i) (hHm k) hLIi.1 hLIk.1 hLIi.2 hLIk.2 hEU
    hEU2 hb hLWi.1 hLWk.1 hLWi.2 hLWk.2 hquad (norm_nonneg _) (norm_nonneg _) (hqv i).2
    (hqv k).2 hp hC₂ hϖpos.le hLp0 hLp hℓ


section Instances

local notation "swapM" => (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)

end Instances

end Anderson2D.Variation
