module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.RowClean
public import Anderson2D.Stage.Window
public import Anderson2D.Free.Central
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.Smooth

/-!
# The frame record at the central frame

The central frame of Proposition 8 [wa:prop] has the record that the step units read, one lemma for
each field.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- `log(1 + t) ≥ (log 2)·min(1, t)` for `t ≥ 0`. -/
theorem log_two_mul_min_le {t : ℝ} (ht : 0 ≤ t) : Real.log 2 * min 1 t ≤ Real.log (1 + t) := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h]
    have hb : (1 + 1 : ℝ) ^ t ≤ 1 + t * 1 :=
      rpow_one_add_le_one_add_mul_self (by norm_num) ht h
    norm_num at hb
    have := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) t) hb
    rwa [Real.log_rpow (by norm_num), mul_comm] at this
  · rw [min_eq_left h, mul_one]
    exact Real.log_le_log (by norm_num) (by linarith)

/-- The five bounds of `FreeGapHyp` at one frequency give the
five bounds of R3 with `c_f = c_g/7`, `C_f = π²C_g`, once `Y ≥ 1/7` and `|ξ| ≥ 𝔪^{−3/4}` forces
`v > 𝔪^{.0001}`. -/
theorem symbol_core {cg Cg a₀ q p v Y M : ℝ} {w : Prop} (hcg : 0 < cg) (hCg : 0 < Cg)
    (hY : 1 / 7 ≤ Y) (h1 : cg ≤ 1 - q) (h2 : cg ≤ 1 + p) (hup : a₀ ≤ Cg * v ^ 2 / Y)
    (hlo : v ≤ M → cg * Real.log (1 + v ^ 2) / Y ≤ a₀) (hhi : M < v → cg ≤ a₀)
    (hw : w → M < v) :
    cg / 7 ≤ 1 - q ∧ cg / 7 ≤ 1 + p ∧ cg / 7 * min 1 (v ^ 2) / Y ≤ a₀ ∧
      a₀ ≤ Real.pi ^ 2 * Cg * v ^ 2 / Y ∧ (w → cg / 7 ≤ a₀) := by
  have hY0 : 0 < Y := by linarith
  have hmin0 : 0 ≤ min 1 (v ^ 2) := le_min zero_le_one (sq_nonneg v)
  have hmin1 : min 1 (v ^ 2) ≤ 1 := min_le_left _ _
  refine ⟨by linarith, by linarith, ?_, ?_, fun hw' => by linarith [hhi (hw hw')]⟩
  · rcases le_or_gt v M with hv | hv
    · refine le_trans ?_ (hlo hv)
      have hl := log_two_mul_min_le (sq_nonneg v)
      have h2 : (1 / 7 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h3 := mul_le_mul_of_nonneg_left hl hcg.le
      have h4 := mul_le_mul_of_nonneg_right h2 hmin0
      have : cg / 7 * min 1 (v ^ 2) ≤ cg * Real.log (1 + v ^ 2) := by nlinarith
      exact div_le_div_of_nonneg_right this hY0.le
    · refine le_trans ?_ (hhi hv)
      rw [div_le_iff₀ hY0]
      nlinarith
  · refine le_trans hup (div_le_div_of_nonneg_right ?_ hY0.le)
    have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_nonneg hCg.le (sq_nonneg v)]

/-- `FreeGapHyp` at the original variance gives the per-frequency bounds
of R3 with `c_f = c_g/7`, `C_f = π²C_g`, for `Y ≥ 1/7` and `Y𝔪^{.0001} < 𝔪^{1/4}`. -/
theorem symbolBounds_of_freeGapHyp (L : ℕ) [NeZero L] {𝔪 E cg Cg : ℝ} {m : ℂ} (hcg : 0 < cg)
    (hCg : 0 < Cg) (h𝔪 : 1 ≤ 𝔪) (hY : 1 / 7 ≤ m.im)
    (hYm : m.im * 𝔪 ^ (0.0001 : ℝ) < 𝔪 ^ (1 / 4 : ℝ)) (h : FreeGapHyp L 𝔪 E m cg Cg)
    (ξ : Site L) : SymbolBounds L 𝔪 E m (cg / 7) (Real.pi ^ 2 * Cg) ξ := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hz : (Anderson2D.PathWarm.freeZ 𝔪 E m).im = 1 / 𝔪 * m.im := by
    simp [Anderson2D.PathWarm.freeZ]
  obtain ⟨h1, h2, hup, hlo, hhi⟩ := h ξ
  have hw : 𝔪 ^ (-(3 / 4 : ℝ)) ≤ freqNorm L ξ →
      𝔪 ^ (0.0001 : ℝ) < freqNorm L ξ / (Anderson2D.PathWarm.freeZ 𝔪 E m).im := by
    intro hξ
    have hY0 : 0 < m.im := by linarith
    rw [hz, lt_div_iff₀ (by positivity)]
    have h34 : 𝔪 ^ (-(3 / 4 : ℝ)) = 1 / 𝔪 * 𝔪 ^ (1 / 4 : ℝ) := by
      rw [show (-(3 / 4 : ℝ)) = -1 + 1 / 4 by norm_num, Real.rpow_add h𝔪0, Real.rpow_neg_one]
      ring
    have : 1 / 𝔪 * (m.im * 𝔪 ^ (0.0001 : ℝ)) < 1 / 𝔪 * 𝔪 ^ (1 / 4 : ℝ) :=
      mul_lt_mul_of_pos_left hYm (by positivity)
    nlinarith
  exact symbol_core hcg hCg hY h1 h2 hup hlo hhi hw

/-! ### The root on the window `|E| ≤ 𝔪^{−a}` -/

/-- The real part of `(i/2π) log(16/(−iz))` lies in `[−1/4, 1/4]` for `Im z > 0`. -/
private theorem cf_abs_logRoot_re {z : ℂ} (hz : 0 < z.im) :
    |(Fourier.logRoot z).re| ≤ 1 / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hre : 0 < (-Complex.I * z).re := by simpa using hz
  have hinv : 0 ≤ (16 / (-Complex.I * z)).re := by
    rw [show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hre.le) (Complex.normSq_nonneg _)
  have harg := Complex.abs_arg_le_pi_div_two_iff.mpr hinv
  have e : Fourier.logRoot z = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (Complex.I * Complex.log (16 / (-Complex.I * z))) := by
    unfold Fourier.logRoot
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.log_im, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  calc (2 * Real.pi)⁻¹ * |(16 / (-Complex.I * z)).arg|
      ≤ (2 * Real.pi)⁻¹ * (Real.pi / 2) := by gcongr
    _ = 1 / 4 := by field_simp; norm_num

/-- `log 8 + a′ log 𝔪 ≤ h_E ≤ log 16 + log 𝔪` with `a′ = min(a, 1)`, for `𝔪 ≥ 1` and
`|E| ≤ 𝔪^{−a}`. -/
private theorem cf_height {a 𝔪 E : ℝ} (h𝔪 : 1 ≤ 𝔪) (hE : |E| ≤ 𝔪 ^ (-a)) :
    Real.log 8 + min a 1 * Real.log 𝔪 ≤ freeHeight E (1 / 𝔪) ∧
      freeHeight E (1 / 𝔪) ≤ Real.log 16 + Real.log 𝔪 := by
  have h0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h0
  have hs : 0 < |E| + 1 / 𝔪 := by positivity
  have hp : 0 < 𝔪 ^ min a 1 := Real.rpow_pos_of_pos h0 _
  have e1 : |E| ≤ (𝔪 ^ min a 1)⁻¹ := by
    rw [← Real.rpow_neg h0.le]
    exact hE.trans (Real.rpow_le_rpow_of_exponent_le h𝔪 (neg_le_neg (min_le_left _ _)))
  have e2 : 1 / 𝔪 ≤ (𝔪 ^ min a 1)⁻¹ := by
    rw [one_div]
    refine inv_anti₀ hp ?_
    calc 𝔪 ^ min a 1 ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪 (min_le_right _ _)
      _ = 𝔪 := Real.rpow_one 𝔪
  unfold freeHeight
  constructor
  · rw [← Real.log_rpow h0, ← Real.log_mul (by norm_num) hp.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hs]
    calc 8 * 𝔪 ^ min a 1 * (|E| + 1 / 𝔪)
        ≤ 8 * 𝔪 ^ min a 1 * ((𝔪 ^ min a 1)⁻¹ + (𝔪 ^ min a 1)⁻¹) := by gcongr
      _ = 16 := by field_simp; norm_num
  · rw [← Real.log_mul (by norm_num) h0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hs]
    have h1 : 16 * 𝔪 * (1 / 𝔪) = 16 := by field_simp
    have h2 : 0 ≤ 16 * 𝔪 * |E| := by positivity
    linarith [mul_add (16 * 𝔪) |E| (1 / 𝔪)]

/-- The free root on the window `|E| ≤ 𝔪^{−a}`, side `L ≥ 𝔪^{32}`, for all large `𝔪`:
`1/7 ≤ Y ≤ 2 + log 𝔪`, `|Re m| ≤ 1` and `4πY ≥ log 8 + min(a, 1) log 𝔪`. -/
private theorem cf_root (a : ℝ) (ha : 0 < a) : ∃ 𝔪₁ : ℝ, 1 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], 𝔪 ^ 32 ≤ (L : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-a) →
    ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m →
      1 / 7 ≤ m.im ∧ m.im ≤ 2 + Real.log 𝔪 ∧ |m.re| ≤ 1 ∧
        (Real.log 8 + min a 1 * Real.log 𝔪) / (4 * Real.pi) ≤ m.im := by
  obtain ⟨𝔪₀, h⟩ := freeRoot_central a ha (1 / 2) (by norm_num)
  refine ⟨max 1 𝔪₀, le_max_left _ _, fun 𝔪 h𝔪 L _ hL E hE m hm => ?_⟩
  have h1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have hL4 : 𝔪 ^ 4 ≤ (L : ℝ) := (pow_le_pow_right₀ h1 (by norm_num)).trans hL
  obtain ⟨r1, r2, -, -⟩ := (h 𝔪 ((le_max_right _ _).trans h𝔪) L hL4 E hE).2 m hm
  obtain ⟨b1, b2⟩ := cf_height h1 hE
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1
  have ha' : 0 ≤ min a 1 * Real.log 𝔪 := mul_nonneg (le_min ha.le zero_le_one) hlog
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have l16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have g1 := Real.log_two_gt_d9
  have g2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hpi := Real.pi_pos
  have hh : 0 < freeHeight E (1 / 𝔪) := by linarith
  have hc : 0 < (freeCenter E (1 / 𝔪)).im := by
    have : (freeCenter E (1 / 𝔪)).im = freeWidth E (1 / 𝔪) := by simp [freeCenter]
    rw [this]
    unfold freeWidth
    positivity
  obtain ⟨c1, c2⟩ := abs_le.1 r2
  have hlow : (Real.log 8 + min a 1 * Real.log 𝔪) / (4 * Real.pi) ≤ m.im := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_, hlow⟩
  · refine le_trans ?_ hlow
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have h3 : 2 * Real.pi * m.im ≤ 2 * Real.pi * (2 + Real.log 𝔪) := by
      nlinarith [mul_nonneg hlog (by linarith : (0 : ℝ) ≤ Real.pi - 3)]
    exact le_of_mul_le_mul_left h3 (by positivity)
  · have h3 := cf_abs_logRoot_re hc
    have h4 := (Complex.abs_re_le_norm _).trans r1
    rw [Complex.sub_re] at h4
    calc |m.re| = |(m.re - (Fourier.logRoot (freeCenter E (1 / 𝔪))).re) +
          (Fourier.logRoot (freeCenter E (1 / 𝔪))).re| := by rw [sub_add_cancel]
      _ ≤ 1 / 2 + 1 / 4 := (abs_add_le _ _).trans (add_le_add h4 h3)
      _ ≤ 1 := by norm_num

/-- `Y𝔪^{.0001} < 𝔪^{1/4}` for `𝔪 ≥ e^{40}` and `Y ≤ 2 + log 𝔪`. -/
private theorem cf_height_lt {𝔪 Y : ℝ} (h𝔪 : Real.exp 40 ≤ 𝔪) (hY : Y ≤ 2 + Real.log 𝔪) :
    Y * 𝔪 ^ (0.0001 : ℝ) < 𝔪 ^ (1 / 4 : ℝ) := by
  have h0 : 0 < 𝔪 := (Real.exp_pos _).trans_le h𝔪
  have hΛ : 40 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h0).2 h𝔪
  have h1 := Real.quadratic_le_exp_of_nonneg
    (by positivity : (0 : ℝ) ≤ 0.2499 * Real.log 𝔪)
  have h2 : 2 + Real.log 𝔪 < 𝔪 ^ (0.2499 : ℝ) := by
    rw [Real.rpow_def_of_pos h0, mul_comm (Real.log 𝔪)]
    nlinarith
  have e : 𝔪 ^ (1 / 4 : ℝ) = 𝔪 ^ (0.2499 : ℝ) * 𝔪 ^ (0.0001 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  rw [e]
  exact mul_lt_mul_of_pos_right (hY.trans_lt h2) (Real.rpow_pos_of_pos h0 _)

/-! ### The second moment of the lift -/

/-- The distance of `j` to zero on the cycle is the size of its centred representative. -/
private theorem cf_cyclicDist_zero {L : ℕ} [NeZero L] (j : ZMod L) :
    cyclicDist j 0 = j.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- `1 − cos t ≥ 2t²/π²` at the grid point of `j`, in the periodic distance. -/
private theorem cf_one_sub_re_char {L : ℕ} [NeZero L] (j : ZMod L) :
    8 * (cyclicDist j 0 : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (ZMod.stdAddChar j : ℂ).re := by
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set v : ℤ := j.valMinAbs with hv
  have hj : ((v : ℤ) : ZMod L) = j := ZMod.coe_valMinAbs j
  set t : ℝ := 2 * Real.pi * (v : ℝ) / L with ht
  have hre : (ZMod.stdAddChar j : ℂ).re = Real.cos t := by
    have h : (ZMod.stdAddChar j : ℂ) = Complex.exp ((t : ℂ) * Complex.I) := by
      conv_lhs => rw [← hj]
      rw [ZMod.stdAddChar_coe, ht]
      congr 1
      push_cast
      ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  have hvL : |(v : ℝ)| ≤ (L : ℝ) / 2 := by
    have h1 : v.natAbs ≤ L / 2 := ZMod.natAbs_valMinAbs_le j
    have h2 : ((v.natAbs : ℕ) : ℝ) ≤ (L : ℝ) / 2 :=
      (Nat.cast_le.mpr h1).trans Nat.cast_div_le
    rwa [Nat.cast_natAbs, Int.cast_abs] at h2
  have htπ : |t| ≤ Real.pi := by
    rw [ht, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos hL, div_le_iff₀ hL]
    have := mul_le_mul_of_nonneg_left hvL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  have hcos := Real.cos_le_one_sub_mul_cos_sq htπ
  have hsq : (cyclicDist j 0 : ℝ) ^ 2 = (v : ℝ) ^ 2 := by
    rw [cf_cyclicDist_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have e : 2 / Real.pi ^ 2 * t ^ 2 = 8 * (cyclicDist j 0 : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
    rw [hsq, ht]
    field_simp
    ring
  rw [hre]
  linarith

/-- The two unit frequencies `(1, 0)` and `(0, 1)` have `|ξ| ≤ 2π/L`. -/
private theorem cf_freqNorm_unit (L : ℕ) [NeZero L] :
    freqNorm L ((1, 0) : Site L) ≤ 2 * Real.pi / L ∧
      freqNorm L ((0, 1) : Site L) ≤ 2 * Real.pi / L := by
  have h1 : (cyclicDist (1 : ZMod L) 0 : ℝ) ≤ 1 := by
    have : cyclicDist (1 : ZMod L) 0 ≤ 1 := by
      rw [cf_cyclicDist_zero, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    exact_mod_cast this
  have h0 : (cyclicDist (0 : ZMod L) 0 : ℝ) = 0 := by
    rw [cf_cyclicDist_zero, ZMod.valMinAbs_zero]; simp
  have h : Real.sqrt ((cyclicDist (1 : ZMod L) 0 : ℝ) ^ 2) ≤ 1 := by
    rw [Real.sqrt_sq (Nat.cast_nonneg _)]; exact h1
  have hpos : 0 ≤ 2 * Real.pi / (L : ℝ) := by positivity
  have h2 := mul_le_of_le_one_right hpos h
  constructor
  · unfold freqNorm
    rw [h0]
    simpa using h2
  · unfold freqNorm
    rw [h0]
    simpa using h2

/-- The second moment of the shortest lift of `P₀(x) = γ|F_{0x}|²` from the bounds of Lemma 3
[fr:gap] at one size: `E|X|² ≤ π²C_g/(Yη²)`. The logarithmic lower bound at `ξ = 0` gives
`∑ P₀ ≤ 1`. -/
private theorem cf_lift (L : ℕ) [NeZero L] {𝔪 E cg Cg : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (hCg : 0 < Cg) (h : FreeGapHyp L 𝔪 E m cg Cg) :
    PathWarm.freeStepVar L (1 / 𝔪) (PathWarm.freeZ 𝔪 E m) ≤
      Real.pi ^ 2 * Cg / (m.im * (PathWarm.freeZ 𝔪 E m).im ^ 2) := by
  have hπ0 : 0 < Real.pi := Real.pi_pos
  set z : ℂ := PathWarm.freeZ 𝔪 E m with hz
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [hz, PathWarm.freeZ]
  have hη : 0 < z.im := by rw [hzim]; positivity
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set P : Site L → ℝ := fun x => 1 / 𝔪 * ‖Fourier.freeKernel L z 0 x‖ ^ 2 with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
  have hre : ∀ ξ : Site L, (freePhat L (1 / 𝔪) z ξ).re = ∑ x, P x * (Fourier.phase L ξ x).re := by
    intro ξ
    rw [freePhat, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => Complex.re_ofReal_mul _ _
  have hmass : ∑ x, P x ≤ 1 := by
    have h0 : ∀ x : Site L, (Fourier.phase L 0 x).re = 1 := fun x => by simp [Fourier.phase]
    have h1 := hre 0
    simp only [h0, mul_one] at h1
    have hf : freqNorm L (0 : Site L) = 0 := by
      have : (cyclicDist (0 : ZMod L) 0 : ℝ) = 0 := by
        rw [cf_cyclicDist_zero, ZMod.valMinAbs_zero]; simp
      simp [freqNorm, this]
    have h2 : freqNorm L (0 : Site L) / z.im ≤ 𝔪 ^ (0.0001 : ℝ) := by
      rw [hf, zero_div]; exact (Real.rpow_pos_of_pos h𝔪 _).le
    have h3 : cg * Real.log (1 + (freqNorm L (0 : Site L) / z.im) ^ 2) / m.im ≤
        1 - (freePhat L (1 / 𝔪) z 0).re := (h 0).2.2.2.1 h2
    rw [hf, h1] at h3
    simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.log_one, mul_zero] at h3
    linarith
  have hcoord : ∀ (ξ : Site L) (d : Site L → ℕ),
      (∀ x, 8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - (Fourier.phase L ξ x).re) →
      freqNorm L ξ ≤ 2 * Real.pi / L →
      ∑ x, P x * (d x : ℝ) ^ 2 ≤ Real.pi ^ 2 * Cg / (2 * (m.im * z.im ^ 2)) := by
    intro ξ d hd hξ
    have h1 : 1 - (freePhat L (1 / 𝔪) z ξ).re ≤ Cg * (freqNorm L ξ / z.im) ^ 2 / m.im :=
      (h ξ).2.2.1
    have h2 : 8 / (L : ℝ) ^ 2 * ∑ x, P x * (d x : ℝ) ^ 2 ≤
        1 - (freePhat L (1 / 𝔪) z ξ).re := by
      refine le_trans ?_ (sub_le_sub_right hmass _)
      rw [hre, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 := mul_le_mul_of_nonneg_left (hd x) (hP0 x)
      calc 8 / (L : ℝ) ^ 2 * (P x * (d x : ℝ) ^ 2)
          = P x * (8 * (d x : ℝ) ^ 2 / (L : ℝ) ^ 2) := by ring
        _ ≤ P x * (1 - (Fourier.phase L ξ x).re) := h3
        _ = P x - P x * (Fourier.phase L ξ x).re := by ring
    have h4 : Cg * (freqNorm L ξ / z.im) ^ 2 / m.im ≤
        Cg * (2 * Real.pi / L / z.im) ^ 2 / m.im := by
      have h5 : 0 ≤ freqNorm L ξ := by unfold freqNorm; positivity
      gcongr
    have h6 := h2.trans (h1.trans h4)
    have e : Cg * (2 * Real.pi / L / z.im) ^ 2 / m.im =
        8 / (L : ℝ) ^ 2 * (Real.pi ^ 2 * Cg / (2 * (m.im * z.im ^ 2))) := by
      field_simp
      ring
    rw [e] at h6
    exact le_of_mul_le_mul_left h6 (by positivity)
  have h1 := hcoord (1, 0) (fun x => cyclicDist x.1 0) (fun x => by
    have e : Fourier.phase L (1, 0) x = ZMod.stdAddChar x.1 := by
      simp only [Fourier.phase, one_mul, zero_mul, AddChar.map_zero_eq_one, mul_one]
    rw [e]; exact cf_one_sub_re_char x.1) (cf_freqNorm_unit L).1
  have h2 := hcoord (0, 1) (fun x => cyclicDist x.2 0) (fun x => by
    have e : Fourier.phase L (0, 1) x = ZMod.stdAddChar x.2 := by
      simp only [Fourier.phase, one_mul, zero_mul, AddChar.map_zero_eq_one]
    rw [e]; exact cf_one_sub_re_char x.2) (cf_freqNorm_unit L).2
  have e : Real.pi ^ 2 * Cg / (m.im * z.im ^ 2) = Real.pi ^ 2 * Cg / (2 * (m.im * z.im ^ 2)) +
      Real.pi ^ 2 * Cg / (2 * (m.im * z.im ^ 2)) := by
    field_simp
    ring
  have e2 : PathWarm.freeStepVar L (1 / 𝔪) z =
      (∑ x, P x * (cyclicDist x.1 0 : ℝ) ^ 2) + ∑ x, P x * (cyclicDist x.2 0 : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
  rw [e, e2]
  exact add_le_add h1 h2

/-! ### The two terms of `Δ` -/

/-- The node times are nonnegative. -/
private theorem cf_gridTime_nonneg {n : ℕ} (g : GridNodes n) (i : ℕ) : 0 ≤ gridTime g i := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- `CY^{−.15} ≤ ε` for all large `𝔪` when `4πY ≥ log 8 + a log 𝔪`, `a > 0`. -/
private theorem cf_first_term {a C ε : ℝ} (ha : 0 < a) (hC : 0 < C) (hε : 0 < ε) :
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → 𝔪₁ ≤ 𝔪 → ∀ Y : ℝ,
      (Real.log 8 + a * Real.log 𝔪) / (4 * Real.pi) ≤ Y → C * Y ^ (-(0.15 : ℝ)) ≤ ε := by
  have t1 : Filter.Tendsto (fun 𝔪 : ℝ => (Real.log 8 + a * Real.log 𝔪) / (4 * Real.pi))
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_left _ _
      (Real.tendsto_log_atTop.const_mul_atTop ha)).atTop_div_const (by positivity)
  have t2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.15)).comp t1).const_mul C
  rw [mul_zero] at t2
  obtain ⟨𝔪₁, h⟩ := Filter.eventually_atTop.1 (t2.eventually (Iic_mem_nhds hε))
  refine ⟨𝔪₁, fun 𝔪 h1 h𝔪 Y hY => le_trans ?_ (h 𝔪 h𝔪)⟩
  have hpos : 0 < (Real.log 8 + a * Real.log 𝔪) / (4 * Real.pi) := by
    have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have := Real.log_nonneg h1
    positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hY (by norm_num)) hC.le

/-- `𝔟^{−ϑ} ≤ ε` for all large `𝔪` when `𝔟 ≥ 1` and `𝔪 ≤ 𝔟^{A_b}`; for `A_b ≤ 0` the premises
exclude `𝔪 > 1`. -/
private theorem cf_second_term {ϑ ε : ℝ} (hϑ : 0 < ϑ) (hε : 0 < ε) (Ab : ℝ) :
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 1 ≤ 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-ϑ) ≤ ε := by
  rcases le_or_gt Ab 0 with hA | hA
  · refine ⟨2, fun 𝔪 𝔟 h𝔪 h𝔟 h => ?_⟩
    have := Real.rpow_le_one_of_one_le_of_nonpos h𝔟 hA
    linarith
  · have t := tendsto_rpow_neg_atTop (div_pos hϑ hA)
    obtain ⟨𝔪₁, h⟩ := Filter.eventually_atTop.1 (t.eventually (Iic_mem_nhds hε))
    refine ⟨max 1 𝔪₁, fun 𝔪 𝔟 h𝔪 h𝔟 hb => le_trans ?_ (h 𝔪 ((le_max_right _ _).trans h𝔪))⟩
    have h0 : 0 < 𝔪 := lt_of_lt_of_le one_pos ((le_max_left _ _).trans h𝔪)
    have hb0 : 0 < 𝔟 := by linarith
    calc 𝔟 ^ (-ϑ) = (𝔟 ^ Ab) ^ (-(ϑ / Ab)) := by
          rw [← Real.rpow_mul hb0.le]
          congr 1
          field_simp
      _ ≤ 𝔪 ^ (-(ϑ / Ab)) :=
          Real.rpow_le_rpow_of_nonpos h0 hb (neg_nonpos.2 (div_pos hϑ hA).le)

/-! ### The fields of the record -/

/-- R1 at the central frame: projections of `StageFrame`. -/
theorem centralFrame_base (aE cg Cg : ℝ) : (centralFrame aE cg Cg).BaseOK := by
  intro Ab
  refine ⟨0, fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k _ h => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h8, h10, h11⟩

/-- R2 at the central frame (`c₀ = 1/7`, `C₀ = 1`): `freeRoot_central` at `ε = 1/2` and
`|Re logRoot| ≤ 1/4`. -/
theorem centralFrame_root (aE cg Cg : ℝ) (haE : 0 < aE) :
    (centralFrame aE cg Cg).RootOK (1 / 7) 1 := by
  obtain ⟨𝔪₁, h1, h⟩ := cf_root aE haE
  refine fun Ab => ⟨𝔪₁, fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hf => ?_⟩
  obtain ⟨-, -, -, -, h5, -, h7, h8, -⟩ := hf
  obtain ⟨a1, a2, a3, -⟩ := h 𝔪 h𝔪 l h5 E h7 m h8
  exact ⟨a1, by rwa [one_mul], a3⟩

/-- R3 at the central frame (`c_f = c_g/7`, `C_f = π²C_g`): `FreeGapRange` at `𝔪′ = 𝔪`, the
bounds `symbolBounds_of_freeGapHyp`, and the lift second moment. -/
theorem centralFrame_symbol (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    (centralFrame aE cg Cg).SymbolOK (cg / 7) (Real.pi ^ 2 * Cg) := by
  obtain ⟨𝔪₁, h1, h⟩ := cf_root aE haE
  refine fun Ab => ⟨max 𝔪₁ (Real.exp 40), fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hf => ?_⟩
  obtain ⟨-, -, -, -, h5, -, h7, h8, h9, -⟩ := hf
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := h1.trans h𝔪₁
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨a1, a2, -, -⟩ := h 𝔪 h𝔪₁ l h5 E h7 m h8
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := by
    refine h9 𝔪 ?_ le_rfl m h8
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  have hYm := cf_height_lt ((le_max_right _ _).trans h𝔪) a2
  exact ⟨symbolBounds_of_freeGapHyp l hcg hCg h𝔪1 a1 hYm hgap,
    cf_lift l h𝔪0 (by linarith) hCg hgap⟩

/-- R4 at the central frame: definitional (`startEvent'`). -/
theorem centralFrame_start (aE cg Cg : ℝ) : (centralFrame aE cg Cg).StartOK cg := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hω
  exact ⟨hω.1.2, hω.2⟩

/-- R5 at the central frame: `Δ = CY^{−.15} + 𝔟^{−ϑ} → 0` (`freeRoot_central`). -/
theorem centralFrame_delta (aE cg Cg : ℝ) (haE : 0 < aE) : (centralFrame aE cg Cg).DeltaOK := by
  intro t8 hϑ hC ε hε Ab
  obtain ⟨𝔪₁, h1, h⟩ := cf_root aE haE
  obtain ⟨𝔪₂, h2⟩ := cf_first_term (lt_min haE one_pos) hC (half_pos hε)
  obtain ⟨𝔪₃, h3⟩ := cf_second_term hϑ (half_pos hε) Ab
  refine ⟨max 𝔪₁ (max 𝔪₂ 𝔪₃), fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hf => ?_⟩
  obtain ⟨b1, -, b3, -, h5, -, h7, h8, -, -, hk⟩ := hf
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪₂ : 𝔪₂ ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪₃ : 𝔪₃ ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  obtain ⟨a1, -, -, a4⟩ := h 𝔪 h𝔪₁ l h5 E h7 m h8
  have hY : 0 < m.im := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by
    have hs : 0 ≤ dExp * Real.log 𝔟 := by
      rw [← hk.2.2.1]
      exact cf_gridTime_nonneg g _
    have hd : (0 : ℝ) < dExp := by norm_num [dExp]
    have hlog : 0 ≤ Real.log 𝔟 := nonneg_of_mul_nonneg_right hs hd
    exact (Real.log_nonneg_iff b1).1 hlog
  have e1 := h2 𝔪 (h1.trans h𝔪₁) h𝔪₂ m.im a4
  have e2 := h3 𝔪 𝔟 h𝔪₃ h𝔟1 b3
  change 0 ≤ t8.C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-t8.ϑ) ∧
    t8.C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-t8.ϑ) ≤ ε
  exact ⟨by positivity, by linarith⟩

/-- R6 at the central frame: `PassiveBound` of `ClGood'` at the last node of `g|k₀`, with
`stagePreE_zero`. -/
theorem centralFrame_pass (aE cg Cg : ℝ) : (centralFrame aE cg Cg).PassOK := by
  refine fun Ab => ⟨0, ?_⟩
  intro B₀ DS aρ CF t2 t6 t8 L₀ Ag 𝔪 𝔟 l _ E m n Ωs _ g N k Fam _ _ hf ω hω ℰ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hk⟩ := hf
  have hkn : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hmin : min (k 0) n = k 0 := min_eq_left hkn
  have hP := hω.1.1.2.2.2
  simp only at hP
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ le_rfl, trunc_time g (k 0) _ le_rfl,
    trunc_root E (1 / 𝔪) _ m g (k 0) ω _ le_rfl, hmin] at hP
  rw [stagePreE_zero]
  exact fun w hw x => (hP w hw x).1

/-- The central frame has the record assembled from its field lemmas. -/
theorem centralFrame_ok (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    (centralFrame aE cg Cg).OK (1 / 7) 1 (cg / 7) (Real.pi ^ 2 * Cg) cg := by
  exact ⟨centralFrame_base aE cg Cg, centralFrame_root aE cg Cg haE,
    centralFrame_symbol aE cg Cg haE hcg hCg, centralFrame_start aE cg Cg,
    centralFrame_delta aE cg Cg haE, centralFrame_pass aE cg Cg⟩

end Anderson2D.Stage
