module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.Free.Kernel
public import Anderson2D.Free.Central

/-!
# The free root near zero energy

On `𝔪^{−.003}/4 ≤ |E| ≤ e₀` the free equation has exactly one root at every size
`𝔪^{1/3} ≤ 𝔪′ ≤ 𝔪`; it lies in the rectangle of §19.1 and satisfies (19.2) [ts:root].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol
open Filter Topology

noncomputable section

namespace Anderson2D.PathWarm

/-! ### The leading term -/

/-- For `Im z > 0`, `A(z) = (2π)⁻¹ · i(log 16 − Log(−iz))`. -/
private lemma zr_logRoot_eq {z : ℂ} (hz : 0 < z.im) :
    logRoot z = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (Complex.I * ((Real.log 16 : ℂ) - Complex.log (-Complex.I * z))) := by
  have hre : 0 < (-Complex.I * z).re := by simpa using hz
  have hne : -Complex.I * z ≠ 0 := fun h => by simp [h] at hre
  have harg : (-Complex.I * z).arg ≠ Real.pi := fun h => by
    rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
  unfold logRoot
  rw [div_eq_mul_inv (16 : ℂ), show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num,
    Complex.log_ofReal_mul (by norm_num) (inv_ne_zero hne), Complex.log_inv _ harg]
  push_cast
  ring

/-- The real part of `A(z)` lies in `[−1/4, 1/4]` for `Im z > 0` (§19.1, leading term). -/
private lemma zr_abs_logRoot_re {z : ℂ} (hz : 0 < z.im) : |(logRoot z).re| ≤ 1 / 4 := by
  have hre : 0 ≤ (-Complex.I * z).re := by simpa using hz.le
  have harg := Complex.abs_arg_le_pi_div_two_iff.mpr hre
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [zr_logRoot_eq hz, Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im,
    Complex.log_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add, zero_add]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  calc (2 * Real.pi)⁻¹ * |(-Complex.I * z).arg| ≤ (2 * Real.pi)⁻¹ * (Real.pi / 2) := by gcongr
    _ = 1 / 4 := by field_simp; ring

/-- The imaginary part of `A(z)`: `2π Im A(z) = log 16 − log |z|` for `Im z > 0`. -/
private lemma zr_logRoot_im {z : ℂ} (hz : 0 < z.im) :
    2 * Real.pi * (logRoot z).im = Real.log 16 - Real.log ‖z‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [zr_logRoot_eq hz, Complex.im_ofReal_mul]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re,
    Complex.log_re, zero_mul, one_mul, zero_add, norm_mul, norm_neg, Complex.norm_I]
  field_simp

/-! ### The rectangle -/

/-- The fixed-point step of §19.1 near zero: for `|E| ≤ 1/1024`, `γ ≤ |E|²/16` and the explicit
size conditions, the free equation at `γ` has exactly one root, with `|Re m| ≤ 1/2` and
`h_*/(4π) ≤ Im m ≤ h_*/π`, `h_* = log(16/|E|)`. -/
private lemma zero_root_core (r₀ C₀ H₂ : ℝ) (hC₀ : 0 < C₀)
    (hB : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ r₀ → ‖freeTorusAvg z - logRoot z‖ ≤ C₀ * ‖z‖)
    (hH₂ : ∀ h : ℝ, H₂ ≤ h → (Real.pi / 2 + Real.log 4 + Real.log (1 + h)) / h ≤ 1 / 48)
    (h2π : 2 * Real.pi ≤ H₂) (L : ℕ) [NeZero L] {E γ : ℝ} (hγ : 0 < γ) (hE0 : 0 < |E|)
    (hE1 : |E| ≤ 1 / 1024) (hr : 3 * |E| ≤ r₀) (hC : 3 * C₀ * |E| ≤ 1 / 48)
    (hHE : H₂ ≤ Real.log (8 / |E|)) (hγE : γ ≤ |E| ^ 2 / 16)
    (hL : 48 * (256 * Real.pi ^ 4) ≤ L * γ ^ 2) :
    (∃! m : ℂ, FreeRoot L E γ m) ∧ ∀ m : ℂ, FreeRoot L E γ m →
      |m.re| ≤ 1 / 2 ∧ Real.log (16 / |E|) / (4 * Real.pi) ≤ m.im ∧
        m.im ≤ Real.log (16 / |E|) / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
  have hEγ : 0 < |E| + γ := by positivity
  have hγE' : γ ≤ |E| := by nlinarith [mul_le_mul_of_nonneg_left hE1 hE0.le]
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  -- `h_*`
  have hhs : Real.log (16 / |E|) = Real.log 16 - Real.log |E| :=
    Real.log_div (by norm_num) hE0.ne'
  have hlogE : Real.log |E| ≤ -(10 * Real.log 2) := by
    have := Real.log_le_log hE0 hE1
    rwa [one_div, Real.log_inv, show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow,
      Nat.cast_ofNat] at this
  have hhs9 : 9 ≤ Real.log (16 / |E|) := by rw [hhs]; linarith
  have hhh : freeHeight E γ = Real.log 16 - Real.log (|E| + γ) := by
    rw [freeHeight, Real.log_div (by norm_num) hEγ.ne']
  have hh_low : H₂ ≤ freeHeight E γ := by
    refine hHE.trans ?_
    rw [freeHeight]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hE0 hEγ]
    nlinarith
  have hh2π : 2 * Real.pi ≤ freeHeight E γ := h2π.trans hh_low
  have hh0 : 0 < freeHeight E γ := by linarith
  have hh_up : freeHeight E γ ≤ Real.log (16 / |E|) := by
    rw [freeHeight]
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hE0 (by linarith))
  have hhs_le : Real.log (16 / |E|) ≤ 16 / |E| := by
    have := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 16) hE0)
    linarith
  have hγh : γ * freeHeight E γ ≤ |E| := by
    calc γ * freeHeight E γ ≤ γ * (16 / |E|) := by
          gcongr; exact hh_up.trans hhs_le
      _ ≤ |E| ^ 2 / 16 * (16 / |E|) := by gcongr
      _ = |E| := by field_simp
  have hw : 2 * Real.pi * freeWidth E γ = γ * freeHeight E γ := by
    rw [freeWidth]; field_simp
  have hw0 : 0 < freeWidth E γ := by
    rw [freeWidth]; exact div_pos (mul_pos hγ hh0) (by positivity)
  have hwE : freeWidth E γ ≤ |E| := by nlinarith
  have hγw : γ ≤ freeWidth E γ := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * Real.pi)
    nlinarith
  have hP : 0 < (L : ℝ) * γ ^ 2 := lt_of_lt_of_le (by positivity) hL
  have hLw : (L : ℝ) * γ ^ 2 ≤ L * freeWidth E γ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ.le hγw 2) (Nat.cast_nonneg L)
  -- the budget
  have hδ : freeBudget L E γ C₀ ≤ 1 / 12 := by
    unfold freeBudget
    have b1 := hH₂ _ hh_low
    have b2 : 2 * Real.pi * C₀ * |E| / freeHeight E γ ≤ C₀ * |E| := by
      rw [div_le_iff₀ hh0]
      nlinarith [mul_nonneg hC₀.le (abs_nonneg E)]
    have b3 : 3 * C₀ * γ / 2 ≤ 1 / 96 := by nlinarith
    have b4 : 256 * Real.pi ^ 4 / (L * γ ^ 2 * freeHeight E γ ^ 3) ≤ 1 / 48 := by
      have hh3 : 1 ≤ freeHeight E γ ^ 3 := one_le_pow₀ (by linarith)
      have hP3 : (L : ℝ) * γ ^ 2 ≤ L * γ ^ 2 * freeHeight E γ ^ 3 :=
        le_mul_of_one_le_right hP.le hh3
      rw [div_le_iff₀ (lt_of_lt_of_le hP hP3)]
      linarith
    nlinarith [mul_nonneg hC₀.le (abs_nonneg E)]
  have hr' : |E| + 2 * freeWidth E γ ≤ r₀ := by linarith
  obtain ⟨m, hm, -, hmA⟩ := freeRoot_budget r₀ C₀ hB L E γ hγ hh2π hr' (hδ.trans (by norm_num))
  have hc1 : C₀ * (|E| + 2 * freeWidth E γ) ≤ 1 / 48 := by
    have := mul_le_mul_of_nonneg_left (by linarith : |E| + 2 * freeWidth E γ ≤ 3 * |E|) hC₀.le
    linarith
  have hc2 : 16 * Real.pi / (L * freeWidth E γ ^ 2) ≤ 1 / 48 := by
    have hPw : 0 < (L : ℝ) * freeWidth E γ ^ 2 := lt_of_lt_of_le hP hLw
    rw [div_le_iff₀ hPw]
    have h3 : 1 ≤ Real.pi ^ 3 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 hpi.le]
  have hmA' : ‖m - logRoot (freeCenter E γ)‖ ≤ 1 / 8 := by linarith
  -- the centre
  have hc_re : (freeCenter E γ).re = E := by simp [freeCenter]
  have hc_im : (freeCenter E γ).im = freeWidth E γ := by simp [freeCenter]
  have hcpos : 0 < (freeCenter E γ).im := by rw [hc_im]; exact hw0
  have hAre := zr_abs_logRoot_re hcpos
  have hAim := zr_logRoot_im hcpos
  have hcn_low : |E| ≤ ‖freeCenter E γ‖ := by
    have := Complex.abs_re_le_norm (freeCenter E γ)
    rwa [hc_re] at this
  have hcn_up : ‖freeCenter E γ‖ ≤ |E| + freeWidth E γ := by
    calc ‖freeCenter E γ‖ = ‖(E : ℂ) + Complex.I * (freeWidth E γ : ℝ)‖ := rfl
      _ ≤ ‖(E : ℂ)‖ + ‖Complex.I * ((freeWidth E γ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |E| + freeWidth E γ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw0]
  have hlogc_low : Real.log |E| ≤ Real.log ‖freeCenter E γ‖ := Real.log_le_log hE0 hcn_low
  have hlogc_up : Real.log ‖freeCenter E γ‖ ≤ Real.log 2 + Real.log |E| := by
    rw [← Real.log_mul two_ne_zero hE0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hre := Complex.abs_re_le_norm (m - logRoot (freeCenter E γ))
  have him := Complex.abs_im_le_norm (m - logRoot (freeCenter E γ))
  rw [Complex.sub_re] at hre
  rw [Complex.sub_im] at him
  have hre' := abs_le.mp (hre.trans hmA')
  have him' := abs_le.mp (him.trans hmA')
  have hprop : |m.re| ≤ 1 / 2 ∧ Real.log (16 / |E|) / (4 * Real.pi) ≤ m.im ∧
      m.im ≤ Real.log (16 / |E|) / Real.pi := by
    refine ⟨?_, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub m.re (logRoot (freeCenter E γ)).re
      have := abs_le.mp hAre
      rw [abs_le]
      constructor <;> linarith [hre'.1, hre'.2]
    · rw [div_le_iff₀ (by positivity)]
      have e2 := mul_le_mul_of_nonneg_left him'.1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    · rw [le_div_iff₀ hpi]
      have e1 := mul_le_mul_of_nonneg_left him'.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
  exact ⟨⟨m, hm, fun m' hm' => freeRoot_unique L E γ hγ hm' hm⟩, fun m' hm' => by
    rw [freeRoot_unique L E γ hγ hm' hm]; exact hprop⟩

/-- (19.2) [ts:root] from the rectangle: for `|E| ≤ 1/1024`, `1/𝔪' ≤ |E|`, `|Re m| ≤ 1/2` and
`h_*/(4π) ≤ Im m ≤ h_*/π`, the root satisfies `TsRoot` with `c = 1/(4π)`, `C = 5` and
`|α − E| ≤ 1/𝔪'`. -/
private lemma zero_root_ts {q E : ℝ} {m : ℂ} (hq : 0 < q) (hE0 : 0 < |E|)
    (hE1 : |E| ≤ 1 / 1024) (hγ : 1 / q ≤ |E|) (hre : |m.re| ≤ 1 / 2)
    (hlow : Real.log (16 / |E|) / (4 * Real.pi) ≤ m.im)
    (hup : m.im ≤ Real.log (16 / |E|) / Real.pi) :
    TsRoot q E m (1 / (4 * Real.pi)) 5 ∧ |(freeZ q E m).re - E| ≤ 1 / q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set γ : ℝ := 1 / q with hγ_def
  have hγ0 : 0 < γ := by positivity
  have hEγ : 0 < |E| + γ := by positivity
  have hEγ1 : |E| + γ < 1 := by linarith
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hhs : Real.log (16 / |E|) = Real.log 16 - Real.log |E| :=
    Real.log_div (by norm_num) hE0.ne'
  have hlogE : Real.log |E| ≤ -(10 * Real.log 2) := by
    have := Real.log_le_log hE0 hE1
    rwa [one_div, Real.log_inv, show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow,
      Nat.cast_ofNat] at this
  have hhs9 : 9 ≤ Real.log (16 / |E|) := by rw [hhs]; linarith
  -- the height `h(E)`
  have hL1 : 0 ≤ Real.log (1 / (|E| + γ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hEγ]; linarith)
  have hhE : heightFn q E = 1 + Real.log (1 / (|E| + γ)) := by
    unfold heightFn
    rw [max_eq_right hL1]
  have hL1e : Real.log (1 / (|E| + γ)) = -Real.log (|E| + γ) := by
    rw [one_div, Real.log_inv]
  have hlogEγ_low : Real.log |E| ≤ Real.log (|E| + γ) := Real.log_le_log hE0 (by linarith)
  have hlogEγ_up : Real.log (|E| + γ) ≤ Real.log 2 + Real.log |E| := by
    rw [← Real.log_mul two_ne_zero hE0.ne']
    exact Real.log_le_log hEγ (by linarith)
  have hhE_le : heightFn q E ≤ Real.log (16 / |E|) := by rw [hhE, hhs, hL1e]; linarith
  have hhs_le : Real.log (16 / |E|) ≤ 4 * heightFn q E := by
    rw [hhE, hhs, hL1e]; linarith
  have hhE1 : 1 ≤ heightFn q E := Defs_one_le_heightFn q E
  -- the point `z`
  have hzre : (freeZ q E m).re - E = γ * m.re := by simp [freeZ, hγ_def]
  have hαE : |(freeZ q E m).re - E| ≤ γ / 2 := by
    rw [hzre, abs_mul, abs_of_pos hγ0]
    calc γ * |m.re| ≤ γ * (1 / 2) := by gcongr
      _ = γ / 2 := by ring
  have hαE' := abs_le.mp hαE
  have hmim : 1 / 2 ≤ m.im := by
    refine le_trans ?_ hlow
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · linarith
  · refine le_trans ?_ hlow
    rw [one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hhE_le (by positivity)
  · calc m.im ≤ Real.log (16 / |E|) / Real.pi := hup
      _ ≤ 4 * heightFn q E / Real.pi := by gcongr
      _ ≤ 5 * heightFn q E := by
        rw [div_le_iff₀ hpi]; nlinarith
  · have := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_nonneg (by linarith : 0 ≤ m.im)] at this
    linarith
  · calc |(freeZ q E m).re - E| ≤ γ / 2 := hαE
      _ ≤ 5 / q := by rw [hγ_def] at hγ0 ⊢; linarith [show 5 / q = 5 * (1 / q) by ring]
  · have hab : |E| - |(freeZ q E m).re| ≤ |(freeZ q E m).re - E| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub E _
    calc 1 / (4 * Real.pi) * |E| ≤ |E| / 2 := by
          rw [one_div, ← div_eq_inv_mul]
          exact div_le_div_of_nonneg_left hE0.le (by norm_num) (by linarith)
      _ ≤ |(freeZ q E m).re| := by linarith
  · have hab : |(freeZ q E m).re| - |E| ≤ |(freeZ q E m).re - E| :=
      abs_sub_abs_le_abs_sub _ E
    linarith
  · exact hαE.trans (by linarith)

/-! ### The theorem -/

/-- §19.1, part near zero: at every size `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪` the free equation has exactly one
root; it lies in the rectangle `|α − E| ≤ γ`, `h_*/(4π) ≤ Y ≤ h_*/π`, `h_* = log(16/|E|)`, and
satisfies (19.2) [ts:root]. -/
theorem zero_root : ∃ e₀ c C 𝔪₀ : ℝ, 0 < e₀ ∧ 0 < c ∧ 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) →
    ∀ E : ℝ, 𝔪 ^ (-(0.003 : ℝ)) / 4 ≤ |E| → |E| ≤ e₀ →
      (∃! m : ℂ, FreeRoot L E (1 / 𝔪') m) ∧ ∀ m : ℂ, FreeRoot L E (1 / 𝔪') m →
        TsRoot 𝔪' E m c C ∧ |(freeZ 𝔪' E m).re - E| ≤ 1 / 𝔪' ∧
        Real.log (16 / |E|) / (4 * Real.pi) ≤ m.im ∧ m.im ≤ Real.log (16 / |E|) / Real.pi := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hB⟩ := freeTorusAvg_sub_logRoot
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the size above which `(π/2 + log 4 + log (1 + h))/h ≤ 1/48`
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, ∀ h : ℝ, H₁ ≤ h →
      (Real.pi / 2 + Real.log 4 + Real.log (1 + h)) / h ≤ 1 / 48 := by
    have t1 : Tendsto (fun h : ℝ => (Real.pi / 2 + Real.log 4) / h) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have t2 : Tendsto (fun h : ℝ => Real.log (1 + h) / h) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id)
      refine this.congr fun h => ?_
      simp only [Function.comp, pow_one, one_mul, id]
      ring_nf
    have t3 : Tendsto (fun h : ℝ => (Real.pi / 2 + Real.log 4) / h + Real.log (1 + h) / h)
        atTop (𝓝 0) := by simpa using t1.add t2
    obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp
      (t3.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48)))
    refine ⟨H₁, fun h hh => ?_⟩
    have := hH₁ h hh
    rwa [← add_div] at this
  set H₂ : ℝ := max H₁ (2 * Real.pi) with hH₂_def
  have hH₂ : ∀ h : ℝ, H₂ ≤ h → (Real.pi / 2 + Real.log 4 + Real.log (1 + h)) / h ≤ 1 / 48 :=
    fun h hh => hH₁ h ((le_max_left _ _).trans hh)
  have h2π : 2 * Real.pi ≤ H₂ := le_max_right _ _
  -- the energy bound
  set e₀ : ℝ := min (min (1 / 1024) (r₀ / 3)) (min (1 / (144 * C₀)) (8 * Real.exp (-H₂)))
    with he₀_def
  have he₀0 : 0 < e₀ := by positivity
  -- the size bound
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 1 ≤ 𝔪 ∧ 𝔪 ^ (-(1 / 3 - 0.006 : ℝ)) ≤ 1 / 256 ∧
      48 * (256 * Real.pi ^ 4) ≤ 𝔪 ^ 5 :=
    (eventually_ge_atTop 1).and
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3 - 0.006)).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))).and
        ((tendsto_pow_atTop (by norm_num : 5 ≠ 0)).eventually_ge_atTop _))
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.mp hev
  refine ⟨e₀, 1 / (4 * Real.pi), 5, 𝔪₀, he₀0, by positivity, by norm_num, ?_⟩
  intro 𝔪 h𝔪 𝔪' h𝔪'1 h𝔪'2 L _ _ hL E hE1 hE2
  obtain ⟨h1, hq, h5⟩ := h𝔪₀ 𝔪 h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h13 : 0 < 𝔪 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have h𝔪'0 : 0 < 𝔪' := lt_of_lt_of_le h13 h𝔪'1
  have hγ0 : 0 < 1 / 𝔪' := by positivity
  have ht0 : 0 ≤ 𝔪 ^ (-(0.003 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have hE0 : 0 < |E| := by
    refine lt_of_lt_of_le ?_ hE1
    have : 0 < 𝔪 ^ (-(0.003 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
    positivity
  -- `γ ≤ |E|²/16`
  have hp : (𝔪 ^ (-(0.003 : ℝ))) ^ 2 = 𝔪 ^ (-(0.006 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
  have hγ13 : 1 / 𝔪' ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg h𝔪0.le, one_div]
    exact inv_anti₀ h13 h𝔪'1
  have hsplit : 𝔪 ^ (-(1 / 3 : ℝ)) =
      𝔪 ^ (-(1 / 3 - 0.006 : ℝ)) * 𝔪 ^ (-(0.006 : ℝ)) := by
    rw [← Real.rpow_add h𝔪0]; norm_num
  have hp0 : 0 ≤ 𝔪 ^ (-(0.006 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have hE2sq : (𝔪 ^ (-(0.003 : ℝ))) ^ 2 / 16 ≤ |E| ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hE1 2
    nlinarith
  have hγE : 1 / 𝔪' ≤ |E| ^ 2 / 16 := by
    calc 1 / 𝔪' ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := hγ13
      _ = 𝔪 ^ (-(1 / 3 - 0.006 : ℝ)) * 𝔪 ^ (-(0.006 : ℝ)) := hsplit
      _ ≤ 1 / 256 * 𝔪 ^ (-(0.006 : ℝ)) := by gcongr
      _ ≤ |E| ^ 2 / 16 := by rw [← hp]; linarith
  -- the side
  have hLγ : 48 * (256 * Real.pi ^ 4) ≤ L * (1 / 𝔪') ^ 2 := by
    have hq1 : 1 / 𝔪 ≤ 1 / 𝔪' := one_div_le_one_div_of_le h𝔪'0 h𝔪'2
    have hsq : (1 / 𝔪) ^ 2 ≤ (1 / 𝔪') ^ 2 := pow_le_pow_left₀ (by positivity) hq1 2
    calc 48 * (256 * Real.pi ^ 4) ≤ 𝔪 ^ 5 := h5
      _ = 𝔪 ^ 7 * (1 / 𝔪) ^ 2 := by field_simp
      _ ≤ L * (1 / 𝔪) ^ 2 := by gcongr
      _ ≤ L * (1 / 𝔪') ^ 2 := by gcongr
  -- the energy conditions
  have hE1024 : |E| ≤ 1 / 1024 := hE2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr : 3 * |E| ≤ r₀ := by
    have := hE2.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hC : 3 * C₀ * |E| ≤ 1 / 48 := by
    have h := hE2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hHE : H₂ ≤ Real.log (8 / |E|) := by
    have h := hE2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hE0]
    calc Real.exp H₂ * |E| ≤ Real.exp H₂ * (8 * Real.exp (-H₂)) := by gcongr
      _ = 8 := by rw [Real.exp_neg]; field_simp
  obtain ⟨hex, hall⟩ := zero_root_core r₀ C₀ H₂ hC₀ hB hH₂ h2π L hγ0 hE0 hE1024 hr hC hHE hγE hLγ
  refine ⟨hex, fun m hm => ?_⟩
  obtain ⟨hre, hlow, hup⟩ := hall m hm
  obtain ⟨hts, hα⟩ := zero_root_ts h𝔪'0 hE0 hE1024 (by
    have : 1 / 𝔪' ≤ |E| ^ 2 / 16 := hγE
    nlinarith [mul_le_mul_of_nonneg_left hE1024 hE0.le]) hre hlow hup
  exact ⟨hts, hα, hlow, hup⟩

end Anderson2D.PathWarm
