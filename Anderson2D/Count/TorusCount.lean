module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs
public import Anderson2D.Count.DensityDefs
public import Anderson2D.Count.PlaneAtom

/-!
# The torus count

The torus clause of the counting part of Theorem 1 [thm:bulk], §48 [sec:window].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-! ### The window -/

/-- A point of the window `I_E` satisfies the premise of (48.1) [win:scales]. -/
private theorem torusCount_window_abs {M a E v : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hv : v ∈ energyWindow M a E) : |v - E| ≤ 2 * (a + 1) / scale M E := by
  have hK : 0 < scale M E := (scale_bounds hM E).1
  have h1 : |v - E| ≤ a / scale M E := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) hK.le)

/-- `K_E ≥ log M ≥ 1` for `M ≥ 3` once `log M ≤ K_E`. -/
private theorem torusCount_one_le_scale {M E : ℝ} (hM : 3 ≤ M)
    (h : Real.log M ≤ 1 * scale M E) : 1 ≤ scale M E := by
  have h3 : Real.exp 1 ≤ M := by linarith [Real.exp_one_lt_d9]
  have : 1 ≤ Real.log M := (Real.le_log_iff_exp_le (by linarith)).2 h3
  linarith

/-- The exponent row of (48.9) [win:largemass]: with `X / R = e^{4K}` the power `√M R²` is
absorbed, uniformly for `log M ≤ K` and `K` above a threshold depending on `c_v` and `q`. -/
private theorem torusCount_large_exponent {M K cv q : ℝ} (hcv : 0 < cv) (hq : 0 ≤ q)
    (hK : 1 ≤ K) (hlog : Real.log M ≤ K) (hKq : (3 + 4 * q) / cv ≤ K) :
    Real.log M / 2 + 2 * (q * K) + Real.exp K ≤ cv / 2 * Real.exp (4 * K) := by
  have he : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have he3 : K ≤ Real.exp (3 * K) := by linarith [Real.add_one_le_exp (3 * K)]
  have hc : 3 + 4 * q ≤ Real.exp (3 * K) * cv := (div_le_iff₀ hcv).1 (hKq.trans he3)
  have h4 : Real.exp (4 * K) = Real.exp (3 * K) * Real.exp K := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : q * K ≤ q * Real.exp K := mul_le_mul_of_nonneg_left he hq
  have h6 := mul_le_mul_of_nonneg_right hc (Real.exp_pos K).le
  rw [h4]
  linarith

/-! ### The three theorems -/

/-- (48.8) [win:smallmass] on tori of side at least `e^{BK_E}`, from (48.5) [win:physical]. -/
theorem torusSmall_of_row (hR : RowTarget) :
    ∀ κ a B : ℝ, 0 < κ → κ < 4 → 0 < a → 0 < B →
      ∃ cLow c C M₀ : ℝ, 0 < cLow ∧ cLow ≤ 1 / 2 ∧ 0 < c ∧ 0 < C ∧ 1 < M₀ ∧
        ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ (l : ℕ) [NeZero l],
          Real.exp (B * scale M E) ≤ (l : ℝ) → ∀ cHigh : ℝ,
          (∫ ω, (torusCounts (l := l) M a E cLow cHigh ω).small ∂noiseLaw l) / (l : ℝ) ^ 2 ≤
            C * Real.exp (-c * scale M E) * (height M E ^ 2 / M) := by
  intro κ a B hκ hκ4 ha hB
  obtain ⟨b₀, Ck, CL, hb₀, hCk, hCL, hrow⟩ := hR κ a hκ hκ4 ha
  obtain ⟨A₀, Ma, hA₀, -, hcomp⟩ := scale_window_comparable ha
  obtain ⟨V₀, hsmall⟩ := smallState_density_le ha hCk
  obtain ⟨Ml, -, hlog⟩ := log_le_mul_scale one_pos
  obtain ⟨Mb, -, hlogB⟩ := log_le_mul_scale (ε := B / (2 * CL)) (by positivity)
  obtain ⟨b, hb, hbb, hbB, hb2⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ b₀ ∧ b ≤ B / 256 ∧ b ≤ 1 / 2 :=
    ⟨min b₀ (min (B / 256) (1 / 2)), lt_min hb₀ (lt_min (by positivity) (by norm_num)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨Mr, -, hrow⟩ := hrow b hb hbb
  have hA0 : 0 < A₀ := by linarith
  obtain ⟨M₀, h1, h2, h3, h4, h5, h6⟩ : ∃ M₀ : ℝ, Ma ≤ M₀ ∧ Ml ≤ M₀ ∧ Mb ≤ M₀ ∧ Mr ≤ M₀ ∧
      V₀ ≤ M₀ ∧ 3 ≤ M₀ :=
    ⟨max (max (max Ma Ml) (max Mb Mr)) (max V₀ 3),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨b / A₀, b, 3, M₀, by positivity, (div_le_self hb.le hA₀).trans hb2, hb, by norm_num,
    by linarith, fun M hM E hE l _ hl cHigh => ?_⟩
  have hM3 : 3 ≤ M := h6.trans hM
  have hM0 : 0 < M := by linarith
  have hh : 1 ≤ height M E := le_add_of_nonneg_right (le_max_right _ _)
  have hK1 : 1 ≤ scale M E := torusCount_one_le_scale hM3 (hlog M (h2.trans hM) E)
  have hK0 : 0 < scale M E := by linarith
  obtain ⟨L, _, ℓ, K, hLlo, hLhi, hKu, hℓ, hfail⟩ := hrow M (h4.trans hM) E hE
  have hP : 0 ≤ b * scale M E := by positivity
  -- the side of the square is below the side of the torus
  have hLl : L ≤ l := by
    have hexp : M ^ CL * Real.exp (64 * b * scale M E) ≤ Real.exp (B * scale M E) := by
      rw [Real.rpow_def_of_pos hM0, ← Real.exp_add, Real.exp_le_exp]
      have h7 := mul_le_mul_of_nonneg_right (hlogB M (h3.trans hM) E) hCL.le
      have h8 : B / (2 * CL) * scale M E * CL = B / 2 * scale M E := by field_simp
      have h9 := mul_le_mul_of_nonneg_right hbB hK0.le
      have h10 : 0 < B * scale M E := by positivity
      linarith
    exact_mod_cast (hLhi.trans hexp).trans hl
  -- the side dominates `M e^{bK_E}`
  have hLM : M * Real.exp (b * scale M E) ≤ (L : ℝ) := by
    refine le_trans ?_ hLlo
    have h7 : M ≤ M ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have h8 : Real.exp (b * scale M E) ≤ Real.exp (64 * b * scale M E) :=
      Real.exp_le_exp.2 (by linarith)
    gcongr
  have hLM' : M ≤ (L : ℝ) :=
    (le_mul_of_one_le_right hM0.le (Real.one_le_exp hP)).trans hLM
  have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨-, his, -, -, -⟩ := torusCounts_integrable (l := l) hM0 a E (b / A₀) cHigh
  have key := hsmall hLl ((h5.trans hM).trans (hLM'.trans hLsq)) hK1
    (fun u hu z => smallState_ball_le hM3 hP (Real.exp_le_exp.2 (by
      calc b / A₀ * scale M u ≤ b / A₀ * (A₀ * scale M E) :=
            mul_le_mul_of_nonneg_left
              (hcomp M (h1.trans hM) E u (torusCount_window_abs hM0 ha hu)).2 (by positivity)
        _ = b * scale M E := by field_simp)) (by rwa [← mul_assoc]) z)
    ℓ K hKu hℓ hfail _ (torusCounts_realizes (l := l) hM0 a E (b / A₀) cHigh) his
  refine key.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hLM2 : M * Real.exp (b * scale M E) ≤ (L : ℝ) ^ 2 := hLM.trans hLsq
  calc ((L : ℝ) ^ 2) ^ (-28 : ℝ) ≤ ((L : ℝ) ^ 2) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = ((L : ℝ) ^ 2)⁻¹ := Real.rpow_neg_one _
    _ ≤ (M * Real.exp (b * scale M E))⁻¹ := inv_anti₀ (by positivity) hLM2
    _ = Real.exp (-b * scale M E) * (1 / M) := by
        rw [neg_mul, Real.exp_neg, mul_inv, one_div, mul_comm]
    _ ≤ Real.exp (-b * scale M E) * (height M E ^ 2 / M) := by
        have : 1 ≤ height M E ^ 2 := one_le_pow₀ hh
        gcongr

/-- (48.9) [win:largemass] on every torus, from the torus variation clause at `κ/2`. -/
theorem torusLarge_of_variation (h₂ : TorusVariationTarget) :
    ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a →
      ∃ cHigh c C M₀ : ℝ, 4 ≤ cHigh ∧ 0 < c ∧ 0 < C ∧ 1 < M₀ ∧
        ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ (l : ℕ) [NeZero l], ∀ cLow : ℝ,
          (∫ ω, (torusCounts (l := l) M a E cLow cHigh ω).large ∂noiseLaw l) / (l : ℝ) ^ 2 ≤
            C * Real.exp (-Real.exp (c * scale M E)) * (height M E ^ 2 / M) := by
  intro κ a hκ hκ4 ha
  obtain ⟨cv, Cv, C₀, Mv, hcv, hCv, hC₀, -, hvar⟩ := h₂ (κ / 2) (by linarith) (by linarith)
  obtain ⟨A₀, Ma, hA₀, -, hcomp⟩ := scale_window_comparable ha
  obtain ⟨Mw, -, hwin⟩ := energyWindow_subset_bulk hκ ha
  obtain ⟨Ml, -, hlog⟩ := log_le_mul_scale one_pos
  have hA0 : 0 < A₀ := by linarith
  have hq : 0 < C₀ * A₀ := mul_pos hC₀ hA0
  obtain ⟨M₀, h1, h2, h3, h4, h5, h6⟩ : ∃ M₀ : ℝ, Ma ≤ M₀ ∧ Ml ≤ M₀ ∧ Mv ≤ M₀ ∧ Mw ≤ M₀ ∧
      Real.exp ((3 + 4 * (C₀ * A₀)) / cv) ≤ M₀ ∧ 3 ≤ M₀ :=
    ⟨max (max (max Ma Ml) (max Mv Mw)) (max (Real.exp ((3 + 4 * (C₀ * A₀)) / cv)) 3),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hcH : 4 ≤ A₀ * (C₀ * A₀ + 4) := by nlinarith
  refine ⟨A₀ * (C₀ * A₀ + 4), 1, 4 * a * Cv * (1 + 8 / cv) ^ 2, M₀, hcH, one_pos, by positivity,
    by linarith, fun M hM E hE l _ cLow => ?_⟩
  have hM3 : 3 ≤ M := h6.trans hM
  have hM0 : 0 < M := by linarith
  have hh : 1 ≤ height M E := le_add_of_nonneg_right (le_max_right _ _)
  have hlogK : Real.log M ≤ 1 * scale M E := hlog M (h2.trans hM) E
  have hK1 : 1 ≤ scale M E := torusCount_one_le_scale hM3 hlogK
  have hK0 : 0 < scale M E := by linarith
  obtain ⟨-, -, hig, -, -⟩ := torusCounts_integrable (l := l) hM0 a E cLow (A₀ * (C₀ * A₀ + 4))
  have key := largeState_density_le hM0 ha hA₀ (by linarith) hcv hCv.le hC₀.le
    (fun v hv => hcomp M (h1.trans hM) E v (torusCount_window_abs hM0 ha hv))
    (fun x y => hvar M (h3.trans hM) l x y (energyWindow M a E) measurableSet_Icc
      (hwin M (h4.trans hM) E hE))
    (torusCounts_realizes (l := l) hM0 a E cLow (A₀ * (C₀ * A₀ + 4))) hig
  refine key.trans ?_
  have hrow := torusCount_large_exponent (M := M) hcv hq.le hK1 (by linarith)
    (((Real.le_log_iff_exp_le hM0).2 (h5.trans hM)).trans (by linarith))
  -- `X / R = e^{4K_E}`
  have hXR : -(cv / 2) * Real.exp (A₀ * (C₀ * A₀ + 4) / A₀ * scale M E) /
      Real.exp (C₀ * A₀ * scale M E) = -(cv / 2 * Real.exp (4 * scale M E)) := by
    rw [mul_div_assoc, ← Real.exp_sub, mul_div_cancel_left₀ _ hA0.ne', neg_mul]
    congr 3; ring
  have hpre : Real.sqrt M / scale M E ≤ Real.sqrt M * (height M E ^ 2 / M) := by
    rw [scale, div_div_eq_mul_div, mul_div_assoc]
    have : height M E ≤ height M E ^ 2 := le_self_pow₀ hh (by norm_num)
    gcongr
  have hR1 : 1 ≤ Real.exp (C₀ * A₀ * scale M E) := Real.one_le_exp (by positivity)
  have hsum : 1 + 8 * Real.exp (C₀ * A₀ * scale M E) / cv ≤
      (1 + 8 / cv) * Real.exp (C₀ * A₀ * scale M E) := by
    calc _ ≤ Real.exp (C₀ * A₀ * scale M E) + 8 * Real.exp (C₀ * A₀ * scale M E) / cv := by
          gcongr
      _ = _ := by ring
  have hexp : Real.sqrt M * Real.exp (C₀ * A₀ * scale M E) ^ 2 *
      Real.exp (-(cv / 2 * Real.exp (4 * scale M E))) ≤ Real.exp (-Real.exp (scale M E)) := by
    rw [← Real.exp_log (Real.sqrt_pos.2 hM0), Real.log_sqrt hM0.le, ← Real.exp_natCast_mul,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith
  rw [hXR, one_mul, mul_div_assoc]
  calc _ ≤ 4 * a * Cv * (Real.sqrt M * (height M E ^ 2 / M)) *
        ((1 + 8 / cv) * Real.exp (C₀ * A₀ * scale M E)) ^ 2 *
        Real.exp (-(cv / 2 * Real.exp (4 * scale M E))) := by gcongr
    _ = 4 * a * Cv * (1 + 8 / cv) ^ 2 * (height M E ^ 2 / M) *
        (Real.sqrt M * Real.exp (C₀ * A₀ * scale M E) ^ 2 *
          Real.exp (-(cv / 2 * Real.exp (4 * scale M E)))) := by ring
    _ ≤ 4 * a * Cv * (1 + 8 / cv) ^ 2 * (height M E ^ 2 / M) *
        Real.exp (-Real.exp (scale M E)) := by gcongr
    _ = _ := by ring

/-- The torus count clause of Theorem 1 [thm:bulk]: (2.5) [bulk:counts] on tori. -/
theorem torusCountTarget_of_row (h₂ : TorusVariationTarget) (hR : RowTarget)
    (hD : TorusDensityTarget) : TorusCountTarget := by
  intro κ a B hκ hκ4 ha hB
  obtain ⟨cd, Cd, hcd, hCd, hden⟩ := hD κ a hκ hκ4 ha
  obtain ⟨Md, hMd, hden⟩ := hden B hB
  obtain ⟨cL, cs, Cs, Ms, hcL, hcL2, hcs, hCs, -, hsm⟩ := torusSmall_of_row hR κ a B hκ hκ4 ha hB
  obtain ⟨cH, cg, Cg, Mg, hcH, hcg, hCg, -, hlg⟩ := torusLarge_of_variation h₂ κ a hκ hκ4 ha
  obtain ⟨Ml, -, hlog⟩ := log_le_mul_scale (ε := B / 3) (by positivity)
  obtain ⟨c, hc, hccd, hccs, hccg, hccB⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ cd ∧ c ≤ cs ∧ c ≤ cg ∧ c ≤ B :=
    ⟨min (min cd cs) (min cg B), lt_min (lt_min hcd hcs) (lt_min hcg hB),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hCdC, hCsC, hCgC⟩ :
      ∃ C : ℝ, Cd ≤ C ∧ 2 * (Cs / cd) + 1 ≤ C ∧ 2 * (Cg / cd) + 1 ≤ C :=
    ⟨max Cd (max (2 * (Cs / cd) + 1) (2 * (Cg / cd) + 1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨M₀, h1, h2, h3, h4, h5, h6⟩ : ∃ M₀ : ℝ, Md ≤ M₀ ∧ Ms ≤ M₀ ∧ Mg ≤ M₀ ∧ Ml ≤ M₀ ∧
      8 / cd ^ 2 ≤ M₀ ∧ 1 ≤ M₀ :=
    ⟨max (max (max Md Ms) (max Mg Ml)) (max (8 / cd ^ 2) 1),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨cL, cH, c, C, M₀, hcL, by linarith, hc, hCd.trans_le hCdC, hMd.trans_le h1,
    fun M hM E hE l _ hl => ?_⟩
  have hM0 : 0 < M := by linarith
  have hh : 1 ≤ height M E := le_add_of_nonneg_right (le_max_right _ _)
  have hK : 0 ≤ scale M E := div_nonneg hM0.le (by linarith)
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  obtain ⟨hdlo, hdhi⟩ := hden M (h1.trans hM) E hE l hl cL cH
  have hs := hsm M (h2.trans hM) E hE l hl cH
  have hg := hlg M (h3.trans hM) E hE l cL
  obtain ⟨hit, his, hig, hisf, higf⟩ := torusCounts_integrable (l := l) hM0 a E cL cH
  have hreal := torusCounts_realizes (l := l) hM0 a E cL cH
  have hbd : ∀ ω : Site l → ℝ, 0 ≤ (torusCounts M a E cL cH ω).small ∧
      (torusCounts M a E cL cH ω).small ≤ (torusCounts M a E cL cH ω).total ∧
      0 ≤ (torusCounts M a E cL cH ω).large ∧
      (torusCounts M a E cL cH ω).large ≤ (torusCounts M a E cL cH ω).total := fun ω =>
    have hb := frameCounts_bounds M a E cL cH (hamiltonian_isHermitian M ω).eigenvalues
      ((hamiltonian_isHermitian M ω).eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
  have hρ : 0 < cd * height M E ^ 2 / M := by positivity
  have hmean : (l : ℝ) ^ 2 * (cd * height M E ^ 2 / M) ≤
      ∫ ω, (torusCounts M a E cL cH ω).total ∂noiseLaw l := by
    rw [mul_comm]; exact (le_div_iff₀ hl0).1 hdlo
  have hnpos : 0 < ∫ ω, (torusCounts (l := l) M a E cL cH ω).total ∂noiseLaw l :=
    (mul_pos hl0 hρ).trans_le hmean
  -- the threshold of the tail of the total count
  have hBK : 8 * M ^ 2 / cd ^ 2 ≤ Real.exp (B * scale M E) := by
    have hM8 : 8 / cd ^ 2 ≤ M := h5.trans hM
    have : 8 * M ^ 2 / cd ^ 2 ≤ M ^ 3 := by
      calc 8 * M ^ 2 / cd ^ 2 = 8 / cd ^ 2 * M ^ 2 := by ring
        _ ≤ M * M ^ 2 := by gcongr
        _ = M ^ 3 := by ring
    refine this.trans ?_
    have h := hlog M (h4.trans hM) E
    rw [← Real.exp_log (pow_pos hM0 3), Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have htail : Real.exp (-((l : ℝ) ^ 2 * (cd * height M E ^ 2 / M) ^ 2 / 8)) ≤
      Real.exp (-Real.exp (B * scale M E)) := fraction_exp_le hM0 hcd hh le_rfl hl hBK
  -- a density bound `A q h²/M` gives the two normalizations
  have key : ∀ (s : (Site l → ℝ) → ℝ) (A q : ℝ), 0 < A → 2 * (A / cd) + 1 ≤ C → 0 ≤ q →
      Integrable s (noiseLaw l) →
      (∀ ω, 0 ≤ s ω ∧ s ω ≤ (torusCounts M a E cL cH ω).total) →
      Integrable (fun ω => s ω / max (torusCounts M a E cL cH ω).total 1) (noiseLaw l) →
      (∫ ω, s ω ∂noiseLaw l) / (l : ℝ) ^ 2 ≤ A * q * (height M E ^ 2 / M) →
      Real.exp (-Real.exp (B * scale M E)) ≤ q →
      tailBound (fun ω => (torusCounts M a E cL cH ω).total) s (C * q) := by
    intro s A q hA hAC hq hsi hsn hsf hsd hqt
    have hr : (∫ ω, s ω ∂noiseLaw l) /
        (∫ ω, (torusCounts (l := l) M a E cL cH ω).total ∂noiseLaw l) ≤ A / cd * q := by
      rw [div_le_iff₀ hnpos]
      calc ∫ ω, s ω ∂noiseLaw l ≤ A * q * (height M E ^ 2 / M) * (l : ℝ) ^ 2 :=
            (div_le_iff₀ hl0).1 hsd
        _ = A / cd * q * ((l : ℝ) ^ 2 * (cd * height M E ^ 2 / M)) := by field_simp
        _ ≤ _ := by gcongr
    have hAcd : 0 < A / cd := div_pos hA hcd
    refine ⟨hsi, hsf, hr.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hq
    · have hf := fraction_le_of_density hreal hit hρ hmean hsi (ae_of_all _ hsn)
      rw [mul_div_assoc] at hf
      calc _ ≤ 2 * (A / cd * q) + q := by linarith [htail.trans hqt]
        _ = (2 * (A / cd) + 1) * q := by ring
        _ ≤ C * q := mul_le_mul_of_nonneg_right hAC hq
  have hB1 : c * scale M E ≤ B * scale M E := mul_le_mul_of_nonneg_right hccB hK
  refine ⟨torusCounts M a E cL cH, hreal, hit, ⟨le_trans ?_ hdlo, hdhi.trans ?_⟩,
    key _ Cs _ hCs hCsC (Real.exp_pos _).le his (fun ω => ⟨(hbd ω).1, (hbd ω).2.1⟩) hisf
      (hs.trans ?_) ?_,
    key _ Cg _ hCg hCgC (Real.exp_pos _).le hig (fun ω => ⟨(hbd ω).2.2.1, (hbd ω).2.2.2⟩) higf
      (hg.trans ?_) ?_⟩
  · gcongr
  · gcongr
  · have : Real.exp (-cs * scale M E) ≤ Real.exp (-c * scale M E) :=
      Real.exp_le_exp.2 (by nlinarith)
    gcongr
  · refine Real.exp_le_exp.2 ?_
    have := Real.add_one_le_exp (B * scale M E)
    linarith
  · have : Real.exp (-Real.exp (cg * scale M E)) ≤ Real.exp (-Real.exp (c * scale M E)) :=
      Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hccg hK)))
    gcongr
  · exact Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 hB1))

end Anderson2D
