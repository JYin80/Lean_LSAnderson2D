module

public import AndersonEdge.Warm.PassBase
public import AndersonEdge.Warm.CleanStep
public import Anderson2D.PathWarm.TsWidthTrials
public import Anderson2D.Evol.PassiveReduce

/-!
# The mixed norms and the widths at `s₀`, (17.6) [eq:W6]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### A root state -/

/-- At a root state `C = (R − i)⁻¹` with `R` Hermitian, `K > 0`, the masses are positive and
`(N_1)_{xx} = Kc_x`. -/
private theorem cleanMix_root {L : ℕ} [NeZero L] (d : RespData L) (hd : RootState d) :
    ∃ R : Matrix (Site L) (Site L) ℂ, R.IsHermitian ∧
      d.C = (R - Complex.I • (1 : Matrix (Site L) (Site L) ℂ))⁻¹ ∧ 0 < d.m ∧
      (∀ x, 0 < d.mass x) ∧ ∀ x, (passiveN d.C 1 x x).re = d.m * d.mass x := by
  obtain ⟨R, hR, hC, ha, hp1⟩ := passDiagNode_rootState d hd
  have hm : 0 < d.m := hd.2.1
  exact ⟨R, hR, hC, hm, fun x => pos_of_mul_pos_right (ha x) hm.le, hp1⟩

/-- The mixed norms are monotone in the bound. -/
private theorem cleanMix_mono {L : ℕ} [NeZero L] {c : Site L → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site L) (Site L) ℂ} {s t : ℝ} (h : MixLe c M s) (hst : s ≤ t) : MixLe c M t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (Real.rpow_nonneg
    (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- `1 < 𝔟` from `u ≤ 𝔟^{A_b}` with `u > 1`. -/
private theorem cleanMix_one_lt {Ab u 𝔟 : ℝ} (hAb : 1 ≤ Ab) (hu : 1 < u) (h𝔟 : 0 < 𝔟)
    (hub : u ≤ 𝔟 ^ Ab) : 1 < 𝔟 := by
  by_contra h
  have h1 : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one h𝔟.le (not_lt.1 h) (by linarith)
  linarith

/-! ### The mixed norms -/

/-- The active mixed norm of (17.6) [eq:W6]: `‖C‖_{4/3→4} ≤ u^{.334}` at a node of `[0, s₀]`. -/
theorem edge_mixC (c C Ab B₀ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
    comparisonNode_margin E u γ c m p ν₀ →
    let d := clData E u γ m.im p ν₀
    d.J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * p.2) →
      MixLe d.mass d.C (u ^ (0.334 : ℝ)) := by
  obtain ⟨CM, hCM, hmix⟩ := cl_mixed
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 0.0032 + 7 * dExp := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; norm_num [dExp]
  have hq1 : q ≤ 0.0033 := by rw [hq]; norm_num [dExp]
  have hev : ∀ᶠ u : ℝ in atTop, 2 ≤ u ∧
      CM * (1 / c) ^ (1 / 3 : ℝ) * 2 ≤ u ^ (0.334 - 1 / 3 - q / 6 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 0.334 - 1 / 3 - q / 6 by
        linarith [show (0.0033 : ℝ) / 6 < 0.334 - 1 / 3 by norm_num])).eventually_ge_atTop _]
      with u a1 a2
    exact ⟨a1, a2⟩
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 hev
  refine ⟨u₁, fun u γ 𝔟 hu L _ E m h p ν₀ _ hs hmar => ?_⟩
  intro d hJ
  obtain ⟨hu2, hrow⟩ := hu₁ u hu
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := h.base.1
  have h𝔟 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟2 : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have h𝔟1 : 1 < 𝔟 := cleanMix_one_lt hAb hu1 h𝔟 h.base.2.2.2.2.1
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hd : RootState d := edgeNode_rootState hu0 hγ hY p ν₀ hmar
  obtain ⟨-, -, -, -, hmass, -⟩ := cleanMix_root d hd
  obtain ⟨hβ, hm0, H, E', hH, hroot, hG⟩ := hd
  have hM := (hmix L H E' d hH.1 hH.2 hβ hm0 hroot hG).2
  have hKle : d.m ≤ 1 / c * u := by
    change u / m.im ≤ 1 / c * u
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hu0.le hc h.free.im_ge
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hmass b).le (by simp)) (sq_nonneg _)
  have hJle : d.J 0 ≤ 2 * u ^ q := by
    have h1 : Real.exp (7 * p.2) ≤ 𝔟 ^ (7 * dExp) := by
      rw [Real.rpow_def_of_pos h𝔟]
      exact Real.exp_le_exp.mpr (by linarith)
    calc d.J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (7 * dExp) :=
          hJ.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = 𝔟 ^ q := by rw [← Real.rpow_add h𝔟, hq]
      _ ≤ (2 * u) ^ q := Real.rpow_le_rpow h𝔟.le h𝔟2 hq0.le
      _ = 2 ^ q * u ^ q := Real.mul_rpow (by norm_num) hu0.le
      _ ≤ 2 * u ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ q ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
  have hval : CM * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ) ≤ u ^ (0.334 : ℝ) := by
    have e1 : Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ) =
        d.m ^ (1 / 3 : ℝ) * d.J 0 ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hJ0 hm0.le, mul_div_assoc', mul_div_right_comm,
        ← Real.rpow_sub hm0]
      norm_num
    have h1 : d.m ^ (1 / 3 : ℝ) ≤ (1 / c) ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hu0.le]
      exact Real.rpow_le_rpow hm0.le hKle (by norm_num)
    have h2 : d.J 0 ^ (1 / 6 : ℝ) ≤ 2 * u ^ (q / 6) := by
      calc d.J 0 ^ (1 / 6 : ℝ) ≤ (2 * u ^ q) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hJ0 hJle (by norm_num)
        _ = 2 ^ (1 / 6 : ℝ) * u ^ (q / 6) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hu0.le]
            congr 2
            ring
        _ ≤ 2 * u ^ (q / 6) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    rw [mul_assoc, e1]
    calc CM * (d.m ^ (1 / 3 : ℝ) * d.J 0 ^ (1 / 6 : ℝ)) ≤
          CM * ((1 / c) ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) * (2 * u ^ (q / 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hCM.le
      _ = CM * (1 / c) ^ (1 / 3 : ℝ) * 2 * (u ^ (1 / 3 : ℝ) * u ^ (q / 6)) := by ring
      _ ≤ u ^ (0.334 - 1 / 3 - q / 6 : ℝ) * (u ^ (1 / 3 : ℝ) * u ^ (q / 6)) :=
          mul_le_mul_of_nonneg_right hrow (by positivity)
      _ = u ^ (0.334 : ℝ) := by
          rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
          congr 1
          ring
  exact cleanMix_mono hmass hM hval

/-- The passive mixed norms of (17.6) [eq:W6]: `‖N_ω‖_{4/3→4} ≤ u^{.445}` for every `ω ≥ 1` at a
node of `[0, s₀]` with all passive diagonals at most `C_p`. -/
theorem edge_mixN (c C Ab B₀ Cp : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (hCp : 1 ≤ Cp) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
    comparisonNode_margin E u γ c m p ν₀ →
    let d := clData E u γ m.im p ν₀
    d.J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * p.2) →
    PassiveDiagLine d Cp → ∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (u ^ (0.445 : ℝ)) := by
  obtain ⟨u₀, hmixC⟩ := edge_mixC c C Ab B₀ hc hC hAb hB₀
  obtain ⟨Cw, hCwdef⟩ : ∃ Cw : ℝ, Cw = max (Real.sqrt Cp) (371 * Cp) := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := hCwdef ▸ (Real.sqrt_nonneg Cp).trans (le_max_left _ _)
  have hev : ∀ᶠ u : ℝ in atTop, u₀ ≤ u ∧ 1 < u ∧ Cw ^ 2 / c ≤ u ^ (0.0005 : ℝ) := by
    filter_upwards [eventually_ge_atTop u₀, eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 0.0005 by norm_num)).eventually_ge_atTop _]
      with u a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 hev
  refine ⟨u₁, fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hs hmar => ?_⟩
  intro d hJ hPD w hw
  obtain ⟨huC, hu1, hrow⟩ := hu₁ u hu
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hd : RootState d := edgeNode_rootState hu0 h.base.1 hY p ν₀ hmar
  obtain ⟨R, hR, hCR, hm0, hmass, -⟩ := cleanMix_root d hd
  have hC1 : MixLe d.mass d.C (u ^ (0.334 : ℝ)) := hmixC u γ 𝔟 huC L E m h p ν₀ hs0 hs hmar hJ
  have hKle : d.m ≤ 1 / c * u := by
    change u / m.im ≤ 1 / c * u
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hu0.le hc h.free.im_ge
  have hw0 : 0 < w := by linarith
  rcases le_total w (u ^ (0.1105 : ℝ)) with hsm | hla
  · refine cleanMix_mono hmass
      (tsWidthTrials_mixN d.C R hR hCR d.mass hmass _ (by positivity) hC1 w hw) ?_
    calc w * u ^ (0.334 : ℝ) ≤ u ^ (0.1105 : ℝ) * u ^ (0.334 : ℝ) :=
          mul_le_mul_of_nonneg_right hsm (by positivity)
      _ = u ^ (0.4445 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
      _ ≤ u ^ (0.445 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num)
  · have hdiag : ∀ v : ℝ, 1 ≤ v → ∀ x, (passiveN d.C v x x).re ≤ Cp * (d.m * d.mass x) :=
      fun v hv x => (div_le_iff₀ (mul_pos hm0 (hmass x))).1 (hPD v hv x)
    have hP := passive_reduce d R hR hCR hm0 hmass Cp (by linarith) hdiag
    rw [← hCwdef] at hP
    refine cleanMix_mono hmass (hP w hw 0).2.1 ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    have hp : 0 < u ^ (0.1105 : ℝ) := by positivity
    rw [mul_pow, Real.sq_sqrt (div_nonneg hm0.le hw0.le)]
    calc Cw ^ 2 * (d.m / w) ≤ Cw ^ 2 * (1 / c * u / u ^ (0.1105 : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hKle hp hla) (sq_nonneg _)
      _ = Cw ^ 2 / c * u ^ (0.8895 : ℝ) := by
          have e : u / u ^ (0.1105 : ℝ) = u ^ (0.8895 : ℝ) := by
            rw [show (0.8895 : ℝ) = 1 - 0.1105 by norm_num, Real.rpow_sub hu0, Real.rpow_one]
          rw [← e]
          ring
      _ ≤ u ^ (0.0005 : ℝ) * u ^ (0.8895 : ℝ) := mul_le_mul_of_nonneg_right hrow (by positivity)
      _ = (u ^ (0.445 : ℝ)) ^ 2 := by
          rw [← Real.rpow_add hu0, ← Real.rpow_natCast (u ^ (0.445 : ℝ)), ← Real.rpow_mul hu0.le]
          norm_num

/-! ### The power `1.02` and the widths -/

/-- The power `1.02` of (17.6) [eq:W6]: at a root state with all passive diagonals at most `C_p`,
`(|C|^{1.02})_{xx} ≤ C'C_pKc_x`, from the integral of `ω^{−1.02}N_ω` over `ω ≥ 1`. -/
theorem edge_absPow : ∃ C' : ℝ, 0 < C' ∧ ∀ (L : ℕ) [NeZero L] (d : RespData L) (Cp : ℝ),
    RootState d → PassiveDiagLine d Cp → ∀ x,
      (cfc (fun t : ℝ => t ^ (0.51 : ℝ)) (d.Cᴴ * d.C) x x).re ≤ C' * Cp * d.m * d.mass x := by
  refine ⟨371, by norm_num, fun L _ d Cp hd hPD x => ?_⟩
  obtain ⟨R, hR, hCR, hm0, hmass, hp1⟩ := cleanMix_root d hd
  have hCp : 1 ≤ Cp := by
    have h := hPD 1 le_rfl x
    rwa [hp1 x, div_self (mul_pos hm0 (hmass x)).ne'] at h
  have hdiag : ∀ v : ℝ, 1 ≤ v → ∀ z, (passiveN d.C v z z).re ≤ Cp * (d.m * d.mass z) :=
    fun v hv z => (div_le_iff₀ (mul_pos hm0 (hmass z))).1 (hPD v hv z)
  have hP := passive_reduce d R hR hCR hm0 hmass Cp (by linarith) hdiag
  have hmax : max (Real.sqrt Cp) (371 * Cp) = 371 * Cp :=
    max_eq_right (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
  rw [hmax] at hP
  exact (hP 1 le_rfl x).2.2

/-- The widths of (17.6) [eq:W6] at a node of `[0, s₀]`: rows `≤ 𝔟^{−ϑ}`, `u^{.334}`, `u^{.445}`,
the passive diagonals and the power `1.02`. -/
theorem edge_width (c C Cp : ℝ) (hc : 0 < c) (hC : 0 < C) (hCp : 1 ≤ Cp) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ Ab B₀ ϑ : ℝ, 1 ≤ Ab → 40 < B₀ → ϑ ≤ 1 / 4 →
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ dExp * Real.log 𝔟 →
    comparisonNode_margin E u γ c m p ν₀ →
    let d := clData E u γ m.im p ν₀
    d.J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * p.2) →
    PassiveDiagLine d Cp → (∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ u ^ (-(0.3 : ℝ))) →
    ∀ Ca : ℝ, Cw ≤ Ca → TsWidth d u 𝔟 Ca ϑ := by
  obtain ⟨C', -, hpow⟩ := edge_absPow
  refine ⟨max (C' * Cp) Cp, lt_max_of_lt_right (by linarith),
    fun Ab B₀ ϑ hAb hB₀ hϑ => ?_⟩
  obtain ⟨u₁, hmixC⟩ := edge_mixC c C Ab B₀ hc hC hAb hB₀
  obtain ⟨u₂, hmixN⟩ := edge_mixN c C Ab B₀ Cp hc hC hAb hB₀ hCp
  refine ⟨max u₁ (max u₂ 32), fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hs hmar => ?_⟩
  intro d hJ hPD hrows Ca hCa
  have hu₁ : u₁ ≤ u := (le_max_left _ _).trans hu
  have hu₂ : u₂ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu32 : 32 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have h𝔟 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟2 : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have h𝔟1 : 1 < 𝔟 := cleanMix_one_lt hAb hu1 h𝔟 h.base.2.2.2.2.1
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hd : RootState d := edgeNode_rootState hu0 h.base.1 hY p ν₀ hmar
  obtain ⟨-, -, -, hm0, hmass, -⟩ := cleanMix_root d hd
  -- the rows: `𝔟^ϑ ≤ (2u)^{1/4} ≤ u^{.3}`
  have hpow3 : 𝔟 ^ ϑ ≤ u ^ (0.3 : ℝ) := by
    have h32 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ u ^ (0.05 : ℝ) := by
      have e : (32 : ℝ) ^ (0.05 : ℝ) = 2 ^ (1 / 4 : ℝ) := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← e]
      exact Real.rpow_le_rpow (by norm_num) hu32 (by norm_num)
    calc 𝔟 ^ ϑ ≤ 𝔟 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔟1.le hϑ
      _ ≤ (2 * u) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h𝔟.le h𝔟2 (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hu0.le
      _ ≤ u ^ (0.05 : ℝ) * u ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = u ^ (0.3 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
  have hrow : u ^ (-(0.3 : ℝ)) ≤ 𝔟 ^ (-ϑ) := by
    rw [Real.rpow_neg hu0.le, Real.rpow_neg h𝔟.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h𝔟 _) hpow3
  refine ⟨fun x => (hrows x).trans hrow, hmixC u γ 𝔟 hu₁ L E m h p ν₀ hs0 hs hmar hJ,
    hmixN u γ 𝔟 hu₂ L E m h p ν₀ hs0 hs hmar hJ hPD,
    fun w hw x => (hPD w hw x).trans ((le_max_right _ _).trans hCa), fun x => ?_⟩
  refine (hpow L d Cp hd hPD x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCa) hm0.le) (hmass x).le

end AndersonEdge
