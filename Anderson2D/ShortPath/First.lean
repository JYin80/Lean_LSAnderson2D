module

public import Anderson2D.Assign.Defs
public import Anderson2D.PathWarm.PathFirst
public import Anderson2D.PathWarm.TpPath

/-!
# The first source of a short path

The source of a path on the ordinary start event before the first join, §28.5.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.ShortPath

/-- The source at time zero on a short-step path of `k ≤ 𝔪` sites, from the free Gram along the
path (§28.5 [low:M:s5]): the sites are distinct, and there is a source with Gram the identity on at
least `c₁k` directions and `‖S‖² ≤ C₀Y`; `c₁` and `C₀` depend on `κ` only. -/
private theorem first_free (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ c₁ C₀ : ℝ, 0 < c₁ ∧ 1 ≤ C₀ ∧
    ∀ B₀ : ℝ, 32 ≤ B₀ → ∃ 𝔪₀ : ℝ, 4 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 L₀ Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    PathFrame κ 10000 B₀ L₀ Ag 𝔪 𝔟 l E m g N k → 0 < m.im ∧
    ∀ (kk : ℕ) (p : Fin kk → Site l), IsShortPath p → (kk : ℝ) ≤ 𝔪 → ∃ q : Src l kk,
      let d := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      SrcGood d p (C₀ * m.im) (srcF d q.1) (c₁ * kk) q := by
  obtain ⟨c₁, dκ, hc₁, hdκ, hgram⟩ := path_gram κ hκ
  obtain ⟨c, C, hc, hC, hfree⟩ := path_free κ hκ
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = max 1 (4 / dκ) := ⟨_, rfl⟩
  have hC2 : 4 / dκ ≤ C₀ := hC₀ ▸ le_max_right _ _
  refine ⟨c₁, C₀, hc₁, hC₀ ▸ le_max_left _ _, fun B₀ hB₀ => ?_⟩
  obtain ⟨m₂, hfree⟩ := hfree 10000 B₀ (by norm_num) hB₀
  obtain ⟨m₃, hgram⟩ := hgram (max 1 (1 / c)) (le_max_left _ _)
  obtain ⟨m₄, -, hsm⟩ := path_small 1 (3 * C) 1 1 (1 / 2) le_rfl (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max m₂ (max m₃ (max m₄ (max 4 (6 * C / κ)))), (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ?_⟩
  intro 𝔪 𝔟 L₀ Ag h𝔪 l _ E m n g N k hf
  simp only [max_le_iff] at h𝔪
  obtain ⟨hm2, hm3, hm4, hm5, hm6⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hκ0 := hκ.1
  obtain ⟨-, hlo, hhi, hre⟩ := hfree 𝔪 𝔟 L₀ Ag hm2 l E m n g N k hf
  obtain ⟨-, -, -, hl, hl32, -, hE, hm, -, -⟩ := hf
  have hY : 0 < m.im := hc.trans_le hlo
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  refine ⟨hY, fun kk p hp hk => ?_⟩
  have hinj : Function.Injective p := by
    refine tp_path_inj p hp ?_
    have h1 : 2 * (kk : ℝ) < l := by
      have h2 : 𝔪 ^ 3 ≤ 𝔪 ^ 32 := pow_le_pow_right₀ h𝔪1 (by norm_num)
      have h3 : 2 * 𝔪 < 𝔪 ^ 3 := by
        have h4 : 4 ≤ 𝔪 ^ 2 := by nlinarith
        calc 2 * 𝔪 < 4 * 𝔪 := by linarith
          _ ≤ 𝔪 ^ 2 * 𝔪 := mul_le_mul_of_nonneg_right h4 h𝔪0.le
          _ = 𝔪 ^ 3 := by ring
      linarith
    exact_mod_cast h1
  have hzim : (freeZ 𝔪 E m).im = m.im / 𝔪 := Defs_freeZ_im 𝔪 E m
  have hz1 : |(freeZ 𝔪 E m).re| ≤ 4 - κ / 3 := by
    have h1 : C / 𝔪 ≤ κ / 6 := by
      rw [div_le_iff₀ hκ0] at hm6
      rw [div_le_iff₀ h𝔪0]
      linarith
    have h2 := abs_sub_abs_le_abs_sub (freeZ 𝔪 E m).re E
    linarith [hE.2]
  have hz2 : 1 / (max 1 (1 / c) * 𝔪) ≤ (freeZ 𝔪 E m).im := by
    rw [hzim, div_le_div_iff₀ (by positivity) h𝔪0]
    have h1 : 1 ≤ m.im * max 1 (1 / c) := by
      calc (1 : ℝ) = c * (1 / c) := by field_simp
        _ ≤ _ := mul_le_mul hlo (le_max_right _ _) (by positivity) hY.le
    nlinarith
  have hz3 : (freeZ 𝔪 E m).im ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := by
    have h1 := (hsm 𝔪 𝔪 hm4 h𝔪0 (by linarith) (by rw [Real.rpow_one])).2
    rw [hzim]
    have h2 : 𝔪 ^ (-(1 : ℝ)) = 1 / 𝔪 := by rw [Real.rpow_neg_one, one_div]
    rw [h2] at h1
    refine le_trans ?_ h1
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right (hhi.trans ?_) h𝔪0.le
    nlinarith
  have hgr := hgram 𝔪 hm3 l hl ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) _ hz1 hz2 hz3 kk
    p hp hk
  obtain ⟨hG1, hG2⟩ := tp_free_G (l := l) h𝔪0 hm
  have hgr' : PathSubspace (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G p (c₁ * kk)
      (dκ / (4 * m.im)) := by
    obtain ⟨W, hW1, hW2⟩ := hgr
    refine ⟨W, hW1, fun v hv => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hW2 v hv) (inv_nonneg.2 hY.le)
    calc dκ / (4 * m.im) * ∑ i, v i ^ 2 = m.im⁻¹ * (dκ / 4 * ∑ i, v i ^ 2) := by field_simp
      _ ≤ _ := h1
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hG1, Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
        ring
  exact tp_source hinj _ hG2 (by positivity) hgr' (B := C₀ * m.im) (by
    calc 1 / (dκ / (4 * m.im)) = 4 / dκ * m.im := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 hY.le)

/-- The class of short paths: at most `𝔪𝔟^{−.039}` sites. -/
def AdmPath (𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (kk : ℕ) (p : Fin kk → Site l) : Prop :=
  1 ≤ kk ∧ (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-(0.039 : ℝ)) ∧ IsShortPath p

/-- The source of a path on the ordinary start event before the first join, from `path_gram`. -/
theorem path_first_source (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ CS d₁ : ℝ, 1 ≤ CS ∧ 0 < d₁ ∧
    ∀ CY B₀ aρ cg Ca ϑ₁ aS bS Csp L₀ : ℝ, ∀ jmax : ℕ, 1 ≤ CY → 31 ≤ B₀ → 19 ≤ aρ → 0 < cg →
      0 < Ca → 0 < ϑ₁ → 0 < aS → 0 < bS → bS < 1 → 0 < Csp → 1 ≤ L₀ →
    ∀ f r₁ : ℝ, 0 < f → 0 < r₁ → ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    RunFrame CY 10000 B₀ L₀ Ag 𝔪 𝔟 l E m g N k → TsWindow κ 𝔟 E →
    ∀ (kk : ℕ) (p : Fin kk → Site l), AdmPath 𝔪 𝔟 l kk p →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let StartO : Set (GridSpace (Site l) n Ωs) := twStart' E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp
        jmax m g (distFam (l := l) : Set (Site l → ℝ)) (k 0) ∩ startPot 𝔪 g (k 0)
    ∃ (StartS : Set (GridSpace (Site l) n Ωs)) (q : GridSpace (Site l) n Ωs → Src l kk),
      MeasurableSet[gridPast (k 0)] StartS ∧ Measurable[gridPast (k 0)] q ∧
      JointFailureBound (gridMeasure P) (gridPast 0) (StartO ∩ StartSᶜ) r₁ ∧
      ∀ ω ∈ StartO ∩ StartS, SrcGood (startData E 𝔪 ρ m g (k 0) ω) p (CS * m.im) f (d₁ * kk)
        (q ω) := by
  obtain ⟨c₁, C₀, hc₁, hC₀, hzero⟩ := first_free κ hκ
  refine ⟨2 * C₀, c₁ / 2, by linarith, by positivity, ?_⟩
  intro CY B₀ aρ cg Ca ϑ₁ aS bS Csp L₀ jmax hCY _ haρ hcg hCa hϑ₁ haS hbS hb1 hCsp hL₀ f r₁ hf hr₁
  obtain ⟨Ag, m₁, hfirst⟩ := path_first κ hκ src_stepH C₀ CY 10000 (max B₀ 32) aρ Ca ϑ₁ cg aS bS
    Csp L₀ jmax hC₀ (by linarith) (by norm_num) (le_max_right _ _) haρ hCa hϑ₁ hcg haS hbS hb1
    hCsp hL₀ (c₁ / 2) f r₁ (by positivity) hf hr₁
  obtain ⟨m₂, h42, hzero⟩ := hzero (max B₀ 32) (le_max_right _ _)
  refine ⟨Ag, max m₁ m₂, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hrf hwin kk p hp ρ StartO
  obtain ⟨h𝔪1, h𝔪2⟩ := max_le_iff.1 h𝔪
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, -, -, hY2, hm, hmesh, hdiv⟩ := hrf
  have h4 : 4 ≤ 𝔪 := h42.trans h𝔪2
  have h1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hfr : PathFrame κ 10000 (max B₀ 32) L₀ Ag 𝔪 𝔟 l E m g N k :=
    ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB.trans (Real.rpow_le_rpow_of_exponent_le h1
      (by linarith [le_max_left B₀ 32])), hwin, hm, hmesh, hdiv⟩
  obtain ⟨hY, hsrc⟩ := hzero 𝔪 𝔟 L₀ Ag h𝔪2 l E m n g N k hfr
  obtain ⟨hk1, hkk, hshort⟩ := hp
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟.le (not_le.1 h).le (by norm_num : (0 : ℝ) ≤ 10000)
    linarith
  have hk𝔪 : (kk : ℝ) ≤ 𝔪 := hkk.trans (mul_le_of_le_one_right h𝔪0.le
    (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num)))
  obtain ⟨q₀, hq₀⟩ := hsrc kk p hshort hk𝔪
  -- the row average `kk/K`
  have hμ : (kk : ℝ) / (𝔪 / m.im) ≤ CY * (1 + Real.log 𝔪) * 𝔟 ^ (-(0.01 : ℝ)) := by
    have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1
    have hY' : m.im ≤ CY * (1 + Real.log 𝔪) := hY2.trans (by gcongr; linarith)
    have hb : 𝔟 ^ (-(0.039 : ℝ)) ≤ 𝔟 ^ (-(0.01 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num)
    rw [div_div_eq_mul_div, div_le_iff₀ h𝔪0]
    calc (kk : ℝ) * m.im ≤ 𝔪 * 𝔟 ^ (-(0.01 : ℝ)) * (CY * (1 + Real.log 𝔪)) :=
          mul_le_mul (hkk.trans (mul_le_mul_of_nonneg_left hb h𝔪0.le)) hY' hY.le (by positivity)
      _ = _ := by ring
  obtain ⟨StartS, q, hSm, hqm, hfail, hgood⟩ := hfirst 𝔪 𝔟 h𝔪1 l E m n Ωs P g N k hfr kk p
    (c₁ * kk) (fun _ => q₀) hk1 hμ measurable_const (fun _ => hq₀)
  refine ⟨StartS, q, hSm, hqm, hfail, fun ω hω => ?_⟩
  have e : c₁ * kk - c₁ / 2 * kk = c₁ / 2 * kk := by ring
  exact e ▸ hgood ω hω

end Anderson2D.ShortPath
