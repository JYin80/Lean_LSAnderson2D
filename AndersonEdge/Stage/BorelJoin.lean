module

public import AndersonEdge.Stage.BorelJoinPoinc
public import AndersonEdge.Stage.BorelJoinStep
public import AndersonEdge.Stage.BorelJoinTests
public import AndersonEdge.Stage.UnitFrame

/-!
# The inputs of the joins over a frame (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

/-- The conditions of the join unit on the size `𝔪` alone. -/
structure BorelJoin_Big (c₀ C₀ cf Ab L₀ Bs 𝔪 : ℝ) : Prop where
  /-- The size is at least `64`. -/
  h64 : 64 ≤ 𝔪
  /-- The size against the lower bound of `Y`. -/
  hc : 4 / c₀ ≤ 𝔪
  /-- The size against the cube of the lower bound of `Y`. -/
  hc3 : 2 / c₀ ^ 3 ≤ 𝔪
  /-- The size against the lower constant of the Fourier field. -/
  hcf : 2 / cf ≤ 𝔪
  /-- The free root is at most `𝔪/4`, with `|Re m|, Y ≤ C₀(2 + log 𝔪)`. -/
  hm : 8 * (C₀ * (2 + Real.log 𝔪)) ≤ 𝔪
  /-- The square of `Y` is at most `𝔪^{1/2}`. -/
  hY2 : (C₀ * (2 + Real.log 𝔪)) ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ)
  /-- The sum of the increments of the potential is at most one. -/
  hZ : (1 + 60 * Real.log 𝔪 / L₀) * 𝔪 ^ (-(0.4 : ℝ)) ≤ 1
  /-- The sum of the corrections is at most one. -/
  hE : 60 * Real.log 𝔪 / L₀ * (6 * 𝔪 ^ (-(0.13 : ℝ))) ≤ 1
  /-- The bound of the incoming matrix. -/
  hG : 12 * (C₀ * (2 + Real.log 𝔪)) ≤ 𝔪 ^ (dExp / Ab)
  /-- The scale `𝔟 ≥ 𝔪^{1/A_b}` absorbs the constant of the gap of `Q`. -/
  h𝔟 : (4 : ℝ) ^ (10000 / dExp) ≤ 𝔪 ^ (1 / Ab)
  /-- The scale `𝔟` absorbs the constant of the allowance `B`. -/
  hBs : Bs + 2 ≤ 𝔪 ^ (dExp / 20 / Ab)

/-- The conditions `BorelJoin_Big` hold for all large `𝔪`. -/
theorem borelJoin_big (c₀ C₀ cf Ab L₀ Bs : ℝ) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hL₀ : 0 < L₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, BorelJoin_Big c₀ C₀ cf Ab L₀ Bs 𝔪 := by
  have hAb0 : 0 < Ab := by linarith
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hlo : ∀ (a b : ℝ) {p : ℝ}, 0 < p → ∀ᶠ 𝔪 : ℝ in atTop, a + b * Real.log 𝔪 ≤ 𝔪 ^ p := by
    intro a b p hp
    have h1 : (fun 𝔪 : ℝ => a + b * Real.log 𝔪) =o[atTop] fun 𝔪 => 𝔪 ^ p := by
      refine Asymptotics.IsLittleO.add ?_ ((isLittleO_log_rpow_atTop hp).const_mul_left b)
      exact Asymptotics.isLittleO_const_left.2
        (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hp)))
    filter_upwards [h1.bound one_pos, eventually_ge_atTop 0] with 𝔪 h2 h3
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h3 _)] at h2
    exact (le_abs_self _).trans h2
  filter_upwards [eventually_ge_atTop (max 64 (max (4 / c₀) (max (2 / c₀ ^ 3) (2 / cf)))),
    hlo (16 * C₀) (8 * C₀) one_pos, hlo (2 * |C₀|) |C₀| (show (0 : ℝ) < 1 / 4 by norm_num),
    hlo 1 (60 / L₀) (show (0 : ℝ) < 0.4 by norm_num),
    hlo 0 (360 / L₀) (show (0 : ℝ) < 0.13 by norm_num),
    hlo (24 * C₀) (12 * C₀) (show 0 < dExp / Ab by positivity),
    hlo (4 ^ (10000 / dExp)) 0 (show 0 < 1 / Ab by positivity),
    hlo (Bs + 2) 0 (show 0 < dExp / 20 / Ab by positivity)] with 𝔪 a1 a2 a3 a4 a5 a6 a7 a8
  simp only [max_le_iff] at a1
  obtain ⟨b1, b2, b3, b4⟩ := a1
  have h0 : 0 < 𝔪 := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hinv : ∀ {x p : ℝ}, x ≤ 𝔪 ^ p → x * 𝔪 ^ (-p) ≤ 1 := fun {x p} h => by
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h0 _)]
    exact h
  refine ⟨b1, b2, b3, b4, ?_, ?_, ?_, ?_, ?_, by simpa using a7, by simpa using a8⟩
  · rw [Real.rpow_one] at a2
    linarith
  · have h1 : |C₀ * (2 + Real.log 𝔪)| ≤ 𝔪 ^ (1 / 4 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 + Real.log 𝔪)]
      linarith
    calc (C₀ * (2 + Real.log 𝔪)) ^ 2 = |C₀ * (2 + Real.log 𝔪)| ^ 2 := (sq_abs _).symm
      _ ≤ (𝔪 ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 𝔪 ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        norm_num
  · exact hinv (by rw [mul_div_right_comm]; exact a4)
  · have h1 := hinv a5
    calc _ = (0 + 360 / L₀ * Real.log 𝔪) * 𝔪 ^ (-(0.13 : ℝ)) := by ring
      _ ≤ 1 := h1
  · linarith

/-- The turning point `Y²γ/𝔪` of (17.4) [eq:W4] and the gap of the reference form against the side:
`l^{−2} ≤ Y²γ/𝔪`, `l²/c_f + 1 + h₀⁻¹(e^s − 1) ≤ l⁶` with `h₀ = Y³γ/𝔪`, and the distance `12l^{−36}`
of neighbouring states is small against `l^{−6}`. -/
theorem borelJoin_gap {c₀ cf 𝔪 γ Y s : ℝ} {l : ℕ} (hc₀ : 0 < c₀) (hcf : 0 < cf) (h𝔪 : 64 ≤ 𝔪)
    (hc : 4 / c₀ ≤ 𝔪) (hc3 : 2 / c₀ ^ 3 ≤ 𝔪) (hcf𝔪 : 2 / cf ≤ 𝔪) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hl : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hY : c₀ ≤ Y) (hs : 0 ≤ s) (hs' : s ≤ 60 * Real.log 𝔪) :
    1 / (l : ℝ) ^ 2 ≤ Y ^ 2 * γ / 𝔪 ∧
      (l : ℝ) ^ 2 / cf + 1 + (Y ^ 3 * γ / 𝔪)⁻¹ * (Real.exp s - 1) ≤ (l : ℝ) ^ 6 ∧
      12 * (12 * ((l : ℝ) ^ 36)⁻¹) * (l : ℝ) ^ 2 ≤ ((l : ℝ) ^ 6)⁻¹ := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hY
  have hl0 : (0 : ℝ) < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, Nat.cast_zero, zero_pow two_ne_zero, mul_zero] at hl
      exact absurd hl (not_le.2 (pow_pos h𝔪0 63))
    · exact_mod_cast h
  have he : Real.exp s ≤ 𝔪 ^ 60 := by
    refine (Real.exp_le_exp.2 hs').trans_eq ?_
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hlu : 𝔪 ^ 32 ≤ (l : ℝ) := by
    have : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
      calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
        _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := by gcongr
        _ = (γ * 𝔪) * (l : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hγ𝔪
    rw [show 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 by ring] at this
    exact (pow_le_pow_iff_left₀ (by positivity) hl0.le two_ne_zero).1 this
  have hlm : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hlu
  have hl64 : 64 ≤ (l : ℝ) := h𝔪.trans hlm
  have hl1 : 1 ≤ (l : ℝ) := by linarith
  have k1 : 1 ≤ c₀ ^ 2 * 𝔪 ^ 2 := by
    rw [div_le_iff₀ hc₀] at hc
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have k3 : 2 ≤ c₀ ^ 3 * 𝔪 := by rw [div_le_iff₀ (by positivity)] at hc3; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) h𝔪0, one_mul]
    calc 𝔪 ≤ (c₀ ^ 2 * 𝔪 ^ 2) * 𝔪 := le_mul_of_one_le_left h𝔪0.le k1
      _ = c₀ ^ 2 * 𝔪 ^ 3 := by ring
      _ ≤ Y ^ 2 * 𝔪 ^ 63 := mul_le_mul (pow_le_pow_left₀ hc₀.le hY 2)
          (pow_le_pow_right₀ h𝔪1 (by norm_num)) (by positivity) (by positivity)
      _ ≤ Y ^ 2 * (γ * (l : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  · have a1 : (l : ℝ) ^ 2 / cf ≤ (l : ℝ) ^ 3 := by
      have : 1 / cf ≤ (l : ℝ) := by
        have : 2 / cf = 2 * (1 / cf) := by ring
        have h0 : 0 < 1 / cf := by positivity
        linarith
      calc (l : ℝ) ^ 2 / cf = (l : ℝ) ^ 2 * (1 / cf) := by ring
        _ ≤ (l : ℝ) ^ 2 * l := by gcongr
        _ = _ := by ring
    have a2 : (Y ^ 3 * γ / 𝔪)⁻¹ * (Real.exp s - 1) ≤ (l : ℝ) ^ 2 := by
      rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc 𝔪 * (Real.exp s - 1) ≤ 𝔪 * 𝔪 ^ 60 := by gcongr; linarith
        _ ≤ (c₀ ^ 3 * 𝔪) * (𝔪 * 𝔪 ^ 60) := le_mul_of_one_le_left (by positivity) (by linarith)
        _ = c₀ ^ 3 * 𝔪 ^ 62 := by ring
        _ ≤ Y ^ 3 * 𝔪 ^ 63 := mul_le_mul (pow_le_pow_left₀ hc₀.le hY 3)
            (pow_le_pow_right₀ h𝔪1 (by norm_num)) (by positivity) (by positivity)
        _ ≤ Y ^ 3 * (γ * (l : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    have a3 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
    have a4 : 1 ≤ (l : ℝ) ^ 3 := one_le_pow₀ hl1
    have a5 : 64 * (l : ℝ) ^ 3 ≤ (l : ℝ) ^ 6 := by
      calc 64 * (l : ℝ) ^ 3 ≤ (l : ℝ) ^ 3 * (l : ℝ) ^ 3 := by
            gcongr
            exact hl64.trans (le_self_pow₀ hl1 (by norm_num))
        _ = _ := by ring
    linarith
  · rw [show 12 * (12 * ((l : ℝ) ^ 36)⁻¹) * (l : ℝ) ^ 2 = 144 / (l : ℝ) ^ 34 by
        field_simp; norm_num,
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 144 * (l : ℝ) ^ 6 ≤ (l : ℝ) ^ 28 * (l : ℝ) ^ 6 := by
          gcongr
          calc (144 : ℝ) ≤ 64 ^ 2 := by norm_num
            _ ≤ (l : ℝ) ^ 2 := by gcongr
            _ ≤ _ := pow_le_pow_right₀ hl1 (by norm_num)
      _ = _ := by ring

/-! ### Facts for the unit -/

/-- The side of the torus: `𝔪^{32} ≤ l` from `𝔪^{63} ≤ γl²` and `γ𝔪 ≤ 1`. -/
private theorem borelJoin_side {𝔪 γ L : ℝ} (h𝔪 : 0 ≤ 𝔪) (hL : 0 ≤ L) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (hl : 𝔪 ^ 63 ≤ γ * L ^ 2) : 𝔪 ^ 32 ≤ L := by
  have h1 : (𝔪 ^ 32) ^ 2 ≤ L ^ 2 := by
    calc (𝔪 ^ 32) ^ 2 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * L ^ 2) := mul_le_mul_of_nonneg_left hl h𝔪
      _ = (γ * 𝔪) * L ^ 2 := by ring
      _ ≤ L ^ 2 := mul_le_of_le_one_left (sq_nonneg L) hγ𝔪
  exact (pow_le_pow_iff_left₀ (pow_nonneg h𝔪 32) hL two_ne_zero).1 h1

/-- The scale `h₀ = Y³γ/𝔪` of the free data. -/
private theorem borelJoin_free_h {l : ℕ} [NeZero l] {E 𝔪 γ Y : ℝ} (ν : Site l → ℂ) :
    (clData E 𝔪 γ Y (0, 0) ν).h = Y ^ 3 * γ / 𝔪 := by
  have h1 : (clData E 𝔪 γ Y (0, 0) ν).h = Y ^ 2 * γ / (𝔪 / Y) := by
    simp only [RespData.h, clData, remVar, neg_zero, Real.exp_zero, mul_one]
  rw [h1, div_div_eq_mul_div]
  ring

/-- A power `V^{−a}` with `a ≥ j` times `L^{2j}` is at most one, for `V = L²`. -/
private theorem borelJoin_rpow_pow {L a x : ℝ} (hL : 1 ≤ L) (j : ℕ) (ha : (j : ℝ) ≤ a)
    (hx : x ≤ (L ^ 2) ^ (-a)) : x * L ^ (2 * j) ≤ 1 := by
  have h0 : 0 < L := by linarith
  have h1 : x ≤ (L ^ (2 * j))⁻¹ := by
    have h2 : (L ^ 2) ^ (-a) ≤ (L ^ 2) ^ (-(j : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL) (neg_le_neg ha)
    rw [Real.rpow_neg (sq_nonneg L) (j : ℝ), Real.rpow_natCast, ← pow_mul] at h2
    exact hx.trans h2
  have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0.le (2 * j))
  rwa [inv_mul_cancel₀ (pow_ne_zero _ h0.ne')] at h3

/-- The size of a field from its distance to the free root: `‖ν‖ ≤ ‖m‖ + Y/4`. -/
private theorem borelJoin_field {m z : ℂ} {Y : ℝ} (hY : 0 < Y)
    (h : ‖z / (Y : ℂ) - m / (Y : ℂ)‖ ≤ 1 / 4) : ‖z‖ ≤ ‖m‖ + Y / 4 := by
  have h2 := (norm_le_norm_add_norm_sub' (z / (Y : ℂ)) (m / (Y : ℂ))).trans (add_le_add le_rfl h)
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY,
    add_mul, div_mul_cancel₀ _ hY.ne'] at h2
  linarith

/-- The inputs of the joins (§18.2 [inw:12.2]): over every frame with the record `UnitFrame.OK`,
the bounds `JumpHyp` and the local Poincaré inequality hold at every incoming join state `j ≥ 1`
where the first spatial line holds. -/
theorem borelJoin_holds : FrameGen L4cUnit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ hcf _ _ _ hU
  obtain ⟨hBase, hRoot, hSym, -, hDelta, -, -⟩ := hU
  refine ⟨6400 / cf + 800, by positivity, ?_⟩
  intro t2 ht2 Ab hAb t4 _ Mo B₀ DS aρ CF Cc hstep5 t6 ht6
  obtain ⟨hB31, -, haρ, -, -⟩ := hstep5
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ?_⟩
  have hL₀0 : 0 < L₀ := lt_of_lt_of_le ht6.2.2.2.2.1 hL₀
  have hCP0 : 0 < t2.CP := lt_of_lt_of_le ht2.2.2.2.1 ht2.2.2.2.2
  set C₁ : ℝ := max (max 17 (8 * t2.CP + 1)) (max (3 * C₀ + 1 / c₀) (C₀ / c₀ + 1 / c₀ + 2))
    with hC₁
  have hC₁17 : 17 ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C₁, 1, lt_of_lt_of_le (by norm_num) hC₁17, one_pos, fun C ϑ h8 => ?_⟩
  intro t8
  have hC : C₁ ≤ t8.C := h8.2.2.1
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  have hC17 : 17 ≤ t8.C := hC₁17.trans hC
  have hCP' : 8 * t2.CP + 1 ≤ t8.C := ((le_max_right _ _).trans (le_max_left _ _)).trans hC
  have hCY : 3 * C₀ + 1 / c₀ ≤ t8.C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hCν : C₀ / c₀ + 1 / c₀ + 2 ≤ t8.C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  have hCpos : 0 < t8.C := by linarith
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hCpos (1 / 4) (by norm_num) Ab
  obtain ⟨𝔪S, hS⟩ := hSym Ab
  obtain ⟨𝔪P, hLP⟩ := borelJoinPoinc_localPoinc U hcf hBase hRoot hSym Ab hAb
  obtain ⟨𝔪T, -, hTests⟩ := borelJoinTests_stepTests B₀ DS
  obtain ⟨_, _, _, Ag₀, _, _, _, _, hstepE⟩ := passDiagPath_step c₀ C₀ Ab B₀
    (max 1 t2.Cpass) aρ hc₀ hC₀ hAb (by linarith) (le_max_left _ _) haρ
  have hnodeE := passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb (by linarith)
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hstepE.and (hnodeE.and
    ((borelJoin_big c₀ C₀ cf Ab L₀ t2.Bs hC₀ hAb hL₀0).and ((eventually_ge_atTop 𝔪B).and
      ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and ((eventually_ge_atTop 𝔪S).and
        ((eventually_ge_atTop 𝔪P).and (eventually_ge_atTop 𝔪T)))))))))
  refine ⟨max Ag₀ 200, 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hstep𝔪, hnode𝔪, hbig, h1, h2, h3, h4, h5, h6⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hl63, hlB, hfree⟩, hmesh, hdiv⟩ :=
    hB B₀ L₀ (max Ag₀ 200) 𝔪 γ 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYle, hre⟩ := hR B₀ L₀ (max Ag₀ 200) 𝔪 γ 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ (max Ag₀ 200) 𝔪 γ 𝔟 l E m n g N k h3 hfr
  have hsym := hS B₀ L₀ (max Ag₀ 200) 𝔪 γ 𝔟 l E m n g N k h4 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have hkN : k N ≤ n := hdiv.2.1
  have hs0 : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hsw : gridTime g (k N) = 60 * Real.log 𝔪 := hdiv.2.2.2.1
  have h64 := hbig.h64
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hγ' : γ ≤ 1 / 𝔪 := (le_div_iff₀ h𝔪0).2 hγ𝔪
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9]
  have hlog0 : 0 ≤ Real.log 𝔪 := zero_le_one.trans hlog1
  -- the root
  have hmn' : ‖m‖ ≤ C₀ * (2 + Real.log 𝔪) + m.im := by
    have h := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h
    linarith
  have hmn : ‖m‖ ≤ 𝔪 / 4 := by linarith [hbig.hm]
  have hY𝔪 : m.im ≤ 𝔪 / 4 := (le_abs_self _).trans ((Complex.abs_im_le_norm m).trans hmn)
  have hY2 : m.im ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ) := (pow_le_pow_left₀ hY.le hYle 2).trans hbig.hY2
  have hY3 : m.im ^ 3 * γ ≤ 𝔪 := by
    have e1 : 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 := by
      refine (Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)).trans_eq ?_
      exact Real.rpow_one 𝔪
    calc m.im ^ 3 * γ = m.im ^ 2 * (m.im * γ) := by ring
      _ ≤ 𝔪 * 1 := mul_le_mul (hY2.trans e1) (by
          refine (mul_le_mul_of_nonneg_right hY𝔪 hγ.le).trans ?_
          linarith) (mul_nonneg hY.le hγ.le) h𝔪0.le
      _ = 𝔪 := mul_one 𝔪
  have hE5 : |E| ≤ 5 := by
    have e1 : 𝔪 ≤ 1 / γ := by rwa [le_div_iff₀ hγ, mul_comm]
    exact BorelJoinStep_energy (l := l) (𝔪 := 1 / γ) (by linarith) (by rwa [one_div_one_div])
      (by linarith)
  -- the side
  have hl32 : 𝔪 ^ 32 ≤ (l : ℝ) := borelJoin_side h𝔪0.le (Nat.cast_nonneg l) hγ𝔪 hl63
  set L : ℝ := (l : ℝ) with hLd
  have h𝔪L : 𝔪 ≤ L := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- the mesh
  have hρ38 : ρ * L ^ 38 ≤ 1 := borelJoin_rpow_pow hL1 19 (by exact_mod_cast haρ) le_rfl
  have hmeshL : g.mesh * L ^ 400 ≤ 1 :=
    borelJoin_rpow_pow hL1 200 (by exact_mod_cast le_max_right Ag₀ 200) hmesh
  have hmesh400 : g.mesh ≤ (L ^ 400)⁻¹ := by
    rwa [← one_div, le_div_iff₀ (pow_pos hL0 400)]
  have hmesh1 : g.mesh ≤ 1 := hmesh400.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have hvar : ∀ i, g.stepVarN γ i ≤ g.mesh := fun i => by
    refine (stb_stepVar g hγ.le i).2.trans ?_
    have h1 : remVar γ (gridTime g i) ≤ 1 := (mul_le_of_le_one_right hγ.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i)))).trans hγ1
    obtain ⟨e1, e2⟩ := passDiagPath_time_step g i
    exact (mul_le_of_le_one_left e1 h1).trans e2
  have hmesh1000 : g.mesh ≤ 𝔪 ^ (-(1000 : ℝ)) := by
    refine hmesh400.trans ?_
    rw [Real.rpow_neg h𝔪0.le, show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos h𝔪0 _) ((pow_le_pow_right₀ h𝔪1 (by norm_num : 1000 ≤ 32 * 400)).trans
      (by
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg h𝔪0.le 32) hl32 400))
  refine ⟨fun _ j => BorelJoinTests_set g γ (𝔪 ^ (-(0.4 : ℝ))) k j,
    hTests 𝔪 γ h6 hγ hγ𝔪 l n Ωs P g k hk N hkN hlB (fun i _ => (hvar i).trans hmesh1000) _, ?_⟩
  intro ℰ hℰ A B hAB c d₀ c₀'
  unfold StepPathE
  intro D Pre t fz ω j hj hStart hT _
  refine ⟨fun _ _ _ _ _ => trivial, fun j' hj'1 hj'2 hprov hpre => ?_⟩
  intro hSp d₀'
  obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
  have hJj : J ≤ j := by omega
  have hJN : J < N := by omega
  have hsym' : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have h𝔟pow : ∀ x : ℝ, 0 ≤ x → 𝔪 ^ (x / Ab) ≤ 𝔟 ^ x := fun x hx => by
    have h1 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := (Real.rpow_le_rpow_iff (Real.rpow_nonneg h𝔪0.le _) h𝔟0.le
      hAb0).1 (by rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_cancel hAb0.ne', Real.rpow_one])
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) h1 hx
    rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_eq_div] at h2
  have h𝔟4 : (4 : ℝ) ^ (10000 / dExp) ≤ 𝔟 := by
    have h := h𝔟pow 1 zero_le_one
    rw [Real.rpow_one] at h
    exact hbig.h𝔟.trans h
  have h𝔟1 : 1 < 𝔟 :=
    (Real.one_lt_rpow (by norm_num) (by norm_num [dExp])).trans_le h𝔟4
  -- the potential at the joins
  have hZ : ∀ i ≤ J + 1, ∀ x, |gridX g γ (k i) ω x| ≤ 1 :=
    borelJoinTests_potential g hdiv hL₀0 h𝔪0 hbig.hZ hStart.2 hJN fun i hi => hT i (hi.trans hJj)
  -- the states at the joins up to `J`
  have hbound : ∀ z : ℂ, ‖z‖ ≤ 𝔪 → ‖z / (m.im : ℂ)‖ ≤ 𝔪 / m.im := fun z hz => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le]
    exact div_le_div_of_nonneg_right hz hY.le
  have hQ : ∀ i ≤ J, RootState (Pre ω i) ∧ ∀ x, 1 / 2 ≤ (Pre ω i).y x ∧ (Pre ω i).y x ≤ 2 ∧
      ‖(Pre ω i).ν x‖ ≤ 𝔪 / m.im := by
    intro i hi
    have hΔi : ∀ x, ‖(Pre ω i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x =>
      ((hpre i (by omega)).1.1 x).trans hΔ
    refine ⟨rowBarrier_preRS hsym' hk hγ h𝔪0 hY h𝔟1 i
      (displacement_isSome hY (by norm_num) hΔi), fun x => ?_⟩
    have h := abs_le.1 (rowNode_y hY hΔi x)
    refine ⟨by linarith [h.1], by linarith [h.2], ?_⟩
    have h2 := (norm_le_norm_add_norm_sub' ((Pre ω i).ν x) (m / (m.im : ℂ))).trans
      (add_le_add le_rfl (hΔi x))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le] at h2
    refine h2.trans ?_
    rw [le_div_iff₀ hY, add_mul, div_mul_cancel₀ _ hY.ne']
    linarith
  -- the step from the last node of stage `J`
  set p := k (J + 1) - 1 with hp
  have hkJ : k J < k (J + 1) := hk (Nat.lt_succ_self J)
  have hkJN : k (J + 1) ≤ k N := hk.monotone (Nat.succ_le_of_lt hJN)
  have hk0J : k 0 ≤ k J := hk.monotone (Nat.zero_le J)
  have hn1 : k J ≤ p := by omega
  have hn2 : p < k (J + 1) := by omega
  have hn3 : p + 1 = k (J + 1) := by omega
  have hn4 : p < n := by omega
  have hp0 : k 0 ≤ p := hk0J.trans hn1
  have hsp : s₀ ≤ gridTime g p := hs0.symm.trans_le (stb_time_mono g hp0)
  have hsp0 : 0 ≤ gridTime g p := stb_time_nonneg g p
  have hs1 : gridTime g (k (J + 1)) ≤ 60 * Real.log 𝔪 := hsw ▸ stb_time_mono g hkJN
  have hpp : gridTime g p ≤ gridTime g (k (J + 1)) := stb_time_mono g hn2.le
  have htstep := passDiagPath_time_step g p
  rw [hn3] at htstep
  have hbundle := hprov p hp0 hn2
  have hstop := borelJoinTests_stop E 𝔪 γ 𝔟 ρ m g ℰ k ω hp0 hY t2 t4 t6 t8 DS _ _ A B _
    (max 1 t2.Cpass) hΔ (le_max_right _ _) _ Mo _ _ hbundle
  have hdraw : ∀ y, |drawAt ω p y| ≤ g.stepVarN γ p ^ (-(1 / 12 : ℝ)) := (hT J hJj).2
  obtain ⟨ν, ν', hν, hbs, -⟩ := hstep𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYle hre
    n Ωs g E t2.CP t8.C (U.delta t8 𝔟 m.im) (max Ag₀ 200) ℰ k hk hsym' hΔ (le_max_left _ _) hmesh
    ω J p hn1 hn2 hn4 hsp0 (hpp.trans hs1) (by rw [hn3]; exact hs1) hstop hdraw
  obtain ⟨ν₀, hν₀, hpt, hDn⟩ := hnode𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYle hre n Ωs g E
    aρ t2.CP t8.C (U.delta t8 𝔟 m.im) (max 1 t2.Cpass) ℰ k hk hsym' haρ hΔ (le_max_left _ _) ω J p
    hn1 hn2 hsp0 (hpp.trans hs1) hstop
  obtain rfl : ν = ν₀ := Option.some.inj (hν.symm.trans hν₀)
  have hPre : Pre ω (J + 1) = baseData (stageBaseE m.im ℰ ω (J + 1)) E 𝔪 γ m.im
      (gridX g γ (p + 1) ω, gridTime g (p + 1)) ν' :=
    (passDiagPath_next E 𝔪 γ 𝔟 ρ m g ℰ k hk ω hn1 hn2 hν hbs).2 hn3
  have hroot' : IsPositiveRoot
        (respHam' (stageBaseE m.im ℰ ω (J + 1)) (gridX g γ (p + 1) ω)) E
        (remVar γ (gridTime g (p + 1))) ν' ∧ ∀ x, ‖ν' x - ν x‖ ≤ ρ := by
    unfold baseStep at hbs
    split_ifs at hbs with h
    obtain rfl := Option.some.inj hbs
    exact h.exists.choose_spec
  have hroot := hpt.root
  dsimp only at hroot
  rw [← (remVar_shift h𝔪0 hγ hγ𝔪 (gridTime g p)).2] at hroot
  rw [hn3] at hPre hroot'
  have hord : Ordinary (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω p) d₀ d₀.h (gridTime g p) m 𝔟
      (Real.log 𝔪) (A (gridTime g p)) (B (gridTime g p)) t2.CP t8.C (U.delta t8 𝔟 m.im) :=
    hbundle.1
  rw [hDn] at hord
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  set p0 : (Site l → ℝ) × ℝ := (gridX g γ p ω, gridTime g p) with hp0d
  set p1 : (Site l → ℝ) × ℝ := (gridX g γ (k (J + 1)) ω, gridTime g (k (J + 1))) with hp1d
  have hνΔ : ∀ x, ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x => (hord.1 x).trans hΔ
  have hyν : ∀ x, |(ν x).im / m.im - 1| ≤ 1 / 4 := fun x => by
    have h := (rowNode_y hY hord.1 x).trans hΔ
    have e : (baseData H0 E 𝔪 γ m.im p0 ν).y x = (ν x).im / m.im := by
      simp only [RespData.y, baseData, Complex.div_ofReal_im]
    rwa [e] at h
  have hνn : ∀ x, ‖ν x‖ ≤ ‖m‖ + m.im / 4 := fun x => borelJoin_field hY (hνΔ x)
  have hre' : ∀ x, |(ν x).re| ≤ 𝔪 := fun x =>
    (Complex.abs_re_le_norm _).trans ((hνn x).trans (by linarith))
  have hZstep : ∀ x, |p1.1 x - p0.1 x| ≤ g.mesh ^ (5 / 12 : ℝ) := fun x => by
    have hv0 : 0 < g.stepVarN γ p := stb_stepVar_pos g hγ hn4
    have e := congrFun (gridX_succ_sub g γ p hn4 ω) x
    simp only [Pi.sub_apply] at e
    rw [hn3] at e
    simp only [hp0d, hp1d]
    rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hdraw x) (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0,
      show (1 / 2 : ℝ) + -(1 / 12) = 5 / 12 by norm_num]
    exact Real.rpow_le_rpow hv0.le (hvar p) (by norm_num)
  have hμZ : g.mesh ^ (5 / 12 : ℝ) * L ^ 160 ≤ 1 := by
    have hm0 : 0 ≤ g.mesh := htstep.1.trans htstep.2
    have h1 : g.mesh ^ (5 / 12 : ℝ) ≤ ((L ^ 400)⁻¹) ^ (5 / 12 : ℝ) :=
      Real.rpow_le_rpow hm0 hmesh400 (by norm_num)
    have h2 : ((L ^ 400)⁻¹) ^ (5 / 12 : ℝ) ≤ (L ^ 160)⁻¹ := by
      rw [Real.inv_rpow (pow_nonneg hL0.le _), ← Real.rpow_natCast L 400,
        ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 160]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg hL0.le 160)
    rwa [inv_mul_cancel₀ (pow_ne_zero 160 hL0.ne')] at h3
  obtain ⟨hnear, hy'⟩ := borelJoinStep_near hpt.realSym p0 p1 ν ν' hroot hroot'.1 hγ hγ𝔪 hc₀ hYlo
    (show m.im ≤ 𝔪 by linarith) hY3 h64 hbig.hc hbig.hc3 hl63 hroot'.2 hρ38 hyν hre' hsp0 hpp
    hs1 htstep.2 hmeshL hZstep hμZ
  rw [← hPre] at hnear hy'
  have hρ1 : ρ ≤ 1 :=
    (le_mul_of_one_le_right (Real.rpow_nonneg (sq_nonneg _) _) (one_le_pow₀ hL1)).trans hρ38
  have hν' : ∀ x, ‖ν' x‖ ≤ ‖m‖ + m.im / 4 + 1 := fun x => by
    linarith [norm_le_norm_add_norm_sub' (ν' x) (ν x), hroot'.2 x, hνn x]
  have hPν : ∀ x, (Pre ω (J + 1)).ν x = ν' x / (m.im : ℂ) := fun x => by
    rw [hPre, baseData]
  -- the incoming matrices are bounded
  have hG12 : 12 * max 1 m.im ≤ 𝔟 ^ dExp := by
    have hd0 : (0 : ℝ) ≤ dExp := by norm_num [dExp]
    rcases le_total 1 m.im with h | h
    · rw [max_eq_right h]
      exact (mul_le_mul_of_nonneg_left hYle (by norm_num)).trans (hbig.hG.trans (h𝔟pow dExp hd0))
    · rw [max_eq_left h, mul_one]
      have h6 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h𝔟4 hd0
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show 10000 / dExp * dExp = ((10000 : ℕ) : ℝ) by norm_num [dExp], Real.rpow_natCast] at h6
      exact le_trans (le_trans (by norm_num : (12 : ℝ) ≤ 4 ^ 2)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) h6
  obtain ⟨hGu, hGn⟩ := borelJoinTests_inverse g hdiv hL₀0 h𝔪1 hγ hγ𝔪 h𝔟1.le hY hY2 hE5 hbig.hE
    hG12 hℰ hJN hZ (fun i hi => by
      rcases Nat.lt_or_ge i (J + 1) with h | h
      · exact hQ i (by omega)
      obtain rfl : i = J + 1 := by omega
      refine ⟨hnear.root', fun x => ⟨(hy' x).1, (hy' x).2, ?_⟩⟩
      exact (congrArg norm (hPν x)).trans_le (hbound _ ((hν' x).trans (by linarith))))
    (J + 1) le_rfl
  -- the reference form
  obtain ⟨hη, hM, hg⟩ := borelJoin_gap (l := l) hc₀ hcf h64 hbig.hc hbig.hc3 hbig.hcf hγ hγ𝔪 hl63
    hYlo hsp0 (hpp.trans hs1)
  have hd₀h : d₀.h = m.im ^ 3 * γ / 𝔪 := borelJoin_free_h _
  obtain ⟨hpsd, hanti, hgapM⟩ :=
    borelJoinPoinc_reference (l := l) h𝔪1 hγ hcf hfree hsym hη hsp0 hpp
  have hgap := hgapM ((l : ℝ) ^ 6) (by rw [← hd₀h] at hM; exact hM)
  -- the caps
  have hsk : s₀ ≤ gridTime g (k (J + 1)) := hsp.trans hpp
  obtain ⟨hAB1, hAB2, -⟩ := hAB
  obtain ⟨-, hA1, hB1⟩ := hAB1 _ _ hsp hpp
  obtain ⟨hAl, hBlo, hBhi, -⟩ := hAB2 _ hsk
  have hAl0 := (hAB2 _ hsp).1
  have hstepd : gridTime g (k (J + 1)) - gridTime g p ≤ 1 := htstep.2.trans hmesh1
  have hexp2 : ∀ a : ℝ, a ≤ 1 / 4 → Real.exp a ≤ 2 := fun a ha => by
    rw [← Real.le_log_iff_exp_le two_pos]
    linarith [Real.log_two_gt_d9]
  set A' := A (gridTime g (k (J + 1))) with hA'd
  set B' := B (gridTime g (k (J + 1))) with hB'd
  have h𝔟a : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟1.le (by norm_num [aExp])
  have hA'1 : 1 ≤ A' := h𝔟a.trans hAl
  have hA'0 : 0 ≤ A' := zero_le_one.trans hA'1
  have hAs : A (gridTime g p) ≤ 2 * A' :=
    hA1.trans (mul_le_mul_of_nonneg_right (hexp2 _ (by linarith)) hA'0)
  have hμB : (L ^ 2)⁻¹ ≤ B' := by
    refine le_trans ?_ hBlo
    have h1 : (L ^ 2)⁻¹ ≤ 𝔟 ^ (-bjExp) := by
      rw [Real.rpow_neg h𝔟0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos h𝔟0 _) ?_
      have h3 : 𝔟 ^ bjExp ≤ 𝔟 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp])
      rw [Real.rpow_one] at h3
      calc 𝔟 ^ bjExp ≤ 2 * 𝔪 := h3.trans h𝔟2
        _ ≤ 𝔪 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h𝔪0.le
        _ ≤ L ^ 2 := pow_le_pow_left₀ h𝔪0.le h𝔪L 2
    exact h1.trans (le_mul_of_one_le_right (Real.rpow_nonneg h𝔟0.le _) (one_le_pow₀ hA'1))
  have hB'0 : 0 ≤ B' := le_trans (inv_nonneg.2 (sq_nonneg L)) hμB
  have hBs : B (gridTime g p) ≤ 2 * B' :=
    hB1.trans (mul_le_mul_of_nonneg_right (hexp2 _ (by linarith)) hB'0)
  have hBA : B' ≤ A' ^ 4 := by
    refine hBhi.trans (mul_le_of_le_one_left (pow_nonneg hA'0 _) ?_)
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟0 _)]
    exact hbig.hBs.trans (h𝔟pow (dExp / 20) (by norm_num [dExp]))
  -- the state at the join
  have hd'm : (Pre ω (J + 1)).m = 𝔪 / m.im := by rw [hPre, baseData]
  have hd'β : (Pre ω (J + 1)).β = m.im ^ 2 * remVar γ (gridTime g (k (J + 1))) := by
    rw [hPre, baseData]
  have hmY : 𝔪 / (Pre ω (J + 1)).m = m.im := by rw [hd'm, div_div_cancel₀ h𝔪0.ne']
  have hc3 : 2 ≤ c₀ ^ 3 * 𝔪 := by
    have h := (div_le_iff₀ (pow_pos hc₀ 3)).1 hbig.hc3
    linarith
  have hc2 : 1 ≤ c₀ ^ 2 * 𝔪 := by
    rcases le_total 1 c₀ with h | h
    · exact h𝔪1.trans (le_mul_of_one_le_left h𝔪0.le (one_le_pow₀ h))
    · have h2 : c₀ ^ 3 * 𝔪 ≤ c₀ ^ 2 * 𝔪 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc₀.le h (by norm_num)) h𝔪0.le
      linarith
  obtain ⟨hsqrt, hβinv, -, -⟩ := borelJoinStep_scales (d := Pre ω (J + 1)) hc₀ h𝔪1 hγ hγ𝔪 hl63 hYlo
    hc2 hc3 hs1 hd'm hd'β
  have hSpd : SpatialFirst (Pre ω (J + 1)) distFam t6.aEnd t6.bS
      (capLen 𝔟 s₀ (gridTime g (k (J + 1)))) t8.C :=
    ⟨hSp.1, fun w hw F hF => hSp.2 w hw F (hFam.2.1 hF)⟩
  have hνd' : ∀ x, ‖(Pre ω (J + 1)).ν x‖ ≤ t8.C * (2 + Real.log 𝔪) := fun x => by
    rw [hPν, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    obtain ⟨q, hq⟩ : ∃ q, q = 2 + Real.log 𝔪 := ⟨_, rfl⟩
    rw [← hq] at hmn' ⊢
    have hq1 : 1 ≤ q := by linarith
    have hq0 : 0 ≤ q := by linarith
    have h2 : C₀ * q ≤ C₀ / c₀ * m.im * q := by
      have h3 := mul_le_mul_of_nonneg_left hYlo (div_nonneg hC₀.le hc₀.le)
      rw [div_mul_cancel₀ _ hc₀.ne'] at h3
      exact mul_le_mul_of_nonneg_right h3 hq0
    have h4 : 1 ≤ 1 / c₀ * m.im * q := by
      have h3 := mul_le_mul_of_nonneg_left hYlo (one_div_nonneg.2 hc₀.le)
      rw [one_div_mul_cancel hc₀.ne'] at h3
      exact h3.trans (le_mul_of_one_le_right (zero_le_one.trans h3) hq1)
    have h5 : m.im ≤ m.im * q := le_mul_of_one_le_right hY.le hq1
    have h6 : (C₀ / c₀ + 1 / c₀ + 2) * (m.im * q) ≤ t8.C * (m.im * q) :=
      mul_le_mul_of_nonneg_right hCν (mul_nonneg hY.le hq0)
    have e1 : (C₀ / c₀ + 1 / c₀ + 2) * (m.im * q) =
        C₀ / c₀ * m.im * q + 1 / c₀ * m.im * q + 2 * (m.im * q) := by ring
    have e2 : t8.C * q * m.im = t8.C * (m.im * q) := by ring
    rw [e2]
    linarith [hν' x]
  have hJump : JumpHyp (Pre ω (J + 1)) d₀ d₀.h (gridTime g (k (J + 1))) 𝔪 𝔟 A' B' t8.C t6.aEnd
      t6.bS (capLen 𝔟 s₀ (gridTime g (k (J + 1)))) := by
    refine borelJoinStep_jump hnear hord hΔ h𝔟4 hCP0.le hA'1 (le_trans (zero_le_one.trans h𝔟a) hAl0)
      hAs hBs hμB hBA hpsd hanti hgap hg hy' hνd' hGu hGn ?_ ?_ hsqrt hβinv hl32 hC17 hCP' hSpd
    · rw [hmY]
      refine le_trans ?_ hYlo
      have h2 : 1 / c₀ ≤ t8.C := by linarith
      have h3 := inv_anti₀ (one_div_pos.2 hc₀) h2
      rwa [one_div, inv_inv] at h3
    · rw [hmY]
      have h1 : C₀ * (2 + Real.log 𝔪) ≤ (3 * C₀) * Real.log 𝔪 := by
        have h2 := mul_le_mul_of_nonneg_left hlog1 (mul_nonneg zero_le_two hC₀.le)
        linear_combination h2
      have h3 : 3 * C₀ ≤ t8.C := by linarith [one_div_nonneg.2 hc₀.le]
      exact hYle.trans (h1.trans (mul_le_mul_of_nonneg_right h3 hlog0))
  refine ⟨hJump, hLP B₀ L₀ (max Ag₀ 200) 𝔪 γ 𝔟 l E m n g N k h5 hfr _ _ hsk ?_ hJump.2.2.1⟩
  rw [hPre]
  exact borelJoinPoinc_baseData_h H0 E E 𝔪 γ m.im p1 ν' fun _ => m

end AndersonEdge
