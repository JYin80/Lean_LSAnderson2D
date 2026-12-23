module

public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Stage.BorelJoinPoinc
public import Anderson2D.Stage.BorelJoinStep
public import Anderson2D.Stage.BorelJoinTests
public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Stage.RowNode

/-!
# The inputs of the joins

The step unit of §15.1 and the end of §14.9 of Proposition 8 [wa:prop]: the hypotheses of
Proposition 9 [co:jump] and the local Poincaré inequality at every incoming join state.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The size conditions -/

private theorem bj_log (C : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * (2 + Real.log x) ^ n ≤ x ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).bound
    (c := (|C| * 2 ^ n + 1)⁻¹) (by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (0 : ℝ)]
    with x hx h2 h0
  have hl0 : 0 ≤ Real.log x := le_trans zero_le_two h2
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl0 n),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _), inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  refine le_trans ?_ hx
  have h3 : (2 + Real.log x) ^ n ≤ 2 ^ n * Real.log x ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h4 : C * (2 + Real.log x) ^ n ≤ |C| * (2 ^ n * Real.log x ^ n) :=
    mul_le_mul (le_abs_self C) h3 (pow_nonneg (by linarith) n) (abs_nonneg _)
  refine h4.trans ?_
  have h5 : 0 ≤ Real.log x ^ n := pow_nonneg hl0 n
  have e : Real.log x ^ n * (|C| * 2 ^ n + 1) =
      |C| * (2 ^ n * Real.log x ^ n) + Real.log x ^ n := by ring
  rw [e]
  linarith

private theorem bj_const (K : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, K ≤ x ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop K

/-- The size conditions of the unit on `𝔪` alone: the numerical rows of the end of §14.9 of
Proposition 8 [wa:prop]. -/
structure BorelJoin_Big (c₀ C₀ cf Ab L₀ Bs 𝔪 : ℝ) : Prop where
  h64 : 64 ≤ 𝔪
  hc : 4 / c₀ ≤ 𝔪
  hc3 : 2 / c₀ ^ 3 ≤ 𝔪
  hcf : 2 / cf ≤ 𝔪
  hm : 4 * (C₀ * (2 + Real.log 𝔪) + C₀) ≤ 𝔪
  hY3 : (C₀ * (2 + Real.log 𝔪)) ^ 3 ≤ 𝔪 ^ 2
  hY2 : (C₀ * (2 + Real.log 𝔪)) ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ)
  hZ : (1 + 60 * Real.log 𝔪 / L₀) * 𝔪 ^ (-(0.4 : ℝ)) ≤ 1
  hE : 60 * Real.log 𝔪 / L₀ * (6 * 𝔪 ^ (-(0.13 : ℝ))) ≤ 1
  hG : 12 * (C₀ * (2 + Real.log 𝔪)) ≤ 𝔪 ^ (dExp / Ab)
  h𝔟 : (4 : ℝ) ^ (10000 / dExp) ≤ 𝔪 ^ (1 / Ab)
  hBs : Bs + 2 ≤ 𝔪 ^ (dExp / 20 / Ab)
  hh : (c₀ ^ 3)⁻¹ ≤ 𝔪 ^ dExp
  hβ : (c₀ ^ 2)⁻¹ ≤ 𝔪 ^ dExp

private theorem bj_big (c₀ C₀ cf Ab L₀ Bs : ℝ) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hL₀ : 0 < L₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, BorelJoin_Big c₀ C₀ cf Ab L₀ Bs 𝔪 := by
  have hAb0 : 0 < Ab := by linarith
  have hd : 0 < dExp := by norm_num [dExp]
  filter_upwards [eventually_ge_atTop (64 : ℝ), eventually_ge_atTop (4 / c₀),
    eventually_ge_atTop (2 / c₀ ^ 3), eventually_ge_atTop (2 / cf), bj_log (8 * C₀) 1 one_pos,
    bj_log (C₀ ^ 3) 3 two_pos, bj_log (C₀ ^ 2) 2 (show (0 : ℝ) < 1 / 2 by norm_num),
    bj_log (1 + 60 / L₀) 1 (show (0 : ℝ) < 0.4 by norm_num),
    bj_log (360 / L₀) 1 (show (0 : ℝ) < 0.13 by norm_num),
    bj_log (12 * C₀) 1 (div_pos hd hAb0),
    bj_const ((4 : ℝ) ^ (10000 / dExp)) (show 0 < 1 / Ab by positivity),
    bj_const (Bs + 2) (show 0 < dExp / 20 / Ab by positivity), bj_const (c₀ ^ 3)⁻¹ hd,
    bj_const (c₀ ^ 2)⁻¹ hd, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)]
    with 𝔪 h64 hc hc3 hcf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hl
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl0 : 0 ≤ Real.log 𝔪 := le_trans zero_le_one hl
  rw [pow_one, Real.rpow_one] at h1
  rw [pow_one] at h4 h5 h6
  have h2' : 𝔪 ^ (2 : ℝ) = 𝔪 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2'] at h2
  have hZ : 1 + 60 * Real.log 𝔪 / L₀ ≤ (1 + 60 / L₀) * (2 + Real.log 𝔪) := by
    have e : (1 + 60 / L₀) * (2 + Real.log 𝔪) =
        1 + 60 * Real.log 𝔪 / L₀ + (1 + Real.log 𝔪 + 2 * (60 / L₀)) := by
      ring
    rw [e]
    have : 0 ≤ 60 / L₀ := by positivity
    linarith
  have hE : 60 * Real.log 𝔪 / L₀ * 6 ≤ 360 / L₀ * (2 + Real.log 𝔪) := by
    have e : 360 / L₀ * (2 + Real.log 𝔪) = 60 * Real.log 𝔪 / L₀ * 6 + 720 / L₀ := by ring
    rw [e]
    have : 0 ≤ 720 / L₀ := by positivity
    linarith
  refine ⟨h64, hc, hc3, hcf, ?_, ?_, ?_, ?_, ?_, ?_, h7, h8, h9, h10⟩
  · have : 0 ≤ C₀ * Real.log 𝔪 := mul_nonneg hC₀.le hl0
    linarith
  · rwa [mul_pow]
  · rwa [mul_pow]
  · rw [Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
    exact hZ.trans h4
  · rw [Real.rpow_neg h𝔪0.le, ← mul_assoc, ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
    exact hE.trans h5
  · rw [← mul_assoc]
    exact h6

/-! ### The bundle at a node -/

private theorem bj_opSum (A : ℕ → Matrix (Site l) (Site l) ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ i < n, OpNormLe (A i) t) : OpNormLe (∑ i ∈ Finset.range n, A i) (n * t) := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖∑ i ∈ Finset.range n, A i‖ ≤ ∑ i ∈ Finset.range n, t :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
      lateSmoothSteps_norm_le ht (hA i (Finset.mem_range.1 hi)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact (lateSmoothSteps_opNormLe_iff (mul_nonneg (Nat.cast_nonneg n) ht)).2 h

private theorem bj_stop {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (DS j30 j31 : ℝ) (A B : ℝ → ℝ)
    (Δ Cp : ℝ) (hΔ : Δ ≤ 1 / 4) (hCp : t2.Cpass ≤ Cp) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
    (dF : RespData l) (sF : ℝ)
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
      ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m)
      m dF sF (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    passDiagTests_stop E 𝔪 𝔟 ρ t2.CP t8.C Δ Cp m g ℰ k ω i := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  have hm : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).m = 1 / (1 / 𝔪 * m.im) := by
    unfold stageDataE
    split_ifs <;> rfl
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => (hP w (by exact_mod_cast hw) x).trans hCp⟩
  cases hr : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i with
  | some ν => rfl
  | none =>
    exfalso
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have hν : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
      unfold stageDataE
      rw [ite_eq_right (not_lt.2 hi), hr]
      simp [baseData]
    have h := (h1 x).trans hΔ
    rw [hν, zero_sub, norm_neg] at h
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    have h' := (Complex.abs_im_le_norm _).trans h
    rw [him, abs_one] at h'
    norm_num at h'

/-! ### The unit -/

set_option maxHeartbeats 1000000 in
-- one proof assembles all the hypotheses of the unit
/-- Proposition 8 [wa:prop]: over every frame with the record `UnitFrame.OK`, the hypotheses of
Proposition 9 [co:jump] and the local Poincaré inequality hold at every incoming join state. -/
theorem borelJoin_holds : FrameGen Asm.L4cUnit := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ hcf _ _ hU
  obtain ⟨hBase, hRoot, hSym, -, hDelta, -⟩ := hU
  refine ⟨6400 / cf + 800, by positivity, ?_⟩
  intro t2 ht2 Ab hAb t4 _ Mo B₀ DS aρ CF Cc hstep5 t6 ht6
  obtain ⟨hB31, -, haρ, -, -⟩ := hstep5
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ?_⟩
  have hL₀0 : 0 < L₀ := lt_of_lt_of_le ht6.2.2.2.2.1 hL₀
  have hCP0 : 0 < t2.CP := lt_of_lt_of_le ht2.2.2.2.1 ht2.2.2.2.2
  have hBs0 : 0 < t2.Bs := ht2.2.2.1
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
  obtain ⟨𝔪P, hLP⟩ := BorelJoinPoinc_localPoinc U hcf hBase hRoot hSym Ab hAb
  obtain ⟨𝔪T, -, hTests⟩ := BorelJoinTests_stepTests B₀ DS
  obtain ⟨_, _, _, Ag₀, _, _, _, _, hstepE⟩ := passDiagPath_step c₀ C₀ Ab B₀
    (max 1 t2.Cpass) aρ hc₀ hC₀ hAb (by linarith) (le_max_left _ _) haρ
  have hnodeE := passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb (by linarith)
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hstepE.and (hnodeE.and
    ((bj_big c₀ C₀ cf Ab L₀ t2.Bs hC₀ hAb hL₀0).and ((eventually_ge_atTop 𝔪B).and
      ((eventually_ge_atTop 𝔪R).and ((eventually_ge_atTop 𝔪D).and ((eventually_ge_atTop 𝔪S).and
        ((eventually_ge_atTop 𝔪P).and (eventually_ge_atTop 𝔪T)))))))))
  refine ⟨max Ag₀ 200, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hstep𝔪, hnode𝔪, hbig, h1, h2, h3, h4, h5, h6⟩ := h𝔪₀ 𝔪 h𝔪
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, -, hl32, hlB, hfree, hmesh, hdiv⟩ :=
    hB B₀ L₀ (max Ag₀ 200) 𝔪 𝔟 l E m n g N k h1 hfr
  obtain ⟨hYlo, hYhi, hre⟩ := hR B₀ L₀ (max Ag₀ 200) 𝔪 𝔟 l E m n g N k h2 hfr
  obtain ⟨-, hΔ⟩ := hD B₀ L₀ (max Ag₀ 200) 𝔪 𝔟 l E m n g N k h3 hfr
  have hsym := hS B₀ L₀ (max Ag₀ 200) 𝔪 𝔟 l E m n g N k h4 hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have hkN : k N ≤ n := hdiv.2.1
  have hs0 : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hsw : gridTime g (k N) = 60 * Real.log 𝔪 := hdiv.2.2.2.1
  have hlen := hdiv.2.2.2.2
  have h64 := hbig.h64
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9]
  -- the root
  have hYle : m.im ≤ C₀ * (2 + Real.log 𝔪) := hYhi
  have hmn : ‖m‖ ≤ 𝔪 / 4 := by
    have h := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h
    have := hbig.hm
    linarith
  have hY𝔪 : m.im ≤ 𝔪 / 4 := (le_abs_self _).trans ((Complex.abs_im_le_norm m).trans hmn)
  have hY3 : m.im ^ 3 ≤ 𝔪 ^ 2 := (pow_le_pow_left₀ hY.le hYle 3).trans hbig.hY3
  have hY2 : m.im ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ) := (pow_le_pow_left₀ hY.le hYle 2).trans hbig.hY2
  have hE5 : |E| ≤ 5 := BorelJoinStep_energy (by linarith) hfree (by linarith)
  -- the side
  set L : ℝ := (l : ℝ) with hLd
  have h𝔪L : 𝔪 ≤ L := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
  have hL64 : 64 ≤ L := h64.trans h𝔪L
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- the mesh
  have hρ38 : ρ * L ^ 38 ≤ 1 := by
    have h1 : ρ ≤ (L ^ 38)⁻¹ := by
      have h2 : (L ^ 2) ^ (-aρ) ≤ (L ^ 2) ^ (-((19 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL1) (neg_le_neg (by exact_mod_cast haρ))
      rwa [Real.rpow_neg (sq_nonneg L) ((19 : ℕ) : ℝ), Real.rpow_natCast, ← pow_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hL0.le 38)
    rwa [inv_mul_cancel₀ (pow_ne_zero 38 hL0.ne')] at h3
  have hmesh400 : g.mesh ≤ (L ^ 400)⁻¹ := by
    refine le_trans hmesh ?_
    have h2 : (L ^ 2) ^ (-max Ag₀ 200) ≤ (L ^ 2) ^ (-((200 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL1)
        (neg_le_neg (by exact_mod_cast le_max_right Ag₀ 200))
    rwa [Real.rpow_neg (sq_nonneg L) ((200 : ℕ) : ℝ), Real.rpow_natCast, ← pow_mul] at h2
  have hmesh1 : g.mesh ≤ 1 := hmesh400.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have hmeshL : g.mesh * L ^ 400 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hmesh400 (pow_nonneg hL0.le 400)
    rwa [inv_mul_cancel₀ (pow_ne_zero 400 hL0.ne')] at h
  have hvar : ∀ i, g.stepVarN (1 / 𝔪) i ≤ g.mesh := fun i => by
    refine (stb_stepVar g (one_div_nonneg.2 h𝔪0.le) i).2.trans ?_
    have h1 : remVar (1 / 𝔪) (gridTime g i) ≤ 1 := by
      have e1 : 1 / 𝔪 ≤ 1 := by
        rw [div_le_one h𝔪0]
        exact h𝔪1
      have e2 : Real.exp (-gridTime g i) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i))
      exact (mul_le_mul e1 e2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
    obtain ⟨e1, e2⟩ := passDiagPath_time_step g i
    exact (mul_le_mul h1 e2 e1 zero_le_one).trans_eq (one_mul _)
  have hmesh1000 : g.mesh ≤ 𝔪 ^ (-(1000 : ℝ)) := by
    refine hmesh400.trans ?_
    rw [Real.rpow_neg h𝔪0.le, show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos h𝔪0 _) ((pow_le_pow_right₀ h𝔪1 (by norm_num : 1000 ≤ 400 * 32)).trans
      (by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg h𝔪0.le 32) hl32 400))
  refine ⟨fun _ j => BorelJoinTests_set g (1 / 𝔪) (𝔪 ^ (-(0.4 : ℝ))) k j,
    hTests 𝔪 h6 l n Ωs P g k hk N hkN hlB (fun i _ => (hvar i).trans hmesh1000) _, ?_⟩
  intro ℰ hℰ A B hAB c d₀ c₀'
  unfold StepPathE
  intro D Pre t fz ω j hj hStart hT _
  refine ⟨fun _ _ _ _ _ => trivial, fun j' hj'1 hj'2 hprov hpre => ?_⟩
  intro hSp d₀'
  obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
  have hJj : J ≤ j := by omega
  have hJN : J < N := by omega
  have hsym' : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have h𝔟1 : 1 < 𝔟 := by
    refine lt_of_lt_of_le ?_ ((Real.rpow_le_rpow_iff (Real.rpow_nonneg h𝔪0.le _) h𝔟0.le hAb0).1
      (show (𝔪 ^ (1 / Ab)) ^ Ab ≤ 𝔟 ^ Ab by
        rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_cancel hAb0.ne', Real.rpow_one]))
    exact Real.one_lt_rpow (by linarith) (by positivity)
  have h𝔟pow : ∀ x : ℝ, 0 ≤ x → 𝔪 ^ (x / Ab) ≤ 𝔟 ^ x := fun x hx => by
    have h1 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := (Real.rpow_le_rpow_iff (Real.rpow_nonneg h𝔪0.le _) h𝔟0.le
      hAb0).1 (by rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_cancel hAb0.ne', Real.rpow_one])
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) h1 hx
    rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_eq_div] at h2
  -- the number of stages
  have hNL : (N : ℝ) * L₀ ≤ 60 * Real.log 𝔪 := by
    have h1 : ∑ i ∈ Finset.range N, L₀ ≤
        ∑ i ∈ Finset.range N, (gridTime g (k (i + 1)) - gridTime g (k i)) :=
      Finset.sum_le_sum fun i hi => (hlen i (Finset.mem_range.1 hi)).1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun i => gridTime g (k i))] at h1
    linarith [stb_time_nonneg g (k 0)]
  have hNle : (N : ℝ) ≤ 60 * Real.log 𝔪 / L₀ := (le_div_iff₀ hL₀0).2 hNL
  have ha04 : 0 ≤ 𝔪 ^ (-(0.4 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  -- the potential at the joins
  have hZ : ∀ i, i ≤ J + 1 → ∀ x, |gridX g (1 / 𝔪) (k i) ω x| ≤ 1 := by
    intro i hi x
    have h1 : ∀ i, i ≤ J + 1 → |gridX g (1 / 𝔪) (k i) ω x| ≤ (1 + i) * 𝔪 ^ (-(0.4 : ℝ)) := by
      intro i
      induction i with
      | zero =>
        intro _
        simpa using hStart.2 x
      | succ i ih =>
        intro hi
        have h2 := (hT i (by omega)).1 x
        have h3 := abs_sub_abs_le_abs_sub (gridX g (1 / 𝔪) (k (i + 1)) ω x)
          (gridX g (1 / 𝔪) (k i) ω x)
        have h4 := ih (by omega)
        push_cast
        linear_combination h2 + h3 + h4
    have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show i ≤ N by omega)
    refine (h1 i hi).trans (le_trans (mul_le_mul_of_nonneg_right ?_ ha04) hbig.hZ)
    linarith
  -- the states at the joins up to `J`
  have hold : ∀ i < J + 1, ∀ x, ‖(Pre ω i).ν x - m / (m.im : ℂ)‖ ≤ U.delta t8 𝔟 m.im :=
    fun i hi => (hpre i hi).1.1
  have hQ : ∀ i ≤ J, ∃ ν : Site l → ℂ,
      Pre ω i = baseData (stageBaseE m.im ℰ ω i) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k i) ω, gridTime g (k i)) ν ∧ RootState (Pre ω i) ∧
      (∀ x, 1 / 2 ≤ (Pre ω i).y x ∧ (Pre ω i).y x ≤ 2) ∧ ∀ x, ‖ν x‖ ≤ 𝔪 := by
    intro i hi
    set ν := (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω i).getD 0 with hνd
    have hPre : Pre ω i = baseData (stageBaseE m.im ℰ ω i) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k i) ω, gridTime g (k i)) ν := rfl
    have hΔi := hold i (by omega)
    have hyi : ∀ x, |(Pre ω i).y x - 1| ≤ 1 / 4 := fun x =>
      (rowNode_y hY hΔi x).trans hΔ
    have hsome : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω i).isSome := by
      cases hr : stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω i with
      | some μ => rfl
      | none =>
        exfalso
        have h0 : (Pre ω i).y (0, 0) = 0 := by
          rw [hPre, hνd, hr]
          simp [RespData.y, baseData]
        have h := hyi (0, 0)
        rw [h0] at h
        norm_num at h
    have hroot : RootState (Pre ω i) := by
      have hc : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hsym' j ω
      have h1 := (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪0 hY h𝔟1 ω).1 i (by
        rw [stagePreRoot_eq_E, hc]
        exact hsome)
      rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hsym' ω i] at h1
    refine ⟨ν, hPre, hroot, fun x => ?_, fun x => ?_⟩
    · have h := abs_le.1 (hyi x)
      constructor <;> linarith [h.1, h.2]
    · have h1 : (Pre ω i).ν x = ν x / (m.im : ℂ) := by
        rw [hPre]
        rfl
      have h2 := (norm_le_norm_add_norm_sub' ((Pre ω i).ν x) (m / (m.im : ℂ))).trans
        (add_le_add le_rfl ((hΔi x).trans hΔ))
      rw [h1, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY,
        add_mul, div_mul_cancel₀ _ hY.ne'] at h2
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
  have hsp : dExp * Real.log 𝔟 ≤ gridTime g p := by
    rw [← hs0]
    exact stb_time_mono g hp0
  have hsp0 : 0 ≤ gridTime g p := stb_time_nonneg g p
  have hs1 : gridTime g (k (J + 1)) ≤ 60 * Real.log 𝔪 := by
    rw [← hsw]
    exact stb_time_mono g hkJN
  have hpp : gridTime g p ≤ gridTime g (k (J + 1)) := stb_time_mono g hn2.le
  have htstep := passDiagPath_time_step g p
  rw [hn3] at htstep
  have hbundle := hprov p hp0 hn2
  have hstop := bj_stop E 𝔪 𝔟 ρ m g ℰ k ω hp0 hY t2 t4 t6 t8 DS _ _ A B _ (max 1 t2.Cpass) hΔ
    (le_max_right _ _) _ Mo _ _ hbundle
  have hdraw : ∀ y, |drawAt ω p y| ≤ g.stepVarN (1 / 𝔪) p ^ (-(1 / 12 : ℝ)) :=
    (hT J hJj).2
  obtain ⟨ν, ν', hν, hbs, -⟩ := hstep𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre
    n Ωs g E t2.CP t8.C (U.delta t8 𝔟 m.im) (max Ag₀ 200) ℰ k hk hsym' hΔ (le_max_left _ _) hmesh
    ω J p hn1 hn2 hn4 hsp0 (hpp.trans hs1) (by rw [hn3]; exact hs1) hstop hdraw
  obtain ⟨ν₀, hν₀, hpt, hDn⟩ := hnode𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ
    t2.CP t8.C (U.delta t8 𝔟 m.im) (max 1 t2.Cpass) ℰ k hk hsym' haρ hΔ (le_max_left _ _) ω J p hn1
    hn2 hsp0 (hpp.trans hs1) hstop
  obtain rfl : ν = ν₀ := Option.some.inj (hν.symm.trans hν₀)
  have hPre : Pre ω (J + 1) = baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (p + 1) ω, gridTime g (p + 1)) ν' :=
    (passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω hn1 hn2 hν hbs).2 hn3
  have hroot' : IsPositiveRoot
        (respHam' (stageBaseE m.im ℰ ω (J + 1)) (gridX g (1 / 𝔪) (p + 1) ω)) E
        (remVar (1 / 𝔪) (gridTime g (p + 1))) ν' ∧ ∀ x, ‖ν' x - ν x‖ ≤ ρ := by
    unfold baseStep at hbs
    split_ifs at hbs with h
    obtain rfl := Option.some.inj hbs
    exact h.exists.choose_spec
  rw [hn3] at hPre hroot'
  obtain ⟨hord, -, -, -, -⟩ := hbundle
  change Ordinary (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω p) d₀ c₀' (gridTime g p) m 𝔟 (Real.log 𝔪)
    (A (gridTime g p)) (B (gridTime g p)) t2.CP t8.C (U.delta t8 𝔟 m.im) at hord
  rw [hDn] at hord
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  set p0 : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) p ω, gridTime g p) with hp0d
  set p1 : (Site l → ℝ) × ℝ :=
    (gridX g (1 / 𝔪) (k (J + 1)) ω, gridTime g (k (J + 1))) with hp1d
  have hyν : ∀ x, |(ν x).im / m.im - 1| ≤ 1 / 4 := fun x => by
    have h := (rowNode_y hY hord.1 x).trans hΔ
    have e : (baseData H0 E (1 / 𝔪) m.im p0 ν).y x = (ν x).im / m.im := by
      change (ν x / (m.im : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    rwa [e] at h
  have hνn : ∀ x, ‖ν x‖ ≤ ‖m‖ + m.im / 4 := fun x => by
    have h2 := (norm_le_norm_add_norm_sub' ((baseData H0 E (1 / 𝔪) m.im p0 ν).ν x)
      (m / (m.im : ℂ))).trans (add_le_add le_rfl ((hord.1 x).trans hΔ))
    change ‖ν x / (m.im : ℂ)‖ ≤ _ at h2
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY,
      add_mul, div_mul_cancel₀ _ hY.ne'] at h2
    linarith
  have hre' : ∀ x, |(ν x).re| ≤ 𝔪 := fun x =>
    (Complex.abs_re_le_norm _).trans ((hνn x).trans (by linarith))
  have hZstep : ∀ x, |p1.1 x - p0.1 x| ≤ g.mesh ^ (5 / 12 : ℝ) := fun x => by
    have hv0 : 0 < g.stepVarN (1 / 𝔪) p := stb_stepVar_pos g (one_div_pos.2 h𝔪0) hn4
    have e := congrFun (gridX_succ_sub g (1 / 𝔪) p hn4 ω) x
    simp only [Pi.sub_apply] at e
    rw [hn3] at e
    have e' : |gridX g (1 / 𝔪) (k (J + 1)) ω x - gridX g (1 / 𝔪) p ω x| =
        Real.sqrt (g.stepVarN (1 / 𝔪) p) * |drawAt ω p x| := by
      rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    change |gridX g (1 / 𝔪) (k (J + 1)) ω x - gridX g (1 / 𝔪) p ω x| ≤ _
    rw [e']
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
  obtain ⟨hnear, hy'⟩ := BorelJoinStep_near hpt.realSym p0 p1 ν ν' hpt.root hroot'.1 hc₀ hYlo
    (show m.im ≤ 𝔪 by linarith) hY3 h64 hbig.hc hbig.hc3 hl32 hroot'.2 hρ38 hyν hre' hsp0 hpp
    hs1 htstep.2 hmeshL hZstep hμZ
  have hPre' : Pre ω (J + 1) = baseData H0 E (1 / 𝔪) m.im p1 ν' := hPre
  have hν' : ∀ x, ‖ν' x‖ ≤ ‖m‖ + m.im / 4 + 1 := fun x => by
    have h1 := norm_le_norm_add_norm_sub' (ν' x) (ν x)
    have h2 : ρ ≤ 1 := by
      have h3 : (1 : ℝ) ≤ L ^ 38 := one_le_pow₀ hL1
      have h4 : 0 ≤ ρ := Real.rpow_nonneg (sq_nonneg _) _
      exact (le_mul_of_one_le_right h4 h3).trans hρ38
    linarith [hroot'.2 x, hνn x]
  -- the incoming matrices are bounded
  have hQall : ∀ i ≤ J + 1, ∃ μ : Site l → ℂ,
      Pre ω i = baseData (stageBaseE m.im ℰ ω i) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k i) ω, gridTime g (k i)) μ ∧ RootState (Pre ω i) ∧
      (∀ x, 1 / 2 ≤ (Pre ω i).y x ∧ (Pre ω i).y x ≤ 2) ∧ ∀ x, ‖μ x‖ ≤ 𝔪 := by
    intro i hi
    rcases Nat.lt_or_ge i (J + 1) with h | h
    · exact hQ i (by omega)
    obtain rfl : i = J + 1 := by omega
    refine ⟨ν', hPre', ?_, ?_, fun x => (hν' x).trans (by linarith)⟩
    · rw [hPre']
      exact hnear.root'
    · intro x
      rw [hPre']
      exact hy' x
  have hGall : ∀ i ≤ J + 1, IsUnit (Pre ω i).G.det ∧ OpNormLe (Pre ω i).G⁻¹ (𝔟 ^ dExp) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      obtain ⟨μ, hPi, hRi, -, hμn⟩ := hQall i hi
      set S : Matrix (Site l) (Site l) ℂ :=
        (∑ i' ∈ Finset.range i, ℰ i' ω).map Complex.ofReal with hSd
      have hbase : stageBaseE m.im ℰ ω i = hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S := rfl
      -- each installed correction before the join is small
      have hℰn : ∀ i' < i, OpNormLe ((ℰ i' ω).map Complex.ofReal)
          (6 * 𝔪 ^ (-(0.13 : ℝ))) := by
        intro i' hi'
        obtain ⟨-, -, -, hyy, -⟩ := hQall i' (by omega)
        have h1 := hℰ.2.1 i' ω (by omega) (fun x => by
          obtain ⟨e1, e2⟩ := hyy x
          exact ⟨by rw [inv_eq_one_div]; exact e1, e2⟩) (ih i' hi' (by omega)).2
        refine lateSteps_opNormLe_mono h1 ?_ ?_
        · have h2 : 0 ≤ (Pre ω i').β := by
            obtain ⟨μ', hPi', -, -, -⟩ := hQall i' (by omega)
            rw [hPi']
            exact mul_nonneg (sq_nonneg _)
              (mul_nonneg (one_div_nonneg.2 h𝔪0.le) (Real.exp_nonneg _))
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg h2 _)
        · obtain ⟨μ', hPi', -, -, -⟩ := hQall i' (by omega)
          have hβ : (Pre ω i').β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k i')) := by
            change (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω i').β = _
            rfl
          have hβ0 : 0 ≤ (Pre ω i').β := by
            rw [hβ]
            exact mul_nonneg (sq_nonneg _)
              (mul_nonneg (one_div_nonneg.2 h𝔪0.le) (Real.exp_nonneg _))
          have hβle : (Pre ω i').β ≤ 𝔪 ^ (-(1 / 2) : ℝ) := by
            have h3 : remVar (1 / 𝔪) (gridTime g (k i')) ≤ 1 / 𝔪 :=
              mul_le_of_le_one_right (one_div_nonneg.2 h𝔪0.le)
                (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g _)))
            have h4 := mul_le_mul hY2 h3
              (mul_nonneg (one_div_nonneg.2 h𝔪0.le) (Real.exp_nonneg _))
              (Real.rpow_nonneg h𝔪0.le _)
            rw [hβ]
            refine h4.trans_eq ?_
            rw [one_div 𝔪, ← Real.rpow_neg_one 𝔪, ← Real.rpow_add h𝔪0]
            norm_num
          have h5 : (Pre ω i').β ^ (0.265 : ℝ) ≤ 𝔪 ^ (-(0.13 : ℝ)) := by
            refine (Real.rpow_le_rpow hβ0 hβle (by norm_num)).trans ?_
            rw [← Real.rpow_mul h𝔪0.le]
            exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
          have h6 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
            rw [← Real.rpow_add h𝔟0]
            exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp, bcExp])
          have h7 : (2 : ℝ) ^ (1.735 : ℝ) ≤ 4 := by
            refine (Real.rpow_le_rpow_of_exponent_le one_le_two
              (show (1.735 : ℝ) ≤ ((2 : ℕ) : ℝ) by norm_num)).trans_eq ?_
            rw [Real.rpow_natCast]
            norm_num
          have h8 : 1.3 * (2 : ℝ) ^ (1.735 : ℝ) * (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) ≤
              6 * 1 := mul_le_mul (by linarith) h6 (mul_nonneg (Real.rpow_nonneg h𝔟0.le _)
              (Real.rpow_nonneg h𝔟0.le _)) (by norm_num)
          have h9 := mul_le_mul h8 h5 (Real.rpow_nonneg hβ0 _) (by norm_num)
          linear_combination h9
      have hS1 : OpNormLe S 1 := by
        have h6 : 0 ≤ 6 * 𝔪 ^ (-(0.13 : ℝ)) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _)
        have e : S = ∑ i' ∈ Finset.range i, (ℰ i' ω).map Complex.ofReal := by
          rw [hSd]
          ext a b
          simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
        have hiN : (i : ℝ) ≤ 60 * Real.log 𝔪 / L₀ :=
          le_trans (by exact_mod_cast (show i ≤ N by omega)) hNle
        rw [e]
        exact lateSteps_opNormLe_mono (bj_opSum _ i h6 hℰn) (mul_nonneg (Nat.cast_nonneg i) h6)
          ((mul_le_mul_of_nonneg_right hiN h6).trans hbig.hE)
      have hβν : ∀ x, remVar (1 / 𝔪) (gridTime g (k i)) * ‖μ x‖ ≤ 1 := fun x => by
        have h1 : remVar (1 / 𝔪) (gridTime g (k i)) ≤ 1 / 𝔪 :=
          mul_le_of_le_one_right (one_div_nonneg.2 h𝔪0.le)
            (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g _)))
        refine (mul_le_mul h1 (hμn x) (norm_nonneg _) (one_div_nonneg.2 h𝔪0.le)).trans_eq ?_
        exact one_div_mul_cancel h𝔪0.ne'
      have hRi' := hRi
      rw [hPi, hbase] at hRi'
      have hgoal : IsUnit (Pre ω i).G.det ∧ OpNormLe (Pre ω i).G⁻¹ (12 * max 1 m.im) := by
        rw [hPi, hbase]
        exact BorelJoinStep_incoming S E (1 / 𝔪) m.im hY _ μ (one_div_pos.2 h𝔪0) hRi' hS1
          (fun x => hZ i hi x) hE5 hβν
      refine ⟨hgoal.1, lateSteps_opNormLe_mono hgoal.2 (by positivity) ?_⟩
      have h1 : 12 * max 1 m.im ≤ 12 * (C₀ * (2 + Real.log 𝔪)) ∨ 12 * max 1 m.im ≤ 12 := by
        rcases le_or_gt 1 m.im with h | h
        · left
          rw [max_eq_right h]
          exact mul_le_mul_of_nonneg_left hYle (by norm_num)
        · right
          rw [max_eq_left h.le, mul_one]
      have h2 : 𝔪 ^ (dExp / Ab) ≤ 𝔟 ^ dExp := h𝔟pow dExp (by norm_num [dExp])
      rcases h1 with h1 | h1
      · exact h1.trans (hbig.hG.trans h2)
      · have h3 : (4 : ℝ) ^ (10000 / dExp) ≤ 𝔟 := by
          refine hbig.h𝔟.trans ?_
          have h4 := h𝔟pow 1 zero_le_one
          rwa [Real.rpow_one] at h4
        have h5 : (12 : ℝ) ≤ 𝔟 ^ dExp := by
          have h6 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3
            (show 0 ≤ dExp by norm_num [dExp])
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at h6
          have e : 10000 / dExp * dExp = ((10000 : ℕ) : ℝ) := by norm_num [dExp]
          rw [e, Real.rpow_natCast] at h6
          exact le_trans (le_trans (by norm_num : (12 : ℝ) ≤ 4 ^ 2)
            (pow_le_pow_right₀ (by norm_num) (by norm_num))) h6
        exact h1.trans h5
  -- the hypotheses of Proposition 9
  have hη : 1 / L ^ 2 ≤ (1 / 𝔪 * m.im) ^ 2 := by
    have h1 : 1 / L ≤ 1 / 𝔪 * m.im := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ hL0 h𝔪0, one_mul]
      have h2 : 𝔪 ^ 2 ≤ L := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
      have h3 : 1 ≤ m.im * 𝔪 := by
        have h4 := (div_le_iff₀ hc₀).1 hbig.hc
        have h5 := mul_le_mul_of_nonneg_right hYlo h𝔪0.le
        linarith [mul_comm c₀ 𝔪]
      have h6 := mul_le_mul_of_nonneg_left h3 h𝔪0.le
      have h7 := mul_le_mul_of_nonneg_left h2 hY.le
      nlinarith
    have h8 := pow_le_pow_left₀ (one_div_nonneg.2 hL0.le) h1 2
    rwa [div_pow, one_pow] at h8
  obtain ⟨hpsd, hanti, hgapM⟩ := BorelJoinPoinc_reference (l := l) h𝔪1 hcf hfree hsym hη hsp0 hpp
  change LoewnerLe 0 (refL d₀.Lap d₀.h (gridTime g p)) at hpsd
  change LoewnerLe (refL d₀.Lap d₀.h (gridTime g (k (J + 1))))
    (refL d₀.Lap d₀.h (gridTime g p)) at hanti
  have hd₀h : d₀.h = m.im ^ 3 / 𝔪 ^ 2 := by
    change m.im ^ 2 * remVar (1 / 𝔪) 0 / (1 / (1 / 𝔪 * m.im)) = _
    rw [remVar, neg_zero, Real.exp_zero]
    field_simp
  have hexp60 : Real.exp (60 * Real.log 𝔪) = 𝔪 ^ 60 := by
    rw [show (60 : ℝ) * Real.log 𝔪 = ((60 : ℕ) : ℝ) * Real.log 𝔪 by norm_num,
      Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have h𝔪62 : 𝔪 ^ 63 ≤ L ^ 2 := by
    have h1 := pow_le_pow_left₀ (pow_nonneg h𝔪0.le 32) hl32 2
    rw [← pow_mul] at h1
    exact (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans h1
  have hM : L ^ 2 / cf + 1 + d₀.h⁻¹ * (Real.exp (gridTime g p) - 1) ≤ L ^ 6 := by
    have h1 : L ^ 2 / cf ≤ L ^ 3 := by
      have h2 : 2 ≤ L * cf := by
        have h3 := (div_le_iff₀ hcf).1 hbig.hcf
        exact h3.trans (mul_le_mul_of_nonneg_right h𝔪L hcf.le)
      rw [div_le_iff₀ hcf, pow_succ L 2, mul_assoc]
      exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
    have h4 : d₀.h⁻¹ * (Real.exp (gridTime g p) - 1) ≤ L ^ 3 := by
      have h5 : Real.exp (gridTime g p) ≤ 𝔪 ^ 60 := by
        rw [← hexp60]
        exact Real.exp_le_exp.2 (hpp.trans hs1)
      have h6 : d₀.h⁻¹ ≤ 𝔪 ^ 2 / c₀ ^ 3 := by
        rw [hd₀h, inv_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hc₀ 3)
          (pow_le_pow_left₀ hc₀.le hYlo 3)
      have h7 : Real.exp (gridTime g p) - 1 ≤ 𝔪 ^ 60 := by linarith
      have h8 : 0 ≤ Real.exp (gridTime g p) - 1 := by
        linarith [Real.one_le_exp hsp0]
      refine (mul_le_mul h6 h7 h8 (div_nonneg (sq_nonneg _) (pow_nonneg hc₀.le _))).trans ?_
      have h9 : 2 ≤ 𝔪 * c₀ ^ 3 := (div_le_iff₀ (pow_pos hc₀ 3)).1 hbig.hc3
      have h10 : 𝔪 ^ 2 / c₀ ^ 3 * 𝔪 ^ 60 ≤ 𝔪 ^ 63 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hc₀ 3), ← pow_add]
        have h11 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 𝔪 * c₀ ^ 3 by linarith)
          (pow_nonneg h𝔪0.le 62)
        have e : 𝔪 ^ 62 * (𝔪 * c₀ ^ 3) = 𝔪 ^ 63 * c₀ ^ 3 := by
          rw [pow_succ 𝔪 62]
          ring
        rw [mul_one, e] at h11
        exact h11
      exact h10.trans (h𝔪62.trans (pow_le_pow_right₀ hL1 (by norm_num)))
    have h12 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have h13 : 3 * L ^ 3 ≤ L ^ 6 := by
      have h14 : (3 : ℝ) ≤ L ^ 3 := (show (3 : ℝ) ≤ L by linarith).trans
        (le_self_pow₀ hL1 (by norm_num))
      rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_right h14 (pow_nonneg hL0.le _)
    linarith
  have hgap := hgapM (L ^ 6) hM
  change ∀ f : Site l → ℝ, (L ^ 6)⁻¹ * ∑ x, (f x - (∑ y, f y) / L ^ 2) ^ 2 ≤
    f ⬝ᵥ (refL d₀.Lap d₀.h (gridTime g p) *ᵥ f) at hgap
  have hg : 12 * (12 * (L ^ 36)⁻¹) * L ^ 2 ≤ (L ^ 6)⁻¹ := by
    have h1 : 144 ≤ L ^ 28 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hL64 28
      exact le_trans (by norm_num) h2
    have e : 12 * (12 * (L ^ 36)⁻¹) * L ^ 2 = 144 * (L ^ 34)⁻¹ := by
      rw [show (36 : ℕ) = 34 + 2 by norm_num, pow_add, mul_inv]
      field_simp
      ring
    have e' : (L ^ 6)⁻¹ = L ^ 28 * (L ^ 34)⁻¹ := by
      rw [show (34 : ℕ) = 28 + 6 by norm_num, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 28 hL0.ne'), one_mul]
    rw [e, e']
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (pow_nonneg hL0.le _))
  -- the caps
  have hsp' : s₀ ≤ gridTime g p := hsp
  have hsk : s₀ ≤ gridTime g (k (J + 1)) := hsp'.trans hpp
  obtain ⟨hAB1, hAB2, -⟩ := hAB
  obtain ⟨-, hA1, hB1⟩ := hAB1 _ _ hsp' hpp
  obtain ⟨hAl, hBlo, hBhi, -⟩ := hAB2 _ hsk
  have hAl0 := (hAB2 _ hsp').1
  have hstepd : gridTime g (k (J + 1)) - gridTime g p ≤ 1 := htstep.2.trans hmesh1
  have hexp2 : ∀ a : ℝ, a ≤ 1 / 4 → Real.exp a ≤ 2 := fun a ha => by
    have h1 : Real.exp a ≤ Real.exp (Real.log 2) :=
      Real.exp_le_exp.2 (ha.trans (by linarith [Real.log_two_gt_d9]))
    rwa [Real.exp_log two_pos] at h1
  set A' := A (gridTime g (k (J + 1))) with hA'd
  set B' := B (gridTime g (k (J + 1))) with hB'd
  have h𝔟a : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟1.le (by norm_num [aExp])
  have hA'1 : 1 ≤ A' := h𝔟a.trans hAl
  have hA'0 : 0 ≤ A' := zero_le_one.trans hA'1
  have hAs : A (gridTime g p) ≤ 2 * A' := by
    refine hA1.trans (mul_le_mul_of_nonneg_right (hexp2 _ ?_) hA'0)
    linarith
  have hμB : (𝔪 ^ 63)⁻¹ ≤ B' := by
    refine le_trans ?_ hBlo
    have h1 : (𝔪 ^ 63)⁻¹ ≤ 𝔟 ^ (-bjExp) := by
      have h2 : 𝔟 ^ bjExp ≤ 𝔪 ^ 63 := by
        have h3 : 𝔟 ^ bjExp ≤ 𝔟 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp])
        rw [Real.rpow_one] at h3
        refine h3.trans (h𝔟2.trans ?_)
        have h4 : 2 * 𝔪 ≤ 𝔪 ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by linarith) h𝔪0.le
        exact h4.trans (pow_le_pow_right₀ h𝔪1 (by norm_num))
      rw [Real.rpow_neg h𝔟0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h𝔟0 _) h2
    exact h1.trans (le_mul_of_one_le_right (Real.rpow_nonneg h𝔟0.le _) (one_le_pow₀ hA'1))
  have hB'0 : 0 ≤ B' := le_trans (inv_nonneg.2 (pow_nonneg h𝔪0.le _)) hμB
  have hBs : B (gridTime g p) ≤ 2 * B' := by
    refine hB1.trans (mul_le_mul_of_nonneg_right (hexp2 _ ?_) hB'0)
    linarith
  have hBA : B' ≤ A' ^ 4 := by
    refine hBhi.trans (mul_le_of_le_one_left (pow_nonneg hA'0 _) ?_)
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟0 _)]
    refine hbig.hBs.trans ?_
    exact h𝔟pow (dExp / 20) (by norm_num [dExp])
  -- the state at the join
  obtain ⟨hGu, hGn⟩ := hGall (J + 1) le_rfl
  have hd'm : (Pre ω (J + 1)).m = 𝔪 / m.im := by
    rw [hPre']
    change 1 / (1 / 𝔪 * m.im) = _
    field_simp
  have hmY : 𝔪 / (Pre ω (J + 1)).m = m.im := by
    rw [hd'm, div_div_cancel₀ h𝔪0.ne']
  have hd'h : (Pre ω (J + 1)).h =
      m.im ^ 3 * Real.exp (-gridTime g (k (J + 1))) / 𝔪 ^ 2 := by
    rw [hPre']
    change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k (J + 1))) / (1 / (1 / 𝔪 * m.im)) = _
    rw [remVar]
    field_simp
  have hd'β : (Pre ω (J + 1)).β = m.im ^ 2 * Real.exp (-gridTime g (k (J + 1))) / 𝔪 := by
    rw [hPre']
    change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k (J + 1))) = _
    rw [remVar]
    ring
  have hexpk : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-gridTime g (k (J + 1))) := by
    rw [← hexp60, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have hsqrt : 1 / Real.sqrt (Pre ω (J + 1)).h ≤ 𝔪 ^ (31 + dExp) := by
    have h1 : c₀ ^ 3 * (𝔪 ^ 62)⁻¹ ≤ (Pre ω (J + 1)).h := by
      rw [hd'h]
      have e : c₀ ^ 3 * (𝔪 ^ 62)⁻¹ = c₀ ^ 3 * (𝔪 ^ 60)⁻¹ / 𝔪 ^ 2 := by
        rw [show (62 : ℕ) = 60 + 2 by norm_num, pow_add, mul_inv]
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hc₀.le hYlo 3) hexpk
        (inv_nonneg.2 (pow_nonneg h𝔪0.le _)) (pow_nonneg hY.le _)) (sq_nonneg _)
    have h2 : 0 < c₀ ^ 3 * (𝔪 ^ 62)⁻¹ :=
      mul_pos (pow_pos hc₀ 3) (inv_pos.2 (pow_pos h𝔪0 _))
    have h3 : (𝔪 ^ (31 + dExp))⁻¹ ≤ Real.sqrt (c₀ ^ 3 * (𝔪 ^ 62)⁻¹) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h4 : (𝔪 ^ (31 + dExp)) ^ 2 = 𝔪 ^ 62 * (𝔪 ^ dExp) ^ 2 := by
        rw [Real.rpow_add h𝔪0, mul_pow]
        congr 1
        rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      have h5 : (c₀ ^ 3)⁻¹ ≤ (𝔪 ^ dExp) ^ 2 := by
        have h6 : 1 ≤ 𝔪 ^ dExp := Real.one_le_rpow h𝔪1 (by norm_num [dExp])
        exact hbig.hh.trans (le_self_pow₀ h6 two_ne_zero)
      rw [inv_pow, h4, mul_inv, mul_comm (c₀ ^ 3)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_nonneg h𝔪0.le _))
      have h7 := inv_anti₀ (inv_pos.2 (pow_pos hc₀ 3)) h5
      rwa [inv_inv] at h7
    have h8 := h3.trans (Real.sqrt_le_sqrt h1)
    have h9 := inv_anti₀ (inv_pos.2 (Real.rpow_pos_of_pos h𝔪0 _)) h8
    rwa [inv_inv, inv_eq_one_div] at h9
  have hβinv : 1 / (Pre ω (J + 1)).β ≤ 𝔪 ^ (61 + dExp) := by
    have h1 : c₀ ^ 2 * (𝔪 ^ 61)⁻¹ ≤ (Pre ω (J + 1)).β := by
      rw [hd'β]
      have e : c₀ ^ 2 * (𝔪 ^ 61)⁻¹ = c₀ ^ 2 * (𝔪 ^ 60)⁻¹ / 𝔪 := by
        rw [show (61 : ℕ) = 60 + 1 by norm_num, pow_add, mul_inv, pow_one]
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hc₀.le hYlo 2) hexpk
        (inv_nonneg.2 (pow_nonneg h𝔪0.le _)) (pow_nonneg hY.le _)) h𝔪0.le
    have h2 : 0 < c₀ ^ 2 * (𝔪 ^ 61)⁻¹ :=
      mul_pos (pow_pos hc₀ 2) (inv_pos.2 (pow_pos h𝔪0 _))
    have h3 := one_div_le_one_div_of_le h2 h1
    refine h3.trans ?_
    have e : 1 / (c₀ ^ 2 * (𝔪 ^ 61)⁻¹) = 𝔪 ^ 61 * (c₀ ^ 2)⁻¹ := by
      rw [one_div, mul_inv, inv_inv, mul_comm]
    rw [e, Real.rpow_add h𝔪0, show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hbig.hβ (pow_nonneg h𝔪0.le _)
  have hSpd : SpatialFirst (Pre ω (J + 1)) distFam t6.aEnd t6.bS
      (capLen 𝔟 s₀ (gridTime g (k (J + 1)))) t8.C := by
    refine ⟨hSp.1, fun w hw F hF => hSp.2 w hw F (hFam.2.1 hF)⟩
  have hνd' : ∀ x, ‖(Pre ω (J + 1)).ν x‖ ≤ t8.C := fun x => by
    have e : (Pre ω (J + 1)).ν x = ν' x / (m.im : ℂ) := by
      rw [hPre']
      rfl
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    have h1 : ‖m‖ ≤ C₀ + m.im := by
      have h := Complex.norm_le_abs_re_add_abs_im m
      rw [abs_of_pos hY] at h
      linarith
    have h2 : C₀ ≤ C₀ / c₀ * m.im := by
      have h3 := mul_le_mul_of_nonneg_left hYlo (div_nonneg hC₀.le hc₀.le)
      rwa [div_mul_cancel₀ _ hc₀.ne'] at h3
    have h4 : (1 : ℝ) ≤ 1 / c₀ * m.im := by
      have h3 := mul_le_mul_of_nonneg_left hYlo (one_div_nonneg.2 hc₀.le)
      rwa [one_div_mul_cancel hc₀.ne'] at h3
    have h5 : (C₀ / c₀ + 1 / c₀ + 2) * m.im ≤ t8.C * m.im :=
      mul_le_mul_of_nonneg_right hCν hY.le
    have e1 : (C₀ / c₀ + 1 / c₀ + 2) * m.im =
        C₀ / c₀ * m.im + 1 / c₀ * m.im + 2 * m.im := by ring
    linarith [hν' x]
  have hJump : JumpHyp (Pre ω (J + 1)) d₀ d₀.h (gridTime g (k (J + 1))) 𝔪 𝔟 A' B' t8.C t6.aEnd
      t6.bS (capLen 𝔟 s₀ (gridTime g (k (J + 1)))) := by
    refine BorelJoinStep_jump (δ := 12 * (L ^ 36)⁻¹) (μ := (𝔪 ^ 63)⁻¹) (s := gridTime g p)
      (Λ := Real.log 𝔪) (As := A (gridTime g p)) (Bs := B (gridTime g p)) (CP := t2.CP)
      (C₈ := t8.C) (Δ := U.delta t8 𝔟 m.im) (g := (L ^ 6)⁻¹) (m := m)
      (d := baseData H0 E (1 / 𝔪) m.im p0 ν) (by rw [hPre']; exact hnear) hord hΔ
      (hbig.h𝔟.trans (by
        have h := h𝔟pow 1 zero_le_one
        rwa [Real.rpow_one] at h)) hCP0.le hA'1 (le_trans (zero_le_one.trans h𝔟a) hAl0) hAs hBs
      hμB hBA hpsd hanti hgap hg (by rw [hPre']; exact hy') hνd' hGu hGn ?_ ?_ hsqrt hβinv hl32
      hC17 hCP' hSpd
    · rw [hmY]
      have h1 : t8.C⁻¹ ≤ c₀ := by
        have h2 : 1 / c₀ ≤ t8.C := by
          have := mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hC₀.le
          linarith
        have h3 := inv_anti₀ (one_div_pos.2 hc₀) h2
        rwa [one_div, inv_inv] at h3
      exact h1.trans hYlo
    · rw [hmY]
      have h1 : C₀ * (2 + Real.log 𝔪) ≤ (3 * C₀) * Real.log 𝔪 := by
        have h2 := mul_le_mul_of_nonneg_left hlog1 (mul_nonneg zero_le_two hC₀.le)
        linear_combination h2
      have h3 : 3 * C₀ ≤ t8.C := by
        have := one_div_nonneg.2 hc₀.le
        linarith
      exact hYle.trans (h1.trans (mul_le_mul_of_nonneg_right h3 hlog0))
  refine ⟨hJump, hLP B₀ L₀ (max Ag₀ 200) 𝔪 𝔟 l E m n g N k h5 hfr _ _ (hsk) ?_ hJump.2.2.1⟩
  have h := BorelJoinPoinc_baseData_h (l := l) H0 E E (1 / 𝔪) m.im p1 ν' (fun _ => m)
  rw [hPre']
  exact h

end Anderson2D.Stage
