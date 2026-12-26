module

public import AndersonEdge.Warm.CleanSmooth
public import AndersonEdge.Warm.CleanMeas
public import Anderson2D.Stage.RowCoeff

/-!
# The primitive and clean tests on `[s₀/2, s₀]` (§17.4)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### Large `u` -/

/-- `e^{−u^{1/5}} ≤ u^{−A}` for all large `u`. -/
private theorem cleanPrim_exp (A : ℝ) :
    ∀ᶠ u : ℝ in atTop, Real.exp (-(u ^ (1 / 5 : ℝ))) ≤ u ^ (-A) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).bound
    (show (0 : ℝ) < 1 / (|A| + 1) by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with u hu h1
  have hu0 : 0 < u := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at hu
  rw [Real.rpow_def_of_pos hu0 (-A)]
  refine Real.exp_le_exp.2 ?_
  have h2 : (|A| + 1) * Real.log u ≤ u ^ (1 / 5 : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_left hu (show 0 ≤ |A| + 1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h3
  have h4 : A * Real.log u ≤ (|A| + 1) * Real.log u :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (Real.log_nonneg h1)
  linarith

/-- `K log u ≤ u^{1/5}` for all large `u`. -/
private theorem cleanPrim_log (K : ℝ) :
    ∀ᶠ u : ℝ in atTop, K * Real.log u ≤ u ^ (1 / 5 : ℝ) := by
  filter_upwards [cleanPrim_exp K, eventually_gt_atTop (0 : ℝ)] with u hu h0
  rw [Real.rpow_def_of_pos h0 (-K)] at hu
  have := Real.exp_le_exp.1 hu
  linarith

/-- The large-`u` facts of the clean stage (§17.3): `𝔟 ≥ 1`, `0 ≤ s₀ ≤ log u`, `e^{−s₀/2}` is
small, and the stop bound `𝔟^{.0032}e^{7s₀}C/u` is at most `u^{−9/10}`. -/
private theorem cleanPrim_frame (c C Ab B₀ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
      8 ^ 10 ≤ u ∧ 1 ≤ 𝔟 ∧ 0 ≤ dExp * Real.log 𝔟 ∧ dExp * Real.log 𝔟 ≤ Real.log u ∧
        Real.exp (-(dExp * Real.log 𝔟 / 2)) ≤ min 1 c / 8 ∧
        𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) * (C / u) ≤
          u ^ (-(9 / 10 : ℝ)) := by
  have hcc : 0 < min 1 c := lt_min one_pos hc
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  refine ⟨max (max (8 ^ 10) (max 1 C ^ 11))
    (Real.exp (Ab * (2 * Real.log (8 / min 1 c) / dExp))), fun u γ 𝔟 hu L _ E m h => ?_⟩
  have hu8 : 8 ^ 10 ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have huC : max 1 C ^ 11 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hue : Real.exp (Ab * (2 * Real.log (8 / min 1 c) / dExp)) ≤ u :=
    (le_max_right _ _).trans hu
  have hu1 : 1 < u := lt_of_lt_of_le (by norm_num) hu8
  have hu0 : 0 < u := by linarith
  have h𝔟0 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟u : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have hub : u ≤ 𝔟 ^ Ab := h.base.2.2.2.2.1
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra hcon
    have : 𝔟 ^ Ab ≤ 1 := Real.rpow_le_one h𝔟0.le (le_of_not_ge hcon) (by linarith)
    linarith
  have hlb : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hlu : Real.log u ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log hu0 hub
    rwa [Real.log_rpow h𝔟0] at this
  have hlu0 : 0 < Real.log u := Real.log_pos hu1
  have hlb2 : Real.log 𝔟 ≤ 2 * Real.log u := by
    have h1 := Real.log_le_log h𝔟0 h𝔟u
    rw [Real.log_mul two_ne_zero hu0.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log u :=
      Real.log_le_log two_pos (le_trans (by norm_num) hu8)
    linarith
  have hs1 : dExp * Real.log 𝔟 ≤ Real.log u := by
    have : dExp ≤ 1 / 2 := by unfold dExp; norm_num
    calc dExp * Real.log 𝔟 ≤ 1 / 2 * (2 * Real.log u) :=
          mul_le_mul this hlb2 hlb (by norm_num)
      _ = Real.log u := by ring
  have hexp : Real.exp (-(dExp * Real.log 𝔟 / 2)) ≤ min 1 c / 8 := by
    have h1 : Ab * (2 * Real.log (8 / min 1 c) / dExp) ≤ Real.log u := by
      have := Real.log_le_log (Real.exp_pos _) hue
      rwa [Real.log_exp] at this
    have h2 : 2 * Real.log (8 / min 1 c) / dExp ≤ Real.log 𝔟 :=
      le_of_mul_le_mul_left (h1.trans hlu) (by linarith)
    rw [div_le_iff₀ hdp] at h2
    have h3 : Real.log (8 / min 1 c) ≤ dExp * Real.log 𝔟 / 2 := by linarith
    have h4 := (Real.log_le_iff_le_exp (by positivity)).1 h3
    rw [Real.exp_neg]
    calc (Real.exp (dExp * Real.log 𝔟 / 2))⁻¹ ≤ (8 / min 1 c)⁻¹ :=
          inv_anti₀ (by positivity) h4
      _ = min 1 c / 8 := inv_div _ _
  have hpow : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) ≤ u ^ (0.008 : ℝ) := by
    have e : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) =
        𝔟 ^ (0.0032 + 7 * dExp) := by
      rw [Real.rpow_add h𝔟0, Real.rpow_def_of_pos h𝔟0 (7 * dExp)]
      congr 2
      ring
    rw [e]
    have h1 : 0.0032 + 7 * dExp ≤ 0.004 := by unfold dExp; norm_num
    have h2 : 𝔟 ≤ u ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have : (2 : ℝ) ≤ u := le_trans (by norm_num) hu8
      nlinarith
    calc 𝔟 ^ (0.0032 + 7 * dExp) ≤ 𝔟 ^ (0.004 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔟1 h1
      _ ≤ (u ^ (2 : ℝ)) ^ (0.004 : ℝ) := Real.rpow_le_rpow h𝔟0.le h2 (by norm_num)
      _ = u ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hu0.le]; norm_num
  have hCu : C ≤ u ^ (0.092 : ℝ) := by
    have h1 : (max 1 C ^ 11) ^ (0.092 : ℝ) ≤ u ^ (0.092 : ℝ) :=
      Real.rpow_le_rpow (by positivity) huC (by norm_num)
    have h2 : max 1 C ≤ (max 1 C ^ 11) ^ (0.092 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _))]
      exact Real.self_le_rpow_of_one_le (le_max_left _ _) (by norm_num)
    exact (le_max_right _ _).trans (h2.trans h1)
  refine ⟨hu8, h𝔟1, mul_nonneg hdp.le hlb, hs1, hexp, ?_⟩
  calc 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) * (C / u)
      ≤ u ^ (0.008 : ℝ) * (u ^ (0.092 : ℝ) / u) :=
        mul_le_mul hpow (div_le_div_of_nonneg_right hCu hu0.le) (div_nonneg hC.le hu0.le)
          (Real.rpow_nonneg hu0.le _)
    _ = u ^ (-(9 / 10 : ℝ)) := by
        rw [← Real.rpow_sub_one hu0.ne', ← Real.rpow_add hu0]
        norm_num

/-! ### The data through `β`, `G`, `ν` -/

/-- `𝒬` depends on the data only through `β`, `G` and `ν`. -/
private theorem cleanPrim_Qd {L : ℕ} [NeZero L] {d d' : RespData L} (hβ : d'.β = d.β)
    (hG : d'.G = d.G) (hν : d'.ν = d.ν) : d'.Qd = d.Qd := by
  ext a b
  simp only [RespData.Qd, RespData.y, of_apply, hβ, hG, hν]

/-- `ε = J₀/K` through `β`, `G` and `ν` alone. -/
private theorem cleanPrim_ratio {L : ℕ} [NeZero L] {d : RespData L} (hβ0 : 0 < d.β)
    (hm : 0 < d.m) (hy : ∀ a, 0 < d.y a) :
    d.J 0 / d.m = ⨆ a, ∑ b, ‖d.C a b‖ ^ 4 / (d.β ^ 3 * d.y a ^ 4 * d.y b ^ 2) := by
  have e : d.J 0 = d.m * ⨆ a, ∑ b, ‖d.C a b‖ ^ 4 / (d.β ^ 3 * d.y a ^ 4 * d.y b ^ 2) := by
    rw [Real.mul_iSup_of_nonneg hm.le, RespData.J]
    refine iSup_congr fun a => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hy a).ne'
    have := (hy b).ne'
    have := hβ0.ne'
    have := hm.ne'
    simp only [mul_zero, pow_zero, mul_one, RespData.D, RespData.mass, RespData.h]
    field_simp
  rw [e, mul_div_cancel_left₀ _ hm.ne']

/-- `ε = J₀/K` does not depend on the mass scale. -/
private theorem cleanPrim_ratio_eq {L : ℕ} [NeZero L] {d d' : RespData L} (hβ : d'.β = d.β)
    (hG : d'.G = d.G) (hν : d'.ν = d.ν) (hβ0 : 0 < d.β) (hm : 0 < d.m) (hm' : 0 < d'.m)
    (hy : ∀ a, 0 < d.y a) : d'.J 0 / d'.m = d.J 0 / d.m := by
  have hy' : ∀ a, d'.y a = d.y a := fun a => by simp only [RespData.y, hν]
  have hC : d'.C = d.C := by
    ext a b
    simp only [RespData.C, of_apply, hy', hβ, hG]
  rw [cleanPrim_ratio (hβ ▸ hβ0) hm' (fun a => by rw [hy']; exact hy a),
    cleanPrim_ratio hβ0 hm hy]
  simp only [hC, hβ, hy']

/-! ### The node conditions -/

/-- `7/8 ≤ y ≤ 9/8` under the node conditions of §17.3. -/
private theorem cleanPrim_y {L : ℕ} [NeZero L] {E u γ cg : ℝ} {m : ℂ} (hY : 0 < m.im)
    {p : (Site L → ℝ) × ℝ} {ν₀ : Site L → ℂ} (hmar : comparisonNode_margin E u γ cg m p ν₀)
    (a : Site L) :
    7 / 8 ≤ (clData E u γ m.im p ν₀).y a ∧ (clData E u γ m.im p ν₀).y a ≤ 9 / 8 := by
  have h1 : supNorm (fun x => (clData E u γ m.im p ν₀).ν x - m / (m.im : ℂ)) ≤ 1 / 8 :=
    hmar.2.1
  have h2 : ‖(clData E u γ m.im p ν₀).ν a - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
    (le_ciSup (Set.finite_range
      (fun x => ‖(clData E u γ m.im p ν₀).ν x - m / (m.im : ℂ)‖)).bddAbove a).trans h1
  have h3 := (Complex.abs_im_le_norm _).trans h2
  have h4 : ((clData E u γ m.im p ν₀).ν a - m / (m.im : ℂ)).im =
      (clData E u γ m.im p ν₀).y a - 1 := by
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
    simp only [RespData.y]
  rw [h4, abs_le] at h3
  constructor <;> linarith [h3.1, h3.2]

/-- The facts at a node `j` that is not stopped (§17.3): the node conditions hold,
`0 ≤ s_j ≤ s₀` and `0 ≤ ε = J₀/K ≤ u^{−9/10}`. -/
private theorem cleanPrim_node {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (hc : 0 < c) (hu : 0 < u)
    (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m)
    (hb : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) * (C / u) ≤
      u ^ (-(9 / 10 : ℝ)))
    (g : GridNodes n) (hg : g.time (Fin.last n) = dExp * Real.log 𝔟) {ρ : ℝ}
    {ω : GridSpace (Site L) n Ωs} {j : ℕ} (hN : EdgeNode E u γ 𝔟 c ρ m g ω j) :
    0 ≤ gridTime g j ∧ gridTime g j ≤ dExp * Real.log 𝔟 ∧
      comparisonNode_margin E u γ c m (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0) ∧
      0 ≤ (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m ∧
      (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m ≤ u ^ (-(9 / 10 : ℝ)) := by
  have h0 := tsEvent_time_nonneg g j
  have h1 : gridTime g j ≤ dExp * Real.log 𝔟 := hg ▸ tsEvent_time_le g j
  have hmar := hN.1.2
  have hγ : 0 < γ := h.base.1
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hm : (edgeDk E u γ ρ m g ω j).m = u / m.im := by simp only [edgeDk, clData]
  have hm0 : 0 < (edgeDk E u γ ρ m g ω j).m := by rw [hm]; positivity
  have hβ0 : 0 ≤ (edgeDk E u γ ρ m g ω j).β := by
    have e : (edgeDk E u γ ρ m g ω j).β = m.im ^ 2 * remVar γ (gridTime g j) := by
      simp only [edgeDk, clData]
    rw [e]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  have hJ0 : 0 ≤ (edgeDk E u γ ρ m g ω j).J 0 := by
    refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_
    refine mul_nonneg (mul_nonneg ?_ (by simp)) (sq_nonneg _)
    exact mul_nonneg (div_nonneg hβ0 hm0.le) (sq_nonneg _)
  refine ⟨h0, h1, hmar, div_nonneg hJ0 hm0.le, ?_⟩
  have h2 : (edgeDk E u γ ρ m g ω j).J 0 ≤
      𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) :=
    hN.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
      (Real.rpow_nonneg h.base.2.2.1.le _))
  rw [hm, div_div_eq_mul_div, mul_div_assoc]
  refine le_trans ?_ hb
  exact mul_le_mul h2 (div_le_div_of_nonneg_right h.free.im_le hu.le)
    (div_nonneg hY.le hu.le) (hJ0.trans h2)

/-- `‖Q‖ ≤ 1/4` under the node conditions when `e^{−s} ≤ min(1, c)/8` (§17.4). -/
private theorem cleanPrim_Q {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) {p : (Site L → ℝ) × ℝ}
    {ν₀ : Site L → ℂ} (hs : 0 ≤ p.2) (hmar : comparisonNode_margin E u γ c m p ν₀)
    (he : Real.exp (-p.2) ≤ min 1 c / 8) :
    OpNormLe (analyticQ (clData E u γ m.im p ν₀).G (clData E u γ m.im p ν₀).β) (1 / 4) := by
  have hcc : 0 < min 1 c := lt_min one_pos hc
  have h1 : OpNormLe (analyticQ (clData E u γ m.im p ν₀).G (clData E u γ m.im p ν₀).β -
      refQ (analyticQ (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).G
        (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).β) p.2) (min 1 c / 8) := hmar.2.2.1
  have h2 := edgeRefQ_le hc h p.2 hs
  refine (lateSmoothSteps_opNormLe_iff (by norm_num)).2 ?_
  have h3 := (lateSmoothSteps_opNormLe_iff (by positivity)).1 h1
  have h4 := (lateSmoothSteps_opNormLe_iff (by positivity)).1 h2
  have h5 : Real.exp (-p.2) / min 1 c ≤ 1 / 8 := by
    rw [div_le_iff₀ hcc]
    linarith
  have h6 : min 1 c ≤ 1 := min_le_left _ _
  open scoped Matrix.Norms.L2Operator in
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h3 h4).trans (by linarith))

/-- A node that is not stopped and lies after `s₀/2` is good: the root continues and `‖Q‖ < 1`. -/
private theorem cleanPrim_good {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (hc : 0 < c)
    (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m)
    (he : Real.exp (-(dExp * Real.log 𝔟 / 2)) ≤ min 1 c / 8) (g : GridNodes n) {ρ : ℝ}
    {ω : GridSpace (Site L) n Ωs} {j : ℕ} (hN : EdgeNode E u γ 𝔟 c ρ m g ω j)
    (hs : dExp * Real.log 𝔟 / 2 ≤ gridTime g j) :
    (rootPath E γ ρ m g ω j).isSome = true ∧
      opNorm (analyticQ (edgeDk E u γ ρ m g ω j).G (edgeDk E u γ ρ m g ω j).β) < 1 := by
  refine ⟨hN.1.1, ?_⟩
  have h1 := cleanPrim_Q hc h (p := (gridX g γ j ω, gridTime g j)) (tsEvent_time_nonneg g j)
    hN.1.2 ((Real.exp_le_exp.2 (neg_le_neg hs)).trans he)
  have h2 : opNorm (analyticQ (edgeDk E u γ ρ m g ω j).G (edgeDk E u γ ρ m g ω j).β) ≤
      1 / 4 := csInf_le ⟨0, fun t ht => ht.1⟩ ⟨by norm_num, h1⟩
  linarith

/-! ### The coefficients before the stop -/

/-- The first-order coefficients of `X` cut to the nodes `j` that are not stopped and satisfy `T`
(§17.4): past-measurable, the derivative along the continuation step on these nodes, `0` at the
other ones. -/
private theorem cleanPrim_coef {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData L → Matrix (Site L) (Site L) ℂ) (T : ℕ → Prop)
    (h : ∀ j y, Measurable[gridPast j]
      (comparisonStep_linProc (Ωs := Ωs) E u γ cg ρ m g X j y)) :
    ∃ B : ℕ → Site L → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ,
      (∀ j y, Measurable[gridPast j] (B j y)) ∧
      (∀ j y ω, EdgeNode E u γ 𝔟 cg ρ m g ω j ∧ T j → B j y ω =
        comparisonStep_lin (comparisonNode_fn E u γ m.im ρ X ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y) ∧
      ∀ j y ω, ¬(EdgeNode E u γ 𝔟 cg ρ m g ω j ∧ T j) → B j y ω = 0 := by
  classical
  refine ⟨fun j y ω => if EdgeNode E u γ 𝔟 cg ρ m g ω j ∧ T j then
    comparisonStep_linProc E u γ cg ρ m g X j y ω else 0, fun j y => ?_, fun j y ω hG => ?_,
    fun j y ω hG => ite_eq_right hG⟩
  · exact Measurable.ite ((edgeNode_measurable E u γ 𝔟 cg ρ m g j).inter
      (MeasurableSet.const (T j))) (h j y) measurable_const
  · beta_reduce
    rw [ite_eq_left hG]
    unfold comparisonStep_linProc
    exact ite_eq_left hG.1.1

/-- The second-order coefficients of the entry `(a, b)` of `X` cut to the nodes `j` that are not
stopped and satisfy `T` (§17.4). -/
private theorem cleanPrim_coefQ {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData L → Matrix (Site L) (Site L) ℂ) (T : ℕ → Prop) (a b : Site L)
    (h : ∀ j, Measurable[gridPast j]
      (comparisonStep_quadProc (Ωs := Ωs) E u γ cg ρ m g X j a b)) :
    ∃ H : ℕ → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ,
      (∀ j, Measurable[gridPast j] (H j)) ∧
      (∀ j ω, EdgeNode E u γ 𝔟 cg ρ m g ω j ∧ T j →
        H j ω = comparisonStep_quadProc E u γ cg ρ m g X j a b ω ∧
        H j ω = comparisonStep_quad (comparisonNode_fn E u γ m.im ρ X
          ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) a b) ∧
      ∀ j ω, ¬(EdgeNode E u γ 𝔟 cg ρ m g ω j ∧ T j) → H j ω = 0 := by
  classical
  refine ⟨fun j ω => if EdgeNode E u γ 𝔟 cg ρ m g ω j ∧ T j then
    comparisonStep_quadProc E u γ cg ρ m g X j a b ω else 0, fun j => ?_,
    fun j ω hG => ⟨ite_eq_left hG, ?_⟩, fun j ω hG => ite_eq_right hG⟩
  · exact Measurable.ite ((edgeNode_measurable E u γ 𝔟 cg ρ m g j).inter
      (MeasurableSet.const (T j))) (h j) measurable_const
  · beta_reduce
    rw [ite_eq_left hG]
    unfold comparisonStep_quadProc
    exact ite_eq_left hG.1.1

/-! ### Derivatives along the continuation step -/

/-- At a node with the node conditions the tracked entries are differentiable in `Z`. -/
private theorem cleanPrim_diff (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    ∀ X ∈ comparisonNode_obs (l := L), ∀ a b : Site L, DifferentiableAt ℝ (fun Z =>
      comparisonNode_fn E u γ m.im (((L : ℝ) ^ 2) ^ (-aρ)) X ν₀ (Z, p.2) a b) p.1 := by
  obtain ⟨C₁, A₁, u₁, hC₁, -, h1⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  refine ⟨u₁, fun u γ 𝔟 hu L _ E m h p ν₀ hp0 hpT hmar X hX a b => ?_⟩
  have h2 := ((h1 u γ 𝔟 hu L E m h p ν₀ hp0 hpT hmar).2 X (Or.inl hX) a b).1
  have hr : 0 < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁) := by
    have hC0 : 0 < C₁ := by linarith
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have h3 := tsEvent_slice (p := p)
    (F := fun q => comparisonNode_fn E u γ m.im (((L : ℝ) ^ 2) ^ (-aρ)) X ν₀ q a b) h2
    (Z := p.1) (by rw [sub_self, norm_zero]; exact hr)
  exact h3.differentiableAt (by norm_num)

/-- The noise coefficient is `√β` times the first-order coefficient. -/
private theorem cleanPrim_noise {L : ℕ} [NeZero L] (γ : ℝ)
    (F : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ) (p : (Site L → ℝ) × ℝ)
    (y a b : Site L) :
    noiseM γ F p y a b = (Real.sqrt (remVar γ p.2) : ℂ) * comparisonStep_lin F p y a b := by
  simp only [noiseM, noiseCoef, comparisonStep_lin, of_apply]

/-- The first-order coefficients of a diagonal observable are diagonal. -/
private theorem cleanPrim_lin_diag {L : ℕ} [NeZero L] (E u γ Y ρ : ℝ)
    (f : RespData L → Site L → ℂ) (ν₀ : Site L → ℂ) (p : (Site L → ℝ) × ℝ)
    (y a b : Site L) (hab : a ≠ b) :
    comparisonStep_lin (comparisonNode_fn E u γ Y ρ (fun d => diagonal (f d)) ν₀) p y a b = 0 := by
  have e : (fun Z => comparisonNode_fn E u γ Y ρ (fun d => diagonal (f d)) ν₀ (Z, p.2) a b) =
      fun _ => 0 := funext fun Z => by
    simp only [comparisonNode_fn, diagonal_apply_ne _ hab]
  simp only [comparisonStep_lin, of_apply, e, fderiv_fun_const, Pi.zero_apply,
    _root_.zero_apply]

/-! ### Brackets -/

/-- The brackets of a diagonal coefficient `M_y[c]`, `|c| ≤ 2`, from
`∑_y |√β M_y(p, p)|² ≤ λ` and a step variance `v ≤ βΔ`. -/
private theorem cleanPrim_diag {L : ℕ} [NeZero L] {M : Site L → Matrix (Site L) (Site L) ℂ}
    (hM : ∀ y a b, a ≠ b → M y a b = 0) {c : Site L → ℂ} (hc : ∀ p, ‖c p‖ ≤ 2)
    {v β Δ lam : ℝ} (hv0 : 0 ≤ v) (hβ : 0 ≤ β) (hv : v ≤ β * Δ) (hΔ : 0 ≤ Δ)
    (hlam : ∀ p, ∑ y, ‖(Real.sqrt β : ℂ) * M y p p‖ ^ 2 ≤ lam) (w : Site L → ℂ) :
    v * ∑ y, ∑ p, ‖((M y * diagonal c) *ᵥ w) p‖ ^ 2 ≤ 4 * lam * Δ * ∑ p, ‖w p‖ ^ 2 ∧
      v * ∑ y, ∑ p, ‖((M y * diagonal c)ᴴ *ᵥ w) p‖ ^ 2 ≤ 4 * lam * Δ * ∑ p, ‖w p‖ ^ 2 := by
  have hA : ∀ y, M y * diagonal c = diagonal (fun p => M y p p * c p) := fun y => by
    ext a b
    rw [mul_diagonal, diagonal_apply]
    split_ifs with hab
    · rw [hab]
    · rw [hM y a b hab, zero_mul]
  have key : ∀ e : Site L → Site L → ℂ, (∀ y p, ‖e y p‖ = ‖M y p p * c p‖) →
      v * ∑ y, ∑ p, ‖e y p * w p‖ ^ 2 ≤ 4 * lam * Δ * ∑ p, ‖w p‖ ^ 2 := by
    intro e he
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h1 : v * ∑ y, ‖M y p p‖ ^ 2 ≤ Δ * lam := by
      have h2 : ∑ y, ‖(Real.sqrt β : ℂ) * M y p p‖ ^ 2 = β * ∑ y, ‖M y p p‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hβ]
      have h3 := hlam p
      rw [h2] at h3
      calc v * ∑ y, ‖M y p p‖ ^ 2 ≤ β * Δ * ∑ y, ‖M y p p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = Δ * (β * ∑ y, ‖M y p p‖ ^ 2) := by ring
        _ ≤ Δ * lam := mul_le_mul_of_nonneg_left h3 hΔ
    have h4 : ∑ y, ‖e y p * w p‖ ^ 2 ≤ 4 * ‖w p‖ ^ 2 * ∑ y, ‖M y p p‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul, he, norm_mul]
      have h5 : ‖c p‖ ^ 2 ≤ 4 := by nlinarith [hc p, norm_nonneg (c p)]
      calc (‖M y p p‖ * ‖c p‖ * ‖w p‖) ^ 2 = ‖c p‖ ^ 2 * (‖w p‖ ^ 2 * ‖M y p p‖ ^ 2) := by
            ring
        _ ≤ 4 * (‖w p‖ ^ 2 * ‖M y p p‖ ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = 4 * ‖w p‖ ^ 2 * ‖M y p p‖ ^ 2 := by ring
    calc v * ∑ y, ‖e y p * w p‖ ^ 2 ≤ v * (4 * ‖w p‖ ^ 2 * ∑ y, ‖M y p p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hv0
      _ = 4 * ‖w p‖ ^ 2 * (v * ∑ y, ‖M y p p‖ ^ 2) := by ring
      _ ≤ 4 * ‖w p‖ ^ 2 * (Δ * lam) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * lam * Δ * ‖w p‖ ^ 2 := by ring
  constructor
  · simp only [hA, mulVec_diagonal]
    exact key (fun y p => M y p p * c p) fun _ _ => rfl
  · simp only [hA, diagonal_conjTranspose, mulVec_diagonal]
    exact key (fun y p => star (M y p p * c p)) fun _ _ => norm_star _

/-- From `∑_y A_y² ≼ ΛΠ₀` for real symmetric `A_y` to the complex bracket. -/
private theorem cleanPrim_real {L : ℕ} [NeZero L] {A : Site L → Matrix (Site L) (Site L) ℝ}
    (hA : ∀ y, (A y)ᵀ = A y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : LoewnerLe (∑ y, A y * A y) (Λ • offConst)) (w : Site L → ℂ) :
    ∑ y, ∑ p, ‖((A y).map Complex.ofReal *ᵥ w) p‖ ^ 2 ≤ Λ * ∑ p, ‖w p‖ ^ 2 := by
  have hq : ∀ f : Site L → ℝ, ∑ y, ∑ p, ((A y *ᵥ f) p) ^ 2 ≤ Λ * ∑ p, f p ^ 2 := by
    intro f
    have h1 := h f
    have h2 : f ⬝ᵥ ((∑ y, A y * A y) *ᵥ f) = ∑ y, ∑ p, ((A y *ᵥ f) p) ^ 2 := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA y]
      simp only [dotProduct, sq]
    rw [h2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ((stb_off_form f).2.trans_eq ?_) hΛ)
    simp only [dotProduct, sq]
  have e : ∀ y p, ‖((A y).map Complex.ofReal *ᵥ w) p‖ ^ 2 =
      ((A y *ᵥ fun i => (w i).re) p) ^ 2 + ((A y *ᵥ fun i => (w i).im) p) ^ 2 := by
    intro y p
    have hre : (((A y).map Complex.ofReal *ᵥ w) p).re = (A y *ᵥ fun i => (w i).re) p := by
      simp only [mulVec, dotProduct, map_apply, Complex.re_sum, Complex.re_ofReal_mul]
    have him : (((A y).map Complex.ofReal *ᵥ w) p).im = (A y *ᵥ fun i => (w i).im) p := by
      simp only [mulVec, dotProduct, map_apply, Complex.im_sum, Complex.im_ofReal_mul]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  simp only [e, Finset.sum_add_distrib]
  refine (add_le_add (hq _) (hq _)).trans_eq ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `𝓛` of the data of §17.2 is symmetric at every state. -/
private theorem cleanPrim_lapT {L : ℕ} [NeZero L] (E u γ Y : ℝ) (q : (Site L → ℝ) × ℝ)
    (ν : Site L → ℂ) : (clData E u γ Y q ν).Lapᵀ = (clData E u γ Y q ν).Lap := by
  have hG : ∀ a b, (clData E u γ Y q ν).G b a = (clData E u γ Y q ν).G a b := fun a b => by
    simp only [clData, Matrix.smul_apply]
    congr 1
    by_cases h : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) ν).det
    · exact root_resolvent_symm (gen_herm q.1) (gen_real q.1) h a b
    · simp [Matrix.nonsing_inv_apply_not_isUnit _ h]
  have hC : ∀ a b, (clData E u γ Y q ν).C b a = (clData E u γ Y q ν).C a b := fun a b => by
    simp only [RespData.C, of_apply, hG a b]
    ring
  rw [RespData.Lap, transpose_sub, diagonal_transpose]
  congr 1
  ext a b
  simp only [transpose_apply, of_apply, RespData.T0, hC]

/-- The first-order coefficients of `𝒦 = 𝓛⁻¹` along the continuation step are real and
symmetric. -/
private theorem cleanPrim_K_lin {L : ℕ} [NeZero L] (E u γ Y ρ : ℝ) (ν₀ : Site L → ℂ)
    (p : (Site L → ℝ) × ℝ) (y : Site L) :
    let M := comparisonStep_lin (comparisonNode_fn E u γ Y ρ
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀) p y
    (M.map Complex.re).map Complex.ofReal = M ∧ (M.map Complex.re)ᵀ = M.map Complex.re := by
  intro M
  obtain ⟨K, hK⟩ : ∃ K : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℝ,
      K = fun q => offConstInv (clData E u γ Y q ((contStep E γ ρ q ν₀).getD 0)).Lap :=
    ⟨_, rfl⟩
  have hKT : ∀ q a b, K q b a = K q a b := fun q a b => by
    have h : (K q)ᵀ = K q := by
      simp only [hK, offConstInv]
      rw [transpose_sub, transpose_nonsing_inv, transpose_add, cleanPrim_lapT, stb_proj.2.1]
    exact congrFun (congrFun h a) b
  have hM : ∀ a b, M a b = ((fderiv ℝ (fun Z => K (Z, p.2) a b) p.1 (Pi.single y 1) : ℝ) : ℂ) :=
    fun a b => by
      rw [hK]
      exact stb_fderiv_ofReal (fun Z => offConstInv (clData E u γ Y (Z, p.2)
        ((contStep E γ ρ (Z, p.2) ν₀).getD 0)).Lap a b) p.1 (Pi.single y 1)
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.map_apply, hM, Complex.ofReal_re]
  · ext a b
    simp only [Matrix.map_apply, transpose_apply, hM, Complex.ofReal_re]
    rw [show (fun Z => K (Z, p.2) b a) = fun Z => K (Z, p.2) a b from funext fun Z => hKT _ a b]

/-- The bracket of `U^{−1/2} ∂𝒦 U^{−1/2}` from the inverse bracket of (17.7) [eq:W7]. -/
private theorem cleanPrim_invBr {L : ℕ} [NeZero L] (E u γ Y ρ : ℝ) (ν₀ : Site L → ℂ)
    (p : (Site L → ℝ) × ℝ) {W : Matrix (Site L) (Site L) ℝ} (hW : Wᵀ = W) {Λ v Δ : ℝ}
    (hΛ : 0 ≤ Λ) (hγ : 0 < γ) (hv : v ≤ remVar γ p.2 * Δ) (hΔ : 0 ≤ Δ)
    (h : LoewnerLe (∑ y, (W * (noiseM γ (comparisonNode_fn E u γ Y ρ
          (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀) p y).map Complex.re * W) *
        (W * (noiseM γ (comparisonNode_fn E u γ Y ρ
          (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀) p y).map Complex.re * W))
      (Λ • offConst)) (w : Site L → ℂ) :
    let B := fun y => W.map Complex.ofReal * comparisonStep_lin (comparisonNode_fn E u γ Y ρ
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀) p y * W.map Complex.ofReal
    v * ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2 ≤ Λ * Δ * ∑ q, ‖w q‖ ^ 2 ∧
      v * ∑ y, ∑ q, ‖((B y)ᴴ *ᵥ w) q‖ ^ 2 ≤ Λ * Δ * ∑ q, ‖w q‖ ^ 2 := by
  intro B
  obtain ⟨F, hF⟩ : ∃ F, F = comparisonNode_fn E u γ Y ρ
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Site L → Matrix (Site L) (Site L) ℝ,
      M = fun y => (comparisonStep_lin F p y).map Complex.re := ⟨_, rfl⟩
  have hMl : ∀ y, (M y).map Complex.ofReal = comparisonStep_lin F p y := fun y => by
    rw [hM, hF]
    exact (cleanPrim_K_lin E u γ Y ρ ν₀ p y).1
  have hMT : ∀ y, (M y)ᵀ = M y := fun y => by
    rw [hM, hF]
    exact (cleanPrim_K_lin E u γ Y ρ ν₀ p y).2
  obtain ⟨A, hA⟩ : ∃ A : Site L → Matrix (Site L) (Site L) ℝ, A = fun y => W * M y * W :=
    ⟨_, rfl⟩
  have hAT : ∀ y, (A y)ᵀ = A y := fun y => by
    simp only [hA, transpose_mul, hW, hMT, Matrix.mul_assoc]
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hN : ∀ y, W * (noiseM γ F p y).map Complex.re * W =
      Real.sqrt (remVar γ p.2) • A y := by
    intro y
    have e : (noiseM γ F p y).map Complex.re = Real.sqrt (remVar γ p.2) • M y := by
      ext a b
      simp only [Matrix.map_apply, cleanPrim_noise, Complex.re_ofReal_mul, hM,
        Matrix.smul_apply, smul_eq_mul]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, hA]
  have hsum : LoewnerLe (∑ y, A y * A y) ((Λ / remVar γ p.2) • offConst) := by
    intro f
    have h1 := h f
    rw [← hF] at h1
    have e : ∑ y, (W * (noiseM γ F p y).map Complex.re * W) *
        (W * (noiseM γ F p y).map Complex.re * W) = remVar γ p.2 • ∑ y, A y * A y := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hN y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hβ.le]
    rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h1
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_mul_eq_mul_div, le_div_iff₀ hβ,
      mul_comm (f ⬝ᵥ _)]
    exact h1
  have hB : ∀ y, B y = (A y).map Complex.ofReal := by
    intro y
    have e : (A y).map Complex.ofReal =
        W.map Complex.ofReal * (M y).map Complex.ofReal * W.map Complex.ofReal := by
      rw [hA]
      change (W * M y * W).map Complex.ofRealHom = _
      rw [Matrix.map_mul, Matrix.map_mul]
      rfl
    rw [e, hMl, hF]
  have hBH : ∀ y, (B y)ᴴ = B y := by
    intro y
    rw [hB]
    ext a b
    have e : A y b a = A y a b := congrFun (congrFun (hAT y) a) b
    rw [conjTranspose_apply, map_apply, map_apply, e]
    exact Complex.conj_ofReal _
  have h2 : v * ∑ y, ∑ q, ‖(B y *ᵥ w) q‖ ^ 2 ≤ Λ * Δ * ∑ q, ‖w q‖ ^ 2 := by
    simp only [hB]
    have h3 := cleanPrim_real hAT (div_nonneg hΛ hβ.le) hsum w
    have hw : 0 ≤ ∑ q, ‖w q‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc v * ∑ y, ∑ q, ‖((A y).map Complex.ofReal *ᵥ w) q‖ ^ 2
        ≤ (remVar γ p.2 * Δ) * (Λ / remVar γ p.2 * ∑ q, ‖w q‖ ^ 2) :=
          mul_le_mul hv h3 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg hβ.le hΔ)
      _ = Λ * Δ * ∑ q, ‖w q‖ ^ 2 := by
          have := hβ.ne'
          field_simp
  refine ⟨h2, ?_⟩
  simp only [hBH]
  exact h2

/-! ### `U_r^{−1/2}` -/

/-- The inverse square root of a positive matrix that kills exactly the constants. -/
private theorem cleanPrim_invRoot {L : ℕ} [NeZero L] {U : Matrix (Site L) (Site L) ℝ}
    (hU : Uᵀ = U) (hU0 : LoewnerLe 0 U) (hUP : U * constProj = 0)
    (hdet : IsUnit (U + constProj).det) :
    (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U)ᵀ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U ∧
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U =
        offConstInv U := by
  have hUH : U.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hU]
  have hsa : IsSelfAdjoint U := hUH
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ U) := fun f =>
    U.finite_real_spectrum.continuousOn f
  have hpsd : U.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hUH fun x => ?_
    have := hU0 x
    simpa using this
  have hspec : ∀ t ∈ spectrum ℝ U, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hpsd.nonneg ht
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => (Real.sqrt t)⁻¹ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => t⁻¹ := ⟨_, rfl⟩
  obtain ⟨hPP, hPT, -⟩ := stb_proj (l := L)
  rw [← hf]
  refine ⟨?_, ?_⟩
  · have h : IsSelfAdjoint (cfc f U) := cfc_predicate f U
    have h' : (cfc f U)ᴴ = cfc f U := h
    rwa [conjTranspose_eq_transpose_of_trivial] at h'
  have hWW : cfc f U * cfc f U = cfc g U := by
    rw [← cfc_mul f f U (hcont f) (hcont f)]
    refine cfc_congr fun t ht => ?_
    simp only [hf, hg]
    rw [← mul_inv, Real.mul_self_sqrt (hspec t ht)]
  rw [hWW]
  have hid : cfc (fun t : ℝ => t) U = U := cfc_id' ℝ U hsa
  have hE : cfc (fun t : ℝ => t * t⁻¹) U = U * cfc g U := by
    rw [hg, cfc_mul (fun t : ℝ => t) (fun t : ℝ => t⁻¹) U (hcont _) (hcont _), hid]
  have hUE : U * cfc (fun t : ℝ => t * t⁻¹) U = U := by
    have h1 : cfc (fun t : ℝ => t * (t * t⁻¹)) U =
        cfc (fun t : ℝ => t) U * cfc (fun t : ℝ => t * t⁻¹) U :=
      cfc_mul (fun t : ℝ => t) (fun t : ℝ => t * t⁻¹) U (hcont _) (hcont _)
    rw [hid] at h1
    have h2 : cfc (fun t : ℝ => t * (t * t⁻¹)) U = cfc (fun t : ℝ => t) U :=
      cfc_congr fun t _ => by
        by_cases h : t = 0
        · simp [h]
        · field_simp
    rw [← h1, h2, hid]
  have hG : cfc g U = cfc g U * cfc g U * U := by
    have h1 : cfc (fun t => g t * g t * t) U = cfc g U :=
      cfc_congr fun t _ => by
        simp only [hg]
        by_cases h : t = 0
        · simp [h]
        · field_simp
    have h2 : cfc (fun t => g t * g t * t) U =
        cfc (fun t => g t * g t) U * cfc (fun t : ℝ => t) U :=
      cfc_mul (fun t => g t * g t) (fun t : ℝ => t) U (hcont _) (hcont _)
    rw [h1, cfc_mul g g U (hcont g) (hcont g), hid] at h2
    exact h2
  have hPU : constProj * U = 0 := by
    have := congrArg Matrix.transpose hUP
    rwa [transpose_mul, hPT, hU, transpose_zero] at this
  have hGP : cfc g U * constProj = 0 := by
    rw [hG, Matrix.mul_assoc, hUP, Matrix.mul_zero]
  have hPE : constProj * cfc (fun t : ℝ => t * t⁻¹) U = 0 := by
    rw [hE, ← Matrix.mul_assoc, hPU, Matrix.zero_mul]
  have hU1 : IsUnit (U + constProj) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hEP : cfc (fun t : ℝ => t * t⁻¹) U + constProj = 1 := by
    have h0 : (U + constProj) * (1 - cfc (fun t : ℝ => t * t⁻¹) U - constProj) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
        hUE, hPE, hUP, hPP]
      abel
    have h1 := hU1.mul_right_eq_zero.1 h0
    rw [sub_sub, sub_eq_zero] at h1
    exact h1.symm
  have hinv : (cfc g U + constProj) * (U + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hGP, hPU, hPP, ← hEP, hE]
    have : cfc g U * U = U * cfc g U := by
      have h1 : cfc (fun t => g t * t) U = cfc g U * cfc (fun t : ℝ => t) U :=
        cfc_mul g (fun t : ℝ => t) U (hcont g) (hcont _)
      have h2 : cfc (fun t => t * g t) U = cfc (fun t : ℝ => t) U * cfc g U :=
        cfc_mul (fun t : ℝ => t) g U (hcont _) (hcont g)
      have h3 : cfc (fun t => g t * t) U = cfc (fun t => t * g t) U :=
        cfc_congr fun t _ => mul_comm _ _
      rw [hid] at h1 h2
      rw [← h1, h3, h2]
    rw [this]
    abel
  rw [offConstInv, Matrix.inv_eq_left_inv hinv]
  abel

/-- The reference `U_r`, `r ≥ 0`, is symmetric, positive, kills the constants and is invertible
off them (§17.3). -/
private theorem cleanPrim_refU {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (hu : 0 < u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m)
    (hN : 1 < Fintype.card (Site L)) {r : ℝ} (hr : 0 ≤ r) :
    let d0 := clData (l := L) E u γ m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    (refU d0.Lap c₀ r)ᵀ = refU d0.Lap c₀ r ∧ LoewnerLe 0 (refU d0.Lap c₀ r) ∧
      refU d0.Lap c₀ r * constProj = 0 ∧ IsUnit (refU d0.Lap c₀ r + constProj).det := by
  intro d0 c₀
  obtain ⟨hPP, hPT, hOP, -, -, hOT⟩ := stb_proj (l := L)
  have hγ : 0 < γ := h.base.1
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hc₀ : 0 < c₀ := by
    have hβ : 0 < d0.β := by
      have e : d0.β = m.im ^ 2 * remVar γ 0 := by simp only [d0, clData]
      rw [e]
      exact mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
    have hm : 0 < d0.m := by
      have e : d0.m = u / m.im := by simp only [d0, clData]
      rw [e]
      positivity
    exact div_pos hβ hm
  have hLT : d0.Lapᵀ = d0.Lap := cleanPrim_lapT E u γ m.im (0, 0) (fun _ => m)
  obtain ⟨U, hU⟩ : ∃ U, U = refU d0.Lap c₀ r := ⟨_, rfl⟩
  have hUT : Uᵀ = U := by
    rw [hU]
    simp only [refU, offConstInv]
    rw [transpose_add, transpose_sub, transpose_nonsing_inv, transpose_add, transpose_smul,
      hLT, hPT, hOT]
  have hmul : U * offConstInv U = offConst := by
    rw [hU]
    exact (edgeForm_ref hc hu h (s := r) (r := r) hr le_rfl).1
  have hU0 : LoewnerLe 0 U := by
    have h1 := (edgeForm_ref hc hu h (s := 0) (r := 1) le_rfl zero_le_one).2.2
    have h2 := (edgeForm_ref hc hu h (s := 0) (r := r) le_rfl hr).2.1
    intro f
    rw [zero_mulVec, dotProduct_zero, hU]
    refine le_trans ?_ (h2 f)
    have h3 := h1 f
    have h4 : ∀ t : ℝ, f ⬝ᵥ (refU d0.Lap c₀ t *ᵥ f) = f ⬝ᵥ (offConstInv d0.Lap *ᵥ f) +
        c₀⁻¹ * (Real.exp t - 1) * (f ⬝ᵥ (offConst *ᵥ f)) := fun t => by
      simp only [refU, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    change f ⬝ᵥ (refU d0.Lap c₀ 1 *ᵥ f) ≤
      f ⬝ᵥ (((2 * Real.exp (1 - 0)) • refU d0.Lap c₀ 0) *ᵥ f) at h3
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, h4, h4, sub_zero, Real.exp_zero, sub_self,
      mul_zero, zero_mul, add_zero] at h3
    rw [h4, Real.exp_zero, sub_self, mul_zero, zero_mul, add_zero]
    have h5 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h6 : 0 ≤ c₀⁻¹ * (Real.exp 1 - 1) * (f ⬝ᵥ (offConst *ᵥ f)) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hc₀.le) (by linarith)) (stb_off_form f).1
    by_contra h7
    have h8 : (2 * Real.exp 1 - 1) * (f ⬝ᵥ (offConstInv d0.Lap *ᵥ f)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (not_le.1 h7)
    linarith
  have hPne : (constProj : Matrix (Site L) (Site L) ℝ) ≠ 0 := by
    intro h0
    obtain ⟨a⟩ : Nonempty (Site L) := inferInstance
    have h1 := congrFun (congrFun h0 a) a
    simp only [constProj, of_apply, Matrix.zero_apply, inv_eq_zero, Nat.cast_eq_zero] at h1
    omega
  have hdet : IsUnit (U + constProj).det := by
    by_contra hcon
    have e : offConstInv U = -constProj := by
      rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ hcon, zero_sub]
    rw [e, Matrix.mul_neg] at hmul
    have h1 := congrArg (fun M => M * constProj) hmul
    simp only [Matrix.neg_mul, Matrix.mul_assoc, hPP, hOP] at h1
    have h2 : U * constProj = 0 := neg_eq_zero.1 h1
    rw [h2, neg_zero] at hmul
    have h3 : (1 : Matrix (Site L) (Site L) ℝ) = constProj := sub_eq_zero.1 hmul.symm
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hN
    have h4 := congrFun (congrFun h3 a) b
    have h5 := congrFun (congrFun h3 a) a
    rw [Matrix.one_apply_ne hab] at h4
    rw [Matrix.one_apply_eq] at h5
    simp only [constProj, of_apply] at h4 h5
    rw [← h4] at h5
    exact one_ne_zero h5
  refine hU ▸ ⟨hUT, hU0, ?_, hdet⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = (U + constProj)⁻¹ := ⟨_, rfl⟩
  have h1 : (U + constProj) * Y = 1 := by rw [hYd]; exact mul_nonsing_inv _ hdet
  have h2 : Y * (U + constProj) = 1 := by rw [hYd]; exact nonsing_inv_mul _ hdet
  have hYT : Yᵀ = Y := by rw [hYd, transpose_nonsing_inv, transpose_add, hUT, hPT]
  have hI : constProj * Y + U * constProj = constProj := by
    have e : offConstInv U = Y - constProj := by rw [offConstInv, hYd]
    have h3 : U * Y = 1 - constProj * Y := by
      rw [Matrix.add_mul] at h1
      exact eq_sub_of_add_eq h1
    rw [e, Matrix.mul_sub, h3, offConst] at hmul
    have h4 := sub_eq_zero.2 hmul
    rw [← sub_eq_zero, ← neg_eq_zero, ← h4]
    abel
  have hII : Y * constProj + constProj * U = constProj := by
    have h3 := congrArg Matrix.transpose hI
    rwa [transpose_add, transpose_mul, transpose_mul, hPT, hYT, hUT] at h3
  have hcomm : U * constProj = constProj * U := by
    have h3 := congrArg (fun M => constProj * M) hII
    have h4 := congrArg (fun M => M * constProj) hI
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hPP] at h3 h4
    rw [Matrix.mul_assoc U, hPP] at h4
    exact add_left_cancel (h4.trans h3.symm)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, U * constProj = κ • constProj := by
    refine ⟨(∑ a, ∑ b, U a b) / Fintype.card (Site L), ?_⟩
    have h3 : U * constProj = constProj * U * constProj := by
      rw [← hcomm, Matrix.mul_assoc, hPP]
    rw [h3]
    ext a b
    simp only [constProj, Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    ring
  have h5 : constProj * Y = (1 - κ) • constProj := by
    rw [hκ] at hI
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq hI
  have h6 : (κ + 1) • (Y * constProj) = constProj := by
    have h7 := congrArg (fun M => M * constProj) h2
    simp only [Matrix.one_mul, Matrix.mul_assoc, Matrix.add_mul, hκ, hPP] at h7
    rw [Matrix.mul_add, Matrix.mul_smul] at h7
    rw [add_smul, one_smul]
    exact h7
  have h8 : κ ^ 2 • (constProj : Matrix (Site L) (Site L) ℝ) = 0 := by
    have h9 : (κ + 1) • (constProj * (Y * constProj)) = constProj := by
      rw [← Matrix.mul_smul, h6, hPP]
    rw [← Matrix.mul_assoc, h5, Matrix.smul_mul, hPP, smul_smul] at h9
    have h10 : κ ^ 2 • (constProj : Matrix (Site L) (Site L) ℝ) =
        constProj - ((κ + 1) * (1 - κ)) • constProj := by
      rw [show κ ^ 2 = 1 - (κ + 1) * (1 - κ) by ring, sub_smul, one_smul]
    rw [h10, h9, sub_self]
  have h11 : κ = 0 := by
    rcases smul_eq_zero.1 h8 with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · exact absurd h hPne
  rw [hκ, h11, zero_smul]

/-! ### Derivative of the normalized inverse -/

/-- `∂(U F U) = U (∂F) U` entrywise. -/
private theorem cleanPrim_sandwich {L : ℕ} [NeZero L] (U : Matrix (Site L) (Site L) ℂ)
    (F : (Site L → ℝ) → Matrix (Site L) (Site L) ℂ) (x h : Site L → ℝ)
    (hF : ∀ a b, DifferentiableAt ℝ (fun Z => F Z a b) x) :
    (of fun a b => fderiv ℝ (fun Z => (U * F Z * U) a b) x h) =
      U * (of fun a b => fderiv ℝ (fun Z => F Z a b) x h) * U := by
  ext a b
  have h1 : HasFDerivAt (fun Z => ∑ e, (∑ c, U a c * F Z c e) * U e b)
      (∑ e, U e b • ∑ c, U a c • fderiv ℝ (fun Z => F Z c e) x) x :=
    HasFDerivAt.fun_sum fun e _ =>
      (HasFDerivAt.fun_sum fun c _ => (hF c e).hasFDerivAt.const_mul (U a c)).mul_const (U e b)
  simp only [of_apply, Matrix.mul_apply, h1.fderiv, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

/-! ### Primitive windows -/

/-- A past-measurable coefficient whose brackets at node `j` are at most `κ_j`,
`∑κ_j ≤ u^{−2/5}`, has all its primitive windows below `𝔟^{−dExp/100}` outside probability
`u^{−K}` (§17.4). -/
private theorem cleanPrim_window (B₀ K : ℝ) : ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → 0 < γ →
    1 ≤ 𝔟 → 𝔟 ≤ 2 * u → ∀ (L : ℕ) [NeZero L], (L : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (B : ℕ → Site L → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ),
      (∀ j y, Measurable[gridPast j] (B j y)) → ∀ κ : ℕ → ℝ,
      ∑ j ∈ Finset.range n, κ j ≤ u ^ (-(2 / 5 : ℝ)) →
      (∀ ω, ∀ j < n, ∀ w : Site L → ℂ,
        g.stepVarN γ j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ κ j * ∑ p, ‖w p‖ ^ 2) →
      (∀ ω, ∀ j < n, ∀ w : Site L → ℂ,
        g.stepVarN γ j * ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ κ j * ∑ p, ‖w p‖ ^ 2) →
      ∃ Bad : Set (GridSpace (Site L) n Ωs), (gridMeasure P).real Bad ≤ u ^ (-K) ∧
        ∀ ω ∉ Bad, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n →
          opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y ω) ≤ 𝔟 ^ (-(dExp / 100)) := by
  obtain ⟨u₀, hexp⟩ := eventually_atTop.1 (cleanPrim_exp (K + 2 * B₀ + 4))
  refine ⟨max (8 ^ 10) u₀,
    fun u γ 𝔟 hu hγ h𝔟1 h𝔟u L _ hL n Ωs _ P _ g B hB κ hκ h1 h2 => ?_⟩
  have hu8 : (8 : ℝ) ^ 10 ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ u := le_trans (by norm_num) hu8
  have hu2 : 2 ≤ u := le_trans (by norm_num) hu8
  have hu0 : 0 < u := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 𝔟 ^ (-(dExp / 100)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.rpow_pos_of_pos h𝔟0 _
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (u ^ (-(2 / 5 : ℝ))) := ⟨_, rfl⟩
  have hσ2 : σ ^ 2 = u ^ (-(2 / 5 : ℝ)) := by rw [hσ, Real.sq_sqrt (Real.rpow_nonneg hu0.le _)]
  have hσ0 : 0 < σ := hσ ▸ Real.sqrt_pos.2 (Real.rpow_pos_of_pos hu0 _)
  have hcap : ∀ F : ℕ → Site L → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ,
      (∀ ω, ∀ j < n, ∀ w : Site L → ℂ,
        g.stepVarN γ j * ∑ y, ∑ p, ‖(F j y ω *ᵥ w) p‖ ^ 2 ≤ κ j * ∑ p, ‖w p‖ ^ 2) →
      ∀ ω (w : Site L → ℂ), ∑ j ∈ Finset.range (min n n), g.stepVarN γ j *
        ∑ y, ∑ p, ‖(F j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro F hF ω w
    rw [min_self, hσ2]
    refine (Finset.sum_le_sum fun j hj => hF ω j (Finset.mem_range.1 hj) w).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hκ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htest := latePrim_test P g hγ hσ0 ht0.le B hB (fun _ => n)
    (fun _ => MeasurableSet.const _) (hcap B h1)
    (hcap (fun j y ω => (B j y ω)ᴴ) h2)
  refine ⟨_, htest.trans ?_, fun ω hω k₁ k₂ hk hkn => ?_⟩
  swap
  · rw [← ht]
    exact le_of_lt (lt_of_not_ge fun hcon => hω ⟨k₁, k₂, hk, by rwa [min_self], hcon⟩)
  have hcard : (Fintype.card (Site L) : ℝ) ≤ u ^ (2 * B₀ + 2) := by
    rw [tsEvent_card]
    calc (L : ℝ) ^ 2 ≤ (u ^ (B₀ + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
      _ = u ^ (2 * B₀ + 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        congr 1
        push_cast
        ring
  have hexpo : u ^ (1 / 5 : ℝ) ≤ t ^ 2 / (8 * σ ^ 2) := by
    have ht2 : u ^ (-(1 / 10 : ℝ)) ≤ t ^ 2 := by
      have h3 : 𝔟 ≤ u ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have h4 : t ^ 2 = 𝔟 ^ (-(dExp / 50)) := by
        rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟0.le]
        congr 1
        push_cast
        ring
      have h5 : u ^ (-(1 / 10 : ℝ)) ≤ (u ^ (2 : ℝ)) ^ (-(dExp / 50)) := by
        rw [← Real.rpow_mul hu0.le]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by unfold dExp; norm_num)
      rw [h4]
      exact h5.trans (Real.rpow_le_rpow_of_nonpos h𝔟0 h3 (by unfold dExp; norm_num))
    have h6 : (8 : ℝ) ≤ u ^ (1 / 10 : ℝ) := by
      have h7 := Real.rpow_le_rpow (by norm_num) hu8 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      have h8 : ((8 : ℝ) ^ 10) ^ (1 / 10 : ℝ) = 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [h8] at h7
    rw [hσ2, le_div_iff₀ (by positivity)]
    calc u ^ (1 / 5 : ℝ) * (8 * u ^ (-(2 / 5 : ℝ))) = 8 * u ^ (-(1 / 5 : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hu0]
          norm_num
      _ ≤ u ^ (1 / 10 : ℝ) * u ^ (-(1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-(1 / 10 : ℝ)) := by
          rw [← Real.rpow_add hu0]
          norm_num
      _ ≤ t ^ 2 := ht2
  have hle : Real.exp (-t ^ 2 / (8 * σ ^ 2)) ≤ u ^ (-(K + 2 * B₀ + 4)) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (hexp u ((le_max_right _ _).trans hu))
    rw [neg_div]
    exact neg_le_neg hexpo
  calc 2 * (Fintype.card (Site L) : ℝ) * Real.exp (-t ^ 2 / (8 * σ ^ 2))
      ≤ u * u ^ (2 * B₀ + 2) * u ^ (-(K + 2 * B₀ + 4)) :=
        mul_le_mul (mul_le_mul hu2 hcard (Nat.cast_nonneg _) hu0.le) hle (Real.exp_pos _).le
          (mul_nonneg hu0.le (Real.rpow_nonneg hu0.le _))
    _ = u ^ (-K - 1) := by
        have e : u * u ^ (2 * B₀ + 2) = u ^ (2 * B₀ + 3) := by
          rw [show 2 * B₀ + 3 = (2 * B₀ + 2) + 1 by ring, Real.rpow_add_one hu0.ne', mul_comm]
        rw [e, ← Real.rpow_add hu0]
        congr 1
        ring
    _ ≤ u ^ (-K) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)

/-- The sum of the steps is at most `s₀`. -/
private theorem cleanPrim_steps {n : ℕ} (g : GridNodes n) :
    ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) ≤ g.time (Fin.last n) := by
  rw [Finset.sum_range_sub (fun j => gridTime g j)]
  linarith [tsEvent_time_le g n, tsEvent_time_nonneg g 0]

/-- Rates `λ ≤ Ku^{−3/5}` per unit time over `[0, s₀]`, `s₀ ≤ log u`, sum to at most
`u^{−2/5}`. -/
private theorem cleanPrim_sum {n : ℕ} {u K lam : ℝ} (hu : 0 < u)
    (hK : K * Real.log u ≤ u ^ (1 / 5 : ℝ)) (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ K * u ^ (-(3 / 5 : ℝ))) (g : GridNodes n)
    (hg : g.time (Fin.last n) ≤ Real.log u) :
    ∑ j ∈ Finset.range n, lam * (gridTime g (j + 1) - gridTime g j) ≤ u ^ (-(2 / 5 : ℝ)) := by
  have h1 := (cleanPrim_steps g).trans hg
  have h0 : 0 ≤ Real.log u := le_trans (Finset.sum_nonneg fun j _ =>
    sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))) h1
  have hK0 : 0 ≤ K * u ^ (-(3 / 5 : ℝ)) := hlam0.trans hlam
  rw [← Finset.mul_sum]
  calc lam * ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j)
      ≤ K * u ^ (-(3 / 5 : ℝ)) * Real.log u :=
        mul_le_mul hlam h1 (Finset.sum_nonneg fun j _ =>
          sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))) hK0
    _ = u ^ (-(3 / 5 : ℝ)) * (K * Real.log u) := by ring
    _ ≤ u ^ (-(3 / 5 : ℝ)) * u ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hu.le _)
    _ = u ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_add hu]
        norm_num

/-- The steps inside `[r − 1, r]` have total length at most `1`. -/
private theorem cleanPrim_clamp {n : ℕ} (g : GridNodes n) (r : ℝ) :
    ∑ j ∈ Finset.range n, (if r - 1 ≤ gridTime g j ∧ gridTime g (j + 1) ≤ r then
      gridTime g (j + 1) - gridTime g j else 0) ≤ 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => max (r - 1) (min r t) := ⟨_, rfl⟩
  have hmono : Monotone φ := fun a b hab => by
    simp only [hφ]
    exact max_le_max le_rfl (min_le_min le_rfl hab)
  refine le_trans (Finset.sum_le_sum (g := fun j => φ (gridTime g (j + 1)) - φ (gridTime g j))
    fun j _ => ?_) ?_
  · have h1 := tsEvent_time_mono g (Nat.le_succ j)
    split_ifs with h
    · have e : ∀ t, r - 1 ≤ t → t ≤ r → φ t = t := fun t ht1 ht2 => by
        simp only [hφ, min_eq_right ht2, max_eq_right ht1]
      rw [e _ (h.1.trans h1) h.2, e _ h.1 (h1.trans h.2)]
    · exact sub_nonneg.2 (hmono h1)
  · rw [Finset.sum_range_sub (fun j => φ (gridTime g j))]
    have h1 : φ (gridTime g n) ≤ r := by
      simp only [hφ]
      exact max_le (by linarith) (min_le_left _ _)
    have h2 : r - 1 ≤ φ (gridTime g 0) := by
      simp only [hφ]
      exact le_max_left _ _
    linarith

/-- `b₂ = ε^{2/3} + ε ≤ 2u^{−3/5}` for `ε ≤ u^{−9/10}`. -/
private theorem cleanPrim_b2 {u ε : ℝ} (hu : 1 ≤ u) (h0 : 0 ≤ ε) (h : ε ≤ u ^ (-(9 / 10 : ℝ))) :
    ε ^ (2 / 3 : ℝ) ≤ u ^ (-(3 / 5 : ℝ)) ∧ ε ≤ u ^ (-(3 / 5 : ℝ)) := by
  have hu0 : 0 ≤ u := by linarith
  refine ⟨?_, h.trans (Real.rpow_le_rpow_of_exponent_le hu (by norm_num))⟩
  refine (Real.rpow_le_rpow h0 h (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul hu0]
  norm_num

/-! ### The primitives as grid sums -/

/-- A grid primitive whose derivatives are the coefficient `B`. -/
private theorem cleanPrim_grid {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ)
    (F : ℕ → (Site L → ℝ) → Matrix (Site L) (Site L) ℂ) (ω : GridSpace (Site L) n Ωs)
    (k₁ k₂ : ℕ) (B : ℕ → Site L → Matrix (Site L) (Site L) ℂ)
    (h : ∀ i ∈ Finset.Ico k₁ k₂, ∀ y,
      (of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)) = B i y) :
    gridPrimitive g γ F ω k₁ k₂ = ∑ i ∈ Finset.Ico k₁ k₂,
      ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y := by
  unfold gridPrimitive
  refine Finset.sum_congr rfl fun i hi => ?_
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [h i hi y]

/-- A regularized primitive on good nodes whose derivatives are the coefficient `B`. -/
private theorem cleanPrim_reg {L : ℕ} [NeZero L] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (good : ℕ → Prop)
    (F : ℕ → (Site L → ℝ) → Matrix (Site L) (Site L) ℂ) (ω : GridSpace (Site L) n Ωs)
    (k₁ k₂ : ℕ) (B : ℕ → Site L → Matrix (Site L) (Site L) ℂ)
    (hg : ∀ i ∈ Finset.Ico k₁ k₂, good i)
    (h : ∀ i ∈ Finset.Ico k₁ k₂, ∀ y,
      (of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)) = B i y) :
    regPrimitive g γ good F ω k₁ k₂ = ∑ i ∈ Finset.Ico k₁ k₂,
      ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) • ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B i y := by
  unfold regPrimitive
  refine Finset.sum_congr rfl fun i hi => ?_
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [ite_eq_left (hg i hi), h i hi y]

/-- `Q` of the pencil along the continuation step is `Q` of the data of §17.2. -/
private theorem cleanPrim_eqQ {L : ℕ} [NeZero L] (E u γ Y ρ s : ℝ) (hY : Y ≠ 0)
    (ν₀ : Site L → ℂ) (Z : Site L → ℝ) :
    analyticQ ((fieldPencil (respHam Z) E (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹)
        (remVar γ s) =
      comparisonNode_fn E u γ Y ρ (fun d => analyticQ d.G d.β) ν₀ (Z, s) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext a b
  simp only [comparisonNode_fn, localRoot, clData, analyticQ, of_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  field_simp

/-- `𝒫^♮` of the pencil along the continuation step is `𝒫^♮` of the data of §17.2. -/
private theorem cleanPrim_eqP {L : ℕ} [NeZero L] (E u γ Y ρ s : ℝ) (hY : 0 < Y)
    (ν₀ : Site L → ℂ) (Z : Site L → ℝ) :
    (of fun a b => ((remVar γ s * ‖(fieldPencil (respHam Z) E (remVar γ s)
        (localRoot E γ ρ s ν₀ Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) =
      comparisonNode_fn E u γ Y ρ (fun d => pNat d) ν₀ (Z, s) := by
  have hY' : Y ≠ 0 := hY.ne'
  ext a b
  simp only [comparisonNode_fn, localRoot, clData, pNat, of_apply, Matrix.smul_apply,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hY.le)]
  congr 1
  field_simp

/-! ### The powers `diag(𝒬^k1)` -/

/-- The noise of `diag(𝒬^k1)` at a node (§17.4): `∑_y |n_y(x, x)|² ≤ (C_k ε^{1/3})²`, the row
bound `wa_triangular_coeff'`. -/
private theorem cleanPrim_pow (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ Cj : ℕ → ℝ, ∃ u₁ : ℝ, (∀ k, 0 < Cj k) ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ → Real.exp (-p.2) ≤ min 1 c / 8 →
    (clData E u γ m.im p ν₀).J 0 / (clData E u γ m.im p ν₀).m ≤ 1 →
    ∀ k : ℕ, 1 ≤ k → ∀ x : Site L,
      ∑ y, ‖noiseM γ (comparisonNode_fn E u γ m.im (((L : ℝ) ^ 2) ^ (-aρ))
          (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ν₀) p y x x‖ ^ 2 ≤
        (Cj k * ((clData E u γ m.im p ν₀).J 0 / (clData E u γ m.im p ν₀).m) ^
          (1 / 3 : ℝ)) ^ 2 := by
  obtain ⟨Cj, hCj, hT⟩ := wa_triangular_coeff'
  obtain ⟨uB, hB⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  refine ⟨Cj, max uB 1, hCj, fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar he hε k hk x => ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hu)
  obtain ⟨hst, hνp, -⟩ := hB u γ 𝔟 ((le_max_left _ _).trans hu) L E m h p ν₀ hs0 hsT hmar
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ((L : ℝ) ^ 2) ^ (-aρ) := ⟨_, rfl⟩
  rw [← hρ] at hst hνp ⊢
  obtain ⟨hγ, hY0, -, ⟨hUo, hνs, hroot⟩, hpU, -⟩ := hst
  have hνp' : (contStep E γ ρ p ν₀).getD 0 = ν₀ := hνp
  have hβ : (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).β =
      (clData E u γ m.im p ν₀).β := by simp only [baseData, clData]
  have hG : (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).G =
      (clData E u γ m.im p ν₀).G := by simp only [baseData, clData, respHam', respHam, hνp']
  have hν : (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).ν =
      (clData E u γ m.im p ν₀).ν := by simp only [baseData, clData, hνp']
  have hy := cleanPrim_y hY0 hmar
  have hβ0 : 0 < (clData E u γ m.im p ν₀).β := by
    have e : (clData E u γ m.im p ν₀).β = m.im ^ 2 * remVar γ p.2 := by simp only [clData]
    rw [e]
    exact mul_pos (pow_pos hY0 2) (mul_pos hγ (Real.exp_pos _))
  have hm0 : 0 < (clData E u γ m.im p ν₀).m := by
    have e : (clData E u γ m.im p ν₀).m = u / m.im := by simp only [clData]
    rw [e]
    positivity
  have hm0' : 0 < (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).m := by
    have e : (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).m =
        1 / (γ * m.im) := by simp only [baseData]
    rw [e]
    positivity
  have hratio := cleanPrim_ratio_eq hβ hG hν hβ0 hm0 hm0'
    (fun a => lt_of_lt_of_le (by norm_num) (hy a).1)
  have hy' : ∀ a, (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).y a =
      (clData E u γ m.im p ν₀).y a := fun a => by simp only [RespData.y, hν]
  have hQ : OpNormLe (analyticQ
      (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).G
      (baseData (hopping L) E γ m.im p ((contStep E γ ρ p ν₀).getD 0)).β) (1 / 4) := by
    rw [hG, hβ]
    exact cleanPrim_Q hc h hs0 hmar he
  have h2 := (hT L (hopping L) E γ m.im _ _ p Anderson2D.Probe.realSym_hopping hγ hY0 hUo hνs
    hroot hpU hQ (fun a => by
      rw [hy']
      exact ⟨le_trans (by norm_num) (hy a).1, (hy a).2.trans (by norm_num)⟩)
    (by rw [hratio]; exact hε) k hk).2 x
  have e : (fun p' => diagonal ((baseData (hopping L) E γ m.im p'
        ((contStep E γ ρ p' ν₀).getD 0)).Qd ^ k *ᵥ fun _ => (1 : ℂ))) =
      comparisonNode_fn E u γ m.im ρ (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ν₀ := by
    funext q
    have h3 : (baseData (hopping L) E γ m.im q ((contStep E γ ρ q ν₀).getD 0)).Qd =
        (clData E u γ m.im q ((contStep E γ ρ q ν₀).getD 0)).Qd :=
      cleanPrim_Qd (by simp only [baseData, clData])
        (by simp only [baseData, clData, respHam', respHam]) (by simp only [baseData, clData])
    simp only [comparisonNode_fn, h3]
  rw [← e, ← hratio]
  exact h2

/-! ### The entries read by the start tests -/

/-- `ω ↦ U M(ω) U` is measurable. -/
private theorem cleanPrim_meas_sandwich {L : ℕ} [NeZero L] {α : Type*} [MeasurableSpace α]
    (U : Matrix (Site L) (Site L) ℂ) {M : α → Matrix (Site L) (Site L) ℂ} (hM : Measurable M) :
    Measurable fun ω => U * M ω * U := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun e _ => (Finset.measurable_sum _ fun c _ =>
    measurable_const.mul hM.eval_matrix).mul measurable_const

/-- The derivative of the normalized inverse `U 𝒦 U` along the continuation step. -/
private theorem cleanPrim_fdK {L : ℕ} [NeZero L] (E u γ Y ρ s : ℝ)
    (U : Matrix (Site L) (Site L) ℂ) (ν₀ : Site L → ℂ) (x h : Site L → ℝ)
    (hD : ∀ a b, DifferentiableAt ℝ (fun Z => comparisonNode_fn E u γ Y ρ
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀ (Z, s) a b) x) :
    (of fun a b => fderiv ℝ (fun Z => (U * (offConstInv (clData E u γ Y (Z, s)
        (localRoot E γ ρ s ν₀ Z)).Lap).map Complex.ofReal * U) a b) x h) =
      U * (of fun a b => fderiv ℝ (fun Z => comparisonNode_fn E u γ Y ρ
        (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀ (Z, s) a b) x h) * U := by
  simp only [comparisonNode_fn, localRoot] at hD ⊢
  exact cleanPrim_sandwich U (fun Z => (offConstInv (clData E u γ Y (Z, s)
    ((contStep E γ ρ (Z, s) ν₀).getD 0)).Lap).map fun r => (r : ℂ)) x h hD

/-- The derivative of `diag(𝒬^k1)` along the continuation step. -/
private theorem cleanPrim_fdP {L : ℕ} [NeZero L] (E u γ Y ρ s : ℝ) (k : ℕ)
    (ν₀ : Site L → ℂ) (x : Site L → ℝ) (y : Site L) :
    (of fun a b => fderiv ℝ (fun Z => diagonal ((clData E u γ Y (Z, s)
        (localRoot E γ ρ s ν₀ Z)).Qd ^ k *ᵥ fun _ => 1) a b) x (Pi.single y 1)) =
      comparisonStep_lin (comparisonNode_fn E u γ Y ρ
        (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ν₀) (x, s) y := by
  simp only [comparisonStep_lin, comparisonNode_fn, localRoot]

/-- A joint failure bound of a probability space is a probability bound. -/
private theorem cleanPrim_jfb {Ω : Type*} {F m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set Ω} {r : ℝ}
    (h : Return.JointFailureBound μ F A r) (hr : 0 ≤ r) : μ.real A ≤ r := by
  have h1 := h Set.univ MeasurableSet.univ
  rw [Set.univ_inter, measure_univ, mul_one] at h1
  exact ENNReal.toReal_le_of_le_ofReal hr h1

/-! ### The primitive tests -/

/-- The primitive tests on `[s₀/2, s₀]` (§17.4): outside probability `u^{−D_*}`, before the stop,
they hold at tolerance `𝔟^{−dExp/100}` on every window. -/
theorem edgePrim_prob (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ¬ ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ →
        LatePrimTests E γ ρ (𝔟 ^ (-(dExp / 100))) m g ω k₁ k₂} ≤ u ^ (-DS) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨uF, hF⟩ := cleanPrim_frame c C Ab B₀ hc hC hAb
  obtain ⟨uM, hmeas⟩ := edgeProc_measurable c C Ab B₀ aρ hc hC hAb hB₀ haρ 2
  obtain ⟨uD, hdiff⟩ := cleanPrim_diff c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₂, uE, hC₂, hdrift⟩ := edgeNode_drift c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₁, A₁, Ch, uH, -, -, hCh, hheat⟩ := edgeHeat_brackets c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨uW, hW⟩ := cleanPrim_window B₀ (DS + 1)
  obtain ⟨uL, hlog⟩ := eventually_atTop.1 (cleanPrim_log (4 * C₂ + 2 * Ch))
  refine ⟨0, max uF (max uM (max uD (max uE (max uH (max uW uL))))),
    fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g hg _ => ?_⟩
  intro ρ
  simp only [max_le_iff] at hu
  obtain ⟨huF, huM, huD, huE, huH, huW, huL⟩ := hu
  obtain ⟨hu8, h𝔟1, hs0, hsT, hexp, hstop⟩ := hF u γ 𝔟 huF L E m h
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu8
  have hu1 : 1 ≤ u := le_trans (by norm_num) hu8
  have hu3 : 3 ≤ u := le_trans (by norm_num) hu8
  have hγ : 0 < γ := h.base.1
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hK := hlog u huL
  have hTl : g.time (Fin.last n) ≤ Real.log u := hg.le.trans hsT
  have hΔ : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := fun j =>
    sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
  have h35 : (0 : ℝ) ≤ u ^ (-(3 / 5 : ℝ)) := Real.rpow_nonneg hu0.le _
  have h90 : (0 : ℝ) ≤ u ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg hu0.le _
  have h9035 : u ^ (-(9 / 10 : ℝ)) ≤ u ^ (-(3 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Prop, T = fun j => dExp * Real.log 𝔟 / 2 ≤ gridTime g j :=
    ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ → GridSpace (Site L) n Ωs → Site L → ℂ,
      c₁ = fun j ω b => ((m.im / ((rootPath E γ ρ m g ω j).getD 0 b).im : ℝ) : ℂ) := ⟨_, rfl⟩
  have hXν : (fun d : RespData L => diagonal d.ν) ∈ comparisonNode_obs (l := L) := by
    simp [comparisonNode_obs]
  have hXQ : (fun d : RespData L => analyticQ d.G d.β) ∈ comparisonNode_obs (l := L) := by
    simp [comparisonNode_obs]
  have hXP : (fun d : RespData L => pNat d) ∈ cleanObs (l := L) 2 := by
    simp [cleanObs]
  obtain ⟨B₀', h0m, h0v, h0z⟩ := cleanPrim_coef (Ωs := Ωs) E u γ 𝔟 c ρ m g
    (fun d => diagonal d.ν) T (fun j => (hmeas u γ 𝔟 huM L E m h n Ωs g hTl _ (Or.inl hXν) j).1)
  obtain ⟨B₂, hm₂, h2v, h2z⟩ := cleanPrim_coef (Ωs := Ωs) E u γ 𝔟 c ρ m g
    (fun d => analyticQ d.G d.β) T
    (fun j => (hmeas u γ 𝔟 huM L E m h n Ωs g hTl _ (Or.inl hXQ) j).1)
  obtain ⟨B₃, hm₃, h3v, h3z⟩ := cleanPrim_coef (Ωs := Ωs) E u γ 𝔟 c ρ m g (fun d => pNat d) T
    (fun j => (hmeas u γ 𝔟 huM L E m h n Ωs g hTl _ (Or.inr hXP) j).1)
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℕ → Site L → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ,
      B = fun j y ω => B₀' j y ω * diagonal (c₁ j ω) := ⟨_, rfl⟩
  have hm₁ : ∀ j y, Measurable[gridPast j] (B₁ j y) := by
    intro j y
    have h2 := h0m j y
    have h3 := (rootPath_measurable (l := L) (Ωs := Ωs) E γ ρ m g j).2
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    rw [hB₁]
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [mul_diagonal, hc₁]
    refine Measurable.mul h2.eval_matrix (Complex.measurable_ofReal.comp
      (measurable_const.div (Complex.measurable_im.comp ((measurable_pi_apply b).comp h3))))
  have hzero : ∀ (j : ℕ) (w : Site L → ℂ) (lam : ℝ), 0 ≤ lam →
      g.stepVarN γ j * ∑ _y : Site L, ∑ p, ‖((0 : Matrix (Site L) (Site L) ℂ) *ᵥ w) p‖ ^ 2 ≤
        lam * ∑ p, ‖w p‖ ^ 2 := by
    intro j w lam hlam
    simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- the field
  have hb₁ : ∀ ω, ∀ j < n, ∀ w : Site L → ℂ,
      g.stepVarN γ j * ∑ y, ∑ p, ‖(B₁ j y ω *ᵥ w) p‖ ^ 2 ≤
        4 * (C₂ * u ^ (-(9 / 10 : ℝ))) * (gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ j * ∑ y, ∑ p, ‖((B₁ j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        4 * (C₂ * u ^ (-(9 / 10 : ℝ))) * (gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2 := by
    intro ω j _ w
    have hκ : 0 ≤ 4 * (C₂ * u ^ (-(9 / 10 : ℝ))) * (gridTime g (j + 1) - gridTime g j) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hC₂.le h90)) (hΔ j)
    by_cases hG : EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T j
    swap
    · simp only [hB₁, h0z j _ ω hG, Matrix.zero_mul, conjTranspose_zero]
      exact ⟨hzero j w _ hκ, hzero j w _ hκ⟩
    obtain ⟨h0, h1, hmar, hε0, hε⟩ := cleanPrim_node hc hu0 h hstop g hg hG.1
    have hdr := (hdrift u γ 𝔟 huE L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) h0 (h1.trans hsT) hmar).2.1
    have hc2 : ∀ p, ‖c₁ j ω p‖ ≤ 2 := by
      intro p
      have h2 := (cleanPrim_y hY hmar p).1
      have e : (clData E u γ m.im (gridX g γ j ω, gridTime g j)
          ((rootPath E γ ρ m g ω j).getD 0)).y p =
          ((rootPath E γ ρ m g ω j).getD 0 p).im / m.im := by
        simp only [RespData.y, clData, Complex.div_ofReal_im]
      rw [e, le_div_iff₀ hY] at h2
      have h3 : 0 < ((rootPath E γ ρ m g ω j).getD 0 p).im := lt_of_lt_of_le (by positivity) h2
      simp only [hc₁, Complex.norm_real]
      rw [Real.norm_of_nonneg (div_nonneg hY.le h3.le), div_le_iff₀ h3]
      linarith
    have key := cleanPrim_diag (M := fun y => comparisonStep_lin (comparisonNode_fn E u γ m.im ρ
        (fun d => diagonal d.ν) ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j) y)
      (fun y a b hab => cleanPrim_lin_diag E u γ m.im ρ (fun d => d.ν) _ _ y a b hab)
      (c := c₁ j ω) hc2 (v := g.stepVarN γ j) (β := remVar γ (gridTime g j))
      (Δ := gridTime g (j + 1) - gridTime g j) (lam := C₂ * u ^ (-(9 / 10 : ℝ)))
      (tsEvent_stepVar g hγ.le j).1 (mul_nonneg hγ.le (Real.exp_pos _).le)
      (tsEvent_stepVar g hγ.le j).2.1 (hΔ j) (fun p => by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
          ((hdr p).trans (mul_le_mul_of_nonneg_left hε hC₂.le))
        rw [cleanPrim_noise]) w
    simp only [hB₁, h0v j _ ω hG]
    exact key
  -- `Q` and `𝒫^♮`
  have hb₂ : ∀ (X : RespData L → Matrix (Site L) (Site L) ℂ)
      (B : ℕ → Site L → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℂ),
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      (∀ j y ω, EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T j → B j y ω =
        comparisonStep_lin (comparisonNode_fn E u γ m.im ρ X ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y) →
      (∀ j y ω, ¬(EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T j) → B j y ω = 0) →
      ∀ ω : GridSpace (Site L) n Ωs, ∀ j < n, ∀ w : Site L → ℂ,
      g.stepVarN γ j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤
        Ch * (2 * u ^ (-(3 / 5 : ℝ))) * (gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ j * ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ch * (2 * u ^ (-(3 / 5 : ℝ))) * (gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2 := by
    intro X B hX hBv hBz ω j _ w
    have hκ : 0 ≤ Ch * (2 * u ^ (-(3 / 5 : ℝ))) * (gridTime g (j + 1) - gridTime g j) :=
      mul_nonneg (mul_nonneg hCh.le (mul_nonneg two_pos.le h35)) (hΔ j)
    by_cases hG : EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T j
    swap
    · simp only [hBz j _ ω hG, conjTranspose_zero]
      exact ⟨hzero j w _ hκ, hzero j w _ hκ⟩
    obtain ⟨-, -, -, hε0, hε⟩ := cleanPrim_node hc hu0 h hstop g hg hG.1
    have hb := hheat u γ 𝔟 huH L E m h n Ωs g hTl ω j X hX
    have hval : ∀ y, B j y ω = comparisonStep_linProc E u γ c ρ m g X j y ω := fun y => by
      rw [hBv j y ω hG]
      unfold comparisonStep_linProc
      exact (ite_eq_left hG.1.1).symm
    have hb2 := cleanPrim_b2 hu1 hε0 hε
    have hle : Ch * (gridTime g (j + 1) - gridTime g j) *
        (((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^ (2 / 3 : ℝ) +
          (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) * ∑ p, ‖w p‖ ^ 2 ≤
        Ch * (2 * u ^ (-(3 / 5 : ℝ))) * (gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [mul_right_comm Ch (2 * u ^ (-(3 / 5 : ℝ)))]
      exact mul_le_mul_of_nonneg_left (by linarith [hb2.1, hb2.2])
        (mul_nonneg hCh.le (hΔ j))
    simp only [hval]
    exact ⟨(hb.2.1 w).trans hle, (hb.2.2 w).trans hle⟩
  have hs₁ := cleanPrim_sum (lam := 4 * (C₂ * u ^ (-(9 / 10 : ℝ)))) hu0 hK
    (mul_nonneg (by norm_num) (mul_nonneg hC₂.le h90)) (by
      have h1 := mul_le_mul_of_nonneg_left h9035 hC₂.le
      have h2 := mul_nonneg hCh.le h35
      linarith) g hTl
  have hs₂ := cleanPrim_sum (lam := Ch * (2 * u ^ (-(3 / 5 : ℝ)))) hu0 hK
    (mul_nonneg hCh.le (mul_nonneg two_pos.le h35)) (by
      have h1 := mul_nonneg hC₂.le h35
      linarith) g hTl
  have h𝔟u : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have hL : (L : ℝ) ≤ u ^ (B₀ + 1) := h.base.2.2.2.2.2.2.2.1
  obtain ⟨S₁, hS₁, hG₁⟩ := hW u γ 𝔟 huW hγ h𝔟1 h𝔟u L hL n Ωs P g B₁ hm₁ _ hs₁
    (fun ω j hj w => (hb₁ ω j hj w).1) (fun ω j hj w => (hb₁ ω j hj w).2)
  obtain ⟨S₂, hS₂, hG₂⟩ := hW u γ 𝔟 huW hγ h𝔟1 h𝔟u L hL n Ωs P g B₂ hm₂ _ hs₂
    (fun ω j hj w => (hb₂ _ B₂ (Or.inl rfl) h2v h2z ω j hj w).1)
    (fun ω j hj w => (hb₂ _ B₂ (Or.inl rfl) h2v h2z ω j hj w).2)
  obtain ⟨S₃, hS₃, hG₃⟩ := hW u γ 𝔟 huW hγ h𝔟1 h𝔟u L hL n Ωs P g B₃ hm₃ _ hs₂
    (fun ω j hj w => (hb₂ _ B₃ (Or.inr rfl) h3v h3z ω j hj w).1)
    (fun ω j hj w => (hb₂ _ B₃ (Or.inr rfl) h3v h3z ω j hj w).2)
  have : IsProbabilityMeasure (stdGauss (Site L)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure
    infer_instance
  refine le_trans (measureReal_mono (show _ ⊆ S₁ ∪ S₂ ∪ S₃ from fun ω hω => ?_)
    (measure_ne_top _ _)) ?_
  swap
  · have h1 := measureReal_union_le (μ := gridMeasure (ι := Site L) P) (S₁ ∪ S₂) S₃
    have h2 := measureReal_union_le (μ := gridMeasure (ι := Site L) P) S₁ S₂
    have h3 : u ^ (-(DS + 1)) = u ^ (-DS) / u := by
      rw [neg_add, ← sub_eq_add_neg, Real.rpow_sub_one hu0.ne']
    have h4 : 3 * u ^ (-(DS + 1)) ≤ u ^ (-DS) := by
      rw [h3, mul_div_assoc', div_le_iff₀ hu0, mul_comm]
      exact mul_le_mul_of_nonneg_left hu3 (Real.rpow_nonneg hu0.le _)
    linarith
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
  obtain ⟨hlt, hfail⟩ := hω
  have hnodes := (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hlt
  refine hfail fun k₁ k₂ hk hkn hsk => ?_
  have hG : ∀ i ∈ Finset.Ico k₁ k₂, EdgeNode E u γ 𝔟 c ρ m g ω i ∧ T i := fun i hi => by
    rw [Finset.mem_Ico] at hi
    refine ⟨hnodes i (by omega), ?_⟩
    rw [hT]
    exact hsk.trans (tsEvent_time_mono g hi.1)
  have hD : ∀ i ∈ Finset.Ico k₁ k₂, ∀ X ∈ comparisonNode_obs (l := L), ∀ a b : Site L,
      DifferentiableAt ℝ (fun Z => comparisonNode_fn E u γ m.im ρ X
        ((rootPath E γ ρ m g ω i).getD 0) (Z, gridTime g i) a b) (gridX g γ i ω) := by
    intro i hi X hX a b
    obtain ⟨h0, h4, hmar, -⟩ := cleanPrim_node hc hu0 h hstop g hg (hG i hi).1
    exact hdiff u γ 𝔟 huD L E m h (gridX g γ i ω, gridTime g i) _ h0 (h4.trans hsT) hmar X hX
      a b
  unfold LatePrimTests
  refine ⟨?_, ?_, ?_⟩
  · rw [cleanPrim_grid g γ _ ω k₁ k₂ (fun i y => B₁ i y ω) fun i hi y => ?_]
    · exact hG₁ ω h1 k₁ k₂ hk hkn
    obtain ⟨-, -, hmar, -⟩ := cleanPrim_node hc hu0 h hstop g hg (hG i hi).1
    ext a b
    have e : (fun Z => (diagonal fun a => localRoot E γ ρ (gridTime g i)
          ((rootPath E γ ρ m g ω i).getD 0) Z a /
            ((((rootPath E γ ρ m g ω i).getD 0 a).im : ℝ) : ℂ)) a b) =
        fun Z => comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν)
          ((rootPath E γ ρ m g ω i).getD 0) (Z, gridTime g i) a b * c₁ i ω b := by
      funext Z
      simp only [comparisonNode_fn, localRoot, clData, hc₁, diagonal_apply]
      split_ifs with hab
      · have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
        rw [hab]
        push_cast
        field_simp
      · rw [zero_mul]
    rw [of_apply, e, fderiv_mul_const (hD i hi _ hXν a b)]
    simp only [hB₁, h0v i y ω (hG i hi), mul_diagonal, comparisonStep_lin, of_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [cleanPrim_grid g γ _ ω k₁ k₂ (fun i y => B₂ i y ω) fun i hi y => ?_]
    · exact hG₂ ω h2 k₁ k₂ hk hkn
    simp only [h2v i y ω (hG i hi)]
    ext a b
    simp only [comparisonStep_lin, of_apply,
      cleanPrim_eqQ E u γ m.im ρ (gridTime g i) hY.ne']
  · rw [cleanPrim_grid g γ _ ω k₁ k₂ (fun i y => B₃ i y ω) fun i hi y => ?_]
    · exact hG₃ ω h3 k₁ k₂ hk hkn
    simp only [h3v i y ω (hG i hi)]
    ext a b
    have e : (fun Z => (of fun a b => ((remVar γ (gridTime g i) *
          ‖(fieldPencil (respHam Z) E (remVar γ (gridTime g i))
            (localRoot E γ ρ (gridTime g i) ((rootPath E γ ρ m g ω i).getD 0) Z))⁻¹ a b‖ ^ 2 :
              ℝ) : ℂ)) a b) =
        fun Z => comparisonNode_fn E u γ m.im ρ (fun d => pNat d)
          ((rootPath E γ ρ m g ω i).getD 0) (Z, gridTime g i) a b :=
      funext fun Z => by rw [cleanPrim_eqP E u γ m.im ρ (gridTime g i) hY]
    simp only [comparisonStep_lin, of_apply] at e ⊢
    rw [e]

/-! ### The start tests -/

/-- The start tests on `[s₀/2, s₀]` (§17.4) fail before the stop with probability at most
`u^{−D_*}`. -/
theorem edgeStart_prob (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ → ∀ jmax : ℕ,
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ω ∉ startTests E u γ 𝔟 ρ jmax m g} ≤ u ^ (-DS) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ jmax
  obtain ⟨uF, hF⟩ := cleanPrim_frame c C Ab B₀ hc hC hAb
  obtain ⟨uM, hmeas⟩ := edgeProc_measurable c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  obtain ⟨uD, hdiff⟩ := cleanPrim_diff c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₂, uE, hC₂, hdrift⟩ := edgeNode_drift c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cj, uP, -, hpow⟩ := cleanPrim_pow c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨uW, hW⟩ := cleanPrim_window B₀ (DS + 2)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k ∈ Finset.range jmax, Cj k ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨uL, hlog⟩ := eventually_atTop.1 (cleanPrim_log (3 * C₂ + 4 * S + 2))
  refine ⟨0, max uF (max uM (max uD (max uE (max uP (max uW (max uL (jmax + 1))))))),
    fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g hg _ => ?_⟩
  intro ρ
  simp only [max_le_iff] at hu
  obtain ⟨huF, huM, huD, huE, huP, huW, huL, huj⟩ := hu
  obtain ⟨hu8, h𝔟1, hs0, hsT, hexp, hstop⟩ := hF u γ 𝔟 huF L E m h
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu8
  have hu1 : 1 ≤ u := le_trans (by norm_num) hu8
  have hu2 : 2 ≤ u := le_trans (by norm_num) hu8
  have hγ : 0 < γ := h.base.1
  have hK := hlog u huL
  have hTl : g.time (Fin.last n) ≤ Real.log u := hg.le.trans hsT
  have h𝔟u : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have hL : (L : ℝ) ≤ u ^ (B₀ + 1) := h.base.2.2.2.2.2.2.2.1
  have hlog1 : 1 ≤ Real.log u := by
    have h1 : Real.exp 1 ≤ u := le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hu8
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hN : 1 < Fintype.card (Site L) := by
    have h1 : u ^ 63 ≤ γ * (L : ℝ) ^ 2 := h.base.2.2.2.2.2.2.1
    have h2 : γ * u ≤ 1 := h.base.2.1
    have h3 : (1 : ℝ) < (L : ℝ) ^ 2 := by
      have h4 : (1 : ℝ) < u := by linarith
      have h5 : (1 : ℝ) < u ^ 64 := one_lt_pow₀ h4 (by norm_num)
      have h6 : u ^ 64 ≤ (L : ℝ) ^ 2 := by
        calc u ^ 64 = u ^ 63 * u := by ring
          _ ≤ γ * (L : ℝ) ^ 2 * u := mul_le_mul_of_nonneg_right h1 hu0.le
          _ = γ * u * (L : ℝ) ^ 2 := by ring
          _ ≤ 1 * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ = (L : ℝ) ^ 2 := one_mul _
      linarith
    rw [← tsEvent_card] at h3
    exact_mod_cast h3
  have hΔ : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := fun j =>
    sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
  have h35 : (0 : ℝ) ≤ u ^ (-(3 / 5 : ℝ)) := Real.rpow_nonneg hu0.le _
  have h9035 : u ^ (-(9 / 10 : ℝ)) ≤ u ^ (-(3 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have h90 : u ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  have hlu : (1 + Real.log u) / u ≤ u ^ (-(3 / 5 : ℝ)) := by
    have h1 : 1 + Real.log u ≤ u ^ (2 / 5 : ℝ) := by
      have h2 : 2 * Real.log u ≤ u ^ (1 / 5 : ℝ) := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hK
        linarith
      have h3 : u ^ (1 / 5 : ℝ) ≤ u ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      linarith
    rw [div_le_iff₀ hu0, ← Real.rpow_add_one hu0.ne']
    exact h1.trans_eq (by norm_num)
  have h3C : 3 * C₂ * u ^ (-(3 / 5 : ℝ)) ≤ u ^ (-(2 / 5 : ℝ)) := by
    have h1 : 3 * C₂ ≤ u ^ (1 / 5 : ℝ) := by
      refine le_trans ?_ hK
      have h2 := mul_le_mul_of_nonneg_left hlog1 (show 0 ≤ 3 * C₂ + 4 * S + 2 by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_right h1 h35).trans_eq ?_
    rw [← Real.rpow_add hu0]
    norm_num
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 = clData (l := L) E u γ m.im (0, 0) (fun _ => m) := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : ℝ → Matrix (Site L) (Site L) ℝ,
      W = fun r => cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (refU d0.Lap (d0.β / d0.m) r) := ⟨_, rfl⟩
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ → Matrix (Site L) (Site L) ℂ,
      Wc = fun r => (W r).map Complex.ofReal := ⟨_, rfl⟩
  have hWr : ∀ r, 0 ≤ r → (W r)ᵀ = W r ∧ W r * W r = refL d0.Lap (d0.β / d0.m) r := by
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := cleanPrim_refU hc hu0 h hN hr
    rw [hWd, hd0]
    exact cleanPrim_invRoot h1 h2 h3 h4
  obtain ⟨R, hR⟩ : ∃ R : Finset ℝ, R = insert (dExp * Real.log 𝔟)
      ((Finset.Icc ⌈dExp * Real.log 𝔟 / 2⌉ ⌊dExp * Real.log 𝔟⌋).image fun q : ℤ => (q : ℝ)) :=
    ⟨_, rfl⟩
  have hR0 : ∀ r ∈ R, 0 ≤ r := by
    intro r hr
    rw [hR, Finset.mem_insert, Finset.mem_image] at hr
    rcases hr with rfl | ⟨q, hq, rfl⟩
    · exact hs0
    · have h1 := Int.ceil_le.1 (Finset.mem_Icc.1 hq).1
      linarith
  have hRc : (R.card : ℝ) ≤ u + 1 := by
    have hf : 0 ≤ ⌊dExp * Real.log 𝔟⌋ := Int.floor_nonneg.2 hs0
    have h1 : (Finset.Icc ⌈dExp * Real.log 𝔟 / 2⌉ ⌊dExp * Real.log 𝔟⌋).card ≤
        (⌊dExp * Real.log 𝔟⌋ + 1 - 0).toNat := by
      rw [← Int.card_Icc]
      exact Finset.card_le_card (Finset.Icc_subset_Icc_left (Int.ceil_nonneg (by linarith)))
    have h2 : R.card ≤ (⌊dExp * Real.log 𝔟⌋ + 1 - 0).toNat + 1 := by
      rw [hR]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans h1) 1)
    have h3 : ((⌊dExp * Real.log 𝔟⌋ + 1 - 0).toNat : ℝ) = (⌊dExp * Real.log 𝔟⌋ : ℝ) + 1 := by
      have e : (((⌊dExp * Real.log 𝔟⌋ + 1 - 0).toNat : ℕ) : ℤ) = ⌊dExp * Real.log 𝔟⌋ + 1 := by
        rw [Int.toNat_of_nonneg (by omega), sub_zero]
      exact_mod_cast e
    have h4 : (R.card : ℝ) ≤ ((⌊dExp * Real.log 𝔟⌋ + 1 - 0).toNat : ℝ) + 1 := by
      exact_mod_cast h2
    have h5 := Int.floor_le (dExp * Real.log 𝔟)
    have h6 := Real.log_le_sub_one_of_pos hu0
    linarith
  have hXK : (fun d : RespData L => (offConstInv d.Lap).map fun r => (r : ℂ)) ∈
      comparisonNode_obs (l := L) := by
    simp [comparisonNode_obs]
  have hXP : ∀ k, 1 ≤ k → k < jmax →
      (fun d : RespData L => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ∈ cleanObs (l := L) jmax := by
    intro k hk1 hkj
    refine List.mem_append_right _ (List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), ?_⟩)
    simp only [Nat.sub_add_cancel hk1]
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℕ → Prop, T = fun r j => dExp * Real.log 𝔟 / 2 ≤ gridTime g j ∧
      r - 1 ≤ gridTime g j ∧ gridTime g (j + 1) ≤ r := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ → Prop, T' = fun j => dExp * Real.log 𝔟 / 2 ≤ gridTime g j :=
    ⟨_, rfl⟩
  choose BK hKm hKv hKz using fun r : ℝ => cleanPrim_coef (Ωs := Ωs) E u γ 𝔟 c ρ m g
    (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) (T r)
    (fun j => (hmeas u γ 𝔟 huM L E m h n Ωs g hTl _ (Or.inl hXK) j).1)
  choose! Bp hmp hpv hpz using fun k (hk : k ∈ Finset.Ico 1 jmax) =>
    cleanPrim_coef (Ωs := Ωs) E u γ 𝔟 c ρ m g (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) T'
      (fun j => (hmeas u γ 𝔟 huM L E m h n Ωs g hTl _
        (Or.inr (hXP k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2)) j).1)
  obtain ⟨Bi, hBi⟩ : ∃ B : ℝ → ℕ → Site L → GridSpace (Site L) n Ωs →
      Matrix (Site L) (Site L) ℂ, B = fun r j y ω => Wc r * BK r j y ω * Wc r := ⟨_, rfl⟩
  have hmi : ∀ r j y, Measurable[gridPast j] (Bi r j y) := by
    intro r j y
    have h2 := hKm r j y
    let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    rw [hBi]
    exact cleanPrim_meas_sandwich (Wc r) h2
  have hzero : ∀ (j : ℕ) (w : Site L → ℂ) (lam : ℝ), 0 ≤ lam →
      g.stepVarN γ j * ∑ _y : Site L, ∑ p, ‖((0 : Matrix (Site L) (Site L) ℂ) *ᵥ w) p‖ ^ 2 ≤
        lam * ∑ p, ‖w p‖ ^ 2 := by
    intro j w lam hlam
    simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- the normalized inverse
  obtain ⟨κi, hκi⟩ : ∃ κ : ℝ → ℕ → ℝ, κ = fun r j =>
      if r - 1 ≤ gridTime g j ∧ gridTime g (j + 1) ≤ r then
        3 * C₂ * u ^ (-(3 / 5 : ℝ)) * (gridTime g (j + 1) - gridTime g j) else 0 := ⟨_, rfl⟩
  have hlam : 0 ≤ 3 * C₂ * u ^ (-(3 / 5 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) hC₂.le) h35
  have hbi : ∀ r, 0 ≤ r → ∀ ω : GridSpace (Site L) n Ωs, ∀ j < n, ∀ w : Site L → ℂ,
      g.stepVarN γ j * ∑ y, ∑ p, ‖(Bi r j y ω *ᵥ w) p‖ ^ 2 ≤ κi r j * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ j * ∑ y, ∑ p, ‖((Bi r j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        κi r j * ∑ p, ‖w p‖ ^ 2 := by
    intro r hr ω j _ w
    have hκ0 : 0 ≤ κi r j := by
      simp only [hκi]
      split_ifs
      · exact mul_nonneg hlam (hΔ j)
      · exact le_rfl
    by_cases hG : EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T r j
    swap
    · simp only [hBi, hKz r j _ ω hG, Matrix.mul_zero, Matrix.zero_mul, conjTranspose_zero]
      exact ⟨hzero j w _ hκ0, hzero j w _ hκ0⟩
    have hT2 := hG.2
    rw [hT] at hT2
    have hκ : κi r j = 3 * C₂ * u ^ (-(3 / 5 : ℝ)) * (gridTime g (j + 1) - gridTime g j) := by
      simp only [hκi]
      exact ite_eq_left hT2.2
    obtain ⟨h0, h1, hmar, hε0, hε⟩ := cleanPrim_node hc hu0 h hstop g hg hG.1
    have hsr : gridTime g j ≤ r := (tsEvent_time_mono g (Nat.le_succ j)).trans hT2.2.2
    have hdr := (hdrift u γ 𝔟 huE L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) h0 (h1.trans hsT) hmar).2.2.2.2.2.2.2 r hsr (W r)
      (hWr r hr).1 (by rw [← hd0]; exact (hWr r hr).2)
    have hb2 := cleanPrim_b2 hu1 hε0 hε
    have hLam : 0 ≤ C₂ * ((((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^
          (2 / 3 : ℝ) + (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) +
        (1 + Real.log u) / u) :=
      mul_nonneg hC₂.le (add_nonneg (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
        (div_nonneg (by linarith) hu0.le))
    have key := cleanPrim_invBr E u γ m.im ρ ((rootPath E γ ρ m g ω j).getD 0)
      (gridX g γ j ω, gridTime g j) (hWr r hr).1 (v := g.stepVarN γ j)
      (Δ := gridTime g (j + 1) - gridTime g j) hLam hγ (tsEvent_stepVar g hγ.le j).2.1 (hΔ j)
      hdr w
    have hle : C₂ * ((((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^
          (2 / 3 : ℝ) + (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) +
          (1 + Real.log u) / u) * (gridTime g (j + 1) - gridTime g j) * ∑ p, ‖w p‖ ^ 2 ≤
        κi r j * ∑ p, ‖w p‖ ^ 2 := by
      rw [hκ]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hΔ j))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [mul_comm 3 C₂, mul_assoc C₂ 3]
      exact mul_le_mul_of_nonneg_left (by linarith [hb2.1, hb2.2]) hC₂.le
    simp only [hBi, hKv r j _ ω hG, hWc]
    exact ⟨key.1.trans hle, key.2.trans hle⟩
  have hsi : ∀ r, ∑ j ∈ Finset.range n, κi r j ≤ u ^ (-(2 / 5 : ℝ)) := by
    intro r
    have e : ∑ j ∈ Finset.range n, κi r j = 3 * C₂ * u ^ (-(3 / 5 : ℝ)) *
        ∑ j ∈ Finset.range n, (if r - 1 ≤ gridTime g j ∧ gridTime g (j + 1) ≤ r then
          gridTime g (j + 1) - gridTime g j else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hκi, mul_ite, mul_zero]
    rw [e]
    exact (mul_le_of_le_one_right hlam (cleanPrim_clamp g r)).trans h3C
  -- the powers
  have hbp : ∀ k, 1 ≤ k → k < jmax → ∀ ω : GridSpace (Site L) n Ωs, ∀ j < n,
      ∀ w : Site L → ℂ,
      g.stepVarN γ j * ∑ y, ∑ p, ‖(Bp k j y ω *ᵥ w) p‖ ^ 2 ≤
        4 * (Cj k ^ 2 * u ^ (-(3 / 5 : ℝ))) * (gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN γ j * ∑ y, ∑ p, ‖((Bp k j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        4 * (Cj k ^ 2 * u ^ (-(3 / 5 : ℝ))) * (gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2 := by
    intro k hk1 hkj ω j _ w
    have hkm : k ∈ Finset.Ico 1 jmax := Finset.mem_Ico.2 ⟨hk1, hkj⟩
    have hκ : 0 ≤ 4 * (Cj k ^ 2 * u ^ (-(3 / 5 : ℝ))) *
        (gridTime g (j + 1) - gridTime g j) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) h35)) (hΔ j)
    by_cases hG : EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T' j
    swap
    · simp only [hpz k hkm j _ ω hG, conjTranspose_zero]
      exact ⟨hzero j w _ hκ, hzero j w _ hκ⟩
    have hT2 := hG.2
    rw [hT'] at hT2
    obtain ⟨h0, h1, hmar, hε0, hε⟩ := cleanPrim_node hc hu0 h hstop g hg hG.1
    have hp := hpow u γ 𝔟 huP L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) h0 (h1.trans hsT) hmar
      ((Real.exp_le_exp.2 (neg_le_neg hT2)).trans hexp) (hε.trans h90) k hk1
    have key := cleanPrim_diag (M := fun y => comparisonStep_lin (comparisonNode_fn E u γ m.im ρ
        (fun d => diagonal (d.Qd ^ k *ᵥ fun _ => 1)) ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j) y)
      (fun y a b hab => cleanPrim_lin_diag E u γ m.im ρ (fun d => d.Qd ^ k *ᵥ fun _ => 1)
        _ _ y a b hab)
      (c := fun _ => (1 : ℂ)) (fun _ => by rw [norm_one]; norm_num) (v := g.stepVarN γ j)
      (β := remVar γ (gridTime g j)) (Δ := gridTime g (j + 1) - gridTime g j)
      (lam := Cj k ^ 2 * u ^ (-(3 / 5 : ℝ))) (tsEvent_stepVar g hγ.le j).1
      (mul_nonneg hγ.le (Real.exp_pos _).le) (tsEvent_stepVar g hγ.le j).2.1 (hΔ j)
      (fun p => by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) ((hp p).trans ?_)
        · rw [cleanPrim_noise]
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have e : ∀ t : ℝ, 0 ≤ t → (t ^ (1 / 3 : ℝ)) ^ 2 = t ^ (2 / 3 : ℝ) := fun t ht => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
          norm_num
        exact (e _ hε0).trans_le (cleanPrim_b2 hu1 hε0 hε).1) w
    simp only [diagonal_one, Matrix.mul_one] at key
    simp only [hpv k hkm j _ ω hG]
    exact key
  have hsp : ∀ k, k < jmax → ∑ j ∈ Finset.range n,
      4 * (Cj k ^ 2 * u ^ (-(3 / 5 : ℝ))) * (gridTime g (j + 1) - gridTime g j) ≤
        u ^ (-(2 / 5 : ℝ)) := by
    intro k hkj
    have h1 : Cj k ^ 2 ≤ S := hS ▸ Finset.single_le_sum (f := fun k => Cj k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hkj)
    refine cleanPrim_sum (lam := 4 * (Cj k ^ 2 * u ^ (-(3 / 5 : ℝ)))) hu0 hK
      (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) h35)) ?_ g hTl
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h35
  have hSi : ∀ r ∈ R, ∃ Bad : Set (GridSpace (Site L) n Ωs),
      (gridMeasure P).real Bad ≤ u ^ (-(DS + 2)) ∧ ∀ ω ∉ Bad, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n →
        opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • Bi r i y ω) ≤ 𝔟 ^ (-(dExp / 100)) := fun r hr =>
    hW u γ 𝔟 huW hγ h𝔟1 h𝔟u L hL n Ωs P g (Bi r) (hmi r) (κi r) (hsi r)
      (fun ω j hj w => (hbi r (hR0 r hr) ω j hj w).1)
      (fun ω j hj w => (hbi r (hR0 r hr) ω j hj w).2)
  have hSp : ∀ k ∈ Finset.Ico 1 jmax, ∃ Bad : Set (GridSpace (Site L) n Ωs),
      (gridMeasure P).real Bad ≤ u ^ (-(DS + 2)) ∧ ∀ ω ∉ Bad, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n →
        opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • Bp k i y ω) ≤ 𝔟 ^ (-(dExp / 100)) := fun k hk => by
    rw [Finset.mem_Ico] at hk
    exact hW u γ 𝔟 huW hγ h𝔟1 h𝔟u L hL n Ωs P g (Bp k)
      (hmp k (Finset.mem_Ico.2 hk)) _ (hsp k hk.2)
      (fun ω j hj w => (hbp k hk.1 hk.2 ω j hj w).1)
      (fun ω j hj w => (hbp k hk.1 hk.2 ω j hj w).2)
  choose! Si hSiP hSiG using hSi
  choose! Sp hSpP hSpG using hSp
  have : IsProbabilityMeasure (stdGauss (Site L)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure
    infer_instance
  refine le_trans (measureReal_mono (show _ ⊆ (⋃ r ∈ R, Si r) ∪ (⋃ k ∈ Finset.Ico 1 jmax, Sp k)
    from fun ω hω => ?_) (measure_ne_top _ _)) ?_
  swap
  · have h1 := measureReal_union_le (μ := gridMeasure (ι := Site L) P) (⋃ r ∈ R, Si r)
      (⋃ k ∈ Finset.Ico 1 jmax, Sp k)
    have h2 := (measureReal_biUnion_finset_le (μ := gridMeasure (ι := Site L) P) R Si).trans
      (Finset.sum_le_sum hSiP)
    have h3 := (measureReal_biUnion_finset_le (μ := gridMeasure (ι := Site L) P)
      (Finset.Ico 1 jmax) Sp).trans (Finset.sum_le_sum hSpP)
    rw [Finset.sum_const, nsmul_eq_mul] at h2 h3
    have h4 : ((Finset.Ico 1 jmax).card : ℝ) ≤ jmax := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le jmax 1
    have h5 : (R.card : ℝ) + (Finset.Ico 1 jmax).card ≤ u ^ 2 := by
      have h6 : 2 * u ≤ u ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hu2 hu0.le
      linarith
    have h7 : u ^ 2 * u ^ (-(DS + 2)) = u ^ (-DS) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring
    have h8 := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hu0.le (-(DS + 2)))
    rw [add_mul, h7] at h8
    linarith
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨hlt, hfail⟩ := hω
  have hnodes := (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hlt
  have hnode : ∀ k₁ k₂ : ℕ, k₂ ≤ n → ∀ i ∈ Finset.Ico k₁ k₂, EdgeNode E u γ 𝔟 c ρ m g ω i :=
    fun k₁ k₂ hkn i hi => by
      rw [Finset.mem_Ico] at hi
      exact hnodes i (by omega)
  have hD : ∀ i, EdgeNode E u γ 𝔟 c ρ m g ω i → ∀ a b : Site L,
      DifferentiableAt ℝ (fun Z => comparisonNode_fn E u γ m.im ρ
        (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
        ((rootPath E γ ρ m g ω i).getD 0) (Z, gridTime g i) a b) (gridX g γ i ω) := by
    intro i hi a b
    obtain ⟨h0, h4, hmar, -⟩ := cleanPrim_node hc hu0 h hstop g hg hi
    exact hdiff u γ 𝔟 huD L E m h (gridX g γ i ω, gridTime g i) _ h0 (h4.trans hsT) hmar _ hXK
      a b
  refine hfail ⟨fun r hr k₁ k₂ hk hkn hs hr1 hr2 => ?_,
    fun j hj1 hj2 k₁ k₂ hk hkn hs => ?_⟩
  · have hrR : r ∈ R := by
      rw [hR, Finset.mem_insert, Finset.mem_image]
      rcases hr with rfl | ⟨⟨q, rfl⟩, h3, h4⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, Finset.mem_Icc.2 ⟨Int.ceil_le.2 h3, Int.le_floor.2 h4⟩, rfl⟩
    have hG : ∀ i ∈ Finset.Ico k₁ k₂, EdgeNode E u γ 𝔟 c ρ m g ω i ∧ T r i := fun i hi => by
      refine ⟨hnode k₁ k₂ hkn i hi, ?_⟩
      rw [Finset.mem_Ico] at hi
      rw [hT]
      have h3 := tsEvent_time_mono g hi.1
      exact ⟨hs.trans h3, hr1.trans h3, (tsEvent_time_mono g (Nat.succ_le_of_lt hi.2)).trans hr2⟩
    refine le_of_eq_of_le (congrArg opNorm (cleanPrim_reg g γ _ _ ω k₁ k₂
      (fun i y => Bi r i y ω) ?_ ?_)) (hSiG r hrR ω (h1 r hrR) k₁ k₂ hk hkn)
    · intro i hi
      have h3 := (hG i hi).2
      rw [hT] at h3
      exact cleanPrim_good hc h hexp g (hG i hi).1 h3.1
    · intro i hi y
      have e : Bi r i y ω = Wc r * comparisonStep_lin (comparisonNode_fn E u γ m.im ρ
          (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
          ((rootPath E γ ρ m g ω i).getD 0)) (gridX g γ i ω, gridTime g i) y * Wc r := by
        simp only [hBi, hKv r i y ω (hG i hi)]
      rw [e, hWc, hWd, hd0]
      exact cleanPrim_fdK E u γ m.im ρ (gridTime g i) _ _ _ _ (hD i (hG i hi).1)
  · have hG : ∀ i ∈ Finset.Ico k₁ k₂, EdgeNode E u γ 𝔟 c ρ m g ω i ∧ T' i := fun i hi => by
      refine ⟨hnode k₁ k₂ hkn i hi, ?_⟩
      rw [Finset.mem_Ico] at hi
      rw [hT']
      exact hs.trans (tsEvent_time_mono g hi.1)
    have hjm : j ∈ Finset.Ico 1 jmax := Finset.mem_Ico.2 ⟨hj1, hj2⟩
    refine le_of_eq_of_le (congrArg opNorm (cleanPrim_reg g γ _ _ ω k₁ k₂
      (fun i y => Bp j i y ω) ?_ ?_)) (hSpG j hjm ω (h2 j hjm) k₁ k₂ hk hkn)
    · intro i hi
      have h3 := (hG i hi).2
      rw [hT'] at h3
      exact cleanPrim_good hc h hexp g (hG i hi).1 h3
    · intro i hi y
      have e : Bp j i y ω = comparisonStep_lin (comparisonNode_fn E u γ m.im ρ
          (fun d => diagonal (d.Qd ^ j *ᵥ fun _ => 1))
          ((rootPath E γ ρ m g ω i).getD 0)) (gridX g γ i ω, gridTime g i) y :=
        hpv j hjm i y ω (hG i hi)
      rw [e]
      exact cleanPrim_fdP E u γ m.im ρ (gridTime g i) j _ _ y

/-! ### The clean tests -/

/-- The draw bounds and the second-order sums of `Q`, `𝒫^♮` and `diag(𝒬^j1)` on `[s₀/2, s₀]` (§17.4)
fail before the stop with probability at most `u^{−D_*}`. -/
theorem edgeCleanTests_prob (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ → ∀ jmax : ℕ,
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ω ∉ cleanTests E u γ 𝔟 c ρ jmax m g} ≤ u ^ (-DS) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ jmax
  obtain ⟨uF, hF⟩ := cleanPrim_frame c C Ab B₀ hc hC hAb
  obtain ⟨uM, hmeas⟩ := edgeProc_measurable c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  obtain ⟨C₁, A₁, uP, hC₁, hA₁, hcaps⟩ := edgeNode_powCaps c C Ab B₀ aρ hc hC hAb hB₀ haρ jmax
  refine ⟨2 * A₁ + 13 + DS, max uF (max uM (max uP (max (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ))
    (16 * C₁ ^ 2 * (jmax + 2))))), fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g hg hmesh => ?_⟩
  intro ρ
  simp only [max_le_iff] at hu
  obtain ⟨huF, huM, huP, huN, huK⟩ := hu
  obtain ⟨hu8, -, -, hsT, -, hstop⟩ := hF u γ 𝔟 huF L E m h
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu8
  have hu1 : 1 ≤ u := le_trans (by norm_num) hu8
  have hγ : 0 < γ := h.base.1
  have hγu : γ * u ≤ 1 := h.base.2.1
  have hTl : g.time (Fin.last n) ≤ Real.log u := hg.le.trans hsT
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hγV : u ^ 63 ≤ γ * V := by
    rw [hV]
    exact h.base.2.2.2.2.2.2.1
  have huγ : u ≤ 1 / γ := (le_div_iff₀ hγ).2 (by rwa [mul_comm])
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le hu1) hγu
  have h1V : 1 / γ ≤ V := by
    rw [div_le_iff₀ hγ, mul_comm]
    exact (one_le_pow₀ hu1).trans hγV
  have huV : u ≤ V := huγ.trans h1V
  have hVpos : 0 < V := hu0.trans_le huV
  have hV0 : 0 ≤ V := hVpos.le
  have : IsProbabilityMeasure (stdGauss (Site L)) := by
    unfold stdGauss
    infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure
    infer_instance
  -- the draws
  obtain ⟨D, hDd⟩ : ∃ D : Set (GridSpace (Site L) n Ωs), D = {ω | ∃ i, 0 ≤ i ∧ i < n ∧ i < n ∧
      ∃ y, g.stepVarN γ i ^ (-(1 / 12 : ℝ)) < |drawAt ω i y|} := ⟨_, rfl⟩
  have hD : (gridMeasure P).real D ≤ u ^ (-DS) / 12 := by
    have h1 := stb_rate_draw (l := L) g (𝔪 := 1 / γ) (DS := DS) (Ag := 2 * A₁ + 13 + DS)
      (hu1.trans huγ) (huN.trans (huγ.trans (le_self_pow₀ (hu1.trans huγ) two_ne_zero)))
      (by rw [← hV]; exact h1V) hmesh (by linarith) hDS.le 0 n
    rw [one_div_one_div] at h1
    rw [hDd]
    refine (cleanPrim_jfb (condDraw_test P g hγ 0 n) ?_).trans (h1.trans ?_)
    · exact mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    · refine div_le_div_of_nonneg_right ?_ (by norm_num)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hu0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _) (Real.rpow_le_rpow hu0.le huγ hDS.le)
  -- the second-order sums
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Prop, T = fun j => dExp * Real.log 𝔟 / 2 ≤ gridTime g j :=
    ⟨_, rfl⟩
  have hmesh0 : 0 ≤ g.mesh :=
    le_trans (sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ 0))) (stb_step_le_mesh g 0)
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * V ^ A₁ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ mul_nonneg (by linarith) (Real.rpow_nonneg hV0 _)
  obtain ⟨σ₂, hσ⟩ : ∃ σ₂, σ₂ = γ * Real.sqrt g.mesh * V * K := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = V ^ (-(4 : ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hVpos _
  choose H hHm hHg hHz using fun t : Fin (cleanObs (l := L) jmax).length × Site L × Site L =>
    cleanPrim_coefQ (Ωs := Ωs) E u γ 𝔟 c ρ m g ((cleanObs jmax).get t.1) T t.2.1 t.2.2
      (fun j => (hmeas u γ 𝔟 huM L E m h n Ωs g hTl _
        (Or.inr (List.get_mem (cleanObs jmax) t.1)) j).2 t.2.1 t.2.2)
  have hentry : ∀ t j (ω : GridSpace (Site L) n Ωs) y y', ‖H t j ω y y'‖ ≤ K := by
    intro t j ω y y'
    by_cases hG : EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T j
    swap
    · rw [hHz t j ω hG, Matrix.zero_apply, norm_zero]
      exact hK0
    obtain ⟨h0, h1, hmar, -⟩ := cleanPrim_node hc hu0 h hstop g hg hG.1
    have hp := hcaps u γ 𝔟 huP L E m h (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) h0 (h1.trans hsT) hmar _
      (List.get_mem (cleanObs jmax) t.1) t.2.1 t.2.2
    have hrad : 0 < 1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁) := by
      have hC0 : 0 < C₁ := by linarith
      rw [← hV]
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos hVpos _)
    have h2 := tsEvent_quad_le (tsEvent_W (gridX g γ j ω, gridTime g j)
      (1 / C₁ * ((L : ℝ) ^ 2) ^ (-A₁))).1 hp.1 (p := (gridX g γ j ω, gridTime g j))
      (by simpa using hrad) y y'
    simp only [(hHg t j ω hG).2, comparisonStep_quad, of_apply]
    exact h2.trans (hp.2.trans_eq (by rw [hK, hV]))
  obtain ⟨Bt, hBt⟩ : ∃ Bt : Fin (cleanObs (l := L) jmax).length × Site L × Site L →
      Set (GridSpace (Site L) n Ωs), Bt = fun t => {ω | ∃ k₁ k₂ : ℕ, 0 ≤ k₁ ∧ k₁ ≤ k₂ ∧
        k₂ ≤ min (0 + n) n ∧ r ≤ ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (H t i ω *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) - (H t i ω).trace)‖} := ⟨_, rfl⟩
  have hchaos : ∀ t, (gridMeasure P).real (Bt t) ≤ 8 * σ₂ ^ 2 / r ^ 2 := by
    intro t
    rw [hBt]
    refine cleanPrim_jfb (condChaos_test P g hγ hr0 0 (H t) (hHm t) (fun _ => n)
      (fun _ => MeasurableSet.const _) fun ω => ?_)
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    have h1 : ∀ j, ∑ y : Site L, ∑ y' : Site L, ‖H t j ω y y'‖ ^ 2 ≤ V ^ 2 * K ^ 2 := by
      intro j
      have h2 : ∑ y : Site L, ∑ y' : Site L, ‖H t j ω y y'‖ ^ 2 ≤
          ∑ _y : Site L, ∑ _y' : Site L, K ^ 2 :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hentry t j ω y y') 2
      refine h2.trans_eq ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
        tsEvent_card, ← hV]
      ring
    have h3 : ∀ j, g.stepVarN γ j ^ 2 * ∑ y : Site L, ∑ y' : Site L, ‖H t j ω y y'‖ ^ 2 ≤
        γ * g.mesh * (V ^ 2 * K ^ 2) * g.stepVarN γ j := by
      intro j
      have hv0 := (tsEvent_stepVar g hγ.le j).1
      have hv := stb_stepVar_mesh g hγ.le j
      calc g.stepVarN γ j ^ 2 * ∑ y : Site L, ∑ y' : Site L, ‖H t j ω y y'‖ ^ 2
          ≤ (γ * g.mesh * g.stepVarN γ j) * (V ^ 2 * K ^ 2) :=
            mul_le_mul (by rw [sq]; exact mul_le_mul_of_nonneg_right hv hv0) (h1 j)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (mul_nonneg hγ.le hmesh0) hv0)
        _ = γ * g.mesh * (V ^ 2 * K ^ 2) * g.stepVarN γ j := by ring
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (stb_sum_stepVar g hγ.le _ _)
      (mul_nonneg (mul_nonneg hγ.le hmesh0)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).trans_eq ?_
    rw [hσ, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hmesh0]
    ring
  have hrate : (jmax + 2) * V ^ 2 * (8 * σ₂ ^ 2 / r ^ 2) ≤ u ^ (-DS) / 2 := by
    have e2 : V ^ (12 + 2 * A₁) = V ^ 12 * (V ^ A₁) ^ 2 := by
      rw [Real.rpow_add hVpos, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show 2 * A₁ = A₁ * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hV0,
        Real.rpow_natCast]
    have e3 : r ^ 2 = (V ^ 8)⁻¹ := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hV0,
        show -(4 : ℝ) * ((2 : ℕ) : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hV0,
        Real.rpow_natCast]
    have e1 : (jmax + 2) * V ^ 2 * (8 * σ₂ ^ 2 / r ^ 2) =
        8 * C₁ ^ 2 * (jmax + 2) * γ ^ 2 * (g.mesh * V ^ (12 + 2 * A₁)) := by
      rw [e2, e3, hσ, hK, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hmesh0, div_inv_eq_mul, mul_pow]
      ring
    have h2 : g.mesh * V ^ (12 + 2 * A₁) ≤ V⁻¹ * u ^ (-DS) := by
      have h3 : g.mesh ≤ V ^ (-(2 * A₁ + 13 + DS)) := by
        rw [hV]
        exact hmesh
      calc g.mesh * V ^ (12 + 2 * A₁)
          ≤ V ^ (-(2 * A₁ + 13 + DS)) * V ^ (12 + 2 * A₁) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hV0 _)
        _ = V⁻¹ * V ^ (-DS) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hVpos, ← Real.rpow_add hVpos]
            congr 1
            ring
        _ ≤ V⁻¹ * u ^ (-DS) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu0 huV (by linarith))
              (inv_nonneg.2 hV0)
    have h4 : 8 * C₁ ^ 2 * (jmax + 2) * V⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hVpos]
      linarith [huK.trans huV]
    have h5 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
    have h6 : 0 ≤ 8 * C₁ ^ 2 * (jmax + 2) := by positivity
    rw [e1]
    calc 8 * C₁ ^ 2 * (jmax + 2) * γ ^ 2 * (g.mesh * V ^ (12 + 2 * A₁))
        ≤ 8 * C₁ ^ 2 * (jmax + 2) * 1 * (V⁻¹ * u ^ (-DS)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 h6) h2
            (mul_nonneg hmesh0 (Real.rpow_nonneg hV0 _)) (mul_nonneg h6 zero_le_one)
      _ = 8 * C₁ ^ 2 * (jmax + 2) * V⁻¹ * u ^ (-DS) := by ring
      _ ≤ 1 / 2 * u ^ (-DS) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-DS) / 2 := by ring
  have hcard : (Fintype.card (Fin (cleanObs (l := L) jmax).length × Site L × Site L) : ℝ) ≤
      (jmax + 2) * V ^ 2 := by
    have hlen : ((cleanObs (l := L) jmax).length : ℝ) ≤ jmax + 2 := by
      have h1 : (cleanObs (l := L) jmax).length ≤ jmax + 2 := by
        simp only [cleanObs, List.length_append, List.length_cons, List.length_nil,
          List.length_map, List.length_range]
        omega
      exact_mod_cast h1
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [tsEvent_card, ← hV, ← sq]
    exact mul_le_mul_of_nonneg_right hlen (sq_nonneg _)
  refine le_trans (measureReal_mono (show _ ⊆ D ∪ ⋃ t, Bt t from fun ω hω => ?_)
    (measure_ne_top _ _)) ?_
  swap
  · have h1 := measureReal_union_le (μ := gridMeasure (ι := Site L) P) D (⋃ t, Bt t)
    have h2 := (measureReal_iUnion_fintype_le (μ := gridMeasure (ι := Site L) P) Bt).trans
      (Finset.sum_le_sum fun t _ => hchaos t)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right hcard
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg σ₂)) (sq_nonneg r))
    have h4 : 0 ≤ u ^ (-DS) := Real.rpow_nonneg hu0.le _
    linarith
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨hlt, hfail⟩ := hω
  have hnodes := (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hlt
  refine hfail ⟨fun i hi y => ?_, fun X hX k₁ k₂ hk hkn hs a a' => ?_⟩
  · refine le_of_not_gt fun hy => h1 ?_
    rw [hDd]
    exact ⟨i, Nat.zero_le _, hi, hi, y, hy⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hX
  have hG : ∀ j ∈ Finset.Ico k₁ k₂, EdgeNode E u γ 𝔟 c ρ m g ω j ∧ T j := fun j hj => by
    rw [Finset.mem_Ico] at hj
    refine ⟨hnodes j (by omega), ?_⟩
    rw [hT]
    exact hs.trans (tsEvent_time_mono g hj.1)
  have h3 : ¬ r ≤ ‖∑ j ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ j / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω j y : ℝ) : ℂ)) ⬝ᵥ
        (H (i, a, a') j ω *ᵥ fun y => ((drawAt ω j y : ℝ) : ℂ)) - (H (i, a, a') j ω).trace)‖ :=
    fun h => h2 (i, a, a') (by
      rw [hBt]
      exact ⟨k₁, k₂, Nat.zero_le _, hk, by omega, h⟩)
  have e : ∀ j ∈ Finset.Ico k₁ k₂, H (i, a, a') j ω =
      comparisonStep_quadProc E u γ c ρ m g ((cleanObs jmax).get i) j a a' ω := fun j hj =>
    (hHg (i, a, a') j ω (hG j hj)).1
  have e' := Finset.sum_congr rfl (s₂ := Finset.Ico k₁ k₂) fun j hj =>
    show ((g.stepVarN γ j / 2 : ℝ) : ℂ) * ((fun y => ((drawAt ω j y : ℝ) : ℂ)) ⬝ᵥ
        (H (i, a, a') j ω *ᵥ fun y => ((drawAt ω j y : ℝ) : ℂ)) - (H (i, a, a') j ω).trace) =
      ((g.stepVarN γ j / 2 : ℝ) : ℂ) * ((fun y => ((drawAt ω j y : ℝ) : ℂ)) ⬝ᵥ
        (comparisonStep_quadProc E u γ c ρ m g ((cleanObs jmax).get i) j a a' ω *ᵥ
          fun y => ((drawAt ω j y : ℝ) : ℂ)) -
        (comparisonStep_quadProc E u γ c ρ m g ((cleanObs jmax).get i) j a a' ω).trace) by
      rw [e j hj]
  rw [e', hr, hV] at h3
  exact le_of_not_ge h3

end AndersonEdge
