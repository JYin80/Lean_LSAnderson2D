module

public import Anderson2D.Stage.DisplacementPath
public import Anderson2D.Stage.DisplacementClaim
public import Anderson2D.Stage.DisplacementDrift
public import Anderson2D.Stage.DisplacementStart
public import Anderson2D.Stage.StepTestBound
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.ProcessJoin
public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Stage.RowNode
public import Anderson2D.Stage.RowBarrier
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Flow.RootField
public import Anderson2D.Evol.TypicalImproveSteps
public import Anderson2D.Spatial.Compact
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# The displacement line over a frame

(14.10) [wa:displacement] of §14.4 of Proposition 8 [wa:prop] over the frame record: the claim at
a node, the join, the tests of a stage (the maxima of the martingale primitives and of the
second-order chaos of the moments `V_j`, `j ≤ n₀`, at the nodes where the bounds (14.2)
[wa:ordinary] hold) with the integrated recursion on their intersection, and the displacement line
along a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Elementary facts -/

/-- `𝔪^{1/A_b} ≤ 𝔟` from `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem displacement_base {𝔪 𝔟 Ab : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (hAb : 1 ≤ Ab)
    (h : 𝔪 ≤ 𝔟 ^ Ab) : 𝔪 ^ Ab⁻¹ ≤ 𝔟 := by
  have hA : 0 < Ab := by linarith
  calc 𝔪 ^ Ab⁻¹ ≤ (𝔟 ^ Ab) ^ Ab⁻¹ := Real.rpow_le_rpow h𝔪.le h (by positivity)
    _ = 𝔟 := by rw [← Real.rpow_mul h𝔟.le, mul_inv_cancel₀ hA.ne', Real.rpow_one]

/-- `𝒞` is symmetric at a positive solution. -/
private theorem displacement_symm {d : RespData l} (hd : RootState d) (x z : Site l) :
    d.C z x = d.C x z := by
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  have hs : d.G z x = d.G x z := by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  simp only [RespData.C, of_apply, hs]
  ring

/-! ### The claim at a node of the bundle -/

/-- §14.4 of Proposition 8 [wa:prop], the claim at a state with the bounds (14.2) [wa:ordinary]:
from the two consequences of the form comparison, (14.5) [wa:power] and the claim. -/
theorem displacement_node (c₀ C₀ cf Cf CP Ab : ℝ) (hc₀ : 0 < c₀) (hcf : 0 < cf)
    (hCf : 0 < Cf) (hCP : 0 < CP) (hAb : 1 ≤ Ab) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ K₀ η₁ 𝔪₀ : ℝ, 1 ≤ K₀ ∧ 0 < η₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 →
    𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) →
    ∀ (E : ℝ) (m : ℂ), FreeRoot l E (1 / 𝔪) m → c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) →
      FrameSymbol l 𝔪 E m cf Cf →
    ∀ (s Λ A B C Δ : ℝ) (d : RespData l), RootState d → d.m = 1 / (1 / 𝔪 * m.im) →
      d.β = m.im ^ 2 * remVar (1 / 𝔪) s → dExp * Real.log 𝔟 ≤ s → s ≤ 60 * Real.log 𝔪 →
      0 ≤ Δ → Δ ≤ η₁ →
      let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      Ordinary d d₀ (d₀.β / d₀.m) s m 𝔟 Λ A B CP C Δ →
    ∀ R : ℝ, 1 ≤ R → (∀ x, displacementDrift_V R 1 d x ≤ K₀) →
      ∀ x, displacementDrift_V R n₀ d x ≤ 1 / 32 * ((n₀ : ℝ) ^ 2 * K₀) := by
  obtain ⟨Ct, 𝔪₁, hCt, hfree⟩ := displacementFree_freeTail c₀ cf Cf hc₀ hcf hCf
  obtain ⟨Ke, 𝔪₂, hKe, hen⟩ := displacementFree_cutoffEnergy c₀ cf Cf hc₀ hcf hCf
  obtain ⟨n₀, hn₀, K₀, η₀, hK₀, hη₀, hcl⟩ := displacementClaim_claim CP Ab Ke Ct hCP hAb hKe hCt
  obtain ⟨𝔪₃, hpf⟩ := wa_power_frame Ab hAb
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 2 ≤ (𝔪 ^ Ab⁻¹) ^ dExp ∧
      C₀ * (2 + Real.log 𝔪) ≤ (𝔪 ^ Ab⁻¹) ^ dExp ∧ 4 / c₀ ^ 3 ≤ 𝔪 ^ 2 ∧ 2 ≤ 𝔪 := by
    have hd : 0 < Ab⁻¹ * dExp := mul_pos (by positivity) (by norm_num [dExp])
    have h1 : Tendsto (fun 𝔪 : ℝ => 𝔪 ^ (Ab⁻¹ * dExp)) atTop atTop := tendsto_rpow_atTop hd
    have h2 : (fun 𝔪 : ℝ => C₀ * (2 + Real.log 𝔪)) =o[atTop] fun 𝔪 => 𝔪 ^ (Ab⁻¹ * dExp) := by
      refine Asymptotics.IsLittleO.const_mul_left (Asymptotics.IsLittleO.add ?_ ?_) _
      · exact Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp h1))
      · exact isLittleO_log_rpow_atTop hd
    filter_upwards [h1.eventually_ge_atTop 2, h2.bound one_pos,
      (tendsto_pow_atTop (two_ne_zero)).eventually_ge_atTop (4 / c₀ ^ 3), eventually_ge_atTop 2]
      with 𝔪 a1 a2 a3 a4
    have h0 : 0 ≤ 𝔪 := by linarith
    rw [← Real.rpow_mul h0]
    refine ⟨a1, ?_, a3, a4⟩
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0 _)] at a2
    exact (le_abs_self _).trans a2
  obtain ⟨𝔪₄, h𝔪₄⟩ := eventually_atTop.1 hev
  refine ⟨n₀, hn₀, K₀, min η₀ (1 / 2), max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄), hK₀,
    lt_min hη₀ (by norm_num), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ hl E m hm hcY hYC hsym s Λ A B C Δ d hd hdm hdβ hs₀ hs60 hΔ0 hΔ d₀
    hord R hR hV
  have h𝔪1 : 𝔪₁ ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪2 : 𝔪₂ ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪3 : 𝔪₃ ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
  obtain ⟨g1, g2, g3, g4⟩ := h𝔪₄ 𝔪 (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hcY
  have hb := displacement_base h𝔪0 h𝔟 hAb h𝔪𝔟
  have h𝔟d : (𝔪 ^ Ab⁻¹) ^ dExp ≤ Real.exp s := by
    calc (𝔪 ^ Ab⁻¹) ^ dExp ≤ 𝔟 ^ dExp :=
          Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hb (by norm_num [dExp])
      _ = Real.exp (dExp * Real.log 𝔟) := by rw [Real.rpow_def_of_pos h𝔟, mul_comm]
      _ ≤ _ := Real.exp_le_exp.2 hs₀
  have hΔ1 : Δ ≤ 1 / 2 := hΔ.trans (min_le_right _ _)
  have hΔ2 : Δ ≤ η₀ := hΔ.trans (min_le_left _ _)
  obtain ⟨o1, o2, o3, -, -, -, -, -, -, -, -, o12⟩ := hord
  obtain ⟨hP, hrow, hrev, -, hmass, -, -⟩ := field_markov d hd
  have hy := rowNode_y hY0 o1
  have hcs : d₀.β / d₀.m * Real.exp (-s) = d.h := by
    rw [RespData.h, hdm, hdβ]
    simp only [d₀, clData, remVar, neg_zero, Real.exp_zero]
    field_simp
  have hh : 0 < d.h := div_pos hd.1 hd.2.1
  have hN : displacementFree_Node l 𝔪 E m s Δ d := by
    refine ⟨hmass, hP, hrow, hrev, hcs.symm, fun x => ?_, o2, o3⟩
    have h1 := abs_le.1 (hy x)
    rw [hcs, RespData.mass, mul_comm d.h]
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh.le⟩
  have h4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hl
  have hYs : m.im ≤ Real.exp s := (hYC.trans g2).trans h𝔟d
  have h2s : 2 ≤ Real.exp s := g1.trans h𝔟d
  have hV1 : ∀ x, ∑ z, d.P x z * rDist d R x z ^ (400 : ℕ) ≤ K₀ := fun x => by
    have := hV x
    rwa [displacementDrift_V, pow_one] at this
  refine hcl l d R hh hR hmass hP hrow hrev (fun f x => ?_) (fun U hU f => ?_)
    (fun o b hb' => ?_) hV1
  · -- (14.5) [wa:power] at `q = ⌈3.2·10¹⁵A_b⌉`
    have h𝔟1 : 1 ≤ 𝔟 := (Real.one_le_rpow (by linarith) (by positivity)).trans hb
    refine wa_power d hd CP (𝔟 ^ (-(dExp / 10000))) _ hCP.le (Real.rpow_nonneg h𝔟.le _)
      (hpf 𝔪 𝔟 h𝔪3 h𝔟 h𝔟2 h𝔪𝔟).1 (Nat.ceil_pos.2 (by positivity)) o12 (fun x => ?_) f x
    refine Real.le_sqrt_of_sq_le ?_
    have hq : (3.2e15 : ℝ) * Ab ≤ (⌈(3.2e15 : ℝ) * Ab⌉₊ : ℝ) := Nat.le_ceil _
    have e1 : (𝔟 ^ (-(dExp / 10000))) ^ ⌈(3.2e15 : ℝ) * Ab⌉₊ ≤ 𝔪 ^ (-(32 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
      calc 𝔟 ^ (-(dExp / 10000) * (⌈(3.2e15 : ℝ) * Ab⌉₊ : ℝ)) ≤ 𝔟 ^ (Ab * (-(32 : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le h𝔟1 ?_
            have : (dExp / 10000) * ((3.2e15 : ℝ) * Ab) = 32 * Ab := by norm_num [dExp]; ring
            have h5 : 0 < dExp / 10000 := by norm_num [dExp]
            nlinarith [mul_le_mul_of_nonneg_left hq h5.le]
        _ = (𝔟 ^ Ab) ^ (-(32 : ℝ)) := by rw [Real.rpow_mul h𝔟.le]
        _ ≤ 𝔪 ^ (-(32 : ℝ)) := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by norm_num)
    have e2 : ((𝔟 ^ (-(dExp / 10000))) ^ ⌈(3.2e15 : ℝ) * Ab⌉₊) ^ 2 ≤ (𝔪 ^ 64)⁻¹ := by
      refine (pow_le_pow_left₀ (pow_nonneg (Real.rpow_nonneg h𝔟.le _) _) e1 2).trans ?_
      rw [Real.rpow_neg h𝔪0.le, inv_pow, show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← pow_mul]
    refine e2.trans ?_
    have h1 := abs_le.1 (hy x)
    have hes : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 hs60).trans_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
    have hhl : c₀ ^ 3 * (𝔪 ^ 62)⁻¹ ≤ d.h := by
      have e3 : d.h = m.im ^ 3 * (𝔪 ^ 2)⁻¹ * Real.exp (-s) := by
        rw [RespData.h, hdm, hdβ, remVar]
        field_simp
      rw [e3, show (𝔪 ^ 62)⁻¹ = (𝔪 ^ 2)⁻¹ * (𝔪 ^ 60)⁻¹ by rw [← mul_inv, ← pow_add], ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₀.le hcY 3) (by positivity))
        hes (by positivity) (by positivity)
    have hy4 : 1 / 4 ≤ d.y x ^ 2 := by nlinarith
    have h6 : (𝔪 ^ 64)⁻¹ ≤ c₀ ^ 3 * (𝔪 ^ 62)⁻¹ * (1 / 4) := by
      rw [show (𝔪 ^ 64)⁻¹ = (𝔪 ^ 2)⁻¹ * (𝔪 ^ 62)⁻¹ by rw [← mul_inv, ← pow_add]]
      have h7 : (𝔪 ^ 2)⁻¹ ≤ c₀ ^ 3 * (1 / 4) := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        refine le_trans (le_of_eq ?_) g3
        field_simp
      calc (𝔪 ^ 2)⁻¹ * (𝔪 ^ 62)⁻¹ ≤ c₀ ^ 3 * (1 / 4) * (𝔪 ^ 62)⁻¹ :=
            mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = _ := by ring
    exact h6.trans (mul_le_mul hhl hy4 (by norm_num) hh.le)
  · refine (hfree 𝔪 h𝔪1 l h4 E m hm hcY hsym s Δ d hYs h2s hΔ0 hΔ1 hN U hU f).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCt.le) ?_
    exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hmass x).le (Real.rpow_nonneg (abs_nonneg _) _)) _
  · exact hen 𝔪 h𝔪2 l h4 E m hm hcY hsym s Δ d hYs h2s hΔ0 hΔ1 hN _
      (div_le_div_of_nonneg_right hR (Real.sqrt_nonneg _)) o b hb'

/-! ### The join -/

/-- §14.4 of Proposition 8 [wa:prop], the joins: under (15.5) [co:weighted] at a rate `q > 0` the
displacement line keeps its ratio up to `Cξ`. -/
theorem displacement_join (n₀ : ℕ) (KW q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (ξ A R : ℝ), RootState d →
      RootState d' → d'.m = d.m → d'.β = d.β → 1 ≤ R → ξ ≤ 1 →
      (∀ x, ∑ z, (1 + rDist d R x z) ^ (800 : ℕ) * d.P x z ≤ KW) →
      JumpWeighted' d.mass d d' ξ A q b R →
      ∀ K₀ θ : ℝ, 1 ≤ K₀ → DisplLine d R K₀ n₀ θ → DisplLine d' R K₀ n₀ (θ + C * ξ) := by
  obtain ⟨C, hC, h⟩ := displacementStart_join n₀ KW q b hq hb
  refine ⟨C, hC, fun l _ d d' ξ A R hd hd' hm hβ hR hξ hKW hJ K₀ θ hK₀ hθ j hj hjn x => ?_⟩
  obtain ⟨hP, hrow, -, -, hmass, -, -⟩ := field_markov d hd
  obtain ⟨-, hrow', -, -, hmass', -, -⟩ := field_markov d' hd'
  obtain ⟨⟨t₁, t₂, ht, ht₁, -, hY⟩, -, -⟩ := hJ
  have hY' : ∀ x, wNorm 2 d.mass
      (setWeight d q b R {x} *ᵥ (Stage.colY d' x - Stage.colY d x)) ≤ ξ :=
    fun x => (hY x).trans (by linarith)
  have hξ0 : 0 ≤ ξ := le_trans (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _) (hY' x)
  have h4 : ∀ x, ∑ z, (1 + rDist d R x z) ^ (400 : ℕ) * d.P x z ≤ KW := fun x => by
    refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (hP x z)).trans (hKW x)
    refine pow_le_pow_right₀ ?_ (by norm_num)
    have : 0 ≤ rDist d R x z :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  refine (h l d d' ξ R hd.2.1 (div_pos hd.1 hd.2.1) hm hβ hR hξ hmass hmass'
    (displacement_symm hd) (displacement_symm hd') hrow hrow' h4 hY' j hjn x).trans ?_
  have h1 := hθ j hj hjn x
  have h2 : 1 ≤ (j : ℝ) ^ 2 * K₀ := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ this) hK₀
  have h3 := le_mul_of_one_le_right (mul_nonneg hC.le hξ0) h2
  calc _ ≤ θ * (j : ℝ) ^ 2 * K₀ + C * ξ * ((j : ℝ) ^ 2 * K₀) := add_le_add h1 h3
    _ = _ := by ring

/-! ### The moment and the root field -/

/-- The row moment of order `800` in `r` units from the exponential row line of §14.5. -/
theorem displacement_moment {d : RespData l} (hd : RootState d)
    {𝔪 side DS R δ ζ b τ j₀ s κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hκδ : κ ≤ δ * ζ) (hτ : 0 ≤ τ)
    (h : RowLine d 𝔪 side DS R δ ζ b τ j₀ s 1) (x : Site l) :
    ∑ z, (1 + rDist d R x z) ^ (800 : ℕ) * d.P x z ≤ 2 ^ 800 * (1 + (κ ^ 800)⁻¹) := by
  obtain ⟨hP, hrow, -⟩ := field_markov d hd
  have hr : ∀ z, 0 ≤ rDist d R x z := fun z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR.le
  have hw : ∀ z, (κ * rDist d R x z) ^ 800 ≤ rowWt δ ζ b τ (rDist d R x z) ^ 2 := by
    intro z
    have h0 : 0 ≤ κ * rDist d R x z := mul_nonneg hκ.le (hr z)
    have h1 : κ * rDist d R x z ≤ δ * ζ * rDist d R x z := mul_le_mul_of_nonneg_right hκδ (hr z)
    have h2 : 1 ≤ rowH δ ζ b (rDist d R x z) ^ τ :=
      Real.one_le_rpow (Real.one_le_exp (Real.rpow_nonneg (h0.trans h1) _)) hτ
    have h3 : (κ * rDist d R x z) ^ 400 ≤ rowWt δ ζ b τ (rDist d R x z) :=
      (pow_le_pow_left₀ h0 h1 400).trans
        (le_mul_of_one_le_right (pow_nonneg (h0.trans h1) _) h2)
    calc (κ * rDist d R x z) ^ 800 = ((κ * rDist d R x z) ^ 400) ^ 2 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg h0 _) h3 2
  have hpt : ∀ z, (1 + rDist d R x z) ^ 800 ≤
      2 ^ 800 * (1 + (κ ^ 800)⁻¹ * rowWt δ ζ b τ (rDist d R x z) ^ 2) := by
    intro z
    have h1 : (1 + rDist d R x z) ^ 800 ≤ 2 ^ 800 * (1 + rDist d R x z ^ 800) := by
      rcases le_total (rDist d R x z) 1 with hle | hle
      · calc (1 + rDist d R x z) ^ 800 ≤ 2 ^ 800 :=
              pow_le_pow_left₀ (by linarith [hr z]) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity)
              (by linarith [pow_nonneg (hr z) 800])
      · calc (1 + rDist d R x z) ^ 800 ≤ (2 * rDist d R x z) ^ 800 :=
              pow_le_pow_left₀ (by linarith [hr z]) (by linarith) _
          _ = 2 ^ 800 * rDist d R x z ^ 800 := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : rDist d R x z ^ 800 = (κ ^ 800)⁻¹ * (κ * rDist d R x z) ^ 800 := by
      rw [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hκ.ne')]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [h2]
    have := mul_le_mul_of_nonneg_left (hw z) (inv_nonneg.2 (pow_nonneg hκ.le 800))
    linarith
  calc ∑ z, (1 + rDist d R x z) ^ 800 * d.P x z
      ≤ ∑ z, (2 ^ 800 * d.P x z +
          2 ^ 800 * (κ ^ 800)⁻¹ * (rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z)) :=
        Finset.sum_le_sum fun z _ => (mul_le_mul_of_nonneg_right (hpt z) (hP x z)).trans
          (le_of_eq (by ring))
    _ = 2 ^ 800 * 1 + 2 ^ 800 * (κ ^ 800)⁻¹ *
          ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrow x]
    _ ≤ 2 ^ 800 * 1 + 2 ^ 800 * (κ ^ 800)⁻¹ * 1 := by
        have := mul_le_mul_of_nonneg_left (h.2.1 x)
          (show 0 ≤ 2 ^ 800 * (κ ^ 800)⁻¹ by positivity)
        linarith
    _ = _ := by rw [mul_one, mul_one, mul_add, mul_one]

omit [NeZero l] in
/-- A root field within `Δ < 1` of `m/Y` is not the zero field of a failed continuation. -/
theorem displacement_isSome {o : Option (Site l → ℂ)} {m : ℂ} (hY : 0 < m.im) {Δ : ℝ}
    (hΔ : Δ < 1) (h : ∀ x, ‖(o.getD 0) x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ Δ) : o.isSome := by
  cases o with
  | some _ => rfl
  | none =>
    exfalso
    have h1 := h 0
    have h2 := Complex.abs_im_le_norm ((Option.none.getD (0 : Site l → ℂ)) 0 / (m.im : ℂ) -
      m / (m.im : ℂ))
    simp only [Option.getD_none, Pi.zero_apply, zero_div, zero_sub, Complex.neg_im,
      Complex.div_ofReal_im, div_self hY.ne', abs_neg, abs_one] at h1 h2
    linarith

/-! ### Caps of the derivatives of the moments along a base branch -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem displacementTests_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem displacementTests_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  have h := mul_le_mul hL1 (hfb q hq j hj) (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The cap of a sum. -/
private theorem displacementTests_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'}
    {T₁ T₂ : ℝ} (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem displacementTests_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := displacementTests_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem displacementTests_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t)
    {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv (𝕜 := ℝ) i t
  rw [show (fun t : ℝ => t⁻¹) = Inv.inv from rfl, h]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
    rw [e]
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  have hz0 : 0 ≤ t ^ (-1 - i : ℤ) := (zpow_pos ht0 _).le
  calc (i.factorial : ℝ) * t ^ (-1 - i : ℤ) ≤ 6 * δ⁻¹ ^ 4 :=
        mul_le_mul hf hz hz0 (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem displacementTests_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  have hK0 : 0 ≤ 36 * T ^ 3 * δ⁻¹ ^ 4 := by positivity
  refine ⟨hK0, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => displacementTests_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

end Caps

section CapsData

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The entries of `P^k` have caps `(8NK)^k` when those of `P` have caps `K`. -/
private theorem displacementTests_cap_mpow {U : Set E'} (hU : IsOpen U)
    {Pr : E' → Site l → Site l → ℝ} {K : ℝ}
    (hK : ∀ a b, branchStep_cap U (fun q => ((Pr q a b : ℝ) : ℂ)) K) (k : ℕ) (a b : Site l) :
    branchStep_cap U (fun q => ((((of (Pr q)) ^ k) a b : ℝ) : ℂ))
      ((8 * (Fintype.card (Site l) : ℝ) * K) ^ k) := by
  induction k generalizing b with
  | zero =>
    have h : branchStep_cap U (fun _ : E' => (((if a = b then 1 else 0 : ℝ)) : ℂ)) 1 :=
      be_cap_const (by split_ifs <;> simp)
    rw [pow_zero]
    refine displacementTests_cap_congr hU h fun q _ => ?_
    rw [pow_zero, Matrix.one_apply]
  | succ k ih =>
    have h1 : ∀ y ∈ (Finset.univ : Finset (Site l)), branchStep_cap U
        (fun q => ((((of (Pr q)) ^ k) a y : ℝ) : ℂ) * ((Pr q y b : ℝ) : ℂ))
        (8 * (8 * (Fintype.card (Site l) : ℝ) * K) ^ k * K) :=
      fun y _ => be_cap_mul hU (ih y) (hK y b)
    have h2 := displacementTests_cap_sum hU Finset.univ h1
    refine displacementTests_cap_congr hU (be_cap_mono h2 (le_of_eq ?_)) fun q _ => ?_
    · rw [Finset.card_univ, pow_succ]
      ring
    · rw [pow_succ, Matrix.mul_apply]
      push_cast
      rfl

/-- `𝒫_ab = β|G_ab|² y_b/y_a` when `𝔪`, `β`, `y_a` and `y_b` are positive. -/
private theorem displacementTests_P_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (a b : Site l) (ha : 0 < d.y a) (hb : 0 < d.y b) :
    d.P a b = d.β * ‖d.G a b‖ ^ 2 * d.y b * (d.y a)⁻¹ := by
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * ‖d.G a b‖ ^ 2 * d.y b := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [RespData.P, RespData.D, hC, RespData.mass, RespData.mass, RespData.h]
  have := hm.ne'
  have := hβ.ne'
  have := ha.ne'
  have := hb.ne'
  field_simp

/-- The caps of `𝒫` of the base data along a branch. -/
private theorem displacementTests_cap_P {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ ν U V T) {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (a b : Site l) :
    branchStep_cap U (fun q => (((baseData H0 E γ Y q (ν q)).P a b : ℝ) : ℂ))
      (4718592 * T ^ 9) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hδ : 0 < (2 * V)⁻¹ := by positivity
  have hδ1 : (2 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have him : ∀ x, branchStep_cap U (fun q => (ν q x).im) T := fun x =>
    displacementTests_cap_clm h.isOpen (h.cap_nu x) Complex.imCLM fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z
  have hrec : branchStep_cap U (fun q => ((ν q a).im)⁻¹) (576 * T ^ 5) := by
    have := displacementTests_cap_inv h.isOpen (him a) hT1 hδ hδ1 (fun q hq => (h.field q hq a).2)
    refine be_cap_mono this ?_
    rw [inv_inv]
    have h4 : (2 * V) ^ 4 ≤ 16 * T ^ 2 := by
      have e : (2 * V) ^ 4 = 16 * (V ^ 2) ^ 2 := by ring
      have : (V ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h.sq_le 2
      rw [e]
      linarith
    calc 36 * T ^ 3 * (2 * V) ^ 4 ≤ 36 * T ^ 3 * (16 * T ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 576 * T ^ 5 := by ring
  have hreal : ∀ {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ}, branchStep_cap U f K →
      branchStep_cap U (fun q => ((f q : ℝ) : ℂ)) K := fun {f K} hf =>
    displacementTests_cap_clm h.isOpen hf Complex.ofRealCLM fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real]
  have hc := be_cap_mul h.isOpen (be_cap_mul h.isOpen (be_obs_pNat h hY a b) (hreal (him b)))
    (hreal hrec)
  refine displacementTests_cap_congr h.isOpen (be_cap_mono hc (le_of_eq (by ring))) fun q hq => ?_
  have hy : ∀ x, (baseData H0 E γ Y q (ν q)).y x = (ν q x).im / Y := fun x => by
    change (ν q x / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hy0 : ∀ x, 0 < (ν q x).im := fun x => lt_of_lt_of_le hδ (h.field q hq x).2
  have hm : 0 < (baseData H0 E γ Y q (ν q)).m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < (baseData H0 E γ Y q (ν q)).β := by
    change 0 < Y ^ 2 * remVar γ q.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hP := displacementTests_P_eq (baseData H0 E γ Y q (ν q)) hm hβ a b
    (by rw [hy]; exact div_pos (hy0 a) hY) (by rw [hy]; exact div_pos (hy0 b) hY)
  rw [hP, hy, hy]
  simp only [pNat, of_apply]
  have h1 := (hy0 a).ne'
  have h2 : (ν q b).im / Y * ((ν q a).im / Y)⁻¹ = (ν q b).im * ((ν q a).im)⁻¹ := by
    field_simp
  have h3 : (baseData H0 E γ Y q (ν q)).β * ‖(baseData H0 E γ Y q (ν q)).G a b‖ ^ 2 *
      ((ν q b).im / Y) * ((ν q a).im / Y)⁻¹ =
      (baseData H0 E γ Y q (ν q)).β * ‖(baseData H0 E γ Y q (ν q)).G a b‖ ^ 2 *
        (ν q b).im * ((ν q a).im)⁻¹ := by
    rw [mul_assoc, h2, ← mul_assoc]
  rw [h3]
  push_cast
  ring

omit [NeZero l] in
/-- The torus distance is at most the side. -/
private theorem displacementTests_dist_le [NeZero l] (x z : Site l) : (torusDist x z : ℝ) ≤ l := by
  have h : torusDist x z ≤ l := by
    unfold torusDist cyclicDist
    exact max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
      ((min_le_left _ _).trans (ZMod.val_lt _).le)
  exact_mod_cast h

/-- `0 ≤ r_xz ≤ l` when `h ≤ 1` and `R ≥ 1`. -/
private theorem displacementTests_rDist (d : RespData l) (hh : d.h ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    (x z : Site l) : 0 ≤ rDist d R x z ∧ rDist d R x z ≤ l := by
  have h0 : 0 ≤ d.rho x z := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  have h1 : d.rho x z ≤ l := by
    have := mul_le_mul (displacementTests_dist_le x z) (Real.sqrt_le_one.2 hh)
      (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    rwa [mul_one] at this
  exact (div_le_self h0 hR).trans h1

/-- The scaled distance of the base data depends on the time only. -/
private theorem displacementTests_rDist_time (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (Z : Site l → ℝ) (ν ν' : Site l → ℂ) (R : ℝ) :
    rDist (baseData H0 E γ Y (Z, p.2) ν) R = rDist (baseData H0 E γ Y p ν') R := by
  have h : ∀ (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ),
      (baseData H0 E γ Y q w).h = Y ^ 2 * remVar γ q.2 / (1 / (γ * Y)) := fun _ _ => rfl
  funext x z
  simp only [rDist, RespData.rho, h]

/-- The jet of the moment observable along a base branch: at fixed time the entries of `V_j` are
`C²` in the potential with first and second derivatives bounded by `K`. -/
private theorem displacementTests_jet {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y V T R ρ : ℝ}
    {ν₀ : Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) U V T)
    (hγ : 0 < γ) (hY : 0 < Y) (hV : (l : ℝ) ^ 2 ≤ V) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (hh : Y ^ 3 * γ ^ 2 * Real.exp (-p.2) ≤ 1) (hR : 1 ≤ R) {j n₀ : ℕ} (hj : j ≤ n₀) :
    let F := baseObsFn H0 E γ Y ρ (displacementDrift_obs R j) ν₀
    let K := 8 * (8 * 4718592 * T ^ 9 * V) ^ n₀ * V ^ 201
    ∀ a b : Site l, ContDiffAt ℝ 2 (fun Z => F (Z, p.2) a b) p.1 ∧
      (∀ y, ‖fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)‖ ≤ K) ∧
      ∀ y y', ‖iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
        ![Pi.single y 1, Pi.single y' 1]‖ ≤ K := by
  intro F K a b
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hK : 0 ≤ K := by positivity
  by_cases hab : a = b
  swap
  · have e : (fun Z => F (Z, p.2) a b) = fun _ => 0 := by
      funext Z
      simp only [F, baseObsFn, displacementDrift_obs, diagonal_apply_ne _ hab]
    rw [e]
    refine ⟨contDiffAt_const, fun y => ?_, fun y y' => ?_⟩
    · simpa using hK
    · rw [iteratedFDeriv_const_of_ne (by norm_num)]
      simpa using hK
  subst hab
  set d0 := baseData H0 E γ Y p ((baseStep H0 E γ ρ p ν₀).getD 0) with hd0
  set f : (Site l → ℝ) × ℝ → ℂ := fun q => ∑ z, ((((of fun u v =>
      (baseData H0 E γ Y q ((baseStep H0 E γ ρ q ν₀).getD 0)).P u v) ^ j) a z : ℝ) : ℂ) *
    ((rDist d0 R a z ^ (400 : ℕ) : ℝ) : ℂ) with hf
  have hd0h : d0.h ≤ 1 := by
    have e : d0.h = Y ^ 3 * γ ^ 2 * Real.exp (-p.2) := by
      change Y ^ 2 * remVar γ p.2 / (1 / (γ * Y)) = _
      simp only [remVar]
      field_simp
    rw [e]
    exact hh
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by rw [stb_card]; exact hV
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hcap : branchStep_cap U f K := by
    have h1 : ∀ z ∈ (Finset.univ : Finset (Site l)), branchStep_cap U
        (fun q => ((((of fun u v =>
          (baseData H0 E γ Y q ((baseStep H0 E γ ρ q ν₀).getD 0)).P u v) ^ j) a z : ℝ) : ℂ) *
          ((rDist d0 R a z ^ (400 : ℕ) : ℝ) : ℂ))
        (8 * (8 * 4718592 * T ^ 9 * V) ^ n₀ * V ^ 200) := by
      intro z _
      have hP := displacementTests_cap_mpow h.isOpen
        (Pr := fun q u v => (baseData H0 E γ Y q ((baseStep H0 E γ ρ q ν₀).getD 0)).P u v)
        (fun u v => displacementTests_cap_P h hγ hY u v) j a z
      have hr := displacementTests_rDist d0 hd0h hR a z
      have hc : ‖((rDist d0 R a z ^ (400 : ℕ) : ℝ) : ℂ)‖ ≤ V ^ 200 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1 _)]
        calc rDist d0 R a z ^ (400 : ℕ) ≤ (l : ℝ) ^ (400 : ℕ) := pow_le_pow_left₀ hr.1 hr.2 _
          _ = ((l : ℝ) ^ 2) ^ 200 := by rw [← pow_mul]
          _ ≤ V ^ 200 := pow_le_pow_left₀ (by positivity) hV _
      refine be_cap_mono (be_cap_mul h.isOpen hP (be_cap_const hc)) ?_
      have h2 : (8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)) ^ j ≤
          (8 * 4718592 * T ^ 9 * V) ^ n₀ := by
        have hb : 8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9) ≤
            8 * 4718592 * T ^ 9 * V := by
          calc 8 * (Fintype.card (Site l) : ℝ) * (4718592 * T ^ 9)
              ≤ 8 * V * (4718592 * T ^ 9) := by gcongr
            _ = 8 * 4718592 * T ^ 9 * V := by ring
        have h1 : 1 ≤ 8 * 4718592 * T ^ 9 * V := by
          have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1 (n := 9)) hV1
          nlinarith
        exact (pow_le_pow_left₀ (by positivity) hb j).trans (pow_le_pow_right₀ h1 hj)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (by positivity)
    have h2 := displacementTests_cap_sum h.isOpen Finset.univ h1
    refine be_cap_mono h2 ?_
    rw [Finset.card_univ]
    calc (Fintype.card (Site l) : ℝ) * (8 * (8 * 4718592 * T ^ 9 * V) ^ n₀ * V ^ 200)
        ≤ V * (8 * (8 * 4718592 * T ^ 9 * V) ^ n₀ * V ^ 200) := by gcongr
      _ = K := by simp only [K]; ring
  have e : (fun Z => F (Z, p.2) a a) = fun Z => f (Z, p.2) := by
    funext Z
    simp only [F, f, baseObsFn, displacementDrift_obs, diagonal_apply_eq, displacementDrift_V]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.ofReal_mul, displacementTests_rDist_time H0 E γ Y p Z _
      ((baseStep H0 E γ ρ p ν₀).getD 0) R]
    rfl
  rw [e]
  have h3 : ContDiffAt ℝ 3 f p := hcap.2.1.contDiffAt (h.isOpen.mem_nhds hp)
  have h4 : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, p.2)) p.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨(h3.comp p.1 h4).of_le (by norm_num), fun y => ?_, fun y y' => ?_⟩
  · have hd : HasFDerivAt (fun Z => f (Z, p.2))
        ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ)) p.1 := by
      have h5 : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) :=
        (h3.differentiableAt (by norm_num)).hasFDerivAt
      exact h5.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h6 : ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ (Pi.single y 1)‖ = 1 := by
      simp [Prod.norm_def, Pi.norm_single]
    rw [h6, mul_one, ← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f) (x := p)]
    exact hcap.2.2 p hp 1 (by norm_num)
  · exact (stb_quad_le h.isOpen hcap.2.1 hp y y').trans (hcap.2.2 p hp 2 (by norm_num))

end CapsData

/-! ### A grid node of a stage -/

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The base matrices of the stage process are real symmetric. -/
private theorem displacementTests_realSym {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω)
    (j : ℕ) : RealSym (stageBase Y c ω j) := by
  have hS : ((∑ j' ∈ Finset.range j, stageCorrE c j' ω)ᵀ) =
      ∑ j' ∈ Finset.range j, stageCorrE c j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (stageCorrE_isSymm' c j' ω).eq
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBase, hh.2]

omit [NeZero l] in
/-- The analytic matrix is invariant under `(G, β) ↦ (Y⁻¹G, Y²β)`. -/
private theorem displacementTests_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ)
    (β : ℝ) : analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- A positive solution of the scaled base data is a positive root of the base pencil. -/
private theorem displacementTests_unscale {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ}
    (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (h : RootState (baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, H, E', -, hν, hG⟩ := h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  have hGd : (baseData H0 E γ Y p ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hunit : IsUnit P.det := by
    by_contra hn
    have hz : (baseData H0 E γ Y p ν).G = 0 := by
      rw [hGd, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
    have hGu : IsUnit (baseData H0 E γ Y p ν).G.det := by
      rw [hG]
      exact Matrix.isUnit_nonsing_inv_det _ hν.1
    rw [hz] at hGu
    simp at hGu
  refine ⟨hunit, fun x => ?_, fun x => ?_⟩
  · have h1 := hν.2.1 x
    rw [← hG, hGd] at h1
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x at h1
    rw [Matrix.smul_apply, smul_eq_mul, div_eq_iff hY0] at h1
    rw [h1]
    push_cast
    field_simp
    rfl
  · have h1 := hν.2.2 x
    change 0 < (ν x / (Y : ℂ)).im at h1
    rw [Complex.div_ofReal_im] at h1
    exact (div_pos_iff_of_pos_right hY).mp h1

/-- At a grid node of stage `j` where the field is within `1/4` of `m/Y` and `‖Q‖ ≤ 1/4`, the
root exists and the hypotheses of the base step at the inverse cap `4/3` hold. -/
private theorem displacementTests_node (E 𝔪 𝔟 ρ V : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hji : k j ≤ i) (hij : i < k (j + 1))
    (hfield : ∀ x, ‖(stageData E 𝔪 𝔟 ρ m g c k ω i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4)
    (hQ : OpNormLe (analyticQ (stageData E 𝔪 𝔟 ρ m g c k ω i).G
      (stageData E 𝔪 𝔟 ρ m g c k ω i).β) (1 / 4))
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) :
    let H0 := stageBase m.im c ω (j + 1)
    let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i)
    let ν₀ := (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0
    let d := stageData E 𝔪 𝔟 ρ m g c k ω i
    RealSym H0 ∧ IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
      InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) ∧
      FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V ∧
      d = baseData H0 E (1 / 𝔪) m.im p ν₀ ∧ InvBound d (4 / 3) ∧ RootState d ∧
      (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome := by
  intro H0 p ν₀ d
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hji)
  have hlj : lastJoin k i = j := by
    unfold lastJoin
    rw [Nat.findGreatest_eq_iff]
    refine ⟨(hk.le_apply).trans hji, fun _ => hji, fun j' hj' _ h => ?_⟩
    exact absurd (hij.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)
  have hd : d = baseData H0 E (1 / 𝔪) m.im p ν₀ := by
    simp only [d, stageData, hk0, ↓reduceIte, hlj, H0, p, ν₀]
  have hdν : ∀ x, d.ν x = ν₀ x / (m.im : ℂ) := fun x => by rw [hd]; rfl
  have hsome : (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome := by
    refine displacement_isSome (m := m) hY (Δ := 1 / 4) (by norm_num) fun x => ?_
    have h := hfield x
    rw [show stageData E 𝔪 𝔟 ρ m g c k ω i = d from rfl, hdν] at h
    exact h
  have hRS : RootState d := (stage_rootState E 𝔪 𝔟 ρ m g c k hk h𝔪 hY h𝔟 ω).2 i
    ((hk.monotone (Nat.zero_le j)).trans hji) hsome
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ := by
    have h1 := hRS
    rw [hd] at h1
    exact displacementTests_unscale hY h1
  set P := fieldPencil (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ with hP
  have hQ' : OpNormLe (analyticQ P⁻¹ (remVar (1 / 𝔪) p.2)) (1 / 4) := by
    have h1 : d.G = ((m.im⁻¹ : ℝ) : ℂ) • P⁻¹ := by rw [hd]; rfl
    have h2 : d.β = m.im ^ 2 * remVar (1 / 𝔪) p.2 := by rw [hd]; rfl
    have h3 : OpNormLe (analyticQ d.G d.β) (1 / 4) := hQ
    rwa [h1, h2, displacementTests_scale hY.ne'] at h3
  obtain ⟨hdet, hop⟩ := stp_invCap hQ'
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  have hβ : 0 < remVar (1 / 𝔪) p.2 := mul_pos hγ (Real.exp_pos _)
  have hinv : InvBound ⟨1 / (1 / 𝔪), remVar (1 / 𝔪) p.2, P⁻¹, ν₀⟩ (4 / 3) := by
    refine (invBound_iff_opNormLe _ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h]
      positivity
    · intro x
      exact hroot.2.2 x
  have hinvd : InvBound d (4 / 3) := by
    obtain ⟨hdet', hop'⟩ := stp_invCap (Q := analyticQ d.G d.β) hQ
    refine (invBound_iff_opNormLe d (4 / 3) ?_ ?_).mpr ⟨hdet', hop'⟩
    · exact div_pos hRS.1 hRS.2.1
    · intro x
      obtain ⟨-, -, H, E', -, hν, -⟩ := hRS
      exact hν.2.2 x
  have hcap : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := by
    intro x
    have h1 := hfield x
    rw [show stageData E 𝔪 𝔟 ρ m g c k ω i = d from rfl, hdν] at h1
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    have e : ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) := by ring
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h2 : ‖ν₀ x - m‖ ≤ m.im / 2 := by nlinarith
    have h3 : ‖ν₀ x‖ ≤ ‖m‖ + m.im / 2 := by
      have := norm_sub_norm_le (ν₀ x) m
      linarith
    have h4 : m.im / 2 ≤ (ν₀ x).im := by
      have := Complex.abs_im_le_norm (ν₀ x - m)
      rw [Complex.sub_im] at this
      have := (abs_le.1 (this.trans h2)).1
      linarith
    have h5 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    linarith
  exact ⟨displacementTests_realSym m.im c ω (j + 1), hroot, hinv, hcap, hd, hinvd, hRS, hsome⟩

end Node

/-- The continuation branch at a node and the primitive caps along it. -/
private theorem displacementTests_branch : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ V ρ : ℝ)
      (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → (l : ℝ) ^ 2 ≤ V → 4000 / 3 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    ∃ U : Set ((Site l → ℝ) × ℝ),
      IsBranch' H0 E γ (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) U ∧ p ∈ U ∧
      (baseStep H0 E γ ρ p ν₀).getD 0 = ν₀ ∧
      BaseExpand_Prim H0 E γ (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) U V
        ((Cd + 16) * V ^ (A + 2)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch (4 / 3) (by norm_num)
  refine ⟨Cd, A, hCd, hA, ?_⟩
  intro l _ H0 E γ V ρ p ν₀ hH hγ hV hV4 hβV hroot hinv hcap hρ hρle
  obtain ⟨hbranch, hpU, hνp, hstep, -, hder⟩ := hbr l H0 E γ V ρ p ν₀ hH hγ hV hβV hroot hinv
    hcap hρ hρle
  have hV1 : 1 ≤ V := le_trans (by norm_num) hV4
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hV18' : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg hV0.le _
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ} with hU
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hst : ∀ q ∈ U, ∀ x, ‖(baseStep H0 E γ ρ q ν₀).getD 0 x - ν₀ x‖ ≤ ρ / 2 :=
    fun q hq => (hstep q hq).2
  obtain ⟨h, -⟩ := be_prim (H0 := H0) (E := E) (γ := γ) (V := V) (ρ := ρ) (Cd := Cd) (A := A)
    (p := p) (ν₀ := ν₀) (ν := fun q => (baseStep H0 E γ ρ q ν₀).getD 0) (U := U) hH hγ hV hβV
    hroot hcap hρV hCd hA hbranch hds hst hder
  exact ⟨U, hbranch, hpU, hνp, h⟩

/-! ### The conditions of a node, measurably -/

/-- The conditions read at a grid node by the stage tests: the field and `‖Q‖` of (14.2), the
bound `J_0 ≤ K𝔟^{−d/12}`, the row moment of order `800` and the `4/3 → 4` bound of `C`. -/
def displacement_Good (𝔟 R KW : ℝ) (m : ℂ) (d : RespData l) : Prop :=
  (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 4) ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
  d.J 0 ≤ d.m * 𝔟 ^ (-(dExp / 12)) ∧
  (∀ x, ∑ z, (1 + rDist d R x z) ^ (800 : ℕ) * d.P x z ≤ KW) ∧
  ∀ v : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ v) ≤
    d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) * Real.sqrt (∑ x, ‖v x‖ ^ 2)

/-- A measurable family of inequalities between continuous functions of a vector is a measurable
condition. -/
private theorem displacementTests_meas_forall {α : Type*} {mα : MeasurableSpace α}
    (f g : α → (Site l → ℂ) → ℝ) (hf : ∀ v, Measurable fun a => f a v)
    (hg : ∀ v, Measurable fun a => g a v) (hfc : ∀ a, Continuous (f a))
    (hgc : ∀ a, Continuous (g a)) : MeasurableSet {a | ∀ v, f a v ≤ g a v} := by
  have e : {a | ∀ v, f a v ≤ g a v} = ⋂ n, {a | f a (TopologicalSpace.denseSeq (Site l → ℂ) n) ≤
      g a (TopologicalSpace.denseSeq (Site l → ℂ) n)} := by
    ext a
    refine ⟨fun h => Set.mem_iInter.2 fun n => h _, fun h v => ?_⟩
    exact (TopologicalSpace.denseRange_denseSeq (Site l → ℂ)).induction_on
      (p := fun v => f a v ≤ g a v) v (isClosed_le (hfc a) (hgc a))
      fun n => (Set.mem_iInter.1 h n :)
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_le (hf _) (hg _)

/-- The entries of a power of a measurable matrix are measurable. -/
private theorem displacementTests_meas_pow {α : Type*} {mα : MeasurableSpace α}
    {M : α → Matrix (Site l) (Site l) ℝ} (h : ∀ a b, Measurable fun x => M x a b) (j : ℕ) :
    ∀ a b, Measurable fun x => (M x ^ j) a b := by
  induction j with
  | zero => exact fun a b => by simp only [pow_zero]; exact measurable_const
  | succ j ih =>
    intro a b
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun y _ => (ih a y).mul (h y b)

/-- The masses, `C`, `D` and `𝒫` of a state with measurable `G` and `ν` are measurable. -/
private theorem displacementTests_meas_data {α : Type*} {mα : MeasurableSpace α} (M β : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ}
    (hG : ∀ a b, Measurable fun x => G x a b) (hν : ∀ a, Measurable fun x => ν x a) :
    (∀ a, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).mass a) ∧
    (∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).C a b) ∧
    (∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).D a b) ∧
    ∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).P a b := by
  have hy : ∀ a, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).y a := fun a =>
    Complex.measurable_im.comp (hν a)
  have hmass : ∀ a, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).mass a := fun a => by
    simp only [RespData.mass, RespData.h]
    exact measurable_const.mul ((hy a).pow_const 2)
  have hsq : ∀ a, Measurable fun x =>
      ((Real.sqrt ((⟨M, β, G x, ν x⟩ : RespData l).y a) : ℝ) : ℂ) := fun a =>
    Complex.measurable_ofReal.comp (hy a).sqrt
  have hC : ∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).C a b := fun a b => by
    simp only [RespData.C, of_apply]
    exact ((measurable_const.mul (hsq a)).mul (hG a b)).mul (hsq b)
  have hD : ∀ a b, Measurable fun x => (⟨M, β, G x, ν x⟩ : RespData l).D a b := fun a b => by
    simp only [RespData.D]
    exact ((hC a b).norm.pow_const 2).div ((measurable_const.mul (hmass a)).mul (hmass b))
  refine ⟨hmass, hC, hD, fun a b => ?_⟩
  simp only [RespData.P]
  exact (hmass b).mul (hD a b)

/-- The conditions of a node are measurable in `(G, ν)` at fixed `(𝔪, β)`. -/
private theorem displacementTests_meas_good {α : Type*} {mα : MeasurableSpace α} (𝔟 R KW : ℝ)
    (m : ℂ) (M β : ℝ) {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ}
    (hG : ∀ a b, Measurable fun x => G x a b) (hν : ∀ a, Measurable fun x => ν x a) :
    MeasurableSet {x | displacement_Good 𝔟 R KW m ⟨M, β, G x, ν x⟩} := by
  obtain ⟨hmass, hC, hD, hP⟩ := displacementTests_meas_data M β hG hν
  have hmul : ∀ (v : Site l → ℂ) (a : Site l),
      Measurable fun x => ((⟨M, β, G x, ν x⟩ : RespData l).C *ᵥ v) a := fun v a =>
    Finset.measurable_sum _ fun b _ => (hC a b).mul_const _
  have h1 : MeasurableSet {x | ∀ a, ‖(⟨M, β, G x, ν x⟩ : RespData l).ν a - m / (m.im : ℂ)‖ ≤
      1 / 4} := by
    have e : {x | ∀ a, ‖(⟨M, β, G x, ν x⟩ : RespData l).ν a - m / (m.im : ℂ)‖ ≤ 1 / 4} =
        ⋂ a, {x | ‖ν x a - m / (m.im : ℂ)‖ ≤ 1 / 4} := by
      ext x
      exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [e]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le ((hν a).sub_const _).norm measurable_const
  have h2 : MeasurableSet {x | OpNormLe (analyticQ (⟨M, β, G x, ν x⟩ : RespData l).G
      (⟨M, β, G x, ν x⟩ : RespData l).β) (1 / 4)} := by
    refine displacementTests_meas_forall
      (fun x v => ∑ a, ‖(analyticQ (G x) β *ᵥ v) a‖ ^ 2)
      (fun _ v => (1 / 4) ^ 2 * ∑ a, ‖v a‖ ^ 2) (fun v => ?_) (fun v => measurable_const)
      (fun x => ?_) (fun x => by fun_prop)
    · refine Finset.measurable_sum _ fun a _ => ((Finset.measurable_sum _ fun b _ => ?_).norm
        ).pow_const 2
      exact (measurable_const.mul ((hG a b).pow_const 2)).mul_const _
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
  have h3 : MeasurableSet {x | (⟨M, β, G x, ν x⟩ : RespData l).J 0 ≤
      (⟨M, β, G x, ν x⟩ : RespData l).m * 𝔟 ^ (-(dExp / 12))} := by
    refine measurableSet_le (Measurable.iSup fun a => ?_)
      (measurable_const : Measurable fun _ : α => M * 𝔟 ^ (-(dExp / 12)))
    have hr : ∀ x b, (⟨M, β, G x, ν x⟩ : RespData l).rho a b =
        (⟨M, β, 0, 0⟩ : RespData l).rho a b := fun _ _ => rfl
    simp only [hr]
    exact Finset.measurable_sum _ fun b _ =>
      ((hmass b).mul measurable_const).mul ((hD a b).pow_const 2)
  have h4 : MeasurableSet {x | ∀ a, ∑ z,
      (1 + rDist (⟨M, β, G x, ν x⟩ : RespData l) R a z) ^ (800 : ℕ) *
        (⟨M, β, G x, ν x⟩ : RespData l).P a z ≤ KW} := by
    have e : {x | ∀ a, ∑ z, (1 + rDist (⟨M, β, G x, ν x⟩ : RespData l) R a z) ^ (800 : ℕ) *
        (⟨M, β, G x, ν x⟩ : RespData l).P a z ≤ KW} = ⋂ a, {x | ∑ z,
        (1 + rDist (⟨M, β, G x, ν x⟩ : RespData l) R a z) ^ (800 : ℕ) *
        (⟨M, β, G x, ν x⟩ : RespData l).P a z ≤ KW} := by
      ext x
      exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [e]
    refine MeasurableSet.iInter fun a => measurableSet_le
      (Finset.measurable_sum _ fun z _ => ?_) measurable_const
    have hr : ∀ x, rDist (⟨M, β, G x, ν x⟩ : RespData l) R a z =
        rDist (⟨M, β, 0, 0⟩ : RespData l) R a z := fun _ => rfl
    simp only [hr]
    exact measurable_const.mul (hP a z)
  have h5 : MeasurableSet {x | ∀ v : Site l → ℂ,
      wNorm 4 (⟨M, β, G x, ν x⟩ : RespData l).mass ((⟨M, β, G x, ν x⟩ : RespData l).C *ᵥ v) ≤
        (⟨M, β, G x, ν x⟩ : RespData l).m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) *
          Real.sqrt (∑ a, ‖v a‖ ^ 2)} := by
    refine displacementTests_meas_forall
      (fun x v => wNorm 4 (⟨M, β, G x, ν x⟩ : RespData l).mass
        ((⟨M, β, G x, ν x⟩ : RespData l).C *ᵥ v))
      (fun _ v => M ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) * Real.sqrt (∑ a, ‖v a‖ ^ 2))
      (fun v => ?_) (fun v => measurable_const) (fun x => ?_) (fun x => by fun_prop)
    · exact (Finset.measurable_sum _ fun a _ =>
        ((hmass a).pow_const _).mul ((hmul v a).norm.pow_const _)).pow_const _
    · unfold wNorm
      refine Continuous.rpow_const (continuous_finsetSum _ fun a _ => continuous_const.mul
        (Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num))) fun _ => Or.inr (by norm_num)
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-! ### The observables of the tests -/

/-- The observable `V_j` of the tests at the length factor (14.1) [wa:caps] of the node, whose time
is read from the width `β` of the state. -/
def displacement_obsV (Y 𝔪 𝔟 s₀ : ℝ) (j : ℕ) (d₀ d : RespData l) :
    Matrix (Site l) (Site l) ℂ :=
  displacementDrift_obs (capLen 𝔟 s₀ (Real.log (Y ^ 2 / (𝔪 * d₀.β)))) j d

private theorem displacementTests_meas_X (Y 𝔪 𝔟 s₀ : ℝ) (j : ℕ) :
    stepTestProb_ObsBorel (displacement_obsV (l := l) Y 𝔪 𝔟 s₀ j) := by
  intro m₁ β₁ m₂ β₂
  refine stp_meas_matrix.2 fun a b => ?_
  have hG : ∀ a b : Site l, Measurable fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
      (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) => q.2.1 a b := fun a b =>
    stp_meas_matrix.1 (measurable_fst.comp measurable_snd) a b
  have hν : ∀ a : Site l, Measurable fun q : (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
      (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) => q.2.2 a := fun a =>
    (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  obtain ⟨-, -, -, hP⟩ := displacementTests_meas_data m₂ β₂ hG hν
  unfold displacement_obsV displacementDrift_obs
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    refine Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun z _ => ?_)
    have hr : ∀ (R : ℝ) (q : (Matrix (Site l) (Site l) ℂ × (Site l → ℂ)) ×
        (Matrix (Site l) (Site l) ℂ × (Site l → ℂ))),
        rDist (⟨m₂, β₂, q.2.1, q.2.2⟩ : RespData l) R a z =
          rDist (⟨m₂, β₂, 0, 0⟩ : RespData l) R a z := fun _ _ => rfl
    simp only [hr]
    exact (displacementTests_meas_pow (fun u v => hP u v) j a z).mul measurable_const
  · simp only [diagonal_apply_ne _ hab]
    exact measurable_const

/-- The width of a base state at the node time `t` gives back `t`. -/
private theorem displacementTests_log {Y 𝔪 t : ℝ} (hY : Y ≠ 0) (h𝔪 : 𝔪 ≠ 0) :
    Real.log (Y ^ 2 / (𝔪 * (Y ^ 2 * remVar (1 / 𝔪) t))) = t := by
  have : Y ^ 2 / (𝔪 * (Y ^ 2 * remVar (1 / 𝔪) t)) = Real.exp t := by
    unfold remVar
    rw [Real.exp_neg]
    field_simp
  rw [this, Real.log_exp]

/-! ### Real inequalities of the grid step -/

/-- The length factor (14.1) decreases at most at rate `1/4`. -/
private theorem displacementTests_capLen {𝔟 s₀ t t' : ℝ} (h : t ≤ t') :
    capLen 𝔟 s₀ t ≤ Real.exp ((t' - t) / 4) * capLen 𝔟 s₀ t' := by
  unfold capLen
  have he : (1 : ℝ) ≤ Real.exp ((t' - t) / 4) := Real.one_le_exp (by linarith)
  refine max_le ?_ ?_
  · exact le_trans he (le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left _ _))
  · have : 𝔟 ^ dExp * Real.exp (-(t - s₀) / 4) =
        Real.exp ((t' - t) / 4) * (𝔟 ^ dExp * Real.exp (-(t' - s₀) / 4)) := by
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

/-- `V_j ≥ 0` for a state with `𝔪 > 0` and `β ≥ 0`. -/
private theorem displacementTests_V_nonneg (d : RespData l) (hm : 0 < d.m) (hβ : 0 ≤ d.β)
    (R : ℝ) (j : ℕ) (x : Site l) : 0 ≤ displacementDrift_V R j d x := by
  have hmass : ∀ a, 0 ≤ d.mass a := fun a =>
    mul_nonneg (div_nonneg hβ hm.le) (sq_nonneg _)
  have hP : ∀ a b, 0 ≤ pKer d a b := fun a b =>
    mul_nonneg (hmass b) (div_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hm.le (hmass a)) (hmass b)))
  have hpow : ∀ k a b, 0 ≤ (pKer d ^ k) a b := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (ih a y) (hP y b)
  refine Finset.sum_nonneg fun z _ => mul_nonneg (hpow j x z) ?_
  rw [show (400 : ℕ) = 200 * 2 from rfl, pow_mul]
  exact sq_nonneg _

/-- `V_j ≤ l^{400}` at a positive solution with `h ≤ 1` and `R ≥ 1`. -/
private theorem displacementTests_V_le {d : RespData l} (hd : RootState d) (hh : d.h ≤ 1) {R : ℝ}
    (hR : 1 ≤ R) (j : ℕ) (x : Site l) :
    displacementDrift_V R j d x ≤ (l : ℝ) ^ (400 : ℕ) := by
  obtain ⟨hP, hrow, -⟩ := field_markov d hd
  have hmem : pKer d ∈ rowStochastic ℝ (Site l) :=
    mem_rowStochastic_iff_sum.2 ⟨hP, hrow⟩
  have hj := pow_mem hmem j
  calc displacementDrift_V R j d x ≤ ∑ z, (pKer d ^ j) x z * (l : ℝ) ^ (400 : ℕ) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
          (nonneg_of_mem_rowStochastic hj)
        have := displacementTests_rDist d hh hR x z
        exact pow_le_pow_left₀ this.1 this.2 _
    _ = (l : ℝ) ^ (400 : ℕ) := by
        rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hj, one_mul]

/-- A shorter length factor multiplies `V_j` by at most `c^{400}`. -/
private theorem displacementTests_V_scale (d : RespData l) {R R' c : ℝ} (hR : 0 < R)
    (hR' : 0 < R') (hRR : R ≤ c * R') (j : ℕ) (x : Site l)
    (h0 : 0 ≤ displacementDrift_V R j d x) :
    displacementDrift_V R' j d x ≤ c ^ (400 : ℕ) * displacementDrift_V R j d x := by
  have e : displacementDrift_V R' j d x = (R / R') ^ (400 : ℕ) * displacementDrift_V R j d x := by
    unfold displacementDrift_V
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : rDist d R' x z = R / R' * rDist d R x z := by
      unfold rDist
      field_simp
    rw [h1, mul_pow]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hR.le hR'.le) ?_ _) h0
  rwa [div_le_iff₀ hR']

/-- The grid step of `V_j` with the damping `200` and the change of length factor `100`: what is
left of the damping is `j + 100`. -/
private theorem displacementTests_step_real {j τ V ε a b0 b1 w gen lin chaos err : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : 100 * τ ≤ 1) (ha0 : 0 ≤ a)
    (hexp : a = b0 + τ * gen + lin + chaos + err)
    (hgen : gen ≤ -(j + 200) * b0 + j * b1 + ε)
    (herr : err ≤ τ / V) (hsm : 100 * |a - b0| + 10 ^ 4 * τ * a ≤ 1 / V)
    (hw : w ≤ Real.exp (100 * τ) * a) :
    w ≤ b0 + τ * (-(j + 100) * b0 + j * b1) + lin + chaos + τ * (ε + 2 / V) := by
  have h1 : Real.exp (100 * τ) ≤ 1 + 100 * τ + (100 * τ) ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := 100 * τ)
      (by rw [abs_of_nonneg (by linarith)]; exact hτ1)
    have := (abs_le.1 h).2
    linarith
  have h2 : w ≤ a + 100 * τ * b0 + τ * (1 / V) := by
    have h3 : w ≤ (1 + 100 * τ + (100 * τ) ^ 2) * a :=
      hw.trans (mul_le_mul_of_nonneg_right h1 ha0)
    have h4 : 100 * (a - b0) + 10 ^ 4 * τ * a ≤ 1 / V := by
      have := le_abs_self (a - b0)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hτ
    have e : (1 + 100 * τ + (100 * τ) ^ 2) * a =
        a + 100 * τ * b0 + τ * (100 * (a - b0) + 10 ^ 4 * τ * a) := by ring
    linarith
  have h6 := mul_le_mul_of_nonneg_left hgen hτ
  have e1 : τ * (1 / V) = τ / V := by ring
  have e2 : b0 + τ * (-(j + 100) * b0 + j * b1) + lin + chaos + τ * (ε + 2 / V) =
      b0 + τ * (-(j + 200) * b0 + j * b1 + ε) + lin + chaos + 100 * τ * b0 + τ / V + τ / V := by
    ring
  rw [e2]
  linarith

/-- A negative power is small for large arguments. -/
private theorem displacementTests_small {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → x ^ (-e) ≤ c := by
  refine ⟨(max 1 (1 / c)) ^ (1 / e), Real.one_le_rpow (le_max_left _ _) (by positivity),
    fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (Real.one_le_rpow (le_max_left _ _) (by positivity)).trans hx
  have hx0 : 0 < x := by linarith
  have h1 : max 1 (1 / c) ≤ x ^ e := by
    calc max 1 (1 / c) = ((max 1 (1 / c)) ^ (1 / e)) ^ e := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one]
      _ ≤ x ^ e := Real.rpow_le_rpow (by positivity) hx he.le
  have h2 : 1 / c ≤ x ^ e := (le_max_right _ _).trans h1
  rw [Real.rpow_neg hx0.le]
  calc (x ^ e)⁻¹ ≤ (1 / c)⁻¹ := inv_anti₀ (by positivity) h2
    _ = c := by rw [one_div, inv_inv]

/-- The polynomial size of the base data at a node of a stage, with `c₀ ≤ Y ≤ 𝔪^{1/2}`. -/
private theorem displacementTests_poly (d : RespData l) {𝔪 𝔟 Y s Ab B₀ c₀ : ℝ}
    (hm : d.m = 1 / (1 / 𝔪 * Y)) (hβ : d.β = Y ^ 2 * remVar (1 / 𝔪) s)
    (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) (hc₀ : 0 < c₀) (hY : c₀ ≤ Y)
    (hYm : Y ≤ 𝔪 ^ (1 / 2 : ℝ)) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) (h𝔪 : 2048 ≤ 𝔪)
    (h𝔪c : 4 / c₀ ^ 3 ≤ 𝔪) (h𝔪i : 1 / c₀ ≤ 𝔪) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (h𝔪b : 𝔪 ≤ 𝔟 ^ Ab) (h𝔟 : 1 ≤ 𝔟) (hB₀ : 0 ≤ B₀) :
    PolySize d 𝔟 (Ab * (2 * B₀ + 64)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le hc₀ hY
  set a := Ab * (2 * B₀ + 64) with ha
  have hkey : ∀ q : ℝ, 0 ≤ q → 𝔪 ^ q ≤ 𝔟 ^ (Ab * q) := fun q hq => by
    rw [Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪b hq
  have hU : 𝔪 ^ (64 : ℕ) ≤ 𝔟 ^ a := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ (hkey (2 * B₀ + 64) (by linarith))
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  have hU0 : 0 < 𝔪 ^ (64 : ℕ) := by positivity
  have hUi : 𝔟 ^ (-a) ≤ (𝔪 ^ (64 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_anti₀ hU0 hU
  have hm2 : 𝔪 ^ 2 ≤ 𝔪 ^ (64 : ℕ) := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hdm : d.m = 𝔪 / Y := by rw [hm]; field_simp
  have hYhalf : (𝔪 ^ (1 / 2 : ℝ)) ^ 2 = 𝔪 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hYsq : Y ^ 2 ≤ 𝔪 := hYhalf ▸ pow_le_pow_left₀ hY0.le hYm 2
  have hYm' : Y ≤ 𝔪 := hYm.trans (by
    calc 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one _)
  have hmass : ∀ x, d.mass x = Y ^ 3 * Real.exp (-s) * d.y x ^ 2 / 𝔪 ^ 2 := fun x => by
    simp only [RespData.mass, RespData.h, hβ, hdm, remVar]
    field_simp
  refine ⟨?_, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [stb_card]
    refine (stb_l2_le h𝔪0 hl).trans ((Real.rpow_le_rpow_of_exponent_le h𝔪1
      (by linarith : 2 * B₀ + 2 ≤ 2 * B₀ + 64)).trans (hkey _ (by linarith)))
  · refine hUi.trans ?_
    have hes : (𝔪 ^ (60 : ℕ))⁻¹ ≤ Real.exp (-s) := by
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      calc Real.exp s ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
        _ = 𝔪 ^ (60 : ℕ) := by
            rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
              Real.exp_log (by positivity)]
    obtain ⟨hy1, -⟩ := hy x
    rw [hmass, le_div_iff₀ (by positivity)]
    have hY3 : c₀ ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hc₀.le hY 3
    have hy2 : (3 / 4 : ℝ) ^ 2 ≤ d.y x ^ 2 := pow_le_pow_left₀ (by norm_num) hy1 2
    have e64 : 𝔪 ^ (64 : ℕ) = 𝔪 ^ (60 : ℕ) * 𝔪 ^ 2 * 𝔪 ^ 2 := by ring
    have h60 : 0 < 𝔪 ^ (60 : ℕ) := by positivity
    have hcm : 1 ≤ c₀ ^ 3 * 𝔪 ^ 2 * (9 / 16) := by
      have h1 : 4 ≤ c₀ ^ 3 * 𝔪 := by
        rw [div_le_iff₀ (by positivity)] at h𝔪c
        linarith
      have h2 : 4 * 2048 ≤ c₀ ^ 3 * 𝔪 * 𝔪 := mul_le_mul h1 h𝔪 (by norm_num) (by positivity)
      nlinarith
    calc (𝔪 ^ (64 : ℕ))⁻¹ * 𝔪 ^ 2 = (𝔪 ^ (60 : ℕ))⁻¹ * (𝔪 ^ 2)⁻¹ := by
          rw [e64]
          field_simp
      _ ≤ (𝔪 ^ (60 : ℕ))⁻¹ * (c₀ ^ 3 * (9 / 16)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          linarith
      _ = c₀ ^ 3 * (𝔪 ^ (60 : ℕ))⁻¹ * (3 / 4) ^ 2 := by ring
      _ ≤ Y ^ 3 * Real.exp (-s) * d.y x ^ 2 := by gcongr
  · refine le_trans ?_ hU
    obtain ⟨hy1, hy2⟩ := hy x
    have hy0 : 0 ≤ d.y x := by linarith
    rw [hmass, div_le_iff₀ (by positivity)]
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hY3 : Y ^ 3 ≤ 𝔪 ^ 2 := by
      calc Y ^ 3 = Y ^ 2 * Y := by ring
        _ ≤ 𝔪 * 𝔪 := mul_le_mul hYsq hYm' hY0.le h𝔪0.le
        _ = 𝔪 ^ 2 := by ring
    calc Y ^ 3 * Real.exp (-s) * d.y x ^ 2 ≤ 𝔪 ^ 2 * 1 * (5 / 4) ^ 2 := by gcongr
      _ ≤ 𝔪 ^ 2 * 𝔪 ^ 2 := by
          have : (2048 : ℝ) ^ 2 ≤ 𝔪 ^ 2 := pow_le_pow_left₀ (by norm_num) h𝔪 2
          nlinarith [pow_pos h𝔪0 2]
      _ ≤ 𝔪 ^ (64 : ℕ) * 𝔪 ^ 2 := by gcongr
  · refine hUi.trans ?_
    rw [hdm, le_div_iff₀ hY0]
    have : (𝔪 ^ (64 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h𝔪1)
    calc (𝔪 ^ (64 : ℕ))⁻¹ * Y ≤ 1 * 𝔪 := mul_le_mul this hYm' hY0.le (by norm_num)
      _ = 𝔪 := one_mul _
  · refine le_trans ?_ hU
    rw [hdm, div_le_iff₀ hY0]
    have h1 : 1 ≤ 𝔪 * Y := by
      rw [div_le_iff₀ hc₀] at h𝔪i
      exact h𝔪i.trans (mul_le_mul_of_nonneg_left hY h𝔪0.le)
    calc 𝔪 ≤ 𝔪 * (𝔪 * Y) := le_mul_of_one_le_right h𝔪0.le h1
      _ = 𝔪 ^ 2 * Y := by ring
      _ ≤ 𝔪 ^ (64 : ℕ) * Y := mul_le_mul_of_nonneg_right hm2 hY0.le

/-! ### The tests of a stage -/

set_option maxHeartbeats 1000000 in
-- the frame constants are shared by the tests and by the recursion on the good set
/-- §14.4 of Proposition 8 [wa:prop]: the tests of a stage (the maxima over the stage of the
martingale primitives and of the second-order chaos of `V_j`, `j ≤ n₀`, in every row, at the nodes
where the bounds of the bundle hold) are causal, adapted and fail with probability at most
`𝔪^{−D_*}/64` given the past, and on them (14.10) [wa:displacement] holds in integrated form on the
stage as long as the bundle held. -/
theorem displacement_tests (U : UnitFrame) (c₀ C₀ cf Cf cg : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hU : U.OK c₀ C₀ cf Cf cg) (t2 : Tier2) (Ab : ℝ) (hAb : 1 ≤ Ab) (t4 : Tier4) (ht4 : t4.OK)
    (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ) (h5 : Step5 B₀ DS aρ CF Cc) (t6 : Tier6) (ht6 : t6.OK) (L₀ : ℝ)
    (hL₀ : t6.L₀s ≤ L₀) (t8 : Tier8) (ht8 : t8.OK 0 1 (dExp / 400)) (η : ℝ) (hη : 0 < η) :
    ∃ Ag 𝔪₀ : ℝ, 1 ≤ Ag ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let s₀ := dExp * Real.log 𝔟
    let Λ := Real.log 𝔪
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs),
    StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc) T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc ℰ →
    ∀ A B : ℝ → ℝ,
      CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
    let c : Ctx :=
      ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
    let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    ∀ (ω : GridSpace (Site l) n Ωs) (r e : ℕ), r < N → ω ∈ T ℰ r → k r ≤ e → e ≤ k (r + 1) →
      let D := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r
      (∀ i, k r ≤ i → i < e → ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀
        (d₀.β / d₀.m) m (D (k r)) (gridTime g (k r)) (D i) (gridTime g i)) →
      displacement_Rec 𝔟 s₀ η t4.n₀ g D (k r) e := by
  obtain ⟨hbase, hroot, -, -, hdelta, -⟩ := hU
  have hB₀ : 31 ≤ B₀ := h5.1
  have hDS : 0 < DS := h5.2.1
  have haρ : 19 ≤ aρ := h5.2.2.1
  obtain ⟨-, -, -, -, hL₀s, hτ6, hδR, hζm, hζm1, haac, -⟩ := ht6
  obtain ⟨-, -, hC8, hϑ8, -⟩ := ht8
  have hL₀0 : 0 < L₀ := hL₀s.trans_le hL₀
  have hn₀ : 1 ≤ t4.n₀ := ht4.1
  obtain ⟨n₀, hn₀e⟩ : ∃ n₀, n₀ = t4.n₀ := ⟨_, rfl⟩
  rw [← hn₀e] at hn₀ ⊢
  have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Ab * (2 * B₀ + 64) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact mul_pos hAb0 (by linarith)
  obtain ⟨KW, hKW⟩ : ∃ K : ℝ, K = 2 ^ 800 * (1 + ((t6.δR * t6.ζm) ^ 800)⁻¹) := ⟨_, rfl⟩
  obtain ⟨C₁, A₁, hC₁, hA₁, hstep⟩ := displacementDrift_step (4 / 3) (by norm_num) n₀
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := displacementTests_branch
  choose Cj hCj hco using fun j : ℕ =>
    displacementDrift_coeff (4 / 3) a KW (j + 1) (by norm_num) ha0 (Nat.succ_pos j)
  obtain ⟨Cst, hCst⟩ : ∃ C : ℝ, C = (∑ j ∈ Finset.range n₀, Cj j) + 1 := ⟨_, rfl⟩
  have hCst0 : 0 < Cst := by
    rw [hCst]
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range n₀) => (hCj j).le
    linarith
  have hCjle : ∀ j < n₀, Cj j ≤ Cst := fun j hj => by
    rw [hCst]
    have := Finset.single_le_sum (fun j _ => (hCj j).le) (Finset.mem_range.2 hj)
    linarith
  obtain ⟨a₂, ha₂⟩ : ∃ e : ℕ, e = ⌈A⌉₊ + 2 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ e : ℕ, e = ⌈A₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨eK, heK⟩ : ∃ e : ℕ, e = (9 * a₂ + 1) * n₀ + 201 := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ K : ℝ, K = 8 * (8 * 4718592 * (Cd + 16) ^ 9) ^ n₀ := ⟨_, rfl⟩
  obtain ⟨eM, heM⟩ : ∃ e : ℕ, e = eK + a₁ + 202 := ⟨_, rfl⟩
  obtain ⟨Mc, hMc⟩ : ∃ M : ℝ, M = 2 * (n₀ : ℝ) + 202 + 2 * Kc + 2 * C₁ := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    positivity
  have hMc0 : 0 ≤ Mc := by
    have : 0 ≤ C₁ := by linarith
    rw [hMc]
    positivity
  obtain ⟨Ag, hAg⟩ : ∃ A : ℝ, A = 4 * (eM : ℝ) + 4 * aρ + DS + 2 * (eK : ℝ) + 16 := ⟨_, rfl⟩
  obtain ⟨tol, htol⟩ : ∃ t : ℝ, t = η / 4 := ⟨_, rfl⟩
  have htol0 : 0 < tol := by
    rw [htol]
    linarith
  have heM0 : (0 : ℝ) ≤ eM := Nat.cast_nonneg _
  have heK0 : (0 : ℝ) ≤ eK := Nat.cast_nonneg _
  have hAg1 : 1 ≤ Ag := by
    rw [hAg]
    linarith
  obtain ⟨m₁, hm₁⟩ := hbase Ab
  obtain ⟨m₂, hm₂⟩ := hroot Ab
  obtain ⟨m₃, hm₃⟩ := hdelta t8 hϑ8 (by linarith) (1 / 4) (by norm_num) Ab
  obtain ⟨MY, -, hMY⟩ := stb_log_large (K0 := 2 * C₀) (K1 := C₀) (K2 := 1) (e := 1 / 2)
    (by positivity) hC₀.le one_pos (by norm_num)
  obtain ⟨Mf, -, hMf⟩ := stb_log_large (K0 := Real.log (384 * n₀))
    (K1 := (2 * B₀ + 2 + DS) * Ab) (K2 := 64 * Cst ^ 2 * L₀ / tol ^ 2) (e := dExp / 25000)
    (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) hAb0.le) (by positivity)
    (by norm_num [dExp])
  obtain ⟨M48, -, hM48⟩ := stb_log_large (K0 := 1) (K1 := 1) (K2 := 1) (e := dExp / 48)
    zero_le_one zero_le_one one_pos (by norm_num [dExp])
  obtain ⟨Me, -, hMe⟩ := displacementTests_small (e := dExp / 50000)
    (c := min 1 (η / (8 * L₀)) / (2 * Cst)) (by norm_num [dExp])
    (div_pos (lt_min one_pos (by positivity)) (by positivity))
  obtain ⟨Mq, -, hMq⟩ := displacementTests_small (e := dExp / 10000) (c := 1 / 4)
    (by norm_num [dExp]) (by norm_num)
  obtain ⟨Mb, hMb⟩ : ∃ M : ℝ, M = |Mf| + |M48| + |Me| + |Mq| + 3 := ⟨_, rfl⟩
  obtain ⟨F12, hF12⟩ : ∃ t : ℝ, t = 24 * (Nat.factorial 12 * 2 ^ 12) := ⟨_, rfl⟩
  have hF120 : 0 ≤ F12 := by
    rw [hF12]
    positivity
  obtain ⟨Cm, hCm⟩ : ∃ C : ℝ, C = 4000 / 3 + 2 * (C₀ + 2 / c₀) + 4 / c₀ ^ 3 + 1 / c₀ +
      F12 + 2048 + (2 * C₁ + 1) + (200 * Mc + 10 ^ 4) +
      16 * L₀ / η + 1536 * n₀ * Kc ^ 2 / tol ^ 2 + |MY| := ⟨_, rfl⟩
  refine ⟨Ag, max (max (max m₁ m₂) (max m₃ Cm)) (Mb ^ Ab), hAg1,
    fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ
  obtain ⟨h𝔪12, h𝔪b⟩ := max_le_iff.1 h𝔪
  obtain ⟨h𝔪a, h𝔪c⟩ := max_le_iff.1 h𝔪12
  obtain ⟨h𝔪₁, h𝔪₂⟩ := max_le_iff.1 h𝔪a
  obtain ⟨h𝔪₃, h𝔪C⟩ := max_le_iff.1 h𝔪c
  have hs1 : 0 ≤ 2 * (C₀ + 2 / c₀) := by positivity
  have hs2 : 0 ≤ 4 / c₀ ^ 3 := by positivity
  have hs3 : 0 ≤ 1 / c₀ := by positivity
  have hs5 : 0 ≤ 2 * C₁ + 1 := by linarith
  have hs6 : 0 ≤ 200 * Mc + 10 ^ 4 := by positivity
  have hs7 : 0 ≤ 16 * L₀ / η := by positivity
  have hs8 : 0 ≤ 1536 * n₀ * Kc ^ 2 / tol ^ 2 := by positivity
  have hs9 : 0 ≤ |MY| := abs_nonneg _
  have c4000 : 4000 / 3 ≤ 𝔪 := by linarith
  have cC : 2 * (C₀ + 2 / c₀) ≤ 𝔪 := by linarith
  have cc3 : 4 / c₀ ^ 3 ≤ 𝔪 := by linarith
  have cci : 1 / c₀ ≤ 𝔪 := by linarith
  have c24' : F12 ≤ 𝔪 := by linarith
  have c24 : (24 : ℝ) * (Nat.factorial 12 * 2 ^ 12) ≤ 𝔪 := hF12 ▸ c24'
  have c2048 : 2048 ≤ 𝔪 := by linarith
  have cC1 : 2 * C₁ + 1 ≤ 𝔪 := by linarith
  have cMc : 200 * Mc + 10 ^ 4 ≤ 𝔪 := by linarith
  have cL : 16 * L₀ / η ≤ 𝔪 := by linarith
  have cK : 1536 * n₀ * Kc ^ 2 / tol ^ 2 ≤ 𝔪 := by linarith
  have cMY : MY ≤ 𝔪 := by
    have := le_abs_self MY
    linarith
  obtain ⟨h𝔟0, -, h𝔪𝔟, -, hl32, hlB, -, hmesh, hdiv⟩ :=
    hm₁ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h𝔪₁ hfr
  obtain ⟨hcY, hYC, hRe⟩ := hm₂ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h𝔪₂ hfr
  obtain ⟨-, hΔ⟩ := hm₃ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k h𝔪₃ hfr
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hMb3 : 3 ≤ Mb := by
    rw [hMb]
    linarith [abs_nonneg Mf, abs_nonneg M48, abs_nonneg Me, abs_nonneg Mq]
  have h𝔟Mb : Mb ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟0.le hAb0).1 (h𝔪b.trans h𝔪𝔟)
  have h𝔟f : Mf ≤ 𝔟 := by
    linarith [le_abs_self Mf, abs_nonneg M48, abs_nonneg Me, abs_nonneg Mq]
  have h𝔟48 : M48 ≤ 𝔟 := by
    linarith [le_abs_self M48, abs_nonneg Mf, abs_nonneg Me, abs_nonneg Mq]
  have h𝔟e : Me ≤ 𝔟 := by
    linarith [le_abs_self Me, abs_nonneg Mf, abs_nonneg M48, abs_nonneg Mq]
  have h𝔟q : Mq ≤ 𝔟 := by
    linarith [le_abs_self Mq, abs_nonneg Mf, abs_nonneg M48, abs_nonneg Me]
  have h𝔟1 : 1 < 𝔟 := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc₀ hcY
  have hYs : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    have h1 := hMY 𝔪 cMY
    rw [div_one] at h1
    exact (hYC.trans (le_of_eq (by ring))).trans h1
  have hY3 : m.im ^ 3 ≤ 𝔪 ^ 2 := by
    calc m.im ^ 3 ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_left₀ hY0.le hYs 3
      _ = 𝔪 ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
          norm_num
      _ ≤ 𝔪 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 ^ 2 := Real.rpow_two _
  have hhh : ∀ t : ℝ, 0 ≤ t → m.im ^ 3 * (1 / 𝔪) ^ 2 * Real.exp (-t) ≤ 1 := by
    intro t ht
    have h1 : m.im ^ 3 * (1 / 𝔪) ^ 2 ≤ 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hY3
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have h𝔪64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    rw [show 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hl32 2
  have h𝔪V : 𝔪 ≤ V := by
    rw [hVdef]
    exact le_trans (le_self_pow₀ h𝔪1 (by norm_num)) h𝔪64
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have hlV : (l : ℝ) ^ 2 ≤ V := hVdef.ge
  have hVm : ‖m‖ + m.im + 2 / m.im ≤ V := by
    have h1 : ‖m‖ ≤ C₀ + m.im := by
      refine (Complex.norm_le_abs_re_add_abs_im m).trans ?_
      rw [abs_of_pos hY0]
      linarith
    have h2 : 2 / m.im ≤ 2 / c₀ := by gcongr
    have h3 : 4 * 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 := by
      have e : (𝔪 ^ (1 / 2 : ℝ)) ^ 2 = 𝔪 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
      have h4 : 0 ≤ 𝔪 ^ (1 / 2 : ℝ) := Real.rpow_nonneg h𝔪0.le _
      have h5 : 4 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
        refine (pow_le_pow_iff_left₀ (by norm_num) h4 two_ne_zero).1 ?_
        rw [e]
        linarith
      calc 4 * 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h5 h4
        _ = 𝔪 := by rw [← sq, e]
    linarith
  have hρ : ρ = V ^ (-aρ) := by rw [hVdef]
  have hρ0 : 0 < ρ := hρ ▸ Real.rpow_pos_of_pos hV0 _
  have hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := by
    have h1 : ρ ≤ V ^ (-19 : ℝ) := hρ ▸ Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : V ^ (-19 : ℝ) = V ^ (-18 : ℝ) * V⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hV0]
      norm_num
    have h3 : V⁻¹ ≤ 1 / (1000 * (4 / 3)) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    rw [h2] at h1
    refine h1.trans ?_
    rw [mul_comm (1 / (1000 * (4 / 3) : ℝ))]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hV0.le _)
  have hk : StrictMono k := hdiv.1
  obtain ⟨OK, hOKdef⟩ : ∃ OK : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) →
      GridSpace (Site l) n Ωs → ℕ → Prop, OK = fun ℰ ω i =>
        displacement_Good 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m
          (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i) := ⟨_, rfl⟩
  obtain ⟨obs, hobsdef⟩ : ∃ obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ),
      obs = (List.range n₀).map fun jj => displacement_obsV (l := l) m.im 𝔪 𝔟 s₀ (jj + 1) :=
    ⟨_, rfl⟩
  have hobsB : ∀ X ∈ obs, stepTestProb_ObsBorel X := fun X hX => by
    rw [hobsdef] at hX
    obtain ⟨jj, -, rfl⟩ := List.mem_map.1 hX
    exact displacementTests_meas_X _ _ _ _ _
  have hmem : ∀ jj < n₀, displacement_obsV (l := l) m.im 𝔪 𝔟 s₀ (jj + 1) ∈ obs :=
    fun jj hjj => by
      rw [hobsdef]
      exact List.mem_map.2 ⟨jj, List.mem_range.2 hjj, rfl⟩
  have hof : ∀ X ∈ obs, ∃ jj < n₀, X = displacement_obsV (l := l) m.im 𝔪 𝔟 s₀ (jj + 1) := by
    intro X hX
    rw [hobsdef] at hX
    obtain ⟨jj, hjj, rfl⟩ := List.mem_map.1 hX
    exact ⟨jj, List.mem_range.1 hjj, rfl⟩
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hfacts : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      let H0 := stageBase m.im (oneCell ℰ) ω (j + 1)
      let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i)
      let ν₀ := (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0
      let d := stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i
      ∃ U : Set ((Site l → ℝ) × ℝ),
        (RealSym H0 ∧ IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
          InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) ∧
          FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V ∧
          d = baseData H0 E (1 / 𝔪) m.im p ν₀ ∧ InvBound d (4 / 3) ∧ RootState d ∧
          (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).isSome) ∧
        IsBranch' H0 E (1 / 𝔪) (fun q => (baseStep H0 E (1 / 𝔪) ρ q ν₀).getD 0) U ∧ p ∈ U ∧
        (baseStep H0 E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ ∧
        BaseExpand_Prim H0 E (1 / 𝔪) (fun q => (baseStep H0 E (1 / 𝔪) ρ q ν₀).getD 0) U V
          ((Cd + 16) * V ^ (A + 2)) ∧
        (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V ∧ 0 ≤ gridTime g i := by
    intro ℰ ω j i hji hij hOK hj H0 p ν₀ d
    rw [hOKdef] at hOK
    obtain ⟨hRS, hroot', hinv, hcap, hd, hinvd, hrs, hsome⟩ := displacementTests_node E 𝔪 𝔟 ρ V m
      g (oneCell ℰ) k ω j i hk h𝔪0 hY0 h𝔟1 hji hij hOK.1 hOK.2.1 hVm
    obtain ⟨hst1, -⟩ := stb_stage g hdiv hj h𝔟1.le h𝔪1 h𝔪64
    obtain ⟨ht0, -, hrem⟩ := hst1 i hji hij
    have hrem' : (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V := hrem.trans hlV
    obtain ⟨U', hU1, hU2, hU3, hU4⟩ := hbr l H0 E (1 / 𝔪) V ρ p ν₀ hRS hγ hlV (by linarith)
      hrem' hroot' hinv hcap hρ0 hρle
    exact ⟨U', ⟨hRS, hroot', hinv, hcap, hd, hinvd, hrs, hsome⟩, hU1, hU2, hU3, hU4, hrem', ht0⟩
  have hX : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i jj : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      ∀ Z, stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
          (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i Z =
        baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
          (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
          ((stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0) (Z, gridTime g i) := by
    intro ℰ ω j i jj hji hij hOK hj Z
    obtain ⟨-, ⟨-, -, -, -, hd, -⟩, -⟩ := hfacts ℰ ω j i hji hij hOK hj
    have hβ : (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).β =
        m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) := by
      rw [hd]
      rfl
    simp only [stageObsFn, displacement_obsV]
    rw [hβ, displacementTests_log hY0.ne' h𝔪0.ne']
    rfl
  have hjet : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      ∀ jj < n₀, ∀ a b : Site l,
      let F : (Site l → ℝ) → ℂ := fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
        (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i Z a b
      ContDiffAt ℝ 2 F (gridX g (1 / 𝔪) i ω) ∧
        (∀ y, ‖fderiv ℝ F (gridX g (1 / 𝔪) i ω) (Pi.single y 1)‖ ≤ Kc * V ^ eK) ∧
        ∀ y y', ‖iteratedFDeriv ℝ 2 F (gridX g (1 / 𝔪) i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤
          Kc * V ^ eK := by
    intro ℰ ω j i hji hij hOK hj jj hjj a b F
    obtain ⟨U', -, -, hpU, -, hprim, -, ht0⟩ := hfacts ℰ ω j i hji hij hOK hj
    have hjt := displacementTests_jet (R := capLen 𝔟 s₀ (gridTime g i)) (j := jj + 1) (n₀ := n₀)
      hprim hγ hY0 hlV hpU (hhh _ ht0) (le_max_left _ _) (by omega) a b
    have e : F = fun Z => baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
        (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
        ((stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0) (Z, gridTime g i) a b := by
      funext Z
      simp only [F]
      rw [hX ℰ ω j i jj hji hij hOK hj]
    rw [e]
    have hKv : 8 * (8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V) ^ n₀ * V ^ 201 ≤
        Kc * V ^ eK := by
      have h1 : V ^ (A + 2) ≤ V ^ a₂ := by
        refine (Real.rpow_le_rpow_of_exponent_le hV1 ?_).trans_eq (Real.rpow_natCast _ _)
        rw [ha₂]
        push_cast
        linarith [Nat.le_ceil A]
      have h2 : 8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V ≤
          8 * 4718592 * (Cd + 16) ^ 9 * V ^ (9 * a₂ + 1) := by
        calc 8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V
            ≤ 8 * 4718592 * ((Cd + 16) * V ^ a₂) ^ 9 * V := by gcongr
          _ = 8 * 4718592 * (Cd + 16) ^ 9 * V ^ (9 * a₂ + 1) := by
              rw [mul_pow, ← pow_mul, pow_succ, mul_comm 9 a₂]
              ring
      calc 8 * (8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V) ^ n₀ * V ^ 201
          ≤ 8 * (8 * 4718592 * (Cd + 16) ^ 9 * V ^ (9 * a₂ + 1)) ^ n₀ * V ^ 201 := by
            gcongr
        _ = Kc * V ^ eK := by
            rw [hKc, heK, mul_pow, ← pow_mul, pow_add]
            ring
    exact ⟨hjt.1, fun y => (hjt.2.1 y).trans hKv, fun y y' => (hjt.2.2 y y').trans hKv⟩
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = 2 * Cst * 𝔟 ^ (-(dExp / 50000)) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ t : ℝ, t = 4 * Cst ^ 2 * 𝔟 ^ (-(dExp / 25000)) := ⟨_, rfl⟩
  have h𝔟p : 0 < 𝔟 := h𝔟0
  have hθ0 : 0 < θ := by
    rw [hθ]
    have := Real.rpow_pos_of_pos h𝔟p (-(dExp / 25000))
    positivity
  have hε0 : 0 ≤ ε := by
    rw [hε]
    have := Real.rpow_pos_of_pos h𝔟p (-(dExp / 50000))
    positivity
  have hε1 : ε ≤ min 1 (η / (8 * L₀)) := by
    have h := hMe 𝔟 h𝔟e
    rw [le_div_iff₀ (by positivity)] at h
    rw [hε]
    linarith
  have hcoef : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      ∀ jj < n₀, ∀ x : Site l,
      let F := baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
        (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
        ((stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0)
      let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i)
      let d := stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i
      ‖genM (1 / 𝔪) F p x x -
          ((-(((jj + 1 : ℕ) : ℝ) + 200) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) d x +
            ((jj + 1 : ℕ) : ℝ) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) d x : ℝ) : ℂ)‖ ≤
          ε ∧
        ∑ y, ‖noiseM (1 / 𝔪) F p y x x‖ ^ 2 ≤ θ := by
    intro ℰ ω j i hji hij hOK hj jj hjj x F p d
    obtain ⟨U', ⟨hRS, -, -, -, hd, hinvd, hrs, -⟩, hbranch, hpU, hνp, -, -, ht0⟩ :=
      hfacts ℰ ω j i hji hij hOK hj
    rw [hOKdef] at hOK
    obtain ⟨hfield, -, hJ, hKWd, hCline⟩ := hOK
    have eD : baseBranch (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im
        (fun q => (baseStep (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) ρ q
          ((stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0)).getD 0) p = d := by
      unfold baseBranch
      exact (congrArg (baseData (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im p) hνp).trans
        hd.symm
    have hsize : PolySize d 𝔟 a := by
      rw [ha]
      obtain ⟨hst1, -⟩ := stb_stage g hdiv hj h𝔟1.le h𝔪1 h𝔪64
      refine displacementTests_poly d (Y := m.im) (s := gridTime g i) (c₀ := c₀) (𝔪 := 𝔪)
        ?_ ?_ ?_ hc₀ hcY hYs ht0 (hst1 i hji hij).2.1 c2048 cc3 cci hlB h𝔪𝔟 h𝔟1.le
        (by linarith)
      · simp only [d]
        rw [hd]
        rfl
      · simp only [d]
        rw [hd]
        rfl
      · intro y
        have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY0.ne']
        have h3 := Complex.abs_im_le_norm (d.ν y - m / (m.im : ℂ))
        rw [Complex.sub_im, h2] at h3
        have h1 := abs_le.1 (h3.trans (hfield y))
        change 3 / 4 ≤ (d.ν y).im ∧ (d.ν y).im ≤ 5 / 4
        constructor <;> linarith [h1.1, h1.2]
    have hst : BranchState' (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im a (4 / 3) 𝔟
        (fun q => (baseStep (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) ρ q
          ((stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0)).getD 0) U' p := by
      refine ⟨hRS, hγ, hY0, h𝔟1, hbranch, hpU, ?_, ?_⟩
      · rw [eD]
        exact hinvd
      · rw [eD]
        exact hsize
    have hm0 : 0 < d.m := hrs.2.1
    have hJm : d.J 0 ≤ d.m := hJ.trans (mul_le_of_le_one_right hm0.le
      (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp])))
    have hR : 0 < capLen 𝔟 s₀ (gridTime g i) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h := hco jj l (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im 𝔟
      (capLen 𝔟 s₀ (gridTime g i)) (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000))) _ U' p hR hst
      (by rw [eD]; exact hJm) (by rw [eD]; exact hKWd) (by rw [eD]; exact hCline) x
    rw [eD] at h
    obtain ⟨h1, h2⟩ := h
    have hJ0 : 0 ≤ d.J 0 := by
      refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg hrs.1.le hm0.le) (sq_nonneg _)
      · simp
    have hq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
      have h3 : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
        rw [div_le_iff₀ hm0, mul_comm]
        exact hJ
      refine (Real.sqrt_le_sqrt h3).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟p.le]
      ring_nf
    have hq' : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 50000)) :=
      hq.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp]))
    have he : d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) * d.J 0 ^ (1 / 4 : ℝ) /
        Real.sqrt d.m ≤ 𝔟 ^ (-(dExp / 50000)) := by
      have h3 : d.J 0 ^ (1 / 4 : ℝ) ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 48)) := by
        refine (Real.rpow_le_rpow hJ0 hJ (by norm_num)).trans_eq ?_
        rw [Real.mul_rpow hm0.le (Real.rpow_nonneg h𝔟p.le _), ← Real.rpow_mul h𝔟p.le]
        ring_nf
      have h4 : d.m ^ (1 / 4 : ℝ) * d.m ^ (1 / 4 : ℝ) = Real.sqrt d.m := by
        rw [← Real.rpow_add hm0, Real.sqrt_eq_rpow]
        norm_num
      have h5 : 𝔟 ^ (-(dExp / 48)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp])
      have h6 : 0 ≤ 𝔟 ^ (-(dExp / 50000)) := Real.rpow_nonneg h𝔟p.le _
      have h7 : 0 ≤ d.m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm0.le _
      rw [div_le_iff₀ (Real.sqrt_pos.2 hm0)]
      calc _ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) *
            (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 48))) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg h7 h6)
        _ = 𝔟 ^ (-(dExp / 50000)) * 𝔟 ^ (-(dExp / 48)) *
            (d.m ^ (1 / 4 : ℝ) * d.m ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 𝔟 ^ (-(dExp / 50000)) * 1 * Real.sqrt d.m := by
            rw [h4]
            gcongr
        _ = _ := by ring
    have hlog : (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 50000)) := by
      have h3 := hM48 𝔟 h𝔟48
      rw [div_one, one_mul] at h3
      calc _ ≤ 𝔟 ^ (dExp / 48) * 𝔟 ^ (-(dExp / 24)) :=
            mul_le_mul h3 hq (Real.sqrt_nonneg _) (Real.rpow_nonneg h𝔟p.le _)
        _ = 𝔟 ^ (-(dExp / 48)) := by
            rw [← Real.rpow_add h𝔟p]
            ring_nf
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
    have he0 : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) * d.J 0 ^ (1 / 4 : ℝ) /
        Real.sqrt d.m := by
      have := Real.rpow_nonneg hm0.le (1 / 4 : ℝ)
      have := Real.rpow_nonneg h𝔟p.le (-(dExp / 50000))
      have := Real.rpow_nonneg hJ0 (1 / 4 : ℝ)
      positivity
    have hlog0 : 0 ≤ (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) :=
      mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg h𝔟1.le)) (Real.sqrt_nonneg _)
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · refine (mul_le_mul (hCjle jj hjj) (add_le_add hlog he) (add_nonneg hlog0 he0)
        hCst0.le).trans_eq ?_
      rw [hε]
      ring
    · have h3 := mul_le_mul (hCjle jj hjj) (add_le_add hq' he)
        (add_nonneg (Real.sqrt_nonneg _) he0) hCst0.le
      refine (pow_le_pow_left₀ (mul_nonneg (hCj jj).le
        (add_nonneg (Real.sqrt_nonneg _) he0)) h3 2).trans_eq ?_
      have e : (𝔟 ^ (-(dExp / 50000))) ^ 2 = 𝔟 ^ (-(dExp / 25000)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟p.le]
        ring_nf
      rw [hθ, ← e]
      ring
  refine ⟨fun ℰ r => {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k (OK ℰ) obs obs tol tol ω r},
    ⟨?_, fun ℰ hℰ => ?_⟩, ?_⟩
  · intro ℰ ℰ' j ω h
    have hag : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
        (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' => ⟨rfl, funext fun _ => h j' hj'⟩
    refine stepTestProb_stageTestOK_congr E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') k hk (OK ℰ)
      (OK ℰ') obs obs tol tol ω j (fun r hr => ?_) (fun i hi hi' X =>
        (stepTestProb_local_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k hk ω j hag i hi
          hi').2 X)
    have h2 := ((stepTestProb_node_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k hk ω j
      hag).2 (k j + r) (Nat.le_add_right _ _) (by omega)).2
    simp only [hOKdef, h2]
  · have hsym := hℰ.1.1
    have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ =>
      hℰ.1.2 j
    have hV' : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
      measurable_const
    have hOKm : ∀ i, MeasurableSet[gridPast i] {ω | OK ℰ ω i} := by
      intro i
      obtain ⟨-, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk.monotone hΦ hV' i
      have e : ∀ ω, stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i =
          ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
            (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).G,
            (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν⟩ := fun ω => by
        unfold stageData
        split_ifs <;> rfl
      have h := displacementTests_meas_good (mα := gridPast i) 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m
        (1 / (1 / 𝔪 * m.im)) (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i))
        (fun a b => stp_meas_matrix.1 hG a b) (fun a => (measurable_pi_apply a).comp hν)
      have eset : {ω | OK ℰ ω i} = {ω | displacement_Good 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m
          ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
            (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).G,
            (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν⟩} := by
        ext ω
        rw [hOKdef]
        exact iff_of_eq (congrArg (displacement_Good 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m)
          (e ω))
      rw [eset]
      exact h
    have hbefore : ∀ j ω i, k j ≤ i → i < k j + stageStop (OK ℰ ω) k j →
        OK ℰ ω i ∧ i < k (j + 1) := by
      intro j ω i h1 h2
      have h3 := stepTestProb_stop_le (OK ℰ ω) k j
      have h4 := hk (Nat.lt_add_one j)
      have h5 := stepTestProb_stop_ok (OK ℰ ω) k j (r := i - k j) (by omega)
      rw [Nat.add_sub_cancel' h1] at h5
      exact ⟨h5, by omega⟩
    have hjet' : ∀ j < N, ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ℰ ω) k j →
        ∀ a b : Site l,
        let F : (Site l → ℝ) → ℂ := fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b
        ContDiffAt ℝ 2 F (gridX g (1 / 𝔪) i ω) ∧
          (∀ y, ‖fderiv ℝ F (gridX g (1 / 𝔪) i ω) (Pi.single y 1)‖ ≤ Kc * V ^ eK) ∧
          ∀ y y', ‖iteratedFDeriv ℝ 2 F (gridX g (1 / 𝔪) i ω)
            ![Pi.single y 1, Pi.single y' 1]‖ ≤ Kc * V ^ eK := by
      intro j hj X hXm ω i h1 h2 a b
      obtain ⟨jj, hjj, rfl⟩ := hof X hXm
      obtain ⟨hO, h3⟩ := hbefore j ω i h1 h2
      exact hjet ℰ ω j i h1 h3 hO hj jj hjj a b
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · exact stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY0.ne'
        (OK ℰ) obs obs tol tol j (fun i hi => gridPast_mono hi.le _ (hOKm i)) hobsB hobsB
        (fun X hXm ω i h1 h2 a b =>
          (hjet' j hj X hXm ω i h1 h2 a b).1.differentiableAt (by norm_num))
        (fun X hXm ω i h1 h2 a b => (hjet' j hj X hXm ω i h1 h2 a b).1)
    · obtain ⟨-, hdur⟩ := stb_stage g hdiv hj h𝔟1.le h𝔪1 h𝔪64
      have hbrk : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ℰ ω) k j →
          ∀ w : Site l → ℂ,
          g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p,
              ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
            θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
          g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p,
              ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
            θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
        intro X hXm ω i h1 h2 w
        obtain ⟨jj, hjj, rfl⟩ := hof X hXm
        obtain ⟨hO, h3⟩ := hbefore j ω i h1 h2
        obtain ⟨D, hDdef⟩ : ∃ D : Site l → Site l → ℂ, D = fun y a => fderiv ℝ (fun Z =>
            stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
              (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i Z a a)
            (gridX g (1 / 𝔪) i ω) (Pi.single y 1) := ⟨_, rfl⟩
        have hD : ∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
            (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i y = diagonal (D y) := by
          intro y
          ext a b
          by_cases hab : a = b
          · subst hab
            rw [diagonal_apply_eq, hDdef]
            rfl
          · rw [diagonal_apply_ne _ hab]
            have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
                (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i Z a b) = fun _ => 0 := by
              funext Z
              rw [hX ℰ ω j i jj h1 h3 hO hj]
              simp only [baseObsFn, displacementDrift_obs, diagonal_apply_ne _ hab]
            change fderiv ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
                (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i Z a b)
              (gridX g (1 / 𝔪) i ω) (Pi.single y 1) = 0
            rw [e]
            simp
        have hvb := (stb_stepVar g hγ.le i).2
        have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
          sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
        have hnoise : ∀ a, remVar (1 / 𝔪) (gridTime g i) * ∑ y, ‖D y a‖ ^ 2 ≤ θ := by
          intro a
          refine le_trans (le_of_eq ?_) (hcoef ℰ ω j i h1 h3 hO hj jj hjj a).2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
              (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i Z a a) = fun Z =>
              baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
                (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
                ((stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0) (Z, gridTime g i) a a := by
            funext Z
            rw [hX ℰ ω j i jj h1 h3 hO hj]
          have hβ : 0 ≤ remVar (1 / 𝔪) (gridTime g i) := mul_nonneg hγ.le (Real.exp_pos _).le
          rw [hDdef]
          simp only [e, noiseM, noiseCoef, of_apply, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hβ]
        simp only [hD]
        refine ⟨stb_diagBracket D hvb hΔs hnoise w, ?_⟩
        simp only [diagonal_conjTranspose]
        refine stb_diagBracket (fun y => star (D y)) hvb hΔs (fun a => ?_) w
        simpa only [Pi.star_apply, norm_star] using hnoise a
      have hfail := stb_stageFail P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY0.ne' h𝔪0 (OK ℰ) hOKm
        obs obs hobsB hobsB (tol := tol) (tolχ := tol) (θ := θ) (T := 2 * L₀) (K := Kc * V ^ eK)
        (M := 1 / 𝔪 * g.mesh) j htol0 htol0 hθ0 (by linarith) hdur
        (fun i => stb_stepVar_mesh g hγ.le i)
        (fun X hXm ω i h1 h2 a b =>
          (hjet' j hj X hXm ω i h1 h2 a b).1.differentiableAt (by norm_num))
        (fun X hXm ω i h1 h2 a b => (hjet' j hj X hXm ω i h1 h2 a b).1) hbrk
        (fun X hXm ω i h1 h2 a a' y y' => (hjet' j hj X hXm ω i h1 h2 a a').2.2 y y')
      have hlen : obs.length = n₀ := by rw [hobsdef, List.length_map, List.length_range]
      rw [hlen] at hfail
      have hmesh' : g.mesh ≤ V ^ (-Ag) := by
        rw [hVdef]
        exact hmesh
      have hm0 : 0 ≤ g.mesh := by
        have h := (stb_stepVar g zero_le_one 0).1.trans (stb_stepVar_mesh g zero_le_one 0)
        rwa [one_mul] at h
      have t1 : 2 * (Fintype.card (Site l) : ℝ) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 192 := by
        refine (stb_rate_draw g (𝔪 := 𝔪) (DS := DS + 1) (Ag := Ag) h𝔪1
          (c24.trans (le_self_pow₀ h𝔪1 two_ne_zero)) (hVdef ▸ h𝔪V) hmesh
          (by rw [hAg]; linarith) (by linarith) (k j) (k (j + 1))).trans ?_
        have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
          rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
        rw [e, div_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg h𝔪0.le _) (by norm_num) (by linarith)
      have t2' : (n₀ : ℝ) * (2 * (Fintype.card (Site l) : ℝ) *
          Real.exp (-tol ^ 2 / (8 * (θ * (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 192 := by
        have hlog := hMf 𝔟 h𝔟f
        have hexp : Real.exp (-tol ^ 2 / (8 * (θ * (2 * L₀)))) ≤
            (384 * (n₀ : ℝ))⁻¹ * 𝔪 ^ (-(2 * B₀ + 2 + DS)) := by
          have e1 : -tol ^ 2 / (8 * (θ * (2 * L₀))) =
              -(𝔟 ^ (dExp / 25000) / (64 * Cst ^ 2 * L₀ / tol ^ 2)) := by
            have h1 := (Real.rpow_pos_of_pos h𝔟p (dExp / 25000)).ne'
            have h2 := hCst0.ne'
            have h3 := hL₀0.ne'
            have h4 := htol0.ne'
            rw [hθ, Real.rpow_neg h𝔟p.le]
            field_simp
            ring
          rw [e1]
          refine (Real.exp_le_exp.2 (neg_le_neg hlog)).trans ?_
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e2 : Real.exp (-((2 * B₀ + 2 + DS) * Ab * Real.log 𝔟)) =
              (𝔟 ^ Ab) ^ (-(2 * B₀ + 2 + DS)) := by
            rw [← Real.rpow_mul h𝔟p.le, Real.rpow_def_of_pos h𝔟p]
            ring_nf
          rw [e2]
          exact Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by linarith)
        have hl2 := stb_l2_le h𝔪0 hlB
        rw [stb_card]
        calc (n₀ : ℝ) * (2 * (l : ℝ) ^ 2 * Real.exp (-tol ^ 2 / (8 * (θ * (2 * L₀)))))
            ≤ (n₀ : ℝ) * (2 * 𝔪 ^ (2 * B₀ + 2) *
                ((384 * (n₀ : ℝ))⁻¹ * 𝔪 ^ (-(2 * B₀ + 2 + DS)))) := by
              have := Real.rpow_nonneg h𝔪0.le (2 * B₀ + 2)
              gcongr
          _ = 𝔪 ^ (-DS) / 192 := by
              have e3 : 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(2 * B₀ + 2 + DS)) = 𝔪 ^ (-DS) := by
                rw [← Real.rpow_add h𝔪0]
                ring_nf
              have h1 : (n₀ : ℝ) ≠ 0 := by linarith
              rw [← e3]
              field_simp
              ring
      have t3 : (n₀ : ℝ) * ((Fintype.card (Site l) : ℝ) ^ 2 *
          (8 * ((1 / 𝔪 * g.mesh) * (1 / 𝔪) * (Fintype.card (Site l) : ℝ) ^ 2 *
            (Kc * V ^ eK) ^ 2) / tol ^ 2)) ≤ 𝔪 ^ (-DS) / 192 := by
        rw [stb_card, ← hVdef]
        have h1 : 8 * n₀ * Kc ^ 2 / tol ^ 2 ≤ V / 192 := by
          have e : 8 * n₀ * Kc ^ 2 / tol ^ 2 = 1536 * n₀ * Kc ^ 2 / tol ^ 2 / 192 := by ring
          rw [e]
          exact div_le_div_of_nonneg_right (cK.trans h𝔪V) (by norm_num)
        have h2 : g.mesh * (1 / 𝔪) ^ 2 ≤ V ^ (-Ag) := by
          have h3 : (1 / 𝔪) ^ 2 ≤ 1 := pow_le_one₀ hγ.le (by rw [div_le_one h𝔪0]; exact h𝔪1)
          exact (mul_le_of_le_one_right hm0 h3).trans hmesh'
        calc (n₀ : ℝ) * (V ^ 2 * (8 * ((1 / 𝔪 * g.mesh) * (1 / 𝔪) * V ^ 2 * (Kc * V ^ eK) ^ 2) /
              tol ^ 2)) = (8 * n₀ * Kc ^ 2 / tol ^ 2) * V ^ (4 + 2 * eK) *
              (g.mesh * (1 / 𝔪) ^ 2) := by
              rw [pow_add, mul_comm 2 eK, pow_mul]
              ring
          _ ≤ V / 192 * V ^ (4 + 2 * eK) * V ^ (-Ag) := by
              have : 0 ≤ g.mesh * (1 / 𝔪) ^ 2 := mul_nonneg hm0 (sq_nonneg _)
              gcongr
          _ = V ^ (((5 + 2 * eK : ℕ) : ℝ) + -Ag) / 192 := by
              rw [Real.rpow_add hV0, Real.rpow_natCast,
                show 5 + 2 * eK = (4 + 2 * eK) + 1 by ring, pow_succ]
              ring
          _ ≤ 𝔪 ^ (-DS) / 192 := by
              refine div_le_div_of_nonneg_right ?_ (by norm_num)
              refine (Real.rpow_le_rpow_of_exponent_le hV1 ?_).trans
                (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪V (by linarith))
              rw [hAg]
              push_cast
              linarith
      intro Ev hEv
      refine (hfail Ev hEv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
      linarith
  · intro ℰ hℰ A' B' _ c d₀ ω r e hr hω _ hek D hProv
    have hsym := hℰ.1.1
    have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j' => funext fun ω' => stageCorrE_oneCell ℰ hsym j' ω'
    have hOKP : ∀ i, k r ≤ i → i < e → OK ℰ ω i ∧
        D i = stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i := by
      intro i h1 h2
      have h3 : i < k (r + 1) := lt_of_lt_of_le h2 hek
      have hD : D i = stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i := by
        change stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i = _
        rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i h1 h3,
          stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hsym ω i]
      refine ⟨?_, hD⟩
      obtain ⟨hOrd, -, -, -, -, -, hRow, hAct, -⟩ := hProv i h1 h2
      rw [hD] at hOrd hRow hAct
      obtain ⟨hf, -, -, hQ, -, hJ, hB, -⟩ := hOrd
      have hfield : ∀ x, ‖(stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν x -
          m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x => (hf x).trans hΔ
      have hsome : (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).isSome := by
        refine displacement_isSome (m := m) hY0 (Δ := 1 / 4) (by norm_num) fun x => ?_
        have h := hfield x
        have e' : (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν x =
            (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0 x / (m.im : ℂ) := by
          have h0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le r)).trans h1)
          unfold stageData
          rw [ite_eq_right h0]
          rfl
        rwa [e'] at h
      have hrs : RootState (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i) :=
        (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪0 hY0 h𝔟1 ω).2 i
          ((hk.monotone (Nat.zero_le r)).trans h1) hsome
      have hR : 0 < capLen 𝔟 s₀ (gridTime g i) := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hζ : t6.ζm ≤ zetaRamp t6.ζm (gridTime g (k r)) (gridTime g i) := by
        refine le_min hζm1 (le_mul_of_one_le_right hζm.le (Real.one_le_exp ?_))
        have := stb_time_mono g h1
        linarith
      rw [hOKdef]
      set d := stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i with hd
      refine ⟨hfield, ?_, hJ.trans hB, fun x => ?_, fun v => ?_⟩
      · intro v
        exact (hQ v).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.rpow_nonneg h𝔟p.le _) (hMq 𝔟 h𝔟q) 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      · rw [hKW]
        exact displacement_moment hrs hR (mul_pos hδR hζm)
          (mul_le_mul_of_nonneg_left hζ hδR.le) hτ6.le hRow x
      · obtain ⟨F, hF⟩ : (Fam : Set (Site l → ℝ)).Nonempty := ⟨_, hFam.2.1 ⟨0, rfl⟩⟩
        obtain ⟨-, -, t₁, t₂, ht, h1', h2'⟩ := hAct 0 le_rfl haac.le F hF 1 (Or.inl rfl)
        have h0 : ∀ (ζ R σ : ℝ), conjW d 0 ζ t6.bS R σ F = 1 := fun ζ R σ => by
          simp [conjW, expWeight]
        simp only [h0, one_mul, mul_one] at h1' h2'
        have hmass : ∀ a, 0 < d.mass a := (field_markov d hrs).2.2.2.2.1
        have ht2 : 0 ≤ t₂ := by
          have h4 : 0 < Real.sqrt (d.m * d.mass 0) :=
            Real.sqrt_pos.2 (mul_pos hrs.2.1 (hmass 0))
          have h5 : 0 ≤ wNorm 4 d.mass (fun z => d.C z 0) :=
            Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
              (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
          exact nonneg_of_mul_nonneg_left (h5.trans (h2' 0)) h4
        refine (h1' v).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        have : t₁ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) := by linarith
        exact this
    have hstop : e - k r ≤ stageStop (OK ℰ ω) k r := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := stepTestProb_stop_fail (OK ℰ ω) k r (by omega)
      exact h1 (hOKP _ (Nat.le_add_right _ _) (by omega)).1
    obtain ⟨hdraw, hprim, hchaos⟩ := hω
    have hkn : k (r + 1) ≤ n := (hk.monotone (Nat.succ_le_of_lt hr)).trans hdiv.2.1
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ,
        F = fun jj => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r
          (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) := ⟨_, rfl⟩
    obtain ⟨lin, hlin⟩ : ∃ lin : ℕ → ℕ → Site l → ℂ, lin = fun i jj x =>
        ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) * ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
          fderiv ℝ (fun Z => F jj i Z x x) (gridX g (1 / 𝔪) i ω) (Pi.single y 1) := ⟨_, rfl⟩
    obtain ⟨chs, hchs⟩ : ∃ chs : ℕ → ℕ → Site l → ℂ, chs = fun i jj x =>
        ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (F jj i) (gridX g (1 / 𝔪) i ω) x x *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (F jj i) (gridX g (1 / 𝔪) i ω) x x).trace) := ⟨_, rfl⟩
    have hnodes : ∀ i, k r ≤ i → i < e → ∀ jj < n₀, ∀ x : Site l,
        displacementDrift_V (capLen 𝔟 s₀ (gridTime g (i + 1))) (jj + 1) (D (i + 1)) x ≤
          displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
            (gridTime g (i + 1) - gridTime g i) *
              (-(((jj + 1 : ℕ) : ℝ) + 100) *
                  displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
                ((jj + 1 : ℕ) : ℝ) *
                  displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) (D i) x) +
            (lin i jj x).re + (chs i jj x).re +
            (gridTime g (i + 1) - gridTime g i) * (ε + 2 / V) := by
      intro i h1 h2 jj hjj x
      have h3 : i < k (r + 1) := lt_of_lt_of_le h2 hek
      have hin : i < n := lt_of_lt_of_le h3 hkn
      obtain ⟨hOi, hDi⟩ := hOKP i h1 h2
      obtain ⟨U', ⟨hRS, hroot', hinv, hcap, hd, -, hrs, hsome⟩, -, -, hνp, -, hrem, ht0⟩ :=
        hfacts ℰ ω r i h1 h3 hOi hr
      have hco' := (hcoef ℰ ω r i h1 h3 hOi hr jj hjj x).1
      have hje := hjet ℰ ω r i h1 h3 hOi hr jj hjj x x
      have hXe := hX ℰ ω r i jj h1 h3 hOi hr
      rw [hDi]
      set H0 := stageBase m.im (oneCell ℰ) ω (r + 1) with hH0
      set ν₀ := (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0 with hν₀
      set d := stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i with hdd
      set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
      set p' : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) with hp'
      set R := capLen 𝔟 s₀ (gridTime g i) with hRdef
      set R' := capLen 𝔟 s₀ (gridTime g (i + 1)) with hR'def
      set Fb := baseObsFn H0 E (1 / 𝔪) m.im ρ (displacementDrift_obs R (jj + 1)) ν₀ with hFb
      have hD1 : D (i + 1) = baseData H0 E (1 / 𝔪) m.im p'
          ((baseStep H0 E (1 / 𝔪) ρ p' ν₀).getD 0) := by
        have hH : stageBaseE m.im ℰ ω (r + 1) = H0 := by
          change stageBaseE m.im ℰ ω (r + 1) =
            stageBaseE m.im (stageCorrE (oneCell ℰ)) ω (r + 1)
          rw [hcorr]
        have hrun : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i = some ν₀ := by
          rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i h1 h3]
          have e' : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i =
              stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i := by
            rw [stageRoot_eq_E, hcorr]
          rw [e']
          obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
          rw [hν₀, hν]
          rfl
        change stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1) = _
        unfold stageRunDataE
        rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i h1, hrun, hH]
        rfl
      obtain ⟨τ, hτ⟩ : ∃ t : ℝ, t = gridTime g (i + 1) - gridTime g i := ⟨_, rfl⟩
      rw [← hτ]
      have hτ0 : 0 ≤ τ := hτ ▸ sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = g.stepVarN (1 / 𝔪) i := ⟨_, rfl⟩
      have hv0 : 0 ≤ v := hv ▸ (stb_stepVar g hγ.le i).1
      have hτmesh : τ ≤ V ^ (-Ag) := by
        refine hτ ▸ (stb_step_le_mesh g i).trans ?_
        rw [hVdef]
        exact hmesh
      have hτV : τ ≤ V⁻¹ := by
        refine hτmesh.trans ?_
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      have hτ100 : 100 * τ ≤ 1 := by
        have h4 : V⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith
      have hτ1 : τ ≤ 1 := by linarith
      have hvτ : v ≤ τ := by
        rw [hv, hτ]
        refine (stb_stepVar g hγ.le i).2.trans (mul_le_of_le_one_left (hτ ▸ hτ0) ?_)
        unfold remVar
        have h1' : (1 / 𝔪 : ℝ) ≤ 1 := by
          rw [div_le_one h𝔪0]
          exact h𝔪1
        have h2' : Real.exp (-gridTime g i) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        exact (mul_le_of_le_one_left (Real.exp_pos _).le h1').trans h2'
      obtain ⟨δ, hδ⟩ : ∃ t : ℝ, t = τ ^ (5 / 12 : ℝ) := ⟨_, rfl⟩
      have hδ0 : 0 ≤ δ := hδ ▸ Real.rpow_nonneg hτ0 _
      have hτ54 : τ ^ (5 / 4 : ℝ) ≤ δ := by
        rcases eq_or_lt_of_le hτ0 with h | h
        · rw [hδ, ← h, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
        · exact hδ ▸ Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num)
      have hτδ : τ ≤ δ := by
        rcases eq_or_lt_of_le hτ0 with h | h
        · rw [← h] at hδ ⊢
          exact hδ0
        · calc τ = τ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ δ := hδ ▸ Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num)
      have hδ1 : δ ≤ 1 := hδ ▸ Real.rpow_le_one hτ0 hτ1 (by norm_num)
      have edZ : ∀ y, p'.1 y - p.1 y = Real.sqrt v * drawAt ω i y := fun y => by
        have h := congrFun (gridX_succ_sub g (1 / 𝔪) i hin ω) y
        rw [hv]
        simpa only [Pi.sub_apply, hp, hp'] using h
      have hΔZ : ∀ y, |p'.1 y - p.1 y| ≤ δ := by
        intro y
        rw [edZ y, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hdr := hdraw i h1 (by omega) hin y
        rw [← hv] at hdr
        rcases eq_or_lt_of_le hv0 with h | h
        · rw [← h, Real.sqrt_zero, zero_mul]
          exact hδ0
        · calc Real.sqrt v * |drawAt ω i y| ≤ Real.sqrt v * v ^ (-(1 / 12 : ℝ)) :=
                mul_le_mul_of_nonneg_left hdr (Real.sqrt_nonneg _)
            _ = v ^ (5 / 12 : ℝ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add h]
                norm_num
            _ ≤ δ := hδ ▸ Real.rpow_le_rpow hv0 hvτ (by norm_num)
      have hnorm : ‖p'.1 - p.1‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ0).2 fun y => by
        rw [Real.norm_eq_abs]
        exact hΔZ y
      have hVA : V ^ A₁ ≤ V ^ a₁ := by
        refine (Real.rpow_le_rpow_of_exponent_le hV1 ?_).trans_eq (Real.rpow_natCast _ _)
        rw [ha₁]
        exact Nat.le_ceil _
      have ha1 : A₁ ≤ (a₁ : ℝ) := by
        rw [ha₁]
        exact Nat.le_ceil _
      have heMc : (eM : ℝ) = eK + a₁ + 202 := by
        rw [heM]
        push_cast
        ring
      have ha10 : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg _
      have hδAg : δ ≤ V ^ (-(5 * Ag / 12)) := by
        calc δ ≤ (V ^ (-Ag)) ^ (5 / 12 : ℝ) :=
              hδ ▸ Real.rpow_le_rpow hτ0 hτmesh (by norm_num)
          _ = _ := by
              rw [← Real.rpow_mul hV0.le]
              ring_nf
      have hcond : ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ := by
        have h4 : ‖p'.1 - p.1‖ + (p'.2 - p.2) ≤ 2 * δ := by
          have : p'.2 - p.2 = τ := hτ.symm
          linarith
        refine lt_of_le_of_lt h4 ?_
        have e1 : 1 / C₁ * V ^ (-A₁) * ρ = V ^ (-A₁ - aρ) / C₁ := by
          rw [hρ, sub_eq_add_neg, Real.rpow_add hV0]
          ring
        rw [e1, lt_div_iff₀ (by linarith)]
        have h5 : δ ≤ V ^ (-A₁ - aρ) * (V ^ 2)⁻¹ := by
          have e2 : V ^ (-A₁ - aρ) * (V ^ 2)⁻¹ = V ^ (-A₁ - aρ - 2) := by
            rw [Real.rpow_sub hV0 (-A₁ - aρ), Real.rpow_two, div_eq_mul_inv]
          rw [e2]
          refine hδAg.trans (Real.rpow_le_rpow_of_exponent_le hV1 ?_)
          rw [hAg]
          linarith
        have h6 : 2 * C₁ < V ^ 2 := by
          have h7 : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
          linarith
        have h8 : 0 < V ^ (-A₁ - aρ) := Real.rpow_pos_of_pos hV0 _
        calc 2 * δ * C₁ ≤ 2 * (V ^ (-A₁ - aρ) * (V ^ 2)⁻¹) * C₁ := by
              have : 0 ≤ C₁ := by linarith
              gcongr
          _ = V ^ (-A₁ - aρ) * (2 * C₁ / V ^ 2) := by ring
          _ < V ^ (-A₁ - aρ) * 1 := by
              refine mul_lt_mul_of_pos_left ?_ h8
              rwa [div_lt_one (by positivity)]
          _ = _ := mul_one _
      have hVi : V⁻¹ ≤ c₀ := by
        have h4 : 1 / c₀ ≤ V := cci.trans h𝔪V
        rw [div_le_iff₀ hc₀] at h4
        rw [inv_le_iff_one_le_mul₀ hV0]
        linarith
      have hYV : m.im ≤ V := by
        refine hYs.trans (le_trans ?_ h𝔪V)
        calc 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
          _ = 𝔪 := Real.rpow_one _
      have hstp := hstep l H0 E (1 / 𝔪) m.im V ρ R p p' ν₀ hRS hγ hY0
        (by rw [one_div]; exact inv_anti₀ h𝔪0 h𝔪V)
        (le_trans (by rw [div_le_one h𝔪0]; exact h𝔪1) hV1) (hVi.trans hcY) hYV
        (le_max_left _ _) hlV hrem hroot' hinv hcap hρ0 hρle (stb_time_mono g (Nat.le_succ i))
        hcond (jj + 1) (by omega) x
      have eF : (fun Z => F jj i Z x x) = fun Z => Fb (Z, p.2) x x := by
        funext Z
        rw [hFdef]
        exact congrFun (congrFun (hXe Z) x) x
      have eH : stageHess (F jj i) p.1 x x = comparisonStep_quad Fb p x x := by
        rw [← stageHess_eq_quad]
        ext y y'
        simp only [stageHess, of_apply, eF]
      have hje' : (∀ y, ‖fderiv ℝ (fun Z => Fb (Z, p.2) x x) p.1 (Pi.single y 1)‖ ≤
            Kc * V ^ eK) ∧ ∀ y y', ‖comparisonStep_quad Fb p x x y y'‖ ≤ Kc * V ^ eK := by
        have e' : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r
            (displacement_obsV m.im 𝔪 𝔟 s₀ (jj + 1)) i Z x x) = fun Z => Fb (Z, p.2) x x := by
          funext Z
          exact congrFun (congrFun (hXe Z) x) x
        rw [e'] at hje
        exact ⟨hje.2.1, hje.2.2⟩
      have elin : lin i jj x = ∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) *
          comparisonStep_lin Fb p y x x := by
        simp only [hlin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [eF, edZ y, hv]
        simp only [comparisonStep_lin, of_apply, hp]
        push_cast
        ring
      have echs : chs i jj x = (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quad Fb p x x *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb p x x).trace := by
        have ev : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = v := by
          rw [hv]
          exact (stb_stepVar_eq g _ i).symm
        have edZ' : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
            ((Real.sqrt v : ℝ) : ℂ) • fun y => ((drawAt ω i y : ℝ) : ℂ) := by
          funext y
          rw [edZ y]
          simp only [Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        have hsq : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
        rw [ev, edZ', mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, hsq]
        simp only [hchs, ← hv]
        rw [show gridX g (1 / 𝔪) i ω = p.1 from rfl, eH]
        simp only [smul_eq_mul]
        push_cast
        ring
      dsimp only at hstp
      rw [← hFb] at hstp
      rw [← elin, ← echs, show p'.2 - p.2 = τ from hτ.symm] at hstp
      have hV200 : (l : ℝ) ^ (400 : ℕ) = V ^ 200 := by rw [hVdef, ← pow_mul]
      have hdh : d.h ≤ 1 := by
        have e' : d.h = m.im ^ 3 * (1 / 𝔪) ^ 2 * Real.exp (-gridTime g i) := by
          rw [hd]
          change m.im ^ 2 * remVar (1 / 𝔪) p.2 / (1 / (1 / 𝔪 * m.im)) = _
          simp only [remVar, hp]
          field_simp
        rw [e']
        exact hhh _ ht0
      have hbd : ∀ j', 0 ≤ displacementDrift_V R j' d x ∧ displacementDrift_V R j' d x ≤ V ^ 200 :=
        fun j' => ⟨displacementTests_V_nonneg d hrs.2.1 hrs.1.le _ _ _,
          (displacementTests_V_le hrs hdh (le_max_left _ _) _ _).trans_eq hV200⟩
      obtain ⟨a1, ha1d⟩ : ∃ t : ℝ, t = displacementDrift_V R (jj + 1) (D (i + 1)) x := ⟨_, rfl⟩
      have hFp' : Fb p' x x = (a1 : ℂ) := by
        rw [ha1d, hD1, hFb]
        simp only [baseObsFn, displacementDrift_obs, diagonal_apply_eq]
      have hFp : Fb p x x = (displacementDrift_V R (jj + 1) d x : ℂ) := by
        rw [hFb]
        simp only [baseObsFn, displacementDrift_obs, diagonal_apply_eq]
        rw [hνp, ← hd]
      have ha10' : 0 ≤ a1 := by
        rw [ha1d, hD1]
        refine displacementTests_V_nonneg _ ?_ ?_ _ _ _
        · change 0 < 1 / (1 / 𝔪 * m.im)
          have := mul_pos hγ hY0
          positivity
        · change 0 ≤ m.im ^ 2 * remVar (1 / 𝔪) p'.2
          exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
      have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hw : displacementDrift_V R' (jj + 1) (D (i + 1)) x ≤ Real.exp (100 * τ) * a1 := by
        have hRR : R ≤ Real.exp (τ / 4) * R' := by
          rw [hτ]
          exact displacementTests_capLen (stb_time_mono g (Nat.le_succ i))
        have hsc := displacementTests_V_scale (D (i + 1)) hR0 hR'0 hRR (jj + 1) x (ha1d ▸ ha10')
        have e' : Real.exp (τ / 4) ^ (400 : ℕ) = Real.exp (100 * τ) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
        rwa [e', ← ha1d] at hsc
      obtain ⟨gen, hgen⟩ : ∃ t : ℝ, t = (genM (1 / 𝔪) Fb p x x).re := ⟨_, rfl⟩
      obtain ⟨err, herr⟩ : ∃ t : ℝ, t = a1 - displacementDrift_V R (jj + 1) d x - τ * gen -
          (lin i jj x).re - (chs i jj x).re := ⟨_, rfl⟩
      have herrb : |err| ≤ 2 * C₁ * V ^ a₁ * τ ^ (5 / 4 : ℝ) := by
        have h4 : err = (Fb p' x x - Fb p x x - (τ : ℂ) * genM (1 / 𝔪) Fb p x x - lin i jj x -
            chs i jj x).re := by
          rw [herr, hgen, hFp', hFp]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        rw [h4]
        refine (Complex.abs_re_le_norm _).trans (hstp.trans ?_)
        have h5 : ‖p'.1 - p.1‖ ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
          refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 3).trans_eq ?_
          rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hτ0]
          norm_num
        have h6 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) := by
          rcases eq_or_lt_of_le hτ0 with h | h
          · rw [← h, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
          · exact Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num)
        have h7 : 0 ≤ C₁ := by linarith
        have h8 : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
        have h9 : 0 ≤ τ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hτ0 _
        have h10 : 0 ≤ ‖p'.1 - p.1‖ ^ 3 := pow_nonneg (norm_nonneg _) _
        calc C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + τ ^ (3 / 2 : ℝ))
            ≤ C₁ * V ^ a₁ * (τ ^ (5 / 4 : ℝ) + τ ^ (5 / 4 : ℝ)) := by gcongr
          _ = 2 * C₁ * V ^ a₁ * τ ^ (5 / 4 : ℝ) := by ring
      have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
        rw [stb_card]
        exact hlV
      have hKv0 : 0 ≤ Kc * V ^ eK := mul_nonneg hKc0 (pow_nonneg hV0.le _)
      have hdZn : ∀ y, ‖((p'.1 y - p.1 y : ℝ) : ℂ)‖ ≤ δ := fun y => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hΔZ y
      have hlinb : |(lin i jj x).re| ≤ V * δ * (Kc * V ^ eK) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [elin]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => δ * (Kc * V ^ eK))
          fun y _ => ?_).trans ?_)
        · rw [norm_mul]
          exact mul_le_mul (hdZn y) (hje'.1 y) (norm_nonneg _) hδ0
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hδ0 hKv0)
      have hchsb : |(chs i jj x).re| ≤ V ^ 2 * δ * (Kc * V ^ eK) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [echs]
        refine (norm_sub_le _ _).trans ?_
        have hq : ‖(fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ (comparisonStep_quad Fb p x x *ᵥ
              fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))‖ ≤ V * (δ * (V * ((Kc * V ^ eK) * δ))) := by
          unfold dotProduct mulVec
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
            (g := fun _ => δ * (V * ((Kc * V ^ eK) * δ))) fun y _ => ?_).trans ?_)
          · rw [norm_mul]
            refine mul_le_mul (hdZn y) ?_ (norm_nonneg _) hδ0
            unfold dotProduct
            refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
              (g := fun _ => (Kc * V ^ eK) * δ) fun y' _ => ?_).trans ?_)
            · rw [norm_mul]
              exact mul_le_mul (hje'.2 y y') (hdZn y') (norm_nonneg _) hKv0
            · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hKv0 hδ0)
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard
              (mul_nonneg hδ0 (mul_nonneg hV0.le (mul_nonneg hKv0 hδ0)))
        have htr : ‖(comparisonStep_quad Fb p x x).trace‖ ≤ V * (Kc * V ^ eK) := by
          unfold Matrix.trace
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Kc * V ^ eK)
            fun y _ => hje'.2 y y).trans ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard hKv0
        have ev : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = v := by
          rw [hv]
          exact (stb_stepVar_eq g _ i).symm
        rw [norm_mul, norm_mul, ev, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ v / 2), show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have h4 : v ≤ δ := hvτ.trans hτδ
        have h5 : δ * δ ≤ δ := mul_le_of_le_one_right hδ0 hδ1
        have h6 : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
        have h7 : V * (δ * (V * ((Kc * V ^ eK) * δ))) ≤ V ^ 2 * δ * (Kc * V ^ eK) := by
          have e' : V * (δ * (V * ((Kc * V ^ eK) * δ))) =
              V ^ 2 * (δ * δ) * (Kc * V ^ eK) := by ring
          rw [e']
          gcongr
        have h8 : v / 2 * (V * (Kc * V ^ eK)) ≤ δ / 2 * (V ^ 2 * (Kc * V ^ eK)) := by
          gcongr
        have h9 := (mul_le_mul_of_nonneg_left htr (by linarith : 0 ≤ v / 2)).trans h8
        have h10 := mul_le_mul_of_nonneg_left (hq.trans h7) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have hε1' : ε ≤ 1 := hε1.trans (min_le_left _ _)
      have hgenc : |gen - (-(((jj + 1 : ℕ) : ℝ) + 200) * displacementDrift_V R (jj + 1) d x +
          ((jj + 1 : ℕ) : ℝ) * displacementDrift_V R (jj + 1 + 1) d x)| ≤ ε := by
        refine le_trans ?_ hco'
        refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
        rw [hgen, Complex.sub_re, Complex.ofReal_re]
      have hj' : ((jj + 1 : ℕ) : ℝ) ≤ n₀ := by exact_mod_cast hjj
      have hj0 : (0 : ℝ) ≤ ((jj + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hV200' : (1 : ℝ) ≤ V ^ 200 := one_le_pow₀ hV1
      have hgenb : |gen| ≤ (2 * n₀ + 201) * V ^ 200 := by
        have h4 := abs_le.1 hgenc
        have h5 := hbd (jj + 1)
        have h6 := hbd (jj + 1 + 1)
        have h7 : ((jj + 1 : ℕ) : ℝ) * displacementDrift_V R (jj + 1 + 1) d x ≤ n₀ * V ^ 200 :=
          mul_le_mul hj' h6.2 h6.1 (Nat.cast_nonneg _)
        have h8 : (((jj + 1 : ℕ) : ℝ) + 200) * displacementDrift_V R (jj + 1) d x ≤
            (n₀ + 200) * V ^ 200 := mul_le_mul (by linarith) h5.2 h5.1 (by linarith)
        have h9 : 0 ≤ ((jj + 1 : ℕ) : ℝ) * displacementDrift_V R (jj + 1 + 1) d x :=
          mul_nonneg hj0 h6.1
        have h10 : 0 ≤ (((jj + 1 : ℕ) : ℝ) + 200) * displacementDrift_V R (jj + 1) d x :=
          mul_nonneg (by linarith) h5.1
        have h11 : 0 ≤ (n₀ : ℝ) * V ^ 200 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        rw [abs_le]
        constructor
        · linarith [h4.1]
        · linarith [h4.2]
      have hdiff : |a1 - displacementDrift_V R (jj + 1) d x| ≤ δ * (Mc * V ^ eM) := by
        have e' : a1 - displacementDrift_V R (jj + 1) d x =
            τ * gen + (lin i jj x).re + (chs i jj x).re + err := by
          rw [herr]
          ring
        have hgb : |τ * gen| ≤ δ * ((2 * n₀ + 201) * V ^ eM) := by
          rw [abs_mul, abs_of_nonneg hτ0]
          refine mul_le_mul hτδ (hgenb.trans ?_) (abs_nonneg _) hδ0
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) (by positivity)
        have hKe : V ^ 2 * (Kc * V ^ eK) ≤ Kc * V ^ eM := by
          have e1 : V ^ 2 * (Kc * V ^ eK) = Kc * V ^ (eK + 2) := by
            rw [pow_add]
            ring
          rw [e1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) hKc0
        have hlb : |(lin i jj x).re| ≤ δ * (Kc * V ^ eM) := by
          refine hlinb.trans ?_
          have h4 : V * (Kc * V ^ eK) ≤ V ^ 2 * (Kc * V ^ eK) :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hV1 two_ne_zero) hKv0
          calc V * δ * (Kc * V ^ eK) = δ * (V * (Kc * V ^ eK)) := by ring
            _ ≤ δ * (Kc * V ^ eM) := mul_le_mul_of_nonneg_left (h4.trans hKe) hδ0
        have hcb : |(chs i jj x).re| ≤ δ * (Kc * V ^ eM) := by
          refine hchsb.trans ?_
          calc V ^ 2 * δ * (Kc * V ^ eK) = δ * (V ^ 2 * (Kc * V ^ eK)) := by ring
            _ ≤ δ * (Kc * V ^ eM) := mul_le_mul_of_nonneg_left hKe hδ0
        have heb : |err| ≤ δ * (2 * C₁ * V ^ eM) := by
          refine herrb.trans ?_
          have h4 : 2 * C₁ * V ^ a₁ ≤ 2 * C₁ * V ^ eM :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) (by linarith)
          rw [mul_comm δ]
          exact mul_le_mul h4 hτ54 (Real.rpow_nonneg hτ0 _)
            (mul_nonneg (by linarith) (pow_nonneg hV0.le _))
        have e2 : δ * (Mc * V ^ eM) = δ * ((2 * n₀ + 201) * V ^ eM) + δ * (Kc * V ^ eM) +
            δ * (Kc * V ^ eM) + δ * (2 * C₁ * V ^ eM) + δ * V ^ eM := by
          rw [hMc]
          ring
        have h5 : 0 ≤ δ * V ^ eM := mul_nonneg hδ0 (pow_nonneg hV0.le _)
        rw [e', e2]
        have h6 := abs_add_le (τ * gen + (lin i jj x).re + (chs i jj x).re) err
        have h7 := abs_add_le (τ * gen + (lin i jj x).re) (chs i jj x).re
        have h8 := abs_add_le (τ * gen) (lin i jj x).re
        linarith
      have hsm : 100 * |a1 - displacementDrift_V R (jj + 1) d x| + 10 ^ 4 * τ * a1 ≤ 1 / V := by
        have h4 : a1 ≤ V ^ 200 + |a1 - displacementDrift_V R (jj + 1) d x| := by
          have := le_abs_self (a1 - displacementDrift_V R (jj + 1) d x)
          have := (hbd (jj + 1)).2
          linarith
        have h5 : V ^ 200 ≤ V ^ eM := pow_le_pow_right₀ hV1 (by omega)
        have h6 : 100 * |a1 - displacementDrift_V R (jj + 1) d x| + 10 ^ 4 * τ * a1 ≤
            δ * (V ^ eM * (200 * Mc + 10 ^ 4)) := by
          have h7 : 10 ^ 4 * τ * a1 ≤
              10 ^ 4 * τ * (V ^ 200 + |a1 - displacementDrift_V R (jj + 1) d x|) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          have h8 : 10 ^ 4 * τ * |a1 - displacementDrift_V R (jj + 1) d x| ≤
              100 * |a1 - displacementDrift_V R (jj + 1) d x| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have h9 : 10 ^ 4 * τ * V ^ 200 ≤ 10 ^ 4 * δ * V ^ eM :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτδ (by norm_num)) h5 (pow_nonneg hV0.le _)
              (mul_nonneg (by norm_num) hδ0)
          have e1 : δ * (V ^ eM * (200 * Mc + 10 ^ 4)) =
              200 * (δ * (Mc * V ^ eM)) + 10 ^ 4 * δ * V ^ eM := by ring
          rw [e1]
          linarith
        refine h6.trans ?_
        have h7 : V ^ eM * (200 * Mc + 10 ^ 4) ≤ V ^ (eM + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (cMc.trans h𝔪V) (pow_nonneg hV0.le _)
        have h8 : δ * V ^ (eM + 1) ≤ V ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast V (eM + 1)]
          refine (mul_le_mul_of_nonneg_right hδAg (Real.rpow_nonneg hV0.le _)).trans ?_
          rw [← Real.rpow_add hV0]
          refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
          rw [hAg]
          push_cast
          linarith
        rw [Real.rpow_neg_one, ← one_div] at h8
        exact (mul_le_mul_of_nonneg_left h7 hδ0).trans h8
      have herr' : err ≤ τ / V := by
        refine (le_abs_self _).trans (herrb.trans ?_)
        have e1 : τ ^ (5 / 4 : ℝ) = τ * τ ^ (1 / 4 : ℝ) := by
          rcases eq_or_lt_of_le hτ0 with h | h
          · rw [← h, Real.zero_rpow (by norm_num), zero_mul]
          · rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h, Real.rpow_one]
        have h4 : τ ^ (1 / 4 : ℝ) ≤ V ^ (-(Ag / 4)) := by
          calc τ ^ (1 / 4 : ℝ) ≤ (V ^ (-Ag)) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow hτ0 hτmesh (by norm_num)
            _ = _ := by
                rw [← Real.rpow_mul hV0.le]
                ring_nf
        have h5 : 2 * C₁ * V ^ a₁ * τ ^ (1 / 4 : ℝ) ≤ 1 / V := by
          have h6 : 2 * C₁ * V ^ a₁ ≤ V ^ (a₁ + 1) := by
            rw [pow_succ']
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hV0.le _)
            have := cC1.trans h𝔪V
            linarith
          refine (mul_le_mul h6 h4 (Real.rpow_nonneg hτ0 _) (pow_nonneg hV0.le _)).trans ?_
          rw [← Real.rpow_natCast V (a₁ + 1), ← Real.rpow_add hV0, one_div, ← Real.rpow_neg_one]
          refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
          rw [hAg]
          push_cast
          linarith
        calc 2 * C₁ * V ^ a₁ * τ ^ (5 / 4 : ℝ) =
              τ * (2 * C₁ * V ^ a₁ * τ ^ (1 / 4 : ℝ)) := by
              rw [e1]
              ring
          _ ≤ τ * (1 / V) := mul_le_mul_of_nonneg_left h5 hτ0
          _ = τ / V := by ring
      have hfin := displacementTests_step_real (j := ((jj + 1 : ℕ) : ℝ)) (τ := τ) (V := V)
        (ε := ε) (a := a1) (b0 := displacementDrift_V R (jj + 1) d x)
        (b1 := displacementDrift_V R (jj + 1 + 1) d x)
        (w := displacementDrift_V R' (jj + 1) (D (i + 1)) x) (gen := gen)
        (lin := (lin i jj x).re) (chaos := (chs i jj x).re) (err := err) hτ0 hτ100 ha10'
        (by rw [herr]; ring) (by have := (abs_le.1 hgenc).2; linarith) herr' hsm hw
      exact hfin
    intro e₁ e₂ he1 he12 he2 j hj1 hj2 x
    obtain ⟨jj, rfl⟩ : ∃ jj, j = jj + 1 := ⟨j - 1, by omega⟩
    have hjj : jj < n₀ := by omega
    obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, W = fun i =>
        displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x := ⟨_, rfl⟩
    obtain ⟨Dr, hDr⟩ : ∃ Dr : ℕ → ℝ, Dr = fun i => (gridTime g (i + 1) - gridTime g i) *
        (-(((jj + 1 : ℕ) : ℝ) + 100) *
            displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
          ((jj + 1 : ℕ) : ℝ) *
            displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) (D i) x) := ⟨_, rfl⟩
    have hle : ∑ i ∈ Finset.Ico e₁ e₂, (W (i + 1) - W i) ≤ ∑ i ∈ Finset.Ico e₁ e₂,
        (Dr i + (lin i jj x).re + (chs i jj x).re +
          (gridTime g (i + 1) - gridTime g i) * (ε + 2 / V)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have h := hnodes i (he1.trans hi1) (lt_of_lt_of_le hi2 he2) jj hjj x
      simp only [hW, hDr]
      linarith
    rw [stb_tele W he12, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Complex.re_sum, ← Complex.re_sum, ← Finset.sum_mul, stb_tele (gridTime g) he12] at hle
    have hb : e₂ ≤ k r + stageStop (OK ℰ ω) k r := by omega
    have hlinsum : (∑ i ∈ Finset.Ico e₁ e₂, lin i jj x).re ≤ tol := by
      have h := hprim _ (hmem jj hjj) e₁ e₂ he1 he12 hb
      have e' : ∑ i ∈ Finset.Ico e₁ e₂, lin i jj x =
          gridPrimitive g (1 / 𝔪) (F jj) ω e₁ e₂ x x := by
        simp only [gridPrimitive, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, hlin]
      rw [e']
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        ((rowNode_entry_le_opNorm _ x x).trans ?_))
      rw [hFdef]
      exact h
    have hchsum : (∑ i ∈ Finset.Ico e₁ e₂, chs i jj x).re ≤ tol := by
      have h := hchaos _ (hmem jj hjj) e₁ e₂ he1 he12 hb x x
      refine (Complex.re_le_norm _).trans (le_trans (le_of_eq ?_) h)
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hchs, hFdef]
    have htime : gridTime g e₂ - gridTime g e₁ ≤ 2 * L₀ := by
      obtain ⟨-, hdur⟩ := stb_stage g hdiv hr h𝔟1.le h𝔪1 h𝔪64
      have h1 := stb_time_mono g (he2.trans hek)
      have h2 := stb_time_mono g he1
      linarith
    have htime0 : 0 ≤ gridTime g e₂ - gridTime g e₁ := sub_nonneg.2 (stb_time_mono g he12)
    have herrs : (gridTime g e₂ - gridTime g e₁) * (ε + 2 / V) ≤ η / 2 := by
      have h1 : ε ≤ η / (8 * L₀) := hε1.trans (min_le_right _ _)
      have h2 : 2 * L₀ * ε ≤ η / 4 := by
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have h3 : 2 * L₀ * (2 / V) ≤ η / 4 := by
        have h4 : 16 * L₀ / η ≤ V := cL.trans h𝔪V
        rw [div_le_iff₀ hη] at h4
        have e' : 2 * L₀ * (2 / V) = 4 * L₀ / V := by ring
        rw [e', div_le_iff₀ hV0]
        linarith
      have h5 : 0 ≤ ε + 2 / V := add_nonneg hε0 (div_nonneg (by norm_num) hV0.le)
      have h6 := mul_le_mul_of_nonneg_right htime h5
      linarith
    have hDsum : ∑ i ∈ Finset.Ico e₁ e₂, (gridTime g (i + 1) - gridTime g i) *
          (-(((jj + 1 : ℕ) : ℝ) + 100) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
            ((jj + 1 : ℕ) : ℝ) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) (D i) x) =
        ∑ i ∈ Finset.Ico e₁ e₂, Dr i := by simp only [hDr]
    rw [hDsum]
    have e1 : W e₁ = displacementDrift_V (capLen 𝔟 s₀ (gridTime g e₁)) (jj + 1) (D e₁) x := by
      rw [hW]
    have e2 : W e₂ = displacementDrift_V (capLen 𝔟 s₀ (gridTime g e₂)) (jj + 1) (D e₂) x := by
      rw [hW]
    have htol2 : tol + tol + η / 2 = η := by
      rw [htol]
      ring
    linarith

/-! ### The line over a frame -/

/-- The weighted convexity of `t^{p+1}` behind the moment of a power. -/
private theorem displacement_conv (p : ℕ) {j a b : ℝ} (hj : 0 < j) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (p + 1) ≤ ((j + 1) / j) ^ p * a ^ (p + 1) + (j + 1) ^ p * b ^ (p + 1) := by
  have hc : ConvexOn ℝ (Set.Ici (0 : ℝ)) fun t : ℝ => t ^ (p + 1) := convexOn_pow (p + 1)
  have h1 : (j + 1) / j * a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
  have h2 : (j + 1) * b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
  have h := hc.2 h1 h2 (show 0 ≤ j / (j + 1) by positivity) (show 0 ≤ 1 / (j + 1) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at h
  have e1 : j / (j + 1) * ((j + 1) / j * a) + 1 / (j + 1) * ((j + 1) * b) = a + b := by
    field_simp
  rw [e1] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, pow_succ ((j + 1) / j) p, pow_succ (j + 1) p]
  generalize ((j + 1) / j) ^ p = A
  generalize (j + 1) ^ p = B
  field_simp

/-- The moment of order `p + 1` of a power of a Markov kernel for a weight with the triangle
inequality: `∑_z (P^j)_xz r_xz^{p+1} ≤ j^{p+1} sup_y ∑_z P_yz r_yz^{p+1}`. -/
private theorem displacement_powAux {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)
    (P : Matrix ι ι ℝ) (r : ι → ι → ℝ) (hP : ∀ x z, 0 ≤ P x z) (hrow : ∀ x, ∑ z, P x z = 1)
    (hr : ∀ x z, 0 ≤ r x z) (htri : ∀ x y z, r x z ≤ r x y + r y z) {K₀ : ℝ}
    (hV1 : ∀ y, ∑ z, P y z * r y z ^ (p + 1) ≤ K₀) (j : ℕ) (hj : 1 ≤ j) (x : ι) :
    ∑ z, (P ^ j) x z * r x z ^ (p + 1) ≤ (j : ℝ) ^ (p + 1) * K₀ := by
  have hpow : ∀ i : ℕ, (∀ x z, 0 ≤ (P ^ i) x z) ∧ ∀ x, ∑ z, (P ^ i) x z = 1 := by
    intro i
    induction i with
    | zero =>
      refine ⟨fun x z => ?_, fun x => ?_⟩
      · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · simp [Matrix.one_apply]
    | succ i ih =>
      refine ⟨fun x z => ?_, fun x => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (ih.1 x y) (hP y z)
      · simp only [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hrow, mul_one]
        exact ih.2 x
  induction j, hj using Nat.le_induction with
  | base => simpa using hV1 x
  | succ j hj ih =>
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hexp : ∑ z, (P ^ (j + 1)) x z * r x z ^ (p + 1) =
        ∑ y, ∑ z, (P ^ j) x y * P y z * r x z ^ (p + 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    rw [hexp]
    calc ∑ y, ∑ z, (P ^ j) x y * P y z * r x z ^ (p + 1)
        ≤ ∑ y, ∑ z, (P ^ j) x y * P y z * ((((j : ℝ) + 1) / j) ^ p * r x y ^ (p + 1) +
              ((j : ℝ) + 1) ^ p * r y z ^ (p + 1)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hpow j).1 x y) (hP y z))
          exact (pow_le_pow_left₀ (hr x z) (htri x y z) _).trans
            (displacement_conv p hj0 (hr x y) (hr y z))
      _ = (((j : ℝ) + 1) / j) ^ p * (∑ y, (P ^ j) x y * r x y ^ (p + 1)) +
            ((j : ℝ) + 1) ^ p * (∑ y, (P ^ j) x y * ∑ z, P y z * r y z ^ (p + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          calc _ = (∑ z, P y z) * ((((j : ℝ) + 1) / j) ^ p *
                ((P ^ j) x y * r x y ^ (p + 1))) + ((j : ℝ) + 1) ^ p *
                  ((P ^ j) x y * ∑ z, P y z * r y z ^ (p + 1)) := by
                rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun z _ => by ring
            _ = _ := by rw [hrow y, one_mul]
      _ ≤ (((j : ℝ) + 1) / j) ^ p * ((j : ℝ) ^ (p + 1) * K₀) + ((j : ℝ) + 1) ^ p * K₀ := by
          refine add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine (Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hV1 y) ((hpow j).1 x y)).trans ?_
          rw [← Finset.sum_mul, (hpow j).2 x, one_mul]
      _ = _ := by
          push_cast
          have hB : (j : ℝ) ^ p ≠ 0 := pow_ne_zero _ hj0.ne'
          rw [div_pow, pow_succ (j : ℝ) p, pow_succ ((j : ℝ) + 1) p]
          generalize (j : ℝ) ^ p = B at hB ⊢
          generalize ((j : ℝ) + 1) ^ p = A
          field_simp

/-- The moment of order `400` of a power: `V_j ≤ j^{400} sup V₁`. -/
theorem displacement_pow (d : RespData l) (hd : RootState d) {R K₀ : ℝ} (hR : 1 ≤ R)
    (hV : ∀ x, displacementDrift_V R 1 d x ≤ K₀) (j : ℕ) (hj : 1 ≤ j) (x : Site l) :
    displacementDrift_V R j d x ≤ (j : ℝ) ^ 400 * K₀ := by
  obtain ⟨hP, hrow, -⟩ := field_markov d hd
  refine displacement_powAux 399 (pKer d) (rDist d R) hP hrow (fun x z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by linarith))
    (fun x y z => ?_) (fun y => ?_) j hj x
  · rw [rDist, rDist, rDist, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [RespData.rho, RespData.rho, RespData.rho, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact_mod_cast Anderson2D.Spatial.compact_dist_triangle x y z
  · have := hV y
    rwa [displacementDrift_V, pow_one] at this

/-- Proposition 8 [wa:prop], §14.4: over every frame with the record `UnitFrame.OK`, the
displacement line holds along a stage. -/
theorem displacement_holds : FrameGen L3aStmtF := by
  intro U c₀ C₀ cf Cf cg hc₀ hC₀ hcf hCf hcg hU t2 ht2 Ab hAb
  have hCP : 0 < t2.CP := ht2.2.2.2.1.trans_le ht2.2.2.2.2
  obtain ⟨n₀, hn₀, K₀, η₁, 𝔪₁, hK₀, hη₁, hnode⟩ :=
    displacement_node c₀ C₀ cf Cf t2.CP Ab hc₀ hcf hCf hCP hAb
  refine ⟨n₀, K₀, hn₀, by linarith, fun t4 ht4 hn hK Mo B₀ DS aρ CF Cc h5 t6 ht6 => ?_⟩
  obtain ⟨haS, haE, hbS, -, -, hτ, hδR, hζm, hζ1, -, -, -, -, -, hL16, -⟩ := id ht6
  refine ⟨0, fun L₀ hL₀ Cs jmax hCs _ => ⟨1, dExp / 400, one_pos, by norm_num [dExp],
    fun C ϑ h8 => ?_⟩⟩
  intro t8
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (100 * ((n₀ : ℝ) + 100)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨Ag, 𝔪₂, hAg, htests⟩ := displacement_tests U c₀ C₀ cf Cf cg hc₀ hC₀ hU t2 Ab hAb t4 ht4
    Mo B₀ DS aρ CF Cc h5 t6 ht6 L₀ hL₀ t8 h8 η hη0
  obtain ⟨hbase, hroot, hsymb, -, hdelta, -⟩ := hU
  obtain ⟨𝔪₃, h𝔪₃⟩ := hbase Ab
  obtain ⟨𝔪₄, h𝔪₄⟩ := hroot Ab
  obtain ⟨𝔪₅, h𝔪₅⟩ := hsymb Ab
  obtain ⟨𝔪₆, h𝔪₆⟩ := hdelta t8 h8.2.2.2.1 (one_pos.trans_le h8.2.2.1) (min η₁ (1 / 2))
    (lt_min hη₁ (by norm_num)) Ab
  obtain ⟨𝔪₇, h𝔪₇⟩ := displacementStart_start c₀ C₀ Ab B₀ (K₀ / 5) n₀ hc₀ hC₀ hAb (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = t6.aEnd * kwExp / (1600 * Ab) := ⟨_, rfl⟩
  have hkw : 0 < kwExp := by norm_num [kwExp]
  have haE0 : 0 < t6.aEnd := haS.trans haE
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨CJ, hCJ, hjn⟩ := displacement_join n₀ (2 ^ 800 * (1 + ((t6.δR * t6.ζm) ^ 800)⁻¹)) q
    t6.bS hq0 hbS
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 1 < 𝔪 ^ Ab⁻¹ ∧ CJ * (𝔪 ^ Ab⁻¹) ^ (-bjExp) ≤ 1 / 100 ∧
      1000 * ((n₀ : ℝ) + 1) ^ 402 / η ≤ 𝔪 ∧ 1 ≤ 𝔪 := by
    have h1 : Tendsto (fun 𝔪 : ℝ => 𝔪 ^ Ab⁻¹) atTop atTop := tendsto_rpow_atTop (by positivity)
    have h2 : Tendsto (fun 𝔪 : ℝ => CJ * (𝔪 ^ Ab⁻¹) ^ (-bjExp)) atTop (nhds (CJ * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num [bjExp] : 0 < bjExp)).comp h1).const_mul CJ
    rw [mul_zero] at h2
    filter_upwards [h1.eventually_gt_atTop 1,
      h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 100),
      eventually_ge_atTop (1000 * ((n₀ : ℝ) + 1) ^ 402 / η), eventually_ge_atTop 1]
      with 𝔪 a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨𝔪₈, h𝔪₈⟩ := eventually_atTop.1 hev
  refine ⟨Ag, max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄)) (max (max 𝔪₅ 𝔪₆) (max 𝔪₇ 𝔪₈)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam ρ s₀ Λ Start
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7, l8⟩ := h𝔪
  obtain ⟨h𝔟, h𝔟2, h𝔪𝔟, -, hl32, hlB, hfree, hmesh, hdiv⟩ :=
    h𝔪₃ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k l3 hfr
  obtain ⟨hcY, hYC, -⟩ := h𝔪₄ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k l4 hfr
  have hsym := h𝔪₅ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k l5 hfr
  obtain ⟨hΔ0, hΔ⟩ := h𝔪₆ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k l6 hfr
  obtain ⟨g1, g2, g3, g4⟩ := h𝔪₈ 𝔪 l8
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hcY
  have hb := displacement_base h𝔪0 h𝔟 hAb h𝔪𝔟
  have h𝔟1 : 1 < 𝔟 := g1.trans_le hb
  have hΔ1 : U.delta t8 𝔟 m.im ≤ 1 / 2 := hΔ.trans (min_le_right _ _)
  have hξ : 𝔟 ^ (-bjExp) ≤ (𝔪 ^ Ab⁻¹) ^ (-bjExp) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hb (by norm_num [bjExp])
  obtain ⟨T, hT, hTrec⟩ := htests 𝔪 𝔟 l2 l E m n Ωs P g N k hfr Fam hFam
  refine ⟨T, hT, fun ℰ hℰ A B hAB => ?_⟩
  intro c d₀ c₀'
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hk : StrictMono k := hdiv.1
  have ht0 : gridTime g (k 0) = s₀ := hdiv.2.2.1
  have htN : gridTime g (k N) = 60 * Real.log 𝔪 := hdiv.2.2.2.1
  change StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start (T ℰ) (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m)
    (fun _ _ d s => DisplLine d (capLen 𝔟 s₀ s) t4.K₀ t4.n₀ 1)
    (fun _ _ d s => DisplLine d (capLen 𝔟 s₀ s) t4.K₀ t4.n₀ (1 / 5))
  rw [hn, hK]
  have hRL : ∀ s, 1 ≤ capLen 𝔟 s₀ s := fun s => le_max_left _ _
  have hmono := fun {a b : ℕ} (h : a ≤ b) => stb_time_mono g h
  -- the state of a run at a node of the bundle is a positive solution
  have hrun : ∀ (ω : GridSpace (Site l) n Ωs) (r i : ℕ), k r ≤ i → i ≤ k (r + 1) →
      (∀ x, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).ν x - m / (m.im : ℂ)‖ ≤ U.delta t8 𝔟 m.im) →
      RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := fun ω r i h1 h2 h3 =>
    rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 r i h1 h2
      (displacement_isSome hY0 (by linarith) h3)
  refine displacement_path E 𝔪 𝔟 ρ m g ℰ k N Start (T ℰ) _ _ L₀ s₀ (60 * Real.log 𝔪) K₀ η n₀ hdiv
    (hL16.trans hL₀) hn₀ hK₀ hη0.le (le_of_eq ?_) ?_ (fun ω r e hr hω h1 h2 h3 => ?_)
    (fun ω r i hr h1 h2 h3 hV => ?_) (fun ω dF sF h => ?_) (fun ω r dF sF hr hsF h hJ hθ => ?_)
  · rw [hη]; field_simp
  · -- the mesh
    have h1 : g.mesh ≤ (𝔪 ^ 64)⁻¹ := by
      have hl1 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
        calc 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 := by rw [← pow_mul]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hl32 2
      have hl2 : 1 ≤ (l : ℝ) ^ 2 := (one_le_pow₀ g4).trans hl1
      calc g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
        _ ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl2 (by linarith)
        _ = ((l : ℝ) ^ 2)⁻¹ := Real.rpow_neg_one _
        _ ≤ _ := inv_anti₀ (by positivity) hl1
    have h2 : 1000 * ((n₀ : ℝ) + 1) ^ 402 ≤ η * 𝔪 ^ 64 := by
      rw [div_le_iff₀ hη0] at g3
      calc 1000 * ((n₀ : ℝ) + 1) ^ 402 ≤ 𝔪 * η := g3
        _ ≤ 𝔪 ^ 64 * η := mul_le_mul_of_nonneg_right (le_self_pow₀ g4 (by norm_num)) hη0.le
        _ = _ := mul_comm _ _
    calc g.mesh * (1000 * ((n₀ : ℝ) + 1) ^ 402) ≤ (𝔪 ^ 64)⁻¹ * (η * 𝔪 ^ 64) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = η := by field_simp
  · have := hTrec ℰ hℰ A B hAB ω r e hr hω h1 h2 h3
    rwa [hn] at this
  · -- the claim at a node
    obtain ⟨hord, -⟩ := h3
    have hRS := hrun ω r i h1 h2.le hord.1
    have hi0 : s₀ ≤ gridTime g i := ht0 ▸ hmono ((hk.monotone (Nat.zero_le r)).trans h1)
    have hi1 : gridTime g i ≤ 60 * Real.log 𝔪 :=
      htN ▸ hmono (h2.le.trans (hk.monotone (Nat.succ_le_of_lt hr)))
    refine ⟨hnode 𝔪 𝔟 l1 h𝔟 h𝔟2 h𝔪𝔟 l hl32 E m hfree hcY hYC hsym (gridTime g i) _ _ _ _ _ _ hRS
      rfl rfl hi0 hi1 hΔ0 (hΔ.trans (min_le_left _ _)) hord _ (hRL _) hV, fun x => ?_⟩
    have := displacement_pow _ hRS (hRL _) hV (n₀ + 1) (Nat.le_add_left _ _) x
    push_cast at this
    exact this
  · -- the start
    obtain ⟨hord, -⟩ := h
    have ho := hord.1
    have hy := rowNode_y hY0 ho
    rw [stagePreE_zero, ht0] at ho hy ⊢
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 (displacement_isSome hY0 (by linarith) ho)
    have hpr : IsPositiveRoot (respHam (gridX g (1 / 𝔪) (k 0) ω)) E (remVar (1 / 𝔪) s₀) ν := by
      rw [← ht0]
      exact typicalImproveSteps_rootPath_root E (1 / 𝔪) ρ m g ω (k 0) hν
    simp only [hν, Option.getD_some] at hy ⊢
    intro j hj1 hj2 x
    refine (h𝔪₇ 𝔪 𝔟 l7 h𝔟 h𝔟2 h𝔪𝔟 l hlB E m.im hcY hYC _ ν hpr (fun x => ?_) j hj1 hj2 x).trans ?_
    · have := abs_le.1 (hy x)
      constructor <;> linarith
    · have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj1)
      nlinarith
  · -- the joins
    obtain ⟨hord, -, -, -, -, -, hrow, -⟩ := h
    have hsome := displacement_isSome hY0 (by linarith) hord.1
    have hRS := rowBarrier_preRS (ρ := ρ) (ω := ω) hs hk h𝔪0 hY0 h𝔟1 r hsome
    obtain ⟨hJ1, -, -, hJ4⟩ := hJ
    have hpost := rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω r hsome hJ1
    have hRS' := rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 r (k r) le_rfl
      (hk.monotone (Nat.le_succ r)) (by rw [hpost]; rfl)
    have hD := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl (hk (Nat.lt_succ_self r))
    have hζ : t6.δR * t6.ζm ≤ t6.δR * zetaRamp t6.ζm sF (gridTime g (k r)) := by
      refine mul_le_mul_of_nonneg_left (le_min hζ1 (le_mul_of_one_le_right hζm.le ?_)) hδR.le
      exact Real.one_le_exp (by linarith)
    have hKW := displacement_moment hRS (one_pos.trans_le (hRL _))
      (mul_pos hδR hζm) hζ hτ.le hrow
    have hW := (hJ4 q hq0.le (le_of_eq hq)).1
    rw [← hD] at hW ⊢
    have h1 := hjn l _ _ _ _ _ hRS hRS' rfl rfl (hRL _)
      (hξ.trans (Real.rpow_le_one_of_one_le_of_nonpos g1.le (by norm_num [bjExp]))) hKW hW
      K₀ (1 / 5) hK₀ hθ
    intro j hj1 hj2 x
    refine (h1 j hj1 hj2 x).trans ?_
    have h2 : CJ * 𝔟 ^ (-bjExp) ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hξ hCJ.le).trans g2
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (by linarith)

end Anderson2D.Stage
