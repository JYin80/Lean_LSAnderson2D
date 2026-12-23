module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.PathWarm.TsSmoothHeat
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# Smoothing on the transition window

The split (13.5) [cl:smooth] on `[s₀/2, s₀]` before the stop of the trials of
Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

section Window

open scoped Matrix.Norms.L2Operator

/-- The facts at a node where the node conditions of §19.2 hold (the hypotheses of (13.41)
[cl:heat] and (13.12) [cl:analytic] at a node): the margins hold, the data are positive with a
reversible stochastic `𝒫`, `|y − 1| ≤ 1/8`, `c = c₀e^{−s}y²`, `‖𝒫^♮‖ ≤ 1`,
`‖Q − Q̄_s‖ ≤ min(1, c)/8` and `𝓛̄_s/2 ≼ 𝓛`. -/
private theorem tssp_node {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ c : ℝ} {m : ℂ} {g : GridNodes n} {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (hc : 0 < min 1 c) (hL : TsNode true E 𝔪 𝔟 c ρ m g ω j) :
    let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
      ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
    let d0 := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    tsStep_good E 𝔪 c ρ m g ω j ∧ 0 < d.m ∧ 0 < d.β ∧ (∀ a, 0 < d.y a) ∧
      (∀ a b, 0 ≤ d.P a b) ∧ (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) ∧
      (∀ a, ∑ b, d.P a b = 1) ∧ (∀ a, |d.y a - 1| ≤ 1 / 8) ∧
      (∀ a, d.mass a = d0.β / d0.m * Real.exp (-gridTime g j) * d.y a ^ 2) ∧
      ‖pNat d‖ ≤ 1 ∧
      ‖analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) (gridTime g j)‖ ≤ min 1 c / 8 ∧
      LoewnerLe ((1 / 2 : ℝ) • refL d0.Lap (d0.β / d0.m) (gridTime g j)) d.Lap := by
  intro d d0
  obtain ⟨hsome, hmarg, -, horig⟩ := hL
  obtain ⟨-, -, -, hL1, hL2⟩ := horig rfl
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.mpr h𝔪
  obtain ⟨hy, -, -, -, hP0, hrev, hrow, -⟩ :=
    highRatioSteps_node (q := (gridX g (1 / 𝔪) j ω, gridTime g j)) hγ hY hmarg.1
  have hm : 0 < d.m := by change 0 < 1 / (1 / 𝔪 * m.im); positivity
  have hβ : 0 < d.β := by
    change 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g j)
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  refine ⟨⟨hsome, hmarg⟩, hm, hβ, hy, hP0, hrev, hrow, fun a => ?_, fun a => ?_,
    lateSmoothSteps_pnat_le d hm hβ hy hrev hrow, ?_, fun f => ?_⟩
  · have h1 : ‖d.ν a - m / (m.im : ℂ)‖ ≤ supNorm (fun x => d.ν x - m / (m.im : ℂ)) :=
      le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Set.finite_range _).bddAbove a
    have hsup : supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 1 / 8 := hmarg.2.1
    have h2 : |d.y a - 1| ≤ ‖d.ν a - m / (m.im : ℂ)‖ := by
      have e : d.y a - 1 = (d.ν a - m / (m.im : ℂ)).im := by
        simp only [RespData.y, Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
      rw [e]
      exact Complex.abs_im_le_norm _
    linarith
  · have e1 : d.mass a = d.β / d.m * d.y a ^ 2 := rfl
    have e2 : d.β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g j)) := rfl
    have e3 : d.m = 1 / (1 / 𝔪 * m.im) := rfl
    have e4 : d0.β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-0)) := rfl
    have e5 : d0.m = 1 / (1 / 𝔪 * m.im) := rfl
    rw [e1, e2, e3, e4, e5, neg_zero, Real.exp_zero]
    field_simp
  · exact (lateSmoothSteps_opNormLe_iff (by positivity)).1 hmarg.2.2
  · have h1 := hL1 f
    have h2 := hL2 f
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    generalize f ⬝ᵥ (refL d0.Lap (d0.β / d0.m) (gridTime g j) *ᵥ f) = x at h1 h2 ⊢
    generalize f ⬝ᵥ (d.Lap *ᵥ f) = z at h1 h2 ⊢
    have hx : 0 ≤ x := by nlinarith
    nlinarith

/-- An operator bound from the bound on unit vectors. -/
private theorem tssp_op_of_unit {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : ∀ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 → Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) ≤ t) :
    OpNormLe M t := by
  intro x
  by_cases hx0 : ∑ a, ‖x a‖ ^ 2 = 0
  · have hx : x = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖x a‖)).mp hx0 a
        (Finset.mem_univ a)
      simpa using this
    subst hx
    simp
  have hpos : 0 < ∑ a, ‖x a‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx0)
  set n := Real.sqrt (∑ a, ‖x a‖ ^ 2) with hn
  have hn0 : 0 < n := Real.sqrt_pos.mpr hpos
  have hs : ∑ a, ‖x a‖ ^ 2 = n ^ 2 := (Real.sq_sqrt hpos.le).symm
  set w : Site l → ℂ := ((n⁻¹ : ℝ) : ℂ) • x with hw
  have hwn : ∑ p, ‖w p‖ ^ 2 = 1 := by
    simp only [hw, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, mul_pow, ← Finset.mul_sum, hs, abs_of_pos hn0]
    field_simp
  have h1 := h w hwn
  have h2 : ∑ p, ‖(M *ᵥ w) p‖ ^ 2 ≤ t ^ 2 := by
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3
  have e : M *ᵥ x = ((n : ℝ) : ℂ) • (M *ᵥ w) := by
    rw [hw, mulVec_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn0.ne',
      Complex.ofReal_one, one_smul]
  rw [e, hs]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hn0, mul_pow, ← Finset.mul_sum]
  nlinarith [sq_nonneg n]

/-- The real part of a complex quadratic chaos term at a real vector. -/
private theorem tssp_re_quad (H : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).re =
      w ⬝ᵥ (H.map Complex.re *ᵥ w) - (H.map Complex.re).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_re,
    Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_mul_ofReal]

/-- The imaginary part of a complex quadratic chaos term at a real vector. -/
private theorem tssp_im_quad (H : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).im =
      w ⬝ᵥ (H.map Complex.im *ᵥ w) - (H.map Complex.im).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_im,
    Complex.im_sum, Complex.im_ofReal_mul, Finset.mul_sum, Complex.im_mul_ofReal]

omit [NeZero l] in
/-- Polynomial times exponential decay: for `c > 0`, `K(1 + x)²e^{−cx} ≤ 1` for large `x`. -/
private theorem tssp_poly {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → K * (1 + x) ^ 2 * Real.exp (-(c * x)) ≤ 1 := by
  refine ⟨max 1 (24 * (|K| + 1) / c ^ 3), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : 24 * (|K| + 1) / c ^ 3 ≤ x := le_trans (le_max_right _ _) hx
  have hc3 : 0 < c ^ 3 := by positivity
  rw [div_le_iff₀ hc3] at hxK
  have he : (c * x) ^ 3 / 6 ≤ Real.exp (c * x) := by
    have := Real.pow_div_factorial_le_exp (x := c * x) (by positivity) 3
    simpa [Nat.factorial] using this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have h1 : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have h2 : K * (1 + x) ^ 2 ≤ (|K| + 1) * (4 * x ^ 2) :=
    mul_le_mul hK h1 (sq_nonneg _) (by positivity)
  have h3 : (|K| + 1) * (4 * x ^ 2) * 6 ≤ (c * x) ^ 3 := by
    have : (c * x) ^ 3 = c ^ 3 * x * x ^ 2 := by ring
    rw [this]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  linarith

omit [NeZero l] in
/-- The final count of (13.5) [cl:smooth] in §13.9, with `x = log 𝔟`, `d₀ = 10⁻¹⁰`: if the
freezing gap is `t ∈ [d₀x/2000, d₀x/2000 + 1]`, the martingale maxima are
`λ ≤ K₀xe^{−d₀x/32}`, the drift error is `D ≤ K₀xe^{−3d₀x/64}`, the polynomial errors are
`W ≤ K₀e^{−24x}` and the head length is `J ≤ K₀x`, then with `σ = 2(λ + W)`,
`2(σ + (3σt + 2W + tD + 6Wt)e^{3t}) + e^{−t}(4 + 2J) ≤ e^{−d₀x/4000}` for large `x`. -/
private theorem tssp_final {K₀ : ℝ} (hK₀ : 0 ≤ K₀) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x t lam Dv W Jr : ℝ, x₀ ≤ x → (1e-10 : ℝ) * x / 2000 ≤ t →
    t ≤ (1e-10 : ℝ) * x / 2000 + 1 → 0 ≤ lam →
    lam ≤ K₀ * x * Real.exp (-((1e-10 : ℝ) / 32 * x)) → 0 ≤ Dv →
    Dv ≤ K₀ * x * Real.exp (-(3 * (1e-10 : ℝ) / 64 * x)) → 0 ≤ W →
    W ≤ K₀ * Real.exp (-(24 * x)) → 0 ≤ Jr → Jr ≤ K₀ * x →
    2 * (2 * (lam + W) + (3 * (2 * (lam + W)) * t + 2 * W + t * Dv + 6 * W * t) *
      Real.exp (3 * t)) + Real.exp (-t) * (4 + 2 * Jr) ≤
      Real.exp (-((1e-10 : ℝ) / 4000 * x)) := by
  obtain ⟨x₀, hx₀, hpoly⟩ := tssp_poly (c := (1e-10 : ℝ) / 4000) (by norm_num) (1100 * (K₀ + 1))
  refine ⟨x₀, hx₀, ?_⟩
  intro x t lam Dv W Jr hx ht1 ht2 hl0 hl hD0 hD hW0 hW hJ0 hJ
  have hx1 : 1 ≤ x := le_trans hx₀ hx
  have hx0 : 0 ≤ x := by linarith
  set u := Real.exp (-((1e-10 : ℝ) / 4000 * x)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu2 : Real.exp (-((1e-10 : ℝ) / 2000 * x)) = u * u := by
    rw [hu, ← Real.exp_add]
    congr 1
    ring
  have hdec : ∀ c : ℝ, (1e-10 : ℝ) / 2000 ≤ c → Real.exp (-(c * x)) ≤ u * u := fun c hc => by
    rw [← hu2]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have htx : t ≤ 1 + x := by
    have : (1e-10 : ℝ) * x / 2000 ≤ x := by nlinarith
    linarith
  set E3 := Real.exp (3 * t) with hE3
  have hE31 : 1 ≤ E3 := Real.one_le_exp (by linarith)
  have hE3b : E3 ≤ 21 * Real.exp (3 * (1e-10 : ℝ) / 2000 * x) := by
    have h1 : E3 ≤ Real.exp (3 * (1e-10 : ℝ) / 2000 * x + 3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_add] at h1
    have h2 : Real.exp 3 ≤ 21 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [e]
      have h0 := Real.exp_pos 1
      nlinarith
    calc E3 ≤ Real.exp (3 * (1e-10 : ℝ) / 2000 * x) * Real.exp 3 := h1
      _ ≤ Real.exp (3 * (1e-10 : ℝ) / 2000 * x) * 21 :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = _ := by ring
  have hmul : ∀ c : ℝ, (1e-10 : ℝ) / 2000 + 3 * (1e-10 : ℝ) / 2000 ≤ c →
      Real.exp (-(c * x)) * E3 ≤ 21 * (u * u) := fun c hc => by
    have h1 : Real.exp (-(c * x)) * Real.exp (3 * (1e-10 : ℝ) / 2000 * x) ≤ u * u := by
      rw [← Real.exp_add]
      have := hdec (c - 3 * (1e-10 : ℝ) / 2000) (by linarith)
      calc Real.exp (-(c * x) + 3 * (1e-10 : ℝ) / 2000 * x) = Real.exp (-((c - 3 * (1e-10 : ℝ) /
          2000) * x)) := by
            congr 1; ring
        _ ≤ u * u := this
    calc Real.exp (-(c * x)) * E3 ≤ Real.exp (-(c * x)) * (21 * Real.exp (3 * (1e-10 : ℝ) / 2000 *
        x)) :=
          mul_le_mul_of_nonneg_left hE3b (Real.exp_pos _).le
      _ = 21 * (Real.exp (-(c * x)) * Real.exp (3 * (1e-10 : ℝ) / 2000 * x)) := by ring
      _ ≤ 21 * (u * u) := by linarith
  have ha : lam * E3 ≤ 21 * K₀ * x * (u * u) := by
    have := hmul ((1e-10 : ℝ) / 32) (by norm_num)
    calc lam * E3 ≤ K₀ * x * Real.exp (-((1e-10 : ℝ) / 32 * x)) * E3 :=
          mul_le_mul_of_nonneg_right hl (by linarith)
      _ = K₀ * x * (Real.exp (-((1e-10 : ℝ) / 32 * x)) * E3) := by ring
      _ ≤ K₀ * x * (21 * (u * u)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hc : Dv * E3 ≤ 21 * K₀ * x * (u * u) := by
    have := hmul (3 * (1e-10 : ℝ) / 64) (by norm_num)
    calc Dv * E3 ≤ K₀ * x * Real.exp (-(3 * (1e-10 : ℝ) / 64 * x)) * E3 :=
          mul_le_mul_of_nonneg_right hD (by linarith)
      _ = K₀ * x * (Real.exp (-(3 * (1e-10 : ℝ) / 64 * x)) * E3) := by ring
      _ ≤ K₀ * x * (21 * (u * u)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hb : W * E3 ≤ 21 * K₀ * (u * u) := by
    have := hmul 24 (by norm_num)
    calc W * E3 ≤ K₀ * Real.exp (-(24 * x)) * E3 := mul_le_mul_of_nonneg_right hW (by linarith)
      _ = K₀ * (Real.exp (-(24 * x)) * E3) := by ring
      _ ≤ K₀ * (21 * (u * u)) := mul_le_mul_of_nonneg_left this hK₀
      _ = _ := by ring
  have hf : Real.exp (-t) ≤ u * u := by
    rw [← hu2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlE : lam ≤ lam * E3 := le_mul_of_one_le_right hl0 hE31
  have hWE : W ≤ W * E3 := le_mul_of_one_le_right hW0 hE31
  have hpx := hpoly x hx
  have hu1 : 1100 * (K₀ + 1) * (1 + x) ^ 2 * u ≤ 1 := by
    rw [hu]
    convert hpx using 2
  have hfJ : Real.exp (-t) * (4 + 2 * Jr) ≤ u * u * (4 + 2 * K₀ * x) :=
    mul_le_mul hf (by linarith) (by linarith) (by positivity)
  have hta : t * (lam * E3) ≤ (1 + x) * (21 * K₀ * x * (u * u)) :=
    mul_le_mul htx ha (by positivity) (by linarith)
  have htb : t * (W * E3) ≤ (1 + x) * (21 * K₀ * (u * u)) :=
    mul_le_mul htx hb (by positivity) (by linarith)
  have htc : t * (Dv * E3) ≤ (1 + x) * (21 * K₀ * x * (u * u)) :=
    mul_le_mul htx hc (by positivity) (by linarith)
  have hLHS : 2 * (2 * (lam + W) + (3 * (2 * (lam + W)) * t + 2 * W + t * Dv + 6 * W * t) *
      E3) + Real.exp (-t) * (4 + 2 * Jr) ≤
      4 * (lam * E3) + 4 * (W * E3) + 12 * (t * (lam * E3)) + 12 * (t * (W * E3)) +
        4 * (W * E3) + 2 * (t * (Dv * E3)) + 12 * (t * (W * E3)) +
        Real.exp (-t) * (4 + 2 * Jr) := by
    have e : 2 * (2 * (lam + W) + (3 * (2 * (lam + W)) * t + 2 * W + t * Dv + 6 * W * t) *
        E3) + Real.exp (-t) * (4 + 2 * Jr) = 4 * lam + 4 * W + 12 * (t * (lam * E3)) +
          12 * (t * (W * E3)) + 4 * (W * E3) + 2 * (t * (Dv * E3)) + 12 * (t * (W * E3)) +
          Real.exp (-t) * (4 + 2 * Jr) := by ring
    rw [e]
    linarith
  have hpoly2 : 4 * (21 * K₀ * x * (u * u)) + 4 * (21 * K₀ * (u * u)) +
      12 * ((1 + x) * (21 * K₀ * x * (u * u))) + 12 * ((1 + x) * (21 * K₀ * (u * u))) +
      4 * (21 * K₀ * (u * u)) + 2 * ((1 + x) * (21 * K₀ * x * (u * u))) +
      12 * ((1 + x) * (21 * K₀ * (u * u))) + u * u * (4 + 2 * K₀ * x) ≤
      1100 * (K₀ + 1) * (1 + x) ^ 2 * u * u := by
    have huu : 0 ≤ u * u := by positivity
    set y := 1 + x with hy
    have hxy : x ≤ y := by linarith
    have hy1 : 1 ≤ y := by linarith
    have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
    have hyy : y ≤ y ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hy1
    have hK1 : 0 ≤ y ^ 2 := by positivity
    have hKy2 : K₀ * y ^ 2 ≤ (K₀ + 1) * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hK1
    have hKy : K₀ ≤ (K₀ + 1) * y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy2 hK₀
      linarith
    have hKxy : K₀ * x ≤ (K₀ + 1) * y ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hxy hK₀
      have h2 := mul_le_mul_of_nonneg_left hyy hK₀
      linarith
    have hyKx : y * (K₀ * x) ≤ (K₀ + 1) * y ^ 2 := by
      have h1 : y * (K₀ * x) ≤ y * (K₀ * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy hK₀) (by linarith)
      have e : y * (K₀ * y) = K₀ * y ^ 2 := by ring
      linarith
    have hyK : y * K₀ ≤ (K₀ + 1) * y ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hyy hK₀
      have e : y ^ 2 * K₀ = K₀ * y ^ 2 := by ring
      linarith
    have h1y : 1 ≤ (K₀ + 1) * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K₀ + 1 by linarith) hK1
      linarith
    have : 4 * (21 * K₀ * x) + 4 * (21 * K₀) + 12 * (y * (21 * K₀ * x)) +
        12 * (y * (21 * K₀)) + 4 * (21 * K₀) + 2 * (y * (21 * K₀ * x)) +
        12 * (y * (21 * K₀)) + (4 + 2 * K₀ * x) ≤ 1100 * (K₀ + 1) * y ^ 2 := by
      have e1 : y * (21 * K₀ * x) = 21 * (y * (K₀ * x)) := by ring
      have e2 : y * (21 * K₀) = 21 * (y * K₀) := by ring
      rw [e1, e2]
      linarith
    have e3 : 4 * (21 * K₀ * x * (u * u)) + 4 * (21 * K₀ * (u * u)) +
        12 * (y * (21 * K₀ * x * (u * u))) + 12 * (y * (21 * K₀ * (u * u))) +
        4 * (21 * K₀ * (u * u)) + 2 * (y * (21 * K₀ * x * (u * u))) +
        12 * (y * (21 * K₀ * (u * u))) + u * u * (4 + 2 * K₀ * x) =
        (4 * (21 * K₀ * x) + 4 * (21 * K₀) + 12 * (y * (21 * K₀ * x)) +
        12 * (y * (21 * K₀)) + 4 * (21 * K₀) + 2 * (y * (21 * K₀ * x)) +
        12 * (y * (21 * K₀)) + (4 + 2 * K₀ * x)) * (u * u) := by ring
    rw [e3]
    calc _ ≤ 1100 * (K₀ + 1) * y ^ 2 * (u * u) := mul_le_mul_of_nonneg_right this huu
      _ = _ := by ring
  calc _ ≤ _ := hLHS
    _ ≤ _ := by linarith
    _ ≤ 1100 * (K₀ + 1) * (1 + x) ^ 2 * u * u := hpoly2
    _ ≤ 1 * u := by nlinarith
    _ = u := one_mul u

omit [NeZero l] in
/-- Polynomial growth against the exponential: for `c > 0`, `K(1 + x)² ≤ e^{cx}` for large
`x`. -/
private theorem tssp_poly' {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → K * (1 + x) ^ 2 ≤ Real.exp (c * x) := by
  obtain ⟨x₀, hx₀, h⟩ := tssp_poly hc K
  refine ⟨x₀, hx₀, fun x hx => ?_⟩
  have h1 := h x hx
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h1
  exact h1

set_option maxHeartbeats 1000000 in
omit [NeZero l] in
/-- The reference lengths of (13.41) [cl:heat] on the transition window: for `Y ≥ c` and
`s ≤ dx`, `x ≤ 2 log 𝔪`, `d = 10⁻¹⁰`, the length `ℓ_s = (Y³𝔪^{−2}e^{−s})^{−1/2}` is at most
`𝔪^{3/2}` and `Cℓ_s𝔪^{−4} ≤ e^{−(dx/2000 + 1)/2}`, for large `𝔪`. -/
private theorem tssp_len {c C 𝔪 Y x s : ℝ} (hc0 : 0 < c) (hC : 0 < C) (h𝔪2 : 2 ≤ 𝔪)
    (h𝔪C : 3 * C ≤ 𝔪) (h𝔪c3 : (1 / c ^ 3) ^ 2 ≤ 𝔪) (hcY : c ≤ Y) (hx0 : 0 < x)
    (hxL : x ≤ 2 * Real.log 𝔪) (hs2 : s ≤ (1e-10 : ℝ) * x) :
    (Y ^ 3 / 𝔪 ^ 2 * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (3 / 2 : ℝ) ∧
      C * (Y ^ 3 / 𝔪 ^ 2 * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) / 𝔪 ^ 4 ≤
        Real.sqrt (Real.exp (-((1e-10 : ℝ) * x / 2000 + 1))) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  have hs₀L : (1e-10 : ℝ) * x ≤ Real.log 𝔪 := by linarith
  have hsL : s ≤ Real.log 𝔪 := hs2.trans hs₀L
  have hsL2 : s ≤ Real.log 𝔪 / 2 := by nlinarith
  set a : ℝ := Y ^ 3 / 𝔪 ^ 2 * Real.exp (-s) with ha
  have ha0 : 0 < a := by positivity
  have hY3 : c ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hc0.le hcY 3
  set z₁ : ℝ := Real.exp (-(Real.log 𝔪 / 2)) with hz₁
  have hz₁0 : 0 < z₁ := Real.exp_pos _
  have hzz : z₁ * z₁ = 1 / 𝔪 := by
    rw [hz₁, ← Real.exp_add, one_div]
    nth_rewrite 3 [← Real.exp_log h𝔪0]
    rw [← Real.exp_neg]
    ring_nf
  have hes : z₁ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have hc3 : z₁ ≤ c ^ 3 := by
    have hc30 : 0 < c ^ 3 := by positivity
    have h1 : z₁ ^ 2 ≤ (c ^ 3) ^ 2 := by
      rw [sq, hzz]
      rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at h𝔪c3
      rw [div_le_iff₀ h𝔪0]
      linarith
    exact (pow_le_pow_iff_left₀ hz₁0.le hc30.le two_ne_zero).mp h1
  have ham : 𝔪 ^ (-3 : ℝ) ≤ a := by
    have e : 𝔪 ^ (-3 : ℝ) = 1 / 𝔪 ^ 2 * (1 / 𝔪) := by
      rw [Real.rpow_neg h𝔪0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have e2 : a = 1 / 𝔪 ^ 2 * (Y ^ 3 * Real.exp (-s)) := by rw [ha]; ring
    rw [e, e2, ← hzz]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hc3.trans hY3) hes hz₁0.le (by positivity))
      (by positivity)
  have hℓ : a ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (3 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) ham (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [← Real.rpow_mul h𝔪0.le] at h1
    norm_num at h1
    exact h1
  refine ⟨hℓ, ?_⟩
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hℓ2 : a ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ 2 := by
    refine hℓ.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hL1 : C * a ^ (-(1 / 2 : ℝ)) / 𝔪 ^ 4 ≤ C / 𝔪 ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hℓ2 hC.le
    nlinarith [pow_pos h𝔪0 2, pow_pos h𝔪0 4]
  set z : ℝ := Real.exp (-1) / 𝔪 with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one h𝔪0]
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hzle : z ≤ Real.exp (-((1e-10 : ℝ) * x / 2000 + 1)) := by
    have e : Real.exp (-1) / 𝔪 = Real.exp (-(Real.log 𝔪 + 1)) := by
      rw [show -(Real.log 𝔪 + 1) = -1 + -Real.log 𝔪 by ring, Real.exp_add,
        Real.exp_neg (Real.log 𝔪), Real.exp_log h𝔪0, div_eq_mul_inv]
    rw [hz, e]
    exact Real.exp_le_exp.mpr (by linarith)
  have hzs : z ≤ Real.sqrt (Real.exp (-((1e-10 : ℝ) * x / 2000 + 1))) := by
    refine le_trans ?_ (Real.sqrt_le_sqrt hzle)
    have : z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz0).symm
    rw [this]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hCz : C / 𝔪 ^ 2 ≤ z := by
    rw [hz, div_le_div_iff₀ (by positivity) h𝔪0]
    have he : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      have := Real.exp_one_lt_d9
      rw [← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
omit [NeZero l] in
/-- The closing of the exponents of (13.5) [cl:smooth] on the transition window, with
`x = log 𝔟`, `d = 10⁻¹⁰`, `s₀ = dx`, `ε_m = 5e^{−3dx/32}`: for large `𝔪` with `𝔟 ≤ 2𝔪`,
`𝔪 ≤ 𝔟^{A_b}`, `c ≤ Y ≤ C_Y(1 + log 𝔪)` and `𝔪⁸ ≤ V`, the scales of the freezing window, the
bound `J·Y/𝔪 ≤ ε_m` for `J ≤ 𝔟^{.0032}e^{7s}` and `0 ≤ s ≤ s₀`, the reference lengths of (13.41)
[cl:heat], and the final count `2η + e^{−t}(4 + 2J₁) ≤ 𝔟^{−d/4000}` with the martingale level
`λ`, the drift level `D` and `J₁ = ⌈C'' log 𝔪⌉`. -/
private theorem tssp_asym {Ab CY C C₂ C₃ C'' c CL DS : ℝ} (hAb : 1 ≤ Ab) (hCY : 0 < CY)
    (hC : 0 < C) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hc0 : 0 < c) (hCL : 0 ≤ CL) (hDS : 0 < DS) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ 𝔪 𝔟 Y V εm lam Dv : ℝ, M ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
      c ≤ Y → Y ≤ CY * (1 + Real.log 𝔪) → 𝔪 ^ 8 ≤ V →
      εm = 5 * Real.exp (-(3 * (1e-10 : ℝ) / 32 * Real.log 𝔟)) →
      lam = Real.sqrt (C₂ * (εm ^ (2 / 3 : ℝ) + εm) * Real.log 𝔟) *
        Real.sqrt (2 * (2 * CL + DS + 3) * Real.log 𝔪) →
      Dv = C₃ * (1 + Real.log 𝔪) * Real.sqrt εm →
      0 < Real.log 𝔟 ∧ (1e-10 : ℝ) * Real.log 𝔟 ≤ Real.log 𝔪 ∧
      3 * ((1e-10 : ℝ) * Real.log 𝔟) / 8 + (1e-10 : ℝ) * Real.log 𝔟 / 2000 + 1 ≤
        (1e-10 : ℝ) * Real.log 𝔟 / 2 ∧
      (∀ s J : ℝ, s ≤ (1e-10 : ℝ) * Real.log 𝔟 → J ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s) →
        J / (1 / (1 / 𝔪 * Y)) ≤ εm) ∧
      εm ≤ 1 ∧
      Real.exp (-(3 * ((1e-10 : ℝ) * Real.log 𝔟) / 8)) / min 1 c ≤ 1 / 4 ∧
      (∀ s, 3 * ((1e-10 : ℝ) * Real.log 𝔟) / 8 ≤ s → s ≤ (1e-10 : ℝ) * Real.log 𝔟 →
        Y ≤ Real.exp s ∧ (Y ^ 3 / 𝔪 ^ 2 * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) ≤ 𝔪 ^ (3 / 2 : ℝ) ∧
        C * (Y ^ 3 / 𝔪 ^ 2 * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) / 𝔪 ^ 4 ≤
          Real.sqrt (Real.exp (-((1e-10 : ℝ) * Real.log 𝔟 / 2000 + 1)))) ∧
      ∀ t, (1e-10 : ℝ) * Real.log 𝔟 / 2000 ≤ t → t ≤ (1e-10 : ℝ) * Real.log 𝔟 / 2000 + 1 →
        2 * (2 * (lam + V ^ (-3 : ℝ)) + (3 * (2 * (lam + V ^ (-3 : ℝ))) * t +
          2 * V ^ (-3 : ℝ) + t * Dv + 6 * V ^ (-3 : ℝ) * t) * Real.exp (3 * t)) +
          Real.exp (-t) * (4 + 2 * (⌈C'' * Real.log 𝔪⌉₊ : ℝ)) ≤
          𝔟 ^ (-((1e-10 : ℝ) / 4000)) := by
  have hc : 0 < min 1 c := lt_min one_pos hc0
  obtain ⟨xa, -, hxa⟩ := tssp_poly' (c := (0.99 : ℝ)) (by norm_num) (2 * CY * (1 + Ab))
  obtain ⟨xb, -, hxb⟩ := tssp_poly' (c := 3 * (1e-10 : ℝ) / 32) (by norm_num) 5
  obtain ⟨xc, -, hxc⟩ := tssp_poly' (c := (1e-10 : ℝ) / 8) (by norm_num) (CY * (1 + Ab))
  obtain ⟨xd, -, hxd⟩ := tssp_poly' (c := 3 * (1e-10 : ℝ) / 8) (by norm_num) (4 / min 1 c)
  set K₀ : ℝ := Real.sqrt (20 * C₂ * (2 * CL + DS + 3) * Ab) + 3 * C₃ * (1 + Ab) + 2 ^ 24 +
    (|C''| * Ab + 1) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  obtain ⟨xe, -, hxe⟩ := tssp_final hK₀0
  set X₀ : ℝ := max (max (max xa xb) (max xc xd)) (max xe 1e11) with hX₀
  refine ⟨max (max (Real.exp (Ab * X₀)) (3 * C)) (max 2 ((1 / c ^ 3) ^ 2)),
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro 𝔪 𝔟 Y V εm lam Dv h𝔪 h𝔟0 h𝔟 h𝔪𝔟 hcY hYL hV hεm hlam hDv
  have h𝔪2 : 2 ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪c3 : (1 / c ^ 3) ^ 2 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 3 * C ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪X : Real.exp (Ab * X₀) ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hAb0 : 0 < Ab := by linarith
  set x := Real.log 𝔟 with hx
  have hL𝔪 : Real.log 𝔪 ≤ Ab * x := by
    have h := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟0] at h
  have hLX : Ab * X₀ ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (Ab * X₀)]
    exact Real.log_le_log (Real.exp_pos _) h𝔪X
  have hxX : X₀ ≤ x := le_of_mul_le_mul_left (hLX.trans hL𝔪) hAb0
  have hxa' : xa ≤ x := le_trans (by simp [hX₀]) hxX
  have hxb' : xb ≤ x := le_trans (by simp [hX₀]) hxX
  have hxc' : xc ≤ x := le_trans (by simp [hX₀]) hxX
  have hxd' : xd ≤ x := le_trans (by simp [hX₀]) hxX
  have hxe' : xe ≤ x := le_trans (by simp [hX₀]) hxX
  have hx11 : (1e11 : ℝ) ≤ x := le_trans (by simp [hX₀]) hxX
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx11
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hxL : x ≤ 2 * Real.log 𝔪 := by
    have h1 : 𝔟 ≤ 𝔪 ^ 2 := by nlinarith
    have h2 := Real.log_le_log h𝔟0 h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hs₀L : (1e-10 : ℝ) * x ≤ Real.log 𝔪 := by nlinarith
  have hY0 : 0 < Y := by linarith
  have h𝔟e : Real.exp x = 𝔟 := Real.exp_log h𝔟0
  have h1x : x ≤ (1 + x) ^ 2 := by nlinarith
  have hYx : Y ≤ CY * (1 + Ab) * (1 + x) ^ 2 := by
    have h1 : 1 + Real.log 𝔪 ≤ (1 + Ab) * (1 + x) ^ 2 := by
      have h2 : Ab * x ≤ Ab * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h1x hAb0.le
      have h3 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    calc Y ≤ CY * (1 + Real.log 𝔪) := hYL
      _ ≤ CY * ((1 + Ab) * (1 + x) ^ 2) := mul_le_mul_of_nonneg_left h1 hCY.le
      _ = _ := by ring
  -- `Y ≤ e^{dx/8}`
  have hYe : Y ≤ Real.exp ((1e-10 : ℝ) / 8 * x) := hYx.trans (hxc x hxc')
  -- `ε_m ≤ 1`
  have hεm1 : εm ≤ 1 := by
    have h := hxb x hxb'
    have h5 : 5 ≤ Real.exp (3 * (1e-10 : ℝ) / 32 * x) := by nlinarith
    rw [hεm, Real.exp_neg]
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h5
  have hεm0 : 0 < εm := by rw [hεm]; positivity
  refine ⟨hx0, hs₀L, by nlinarith, ?_, hεm1, ?_, ?_, ?_⟩
  · -- the fourth moments before the stop
    intro s J hs hJ
    have e1 : J / (1 / (1 / 𝔪 * Y)) = J * Y / 𝔪 := by field_simp
    rw [e1, div_le_iff₀ h𝔪0, hεm]
    set a : ℝ := 3 * (1e-10 : ℝ) / 32 * x with ha
    have h1 := hxa x hxa'
    have hYa : 2 * Y ≤ Real.exp (0.99 * x) := by
      refine le_trans ?_ h1
      linarith
    have hJ1 : J ≤ Real.exp (0.0032 * x + 7 * ((1e-10 : ℝ) * x)) := by
      refine hJ.trans ?_
      rw [Real.rpow_def_of_pos h𝔟0, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by rw [← hx]; linarith)
    have hJY : J * (2 * Y) ≤ Real.exp (x - a) := by
      calc J * (2 * Y) ≤ Real.exp (0.0032 * x + 7 * ((1e-10 : ℝ) * x)) * Real.exp (0.99 * x) :=
            mul_le_mul hJ1 hYa (by linarith) (Real.exp_pos _).le
        _ ≤ Real.exp (x - a) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by rw [ha]; nlinarith)
    have h2 : Real.exp (x - a) = 𝔟 * Real.exp (-a) := by
      rw [← h𝔟e, ← Real.exp_add]
      ring_nf
    have h3 : 𝔟 * Real.exp (-a) ≤ 2 * 𝔪 * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right h𝔟 (Real.exp_pos _).le
    have h4 : 0 ≤ Real.exp (-a) * 𝔪 := by positivity
    linarith
  · -- `e^{−3s₀/8}/c ≤ 1/4`
    have h := hxd x hxd'
    have h4 : 4 / min 1 c ≤ Real.exp (3 * (1e-10 : ℝ) / 8 * x) := by
      have : 4 / min 1 c ≤ 4 / min 1 c * (1 + x) ^ 2 :=
        le_mul_of_one_le_right (by positivity) (by nlinarith)
      linarith
    have e : -(3 * ((1e-10 : ℝ) * x) / 8) = -(3 * (1e-10 : ℝ) / 8 * x) := by ring
    rw [e, Real.exp_neg]
    have h5 : (Real.exp (3 * (1e-10 : ℝ) / 8 * x))⁻¹ ≤ (4 / min 1 c)⁻¹ :=
      inv_anti₀ (by positivity) h4
    rw [inv_div] at h5
    calc (Real.exp (3 * (1e-10 : ℝ) / 8 * x))⁻¹ / min 1 c ≤ min 1 c / 4 / min 1 c :=
          div_le_div_of_nonneg_right h5 hc.le
      _ = 1 / 4 := by field_simp
  · -- the reference lengths of (13.41)
    intro s hs1 hs2
    exact ⟨hYe.trans (Real.exp_le_exp.mpr (by nlinarith)),
      tssp_len hc0 hC h𝔪2 h𝔪C h𝔪c3 hcY hx0 hxL hs2⟩
  · -- the final count
    intro t ht1 ht2
    have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
    have hDv0 : 0 ≤ Dv := by rw [hDv]; positivity
    have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
    have hW0 : 0 ≤ V ^ (-3 : ℝ) := Real.rpow_nonneg hV0.le _
    -- the martingale level
    have hpow : εm ≤ εm ^ (2 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hεm0 hεm1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h
    have hpow2 : εm ^ (2 / 3 : ℝ) ≤ 5 * Real.exp (-((1e-10 : ℝ) / 16 * x)) := by
      rw [hεm, Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
      have h5 : (5 : ℝ) ^ (2 / 3 : ℝ) ≤ 5 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
          (by norm_num : (2 / 3 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      have e : -(3 * (1e-10 : ℝ) / 32 * x) * (2 / 3) = -((1e-10 : ℝ) / 16 * x) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    set e2 : ℝ := Real.exp (-((1e-10 : ℝ) / 32 * x)) with he2
    have he2sq : Real.exp (-((1e-10 : ℝ) / 16 * x)) = e2 ^ 2 := by
      rw [he2, sq, ← Real.exp_add]
      ring_nf
    have hK' : 0 ≤ 20 * C₂ * (2 * CL + DS + 3) * Ab := by positivity
    have hlamb : lam ≤ K₀ * x * e2 := by
      have hin : C₂ * (εm ^ (2 / 3 : ℝ) + εm) * x * (2 * (2 * CL + DS + 3) * Real.log 𝔪) ≤
          20 * C₂ * (2 * CL + DS + 3) * Ab * (x * e2) ^ 2 := by
        have h1 : εm ^ (2 / 3 : ℝ) + εm ≤ 10 * e2 ^ 2 := by rw [← he2sq]; linarith
        have h2 : 2 * (2 * CL + DS + 3) * Real.log 𝔪 ≤ 2 * (2 * CL + DS + 3) * (Ab * x) :=
          mul_le_mul_of_nonneg_left hL𝔪 (by positivity)
        have h3 : C₂ * (εm ^ (2 / 3 : ℝ) + εm) * x ≤ C₂ * (10 * e2 ^ 2) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC₂.le) hx0.le
        calc _ ≤ C₂ * (10 * e2 ^ 2) * x * (2 * (2 * CL + DS + 3) * (Ab * x)) :=
              mul_le_mul h3 h2 (by positivity) (by positivity)
          _ = _ := by ring
      rw [hlam, ← Real.sqrt_mul (by positivity)]
      calc _ ≤ Real.sqrt (20 * C₂ * (2 * CL + DS + 3) * Ab * (x * e2) ^ 2) :=
            Real.sqrt_le_sqrt hin
        _ = Real.sqrt (20 * C₂ * (2 * CL + DS + 3) * Ab) * (x * e2) := by
            rw [Real.sqrt_mul hK', Real.sqrt_sq (by positivity)]
        _ ≤ K₀ * (x * e2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hK₀]
            have : 0 ≤ 3 * C₃ * (1 + Ab) + 2 ^ 24 + (|C''| * Ab + 1) := by positivity
            linarith
        _ = K₀ * x * e2 := by ring
    -- the drift level
    have hDvb : Dv ≤ K₀ * x * Real.exp (-(3 * (1e-10 : ℝ) / 64 * x)) := by
      set e3 : ℝ := Real.exp (-(3 * (1e-10 : ℝ) / 64 * x)) with he3
      have hs : Real.sqrt εm ≤ 3 * e3 := by
        have e : εm = 5 * (e3 * e3) := by
          rw [hεm, he3, ← Real.exp_add]
          ring_nf
        rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by positivity)]
        have h5 : Real.sqrt 5 ≤ 3 := by
          rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
      have h1 : 1 + Real.log 𝔪 ≤ (1 + Ab) * x := by nlinarith
      rw [hDv]
      calc C₃ * (1 + Real.log 𝔪) * Real.sqrt εm ≤ C₃ * ((1 + Ab) * x) * (3 * e3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₃.le) hs (Real.sqrt_nonneg _)
              (by positivity)
        _ = 3 * C₃ * (1 + Ab) * (x * e3) := by ring
        _ ≤ K₀ * (x * e3) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hK₀]
            have : 0 ≤ Real.sqrt (20 * C₂ * (2 * CL + DS + 3) * Ab) := Real.sqrt_nonneg _
            have : 0 ≤ (2 : ℝ) ^ 24 + (|C''| * Ab + 1) := by positivity
            linarith
        _ = K₀ * x * e3 := by ring
    -- the polynomial errors
    have hWb : V ^ (-3 : ℝ) ≤ K₀ * Real.exp (-(24 * x)) := by
      have h1 : (𝔟 / 2) ^ 24 ≤ V ^ 3 := by
        calc (𝔟 / 2) ^ 24 ≤ 𝔪 ^ 24 := pow_le_pow_left₀ (by positivity) (by linarith) 24
          _ = (𝔪 ^ 8) ^ 3 := by ring
          _ ≤ V ^ 3 := pow_le_pow_left₀ (by positivity) hV 3
      have h2 : (𝔟 / 2) ^ 24 = Real.exp (24 * x) / 2 ^ 24 := by
        rw [div_pow, ← h𝔟e, ← Real.exp_natCast_mul]
        norm_num
      rw [Real.rpow_neg hV0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (V ^ 3)⁻¹ ≤ ((𝔟 / 2) ^ 24)⁻¹ := inv_anti₀ (by positivity) h1
        _ = 2 ^ 24 * Real.exp (-(24 * x)) := by rw [h2, Real.exp_neg]; field_simp
        _ ≤ K₀ * Real.exp (-(24 * x)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [hK₀]
            have : 0 ≤ Real.sqrt (20 * C₂ * (2 * CL + DS + 3) * Ab) := Real.sqrt_nonneg _
            have : 0 ≤ 3 * C₃ * (1 + Ab) := by positivity
            have : 0 ≤ |C''| * Ab + 1 := by positivity
            linarith
    -- the head length
    have hJb : (⌈C'' * Real.log 𝔪⌉₊ : ℝ) ≤ K₀ * x := by
      have h1 : ⌈C'' * Real.log 𝔪⌉₊ ≤ ⌈|C''| * Real.log 𝔪⌉₊ :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self _) hlog0)
      have h2 : (⌈|C''| * Real.log 𝔪⌉₊ : ℝ) < |C''| * Real.log 𝔪 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h3 : (⌈C'' * Real.log 𝔪⌉₊ : ℝ) ≤ ⌈|C''| * Real.log 𝔪⌉₊ := by exact_mod_cast h1
      have h4 : |C''| * Real.log 𝔪 ≤ |C''| * (Ab * x) :=
        mul_le_mul_of_nonneg_left hL𝔪 (abs_nonneg _)
      have h5 : (|C''| * Ab + 1) * x ≤ K₀ * x := by
        refine mul_le_mul_of_nonneg_right ?_ hx0.le
        rw [hK₀]
        have : 0 ≤ Real.sqrt (20 * C₂ * (2 * CL + DS + 3) * Ab) := Real.sqrt_nonneg _
        have : 0 ≤ 3 * C₃ * (1 + Ab) := by positivity
        linarith
      have e : (|C''| * Ab + 1) * x = |C''| * (Ab * x) + x := by ring
      linarith
    have h := hxe x t lam Dv (V ^ (-3 : ℝ)) (⌈C'' * Real.log 𝔪⌉₊ : ℝ) hxe' ht1 ht2 hlam0 hlamb
      hDv0 hDvb hW0 hWb (by positivity) hJb
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos h𝔟0]
    congr 1
    ring

omit [NeZero l] in
/-- The count of the chaos failure event of (13.5) [cl:smooth] in §13.9:
`4V²·12V⁴h²∑v²/V^{−8} ≤ 𝔪^{−(D+1)}` for `h = C V^A` and mesh `≤ V^{−(2A+17+D)}`. -/
private theorem tssp_chaosArith {W 𝔪 Cn An DS S mesh : ℝ} (h𝔪1 : 1 ≤ 𝔪) (h𝔪W : 𝔪 ≤ W)
    (hCn : 48 * Cn ^ 2 ≤ 𝔪) (hDS : 0 < DS) (hS : S ≤ mesh)
    (hmesh : mesh ≤ W ^ (-(2 * An + 17 + DS))) :
    4 * W ^ 2 * (12 * W ^ 4 * (Cn * W ^ An) ^ 2 * S / (W ^ (-4 : ℝ)) ^ 2) ≤
      𝔪 ^ (-(DS + 1)) := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have h1 : (W ^ (-4 : ℝ)) ^ 2 = (W ^ (8 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hW0.le, inv_pow, ← Real.rpow_mul_natCast hW0.le]
    norm_num
  have h2 : (W ^ An) ^ 2 = W ^ (An * 2) := by
    rw [← Real.rpow_mul_natCast hW0.le]
    norm_num
  have h3 : W ^ 2 * W ^ 4 = W ^ (6 : ℝ) := by
    rw [← pow_add, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e : 4 * W ^ 2 * (12 * W ^ 4 * (Cn * W ^ An) ^ 2 * S / (W ^ (-4 : ℝ)) ^ 2) =
      48 * Cn ^ 2 * (W ^ (6 + An * 2 + 8) * S) := by
    rw [h1, mul_pow, h2, Real.rpow_add hW0, Real.rpow_add hW0, ← h3]
    field_simp
    ring
  rw [e]
  have h4 : W ^ (6 + An * 2 + 8) * S ≤ W ^ (-3 - DS) := by
    calc W ^ (6 + An * 2 + 8) * S ≤ W ^ (6 + An * 2 + 8) * W ^ (-(2 * An + 17 + DS)) :=
          mul_le_mul_of_nonneg_left (hS.trans hmesh) (by positivity)
      _ = W ^ (-3 - DS) := by rw [← Real.rpow_add hW0]; ring_nf
  have h5 : 48 * Cn ^ 2 * W ^ (-3 - DS) ≤ W * W ^ (-3 - DS) :=
    mul_le_mul_of_nonneg_right (hCn.trans h𝔪W) (by positivity)
  have h6 : W * W ^ (-3 - DS) = W ^ (-2 - DS) := by
    calc W * W ^ (-3 - DS) = W ^ (1 : ℝ) * W ^ (-3 - DS) := by rw [Real.rpow_one]
      _ = W ^ (-2 - DS) := by rw [← Real.rpow_add hW0]; ring_nf
  have h7 : W ^ (-2 - DS) ≤ 𝔪 ^ (-2 - DS) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h𝔪W (by linarith)
  have h8 : 𝔪 ^ (-2 - DS) ≤ 𝔪 ^ (-(DS + 1)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  calc 48 * Cn ^ 2 * (W ^ (6 + An * 2 + 8) * S) ≤ 48 * Cn ^ 2 * W ^ (-3 - DS) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ _ := by linarith

omit [NeZero l] in
/-- The count of a dilation failure event of (13.5) [cl:smooth] in §13.9:
`2V e^{−λ²/(2σ²)} ≤ 𝔪^{−(D+1)}` at `λ = σ(2(2C_L + D + 3) log 𝔪)^{1/2}`, `V ≤ 𝔪^{2C_L}`. -/
private theorem tssp_dilArith {V 𝔪 CL DS σ lam : ℝ} (h𝔪 : 2 ≤ 𝔪) (hV : V ≤ 𝔪 ^ (2 * CL))
    (hσ : 0 < σ) (hlam : lam = σ * Real.sqrt (2 * (2 * CL + DS + 3) * Real.log 𝔪))
    (hCL : 0 ≤ CL) (hDS : 0 < DS) :
    2 * V * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) ≤ 𝔪 ^ (-(DS + 1)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hl2 : lam ^ 2 = σ ^ 2 * (2 * (2 * CL + DS + 3) * Real.log 𝔪) := by
    rw [hlam, mul_pow, Real.sq_sqrt (by positivity)]
  have e : -lam ^ 2 / (2 * σ ^ 2) = Real.log 𝔪 * (-(2 * CL + DS + 3)) := by
    rw [hl2]; field_simp
  rw [e, ← Real.rpow_def_of_pos h𝔪0]
  have h1 : 2 * V * 𝔪 ^ (-(2 * CL + DS + 3)) ≤ 2 * 𝔪 ^ (2 * CL) * 𝔪 ^ (-(2 * CL + DS + 3)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : 𝔪 ^ (2 * CL) * 𝔪 ^ (-(2 * CL + DS + 3)) = 𝔪 ^ (-(DS + 1)) * 𝔪 ^ (-2 : ℝ) := by
    rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]; ring_nf
  have h3 : 2 * 𝔪 ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg h𝔪0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have h4 : 0 ≤ 𝔪 ^ (-(DS + 1)) := by positivity
  calc 2 * V * 𝔪 ^ (-(2 * CL + DS + 3)) ≤ _ := h1
    _ = 𝔪 ^ (-(DS + 1)) * (2 * 𝔪 ^ (-2 : ℝ)) := by rw [mul_assoc, h2]; ring
    _ ≤ 𝔪 ^ (-(DS + 1)) * 1 := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := mul_one _

omit [NeZero l] in
/-- Five failure events of probability `𝔪^{−(D+1)}` each cost at most `𝔪^{−D}` for
`𝔪 ≥ 5`. -/
private theorem tssp_five {𝔪 DS : ℝ} (h𝔪 : 5 ≤ 𝔪) : 5 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]; ring_nf
  rw [e]
  have h1 : 5 * 𝔪⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h𝔪0]; exact h𝔪
  have h2 : 0 ≤ 𝔪 ^ (-DS) := by positivity
  nlinarith

set_option hygiene false
/-- The data of §13 at node `k` along the grid path. -/
local notation "§D[" k "]" => clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
  ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)

/-- The function of the state near the root at node `k`. -/
local notation "§F[" k "]" => comparisonNode_fn E (1 / 𝔪) m.im ρ X
  ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)

/-- The state at node `k`. -/
local notation "§P[" k "]" => ((gridX g (1 / 𝔪) k ω, gridTime g k) : (Site l → ℝ) × ℝ)
set_option hygiene true

set_option hygiene false
/-- The reference lengths `ℓ_s = (c₀e^{−s})^{−1/2}` of (13.41) [cl:heat] at the origin data. -/
local notation "§L[" s "]" => ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
  (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m * Real.exp (-s)) ^ (-(1 / 2 : ℝ))
set_option hygiene true

set_option maxHeartbeats 1000000 in
/-- The pathwise part of (13.5) [cl:smooth] on the transition window: at a node `k` with
`s_k ≥ s₀/2` before the stop of §19.2, with the steps in the ball, the remainder sums, the
dilation primitives and the chaos sums of `Q` and `𝒫^♮` within their levels, the freezing node
`r` with `s_k − s_r ∈ [s₀/2000, s₀/2000 + 1]` gives (13.5) at node `k` with
`‖𝒯‖_{L²(c)→∞} ≤ 16C` and `‖ℰ‖ + ‖Q‖` at most the target. -/
private theorem tssp_path {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 c ρ C₁ A₁ C₃ C C'' lam Dv εm s₀ x₀ tgt : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {k : ℕ}
    {B : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ → Site l → GridSpace (Site l) n Ωs →
      Matrix (Site l) (Site l) ℂ}
    {Hc : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ → Site l → Site l →
      GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}
    (h𝔪 : 1 ≤ 𝔪) (hY : 0 < m.im) (hC : 0 < C) (hC₃ : 0 < C₃)
    (hc : 0 < min 1 c)
    (hk : k ≤ n) (hkL : ∀ j ≤ k, TsNode true E 𝔪 𝔟 c ρ m g ω j) (hks : s₀ / 2 ≤ gridTime g k)
    (hs₀' : 3 * s₀ / 8 + s₀ / 2000 + 1 ≤ s₀ / 2)
    (hmesh1 : g.mesh ≤ 1) (hmesh5 : g.mesh ≤ (Fintype.card (Site l) : ℝ) ^ (-5 : ℝ))
    (hT : g.time (Fin.last n) ≤ s₀) (hTl : g.time (Fin.last n) ≤ Real.log 𝔪)
    (hfix : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
      tsMargin E 𝔪 c m p ν₀ → (contStep E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀)
    (hball : ∀ j < n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁))
    (hbox : ∀ j < n, boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) =
      Real.sqrt (g.stepVarN (1 / 𝔪) j))
    (hrem : ∑ j ∈ Finset.range k, C₁ * ((l : ℝ) ^ 2) ^ A₁ *
      (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
        (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) ≤ 2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ))
    (hC₁ : 0 ≤ C₁)
    (hexpX : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ j < n,
      tsStep_good E 𝔪 c ρ m g ω j →
      ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) → ∀ a b,
      ‖X §D[j + 1] a b - X §D[j] a b -
        ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) * genM (1 / 𝔪) §F[j] §P[j] a b -
        (∑ y, (((gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y : ℝ) : ℂ) *
          comparisonStep_lin §F[j] §P[j] y a b) -
        ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
          ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ
            (comparisonStep_quad §F[j] §P[j] a b *ᵥ fun y => (drawAt ω j y : ℂ)) -
            (comparisonStep_quad §F[j] §P[j] a b).trace)‖ ≤
        C₁ * ((l : ℝ) ^ 2) ^ A₁ * (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
          (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)))
    (hcaps : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ j,
      tsStep_good E 𝔪 c ρ m g ω j → (§D[j]).J 0 / (§D[j]).m ≤ 1 →
      OpNormLe (genM (1 / 𝔪) §F[j] §P[j] - (-§F[j] §P[j] + §F[j] §P[j] * §F[j] §P[j]))
        (C₃ * (1 + Real.log 𝔪) * Real.sqrt ((§D[j]).J 0 / (§D[j]).m)))
    (hBd : ∀ X j y, j < k → 3 * s₀ / 8 ≤ gridTime g j →
      B X j y ω = tsStep_linProc E 𝔪 c ρ m g X j y ω)
    (hHd : ∀ X j a b, j < k → Hc X j a b ω = tsStep_quadProc E 𝔪 c ρ m g X j a b ω)
    (hdil : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ j ≤ n,
      ‖∑ i ∈ Finset.range j,
        ((boxInd x₀ (drawAt ω i) * Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B X i y ω‖ ≤ lam)
    (hch : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ a b, ∀ j ≤ n,
      ‖∑ i ∈ Finset.range j, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ (Hc X i a b ω *ᵥ fun y => (drawAt ω i y : ℂ)) -
          (Hc X i a b ω).trace)‖ ≤ (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ))
    (hε : ∀ s J : ℝ, s ≤ s₀ → J ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s) →
      J / (1 / (1 / 𝔪 * m.im)) ≤ εm)
    (hεm : εm ≤ 1)
    (hDv : C₃ * (1 + Real.log 𝔪) * Real.sqrt εm ≤ Dv)
    (hmult : ∀ s : ℝ, 0 ≤ s → OpNormLe (refQ (analyticQ
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) s) (Real.exp (-s) / min 1 c))
    (hQs : min 1 c / 8 + Real.exp (-(3 * s₀ / 8)) / min 1 c ≤ 1 / 2)
    (hheat : ∀ (r : ℝ) (d : RespData l),
      (∀ x, (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m * Real.exp (-r) / 2 ≤
          d.mass x ∧ d.mass x ≤ 2 * ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) * Real.exp (-r)) →
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
      (∀ a, ∑ b, d.P a b = 1) →
      LoewnerLe ((1 / 2 : ℝ) • refL (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).Lap
        ((clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
          (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m) r) d.Lap →
      0 ≤ r → m.im ≤ Real.exp r → §L[r] ≤ l → §L[r] ≤ 𝔪 ^ (3 / 2 : ℝ) →
      ∀ j : ℕ, C'' * Real.log 𝔪 ≤ j → ∀ f : Site l → ℝ,
        ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
          (C * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + C * §L[r] / l)) ^ 2 *
            (∑ x, d.mass x * |f x|) ^ 2)
    (hsc : ∀ s, 3 * s₀ / 8 ≤ s → s ≤ s₀ → m.im ≤ Real.exp s ∧ §L[s] ≤ l ∧
      §L[s] ≤ 𝔪 ^ (3 / 2 : ℝ) ∧ C * §L[s] / l ≤ Real.sqrt (Real.exp (-(s₀ / 2000 + 1))))
    (hfin : ∀ t, s₀ / 2000 ≤ t → t ≤ s₀ / 2000 + 1 →
      2 * (2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ)) +
        (3 * (2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ))) * t +
          2 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) + t * Dv +
          6 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) * t) * Real.exp (3 * t)) +
        Real.exp (-t) * (4 + 2 * (⌈C'' * Real.log 𝔪⌉₊ : ℝ)) ≤ tgt) :
    SmoothSplit §D[k] (16 * C) tgt := by
  have hVl : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := typicalImproveSteps_card
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪
  have hΔt : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := fun j =>
    (typicalImproveSteps_time g j).2.2.1
  have hmono : Monotone (gridTime g) := monotone_nat_of_le_succ fun j => by linarith [hΔt j]
  have hsT : ∀ j, gridTime g j ≤ s₀ := fun j => ((typicalImproveSteps_time g j).2.1).trans hT
  have hs0 : ∀ j, 0 ≤ gridTime g j := fun j => (typicalImproveSteps_time g j).1
  have hsL : ∀ j, gridTime g j ≤ Real.log 𝔪 := fun j =>
    ((typicalImproveSteps_time g j).2.1).trans hTl
  have hnode := fun j (hj : j ≤ k) => tssp_node (by linarith) hY hc (hkL j hj)
  have hgoodj : ∀ j ≤ k, tsStep_good E 𝔪 c ρ m g ω j := fun j hj => (hnode j hj).1
  -- the freezing node
  have hs00 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  set u : ℝ := gridTime g k - s₀ / 2000 with hu
  have hP0 : gridTime g 0 ≤ u := by rw [hs00, hu]; linarith
  set r := Nat.findGreatest (fun j => gridTime g j ≤ u) k with hr
  have hru : gridTime g r ≤ u :=
    Nat.findGreatest_spec (P := fun j => gridTime g j ≤ u) (Nat.zero_le k) hP0
  have hrk : r ≤ k := Nat.findGreatest_le k
  have hrlt : r < k := by
    rcases lt_or_eq_of_le hrk with h | h
    · exact h
    · exfalso
      rw [h, hu] at hru
      linarith
  have hr1 : u < gridTime g (r + 1) := by
    by_contra h
    exact Nat.findGreatest_is_greatest (P := fun j => gridTime g j ≤ u) (Nat.lt_succ_self r)
      (by omega) (not_lt.mp h)
  set t := gridTime g k - gridTime g r with ht
  have ht1 : s₀ / 2000 ≤ t := by rw [ht]; linarith
  have ht2 : t ≤ s₀ / 2000 + 1 := by
    have h1 := (typicalImproveSteps_time g r).2.2.2.1
    rw [ht]
    linarith
  have hsr : 3 * s₀ / 8 ≤ gridTime g r := by
    have h1 := (typicalImproveSteps_time g r).2.2.2.1
    linarith
  have hws : ∀ j, r ≤ j → 3 * s₀ / 8 ≤ gridTime g j := fun j hj => hsr.trans (hmono hj)
  -- `ε` along the window
  have hεj : ∀ j ≤ k, 3 * s₀ / 8 ≤ gridTime g j →
      0 ≤ (§D[j]).J 0 / (§D[j]).m ∧ (§D[j]).J 0 / (§D[j]).m ≤ εm := by
    intro j hj hsj
    refine ⟨?_, hε _ _ (hsT j) (hkL j hj).2.2.1⟩
    obtain ⟨-, hm, hβ, -⟩ := hnode j hj
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm.le
    have hmass : 0 ≤ (§D[j]).mass b := mul_nonneg (div_pos hβ hm).le (sq_nonneg _)
    refine mul_nonneg (mul_nonneg hmass ?_) (sq_nonneg _)
    norm_num
  -- `‖Q‖ ≤ 1/2` along the window
  have hQn : ∀ j ≤ k, 3 * s₀ / 8 ≤ gridTime g j →
      ‖analyticQ (§D[j]).G (§D[j]).β‖ ≤ 1 / 2 := by
    intro j hj hsj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ, -⟩ := hnode j hj
    have h1 := (lateSmoothSteps_opNormLe_iff (div_nonneg (Real.exp_pos _).le hc.le)).1
      (hmult (gridTime g j) (hs0 j))
    have h2 : Real.exp (-gridTime g j) / min 1 c ≤ Real.exp (-(3 * s₀ / 8)) / min 1 c :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hc.le
    have h3 := norm_sub_norm_le (analyticQ (§D[j]).G (§D[j]).β)
      (refQ (analyticQ (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β) (gridTime g j))
    linarith
  -- the window comparisons of `Q` and `𝒫^♮`
  have hwinX : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      ‖X §D[k] - refQ (X §D[r]) t‖ ≤
        2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ)) +
        (3 * (2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ))) * t +
          2 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) + t * Dv +
          6 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) * t) * Real.exp (3 * t) := by
    intro X hX
    obtain ⟨K, hK⟩ : ∃ K, k = r + K := ⟨k - r, by omega⟩
    have hXn : ∀ j ≤ k, 3 * s₀ / 8 ≤ gridTime g j → ‖X §D[j]‖ ≤ 1 := by
      rcases hX with rfl | rfl
      · intro j hj hsj
        linarith [hQn j hj hsj]
      · intro j hj _
        exact (hnode j hj).2.2.2.2.2.2.2.2.2.1
    have hRn : ∀ j, 0 ≤ C₁ * ((l : ℝ) ^ 2) ^ A₁ *
        (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
          (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := fun j =>
      mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg (by positivity) _))
        (add_nonneg (by positivity) (Real.rpow_nonneg (hΔt j) _))
    have hR : ∑ i ∈ Finset.range K, C₁ * ((l : ℝ) ^ 2) ^ A₁ *
        (‖gridX g (1 / 𝔪) (r + i + 1) ω - gridX g (1 / 𝔪) (r + i) ω‖ ^ 3 +
          (gridTime g (r + i + 1) - gridTime g (r + i)) ^ (3 / 2 : ℝ)) ≤
        2 * (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ) := by
      have e := Finset.sum_Ico_eq_sum_range (fun j => C₁ * ((l : ℝ) ^ 2) ^ A₁ *
        (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
          (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))) r k
      rw [show k - r = K by omega] at e
      rw [← e, hVl]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
        (fun j _ _ => hRn j)) hrem
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    have hw := lsm_winGen (X := X) (B := B X) (Hc := Hc X) (Dv := Dv) (lam := lam) (x₀ := x₀)
      (R := fun j => C₁ * ((l : ℝ) ^ 2) ^ A₁ *
        (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
          (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)))
      (r := r) (K := K) (by omega) hmesh5
      (fun i hi => hXn (r + i) (by omega) (hws _ (by omega)))
      (fun i hi y => by
        rw [hBd X (r + i) y (by omega) (hws _ (by omega))]
        simp only [tsStep_linProc, hgoodj (r + i) (by omega), ite_true])
      (fun i hi a b => by
        rw [hHd X (r + i) a b (by omega)]
        simp only [tsStep_quadProc, hgoodj (r + i) (by omega), ite_true])
      (fun i hi => hbox (r + i) (by omega))
      (fun i hi a b => hexpX X hX (r + i) (by omega) (hgoodj _ (by omega))
        (hball _ (by omega)) a b) hR
      (fun i hi => by
        have hj := hgoodj (r + i) (by omega)
        obtain ⟨h0e, hεle⟩ := hεj (r + i) (by omega) (hws _ (by omega))
        have h := hcaps X hX (r + i) hj (hεle.trans hεm)
        have hFp : §F[r + i] §P[r + i] = X §D[r + i] := by
          simp only [comparisonNode_fn]
          rw [hfix _ _ (hs0 _) (hsL _) hj.2]
        rw [hFp] at h
        have h' := (lateSmoothSteps_opNormLe_iff (mul_nonneg (mul_nonneg hC₃.le
          (by linarith)) (Real.sqrt_nonneg _))).1 h
        refine h'.trans (le_trans ?_ hDv)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hεle)
          (mul_nonneg hC₃.le (by linarith)))
      (fun j hj => hdil X hX j (by omega))
      (fun a b j hj => hch X hX a b j (by omega))
    rw [← hK, ← ht] at hw
    exact hw
  -- (13.5) from the freezing node
  obtain ⟨-, hmk, hβk, hyk, -, hrevk, -, hyk1, hmassk, -, -, -⟩ := hnode k le_rfl
  obtain ⟨-, hmr, hβr, hyr, hP0r, hrevr, hrowr, hyr1, hmassr, hPr, -, hLr⟩ := hnode r hrk
  have hc₀ : 0 < (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m := by
    change 0 < (m.im ^ 2 * (1 / 𝔪 * Real.exp (-0))) / (1 / (1 / 𝔪 * m.im))
    have : 0 < 𝔪 := by linarith
    positivity
  set c₀ := (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m with hc₀def
  have hy1 : ∀ j ≤ k, ∀ a, 7 / 8 ≤ (§D[j]).y a ∧ (§D[j]).y a ≤ 9 / 8 := by
    intro j hj a
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hnode j hj
    have h1 := abs_le.mp (h a)
    constructor <;> linarith [h1.1, h1.2]
  have hmassb : ∀ x, c₀ * Real.exp (-gridTime g r) / 2 ≤ (§D[r]).mass x ∧
      (§D[r]).mass x ≤ 2 * c₀ * Real.exp (-gridTime g r) := by
    intro x
    obtain ⟨h1, h2⟩ := hy1 r hrk x
    rw [hmassr x]
    have he : 0 < c₀ * Real.exp (-gridTime g r) := mul_pos hc₀ (Real.exp_pos _)
    have hy2a : 1 / 2 ≤ (§D[r]).y x ^ 2 := by nlinarith
    have hy2b : (§D[r]).y x ^ 2 ≤ 2 := by nlinarith
    constructor
    · have := mul_le_mul_of_nonneg_left hy2a he.le
      linarith
    · have := mul_le_mul_of_nonneg_left hy2b he.le
      linarith
  have hsc' := hsc (gridTime g r) hsr (hsT r)
  have hH := hheat (gridTime g r) (§D[r]) hmassb hrevr hP0r hrowr hLr (hs0 r) hsc'.1
    hsc'.2.1 hsc'.2.2.1
  have hL0 : 0 ≤ C * §L[gridTime g r] / l :=
    div_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (mul_pos hc₀ (Real.exp_pos _)).le _))
      (Nat.cast_nonneg _)
  have hL0t : C * §L[gridTime g r] / l ≤ Real.sqrt (Real.exp (-t)) :=
    hsc'.2.2.2.trans (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (by linarith)))
  have hθ : ∀ a, (§D[r]).mass a ≤ 4 * Real.exp t * (§D[k]).mass a := by
    intro a
    obtain ⟨h1, h2⟩ := hy1 r hrk a
    obtain ⟨h3, h4⟩ := hy1 k le_rfl a
    rw [hmassr a, hmassk a]
    have e : Real.exp t * Real.exp (-gridTime g k) = Real.exp (-gridTime g r) := by
      rw [← Real.exp_add, ht]
      ring_nf
    have he : 0 < c₀ * Real.exp (-gridTime g r) := mul_pos hc₀ (Real.exp_pos _)
    have e2 : 4 * Real.exp t * (c₀ * Real.exp (-gridTime g k) * (§D[k]).y a ^ 2) =
        4 * (c₀ * Real.exp (-gridTime g r)) * (§D[k]).y a ^ 2 := by
      rw [← e]
      ring
    rw [e2]
    have hy2a : (§D[r]).y a ^ 2 ≤ 4 * (§D[k]).y a ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hy2a he.le
    linarith
  have hheat' : ∀ j : ℕ, ⌈C'' * Real.log 𝔪⌉₊ < j → ∀ f : Site l → ℝ,
      ∑ x, (§D[r]).mass x * ((lazyP (of (§D[r]).P) ^ j) *ᵥ f) x ^ 2 ≤
        (C * (j : ℝ) ^ (-(1 / 2 : ℝ)) + C * (C * §L[gridTime g r] / l)) ^ 2 *
          (∑ x, (§D[r]).mass x * |f x|) ^ 2 := by
    intro j hj f
    have hj' : C'' * Real.log 𝔪 ≤ j := by
      have h1 := Nat.le_ceil (C'' * Real.log 𝔪)
      have h2 : (⌈C'' * Real.log 𝔪⌉₊ : ℝ) ≤ j := by exact_mod_cast hj.le
      linarith
    have h := hH j hj' f
    have e : C * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + C * §L[gridTime g r] / l) =
        C * (j : ℝ) ^ (-(1 / 2 : ℝ)) + C * (C * §L[gridTime g r] / l) := by ring
    rw [e] at h
    exact h
  obtain ⟨T, R, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    lateSmoothSteps_split (§D[k]) (§D[r]) (t := t) (C := C) (L0 := C * §L[gridTime g r] / l)
      (η := 2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ)) +
        (3 * (2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ))) * t +
          2 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) + t * Dv +
          6 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) * t) * Real.exp (3 * t))
      ⌈C'' * Real.log 𝔪⌉₊ (by linarith) hC hL0 hL0t hmk hβk hyk hrevk hmr hβr hyr hrevr hPr
      (hQn r hrk hsr) hθ hheat' (hwinX (fun d => pNat d) (Or.inr rfl))
      (hwinX (fun d => analyticQ d.G d.β) (Or.inl rfl))
  exact ⟨T, R, e, h1, h2, h3, h4, h5, h6, h7, h8.trans (hfin t ht1 ht2)⟩

set_option maxHeartbeats 1000000 in
/-- (13.5) [cl:smooth] on the transition window at the constant of (13.41) [cl:heat]: the union
bound over the step-ball, cube, chaos and dilation failure events, and the pathwise part off
them. -/
private theorem tssp_main (c C₀ : ℝ) (hc0 : 0 < c) (hC₀ : 0 < C₀) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 7 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame l 𝔪 𝔪 E m c C₀ → TsGapOrig l 𝔪 E m c C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site l) n Ωs | ∃ k : ℕ, k ≤ n ∧
      k < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧
      (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ gridTime g k ∧
      ¬ SmoothSplit (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
          ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)) Ct (𝔟 ^ (-((1e-10 : ℝ) / 4000)))} ≤
      𝔪 ^ (-DS) := by
  obtain ⟨C, C'', hC, -, hheat⟩ := tsSmoothHeat_heat c (3 / 2) hc0 (by norm_num)
  refine ⟨16 * C, by positivity, ?_⟩
  intro CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨C₁, A₁, 𝔪q, hC₁1, hA₁0, hexpQ⟩ := tsSmoothHeat_expand c C₀ CL aρ hc0 hC₀ hCL haρ
  obtain ⟨Cn, An, C₂, C₃, 𝔪n, hCn, hAn, hC₂, hC₃, hcaps⟩ :=
    tsSmoothHeat_nodeCaps c C₀ CL aρ hc0 hC₀ hCL haρ
  obtain ⟨𝔪s, hmeasQ⟩ := tsSmoothHeat_measurable c C₀ CL aρ hc0 hC₀ hCL haρ
  obtain ⟨𝔪b, -, hbranch⟩ := tsNode_branch c C₀ CL aρ hc0 hC₀ hCL haρ
  obtain ⟨𝔪y, -, hscale⟩ := tsSmoothHeat_scale c C₀ hc0 hC₀
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨Agb, 𝔪bp, -, hballp⟩ :=
    typicalImproveSteps_ballProb C₁ (A₁ + 3) DS hC₁1 (by linarith) hDS
  have hcm : 0 < min 1 c := lt_min one_pos hc0
  obtain ⟨Ma, -, hasym⟩ := tssp_asym (Ab := Ab) (CY := C₀) (C := C) (C₂ := C₂) (C₃ := C₃)
    (C'' := C'') (c := c) (CL := CL) (DS := DS) hAb hC₀ hC hC₂ hC₃ hc0 (by linarith) hDS
  refine ⟨max Agb (max (2 * (A₁ + 3) + 6) (max (2 * An + 17 + DS) 5)),
    max (max (max (Real.exp 1) 𝔪q) (max 𝔪n 𝔪s)) (max (max 𝔪b 𝔪bp)
      (max (max 𝔪y Ma) (max (48 * Cn ^ 2) (7 * C₁ + 7)))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟 h𝔪𝔟 l _ hev hl hlC E m hfr hgap n Ωs _ P _ g hT hmesh ρ
  have h𝔪h : Real.exp 1 ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪q : 𝔪q ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪bp : 𝔪bp ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪a : Ma ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪Cn : 48 * Cn ^ 2 ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪7 : 7 * C₁ + 7 ≤ 𝔪 := le_trans (by simp) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl
  have hV8 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl4 2
    rw [← pow_mul] at this
    exact this
  have hV𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hV8
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hV𝔪
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := typicalImproveSteps_card
  have hVCL : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * CL) := typicalImproveSteps_Vle h𝔪0.le hlC
  have hm : FreeRoot l E (1 / 𝔪) m := hfr.2.2.2.1
  obtain ⟨hcY, hYL, -, -⟩ := hscale 𝔪 h𝔪y E m hfr.2.2.2.2.1
  have hY0 : 0 < m.im := by linarith
  -- the scales
  obtain ⟨εm, hεm⟩ : ∃ εm : ℝ, εm = 5 * Real.exp (-(3 * (1e-10 : ℝ) / 32 * Real.log 𝔟)) :=
    ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt (C₂ * (εm ^ (2 / 3 : ℝ) + εm) * Real.log 𝔟) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = σ * Real.sqrt (2 * (2 * CL + DS + 3) * Real.log 𝔪) :=
    ⟨_, rfl⟩
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ, Dv = C₃ * (1 + Real.log 𝔪) * Real.sqrt εm := ⟨_, rfl⟩
  have hV8c : 𝔪 ^ 8 ≤ (Fintype.card (Site l) : ℝ) := by rw [hcard]; exact hV8
  obtain ⟨hx0, hs₀L, hs₀', hε, hεm1, hQ4, hsc, hfin⟩ :=
    hasym 𝔪 𝔟 m.im (Fintype.card (Site l) : ℝ) εm lam Dv h𝔪a h𝔟0 h𝔟 h𝔪𝔟 hcY hYL hV8c hεm
      (by rw [hlam, hσ]) hDv
  set s₀ : ℝ := (1e-10 : ℝ) * Real.log 𝔟 with hs₀
  have hTl : g.time (Fin.last n) ≤ Real.log 𝔪 := by linarith
  have hεm0 : 0 < εm := by rw [hεm]; positivity
  have hσ2 : σ ^ 2 = C₂ * (εm ^ (2 / 3 : ℝ) + εm) * Real.log 𝔟 := by
    rw [hσ]; exact Real.sq_sqrt (by positivity)
  have hσ0 : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.mpr (by positivity)
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  -- node, step and heat results at the objects of the claim
  have hstep := hexpQ 𝔪 h𝔪q l hev hl hlC E m hfr n Ωs g hTl
  have hcap := hcaps 𝔪 h𝔪n l hev hl hlC E m hfr n Ωs g hTl
  have hpred := hmeasQ 𝔪 h𝔪s l hev hl hlC E m hfr n Ωs g hTl
  have hfix : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log 𝔪 →
      tsMargin E 𝔪 c m p ν₀ → (contStep E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ :=
    fun p ν₀ h1 h2 h3 => (hbranch 𝔪 h𝔪b 𝔪 l hev hl hlC E m hfr p ν₀ h1 h2 h3).2.1
  have hmult := fun (s : ℝ) (hs : 0 ≤ s) =>
    tsSmoothHeat_refQ E (1 / 𝔪) c hγ hc0 m hm hY0 (fun ξ => (hfr.2.2.2.2.2 ξ).1) s hs
  have hheat' := hheat C₀ 𝔪 h𝔪h l E m hm hgap
  have hLst := tsNodeStop_isStopIdx (l := l) (Ωs := Ωs) true E 𝔪 𝔟 c ρ m g
  -- the mesh
  have hmono : ∀ a, a ≤ max Agb (max (2 * (A₁ + 3) + 6) (max (2 * An + 17 + DS) 5)) →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-a) := fun a ha =>
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hmesh5 : g.mesh ≤ (Fintype.card (Site l) : ℝ) ^ (-5 : ℝ) := by
    rw [hcard]; exact hmono 5 (by simp)
  have hmesh1 : g.mesh ≤ 1 := hmesh5.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by rw [hcard]; exact hV1) (by norm_num))
  have hΔt : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := fun j =>
    (typicalImproveSteps_time g j).2.2.1
  -- the stopped coefficient processes
  obtain ⟨B, hBdef⟩ : ∃ B : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ → Site l →
      GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ, ∀ X j y ω, B X j y ω =
        if j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω then
          (if 3 * s₀ / 8 ≤ gridTime g j then tsStep_linProc E 𝔪 c ρ m g X j y ω else 0)
        else 0 := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨Hc, hHcdef⟩ : ∃ Hc : (RespData l → Matrix (Site l) (Site l) ℂ) → ℕ → Site l →
      Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ, ∀ X j a b ω, Hc X j a b ω =
        if j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω then
          tsStep_quadProc E 𝔪 c ρ m g X j a b ω else 0 := ⟨_, fun _ _ _ _ _ => rfl⟩
  obtain ⟨Hf, hHfdef⟩ : ∃ Hf : Bool × Bool × Site l × Site l → ℕ → GridSpace (Site l) n Ωs →
      Matrix (Site l) (Site l) ℝ, ∀ i₀ j ω, Hf i₀ j ω =
        (Hc (if i₀.1 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d) j
          i₀.2.2.1 i₀.2.2.2 ω).map (if i₀.2.1 then Complex.re else Complex.im) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hBm : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ j y,
      Measurable[gridPast j] (B X j y) := by
    intro X hX j y
    have e : B X j y = fun ω => if j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω then
        (if 3 * s₀ / 8 ≤ gridTime g j then tsStep_linProc E 𝔪 c ρ m g X j y ω else 0)
        else 0 := funext fun ω => hBdef X j y ω
    rw [e]
    refine typicalImproveSteps_stopMeas hLst.1 j ?_
    by_cases hs : 3 * s₀ / 8 ≤ gridTime g j
    · simp only [hs, ite_true]
      exact (hpred X hX j).1 y
    · simp only [hs, ite_false]
      exact measurable_const
  have hHfm : ∀ i₀ j, Measurable[gridPast j] (Hf i₀ j) := by
    intro i₀ j
    have hX : (if i₀.1 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d) =
        (fun d => analyticQ d.G d.β) ∨
        (if i₀.1 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d) =
        fun d => pNat d := by
      cases i₀.1 <;> simp
    have hpt : Continuous (if i₀.2.1 then Complex.re else Complex.im) := by
      cases i₀.2.1
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have hpt0 : (if i₀.2.1 then Complex.re else Complex.im) 0 = 0 := by cases i₀.2.1 <;> simp
    have e : Hf i₀ j = fun ω => if j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω then
        (tsStep_quadProc E 𝔪 c ρ m g
          (if i₀.1 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d) j
          i₀.2.2.1 i₀.2.2.2 ω).map (if i₀.2.1 then Complex.re else Complex.im) else 0 := by
      funext ω
      rw [hHfdef, hHcdef]
      by_cases hj : j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω
      · simp only [hj, ite_true]
      · simp only [hj, ite_false]
        ext a b
        simp only [Matrix.map_apply, Matrix.zero_apply, hpt0]
    rw [e]
    exact typicalImproveSteps_stopMeas hLst.1 j
      ((continuous_id.matrix_map hpt).measurable.comp ((hpred _ hX j).2 _ _))
  have hHfcap : ∀ i₀ j ω a b, |Hf i₀ j ω a b| ≤ Cn * ((l : ℝ) ^ 2) ^ An := by
    intro i₀ j ω a b
    have hpt1 : ∀ z : ℂ, |(if i₀.2.1 then Complex.re else Complex.im) z| ≤ ‖z‖ := by
      cases i₀.2.1
      · exact Complex.abs_im_le_norm
      · exact Complex.abs_re_le_norm
    have hX : (if i₀.1 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d) =
        (fun d => analyticQ d.G d.β) ∨
        (if i₀.1 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d) =
        fun d => pNat d := by
      cases i₀.1 <;> simp
    rw [hHfdef, Matrix.map_apply, hHcdef]
    by_cases hj : j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω
    · simp only [hj, ite_true]
      exact (hpt1 _).trans ((hcap ω j _ hX).1 i₀.2.2.1 i₀.2.2.2 a b)
    · simp only [hj, ite_false]
      have hpt0 : (if i₀.2.1 then Complex.re else Complex.im) 0 = 0 := by cases i₀.2.1 <;> simp
      rw [Matrix.zero_apply, hpt0, abs_zero]
      positivity
  -- `ε` at the nodes before the stop
  have hεnode : ∀ (ω : GridSpace (Site l) n Ωs) j, j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω →
      3 * s₀ / 8 ≤ gridTime g j →
      0 ≤ (clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
        (clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m ∧
      (clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
        (clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m ≤ εm := by
    intro ω j hj _
    refine ⟨?_, hε _ _ (((typicalImproveSteps_time g j).2.1).trans hT)
      ((hLst.2 ω).1 j hj).2.2.1⟩
    have hm' : 0 < 1 / (1 / 𝔪 * m.im) := by positivity
    have hβ' : 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g j) :=
      mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm'.le
    refine mul_nonneg (mul_nonneg (mul_nonneg (div_pos hβ' hm').le (sq_nonneg _)) ?_)
      (sq_nonneg _)
    norm_num
  -- the brackets of the stopped first-order coefficients
  have hbr : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ (o : Bool)
      (ω : GridSpace (Site l) n Ωs)
      (w : Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖((if o then (B X j y ω)ᴴ else B X j y ω) *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro X hX o ω w
    have hw : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbm : 0 ≤ εm ^ (2 / 3 : ℝ) + εm := by positivity
    have h1 : ∀ j, g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖((if o then (B X j y ω)ᴴ else B X j y ω) *ᵥ w) p‖ ^ 2 ≤
        C₂ * (εm ^ (2 / 3 : ℝ) + εm) * ((gridTime g (j + 1) - gridTime g j) *
          ∑ p, ‖w p‖ ^ 2) := by
      intro j
      by_cases ha : j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧ 3 * s₀ / 8 ≤ gridTime g j
      · have hB : ∀ y, B X j y ω = tsStep_linProc E 𝔪 c ρ m g X j y ω := fun y => by
          simp only [hBdef, ha.1, ha.2, ite_true]
        obtain ⟨-, hb1, hb2, -⟩ := hcap ω j X hX
        obtain ⟨he0, he1⟩ := hεnode ω j ha.1 ha.2
        have hb : ((clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
            (clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
            (clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
            (clData (l := l) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m ≤ εm ^ (2 / 3 : ℝ) + εm :=
          add_le_add (Real.rpow_le_rpow he0 he1 (by norm_num)) he1
        have hc2 : 0 ≤ C₂ * (gridTime g (j + 1) - gridTime g j) := mul_nonneg hC₂.le (hΔt j)
        cases o
        · simp only [Bool.false_eq_true, ite_false, hB]
          refine (hb1 w).trans ?_
          calc _ ≤ C₂ * (gridTime g (j + 1) - gridTime g j) * (εm ^ (2 / 3 : ℝ) + εm) *
                ∑ q, ‖w q‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc2) hw
            _ = _ := by ring
        · simp only [ite_true, hB]
          refine (hb2 w).trans ?_
          calc _ ≤ C₂ * (gridTime g (j + 1) - gridTime g j) * (εm ^ (2 / 3 : ℝ) + εm) *
                ∑ q, ‖w q‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc2) hw
            _ = _ := by ring
      · have h0 : ∀ y, B X j y ω = 0 := fun y => by
          rw [hBdef]
          by_cases h1 : j < tsNodeStop true E 𝔪 𝔟 c ρ m g ω
          · have h2 : ¬ 3 * s₀ / 8 ≤ gridTime g j := fun h2 => ha ⟨h1, h2⟩
            simp only [h1, h2, ite_true, ite_false]
          · simp only [h1, ite_false]
        have hr : 0 ≤ C₂ * (εm ^ (2 / 3 : ℝ) + εm) * ((gridTime g (j + 1) - gridTime g j) *
            ∑ p, ‖w p‖ ^ 2) := by
          have := hΔt j
          positivity
        cases o <;> simpa [h0] using hr
    calc _ ≤ ∑ j ∈ Finset.range n, C₂ * (εm ^ (2 / 3 : ℝ) + εm) *
          ((gridTime g (j + 1) - gridTime g j) * ∑ p, ‖w p‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = C₂ * (εm ^ (2 / 3 : ℝ) + εm) * (∑ j ∈ Finset.range n,
            (gridTime g (j + 1) - gridTime g j)) * ∑ p, ‖w p‖ ^ 2 := by
          have e : ∀ j, C₂ * (εm ^ (2 / 3 : ℝ) + εm) * ((gridTime g (j + 1) - gridTime g j) *
              ∑ p, ‖w p‖ ^ 2) = (C₂ * (εm ^ (2 / 3 : ℝ) + εm) * ∑ p, ‖w p‖ ^ 2) *
                (gridTime g (j + 1) - gridTime g j) := fun j => by ring
          rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum]
          ring
      _ = C₂ * (εm ^ (2 / 3 : ℝ) + εm) * gridTime g n * ∑ p, ‖w p‖ ^ 2 := by
          rw [typicalImproveSteps_timeSum]
      _ ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
          rw [hσ2]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hw
          have h1 := ((typicalImproveSteps_time g n).2.1).trans hT
          nlinarith
  -- the failure events
  have hV1c : (1 : ℝ) ≤ (Fintype.card (Site l) : ℝ) := by rw [hcard]; exact hV1
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 / C₁ * ((l : ℝ) ^ 2) ^ (-(A₁ + 3)) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ,
      x₀ = ∑ i ∈ Finset.range n, r₁ * (Real.sqrt (g.stepVarN (1 / 𝔪) i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨Eb, hEb⟩ : ∃ Eb : Set (GridSpace (Site l) n Ωs), Eb = {ω | ∃ k : Fin n,
      1 / C₁ * ((l : ℝ) ^ 2) ^ (-(A₁ + 3)) ≤
        ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
          (g.time k.succ - g.time k.castSucc)} := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ Ec : Set (GridSpace (Site l) n Ωs), Ec = {ω |
      ((l : ℝ) ^ 2) ^ (-(A₁ + 3) - 1) / C₁ ≤
        ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3} :=
    ⟨_, rfl⟩
  obtain ⟨Eh, hEh⟩ : ∃ Eh : Set (GridSpace (Site l) n Ωs), Eh = {ω | ∃ i₀, ∃ k ≤ n,
      (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
        (drawAt ω j ⬝ᵥ (Hf i₀ j ω *ᵥ drawAt ω j) - Matrix.trace (Hf i₀ j ω))|} := ⟨_, rfl⟩
  obtain ⟨Ed, hEd⟩ : ∃ Ed : (RespData l → Matrix (Site l) (Site l) ℂ) →
      Set (GridSpace (Site l) n Ωs), ∀ X, Ed X = {ω | ∃ k ≤ n, ∃ w : Site l → ℂ,
        ∑ p, ‖w p‖ ^ 2 = 1 ∧ lam ≤ Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
          ((boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B X j y ω) *ᵥ w) p‖ ^ 2)} :=
    ⟨_, fun _ => rfl⟩
  -- the probabilities
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨hPb, hPc⟩ := hballp 𝔪 h𝔪bp l hl4 n Ωs P g (hmono _ (by simp))
  rw [← hEb] at hPb
  rw [← hEc] at hPc
  have hmesh0 : 0 ≤ g.mesh :=
    le_trans (typicalImproveSteps_time g 0).2.2.1 (typicalImproveSteps_time g 0).2.2.2.1
  have hγ2 : (1 / 𝔪) ^ 2 ≤ 1 := pow_le_one₀ hγ.le (by rw [div_le_one h𝔪0]; exact h𝔪1)
  have hSv : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ g.mesh :=
    (stepVar_sum_pow_le g hγ).1.trans (mul_le_of_le_one_left hmesh0 hγ2)
  have hκ : (Fintype.card (Bool × Bool × Site l × Site l) : ℝ) = 4 * ((l : ℝ) ^ 2) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]
    push_cast
    ring
  have hPh : (gridMeasure P).real Eh ≤ 𝔪 ^ (-(DS + 1)) := by
    have h := typicalImproveSteps_chaos P g (γ := 1 / 𝔪) (h := Cn * ((l : ℝ) ^ 2) ^ An)
      (r := (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ)) (by positivity) Hf hHfm hHfcap
    rw [← hEh, hκ, hcard] at h
    exact h.trans (tssp_chaosArith h𝔪1 hV𝔪 h𝔪Cn hDS hSv (hmono _ (by simp)))
  have hPd : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
      (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
      (gridMeasure P).real (Ed X) ≤ 𝔪 ^ (-(DS + 1)) := by
    intro X hX
    have h := grid_dilation (Site l) n Ωs P g (1 / 𝔪) x₀ σ lam (Site l) (B X) hγ hσ0 hlam0
      (hBm X hX) (fun ω w => hbr X hX false ω w) (fun ω w => hbr X hX true ω w)
    rw [← hEd X, hcard] at h
    exact h.trans (tssp_dilArith (by linarith) hVCL hσ0 (by rw [hlam]) (by linarith) hDS)
  -- the origin data
  have hc0 : (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).m = m.im ^ 3 / 𝔪 ^ 2 := by
    simp only [clData, remVar, neg_zero, Real.exp_zero, mul_one]
    field_simp
  have h𝔪4l : 𝔪 ^ 4 ≤ (l : ℝ) := hl4
  have hsc' : ∀ s, 3 * s₀ / 8 ≤ s → s ≤ s₀ → m.im ≤ Real.exp s ∧ §L[s] ≤ l ∧
      §L[s] ≤ 𝔪 ^ (3 / 2 : ℝ) ∧ C * §L[s] / l ≤ Real.sqrt (Real.exp (-(s₀ / 2000 + 1))) := by
    intro s hs1 hs2
    obtain ⟨h1, h2, h3⟩ := hsc s hs1 hs2
    rw [hc0]
    have h32 : 𝔪 ^ (3 / 2 : ℝ) ≤ 𝔪 ^ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (3 / 2 : ℝ) ≤ 4)
      rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have hL0 : 0 ≤ (m.im ^ 3 / 𝔪 ^ 2 * Real.exp (-s)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by positivity) _
    refine ⟨h1, (h2.trans h32).trans h𝔪4l, h2, le_trans ?_ h3⟩
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h𝔪4l
  have hheat'' := fun (r : ℝ) (d : RespData l) h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    (hheat' r d h1 h2 h3 h4 h5 h6 h7 h8 h9).2
  have hQs : min 1 c / 8 + Real.exp (-(3 * s₀ / 8)) / min 1 c ≤ 1 / 2 := by
    have : min 1 c ≤ 1 := min_le_left _ _
    linarith
  have hT7 : g.time (Fin.last n) ≤ 7 * Real.log 𝔪 := by
    have := Real.log_nonneg h𝔪1
    linarith
  have hr₁A : r₁ ≤ 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) := by
    rw [hr₁]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
      (by positivity)
  -- the pathwise inclusion
  have hpath : ∀ ω : GridSpace (Site l) n Ωs, ω ∉ Eb → ω ∉ Ec → ω ∉ Eh →
      ω ∉ Ed (fun d => analyticQ d.G d.β) → ω ∉ Ed (fun d => pNat d) →
      ∀ k, k ≤ n → k < tsNodeStop true E 𝔪 𝔟 c ρ m g ω → s₀ / 2 ≤ gridTime g k →
      SmoothSplit (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)) (16 * C) (𝔟 ^ (-((1e-10 : ℝ) / 4000))) := by
    intro ω hb hc hh hdQ hdP k hk hkL hks
    have hb' : ∀ j < n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < r₁ := by
      intro j hj
      rw [hEb] at hb
      simp only [Set.mem_ofPred_eq, not_exists, not_le] at hb
      have h := hb ⟨j, hj⟩
      rw [← gridTime_succ_sub g ⟨j, hj⟩, ← hr₁] at h
      exact h
    have hbox : ∀ j < n, boxInd x₀ (drawAt ω j) * Real.sqrt (g.stepVarN (1 / 𝔪) j) =
        Real.sqrt (g.stepVarN (1 / 𝔪) j) := by
      intro j hj
      by_cases hv : Real.sqrt (g.stepVarN (1 / 𝔪) j) = 0
      · rw [hv, mul_zero]
      have hv0 : 0 < Real.sqrt (g.stepVarN (1 / 𝔪) j) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
      have h1 := hb' j hj
      have hbx : boxInd x₀ (drawAt ω j) = 1 := by
        suffices hall : ∀ y, |drawAt ω j y| ≤ x₀ by simp only [boxInd, hall, implies_true, ite_true]
        intro y
        have hZ := gridX_succ_sub g (1 / 𝔪) j hj ω
        have hy : |Real.sqrt (g.stepVarN (1 / 𝔪) j) * drawAt ω j y| < r₁ := by
          have := norm_le_pi_norm (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y
          rw [hZ, Real.norm_eq_abs] at this
          rw [hZ] at h1
          linarith [hΔt j]
        rw [abs_mul, abs_of_pos hv0] at hy
        have hy' : |drawAt ω j y| ≤ r₁ * (Real.sqrt (g.stepVarN (1 / 𝔪) j))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hv0]
          linarith
        refine hy'.trans ?_
        rw [hx₀]
        have hr : 0 ≤ r₁ := (mul_nonneg hv0.le (abs_nonneg _)).trans hy.le
        exact Finset.single_le_sum (f := fun i => r₁ * (Real.sqrt (g.stepVarN (1 / 𝔪) i))⁻¹)
          (fun i _ => mul_nonneg hr (inv_nonneg.2 (Real.sqrt_nonneg _))) (Finset.mem_range.2 hj)
      rw [hbx, one_mul]
    have hrem : ∑ j ∈ Finset.range k, C₁ * ((l : ℝ) ^ 2) ^ A₁ *
        (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
          (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) ≤ 2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
      have hcube : ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω -
          gridX g (1 / 𝔪) j ω‖ ^ 3 < ((l : ℝ) ^ 2) ^ (-(A₁ + 3) - 1) / C₁ := by
        rw [hEc] at hc
        simpa only [Set.mem_ofPred_eq, not_le] using hc
      have h := typicalImproveSteps_remSum g (C₁ := C₁) (A₁ := A₁ + 3) (𝔪 := 𝔪)
        (V := (l : ℝ) ^ 2) hC₁1 (by linarith) hV8 hT7 (hmono _ (by simp))
        (fun j => ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖)
        (fun j => norm_nonneg _) hcube hk
      have e1 : ((l : ℝ) ^ 2) ^ A₁ = ((l : ℝ) ^ 2) ^ (-3 : ℝ) * ((l : ℝ) ^ 2) ^ (A₁ + 3) := by
        rw [← Real.rpow_add hV0]; ring_nf
      have e2 : ((l : ℝ) ^ 2) ^ (-3 : ℝ) * (2 * ((l : ℝ) ^ 2)⁻¹) =
          2 * ((l : ℝ) ^ 2) ^ (-4 : ℝ) := by
        rw [← Real.rpow_neg_one, mul_left_comm, ← Real.rpow_add hV0]; norm_num
      calc _ = ((l : ℝ) ^ 2) ^ (-3 : ℝ) * ∑ j ∈ Finset.range k, C₁ * ((l : ℝ) ^ 2) ^ (A₁ + 3) *
            (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
              (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [e1]; ring
        _ ≤ ((l : ℝ) ^ 2) ^ (-3 : ℝ) * (2 * ((l : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := e2
    have hexpX : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
        (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ j < n,
        tsStep_good E 𝔪 c ρ m g ω j →
        ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
          (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) → ∀ a b,
        ‖X (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (j + 1) ω, gridTime g (j + 1))
            ((rootPath E (1 / 𝔪) ρ m g ω (j + 1)).getD 0)) a b -
          X (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) a b -
          ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) *
            genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im ρ X
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j)
              a b -
          (∑ y, (((gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y : ℝ) : ℂ) *
            comparisonStep_lin (comparisonNode_fn E (1 / 𝔪) m.im ρ X
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j)
              y a b) -
          ((g.stepVarN (1 / 𝔪) j / 2 : ℝ) : ℂ) *
            ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ
              (comparisonStep_quad (comparisonNode_fn E (1 / 𝔪) m.im ρ X
                ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j)
                a b *ᵥ fun y => (drawAt ω j y : ℂ)) -
              (comparisonStep_quad (comparisonNode_fn E (1 / 𝔪) m.im ρ X
                ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)) (gridX g (1 / 𝔪) j ω, gridTime g j)
                a b).trace)‖ ≤
          C₁ * ((l : ℝ) ^ 2) ^ A₁ * (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
            (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
      intro X hX j hj hg hball a b
      exact (hstep ω j hj hg hball).2 X hX a b
    have hdilG : ∀ X : RespData l → Matrix (Site l) (Site l) ℂ, ω ∉ Ed X → ∀ j ≤ n,
        ‖∑ i ∈ Finset.range j,
          ((boxInd x₀ (drawAt ω i) * Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B X i y ω‖ ≤ lam := by
      intro X hX j hj
      rw [← lateSmoothSteps_opNormLe_iff hlam0]
      refine tssp_op_of_unit fun w hw => ?_
      by_contra hlt
      exact hX (by rw [hEd]; exact ⟨j, hj, w, hw, (not_le.mp hlt).le⟩)
    have hchG : ∀ (b0 : Bool) (a b : Site l), ∀ j ≤ n,
        ‖∑ i ∈ Finset.range j, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ
            (Hc (if b0 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d)
              i a b ω *ᵥ fun y => (drawAt ω i y : ℂ)) -
            (Hc (if b0 then (fun d : RespData l => analyticQ d.G d.β) else fun d => pNat d)
              i a b ω).trace)‖ ≤ (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ) := by
      intro b0 a b j hj
      have hlt : ∀ i₀, |∑ i ∈ Finset.range j, g.stepVarN (1 / 𝔪) i *
          (drawAt ω i ⬝ᵥ (Hf i₀ i ω *ᵥ drawAt ω i) - Matrix.trace (Hf i₀ i ω))| <
          (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ) := by
        intro i₀
        by_contra hge
        exact hh (by rw [hEh]; exact ⟨i₀, j, hj, not_lt.mp hge⟩)
      have hre := hlt (b0, true, a, b)
      have him := hlt (b0, false, a, b)
      set H := fun i => Hc (if b0 then (fun d : RespData l => analyticQ d.G d.β)
        else fun d => pNat d) i a b ω with hH
      have eH : ∀ (b1 : Bool) i, Hf (b0, b1, a, b) i ω =
          (H i).map (if b1 = true then Complex.re else Complex.im) := fun b1 i => by
        rw [hHfdef]
      simp only [eH, ite_true, Bool.false_eq_true, ite_false] at hre him
      set z := ∑ i ∈ Finset.range j, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ (H i *ᵥ fun y => (drawAt ω i y : ℂ)) -
            (H i).trace) with hz
      have ezr : z.re = (1 / 2) * ∑ i ∈ Finset.range j, g.stepVarN (1 / 𝔪) i *
          (drawAt ω i ⬝ᵥ ((H i).map Complex.re *ᵥ drawAt ω i) -
            Matrix.trace ((H i).map Complex.re)) := by
        rw [hz, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_ofReal_mul, tssp_re_quad]
        ring
      have ezi : z.im = (1 / 2) * ∑ i ∈ Finset.range j, g.stepVarN (1 / 𝔪) i *
          (drawAt ω i ⬝ᵥ ((H i).map Complex.im *ᵥ drawAt ω i) -
            Matrix.trace ((H i).map Complex.im)) := by
        rw [hz, Complex.im_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.im_ofReal_mul, tssp_im_quad]
        ring
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [ezr, ezi, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hkL' : ∀ j ≤ k, TsNode true E 𝔪 𝔟 c ρ m g ω j := fun j hj =>
      (hLst.2 ω).1 j (lt_of_le_of_lt hj hkL)
    refine tssp_path (C₁ := C₁) (A₁ := A₁) (C₃ := C₃) (C := C) (C'' := C'') (lam := lam)
      (Dv := Dv) (εm := εm) (s₀ := s₀) (x₀ := x₀) (𝔟 := 𝔟) (B := B) (Hc := Hc)
      (c := c) h𝔪1 hY0 hC hC₃ hcm hk hkL' hks hs₀' hmesh1 hmesh5 hT hTl hfix ?_
      hbox hrem hC₁0.le hexpX ?_ ?_ ?_ ?_ ?_ hε hεm1 hDv.symm.le hmult hQs hheat'' hsc'
      hfin
    · exact fun j hj => (hb' j hj).trans_le hr₁A
    · exact fun X hX j hg hε1 => (hcap ω j X hX).2.2.2 hg hε1
    · intro X j y hj hs
      simp only [hBdef, lt_trans hj hkL, hs, ite_true]
    · intro X j a b hj
      simp only [hHcdef, lt_trans hj hkL, ite_true]
    · intro X hX j hj
      rcases hX with rfl | rfl
      · exact hdilG _ hdQ j hj
      · exact hdilG _ hdP j hj
    · intro X hX a b j hj
      rcases hX with rfl | rfl
      · exact hchG true a b j hj
      · exact hchG false a b j hj
  -- the union bound
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ k : ℕ, k ≤ n ∧
      k < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧ s₀ / 2 ≤ gridTime g k ∧
      ¬ SmoothSplit (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
          ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)) (16 * C)
          (𝔟 ^ (-((1e-10 : ℝ) / 4000)))} ⊆
      Eb ∪ Ec ∪ Eh ∪ Ed (fun d => analyticQ d.G d.β) ∪ Ed (fun d => pNat d) := by
    intro ω hω
    obtain ⟨k, hk, hkL, hks, hns⟩ := hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨hb, hc⟩, hh⟩, hdQ⟩, hdP⟩ := hn
    exact hns (hpath ω hb hc hh hdQ hdP k hk hkL hks)
  have hU : ∀ s t : Set (GridSpace (Site l) n Ωs), (gridMeasure P).real (s ∪ t) ≤
      (gridMeasure P).real s + (gridMeasure P).real t := fun s t => measureReal_union_le s t
  refine (measureReal_mono hsub).trans ?_
  have h1 := (hU _ _).trans (add_le_add ((hU _ _).trans (add_le_add ((hU _ _).trans
    (add_le_add ((hU _ _).trans (add_le_add hPb hPc)) hPh)) (hPd _ (Or.inl rfl))))
    (hPd _ (Or.inr rfl)))
  have h5 := tssp_five (DS := DS) (by linarith : (5 : ℝ) ≤ 𝔪)
  linarith

end Window

/-- The split (13.5) [cl:smooth] is monotone in the constant of its first part. -/
private theorem tssp_mono {d : RespData l} {Ct Ca t : ℝ} (h : Ct ≤ Ca) (hs : SmoothSplit d Ct t) :
    SmoothSplit d Ca t := by
  obtain ⟨T, R, e, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  exact ⟨T, R, e, h1, h2, h3, h4, fun f a => (h5 f a).trans
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)), h6, h7⟩

/-- (13.5) [cl:smooth] on `[s₀/2, s₀]` at `γ = 1/𝔪`: outside probability `𝔪^{−D_*}`, before the
stop of §19.2, the split holds with `‖𝒯‖ ≤ C_a` at every node in `[s₀/2, s₀]`, for every
`C_a ≥ C_t`. -/
theorem tsSmoothSplit_prob (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Ct ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧
      ¬ ∀ k : ℕ, k ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k →
        SmoothSplit (tsDk E 𝔪 ρ m g ω k) Ca (𝔟 ^ (-((1e-10 : ℝ) / 4000)))} ≤
      𝔪 ^ (-DS) := by
  obtain ⟨Ct, hCt, h⟩ := tssp_main c C hc hC
  refine ⟨Ct, hCt, fun CL DS Ab aρ hCL hDS hAb haρ => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h CL DS Ab aρ hCL hDS hAb haρ
  refine ⟨Ag, max 𝔪₀ 1, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟 h𝔪𝔟 L _ hev hL hLC E hE m hm hfree n Ωs _ P _ g hT hmesh ρ Ca hCa
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  obtain ⟨hroot, haux, -⟩ := hfree.2 𝔪 h13 le_rfl m hm
  have hE4 : |E| ≤ 4 := by linarith [hE.2, hκ.1]
  have hmain := h 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟0 h𝔟 h𝔪𝔟 L hev hL hLC E m
    ⟨h13, le_rfl, hE4, hm, hroot, haux⟩ hfree.1 n Ωs P g hT.le hmesh
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  refine (measureReal_mono ?_).trans hmain
  rintro ω ⟨hn, hω⟩
  push Not at hω
  obtain ⟨k, hk, hks, hns⟩ := hω
  exact ⟨k, hk, lt_of_le_of_lt hk hn, hks, fun hs => hns (tssp_mono hCa hs)⟩

end Anderson2D.PathWarm
