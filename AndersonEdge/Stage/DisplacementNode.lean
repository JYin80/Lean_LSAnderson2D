module

public import AndersonEdge.Stage.DisplacementFree
public import Anderson2D.Stage.Displacement
public import AndersonEdge.Stage.StartOrdinary

/-!
# The displacement claim at a node (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-! ### Norms and powers of a reversible kernel -/

private theorem displacementNode_two (c : Site l → ℝ) (g : Site l → ℝ) :
    fieldNorm 2 c g = Real.sqrt (∑ z, c z * g z ^ 2) := by
  unfold fieldNorm
  rw [Real.sqrt_eq_rpow]
  norm_num [sq_abs]

private theorem displacementNode_one (c : Site l → ℝ) (g : Site l → ℝ) :
    fieldNorm 1 c g = ∑ z, c z * |g z| := by
  unfold fieldNorm
  simp

/-- The powers of a reversible Markov kernel are nonnegative, Markov and reversible. -/
private theorem displacementNode_pow (d : RespData l) (hP : ∀ x z, 0 ≤ d.P x z)
    (hrow : ∀ x, ∑ z, d.P x z = 1) (hrev : ∀ x z, d.mass x * d.P x z = d.mass z * d.P z x)
    (i : ℕ) : (∀ a b, 0 ≤ (pKer d ^ i) a b) ∧ (∀ a, ∑ b, (pKer d ^ i) a b = 1) ∧
      ∀ a b, d.mass a * (pKer d ^ i) a b = d.mass b * (pKer d ^ i) b a := by
  induction i with
  | zero =>
    refine ⟨fun a b => ?_, fun a => ?_, fun a b => ?_⟩
    · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
    · rw [pow_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases h : a = b
      · rw [h]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp
  | succ i ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun a b => ?_, fun a => ?_, fun a b => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (i1 a c) (hP c b)
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have : ∀ c, ∑ b, pKer d c b = 1 := hrow
      simp_rw [this, mul_one]
      exact i2 a
    · rw [pow_succ, Matrix.mul_apply, ← pow_succ, pow_succ', Matrix.mul_apply, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 := i3 a c
      have h2 : d.mass c * pKer d c b = d.mass b * pKer d b c := hrev c b
      calc _ = d.mass a * (pKer d ^ i) a c * pKer d c b := by ring
        _ = (pKer d ^ i) c a * (d.mass c * pKer d c b) := by rw [h1]; ring
        _ = _ := by rw [h2]; ring

/-! ### The fixed power -/

/-- The start of the iteration of §18.2 [inw:12.2] at `√J₀`: for a reversible Markov kernel `𝒫`
with `‖𝒫f‖₂ ≤ C_P‖f‖₁ + ε‖f‖₂` in `L(c)` and `ε ≤ 1/2`, a power `q ≥ 1` with
`ε^{q−1}√J₀ ≤ 1` maps `L²(c)` to `L^∞` with norm at most `2C_P + 1`. The power does not depend on
the smallest mass. -/
theorem displacementNode_power (d : RespData l) (hmass : ∀ x, 0 < d.mass x)
    (hP : ∀ x z, 0 ≤ d.P x z) (hrow : ∀ x, ∑ z, d.P x z = 1)
    (hrev : ∀ x z, d.mass x * d.P x z = d.mass z * d.P z x) {CP ε : ℝ} {q : ℕ} (hCP : 0 ≤ CP)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hq : 1 ≤ q)
    (hsm : ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      CP * fieldNorm 1 d.mass f + ε * fieldNorm 2 d.mass f)
    (hJ : ε ^ (q - 1) * Real.sqrt (d.J 0) ≤ 1) (f : Site l → ℝ) (x : Site l) :
    |((pKer d ^ q) *ᵥ f) x| ≤ (2 * CP + 1) * fieldNorm 2 d.mass f := by
  have n2 := displacementNode_two d.mass
  have n1 := displacementNode_one d.mass
  have pw := displacementNode_pow d hP hrow hrev
  -- the densities of the powers at `x`
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Site l → ℝ, ∀ i z, w i z = (pKer d ^ i) z x / d.mass x :=
    ⟨_, fun _ _ => rfl⟩
  have w1 : ∀ i, fieldNorm 1 d.mass (w i) = 1 := fun i => by
    rw [n1, ← (pw i).2.1 x]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hw, abs_of_nonneg (div_nonneg ((pw i).1 z x) (hmass x).le), mul_div_assoc',
      ← (pw i).2.2 x z, mul_div_cancel_left₀ _ (hmass x).ne']
  have ws : ∀ i, w (i + 1) = pKer d *ᵥ w i := fun i => by
    ext z
    rw [hw, pow_succ', Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by rw [hw, mul_div_assoc]
  have hbase : fieldNorm 2 d.mass (w 1) ≤ Real.sqrt (d.J 0) := by
    rw [n2]
    refine Real.sqrt_le_sqrt ?_
    refine le_trans (le_of_eq ?_) (le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) *
      d.D a b ^ 2) (Set.finite_range _).bddAbove x)
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : w 1 z = d.D x z := by
      rw [hw, pow_one, div_eq_iff (hmass x).ne']
      have h2 := hrev z x
      simp only [RespData.P] at h2
      have h3 : d.D z x = d.D x z := by
        have := mul_ne_zero (hmass z).ne' (hmass x).ne'
        apply mul_left_cancel₀ this
        linarith
      simp only [pKer, of_apply, RespData.P]
      rw [h3]; ring
    rw [e]
    simp
  have hrec : ∀ i, fieldNorm 2 d.mass (w (i + 1)) ≤ 2 * CP + ε ^ i * Real.sqrt (d.J 0) := by
    intro i
    induction i with
    | zero => simpa using hbase.trans (by linarith [Real.sqrt_nonneg (d.J 0)])
    | succ i ih =>
      rw [ws (i + 1)]
      refine (hsm _).trans ?_
      rw [w1, pow_succ]
      have := mul_le_mul_of_nonneg_left ih hε0
      nlinarith
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hfin : fieldNorm 2 d.mass (w (r + 1)) ≤ 2 * CP + 1 := (hrec r).trans (by
    have : ε ^ r * Real.sqrt (d.J 0) ≤ 1 := hJ
    linarith)
  have hsum : ((pKer d ^ (r + 1)) *ᵥ f) x = ∑ z, d.mass z * w (r + 1) z * f z := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hw, mul_div_assoc', ← (pw (r + 1)).2.2 x z, mul_div_cancel_left₀ _ (hmass x).ne']
  rw [hsum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfin (by rw [n2]; exact Real.sqrt_nonneg _))
  rw [n2, n2, ← Real.sqrt_mul (Finset.sum_nonneg fun z _ => mul_nonneg (hmass z).le (sq_nonneg _))]
  refine Real.abs_le_sqrt ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => Real.sqrt (d.mass z) * w (r + 1) z) (fun z => Real.sqrt (d.mass z) * f z)
  have hs : ∀ z, Real.sqrt (d.mass z) ^ 2 = d.mass z := fun z => Real.sq_sqrt (hmass z).le
  simp only [mul_pow, hs] at hcs
  refine le_trans (le_of_eq ?_) hcs
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hs z]; simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring

/-- The conditions of `displacementNode_power` in the frame of §18.2 [inw:12.2]: with
`ε = 𝔟^{−d/10000}` and `q = ⌈3.2·10¹⁵A_b⌉`, the line `J₀ ≤ K𝔟^{−d/12}` of the ordinary bounds with
`K = 𝔪/Y` gives `ε ≤ 1/2` and `ε^{q−1}√J₀ ≤ 1` for all large `𝔪`; `q` depends on `A_b` only. -/
theorem displacementNode_powerFrame (c₀ Ab : ℝ) (hc₀ : 0 < c₀) (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → ∀ Y J₀ : ℝ, c₀ ≤ Y →
      J₀ ≤ 𝔪 / Y * 𝔟 ^ (-(dExp / 12)) →
      𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2 ∧
        (𝔟 ^ (-(dExp / 10000))) ^ (⌈(3.2e15 : ℝ) * Ab⌉₊ - 1) * Real.sqrt J₀ ≤ 1 := by
  obtain ⟨u₁, h1⟩ := wa_power_frame Ab hAb
  refine ⟨max u₁ (max 2 (1 / c₀)), fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 Y J₀ hY hJ => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪1, h𝔪2, h𝔪c⟩ := h𝔪
  refine ⟨(h1 𝔪 𝔟 h𝔪1 h𝔟 h𝔟2 h𝔪𝔟).1, ?_⟩
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hAb0 : 0 < Ab := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    exact absurd (h𝔪𝔟.trans (Real.rpow_le_one h𝔟.le (not_le.1 h).le hAb0.le)) (by linarith)
  have ha : 0 < dExp / 10000 := by norm_num [dExp]
  obtain ⟨q, hqd⟩ : ∃ q : ℕ, q = ⌈(3.2e15 : ℝ) * Ab⌉₊ := ⟨_, rfl⟩
  have hq : (3.2e15 : ℝ) * Ab ≤ (q : ℝ) := hqd ▸ Nat.le_ceil _
  have hq1 : 1 ≤ q := hqd ▸ Nat.ceil_pos.2 (by positivity)
  rw [← hqd]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 𝔟 ^ (-(dExp / 10000)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ Real.rpow_pos_of_pos h𝔟 _
  -- the power beats `𝔪^{32}`
  have e1 : ε ^ q ≤ (𝔪 ^ 32)⁻¹ := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    calc 𝔟 ^ (-(dExp / 10000) * (q : ℝ)) ≤ 𝔟 ^ (Ab * (-(32 : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le h𝔟1 ?_
          have : (dExp / 10000) * ((3.2e15 : ℝ) * Ab) = 32 * Ab := by norm_num [dExp]; ring
          nlinarith [mul_le_mul_of_nonneg_left hq ha.le]
      _ = (𝔟 ^ Ab) ^ (-(32 : ℝ)) := by rw [Real.rpow_mul h𝔟.le]
      _ ≤ 𝔪 ^ (-(32 : ℝ)) := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by norm_num)
      _ = _ := by
        rw [Real.rpow_neg h𝔪0.le, show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e2 : ε⁻¹ ≤ 2 * 𝔪 := by
    rw [hε, Real.rpow_neg h𝔟.le, inv_inv]
    calc 𝔟 ^ (dExp / 10000) ≤ 𝔟 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num [dExp])
      _ ≤ 2 * 𝔪 := by rwa [Real.rpow_one]
  have e3 : ε ^ (q - 1) ≤ (𝔪 ^ 32)⁻¹ * (2 * 𝔪) := by
    have : ε ^ (q - 1) = ε ^ q * ε⁻¹ := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_assoc, mul_inv_cancel₀ hε0.ne', mul_one]
    rw [this]
    exact mul_le_mul e1 e2 (inv_nonneg.2 hε0.le) (by positivity)
  have e4 : Real.sqrt J₀ ≤ 𝔪 := by
    refine Real.sqrt_le_iff.2 ⟨h𝔪0.le, hJ.trans ?_⟩
    have hY0 : 0 < Y := hc₀.trans_le hY
    have b1 : 1 / Y ≤ 𝔪 := (one_div_le_one_div_of_le hc₀ hY).trans h𝔪c
    have b2 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h𝔟1 (by norm_num [dExp])
    calc 𝔪 / Y * 𝔟 ^ (-(dExp / 12)) ≤ 𝔪 / Y * 1 :=
          mul_le_mul_of_nonneg_left b2 (div_nonneg h𝔪0.le hY0.le)
      _ = 𝔪 * (1 / Y) := by ring
      _ ≤ 𝔪 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left b1 h𝔪0.le
  rw [← hε]
  calc ε ^ (q - 1) * Real.sqrt J₀ ≤ (𝔪 ^ 32)⁻¹ * (2 * 𝔪) * 𝔪 :=
        mul_le_mul e3 e4 (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * (𝔪 ^ 30)⁻¹ := by field_simp
    _ ≤ 2 * 2⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) (by norm_num)
        exact h𝔪2.trans (le_self_pow₀ (by linarith) (by norm_num))
    _ = 1 := by norm_num

/-! ### The claim at a node -/

/-- `𝔪^{1/A_b} ≤ 𝔟` from `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem displacementNode_base {𝔪 𝔟 Ab : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (hAb : 1 ≤ Ab)
    (h : 𝔪 ≤ 𝔟 ^ Ab) : 𝔪 ^ Ab⁻¹ ≤ 𝔟 := by
  have hA : 0 < Ab := by linarith
  calc 𝔪 ^ Ab⁻¹ ≤ (𝔟 ^ Ab) ^ Ab⁻¹ := Real.rpow_le_rpow h𝔪.le h (by positivity)
    _ = 𝔟 := by rw [← Real.rpow_mul h𝔟.le, mul_inv_cancel₀ hA.ne', Real.rpow_one]

/-- The claim of §18.2 [inw:12.2] at a state with the ordinary bounds: there are `n₀` and `K₀`,
fixed before the side and the variance, such that `V₁ ≤ K₀` implies `V_{n₀} ≤ n₀²K₀/32`. The
inputs are a fixed power of `𝒫`, the comparison with `𝒫̄_s` and the bounded cutoff energy. -/
theorem displacement_node (c₀ C₀ cf Cf CP Ab : ℝ) (hc₀ : 0 < c₀) (hcf : 0 < cf) (hCf : 0 < Cf)
    (hCP : 0 < CP) (hAb : 1 ≤ Ab) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ K₀ η₁ 𝔪₀ : ℝ, 1 ≤ K₀ ∧ 0 < η₁ ∧ ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < γ →
      γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), FreeRoot l E γ m → c₀ ≤ m.im →
      m.im ≤ C₀ * (2 + Real.log 𝔪) → FrameSymbol l 𝔪 γ E m cf Cf →
    ∀ (s Λ A B C Δ : ℝ) (d : RespData l), RootState d → d.m = 𝔪 / m.im →
      d.β = m.im ^ 2 * remVar γ s → dExp * Real.log 𝔟 ≤ s → 0 ≤ Δ → Δ ≤ η₁ →
      let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
      Ordinary d d₀ (d₀.β / d₀.m) s m 𝔟 Λ A B CP C Δ →
    ∀ R : ℝ, 1 ≤ R → (∀ x, displacementDrift_V R 1 d x ≤ K₀) →
      ∀ x, displacementDrift_V R n₀ d x ≤ 1 / 32 * ((n₀ : ℝ) ^ 2 * K₀) := by
  obtain ⟨Ct, hCt, hfree⟩ := displacementFree_freeTail cf Cf hcf hCf
  obtain ⟨Ke, hKe, hen⟩ := displacementFree_cutoffEnergy cf Cf hcf hCf
  obtain ⟨n₀, hn₀, K₀, η₀, hK₀, hη₀, hcl⟩ := displacementClaim_claim CP Ab Ke Ct hCP hAb hKe hCt
  obtain ⟨𝔪₃, hpf⟩ := displacementNode_powerFrame c₀ Ab hc₀ hAb
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 2 ≤ (𝔪 ^ Ab⁻¹) ^ dExp ∧
      C₀ * (2 + Real.log 𝔪) ≤ (𝔪 ^ Ab⁻¹) ^ dExp ∧ 4 ≤ 𝔪 := by
    have hd : 0 < Ab⁻¹ * dExp := mul_pos (by positivity) (by norm_num [dExp])
    have h1 : Tendsto (fun 𝔪 : ℝ => 𝔪 ^ (Ab⁻¹ * dExp)) atTop atTop := tendsto_rpow_atTop hd
    have h2 : (fun 𝔪 : ℝ => C₀ * (2 + Real.log 𝔪)) =o[atTop] fun 𝔪 => 𝔪 ^ (Ab⁻¹ * dExp) := by
      refine Asymptotics.IsLittleO.const_mul_left (Asymptotics.IsLittleO.add ?_ ?_) _
      · exact Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp h1))
      · exact isLittleO_log_rpow_atTop hd
    filter_upwards [h1.eventually_ge_atTop 2, h2.bound one_pos, eventually_ge_atTop 4]
      with 𝔪 a1 a2 a4
    have h0 : 0 ≤ 𝔪 := by linarith
    rw [← Real.rpow_mul h0]
    refine ⟨a1, ?_, a4⟩
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0 _)] at a2
    exact (le_abs_self _).trans a2
  obtain ⟨𝔪₄, h𝔪₄⟩ := eventually_atTop.1 hev
  refine ⟨n₀, hn₀, K₀, min η₀ (1 / 2), max 𝔪₃ 𝔪₄, hK₀, lt_min hη₀ (by norm_num), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 hγ _ h𝔟 h𝔟2 h𝔪𝔟 l _ E m hm hcY hYC hsym s Λ A B C Δ d hd hdm hdβ hs₀ hΔ0 hΔ d₀
    hord R hR hV
  obtain ⟨g1, g2, g4⟩ := h𝔪₄ 𝔪 ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hcY
  have hb := displacementNode_base h𝔪0 h𝔟 hAb h𝔪𝔟
  have h𝔟d : (𝔪 ^ Ab⁻¹) ^ dExp ≤ Real.exp s := by
    calc (𝔪 ^ Ab⁻¹) ^ dExp ≤ 𝔟 ^ dExp :=
          Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hb (by norm_num [dExp])
      _ = Real.exp (dExp * Real.log 𝔟) := by rw [Real.rpow_def_of_pos h𝔟, mul_comm]
      _ ≤ _ := Real.exp_le_exp.2 hs₀
  have hΔ1 : Δ ≤ 1 / 2 := hΔ.trans (min_le_right _ _)
  have hΔ2 : Δ ≤ η₀ := hΔ.trans (min_le_left _ _)
  obtain ⟨o1, o2, o3, -, -, o6, o7, -, -, -, -, o12⟩ := hord
  obtain ⟨hP, hrow, hrev, -, hmass, -, -⟩ := field_markov d hd
  have hy := rowNode_y hY0 o1
  have hcs : d₀.β / d₀.m * Real.exp (-s) = d.h := by
    rw [RespData.h, hdm, hdβ]
    simp only [d₀, clData, remVar, neg_zero, Real.exp_zero]
    field_simp
  have hh : 0 < d.h := div_pos hd.1 hd.2.1
  have hN : displacementFree_Node l 𝔪 γ E m s Δ d := by
    refine ⟨hmass, hP, hrow, hrev, hcs.symm, fun x => ?_, o2, o3⟩
    have h1 := abs_le.1 (hy x)
    rw [hcs, RespData.mass, mul_comm d.h]
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh.le⟩
  have hYs : m.im ≤ Real.exp s := (hYC.trans g2).trans h𝔟d
  have h2s : 2 ≤ Real.exp s := g1.trans h𝔟d
  have hV1 : ∀ x, ∑ z, d.P x z * rDist d R x z ^ (400 : ℕ) ≤ K₀ := fun x => by
    have := hV x
    rwa [displacementDrift_V, pow_one] at this
  refine hcl l d R hh hR hmass hP hrow hrev (fun f x => ?_) (fun U hU f => ?_)
    (fun o b hb' => ?_) hV1
  · -- the fixed power of `𝒫`
    have hJ : d.J 0 ≤ 𝔪 / m.im * 𝔟 ^ (-(dExp / 12)) := by
      rw [← hdm]
      exact o6.trans o7
    obtain ⟨p1, p2⟩ := hpf 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 m.im (d.J 0) hcY hJ
    exact displacementNode_power d hmass hP hrow hrev hCP.le (Real.rpow_nonneg h𝔟.le _) p1
      (Nat.ceil_pos.2 (by positivity)) o12 p2 f x
  · -- the comparison with `𝒫̄_s`
    refine (hfree 𝔪 γ g4 hγ l E m hm hsym s Δ d hYs h2s hΔ0 hΔ1 hN U hU f).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCt.le) ?_
    exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hmass x).le (Real.rpow_nonneg (abs_nonneg _) _)) _
  · -- the cutoff energy
    exact hen 𝔪 γ g4 hγ l E m hm hsym s Δ d hYs h2s hΔ0 hΔ1 hN _
      (div_le_div_of_nonneg_right hR (Real.sqrt_nonneg _)) o b hb'

end

end AndersonEdge
