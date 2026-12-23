module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The rows of the cover count in Lemma 14

The variance `σ²` of a block increment, the count of types, extra sites and net points of one
component, the per-direction ratio, and the bound of the count times the ratio to the power
`⌈d₁k⌉` by `exp(−(d₁τ/12)Tk)`.
-/

@[expose] public section

noncomputable section

namespace Anderson2D.Return

/-- `σ² = K⁻¹ (e^{−τT} − e^{−T})`. -/
def jointVar (K τ T : ℝ) : ℝ := K⁻¹ * (Real.exp (-(τ * T)) - Real.exp (-T))

/-- Count of types, extra sites and net points for one component. -/
def jointCount (Z T τ : ℝ) (r : ℕ) : ℝ :=
  19 * Z ^ (1 / 10 : ℝ) * Real.exp (6 * T) * (3 * Z ^ 4 * Real.exp (τ * T)) ^ (2 * (r + 1))

/-- Per-direction ratio `t = e^{−3τT/4} / (s σ)`, `s = e^{−5εT/4} / (4√2)`. -/
def jointRatio (K τ ε T : ℝ) : ℝ :=
  Real.exp (-(3 * τ * T / 4)) /
    (Real.exp (-(5 * ε * T / 4)) / (4 * Real.sqrt 2) * Real.sqrt (jointVar K τ T))

/-- `3 ≤ e²`. -/
private theorem jointRows_three_le : (3 : ℝ) ≤ Real.exp 2 := by
  have := Real.add_one_le_exp (2 : ℝ)
  linarith

/-- `8 ≤ e^{5/2}`. -/
private theorem jointRows_eight_le : (8 : ℝ) ≤ Real.exp (5 / 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 4 by norm_num)
  have h2 : Real.exp (5 / 2) = Real.exp (5 / 4) ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h2]
  nlinarith

/-- `19 ≤ e⁴`. -/
private theorem jointRows_nineteen_le : (19 : ℝ) ≤ Real.exp 4 := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 : Real.exp 4 = Real.exp 2 ^ 2 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h2]
  nlinarith

/-- For `τ ≤ 1/2` and `T ≥ 60`, `e^{−τT} − e^{−T} ≥ e^{−τT} / 2`. -/
private theorem jointRows_var_lower {τ T : ℝ} (hτ' : τ ≤ 1 / 2) (hT : 60 ≤ T) :
    Real.exp (-(τ * T)) / 2 ≤ Real.exp (-(τ * T)) - Real.exp (-T) := by
  have h30 : Real.exp (-30) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 30) (by norm_num)]
    have := Real.add_one_le_exp (30 : ℝ)
    norm_num
    linarith
  have h1 : Real.exp (-T) = Real.exp (-(τ * T)) * Real.exp (-(T - τ * T)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(T - τ * T)) ≤ Real.exp (-30) := by
    rw [Real.exp_le_exp]
    nlinarith
  have h3 : 0 < Real.exp (-(τ * T)) := Real.exp_pos _
  rw [h1]
  nlinarith [Real.exp_pos (-(T - τ * T))]

/-- The ratio is positive and at most `e^{5/2} · e^{−τT/4 + 5εT/4 + a/20}` when
`K ≤ e^{a/10}`. -/
private theorem jointRows_ratio_le {K τ ε T a : ℝ} (hτ' : τ ≤ 1 / 2) (hT : 60 ≤ T)
    (hK : 1 ≤ K) (hKa : K ≤ Real.exp (a / 10)) :
    0 < jointRatio K τ ε T ∧
      jointRatio K τ ε T ≤
        Real.exp (5 / 2) * Real.exp (-(τ * T) / 4 + 5 * (ε * T) / 4 + a / 20) := by
  have hKpos : 0 < K := by linarith
  have hD := jointRows_var_lower hτ' hT
  have hexp0 : 0 < Real.exp (-(τ * T)) := Real.exp_pos _
  have hDpos : 0 < Real.exp (-(τ * T)) - Real.exp (-T) := lt_of_lt_of_le (by positivity) hD
  have hKinv : Real.exp (-(a / 10)) ≤ K⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hKpos hKa
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hVpos : 0 < jointVar K τ T := mul_pos (inv_pos.2 hKpos) hDpos
  set c : ℝ := -(τ * T) / 2 + -(a / 20) with hc
  set y : ℝ := Real.exp c / Real.sqrt 2 with hy
  have hypos : 0 < y := by positivity
  have hy2 : y ^ 2 ≤ jointVar K τ T := by
    have h1 : y ^ 2 = Real.exp (-(τ * T)) * Real.exp (-(a / 10)) / 2 := by
      rw [hy, div_pow, ← Real.exp_natCast_mul, Real.sq_sqrt (by norm_num), ← Real.exp_add]
      congr 2; push_cast; rw [hc]; ring
    rw [h1]
    unfold jointVar
    have := mul_le_mul hKinv hD (by positivity) (inv_nonneg.2 hKpos.le)
    nlinarith
  have hysq : y ≤ Real.sqrt (jointVar K τ T) := (Real.le_sqrt hypos.le hVpos.le).2 hy2
  have hden0 : 0 < Real.exp (-(5 * ε * T / 4)) / (4 * Real.sqrt 2) * y := by positivity
  have hdenle : Real.exp (-(5 * ε * T / 4)) / (4 * Real.sqrt 2) * y ≤
      Real.exp (-(5 * ε * T / 4)) / (4 * Real.sqrt 2) * Real.sqrt (jointVar K τ T) :=
    mul_le_mul_of_nonneg_left hysq (by positivity)
  have hsvpos : 0 < Real.sqrt (jointVar K τ T) := Real.sqrt_pos.2 hVpos
  refine ⟨?_, ?_⟩
  · unfold jointRatio; positivity
  · set E : ℝ := Real.exp (-(τ * T) / 4 + 5 * (ε * T) / 4 + a / 20) with hE
    have e1 : E * (Real.exp (-(5 * ε * T / 4)) * Real.exp c) = Real.exp (-(3 * τ * T / 4)) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add, hc]; congr 1; ring
    have hEpos : 0 < E := Real.exp_pos _
    have h8 : Real.exp (-(3 * τ * T / 4)) /
        (Real.exp (-(5 * ε * T / 4)) / (4 * Real.sqrt 2) * y) = 8 * E := by
      rw [div_eq_iff hden0.ne', ← e1, hy]
      field_simp
      nlinarith [hs2]
    calc jointRatio K τ ε T
        ≤ Real.exp (-(3 * τ * T / 4)) /
            (Real.exp (-(5 * ε * T / 4)) / (4 * Real.sqrt 2) * y) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hden0 hdenle
      _ = 8 * E := h8
      _ ≤ Real.exp (5 / 2) * E := by
          exact mul_le_mul_of_nonneg_right jointRows_eight_le hEpos.le

/-- The exponent inequality behind `joint_rows`: with `x = τT`, `a = αT`, `e = εT` and
`u = d₁k`, the logarithm of the count plus `u` times the logarithm bound of the ratio is at most
`−u x / 12`. -/
private theorem jointRows_exponent {x a e T u r : ℝ} (hx : 30 ≤ x) (hT : 0 ≤ T)
    (ha' : a ≤ x / 10 ^ 5) (he' : e ≤ x / 200)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hr' : 72 * r ≤ u) (hP : 72 * x + 168 * T ≤ u * x) :
    4 + a / 10 + 6 * T + 2 * (r + 1) * (2 + 4 * a + x) +
        u * (5 / 2 + (-x / 4 + 5 * e / 4 + a / 20)) ≤ -(u * x / 12) := by
  have h1 : u * e ≤ u * (x / 200) := mul_le_mul_of_nonneg_left he' hu
  have h2 : u * a ≤ u * (x / 10 ^ 5) := mul_le_mul_of_nonneg_left ha' hu
  have h3 : r * a ≤ r * (x / 10 ^ 5) := mul_le_mul_of_nonneg_left ha' hr
  have h4 : r * (x / 10 ^ 5) ≤ (u / 72) * (x / 10 ^ 5) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : r * x ≤ (u / 72) * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 : 30 * u ≤ u * x := by nlinarith
  nlinarith

/-- The rows of the cover count in the proof of Lemma 14: for `T ≥ T₀`, `k ≥ k₀` and
`r ≤ d₁k/72`, the count times the ratio to the power `⌈d₁k⌉` is at most `exp(−(d₁τ/12)Tk)`. -/
theorem joint_rows {τ d₁ ε α T K : ℝ} {k r : ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) (hd : 0 < d₁) (hd' : d₁ ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ τ / 200) (hα : 0 < α) (hα' : α ≤ τ / 10 ^ 5)
    (hT : max (30 / τ) (2 / α) ≤ T) (hk : ⌈24 * (3 * τ + 7) / (d₁ * τ)⌉₊ ≤ k)
    (hr : (r : ℝ) ≤ d₁ / 72 * k) (hK : 1 ≤ K) (hKZ : K ≤ Real.exp (α * T) ^ (1 / 10 : ℝ)) :
    jointCount (Real.exp (α * T)) T τ r * jointRatio K τ ε T ^ ⌈d₁ * k⌉₊ ≤
      Real.exp (-(d₁ * τ / 12) * T * k) := by
  have hT30 : 30 / τ ≤ T := le_trans (le_max_left _ _) hT
  have hx30 : 30 ≤ τ * T := by
    have := (div_le_iff₀ hτ).1 hT30
    linarith
  have hT60 : 60 ≤ T := by nlinarith
  have hT0 : 0 ≤ T := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hu0 : 0 ≤ d₁ * k := mul_nonneg hd.le hk0
  have haT : α * T ≤ τ * T / 10 ^ 5 := by
    have := mul_le_mul_of_nonneg_right hα' hT0
    linarith
  have heT : ε * T ≤ τ * T / 200 := by
    have := mul_le_mul_of_nonneg_right hε' hT0
    linarith
  have hKexp : K ≤ Real.exp (α * T / 10) := by
    have h : Real.exp (α * T) ^ (1 / 10 : ℝ) = Real.exp (α * T / 10) := by
      rw [← Real.exp_mul]; ring_nf
    rw [← h]; exact hKZ
  -- the count
  have hcount : jointCount (Real.exp (α * T)) T τ r ≤
      Real.exp (4 + α * T / 10 + 6 * T + 2 * ((r : ℝ) + 1) * (2 + 4 * (α * T) + τ * T)) := by
    unfold jointCount
    have h1 : Real.exp (α * T) ^ (1 / 10 : ℝ) = Real.exp (α * T / 10) := by
      rw [← Real.exp_mul]; ring_nf
    have h2 : 3 * Real.exp (α * T) ^ 4 * Real.exp (τ * T) ≤
        Real.exp (2 + 4 * (α * T) + τ * T) := by
      have h4 : Real.exp (4 * (α * T)) = Real.exp (α * T) ^ 4 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [Real.exp_add, Real.exp_add, h4]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right jointRows_three_le (by positivity)) (Real.exp_pos _).le
    have h3 : (3 * Real.exp (α * T) ^ 4 * Real.exp (τ * T)) ^ (2 * (r + 1)) ≤
        Real.exp (2 * ((r : ℝ) + 1) * (2 + 4 * (α * T) + τ * T)) := by
      calc (3 * Real.exp (α * T) ^ 4 * Real.exp (τ * T)) ^ (2 * (r + 1))
          ≤ Real.exp (2 + 4 * (α * T) + τ * T) ^ (2 * (r + 1)) :=
            pow_le_pow_left₀ (by positivity) h2 _
        _ = Real.exp (2 * ((r : ℝ) + 1) * (2 + 4 * (α * T) + τ * T)) := by
            rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    rw [h1]
    calc 19 * Real.exp (α * T / 10) * Real.exp (6 * T) *
          (3 * Real.exp (α * T) ^ 4 * Real.exp (τ * T)) ^ (2 * (r + 1))
        ≤ Real.exp 4 * Real.exp (α * T / 10) * Real.exp (6 * T) *
          Real.exp (2 * ((r : ℝ) + 1) * (2 + 4 * (α * T) + τ * T)) := by
          gcongr
          exact jointRows_nineteen_le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  -- the ratio
  obtain ⟨hpos, hrat⟩ := jointRows_ratio_le (ε := ε) hτ' hT60 hK hKexp
  have hB : 5 / 2 + (-(τ * T) / 4 + 5 * (ε * T) / 4 + α * T / 20) ≤ 0 := by linarith
  have hrat' : jointRatio K τ ε T ≤
      Real.exp (5 / 2 + (-(τ * T) / 4 + 5 * (ε * T) / 4 + α * T / 20)) := by
    rw [Real.exp_add]; exact hrat
  have hm : d₁ * k ≤ (⌈d₁ * k⌉₊ : ℝ) := Nat.le_ceil _
  have hpow : jointRatio K τ ε T ^ ⌈d₁ * k⌉₊ ≤
      Real.exp ((d₁ * k) * (5 / 2 + (-(τ * T) / 4 + 5 * (ε * T) / 4 + α * T / 20))) := by
    calc jointRatio K τ ε T ^ ⌈d₁ * k⌉₊
        ≤ Real.exp (5 / 2 + (-(τ * T) / 4 + 5 * (ε * T) / 4 + α * T / 20)) ^ ⌈d₁ * k⌉₊ :=
          pow_le_pow_left₀ hpos.le hrat' _
      _ = Real.exp ((⌈d₁ * k⌉₊ : ℝ) *
            (5 / 2 + (-(τ * T) / 4 + 5 * (ε * T) / 4 + α * T / 20))) := by
          rw [Real.exp_natCast_mul]
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          nlinarith
  -- the exponent
  have hk' : 24 * (3 * τ + 7) / (d₁ * τ) ≤ k := Nat.ceil_le.1 hk
  have hk'' : 24 * (3 * τ + 7) ≤ k * (d₁ * τ) := (div_le_iff₀ (mul_pos hd hτ)).1 hk'
  have hP : 72 * (τ * T) + 168 * T ≤ (d₁ * k) * (τ * T) := by
    have := mul_le_mul_of_nonneg_right hk'' hT0
    nlinarith
  have hexp := jointRows_exponent (x := τ * T) (a := α * T) (e := ε * T) (T := T)
    (u := d₁ * k) (r := r) hx30 hT0 haT heT hu0 hr0 (by linarith) hP
  calc jointCount (Real.exp (α * T)) T τ r * jointRatio K τ ε T ^ ⌈d₁ * k⌉₊
      ≤ Real.exp (4 + α * T / 10 + 6 * T + 2 * ((r : ℝ) + 1) * (2 + 4 * (α * T) + τ * T)) *
        Real.exp ((d₁ * k) * (5 / 2 + (-(τ * T) / 4 + 5 * (ε * T) / 4 + α * T / 20))) :=
        mul_le_mul hcount hpow (pow_nonneg hpos.le _) (Real.exp_pos _).le
    _ = Real.exp (4 + α * T / 10 + 6 * T + 2 * ((r : ℝ) + 1) * (2 + 4 * (α * T) + τ * T) +
        (d₁ * k) * (5 / 2 + (-(τ * T) / 4 + 5 * (ε * T) / 4 + α * T / 20))) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (-(d₁ * τ / 12) * T * k) := by
        rw [Real.exp_le_exp]
        linarith

end Anderson2D.Return
