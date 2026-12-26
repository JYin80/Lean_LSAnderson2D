module

public import AndersonEdge.Discard.Numbers
public import AndersonEdge.Response.Objects

/-!
# The exponents of the late projection

The arithmetic of §37.3 [sub:discard-3]: the choice of `δ` after the constant of the start, the
start (37.3) [eq:L24] at `B_* = at` with `γ = c₁δ/8`, the comparison functions `H` and `H'`, and the
end of the leg with `γ₁ = γ/32 = c₁δ/256`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- `H(w) = e^{C'(1+s) − (w−s)/100} + e^{−g/2}` of §37.3 [sub:discard-3], `g = γat`. -/
def lateH (C g s w : ℝ) : ℝ := Real.exp (C * (1 + s) - (w - s) / 100) + Real.exp (-(g / 2))

/-- `H'(w) = e^{2C'(1+s) − (w−s)/200} + e^{−g/8}` of §37.3 [sub:discard-3], `g = γat`. -/
def lateH' (C g s w : ℝ) : ℝ := Real.exp (2 * C * (1 + s) - (w - s) / 200) + Real.exp (-(g / 8))

/-- The choice of `δ` in §37.3 [sub:discard-3]: `2C'δ < (1 − δ)/400` for every `δ ≤ δ₀`, with `δ₀`
chosen after `C'`. -/
theorem late_delta (C : ℝ) (hC : 0 ≤ C) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → 2 * C * δ < (1 - δ) / 400 := by
  have hD : 0 < 800 * C + 801 := by linarith
  refine ⟨min (1 / 8) (1 / (800 * C + 801)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, fun δ hδ h => ?_⟩
  have h1 : δ ≤ 1 / (800 * C + 801) := h.trans (min_le_right _ _)
  rw [le_div_iff₀ hD] at h1
  linarith

/-- The ratios (34.5) [eq:L18] at a time `s ≤ δt + 1`: each term of the small quantity is at most
`ε₁as`, and `as ≥ 1/ε₁`, `t ≥ 4s`, `δt ≥ s/2`. -/
private lemma late_ratio_facts {ε₁ δ a₀ a r s t u b : ℝ} (hε : 0 < ε₁) (hε2 : ε₁ ≤ 1 / 2)
    (hδ : 0 < δ ∧ δ ≤ 1 / 8) (ha₀ : a₀ ≤ 1) (hu : 1 ≤ u) (hb : 0 ≤ b)
    (hR : RankRatios ε₁ a₀ a r s u b) (h2 : s ≤ δ * t + 1) :
    0 < a ∧ a ≤ 1 ∧ 2 ≤ s ∧ 1 / ε₁ ≤ s ∧ 1 / ε₁ ≤ a * s ∧ 4 * s ≤ t ∧
      s / 2 ≤ δ * t ∧ 1 ≤ ε₁ * (a * s) ∧ b ≤ ε₁ * (a * s) ∧ Real.log u ≤ ε₁ * (a * s) ∧
      √s ≤ ε₁ * (a * s) ∧ s / √u ≤ ε₁ * (a * s) := by
  obtain ⟨ha0, haa⟩ := hR.slope
  have ha1 : a ≤ 1 := haa.trans ha₀
  have hrate : 1 / ε₁ ≤ a ^ 2 * s := hR.rate
  have hinv : 0 < 1 / ε₁ := by positivity
  have hs0 : 0 < s := pos_of_mul_pos_right (lt_of_lt_of_le hinv hrate) (sq_nonneg a)
  have has : 1 / ε₁ ≤ a * s := by
    refine hrate.trans (mul_le_mul_of_nonneg_right ?_ hs0.le)
    calc a ^ 2 = a * a := sq a
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left ha1 ha0.le
      _ = a := mul_one a
  have hs1 : 1 / ε₁ ≤ s := has.trans (mul_le_of_le_one_left hs0.le ha1)
  have h2e : 2 ≤ 1 / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have hs2 : 2 ≤ s := h2e.trans hs1
  have hδt : s / 2 ≤ δ * t := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hδt) hδ.1.le
  have h4s : 4 * s ≤ t := by
    have : δ * t ≤ 1 / 8 * t := mul_le_mul_of_nonneg_right hδ.2 ht0.le
    linarith
  have hsm := hR.small
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have hq : 0 ≤ √s := Real.sqrt_nonneg _
  have hw : 0 ≤ s / √u := div_nonneg hs0.le (Real.sqrt_nonneg _)
  exact ⟨ha0, ha1, hs2, hs1, has, h4s, hδt, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

/-- The entry logarithm up to `t` is at most `C_e/δ` times the small quantity of (34.5)
[eq:L18] at `s`. -/
private lemma late_entry_le {Ce δ s t u b A : ℝ} (hCe : 0 ≤ Ce) (hδ : 0 < δ ∧ δ ≤ 1 / 8)
    (hu : 1 ≤ u) (hs : 0 ≤ s) (ht : δ * t ≤ s) (hbA : 0 ≤ b)
    (hsum : 1 + b + √s + s / √u ≤ A) :
    Ce * (1 + b + √(1 + t) + (1 + t) / √u) ≤ Ce * (A / δ) := by
  refine mul_le_mul_of_nonneg_left ?_ hCe
  have hq1 : 1 ≤ √u := Real.one_le_sqrt.2 hu
  have hq0 : 0 < √u := by linarith
  have hts : t ≤ s / δ := by rw [le_div_iff₀ hδ.1]; linarith
  have hr : √(1 + t) ≤ 1 + √s / δ := by
    have hz : 0 ≤ √s / δ := div_nonneg (Real.sqrt_nonneg _) hδ.1.le
    refine (Real.sqrt_le_left (by linarith)).2 ?_
    have hsq : (√s / δ) ^ 2 = s / δ / δ := by
      rw [div_pow, Real.sq_sqrt hs, sq, div_div]
    have hmono : s / δ ≤ s / δ / δ := by
      rw [le_div_iff₀ hδ.1]
      exact mul_le_of_le_one_right (div_nonneg hs hδ.1.le) (by linarith [hδ.2])
    nlinarith
  have hv : (1 + t) / √u ≤ 1 + s / √u / δ := by
    have h1 : (1 + t) / √u ≤ (1 + s / δ) / √u :=
      div_le_div_of_nonneg_right (by linarith) hq0.le
    have h2 : (1 + s / δ) / √u = 1 / √u + s / √u / δ := by
      rw [add_div, div_right_comm]
    have h3 : 1 / √u ≤ 1 := by rw [div_le_one hq0]; exact hq1
    linarith
  rw [le_div_iff₀ hδ.1]
  have h4 : (1 + b + √(1 + t) + (1 + t) / √u) * δ ≤
      (1 + b + (1 + √s / δ) + (1 + s / √u / δ)) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ.1.le
  have h5 : (1 + b + (1 + √s / δ) + (1 + s / √u / δ)) * δ = (3 + b) * δ + √s + s / √u := by
    have := hδ.1.ne'
    field_simp
    ring
  have h6 : (3 + b) * δ ≤ 1 + b := by
    have h7 : b * δ ≤ b := mul_le_of_le_one_right hbA (by linarith [hδ.2])
    nlinarith [hδ.2]
  linarith

/-- The start of the late leg, §37.3 [sub:discard-3]: with the entry logarithm
`b̄ = C_e(1 + b_r + √(1+t) + (1+t)/√u)` up to the end `t`, the projection time `s` between `δt` and
`δt + 1` and `γ = c₁δ/8`, the quantities `b̄ + e log u + K` are at most `s` and at most `γat/16`,
the loss of `S₀(X; s)` is at most `c₁as/8`, and the conditions of (37.3) [eq:L24] hold with
`B_* = at`. The number `ε₁` of (34.5) [eq:L18] is chosen after `δ` and all constants. -/
theorem late_start (c₁ δ Ce K ε₂ : ℝ) (e : ℕ) (hc : 0 < c₁ ∧ c₁ ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1 / 8)
    (hCe : 0 ≤ Ce) (hK : 0 ≤ K) (hε : 0 < ε₂) : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ a₀ a r s t u b p : ℝ,
      a₀ ≤ 1 → 1 ≤ u → 0 ≤ b → RankRatios ε₁ a₀ a r s u b → δ * t ≤ s → s ≤ δ * t + 1 → t ≤ p →
      Ce * (1 + b + √(1 + t) + (1 + t) / √u) + e * Real.log u + K ≤ s ∧
      Ce * (1 + b + √(1 + t) + (1 + t) / √u) + e * Real.log u + K ≤ c₁ * δ / 8 * (a * t) / 16 ∧
      3 / 2 * (Ce * (1 + b + √(1 + t) + (1 + t) / √u)) + e * Real.log u + K ≤
        c₁ * (a * s) / 8 ∧
      StartRatios ε₂ (c₁ * δ / 8) (a * t) t p u := by
  have hc0 := hc.1
  have hδ0 := hδ.1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 3 * Ce / (2 * δ) + e + K := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = √δ := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact Real.sqrt_pos.2 hδ0
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = min (1 / 2) (min (ε₂ / 2) (min (c₁ * ε₂ / 32)
      (min (c₁ / (512 * (M + 1))) (c₁ / (2048 * (1 + 1 / d)))))) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have e1 : ε₁ ≤ 1 / 2 := by rw [hε₁]; exact min_le_left _ _
  have e2 : ε₁ ≤ ε₂ / 2 := by rw [hε₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε₁ ≤ c₁ * ε₂ / 32 := by
    rw [hε₁]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε₁ ≤ c₁ / (512 * (M + 1)) := by
    rw [hε₁]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have e5 : ε₁ ≤ c₁ / (2048 * (1 + 1 / d)) := by
    rw [hε₁]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ε₁, hε₁0, ?_⟩
  intro a₀ a r s t u b p ha₀ hu hb hR h1 h2 htp
  obtain ⟨ha0, ha1, hs2, hs1, has, h4s, hδt, hA1, hbA, hlA, hqA, hwA⟩ :=
    late_ratio_facts hε₁0 e1 hδ ha₀ hu hb hR h2
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have has0 : 0 < a * s := mul_pos ha0 hs0
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu
  have hsm := hR.small
  -- the loss `M ε₁ a s ≤ c₁ a s / 512`
  have hb' : Ce * (1 + b + √(1 + t) + (1 + t) / √u) ≤ Ce * (ε₁ * (a * s) / δ) :=
    late_entry_le hCe hδ hu hs0.le h1 hb (by linarith)
  have hb0 : 0 ≤ Ce * (1 + b + √(1 + t) + (1 + t) / √u) := by
    have : 0 ≤ (1 + t) / √u := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact mul_nonneg hCe (by positivity)
  generalize Ce * (1 + b + √(1 + t) + (1 + t) / √u) = bb at hb' hb0 ⊢
  have hMA : M * (ε₁ * (a * s)) ≤ c₁ * (a * s) / 512 := by
    have h3 : ε₁ * (512 * (M + 1)) ≤ c₁ := by rwa [le_div_iff₀ (by positivity)] at e4
    have h5 := mul_le_mul_of_nonneg_right h3 has0.le
    have h6 : 0 ≤ ε₁ * (a * s) := by positivity
    linarith
  have hB : 3 / 2 * bb + e * Real.log u + K ≤ c₁ * (a * s) / 512 := by
    have h3 : (e : ℝ) * Real.log u ≤ e * (ε₁ * (a * s)) :=
      mul_le_mul_of_nonneg_left hlA e.cast_nonneg
    have h5 : K ≤ K * (ε₁ * (a * s)) := le_mul_of_one_le_right hK hA1
    have h6 : M * (ε₁ * (a * s)) =
        3 / 2 * (Ce * (ε₁ * (a * s) / δ)) + e * (ε₁ * (a * s)) + K * (ε₁ * (a * s)) := by
      rw [hM]
      have := hδ0.ne'
      field_simp
    linarith
  have hB1 : bb + e * Real.log u + K ≤ c₁ * (a * s) / 512 := by linarith
  have hcas : 0 ≤ c₁ * (a * s) := by positivity
  have hcass : c₁ * (a * s) ≤ s := by
    have h3 : a * s ≤ s := mul_le_of_le_one_left hs0.le ha1
    exact (mul_le_of_le_one_left has0.le hc.2).trans h3
  -- `γat ≥ c₁as/16`
  have hγ : c₁ * (a * s) / 16 ≤ c₁ * δ / 8 * (a * t) := by
    have h3 := mul_le_mul_of_nonneg_left hδt (show 0 ≤ c₁ * a / 8 by positivity)
    linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : 32 / (c₁ * ε₂) ≤ 1 / ε₁ := by
      rw [div_le_div_iff₀ (by positivity) hε₁0]
      linarith
    have h5 : 32 / (c₁ * ε₂) ≤ a * s := h3.trans has
    rw [div_le_iff₀ (by positivity)] at h5
    refine le_trans ?_ hγ
    rw [div_le_iff₀ hε]
    linarith
  · have hq0 : 0 < √u := Real.sqrt_pos.2 (by linarith)
    have h3 : s ≤ ε₁ * (a * s) * √u := (div_le_iff₀ hq0).1 hwA
    have h5 : 1 ≤ ε₁ * (a * √u) := by
      refine le_of_mul_le_mul_right ?_ hs0
      linarith
    have h6 : 1 ≤ ε₂ * (a * √u) :=
      h5.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc t = 1 * t := (one_mul t).symm
      _ ≤ ε₂ * (a * √u) * t := mul_le_mul_of_nonneg_right h6 ht0.le
      _ = ε₂ * (a * t * √u) := by ring
  · have h3 : 1 / ε₁ ≤ a ^ 2 * s := hR.rate
    have h5 : 2 / ε₂ ≤ 1 / ε₁ := by
      rw [div_le_div_iff₀ hε hε₁0]
      linarith
    have h6 : 2 / ε₂ ≤ a ^ 2 * t :=
      h5.trans (h3.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)))
    have h7 : 1 ≤ ε₂ * (a ^ 2 * t) := by
      rw [div_le_iff₀ hε] at h6
      linarith
    calc t = 1 * t := (one_mul t).symm
      _ ≤ ε₂ * (a ^ 2 * t) * t := mul_le_mul_of_nonneg_right h7 ht0.le
      _ = ε₂ * (a * t) ^ 2 := by ring
  · have h3 : √(1 + t) ≤ 1 + √s / d := by
      have hz : 0 ≤ √s / d := div_nonneg (Real.sqrt_nonneg _) hd0.le
      refine (Real.sqrt_le_left (by linarith)).2 ?_
      have hsq : (√s / d) ^ 2 = s / δ := by
        rw [div_pow, Real.sq_sqrt hs0.le, hd, Real.sq_sqrt hδ0.le]
      have hts : t ≤ s / δ := by rw [le_div_iff₀ hδ0]; linarith
      nlinarith
    have h5 : √(1 + t) ≤ (1 + 1 / d) * (ε₁ * (a * s)) := by
      have h6 : √s / d ≤ ε₁ * (a * s) / d := div_le_div_of_nonneg_right hqA hd0.le
      have h7 : (1 + 1 / d) * (ε₁ * (a * s)) = ε₁ * (a * s) + ε₁ * (a * s) / d := by ring
      linarith
    have h8 : ε₁ * (2048 * (1 + 1 / d)) ≤ c₁ := by
      rwa [le_div_iff₀ (by positivity)] at e5
    have h9 : 4 * √(1 + t) ≤ c₁ * (a * s) / 512 := by
      have h10 := mul_le_mul_of_nonneg_right h8 has0.le
      linarith
    have h11 : Real.log (1 + t) ≤ 2 * √(1 + t) := by
      have h12 : 0 < √(1 + t) := Real.sqrt_pos.2 (by linarith)
      have h13 := Real.log_le_sub_one_of_pos h12
      rw [Real.log_sqrt (by linarith)] at h13
      linarith
    have h14 : (1 + t) ^ 2 = Real.exp (2 * Real.log (1 + t)) := by
      rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
    rw [h14]
    exact Real.exp_le_exp.2 (by linarith)
  · have h3 : c₁ * δ ≤ 1 * (1 / 8) := mul_le_mul hc.2 hδ.2 hδ0.le zero_le_one
    have h5 : c₁ * δ / 8 * a ≤ 1 * 1 := mul_le_mul (by linarith) ha1 ha0.le zero_le_one
    have h6 := mul_le_mul_of_nonneg_right h5 ht0.le
    linarith

/-- The product of the outputs of `Y` and of `X` against `H'`, §37.3 [sub:discard-3]: with
`N_{≤m}(Y) + S_{≤m}(Y) ≤ K_Y(e^{g/16} + e^{C'(1+s) − (w−s)/100})` and `≤ K_XH` for `X`, the drift
remainder and the noise of `A_l(Y, X)` are at most a constant times `H'`. -/
theorem late_products (C g s w : ℝ) (hC : 1 ≤ C) (hs : 0 ≤ s) (hg : 0 ≤ g ∧ g ≤ s) (hw : s ≤ w) :
    (Real.exp (g / 16) + Real.exp (C * (1 + s) - (w - s) / 100)) * lateH C g s w ≤
        4 * lateH' C g s w ^ 2 ∧
      Real.exp (-(3 / 4 * g)) ≤ lateH C g s w ∧ Real.exp (C * (1 + s)) ≤ lateH C g s s ∧
      Real.exp (C * (1 + s)) ≤ lateH' C g s s := by
  have hX : 1 + s ≤ C * (1 + s) := le_mul_of_one_le_left (by linarith) hC
  have hg0 := hg.1
  have hgs := hg.2
  unfold lateH lateH'
  rw [mul_assoc 2 C (1 + s)]
  generalize C * (1 + s) = X at hX ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hP : Real.exp (4 * X - (w - s) / 100) ≤ Real.exp (2 * X - (w - s) / 200) ^ 2 := by
      rw [sq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hQ : Real.exp (-(g / 4)) = Real.exp (-(g / 8)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have t1 : Real.exp (g / 16) * Real.exp (X - (w - s) / 100) ≤
        Real.exp (4 * X - (w - s) / 100) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have t2 : Real.exp (g / 16) * Real.exp (-(g / 2)) ≤ Real.exp (-(g / 4)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have t3 : Real.exp (X - (w - s) / 100) * Real.exp (X - (w - s) / 100) ≤
        Real.exp (4 * X - (w - s) / 100) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have t4 : Real.exp (X - (w - s) / 100) * Real.exp (-(g / 2)) ≤
        Real.exp (4 * X - (w - s) / 100) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hsum : Real.exp (2 * X - (w - s) / 200) ^ 2 + Real.exp (-(g / 8)) ^ 2 ≤
        (Real.exp (2 * X - (w - s) / 200) + Real.exp (-(g / 8))) ^ 2 := by
      have := mul_nonneg (Real.exp_pos (2 * X - (w - s) / 200)).le (Real.exp_pos (-(g / 8))).le
      nlinarith
    have hP0 := Real.exp_pos (4 * X - (w - s) / 100)
    have hQ0 := Real.exp_pos (-(g / 4))
    linarith
  · have h1 : Real.exp (-(3 / 4 * g)) ≤ Real.exp (-(g / 2)) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (X - (w - s) / 100)]
  · have h1 : Real.exp X = Real.exp (X - (s - s) / 100) := by
      rw [sub_self, zero_div, sub_zero]
    linarith [Real.exp_pos (-(g / 2))]
  · have h1 : Real.exp X ≤ Real.exp (2 * X - (s - s) / 200) := by
      refine Real.exp_le_exp.2 ?_
      rw [sub_self, zero_div, sub_zero]
      linarith
    linarith [Real.exp_pos (-(g / 8))]

/-- With `L = log(2K + 2)` an exponent `x` with `L + x ≤ y` gives `K e^x ≤ e^y/2`. -/
private lemma late_mul_exp_le {K x y : ℝ} (hK : 0 ≤ K) (h : Real.log (2 * K + 2) + x ≤ y) :
    K * Real.exp x ≤ Real.exp y / 2 := by
  have h1 : Real.exp (Real.log (2 * K + 2) + x) = (2 * K + 2) * Real.exp x := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h2 := Real.exp_le_exp.2 h
  linarith [Real.exp_pos x]

/-- The end of the late leg, §37.3 [sub:discard-3]: for `2C'δ < (1 − δ)/400` both comparison
functions at `t` are, with any fixed factor, at most `e^{−γ₁at}`, `γ₁ = c₁δ/256`, for ratios
(34.5) [eq:L18] below a number `ε₁` chosen after `δ`, `C'` and the factor. -/
theorem late_end (c₁ δ C K : ℝ) (hc : 0 < c₁ ∧ c₁ ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1 / 8) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hCδ : 2 * C * δ < (1 - δ) / 400) : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ a₀ a r s t u b : ℝ, a₀ ≤ 1 → 1 ≤ u → 0 ≤ b → RankRatios ε₁ a₀ a r s u b → δ * t ≤ s →
      s ≤ δ * t + 1 →
      K * lateH C (c₁ * δ / 8 * (a * t)) s t ≤ Real.exp (-(c₁ * δ / 256 * (a * t))) ∧
        K * lateH' C (c₁ * δ / 8 * (a * t)) s t ≤ Real.exp (-(c₁ * δ / 256 * (a * t))) := by
  have hc0 := hc.1
  have hδ0 := hδ.1
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 * K + 2) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact Real.log_pos (by linarith)
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = min (1 / 2) (min (1 / (150 * (L + 4 * C + 1)))
      (3 * c₁ / (512 * L))) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have e1 : ε₁ ≤ 1 / 2 := by rw [hε₁]; exact min_le_left _ _
  have e2 : ε₁ ≤ 1 / (150 * (L + 4 * C + 1)) := by
    rw [hε₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε₁ ≤ 3 * c₁ / (512 * L) := by
    rw [hε₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₁, hε₁0, ?_⟩
  intro a₀ a r s t u b ha₀ hu hb hR h1 h2
  obtain ⟨ha0, ha1, hs2, hs1, has, h4s, hδt, -⟩ :=
    late_ratio_facts hε₁0 e1 hδ ha₀ hu hb hR h2
  have ht0 : 0 < t := by linarith
  -- `t ≥ 600 (L + 4C + 1)`
  have ht : L + 4 * C + 1 ≤ t / 600 := by
    have h3 : 150 * (L + 4 * C + 1) ≤ 1 / ε₁ := by
      rw [le_div_iff₀ hε₁0]
      rw [le_div_iff₀ (by positivity)] at e2
      linarith
    linarith
  -- `γat ≥ 32 L / 3`
  have hg : 32 * L / 3 ≤ c₁ * δ / 8 * (a * t) := by
    have h3 : c₁ * (a * s) / 16 ≤ c₁ * δ / 8 * (a * t) := by
      have h5 := mul_le_mul_of_nonneg_left hδt (show 0 ≤ c₁ * a / 8 by positivity)
      linarith
    have h6 : 512 * L / (3 * c₁) ≤ 1 / ε₁ := by
      rw [div_le_div_iff₀ (by positivity) hε₁0]
      rw [le_div_iff₀ (by positivity)] at e3
      linarith
    have h7 : 512 * L / (3 * c₁) ≤ a * s := h6.trans has
    rw [div_le_iff₀ (by positivity)] at h7
    linarith
  have hgt : c₁ * δ / 8 * (a * t) / 32 ≤ t / 2048 := by
    have h3 : c₁ * δ ≤ 1 * (1 / 8) := mul_le_mul hc.2 hδ.2 hδ0.le zero_le_one
    have h5 : c₁ * δ * a ≤ 1 / 8 * 1 := mul_le_mul (by linarith) ha1 ha0.le (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h5 ht0.le
    linarith
  have hγ1 : c₁ * δ / 256 * (a * t) = c₁ * δ / 8 * (a * t) / 32 := by ring
  rw [hγ1]
  generalize c₁ * δ / 8 * (a * t) = g at hg hgt ⊢
  -- the two transients
  have hCs : C * s ≤ C * (δ * t + 1) := mul_le_mul_of_nonneg_left h2 hC
  have hCt : C * δ * t ≤ (1 - δ) / 800 * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have hδt8 : δ * t ≤ 1 / 8 * t := mul_le_mul_of_nonneg_right hδ.2 ht0.le
  have T1 : Real.log (2 * K + 2) + (C * (1 + s) - (t - s) / 100) ≤ -(g / 32) := by
    rw [← hL]
    linarith
  have T2 : Real.log (2 * K + 2) + -(g / 2) ≤ -(g / 32) := by
    rw [← hL]
    linarith
  have T3 : Real.log (2 * K + 2) + (2 * C * (1 + s) - (t - s) / 200) ≤ -(g / 32) := by
    rw [← hL]
    linarith
  have T4 : Real.log (2 * K + 2) + -(g / 8) ≤ -(g / 32) := by
    rw [← hL]
    linarith
  unfold lateH lateH'
  rw [mul_add K, mul_add K]
  constructor
  · linarith [late_mul_exp_le hK T1, late_mul_exp_le hK T2]
  · linarith [late_mul_exp_le hK T3, late_mul_exp_le hK T4]

end AndersonEdge
