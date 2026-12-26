module

public import AndersonEdge.Common.Clock

/-!
# The rows of one interval between two returns

§25.4 [sub:common-path-4] and §25.6 [sub:common-path-6]: the logarithm (24.2) [eq:G60] at the end of
an interval, the regularizer of the sources, and the dimension of the coefficient spaces.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The deviation `√((1 + s)T/u) + (1 + s)/√u` of (24.2) [eq:G60] at the elapsed time `s`. -/
def legDev (u T s : ℝ) : ℝ := Real.sqrt ((1 + s) * T / u) + (1 + s) / Real.sqrt u

/-- Consecutive times of an interval in the schedule of §25.1 [sub:common-path-1]:
`(s_w, t 0)`, `(t m, t (m + 1))`, `(t N, i)` and `(i, T)`. -/
def IsLegPair (u : ℝ) (N : ℕ) (t : ℕ → ℝ) (r s : ℝ) : Prop :=
  (r = 60 * Real.log u ∧ s = t 0) ∨ (∃ m < N, r = t m ∧ s = t (m + 1)) ∨
    (r = t N ∧ s = markT u) ∨ (r = markT u ∧ s = upT u)

/-- The separation of the scales along any interval of the schedule, §25.1 [sub:common-path-1]:
`r ≤ εs`, `80 log u ≤ εs` and `T ≤ εu`. -/
private theorem leg_scales (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ u₀ : ℝ, 1 < u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (N : ℕ) (t : ℕ → ℝ), IsSched u N t → ∀ r s : ℝ, IsLegPair u N t r s →
      1 ≤ Real.log u ∧ 0 ≤ r ∧ r ≤ ε * s ∧ 80 * Real.log u ≤ ε * s ∧ upT u ≤ ε * u := by
  obtain ⟨u₀, h1, H⟩ := sched_small ε hε
  refine ⟨u₀, h1, fun u hu N t ht r s hrs => ?_⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := H u hu N t ht
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := by linarith
  have hT : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hi : 0 ≤ markT u := div_nonneg hT hlog
  have ht0 : ∀ m ≤ N, 0 ≤ t m := fun m hm => by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hε.le (not_le.1 hc).le
    linarith [q4 m hm]
  have hNi : 80 * Real.log u ≤ ε * markT u :=
    (q4 N le_rfl).trans (mul_le_mul_of_nonneg_left
      (q5.trans (mul_le_of_le_one_left hi hε1)) hε.le)
  have hiT : 80 * Real.log u ≤ ε * upT u :=
    hNi.trans (mul_le_mul_of_nonneg_left (q6.trans (mul_le_of_le_one_left hT hε1)) hε.le)
  rcases hrs with ⟨rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨q1, by linarith, by linarith, q2, q7⟩
  · exact ⟨q1, ht0 m hm.le, q3 m hm, q4 (m + 1) hm, q7⟩
  · exact ⟨q1, ht0 N le_rfl, q5, hNi, q7⟩
  · exact ⟨q1, hi, q6, hiT, q7⟩

/-- The logarithm (24.2) [eq:G60] of the entries and of `1/y` at the end `s` of an interval is
`o(s)`, also after a return with the incoming cap `b ≤ C(1 + r)`, §25.4 [sub:common-path-4]. -/
theorem legCap_small (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ (N : ℕ) (t : ℕ → ℝ), IsSched u N t → ∀ r s : ℝ, IsLegPair u N t r s →
      C * (1 + r + Real.log u + legDev u (upT u) (s - r)) ≤ η * s := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (η / (5 * (C + 1))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have hεη : ε * (5 * (C + 1)) ≤ η :=
    (le_div_iff₀ (by positivity)).1 (hε ▸ min_le_right _ _)
  obtain ⟨u₀, h1, H⟩ := leg_scales ε hε0 hε1
  refine ⟨u₀, h1, fun u hu N t ht r s hrs => ?_⟩
  obtain ⟨q1, hr0, hr, hlog, hT⟩ := H u hu N t ht r s hrs
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hεs : 80 ≤ ε * s := by linarith
  have hs0 : 0 < s := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hε0.le (not_lt.1 hc)
    linarith
  have hεs' : ε * s ≤ s := mul_le_of_le_one_left hs0.le hε1
  have hs1 : 1 ≤ s := by linarith
  have hd0 : 0 ≤ 1 + (s - r) := by linarith
  have hd2 : 1 + (s - r) ≤ 2 * s := by linarith
  have hT0 : 0 ≤ upT u := mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)
  have hsq : Real.sqrt ((1 + (s - r)) * upT u / u) ≤ ε * s := by
    rw [Real.sqrt_le_left (by positivity)]
    have h : upT u / u ≤ ε := (div_le_iff₀ hu0).2 hT
    calc (1 + (s - r)) * upT u / u = (1 + (s - r)) * (upT u / u) := by ring
      _ ≤ 2 * s * ε := mul_le_mul hd2 h (div_nonneg hT0 hu0.le) (by linarith)
      _ ≤ (ε * s) * (ε * s) := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ ε * s by linarith)
            (mul_nonneg hε0.le hs0.le)
          linarith
      _ = (ε * s) ^ 2 := by ring
  have hroot : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hrootT : Real.sqrt u ≤ upT u := by
    have h := Real.rpow_le_rpow_of_exponent_le hu1 (show (1 / 2 : ℝ) ≤ 0.9 by norm_num)
    have := Real.rpow_nonneg hu0.le (0.9 : ℝ)
    rw [Real.sqrt_eq_rpow, upT]
    linarith
  have hinv : 1 ≤ ε * Real.sqrt u := by
    have h : 1 * Real.sqrt u ≤ (ε * Real.sqrt u) * Real.sqrt u := by
      rw [one_mul, mul_assoc, Real.mul_self_sqrt hu0.le]
      exact hrootT.trans hT
    exact le_of_mul_le_mul_right h hroot
  have hfr : (1 + (s - r)) / Real.sqrt u ≤ 2 * (ε * s) := by
    rw [div_le_iff₀ hroot]
    calc 1 + (s - r) ≤ 2 * s * 1 := by linarith
      _ ≤ 2 * s * (ε * Real.sqrt u) := mul_le_mul_of_nonneg_left hinv (by linarith)
      _ = 2 * (ε * s) * Real.sqrt u := by ring
  have hsum : 1 + r + Real.log u + legDev u (upT u) (s - r) ≤ 5 * (ε * s) := by
    unfold legDev
    linarith
  calc C * (1 + r + Real.log u + legDev u (upT u) (s - r))
      ≤ C * (5 * (ε * s)) := mul_le_mul_of_nonneg_left hsum hC
    _ ≤ (C + 1) * (5 * (ε * s)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = ε * (5 * (C + 1)) * s := by ring
    _ ≤ η * s := mul_le_mul_of_nonneg_right hεη hs0.le

/-- The dimension of the coefficient spaces, §25.4 [sub:common-path-4]: `r_t + 2 ≤ εu` for
`r_t = tu^{−.0001}`, `t ≤ T`; this uses `T ≤ 32u^{9/10}`. -/
theorem legDim_small (ε : ℝ) (hε : 0 < ε) : ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u t : ℝ, u₀ ≤ u → 0 ≤ t →
    t ≤ upT u → (⌈t * u ^ (-(0.0001 : ℝ))⌉₊ : ℝ) + 2 ≤ ε * u := by
  obtain ⟨u₁, H⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.1 by norm_num)).eventually_ge_atTop (35 / ε))
  refine ⟨max u₁ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun u t hu ht htT => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h35 : 35 ≤ ε * u ^ (0.1 : ℝ) := by
    have h := H u ((le_max_left _ _).trans hu)
    rw [div_le_iff₀ hε] at h
    linarith
  have h9 : 1 ≤ u ^ (0.9 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hx0 : 0 ≤ t * u ^ (-(0.0001 : ℝ)) := mul_nonneg ht (Real.rpow_nonneg hu0.le _)
  have hxt : t * u ^ (-(0.0001 : ℝ)) ≤ t :=
    mul_le_of_le_one_right ht (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num))
  have hceil := Nat.ceil_lt_add_one hx0
  have hsplit : u ^ (0.1 : ℝ) * u ^ (0.9 : ℝ) = u := by
    rw [← Real.rpow_add hu0]
    norm_num
  have h35u : 35 * u ^ (0.9 : ℝ) ≤ ε * u := by
    have h := mul_le_mul_of_nonneg_right h35 (Real.rpow_nonneg hu0.le (0.9 : ℝ))
    rwa [mul_assoc, hsplit] at h
  unfold upT at htT
  linarith

end AndersonEdge
