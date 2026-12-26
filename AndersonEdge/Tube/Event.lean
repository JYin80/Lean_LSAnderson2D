module

public import AndersonEdge.Tube.Forms
public import AndersonEdge.Tube.Four
public import AndersonEdge.Tube.Scale

/-!
# The bad event

The event `{B > u} ∪ {b ‖X‖ > 1/8}` of §73.4 [tube:annulus], its enlargement by translations of
norm at most one, and the probability (73.12) [tube:prob].
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The events of §73.4 [tube:annulus] are open, hence measurable. -/
theorem tubeBad_isOpen (n : ℕ) [NeZero n] (A : ℕ) (lam u β τ : ℝ) :
    IsOpen (tubeBad n A lam u β τ) :=
  (isOpen_lt continuous_const (tubeB_continuous n).1).union
    (isOpen_lt continuous_const (continuous_const.mul (tubeNorm_facts n _ _ _).1))

/-- The term `b C k^{-3/4}` of the Lipschitz bound is at most `1/16` when `b² log k` is small
against `k`, §73.4 [tube:annulus]. -/
private theorem event_lip_small {b k C : ℝ} (hC : 0 < C) (hk : 3 ≤ k)
    (h : b ^ 2 * Real.log k ≤ (1 / (16 * C)) ^ 2 * k) :
    b * (C * k ^ (-(3 / 4) : ℝ)) ≤ 1 / 16 := by
  have hk0 : 0 < k := by linarith
  have h1 : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]; linarith [Real.exp_one_lt_d9]
  have h2 : b ≤ 1 / (16 * C) * Real.sqrt k := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hk0.le]
    nlinarith [sq_nonneg b]
  have h3 : Real.sqrt k * k ^ (-(3 / 4) : ℝ) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk0]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  calc b * (C * k ^ (-(3 / 4) : ℝ)) ≤ 1 / (16 * C) * Real.sqrt k * (C * k ^ (-(3 / 4) : ℝ)) := by
        gcongr
    _ = 1 / 16 * (Real.sqrt k * k ^ (-(3 / 4) : ℝ)) := by field_simp
    _ ≤ 1 / 16 * 1 := by gcongr
    _ = 1 / 16 := mul_one _

/-- Translations of the bad event by vectors of norm at most one lie in the enlarged event, before
(73.12) [tube:prob]. -/
theorem tubeBad_shift (A : ℕ) : ∃ c₀ u₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 < u₀ ∧
    ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange 1 u₀ lam u n →
      ∀ V ∈ tubeBad n A lam u u (1 / 8), ∀ δ : Site n → ℝ, ∑ x, δ x ^ 2 ≤ 1 →
        (fun x => V x + δ x) ∈ tubeBad n A lam u (c₀ * u) (1 / 16) := by
  obtain ⟨C, hC, hB⟩ := tubeB_shift
  obtain ⟨C₁, k₀, hC₁, -, hX⟩ := tubeNorm_lipschitz A (c₁ := 1 / 2) (C₁ := 2) (by norm_num)
  obtain ⟨u₀, hu₀, hs⟩ := tube_scales A (max 3 k₀) (c₀ := (1 / (16 * C₁)) ^ 2) (by positivity)
  refine ⟨C⁻¹, u₀, by positivity, inv_le_one_of_one_le₀ hC, hu₀, ?_⟩
  intro lam u n _ hr V hV δ hδ
  obtain ⟨s1, -, s3, s4, s5, s6, -⟩ := hs lam u n hr
  have hb : 0 ≤ lam * n := by linarith [hr.b_ge]
  simp only [tubeBad, Set.mem_ofPred_eq] at hV ⊢
  rcases hV with hV | hV
  · left
    have h := hB n (fun x => V x + δ x) (fun x => -δ x) (by simpa only [neg_sq] using hδ)
    simp only [add_neg_cancel_right] at h
    rw [inv_mul_lt_iff₀ (by linarith)]
    exact lt_of_lt_of_le hV h
  · right
    have h := hX n _ _ ((le_max_right _ _).trans s1) s3 (by linarith) s5 V fun x => V x + δ x
    have h1 : Real.sqrt (∑ x, (V x - (V x + δ x)) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by simpa only [sub_add_cancel_left, neg_sq] using hδ)
    have h2 := event_lip_small hC₁ ((le_max_left _ _).trans s1) s6
    have h3 := (abs_le.1 h).2
    have h4 : 0 ≤ C₁ * tubeFreq lam n u ^ (-(3 / 4) : ℝ) := by
      have : 0 ≤ tubeFreq lam n u := by linarith [(le_max_left _ _).trans s1]
      positivity
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h4) hb,
      mul_le_mul_of_nonneg_left h3 hb]

/-- The median term `b C log k / √k` of (73.9) [tube:matrix] is at most `1/32` when the constant
`d_*` of the range is small after `C`. -/
private theorem event_median_small {ds u₀ lam u C : ℝ} {n : ℕ} (hC : 0 < C)
    (hd : C * Real.sqrt ds ≤ 1 / 32) (hds1 : ds ≤ 1) (hu₀ : 3 ≤ u₀)
    (hr : TubeRange ds u₀ lam u n) :
    lam * n * (C * (Real.log (tubeFreq lam n u) / Real.sqrt (tubeFreq lam n u))) ≤ 1 / 32 := by
  have hu : 3 ≤ u := hu₀.trans hr.u_ge
  have hu0 : 0 < u := by linarith
  have hb := hr.b_ge
  have hb0 : 0 < lam * n := by linarith
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hl : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]; linarith [Real.exp_one_lt_d9]
  have hbu : lam * n ≤ Real.sqrt u := by
    refine hr.b_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ Real.log u ^ 2 := one_le_pow₀ hl
    nlinarith [mul_le_mul_of_nonneg_right hds1 hsu.le, mul_le_mul_of_nonneg_left this hsu.le]
  have hble := hr.b_le
  unfold tubeFreq
  generalize lam * n = b at hb hb0 hbu hble ⊢
  have hlk : Real.log (b * Real.sqrt u) ≤ Real.log u := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [Real.mul_self_sqrt hu0.le]
  have h1 : b / Real.sqrt (b * Real.sqrt u) * Real.log u ≤ Real.sqrt ds := by
    have e : b / Real.sqrt (b * Real.sqrt u) = Real.sqrt (b / Real.sqrt u) := by
      rw [Real.sqrt_mul hb0.le, Real.sqrt_div hb0.le]
      nth_rewrite 1 [← Real.mul_self_sqrt hb0.le]
      have := Real.sqrt_pos.2 hb0
      have := Real.sqrt_pos.2 hsu
      field_simp
    have e2 : Real.log u = Real.sqrt (Real.log u ^ 2) := (Real.sqrt_sq (by linarith)).symm
    rw [e, e2, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hsu]
    exact (le_div_iff₀ (by positivity)).1 hble
  calc b * (C * (Real.log (b * Real.sqrt u) / Real.sqrt (b * Real.sqrt u)))
      = C * (b / Real.sqrt (b * Real.sqrt u) * Real.log (b * Real.sqrt u)) := by ring
    _ ≤ C * (b / Real.sqrt (b * Real.sqrt u) * Real.log u) := by gcongr
    _ ≤ C * Real.sqrt ds := by gcongr
    _ ≤ 1 / 32 := hd

/-- The range of Theorem 31 [tube:thm] with the constant `d_* ≤ 1` is contained in the range with
the constant one and a smaller threshold. -/
private theorem event_range_one {ds u₀ u₁ lam u : ℝ} {n : ℕ} (h : TubeRange ds u₀ lam u n)
    (hd : ds ≤ 1) (hu : u₁ ≤ u₀) : TubeRange 1 u₁ lam u n where
  lam_pos := h.lam_pos
  u_ge := hu.trans h.u_ge
  u_le := h.u_le
  b_ge := h.b_ge
  b_le := h.b_le.trans (by gcongr)

/-- The square of the distance used in the proof of (73.12) [tube:prob]: with `k = b √u`,
`(k^{3/4} / b)² = u^{3/4} / √b`. -/
private theorem event_dist_sq {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ((b * Real.sqrt u) ^ (3 / 4 : ℝ) / b) ^ 2 = u ^ (3 / 4 : ℝ) / Real.sqrt b := by
  have hk0 : 0 ≤ b * Real.sqrt u := by positivity
  have e1 : ((b * Real.sqrt u) ^ (3 / 4 : ℝ)) ^ 2 = b ^ (3 / 2 : ℝ) * u ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0, Real.mul_rpow hb.le (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
    norm_num
  have e2 : b ^ (3 / 2 : ℝ) * Real.sqrt b = b ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb, ← Real.rpow_natCast]; norm_num
  have h7 : 0 < b ^ (3 / 2 : ℝ) := by positivity
  rw [div_pow, e1, ← e2, mul_div_mul_left _ _ h7.ne']

/-- (73.12) [tube:prob] with `k^{3/2} / b² = u^{3/4} / √b`. The constant `d_*` is chosen after `A`
and before the constants of the bound. -/
theorem tubeBad_prob (A : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ ds c C u₀ : ℝ, 0 < ds ∧ ds ≤ 1 ∧ 0 < c ∧
    0 < C ∧ 1 < u₀ ∧ ∀ (lam u : ℝ) (n : ℕ) [NeZero n], TubeRange ds u₀ lam u n →
      noiseLaw n (tubeBad n A lam u (c₀ * u) (1 / 16)) ≤
        ENNReal.ofReal (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n))) := by
  obtain ⟨cB, CB, hcB, hCB, hB⟩ := tubeB_tail
  obtain ⟨C₂, k₂, hC₂, -, hM⟩ := tube_matrix A (c₁ := 1 / 2) (C₁ := 2) (by norm_num)
  obtain ⟨C₁, k₁, hC₁, -, hX⟩ := tubeNorm_lipschitz A (c₁ := 1 / 2) (C₁ := 2) (by norm_num)
  obtain ⟨u₀, hu₀, hs⟩ := tube_scales A (max 3 (max k₁ k₂)) (c₀ := 1) one_pos
  obtain ⟨ds, hds, hds1, hdsC⟩ : ∃ ds : ℝ, 0 < ds ∧ ds ≤ 1 ∧ C₂ * Real.sqrt ds ≤ 1 / 32 := by
    refine ⟨min 1 ((1 / (32 * C₂)) ^ 2), by positivity, min_le_left _ _, ?_⟩
    calc C₂ * Real.sqrt (min 1 ((1 / (32 * C₂)) ^ 2)) ≤ C₂ * Real.sqrt ((1 / (32 * C₂)) ^ 2) := by
          gcongr; exact min_le_right _ _
      _ = 1 / 32 := by rw [Real.sqrt_sq (by positivity)]; field_simp
  obtain ⟨c, hc, hcle1, hcle2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ cB * c₀ ∧ c ≤ (1 / (32 * C₁)) ^ 2 / 4 :=
    ⟨min (cB * c₀) ((1 / (32 * C₁)) ^ 2 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨ds, c, CB + 2, max 3 u₀, hds, hds1, hc, by positivity, lt_max_of_lt_right hu₀, ?_⟩
  intro lam u n _ hr
  have : IsProbabilityMeasure (noiseLaw n) := Anderson2D.noiseLaw_isProbabilityMeasure
  obtain ⟨s1, -, s3, s4, s5, -, -⟩ := hs lam u n (event_range_one hr hds1 (le_max_right _ _))
  have hu3 : 3 ≤ u := (le_max_left _ _).trans hr.u_ge
  have hu : 0 < u := by linarith
  have hb1 := hr.b_ge
  have hb : 0 < lam * n := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = tubeFreq lam n u := ⟨_, rfl⟩
  rw [← hk] at s1 s3 s4 s5
  have hk3 : 3 ≤ k := (le_max_left _ _).trans s1
  have hk0 : 0 < k := by linarith
  obtain ⟨X, hXd⟩ : ∃ X : (Site n → ℝ) → ℝ,
      ∀ V, X V = tubeNorm (tubeX (tubeSize A k) k (tubeMu n lam u) V) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYu : Y ≤ u := by
    rw [hY, div_le_iff₀ (Real.sqrt_pos.2 hb)]
    have h1 : u ^ (3 / 4 : ℝ) ≤ u := by
      nth_rewrite 2 [← Real.rpow_one u]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : 1 ≤ Real.sqrt (lam * n) := Real.one_le_sqrt.2 hb1
    nlinarith
  have e0 : -c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n) = -(c * Y) := by
    rw [hY, neg_mul, neg_div, mul_div_assoc]
  have p1 : noiseLaw n {V | c₀ * u < tubeB V} ≤ ENNReal.ofReal (CB * Real.exp (-(c * Y))) := by
    refine (hB n (c₀ * u)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr CB * Real.exp ?_
    nlinarith [mul_le_mul hcle1 hYu hY0 (by positivity)]
  -- the second event, by the Gaussian enlargement of `{‖X‖ ≤ C₂ log k / √k}`
  have p2 : noiseLaw n {V | 1 / 16 < lam * n * X V} ≤
      ENNReal.ofReal (2 * Real.exp (-(c * Y))) := by
    obtain ⟨G, hGd⟩ : ∃ G : Set (Site n → ℝ),
        G = {V | X V ≤ C₂ * (Real.log k / Real.sqrt k)} := ⟨_, rfl⟩
    have hG : 1 / 2 ≤ Anderson2D.Grid.stdGauss (Site n) G := by
      have h1 := hM n k (tubeMu n lam u) (((le_max_right _ _).trans (le_max_right _ _)).trans s1)
        s3 (by linarith) s5
      simp only [← hXd] at h1
      have h2 : (1 : ENNReal) ≤
          noiseLaw n G + noiseLaw n {V | C₂ * (Real.log k / Real.sqrt k) < X V} := by
        rw [← measure_univ (μ := noiseLaw n), hGd]
        refine (measure_mono fun V _ => ?_).trans (measure_union_le _ _)
        exact le_or_gt (X V) _
      have h3 : noiseLaw n {V | C₂ * (Real.log k / Real.sqrt k) < X V} ≤ 1 / 2 := by
        refine h1.trans ?_
        rw [show (1 / 2 : ENNReal) = ENNReal.ofReal (2⁻¹) by
          rw [ENNReal.ofReal_inv_of_pos two_pos]; simp]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr; linarith
      have h4 : (1 : ENNReal) ≤ noiseLaw n G + 1 / 2 := h2.trans (by gcongr)
      have h5 : (1 : ENNReal) - 1 / 2 ≤ noiseLaw n G := tsub_le_iff_right.2 h4
      rwa [one_div, ENNReal.one_sub_inv_two, ← one_div] at h5
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (32 * C₁) * (k ^ (3 / 4 : ℝ) / (lam * n)) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have hsub : {V | 1 / 16 < lam * n * X V} ⊆
        {x | t < Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' G)} := by
      intro V hV
      by_contra hcon
      simp only [Set.mem_ofPred_eq, not_lt] at hcon hV
      have hGne : (WithLp.toLp 2 '' G).Nonempty := by
        refine Set.Nonempty.image _
          (nonempty_of_measure_ne_zero (μ := Anderson2D.Grid.stdGauss (Site n)) ?_)
        exact (lt_of_lt_of_le (by simp) hG).ne'
      -- a point of `G` almost at the distance
      have hcl : ∀ ε > (0 : ℝ), X V ≤ C₂ * (Real.log k / Real.sqrt k) +
          C₁ * k ^ (-(3 / 4) : ℝ) * (t + ε) := by
        intro ε hε
        obtain ⟨_, ⟨W, hW, rfl⟩, hd⟩ := (Metric.infDist_lt_iff hGne).1
          (lt_of_le_of_lt hcon (by linarith : t < t + ε))
        have h1 := hX n k (tubeMu n lam u) (((le_max_left _ _).trans (le_max_right _ _)).trans s1)
          s3 (by linarith) s5 V W
        rw [EuclideanSpace.dist_eq] at hd
        simp only [Real.dist_eq, sq_abs] at hd
        simp only [← hXd] at h1
        have h2 := (abs_le.1 h1).2
        have h3 : C₁ * k ^ (-(3 / 4) : ℝ) * Real.sqrt (∑ x, (V x - W x) ^ 2) ≤
            C₁ * k ^ (-(3 / 4) : ℝ) * (t + ε) := by gcongr
        rw [hGd] at hW
        have h4 : X W ≤ C₂ * (Real.log k / Real.sqrt k) := hW
        linarith
      have hcl' : X V ≤ C₂ * (Real.log k / Real.sqrt k) + C₁ * k ^ (-(3 / 4) : ℝ) * t := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hq : 0 < C₁ * k ^ (-(3 / 4) : ℝ) := by positivity
        have := hcl (ε / (C₁ * k ^ (-(3 / 4) : ℝ))) (by positivity)
        rw [mul_add, mul_div_cancel₀ _ hq.ne'] at this
        linarith
      have h5 := event_median_small hC₂ hdsC hds1 (le_max_left _ _) hr
      rw [← hk] at h5
      have h6 : lam * n * (C₁ * k ^ (-(3 / 4) : ℝ) * t) = 1 / 32 := by
        have : k ^ (-(3 / 4) : ℝ) * k ^ (3 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add hk0]; norm_num
        rw [ht]
        generalize lam * n = b at hb ⊢
        calc _ = (k ^ (-(3 / 4) : ℝ) * k ^ (3 / 4 : ℝ)) * (1 / 32) := by
              have := hb.ne'
              field_simp
          _ = 1 / 32 := by rw [this, one_mul]
      have h7 := mul_le_mul_of_nonneg_left hcl' hb.le
      rw [mul_add, h6] at h7
      linarith
    refine (measure_mono hsub).trans ((gaussDist_tail_le G hG ht0).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have h2 : 0 ≤ 2 * Real.log 2 := by have := Real.log_pos one_lt_two; positivity
    have hsq := Real.sq_sqrt h2
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.sqrt (2 * Real.log 2) := ⟨_, rfl⟩
    rw [← hm] at hsq ⊢
    have hm0 : 0 ≤ m := by rw [hm]; exact Real.sqrt_nonneg _
    have h3 : t ^ 2 / 2 - m ^ 2 ≤ max (t - m) 0 ^ 2 := by
      rcases le_total (t - m) 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith [sq_nonneg (t - 2 * m)]
    have h4 : t ^ 2 = (1 / (32 * C₁)) ^ 2 * Y := by
      rw [ht, mul_pow, hk, tubeFreq, event_dist_sq hb hu, hY]
    calc Real.exp (-(max (t - m) 0 ^ 2 / 2)) ≤ Real.exp (Real.log 2 + -(c * Y)) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_right hcle2 hY0]
      _ = 2 * Real.exp (-(c * Y)) := by rw [Real.exp_add, Real.exp_log two_pos]
  have hsplit : tubeBad n A lam u (c₀ * u) (1 / 16) =
      {V | c₀ * u < tubeB V} ∪ {V | 1 / 16 < lam * n * X V} := by
    simp only [tubeBad, ← hk, ← hXd, Set.ofPred_or]
  rw [hsplit, e0]
  refine (measure_union_le _ _).trans ((add_le_add p1 p2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end AndersonEdge
