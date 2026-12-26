module

public import AndersonEdge.Cumul.Variance
public import AndersonEdge.Cumul.Window

/-!
# Theorem 33 and the count of Theorem 34

(74.1) [pow:count], its limit, the second moment of the normalized count, and the first clause of
Theorem 34 [up:thm]; then the two endpoints from the bounds (74.4) [flow:radius] and (74.3)
[up:radius] on small radii.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Scales -/

/-- `γ = (1 + log s)/s` of Theorem 33 [pow:main] tends to zero as `s → ∞`. -/
private theorem gamma_tendsto : Filter.Tendsto widthGamma Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun s : ℝ => 1 / s) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h2 : Filter.Tendsto (fun s : ℝ => Real.log s / s) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun s => ?_
  rw [widthGamma, add_div]

/-- `γ ≥ 1/s` for `s ≥ 1`. -/
private theorem inv_le_gamma {s : ℝ} (hs : 1 ≤ s) : 1 / s ≤ widthGamma s := by
  rw [widthGamma]
  have := Real.log_nonneg hs
  gcongr
  linarith

/-- The error `e^{-c√s} / w` of the subtraction of endpoints, §74 [pow:sec], is small when
`w ≥ C_B γ^{1/4}`. -/
private theorem error_small {c C CB ε : ℝ} (hc : 0 < c) (hCB : 0 < CB) (hC : 0 < C) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s w : ℝ, s₀ ≤ s → 0 < w → CB * widthGamma s ^ (1 / 4 : ℝ) ≤ w →
      C * Real.exp (-(c * Real.sqrt s)) / w ≤ ε := by
  have h1 : Filter.Tendsto (fun s : ℝ => Real.sqrt s ^ (1 : ℝ) * Real.exp (-c * Real.sqrt s))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp Real.tendsto_sqrt_atTop
  obtain ⟨s₀, h2⟩ := Filter.eventually_atTop.1
    (h1.eventually (ge_mem_nhds (show (0 : ℝ) < ε * CB / C by positivity)))
  refine ⟨max s₀ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun s w hs hw hwg => ?_⟩
  have hs0 := (le_max_left _ _).trans hs
  have hs1 : (1 : ℝ) ≤ s := by linarith [(le_max_right s₀ 2).trans hs]
  have hsp : 0 < s := by linarith
  have h3 := h2 s hs0
  rw [Real.rpow_one, neg_mul] at h3
  -- `γ^{1/4} ≥ 1/√s`.
  have h4 : 1 / Real.sqrt s ≤ widthGamma s ^ (1 / 4 : ℝ) := by
    have h5 : (1 / s) ^ (1 / 2 : ℝ) ≤ (1 / s) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hsp).2 hs1) (by norm_num)
    have h6 : (1 / s) ^ (1 / 4 : ℝ) ≤ widthGamma s ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (inv_le_gamma hs1) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one] at h5
    exact h5.trans h6
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hsp
  have h7 : CB / Real.sqrt s ≤ w := by
    refine le_trans ?_ hwg
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h4 hCB.le
  rw [div_le_iff₀ hw]
  rw [le_div_iff₀ hC] at h3
  have h8 : ε * (CB / Real.sqrt s) ≤ ε * w := mul_le_mul_of_nonneg_left h7 hε.le
  refine le_trans ?_ h8
  rw [mul_div_assoc', le_div_iff₀ hsq]
  nlinarith

/-- `λ ≤ e^{-2πs}` for `s ≤ c_λ`, §74 [pow:sec]. -/
private theorem lam_le_exp {lam s : ℝ} (hl : 0 < lam) (hs : s ≤ edgeShift lam) :
    lam ≤ Real.exp (-(2 * Real.pi * s)) := by
  rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow] at hs
  rw [← Real.log_le_iff_le_exp hl]
  have : 1 / (4 * Real.pi) * -(((2 : ℕ) : ℝ) * Real.log lam) =
      -(Real.log lam) / (2 * Real.pi) := by push_cast; field_simp; ring
  rw [this, le_div_iff₀ (by positivity)] at hs
  linarith

/-- `λ/w` is small when `w ≥ C_B γ^{1/4}`; its square is the size `h²/w² = o(1)` of the variance,
§74 [pow:sec]. -/
private theorem lam_div_small {CB ε : ℝ} (hCB : 0 < CB) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ lam δ w : ℝ, 0 < lam → 0 ≤ δ → s₀ ≤ edgeShift lam - δ / lam ^ 2 → 0 < w →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ w → lam / w ≤ ε := by
  obtain ⟨s₀, hs₀, h1⟩ := error_small (c := 2 * Real.pi) (C := 1) (by positivity) hCB one_pos hε
  refine ⟨s₀, hs₀, fun lam δ w hl hδ hs hw hwg => ?_⟩
  have h2 := h1 _ w hs hw hwg
  have hsc : edgeShift lam - δ / lam ^ 2 ≤ edgeShift lam := by
    have : 0 ≤ δ / lam ^ 2 := by positivity
    linarith
  have h3 : lam ≤ 1 * Real.exp (-(2 * Real.pi * Real.sqrt (edgeShift lam - δ / lam ^ 2))) := by
    rw [one_mul]
    refine (lam_le_exp hl hsc).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have : Real.sqrt (edgeShift lam - δ / lam ^ 2) ≤ edgeShift lam - δ / lam ^ 2 :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    gcongr
  exact (div_le_div_of_nonneg_right h3 hw.le).trans h2

/-- The variance after normalization, §74 [pow:sec]: `4/(l²λ⁴w²) ≤ 4λ²/w²` for `l ≥ λ⁻³`. -/
private theorem variance_size {l : ℕ} [NeZero l] {lam w ε : ℝ} (hl : 0 < lam) (hw : 0 < w)
    (hL : lam ^ (-3 : ℤ) ≤ (l : ℝ)) (h : lam / w ≤ Real.sqrt (ε / 4)) (hε : 0 < ε) :
    4 / ((l : ℝ) ^ 2 * lam ^ 4 * w ^ 2) ≤ ε := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (NeZero.pos l)
  have h1 : (lam / w) ^ 2 ≤ ε / 4 := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ ε / 4 by positivity)]
    exact pow_le_pow_left₀ (by positivity) h 2
  have h2 : 1 ≤ (l : ℝ) * lam ^ 3 := by
    have : lam ^ (-3 : ℤ) * lam ^ 3 = 1 := by
      rw [zpow_neg, zpow_ofNat]; exact inv_mul_cancel₀ (by positivity)
    rw [← this]; gcongr
  have h3 : 1 ≤ ((l : ℝ) * lam ^ 3) ^ 2 := one_le_pow₀ h2
  rw [div_pow, div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  calc (4 : ℝ) ≤ 4 * ((l : ℝ) * lam ^ 3) ^ 2 := by linarith
    _ = 4 * lam ^ 2 * ((l : ℝ) ^ 2 * lam ^ 4) := by ring
    _ ≤ 4 * (ε / 4 * w ^ 2) * ((l : ℝ) ^ 2 * lam ^ 4) := by gcongr
    _ = _ := by ring

/-! ### The count -/

/-- The ratio of (74.1) [pow:count] tends to `1/(4π)`, for every constant `C_B`. The hypothesis
`w/γ^{1/4} → ∞` of Theorem 33 [pow:main] is not needed. -/
theorem width_limit {B CB ε : ℝ} (hB : 0 < B) (hCB : 0 < CB) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        |(X.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal /
          (lam ^ 2 * (volume J).toReal) - 1 / (4 * Real.pi)| ≤ ε := by
  obtain ⟨ρ, hρ, -⟩ := edgeDensity_unique
  obtain ⟨c, hc, h1⟩ := window_mean
  obtain ⟨C, s₁, hC, hs₁, h1⟩ := h1 B hB
  obtain ⟨s₂, hs₂, h2⟩ := density_average hρ hB (half_pos hε)
  obtain ⟨s₃, hs₃, h3⟩ := error_small hc hCB hC (half_pos hε)
  refine ⟨max s₁ (max s₂ s₃), hs₁.trans_le (le_max_left _ _), ?_⟩
  intro lam δ hl hl1 hδ hs sg hsg J hJB hJ hv hw X hX
  have e1 := (le_max_left _ _).trans hs
  have e2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have e3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  obtain ⟨a, b, -, hab, -, -, -, hvol⟩ := exists_ends hJB hJ hv
  have hw0 : 0 < (volume J).toReal := by rw [hvol]; linarith
  have k1 := h1 ρ hρ lam δ hl hl1 hδ e1 sg hsg J hJB hJ hv X hX
  have k2 := h2 _ e2 J hJB hJ hv
  have k3 := h3 _ _ e3 hw0 hw
  refine (abs_sub_le _ _ _).trans ((add_le_add (k1.trans k3) k2).trans_eq (add_halves ε))

/-- (74.1) [pow:count] of Theorem 33 [pow:main], for every constant `C_B`, on tori of either parity
and on the plane, for both signs. -/
theorem width_count {B CB : ℝ} (hB : 0 < B) (hCB : 0 < CB) :
    ∃ a₁ a₂ s₀ : ℝ, 0 < a₁ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        ENNReal.ofReal (a₁ * lam ^ 2) * volume J ≤
          X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ∧
        X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ≤
          ENNReal.ofReal (a₂ * lam ^ 2) * volume J := by
  have hp : (0 : ℝ) < 1 / (8 * Real.pi) := by positivity
  obtain ⟨s₀, hs₀, h1⟩ := width_limit hB hCB hp
  refine ⟨1 / (8 * Real.pi), 1 / (2 * Real.pi), s₀, hp, hs₀, ?_⟩
  intro lam δ hl hl1 hδ hs sg hsg J hJB hJ hv hw X hX
  obtain ⟨a, b, -, hab, -, -, hJ', hvol⟩ := exists_ends hJB hJ hv
  have hw0 : 0 < (volume J).toReal := by rw [hvol]; linarith
  have hfin : volume J ≠ ∞ := fun h => by simp [h] at hw0
  have k := abs_le.1 (h1 lam δ hl hl1 hδ hs sg hsg J hJB hJ hv hw X hX)
  have ht : X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ≠ ∞ :=
    ((X.total_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  set T := X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1)
  have hd : 0 < lam ^ 2 * (volume J).toReal := by positivity
  have e1 : 1 / (4 * Real.pi) = 2 * (1 / (8 * Real.pi)) := by field_simp; norm_num
  have e2 : 1 / (2 * Real.pi) = 4 * (1 / (8 * Real.pi)) := by field_simp; norm_num
  rw [e1] at k
  have k1 : 1 / (8 * Real.pi) ≤ T.toReal / (lam ^ 2 * (volume J).toReal) := by linarith [k.1]
  have k2 : T.toReal / (lam ^ 2 * (volume J).toReal) ≤ 1 / (2 * Real.pi) := by
    rw [e2]; linarith [k.2]
  rw [le_div_iff₀ hd] at k1
  rw [div_le_iff₀ hd] at k2
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- The normalized count minus its mean tends to zero in `L²`, Theorem 33 [pow:main], uniformly in
the side `l ≥ λ⁻³`, for every constant `C_B`. -/
theorem width_variance {B CB ε : ℝ} (hB : 0 < B) (hCB : 0 < CB) (hε : 0 < ε) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      ∀ (l : ℕ) [NeZero l], lam ^ (-3 : ℤ) ≤ (l : ℝ) →
        ∫⁻ ω, ENNReal.ofReal ((normCount l lam (volume J).toReal (freeWindow sg lam δ J) ω -
          ∫ ω', normCount l lam (volume J).toReal (freeWindow sg lam δ J) ω' ∂noiseLaw l) ^ 2)
          ∂noiseLaw l ≤ ENNReal.ofReal ε := by
  obtain ⟨s₀, hs₀, h1⟩ := lam_div_small hCB (Real.sqrt_pos.2 (show 0 < ε / 4 by positivity))
  refine ⟨s₀, hs₀, ?_⟩
  intro lam δ hl hl1 hδ hs sg hsg J hJB hJ hv hw l _ hL
  obtain ⟨a, b, -, hab, -, -, -, hvol⟩ := exists_ends hJB hJ hv
  have hw0 : 0 < (volume J).toReal := by rw [hvol]; linarith
  exact (normCount_second hl hw0 ((freeWindow_coord hsg hl J).2 hJ)).1.trans
    (ENNReal.ofReal_le_ofReal (variance_size hl hw0 hL (h1 lam δ _ hl hδ hs hw0 hw) hε))

/-- The first clause of Theorem 34 [up:thm]: the count on a fixed window in `L²` on tori of either
parity, and the mean on the plane, for both signs. -/
theorem core_count {J : Set ℝ} (hJ : J.OrdConnected) (hb : Bornology.IsBounded J)
    (hv : 0 < volume J) {ε : ℝ} (hε : 0 < ε) : ∃ s₀ : ℝ, ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg →
      (∀ (l : ℕ) [NeZero l], lam ^ (-3 : ℤ) ≤ (l : ℝ) → ∫⁻ ω, ENNReal.ofReal
        ((normCount l lam 1 (freeWindow sg lam δ J) ω - (volume J).toReal / (4 * Real.pi)) ^ 2)
          ∂noiseLaw l ≤ ENNReal.ofReal ε) ∧
      |(Space.plane.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal / lam ^ 2 -
        (volume J).toReal / (4 * Real.pi)| ≤ ε := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hb
  have hB : (0 : ℝ) < max r 1 := lt_max_of_lt_right one_pos
  have hJB : J ⊆ Set.Icc (-(max r 1)) (max r 1) := by
    refine hr.trans ?_
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    exact Set.Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)
  obtain ⟨a, b, -, hab, -, -, hJ', hvol⟩ := exists_ends hJB hJ hv
  have hw0 : 0 < (volume J).toReal := by rw [hvol]; linarith
  set w := (volume J).toReal with hwd
  -- The width condition with `C_B = 1` holds for large `s`.
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.1 ((gamma_tendsto.rpow_const
    (Or.inr (show (0 : ℝ) ≤ 1 / 4 by norm_num))).eventually (ge_mem_nhds
      (show (0 : ℝ) ^ (1 / 4 : ℝ) < w by rw [Real.zero_rpow (by norm_num)]; exact hw0)))
  set ε' := min (ε / w) (Real.sqrt (ε / 2) / w) with hε'
  have hε0 : 0 < ε' := lt_min (by positivity) (by positivity)
  obtain ⟨s₂, hs₂, h2⟩ := width_limit (B := max r 1) (CB := 1) hB one_pos hε0
  obtain ⟨s₃, -, h3⟩ := lam_div_small (CB := 1) one_pos
    (show 0 < Real.sqrt (ε / 2 / 4) / w by positivity)
  refine ⟨max s₁ (max s₂ s₃), ?_⟩
  intro lam δ hl hl1 hδ hs sg hsg
  have e1 := hs₁ _ ((le_max_left _ _).trans hs)
  have e2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have e3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hg : 1 * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ w := by
    rw [one_mul]; exact e1
  have key := h2 lam δ hl hl1 hδ e2 sg hsg J hJB hJ hv hg
  have hlim : ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
      |(X.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal / lam ^ 2 -
        w / (4 * Real.pi)| ≤ w * ε' := fun X hX => by
    have k := mul_le_mul_of_nonneg_left (key X hX) hw0.le
    rw [← abs_of_pos hw0, ← abs_mul, abs_of_pos hw0] at k
    refine le_trans (le_of_eq (congrArg abs ?_)) k
    rw [← hwd]
    field_simp
  refine ⟨fun l _ hL => ?_, ?_⟩
  · refine ((normCount_second hl one_pos ((freeWindow_coord hsg hl J).2 hJ)).2 _).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have k1 := hlim (Space.torus l (NeZero.pos l)) hL
    rw [(normCount_mean hl one_pos ((freeWindow_coord hsg hl J).2 hJ)).2, mul_one]
    have k2 : (((Space.torus l (NeZero.pos l)).total (invDisorder lam) (freeWindow sg lam δ J)
        fun _ => 1).toReal / lam ^ 2 - w / (4 * Real.pi)) ^ 2 ≤ ε / 2 := by
      have k3 : w * ε' ≤ Real.sqrt (ε / 2) := by
        rw [← le_div_iff₀' hw0]; exact min_le_right _ _
      rw [← sq_abs, ← Real.sq_sqrt (show (0 : ℝ) ≤ ε / 2 by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (k1.trans k3) 2
    have k4 : 4 / ((l : ℝ) ^ 2 * lam ^ 4 * 1 ^ 2) ≤ ε / 2 := by
      refine variance_size hl one_pos hL ?_ (half_pos hε)
      rw [div_one]
      exact (div_le_div_iff_of_pos_right hw0).1 (h3 lam δ w hl hδ e3 hw0 hg)
    linarith
  · exact (hlim Space.plane trivial).trans (by
      rw [← le_div_iff₀' hw0]; exact min_le_left _ _)

/-! ### The endpoints from the bounds on small radii -/

/-- (74.4) [flow:radius] of Corollary 35 [flow:main], with the order of the constants of
`WidthTarget`: `C_B` is chosen here. -/
def WidthRadius : Prop :=
  ∀ B > (0 : ℝ), ∃ CB > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ κ s₀ : ℝ, 0 < κ ∧ 1 < s₀ ∧
    ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ → s₀ ≤ edgeShift lam - δ / lam ^ 2 →
      ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B, J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) → ∀ R : ℝ, 0 ≤ R →
        R ≤ κ * (Real.sqrt (edgeShift lam - δ / lam ^ 2) / lam) *
          ((volume J).toReal / widthGamma (edgeShift lam - δ / lam ^ 2)) ^ (1 / 6 : ℝ) →
          X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
            ENNReal.ofReal (ε * lam ^ 2) * volume J

/-- (74.3) [up:radius] of Theorem 34 [up:thm], as in `CoreTarget`. -/
def CoreRadius : Prop :=
  ∀ J : Set ℝ, J.OrdConnected → Bornology.IsBounded J → 0 < volume J →
    ∃ CJ s₀ : ℝ, 0 < CJ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ R : ℝ, 1 ≤ R →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
          ENNReal.ofReal (CJ * lam ^ 2 *
            (lam * R / Real.sqrt (edgeShift lam - δ / lam ^ 2)) ^ (2 / 3 : ℝ))

/-- Theorem 33 [pow:main] with Corollary 35 [flow:main] from (74.4) [flow:radius]. -/
theorem width_of_radius (h : WidthRadius) : WidthTarget := by
  intro B hB
  obtain ⟨CB, hCB, hR⟩ := h B hB
  refine ⟨CB, hCB, width_count hB hCB, fun ε hε => ?_⟩
  obtain ⟨κ, s₁, hκ, hs₁, h1⟩ := hR ε hε
  obtain ⟨s₂, hs₂, h2⟩ := width_limit hB hCB hε
  obtain ⟨s₃, hs₃, h3⟩ := width_variance hB hCB hε
  refine ⟨CB, κ, max s₁ (max s₂ s₃), hκ, hs₁.trans_le (le_max_left _ _), ?_⟩
  intro lam δ hl hl1 hδ hs sg hsg J hJB hJ hv hw
  have e1 := (le_max_left _ _).trans hs
  have e2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have e3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  exact ⟨fun X hX => ⟨fun _ => h2 lam δ hl hl1 hδ e2 sg hsg J hJB hJ hv hw X hX,
    fun R hR0 hR1 => h1 lam δ hl hl1 hδ e1 sg hsg J hJB hJ hv hw X hX R hR0 hR1⟩,
    fun l _ hL => h3 lam δ hl hl1 hδ e3 sg hsg J hJB hJ hv hw l hL⟩

/-- Theorem 34 [up:thm] from (74.3) [up:radius]. -/
theorem core_of_radius (h : CoreRadius) : CoreTarget := by
  intro J hJ hb hv
  exact ⟨fun ε hε => core_count hJ hb hv hε, h J hJ hb hv⟩

end AndersonEdge
