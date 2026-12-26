module

public import AndersonEdge.Centers.Scales
public import AndersonEdge.Density.FlowRate
public import AndersonEdge.Density.ShiftLaw
public import AndersonEdge.Lower.ScheduleReturns
public import AndersonEdge.Lower.Volume

/-!
# The rows of the density comparison

§39 [sec:determinant]: the order `L ≪ i ≪ H₀ ≪ J₀ ≪ R` of (30.2) [eq:D3] and (30.3) [eq:D4] in the
form
in which the change of measure, the density of the shifts and the unions over the prospective sites
read it. All constants are fixed before the size `u`.
-/

@[expose] public section

open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The rows of §39 [sec:determinant] for `ν` kept labels: `σ` against the times `ρ` and the bound
`Λ`,
and the total loss of the change of measure, of the interval, of the derivative of `x` and of the
Gaussian tail, which is at most two. -/
structure LossRow (ν : ℕ) (σ R s ρ Λ W : ℝ) : Prop where
  /-- The deviation. -/
  dev : 0 < σ ∧ 2 * σ ≤ ρ
  /-- The bounds. -/
  bds : 0 ≤ Λ ∧ 0 ≤ W ∧ ρ * Λ < 1 ∧ 4 * (ρ * Λ) ≤ √σ
  /-- The tail. -/
  tail : 0 < 1 - 2 * ν * Real.exp (-(σ ^ 3 * Real.exp (40 * R) / 8))
  /-- The total loss. -/
  loss : Real.exp (rateBd s ρ Λ W) ^ ν * ((1 + √σ) / (1 - ρ * Λ)) ^ ν ≤
    2 * (1 - 2 * ν * Real.exp (-(σ ^ 3 * Real.exp (40 * R) / 8)))

/-- One bound `Λ = e^{2H₀}` for the powers `U^C`, for `log n`, and for `√M'u²` in the literal case,
§39.1 [inw:33.1]. -/
def cellBd (u : ℝ) : ℝ := Real.exp (2 * sizeCut u)

/-- The range `|t| ≤ 3σ` of the times of the flows, §39 [sec:determinant]. -/
def flowTime (u : ℝ) : ℝ := 3 * varDev u

/-- The order `q = ⌈U²⌉` of the moments in §39.1 [inw:33.1]. -/
def momOrd (u : ℝ) : ℕ := ⌈precU u ^ 2⌉₊

/-- The bound of `|Z'·b_z|` along the curves, `e√q(1 + 2ρ)Λ`, §39.1 [inw:33.1]. -/
def curveBd (u : ℝ) : ℝ := Real.exp 1 * √(momOrd u) * ((1 + 2 * flowTime u) * cellBd u)

/-! ### The order of the scales -/

/-- The order of the scales (30.2) [eq:D3], (30.3) [eq:D4] with a constant `K ≥ 1`: for `a ≤ K` and
large `u`, `a ≤ u`, `a log u ≤ L`, `aL ≤ i`, `ai ≤ H₀`, `aH₀ ≤ J₀` and `aJ₀ ≤ t₀ ≤ u`. -/
private theorem rows_order (K : ℝ) (hK : 1 ≤ K) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    1 ≤ Real.log u ∧ ordScale u numOrd ≤ u ∧ ∀ a : ℝ, a ≤ K → a ≤ u ∧
      a * Real.log u ≤ listCost u ∧ a * listCost u ≤ insertTime u ∧
        a * insertTime u ≤ sizeCut u ∧ a * sizeCut u ≤ varCost u ∧
          a * varCost u ≤ ordScale u numOrd := by
  obtain ⟨v, hv⟩ := log_pow_absorb (C := K) (η := 1) (g := 1 / 10 ^ 11) 1 one_pos (by norm_num)
  refine ⟨max (max v (Real.exp 1)) (max 2 K), (le_max_left _ _).trans (le_max_right _ _),
    fun u hu => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hu
  have hu0 : 0 < u := by linarith
  have hl : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 h2
  have htop : ordScale u numOrd = u ^ (1 - 4 / 1000000 : ℝ) := by
    rw [(schedule_exponents hu0).2.2.1]
    unfold scaleD
    rw [← Real.rpow_mul hu0.le, ← Real.rpow_one_add' hu0.le (by norm_num)]
    norm_num
  have key : ∀ x y : ℝ, 1 / 10 ^ 11 ≤ y - x → ∀ a ≤ K, a * u ^ x ≤ u ^ y := by
    intro x y hxy a ha
    have k1 := hv u h1 x y hxy
    rw [pow_one, one_mul] at k1
    have hp : 0 ≤ u ^ x := Real.rpow_nonneg hu0.le _
    calc a * u ^ x ≤ K * u ^ x := mul_le_mul_of_nonneg_right ha hp
      _ ≤ K * Real.log u * u ^ x :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hl) hp
      _ ≤ _ := k1
  refine ⟨hl, ?_, fun a ha => ⟨ha.trans h4, ?_, key _ _ (by norm_num [fineExp]) a ha,
    key _ _ (by norm_num [fineExp]) a ha, key _ _ (by norm_num [fineExp]) a ha, ?_⟩⟩
  · rw [htop]
    calc u ^ (1 - 4 / 1000000 : ℝ) ≤ u ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = u := Real.rpow_one u
  · have k1 := hv u h1 0 (2 * fineExp) (by norm_num [fineExp])
    rw [pow_one, one_mul, Real.rpow_zero, mul_one] at k1
    exact (mul_le_mul_of_nonneg_right ha (by linarith)).trans k1
  · rw [htop]
    exact key _ _ (by norm_num [fineExp]) a ha

/-- `R_s ≥ θt₀/1000`, since `a_st_s = t₀D^{0.00002s}`, (30.3) [eq:D4]. -/
private theorem rows_rate {u θ : ℝ} (hu : 1 ≤ u) (hθ : 0 ≤ θ) (r : ℕ) :
    θ * ordScale u numOrd / 1000 ≤ testRate u θ r := by
  have hu0 : 0 < u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  have hD0 : 0 < scaleD u := by linarith
  have ht : 0 ≤ ordScale u numOrd := Real.rpow_nonneg hD0.le _
  have e : testRate u θ r = θ * ordScale u numOrd * scaleD u ^ (2 / 100000 * (r : ℝ)) / 1000 := by
    unfold testRate lateSlope lateScale
    have : (2 / 100000 * (r : ℝ)) = -(4 / 100000 * (r : ℝ)) + 6 / 100000 * (r : ℝ) := by ring
    rw [this, Real.rpow_add hD0]
    ring
  rw [e]
  have h1 : 1 ≤ scaleD u ^ (2 / 100000 * (r : ℝ)) := Real.one_le_rpow hD (by positivity)
  have := le_mul_of_one_le_right (mul_nonneg hθ ht) h1
  linarith

/-- `√σ = e^{−J₀/2}`, (30.2) [eq:D3]. -/
private theorem rows_root (u : ℝ) : √(varDev u) = Real.exp (-varCost u / 2) :=
  (Real.exp_half _).symm

/-- A constant `c ≤ u` is absorbed by `log u` in the exponent. -/
private theorem rows_absorb {u c x y : ℝ} (hu : 0 < u) (hc : c ≤ u) (h : Real.log u + x ≤ y) :
    c * Real.exp x ≤ Real.exp y := by
  calc c * Real.exp x ≤ u * Real.exp x := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = Real.exp (Real.log u + x) := by rw [Real.exp_add, Real.exp_log hu]
    _ ≤ _ := Real.exp_le_exp.2 h

/-- `h√M' ≤ u` at the times `t ≥ 1`, §36.1 [inw:30.1]. -/
private theorem rows_late {u h t : ℝ} (hu : 2 ≤ u) (hh : 0 < h) (ht : 1 ≤ t) :
    √(lateM u h t) * h ≤ u := by
  have k1 : Real.exp (-t) ≤ 1 / 2 := by
    have a1 := Real.exp_neg_one_lt_d9
    have a2 : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have k2 : lateM u h t ≤ (u / h) ^ 2 := by
    unfold lateM
    rw [div_le_iff₀ (mul_pos hh2 (by linarith)), div_pow]
    have e : u ^ 2 / h ^ 2 * (h ^ 2 * (1 - Real.exp (-t))) = u ^ 2 * (1 - Real.exp (-t)) := by
      field_simp
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1 / 2 - Real.exp (-t) by linarith)]
  have k3 : √(lateM u h t) ≤ u / h := Real.sqrt_le_iff.2 ⟨by positivity, k2⟩
  rwa [le_div_iff₀ hh] at k3

/-- `hN ≤ ue^{240bL}` for `−B ≤ b`, §36.1 [inw:30.1]. -/
private theorem rows_side {B b u h t : ℝ} (hu : 2 ≤ u) (hh : 0 < h) (ht : 1 ≤ t)
    (hL : 0 ≤ listCost u) (hb : -B ≤ b) :
    h * (locN B u h t : ℝ) ≤ Real.exp (Real.log u + 240 * (b * listCost u)) := by
  have hU : precU u ^ (-(24 * B)) ≤ Real.exp (240 * (b * listCost u)) := by
    unfold precU
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hb hL
    linarith
  have hU0 : 0 ≤ precU u ^ (-(24 * B)) := Real.rpow_nonneg (Real.exp_pos _).le _
  calc h * (locN B u h t : ℝ) ≤ h * (√(lateM u h t) * precU u ^ (-(24 * B))) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (Real.sqrt_nonneg _) hU0)) hh.le
    _ = √(lateM u h t) * h * precU u ^ (-(24 * B)) := by ring
    _ ≤ u * Real.exp (240 * (b * listCost u)) :=
        mul_le_mul (rows_late hu hh ht) hU hU0 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by linarith)]

/-- The number of the sites, from (30.1) [eq:realvolume]: `10T − log u − 1 ≤ log l²` and
`log l² ≤ u/2 + 1`. -/
private theorem rows_sites {J cs : ℝ} (hJ : 1 ≤ J) (hcs : 0 < cs)
    (hJcs : (11 + 2 * J) * cs ≤ 1 / 2) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (u T M d : ℝ) (l : ℕ), u₀ ≤ u →
      HostParams cs J (1 / 2) u T M d l →
        Real.exp (10 * (cs * u) - Real.log u - 1) ≤ (l : ℝ) ^ 2 ∧
          (l : ℝ) ^ 2 ≤ Real.exp (u / 2 + 1) := by
  have hJc : J * cs ≤ Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨v, hv⟩ := volumeRows_eventually hcs hJ hJc (η := 1 / 2) (by norm_num) le_rfl
  refine ⟨max (max v 2) (2 / cs), (le_max_right _ _).trans (le_max_left _ _),
    fun u T M d l hu h => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu
  have V := hv u T M d l h1 h
  have hT := h.time
  have hT2 : 2 ≤ T := by
    rw [div_le_iff₀ hcs] at h3
    linarith
  have hM : 0 ≤ Real.log M := Real.log_nonneg h.mass_gt.le
  have hmesh := h.mesh
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  obtain ⟨a1, a2⟩ := abs_le.1 V.volume
  have a3 := V.volume_ge
  have hl : 0 < (l : ℝ) ^ 2 := by
    rcases (sq_nonneg (l : ℝ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero] at a3
      linarith
    · exact h0
  have hc : (10 + 2 * J) * T ≤ u / 2 := by
    have := mul_le_mul_of_nonneg_right hJcs (show 0 ≤ u by linarith)
    rw [hT]
    nlinarith [mul_pos hcs (show 0 < u by linarith)]
  constructor
  · rw [← Real.le_log_iff_exp_le hl, ← hT]
    linarith
  · rw [← Real.log_le_iff_le_exp hl]
    linarith

/-- `W ≤ e^{4H₀}` for the bound of the curve, §39.1 [inw:33.1]. -/
private theorem rows_curve {u : ℝ} (hρ0 : 0 ≤ flowTime u) (hρ1 : flowTime u ≤ 1 / 2)
    (hL : 0 ≤ listCost u) (hLH : 3 + 10 * listCost u ≤ 2 * sizeCut u) :
    curveBd u ≤ Real.exp (4 * sizeCut u) := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hΛ0 : 0 < cellBd u := Real.exp_pos _
  have hq : √(momOrd u) ≤ Real.exp (1 + 10 * listCost u) := by
    have hU : 1 ≤ precU u := Real.one_le_exp (by linarith)
    have h1 : (momOrd u : ℝ) ≤ precU u ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have h3 : √(momOrd u) ≤ 2 * precU u := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    rw [Real.exp_add]
    exact h3.trans (mul_le_mul_of_nonneg_right he2 (by linarith))
  unfold curveBd
  calc Real.exp 1 * √(momOrd u) * ((1 + 2 * flowTime u) * cellBd u)
      ≤ Real.exp 1 * Real.exp (1 + 10 * listCost u) * (Real.exp 1 * cellBd u) := by
        gcongr
        linarith
    _ = Real.exp (3 + 10 * listCost u + 2 * sizeCut u) := by
        unfold cellBd
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The logarithm of the density on one square is at most `15e^{6H₀ − J₀}`, §39.1 [inw:33.1]. -/
private theorem rows_rateBd {u s : ℝ} (hs : 0 < s) (hρ : flowTime u = 3 * Real.exp (-varCost u))
    (hρΛ : flowTime u * cellBd u = 3 * Real.exp (2 * sizeCut u - varCost u))
    (hW : curveBd u ≤ Real.exp (4 * sizeCut u)) (hsH : s⁻¹ ≤ Real.exp (sizeCut u))
    (hH : 0 ≤ sizeCut u) (hJ : 0 ≤ varCost u) :
    rateBd s (flowTime u) (cellBd u) (curveBd u) ≤ 15 * Real.exp (6 * sizeCut u - varCost u) := by
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hρ0 : 0 < flowTime u := by rw [hρ]; positivity
  have e : rateBd s (flowTime u) (cellBd u) (curveBd u) = flowTime u * cellBd u +
      flowTime u * (curveBd u * s⁻¹) + (flowTime u * cellBd u * s⁻¹) ^ 2 := by
    unfold rateBd
    field_simp
  have r1 : flowTime u * cellBd u ≤ 3 * Real.exp (6 * sizeCut u - varCost u) := by
    rw [hρΛ]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  have r2 : flowTime u * (curveBd u * s⁻¹) ≤ 3 * Real.exp (6 * sizeCut u - varCost u) := by
    calc flowTime u * (curveBd u * s⁻¹)
        ≤ flowTime u * (Real.exp (4 * sizeCut u) * Real.exp (sizeCut u)) := by gcongr
      _ = 3 * Real.exp (5 * sizeCut u - varCost u) := by
          rw [hρ, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  have r3 : (flowTime u * cellBd u * s⁻¹) ^ 2 ≤ 9 * Real.exp (6 * sizeCut u - varCost u) := by
    calc (flowTime u * cellBd u * s⁻¹) ^ 2
        ≤ (3 * Real.exp (2 * sizeCut u - varCost u) * Real.exp (sizeCut u)) ^ 2 := by
          rw [hρΛ]
          gcongr
      _ = 9 * Real.exp (6 * sizeCut u - 2 * varCost u) := by
          rw [mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_natCast_mul]
          push_cast
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  rw [e]
  linarith

/-- The total factor of `ν` labels is at most two when the sum of the logarithms and the tail `t`
are at most `1/4`, §39 [sec:determinant]. -/
private theorem rows_total {ν : ℕ} {q y x t : ℝ} (hy : 0 ≤ y) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / 4) (hX : ν * q + (ν * y + ν * (2 * x)) ≤ 1 / 4) (ht : t ≤ 1 / 4) :
    Real.exp q ^ ν * ((1 + y) / (1 - x)) ^ ν ≤ 2 * (1 - t) := by
  have hx : 0 < 1 - x := by linarith
  have hf : (1 + y) / (1 - x) ≤ Real.exp (y + 2 * x) := by
    rw [div_le_iff₀ hx, Real.exp_add]
    have k1 := Real.add_one_le_exp y
    have k2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * x)) hx.le
    have k3 : 1 ≤ Real.exp (2 * x) * (1 - x) := by nlinarith
    calc 1 + y ≤ Real.exp y * 1 := by linarith
      _ ≤ Real.exp y * (Real.exp (2 * x) * (1 - x)) :=
        mul_le_mul_of_nonneg_left k3 (Real.exp_pos _).le
      _ = _ := by ring
  have hexp : Real.exp (1 / 4) ≤ 3 / 2 := by
    have k1 := Real.add_one_le_exp (-(1 / 4) : ℝ)
    have k2 : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 4)]
  calc Real.exp q ^ ν * ((1 + y) / (1 - x)) ^ ν ≤ Real.exp q ^ ν * Real.exp (y + 2 * x) ^ ν := by
        gcongr
    _ = Real.exp (ν * q + ν * (y + 2 * x)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_add]
    _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := by linarith

/-! ### The rows -/

/-- The size of the new part, §39.1 [inw:33.1]: `s^{−2} ≤ e^{i+2}` for a node `r` of the time `i`,
rounded up by at most one unit, and a time `t ≥ r + 1`. -/
theorem amp_lower {i r t : ℝ} (hi : 0 < i) (hr : i ≤ r) (hr' : r ≤ i + 1) (ht : r + 1 ≤ t) :
    0 < newAmp r t ∧ newAmp r t ^ 2 < 1 ∧ Real.exp (-(i + 2)) ≤ newAmp r t ^ 2 := by
  have hx : Real.exp (-(i + 1)) ≤ Real.exp (-r) := Real.exp_le_exp.2 (by linarith)
  have hx1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 := Real.exp_neg_one_lt_d9
  have hy : Real.exp (-t) ≤ Real.exp (-r) * Real.exp (-1) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hr0 := Real.exp_pos (-r)
  have ht0 := Real.exp_pos (-t)
  have hy2 : Real.exp (-t) ≤ Real.exp (-r) * (1 / 2) :=
    hy.trans (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
  have hd : 0 < 1 - Real.exp (-t) := by linarith
  have hq : 0 < (Real.exp (-r) - Real.exp (-t)) / (1 - Real.exp (-t)) := div_pos (by linarith) hd
  unfold newAmp
  refine ⟨Real.sqrt_pos.2 hq, ?_, ?_⟩
  · rw [Real.sq_sqrt hq.le, div_lt_one hd]
    linarith
  · rw [Real.sq_sqrt hq.le, le_div_iff₀ hd]
    have e : Real.exp (-(i + 2)) = Real.exp (-(i + 1)) * Real.exp (-1) := by
      rw [← Real.exp_add]
      ring_nf
    have k1 : Real.exp (-(i + 2)) ≤ Real.exp (-r) * (1 / 2) := by
      rw [e]
      exact mul_le_mul hx (by linarith) (Real.exp_pos _).le hr0.le
    have k2 : Real.exp (-(i + 2)) * (1 - Real.exp (-t)) ≤ Real.exp (-(i + 2)) :=
      mul_le_of_le_one_right (Real.exp_pos _).le (by linarith)
    linarith

/-- The late times are beyond the time `i`, (31.3) [eq:R3]. -/
theorem late_after : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∀ τ : ℕ → ℝ, RoundedTimes u τ →
    ∀ r, numOrd < r → insertTime u + 2 ≤ τ r := by
  obtain ⟨u₀, h2, H⟩ := rows_order 3 (by norm_num)
  refine ⟨u₀, h2, fun u hu τ hτ r hr => ?_⟩
  obtain ⟨hl, -, R⟩ := H u hu
  obtain ⟨-, b1, b2, b3, b4, b5⟩ := R 1 (by norm_num)
  obtain ⟨-, -, -, -, -, c5⟩ := R 3 le_rfl
  have hu1 : 1 ≤ u := by linarith
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu1 (by norm_num)
  have ht : 0 ≤ ordScale u numOrd := Real.rpow_nonneg (by linarith) _
  have h1 : ordScale u numOrd ≤ levelScale u r := by
    unfold levelScale
    rw [ite_eq_right (by omega)]
    unfold lateScale
    exact le_mul_of_one_le_right ht (Real.one_le_rpow hD (by positivity))
  linarith [(hτ r).1]

/-- **The total loss of §39 [sec:determinant]** is at most two: for at most `e^{κ(H₀ + log u)}`
labels,
`s^{−2} ≤ e^{i+2}` and every late round, with the times `3σ`, the bound `Λ` and the interval of
radius `σ(1 + √σ)`. -/
theorem loss_row {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    ∀ ν : ℕ, (ν : ℝ) ≤ Real.exp (κ * (sizeCut u + Real.log u)) → ∀ s : ℝ, 0 < s →
    Real.exp (-(insertTime u + 2)) ≤ s ^ 2 → ∀ r ≤ numLate,
      LossRow ν (varDev u) (testRate u θ r) s (flowTime u) (cellBd u) (curveBd u) := by
  have hK : 1 ≤ 100 + 4 * κ + 25 * (16 * κ + 11) / θ := by
    have : 0 ≤ 25 * (16 * κ + 11) / θ := by positivity
    linarith
  obtain ⟨u₀, h2, H⟩ := rows_order _ hK
  refine ⟨u₀, h2, fun u hu ν hν s hs hs2 r hr => ?_⟩
  obtain ⟨hl, -, R⟩ := H u hu
  have hq0 : 0 ≤ 25 * (16 * κ + 11) / θ := by positivity
  have hu0 : 0 < u := by linarith
  obtain ⟨-, b1, b2, b3, b4, b5⟩ := R 1 (by linarith)
  obtain ⟨c0, c1, c2, c3, -, -⟩ := R 100 (by linarith)
  obtain ⟨-, -, -, -, d4, -⟩ := R (4 * κ + 10) (by linarith)
  obtain ⟨-, -, -, -, -, e5⟩ := R (25 * (16 * κ + 11) / θ) (by linarith)
  have hR := rows_rate (u := u) (θ := θ) (by linarith) hθ.le r
  -- the exponents
  have hν1 : (ν : ℝ) ≤ Real.exp (2 * κ * sizeCut u) := by
    refine hν.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (show Real.log u ≤ sizeCut u by linarith) hκ.le
    linarith
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hκH : 0 ≤ κ * sizeCut u := mul_nonneg hκ.le (by linarith)
  have hinv : Real.exp (-Real.log u) = u⁻¹ := by rw [Real.exp_neg, Real.exp_log hu0]
  have hnum : ∀ x : ℝ, 2 * κ * sizeCut u + x ≤ -Real.log u → ν * Real.exp x ≤ u⁻¹ := by
    intro x hx
    calc ν * Real.exp x ≤ Real.exp (2 * κ * sizeCut u) * Real.exp x :=
          mul_le_mul_of_nonneg_right hν1 (Real.exp_pos _).le
      _ = Real.exp (2 * κ * sizeCut u + x) := (Real.exp_add _ _).symm
      _ ≤ u⁻¹ := hinv ▸ Real.exp_le_exp.2 hx
  have hρ : flowTime u = 3 * Real.exp (-varCost u) := rfl
  have hρ0 : 0 < flowTime u := by rw [hρ]; positivity
  have hΛ0 : 0 < cellBd u := Real.exp_pos _
  have hρΛ : flowTime u * cellBd u = 3 * Real.exp (2 * sizeCut u - varCost u) := by
    rw [hρ, cellBd, mul_assoc, ← Real.exp_add]
    ring_nf
  have hu1 : u⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) c0
  have hsm : Real.exp (2 * sizeCut u - varCost u) ≤ u⁻¹ :=
    hinv ▸ Real.exp_le_exp.2 (by linarith)
  have hρ1 : flowTime u ≤ 1 / 2 := by
    have : Real.exp (-varCost u) ≤ u⁻¹ := hinv ▸ Real.exp_le_exp.2 (by linarith)
    rw [hρ]
    linarith
  have hW0 : 0 ≤ curveBd u := by unfold curveBd; positivity
  -- the size of the new part
  have hs1 : s⁻¹ ≤ Real.exp ((insertTime u + 2) / 2) := by
    have h1 : Real.exp (-((insertTime u + 2) / 2)) ≤ s := by
      refine le_of_sq_le_sq ?_ hs.le
      rw [← Real.exp_natCast_mul]
      refine le_trans (le_of_eq ?_) hs2
      congr 1
      push_cast
      ring
    rw [← neg_neg ((insertTime u + 2) / 2), Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h1
  have hs3 : Real.exp ((insertTime u + 2) / 2) ≤ Real.exp (sizeCut u) :=
    Real.exp_le_exp.2 (by linarith)
  have hsH := hs1.trans hs3
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hrate := rows_rateBd hs hρ hρΛ (rows_curve hρ0.le hρ1 (by linarith) (by linarith)) hsH
    (by linarith) (by linarith)
  -- the three small sums
  have t1 : ν * rateBd s (flowTime u) (cellBd u) (curveBd u) ≤ 15 * u⁻¹ := by
    have := mul_le_mul_of_nonneg_left hrate hν0
    have := hnum (6 * sizeCut u - varCost u) (by linarith)
    linarith
  have t2 : ν * √(varDev u) ≤ u⁻¹ := by
    rw [rows_root]
    exact hnum _ (by linarith)
  have t3 : ν * (2 * (flowTime u * cellBd u)) ≤ 6 * u⁻¹ := by
    have := hnum (2 * sizeCut u - varCost u) (by linarith)
    rw [hρΛ]
    linarith
  -- the Gaussian tail
  have t4 : 2 * ν * Real.exp (-(varDev u ^ 3 * Real.exp (40 * testRate u θ r) / 8)) ≤ 1 / 4 := by
    have h1 : varDev u ^ 3 * Real.exp (40 * testRate u θ r) =
        Real.exp (40 * testRate u θ r - 3 * varCost u) := by
      unfold varDev
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      push_cast
      ring_nf
    have h3 : (16 * κ + 11) * varCost u ≤ 40 * testRate u θ r := by
      have k := mul_le_mul_of_nonneg_left e5 hθ.le
      have e : θ * (25 * (16 * κ + 11) / θ * varCost u) = 25 * ((16 * κ + 11) * varCost u) := by
        field_simp
      rw [e] at k
      linarith
    have h4 := Real.add_one_le_exp (40 * testRate u θ r - 3 * varCost u)
    have h5 := mul_le_mul_of_nonneg_left (show sizeCut u ≤ varCost u by linarith) hκ.le
    rw [h1]
    have := hnum (-(Real.exp (40 * testRate u θ r - 3 * varCost u) / 8)) (by linarith)
    linarith
  have hb1 : flowTime u * cellBd u ≤ 1 / 4 := by
    rw [hρΛ]
    linarith
  have hσ : 0 < varDev u := Real.exp_pos _
  refine ⟨⟨hσ, ?_⟩, ⟨hΛ0.le, hW0, by linarith, ?_⟩, by linarith, ?_⟩
  · unfold flowTime
    linarith
  · rw [hρΛ, rows_root]
    have := rows_absorb (c := 12) (x := 2 * sizeCut u - varCost u) (y := -varCost u / 2) hu0
      (by linarith) (by linarith)
    linarith
  · have hx0 : 0 < flowTime u * cellBd u := mul_pos hρ0 hΛ0
    exact rows_total (Real.sqrt_nonneg _) hx0.le hb1 (by linarith) t4

/-- The bound `Λ` against the constants of the charts and of the literal case, §39.1 [inw:33.1]. -/
theorem cell_row (B C Cg : ℝ) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u h t : ℝ, u₀ ≤ u → 0 < h →
    1 ≤ t → precU u ^ C ≤ cellBd u ∧ 16 * (flowTime u * cellBd u) ≤ 1 ∧
      (1 + Real.log (1 / h) ≤ 8 * u →
        Cg * (1 + Real.log (32 * (locN B u h t : ℝ) + 1)) ≤ cellBd u) ∧
      (Real.exp (-sizeCut u) ≤ h → √(lateM u h t) *
        (2 * u ^ 2 + √(lateM u h t) * flowTime u) ≤ cellBd u ∧ √(lateM u h t) ≤ cellBd u) := by
  have hB := abs_nonneg B
  have hC := abs_nonneg C
  have hG := abs_nonneg Cg
  have hGB : 0 ≤ |Cg| * (11 + 240 * |B|) := by positivity
  obtain ⟨u₀, h2, H⟩ := rows_order (100 + 5 * |C| + |Cg| * (11 + 240 * |B|)) (by linarith)
  refine ⟨u₀, h2, fun u h t hu hh ht => ?_⟩
  obtain ⟨hl, -, R⟩ := H u hu
  have hu0 : 0 < u := by linarith
  have hu2 : 2 ≤ u := by linarith
  obtain ⟨-, b1, b2, b3, b4, b5⟩ := R 1 (by linarith)
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := R 100 (by linarith)
  obtain ⟨-, -, d2, -, -, -⟩ := R (5 * |C|) (by linarith)
  obtain ⟨e0, -, -, -, -, -⟩ := R (|Cg| * (11 + 240 * |B|)) (by linarith)
  have hρΛ : flowTime u * cellBd u = 3 * Real.exp (2 * sizeCut u - varCost u) := by
    unfold flowTime varDev cellBd
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have huL : u ≤ Real.exp (listCost u) := by
    calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hroot := rows_late hu2 hh ht
  refine ⟨?_, ?_, fun hm => ?_, fun hm => ?_⟩
  · -- the powers of `U`
    unfold precU cellBd
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (show 0 ≤ listCost u by linarith)
    linarith
  · -- the time of the flow
    have := rows_absorb (c := 48) (x := 2 * sizeCut u - varCost u) (y := 0) hu0
      (by linarith) (by linarith)
    rw [Real.exp_zero] at this
    rw [hρΛ]
    linarith
  · -- the logarithm of the number of the sites
    have hN := rows_side (B := B) (b := |B|) hu2 hh ht (by linarith) (neg_le_abs B)
    have hBL : 0 ≤ |B| * listCost u := mul_nonneg hB (by linarith)
    have hinv : 1 / h = Real.exp (Real.log (1 / h)) := (Real.exp_log (by positivity)).symm
    have hN1 : (locN B u h t : ℝ) ≤
        Real.exp (8 * u + (Real.log u + 240 * (|B| * listCost u))) := by
      calc (locN B u h t : ℝ) = 1 / h * (h * (locN B u h t : ℝ)) := by field_simp
        _ ≤ Real.exp (8 * u) * Real.exp (Real.log u + 240 * (|B| * listCost u)) := by
          refine mul_le_mul ?_ hN (by positivity) (Real.exp_pos _).le
          rw [hinv]
          exact Real.exp_le_exp.2 (by linarith)
        _ = _ := (Real.exp_add _ _).symm
    have hN2 : Real.log (32 * (locN B u h t : ℝ) + 1) ≤
        8 * u + 2 * Real.log u + 240 * (|B| * listCost u) := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have k1 : 1 ≤ Real.exp (8 * u + (Real.log u + 240 * (|B| * listCost u))) :=
        Real.one_le_exp (by linarith)
      have k2 := rows_absorb (c := 33) (x := 8 * u + (Real.log u + 240 * (|B| * listCost u)))
        (y := 8 * u + 2 * Real.log u + 240 * (|B| * listCost u)) hu0 (by linarith) (by linarith)
      linarith
    have hN3 : 0 ≤ Real.log (32 * (locN B u h t : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (locN B u h t)])
    have k1 : 1 + Real.log (32 * (locN B u h t : ℝ) + 1) ≤
        (11 + 240 * |B|) * Real.exp (listCost u) := by
      have a1 := Real.log_le_sub_one_of_pos hu0
      have a2 := mul_le_mul_of_nonneg_left
        (show listCost u ≤ Real.exp (listCost u) by linarith [Real.add_one_le_exp (listCost u)]) hB
      linarith
    calc Cg * (1 + Real.log (32 * (locN B u h t : ℝ) + 1))
        ≤ |Cg| * (1 + Real.log (32 * (locN B u h t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cg) (by linarith)
      _ ≤ |Cg| * ((11 + 240 * |B|) * Real.exp (listCost u)) := mul_le_mul_of_nonneg_left k1 hG
      _ = |Cg| * (11 + 240 * |B|) * Real.exp (listCost u) := by ring
      _ ≤ Real.exp (2 * sizeCut u) := rows_absorb hu0 e0 (by linarith)
  · -- the literal case
    have hM : √(lateM u h t) ≤ Real.exp (Real.log u + sizeCut u) := by
      have k1 : √(lateM u h t) * Real.exp (-sizeCut u) ≤ u :=
        (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)).trans hroot
      calc √(lateM u h t) = √(lateM u h t) * Real.exp (-sizeCut u) * Real.exp (sizeCut u) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ u * Real.exp (sizeCut u) := mul_le_mul_of_nonneg_right k1 (Real.exp_pos _).le
        _ = _ := by rw [Real.exp_add, Real.exp_log hu0]
    have hρM : √(lateM u h t) * flowTime u ≤ 1 := by
      have h0 : 0 ≤ flowTime u := by unfold flowTime varDev; positivity
      have k := rows_absorb (c := 3) (x := Real.log u + sizeCut u - varCost u) (y := 0) hu0
        (by linarith) (by linarith)
      rw [Real.exp_zero] at k
      calc _ ≤ Real.exp (Real.log u + sizeCut u) * flowTime u := mul_le_mul_of_nonneg_right hM h0
        _ = 3 * Real.exp (Real.log u + sizeCut u - varCost u) := by
            unfold flowTime varDev
            rw [sub_eq_add_neg _ (varCost u), Real.exp_add _ (-varCost u)]
            ring
        _ ≤ 1 := k
    refine ⟨?_, hM.trans (Real.exp_le_exp.2 (by linarith))⟩
    have hu3 : 2 * u ^ 2 + √(lateM u h t) * flowTime u ≤ u * u ^ 2 := by
      nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_right c0 (sq_nonneg u)]
    calc _ ≤ Real.exp (Real.log u + sizeCut u) * (u * u ^ 2) :=
          mul_le_mul hM hu3 (add_nonneg (by positivity)
            (mul_nonneg (Real.sqrt_nonneg _) (by unfold flowTime varDev; positivity)))
            (Real.exp_pos _).le
      _ = Real.exp (4 * Real.log u + sizeCut u) := by
          rw [show 4 * Real.log u + sizeCut u = Real.log u + sizeCut u + (Real.log u +
            (Real.log u + Real.log u)) by ring, Real.exp_add _ (Real.log u + _),
            Real.exp_add (Real.log u) (Real.log u + _), Real.exp_add (Real.log u) (Real.log u),
            Real.exp_log hu0]
          ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The squares with their collars are smaller than the separation `e^{−L}/16` of the sites of
§36.1 [inw:30.1], so they are disjoint, and they are shorter than the torus. -/
theorem density_square_row (B : ℝ) (hB : 3 ≤ B) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u h t : ℝ, u₀ ≤ u → 0 < h →
    h ≤ Real.exp (-sizeCut u) → 1 ≤ t →
      h * (32 * (locN B u h t : ℝ) + 6) < Real.exp (-listCost u) / 16 ∧
        h * (16 * (locN B u h t : ℝ) + 6) ≤ Real.exp (-(2 * listCost u)) := by
  obtain ⟨u₀, h2, H⟩ := rows_order 1000 (by norm_num)
  refine ⟨u₀, h2, fun u h t hu hh hh2 ht => ?_⟩
  obtain ⟨hl, -, R⟩ := H u hu
  obtain ⟨-, b1, b2, b3, -, -⟩ := R 1 (by norm_num)
  obtain ⟨c0, c1, c2, c3, -, -⟩ := R 1000 le_rfl
  have hu0 : 0 < u := by linarith
  have hN := rows_side (B := B) (b := -3) (by linarith) hh ht (show 0 ≤ listCost u by linarith)
    (by linarith)
  have k1 : h * (locN B u h t : ℝ) ≤ Real.exp (-(2 * listCost u) - Real.log u) :=
    hN.trans (Real.exp_le_exp.2 (by linarith))
  have k2 : h ≤ Real.exp (-(2 * listCost u) - Real.log u) :=
    hh2.trans (Real.exp_le_exp.2 (by linarith))
  have k3 := rows_absorb (c := 1000) (x := -(2 * listCost u) - Real.log u)
    (y := -(2 * listCost u)) hu0 c0 (by linarith)
  have k4 : Real.exp (-(2 * listCost u)) ≤ Real.exp (-listCost u) :=
    Real.exp_le_exp.2 (by linarith)
  have k5 := Real.exp_pos (-(2 * listCost u) - Real.log u)
  constructor <;> linarith

/-- The torus has room for two sites for each label, and the discrete data of §39
[sec:determinant] are
at most `e^u`; both on a host of (L) [eq:lower] with `c_*` small after `J_ref`. -/
theorem list_count_row {κ J cs : ℝ} (hJ : 1 ≤ J) (hcs : 0 < cs) (hJcs : (11 + 2 * J) * cs ≤ 1 / 2) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (u T M d : ℝ) (l : ℕ), u₀ ≤ u → HostParams cs J (1 / 2) u T M d l →
      2 * Real.exp (κ * (sizeCut u + Real.log u)) ≤ (l : ℝ) ^ 2 ∧
        2 * (l : ℝ) ^ 2 ≤ Real.exp u := by
  have hκ := abs_nonneg κ
  have hq : 0 ≤ (2 * |κ| + 3) / (10 * cs) := by positivity
  obtain ⟨u₁, h1, H₁⟩ := rows_order (100 + (2 * |κ| + 3) / (10 * cs)) (by linarith)
  obtain ⟨u₂, -, H₂⟩ := rows_sites hJ hcs hJcs
  refine ⟨max u₁ u₂, h1.trans (le_max_left _ _), fun u T M d l hu h => ?_⟩
  obtain ⟨hl, htop, R⟩ := H₁ u ((le_max_left _ _).trans hu)
  obtain ⟨s1, s2⟩ := H₂ u T M d l ((le_max_right _ _).trans hu) h
  obtain ⟨-, b1, b2, b3, b4, b5⟩ := R 1 (by linarith)
  obtain ⟨c0, -, -, -, -, -⟩ := R 100 (by linarith)
  obtain ⟨-, -, -, -, -, d5⟩ := R ((2 * |κ| + 3) / (10 * cs)) (by linarith)
  have hu0 : 0 < u := by linarith
  constructor
  · refine le_trans ?_ s1
    have k1 : κ * (sizeCut u + Real.log u) ≤ |κ| * (2 * varCost u) :=
      mul_le_mul (le_abs_self κ) (by linarith) (by linarith) hκ
    have k2 : (2 * |κ| + 3) * varCost u ≤ 10 * (cs * u) := by
      have k := mul_le_mul_of_nonneg_left (d5.trans htop) (show 0 ≤ 10 * cs by linarith)
      have e : 10 * cs * ((2 * |κ| + 3) / (10 * cs) * varCost u) =
          (2 * |κ| + 3) * varCost u := by field_simp
      rw [e] at k
      linarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc 2 * Real.exp (κ * (sizeCut u + Real.log u))
        ≤ Real.exp 1 * Real.exp (κ * (sizeCut u + Real.log u)) :=
          mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
      _ = Real.exp (1 + κ * (sizeCut u + Real.log u)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc 2 * (l : ℝ) ^ 2 ≤ Real.exp 1 * Real.exp (u / 2 + 1) :=
          mul_le_mul he2 s2 (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (1 + (u / 2 + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The unions of §39.1 [inw:33.1] over all sites and all late rounds: the rotation, the test at
`X'`, the curve, and the literal case, against `e^{−AT}` for every `A`. -/
theorem static_row {J cs : ℝ} (A a Cp : ℝ) (hJ : 1 ≤ J) (hcs : 0 < cs)
    (hJcs : (11 + 2 * J) * cs ≤ 1 / 2) (ha : 0 < a) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ (u T M d : ℝ) (l : ℕ), u₀ ≤ u → HostParams cs J (1 / 2) u T M d l →
      numLate * (l : ℝ) ^ 2 * (Real.exp (-(3 * precU u ^ 2)) +
        3 * (|Cp| * Real.exp (-(a * precU u))) + Real.exp (-(momOrd u : ℝ)) +
          2 * Real.exp (-(2 * u ^ 4))) ≤ Real.exp (-(A * T)) := by
  have hA := abs_nonneg A
  have hC := abs_nonneg Cp
  obtain ⟨b, hb⟩ : ∃ b, b = min a 1 := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ lt_min ha one_pos
  have hba : b ≤ a := hb ▸ min_le_left _ _
  have hb1 : b ≤ 1 := hb ▸ min_le_right _ _
  have hAc : 0 ≤ |A| * cs := by positivity
  have hq : 0 ≤ (|A| * cs + 3) / b := by positivity
  obtain ⟨u₁, h1, H₁⟩ := rows_order (100 + 500 * (4 + 3 * |Cp|) + (|A| * cs + 3) / b) (by linarith)
  obtain ⟨u₂, -, H₂⟩ := rows_sites hJ hcs hJcs
  refine ⟨max u₁ u₂, h1.trans (le_max_left _ _), fun u T M d l hu h => ?_⟩
  obtain ⟨hl, -, R⟩ := H₁ u ((le_max_left _ _).trans hu)
  obtain ⟨-, s2⟩ := H₂ u T M d l ((le_max_right _ _).trans hu) h
  obtain ⟨-, b1, -, -, -, -⟩ := R 1 (by linarith)
  obtain ⟨c0, -, -, -, -, -⟩ := R 100 (by linarith)
  obtain ⟨d0, -, -, -, -, -⟩ := R (500 * (4 + 3 * |Cp|)) (by linarith)
  obtain ⟨e0, -, -, -, -, -⟩ := R ((|A| * cs + 3) / b) (by linarith)
  have hu0 : 0 < u := by linarith
  have hu2 : 0 < u ^ 2 := pow_pos hu0 2
  -- the precision is larger than `u²`
  have hU : u ^ 2 ≤ precU u := by
    calc u ^ 2 = Real.exp (2 * Real.log u) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hUU : u ^ 2 ≤ precU u ^ 2 :=
    pow_le_pow_left₀ hu0.le ((le_self_pow₀ (by linarith) two_ne_zero).trans hU) 2
  have hbu : b * u ^ 2 ≤ u ^ 2 := mul_le_of_le_one_left hu2.le hb1
  have p1 : Real.exp (-(3 * precU u ^ 2)) ≤ Real.exp (-(b * u ^ 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have p2 : Real.exp (-(a * precU u)) ≤ Real.exp (-(b * u ^ 2)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul hba hU hu2.le ha.le))
  have hq2 : precU u ^ 2 ≤ (momOrd u : ℝ) := Nat.le_ceil _
  have p3 : Real.exp (-(momOrd u : ℝ)) ≤ Real.exp (-(b * u ^ 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have p4 : Real.exp (-(2 * u ^ 4)) ≤ Real.exp (-(b * u ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have p5 := mul_le_mul_of_nonneg_left p2 hC
  have hbr : Real.exp (-(3 * precU u ^ 2)) + 3 * (|Cp| * Real.exp (-(a * precU u))) +
      Real.exp (-(momOrd u : ℝ)) + 2 * Real.exp (-(2 * u ^ 4)) ≤
        (4 + 3 * |Cp|) * Real.exp (-(b * u ^ 2)) := by linarith
  have hexp : Real.log u + (u / 2 + 1 + -(b * u ^ 2)) ≤ -(A * T) := by
    have k1 : A * T ≤ |A| * cs * u := by
      rw [h.time, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    have k2 : (|A| * cs + 3) * u ≤ b * u ^ 2 := by
      rw [div_le_iff₀ hb0] at e0
      nlinarith
    linarith [Real.log_le_sub_one_of_pos hu0]
  have hnum : ((numLate : ℕ) : ℝ) = 500 := by norm_num [numLate]
  rw [hnum]
  calc _ ≤ 500 * Real.exp (u / 2 + 1) * ((4 + 3 * |Cp|) * Real.exp (-(b * u ^ 2))) := by
        gcongr
    _ = 500 * (4 + 3 * |Cp|) * Real.exp (u / 2 + 1 + -(b * u ^ 2)) := by
        rw [Real.exp_add (u / 2 + 1)]
        ring
    _ ≤ _ := rows_absorb hu0 d0 hexp

end AndersonEdge
