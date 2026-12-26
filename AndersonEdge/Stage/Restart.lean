module

public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Stage.UnitFrame
public import AndersonEdge.Stage.StageNode
public import Anderson2D.Stage.Restart

/-!
# The restart of the ramp at every join (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

/-- The two quantities of the change of `C⁻¹` through one grid step are at most `𝔪⁻¹`: the ratio
`β_s Im ν/(β_{s'} Im ν')` minus one, and the real diagonal entry. -/
theorem restart_small {c₀ 𝔪 γ Y a a' r r' s s' dz ρ : ℝ} (hc₀ : 0 < c₀) (h𝔪 : 64 ≤ 𝔪) (hγ : 0 < γ)
    (hK : 2 + 6 / c₀ ≤ 𝔪) (hY : c₀ ≤ Y) (hy : |a / Y - 1| ≤ 1 / 4) (hy' : 1 / 2 ≤ a' / Y)
    (hρ : ρ ≤ 𝔪 ^ (-(1000 : ℝ))) (haa : |a' - a| ≤ ρ) (hrr : |r' - r| ≤ ρ)
    (hr : |r| ≤ 𝔪) (hs : 0 ≤ s) (hss : s ≤ s') (hs' : s' ≤ 60 * Real.log 𝔪)
    (hΔ : s' - s ≤ 𝔪 ^ (-(1000 : ℝ))) (hdz : |dz| ≤ γ * 𝔪 ^ (-(400 : ℝ))) :
    |remVar γ s * a / (remVar γ s' * a') - 1| ≤ 𝔪⁻¹ ∧
      |(dz - (remVar γ s' * r' - remVar γ s * r)) /
        (remVar γ s' * a')| ≤ 𝔪⁻¹ := by
  have h0 : 0 < 𝔪 := by linarith
  have h1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := hc₀.trans_le hY
  have hc2 : 0 ≤ 2 / c₀ := by positivity
  have hγ0 : γ ≠ 0 := hγ.ne'
  have ha' : c₀ / 2 ≤ a' := by
    have := (le_div_iff₀ hY0).1 hy'
    linarith
  have ha'0 : 0 < a' := lt_of_lt_of_le (half_pos hc₀) ha'
  have hpow : ∀ e f : ℝ, e ≤ f → 𝔪 ^ e ≤ 𝔪 ^ f := fun e f h =>
    Real.rpow_le_rpow_of_exponent_le h1 h
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 𝔪 ^ (-(1000 : ℝ)) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := hμ ▸ Real.rpow_pos_of_pos h0 _
  have hμ1 : μ ≤ 1 := hμ ▸ (hpow _ 0 (by norm_num)).trans_eq (Real.rpow_zero 𝔪)
  have hμ𝔪 : μ * 𝔪 = 𝔪 ^ (-(999 : ℝ)) := by
    rw [hμ, ← Real.rpow_add_one h0.ne']
    norm_num
  have hinv : 𝔪 ^ (-(1 : ℝ)) = 𝔪⁻¹ := Real.rpow_neg_one 𝔪
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.2 hss
  have hΔμ : s' - s ≤ μ := hμ ▸ hΔ
  have haaμ : |a' - a| ≤ μ := hμ ▸ haa.trans hρ
  have hrrμ : |r' - r| ≤ μ := hμ ▸ hrr.trans hρ
  have h2 : |a / a' - 1| ≤ 2 / c₀ * μ := by
    rw [div_sub_one ha'0.ne', abs_div, abs_of_pos ha'0, div_le_iff₀ ha'0, abs_sub_comm]
    refine haaμ.trans ?_
    calc μ = 2 / c₀ * μ * (c₀ / 2) := by field_simp
      _ ≤ 2 / c₀ * μ * a' := mul_le_mul_of_nonneg_left ha' (mul_nonneg hc2 hμ0.le)
  have h3 : |Real.exp (s' - s) - 1| ≤ 2 * μ := by
    have h := Real.abs_exp_sub_one_le (x := s' - s)
      (by rw [abs_of_nonneg hΔ0]; exact hΔμ.trans hμ1)
    rw [abs_of_nonneg hΔ0] at h
    linarith
  have h4 : |a / a'| ≤ 1 + 2 / c₀ := by
    have h := abs_add_le (a / a' - 1) 1
    rw [sub_add_cancel, abs_one] at h
    have : 2 / c₀ * μ ≤ 2 / c₀ := mul_le_of_le_one_right hc2 hμ1
    linarith
  have hE : remVar γ s = remVar γ s' * Real.exp (s' - s) := by
    rw [remVar, remVar, mul_assoc, ← Real.exp_add, show -s' + (s' - s) = -s by ring]
  have hb' : remVar γ s' ≠ 0 := (mul_pos hγ (Real.exp_pos _)).ne'
  constructor
  · have e1 : remVar γ s * a / (remVar γ s' * a') = Real.exp (s' - s) * (a / a') := by
      rw [hE, mul_assoc, mul_div_mul_left _ _ hb', mul_div_assoc]
    rw [e1, show Real.exp (s' - s) * (a / a') - 1 =
      (Real.exp (s' - s) - 1) * (a / a') + (a / a' - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)) h2).trans ?_
    rw [show 2 * μ * (1 + 2 / c₀) + 2 / c₀ * μ = μ * (2 + 6 / c₀) by ring]
    refine (mul_le_mul_of_nonneg_left hK hμ0.le).trans ?_
    rw [hμ𝔪, ← hinv]
    exact hpow _ _ (by norm_num)
  · obtain ⟨z, rfl⟩ : ∃ z, dz = γ * z := ⟨dz / γ, (mul_div_cancel₀ dz hγ0).symm⟩
    have hz : |z| ≤ 𝔪 ^ (-(400 : ℝ)) := by
      rw [abs_mul, abs_of_pos hγ] at hdz
      exact le_of_mul_le_mul_left hdz hγ
    have e2 : (γ * z - (remVar γ s' * r' - remVar γ s * r)) / (remVar γ s' * a') =
        (z - (Real.exp (-s') * r' - Real.exp (-s) * r)) / (Real.exp (-s') * a') := by
      rw [remVar, remVar, ← mul_div_mul_left (z - (Real.exp (-s') * r' - Real.exp (-s) * r))
        (Real.exp (-s') * a') hγ0, ← mul_assoc,
        show γ * (z - (Real.exp (-s') * r' - Real.exp (-s) * r)) =
          γ * z - (γ * Real.exp (-s') * r' - γ * Real.exp (-s) * r) by ring]
    have hβ1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hββ : Real.exp (-s') ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
    have hdiff : Real.exp (-s) - Real.exp (-s') ≤ μ := by
      have e : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
        rw [← Real.exp_add, show -s + -(s' - s) = -s' by ring]
      have h := Real.add_one_le_exp (-(s' - s))
      rw [e, show Real.exp (-s) - Real.exp (-s) * Real.exp (-(s' - s)) =
        Real.exp (-s) * (1 - Real.exp (-(s' - s))) by ring]
      refine (mul_le_mul hβ1 (show 1 - Real.exp (-(s' - s)) ≤ μ by linarith) ?_
        zero_le_one).trans_eq (one_mul μ)
      exact sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    have hμ4 : μ ≤ 𝔪 ^ (-(400 : ℝ)) := hμ ▸ hpow _ _ (by norm_num)
    have hμ𝔪4 : μ * 𝔪 ≤ 𝔪 ^ (-(400 : ℝ)) := hμ𝔪 ▸ hpow _ _ (by norm_num)
    have hnum : |z - (Real.exp (-s') * r' - Real.exp (-s) * r)| ≤ 3 * 𝔪 ^ (-(400 : ℝ)) := by
      have e : z - (Real.exp (-s') * r' - Real.exp (-s) * r) =
          z - Real.exp (-s') * (r' - r) + (Real.exp (-s) - Real.exp (-s')) * r := by ring
      have e1 : |Real.exp (-s') * (r' - r)| ≤ μ := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (hββ.trans hβ1) hrrμ (abs_nonneg _) zero_le_one).trans_eq (one_mul μ)
      have e3 : |(Real.exp (-s) - Real.exp (-s')) * r| ≤ μ * 𝔪 := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hββ)]
        exact mul_le_mul hdiff hr (abs_nonneg _) hμ0.le
      have e4 := abs_add_le (z - Real.exp (-s') * (r' - r))
        ((Real.exp (-s) - Real.exp (-s')) * r)
      have e5 := abs_sub z (Real.exp (-s') * (r' - r))
      rw [e]
      linarith
    have hden : 𝔪 ^ (-(60 : ℝ)) * (c₀ / 2) ≤ Real.exp (-s') * a' := by
      refine mul_le_mul ?_ ha' (half_pos hc₀).le (Real.exp_pos _).le
      rw [Real.rpow_def_of_pos h0]
      exact Real.exp_le_exp.2 (by linarith)
    have hden0 : 0 < Real.exp (-s') * a' := mul_pos (Real.exp_pos _) ha'0
    rw [e2, abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
    refine hnum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hden (inv_nonneg.2 h0.le)))
    have h6 : 6 ≤ 𝔪 * c₀ := (div_le_iff₀ hc₀).1 (by linarith)
    have e4 : 𝔪⁻¹ * (𝔪 ^ (-(60 : ℝ)) * (c₀ / 2)) = c₀ / 2 * 𝔪 ^ (-(61 : ℝ)) := by
      rw [show (-(61 : ℝ)) = -(60 : ℝ) + -1 by norm_num, Real.rpow_add h0, hinv]
      ring
    have e5 : 𝔪 ^ (-(400 : ℝ)) * 𝔪 ≤ 𝔪 ^ (-(61 : ℝ)) := by
      rw [← Real.rpow_add_one h0.ne']
      exact hpow _ _ (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg h0.le (-(400 : ℝ)))
    have h8 := mul_le_mul_of_nonneg_left e5 (half_pos hc₀).le
    rw [e4]
    linarith

end

/-! ### The ramp, the grid and the draws -/

/-- A start value `ζ ≤ 1/2` of the ramp with `ζ^b` below `τ/2`, below `q/(4M)` and below the join
rate `q/4`, with `δ^b ≤ M`. -/
private theorem restart_rate {b τ δ M q : ℝ} (hb : 0 < b) (hτ : 0 < τ) (hδ : 0 < δ)
    (hM : δ ^ b ≤ M) (hq : 0 < q) : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 2 ∧ ζ ^ b < τ / 2 ∧
      ζ ^ b * M < q / 4 ∧ (δ * ζ) ^ b ≤ q / 4 ∧ τ * (δ * ζ) ^ b ≤ q / 4 := by
  have hM0 : 0 < M := (Real.rpow_pos_of_pos hδ b).trans_le hM
  obtain ⟨t, ht⟩ : ∃ t : ℝ,
      t = min (τ / 4) (min (q / (8 * (M + 1))) (q / (8 * (τ * M + 1)))) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hlim : Tendsto (fun ζ : ℝ => ζ ^ b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨ζ, h1, h2⟩ := ((hlim.eventually (eventually_le_nhds ht0)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hζ0 : 0 < ζ := h2.1
  have hτ4 : t ≤ τ / 4 := ht ▸ min_le_left _ _
  have hq1 : t * (8 * (M + 1)) ≤ q :=
    (le_div_iff₀ (by positivity)).1 (ht ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hq2 : t * (8 * (τ * M + 1)) ≤ q :=
    (le_div_iff₀ (by positivity)).1 (ht ▸ (min_le_right _ _).trans (min_le_right _ _))
  have hb0 : 0 ≤ ζ ^ b := Real.rpow_nonneg hζ0.le _
  have h4 : ζ ^ b * M ≤ t * M := mul_le_mul_of_nonneg_right h1 hM0.le
  have h5 : (δ * ζ) ^ b ≤ t * M := by
    rw [Real.mul_rpow hδ.le hζ0.le, mul_comm t]
    exact mul_le_mul hM h1 hb0 hM0.le
  have h6 : τ * (δ * ζ) ^ b ≤ τ * (t * M) := mul_le_mul_of_nonneg_left h5 hτ.le
  have htM : 0 ≤ t * M := mul_nonneg ht0.le hM0.le
  have h7 : t * M ≤ q / 8 := by linarith
  have h8 : τ * (t * M) ≤ q / 8 := by
    have e : t * (8 * (τ * M + 1)) = 8 * (τ * (t * M)) + 8 * t := by ring
    linarith
  exact ⟨ζ, hζ0, h2.2.le, by linarith, by linarith, by linarith, by linarith⟩

/-- The ramp of §18.2 [inw:12.2] is one after the time `16 log(1/ζ)` of the stage. -/
private theorem restart_ramp_one {ζ s₁ s : ℝ} (hζ : 0 < ζ)
    (h : 16 * Real.log (1 / ζ) ≤ s - s₁) : zetaRamp ζ s₁ s = 1 := by
  refine min_eq_left ?_
  have h1 : Real.exp (Real.log (1 / ζ)) ≤ Real.exp ((s - s₁) / 16) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_log (one_div_pos.2 hζ), div_le_iff₀ hζ] at h1
  linarith

/-- The length factor after a step is at least `e^{−(s'−s)/2}` times the one before it. -/
private theorem restart_length {𝔟 s₀ s s' : ℝ} (h𝔟 : 0 ≤ 𝔟) (h : s ≤ s') :
    Real.exp (-(s' - s) / 2) * capLen 𝔟 s₀ s ≤ capLen 𝔟 s₀ s' := by
  unfold capLen
  rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_one]
  refine max_le_max (Real.exp_le_one_iff.2 (by linarith)) ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.rpow_nonneg h𝔟 _)

/-- The last join at or before a node of stage `J` is `J`. -/
private theorem restart_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (h1 : k J ≤ i)
    (h2 : i < k (J + 1)) : lastJoin k i = J := by
  refine Nat.findGreatest_eq_iff.2 ⟨hk.le_apply.trans h1, fun _ => h1, fun p hJp _ hp => ?_⟩
  exact absurd (h2.trans_le ((hk.monotone (Nat.succ_le_of_lt hJp)).trans hp)) (lt_irrefl i)

/-- The grid times at two nodes of the grid determine the nodes. -/
private theorem restart_time_inj {n : ℕ} (g : GridNodes n) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h : gridTime g a = gridTime g b) : a = b := by
  have h' := g.strictMono.injective h
  simp only [Fin.mk.injEq] at h'
  omega

/-- The first stage start at or after `x` is at least `x`, if the last one is. -/
private theorem restart_firstStart {n : ℕ} (g : GridNodes n) (k : ℕ → ℕ) {N : ℕ} {x : ℝ}
    (h : x ≤ gridTime g (k N)) : x ≤ firstStart g k N x :=
  le_csInf ⟨_, N, ⟨le_rfl, h⟩, rfl⟩ fun _ ⟨_, ⟨_, hi⟩, e⟩ => e ▸ hi

/-- The increment of one step of variance at most `γ(l²)^{−100}`, with `γl² ≥ 1` and
`l² ≥ 𝔪^{64}`, is at most `γ𝔪^{−400}`. -/
private theorem restart_draw_small {γ V 𝔪 : ℝ} (hγ : 0 < γ) (h𝔪 : 1 ≤ 𝔪) (hγV : 1 ≤ γ * V)
    (hV : 𝔪 ^ (64 : ℝ) ≤ V) :
    (γ * V ^ (-(100 : ℝ))) ^ (1 / 2 + -(1 / 12) : ℝ) ≤ γ * 𝔪 ^ (-(400 : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := (Real.rpow_pos_of_pos h𝔪0 _).trans_le hV
  have h1 : V⁻¹ ≤ γ := (inv_le_iff_one_le_mul₀ hV0).2 hγV
  have h2 : V ^ (-(7 / 12) : ℝ) ≤ γ ^ (7 / 12 : ℝ) := by
    rw [Real.rpow_neg hV0.le, ← Real.inv_rpow hV0.le]
    exact Real.rpow_le_rpow (inv_nonneg.2 hV0.le) h1 (by norm_num)
  have h3 : V ^ (-(493 / 12) : ℝ) ≤ 𝔪 ^ (-(400 : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) hV (by norm_num)).trans ?_
    rw [← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)
  rw [Real.mul_rpow hγ.le (Real.rpow_nonneg hV0.le _), ← Real.rpow_mul hV0.le,
    show (-(100 : ℝ)) * (1 / 2 + -(1 / 12)) = -(7 / 12) + -(493 / 12) by norm_num,
    Real.rpow_add hV0]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (Real.rpow_nonneg hV0.le _)
    (Real.rpow_nonneg hγ.le _)) (Real.rpow_nonneg hγ.le _)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add hγ, show (1 / 2 + -(1 / 12) : ℝ) + 7 / 12 = 1 by norm_num,
    Real.rpow_one]

/-- The failure bound of the draws of one step of variance at most `𝔪^{−1000}`. -/
private theorem restart_fail {𝔪 v B₀ DS L : ℝ} (h𝔪 : 1 ≤ 𝔪) (hv0 : 0 < v)
    (hv : v ≤ 𝔪 ^ (-(1000 : ℝ))) (hL0 : 0 ≤ L) (hL : L ≤ 𝔪 ^ (B₀ + 1))
    (hnum : 128 * (𝔪 ^ (2 * B₀ + 2 + DS) * Real.exp (-(1 / 2) * 𝔪)) ≤ 1) :
    2 * L ^ 2 * Real.exp (-v ^ (-(1 / 6) : ℝ) / 2) ≤ 𝔪 ^ (-DS) / 64 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hv6 : 𝔪 ≤ v ^ (-(1 / 6) : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hv0 hv (by norm_num))
    rw [← Real.rpow_mul h𝔪0.le]
    conv_lhs => rw [← Real.rpow_one 𝔪]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)
  have hexp : Real.exp (-v ^ (-(1 / 6) : ℝ) / 2) ≤ Real.exp (-(1 / 2) * 𝔪) :=
    Real.exp_le_exp.2 (by linarith)
  have hL2 : L ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ hL0 hL 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le,
      show (B₀ + 1) * ((2 : ℕ) : ℝ) = 2 * B₀ + 2 by push_cast; ring]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hL2 zero_le_two) hexp (Real.exp_nonneg _)
    (mul_nonneg zero_le_two (Real.rpow_nonneg h𝔪0.le _))).trans ?_
  rw [Real.rpow_neg h𝔪0.le, inv_eq_one_div, div_div,
    le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos h𝔪0 _) (by norm_num))]
  have e : 2 * 𝔪 ^ (2 * B₀ + 2) * Real.exp (-(1 / 2) * 𝔪) * (𝔪 ^ DS * 64) =
      128 * (𝔪 ^ (2 * B₀ + 2 + DS) * Real.exp (-(1 / 2) * 𝔪)) := by
    rw [Real.rpow_add h𝔪0 (2 * B₀ + 2) DS]
    ring
  rw [e]
  exact hnum

/-! ### The states -/

section

variable {l : ℕ} [NeZero l]

/-- The continued state of a join keeps `𝔪` and `β`. -/
private theorem restart_jumpState (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) :
    (jumpState d ℰ t).m = d.m ∧ (jumpState d ℰ t).β = d.β := by
  unfold jumpState
  split_ifs <;> simp only [and_self]

/-- The fields of the base data of a root. -/
private theorem restart_base (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (baseData H0 E 𝔪 γ Y p ν).m = 𝔪 / Y ∧ (baseData H0 E 𝔪 γ Y p ν).β = Y ^ 2 * remVar γ p.2 ∧
      (∀ x, (baseData H0 E 𝔪 γ Y p ν).ν x = ν x / (Y : ℂ)) ∧
      ∀ x, (baseData H0 E 𝔪 γ Y p ν).y x = (ν x).im / Y :=
  ⟨by simp only [baseData], by simp only [baseData], fun x => by simp only [baseData],
    fun x => by simp only [RespData.y, baseData, Complex.div_ofReal_im]⟩

/-- A continuation step which finds a root gives a positive root at the point of the step, within
`ρ` of the starting values. -/
private theorem restart_baseStep {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν ν' : Site l → ℂ} (h : baseStep H0 E γ ρ p ν = some ν') :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν' ∧ ∀ x, ‖ν' x - ν x‖ ≤ ρ := by
  unfold baseStep at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact hex.exists.choose_spec

/-- The first line of `SpatialFirst` on the state after a step `s → s' = s + Δ` of a stage, §18.2
[inw:12.2]: `C'⁻¹ = S C⁻¹ S + D₁ + i(S² − 1)` with `S² y' = e^Δ y`, from the row test at ratio one
and the passive conjugation bound `L₂` on the state before the step. -/
private theorem restart_step_line {d d' : RespData l} (hd : RootState d) (hd' : RootState d')
    {Δ μ η : ℝ} (hΔ : 0 ≤ Δ) (hm : d'.m = d.m) (hβ : d'.β = d.β * Real.exp (-Δ))
    (S D1 : Site l → ℝ)
    (hrel : d'.C⁻¹ = diagonal (fun x => (S x : ℂ)) * d.C⁻¹ * diagonal (fun x => (S x : ℂ)) +
      diagonal (fun x => (D1 x : ℂ) + Complex.I * ((S x : ℂ) ^ 2 - 1)))
    (hS0 : ∀ x, 0 ≤ S x) (hS2 : ∀ x, S x ^ 2 * d'.y x = Real.exp Δ * d.y x)
    (hsmall : ∀ x, |S x ^ 2 - 1| ≤ μ ∧ |D1 x| ≤ μ) (hμ : μ ≤ η / 2) (hη : η ≤ 1 / 16)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (hRR : Real.exp (-Δ / 2) * R ≤ R')
    {δ b τ aEnd a L₂ C : ℝ} {Fam : Set (Site l → ℝ)} (hFam : ∀ F ∈ Fam, ∀ x, 0 ≤ F x)
    (hdist : distFam ⊆ Fam) (hb : 0 < b) (hδ : 0 < δ) (haE : 0 < aEnd) (haτ : aEnd ≤ τ * δ ^ b)
    (haa : aEnd ≤ a / 10) (hL₂ : 0 ≤ L₂) (hLη : L₂ * η ≤ 1 / 4)
    (hcap : ∀ w : ℝ, 1 ≤ w → ∀ a' : ℝ, 0 ≤ a' → a' ≤ a / 10 → ∀ F ∈ Fam, ∀ σ : ℝ,
      σ = 1 ∨ σ = -1 →
      OpNormLe ((w : ℂ) • (expWeight d a' b R σ F * passiveC d.C w * expWeight d a' b R (-σ) F)) L₂)
    (hrow : ∀ x, ∑ z, rowWt δ 1 b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) (hC₁ : 2 * L₂ ≤ C)
    (hC₂ : 8 * (Real.exp (2 * τ) + 1) ≤ C) : SpatialFirst d' Fam aEnd b R' C := by
  have hh : d'.h = d.h * Real.exp (-Δ) := by
    rw [RespData.h, RespData.h, hm, hβ]
    ring
  have hh0 : 0 < d.h := div_pos hd.1 hd.2.1
  have hS8 : ∀ x, |S x - 1| ≤ 1 / 8 := fun x => by
    have h1 : |S x - 1| ≤ |S x ^ 2 - 1| := by
      rw [show S x ^ 2 - 1 = (S x - 1) * (S x + 1) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ S x + 1 by linarith [hS0 x])]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [hS0 x])
    linarith [(hsmall x).1]
  have hηS : ∀ x, |D1 x| + |S x ^ 2 - 1| ≤ η := fun x => by
    linarith [(hsmall x).1, (hsmall x).2]
  have hmass : ∀ x, d.mass x ≤ 2 * d'.mass x := fun x => by
    have hy : ∀ e : RespData l, RootState e → 0 < e.y x := fun e he => by
      obtain ⟨_, _, _, _, _, hr, _⟩ := he
      exact hr.2.2 x
    have hyy : d.y x ≤ 17 / 16 * Real.exp (-Δ) * d'.y x := by
      have h1 : S x ^ 2 ≤ 17 / 16 := by linarith [(le_abs_self _).trans (hsmall x).1]
      have h2 := mul_le_mul_of_nonneg_right h1 (hy d' hd').le
      rw [hS2 x] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-Δ))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
      linarith
    have h4 : d.y x ^ 2 ≤ 2 * (Real.exp (-Δ) * d'.y x ^ 2) := by
      have h6 : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      refine (pow_le_pow_left₀ (hy d hd).le hyy 2).trans ?_
      rw [show (17 / 16 * Real.exp (-Δ) * d'.y x) ^ 2 =
        (289 / 256 * Real.exp (-Δ)) * (Real.exp (-Δ) * d'.y x ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    rw [RespData.mass, RespData.mass, hh]
    refine (mul_le_mul_of_nonneg_left h4 hh0.le).trans_eq ?_
    ring
  have hden : 0 < Real.sqrt d.h / R := div_pos (Real.sqrt_pos.2 hh0) hR
  have hsq : Real.sqrt d'.h = Real.sqrt d.h * Real.exp (-Δ / 2) := by
    rw [hh, Real.sqrt_mul hh0.le, ← Real.exp_half]
  have hlam1 : Real.sqrt d'.h / R' / (Real.sqrt d.h / R) ≤ 1 := by
    rw [div_le_one hden, div_le_div_iff₀ hR' hR, hsq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hRR (Real.sqrt_nonneg _)
  exact restart_spatial_step hd hd' hm S D1 hrel hmass hR
    (div_nonneg (div_nonneg (Real.sqrt_nonneg _) hR'.le) hden.le) hlam1
    (div_mul_cancel₀ _ hden.ne').symm hFam hdist hb hδ haE haτ haa hS8 hηS hL₂ hLη hcap hrow
    hC₁ hC₂

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- At a join with a root before it and an accepted jump, the state of the `ℰ`-process at the node
of the join is the continued state of the incoming state, and both states are positive
solutions. -/
private theorem restart_join_state {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (hγ : 0 < γ)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (J : ℕ)
    (hsome : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω J).isSome)
    (hj : JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) (ℰ J ω) (tStar 𝔟)) :
    stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J) =
        jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) (ℰ J ω) (tStar 𝔟) ∧
      RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) ∧
      RootState (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)) := by
  have e : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hjoin : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J) =
      jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J) (ℰ J ω) (tStar 𝔟) := by
    have h := stageData_join E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪 hY ω J
    rw [stagePreRoot_eq_E, ← stagePreE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs,
      ← stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs, e] at h
    exact h hsome hj
  have hroot : (stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k J)).isSome := by
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
    have e' : stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω J = stagePreOfE E 𝔪 γ m g ℰ k ω J (some ν) := by
      rw [stagePreE, hν]
    unfold stageRootE
    rw [ite_eq_right (not_lt.2 (hk.monotone (Nat.zero_le J))),
      restart_lastJoin hk le_rfl (hk (Nat.lt_succ_self J)), Nat.sub_self, hν]
    rw [e'] at hj
    simp only [baseRun, stagePostE, Option.bind_some, ite_eq_left hj, Option.isSome_some]
  refine ⟨hjoin, rowBarrier_preRS hs hk hγ h𝔪 hY h𝔟 J hsome, ?_⟩
  have h := (stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪 hY h𝔟 ω).2 (k J)
    (hk.monotone (Nat.zero_le J)) (by rw [stageRoot_eq_E, e]; exact hroot)
  rwa [← stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hs] at h

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stopped bundle at a node `i ≥ k₀` gives the node condition of the tests: a failed root
search has `ν = 0`, against `‖ν − m/Y‖ ≤ Δ < 1` of `Ordinary`. -/
theorem restart_stop (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hi : k 0 ≤ i) (hY : 0 < m.im)
    (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) (t8 : Tier8) (DS j30 j31 : ℝ) (A B : ℝ → ℝ)
    (Δ Cp : ℝ) (hΔ : Δ ≤ 1 / 4) (hCp : t2.Cpass ≤ Cp) (Fam : Set (Site l → ℝ)) (Mo : ℕ)
    (dF : RespData l) (sF : ℝ)
    (h : ProvBundleF t2 t4 t6 t8 ⟨𝔪, γ, 𝔟, m.im, l, DS, j30, j31, A, B, E, m⟩ Δ Fam Mo
      (clData E 𝔪 γ m.im (0, 0) (fun _ => m))
      ((clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E 𝔪 γ m.im (0, 0) (fun _ => m)).m)
      m dF sF (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    passDiagTests_stop E 𝔪 γ 𝔟 ρ t2.CP t8.C Δ Cp m g ℰ k ω i := by
  obtain ⟨hord, -, -, hP, -⟩ := h
  have hD : stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i =
      baseData (stageBaseE m.im ℰ ω (lastJoin k i + 1)) E 𝔪 γ m.im (gridX g γ i ω, gridTime g i)
        ((stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).getD 0) := by
    unfold stageDataE
    rw [ite_eq_right (not_lt.2 hi)]
  have hm : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).m = 𝔪 / m.im := by
    rw [hD]
    exact (restart_base _ _ _ _ _ _ _).1
  rw [ordinary_split] at hord
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -⟩ := hord
  refine ⟨?_, ⟨h1, h2, h3, h4, h5, h6.trans (h7.trans_eq (by rw [hm])), le_of_eq (by rw [hm]),
    h8, h9⟩, fun w hw x => (hP w (by exact_mod_cast hw) x).trans hCp⟩
  by_contra hr
  obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
  have hν : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).ν x = 0 := by
    rw [hD, Option.not_isSome_iff_eq_none.1 hr, (restart_base _ _ _ _ _ _ _).2.2.1]
    simp only [Option.getD_none, Pi.zero_apply, zero_div]
  have h := (h1 x).trans hΔ
  rw [hν, zero_sub, norm_neg] at h
  have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have h' := (Complex.abs_im_le_norm _).trans h
  rw [him, abs_one] at h'
  norm_num at h'

/-- The warm stage, §18.2 [inw:12.2]: over every frame with the record `UnitFrame.OK`, the spatial
tests restart at every join. -/
theorem restart_holds : FrameGen L3dUnit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ _ _ _ _ hU
  obtain ⟨hBase, hRoot, -, -, hDelta, -⟩ := hU
  intro t2 _ Ab hAb t4 _ Mo B₀ DS aρ CF Cc h5 τ b δ aac ap hτ hb _ hδ _ hap
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  have hAb0 : 0 < Ab := one_pos.trans_le hAb
  have hkw : 0 < kwExp := by norm_num [kwExp]
  -- the rate at the joins and the start of the ramp
  obtain ⟨aEnd, haEdef⟩ : ∃ a : ℝ, a = min (ap / 20) (τ * δ ^ b) := ⟨_, rfl⟩
  have haE : 0 < aEnd :=
    haEdef ▸ lt_min (by positivity) (mul_pos hτ (Real.rpow_pos_of_pos hδ _))
  have haτ : aEnd ≤ τ * δ ^ b := haEdef ▸ min_le_right _ _
  have haa : aEnd ≤ ap / 10 := by
    have : aEnd ≤ ap / 20 := haEdef ▸ min_le_left _ _
    linarith
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = aEnd * kwExp / (1600 * Ab) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ by positivity
  obtain ⟨ζm, hζ0, hζ2, hζτ, hζM, hζq, hζτq⟩ :=
    restart_rate (M := max (δ ^ b) (max aac ap)) hb hτ hδ (le_max_left _ _) hq
  have hlog1 : 0 ≤ Real.log (1 / ζm) :=
    Real.log_nonneg (by rw [le_div_iff₀ hζ0]; linarith)
  have hlog16 : 1 ≤ Real.log 16 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 16 * Real.log (1 / ζm) + 2000 * Real.log 16 := ⟨_, rfl⟩
  refine ⟨aEnd, ζm, aEnd / 2, L, haE, hζ0, by linarith, hζτ, ?_, half_pos haE, half_lt_self haE,
    by linarith, by linarith, ?_⟩
  · have e : aEnd * kwExp / (6400 * Ab) = q / 4 := by
      rw [hqdef]
      ring
    rw [e]
    exact hζM
  intro t6 ht6 htτ htb htδ _ htap htaE htζ _ htL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hL₂, -⟩ := ht6
  refine ⟨0, fun L₀ hL₀ Cs jmax _ _ => ⟨max (8 * (Real.exp (2 * τ) + 1)) (2 * t6.L₂ + 1), 1,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), one_pos, fun C ϑ h8 => ?_⟩⟩
  intro t8
  have hC₀' : max (8 * (Real.exp (2 * τ) + 1)) (2 * t6.L₂ + 1) ≤ t8.C := h8.2.2.1
  have hC1 : 2 * t6.L₂ ≤ t8.C := by
    have := (le_max_right _ _).trans hC₀'
    linarith
  have hC2 : 8 * (Real.exp (2 * τ) + 1) ≤ t8.C := (le_max_left _ _).trans hC₀'
  have hCpos : 0 < t8.C := lt_of_lt_of_le (by positivity) hC2
  have hϑ : 0 < t8.ϑ := h8.2.2.2.1
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (1 / 16) (1 / (4 * (t6.L₂ + 1))) := ⟨_, rfl⟩
  have hη : 0 < η := hηdef ▸ lt_min (by norm_num) (by positivity)
  have hη16 : η ≤ 1 / 16 := hηdef ▸ min_le_left _ _
  have hLη : t6.L₂ * η ≤ 1 / 4 := by
    have h : η ≤ 1 / (4 * (t6.L₂ + 1)) := hηdef ▸ min_le_right _ _
    refine (mul_le_mul_of_nonneg_left h hL₂.le).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- the thresholds
  obtain ⟨𝔪B, hB⟩ := hBase Ab
  obtain ⟨𝔪R, hR⟩ := hRoot Ab
  obtain ⟨𝔪D, hD⟩ := hDelta t8 hϑ hCpos (1 / 4) (by norm_num) Ab
  obtain ⟨C₁, A₁, Cst, Ag₀, -, -, -, -, hstepE⟩ := passDiagPath_step c₀ C₀ Ab B₀ (max 1 t2.Cpass) aρ
    hc₀ hC₀ hAb (by linarith) (le_max_left _ _) haρ
  have hnodeE := passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb (by linarith)
  obtain ⟨𝔟₀, h𝔟₀⟩ := eventually_atTop.1 (restart_join hb)
  have hnumE : ∀ᶠ 𝔪 : ℝ in atTop,
      128 * (𝔪 ^ (2 * B₀ + 2 + DS) * Real.exp (-(1 / 2) * 𝔪)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * B₀ + 2 + DS) (1 / 2)
      (by norm_num)).const_mul 128
    rw [mul_zero] at h
    exact h.eventually (eventually_le_nhds one_pos)
  obtain ⟨𝔟₁, h𝔟₁⟩ : ∃ x : ℝ, x = max 𝔟₀ 2 := ⟨_, rfl⟩
  have h𝔟₁2 : 2 ≤ 𝔟₁ := h𝔟₁ ▸ le_max_right _ _
  have h𝔟₁0 : 𝔟₀ ≤ 𝔟₁ := h𝔟₁ ▸ le_max_left _ _
  obtain ⟨𝔪₀, h𝔪₀⟩ := eventually_atTop.1 (hstepE.and (hnodeE.and (hnumE.and
    ((eventually_ge_atTop (64 : ℝ)).and ((eventually_ge_atTop (2 / η)).and
      ((eventually_ge_atTop (2 + 6 / c₀)).and ((eventually_ge_atTop (9 * C₀ ^ 2)).and
        (eventually_ge_atTop (𝔟₁ ^ Ab)))))))))
  refine ⟨max Ag₀ 100, max 𝔪₀ (max 𝔪B (max 𝔪R 𝔪D)),
    fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨hstep𝔪, hnode𝔪, hnum𝔪, h64, hη𝔪, hc𝔪, hC𝔪, h𝔟Ab⟩ := h𝔪₀ 𝔪 ((le_max_left _ _).trans h𝔪)
  have hmax : max 𝔪B (max 𝔪R 𝔪D) ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have hmax' : max 𝔪R 𝔪D ≤ 𝔪 := (le_max_right _ _).trans hmax
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, h𝔟2, h𝔪𝔟, -, hl63, hlB, -⟩, hmesh, hdiv⟩ :=
    hB B₀ L₀ (max Ag₀ 100) 𝔪 γ 𝔟 l E m n g N k ((le_max_left _ _).trans hmax) hfr
  obtain ⟨hYlo, hYhi, hre⟩ :=
    hR B₀ L₀ (max Ag₀ 100) 𝔪 γ 𝔟 l E m n g N k ((le_max_left _ _).trans hmax') hfr
  obtain ⟨-, hΔ⟩ :=
    hD B₀ L₀ (max Ag₀ 100) 𝔪 γ 𝔟 l E m n g N k ((le_max_right _ _).trans hmax') hfr
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hk : StrictMono k := hdiv.1
  have hkN : k N ≤ n := hdiv.2.1
  have hs0 : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hsw : gridTime g (k N) = 60 * Real.log 𝔪 := hdiv.2.2.2.1
  have hstage : ∀ J < N, L ≤ gridTime g (k (J + 1)) - gridTime g (k J) := fun J hJ =>
    le_trans (htL ▸ hL₀) (hdiv.2.2.2.2 J hJ).1
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪η : 𝔪⁻¹ ≤ η / 2 := by
    have h := inv_anti₀ (by positivity) hη𝔪
    rwa [inv_div] at h
  have h𝔟l : 𝔟₁ ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟0.le hAb0).1 (h𝔟Ab.trans h𝔪𝔟)
  have h𝔟join : 𝔟₀ ≤ 𝔟 := h𝔟₁0.trans h𝔟l
  have h𝔟1 : 1 < 𝔟 := by linarith
  -- the side, the mesh and the variance
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hγV : 1 ≤ γ * V := hV ▸ (one_le_pow₀ h𝔪1).trans hl63
  have hl64 : 𝔪 ^ (64 : ℝ) ≤ V := by
    rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ]
    calc 𝔪 ^ 63 * 𝔪 ≤ γ * V * 𝔪 := mul_le_mul_of_nonneg_right (hV ▸ hl63) h𝔪0.le
      _ = γ * 𝔪 * V := by ring
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right hγ𝔪 (hV ▸ sq_nonneg _)
      _ = V := one_mul V
  have hV1 : 1 ≤ V := (Real.one_le_rpow h𝔪1 (by norm_num)).trans hl64
  have hpow : ∀ e : ℝ, 19 ≤ e → V ^ (-e) ≤ 𝔪 ^ (-(1000 : ℝ)) := fun e he => by
    refine (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg he)).trans ?_
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) hl64 (by norm_num)).trans ?_
    rw [← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  have hρ : ρ ≤ 𝔪 ^ (-(1000 : ℝ)) := by
    have h := hpow aρ haρ
    rwa [hV] at h
  have hmeshV : g.mesh ≤ V ^ (-(100 : ℝ)) := by
    have h : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(max Ag₀ 100)) := hmesh
    rw [← hV] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  have hmeshμ : g.mesh ≤ 𝔪 ^ (-(1000 : ℝ)) := hmeshV.trans (hpow 100 (by norm_num))
  have hμ1 : 𝔪 ^ (-(1000 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num)
  have hvar : ∀ i, i < n → 0 < g.stepVarN γ i ∧ g.stepVarN γ i ≤ γ * g.mesh := fun i hi => by
    refine ⟨stb_stepVar_pos g hγ hi, (stb_stepVar g hγ.le i).2.trans ?_⟩
    obtain ⟨e1, e2⟩ := passDiagPath_time_step g i
    refine mul_le_mul ?_ e2 e1 hγ.le
    rw [remVar]
    exact mul_le_of_le_one_right hγ.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i)))
  have hdz : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), i < n →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      ∀ x, |gridX g γ (i + 1) ω x - gridX g γ i ω x| ≤ γ * 𝔪 ^ (-(400 : ℝ)) :=
    fun ω i hi hdraw x => by
      obtain ⟨hv0, hv⟩ := hvar i hi
      have h := congrFun (gridX_succ_sub g γ i hi ω) x
      rw [Pi.sub_apply] at h
      rw [h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hdraw x) (Real.sqrt_nonneg _)).trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
      refine (Real.rpow_le_rpow hv0.le (hv.trans (mul_le_mul_of_nonneg_left hmeshV hγ.le))
        (by norm_num)).trans ?_
      exact restart_draw_small hγ h𝔪1 hγV hl64
  have hidx : ∀ J < N, k J ≤ k (J + 1) - 1 ∧ k (J + 1) - 1 < k (J + 1) ∧
      k (J + 1) - 1 + 1 = k (J + 1) ∧ k (J + 1) - 1 < n := fun J hJ => by
    have h1 : k J < k (J + 1) := hk (Nat.lt_succ_self J)
    have h2 : k (J + 1) ≤ k N := hk.monotone (Nat.succ_le_of_lt hJ)
    omega
  -- the tests: the draw of the last step of each stage
  refine ⟨fun _ j => {ω | ∀ y, |drawAt ω (k (j + 1) - 1) y| ≤
      g.stepVarN γ (k (j + 1) - 1) ^ (-(1 / 12 : ℝ))},
    restart_draw_test P g hγ k hk N hkN 𝔪 DS _ fun j hj => ?_, ?_⟩
  · have hn := (hidx j hj).2.2.2
    exact restart_fail h𝔪1 (hvar _ hn).1
      ((hvar _ hn).2.trans ((mul_le_of_le_one_left ((passDiagPath_time_step g 0).1.trans
        (passDiagPath_time_step g 0).2) hγ1).trans hmeshμ)) (Nat.cast_nonneg l) hlB hnum𝔪
  intro ℰ hℰ A B hAB c d₀ c₀' ω j hj _ hT hJn
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hzr : ∀ s : ℝ, zetaRamp t6.ζm s s = ζm := fun s => by
    unfold zetaRamp
    rw [sub_self, zero_div, Real.exp_zero, mul_one, htζ]
    exact min_eq_right (hζ2.trans (by norm_num))
  have hramp : ∀ s₁ s : ℝ, 16 * Real.log (1 / ζm) ≤ s - s₁ → zetaRamp t6.ζm s₁ s = 1 :=
    fun s₁ s h => by
      rw [htζ]
      exact restart_ramp_one hζ0 h
  refine ⟨fun i hi0 hij _ hprovJ => ?_, fun j' hj'1 hj'j hprov _ => ?_⟩
  -- the restart at a stage start
  · intro hsF hlt
    dsimp only at hsF hlt hprovJ ⊢
    have hin : i ≤ n := hij.trans ((hk.monotone (Nat.succ_le_of_lt hj)).trans hkN)
    obtain ⟨J, hJ, hJdef⟩ : ∃ J, k J = i ∧ lastJoin k i = J := by
      refine ⟨_, ?_, rfl⟩
      have hle : k (lastJoin k i) ≤ i :=
        Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi0
      exact restart_time_inj g (hle.trans hin) hin hsF
    have hJ1 : J ≠ 0 := fun h => by
      rw [← hJ, h] at hlt
      have e : c.s₀ = gridTime g (k 0) := by
        rw [hs0]
        simp only [c, Ctx.s₀]
      rw [e] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨p, rfl⟩ : ∃ p, J = p + 1 := ⟨J - 1, by omega⟩
    have hJj : p + 1 ≤ j + 1 := hk.le_iff_le.1 (hJ ▸ hij)
    have hpN : p < N := by omega
    have hfz : lastJoin k (k (p + 1) - 1) = p :=
      restart_lastJoin hk (hidx p hpN).1 (hidx p hpN).2.1
    have hbundle := hprovJ (p + 1) hJ.le
    rw [hfz] at hbundle
    unfold ProvBundleF at hbundle
    dsimp only at hbundle
    obtain ⟨hord, -, -, -, -, -, hrowL, -⟩ := hbundle
    have h1 : zetaRamp t6.ζm (gridTime g (k p)) (gridTime g (k (p + 1))) = 1 := by
      refine hramp _ _ ?_
      have h := hstage p hpN
      linarith
    rw [h1] at hrowL
    rw [hsF, hzr, ← hJ]
    have hypre : ∀ x, |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)).y x - 1| ≤ 1 / 4 := fun x =>
      rowNode_y hY (fun x => (((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 hord).1.1 x).trans hΔ) x
    have hsome : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)).isSome := by
      by_contra h
      have h0 : (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)).y 0 = 0 := by
        rw [stagePreE, Option.not_isSome_iff_eq_none.1 h, stagePreOfE,
          (restart_base _ _ _ _ _ _ _).2.2.2]
        simp only [Option.getD_none, Pi.zero_apply, Complex.zero_im, zero_div]
      have h' := hypre 0
      rw [h0] at h'
      norm_num at h'
    obtain ⟨hjump, -, -, hweight⟩ := hJn (p + 1) hJj
    obtain ⟨hD', hPreRS, hDRS⟩ := restart_join_state hs hk hγ h𝔪0 hY h𝔟1 (p + 1) hsome hjump
    have hkeep := restart_jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)) (ℰ (p + 1) ω)
      (tStar 𝔟)
    have hDm : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (p + 1))).m =
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)).m := by
      rw [hD']
      exact hkeep.1
    have hDβ : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (p + 1))).β =
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)).β := by
      rw [hD']
      exact hkeep.2
    have hmove : ∀ x, ‖(stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (p + 1))).ν x -
        (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)).ν x‖ ≤
        |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (p + 1)).y x| * tStar 𝔟 := fun x => by
      rw [hD']
      exact rowNode_jump_nu _ _ hjump x
    have h30 : 30 * Real.log 𝔪 ≤ firstStart g k N (30 * Real.log 𝔪) :=
      restart_firstStart g k (by rw [hsw]; linarith [Real.log_nonneg h𝔪1])
    have h64DS : (64 : ℝ) ≤ 𝔪 ^ (DS + 4) := by
      refine h64.trans ?_
      conv_lhs => rw [← Real.rpow_one 𝔪]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    have hzq : (δ * ζm) ^ b ≤ t6.aEnd * kwExp / (1600 * Ab) / 4 := by
      rw [htaE, ← hqdef]
      exact hζq
    have hzτq : τ * (δ * ζm) ^ b ≤ t6.aEnd * kwExp / (1600 * Ab) / 4 := by
      rw [htaE, ← hqdef]
      exact hζτq
    rw [htb] at hweight hrowL ⊢
    rw [htδ, htτ] at hrowL ⊢
    exact (h𝔟₀ 𝔟 h𝔟join l _ _ hPreRS hDRS hDm hDβ hypre hmove A Ab t6.aEnd s₀
      (gridTime g (k (p + 1))) δ ζm τ 𝔪 DS (firstStart g k N (30 * Real.log 𝔪)) hweight
      (fun h => (hAB.2.2 _ (h30.trans h)).2) hδ hζ0 hζ2 hζτ.le hzq hzτq hrowL.2.1
      (fun h x => (hrowL.2.2 h x).trans_eq (one_mul _)) h𝔪0.le h64DS).2.2
  -- the first line of `SpatialFirst` at the incoming state of a join
  · dsimp only at hprov ⊢
    obtain ⟨J, rfl⟩ : ∃ J, j' = J + 1 := ⟨j' - 1, by omega⟩
    have hJj : J ≤ j := by omega
    have hJN : J < N := by omega
    obtain ⟨hn1, hn2, hn3, hn4⟩ := hidx J hJN
    obtain ⟨p, hp⟩ : ∃ p, p = k (J + 1) - 1 := ⟨_, rfl⟩
    rw [← hp] at hn1 hn2 hn3 hn4
    have hfz : lastJoin k p = J := restart_lastJoin hk hn1 hn2
    have hp0 : k 0 ≤ p := (hk.monotone (Nat.zero_le J)).trans hn1
    have hbundle := hprov p hp0 hn2
    rw [hfz] at hbundle
    have hstop := restart_stop E 𝔪 γ 𝔟 ρ m g ℰ k ω hp0 hY t2 t4 t6 t8 DS _ _ A B _
      (max 1 t2.Cpass) hΔ (le_max_right _ _) _ Mo _ _ hbundle
    unfold ProvBundleF at hbundle
    dsimp only at hbundle
    obtain ⟨hord, -, -, -, -, -, hrowL, -, hpass, -⟩ := hbundle
    have htk : gridTime g (p + 1) ≤ 60 * Real.log 𝔪 := by
      rw [hn3, ← hsw]
      exact stb_time_mono g (hk.monotone (Nat.succ_le_of_lt hJN))
    have hstept := passDiagPath_time_step g p
    have htp : gridTime g p ≤ gridTime g (p + 1) := by linarith [hstept.1]
    have htp0 : 0 ≤ gridTime g p := stb_time_nonneg g p
    have h1 : zetaRamp t6.ζm (gridTime g (k J)) (gridTime g p) = 1 := by
      refine hramp _ _ ?_
      have h := hstage J hJN
      rw [← hn3] at h
      linarith [hstept.2.trans (hmeshμ.trans hμ1)]
    rw [h1] at hrowL hpass
    have hdraw : ∀ y, |drawAt ω p y| ≤ g.stepVarN γ p ^ (-(1 / 12 : ℝ)) := by
      have h := hT J hJj
      rwa [Set.mem_ofPred_eq, ← hp] at h
    obtain ⟨ν, ν', hν, hbs, hRS', hy', -⟩ := hstep𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo
      hYhi hre n Ωs g E t2.CP t8.C (U.delta t8 𝔟 m.im) (max Ag₀ 100) ℰ k hk hs hΔ
      (le_max_left _ _) hmesh ω J p hn1 hn2 hn4 htp0 (htp.trans htk) htk hstop hdraw
    obtain ⟨ν₀, hν₀, hpt, hDn⟩ := hnode𝔪 γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre
      n Ωs g E aρ t2.CP t8.C (U.delta t8 𝔟 m.im) (max 1 t2.Cpass) ℰ k hk hs haρ hΔ
      (le_max_left _ _) ω J p hn1 hn2 htp0 (htp.trans htk) hstop
    obtain rfl : ν = ν₀ := Option.some.inj (hν.symm.trans hν₀)
    have hPre := (passDiagPath_next E 𝔪 γ 𝔟 ρ m g ℰ k hk ω hn1 hn2 hν hbs).2 hn3
    obtain ⟨hroot', hclose⟩ := restart_baseStep hbs
    rw [hDn] at hord hrowL hpass
    rw [← hn3, hPre]
    obtain ⟨H0, hH0⟩ : ∃ H0, H0 = stageBaseE m.im ℰ ω (J + 1) := ⟨_, rfl⟩
    rw [← hH0] at hord hrowL hpass hRS' hy' hroot' ⊢
    have hptreal := hpt.realSym
    have hptroot := hpt.root
    rw [← hH0] at hptreal hptroot
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = gridX g γ p ω := ⟨_, rfl⟩
    obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = gridX g γ (p + 1) ω := ⟨_, rfl⟩
    rw [← hZ] at hord hrowL hpass hptroot
    rw [← hZ'] at hRS' hy' hroot' ⊢
    obtain ⟨s, hsdef⟩ : ∃ s, s = gridTime g p := ⟨_, rfl⟩
    obtain ⟨s', hsdef'⟩ : ∃ s', s' = gridTime g (p + 1) := ⟨_, rfl⟩
    rw [← hsdef] at hord hrowL hpass hptroot htp htp0
    rw [← hsdef'] at hRS' hy' hroot' htk htp ⊢
    have hstep' : s' - s ≤ 𝔪 ^ (-(1000 : ℝ)) := by
      rw [hsdef, hsdef']
      exact hstept.2.trans hmeshμ
    have hfd := restart_base H0 E 𝔪 γ m.im (Z, s) ν
    have hfd' := restart_base H0 E 𝔪 γ m.im (Z', s') ν'
    have hshift : ∀ t, remVar γ t = remVar (1 / 𝔪) (t + Real.log (1 / (𝔪 * γ))) := fun t =>
      (remVar_shift h𝔪0 hγ hγ𝔪 t).2
    have hr : ∀ t, 0 < remVar γ t := fun t => mul_pos hγ (Real.exp_pos _)
    have hroot₂ : IsPositiveRoot (respHam' H0 Z') E
        (remVar (1 / 𝔪) (s' + Real.log (1 / (𝔪 * γ)))) ν' := by
      rw [← hshift]
      exact hroot'
    have hdRS : RootState (baseData H0 E 𝔪 γ m.im (Z, s) ν) := by
      rw [baseData_shift h𝔪0 hγ]
      exact passDiagNode_baseRoot hptreal hpt.γ_pos hY _ _ hptroot
    obtain ⟨S, hS⟩ : ∃ S : Site l → ℝ, ∀ x,
        S x = Real.sqrt (remVar γ s * (ν x).im) / Real.sqrt (remVar γ s' * (ν' x).im) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨D1, hD1⟩ : ∃ D1 : Site l → ℝ, ∀ x,
        D1 x = (Z' x - Z x - (remVar γ s' * (ν' x).re - remVar γ s * (ν x).re)) /
          (remVar γ s' * (ν' x).im) := ⟨_, fun _ => rfl⟩
    have hrel := Anderson2D.Stage.restart_C_inv_step (H0 := H0) (E := E) (one_div_pos.2 h𝔪0) hY
      (Z, s + Real.log (1 / (𝔪 * γ))) (Z', s' + Real.log (1 / (𝔪 * γ))) ν ν' hptroot hroot₂ S D1
      (fun x => by rw [hS x, hshift s, hshift s'])
      (fun x => by rw [hD1 x, hshift s, hshift s'])
    rw [← baseData_shift h𝔪0 hγ, ← baseData_shift h𝔪0 hγ] at hrel
    have hS2 : ∀ x, S x ^ 2 = remVar γ s * (ν x).im / (remVar γ s' * (ν' x).im) := fun x => by
      rw [hS x, div_pow, Real.sq_sqrt (mul_nonneg (hr s).le (hptroot.2.2 x).le),
        Real.sq_sqrt (mul_nonneg (hr s').le (hroot'.2.2 x).le)]
    have hdy : ∀ x, |(ν x).im / m.im - 1| ≤ 1 / 4 ∧ |(ν x).re| ≤ 𝔪 := fun x => by
      have h := (((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 hord).1.1 x).trans hΔ
      rw [hfd.2.2.1 x, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le,
        div_le_iff₀ hY] at h
      have him := (Complex.abs_im_le_norm (ν x - m)).trans h
      have hre' := (Complex.abs_re_le_norm (ν x - m)).trans h
      rw [Complex.sub_im] at him
      rw [Complex.sub_re] at hre'
      constructor
      · rw [div_sub_one hY.ne', abs_div, abs_of_pos hY, div_le_iff₀ hY]
        exact him
      · have h2 : |(ν x).re| ≤ 1 / 4 * m.im + |m.re| := by
          linarith [abs_sub_abs_le_abs_sub (ν x).re m.re]
        have h3 : C₀ * (2 + Real.log 𝔪) ≤ 2 * (C₀ * Real.sqrt 𝔪) := by
          have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h𝔪0)
          rw [Real.log_sqrt h𝔪0.le] at h4
          have h5 : 2 + Real.log 𝔪 ≤ 2 * Real.sqrt 𝔪 := by linarith
          exact (mul_le_mul_of_nonneg_left h5 hC₀.le).trans_eq (by ring)
        have h5 : 3 * C₀ ≤ Real.sqrt 𝔪 := by
          rw [Real.le_sqrt (by positivity) h𝔪0.le]
          linarith [show (3 * C₀) ^ 2 = 9 * C₀ ^ 2 by ring]
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg 𝔪)
        rw [Real.mul_self_sqrt h𝔪0.le] at h6
        have h7 : 0 ≤ C₀ * Real.sqrt 𝔪 := mul_nonneg hC₀.le (Real.sqrt_nonneg _)
        linarith
    have hsmall : ∀ x, |S x ^ 2 - 1| ≤ 𝔪⁻¹ ∧ |D1 x| ≤ 𝔪⁻¹ := fun x => by
      have hy2 : 1 / 2 ≤ (ν' x).im / m.im := by
        have h := hy' x
        rwa [hfd'.2.2.2] at h
      have him : |(ν' x).im - (ν x).im| ≤ ρ := by
        have h := (Complex.abs_im_le_norm (ν' x - ν x)).trans (hclose x)
        rwa [Complex.sub_im] at h
      have hre' : |(ν' x).re - (ν x).re| ≤ ρ := by
        have h := (Complex.abs_re_le_norm (ν' x - ν x)).trans (hclose x)
        rwa [Complex.sub_re] at h
      have hz : |Z' x - Z x| ≤ γ * 𝔪 ^ (-(400 : ℝ)) := by
        rw [hZ, hZ']
        exact hdz ω p hn4 hdraw x
      rw [hS2 x, hD1 x]
      exact restart_small (c₀ := c₀) (Y := m.im) hc₀ h64 hγ hc𝔪 hYlo (hdy x).1 hy2 hρ him hre'
        (hdy x).2 htp0 htp htk hstep' hz
    have hΔs : 0 ≤ s' - s := sub_nonneg.2 htp
    have hmm : (baseData H0 E 𝔪 γ m.im (Z', s') ν').m = (baseData H0 E 𝔪 γ m.im (Z, s) ν).m := by
      rw [hfd.1, hfd'.1]
    have hββ : (baseData H0 E 𝔪 γ m.im (Z', s') ν').β =
        (baseData H0 E 𝔪 γ m.im (Z, s) ν).β * Real.exp (-(s' - s)) := by
      have e : remVar γ s' = remVar γ s * Real.exp (-(s' - s)) := by
        rw [remVar, remVar, mul_assoc, ← Real.exp_add, show -s + -(s' - s) = -s' by ring]
      rw [hfd.2.1, hfd'.2.1]
      dsimp only
      rw [e, mul_assoc]
    have hSy : ∀ x, S x ^ 2 * (baseData H0 E 𝔪 γ m.im (Z', s') ν').y x =
        Real.exp (s' - s) * (baseData H0 E 𝔪 γ m.im (Z, s) ν).y x := fun x => by
      have e : remVar γ s = remVar γ s' * Real.exp (s' - s) := by
        rw [remVar, remVar, mul_assoc, ← Real.exp_add, show -s' + (s' - s) = -s by ring]
      have h1 : (ν' x).im ≠ 0 := (hroot'.2.2 x).ne'
      have h2 : remVar γ s' ≠ 0 := (hr s').ne'
      rw [hS2 x, hfd.2.2.2, hfd'.2.2.2, e]
      field_simp
    have hS0 : ∀ x, 0 ≤ S x := fun x => by
      rw [hS x]
      exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hcap : ∀ w : ℝ, 1 ≤ w → ∀ a' : ℝ, 0 ≤ a' → a' ≤ ap / 10 → ∀ F ∈ (Fam : Set (Site l → ℝ)),
        ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        OpNormLe ((w : ℂ) •
          (expWeight (baseData H0 E 𝔪 γ m.im (Z, s) ν) a' b (capLen 𝔟 s₀ s) σ F *
            passiveC (baseData H0 E 𝔪 γ m.im (Z, s) ν).C w *
            expWeight (baseData H0 E 𝔪 γ m.im (Z, s) ν) a' b (capLen 𝔟 s₀ s) (-σ) F)) t6.L₂ :=
      fun w hw a' ha0 ha1 F hF σ hσ => by
        have hpr : a' ≤ passRate 𝔪 t6.ap w := by
          rw [htap]
          refine ha1.trans ?_
          unfold passRate
          split_ifs <;> linarith
        have h := (hpass w hw a' ha0 hpr F hF σ hσ).1
        simp only [conjW, htb, Real.one_rpow, mul_one] at h
        exact h
    rw [htb, htaE]
    rw [htδ, htb, htτ] at hrowL
    exact restart_step_line hdRS hRS' hΔs hmm hββ S D1 hrel hS0 hSy hsmall h𝔪η hη16
      (R := capLen 𝔟 s₀ s) (lt_of_lt_of_le one_pos (le_max_left _ _))
      (lt_of_lt_of_le one_pos (le_max_left _ _)) (restart_length h𝔟0.le htp)
      (fun F hF x => (hFam.1 F hF).1 x) hFam.2.1 hb hδ haE haτ haa hL₂.le hLη hcap hrowL.2.1
      hC1 hC2

end

end AndersonEdge
