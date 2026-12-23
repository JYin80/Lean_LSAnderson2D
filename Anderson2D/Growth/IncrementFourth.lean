module

public import Anderson2D.Resp.Discard

/-!
# The fourth norm of a discarded vector along a leg

One grid step of a run, and the contact argument for `f = ‖RGv‖⁴_{4,c}` below a fixed bound of
`r = ‖RGv‖²`, for (32.10) [growth:increments].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.Resp
open Filter

noncomputable section

namespace Anderson2D.Growth

section Step

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run hypotheses depend on the failure power only through `max (D + 2) (A_F + 4)`: the power
may be raised up to `A_F + 2`, and the size threshold lowered. -/
theorem increment_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D D' : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) (hD : D' ≤ AF + 2) :
    RunHyps r gp aH Ng N0' AF D' := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5, s6, s7, le_trans ?_ s8, s9⟩, h6, h7⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    exact one_le_pow₀ this
  have hNg : 1 ≤ Ng := hl1.trans s5
  have hmax : max (D' + 2) (AF + 4) ≤ max (D + 2) (AF + 4) :=
    max_le (le_trans (by linarith) (le_max_right _ _)) (le_max_right _ _)
  unfold truncCap
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith)
    (Real.log_nonneg hNg)))

/-- The clock and the step variance of one grid step: `0 ≤ Δ ≤ N_g^{-(2A_F+36)}`, `0 ≤ v ≤ β_sΔ ≤ Δ`
and `|v - β_sΔ| ≤ γΔ²`. -/
theorem increment_node {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hAF : 0 ≤ AF) (i : ℕ) :
    0 ≤ r.t (i + 1) - r.t i ∧ r.t (i + 1) - r.t i ≤ Ng ^ (-(2 * AF + 36)) ∧
      0 ≤ r.g.stepVarN r.γ (r.k₀ + i) ∧ r.g.stepVarN r.γ (r.k₀ + i) ≤ r.t (i + 1) - r.t i ∧
      r.g.stepVarN r.γ (r.k₀ + i) ≤ remVar r.γ (r.t i) * (r.t (i + 1) - r.t i) ∧
      |r.g.stepVarN r.γ (r.k₀ + i) - remVar r.γ (r.t i) * (r.t (i + 1) - r.t i)| ≤
        r.γ * (r.t (i + 1) - r.t i) ^ 2 := by
  obtain ⟨-, -, -, -, ⟨hγ0, hγ1, -, -, hVNg, hmesh, -, -, -⟩, -, -⟩ := h
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    exact one_le_pow₀ this
  have hNg1 : 1 ≤ Ng := hl1.trans hVNg
  have hNg0 : 0 < Ng := by linarith
  obtain ⟨s, hsk⟩ : ∃ s : ℕ → ℝ, ∀ i, s i = gridTime r.g (r.k₀ + i) := ⟨_, fun _ => rfl⟩
  have hst : ∀ i, r.t i = s i := fun i => (hsk i).symm
  have hsk' : ∀ i, s (i + 1) = gridTime r.g (r.k₀ + i + 1) := fun i => hsk (i + 1)
  rw [hst, hst]
  have hs0 : 0 ≤ s i := by rw [hsk]; exact chain_time_nonneg _ _
  have hβ0 : 0 < remVar r.γ (s i) := mul_pos hγ0 (Real.exp_pos _)
  have hβγ : remVar r.γ (s i) ≤ r.γ :=
    mul_le_of_le_one_right hγ0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hs0))
  have hM0 : 0 ≤ Ng ^ (-(2 * AF + 36)) := Real.rpow_nonneg hNg0.le _
  by_cases hkn : r.k₀ + i < n
  swap
  · have hv : r.g.stepVarN r.γ (r.k₀ + i) = 0 := by simp [GridNodes.stepVarN, hkn]
    have hΔ : s (i + 1) - s i = 0 := by
      have : gridTime r.g (r.k₀ + i + 1) = gridTime r.g (r.k₀ + i) := by
        unfold gridTime
        congr 1
        ext
        simp only
        omega
      rw [hsk', hsk, this, sub_self]
    rw [hv, hΔ]
    exact ⟨le_rfl, hM0, le_rfl, le_rfl, by simp, by simp⟩
  obtain ⟨hlt, hstepM⟩ := i9_step r.g hkn
  have hΔ0 : 0 ≤ s (i + 1) - s i := by rw [hsk', hsk]; linarith
  have hΔM : s (i + 1) - s i ≤ Ng ^ (-(2 * AF + 36)) := by
    rw [hsk', hsk]; exact hstepM.trans hmesh
  have hΔ1 : s (i + 1) - s i ≤ 1 :=
    hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hv : r.g.stepVarN r.γ (r.k₀ + i) =
      remVar r.γ (s i) * (1 - Real.exp (-(s (i + 1) - s i))) := by
    have e : r.g.stepVarN r.γ (r.k₀ + i) = remVar r.γ (s i) - remVar r.γ (s (i + 1)) := by
      have e1 : gridTime r.g (r.k₀ + i + 1) = r.g.time (⟨r.k₀ + i, hkn⟩ : Fin n).succ := by
        unfold gridTime
        congr 1
        ext
        simp only [Fin.val_succ]
        omega
      have e0 : gridTime r.g (r.k₀ + i) = r.g.time (⟨r.k₀ + i, hkn⟩ : Fin n).castSucc := by
        unfold gridTime
        congr 1
        ext
        simp only [Fin.val_castSucc]
        omega
      rw [hsk', hsk, e0, e1]
      simp [GridNodes.stepVarN, hkn, GridNodes.stepVar]
    rw [e]
    unfold remVar
    rw [show -s (i + 1) = -s i + -(s (i + 1) - s i) by ring, Real.exp_add]
    ring
  have he1 : 0 ≤ 1 - Real.exp (-(s (i + 1) - s i)) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hΔ0)
    linarith
  have he2 : 1 - Real.exp (-(s (i + 1) - s i)) ≤ s (i + 1) - s i := by
    linarith [Real.add_one_le_exp (-(s (i + 1) - s i))]
  have hv0 : 0 ≤ r.g.stepVarN r.γ (r.k₀ + i) := by rw [hv]; exact mul_nonneg hβ0.le he1
  have hvβ : r.g.stepVarN r.γ (r.k₀ + i) ≤ remVar r.γ (s i) * (s (i + 1) - s i) := by
    rw [hv]
    exact mul_le_mul_of_nonneg_left he2 hβ0.le
  refine ⟨hΔ0, hΔM, hv0, hvβ.trans ?_, hvβ, ?_⟩
  · exact mul_le_of_le_one_left hΔ0 (hβγ.trans hγ1)
  · rw [hv]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -(s (i + 1) - s i))
      (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
    have e : remVar r.γ (s i) * (1 - Real.exp (-(s (i + 1) - s i))) -
        remVar r.γ (s i) * (s (i + 1) - s i) =
        -(remVar r.γ (s i) * (Real.exp (-(s (i + 1) - s i)) - 1 - -(s (i + 1) - s i))) := by
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hβ0]
    rw [neg_sq] at h
    exact mul_le_mul hβγ h (abs_nonneg _) hγ0.le

/-- A grid step stays in every ball of radius `ρ ≥ N_g^{-A_F}`, in time and in the potential, with
a margin `N_g^{-17}`. -/
theorem increment_ball {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hAF : 0 ≤ AF) (i : ℕ) :
    r.t (i + 1) - r.t i ≤ Ng ^ (-(AF + 17)) ∧
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) * r.x ≤ Ng ^ (-(AF + 17)) := by
  obtain ⟨hΔ0, hΔM, hv0, hvΔ, -, -⟩ := increment_node h hAF i
  obtain ⟨-, -, -, -, ⟨hγ0, hγ1, -, -, hVNg, hmesh, hx1, -, hxNg⟩, -, -⟩ := h
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    exact one_le_pow₀ this
  have hNg1 : 1 ≤ Ng := hl1.trans hVNg
  have hNg0 : 0 < Ng := by linarith
  constructor
  · exact hΔM.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  · have h1 : Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) ≤ Ng ^ (-(AF + 18)) := by
      rw [Real.sqrt_le_left (Real.rpow_nonneg hNg0.le _), ← Real.rpow_natCast (Ng ^ _) 2,
        ← Real.rpow_mul hNg0.le]
      refine (hvΔ.trans hΔM).trans_eq ?_
      congr 1
      push_cast
      ring
    have h2 : r.x ≤ Ng := by nlinarith
    refine le_trans (mul_le_mul h1 h2 (by linarith) (Real.rpow_nonneg hNg0.le _)) ?_
    rw [← Real.rpow_add_one hNg0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)

omit [∀ k, MeasurableSpace (Ωs k)] in
open scoped Classical in
/-- One step of the potential of an alive run inside its guard. -/
theorem increment_st_succ (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (h1 : (r.st ω i).1 = true) (h2 : (r.st ω i).2 ∈ r.guard ω (r.k₀ + i)) :
    (r.st ω (i + 1)).2 = (r.st ω i).2 + (if drawAt ω (r.k₀ + i) ∈ gaussFreezeSet r.x then
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) • drawAt ω (r.k₀ + i) else 0) := by
  change (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (i + 1)).2 = _
  rw [frozenSeq]
  simp only
  split_ifs with hc hb hb
  · rfl
  · exact absurd hc.2.2 hb
  · exact absurd ⟨h1, h2, hb⟩ hc
  · rw [add_zero]
    rfl

/-- The drift of `Y = f/(HB²)` below `Y = 1`, for `r ≤ B` and `H = 256C²`. -/
private theorem increment_drift {R F B H C γ gF : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F) (hB : 0 < B)
    (hC : 1 ≤ C) (hH : H = 256 * C ^ 2) (hγs : Real.sqrt γ ≤ 1 / (16 * C)) (hRB : R ≤ B)
    (hFB : F ≤ H * B ^ 2)
    (hgF : gF ≤ -F + C * Real.sqrt F * R + C * Real.sqrt γ * F ^ (3 / 4 : ℝ) * Real.sqrt R) :
    1 / (H * B ^ 2) * gF ≤ 1 / 2 * (1 / 4 - 1 / (H * B ^ 2) * F) := by
  have hC0 : 0 < C := by linarith
  have hH1 : 1 ≤ H := by rw [hH]; nlinarith
  have hH0 : 0 < H := by linarith
  have hsF : Real.sqrt F ≤ 16 * C * B := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hFB.trans_eq ?_
    rw [hH]; ring
  have h1 : C * Real.sqrt F * R ≤ 1 / 16 * (H * B ^ 2) := by
    calc C * Real.sqrt F * R ≤ C * (16 * C * B) * B := by gcongr
      _ = 1 / 16 * (H * B ^ 2) := by rw [hH]; ring
  have h2 : F ^ (3 / 4 : ℝ) * Real.sqrt R ≤ H * B ^ 2 := by
    have h3 : F ^ (3 / 4 : ℝ) ≤ (H * B ^ 2) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hF hFB (by norm_num)
    have h4 : Real.sqrt R ≤ (H * B ^ 2) ^ (1 / 4 : ℝ) := by
      have h5 : Real.sqrt B = (B ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le, Real.sqrt_eq_rpow]
        norm_num
      refine (Real.sqrt_le_sqrt hRB).trans ?_
      rw [h5]
      exact Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_left (by positivity) hH1)
        (by norm_num)
    refine (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have h3 : C * Real.sqrt γ * F ^ (3 / 4 : ℝ) * Real.sqrt R ≤ 1 / 16 * (H * B ^ 2) := by
    have h4 : C * Real.sqrt γ ≤ 1 / 16 := by
      rw [le_div_iff₀ (by positivity)] at hγs
      linarith
    calc C * Real.sqrt γ * F ^ (3 / 4 : ℝ) * Real.sqrt R
        = C * Real.sqrt γ * (F ^ (3 / 4 : ℝ) * Real.sqrt R) := by ring
      _ ≤ 1 / 16 * (H * B ^ 2) :=
        mul_le_mul h4 h2 (mul_nonneg (Real.rpow_nonneg hF _) (Real.sqrt_nonneg _)) (by norm_num)
  have hP : 0 < H * B ^ 2 := by positivity
  have h5 : 1 / (H * B ^ 2) * gF ≤
      1 / (H * B ^ 2) * (-F + 1 / 16 * (H * B ^ 2) + 1 / 16 * (H * B ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : 1 / (H * B ^ 2) * (-F + 1 / 16 * (H * B ^ 2) + 1 / 16 * (H * B ^ 2)) =
      -(1 / (H * B ^ 2) * F) + 1 / 8 := by
    field_simp
    ring
  have h7 : 0 ≤ 1 / (H * B ^ 2) * F := by positivity
  linarith

end Step

/-- A joint cap of a multiple. -/
private theorem increment_cap_mul {l : ℕ} [NeZero l] {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ}
    {s ρ K a K' : ℝ} (h : JointCap F Z s ρ K) (ha : 0 ≤ a) (hK : a * K ≤ K') :
    JointCap (fun p => a * F p) Z s ρ K' := by
  intro Z' s' h1 h2
  obtain ⟨hd, hb⟩ := h Z' s' h1 h2
  refine ⟨contDiffAt_const.mul hd, fun i hi => ?_⟩
  have hi3 : i ≤ 3 := (Finset.mem_Icc.1 hi).2
  have e := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := a)
    (hd.of_le (show ((i : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ) from Nat.cast_le.2 hi3))
  simp only [smul_eq_mul] at e
  rw [e, norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (hb i hi) ha).trans hK

set_option maxHeartbeats 1000000 in
-- one stopped process, all its step estimates in one proof
/-- The fourth norm along a leg (§32): as long as `‖RGv‖² ≤ B`, the fourth norm
`‖RGv‖⁴_{4,c}` started below `HB²/8` stays below `HB²`, up to and including the stop, except with
probability `V^{-D}`. The bound `B > 0` is arbitrary and `H` depends on the guard alone. -/
theorem increment_fourth (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ aH D : ℝ, 0 < D → ∃ cvol : ℝ, 0 < cvol ∧
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (v : GridSpace (Site l) n Ωs → Site l → ℝ) (B : ℝ),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      Measurable[gridPast r.k₀] v → 0 < B →
      gridMeasure P {ω | Fq (r.dat ω 0) (realVec (v ω)) ≤ H * B ^ 2 / 8 ∧
        (∀ j < τ ω, Rq (r.dat ω j) (realVec (v ω)) ≤ B) ∧
        ∃ j ≤ τ ω, H * B ^ 2 ≤ Fq (r.dat ω j) (realVec (v ω))} ≤
        ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) := by
  obtain ⟨Cs₂, hCs₂, hgF⟩ := dynamics_genF gp hgp
  obtain ⟨C, hCdef⟩ : ∃ C, C = max Cs₂ 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCdef]; exact le_max_right _ _
  have hC0 : 0 < C := by linarith
  have hCs2C : Cs₂ ≤ C := by rw [hCdef]; exact le_max_left _ _
  obtain ⟨H, hHdef⟩ : ∃ H, H = 256 * C ^ 2 := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hHdef]; nlinarith
  have hH0 : 0 < H := by linarith
  refine ⟨H, hH1, fun aH D hD => ?_⟩
  obtain ⟨c, hc, a₀, a, C₀, hcaps⟩ := dynamics_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  have hD6 : 0 < D + 6 := by linarith
  obtain ⟨cvol, hcv⟩ : ∃ cvol, cvol = 1 / (512 * C ^ 2 * (D + 6)) := ⟨_, rfl⟩
  have hcv0 : 0 < cvol := by rw [hcv]; positivity
  refine ⟨cvol, hcv0, max a₀ 0 + 4 * max a 0 + 2, fun AF hAF => ?_⟩
  obtain ⟨N0r, hratio⟩ := ratio_noCrossing
  obtain ⟨C1, hC1def⟩ : ∃ C1, C1 = max C₀ 1 := ⟨_, rfl⟩
  have hC11 : 1 ≤ C1 := by rw [hC1def]; exact le_max_right _ _
  refine ⟨max N0r (max (1 / c) (max C1 (max (64 * D ^ 2) 16))), ?_⟩
  intro l _ n Ωs _ P _ r Ng τ v B hRH hvol hτ hAl hv hB0
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  have hAF0 : 0 ≤ AF := by
    have := le_max_right a₀ 0
    have := le_max_right a 0
    linarith
  have hnode := increment_node hRH hAF0
  have hball := increment_ball hRH hAF0
  have hRH' := hRH
  obtain ⟨hgpr, hB, hz, hBase, hGS, hE, hgn⟩ := hRH'
  obtain ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩ := hGS
  -- sizes
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := by rw [hVdef]; exact one_le_pow₀ hl1
  have hV0 : 0 < V := by linarith
  rw [← hVdef] at hγV hVNg ⊢
  obtain ⟨p, hpdef⟩ : ∃ p, p = pVol l := ⟨_, rfl⟩
  have hpV' : p = 1 + Real.log V := by rw [hpdef, hVdef]; rfl
  have hp1 : 1 ≤ p := by
    have := Real.log_nonneg hV1
    linarith
  have hpV : p ≤ V := by
    have := Real.log_le_sub_one_of_pos hV0
    linarith
  have hNN : max (1 / c) (max C1 (max (64 * D ^ 2) 16)) ≤ Ng := (le_max_right _ _).trans hN0
  have hNr : N0r ≤ Ng := (le_max_left _ _).trans hN0
  have hNc : 1 / c ≤ Ng := (le_max_left _ _).trans hNN
  have hNC : C1 ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hNN
  have hND : 64 * D ^ 2 ≤ Ng :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNN
  have hN16 : 16 ≤ Ng :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hNN
  have hNg1 : 1 ≤ Ng := by linarith
  have hNg0 : 0 < Ng := by linarith
  have hpN : p ≤ Ng := hpV.trans hVNg
  have hγp : r.γ * p ≤ cvol := by
    rw [← hpdef, le_div_iff₀ hγ0] at hvol
    linarith
  have hγc : r.γ ≤ cvol := (le_mul_of_one_le_right hγ0.le hp1).trans hγp
  have hsγ : 0 ≤ Real.sqrt r.γ := Real.sqrt_nonneg _
  have hγs : Real.sqrt r.γ ≤ 1 / (16 * C) := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (hγc.trans_eq hcv).trans ?_
    rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 0 < C ^ 2 := by positivity
    nlinarith
  -- the processes
  set θv : GridSpace (Site l) n Ωs →
      {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) :=
    fun ω => (⟨r.H0 ω, hB.2 ω⟩, realVec (v ω)) with hθv
  clear_value θv
  have hθm : Measurable[gridPast r.k₀] θv := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast r.k₀
    rw [hθv]
    have h2 : Measurable fun ω => realVec (v ω) :=
      Measurable.of_eval fun a => Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp hv)
    exact hB.1.subtype_mk.prodMk h2
  set F : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      (Site l → ℝ) × ℝ → ℝ := fun q z => Fq (stateData' q.1.val r.E r.γ z) q.2 with hFdef
  clear_value F
  have hFv : ∀ ω, F (θv ω) = fun z => Fq (stateData' (r.H0 ω) r.E r.γ z) (realVec (v ω)) :=
    fun ω => by rw [hFdef, hθv]
  obtain ⟨-, hFm⟩ := discard_meas (l := l) r.E r.γ hγ0
  have hF0 : ∀ q z, 0 ≤ F q z := fun q z => by
    rw [hFdef]
    exact Finset.sum_nonneg fun a _ => div_nonneg (by positivity)
      (mul_nonneg (div_nonneg (mul_pos hγ0 (Real.exp_pos _)).le (one_div_pos.2 hγ0).le)
        (sq_nonneg _))
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / (H * B ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  set ΦY : {M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ) →
      (Site l → ℝ) × ℝ → ℝ := fun q z => w * F q z with hΦY
  clear_value ΦY
  have eY : ∀ ω, ΦY (θv ω) = fun p => w * F (θv ω) p := fun ω => by rw [hΦY]
  have hΦYm : Measurable fun q : ({M : Matrix (Site l) (Site l) ℂ // RealSym M} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => ΦY q.1 q.2 := by
    simp only [hΦY, hFdef]
    exact measurable_const.mul hFm
  set Z : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun i ω => (r.st ω i).2 with hZdef
  set s : ℕ → ℝ := fun i => r.t i with hsdef
  clear_value Z s
  have hsk : ∀ i, s i = gridTime r.g (r.k₀ + i) := fun i => by rw [hsdef]; rfl
  have hsk' : ∀ i, s (i + 1) = gridTime r.g (r.k₀ + i + 1) := fun i => by rw [hsk]; rfl
  have hst : ∀ i, r.t i = s i := fun i => by rw [hsdef]
  simp only [hst] at hnode hball
  have hs00 : ∀ i, 0 ≤ s i := fun i => by
    rw [hsk]
    exact chain_time_nonneg _ _
  have hFdat : ∀ ω m, F (θv ω) (Z m ω, s m) = Fq (r.dat ω m) (realVec (v ω)) := fun ω m => by
    rw [hFv, hZdef, hsdef]
    rfl
  have hadap := fun i => run_adapted gp aH D l n Ωs r Ng _ AF (fun ω => realVec (v ω)) i hRH
    (by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast r.k₀
      exact Measurable.of_eval fun a =>
        Complex.measurable_ofReal.comp ((measurable_pi_apply a).comp hv))
  have hZm : ∀ i, Measurable[gridPast (r.k₀ + i)] (Z i) := fun i => by
    rw [hZdef]
    exact (hadap i).1
  set Y : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => ΦY (θv ω) (Z i ω, s i) with hYdef
  clear_value Y
  have hYF : ∀ i ω, Y i ω = w * Fq (r.dat ω i) (realVec (v ω)) := fun i ω => by
    rw [hYdef]
    simp only [hΦY]
    rw [hFdat]
  have hYm : ∀ i, Measurable[gridPast (r.k₀ + i)] (Y i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + i)
    rw [hYdef]
    exact hΦYm.comp ((hθm.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).prodMk
      ((hZm i).prodMk measurable_const))
  set G : ℕ → Set (GridSpace (Site l) n Ωs) := fun i =>
    {ω | i < τ ω ∧ Rq (r.dat ω i) (realVec (v ω)) ≤ B ∧ Y i ω < 1} with hGdef
  clear_value G
  have hGmem : ∀ i ω, ω ∈ G i ↔
      i < τ ω ∧ Rq (r.dat ω i) (realVec (v ω)) ≤ B ∧ Y i ω < 1 := fun i ω => by
    rw [hGdef]
    exact Iff.rfl
  have hGm : ∀ i, MeasurableSet[gridPast (r.k₀ + i)] (G i) := fun i => by
    rw [hGdef]
    exact (unifLegGood_lt_meas r hτ i).inter
      ((measurableSet_le (hadap i).2.2.1 measurable_const).inter
        (measurableSet_lt (hYm i) measurable_const))
  -- the caps on `G i`
  obtain ⟨K, hKdef⟩ : ∃ K, K = C1 * V ^ max a 0 := ⟨_, rfl⟩
  have hVa1 : 1 ≤ V ^ max a 0 := Real.one_le_rpow hV1 (le_max_right _ _)
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    exact one_le_mul_of_one_le_of_one_le hC11 hVa1
  have hK0 : 0 ≤ K := by linarith
  have hKN : K ≤ Ng ^ AF := by
    have h1 : V ^ max a 0 ≤ Ng ^ max a 0 := Real.rpow_le_rpow hV0.le hVNg (le_max_right _ _)
    have h2 : K ≤ Ng * Ng ^ max a 0 := by
      rw [hKdef]
      exact mul_le_mul hNC h1 (by positivity) hNg0.le
    refine h2.trans ?_
    rw [mul_comm, ← Real.rpow_add_one hNg0.ne']
    refine Real.rpow_le_rpow_of_exponent_le hNg1 ?_
    have := le_max_right a₀ 0
    have := le_max_right a 0
    linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = c * V ^ (-a₀) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact mul_pos hc (Real.rpow_pos_of_pos hV0 _)
  have hρN : Ng ^ (-AF) ≤ ρ := by
    have hcN : Ng⁻¹ ≤ c := by
      rw [inv_eq_one_div, div_le_iff₀ hNg0]
      rw [div_le_iff₀ hc] at hNc
      linarith
    have h2 : (Ng ^ max a₀ 0)⁻¹ ≤ V ^ (-a₀) := by
      have h3 : V ^ a₀ ≤ Ng ^ max a₀ 0 :=
        (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
          (Real.rpow_le_rpow hV0.le hVNg (le_max_right _ _))
      rw [Real.rpow_neg hV0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hV0 _) h3
    have h1 : Ng ^ (-(1 + max a₀ 0)) ≤ ρ := by
      rw [Real.rpow_neg hNg0.le, Real.rpow_add hNg0, Real.rpow_one, mul_inv, hρdef]
      exact mul_le_mul hcN h2 (inv_nonneg.2 (Real.rpow_nonneg hNg0.le _)) hc.le
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hNg1 ?_) h1
    have := le_max_right a 0
    linarith
  have hgood : ∀ i, ∀ ω ∈ G i, r.k₀ + i < n ∧
      (r.st ω i).1 = true ∧ (r.st ω i).2 ∈ r.guard ω (r.k₀ + i) := by
    intro i ω hω
    have h1 : i < τ ω := ((hGmem i ω).1 hω).1
    have h3 := hτ.2 ω
    exact ⟨by omega, hAl ω i h1⟩
  have hguard : ∀ i, ∀ ω ∈ G i, (Z i ω) ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV
      gp.K40 ((l : ℝ) ^ 2) 40 r.g (r.k₀ + i) := fun i ω hω => by
    rw [← hgpr, hZdef]
    exact (hgood i ω hω).2.2
  have hjF : ∀ i, ∀ ω ∈ G i, JointCap (F (θv ω)) (Z i ω) (s i) ρ (K * B ^ 2) := by
    intro i ω hω
    have hg := hguard i ω hω
    have hgc : CappedPt (r.H0 ω) r.E r.γ gp.q V (Z i ω) (s i) := by
      rw [hsk, hVdef]
      exact ⟨hg.1, hg.2.1.1, hg.2.2⟩
    have hsV : s i ≤ 1 + Real.log V := by
      rw [← hpV', hpdef, hsk]
      exact (i9_time_le_end r.g _).trans hgn
    obtain ⟨-, jF, -, -⟩ := hcaps l (r.H0 ω) r.E r.γ V (s i) (Z i ω) (realVec (v ω))
      (hVdef ▸ hBase ω) hE hγ0 hγ1 hV1 hγV (le_of_eq hVdef.symm) (hs00 i) hsV hgc
    have hCK : C₀ * V ^ a ≤ K := by
      rw [hKdef]
      exact mul_le_mul (hC1def ▸ le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)) (Real.rpow_nonneg hV0.le _)
        (by linarith)
    have hRB : Rq (stateData' (r.H0 ω) r.E r.γ (Z i ω, s i)) (realVec (v ω)) ≤ B := by
      have h := ((hGmem i ω).1 hω).2.1
      rw [hZdef, hsdef]
      exact h
    have hR0 : 0 ≤ Rq (stateData' (r.H0 ω) r.E r.γ (Z i ω, s i)) (realVec (v ω)) :=
      dynGenR_Rq_nonneg _ _
    rw [hFv, hρdef]
    exact fun z' s' h1 h2 => ⟨(jF z' s' h1 h2).1, fun m hm => ((jF z' s' h1 h2).2 m hm).trans
      ((mul_le_mul_of_nonneg_right hCK (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRB 2) hK0))⟩
  have hcap : ∀ i, ∀ ω ∈ G i, JointCap (ΦY (θv ω)) (Z i ω) (s i) ρ K := by
    intro i ω hω
    rw [eY]
    refine increment_cap_mul (hjF i ω hω) hw0.le ?_
    rw [hw]
    have e : 1 / (H * B ^ 2) * (K * B ^ 2) = K / H := by field_simp
    rw [e]
    exact div_le_self hK0 hH1
  have hvar : ∀ j, 0 ≤ r.g.stepVarN r.γ j := fun j => by
    unfold GridNodes.stepVarN
    split_ifs with h
    · unfold GridNodes.stepVar remVar
      have := (r.g.strictMono (Fin.castSucc_lt_succ (i := ⟨j, h⟩))).le
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg this)) hγ0.le)
    · exact le_rfl
  have hβ0 : ∀ i, 0 ≤ remVar r.γ (s i) := fun i => (mul_pos hγ0 (Real.exp_pos _)).le
  have h17 : Ng ^ (-(AF + 17)) ≤ ρ :=
    (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith)).trans hρN
  obtain ⟨aY, ddY, haYm, hddYm, hddY0, hddYb, haY0, haYg, herrY⟩ :=
    discard_step (ρ := ρ) (K := K) (x := r.x) (γ := r.γ) P r.g r.k₀ θv hθm ΦY hΦYm Z hZm s G hGm
      hx1 hK0 hvar (fun i ω hω => ⟨(hgood i ω hω).1, hcap i ω hω, (hnode i).1,
        (hball i).1.trans h17, (hball i).2.trans h17⟩)
      (fun i _ => (hnode i).2.2.2.2.2) hβ0
  -- the error of a step
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    rw [hVdef]
    simp [Site, ZMod.card, sq]
  have hcard1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have herr : ∀ i, r.k₀ + i < n →
      K * (s (i + 1) - s i) ^ 2 +
        Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) * (Fintype.card (Site l) : ℝ) *
          (K * (s (i + 1) - s i)) * r.x +
        K * ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) *
            r.g.stepVarN r.γ (r.k₀ + i) ^ (3 / 2 : ℝ) / 2 +
          r.g.stepVarN r.γ (r.k₀ + i) * gaussTail (Fintype.card (Site l)) r.x) +
        r.g.stepVarN r.γ (r.k₀ + i) / 2 *
          ((Fintype.card (Site l) : ℝ) * K * (s (i + 1) - s i)) +
        r.γ * (s (i + 1) - s i) ^ 2 / 2 * ((Fintype.card (Site l) : ℝ) * K) ≤
      6 * (s (i + 1) - s i) * Ng ^ (-5 : ℝ) := by
    intro i hkn
    obtain ⟨hΔ0, hΔM, hv0, hvΔ, -, -⟩ := hnode i
    have hgT := discard_gT (d := Fintype.card (Site l)) (n := n) (Ng := Ng) (x := r.x) (AF := AF)
      (D := D) (by omega) hcard1 (by rw [hcard]; exact hVNg) hx1 hxNg htrunc
    have hgT0 : 0 ≤ gaussTail (Fintype.card (Site l)) r.x := by
      unfold gaussTail
      have : 0 ≤ r.x := by linarith
      positivity
    exact discard_err hNg1 hAF0 hΔ0 hΔM hv0 hvΔ hγ1 (by exact_mod_cast hcard1)
      (by rw [hcard]; exact hVNg) (by linarith) hxNg hgT0 hgT hK0 hKN
  have hsum : ∀ m, ∑ i ∈ Finset.range m, (s (i + 1) - s i) = s m - s 0 := fun m =>
    Finset.sum_range_sub s m
  have hsp : ∀ m, s m - s 0 ≤ p := fun m => by
    have h1 : s m ≤ p := by
      rw [hpdef, hsk]
      exact (i9_time_le_end r.g _).trans hgn
    have h2 : 0 ≤ s 0 := hs00 0
    linarith
  -- the drift and the bracket on `G i`
  have hfacts : ∀ i, ∀ ω ∈ G i,
      deriv (fun t => ΦY (θv ω) (Z i ω, t)) (s i) +
          remVar r.γ (s i) / 2 * laplacianAt (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω) ≤
        1 / 2 * (1 / 4 - Y i ω) ∧
      remVar r.γ (s i) * ∑ y, (fderiv ℝ (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω)
          (Pi.single y 1)) ^ 2 ≤ C * r.γ := by
    intro i ω hω
    have hg := hguard i ω hω
    have hreal : ∀ y, (realVec (v ω) y).im = 0 := fun y => Complex.ofReal_im _
    have hgFi := hgF l n (r.H0 ω) r.E r.γ r.g (r.k₀ + i) (Z i ω) (realVec (v ω)) (hB.2 ω) hγ0 hγ1
      hg hreal
    rw [← hsk] at hgFi
    have hFat : ContDiffAt ℝ 3 (F (θv ω)) (Z i ω, s i) :=
      (hjF i ω hω (Z i ω) (s i) (by rw [sub_self, norm_zero]; exact hρ0.le)
        (by rw [sub_self, abs_zero]; exact hρ0.le)).1
    have hFn := hF0 (θv ω) (Z i ω, s i)
    have hcong := dynGenR_genAt_congr (H0 := r.H0 ω) (E := r.E) (γ := r.γ)
      (Φ := fun d' => w * Fq d' (realVec (v ω))) (Ψ := fun d' => Fq d' (realVec (v ω))) w
      (Z := Z i ω) (s := s i)
      (by
        have h := hFat.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
        rwa [hFv] at h)
      (Filter.Eventually.of_forall fun _ => rfl)
    have eg : deriv (fun t => ΦY (θv ω) (Z i ω, t)) (s i) +
        remVar r.γ (s i) / 2 * laplacianAt (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω) =
        genAt (r.H0 ω) r.E r.γ (fun d' => w * Fq d' (realVec (v ω))) (Z i ω) (s i) := by
      simp only [eY, hFv]
      rfl
    have eb : remVar r.γ (s i) * ∑ y, (fderiv ℝ (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω)
        (Pi.single y 1)) ^ 2 =
        bracketAt (r.H0 ω) r.E r.γ (fun d' => w * Fq d' (realVec (v ω))) (Z i ω) (s i) := by
      simp only [eY, hFv]
      rfl
    have hdatF : Fq (stateData' (r.H0 ω) r.E r.γ (Z i ω, s i)) (realVec (v ω)) =
        Fq (r.dat ω i) (realVec (v ω)) := by
      rw [hZdef, hsdef]
      rfl
    have hdatR : Rq (stateData' (r.H0 ω) r.E r.γ (Z i ω, s i)) (realVec (v ω)) =
        Rq (r.dat ω i) (realVec (v ω)) := by
      rw [hZdef, hsdef]
      rfl
    simp only [hdatR, hdatF] at hgFi
    obtain ⟨-, hRB, hY1⟩ := (hGmem i ω).1 hω
    have hR0 : 0 ≤ Rq (r.dat ω i) (realVec (v ω)) := dynGenR_Rq_nonneg _ _
    rw [hFdat] at hFn
    rw [hYF, hw, one_div, inv_mul_lt_iff₀ (by positivity), mul_one] at hY1
    rw [eg, eb, hcong.1, hcong.2, hYF]
    constructor
    · rw [hw]
      refine increment_drift hR0 hFn hB0 hC1 hHdef hγs hRB hY1.le (hgFi.1.trans
        (add_le_add (add_le_add le_rfl ?_) ?_))
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCs2C (Real.sqrt_nonneg _)) hR0
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCs2C hsγ) (Real.rpow_nonneg hFn _)) (Real.sqrt_nonneg _)
    · have h1 : w ^ 2 * bracketAt (r.H0 ω) r.E r.γ (fun d' => Fq d' (realVec (v ω))) (Z i ω) (s i) ≤
          w ^ 2 * (C * r.γ * Fq (r.dat ω i) (realVec (v ω)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hgFi.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCs2C hγ0.le) (sq_nonneg _))) (sq_nonneg _)
      refine h1.trans ?_
      have h2 : w * Fq (r.dat ω i) (realVec (v ω)) ≤ 1 := by
        rw [hw, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
        exact hY1.le
      have h3 : (w * Fq (r.dat ω i) (realVec (v ω))) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) h2
      calc w ^ 2 * (C * r.γ * Fq (r.dat ω i) (realVec (v ω)) ^ 2)
          = C * r.γ * (w * Fq (r.dat ω i) (realVec (v ω))) ^ 2 := by ring
        _ ≤ C * r.γ * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C * r.γ := mul_one _
  -- the increment of the states
  have hZstep : ∀ i, ∀ ω ∈ G i, Z (i + 1) ω = Z i ω +
      (if drawAt ω (r.k₀ + i) ∈ gaussFreezeSet r.x then
        Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) • drawAt ω (r.k₀ + i) else 0) := by
    intro i ω hω
    obtain ⟨-, h1, h2⟩ := hgood i ω hω
    simp only [hZdef]
    exact increment_st_succ r ω i h1 h2
  have hddsum : ∑ i ∈ Finset.range n,
      (2 * K * r.g.stepVarN r.γ (r.k₀ + i) * r.x ^ 2) ^ 2 ≤ Ng ^ (-7 : ℝ) := by
    refine discard_ddc (v := fun i => r.g.stepVarN r.γ (r.k₀ + i)) hN16 hK0 hKN
      hxNg (fun i => hvar _) (fun i => (hnode i).2.2.2.1.trans (hnode i).2.1) ?_ hpN
    exact (Finset.sum_le_sum fun i _ => (hnode i).2.2.2.1).trans ((hsum n).le.trans (hsp n))
  -- the contact
  set dr : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
    deriv (fun t => ΦY (θv ω) (Z i ω, t)) (s i) +
      remVar r.γ (s i) / 2 * laplacianAt (fun Z' => ΦY (θv ω) (Z', s i)) (Z i ω) with hdr
  set ee : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
    Y (i + 1) ω - Y i ω - (s (i + 1) - s i) * dr i ω -
      boxInd r.x (drawAt ω (r.k₀ + i)) * Real.sqrt (r.g.stepVarN r.γ (r.k₀ + i)) *
        (∑ y, aY i ω y * drawAt ω (r.k₀ + i) y) - ddY i ω with hee
  have heeb : ∀ i, ∀ ω ∈ G i, |ee i ω| ≤ 6 * (s (i + 1) - s i) * Ng ^ (-5 : ℝ) := by
    intro i ω hω
    refine le_trans (le_of_eq ?_) ((herrY i ω hω).trans (herr i (hgood i ω hω).1))
    simp only [hee, hYdef, hdr]
    rw [hZstep i ω hω]
  have hv0 : 0 < C * r.γ := by positivity
  set S : Set (GridSpace (Site l) n Ωs) :=
    {ω | ∀ j < τ ω, Rq (r.dat ω j) (realVec (v ω)) ≤ B} with hS
  have h := hratio (Site l) n Ωs P r.g r.γ r.x Ng 1 (C * r.γ) p r.k₀ (fun ω i => Y i ω) τ dr ddY ee
    aY (fun i => 2 * K * r.g.stepVarN r.γ (r.k₀ + i) * r.x ^ 2) Set.univ S hγ0 hx1 hNr
    (by rw [hcard]; exact hVNg) one_pos hv0
    (by
      have h1 : gridTime r.g n ≤ p := hpdef ▸ hgn
      have h2 : 0 ≤ gridTime r.g r.k₀ := chain_time_nonneg _ _
      linarith)
    (fun i => by
      rw [← hsk', ← hsk, one_mul]
      refine (hnode i).2.1.trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le hNg1
        (show -(2 * AF + 36) ≤ -1 by linarith)).trans ?_
      rw [Real.rpow_neg_one, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    hYm haYm hddYm hddY0 hddYb hddsum hτ.1 hτ.2 (@MeasurableSet.univ _ (gridPast r.k₀))
    (fun ω _ i hi _ => by
      rw [← hsk', ← hsk]
      by_cases hω : ω ∈ G i
      · have hbr := (hfacts i ω hω).2
        have hvβ := (hnode i).2.2.2.2.1
        rw [Finset.sum_congr rfl fun y _ => by rw [haYg i ω hω y]]
        refine le_trans (mul_le_mul_of_nonneg_right hvβ
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hbr (hnode i).1
      · rw [Finset.sum_congr rfl fun y _ => by rw [haY0 i ω hω y]]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          mul_zero]
        exact mul_nonneg hv0.le (hnode i).1)
    (fun ω hωS i hi hX => by
      have hω : ω ∈ G i := (hGmem i ω).2 ⟨hi, hωS.2 i hi, hX i le_rfl⟩
      refine ⟨le_of_eq ?_, (hfacts i ω hω).1⟩
      rw [← hsk', ← hsk]
      simp only [hee]
      ring)
    (fun ω hωS => by
      have h1 : ∀ i ∈ Finset.range (τ ω),
          (if ∀ i' ≤ i, Y i' ω < 1 then |ee i ω| else 0) ≤
            6 * Ng ^ (-5 : ℝ) * (s (i + 1) - s i) := by
        intro i hi
        split_ifs with h
        · refine (heeb i ω ((hGmem i ω).2 ⟨Finset.mem_range.1 hi, hωS.2 i (Finset.mem_range.1 hi),
            h i le_rfl⟩)).trans (le_of_eq ?_)
          ring
        · exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hNg0.le _)) (hnode i).1
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, hsum]
      refine (mul_le_mul_of_nonneg_left ((hsp _).trans hpN)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg hNg0.le _))).trans ?_
      have e : Ng ^ (-5 : ℝ) * Ng = Ng ^ (-4 : ℝ) := by
        rw [← Real.rpow_add_one hNg0.ne']
        norm_num
      have e' : Ng ^ (-3 : ℝ) = Ng ^ (-4 : ℝ) * Ng := by
        rw [← Real.rpow_add_one hNg0.ne']
        norm_num
      rw [mul_assoc, e, e', mul_comm (6 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hNg0.le _))
  have hsub : {ω | Fq (r.dat ω 0) (realVec (v ω)) ≤ H * B ^ 2 / 8 ∧
        (∀ j < τ ω, Rq (r.dat ω j) (realVec (v ω)) ≤ B) ∧
        ∃ j ≤ τ ω, H * B ^ 2 ≤ Fq (r.dat ω j) (realVec (v ω))} ⊆
      Set.univ ∩ S ∩ {ω | Y 0 ω ≤ 1 / 8} ∩ {ω | ∃ t ≤ τ ω, 1 ≤ Y t ω} := by
    rintro ω ⟨h1, h2, j, hj, h3⟩
    refine ⟨⟨⟨trivial, h2⟩, ?_⟩, j, hj, ?_⟩
    · change Y 0 ω ≤ 1 / 8
      rw [hYF, hw, one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    · rw [hYF, hw, one_div, le_inv_mul_iff₀ (by positivity), mul_one]
      exact h3
  refine (measure_mono hsub).trans (h.trans ?_)
  rw [measure_univ, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (D + 6) * p ≤ 1 / (512 * (C * r.γ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left (hγp.trans_eq hcv)
      (show 0 ≤ 512 * C ^ 2 * (D + 6) by positivity)
    rw [mul_one_div_cancel (by positivity)] at h2
    have h3 : 512 * C * (D + 6) * (r.γ * p) ≤ 512 * C ^ 2 * (D + 6) * (r.γ * p) := by
      have : C ≤ C ^ 2 := by nlinarith
      gcongr
    linarith
  have h2 : Real.exp (-1 / (512 * (C * r.γ))) ≤ Real.exp (-((D + 6) * p)) := by
    rw [neg_div]
    exact Real.exp_le_exp.2 (neg_le_neg h1)
  have h3 := discard_contact hV1 hD hpV'
  have h4 := discard_tail hV1 hD hVNg hND hN16
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (1 + 2 * p) by positivity)
  have e : 2 * (1 + 2 * 1 * p) = 2 * (1 + 2 * p) := by ring
  have h6 : 0 ≤ V ^ (-D) := Real.rpow_nonneg hV0.le _
  rw [e]
  linarith

end Anderson2D.Growth
