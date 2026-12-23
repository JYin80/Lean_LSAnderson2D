module

public import Anderson2D.Stage.PassDiagProb
public import Anderson2D.Grid.Chaos

/-!
# One step of the passive observable along the path

The increment of `log(p_{λ,x} + .01)` over one step of the grid (§14.2 of Proposition 8
[wa:prop]): the branch of the root from a node of the stage, the second-order expansion of the
observable along the draw, and the drift bound `(λ−1)/λ^{3/2} F^{1/2}` per unit time.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit n Ωs in
/-- At a root state the observable is `log(p_{λ,x} + .01)`, `λ = 1 + v/β` (§14.2). -/
theorem passDiagPath_obs_root (d : RespData l) (hd : RootState d) {v : ℝ} (hv : 0 ≤ v)
    (x : Site l) :
    passDiagCaps_obs v d x x = ((Real.log ((passiveN d.C (wideLam d v) x x).re /
      (d.m * d.mass x) + 0.01) : ℝ) : ℂ) ∧
      0 ≤ (passiveN d.C (wideLam d v) x x).re / (d.m * d.mass x) := by
  obtain ⟨hβ, hm, H, E, hH, hroot, hG⟩ := hd
  have h1 := (passDiagStep_passive H E v d hH.1 hβ hm hroot hG hv).2 x
  have h2 := (passDiagStep_ward H E v d hH.1 hH.2 hβ hroot hG hv).2.1 x
  have hGdet : IsUnit d.G.det := by rw [hG]; exact isUnit_nonsing_inv_det _ hroot.1
  have hy : 0 < d.y x := hroot.2.2 x
  have e1 : (d.G x x).im = d.y x := by
    rw [hG, ← hroot.2.1 x]
    rfl
  have h0 : wideG d 0 = d.G := passDiagCaps_wideG_zero d hGdet
  have hp : 0 < (passiveN d.C (wideLam d v) x x).re / (d.m * d.mass x) := by
    rw [h1]
    exact div_pos h2 hy
  refine ⟨?_, hp.le⟩
  unfold passDiagCaps_obs
  rw [diagonal_apply_eq, h0, e1, h1]
  congr 1
  have h3 : (wideG d v x x).im + 0.01 * d.y x = ((wideG d v x x).im / d.y x + 0.01) * d.y x := by
    field_simp
  rw [h3, Real.log_mul (by have := div_pos h2 hy; linarith) hy.ne']
  ring

/-! ### The next state of a node -/

/-- The last join of a node of stage `J` is `J`. -/
private theorem pp_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {J i : ℕ} (hi : k J ≤ i)
    (hi' : i < k (J + 1)) : lastJoin k i = J := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state after a successful step from a node of stage `J` is the state at the next node of
the stage, and at the last node of the stage it is the state just before join `J + 1`. -/
theorem passDiagPath_next (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) {J i : ℕ} (hi : k J ≤ i)
    (hi' : i < k (J + 1)) {ν ν' : Site l → ℂ} (hν : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = some ν)
    (hstep : baseStep (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) ρ
      (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν = some ν') :
    (i + 1 < k (J + 1) → stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (i + 1) =
        baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') ∧
      (i + 1 = k (J + 1) → stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1) =
        baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') := by
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le J)).trans hi)
  have hlj := pp_lastJoin hk hi hi'
  set post := stagePostE E 𝔪 𝔟 m g ℰ k ω J (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω J) with hpost
  have hrun : baseRun (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) ρ g ω (k J) post (i - k J + 1) =
      some ν' := by
    have h1 : baseRun (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) ρ g ω (k J) post (i - k J) =
        some ν := by
      have := hν
      simp only [stageRootE, hk0, ↓reduceIte, hlj] at this
      exact this
    have e : k J + (i - k J) + 1 = i + 1 := by omega
    simp only [baseRun, h1, Option.bind_some, e]
    exact hstep
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hk0' : ¬ i + 1 < k 0 := by omega
    have hlj' := pp_lastJoin hk (show k J ≤ i + 1 by omega) h
    have hR : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (i + 1) = some ν' := by
      have e : i + 1 - k J = i - k J + 1 := by omega
      simp only [stageRootE, hk0', ↓reduceIte, hlj', e]
      exact hrun
    simp only [stageDataE, hk0', ↓reduceIte, hlj', hR, Option.getD_some]
  · have hR : stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (J + 1) = some ν' := by
      have e : k (J + 1) - k J = i - k J + 1 := by omega
      simp only [stagePreRootE, e]
      exact hrun
    unfold stagePreE stagePreOfE
    rw [hR, ← h, Option.getD_some]

/-! ### One step -/

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A step of the grid is at most the mesh. -/
theorem passDiagPath_time_step (g : GridNodes n) (i : ℕ) :
    0 ≤ gridTime g (i + 1) - gridTime g i ∧ gridTime g (i + 1) - gridTime g i ≤ g.mesh := by
  have hnn : ∀ k : Fin n, 0 ≤ g.time k.succ - g.time k.castSucc := fun k =>
    sub_nonneg.2 (g.strictMono.monotone (Fin.castSucc_le_succ k))
  have hm : 0 ≤ g.mesh := Real.iSup_nonneg hnn
  refine ⟨sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)), ?_⟩
  by_cases hi : i < n
  · have e1 : gridTime g i = g.time (⟨i, hi⟩ : Fin n).castSucc := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left hi.le)
    have e2 : gridTime g (i + 1) = g.time (⟨i, hi⟩ : Fin n).succ := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left (show i + 1 ≤ n by omega))
    rw [e1, e2]
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove ⟨i, hi⟩
  · have e : gridTime g (i + 1) = gridTime g i := by
      unfold gridTime
      congr 1
      exact Fin.ext (show min (i + 1) n = min i n by omega)
    rw [e, sub_self]
    exact hm

/-- One step of `log(p_{λ,x} + .01)` (§14.2): for large `𝔪` and a fine grid, from a node `i` of
stage `J` under the stop, with a bounded draw, the root continues along the step, the state after
it is a root state with `y ≥ 1/2`, and at every shift `v ∈ [0, 1]` the observable grows by at
most `Δs ((λ−1)/λ (P_v/λ)^{1/2} + error)` plus the martingale and second-order increments of the
draw. -/
theorem passDiagPath_step (c₀ C₀ Ab B₀ Cp aρ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ Cst Ag₀ : ℝ, 0 < Cst ∧ 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 4 * (A₁ + 2) ≤ Ag₀ ∧
      ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (E CP C Δ Ag : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), k J ≤ i → i < k (J + 1) → i < n →
      0 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log 𝔪 →
      gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ∃ ν ν' : Site l → ℂ,
        stageRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν ∧
        baseStep (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ))
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν = some ν' ∧
        RootState (baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') ∧
        (∀ x, 1 / 2 ≤ (baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν').y x) ∧
        ∀ v Pv : ℝ, 0 ≤ v → v ≤ 1 → Pv ≤ 2 * Cp →
          (∀ z, (passiveN (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i).C
              (wideLam (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v) z z).re /
            ((stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i).m *
              (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i).mass z) ≤ Pv) →
          ∀ x : Site l,
          (passDiagCaps_obs v (baseData (stageBaseE m.im ℰ ω (J + 1)) E (1 / 𝔪) m.im
              (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') x x).re ≤
            (passDiagCaps_obs v (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) x x).re +
            (gridTime g (i + 1) - gridTime g i) *
              ((wideLam (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v - 1) /
                  wideLam (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v *
                Real.sqrt (Pv /
                  wideLam (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) v) +
                Cst * passDiagNode_err 𝔟 (2 * Cp) (𝔟 ^ (-(dExp / 12))) +
                2 * C₁ * ((l : ℝ) ^ 2) ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) +
            (((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) *
              ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
                fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
                  (fun _ d => passDiagCaps_obs v d) i Z x x) (gridX g (1 / 𝔪) i ω)
                  (Pi.single y 1)).re +
            (((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
              ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
                  (stageHess (stageObsFnE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
                    (fun _ d => passDiagCaps_obs v d) i) (gridX g (1 / 𝔪) i ω) x x *ᵥ
                    fun y => ((drawAt ω i y : ℝ) : ℂ)) -
                (stageHess (stageObsFnE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
                  (fun _ d => passDiagCaps_obs v d) i) (gridX g (1 / 𝔪) i ω) x x).trace)).re := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := passDiagCaps_expand (4 / 3) (by norm_num)
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  obtain ⟨Cst, hCst, hB⟩ := passDiagNode_bounds _ ha
  set A₂ : ℝ := max A₁ 18 with hA₂
  set C₂ : ℝ := max C₁ (1000 * (4 / 3)) with hC₂
  have hA₂1 : A₁ ≤ A₂ := le_max_left _ _
  have hA₂2 : (18 : ℝ) ≤ A₂ := le_max_right _ _
  have hC₂1 : C₁ ≤ C₂ := le_max_left _ _
  have hC₂2 : (1000 * (4 / 3) : ℝ) ≤ C₂ := le_max_right _ _
  have hC₂0 : 0 < C₂ := by linarith
  refine ⟨C₁, A₁, Cst, 4 * (A₂ + aρ + 2), hCst, hC₁, hA₁, by linarith, ?_⟩
  filter_upwards [passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀,
    eventually_ge_atTop (2 * C₂ + 2), eventually_ge_atTop (1 / c₀),
    eventually_ge_atTop (4 / c₀)] with 𝔪 hnode h𝔪C hc₀𝔪 hc₀4
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ hAg hmesh ω J
    i hJi hiJ hin ht0 ht1 ht2 hstop hdraw
  have h𝔪2 : 2 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by
    rw [div_le_one h𝔪0]
    exact h𝔪1
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hl2 : 𝔪 ^ 64 ≤ V := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  set ρ := V ^ (-aρ) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  obtain ⟨ν, hν, hP, hD⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ CP C Δ Cp
    ℰ k hk hs haρ hΔ hCp ω J i hJi hiJ ht0 ht1 hstop
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set p' : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) with hp'
  -- the size of the step
  set h : ℝ := gridTime g (i + 1) - gridTime g i with hh
  set vn : ℝ := g.stepVarN (1 / 𝔪) i with hvn
  obtain ⟨hh0', hhmesh'⟩ := passDiagPath_time_step g i
  have hh0 : 0 ≤ h := hh0'
  have hhmesh : h ≤ g.mesh := hhmesh'
  have hmesh0 : 0 ≤ g.mesh := hh0.trans hhmesh
  have hvn0 : 0 ≤ vn := (stb_stepVar g hγ.le i).1
  have hvh : vn ≤ h := by
    refine (stb_stepVar g hγ.le i).2.trans (mul_le_of_le_one_left hh0 ?_)
    refine le_trans ?_ hγ1
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))
  have hmeshV : g.mesh ≤ V ^ (-(4 * (A₂ + aρ + 2))) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hh1 : h ≤ 1 := hhmesh.trans hmesh1
  have hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * drawAt ω i y :=
    gridX_succ_sub g (1 / 𝔪) i hin ω
  have hdZn : ‖p'.1 - p.1‖ ≤ vn ^ (5 / 12 : ℝ) := by
    rw [hdZ]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hvn0 _)).2 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_lt_of_le hvn0 with h0 | h0
    · rw [← h0, Real.sqrt_zero, zero_mul]
      exact Real.rpow_nonneg le_rfl _
    · refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
      norm_num
  have hdZh : ‖p'.1 - p.1‖ ≤ h ^ (5 / 12 : ℝ) :=
    hdZn.trans (Real.rpow_le_rpow hvn0 hvh (by norm_num))
  have hh512 : h ≤ h ^ (5 / 12 : ℝ) := by
    rcases eq_or_lt_of_le hh0 with h0 | h0
    · rw [← h0]
      exact Real.rpow_nonneg le_rfl _
    · have := Real.rpow_le_rpow_of_exponent_ge h0 hh1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
  have hsmall : ‖p'.1 - p.1‖ + h < 1 / C₂ * V ^ (-A₂) * ρ := by
    have h1 : h ^ (5 / 12 : ℝ) ≤ V ^ (-(A₂ + aρ + 2)) := by
      refine (Real.rpow_le_rpow hh0 (hhmesh.trans hmeshV) (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      nlinarith
    have h2 : V ^ (-(A₂ + aρ + 2)) = V ^ (-A₂) * ρ * (V ^ 2)⁻¹ := by
      rw [hρdef, show -(A₂ + aρ + 2) = -A₂ + -aρ + -((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_neg hV0.le ((2 : ℕ) : ℝ),
        Real.rpow_natCast]
    have h3 : 2 * (V ^ 2)⁻¹ < 1 / C₂ := by
      have h4 : 2 * C₂ < V ^ 2 := by
        have h5 : 2 * C₂ < V := by linarith
        exact h5.trans_le (le_self_pow₀ hV1 two_ne_zero)
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) hC₂0]
      linarith
    have h6 : 0 < V ^ (-A₂) * ρ := mul_pos (Real.rpow_pos_of_pos hV0 _) hρ0
    calc ‖p'.1 - p.1‖ + h ≤ 2 * V ^ (-(A₂ + aρ + 2)) := by
          linarith [hdZh.trans h1, hh512.trans h1]
      _ = 2 * (V ^ 2)⁻¹ * (V ^ (-A₂) * ρ) := by
          rw [h2]
          ring
      _ < 1 / C₂ * (V ^ (-A₂) * ρ) := mul_lt_mul_of_pos_right h3 h6
      _ = 1 / C₂ * V ^ (-A₂) * ρ := by ring
  have hsmallE : ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ := by
    refine lt_of_lt_of_le hsmall (mul_le_mul_of_nonneg_right ?_ hρ0.le)
    exact mul_le_mul (one_div_le_one_div_of_le (by linarith) hC₂1)
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hA₂1))
      (Real.rpow_nonneg hV0.le _) (by positivity)
  have hsmallB : ‖p'.1 - p.1‖ + |p'.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := by
    have e : |p'.2 - p.2| = h := abs_of_nonneg hh0
    rw [e]
    refine lt_of_lt_of_le hsmall (mul_le_mul_of_nonneg_right ?_ hρ0.le)
    exact mul_le_mul (one_div_le_one_div_of_le (by norm_num) hC₂2)
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hA₂2))
      (Real.rpow_nonneg hV0.le _) (by positivity)
  -- the branch
  obtain ⟨-, hpU, hνp, hstep, -, -⟩ := hbranch l H0 E (1 / 𝔪) V ρ p ν hP.realSym hγ le_rfl
    hP.beta_le hP.root hP.inv hP.cap hρ0 hP.ρ_le
  have hstepp := (hstep p hpU).1
  rw [hνp] at hstepp
  obtain ⟨ν', hstep', hclose⟩ : ∃ ν' : Site l → ℂ,
      baseStep H0 E (1 / 𝔪) ρ p' ν = some ν' ∧ ∀ x, ‖ν' x - ν x‖ ≤ ρ / 2 :=
    ⟨_, hstep p' hsmallB⟩
  have hroot' : IsPositiveRoot (respHam' H0 p'.1) E (remVar (1 / 𝔪) p'.2) ν' := by
    have h1 := hstep'
    unfold baseStep at h1
    split_ifs at h1 with hex
    exact (Option.some.inj h1) ▸ hex.exists.choose_spec.1
  have hRS := passDiagNode_baseRoot hP.realSym hγ hY p' ν' hroot'
  have hyD : ∀ x, 3 / 4 ≤ (baseData H0 E (1 / 𝔪) m.im p ν).y x := by
    intro x
    obtain ⟨-, ⟨hνm, -⟩, -⟩ := hstop
    have h1 := (hνm x).trans hΔ
    rw [hD] at h1
    have h2 := (Complex.abs_im_le_norm _).trans h1
    have him1 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
    rw [Complex.sub_im, him1, abs_le] at h2
    unfold RespData.y
    linarith [h2.1]
  have hy' : ∀ x, 1 / 2 ≤ (baseData H0 E (1 / 𝔪) m.im p' ν').y x := by
    intro x
    have h1 := (Complex.abs_im_le_norm (ν' x - ν x)).trans (hclose x)
    rw [Complex.sub_im, abs_le] at h1
    have h2 := hyD x
    have e1 : (baseData H0 E (1 / 𝔪) m.im p ν).y x = (ν x).im / m.im := by
      change (ν x / (m.im : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have e2 : (baseData H0 E (1 / 𝔪) m.im p' ν').y x = (ν' x).im / m.im := by
      change (ν' x / (m.im : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    rw [e1, le_div_iff₀ hY] at h2
    rw [e2, le_div_iff₀ hY]
    have h3 : ρ / 2 ≤ m.im / 4 := by
      have h4 : ρ ≤ c₀ / 2 := by
        have h5 : ρ ≤ V⁻¹ := by
          rw [hρdef, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
        have h6 : V⁻¹ ≤ c₀ / 4 := by
          rw [inv_le_comm₀ hV0 (by positivity), inv_div]
          exact hc₀4.trans h𝔪V
        linarith
      linarith
    linarith [h1.1]
  refine ⟨ν, ν', hν, hstep', hRS, hy', ?_⟩
  intro v Pv hv0 hv1 hPv hPz x
  rw [hD] at hPz ⊢
  set d := baseData H0 E (1 / 𝔪) m.im p ν with hd
  have hvV : v / m.im ^ 2 ≤ V := by
    have h2 : 1 / m.im ≤ 𝔪 := (one_div_le_one_div_of_le hc₀ hYlo).trans hc₀𝔪
    have h3 : (1 / m.im) ^ 2 ≤ V := by
      refine (pow_le_pow_left₀ (by positivity) h2 2).trans (le_trans ?_ hl2)
      exact pow_le_pow_right₀ h𝔪1 (by norm_num)
    refine le_trans ?_ h3
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right hv1 (by positivity)
  set F := baseObsFn H0 E (1 / 𝔪) m.im ρ (passDiagCaps_obs v) ν with hF
  have hFn : (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (fun _ d => passDiagCaps_obs v d) i Z) =
      fun Z => F (Z, p.2) := by
    funext Z
    change passDiagCaps_obs v (stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω J i Z) = _
    unfold stageLocalE
    rw [hν]
    rfl
  have hFp : F p = passDiagCaps_obs v d := by
    change passDiagCaps_obs v (baseData H0 E (1 / 𝔪) m.im p
      ((baseStep H0 E (1 / 𝔪) ρ p ν).getD 0)) = _
    rw [hstepp, Option.getD_some]
  have hFp' : F p' = passDiagCaps_obs v (baseData H0 E (1 / 𝔪) m.im p' ν') := by
    change passDiagCaps_obs v (baseData H0 E (1 / 𝔪) m.im p'
      ((baseStep H0 E (1 / 𝔪) ρ p' ν).getD 0)) = _
    rw [hstep', Option.getD_some]
  have hE := hexp l H0 E (1 / 𝔪) m.im V ρ v p p' ν hP.realSym hγ hY hv0 hvV le_rfl hP.beta_le
    hP.root hP.inv hP.cap hρ0 hP.ρ_le (show p.2 ≤ p'.2 from sub_nonneg.1 hh0) hsmallE x x
  change ‖F p' x x - F p x x - ((p'.2 - p.2 : ℝ) : ℂ) * genM (1 / 𝔪) F p x x -
      (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y x x) -
      ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x x *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F p x x).trace)‖ ≤
      C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) at hE
  have hvar : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = vn := (stb_stepVar_eq g (1 / 𝔪) i).symm
  have hdZc : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
      ((Real.sqrt vn : ℝ) : ℂ) • fun y => ((drawAt ω i y : ℝ) : ℂ) := by
    funext y
    have h1 := congrFun hdZ y
    rw [Pi.sub_apply] at h1
    rw [h1]
    push_cast
    rfl
  have hlin : (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y x x) =
      ((Real.sqrt vn : ℝ) : ℂ) * ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
        fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
            (fun _ d => passDiagCaps_obs v d) i Z x x)
          (gridX g (1 / 𝔪) i ω) (Pi.single y 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := congrFun hdZc y
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : comparisonStep_lin F p y x x =
        fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
            (fun _ d => passDiagCaps_obs v d) i Z x x)
          (gridX g (1 / 𝔪) i ω) (Pi.single y 1) := by
      have h3 : (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
            (fun _ d => passDiagCaps_obs v d) i Z x x) =
          fun Z => F (Z, p.2) x x := funext fun Z => by rw [congrFun hFn Z]
      rw [h3]
      rfl
    rw [h1, h2, mul_assoc]
  have hH : stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (fun _ d => passDiagCaps_obs v d) i)
      (gridX g (1 / 𝔪) i ω) x x = comparisonStep_quad F p x x := by
    rw [show stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (fun _ d => passDiagCaps_obs v d) i =
      fun Z => F (Z, p.2) from hFn]
    exact stageHess_eq_quad F p x x
  have hquad : (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x x *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F p x x).trace =
      ((vn / 2 : ℝ) : ℂ) * ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x x *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
        (comparisonStep_quad F p x x).trace) := by
    rw [hvar, hdZc, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq : ((Real.sqrt vn : ℝ) : ℂ) * ((Real.sqrt vn : ℝ) : ℂ) = (vn : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvn0]
    rw [← mul_assoc ((Real.sqrt vn : ℝ) : ℂ), hsq]
    push_cast
    ring
  rw [hlin, hquad, ← hH] at hE
  -- the drift
  have hPv' : ∀ z, (passiveN d.C (wideLam d v) z z).re / (d.m * d.mass z) ≤ Pv := hPz
  have hdrift := (hB l H0 E (1 / 𝔪) m.im ρ V 𝔟 (2 * Cp) (𝔟 ^ (-(dExp / 12))) v Pv p ν hP hv0 hPv
    hPv' x).1
  have hgen : genM (1 / 𝔪) F p x x = gen (1 / 𝔪) (fun q => F q x x) p := rfl
  -- the remainder
  have hrem : C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) ≤
      h * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) := by
    have h14 : 0 ≤ g.mesh ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmesh0 _
    have hpow : ∀ e : ℝ, 5 / 4 ≤ e → h ^ e ≤ h * g.mesh ^ (1 / 4 : ℝ) := by
      intro e he
      rcases eq_or_lt_of_le hh0 with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have h1 := Real.rpow_le_rpow_of_exponent_ge h0 hh1 he
        refine h1.trans ?_
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh0 hhmesh (by norm_num)) hh0
    have h1 : ‖p'.1 - p.1‖ ^ 3 ≤ h * g.mesh ^ (1 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hdZh 3).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0]
      exact hpow _ (by norm_num)
    have h2 : (p'.2 - p.2) ^ (3 / 2 : ℝ) ≤ h * g.mesh ^ (1 / 4 : ℝ) := hpow _ (by norm_num)
    have h3 : 0 ≤ C₁ * V ^ A₁ := mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _)
    calc C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ))
        ≤ C₁ * V ^ A₁ * (h * g.mesh ^ (1 / 4 : ℝ) + h * g.mesh ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) h3
      _ = h * (2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) := by ring
  rw [← hFp, ← hFp']
  have hre' := (Complex.re_le_norm _).trans (hE.trans hrem)
  rw [hgen] at hre'
  simp only [Complex.sub_re] at hre'
  have hg : (((p'.2 - p.2 : ℝ) : ℂ) * gen (1 / 𝔪) (fun q => F q x x) p).re =
      h * (gen (1 / 𝔪) (fun q => F q x x) p).re := Complex.re_ofReal_mul _ _
  rw [hg] at hre'
  have hd' := mul_le_mul_of_nonneg_left hdrift hh0
  change (F p' x x).re ≤ (F p x x).re + h *
    ((wideLam d v - 1) / wideLam d v * Real.sqrt (Pv / wideLam d v) +
      Cst * passDiagNode_err 𝔟 (2 * Cp) (𝔟 ^ (-(dExp / 12))) +
      2 * C₁ * V ^ A₁ * g.mesh ^ (1 / 4 : ℝ)) + _ + _
  linarith

end Anderson2D.Stage
