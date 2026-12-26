module

public import AndersonEdge.Stage.StageNode
public import Anderson2D.Stage.ConjPassivePath
public import Anderson2D.Stage.ConjPassiveTail

/-!
# The passive conjugation along one stage at the edge (§18.2 [inw:12.2])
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

/-- The state of the root field of `H₀ + diag Z` at `q = (Z, s)`. -/
def conjPassiveProb_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ Y : ℝ)
    (q : (Site l → ℝ) × ℝ) : RespData l :=
  baseBranch H0 E 𝔪 γ Y (rootField' H0 E γ) q

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The increment test of a stage: the potential moves by at most one at every site between the
start `k_j` and every node of the stage. -/
def conjPassiveTail_incr (γ : ℝ) (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ t, k j ≤ t → t ≤ k (j + 1) → ∀ x,
    |gridX g γ t ω x - gridX g γ (k j) ω x| ≤ 1}

/-- The test part of §18.2 [inw:12.2] with the increment test: for large `𝔪`, tests of the passive
conjugation at the exponent `D_* + 1`, which bound the draws of their stage, remain tests at the
exponent `D_*` when the increment test is added. -/
theorem conjPassiveTail_prob (B₀ DS : ℝ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → ∀ (l : ℕ) [NeZero l],
      (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ)
      (k : ℕ → ℕ) (Hyp : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → Prop)
      (T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs)),
      StrictMono k → k N ≤ n →
      (∀ ℰ j, T ℰ j ⊆ {ω | ∀ i, k j ≤ i → i < k (j + 1) → i < n → ∀ y,
        |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))}) →
      StepTestsE (l := l) 𝔪 (DS + 1) P k N Hyp T →
      StepTestsE (l := l) 𝔪 DS P k N Hyp
        (fun ℰ j => T ℰ j ∩ conjPassiveTail_incr (l := l) (Ωs := Ωs) γ g k j) := by
  have hdecay := (isLittleO_exp_neg_mul_rpow_atTop (a := 1 / 2) (by norm_num)
    (-(2 * (B₀ + 1) + (DS + 1)))).bound (c := 1 / 128) (by norm_num)
  filter_upwards [hdecay, eventually_ge_atTop 2] with 𝔪 hdec h2
  intro γ hγ hγ𝔪 l _ hl n Ωs _ P _ g N k Hyp T hk hkN hdraw hT
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h1γ : 0 < 1 / γ := one_div_pos.2 hγ
  have h𝔪γ : 𝔪 ≤ 1 / γ := by
    rw [le_div_iff₀ hγ, mul_comm]
    exact hγ𝔪
  -- the increment test is that of the library at the size `1/γ`
  have hinc : ∀ j, conjPassiveTail_incr (l := l) (Ωs := Ωs) γ g k j =
      Anderson2D.Stage.conjPassiveTail_incr (1 / γ) g k j := fun j => by
    simp only [conjPassiveTail_incr, Anderson2D.Stage.conjPassiveTail_incr, one_div_one_div]
  refine ⟨fun ℰ ℰ' j ω hj => ?_, fun ℰ hℰ => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · have := hT.1 ℰ ℰ' j ω hj
    simp only [Set.mem_inter_iff, this]
  · refine ((hT.2 ℰ hℰ).1 j hj).inter ?_
    rw [hinc]
    exact Anderson2D.Stage.conjPassiveTail_past (1 / γ) g hk.monotone j
  · have h1 := (hT.2 ℰ hℰ).2 j hj
    have h3 := Anderson2D.Stage.conjPassiveTail_jfb (l := l) P g h1γ hk j
      ((hk.monotone (Nat.succ_le_of_lt hj)).trans hkN)
    rw [one_div_one_div, ← hinc] at h3
    refine stb_jfb_le ?_ (stb_jfb_mono ?_ (stb_jfb_union (by positivity) (by positivity) h1 h3))
    · have h4 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
        rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
      have h5 : 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) / 2 := by
        rw [h4]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg h𝔪0.le _) (by norm_num) h2
      have h6 : (l : ℝ) ^ 2 * (2 * Real.exp (-(1 / γ) / 2)) ≤ 𝔪 ^ (-(DS + 1)) / 64 := by
        have h7 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * (B₀ + 1)) := by
          have e1 : 𝔪 ^ (2 * (B₀ + 1)) = (𝔪 ^ (B₀ + 1)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le, mul_comm 2 (B₀ + 1), Nat.cast_ofNat]
          rw [e1]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
        have h8 : Real.exp (-(1 / γ) / 2) ≤ 1 / 128 * 𝔪 ^ (-(2 * (B₀ + 1) + (DS + 1))) := by
          have h9 := hdec
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Real.rpow_nonneg h𝔪0.le _)] at h9
          refine (Real.exp_le_exp.2 ?_).trans h9
          linarith
        calc (l : ℝ) ^ 2 * (2 * Real.exp (-(1 / γ) / 2)) ≤ 𝔪 ^ (2 * (B₀ + 1)) *
              (2 * (1 / 128 * 𝔪 ^ (-(2 * (B₀ + 1) + (DS + 1))))) :=
              mul_le_mul h7 (mul_le_mul_of_nonneg_left h8 (by norm_num)) (by positivity)
                (Real.rpow_nonneg h𝔪0.le _)
          _ = 𝔪 ^ (2 * (B₀ + 1)) * 𝔪 ^ (-(2 * (B₀ + 1) + (DS + 1))) / 64 := by ring
          _ = 𝔪 ^ (-(DS + 1)) / 64 := by
            rw [← Real.rpow_add h𝔪0, show 2 * (B₀ + 1) + -(2 * (B₀ + 1) + (DS + 1)) =
              -(DS + 1) by ring]
      linarith
    · intro ω hω
      by_contra hcon
      rw [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hcon
      refine hω ⟨hcon.1, ?_⟩
      by_contra h4
      exact hcon.2 ⟨hdraw ℰ j hcon.1, h4⟩

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of the root field over the base `H₀` at a node of a path of potentials. -/
def conjPassivePath_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (t : ℕ) : RespData l :=
  conjPassiveProb_state H0 E 𝔪 γ m.im (gridX g γ t ω, gridTime g t)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state of the path at a node is the base data of the root field at that node. -/
private theorem conjPassiveStage_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) (m : ℂ)
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (t : ℕ) :
    conjPassivePath_state H0 E 𝔪 γ m g ω t =
      baseData H0 E 𝔪 γ m.im (gridX g γ t ω, gridTime g t)
        (rootField' H0 E γ (gridX g γ t ω, gridTime g t)) := by
  simp only [conjPassivePath_state, conjPassiveProb_state, baseBranch]

end

section

variable {l : ℕ} [NeZero l]

/-- `𝔟^{−s} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem conjPassiveStage_small (Ab s ε : ℝ) (hAb : 0 < Ab) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-s) ≤ ε := by
  have h := (tendsto_rpow_neg_atTop (div_pos hs hAb)).eventually (eventually_le_nhds hε)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with 𝔪 h h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h1 := Real.rpow_le_rpow_of_nonpos h𝔪 h𝔪𝔟 (neg_nonpos.2 (div_pos hs hAb).le)
  rw [← Real.rpow_mul h𝔟.le, show Ab * -(s / Ab) = -s by field_simp] at h1
  exact h1.trans h

/-- A larger bound of the operator norm. -/
private theorem conjPassiveStage_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The size of one step: `S ≤ (𝔪^{2B₀+62})^{−37}` is below `γ𝔪^{−61}` and `1/𝔪` when
`γ ≥ 𝔪^{61−2B₀}`. -/
private theorem conjPassiveStage_pow {𝔪 γ B₀ S : ℝ} (h𝔪 : 1 ≤ 𝔪) (hB₀ : 0 ≤ B₀)
    (hγ : 𝔪 ^ (61 - 2 * B₀) ≤ γ) (hS : S ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ)) :
    S ≤ γ * 𝔪 ^ (-(61 : ℝ)) ∧ S ≤ 1 / 𝔪 := by
  have h0 : 0 < 𝔪 := by linarith
  have hS2 : S ≤ 𝔪 ^ (-(2 * B₀ + 1)) := by
    refine hS.trans ?_
    rw [← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by linarith)
  refine ⟨hS2.trans ?_, hS2.trans ?_⟩
  · calc 𝔪 ^ (-(2 * B₀ + 1)) ≤ 𝔪 ^ (61 - 2 * B₀) * 𝔪 ^ (-(61 : ℝ)) := by
          rw [← Real.rpow_add h0]
          exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by linarith)
      _ ≤ γ * 𝔪 ^ (-(61 : ℝ)) := mul_le_mul_of_nonneg_right hγ (Real.rpow_nonneg h0.le _)
  · rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by linarith)

/-- A positive root of the run found by a base step is within `ρ` of the root before the step. -/
private theorem conjPassiveStage_baseStep {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by
  unfold baseStep at h
  split_ifs at h with hex
  exact (Option.some.inj h) ▸ hex.exists.choose_spec

/-- The analytic gap of the base data is the gap of the unscaled resolvent. -/
private theorem conjPassiveStage_Q (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 γ : ℝ) {Y : ℝ}
    (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    analyticQ (baseData H0 E 𝔪 γ Y p ν).G (baseData H0 E 𝔪 γ Y p ν).β =
      analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ (remVar γ p.2) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  ext a b
  simp only [analyticQ, baseData, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- A positive root with `‖𝒬‖ ≤ q < 1` in the base data is the value of the root field. -/
private theorem conjPassiveStage_root {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E 𝔪 γ Y q : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hQ : OpNormLe (analyticQ (baseData H0 E 𝔪 γ Y p ν).G (baseData H0 E 𝔪 γ Y p ν).β) q) :
    p ∈ rootDomain' H0 E γ ∧ ν = rootField' H0 E γ p := by
  rw [conjPassiveStage_Q H0 E 𝔪 γ hY] at hQ
  obtain ⟨h1, h2⟩ := rootField_eq' (p := p) hH ⟨hν, hq0, hq1, hQ⟩ hγ
  exact ⟨h1, h2.symm⟩

/-- `8(1 + 3C₀(2 + log 𝔪)) ≤ ηc₀𝔪` for large `𝔪`. -/
private theorem conjPassiveStage_log (c₀ C₀ η : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hη : 0 < η) :
    ∀ᶠ 𝔪 : ℝ in atTop, 8 * (1 + 3 * (C₀ * (2 + Real.log 𝔪))) ≤ η * c₀ * 𝔪 := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < η * c₀ / (48 * C₀) by positivity)
  filter_upwards [h1, eventually_ge_atTop (2 * (8 + 48 * C₀) / (η * c₀)),
    eventually_ge_atTop 1] with 𝔪 h1 h2 h3
  rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 24 * C₀)
  have h5 : 24 * C₀ * (η * c₀ / (48 * C₀) * 𝔪) = η * c₀ * 𝔪 / 2 := by
    field_simp
    ring
  linarith

/-- One step of the grid from a node `i` of stage `J` under the stop of `Ordinary`, with bounded
draws (§18.2 [inw:12.2]): the node and the next node lie in the domain of the root field of the
stage base and carry its states, the node conditions hold at `i`, the two states are `η`-close and
the field moves by at most `η`. -/
theorem conjPassiveStage_step (c₀ C₀ Ab B₀ Cp aρ η : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), k J ≤ i → i < k (J + 1) → i < n →
      gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
      let H0 := stageBaseE m.im ℰ ω (J + 1)
      let d := stageRunDataE E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
      let D := conjPassivePath_state H0 E 𝔪 γ m g ω
      d i = D i ∧ (gridX g γ i ω, gridTime g i) ∈ rootDomain' H0 E γ ∧
        ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp (D i) ∧ d (i + 1) = D (i + 1) ∧
        (gridX g γ (i + 1) ω, gridTime g (i + 1)) ∈ rootDomain' H0 E γ ∧
        ConjPassiveStart_Near (D i) (D (i + 1)) η ∧
        ∀ x, ‖(D (i + 1)).ν x - m / (m.im : ℂ)‖ ≤ ‖(D i).ν x - m / (m.im : ℂ)‖ + η := by
  obtain ⟨_, _, _, Ag₁, -, -, -, -, hstepF⟩ :=
    passDiagPath_step c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb hB₀ hCp haρ
  obtain ⟨Ag₂, -, hsize⟩ := conjActiveProb_step B₀ hB₀
  obtain ⟨V₀, -, hnext⟩ := conjActiveProb_next
  refine ⟨max Ag₁ Ag₂, ?_⟩
  filter_upwards [hstepF, passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀,
    conjPassiveStage_log c₀ C₀ η hc₀ hC₀ hη, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop V₀,
    conjPassiveStage_small Ab (dExp / 10000) (1 / 4) (by linarith) (by norm_num [dExp])
      (by norm_num)] with 𝔪 hstep hnode hlg h𝔪2 hV₀ hsm
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag ℰ k hk hs hΔ
    hAg hmesh ω J i hJi hiJ hin ht2 hstop hdraw H0 d D
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have h1m : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hγ1 : γ ≤ 1 := by nlinarith
  have ht0 := stb_time_nonneg g i
  have hmono := stb_time_mono g (Nat.le_succ i)
  have ht1 : gridTime g i ≤ 60 * Real.log 𝔪 := hmono.trans ht2
  have hl64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = 𝔪 * 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 * (γ * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hl63 h𝔪0.le
      _ = (γ * 𝔪) * (l : ℝ) ^ 2 := by ring
      _ ≤ (l : ℝ) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hγ𝔪
  have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl64
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hl2
  -- the step of the process and the root at the node
  obtain ⟨ν, ν', hν, hstep', -, hy', -⟩ := hstep γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi
    hre n Ωs g E CP C Δ Ag ℰ k hk hs hΔ ((le_max_left _ _).trans hAg) hmesh ω J i hJi hiJ hin ht0
    ht1 ht2 hstop hdraw
  obtain ⟨ν₀, hν₀, hP, hD⟩ := hnode γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l hl63 hlB m hYlo hYhi hre n Ωs g E
    aρ CP C Δ Cp ℰ k hk hs haρ hΔ hCp ω J i hJi hiJ ht0 ht1 hstop
  obtain rfl : ν₀ = ν := Option.some.inj (hν₀.symm.trans hν)
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  obtain ⟨hroot', hclose⟩ := conjPassiveStage_baseStep hstep'
  have hrv : ∀ s, remVar γ s = remVar (1 / 𝔪) (s + Real.log (1 / (𝔪 * γ))) := fun s =>
    (remVar_shift h𝔪0 hγ hγ𝔪 s).2
  have hroot : IsPositiveRoot (respHam' H0 (gridX g γ i ω)) E (remVar γ (gridTime g i)) ν₀ := by
    rw [hrv]
    exact hP.root
  have ed : d i = baseData H0 E 𝔪 γ m.im (gridX g γ i ω, gridTime g i) ν₀ :=
    (stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J i hJi hiJ).trans hD
  have ed' : d (i + 1) =
      baseData H0 E 𝔪 γ m.im (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν' := by
    obtain ⟨h1, h2⟩ := passDiagPath_next E 𝔪 γ 𝔟 ρ m g ℰ k hk ω hJi hiJ hν hstep'
    rcases Nat.lt_or_ge (i + 1) (k (J + 1)) with h | h
    · exact (stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω J (i + 1) (by omega) h).trans (h1 h)
    · have e : i + 1 = k (J + 1) := by omega
      rw [← h2 e, ← stageRunDataE_eq_pre, ← e]
  -- the node conditions of the stop
  obtain ⟨-, ⟨hf, -, -, hQ, -, hJ, -, -, -⟩, hpass⟩ := hstop
  rw [hD] at hf hQ hJ hpass
  have hq4 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := hsm 𝔟 h𝔟0 h𝔪𝔟
  have hq0 : 0 ≤ 𝔟 ^ (-(dExp / 10000)) := Real.rpow_nonneg h𝔟0.le _
  obtain ⟨hdom, hfield⟩ := conjPassiveStage_root (H0 := H0) hP.realSym hγ hY
    (p := (gridX g γ i ω, gridTime g i)) hroot hq0 (by linarith) hQ
  have hbase : baseData H0 E 𝔪 γ m.im (gridX g γ i ω, gridTime g i) ν₀ = D i := by
    change _ = conjPassivePath_state H0 E 𝔪 γ m g ω i
    rw [conjPassiveStage_state, ← hfield]
  -- the next node
  have hQ' : OpNormLe (analyticQ (stateG' H0 E γ (gridX g γ i ω, gridTime g i))
      (remVar γ (gridTime g i))) (1 / 4) := by
    have h1 := conjPassiveStage_opNorm_mono hq0 hq4 hQ
    rw [conjPassiveStage_Q _ E 𝔪 γ hY, hfield] at h1
    exact h1
  have hcap : FieldCap (stateData' H0 E γ (gridX g γ i ω, gridTime g i)) ((l : ℝ) ^ 2) := by
    intro x
    have h := hP.cap x
    simp only [branchData', RespData.y] at h
    simp only [stateData', RespData.y, ← hfield]
    exact h
  have hβ : (remVar γ (gridTime g i))⁻¹ ≤ (l : ℝ) ^ 2 := by
    rw [hrv]
    exact hP.beta_le
  have hS := hsize 𝔪 γ h𝔪2 hγ hγ𝔪 l hl2 n Ωs g Ag ((le_max_right _ _).trans hAg) hmesh ω i hdraw
  have hlV : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
    have h2 : (𝔪 ^ (B₀ + 1)) ^ 2 = 𝔪 ^ (2 * B₀ + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      push_cast
      ring_nf
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlB 2).trans_eq h2
  have hlV' : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 62) :=
    hlV.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith))
  have hSl : (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-37 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hV1) hlV' (by norm_num)
  have hRS' := passDiagNode_baseRoot (E := E) hP.realSym hγ hY
    (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν' hroot'
  obtain ⟨hdom', hfield', -⟩ := hnext l H0 E γ m.im ((l : ℝ) ^ 2)
    (gridX g γ i ω, gridTime g i) (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν' hP.realSym hγ hγ1
    hY (hV₀.trans hl2) le_rfl ht0 (stb_time_nonneg g _) hβ hdom hQ' hcap (hS.trans hSl) hRS'
  have hbase' : baseData H0 E 𝔪 γ m.im (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν' =
      D (i + 1) := by
    change _ = conjPassivePath_state H0 E 𝔪 γ m g ω (i + 1)
    rw [conjPassiveStage_state, ← hfield']
  -- the sizes of the step
  have hγlow : 𝔪 ^ (61 - 2 * B₀) ≤ γ := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos h𝔪0 (2 * B₀ + 2))
    rw [← Real.rpow_add h𝔪0, show 61 - 2 * B₀ + (2 * B₀ + 2) = ((63 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]
    exact hl63.trans (mul_le_mul_of_nonneg_left hlV hγ.le)
  obtain ⟨hp1, hp2⟩ := conjPassiveStage_pow h𝔪1 hB₀ hγlow hS
  have hρ1 : ρ ≤ 1 / 𝔪 := by
    have h1 : ρ ≤ ((l : ℝ) ^ 2)⁻¹ := by
      rw [hρ, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    rw [one_div]
    exact h1.trans (inv_anti₀ h𝔪0 hl2)
  have hνm : ∀ x, ‖ν₀ x - m‖ ≤ 1 / 4 * m.im := fun x => by
    have h2 := (hf x).trans hΔ
    simp only [baseData] at h2
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le,
      div_le_iff₀ hY] at h2
    exact h2
  set V : ℝ := |m.re| + 2 * m.im with hVd
  have hV0 : 0 ≤ V := by positivity
  set η' : ℝ := η * (m.im / 2) / (4 * (1 + V)) with hη'd
  have hη'0 : 0 ≤ η' := by positivity
  have hη'Y : η' ≤ η * m.im := by
    have h0 : 0 ≤ η * m.im := by positivity
    have e : η * (m.im / 2) = η * m.im / 2 := by ring
    rw [hη'd, div_le_iff₀ (by positivity), e]
    nlinarith [mul_nonneg h0 hV0]
  have hη'1 : η' ≤ 1 := by
    have h1 : η * (m.im / 2) ≤ m.im / 2 := mul_le_of_le_one_left (by positivity) hη1
    rw [hη'd, div_le_iff₀ (by positivity), hVd]
    linarith [abs_nonneg m.re]
  have hη'm : 1 / 𝔪 ≤ η' := by
    have h1 : V ≤ 3 * (C₀ * (2 + Real.log 𝔪)) := by
      rw [hVd]
      linarith
    have h2 : η * c₀ * 𝔪 ≤ η * m.im * 𝔪 := by gcongr
    have h3 : 8 * (1 + V) ≤ η * m.im * 𝔪 := by linarith
    have e : η * (m.im / 2) * 𝔪 = η * m.im * 𝔪 / 2 := by ring
    rw [hη'd, le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ h𝔪0, e]
    linarith
  have hrem : γ * 𝔪 ^ (-(61 : ℝ)) ≤ 1 / 𝔪 * remVar γ (gridTime g (i + 1)) := by
    have h6 : Real.exp (-(60 * Real.log 𝔪)) = 𝔪 ^ (-(60 : ℝ)) := by
      rw [Real.rpow_def_of_pos h𝔪0, mul_neg, mul_comm (Real.log 𝔪)]
    have h7 : γ * 𝔪 ^ (-(61 : ℝ)) = 1 / 𝔪 * (γ * 𝔪 ^ (-(60 : ℝ))) := by
      rw [show (-(61 : ℝ)) = -1 + -60 by norm_num, Real.rpow_add h𝔪0, Real.rpow_neg_one,
        one_div]
      ring
    rw [h7, remVar, ← h6]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht2)) hγ.le) h1m.le
  set S := ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + |gridTime g (i + 1) - gridTime g i| with hSd
  have hS1 : gridTime g (i + 1) - gridTime g i ≤ S :=
    (le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
  -- the two states are close, at the variance `1/𝔪` and the shifted times
  have hnear := conjPassiveStart_near hP.realSym h1m hY
    (p := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))))
    (p' := (gridX g γ (i + 1) ω, gridTime g (i + 1) + Real.log (1 / (𝔪 * γ))))
    (ν := ν₀) (ν' := ν') (E := E) hP.root (by rw [← hrv]; exact hroot')
    (η := η') (V := V) (y₀ := m.im / 2) hη'0 hη'1 (add_le_add_left hmono _)
    (by
      have := hS1.trans (hp2.trans hη'm)
      dsimp only
      linarith)
    (fun x => ?_) (fun x => (hclose x).trans (hρ1.trans hη'm)) (by positivity) (fun x => ?_)
    (fun x => ?_) (fun x => ?_)
  rotate_left
  · have h1 : |gridX g γ (i + 1) ω x - gridX g γ i ω x| ≤ S := by
      have h2 := norm_le_pi_norm (gridX g γ (i + 1) ω - gridX g γ i ω) x
      rw [Pi.sub_apply, Real.norm_eq_abs] at h2
      exact h2.trans (le_add_of_nonneg_right (abs_nonneg _))
    dsimp only
    rw [← hrv]
    refine h1.trans (hp1.trans (hrem.trans ?_))
    exact mul_le_mul_of_nonneg_right hη'm (mul_nonneg hγ.le (Real.exp_pos _).le)
  · have h1 := (Complex.abs_im_le_norm _).trans (hνm x)
    rw [Complex.sub_im, abs_le] at h1
    linarith [h1.1]
  · have h1 := hy' x
    have e2 : (baseData H0 E 𝔪 γ m.im (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν').y x =
        (ν' x).im / m.im := by
      simp only [baseData, RespData.y, Complex.div_ofReal_im]
    rw [e2, le_div_iff₀ hY] at h1
    linarith
  · have h1 : ‖ν₀ x‖ ≤ ‖ν₀ x - m‖ + ‖m‖ := by simpa using norm_add_le (ν₀ x - m) m
    have h2 : ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h2
    have h4 := hνm x
    rw [hVd]
    linarith
  have hηe : 4 * (1 + V) / (m.im / 2) * η' = η := by
    rw [hη'd]
    field_simp
  rw [hηe, ← baseData_shift h𝔪0 hγ, ← baseData_shift h𝔪0 hγ, hbase, hbase'] at hnear
  refine ⟨ed.trans hbase, hdom, ?_, ed'.trans hbase', hdom', hnear, fun x => ?_⟩
  · have hdm : (baseData H0 E 𝔪 γ m.im (gridX g γ i ω, gridTime g i) ν₀).m = 𝔪 / m.im := by
      simp only [baseData]
    rw [← hbase]
    refine ⟨fun x => (hf x).trans hΔ, conjPassiveStage_opNorm_mono hq0 hq4 hQ, ?_, hpass⟩
    rw [hdm, mul_comm]
    exact hJ
  · have hν1 : ∀ (p : (Site l → ℝ) × ℝ) (μ : Site l → ℂ),
        (baseData H0 E 𝔪 γ m.im p μ).ν x = μ x / (m.im : ℂ) := fun p μ => by
      simp only [baseData]
    rw [← hbase, ← hbase', hν1, hν1]
    have e1 : ν' x / (m.im : ℂ) - m / (m.im : ℂ) =
        (ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)) + (ν' x - ν₀ x) / (m.im : ℂ) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    exact (hclose x).trans (hρ1.trans (hη'm.trans hη'Y))

end

end AndersonEdge
