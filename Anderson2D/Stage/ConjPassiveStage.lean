module

public import Anderson2D.Stage.ConjPassivePath
public import Anderson2D.Stage.ConjActive

/-!
# Passive conjugation: the nodes of a stage

The states of one stage of the process of Proposition 8 [wa:prop] in the form that the passive
conjugation of §14.6 uses: under the stop of (14.2) [wa:ordinary], every node of a stage and the
node after it lie in the domain of the root field of the stage base, their states are the states
of the root field, the node conditions hold, and two consecutive states are close. The inverse
`C⁻¹` conjugated by the exponent of §14.6 is bounded at every state with a positive solution.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- `𝔟^{−s} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
theorem conjPassiveStage_small (Ab s ε : ℝ) (hAb : 0 < Ab) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-s) ≤ ε := by
  filter_upwards [eventually_ge_atTop ((ε⁻¹ ^ (1 / s)) ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  have h0 : 0 ≤ ε⁻¹ ^ (1 / s) := Real.rpow_nonneg (inv_nonneg.2 hε.le) _
  have h1 : ε⁻¹ ^ (1 / s) ≤ 𝔟 := (Real.rpow_le_rpow_iff h0 h𝔟.le hAb).1 (h𝔪.trans h𝔪𝔟)
  have h2 := Real.rpow_le_rpow h0 h1 hs.le
  rw [← Real.rpow_mul (inv_nonneg.2 hε.le), one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le]
  exact (inv_anti₀ (inv_pos.2 hε) h2).trans_eq (inv_inv ε)

/-- A larger bound of the operator norm. -/
theorem conjPassiveStage_opNorm_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => by positivity))

/-- The field within `1/2` of `m/Y` gives `1/2 ≤ y ≤ 2`. -/
theorem conjPassiveStage_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {Δ : ℝ} (hΔ : Δ ≤ 1 / 2)
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := by
  have h1 := abs_le.1 (rowNode_y hY h x)
  constructor <;> linarith [h1.1, h1.2]

/-- The conjugated inverse `W^r C⁻¹ W^{−r}` of §14.6 at a positive solution with `1/2 ≤ y ≤ 2` is
bounded uniformly in the Lipschitz functions `F` and the rates `|r| ≤ A`. -/
theorem conjPassiveStage_inv (d : RespData l) (hd : RootState d) {b R A : ℝ} (hR : 1 ≤ R)
    (hb : 0 < b) (hb1 : b ≤ 1) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ F : Site l → ℝ, LipOne F → ∀ r : ℝ, |r| ≤ A →
      OpLe (Wz (conjPassiveCol_phi d b R F) (r : ℂ) * d.C⁻¹ *
        Wz (conjPassiveCol_phi d b R F) (-(r : ℂ))) P := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  set S := ∑ x, ∑ z, ‖H x z‖ with hSd
  set Ch := ∑ x, ∑ z, |d.rho x z| with hChd
  have hS0 : 0 ≤ S := by positivity
  have hCh0 : 0 ≤ Ch := by positivity
  refine ⟨(2 * S * Real.exp (|A| * Ch ^ b) + 4 + 8 * S / Real.sqrt d.β) / d.β, by positivity,
    fun F hF r hr => ?_⟩
  have hSx : ∀ x, ∑ z ∈ Finset.univ.erase x, ‖H x z‖ ≤ S := fun x =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => norm_nonneg _)).trans
      (Finset.single_le_sum (f := fun x => ∑ z, ‖H x z‖) (fun _ _ => by positivity)
        (Finset.mem_univ x))
  have hrange : ∀ x z, x ≠ z → H x z ≠ 0 → d.rho x z ≤ Ch := fun x z _ _ =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |d.rho x z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ z)).trans
      (Finset.single_le_sum (f := fun x => ∑ z, |d.rho x z|) (fun _ _ => by positivity)
        (Finset.mem_univ x)))
  have h := conjPassiveCol_inv d hβ hm hH hν hG hSx hrange hR hb hb1 hy hF r
  refine conjPassiveCol_opLe_mono h (by positivity) ?_
  have h1 : |r| * Ch ^ b ≤ |A| * Ch ^ b :=
    mul_le_mul_of_nonneg_right (hr.trans (le_abs_self A)) (Real.rpow_nonneg hCh0 _)
  have h2 := Real.exp_le_exp.2 h1
  gcongr

/-- The powers of `𝔪` in the size of one step. -/
private theorem cps_pow {𝔪 B₀ S : ℝ} (h𝔪 : 4 ≤ 𝔪) (hB₀ : 0 ≤ B₀)
    (hS : S ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ)) : S ≤ 1 / 𝔪 * 𝔪 ^ (-(61 : ℝ)) ∧ S ≤ 1 / 𝔪 := by
  have h0 : 0 < 𝔪 := by linarith
  have h1 : 1 ≤ 𝔪 := by linarith
  have hinv : 1 / 𝔪 = 𝔪 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hS2 : S ≤ 𝔪 ^ (-(B₀ + 70)) := by
    refine hS.trans ?_
    rw [← Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hinv, ← Real.rpow_add h0]
    exact hS2.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  · rw [hinv]
    exact hS2.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))

/-- A positive root of the run found by a base step is within `ρ` of the root before the step. -/
private theorem cps_baseStep {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ := by
  unfold baseStep at h
  split_ifs at h with hex
  exact (Option.some.inj h) ▸ hex.exists.choose_spec

/-- The analytic gap of the base data is the gap of the unscaled resolvent. -/
private theorem cps_Q {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    analyticQ (baseData H0 E γ Y p ν).G (baseData H0 E γ Y p ν).β =
      analyticQ (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ (remVar γ p.2) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  ext a b
  simp only [analyticQ, baseData, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- `8(1 + C₀ + 2C₀(2 + log 𝔪)) ≤ ηc₀𝔪` for large `𝔪`. -/
private theorem cps_log (c₀ C₀ η : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hη : 0 < η) :
    ∀ᶠ 𝔪 : ℝ in atTop, 8 * (1 + C₀ + 2 * (C₀ * (2 + Real.log 𝔪))) ≤ η * c₀ * 𝔪 := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < η * c₀ / (32 * C₀) by positivity)
  filter_upwards [h1, eventually_ge_atTop (16 * (1 + 5 * C₀) / (η * c₀)),
    eventually_ge_atTop 1] with 𝔪 h1 h2 h3
  rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * C₀)
  have h5 : 16 * C₀ * (η * c₀ / (32 * C₀) * 𝔪) = η * c₀ * 𝔪 / 2 := by field_simp; ring
  nlinarith

/-- One step of the grid from a node `i` of stage `J` under the stop of (14.2) [wa:ordinary],
with bounded draws (§14.6): the node and the next node lie in the domain of the root field of the
stage base and carry its states, the node conditions hold at `i`, the two states are `η`-close and
the field moves by at most `η`. -/
theorem conjPassiveStage_step (c₀ C₀ Ab B₀ Cp aρ η : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (ω : GridSpace (Site l) n Ωs) (J i : ℕ), k J ≤ i → i < k (J + 1) → i < n →
      gridTime g (i + 1) ≤ 60 * Real.log 𝔪 →
      passDiagTests_stop E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp m g ℰ k ω i →
      (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      let H0 := stageBaseE m.im ℰ ω (J + 1)
      let d := stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω J
      let D := conjPassivePath_state H0 E 𝔪 m g ω
      d i = D i ∧ (gridX g (1 / 𝔪) i ω, gridTime g i) ∈ rootDomain' H0 E (1 / 𝔪) ∧
        ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp (D i) ∧ d (i + 1) = D (i + 1) ∧
        (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ∈ rootDomain' H0 E (1 / 𝔪) ∧
        ConjPassiveStart_Near (D i) (D (i + 1)) η ∧
        ∀ x, ‖(D (i + 1)).ν x - m / (m.im : ℂ)‖ ≤ ‖(D i).ν x - m / (m.im : ℂ)‖ + η := by
  obtain ⟨_, _, _, Ag₁, -, -, -, -, hstepF⟩ :=
    passDiagPath_step c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb hB₀ hCp haρ
  obtain ⟨Ag₂, -, hsize⟩ := conjActiveProb_step B₀ hB₀
  obtain ⟨V₀, -, hnext⟩ := conjActiveProb_next
  refine ⟨max Ag₁ Ag₂, ?_⟩
  filter_upwards [hstepF, passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀,
    cps_log c₀ C₀ η hc₀ hC₀ hη, eventually_ge_atTop (4 : ℝ), eventually_ge_atTop V₀,
    conjPassiveStage_small Ab (dExp / 10000) (1 / 4) (by linarith) (by norm_num [dExp])
      (by norm_num)] with 𝔪 hstep hnode hlg h𝔪4 hV₀ hsm
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag ℰ k hk hs hΔ hAg hmesh
    ω J i hJi hiJ hin ht2 hstop hdraw H0 d D
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h𝔪1
  have ht0 := stb_time_nonneg g i
  have hmono := stb_time_mono g (Nat.le_succ i)
  have ht1 : gridTime g i ≤ 60 * Real.log 𝔪 := hmono.trans ht2
  have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
    exact h1.trans (le_self_pow₀ (h𝔪1.trans h1) two_ne_zero)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans hl2
  obtain ⟨ν, ν', hν, hstep', hRS', hy', -⟩ := hstep 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs
    g E CP C Δ Ag ℰ k hk hs hΔ ((le_max_left _ _).trans hAg) hmesh ω J i hJi hiJ hin ht0 ht1 ht2
    hstop hdraw
  obtain ⟨ν₀, hν₀, hP, hD⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ CP C Δ Cp
    ℰ k hk hs haρ hΔ hCp ω J i hJi hiJ ht0 ht1 hstop
  obtain rfl : ν₀ = ν := Option.some.inj (hν₀.symm.trans hν)
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  obtain ⟨hroot', hclose⟩ := cps_baseStep hstep'
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set q : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) with hq
  have ed : d i = baseData H0 E (1 / 𝔪) m.im p ν₀ :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J i hJi hiJ).trans hD
  have ed' : d (i + 1) = baseData H0 E (1 / 𝔪) m.im q ν' := by
    obtain ⟨h1, h2⟩ := passDiagPath_next E 𝔪 𝔟 ρ m g ℰ k hk ω hJi hiJ hν hstep'
    rcases Nat.lt_or_ge (i + 1) (k (J + 1)) with h | h
    · exact (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω J (i + 1) (by omega) h).trans (h1 h)
    · have e : i + 1 = k (J + 1) := by omega
      rw [← h2 e, ← stageRunDataE_eq_pre, ← e]
  have hOK : passDiagData_OK (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) _ (gridTime g i) m 𝔟
      (Real.log 𝔪) _ CP C Δ Cp (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) := hstop.2
  obtain ⟨⟨hf, -, -, hQ, -, hJ, -, -, -⟩, hpass⟩ := hOK
  rw [hD] at hf hQ hJ hpass
  have hq4 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := hsm 𝔟 h𝔟0 h𝔪𝔟
  have hq0 : 0 ≤ 𝔟 ^ (-(dExp / 10000)) := Real.rpow_nonneg h𝔟0.le _
  obtain ⟨hdom, hbase⟩ := conjPassiveProb_root hP.realSym hγ hY hP.root hq0 (by linarith) hQ
  have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hνr : ν₀ = rootField' H0 E (1 / 𝔪) p := by
    have h1 := congrArg RespData.ν hbase
    funext x
    have h2 := congrFun h1 x
    simp only [conjPassiveProb_state, baseBranch, baseData] at h2
    exact (div_left_inj₀ hY').1 h2
  have hQ' : OpNormLe (analyticQ (stateG' H0 E (1 / 𝔪) p) (remVar (1 / 𝔪) p.2)) (1 / 4) := by
    have h1 := conjPassiveStage_opNorm_mono hq0 hq4 hQ
    rw [cps_Q hY, hνr] at h1
    exact h1
  have hcap : FieldCap (stateData' H0 E (1 / 𝔪) p) ((l : ℝ) ^ 2) := by
    have h := hP.cap
    rw [hνr] at h
    exact h
  have hS := hsize 𝔪 (by linarith) l hl2 n Ωs g Ag ((le_max_right _ _).trans hAg) hmesh ω i hdraw
  have hlV : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 62) := by
    have h2 : (𝔪 ^ (B₀ + 1)) ^ 2 = 𝔪 ^ (2 * B₀ + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      push_cast
      ring_nf
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hlB 2).trans ?_
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have hSl : (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) ≤ ((l : ℝ) ^ 2) ^ (-37 : ℝ) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hlV (by norm_num))
  obtain ⟨hdom', hν'r, -⟩ := hnext l H0 E (1 / 𝔪) m.im ((l : ℝ) ^ 2) p q ν' hP.realSym hγ hγ1 hY
    (hV₀.trans hl2) le_rfl ht0 (stb_time_nonneg g _) hP.beta_le hdom hQ' hcap (hS.trans hSl) hRS'
  have hbase' : baseData H0 E (1 / 𝔪) m.im q ν' = D (i + 1) := by
    rw [hν'r]
    rfl
  -- the sizes
  obtain ⟨hp1, hp2⟩ := cps_pow h𝔪4 hB₀ hS
  have hρ1 : ρ ≤ 1 / 𝔪 := by
    have h1 : ρ ≤ ((l : ℝ) ^ 2)⁻¹ := by
      rw [hρ, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    rw [one_div]
    exact h1.trans (inv_anti₀ h𝔪0 hl2)
  have hνm : ∀ x, ‖ν₀ x - m‖ ≤ 1 / 4 * m.im := fun x => by
    have h2 := (hf x).trans hΔ
    have e3 : ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) := (sub_div _ _ _).symm
    change ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 4 at h2
    rwa [e3, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY] at h2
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
    rw [hη'd, div_le_iff₀ (by positivity)]
    rw [hVd]
    linarith [abs_nonneg m.re]
  have hη'm : 1 / 𝔪 ≤ η' := by
    have h1 : V ≤ C₀ + 2 * (C₀ * (2 + Real.log 𝔪)) := by rw [hVd]; linarith
    have h2 : η * c₀ * 𝔪 ≤ η * m.im * 𝔪 := by gcongr
    have h3 : 8 * (1 + V) ≤ η * m.im * 𝔪 := by linarith
    have e : η * (m.im / 2) * 𝔪 = η * m.im * 𝔪 / 2 := by ring
    rw [hη'd, le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ h𝔪0, e]
    linarith
  have hrem : 𝔪 ^ (-(61 : ℝ)) ≤ remVar (1 / 𝔪) (gridTime g (i + 1)) := by
    have h6 : Real.exp (-(60 * Real.log 𝔪)) = 𝔪 ^ (-(60 : ℝ)) := by
      rw [Real.rpow_def_of_pos h𝔪0]
      congr 1
      ring
    have h7 : 𝔪 ^ (-(61 : ℝ)) = 1 / 𝔪 * 𝔪 ^ (-(60 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
      norm_num
    rw [h7, remVar, ← h6]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht2)) (by positivity)
  set S := ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
    |gridTime g (i + 1) - gridTime g i| with hSd
  have hS1 : gridTime g (i + 1) - gridTime g i ≤ S :=
    (le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hnear := conjPassiveStart_near hP.realSym hγ hY (p := p) (p' := q) hP.root hroot'
    (η := η') (V := V) (y₀ := m.im / 2) hη'0 hη'1 hmono (by linarith [hS1.trans (hp2.trans hη'm)])
    (fun x => ?_) (fun x => (hclose x).trans (hρ1.trans hη'm)) (by positivity) (fun x => ?_)
    (fun x => ?_) (fun x => ?_)
  rotate_left
  · have h1 : |gridX g (1 / 𝔪) (i + 1) ω x - gridX g (1 / 𝔪) i ω x| ≤ S := by
      have h2 := norm_le_pi_norm (gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω) x
      rw [Pi.sub_apply, Real.norm_eq_abs] at h2
      exact h2.trans (le_add_of_nonneg_right (abs_nonneg _))
    refine h1.trans (hp1.trans ?_)
    exact mul_le_mul hη'm hrem (by positivity) hη'0
  · have h1 := (Complex.abs_im_le_norm _).trans (hνm x)
    rw [Complex.sub_im, abs_le] at h1
    linarith [h1.1]
  · have h1 := hy' x
    have e2 : (baseData H0 E (1 / 𝔪) m.im q ν').y x = (ν' x).im / m.im :=
      Complex.div_ofReal_im _ _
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
  rw [hηe, hbase, hbase'] at hnear
  refine ⟨ed.trans hbase, hdom, ?_, ed'.trans hbase', hdom', hnear, fun x => ?_⟩
  · have h : ConjPassiveProb_Node m (𝔟 ^ (-(dExp / 12))) Cp (baseData H0 E (1 / 𝔪) m.im p ν₀) := by
      refine ⟨fun x => (hf x).trans hΔ, conjPassiveStage_opNorm_mono hq0 hq4 hQ, ?_, hpass⟩
      rw [mul_comm]
      exact hJ
    rw [hbase] at h
    exact h
  · have h : ‖(baseData H0 E (1 / 𝔪) m.im q ν').ν x - m / (m.im : ℂ)‖ ≤
        ‖(baseData H0 E (1 / 𝔪) m.im p ν₀).ν x - m / (m.im : ℂ)‖ + η := by
      change ‖ν' x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ + η
      have e1 : ν' x / (m.im : ℂ) - m / (m.im : ℂ) =
          (ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)) + (ν' x - ν₀ x) / (m.im : ℂ) := by ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
      exact (hclose x).trans (hρ1.trans (hη'm.trans hη'Y))
    rw [hbase, hbase'] at h
    exact h

end Anderson2D.Stage
