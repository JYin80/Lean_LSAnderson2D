module

public import AndersonEdge.Stage.WarmPath
public import AndersonEdge.Stage.WarmStart
public import AndersonEdge.Stage.StartEvent
public import AndersonEdge.Stage.StartOrdinary
public import AndersonEdge.Stage.StartSlope
public import AndersonEdge.Stage.EdgeCaps
public import Anderson2D.PathWarm.TwWarm

/-!
# Proposition 19 [pr:warm] at the edge, from the step units (§§17.1–18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state before join `j` of the process of a per-join family. -/
def stagePre' {κ : Type*} (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : RespData l :=
  stagePreE E u γ 𝔟 ρ m g (stageCorrE' c) k ω j

/-- The state at the grid node `i` of the process of a per-join family. -/
def stageData' {κ : Type*} (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : RespData l :=
  stageDataE E u γ 𝔟 ρ m g (stageCorrE' c) k ω i

/-- The prefix bounds of Proposition 19 [pr:warm] on a history reached at stage `j`: `TwGood` at
every node from the first join through join `j`, at every incoming join state, the hypotheses of the
join estimate of §18.2 [inw:12.2] at every incoming join state, and `J(s₀−) ≤ 𝔟^{.0033}`. -/
def TwPrefix' {κc : Type} (E u γ 𝔟 ρ Bs CP C Δ aS bS : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (k : ℕ → ℕ) (Fam : Set (Site l → ℝ))
    (Mo : ℕ) (Cm : ℕ → ℝ) (j : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
  let s₀ := dExp * Real.log 𝔟
  (stagePre' E u γ 𝔟 ρ m g c k ω 0).J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧
  (∀ i, k 0 ≤ i → i ≤ k j →
    TwGood (stageData' E u γ 𝔟 ρ m g c k ω i) d₀ m (gridTime g i) u 𝔟 Bs CP C Δ aS bS Fam Mo Cm) ∧
  ∀ j' ≤ j,
    TwGood (stagePre' E u γ 𝔟 ρ m g c k ω j') d₀ m (gridTime g (k j')) u 𝔟 Bs CP C Δ aS bS Fam
      Mo Cm ∧
    JumpHyp (stagePre' E u γ 𝔟 ρ m g c k ω j') d₀ (d₀.β / d₀.m) (gridTime g (k j')) u 𝔟
      (twA u 𝔟 s₀ (gridTime g (k j'))) (twBflat Bs u 𝔟 s₀ (gridTime g (k j'))) C aS bS
      (capLen 𝔟 s₀ (gridTime g (k j')))

/-- On the start event the incoming state of the first join is a positive solution with `K = u/Y`,
the comparison of §17.3 [sub:warm-3], (17.8) [eq:W8] with the coefficient `𝔟^{−dExp/4000}`, the
widths (17.6) [eq:W6] and the first spatial bound of §18.2 [inw:12.2], for every correction. The
smoothing coefficient is smaller than that of `EdgeWarmStmt`, which leaves room for the change of
the state at the first join. -/
theorem warmFirst_state {c C Ab B₀ L₀ Ag E u γ 𝔟 cg ρ Ca ϑ₁ aS bS Csp : ℝ} {jmax : ℕ} {m : ℂ}
    {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ} {Fam : Set (Site l → ℝ)}
    (hf : EdgeFrame c C Ab B₀ L₀ Ag u γ 𝔟 l E m g N k) (hc : 0 < c) (hu : 0 < u) (h𝔟 : 1 < 𝔟)
    {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ edgeStart E u γ 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g (k 0) Fam)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hℰ : ∀ j ω, (ℰ j ω).IsSymm) :
    (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω 0).isSome ∧
      PassiveDiagLine (stagePreE E u γ 𝔟 ρ m g ℰ k ω 0) Ca ∧
      TwWarmJoin_Start (stagePreE E u γ 𝔟 ρ m g ℰ k ω 0) (clData E u γ m.im (0, 0) (fun _ => m))
        m (gridTime g (k 0)) u 𝔟 Ca ϑ₁ aS bS Csp Fam := by
  obtain ⟨-, hcl, -, hk, hkn, ht, -⟩ := hf
  have hY : 0 < m.im := hc.trans_le hcl.free.im_ge
  have hγ : 0 < γ := hcl.base.1
  have hk0 : k 0 ≤ n := (hk.monotone (Nat.zero_le N)).trans hkn
  obtain ⟨h1, h2, -, h4, h5⟩ := edgeStart_node hk0 hω
  obtain ⟨e1, e2⟩ := edgeStart_pre E u γ 𝔟 ρ m g ℰ k ω
  obtain ⟨r1, r2, -, r4, -⟩ := h1 (k 0) le_rfl
  have hroot : (stagePreRootE E u γ 𝔟 ρ m g ℰ k ω 0).isSome := by rw [e2]; exact r1
  have hs0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
  have hst : RootState (stagePreE E u γ 𝔟 ρ m g ℰ k ω 0) := by
    rcases warmRun_pre_state E u γ 𝔟 ρ m g hℰ hk hγ hu hY h𝔟 ω 0 with h | h
    · exact h.2.1
    · rw [h.1] at hroot
      exact absurd hroot (by simp)
  have hm : (stagePreE E u γ 𝔟 ρ m g ℰ k ω 0).m = u / m.im := by
    simp only [stagePreE, stagePreOfE, baseData]
  refine ⟨hroot, e1 ▸ r4, hst, hm, ⟨_, ?_, e1 ▸ r2⟩, e1 ▸ h2 (k 0) le_rfl (by linarith), e1 ▸ h4,
    e1 ▸ h5⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (tsEvent_time_mono _ (Nat.le_succ i)))
    (tsEvent_bQty_nonneg _)

end Process

/-- The bounds of Proposition 19 [pr:warm] at the first join, as a tail: on the start event, for
every symmetric correction, the root before the join, `J(s₀−) ≤ 𝔟^{.0033}` and `TwGood`, and
`TwGood` after the join when its outputs `JoinOK` hold; for `C_P ≥ 4C_a + 1` and
`a_* ≤ a_endκ_w/(1600A_b)`. -/
theorem warmFirst_good (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) {Ab B₀ DS aρ CF Cc : ℝ} {t2 : Tier2} {t6 : Tier6}
    (hAb : 1 ≤ Ab) (h5 : Step5 B₀ DS aρ CF Cc) (h2 : t2.OK) (h6 : t6.OK)
    (hCP : 4 * t2.Ca + 1 ≤ t2.CP) (haq : t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab))
    (hCsp : ∀ jmax, 0 ≤ CspF Ab B₀ DS aρ t6.aS t6.bS CF jmax) :
    AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (fun _ Cs jmax C' ϑ u γ 𝔟 l _ E m n Ωs _ _ _ g _ k Fam =>
      ∀ ω ∈ (edgeUnitFrame c C ϑ₁ CspF).start Ab B₀ DS aρ CF t2 t6 ⟨Cs, jmax, C', ϑ⟩ u γ 𝔟 l E m n
          Ωs g (k 0) ↑Fam,
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, (∀ j ω, (ℰ j ω).IsSymm) →
      ∀ (Mo : ℕ) (Cm : ℕ → ℝ),
        let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
        let d₀ := clData E u γ m.im (0, 0) (fun _ => m)
        let s₀ := dExp * Real.log 𝔟
        let d := stagePreE E u γ 𝔟 ρ m g ℰ k ω 0
        let d' := stageDataE E u γ 𝔟 ρ m g ℰ k ω (k 0)
        ((stagePreRootE E u γ 𝔟 ρ m g ℰ k ω 0).isSome ∧ RootState d ∧ PassiveDiagLine d t2.Ca) ∧
        d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧
        TwGood d d₀ m s₀ u 𝔟 t2.Bs t2.CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS ↑Fam Mo Cm ∧
        (JoinOK 𝔟 Ab t6.aEnd t6.bS (twA u 𝔟 s₀) s₀ d d' (ℰ 0 ω) s₀ →
          TwGood d' d₀ m s₀ u 𝔟 t2.Bs t2.CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS ↑Fam Mo Cm)) := by
  obtain ⟨Cv, hCv, h⟩ := twWarmJoin_state
  have hbj : 0 < bjExp := by norm_num [bjExp]
  have hB₀ : 0 ≤ B₀ := by linarith [h5.1]
  have hrt := warmRecord_tail c C ϑ₁ CspF hc hC hAb B₀ CF t6.L₀s 0 0
  obtain ⟨ju, hrt⟩ := hrt
  refine ⟨ju, fun L₀ hL₀ Cs jmax hCs hj => ?_⟩
  obtain ⟨Cr, ϑr, hCr, hϑr, hrt⟩ := hrt L₀ hL₀ Cs jmax hCs hj
  refine ⟨max Cr (max ((Real.sqrt (CspF Ab B₀ DS aρ t6.aS t6.bS CF jmax) + 1) ^ 2)
      (Cv * (B₀ + 1))),
    min ϑr (min (ϑ₁ / 2) (bjExp / 2)), lt_max_of_lt_left hCr,
    lt_min hϑr (lt_min (by linarith) (by linarith)), fun C' ϑ hok => ?_⟩
  obtain ⟨o1, o2, hC', hϑ, hϑ'⟩ := hok
  simp only [max_le_iff, le_min_iff] at hC' hϑ hϑ'
  obtain ⟨Ag, mr, hrt⟩ := hrt C' ϑ ⟨o1, o2, hC'.1, hϑ, hϑ'.1⟩
  obtain ⟨m₁, h1⟩ := h c C Ab t2.Bs ϑ₁ ϑ B₀ t2.Ca _ t2.CP C' t6.aS t6.bS _ hc hC hAb
    h2.2.2.1 hϑ (by linarith) (by linarith) hB₀ h2.1 (hCsp jmax) hCP hC'.2.1 hC'.2.2 h6.1.le haq
  refine ⟨Ag, max mr m₁, ?_⟩
  intro u γ 𝔟 hu l _ E m n Ωs _ P _ g N k hf Fam hF ω hω ℰ hℰ Mo Cm ρ d₀ s₀ d d'
  simp only [max_le_iff] at hu
  have hr := hrt u γ 𝔟 hu.1 l E m n Ωs P g N k hf Fam hF
  have hu0 : 0 < u := by linarith [hr.size]
  have h𝔟 := hr.one_lt
  have hY : 0 < m.im := hc.trans_le hr.im_ge
  have hks : gridTime g (k 0) = s₀ := hf.2.2.2.2.2.1
  obtain ⟨q1, q0, q2⟩ := warmFirst_state hf hc hu0 h𝔟 hω ℰ hℰ
  obtain ⟨-, -, b3, b4, b5, -, -, b8, -⟩ := hf.2.1.base
  obtain ⟨hJ, hall⟩ := h1 u 𝔟 hu.2 b3 b4 b5 l b8 m hr.im_ge
    (hr.im_le.trans (by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ u by linarith [hr.size])]))
    ↑Fam hF.1 s₀ d d₀ rfl (hks ▸ q2)
  have hT : 0 ≤ tStar 𝔟 := Real.rpow_nonneg b3.le _
  have hA : 0 ≤ twA u 𝔟 s₀ s₀ := by unfold twA; positivity
  refine ⟨⟨q1, q2.1, q0⟩, hJ,
    hall d (twWarmJoin_refl q2.1 hT (Real.rpow_nonneg b3.le _) hA) Mo Cm, fun hJn => ?_⟩
  obtain ⟨hj1, hj2, hj3, hj4⟩ := id hJn
  have hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 2 := fun x =>
    ((hall d (twWarmJoin_refl q2.1 hT (Real.rpow_nonneg b3.le _) hA) Mo Cm).1.1 x).trans hr.delta
  obtain ⟨-, -, hst⟩ := conjActiveStart_states E u γ 𝔟 ρ m g ℰ k ω hℰ hf.2.2.2.1 hr.var hu0 hY h𝔟
    0 hν
  obtain ⟨t1, t2', t3, t4⟩ := hst hj1
  have hcap : capLen 𝔟 s₀ s₀ = 𝔟 ^ dExp := by
    have := Real.one_le_rpow h𝔟.le (show 0 ≤ dExp by norm_num [dExp])
    simpa [capLen] using this
  refine hall d' ⟨t1, t3, t4, fun x => ?_, hj2, hj3, ?_⟩ Mo Cm
  · have e : d'.ν x = (jumpState d (ℰ 0 ω) (tStar 𝔟)).ν x := by rw [← t2']
    rw [e]
    exact rowNode_jump_nu _ _ hj1 x
  · intro q hq hq'
    rw [hcap] at hj4
    exact hj4 q hq hq'

/-- The base of the path of Proposition 19 [pr:warm]. For `l ≤ 𝔟^{30A_b}` every history of the start
event with the bound of the potential lies in `warmStartSet`, and for every per-join family that is
allowed at the first join on cells of the join geometry: before the first join the root exists,
`J(s₀−) ≤ 𝔟^{.0033}`, `TwGood`, the hypotheses `JumpHyp` at the rate `a_*` and the lines of the
bundle hold; the join has the outputs `JoinOK`; after it the root exists and `TwGood` holds. -/
def WarmStartBody (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) : BodyFn :=
  fun _ Cs jmax C' ϑ u γ 𝔟 l _ E m n Ωs _ _ _ g N k Fam =>
    let U := edgeUnitFrame c C ϑ₁ CspF
    let t8 : Tier8 := ⟨Cs, jmax, C', ϑ⟩
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let cx := warmCtx DS u γ 𝔟 l E m g N k (edgeCaps t2.Bs u 𝔟 m.im)
    let Good : RespData l → Prop := fun d => TwGood d (clData E u γ m.im (0, 0) (fun _ => m)) m
      cx.s₀ u 𝔟 t2.Bs t2.CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS ↑Fam Mo t4.Cm
    (l : ℝ) ≤ 𝔟 ^ (30 * Ab) →
    ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 u γ 𝔟 l E m n Ωs g (k 0) ↑Fam ∩ startPot u γ g (k 0),
    ω ∈ warmStartSet U Ab B₀ DS aρ CF t2 t6 t8 u γ 𝔟 l E m n Ωs g k ↑Fam cx ∧
    ∀ (κc : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κc),
      let d := stagePreE E u γ 𝔟 ρ m g (stageCorrE' a) k ω 0
      let d' := stageDataE E u γ 𝔟 ρ m g (stageCorrE' a) k ω (k 0)
      CellGeom d (a.cell 0) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) 0 ω d →
      ((stagePreRootE E u γ 𝔟 ρ m g (stageCorrE' a) k ω 0).isSome ∧ RootState d ∧
        d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧ Good d ∧
        JumpHyp d (warmRef l cx) ((warmRef l cx).β / (warmRef l cx).m) cx.s₀ u 𝔟 (cx.A cx.s₀)
          (cx.B cx.s₀) C' t6.aS t6.bS (capLen 𝔟 cx.s₀ cx.s₀) ∧
        WarmProv t2 t4 t6 t8 cx (U.delta t8 𝔟 m.im) ↑Fam Mo d' cx.s₀ d cx.s₀) ∧
      JoinOK 𝔟 Ab t6.aEnd t6.bS cx.A cx.s₀ d d' (stageCorrE' a 0 ω) cx.s₀ ∧
      (stageRootE E u γ 𝔟 ρ m g (stageCorrE' a) k ω (k 0)).isSome ∧ RootState d' ∧ Good d'

set_option maxHeartbeats 1000000 in
-- all tails at the first join are combined and their bodies unfolded in one proof
/-- `WarmStartBody` holds for all large `u`, for `C_P` above a constant of the start constant `C_a`,
`C_pass ≥ C_a` and the rate `a_* ≤ a_endκ_w/(1600A_b)`. -/
theorem warmStart_body (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) (B₀ Ca : ℝ) (hB₀ : 0 ≤ B₀) (hCa : 0 < Ca) :
    ∃ CPs : ℝ, 0 < CPs ∧
    ∀ (Ab DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6), 1 ≤ Ab →
      Step5 B₀ DS aρ CF Cc → t2.OK → t4.OK → t6.OK → t2.Ca = Ca → Ca ≤ t2.Cpass → CPs ≤ t2.CP →
      t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab) → 2 ≤ t6.L₁ → 32 < t6.L₂ →
      (∀ jmax, 0 ≤ CspF Ab B₀ DS aρ t6.aS t6.bS CF jmax) →
      AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
        (WarmStartBody c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6) := by
  obtain ⟨CP₀, Co, ϑo, hCP₀, hCo, hϑo, hord⟩ := edgeStart_ordinary c C ϑ₁ B₀ Ca hc hC hϑ₁ hB₀ hCa
  refine ⟨max CP₀ (4 * Ca + 1), lt_max_of_lt_left hCP₀, ?_⟩
  intro Ab DS aρ CF Cc Mo t2 t4 t6 hAb h5 h2 h4 h6 hCat hpassC hCP hrate hL₁ hL₂ hCsp
  obtain ⟨Csq, hCsq, hOK⟩ := edgeUnitFrame_ok
  have hOK := hOK c C ϑ₁ CspF hc hC
  have hU := edgeUnitFrame_mesh c C ϑ₁ CspF
  have haρ : 19 ≤ aρ := h5.2.2.1
  -- the lines before the first join
  have caps := warmCaps_tail c C ϑ₁ CspF hc hC hAb B₀ CF t6.L₀s h2
  have cap := AsmTail.weaken caps fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.1
  have ord : StartAt (edgeUnitFrame c C ϑ₁ CspF) edgeCaps Ab B₀ DS aρ CF t2 t6 (ordLine t2.CP) := by
    refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨Co, ϑo, hCo, hϑo, fun C' ϑ hok => ?_⟩⟩
    obtain ⟨-, -, o3, o4, o5⟩ := hok
    obtain ⟨u₁, hord⟩ := hord t2.CP t2.Bs Ab aρ C' ϑ ((le_max_left _ _).trans hCP) h2.2.2.1 hAb haρ
      o3 o4 o5
    refine ⟨0, u₁, fun u γ 𝔟 hu l _ E m n Ωs _ P _ g N k hf Fam _ => ?_⟩
    obtain ⟨-, hcl, -, hk, hkn, ht, -⟩ := hf
    intro t8 A B cc ω hω ℰ
    have hw := (hord u γ 𝔟 hu l E m hcl n Ωs g k ((hk.monotone (Nat.zero_le N)).trans hkn) ht _ _ _
      jmax ↑Fam ω (by
        have := hω.1
        simp only [edgeUnitFrame, hCat] at this
        exact this) ℰ).1
    rw [ht]
    exact hw
  have lin : ∀ {Line : Line0},
      StartLineF (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ DS aρ CF t2 t6 Line →
      StartAt (edgeUnitFrame c C ϑ₁ CspF) edgeCaps Ab B₀ DS aρ CF t2 t6 Line :=
    fun h => StartAt.of_lineF hU cap ord h
  have spE := lin (warmStart_spatial _ _ _ _ _ _ _ hc hC hc hC hc hCsq hOK t2 h2 Ab hAb B₀ DS aρ CF
    Cc h5 t6 h6)
  have row := lin (warmStart_row _ _ _ _ _ _ _ hc hC hc hC hc hCsq hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6)
  have dis := lin (warmStart_displ _ _ _ _ _ _ _ hc hC hc hC hc hCsq hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6 t4.n₀ t4.K₀ h4.1 h4.2.1)
  have jh := lin (warmStart_jump _ _ _ _ _ _ _ hc hC hc hC hc hCsq hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6)
  obtain ⟨Cp, hCp, hpo⟩ := warmStart_poinc _ _ _ _ _ _ _ hc hC hc hC hc hCsq hOK
  have po := lin (hpo t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6)
  have act := lin (warmStart_active _ _ _ _ _ _ _ hc hC hc hC hc hCsq hOK t2 h2 Ab hAb B₀ DS aρ CF
    Cc h5 t6 h6 hL₁)
  have pas := lin (warmStart_passive _ _ _ _ _ _ _ hc hC hc hC hc hCsq hOK t2 h2 Ab hAb B₀ DS aρ CF
    Cc h5 t6 h6 hL₂)
  have mar : AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (fun _ Cs jmax C' ϑ u γ 𝔟 l _ E m n Ωs _ _ _ g _ k Fam =>
      ∀ ω ∈ (edgeUnitFrame c C ϑ₁ CspF).start Ab B₀ DS aρ CF t2 t6 ⟨Cs, jmax, C', ϑ⟩ u γ 𝔟 l E m n
          Ωs g (k 0) ↑Fam,
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
        let d := stagePreE E u γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0
        let s₀ := dExp * Real.log 𝔟
        FixedRatioLine d d 𝔟 (twA u 𝔟 s₀ s₀ ^ 2) (1 / 2)
          (m.im ^ 2 * remVar γ (60 * Real.log u) / 2) (u ^ (199 : ℝ) / γ)) := by
    obtain ⟨u₁, hm⟩ := edgeStart_margins c C ϑ₁ Ab B₀ aρ t2.Ca hc hC hAb hB₀ haρ h2.1
    refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ _ => ⟨0, u₁, ?_⟩⟩⟩
    intro u γ 𝔟 hu l _ E m n Ωs _ P _ g N k hf Fam _ ω hω ℰ
    obtain ⟨-, hcl, -, hk, hkn, ht, -⟩ := hf
    exact hm u γ 𝔟 hu l E m hcl n Ωs g k ((hk.monotone (Nat.zero_le N)).trans hkn) ht _ _ _ jmax
      ↑Fam ω hω ℰ
  have fst := warmFirst_good c C ϑ₁ CspF hc hC hϑ₁ (Cc := Cc) hAb h5 h2 h6
    (by rw [hCat]; exact (le_max_right _ _).trans hCP) hrate hCsp
  obtain ⟨𝔟₀, hfix⟩ := start_fixed 2 one_le_two
  have jn := warmJoins_tail c C ϑ₁ CspF hc hC hAb B₀ CF haρ h5.2.2.2.2 h6 hCp
  have sc := warmRecord_tail c C ϑ₁ CspF hc hC hAb B₀ CF t6.L₀s 𝔟₀ 0
  have fam : AsmTail (edgeUnitFrame c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (fun _ _ _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ _ _ Fam =>
        distFam (l := l) ⊆ (Fam : Set (Site l → ℝ))) :=
    ⟨0, fun _ _ _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨0, 0, by
      intro u γ 𝔟 _ l _ E m n Ωs _ P _ g N k _ Fam hF
      exact hF.2.1⟩⟩⟩
  have all := AsmTail.and hU (AsmTail.and hU (AsmTail.and hU mar caps) (AsmTail.and hU fst spE))
    (AsmTail.and hU (AsmTail.and hU row dis) (AsmTail.and hU (AsmTail.and hU jh po)
      (AsmTail.and hU (AsmTail.and hU act pas) (AsmTail.and hU jn sc))))
  clear mar caps fst ord spE row dis jh po act pas jn sc cap lin hpo
  refine AsmTail.weaken (AsmTail.and hU all fam) ?_
  rintro L₀ Cs jmax C' ϑ u γ 𝔟 l _ E m n Ωs _ P _ g N k Fam
    ⟨⟨⟨⟨mar, caps⟩, fst, spE⟩, ⟨row, dis⟩, ⟨jh, po⟩, ⟨act, pas⟩, jn, hr⟩, hFam⟩
  unfold WarmStartBody
  intro U t8 ρ cx Good hl30 ω hω
  have h𝔟 := hr.one_lt
  have hu : 0 < u := by linarith [hr.size]
  have hY : 0 < m.im := hc.trans_le hr.im_ge
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hs₀ : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hr.stages.2.2.1
  have hk := hr.stages.1
  have hA0 : 0 < cx.A cx.s₀ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔟0 _) (caps.1.2.1 (dExp * Real.log 𝔟) le_rfl).1
  refine ⟨⟨hω, mar ω hω.1 _⟩, ?_⟩
  intro κc a d d' hcell hall
  have hsym : ∀ j ω, (stageCorrE' a j ω).IsSymm := stageCorrE'_isSymm a
  obtain ⟨⟨hroot, hRS, hpd⟩, hJ0, hG, hG'⟩ := fst ω hω.1 (stageCorrE' a) hsym Mo t4.Cm
  have q2 := spE ω hω (stageCorrE' a)
  have hJH := jh ω hω (stageCorrE' a)
  have hPo := po ω hω (stageCorrE' a)
  have hrow := row ω hω (stageCorrE' a)
  have hdis := dis ω hω (stageCorrE' a)
  have hact := act ω hω (stageCorrE' a)
  have hpas := pas ω hω (stageCorrE' a)
  simp only [hks] at q2 hJH hrow hdis hact hpas
  have hJ : JoinOK 𝔟 Ab t6.aEnd t6.bS cx.A cx.s₀ d d' (stageCorrE' a 0 ω) cx.s₀ :=
    jn hl30 κc a ω 0 _ _ _ _ _ cx.A hroot le_rfl hA0 (hJH q2) hPo hcell hall
  have hν : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 1 / 2 := fun x => (hG.1.1 x).trans hr.delta
  obtain ⟨-, hy, hst⟩ := conjActiveStart_states E u γ 𝔟 ρ m g (stageCorrE' a) k ω hsym hk hr.var hu
    hY h𝔟 0 hν
  obtain ⟨r2, -, r3, r4⟩ := hst hJ.1
  have r1 : (stageRootE E u γ 𝔟 ρ m g (stageCorrE' a) k ω (k 0)).isSome := by
    rcases warmRun_data_state E u γ 𝔟 ρ m g hsym hk hr.var hu hY h𝔟 ω le_rfl with h | h
    · exact h.1
    · have h0 := (field_markov d' r2)
      have h3 := fixed_y_pos r2 0
      have h4 : d'.y 0 = 0 := by
        have e : d'.ν = 0 := h.2
        simp [RespData.y, e]
      linarith
  have hfl := hfix l 𝔟 hr.large d d' Ab t6.aEnd t6.bS cx.s₀ cx.s₀ (cx.A cx.s₀ ^ 2) cx.vlo cx.vhi
    cx.A _ hRS r2 r3 r4 (fun x => by have := hy x; norm_num at this ⊢; linarith) (sq_nonneg _)
    (mar ω hω.1 _) hJ
  refine ⟨⟨hroot, hRS, hJ0, hG, ?_, hG.1, hG.2.2.1,
    fun h => ?_, fun w hw x => (hpd w hw x).trans (hCat ▸ hpassC), hfl, hdis, hrow, hact, hpas,
    fun h => ?_, fun h => ?_⟩, hJ, r1, r2, hG' hJ⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10⟩ := hJH q2
    have hS := hG.2.2.1
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      ⟨hS.1, fun w hw F hF' => hS.2 w hw F (hFam hF')⟩, h10⟩
  · have := hr.first
    have := hr.size
    exact absurd (show 31 * Real.log u ≤ dExp * Real.log 𝔟 from h)
      (by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ u by linarith)])
  · have := hr.first
    exact absurd (hr.start30.trans (show _ ≤ dExp * Real.log 𝔟 from h)) (by linarith)
  · have := hr.first
    have := hr.size
    exact absurd (hr.start31.trans (show _ ≤ dExp * Real.log 𝔟 from h))
      (by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ u by linarith)])

/-- Proposition 19 [pr:warm] at the edge with (17.1) [eq:W1], over per-join cells and every family
of allowed corrections: a start event, causal tests before the joins with conditional rejection at
most `u^{−D_*}`, the prefix bounds at every node and both sides of every join, and the terminal
bounds at `s_w = 60 log u`. The bound of `‖Q‖` and the coefficient of (17.8) [eq:W8] are
`𝔟^{−dExp/10000}`. -/
def EdgeWarmStmt : Prop :=
  ∀ B B₀ Cc : ℝ, 0 < B → 40 < B₀ → ∃ d₀ Bs CP : ℝ, 0 < d₀ ∧ 0 < Bs ∧ 0 < CP ∧
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ Mo : ℕ, ∃ Cm Cv : ℕ → ℝ,
    ∀ DS aρ CF : ℝ, 0 < DS → 19 ≤ aρ → 0 < CF →
    ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
    ∃ ϑ C Ag u₀ : ℝ, 0 < ϑ ∧
    ∀ u 𝔟 M T d : ℝ, u₀ ≤ u → EdgeParams B d₀ u M T d →
    ∀ (l : ℕ) [NeZero l] (m : ℂ), BasePt Ab B₀ u (edgeVar M T) 𝔟 l (4 - d) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), (∀ F ∈ Fam, LipOne F) →
    distFam (l := l) ⊆ (Fam : Set (Site l → ℝ)) → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
    let γ := edgeVar M T
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∃ Start : Set (GridSpace (Site l) n Ωs), ∀ κc : Type,
    ∃ Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → Set (GridSpace (Site l) n Ωs),
    TestCausal' Tests ∧ ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j)) →
    (∀ j ω, j ≤ N → CellGeom (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    WarmConcl P k N Start (Tests c) (u ^ (-DS)) (u ^ (-DS))
      (TwPrefix' (4 - d) u γ 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k (Fam : Set (Site l → ℝ)) Mo Cm)
      (fun ω => SpatialEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) aS bS 1 C ∧
        ∀ v' : ℕ, v' ≤ Mo → TerminalEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) v' (Cv v'))

/-- The active mixed norm on the terminal interval, (18.3) [eq:W12] and (20.3) [eq:L2]: from
`51 log u` on, `‖C‖_mix ≤ C_x` at every node through join `j` and at every incoming state. -/
def LateMixed {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {κc : Type} (E u γ 𝔟 ρ Cx : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (k : ℕ → ℕ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  (∀ i, k 0 ≤ i → i ≤ k j → 51 * Real.log u ≤ gridTime g i →
    MixLe (stageData' E u γ 𝔟 ρ m g c k ω i).mass (stageData' E u γ 𝔟 ρ m g c k ω i).C Cx) ∧
  ∀ j' ≤ j, 51 * Real.log u ≤ gridTime g (k j') →
    MixLe (stagePre' E u γ 𝔟 ρ m g c k ω j').mass (stagePre' E u γ 𝔟 ρ m g c k ω j').C Cx

/-- `EdgeWarmStmt` with the bounded active mixed norm of (20.3) [eq:L2] on the terminal interval.
The constant `C_x` is fixed before `D_*`. -/
def EdgeLateStmt : Prop :=
  ∀ B B₀ Cc : ℝ, 0 < B → 40 < B₀ → ∃ d₀ Bs CP : ℝ, 0 < d₀ ∧ 0 < Bs ∧ 0 < CP ∧
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ Mo : ℕ, ∃ (Cx : ℝ) (Cm Cv : ℕ → ℝ), 0 < Cx ∧
    ∀ DS aρ CF : ℝ, 0 < DS → 19 ≤ aρ → 0 < CF →
    ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
    ∃ ϑ C Ag u₀ : ℝ, 0 < ϑ ∧
    ∀ u 𝔟 M T d : ℝ, u₀ ≤ u → EdgeParams B d₀ u M T d →
    ∀ (l : ℕ) [NeZero l] (m : ℂ), BasePt Ab B₀ u (edgeVar M T) 𝔟 l (4 - d) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), (∀ F ∈ Fam, LipOne F) →
    distFam (l := l) ⊆ (Fam : Set (Site l → ℝ)) → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
    let γ := edgeVar M T
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∃ Start : Set (GridSpace (Site l) n Ωs), ∀ κc : Type,
    ∃ Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ → Set (GridSpace (Site l) n Ωs),
    TestCausal' Tests ∧ ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j)) →
    (∀ j ω, j ≤ N → CellGeom (stagePre' (4 - d) u γ 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    WarmConcl P k N Start (Tests c) (u ^ (-DS)) (u ^ (-DS))
      (fun j ω => TwPrefix' (4 - d) u γ 𝔟 ρ Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k
          (Fam : Set (Site l → ℝ)) Mo Cm j ω ∧ LateMixed (4 - d) u γ 𝔟 ρ Cx m g c k j ω)
      (fun ω => SpatialEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) aS bS 1 C ∧
        ∀ v' : ℕ, v' ≤ Mo → TerminalEnd (stageData' (4 - d) u γ 𝔟 ρ m g c k ω (k N)) v' (Cv v'))

/-- The transient of (18.3) [eq:W12] is bounded from `51 log u` on, since `.17 − .009(51 − 31) < 0`:
the cap at order `B'₀` on `K ≤ u/c` after a first stage start at most `31 log u + 2L₀`. -/
theorem warmLate_cap (c L₀ : ℝ) (hc : 0 < c) : ∃ u₀ : ℝ, ∀ u K B0 sF j s : ℝ, u₀ ≤ u → 0 < K →
    K ≤ u / c → 0 ≤ B0 → j ≤ 31 * Real.log u + 2 * L₀ → sF ≤ s → 51 * Real.log u ≤ s →
    j ≤ s ∧ 0 ≤ pairCap B0 K sF j s ∧ pairCap B0 K sF j s ≤ 16 * (B0 + 1) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (max |L₀| (100 * (0.17 * |Real.log c| + 0.018 * |L₀|))) :=
    ⟨_, rfl⟩
  have t1 : 1 ≤ T := hT ▸ le_max_left _ _
  have t2 : |L₀| ≤ T := hT ▸ (le_max_left _ _).trans (le_max_right _ _)
  have t3 : 100 * (0.17 * |Real.log c| + 0.018 * |L₀|) ≤ T :=
    hT ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Real.exp T, fun u K B0 sF j s hu hK hKu hB hj hsF hs => ?_⟩
  have hu0 : 0 < u := (Real.exp_pos T).trans_le hu
  have hL : T ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hu
  have hL0 := (abs_le.1 (le_refl |L₀|)).2
  have hc0 := (abs_le.1 (le_refl |Real.log c|)).1
  have hjs : j ≤ s := by linarith
  have h1 : K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) ≤ 1 := by
    rw [Real.rpow_def_of_pos hK, ← Real.exp_add, Real.exp_le_one_iff]
    have : Real.log K ≤ Real.log u - Real.log c := by
      rw [← Real.log_div hu0.ne' hc.ne']
      exact Real.log_le_log hK hKu
    nlinarith
  have h0 : 0 ≤ K ^ (0.17 : ℝ) * Real.exp (-(0.009 * (s - j))) := by positivity
  have h2 : max 1 (16 * Real.exp (-(0.0005 * (s - sF)))) ≤ 16 := by
    refine max_le (by norm_num) ?_
    have : Real.exp (-(0.0005 * (s - sF))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have h3 : 0 ≤ max 1 (16 * Real.exp (-(0.0005 * (s - sF)))) := zero_le_one.trans (le_max_left _ _)
  exact ⟨hjs, mul_nonneg h3 (by linarith), mul_le_mul h2 (by linarith) (by linarith) (by norm_num)⟩

/-- A history reached at stage `j` starts in the start event and passes the earlier tests. -/
private theorem edgeWarmAux_reached {Ω : Type*} {Start : Set Ω} {T : ℕ → Set Ω} {j : ℕ} {ω : Ω}
    (h : ω ∈ stageReached Start T j) : ω ∈ Start ∧ ∀ j' < j, ω ∈ T j' := by
  induction j with
  | zero => exact ⟨h, fun j' hj' => absurd hj' (Nat.not_lt_zero j')⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih h1
    refine ⟨h3, fun j' hj' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h5 | rfl
    · exact h4 j' h5
    · exact h2

/-- The scale `K` of the state at a node of the process is `u/Y`. -/
private theorem edgeWarmAux_scale {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).m = u / m.im := by
  unfold stageDataE
  split_ifs <;> simp only [clData, baseData]

/-- The scale `K` of the state before a join of the process is `u/Y`. -/
private theorem edgeWarmAux_scalePre {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    (stagePreE E u γ 𝔟 ρ m g ℰ k ω j).m = u / m.im := by
  simp only [stagePreE, stagePreOfE, baseData]

/-- The hypotheses `JumpHyp` at a smaller spatial rate, from the first spatial bound there. -/
private theorem edgeWarmAux_rate {d d₀ : RespData l}
    {c₀ s u 𝔟 A B C aE aS bS R : ℝ} {Fam : Set (Site l → ℝ)} (hF : distFam (l := l) ⊆ Fam)
    (h : JumpHyp d d₀ c₀ s u 𝔟 A B C aE bS R) (hS : SpatialFirst d Fam aS bS R C) :
    JumpHyp d d₀ c₀ s u 𝔟 A B C aS bS R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨hS.1, fun w hw F hF' => hS.2 w hw F (hF hF')⟩, h10⟩

/-- The masses of a positive solution are positive. -/
private theorem edgeWarmAux_mass {d : RespData l} (hd : RootState d) (x : Site l) :
    0 < d.mass x := by
  obtain ⟨hβ, hm, H, E, -, hν, -⟩ := hd
  exact mul_pos (div_pos hβ hm) (pow_pos (hν.2.2 x) 2)

set_option maxHeartbeats 1000000 in
-- the tails of the path, the first join and the later joins are combined at one realization
/-- `EdgeLateStmt` from the eleven step units over every frame and the three lines of the ordinary
bounds at the frame of the warm stage. -/
theorem edgeLate_of_units (h : Units)
    (hsc : ∀ (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < c → 0 < C → 0 < ϑ₁ → EdgeScLine c C ϑ₁ CspF)
    (hsm : ∀ (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < c → 0 < C → 0 < ϑ₁ → EdgeSmLine c C ϑ₁ CspF)
    (hrow : ∀ (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < c → 0 < C → 0 < ϑ₁ → EdgeRowLine c C ϑ₁ CspF) : EdgeLateStmt := by
  intro B B₀ Cc₀ hB hB₀
  obtain ⟨d₀, c, C, Ca, ϑ₁, CspF, hd₀, hc, hC, hCa, hϑ₁, hprob⟩ := warmStart_prob B B₀ hB hB₀
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = max Cc₀ 1 := ⟨_, rfl⟩
  have hCc0 : 0 < Cc := hCc ▸ lt_max_of_lt_right one_pos
  obtain ⟨Csq, hCsq, hOK⟩ := edgeUnitFrame_ok
  have hOK := hOK c C ϑ₁ CspF hc hC
  obtain ⟨hBase, hRoot, -, hDel⟩ := edgeUnitFrame_base c C ϑ₁ CspF hc hC
  have hU := edgeUnitFrame_mesh c C ϑ₁ CspF
  -- the constants `C_pass`, `C_P`, `B_*`
  obtain ⟨Cgp, hCgp, h1⟩ := warmRun_units_choice h hc hC hc hC hc hCsq hOK
  obtain ⟨Cpass, CPb, hpass, hCPb, h1⟩ := h1 Ca hCa
  obtain ⟨CPs, hCPs, hbase⟩ := warmStart_body c C ϑ₁ CspF hc hC hϑ₁ B₀ Ca (by linarith) hCa
  obtain ⟨CP₁, hCP₁, hpc⟩ := warmPieces_tail (hsc c C ϑ₁ CspF hc hC hϑ₁)
    (hsm c C ϑ₁ CspF hc hC hϑ₁) (hrow c C ϑ₁ CspF hc hC hϑ₁) hB₀
  obtain ⟨CP, hCP⟩ : ∃ CP, CP = max (max CPb CP₁) (max Cpass CPs) := ⟨_, rfl⟩
  have p1 : CPb ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_left _ _)
  have p2 : CP₁ ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_left _ _)
  have p3 : Cpass ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_right _ _)
  have p4 : CPs ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Bs, hBs, hpc⟩ := hpc CP p2
  have h2 : Tier2.OK ⟨Ca, 1, Bs, CP, Cpass⟩ := ⟨hCa, one_pos, hBs, hCa.trans_le hpass, p3⟩
  have hCP0 : 0 < CP := hCPb.trans_le p1
  refine ⟨d₀, Bs, CP, hd₀, hBs, hCP0, fun A₀ hA₀ Mo => ?_⟩
  -- the exponent of §17.1 after `A₀` and `B₀`
  obtain ⟨Ab, hAA, hAb, hAbl⟩ := edgeAb_exists A₀ B₀ hA₀ (by linarith)
  obtain ⟨t4, h4, hcm, h1⟩ := h1 _ h2 rfl rfl p1 Ab hAb
  refine ⟨(16 * (t4.B0' 0 + 1)) ^ 2, t4.Cm, t4.Cv, by
    have := (h4.2.2.2 0).2.2.2
    positivity, fun DS aρ CF hDS haρ hCF => ?_⟩
  have h5 : Step5 B₀ DS aρ CF Cc := ⟨by linarith, hDS, haρ, hCF, hCc0⟩
  obtain ⟨t6, h6, hr, -, hr', hL₁, hL₂, hun⟩ := h1 Mo B₀ DS aρ CF Cc h5
  have hprob := hprob Ab DS aρ t6.aS t6.bS CF hAb hDS haρ h6.1 h6.2.2.1 h6.2.2.2.1.le hCF
  have caps := warmCaps_tail c C ϑ₁ CspF hc hC hAb B₀ CF t6.L₀s h2
  have path := warmRun_path hAb hU hBase hc hRoot hDel caps h2 h4 h6 hr hcm hun
    (fun 𝔪 h1 => by
      have := Real.rpow_nonneg (zero_le_one.trans h1) (-DS)
      positivity) (hpc Ab DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl le_rfl)
  have base := hbase Ab DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl hpass p4 hr' hL₁ hL₂
    fun jmax => (hprob jmax).1.le
  have joins := warmJoins_tail c C ϑ₁ CspF hc hC hAb B₀ CF haρ hCc0 h6 hCgp
  have scale := warmRecord_tail c C ϑ₁ CspF hc hC hAb B₀ CF t6.L₀s 0 0
  obtain ⟨jmax, H⟩ := AsmTail.and hU (AsmTail.and hU path base)
    (AsmTail.and hU caps (AsmTail.and hU joins scale))
  refine ⟨t6.aS, t6.bS, t6.L₀s, h6.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, fun L₀ hL₀ => ?_⟩
  -- the constants after `L₀`
  obtain ⟨hCsp, As, hprob⟩ := hprob jmax
  obtain ⟨ms, hprob⟩ := Filter.eventually_atTop.1 hprob
  obtain ⟨C', ϑ, hC', hϑ, H⟩ := H L₀ hL₀ 1 jmax one_pos le_rfl
  obtain ⟨Ag, 𝔪₀, H⟩ := H C' ϑ ⟨one_pos, le_rfl, le_rfl, hϑ, le_rfl⟩
  obtain ⟨mg, -, hgood⟩ := twWarmBounds_good c C Ab Bs CP hc hC hAb hBs hCP0.le
  obtain ⟨mx, hlate⟩ := warmLate_cap c L₀ hc
  refine ⟨ϑ, C', max Ag As, max (max 𝔪₀ ms) (max mg (max mx 1)), hϑ, ?_⟩
  intro u 𝔟 M T d hu hpar l _ m hbp n Ωs _ P _ g hmesh Fam hF1 hF2 hF3 N k hdiv
  simp only [max_le_iff] at hu
  obtain ⟨⟨m1, m2⟩, m3, m4, hu1⟩ := hu
  have hFam : FamOK Fam CF := ⟨hF1, hF2, hF3⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hbp
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra hlt
    have := Real.rpow_lt_one b3.le (not_le.1 hlt) (zero_lt_one.trans_le hA₀)
    linarith
  obtain ⟨b5', hl30⟩ := hAbl u 𝔟 l hu1 h𝔟1 (Nat.cast_nonneg l) b5 b8
  obtain ⟨m', -, -, hclean, hstartP⟩ := hprob u m2 M T d hpar l b6 b7 b8 𝔟 b3 b4 b5'
  obtain rfl : m' = m := freeRoot_unique l (4 - d) (edgeVar M T) b1
    hclean.base.2.2.2.2.2.2.2.2 b9
  have hf : EdgeFrame c C Ab B₀ L₀ (max Ag As) u (edgeVar M T) 𝔟 l (4 - d) m' g N k :=
    ⟨hAb, hclean, hmesh, hdiv⟩
  obtain ⟨⟨⟨Te, hT, hpath⟩, hstart⟩, ⟨hcaps, -⟩, hjoin, hrec⟩ :=
    H u (edgeVar M T) 𝔟 m1 l (4 - d) m' n Ωs P g N k (edgeFrame_mesh (le_max_left Ag As) hf)
      Fam hFam
  obtain ⟨hk, hkn, ht0, htN, -⟩ := id hdiv
  obtain ⟨hmS, hpS, -⟩ := hstartP n Ωs P g (k 0) ((hk.monotone (Nat.zero_le N)).trans hkn) ht0
    (edgeFrame_mesh (le_max_right Ag As) hf).2.2.1 Fam hFam
  have hu0 : 0 < u := by linarith
  have h𝔟 := hrec.one_lt
  have hY : 0 < m'.im := hc.trans_le hrec.im_ge
  intro γ ρ
  refine ⟨(edgeUnitFrame c C ϑ₁ CspF).start Ab B₀ DS aρ CF ⟨Ca, 1, Bs, CP, Cpass⟩ t6
    ⟨1, jmax, C', ϑ⟩ u γ 𝔟 l (4 - d) m' n Ωs g (k 0) (Fam : Set (Site l → ℝ)) ∩
      startPot u γ g (k 0), fun κc => ?_⟩
  -- the tests of the stages before the last join
  refine ⟨fun a j => if j < N then Te (stageCorrE' a) j else Set.univ,
    testCausal'_of_E (T := fun ℰ j => if j < N then Te ℰ j else Set.univ)
      (fun ℰ ℰ' j ω hj => ?_), fun a hΦ hV hall hgeom => ?_⟩
  · by_cases hjN : j < N
    · simp only [hjN, ite_true]
      exact hT.1 ℰ ℰ' j ω hj
    · simp only [hjN, ite_false]
  have hgeom' : ∀ j ω, j ≤ N →
      CellGeom (stagePre' (4 - d) u γ 𝔟 ρ m' g a k ω j) (a.cell j) Cc :=
    fun j ω hj => twWarmPath_geom_mono (hCc ▸ le_max_left _ _) (hgeom j ω hj)
  have hℰ : CorrHyp (4 - d) u γ 𝔟 ρ m' g k N 2 Cc (stageCorrE' a) :=
    warmCorr_hyp b1 hu0 h𝔟 hY hrec.im_sq a hΦ hV hall hgeom'
  have htime : ∀ i, k 0 ≤ i → dExp * Real.log 𝔟 ≤ gridTime g i := fun i hi => by
    have h1 : gridTime g (k 0) ≤ gridTime g i :=
      g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hi))
    exact ht0.symm.le.trans h1
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · rw [ht0] at htN
      have hs0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
      have := hrec.first
      linarith
    · exact h0
  -- the history up to every join
  have hist : ∀ J ≤ N, ∀ ω ∈ (edgeUnitFrame c C ϑ₁ CspF).start Ab B₀ DS aρ CF
        ⟨Ca, 1, Bs, CP, Cpass⟩ t6 ⟨1, jmax, C', ϑ⟩ u γ 𝔟 l (4 - d) m' n Ωs g (k 0)
        (Fam : Set (Site l → ℝ)) ∩ startPot u γ g (k 0),
      (∀ j < J, ω ∈ Te (stageCorrE' a) j) →
      WarmHistory Ab ⟨Ca, 1, Bs, CP, Cpass⟩ t4 t6 ⟨1, jmax, C', ϑ⟩
        (warmCtx DS u γ 𝔟 l (4 - d) m' g N k (edgeCaps Bs u 𝔟 m'.im)) (𝔟 ^ (-ϑ)) Cgp ↑Fam Mo
        ρ g k (stageCorrE' a) ω J := by
    intro J hJ ω hω htest
    obtain ⟨b1, b3⟩ := hstart hl30 ω hω
    obtain ⟨⟨-, -, -, -, -, b5⟩, b4, -⟩ :=
      b3 κc a (hgeom' 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine hpath _ hℰ ω b1 b5 b4 (fun j hj hj' hroot hin => ?_) J hJ htest
    have hs := htime (k j) (hk.monotone (Nat.zero_le j))
    exact hjoin hl30 κc a ω j _ _ _ _ _ _ hroot hs
      ((Real.rpow_pos_of_pos (zero_lt_one.trans h𝔟) _).trans_le (hcaps.2.1 _ hs).1) hin.2.1
      hin.2.2 (hgeom' j ω hj') (hall j ω hj')
  -- the bounds of the statement from the bundle
  have hG : ∀ {dF : RespData l} {sF : ℝ} {d₁ : RespData l} {s : ℝ}, d₁.m = u / m'.im →
      dExp * Real.log 𝔟 ≤ s →
      WarmProv ⟨Ca, 1, Bs, CP, Cpass⟩ t4 t6 ⟨1, jmax, C', ϑ⟩
        (warmCtx DS u γ 𝔟 l (4 - d) m' g N k (edgeCaps Bs u 𝔟 m'.im)) (𝔟 ^ (-ϑ)) ↑Fam Mo dF sF
        d₁ s →
      TwGood d₁ (clData (4 - d) u γ m'.im (0, 0) (fun _ => m')) m' s u 𝔟 Bs CP C' (𝔟 ^ (-ϑ))
        t6.aS t6.bS ↑Fam Mo t4.Cm := fun hK hs h =>
    hgood u 𝔟 m3 b3 b4 b5' m' hrec.im_ge
      (hrec.im_le.trans (by nlinarith [Real.log_nonneg hu1])) l _ _ _ C' _ t6.aS t6.bS ↑Fam Mo
      t4.Cm hK hs h.1 h.2.1 h.2.2.1
  have hsym : ∀ j ω, (stageCorrE' a j ω).IsSymm := hℰ.1.1
  have hlow51 : ¬ 51 * Real.log u ≤ dExp * Real.log 𝔟 := fun h => by
    have := hrec.first
    have := hrec.start30
    have := Real.log_nonneg hu1
    linarith
  have hℓ : ∀ i, k 0 ≤ i → k (lastJoin k i) ≤ i := fun i hi =>
    Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi
  have hdataS : ∀ ω i, k 0 ≤ i →
      (stageRootE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' a) k ω i).isSome →
      RootState (stageDataE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' a) k ω i) := fun ω i hi hr => by
    rcases warmRun_data_state (4 - d) u γ 𝔟 ρ m' g hsym hk b1 hu0 hY h𝔟 ω hi with h | h
    · exact h.2
    · rw [h.1] at hr
      exact absurd hr (by simp)
  have hpreS : ∀ ω j,
      (stagePreRootE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' a) k ω j).isSome →
      RootState (stagePreE (4 - d) u γ 𝔟 ρ m' g (stageCorrE' a) k ω j) := fun ω j hr => by
    rcases warmRun_pre_state (4 - d) u γ 𝔟 ρ m' g hsym hk b1 hu0 hY h𝔟 ω j with h | h
    · exact h.2.1
    · rw [h.1] at hr
      exact absurd hr (by simp)
  have hX : ∀ {dF : RespData l} {sF : ℝ} {d₁ : RespData l} {s : ℝ}, RootState d₁ → sF ≤ s →
      51 * Real.log u ≤ s →
      WarmProv ⟨Ca, 1, Bs, CP, Cpass⟩ t4 t6 ⟨1, jmax, C', ϑ⟩
        (warmCtx DS u γ 𝔟 l (4 - d) m' g N k (edgeCaps Bs u 𝔟 m'.im)) (𝔟 ^ (-ϑ)) ↑Fam Mo dF sF
        d₁ s →
      MixLe d₁.mass d₁.C ((16 * (t4.B0' 0 + 1)) ^ 2) := fun hd hsF hs h => by
    have hj31 : firstStart g k N (31 * Real.log u) ≤ 31 * Real.log u + 2 * L₀ :=
      terminal_firstStart hdiv (by linarith [hrec.first, Real.log_nonneg hu1])
        (by linarith [Real.log_nonneg hu1])
    have hB : 0 ≤ t4.B0' 0 := by linarith [(h4.2.2.2 0).2.2.2]
    obtain ⟨e0, e1, e2⟩ := hlate u (u / m'.im) (t4.B0' 0) _ (firstStart g k N (31 * Real.log u)) _
      m4 (div_pos hu0 hY) hrec.scale_le hB hj31 hsF hs
    have h3 := ((h.2.2.2.2.2.2.2.2.2.2 e0).2 0 (Nat.zero_le _)).1
    exact terminalCells_mix_mono (edgeWarmAux_mass hd) h3 (pow_le_pow_left₀ e1 e2 2)
  refine ⟨hpS, hmS, fun j => ?_, fun j hj => ?_, fun j hj ω hω => ?_, fun ω hω => ?_⟩
  · dsimp only
    split_ifs with hjN
    · exact (hT.2 _ hℰ).1 j hjN
    · exact MeasurableSet.univ
  · refine stb_jfb_mono (fun ω hω => ?_) (stb_jfb_le ?_ ((hT.2 _ hℰ).2 j hj))
    · have h1 := hω.2
      simp only [hj, ite_true] at h1
      exact h1
    · have := Real.rpow_nonneg hu0.le (-DS)
      linarith
  · obtain ⟨hωS, htest⟩ := edgeWarmAux_reached hω
    have htest' : ∀ j' < j, ω ∈ Te (stageCorrE' a) j' := fun j' hj' => by
      have h1 := htest j' hj'
      simp only [hj'.trans_le hj, ite_true] at h1
      exact h1
    have hh := hist j hj ω hωS htest'
    obtain ⟨⟨-, -, q1, q2, q3, -⟩, -, -, -, q6⟩ := (hstart hl30 ω hωS).2 κc a
      (hgeom' 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine ⟨⟨q1, fun i hi hi' => ?_, fun j' hj' => ⟨hG ?_
      (htime _ (hk.monotone (Nat.zero_le j'))) (hh.pre j' hj').2, ?_⟩⟩,
      fun i hi hi' hs => ?_, fun j' hj' hs => ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain rfl : i = k 0 := le_antisymm hi' hi
        rw [ht0]
        exact q6
      · exact hG (edgeWarmAux_scale _ _ _ _ _ _ _ _ _ _ _) (htime i hi) (hh.node hj0 i hi hi').2
    · exact edgeWarmAux_scalePre _ _ _ _ _ _ _ _ _ _ _
    · rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · rw [ht0]
        exact q3
      · exact edgeWarmAux_rate hF2 (hh.incoming j' hj0 hj').2.1 (hh.pre j' hj').2.2.1
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain rfl : i = k 0 := le_antisymm hi' hi
        exact absurd (hs.trans_eq ht0) (hlow51)
      · obtain ⟨r1, r2⟩ := hh.node hj0 i hi hi'
        exact hX (hdataS ω i hi r1) (stb_time_mono g (hℓ i hi)) hs r2
    · rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · exact absurd (hs.trans_eq ht0) (hlow51)
      · obtain ⟨r1, r2⟩ := hh.pre j' hj'
        exact hX (hpreS ω j' r1) (stb_time_mono g (hk.monotone (Nat.sub_le j' 1))) hs r2
  · obtain ⟨hωS, htest⟩ := edgeWarmAux_reached hω
    refine (hist N le_rfl ω hωS fun j' hj' => ?_).term hN (by rw [htN]; exact le_rfl)
    have h1 := htest j' hj'
    simp only [hj', ite_true] at h1
    exact h1

end AndersonEdge
