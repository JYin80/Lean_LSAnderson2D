module

public import Anderson2D.PathWarm.StartPot
public import Anderson2D.PathWarm.TwWarmStmt
public import Anderson2D.PathWarm.TwLines
public import Anderson2D.PathWarm.TwStart
public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Return.JumpRest
public import Anderson2D.PathWarm.TwWarmPath
public import Anderson2D.PathWarm.TwScalar
public import Anderson2D.PathWarm.TwSmooth
public import Anderson2D.PathWarm.TwRow
public import Anderson2D.PathWarm.TwRowNode

/-!
# The assembly of Proposition 16

Proposition 16 [tw:warm] from the step units of §14 at the transition frame, the lines of §20 and
the joins of Proposition 9 [co:jump].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The start event of Proposition 16 [tw:warm] on the transition frame: constants `c, C, C_a, ϑ₁`
of Proposition 15 [ts:clean] and a positive constant `C_sp` as a function of the later parameters,
for which the free estimates of the frame hold and `twStart' ∩ startPot` has probability at least
`1 − 𝔪^{−D_*}` and is measurable at the first join. -/
theorem twWarm_start_prob (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) :
    ∃ (c C Ca ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < c ∧ 0 < C ∧ 0 < Ca ∧ 0 < ϑ₁ ∧
    ∀ B₀ DS Ab aρ aS bS CF : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ → 0 < aS → 0 < bS → bS ≤ 1 →
      0 < CF → ∀ jmax : ℕ, 0 < CspF (B₀ + 1) DS Ab aρ aS bS CF jmax ∧
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    TsFree l 𝔪 𝔟 E m c C ∧
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (k₀ : ℕ),
    k₀ ≤ n → gridTime g k₀ = dExp * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
    let Start : Set (GridSpace (Site l) n Ωs) :=
      twStart' E 𝔪 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS (CspF (B₀ + 1) DS Ab aρ aS bS CF jmax)
        jmax m g (Fam : Set (Site l → ℝ)) k₀ ∩ startPot 𝔪 g k₀
    1 - 𝔪 ^ (-DS) ≤ (gridMeasure P).real Start ∧ MeasurableSet[gridPast k₀] Start := by
  obtain ⟨c, C, Ca, ϑ₁, hc, hC, hCa, hϑ₁, h⟩ := twStart'_prob κ hκ
  choose! CspF Ag 𝔪₀ hpos hprob using h
  refine ⟨c, C, Ca, ϑ₁, fun CL DS => CspF CL (DS + 1), hc, hC, hCa, hϑ₁, ?_⟩
  intro B₀ DS Ab aρ aS bS CF hB₀ hDS hAb haρ haS hbS hbS1 hCF jmax
  have hCL : 7 ≤ B₀ + 1 := by linarith
  have hDS1 : 0 < DS + 1 := by linarith
  refine ⟨hpos _ _ _ _ _ _ _ hCL hDS1 hAb haρ haS hbS hbS1 hCF jmax, ?_⟩
  have h1 := hprob _ _ _ _ _ _ _ hCL hDS1 hAb haρ haS hbS hbS1 hCF jmax
  obtain ⟨m₂, h2⟩ := startPot_prob B₀ (DS + 1)
  refine ⟨Ag (B₀ + 1) (DS + 1) Ab aρ aS bS CF jmax,
    max (𝔪₀ (B₀ + 1) (DS + 1) Ab aρ aS bS CF jmax) (max m₂ 2), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l _ hev hl32 hlB E hE m hm
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m2, m3⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hTF, h1⟩ := h1 𝔪 𝔟 m1 h𝔟 h𝔟𝔪 h𝔪𝔟 l hev
    ((pow_le_pow_right₀ (by linarith) (by norm_num)).trans hl32) hlB E hE m hm
  refine ⟨hTF, fun n Ωs _ P _ g k₀ hk₀ hs₀ hmesh Fam hFam => ?_⟩
  obtain ⟨p1, q1⟩ := h1 n Ωs P g k₀ hk₀ hs₀ hmesh Fam hFam
  have p2 := h2 𝔪 m2 l hlB n Ωs P g k₀
  have q2 := startPot_measurable (l := l) (Ωs := Ωs) 𝔪 g k₀
  refine ⟨?_, q1.inter q2⟩
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have e1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
    rw [← Real.rpow_neg_one 𝔪, ← Real.rpow_add h𝔪0]; congr 1; ring
  have e2 : 2 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
    have e3 : 2 * 𝔪⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h𝔪0]; exact m3
    have e4 := mul_le_mul_of_nonneg_left e3 (Real.rpow_nonneg h𝔪0.le (-DS))
    rw [e1]
    linarith
  have r := measureReal_union_add_inter (μ := gridMeasure (ι := Site l) P)
    (s := twStart' (l := l) (Ωs := Ωs) E 𝔪 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS
      (CspF (B₀ + 1) (DS + 1) Ab aρ aS bS CF jmax) jmax m g (Fam : Set (Site l → ℝ)) k₀)
    (gridPast_le k₀ _ q2)
  have r1 := measureReal_le_one (μ := gridMeasure (ι := Site l) P)
    (s := twStart' (l := l) (Ωs := Ωs) E 𝔪 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS
      (CspF (B₀ + 1) (DS + 1) Ab aρ aS bS CF jmax) jmax m g (Fam : Set (Site l → ℝ)) k₀ ∪
        startPot 𝔪 g k₀)
  linarith

/-- A history reached at stage `j` lies in the start event and has passed the earlier stages. -/
private theorem twWarm_reached {Ω : Type*} {Start : Set Ω} {T : ℕ → Set Ω} {j : ℕ} {ω : Ω}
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

set_option maxHeartbeats 1000000 in
-- the tails of the path, the first join and the later joins are combined at one realization
/-- Proposition 16 [tw:warm] from the twelve step units over every frame and the scalar, smoothing
and row lines at the transition frame (§20). -/
theorem tw_warm_of_units (h : Asm.Units)
    (hsc : ∀ (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < κ ∧ κ < 4 → 0 < c → 0 < C → 0 < ϑ₁ → TwScLine κ c C ϑ₁ CspF)
    (hsm : ∀ (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < κ ∧ κ < 4 → 0 < c → 0 < C → 0 < ϑ₁ → TwSmLine κ c C ϑ₁ CspF)
    (hrow : ∀ (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ),
      0 < κ ∧ κ < 4 → 0 < c → 0 < C → 0 < ϑ₁ → TwRowLine κ c C ϑ₁ CspF) :
    ∀ κ : ℝ, 0 < κ ∧ κ < 4 → ∀ Cc : ℝ, TwWarmStmtP κ Cc := by
  intro κ hκ Cc₀
  obtain ⟨c, C, Ca, ϑ₁, CspF, hc, hC, hCa, hϑ₁, hprob⟩ := twWarm_start_prob κ hκ
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = max Cc₀ 1 := ⟨_, rfl⟩
  have hCc0 : 0 < Cc := hCc ▸ lt_max_of_lt_right one_pos
  have hOK := twUnitFrame_ok κ c C ϑ₁ CspF hκ hc hC
  have hU := twUnitFrame_meshMono κ c C ϑ₁ CspF
  -- `C_pass`; `C_P`; `B_*`
  obtain ⟨Cgp, hCgp, h1⟩ := prop_asm_units_choice h hc hC hc hC hc hOK
  obtain ⟨Cpass, CPb, hpass, hCPb, h1⟩ := h1 Ca hCa
  obtain ⟨CPs, hCPs, hbase⟩ := twWarmPath_start κ c C ϑ₁ CspF hκ hc hC hϑ₁ Ca hCa
  obtain ⟨CP₁, hCP₁, hpc⟩ := twWarmPath_pieces (hsc κ c C ϑ₁ CspF hκ hc hC hϑ₁)
    (hsm κ c C ϑ₁ CspF hκ hc hC hϑ₁) (hrow κ c C ϑ₁ CspF hκ hc hC hϑ₁)
  obtain ⟨CP, hCP⟩ : ∃ CP, CP = max (max CPb CP₁) (max Cpass CPs) := ⟨_, rfl⟩
  have p1 : CPb ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_left _ _)
  have p2 : CP₁ ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_left _ _)
  have p3 : Cpass ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_right _ _)
  have p4 : CPs ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Bs, hBs, hpc⟩ := hpc CP p2
  have h2 : Tier2.OK ⟨Ca, 1, Bs, CP, Cpass⟩ := ⟨hCa, one_pos, hBs, hCa.trans_le hpass, p3⟩
  have hCP0 : 0 < CP := hCPb.trans_le p1
  refine ⟨Bs, CP, Ca, ϑ₁, c, hBs, hCP0, hCa, hϑ₁, hc, fun Ab hAb Mo => ?_⟩
  -- the constants after `A_b`, and after `B₀, D_*, a_ρ, C_F`
  obtain ⟨t4, h4, hcm, h1⟩ := h1 _ h2 rfl rfl p1 Ab hAb
  refine ⟨t4.Cm, t4.Cv, fun B₀ DS aρ CF hB₀ hDS haρ hCF => ?_⟩
  have h5 : Step5 B₀ DS aρ CF Cc := ⟨by linarith, hDS, haρ, hCF, hCc0⟩
  obtain ⟨t6, h6, hr, -, hr', hL₁, hL₂, hun⟩ := h1 Mo B₀ DS aρ CF Cc h5
  have hprob := hprob B₀ DS Ab aρ t6.aS t6.bS CF h5.1 hDS hAb haρ h6.1 h6.2.2.1 h6.2.2.2.1.le hCF
  have caps := twWarmPath_caps (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF t6.L₀s h2
  have path := prop_asm_path hAb hU hOK.1 hc hOK.2.1 hOK.2.2.2.2.1 caps h2 h4 h6 hr hcm hun
    (fun 𝔪 h1 => by
      have := Real.rpow_nonneg (zero_le_one.trans h1) (-DS)
      positivity) (hpc Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl le_rfl)
  have base := hbase Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl hpass p4 hr' hL₁ hL₂
    fun jmax => (hprob jmax).1.le
  have joins := twWarmPath_joins (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF aρ hCc0 h6 hCgp
  have scale := twWarmPath_scale (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF t6.L₀s 0
  obtain ⟨jmax, H⟩ := AsmTail.and hU (AsmTail.and hU path base)
    (AsmTail.and hU caps (AsmTail.and hU joins scale))
  refine ⟨t6.aS, t6.bS, t6.L₀s, h6.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, fun L₀ hL₀ => ?_⟩
  -- the constants after `L₀`
  obtain ⟨hCsp, As, ms, hprob⟩ := hprob jmax
  obtain ⟨C', ϑ, hC', hϑ, H⟩ := H L₀ hL₀ 1 jmax one_pos le_rfl
  obtain ⟨Ag, 𝔪₀, H⟩ := H C' ϑ ⟨one_pos, le_rfl, le_rfl, hϑ, le_rfl⟩
  obtain ⟨mg, -, hgood⟩ := twWarmBounds_good c C Ab Bs CP hc hC hAb hBs hCP0.le
  refine ⟨jmax, ϑ, C', CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF jmax, max Ag As,
    max (max 𝔪₀ ms) mg, hϑ, hCsp, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟𝔪 h𝔪𝔟 l _ hev hl32 hlB E hE m hm n Ωs _ P _ g hmesh Fam hF1 hF2 hF3 N k hdiv
    κc
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3⟩ := h𝔪
  have hFam : FamOK Fam CF := ⟨hF1, hF2, hF3⟩
  obtain ⟨hTF, hprob⟩ := hprob 𝔪 𝔟 m2 h𝔟0 h𝔟𝔪 h𝔪𝔟 l hev hl32 hlB E hE m hm
  have hf : (twUnitFrame κ c C ϑ₁ CspF).frame Ab B₀ L₀ (max Ag As) 𝔪 𝔟 l E m g N k :=
    ⟨h𝔟0, h𝔟𝔪, h𝔪𝔟, hev, hl32, hlB, hE, hm, hTF, hmesh, hdiv⟩
  have hfs := hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_right Ag As) hf
  obtain ⟨⟨⟨T, hT, hpath⟩, hstart⟩, ⟨hcaps, -⟩, hjoin,
      ⟨h𝔪0, h𝔟, hY, hYlo, hYup, hYm⟩, ⟨hs30, -, -⟩, -, -, -⟩ :=
    H 𝔪 𝔟 m1 l E m n Ωs P g N k (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_left Ag As) hf) Fam hFam
  obtain ⟨hk, hkn, ht0, htN, -⟩ := id hdiv
  obtain ⟨hpS, hmS⟩ := hprob n Ωs P g (k 0) ((hk.monotone (Nat.zero_le N)).trans hkn) ht0
    hfs.2.2.2.2.2.2.2.2.2.1 Fam hFam
  -- the tests of the stages before the last join
  refine ⟨fun a j => if j < N then T (stageCorrE' a) j else Set.univ,
    testCausal'_of_E (T := fun ℰ j => if j < N then T ℰ j else Set.univ)
      (fun ℰ ℰ' j ω hj => ?_), fun a hΦ hV hall hgeom => ?_⟩
  · by_cases hjN : j < N
    · simp only [hjN, ite_true]
      exact hT.1 ℰ ℰ' j ω hj
    · simp only [hjN, ite_false]
  have hgeom' : ∀ j ω, j ≤ N →
      CellGeom (stagePre' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g a k ω j) (a.cell j) Cc :=
    fun j ω hj => twWarmPath_geom_mono (hCc ▸ le_max_left _ _) (hgeom j ω hj)
  have hℰ : CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc (stageCorrE' a) :=
    twWarmPath_corrHyp h𝔪0 h𝔟 hY hYm a hΦ hV hall hgeom'
  have htime : ∀ i, k 0 ≤ i → dExp * Real.log 𝔟 ≤ gridTime g i := fun i hi => by
    have h1 : gridTime g (k 0) ≤ gridTime g i :=
      g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hi))
    exact ht0.symm.le.trans h1
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · rw [ht0] at htN
      have hs0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
      linarith
    · exact h0
  -- the history up to every join
  have hist : ∀ J ≤ N, ∀ ω ∈ twStart' (l := l) (Ωs := Ωs) E 𝔪 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁
        t6.aS t6.bS (CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF jmax) jmax m g
        (Fam : Set (Site l → ℝ)) (k 0) ∩ startPot 𝔪 g (k 0), (∀ j < J, ω ∈ T (stageCorrE' a) j) →
      prop_History Ab ⟨Ca, 1, Bs, CP, Cpass⟩ t4 t6 ⟨1, jmax, C', ϑ⟩
        (prop_Ctx DS 𝔪 𝔟 l E m g N k (twCaps Bs 𝔪 𝔟 m.im)) (𝔟 ^ (-ϑ)) Cgp ↑Fam Mo
        (((l : ℝ) ^ 2) ^ (-aρ)) g k (stageCorrE' a) ω J := by
    intro J hJ ω hω htest
    obtain ⟨b1, b3⟩ := hstart ω hω
    obtain ⟨⟨-, -, -, -, -, b5⟩, b4, -⟩ :=
      b3 κc a (hgeom' 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine hpath _ hℰ ω b1 b5 b4 (fun j hj hj' hroot hin => ?_) J hJ htest
    have hs := htime (k j) (hk.monotone (Nat.zero_le j))
    exact hjoin κc a ω j _ _ _ _ _ _ hroot hs
      ((Real.rpow_pos_of_pos h𝔟0 _).trans_le (hcaps.2.1 _ hs).1) hin.2.1 hin.2.2
      (hgeom' j ω hj') (hall j ω hj')
  -- the bounds of the statement from the stopped bundle
  have hG : ∀ {dF : RespData l} {sF : ℝ} {d : RespData l} {s : ℝ}, d.m = 𝔪 / m.im →
      dExp * Real.log 𝔟 ≤ s →
      prop_Prov ⟨Ca, 1, Bs, CP, Cpass⟩ t4 t6 ⟨1, jmax, C', ϑ⟩
        (prop_Ctx DS 𝔪 𝔟 l E m g N k (twCaps Bs 𝔪 𝔟 m.im)) (𝔟 ^ (-ϑ)) ↑Fam Mo dF sF d s →
      TwGood d (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m s 𝔪 𝔟 Bs CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS
        ↑Fam Mo t4.Cm := fun hK hs h =>
    hgood 𝔪 𝔟 m3 h𝔟0 h𝔟𝔪 h𝔪𝔟 m hYlo hYup l _ _ _ C' _ t6.aS t6.bS ↑Fam Mo t4.Cm hK hs h.1 h.2.1
      h.2.2.1
  have hKm : 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im := by field_simp
  refine ⟨hpS, hmS, fun j => ?_, fun j hj => ?_, fun j hj ω hω => ?_, fun ω hω => ?_⟩
  · dsimp only
    split_ifs with hjN
    · exact (hT.2 _ hℰ).1 j hjN
    · exact MeasurableSet.univ
  · refine stb_jfb_mono (fun ω hω => ?_) (stb_jfb_le ?_ ((hT.2 _ hℰ).2 j hj))
    · have h1 := hω.2
      simp only [hj, ite_true] at h1
      exact h1
    · have := Real.rpow_nonneg h𝔪0.le (-DS)
      linarith
  · obtain ⟨hωS, htest⟩ := twWarm_reached hω
    have htest' : ∀ j' < j, ω ∈ T (stageCorrE' a) j' := fun j' hj' => by
      have h1 := htest j' hj'
      simp only [hj'.trans_le hj, ite_true] at h1
      exact h1
    have hh := hist j hj ω hωS htest'
    obtain ⟨⟨-, -, b1, b2, b3, -⟩, -, -, -, b6⟩ := (hstart ω hωS).2 κc a
      (hgeom' 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine ⟨b1, fun i hi hi' => ?_, fun j' hj' => ⟨hG hKm
      (htime _ (hk.monotone (Nat.zero_le j'))) (hh.pre j' hj').2, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain rfl : i = k 0 := le_antisymm hi' hi
        rw [ht0]
        exact b6
      · refine hG ?_ (htime i hi) (hh.node hj0 i hi hi').2
        rw [← hKm]
        change (stageDataE E 𝔪 𝔟 _ m g _ k ω i).m = _
        unfold stageDataE
        split_ifs <;> rfl
    · rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · rw [ht0]
        exact b3
      · exact twWarmPath_jumpHyp hF2 (hh.incoming j' hj0 hj').2.1 (hh.pre j' hj').2.2.1
  · obtain ⟨hωS, htest⟩ := twWarm_reached hω
    refine (hist N le_rfl ω hωS fun j' hj' => ?_).term hN (by rw [htN]; exact le_rfl)
    have h1 := htest j' hj'
    simp only [hj', ite_true] at h1
    exact h1

end Anderson2D.PathWarm
