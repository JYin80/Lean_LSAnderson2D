module

public import Anderson2D.PathWarm.TwWarm
public import Anderson2D.Regrade.CentralExport
public import Anderson2D.Stage.PropClosed

/-!
# Proposition 16 with the late lines

Proposition 16 [tw:warm] with the bounded active mixed norm from `51 log 𝔪` and the pencil bounds
on every reached history, as §§24–28 read it.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace Anderson2D.Regrade

variable {l : ℕ} [NeZero l]

/-- The late lines on the run of Proposition 16 [tw:warm]: at every node from join `0` through
join `j` and at every incoming state. -/
def TwLate {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κc : Type}
    (E 𝔪 𝔟 ρ Cx : ℝ) (m : ℂ) (g : GridNodes n) (c : StageCorr' l (GridSpace (Site l) n Ωs) κc)
    (k : ℕ → ℕ) (j : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  (∀ i, k 0 ≤ i → i ≤ k j → LateLines (stageData' E 𝔪 𝔟 ρ m g c k ω i) 𝔪 𝔟 (gridTime g i) Cx) ∧
    ∀ j' ≤ j, LateLines (stagePre' E 𝔪 𝔟 ρ m g c k ω j') 𝔪 𝔟 (gridTime g (k j')) Cx

/-- Proposition 16 [tw:warm] with the late lines: `TwWarmStmtP` with `TwLate` on reached histories
and `C_x` with `C_{m'}, C'_{v'}`. -/
def TwWarmStmtG (κ Cc : ℝ) : Prop :=
    ∃ Bs CP Ca ϑ₁ cg : ℝ, 0 < Bs ∧ 0 < CP ∧ 0 < Ca ∧ 0 < ϑ₁ ∧ 0 < cg ∧
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ Mo : ℕ, ∃ (Cm Cv : ℕ → ℝ) (Cx : ℝ),
    ∀ B₀ DS aρ CF : ℝ, 32 ≤ B₀ → 0 < DS → 19 ≤ aρ → 0 < CF →
    ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
    ∃ (jmax : ℕ) (ϑ C Csp Ag 𝔪₀ : ℝ), 0 < ϑ ∧ 0 < Csp ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ Fam : Finset (Site l → ℝ), (∀ F ∈ Fam, LipOne F) →
    distFam (l := l) ⊆ (Fam : Set (Site l → ℝ)) → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    ∀ κc : Type, ∃ Tests : StageCorr' l (GridSpace (Site l) n Ωs) κc → ℕ →
      Set (GridSpace (Site l) n Ωs), TestCausal' Tests ∧
    ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κc,
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i) →
    (∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) →
    (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω
      (stagePre' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω j)) →
    (∀ j ω, j ≤ N →
      CellGeom (stagePre' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω j) (c.cell j) Cc) →
    WarmConcl P k N
      (twStart' E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) Ca ϑ₁ aS bS Csp jmax m g (Fam : Set (Site l → ℝ))
        (k 0) ∩
        startPot 𝔪 g (k 0)) (Tests c) (𝔪 ^ (-DS)) (𝔪 ^ (-DS))
      (fun j ω => TwPrefix' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k
        (Fam : Set (Site l → ℝ)) Mo Cm j ω ∧
        TwLate E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Cx m g c k j ω)
      (fun ω => SpatialEnd (stageData' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω (k N)) aS bS 1 C ∧
        ∀ v' : ℕ, v' ≤ Mo →
          TerminalEnd (stageData' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω (k N)) v' (Cv v'))

/-- A history reached at stage `j` lies in the start event and has passed the earlier stages. -/
private theorem pathExport_reached {Ω : Type*} {Start : Set Ω} {T : ℕ → Set Ω} {j : ℕ} {ω : Ω}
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

/-- The mixed bound is monotone when the masses are nonnegative. -/
private theorem pathExport_mix_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x)
    {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hst : s ≤ t) (h : MixLe c M s) : MixLe c M t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (Real.rpow_nonneg (Finset.sum_nonneg
    fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))

set_option maxHeartbeats 1000000 in
-- the tails of the path, of the first join, of the joins and of the late lines at one realization
/-- Proposition 16 [tw:warm] with the late lines, from the step units. -/
theorem rg_path_export (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hCc : 0 < Cc) (h : Asm.Units) :
    TwWarmStmtG κ Cc := by
  obtain ⟨c, C, Ca, ϑ₁, CspF, hc, hC, hCa, hϑ₁, hprob⟩ := twWarm_start_prob κ hκ
  have hOK := twUnitFrame_ok κ c C ϑ₁ CspF hκ hc hC
  have hU := twUnitFrame_meshMono κ c C ϑ₁ CspF
  -- `C_pass`; `C_P`; `B_*`
  obtain ⟨Cgp, hCgp, h1⟩ := prop_asm_units_choice h hc hC hc hC hc hOK
  obtain ⟨Cpass, CPb, hpass, hCPb, h1⟩ := h1 Ca hCa
  obtain ⟨CPs, hCPs, hbase⟩ := twWarmPath_start κ c C ϑ₁ CspF hκ hc hC hϑ₁ Ca hCa
  obtain ⟨CP₁, hCP₁, hpc⟩ := twWarmPath_pieces (twLines_scalar κ c C ϑ₁ CspF hκ hc hC hϑ₁)
    (twLines_smooth κ c C ϑ₁ CspF hκ hc hC hϑ₁) (twLines_row κ c C ϑ₁ CspF hκ hc hC hϑ₁)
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
  refine ⟨t4.Cm, t4.Cv, (16 * (t4.B0' 0 + 1)) ^ 2, fun B₀ DS aρ CF hB₀ hDS haρ hCF => ?_⟩
  have h5 : Step5 B₀ DS aρ CF Cc := ⟨by linarith, hDS, haρ, hCF, hCc⟩
  obtain ⟨t6, h6, hr, -, hr', hL₁, hL₂, hun⟩ := h1 Mo B₀ DS aρ CF Cc h5
  have hprob := hprob B₀ DS Ab aρ t6.aS t6.bS CF h5.1 hDS hAb haρ h6.1 h6.2.2.1 h6.2.2.2.1.le hCF
  have caps := twWarmPath_caps (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF t6.L₀s h2
  have path := prop_asm_path hAb hU hOK.1 hc hOK.2.1 hOK.2.2.2.2.1 caps h2 h4 h6 hr hcm hun
    (fun 𝔪 h1 => by
      have := Real.rpow_nonneg (zero_le_one.trans h1) (-DS)
      positivity) (hpc Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl le_rfl)
  have base := hbase Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl hpass p4 hr' hL₁ hL₂
    fun jmax => (hprob jmax).1.le
  have joins := twWarmPath_joins (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF aρ hCc h6 hCgp
  have scale := twWarmPath_scale (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF t6.L₀s 0
  -- the late lines: the pencil bounds at the nodes and the pair line from `51 log 𝔪`
  have hL₀s : 0 < t6.L₀s := h6.2.2.2.2.1
  have pencil := centralExport_pencil hc hC hOK.1 hOK.2.1 hOK.2.2.2.2.1 hAb B₀ CF hL₀s aρ
  have pair := centralExport_pairCap hc hC hOK.1 hOK.2.1 hAb B₀ CF hL₀s
  obtain ⟨m₁, hincr⟩ := centralExport_incr_tests B₀ DS
  obtain ⟨jmax, H⟩ := AsmTail.and hU (AsmTail.and hU (AsmTail.and hU path base)
    (AsmTail.and hU caps (AsmTail.and hU joins scale))) (AsmTail.and hU pencil pair)
  refine ⟨t6.aS, t6.bS, t6.L₀s, h6.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, fun L₀ hL₀ => ?_⟩
  -- the constants after `L₀`
  obtain ⟨hCsp, As, ms, hprob⟩ := hprob jmax
  obtain ⟨C', ϑ, hC', hϑ, H⟩ := H L₀ hL₀ 1 jmax one_pos le_rfl
  obtain ⟨Ag, 𝔪₀, H⟩ := H C' ϑ ⟨one_pos, le_rfl, le_rfl, hϑ, le_rfl⟩
  obtain ⟨mg, -, hgood⟩ := twWarmBounds_good c C Ab Bs CP hc hC hAb hBs hCP0.le
  refine ⟨jmax, ϑ, C', CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF jmax, max Ag As,
    max (max 𝔪₀ ms) (max mg m₁), hϑ, hCsp, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟𝔪 h𝔪𝔟 l _ hev hl32 hlB E hE m hm n Ωs _ P _ g hmesh Fam hF1 hF2 hF3 N k hdiv
    κc
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := h𝔪
  have hFam : FamOK Fam CF := ⟨hF1, hF2, hF3⟩
  obtain ⟨hTF, hprob⟩ := hprob 𝔪 𝔟 m2 h𝔟0 h𝔟𝔪 h𝔪𝔟 l hev hl32 hlB E hE m hm
  have hf : (twUnitFrame κ c C ϑ₁ CspF).frame Ab B₀ L₀ (max Ag As) 𝔪 𝔟 l E m g N k :=
    ⟨h𝔟0, h𝔟𝔪, h𝔪𝔟, hev, hl32, hlB, hE, hm, hTF, hmesh, hdiv⟩
  have hfs := hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_right Ag As) hf
  obtain ⟨⟨⟨⟨T, hT, hpath⟩, hstart⟩, ⟨hcaps, -⟩, hjoin,
      ⟨h𝔪0, h𝔟, hY, hYlo, hYup, hYm⟩, ⟨hs30, -, -⟩, -, -, -⟩, hpen, hpair⟩ :=
    H 𝔪 𝔟 m1 l E m n Ωs P g N k (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_left Ag As) hf) Fam hFam
  obtain ⟨hk, hkn, ht0, htN, -⟩ := id hdiv
  obtain ⟨hpS, hmS⟩ := hprob n Ωs P g (k 0) ((hk.monotone (Nat.zero_le N)).trans hkn) ht0
    hfs.2.2.2.2.2.2.2.2.2.1 Fam hFam
  -- the increment tests at every node are added to the tests of the path
  have hI := hincr 𝔪 m4 l n Ωs P g k N hk hkn hlB
    (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
  have h𝔪DS : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  have hT' := hT.inter (by positivity) (by positivity) hI
  -- the tests of the stages before the last join
  refine ⟨fun a j => if j < N then T (stageCorrE' a) j ∩ centralExport_incr 𝔪 g k j else Set.univ,
    testCausal'_of_E
      (T := fun ℰ j => if j < N then T ℰ j ∩ centralExport_incr 𝔪 g k j else Set.univ)
      (fun ℰ ℰ' j ω hj => ?_), fun a hΦ hV hall hgeom => ?_⟩
  · by_cases hjN : j < N
    · simp only [hjN, ite_true]
      exact hT'.1 ℰ ℰ' j ω hj
    · simp only [hjN, ite_false]
  have hℰ : CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc (stageCorrE' a) :=
    twWarmPath_corrHyp h𝔪0 h𝔟 hY hYm a hΦ hV hall hgeom
  have hsym : ∀ j ω, (stageCorrE' a j ω).IsSymm := stageCorrE'_isSymm a
  have htime : ∀ i, k 0 ≤ i → dExp * Real.log 𝔟 ≤ gridTime g i := fun i hi => by
    have h1 : gridTime g (k 0) ≤ gridTime g i := stb_time_mono g hi
    exact ht0.symm.le.trans h1
  have hs0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
  have hs51 : ¬51 * Real.log 𝔪 ≤ dExp * Real.log 𝔟 := fun h51 => by linarith
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · rw [ht0] at htN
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
      b3 κc a (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine hpath _ hℰ ω b1 b5 b4 (fun j hj hj' hroot hin => ?_) J hJ htest
    have hs := htime (k j) (hk.monotone (Nat.zero_le j))
    exact hjoin κc a ω j _ _ _ _ _ _ hroot hs
      ((Real.rpow_pos_of_pos h𝔟0 _).trans_le (hcaps.2.1 _ hs).1) hin.2.1 hin.2.2
      (hgeom j ω hj') (hall j ω hj')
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
  -- the mixed norm of the pair line from `51 log 𝔪`
  have hmix : ∀ {dF d : RespData l} {sF s : ℝ}, RootState d → sF ≤ s →
      prop_Prov ⟨Ca, 1, Bs, CP, Cpass⟩ t4 t6 ⟨1, jmax, C', ϑ⟩
        (prop_Ctx DS 𝔪 𝔟 l E m g N k (twCaps Bs 𝔪 𝔟 m.im)) (𝔟 ^ (-ϑ)) ↑Fam Mo dF sF d s →
      51 * Real.log 𝔪 ≤ s → MixLe d.mass d.C ((16 * (t4.B0' 0 + 1)) ^ 2) := by
    intro dF d sF s hd hF h h51
    have hB0 : 0 ≤ t4.B0' 0 := zero_le_one.trans (h4.2.2.2 0).2.2.2
    obtain ⟨a1, a2, a3⟩ := hpair (t4.B0' 0) sF s hB0 hF h51
    have h1 := ((h.2.2.2.2.2.2.2.2.2.2 a1).2 0 (Nat.zero_le Mo)).1
    exact pathExport_mix_mono (fun x => ((field_markov d hd).2.2.2.2.1 x).le)
      (pow_le_pow_left₀ a2 a3 2) h1
  refine ⟨hpS, hmS, fun j => ?_, fun j hj => ?_, fun j hj ω hω => ?_, fun ω hω => ?_⟩
  · dsimp only
    split_ifs with hjN
    · exact (hT'.2 _ hℰ).1 j hjN
    · exact MeasurableSet.univ
  · refine stb_jfb_mono (fun ω hω => ?_) (stb_jfb_le ?_ ((hT'.2 _ hℰ).2 j hj))
    · have h1 := hω.2
      simp only [hj, ite_true] at h1
      exact h1
    · linarith
  · obtain ⟨hωS, htest⟩ := pathExport_reached hω
    have htest' : ∀ j' < j, ω ∈ T (stageCorrE' a) j' ∧ ω ∈ centralExport_incr 𝔪 g k j' :=
      fun j' hj' => by
        have h1 := htest j' hj'
        simp only [hj'.trans_le hj, ite_true] at h1
        exact h1
    have hh := hist j hj ω hωS fun j' hj' => (htest' j' hj').1
    obtain ⟨⟨-, -, b1, b2, b3, -⟩, -, -, -, b6⟩ := (hstart ω hωS).2 κc a
      (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    have hpref : TwPrefix' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Bs CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS m g a k
        (Fam : Set (Site l → ℝ)) Mo t4.Cm j ω := by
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
    refine ⟨hpref, ?_⟩
    obtain ⟨-, hnode, hinc⟩ := hpref
    refine ⟨fun i hi hi' => ?_, fun j' hj' => ?_⟩
    · -- a node: the pencil bounds from the increment tests, the mixed norm from the pair line
      have hP := hpen (stageCorrE' a) hsym hℰ.2.1 ω hωS.2 j hj (fun j' hj' => (htest' j' hj').2)
        (fun j' hj' => by
          obtain ⟨-, -, -, -, -, -, -, -, -, -, e2, -⟩ := (hinc j' hj').2
          exact ⟨(hinc j' hj').1.1.1, e2⟩)
        i hi hi' (hnode i hi hi').1.1
      refine ⟨fun h51 => ?_, hP.1, hP.2.1, hP.2.2⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain rfl : i = k 0 := le_antisymm hi' hi
        rw [ht0] at h51
        exact absurd h51 hs51
      · obtain ⟨c1, c2⟩ := hh.node hj0 i hi hi'
        have hd := (prop_asm_data_state E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g hsym hk h𝔪0 hY h𝔟 ω
          hi).resolve_right fun h' => by
            change (stageRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω i).isSome at c1
            rw [h'.1] at c1
            exact absurd c1 (by simp)
        exact hmix hd.2 (stb_time_mono g
          (Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi)) c2 h51
    · -- an incoming state: the pencil bounds are among the hypotheses of Proposition 9
      obtain ⟨-, -, -, -, -, -, -, -, -, e1, e2, -, -, -, e3, -⟩ := (hinc j' hj').2
      refine ⟨fun h51 => ?_, e1, e2, e3⟩
      rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · rw [ht0] at h51
        exact absurd h51 hs51
      · obtain ⟨c1, c2⟩ := hh.pre j' hj'
        have hd := (prop_asm_pre_state E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g hsym hk h𝔪0 hY h𝔟 ω
          j').resolve_right fun h' => by
            change (stagePreRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω j').isSome
              at c1
            rw [h'.1] at c1
            exact absurd c1 (by simp)
        exact hmix hd.2.1 (stb_time_mono g (hk.monotone (Nat.sub_le j' 1))) c2 h51
  · obtain ⟨hωS, htest⟩ := pathExport_reached hω
    refine (hist N le_rfl ω hωS fun j' hj' => ?_).term hN (by rw [htN]; exact le_rfl)
    have h1 := htest j' hj'
    simp only [hj', ite_true] at h1
    exact h1.1

end Anderson2D.Regrade
