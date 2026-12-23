module

public import Anderson2D.Assign.Frame
public import Anderson2D.Free.GapCentral
public import Anderson2D.Regrade.CentralExport
public import Anderson2D.Regrade.CentralPrim
public import Anderson2D.Stage.Producer
public import Anderson2D.Stage.PropClosed

/-!
# The central run with causal pass events

Proposition 8 [wa:prop] as a local run whose pass events are its causal tests, with the terminal
root and the bounds (17.2) [as:spatial], (17.3) [as:form].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.Regrade

variable {l : ℕ} [NeZero l]

/-- The mixed bound is monotone when the masses are nonnegative. -/
private theorem cc_mix_mono {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) {M : Matrix (Site l) (Site l) ℂ}
    {s t : ℝ} (hst : s ≤ t) (h : MixLe c M s) : MixLe c M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hst (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _))

/-- The frame of a realization at large `𝔪`, and Proposition 9 [co:jump] at every join, as a tail:
`0 < 𝔪`, `1 < 𝔟`, `0 < Y ≤ 𝔪^{1/2}`, `s₀ < 31Λ`, the stage division, and the outputs `JoinOK` from
`JumpHyp`, the local Poincaré inequality, cells of the join geometry and allowed corrections. -/
private theorem cc_joins (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF aρ : ℝ)
    {Cc : ℝ} (hCc : 0 < Cc) {t6 : Tier6} (h6 : t6.OK) {Cgp : ℝ} (hCgp : 0 < Cgp) :
    AsmTail (centralFrame aE cg Cg) Ab B₀ CF t6.L₀s
      (fun L₀ _ _ C _ 𝔪 𝔟 l _ E m n Ωs _ _ _ g N k _ =>
      (0 < 𝔪 ∧ 1 < 𝔟 ∧ 0 < m.im ∧ m.im ^ 2 ≤ 𝔪 ∧ dExp * Real.log 𝔟 < 31 * Real.log 𝔪 ∧
        IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k) ∧
      ∀ (κ : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs)
        (j : ℕ) (d₀ : RespData l) (c₀ s₀ s B : ℝ) (A : ℝ → ℝ),
        let d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω j
        (stagePreRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω j).isSome → s₀ ≤ s →
        0 < A s → JumpHyp d d₀ c₀ s 𝔪 𝔟 (A s) B C t6.aEnd t6.bS (capLen 𝔟 s₀ s) →
        LocalPoinc d Cgp → CellGeom d (a.cell j) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) j ω d →
        JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀ d
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω (k j))
          (stageCorrE' a j ω) s) := by
  obtain ⟨m₁, h1⟩ := centralFrame_root aE cg Cg haE Ab
  obtain ⟨m₂, -, h2⟩ := stb_log_large (K0 := 2) (K1 := 1) (K2 := 1) (e := 1 / 2) (by norm_num)
    zero_le_one one_pos (by norm_num)
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨m₃, h3⟩ := prop_asm_joinOK_jump C t6.aEnd t6.bS (B₀ + 1) Ab Cc Cgp
    (one_pos.trans_le hok.2.2.1) (h6.1.trans h6.2.1) h6.2.2.1 h6.2.2.2.1 hAb hCc hCgp
  refine ⟨0, max (max m₁ m₂) (max m₃ 2), fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := h𝔪
  obtain ⟨r1, r2, -⟩ := h1 _ _ _ 𝔪 𝔟 l E m n g N k n1 hf
  obtain ⟨f1, f2, f3, f4, -, f6, -, -, -, -, f11⟩ := hf
  have hY : 0 < m.im := lt_of_lt_of_le (by norm_num) r1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have h𝔟 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one f1.le (not_lt.1 h) (by linarith : 0 ≤ Ab)
    linarith
  have hb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have h4 := Real.log_le_log f1 f2
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h4
    have h5 := Real.log_le_log (by norm_num) n4
    linarith
  refine ⟨⟨h𝔪0, h𝔟, hY, ?_, ?_, f11⟩, fun κ a ω j d₀ c₀ s₀ s B A hroot hs hA hJ hP hcell hall =>
    h3 𝔪 𝔟 n3 f1 f2 f3 l f4 f6 n Ωs E _ m g k κ a hY f11.1 ω j d₀ c₀ s₀ s B A hroot hs hA hJ hP
      hcell hall⟩
  · have h4 := h2 𝔪 n2
    have h5 : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by linarith
    calc m.im ^ 2 ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hY.le h5 2
      _ = 𝔪 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
  · have : dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left hb (by norm_num [dExp])
    norm_num [dExp] at this ⊢
    linarith

/-- An adapted per-join family that is allowed at every incoming state, on cells of the join
geometry, has the hypotheses `CorrHyp` of the step units at `C_J = 2`. -/
private theorem cc_corrHyp {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Cc : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ} (h𝔪 : 0 < 𝔪) (h𝔟 : 1 < 𝔟)
    (hY : 0 < m.im) (hYm : m.im ^ 2 ≤ 𝔪) {κ : Type} (c : StageCorr' l (GridSpace (Site l) n Ωs) κ)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i))
    (hall : ∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω
      (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j))
    (hgeom : ∀ j ω, j ≤ N → CellGeom (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j) (c.cell j) Cc) :
    CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc (stageCorrE' c) := by
  have hs : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
  refine ⟨⟨hs, stageCorrE'_measurable k c hΦ hV⟩,
    stageCorrE'_normLe c _ 𝔟 2 N h𝔟.le one_le_two (fun j ω _ => ?_)
      (fun j ω _ => stagePreE_realL_isSymm E 𝔪 𝔟 ρ m g _ k hs ω j) hall,
    stageCorrE'_range c _ Cc N hgeom⟩
  have ht : 0 ≤ gridTime g (k j) := by
    have h1 : g.time 0 ≤ g.time ⟨min (k j) n, by omega⟩ := g.strictMono.monotone (Fin.zero_le _)
    rwa [g.time_zero] at h1
  have e : (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j).β =
      m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (k j))) := rfl
  have h1 : Real.exp (-gridTime g (k j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : m.im ^ 2 * (1 / 𝔪) ≤ 1 := by
    rw [mul_one_div, div_le_one h𝔪]
    exact hYm
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) h1).trans h2

/-- The conclusion of Proposition 8 [wa:prop] on one frame with its causal tests as pass events:
the start event is an event of the past at the first join with failure at most `p₀`, before the
cells and the corrections; the tests reject with conditional probability at most `r`; on every
start history that passes the tests of the earlier stages the bounds of `StageTail` and the late
lines hold at every node and at every incoming state, `JumpHyp` holds at every incoming state and
the potential is at most `(1 + j)𝔪^{−.4}`; at the last join the terminal lines hold. -/
def CentralCausal_Run (cg Ca Bc Bs CP Cx : ℝ) (Cm Cv : ℕ → ℝ) (Mo : ℕ) (aρ Cc aS aEnd bS Cs : ℝ)
    (jmax : ℕ) (C ϑ 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ)) (p₀ r : ℝ) : Prop :=
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let A := capA (𝔪 / m.im) 𝔟 s₀
  let B := capB Bs (𝔪 / m.im) 𝔟 s₀
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  let Good : RespData l → ℝ → Prop := fun d s =>
    Ordinary d d₀ c₀ s m 𝔟 Λ (A s) (B s) CP C Δ ∧ SpatialFirst d ↑Fam aS bS (capLen 𝔟 s₀ s) C ∧
    (31 * Λ ≤ s → SpatialLate d aS bS (capLen 𝔟 s₀ s) C ∧ ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ Cm m')
  let GoodPre : RespData l → ℝ → Prop := fun d s =>
    Good d s ∧ SpatialFirst d ↑Fam aEnd bS (capLen 𝔟 s₀ s) C
  let Term : RespData l → Prop := fun d =>
    SpatialEnd d aS bS 1 C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (Cv v')
  let Start : Set (GridSpace (Site l) n Ωs) :=
    startEvent' E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) ∩ startPot 𝔪 g (k 0)
  MeasurableSet[gridPast (k 0)] Start ∧ 1 - p₀ ≤ (gridMeasure P).real Start ∧
  ∀ (κ : Type), ∃ T : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs),
  TestCausal' T ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
  (∀ j ω, j ≤ N → CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
  CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc (stageCorrE' c) ∧
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T c j)) ∧
  (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (stageRej Start (T c) j) r) ∧
  (∀ j ≤ N, ∀ ω ∈ stageReached Start (T c) j,
    (∀ i, k 0 ≤ i → i ≤ k j → Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i) ∧
      LateLines (stageData' E 𝔪 𝔟 ρ m g c k ω i) 𝔪 𝔟 (gridTime g i) Cx) ∧
    (∀ j' ≤ j, GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j')) ∧
      LateLines (stagePre' E 𝔪 𝔟 ρ m g c k ω j') 𝔪 𝔟 (gridTime g (k j')) Cx ∧
      Stage.JumpHyp (stagePre' E 𝔪 𝔟 ρ m g c k ω j') d₀ c₀ (gridTime g (k j')) 𝔪 𝔟
        (A (gridTime g (k j'))) (B (gridTime g (k j'))) C aEnd bS
        (capLen 𝔟 s₀ (gridTime g (k j')))) ∧
    ∀ i, k 0 ≤ i → i ≤ k j → ∀ x, |gridX g (1 / 𝔪) i ω x| ≤ (1 + j) * 𝔪 ^ (-(0.4 : ℝ))) ∧
  ∀ ω ∈ stageReached Start (T c) N, Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N))

/-- Proposition 8 [wa:prop] with causal pass events: the quantifier order of `StagePropG`. -/
def CentralCausal_Prop (aE cg Cg : ℝ) : Prop :=
  ∃ Ca Bc Bs CP : ℝ, 0 < Ca ∧ 0 < Bc ∧ 0 < Bs ∧ 0 < CP ∧
  ∀ Ab : ℝ, 1 ≤ Ab → ∃ (Cm Cv : ℕ → ℝ) (Cx : ℝ),
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∃ aS aEnd bS L₀s : ℝ, 0 < aS ∧ aS < aEnd ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧
  ∀ L₀ : ℝ, L₀s ≤ L₀ →
  ∃ (Cs : ℝ) (jmax : ℕ) (C ϑ Ag 𝔪₀ : ℝ), 0 < Cs ∧ 0 < C ∧ 0 < ϑ ∧
  ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  CentralCausal_Run cg Ca Bc Bs CP Cx Cm Cv Mo aρ Cc aS aEnd bS Cs jmax C ϑ 𝔪 𝔟 l E m P g N k Fam
    (2 * 𝔪 ^ (-DS)) (𝔪 ^ (-DS))

/-- The histories that the tests of the stages before `j` reach are the start histories that pass
those tests. -/
private theorem cc_reached {Ω : Type*} (S : Set Ω) (T : ℕ → Set Ω) (j : ℕ) (ω : Ω) :
    ω ∈ stageReached S T j ↔ ω ∈ S ∧ ∀ j' < j, ω ∈ T j' := by
  induction j with
  | zero => simp [stageReached]
  | succ j ih =>
    change ω ∈ stageReached S T j ∧ ω ∈ T j ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j' hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact h2 j' h
      · exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j' hj' => h2 j' (Nat.lt_succ_of_lt hj')⟩, h2 j (Nat.lt_succ_self j)⟩

/-- Proposition 8 [wa:prop] with causal pass events, from the step units. -/
theorem centralCausal_run (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (h : Asm.Units) : CentralCausal_Prop aE cg Cg := by
  have hOK := centralFrame_ok aE cg Cg haE hcg hCg
  have hU := centralFrame_meshMono aE cg Cg
  -- `C_a, B_c`; `C_pass`; `C_P`; `B_*`
  obtain ⟨Ca, Bc, hCa, hBc, hprob⟩ := prop_start_prob aE cg Cg haE hcg hCg
  obtain ⟨Cgp, hCgp, h1⟩ := prop_asm_units_choice h (by norm_num) one_pos (by positivity)
    (by positivity) hcg hOK
  obtain ⟨Cpass, CPb, hpass, hCPb, h1⟩ := h1 Ca hCa
  obtain ⟨CPs, hCPs, hbase⟩ :=
    prop_start_tail start_active start_passive aE cg Cg haE hcg hCg Ca hCa
  obtain ⟨CP₁, hCP₁, hpc⟩ := prop_central_pieces aE cg Cg haE hcg hCg
  obtain ⟨CP, hCP⟩ : ∃ CP, CP = max (max CPb CP₁) (max Cpass CPs) := ⟨_, rfl⟩
  have p1 : CPb ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_left _ _)
  have p2 : CP₁ ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_left _ _)
  have p3 : Cpass ≤ CP := hCP ▸ (le_max_left _ _).trans (le_max_right _ _)
  have p4 : CPs ≤ CP := hCP ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Bs, hBs, hpc⟩ := hpc CP p2
  have h2 : Tier2.OK ⟨Ca, Bc, Bs, CP, Cpass⟩ := ⟨hCa, hBc, hBs, hCa.trans_le hpass, p3⟩
  refine ⟨Ca, Bc, Bs, CP, hCa, hBc, hBs, hCPb.trans_le p1, fun Ab hAb => ?_⟩
  -- the constants after `A_b`, and after `M_o, B₀, D_*, a_ρ, C_F, C_c`
  obtain ⟨t4, h4, hcm, h1⟩ := h1 _ h2 rfl rfl p1 Ab hAb
  refine ⟨t4.Cm, t4.Cv, (16 * (t4.B0' 0 + 1)) ^ 2, fun Mo B₀ DS aρ CF Cc h5 => ?_⟩
  obtain ⟨t6, h6, hr, -, hr', hL₁, hL₂, hun⟩ := h1 Mo B₀ DS aρ CF Cc h5
  have path := prop_asm_path hAb hU hOK.1 (by norm_num) hOK.2.1 hOK.2.2.2.2.1
    (prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2) h2 h4 h6 hr hcm hun
    (fun 𝔪 h1 => mul_nonneg (by norm_num) (div_nonneg (Real.rpow_nonneg (by linarith) _)
      (by norm_num))) (hpc Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h6 rfl le_rfl)
  have base := hbase Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl hpass p4 hr' hL₁ hL₂
  have caps := prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2
  have joins := cc_joins aE cg Cg haE hAb B₀ CF aρ h5.2.2.2.2 h6 hCgp
  have c7 : (0 : ℝ) < 1 / 7 := by norm_num
  have cf0 : 0 < cg / 7 := by positivity
  have cF0 : 0 < Real.pi ^ 2 * Cg := by positivity
  have jh := start_jumpHyp _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK _ h2 Ab hAb B₀ DS aρ CF Cc h5
    t6 h6
  have hL₀s : 0 < t6.L₀s := h6.2.2.2.2.1
  have pencil := centralExport_pencil c7 one_pos hOK.1 hOK.2.1 hOK.2.2.2.2.1 hAb B₀ CF hL₀s aρ
  have pair := centralExport_pairCap c7 one_pos hOK.1 hOK.2.1 hAb B₀ CF hL₀s
  obtain ⟨m₁, hincr⟩ := centralExport_incr_tests B₀ DS
  obtain ⟨jmax, H⟩ := AsmTail.and hU (AsmTail.and hU (AsmTail.and hU path base)
    (AsmTail.and hU caps joins)) (AsmTail.and hU jh (AsmTail.and hU pencil pair))
  refine ⟨t6.aS, t6.aEnd, t6.bS, t6.L₀s, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
    fun L₀ hL₀ => ?_⟩
  -- the constants after `L₀`
  obtain ⟨Cs, As, ms, hCs, hprob⟩ := hprob B₀ DS Ab aρ h5.1 h5.2.1 hAb h5.2.2.1 jmax
  obtain ⟨C, ϑ, hC, hϑ, H⟩ := H L₀ hL₀ Cs jmax hCs le_rfl
  obtain ⟨Ag, 𝔪₀, H⟩ := H C ϑ ⟨hCs, le_rfl, le_rfl, hϑ, le_rfl⟩
  refine ⟨Cs, jmax, C, ϑ, max Ag As, max 𝔪₀ (max ms m₁), hCs, hC, hϑ, ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hFam
  unfold CentralCausal_Run
  obtain ⟨⟨⟨⟨T, hT, hpath⟩, hstart⟩, ⟨hcaps, -⟩, ⟨h𝔪0, h𝔟, hY, hYm, hs31, hdiv⟩, hjoin⟩, hjh, hpen,
      hpair⟩ :=
    H 𝔪 𝔟 (le_of_max_le_left h𝔪) l E m n Ωs P g N k
      (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_left _ _) hf) Fam hFam
  obtain ⟨hpS, hmS⟩ := hprob 𝔪 𝔟 (le_of_max_le_left (le_of_max_le_right h𝔪)) l E m n Ωs P g N k L₀
    (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_right _ _) hf)
  have hI := hincr 𝔪 (le_of_max_le_right (le_of_max_le_right h𝔪)) l n Ωs P g k N hdiv.1 hdiv.2.1
    hf.2.2.2.2.2.1 (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
  have h𝔪1 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  have hT := hT.inter (by positivity) (by positivity) hI
  obtain ⟨hk, -, ht0, htN, -⟩ := hdiv
  intro ρ Δ s₀ Λ A B d₀ c₀ Good GoodPre Term Start
  refine ⟨hmS, hpS, fun κ => ?_⟩
  refine ⟨fun c j => T (stageCorrE' c) j ∩ centralExport_incr 𝔪 g k j, testCausal'_of_E hT.1,
    fun c hΦ hV hall hgeom => ?_⟩
  have hℰ : CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc (stageCorrE' c) :=
    cc_corrHyp h𝔪0 h𝔟 hY hYm c hΦ hV hall hgeom
  have htime : ∀ j, s₀ ≤ gridTime g (k j) := fun j => by
    have h1 : gridTime g (k 0) ≤ gridTime g (k j) :=
      g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n (hk.monotone (Nat.zero_le j))))
    exact ht0.symm.le.trans h1
  -- the history up to every join
  have hist : ∀ J ≤ N, ∀ ω ∈ Start, (∀ j < J, ω ∈ T (stageCorrE' c) j) →
      prop_History Ab ⟨Ca, Bc, Bs, CP, Cpass⟩ t4 t6 ⟨Cs, jmax, C, ϑ⟩
        (prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) Δ Cgp ↑Fam Mo ρ g k (stageCorrE' c)
        ω J := by
    intro J hJ ω hω htest
    obtain ⟨b1, -, b3⟩ := hstart ω hω
    obtain ⟨b4, -, -, b5, -, -⟩ := b3 κ c (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    refine hpath _ hℰ ω b1 b5 b4 (fun j hj hj' hroot hin => ?_) J hJ htest
    exact hjoin κ c ω j _ _ _ _ _ _ hroot (htime j)
      ((Real.rpow_pos_of_pos (by linarith) _).trans_le (hcaps.2.1 _ (htime j)).1) hin.2.1 hin.2.2
      (hgeom j ω hj') (hall j ω hj')
  -- the bounds of the statement from the stopped bundle
  have hgood : ∀ {dF : RespData l} {sF : ℝ} {d : RespData l} {s : ℝ},
      prop_Prov ⟨Ca, Bc, Bs, CP, Cpass⟩ t4 t6 ⟨Cs, jmax, C, ϑ⟩
        (prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) Δ ↑Fam Mo dF sF d s → Good d s :=
    fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨hℰ, (hT.2 _ hℰ).1, fun j hj => stb_jfb_le (by linarith)
    (stb_jfb_mono (fun ω h => h.2) ((hT.2 _ hℰ).2 j hj)), fun j hj ω hω => ?_, fun ω hω => ?_⟩
  · obtain ⟨hωS, htest⟩ := (cc_reached _ _ j ω).1 hω
    have hh := hist j hj ω hωS fun j' hj' => (htest j' hj').1
    obtain ⟨-, b2, b3⟩ := hstart ω hωS
    obtain ⟨-, -, -, -, b6, b7⟩ := b3 κ c (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
    -- the hypotheses of Proposition 9 at every incoming state
    have hJ : ∀ j' ≤ j, JumpHyp (stagePre' E 𝔪 𝔟 ρ m g c k ω j') d₀ c₀ (gridTime g (k j')) 𝔪 𝔟
        (A (gridTime g (k j'))) (B (gridTime g (k j'))) C t6.aEnd t6.bS
        (capLen 𝔟 s₀ (gridTime g (k j'))) := by
      intro j' hj'
      rcases Nat.eq_zero_or_pos j' with rfl | hj0
      · obtain ⟨-, -, o1, -, o3⟩ := b2 (stageCorrE' c)
        have h1 := hjh A B hcaps ω hωS (stageCorrE' c)
        simp only [ht0] at h1
        change JumpHyp _ d₀ c₀ (gridTime g (k 0)) 𝔪 𝔟 (A (gridTime g (k 0)))
          (B (gridTime g (k 0))) C t6.aEnd t6.bS (capLen 𝔟 s₀ (gridTime g (k 0)))
        rw [ht0]
        exact h1 o1 o3
      · exact (hh.incoming j' hj0 hj').2.1
    have hfield : ∀ {d : RespData l} {s : ℝ}, Good d s →
        ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ := fun h => h.1.1
    -- the mixed norm from `51 log 𝔪`
    have hmix : ∀ {dF d : RespData l} {sF s : ℝ}, RootState d → sF ≤ s →
        prop_Prov ⟨Ca, Bc, Bs, CP, Cpass⟩ t4 t6 ⟨Cs, jmax, C, ϑ⟩
          (prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) Δ ↑Fam Mo dF sF d s →
        51 * Λ ≤ s → MixLe d.mass d.C ((16 * (t4.B0' 0 + 1)) ^ 2) := by
      intro dF d sF s hd hF h h51
      have hB0 : 0 ≤ t4.B0' 0 := zero_le_one.trans (h4.2.2.2 0).2.2.2
      obtain ⟨a1, a2, a3⟩ := hpair (t4.B0' 0) sF s hB0 hF h51
      have h1 := ((h.2.2.2.2.2.2.2.2.2.2 a1).2 0 (Nat.zero_le Mo)).1
      exact cc_mix_mono (fun x => ((field_markov d hd).2.2.2.2.1 x).le)
        (pow_le_pow_left₀ a2 a3 2) h1
    have hsym : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
    have hgoodPre : ∀ j' ≤ j, Good (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j')) :=
      fun j' hj' => hgood (hh.pre j' hj').2
    have good : (∀ i, k 0 ≤ i → i ≤ k j → Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
        ∀ j' ≤ j, GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j')) := by
      refine ⟨fun i hi hi' => ?_, fun j' hj' => ⟨hgood (hh.pre j' hj').2, ?_⟩⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · obtain rfl : i = k 0 := le_antisymm hi' hi
          rw [ht0]
          exact ⟨b6, b7, fun h31 => absurd h31 (not_le.2 hs31)⟩
        · exact hgood (hh.node hj0 i hi hi').2
      · rcases Nat.eq_zero_or_pos j' with rfl | hj0
        · rw [ht0]
          exact (b2 (stageCorrE' c)).2.2.2.2
        · exact (hh.incoming j' hj0 hj').1
    have pot : ∀ i, k 0 ≤ i → i ≤ k j → ∀ x, |gridX g (1 / 𝔪) i ω x| ≤
        (1 + j) * 𝔪 ^ (-(0.4 : ℝ)) := fun i hi hi' x =>
      centralExport_potential hωS.2 hk.monotone (fun j' hj' => (htest j' hj').2) hi hi' x
    refine ⟨fun i hi hi' => ⟨good.1 i hi hi', ?_⟩, fun j' hj' => ⟨good.2 j' hj',
      ⟨fun h51 => ?_, ?_⟩, hJ j' hj'⟩, pot⟩
    · have hgi : (∀ x, ‖(stageData' E 𝔪 𝔟 ρ m g c k ω i).ν x - m / (m.im : ℂ)‖ ≤ Δ) ∧
          (51 * Λ ≤ gridTime g i → MixLe (stageData' E 𝔪 𝔟 ρ m g c k ω i).mass
            (stageData' E 𝔪 𝔟 ρ m g c k ω i).C ((16 * (t4.B0' 0 + 1)) ^ 2)) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · obtain rfl : i = k 0 := le_antisymm hi' hi
          refine ⟨b6.1, fun h51 => ?_⟩
          rw [ht0] at h51
          have : 0 ≤ dExp * Real.log 𝔟 :=
            mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟.le)
          exact absurd h51 (not_le.2 (by change _ < 51 * Real.log 𝔪; linarith))
        · obtain ⟨c1, c2⟩ := hh.node hj0 i hi hi'
          have hd := (prop_asm_data_state E 𝔪 𝔟 ρ m g hsym hk h𝔪0 hY h𝔟 ω hi).resolve_right
            fun h' => by
              change (stageRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω i).isSome at c1
              rw [h'.1] at c1
              exact absurd c1 (by simp)
          exact ⟨hfield (hgood c2), hmix hd.2 (stb_time_mono g
            (Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi)) c2⟩
      exact ⟨hgi.2, hpen (stageCorrE' c) hsym hℰ.2.1 ω hωS.2 j hj (fun j' hj' => (htest j' hj').2)
        (fun j' hj' => ⟨hfield (hgoodPre j' hj'), (hJ j' hj').2.2.2.2.2.2.2.2.2.2.1⟩) i hi hi'
        hgi.1⟩
    · obtain ⟨c1, c2⟩ := hh.pre j' hj'
      have hd := (prop_asm_pre_state E 𝔪 𝔟 ρ m g hsym hk h𝔪0 hY h𝔟 ω j').resolve_right
        fun h' => by
          change (stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j').isSome at c1
          rw [h'.1] at c1
          exact absurd c1 (by simp)
      exact hmix hd.2.1 (stb_time_mono g (hk.monotone (Nat.sub_le j' 1))) c2 h51
    · obtain ⟨-, -, -, -, -, -, -, -, -, e1, e2, -, -, -, e3, -⟩ := hJ j' hj'
      exact ⟨e1, e2, e3⟩
  · obtain ⟨hωS, htest⟩ := (cc_reached _ _ N ω).1 hω
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | h0
      · rw [ht0] at htN
        have hs0 : 0 ≤ dExp * Real.log 𝔟 :=
          mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟.le)
        linarith
      · exact h0
    exact (hist N le_rfl ω hωS fun j' hj' => (htest j' hj').1).term hN (by rw [htN]; exact le_rfl)

/-! ### The metrics of the incoming states -/

section Met

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f(A) = U diag(f(λ)) Uᵀ` for a real symmetric `A` with orthonormal eigenvectors `U`. -/
private theorem cc_cfc_eq_mul_diagonal_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => f (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The quadratic form of `f(A)` in an orthonormal eigenbasis. -/
private theorem cc_cfc_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) =
      ∑ i, f (hA.eigenvalues i) * ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) i ^ 2 := by
  rw [cc_cfc_eq_mul_diagonal_mul hA f, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Parseval identity for the orthonormal eigenbasis of a real symmetric matrix. -/
private theorem cc_sum_sq_eigen_coords {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u : ι → ℝ) :
    ∑ i, ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) i ^ 2 = ∑ x, u x ^ 2 := by
  have h := cc_cfc_quadForm hA (fun _ => 1) u
  rw [cfc_const_one ℝ A (show IsSelfAdjoint A from hA)] at h
  simp only [one_mulVec, one_mul] at h
  rw [← h]
  simp only [dotProduct, sq]

/-- A lower bound of `f` on the eigenvalues is a lower bound of the form of `f(A)`. -/
private theorem cc_le_cfc_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ f (hA.eigenvalues i)) (u : ι → ℝ) :
    c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (cfc f A *ᵥ u) := by
  rw [cc_cfc_quadForm hA, ← cc_sum_sq_eigen_coords hA u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- The eigenvectors of a real symmetric matrix have unit length. -/
private theorem cc_sum_sq_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    ∑ x, (hA.eigenvectorBasis i) x ^ 2 = 1 := by
  rw [← one_pow 2, ← hA.eigenvectorBasis.orthonormal.1 i, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A lower bound of the form of `A` is a lower bound of its eigenvalues. -/
private theorem cc_le_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ u : ι → ℝ, c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u)) (i : ι) : c ≤ hA.eigenvalues i := by
  have h1 := h (⇑(hA.eigenvectorBasis i))
  have h2 : (⇑(hA.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
    rw [← cc_sum_sq_eigenvectorBasis hA i]
    simp only [dotProduct, sq]
  rwa [hA.mulVec_eigenvectorBasis i, dotProduct_smul, h2, cc_sum_sq_eigenvectorBasis hA i,
    smul_eq_mul, mul_one, mul_one] at h1

/-- A function that is nonnegative on the eigenvalues gives a positive semidefinite matrix. -/
private theorem cc_cfc_psd {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (h : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · exact cfc_predicate f A
  · have h1 := cc_le_cfc_quadForm hA h u
    simpa using h1

private theorem cc_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

omit [DecidableEq ι] in
/-- The square root is monotone: `P² ≼ Q²` gives `P ≼ Q` for `P, Q ≽ 0`. -/
private theorem cc_sqrt_mono {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ ((P * P) *ᵥ v) ≤ v ⬝ᵥ ((Q * Q) *ᵥ v)) : (Q - P).PosSemidef := by
  classical
  have hH : (Q - P).IsHermitian := hQ.1.sub hP.1
  refine hH.posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
  by_contra hneg
  have hneg' : hH.eigenvalues i < 0 := not_le.1 hneg
  set v : ι → ℝ := ⇑(hH.eigenvectorBasis i) with hv
  set μ := hH.eigenvalues i with hμ
  have hvv : v ⬝ᵥ v = 1 := by
    rw [← cc_sum_sq_eigenvectorBasis hH i]
    simp only [dotProduct, sq, hv]
  have he : (Q - P) *ᵥ v = μ • v := hH.mulVec_eigenvectorBasis i
  have hPv : P *ᵥ v = Q *ᵥ v - μ • v := by
    rw [← he, sub_mulVec]
    abel
  have hsq : ∀ {S : Matrix ι ι ℝ}, S.PosSemidef → v ⬝ᵥ ((S * S) *ᵥ v) = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
    intro S hS
    have hT : Sᵀ = S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hS.1
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hT]
  have hQ0 : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by simpa using hQ.dotProduct_mulVec_nonneg v
  have h1 := h v
  rw [hsq hP, hsq hQ, hPv, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, hvv, dotProduct_comm (Q *ᵥ v) v] at h1
  simp only [smul_eq_mul] at h1
  nlinarith [mul_nonneg (neg_nonneg.2 hneg'.le) hQ0, mul_pos_of_neg_of_neg hneg' hneg']

/-- The diagonal of the power `3/2` of a compression: for `R = Rᵀ ≽ 0` and a diagonal projection
`π`, `((πR²π)^{3/2})_xx ≤ (πR³π)_xx`. -/
private theorem cc_compress {R p : Matrix ι ι ℝ} (hR : R.PosSemidef) (hp : pᵀ = p)
    (hpp : p * p = p) (hp1 : ∀ v : ι → ℝ, v ⬝ᵥ (p *ᵥ v) ≤ v ⬝ᵥ v) (v : ι → ℝ) :
    v ⬝ᵥ (cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) (p * (R * R) * p) *ᵥ v) ≤
      (p *ᵥ v) ⬝ᵥ ((R * R * R) *ᵥ (p *ᵥ v)) := by
  have hRT : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hR.1
  have hmT : ∀ {S : Matrix ι ι ℝ}, Sᵀ = S → ∀ a b : ι → ℝ, a ⬝ᵥ (S *ᵥ b) = (S *ᵥ a) ⬝ᵥ b := by
    intro S hS a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hS]
  have hpsd : ∀ {S : Matrix ι ι ℝ}, Sᵀ = S → (∀ a : ι → ℝ, 0 ≤ a ⬝ᵥ (S *ᵥ a)) → S.PosSemidef := by
    intro S hS h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => by simpa using h u
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hS
  have hd0 : ∀ a : ι → ℝ, 0 ≤ a ⬝ᵥ a := fun a => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hp0 : ∀ a : ι → ℝ, a ⬝ᵥ (p *ᵥ a) = (p *ᵥ a) ⬝ᵥ (p *ᵥ a) := fun a => by
    rw [← hmT hp, mulVec_mulVec, hpp]
  set M := R * p * R with hM
  have hMT : Mᵀ = M := by simp only [hM, transpose_mul, hRT, hp, Matrix.mul_assoc]
  have hMq : ∀ a : ι → ℝ, a ⬝ᵥ (M *ᵥ a) = (R *ᵥ a) ⬝ᵥ (p *ᵥ (R *ᵥ a)) := fun a => by
    rw [← hmT hRT, mulVec_mulVec, mulVec_mulVec, hM, Matrix.mul_assoc]
  have hMp : M.PosSemidef := hpsd hMT fun a => by
    rw [hMq, hp0]
    exact hd0 _
  have hMe := hMp.1.posSemidef_iff_eigenvalues_nonneg.1 hMp
  set S := cfc Real.sqrt M with hS
  have hSp : S.PosSemidef := cc_cfc_psd hMp.1 fun i => Real.sqrt_nonneg _
  have hST : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hSp.1
  have hSS : S * S = M := by
    rw [hS, ← cfc_mul _ _ M (cc_cont M _) (cc_cont M _)]
    conv_rhs => rw [← cfc_id ℝ M hMp.1]
    refine cfc_congr fun t ht => ?_
    have h0 : 0 ≤ t := by
      rw [hMp.1.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hMe i
    exact Real.mul_self_sqrt h0
  have hSR : (R - S).PosSemidef := by
    refine cc_sqrt_mono hSp hR fun a => ?_
    rw [hSS, hMq, ← mulVec_mulVec, hmT hRT a]
    exact hp1 _
  set B := p * (R * R) * p with hB
  have hBT : Bᵀ = B := by simp only [hB, transpose_mul, hRT, hp, Matrix.mul_assoc]
  have hBp : B.PosSemidef := hpsd hBT fun a => by
    have e : a ⬝ᵥ (B *ᵥ a) = (R *ᵥ (p *ᵥ a)) ⬝ᵥ (R *ᵥ (p *ᵥ a)) := by
      rw [← hmT hRT, ← hmT hp, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hB]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hd0 _
  have hBe := hBp.1.posSemidef_iff_eigenvalues_nonneg.1 hBp
  set W := p * R * S * R * p with hW
  have hWT : Wᵀ = W := by simp only [hW, transpose_mul, hRT, hp, hST, Matrix.mul_assoc]
  have hWq : ∀ (T : Matrix ι ι ℝ) (a : ι → ℝ), a ⬝ᵥ ((p * R * T * R * p) *ᵥ a) =
      (R *ᵥ (p *ᵥ a)) ⬝ᵥ (T *ᵥ (R *ᵥ (p *ᵥ a))) := fun T a => by
    rw [← hmT hRT, ← hmT hp]
    simp only [← mulVec_mulVec]
  have hWp : W.PosSemidef := hpsd hWT fun a => by
    rw [hW, hWq]
    simpa using hSp.dotProduct_mulVec_nonneg (R *ᵥ (p *ᵥ a))
  have hWW : W * W = B * B * B := by
    have e1 : W * W = p * R * (S * (R * p * R) * S) * R * p := by
      calc W * W = p * R * S * R * (p * p) * R * S * R * p := by
            simp only [hW, Matrix.mul_assoc]
        _ = _ := by rw [hpp]; simp only [Matrix.mul_assoc]
    have e2 : S * (R * p * R) * S = M * M := by
      rw [← hM, ← hSS]
      simp only [Matrix.mul_assoc]
    have e3 : B * B * B = p * R * (R * (p * p) * R * R * (p * p) * R) * R * p := by
      simp only [hB, Matrix.mul_assoc]
    rw [e1, e2, e3, hpp, hM]
    simp only [Matrix.mul_assoc]
  -- the power is the positive root of the cube
  have hWB : cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) B = W := by
    have hWe := hWp.1.posSemidef_iff_eigenvalues_nonneg.1 hWp
    have h1 : W = cfc Real.sqrt (W ^ 2) := by
      refine Eq.trans ?_ (cfc_comp_pow Real.sqrt 2 W
        ((Matrix.finite_real_spectrum.image _).continuousOn _) hWp.1)
      conv_lhs => rw [← cfc_id ℝ W hWp.1]
      refine cfc_congr fun t ht => ?_
      have h0 : 0 ≤ t := by
        rw [hWp.1.spectrum_real_eq_range_eigenvalues] at ht
        obtain ⟨i, rfl⟩ := ht
        exact hWe i
      exact (Real.sqrt_sq h0).symm
    rw [h1, sq, hWW, show B * B * B = B ^ 3 by rw [pow_succ, pow_two]]
    refine Eq.trans ?_ (cfc_comp_pow Real.sqrt 3 B
      ((Matrix.finite_real_spectrum.image _).continuousOn _) hBp.1)
    refine cfc_congr fun t ht => ?_
    have h0 : 0 ≤ t := by
      rw [hBp.1.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hBe i
    change t ^ (3 / 2 : ℝ) = Real.sqrt (t ^ 3)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  rw [hWB, hW, hWq]
  have h2 : 0 ≤ (R *ᵥ (p *ᵥ v)) ⬝ᵥ ((R - S) *ᵥ (R *ᵥ (p *ᵥ v))) := by
    simpa using hSR.dotProduct_mulVec_nonneg (R *ᵥ (p *ᵥ v))
  rw [sub_mulVec, dotProduct_sub] at h2
  have h3 : (p *ᵥ v) ⬝ᵥ ((R * R * R) *ᵥ (p *ᵥ v)) =
      (R *ᵥ (p *ᵥ v)) ⬝ᵥ (R *ᵥ (R *ᵥ (p *ᵥ v))) := by
    rw [← hmT hRT]
    simp only [← mulVec_mulVec]
  rw [h3]
  linarith

end Met

/-- `C⁻¹ = R⁻¹G⁻¹R⁻¹`: at `1/2 ≤ y` an inverse bound `‖G⁻¹‖ ≤ t` gives `‖C⁻¹‖ ≤ 2t/β`. -/
private theorem cc_inv {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 1 / 2 ≤ d.y x)
    (hdet : IsUnit d.G.det) {t : ℝ} (h : OpNormLe d.G⁻¹ t) :
    IsUnit d.C.det ∧ OpNormLe d.C⁻¹ (2 * t / d.β) := by
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [hy x]
  obtain ⟨r, hr⟩ : ∃ r : Site l → ℝ, ∀ x, r x = Real.sqrt (d.y x) := ⟨_, fun _ => rfl⟩
  have hr0 : ∀ x, 0 < r x := fun x => by rw [hr]; exact Real.sqrt_pos.2 (hy0 x)
  have hr2 : ∀ x, r x ^ 2 = d.y x := fun x => by rw [hr, Real.sq_sqrt (hy0 x).le]
  have hC : d.C = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * d.G *
      diagonal (fun a => ((r a : ℝ) : ℂ)) := by
    ext a b
    simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply, hr]
    push_cast
    ring
  have hu1 : ∀ x, ((d.β * r x : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (mul_pos hβ (hr0 x)).ne'
  have hu2 : ∀ x, ((r x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hr0 x).ne'
  have hCdet : IsUnit d.C.det := by
    rw [hC, det_mul, det_mul, det_diagonal, det_diagonal]
    exact ((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu1 a)).mul hdet).mul
      (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu2 a))
  have hCi : d.C⁻¹ = diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) * d.G⁻¹ *
      diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have e1 : diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu2 x))
    have e2 : diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) *
        diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu1 x))
    rw [hC]
    calc _ = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * (d.G *
          (diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹)) * d.G⁻¹) *
          diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_one, mul_nonsing_inv _ hdet, Matrix.mul_one, e2]
  refine ⟨hCdet, fun v => ?_⟩
  have hinv : ∀ x, (r x ^ 2)⁻¹ ≤ 2 := fun x => by
    rw [hr2]
    exact inv_le_of_inv_le₀ two_pos (by linarith [hy x])
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℂ, w = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) *ᵥ v :=
    ⟨_, rfl⟩
  have h1 : ∑ x, ‖w x‖ ^ 2 ≤ 2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hw, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (mul_pos hβ (hr0 x)).le]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [inv_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hinv x) (by positivity)
  have h2 : ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ x, ‖(d.G⁻¹ *ᵥ w) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hCi, ← mulVec_mulVec, ← hw, ← mulVec_mulVec, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (hr0 x).le, inv_pow]
    exact mul_le_mul_of_nonneg_right (hinv x) (sq_nonneg _)
  calc ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * (t ^ 2 * (2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left ((h w).trans
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) two_pos.le)
    _ = (2 * t / d.β) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

/-- For `C⁻¹ = L − i` with `L` symmetric, the diagonal of `N_ω` is that of `ω(L² + ω²)⁻¹`. -/
private theorem cc_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) (x : Site l) :
    (passiveN d.C w x x).re = passive w (realL d) x x := by
  set L := realL d with hLdef
  have hsa : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; exact hL
  set N := passive w L with hN
  have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ L) := fun f =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn f
  have hNL : N * L = L * N := by
    have h := (cfc_commute_cfc (fun t : ℝ => w / (t ^ 2 + w ^ 2)) id L).eq
    rwa [cfc_id ℝ L hsa] at h
  have hNw : N * (L * L + (w ^ 2) • 1) = w • (1 : Matrix (Site l) (Site l) ℝ) := by
    have e1 : L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ) =
        cfc (fun t : ℝ => t ^ 2 + w ^ 2) L := by
      rw [cfc_add_const (w ^ 2) (fun t : ℝ => t ^ 2) L (hfin _) hsa, cfc_pow_id L 2 hsa,
        Algebra.algebraMap_eq_smul_one, pow_two L]
    have e2 : w • (1 : Matrix (Site l) (Site l) ℝ) = cfc (fun _ : ℝ => w) L := by
      rw [cfc_const w L hsa, Algebra.algebraMap_eq_smul_one]
    rw [e1, e2, hN, passive, ← cfc_mul _ _ L (hfin _) (hfin _)]
    refine cfc_congr fun t _ => ?_
    have : t ^ 2 + w ^ 2 ≠ 0 := by positivity
    field_simp
  set Lc : Matrix (Site l) (Site l) ℂ := L.map Complex.ofReal with hLc
  set Nc : Matrix (Site l) (Site l) ℂ := N.map Complex.ofReal with hNc
  have hmm : ∀ A B : Matrix (Site l) (Site l) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hcomm : Nc * Lc = Lc * Nc := by rw [hNc, hLc, ← hmm, ← hmm, hNL]
  have hNc2 : Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) = (w : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have h := congrArg (fun M : Matrix (Site l) (Site l) ℝ => M.map Complex.ofReal) hNw
    simp only [hmm] at h
    have e1 : (L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal =
        Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [hLc, ← hmm]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have e2 : (w • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal = (w : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rwa [e1, e2] at h
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hR : passiveC d.C w = (w : ℂ)⁻¹ • ((Lc + (Complex.I * w) • 1) * Nc) := by
    unfold passiveC
    rw [hroot]
    refine Matrix.inv_eq_right_inv ?_
    have e : Lc - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) -
        (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 = Lc - (Complex.I * w) • 1 := by
      rw [sub_sub, ← add_smul]; congr 2; push_cast; ring
    rw [e, Matrix.mul_smul, ← Matrix.mul_assoc]
    have e2 : (Lc - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) *
        (Lc + (Complex.I * w) • 1) = Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      have : Complex.I * (w : ℂ) * (Complex.I * w) = -(w : ℂ) ^ 2 := by
        linear_combination (w : ℂ) ^ 2 * hI
      rw [this, neg_smul]; abel
    have e3 : (Lc * Lc + ((w : ℂ) ^ 2) • 1) * Nc = Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← hcomm,
        Matrix.mul_assoc]
      simp
    rw [e2, e3, hNc2, smul_smul, inv_mul_cancel₀ hwc, one_smul]
  have hLh : Lcᴴ = Lc := by
    ext i j
    have h := congrFun (congrFun hL i) j
    simp only [transpose_apply] at h
    simp [hLc, h]
  have hNs : N.IsSymm := by
    have h : IsSelfAdjoint N := cfc_predicate _ _
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hNh : Ncᴴ = Nc := by
    ext i j
    have h := congrFun (congrFun hNs i) j
    simp only [transpose_apply] at h
    simp [hNc, h]
  have hfin' : passiveN d.C w = Nc := by
    unfold passiveN
    rw [hR, conjTranspose_smul, conjTranspose_mul, conjTranspose_add, conjTranspose_smul,
      conjTranspose_one, hLh, hNh]
    have e1 : star ((w : ℂ)⁻¹) = (w : ℂ)⁻¹ := by simp
    have e2 : star (Complex.I * (w : ℂ)) = -(Complex.I * w) := by simp
    rw [e1, e2, ← smul_sub, Matrix.add_mul, Matrix.mul_add, hcomm]
    have e3 : Lc * Nc + ((Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) * Nc -
        (Lc * Nc + Nc * ((-(Complex.I * w)) • (1 : Matrix (Site l) (Site l) ℂ))) =
        (2 * (Complex.I * w)) • Nc := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, neg_smul, two_mul,
        add_smul]
      abel
    rw [e3, smul_smul, smul_smul]
    have : (2 * Complex.I)⁻¹ * (w : ℂ)⁻¹ * (2 * (Complex.I * w)) = 1 := by
      have := Complex.I_ne_zero
      field_simp
    rw [this, one_smul]
  rw [hfin']
  simp [hNc]

/-- `2^{2.47}/(1 − 2^{−.47}) ≤ 20`, the constant of (15.7) [co:diag] at `p = 1.47`. -/
private theorem cc_num : (2 : ℝ) ^ ((1.47 : ℝ) + 1) / (1 - 2 ^ (1 - (1.47 : ℝ))) ≤ 20 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ (0.47 : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.rpow_pos_of_pos two_pos _
  have h100 : a ^ 100 = 2 ^ 47 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]
    norm_num
  have h1 : 1.385 ≤ a := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) ha0.le (by norm_num : 100 ≠ 0)
    rw [h100] at this
    norm_num at this
  have h2 : a ≤ 1.386 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) (by norm_num : 100 ≠ 0)
    rw [h100] at this
    norm_num at this
  have e1 : (2 : ℝ) ^ ((1.47 : ℝ) + 1) = 4 * a := by
    rw [ha, show (1.47 : ℝ) + 1 = 2 + 0.47 by norm_num, Real.rpow_add two_pos]
    norm_num
  have e2 : (2 : ℝ) ^ (1 - (1.47 : ℝ)) = a⁻¹ := by
    rw [ha, ← Real.rpow_neg two_pos.le]
    norm_num
  rw [e1, e2]
  have h3 : 1 - a⁻¹ = (a - 1) / a := by field_simp
  rw [h3, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- **The metric lines at an incoming state**: at a positive solution with `1/2 ≤ y ≤ 2`, `β ≤ 1`,
`‖G⁻¹‖ ≤ t`, `1 + 2t ≤ K` and the passive diagonals at `C_P`, the metrics of every partition into
cells satisfy `MetOK` at `20C_P`. -/
private theorem cc_met {κ : Type} (d : RespData l) (cell : Site l → κ) (hd : RootState d)
    (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) (hβ1 : d.β ≤ 1) {t CP : ℝ} (ht : 0 ≤ t)
    (hdet : IsUnit d.G.det) (hG : OpNormLe d.G⁻¹ t) (hm : 1 + 2 * t ≤ d.m) (hCP : 0 ≤ CP)
    (hpass : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re ≤ CP * (d.m * d.mass x)) :
    MetOK (20 * CP) d cell := by
  classical
  obtain ⟨hLs, hroot⟩ := conjPassiveCol_lap d hd
  rw [Complex.ofReal_one, mul_one] at hroot
  have hβ := hd.1
  have hm0 := hd.2.1
  obtain ⟨-, hCi⟩ := cc_inv hβ (fun x => (hy x).1) hdet hG
  set L := realL d with hL
  have hLH : L.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hLs
  set Λ := 2 * t / d.β with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  -- the eigenvalues of `L`
  have hLv : ∀ v : Site l → ℝ, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ Λ ^ 2 * (v ⬝ᵥ v) := by
    intro v
    have h1 := hCi fun x => (v x : ℂ)
    have e1 : ∀ x, (d.C⁻¹ *ᵥ fun x => (v x : ℂ)) x = ((L *ᵥ v) x : ℂ) - Complex.I * v x := by
      intro x
      rw [hroot, sub_mulVec, Pi.sub_apply, smul_mulVec, one_mulVec]
      simp [mulVec, dotProduct]
    have h2 : (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ ∑ x, ‖(d.C⁻¹ *ᵥ fun x => (v x : ℂ)) x‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [e1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      nlinarith [sq_nonneg (v x)]
    refine h2.trans (h1.trans (le_of_eq ?_))
    simp only [dotProduct, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  have hLe : ∀ i, hLH.eigenvalues i ^ 2 ≤ Λ ^ 2 := by
    intro i
    set v : Site l → ℝ := ⇑(hLH.eigenvectorBasis i) with hv
    have hvv : v ⬝ᵥ v = 1 := by
      rw [← cc_sum_sq_eigenvectorBasis hLH i]
      simp only [dotProduct, sq, hv]
    have he : L *ᵥ v = hLH.eigenvalues i • v := hLH.mulVec_eigenvectorBasis i
    have h1 := hLv v
    rw [he, smul_dotProduct, dotProduct_smul, hvv] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rwa [sq]
  -- the root of `|C|^{.98}`
  set R := cfc (fun s : ℝ => (1 + s ^ 2) ^ (-(0.245 : ℝ))) L with hR
  have hb : ∀ s : ℝ, 0 < 1 + s ^ 2 := fun s => by positivity
  have hRp : R.PosSemidef := cc_cfc_psd hLH fun i => Real.rpow_nonneg (hb _).le _
  have hRR : R * R = dpow 0.98 L := by
    rw [hR, ← cfc_mul _ _ L (cc_cont L _) (cc_cont L _), dpow]
    refine cfc_congr fun s _ => ?_
    rw [← Real.rpow_add (hb s)]
    norm_num
  have hRRR : R * R * R = dpow 1.47 L := by
    rw [hRR, hR, dpow, ← cfc_mul _ _ L (cc_cont L _) (cc_cont L _), dpow]
    refine cfc_congr fun s _ => ?_
    change (1 + s ^ 2) ^ (-(0.98 : ℝ) / 2) * (1 + s ^ 2) ^ (-(0.245 : ℝ)) = _
    rw [← Real.rpow_add (hb s)]
    norm_num
  have hAform : ∀ v : Site l → ℝ, v ⬝ᵥ (dpow 0.98 L *ᵥ v) ≤ v ⬝ᵥ v := by
    intro v
    rw [dpow, cc_cfc_quadForm hLH]
    refine (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (hLH.eigenvalues i)])
        (by norm_num))).trans ?_
    rw [cc_sum_sq_eigen_coords hLH v]
    simp only [dotProduct, sq, le_refl]
  have hAlow : ∀ v : Site l → ℝ, (1 + Λ)⁻¹ * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (dpow 0.98 L *ᵥ v) := by
    refine fun v => cc_le_cfc_quadForm hLH (fun i => ?_) v
    have h1 : 1 + hLH.eigenvalues i ^ 2 ≤ (1 + Λ) ^ 2 := by nlinarith [hLe i]
    calc (1 + Λ)⁻¹ = ((1 + Λ) ^ 2) ^ (-(1 / 2) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
          norm_num
      _ ≤ (1 + hLH.eigenvalues i ^ 2) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (hb _) h1 (by norm_num)
      _ ≤ (1 + hLH.eigenvalues i ^ 2) ^ (-(0.98 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (hLH.eigenvalues i)])
            (by norm_num)
  refine ⟨hβ, hy, fun i => ?_⟩
  -- the block of the cell
  set p : Matrix (Site l) (Site l) ℝ := diagonal fun x => if cell x = i then 1 else 0 with hp
  have hpT : pᵀ = p := diagonal_transpose _
  have hpp : p * p = p := by
    rw [hp, diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  have hp1 : ∀ v : Site l → ℝ, v ⬝ᵥ (p *ᵥ v) ≤ v ⬝ᵥ v := fun v => by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hp, mulVec_diagonal]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, mul_zero]
      exact mul_self_nonneg _
  have hB : cellBlock cell i (dpow 0.98 L) = p * (R * R) * p := by
    rw [hRR]
    ext x z
    rw [hp, mul_diagonal, diagonal_mul]
    simp only [cellBlock, of_apply]
    by_cases h1 : cell x = i <;> by_cases h2 : cell z = i <;> simp [h1, h2]
  set B := cellBlock cell i (dpow 0.98 L) with hBdef
  have hBform : ∀ v : Site l → ℝ, v ⬝ᵥ (B *ᵥ v) = (p *ᵥ v) ⬝ᵥ (dpow 0.98 L *ᵥ (p *ᵥ v)) := by
    intro v
    rw [hB, hRR, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose, hpT]
  have hRT : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hRp.1
  have hBH : B.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hB]
    simp only [transpose_mul, hRT, hpT, Matrix.mul_assoc]
  have hB0 : ∀ k, 0 ≤ hBH.eigenvalues k := cc_le_eigenvalues hBH fun u => by
    rw [zero_mul, hBform]
    exact (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)).trans (hAlow _)
  have hB1 : ∀ k, hBH.eigenvalues k ≤ 1 := by
    intro k
    set v : Site l → ℝ := ⇑(hBH.eigenvectorBasis k) with hv
    have hvv : v ⬝ᵥ v = 1 := by
      rw [← cc_sum_sq_eigenvectorBasis hBH k]
      simp only [dotProduct, sq, hv]
    have he : B *ᵥ v = hBH.eigenvalues k • v := hBH.mulVec_eigenvectorBasis k
    have h1 : v ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ v := by
      rw [hBform]
      refine (hAform _).trans (le_trans (le_of_eq ?_) (hp1 v))
      rw [dotProduct_mulVec, ← mulVec_transpose, hpT, mulVec_mulVec, hpp, dotProduct_comm]
    rw [he, dotProduct_smul, hvv] at h1
    simpa using h1
  have hZ : cellZ d cell i = cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B := rfl
  rw [hZ]
  refine ⟨?_, ?_, fun v hv => ?_, fun x => ?_⟩
  · have h : IsSelfAdjoint (cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B) := cfc_predicate _ B
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · have e : 1 - cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B =
        cfc (fun s : ℝ => 1 - s ^ (3 / 4 : ℝ)) B := by
      rw [cfc_sub _ _ B (cc_cont B _) (cc_cont B _)]
      congr 1
      exact (cfc_const_one ℝ B hBH).symm
    rw [e]
    exact cc_cfc_psd hBH fun k => sub_nonneg.2 (Real.rpow_le_one (hB0 k) (hB1 k) (by norm_num))
  · have hpv : p *ᵥ v = v := by
      funext x
      rw [hp, mulVec_diagonal]
      split_ifs with h
      · rw [one_mul]
      · rw [zero_mul, hv x h]
    have h1 := hAlow v
    have h2 : v ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ (cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B *ᵥ v) := by
      have e : B = cfc (fun s : ℝ => s) B := (cfc_id' ℝ B hBH).symm
      conv_lhs => rw [e]
      rw [cc_cfc_quadForm hBH, cc_cfc_quadForm hBH]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases (hB0 k).eq_or_lt with h0 | h0
      · rw [← h0]
        exact Real.rpow_nonneg le_rfl _
      · conv_lhs => rw [← Real.rpow_one (hBH.eigenvalues k)]
        exact Real.rpow_le_rpow_of_exponent_ge h0 (hB1 k) (by norm_num)
    rw [hBform, hpv] at h2
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _))
      (h1.trans h2)
    rw [inv_eq_one_div, div_le_div_iff₀ hm0 (by positivity), one_mul, hΛ]
    have : d.β * (1 + 2 * t / d.β) = d.β + 2 * t := by field_simp
    rw [this]
    linarith
  · have hZZ : cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B * cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B =
        cfc (fun s : ℝ => s ^ (3 / 2 : ℝ)) (p * (R * R) * p) := by
      rw [← hB, ← cfc_mul _ _ B (cc_cont B _) (cc_cont B _)]
      refine cfc_congr fun s hs => ?_
      rw [hBH.spectrum_real_eq_range_eigenvalues] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [← Real.rpow_add_of_nonneg (hB0 k) (by norm_num) (by norm_num)]
      norm_num
    have hdiag : ∀ M : Matrix (Site l) (Site l) ℝ,
        (Pi.single x 1 : Site l → ℝ) ⬝ᵥ (M *ᵥ Pi.single x 1) = M x x := fun M => by simp
    have h1 := cc_compress hRp hpT hpp hp1 (Pi.single x 1)
    rw [hdiag, ← hZZ, hRRR] at h1
    have hw : ∀ z, d.m * d.mass z = d.β * d.y z ^ 2 := fun z => by
      simp only [RespData.mass, RespData.h]
      field_simp
    have h2 : dpow 1.47 L x x ≤ 20 * CP * (d.β * d.y x ^ 2) := by
      have h3 := diag_le (p := 1.47) (by norm_num) (by norm_num) hLs
        (w := fun z => d.β * d.y z ^ 2) (Cp := CP) (fun k z => by
          have h4 := hpass (2 ^ k) (one_le_pow₀ (by norm_num)) z
          rwa [cc_passive d hroot hLs (by positivity) z, hw] at h4) x
      refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc_num hCP) ?_)
      positivity
    have h5 : (p *ᵥ Pi.single x 1) ⬝ᵥ (dpow 1.47 L *ᵥ (p *ᵥ Pi.single x 1)) ≤
        20 * CP * (d.β * d.y x ^ 2) := by
      by_cases hx : cell x = i
      · have e : p *ᵥ Pi.single x 1 = Pi.single x 1 := by
          rw [hp]
          funext z
          rw [mulVec_diagonal]
          by_cases hz : z = x
          · subst hz
            simp [hx]
          · simp [hz]
        rw [e, hdiag]
        exact h2
      · have e : p *ᵥ Pi.single x 1 = 0 := by
          rw [hp]
          funext z
          rw [mulVec_diagonal]
          by_cases hz : z = x
          · subst hz
            simp [hx]
          · simp [hz]
        rw [e]
        simp only [zero_dotProduct]
        positivity
    refine h1.trans (h5.trans (le_of_eq ?_))
    field_simp

/-! ### The range and the rows of the terminal matrix -/

/-- A torus ball of radius `T` has at most `(2T + 1)²` sites. -/
private theorem cc_card_ball (x : Site l) (T : ℕ) :
    (Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card ≤ (2 * T + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ T →
      ∃ n ∈ Finset.Icc (-(T : ℤ)) T, a + (n : ZMod l) = b := by
    intro a b h
    unfold cyclicDist at h
    rcases min_le_iff.1 h with h | h
    · refine ⟨-((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun z : Site l => torusDist x z ≤ T) ⊆
      (Finset.Icc (-(T : ℤ)) T ×ˢ Finset.Icc (-(T : ℤ)) T).image
        (fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l))) := by
    intro z hz
    have hz' : torusDist x z ≤ T := (Finset.mem_filter.1 hz).2
    unfold torusDist at hz'
    obtain ⟨a, ha, ha'⟩ := h1 x.1 z.1 (le_of_max_le_left hz')
    obtain ⟨b, hb, hb'⟩ := h1 x.2 z.2 (le_of_max_le_right hz')
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, Prod.ext ha' hb'⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq,
    show ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 by omega]

/-- The hopping has range one. -/
private theorem cc_hopping_range {x z : Site l} (h : hopping l x z ≠ 0) :
    torusDist x z ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h0 : ∀ a : ZMod l, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
  have hp : ∀ a : ZMod l, cyclicDist a (a + 1) ≤ 1 := fun a => by
    refine (min_le_right _ _).trans ?_
    rwa [add_sub_cancel_left]
  have hm : ∀ a : ZMod l, cyclicDist a (a - 1) ≤ 1 := fun a => by
    refine (min_le_left _ _).trans ?_
    rwa [sub_sub_cancel]
  have hz : z = x + (1, 0) ∨ z = x - (1, 0) ∨ z = x + (0, 1) ∨ z = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  unfold torusDist
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] <;>
    exact max_le (by first | exact h0 _ | exact hp _ | exact hm _)
      (by first | exact h0 _ | exact hp _ | exact hm _)

/-- Each row of the hopping has absolute sum at most four. -/
private theorem cc_hopping_row (x : Site l) : ∑ z, ‖hopping l x z‖ ≤ 4 := by
  have hite : ∀ (P : Prop) [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 :=
    fun P _ => by split_ifs <;> simp
  calc ∑ z, ‖hopping l x z‖ ≤ ∑ z : Site l,
        ((if z = x + (1, 0) then (1 : ℝ) else 0) + (if z = x - (1, 0) then 1 else 0) +
          (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then 1 else 0)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        simp only [hopping, of_apply]
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans ?_) ?_)) ?_ <;> simp only [hite] <;> rfl
    _ = 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num

/-- The entries of the hopping are real. -/
private theorem cc_hopping_im (x z : Site l) : (hopping l x z).im = 0 := by
  simp only [hopping, of_apply, Complex.add_im]
  split_ifs <;> simp

/-- A real matrix of operator norm at most one has entries of modulus at most one. -/
private theorem cc_entry_le {M : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (h : OpNormLe (M.map Complex.ofReal) t) (ht : 0 ≤ t) (ht1 : t ≤ 1) (x z : Site l) :
    |M x z| ≤ 1 := by
  have h1 := h (Pi.single z 1)
  have e : ∑ a, ‖(Pi.single z (1 : ℂ) : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e, mul_one, mulVec_single_one] at h1
  have h2 : ‖(M x z : ℂ)‖ ^ 2 ≤ t ^ 2 :=
    (Finset.single_le_sum (f := fun a => ‖(M.map Complex.ofReal).col z a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h1
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) ht two_ne_zero).1 h2 |>.trans ht1

/-- One installed correction (15.1) [co:metric] at a state with small width: its entries have
modulus at most one by the norm bound (15.2) [co:rank], and it vanishes beyond the cell
diameter. -/
private theorem cc_correction {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω)
    (d : RespData l) (𝔟 C Cc : ℝ) (h𝔟 : 1 ≤ 𝔟) (hC : 1 ≤ C) (hβ : 0 < d.β) (hβ1 : d.β ≤ 1)
    (hL : (realL d).IsSymm) (hA : c.AllowedAt' (𝔟 ^ (-bcExp)) j ω d)
    (hG : CellGeom d (c.cell j) Cc) (hy : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C)
    (hGinv : OpNormLe d.G⁻¹ (𝔟 ^ dExp))
    (hsmall : 1.3 * C ^ (1.735 : ℝ) * d.β ^ (0.265 : ℝ) ≤ 1) :
    (∀ x z, |stageCorrE' c j ω x z| ≤ 1) ∧
      ∀ x z, stageCorrE' c j ω x z ≠ 0 → (torusDist x z : ℝ) ≤ Cc / Real.sqrt d.h := by
  let c' : StageCorr' l Unit κ := ⟨fun _ => c.cell j, fun _ _ => c.V j ω, fun _ _ => c.Φ j ω⟩
  have hn := stageCorrE'_normLe c' (fun _ _ => d) 𝔟 C 0 h𝔟 hC (fun _ _ _ => ⟨hβ, hβ1⟩)
    (fun _ _ _ => hL) (fun _ _ _ => hA) 0 () le_rfl hy hGinv
  have hr := stageCorrE'_range c' (fun _ _ => d) Cc 0 (fun _ _ _ => hG) 0 () le_rfl
  refine ⟨fun x z => cc_entry_le (M := stageCorrE' c j ω) hn ?_ ?_ x z, hr⟩
  · have h𝔟0 : 0 < 𝔟 := by linarith
    have hC0 : 0 < C := by linarith
    positivity
  · have h𝔟0 : 0 < 𝔟 := by linarith
    have hC0 : 0 < C := by linarith
    have h1 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
      rw [← Real.rpow_add h𝔟0]
      exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num [dExp, bcExp])
    calc 1.3 * C ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) * d.β ^ (0.265 : ℝ)
        = (1.3 * C ^ (1.735 : ℝ) * d.β ^ (0.265 : ℝ)) *
            (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hsmall h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- The entries of `H^{sc}`: `Y` times the hopping, the corrections, and `Y (X − E)` on the
diagonal. -/
private theorem cc_apply {Ω κc : Type} (E Y : ℝ) (hY : Y ≠ 0) (c : StageCorr' l Ω κc)
    (ω : Ω) (j : ℕ) (X : Site l → ℝ) (x z : Site l) :
    scaledHam E Y c ω j X x z = (Y : ℂ) * hopping l x z +
      ((∑ j' ∈ Finset.range j, stageCorrE' c j' ω x z : ℝ) : ℂ) +
      (if x = z then ((Y * (X x - E) : ℝ) : ℂ) else 0) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY
  simp only [scaledHam, respHam', stageBase', stageBaseE, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, diagonal_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- The terminal matrix: it is real symmetric, its range is that of the corrections, and its rows
are bounded by the hopping, the potential and the number of sites of the ball of the range. -/
private theorem cc_installed {Ω κc : Type} (E Y : ℝ) (hY : 0 < Y) (c : StageCorr' l Ω κc) (ω : Ω)
    (j : ℕ) (X : Site l → ℝ) {R : ℝ} (hR : 1 ≤ R) (hE : |E| ≤ 1) (hX : ∀ x, |X x| ≤ 1)
    (h1 : ∀ i < j, ∀ x z, |stageCorrE' c i ω x z| ≤ 1)
    (h2 : ∀ i < j, ∀ x z, stageCorrE' c i ω x z ≠ 0 → (torusDist x z : ℝ) ≤ R) :
    RealSym (scaledHam E Y c ω j X) ∧ Host.RangeLe (scaledHam E Y c ω j X) R ∧
      Host.RowSumLe (scaledHam E Y c ω j X) (6 * Y + j * (2 * R + 1) ^ 2) := by
  have hsum0 : ∀ x z, R < (torusDist x z : ℝ) →
      ∑ j' ∈ Finset.range j, stageCorrE' c j' ω x z = 0 := fun x z hxz =>
    Finset.sum_eq_zero fun i hi => by
      by_contra h
      exact absurd (h2 i (Finset.mem_range.1 hi) x z h) (not_le.2 hxz)
  have hne : ∀ x z : Site l, R < (torusDist x z : ℝ) → x ≠ z := by
    rintro x z hxz rfl
    have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    rw [h0, Nat.cast_zero] at hxz
    linarith
  refine ⟨⟨?_, fun x z => ?_⟩, fun x z hxz => ?_, fun x => ?_⟩
  · ext x z
    have e1 : hopping l z x = hopping l x z :=
      congrFun (congrFun (hopping_transpose_eq (l := l)) x) z
    have e2 : ∀ i, stageCorrE' c i ω z x = stageCorrE' c i ω x z := fun i =>
      congrFun (congrFun (stageCorrE'_isSymm c i ω) x) z
    have e3 : star (hopping l x z) = hopping l x z :=
      Complex.conj_eq_iff_im.2 (cc_hopping_im x z)
    rw [conjTranspose_apply, cc_apply E Y hY.ne', cc_apply E Y hY.ne', star_add, star_add,
      star_mul', e1, e3]
    simp only [e2]
    congr 1
    · congr 1
      · rw [Complex.star_def, Complex.conj_ofReal]
      · rw [Complex.star_def, Complex.conj_ofReal]
    · by_cases h : x = z
      · subst h
        rw [ite_eq_left rfl, Complex.star_def, Complex.conj_ofReal]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  · rw [cc_apply E Y hY.ne']
    have := cc_hopping_im x z
    split_ifs <;> simp [this]
  · rw [cc_apply E Y hY.ne', hsum0 x z hxz, ite_eq_right (hne x z hxz)]
    have : hopping l x z = 0 := by
      by_contra h
      have h3 : (torusDist x z : ℝ) ≤ 1 := by exact_mod_cast cc_hopping_range h
      linarith
    rw [this]
    simp
  · set T := ⌊R⌋₊ with hT
    have hterm : ∀ z, ‖scaledHam E Y c ω j X x z‖ ≤ Y * ‖hopping l x z‖ +
        (if torusDist x z ≤ T then (j : ℝ) else 0) + (if x = z then 2 * Y else 0) := by
      intro z
      rw [cc_apply E Y hY.ne']
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
      · rw [Complex.norm_real, Real.norm_eq_abs]
        split_ifs with h
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ 1 fun i hi => h1 i (Finset.mem_range.1 hi) x z).trans
            (le_of_eq ?_)
          simp
        · rw [hsum0 x z ((Nat.floor_lt (by linarith)).1 (not_le.1 h)), abs_zero]
      · split_ifs with h
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hY]
          have := (abs_sub (X x) E).trans (add_le_add (hX x) hE)
          nlinarith
        · simp
    refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ x), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left (cc_hopping_row x) hY.le
    have h4 : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) ≤
        (2 * R + 1) ^ 2 := by
      have h5 : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) ≤
          (2 * (T : ℝ) + 1) ^ 2 := by exact_mod_cast cc_card_ball x T
      have h6 : (T : ℝ) ≤ R := Nat.floor_le (by linarith)
      exact h5.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith

/-! ### The sizes of the frame and the scaled state -/

/-- Powers of the logarithm against a power. -/
private theorem cc_log (C : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (2 + Real.log x) ^ n ≤ x ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).bound
    (c := (|C| * 2 ^ n + 1)⁻¹) (by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (0 : ℝ)]
    with x hx h2 h0
  have hl0 : 0 ≤ Real.log x := le_trans zero_le_two h2
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl0 n),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _), inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  refine le_trans ?_ hx
  have h3 : (2 + Real.log x) ^ n ≤ 2 ^ n * Real.log x ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h4 : C * (2 + Real.log x) ^ n ≤ |C| * (2 ^ n * Real.log x ^ n) :=
    mul_le_mul (le_abs_self C) h3 (pow_nonneg (by linarith) n) (abs_nonneg _)
  refine h4.trans ?_
  have h5 : 0 ≤ Real.log x ^ n := pow_nonneg hl0 n
  have e : Real.log x ^ n * (|C| * 2 ^ n + 1) =
      |C| * (2 ^ n * Real.log x ^ n) + Real.log x ^ n := by ring
  rw [e]
  linarith

/-- The conditions hold for all large `𝔪`. -/
private theorem cc_size {Ab : ℝ} (hAb : 0 < Ab) (δ : ℝ) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, Producer_Size Ab δ 𝔪 := by
  have hd0 : 0 < dExp := by norm_num [dExp]
  filter_upwards [Filter.eventually_ge_atTop (64 : ℝ), cc_log 8 1 one_pos,
    cc_log 1 2 (show (0 : ℝ) < 1 / 2 by norm_num), cc_log 1 3 one_pos,
    cc_log 30 1 (show (0 : ℝ) < 0.4 by norm_num), cc_log 180 1 (show (0 : ℝ) < 0.13 by norm_num),
    cc_log 12 1 (div_pos hd0 hAb), (tendsto_rpow_atTop hd0).eventually_ge_atTop 343,
    (tendsto_rpow_atTop (div_pos (div_pos hd0 (by norm_num : (0 : ℝ) < 10000)) hAb)
      ).eventually_ge_atTop (2 + δ⁻¹)] with 𝔪 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [pow_one, Real.rpow_one] at h2
  rw [one_mul] at h3 h4
  rw [Real.rpow_one] at h4
  rw [pow_one] at h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The sizes in powers of `𝔟` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem cc_size_b {Ab δ 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (h : Producer_Size Ab δ 𝔪) (h𝔟 : 0 < 𝔟)
    (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) :
    1 < 𝔟 ∧ 12 * (2 + Real.log 𝔪) ≤ 𝔟 ^ dExp ∧ 2 + δ⁻¹ ≤ 𝔟 ^ (dExp / 10000) := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h64]
  have h1 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := (Real.rpow_le_rpow_iff (Real.rpow_nonneg h𝔪0.le _) h𝔟.le hAb).1
    (by rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_cancel hAb.ne', Real.rpow_one])
  have h2 : ∀ x : ℝ, 0 ≤ x → 𝔪 ^ (x / Ab) ≤ 𝔟 ^ x := fun x hx => by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) h1 hx
    rwa [← Real.rpow_mul h𝔪0.le, one_div_mul_eq_div] at h2
  refine ⟨lt_of_lt_of_le (Real.one_lt_rpow (by linarith [h.h64]) (by positivity)) h1,
    h.hG.trans (h2 _ (by norm_num [dExp])), h.hq.trans (h2 _ (by norm_num [dExp]))⟩

omit [NeZero l] in
/-- The pencil in the rescaled units: `Y(H − E) − β diag(ν/Y) = Y(H − E − γe^{−s}diag ν)`. -/
private theorem cc_pencilY (H : Matrix (Site l) (Site l) ℂ) (E Y v : ℝ) (hY : Y ≠ 0)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))) 0 (Y ^ 2 * v)
      (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil H E v ν := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext a b
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, diagonal_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  split_ifs
  · field_simp
  · ring

/-- The state identity: the terminal state of Proposition 8 [wa:prop] is the response state of
Lemma 13 [as:entrance] with `K = 𝔪/Y`, `β = Y²·remVar(1/𝔪, s)`, the matrix `Y(H₀ + X − E)` and the
field `ν/Y`. -/
private theorem cc_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 Y s : ℝ) (h𝔪 : 𝔪 ≠ 0) (hY : Y ≠ 0)
    (X : Site l → ℝ) (ν : Site l → ℂ) :
    baseData H0 E (1 / 𝔪) Y (X, s) ν = Host.resp (𝔪 / Y) (Y ^ 2 * remVar (1 / 𝔪) s)
      ((Y : ℂ) • (respHam' H0 X - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)))
      (fun x => ν x / (Y : ℂ)) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have e1 : 1 / (1 / 𝔪 * Y) = 𝔪 / Y := by field_simp
  have e2 : ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ =
      ((Y : ℂ) • fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ := by
    set P := fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν with hP
    by_cases h : IsUnit P.det
    · have h1 := Matrix.inv_smul' P (Units.mk0 (Y : ℂ) hYc) h
      rw [show (Units.mk0 (Y : ℂ) hYc) • P = (Y : ℂ) • P from rfl] at h1
      rw [h1]
      ext a b
      simp [Units.smul_def]
    · have h' : ¬ IsUnit ((Y : ℂ) • P).det := by
        rw [Matrix.det_smul]
        intro h1
        exact h (isUnit_of_mul_isUnit_right h1)
      rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]
  unfold baseData Host.resp Host.green
  rw [cc_pencilY (respHam' H0 X) E Y (remVar (1 / 𝔪) s) hY ν, e1]
  simp only [e2]

/-- The positive root of a response state. -/
private theorem cc_root {K β : ℝ} {H : Matrix (Site l) (Site l) ℂ} {ν : Site l → ℂ}
    (h : RootState (Host.resp K β H ν)) : IsPositiveRoot H 0 β ν := by
  obtain ⟨-, -, H', E', -, hν, hG⟩ := h
  have hG' : (fieldPencil H 0 β ν)⁻¹ = (fieldPencil H' E' β ν)⁻¹ := hG
  refine ⟨?_, fun x => ?_, hν.2.2⟩
  · rw [← isUnit_nonsing_inv_det_iff, hG']
    exact isUnit_nonsing_inv_det _ hν.1
  · rw [hG']
    exact hν.2.1 x

/-- The last join before the node `k_N` is `N`. -/
private theorem cc_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) (N : ℕ) : lastJoin k (k N) = N := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk.le_apply, fun _ => le_rfl, fun j hj _ h => ?_⟩
  exact absurd (hk hj) (not_lt.2 h)

/-- At most `30 log 𝔪` stages of length at least `2` fit before the time `60 log 𝔪`. -/
private theorem cc_stages {n : ℕ} (g : GridNodes n) {L₀ s₀ Λ : ℝ} {N : ℕ} {k : ℕ → ℕ} (hL : 2 ≤ L₀)
    (h : IsStageDiv g L₀ s₀ (60 * Λ) N k) : (N : ℝ) ≤ 30 * Λ := by
  have h1 : ∑ i ∈ Finset.range N, (2 : ℝ) ≤
      ∑ i ∈ Finset.range N, (gridTime g (k (i + 1)) - gridTime g (k i)) :=
    Finset.sum_le_sum fun i hi => hL.trans (h.2.2.2.2 i (Finset.mem_range.1 hi)).1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i => gridTime g (k i)), h.2.2.2.1] at h1
  have h2 : 0 ≤ gridTime g (k 0) := by
    unfold gridTime
    rw [← g.time_zero]
    exact g.strictMono.monotone (Fin.zero_le _)
  linarith

/-- The free gap in the central window: a frame in the window is a frame of Proposition 8
[wa:prop] at the energy exponent `1.5·10⁻⁷` and the size exponent `B₀ + 1`. -/
private theorem cc_frame : ∃ cg Cg : ℝ, 0 < cg ∧ 0 < Cg ∧ ∀ B₀ : ℝ, 0 < B₀ → ∃ M₀ : ℝ,
    ∀ M : ℝ, M₀ ≤ M → ∀ (aρ L₀ Ag : ℝ) {n : ℕ} (F : Fr n) (l : ℕ) [NeZero l],
    F.At winC aρ B₀ L₀ Ag M l →
    StageFrame 1.5e-7 cg Cg 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1.5e-7 := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    norm_num
  obtain ⟨cg, Cg, 𝔪₀, hcg, hCg, hgap⟩ := freeGapRange_of a ha0
  refine ⟨cg, Cg, hcg, hCg, fun B₀ hB₀ => ?_⟩
  have ev : ∀ᶠ M : ℝ in Filter.atTop, 2 * 𝔪₀ ≤ M ∧ 4 ≤ M ∧ 3 ≤ (M / 2) ^ a ∧
      2 ^ (B₀ + 1) ≤ M / 2 := by
    have h1 : Filter.Tendsto (fun M : ℝ => M / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const two_pos
    exact (Filter.eventually_ge_atTop _).and <| (Filter.eventually_ge_atTop _).and <|
      (((tendsto_rpow_atTop ha0).comp h1).eventually_ge_atTop _).and <|
      h1.eventually_ge_atTop _
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ev
  refine ⟨B, fun M hM aρ L₀ Ag n F l _ hAt => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hB M hM
  obtain ⟨h𝔪M, hM2, h𝔟0, h𝔟2, h𝔪𝔟, -, hev, hl1, hl2, hwin, hfree, hmesh, hdiv⟩ := hAt
  have h𝔪2 : M / 2 ≤ F.𝔪 := by linarith
  have h𝔪1 : 1 ≤ F.𝔪 := by linarith
  have h𝔪0 : (0 : ℝ) < F.𝔪 := by linarith
  have hlb : Real.log F.𝔪 ≤ 10000 * Real.log F.𝔟 := by
    rw [← Real.log_rpow h𝔟0]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have h3 : 3 ≤ F.𝔪 ^ a := e3.trans (Real.rpow_le_rpow (by linarith) h𝔪2 ha0.le)
  have hEa : |F.E| ≤ F.𝔪 ^ (-a) := by
    have h1 : F.𝔟 ^ (-(0.003 : ℝ)) ≤ F.𝔪 ^ (-a) * F.𝔪 ^ (-a) := by
      rw [← Real.rpow_add h𝔪0, Real.rpow_def_of_pos h𝔟0, Real.rpow_def_of_pos h𝔪0, ha]
      refine Real.exp_le_exp.2 ?_
      norm_num
      linarith
    have h2 : F.𝔪 ^ (-a) * 3 ≤ 1 := by
      rw [Real.rpow_neg h𝔪0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h𝔪0 _), mul_one]
      exact h3
    have h4 : 0 ≤ F.𝔪 ^ (-a) := (Real.rpow_pos_of_pos h𝔪0 _).le
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have h6 : |F.E| ≤ 3 * F.𝔟 ^ (-(0.003 : ℝ)) := hwin
    nlinarith
  have hl32 : F.𝔪 ^ 32 ≤ (l : ℝ) := (pow_le_pow_left₀ h𝔪0.le h𝔪M 32).trans hl1
  have hl4 : F.𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num : 4 ≤ 32)).trans hl32
  refine ⟨h𝔟0, h𝔟2, h𝔪𝔟, hev, hl32, hl2.trans ?_, ha ▸ hEa, hfree,
    hgap F.𝔪 (by linarith) l hev hl4 F.E hEa, hmesh, hdiv⟩
  calc M ^ (B₀ + 1) ≤ (2 * F.𝔪) ^ (B₀ + 1) :=
        Real.rpow_le_rpow (by linarith) hM2 (by linarith)
    _ = 2 ^ (B₀ + 1) * F.𝔪 ^ (B₀ + 1) := Real.mul_rpow two_pos.le h𝔪0.le
    _ ≤ F.𝔪 * F.𝔪 ^ (B₀ + 1) :=
        mul_le_mul_of_nonneg_right (e4.trans h𝔪2) (Real.rpow_nonneg h𝔪0.le _)
    _ = F.𝔪 ^ (B₀ + 1 + 1) := by
        rw [Real.rpow_add_one h𝔪0.ne' (B₀ + 1), mul_comm]

/-- The field in the units of `Y_o`: a field near `m/Y`, divided by a factor near `1`, is near
every `w` near `m/Y`. -/
private theorem cc_field {ν a w : ℂ} {Δ ε r : ℝ} (hν : ‖ν - a‖ ≤ Δ) (hw : ‖w - a‖ ≤ ε)
    (ha : ‖a‖ ≤ 8) (hr : |r - 1| ≤ 7 * ε) (hr9 : 9 / 10 ≤ r) (hΔ : Δ ≤ 1 / 2) :
    ‖ν / (r : ℂ) - w‖ ≤ Δ + 80 * ε := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hw
  have hν9 : ‖ν‖ ≤ 9 := by
    have := norm_add_le (ν - a) a
    rw [sub_add_cancel] at this
    linarith
  have e : ν / (r : ℂ) - w = (ν - a) + (a - w) + ν * (((1 - r) / r : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  have h1 : ‖ν * (((1 - r) / r : ℝ) : ℂ)‖ ≤ 9 * (70 / 9 * ε) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sub_comm 1 r,
      abs_of_pos (by linarith : 0 < r)]
    refine mul_le_mul hν9 ?_ (by positivity) (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hν ((norm_sub_rev a w).trans_le hw))) h1).trans ?_)
  linarith

/-- The metric lines at the incoming states of a history, from the lines (14.2) [wa:ordinary] and
the bound of `G⁻¹`. -/
private theorem cc_metric {n : ℕ} {κ : Type} (F : Fr n) (h : Hist l n κ) {δ CP Δ : ℝ}
    (hS : Producer_Size 10000 δ F.𝔪) (h𝔟1 : 1 < F.𝔟) (h𝔟2 : F.𝔟 ≤ 2 * F.𝔪)
    (hY0 : 1 / 7 ≤ F.m.im) (hY1 : F.m.im ≤ 2 + Real.log F.𝔪) (hk : StrictMono F.k) (j : ℕ)
    (hΔ : Δ ≤ 1 / 2) (hCP : 0 ≤ CP)
    (hν : ∀ x, ‖(h.pre F j).ν x - F.m / (F.m.im : ℂ)‖ ≤ Δ) (hdet : IsUnit (h.pre F j).G.det)
    (hG : OpNormLe (h.pre F j).G⁻¹ (F.𝔟 ^ dExp))
    (hpass : ∀ w : ℝ, 1 ≤ w → ∀ x,
      (passiveN (h.pre F j).C w x x).re / ((h.pre F j).m * (h.pre F j).mass x) ≤ CP) :
    MetOK (20 * CP) (h.pre F j) (h.c.cell j) := by
  have h𝔪0 : 0 < F.𝔪 := by linarith [hS.h64]
  have hY : 0 < F.m.im := by linarith
  have hw : (F.m / (F.m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hy : ∀ x, 1 / 2 ≤ (h.pre F j).y x ∧ (h.pre F j).y x ≤ 3 / 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((hν x).trans hΔ)
    rw [Complex.sub_im, hw, abs_le] at h1
    change 1 / 2 ≤ ((h.pre F j).ν x).im ∧ ((h.pre F j).ν x).im ≤ 3 / 2
    constructor <;> linarith [h1.1, h1.2]
  have hroot : RootState (h.pre F j) := by
    rcases prop_asm_pre_state F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (fun j ω => stageCorrE'_isSymm h.lift j ω) hk h𝔪0 hY h𝔟1 (ptOf h.G) j with h1 | h1
    · exact h1.2.1
    · exfalso
      have h2 : (h.pre F j).y 0 = 0 := by
        change ((h.pre F j).ν 0).im = 0
        rw [show (h.pre F j).ν = 0 from h1.2]
        rfl
      have h3 := (hy 0).1
      rw [h2] at h3
      norm_num at h3
  have hs0 : 0 ≤ gridTime F.g (F.k j) := by
    unfold gridTime
    rw [← F.g.time_zero]
    exact F.g.strictMono.monotone (Fin.zero_le _)
  have hβ1 : (h.pre F j).β ≤ 1 := by
    change F.m.im ^ 2 * (1 / F.𝔪 * Real.exp (-gridTime F.g (F.k j))) ≤ 1
    have h1 : Real.exp (-gridTime F.g (F.k j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : F.m.im ^ 2 * (1 / F.𝔪) ≤ 1 := by
      rw [mul_one_div, div_le_one h𝔪0]
      refine (pow_le_pow_left₀ hY.le hY1 2).trans (hS.hY2.trans ?_)
      calc F.𝔪 ^ (1 / 2 : ℝ) ≤ F.𝔪 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hS.h64]) (by norm_num)
        _ = F.𝔪 := Real.rpow_one _
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) h1).trans h2
  have hm : 1 + 2 * F.𝔟 ^ dExp ≤ (h.pre F j).m := by
    have e : (h.pre F j).m = F.𝔪 / F.m.im := by
      change 1 / (1 / F.𝔪 * F.m.im) = _
      field_simp
    rw [e, le_div_iff₀ hY]
    have h1 : F.𝔟 ^ dExp ≤ 2 * F.𝔪 ^ dExp := by
      refine (Real.rpow_le_rpow (by linarith) h𝔟2 (by norm_num [dExp])).trans ?_
      rw [Real.mul_rpow two_pos.le h𝔪0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔪0.le _)
      calc (2 : ℝ) ^ dExp ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [dExp])
        _ = 2 := Real.rpow_one _
    have h2 : 1 ≤ F.𝔪 ^ dExp :=
      Real.one_le_rpow (by linarith [hS.h64]) (by norm_num [dExp])
    have h3 : F.𝔪 ^ dExp * F.𝔪 ^ (0.4 : ℝ) ≤ F.𝔪 := by
      rw [← Real.rpow_add h𝔪0]
      calc F.𝔪 ^ (dExp + 0.4) ≤ F.𝔪 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hS.h64]) (by norm_num [dExp])
        _ = F.𝔪 := Real.rpow_one _
    have h4 : 30 * F.m.im ≤ F.𝔪 ^ (0.4 : ℝ) := by linarith [hS.hZ]
    have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans h2)
    have h6 : (1 + 2 * F.𝔟 ^ dExp) * F.m.im ≤ (5 * F.𝔪 ^ dExp) * F.m.im :=
      mul_le_mul_of_nonneg_right (by linarith) hY.le
    have h7 : 0 ≤ F.𝔪 ^ dExp * F.m.im := mul_nonneg (zero_le_one.trans h2) hY.le
    nlinarith
  refine cc_met _ _ hroot (fun x => ⟨(hy x).1, (hy x).2.trans (by norm_num)⟩) hβ1
    (Real.rpow_nonneg (by linarith) _) hdet hG hm hCP fun w hw x => ?_
  have h1 : 0 < (h.pre F j).mass x := by
    have := (hy x).1
    have h2 : 0 < (h.pre F j).β / (h.pre F j).m := div_pos hroot.1 hroot.2.1
    have h3 : 0 < (h.pre F j).y x := by linarith
    simp only [RespData.mass, RespData.h]
    positivity
  exact (div_le_iff₀ (mul_pos hroot.2.1 h1)).1 (hpass w hw x)

set_option maxHeartbeats 1000000 in
-- one elaboration of the state identity, the sizes and the bounds of the terminal matrix
/-- **The terminal state of the central run is a primary output**, in the units of `Y_o`: from the
corrections of the joins, the lines (14.2) [wa:ordinary] at the last join, the moments `J_{m'}` and
the lines (14.4) [wa:terminal]. The form constants depend on the gap constants and on a bound of
`C_{60}` only. -/
private theorem cc_out (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) (J60 : ℝ) :
    ∃ am ap : ℝ, 0 < am ∧ am ≤ ap ∧
    ∀ (aρ B₀ L₀ Cc C ϑ δ : ℝ), 2 ≤ L₀ → 0 < C → 0 < ϑ → 0 < δ → ∃ M₀ : ℝ,
    ∀ M : ℝ, M₀ ≤ M → ∀ (Ag : ℝ) {n : ℕ} (F : Fr n) (l : ℕ) [NeZero l],
    F.At winC aρ B₀ L₀ Ag M l →
    StageFrame aE cg Cg 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k →
    ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
    ∀ (κ : Type) (h : Hist l n κ) (A B CP : ℝ) (Mo Mo' : ℕ) (Cm Cv : ℕ → ℝ),
    let Δ := C * F.m.im ^ (-(0.15 : ℝ)) + F.𝔟 ^ (-ϑ)
    let d₀ : RespData l := clData F.E (1 / F.𝔪) F.m.im (0, 0) (fun _ => F.m)
    Mo ≤ Mo' → 60 ≤ Mo' → Cm 60 ≤ J60 →
    (∀ j ≤ F.N, h.lift.AllowedAt' F.dl j (ptOf h.G) (h.pre F j) ∧
      CellGeom (h.pre F j) (h.c.cell j) Cc ∧
      (∀ x, ‖(h.pre F j).ν x - F.m / (F.m.im : ℂ)‖ ≤ Δ) ∧
      OpNormLe (h.pre F j).G⁻¹ (F.𝔟 ^ dExp)) →
    (∀ x, |gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G) x| ≤ (1 + F.N) * F.𝔪 ^ (-(0.4 : ℝ))) →
    Ordinary (h.dat F (F.k F.N)) d₀ (d₀.β / d₀.m) (gridTime F.g (F.k F.N)) F.m F.𝔟
      (Real.log F.𝔪) A B CP C Δ →
    (∀ b, b ≤ Mo' → (h.dat F (F.k F.N)).J b ≤ Cm b) →
    (∀ v, v ≤ Mo' → TerminalEnd (h.dat F (F.k F.N)) v (Cv v)) →
    PrimOut (M ^ 100) (F.Ko Yo) (F.bo Yo) w δ CP Mo (fun b => 2 * 2 ^ b * Cm b)
      (fun v => 16 * 2 ^ v * Cv v) am ap (refMat Yo F h.c () h.G) := by
  obtain ⟨Cgp, 𝔪P, hCgp, hLP⟩ := localPoinc_of_ref cg Cg 7 10000 hcg hCg (by norm_num)
    (by norm_num)
  obtain ⟨am, ap, ham, hap, hprim⟩ := centralPrim_out Cgp J60 hCgp
  refine ⟨am, ap, ham, hap, fun aρ B₀ L₀ Cc C ϑ δ hL₀ hC hϑ hδ => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min δ (1 / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min hδ (by norm_num)
  have hηδ : η ≤ δ := hη ▸ min_le_left _ _
  have hη2 : η ≤ 1 / 2 := hη ▸ min_le_right _ _
  obtain ⟨𝔪R, hR⟩ := centralFrame_root aE cg Cg haE 10000
  obtain ⟨𝔪D, hD⟩ := centralFrame_delta aE cg Cg haE ⟨1, 0, C, ϑ⟩ hϑ hC (η / 2) (half_pos hη0)
    10000
  obtain ⟨cY, Cν, -, -, hWin⟩ := winOK_central
  obtain ⟨M₁, -, hWin⟩ := hWin aρ B₀ L₀ Cc (by linarith)
  obtain ⟨𝔪Z, hZ⟩ := Filter.eventually_atTop.1 ((cc_size (by norm_num : (0 : ℝ) < 10000) δ).and
    ((Filter.eventually_ge_atTop (max 2000 (160 / η))).and (cc_log 1000 2 one_pos)))
  refine ⟨max (max (2 * 𝔪P) (2 * 𝔪R)) (max (max (2 * 𝔪D) M₁) (2 * 𝔪Z)), ?_⟩
  intro M hM Ag n F l _ hAt hfr Yo w hN κ h A B CP Mo Mo' Cm Cv Δ d₀ hMo hMo60 hC60 hinc hX hord
    hJ hTerm
  simp only [max_le_iff] at hM
  obtain ⟨⟨hmP, hmR⟩, ⟨hmD, hM₁⟩, hmZ⟩ := hM
  obtain ⟨-, hrows, -, hYM, -, -, hNM, hnear⟩ := hWin M hM₁ Ag F l hAt
  obtain ⟨-, hYo, -⟩ := hnear Yo w hN
  obtain ⟨h𝔪M, hM2, -⟩ := hAt
  obtain ⟨hS, h2000, hlog2⟩ := hZ F.𝔪 (by linarith)
  obtain ⟨hY0, hY1, hre⟩ := hR _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k (by linarith) hfr
  obtain ⟨-, hΔη⟩ := hD _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k (by linarith) hfr
  change Δ ≤ _ at hΔη
  rw [one_mul] at hY1
  obtain ⟨h𝔟0, h𝔟2, h𝔪𝔟, hev, hl32, -, hEa, hfree, hgapR, -, hdiv⟩ := hfr
  have h𝔪20 : (2000 : ℝ) ≤ F.𝔪 := (le_max_left _ _).trans h2000
  have h𝔪1 : (1 : ℝ) ≤ F.𝔪 := by linarith
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have hM1 : 1 ≤ M := h𝔪1.trans h𝔪M
  have hY : 0 < F.m.im := by linarith
  have hE1 : |F.E| ≤ 1 := hEa.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by linarith))
  obtain ⟨h𝔟1, -, h𝔟q⟩ := cc_size_b (by norm_num : (0 : ℝ) < 10000) hS h𝔟0 h𝔪𝔟
  have hk := hdiv.1
  have hN30 := cc_stages F.g hL₀ hdiv
  have hΔ4 : Δ ≤ 1 / 4 := by linarith
  have hX1 : ∀ x, |gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G) x| ≤ 1 := fun x => by
    refine (hX x).trans ?_
    rw [Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
    linarith [hS.hZ]
  have hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 := hdiv.2.2.2.1
  have hlog1 : 1 ≤ Real.log F.𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9]
  have hw1 : (F.m / (F.m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  -- the scale `Y_o`
  obtain ⟨hw, hYY, hwm⟩ := hN
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = F.𝔪 ^ (-(10 : ℝ)) := ⟨_, rfl⟩
  rw [← hε] at hYY hwm
  have hε1 : ε ≤ F.𝔪⁻¹ := by
    rw [hε, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  have hε2 : ε ≤ 1 / 2000 := hε1.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h𝔪20)
  have hεη : 80 * ε ≤ η / 2 := by
    have h1 : 160 / η ≤ F.𝔪 := (le_max_right _ _).trans h2000
    have h2 := inv_anti₀ (by positivity) h1
    rw [inv_div] at h2
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Yo / F.m.im := ⟨_, rfl⟩
  have hrY : r * F.m.im = Yo := by
    rw [hr]
    field_simp
  have hr0 : 0 < r := hr ▸ div_pos hYo hY
  have hr1 : |r - 1| ≤ 7 * ε := by
    have h1 : r - 1 = (Yo - F.m.im) / F.m.im := by
      rw [hr]
      field_simp
    rw [h1, abs_div, abs_of_pos hY, div_le_iff₀ hY]
    have : 0 ≤ ε := (abs_nonneg _).trans hYY
    nlinarith
  have hr2 := abs_le.1 hr1
  have hr9 : 9 / 10 ≤ r := by linarith [hr2.1]
  have hr11 : r ≤ 11 / 10 := by linarith [hr2.2]
  -- the state identity
  set Hp := Anderson2D.Regrade.scaledHam F.E F.m.im h.lift (ptOf h.G) (F.N + 1)
    (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G)) with hHp
  set β := F.m.im ^ 2 * remVar (1 / F.𝔪) (60 * Real.log F.𝔪) with hβ
  have hk0N : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
  obtain ⟨ν, hdeq⟩ : ∃ ν : Site l → ℂ, h.dat F (F.k F.N) =
      Host.resp (F.𝔪 / F.m.im) β Hp (fun x => ν x / (F.m.im : ℂ)) := by
    refine ⟨(stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
      (ptOf h.G) (F.k F.N)).getD 0, ?_⟩
    have h1 : h.dat F (F.k F.N) =
        baseData (stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) (F.N + 1)) F.E (1 / F.𝔪)
          F.m.im (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G), 60 * Real.log F.𝔪)
          ((stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
            (ptOf h.G) (F.k F.N)).getD 0) := by
      change stageDataE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
        (ptOf h.G) (F.k F.N) = _
      rw [stageDataE, ite_eq_right (not_lt.2 hk0N), cc_lastJoin hk F.N, hsN]
    rw [h1, cc_state _ F.E F.𝔪 F.m.im _ h𝔪0.ne' hY.ne']
    rfl
  have hroot : RootState (h.dat F (F.k F.N)) := by
    rcases prop_asm_data_state F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (fun j ω => stageCorrE'_isSymm h.lift j ω) hk h𝔪0 hY h𝔟1 (ptOf h.G) hk0N with h1 | h1
    · exact h1.2
    · exfalso
      have h2 := (hord.1 0).trans hΔ4
      have h3 : (h.dat F (F.k F.N)).ν 0 = 0 := by
        rw [show (h.dat F (F.k F.N)).ν = 0 from h1.2]
        rfl
      have h4 := (Complex.abs_im_le_norm _).trans h2
      rw [h3, Complex.sub_im, hw1] at h4
      norm_num at h4
  have hgap : FreeGapHyp l F.𝔪 F.E F.m cg Cg := hgapR F.𝔪 (by
    nth_rewrite 2 [← Real.rpow_one F.𝔪]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)) le_rfl F.m hfree
  have hs60 : 0 ≤ 60 * Real.log F.𝔪 := by linarith
  have hpsd : LoewnerLe 0 (refL d₀.Lap (d₀.β / d₀.m) (60 * Real.log F.𝔪)) :=
    lateSteps_refL_nonneg h𝔪0 hcg hfree hgap hs60
  rw [hsN] at hord
  rw [hdeq] at hord hJ hTerm hroot
  set νp : Site l → ℂ := fun x => ν x / (F.m.im : ℂ) with hνp
  have hprt := cc_root hroot
  have hfield : ∀ x, ‖νp x - F.m / (F.m.im : ℂ)‖ ≤ Δ := hord.1
  -- the sizes of `K` and `β`
  have hexp : Real.exp (-(60 * Real.log F.𝔪)) = (F.𝔪 ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) * Real.log F.𝔪 = ((60 : ℕ) : ℝ) * Real.log F.𝔪 by norm_num,
      Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hβe : β = F.m.im ^ 2 / F.𝔪 ^ 61 := by
    rw [hβ, remVar, hexp]
    field_simp
  have hβ0 : 0 < β := by
    rw [hβe]
    positivity
  have hKe : F.𝔪 / F.m.im / β = F.𝔪 ^ 62 / F.m.im ^ 3 := by
    rw [hβe]
    field_simp
  have hY3 : F.m.im ^ 3 ≤ F.𝔪 := (pow_le_pow_left₀ hY.le hY1 3).trans hS.hY3
  have hKβ : 4 ≤ F.𝔪 / F.m.im / β := by
    rw [hKe, le_div_iff₀ (by positivity)]
    have h1 : F.𝔪 ^ 2 ≤ F.𝔪 ^ 62 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    nlinarith
  have hKl : 2 * Real.sqrt (F.𝔪 / F.m.im / β) ≤ l := by
    have h1 : F.𝔪 / F.m.im / β ≤ (F.𝔪 ^ 32 / 2) ^ 2 := by
      rw [hKe, div_le_iff₀ (by positivity)]
      have h2 : (1 / 7 : ℝ) ^ 3 ≤ F.m.im ^ 3 := pow_le_pow_left₀ (by norm_num) hY0 3
      have h3 : (2000 : ℝ) ^ 2 ≤ F.𝔪 ^ 2 := pow_le_pow_left₀ (by norm_num) h𝔪20 2
      have h4 : 1 ≤ F.𝔪 ^ 2 / 4 * F.m.im ^ 3 := by nlinarith
      calc F.𝔪 ^ 62 = F.𝔪 ^ 62 * 1 := (mul_one _).symm
        _ ≤ F.𝔪 ^ 62 * (F.𝔪 ^ 2 / 4 * F.m.im ^ 3) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (F.𝔪 ^ 32 / 2) ^ 2 * F.m.im ^ 3 := by ring
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    linarith
  -- the comparison of the local form
  have hyt : ∀ x, 1 / 2 ≤ (νp x).im ∧ (νp x).im ≤ 3 / 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((hfield x).trans hΔ4)
    rw [Complex.sub_im, hw1, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hlp : LocalPoinc (Host.resp (F.𝔪 / F.m.im) β Hp νp) Cgp := by
    refine hLP F.𝔪 F.𝔟 (by linarith) h𝔟0 h𝔪𝔟 l hev
      ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) F.E F.m hfree hgap
      (by norm_num; linarith) (by linarith) _ (60 * Real.log F.𝔪) ?_ ?_
      (fun x => ⟨?_, ?_⟩) fun f => ?_
    · have h1 := (hdiv.2.2.1).symm
      rw [h1, ← hsN]
      have hmono : ∀ {a b : ℕ}, a ≤ b → gridTime F.g a ≤ gridTime F.g b := fun hab =>
        F.g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hab))
      exact hmono hk0N
    · change β / (F.𝔪 / F.m.im) =
        F.m.im ^ 2 * remVar (1 / F.𝔪) 0 / (1 / (1 / F.𝔪 * F.m.im)) * _
      rw [hβ, remVar, remVar, neg_zero, Real.exp_zero]
      field_simp
    · change (7 : ℝ)⁻¹ ≤ (νp x).im
      linarith [(hyt x).1]
    · change (νp x).im ≤ 7
      linarith [(hyt x).2]
    · refine le_trans ?_ (hord.2.1 f)
      have h6 := hpsd f
      rw [zero_mulVec, dotProduct_zero] at h6
      rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) h6
  -- the passive diagonals and the gap
  have hpass : ∀ μ : ℝ, 1 ≤ μ → ∀ x,
      (passiveN (Host.resp (F.𝔪 / F.m.im) β Hp νp).C μ x x).re ≤
        CP * (F.𝔪 / F.m.im * (Host.resp (F.𝔪 / F.m.im) β Hp νp).mass x) := fun μ hμ x => by
    refine (div_le_iff₀ (mul_pos (by positivity) ?_)).1 (hord.2.2.2.2.2.2.2.2.2.1 μ hμ x)
    change 0 < β / (F.𝔪 / F.m.im) * (νp x).im ^ 2
    have := (hyt x).1
    have h2 : 0 < (νp x).im := by linarith
    positivity
  have hgapQ : OpNormLe (analyticQ (Host.resp (F.𝔪 / F.m.im) β Hp νp).G
      (Host.resp (F.𝔪 / F.m.im) β Hp νp).β) δ := by
    refine lateSteps_opNormLe_mono hord.2.2.2.1 (Real.rpow_nonneg h𝔟0.le _) ?_
    rw [Real.rpow_neg h𝔟0.le]
    have h2 := inv_anti₀ (inv_pos.2 hδ) (show δ⁻¹ ≤ F.𝔟 ^ (dExp / 10000) by linarith)
    rwa [inv_inv] at h2
  -- the range and the rows
  have hβj : ∀ j ≤ F.N, 0 < (h.pre F j).β ∧ (h.pre F j).β ≤ 1 / 1000 := fun j _ => by
    change 0 < F.m.im ^ 2 * (1 / F.𝔪 * Real.exp (-gridTime F.g (F.k j))) ∧
      F.m.im ^ 2 * (1 / F.𝔪 * Real.exp (-gridTime F.g (F.k j))) ≤ 1 / 1000
    have hs0 : 0 ≤ gridTime F.g (F.k j) := by
      unfold gridTime
      rw [← F.g.time_zero]
      exact F.g.strictMono.monotone (Fin.zero_le _)
    have h1 : Real.exp (-gridTime F.g (F.k j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    refine ⟨by positivity, ?_⟩
    rw [← mul_assoc]
    refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
    rw [Real.rpow_one] at hlog2
    rw [mul_one_div, div_le_iff₀ h𝔪0]
    have h2 := pow_le_pow_left₀ hY.le hY1 2
    linarith
  have hcor : ∀ j ≤ F.N, (∀ x z, |stageCorrE' h.lift j (ptOf h.G) x z| ≤ 1) ∧
      ∀ x z, stageCorrE' h.lift j (ptOf h.G) x z ≠ 0 → (torusDist x z : ℝ) ≤ M ^ 33 := by
    intro j hj
    obtain ⟨a1, a2, a3, a4⟩ := hinc j hj
    have hy : ∀ x, (2 : ℝ)⁻¹ ≤ (h.pre F j).y x ∧ (h.pre F j).y x ≤ 2 := fun x => by
      have h1 := (Complex.abs_im_le_norm _).trans ((a3 x).trans hΔ4)
      rw [Complex.sub_im, hw1, abs_le] at h1
      change (2 : ℝ)⁻¹ ≤ ((h.pre F j).ν x).im ∧ ((h.pre F j).ν x).im ≤ 2
      constructor <;> linarith [h1.1, h1.2]
    obtain ⟨b1, b2⟩ := hβj j hj
    obtain ⟨c1, c2⟩ := cc_correction h.lift j (ptOf h.G) (h.pre F j) F.𝔟 2 Cc h𝔟1.le one_le_two b1
      (b2.trans (by norm_num))
      (stagePreE_realL_isSymm F.E F.𝔪 F.𝔟 _ F.m F.g _ F.k (stageCorrE'_isSymm h.lift) (ptOf h.G) j)
      a1 a2 hy a4 (by
        have h1 : (2 : ℝ) ^ (1.735 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (1.735 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 4 := by norm_num
        have h2 : (h.pre F j).β ^ (0.265 : ℝ) ≤ 1 / 5.2 := by
          calc (h.pre F j).β ^ (0.265 : ℝ) ≤ (1 / 1000 : ℝ) ^ (0.265 : ℝ) :=
                Real.rpow_le_rpow b1.le b2 (by norm_num)
            _ ≤ (1 / 1000 : ℝ) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            _ ≤ ((1 / 5.2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 1 / 5.2 := by
                rw [← Real.rpow_mul (by norm_num)]
                norm_num
        have h3 : 0 ≤ (h.pre F j).β ^ (0.265 : ℝ) := Real.rpow_nonneg b1.le _
        have h4 : (0 : ℝ) ≤ 2 ^ (1.735 : ℝ) := by positivity
        nlinarith [mul_le_mul h1 h2 h3 (by norm_num)])
    refine ⟨c1, fun x z hxz => (c2 x z hxz).trans ?_⟩
    have e : (h.pre F j).h = F.bet j / F.K := by
      change F.m.im ^ 2 * remVar (1 / F.𝔪) (gridTime F.g (F.k j)) / (1 / (1 / F.𝔪 * F.m.im)) =
        F.m.im ^ 2 * remVar (1 / F.𝔪) (gridTime F.g (F.k j)) / (F.𝔪 / F.m.im)
      congr 1
      field_simp
    rw [e]
    exact (hrows j hj).2.2.2.2
  obtain ⟨i1, i2, i3⟩ := cc_installed F.E F.m.im hY h.lift (ptOf h.G) (F.N + 1)
    (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G)) (one_le_pow₀ hM1 : 1 ≤ M ^ 33) hE1 hX1
    (fun i hi => (hcor i (Nat.lt_succ_iff.1 hi)).1) (fun i hi => (hcor i (Nat.lt_succ_iff.1 hi)).2)
  rw [← hHp] at i1 i2 i3
  have hrange : Host.RangeLe ((r : ℂ) • Hp) (M ^ 100) := fun x z hxz => by
    rw [Matrix.smul_apply, i2 x z (lt_of_le_of_lt (pow_le_pow_right₀ hM1 (by norm_num)) hxz),
      smul_zero]
  have hrow : Host.RowSumLe ((r : ℂ) • Hp) (M ^ 100) := fun x => by
    have h1 : ∑ z, ‖((r : ℂ) • Hp) x z‖ = r * ∑ z, ‖Hp x z‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [h1]
    have hM20 : 2000 ≤ M := h𝔪20.trans h𝔪M
    have h2 : (6 * F.m.im + ((F.N + 1 : ℕ) : ℝ) * (2 * M ^ 33 + 1) ^ 2) ≤ 24 * M ^ 67 := by
      have g1 : (1 : ℝ) ≤ M ^ 33 := one_le_pow₀ hM1
      have g2 : (2 * M ^ 33 + 1) ^ 2 ≤ (3 * M ^ 33) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have g3 : ((F.N + 1 : ℕ) : ℝ) ≤ 2 * M := by
        push_cast
        linarith
      have g4 : M ≤ M ^ 67 := le_self_pow₀ hM1 (by norm_num)
      have g5 := mul_le_mul g3 g2 (by positivity) (by linarith)
      have g6 : 2 * M * (3 * M ^ 33) ^ 2 = 18 * M ^ 67 := by ring
      linarith
    calc r * ∑ z, ‖Hp x z‖ ≤ 2 * (24 * M ^ 67) :=
          mul_le_mul (by linarith) ((i3 x).trans h2)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
      _ ≤ M * M ^ 67 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 67]
      _ = M ^ 68 := by ring
      _ ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
  -- the field in the units of `Y_o`
  have hm8 : ‖F.m / (F.m.im : ℂ)‖ ≤ 8 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (F.m / (F.m.im : ℂ))
    rw [hw1, Complex.div_ofReal_re, abs_div, abs_of_pos hY, abs_one] at h1
    have h2 : |F.m.re| / F.m.im ≤ 7 := by
      rw [div_le_iff₀ hY]
      linarith
    linarith
  have hfld : ∀ x, ‖νp x / (r : ℂ) - w‖ ≤ η := fun x => by
    have h1 := cc_field (hfield x) hwm hm8 hr1 hr9 (by linarith)
    linarith
  have hfin := hprim l (F.𝔪 / F.m.im) β Hp νp r w δ CP (M ^ 100) Mo Mo' Cm Cv hr9 hr11 i1 hprt
    hroot hKβ hKl hw (fun x => (hfld x).trans hηδ) (fun x => (hfld x).trans hη2) hgapQ hJ hMo hMo60
    hC60 hTerm hlp hpass hrange hrow
  have e1 : F.𝔪 / F.m.im / r = F.Ko Yo := by
    unfold Fr.Ko
    rw [← hrY]
    field_simp
  have e2 : r ^ 2 * β = F.bo Yo := by
    unfold Fr.bo
    rw [← hrY, hβ]
    ring
  have e3 : (r : ℂ) • Hp = refMat Yo F h.c () h.G := by
    rw [hHp, scaledHam, smul_smul, ← Complex.ofReal_mul, hrY]
    rfl
  rwa [e1, e2, e3] at hfin

/-- The distances to the sites are an admissible family `𝓕` with `C_F = 2`. -/
private theorem cc_fam (l : ℕ) [NeZero l] :
    FamOK (Finset.univ.image fun x z : Site l => (torusDist x z : ℝ)) 2 := by
  refine ⟨fun F hF => ?_, by simp [distFam, Set.image_univ], ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hF
    refine ⟨fun z => Nat.cast_nonneg _, fun a b => ?_⟩
    have h1 : (torusDist x b : ℝ) ≤ torusDist x a + torusDist a b := by
      exact_mod_cast transferSquares_torusDist_triangle x a b
    have h2 : (torusDist x a : ℝ) ≤ torusDist x b + torusDist a b := by
      rw [transferSquares_torusDist_comm a b]
      exact_mod_cast transferSquares_torusDist_triangle x b a
    exact abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  · rw [Real.rpow_two, sq]
    exact_mod_cast Finset.card_image_le.trans_eq (by simp [ZMod.card])

/-- The metric lines weaken when their constant increases. -/
private theorem cc_metOK_mono {κ : Type} {C C' : ℝ} {d : RespData l} {cell : Site l → κ}
    (h : MetOK C d cell) (hC : C ≤ C') : MetOK C' d cell := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h3 i
  refine ⟨a1, a2, a3, fun x => (a4 x).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) h1.le

/-- The failure and rejection probabilities at the base mass, in terms of `M ≤ 2𝔪`. -/
private theorem cc_rate {DS M 𝔪 : ℝ} (hDS : 0 < DS) (hM : 2 ^ (DS + 2) ≤ M) (hM2 : M ≤ 2 * 𝔪) :
    2 * 𝔪 ^ (-(DS + 1)) ≤ M ^ (-DS) := by
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hM
  have h1 : 𝔪 ^ (-(DS + 1)) ≤ (M / 2) ^ (-(DS + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (M / 2) ^ (-(DS + 1)) = M ^ (-DS) * M⁻¹ * 2 ^ (DS + 1) := by
    rw [Real.div_rpow hM0.le two_pos.le, Real.rpow_neg two_pos.le (DS + 1), div_inv_eq_mul,
      ← Real.rpow_neg_one M, ← Real.rpow_add hM0]
    congr 2
    ring
  have h3 : (2 : ℝ) * 2 ^ (DS + 1) = 2 ^ (DS + 2) := by
    rw [show DS + 2 = DS + 1 + 1 by ring, Real.rpow_add_one two_ne_zero (DS + 1), mul_comm]
  have h4 : M⁻¹ * 2 ^ (DS + 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact hM
  have h5 : 0 ≤ M ^ (-DS) := Real.rpow_nonneg hM0.le _
  calc 2 * 𝔪 ^ (-(DS + 1)) ≤ 2 * (M ^ (-DS) * M⁻¹ * 2 ^ (DS + 1)) := by linarith
    _ = M ^ (-DS) * (M⁻¹ * (2 * 2 ^ (DS + 1))) := by ring
    _ ≤ M ^ (-DS) * 1 := by
        rw [h3]
        exact mul_le_mul_of_nonneg_left h4 h5
    _ = M ^ (-DS) := mul_one _

/-- **The primary runs in the central range**: Proposition 8 [wa:prop] as a local run with causal
pass events, with the terminal root, the spatial bounds and the form bounds. The constants precede
`M_o`. -/
def CenRun : Prop := ∃ (CP am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < am ∧ am ≤ ap ∧
  ∀ (Mo : ℕ) (Cc : ℝ), 0 < Cc → PrimAt winC MtC Cc Mo CP Cb Cv am ap

/-- The central local run from the step units of Proposition 8 [wa:prop]: the export of the tests
as pass events, and the terminal bounds. -/
theorem cenRun_of_units (h : Asm.Units) : CenRun := by
  have haE : (0 : ℝ) < 1.5e-7 := by norm_num
  obtain ⟨cg, Cg, hcg, hCg, hframe⟩ := cc_frame
  obtain ⟨Ca, Bc, Bs, CP, -, -, -, hCP, H⟩ := centralCausal_run 1.5e-7 cg Cg haE hcg hCg h
  obtain ⟨Cm, Cv, Cx, H⟩ := H 10000 (by norm_num)
  obtain ⟨am, ap, ham, hap, hout⟩ := cc_out 1.5e-7 cg Cg haE hcg hCg (Cm 60)
  refine ⟨CP, am, ap, fun b => 2 * 2 ^ b * Cm b, fun v => 16 * 2 ^ v * Cv v, hCP, ham, hap,
    fun Mo Cc hCc aρ B₀ DS δ haρ hB₀ hDS hδ => ?_⟩
  obtain ⟨aS, aEnd, bS, L₀s, -, -, -, -, -, H⟩ := H (max Mo 60) (B₀ + 1) (DS + 1) aρ 2 Cc
    ⟨by linarith, by linarith, haρ, two_pos, hCc⟩
  refine ⟨max L₀s 2, fun L₀ hL₀ => ?_⟩
  obtain ⟨Cs, jmax, C, ϑ, Ag, 𝔪₀, -, hC, hϑ, H⟩ := H L₀ (le_of_max_le_left hL₀)
  obtain ⟨M₁, hout⟩ := hout aρ B₀ L₀ Cc C ϑ δ (le_of_max_le_right hL₀) hC hϑ hδ
  obtain ⟨M₂, hframe⟩ := hframe B₀ (by linarith)
  obtain ⟨𝔪R, hR⟩ := centralFrame_root 1.5e-7 cg Cg haE 10000
  obtain ⟨𝔪D, hD⟩ := centralFrame_delta 1.5e-7 cg Cg haE ⟨1, 0, C, ϑ⟩ hϑ hC (1 / 2) one_half_pos
    10000
  obtain ⟨𝔪Z, hZ⟩ := Filter.eventually_atTop.1 (cc_size (by norm_num : (0 : ℝ) < 10000) δ)
  refine ⟨(20 * CP, 1), Ag, max (max (max (2 * 𝔪₀) M₁) (max M₂ (2 * 𝔪R)))
    (max (max (2 * 𝔪D) (2 * 𝔪Z)) (2 ^ (DS + 2))), by positivity, one_pos, ?_⟩
  intro θ hθ _ _ Ag' hAg M hM n F l _ hAt Yo w hN Ωs _ P _ κ
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hm₀, hM₁⟩, hM₂, hmR⟩, ⟨hmD, hmZ⟩, hMD⟩ := hM
  have hf := hframe M hM₂ aρ L₀ Ag' F l hAt
  have hf' : StageFrame 1.5e-7 cg Cg 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k :=
    centralFrame_meshMono 1.5e-7 cg Cg _ _ _ _ _ _ _ l _ _ n _ _ _ hAg hf
  have hM2 : M ≤ 2 * F.𝔪 := hAt.2.1
  have hρ : F.aρ = aρ := hAt.2.2.2.2.2.1
  have hS := hZ F.𝔪 (by linarith)
  obtain ⟨hY0, hY1, -⟩ := hR _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k (by linarith) hf'
  obtain ⟨-, hΔ⟩ := hD _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k (by linarith) hf'
  rw [one_mul] at hY1
  obtain ⟨h𝔟1, -, -⟩ := cc_size_b (by norm_num : (0 : ℝ) < 10000) hS hf.1 hf.2.2.1
  have hk : StrictMono F.k := hf.2.2.2.2.2.2.2.2.2.2.1
  have hrate := cc_rate hDS hMD hM2
  have h𝔪0 : 0 < F.𝔪 := by linarith [hS.h64]
  have hr0 : 0 ≤ F.𝔪 ^ (-(DS + 1)) := Real.rpow_nonneg h𝔪0.le _
  obtain ⟨hSm, hSp, Hκ⟩ := H F.𝔪 F.𝔟 (by linarith) l F.E F.m n Ωs P F.g F.N F.k hf' _ (cc_fam l)
  obtain ⟨T, hT, Hc⟩ := Hκ κ
  refine ⟨_, T, hT, hSm, le_trans (by linarith) hSp, fun c hc => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hpre : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ),
      stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j = (histOf c ω).pre F j :=
    fun ω j => by rw [(hist_eval F c ω).1 j, hρ]
  have hdat : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω i = (histOf c ω).dat F i :=
    fun ω i => by rw [(hist_eval F c ω).2 i, hρ]
  obtain ⟨-, hTm, hrej, hnode, hterm⟩ := Hc c c1 c2
    (fun j ω hj => by rw [hpre]; exact c3 j ω hj) (fun j ω hj => by rw [hpre]; exact c4 j ω hj)
  refine ⟨hTm, fun j hj E hE => (hrej j hj E hE).trans ?_, fun j hj ω hω => ⟨fun j' hj' => ?_,
    fun hjN => ?_⟩⟩
  · gcongr
    linarith
  · obtain ⟨⟨⟨hord, -⟩, -⟩, -, hjh⟩ := (hnode j hj ω hω).2.1 j' hj'
    rw [hpre] at hord hjh
    exact cc_metOK_mono (cc_metric F (histOf c ω) hS h𝔟1 hf.2.1 hY0 hY1 hk j' hΔ hCP.le hord.1
      hjh.2.2.2.2.2.2.2.2.2.1 hjh.2.2.2.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.2.1) hθ
  · subst hjN
    obtain ⟨hgood, hinc, hX⟩ := hnode F.N le_rfl ω hω
    have hk0 : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
    obtain ⟨⟨hord, -, hlate⟩, -⟩ := hgood (F.k F.N) hk0 le_rfl
    have hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlog : 0 ≤ Real.log F.𝔪 := Real.log_nonneg (by linarith [hS.h64])
    have hJ := (hlate (by rw [hsN]; linarith)).2
    have hT' := (hterm ω hω).2
    rw [hdat] at hord hJ hT'
    refine hout M hM₁ Ag F l ?_ hf' Yo w hN κ (histOf c ω) _ _ CP Mo (max Mo 60) Cm Cv
      (le_max_left _ _) (le_max_right _ _) le_rfl (fun j' hj' => ?_) (fun x => ?_) hord hJ hT'
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, a13⟩ := hAt
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hf'.2.2.2.2.2.2.2.2.2.1, a13⟩
    · obtain ⟨⟨⟨hord', -⟩, -⟩, -, hjh⟩ := hinc j' hj'
      rw [hpre] at hord' hjh
      exact ⟨c3 j' ω hj', c4 j' ω hj', hord'.1, hjh.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact hX (F.k F.N) hk0 le_rfl x

/-- The central local run. -/
theorem cen_run : CenRun := cenRun_of_units Stage.prop_units

end Anderson2D.Regrade

/-! ### The central run with the potential test

The end property of the primary run of Proposition 8 [wa:prop] with the bound of the potential test
at the last join. -/

namespace Anderson2D.Assign

/-- `PrimW` with the bound of the potential test at the last join: `|X| ≤ (1 + N)𝔪^{−.4}`. -/
def PrimWp {l n : ℕ} [NeZero l] (F : Fr n) (Mt : HistProp l n) (Z Yo : ℝ) (w : ℂ) (δ CP : ℝ)
    (Mo : ℕ) (Cb Cv : ℕ → ℝ) (am ap : ℝ) : HistProp l n := fun κ h j =>
  Mt κ h j ∧ (j = F.N → PrimOut Z (F.Ko Yo) (F.bo Yo) w δ CP Mo Cb Cv am ap
      (refMat Yo F h.c () h.G) ∧
    ∀ x, |gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G) x| ≤ (1 + F.N) * F.𝔪 ^ (-(0.4 : ℝ)))

/-- `PrimAt` with the end property `PrimWp`. -/
def PrimAt' (win : ℝ → ℝ → Prop) (Mt : MtTy) (Cc : ℝ) (Mo : ℕ) (CP : ℝ) (Cb Cv : ℕ → ℝ)
    (am ap : ℝ) : Prop :=
  ∀ aρ B₀ DS δ : ℝ, 19 ≤ aρ → 4000 < B₀ → 0 < DS → 0 < δ → ∃ L₀s : ℝ, ∀ L₀ : ℝ,
  L₀s ≤ L₀ → ∃ (θ₀ : ℝ × ℝ) (Ag₀ M₀ : ℝ), 0 < θ₀.1 ∧ 0 < θ₀.2 ∧ ∀ θ : ℝ × ℝ, θ₀.1 ≤ θ.1 →
  0 < θ.2 → θ.2 ≤ θ₀.2 → ∀ Ag : ℝ, Ag₀ ≤ Ag → ∀ M : ℝ, M₀ ≤ M → ∀ (n : ℕ) (F : Fr n) (l : ℕ)
    [NeZero l], F.At win aρ B₀ L₀ Ag M l → ∀ (Yo : ℝ) (w : ℂ), F.Near Yo w →
  LocalRun l F Cc (M ^ (-DS)) (PrimWp F (Mt Cc θ F l) (M ^ 100) Yo w δ CP Mo Cb Cv am ap)

/-- The central primary runs with the end property `PrimWp`. -/
def CenRun' : Prop := ∃ (CP am ap : ℝ) (Cb Cv : ℕ → ℝ), 0 < CP ∧ 0 < am ∧ am ≤ ap ∧
  ∀ (Mo : ℕ) (Cc : ℝ), 0 < Cc → PrimAt' winC MtC Cc Mo CP Cb Cv am ap

end Anderson2D.Assign

namespace Anderson2D.Regrade

open Anderson2D.Assign

/-- `cenRun_of_units` with the potential test kept. -/
theorem cenRun_of_units' (h : Asm.Units) : CenRun' := by
  have haE : (0 : ℝ) < 1.5e-7 := by norm_num
  obtain ⟨cg, Cg, hcg, hCg, hframe⟩ := cc_frame
  obtain ⟨Ca, Bc, Bs, CP, -, -, -, hCP, H⟩ := centralCausal_run 1.5e-7 cg Cg haE hcg hCg h
  obtain ⟨Cm, Cv, Cx, H⟩ := H 10000 (by norm_num)
  obtain ⟨am, ap, ham, hap, hout⟩ := cc_out 1.5e-7 cg Cg haE hcg hCg (Cm 60)
  refine ⟨CP, am, ap, fun b => 2 * 2 ^ b * Cm b, fun v => 16 * 2 ^ v * Cv v, hCP, ham, hap,
    fun Mo Cc hCc aρ B₀ DS δ haρ hB₀ hDS hδ => ?_⟩
  obtain ⟨aS, aEnd, bS, L₀s, -, -, -, -, -, H⟩ := H (max Mo 60) (B₀ + 1) (DS + 1) aρ 2 Cc
    ⟨by linarith, by linarith, haρ, two_pos, hCc⟩
  refine ⟨max L₀s 2, fun L₀ hL₀ => ?_⟩
  obtain ⟨Cs, jmax, C, ϑ, Ag, 𝔪₀, -, hC, hϑ, H⟩ := H L₀ (le_of_max_le_left hL₀)
  obtain ⟨M₁, hout⟩ := hout aρ B₀ L₀ Cc C ϑ δ (le_of_max_le_right hL₀) hC hϑ hδ
  obtain ⟨M₂, hframe⟩ := hframe B₀ (by linarith)
  obtain ⟨𝔪R, hR⟩ := centralFrame_root 1.5e-7 cg Cg haE 10000
  obtain ⟨𝔪D, hD⟩ := centralFrame_delta 1.5e-7 cg Cg haE ⟨1, 0, C, ϑ⟩ hϑ hC (1 / 2) one_half_pos
    10000
  obtain ⟨𝔪Z, hZ⟩ := Filter.eventually_atTop.1 (cc_size (by norm_num : (0 : ℝ) < 10000) δ)
  refine ⟨(20 * CP, 1), Ag, max (max (max (2 * 𝔪₀) M₁) (max M₂ (2 * 𝔪R)))
    (max (max (2 * 𝔪D) (2 * 𝔪Z)) (2 ^ (DS + 2))), by positivity, one_pos, ?_⟩
  intro θ hθ _ _ Ag' hAg M hM n F l _ hAt Yo w hN Ωs _ P _ κ
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hm₀, hM₁⟩, hM₂, hmR⟩, ⟨hmD, hmZ⟩, hMD⟩ := hM
  have hf := hframe M hM₂ aρ L₀ Ag' F l hAt
  have hf' : StageFrame 1.5e-7 cg Cg 10000 (B₀ + 1) L₀ Ag F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k :=
    centralFrame_meshMono 1.5e-7 cg Cg _ _ _ _ _ _ _ l _ _ n _ _ _ hAg hf
  have hM2 : M ≤ 2 * F.𝔪 := hAt.2.1
  have hρ : F.aρ = aρ := hAt.2.2.2.2.2.1
  have hS := hZ F.𝔪 (by linarith)
  obtain ⟨hY0, hY1, -⟩ := hR _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k (by linarith) hf'
  obtain ⟨-, hΔ⟩ := hD _ L₀ Ag F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k (by linarith) hf'
  rw [one_mul] at hY1
  obtain ⟨h𝔟1, -, -⟩ := cc_size_b (by norm_num : (0 : ℝ) < 10000) hS hf.1 hf.2.2.1
  have hk : StrictMono F.k := hf.2.2.2.2.2.2.2.2.2.2.1
  have hrate := cc_rate hDS hMD hM2
  have h𝔪0 : 0 < F.𝔪 := by linarith [hS.h64]
  have hr0 : 0 ≤ F.𝔪 ^ (-(DS + 1)) := Real.rpow_nonneg h𝔪0.le _
  obtain ⟨hSm, hSp, Hκ⟩ := H F.𝔪 F.𝔟 (by linarith) l F.E F.m n Ωs P F.g F.N F.k hf' _ (cc_fam l)
  obtain ⟨T, hT, Hc⟩ := Hκ κ
  refine ⟨_, T, hT, hSm, le_trans (by linarith) hSp, fun c hc => ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hpre : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ),
      stagePre' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω j = (histOf c ω).pre F j :=
    fun ω j => by rw [(hist_eval F c ω).1 j, hρ]
  have hdat : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      stageData' F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) F.m F.g c F.k ω i = (histOf c ω).dat F i :=
    fun ω i => by rw [(hist_eval F c ω).2 i, hρ]
  obtain ⟨-, hTm, hrej, hnode, hterm⟩ := Hc c c1 c2
    (fun j ω hj => by rw [hpre]; exact c3 j ω hj) (fun j ω hj => by rw [hpre]; exact c4 j ω hj)
  refine ⟨hTm, fun j hj E hE => (hrej j hj E hE).trans ?_, fun j hj ω hω => ⟨fun j' hj' => ?_,
    fun hjN => ?_⟩⟩
  · gcongr
    linarith
  · obtain ⟨⟨⟨hord, -⟩, -⟩, -, hjh⟩ := (hnode j hj ω hω).2.1 j' hj'
    rw [hpre] at hord hjh
    exact cc_metOK_mono (cc_metric F (histOf c ω) hS h𝔟1 hf.2.1 hY0 hY1 hk j' hΔ hCP.le hord.1
      hjh.2.2.2.2.2.2.2.2.2.1 hjh.2.2.2.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.2.1) hθ
  · subst hjN
    obtain ⟨hgood, hinc, hX⟩ := hnode F.N le_rfl ω hω
    have hk0 : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
    obtain ⟨⟨hord, -, hlate⟩, -⟩ := hgood (F.k F.N) hk0 le_rfl
    have hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlog : 0 ≤ Real.log F.𝔪 := Real.log_nonneg (by linarith [hS.h64])
    have hJ := (hlate (by rw [hsN]; linarith)).2
    have hT' := (hterm ω hω).2
    rw [hdat] at hord hJ hT'
    -- the potential bound at the node of the last join
    refine ⟨?_, fun x => hX (F.k F.N) hk0 le_rfl x⟩
    refine hout M hM₁ Ag F l ?_ hf' Yo w hN κ (histOf c ω) _ _ CP Mo (max Mo 60) Cm Cv
      (le_max_left _ _) (le_max_right _ _) le_rfl (fun j' hj' => ?_) (fun x => ?_) hord hJ hT'
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, a13⟩ := hAt
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hf'.2.2.2.2.2.2.2.2.2.1, a13⟩
    · obtain ⟨⟨⟨hord', -⟩, -⟩, -, hjh⟩ := hinc j' hj'
      rw [hpre] at hord' hjh
      exact ⟨c3 j' ω hj', c4 j' ω hj', hord'.1, hjh.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact hX (F.k F.N) hk0 le_rfl x

/-- The central run with the potential test. -/
theorem cen_run' : CenRun' := cenRun_of_units' Stage.prop_units

end Anderson2D.Regrade
