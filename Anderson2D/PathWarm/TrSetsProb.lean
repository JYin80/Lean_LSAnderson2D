module

public import Anderson2D.PathWarm.StartPot
public import Anderson2D.PathWarm.TwWarmStmt
public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TrSets
public import Anderson2D.PathWarm.TrRestart
public import Anderson2D.PathWarm.TrWidth
public import Anderson2D.PathWarm.TrGen
public import Anderson2D.PathWarm.TrDriftProb
public import Anderson2D.PathWarm.TrRatios

/-!
# The set bounds on the run of Proposition 16

Proposition 17 [tr:rank], stochastic part: (21.2) [tr:sets] at every node and incoming state of a
reached history, from the statement of Proposition 16 [tw:warm].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The statement of Proposition 17 [tr:rank], stochastic part, with the start event
`twStart' ∩ startPot` of Proposition 16 [tw:warm] and its constant `c_g`. -/
def TrSetsStmtP (κ Cc : ℝ) : Prop :=
    ∃ Bs CP Ca ϑ₁ cg : ℝ, 0 < Bs ∧ 0 < CP ∧ 0 < Ca ∧ 0 < ϑ₁ ∧ 0 < cg ∧
    ∀ Ab : ℝ, 1 ≤ Ab → ∀ Mo : ℕ, ∃ Cm Cv : ℕ → ℝ,
    ∀ B₀ DS aρ CF : ℝ, 32 ≤ B₀ → 0 < DS → 19 ≤ aρ → 0 < CF →
    ∃ aS bS L₀s : ℝ, 0 < aS ∧ 0 < bS ∧ bS < 1 ∧ 0 < L₀s ∧ ∀ L₀ : ℝ, L₀s ≤ L₀ →
    ∃ (jmax : ℕ) (ϑ C C₁ Csp Ag 𝔪₀ : ℝ), 0 < ϑ ∧ 0 < C₁ ∧ 0 < Csp ∧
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
        startPot 𝔪 g (k 0)) (Tests c) (2 * 𝔪 ^ (-DS)) (𝔪 ^ (-DS))
      (fun j ω =>
        TwPrefix' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Bs CP C (𝔟 ^ (-ϑ)) aS bS m g c k
          (Fam : Set (Site l → ℝ)) Mo Cm j ω ∧
        (∀ i, k 0 ≤ i → i ≤ k j →
          TrSets (stageData' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω i) 𝔪 C₁) ∧
        ∀ j' ≤ j, TrSets (stagePre' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω j') 𝔪 C₁)
      (fun ω => SpatialEnd (stageData' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω (k N)) aS bS 1 C ∧
        ∀ v' : ℕ, v' ≤ Mo →
          TerminalEnd (stageData' E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω (k N)) v' (Cv v'))

/-! ### Positive solutions along the process -/

section Bridges

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- At a join the state of the `ℰ`-process is the continued state of Proposition 9 [co:jump] at
the incoming state, for real symmetric `ℰ`. -/
private theorem trSetsProb_join (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hpre : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome)
    (hok : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟)) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j) =
      jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have h := stageData_join E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY ω j
    (by rw [stagePreRoot_eq_E, hE]; exact hpre) (by rw [stagePre_eq_E, hE]; exact hok)
  rwa [stageData_eq_E, stagePre_eq_E, hE] at h

/-- An incoming state with positive field is a positive solution: without a root the field of the
state is `0`. -/
private theorem trSetsProb_preRoot (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hy : ∀ x, 0 < (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).y x) :
    (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome ∧ RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) := by
  have hsome : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome := by
    by_contra hn
    rw [Option.not_isSome_iff_eq_none] at hn
    have h := hy 0
    simp [stagePreE, stagePreOfE, hn, RespData.y, baseData] at h
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have h := (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω).1 j
    (by rw [stagePreRoot_eq_E, hE]; exact hsome)
  rw [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω j] at h
  exact ⟨hsome, h⟩

/-- A state at a node from the first join on with positive field is a positive solution. -/
private theorem trSetsProb_dataRoot (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) (hi : k 0 ≤ i)
    (hy : ∀ x, 0 < (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).y x) :
    RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hsome : (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).isSome := by
    by_contra hn
    rw [Option.not_isSome_iff_eq_none] at hn
    have h := hy 0
    simp [stageDataE, not_lt.2 hi, hn, RespData.y, baseData] at h
  have h := (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω).2 i hi
    (by rw [stageRoot_eq_E, hE]; exact hsome)
  rwa [stageData_eq_E, hE] at h

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- A history reached with the tests `A ∩ B` is reached with the tests `A` and has passed `B`. -/
private theorem trSetsProb_reached_inter {Ω : Type*} (S : Set Ω) (A B : ℕ → Set Ω) (j : ℕ) (ω : Ω)
    (h : ω ∈ stageReached S (fun j => A j ∩ B j) j) :
    ω ∈ stageReached S A j ∧ ∀ j' < j, ω ∈ B j' := by
  induction j with
  | zero => exact ⟨h, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := ih h1
    refine ⟨⟨h4, h2⟩, fun j' hj' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
    · exact h5 j' h
    · exact h ▸ h3

end Bridges

/-! ### The induction over the joins and the free root -/

/-- The induction of §21 over the joins: start, stage (bounds at the nodes and at the next incoming
state), restart at the join. -/
private theorem trSetsProb_induct {D Pre : ℕ → RespData l} {k : ℕ → ℕ} {J : ℕ}
    (Cap : ℝ → RespData l → Prop) (h0 : Cap 0.55 (Pre 0))
    (hr : ∀ j ≤ J, Cap 0.55 (Pre j) → Cap 1 (D (k j)))
    (hs : ∀ j < J, Cap 1 (D (k j)) →
      (∀ i, k j ≤ i → i < k (j + 1) → Cap 2 (D i)) ∧ Cap 0.55 (Pre (j + 1)))
    (hm : ∀ j ≤ J, Cap 1 (D (k j)) → Cap 2 (D (k j))) :
    (∀ j ≤ J, Cap 0.55 (Pre j)) ∧ ∀ i, k 0 ≤ i → i ≤ k J → Cap 2 (D i) := by
  have h1 : ∀ j ≤ J, Cap 0.55 (Pre j) := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih => exact fun hj => (hs j (by omega) (hr j (by omega) (ih (by omega)))).2
  refine ⟨h1, ?_⟩
  have h2 : ∀ J' ≤ J, ∀ i, k 0 ≤ i → i ≤ k J' → Cap 2 (D i) := by
    intro J'
    induction J' with
    | zero =>
      intro _ i hi hi'
      obtain rfl : i = k 0 := le_antisymm hi' hi
      exact hm 0 (Nat.zero_le _) (hr 0 (Nat.zero_le _) h0)
    | succ J' ih =>
      intro hJ i hi hi'
      rcases le_or_gt i (k J') with h | h
      · exact ih (by omega) i hi h
      · rcases hi'.lt_or_eq with h' | h'
        · exact (hs J' (by omega) (hr J' (by omega) (h1 J' (by omega)))).1 i h.le h'
        · subst h'
          exact hm _ hJ (hr _ hJ (h1 _ hJ))
  exact h2 J le_rfl

/-- `Y > 0` and `Y²/𝔪 ≤ 𝔪^{−1/2}` for the free root on the window (19.1) [ts:range], from
(19.2) [ts:root]. -/
private theorem trSetsProb_beta (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Ab B₀ : ℝ) (hAb : 1 ≤ Ab)
    (hB₀ : 32 ≤ B₀) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    0 < m.im ∧ m.im ^ 2 * (1 / 𝔪) ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c, C, hc, hC, h⟩ := ts_free κ hκ
  obtain ⟨m₀, hm₀⟩ := h (B₀ + 1) Ab (by linarith) hAb
  refine ⟨max m₀ (max 1 ((9 * C) ^ (8 : ℕ))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb l _ hl hl32 hlB E hE m hm
  have h1 : m₀ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h2 : 1 ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h3 : (9 * C) ^ (8 : ℕ) ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hf := (hm₀ 𝔪 𝔟 h1 h𝔟 h𝔟2 hmb l hl
    ((pow_le_pow_right₀ h2 (by norm_num)).trans hl32) hlB E hE).2 m hm
  have hY : 0 < m.im := by
    have := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero] at this
    exact pos_of_mul_pos_right this (by positivity)
  refine ⟨hY, ?_⟩
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := TwUnitFrame_cube_root_le h2
  have hYh := (hf.2 𝔪 h13 le_rfl m hm).1.2.2.1
  have hlog : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
    unfold heightFn
    have hE0 := abs_nonneg E
    have : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      have : 𝔪 * (1 / 𝔪) = 1 := by field_simp
      nlinarith
    exact add_le_add le_rfl (max_le (Real.log_nonneg h2) this)
  set p : ℝ := 𝔪 ^ (1 / 8 : ℝ) with hp
  have hp1 : 1 ≤ p := Real.one_le_rpow h2 (by norm_num)
  have hp8 : p ^ (8 : ℕ) = 𝔪 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
  have h9 : 9 * C ≤ p := by
    by_contra hn
    push Not at hn
    have := pow_lt_pow_left₀ hn (by linarith) (by norm_num : (8 : ℕ) ≠ 0)
    rw [hp8] at this
    linarith
  have hlp : Real.log 𝔪 ≤ 8 * p := by
    have := Real.log_le_rpow_div h𝔪0.le (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← hp] at this
    linarith
  have hYp : m.im ≤ p ^ 2 := by
    calc m.im ≤ C * heightFn 𝔪 E := hYh
      _ ≤ C * (9 * p) := by gcongr; linarith
      _ = (9 * C) * p := by ring
      _ ≤ p * p := by gcongr
      _ = p ^ 2 := by ring
  have h12 : 𝔪 ^ (-(1 / 2 : ℝ)) = (p ^ 4)⁻¹ := by
    rw [Real.rpow_neg h𝔪0.le, hp, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; norm_num
  rw [h12]
  have hp0 : 0 < p := by linarith
  calc m.im ^ 2 * (1 / 𝔪) ≤ (p ^ 2) ^ 2 * (1 / p ^ 8) := by rw [hp8]; gcongr
    _ = (p ^ 4)⁻¹ := by field_simp

/-- The bounds of Proposition 16 [tw:warm] at one state give a positive field, for `𝔟 > 1`. -/
private theorem trSetsProb_y_pos {d d₀ : RespData l} {m : ℂ} {s 𝔪 𝔟 Bs CP C ϑ aS bS : ℝ}
    {Fam : Set (Site l → ℝ)} {Mo : ℕ} {Cm : ℕ → ℝ} (h𝔟 : 1 < 𝔟) (hϑ : 0 < ϑ)
    (h : TwGood d d₀ m s 𝔪 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm) (x : Site l) : 0 < d.y x := by
  have h1 := (abs_le.1 (h.2.1.1 x)).1
  have h2 : 𝔟 ^ (-ϑ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h𝔟 (by linarith)
  linarith

/-! ### The run of Proposition 16 -/

/-- Proposition 17 [tr:rank], stochastic part, from the unit pins C-a, C-c, C-d and the statement of
Proposition 16 [tw:warm]. -/
theorem tr_sets_red (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hw : TwWarmStmtP κ Cc) :
    TrSetsStmtP κ Cc := by
  classical
  obtain ⟨Bs, CP, Ca, ϑ₁, cg, hBs, hCP, hCa, hϑ₁, hcg, hw⟩ := hw
  refine ⟨Bs, CP, Ca, ϑ₁, cg, hBs, hCP, hCa, hϑ₁, hcg, fun Ab hAb Mo => ?_⟩
  obtain ⟨Cm, Cv, hw⟩ := hw Ab hAb Mo
  refine ⟨Cm, Cv, fun B₀ DS aρ CF hB₀ hDS haρ hCF => ?_⟩
  obtain ⟨aS, bS, L₀s, haS, hbS, hb1, hL₀s, hw⟩ := hw B₀ DS aρ CF hB₀ hDS haρ hCF
  refine ⟨aS, bS, max L₀s 1, haS, hbS, hb1, by positivity, fun L₀ hL₀ => ?_⟩
  have hL1 : 1 ≤ L₀ := (le_max_right _ _).trans hL₀
  -- the constants, in the order `C_I, C_b`, `C_E`, `H_*`, `H₀, H₁, H₂`, `C₁`
  obtain ⟨jmax, ϑ, C, Csp, Ag, m₁, hϑ, hCsp, hw⟩ := hw L₀ ((le_max_left _ _).trans hL₀)
  obtain ⟨CI, Cb, hCI, hCb, hI⟩ := tr_inputs CP B₀ hCP (by linarith)
  obtain ⟨m₂, hI⟩ := hI Ab ϑ hAb hϑ
  obtain ⟨CE, hCE, hT⟩ := tr_drift κ hκ CP CI Cb ϑ hCP hCI hCb hϑ
  obtain ⟨Ag', m₃, hT⟩ := hT Ab B₀ DS aρ L₀ hAb hB₀ hDS haρ hL1
  obtain ⟨Hs, hHs, hSt⟩ := tr_start CP CI Cb ϑ hCP hϑ
  obtain ⟨H₀, H₁, H₂, m₄, hH₀, hH₁, hH₂, hR⟩ :=
    tr_ratios Ab CP CI Cb CE (2 * L₀) ϑ Hs hAb hCP hCE (by linarith) hϑ
  obtain ⟨m₅, hSt⟩ := hSt Ab H₀ H₁ H₂ hAb hH₀ hH₁ hH₂
  have hH₀1 := hHs.trans hH₀
  have hH₁1 := hHs.trans hH₁
  have hH₂1 := hHs.trans hH₂
  obtain ⟨C₁, m₆, hC₁, hTS⟩ :=
    trSets_of_caps Ab CP CI Cb ϑ H₀ H₁ H₂ hAb hCP hϑ hH₀1 hH₁1 hH₂1
  obtain ⟨m₇, hRe⟩ := tr_restart Ab (B₀ + 1) CP C aS bS Cc C₁ H₀ H₁ H₂ hAb hCP haS hbS hb1 hC₁
    hH₀1 hH₁1 hH₂1
  obtain ⟨m₈, hβ⟩ := trSetsProb_beta κ hκ Ab B₀ hAb hB₀
  refine ⟨jmax, ϑ, C, C₁, Csp, max (max Ag Ag') 1,
    max m₁ (max m₂ (max m₃ (max m₄ (max m₅ (max m₆ (max m₇ (max m₈ 2))))))), hϑ, hC₁, hCsp, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb l _ hl hl32 hlB E hE m hm n Ωs _ P _ g hg Fam hF hdF hcF N k hk κc
  simp only [max_le_iff] at h𝔪
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ := h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟.le (not_lt.1 hn) (by linarith : 0 ≤ Ab)
    linarith
  have hl1 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl32
  have hl2 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ (h𝔪1.trans hl1)
  have hmesh : ∀ A' : ℝ, A' ≤ max (max Ag Ag') 1 → g.MeshCond ((l : ℝ) ^ 2) A' := fun A' hA' =>
    le_trans hg (Real.rpow_le_rpow_of_exponent_le hl2 (by linarith))
  obtain ⟨hY, hβ⟩ := hβ 𝔪 𝔟 hm8 h𝔟 h𝔟2 hmb l hl hl32 hlB E hE m hm
  obtain ⟨Tests, hTc, hTw⟩ := hw 𝔪 𝔟 hm1 h𝔟 h𝔟2 hmb l hl hl32 hlB E hE m hm n Ωs P g
    (hmesh Ag ((le_max_left _ _).trans (le_max_left _ _))) Fam hF hdF hcF N k hk κc
  obtain ⟨T, hTT, hTp⟩ := hT 𝔪 𝔟 hm3 h𝔟 h𝔟2 hmb l hl hl32 hlB E hE m hm n Ωs P g
    (hmesh Ag' ((le_max_right _ _).trans (le_max_left _ _))) N k hk
  -- the tests of Proposition 16 with the primitive tests of §21
  refine ⟨fun c j => Tests c j ∩ if j < N then T (stageCorrE' c) j else Set.univ, ?_, ?_⟩
  · intro c c' j ω h
    have h1 := hTc c c' j ω h
    have h2 := testCausal'_of_E (κ := κc) hTT c c' j ω h
    by_cases hj : j < N
    · simp only [hj, ite_true]
      exact and_congr h1 h2
    · simp only [hj, ite_false]
      exact and_congr h1 Iff.rfl
  intro c hΦ hV hA hG
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hTw c hΦ hV hA hG
  obtain ⟨hkm, hkn, hk0, hkN, hkL⟩ := hk
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  set ℰ := stageCorrE' c with hℰdef
  have hs : ∀ j ω, (ℰ j ω).IsSymm := stageCorrE'_isSymm c
  have hTp := hTp ℰ ⟨hs, fun j => stageCorrE'_measurable k c hΦ hV j⟩
  have hp0 : 0 ≤ 𝔪 ^ (-DS) := by positivity
  refine ⟨w1, w2, fun j => (w3 j).inter ?_, fun j hj => ?_, fun j hj ω hω => ?_, fun ω hω =>
    w6 ω (trSetsProb_reached_inter _ _ _ _ ω hω).1⟩
  · split_ifs with hj
    · exact (hTp j hj).1
    · exact MeasurableSet.univ
  · rw [two_mul]
    refine stb_jfb_mono ?_ (stb_jfb_union hp0 hp0 (w4 j hj) (hTp j hj).2.1)
    rintro ω ⟨h1, h2⟩
    by_cases h3 : ω ∈ T ℰ j
    · refine Or.inl ⟨(trSetsProb_reached_inter _ _ _ _ ω h1).1, fun h4 => h2 ⟨h4, ?_⟩⟩
      simpa only [hj, ite_true] using h3
    · exact Or.inr h3
  -- the reached histories
  obtain ⟨hω1, hω2⟩ := trSetsProb_reached_inter _ _ _ _ ω hω
  have hpre := w5 j hj ω hω1
  refine ⟨hpre, ?_⟩
  obtain ⟨hJ, hD, hP⟩ := hpre
  have hωT : ∀ j' < j, ω ∈ T ℰ j' := fun j' hj' => by
    have hjN : j' < N := by omega
    simpa only [hjN, ite_true] using hω2 j' hj'
  -- the inputs (21.4) at every node and incoming state
  have hdE : ∀ i, k 0 ≤ i → i ≤ k j →
      TrInputs (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) 𝔪 𝔟 CP CI Cb ϑ := fun i hi hi' =>
    hI 𝔪 𝔟 hm2 h𝔟 h𝔟2 hmb l hlB _ _ _ _ m _ _ _ C
      (trSetsProb_dataRoot E 𝔪 𝔟 ρ m g ℰ k hs hkm h𝔪0 hY h𝔟1 ω i hi
        (trSetsProb_y_pos h𝔟1 hϑ (hD i hi hi'))) (hD i hi hi').1 (hD i hi hi').2.1
      (twBflat_le_twB h𝔪0)
  have hrt : ∀ j' ≤ j, (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j').isSome ∧
      RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j') := fun j' hj' =>
    trSetsProb_preRoot E 𝔪 𝔟 ρ m g ℰ k hs hkm h𝔪0 hY h𝔟1 ω j'
      (trSetsProb_y_pos h𝔟1 hϑ (hP j' hj').1)
  have hpE : ∀ j' ≤ j, TrInputs (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j') 𝔪 𝔟 CP CI Cb ϑ :=
    fun j' hj' => hI 𝔪 𝔟 hm2 h𝔟 h𝔟2 hmb l hlB _ _ _ _ m _ _ _ C (hrt j' hj').2 (hP j' hj').1.1
      (hP j' hj').1.2.1 (twBflat_le_twB h𝔪0)
  -- the clock
  have htm : ∀ a b, a ≤ b → gridTime g a ≤ gridTime g b := fun a b h => stb_time_mono g h
  set vlo := trVlo 𝔪 m.im with hvlo
  have hr0 : ∀ s, 0 < m.im ^ 2 * remVar (1 / 𝔪) s := fun s => by unfold remVar; positivity
  have hvlo0 : 0 < vlo := by have := hr0 (60 * Real.log 𝔪); simp only [hvlo, trVlo]; linarith
  have hrm : ∀ s s', s ≤ s' → m.im ^ 2 * remVar (1 / 𝔪) s' ≤ m.im ^ 2 * remVar (1 / 𝔪) s :=
    fun s s' h => by unfold remVar; gcongr
  have hβup : ∀ s, 0 ≤ s → m.im ^ 2 * remVar (1 / 𝔪) s ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := fun s h => by
    have h1 := hrm 0 s h
    have h2 : m.im ^ 2 * remVar (1 / 𝔪) 0 = m.im ^ 2 * (1 / 𝔪) := by simp [remVar]
    linarith
  have hβlo : ∀ i, i ≤ k N → vlo ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) := fun i hi => by
    have h1 := hrm (gridTime g i) (60 * Real.log 𝔪) (hkN ▸ htm _ _ hi)
    have h2 := hr0 (60 * Real.log 𝔪)
    simp only [hvlo, trVlo]; linarith
  have hkjN : ∀ i, i ≤ k j → i ≤ k N := fun i h => h.trans (hkm.monotone hj)
  have hdβ : ∀ i, k 0 ≤ i → (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).β =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) := fun i hi => by
    simp [stageDataE, not_lt.2 hi, baseData]
  -- the caps (21.5), by induction over the joins
  let Cap : ℝ → RespData l → Prop := fun q d => TrCaps d 𝔪 H₀ H₁ H₂ q vlo
  have hbig := trSetsProb_induct (D := stageDataE E 𝔪 𝔟 ρ m g ℰ k ω)
    (Pre := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω) (k := k) (J := j) Cap
    (hSt 𝔪 𝔟 hm5 h𝔟 h𝔟2 hmb l _ (hpE 0 (Nat.zero_le _)) hJ vlo hvlo0)
    (fun j' hj' hcap => by
      -- the restart at join `j'`
      have hcj : j' ≤ N := hj'.trans hj
      have hβj : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j').β =
        m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j')) := rfl
      have hts := hTS 𝔪 𝔟 hm6 h𝔟 h𝔟2 hmb l _ (hpE j' hj')
        (hβj ▸ hβup _ (stb_time_nonneg g _)) vlo hvlo0
        (hβj ▸ hβlo _ (hkm.monotone hcj))
        (TrCaps.mono h𝔪1 (by linarith) (by linarith) (by linarith) (hpE j' hj').2.1 hvlo0
          (by norm_num) hcap)
      have hsj : dExp * Real.log 𝔟 ≤ gridTime g (k j') :=
        hk0 ▸ htm _ _ (hkm.monotone (Nat.zero_le _))
      have hd1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟1.le (by norm_num [dExp])
      have hR2 : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j')) ≤ 𝔟 ^ dExp := by
        refine max_le hd1 ?_
        have : Real.exp (-(gridTime g (k j') - dExp * Real.log 𝔟) / 4) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith)
        nlinarith
      have hA0 : 0 < twA 𝔪 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j')) := by
        unfold twA; positivity
      have hsymΦ : ∀ i, (c.Φ j' ω i).IsSymm := fun i => ((hA j' ω hcj) i).1.1
      have hEeq : ℰ j' ω = cellEtot (c.cell j') (c.V j' ω) (c.Φ j' ω) :=
        stageCorrE'_eq_cellEtot c j' ω hsymΦ
      obtain ⟨hok, hc1⟩ := hRe 𝔪 𝔟 hm7 h𝔟 h𝔟2 hmb l hl hlB _ (le_max_left _ _) hR2 _ _ _ _ _ _
        (hrt j' hj').2 (hP j' hj').2 hA0 κc (c.cell j') (c.V j' ω) (c.Φ j' ω)
        (hG j' ω hcj) (hA j' ω hcj) hts vlo hvlo0 hcap
      rw [← hEeq] at hok hc1
      have hjoin := trSetsProb_join E 𝔪 𝔟 ρ m g ℰ k hs hkm h𝔪0 hY ω j' (hrt j' hj').1 hok
      change TrCaps _ _ _ _ _ _ _
      rw [hjoin]
      exact hc1)
    (fun j' hj' hcap => by
      -- one stage: the drift (21.8) on the tests and the ratios (21.9)
      have hjN : j' < N := by omega
      have hlt : k j' < k (j' + 1) := hkm (Nat.lt_succ_self _)
      have hk01 : k 0 ≤ k j' := hkm.monotone (Nat.zero_le _)
      have hle : k (j' + 1) ≤ k j := hkm.monotone hj'
      have hrun : ∀ i, k j' ≤ i → i < k (j' + 1) → stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j' i =
          stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i := fun i h1 h2 =>
        stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hkm ω j' i h1 h2
      have hrpre := stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω j'
      have hin : ∀ i, k j' ≤ i → i ≤ k (j' + 1) →
          TrInputs (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j' i) 𝔪 𝔟 CP CI Cb ϑ := by
        intro i h1 h2
        rcases h2.lt_or_eq with h | h
        · rw [hrun i h1 h]; exact hdE i (hk01.trans h1) (h2.trans hle)
        · subst h; rw [hrpre]; exact hpE _ hj'
      have hdr := (hTp j' hjN).2.2 ω (hωT j' hj') hin
      have hmesh1 : g.mesh ≤ 𝔪⁻¹ := by
        refine (hmesh 1 (le_max_right _ _)).trans ?_
        rw [Real.rpow_neg_one]
        exact inv_anti₀ h𝔪0 (hl1.trans (le_self_pow₀ (h𝔪1.trans hl1) (by norm_num)))
      have hlen := hkL j' hjN
      have hra := hR 𝔪 𝔟 hm4 h𝔟 h𝔟2 hmb l (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j') (gridTime g)
        (k j') (k (j' + 1)) vlo hlt.le hvlo0
        (fun i _ _ => ⟨htm _ _ (Nat.le_succ i), (stb_step_le_mesh g i).trans hmesh1⟩)
        hlen.2
        (fun i h1 h2 => ⟨hin i h1 h2, rfl, by
          change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) =
            m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j')) * _
          unfold remVar
          rw [mul_assoc, mul_assoc, ← Real.exp_add]
          congr 3; ring, hβup _ (stb_time_nonneg g i)⟩)
        hdr (by rw [hrun _ le_rfl hlt]; exact hcap)
      refine ⟨fun i h1 h2 => ?_, ?_⟩
      · have := hra.1 i h1 h2.le
        rwa [hrun i h1 h2] at this
      · have := hra.2 (k (j' + 1)) hlt.le le_rfl (hL1.trans hlen.1)
        rwa [hrpre] at this)
    (fun j' hj' hcap => TrCaps.mono h𝔪1 (by linarith) (by linarith) (by linarith)
      (hdE _ (hkm.monotone (Nat.zero_le _)) (hkm.monotone hj')).2.1 hvlo0 (by norm_num) hcap)
  -- (21.2) from the caps
  refine ⟨fun i hi hi' => ?_, fun j' hj' => ?_⟩
  · exact hTS 𝔪 𝔟 hm6 h𝔟 h𝔟2 hmb l _ (hdE i hi hi') (hdβ i hi ▸ hβup _ (stb_time_nonneg g _)) vlo
      hvlo0 (hdβ i hi ▸ hβlo i (hkjN i hi')) (hbig.2 i hi hi')
  · exact hTS 𝔪 𝔟 hm6 h𝔟 h𝔟2 hmb l _ (hpE j' hj') (hβup _ (stb_time_nonneg g (k j'))) vlo hvlo0
      (hβlo _ (hkm.monotone (hj'.trans hj)))
      (TrCaps.mono h𝔪1 (by linarith) (by linarith) (by linarith) (hpE j' hj').2.1 hvlo0
        (by norm_num) (hbig.1 j' hj'))

end Anderson2D.PathWarm
