module

public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.ScalarStep
public import Anderson2D.Stage.Smooth
public import Anderson2D.Stage.Row
public import Anderson2D.Stage.ScTestsField
public import Anderson2D.Stage.StepTestsE
public import Anderson2D.Stage.RowTestsE
public import Anderson2D.Return.JumpRest
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Stage.PropAssemblyProb
public import Anderson2D.Stage.PropAssemblyPath
public import Anderson2D.Stage.PropAssemblyStart
public import Anderson2D.Stage.StartConj

/-!
# The assembly of Proposition 8

Proposition 8 [wa:prop] from the step units of §14, the scalar, smoothing and row pieces and the
joins of Proposition 9 [co:jump].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The scalar, smoothing and row pieces -/

section Pieces

/-- The scalar part of (14.2) [wa:ordinary] in the frame of one realization. -/
abbrev prop_OrdLine (t2 : Tier2) (t8 : Tier8) (c : Ctx) (Δ : ℝ) (d : RespData l) (s : ℝ) :
    Prop :=
  OrdScalar d (ref0 l c) ((ref0 l c).β / (ref0 l c).m) s c.mf c.𝔟 c.Λ (c.B s) t2.CP t8.C Δ

/-- The weight of (15.5) [co:weighted] at the rate `0` is one. -/
private theorem pas_setWeight_zero (d : RespData l) (bS R : ℝ) (I : Finset (Site l)) :
    setWeight d 0 bS R I = 1 := by
  simp [setWeight]

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A pathwise piece that reads the scalar part of (14.2) [wa:ordinary] and the active outputs of
the joins is a pathwise piece on the stopped bundle with the join outputs `JoinOK`. -/
private theorem pas_path_of_scalar {c : Ctx} {ρ : ℝ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {S S' : Set (GridSpace (Site l) n Ωs)} (hS : S ⊆ S')
    {T T' : ℕ → Set (GridSpace (Site l) n Ωs)} (hT : ∀ j, T j ⊆ T' j) {Ab : ℝ} {t2 : Tier2}
    {t4 : Tier4} {t6 : Tier6} {t8 : Tier8} {Δ : ℝ} {Fam : Set (Site l → ℝ)} {Mo : ℕ}
    (hq : 0 ≤ t6.aEnd * kwExp / (1600 * Ab)) {Line : RespData l → ℝ → Prop}
    (h : let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i =>
        stageDataE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω i
      let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j =>
        stagePreE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k ω j
      let Join : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω j =>
        JumpOk (Pre ω j) (ℰ j ω) (tStar c.𝔟) ∧ JumpActive (Pre ω j) (D ω (k j)) (c.𝔟 ^ (-bjExp)) ∧
        ∀ x, wNorm 4 (Pre ω j).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
            c.𝔟 ^ (-bjExp) * c.A (gridTime g (k j)) ∧
          wNorm 4 (D ω (k j)).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
            c.𝔟 ^ (-bjExp) * c.A (gridTime g (k j))
      ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N → ω ∈ S' →
        (∀ j' ≤ j, ω ∈ T' j') → (∀ j' ≤ j + 1, Join ω j') →
        (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
          (∀ i', k 0 ≤ i' → i' < i → prop_OrdLine t2 t8 c Δ (D ω i') (gridTime g i')) →
          (∀ j', k j' ≤ i → prop_OrdLine t2 t8 c Δ (Pre ω j') (gridTime g (k j'))) →
          Line (D ω i) (gridTime g i)) ∧
        ∀ j', 1 ≤ j' → j' ≤ j + 1 →
          (∀ i', k 0 ≤ i' → i' < k j' → prop_OrdLine t2 t8 c Δ (D ω i') (gridTime g i')) →
          (∀ j'' < j', prop_OrdLine t2 t8 c Δ (Pre ω j'') (gridTime g (k j''))) →
          Line (Pre ω j') (gridTime g (k j'))) :
    StepPathE c.E c.𝔪 c.𝔟 ρ c.mf g ℰ k N S T (JoinOK c.𝔟 Ab t6.aEnd t6.bS c.A c.s₀)
      (prop_Prov t2 t4 t6 t8 c Δ Fam Mo) (fun _ _ d s => Line d s) (fun _ _ d s => Line d s) := by
  intro ω j hj hω ht hjn
  have hO : ∀ {dF : RespData l} {sF : ℝ} {d : RespData l} {s : ℝ},
      prop_Prov t2 t4 t6 t8 c Δ Fam Mo dF sF d s → prop_OrdLine t2 t8 c Δ d s := fun h =>
    ((ordinary_split _ _ _ _ _ _ _ _ _ _ _ _).1 h.1).1
  obtain ⟨h1, h2⟩ := h ω j hj (hS hω) (fun j' hj' => hT j' (ht j' hj')) fun j' hj' => by
    obtain ⟨a1, a2⟩ := joinOK_join (hjn j' hj')
    refine ⟨a1, a2, fun x => ?_⟩
    obtain ⟨b1, b2⟩ := (hjn j' hj').2.2.2 0 le_rfl hq
    have c1 := b1.2.1 x
    have c2 := b2.2.1 x
    rw [pas_setWeight_zero, one_mulVec] at c1 c2
    exact ⟨c1, c2⟩
  exact ⟨fun i hi hi' hp hq => h1 i hi hi' (fun i' a b => hO (hp i' a b)) fun j' a => hO (hq j' a),
    fun j' hj' hj'' hp hq => h2 j' hj' hj'' (fun i' a b => hO (hp i' a b)) fun j' a => hO (hq j' a)⟩

end Pieces

/-- The scalar, smoothing and row steps of (14.2) [wa:ordinary] at the central frame as one pathwise
piece on the stopped bundle, for `C_P` above a constant of the frame and `B_*` above a constant of
`C_P`; the tests fail with probability at most `(3/4)𝔪^{−D_*}` given the past at the start of the
stage. -/
theorem prop_central_pieces (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ CP₁ : ℝ, 0 < CP₁ ∧ ∀ CP : ℝ, CP₁ ≤ CP → ∃ B₁ : ℝ, 0 < B₁ ∧
    ∀ (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6), 1 ≤ Ab →
      Step5 B₀ DS aρ CF Cc → t2.OK → t6.OK → t2.CP = CP → B₁ ≤ t2.Bs →
      AsmTail (centralFrame aE cg Cg) Ab B₀ CF t6.L₀s
        (prop_PathBody (centralFrame aE cg Cg) centralCaps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
          (fun 𝔪 => 3 * (𝔪 ^ (-DS) / 4))
          (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => prop_PieceLine t2 t8 c Δ dF sF d s)
          (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => prop_PieceLine t2 t8 c Δ dF sF d s)) := by
  obtain ⟨CP₁, hCP₁, hsm⟩ := smPathE'_holds aE cg Cg haE hcg hCg
  refine ⟨CP₁, hCP₁, fun CP hCP => ?_⟩
  have hCP0 : 0 < CP := hCP₁.trans_le hCP
  obtain ⟨B₁, hB₁, hrow⟩ := rowPathE'_holds aE cg Cg haE hcg hCg CP hCP0
  refine ⟨B₁, hB₁, ?_⟩
  rintro Ab B₀ DS aρ CF Cc Mo ⟨Ca, Bc, Bs, CP', Cpass⟩ t4 t6 hAb h5 h2 h6 rfl hBs
  obtain ⟨hCa, hBc, hBs0, -, -⟩ := h2
  obtain ⟨hB₀, hDS, haρ, -, -⟩ := h5
  simp only at hCP hCP0 hBs hCa hBc hBs0 hrow
  obtain ⟨jr, hrow⟩ := hrow Bs hBs B₀ DS Ab aρ hB₀ hDS hAb haρ
  refine ⟨jr, fun L₀ hL Cs jmax hCs hj => ?_⟩
  have hL1 : 1 ≤ L₀ := by
    have h1 : 2000 * Real.log 16 ≤ t6.L₀s := h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : Real.log 2 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have hq : 0 ≤ t6.aEnd * kwExp / (1600 * Ab) := by
    have h1 : 0 < t6.aEnd := h6.1.trans h6.2.1
    have h2 : (0 : ℝ) < kwExp := by norm_num [kwExp]
    positivity
  obtain ⟨C₁, v₁, hC₁, hv₁, hsc⟩ := scPathE'_holds aE cg Cg haE hcg hCg _ Bs hCP0 hBs0 B₀ DS Ab aρ
    hB₀ hDS hAb haρ Ca Cs Bc hCa hCs hBc jmax
  obtain ⟨C₂, v₂, hC₂, hv₂, hsm⟩ := hsm _ Bs hCP hBs0 B₀ DS Ab aρ hB₀ hDS hAb haρ Ca Cs Bc hCa hCs
    hBc jmax
  obtain ⟨C₃, v₃, hC₃, hv₃, hrow⟩ := hrow Ca Cs Bc hCa hCs hBc jmax hj
  refine ⟨max C₁ (max C₂ C₃), min v₁ (min v₂ v₃), lt_max_of_lt_left hC₁,
    lt_min hv₁ (lt_min hv₂ hv₃), fun C ϑ hok => ?_⟩
  obtain ⟨-, -, hC, hϑ, hϑ'⟩ := hok
  simp only [max_le_iff, le_min_iff] at hC hϑ hϑ'
  obtain ⟨A₁, m₁, hsc⟩ := hsc C ϑ hC.1 hϑ hϑ'.1 L₀ hL1
  obtain ⟨A₂, m₂, hsm⟩ := hsm C ϑ hC.2.1 hϑ hϑ'.2.1 L₀ hL1
  obtain ⟨A₃, m₃, hrow⟩ := hrow C ϑ hC.2.2 hϑ hϑ'.2.2 L₀ hL1
  obtain ⟨A₄, m₄, hT⟩ := prop_line_tests aE cg Cg haE hcg hCg _ Bs hCP0 hBs0 B₀ DS Ab aρ hB₀ hDS hAb
    haρ jr C ϑ (hC₁.trans_le hC.1) hϑ L₀ hL1
  have hU := centralFrame_meshMono aE cg Cg
  refine ⟨max (max A₁ A₂) (max A₃ A₄), max (max m₁ m₂) (max m₃ (max m₄ 1)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨h1, h2⟩, h3, h4, h𝔪1⟩ := h𝔪
  have hf₁ := hU _ _ _ _ _ _ _ l _ _ _ _ _ _
    ((le_max_left A₁ A₂).trans (le_max_left _ (max A₃ A₄))) hf
  have hf₂ := hU _ _ _ _ _ _ _ l _ _ _ _ _ _
    ((le_max_right A₁ A₂).trans (le_max_left _ (max A₃ A₄))) hf
  have hf₃ := hU _ _ _ _ _ _ _ l _ _ _ _ _ _
    ((le_max_left A₃ A₄).trans (le_max_right (max A₁ A₂) _)) hf
  have hf₄ := hU _ _ _ _ _ _ _ l _ _ _ _ _ _
    ((le_max_right A₃ A₄).trans (le_max_right (max A₁ A₂) _)) hf
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, -, f11⟩ := hf
  obtain ⟨T1, T2, T3⟩ := hT 𝔪 𝔟 h4 l E m n Ωs P g N k hf₄
    (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc) fun ℰ h => h.1
  have hr : 0 ≤ 𝔪 ^ (-DS) / 4 := div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
  refine ⟨_, (T1.inter hr (add_nonneg hr hr) (T2.inter hr hr T3)).mono (le_of_eq (by ring)), ?_⟩
  intro ℰ hℰ
  have p1 := hsc 𝔪 𝔟 h1 f1 f2 f3 l f4 f5 f6 E f7 m f8 f9 n Ωs P g hf₁.2.2.2.2.2.2.2.2.2.1 N k f11 ℰ
    hℰ.1.1 hℰ.1.2
  have p2 := hsm 𝔪 𝔟 h2 f1 f2 f3 l f4 f5 f6 E f7 m f8 f9 n Ωs P g hf₂.2.2.2.2.2.2.2.2.2.1 N k f11 ℰ
    hℰ.1.1 hℰ.1.2
  have p3 := hrow 𝔪 𝔟 h3 f1 f2 f3 l f4 f5 f6 E f7 m f8 f9 n Ωs P g hf₃.2.2.2.2.2.2.2.2.2.1 N k f11 ℰ
    hℰ.1.1 hℰ.1.2
  have hS : ∀ c : Ctx, prop_Start (centralFrame aE cg Cg) Ab B₀ DS aρ CF ⟨Ca, Bc, Bs, CP', Cpass⟩ t6
      ⟨Cs, jmax, C, ϑ⟩ 𝔪 𝔟 l E m n Ωs g k ↑Fam c ⊆
        startEvent' E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bc jmax m g (k 0) :=
    fun c ω hω => hω.1.1
  refine prop_asm_stepPath_and (pas_path_of_scalar
    (c := prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im))
    ((hS _).trans (startEvent'_sub _ _ _ _ _ _ _ _ _ _ _ _))
    (fun j => Set.inter_subset_left) hq p1) (prop_asm_stepPath_and (pas_path_of_scalar
    (c := prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) (hS _)
    (fun j => Set.inter_subset_right.trans Set.inter_subset_left) hq p2) (pas_path_of_scalar
    (c := prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps Bs 𝔪 𝔟 m.im)) (hS _)
    (fun j => Set.inter_subset_right.trans Set.inter_subset_right) hq p3))

/-! ### The joins and the frame of a realization -/

/-- The frame of a realization at large `𝔪`, and Proposition 9 [co:jump] at every join, as a tail:
`0 < 𝔪`, `1 < 𝔟`, `0 < Y ≤ 𝔪^{1/2}`, `s₀ < 31Λ`, the stage division, and the outputs `JoinOK` from
`JumpHyp`, the local Poincaré inequality, cells of the join geometry and allowed corrections. -/
private theorem pas_joins (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF aρ : ℝ)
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
private theorem pas_corrHyp {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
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

/-! ### Proposition 8 -/

/-- Proposition 8 [wa:prop] from the twelve step units: the units at the central frame, the scalar,
smoothing and row pieces and `jump_rest'` at the joins. -/
theorem stage_prop_of_units (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg)
    (h : Asm.Units) : StageProp'' aE cg Cg := by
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
  refine ⟨t4.Cm, t4.Cv, fun Mo B₀ DS aρ CF Cc h5 => ?_⟩
  obtain ⟨t6, h6, hr, -, hr', hL₁, hL₂, hun⟩ := h1 Mo B₀ DS aρ CF Cc h5
  have path := prop_asm_path hAb hU hOK.1 (by norm_num) hOK.2.1 hOK.2.2.2.2.1
    (prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2) h2 h4 h6 hr hcm hun
    (fun 𝔪 h1 => mul_nonneg (by norm_num) (div_nonneg (Real.rpow_nonneg (by linarith) _)
      (by norm_num))) (hpc Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h6 rfl le_rfl)
  have base := hbase Ab B₀ DS aρ CF Cc Mo _ t4 t6 hAb h5 h2 h4 h6 rfl hpass p4 hr' hL₁ hL₂
  have caps := prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2
  have joins := pas_joins aE cg Cg haE hAb B₀ CF aρ h5.2.2.2.2 h6 hCgp
  obtain ⟨jmax, H⟩ := AsmTail.and hU (AsmTail.and hU path base) (AsmTail.and hU caps joins)
  refine ⟨t6.aS, t6.aEnd, t6.bS, t6.L₀s, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1,
    fun L₀ hL₀ => ?_⟩
  -- the constants after `L₀`
  obtain ⟨Cs, As, ms, hCs, hprob⟩ := hprob B₀ DS Ab aρ h5.1 h5.2.1 hAb h5.2.2.1 jmax
  obtain ⟨C, ϑ, hC, hϑ, H⟩ := H L₀ hL₀ Cs jmax hCs le_rfl
  obtain ⟨Ag, 𝔪₀, H⟩ := H C ϑ ⟨hCs, le_rfl, le_rfl, hϑ, le_rfl⟩
  refine ⟨Cs, jmax, C, ϑ, max Ag As, hCs, hC, hϑ, fun _ _ => ⟨max 𝔪₀ ms, ?_⟩⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hFam κ
  obtain ⟨⟨⟨T, hT, hpath⟩, hstart⟩, ⟨hcaps, -⟩, ⟨h𝔪0, h𝔟, hY, hYm, hs31, hdiv⟩, hjoin⟩ :=
    H 𝔪 𝔟 (le_of_max_le_left h𝔪) l E m n Ωs P g N k
      (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_left _ _) hf) Fam hFam
  obtain ⟨hpS, hmS⟩ := hprob 𝔪 𝔟 (le_of_max_le_right h𝔪) l E m n Ωs P g N k L₀
    (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_right _ _) hf)
  obtain ⟨hk, -, ht0, htN, -⟩ := hdiv
  intro ρ Δ s₀ Λ A B d₀ c₀ Good GoodPre Term Start GoodSet
  refine ⟨fun c j => T (stageCorrE' c) j, testCausal'_of_E hT.1, fun c hΦ hV hall hgeom => ?_⟩
  intro Pass
  have hℰ : CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc (stageCorrE' c) :=
    pas_corrHyp h𝔪0 h𝔟 hY hYm c hΦ hV hall hgeom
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
  have hG : ∀ j < N, ∀ ω ∈ Start, (∀ j' ≤ j, ω ∈ T (stageCorrE' c) j') → ω ∈ GoodSet c j := by
    intro j hj ω hω htest
    have hh := hist (j + 1) hj ω hω fun j' hj' => htest j' (Nat.lt_succ_iff.1 hj')
    refine ⟨fun i hi hi' => ?_, (hh.pre (j + 1) le_rfl).1, ⟨hgood (hh.pre (j + 1) le_rfl).2,
      (hh.incoming (j + 1) (by omega) le_rfl).1⟩, fun hN => ?_⟩
    · have h1 := hh.node (by omega) i ((hk.monotone (Nat.zero_le j)).trans hi) hi'
      exact ⟨h1.1, hgood h1.2⟩
    · have h1 := hh.term (by omega) (by rw [hN, htN]; exact le_rfl)
      rw [hN] at h1
      exact h1
  obtain ⟨q1, q2, q3, -, q5⟩ := prop_stage_sets hk hmS (hT.2 _ hℰ).1 (hT.2 _ hℰ).2 hG
  have h𝔪1 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  refine ⟨hpS, (hT.2 _ hℰ).1, q1, q2, q3, fun j hj => stb_jfb_le (by linarith) (q5 j hj),
    fun j hj ω hω => ?_, fun ω hω => ⟨?_, trivial⟩⟩
  · obtain ⟨hωS, htest⟩ := (prop_reached_iff hG hj ω).1 hω
    have hh := hist j hj ω hωS htest
    obtain ⟨-, b2, b3⟩ := hstart ω hωS
    obtain ⟨-, -, -, -, b6, b7⟩ := b3 κ c (hgeom 0 ω (Nat.zero_le N)) (hall 0 ω (Nat.zero_le N))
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
  · obtain ⟨hωS, htest⟩ := (prop_reached_iff hG le_rfl ω).1 hω
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | h0
      · rw [ht0] at htN
        have hs0 : 0 ≤ dExp * Real.log 𝔟 :=
          mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟.le)
        linarith
      · exact h0
    exact (hist N le_rfl ω hωS htest).term hN (by rw [htN]; exact le_rfl)

end Anderson2D.Stage
