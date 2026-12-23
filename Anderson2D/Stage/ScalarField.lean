module

public import Anderson2D.Stage.ScalarOrd
public import Anderson2D.Stage.ScTestsField

/-!
# The field and form lines of the scalar step

The scalar step of (14.2) [wa:ordinary] split by its lines: the field line
`‖ν − m/Y‖_∞ ≤ Δ`, the two form lines `(1 ∓ Δ)𝓛̄_s` and the analytic line `‖Q‖ ≤ 𝔟^{−d/10⁴}`,
each in the frame of the scalar path piece; the field and the form lines along a stage with its
joins; and the size `V = (4/c_g + 1)l²` of the node premises in the window, from
`U₀ ≼ (2/c_g)l²`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The field line of (14.2) [wa:ordinary]: `‖ν − m/Y‖_∞ ≤ Δ`. -/
def ScFieldLine (d _d₀ : RespData l) (_c₀ _s : ℝ) (m : ℂ) (_𝔟 Δ : ℝ) : Prop :=
  ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ

/-- The two form lines of (14.2) [wa:ordinary]: `(1 − Δ)𝓛̄_s ≼ 𝓛 ≼ (1 + Δ)𝓛̄_s`. -/
def ScFormLines (d d₀ : RespData l) (c₀ s : ℝ) (_m : ℂ) (_𝔟 Δ : ℝ) : Prop :=
  LoewnerLe ((1 - Δ) • refL d₀.Lap c₀ s) d.Lap ∧ LoewnerLe d.Lap ((1 + Δ) • refL d₀.Lap c₀ s)

/-- The analytic line of (14.2) [wa:ordinary]: `‖Q‖ ≤ 𝔟^{−d/10⁴}`. -/
def ScQLine (d _d₀ : RespData l) (_c₀ _s : ℝ) (_m : ℂ) (𝔟 _Δ : ℝ) : Prop :=
  OpNormLe (analyticQ d.G d.β) (𝔟 ^ (-(dExp / 10000)))

/-- The lines of the scalar step are the field line, the form lines and the analytic line. -/
theorem scalarLines_split (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Δ : ℝ) :
    ScalarLines d d₀ c₀ s m 𝔟 Δ ↔
      ScFieldLine d d₀ c₀ s m 𝔟 Δ ∧ ScFormLines d d₀ c₀ s m 𝔟 Δ ∧ ScQLine d d₀ c₀ s m 𝔟 Δ :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, ⟨b, c⟩, d⟩, fun ⟨a, ⟨b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

/-- The frame of the scalar path piece with the tests `scTestsE'` for a family `Line` of lines:
on the start event, the tests and the joins, `Line` at every node and at every incoming state of
the prefix, given the ordinary condition before it. -/
def ScLineStmtE
    (Line : ∀ (l : ℕ) [NeZero l], RespData l → RespData l → ℝ → ℝ → ℂ → ℝ → ℝ → Prop)
    (aE cg Cg : ℝ) : Prop :=
    0 < aE → 0 < cg → 0 < Cg →
    ∀ CP Bs : ℝ, 0 < CP → 0 < Bs →
    ∀ B₀ DS Ab aρ : ℝ, 31 ≤ B₀ → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ Ca Cs Bc : ℝ, 0 < Ca → 0 < Cs → 0 < Bc → ∀ jmax : ℕ,
    ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, C₀ ≤ C → 0 < ϑ → ϑ ≤ ϑ₀ →
    ∀ L₀ : ℝ, 1 ≤ L₀ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    (∀ j ω, (ℰ j ω).IsSymm) → (∀ j, Measurable[gridPast (k j)] (ℰ j)) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let Δ := C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
    let s₀ := dExp * Real.log 𝔟
    let K := 𝔪 / m.im
    let A := capA K 𝔟 s₀
    let B := capB Bs K 𝔟 s₀
    let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d₀.β / d₀.m
    let ξ := 𝔟 ^ (-bjExp)
    let Ord : RespData l → ℝ → Prop := fun d s =>
      OrdScalar d d₀ c₀ s m 𝔟 (Real.log 𝔪) (B s) CP C Δ
    let D : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i
    let Pre : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω j => stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j
    let Join : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω j =>
      JumpOk (Pre ω j) (ℰ j ω) (tStar 𝔟) ∧ JumpActive (Pre ω j) (D ω (k j)) ξ ∧
      ∀ x, wNorm 4 (Pre ω j).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j)) ∧
        wNorm 4 (D ω (k j)).mass (colY (D ω (k j)) x - colY (Pre ω j) x) ≤
          ξ * A (gridTime g (k j))
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), j < N →
      ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0) →
      (∀ j' ≤ j, ω ∈ scTestsE' E 𝔪 𝔟 aρ CP Bs C ϑ L₀ m g k ℰ j') → (∀ j' ≤ j + 1, Join ω j') →
      (∀ i, k 0 ≤ i → i ≤ k (j + 1) →
        (∀ i', k 0 ≤ i' → i' < i → Ord (D ω i') (gridTime g i')) →
        (∀ j', k j' ≤ i → Ord (Pre ω j') (gridTime g (k j'))) →
        Line l (D ω i) d₀ c₀ (gridTime g i) m 𝔟 Δ) ∧
      ∀ j', 1 ≤ j' → j' ≤ j + 1 →
        (∀ i', k 0 ≤ i' → i' < k j' → Ord (D ω i') (gridTime g i')) →
        (∀ j'' < j', Ord (Pre ω j'') (gridTime g (k j''))) →
        Line l (Pre ω j') d₀ c₀ (gridTime g (k j')) m 𝔟 Δ

/-- The frame is monotone in the family of lines. -/
theorem scLine_mono
    {L₁ L₂ : ∀ (l : ℕ) [NeZero l], RespData l → RespData l → ℝ → ℝ → ℂ → ℝ → ℝ → Prop}
    (aE cg Cg : ℝ)
    (h : ∀ (l : ℕ) [NeZero l] (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Δ : ℝ),
      L₁ l d d₀ c₀ s m 𝔟 Δ → L₂ l d d₀ c₀ s m 𝔟 Δ) :
    ScLineStmtE L₁ aE cg Cg → ScLineStmtE L₂ aE cg Cg := by
  intro H haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb haρ Ca Cs Bc hCa hCs hBc jmax
  obtain ⟨C₀, ϑ₀, hC₀, hϑ₀, H1⟩ :=
    H haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb haρ Ca Cs Bc hCa hCs hBc jmax
  refine ⟨C₀, ϑ₀, hC₀, hϑ₀, fun C ϑ hC hϑ hϑle L₀ hL₀ => ?_⟩
  obtain ⟨Ag, 𝔪₀, H2⟩ := H1 C ϑ hC hϑ hϑle L₀ hL₀
  refine ⟨Ag, 𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ hl hl32 hlB E hE m hm hgap n Ωs _ P _ g hmesh N k hk ℰ hs hmeas
    ρ Δ s₀ K A B d₀ c₀ ξ Ord D Pre Join ω j hj hst hts hjn
  obtain ⟨h1, h2⟩ := H2 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l hl hl32 hlB E hE m hm hgap n Ωs P g hmesh N k hk
    ℰ hs hmeas ω j hj hst hts hjn
  exact ⟨fun i a b c e => h _ _ _ _ _ _ _ _ (h1 i a b c e),
    fun j' a b c e => h _ _ _ _ _ _ _ _ (h2 j' a b c e)⟩

/-- Two families of lines in the frame give their conjunction. -/
theorem scLine_and
    {L₁ L₂ : ∀ (l : ℕ) [NeZero l], RespData l → RespData l → ℝ → ℝ → ℂ → ℝ → ℝ → Prop}
    (aE cg Cg : ℝ) :
    ScLineStmtE L₁ aE cg Cg → ScLineStmtE L₂ aE cg Cg →
    ScLineStmtE (fun l (_ : NeZero l) d d₀ c₀ s m 𝔟 Δ =>
      L₁ l d d₀ c₀ s m 𝔟 Δ ∧ L₂ l d d₀ c₀ s m 𝔟 Δ) aE cg Cg := by
  intro H H' haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb haρ Ca Cs Bc hCa hCs hBc jmax
  obtain ⟨C₀, ϑ₀, hC₀, hϑ₀, H1⟩ :=
    H haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb haρ Ca Cs Bc hCa hCs hBc jmax
  obtain ⟨C₀', ϑ₀', -, hϑ₀', H1'⟩ :=
    H' haE hcg hCg CP Bs hCP hBs B₀ DS Ab aρ hB₀ hDS hAb haρ Ca Cs Bc hCa hCs hBc jmax
  refine ⟨max C₀ C₀', min ϑ₀ ϑ₀', lt_of_lt_of_le hC₀ (le_max_left _ _), lt_min hϑ₀ hϑ₀',
    fun C ϑ hC hϑ hϑle L₀ hL₀ => ?_⟩
  obtain ⟨Ag, 𝔪₀, H2⟩ := H1 C ϑ ((le_max_left _ _).trans hC) hϑ (hϑle.trans (min_le_left _ _))
    L₀ hL₀
  obtain ⟨Ag', 𝔪₀', H2'⟩ := H1' C ϑ ((le_max_right _ _).trans hC) hϑ
    (hϑle.trans (min_le_right _ _)) L₀ hL₀
  refine ⟨max Ag Ag', max 𝔪₀ 𝔪₀', ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ hl hl32 hlB E hE m hm hgap n Ωs _ P _ g hmesh N k hk ℰ hs hmeas
    ρ Δ s₀ K A B d₀ c₀ ξ Ord D Pre Join ω j hj hst hts hjn
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hm1 : g.MeshCond ((l : ℝ) ^ 2) Ag :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_left _ _)))
  have hm2 : g.MeshCond ((l : ℝ) ^ 2) Ag' :=
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_right _ _)))
  obtain ⟨h1, h2⟩ := H2 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 l hl hl32 hlB E hE m hm
    hgap n Ωs P g hm1 N k hk ℰ hs hmeas ω j hj hst hts hjn
  obtain ⟨h1', h2'⟩ := H2' 𝔪 𝔟 ((le_max_right _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 l hl hl32 hlB E hE m hm
    hgap n Ωs P g hm2 N k hk ℰ hs hmeas ω j hj hst hts hjn
  exact ⟨fun i a b c e => ⟨h1 i a b c e, h1' i a b c e⟩,
    fun j' a b c e => ⟨h2 j' a b c e, h2' j' a b c e⟩⟩

/-- The scalar path piece is the frame for the lines of the scalar step. -/
theorem scPathE'_iff (aE cg Cg : ℝ) :
    ScPathStmtE' aE cg Cg ↔ ScLineStmtE (@ScalarLines) aE cg Cg :=
  Iff.rfl

/-! ### The size of the node premises in the window -/

/-- The size of the node premises in the window: with `V = (4/c_g + 1)l²`, `U₀ ≼ (2/c_g)l²`,
`2((2/c_g)l² + c₀⁻¹(e^s − 1)) ≤ V` and `(γe^{−s})⁻¹ ≤ V` on `0 ≤ s ≤ 60 log 𝔪`, the field cap,
the two-sided bounds of `γ`, `Y` and `l²` by `V`, and `(l²)^{−a_ρ} ≤ (3/4000)V^{−18}` for
`a_ρ ≥ 19`. -/
theorem scV_window (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    let V := (4 / cg + 1) * (l : ℝ) ^ 2
    let d₀ := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let c₀ := d₀.β / d₀.m
    LoewnerLe (refU d₀.Lap c₀ 0) ((2 * (l : ℝ) ^ 2 / cg) • (1 : Matrix (Site l) (Site l) ℝ)) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
        2 * (2 * (l : ℝ) ^ 2 / cg + c₀⁻¹ * (Real.exp s - 1)) ≤ V ∧
          (remVar (1 / 𝔪) s)⁻¹ ≤ V) ∧
      ‖m‖ + m.im / 2 + 2 / m.im ≤ V ∧
      V⁻¹ ≤ 1 / 𝔪 ∧ 1 / 𝔪 ≤ V ∧ V⁻¹ ≤ m.im ∧ m.im ≤ V ∧ (l : ℝ) ^ 2 ≤ V ∧
      ∀ aρ : ℝ, 19 ≤ aρ → ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := by
  obtain ⟨𝔪U, -, hU⟩ := refU_window_l2 aE cg Cg haE hcg
  obtain ⟨𝔪e, -, henv⟩ := stb_env aE haE
  set K : ℝ := 4 / cg + 1 with hK
  have hK1 : 1 ≤ K := by
    rw [hK]; linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hcg]
  have hK0 : 0 < K := by linarith
  refine ⟨max (max 𝔪U 𝔪e) (max 2048 (4000 / 3 * K ^ 18)), ?_, ?_⟩
  · exact le_trans (by norm_num : (1 : ℝ) ≤ 2048) ((le_max_left _ _).trans (le_max_right _ _))
  intro 𝔪 h𝔪 l _ hl E hE m hm hgapR V d₀ c₀
  have h2048 : 2048 ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪K : 4000 / 3 * K ^ 18 ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 h13 le_rfl m hm
  have hU0 : LoewnerLe (refU d₀.Lap c₀ 0)
      ((2 * (l : ℝ) ^ 2 / cg) • (1 : Matrix (Site l) (Site l) ℝ)) :=
    hU 𝔪 ((le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)) l hl4 E hE m hm hgap
  obtain ⟨hY8, hYm, -, hre⟩ := henv 𝔪 ((le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)) l
    hl4 E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hl64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 := h𝔪64.trans hl64
  have hlV : (l : ℝ) ^ 2 ≤ V := le_mul_of_one_le_left (sq_nonneg _) hK1
  have h𝔪V : 𝔪 ≤ V := hl2.trans hlV
  have hV0 : 0 < V := lt_of_lt_of_le h𝔪0 h𝔪V
  have hc₀ : c₀ = m.im ^ 3 / 𝔪 ^ 2 := by
    simp only [c₀, d₀, clData, remVar, neg_zero, Real.exp_zero]
    field_simp
  have hc0 : 0 < c₀ := by rw [hc₀]; positivity
  have hcinv : c₀⁻¹ ≤ 512 * 𝔪 ^ 2 := by
    rw [hc₀, inv_div, div_le_iff₀ (by positivity)]
    have h1 : (1 / 8 : ℝ) ^ 3 ≤ m.im ^ 3 := pow_le_pow_left₀ (by norm_num) hY8 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 512 * 𝔪 ^ 2 by positivity)
    nlinarith
  refine ⟨hU0, fun s hs0 hs => ?_, ?_, ?_, ?_, ?_, ?_, hlV, fun aρ haρ => ?_⟩
  · have hes : Real.exp s ≤ 𝔪 ^ 60 := by
      calc Real.exp s ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
        _ = 𝔪 ^ 60 := by
            rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
              Real.exp_log (pow_pos h𝔪0 _)]
    have he1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
    have h62 : c₀⁻¹ * (Real.exp s - 1) ≤ (l : ℝ) ^ 2 / 2 := by
      have h1 : c₀⁻¹ * (Real.exp s - 1) ≤ 512 * 𝔪 ^ 2 * 𝔪 ^ 60 :=
        mul_le_mul hcinv (by linarith) (by linarith) (by positivity)
      have h2 : 1024 ≤ 𝔪 ^ 2 := by nlinarith
      have h3 : 1024 * 𝔪 ^ 62 ≤ 𝔪 ^ 64 := by
        have := mul_le_mul_of_nonneg_right h2 (pow_nonneg h𝔪0.le 62)
        calc 1024 * 𝔪 ^ 62 ≤ 𝔪 ^ 2 * 𝔪 ^ 62 := this
          _ = 𝔪 ^ 64 := by ring
      have e : 512 * 𝔪 ^ 2 * 𝔪 ^ 60 = 512 * 𝔪 ^ 62 := by ring
      linarith
    constructor
    · have e : V = 2 * (2 * (l : ℝ) ^ 2 / cg) + 2 * ((l : ℝ) ^ 2 / 2) := by
        simp only [V, hK]; ring
      rw [e]; linarith
    · have e : (remVar (1 / 𝔪) s)⁻¹ = 𝔪 * Real.exp s := by
        rw [remVar, mul_inv, Real.exp_neg, inv_inv, one_div, inv_inv]
      rw [e]
      have h1 : 𝔪 * Real.exp s ≤ 𝔪 * 𝔪 ^ 60 := mul_le_mul_of_nonneg_left hes h𝔪0.le
      have h2 : 𝔪 * 𝔪 ^ 60 ≤ 𝔪 ^ 64 := by
        rw [← pow_succ']; exact pow_le_pow_right₀ h𝔪1 (by norm_num)
      linarith
  · have h1 : ‖m‖ ≤ 1 / 2 + 𝔪 := by
      refine (Complex.norm_le_abs_re_add_abs_im m).trans ?_
      rw [abs_of_pos hY0]; linarith
    have h2 : 2 / m.im ≤ 16 := by
      rw [div_le_iff₀ hY0]; linarith
    have h3 : 3 * 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
    have h4 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    linarith
  · rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le h𝔪0 h𝔪V
  · calc 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
      _ ≤ V := h𝔪1.trans h𝔪V
  · have h8 : V⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact h8.trans hY8
  · exact hYm.trans h𝔪V
  · have hL1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans hl2
    have hL0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
    have h1 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ ((l : ℝ) ^ 2) ^ (-19 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : ((l : ℝ) ^ 2) ^ (-19 : ℝ) = ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ((l : ℝ) ^ 2)⁻¹ := by
      rw [show (-19 : ℝ) = -18 + (-1) by norm_num, Real.rpow_add hL0, Real.rpow_neg_one]
    have h3 : V ^ (-18 : ℝ) = (K ^ 18)⁻¹ * ((l : ℝ) ^ 2) ^ (-18 : ℝ) := by
      rw [show V = K * (l : ℝ) ^ 2 from rfl, Real.mul_rpow hK0.le hL0.le, Real.rpow_neg hK0.le]
      norm_num
    have h4 : ((l : ℝ) ^ 2)⁻¹ ≤ 3 / 4000 * (K ^ 18)⁻¹ := by
      have h5 : 4000 / 3 * K ^ 18 ≤ (l : ℝ) ^ 2 := h𝔪K.trans hl2
      have h6 := inv_anti₀ (by positivity) h5
      rw [mul_inv] at h6
      norm_num at h6 ⊢
      exact h6
    refine h1.trans ?_
    rw [h2, h3]
    have h7 : 0 ≤ ((l : ℝ) ^ 2) ^ (-18 : ℝ) := Real.rpow_nonneg hL0.le _
    calc ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ((l : ℝ) ^ 2)⁻¹ ≤
        ((l : ℝ) ^ 2) ^ (-18 : ℝ) * (3 / 4000 * (K ^ 18)⁻¹) := mul_le_mul_of_nonneg_left h4 h7
      _ = _ := by ring

/-! ### Forms of Laplacians and of their inverses on the range of `Π₀` -/

/-- A vector is the sum of its parts in the ranges of `Π` and `Π₀`. -/
private theorem sf_split (f : Site l → ℝ) : constProj *ᵥ f + offConst *ᵥ f = f := by
  rw [← add_mulVec, offConst, add_sub_cancel, one_mulVec]

/-- The square of a real vector is nonnegative. -/
private theorem sf_sq_nonneg (w : Site l → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The form of a symmetric idempotent is the square of its range. -/
private theorem sf_proj_form {P : Matrix (Site l) (Site l) ℝ} (hT : Pᵀ = P) (hI : P * P = P)
    (f : Site l → ℝ) : f ⬝ᵥ (P *ᵥ f) = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by
  calc f ⬝ᵥ (P *ᵥ f) = f ⬝ᵥ (P *ᵥ (P *ᵥ f)) := by rw [mulVec_mulVec, hI]
    _ = (f ᵥ* P) ⬝ᵥ (P *ᵥ f) := dotProduct_mulVec _ _ _
    _ = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) := by rw [← mulVec_transpose, hT]

/-- A gap `cΠ₀ ≼ L` with `c > 0` makes `L + Π` invertible. -/
private theorem sf_gap_unit {L : Matrix (Site l) (Site l) ℝ} {c : ℝ} (hc : 0 < c)
    (h : LoewnerLe (c • offConst) L) : IsUnit (L + constProj).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨hPP, hPT, -, -, hOO, hOT⟩ := stb_proj (l := l)
  have h1 : v ⬝ᵥ (L *ᵥ v) + v ⬝ᵥ (constProj *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hv, dotProduct_zero]
  have h2 := h v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  rw [sf_proj_form hPT hPP] at h1
  rw [sf_proj_form hOT hOO] at h2
  have h3 := sf_sq_nonneg (constProj *ᵥ v)
  have h4 := sf_sq_nonneg (offConst *ᵥ v)
  have h5 : c * ((offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v)) ≤ 0 := by linarith
  have h6 : (offConst *ᵥ v) ⬝ᵥ (offConst *ᵥ v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h5 hc) h4
  have h7 : (constProj *ᵥ v) ⬝ᵥ (constProj *ᵥ v) = 0 := by
    have := mul_nonneg hc.le h4
    linarith
  rw [dotProduct_self_eq_zero] at h6 h7
  exact hv0 (by rw [← sf_split v, h6, h7, add_zero])

/-- The inverse on the range of `Π₀` of a Laplacian is nonnegative. -/
private theorem sf_inv_nonneg {L : Matrix (Site l) (Site l) ℝ} (hT : Lᵀ = L)
    (hP : L * constProj = 0) (hdet : IsUnit (L + constProj).det) (h0 : LoewnerLe 0 L) :
    LoewnerLe 0 (offConstInv L) := by
  intro f
  obtain ⟨hKP, -, hKL, hKT⟩ := stb_K hT hP hdet
  rw [Matrix.zero_mulVec, dotProduct_zero]
  have e : f ⬝ᵥ (offConstInv L *ᵥ f) =
      (offConstInv L *ᵥ f) ⬝ᵥ (L *ᵥ (offConstInv L *ᵥ f)) := by
    have h1 : offConstInv L * L * offConstInv L = offConstInv L := by
      rw [hKL, offConst, Matrix.sub_mul, Matrix.one_mul, stb_PX hKT hKP, sub_zero]
    conv_lhs => rw [← h1]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hKT]
  rw [e]
  have h := h0 (offConstInv L *ᵥ f)
  rwa [Matrix.zero_mulVec, dotProduct_zero] at h

/-- A nonnegative multiple of a nonnegative matrix is nonnegative. -/
private theorem sf_smul_nonneg {A : Matrix (Site l) (Site l) ℝ} (h : LoewnerLe 0 A) {t : ℝ}
    (ht : 0 ≤ t) : LoewnerLe 0 (t • A) := fun f => by
  have h1 := h f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h1 ⊢
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg ht h1

/-- The form bound of a relative change `(1 ∓ ξ)L_P ≼ L_D` of a Laplacian for the inverses:
`|f·(𝒦_D − 𝒦_P)f| ≤ 2ξ f·𝒦_P f`. -/
private theorem sf_jump_forms {LP LD : Matrix (Site l) (Site l) ℝ} (hPT : LPᵀ = LP)
    (hPP : LP * constProj = 0) (hPdet : IsUnit (LP + constProj).det) (hP0 : LoewnerLe 0 LP)
    (hDT : LDᵀ = LD) (hDP : LD * constProj = 0) (hD0 : LoewnerLe 0 LD)
    (hDdet : IsUnit (LD + constProj).det) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 2)
    (hlo : LoewnerLe ((1 - ξ) • LP) LD) (hhi : LoewnerLe LD ((1 + ξ) • LP)) (f : Site l → ℝ) :
    |f ⬝ᵥ (offConstInv LD *ᵥ f) - f ⬝ᵥ (offConstInv LP *ᵥ f)| ≤
      2 * ξ * (f ⬝ᵥ (offConstInv LP *ᵥ f)) := by
  have h1ξ : 0 < 1 - ξ := by linarith
  have h2ξ : 0 < 1 + ξ := by linarith
  have hK0 := sf_inv_nonneg hPT hPP hPdet hP0 f
  rw [Matrix.zero_mulVec, dotProduct_zero] at hK0
  have hsm : ∀ t : ℝ, (t • LP)ᵀ = t • LP ∧ (t • LP) * constProj = 0 := fun t =>
    ⟨by rw [transpose_smul, hPT], by rw [Matrix.smul_mul, hPP, smul_zero]⟩
  have a := loewner_offConstInv_anti (hsm (1 - ξ)).1 hDT (sf_smul_nonneg hP0 h1ξ.le)
    (hsm (1 - ξ)).2 hDP (stb_offInv hPT hPP hPdet h1ξ.ne').2.1 hlo f
  have b := loewner_offConstInv_anti hDT (hsm (1 + ξ)).1 hD0 hDP (hsm (1 + ξ)).2 hDdet hhi f
  rw [(stb_offInv hPT hPP hPdet h1ξ.ne').1, smul_mulVec, dotProduct_smul, smul_eq_mul] at a
  rw [(stb_offInv hPT hPP hPdet h2ξ.ne').1, smul_mulVec, dotProduct_smul, smul_eq_mul] at b
  set q := f ⬝ᵥ (offConstInv LP *ᵥ f)
  set r := f ⬝ᵥ (offConstInv LD *ᵥ f)
  have a' : (1 - ξ) * r ≤ q := by
    rw [inv_mul_eq_div, le_div_iff₀ h1ξ] at a; linarith
  have b' : q ≤ (1 + ξ) * r := by
    rw [inv_mul_eq_div, div_le_iff₀ h2ξ] at b; linarith
  have r2 : r ≤ 2 * q := by
    rcases le_or_gt r 0 with h | h
    · linarith
    · nlinarith
  have e1 := mul_le_mul_of_nonneg_left r2 hξ0
  rw [abs_le]
  constructor <;> linarith

/-- The two form lines from the form bound of the inverses: for a Laplacian `L` and the reference
`U`, `|f·(𝒦 − U)f| ≤ η f·Uf` with `η(1 + Δ) ≤ Δ` gives `(1 − Δ)Ū ≼ L ≼ (1 + Δ)Ū` for
`Ū = offConstInv U` and `𝒦 = offConstInv L`. -/
private theorem sf_forms_of_bound {U L : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hU0 : LoewnerLe 0 U) (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det)
    (hLT : Lᵀ = L) (hLP : L * constProj = 0) {η Δ : ℝ} (hη : 0 ≤ η) (hΔ : 0 ≤ Δ)
    (hηΔ : η * (1 + Δ) ≤ Δ)
    (h : ∀ f : Site l → ℝ, |f ⬝ᵥ (offConstInv L *ᵥ f) - f ⬝ᵥ (U *ᵥ f)| ≤
      η * (f ⬝ᵥ (U *ᵥ f))) :
    LoewnerLe ((1 - Δ) • offConstInv U) L ∧ LoewnerLe L ((1 + Δ) • offConstInv U) := by
  have hη1 : η < 1 := by nlinarith
  have hdet : IsUnit (L + constProj).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hK : offConstInv L = -constProj := by
      rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; exact not_isUnit_zero),
        zero_sub]
    have h2 : constProj *ᵥ (fun _ : Site l => (1 : ℝ)) = fun _ => 1 := by
      have hc : (Fintype.card (Site l) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      funext x
      simp only [constProj, mulVec, dotProduct, of_apply, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc
    have h1 : U *ᵥ (fun _ : Site l => (1 : ℝ)) = 0 := by
      rw [← h2, mulVec_mulVec, hUP, zero_mulVec]
    have h3 := h (fun _ => 1)
    rw [hK, h1, dotProduct_zero, mul_zero, sub_zero, neg_mulVec, h2, dotProduct_neg,
      abs_neg] at h3
    have e : (fun _ : Site l => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = (Fintype.card (Site l) : ℝ) := by
      simp [dotProduct]
    rw [e, abs_of_nonneg (Nat.cast_nonneg _)] at h3
    have : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hdet
  obtain ⟨-, -, hKK, hKdet⟩ := stb_offInv hLT hLP hdet one_ne_zero
  have hU1 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (U *ᵥ f) := fun f => by
    have := hU0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have hK0 : LoewnerLe 0 (offConstInv L) := fun f => by
    rw [Matrix.zero_mulVec, dotProduct_zero]
    have h1 := (abs_le.1 (h f)).1
    have h2 := mul_le_mul_of_nonneg_right hη1.le (hU1 f)
    linarith
  have h1η : 0 < 1 - η := by linarith
  have h2η : 0 < 1 + η := by linarith
  have hsm : ∀ t : ℝ, (t • U)ᵀ = t • U ∧ (t • U) * constProj = 0 := fun t =>
    ⟨by rw [transpose_smul, hUT], by rw [Matrix.smul_mul, hUP, smul_zero]⟩
  have a : LoewnerLe ((1 - η) • U) (offConstInv L) := fun f => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := (abs_le.1 (h f)).1
    linarith
  have b : LoewnerLe (offConstInv L) ((1 + η) • U) := fun f => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 := (abs_le.1 (h f)).2
    linarith
  have a' := loewner_offConstInv_anti (hsm (1 - η)).1 hKT (sf_smul_nonneg hU0 h1η.le)
    (hsm (1 - η)).2 hKP (stb_offInv hUT hUP hUdet h1η.ne').2.1 a
  have b' := loewner_offConstInv_anti hKT (hsm (1 + η)).1 hK0 hKP (hsm (1 + η)).2 hKdet b
  rw [hKK, (stb_offInv hUT hUP hUdet h1η.ne').1] at a'
  rw [hKK, (stb_offInv hUT hUP hUdet h2η.ne').1] at b'
  have hUb : LoewnerLe 0 (offConstInv U) := sf_inv_nonneg hUT hUP hUdet hU0
  have hq : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (offConstInv U *ᵥ f) := fun f => by
    have := hUb f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  refine ⟨fun f => ?_, fun f => ?_⟩
  · have h1 := b' f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hq f)) h1
    rw [inv_eq_one_div, le_div_iff₀ h2η]
    nlinarith
  · have h1 := a' f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hq f))
    rw [inv_eq_one_div, div_le_iff₀ h1η]
    nlinarith

/-- A matrix killing constants on both sides has the form of its compression to the range of
`Π₀`, and there the form is bounded by the entries: `|f·Mf| ≤ t |V| f·Π₀f`. -/
private theorem sf_entry_form {M : Matrix (Site l) (Site l) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hR : M * constProj = 0) (hL : constProj * M = 0) (hM : ∀ a b, |M a b| ≤ t)
    (f : Site l → ℝ) :
    |f ⬝ᵥ (M *ᵥ f)| ≤ (Fintype.card (Site l) : ℝ) * t * (f ⬝ᵥ (offConst *ᵥ f)) := by
  obtain ⟨-, -, -, -, hOO, hOT⟩ := stb_proj (l := l)
  set g := offConst *ᵥ f with hg
  have e : f ⬝ᵥ (M *ᵥ f) = g ⬝ᵥ (M *ᵥ g) := by
    have h1 : offConstᵀ * M * offConst = M := by
      rw [hOT, offConst, Matrix.sub_mul, Matrix.one_mul, hL, sub_zero, Matrix.mul_sub,
        Matrix.mul_one, hR, sub_zero]
    conv_lhs => rw [← h1]
    exact stb_dot_conj _ _ _
  have e2 : f ⬝ᵥ g = g ⬝ᵥ g := sf_proj_form hOT hOO f
  rw [e, e2]
  have h1 : |g ⬝ᵥ (M *ᵥ g)| ≤ t * (∑ a, |g a|) ^ 2 := by
    have e3 : g ⬝ᵥ (M *ᵥ g) = ∑ a, ∑ b, g a * (M a b * g b) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [e3, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_right (hM a b) (mul_nonneg (abs_nonneg (g a)) (abs_nonneg (g b)))
    linarith
  have h2 : (∑ a, |g a|) ^ 2 ≤ (Fintype.card (Site l) : ℝ) * (g ⬝ᵥ g) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |g a|)
    simp only [sq_abs, Finset.card_univ] at h
    simpa only [dotProduct, sq] using h
  calc |g ⬝ᵥ (M *ᵥ g)| ≤ t * (∑ a, |g a|) ^ 2 := h1
    _ ≤ t * ((Fintype.card (Site l) : ℝ) * (g ⬝ᵥ g)) := mul_le_mul_of_nonneg_left h2 ht
    _ = _ := by ring

/-- The real part of a complex form on a real vector. -/
private theorem sf_re_form (M : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ ((M.map Complex.re) *ᵥ f) =
      ((fun x => ((f x : ℝ) : ℂ)) ⬝ᵥ (M *ᵥ fun x => ((f x : ℝ) : ℂ))).re := by
  simp [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]

/-- A real matrix on a real vector. -/
private theorem sf_ofReal_mulVec (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    (A.map Complex.ofReal) *ᵥ (fun x => ((f x : ℝ) : ℂ)) =
      fun x => (((A *ᵥ f) x : ℝ) : ℂ) := by
  funext x
  simp [mulVec, dotProduct]

/-- A real form of real vectors. -/
private theorem sf_ofReal_dot (f g : Site l → ℝ) :
    (fun x => ((f x : ℝ) : ℂ)) ⬝ᵥ (fun x => ((g x : ℝ) : ℂ)) = ((f ⬝ᵥ g : ℝ) : ℂ) := by
  simp [dotProduct]

/-- An entry is bounded by the operator norm. -/
private theorem sf_entry_le_opNorm (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    ‖M a b‖ ≤ opNorm M := by
  have h0 : 0 ≤ opNorm M := Real.sInf_nonneg fun t ht => ht.1
  have h := opNormLe_opNorm M (Pi.single b 1)
  have e1 : ∀ x, (M *ᵥ Pi.single b 1) x = M x b := fun x => by
    rw [mulVec_single_one]
    rfl
  have e2 : ∑ x, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx
      simp [hx]
    · exact fun hb => absurd (Finset.mem_univ b) hb
  simp only [e1, e2, mul_one] at h
  have h1 : ‖M a b‖ ^ 2 ≤ (opNorm M) ^ 2 :=
    (Finset.single_le_sum (f := fun x => ‖M x b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)).trans h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 h1

/-! ### Scalar inequalities of a grid step -/

/-- One step of the mass error: for `|y − 1| ≤ δ ≤ 1/8` and `0 ≤ Δ ≤ μ`,
`|Δe^t y^{−2} − (e^{t+Δ} − e^t)| ≤ (3δ + μ)(e^{t+Δ} − e^t)`. -/
private theorem sf_time {δ y Δ μ t : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hy : |y - 1| ≤ δ)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ μ) :
    |Δ * Real.exp t * (y ^ 2)⁻¹ - (Real.exp (t + Δ) - Real.exp t)| ≤
      (3 * δ + μ) * (Real.exp (t + Δ) - Real.exp t) := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hy0 : 0 < y := by linarith
  have h1 : (y ^ 2)⁻¹ ≤ 1 + 3 * δ := by
    have h2 : (1 - δ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : 1 ≤ (1 + 3 * δ) * (1 - δ) ^ 2 := by
      have h5 : 0 ≤ δ * (1 - 5 * δ) := mul_nonneg hδ0 (by linarith)
      have h6 : 0 ≤ δ ^ 3 := by positivity
      linear_combination h5 + 3 * h6
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 3 * δ by linarith)
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h1' : 1 - 3 * δ ≤ (y ^ 2)⁻¹ := by
    have h2 : y ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ hy0.le (by linarith) 2
    have h3 : (1 - 3 * δ) * (1 + δ) ^ 2 ≤ 1 := by
      have h5 : 0 ≤ δ ^ 2 := sq_nonneg _
      have h6 : 0 ≤ δ ^ 3 := by positivity
      linear_combination hδ0 + 5 * h5 + 3 * h6
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - 3 * δ by linarith)
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith
  set E := Real.exp t with hE
  set E' := Real.exp (t + Δ) - Real.exp t with hE'
  have hE0 : 0 < E := Real.exp_pos _
  have hlo : Δ * E ≤ E' := by
    have h := Real.add_one_le_exp Δ
    have e : E' = E * (Real.exp Δ - 1) := by rw [hE', Real.exp_add]; ring
    rw [e, mul_comm Δ]
    exact mul_le_mul_of_nonneg_left (by linarith) hE0.le
  have hhi : E' - Δ * E ≤ Δ * E' := by
    have h := Real.add_one_le_exp (-Δ)
    have e : E = Real.exp (t + Δ) * Real.exp (-Δ) := by
      rw [hE, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (t + Δ) * (-Δ + 1) ≤ E := by
      rw [e]; exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    have e2 : E' = Real.exp (t + Δ) - E := rfl
    have h3 : E' ≤ Δ * Real.exp (t + Δ) := by nlinarith
    have e3 : Real.exp (t + Δ) = E' + E := by rw [e2]; ring
    rw [e3] at h3
    linarith
  have hE'0 : 0 ≤ E' := (mul_nonneg hΔ0 hE0.le).trans hlo
  have hμ : 0 ≤ μ := hΔ0.trans hΔ
  have h5 : |(y ^ 2)⁻¹ - 1| ≤ 3 * δ := abs_le.2 ⟨by linarith, by linarith⟩
  have e : Δ * E * (y ^ 2)⁻¹ - E' = Δ * E * ((y ^ 2)⁻¹ - 1) - (E' - Δ * E) := by ring
  have h6 : |Δ * E * ((y ^ 2)⁻¹ - 1)| ≤ E' * (3 * δ) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hΔ0 hE0.le)]
    exact mul_le_mul hlo h5 (abs_nonneg _) hE'0
  have h7 : |E' - Δ * E| ≤ μ * E' := by
    rw [abs_of_nonneg (by linarith)]
    exact hhi.trans (mul_le_mul_of_nonneg_right hΔ hE'0)
  rw [e]
  refine (abs_sub _ _).trans ?_
  nlinarith

/-- The stopping index of a stage is at least `m` when the node condition holds at the first `m`
nodes of the stage. -/
private theorem sf_le_stop {OK : ℕ → Prop} {k : ℕ → ℕ} {j m : ℕ} (hm : m ≤ k (j + 1) - k j)
    (h : ∀ r < m, OK (k j + r)) : m ≤ stageStop OK k j := by
  classical
  unfold stageStop
  split_ifs with h'
  · rw [Nat.le_find_iff]
    exact fun r hr hc => hc.2 (h r hr)
  · exact hm

/-! ### The reference operators of (13.1) along the grid -/

/-- `c₀ = β/𝔪` of the free reference is `Y³/𝔪²`. -/
private theorem sf_c0 {E 𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) :
    (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m = m.im ^ 3 / 𝔪 ^ 2 := by
  simp only [clData, remVar, neg_zero, Real.exp_zero]
  field_simp

/-- `U_t − U_s = c₀⁻¹(e^t − e^s)Π₀`. -/
private theorem sf_U_sub {E 𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (s t : ℝ)
    (f : Site l → ℝ) :
    f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m t *ᵥ f) -
        f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m s *ᵥ f) =
      (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp t - Real.exp s) * (f ⬝ᵥ (offConst *ᵥ f)) := by
  simp only [stepTestBound_Uref, refU, sf_c0 (l := l) (E := E) h𝔪 hY, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- The form of the reference increases with the time. -/
private theorem sf_U_mono {E 𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) {s t : ℝ}
    (hst : s ≤ t) (f : Site l → ℝ) :
    f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m s *ᵥ f) ≤
      f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m t *ᵥ f) := by
  have h := sf_U_sub (E := E) h𝔪 hY s t f
  have h1 : 0 ≤ (m.im ^ 3 / 𝔪 ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ Real.exp t - Real.exp s := sub_nonneg.2 (Real.exp_le_exp.2 hst)
  have h3 := mul_nonneg (mul_nonneg h1 h2) (stb_off_form f).1
  linarith

/-! ### The numerical facts of the window -/

/-- The numerical facts used at every node of a stage: the size `V` of the node premises, the
correction radius `ρ` and the facts of the reference operators of (13.1) [cl:reference]. -/
structure scalarField_Env (l : ℕ) [NeZero l] (E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V : ℝ) (m : ℂ) :
    Prop where
  /-- The size `𝔪` is at least `2048`. -/
  h𝔪 : 2048 ≤ 𝔪
  /-- The lower bound of `Y = Im m`. -/
  hY8 : 1 / 8 ≤ m.im
  /-- The upper bound of `Y = Im m`. -/
  hYm : m.im ≤ 𝔪
  /-- The parameter `𝔟` exceeds one. -/
  h𝔟 : 1 < 𝔟
  /-- The analytic radius `𝔟^{−d/10⁴}` is at most `1/4`. -/
  hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4
  /-- The tolerance `Δ = CY^{−.15} + 𝔟^{−ϑ}` is at most `1/2`. -/
  hΔ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2
  /-- The gap constant `c_g` is positive. -/
  hcg : 0 < cg
  /-- `m` is the free root of Lemma 2 [fr:root]. -/
  hm : FreeRoot l E (1 / 𝔪) m
  /-- The free gap data of Lemma 3 [fr:gap]. -/
  hfree : FreeGapHyp l 𝔪 E m cg Cg
  /-- The exponent of the side bound is nonnegative. -/
  hB₀ : 0 ≤ B₀
  /-- The upper bound of the side `l`. -/
  hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)
  /-- `V` caps the free field data. -/
  hcapV : ‖m‖ + m.im / 2 + 2 / m.im ≤ V
  /-- `V⁻¹ ≤ γ = 1/𝔪`. -/
  hVγ : V⁻¹ ≤ 1 / 𝔪
  /-- `γ ≤ V`. -/
  hγV : 1 / 𝔪 ≤ V
  /-- `V⁻¹ ≤ Y`. -/
  hVY : V⁻¹ ≤ m.im
  /-- `Y ≤ V`. -/
  hYV : m.im ≤ V
  /-- `l² ≤ V`. -/
  hlV : (l : ℝ) ^ 2 ≤ V
  /-- The correction radius is positive. -/
  hρ : 0 < ρ
  /-- The correction radius is at most `(3/4000)V^{−18}`. -/
  hρV : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)
  /-- `Π₀ ≼ U₀` for the reference operator of (13.1) [cl:reference]. -/
  hU1 : LoewnerLe offConst (stepTestBound_Uref (l := l) E 𝔪 m 0)
  /-- `U₀ ≼ V`. -/
  hUV : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (V • 1)
  /-- `c₀⁻¹(e^s − 1) ≤ V` for `0 ≤ s ≤ 60 log 𝔪`. -/
  hcV : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
    (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) ≤ V
  /-- For `0 ≤ s ≤ 60 log 𝔪`, `(γe^{−s})⁻¹ ≤ V` and `𝒦(U_s) ≽ W⁻¹Π₀` with `2W ≤ V`. -/
  hgap : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 → (remVar (1 / 𝔪) s)⁻¹ ≤ V ∧
    ∃ W : ℝ, 0 < W ∧ 2 * W ≤ V ∧
      LoewnerLe (W⁻¹ • offConst) (offConstInv (stepTestBound_Uref (l := l) E 𝔪 m s))

/-- The scalar part of (14.2) [wa:ordinary] at the state `d` and the time `s`, with the cap, the
reference and `Δ = CY^{−.15} + 𝔟^{−ϑ}` of the `ℰ`-process. -/
abbrev scalarField_Ord (E 𝔪 𝔟 CP Bs C ϑ : ℝ) (m : ℂ) (d : RespData l) (s : ℝ) : Prop :=
  OrdScalar d (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m)
    ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) s m 𝔟 (Real.log 𝔪)
    (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) s) CP C
    (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))

/-- Under the field line with `Δ ≤ 1/2`, `|y − 1| ≤ Δ`. -/
private theorem sf_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {Δ : ℝ}
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : |d.y x - 1| ≤ Δ := by
  have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
  rw [Complex.sub_im, h2] at h3
  exact h3.trans (h x)

/-! ### A node of the run of a stage -/

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of the run of stage `r` is a positive solution at every successful node of the
stage, the incoming state of the next join included. -/
private theorem sf_rootState (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r i : ℕ) (hji : k r ≤ i)
    (hij : i ≤ k (r + 1)) (hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) :
    RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω
  rcases hij.lt_or_eq with hlt | heq
  · rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at hsome
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i =
        stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by rw [stageRoot_eq_E, hE]
    have h1 := hrs.2 i ((hk.monotone (Nat.zero_le r)).trans hji) (by rw [hR]; exact hsome)
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i,
      ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at h1
  · subst heq
    rw [stageRunE_eq_pre] at hsome
    have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω (r + 1) =
        stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) := by rw [stagePreRoot_eq_E, hE]
    have h1 := hrs.1 (r + 1) (by rw [hP]; exact hsome)
    rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω (r + 1),
      ← stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω r] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root just after a successful jump is `Y` times the field of the continued state of
Proposition 9 [co:jump]. -/
private theorem sf_post (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome)
    (hjump : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) :
    stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) = some (fun x => (m.im : ℂ) *
      (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hroot
  have e : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r = stagePreOfE E 𝔪 m g ℰ k ω r (some ν) := by
    rw [stagePreE, hν]
  rw [e] at hjump ⊢
  rw [stageRunE, Nat.sub_self, baseRun, hν, stagePostE, Option.bind_some, ite_eq_left hjump]

/-- The jump changes the field by `yu` with `‖u‖_∞ ≤ t`. -/
private theorem sf_jump_nu (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) {t : ℝ}
    (h : JumpOk d ℰ t) (x : Site l) : ‖(jumpState d ℰ t).ν x - d.ν x‖ ≤ |d.y x| * t := by
  unfold jumpState
  rw [dite_eq_left h]
  change ‖d.ν x + (d.y x : ℂ) * h.exists.choose x - d.ν x‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.exists.choose_spec.1 x) (abs_nonneg _)

/-- The continuation branch of a node with its step ball: `ν` is a `C³` branch of positive roots,
the base step from the root of the node returns it, and the primitive caps hold. -/
private theorem sf_branch {H0 : Matrix (Site l) (Site l) ℂ} {E γ V ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} (hRS : RealSym H0) (hγ : 0 < γ)
    (hV : (l : ℝ) ^ 2 ≤ V) (hβV : (remVar γ p.2)⁻¹ ≤ V)
    (hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀)
    (hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3))
    (hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    let ν := stepTestBound_nu H0 E γ ρ ν₀
    let U := stepTestBound_U V ρ p
    IsBranch' H0 E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧
      ∃ T : ℝ, BaseExpand_Prim H0 E γ ν U V T := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  have H := hbr l H0 E γ V ρ p ν₀ hRS hγ hV hβV hroot hinv hcap hρ hρle
  intro ν U
  have hbranch : IsBranch' H0 E γ ν U := H.1
  have hpU : p ∈ U := H.2.1
  have hνp : ν p = ν₀ := H.2.2.1
  have hstep : ∀ q ∈ U, ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := fun q hq => (H.2.2.2.1 q hq).2
  have hder : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
      ∀ a b : Site l, ‖iteratedFDeriv ℝ j
        (fun q' => (branchData' H0 (1 / γ) E γ ν q').G a b) q‖ ≤ Cd * V ^ A := H.2.2.2.2.2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := γ) (V := V) (ρ := ρ) (p := p) (ν₀ := ν₀)
    (ν := ν) (U := U) (Cd := Cd) (A := A)
    hRS hγ hV hβV hroot hcap hρV hCd hA hbranch hds hstep hder).1
  exact ⟨hbranch, hpU, hνp, fun q hq => (H.2.2.2.1 q hq).1, _, hP⟩

/-- The data of a node of the run of stage `r` at which the ordinary conditions hold: the branch
bundle of Proposition 7 [cl:out], the node step, the positive solution, the bounds
`‖Q‖ ≤ 1/4`, `|y − 1| ≤ Δ`, `J₀/𝔪 ≤ 𝔟^{−d/12}` and the gap of the Laplacian. -/
private theorem sf_bundle {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
    (h : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) :
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i)
    let ν := stepTestBound_nu H0 E γ ρ ν₀
    let U := stepTestBound_U V ρ p
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    BranchState' H0 E γ m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p ∧
      baseBranch H0 E γ m.im ν p = d ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧
      (∃ T : ℝ, BaseExpand_Prim H0 E γ ν U V T) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2) ∧ d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧
      0 ≤ d.J 0 / d.m ∧ IsUnit (d.Lap + constProj).det := by
  intro γ H0 ν₀ p ν U d
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have hγ : 0 < γ := one_div_pos.2 h𝔪0
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨hβV, W, hW0, hW2, hgapW⟩ := h.hgap _ ht0 ht
  obtain ⟨hsome, hroot, hinv, hcap, hlap, hQ⟩ := stageRun_ordNode E 𝔪 𝔟 ρ CP Bs C ϑ V W m g
    ℰ k ω r i hs hk h𝔪0 hY h.h𝔟 hji hij h.hΔ h.hQ h.hcapV hW0 hW2 hgapW hord
  have hRS : RealSym H0 := by
    have hS : ((∑ j' ∈ Finset.range (r + 1), ℰ j' ω)ᵀ) =
        ∑ j' ∈ Finset.range (r + 1), ℰ j' ω := by
      rw [transpose_sum]
      exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
    have hh : RealSym (hopping l) := Probe.realSym_hopping
    refine ⟨?_, fun x z => ?_⟩
    · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
      have h1 := congrFun (congrFun hS x) z
      simp only [transpose_apply] at h1
      simp [Complex.conj_ofReal, h1]
    · simp [H0, stageBaseE, hh.2]
  obtain ⟨hbranch, hpU, hνp, hstep, hT⟩ := sf_branch (H0 := H0) (E := E) (γ := γ) (V := V)
    (ρ := ρ) (p := p) (ν₀ := ν₀) hRS hγ h.hlV hβV hroot hinv hcap h.hρ h.hρV
  have hbd : baseBranch H0 E γ m.im ν p = d := by
    change baseData H0 E γ m.im p (ν p) = baseData H0 E γ m.im p ν₀
    rw [show ν p = ν₀ from hνp]
  have hRSd : RootState d :=
    sf_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h.h𝔟 r i hji hij.le hsome
  have hdE : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m d (gridTime g i) := by
    rw [hdE]; exact hord.2
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := fun x => by
    have := abs_le.1 ((sf_y hY hO.1 x).trans h.hΔ)
    constructor <;> linarith [this.1, this.2]
  have hPS : PolySize d 𝔪 (1 * (2 * B₀ + 64)) :=
    stb_poly d rfl rfl hy h.hY8 h.hYm ht0 ht h.h𝔪 h.hlB (by rw [Real.rpow_one])
      (by linarith [h.h𝔪]) h.hB₀
  have hyp : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hh : 0 < d.h := div_pos hRSd.1 hRSd.2.1
  have hinvd : InvBound d (4 / 3) := (invBound_iff_opNormLe d (4 / 3) hh hyp).mpr (stp_invCap hQ)
  have hst : BranchState' H0 E γ m.im (1 * (2 * B₀ + 64)) (4 / 3) 𝔪 ν U p :=
    ⟨hRS, hγ, hY, by linarith [h.h𝔪], hbranch, hpU, by rw [hbd]; exact hinvd,
      by rw [hbd]; exact hPS⟩
  have hm0 : 0 < d.m := hRSd.2.1
  have hJ0 : 0 ≤ d.J 0 := by
    have hmass := (field_markov d hRSd).2.2.2.2.1
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm0]
    have := hO.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.1
    linarith
  have hV0 : 0 < V := lt_of_lt_of_le hY h.hYV
  have hunit : IsUnit (d.Lap + constProj).det := by
    refine sf_gap_unit (inv_pos.2 hV0) fun f => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hlap f
  exact ⟨hst, hbd, hstep, hT, hRSd, hQ, hy, hε, div_nonneg hJ0 hm0.le, hunit⟩

/-! ### The path of the `ℰ`-process up to a node -/

/-- On the start event, the draw bounds of the tests and the joins, with the ordinary condition at
the nodes before `i'`: every run of a stage up to the stage of `i'` succeeds up to `i'`, and the
stopping index of each of these stages lies beyond `i'`. -/
private theorem sf_path {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
    (h : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (N j s i' : ℕ) (hjN : j < N) (hkN : k N ≤ n)
    (hsw : gridTime g (k N) = 60 * Real.log 𝔪)
    (hstart : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome)
    (hdraw : ∀ r ≤ j, ∀ i, k r ≤ i →
      i < k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r → i < n →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟))
    (hstep : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ)
    (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1)) (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hi'j : i' ≤ k (j + 1) := by
    rcases hsj.lt_or_eq with h' | h'
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h', h']
  have hi'N : i' ≤ k N := hi'j.trans (hk.monotone (by omega))
  have htime : ∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    hsw ▸ stb_time_mono g (hi.trans hi'N)
  refine ⟨hi'N.trans hkN, htime, ?_⟩
  -- one stage from the success at its first node
  have hstage : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome →
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by
    intro r hr h0
    have hkr : k r ≤ i' := (hk.monotone hr).trans hlo
    have hkr1 : k r < k (r + 1) := hk (Nat.lt_add_one r)
    have hOK : ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome →
        stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i := by
      intro i hi hlt hsome
      refine ⟨?_, hOrd i ((hk.monotone (Nat.zero_le r)).trans hi) (by omega)⟩
      rwa [← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi (by omega)]
    have key : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        ∀ i₁, k r ≤ i₁ → i₁ ≤ i → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).isSome := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ i₁ h1 h2
        rw [le_antisymm h2 h1]
        exact h0
      | succ i hi ih =>
        intro hle i₁ h1 h2
        have ih' := ih (by omega)
        rcases h2.lt_or_eq with h2 | h2
        · exact ih' i₁ h1 (by omega)
        subst h2
        have hir : i < k (r + 1) := by omega
        have hii : i < i' := by omega
        have hrj : r ≤ j := by
          by_contra hrj
          have hrs : r = s := by omega
          have := hlast (by omega)
          rw [← hrs] at this
          omega
        have hord : ∀ i₂, k r ≤ i₂ → i₂ ≤ i → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i₂ :=
          fun i₂ h3 h4 => hOK i₂ h3 (by omega) (ih' i₂ h3 h4)
        have hstop : i + 1 - k r ≤
            stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r :=
          sf_le_stop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hb := sf_bundle h g ℰ k ω hs hk r i hi hir (htime i hii.le) (hord i hi le_rfl)
        obtain ⟨-, -, hbs, -⟩ := hb
        have hmem : (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ∈
            stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i) := by
          change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            |gridTime g (i + 1) - gridTime g i| < _
          rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
          exact hstep i hin hd
        have h5 := hbs _ hmem
        obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 (ih' i hi le_rfl)
        rw [hν₀, Option.getD_some] at h5
        rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hi, hν₀, Option.bind_some, h5]
        rfl
    have hsome : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome :=
      fun i hi hle => key i hi hle i hi le_rfl
    refine ⟨hsome, fun i hi hlt => hOK i hi hlt (hsome i hi hlt.le), ?_⟩
    refine sf_le_stop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [sf_post E 𝔪 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [sf_post E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

end Run

/-! ### Telescoping along a stage -/

section Sums

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The drift sum `∑_i Δs_i 𝓛X` of an observable along the run of stage `r` up to the node
`e`. -/
def scalarField_drift (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r e : ℕ) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : ℂ :=
  ∑ i ∈ Finset.Ico (k r) e, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) a b

/-- The second-order sum `∑_i (v_i/2)(w_i·H_i w_i − tr H_i)` of an observable along the run of
stage `r` up to the node `e`. -/
def scalarField_chaos (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r e : ℕ) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : ℂ :=
  ∑ i ∈ Finset.Ico (k r) e, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
    ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
        (fun _ d => X d) i) (gridX g (1 / 𝔪) i ω) a b *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
      (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i)
        (gridX g (1 / 𝔪) i ω) a b).trace)

end Sums

/-- Telescoping along the run of stage `r` from its first node: the change of a tracked observable
is the drift plus the primitive plus the second-order sum of the stage tests of the `ℰ`-process,
up to `κ` times the elapsed time. -/
private theorem sf_tele : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs κ : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r e : ℕ, k r ≤ e → e ≤ k (r + 1) → e ≤ n →
      (∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪) →
      (∀ i, k r ≤ i → i < e → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) →
      (∀ i, k r ≤ i → i < e → ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
        (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ) →
      (∀ i, k r ≤ i → i < e → C₁ * V ^ A₁ *
        (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
        κ * (gridTime g (i + 1) - gridTime g i)) →
    ∀ X ∈ baseObs (l := l) 0, ∀ a b : Site l,
      ‖X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e) a b -
          X (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) a b -
          scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b -
          gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω (k r) e
            a b -
          scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b‖ ≤
        κ * (gridTime g e - gridTime g (k r)) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := stageRun_tele (4 / 3) (by norm_num) 0
  refine ⟨C₁, A₁, hC₁, hA₁, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs κ m h g ℰ k ω hs hk r e hre her hen htime hord
    hstep hrem X hX a b
  set γ := 1 / 𝔪 with hγdef
  set F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) with hFdef
  set w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hwdef
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have hnode : ∀ i ∈ Finset.Ico (k r) e, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
      (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' (stageBaseE m.im ℰ ω (r + 1)) (gridX g γ i ω)) E
        (remVar γ (gridTime g i)) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) ∧
      InvBound (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)
        (gridX g γ i ω, gridTime g i)) (4 / 3) ∧
      FieldCap (branchData' (stageBaseE m.im ℰ ω (r + 1)) (1 / γ) E γ
        (fun _ => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)
        (gridX g γ i ω, gridTime g i)) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData (stageBaseE m.im ℰ ω (r + 1)) E γ m.im (gridX g γ i ω, gridTime g i)
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)).Lap *ᵥ f)) ∧
      gridTime g i ≤ gridTime g (i + 1) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / C₁ * V ^ (-A₁) * ρ := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have ht := htime i hi2.le
    obtain ⟨hβV, W, hW0, hW2, hgapW⟩ := h.hgap _ (stb_time_nonneg g i) ht
    obtain ⟨hsome, hroot, hinv, hcap, hlap, -⟩ := stageRun_ordNode E 𝔪 𝔟 ρ CP Bs C ϑ V W m g
      ℰ k ω r i hs hk h𝔪0 hY h.h𝔟 hi1 (by omega) h.hΔ h.hQ h.hcapV hW0 hW2 hgapW (hord i hi1 hi2)
    exact ⟨hsome, hβV, hroot, hinv, hcap, hlap, stb_time_mono g (Nat.le_succ i), hstep i hi1 hi2⟩
  have H := htele l E 𝔪 𝔟 ρ V m g ℰ k ω r (k r) e hs le_rfl hre hen h𝔪0 hY h.hVγ h.hγV h.hVY
    h.hYV h.hlV h.hρ h.hρV hnode X hX a b
  have hfun : ∀ i ∈ Finset.Ico (k r) e, ∀ Z, baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ
      m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i) = F i Z := by
    intro i hi Z
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    exact (stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi1 (by omega) X Z).symm
  have hfun' : ∀ i ∈ Finset.Ico (k r) e, (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E
      γ m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) = F i :=
    fun i hi => funext (hfun i hi)
  have hprim : gridPrimitive g γ (fun i Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E
        γ m.im ρ X ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) ω (k r) e =
      gridPrimitive g γ F ω (k r) e := by
    unfold gridPrimitive
    exact Finset.sum_congr rfl fun i hi => by simp only [hfun i hi]
  have hchaos : (∑ i ∈ Finset.Ico (k r) e, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        (w i ⬝ᵥ (stageHess (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) (gridX g γ i ω) a b
            *ᵥ w i) -
          (stageHess (fun Z => baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
            ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0) (Z, gridTime g i)) (gridX g γ i ω)
              a b).trace)) = scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b :=
    Finset.sum_congr rfl fun i hi => by rw [hfun' i hi]
  have hdrift : (∑ i ∈ Finset.Ico (k r) e, ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
        genM γ (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E γ m.im ρ X
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g γ i ω, gridTime g i) a b) =
      scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b := rfl
  dsimp only at H
  rw [hdrift, hprim, hchaos] at H
  refine H.trans ?_
  have hsum : ∑ i ∈ Finset.Ico (k r) e, (gridTime g (i + 1) - gridTime g i) =
      gridTime g e - gridTime g (k r) := stb_tele (fun i => gridTime g i) hre
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    hrem i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2

/-! ### The facts of the window and the smallness of the errors -/

/-- In the window the numerical facts of the nodes hold with `V = (4/c_g + 1)l²`. -/
private theorem sf_env_ex (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (B₀ Ab aρ C ϑ : ℝ)
    (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (haρ : 19 ≤ aρ) (hC : 0 < C) (hϑ : 0 < ϑ) :
    ∃ 𝔪₁ : ℝ, 2048 ≤ 𝔪₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    scalarField_Env l E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) C ϑ cg Cg B₀ ((4 / cg + 1) * (l : ℝ) ^ 2) m ∧
      𝔪 ≤ (l : ℝ) ^ 2 ∧ 𝔟 ≤ (l : ℝ) ^ 2 ∧ 𝔪 ^ (1 / Ab) ≤ 𝔟 ∧
      min aE 1 * Real.log 𝔪 / 16 ≤ m.im := by
  obtain ⟨𝔪f, h𝔪f, hframe⟩ := stb_frame aE haE B₀ Ab aρ C ϑ hAb haρ hC hϑ
  obtain ⟨𝔪v, -, hV⟩ := scV_window aE cg Cg haE hcg
  obtain ⟨𝔪u, -, hU⟩ := refU_window aE cg Cg 0 haE hcg (by norm_num)
  obtain ⟨𝔪e, -, henv⟩ := stb_env aE haE
  refine ⟨max (max 𝔪f 𝔪v) (max 𝔪u 𝔪e), h𝔪f.trans ((le_max_left _ _).trans (le_max_left _ _)),
    ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB E hE m hm hgapR
  have h𝔪f' : 𝔪f ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪2 : 2048 ≤ 𝔪 := h𝔪f.trans h𝔪f'
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  obtain ⟨h𝔟1, h𝔟low, hQ, hΔ, -, -, hY8, hYm, hl64, -⟩ :=
    hframe 𝔪 𝔟 h𝔪f' h𝔟0 h𝔪𝔟 l hl32 hlB E hE m hm
  have hY0 : 0 < m.im := by linarith
  obtain ⟨-, -, hYlog, -⟩ := henv 𝔪 (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪) l
    hl4 E hE m hm
  have hv := hV 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪) l hl32 E hE m hm hgapR
  obtain ⟨hU0le, hVs, hcapV, hVγ, hγV, hVY, hYV, hlV, hρV⟩ := hv
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hfree : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 h13 le_rfl m hm
  have hU1 : LoewnerLe offConst (stepTestBound_Uref (l := l) E 𝔪 m 0) :=
    (hU 𝔪 (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪) l hl4 E hE m hm hfree 0 le_rfl
      (by simp)).1
  have h64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := h64.trans hl64
  have h𝔟L : 𝔟 ≤ (l : ℝ) ^ 2 := by
    have h2 : 2 * 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
    have h3 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    linarith
  set V : ℝ := (4 / cg + 1) * (l : ℝ) ^ 2 with hVdef
  have hVpos : 0 < V := lt_of_lt_of_le h𝔪0 (h𝔪L.trans hlV)
  have hlcg : 0 ≤ 2 * (l : ℝ) ^ 2 / cg := by positivity
  have h2cg : 2 * (l : ℝ) ^ 2 / cg ≤ V := by
    have h1 : 2 * (l : ℝ) ^ 2 / cg ≤ 4 / cg * (l : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
      norm_num
    have h2 : 4 / cg * (l : ℝ) ^ 2 ≤ V := by
      rw [hVdef]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact h1.trans h2
  have hUV : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (V • 1) := by
    intro f
    refine (hU0le f).trans ?_
    rw [smul_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h2cg (sf_sq_nonneg f)
  have hc0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) := fun s hs0 =>
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.one_le_exp hs0))
  have hVs' : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      2 * (2 * (l : ℝ) ^ 2 / cg + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1)) ≤ V ∧
        (remVar (1 / 𝔪) s)⁻¹ ≤ V := by
    intro s hs0 hs
    have h1 := hVs s hs0 hs
    rwa [sf_c0 (l := l) (E := E) h𝔪0 hY0] at h1
  refine ⟨⟨h𝔪2, hY8, hYm, h𝔟1, hQ, hΔ, hcg, hm, hfree, hB₀, hlB, hcapV, hVγ, hγV, hVY, hYV, hlV,
    Real.rpow_pos_of_pos (lt_of_lt_of_le h𝔪0 h𝔪L) _, hρV aρ haρ, hU1, hUV,
    fun s hs0 hs => ?_, fun s hs0 hs => ?_⟩, h𝔪L, h𝔟L, h𝔟low, hYlog⟩
  · have h1 := (hVs' s hs0 hs).1
    linarith
  · obtain ⟨h1, h2⟩ := hVs' s hs0 hs
    refine ⟨h2, 2 * (l : ℝ) ^ 2 / cg + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1), ?_, h1, ?_⟩
    · have h3 : 0 < 2 * (l : ℝ) ^ 2 / cg := by
        have : (0 : ℝ) < (l : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
        positivity
      linarith [hc0 s hs0]
    · have h4 := refL_gap (l := l) 𝔪 E m cg Cg (2 * (l : ℝ) ^ 2 / cg) s h𝔪0 hY0 hcg hm hfree
        (by
          have : (0 : ℝ) < (l : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
          positivity) hs0 hU0le
      rw [← sf_c0 (l := l) (E := E) h𝔪0 hY0]
      exact h4

/-- `K(1 + log 𝔟)²𝔟^{−d/100} ≤ 𝔟^{−d/200}` for large `𝔟`. -/
private theorem sf_small (K : ℝ) (hK : 0 ≤ K) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x →
    K * (1 + Real.log x) ^ 2 * x ^ (-(dExp / 100)) ≤ x ^ (-(dExp / 200)) := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 1) (K1 := 1) (K2 := max 1 (Real.sqrt K))
    (e := dExp / 400) zero_le_one zero_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))
    (by norm_num [dExp])
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hM1.trans hx
  have hx0 : 0 < x := by linarith
  have h1 := hM x hx
  rw [one_mul] at h1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  set c : ℝ := max 1 (Real.sqrt K) with hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKc : K ≤ c ^ 2 := by
    calc K = Real.sqrt K ^ 2 := (Real.sq_sqrt hK).symm
      _ ≤ c ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have h2 : c * (1 + Real.log x) ≤ x ^ (dExp / 400) := by
    rw [le_div_iff₀ hc0] at h1
    linarith
  have h3 : K * (1 + Real.log x) ^ 2 ≤ x ^ (dExp / 200) := by
    have h4 : (c * (1 + Real.log x)) ^ 2 ≤ (x ^ (dExp / 400)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc0.le (by linarith)) h2 2
    have h5 : (x ^ (dExp / 400)) ^ 2 = x ^ (dExp / 200) := by
      rw [sq, ← Real.rpow_add hx0]
      ring_nf
    rw [h5, mul_pow] at h4
    exact (mul_le_mul_of_nonneg_right hKc (sq_nonneg _)).trans h4
  refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx0.le _)).trans_eq ?_
  rw [← Real.rpow_add hx0]
  congr 1
  ring

/-- The mesh bounds of a step with a good draw: `‖ΔZ‖ + Δs ≤ 2μ^{5/12}` and
`‖ΔZ‖³ + Δs^{3/2} ≤ 2μ^{1/4}Δs` for a mesh `≤ μ ≤ 1`. -/
private theorem sf_mesh {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hi : i < n) (hd : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) {μ : ℝ}
    (hμ : g.mesh ≤ μ) (hμ1 : μ ≤ 1) :
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) ≤
        2 * μ ^ (5 / 12 : ℝ) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) ≤
        2 * μ ^ (1 / 4 : ℝ) * (gridTime g (i + 1) - gridTime g i) := by
  set τ := gridTime g (i + 1) - gridTime g i with hτ
  set v := g.stepVarN γ i with hv
  have hv0 : 0 < v := stb_stepVar_pos g hγ hi
  have hτ0 : 0 ≤ τ := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hvτ : v ≤ τ := by
    have h1 := (stb_stepVar g hγ.le i).2
    have h2 : remVar γ (gridTime g i) ≤ 1 := by
      unfold remVar
      have h3 : Real.exp (-gridTime g i) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i))
      calc γ * Real.exp (-gridTime g i) ≤ 1 * 1 :=
            mul_le_mul hγ1 h3 (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
    calc v ≤ remVar γ (gridTime g i) * τ := h1
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right h2 hτ0
      _ = τ := one_mul _
  have hτpos : 0 < τ := lt_of_lt_of_le hv0 hvτ
  have hτμ : τ ≤ μ := (stb_step_le_mesh g i).trans hμ
  have hτ1 : τ ≤ 1 := hτμ.trans hμ1
  have hZ : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ τ ^ (5 / 12 : ℝ) := by
    have h1 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ v ^ (5 / 12 : ℝ) := by
      rw [gridX_succ_sub g γ i hi ω]
      refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2 fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hd y) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← hv, ← Real.rpow_add hv0]
      norm_num
    exact h1.trans (Real.rpow_le_rpow hv0.le hvτ (by norm_num))
  have hZ0 := norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)
  have h5 : τ ≤ τ ^ (5 / 12 : ℝ) := Real.self_le_rpow_of_le_one hτ0 hτ1 (by norm_num)
  have hμ5 : τ ^ (5 / 12 : ℝ) ≤ μ ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hτ0 hτμ (by norm_num)
  refine ⟨by linarith, ?_⟩
  have h54 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ hZ0 hZ 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0]
    norm_num
  have h32 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hτpos hτ1 (by norm_num)
  have h6 : τ ^ (5 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) * τ := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hτpos, Real.rpow_one]
  have h7 : τ ^ (1 / 4 : ℝ) * τ ≤ μ ^ (1 / 4 : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ0 hτμ (by norm_num)) hτ0
  linarith

/-- The three requirements on the mesh: with `P = L^{−(A₁+a_ρ+40)}` and `V = KL`, the step `2P`
lies in both correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
private theorem sf_powers {L K C₁ A₁ aρ : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁)
    (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ) (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L) :
    2 * L ^ (-(A₁ + aρ + 40)) <
        1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
      2 * L ^ (-(A₁ + aρ + 40)) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
      C₁ * (K * L) ^ A₁ * (2 * L ^ (-(A₁ + aρ + 40))) ≤ L ^ (-(3 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (-(A₁ + aρ + 40)) = L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    ring_nf
  have hle1 : ∀ e : ℝ, e ≤ -1 → L ^ e ≤ L⁻¹ := fun e he => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL he
  have hKA : 0 < K ^ A₁ := Real.rpow_pos_of_pos hK _
  have hA : 0 < L ^ (-A₁) := Real.rpow_pos_of_pos hL0 _
  have hR : 0 < L ^ (-aρ) := Real.rpow_pos_of_pos hL0 _
  have h18 : 0 < L ^ (-(18 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hCK : 2 * C₁ * K ^ A₁ * L⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hL0]
    exact h2
  have hKm : (K * L) ^ (-18 : ℝ) = (K ^ 18)⁻¹ * L ^ (-(18 : ℝ)) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
    norm_num
  have hKm' : (K * L) ^ (-A₁) = (K ^ A₁)⁻¹ * L ^ (-A₁) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
  refine ⟨?_, ?_, ?_⟩
  · have h3 : 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) < 3 / 4000 * (K ^ 18)⁻¹ := by
      have h4 : L ^ (-A₁) * L ^ (-(22 : ℝ)) ≤ L⁻¹ := by
        rw [← Real.rpow_add hL0]
        exact hle1 _ (by linarith)
      have h5 : 2 * L⁻¹ < 3 / 4000 * (K ^ 18)⁻¹ := by
        have h6 := inv_strictAnti₀ (by positivity) h1
        rw [mul_inv] at h6
        norm_num at h6 ⊢
        linarith
      linarith
    have h40 : L ^ (-(40 : ℝ)) = L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ)) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos h18 hR)
    rw [hsplit, h40, hKm]
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * (L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ))))
        = 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := by ring
      _ < 3 / 4000 * (K ^ 18)⁻¹ * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := h7
      _ = 1 / (1000 * (4 / 3)) * ((K ^ 18)⁻¹ * L ^ (-(18 : ℝ))) * L ^ (-aρ) := by ring
  · have h3 : 2 * L ^ (-(40 : ℝ)) < 1 / C₁ * (K ^ A₁)⁻¹ := by
      have h4 : L ^ (-(40 : ℝ)) ≤ L⁻¹ := hle1 _ (by norm_num)
      have h5 : 2 * L⁻¹ < 1 / C₁ * (K ^ A₁)⁻¹ := by
        rw [one_div, ← mul_inv, ← one_div (C₁ * K ^ A₁), lt_div_iff₀ (mul_pos hC₁ hKA)]
        have e : 2 * L⁻¹ * (C₁ * K ^ A₁) = 2 * C₁ * K ^ A₁ * L⁻¹ := by ring
        rw [e]
        exact hCK
      linarith
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos hA hR)
    rw [hsplit, hKm']
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)))
        = 2 * L ^ (-(40 : ℝ)) * (L ^ (-A₁) * L ^ (-aρ)) := by ring
      _ < 1 / C₁ * (K ^ A₁)⁻¹ * (L ^ (-A₁) * L ^ (-aρ)) := h7
      _ = 1 / C₁ * ((K ^ A₁)⁻¹ * L ^ (-A₁)) * L ^ (-aρ) := by ring
  · have e1 : (K * L) ^ A₁ * L ^ (-A₁) = K ^ A₁ := by
      rw [Real.mul_rpow hK.le hL0.le, mul_assoc, ← Real.rpow_add hL0, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have e2 : L ^ (-aρ) * L ^ (-(40 : ℝ)) = L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h3 : L ^ (-aρ - 37) ≤ L⁻¹ := hle1 _ (by linarith)
    have h4 : 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hCK.le
    have h5 : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL0.le _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    rw [one_mul] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [hsplit]
    calc C₁ * (K * L) ^ A₁ * (2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ))))
        = 2 * C₁ * ((K * L) ^ A₁ * L ^ (-A₁)) * (L ^ (-aρ) * L ^ (-(40 : ℝ))) := by ring
      _ = 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by rw [e1, e2]; ring

/-- With stage lengths at least `1` there are at most `t_{k_j} − t_{k_0}` stages before stage
`j`. -/
private theorem sf_stages {n N : ℕ} (g : GridNodes n) (k : ℕ → ℕ) {L₀ : ℝ} (hL₀ : 1 ≤ L₀)
    (h : ∀ j < N, L₀ ≤ gridTime g (k (j + 1)) - gridTime g (k j) ∧
      gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀) :
    ∀ j ≤ N, (j : ℝ) ≤ gridTime g (k j) - gridTime g (k 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := (h j (by omega)).1
    have h2 := ih (by omega)
    push_cast
    linarith

/-! ### The field line -/

/-- The drift of a diagonal entry of `ν` at a node with the ordinary condition is at most
`(3/2)C(1 + log l)𝔟^{−d/24}`. -/
private theorem sf_node_field : ∃ Cord : ℝ, 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r i : ℕ, k r ≤ i → i < k (r + 1) → gridTime g i ≤ 60 * Real.log 𝔪 →
      stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i → ∀ x : Site l,
      ‖genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal d.ν) ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g (1 / 𝔪) i ω, gridTime g i) x x‖ ≤
        3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) := by
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  refine ⟨Cord, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs m h g ℰ k ω hs hk r i hji hij ht hord x
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨hst, hbd, -, -, hRSd, hQ, hy, hε, -, -⟩ :=
    sf_bundle h g ℰ k ω hs hk r i hji hij ht hord
  have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i)
      (gridTime g i) := by
    rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij]
    exact hord.2
  have hv := (Hord l _ hRSd hQ _ h.hΔ (fun x => by
    have := abs_le.1 (sf_y hY0 hO.1 x)
    constructor <;> linarith [this.1, this.2])).1 x
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
  have hfun : (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀ q x x) =
      fun q => ν q x / (m.im : ℂ) := by
    funext q
    simp only [baseObsFn, baseData, diagonal_apply_eq, hν, stepTestBound_nu]
  obtain ⟨-, -, -, -, hbr, hpU, -, -⟩ := hst
  have h2 : ContDiffAt ℝ 2 (fun Z => ν (Z, p.2) x) p.1 := by
    have h3 : ContDiffAt ℝ 3 ν p := hbr.2.1.contDiffAt (hbr.1.mem_nhds hpU)
    have h4 : ContDiffAt ℝ 3 (fun Z => ν (Z, p.2)) p.1 :=
      h3.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    exact (contDiffAt_pi.1 h4 x).of_le (by norm_num)
  have hgen : gen (1 / 𝔪) (fun q => ν q x / (m.im : ℂ)) p =
      gen (1 / 𝔪) (fun q => ν q x) p / (m.im : ℂ) := by
    have h5 : (fun Z => ν (Z, p.2) x / (m.im : ℂ)) =
        fun Z => ((m.im : ℂ))⁻¹ • ν (Z, p.2) x := by
      funext Z
      rw [smul_eq_mul, div_eq_inv_mul]
    have h6 : iteratedFDeriv ℝ 2 (fun Z => ((m.im : ℂ))⁻¹ • ν (Z, p.2) x) p.1 =
        ((m.im : ℂ))⁻¹ • iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 :=
      iteratedFDeriv_const_smul_apply' h2
    unfold gen
    rw [deriv_div_const, h5, h6]
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hst' := (sf_bundle h g ℰ k ω hs hk r i hji hij ht hord).1
  have hco := (baseBranch_coeff hst' x x).2
  rw [← hH0, ← hν₀, ← hν, ← hp, hbd] at hco
  have hyx : d.y x = (ν p x).im / m.im := by
    change (d.ν x).im = _
    have h6 : d.ν x = ν p x / (m.im : ℂ) := by
      rw [← hbd]
      rfl
    rw [h6, Complex.div_ofReal_im]
  have hval : genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀) p x x =
      (d.y x : ℂ) * d.v x := by
    change gen (1 / 𝔪) (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ (fun d => diagonal d.ν) ν₀ q x x) p
      = _
    rw [hfun, hgen, hco, hyx]
    push_cast
    ring
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hyb : |d.y x| ≤ 3 / 2 := by
    have := hy x
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩
  have hsq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
    refine (Real.sqrt_le_sqrt hε).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
    ring_nf
  have hlog : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  exact mul_le_mul hyb (hv.trans (mul_le_mul_of_nonneg_left hsq
    (mul_nonneg hCord.le (by linarith)))) (norm_nonneg _) (by norm_num)

/-- The steps of a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`: the step lies in both
correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
private theorem sf_steps {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {𝔪 L K C₁ A₁ aρ : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁) (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ)
    (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L)
    (hmesh : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40)))) :
    ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
          1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
        C₁ * (K * L) ^ A₁ *
            (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
  intro i hi hd
  have hL0 : 0 < L := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hp1, hp2, hp3⟩ := sf_powers hL hK hC₁ hA₁ haρ h1 h2
  set μ : ℝ := L ^ (-(4 * (A₁ + aρ + 40))) with hμ
  have hμ1 : μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hμ5 : μ ^ (5 / 12 : ℝ) ≤ L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hμ4 : μ ^ (1 / 4 : ℝ) = L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪
  obtain ⟨h3, h4⟩ := sf_mesh g (1 / 𝔪) hγ hγ1 ω i hi hd hmesh hμ1
  rw [hμ4] at h4
  have h5 : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) ≤ 2 * L ^ (-(A₁ + aρ + 40)) :=
    h3.trans (by linarith)
  refine ⟨lt_of_le_of_lt h5 hp1, lt_of_le_of_lt h5 hp2, ?_⟩
  have hC0 : 0 ≤ C₁ * (K * L) ^ A₁ :=
    mul_nonneg hC₁.le (Real.rpow_nonneg (mul_nonneg hK.le hL0.le) _)
  refine (mul_le_mul_of_nonneg_left h4 hC0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp3 (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))

/-- The start event gives, at the first node of the first stage, the root of Proposition 7
[cl:out], the field bound and the two form bounds with `δ₀ = C_sY^{−.15}` against
`offConstInv` of the reference. -/
private theorem sf_start {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Ca Cs Bc : ℝ} {jmax : ℕ} {m : ℂ} (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk0 : k 0 ≤ n)
    (hst : ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0)) :
    (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome ∧
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤
        Cs * m.im ^ (-(0.15 : ℝ))) ∧
      LoewnerLe ((1 - Cs * m.im ^ (-(0.15 : ℝ))) •
          offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0))))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap ∧
      LoewnerLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap
        ((1 + Cs * m.im ^ (-(0.15 : ℝ))) •
          offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0)))) := by
  have hmin : k 0 ≤ min (k 0) n := le_min le_rfl hk0
  have hst' : truncSpace (k 0) ω ∈
      ClGood' (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪 𝔟 ρ Ca Cs Bc m (truncNodes g (k 0)) ∩
        startTests E 𝔪 𝔟 ρ jmax m (truncNodes g (k 0)) := hst
  have hLG := hst'.1.1.1 (k 0) hmin
  obtain ⟨hroot0, hbound, -, -, hlo, hhi, -⟩ := hLG
  dsimp only at hbound hlo hhi
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin] at hroot0
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin, trunc_X g (k 0) (1 / 𝔪) ω (k 0) hmin,
    trunc_time g (k 0) (k 0) hmin] at hbound hlo hhi
  have hPre0 : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 =
      clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
        ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) := by
    have e : stageBaseE (l := l) m.im ℰ ω 0 = hopping l := by
      simp [stageBaseE]
    change baseData (stageBaseE m.im ℰ ω 0) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) = _
    rw [e]
    rfl
  refine ⟨hroot0, fun x => ?_, ?_, ?_⟩
  · have hop : ∀ M : Matrix (Site l) (Site l) ℂ, 0 ≤ opNorm M := fun M => by
      unfold opNorm
      exact Real.sInf_nonneg fun t ht => ht.1
    rw [hPre0]
    refine le_trans ?_ (le_trans (le_add_of_nonneg_right (hop _)) hbound)
    exact le_ciSup (f := fun x => ‖(clData E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0)).ν x - m / (m.im : ℂ)‖)
      (Finite.bddAbove_range _) x
  · rw [hPre0]
    exact hlo
  · rw [hPre0]
    exact hhi

/-- The telescoping of a diagonal entry of `ν` along a stage with the ordinary condition and its
tests: `‖Δν_x‖ ≤ ((3/2)C(1 + log l)𝔟^{−d/24} + κ)(t_e − t_{k_r}) + tol + tol_χ`. -/
private theorem sf_field_stage : ∃ C₁ A₁ Cord : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs κ β τ : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r e : ℕ, k r ≤ e → e ≤ k (r + 1) → e ≤ n →
      (∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪) →
      (∀ i, k r ≤ i → i < e → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) →
      e - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r →
      StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) scObs'
        (scObs' ++ [kObs]) β τ ω r →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
          C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            κ * (gridTime g (i + 1) - gridTime g i)) →
    ∀ x : Site l,
      ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).ν x -
          (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x‖ ≤
        (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + κ) *
            (gridTime g e - gridTime g (k r)) + (β + τ) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := sf_tele
  obtain ⟨Cord, hCord, hnode⟩ := sf_node_field
  refine ⟨C₁, A₁, Cord, hC₁, hA₁, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs κ β τ m h g ℰ k ω hs hk r e hre her hen htime
    hord hstop htest hsteps x
  have hin : ∀ i, k r ≤ i → i < e → i < n := fun i _ hi => by omega
  have hdr : ∀ i, k r ≤ i → i < e →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
    fun i hi hie => htest.1 i hi (by omega) (hin i hi hie)
  have hXmem : (fun d : RespData l => diagonal d.ν) ∈ baseObs (l := l) 0 := Or.inl rfl
  have htel := htele l h g ℰ k ω hs hk r e hre her hen htime hord (κ := κ)
    (fun i hi hie => (hsteps i (hin i hi hie) (hdr i hi hie)).1)
    (fun i hi hie => (hsteps i (hin i hi hie) (hdr i hi hie)).2) _ hXmem x x
  have hprim := htest.2.1 (fun _ d => diagonal d.ν)
    (List.mem_append_right _ (List.mem_singleton_self _)) (k r) e le_rfl hre (by omega)
  have hchaos : ‖scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x‖ ≤ τ :=
    htest.2.2 (fun _ d => diagonal d.ν)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))) (k r) e
      le_rfl hre (by omega) x x
  have hprim' : ‖gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal d.ν)) ω (k r) e x x‖ ≤ β :=
    (sf_entry_le_opNorm _ x x).trans hprim
  have hdrift : ‖scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x‖ ≤
      3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) *
        (gridTime g e - gridTime g (k r)) := by
    unfold scalarField_drift
    refine (norm_sum_le _ _).trans ?_
    rw [← stb_tele (fun i => gridTime g i) hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have h0i : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0i,
      mul_comm (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))))]
    refine mul_le_mul_of_nonneg_left ?_ h0i
    exact hnode l h g ℰ k ω hs hk r i hi1 (by omega) (htime i (by omega)) (hord i hi1 hi2) x
  simp only [diagonal_apply_eq] at htel
  have htri : ∀ z a b c : ℂ, ‖z‖ ≤ ‖z - a - b - c‖ + ‖a‖ + ‖b‖ + ‖c‖ := by
    intro z a b c
    have e : z = (z - a - b - c) + a + b + c := by ring
    calc ‖z‖ = ‖(z - a - b - c) + a + b + c‖ := by rw [← e]
      _ ≤ _ := norm_add₄_le
  refine (htri _ (scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x)
    (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
      (fun _ d => diagonal d.ν)) ω (k r) e x x)
    (scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e (fun d => diagonal d.ν) x x)).trans ?_
  rw [add_mul]
  linarith

/-- Induction over the stages of the prefix: the start bound, then a jump and a stage step for
every stage. -/
private theorem sf_induct (s : ℕ) (A B P : ℕ → ℂ) (τ σ : ℕ → ℝ) (c : ℂ) {δ₀ J a b : ℝ}
    (hP0 : ‖P 0 - c‖ ≤ δ₀) (hP : ∀ r < s, P (r + 1) = B r ∧ σ r = τ (r + 1))
    (hj : ∀ r ≤ s, ‖A r - P r‖ ≤ J) (hst : ∀ r ≤ s, ‖B r - A r‖ ≤ a * (σ r - τ r) + b) :
    ∀ r ≤ s, ‖B r - c‖ ≤ δ₀ + a * (σ r - τ 0) + (J + b) * (r + 1) := by
  have htri : ∀ z u v w : ℂ, ‖z - w‖ ≤ ‖z - u‖ + ‖u - v‖ + ‖v - w‖ := by
    intro z u v w
    have e : z - w = (z - u) + (u - v) + (v - w) := by ring
    rw [e]
    exact norm_add₃_le
  intro r
  induction r with
  | zero =>
    intro hr
    have h1 := hj 0 hr
    have h2 := hst 0 hr
    have h4 := htri (B 0) (A 0) (P 0) c
    push_cast
    linarith
  | succ r ih =>
    intro hr
    have h0 := ih (by omega)
    obtain ⟨e1, e2⟩ := hP r (by omega)
    have h1 := hj (r + 1) hr
    have h2 := hst (r + 1) hr
    have h4 := htri (B (r + 1)) (A (r + 1)) (P (r + 1)) c
    have h5 : ‖P (r + 1) - c‖ ≤ δ₀ + a * (τ (r + 1) - τ 0) + (J + b) * (r + 1) := by
      rw [e1, ← e2]
      exact h0
    push_cast
    nlinarith

/-- The arithmetic of the field errors: the drift over `T = 60 log 𝔪` and the jumps and tests
over at most `T + 1` stages are at most `K(1 + log 𝔟)²β`. -/
private theorem sf_field_arith {Cord B₀ Ab Lb β a w x t y z : ℝ} (hCord : 0 ≤ Cord)
    (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (hLb : 0 ≤ Lb) (ha : 0 ≤ a) (haL : a ≤ Ab * Lb)
    (_hw : 0 ≤ w) (hwL : w ≤ (B₀ + 1) * (Ab * Lb)) (hx0 : 0 ≤ x) (hx : x ≤ β) (_ht0 : 0 ≤ t)
    (ht : t ≤ β) (_hy0 : 0 ≤ y) (hy : y ≤ β) (hz : z ≤ β) (_hz0 : 0 ≤ z) :
    (3 / 2 * (Cord * (1 + w) * x) + y) * (60 * a) + (3 / 2 * t + (β + z)) * (60 * a + 1) ≤
      (100 * Cord * (B₀ + 2) * Ab ^ 2 + 400 * Ab) * (1 + Lb) ^ 2 * β := by
  have hβ : 0 ≤ β := hx0.trans hx
  have hAb0 : 0 ≤ Ab := by linarith
  have hu : 0 ≤ 1 + Lb := by linarith
  have h1 : 1 ≤ Ab * (1 + Lb) := by
    have := mul_le_mul hAb (show (1 : ℝ) ≤ 1 + Lb by linarith) zero_le_one hAb0
    linarith
  have haT : 60 * a ≤ 60 * (Ab * (1 + Lb)) := by
    have : Ab * Lb ≤ Ab * (1 + Lb) := mul_le_mul_of_nonneg_left (by linarith) hAb0
    linarith
  have haT1 : 60 * a + 1 ≤ 61 * (Ab * (1 + Lb)) := by linarith
  have hw1 : 1 + w ≤ (B₀ + 2) * (Ab * (1 + Lb)) := by
    have h2 : (B₀ + 1) * (Ab * Lb) ≤ (B₀ + 1) * (Ab * (1 + Lb)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hAb0) (by linarith)
    nlinarith
  set u : ℝ := Ab * (1 + Lb) with hudef
  have hu0 : 0 ≤ u := by linarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  set D : ℝ := Cord * (B₀ + 2) with hD
  have hD0 : 0 ≤ D := mul_nonneg hCord (by linarith)
  have hA : 3 / 2 * (Cord * (1 + w) * x) + y ≤ (3 / 2 * (D * u) + 1) * β := by
    have h3 : Cord * (1 + w) * x ≤ D * u * β := by
      have h4 : Cord * (1 + w) ≤ D * u := by
        rw [hD, mul_assoc]
        exact mul_le_mul_of_nonneg_left hw1 hCord
      exact mul_le_mul h4 hx hx0 (mul_nonneg hD0 hu0)
    nlinarith
  have hB : 3 / 2 * t + (β + z) ≤ 7 / 2 * β := by linarith
  have h5 : (3 / 2 * (Cord * (1 + w) * x) + y) * (60 * a) ≤
      (3 / 2 * (D * u) + 1) * β * (60 * u) :=
    mul_le_mul hA haT (by linarith)
      (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hD0 hu0)) zero_le_one) hβ)
  have h6 : (3 / 2 * t + (β + z)) * (60 * a + 1) ≤ 7 / 2 * β * (61 * u) :=
    mul_le_mul hB haT1 (by linarith) (mul_nonneg (by norm_num) hβ)
  have e : (100 * Cord * (B₀ + 2) * Ab ^ 2 + 400 * Ab) * (1 + Lb) ^ 2 * β =
      (100 * D * u ^ 2 + 400 * (Ab * (1 + Lb) ^ 2)) * β := by
    rw [hD, hudef]; ring
  have h7 : u ≤ Ab * (1 + Lb) ^ 2 := by
    rw [hudef]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hAb0
  have h8 : (3 / 2 * (D * u) + 1) * β * (60 * u) + 7 / 2 * β * (61 * u) =
      (90 * D * u ^ 2 + 547 / 2 * u) * β := by ring
  have h9 : 90 * D * u ^ 2 + 547 / 2 * u ≤ 100 * D * u ^ 2 + 400 * (Ab * (1 + Lb) ^ 2) := by
    have : 0 ≤ D * u ^ 2 := mul_nonneg hD0 (sq_nonneg _)
    nlinarith
  rw [e]
  exact (add_le_add h5 h6).trans (h8.le.trans (mul_le_mul_of_nonneg_right h9 hβ))

/-- The powers of `𝔟` and of `l²` that bound the single errors are at most `𝔟^{−d/100}`. -/
private theorem sf_beta {𝔟 L : ℝ} (h𝔟 : 1 < 𝔟) (h𝔟L : 𝔟 ≤ L) :
    𝔟 ^ (-(dExp / 24)) ≤ 𝔟 ^ (-(dExp / 100)) ∧ tStar 𝔟 ≤ 𝔟 ^ (-(dExp / 100)) ∧
      0 ≤ tStar 𝔟 ∧ ∀ e : ℝ, e ≤ -1 → L ^ e ≤ 𝔟 ^ (-(dExp / 100)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hL1 : 1 ≤ L := h𝔟.le.trans h𝔟L
  refine ⟨Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [dExp]), ?_, ?_, fun e he => ?_⟩
  · unfold tStar
    exact Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [bcExp, kwExp, dExp])
  · unfold tStar
    exact Real.rpow_nonneg h𝔟0.le _
  · have h1 : L ^ e ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 he
    rw [Real.rpow_neg_one] at h1
    have h2 : L⁻¹ ≤ 𝔟⁻¹ := inv_anti₀ h𝔟0 h𝔟L
    have h3 : 𝔟⁻¹ ≤ 𝔟 ^ (-(dExp / 100)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [dExp])
    exact h1.trans (h2.trans h3)

/-- The field line along the path, with the error separated from the start error `δ₀`:
`‖ν − m/Y‖_∞ ≤ δ₀ + ε` at the state of stage `s` at the node `i'`, where `ε` bounds the drift over
the times of the window and the jumps and tests of its stages. -/
private theorem sf_field_path : ∃ C₁ A₁ Cord : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs δ₀ ε : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ N j : ℕ, j < N → k N ≤ n → gridTime g (k N) = 60 * Real.log 𝔪 →
      (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome →
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ δ₀) →
      (∀ r ≤ j, ∀ i, k r ≤ i →
        i < k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r → i < n →
        ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      (∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) →
      (∀ r ≤ j, StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) scObs'
        (scObs' ++ [kObs]) (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω r) →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
          (gridTime g (i + 1) - gridTime g i) <
          1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ) →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
          C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) →
      𝔟 ≤ (l : ℝ) ^ 2 → (N : ℝ) ≤ 60 * Real.log 𝔪 →
      (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) *
          (60 * Real.log 𝔪) +
        (3 / 2 * tStar 𝔟 + (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))) *
          (60 * Real.log 𝔪 + 1) ≤ ε →
    ∀ s i', s ≤ j + 1 → k s ≤ i' → i' ≤ k (s + 1) → (s = j + 1 → i' = k s) →
      (∀ i, k 0 ≤ i → i < i' → scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) →
      (∀ r ≤ s, scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
        (gridTime g (k r))) →
      ∀ x, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').ν x - m / (m.im : ℂ)‖ ≤ δ₀ + ε := by
  obtain ⟨C₁, A₁, Cord, hC₁, hA₁, hCord, hstage⟩ := sf_field_stage
  refine ⟨C₁, A₁, Cord, hC₁, hA₁, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs δ₀ ε m h g ℰ k ω hs hk N j hj hkN hsw hroot0
    hfield0 hdraw hjump htests hstepB hstepT h𝔟L hNT hsmall s i' hsj hlo hhi hlast hOrd hOrdP x
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have hY0 : 0 < m.im := by linarith [h.hY8]
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := lt_trans (by linarith) (lt_of_lt_of_le h𝔟1 h𝔟L)
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβ
  obtain ⟨-, -, htS0, -⟩ := sf_beta h𝔟1 h𝔟L
  have hβ0 : 0 ≤ β := Real.rpow_nonneg (by linarith) _
  set aF : ℝ := 3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ)) with haF
  set bF : ℝ := β + L ^ (-(4 : ℝ)) with hbF
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have haF0 : 0 ≤ aF := by
    have h1 : 0 ≤ 𝔟 ^ (-(dExp / 24)) := Real.rpow_nonneg (by linarith) _
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg hCord.le (by linarith)) h1)) (Real.rpow_nonneg hL0.le _)
  have hbF0 : 0 ≤ 3 / 2 * tStar 𝔟 + bF :=
    add_nonneg (mul_nonneg (by norm_num) htS0) (add_nonneg hβ0 (Real.rpow_nonneg hL0.le _))
  obtain ⟨hi'n, htime, hpath⟩ := sf_path h g ℰ k ω hs hk N j s i' hj hkN hsw hroot0 hdraw
    hjump hstepB hsj hlo hhi hlast hOrd
  have hker : ∀ r ≤ s, k r ≤ min (k (r + 1)) i' := fun r hr =>
    le_min (hk.monotone (Nat.le_succ r)) ((hk.monotone hr).trans hlo)
  have hjumpb : ∀ r ≤ s, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x -
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).ν x‖ ≤ 3 / 2 * tStar 𝔟 := by
    intro r hr
    have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome := by
      cases r with
      | zero => exact hroot0
      | succ r =>
        rw [← stageRunE_eq_pre]
        exact (hpath r (by omega)).1 _ (hk.monotone (Nat.le_succ r))
          (le_min le_rfl ((hk.monotone hr).trans hlo))
    have hp := sf_post E 𝔪 𝔟 ρ m g ℰ k ω r hroot (hjump r (by omega))
    have e1 : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x =
        (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x := by
      simp only [stageRunDataE, hp, Option.getD_some, baseData]
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hY0.ne')]
    rw [e1]
    refine (sf_jump_nu _ _ (hjump r (by omega)) x).trans ?_
    have hy := abs_le.1 ((sf_y hY0 (hOrdP r hr).1 x).trans h.hΔ)
    have hyb : |(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x| ≤ 3 / 2 :=
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mul_le_mul_of_nonneg_right hyb htS0
  have hst' : ∀ r ≤ s,
      ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')).ν x -
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x‖ ≤
      aF * (gridTime g (min (k (r + 1)) i') - gridTime g (k r)) + bF := by
    intro r hr
    rcases (hker r hr).eq_or_lt with h0 | h0
    · rw [← h0, sub_self, norm_zero, sub_self, mul_zero, zero_add]
      exact add_nonneg hβ0 (Real.rpow_nonneg hL0.le _)
    have hrj : r ≤ j := by
      by_contra hc
      have hrs : r = s := by omega
      have h1 := hlast (by omega)
      rw [← hrs] at h1
      have h2 := min_le_right (k (r + 1)) i'
      omega
    have hei : min (k (r + 1)) i' ≤ i' := min_le_right _ _
    obtain ⟨-, hOrdS, hstop⟩ := hpath r hr
    exact hstage l h g ℰ k ω hs hk r _ (hker r hr) (min_le_left _ _) (hei.trans hi'n)
      (fun i hi => htime i (hi.trans hei)) hOrdS hstop (htests r hrj) hstepT x
  have hind := sf_induct s
    (fun r => (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).ν x)
    (fun r => (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')).ν x)
    (fun r => (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).ν x)
    (fun r => gridTime g (k r)) (fun r => gridTime g (min (k (r + 1)) i'))
    (m / (m.im : ℂ)) (hfield0 x)
    (fun r hr => by
      have e : min (k (r + 1)) i' = k (r + 1) :=
        min_eq_left ((hk.monotone hr).trans hlo)
      rw [e]
      exact ⟨by rw [stageRunDataE_eq_pre], rfl⟩)
    hjumpb hst' s le_rfl
  have hes : min (k (s + 1)) i' = i' := min_eq_right hhi
  rw [hes] at hind
  have hsN : (s : ℝ) + 1 ≤ 60 * Real.log 𝔪 + 1 := by
    have : (s : ℝ) ≤ N := by exact_mod_cast le_trans hsj hj
    linarith
  have h1 : aF * (gridTime g i' - gridTime g (k 0)) ≤ aF * (60 * Real.log 𝔪) :=
    mul_le_mul_of_nonneg_left (by
      linarith [htime i' le_rfl, stb_time_nonneg g (k 0)]) haF0
  have h2 := mul_le_mul_of_nonneg_left hsN hbF0
  linarith

/-- The field line of the scalar step (§14.1): along a stage of the `ℰ`-process and across its
joins, `‖ν − m/Y‖_∞ ≤ Δ` at every node and every incoming state of the prefix. -/
theorem scField_line (aE cg Cg : ℝ) : ScLineStmtE (@ScFieldLine) aE cg Cg := by
  intro haE hcg _ CP Bs _ _ B₀ DS Ab aρ hB₀ _ hAb haρ Ca Cs Bc _ hCs _ jmax
  obtain ⟨C₁, A₁, Cord, hC₁, hA₁, hCord, hpath⟩ := sf_field_path
  refine ⟨7 * Cs, dExp / 200, by positivity, by norm_num [dExp], fun C ϑ hC hϑ hϑle L₀ hL₀ => ?_⟩
  have hB₀0 : 0 ≤ B₀ := le_trans (by norm_num) hB₀
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  obtain ⟨𝔪₁, -, henv⟩ := sf_env_ex aE cg Cg haE hcg B₀ Ab aρ C ϑ hB₀0 hAb haρ hCpos hϑ
  set K : ℝ := 4 / cg + 1 with hK
  have hK0 : 0 < K := by
    rw [hK]; linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hcg]
  have hKF0 : 0 ≤ 100 * Cord * (B₀ + 2) * Ab ^ 2 + 400 * Ab := by
    have h1 : 0 ≤ Ab := by linarith
    have h2 : 0 ≤ B₀ + 2 := by linarith
    positivity
  obtain ⟨M, hM1, hM⟩ := sf_small _ hKF0
  refine ⟨4 * (A₁ + aρ + 40),
    max 𝔪₁ (max (max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1) (M ^ Ab)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ _ hl32 hlB E hE m hm hgap n Ωs _ P _ g hmesh N k hk ℰ hs _
    ρ Δ s₀ K_ A B d₀ c₀ ξ Ord D Pre Join ω j hj hst hts hjn
  have h𝔪big : max (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁) + 1 ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪M : M ^ Ab ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  obtain ⟨h, h𝔪L, h𝔟L, h𝔟low, -⟩ :=
    henv 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 l hl32 hlB E hE m hm hgap
  have h𝔪2 : 2048 ≤ 𝔪 := h.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have h1big : 8000 / 3 * K ^ 18 < L := by
    have := le_max_left (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁)
    linarith
  have h2big : 2 * C₁ * K ^ A₁ < L := by
    have := le_max_right (8000 / 3 * K ^ 18) (2 * C₁ * K ^ A₁)
    linarith
  have hsteps := sf_steps g ω h𝔪1 hL1 hK0 (by linarith : 0 < C₁) hA₁ haρ h1big h2big hmesh
  -- the divisions and the start event
  have hsw : gridTime g (k N) = 60 * Real.log 𝔪 := hk.2.2.2.1
  have hk0n : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  obtain ⟨hroot0, hfield0, -, -⟩ := sf_start (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) g ℰ k ω
    hk0n hst
  have hdraw : ∀ r ≤ j, ∀ i, k r ≤ i →
      i < k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r → i < n →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
    fun r hr => (hts r hr).1.1
  have hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) :=
    fun r hr => (hjn r hr).1
  have hstepB : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * ρ :=
    fun i hi hd => (hsteps i hi hd).1
  have hstepT : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
          (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * (K * L) ^ (-A₁) * ρ ∧
        C₁ * (K * L) ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
            (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) :=
    fun i hi hd => (hsteps i hi hd).2
  -- the sizes of the errors
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβ
  obtain ⟨h24, htS, htS0, hLβ⟩ := sf_beta h𝔟1 h𝔟L
  have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟.le _
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hsmall : (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ))) *
        (60 * Real.log 𝔪) +
      (3 / 2 * tStar 𝔟 + (β + L ^ (-(4 : ℝ)))) * (60 * Real.log 𝔪 + 1) ≤ 𝔟 ^ (-ϑ) := by
    have hlogmb : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
      rw [← Real.log_rpow h𝔟]
      exact Real.log_le_log h𝔪0 h𝔪𝔟
    have hlogl' : Real.log l ≤ (B₀ + 1) * (Ab * Real.log 𝔟) := by
      have h1 : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
        rw [← Real.log_rpow h𝔪0]
        refine Real.log_le_log ?_ hlB
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
      exact h1.trans (mul_le_mul_of_nonneg_left hlogmb (by linarith))
    have h1 := sf_field_arith (β := β) (t := tStar 𝔟) (x := 𝔟 ^ (-(dExp / 24)))
      (y := L ^ (-(3 : ℝ))) (z := L ^ (-(4 : ℝ))) hCord.le hB₀0 hAb (Real.log_nonneg h𝔟1.le)
      hlog𝔪 hlogmb hlogl hlogl' (Real.rpow_nonneg h𝔟.le _) h24 htS0 htS
      (Real.rpow_nonneg hL0.le _) (hLβ _ (by norm_num)) (hLβ _ (by norm_num))
      (Real.rpow_nonneg hL0.le _)
    have hMb : M ≤ 𝔟 := by
      refine le_trans ?_ h𝔟low
      have h2 : (M ^ Ab) ^ (1 / Ab) = M := by
        rw [← Real.rpow_mul (by linarith), mul_one_div_cancel (by linarith), Real.rpow_one]
      rw [← h2]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h𝔪M
        (div_nonneg zero_le_one (by linarith))
    refine h1.trans ((hM 𝔟 hMb).trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by linarith)
  have hNT : (N : ℝ) ≤ 60 * Real.log 𝔪 := by
    have h1 := sf_stages g k hL₀ hk.2.2.2.2 N le_rfl
    have h2 := stb_time_nonneg g (k 0)
    linarith
  -- the field line along the path
  have hU : ∀ s i', s ≤ j + 1 → k s ≤ i' → i' ≤ k (s + 1) → (s = j + 1 → i' = k s) →
      (∀ i, k 0 ≤ i → i < i' → scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) →
      (∀ r ≤ s, scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
        (gridTime g (k r))) →
      ∀ x, ‖(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').ν x - m / (m.im : ℂ)‖ ≤ Δ := by
    intro s i' hsj hlo hhi hlast hOrd hOrdP x
    refine (hpath l h g ℰ k ω hs hk.1 N j hj hk.2.1 hsw hroot0 hfield0 hdraw hjump
      (fun r hr => (hts r hr).1) hstepB hstepT h𝔟L hNT hsmall s i' hsj hlo hhi hlast hOrd
      hOrdP x).trans ?_
    have h3 : Cs * m.im ^ (-(0.15 : ℝ)) ≤ C * m.im ^ (-(0.15 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hY0.le _)
    change _ ≤ C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
    linarith
  constructor
  · intro i hi hik hOrd hOrdP x
    set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · by_contra hc
        exact Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1) (k := s + 1)
          (by omega) (by omega) (not_lt.1 hc)
      · rw [h']
        exact lt_of_le_of_lt hik (hk.1 (Nat.lt_succ_self _))
    have hlast : s = j + 1 → i = k s := fun h' => le_antisymm (h' ▸ hik) hks
    have hres := hU s i hsj hks hlt.le hlast hOrd
      (fun r hr => hOrdP r ((hk.1.monotone hr).trans hks)) x
    rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk.1 ω s i hks hlt] at hres
    exact hres
  · intro j' hj1 hj' hOrd hOrdP x
    obtain ⟨s, rfl⟩ : ∃ s, j' = s + 1 := ⟨j' - 1, by omega⟩
    have hres := hU s (k (s + 1)) (by omega) (hk.1.monotone (Nat.le_succ s)) le_rfl
      (fun h' => by omega) (fun i hi hlt => hOrd i hi hlt) (fun r hr => hOrdP r (by omega)) x
    rw [stageRunDataE_eq_pre] at hres
    exact hres

/-! ### The nodes of the form lines -/

/-- The Laplacian of a positive solution is symmetric and kills constants. -/
private theorem sf_lap (d : RespData l) (hd : RootState d) :
    d.Lapᵀ = d.Lap ∧ d.Lap * constProj = 0 := by
  obtain ⟨-, hrow, hrev, -, hmass, -, -⟩ := field_markov d hd
  have hm : d.m ≠ 0 := hd.2.1.ne'
  have hT : ∀ x z, d.T0 x z = d.mass x * d.P x z := fun x z => by
    have h1 := (hmass x).ne'
    have h2 := (hmass z).ne'
    simp only [RespData.T0, RespData.P, RespData.D]
    field_simp
  have hsym : ∀ x z, d.T0 x z = d.T0 z x := fun x z => by rw [hT, hT, hrev]
  have hsum : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
    simp only [hT, ← Finset.mul_sum, hrow, mul_one]
  have hLT : d.Lapᵀ = d.Lap := by
    rw [RespData.Lap, transpose_sub, diagonal_transpose]
    congr 1
    ext x z
    exact hsym z x
  refine ⟨hLT, ?_⟩
  ext x z
  simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply]
  rw [← Finset.sum_mul]
  have h3 : ∑ c, d.Lap x c = 0 := by
    simp only [RespData.Lap, Matrix.sub_apply, of_apply, Finset.sum_sub_distrib]
    rw [hsum, Finset.sum_eq_single x (fun b _ hb => diagonal_apply_ne _ (Ne.symm hb))
      (fun h => absurd (Finset.mem_univ x) h), diagonal_apply_eq, sub_self]
  rw [h3, zero_mul]

/-- A complex matrix which is a sandwich with a real matrix killing constants on both sides kills
constants. -/
private theorem sf_kills {K : Matrix (Site l) (Site l) ℝ} (hK : K * constProj = 0)
    (hK' : constProj * K = 0) (X : Matrix (Site l) (Site l) ℂ) :
    K.map Complex.ofReal * X * K.map Complex.ofReal * constProj.map Complex.ofReal = 0 ∧
      constProj.map Complex.ofReal * (K.map Complex.ofReal * X * K.map Complex.ofReal) = 0 := by
  have h0 : (0 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal = 0 := by
    ext a b
    simp
  have h1 : K.map Complex.ofReal * constProj.map Complex.ofReal = 0 := by
    rw [← stb_ofReal_mul, hK, h0]
  have h2 : constProj.map Complex.ofReal * K.map Complex.ofReal = 0 := by
    rw [← stb_ofReal_mul, hK', h0]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.zero_mul, Matrix.zero_mul]

/-- The data of a node of a stage for the form lines: the drift of `𝒦` and the derivatives of `𝒦`
along the noise kill constants, and the form of the drift is `∑_a (Π₀f)_a²/c_a` up to
`2C_F(‖v‖_∞ + √ε + ε) + 4C_I(ε^{2/3} + ε + 𝔪^{−1/2})` times the reference form. -/
private theorem sf_node_form (cg Cg aE B₀ : ℝ) (hcg : 0 < cg) (haE : 0 < aE) (hB₀ : 0 ≤ B₀) :
    ∃ CF CI 𝔪F : ℝ, 0 < CF ∧ 0 < CI ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ V CP Bs : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m), 𝔪F ≤ 𝔪 → |E| ≤ 𝔪 ^ (-aE) → 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r i : ℕ, k r ≤ i → i < k (r + 1) → gridTime g i ≤ 60 * Real.log 𝔪 →
      stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i →
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    let X : RespData l → Matrix (Site l) (Site l) ℂ :=
      fun d => (offConstInv d.Lap).map fun r => (r : ℂ)
    let G := genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i)
    let D : Site l → Matrix (Site l) (Site l) ℂ := fun y => of fun a b =>
      fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b)
        (gridX g (1 / 𝔪) i ω) (Pi.single y 1)
    G * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * G = 0 ∧
      (∀ y, D y * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * D y = 0) ∧
      ∀ f : Site l → ℝ, |f ⬝ᵥ (G.map Complex.re *ᵥ f) -
          ∑ a, (offConst *ᵥ f) a ^ 2 / d.mass a| ≤
        (2 * (CF * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m)) +
            4 * (CI * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))))) *
          (f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i) *ᵥ f)) := by
  have ha : 0 < 1 * (2 * B₀ + 64) := by linarith
  obtain ⟨CF, hCF, HF⟩ := cl_forms' (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num) ha
  obtain ⟨CI, 𝔪F, hCI, HI⟩ := cl_inverse' (4 / 3) (1 * (2 * B₀ + 64)) cg Cg aE (B₀ + 1)
    (by norm_num) ha hcg haE
  refine ⟨CF, CI, 𝔪F, hCF, hCI, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ V CP Bs m h h𝔪F hE hl4 g ℰ k ω hs hk r i hji hij ht hord d X G D
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨hst, hbd, hbs, ⟨T, hT⟩, hRSd, hQ, hy, hε, hε0, hunit⟩ :=
    sf_bundle h g ℰ k ω hs hk r i hji hij ht hord
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U V ρ p with hU
  have hst' := hst
  obtain ⟨hRS, -, -, -, hbr, hpU, -, -⟩ := hst'
  set F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ :=
    fun q => (baseBranch H0 E (1 / 𝔪) m.im ν q).Lap with hFdef
  have hFp : F p = d.Lap := by
    change (baseBranch H0 E (1 / 𝔪) m.im ν p).Lap = d.Lap
    rw [hbd]
  have hV1 : 1 ≤ V := hT.one_le
  have hγY : 1 / 𝔪 * m.im ≤ V ^ 2 := by
    have h1 : 1 / 𝔪 * m.im ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
      exact h.hYm
    exact h1.trans (one_le_pow₀ hV1)
  have hF : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) U := fun a b =>
    ((be_cap_lap hT hγ hY0 hγY a b).2.1).of_le (by norm_num)
  have hsym : ∀ q ∈ U, (F q)ᵀ = F q := fun q hq => (stb_lap (Y := m.im) hRS hγ hY0 hbr hq).1
  have hPi : ∀ q ∈ U, F q * constProj = 0 := fun q hq => (stb_lap (Y := m.im) hRS hγ hY0 hbr hq).2
  have hdet : IsUnit (F p + constProj).det := by rw [hFp]; exact hunit
  have hLT : d.Lapᵀ = d.Lap := by rw [← hFp]; exact hsym p hpU
  have hLP : d.Lap * constProj = 0 := by rw [← hFp]; exact hPi p hpU
  obtain ⟨hKP, hLK, hKL, hKT⟩ := stb_K hLT hLP hunit
  set K := offConstInv d.Lap with hKdef
  have hPK : constProj * K = 0 := stb_PX hKT hKP
  set Kc : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun q => (offConstInv (F q)).map Complex.ofReal with hKc
  have hKcp : Kc p = K.map Complex.ofReal := by
    change (offConstInv (F p)).map Complex.ofReal = _
    rw [hFp]
  set Fc : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ :=
    fun q => (F q).map Complex.ofReal with hFc
  have hFcp : Fc p = d.Lap.map Complex.ofReal := by
    change (F p).map Complex.ofReal = _
    rw [hFp]
  have hobs : baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀ = Kc := rfl
  have hGform : G = -(Kc p * genM (1 / 𝔪) Fc p * Kc p) +
      ∑ y, Kc p * noiseM (1 / 𝔪) Fc p y * Kc p * noiseM (1 / 𝔪) Fc p y * Kc p :=
    (offConstInv_rule hγ.le hbr.1 hpU hF hsym hPi hdet).2
  have hKn := fun y => stb_K_noise hγ hbr.1 hpU hF hsym hPi hdet y
  set Nr : Site l → Matrix (Site l) (Site l) ℝ :=
    fun y => (noiseM (1 / 𝔪) Fc p y).map Complex.re with hNr
  have hNreal : ∀ y, noiseM (1 / 𝔪) Fc p y = (Nr y).map Complex.ofReal := by
    intro y
    ext a b
    simp only [hNr, hFc, noiseM, noiseCoef, of_apply, Matrix.map_apply]
    rw [stb_fderiv_ofReal (fun Z => F (Z, p.2) a b), ← Complex.ofReal_mul, Complex.ofReal_re]
  have hNsym : ∀ y, (Nr y)ᵀ = Nr y := by
    intro y
    ext a b
    simp only [transpose_apply, hNr, hFc, noiseM, noiseCoef, of_apply, Matrix.map_apply]
    have hopen : IsOpen {Z : Site l → ℝ | (Z, p.2) ∈ U} :=
      hbr.1.preimage (continuous_id.prodMk continuous_const)
    have hev : (fun Z => ((F (Z, p.2) b a : ℝ) : ℂ)) =ᶠ[nhds p.1]
        fun Z => ((F (Z, p.2) a b : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds (show (p.1, p.2) ∈ U from hpU)] with Z hZ
      have h1 := congrFun (congrFun (hsym _ hZ) a) b
      simp only [transpose_apply] at h1
      rw [h1]
    rw [hev.fderiv_eq]
  -- the drift kills constants
  have hG0 : G * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * G = 0 := by
    have h1 := fun X' => sf_kills hKP hPK X'
    have e : G = K.map Complex.ofReal * (-(genM (1 / 𝔪) Fc p) +
        ∑ y, noiseM (1 / 𝔪) Fc p y * K.map Complex.ofReal * noiseM (1 / 𝔪) Fc p y) *
        K.map Complex.ofReal := by
      rw [hGform, hKcp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact h1 _
  have hD : ∀ y, D y = ((-(Real.sqrt (remVar (1 / 𝔪) p.2))⁻¹) •
        (K * Nr y * K)).map Complex.ofReal ∧ (K * Nr y * K) * constProj = 0 ∧
      constProj * (K * Nr y * K) = 0 := by
    intro y
    obtain ⟨h1, h2, h3⟩ := hKn y
    rw [hFp] at h1 h2 h3
    have hR1 : (K * Nr y * K) * constProj = 0 := h3
    have hR2 : constProj * (K * Nr y * K) = 0 := stb_PX h2 h3
    refine ⟨?_, hR1, hR2⟩
    have hβ : 0 < remVar (1 / 𝔪) p.2 := mul_pos hγ (Real.exp_pos _)
    have hsq : (Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
    have hfun : ∀ a b, (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b) =
        fun Z => Kc (Z, p.2) a b := by
      intro a b
      funext Z
      rw [stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij X Z, ← hH0, ← hν₀, hobs]
    ext a b
    have h4 : noiseM (1 / 𝔪) Kc p y a b =
        ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) *
          fderiv ℝ (fun Z => Kc (Z, p.2) a b) p.1 (Pi.single y 1) := rfl
    have h6 : noiseM (1 / 𝔪) Kc p y =
        ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) • ((-(Real.sqrt (remVar (1 / 𝔪) p.2))⁻¹) •
          (K * Nr y * K)).map Complex.ofReal := h1
    rw [h6, Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      at h4
    have h5 : fderiv ℝ (fun Z => Kc (Z, p.2) a b) p.1 (Pi.single y 1) =
        (((-(Real.sqrt (remVar (1 / 𝔪) p.2))⁻¹) * (K * Nr y * K) a b : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (show ((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) ≠ 0 by
        exact_mod_cast hsq)
      exact h4.symm
    change fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b) p.1
      (Pi.single y 1) = _
    rw [hfun a b, h5]
    rfl
  refine ⟨hG0.1, hG0.2, fun y => ?_, fun f => ?_⟩
  · obtain ⟨e, h1, h2⟩ := hD y
    have h0 : (0 : Matrix (Site l) (Site l) ℝ).map Complex.ofReal = 0 := by
      ext a b
      simp
    rw [e]
    constructor
    · rw [← stb_ofReal_mul, Matrix.smul_mul, h1, smul_zero, h0]
    · rw [← stb_ofReal_mul, Matrix.mul_smul, h2, smul_zero, h0]
  -- the form of the drift
  set g' := offConst *ᵥ f with hg'
  set q := f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i) *ᵥ f) with hq
  set Uf := stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i) with hUf
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg h.hm h.hfree
    (gridTime g i) ht0
  obtain ⟨h0T, -, h0P, -⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg h.hm h.hfree 0 le_rfl
  have hUs : LoewnerLe Uf ((2 * V) • offConst) := by
    have h1 := h.hcV _ ht0 ht
    have h2 : ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m)⁻¹ *
        (Real.exp (gridTime g i) - 1) ≤ V := by
      rwa [sf_c0 (l := l) (E := E) h𝔪0 hY0]
    exact stb_refU_le h0T h0P h.hUV h2
  have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m d (gridTime g i) := by
    have e : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
      stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
    rw [e]
    exact hord.2
  have hΔ0 : 0 ≤ C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) := by
    have h1 := hO.1 0
    exact (norm_nonneg _).trans h1
  obtain ⟨-, -, -, hK0, hKlo, hKhi⟩ := stb_Kd hUT hU0 hUP hUdet hLT hLP hΔ0 h.hΔ
    (t := 2 * V) (by linarith) hUs hO.2.1 hO.2.2.1
  have hq0 : 0 ≤ q := by
    have := hU0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  set w := K *ᵥ f with hw
  have hKf : w ⬝ᵥ (d.Lap *ᵥ w) = f ⬝ᵥ (K *ᵥ f) := by
    have h1 := stb_dot_conj K d.Lap f
    rw [hKT] at h1
    rw [hw, ← h1]
    congr 2
    rw [hKL, offConst, Matrix.sub_mul, Matrix.one_mul, hPK, sub_zero]
  have hKfq : f ⬝ᵥ (K *ᵥ f) ≤ 2 * q := by
    have := hKhi f
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  set Γ : Matrix (Site l) (Site l) ℂ := diagonal fun x => (((d.mass x)⁻¹ : ℝ) : ℂ) with hΓ
  set Lc := Fc p with hLc
  set R := genM (1 / 𝔪) Fc p + Lc * Γ * Lc with hR
  have hRb : ‖(fun i => (w i : ℂ)) ⬝ᵥ (R *ᵥ fun i => (w i : ℂ))‖ ≤
      CF * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) *
        (w ⬝ᵥ (d.Lap *ᵥ w)) := by
    have h1 := HF l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst w
    rw [hbd] at h1
    exact h1
  have hLKc : K.map Complex.ofReal * Lc = (offConst : Matrix (Site l) (Site l) ℝ).map
      Complex.ofReal := by
    change K.map Complex.ofReal * Fc p = _
    rw [show Fc p = d.Lap.map Complex.ofReal from hFcp, ← stb_ofReal_mul, hKL]
  have hKLc : Lc * K.map Complex.ofReal = (offConst : Matrix (Site l) (Site l) ℝ).map
      Complex.ofReal := by
    change Fc p * K.map Complex.ofReal = _
    rw [show Fc p = d.Lap.map Complex.ofReal from hFcp, ← stb_ofReal_mul, hLK]
  have hGsplit : G = (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal * Γ *
        (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal -
        K.map Complex.ofReal * R * K.map Complex.ofReal +
        ∑ y, K.map Complex.ofReal * (Nr y).map Complex.ofReal * K.map Complex.ofReal *
          (Nr y).map Complex.ofReal * K.map Complex.ofReal := by
    have e1 : genM (1 / 𝔪) Fc p = R - Lc * Γ * Lc := by rw [hR]; abel
    have e2 : K.map Complex.ofReal * (Lc * Γ * Lc) * K.map Complex.ofReal =
        (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal * Γ *
          (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal := by
      calc K.map Complex.ofReal * (Lc * Γ * Lc) * K.map Complex.ofReal
          = (K.map Complex.ofReal * Lc) * Γ * (Lc * K.map Complex.ofReal) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLKc, hKLc]
    rw [hGform, hKcp, e1, Matrix.mul_sub, Matrix.sub_mul, e2, neg_sub]
    simp only [hNreal]
  set fc : Site l → ℂ := fun x => ((f x : ℝ) : ℂ) with hfc
  have hsymC : ∀ (A : Matrix (Site l) (Site l) ℝ), Aᵀ = A → ∀ (Y : Matrix (Site l) (Site l) ℂ)
      (u : Site l → ℝ), (fun x => ((u x : ℝ) : ℂ)) ⬝ᵥ ((A.map Complex.ofReal * Y *
        A.map Complex.ofReal) *ᵥ fun x => ((u x : ℝ) : ℂ)) =
      (fun x => (((A *ᵥ u) x : ℝ) : ℂ)) ⬝ᵥ (Y *ᵥ fun x => (((A *ᵥ u) x : ℝ) : ℂ)) := by
    intro A hA Y u
    have h1 : (A.map Complex.ofReal)ᵀ = A.map Complex.ofReal := by
      ext a b
      have := congrFun (congrFun hA a) b
      simp only [transpose_apply] at this
      simp [this]
    rw [← mulVec_mulVec, ← mulVec_mulVec, sf_ofReal_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, h1, sf_ofReal_mulVec]
  have hform1 : fc ⬝ᵥ (((offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal * Γ *
      (offConst : Matrix (Site l) (Site l) ℝ).map Complex.ofReal) *ᵥ fc) =
      ((∑ a, g' a ^ 2 / d.mass a : ℝ) : ℂ) := by
    rw [hfc, hsymC offConst stb_proj.2.2.2.2.2 Γ f, ← hg']
    simp only [dotProduct, hΓ, mulVec_diagonal]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by ring
  have hform2 : fc ⬝ᵥ ((K.map Complex.ofReal * R * K.map Complex.ofReal) *ᵥ fc) =
      (fun x => ((w x : ℝ) : ℂ)) ⬝ᵥ (R *ᵥ fun x => ((w x : ℝ) : ℂ)) := by
    rw [hfc, hsymC K hKT R f]
  have hform3 : ∀ y, fc ⬝ᵥ ((K.map Complex.ofReal * (Nr y).map Complex.ofReal *
      K.map Complex.ofReal * (Nr y).map Complex.ofReal * K.map Complex.ofReal) *ᵥ fc) =
      (((Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) : ℝ) : ℂ) := by
    intro y
    have e : K.map Complex.ofReal * (Nr y).map Complex.ofReal * K.map Complex.ofReal *
        (Nr y).map Complex.ofReal * K.map Complex.ofReal =
        K.map Complex.ofReal * ((Nr y).map Complex.ofReal * K.map Complex.ofReal *
          (Nr y).map Complex.ofReal) * K.map Complex.ofReal := by
      simp only [Matrix.mul_assoc]
    rw [e, hfc, hsymC K hKT _ f, ← hw, hsymC (Nr y) (hNsym y) _ w, sf_ofReal_mulVec,
      sf_ofReal_dot]
  have hform : f ⬝ᵥ (G.map Complex.re *ᵥ f) = (∑ a, g' a ^ 2 / d.mass a) -
      ((fun x => ((w x : ℝ) : ℂ)) ⬝ᵥ (R *ᵥ fun x => ((w x : ℝ) : ℂ))).re +
      ∑ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) := by
    rw [sf_re_form, ← hfc, hGsplit, add_mulVec, sub_mulVec, sum_mulVec, dotProduct_add,
      dotProduct_sub, dotProduct_sum, hform1, hform2]
    simp only [hform3, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  -- the bounds
  set δR := CF * (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) with hδR
  set δI := CI * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) with hδI
  have hsup0 : 0 ≤ supNorm d.v := Real.iSup_nonneg fun _ => norm_nonneg _
  have hδR0 : 0 ≤ δR :=
    mul_nonneg hCF.le (add_nonneg (add_nonneg hsup0 (Real.sqrt_nonneg _)) hε0)
  have hδI0 : 0 ≤ δI := mul_nonneg hCI.le (add_nonneg (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
    (Real.rpow_nonneg h𝔪0.le _))
  have hB1 : |((fun x => ((w x : ℝ) : ℂ)) ⬝ᵥ (R *ᵥ fun x => ((w x : ℝ) : ℂ))).re| ≤
      2 * δR * q := by
    refine (Complex.abs_re_le_norm _).trans (hRb.trans ?_)
    rw [hKf]
    have := mul_le_mul_of_nonneg_left hKfq hδR0
    linarith
  have hB2 : 0 ≤ ∑ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) ∧
      ∑ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) ≤ 4 * δI * q := by
    refine ⟨Finset.sum_nonneg fun y _ => ?_, ?_⟩
    · have := hK0 (Nr y *ᵥ w)
      rwa [Matrix.zero_mulVec, dotProduct_zero] at this
    have hcl := (HI 𝔪 h𝔪F l hl4 h.hlB E hE m h.hm h.hfree H0 ν U p hst ht0
      (by rw [hbd]; exact fun x => ⟨(hy x).1, by linarith [(hy x).2]⟩)
      (by rw [hbd]; exact hKlo) (by rw [hbd]; exact hKhi)).1
    rw [hbd] at hcl
    have h1 : ∀ y, (Nr y *ᵥ w) ⬝ᵥ (K *ᵥ (Nr y *ᵥ w)) ≤
        2 * (w ⬝ᵥ ((Nr y * Uf * Nr y) *ᵥ w)) := by
      intro y
      have h2 := hKhi (Nr y *ᵥ w)
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
      have h3 := stb_dot_conj (Nr y) Uf w
      rw [hNsym y] at h3
      rw [h3]
      exact h2
    have h4 : ∑ y, w ⬝ᵥ ((Nr y * Uf * Nr y) *ᵥ w) ≤ δI * (w ⬝ᵥ (d.Lap *ᵥ w)) := by
      have h5 := hcl w
      rw [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul] at h5
      exact h5
    refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
    rw [← Finset.mul_sum]
    rw [hKf] at h4
    have h6 := mul_le_mul_of_nonneg_left hKfq hδI0
    linarith
  rw [hform]
  have h7 := abs_le.1 hB1
  rw [abs_le]
  have h8 : (2 * δR + 4 * δI) * q = 2 * δR * q + 4 * δI * q := by ring
  have h9 : 0 ≤ 4 * δI * q := by positivity
  have h10 : 0 ≤ 2 * δR * q := by positivity
  constructor
  · rw [show 2 * δR + 4 * δI = 2 * δR + 4 * δI from rfl]
    linarith [hB2.1]
  · linarith [hB2.2]

/-! ### The unit time windows of a stage -/

/-- The grid times are strictly increasing up to the last node. -/
private theorem sf_time_lt {n : ℕ} (g : GridNodes n) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    gridTime g i < gridTime g j := by
  have hin : i < n := by omega
  have h1 := stb_stepVar_pos g (γ := 1) one_pos hin
  have h2 := (stb_stepVar g (γ := 1) zero_le_one i).2
  have h3 : 0 < gridTime g (i + 1) - gridTime g i :=
    pos_of_mul_pos_right (lt_of_lt_of_le h1 h2)
      (by unfold remVar; positivity)
  have h4 := stb_time_mono g (show i + 1 ≤ j by omega)
  linarith

/-- The invariance tests (13.14) on the unit time windows of a stage give
`|f·(Re P)f| ≤ ⌈2L₀⌉·8·tol·f·U_{t_e}f` for the primitive `P` of `𝒦` from the first node of the
stage up to the node `e`. -/
private theorem sf_windows {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ cg Cg L₀ tol : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hfree : FreeGapHyp l 𝔪 E m cg Cg) (hY : 0 < m.im)
    (g : GridNodes n) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (r e : ℕ) (hre : k r ≤ e) (her : e ≤ k (r + 1)) (hen : e ≤ n)
    (hlen : gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀) (htol : 0 ≤ tol)
    (hstop : e ≤ k r + stageStop (OK ω) k r)
    (htest : InvTestOKE E 𝔪 𝔟 ρ m g ℰ k OK L₀ tol ω r) (f : Site l → ℝ) :
    |f ⬝ᵥ ((gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r kObs) ω (k r) e).map
        Complex.re *ᵥ f)| ≤
      (⌈2 * L₀⌉₊ : ℝ) *
        (8 * tol * (f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g e) *ᵥ f))) := by
  classical
  set F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r kObs with hF
  set q : ℝ → ℝ := fun t => f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m t *ᵥ f) with hq
  have hq0 : ∀ t, 0 ≤ t → 0 ≤ q t := by
    intro t ht
    obtain ⟨-, hU0, -, -⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hfree t ht
    have := hU0 f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  set s0 := gridTime g (k r) with hs0
  set Pred : ℕ → ℕ → Prop := fun w i => k r ≤ i ∧ (e ≤ i ∨ (w : ℝ) ≤ gridTime g i - s0)
    with hPred
  have hex : ∀ w, ∃ i, Pred w i := fun w => ⟨e, hre, Or.inl le_rfl⟩
  set c : ℕ → ℕ := fun w => Nat.find (hex w) with hc
  have hcspec : ∀ w, Pred w (c w) := fun w => Nat.find_spec (hex w)
  have hcle : ∀ w, c w ≤ e := fun w => Nat.find_min' (hex w) ⟨hre, Or.inl le_rfl⟩
  have hc0 : c 0 = k r := by
    refine le_antisymm (Nat.find_min' (hex 0) ⟨le_rfl, Or.inr ?_⟩) (hcspec 0).1
    rw [Nat.cast_zero, ← hs0, sub_self]
  have hcm : ∀ w, c w ≤ c (w + 1) := fun w => by
    have h1 := hcspec (w + 1)
    refine Nat.find_min' (hex w) ⟨h1.1, h1.2.imp id fun h => le_trans ?_ h⟩
    exact_mod_cast Nat.le_succ w
  set M : ℕ := ⌈2 * L₀⌉₊ with hM
  have hML : 2 * L₀ ≤ (M : ℝ) := Nat.le_ceil _
  have hcM : c M = e := by
    refine le_antisymm (hcle M) ?_
    by_contra hcon
    rw [not_le] at hcon
    rcases (hcspec M).2 with h | h
    · omega
    · have h1 := sf_time_lt g hcon hen
      have h2 := stb_time_mono g her
      linarith
  have hsum : ∀ W : ℕ, ∑ w ∈ Finset.range W, gridPrimitive g (1 / 𝔪) F ω (c w) (c (w + 1)) =
      gridPrimitive g (1 / 𝔪) F ω (c 0) (c W) := by
    intro W
    have hmono : Monotone c := monotone_nat_of_le_succ hcm
    induction W with
    | zero => simp [gridPrimitive]
    | succ W ih =>
      rw [Finset.sum_range_succ, ih]
      unfold gridPrimitive
      exact Finset.sum_Ico_consecutive _ (hmono (Nat.zero_le W)) (hcm W)
  have hwin : ∀ w < M, |f ⬝ᵥ ((gridPrimitive g (1 / 𝔪) F ω (c w) (c (w + 1))).map Complex.re
      *ᵥ f)| ≤ 8 * tol * q (gridTime g e) := by
    intro w hw
    have hqe : 0 ≤ 8 * tol * q (gridTime g e) :=
      mul_nonneg (mul_nonneg (by norm_num) htol) (hq0 _ (stb_time_nonneg g e))
    rcases (hcm w).eq_or_lt with h | h
    · have h0 : gridPrimitive g (1 / 𝔪) F ω (c w) (c (w + 1)) = 0 := by
        rw [← h]
        simp [gridPrimitive]
      have h1 : (0 : Matrix (Site l) (Site l) ℂ).map Complex.re = 0 := by
        ext a b
        simp
      rw [h0, h1, Matrix.zero_mulVec, dotProduct_zero, abs_zero]
      exact hqe
    have hcwe : c w < e := lt_of_lt_of_le h (hcle _)
    have hlo : s0 + w ≤ gridTime g (c w) := by
      rcases (hcspec w).2 with h1 | h1
      · omega
      · linarith
    set rw' := min (s0 + ((w + 1 : ℕ) : ℝ)) (gridTime g (k (r + 1))) with hrw
    have hwindow : ∀ i ∈ Finset.Ico (c w) (c (w + 1)),
        rw' - 1 ≤ gridTime g i ∧ gridTime g i ≤ rw' := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hkri : k r ≤ i := (hcspec w).1.trans hi1
      have hie : i < e := lt_of_lt_of_le hi2 (hcle _)
      have h1 : ¬ Pred (w + 1) i := Nat.find_min (hex (w + 1)) hi2
      have h2 : gridTime g i - s0 < ((w + 1 : ℕ) : ℝ) := by
        by_contra hcon
        exact h1 ⟨hkri, Or.inr (not_lt.1 hcon)⟩
      have h3 := stb_time_mono g (show i ≤ k (r + 1) by omega)
      have h4 := stb_time_mono g hi1
      have h5 : rw' ≤ s0 + ((w + 1 : ℕ) : ℝ) := min_le_left _ _
      refine ⟨?_, le_min (by linarith) h3⟩
      push_cast at h5
      linarith
    have htst := htest (w + 1) (by omega) (by omega) (c w) (c (w + 1)) (hcspec w).1 (hcm w)
      ((hcle _).trans hstop) hwindow
    have h1 := htst.1 f
    have h2 := htst.2 f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    rw [neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    have h3 : |f ⬝ᵥ ((gridPrimitive g (1 / 𝔪) F ω (c w) (c (w + 1))).map Complex.re *ᵥ f)| ≤
        tol * q rw' := abs_le.2 ⟨h2, h1⟩
    have hwc := hwindow (c w) (Finset.mem_Ico.2 ⟨le_rfl, h⟩)
    have h4 : rw' ≤ gridTime g (c w) + 1 := by
      have h5 : rw' ≤ s0 + ((w + 1 : ℕ) : ℝ) := min_le_left _ _
      push_cast at h5
      linarith
    have h6 := (refU_comparable 𝔪 h𝔪 l E m cg Cg hcg hm hfree
      (s := gridTime g (c w)) (r := rw') (stb_time_nonneg g _) hwc.2 h4).2 f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h6
    have h7 : 1 + 4 * (Real.exp 1 - 1) ≤ 8 := by
      have := Real.exp_one_lt_d9
      linarith
    have h8 : q (gridTime g (c w)) ≤ q (gridTime g e) :=
      sf_U_mono (l := l) (E := E) h𝔪 hY (stb_time_mono g hcwe.le) f
    have h9 : q rw' ≤ 8 * q (gridTime g e) :=
      h6.trans (mul_le_mul h7 h8 (hq0 _ (stb_time_nonneg g _)) (by norm_num))
    refine h3.trans ?_
    calc tol * q rw' ≤ tol * (8 * q (gridTime g e)) := mul_le_mul_of_nonneg_left h9 htol
      _ = 8 * tol * q (gridTime g e) := by ring
  have htot : gridPrimitive g (1 / 𝔪) F ω (k r) e =
      ∑ w ∈ Finset.range M, gridPrimitive g (1 / 𝔪) F ω (c w) (c (w + 1)) := by
    rw [hsum, hc0, hcM]
  have hre' : (gridPrimitive g (1 / 𝔪) F ω (k r) e).map Complex.re =
      ∑ w ∈ Finset.range M,
        (gridPrimitive g (1 / 𝔪) F ω (c w) (c (w + 1))).map Complex.re := by
    rw [htot]
    ext a b
    simp only [Matrix.map_apply, Matrix.sum_apply, Complex.re_sum]
  rw [hre', sum_mulVec, dotProduct_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun w hw => hwin w (Finset.mem_range.1 hw)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The form lines along a stage -/

/-- The change of `𝒦` along a stage, up to the change of the reference:
`|f·(Δ𝒦 − ΔU)f| ≤ (3δ + μ)Δq + ((2C_F(C(1 + log l) + 2) + 16C_I)β·Δt + 8⌈2L₀⌉β + 2l^{−2})q_{t_e}`
with `q_t = f·U_t f`. -/
private theorem sf_form_stage (cg Cg aE B₀ : ℝ) (hcg : 0 < cg) (haE : 0 < aE) (hB₀ : 0 ≤ B₀) :
    ∃ C₁ A₁ CF CI Cord 𝔪F : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < CF ∧ 0 < CI ∧ 0 < Cord ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ V CP Bs β δ μ L₀ : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m), 𝔪F ≤ 𝔪 → |E| ≤ 𝔪 ^ (-aE) → 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ r e : ℕ, k r < e → e ≤ k (r + 1) → e ≤ n →
      (∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪) →
      (∀ i, k r ≤ i → i < e → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) →
      e - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r →
      StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) scObs'
        (scObs' ++ [kObs]) β (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω r →
      InvTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) L₀ β ω r →
      RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e) →
      gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀ →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
          C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) →
      60 * Real.log 𝔪 ≤ (l : ℝ) ^ 2 → 4 ≤ (l : ℝ) ^ 2 → 0 ≤ β →
      𝔟 ^ (-(dExp / 24)) ≤ β → 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 2 * β →
      (∀ i, k r ≤ i → i < e → ∀ x, |(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).y x - 1| ≤ δ) →
      0 ≤ δ → δ ≤ 1 / 8 → (∀ i, gridTime g (i + 1) - gridTime g i ≤ μ) → 0 ≤ μ →
    ∀ f : Site l → ℝ,
      let q : ℝ → ℝ := fun t => f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m t *ᵥ f)
      |f ⬝ᵥ (offConstInv (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e).Lap *ᵥ f) -
          f ⬝ᵥ (offConstInv (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).Lap *ᵥ f) -
          (q (gridTime g e) - q (gridTime g (k r)))| ≤
        (3 * δ + μ) * (q (gridTime g e) - q (gridTime g (k r))) +
          ((2 * CF * (Cord * (1 + Real.log l) + 2) + 16 * CI) * β *
              (gridTime g e - gridTime g (k r)) +
            (8 * (⌈2 * L₀⌉₊ : ℝ) * β + 2 * ((l : ℝ) ^ 2)⁻¹)) * q (gridTime g e) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, htele⟩ := sf_tele
  obtain ⟨CF, CI, 𝔪F, hCF, hCI, hnode⟩ := sf_node_form cg Cg aE B₀ hcg haE hB₀
  obtain ⟨Cord, hCord, Hord⟩ := ord_basic
  refine ⟨C₁, A₁, CF, CI, Cord, 𝔪F, hC₁, hA₁, hCF, hCI, hCord, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ V CP Bs β δ μ L₀ m h h𝔪F hE hl4 g ℰ k ω hs hk r e hre her hen
    htime hord hstop htest hinv hRSB hlen hsteps hTL hL4 hβ0 h24 h𝔪β hy hδ0 hδ hmesh hμ0 f q
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := by linarith
  set s := k r with hs'
  set A := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r s with hA
  set B := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e with hB
  set X : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => (offConstInv d.Lap).map Complex.ofReal with hX
  set G : ℕ → Matrix (Site l) (Site l) ℂ := fun i =>
    genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
      ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) with hG
  set D : ℕ → Site l → Matrix (Site l) (Site l) ℂ := fun i y => of fun a b =>
    fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i Z a b)
      (gridX g (1 / 𝔪) i ω) (Pi.single y 1) with hD
  have hN : ∀ i, s ≤ i → i < e →
      G i * constProj.map Complex.ofReal = 0 ∧ constProj.map Complex.ofReal * G i = 0 ∧
      (∀ y, D i y * constProj.map Complex.ofReal = 0 ∧
        constProj.map Complex.ofReal * D i y = 0) ∧
      ∀ f' : Site l → ℝ, |f' ⬝ᵥ ((G i).map Complex.re *ᵥ f') -
          ∑ a, (offConst *ᵥ f') a ^ 2 / (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass a| ≤
        (2 * (CF * (supNorm (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).v +
            Real.sqrt ((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m) +
            (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m)) +
          4 * (CI * (((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m) ^ (2 / 3 : ℝ) +
            (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).J 0 /
              (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m + 𝔪 ^ (-(1 / 2 : ℝ))))) *
          (f' ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i) *ᵥ f')) := by
    intro i hi1 hi2
    exact hnode l h h𝔪F hE hl4 g ℰ k ω hs hk r i hi1 (by omega) (htime i hi2.le) (hord i hi1 hi2)
  -- the telescoping and the second-order sum
  have hXmem : X ∈ baseObs (l := l) 0 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have htel := htele l h g ℰ k ω hs hk r e hre.le her hen htime hord (κ := L ^ (-(3 : ℝ)))
    (fun i hi hie => (hsteps i (by omega) (htest.1 i hi (by omega) (by omega))).1)
    (fun i hi hie => (hsteps i (by omega) (htest.1 i hi (by omega) (by omega))).2) X hXmem
  have hchaos : ∀ a b, ‖scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b‖ ≤ L ^ (-(4 : ℝ)) :=
      fun a b =>
    htest.2.2 kObs (List.mem_append_right _ (List.mem_singleton_self _)) s e le_rfl hre.le
      (by omega) a b
  set Dm : Matrix (Site l) (Site l) ℂ :=
    of fun a b => scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b with hDm
  set Pm : Matrix (Site l) (Site l) ℂ :=
    gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω s e with hPm
  have hDmsum : Dm = ∑ i ∈ Finset.Ico s e,
      ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) • G i := by
    ext a b
    simp only [hDm, of_apply, scalarField_drift, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hG, hs']
  set Mm : Matrix (Site l) (Site l) ℝ := (X B - X A - Dm - Pm).map Complex.re with hMm
  set τ : ℝ := L ^ (-(4 : ℝ)) + L ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) with hτ
  have hMent : ∀ a b, |Mm a b| ≤ τ := by
    intro a b
    rw [hMm, Matrix.map_apply]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h1 := htel a b
    have h2 := hchaos a b
    have h3 : (X B - X A - Dm - Pm) a b = (X B a b - X A a b -
        scalarField_drift E 𝔪 𝔟 ρ m g ℰ k ω r e X a b - Pm a b -
        scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b) +
        scalarField_chaos E 𝔪 𝔟 ρ m g ℰ k ω r e X a b := by
      simp only [Matrix.sub_apply, hDm, of_apply]
      ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have h4 : gridTime g e - gridTime g s ≤ 60 * Real.log 𝔪 := by
      linarith [htime e le_rfl, stb_time_nonneg g s]
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hL0.le (-(3 : ℝ)))
    have h6 := h1.trans h5
    rw [hτ]
    linarith
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have h1 := Real.rpow_nonneg hL0.le (-(4 : ℝ))
    have h2 := Real.rpow_nonneg hL0.le (-(3 : ℝ))
    positivity
  have hLτ : L * τ ≤ L⁻¹ ^ 3 + L⁻¹ := by
    have h3 : L ^ (-(3 : ℝ)) = L⁻¹ ^ 3 := by
      rw [Real.rpow_neg hL0.le, inv_pow]
      norm_num
    have h4 : L ^ (-(4 : ℝ)) = L⁻¹ ^ 4 := by
      rw [Real.rpow_neg hL0.le, inv_pow]
      norm_num
    have h5 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
    have h6 : L * L⁻¹ ^ 4 = L⁻¹ ^ 3 := by
      rw [pow_succ' L⁻¹ 3, ← mul_assoc, h5, one_mul]
    have h7 : L * L⁻¹ ^ 3 * (60 * Real.log 𝔪) ≤ L⁻¹ := by
      have h8 : L * L⁻¹ ^ 3 = L⁻¹ ^ 2 := by
        rw [pow_succ' L⁻¹ 2, ← mul_assoc, h5, one_mul]
      rw [h8]
      have h9 := mul_le_mul_of_nonneg_left hTL (sq_nonneg L⁻¹)
      have h10 : L⁻¹ ^ 2 * L = L⁻¹ := by
        rw [sq, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one]
      linarith
    rw [hτ, h3, h4, mul_add, h6, ← mul_assoc]
    linarith
  have hinvL : L⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL4
  have hinv0 : 0 ≤ L⁻¹ := (inv_pos.2 hL0).le
  have hinv3 : L⁻¹ ^ 3 ≤ L⁻¹ := by
    have h1 : L⁻¹ ≤ 1 := hinvL.trans (by norm_num)
    calc L⁻¹ ^ 3 ≤ L⁻¹ ^ 1 := pow_le_pow_of_le_one hinv0 h1 (by norm_num)
      _ = L⁻¹ := pow_one _
  -- the drift and the primitive kill constants
  have hDm1 : Dm * constProj.map Complex.ofReal = 0 := by
    rw [hDmsum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.smul_mul, (hN i hi1 hi2).1, smul_zero]
  have hDm2 : constProj.map Complex.ofReal * Dm = 0 := by
    rw [hDmsum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.mul_smul, (hN i hi1 hi2).2.1, smul_zero]
  have hPmsum : Pm = ∑ i ∈ Finset.Ico s e,
      ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • D i y := rfl
  have hPm1 : Pm * constProj.map Complex.ofReal = 0 := by
    rw [hPmsum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.smul_mul, Matrix.sum_mul, Finset.sum_eq_zero, smul_zero]
    intro y _
    rw [Matrix.smul_mul, ((hN i hi1 hi2).2.2.1 y).1, smul_zero]
  have hPm2 : constProj.map Complex.ofReal * Pm = 0 := by
    rw [hPmsum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [Matrix.mul_smul, Matrix.mul_sum, Finset.sum_eq_zero, smul_zero]
    intro y _
    rw [Matrix.mul_smul, ((hN i hi1 hi2).2.2.1 y).2, smul_zero]
  have h0re : (0 : Matrix (Site l) (Site l) ℂ).map Complex.re = 0 := by
    ext a b
    simp
  have hre1 : ∀ P : Matrix (Site l) (Site l) ℂ, P * constProj.map Complex.ofReal = 0 →
      P.map Complex.re * constProj = 0 := fun P hP => by
    rw [← (stb_re_mul constProj P).1, hP, h0re]
  have hre2 : ∀ P : Matrix (Site l) (Site l) ℂ, constProj.map Complex.ofReal * P = 0 →
      constProj * P.map Complex.re = 0 := fun P hP => by
    rw [← (stb_re_mul constProj P).2, hP, h0re]
  have hMsplit : Mm = offConstInv B.Lap - offConstInv A.Lap - Dm.map Complex.re -
      Pm.map Complex.re := by
    ext a b
    simp [hMm, hX, Matrix.sub_apply, Matrix.map_apply]
  -- the first node and the endpoint
  have hAn := sf_bundle h g ℰ k ω hs hk r s le_rfl (by omega) (htime s (by omega))
    (hord s le_rfl hre)
  obtain ⟨-, -, -, -, hRSA, -, -, -, -, hunitA⟩ := hAn
  obtain ⟨hAT, hAP⟩ := sf_lap A hRSA
  obtain ⟨hKAP, -, -, hKAT⟩ := stb_K hAT hAP hunitA
  have hPKA := stb_PX hKAT hKAP
  obtain ⟨hBT, hBP⟩ := sf_lap B hRSB
  have hcard : (Fintype.card (Site l) : ℝ) = L := stb_card
  have hunitB : IsUnit (B.Lap + constProj).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hK : offConstInv B.Lap = -constProj := by
      rw [offConstInv, Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; exact not_isUnit_zero),
        zero_sub]
    set one : Site l → ℝ := fun _ => 1 with hone
    have h2 : constProj *ᵥ one = one := by
      funext a
      have hc : (Fintype.card (Site l) : ℝ) ≠ 0 := by rw [hcard]; exact hL0.ne'
      simp only [hone, constProj, mulVec, dotProduct, of_apply, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc
    have h3 : ∀ Z : Matrix (Site l) (Site l) ℝ, Z * constProj = 0 → Z *ᵥ one = 0 := by
      intro Z hZ
      rw [← h2, mulVec_mulVec, hZ, Matrix.zero_mulVec]
    have h4 : Mm *ᵥ one = -one := by
      rw [hMsplit, sub_mulVec, sub_mulVec, sub_mulVec, h3 _ hKAP, h3 _ (hre1 _ hDm1),
        h3 _ (hre1 _ hPm1), hK, neg_mulVec, h2]
      simp
    have h5 : one ⬝ᵥ one = L := by
      rw [← hcard]
      simp [hone, dotProduct]
    have h6 : |one ⬝ᵥ (Mm *ᵥ one)| ≤ L * (L * τ) := by
      simp only [dotProduct, mulVec, hone, one_mul, mul_one]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ => hMent a b)).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [h4, dotProduct_neg, h5, abs_neg, abs_of_pos hL0] at h6
    have h7 : L * τ < 1 := lt_of_le_of_lt hLτ (by linarith)
    have h8 := mul_lt_mul_of_pos_left h7 hL0
    linarith
  obtain ⟨hKBP, -, -, hKBT⟩ := stb_K hBT hBP hunitB
  have hPKB := stb_PX hKBT hKBP
  -- the remainder part
  have hMR : Mm * constProj = 0 := by
    rw [hMsplit, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, hKBP, hKAP, hre1 _ hDm1,
      hre1 _ hPm1]
    simp
  have hML : constProj * Mm = 0 := by
    rw [hMsplit, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hPKB, hPKA, hre2 _ hDm2,
      hre2 _ hPm2]
    simp
  have hqmono : ∀ a b : ℝ, a ≤ b → q a ≤ q b := fun a b hab =>
    sf_U_mono (l := l) (E := E) h𝔪0 hY0 hab f
  have hq0 : 0 ≤ q 0 := le_trans (stb_off_form f).1 (h.hU1 f)
  have hqe : ∀ i, 0 ≤ q (gridTime g i) := fun i =>
    hq0.trans (hqmono _ _ (stb_time_nonneg g i))
  have hMf : |f ⬝ᵥ (Mm *ᵥ f)| ≤ 2 * L⁻¹ * q (gridTime g e) := by
    refine (sf_entry_form hτ0 hMR hML hMent f).trans ?_
    rw [hcard]
    have h1 : f ⬝ᵥ (offConst *ᵥ f) ≤ q (gridTime g e) :=
      (h.hU1 f).trans (hqmono _ _ (stb_time_nonneg g e))
    have h2 : L * τ ≤ 2 * L⁻¹ := by linarith
    exact mul_le_mul h2 h1 (stb_off_form f).1 (by positivity)
  -- the primitive part
  have hPf : |f ⬝ᵥ (Pm.map Complex.re *ᵥ f)| ≤
      8 * (⌈2 * L₀⌉₊ : ℝ) * β * q (gridTime g e) := by
    have h1 := sf_windows (l := l) (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) (cg := cg) (Cg := Cg)
      (L₀ := L₀) (tol := β) h𝔪0 hcg h.hm h.hfree hY0 g ℰ k ω
      (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) r e hre.le her hen hlen hβ0 (by omega) hinv f
    have e1 : (⌈2 * L₀⌉₊ : ℝ) * (8 * β * q (gridTime g e)) =
        8 * (⌈2 * L₀⌉₊ : ℝ) * β * q (gridTime g e) := by ring
    exact h1.trans e1.le
  -- the drift part
  set aK : ℝ := (2 * CF * (Cord * (1 + Real.log l) + 2) + 16 * CI) * β with haK
  set c₀ : ℝ := m.im ^ 3 / 𝔪 ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set g' := offConst *ᵥ f with hg'
  set W : ℕ → ℝ := fun i =>
    ∑ a, g' a ^ 2 / (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass a with hW
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have haK0 : 0 ≤ aK := by
    have h1 : 0 ≤ Cord * (1 + Real.log l) + 2 := by
      have := mul_nonneg hCord.le (show (0 : ℝ) ≤ 1 + Real.log l by linarith)
      linarith
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCF.le) h1)
      (mul_nonneg (by norm_num) hCI.le)) hβ0
  have hnodeK : ∀ i, s ≤ i → i < e →
      |f ⬝ᵥ ((G i).map Complex.re *ᵥ f) - W i| ≤ aK * q (gridTime g e) := by
    intro i hi1 hi2
    have hb := sf_bundle h g ℰ k ω hs hk r i hi1 (by omega) (htime i hi2.le) (hord i hi1 hi2)
    obtain ⟨-, -, -, -, hRSd, hQ, hyy, hε, hε0, -⟩ := hb
    set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
    set ε := d.J 0 / d.m with hεdef
    have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m d (gridTime g i) := by
      have e' : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
        stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi1 (by omega)
      rw [e']
      exact (hord i hi1 hi2).2
    have hv := (Hord l d hRSd hQ _ h.hΔ (fun x => by
      have := abs_le.1 (sf_y hY0 hO.1 x)
      constructor <;> linarith [this.1, this.2])).1
    have h1 : 𝔟 ^ (-(dExp / 12)) ≤ 𝔟 ^ (-(dExp / 24)) :=
      Real.rpow_le_rpow_of_exponent_le h.h𝔟.le (by norm_num [dExp])
    have hεβ : ε ≤ β := hε.trans (h1.trans h24)
    have hsq : Real.sqrt ε ≤ β := by
      refine le_trans ((Real.sqrt_le_sqrt hε).trans_eq ?_) h24
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟0.le]
      ring_nf
    have h23 : ε ^ (2 / 3 : ℝ) ≤ β := by
      refine le_trans (Real.rpow_le_rpow hε0 hε (by norm_num)) ?_
      rw [← Real.rpow_mul h𝔟0.le]
      exact (Real.rpow_le_rpow_of_exponent_le h.h𝔟.le (by norm_num [dExp])).trans h24
    have hsup : supNorm d.v ≤ Cord * (1 + Real.log l) * β := by
      refine ciSup_le fun x => (hv x).trans ?_
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hCord.le (by linarith))
    have h2 := (hN i hi1 hi2).2.2.2 f
    refine h2.trans (mul_le_mul ?_ (hqmono _ _ (stb_time_mono g hi2.le)) (hqe i) haK0)
    have h3 := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hsup hsq) hεβ) hCF.le
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h23 hεβ) h𝔪β) hCI.le
    rw [haK]
    linarith
  have hWi : ∀ i, s ≤ i → i < e →
      |(gridTime g (i + 1) - gridTime g i) * W i -
          (q (gridTime g (i + 1)) - q (gridTime g i))| ≤
        (3 * δ + μ) * (q (gridTime g (i + 1)) - q (gridTime g i)) := by
    intro i hi1 hi2
    set τ' := gridTime g (i + 1) - gridTime g i with hτ'
    have hτ0' : 0 ≤ τ' := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
    set t := gridTime g i with ht
    have hmass : ∀ a, d.mass a = c₀ * Real.exp (-t) * d.y a ^ 2 := by
      intro a
      have e1 : d.β = m.im ^ 2 * (1 / 𝔪 * Real.exp (-t)) := rfl
      have e2 : d.m = 1 / (1 / 𝔪 * m.im) := rfl
      rw [RespData.mass, RespData.h, e1, e2, hc₀]
      field_simp
    have hq' : q (gridTime g (i + 1)) - q t =
        c₀⁻¹ * (Real.exp (t + τ') - Real.exp t) * ∑ a, g' a ^ 2 := by
      have h1 := sf_U_sub (l := l) (E := E) h𝔪0 hY0 t (gridTime g (i + 1)) f
      have h2 : f ⬝ᵥ (offConst *ᵥ f) = ∑ a, g' a ^ 2 := by
        obtain ⟨-, -, -, -, hOO, hOT⟩ := stb_proj (l := l)
        rw [sf_proj_form hOT hOO, ← hg']
        exact Finset.sum_congr rfl fun a _ => (sq _).symm
      have e3 : t + τ' = gridTime g (i + 1) := by rw [hτ']; ring
      rw [e3, ← h2]
      exact h1
    have hW' : τ' * W i - (q (gridTime g (i + 1)) - q t) =
        ∑ a, c₀⁻¹ * g' a ^ 2 *
          (τ' * Real.exp t * (d.y a ^ 2)⁻¹ - (Real.exp (t + τ') - Real.exp t)) := by
      rw [hq', hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change τ' * (g' a ^ 2 / d.mass a) - _ = _
      rw [hmass, Real.exp_neg, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
      ring
    rw [hW', hq', show c₀⁻¹ * (Real.exp (t + τ') - Real.exp t) * ∑ a, g' a ^ 2 =
      ∑ a, c₀⁻¹ * g' a ^ 2 * (Real.exp (t + τ') - Real.exp t) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have h0 : 0 ≤ c₀⁻¹ * g' a ^ 2 := mul_nonneg (inv_pos.2 hc₀0).le (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg h0]
    refine (mul_le_mul_of_nonneg_left
      (sf_time hδ0 hδ (hy i hi1 hi2 a) hτ0' (hmesh i)) h0).trans_eq ?_
    ring
  have hDf : |f ⬝ᵥ (Dm.map Complex.re *ᵥ f) - (q (gridTime g e) - q (gridTime g s))| ≤
      (3 * δ + μ) * (q (gridTime g e) - q (gridTime g s)) +
        aK * (gridTime g e - gridTime g s) * q (gridTime g e) := by
    have h1 : f ⬝ᵥ (Dm.map Complex.re *ᵥ f) = ∑ i ∈ Finset.Ico s e,
        (gridTime g (i + 1) - gridTime g i) * (f ⬝ᵥ ((G i).map Complex.re *ᵥ f)) := by
      have h2 : Dm.map Complex.re = ∑ i ∈ Finset.Ico s e,
          (gridTime g (i + 1) - gridTime g i) • (G i).map Complex.re := by
        rw [hDmsum]
        ext a b
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum,
          smul_eq_mul, Complex.re_ofReal_mul]
      rw [h2, sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h3 : q (gridTime g e) - q (gridTime g s) =
        ∑ i ∈ Finset.Ico s e, (q (gridTime g (i + 1)) - q (gridTime g i)) :=
      (stb_tele (fun i => q (gridTime g i)) hre.le).symm
    have h4 : gridTime g e - gridTime g s =
        ∑ i ∈ Finset.Ico s e, (gridTime g (i + 1) - gridTime g i) :=
      (stb_tele (fun i => gridTime g i) hre.le).symm
    rw [h1, h3, h4, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have hτ0' : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    have h5 := hWi i hi1 hi2
    have h6 := mul_le_mul_of_nonneg_left (hnodeK i hi1 hi2) hτ0'
    have h7 : |(gridTime g (i + 1) - gridTime g i) * (f ⬝ᵥ ((G i).map Complex.re *ᵥ f)) -
        (gridTime g (i + 1) - gridTime g i) * W i| ≤
        (gridTime g (i + 1) - gridTime g i) * (aK * q (gridTime g e)) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hτ0']
      exact h6
    refine (abs_sub_le _ ((gridTime g (i + 1) - gridTime g i) * W i) _).trans ?_
    have e1 : aK * (gridTime g (i + 1) - gridTime g i) * q (gridTime g e) =
        (gridTime g (i + 1) - gridTime g i) * (aK * q (gridTime g e)) := by ring
    linarith
  -- assembly
  have hsplit : f ⬝ᵥ (offConstInv B.Lap *ᵥ f) - f ⬝ᵥ (offConstInv A.Lap *ᵥ f) =
      f ⬝ᵥ (Mm *ᵥ f) + f ⬝ᵥ (Dm.map Complex.re *ᵥ f) + f ⬝ᵥ (Pm.map Complex.re *ᵥ f) := by
    have h1 : offConstInv B.Lap - offConstInv A.Lap =
        Mm + Dm.map Complex.re + Pm.map Complex.re := by
      rw [hMsplit]
      abel
    rw [← dotProduct_sub, ← sub_mulVec, h1, add_mulVec, add_mulVec, dotProduct_add,
      dotProduct_add]
  rw [hsplit]
  have h1 := abs_le.1 hMf
  have h2 := abs_le.1 hDf
  have h3 := abs_le.1 hPf
  have e1 : (aK * (gridTime g e - gridTime g s) +
        (8 * (⌈2 * L₀⌉₊ : ℝ) * β + 2 * L⁻¹)) * q (gridTime g e) =
      aK * (gridTime g e - gridTime g s) * q (gridTime g e) +
        8 * (⌈2 * L₀⌉₊ : ℝ) * β * q (gridTime g e) + 2 * L⁻¹ * q (gridTime g e) := by ring
  rw [e1, abs_le]
  constructor
  · linarith [h1.1, h2.1, h3.1]
  · linarith [h1.2, h2.2, h3.2]

/-! ### The form lines -/

/-- The incoming state of a join with a successful root is a positive solution. -/
private theorem sf_preState {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome) :
    RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω
  have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r =
      stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r := by rw [stagePreRoot_eq_E, hE]
  rw [stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω r]
  exact hrs.1 r (by rw [hP]; exact hroot)

/-- Induction over the stages of the prefix for one form: the start bound, then a jump of relative
size `2ξ` and a stage step for every stage. -/
private theorem sf_form_induct (s : ℕ) (A B P τ σ : ℕ → ℝ) (q : ℝ → ℝ) {δ₀ ξ α a b : ℝ}
    (hqm : ∀ x y : ℝ, x ≤ y → q x ≤ q y) (hq0 : ∀ r, 0 ≤ q (τ r))
    (hτσ : ∀ r ≤ s, τ r ≤ σ r) (hτ0 : ∀ r ≤ s, τ 0 ≤ τ r)
    (hξ : 0 ≤ ξ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 2 * δ₀ ≤ α) (_hα0 : 0 ≤ α)
    (hP0 : |P 0 - q (τ 0)| ≤ 2 * δ₀ * q (τ 0))
    (hP : ∀ r < s, P (r + 1) = B r ∧ σ r = τ (r + 1))
    (hj : ∀ r ≤ s, |A r - P r| ≤ 2 * ξ * P r)
    (hst : ∀ r ≤ s, |B r - A r - (q (σ r) - q (τ r))| ≤
      α * (q (σ r) - q (τ r)) + (a * (σ r - τ r) + b) * q (σ r))
    (htot : ∀ r ≤ s, α + a * (σ r - τ 0) + (b + 4 * ξ) * (r + 1) ≤ 1) :
    ∀ r ≤ s, |B r - q (σ r)| ≤ (α + a * (σ r - τ 0) + (b + 4 * ξ) * (r + 1)) * q (σ r) := by
  -- one stage from a bound at its first incoming state
  have key : ∀ r ≤ s, ∀ η : ℝ, α ≤ η + 4 * ξ → η ≤ 1 → |P r - q (τ r)| ≤ η * q (τ r) →
      |B r - q (σ r)| ≤ (η + 4 * ξ + a * (σ r - τ r) + b) * q (σ r) := by
    intro r hr η hαη hη1 hPr
    have h0 := hq0 r
    have h1 := abs_le.1 hPr
    have h2 : P r ≤ 2 * q (τ r) := by
      have := mul_le_mul_of_nonneg_right hη1 h0
      linarith [h1.2]
    have h3 := (hj r hr).trans (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ξ by linarith))
    have h4 : |A r - q (τ r)| ≤ (η + 4 * ξ) * q (τ r) := by
      refine (abs_sub_le _ (P r) _).trans ?_
      have e : (η + 4 * ξ) * q (τ r) = 2 * ξ * (2 * q (τ r)) + η * q (τ r) := by ring
      rw [e]
      exact add_le_add h3 hPr
    have h5 := hqm _ _ (hτσ r hr)
    have h6 := hst r hr
    have h7 : (η + 4 * ξ) * q (τ r) + α * (q (σ r) - q (τ r)) ≤ (η + 4 * ξ) * q (σ r) := by
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η + 4 * ξ - α by linarith)
      nlinarith
    have e : B r - q (σ r) = (A r - q (τ r)) + (B r - A r - (q (σ r) - q (τ r))) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e' : (η + 4 * ξ + a * (σ r - τ r) + b) * q (σ r) =
        (η + 4 * ξ) * q (σ r) + (a * (σ r - τ r) + b) * q (σ r) := by ring
    rw [e']
    linarith
  intro r
  induction r with
  | zero =>
    intro hr
    have hP' : |P 0 - q (τ 0)| ≤ α * q (τ 0) :=
      hP0.trans (mul_le_mul_of_nonneg_right hα (hq0 0))
    have hα1 : α ≤ 1 := by
      have h1 := htot 0 hr
      have h2 := hτσ 0 hr
      have h3 := mul_nonneg ha (sub_nonneg.2 h2)
      have h4 : 0 ≤ (b + 4 * ξ) * ((0 : ℕ) + 1) := by push_cast; linarith
      linarith
    refine (key 0 hr α (by linarith) hα1 hP').trans (le_of_eq ?_)
    push_cast
    ring
  | succ r ih =>
    intro hr
    have h0 := ih (by omega)
    obtain ⟨e1, e2⟩ := hP r (by omega)
    set η : ℝ := α + a * (σ r - τ 0) + (b + 4 * ξ) * (r + 1) with hη
    have hη1 : η ≤ 1 := htot r (by omega)
    have h1 : 0 ≤ a * (σ r - τ 0) := by
      refine mul_nonneg ha (sub_nonneg.2 ?_)
      exact (hτ0 r (by omega)).trans (hτσ r (by omega))
    have h2 : 0 ≤ (b + 4 * ξ) * ((r : ℝ) + 1) :=
      mul_nonneg (by linarith) (by positivity)
    have h3 : |P (r + 1) - q (τ (r + 1))| ≤ η * q (τ (r + 1)) := by
      rw [e1, ← e2]
      exact h0
    refine (key (r + 1) hr η (by linarith) hη1 h3).trans (le_of_eq ?_)
    rw [hη, e2]
    push_cast
    ring

/-- The arithmetic of the form errors: the drift, the jumps, the tests and the mesh over
`T = 60 log 𝔪` and at most `T + 1` stages are at most `K(1 + log 𝔟)²β`. -/
private theorem sf_form_arith {Cord CF CI E2 B₀ Ab Lb β a w : ℝ} (hCord : 0 ≤ Cord)
    (hCF : 0 ≤ CF) (hCI : 0 ≤ CI) (hE2 : 0 ≤ E2) (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (hLb : 0 ≤ Lb)
    (hβ : 0 ≤ β) (ha : 0 ≤ a) (haL : a ≤ Ab * Lb) (_hw : 0 ≤ w)
    (hwL : w ≤ (B₀ + 1) * (Ab * Lb)) :
    β + (2 * CF * (Cord * (1 + w) + 2) + 16 * CI) * β * (60 * a) +
        (8 * E2 + 6) * β * (60 * a + 1) ≤
      (1 + 120 * CF * (Cord * (B₀ + 2) + 2) + 960 * CI + 61 * (6 + 8 * E2)) * Ab ^ 2 *
        (1 + Lb) ^ 2 * β := by
  have hAb0 : 0 ≤ Ab := by linarith
  have hu1 : 1 ≤ Ab * (1 + Lb) := by
    have := mul_le_mul hAb (show (1 : ℝ) ≤ 1 + Lb by linarith) zero_le_one hAb0
    linarith
  have haT : 60 * a ≤ 60 * (Ab * (1 + Lb)) := by
    have : Ab * Lb ≤ Ab * (1 + Lb) := mul_le_mul_of_nonneg_left (by linarith) hAb0
    linarith
  have haT1 : 60 * a + 1 ≤ 61 * (Ab * (1 + Lb)) := by linarith
  have hw1 : 1 + w ≤ (B₀ + 2) * (Ab * (1 + Lb)) := by
    have h2 : (B₀ + 1) * (Ab * Lb) ≤ (B₀ + 1) * (Ab * (1 + Lb)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hAb0) (by linarith)
    nlinarith
  set u : ℝ := Ab * (1 + Lb) with hu
  have hu0 : 0 ≤ u := by linarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have h12 : (1 : ℝ) ≤ u ^ 2 := hu1.trans hu2
  set D : ℝ := Cord * (B₀ + 2) with hD
  have hD0 : 0 ≤ D := mul_nonneg hCord (by linarith)
  have hA : 2 * CF * (Cord * (1 + w) + 2) + 16 * CI ≤ 2 * CF * ((D + 2) * u) + 16 * CI := by
    have h3 : Cord * (1 + w) + 2 ≤ (D + 2) * u := by
      have h4 : Cord * (1 + w) ≤ D * u := by
        rw [hD, mul_assoc]
        exact mul_le_mul_of_nonneg_left hw1 hCord
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * CF by linarith)
    linarith
  have h6 : (2 * CF * (Cord * (1 + w) + 2) + 16 * CI) * β * (60 * a) ≤
      (2 * CF * ((D + 2) * u) + 16 * CI) * β * (60 * u) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right hA hβ) haT (by linarith) ?_
    exact mul_nonneg (add_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith) hu0))
      (by linarith)) hβ
  have h7 : (8 * E2 + 6) * β * (60 * a + 1) ≤ (8 * E2 + 6) * β * (61 * u) :=
    mul_le_mul_of_nonneg_left haT1 (mul_nonneg (by linarith) hβ)
  have e : (1 + 120 * CF * (D + 2) + 960 * CI + 61 * (6 + 8 * E2)) * Ab ^ 2 * (1 + Lb) ^ 2 * β =
      (1 + 120 * CF * (D + 2) + 960 * CI + 61 * (6 + 8 * E2)) * u ^ 2 * β := by
    rw [hu]; ring
  rw [e]
  have h8 : β + (2 * CF * ((D + 2) * u) + 16 * CI) * β * (60 * u) +
      (8 * E2 + 6) * β * (61 * u) =
      (1 + 120 * CF * (D + 2) * u ^ 2 + 960 * CI * u + 61 * (6 + 8 * E2) * u) * β := by ring
  have h9 : 1 + 120 * CF * (D + 2) * u ^ 2 + 960 * CI * u + 61 * (6 + 8 * E2) * u ≤
      (1 + 120 * CF * (D + 2) + 960 * CI + 61 * (6 + 8 * E2)) * u ^ 2 := by
    have h10 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 960 * CI by linarith)
    have h11 := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 61 * (6 + 8 * E2) by linarith)
    linarith
  calc β + (2 * CF * (Cord * (1 + w) + 2) + 16 * CI) * β * (60 * a) +
        (8 * E2 + 6) * β * (60 * a + 1)
      ≤ β + (2 * CF * ((D + 2) * u) + 16 * CI) * β * (60 * u) +
        (8 * E2 + 6) * β * (61 * u) := by linarith
    _ ≤ _ := h8.le.trans (mul_le_mul_of_nonneg_right h9 hβ)

/-- The numerics of the form lines: the field smallness, `δ₀ ≤ 1/14`, `ε ≤ 1/36` and the total
form error `η ≤ 1/3` with `η(1 + Δ) ≤ Δ`. -/
private theorem sf_form_num {CF CI Cord Cord' E2 B₀ Ab C Cs ϑ 𝔪 𝔟 L w y15 : ℝ}
    (hCord : 0 ≤ Cord) (hCord' : 0 ≤ Cord') (hCF : 0 ≤ CF) (hCI : 0 ≤ CI) (hE2 : 0 ≤ E2)
    (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (h𝔟 : 1 < 𝔟) (h𝔟L : 𝔟 ≤ L) (h𝔪 : 1 ≤ 𝔪)
    (hlogmb : Real.log 𝔪 ≤ Ab * Real.log 𝔟) (hw0 : 0 ≤ w)
    (hw : w ≤ (B₀ + 1) * (Ab * Real.log 𝔟))
    (hM : (100 * Cord * (B₀ + 2) * Ab ^ 2 + 400 * Ab) * (1 + Real.log 𝔟) ^ 2 *
      𝔟 ^ (-(dExp / 100)) ≤ 𝔟 ^ (-(dExp / 200)))
    (hM' : (1 + 120 * CF * (Cord' * (B₀ + 2) + 2) + 960 * CI + 61 * (6 + 8 * E2)) * Ab ^ 2 *
      (1 + Real.log 𝔟) ^ 2 * 𝔟 ^ (-(dExp / 100)) ≤ 𝔟 ^ (-(dExp / 200)))
    (h400 : 𝔟 ^ (-(dExp / 400)) ≤ 1 / 36) (hΔ : C * y15 + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hC : 7 * Cs ≤ C) (hCs : 0 ≤ Cs) (hy15 : 0 ≤ y15) (hϑ : ϑ ≤ dExp / 400) :
    let T := 60 * Real.log 𝔪
    let β := 𝔟 ^ (-(dExp / 100))
    let εf := 𝔟 ^ (-(dExp / 200))
    let δ₀ := Cs * y15
    let α := 3 * (δ₀ + εf) + L⁻¹
    let aK := (2 * CF * (Cord' * (1 + w) + 2) + 16 * CI) * β
    let bK := 8 * E2 * β + 2 * L⁻¹
    let η := α + aK * T + (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1)
    (3 / 2 * (Cord * (1 + w) * 𝔟 ^ (-(dExp / 24))) + L ^ (-(3 : ℝ))) * T +
          (3 / 2 * tStar 𝔟 + (β + L ^ (-(4 : ℝ)))) * (T + 1) ≤ εf ∧
      δ₀ ≤ 1 / 14 ∧ εf ≤ 1 / 36 ∧ 0 ≤ η ∧ η ≤ 1 / 3 ∧
      η * (1 + (C * y15 + 𝔟 ^ (-ϑ))) ≤ C * y15 + 𝔟 ^ (-ϑ) := by
  intro T β εf δ₀ α aK bK η
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hL1 : 1 ≤ L := h𝔟.le.trans h𝔟L
  have hL0 : 0 < L := by linarith
  obtain ⟨h24, htS, htS0, hLβ⟩ := sf_beta h𝔟 h𝔟L
  have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟0.le _
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪
  have hLb : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟.le
  have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg h𝔟0.le _
  have hξβ : 𝔟 ^ (-bjExp) ≤ β :=
    Real.rpow_le_rpow_of_exponent_le h𝔟.le (by norm_num [bjExp, dExp])
  have hinvβ : L⁻¹ ≤ β := by
    rw [← Real.rpow_neg_one]
    exact hLβ _ le_rfl
  have hinv0 : 0 ≤ L⁻¹ := (inv_pos.2 hL0).le
  have hεf0 : 0 ≤ εf := Real.rpow_nonneg h𝔟0.le _
  have hεf400 : εf ≤ 1 / 36 * 𝔟 ^ (-(dExp / 400)) := by
    have e : εf = 𝔟 ^ (-(dExp / 400)) * 𝔟 ^ (-(dExp / 400)) := by
      change 𝔟 ^ (-(dExp / 200)) = _
      rw [← Real.rpow_add h𝔟0]
      ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right h400 (Real.rpow_nonneg h𝔟0.le _)
  have hfsmall := sf_field_arith (β := β) (t := tStar 𝔟) (x := 𝔟 ^ (-(dExp / 24)))
    (y := L ^ (-(3 : ℝ))) (z := L ^ (-(4 : ℝ))) hCord hB₀ hAb hLb hlog𝔪 hlogmb hw0 hw
    (Real.rpow_nonneg h𝔟0.le _) h24 htS0 htS (Real.rpow_nonneg hL0.le _)
    (hLβ _ (by norm_num)) (hLβ _ (by norm_num)) (Real.rpow_nonneg hL0.le _)
  have hδ₀0 : 0 ≤ δ₀ := mul_nonneg hCs hy15
  have hCY : 7 * δ₀ ≤ C * y15 := by
    change 7 * (Cs * y15) ≤ C * y15
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC hy15
  have h𝔟ϑ : 0 ≤ 𝔟 ^ (-ϑ) := Real.rpow_nonneg h𝔟0.le _
  have hδ₀14 : δ₀ ≤ 1 / 14 := by linarith
  have hεf36 : εf ≤ 1 / 36 := by
    have h1 : 𝔟 ^ (-(dExp / 400)) ≤ 1 := h400.trans (by norm_num)
    linarith
  have haK0 : 0 ≤ aK := by
    have h1 : 0 ≤ Cord' * (1 + w) + 2 := by
      have := mul_nonneg hCord' (show (0 : ℝ) ≤ 1 + w by linarith)
      linarith
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCF) h1)
      (mul_nonneg (by norm_num) hCI)) hβ0
  have hbK0 : 0 ≤ bK := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE2) hβ0)
    (mul_nonneg (by norm_num) hinv0)
  have hT0 : 0 ≤ T := mul_nonneg (by norm_num) hlog𝔪
  have hη0 : 0 ≤ η := by
    have h1 : 0 ≤ bK + 4 * 𝔟 ^ (-bjExp) := by linarith
    have h2 := mul_nonneg haK0 hT0
    have h3 := mul_nonneg h1 (show (0 : ℝ) ≤ T + 1 by linarith)
    have h4 : 0 ≤ α := add_nonneg (mul_nonneg (by norm_num) (add_nonneg hδ₀0 hεf0)) hinv0
    change 0 ≤ α + aK * T + (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1)
    linarith
  have hηΔ23 : η ≤ 2 / 3 * (C * y15 + 𝔟 ^ (-ϑ)) := by
    have h1 : (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤ (8 * E2 + 6) * β * (T + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      change 8 * E2 * β + 2 * L⁻¹ + 4 * 𝔟 ^ (-bjExp) ≤ (8 * E2 + 6) * β
      linarith
    have h2 := sf_form_arith (Cord := Cord') (CF := CF) (CI := CI) (E2 := E2) (β := β) hCord'
      hCF hCI hE2 hB₀ hAb hLb hβ0 hlog𝔪 hlogmb hw0 hw
    have h4 := h2.trans hM'
    have h5 : L⁻¹ + aK * T + (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤ εf := by
      have h6 : aK * T = (2 * CF * (Cord' * (1 + w) + 2) + 16 * CI) * β *
          (60 * Real.log 𝔪) := rfl
      have h7 : (8 * E2 + 6) * β * (T + 1) = (8 * E2 + 6) * β * (60 * Real.log 𝔪 + 1) := rfl
      change L⁻¹ + aK * T + (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1) ≤ 𝔟 ^ (-(dExp / 200))
      linarith
    have h7 : 𝔟 ^ (-(dExp / 400)) ≤ 𝔟 ^ (-ϑ) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟.le (by linarith)
    have e : η = 3 * δ₀ + 3 * εf +
        (L⁻¹ + aK * T + (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1)) := by
      change α + aK * T + (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1) = _
      change 3 * (δ₀ + εf) + L⁻¹ + aK * T + (bK + 4 * 𝔟 ^ (-bjExp)) * (T + 1) = _
      ring
    rw [e]
    linarith
  have hη13 : η ≤ 1 / 3 := by linarith
  have hΔ0 : 0 ≤ C * y15 + 𝔟 ^ (-ϑ) := by
    have : 0 ≤ C * y15 := le_trans (mul_nonneg (by norm_num) hδ₀0) hCY
    linarith
  refine ⟨hfsmall.trans hM, hδ₀14, hεf36, hη0, hη13, ?_⟩
  have h1 := mul_le_mul hηΔ23 (show 1 + (C * y15 + 𝔟 ^ (-ϑ)) ≤ 3 / 2 by linarith) (by linarith)
    (mul_nonneg (by norm_num) hΔ0)
  linarith

/-- The form lines along the path: at the state of stage `s` at the node `i'`,
`(1 − Δ)offConstInv U_t ≼ 𝓛 ≼ (1 + Δ)offConstInv U_t`. -/
private theorem sf_form_path (cg Cg aE B₀ : ℝ) (hcg : 0 < cg) (haE : 0 < aE) (hB₀ : 0 ≤ B₀) :
    ∃ C₁ A₁ Cord C₁' A₁' CF CI Cord' 𝔪F : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < Cord ∧ 1 ≤ C₁' ∧ 0 ≤ A₁' ∧
      0 < CF ∧ 0 < CI ∧ 0 < Cord' ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      {E 𝔪 𝔟 ρ C ϑ V CP Bs δ₀ L₀ Δ η : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m), 𝔪F ≤ 𝔪 → |E| ≤ 𝔪 ^ (-aE) → 𝔪 ^ 4 ≤ (l : ℝ) →
    ∀ (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    ∀ N j : ℕ, j < N → k N ≤ n → gridTime g (k N) = 60 * Real.log 𝔪 →
      (∀ r < N, gridTime g (k (r + 1)) - gridTime g (k r) ≤ 2 * L₀) →
      (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome →
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ δ₀) →
      LoewnerLe ((1 - δ₀) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0))))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap →
      LoewnerLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap
        ((1 + δ₀) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0)))) →
      (∀ r ≤ j, ∀ i, k r ≤ i →
        i < k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r → i < n →
        ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      (∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) →
      (∀ r ≤ j + 1, JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (𝔟 ^ (-bjExp))) →
      (∀ r ≤ j, StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) scObs'
          (scObs' ++ [kObs]) (𝔟 ^ (-(dExp / 100))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω r ∧
        InvTestOKE E 𝔪 𝔟 ρ m g ℰ k (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k) L₀
          (𝔟 ^ (-(dExp / 100))) ω r) →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
          (gridTime g (i + 1) - gridTime g i) < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ) →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * V ^ (-A₁) * ρ ∧
          C₁ * V ^ A₁ * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) →
      (∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁' * V ^ (-A₁') * ρ ∧
          C₁' * V ^ A₁' * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
            ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) →
      𝔟 ≤ (l : ℝ) ^ 2 → 𝔟 ≤ 2 * 𝔪 → (N : ℝ) ≤ 60 * Real.log 𝔪 →
      60 * Real.log 𝔪 ≤ (l : ℝ) ^ 2 → 4 ≤ (l : ℝ) ^ 2 → 𝔟 ^ (-(dExp / 100)) ≤ 1 / 4 →
      (∀ i, gridTime g (i + 1) - gridTime g i ≤ ((l : ℝ) ^ 2)⁻¹) →
      (3 / 2 * (Cord * (1 + Real.log l) * 𝔟 ^ (-(dExp / 24))) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ))) *
          (60 * Real.log 𝔪) +
        (3 / 2 * tStar 𝔟 + (𝔟 ^ (-(dExp / 100)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))) *
          (60 * Real.log 𝔪 + 1) ≤ 𝔟 ^ (-(dExp / 200)) →
      0 ≤ δ₀ → δ₀ ≤ 1 / 14 → 𝔟 ^ (-(dExp / 200)) ≤ 1 / 36 →
      Δ = C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) → 0 ≤ Δ →
      0 ≤ η → η ≤ 1 / 3 → η * (1 + Δ) ≤ Δ →
      3 * (δ₀ + 𝔟 ^ (-(dExp / 200))) + ((l : ℝ) ^ 2)⁻¹ +
          (2 * CF * (Cord' * (1 + Real.log l) + 2) + 16 * CI) * 𝔟 ^ (-(dExp / 100)) *
            (60 * Real.log 𝔪) +
          (8 * (⌈2 * L₀⌉₊ : ℝ) * 𝔟 ^ (-(dExp / 100)) + 2 * ((l : ℝ) ^ 2)⁻¹ +
            4 * 𝔟 ^ (-bjExp)) * (60 * Real.log 𝔪 + 1) ≤ η →
    ∀ s i', s ≤ j + 1 → k s ≤ i' → i' ≤ k (s + 1) → (s = j + 1 → i' = k s) →
      (∀ i, k 0 ≤ i → i < i' → scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) →
      (∀ r ≤ s, scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)
        (gridTime g (k r))) →
      LoewnerLe ((1 - Δ) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i')))
          (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').Lap ∧
        LoewnerLe (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω s i').Lap
          ((1 + Δ) • offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i'))) := by
  obtain ⟨C₁, A₁, Cord, hC₁, hA₁, hCord, hpathF⟩ := sf_field_path
  obtain ⟨C₁', A₁', CF, CI, Cord', 𝔪F, hC₁', hA₁', hCF, hCI, hCord', hstage⟩ :=
    sf_form_stage cg Cg aE B₀ hcg haE hB₀
  refine ⟨C₁, A₁, Cord, C₁', A₁', CF, CI, Cord', 𝔪F, hC₁, hA₁, hCord, hC₁', hA₁', hCF, hCI,
    hCord', ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ V CP Bs δ₀ L₀ Δ η m h h𝔪F hE hl4 g ℰ k ω hs hk N j hj hkN hsw
    hlen hroot0 hfield0 hlo0 hhi0 hdraw hjump hJA htests hstepB hstepF hstepF' h𝔟L h𝔟2 hNT hTL
    hL4 hβ4 hmesh hfsmall hδ₀0 hδ₀14 hεf36 hΔdef hΔ0 hη0 hη13 hηΔ hηsum s i' hsj hlo hhi
    hlast hOrd hOrdP
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hΔhalf : Δ ≤ 1 / 2 := by rw [hΔdef]; exact h.hΔ
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set β : ℝ := 𝔟 ^ (-(dExp / 100)) with hβ
  obtain ⟨h24, -, -, -⟩ := sf_beta h𝔟1 h𝔟L
  have hβ0 : 0 ≤ β := Real.rpow_nonneg h𝔟0.le _
  set ξ : ℝ := 𝔟 ^ (-bjExp) with hξ
  have hξ0 : 0 ≤ ξ := Real.rpow_nonneg h𝔟0.le _
  have hξβ : ξ ≤ β := Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, dExp])
  have hinv0 : 0 ≤ L⁻¹ := (inv_pos.2 hL0).le
  have h𝔪β : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 2 * β := by
    have h1 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ (𝔟 / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h2 : (𝔟 / 2) ^ (-(1 / 2 : ℝ)) = 𝔟 ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow h𝔟0.le (by norm_num), Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num),
        div_inv_eq_mul]
    have h3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _
    have h4 : 𝔟 ^ (-(1 / 2 : ℝ)) ≤ β :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
    have h5 := mul_le_mul h4 h3 (Real.rpow_nonneg (by norm_num) _) hβ0
    linarith
  set εf : ℝ := 𝔟 ^ (-(dExp / 200)) with hεf
  have hεf0 : 0 ≤ εf := Real.rpow_nonneg h𝔟0.le _
  set δy : ℝ := δ₀ + εf with hδy
  have hδy0 : 0 ≤ δy := add_nonneg hδ₀0 hεf0
  have hδy8 : δy ≤ 1 / 8 := by rw [hδy]; linarith
  set E2 : ℝ := (⌈2 * L₀⌉₊ : ℝ) with hE2
  have hE20 : 0 ≤ E2 := Nat.cast_nonneg _
  set aK : ℝ := (2 * CF * (Cord' * (1 + Real.log l) + 2) + 16 * CI) * β with haK
  set bK : ℝ := 8 * E2 * β + 2 * L⁻¹ with hbK
  set α : ℝ := 3 * δy + L⁻¹ with hα
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have haK0 : 0 ≤ aK := by
    have h1 : 0 ≤ Cord' * (1 + Real.log l) + 2 := by
      have := mul_nonneg hCord'.le (show (0 : ℝ) ≤ 1 + Real.log l by linarith)
      linarith
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCF.le) h1)
      (mul_nonneg (by norm_num) hCI.le)) hβ0
  have hbK0 : 0 ≤ bK := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE20) hβ0)
    (mul_nonneg (by norm_num) hinv0)
  have hα0 : 0 ≤ α := add_nonneg (mul_nonneg (by norm_num) hδy0) hinv0
  have hηsum' : α + aK * (60 * Real.log 𝔪) + (bK + 4 * ξ) * (60 * Real.log 𝔪 + 1) ≤ η := hηsum
  obtain ⟨hi'n, htime, hpath⟩ := sf_path h g ℰ k ω hs hk N j s i' hj hkN hsw hroot0 hdraw
    hjump hstepB hsj hlo hhi hlast hOrd
  have hker : ∀ r ≤ s, k r ≤ min (k (r + 1)) i' := fun r hr =>
    le_min (hk.monotone (Nat.le_succ r)) ((hk.monotone hr).trans hlo)
  have hsucc : ∀ r ≤ s, ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
      RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := fun r hr i h1 h2 =>
    sf_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 r i h1 (h2.trans (min_le_left _ _))
      ((hpath r hr).1 i h1 h2)
  have hrootP : ∀ r ≤ s, (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome := by
    intro r hr
    cases r with
    | zero => exact hroot0
    | succ r =>
      rw [← stageRunE_eq_pre]
      exact (hpath r (by omega)).1 _ (hk.monotone (Nat.le_succ r))
        (le_min le_rfl ((hk.monotone hr).trans hlo))
  have hBs := hsucc s le_rfl i' hlo (le_min hhi le_rfl)
  obtain ⟨hLT, hLP⟩ := sf_lap _ hBs
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg h.hm h.hfree
    (gridTime g i') (stb_time_nonneg g i')
  refine sf_forms_of_bound hUT hU0 hUP hUdet hLT hLP hη0 hΔ0 hηΔ fun f => ?_
  set q : ℝ → ℝ := fun t => f ⬝ᵥ (stepTestBound_Uref (l := l) E 𝔪 m t *ᵥ f) with hq
  set Φ : RespData l → ℝ := fun d => f ⬝ᵥ (offConstInv d.Lap *ᵥ f) with hΦ
  have hqm : ∀ x y : ℝ, x ≤ y → q x ≤ q y := fun x y hxy =>
    sf_U_mono (l := l) (E := E) h𝔪0 hY0 hxy f
  have hq0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ q t := fun t ht =>
    le_trans (stb_off_form f).1 (le_trans (h.hU1 f) (hqm 0 t ht))
  have hV1 : 1 ≤ V := hL1.trans h.hlV
  -- the gap of the incoming states
  have hgapP : ∀ r ≤ s, ∃ c : ℝ, 0 < c ∧
      LoewnerLe (c • offConst) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).Lap := by
    intro r hr
    have hRS := sf_preState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 r (hrootP r hr)
    obtain ⟨hPT, hPP⟩ := sf_lap _ hRS
    have hir : k r ≤ i' := (hk.monotone hr).trans hlo
    have ht0 := stb_time_nonneg g (k r)
    obtain ⟨hT, h0', hP', hdet'⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg h.hm h.hfree _ ht0
    obtain ⟨h0T, -, h0P, -⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg h.hm h.hfree 0 le_rfl
    have hcV := h.hcV _ ht0 (htime _ hir)
    rw [← sf_c0 (l := l) (E := E) h𝔪0 hY0] at hcV
    have hUs := stb_refU_le h0T h0P h.hUV hcV
    have hO := hOrdP r hr
    have hlo1 := hO.2.1
    have hhi1 := hO.2.2.1
    rw [← hΔdef] at hlo1 hhi1
    obtain ⟨hgapL, -⟩ := stb_Kd hT h0' hP' hdet' hPT hPP hΔ0 hΔhalf (t := 2 * V)
      (by linarith) hUs hlo1 hhi1
    refine ⟨(2 * (2 * V))⁻¹, inv_pos.2 (by linarith), fun f' => ?_⟩
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hgapL f'
  have hξ12 : ξ ≤ 1 / 2 := by linarith
  have hjumpf : ∀ r ≤ s, |Φ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) -
      Φ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)| ≤ 2 * ξ * Φ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) := by
    intro r hr
    have hRSP := sf_preState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 r (hrootP r hr)
    have hRSA := hsucc r hr (k r) le_rfl (hker r hr)
    obtain ⟨hPT, hPP⟩ := sf_lap _ hRSP
    obtain ⟨hDT, hDP⟩ := sf_lap _ hRSA
    have hP0' := (field_markov _ hRSP).2.2.2.2.2.1
    have hD0' := (field_markov _ hRSA).2.2.2.2.2.1
    obtain ⟨c, hc, hgc⟩ := hgapP r hr
    have hPdet := sf_gap_unit hc hgc
    have hJA' := hJA r (le_trans hr hsj)
    have hAeq : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r) =
        stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) :=
      (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl
        (hk (Nat.lt_succ_self r))).symm
    rw [hAeq] at hJA'
    have hlo' := hJA'.2.2.2.1
    have hhi' := hJA'.2.2.2.2
    have h1ξ : 0 < 1 - ξ := by linarith
    have hDdet : IsUnit ((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).Lap + constProj).det := by
      refine sf_gap_unit (mul_pos h1ξ hc) fun f' => ?_
      refine le_trans ?_ (hlo' f')
      have h1 := hgc f'
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      rw [smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 h1ξ.le
    exact sf_jump_forms hPT hPP hPdet hP0' hDT hDP hD0' hDdet hξ0 hξ12 hlo' hhi' f
  -- the start
  have hstart : |Φ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) - q (gridTime g (k 0))| ≤
      2 * δ₀ * q (gridTime g (k 0)) := by
    have ht0 := stb_time_nonneg g (k 0)
    obtain ⟨hT, h0', hP', hdet'⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg h.hm h.hfree _ ht0
    obtain ⟨hKP, -, -, hKT⟩ := stb_K hT hP' hdet'
    obtain ⟨-, -, hKK, hKdet⟩ := stb_offInv hT hP' hdet' (t := 1) one_ne_zero
    have hRSP := sf_preState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY0 h𝔟1 0 (hrootP 0 (by omega))
    obtain ⟨hDT, hDP⟩ := sf_lap _ hRSP
    have hD0' := (field_markov _ hRSP).2.2.2.2.2.1
    obtain ⟨c, hc, hgc⟩ := hgapP 0 (by omega)
    have h1 := sf_jump_forms (LP := offConstInv (stepTestBound_Uref (l := l) E 𝔪 m
        (gridTime g (k 0)))) (LD := (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap) hKT hKP hKdet
      (sf_inv_nonneg hT hP' hdet' h0') hDT hDP hD0' (sf_gap_unit hc hgc) hδ₀0
      (by linarith) hlo0 hhi0 f
    have hKK' : offConstInv (offConstInv (stepTestBound_Uref (l := l) E 𝔪 m
        (gridTime g (k 0)))) = stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0)) := hKK
    rw [hKK'] at h1
    exact h1
  -- the stage step
  have hstagef : ∀ r ≤ s,
      |Φ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')) -
        Φ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) -
        (q (gridTime g (min (k (r + 1)) i')) - q (gridTime g (k r)))| ≤
      α * (q (gridTime g (min (k (r + 1)) i')) - q (gridTime g (k r))) +
        (aK * (gridTime g (min (k (r + 1)) i') - gridTime g (k r)) + bK) *
          q (gridTime g (min (k (r + 1)) i')) := by
    intro r hr
    rcases (hker r hr).eq_or_lt with h0 | h0
    · rw [← h0, sub_self, sub_self, sub_self, abs_zero, mul_zero, sub_self, mul_zero,
        zero_add, zero_add]
      exact mul_nonneg hbK0 (hq0 _ (stb_time_nonneg g _))
    have hrj : r ≤ j := by
      by_contra hc
      have hrs : r = s := by omega
      have h1 := hlast (by omega)
      rw [← hrs] at h1
      have h2 := min_le_right (k (r + 1)) i'
      omega
    set e := min (k (r + 1)) i' with he
    have hei : e ≤ i' := min_le_right _ _
    have her : e ≤ k (r + 1) := min_le_left _ _
    obtain ⟨-, hOrdS, hstop⟩ := hpath r hr
    have hy : ∀ i, k r ≤ i → i < e → ∀ x,
        |(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).y x - 1| ≤ δy := by
      intro i hi1 hi2
      have h1 := hpathF l h g ℰ k ω hs hk N j hj hkN hsw hroot0 hfield0 hdraw hjump
        (fun r hr => (htests r hr).1) hstepB hstepF h𝔟L hNT hfsmall
        r i (by omega) hi1 (by omega) (fun hc => by omega)
        (fun i₂ h2 h3 => hOrd i₂ h2 (by omega)) (fun r' hr' => hOrdP r' (by omega))
      exact fun x => sf_y hY0 h1 x
    exact hstage l h h𝔪F hE hl4 g ℰ k ω hs hk r e h0 her (hei.trans hi'n)
      (fun i hi => htime i (hi.trans hei)) hOrdS hstop (htests r hrj).1 (htests r hrj).2
      (hsucc r hr e h0.le le_rfl) (hlen r (by omega)) hstepF' hTL hL4 hβ0 h24
      h𝔪β hy hδy0 hδy8 hmesh hinv0 f
  have hbound : ∀ r ≤ s, α + aK * (gridTime g (min (k (r + 1)) i') - gridTime g (k 0)) +
      (bK + 4 * ξ) * (r + 1) ≤ η := by
    intro r hr
    have h1 : gridTime g (min (k (r + 1)) i') - gridTime g (k 0) ≤ 60 * Real.log 𝔪 := by
      linarith [htime _ (min_le_right (k (r + 1)) i'), stb_time_nonneg g (k 0)]
    have h2 : (r : ℝ) + 1 ≤ 60 * Real.log 𝔪 + 1 := by
      have : (r : ℝ) ≤ N := by exact_mod_cast le_trans hr (le_trans hsj hj)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 haK0
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ bK + 4 * ξ by linarith)
    linarith
  have hind := sf_form_induct s
    (fun r => Φ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)))
    (fun r => Φ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (min (k (r + 1)) i')))
    (fun r => Φ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r))
    (fun r => gridTime g (k r)) (fun r => gridTime g (min (k (r + 1)) i')) q
    (δ₀ := δ₀) (ξ := ξ) (α := α) (a := aK) (b := bK) hqm
    (fun r => hq0 _ (stb_time_nonneg g _))
    (fun r hr => stb_time_mono g (hker r hr))
    (fun r _ => stb_time_mono g (hk.monotone (Nat.zero_le r))) hξ0 haK0 hbK0
    (by rw [hα, hδy]; linarith) hα0 hstart
    (fun r hr => by
      have e : min (k (r + 1)) i' = k (r + 1) :=
        min_eq_left ((hk.monotone hr).trans hlo)
      rw [e]
      exact ⟨by rw [stageRunDataE_eq_pre], rfl⟩)
    hjumpf hstagef
  have hres := hind (fun r hr => (hbound r hr).trans (by linarith)) s le_rfl
  have hes : min (k (s + 1)) i' = i' := min_eq_right hhi
  have h1 := hbound s le_rfl
  rw [hes] at hres h1
  exact hres.trans (mul_le_mul_of_nonneg_right h1 (hq0 _ (stb_time_nonneg g _)))

/-- The form lines of the scalar step (§14.1): along a stage of the `ℰ`-process and across its
joins, `(1 − Δ)𝓛̄_s ≼ 𝓛 ≼ (1 + Δ)𝓛̄_s` at every node and every incoming state of the prefix. -/
theorem scForm_line (aE cg Cg : ℝ) : ScLineStmtE (@ScFormLines) aE cg Cg := by
  intro haE hcg _ CP Bs _ _ B₀ DS Ab aρ hB₀ _ hAb haρ Ca Cs Bc _ hCs _ jmax
  have hB₀0 : 0 ≤ B₀ := le_trans (by norm_num) hB₀
  obtain ⟨C₁, A₁, Cord, C₁', A₁', CF, CI, Cord', 𝔪F, hC₁, hA₁, hCord, hC₁', hA₁', hCF, hCI,
    hCord', hpath⟩ := sf_form_path cg Cg aE B₀ hcg haE hB₀0
  refine ⟨7 * Cs, dExp / 400, by positivity, by norm_num [dExp], fun C ϑ hC hϑ hϑle L₀ hL₀ => ?_⟩
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC
  obtain ⟨𝔪₁, -, henv⟩ := sf_env_ex aE cg Cg haE hcg B₀ Ab aρ C ϑ hB₀0 hAb haρ hCpos hϑ
  set K : ℝ := 4 / cg + 1 with hK
  have hK0 : 0 < K := by
    rw [hK]; linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hcg]
  have hKF0 : 0 ≤ 100 * Cord * (B₀ + 2) * Ab ^ 2 + 400 * Ab := by
    have h1 : 0 ≤ Ab := by linarith
    have h2 : 0 ≤ B₀ + 2 := by linarith
    positivity
  have hKK0 : 0 ≤ (1 + 120 * CF * (Cord' * (B₀ + 2) + 2) + 960 * CI +
      61 * (6 + 8 * (⌈2 * L₀⌉₊ : ℝ))) * Ab ^ 2 := by
    have h2 : 0 ≤ B₀ + 2 := by linarith
    positivity
  obtain ⟨M, hM1, hM⟩ := sf_small _ hKF0
  obtain ⟨M', hM'1, hM'⟩ := sf_small _ hKK0
  set M₂ : ℝ := (36 : ℝ) ^ (400 / dExp) with hM₂
  have hM₂0 : 0 ≤ M₂ := Real.rpow_nonneg (by norm_num) _
  refine ⟨4 * (max A₁ A₁' + aρ + 40),
    max 𝔪₁ (max 𝔪F (max (max (8000 / 3 * K ^ 18) (max (2 * C₁ * K ^ A₁) (2 * C₁' * K ^ A₁'))
      + 1) (max (M ^ Ab) (max (M' ^ Ab) (M₂ ^ Ab))))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ _ hl32 hlB E hE m hm hgap n Ωs _ P _ g hmesh N k hk ℰ hs _
    ρ Δ s₀ K_ A B d₀ c₀ ξ Ord D Pre Join ω j hj hst hts hjn
  have h𝔪F : 𝔪F ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪rest := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪big : max (8000 / 3 * K ^ 18) (max (2 * C₁ * K ^ A₁) (2 * C₁' * K ^ A₁')) + 1 ≤ 𝔪 :=
    (le_max_left _ _).trans h𝔪rest
  have h𝔪M : M ^ Ab ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪rest)
  have h𝔪M' : M' ^ Ab ≤ 𝔪 := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪rest))
  have h𝔪M₂ : M₂ ^ Ab ≤ 𝔪 := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪rest))
  obtain ⟨h, h𝔪L, h𝔟L, h𝔟low, -⟩ :=
    henv 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 l hl32 hlB E hE m hm hgap
  have h𝔪2 : 2048 ≤ 𝔪 := h.h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith [h.hY8]
  have h𝔟1 : 1 < 𝔟 := h.h𝔟
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL1 : 1 ≤ L := h𝔪1.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have hL4 : 4 ≤ L := le_trans (by linarith) h𝔪L
  have h1big : 8000 / 3 * K ^ 18 < L := by
    have := le_max_left (8000 / 3 * K ^ 18) (max (2 * C₁ * K ^ A₁) (2 * C₁' * K ^ A₁'))
    linarith
  have h2big : 2 * C₁ * K ^ A₁ < L := by
    have h1 := le_max_right (8000 / 3 * K ^ 18) (max (2 * C₁ * K ^ A₁) (2 * C₁' * K ^ A₁'))
    have h2 := le_max_left (2 * C₁ * K ^ A₁) (2 * C₁' * K ^ A₁')
    linarith
  have h3big : 2 * C₁' * K ^ A₁' < L := by
    have h1 := le_max_right (8000 / 3 * K ^ 18) (max (2 * C₁ * K ^ A₁) (2 * C₁' * K ^ A₁'))
    have h2 := le_max_right (2 * C₁ * K ^ A₁) (2 * C₁' * K ^ A₁')
    linarith
  have hmeshle : ∀ A' : ℝ, A' ≤ max A₁ A₁' → g.mesh ≤ L ^ (-(4 * (A' + aρ + 40))) :=
    fun A' hA' => le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hsteps := sf_steps g ω h𝔪1 hL1 hK0 (by linarith : 0 < C₁) hA₁ haρ h1big h2big
    (hmeshle A₁ (le_max_left _ _))
  have hsteps' := sf_steps g ω h𝔪1 hL1 hK0 (by linarith : 0 < C₁') hA₁' haρ h1big h3big
    (hmeshle A₁' (le_max_right _ _))
  have hsw : gridTime g (k N) = 60 * Real.log 𝔪 := hk.2.2.2.1
  have hk0n : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  obtain ⟨hroot0, hfield0, hlo0, hhi0⟩ := sf_start (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) g ℰ k ω
    hk0n hst
  have hlogmb : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have hlogl : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have hlogl' : Real.log l ≤ (B₀ + 1) * (Ab * Real.log 𝔟) := by
    have h1 : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
      rw [← Real.log_rpow h𝔪0]
      refine Real.log_le_log ?_ hlB
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    exact h1.trans (mul_le_mul_of_nonneg_left hlogmb (by linarith))
  have hTL : 60 * Real.log 𝔪 ≤ L := by
    have h1 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
    have h2 : 60 * 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
    have h3 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    have h4 : 𝔪 ^ 64 ≤ L := by
      calc 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hl32 2
    linarith
  -- the thresholds on `𝔟`
  have hAbne : Ab ≠ 0 := by linarith
  have hbig : ∀ M₀ : ℝ, 0 ≤ M₀ → M₀ ^ Ab ≤ 𝔪 → M₀ ≤ 𝔟 := by
    intro M₀ h0 h1
    refine le_trans ?_ h𝔟low
    have h2 : (M₀ ^ Ab) ^ (1 / Ab) = M₀ := by
      rw [← Real.rpow_mul h0, mul_one_div_cancel hAbne, Real.rpow_one]
    calc M₀ = (M₀ ^ Ab) ^ (1 / Ab) := h2.symm
      _ ≤ 𝔪 ^ (1 / Ab) :=
        Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h1 (div_nonneg zero_le_one (by linarith))
  have h400 : 𝔟 ^ (-(dExp / 400)) ≤ 1 / 36 := by
    have h1 : M₂ ≤ 𝔟 := hbig M₂ hM₂0 h𝔪M₂
    have h2 : (36 : ℝ) ≤ 𝔟 ^ (dExp / 400) := by
      have h3 := Real.rpow_le_rpow hM₂0 h1 (show 0 ≤ dExp / 400 by norm_num [dExp])
      have h4 : M₂ ^ (dExp / 400) = 36 := by
        rw [hM₂, ← Real.rpow_mul (by norm_num)]
        have e : 400 / dExp * (dExp / 400) = 1 := by norm_num [dExp]
        rw [e, Real.rpow_one]
      rwa [h4] at h3
    rw [Real.rpow_neg h𝔟.le, one_div]
    exact inv_anti₀ (by norm_num) h2
  have hY15 : 0 ≤ m.im ^ (-(0.15 : ℝ)) := Real.rpow_nonneg hY0.le _
  obtain ⟨hfsmall, hδ₀14, hεf36, hη0, hη13, hηΔ⟩ := sf_form_num (CF := CF) (CI := CI)
    (Cord := Cord) (Cord' := Cord') (E2 := (⌈2 * L₀⌉₊ : ℝ)) (B₀ := B₀) (Ab := Ab) (C := C)
    (Cs := Cs) (ϑ := ϑ) (𝔪 := 𝔪) (𝔟 := 𝔟) (L := L) (w := Real.log l)
    (y15 := m.im ^ (-(0.15 : ℝ))) hCord.le hCord'.le hCF.le hCI.le (Nat.cast_nonneg _) hB₀0 hAb
    h𝔟1 h𝔟L h𝔪1 hlogmb hlogl hlogl' (hM 𝔟 (hbig M (by linarith) h𝔪M))
    (hM' 𝔟 (hbig M' (by linarith) h𝔪M')) h400 h.hΔ hC hCs.le hY15 hϑle
  have hΔ0 : 0 ≤ Δ := by
    have h1 : 0 ≤ C * m.im ^ (-(0.15 : ℝ)) := mul_nonneg hCpos.le hY15
    have h2 : 0 ≤ 𝔟 ^ (-ϑ) := Real.rpow_nonneg h𝔟.le _
    exact add_nonneg h1 h2
  have hβ4 : 𝔟 ^ (-(dExp / 100)) ≤ 1 / 4 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])) h.hQ
  have hmesh1 : ∀ i, gridTime g (i + 1) - gridTime g i ≤ L⁻¹ := by
    intro i
    refine (stb_step_le_mesh g i).trans (le_trans hmesh ?_)
    rw [← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    have := le_max_left A₁ A₁'
    linarith
  have hNT : (N : ℝ) ≤ 60 * Real.log 𝔪 := by
    have h1 := sf_stages g k hL₀ hk.2.2.2.2 N le_rfl
    have h2 := stb_time_nonneg g (k 0)
    linarith
  have hU := hpath l h h𝔪F hE hl4 g ℰ k ω hs hk.1 N j hj hk.2.1 hsw
    (fun r hr => (hk.2.2.2.2 r hr).2) hroot0 hfield0 hlo0 hhi0
    (fun r hr => (hts r hr).1.1) (fun r hr => (hjn r hr).1) (fun r hr => (hjn r hr).2.1)
    (fun r hr => hts r hr) (fun i hi hd => (hsteps i hi hd).1)
    (fun i hi hd => (hsteps i hi hd).2) (fun i hi hd => (hsteps' i hi hd).2) h𝔟L h𝔟2 hNT hTL hL4
    hβ4 hmesh1 hfsmall (mul_nonneg hCs.le hY15) hδ₀14
    (show 𝔟 ^ (-(dExp / 200)) ≤ 1 / 36 from hεf36) (show Δ = _ from rfl) hΔ0 hη0 hη13 hηΔ
    le_rfl
  constructor
  · intro i hi hik hOrd hOrdP
    set s := Nat.findGreatest (fun s => k s ≤ i) (j + 1) with hsdef
    have hsj : s ≤ j + 1 := Nat.findGreatest_le _
    have hks : k s ≤ i := Nat.findGreatest_spec (P := fun s => k s ≤ i) (Nat.zero_le _) hi
    have hlt : i < k (s + 1) := by
      rcases hsj.lt_or_eq with h' | h'
      · by_contra hc
        exact Nat.findGreatest_is_greatest (P := fun s => k s ≤ i) (n := j + 1) (k := s + 1)
          (by omega) (by omega) (not_lt.1 hc)
      · rw [h']
        exact lt_of_le_of_lt hik (hk.1 (Nat.lt_succ_self _))
    have hlast : s = j + 1 → i = k s := fun h' => le_antisymm (h' ▸ hik) hks
    have hres := hU s i hsj hks hlt.le hlast hOrd
      (fun r hr => hOrdP r ((hk.1.monotone hr).trans hks))
    rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk.1 ω s i hks hlt] at hres
    exact hres
  · intro j' hj1 hj' hOrd hOrdP
    obtain ⟨s, rfl⟩ : ∃ s, j' = s + 1 := ⟨j' - 1, by omega⟩
    have hres := hU s (k (s + 1)) (by omega) (hk.1.monotone (Nat.le_succ s)) le_rfl
      (fun h' => by omega) (fun i hi hlt => hOrd i hi hlt) (fun r hr => hOrdP r (by omega))
    rw [stageRunDataE_eq_pre] at hres
    exact hres

end Anderson2D.Stage
