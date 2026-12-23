module

public import Anderson2D.PathWarm.TwStartLines
public import Anderson2D.PathWarm.TwLines
public import Anderson2D.PathWarm.TwStart
public import Anderson2D.PathWarm.TwWarmJoin
public import Anderson2D.PathWarm.TwWarmBounds
public import Anderson2D.Stage.PropAssemblyPath
public import Anderson2D.Stage.PropAssemblyStart
public import Anderson2D.Stage.StartConj
public import Anderson2D.Stage.CellsJoin

/-!
# The pieces of the path at the transition

The inputs of the induction along the joins for Proposition 16 [tw:warm] at the transition frame:
the scalar, smoothing and row lines of §20 as one pathwise piece, the allowances (20.1) [tw:caps],
the stopped bundle and the outputs of Proposition 9 [co:jump] at the first join, and the joins of a
realization.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The scalar, smoothing and row pieces -/

/-- The weight of (15.5) [co:weighted] at the rate `0` is one. -/
private theorem twWarmPath_setWeight_zero (d : RespData l) (bS R : ℝ) (I : Finset (Site l)) :
    setWeight d 0 bS R I = 1 := by
  simp [setWeight]

/-- The outputs `JoinOK` of Proposition 9 [co:jump] contain the two column lines of `TwJoin`: the
weighted column line at the rate `0`. -/
theorem twWarmPath_join {𝔟 Ab aEnd bS : ℝ} {A : ℝ → ℝ} {s₀ s : ℝ} {dpre d : RespData l}
    {ℰ : Matrix (Site l) (Site l) ℝ} (hq : 0 ≤ aEnd * kwExp / (1600 * Ab))
    (h : JoinOK 𝔟 Ab aEnd bS A s₀ dpre d ℰ s) : TwJoin 𝔟 Ab aEnd bS A s₀ dpre d ℰ s := by
  refine ⟨h, fun x => ?_⟩
  obtain ⟨b1, b2⟩ := h.2.2.2 0 le_rfl hq
  have c1 := b1.2.1 x
  have c2 := b2.2.1 x
  rw [twWarmPath_setWeight_zero, one_mulVec] at c1 c2
  exact ⟨c1, c2⟩

/-- A line of §20 at the transition frame as a pathwise piece on the stopped bundle with the join
outputs `JoinOK`, with tests of rate `𝔪^{−D_*}/64`. -/
theorem twWarmPath_ofTail {κ c C ϑ₁ : ℝ} {CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ}
    {Ab B₀ DS aρ CF Cc : ℝ} {Mo : ℕ} {t2 : Tier2} {t4 : Tier4} {t6 : Tier6}
    {LineN LineJ : ℝ → LineFn} (hq : 0 ≤ t6.aEnd * kwExp / (1600 * Ab))
    (h : TwTail κ c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6 LineN LineJ) :
    AsmTail (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (prop_PathBody (twUnitFrame κ c C ϑ₁ CspF) twCaps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
        (prop_UnitRate DS) LineN LineJ) := by
  obtain ⟨j, h⟩ := h
  refine ⟨j, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀, ϑ₀, hC₀, hϑ₀, h⟩ := h L₀ hL Cs jmax hCs hj
  refine ⟨C₀, ϑ₀, hC₀, hϑ₀, fun C' ϑ hok => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h C' ϑ hok
  refine ⟨Ag, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF => ?_⟩
  obtain ⟨T, hT, h⟩ := h 𝔪 𝔟 h𝔪 l E m n Ωs P g N k hf Fam hF
  refine ⟨T, prop_tests_of_step hT, fun ℰ hℰ ω i hi hω ht hjn => ?_⟩
  exact h ℰ hℰ ω i hi hω.1.1 ht fun j' hj' => twWarmPath_join hq (hjn j' hj')

/-- The scalar, smoothing and row lines of §20 as one pathwise piece on the stopped bundle at the
transition frame, with tests of rate `(3/64)𝔪^{−D_*}`. -/
theorem twWarmPath_pieces {κ c C ϑ₁ : ℝ} {CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ}
    (hsc : TwScLine κ c C ϑ₁ CspF) (hsm : TwSmLine κ c C ϑ₁ CspF)
    (hrow : TwRowLine κ c C ϑ₁ CspF) :
    ∃ CP₁ : ℝ, 0 < CP₁ ∧ ∀ CP : ℝ, CP₁ ≤ CP → ∃ B₁ : ℝ, 0 < B₁ ∧
    ∀ (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6), 1 ≤ Ab →
      Step5 B₀ DS aρ CF Cc → t2.OK → t4.OK → t6.OK → t2.CP = CP → B₁ ≤ t2.Bs →
      AsmTail (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
        (prop_PathBody (twUnitFrame κ c C ϑ₁ CspF) twCaps Ab B₀ DS aρ CF Cc Mo t2 t4 t6
          (fun 𝔪 => 𝔪 ^ (-DS) / 64 + (𝔪 ^ (-DS) / 64 + 𝔪 ^ (-DS) / 64))
          (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => prop_PieceLine t2 t8 c Δ dF sF d s)
          (fun Δ _ _ t2 _ _ t8 c _ _ dF sF d s => prop_PieceLine t2 t8 c Δ dF sF d s)) := by
  obtain ⟨CP₁, hCP₁, hsm⟩ := hsm
  refine ⟨CP₁, hCP₁, fun CP hCP => ?_⟩
  obtain ⟨B₁, hB₁, hrow⟩ := hrow CP (hCP₁.trans_le hCP)
  refine ⟨B₁, hB₁, fun Ab B₀ DS aρ CF Cc Mo t2 t4 t6 hAb h5 h2 h4 h6 hCP' hBs => ?_⟩
  have hU := twUnitFrame_meshMono κ c C ϑ₁ CspF
  have hq : 0 ≤ t6.aEnd * kwExp / (1600 * Ab) := by
    have h1 : 0 < t6.aEnd := h6.1.trans h6.2.1
    have h2 : (0 : ℝ) < kwExp := by norm_num [kwExp]
    positivity
  have hr : ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → 0 ≤ 𝔪 ^ (-DS) / 64 := fun 𝔪 h1 =>
    div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have p1 := twWarmPath_ofTail hq (hsc t2 h2 Ab hAb t4 h4 Mo B₀ DS aρ CF Cc h5 t6 h6)
  have p2 := twWarmPath_ofTail hq
    (hsm t2 h2 (hCP.trans_eq hCP'.symm) Ab hAb t4 h4 Mo B₀ DS aρ CF Cc h5 t6 h6)
  have p3 := twWarmPath_ofTail hq (hrow t2 h2 hCP' hBs Ab hAb t4 h4 Mo B₀ DS aρ CF Cc h5 t6 h6)
  exact prop_asm_body_and hU hr (fun 𝔪 h1 => add_nonneg (hr 𝔪 h1) (hr 𝔪 h1)) p1
    (prop_asm_body_and hU hr hr p2 p3)

/-! ### The allowances and the scales of a realization -/

/-- Lower bounds of `𝔟` from `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem twWarmPath_large {Ab 𝔪 𝔟 x : ℝ} (hAb : 1 ≤ Ab) (h𝔟 : 0 < 𝔟) (hmb : 𝔪 ≤ 𝔟 ^ Ab)
    (hx : 0 ≤ x) (h : x ^ Ab ≤ 𝔪) : x ≤ 𝔟 :=
  (Real.rpow_le_rpow_iff hx h𝔟.le (by linarith)).1 (h.trans hmb)

/-- The allowances (20.1) [tw:caps] at the transition frame have the properties `prop_CapsBody` that
the step units ask, for all large `𝔪`. -/
theorem twWarmPath_caps {κ c C ϑ₁ : ℝ} (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF L₀s : ℝ) {t2 : Tier2} (h2 : t2.OK) :
    AsmTail (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ CF L₀s (prop_CapsBody twCaps t2) := by
  have hBs : 0 < t2.Bs := h2.2.2.1
  obtain ⟨𝔪₁, h1⟩ := twUnitFrame_root κ c C ϑ₁ CspF hc hC Ab
  obtain ⟨𝔪₂, h2⟩ := tw_capHyp c C Ab t2.Bs hc hC hAb hBs
  obtain ⟨𝔪₃, h3⟩ := tw_margin c C Ab t2.Bs hc hC hAb hBs
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ _ =>
    ⟨0, max (max 𝔪₁ 𝔪₂) (max 𝔪₃ (max 2 (2 ^ Ab))), ?_⟩⟩⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3, h𝔪2, mb⟩ := h𝔪
  obtain ⟨hYlo, hYup, -⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  obtain ⟨h𝔟0, h𝔟2, hmb, -⟩ := id hf
  obtain ⟨hBK, -, -⟩ := h3 𝔪 𝔟 m.im m3 h𝔟0 h𝔟2 hmb hYlo hYup
  have b2 := twWarmPath_large hAb h𝔟0 hmb zero_le_two mb
  have hY : 0 < m.im := lt_of_lt_of_le hc hYlo
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  refine ⟨h2 𝔪 𝔟 m.im m2 h𝔟0 h𝔟2 hmb hYlo hYup, ?_⟩
  change twA 𝔪 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 4 ≤
      16 * (𝔪 / m.im) * 𝔟 ^ (-(dExp / 250))
  set s₀ := dExp * Real.log 𝔟 with hs₀
  obtain ⟨hB1, hB2⟩ := hBK s₀ le_rfl
  have hK : 0 < 𝔪 / m.im := div_pos h𝔪0 hY
  rw [div_le_iff₀ hK] at hB2
  have hj : 𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s₀ ^ 4 ≤ 𝔪 ^ (-(0.069 : ℝ)) * (𝔪 / m.im) := by
    refine le_trans ?_ (hB1.trans hB2)
    unfold twBflat
    linarith
  have hjj : 𝔟 ^ bjExp * 𝔟 ^ (-bjExp) = 1 := by
    rw [← Real.rpow_add h𝔟0, add_neg_cancel, Real.rpow_zero]
  have hbd : 𝔟 ^ bjExp * 𝔪 ^ (-(0.069 : ℝ)) ≤ 𝔟 ^ (-(dExp / 250)) := by
    have h4 : 𝔟 ^ (bjExp + dExp / 250) ≤ 𝔪 ^ (0.069 : ℝ) := by
      refine (Real.rpow_le_rpow h𝔟0.le h𝔟𝔪 (by norm_num [bjExp, dExp])).trans ?_
      rw [← Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [bjExp, dExp])
    have h5 : 𝔟 ^ bjExp = 𝔟 ^ (bjExp + dExp / 250) * 𝔟 ^ (-(dExp / 250)) := by
      rw [← Real.rpow_add h𝔟0]; ring_nf
    have h6 : 𝔪 ^ (0.069 : ℝ) * 𝔪 ^ (-(0.069 : ℝ)) = 1 := by
      rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
    have h7 : 0 ≤ 𝔟 ^ (-(dExp / 250)) * 𝔪 ^ (-(0.069 : ℝ)) := by positivity
    calc 𝔟 ^ bjExp * 𝔪 ^ (-(0.069 : ℝ)) =
        𝔟 ^ (bjExp + dExp / 250) * (𝔟 ^ (-(dExp / 250)) * 𝔪 ^ (-(0.069 : ℝ))) := by
          rw [h5]; ring
      _ ≤ 𝔪 ^ (0.069 : ℝ) * (𝔟 ^ (-(dExp / 250)) * 𝔪 ^ (-(0.069 : ℝ))) :=
          mul_le_mul_of_nonneg_right h4 h7
      _ = 𝔟 ^ (-(dExp / 250)) * (𝔪 ^ (0.069 : ℝ) * 𝔪 ^ (-(0.069 : ℝ))) := by ring
      _ = _ := by rw [h6, mul_one]
  have hbp : 0 < 𝔟 ^ (-(dExp / 250)) := Real.rpow_pos_of_pos h𝔟0 _
  calc twA 𝔪 𝔟 s₀ s₀ ^ 4 = 𝔟 ^ bjExp * (𝔟 ^ (-bjExp) * twA 𝔪 𝔟 s₀ s₀ ^ 4) := by
        rw [← mul_assoc, hjj, one_mul]
    _ ≤ 𝔟 ^ bjExp * (𝔪 ^ (-(0.069 : ℝ)) * (𝔪 / m.im)) :=
        mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg h𝔟0.le _)
    _ = 𝔟 ^ bjExp * 𝔪 ^ (-(0.069 : ℝ)) * (𝔪 / m.im) := by ring
    _ ≤ 𝔟 ^ (-(dExp / 250)) * (𝔪 / m.im) := mul_le_mul_of_nonneg_right hbd hK.le
    _ ≤ _ := by nlinarith [mul_pos hbp hK]

/-- The scales of a realization of the transition frame at large `𝔪`: `0 < 𝔪`, `1 < 𝔟`,
`c ≤ Y ≤ C(2 + log 𝔪)`, `Y² ≤ 𝔪`, `s₀ = d log 𝔟 < 30Λ` with the first stages after `30Λ` and
`31Λ`, `𝔟 ≥ 𝔟₀` and `Δ = 𝔟^{−ϑ} ≤ 1/2`. -/
theorem twWarmPath_scale {κ c C ϑ₁ : ℝ} (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF L₀s 𝔟₀ : ℝ) :
    AsmTail (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ CF L₀s
      (fun L₀ _ _ _ ϑ 𝔪 𝔟 _ _ _ m _ _ _ _ _ g N k _ =>
      (0 < 𝔪 ∧ 1 < 𝔟 ∧ 0 < m.im ∧ c ≤ m.im ∧ m.im ≤ C * (2 + Real.log 𝔪) ∧ m.im ^ 2 ≤ 𝔪) ∧
      (dExp * Real.log 𝔟 < 30 * Real.log 𝔪 ∧
        30 * Real.log 𝔪 ≤ firstStart g k N (30 * Real.log 𝔪) ∧
        31 * Real.log 𝔪 ≤ firstStart g k N (31 * Real.log 𝔪)) ∧
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k ∧
      𝔟₀ ≤ 𝔟 ∧ 𝔟 ^ (-ϑ) ≤ 1 / 2) := by
  obtain ⟨m₁, h1⟩ := twUnitFrame_root κ c C ϑ₁ CspF hc hC Ab
  obtain ⟨m₂, -, h2⟩ := stb_log_large (K0 := 2 * C) (K1 := C) (K2 := 1) (e := 1 / 2)
    (by positivity) hC.le one_pos (by norm_num)
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC', hϑ, -⟩ := hok
  obtain ⟨m₃, h3⟩ := twUnitFrame_delta κ c C ϑ₁ CspF ⟨Cs, jmax, C', ϑ⟩ hϑ (one_pos.trans_le hC')
    (1 / 2) (by norm_num) Ab
  refine ⟨0, max (max m₁ m₂) (max m₃ (max 2 ((max 2 𝔟₀) ^ Ab))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3, h𝔪2, m5⟩ := h𝔪
  obtain ⟨r1, r2, -⟩ := h1 _ _ _ 𝔪 𝔟 l E m n g N k m1 hf
  have hD := (h3 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m3 hf).2
  obtain ⟨f1, f2, f3, -, -, -, -, -, -, -, f11⟩ := hf
  have hb := twWarmPath_large hAb f1 f3 (zero_le_two.trans (le_max_left _ _)) m5
  have hb2 : 2 ≤ 𝔟 := (le_max_left _ _).trans hb
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc.trans_le r1
  have hΛ : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have hlb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have h4 := Real.log_le_log f1 f2
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h4
    have h5 := Real.log_le_log (by norm_num) h𝔪2
    linarith
  refine ⟨⟨h𝔪0, by linarith, hY, r1, r2, ?_⟩, ⟨?_, rowExpStart_firstStart g k N ?_,
    rowExpStart_firstStart g k N ?_⟩, f11, (le_max_right _ _).trans hb, hD⟩
  · have h4 := h2 𝔪 m2
    have h5 : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by linarith
    calc m.im ^ 2 ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hY.le h5 2
      _ = 𝔪 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
  · have : dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left hlb (by norm_num [dExp])
    norm_num [dExp] at this ⊢
    linarith
  · rw [f11.2.2.2.1]; linarith
  · rw [f11.2.2.2.1]; linarith

/-- Proposition 9 [co:jump] at every join of the transition frame, as a tail: the outputs `JoinOK`
from the root, `JumpHyp`, the local Poincaré inequality, cells of the join geometry and allowed
corrections. -/
theorem twWarmPath_joins {κ c C ϑ₁ : ℝ} (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF aρ : ℝ) {Cc : ℝ} (hCc : 0 < Cc) {t6 : Tier6}
    (h6 : t6.OK) {Cgp : ℝ} (hCgp : 0 < Cgp) :
    AsmTail (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (fun _ _ _ C' _ 𝔪 𝔟 l _ E m n Ωs _ _ _ g _ k _ =>
      ∀ (κc : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κc) (ω : GridSpace (Site l) n Ωs)
        (j : ℕ) (d₀ : RespData l) (c₀ s₀ s B : ℝ) (A : ℝ → ℝ),
        let d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω j
        (stagePreRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω j).isSome → s₀ ≤ s →
        0 < A s → JumpHyp d d₀ c₀ s 𝔪 𝔟 (A s) B C' t6.aEnd t6.bS (capLen 𝔟 s₀ s) →
        LocalPoinc d Cgp → CellGeom d (a.cell j) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) j ω d →
        JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀ d
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω (k j))
          (stageCorrE' a j ω) s) := by
  obtain ⟨m₁, h1⟩ := twUnitFrame_root κ c C ϑ₁ CspF hc hC Ab
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C' ϑ hok => ?_⟩⟩
  obtain ⟨m₂, h2⟩ := prop_asm_joinOK_jump C' t6.aEnd t6.bS (B₀ + 1) Ab Cc Cgp
    (one_pos.trans_le hok.2.2.1) (h6.1.trans h6.2.1) h6.2.2.1 h6.2.2.2.1 hAb hCc hCgp
  refine ⟨0, max m₁ m₂, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ => ?_⟩
  obtain ⟨r1, -⟩ := h1 _ _ _ 𝔪 𝔟 l E m n g N k (le_of_max_le_left h𝔪) hf
  obtain ⟨f1, f2, f3, f4, -, f6, -, -, -, -, f11⟩ := hf
  exact fun κc a ω j d₀ c₀ s₀ s B A hroot hs hA hJ hP hcell hall =>
    h2 𝔪 𝔟 (le_of_max_le_right h𝔪) f1 f2 f3 l f4 f6 n Ωs E _ m g k κc a (hc.trans_le r1) f11.1 ω j
      d₀ c₀ s₀ s B A hroot hs hA hJ hP hcell hall

/-- An adapted per-join family that is allowed at every incoming state, on cells of the join
geometry, has the hypotheses `CorrHyp` of the step units at `C_J = 2`. -/
theorem twWarmPath_corrHyp {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Cc : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} {N : ℕ} (h𝔪 : 0 < 𝔪) (h𝔟 : 1 < 𝔟)
    (hY : 0 < m.im) (hYm : m.im ^ 2 ≤ 𝔪) {κc : Type} (a : StageCorr' l (GridSpace (Site l) n Ωs) κc)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] (fun ω => a.Φ j ω i))
    (hV : ∀ j i, Measurable[gridPast (k j)] (fun ω => a.V j ω i))
    (hall : ∀ j ω, j ≤ N → a.AllowedAt' (𝔟 ^ (-bcExp)) j ω
      (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω j))
    (hgeom : ∀ j ω, j ≤ N → CellGeom (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω j) (a.cell j) Cc) :
    CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc (stageCorrE' a) := by
  have hs : ∀ j ω, (stageCorrE' a j ω).IsSymm := stageCorrE'_isSymm a
  refine ⟨⟨hs, stageCorrE'_measurable k a hΦ hV⟩,
    stageCorrE'_normLe a _ 𝔟 2 N h𝔟.le one_le_two (fun j ω _ => ?_)
      (fun j ω _ => stagePreE_realL_isSymm E 𝔪 𝔟 ρ m g _ k hs ω j) hall,
    stageCorrE'_range a _ Cc N hgeom⟩
  have ht : 0 ≤ gridTime g (k j) := by
    have h1 : g.time 0 ≤ g.time ⟨min (k j) n, by omega⟩ := g.strictMono.monotone (Fin.zero_le _)
    rwa [g.time_zero] at h1
  have e : (stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω j).β =
      m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (k j))) := rfl
  have h1 : Real.exp (-gridTime g (k j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : m.im ^ 2 * (1 / 𝔪) ≤ 1 := by
    rw [mul_one_div, div_le_one h𝔪]
    exact hYm
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) h1).trans h2

/-- The cell geometry of §15.1 weakens when `C_c` increases. -/
theorem twWarmPath_geom_mono {κc : Type*} {d : RespData l} {cell : Site l → κc} {Cc Cc' : ℝ}
    (h : Cc ≤ Cc') (hg : CellGeom d cell Cc) : CellGeom d cell Cc' :=
  ⟨fun x z hxz => (hg.1 x z hxz).trans (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)),
    fun x₀ t ht => (hg.2 x₀ t ht).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

/-! ### The first join -/

/-- The bounds of Proposition 16 [tw:warm] at the first join as a tail over the transition frame:
on the start event `twStart'`, at the incoming state a root, `J(s₀−) ≤ 𝔟^{.0033}`,
(13.6) [cl:passive] and `TwGood`, and `TwGood` after the join when its outputs `JoinOK` hold. -/
private theorem twWarmPath_first (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) {Ab B₀ DS aρ CF Cc : ℝ} {t2 : Tier2} {t6 : Tier6}
    (hAb : 1 ≤ Ab) (h5 : Step5 B₀ DS aρ CF Cc) (h2 : t2.OK) (h6 : t6.OK)
    (hCP : 4 * t2.Ca + 1 ≤ t2.CP) (haq : t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab))
    (hCsp : ∀ jmax, 0 ≤ CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF jmax) :
    AsmTail (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
      (fun _ Cs jmax C' ϑ 𝔪 𝔟 l _ E m n Ωs _ _ _ g _ k Fam =>
      ∀ ω ∈ (twUnitFrame κ c C ϑ₁ CspF).start Ab B₀ DS aρ CF t2 t6 ⟨Cs, jmax, C', ϑ⟩ 𝔪 𝔟 l E m n Ωs
          g (k 0) ↑Fam,
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, (∀ j ω, (ℰ j ω).IsSymm) →
      ∀ (Mo : ℕ) (Cm : ℕ → ℝ),
        let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
        let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
        let s₀ := dExp * Real.log 𝔟
        let d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
        let d' := stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)
        ((stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome ∧ RootState d ∧ PassiveDiagLine d t2.Ca) ∧
        d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧
        TwGood d d₀ m s₀ 𝔪 𝔟 t2.Bs t2.CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS ↑Fam Mo Cm ∧
        (JoinOK 𝔟 Ab t6.aEnd t6.bS (twA 𝔪 𝔟 s₀) s₀ d d' (ℰ 0 ω) s₀ →
          TwGood d' d₀ m s₀ 𝔪 𝔟 t2.Bs t2.CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS ↑Fam Mo Cm)) := by
  obtain ⟨Cv, hCv, h⟩ := twWarmJoin_path
  have hbj : 0 < bjExp := by norm_num [bjExp]
  have hB₀ : 0 ≤ B₀ := by linarith [h5.1]
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ?_⟩
  refine ⟨max ((Real.sqrt (CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF jmax) + 1) ^ 2) (Cv * (B₀ + 1)),
    min (ϑ₁ / 2) (bjExp / 2), lt_max_of_lt_left (by positivity),
    lt_min (by linarith) (by linarith), fun C' ϑ hok => ?_⟩
  obtain ⟨-, -, hC', hϑ, hϑ'⟩ := hok
  simp only [max_le_iff, le_min_iff] at hC' hϑ hϑ'
  obtain ⟨m₁, h1⟩ := h κ c C Ab t2.Bs ϑ₁ ϑ B₀ t2.Ca _ t2.CP C' t6.aS t6.aEnd t6.bS hc hC hAb
    h2.2.2.1 hϑ (by linarith) (by linarith) hB₀ h2.1 (hCsp jmax) hCP hC'.1 hC'.2 h6.1.le haq
  obtain ⟨m₂, h2⟩ := twUnitFrame_root κ c C ϑ₁ CspF hc hC Ab
  refine ⟨0, max (max m₁ m₂) (2 ^ Ab), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF ω hω ℰ hℰ Mo Cm
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3⟩ := h𝔪
  obtain ⟨r1, -⟩ := h2 _ _ _ 𝔪 𝔟 l E m n g N k m2 hf
  have h𝔟 : 1 < 𝔟 := by linarith [twWarmPath_large hAb hf.1 hf.2.2.1 zero_le_two m3]
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hf.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨q1, q2⟩ := twWarmJoin_start hf (hc.trans_le r1) h𝔟 hω ℰ hℰ
  have q3 := h1 L₀ 0 𝔪 𝔟 l E m n Ωs g N k m1 hf ↑Fam hF.1 c (((l : ℝ) ^ 2) ^ (-aρ)) jmax ω hω ℰ hℰ
    Mo Cm
  simp only [hks] at q3
  exact ⟨⟨q1, q2.1, q2.2.2.2.2.1.2.2.2.1⟩, q3⟩

/-- The base of the path of Proposition 16 [tw:warm]. Every history of `twStart'` with the increment
test `startPot` lies in `prop_Start`. For every per-join family of corrections that is allowed at
the first join on cells of the join geometry: before the first join the root exists,
`J(s₀−) ≤ 𝔟^{.0033}`, `TwGood` holds with the hypotheses `JumpHyp` of Proposition 9 [co:jump] at
the rate `a_*`, and the stopped bundle holds relative to the state after the join; the join has the
outputs `JoinOK`; and after it the root exists and `TwGood` holds. -/
def twWarmPath_StartBody (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6) : BodyFn :=
  fun _ Cs jmax C' ϑ 𝔪 𝔟 l _ E m n Ωs _ _ _ g N k Fam =>
    let U := twUnitFrame κ c C ϑ₁ CspF
    let t8 : Tier8 := ⟨Cs, jmax, C', ϑ⟩
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let cx := prop_Ctx DS 𝔪 𝔟 l E m g N k (twCaps t2.Bs 𝔪 𝔟 m.im)
    let Good : RespData l → Prop := fun d => TwGood d (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) m
      cx.s₀ 𝔪 𝔟 t2.Bs t2.CP C' (𝔟 ^ (-ϑ)) t6.aS t6.bS ↑Fam Mo t4.Cm
    ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) ↑Fam ∩ startPot 𝔪 g (k 0),
    ω ∈ prop_Start U Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g k ↑Fam cx ∧
    ∀ (κc : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κc),
      let d := stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω 0
      let d' := stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω (k 0)
      CellGeom d (a.cell 0) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) 0 ω d →
      ((stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω 0).isSome ∧ RootState d ∧
        d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧ Good d ∧
        JumpHyp d (ref0 l cx) ((ref0 l cx).β / (ref0 l cx).m) cx.s₀ 𝔪 𝔟 (cx.A cx.s₀) (cx.B cx.s₀) C'
          t6.aS t6.bS (capLen 𝔟 cx.s₀ cx.s₀) ∧
        prop_Prov t2 t4 t6 t8 cx (U.delta t8 𝔟 m.im) ↑Fam Mo d' cx.s₀ d cx.s₀) ∧
      JoinOK 𝔟 Ab t6.aEnd t6.bS cx.A cx.s₀ d d' (stageCorrE' a 0 ω) cx.s₀ ∧
      (stageRootE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω (k 0)).isSome ∧ RootState d' ∧ Good d'

/-- The hypotheses of Proposition 9 [co:jump] at a smaller spatial rate, from the first line of
(14.3) [wa:spatial] at that rate. -/
theorem twWarmPath_jumpHyp {d d₀ : RespData l} {c₀ s 𝔪 𝔟 A B C aE aS bS R : ℝ}
    {Fam : Set (Site l → ℝ)} (hF : distFam (l := l) ⊆ Fam)
    (h : JumpHyp d d₀ c₀ s 𝔪 𝔟 A B C aE bS R) (hS : SpatialFirst d Fam aS bS R C) :
    JumpHyp d d₀ c₀ s 𝔪 𝔟 A B C aS bS R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨hS.1, fun w hw F hF' => hS.2 w hw F (hF hF')⟩, h10⟩

/-- The family of (14.3) [wa:spatial] contains the distances to sites. -/
private theorem twWarmPath_fam (U : UnitFrame) (Ab B₀ CF L₀s : ℝ) :
    AsmTail U Ab B₀ CF L₀s (fun _ _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ _ _ Fam =>
      distFam (l := l) ⊆ (Fam : Set (Site l → ℝ))) :=
  ⟨0, fun _ _ _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨0, 0, by
    intro 𝔪 𝔟 _ l _ E m n Ωs _ P _ g N k _ Fam hF
    exact hF.2.1⟩⟩⟩

set_option maxHeartbeats 1000000 in
-- all tails at the first join are combined and their bodies unfolded in one proof
/-- The base of the path of Proposition 16 [tw:warm] at the transition frame: `twWarmPath_StartBody`
holds for all large `𝔪`, for `C_P` above a constant of the start constant `C_a`, `C_pass ≥ C_a` and
the rate `a_* ≤ a_endκ_w/(1600A_b)` of (15.5) [co:weighted]. -/
theorem twWarmPath_start (κ c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) (hϑ₁ : 0 < ϑ₁) (Ca : ℝ) (hCa : 0 < Ca) :
    ∃ CPs : ℝ, 0 < CPs ∧
    ∀ (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6), 1 ≤ Ab →
      Step5 B₀ DS aρ CF Cc → t2.OK → t4.OK → t6.OK → t2.Ca = Ca → Ca ≤ t2.Cpass → CPs ≤ t2.CP →
      t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab) → 2 ≤ t6.L₁ → 32 < t6.L₂ →
      (∀ jmax, 0 ≤ CspF (B₀ + 1) DS Ab aρ t6.aS t6.bS CF jmax) →
      AsmTail (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ CF t6.L₀s
        (twWarmPath_StartBody κ c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6) := by
  obtain ⟨CP₀, hCP₀, hord⟩ := twStart_ordinary κ c C ϑ₁ CspF hκ hc hC hϑ₁ Ca hCa
  refine ⟨max CP₀ (4 * Ca + 1), lt_max_of_lt_left hCP₀, ?_⟩
  intro Ab B₀ DS aρ CF Cc Mo t2 t4 t6 hAb h5 h2 h4 h6 hCat hpassC hCP hrate hL₁ hL₂ hCsp
  have hOK := twUnitFrame_ok κ c C ϑ₁ CspF hκ hc hC
  have hU := twUnitFrame_meshMono κ c C ϑ₁ CspF
  -- the lines before the first join
  have caps := twWarmPath_caps (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF t6.L₀s h2
  have cap := AsmTail.mono caps fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.1
  have ord := hord Ab B₀ DS aρ CF Cc t2 t6 hAb h5 h2 h6 hCat ((le_max_left _ _).trans hCP)
  have lin : ∀ {Line : Line0},
      StartLineF (twUnitFrame κ c C ϑ₁ CspF) Ab B₀ DS aρ CF t2 t6 Line →
      StartAt (twUnitFrame κ c C ϑ₁ CspF) twCaps Ab B₀ DS aρ CF t2 t6 Line :=
    fun h => StartAt.of_lineF hU cap ord h
  have spE := lin (start_spatial _ _ _ _ _ _ hc hC hc hC hc hOK t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6
    h6)
  have row := lin (start_row _ _ _ _ _ _ hc hC hc hC hc hOK t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6)
  have dis := lin (start_displ _ _ _ _ _ _ hc hC hc hC hc hOK t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6
    t4.n₀ t4.K₀ h4.1 h4.2.1)
  have jh := lin (start_jumpHyp _ _ _ _ _ _ hc hC hc hC hc hOK t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6
    h6)
  obtain ⟨Cp, hCp, hpo⟩ := start_poinc _ _ _ _ _ _ hc hC hc hC hc hOK
  have po := lin (hpo t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6)
  have act := lin (start_active _ _ _ _ _ _ hc hC hc hC hc hOK t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6
    hL₁)
  have pas := lin (start_passive _ _ _ _ _ _ hc hC hc hC hc hOK t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6
    h6 hL₂)
  have mar := twStart_margins κ c C ϑ₁ CspF hκ hc hC hϑ₁ Ab B₀ DS aρ CF Cc t2 t6 hAb h5 h2 h6
  have fst := twWarmPath_first κ c C ϑ₁ CspF hc hC hϑ₁ (Cc := Cc) hAb h5 h2 h6
    (by rw [hCat]; exact (le_max_right _ _).trans hCP) hrate hCsp
  obtain ⟨𝔟₀, hfix⟩ := start_fixed 2 one_le_two
  have jn := twWarmPath_joins (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF aρ h5.2.2.2.2 h6 hCp
  have sc := twWarmPath_scale (κ := κ) (ϑ₁ := ϑ₁) CspF hc hC hAb B₀ CF t6.L₀s 𝔟₀
  have all := AsmTail.and hU (AsmTail.and hU (AsmTail.and hU mar caps) (AsmTail.and hU fst spE))
    (AsmTail.and hU (AsmTail.and hU row dis) (AsmTail.and hU (AsmTail.and hU jh po)
      (AsmTail.and hU (AsmTail.and hU act pas) (AsmTail.and hU jn sc))))
  clear mar caps fst ord spE row dis jh po act pas jn sc cap lin hpo
  refine AsmTail.mono (AsmTail.and hU all (twWarmPath_fam _ _ _ _ _)) ?_
  rintro L₀ Cs jmax C' ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam
    ⟨⟨⟨⟨mar, caps⟩, fst, spE⟩, ⟨row, dis⟩, ⟨jh, po⟩, ⟨act, pas⟩, jn,
      ⟨h𝔪, h𝔟, hY, -, -, -⟩, ⟨n6, n7, n8⟩, hdiv, hb₀, n5⟩, hFam⟩
  unfold twWarmPath_StartBody
  intro U t8 ρ cx Good ω hω
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hs₀ : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟)
  have hks : gridTime g (k 0) = dExp * Real.log 𝔟 := hdiv.2.2.1
  have hA0 : 0 < cx.A cx.s₀ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔟0 _) (caps.1.2.1 (dExp * Real.log 𝔟) le_rfl).1
  refine ⟨⟨hω, (mar ω hω _).1⟩, ?_⟩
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
    jn κc a ω 0 _ _ _ _ _ cx.A hroot le_rfl hA0 (hJH q2) hPo hcell hall
  obtain ⟨r1, r2, r3, r4⟩ := prop_start_root hsym hdiv.1 h𝔪 hY h𝔟 hroot hRS hJ.1
  have hy : ∀ x, (2 : ℝ)⁻¹ ≤ d.y x := fun x => by
    have := (abs_le.1 (rowNode_y hY hG.1.1 x)).1
    norm_num
    linarith
  have hfl := hfix l 𝔟 hb₀ d d' Ab t6.aEnd t6.bS cx.s₀ cx.s₀ (cx.A cx.s₀ ^ 2) cx.vlo cx.vhi cx.A _
    hRS r2 r3 r4 hy (sq_nonneg _) (mar ω hω _).1 hJ
  refine ⟨⟨hroot, hRS, hJ0, hG, twWarmPath_jumpHyp hFam (hJH q2) hG.2.2.1, hG.1, hG.2.2.1,
    fun h => ?_, fun w hw x => (hpd w hw x).trans (hCat ▸ hpassC), hfl, hdis, hrow, hact, hpas,
    fun h => ?_, fun h => ?_⟩, hJ, r1, r2, hG' hJ⟩
  · exact absurd (show 31 * Real.log 𝔪 ≤ dExp * Real.log 𝔟 from h) (by linarith)
  · exact absurd (n7.trans (show _ ≤ dExp * Real.log 𝔟 from h)) (by linarith)
  · exact absurd (n8.trans (show _ ≤ dExp * Real.log 𝔟 from h)) (by linarith)

end Anderson2D.PathWarm
