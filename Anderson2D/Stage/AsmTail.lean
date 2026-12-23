module

public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Stage.CentralFrame
public import Anderson2D.Stage.RowBarrier
public import Anderson2D.Return.TransferSquares
public import Anderson2D.PathWarm.TwRowNode
public import Anderson2D.PathWarm.TwStart

/-!
# Tails and start lines of the assembly

The quantifier tail shared by the step units of §14 of Proposition 8 [wa:prop], its calculus, and
lines at the state before the first join.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- A statement about one realization, after `L₀, C_s, j_max, C, ϑ`. -/
abbrev BodyFn : Type 1 := ℝ → ℝ → ℕ → ℝ → ℝ → ℝ → ℝ → ∀ (l : ℕ) [NeZero l], ℝ → ℂ → ∀ (n : ℕ)
  (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
  [∀ k, IsProbabilityMeasure (P k)], GridNodes n → ℕ → (ℕ → ℕ) → Finset (Site l → ℝ) → Prop

/-- The quantifiers of `UnitTailF`, `UnitTailMF` and `UnitTailPot` around a statement. -/
def AsmTail (U : UnitFrame) (Ab B₀ CF L₀s : ℝ) (X : BodyFn) : Prop :=
  ∃ jstar : ℕ, ∀ L₀ : ℝ, L₀s ≤ L₀ → ∀ (Cs : ℝ) (jmax : ℕ), 0 < Cs → jstar ≤ jmax →
  ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, Tier8.OK ⟨Cs, jmax, C, ϑ⟩ jstar C₀ ϑ₀ →
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k → ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  X L₀ Cs jmax C ϑ 𝔪 𝔟 l E m n Ωs P g N k Fam

/-- The frame predicate weakens when the mesh exponent `A_g` decreases. -/
def UnitFrame.MeshMono (U : UnitFrame) : Prop :=
  ∀ (Ab B₀ L₀ Ag Ag' 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (g : GridNodes n)
    (N : ℕ) (k : ℕ → ℕ), Ag' ≤ Ag → U.frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    U.frame Ab B₀ L₀ Ag' 𝔪 𝔟 l E m g N k

/-- The central frame weakens when `A_g` decreases, since `l² ≥ 1`. -/
theorem centralFrame_meshMono (aE cg Cg : ℝ) : (centralFrame aE cg Cg).MeshMono := by
  intro Ab B₀ L₀ Ag Ag' 𝔪 𝔟 l _ E m n g N k h hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hf
  have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith)), h11⟩

/-- Two tails with the maximum of the `j_*`, of the `C₀`, of the `A_g`, of the `𝔪₀` and the
minimum of the `ϑ₀`. -/
theorem AsmTail.and {U : UnitFrame} (hU : U.MeshMono) {Ab B₀ CF L₀s : ℝ} {X Y : BodyFn}
    (h1 : AsmTail U Ab B₀ CF L₀s X) (h2 : AsmTail U Ab B₀ CF L₀s Y) :
    AsmTail U Ab B₀ CF L₀s (fun L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam =>
      X L₀ Cs jmax C ϑ 𝔪 𝔟 l E m n Ωs P g N k Fam ∧
      Y L₀ Cs jmax C ϑ 𝔪 𝔟 l E m n Ωs P g N k Fam) := by
  obtain ⟨j1, h1⟩ := h1
  obtain ⟨j2, h2⟩ := h2
  refine ⟨max j1 j2, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C1, ϑ1, a1, b1, h1⟩ := h1 L₀ hL Cs jmax hCs (le_of_max_le_left hj)
  obtain ⟨C2, ϑ2, a2, b2, h2⟩ := h2 L₀ hL Cs jmax hCs (le_of_max_le_right hj)
  refine ⟨max C1 C2, min ϑ1 ϑ2, lt_max_of_lt_left a1, lt_min b1 b2, fun C ϑ hok => ?_⟩
  obtain ⟨-, -, hC, hϑ, hϑ'⟩ := hok
  obtain ⟨A1, m1, h1⟩ := h1 C ϑ
    ⟨hCs, le_of_max_le_left hj, le_of_max_le_left hC, hϑ, hϑ'.trans (min_le_left _ _)⟩
  obtain ⟨A2, m2, h2⟩ := h2 C ϑ
    ⟨hCs, le_of_max_le_right hj, le_of_max_le_right hC, hϑ, hϑ'.trans (min_le_right _ _)⟩
  refine ⟨max A1 A2, max m1 m2, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF => ⟨?_, ?_⟩⟩
  · exact h1 𝔪 𝔟 (le_of_max_le_left h𝔪) l E m n Ωs P g N k
      (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_left _ _) hf) Fam hF
  · exact h2 𝔪 𝔟 (le_of_max_le_right h𝔪) l E m n Ωs P g N k
      (hU _ _ _ _ _ _ _ l _ _ _ _ _ _ (le_max_right _ _) hf) Fam hF

/-- A tail is monotone in its statement. -/
theorem AsmTail.mono {U : UnitFrame} {Ab B₀ CF L₀s : ℝ} {X Y : BodyFn}
    (h : AsmTail U Ab B₀ CF L₀s X)
    (hXY : ∀ (L₀ Cs : ℝ) (jmax : ℕ) (C ϑ 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ)
      (Fam : Finset (Site l → ℝ)), X L₀ Cs jmax C ϑ 𝔪 𝔟 l E m n Ωs P g N k Fam →
        Y L₀ Cs jmax C ϑ 𝔪 𝔟 l E m n Ωs P g N k Fam) : AsmTail U Ab B₀ CF L₀s Y := by
  obtain ⟨j, h⟩ := h
  refine ⟨j, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀, ϑ₀, a, b, h⟩ := h L₀ hL Cs jmax hCs hj
  refine ⟨C₀, ϑ₀, a, b, fun C ϑ hok => ?_⟩
  obtain ⟨Ag, 𝔪₀, h⟩ := h C ϑ hok
  exact ⟨Ag, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF =>
    hXY _ _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ (h 𝔪 𝔟 h𝔪 l E m n Ωs P g N k hf Fam hF)⟩

/-- The type of a line at the state before the first join: `Δ`, the side, the step-8 tier, the
context, the family, the state and the time `s₀`. -/
abbrev Line0 : Type := ℝ → ∀ (l : ℕ) [NeZero l], Tier8 → Ctx → Set (Site l → ℝ) → RespData l →
  ℝ → Prop

/-- The allowances `A, B` as a function of `B_*, 𝔪, 𝔟, Y`. -/
abbrev CapsFn : Type := ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) × (ℝ → ℝ)

/-- The allowances (14.1) [wa:caps]. -/
def centralCaps : CapsFn := fun Bs 𝔪 𝔟 Y =>
  (capA (𝔪 / Y) 𝔟 (dExp * Real.log 𝔟), capB Bs (𝔪 / Y) 𝔟 (dExp * Real.log 𝔟))

/-- The reference state of (14.2) [wa:ordinary]. -/
def ref0 (l : ℕ) [NeZero l] (c : Ctx) : RespData l :=
  clData (l := l) c.E (1 / c.𝔪) c.Y (0, 0) (fun _ => c.mf)

/-- (14.2) [wa:ordinary] as a line at the state before the first join. -/
def ordLine (CP : ℝ) : Line0 := fun Δ l _ t8 c _ d s =>
  Ordinary d (ref0 l c) ((ref0 l c).β / (ref0 l c).m) s c.mf c.𝔟 c.Λ (c.A s) (c.B s) CP t8.C Δ

/-- A line at the state before the first join, on the start event intersected with `startPot`, for
the allowances `caps`. -/
def StartAt (U : UnitFrame) (caps : CapsFn) (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2)
    (t6 : Tier6) (Line : Line0) : Prop :=
  AsmTail U Ab B₀ CF t6.L₀s (fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ _ _ g N k Fam =>
      let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
      let A := (caps t2.Bs 𝔪 𝔟 m.im).1
      let B := (caps t2.Bs 𝔪 𝔟 m.im).2
      let c : Ctx := ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪),
        firstStart g k N (31 * Real.log 𝔪), A, B, E, m⟩
      ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) ↑Fam ∩ startPot 𝔪 g (k 0),
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
        Line (U.delta t8 𝔟 m.im) l t8 c ↑Fam
          (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0) (gridTime g (k 0)))

/-- A line at the state before the first join for all allowances with `CapHyp`, at the histories
of the start event and `startPot` where (14.2) [wa:ordinary] holds. -/
def StartLineF (U : UnitFrame) (Ab B₀ DS aρ CF : ℝ) (t2 : Tier2) (t6 : Tier6) (Line : Line0) :
    Prop :=
  AsmTail U Ab B₀ CF t6.L₀s (fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ _ _ g N k Fam =>
      let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
      let s₀ := dExp * Real.log 𝔟
      ∀ A B : ℝ → ℝ, CapHyp A B (𝔪 / m.im) 𝔟 s₀ (Real.log 𝔪)
        ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
      let c : Ctx := ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Real.log 𝔪),
        firstStart g k N (31 * Real.log 𝔪), A, B, E, m⟩
      ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) ↑Fam ∩ startPot 𝔪 g (k 0),
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
        let d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0
        ordLine t2.CP (U.delta t8 𝔟 m.im) l t8 c ↑Fam d (gridTime g (k 0)) →
          Line (U.delta t8 𝔟 m.im) l t8 c ↑Fam d (gridTime g (k 0)))

/-- A line for all allowances with `CapHyp`, at allowances that have `CapHyp` and give
(14.2) [wa:ordinary]. -/
theorem StartAt.of_lineF {U : UnitFrame} (hU : U.MeshMono) {caps : CapsFn} {Ab B₀ DS aρ CF : ℝ}
    {t2 : Tier2} {t6 : Tier6} {Line : Line0}
    (hcap : AsmTail U Ab B₀ CF t6.L₀s (fun _ _ _ _ _ 𝔪 𝔟 _ _ _ m _ _ _ _ _ _ _ _ _ =>
      CapHyp (caps t2.Bs 𝔪 𝔟 m.im).1 (caps t2.Bs 𝔪 𝔟 m.im).2 (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟)
        (Real.log 𝔪) ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2))
    (hord : StartAt U caps Ab B₀ DS aρ CF t2 t6 (ordLine t2.CP))
    (h : StartLineF U Ab B₀ DS aρ CF t2 t6 Line) :
    StartAt U caps Ab B₀ DS aρ CF t2 t6 Line := by
  refine AsmTail.mono (AsmTail.and hU (AsmTail.and hU hcap hord) h) ?_
  intro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam hall _ _ _ _ ω hω ℰ
  exact hall.2 _ _ hall.1.1 ω hω ℰ (hall.1.2 ω hω ℰ)

end Anderson2D.Stage
