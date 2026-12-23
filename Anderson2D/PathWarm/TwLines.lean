module

public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TwCaps

/-!
# The lines of §20 at the transition frame

The statements of the scalar, smoothing and row lines of Proposition 16 [tw:warm] at the frame
`twUnitFrame`, with the caps of (20.1) [tw:caps].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The join premise of the lines of §20: `JoinOK` and the two column lines of Proposition 9
[co:jump] (`‖Y'_x − Y_x‖_{4,c} ≤ 𝔟^{−b_j}A` in both masses). -/
def TwJoin (𝔟 Ab aEnd bS : ℝ) (A : ℝ → ℝ) (s₀ : ℝ) (dpre d : RespData l)
    (ℰ : Matrix (Site l) (Site l) ℝ) (s : ℝ) : Prop :=
  JoinOK 𝔟 Ab aEnd bS A s₀ dpre d ℰ s ∧
    ∀ x, wNorm 4 dpre.mass (Stage.colY d x - Stage.colY dpre x) ≤ 𝔟 ^ (-bjExp) * A s ∧
      wNorm 4 d.mass (Stage.colY d x - Stage.colY dpre x) ≤ 𝔟 ^ (-bjExp) * A s

/-- The tail of the scalar, smoothing and row lines at the transition frame `twUnitFrame`: the
order of `UnitTailF`, the caps `A` and `B_♭` of (20.1) [tw:caps], `Δ = 𝔟^{−ϑ}`, the join premise
`TwJoin`; `c₁, C₁` are the constants of the frame, `C` is that of step 8. -/
def TwTail (κ c₁ C₁ ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6)
    (LineN LineJ : ℝ → LineFn) : Prop :=
  ∃ jstar : ℕ, ∀ L₀ : ℝ, t6.L₀s ≤ L₀ → ∀ (Cs : ℝ) (jmax : ℕ), 0 < Cs → jstar ≤ jmax →
  ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, Tier8.OK ⟨Cs, jmax, C, ϑ⟩ jstar C₀ ϑ₀ →
  let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  TwFrame κ c₁ C₁ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let Start : Set (GridSpace (Site l) n Ωs) :=
    (twUnitFrame κ c₁ C₁ ϑ₁ CspF).start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) ↑Fam
  ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs),
  StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc) T ∧
  ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
  CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc ℰ →
  let A : ℝ → ℝ := twA 𝔪 𝔟 s₀
  let B : ℝ → ℝ := twBflat t2.Bs 𝔪 𝔟 s₀
  let cx : Ctx :=
    ⟨𝔪, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start (T ℰ) (TwJoin 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 cx (𝔟 ^ (-ϑ)) (↑Fam) Mo d₀ c₀ m)
    (LineN (𝔟 ^ (-ϑ)) l t2 t4 t6 t8 cx ↑Fam Mo)
    (LineJ (𝔟 ^ (-ϑ)) l t2 t4 t6 t8 cx ↑Fam Mo)

/-- The scalar lines of (14.2) [wa:ordinary] at the transition (field, both form lines,
`‖Q‖ ≤ 𝔟^{−d/10⁴}`), at every node and incoming join state. -/
def TwScLine (κ c C ϑ₁ : ℝ)
    (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  TwTail κ c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun Δ l _ _ _ _ _ cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E (1 / cx.𝔪) cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ)
    (fun Δ l _ _ _ _ _ cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E (1 / cx.𝔪) cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ)

/-- The smoothing line of (14.2) [wa:ordinary] at the transition: `∃ C_P^{(1)}`; for
`C_P ≥ C_P^{(1)}`, `‖𝒫f‖_{L²(c)} ≤ C_P‖f‖_{L¹(c)} + 𝔟^{−d/10⁴}‖f‖_{L²(c)}`. -/
def TwSmLine (κ c C ϑ₁ : ℝ)
    (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∃ CP₁ : ℝ, 0 < CP₁ ∧ ∀ t2 : Tier2, t2.OK → CP₁ ≤ t2.CP →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  TwTail κ c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ cx _ _ _ _ d _ => SmoothLine d cx.𝔟 t2.CP)
    (fun _ _ _ t2 _ _ _ cx _ _ _ _ d _ => SmoothLine d cx.𝔟 t2.CP)

/-- The row lines of (14.2) [wa:ordinary] at the transition (`‖𝒬1‖_∞ ≤ Δ`, `J ≤ B_♭`,
`B_♭/K ≤ 𝔟^{−d/12}`, `‖𝒱‖ ≤ C(1 + Λ)√ε`): for every `C_P`, `∃ B₁`; for `B_* ≥ B₁`, at every node and
incoming join state where the scalar lines hold. -/
def TwRowLine (κ c C ϑ₁ : ℝ)
    (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ CP : ℝ, 0 < CP → ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ t2 : Tier2, t2.OK → t2.CP = CP → B₁ ≤ t2.Bs →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  TwTail κ c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun Δ l _ _ _ _ t8 cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E (1 / cx.𝔪) cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ → RowLines d cx.𝔟 cx.Λ (cx.B s) t8.C Δ)
    (fun Δ l _ _ _ _ t8 cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E (1 / cx.𝔪) cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ → RowLines d cx.𝔟 cx.Λ (cx.B s) t8.C Δ)

/-- The caps (20.1) [tw:caps] at a transition frame: `CapHyp` with the constants of the step units,
and the margins of (20.3) [tw:margin] at `s₀`. -/
theorem twLines_caps (κ c C Ab Bs : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab) (hBs : 0 < Bs) :
    ∃ 𝔪₀ : ℝ, ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₀ ≤ 𝔪 → TwFrame κ c C Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
      let s₀ := dExp * Real.log 𝔟
      CapHyp (twA 𝔪 𝔟 s₀) (twBflat Bs 𝔪 𝔟 s₀) (𝔪 / m.im) 𝔟 s₀ (Real.log 𝔪)
        ((Bs + 2) * 𝔟 ^ (-(dExp / 20))) (Bs + 1) 2 ∧
      𝔟 ^ (0.0033 : ℝ) ≤ 𝔪 ^ (-(0.9 : ℝ)) * twBflat Bs 𝔪 𝔟 s₀ s₀ := by
  obtain ⟨𝔪₁, h1⟩ := tw_capHyp c C Ab Bs hc hC hAb hBs
  obtain ⟨𝔪₂, h2⟩ := tw_margin c C Ab Bs hc hC hAb hBs
  obtain ⟨𝔪₃, h3⟩ := twUnitFrame_base κ c C 0 (fun _ _ _ _ _ _ _ _ => 0) Ab
  obtain ⟨𝔪₄, h4⟩ := twUnitFrame_root κ c C 0 (fun _ _ _ _ _ _ _ _ => 0) hc hC Ab
  refine ⟨max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄), fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hf => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := h𝔪
  obtain ⟨b1, b2, b3, -⟩ := h3 B₀ L₀ Ag 𝔪 𝔟 l E m n g N k m3 hf
  obtain ⟨r1, r2, -⟩ := h4 B₀ L₀ Ag 𝔪 𝔟 l E m n g N k m4 hf
  exact ⟨h1 𝔪 𝔟 m.im m1 b1 b2 b3 r1 r2, (h2 𝔪 𝔟 m.im m2 b1 b2 b3 r1 r2).2.2⟩

end Anderson2D.PathWarm
