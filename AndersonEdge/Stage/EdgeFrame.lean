module

public import AndersonEdge.Stage.UnitFrame
public import AndersonEdge.Stage.StartTransfer
public import AndersonEdge.Warm.EdgeDefs
public import Anderson2D.PathWarm.TwStartLines
public import Anderson2D.PathWarm.TwLines

/-!
# The frame of the warm stage at the edge and the lines of its ordinary bounds (§17.3–§18.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-- The frame of one realization of the warm stage (§18.3): `A_b ≥ 1`, the hypotheses `EdgeClean` of
the clean evolution with constants `c, C`, the mesh condition and the division of
`[s₀, 60 log u]` into stages. -/
def EdgeFrame (c C Ab B₀ L₀ Ag u γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) {n : ℕ}
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ) : Prop :=
  1 ≤ Ab ∧ EdgeClean Ab B₀ c C u γ 𝔟 l E m ∧ g.MeshCond ((l : ℝ) ^ 2) Ag ∧
    IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k

/-- The frame of the warm stage at the edge as a `UnitFrame`: `EdgeFrame`, the start event
`edgeStart` with the start constant `t₂.C_a`, the rate `ϑ₁` and the spatial constant
`C_sp = CspF(A_b, B₀, D_*, a_ρ, a_*, b, C_F, j_max)`, and the error `Δ = 𝔟^{−ϑ}`. -/
def edgeUnitFrame (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : UnitFrame where
  frame := fun Ab B₀ L₀ Ag u γ 𝔟 l _ E m _ g N k => EdgeFrame c C Ab B₀ L₀ Ag u γ 𝔟 l E m g N k
  start := fun Ab B₀ DS aρ CF t2 t6 t8 u γ 𝔟 l _ E m _ _ _ g k₀ Fam =>
    edgeStart E u γ 𝔟 c (((l : ℝ) ^ 2) ^ (-aρ)) t2.Ca ϑ₁ t6.aS t6.bS
      (CspF Ab B₀ DS aρ t6.aS t6.bS CF t8.jmax) t8.jmax m g k₀ Fam
  delta := fun t8 𝔟 _ => 𝔟 ^ (-t8.ϑ)

/-- The tail of the scalar, smoothing and row lines of the warm stage: the order of `UnitTailF`, the
caps `A(s) = u^{.23}e^{−(s−s₀)/100} + 𝔟^a` and `B_♭ = B_* + 𝔟^{−b_j}A⁴`, the error `Δ = 𝔟^{−ϑ}`, and
as premise at the joins `JoinOK` with the bound `𝔟^{−b_j}A` of the change of every column. -/
def EdgeTail (c₁ C₁ ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6)
    (LineN LineJ : ℝ → LineFn) : Prop :=
  ∃ jstar : ℕ, ∀ L₀ : ℝ, t6.L₀s ≤ L₀ → ∀ (Cs : ℝ) (jmax : ℕ), 0 < Cs → jstar ≤ jmax →
  ∃ C₀ ϑ₀ : ℝ, 0 < C₀ ∧ 0 < ϑ₀ ∧ ∀ C ϑ : ℝ, Tier8.OK ⟨Cs, jmax, C, ϑ⟩ jstar C₀ ϑ₀ →
  let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
  ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  EdgeFrame c₁ C₁ Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let Start : Set (GridSpace (Site l) n Ωs) :=
    (edgeUnitFrame c₁ C₁ ϑ₁ CspF).start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) ↑Fam
  ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs),
  StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
  ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
  CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
  let A : ℝ → ℝ := twA 𝔪 𝔟 s₀
  let B : ℝ → ℝ := twBflat t2.Bs 𝔪 𝔟 s₀
  let cx : Ctx :=
    ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
  let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
  let c₀ := d₀.β / d₀.m
  StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start (T ℰ) (TwJoin 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 cx (𝔟 ^ (-ϑ)) (↑Fam) Mo d₀ c₀ m)
    (LineN (𝔟 ^ (-ϑ)) l t2 t4 t6 t8 cx ↑Fam Mo)
    (LineJ (𝔟 ^ (-ϑ)) l t2 t4 t6 t8 cx ↑Fam Mo)

/-- The scalar lines of the ordinary bounds on `[s₀, 60 log u]` (§17.3 [sub:warm-3]): the field,
both form bounds against `𝓛̄_s`, and `‖Q‖ ≤ 𝔟^{−dExp/10000}`, at every node and incoming join
state. -/
def EdgeScLine (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  EdgeTail c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun Δ l _ _ _ _ _ cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E cx.𝔪 cx.γ cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ)
    (fun Δ l _ _ _ _ _ cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E cx.𝔪 cx.γ cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ)

/-- The smoothing (17.8) [eq:W8] on `[s₀, 60 log u]`: for every side exponent `B₀ > 40` there is
`C_P^{(1)}` such that for `C_P ≥ C_P^{(1)}`, at every node and incoming join state,
`‖𝒫f‖_{L²(c)} ≤ C_P‖f‖_{L¹(c)} + 𝔟^{−dExp/10000}‖f‖_{L²(c)}`. -/
def EdgeSmLine (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ B₀ : ℝ, 40 < B₀ → ∃ CP₁ : ℝ, 0 < CP₁ ∧ ∀ t2 : Tier2, t2.OK → CP₁ ≤ t2.CP →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  EdgeTail c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun _ _ _ t2 _ _ _ cx _ _ _ _ d _ => SmoothLine d cx.𝔟 t2.CP)
    (fun _ _ _ t2 _ _ _ cx _ _ _ _ d _ => SmoothLine d cx.𝔟 t2.CP)

/-- The row lines of the ordinary bounds on `[s₀, 60 log u]` (§17.4 [sub:warm-4]): `‖𝒬1‖_∞ ≤ Δ`,
`J ≤ B_♭`, `B_♭/K ≤ 𝔟^{−dExp/12}` and `‖𝒱‖ ≤ C(1 + Λ)(J/K)^{1/2}`; for every `C_P` there is `B₁`
such that for `B_* ≥ B₁` they hold at every node and incoming join state with the scalar lines. -/
def EdgeRowLine (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ CP : ℝ, 0 < CP → ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ t2 : Tier2, t2.OK → t2.CP = CP → B₁ ≤ t2.Bs →
  ∀ Ab : ℝ, 1 ≤ Ab → ∀ t4 : Tier4, t4.OK →
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
  EdgeTail c C ϑ₁ CspF Ab B₀ DS aρ CF Cc Mo t2 t4 t6
    (fun Δ l _ _ _ _ t8 cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E cx.𝔪 cx.γ cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ → RowLines d cx.𝔟 cx.Λ (cx.B s) t8.C Δ)
    (fun Δ l _ _ _ _ t8 cx _ _ _ _ d s =>
      let d₀ := clData (l := l) cx.E cx.𝔪 cx.γ cx.Y (0, 0) (fun _ => cx.mf)
      ScalarLines d d₀ (d₀.β / d₀.m) s cx.mf cx.𝔟 Δ → RowLines d cx.𝔟 cx.Λ (cx.B s) t8.C Δ)

/-- The deterministic conditions R1, R2, R3, R5 of the frame: the base relations, the root bounds
and the free multipliers (17.4) [eq:W4] with the constants `c, C`, and `0 ≤ Δ ≤ ε` for large `u`. -/
theorem edgeUnitFrame_base (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (hc : 0 < c)
    (hC : 0 < C) : (edgeUnitFrame c C ϑ₁ CspF).BaseOK ∧ (edgeUnitFrame c C ϑ₁ CspF).RootOK c C ∧
      (edgeUnitFrame c C ϑ₁ CspF).SymbolOK c C ∧ (edgeUnitFrame c C ϑ₁ CspF).DeltaOK := by
  refine ⟨fun Ab => ⟨0, fun B₀ L₀ Ag u γ 𝔟 l _ E m n g N k _ hU => ⟨hU.2.1.base, hU.2.2⟩⟩,
    fun Ab => ⟨1, fun B₀ L₀ Ag u γ 𝔟 l _ E m n g N k hu hU => ?_⟩,
    fun Ab => ⟨0, fun B₀ L₀ Ag u γ 𝔟 l _ E m n g N k _ hU => hU.2.1.free.symbol⟩, ?_⟩
  · have hF := hU.2.1.free
    exact ⟨hF.im_ge, hF.im_le.trans
      (le_mul_of_one_le_right hC.le (by linarith [Real.log_nonneg hu])), hF.re_le⟩
  · intro t8 hϑ _ ε hε Ab
    by_cases hAb : 1 ≤ Ab
    · have hAb0 : 0 < Ab := one_pos.trans_le hAb
      obtain ⟨u₁, h1⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop
        (div_pos hϑ hAb0)).eventually (eventually_le_nhds hε))
      refine ⟨max 1 u₁, fun B₀ L₀ Ag u γ 𝔟 l _ E m n g N k hu hU => ?_⟩
      have hu0 : 0 < u := one_pos.trans_le ((le_max_left _ _).trans hu)
      obtain ⟨-, -, h𝔟, -, hub, -⟩ := hU.2.1.base
      refine ⟨Real.rpow_nonneg h𝔟.le _, le_trans ?_ (h1 u ((le_max_right _ _).trans hu))⟩
      have h2 : (𝔟 ^ Ab) ^ (-(t8.ϑ / Ab)) = 𝔟 ^ (-t8.ϑ) := by
        rw [← Real.rpow_mul h𝔟.le, mul_neg, mul_div_cancel₀ _ hAb0.ne']
      exact h2.symm.le.trans
        (Real.rpow_le_rpow_of_nonpos hu0 hub (neg_nonpos.2 (div_pos hϑ hAb0).le))
    · exact ⟨0, fun B₀ L₀ Ag u γ 𝔟 l _ E m n g N k _ hU => absurd hU.1 hAb⟩

/-- The conditions R4 and R6 of the frame on the start event: it lies in the start tests and the
clean tests (§17.4) on the grid of the first `k₀` steps, and at the state before the first join
every passive diagonal is at most the start constant `t₂.C_a` (§18.1 [sub:closure-1]). -/
theorem edgeUnitFrame_start (c C ϑ₁ : ℝ) (CspF : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) :
    (edgeUnitFrame c C ϑ₁ CspF).StartOK c ∧ (edgeUnitFrame c C ϑ₁ CspF).PassOK := by
  refine ⟨fun Ab B₀ DS aρ CF t2 t6 t8 u γ 𝔟 l _ E m n Ωs _ g k₀ Fam ω hω => hω.1,
    fun Ab => ⟨0, fun B₀ DS aρ CF t2 t6 t8 L₀ Ag u γ 𝔟 l _ E m n Ωs _ g N k Fam _ _ hU ω hω
      ℰ => ?_⟩⟩
  have hdiv := hU.2.2.2
  have hk : k 0 ≤ n := (hdiv.1.monotone (Nat.zero_le N)).trans hdiv.2.1
  rw [(edgeStart_pre E u γ 𝔟 _ m g ℰ k ω).1]
  exact ((edgeStart_node hk hω).1 (k 0) le_rfl).2.2.2.1

/-- The frame weakens when the mesh exponent `A_g` decreases. -/
theorem edgeFrame_mesh {c C Ab B₀ L₀ Ag Ag' u γ 𝔟 : ℝ} {l : ℕ} [NeZero l] {E : ℝ} {m : ℂ} {n : ℕ}
    {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ} (h : Ag' ≤ Ag)
    (hf : EdgeFrame c C Ab B₀ L₀ Ag u γ 𝔟 l E m g N k) :
    EdgeFrame c C Ab B₀ L₀ Ag' u γ 𝔟 l E m g N k := by
  have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  exact ⟨hf.1, hf.2.1,
    hf.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg h)), hf.2.2.2⟩

end AndersonEdge
