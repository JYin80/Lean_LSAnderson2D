module

public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.StepBundle

/-!
# The clean evolution at the edge: parameters, free data, node conditions and events

The size `u`, the variance `γ` and the energy `E = 4 − d` are separate parameters. In the units of
§17.2 the mass scale is `K = u/Y`, the width is `β = Y²γe^{−s}`, `Y = Im m`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### Parameters and free data -/

/-- The variance `γ = 1/(M(1 − e^{−T}))` of §17.1. -/
def edgeVar (M T : ℝ) : ℝ := 1 / (M * (1 - Real.exp (-T)))

/-- The parameters of §17.1: `u = Md + (log M)/(4π)`, `0 ≤ d ≤ d₀`, `T ≥ 1`, and the mesh
`h = (u/M)^{1/2}` with `h^{−1} ≤ 2u^{2B}`, that is `M ≤ 4u^{4B+1}`. -/
def EdgeParams (B d₀ u M T d : ℝ) : Prop :=
  0 < M ∧ 0 ≤ d ∧ d ≤ d₀ ∧ 1 ≤ T ∧ u = M * d + Real.log M / (4 * π) ∧ M ≤ 4 * u ^ (4 * B + 1)

/-- The data of §17.2: `K = u/Y`, `β = Y²γe^{−s}`, `G = Y⁻¹(H − E − γe^{−s}[ν])⁻¹` and the field
`ν/Y`, for a root `ν` at the remaining variance `γe^{−s}`. -/
def clData (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) : RespData l :=
  ⟨u / Y, Y ^ 2 * remVar γ p.2,
    ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹, fun x => ν x / (Y : ℂ)⟩

/-- The spectral parameter `z₀ = E + γm₀` of §17.2. -/
def freeZ (γ E : ℝ) (m : ℂ) : ℂ := (E : ℂ) + (γ : ℂ) * m

/-- The scale `h₀ = Y³γ/u` of the free form; the constant `c₀°` of §17.2 is `h₀/Y`. -/
def symScale (u γ : ℝ) (m : ℂ) : ℝ := m.im ^ 3 * γ / u

/-- The bounds of the free multipliers at one frequency `ξ`, (17.4) [eq:W4]: with
`a₀ = 1 − Re P̂₀`, `c_f ≤ 1 − Re Q̂₀`, `c_f ≤ 1 + P̂₀`,
`c_f min(1/Y, |ξ|²/h₀) ≤ a₀ ≤ C_f|ξ|²/h₀`, and `a₀ ≥ c_f` for `|ξ| ≥ u^{−3/4}`. -/
def SymbolBounds (L : ℕ) [NeZero L] (u γ E : ℝ) (m : ℂ) (cf Cf : ℝ) (ξ : Site L) : Prop :=
  let z := freeZ γ E m
  let h₀ := symScale u γ m
  let a₀ := 1 - (freePhat L γ z ξ).re
  cf ≤ 1 - (freeQhat L γ z ξ).re ∧ cf ≤ 1 + (freePhat L γ z ξ).re ∧
    cf * min (1 / m.im) (freqNorm L ξ ^ 2 / h₀) ≤ a₀ ∧ a₀ ≤ Cf * freqNorm L ξ ^ 2 / h₀ ∧
    (u ^ (-(3 / 4 : ℝ)) ≤ freqNorm L ξ → cf ≤ a₀)

/-- `SymbolBounds` at every frequency, and the second moment `≤ C_f/h₀` of a step of `P₀`,
(17.4) [eq:W4]. -/
def FrameSymbol (L : ℕ) [NeZero L] (u γ E : ℝ) (m : ℂ) (cf Cf : ℝ) : Prop :=
  (∀ ξ : Site L, SymbolBounds L u γ E m cf Cf ξ) ∧
    freeStepVar L γ (freeZ γ E m) ≤ Cf / symScale u γ m

/-- The relations between the size `u`, the variance `γ`, the scale `𝔟`, the even side `l` and the
free root: `γu ≤ 1`, `𝔟 ≤ 2u`, `u ≤ 𝔟^{A_b}`, `u^{63} ≤ γl²`, `l ≤ u^{B₀+1}` (§17.1). -/
def BasePt (Ab B₀ u γ 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) : Prop :=
  0 < γ ∧ γ * u ≤ 1 ∧ 0 < 𝔟 ∧ 𝔟 ≤ 2 * u ∧ u ≤ 𝔟 ^ Ab ∧ Even l ∧ u ^ 63 ≤ γ * (l : ℝ) ^ 2 ∧
    (l : ℝ) ≤ u ^ (B₀ + 1) ∧ FreeRoot l E γ m

/-- The root bounds `c₀ ≤ Y ≤ C₀(2 + log u)`, `|Re m| ≤ C₀(2 + log u)` of §17.2. -/
def RootPt (c₀ C₀ u : ℝ) (m : ℂ) : Prop :=
  c₀ ≤ m.im ∧ m.im ≤ C₀ * (2 + Real.log u) ∧ |m.re| ≤ C₀ * (2 + Real.log u)

/-- The initial fourth moment `J(0) = γuY^{−3}∑_x|F_{0x}|⁴` of §17.2. -/
def freeJ0 (L : ℕ) [NeZero L] (u γ E : ℝ) (m : ℂ) : ℝ :=
  (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).J 0

/-- The free data of §17.2 at one point, with constants `c, C`: `c ≤ Y ≤ C`,
`|Re m₀| ≤ C(2 + log u)`, the multipliers (17.4) [eq:W4], `J(0) ≤ C(1 + log u)⁵`,
`|γF_n′(z₀)| ≤ C/u` in the form `|Q̂₀(0)| ≤ C/u`, and all free passive diagonals. -/
structure EdgeFree (L : ℕ) [NeZero L] (u γ E : ℝ) (m : ℂ) (c C : ℝ) : Prop where
  /-- The lower bound of `Y = Im m₀`. -/
  im_ge : c ≤ m.im
  /-- The upper bound of `Y = Im m₀`. -/
  im_le : m.im ≤ C
  /-- The bound of `Re m₀`. -/
  re_le : |m.re| ≤ C * (2 + Real.log u)
  /-- The free multipliers and the second moment. -/
  symbol : FrameSymbol L u γ E m c C
  /-- The initial fourth moment. -/
  fourth : freeJ0 L u γ E m ≤ C * (1 + Real.log u) ^ 5
  /-- The derivative of the free average at `z₀`, times `γ`. -/
  deriv_le : ‖freeQhat L γ (freeZ γ E m) 0‖ ≤ C / u
  /-- The free diagonal at every width `ω ≥ 1`. -/
  passive : ∀ w : ℝ, 1 ≤ w →
    (freeGreenAvg L ⟨(freeZ γ E m).re, w * (γ * m.im)⟩).im ≤ C * m.im

/-- The hypotheses of the clean evolution of §17.3 at one point: the relations `BasePt`, the energy
`4 − γu ≤ E ≤ 4`, and the free data `EdgeFree` with constants `c, C`. -/
structure EdgeClean (Ab B₀ c C u γ 𝔟 : ℝ) (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ) : Prop where
  /-- The relations between the parameters, and the free root. -/
  base : BasePt Ab B₀ u γ 𝔟 L E m
  /-- The lower bound of the energy. -/
  energy_ge : 4 - γ * u ≤ E
  /-- The energy is at most the band edge. -/
  energy_le : E ≤ 4
  /-- The free data of §17.2. -/
  free : EdgeFree L u γ E m c C

/-- The real potential `Z` is small against the form of `4 − A` at the scale `κ`:
`|∑_x Z_x|f_x|²| ≤ ¼⟨f, (4 − A)f⟩ + κ‖f‖²` for every `f` (§18.2, the summation by parts). -/
def PotForm (κ : ℝ) (Z : Site l → ℝ) : Prop :=
  ∀ f : Site l → ℂ, |∑ x, Z x * ‖f x‖ ^ 2| ≤
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ f)).re / 4 +
      κ * ∑ x, ‖f x‖ ^ 2

section Pins

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-! ### Node conditions -/

/-- The conditions of §17.3 at a state `p` with root `ν₀`: `ν₀` is a positive root,
`‖ν/Y − m/Y‖_∞ ≤ 1/8`, `‖Q − Q̄_s‖ ≤ min(1, c_g)/8`, and `(7/8)𝓛̄_s ≼ 𝓛 ≼ (9/8)𝓛̄_s`. -/
def comparisonNode_margin (E u γ cg : ℝ) (m : ℂ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) :
    Prop :=
  let d := clData E u γ m.im p ν₀
  let d0 := clData E u γ m.im (0, 0) (fun _ => m)
  let c₀ := d0.β / d0.m
  IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ ∧
    supNorm (fun x => d.ν x - m / (m.im : ℂ)) ≤ 1 / 8 ∧
    OpNormLe (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) p.2) (min 1 cg / 8) ∧
    LoewnerLe ((7 / 8 : ℝ) • refL d0.Lap c₀ p.2) d.Lap ∧
    LoewnerLe d.Lap ((9 / 8 : ℝ) • refL d0.Lap c₀ p.2)

/-- A quantity `X` of the data along the continuation step from `ν₀`, as a function of the
state. -/
def comparisonNode_fn (E u γ Y ρ : ℝ) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (ν₀ : Site l → ℂ) (q : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  X (clData E u γ Y q ((contStep E γ ρ q ν₀).getD 0))

/-- The data at node `k` of a run. -/
def edgeDk (E u γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    RespData l :=
  clData E u γ m.im (gridX g γ k ω, gridTime g k) ((rootPath E γ ρ m g ω k).getD 0)

/-- A good node: the positive solution continues to `j` and the node conditions hold. -/
def comparisonStep_good (E u γ cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Prop :=
  (rootPath E γ ρ m g ω j).isSome = true ∧
    comparisonNode_margin E u γ cg m (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0)

/-- The stopped first-order coefficient of `X` at node `j`: `∂_{Z_y}X` on a good node, `0`
otherwise. -/
def comparisonStep_linProc (E u γ cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if comparisonStep_good E u γ cg ρ m g ω j then
    comparisonStep_lin (comparisonNode_fn E u γ m.im ρ X
      ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y
  else 0

/-- The stopped second-order coefficient of the entry `(a, b)` of `X` at node `j`, on a good node,
`0` otherwise. -/
def comparisonStep_quadProc (E u γ cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (j : ℕ) (a b : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if comparisonStep_good E u γ cg ρ m g ω j then
    comparisonStep_quad (comparisonNode_fn E u γ m.im ρ X
      ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) a b
  else 0

/-- The stop of §17.3 is not reached at node `k`: the node is good and
`J₀ ≤ 𝔟^{.0032}e^{7s}`. -/
def EdgeNode (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) : Prop :=
  comparisonStep_good E u γ cg ρ m g ω k ∧
    (edgeDk E u γ ρ m g ω k).J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k)

/-- The first node `k ≤ n` at which `EdgeNode` fails, and `n + 1` if there is none (§17.3). -/
def edgeStop (E u γ 𝔟 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) :
    ℕ := by
  classical
  exact ((Finset.range (n + 2)).filter fun k =>
    ∀ i : ℕ, i < k → EdgeNode E u γ 𝔟 cg ρ m g ω i).sup id

/-! ### Start tests and the clean event -/

/-- The primitive tests on `[s₀/2, s₀]`, `s₀ = dExp log 𝔟` (§17.4): the primitives of
`U_r^{−1/2}𝓛⁻¹U_r^{−1/2}` at the integers `r` and at `s₀`, and of `diag(𝒬^j1)`, `1 ≤ j < j_max`, are
at most `𝔟^{−dExp/100}`. -/
def startTests (E u γ 𝔟 ρ : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω |
    let Y := m.im
    let s₀ := dExp * Real.log 𝔟
    let tol := 𝔟 ^ (-(dExp / 100))
    let d0 := clData E u γ Y (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ν : ℕ → Site l → ℂ := fun k => (rootPath E γ ρ m g ω k).getD 0
    let dk : ℕ → RespData l := fun k => clData E u γ Y (gridX g γ k ω, gridTime g k) (ν k)
    let good : ℕ → Prop := fun i =>
      (rootPath E γ ρ m g ω i).isSome ∧ opNorm (analyticQ (dk i).G (dk i).β) < 1
    let dZ : ℕ → (Site l → ℝ) → RespData l := fun i Z =>
      clData E u γ Y (Z, gridTime g i) (localRoot E γ ρ (gridTime g i) (ν i) Z)
    let Uh : ℝ → Matrix (Site l) (Site l) ℂ := fun r =>
      (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (refU d0.Lap c₀ r)).map Complex.ofReal
    (∀ r : ℝ, (r = s₀ ∨ (∃ q : ℤ, r = q) ∧ s₀ / 2 ≤ r ∧ r ≤ s₀) →
      ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ → r - 1 ≤ gridTime g k₁ →
        gridTime g k₂ ≤ r →
        opNorm (regPrimitive g γ good
          (fun i Z => Uh r * (offConstInv (dZ i Z).Lap).map Complex.ofReal * Uh r) ω k₁ k₂) ≤
          tol) ∧
    ∀ j : ℕ, 1 ≤ j → j < jmax → ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ →
      opNorm (regPrimitive g γ good
        (fun i Z => diagonal ((dZ i Z).Qd ^ j *ᵥ fun _ => 1)) ω k₁ k₂) ≤ tol}

/-- The draw bounds at every node, and the second-order sums of `Q`, `𝒫^♮` and `diag(𝒬^j1)` on
windows after `s₀/2`, at most `l^{−8}` (§17.4). -/
def cleanTests (E u γ 𝔟 cg ρ : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω |
    let s₀ := dExp * Real.log 𝔟
    let w : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ)
    (∀ i, i < n → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
    ∀ X ∈ cleanObs (l := l) jmax, ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ →
      ∀ a a' : Site l,
        ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          (w i ⬝ᵥ (comparisonStep_quadProc E u γ cg ρ m g X i a a' ω *ᵥ w i) -
            (comparisonStep_quadProc E u γ cg ρ m g X i a a' ω).trace)‖ ≤
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ))}

/-- The clauses of the clean stage at node `k`: the root exists, the comparison bounds of §17.3 with
the constant `C_a`, `‖𝒬^j1‖_∞ ≤ u^{−.3}` for every `j ≥ 1`, all passive diagonals at most `C_a`
(§18.1), and the potential is small against `4 − A` at the scale `γu` (§18.2). -/
def EdgeCleanAt (E u γ 𝔟 ρ Ca : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) : Prop :=
  (rootPath E γ ρ m g ω k).isSome ∧
    TsFlowAt (edgeDk E u γ ρ m g ω k) (clData E u γ m.im (0, 0) (fun _ => m)) m (gridTime g k)
      u 𝔟 Ca (bSum g (edgeDk E u γ ρ m g ω) k) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ x,
      ‖((edgeDk E u γ ρ m g ω k).Qd ^ j *ᵥ fun _ => 1) x‖ ≤ u ^ (-(0.3 : ℝ))) ∧
    PassiveDiagLine (edgeDk E u γ ρ m g ω k) Ca ∧
    PotForm (γ * u) (gridX g γ k ω)

/-- The clean event of §§17.3–18.2 on a grid ending at `s₀ = dExp log 𝔟`: the start and clean tests,
`EdgeCleanAt` at every node, the smoothing (17.8) [eq:W8] and the primitive tests on `[s₀/2, s₀]`,
and at `s₀` the widths of (17.6) [eq:W6] and the spatial bounds of §18.2 at the length
`𝔟^{dExp}`. -/
def EdgeGood (E u γ 𝔟 cg ρ Ca ϑ aS bS Csp : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n)
    (Fam : Set (Site l → ℝ)) : Set (GridSpace (Site l) n Ωs) :=
  startTests E u γ 𝔟 ρ jmax m g ∩ cleanTests E u γ 𝔟 cg ρ jmax m g ∩
    {ω |
      let s₀ := dExp * Real.log 𝔟
      let dk : ℕ → RespData l := edgeDk E u γ ρ m g ω
      (∀ k : ℕ, k ≤ n → EdgeCleanAt E u γ 𝔟 ρ Ca m g ω k) ∧
      (∀ k : ℕ, k ≤ n → s₀ / 2 ≤ gridTime g k →
        SmoothSplit (dk k) Ca (𝔟 ^ (-(dExp / 4000)))) ∧
      (∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ →
        LatePrimTests E γ ρ (𝔟 ^ (-(dExp / 100))) m g ω k₁ k₂) ∧
      TsWidth (dk n) u 𝔟 Ca ϑ ∧ SpatialFirst (dk n) Fam aS bS (𝔟 ^ dExp) Csp}

end Pins

open Filter Topology

/-! ### The free root and the free multipliers on a fixed torus -/

/-- `Im (d − z)⁻¹ = Im z · |(d − z)⁻¹|²` for real `d`. -/
private lemma defs_gap_inv_im (d : ℝ) (z : ℂ) :
    (((d : ℂ) - z)⁻¹).im = z.im * Complex.normSq (((d : ℂ) - z)⁻¹) := by
  rw [Complex.normSq_inv, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg,
    div_eq_mul_inv]

/-- At a root of the free equation `γ⟨|(e − z)⁻¹|²⟩_L = 1`, `z = E + γm`. -/
private lemma defs_gap_normalization {L : ℕ} [NeZero L] {E γ : ℝ} (hγ : 0 < γ) {m : ℂ}
    (h : FreeRoot L E γ m) :
    γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      Complex.normSq (((dispersion L k : ℂ) - ((E : ℂ) + γ * m))⁻¹)) = 1 := by
  obtain ⟨hη, hm⟩ := h
  have hzim : ((E : ℂ) + γ * m).im = γ * m.im := by simp
  have hmpos : 0 < m.im := pos_of_mul_pos_right (hzim ▸ hη) hγ.le
  have hsum : freeGreenAvg L ((E : ℂ) + γ * m) = ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∑ k : Site L, ((dispersion L k : ℂ) - ((E : ℂ) + γ * m))⁻¹ := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc]; rfl
  have h2 := congrArg Complex.im (hm.trans hsum)
  rw [Complex.im_ofReal_mul, Complex.im_sum,
    Finset.sum_congr rfl fun k _ => defs_gap_inv_im (dispersion L k) ((E : ℂ) + γ * m),
    ← Finset.mul_sum, mul_left_comm, hzim] at h2
  refine mul_left_cancel₀ hmpos.ne' ?_
  linear_combination (-1 : ℝ) * h2

/-- `Re P̂₀(ξ) = γ⟨Re (r \bar{r(· + ξ)})⟩_L` with `r = (e − z)⁻¹`. -/
private lemma defs_gap_freePhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
    (freePhat L γ z ξ).re = γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + ξ) : ℂ) - z)⁻¹)).re) := by
  have h : freePhat L γ z ξ = (γ : ℂ) * ((((((L : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) * ∑ k : Site L,
      ((dispersion L k : ℂ) - z)⁻¹ *
        (starRingEnd ℂ) (((dispersion L (k + ξ) : ℂ) - z)⁻¹)) := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc]
    simp only [starRingEnd_apply]
    rw [← sum_freeKernel_normSq_phase, freePhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
  rw [h, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- `Re Q̂₀(ξ) = γ⟨Re (r r(· + ξ))⟩_L` with `r = (e − z)⁻¹`. -/
private lemma defs_gap_freeQhat_re (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) (ξ : Site L) :
    (freeQhat L γ z ξ).re = γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k : Site L,
      (((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹).re) := by
  have h : freeQhat L γ z ξ = (γ : ℂ) * ((((((L : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) * ∑ k : Site L,
      ((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹) := by
    have hc : ((((L : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((L : ℂ) ^ 2)⁻¹ := by simp
    rw [hc, ← sum_freeKernel_sq_phase, freeQhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc]
  rw [h, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]

/-- The three Parseval forms of the free multipliers, for a function `r` on the grid with
`γ⟨|r|²⟩_L = 1`. -/
private lemma defs_gap_parseval {L : ℕ} [NeZero L] (r : Site L → ℂ) {γ : ℝ}
    (hr : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k)) = 1) (ξ : Site L) :
    1 - γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) =
        γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r (k + ξ) - r k)) ∧
    1 + γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) =
        γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k + r (k + ξ))) ∧
    1 - γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * r (k + ξ)).re) =
        γ / 2 *
          (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k - (starRingEnd ℂ) (r (k + ξ)))) := by
  have hshift : ∑ k, Complex.normSq (r (k + ξ)) = ∑ k, Complex.normSq (r k) :=
    Fintype.sum_equiv (Equiv.addRight ξ) _ _ fun k => by rw [Equiv.coe_addRight]
  have h1 : ∑ k, Complex.normSq (r (k + ξ) - r k) = 2 * (∑ k, Complex.normSq (r k)) -
      2 * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
    have hk : ∀ k, Complex.normSq (r (k + ξ) - r k) = Complex.normSq (r (k + ξ)) +
        Complex.normSq (r k) - 2 * (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
      intro k
      have h : (r (k + ξ) * (starRingEnd ℂ) (r k)).re =
          (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [Complex.normSq_sub, h]
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  have h2 : ∑ k, Complex.normSq (r k + r (k + ξ)) = 2 * (∑ k, Complex.normSq (r k)) +
      2 * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re := by
    simp only [Complex.normSq_add, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  have h3 : ∑ k, Complex.normSq (r k - (starRingEnd ℂ) (r (k + ξ))) =
      2 * (∑ k, Complex.normSq (r k)) - 2 * ∑ k, (r k * r (k + ξ)).re := by
    simp only [Complex.normSq_sub, Complex.normSq_conj, Complex.conj_conj,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; linear_combination (-1 : ℝ) * hr
  · rw [h2]; linear_combination (-1 : ℝ) * hr
  · rw [h3]; linear_combination (-1 : ℝ) * hr

private lemma defs_min_pos_const {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  obtain ⟨i, hi⟩ := Finite.exists_min f
  exact ⟨f i, hf i, hi⟩

private lemma defs_max_const {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, f i ≤ C := by
  obtain ⟨i, hi⟩ := Finite.exists_max f
  exact ⟨max (f i) 1, lt_max_of_lt_right one_pos, fun j => (hi j).trans (le_max_left _ _)⟩

private lemma defs_freq_eq_zero {L : ℕ} [NeZero L] {j : ZMod L} (h : Real.cos (freq L j) = 1) :
    j = 0 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hv : (j.val : ℝ) < L := by exact_mod_cast ZMod.val_lt j
  have h0 : 0 ≤ freq L j := by unfold freq; positivity
  have h1 : freq L j < 2 * π := by
    unfold freq
    rw [div_lt_iff₀ hL0]
    exact mul_lt_mul_of_pos_left hv (by positivity)
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h1).1 h
  have hj : (j.val : ℝ) = 0 := by
    unfold freq at this
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by positivity)
      · exact h
    · exact absurd h hL0.ne'
  exact (ZMod.val_eq_zero j).1 (by exact_mod_cast hj)

/-- At every free root with `Im m > 0`, on a fixed torus, `FrameSymbol` holds with some positive
constants, (17.4) [eq:W4]. -/
theorem edgeDefs_symbol_exists {L : ℕ} [NeZero L] {E γ 𝔪 : ℝ} {m : ℂ} (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    (hm : 0 < m.im) (h : FreeRoot L E γ m) :
    ∃ cf Cf : ℝ, 0 < cf ∧ 0 < Cf ∧ FrameSymbol L 𝔪 γ E m cf Cf := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hz : 0 < (freeZ γ E m).im := h.1
  have hh : 0 < symScale 𝔪 γ m := by unfold symScale; positivity
  obtain ⟨r, hr⟩ : ∃ r : Site L → ℂ, r = fun k => ((dispersion L k : ℂ) - freeZ γ E m)⁻¹ :=
    ⟨_, rfl⟩
  have hrim : ∀ k, 0 < (r k).im := fun k => by
    rw [hr]
    simp only
    rw [defs_gap_inv_im]
    refine mul_pos hz (Complex.normSq_pos.2 (inv_ne_zero fun h0 => ?_))
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    exact hz.ne' this
  have hnorm : γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (r k)) = 1 := by
    rw [hr]; exact defs_gap_normalization hγ h
  have hV : 0 < ((L : ℝ) ^ 2)⁻¹ := by positivity
  have hP : ∀ ξ, (freePhat L γ (freeZ γ E m) ξ).re =
      γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * (starRingEnd ℂ) (r (k + ξ))).re) := fun ξ => by
    rw [defs_gap_freePhat_re, hr]
  have hQ : ∀ ξ, (freeQhat L γ (freeZ γ E m) ξ).re =
      γ * (((L : ℝ) ^ 2)⁻¹ * ∑ k, (r k * r (k + ξ)).re) := fun ξ => by
    rw [defs_gap_freeQhat_re, hr]
  have hpos : ∀ f : Site L → ℂ, f 0 ≠ 0 →
      0 < γ / 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ k, Complex.normSq (f k)) := fun f hf => by
    have : 0 < ∑ k, Complex.normSq (f k) :=
      Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨0, Finset.mem_univ _, Complex.normSq_pos.2 hf⟩
    positivity
  have p1 : ∀ ξ, 0 < 1 - (freeQhat L γ (freeZ γ E m) ξ).re := fun ξ => by
    rw [hQ, (defs_gap_parseval r hnorm ξ).2.2]
    refine hpos (fun k => r k - (starRingEnd ℂ) (r (k + ξ))) fun h0 => ?_
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith [hrim 0, hrim (0 + ξ)]
  have p2 : ∀ ξ, 0 < 1 + (freePhat L γ (freeZ γ E m) ξ).re := fun ξ => by
    rw [hP, (defs_gap_parseval r hnorm ξ).2.1]
    refine hpos (fun k => r k + r (k + ξ)) fun h0 => ?_
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.zero_im] at this
    linarith [hrim 0, hrim (0 + ξ)]
  have p3 : ∀ ξ, ξ ≠ 0 → 0 < 1 - (freePhat L γ (freeZ γ E m) ξ).re := fun ξ hξ => by
    rw [hP, (defs_gap_parseval r hnorm ξ).1]
    refine hpos (fun k => r (k + ξ) - r k) fun h0 => hξ ?_
    have h1 : r ξ = r 0 := by simpa using sub_eq_zero.1 h0
    rw [hr] at h1
    have h2 : dispersion L ξ = dispersion L 0 := by
      have := sub_left_injective (inv_injective h1)
      exact_mod_cast this
    have e0 : dispersion L 0 = 4 := by
      simp only [dispersion, symbol, freq, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero,
        Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
      norm_num
    rw [e0] at h2
    have h3 : 2 * Real.cos (freq L ξ.1) + 2 * Real.cos (freq L ξ.2) = 4 := h2
    have c1 := Real.cos_le_one (freq L ξ.1)
    have c2 := Real.cos_le_one (freq L ξ.2)
    exact Prod.ext (defs_freq_eq_zero (by linarith)) (defs_freq_eq_zero (by linarith))
  have p0 : 1 - (freePhat L γ (freeZ γ E m) 0).re = 0 := by
    rw [hP, (defs_gap_parseval r hnorm 0).1]
    simp
  have hf0 : ∀ ξ : Site L, freqNorm L ξ = 0 ↔ ξ = 0 := fun ξ => by
    constructor
    · intro h0
      unfold freqNorm at h0
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 (by positivity)
      · rw [Real.sqrt_eq_zero (by positivity)] at h1
        have a1 : (cyclicDist ξ.1 0 : ℝ) = 0 := by nlinarith [sq_nonneg (cyclicDist ξ.2 0 : ℝ)]
        have a2 : (cyclicDist ξ.2 0 : ℝ) = 0 := by nlinarith [sq_nonneg (cyclicDist ξ.1 0 : ℝ)]
        have key : ∀ j : ZMod L, (cyclicDist j 0 : ℝ) = 0 → j = 0 := fun j hj => by
          have hj' : cyclicDist j 0 = 0 := by exact_mod_cast hj
          unfold cyclicDist at hj'
          rcases Nat.min_eq_zero_iff.1 hj' with h | h
          · simpa using (ZMod.val_eq_zero _).1 h
          · simpa using (ZMod.val_eq_zero _).1 h
        exact Prod.ext (key _ a1) (key _ a2)
    · rintro rfl
      simp [freqNorm, cyclicDist]
  have hv : ∀ ξ, ξ ≠ 0 → 0 < freqNorm L ξ := fun ξ hξ =>
    lt_of_le_of_ne (by unfold freqNorm; positivity) fun h0 => hξ ((hf0 ξ).1 h0.symm)
  obtain ⟨a, ha⟩ : ∃ a : Site L → ℝ, a = fun ξ => 1 - (freePhat L γ (freeZ γ E m) ξ).re :=
    ⟨_, rfl⟩
  have ha0 : a 0 = 0 := by rw [ha]; exact p0
  have hap : ∀ ξ, ξ ≠ 0 → 0 < a ξ := fun ξ hξ => by rw [ha]; exact p3 ξ hξ
  obtain ⟨c1, hc1, h1⟩ := defs_min_pos_const _ p1
  obtain ⟨c2, hc2, h2⟩ := defs_min_pos_const _ p2
  obtain ⟨c3, hc3, h3⟩ := defs_min_pos_const (fun ξ => if ξ = 0 then 1 else a ξ) fun ξ => by
    split_ifs with h0
    · exact one_pos
    · exact hap ξ h0
  obtain ⟨C, hC, h4⟩ := defs_max_const fun ξ => a ξ / (freqNorm L ξ ^ 2 / symScale 𝔪 γ m)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Anderson2D.PathWarm.freeStepVar L γ (freeZ γ E m) := ⟨_, rfl⟩
  have hSC : S ≤ max C (S * symScale 𝔪 γ m) / symScale 𝔪 γ m := by
    rw [le_div_iff₀ hh]; exact le_max_right _ _
  refine ⟨min (min c1 c2) (min c3 (c3 * m.im)), max C (S * symScale 𝔪 γ m),
    lt_min (lt_min hc1 hc2) (lt_min hc3 (by positivity)), lt_max_of_lt_left hC, fun ξ => ?_,
    by rw [← hS]; exact hSC⟩
  have l12 : min (min c1 c2) (min c3 (c3 * m.im)) ≤ min c1 c2 := min_le_left _ _
  have l3 : min (min c1 c2) (min c3 (c3 * m.im)) ≤ c3 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : min (min c1 c2) (min c3 (c3 * m.im)) ≤ c3 * m.im :=
    (min_le_right _ _).trans (min_le_right _ _)
  have haξ : 1 - (freePhat L γ (freeZ γ E m) ξ).re = a ξ := by rw [ha]
  refine ⟨(l12.trans (min_le_left _ _)).trans (h1 ξ), (l12.trans (min_le_right _ _)).trans (h2 ξ),
    ?_, ?_, fun hξ => ?_⟩
  · rw [haξ]
    by_cases h0 : ξ = 0
    · rw [h0, ha0, (hf0 0).2 rfl]
      simp [hm.le]
    · have h5 : c3 ≤ a ξ := by simpa [h0] using h3 ξ
      calc _ ≤ c3 * m.im * (1 / m.im) :=
            mul_le_mul l4 (min_le_left _ _) (le_min (by positivity) (by positivity))
              (by positivity)
        _ = c3 := by field_simp
        _ ≤ _ := h5
  · rw [haξ, mul_div_assoc]
    by_cases h0 : ξ = 0
    · rw [h0, ha0, (hf0 0).2 rfl]
      simp
    · have h5 := h4 ξ
      have h6 : 0 < freqNorm L ξ ^ 2 / symScale 𝔪 γ m := div_pos (pow_pos (hv ξ h0) 2) hh
      rw [div_le_iff₀ h6] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h6.le)
  · rw [haξ]
    have h0 : ξ ≠ 0 := by
      rintro rfl
      rw [(hf0 0).2 rfl] at hξ
      exact absurd hξ (not_le.2 (Real.rpow_pos_of_pos h𝔪 _))
    have h5 : c3 ≤ a ξ := by simpa [h0] using h3 ξ
    exact l3.trans h5

/-! ### Grids and the variance -/

/-- A grid through a finite set of times of `[0, E]`, with steps at most `δ`, ending at `E`, and
a bound on the number of its steps. -/
theorem edgeDefs_grid_exists (F : Finset ℝ) (E δ : ℝ) (hE : 0 < E) (hδ : 0 < δ)
    (h0 : (0 : ℝ) ∈ F) (hEF : E ∈ F) (hF : ∀ t ∈ F, 0 ≤ t ∧ t ≤ E) :
    ∃ (n : ℕ) (g : GridNodes n), (∀ k : Fin n, g.time k.succ - g.time k.castSucc ≤ δ) ∧
      1 ≤ n ∧ (n : ℝ) ≤ F.card + E / δ + 2 ∧ gridTime g n = E ∧
      ∀ t ∈ F, ∃ i, i ≤ n ∧ gridTime g i = t := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈E / δ⌉₊ := ⟨_, rfl⟩
  have hq1 : 0 < q := by rw [hq]; exact Nat.ceil_pos.2 (div_pos hE hδ)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqlt : (q : ℝ) < E / δ + 1 := by
    rw [hq]; exact Nat.ceil_lt_add_one (div_pos hE hδ).le
  have hTq : E / q ≤ δ := by
    have := Nat.le_ceil (E / δ)
    rw [← hq, div_le_iff₀ hδ] at this
    rw [div_le_iff₀ hqR]
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ,
      S = F ∪ (Finset.range (q + 1)).image (fun k : ℕ => (k : ℝ) * E / q) := ⟨_, rfl⟩
  have hFS : F ⊆ S := hS ▸ Finset.subset_union_left
  have hgrid : ∀ k ≤ q, (k : ℝ) * E / q ∈ S := fun k hk =>
    hS ▸ Finset.mem_union_right _
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have hSsub : ∀ x ∈ S, 0 ≤ x ∧ x ≤ E := by
    intro x hx
    rw [hS] at hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hF x hx
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      have hk' : (k : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hqR]
      nlinarith
  have h0S : (0 : ℝ) ∈ S := hFS h0
  have hES : E ∈ S := hFS hEF
  have hcard : S.card ≤ F.card + (q + 1) := by
    rw [hS]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)
  have h2 : 1 < S.card := Finset.one_lt_card.2 ⟨0, h0S, E, hES, hE.ne⟩
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  obtain ⟨emb, hemb⟩ : ∃ emb : Fin (n + 1) ↪o ℝ, emb = S.orderEmbOfFin hn := ⟨_, rfl⟩
  have hmem : ∀ i, emb i ∈ S := fun i => by rw [hemb]; exact Finset.orderEmbOfFin_mem S hn i
  have hrange : ∀ x ∈ S, ∃ i, emb i = x := fun x hx => by
    have : x ∈ Set.range (S.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    rw [hemb]; exact this
  have he0 : emb 0 = 0 := by
    obtain ⟨i, hi⟩ := hrange 0 h0S
    refine le_antisymm ?_ (hSsub _ (hmem 0)).1
    rw [← hi]
    exact emb.monotone (Fin.zero_le _)
  have hel : emb (Fin.last n) = E := by
    obtain ⟨i, hi⟩ := hrange E hES
    refine le_antisymm (hSsub _ (hmem _)).2 ?_
    rw [← hi]
    exact emb.monotone (Fin.le_last _)
  obtain ⟨g, hg⟩ : ∃ g : GridNodes n, ∀ i, g.time i = emb i :=
    ⟨⟨fun i => emb i, he0, emb.strictMono⟩, fun _ => rfl⟩
  have htime : ∀ i (hi : i ≤ n), gridTime g i = emb ⟨i, Nat.lt_succ_of_le hi⟩ := fun i hi => by
    simp only [gridTime, hg, min_eq_left hi]
  refine ⟨n, g, fun k => ?_, by omega, ?_, ?_, fun t ht => ?_⟩
  · rw [hg, hg]
    have hab : emb k.castSucc < emb k.succ := emb.strictMono Fin.castSucc_lt_succ
    have ha0 : 0 ≤ emb k.castSucc := (hSsub _ (hmem _)).1
    have hbE : emb k.succ ≤ E := (hSsub _ (hmem _)).2
    obtain ⟨a, ha⟩ : ∃ a, a = emb k.castSucc := ⟨_, rfl⟩
    have haE : a < E := by rw [ha]; exact hab.trans_le hbE
    have ha0' : 0 ≤ a := by rw [ha]; exact ha0
    have hk₀ : ⌊a * q / E⌋₊ < q := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hE]
      nlinarith
    obtain ⟨i, hi⟩ := hrange _ (hgrid (⌊a * q / E⌋₊ + 1) hk₀)
    have hau : a < ((⌊a * q / E⌋₊ + 1 : ℕ) : ℝ) * E / q := by
      have := Nat.lt_floor_add_one (a * q / E)
      rw [div_lt_iff₀ hE] at this
      rw [lt_div_iff₀ hqR]
      push_cast
      linarith
    have hule : ((⌊a * q / E⌋₊ + 1 : ℕ) : ℝ) * E / q ≤ a + E / q := by
      have h1 := Nat.floor_le (show 0 ≤ a * q / E by positivity)
      rw [le_div_iff₀ hE] at h1
      push_cast
      rw [show ((⌊a * q / E⌋₊ : ℝ) + 1) * E / q = (⌊a * q / E⌋₊ : ℝ) * E / q + E / q by ring]
      have : (⌊a * q / E⌋₊ : ℝ) * E / q ≤ a := by
        rw [div_le_iff₀ hqR]; linarith
      linarith
    have hki : k.castSucc < i := by
      rw [← emb.lt_iff_lt, hi, ← ha]
      exact hau
    have hbu : emb k.succ ≤ emb i := emb.monotone (Fin.castSucc_lt_iff_succ_le.1 hki)
    rw [hi] at hbu
    rw [← ha]
    linarith
  · have h3 : (n : ℝ) + 1 ≤ F.card + (q + 1) := by exact_mod_cast hn ▸ hcard
    linarith
  · rw [htime n le_rfl]
    exact hel
  · obtain ⟨i, hi⟩ := hrange t (hFS ht)
    refine ⟨i, Nat.lt_succ_iff.1 i.isLt, ?_⟩
    rw [htime i (Nat.lt_succ_iff.1 i.isLt)]
    exact hi

/-- `1/M ≤ γ ≤ 2/M` for `T ≥ 1`. -/
theorem edgeDefs_var_bounds {M T : ℝ} (hM : 0 < M) (hT : 1 ≤ T) :
    1 / M ≤ edgeVar M T ∧ edgeVar M T ≤ 2 / M := by
  have h1 : Real.exp (-T) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  have h3 := Real.exp_pos (-T)
  unfold edgeVar
  constructor
  · exact one_div_le_one_div_of_le (mul_pos hM (by linarith))
      (mul_le_of_le_one_right hM.le (by linarith))
  · rw [div_le_div_iff₀ (mul_pos hM (by linarith)) hM]
    nlinarith

/-! ### The state at time zero -/

/-- The free root has a positive imaginary part. -/
theorem edgeDefs_root_im {E γ : ℝ} {m : ℂ} (hγ : 0 < γ) (h : FreeRoot l E γ m) : 0 < m.im := by
  have h := h.1
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
  exact pos_of_mul_pos_right h hγ.le

/-- The hypothesis `FreeGapHyp` holds at a free root, with size `1/γ` and some constants. -/
private theorem defs_freeGap_exists {E γ : ℝ} {m : ℂ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (h : FreeRoot l E γ m) : ∃ cg Cg : ℝ, 0 < cg ∧ FreeGapHyp l (1 / γ) E m cg Cg := by
  obtain ⟨M, hM, rfl⟩ : ∃ M : ℝ, 0 < M ∧ γ = 1 / M := ⟨1 / γ, by positivity, by simp⟩
  have hY := edgeDefs_root_im hγ h
  obtain ⟨cf, Cf, hcf, -, hS, hV⟩ := edgeDefs_symbol_exists (𝔪 := M) hγ hM hY h
  have hM1 : 1 ≤ M := by rwa [div_le_one hM] at hγ1
  rw [one_div_one_div]
  have hz : (Anderson2D.PathWarm.freeZ M E m).im = m.im / M := by
    simp [Anderson2D.PathWarm.freeZ]
    ring
  have e : symScale M (1 / M) m = m.im * (Anderson2D.PathWarm.freeZ M E m).im ^ 2 := by
    rw [hz, symScale]
    field_simp
  have hη : 0 < (Anderson2D.PathWarm.freeZ M E m).im := by rw [hz]; positivity
  refine tsEvent_freeGap (c := cf) (C := Cf) hcf hM1 hY ⟨fun ξ => ?_, ?_⟩ fun ξ => ?_
  · obtain ⟨-, -, h3, h4, h5⟩ := hS ξ
    have h1 : freqNorm l ξ ^ 2 / symScale M (1 / M) m =
        (freqNorm l ξ / (Anderson2D.PathWarm.freeZ M E m).im) ^ 2 / m.im := by
      rw [e]
      field_simp
    have h2 : min (1 / m.im) ((freqNorm l ξ / (Anderson2D.PathWarm.freeZ M E m).im) ^ 2 / m.im) =
        min 1 ((freqNorm l ξ / (Anderson2D.PathWarm.freeZ M E m).im) ^ 2) / m.im :=
      min_div_div_right hY.le _ _
    rw [h1, h2, ← mul_div_assoc] at h3
    rw [mul_div_assoc, h1, ← mul_div_assoc] at h4
    exact ⟨h5, h3, h4⟩
  · rw [← e]
    exact hV
  · exact ⟨(hS ξ).1, (hS ξ).2.1⟩

/-- The Laplacian of the data of §17.2 is `1/(uγ)` times the one with size `1/γ`. -/
private theorem defs_lap_scale {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) : (clData E u γ Y p ν).Lap =
      (1 / (u * γ)) • (Anderson2D.Evol.clData E γ Y p ν).Lap := by
  ext a b
  simp only [RespData.Lap, RespData.mass, RespData.h, RespData.T0, RespData.C, RespData.y, clData,
    Anderson2D.Evol.clData, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, of_apply,
    smul_eq_mul]
  split_ifs
  · field_simp
  · field_simp
    ring

/-- The positive root at time zero. -/
theorem edgeDefs_root_zero {E γ : ℝ} (hγ : 0 < γ) {m : ℂ} (hm : FreeRoot l E γ m) :
    IsPositiveRoot (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) := by
  obtain ⟨hz, hroot⟩ := hm
  set z : ℂ := E + γ * m with hzdef
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hzdef]
      ring
    · simp [h]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z hz.ne'
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv hK
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [hpen]
    exact Matrix.isUnit_det_of_right_inverse hK
  · rw [hinv, freeKernel_diag]
    exact hroot
  · have h1 : z.im = γ * m.im := by simp [hzdef]
    rw [h1] at hz
    exact pos_of_mul_pos_right hz hγ.le

/-- The Laplacian `𝓛` at time zero: `𝓛` and its inverse off constants are nonnegative, and the
reference form `𝓛̄_0` is `𝓛`. -/
theorem edgeDefs_lap_zero {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℂ}
    (hm : FreeRoot l E γ m) :
    let L := (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).Lap
    LoewnerLe 0 L ∧ refL L ((clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
      (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m) 0 = L ∧
      LoewnerLe 0 (offConstInv L) := by
  intro L
  have hY := edgeDefs_root_im hγ hm
  obtain ⟨cg, Cg, hcg, hgap⟩ := defs_freeGap_exists hγ hγ1 hm
  have hM : (0 : ℝ) < 1 / γ := by positivity
  have hm' : FreeRoot l E (1 / (1 / γ)) m := by rwa [one_div_one_div]
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts (1 / γ) hM l E m cg Cg hcg hm' hgap 0 le_rfl
  rw [one_div_one_div] at hUT hU0 hUP hUdet
  set d1 := Anderson2D.Evol.clData (l := l) E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m) with hd1
  have hU : refU d1.Lap (d1.β / d1.m) 0 = offConstInv d1.Lap := by simp [refU]
  have hUP' : refU d1.Lap (d1.β / d1.m) 0 + constProj = (d1.Lap + constProj)⁻¹ := by
    rw [hU, offConstInv, sub_add_cancel]
  have hLdet : IsUnit (d1.Lap + constProj).det := by
    rw [hUP'] at hUdet
    exact isUnit_nonsing_inv_det_iff.mp hUdet
  have hRL : offConstInv (refU d1.Lap (d1.β / d1.m) 0) = d1.Lap := by
    rw [offConstInv, hUP', Matrix.nonsing_inv_nonsing_inv _ hLdet, add_sub_cancel_right]
  obtain ⟨-, W, -, hW, -, hWW, -, -, hWP⟩ := offConst_sqrt hUT hU0 hUP hUdet
  rw [hRL] at hWW
  have hL0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d1.Lap *ᵥ f) := fun f => by
    rw [← hWW, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hW]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hLP : d1.Lap * constProj = 0 := by rw [← hWW, Matrix.mul_assoc, hWP, Matrix.mul_zero]
  have hLT : d1.Lapᵀ = d1.Lap := by rw [← hWW, transpose_mul, hW]
  have hPT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
    ext a b; simp [constProj]
  have hPL : constProj * d1.Lap = 0 := by
    have := congrArg Matrix.transpose hLP
    rwa [transpose_mul, hLT, hPT, transpose_zero] at this
  have hL : L = (1 / (u * γ)) • d1.Lap := defs_lap_scale hu hγ hY _ _
  have ht : 0 < 1 / (u * γ) := by positivity
  have hLL : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (L *ᵥ f) := fun f => by
    rw [hL, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg ht.le (hL0 f)
  have hdet : IsUnit (L + constProj).det := by
    refine Matrix.isUnit_det_of_left_inverse
      (B := (d1.Lap + constProj)⁻¹ * ((u * γ) • (1 : Matrix (Site l) (Site l) ℝ) +
        (1 - u * γ) • constProj)) ?_
    have hPP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
      have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
      ext a b
      simp [constProj, Matrix.mul_apply]
      field_simp
    have h1 : ((u * γ) • (1 : Matrix (Site l) (Site l) ℝ) + (1 - u * γ) • constProj) *
        (L + constProj) = d1.Lap + constProj := by
      have h3 : u * γ * (1 / (u * γ)) = 1 := by field_simp
      rw [hL, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_assoc, smul_mul_assoc,
        Matrix.one_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, hPL,
        hPP, smul_smul, h3, one_smul, smul_zero, smul_zero, zero_add, add_assoc, ← add_smul]
      congr 1
      rw [show u * γ + (1 - u * γ) = 1 by ring, one_smul]
    rw [Matrix.mul_assoc, h1, Matrix.nonsing_inv_mul _ hLdet]
  have hPP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
    ext a b
    simp [constProj, Matrix.mul_apply]
    field_simp
  have hNP : (L + constProj) * constProj = constProj := by
    rw [Matrix.add_mul, hL, smul_mul_assoc, hLP, smul_zero, zero_add, hPP]
  have hPN : constProj * (L + constProj) = constProj := by
    rw [Matrix.mul_add, hL, mul_smul_comm, hPL, smul_zero, zero_add, hPP]
  have h1 : (L + constProj)⁻¹ * constProj = constProj := by
    calc _ = (L + constProj)⁻¹ * ((L + constProj) * constProj) := by rw [hNP]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have h2 : constProj * (L + constProj)⁻¹ = constProj := by
    calc _ = constProj * (L + constProj) * (L + constProj)⁻¹ := by rw [hPN]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hNT : ((L + constProj)⁻¹)ᵀ = (L + constProj)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_add, hPT, hL, transpose_smul, hLT]
  have hK : offConstInv L = (L + constProj)⁻¹ * L * (L + constProj)⁻¹ := by
    have h3 : L = (L + constProj) - constProj := by rw [add_sub_cancel_right]
    calc offConstInv L = (L + constProj)⁻¹ - constProj := rfl
      _ = (L + constProj)⁻¹ * ((L + constProj) - constProj) * (L + constProj)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, h1, Matrix.sub_mul, Matrix.one_mul, h2]
      _ = _ := by rw [← h3]
  refine ⟨fun f => ?_, ?_, fun f => ?_⟩
  · rw [zero_mulVec, dotProduct_zero]
    exact hLL f
  · have e : refU L ((clData (l := l) E u γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := l) E u γ m.im (0, 0) (fun _ => m)).m) 0 + constProj =
        (L + constProj)⁻¹ := by
      simp [refU, offConstInv]
    rw [refL, offConstInv, e, Matrix.nonsing_inv_nonsing_inv _ hdet, add_sub_cancel_right]
  · rw [zero_mulVec, dotProduct_zero, hK, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hNT]
    exact hLL _

/-- The node conditions hold at time zero with the free root, for every gap constant. -/
theorem edgeDefs_margin_zero {E u γ cg : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℂ}
    (hm : FreeRoot l E γ m) :
    comparisonNode_margin E u γ cg m ((0 : Site l → ℝ), 0) (fun _ => m) := by
  obtain ⟨hL0, hRL, -⟩ := edgeDefs_lap_zero (l := l) (E := E) hu hγ hγ1 hm
  set d0 := clData (l := l) E u γ m.im ((0 : Site l → ℝ), 0) (fun _ => m) with hd0
  have hL0' : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d0.Lap *ᵥ f) := fun f => by
    simpa using hL0 f
  refine ⟨edgeDefs_root_zero hγ hm, ?_, ?_, ?_, ?_⟩
  · refine ciSup_le fun x => ?_
    simp [clData]
  · have e : refQ (analyticQ d0.G d0.β) 0 = analyticQ d0.G d0.β := by simp [refQ]
    change OpNormLe (analyticQ d0.G d0.β - refQ (analyticQ d0.G d0.β) 0) (min 1 cg / 8)
    rw [e, sub_self]
    intro x
    simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  · change LoewnerLe ((7 / 8 : ℝ) • refL d0.Lap (d0.β / d0.m) 0) d0.Lap
    intro f
    rw [hRL, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [hL0' f]
  · change LoewnerLe d0.Lap ((9 / 8 : ℝ) • refL d0.Lap (d0.β / d0.m) 0)
    intro f
    rw [hRL, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [hL0' f]

/-- The symbol bounds are monotone in their constants. -/
theorem edgeDefs_symbol_mono {L : ℕ} [NeZero L] {u γ E : ℝ} {m : ℂ} {c C c' C' : ℝ} (hu : 0 < u)
    (hγ : 0 < γ) (hY : 0 < m.im) (hc : c' ≤ c) (hC : C ≤ C') (h : FrameSymbol L u γ E m c C) :
    FrameSymbol L u γ E m c' C' := by
  have hh : 0 < symScale u γ m := by unfold symScale; positivity
  refine ⟨fun ξ => ?_, h.2.trans (div_le_div_of_nonneg_right hC hh.le)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 ξ
  refine ⟨hc.trans h1, hc.trans h2, (mul_le_mul_of_nonneg_right hc ?_).trans h3,
    h4.trans ?_, fun h => hc.trans (h5 h)⟩
  · exact le_min (by positivity) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hh.le

/-! ### Potentials that are small against the form -/

/-- The action of the hopping matrix. -/
private theorem defs_hop_mulVec (f : Site l → ℂ) (x : Site l) : (hopping l *ᵥ f) x =
    f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
  simp [hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- The form of `4 − A` is nonnegative. -/
private theorem defs_form_nonneg (f : Site l → ℂ) : 0 ≤ (star f ⬝ᵥ
    (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ f)).re := by
  have h1 : ∀ a b : ℂ, (star a * b).re ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := fun a b => by
    have := (Complex.re_le_norm (star a * b))
    rw [norm_mul, norm_star] at this
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hs : ∀ e : Site l, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun x => by rw [Equiv.coe_addRight]
  have hs' : ∀ e : Site l, ∑ x, ‖f (x - e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Fintype.sum_equiv (Equiv.subRight e) _ _ fun x => by rw [Equiv.subRight_apply]
  have h2 : ∑ x, (star (f x) * (hopping l *ᵥ f) x).re ≤ 4 * ∑ x, ‖f x‖ ^ 2 := by
    calc ∑ x, (star (f x) * (hopping l *ᵥ f) x).re
        ≤ ∑ x, ((‖f x‖ ^ 2 + ‖f (x + (1, 0))‖ ^ 2) / 2 + (‖f x‖ ^ 2 + ‖f (x - (1, 0))‖ ^ 2) / 2 +
            (‖f x‖ ^ 2 + ‖f (x + (0, 1))‖ ^ 2) / 2 + (‖f x‖ ^ 2 + ‖f (x - (0, 1))‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [defs_hop_mulVec, mul_add, mul_add, mul_add, Complex.add_re, Complex.add_re,
            Complex.add_re]
          linarith [h1 (f x) (f (x + (1, 0))), h1 (f x) (f (x - (1, 0))),
            h1 (f x) (f (x + (0, 1))), h1 (f x) (f (x - (0, 1)))]
      _ = 4 * ∑ x, ‖f x‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, hs, hs']
          ring
  have h3 : (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ f)).re =
      (4 * ∑ x, ‖f x‖ ^ 2) - ∑ x, (star (f x) * (hopping l *ᵥ f) x).re := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
    congr 1
    · simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  rw [h3]
  linarith

/-- A potential with `|Z| ≤ κ` is small against `4 − A` at the scale `κ`. -/
theorem edgeDefs_potForm_of_le {κ : ℝ} {Z : Site l → ℝ} (h : ∀ x, |Z x| ≤ κ) :
    PotForm κ Z := fun f => by
  have h1 : |∑ x, Z x * ‖f x‖ ^ 2| ≤ κ * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
  linarith [defs_form_nonneg f]

end AndersonEdge
