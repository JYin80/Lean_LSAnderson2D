module

public import Anderson2D.Stage.AsmStmts
public import Anderson2D.Stage.AsmTail
public import Anderson2D.Stage.RowClean
public import Anderson2D.PathWarm.PathGram
public import Anderson2D.PathWarm.TwWarmStmt
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.Lists
public import Anderson2D.Return.SourceSpace

/-!
# Sources on characteristic lists: definitions

The source quantities (16.3) [pa:tests] and their drift rates, the restriction and normalization
of a source, the list coordinates, the tests of a stage, and the statements of the units of
Proposition 12 [pa:prop], over the process of Proposition 8 [wa:prop].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists
open Anderson2D.Fourier (freeKernel)

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- A source pair: a real matrix `S` with `kk` columns and a real `kk × kk` matrix `P` (the
projection on the columns that are kept). -/
abbrev Src (l kk : ℕ) : Type := Matrix (Site l) (Fin kk) ℝ × Matrix (Fin kk) (Fin kk) ℝ

/-- `U = RGS` of (16.3) [pa:tests], `R = diag √(βy)`. -/
def srcU (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : Matrix (Site l) (Fin kk) ℂ :=
  diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) * d.G * S.map Complex.ofReal

/-- The Gram matrix `𝒜 = Sᵀ(Im G)S` of (16.3) [pa:tests]. -/
def srcGram (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : Matrix (Fin kk) (Fin kk) ℝ :=
  Sᵀ * d.G.map Complex.im * S

/-- `F = I/μ` of (16.3) [pa:tests], `μ = kk/K` with the original number `kk` of sites. -/
def srcF (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : ℝ := fourth (srcU d S) (jumpW d) kk

/-- `P` is a real orthogonal projection. -/
def IsOrthProj (P : Matrix (Fin kk) (Fin kk) ℝ) : Prop := P.IsSymm ∧ P * P = P

/-- A good source on the sites `p`: `S` is supported on the sites, `P` is an orthogonal projection
with `SP = S`, the Gram is the identity on the range of `P`, `‖S‖² ≤ B`, `F ≤ f`, and at least
`dim` directions are kept. -/
def SrcGood (d : RespData l) (p : Fin kk → Site l) (B f dim : ℝ) (q : Src l kk) : Prop :=
  (∀ x, (∀ i, p i ≠ x) → ∀ j, q.1 x j = 0) ∧ IsOrthProj q.2 ∧ q.1 * q.2 = q.1 ∧
    srcGram d q.1 = q.2 ∧ (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) ∧
    srcF d q.1 ≤ f ∧ dim ≤ (q.2.rank : ℝ)

/-- A positive solution of (4.2) in the form that Proposition 9 [co:jump] uses. -/
def SrcRoot (d : RespData l) : Prop :=
  0 < d.m ∧ 0 < d.β ∧ (∀ x, 0 < d.y x) ∧ (∀ x, d.ν x = d.G x x) ∧ (realL d).IsSymm ∧
    d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)

/-- What the drift argument of §16.4 and §24.5 [rg:sources] uses of an ordinary state: a positive
solution with `1/2 ≤ y ≤ 2`, `‖(1 − Q)⁻¹‖ ≤ C₁`, `J₀/K + ‖𝒱‖² + kk/K ≤ b` and the smoothing line
of (14.2) [wa:ordinary] with the fixed factor `1/16`. -/
def SrcState (d : RespData l) (C₁ b : ℝ) (kk : ℕ) : Prop :=
  SrcRoot d ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧ IsUnit (1 - analyticQ d.G d.β).det ∧
    OpNormLe (1 - analyticQ d.G d.β)⁻¹ C₁ ∧ d.J 0 / d.m + opNorm d.Vc ^ 2 + kk / d.m ≤ b ∧
    ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      C₁ * fieldNorm 1 d.mass f + 1 / 16 * fieldNorm 2 d.mass f

/-- The projection on the eigendirections of the Gram `A` in the range of `P` with eigenvalue in
`(lo, hi)`: the deletion at the barriers `lo, hi` (§16.2). -/
def srcDel (lo hi : ℝ) (A P : Matrix (Fin kk) (Fin kk) ℝ) : Matrix (Fin kk) (Fin kk) ℝ := by
  classical
  exact P * cfc (fun t : ℝ => if lo < t ∧ t < hi then (1 : ℝ) else 0) (A + (1 - P))

/-- The positive inverse square root of the Gram `A` on the range of `P`. -/
def srcNorm (A P : Matrix (Fin kk) (Fin kk) ℝ) : Matrix (Fin kk) (Fin kk) ℝ :=
  P * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (A + (1 - P))

/-- The restriction of Lemma 10 [co:source] chosen before the correction: the directions of the
range of `P` on which `(R⁻¹S)ᵀ|C|^{1.02}(R⁻¹S) ≤ τ`. -/
def srcCut (τ : ℝ) (d : RespData l) (q : Src l kk) : Matrix (Fin kk) (Fin kk) ℝ :=
  q.2 * lowProj τ ((diagonal (jumpRinv d) * q.1)ᵀ * dpow 1.02 (realL d) *
    (diagonal (jumpRinv d) * q.1))

/-- The source after a join: restriction by `srcCut` at the incoming state `d`, then the
normalization in the Gram of the outgoing state `d'`. -/
def srcJoin (τ : ℝ) (d d' : RespData l) (q : Src l kk) : Src l kk :=
  let P := srcCut τ d q
  (q.1 * P * srcNorm (srcGram d' (q.1 * P)) P, P)

/-- The projections of a proposal: `P` at the start, then a deletion at each node, `S` fixed. -/
def srcRun (lo hi : ℝ) (ds : ℕ → RespData l) (q : Src l kk) : ℕ → Matrix (Fin kk) (Fin kk) ℝ
  | 0 => q.2
  | i + 1 => srcDel lo hi (srcGram (ds (i + 1)) (q.1 * srcRun lo hi ds q i)) (srcRun lo hi ds q i)

/-- The source tests of a later stage (§16.4): `F_end ≤ .985f` and `N_del ≤ C_* kk f^{1/3}` at the
barriers `1 ± f^{1/3}`. -/
def srcTest (Cs f : ℝ) (ds : ℕ → RespData l) (q : Src l kk) (r : ℕ) : Prop :=
  let P := srcRun (1 - f ^ (1 / 3 : ℝ)) (1 + f ^ (1 / 3 : ℝ)) ds q r
  srcF (ds r) (q.1 * P) ≤ 0.985 * f ∧
    (q.2.rank : ℝ) - (P.rank : ℝ) ≤ Cs * kk * f ^ (1 / 3 : ℝ)

/-- `b_s = .00009/32` of Lemma 10 [co:source]. -/
def bsExp : ℝ := 9e-5 / 32

/-- The sandwich form of a correction, (15.11) [co:sand] with line 1 of (15.3) [co:active]: the
field moves by `yu`, and `C' = diag(r)(C + 𝔥^{1/2}F𝔥^{1/2})diag(r)`, `r = √(1 + Im u)`, with `|r −
1| ≤ ζ`, `‖F‖ ≤ ε` and `𝔥 = |C|^{1.02}`. -/
def JumpSand (d d' : RespData l) (ε ζ : ℝ) : Prop :=
  ∃ (u : Site l → ℂ) (F : Matrix (Site l) (Site l) ℂ),
    let r : Site l → ℝ := fun x => Real.sqrt (1 + (u x).im)
    d'.m = d.m ∧ d'.β = d.β ∧ (∀ x, 0 < r x) ∧ (∀ x, |r x - 1| ≤ ζ) ∧
    (∀ f : Site l → ℂ, ∑ x, ‖(F *ᵥ f) x‖ ^ 2 ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2) ∧
    d'.ν = (fun x => d.ν x + (d.y x : ℂ) * u x) ∧
    d'.C = diagonal (fun x => ((r x : ℝ) : ℂ)) *
      (d.C + (dpow 0.51 (realL d)).map Complex.ofReal * F *
        (dpow 0.51 (realL d)).map Complex.ofReal) * diagonal (fun x => ((r x : ℝ) : ℂ))

/-- What Lemma 10 [co:source] uses of a join in base `𝔟`: positive solutions with `1/2 ≤ y ≤ 2` on
both sides, the diagonal bound (15.7) [co:diag] and the sandwich form at `ε = 𝔟^{−b_s}`, `ζ =
𝔟^{−3b_s/4}`. -/
def SrcJoinOK (d d' : RespData l) (𝔟 C₁ : ℝ) : Prop :=
  SrcRoot d ∧ SrcRoot d' ∧ (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) ∧
    (∀ x, dpow 1.02 (realL d) x x ≤ C₁ * jumpW d x) ∧
    JumpSand d d' (𝔟 ^ (-bsExp)) (𝔟 ^ (-(3 * bsExp / 4)))

/-- Lemma 10 [co:source] for pairs: for `ζ = ε√τ` the source `srcJoin` is supported on the same
sites, has Gram the identity on its range, loses at most `2C₇Bkk/τ` directions, and satisfies
(15.18) [co:sourceout]. -/
def SourcePairStmt : Prop :=
  ∀ C₇ : ℝ, 1 ≤ C₇ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (l : ℕ) [NeZero l] (kk : ℕ) (p : Fin kk → Site l) (d d' : RespData l) (q : Src l kk)
    (B θ τ ε : ℝ), 1 ≤ kk → SrcRoot d → SrcRoot d' →
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) → (∀ x, dpow 1.02 (realL d) x x ≤ C₇ * jumpW d x) →
    0 < τ → 0 ≤ ε → C * (ε * Real.sqrt τ) ≤ 1 / 4 → JumpSand d d' ε (ε * Real.sqrt τ) →
    0 ≤ B → 0 ≤ θ → θ ≤ 1 / 4 →
    (∀ x, (∀ i, p i ≠ x) → ∀ j, q.1 x j = 0) → IsOrthProj q.2 → q.1 * q.2 = q.1 →
    (∀ v : Fin kk → ℝ, ∑ x, (q.1 *ᵥ v) x ^ 2 ≤ B * ∑ j, v j ^ 2) →
    (∀ v : Fin kk → ℝ, |v ⬝ᵥ ((srcGram d q.1 - q.2) *ᵥ v)| ≤ θ * ∑ j, (q.2 *ᵥ v) j ^ 2) →
    let q' := srcJoin τ d d' q
    let ζ := ε * Real.sqrt τ
    SrcGood d' p (B * (1 + C * (θ + ζ)) ^ 2)
      (((1 + C * (θ + ζ)) * (srcF d q.1 ^ (1 / 4 : ℝ) + C * ζ)) ^ 4)
      ((q.2.rank : ℝ) - 2 * C₇ * B * kk / τ) q'

/-- `φ_x = ‖U_x‖²/(Kc_x)` of (16.3) [pa:tests]. -/
def srcPhi (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (x : Site l) : ℝ :=
  (∑ j, ‖srcU d S x j‖ ^ 2) / jumpW d x

/-- `I = Σ_x c_xφ_x²` of (16.3) [pa:tests]. -/
def srcI (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : ℝ := ∑ x, d.mass x * srcPhi d S x ^ 2

/-- `Re ⟨a_x, b_x⟩/(Kc_x)` for the rows at `x` of two matrices. -/
def srcRowRe (d : RespData l) (A B : Matrix (Site l) (Fin kk) ℂ) (x : Site l) : ℝ :=
  (∑ j, star (A x j) * B x j).re / jumpW d x

/-- The noise `−C[ξ(j)]U` of `U` along the direction `j`, with `R` frozen (§16.2, (5.12)). -/
def srcN (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (j : Site l) :
    Matrix (Site l) (Fin kk) ℂ := -(d.C * diagonal (d.ξ j) * srcU d S)

/-- The drift rate of `I` (§16.2): the derivative `−I` of the prefactor, and the second order
expansion of `φ_x²` in the noise `−C[ξ]U` and the drift `C𝒱U`. -/
def driftI (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) : ℝ :=
  -srcI d S + ∑ x, d.mass x * (2 * srcPhi d S x *
      (2 * srcRowRe d (srcU d S) (d.C * d.Vc * srcU d S) x +
        ∑ j, srcRowRe d (srcN d S j) (srcN d S j) x) +
    ∑ j, (2 * srcRowRe d (srcU d S) (srcN d S j) x) ^ 2)

/-- `ℋ = Tr(𝒜 − P)²`, the Gram deviation of §16.2 on the range of `P`. -/
def srcH (d : RespData l) (q : Src l kk) : ℝ := ∑ i, ∑ j, (srcGram d q.1 - q.2) i j ^ 2

/-- The drift rate of `ℋ` (§16.2): noise `−Im(Uᵀ[ξ]U)` and drift `Im(Uᵀ𝒱U)` of the Gram. -/
def driftH (d : RespData l) (q : Src l kk) : ℝ :=
  ∑ i, ∑ i', ((∑ j, (((srcU d q.1)ᵀ * diagonal (d.ξ j) * srcU d q.1) i i').im ^ 2) +
    2 * (srcGram d q.1 - q.2) i i' * (((srcU d q.1)ᵀ * d.Vc * srcU d q.1) i i').im)

/-- The site of the torus with characteristic coordinates `(a, b)` relative to `root`: `a + b =
2σ(x₁ − root₁)`, `a − b = 2τ(x₂ − root₂)`. The sign `τ = −1` interchanges `a` and `b`. -/
def abSite (l : ℕ) (root : ℤ × ℤ) (σ τ : ℤ) (ab : ℤ × ℤ) : Site l :=
  toSite l (root.1 + σ * ((ab.1 + ab.2) / 2), root.2 + τ * ((ab.1 - ab.2) / 2))

/-- The sites of a list on the torus, in list order. -/
def listSite (l : ℕ) (D : List (ℤ × ℤ)) (i : Fin D.length) : Site l := toSite l (D.get i)

/-- The size window of the lists in base `𝔟`: `n ≥ 1`, `H ≥ 𝔟^{h₀}`, `h ≤ H log 𝔪`, `k ≤
𝔪𝔟^{−a_μ}`; (16.1) [pa:size] at `𝔟 = 𝔪`. -/
def ListWin (h₀ aμ 𝔪 𝔟 : ℝ) (n h H kk : ℕ) : Prop :=
  1 ≤ n ∧ 𝔟 ^ h₀ ≤ (H : ℝ) ∧ (h : ℝ) ≤ H * Real.log 𝔪 ∧ (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-aμ)

/-- The end of an edge of length two from `e.1`: in the coordinate `a` or `b`. -/
def edgeEnd (e : (ℤ × ℤ) × Bool) : ℤ × ℤ := if e.2 then (e.1.1 + 2, e.1.2) else (e.1.1, e.1.2 + 2)

/-- (16.4) [pa:initial] in base `𝔟`: at `s = 0` a real source on the list with Gram the identity
on at least `(1 − δ)k` directions, `‖S‖² ≤ CY` and `F ≤ C(log Y)⁴/Y`. -/
def FreeSourceStmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ aE h₀ aμ Ab δ : ℝ, 0 < aE → 0 < h₀ → 0 < aμ → 1 ≤ Ab → 0 < δ → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → ∀ (E : ℝ) (m : ℂ),
    |E| ≤ 𝔪 ^ (-aE) → |E| ≤ 3 * 𝔟 ^ (-(0.003 : ℝ)) → FreeRoot l E (1 / 𝔪) m →
    ∀ (root : ℤ × ℤ) (n h H : ℕ) (D : List (ℤ × ℤ)), IsListFrom root n h H D →
      ListWin h₀ aμ 𝔪 𝔟 n h H D.length →
      ∃ q : Src l D.length, SrcGood (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)) (listSite l D)
        (C * m.im) (C * Real.log m.im ^ 4 / m.im) ((1 - δ) * D.length) q

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The states of stage `j`: node `k j + i` for `i` below the length, the incoming state of the
next join at the end. -/
def stageDs {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) : RespData l :=
  if i < k (j + 1) - k j then stageData' E 𝔪 𝔟 ρ m g c k ω (k j + i)
  else stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1)

/-- The state just before the first join. -/
def startData (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k₀ : ℕ) (ω : GridSpace (Site l) n Ωs) :
    RespData l :=
  clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k₀ ω, gridTime g k₀)
    ((rootPath E (1 / 𝔪) ρ m g ω k₀).getD 0)

/-- A source that depends on the corrections is causal: after join `j` it reads the corrections at
the joins `j' ≤ j` only. -/
def SrcCausal {Ω κ : Type*} (Q : StageCorr' l Ω κ → ℕ → Ω → Src l kk) : Prop :=
  ∀ c c' : StageCorr' l Ω κ, ∀ (j : ℕ) (ω : Ω),
    (∀ j' ≤ j, c.cell j' = c'.cell j' ∧ c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) →
    Q c j ω = Q c' j ω

/-- `f_j = Λ^{−4} + .995^j f_in` of §16.4 with `f_in = 16f + Λ^{−4}`. -/
def srcFj (𝔪 f : ℝ) (j : ℕ) : ℝ :=
  Real.log 𝔪 ^ (-4 : ℤ) + 0.995 ^ j * (16 * f + Real.log 𝔪 ^ (-4 : ℤ))

/-- The frame of the source propagation of §24.5 [rg:sources]: base `𝔟`, even side, a free root
with `1/C_Y ≤ Y ≤ C_Y log 𝔪`, the mesh and the stage division; the energy enters by `|E| ≤ 4`. -/
def RunFrame (CY Ab B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (g : GridNodes n) (N : ℕ)
    (k : ℕ → ℕ) : Prop :=
  0 < 𝔟 ∧ 𝔟 ≤ 2 * 𝔪 ∧ 𝔪 ≤ 𝔟 ^ Ab ∧ Even l ∧ 𝔪 ^ 32 ≤ (l : ℝ) ∧ (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) ∧
    |E| ≤ 4 ∧ 1 / CY ≤ m.im ∧ m.im ≤ CY * Real.log 𝔪 ∧ FreeRoot l E (1 / 𝔪) m ∧
    g.MeshCond ((l : ℝ) ^ 2) Ag ∧ IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k

/-- The potential test of stage `j`: the increment of the potential is at most `𝔪^{−.4}`. -/
def potTest (𝔪 : ℝ) (g : GridNodes n) (k : ℕ → ℕ) (j : ℕ) : Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ x, |gridX g (1 / 𝔪) (k (j + 1)) ω x - gridX g (1 / 𝔪) (k j) ω x| ≤ 𝔪 ^ (-(0.4 : ℝ))}

end Run

/-- (16.9) [pa:stage] with the tests of §16.4, for one stage in base `𝔟`, for every rate `p > 0`
and stage lengths at least `L₀^*(p)`: on every past event, a good source with `F ≤ f` at the stage
start fails `srcTest` on an ordinary success with probability at most `p`. -/
def StageEstStmt : Prop :=
  ∀ p : ℝ, 0 < p → ∃ L₀s : ℝ, 1 ≤ L₀s ∧
  ∀ C₁ CY Ab B₀ aρ ab L₀ : ℝ, 1 ≤ C₁ → 1 ≤ CY → 1 ≤ Ab → 31 ≤ B₀ → 19 ≤ aρ → 0 < ab →
    L₀s ≤ L₀ →
  ∃ Cs Ag 𝔪₀ : ℝ, 1 ≤ Cs ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  RunFrame CY Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ),
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  ∀ (kk j : ℕ) (q : GridSpace (Site l) n Ωs → Src l kk) (f : ℝ)
    (Hist : Set (GridSpace (Site l) n Ωs)), 1 ≤ kk → j < N → Measurable[gridPast (k j)] q →
  Real.log 𝔪 ^ (-4 : ℤ) ≤ f → f ≤ 1 / 64 → MeasurableSet[gridPast (k j)] Hist →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let ds : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i => stageDs E 𝔪 𝔟 ρ m g c k ω j i
  (∀ ω ∈ Hist, IsOrthProj (q ω).2 ∧ (q ω).1 * (q ω).2 = (q ω).1 ∧
    srcGram (ds ω 0) (q ω).1 = (q ω).2 ∧ srcF (ds ω 0) (q ω).1 ≤ f ∧
    ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ 𝔪 * ∑ i, v i ^ 2) →
  Return.JointFailureBound (gridMeasure P) (gridPast (k j))
    (Hist ∩ {ω | (∀ i ≤ k (j + 1) - k j, SrcState (ds ω i) C₁ (𝔟 ^ (-ab)) kk) ∧
      ¬ srcTest Cs f (ds ω) (q ω) (k (j + 1) - k j)}) p

/-- The propagation of one prescribed source in base `𝔟`, §16.4 and §24.5 [rg:sources]. The rate
`r₁ > 0` is arbitrary, for stage lengths at least `L₀^*(r₁)`. The ordinary run is a parameter: a
start event, pass events with conditional rejection `≤ r₀`, the state conditions `SrcState` on
every accepted stage and the join conditions `SrcJoinOK` on every reached history. For every `δ`
there is `f_* ∈ (0, δ]` such that a source with `F ≤ f_*` just before the first join gives causal
source tests with conditional rejection `≤ r₀ + r₁`, and after every join a past-measurable source
with `F ≤ f_j`, at most twice the norm and a loss of at most `δk` directions. -/
def SourceRunStmt : Prop :=
  ∀ r₁ : ℝ, 0 < r₁ → ∃ L₀s : ℝ, 1 ≤ L₀s ∧
  ∀ C₁ CY Ab B₀ aρ ab B₁ L₀ δ : ℝ, 1 ≤ C₁ → 1 ≤ CY → 1 ≤ Ab → 31 ≤ B₀ → 19 ≤ aρ → 0 < ab →
    1 ≤ B₁ → L₀s ≤ L₀ → 0 < δ →
  ∃ fs Ag 𝔪₀ : ℝ, 0 < fs ∧ fs ≤ δ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  RunFrame CY Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
  ∀ (κ : Type) (kk : ℕ) (p : Fin kk → Site l) (q₀ : GridSpace (Site l) n Ωs → Src l kk),
  1 ≤ kk → Measurable[gridPast (k 0)] q₀ →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  ∃ (TS : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs))
    (Q : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → GridSpace (Site l) n Ωs → Src l kk),
  TestCausal' TS ∧ SrcCausal Q ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  ∀ (Start : Set (GridSpace (Site l) n Ωs)) (Pass : ℕ → Set (GridSpace (Site l) n Ωs))
    (r₀ dim : ℝ), 0 ≤ r₀ →
  (∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j)) →
  (∀ ω ∈ Start, SrcGood (stagePre' E 𝔪 𝔟 ρ m g c k ω 0) p (B₁ * m.im) fs dim (q₀ ω)) →
  (∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
    SrcJoinOK (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) 𝔟 C₁) →
  (∀ j < N, ∀ ω ∈ stageReached Start Pass (j + 1), ∀ i ≤ k (j + 1) - k j,
    SrcState (stageDs E 𝔪 𝔟 ρ m g c k ω j i) C₁ (𝔟 ^ (-ab)) kk) →
  (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (stageRej Start Pass j) r₀) →
  let Pass' : ℕ → Set (GridSpace (Site l) n Ωs) := fun j => Pass j ∩ TS c j
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (TS c j)) ∧
  (∀ j ≤ N, Measurable[gridPast (k j)] (Q c j)) ∧
  (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (stageRej Start Pass' j)
    (r₀ + r₁)) ∧
  ∀ j ≤ N, ∀ ω ∈ stageReached Start Pass' j,
    SrcGood (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) p (4 * B₁ * m.im) (srcFj 𝔪 fs j) (dim - δ * kk)
      (Q c j ω)

/-- The first proposal, §16.3 up to the join at `s₀`: on the ordinary start event of Proposition 8
[wa:prop] the source event fails with probability at most `r₁` given the seeds, and on it there is
a past-measurable source with Gram the identity, `‖S‖² ≤ C_SY` and `F ≤ f`. -/
def FirstStmt (aE cg Cg : ℝ) : Prop :=
  ∃ CS : ℝ, 1 ≤ CS ∧ ∀ h₀ aμ Ab B₀ aρ Ca Cs Bc L₀ : ℝ, ∀ jmax : ℕ, 0 < h₀ → 0 < aμ → 1 ≤ Ab →
    31 ≤ B₀ → 19 ≤ aρ → 0 < Ca → 0 < Cs → 0 < Bc → 1 ≤ L₀ →
  ∀ δ f r₁ : ℝ, 0 < δ → 0 < f → 0 < r₁ → ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k → |E| ≤ 3 * 𝔟 ^ (-(0.003 : ℝ)) →
  ∀ (root : ℤ × ℤ) (nn h H : ℕ) (D : List (ℤ × ℤ)), IsListFrom root nn h H D →
    ListWin h₀ aμ 𝔪 𝔟 nn h H D.length →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let StartO : Set (GridSpace (Site l) n Ωs) :=
    startEvent' E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) ∩ startPot 𝔪 g (k 0)
  ∃ (StartS : Set (GridSpace (Site l) n Ωs)) (q : GridSpace (Site l) n Ωs → Src l D.length),
    MeasurableSet[gridPast (k 0)] StartS ∧ Measurable[gridPast (k 0)] q ∧
    Return.JointFailureBound (gridMeasure P) (gridPast 0) (StartO ∩ StartSᶜ) r₁ ∧
    ∀ ω ∈ StartO ∩ StartS, SrcGood (startData E 𝔪 ρ m g (k 0) ω) (listSite l D) (CS * m.im) f
      ((1 - δ) * D.length) (q ω)

/-- The bounds (14.2) [wa:ordinary] with the allowances (14.1) of Proposition 8 [wa:prop]. -/
def OrdAt (Bs CP C ϑ 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (d : RespData l) (s : ℝ) : Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let s₀ := dExp * Real.log 𝔟
  Ordinary d d₀ (d₀.β / d₀.m) s m 𝔟 (Real.log 𝔪) (capA (𝔪 / m.im) 𝔟 s₀ s)
    (capB Bs (𝔪 / m.im) 𝔟 s₀ s) CP C (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ))

/-- `b_M = 𝔟^{−a_b}` of §16.4 for `k ≤ 𝔪𝔟^{−a_μ}`: `a_b = min(d/13, a_μ/2)`. -/
def abExp (aμ : ℝ) : ℝ := min (dExp / 13) (aμ / 2)

/-- The conclusion of Proposition 12 [pa:prop] after `𝔪₀`, for one prescribed list. The start
event is the ordinary start event intersected with a source event, the tests of stage `j` are the
ordinary tests of Proposition 8 [wa:prop] intersected with causal source tests, and each stage is
rejected with conditional probability at most `.495` given any past event. On every reached
history the ordinary bounds hold and there is a past-measurable source after each join; at the end
(14.4) [wa:terminal] and (16.2) [pa:goal] hold. -/
def SourceTail (aE cg Cg Ca Bc Bs CP h₀ aμ CS cs Ab : ℝ) (Cm Cv : ℕ → ℝ) (Mo : ℕ)
    (B₀ DS aρ CF Cc aS aEnd bS L₀ Cs : ℝ) (jmax : ℕ) (C ϑ δ Ag 𝔪₀ : ℝ) : Prop :=
  ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
  StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k → |E| ≤ 3 * 𝔟 ^ (-(0.003 : ℝ)) →
  ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
  ∀ (root : ℤ × ℤ) (nn h H : ℕ) (D : List (ℤ × ℤ)), IsListFrom root nn h H D →
    ListWin h₀ aμ 𝔪 𝔟 nn h H D.length →
  ∀ (κ : Type),
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  let Good : RespData l → ℝ → Prop := fun d s =>
    OrdAt Bs CP C ϑ 𝔪 𝔟 l E m d s ∧ SpatialFirst d ↑Fam aS bS (capLen 𝔟 s₀ s) C ∧
    (31 * Λ ≤ s → SpatialLate d aS bS (capLen 𝔟 s₀ s) C ∧ ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ Cm m')
  let GoodPre : RespData l → ℝ → Prop := fun d s =>
    Good d s ∧ SpatialFirst d ↑Fam aEnd bS (capLen 𝔟 s₀ s) C
  let Term : RespData l → Prop := fun d =>
    SpatialEnd d aS bS 1 C ∧ ∀ v' : ℕ, v' ≤ Mo → TerminalEnd d v' (Cv v')
  let StartO : Set (GridSpace (Site l) n Ωs) :=
    startEvent' E 𝔪 𝔟 cg ρ Ca Cs Bc jmax m g (k 0) ∩ startPot 𝔪 g (k 0)
  let GoodSet : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs) :=
    fun c j => {ω |
      (∀ i, k j ≤ i → i ≤ k (j + 1) → (stageRoot' E 𝔪 𝔟 ρ m g c k ω i).isSome ∧
        Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
      (stagePreRoot' E 𝔪 𝔟 ρ m g c k ω (j + 1)).isSome ∧
      GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω (j + 1)) (gridTime g (k (j + 1))) ∧
      (j + 1 = N → Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)))}
  ∃ (StartS : Set (GridSpace (Site l) n Ωs))
    (T TS : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → Set (GridSpace (Site l) n Ωs))
    (Q : StageCorr' l (GridSpace (Site l) n Ωs) κ → ℕ → GridSpace (Site l) n Ωs →
      Src l D.length),
  MeasurableSet[gridPast (k 0)] StartS ∧ TestCausal' T ∧ TestCausal' TS ∧ SrcCausal Q ∧
  Return.JointFailureBound (gridMeasure P) (gridPast 0) (StartO ∩ StartSᶜ) (1 / 1000) ∧
  ∀ c : StageCorr' l (GridSpace (Site l) n Ωs) κ,
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => c.V j ω i)) →
  (∀ j ω, j ≤ N → c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
  (∀ j ω, j ≤ N → CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
  let Start : Set (GridSpace (Site l) n Ωs) := StartO ∩ StartS
  let Pass : ℕ → Set (GridSpace (Site l) n Ωs) := fun j => GoodSet c j ∩ T c j ∩ TS c j
  1 - 2 * 𝔪 ^ (-DS) - 1 / 1000 ≤ (gridMeasure P).real Start ∧
  (∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j)) ∧
  (∀ j < N, MeasurableSet[gridPast (k (j + 1))] (stageRej Start Pass j)) ∧
  (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (stageRej Start Pass j)
    0.495) ∧
  (∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
    (∀ i, k 0 ≤ i → i ≤ k j → Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
    ∀ j' ≤ j, GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j'))) ∧
  (∀ j ≤ N, Measurable[gridPast (k j)] (Q c j)) ∧
  (∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
    SrcGood (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) (listSite l D) (CS * m.im) (srcFj 𝔪 δ j)
      ((1 - δ) * D.length) (Q c j ω)) ∧
  ∀ ω ∈ stageReached Start Pass N, Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)) ∧
    PathWarm.PathSubspace (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)).G (listSite l D)
      ((1 - δ) * D.length) (cs / m.im)

/-- Proposition 12 [pa:prop] over `StageCorr'` in base `𝔟`: `C_S, c_*` first, with the first
constants of Proposition 8 [wa:prop]; then `A_b`; then the constants of Proposition 8; then every
`δ > 0` (the `o(k)` of the dimension), and `A_g, 𝔪₀` last, uniform over the lists. -/
def PropPa (aE cg Cg : ℝ) : Prop :=
  ∃ Ca Bc Bs CP CS cs : ℝ, 0 < Ca ∧ 0 < Bc ∧ 0 < Bs ∧ 0 < CP ∧ 0 < CS ∧ 0 < cs ∧
  ∀ h₀ aμ Ab : ℝ, 0 < h₀ → 0 < aμ → 1 ≤ Ab → ∃ Cm Cv : ℕ → ℝ,
  ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc →
  ∃ aS aEnd bS L₀s : ℝ, 0 < aS ∧ aS < aEnd ∧ 0 < bS ∧ bS < 1 ∧ 1 ≤ L₀s ∧
  ∀ L₀ : ℝ, L₀s ≤ L₀ → ∃ (Cs : ℝ) (jmax : ℕ) (C ϑ : ℝ), 0 < Cs ∧ 0 < C ∧ 0 < ϑ ∧
  ∀ δ : ℝ, 0 < δ → ∃ Ag 𝔪₀ : ℝ,
    SourceTail aE cg Cg Ca Bc Bs CP h₀ aμ CS cs Ab Cm Cv Mo B₀ DS aρ CF Cc aS aEnd bS L₀ Cs jmax
      C ϑ δ Ag 𝔪₀

/-- `I = μF` (16.3) [pa:tests]. -/
theorem srcI_eq (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (hm : d.m ≠ 0) (hk : 1 ≤ kk) :
    srcI d S = kk / d.m * srcF d S := by
  have hk0 : (kk : ℝ) ≠ 0 := by exact_mod_cast (by omega : kk ≠ 0)
  unfold srcI srcF fourth
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : d.mass x = jumpW d x / d.m := by unfold RespData.mass RespData.h jumpW; ring
  unfold srcPhi
  rw [e]
  by_cases hw : jumpW d x = 0
  · simp [hw]
  · field_simp

end Anderson2D.Stage
