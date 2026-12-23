module

public import Anderson2D.Evol.Prop7Final
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Return.CompressedPowers
public import Anderson2D.Return.JointSteps
public import Anderson2D.Return.Compression
public import Anderson2D.Flow.StopRun
public import Anderson2D.Warm.ThreeLines
public import Anderson2D.Grid.Freedman
public import Anderson2D.Stage.Caps

/-!
# The objects of Section 14

Field norms and kernel bounds, the scaled distances, the conjugation weights, rectangles and set
distances, the passive grid and the shifted resolvents of Section 14, the predicate bundles
(14.2)–(14.4) at one state, and the installation (15.1) with the cell objects of Section 15.1.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The field norm `‖f‖_{L^p(c)} = (Σ_x c_x|f_x|^p)^{1/p}` of §14. -/
def fieldNorm (p : ℝ) (c : Site l → ℝ) (f : Site l → ℝ) : ℝ :=
  (∑ x, c x * |f x| ^ p) ^ (1 / p)

/-- `‖M‖_{L^p(c) → L^p(c)} ≤ t` for a real kernel acting on fields. -/
def FieldOpLe (p : ℝ) (c : Site l → ℝ) (M : Matrix (Site l) (Site l) ℝ) (t : ℝ) : Prop :=
  ∀ f : Site l → ℝ, fieldNorm p c (M *ᵥ f) ≤ t * fieldNorm p c f

/-- `‖M‖_{∞ → ∞} ≤ t` for a real kernel acting on fields. -/
def FieldSupLe (M : Matrix (Site l) (Site l) ℝ) (t : ℝ) : Prop :=
  ∀ f : Site l → ℝ, ∀ x, |(M *ᵥ f) x| ≤ t * ⨆ z, |f z|

/-- The field kernel `𝒫_xz = |C_xz|²/(Kc_x)` of §11 as a real matrix. -/
def pKer (d : RespData l) : Matrix (Site l) (Site l) ℝ := of fun x z => d.P x z

/-- The scaled distance `r_xz = ρ_xz/R` of (14.1), `ρ_xz = dist(x,z)/ℓ_s`. -/
def rDist (d : RespData l) (R : ℝ) (x z : Site l) : ℝ := d.rho x z / R

/-- A nonnegative `1`-Lipschitz function for the torus distance (the family `F` of (14.3)). -/
def LipOne (F : Site l → ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧ ∀ x z, |F x - F z| ≤ (torusDist x z : ℝ)

/-- The conjugation `W = exp(σa_*(F/(ℓ_sR))^b)` of (14.3), `ℓ_s = h^{−1/2}`. -/
def expWeight (d : RespData l) (aS bS R σ : ℝ) (F : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun x => ((Real.exp (σ * aS * (F x * Real.sqrt d.h / R) ^ bS) : ℝ) : ℂ)

/-- The rectangle `x₀ + [0, a) × [0, b)` of the torus. -/
def rect (x₀ : Site l) (a b : ℕ) : Finset (Site l) :=
  (Finset.range a ×ˢ Finset.range b).image fun p => x₀ + ((p.1 : ZMod l), (p.2 : ZMod l))

/-- The restriction `1_I` to a set of sites. -/
def restr (I : Finset (Site l)) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun x => if x ∈ I then 1 else 0

/-- The scaled distance `ρ_{xI}` from a site to a set (a minimum; `0` for the empty set). -/
def rhoSet (d : RespData l) (x : Site l) (I : Finset (Site l)) : ℝ :=
  sInf ((fun z => d.rho x z) '' (I : Set (Site l)))

/-- The positive width `β` and the passive grid `ω = 1 + v/β` of §14.2. -/
def passiveWidth (β v : ℝ) : ℝ := 1 + v / β

/-- The shifted resolvent `C^v = R(G⁻¹ − ivI)⁻¹R`, `R = diag √(βy)`, of §14.3. -/
def shiftRes (d : RespData l) (v : ℝ) : Matrix (Site l) (Site l) ℂ :=
  let R : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)
  R * (d.G⁻¹ - (Complex.I * (v : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ * R

/-- `D_s = R_iR_s^{−1}` of §14.3 for the states `d₀` at the stage start and `d` at time `s`. -/
def ratioDiag (d₀ d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun x => ((Real.sqrt (d₀.β * d₀.y x) / Real.sqrt (d.β * d.y x) : ℝ) : ℂ)

/-- `F_s^v = D_sC^vD_s` of §14.3. -/
def fixedShift (d₀ d : RespData l) (v : ℝ) : Matrix (Site l) (Site l) ℂ :=
  ratioDiag d₀ d * shiftRes d v * ratioDiag d₀ d

/-! ### Definitions unit: the predicate bundles (14.2)–(14.4) -/

/-- The bounds (14.2) at one state `d`, with the reference state `d₀`, the
reference constant `c₀`, the time `s`, the free root `m`, the allowances `A, B`, an explicit
vanishing error `Δ` in place of each `o(1)`, the fixed constant `C_P` of `≲` and of the last
bound, and the constant `C` of `≲_*`. -/
def Ordinary (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Λ A B CP C Δ : ℝ) : Prop :=
  (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) ∧
  LoewnerLe ((1 - Δ) • refL d₀.Lap c₀ s) d.Lap ∧ LoewnerLe d.Lap ((1 + Δ) • refL d₀.Lap c₀ s) ∧
  OpNormLe (analyticQ d.G d.β) (𝔟 ^ (-(dExp / 10000))) ∧
  (∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ Δ) ∧
  d.J 0 ≤ B ∧ B ≤ d.m * 𝔟 ^ (-(dExp / 12)) ∧
  OpNormLe d.Vc (C * (1 + Λ) * Real.sqrt (d.J 0 / d.m)) ∧
  MixLe d.mass d.C (A ^ 2) ∧
  (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) ∧
  (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (CP * 𝔟 ^ aExp * A ^ 2)) ∧
  ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
    CP * fieldNorm 1 d.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d.mass f

/-- The distances to sites, `F = dist(x, ·)`. -/
def distFam : Set (Site l → ℝ) := Set.range fun x : Site l => fun z => (torusDist x z : ℝ)

/-- The first line of (14.3) at rate `a_*`, exponent `b`, length factor `R`, for
the family `𝓕` of functions `F`: `sup_x Σ_z e^{a_*r_xz^b}𝒫_xz ≤ C` and `‖WωC_ωW^{−1}‖ ≤ C` for
every `ω ≥ 1`, sign and `F ∈ 𝓕`. -/
def SpatialFirst (d : RespData l) (Fam : Set (Site l → ℝ)) (aS bS R C : ℝ) : Prop :=
  (∀ x, ∑ z, Real.exp (aS * rDist d R x z ^ bS) * d.P x z ≤ C) ∧
  ∀ w : ℝ, 1 ≤ w → ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    OpNormLe (expWeight d aS bS R σ F * ((w : ℂ) • passiveC d.C w) * expWeight d aS bS R (-σ) F) C

/-- The second line of (14.3): `sup_x ∫ e^{a_*r_xz^b}D_xz² dc_z ≤ C`. -/
def SpatialLate (d : RespData l) (aS bS R C : ℝ) : Prop :=
  ∀ x, ∑ z, d.mass z * Real.exp (aS * rDist d R x z ^ bS) * d.D x z ^ 2 ≤ C

/-- The third line of (14.3): `‖[e^{a_*r_{·I}^b}]C1_I‖_mix ≤ C` on rectangles of
sides at most `ℓ_s`. -/
def SpatialEnd (d : RespData l) (aS bS R C : ℝ) : Prop :=
  ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h → (b : ℝ) ≤ 1 / Real.sqrt d.h →
    MixLe d.mass
      (diagonal (fun x => ((Real.exp (aS * (rhoSet d x (rect x₀ a b) / R) ^ bS) : ℝ) : ℂ))
      * d.C * restr (rect x₀ a b)) C

/-- The second line of (14.4) at order `v'`: `‖C‖_mix ≤ C'` and
`‖[(1 + ρ_{·I})^{v'}]C1_I‖_mix ≤ C'` on rectangles of sides at most `ℓ_s`. -/
def TerminalEnd (d : RespData l) (v' : ℕ) (C' : ℝ) : Prop :=
  MixLe d.mass d.C C' ∧
  ∀ (x₀ : Site l) (a b : ℕ), (a : ℝ) ≤ 1 / Real.sqrt d.h → (b : ℝ) ≤ 1 / Real.sqrt d.h →
    MixLe d.mass (diagonal (fun x => (((1 + rhoSet d x (rect x₀ a b)) ^ v' : ℝ) : ℂ))
      * d.C * restr (rect x₀ a b)) C'

/-! ### Definitions unit: the installation (15.1) -/

section Install

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real symmetric matrix of operator norm at most `δ`. -/
def SymOpLe (Φ : Matrix ι ι ℝ) (δ : ℝ) : Prop :=
  Φ.IsSymm ∧ ∀ v : ι → ℝ, ∑ x, (Φ *ᵥ v) x ^ 2 ≤ δ ^ 2 * ∑ x, v x ^ 2

/-- The installation (15.1): `E = V^{−1/2}ΦV^{−1/2}` with `Φ` real symmetric and
`‖Φ‖ ≤ δ`. -/
def Installed (V Φ E : Matrix ι ι ℝ) (δ : ℝ) : Prop := SymOpLe Φ δ ∧ E = install V Φ

/-- The metric dominates the copy under consideration: `V ⪰ R^{−1}ZR^{−1}`, `R = diag r`. -/
def OwnCopyLe (V Z : Matrix ι ι ℝ) (r : ι → ℝ) : Prop :=
  (V - cellMetric (fun _ : Unit => r) (fun _ => Z)).PosSemidef

end Install

/-- The restriction of a matrix to the block of the cell `i`, zero elsewhere. -/
def cellBlock {κ : Type*} (cell : Site l → κ) (i : κ) (X : Matrix (Site l) (Site l) ℝ) :
    Matrix (Site l) (Site l) ℝ := by
  classical
  exact of fun x z => if cell x = i ∧ cell z = i then X x z else 0

/-- `L = Re C⁻¹` of §15.1, so that `C⁻¹ = L − i`. -/
def realL (d : RespData l) : Matrix (Site l) (Site l) ℝ := of fun x z => (d.C⁻¹ x z).re

/-- `Z_i = (π_i|C|^{.98}π_i^*)^{3/4}` of §15.1 on the block of the cell `i`. -/
def cellZ {κ : Type*} (d : RespData l) (cell : Site l → κ) (i : κ) : Matrix (Site l) (Site l) ℝ :=
  cfc (fun t : ℝ => t ^ (3 / 4 : ℝ)) (cellBlock cell i (dpow 0.98 (realL d)))

end Anderson2D.Stage
