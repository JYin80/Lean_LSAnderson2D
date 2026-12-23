module

public import Anderson2D.Flow.Entrance
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Objects of the sources of the continuation

The rescaled resolvent, the commutator derivatives and their sources, the source functionals
`R_s`, `B_s`, the regularizer `κ_s`, the Lipschitz weights, the source and sphere bounds,
the block comparison and the span of a frame (§9.1.7–9.1.11).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-- `G' = G/γ = 𝔪G`. -/
def gPr (d : RespData l) : Matrix (Site l) (Site l) ℂ := (d.m : ℂ) • d.G

/-- `∂A = [[w], A]`. -/
def commW (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) : Matrix (Site l) (Site l) ℂ :=
  diagonal (fun x => (w x : ℂ)) * M - M * diagonal (fun x => (w x : ℂ))

/-- `G'_j = ∂^jG'`, direct (`rev = false`) or reverse orientation (the
commutator taken after the adjoint). -/
def gj (d : RespData l) (w : Site l → ℝ) (j : ℕ) (rev : Bool) : Matrix (Site l) (Site l) ℂ :=
  (commW w)^[j] (if rev then (gPr d)ᴴ else gPr d)

/-- `z_j(ξ) = R₀G'_jξ`, `R₀ = diag √(hy)`. -/
def zj (d : RespData l) (w : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) : Site l → ℂ :=
  fun x => (Real.sqrt (d.h * d.y x) : ℂ) * (gj d w j rev *ᵥ ξ) x

/-- `R_s(ξ) = ξ*Im(G')ξ`. -/
def srcR (d : RespData l) (ξ : Site l → ℂ) : ℝ := (star ξ ⬝ᵥ (gPr d *ᵥ ξ)).im

/-- `B_s(ξ) = R_s(ξ) + κ‖ξ‖₂²`. -/
def srcB (d : RespData l) (κ : ℝ) (ξ : Site l → ℂ) : ℝ := srcR d ξ + κ * ∑ a, ‖ξ a‖ ^ 2

/-- The regularizer `κ_s = e^{C_κ(1+s_r)}e^{−(s−s_r)/100}` of. -/
def kappaReg (Cκ sr s : ℝ) : ℝ := Real.exp (Cκ * (1 + sr)) * Real.exp (-(s - sr) / 100)

/-- `φ` is 1-Lipschitz in graph distance. -/
def IsLip (φ : Site l → ℝ) : Prop := ∀ x y, |φ x - φ y| ≤ torusDist x y

/-- The coordinate `w_s = √h_s φ`. -/
def lipW (d : RespData l) (φ : Site l → ℝ) : Site l → ℝ := fun x => Real.sqrt d.h * φ x

/-- (9.12) at one state for the space `V`, both orientations of the output. -/
def SourceBounds (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (m₀ : ℕ) (Cj : ℕ → ℝ)
    (V : Submodule ℂ (Site l → ℂ)) : Prop :=
  ∀ ξ ∈ V, ∀ rev : Bool,
    (∀ j ≤ m₀, Real.sqrt (sqSum (zj d (lipW d φ) j rev ξ)) +
      wNorm 4 d.mass (zj d (lipW d φ) j rev ξ)
      ≤ Cj j * Real.sqrt (srcB d κ ξ)) ∧
    ∀ η ∈ V, ∀ j, 1 ≤ j → j ≤ m₀ →
      ‖star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)‖ ≤ Cj j * Real.sqrt (srcB d κ η * srcB d κ ξ)

/-- The right side of (9.13) at `S`. -/
def pairEnv (C i m S p : ℝ) : ℝ :=
  Real.exp (C * (1 + i + Real.log m + Real.sqrt ((1 + S - i) * p / m) + (1 + S - i) / Real.sqrt m))

/-- `N_j/B`. -/
def normN (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) : ℝ :=
  sqSum (zj d (lipW d φ) j rev ξ) / srcB d κ ξ

/-- `F_j/B²` with `F_j = ‖z_j‖_{4,c}⁴`. -/
def normF (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (ξ : Site l → ℂ) : ℝ :=
  wNorm 4 d.mass (zj d (lipW d φ) j rev ξ) ^ 4 / srcB d κ ξ ^ 2

/-- `A_j/B_{η,ξ}` with `A_j = η*G'_jξ`. -/
def normA (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (j : ℕ) (rev : Bool) (η ξ : Site l → ℂ) : ℂ :=
  (star η ⬝ᵥ (gj d (lipW d φ) j rev *ᵥ ξ)) / (Real.sqrt (srcB d κ η * srcB d κ ξ) : ℂ)

/-- The provisional and full-sphere tests of §9.1.9–§9.1.10 [sc-A17-9, sc-A17-10] on `V`:
`N_j/B ≤ H^N_j` (`j ≥ 1`), `F_j/B² ≤ H^F_j`, and both components of `A_j/B_{η,ξ}` within
`±H^A_j` (`j ≥ 1`), in both orientations. -/
def SphereTests (d : RespData l) (κ : ℝ) (φ : Site l → ℝ) (m₀ : ℕ) (HN HF HA : ℕ → ℝ)
    (V : Submodule ℂ (Site l → ℂ)) : Prop :=
  ∀ ξ ∈ V, ξ ≠ 0 → ∀ rev : Bool, ∀ j ≤ m₀,
    (1 ≤ j → normN d κ φ j rev ξ ≤ HN j) ∧ normF d κ φ j rev ξ ≤ HF j ∧
    ∀ η ∈ V, η ≠ 0 → 1 ≤ j →
      |(normA d κ φ j rev η ξ).re| ≤ HA j ∧ |(normA d κ φ j rev η ξ).im| ≤ HA j

/-- The metric stop of §9.1.10: `B_s ∈ [B_{r'}/2, 2B_{r'}]` on `V`. -/
def BlockComp (dr ds : RespData l) (κr κs : ℝ) (V : Submodule ℂ (Site l → ℂ)) : Prop :=
  ∀ ξ ∈ V, srcB dr κr ξ / 2 ≤ srcB ds κs ξ ∧ srcB ds κs ξ ≤ 2 * srcB dr κr ξ

/-- The space spanned by a frame of `dim` vectors. -/
def spanOf {dim : ℕ} (fr : Fin dim → Site l → ℂ) : Submodule ℂ (Site l → ℂ) :=
  Submodule.span ℂ (Set.range fr)

end Anderson2D.Flow
