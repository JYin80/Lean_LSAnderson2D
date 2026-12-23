module

public import Anderson2D.Return.JumpDefs
public import Anderson2D.Stage.Caps
public import Anderson2D.Stage.Window
public import Anderson2D.Evol.Reference

/-!
# Jump predicates with sign clauses

The first lines of (15.3) [co:active] and (15.5) [co:weighted] with nonnegative bounds of the
operator norms, and their implications to the predicates without sign clauses.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- (15.3) [co:active], lines 2–3: `max|G⁺ − G| + ‖Q⁺ − Q‖ ≤ ξ`, and
`‖𝒬⁺ − 𝒬‖_{p→p} + ‖𝒫⁺ − 𝒫‖_{p→p} ≤ ξ` on `L^p(c)` for `p = 2, ∞`. Each sum of two norms is
written with two bounds `t₁ + t₂ ≤ ξ`; the bound `t₂` of `‖Q⁺ − Q‖` is nonnegative. -/
def JumpActiveKer' (d d' : RespData l) (ξ : ℝ) : Prop :=
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧ 0 ≤ t₂ ∧ (∀ x z, ‖d'.G x z - d.G x z‖ ≤ t₁) ∧
    OpNormLe (analyticQ d'.G d'.β - analyticQ d.G d.β) t₂) ∧
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧ CFieldOpLe 2 d.mass (d'.Qd - d.Qd) t₁ ∧
    FieldOpLe 2 d.mass (pKer d' - pKer d) t₂) ∧
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧ CFieldSupLe (d'.Qd - d.Qd) t₁ ∧
    FieldSupLe (pKer d' - pKer d) t₂)

/-- (15.3) [co:active], lines 2–4: the lines 2–3 of `JumpActiveKer'` and the form order
`(1 − ξ)ℒ ⪯ ℒ⁺ ⪯ (1 + ξ)ℒ`. -/
def JumpActive' (d d' : RespData l) (ξ : ℝ) : Prop :=
  JumpActiveKer' d d' ξ ∧ LoewnerLe ((1 - ξ) • d.Lap) d'.Lap ∧ LoewnerLe d'.Lap ((1 + ξ) • d.Lap)

/-- (15.5) [co:weighted] for the coefficient `q`, exponent `b`, length factor `R`, with the weights
`c`: `‖Wω(C⁺_ω − C_ω)W⁻¹‖ + sup_x‖w_x(Y⁺_x − Y_x)‖₂ ≤ ξ` with a nonnegative bound of the operator
norm, `sup_x‖w_x(Y⁺_x − Y_x)‖_{4,c} ≤ ξA`, and
`‖C⁺ − C‖_{mix,c} + sup_I‖w_I(C⁺ − C)1_I‖_{mix,c} ≤ ξA²` over nonempty `I`. -/
def JumpWeighted' (c : Site l → ℝ) (d d' : RespData l) (ξ A q bS R : ℝ) : Prop :=
  (∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ ∧ 0 ≤ t₁ ∧
    (∀ w : ℝ, 1 ≤ w → ∀ F : Site l → ℝ, LipOne F → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      OpNormLe (expWeight d q bS R σ F * ((w : ℂ) • (passiveC d'.C w - passiveC d.C w)) *
        expWeight d q bS R (-σ) F) t₁) ∧
    ∀ x, wNorm 2 c (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) ≤ t₂) ∧
  (∀ x, wNorm 4 c (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) ≤ ξ * A) ∧
  ∃ t₁ t₂ : ℝ, t₁ + t₂ ≤ ξ * A ^ 2 ∧ MixLe c (d'.C - d.C) t₁ ∧
    ∀ I : Finset (Site l), I.Nonempty →
      MixLe c (setWeight d q bS R I * (d'.C - d.C) * restr I) t₂

/-- `JumpActive'` implies `JumpActive` at the same `ξ`. -/
theorem jumpActive'_jumpActive {d d' : RespData l} {ξ : ℝ} (h : JumpActive' d d' ξ) :
    JumpActive d d' ξ := by
  obtain ⟨⟨⟨t₁, t₂, hs, -, hG, hQ⟩, k₂, k₃⟩, L₁, L₂⟩ := h
  exact ⟨⟨t₁, t₂, hs, hG, hQ⟩, k₂, k₃, L₁, L₂⟩

end Anderson2D.Stage
