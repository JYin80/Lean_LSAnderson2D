module

public import AndersonEdge.Removal.Basic

/-!
# The hypotheses of the abstract Proposition 29

The hypotheses of §§54–56 on a removal experiment. The side `N` is the side of the torus of contact
positions, and the energy is `N⁻² E Σ d_i` in the same unit.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Transmission Anderson2D.Variation

/-- The hypotheses of the abstract form of Proposition 29 [pr:decay] at size `K`, with `T = C_T K`:
(44.3)–(44.5) [eq:A4], [eq:A5], [eq:A6] with the constants `Cin`, `Cbox`, `Cst`, and the angular
input (54.2) [eq:C1] with factor `K^{-401}`, threshold `K^{401}` and additive error `N^{-2}`. -/
structure Removal.Inputs (e : Removal) (χ : ℝ → ℝ) (Cin Cbox Cst CT CN K : ℝ) : Prop where
  /-- The cutoff is `χ`. -/
  chi : e.χ = χ
  /-- Mass, measurability, symmetry, strengths and positive scales. -/
  regular : e.IsRegular
  /-- The residual fraction is positive and at most `e^{-2T}`. -/
  clock : 0 < e.τ ∧ e.τ ≤ Real.exp (-(2 * (CT * K)))
  /-- The side is `e^{C_N K}` up to a factor `2`. -/
  side : Real.exp (CN * K) ≤ e.N ∧ (e.N : ℝ) ≤ 2 * Real.exp (CN * K)
  /-- The first half of (44.4) [eq:A5]. -/
  start : e.energy 0 ≤ Cin * K
  /-- The second half of (44.4) [eq:A5], averaged over the squares. -/
  box : ∃ l₀ : ℕ, 1 ≤ l₀ ∧ (l₀ : ℝ) ≤ Real.exp (2 * K) ∧
    ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w,
      max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤ K ^ (-500 : ℝ)
  /-- (44.3) [eq:A4]. -/
  fourth : ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy (e.initial w) ∂e.law ≤ Real.exp (2 * K)
  /-- (44.5) [eq:A6]. -/
  terminal : ((e.N : ℝ) ^ 2)⁻¹ * e.mean (fun w A y => ∑ i, scatAlpha (e.state w A y) i) (CT * K) ≤
    Cst * Real.exp (-(CT * K) + 2 * K)
  /-- The angular input at every deterministic time. -/
  angular : ∀ s ∈ Set.Icc 0 (CT * K), e.mean (fun w A y => ∑ i, (‖e.copyMean w A y i‖ +
      if e.Astar * ‖e.resolvent w A y i i‖ ≤ K ^ (401 : ℝ) then 1 else 0) *
        siteEnergy (e.state w A y) i) s ≤
    K ^ (-401 : ℝ) * e.mean (fun w A y => transEnergy (e.state w A y)) s + (e.N : ℝ) ^ (-2 : ℝ)

end AndersonEdge
