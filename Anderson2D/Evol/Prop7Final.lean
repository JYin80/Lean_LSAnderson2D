module

public import Anderson2D.Evol.Prop7
public import Anderson2D.Evol.LowRatio

/-!
# Proposition 7 on the grid, unconditionally

The output of the late phase with the low ratio discharged: `cl_out_of_lowRatio` applied to
`cl_lowRatio`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

/-- Proposition 7 on the grid: for the window exponent and the free gap constants there
are absolute `C_a`, `B_*`; for every `C_L ≥ 4`, `D_* > 0`, base exponent `A_b ≥ 1` and
`a_ρ ≥ 19` there are `C_*`, `A_g`, `𝔪₀` such that for `𝔪 ≥ 𝔪₀`, a base `0 < 𝔟 ≤ 2𝔪` with
`𝔪 ≤ 𝔟^{A_b}`, the window, the free root, the free gap data at every size in `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪`, and
every grid with final time at most `d₀ log 𝔟` and mesh `≤ V^{−A_g}`, the successful history has
probability at least `1 − 𝔪^{−D_*}`. -/
theorem cl_out' (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ Ca Bs : ℝ, 0 < Ca ∧ 0 < Bs ∧
    ∀ CL DS Ab aρ : ℝ, 4 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    1 - 𝔪 ^ (-DS) ≤ (gridMeasure P).real
      (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g) :=
  cl_out_of_lowRatio aE cg Cg haE hcg hCg (cl_lowRatio aE cg Cg haE hcg hCg)

end Anderson2D.Evol
