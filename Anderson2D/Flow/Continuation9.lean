module

public import Anderson2D.Flow.ContinuationTheorem
public import Anderson2D.Flow.RunSpatial

/-!
# The continuation theorem of §9.1.2

The continuation theorem of §9.1.2 [flow:continue] along the run in the quantifier order of
§9.1.6, with the
comparison facts of §9.1.2–§9.1.3 along the run proved.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

open Anderson2D.Spatial

/-- The continuation theorem of §9.1.2 [flow:continue] at run level, in the quantifier order of
§9.1.6,
for a base matrix `H₀ + diag Z` with `H₀` a real symmetric function of the history at `k₀` and
`‖H₀‖ ≤ V^{a_H}`, final time `s_n ≤ p`: from an entrance at node `k₀` the frozen process stays
alive, in the root domain and in `ContGood` at every node up to `n_T`, outside conditional
probability `V^{−D₀}`. -/
theorem flow_continuation' (qin εi Kf Cm ym ρ₀ b B Bw κm κp aH : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) (hq : 0 ≤ qin ∧ qin < 1) (hεi : 0 ≤ εi) (hKf : 1 ≤ Kf) (hym : 0 < ym)
    (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) (hb : 0 < b ∧ b ≤ B) (hBw : 0 < Bw) (hκ : 0 < κm ∧ κm ≤ κp)
    (hlow : 0 ∈ low ∧ 60 ∈ low ∧ ∀ j ∈ low, j = 0 ∨ 60 ≤ j) (D0 : ℝ) (hD0 : 0 < D0)
    (kmin : ℕ) :
    ∃ q J KV K40 : ℝ, qin < q ∧ q < 1 ∧ ∃ bf Bf mlo mhi : ℝ, 0 < bf ∧ bf ≤ Bf ∧
      0 < mlo ∧ mlo ≤ mhi ∧ ∃ Klow : ℕ → ℝ, ∃ k : ℕ, kmin ≤ k ∧ 600 ≤ k ∧ (∀ j ∈ low, j < k) ∧
      ∀ Ck : ℝ, ∃ Ac Chigh C Cs ηin : ℝ, 1 ≤ Ac ∧ 0 < Chigh ∧ 0 < Cs ∧ 0 < ηin ∧
      ∀ ef : ℝ, 0 < ef → ∃ ei cvol : ℝ, 0 < ei ∧ ei ≤ ef / 2 ∧ 0 < cvol ∧
      ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (E γ : ℝ) (g : GridNodes n)
      (Ng x : ℝ) (k₀ nT : ℕ) (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (i T : ℝ) (m : ℂ)
      (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l) (A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l γ g Ng x N0 AF D0 → |E| ≤ 4 → Window l Bw ηin (1 / γ) i T →
      pVol l ≤ cvol / γ → gridTime g k₀ = i → gridTime g (k₀ + nT) = T → k₀ + nT ≤ n →
      gridTime g n ≤ pVol l →
      (∀ j, (Gs j).Comparable κm κp (Spatial.ellAt (1 / γ) (gridTime g (k₀ + j)))) →
      Measurable[gridPast k₀] z₀ → Measurable[gridPast k₀] H0 →
      (∀ ω, BaseMat (H0 ω) aH ((l : ℝ) ^ 2)) → MeasurableSet[gridPast k₀] A →
      (∀ ω ∈ A, (z₀ ω, i) ∈ rootDomain' (H0 ω) E γ ∧
        EntranceLow (stateData' (H0 ω) E γ (z₀ ω, i)) i qin εi Kf Cm ym m ρ₀ ei b B κm κp G low
          K ∧
        EntranceHigh (stateData' (H0 ω) E γ (z₀ ω, i)) k Ck G) →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ nT,
        ¬ ((frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g)
              x k₀ z₀ ω j).1 = true ∧
          ((frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac KV K40 ((l : ℝ) ^ 2) 40 g)
              x k₀ z₀ ω j).2, gridTime g (k₀ + j)) ∈ rootDomain' (H0 ω) E γ ∧
          ContGood (stateData' (H0 ω) E γ ((frozenSeq g γ (respGuardSet' (H0 ω) E γ q J Ac
              KV K40 ((l : ℝ) ^ 2) 40 g) x k₀ z₀ ω j).2, gridTime g (k₀ + j)))
            q m ρ₀ ef bf Bf mlo mhi (Gs j) low Klow k Chigh
            (fieldEnv C εi i Cs (pVol l) (1 / γ) (gridTime g (k₀ + j) - i)))} D0 :=
  flow_continuation_of'' qin εi Kf Cm ym ρ₀ b B Bw κm κp aH low K hq hεi hKf hym hρ hb hBw hκ
    hlow D0 hD0 kmin
    (run_form qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K hym hκ hρ hb ⟨hlow.1, hlow.2.1⟩)
    (run_emp qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K hρ)
    (run_mass qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K)
    (run_cells qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K hym hκ hρ)
    (run_gap qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K hq.1)
    (run_compact qin εi Kf Cm ym ρ₀ b B κm κp aH (1 / 2) 2 low K hym hκ hρ hb
      ⟨hlow.1, hlow.2.1⟩)
    (run_shell qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K hym hκ hρ hb ⟨hlow.1, hlow.2.1⟩)
    (run_window qin εi Kf Cm ym ρ₀ b B κm κp aH κm κp low K hq.1)

end Anderson2D.Flow
