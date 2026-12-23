module

public import Anderson2D.SiteTest.Improve
public import Anderson2D.SiteTest.GlobalSmoothing
public import Anderson2D.Flow.LowMoments
public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.DerivCaps
public import Anderson2D.Flow.FieldEnvelope
public import Anderson2D.Flow.RootAlong
public import Anderson2D.Flow.Compactness
public import Anderson2D.Flow.RowDrift
public import Anderson2D.Spatial.Action
public import Anderson2D.Spatial.Shell
public import Anderson2D.Spatial.Endpoint
public import Anderson2D.Flow.RunHypCaps

/-!
# The run hypotheses of the continuation

The comparison facts of §9.1.2–§9.1.3 along the run as hypotheses (with the geometric entrance
error, the widened comparability window and the root domain at the entrance), the band test of
the cell masses and its measurability, the cell masses of row M1, the mass cap from the cells,
the caps of `𝓛` and of `Q` along a grid, and the node, size and row facts used along the run.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm

noncomputable section

namespace Anderson2D.Flow

/-! ## The comparison facts along the run (§9.1.2–§9.1.3) as hypotheses -/

/-- The context of the comparison facts along the run (§9.1.2, §9.1.3): the grid sizes,
`|E| ≤ 4`, a base with `‖H₀‖ ≤ V^{a_H}`, `p ≤ c_vol𝔪`, start time `i ≥ 0`, all nodes before `p`,
`ℓ ≤ L` up to the stop, the stop, alive before it, the grids `Gs` comparable with `(κ'₋, κ'₊)`,
the low entrance data (items 1–2 of §9.1.2) on `A`, and (6.1) with tolerance `η_st` between the
nodes before the stop. -/
def ContRun (qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (l : ℕ)
    [NeZero l] (r : Run l n Ωs) (Ng N0 AF D cvol i : ℝ) (m : ℂ) (G : Spatial.CellGrid l)
    (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
    (A : Set (GridSpace (Site l) n Ωs)) : Prop :=
  GridSizes l r.γ r.g Ng r.x N0 AF D ∧ |r.E| ≤ 4 ∧ r.BaseOK ∧
    (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) ∧ pVol l ≤ cvol / r.γ ∧ r.t 0 = i ∧ 0 ≤ i ∧
    gridTime r.g n ≤ pVol l ∧ Measurable[gridPast r.k₀] r.z₀ ∧
    MeasurableSet[gridPast r.k₀] A ∧ r.IsStop τ ∧ r.AliveBefore τ ∧
    (∀ ω, ∀ j ≤ τ ω, Spatial.ellAt (1 / r.γ) (r.t j) ≤ l) ∧
    (∀ j, (Gs j).Comparable κm' κp' (Spatial.ellAt (1 / r.γ) (r.t j))) ∧
    (∀ ω ∈ A, EntranceLow (r.dat ω 0) i qin εi Kf Cm ym m ρ₀ ei b B κm κp G low K) ∧
    ∀ ω j, j < τ ω → ∀ j' ≤ j, MassPair (r.dat ω j') (r.dat ω j) (r.t j') (r.t j) ηst

/-- (9.1) along the run: constants `b_f ≤ B_f` from the low entrance data, then for every guard
`⟨q, J, 𝒜, K_V, K₄₀⟩`, tolerance `η_st ≤ 1/8` and `D`, outside conditional probability `V^{−D}`
the form bounds hold on the grids `Gs` at every alive node `≤ τ`. -/
def RunForm (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∃ bf Bf : ℝ, 0 < bf ∧ bf ≤ Bf ∧ ∀ q J Ac KV K40 ηst D : ℝ, 0 < ηst → ηst ≤ 1 / 8 → 0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G Gs
        τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ FormBounds (r.dat ω j) (Gs j) bf Bf} D

/-- (9.2) along the run with the final tolerance `e_f` (and the entrance tolerance
`e_i ≤ e_f/2`): `c_vol` after `e_f`; outside conditional probability `V^{−D}` the empirical bound
holds at every alive node `≤ τ`. -/
def RunEmp (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∀ q J Ac KV K40 ηst D ef : ℝ, 0 < ηst → ηst ≤ 1 / 8 → 0 < D → 0 < ef →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ → ei ≤ ef / 2 →
      ContRun qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G Gs
        τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ EmpErr (r.dat ω j) m ρ₀ ef} D

/-- (9.7) along the run at accuracy `1/24`: `C_ε` and `R_*(·)` from the low entrance data
only; outside conditional probability `V^{−D}` the compactness holds on the grids `Gs` at every
alive node `≤ τ`, for every `ω' > 0`. -/
def RunCompact (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∃ Cε : ℝ, ∃ Rst : ℝ → ℝ, 0 < Cε ∧ (∀ w, 1 ≤ Rst w) ∧ ∀ q J Ac KV K40 ηst D : ℝ, 0 < ηst →
    ηst ≤ 1 / 8 → 0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G Gs
        τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ w : ℝ, 0 < w → Compact (r.dat ω j) (Gs j) (1 / 24) Cε w (Rst w)} D

/-! ## Node times and size conditions -/

/-- Node times are nonnegative. -/
theorem chain_time_nonneg {n : ℕ} (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  unfold gridTime
  rw [← g.time_zero]
  exact g.strictMono.monotone (Fin.zero_le _)

/-- Node times increase. -/
theorem chain_time_mono {n : ℕ} (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The size conditions at a larger `D'` and a smaller `N₀` when `D, D' ≤ A_F + 2`. -/
theorem chain_sizes {l : ℕ} [NeZero l] {n : ℕ} {γ : ℝ} {g : GridNodes n} {Ng x N0 N AF D : ℝ}
    (h : GridSizes l γ g Ng x N0 AF D) (hN : N ≤ Ng) (hD : D ≤ AF + 2) (D' : ℝ)
    (hD' : D' ≤ AF + 2) : GridSizes l γ g Ng x N AF D' := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, hN, h5, h6, h7, ?_, h9⟩
  rwa [max_eq_right (by linarith : D' + 2 ≤ AF + 4), ← max_eq_right (by linarith : D + 2 ≤ AF + 4)]

end Anderson2D.Flow

namespace Anderson2D.Flow

open Anderson2D.Spatial

/-! ## The run hypotheses with the geometric entrance error, and the node lemmas -/

/-- The lower end `min(κ₋, 1/4)` of the widened comparability window of §9.1.2. -/
def kapW (κm : ℝ) : ℝ := min κm (1 / 4)

/-- The upper end `max(κ₊, 4)` of the widened comparability window of §9.1.2. -/
def kapE (κp : ℝ) : ℝ := max κp 4

/-- The geometric error `e_geo = y₋κ″₋/(2(κ″₊ + 1))` of row M1 at `κ″ = (κ′₋/2, 2κ′₊)`: an
empirical bound (9.2) with error at most `e_geo` bounds the cell masses (§9.1.2 item 1). -/
def egeo (ym κm κp : ℝ) : ℝ := ym * (kapW κm / 2) / (2 * (2 * kapE κp + 1))

/-- The lower cell mass `m₋ = y₋²κ″₋²/4` of row M1. -/
def mloM1 (ym κm : ℝ) : ℝ := ym ^ 2 * (kapW κm / 2) ^ 2 / 4

/-- The upper cell mass `m₊ = (|C_m|κ″₊ + y₋κ″₋/2)²` of row M1. -/
def mhiM1 (ym Cm κm κp : ℝ) : ℝ := (|Cm| * (2 * kapE κp) + ym * (kapW κm / 2) / 2) ^ 2

/-- The context of the comparison facts along the run (§9.1.2, §9.1.3) as `ContRun`, with the
entrance error at most `e_geo/2` (row M1), the comparability window of the grids inside
`κ′ = (min(κ₋, 1/4), max(κ₊, 4))`, and the root domain at the entrance on `A`. -/
def ContRun' (qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst : ℝ) (low : Finset ℕ)
    (K : ℕ → ℝ) {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (l : ℕ)
    [NeZero l] (r : Run l n Ωs) (Ng N0 AF D cvol i : ℝ) (m : ℂ) (G : Spatial.CellGrid l)
    (Gs : ℕ → Spatial.CellGrid l) (τ : GridSpace (Site l) n Ωs → ℕ)
    (A : Set (GridSpace (Site l) n Ωs)) : Prop :=
  ContRun qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G Gs τ
      A ∧
    ei ≤ egeo ym κm κp / 2 ∧ kapW κm ≤ κm' ∧ κm' ≤ κp' ∧ κp' ≤ kapE κp ∧
    ∀ ω ∈ A, (r.z₀ ω, i) ∈ rootDomain' (r.H0 ω) r.E r.γ

/-- (9.1) along the run: `b_f ≤ B_f` from the low entrance data; for every guard with
`0 < q < 1`, `J, 𝒜 ≥ 1`, tolerance `η_st ≤ 1/8` and `D`, outside conditional probability
`V^{−D}` the form bounds hold at every alive node `≤ τ` on every grid comparable there. -/
def RunForm' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∃ bf Bf : ℝ, 0 < bf ∧ bf ≤ Bf ∧ ∀ q J Ac KV K40 ηst D : ℝ, 0 < q → q < 1 → 1 ≤ J →
    1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 → 0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ G' : Spatial.CellGrid l, G'.Comparable κm' κp' (ellOf (r.dat ω j)) →
          FormBounds (r.dat ω j) G' bf Bf} D

/-- (9.2) along the run with the final tolerance `e_f` (entrance tolerance `e_i ≤ e_f/2`). -/
def RunEmp' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∀ q J Ac KV K40 ηst D ef : ℝ, 0 < q → q < 1 → 1 ≤ J → 1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 →
    0 < D → 0 < ef →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ → ei ≤ ef / 2 →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ EmpErr (r.dat ω j) m ρ₀ ef} D

/-- (6.1) along the run at half the stop tolerance, against every earlier node. -/
def RunMass' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∀ q J Ac KV K40 ηst D : ℝ, 0 < q → q < 1 → 1 ≤ J → 1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 →
    0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ j' ≤ j, MassPair (r.dat ω j') (r.dat ω j) (r.t j') (r.t j) (ηst / 2)} D

/-- The cell masses along the run (§9.1.2 item 1, row M1): `m₋ ≤ m₊` from the low entrance
data; every cell of every grid comparable at an alive node `≤ τ` has mass in `[m₋, m₊]`. -/
def RunCells' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∃ mlo mhi : ℝ, 0 < mlo ∧ mlo ≤ mhi ∧ ∀ q J Ac KV K40 ηst D : ℝ, 0 < q → q < 1 → 1 ≤ J →
    1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 → 0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ G' : Spatial.CellGrid l, G'.Comparable κm' κp' (ellOf (r.dat ω j)) → ∀ I,
          mlo ≤ G'.cellMass (r.dat ω j).mass I ∧ G'.cellMass (r.dat ω j).mass I ≤ mhi} D

/-- The gap along the run ((6.23) line 2) at `(q + max(q_in, q²))/2`. -/
def RunGap' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∀ q J Ac KV K40 ηst D : ℝ, qin < q → q < 1 → 1 ≤ J → 1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 →
    0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β) ((q + max qin (q ^ 2)) / 2)} D

/-- (9.7) along the run at accuracy `1/24` on a finite list `W` of accuracies: `C_ε` and
`R_*(·)` from the low entrance data only, `W` before `c_vol`; outside conditional probability
`V^{−D}` the compactness holds on the grids `Gs` at every alive node `≤ τ` and every `w ∈ W`. -/
def RunCompact' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∃ Cε : ℝ, ∃ Rst : ℝ → ℝ, 0 < Cε ∧ (∀ w, 1 ≤ Rst w) ∧ ∀ q J Ac KV K40 ηst D : ℝ, 0 < q →
    q < 1 → 1 ≤ J → 1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 → 0 < D → ∀ W : Finset ℝ,
    (∀ w ∈ W, 0 < w) →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ w ∈ W, Compact (r.dat ω j) (Gs j) (1 / 24) Cε w (Rst w)} D

/-- (6.21) along the run: one shell constant for all orders from the low entrance data. -/
def RunShell' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∃ Csh : ℕ → ℝ, (∀ j, 0 < Csh j) ∧ ∀ q J Ac KV K40 ηst D : ℝ, 0 < q → q < 1 → 1 ≤ J →
    1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 → 0 < D →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ (j' : ℕ) (K' : ℝ), 0 < K' → (r.dat ω j).J j' ≤ K' →
          Shell (r.dat ω j) (Csh j') j' K'} D

/-- (7.18) along the run for every window length `D₁ > 0`. -/
def RunWindow' (qin εi Kf Cm ym ρ₀ b B κm κp aH κm' κp' : ℝ) (low : Finset ℕ) (K : ℕ → ℝ) :
    Prop :=
  ∀ q J Ac KV K40 ηst D D1 : ℝ, 0 < q → q < 1 → 1 ≤ J → 1 ≤ Ac → 0 < ηst → ηst ≤ 1 / 8 →
    0 < D → 0 < D1 →
    ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs)
      (Ng i ei : ℝ) (m : ℂ) (G : Spatial.CellGrid l) (Gs : ℕ → Spatial.CellGrid l)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      r.gp = ⟨q, J, Ac, KV, K40⟩ →
      ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
        Gs τ A →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧
        ¬ ∀ j' ≤ j, r.t j - r.t j' ≤ D1 → ∀ y,
          1 / 2 ≤ (r.dat ω j).y y / (r.dat ω j').y y ∧
            (r.dat ω j).y y / (r.dat ω j').y y ≤ 2} D

/-- The band test of §9.1.3 (requirement R2): some cell of some grid comparable at
`κ″ = (κ′₋/2, 2κ′₊)` at `ℓ_j` has mass outside `(m₋/2, 2m₊)`. -/
def bandBad {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (ym Cm κm κp : ℝ) (j : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∃ G' : Spatial.CellGrid l, G'.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf (r.dat ω j)) ∧
    ∃ I, G'.cellMass (r.dat ω j).mass I ≤ mloM1 ym κm / 2 ∨
      2 * mhiM1 ym Cm κm κp ≤ G'.cellMass (r.dat ω j).mass I

section

variable {l : ℕ} [NeZero l]

/-- The cell grids on the side-`L` torus form a countable type. -/
private theorem runHyp_cellGrid_countable : Countable (Spatial.CellGrid l) := by
  refine Function.Injective.countable (f := fun G : Spatial.CellGrid l =>
    ((⟨G.k₁, G.cx⟩ : Σ k : ℕ, ZMod l → Fin k), (⟨G.k₂, G.cy⟩ : Σ k : ℕ, ZMod l → Fin k))) ?_
  rintro ⟨k₁, k₂, cx, cy⟩ ⟨k₁', k₂', cx', cy'⟩ h
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩ := h
  rw [eq_of_heq h1, eq_of_heq h2]

/-- For `γ < 0` there is no positive root of a real symmetric `H₀ + diag Z` (`β < 0` gives
`Im G_xx ≤ 0`), so the root field vanishes. -/
private theorem runHyp_rootField_neg {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    {E γ : ℝ} (hγ : γ < 0) (p : (Site l → ℝ) × ℝ) : rootField' H0 E γ p = 0 := by
  have hnot : p ∉ rootDomain' H0 E γ := by
    rintro ⟨ν, q, ⟨hdet, hdiag, hpos⟩, -⟩
    have hβ : remVar γ p.2 < 0 := mul_neg_of_neg_of_pos hγ (Real.exp_pos _)
    have hherm : (respHam' H0 p.1).IsHermitian :=
      hH.1.add (isHermitian_diagonal_of_self_adjoint _
        (funext fun x => Complex.conj_ofReal (p.1 x)))
    have hKG : (respHam' H0 p.1 - diagonal (fun z => (E : ℂ) + (remVar γ p.2 : ℂ) * ν z)) *
        (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ = 1 := by
      rw [← root_pencil_eq]
      exact mul_nonsing_inv _ hdet
    have hw := Ward.weighted_column hherm hKG (0, 0)
    have hle : ((fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ (0, 0) (0, 0)).im ≤ 0 := by
      rw [hw]
      refine Finset.sum_nonpos fun z _ => mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have : ((E : ℂ) + (remVar γ p.2 : ℂ) * ν z).im = remVar γ p.2 * (ν z).im := by simp
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg hβ.le (hpos z).le
    have := hpos (0, 0)
    rw [hdiag (0, 0)] at this
    linarith
  unfold rootField'
  exact dite_eq_right_of_eq_false (eq_false hnot)

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem runHyp_drawAt {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (k : ℕ) : Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run with the history-dependent guard is adapted: the state at relative index `m`
and its alive event are measurable at node `k₀ + m`. -/
private theorem runHyp_st {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      runHyp_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

end

/-- The band test at node `j` is measurable for the past at `k₀ + j`: the state at the node is
measurable there and the comparable grids at `ℓ_j` (deterministic) form a finite set. -/
theorem bandBad_measurable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (l : ℕ) [NeZero l] (r : Run l n Ωs) (ym Cm κm κp : ℝ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)] {ω | bandBad r ym Cm κm κp j ω} := by
  classical
  have := runHyp_cellGrid_countable (l := l)
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  set ℓ₀ := 1 / Real.sqrt (remVar r.γ (r.t j) / (1 / r.γ)) with hℓ₀
  have hset : {ω | bandBad r ym Cm κm κp j ω} = {ω | ∃ G' : Spatial.CellGrid l,
      G'.Comparable (kapW κm / 2) (2 * kapE κp) ℓ₀ ∧
      ∃ I, G'.cellMass (r.dat ω j).mass I ≤ mloM1 ym κm / 2 ∨
        2 * mhiM1 ym Cm κm κp ≤ G'.cellMass (r.dat ω j).mass I} := rfl
  rw [hset]
  rcases lt_or_ge 0 r.γ with hγ | hγ
  · obtain ⟨-, hroot, -⟩ := rootField_smooth' (l := l) r.E r.γ hγ
    have hguard := fun k => stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
      r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k
    have hZ : Measurable fun ω => (r.st ω j).2 := (runHyp_st r hguard hbase hz j).1
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hq : Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
        {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j).2, r.t j)) :=
      hH.prodMk (hZ.prodMk measurable_const)
    have hν := hroot.comp hq
    have hmass : ∀ a, Measurable fun ω => (r.dat ω j).mass a := by
      intro a
      have e : (fun ω => (r.dat ω j).mass a) = fun ω => remVar r.γ (r.t j) / (1 / r.γ) *
          (rootField' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j) a).im ^ 2 := rfl
      have := hν.eval (a := a)
      rw [e]
      fun_prop
    have hcell : ∀ (G' : Spatial.CellGrid l) I,
        Measurable fun ω => G'.cellMass (r.dat ω j).mass I := by
      intro G' I
      unfold Spatial.CellGrid.cellMass
      refine Finset.measurable_sum _ fun a _ => ?_
      by_cases h : G'.cell a = I
      · simp only [h, ↓reduceIte]
        exact hmass a
      · simp only [h, ↓reduceIte]
        exact measurable_const
    refine measurableSet_setOfPred.2 (Measurable.exists fun G' => measurable_const.and
      (Measurable.exists fun I => ?_))
    exact (measurableSet_setOfPred.1 (measurableSet_le (hcell G' I) measurable_const)).or
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const (hcell G' I)))
  · have hm0 : ∀ ω, (r.dat ω j).mass = fun _ => 0 := by
      intro ω
      funext a
      rcases hγ.lt_or_eq with hγ' | hγ'
      · have h0 : (r.dat ω j).ν = 0 := runHyp_rootField_neg (hbase.2 ω) hγ' _
        simp [RespData.mass, RespData.y, h0]
      · have h0 : (r.dat ω j).h = 0 := by
          simp [RespData.h, Run.dat, stateData', remVar, hγ']
        simp [RespData.mass, h0]
    simp only [hm0]
    exact MeasurableSet.const _

section

variable {l : ℕ} [NeZero l]

/-- A cyclic arc of length `len ≤ L` has `len` points. -/
private theorem runHyp_arc_card (a : ZMod l) {len : ℕ} (h : len ≤ l) :
    (Finset.univ.filter fun t : ZMod l => (t - a).val < len).card = len := by
  have hinj : Set.InjOn (fun t : ZMod l => (t - a).val)
      (Finset.univ.filter fun t : ZMod l => (t - a).val < len) := by
    intro t _ t' _ htt
    have := ZMod.val_injective l htt
    simpa using this
  rw [← Finset.card_image_of_injOn hinj]
  have : (Finset.univ.filter fun t : ZMod l => (t - a).val < len).image
      (fun t : ZMod l => (t - a).val) = Finset.range len := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hk
      refine ⟨a + (k : ZMod l), ?_, ?_⟩ <;>
        simp [ZMod.val_cast_of_lt (lt_of_lt_of_le hk h), hk]
  rw [this, Finset.card_range]

/-- The cell of `I` as a product of two cyclic arcs. -/
private theorem runHyp_cell_eq (G : Spatial.CellGrid l) (I : Fin G.k₁ × Fin G.k₂)
    {a₁ a₂ : ZMod l} {len₁ len₂ : ℕ}
    (h₁ : ∀ t, G.cx t = I.1 ↔ (t - a₁).val < len₁) (h₂ : ∀ t, G.cy t = I.2 ↔ (t - a₂).val < len₂) :
    (Finset.univ.filter fun a : Site l => G.cell a = I) =
      (Finset.univ.filter fun t : ZMod l => (t - a₁).val < len₁) ×ˢ
        (Finset.univ.filter fun t : ZMod l => (t - a₂).val < len₂) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
    Spatial.CellGrid.cell, Prod.ext_iff, h₁, h₂]



/-- The algebra of row M1: from `A = c²s² + 2cw + b²` with `|w| ≤ sb`, `y₋ ≤ c ≤ C`,
`κ₋ℓ ≤ s ≤ κ₊ℓ`, `0 ≤ b ≤ y₋κ₋ℓ/2` and `hℓ² = 1`, the bounds `y₋²κ₋²/4 ≤ hA ≤ (Cκ₊ + y₋κ₋/2)²`. -/
private theorem runHyp_cells_alg {h ℓ A c s w b B ym κa κb Cm : ℝ} (hhℓ : h * ℓ ^ 2 = 1)
    (hh : 0 ≤ h) (hA : A = c ^ 2 * s ^ 2 + 2 * c * w + B) (hw : |w| ≤ s * b) (hc : ym ≤ c)
    (hym : 0 < ym) (hcm : c ≤ Cm) (hslo : κa * ℓ ≤ s) (hshi : s ≤ κb * ℓ) (hb0 : 0 ≤ b)
    (hb2 : b ^ 2 = B) (hbE : b ≤ ym * κa * ℓ / 2) (hκaℓ : 0 ≤ κa * ℓ) :
    ym ^ 2 * (κa) ^ 2 / 4 ≤ h * A ∧ h * A ≤ (Cm * κb + ym * κa / 2) ^ 2 := by
  have hc0 : 0 ≤ c := hym.le.trans hc
  have hs0 : 0 ≤ s := hκaℓ.trans hslo
  have hwl : 0 ≤ c * (w + s * b) := mul_nonneg hc0 (by linarith [neg_abs_le w])
  have hwu : 0 ≤ c * (s * b - w) := mul_nonneg hc0 (by linarith [le_abs_self w])
  have e1 : A - (c * s - b) ^ 2 = 2 * (c * (w + s * b)) := by rw [hA, ← hb2]; ring
  have e2 : (c * s + b) ^ 2 - A = 2 * (c * (s * b - w)) := by rw [hA, ← hb2]; ring
  have h1 : ym * (κa * ℓ) ≤ c * s := mul_le_mul hc hslo hκaℓ hc0
  have hE0 : 0 ≤ ym * κa * ℓ / 2 := by nlinarith
  have h2 : ym * κa * ℓ / 2 ≤ c * s - b := by nlinarith
  have h3 : (ym * κa * ℓ / 2) ^ 2 ≤ (c * s - b) ^ 2 := pow_le_pow_left₀ hE0 h2 2
  have h4 : c * s ≤ Cm * (κb * ℓ) := mul_le_mul hcm hshi hs0 (hc0.trans hcm)
  have h5 : (c * s + b) ^ 2 ≤ (Cm * (κb * ℓ) + ym * κa * ℓ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e3 : h * (ym * κa * ℓ / 2) ^ 2 = ym ^ 2 * κa ^ 2 / 4 := by
    linear_combination (ym ^ 2 * κa ^ 2 / 4) * hhℓ
  have e4 : h * (Cm * (κb * ℓ) + ym * κa * ℓ / 2) ^ 2 = (Cm * κb + ym * κa / 2) ^ 2 := by
    linear_combination (Cm * κb + ym * κa / 2) ^ 2 * hhℓ
  constructor
  · rw [← e3]
    exact mul_le_mul_of_nonneg_left (by linarith) hh
  · rw [← e4]
    exact mul_le_mul_of_nonneg_left (by linarith) hh

end

/-- Row M1 (§9.1.2 item 1): at a state with `h > 0`, `1 ≤ ℓ ≤ L`, an entrance point `m` with
`‖m‖ ≤ C_m`, `Im m ≥ y₋`, and (9.2) with error `e ≤ e_geo`, every cell of a grid comparable at
`κ″` has mass in `[m₋, m₊]`. -/
theorem cells_M1 (ym Cm κm κp ρ₀ : ℝ) (hym : 0 < ym) (hκ : 0 < κm ∧ κm ≤ κp)
    (hρ : 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16) :
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (m : ℂ) (e : ℝ) (G : Spatial.CellGrid l),
      0 < d.h → 1 ≤ ellOf d → ellOf d ≤ l → ‖m‖ ≤ Cm → ym ≤ m.im → e ≤ egeo ym κm κp →
      EmpErr d m ρ₀ e → G.Comparable (kapW κm / 2) (2 * kapE κp) (ellOf d) → ∀ I,
        mloM1 ym κm ≤ G.cellMass d.mass I ∧ G.cellMass d.mass I ≤ mhiM1 ym Cm κm κp := by
  intro l _ d m e G hh hℓ1 hℓl hm hym' he hemp hG I
  set ℓ := ellOf d with hℓdef
  set κa := kapW κm / 2 with hκa
  set κb := 2 * kapE κp with hκb
  have hκa0 : 0 < κa := by
    have : 0 < kapW κm := lt_min hκ.1 (by norm_num)
    positivity
  have hκa1 : κa ≤ 1 / 8 := by
    have : kapW κm ≤ 1 / 4 := min_le_right _ _
    linarith
  have hκb8 : 8 ≤ κb := by
    have : (4 : ℝ) ≤ kapE κp := le_max_right _ _
    linarith
  have hhℓ : d.h * ℓ ^ 2 = 1 := by
    rw [hℓdef, ellOf, div_pow, Real.sq_sqrt hh.le]
    field_simp
  obtain ⟨a₁, len₁, hl₁0, hl₁l, hc₁, hlo₁, hhi₁⟩ := hG.1 I.1
  obtain ⟨a₂, len₂, hl₂0, hl₂l, hc₂, hlo₂, hhi₂⟩ := hG.2 I.2
  have hlo : ∀ len : ℕ, (κa * ℓ ≤ len ∨ len = l) → κa * ℓ ≤ len := by
    rintro len (h | h)
    · exact h
    · rw [h]
      nlinarith
  have hlen₁ := hlo len₁ hlo₁
  have hlen₂ := hlo len₂ hlo₂
  set U := (Finset.univ.filter fun t : ZMod l => (t - a₁).val < len₁) ×ˢ
    (Finset.univ.filter fun t : ZMod l => (t - a₂).val < len₂) with hUdef
  have hmass : G.cellMass d.mass I = d.h * ∑ a ∈ U, d.y a ^ 2 := by
    unfold Spatial.CellGrid.cellMass
    rw [← Finset.sum_filter, runHyp_cell_eq G I hc₁ hc₂, Finset.mul_sum]
    rfl
  have hN : ((U.card : ℕ) : ℝ) = (len₁ : ℝ) * len₂ := by
    rw [hUdef, Finset.card_product, runHyp_arc_card a₁ hl₁l, runHyp_arc_card a₂ hl₂l]
    push_cast
    ring
  set s := Real.sqrt ((U.card : ℕ) : ℝ) with hsdef
  have hs2 : s ^ 2 = ((U.card : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hκaℓ : 0 ≤ κa * ℓ := by positivity
  have hslo : κa * ℓ ≤ s := by
    rw [hsdef, Real.le_sqrt hκaℓ (Nat.cast_nonneg _), hN, sq]
    exact mul_le_mul hlen₁ hlen₂ hκaℓ (Nat.cast_nonneg _)
  have hshi : s ≤ κb * ℓ := by
    have hκbℓ : 0 ≤ κb * ℓ := by positivity
    rw [hsdef, Real.sqrt_le_left hκbℓ, hN, sq]
    exact mul_le_mul hhi₁ hhi₂ (Nat.cast_nonneg _) hκbℓ
  -- the covering square
  set R' : ℕ := max (max len₁ len₂) ⌈ρ₀ * ℓ⌉₊ with hR'def
  have hR'ρ : ρ₀ * ℓ ≤ R' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max len₁ len₂) ⌈ρ₀ * ℓ⌉₊)
  have hR'pos : (0 : ℝ) < R' := by
    have : len₁ ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
    exact_mod_cast lt_of_lt_of_le hl₁0 this
  have hR'le : (R' : ℝ) ≤ (κb + 1) * ℓ := by
    rw [hR'def, Nat.cast_max, Nat.cast_max]
    have hc : (⌈ρ₀ * ℓ⌉₊ : ℝ) < ρ₀ * ℓ + 1 := Nat.ceil_lt_add_one (by nlinarith)
    refine max_le (max_le (by nlinarith) (by nlinarith)) ?_
    nlinarith
  have hUsub : U ⊆ sqrW a₁ a₂ R' := by
    intro a ha
    simp only [hUdef, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨lt_of_lt_of_le ha.1 ((le_max_left _ _).trans (le_max_left _ _)),
      lt_of_lt_of_le ha.2 ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hemp' := hemp a₁ a₂ R' hR'ρ
  have heR0 : 0 ≤ e * R' := (Real.sqrt_nonneg _).trans hemp'
  have he0 : 0 ≤ e := by
    by_contra hneg
    push Not at hneg
    nlinarith
  set c := m.im with hcdef
  set B := ∑ a ∈ U, (d.y a - c) ^ 2 with hBdef
  have hB : B ≤ (e * R') ^ 2 := by
    calc B ≤ ∑ a ∈ U, ‖d.ν a - m‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 := Complex.abs_im_le_norm (d.ν a - m)
          rw [Complex.sub_im] at h1
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ ∑ a ∈ sqrW a₁ a₂ R', ‖d.ν a - m‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ => sq_nonneg _
      _ = Real.sqrt (∑ a ∈ sqrW a₁ a₂ R', ‖d.ν a - m‖ ^ 2) ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      _ ≤ (e * R') ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hemp' 2
  set b := Real.sqrt B with hbdef
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb2 : b ^ 2 = B := Real.sq_sqrt hB0
  have hbe : b ≤ e * R' := by
    rw [hbdef, Real.sqrt_le_left heR0]
    exact hB
  have hg0 : 0 ≤ egeo ym κm κp := by
    have h1 : 0 < kapW κm := lt_min hκ.1 (by norm_num)
    have h2 : (4 : ℝ) ≤ kapE κp := le_max_right _ _
    rw [egeo]
    positivity
  have heR : e * R' ≤ ym * κa * ℓ / 2 := by
    have hg : egeo ym κm κp * (κb + 1) = ym * κa / 2 := by
      have hk1 : 0 < 2 * kapE κp + 1 := by linarith
      rw [egeo, hκa, hκb]
      field_simp
    calc e * R' ≤ egeo ym κm κp * ((κb + 1) * ℓ) :=
          mul_le_mul he hR'le hR'pos.le hg0
      _ = ym * κa * ℓ / 2 := by rw [← mul_assoc, hg]; ring
  have hbE : b ≤ ym * κa * ℓ / 2 := hbe.trans heR
  -- the expansion of `∑ y²` around `c`
  set w := ∑ a ∈ U, (d.y a - c) with hwdef
  have hexp : ∑ a ∈ U, d.y a ^ 2 = c ^ 2 * s ^ 2 + 2 * c * w + B := by
    have key : ∀ a ∈ U, d.y a ^ 2 = c ^ 2 + 2 * c * (d.y a - c) + (d.y a - c) ^ 2 :=
      fun a _ => by ring
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hs2]
    ring
  have hw : |w| ≤ s * b := by
    have h1 : w ^ 2 ≤ ((U.card : ℕ) : ℝ) * B := sq_sum_le_card_mul_sum_sq
    rw [← Real.sqrt_sq_eq_abs, hsdef, hbdef, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  have hcm : c ≤ Cm := (le_abs_self c).trans ((Complex.abs_im_le_norm m).trans hm)
  have hCm : |Cm| = Cm := abs_of_nonneg ((norm_nonneg m).trans hm)
  have hA := runHyp_cells_alg hhℓ hh.le hexp hw hym' hym hcm hslo hshi hb0 hb2 hbE hκaℓ
  rw [hmass, mloM1, mhiM1, hCm]
  exact hA

section

variable {l : ℕ} [NeZero l]

/-- A point at cyclic distance at most `r` from `x` lies in the window `x − r + [0, 2r]`. -/
private theorem runHyp_window (x y : ZMod l) (r : ℕ) (h : cyclicDist x y ≤ r) :
    ∃ j < 2 * r + 1, y = x - (r : ZMod l) + (j : ZMod l) := by
  rcases le_total (x - y).val (y - x).val with h' | h'
  · have hv : (x - y).val ≤ r := by
      have h0 : min (x - y).val (y - x).val ≤ r := h
      rwa [min_eq_left h'] at h0
    refine ⟨r - (x - y).val, by omega, ?_⟩
    rw [Nat.cast_sub hv, ZMod.natCast_zmod_val]
    ring
  · have hv : (y - x).val ≤ r := by
      have h0 : min (x - y).val (y - x).val ≤ r := h
      rwa [min_eq_right h'] at h0
    refine ⟨r + (y - x).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring

/-- The arcs of a comparable family meeting the window `c + [0, 2r]` number at most
`2r/(κ₋ℓ) + 2`. -/
private theorem runHyp_arcs_meet {k : ℕ} (cz : ZMod l → Fin k) {κm κp ℓ : ℝ} (hκ : 0 < κm)
    (hℓ : 0 < ℓ) (hc : Spatial.ArcComparable cz κm κp ℓ) (c : ZMod l) (r : ℕ) :
    (((Finset.range (2 * r + 1)).image fun j : ℕ => cz (c + (j : ZMod l))).card : ℝ) ≤
      2 * r / (κm * ℓ) + 2 := by
  classical
  set X := (Finset.range (2 * r + 1)).image fun j : ℕ => cz (c + (j : ZMod l)) with hX
  set X' := X.filter fun i => cz (c - 1) ≠ i with hX'
  have hlam : 0 < κm * ℓ := mul_pos hκ hℓ
  set q := ⌈κm * ℓ⌉₊ with hq
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlam).ne'
  have hqlam : κm * ℓ ≤ q := Nat.le_ceil _
  choose st ln hln0 hlnl hiff hlo _ using hc
  -- every arc of `X'` starts inside the window and has length at least `q`
  have hstart : ∀ i ∈ X', (∃ p < 2 * r + 1, st i = c + (p : ZMod l)) ∧ q ≤ ln i := by
    intro i hi
    simp only [hX', hX, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hi
    obtain ⟨⟨j, hj, hji⟩, hne⟩ := hi
    have hin := (hiff i (c + j)).1 hji
    set dd := (c + (j : ZMod l) - st i).val with hdd
    have hcast : c + (j : ZMod l) - st i = (dd : ZMod l) := (ZMod.natCast_zmod_val _).symm
    constructor
    · by_cases hdj : dd ≤ j
      · refine ⟨j - dd, by omega, ?_⟩
        rw [Nat.cast_sub hdj]
        linear_combination -hcast
      · exfalso
        apply hne
        rw [hiff]
        have e : c - 1 - st i = ((dd - (j + 1) : ℕ) : ZMod l) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          linear_combination hcast
        rw [e, ZMod.val_cast_of_lt (by have := hlnl i; omega)]
        omega
    · rcases hlo i with h | h
      · exact Nat.ceil_le.mpr h
      · exfalso
        apply hne
        rw [hiff, h]
        exact ZMod.val_lt _
  -- the first `q` points of the arcs of `X'` are distinct points of `c + [0, 2r + q)`
  set W := (Finset.range (2 * r + q)).image fun j : ℕ => c + (j : ZMod l) with hW
  have hmaps : ∀ x ∈ X' ×ˢ Finset.range q, st x.1 + ((x.2 : ℕ) : ZMod l) ∈ W := by
    rintro ⟨i, kk⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨p, hp, hpe⟩, -⟩ := hstart i hx.1
    simp only [hW, Finset.mem_image, Finset.mem_range]
    refine ⟨p + kk, by omega, ?_⟩
    rw [hpe]
    push_cast
    ring
  have hval : ∀ i ∈ X', ∀ kk < q, cz (st i + (kk : ZMod l)) = i ∧
      (st i + (kk : ZMod l) - st i).val = kk := by
    intro i hi kk hkk
    have h1 := (hstart i hi).2
    have h2 := hlnl i
    have e : (st i + (kk : ZMod l) - st i).val = kk := by
      rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
    exact ⟨(hiff i _).2 (by omega), e⟩
  have hinj : Set.InjOn (fun x : Fin k × ℕ => st x.1 + ((x.2 : ℕ) : ZMod l))
      (X' ×ˢ Finset.range q : Finset (Fin k × ℕ)) := by
    rintro ⟨i, kk⟩ hx ⟨i', kk'⟩ hx' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx hx'
    simp only at he
    have h1 := hval i hx.1 kk hx.2
    have h2 := hval i' hx'.1 kk' hx'.2
    have hii : i = i' := by rw [← h1.1, ← h2.1, he]
    subst hii
    have : kk = kk' := by rw [← h1.2, ← h2.2, he]
    rw [this]
  have hcard : X'.card * q ≤ 2 * r + q := by
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_product, Finset.card_range] at this
    exact this.trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hXX' : X.card ≤ X'.card + 1 := by
    have : X ⊆ insert (cz (c - 1)) X' := by
      intro i hi
      by_cases h : cz (c - 1) = i
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, h⟩)
    exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have h1 : (X'.card : ℝ) ≤ 2 * r / q + 1 := by
    rw [div_add_one hq0.ne', le_div_iff₀ hq0]
    exact_mod_cast hcard
  have h2 : 2 * (r : ℝ) / q ≤ 2 * r / (κm * ℓ) :=
    div_le_div_of_nonneg_left (by positivity) hlam hqlam
  have h3 : (X.card : ℝ) ≤ X'.card + 1 := by exact_mod_cast hXX'
  linarith


/-- The masses of the sites in the cells of a set `S` of cells add up to the cell masses. -/
private theorem runHyp_sum_cells (G : Spatial.CellGrid l) (c : Site l → ℝ)
    (S : Finset (Fin G.k₁ × Fin G.k₂)) :
    ∑ b, (if G.cell b ∈ S then c b else 0) = ∑ I ∈ S, G.cellMass c I := by
  unfold Spatial.CellGrid.cellMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]

end

/-- The mass cap from the cell masses (§9.1.3, the entrance of (9.7)): positive masses with
cells of mass at most `m₊` on a grid comparable at `(κ₋, κ₊)` give `c(B_{Rℓ}) ≤ K_V R²`
for `R ≥ 1`, with `K_V = (2/κ₋ + 2)²m₊`. -/
theorem massCap_of_cells (κm κp mhi : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (hm : 0 ≤ mhi) :
    ∀ (l : ℕ) [NeZero l] (d : RespData l) (G : Spatial.CellGrid l),
      (∀ a, 0 < d.mass a) → 0 < d.h → 1 ≤ ellOf d → G.Comparable κm κp (ellOf d) →
      (∀ I, G.cellMass d.mass I ≤ mhi) → MassCap d ((2 / κm + 2) ^ 2 * mhi) := by
  classical
  intro l _ d G hc hh hℓ1 hG hcell a R hR
  have hℓ : 0 < ellOf d := lt_of_lt_of_le one_pos hℓ1
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.mpr hh
  set r := ⌊R * ellOf d⌋₊ with hr
  have hrR : (r : ℝ) ≤ R * ellOf d := Nat.floor_le (by positivity)
  set X₁ := (Finset.range (2 * r + 1)).image fun j : ℕ => G.cx (a.1 - (r : ZMod l) + (j : ZMod l))
    with hX₁
  set X₂ := (Finset.range (2 * r + 1)).image fun j : ℕ => G.cy (a.2 - (r : ZMod l) + (j : ZMod l))
    with hX₂
  have hball : ∀ b, d.rho a b ≤ R → G.cell b ∈ X₁ ×ˢ X₂ := by
    intro b hb
    have h1 : (torusDist a b : ℝ) ≤ R * ellOf d := by
      rw [RespData.rho] at hb
      rw [ellOf, mul_one_div, le_div_iff₀ hsh]
      exact hb
    have h2 : torusDist a b ≤ r := Nat.le_floor h1
    obtain ⟨j₁, hj₁, e₁⟩ := runHyp_window a.1 b.1 r ((le_max_left _ _).trans h2)
    obtain ⟨j₂, hj₂, e₂⟩ := runHyp_window a.2 b.2 r ((le_max_right _ _).trans h2)
    simp only [Spatial.CellGrid.cell, Finset.mem_product, hX₁, hX₂, Finset.mem_image,
      Finset.mem_range]
    exact ⟨⟨j₁, hj₁, by rw [e₁]⟩, ⟨j₂, hj₂, by rw [e₂]⟩⟩
  have hk₁ := runHyp_arcs_meet G.cx hκ.1 hℓ hG.1 (a.1 - (r : ZMod l)) r
  have hk₂ := runHyp_arcs_meet G.cy hκ.1 hℓ hG.2 (a.2 - (r : ZMod l)) r
  rw [← hX₁] at hk₁
  rw [← hX₂] at hk₂
  have hNR : 2 * (r : ℝ) / (κm * ellOf d) + 2 ≤ (2 / κm + 2) * R := by
    have h1 : 2 * (r : ℝ) / (κm * ellOf d) ≤ 2 * R / κm := by
      rw [div_le_div_iff₀ (mul_pos hκ.1 hℓ) hκ.1]
      nlinarith
    have h2 : (2 / κm + 2) * R = 2 * R / κm + 2 * R := by ring
    rw [h2]
    linarith
  calc ∑ b, (if d.rho a b ≤ R then d.mass b else 0)
      ≤ ∑ b, (if G.cell b ∈ X₁ ×ˢ X₂ then d.mass b else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases h : d.rho a b ≤ R
        · simp only [h, hball b h, ↓reduceIte, le_refl]
        · simp only [h, ↓reduceIte]
          split_ifs
          · exact (hc b).le
          · exact le_rfl
    _ = ∑ I ∈ X₁ ×ˢ X₂, G.cellMass d.mass I := runHyp_sum_cells G d.mass _
    _ ≤ ∑ I ∈ X₁ ×ˢ X₂, mhi := Finset.sum_le_sum fun I _ => hcell I
    _ = (X₁.card : ℝ) * X₂.card * mhi := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((2 / κm + 2) * R) * ((2 / κm + 2) * R) * mhi := by
        have hNR0 : 0 ≤ (2 / κm + 2) * R := by
          have : 0 ≤ 2 / κm := div_nonneg zero_le_two hκ.1.le
          nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hk₁.trans hNR) (hk₂.trans hNR)
          (Nat.cast_nonneg _) hNR0) hm
    _ = (2 / κm + 2) ^ 2 * mhi * R ^ 2 := by ring

/-- Requirement R4: joint caps of the entries of `𝓛 = Γ − T⁰` at a capped gapped point of
`H₀ + diag Z` on the product ball of radius `cV^{−a₀}` with cap `CV^{a₂}`. -/
theorem derivCaps_lap (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ a b : Site l,
        JointCap (fun p => (stateData' H0 E γ p).Lap a b) Z s (c * V ^ (-a₀)) (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, a₂, C, hDS⟩ := derivCaps_state' q hq aH
  set C₁ := max C 1 with hC₁
  set A := max a₂ 2 with hA
  set a₁ := max (max a₀ (a₂ + 1)) 0 with ha₁
  set c₁ := min c (1 / (2 * C₁)) with hc₁
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  have hc₁0 : 0 < c₁ := lt_min hc (by positivity)
  refine ⟨c₁ / 2, by positivity, a₁, A * 14, (8 * C₁) ^ 14, ?_⟩
  intro l _ H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap a b
  have hV0 : 0 < V := by linarith
  obtain ⟨-, -, hJa, -, -, hJR, hJI⟩ :=
    hDS l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap a b
  obtain ⟨-, -, hJb, -, -, -, -⟩ := hDS l H0 E γ V s Z hB hE hγ hγ1 hV hγV hl hs hsV hcap b a
  obtain ⟨hcy, hcg⟩ := runHypCaps_center hq hγ hV hγV hsV hcap
  set r₀ := c * V ^ (-a₀) with hr₀
  set r₁ := c₁ * V ^ (-a₁) with hr₁
  have hpa₁ : 0 < V ^ (-a₁) := Real.rpow_pos_of_pos hV0 _
  have hr₁0 : 0 < r₁ := mul_pos hc₁0 hpa₁
  have hr₁r₀ : r₁ ≤ r₀ := mul_le_mul (min_le_left _ _)
    (Real.rpow_le_rpow_of_exponent_le hV (by
      have := le_max_left (max a₀ (a₂ + 1)) 0
      have := le_max_left a₀ (a₂ + 1)
      linarith)) hpa₁.le hc.le
  have hr₁1 : r₁ ≤ 1 / 2 := by
    have h1 : c₁ ≤ 1 / 2 := (min_le_right _ _).trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith)
    have h2 : V ^ (-a₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV (by
      have := le_max_right (max a₀ (a₂ + 1)) 0
      linarith)
    calc r₁ ≤ 1 / 2 * 1 := mul_le_mul h1 h2 hpa₁.le (by norm_num)
      _ = 1 / 2 := by ring
  -- the displacement on the ball
  have hdisp : C * V ^ a₂ * r₁ ≤ 1 / (2 * V) := by
    have hpa₂ : 0 < V ^ a₂ := Real.rpow_pos_of_pos hV0 _
    have h1 : C * V ^ a₂ * r₁ ≤ C₁ * V ^ a₂ * (1 / (2 * C₁) * V ^ (-a₁)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hpa₂.le)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hpa₁.le) hr₁0.le (by positivity)
    have h2 : V ^ a₂ * V ^ (-a₁) ≤ V ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hV0]
      exact Real.rpow_le_rpow_of_exponent_le hV (by
        have := le_max_right a₀ (a₂ + 1)
        have := le_max_left (max a₀ (a₂ + 1)) 0
        linarith)
    rw [Real.rpow_neg_one] at h2
    refine h1.trans ?_
    have e : C₁ * V ^ a₂ * (1 / (2 * C₁) * V ^ (-a₁)) = (V ^ a₂ * V ^ (-a₁)) / 2 := by
      field_simp
    rw [e, one_div, mul_inv]
    linarith
  have hdisp1 : 1 / (2 * V) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  set U := Metric.ball (Z, s) r₁ with hU
  set K := 8 * C₁ * V ^ A with hK
  have hVA : V ^ (2 : ℝ) ≤ V ^ A := Real.rpow_le_rpow_of_exponent_le hV (le_max_right _ _)
  rw [Real.rpow_two] at hVA
  have hK8 : 8 ≤ K := by
    have : 1 ≤ V ^ 2 := one_le_pow₀ hV
    rw [hK]
    nlinarith
  have hCK : C * V ^ a₂ ≤ K := by
    have h1 : V ^ a₂ ≤ V ^ A := Real.rpow_le_rpow_of_exponent_le hV (le_max_left _ _)
    have h2 : C * V ^ a₂ ≤ C₁ * V ^ A :=
      mul_le_mul (le_max_left _ _) h1 (Real.rpow_pos_of_pos hV0 _).le (by linarith)
    rw [hK]
    nlinarith [Real.rpow_pos_of_pos hV0 A]
  have hV2K : 3 * V ^ 2 ≤ K := by
    rw [hK]
    nlinarith [Real.rpow_pos_of_pos hV0 A]
  have hVV : V ≤ V ^ 2 := by nlinarith
  -- the five factors on the ball
  have hmv := fun {F} (hF : JointCap F Z s r₀ (C * V ^ a₂)) p (hp : p ∈ U) =>
    (runHypCaps_mvt hF hr₁r₀ p hp).trans hdisp
  have hya : ∀ p ∈ U, 0 ≤ (rootField' H0 E γ p a).im := fun p hp => by
    have h1 := hmv hJa p hp
    have h2 := (hcy a).1
    have h3 : 1 / (2 * V) ≤ 1 / V := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [neg_abs_le ((rootField' H0 E γ p a).im - (rootField' H0 E γ (Z, s) a).im)]
  have hyb : ∀ p ∈ U, 0 ≤ (rootField' H0 E γ p b).im := fun p hp => by
    have h1 := hmv hJb p hp
    have h2 := (hcy b).1
    have h3 : 1 / (2 * V) ≤ 1 / V := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [neg_abs_le ((rootField' H0 E γ p b).im - (rootField' H0 E γ (Z, s) b).im)]
  have hval : ∀ {F : (Site l → ℝ) × ℝ → ℝ} {M : ℝ}, JointCap F Z s r₀ (C * V ^ a₂) →
      |F (Z, s)| ≤ M → M + 1 ≤ K → ∀ p ∈ U, ‖F p‖ ≤ K := by
    intro F M hF hM hMK p hp
    have h1 := hmv hF p hp
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (F p) (F (Z, s))
    linarith
  have bE := runHypCaps_bnd_exp (Z := Z) (K := K) hs (hr₁1.trans (by norm_num)) (by linarith)
  have ba := runHypCaps_bnd_of_cap hJa hr₁r₀ hCK (hval hJa (hcy a).2 (by nlinarith))
  have bb := runHypCaps_bnd_of_cap hJb hr₁r₀ hCK (hval hJb (hcy b).2 (by nlinarith))
  have bR := runHypCaps_bnd_of_cap hJR hr₁r₀ hCK (hval hJR (hcg a b).1 (by nlinarith))
  have bI := runHypCaps_bnd_of_cap hJI hr₁r₀ hCK (hval hJI (hcg a b).2 (by nlinarith))
  have hP := runHypCaps_lap_bnd Metric.isOpen_ball hK8 hγ hγ1 a b bE ba bb bR bI
  have hL : derivCaps_bnd U K (fun p => (stateData' H0 E γ p).Lap a b) 14 :=
    runHypCaps_bnd_congr hP fun p hp => runHypCaps_lap_eq H0 E γ hγ p a b (hya p hp) (hyb p hp)
  refine runHypCaps_bnd_joint Metric.isOpen_ball hL (fun Z' s' hZ' hs' => ?_) ?_
  · rw [hU, Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]
    have e : c₁ / 2 * V ^ (-a₁) = r₁ / 2 := by rw [hr₁]; ring
    rw [e] at hZ' hs'
    constructor <;> linarith
  · rw [hK, mul_pow, ← Real.rpow_natCast (V ^ A), ← Real.rpow_mul hV0.le]
    norm_num

/-- The complex caps of the entries of `Q = βG∘G` on the step balls of a guard of §5 along a
grid (§9.1.3): orders 1–3, the time Taylor bound in `ℂ` and the Laplacian increments of the real
and imaginary parts, at `N_g^{A_F}`. -/
theorem derivCaps_qGrid (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ) (g : GridNodes n)
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ Ng x J Ac KV KI : ℝ) (kI : ℕ),
      BaseMat H0 aH ((l : ℝ) ^ 2) → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 →
      N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) → x ^ 2 ≤ Ng →
      gridTime g n ≤ pVol l → ∀ k (a b : Site l),
      ∀ Z ∈ respGuardSet' H0 E γ q J Ac KV KI ((l : ℝ) ^ 2) kI g k,
        (∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3 (fun Z'' => analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
            (remVar γ (gridTime g (k + 1))) a b) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun Z'' => analyticQ
            (stateG' H0 E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a b)
              Z'‖ ≤ Ng ^ AF) ∧
        ‖analyticQ (stateG' H0 E γ (Z, gridTime g (k + 1))) (remVar γ (gridTime g (k + 1))) a
              b -
            analyticQ (stateG' H0 E γ (Z, gridTime g k)) (remVar γ (gridTime g k)) a b -
            ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
              deriv (fun s => analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s) a b)
                (gridTime g k)‖ ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).re) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).re) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ∧
        |laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
              (remVar γ (gridTime g (k + 1))) a b).im) Z -
            laplacianAt (fun Z'' => (analyticQ (stateG' H0 E γ (Z'', gridTime g k))
              (remVar γ (gridTime g k)) a b).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) := by
  obtain ⟨c, hc, a₀, a₂, C, hDS⟩ := derivCaps_state' q hq aH
  obtain ⟨AF0, H⟩ := derivCaps_grid c a₀ a₂ C hc
  refine ⟨AF0 + 1, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H (AF - 1) (by linarith)
  refine ⟨max N0 2, fun l _ n g H0 E γ Ng x J Ac KV KI kI hB hE hγ hγ1 hγV hN0 hlN hmesh hxN hT
    k a b Z hZ => ?_⟩
  have hNg2 : 2 ≤ Ng := (le_max_right _ _).trans hN0
  have hNg0 : 0 < Ng := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hmesh' : g.MeshCond Ng (2 * (AF - 1) + 10) := by
    unfold GridNodes.MeshCond at *
    exact hmesh.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hcap : ∀ k', ∀ Z' ∈ respGuardSet' H0 E γ q J Ac KV KI V kI g k',
      JointCap (fun p => (analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b).re) Z'
          (gridTime g k') (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => (analyticQ (stateG' H0 E γ p) (remVar γ p.2) a b).im) Z'
          (gridTime g k') (c * V ^ (-a₀)) (C * V ^ a₂) := by
    intro k' Z' hZ'
    have h0 := chain_time_nonneg g k'
    have hs : gridTime g k' ≤ 1 + Real.log V :=
      (g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right k' n).trans (min_self n).ge))).trans
        hT
    obtain ⟨-, -, -, h4, h5, -, -⟩ := hDS l H0 E γ V (gridTime g k') Z' hB hE hγ hγ1 hV1 hγV
      le_rfl h0 hs ⟨hZ'.1, hZ'.2.1.1, hZ'.2.2⟩ a b
    exact ⟨h4, h5⟩
  have hR := H l n g γ Ng x (respGuardSet' H0 E γ q J Ac KV KI V kI g)
    (fun s Z'' => (analyticQ (stateG' H0 E γ (Z'', s)) (remVar γ s) a b).re) hγ hγ1
    ((le_max_left _ _).trans hN0) hlN hmesh' hxN
    (fun k' Z' hZ' => by simpa only [Prod.mk.eta] using (hcap k' Z' hZ').1) k Z hZ
  have hI := H l n g γ Ng x (respGuardSet' H0 E γ q J Ac KV KI V kI g)
    (fun s Z'' => (analyticQ (stateG' H0 E γ (Z'', s)) (remVar γ s) a b).im) hγ hγ1
    ((le_max_left _ _).trans hN0) hlN hmesh' hxN
    (fun k' Z' hZ' => by simpa only [Prod.mk.eta] using (hcap k' Z' hZ').2) k Z hZ
  obtain ⟨hRd, hRt, hRl, -, -⟩ := hR
  obtain ⟨hId, hIt, hIl, -, -⟩ := hI
  have hpow : 2 * Ng ^ (AF - 1) ≤ Ng ^ AF := by
    have e : Ng ^ AF = Ng ^ (AF - 1) * Ng := by
      rw [← Real.rpow_add_one hNg0.ne']
      ring_nf
    rw [e]
    have := Real.rpow_pos_of_pos hNg0 (AF - 1)
    nlinarith
  have hpow' : Ng ^ (AF - 1) ≤ Ng ^ AF := by
    have := Real.rpow_pos_of_pos hNg0 (AF - 1)
    linarith
  have hΔ : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (chain_time_mono g (Nat.le_succ k))
  -- time differentiability at the centre, from the joint caps there
  have hr0 : 0 ≤ c * V ^ (-a₀) := by positivity
  have hdiff : ∀ F : (Site l → ℝ) × ℝ → ℝ, JointCap F Z (gridTime g k) (c * V ^ (-a₀))
      (C * V ^ a₂) → DifferentiableAt ℝ (fun s => F (Z, s)) (gridTime g k) := by
    intro F hF
    have h := (hF Z (gridTime g k) (by simpa using hr0) (by simpa using hr0)).1
    exact (h.differentiableAt (by norm_num)).comp _
      ((differentiableAt_const Z).prodMk differentiableAt_id)
  refine ⟨fun Z' hZ' => ?_, ?_, hRl.trans (mul_le_mul_of_nonneg_right hpow' hΔ),
    hIl.trans (mul_le_mul_of_nonneg_right hpow' hΔ)⟩
  · obtain ⟨hRc, hRb⟩ := hRd Z' hZ'
    obtain ⟨hIc, hIb⟩ := hId Z' hZ'
    have e : (fun Z'' => analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
        (remVar γ (gridTime g (k + 1))) a b) = fun Z'' =>
        ((analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1))) (remVar γ (gridTime g (k + 1)))
          a b).re : ℂ) + ((analyticQ (stateG' H0 E γ (Z'', gridTime g (k + 1)))
          (remVar γ (gridTime g (k + 1))) a b).im : ℂ) * Complex.I :=
      funext fun _ => (Complex.re_add_im _).symm
    rw [e]
    obtain ⟨h1, h2⟩ := runHypCaps_cplx_cap hRc hIc hRb hIb
    exact ⟨h1, fun i hi => (h2 i hi).trans hpow⟩
  · have h := runHypCaps_cplx_taylor
      (f := fun s => analyticQ (stateG' H0 E γ (Z, s)) (remVar γ s) a b)
      (hdiff _ (hcap k Z hZ).1) (hdiff _ (hcap k Z hZ).2) hRt hIt
    refine h.trans ?_
    have := sq_nonneg (gridTime g (k + 1) - gridTime g k)
    nlinarith

/-! ### Proved node lemmas -/

variable {l : ℕ} [NeZero l]

/-- `I₈ ≤ I₄₀` for `𝔪 > 0` and `β ≥ 0`. -/
theorem i9_I_mono (d : RespData l) (hm : 0 < d.m) (hβ : 0 ≤ d.β) : d.I 8 ≤ d.I 40 := by
  refine ciSup_mono (Set.finite_range _).bddAbove fun a => Finset.sum_le_sum fun b _ => ?_
  have hh : 0 ≤ d.h := div_nonneg hβ hm.le
  have hc : ∀ x, 0 ≤ d.mass x := fun x => mul_nonneg hh (sq_nonneg _)
  have hD : 0 ≤ d.D a b :=
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hc a)) (hc b))
  have h1 : 1 ≤ 1 + d.rho a b :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) (hc b)) hD

/-- The order-40 guard lies in the order-8 guard with the same constants. -/
theorem i9_guard_order {n : ℕ} (H : Matrix (Site l) (Site l) ℂ) (E γ q J Ac KV KI V : ℝ)
    (hγ : 0 < γ) (g : GridNodes n) (k : ℕ) :
    respGuardSet' H E γ q J Ac KV KI V 40 g k ⊆ respGuardSet' H E γ q J Ac KV KI V 8 g k := by
  rintro Z ⟨hdom, ⟨h1, h2, h3, h4, h5, h6⟩, hcap⟩
  refine ⟨hdom, ⟨h1, h2, h3, (i9_I_mono _ ?_ ?_).trans h4, h5, h6⟩, hcap⟩
  · show 0 < 1 / γ
    positivity
  · show 0 ≤ remVar γ (gridTime g k)
    exact (mul_pos hγ (Real.exp_pos _)).le

/-- The truncation level is monotone in the exponent for `N_g ≥ 1`. -/
theorem i9_truncCap_mono (d n : ℕ) {Ng D D' : ℝ} (hN : 1 ≤ Ng) (h : D ≤ D') :
    truncCap d n Ng D ≤ truncCap d n Ng D' := by
  unfold truncCap
  refine Real.sqrt_le_sqrt ?_
  have := Real.log_nonneg hN
  nlinarith

/-- The size conditions at a smaller exponent `A_F′ ≤ A_F` and a smaller `N₀`. -/
theorem i9_sizesAF {n : ℕ} {γ : ℝ} {g : GridNodes n} {Ng x N0 N AF AF' D : ℝ}
    (h : GridSizes l γ g Ng x N0 AF D) (hN : N ≤ Ng) (hA : AF' ≤ AF) :
    GridSizes l γ g Ng x N AF' D := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9⟩ := h
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hNg : 1 ≤ Ng := le_trans (by nlinarith) h5
  refine ⟨h1, h2, h3, hN, h5, h6.trans (Real.rpow_le_rpow_of_exponent_le hNg (by linarith)),
    h7, le_trans (i9_truncCap_mono _ _ hNg (max_le_max le_rfl (by linarith))) h8, h9⟩

/-- The run node at relative index `j` is the node `k₀ + j` of the grid, and every node time is
at most the last one. -/
theorem i9_time_le_end {n : ℕ} (g : GridNodes n) (k : ℕ) : gridTime g k ≤ gridTime g n :=
  g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right k n).trans (min_self n).ge))

/-- The root domain at every alive node of the run on the entrance event: at the start from the
entrance, after a step from `flow_rootAlong`. -/
theorem i9_rootDom (gp : GuardPar) (hq : gp.q < 1) (hq0 : 0 ≤ gp.q) (aH : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (Ng D : ℝ)
      (A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = gp →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → 0 ≤ r.t 0 → gridTime r.g n ≤ pVol l →
      (∀ ω ∈ A, (r.z₀ ω, r.t 0) ∈ rootDomain' (r.H0 ω) r.E r.γ) →
      ∀ ω ∈ A, ∀ j, (r.st ω j).1 = true →
        ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ := by
  obtain ⟨AF0, H⟩ := flow_rootAlong gp hq hq0 aH
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ r Ng D A hsz hE hgp hB ht0 hT h0 ω hω j hal => ?_⟩
  cases j with
  | zero => exact h0 ω hω
  | succ j => exact (H l n Ωs r Ng D ω j hsz hE hgp (hB ω) ht0 hT hal).1

/-- The caps of `log Im ν_a` on the order-8 guard along a grid, from the joint caps
(`derivCaps_state'`) and their grid form (`derivCaps_grid`): the cap hypotheses of the
stopped form of (6.1). -/
theorem i9_capLogIm (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (E γ Ng x J Ac KV KI : ℝ),
      0 < γ → γ ≤ 1 → 1 / γ ≤ (l : ℝ) ^ 2 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng →
      g.MeshCond Ng (2 * AF + 10) → x ^ 2 ≤ Ng → |E| ≤ 4 →
      (∀ ω, BaseMat (H0 ω) aH ((l : ℝ) ^ 2)) → gridTime g n ≤ pVol l →
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV KI ((l : ℝ) ^ 2) 8 g k,
        ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
          ContDiffAt ℝ 3
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z' ∧
          ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
            (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im) Z'‖ ≤
              Ng ^ AF) ∧
      (∀ ω k a, ∀ Z ∈ respGuardSet' (H0 ω) E γ q J Ac KV KI ((l : ℝ) ^ 2) 8 g k,
        |Real.log (rootField' (H0 ω) E γ (Z, gridTime g (k + 1)) a).im -
            Real.log (rootField' (H0 ω) E γ (Z, gridTime g k) a).im -
            (gridTime g (k + 1) - gridTime g k) *
              deriv (fun s => Real.log (rootField' (H0 ω) E γ (Z, s) a).im) (gridTime g k)| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k) ^ 2 ∧
        |laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g (k + 1)) a).im)
              Z -
            laplacianAt (fun Z'' => Real.log (rootField' (H0 ω) E γ (Z'', gridTime g k) a).im) Z| ≤
          Ng ^ AF * (gridTime g (k + 1) - gridTime g k)) := by
  obtain ⟨c, hc, a₀, a₂, C, hDS⟩ := derivCaps_state' q hq aH
  obtain ⟨AF0, H⟩ := derivCaps_grid c a₀ a₂ C hc
  refine ⟨AF0, fun AF hAF => ?_⟩
  obtain ⟨N0, H⟩ := H AF hAF
  refine ⟨N0, fun l _ n Ωs _ g H0 E γ Ng x J Ac KV KI hγ hγ1 hγV hN0 hlN hmesh hxN hE hB hT => ?_⟩
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  have hcap : ∀ (ω : GridSpace (Site l) n Ωs) (a : Site l) (k' : ℕ),
      ∀ Z' ∈ respGuardSet' (H0 ω) E γ q J Ac KV KI ((l : ℝ) ^ 2) 8 g k',
        JointCap (fun p => Real.log (rootField' (H0 ω) E γ (p.1, p.2) a).im) Z'
          (gridTime g k') (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂) := by
    intro ω a k' Z' hZ'
    have h0 : 0 ≤ gridTime g k' := chain_time_nonneg g k'
    have hs : gridTime g k' ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end g k').trans hT
    simpa only [Prod.mk.eta] using (hDS l (H0 ω) E γ ((l : ℝ) ^ 2) (gridTime g k') Z' (hB ω)
      hE hγ hγ1 hV1 hγV le_rfl h0 hs ⟨hZ'.1, hZ'.2.1.1, hZ'.2.2⟩ a a).1
  refine ⟨fun ω k a Z hZ => ?_, fun ω k a Z hZ => ?_⟩
  · exact (H l n g γ Ng x (respGuardSet' (H0 ω) E γ q J Ac KV KI ((l : ℝ) ^ 2) 8 g)
      (fun s Z'' => Real.log (rootField' (H0 ω) E γ (Z'', s) a).im) hγ hγ1 hN0 hlN hmesh hxN
      (hcap ω a) k Z hZ).1
  · obtain ⟨-, h2, h3, -, -⟩ := H l n g γ Ng x
      (respGuardSet' (H0 ω) E γ q J Ac KV KI ((l : ℝ) ^ 2) 8 g)
      (fun s Z'' => Real.log (rootField' (H0 ω) E γ (Z'', s) a).im) hγ hγ1 hN0 hlN hmesh hxN
      (hcap ω a) k Z hZ
    exact ⟨h2, h3⟩

end Anderson2D.Flow

namespace Anderson2D.Flow

open Anderson2D.Spatial

/-! ## Size, time and mass facts along the run -/

section RunEvents

variable {l : ℕ} [NeZero l]

/-- The size conditions of the stopped estimates of §6 (mesh `N_g^{−(2A_F+10)}`, cap `A_F + 4`)
from those of the run, at any `D`. -/
theorem i9_probeSizes {n : ℕ} {γ : ℝ} {g : GridNodes n} {Ng x N0 AF D : ℝ}
    (h : GridSizes l γ g Ng x N0 AF D) :
    1 ≤ Ng ∧ g.MeshCond Ng (2 * AF + 10) ∧
      truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x := by
  obtain ⟨-, -, -, -, h5, h6, -, h8, -⟩ := h
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hNg : 1 ≤ Ng := le_trans (by nlinarith) h5
  exact ⟨hNg, h6.trans (Real.rpow_le_rpow_of_exponent_le hNg (by linarith)),
    le_trans (i9_truncCap_mono _ _ hNg (le_max_right _ _)) h8⟩

omit [NeZero l] in
/-- The span of a run inside `[0, p]` is at most `1 + log V`. -/
theorem i9_logV {n : ℕ} (g : GridNodes n) (k₀ : ℕ) (hgn : gridTime g n ≤ pVol l) :
    gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
  have := chain_time_nonneg g k₀
  unfold pVol at hgn
  linarith

/-- `Im ν > 0` on the root domain of `H₀ + diag Z`. -/
theorem i9_y_pos {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    ∀ a, 0 < (stateData' H0 E γ p).y a := by
  obtain ⟨ν, q, hν⟩ := hp
  obtain ⟨-, hrf⟩ := rootField_eq' hH hν hγ
  intro a
  show 0 < (rootField' H0 E γ p a).im
  rw [hrf]
  exact hν.1.2.2 a

/-- The masses of row M1 are ordered: `0 < m₋ ≤ m₊`. -/
theorem i9_masses (ym Cm κm κp : ℝ) (hym : 0 < ym) (hκ : 0 < κm) :
    0 < mloM1 ym κm ∧ mloM1 ym κm ≤ mhiM1 ym Cm κm κp := by
  have hw : 0 < kapW κm / 2 := by
    have : 0 < kapW κm := lt_min hκ (by norm_num)
    linarith
  have hE : 0 ≤ |Cm| * (2 * kapE κp) := by
    unfold kapE
    have : (4 : ℝ) ≤ max κp 4 := le_max_right _ _
    positivity
  refine ⟨by unfold mloM1; positivity, ?_⟩
  unfold mloM1 mhiM1
  have h1 : 0 ≤ ym * (kapW κm / 2) / 2 := by positivity
  nlinarith [mul_nonneg hE h1]

end RunEvents

end Anderson2D.Flow

namespace Anderson2D.Flow

open Anderson2D.Spatial

/-! ## Node lemmas for the spatial estimates along the run -/

section NodeLemmas

variable {l : ℕ} [NeZero l]

/-- A grid step inside the grid is positive and at most the mesh. -/
theorem i9_step {n : ℕ} (g : GridNodes n) {a : ℕ} (ha : a < n) :
    gridTime g a < gridTime g (a + 1) ∧ gridTime g (a + 1) - gridTime g a ≤ g.mesh := by
  have e1 : gridTime g (a + 1) = g.time (⟨a, ha⟩ : Fin n).succ := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_succ]
    omega
  have e0 : gridTime g a = g.time (⟨a, ha⟩ : Fin n).castSucc := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  rw [e1, e0]
  exact ⟨g.strictMono Fin.castSucc_lt_succ,
    le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove (⟨a, ha⟩ : Fin n)⟩

omit [NeZero l] in
/-- Comparability is monotone in the window `(κ₋, κ₊)`. -/
theorem i9_comp_mono (G : Spatial.CellGrid l) {κa κb κa' κb' ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (ha : κa' ≤ κa) (hb : κb ≤ κb') (h : G.Comparable κa κb ℓ) : G.Comparable κa' κb' ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz κa κb ℓ →
      Spatial.ArcComparable cz κa' κb' ℓ := by
    intro k cz hc i
    obtain ⟨a, len, h0, hl, hiff, hor, hle⟩ := hc i
    exact ⟨a, len, h0, hl, hiff, hor.imp_left ((mul_le_mul_of_nonneg_right ha hℓ).trans),
      hle.trans (mul_le_mul_of_nonneg_right hb hℓ)⟩
  exact ⟨key _ h.1, key _ h.2⟩

/-- (9.2) is monotone in the error. -/
theorem i9_empErr_mono {d : RespData l} {m : ℂ} {ρ₀ e e' : ℝ} (h : EmpErr d m ρ₀ e)
    (he : e ≤ e') : EmpErr d m ρ₀ e' := fun x₀ y₀ R hR =>
  (h x₀ y₀ R hR).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg R))

/-- The grid form is nonnegative for nonnegative masses. -/
theorem i9_form_nonneg (G : Spatial.CellGrid l) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (f : Site l → ℝ) : 0 ≤ G.form c f := by
  unfold Spatial.CellGrid.form
  refine add_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
    (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- The form bounds (9.1) are monotone in the constants. -/
theorem i9_fb_mono {d : RespData l} {G : Spatial.CellGrid l} {b B b' B' : ℝ}
    (hc : ∀ a, 0 ≤ d.mass a) (h : FormBounds d G b B) (hb : b' ≤ b) (hB : B ≤ B') :
    FormBounds d G b' B' := fun f =>
  ⟨(mul_le_mul_of_nonneg_right hb (i9_form_nonneg G hc f)).trans (h f).1,
    (h f).2.trans (mul_le_mul_of_nonneg_right hB (i9_form_nonneg G hc f))⟩

/-- Requirement R5: for positive masses the energy of the node data `(c, D)` is `fᵀ𝓛f`. -/
theorem i9_lap_energy (d : RespData l) (hc : ∀ a, 0 < d.mass a) (f : Site l → ℝ) :
    (SpatialData.ofResp d).energy f = lapForm d f := by
  have eLap : (SpatialData.ofResp d).Lap = d.Lap := by
    have hc' : ∀ a, d.mass a ≠ 0 := fun a => (hc a).ne'
    ext a e
    simp only [SpatialData.Lap, RespData.Lap, SpatialData.ofResp]
    rw [Matrix.sub_apply, Matrix.sub_apply]
    congr 1
    simp only [of_apply, RespData.T0, RespData.D]
    by_cases hm0 : d.m = 0
    · simp [hm0]
    · field_simp [hc' a, hc' e, hm0]
  rw [SpatialData.energy, eLap, lapForm]

/-- Requirement R5: the node data of a Markov state are Markov. -/
theorem i9_markov (d : RespData l) (hc : ∀ a, 0 < d.mass a) (hP : ∀ a, ∑ b, d.P a b = 1)
    (hD0 : ∀ a b, 0 ≤ d.D a b) (hDs : ∀ a b, d.D a b = d.D b a) :
    (SpatialData.ofResp d).IsMarkov := by
  refine ⟨hc, ?_, fun a b => hD0 a b, fun a => ?_⟩
  · ext a b
    simp [SpatialData.ofResp, hDs]
  · rw [← hP a]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [SpatialData.ofResp, RespData.P, mul_comm]

/-- Without returns the jump pairing vanishes, so the good event of the stopped comparison
gives (6.14) at every node up to the stop. -/
theorem i9_compare_of_good (T : Track l) (hret : T.ret = ∅) (e X : ℝ) (k K' : ℕ) (hX : X ≤ e)
    (hk : k ≤ K')
    (h : ¬ ∃ t, 0 < t ∧ t ≤ K' ∧ ∃ w z, T.Admissible t w ∧ T.Admissible t z ∧
      X * Real.sqrt (T.action t w * T.action t z) < |T.gridMart t w z|) :
    T.CompareHyp e k := by
  intro t ht htk w z hw hz
  have hj : T.jumpPair t w z = 0 := by
    unfold Track.jumpPair
    rw [hret]
    simp
  rw [hj, add_zero]
  push Not at h
  exact (h t ht (htk.trans hk) w z hw hz).trans
    (mul_le_mul_of_nonneg_right hX (Real.sqrt_nonneg _))

/-- `𝔪 ≥ m₀` from `p ≤ c_vol𝔪` with `c_vol ≤ 1/max(m₀, 1)`. -/
theorem i9_m0 {γ cvol m₀ : ℝ} (hγ : 0 < γ) (hvol : pVol l ≤ cvol / γ)
    (hcv : cvol ≤ 1 / max m₀ 1) : m₀ ≤ 1 / γ := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hp : 1 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
    linarith
  have hγc : γ ≤ cvol := by
    have h := hp.trans hvol
    rwa [le_div_iff₀ hγ, one_mul] at h
  have hM : 0 < max m₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcM : cvol * max m₀ 1 ≤ 1 := by rwa [le_div_iff₀ hM] at hcv
  rw [le_div_iff₀ hγ]
  nlinarith [le_max_left m₀ 1]

/-- On the good event of the cell masses, the band stop does not come before an alive node:
`j ≤ τ ∧ σ` when no band failure occurs before `j`. -/
theorem i9_le_band {n : ℕ} {Ω : Type*} (bad : ℕ → Ω → Prop) (ω : Ω) {j t k₀ : ℕ} (hj : j ≤ t)
    (hn : k₀ + t ≤ n) (hgood : ∀ j' < j, ¬ bad j' ω) : j ≤ min t (firstBad bad n ω) := by
  refine le_min hj ?_
  by_contra hlt
  push Not at hlt
  rcases (firstBad_le_iff bad n ω (firstBad bad n ω)).1 le_rfl with h | ⟨i, hi, -, hb⟩
  · omega
  · exact hgood i (by omega) hb

/-- The context of the run at a smaller `N₀`, another `D′ ≤ A_F + 2` and a larger `c_vol`. -/
theorem i9_contRun_mod {qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst : ℝ} {low : Finset ℕ}
    {K : ℕ → ℝ} {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {r : Run l n Ωs} {Ng N0 AF D cvol i : ℝ} {m : ℂ} {G : Spatial.CellGrid l}
    {Gs : ℕ → Spatial.CellGrid l} {τ : GridSpace (Site l) n Ωs → ℕ}
    {A : Set (GridSpace (Site l) n Ωs)}
    (h : ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
      Gs τ A) {N0' D' cvol' : ℝ} (hN : N0' ≤ Ng) (hD : D ≤ AF + 2) (hD' : D' ≤ AF + 2)
    (hc : cvol ≤ cvol') :
    ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0' AF D' cvol' i m G
      Gs τ A := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩, h17⟩ := h
  exact ⟨⟨chain_sizes h1 hN hD D' hD', h2, h3, h4,
    h5.trans (div_le_div_of_nonneg_right hc h1.1.le), h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16⟩, h17⟩

end NodeLemmas

end Anderson2D.Flow

namespace Anderson2D.Flow

open Anderson2D.Spatial

/-! ## Arithmetic of the rows -/

section Rows

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `e_geo > 0`. -/
theorem egeo_pos {ym κm κp : ℝ} (hym : 0 < ym) (hκ : 0 < κm) : 0 < egeo ym κm κp := by
  have h1 : 0 < kapW κm := lt_min hκ (by norm_num)
  have h2 : (4 : ℝ) ≤ kapE κp := le_max_right _ _
  unfold egeo
  positivity

omit [NeZero l] in
/-- `ℓ_t = 𝔪e^{t/2} ≥ 1` for `γ ≤ 1`, `t ≥ 0`. -/
theorem i9_ell_one {γ t : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ht : 0 ≤ t) :
    1 ≤ Spatial.ellAt (1 / γ) t := by
  unfold Spatial.ellAt
  have h1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by linarith))

/-- `ℓ_t ≥ 1/γ ≥ p/c_vol ≥ 2` for `c_vol ≤ 1/2` (row ℓ). -/
theorem i9_ell_two {γ cvol t : ℝ} (hγ : 0 < γ) (hvol : pVol l ≤ cvol / γ) (hcv : cvol ≤ 1 / 2)
    (ht : 0 ≤ t) : 2 ≤ Spatial.ellAt (1 / γ) t := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hp : 1 ≤ pVol l := by
    unfold pVol
    have := Real.log_nonneg (one_le_pow₀ (n := 2) hl1)
    linarith
  have h1 : 2 ≤ 1 / γ := by
    have h := hp.trans hvol
    rw [le_div_iff₀ hγ, one_mul] at h
    rw [le_div_iff₀ hγ]
    linarith
  unfold Spatial.ellAt
  have h2 : 1 ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
  nlinarith

omit [NeZero l] in
/-- Row Cmp: `C(√X + X) ≤ c/2` for `0 < c ≤ 1`, `0 ≤ X ≤ (c/(4C + 4))²`, `C ≥ 0`. -/
theorem i9_small {C X c : ℝ} (hC : 0 ≤ C) (hX0 : 0 ≤ X) (hc : 0 < c) (hc1 : c ≤ 1)
    (hX : X ≤ (c / (4 * C + 4)) ^ 2) : C * (Real.sqrt X + X) ≤ c / 2 := by
  have h4 : 0 < 4 * C + 4 := by linarith
  have hs : Real.sqrt X ≤ c / (4 * C + 4) := by
    rw [← Real.sqrt_sq (div_pos hc h4).le]
    exact Real.sqrt_le_sqrt hX
  have hs1 : c / (4 * C + 4) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ h4 (by norm_num)]
    linarith
  have hXs : X ≤ Real.sqrt X := by
    have h1 : Real.sqrt X ≤ 1 := hs.trans (hs1.trans (by norm_num))
    calc X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0).symm
      _ ≤ Real.sqrt X * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt X := mul_one _
  have hC4 : C * (c / (4 * C + 4)) ≤ c / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ h4 (by norm_num)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs hC, mul_le_mul_of_nonneg_left hXs hC]

omit [NeZero l] in
/-- Rows Ma, Mη, Wi: `2C(√(pJγ) + J√γ) ≤ c` for `pγ ≤ (c/(4CJ + 1))²`, `p, J ≥ 1`. -/
theorem i9_small2 {C J γ p c : ℝ} (hC : 0 ≤ C) (hJ : 1 ≤ J) (hγ : 0 ≤ γ) (hp : 1 ≤ p)
    (hc : 0 ≤ c) (hX : p * γ ≤ (c / (4 * C * J + 1)) ^ 2) :
    2 * C * (Real.sqrt (p * J * γ) + J * Real.sqrt γ) ≤ c := by
  have h4 : 0 < 4 * C * J + 1 := by nlinarith
  have hs : Real.sqrt (p * γ) ≤ c / (4 * C * J + 1) := by
    rw [← Real.sqrt_sq (div_nonneg hc h4.le)]
    exact Real.sqrt_le_sqrt hX
  have hJ0 : 0 ≤ J := by linarith
  have hsJ : Real.sqrt J ≤ J := by
    rw [Real.sqrt_le_left hJ0]
    nlinarith
  have e1 : Real.sqrt (p * J * γ) = Real.sqrt J * Real.sqrt (p * γ) := by
    rw [← Real.sqrt_mul hJ0]
    ring_nf
  have hγs : Real.sqrt γ ≤ Real.sqrt (p * γ) := Real.sqrt_le_sqrt (by nlinarith)
  have hsn : 0 ≤ Real.sqrt (p * γ) := Real.sqrt_nonneg _
  have hfin : 4 * C * J * (c / (4 * C * J + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ h4]
    nlinarith
  rw [e1]
  have h1 : Real.sqrt J * Real.sqrt (p * γ) ≤ J * Real.sqrt (p * γ) :=
    mul_le_mul_of_nonneg_right hsJ hsn
  have h2 : J * Real.sqrt γ ≤ J * Real.sqrt (p * γ) := mul_le_mul_of_nonneg_left hγs hJ0
  have h3 : 4 * C * J * Real.sqrt (p * γ) ≤ 4 * C * J * (c / (4 * C * J + 1)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

omit [NeZero l] in
/-- A positive lower bound of finitely many positive numbers: `1/(1 + Σ_W 1/f) ≤ f w`. -/
theorem i9_inv_sum (W : Finset ℝ) (f : ℝ → ℝ) (hf : ∀ w ∈ W, 0 < f w) :
    0 < 1 / (1 + ∑ v ∈ W, 1 / f v) ∧ ∀ w ∈ W, 1 / (1 + ∑ v ∈ W, 1 / f v) ≤ f w := by
  have hS : 0 ≤ ∑ v ∈ W, 1 / f v := Finset.sum_nonneg fun v hv => (one_div_pos.2 (hf v hv)).le
  refine ⟨by positivity, fun w hw => ?_⟩
  have h1 : 1 / f w ≤ ∑ v ∈ W, 1 / f v :=
    Finset.single_le_sum (f := fun v => 1 / f v)
      (fun v hv => (one_div_pos.2 (hf v hv)).le) hw
  rw [div_le_iff₀ (by positivity)]
  have hfw := hf w hw
  rw [div_le_iff₀ hfw] at h1
  nlinarith

/-- (9.7) is monotone in `C_ε` and `R_*`. -/
theorem i9_compact_mono {d : RespData l} {G : Spatial.CellGrid l} {ε C C' w R R' : ℝ}
    (h : Compact d G ε C w R) (hC : C ≤ C') (hR : R ≤ R') : Compact d G ε C' w R' := by
  refine ⟨fun f => (h.1 f).trans ?_, fun R'' hR'' => h.2 R'' (hR.trans hR'')⟩
  have : 0 ≤ ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ cellSet G I, d.mass a * |f a|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- The context of the run at the widened window `κ′`. -/
theorem i9_contRun_widen {qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst : ℝ}
    {low : Finset ℕ} {K : ℕ → ℝ} {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {r : Run l n Ωs} {Ng N0 AF D cvol i : ℝ} {m : ℂ} {G : Spatial.CellGrid l}
    {Gs : ℕ → Spatial.CellGrid l} {τ : GridSpace (Site l) n Ωs → ℕ}
    {A : Set (GridSpace (Site l) n Ωs)}
    (h : ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH κm' κp' ηst low K l r Ng N0 AF D cvol i m G
      Gs τ A) :
    ContRun' qin εi Kf Cm ym ρ₀ ei b B κm κp aH (kapW κm) (kapE κp) ηst low K l r Ng N0 AF D
      cvol i m G Gs τ A := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩, h17, h18,
    h19, h20, h21⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun j => ?_, h15, h16⟩, h17,
    le_rfl, h18.trans (h19.trans h20), le_rfl, h21⟩
  have hℓ : 0 ≤ Spatial.ellAt (1 / r.γ) (r.t j) := by
    unfold Spatial.ellAt
    have := h1.1
    positivity
  exact i9_comp_mono _ hℓ h18 h20 (h14 j)

end Rows

end Anderson2D.Flow
