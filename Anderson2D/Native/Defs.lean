module

public import Anderson2D.Flow.Continuation9
public import Anderson2D.Sampling.AuxSampling
public import Anderson2D.Variation.Experiment
public import Anderson2D.Sharp.Schedule

/-!
# The native evolution: objects

The regularized root of (40.6) and its scattering matrix, the terminal law of the auxiliary
sampling, the output (40.7), (40.17) of the native evolution, the sharp entry data of
Proposition 19 as a hypothesis, and the conclusion of Proposition 26 with its use in the terminal
hypothesis (41.1).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary

noncomputable section

namespace Anderson2D.Native

open Anderson2D.Spatial

/-! ### The regularized root (40.6) in physical units -/

variable {L : ℕ} [NeZero L]

/-- The pencil `Ĥ − E + zD − iδ − η[ν]` with `D = diag a` (physical units of (40.6),
`η = β/Y²`). -/
def ctPencil (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η : ℝ) (z : ℂ)
    (ν : Site L → ℂ) : Matrix (Site L) (Site L) ℂ :=
  H.map (fun t => (t : ℂ)) - (E : ℂ) • 1 + z • diagonal (fun x => ((a x : ℝ) : ℂ)) -
    (Complex.I * δ) • 1 - (η : ℂ) • diagonal ν

/-- `ν` is a root of (40.6): the pencil is invertible, `Im ν ≥ 0` and `ν = diag G`. -/
def IsCtRoot (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η : ℝ) (z : ℂ)
    (ν : Site L → ℂ) : Prop :=
  IsUnit (ctPencil H a E δ η z ν).det ∧ (∀ x, 0 ≤ (ν x).im) ∧
    ∀ x, ν x = (ctPencil H a E δ η z ν)⁻¹ x x

/-- The root of (40.6) (`0` if there is none). -/
def ctRoot (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η : ℝ) (z : ℂ) :
    Site L → ℂ := by
  classical
  exact if h : ∃ ν, IsCtRoot H a E δ η z ν then h.choose else 0

/-- `S_g = I + 2i √D G √D` with `G` the inverse pencil at the root, `z = −i`
(physical units of `S_g` before (40.17)). -/
def ctScat (H : Matrix (Site L) (Site L) ℝ) (a : Site L → ℝ) (E δ η : ℝ) :
    Matrix (Site L) (Site L) ℂ :=
  1 + (2 * Complex.I) •
    (diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) *
      (ctPencil H a E δ η (-Complex.I) (ctRoot H a E δ η (-Complex.I)))⁻¹ *
      diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)))

/-! ### The terminal law and the native output -/

/-- The pointwise properties of the shift map of Lemma 24 at `ε = 1/2`. -/
def CtShiftProps (M : ℝ) (L : ℕ) [NeZero L] (c₀ : Site L)
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) : Prop :=
  Measurable Φ ∧ (∀ w z, (Φ w).1 z ≠ 0 → z ∈ candSet L (candPeriod M) c₀) ∧
    (∀ w z, |(Φ w).1 z| ≤ markProb M * Real.exp (-transP M + transP M / 2)) ∧
    (∀ w z, (Φ w).2 z = 0 ∨ (z ∈ candSet L (candPeriod M) c₀ ∧ (Φ w).2 z = markProb M))

/-- The terminal law: native variables of variance `M⁻¹ − r`, coins, a fresh increment of
variance `r`, mapped to (terminal potential, strengths). -/
def ctTermLaw (M : ℝ) (L : ℕ) [NeZero L]
    (Φ : (Site L → ℝ) × (Site L → ℝ) → (Site L → ℝ) × (Site L → ℝ)) :
    Measure ((Site L → ℝ) × (Site L → ℝ)) :=
  (((Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal (M⁻¹ - reserveVar M))).prod
      (Measure.pi fun _ : Site L => unifLaw (1 / 2))).prod
    (Measure.pi fun _ : Site L => gaussianReal 0 (Real.toNNReal (reserveVar M)))).map
    (fun p => (p.1.1 + (Φ p.1).1 + p.2, (Φ p.1).2))

/-- The native output (40.7), (40.17) on the terminal law: there are `C_* > 0` and an order `n`
such that for large `M` and every admissible cell choice there is `Y ∈ [c_κ, C_κ log M]`,
`Y ≍ h(E)`, with: (O1) the energy bound, (O2) the entry bound, (O3) contraction at
nonnegative strengths (by (40.6)), for the regularizer
`δ = η_f^{100(n+100)}`. -/
def CtNativeOut (κ C₀ C c cκ Cκ : ℝ) : Prop :=
  ∃ Cs : ℝ, 0 < Cs ∧ ∃ n : ℕ, ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M cc.E ≤ Y ∧
      Y ≤ Cκ * height M cc.E ∧
    ∀ (L : ℕ) [NeZero L], L = auxSide M → ∀ c₀ : Site L,
    ∀ Φ, CtShiftProps M L c₀ Φ →
      Integrable (fun w : (Site L → ℝ) × (Site L → ℝ) => ∑ x, ∑ y, chordSq L x y *
          ‖ctScat (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M) y x‖ ^ 2)
          (ctTermLaw M L Φ) ∧
      ((L : ℝ) ^ 2)⁻¹ * ∫ w, (∑ x, ∑ y, chordSq L x y *
          ‖ctScat (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M) y x‖ ^ 2)
          ∂(ctTermLaw M L Φ) ≤ Cs * (trialMass M / Y) ∧
      ctTermLaw M L Φ {w | ∃ x,
          etaF M ^ (-(1 / 30 : ℝ)) <
            ‖ctRoot (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M)
                (-Complex.I) x‖ +
              1 / (ctRoot (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M)
                (-Complex.I) x).im} ≤
        ENNReal.ofReal (3 * ((L : ℝ) ^ 2) ^ (-60 : ℝ) + Cs * etaF M ^ 20) ∧
      ∀ w : (Site L → ℝ) × (Site L → ℝ), (∀ x, 0 ≤ w.2 x) →
        OpNormLe (ctScat (torusHam L w.1) w.2 cc.E (etaF M ^ (100 * (n + 100))) (etaF M)) 1

/-! ### The sharp entry hypothesis -/

/-- The scaled native matrix `H⁰ = Y(Ĥ − E)` at a native potential `v`. -/
def ctNative (Y E : ℝ) (v : Site L → ℝ) : Matrix (Site L) (Site L) ℂ :=
  (Y : ℂ) • ((torusHam L v).map (fun t => (t : ℂ)) - (E : ℂ) • 1)

/-- The data (23.4)–(23.6) at time `j` for the base `H⁰` and `Z = 0`, at energy `0` and
`𝔪 = 1/γ`, in the form of the entrance conditions of §9.1.2. -/
def SharpData (H0 : Matrix (Site L) (Site L) ℂ) (γ j qg Cent Cm ρ₀ e b B κm κp : ℝ) (m : ℂ)
    (G : Spatial.CellGrid L) (k : ℕ) (Ck : ℝ) : Prop :=
  ((0 : Site L → ℝ), j) ∈ rootDomain' H0 0 γ ∧
    EntranceLow (stateData' H0 0 γ (0, j)) j qg Cent (Real.exp Cent) Cm 1 m ρ₀ e b B κm κp G
      {0, 60} (fun _ => Cent) ∧
    EntranceHigh (stateData' H0 0 γ (0, j)) k Ck G

/-- Proposition 19 (transmission row) as a hypothesis: constants `c_κ, C_κ`
and the data constants, then any order `m' ≥ m₀` with its constant, then any accuracy `ε`
and any `R`, then for large `M` and every `E ∈ I_{κ/2}` a height `Y` and a deterministic
time `j ∈ [R log M, C_κ M D^{−.0001}]`, a profile `m`, a cell grid and a measurable set of
native potentials at `j` on which the data hold, whose complement has probability at most
`V_*^{−60}` under the native law at `j` (i.i.d. Gaussian of variance `𝔪⁻¹(1 − e^{−j}/Y)` on
the side `L_*`). -/
def SharpEntryHyp (κ : ℝ) : Prop :=
  ∃ cκ Cκ : ℝ, 0 < cκ ∧ cκ ≤ Cκ ∧
  ∃ qg Cent Cm ρ₀ b B κm κp : ℝ, 0 ≤ qg ∧ qg < 1 ∧ 0 ≤ Cent ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 / 16 ∧
    0 < b ∧ b ≤ B ∧ 0 < κm ∧ κm ≤ κp ∧
  ∃ m₀ : ℕ, ∀ m' : ℕ, m₀ ≤ m' → ∃ Cm' : ℝ, ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ M₀ : ℝ,
  ∀ M : ℝ, M₀ ≤ M → ∀ E : ℝ, |E| ≤ 4 - κ / 2 →
  ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M E ≤ Y ∧ Y ≤ Cκ * height M E ∧
  ∃ j : ℝ, R * Real.log M ≤ j ∧ j ≤ Cκ * lastTime M ∧
  ∀ (L : ℕ) [NeZero L], L = hostSide .transmission M →
  ∃ (m : ℂ) (G : Spatial.CellGrid L) (S : Set (Site L → ℝ)), MeasurableSet S ∧
    (∀ v ∈ S, SharpData (ctNative Y E v) (Y / trialMass M) j qg Cent Cm ρ₀ ε b B κm κp m G m'
      Cm') ∧
    (Measure.pi fun _ : Site L =>
        gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-j) / Y) / trialMass M))) Sᶜ ≤
      ENNReal.ofReal (((L : ℝ) ^ 2) ^ (-60 : ℝ))

/-! ### The budget output and the terminal hypothesis -/

/-- The conclusion of Proposition 26: `C_in, C_box` before `C_N, C'_box, A₀`;
for large `M` and every admissible cell choice a height `Y` in the range of `c_κ, C_κ`, and
(36.2) at time zero on the reference torus `N = P_*⌈e^{C_N K}/P_*⌉`, `l₀ = ⌈e^{C'_box K}⌉`. -/
def CtBudgetOut (χ : ℝ → ℝ) (κ C₀ C c D₁ D₂ Db cκ Cκ : ℝ) : Prop :=
  ∃ Cin Cbox : ℝ, 0 < Cin ∧ 0 < Cbox ∧ ∀ CN Cb' A₀ : ℝ, 0 < Cb' → Cb' < CN → 0 < A₀ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M →
    ∀ cc : CellChoice (cellSide M), CellAdmissible κ C₀ C c M cc →
    ∃ Y : ℝ, cκ ≤ Y ∧ Y ≤ Cκ * Real.log M ∧ cκ * height M cc.E ≤ Y ∧
      Y ≤ Cκ * height M cc.E ∧
    ∀ (N : ℕ) [NeZero N], N = refSide M CN (trialMass M / Y) → ∀ c₀ : Site N,
    BudgetHyp (stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac (1, 0))
      (fun w => scatMatrix (torusHam N w.1) w.2 cc.E 0) Cin Cbox (trialMass M / Y) A₀
      (Real.log M) ⌈Real.exp (Cb' * (trialMass M / Y))⌉₊

end Anderson2D.Native
