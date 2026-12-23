module

public import Anderson2D.Statement.Plane
public import Anderson2D.Statement.Fractional
public import Anderson2D.Spectral.Measurable
public import Anderson2D.Count.LargeState
public import Anderson2D.Count.Fraction
public import Anderson2D.Count.SmallState
public import Anderson2D.Native.Interval1
public import Anderson2D.PathWarm.Defs

/-!
# The window density on tori: definitions

The short field (48.3) [win:short], the Poisson diagonal and the density bound (48.2) [win:den] on
tori, §48.1 [win:mass].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal
open Anderson2D.Native Anderson2D.Sharp Anderson2D.Flow Anderson2D.Spatial Anderson2D.Boundary

noncomputable section

namespace Anderson2D

variable {l : ℕ} [NeZero l]

/-- The comparison side `N = 10⌈M^{200}⌉` of §48.1 [win:mass]. -/
def compSide (M : ℝ) : ℕ := 10 * ⌈M ^ 200⌉₊

/-- (48.3) [win:short] at one sample of the side-`N` torus. -/
def shortField_good (N : ℕ) [NeZero N] (M E t c₀ C₀ : ℝ) (ω : Site N → ℝ) : Prop :=
  ∃ (f : Site N → ℂ) (F : Matrix (Site N) (Site N) ℂ),
    (hamiltonian M ω - (E : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
        ((t / M : ℝ) : ℂ) • Matrix.diagonal f) * F = 1 ∧
    (∀ x, f x = F x x) ∧ ∀ x, c₀ * height M E ≤ (f x).im ∧ ‖f x‖ ≤ C₀ * height M E

/-- (48.3) [win:short] outside probability `δ` on a set `A` of energies: `c₀, C₀` are fixed, the
threshold in `M` may depend on the width `t` and on `δ`. -/
def shortField_on (A : ℝ → ℝ → Set ℝ) (c₀ C₀ : ℝ) : Prop :=
  ∀ t δ : ℝ, 0 < t → t ≤ 1 → 0 < δ → ∃ M₀ : ℝ, 1 < M₀ ∧
    ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ A M t, ∀ (N : ℕ) [NeZero N], N = compSide M →
      noiseLaw N {ω | ¬ shortField_good N M E t c₀ C₀ ω} ≤ ENNReal.ofReal δ

/-- (48.3) [win:short] on `I_κ` with probability tending to one. -/
def ShortFieldHyp (κ : ℝ) : Prop :=
  ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧ shortField_on (fun _ _ => bulk κ) c₀ C₀

/-- `Im G_xx(E + iτ)`, the Poisson average of the spectral measure at `x`, §48.1 [win:mass]. The
matrix is invertible for `τ ≠ 0`, since the Hamiltonian is Hermitian. -/
def poissonDiag {l : ℕ} [NeZero l] (M E τ : ℝ) (ω : Site l → ℝ) (x : Site l) : ℝ :=
  ((hamiltonian M ω - ((E : ℂ) + (τ : ℂ) * Complex.I) •
    (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im

/-- (48.2) [win:den] on every torus of side at least `e^{BK_E}`: the constants `c_a, C_a` do not
depend on `B`, the threshold in `M` does. -/
def TorusDensityTarget : Prop :=
  ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ B : ℝ, 0 < B →
    ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ E ∈ bulk κ, ∀ (l : ℕ) [NeZero l],
      Real.exp (B * scale M E) ≤ (l : ℝ) → ∀ cLow cHigh : ℝ,
        c * height M E ^ 2 / M ≤
            (∫ ω, (torusCounts (l := l) M a E cLow cHigh ω).total ∂noiseLaw l) / (l : ℝ) ^ 2 ∧
          (∫ ω, (torusCounts (l := l) M a E cLow cHigh ω).total ∂noiseLaw l) / (l : ℝ) ^ 2 ≤
            C * height M E ^ 2 / M

end Anderson2D
