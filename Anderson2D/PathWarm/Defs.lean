module

public import Anderson2D.Fourier.Torus
public import Anderson2D.Free.Gap
public import Anderson2D.Free.Root
public import Anderson2D.Evol.Reference

/-!
# The free estimates of the transition window

The window (19.1) [ts:range] in base `𝔟`, the height `h(E)`, the free spectral parameter and
the predicates of (19.2) [ts:root], (19.3) [ts:freq] and (19.6) [ts:convert] that make up the
free part of Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol

noncomputable section

namespace Anderson2D.PathWarm

/-! ### The window and the free predicates -/

/-- The transition window (19.1) [ts:range] in base `𝔟`, with the factor `1/2` at the lower
end: `𝔟^{−.003}/2 ≤ |E| ≤ 4 − κ/2`. -/
def TsWindow (κ 𝔟 E : ℝ) : Prop := 𝔟 ^ (-(0.003 : ℝ)) / 2 ≤ |E| ∧ |E| ≤ 4 - κ / 2

/-- The height `h(E) = 1 + log₊(1/(|E| + 𝔪⁻¹))` of §1 at size `𝔪`. -/
def heightFn (𝔪 E : ℝ) : ℝ := 1 + max 0 (Real.log (1 / (|E| + 1 / 𝔪)))

/-- The spectral parameter `z = E + γm = α + iη` of the free root at `γ = 1/𝔪`. -/
def freeZ (𝔪 E : ℝ) (m : ℂ) : ℂ := (E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m

/-- (19.2) [ts:root] at size `𝔪` with constants `c, C`: `|Re m| ≤ C`, `c h(E) ≤ Y ≤ C h(E)`,
`|m| ≤ CY`, `|α − E| ≤ C/𝔪` and `c|E| ≤ |α| ≤ C|E|`, `Y = Im m`, `α = Re z`. -/
def TsRoot (𝔪 E : ℝ) (m : ℂ) (c C : ℝ) : Prop :=
  |m.re| ≤ C ∧ c * heightFn 𝔪 E ≤ m.im ∧ m.im ≤ C * heightFn 𝔪 E ∧ ‖m‖ ≤ C * m.im ∧
    |(freeZ 𝔪 E m).re - E| ≤ C / 𝔪 ∧ c * |E| ≤ |(freeZ 𝔪 E m).re| ∧
    |(freeZ 𝔪 E m).re| ≤ C * |E|

/-- The second moment `E|X|² = Σ_x γ|F_{0x}|²|x|²` of a shortest lift of a `P₀` step of §19.1. -/
def freeStepVar (L : ℕ) [NeZero L] (γ : ℝ) (z : ℂ) : ℝ :=
  ∑ x : Site L, γ * ‖freeKernel L z 0 x‖ ^ 2 *
    ((cyclicDist x.1 0 : ℝ) ^ 2 + (cyclicDist x.2 0 : ℝ) ^ 2)

/-- The first two bounds of (19.3) [ts:freq] at size `𝔪`, at every frequency:
`1 − Re Q̂₀(ξ) ≥ c` and `1 + P̂₀(ξ) ≥ c`. -/
def TsGapAux (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (c : ℝ) : Prop :=
  ∀ ξ : Site L, c ≤ 1 - (freeQhat L (1 / 𝔪) (freeZ 𝔪 E m) ξ).re ∧
    c ≤ 1 + (freePhat L (1 / 𝔪) (freeZ 𝔪 E m) ξ).re

/-- The rest of (19.3) [ts:freq] at size `𝔪`: `a₀(ξ) ≥ c` for `|ξ| ≥ 𝔪^{−3/4}`,
`cY⁻¹min(1, v²) ≤ a₀ ≤ CY⁻¹v²` with `v = |ξ|/η`, and `E|X|² ≤ C(Yη²)⁻¹`. -/
def TsGapOrig (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (c C : ℝ) : Prop :=
  (∀ ξ : Site L,
    let z := freeZ 𝔪 E m
    let v := freqNorm L ξ / z.im
    let a₀ := 1 - (freePhat L (1 / 𝔪) z ξ).re
    (𝔪 ^ (-(3 / 4 : ℝ)) ≤ freqNorm L ξ → c ≤ a₀) ∧ c * min 1 (v ^ 2) / m.im ≤ a₀ ∧
      a₀ ≤ C * v ^ 2 / m.im) ∧
  freeStepVar L (1 / 𝔪) (freeZ 𝔪 E m) ≤ C / (m.im * (freeZ 𝔪 E m).im ^ 2)

/-- The initial fourth moment `J(0) = Y^{−3}Σ_x|F_{0x}|⁴` of (19.6) [ts:convert] at size `𝔪`. -/
def freeJ0 (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) : ℝ :=
  (clData (l := L) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).J 0

/-- The free estimates of Proposition 15 [ts:clean]: the rest of (19.3) at `𝔪`, and at every
size `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪` and free root there, (19.2), the first two bounds of (19.3) and
`J(0) ≤ 𝔟^{.0031}`. -/
def TsFree (L : ℕ) [NeZero L] (𝔪 𝔟 E : ℝ) (m : ℂ) (c C : ℝ) : Prop :=
  TsGapOrig L 𝔪 E m c C ∧
    ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → ∀ m' : ℂ, FreeRoot L E (1 / 𝔪') m' →
      TsRoot 𝔪' E m' c C ∧ TsGapAux L 𝔪' E m' c ∧ freeJ0 L 𝔪' E m' ≤ 𝔟 ^ (0.0031 : ℝ)

/-! ### Checks -/

/-- The height `h(E)` of §1 is at least `1`. -/
theorem Defs_one_le_heightFn (𝔪 E : ℝ) : 1 ≤ heightFn 𝔪 E := by
  unfold heightFn
  have := le_max_left 0 (Real.log (1 / (|E| + 1 / 𝔪)))
  linarith

/-- The free spectral parameter `z = E + m/𝔪` has imaginary part `Im m / 𝔪`
(`η = γY` of (19.2) [ts:root]). -/
theorem Defs_freeZ_im (𝔪 E : ℝ) (m : ℂ) : (freeZ 𝔪 E m).im = m.im / 𝔪 := by
  simp [freeZ, Complex.mul_im]
  ring

end Anderson2D.PathWarm
