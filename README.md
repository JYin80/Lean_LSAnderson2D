# Lean_LSAnderson2D

Lean 4 / Mathlib formalization of two papers by Fan Yang and Jun Yin on the localization scale of the planar Gaussian Anderson model.

| Paper | Formalization |
|---|---|
| *The localization scale of the planar Gaussian Anderson model throughout the bulk*, [hexagon:2612.01988](https://hexagonmath.org/2612.01988) (version 2, 14 December 2026) | **complete**: Theorem 1 and the two corollaries of Section 2, in this repository |
| *The localization scale of the planar Gaussian Anderson model across the band edges*, [hexagon:2612.03368](https://hexagonmath.org/2612.03368) (version 1) | **in progress**, not in this repository yet |

The papers are on Hexagon and are not included here. The rest of this file is about the first one.

## Main results

The model is the two-dimensional Anderson model with independent real Gaussian site potentials of variance $\lambda^2=1/M$, on every periodic square and on the plane. The radius of a state is the smallest $r$ such that a square of radius $r$ contains half of its mass. Write

$$K_E=\frac{M}{1+\log_+\bigl(1/(|E|+M^{-1})\bigr)} .$$

Theorem 1 gives a two-sided bound, uniform on compact subsets of the free band $(-4,4)$, for all sufficiently large $M$: the logarithm of the typical radius at energy $E$ is of order $K_E$. States are counted in energy windows of width comparable to $K_E^{-1}$, on large periodic squares and by density on the plane, and the exceptional fraction is exponentially small in $K_E$. At the band center the scale of the logarithm is $M/\log M$, compared with $M$ at fixed nonzero energies.

The three statements are closed propositions in [`Anderson2D/MainDefs.lean`](Anderson2D/MainDefs.lean), which imports only Mathlib and contains every definition that their meaning depends on. The theorems are in [`Anderson2D/Statement/Main.lean`](Anderson2D/Statement/Main.lean) and have no hypotheses.

| Paper | Proposition | Theorem | In `Challenge.lean` |
|---|---|---|---|
| Theorem 1, all clauses: both tails, both normalizations, the fractional moment and total variation bounds on every periodic square, and all assertions on the plane | `BulkTheorem` | `bulkTheorem_holds` | `thm1` |
| Section 2, fixed intervals crossing zero | `FixedIntervalTarget` | `fixedInterval_holds` | `cor_fixed_interval` |
| Section 2, (2.8): the regular scale | `RegularScaleTarget` | `regularScale_holds` | `cor_regular_scale` |

```lean
def BulkTheorem : Prop :=
  ∀ κ a B : ℝ, 0 < κ → κ < 4 → 0 < a → 0 < B →
    ∃ cLow cHigh c C C₀ M₀ : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧ 0 < C ∧ 0 < C₀ ∧
      1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
        (∀ E ∈ bulk κ, ∀ (l : ℕ) [NeZero l],
          Real.exp (B * scale M E) ≤ (l : ℝ) → countBound l M a E cLow cHigh c C) ∧
        (∀ v ∈ bulk κ, ∀ (l : ℕ) [NeZero l] (x y : Site l), greenBound M v c C C₀ x y) ∧
        (∀ (l : ℕ) [NeZero l] (x y : Site l), ∀ J : Set ℝ, MeasurableSet J →
          J ⊆ bulk κ → variationBound M c C C₀ J x y) ∧
        planeClauses κ a cLow cHigh c C C₀ M
```

## What is not proved

- The standard conjecture for the planar Anderson model is localization at every energy and every disorder strength, for general laws of the potential. The theorems here are for Gaussian potentials, large $M$ (weak disorder) and energies in compact subsets of $(-4,4)$. They say nothing about a given fixed disorder strength, strong disorder, the band edges, other laws, uniformity as the compact subset grows to $(-4,4)$, or the limiting coefficient of $K_E$.
- Localization by itself is not new. For every fixed positive disorder in dimension two, pure point spectrum is proved in an [OpenAI manuscript](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Pure-Point-Spectrum-for-the-Two-Dimensional-Anderson-Model-at-Every-Positive-Disorder-September-23-2026) for uniform disorder, and exponential dynamical localization on the whole spectrum by S. Barez, [hexagon:2612.00422](https://hexagonmath.org/2612.00422), for Gaussian-smoothed disorder, with its own [Lean formalization](https://github.com/blueberryvertigo/gaussian-anderson-localization-lean). Theorem 1 gives the two-sided dependence of the radius on the disorder and the energy.
- Section 35 of the paper (Theorem 21 and Proposition 22, a range of volumes at regular energies) is not used in the proof of Theorem 1 and has no Lean statement.

## External inputs

None. Every result of another work that the proof uses is proved in the library.

## Axioms

The three theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and no declaration of the library uses another axiom. There is no declared axiom, and no `sorry` outside `Challenge.lean`, which only states the three theorems. `Solution.lean` proves the same statements from the library, and `lake comparator` compares the two files (`comparator.json`).

## Build

The toolchain is Lean `v4.37.0-rc1` (file `lean-toolchain`) with Mathlib at the tag `v4.37.0-rc1`.

```
lake exe cache get
lake build
```

The library has about 1.1 million lines; a full build takes several hours. `Anderson2D/Statement/Main.lean` contains checked examples that instantiate the clauses of the closed theorems at concrete points. `Anderson2D/Statement/RunInstance.lean` contains one evolution on a large torus on which the estimates of the proof hold together.

## The paper and the Lean library

The Lean code follows the text of version 2 of the paper with 26 corrections. One of them changes a statement of the main results: in (2.8) the three estimates on periodic squares hold for sides $l\ge e^{BM}$. Theorem 1 is unchanged.

[`docs/PAPER-VS-LEAN.md`](docs/PAPER-VS-LEAN.md) compares the two in detail: what is proved, every difference between the Lean statements and the printed ones, the 26 corrections (Section 3.7), and where the Lean proof takes a different route.

## License

The code is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The license covers this repository only, not the two papers.
