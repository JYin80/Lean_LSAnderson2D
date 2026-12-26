# Lean_LSAnderson2D

Lean 4 / Mathlib formalization of two papers by Fan Yang and Jun Yin on the localization scale of the planar Gaussian Anderson model.

| Paper | Formalization |
|---|---|
| *The localization scale of the planar Gaussian Anderson model throughout the bulk*, [hexagon:2612.01988](https://hexagonmath.org/2612.01988) (version 2, 14 December 2026) | **complete**: Theorem 1 and the two corollaries of Section 2, in this repository |
| *The localization scale of the planar Gaussian Anderson model across the band edges*, [hexagon:2612.03368](https://hexagonmath.org/2612.03368) (version 1, 16 December 2026) | **complete**: the main results, thirteen theorems, in this repository |

The papers are on Hexagon and are not included here. Both formalizations use no hypothesis taken from another work.

| | Bulk | Band edges |
|---|---|---|
| Library | `Anderson2D` | `AndersonEdge`, which imports `Anderson2D` |
| Statements | [`Anderson2D/MainDefs.lean`](Anderson2D/MainDefs.lean) | [`AndersonEdge/MainDefs.lean`](AndersonEdge/MainDefs.lean) |
| Statement and proof files | `Challenge.lean`, `Solution.lean` | `EdgeChallenge.lean`, `EdgeSolution.lean` |
| Comparator configuration | `comparator.json` | `comparator-edge.json` |
| Metadata | `formalization.yaml` | `edge/formalization.yaml` |
| Paper and Lean compared | [`docs/PAPER-VS-LEAN.md`](docs/PAPER-VS-LEAN.md) | [`docs/PAPER-VS-LEAN-EDGE.md`](docs/PAPER-VS-LEAN-EDGE.md) |
| Palomar registry | [PALOMAR-2026-12-24-000232](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000232&version=1) | not registered yet |

# The bulk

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

The three theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and no declaration of the library uses another axiom. There is no declared axiom, and no `sorry` outside `Challenge.lean` and `EdgeChallenge.lean`, which only state the theorems. `Solution.lean` proves the same statements from the library, and `lake comparator` compares the two files (`comparator.json`).

## The paper and the Lean library

The Lean code follows the text of version 2 of the paper with 26 corrections. One of them changes a statement of the main results: in (2.8) the three estimates on periodic squares hold for sides $l\ge e^{BM}$. Theorem 1 is unchanged.

[`docs/PAPER-VS-LEAN.md`](docs/PAPER-VS-LEAN.md) compares the two in detail: what is proved, every difference between the Lean statements and the printed ones, the 26 corrections (Section 3.7), and where the Lean proof takes a different route.

# The band edges

The model is the same. The variance of the potential is $\lambda^2=1/M$. With

$$B_\lambda=4+\frac{\lambda^2}{2\pi}\log\frac1\lambda,\qquad u=\frac{B_\lambda-|E|}{\lambda^2},$$

$\log(\lambda r)$ has order $u$ as $u\to+\infty$, uniformly up to a fixed distance inside the free band. For bounded $u$ the typical radius has order $1/\lambda$, with a limiting law of full support on $(0,\infty)$ at each $u$. As $u\to-\infty$ with $\lambda^2|u|\to0$, the radius of a state sampled by intensity is asymptotic to $r_\square/(\lambda\sqrt{|u|})$, where $r_\square$ comes from the ground state of the planar cubic equation.

The thirteen statements are closed propositions in [`AndersonEdge/MainDefs.lean`](AndersonEdge/MainDefs.lean), which imports only Mathlib and contains every definition that their meaning depends on. The theorems have no hypotheses.

| Paper | Proposition | Theorem | File | In `EdgeChallenge.lean` |
|---|---|---|---|---|
| Theorem 1: the scales of the radius through the edge | `ScalesTarget` | `scales_holds` | `AndersonEdge/Public/Main.lean` | `thm1` |
| Theorem 2: the law of the radius | `LawTarget` | `law_holds` | `AndersonEdge/Public/Final.lean` | `thm2` |
| Theorem 3: the density of states | `DensityTarget` | `density_unconditional` | `AndersonEdge/Public/Main.lean` | `thm3` |
| Corollary 4: inward band edges | `EdgeTarget` | `edge_holds` | `AndersonEdge/Public/Main.lean` | `cor4` |
| Corollary 5: uniform scale on the closed free band | `BandTarget` | `band_holds` | `AndersonEdge/Public/Main.lean` | `cor5` |
| Theorem 6: rare states in arbitrary windows | `RareTarget` | `rare_holds` | `AndersonEdge/Plane/Rare.lean` | `thm6` |
| Theorem 7: fixed and increasing exterior energies | `LatticeTarget` | `lattice_holds` | `AndersonEdge/High/Lattice.lean` | `thm7` |
| Theorem 8: exponential decay | `DecayTarget` | `decay_holds` | `AndersonEdge/Decay/Theorem.lean` | `thm8` |
| Corollary 9: a bound for all energies | `GlobalTarget` | `global_holds` | `AndersonEdge/Public/Main.lean` | `cor9` |
| Theorem 31: windows between the two edges | `TubeTarget` | `tube_holds` | `AndersonEdge/Tube/Main.lean` | `thm31` |
| Theorem 33 and Corollary 35: counts up to the free edge | `WidthTarget` | `width_unconditional` | `AndersonEdge/Public/Main.lean` | `thm33_cor35` |
| Theorem 34: fixed windows and small radii | `CoreTarget` | `core_unconditional` | `AndersonEdge/Public/Main.lean` | `thm34` |
| Proposition 37: transmission at the scattering width | `DenseTarget` | `denseAbsorption` | `AndersonEdge/Dense/Main.lean` | `prop37` |

## What is not proved

- The theorems are for Gaussian potentials and weak disorder, with constants that are not computed. They say nothing about a given fixed disorder strength, strong disorder or other laws of the potential.
- The displayed bound (11.4) of the paper is not among the proved statements.

## External inputs

None. Every result of another work that the proof uses is proved in `AndersonEdge`, in `Anderson2D`, or in Mathlib.

## Axioms

The thirteen theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no declared axiom. `EdgeSolution.lean` proves the statements of `EdgeChallenge.lean` from the library, and `lake comparator` compares the two files (`comparator-edge.json`).

## The paper and the Lean library

[`docs/PAPER-VS-LEAN-EDGE.md`](docs/PAPER-VS-LEAN-EDGE.md) compares the two in detail: what is proved, every kind of difference between the Lean statements and the printed ones, and where the Lean proof takes a different route. Three small corrections of the text are listed there; none changes a numbered statement.

# Build

The toolchain is Lean `v4.37.0-rc1` (file `lean-toolchain`) with Mathlib at the tag `v4.37.0-rc1`.

```
lake exe cache get
lake build                                          # the bulk: Anderson2D, Challenge, Solution
lake build AndersonEdge EdgeChallenge EdgeSolution  # the band edges
```

`Anderson2D` has about 1.1 million lines and `AndersonEdge` about 0.9 million; a full build takes several hours. `Anderson2D/Statement/Main.lean` contains checked examples that instantiate the clauses of the closed theorems at concrete points, and `Anderson2D/Statement/RunInstance.lean` one evolution on a large torus on which the estimates of the proof hold together. The files in `AndersonEdge/Public/Inst/` and the examples next to the other main theorems do the same for the band edges.

# License

The code is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The license covers this repository only, not the two papers.
